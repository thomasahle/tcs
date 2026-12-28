import numpy as np
import torch
import matplotlib
matplotlib.use("Agg")  # Set default backend before importing pyplot
import matplotlib.pyplot as plt
import argparse
import os
from concurrent.futures import ProcessPoolExecutor, as_completed
try:
    from tqdm import tqdm
except Exception:  # pragma: no cover - optional dependency fallback
    def tqdm(iterable, **kwargs):
        return iterable

from distributions import randomP, max_correlation, mutual_information
from boyd import boyd2
from pathlib import Path

PLOTS_DIR = Path(__file__).resolve().parent / "data" / "plots"
DATA_DIR = Path(__file__).resolve().parent / "data"

def likelihood_radii(P: torch.Tensor, eps: float = 1e-12) -> tuple:
    """Compute D_inf-style radii L_Y and L_X from conditional channels.

    L_Y = max_x (max_y log K(x|y) - min_y log K(x|y)), K(x|y)=P(x,y)/P_Y(y)
    L_X = max_y (max_x log K(y|x) - min_x log K(y|x)), K(y|x)=P(x,y)/P_X(x)
    """
    P = torch.clamp(P, min=eps)
    PX = torch.clamp(P.sum(dim=1), min=eps)
    PY = torch.clamp(P.sum(dim=0), min=eps)

    logP = torch.log(P)
    logPY = torch.log(PY)
    logPX = torch.log(PX)

    # log K(x|y) = log P(x,y) - log P_Y(y)
    logK_xy = logP - logPY.unsqueeze(0)
    # For each x (row), take range across y (columns)
    row_max, _ = torch.max(logK_xy, dim=1)
    row_min, _ = torch.min(logK_xy, dim=1)
    L_Y = torch.max(row_max - row_min)

    # log K(y|x) = log P(x,y) - log P_X(x)
    logK_yx = logP - logPX.unsqueeze(1)
    # For each y (column), take range across x (rows)
    col_max, _ = torch.max(logK_yx, dim=0)
    col_min, _ = torch.min(logK_yx, dim=0)
    L_X = torch.max(col_max - col_min)

    return float(L_Y), float(L_X)

def beta_range_from_radii(P: torch.Tensor, R0: float = 100.0,
                          clip_min: float = 1e-6, clip_max: float = 1e6) -> tuple:
    """Compute theory-driven beta range from likelihood radii and concentration R0.

    beta_min = L_Y / log R0, beta_max = log R0 / L_X, with clipping.
    """
    import math
    L_Y, L_X = likelihood_radii(P)
    logR = math.log(R0)
    beta_min = (L_Y / logR) if L_Y > 0 else clip_min
    beta_max = (logR / L_X) if L_X > 0 else clip_max
    beta_min = max(beta_min, clip_min)
    beta_max = min(beta_max, clip_max)
    if not (beta_max > beta_min):
        # Widen around 1 if degenerate
        beta_min = max(beta_min, clip_min)
        beta_max = max(beta_min * 1e3, min(clip_max, 1e3))
    return beta_min, beta_max


def normalized_mi(P: torch.Tensor, eps: float = 1e-12) -> float:
    """Compute normalized mutual information I(X;Y)/H(X,Y).

    Returns value in [0, 1] where:
    - 0: X and Y are independent
    - 1: X and Y are deterministically related
    """
    # Joint entropy H(X,Y) = -sum(P * log(P))
    P_clamped = torch.clamp(P, min=eps)
    H_XY = -torch.sum(P_clamped * torch.log(P_clamped))

    # Mutual information
    mi = mutual_information(P)

    # Normalize
    if H_XY > eps:
        return float(mi / H_XY)
    else:
        return 0.0


def parse_matrix(matrix_str: str) -> torch.Tensor:
    """Parse matrix string in format 'val,val|val,val' into torch tensor."""
    rows = matrix_str.split('|')
    matrix_list = []
    for row in rows:
        values = [float(x.strip()) for x in row.split(',')]
        matrix_list.append(values)
    return torch.tensor(matrix_list, dtype=torch.float64)


def parse_vector(vector_str: str) -> torch.Tensor:
    """Parse vector string in format 'val,val,val' into torch tensor."""
    values = [float(x.strip()) for x in vector_str.split(',')]
    return torch.tensor(values, dtype=torch.float64)


def sinkhorn_iterations(P: torch.Tensor, pq: torch.Tensor, pu: torch.Tensor,
                        max_iters: int = 1000, tol: float = 1e-8) -> torch.Tensor:
    """Apply Sinkhorn iterations to match target marginals."""
    P = P.clone()
    for _ in range(max_iters):
        # Scale rows to match pq
        row_sums = P.sum(dim=1)
        P = P * (pq / row_sums).unsqueeze(1)

        # Scale columns to match pu
        col_sums = P.sum(dim=0)
        P = P * (pu / col_sums).unsqueeze(0)

        # Check convergence
        row_error = (P.sum(dim=1) - pq).abs().max()
        col_error = (P.sum(dim=0) - pu).abs().max()
        if row_error < tol and col_error < tol:
            break

    return P


def generate_matrix_with_constraints(
    family: str,
    matrix: torch.Tensor,
    size: tuple,
    fixed_mi: float = None,
    fixed_maxcorr: float = None,
    pq: torch.Tensor = None,
    pu: torch.Tensor = None,
    tolerance: float = 0.01,
    max_samples: int = 10000,
    teleport_eps: float = 0.1,
    teleport_trials: int = 2000,
    star_p_stay: float = 0.5,
    er_p: float = 0.2,
    er_lazy: float = 0.5,
    er_trials: int = 100,
    reg_degree: int = 3,
    reg_lazy: float = 0.5,
    reg_trials: int = 500,
    walk_steps: int = 1,
) -> torch.Tensor:
    """Generate matrix from family with optional constraints."""
    if family == 'dirichlet':
        # Determine shape and prior
        if size is not None:
            shape = size
            prior = torch.ones(shape[0] * shape[1], dtype=torch.float64)
        else:
            shape = matrix.shape
            prior = matrix.flatten()

        # Sample until constraints are met
        for attempt in range(max_samples):
            # Sample from Dirichlet
            from torch.distributions import Dirichlet
            P = Dirichlet(prior).sample().reshape(shape)

            # Apply marginal constraints if specified
            if pq is not None and pu is not None:
                P = sinkhorn_iterations(P, pq, pu)

            # Check MI constraint (using normalized MI)
            if fixed_mi is not None:
                nmi = normalized_mi(P)
                if abs(nmi - fixed_mi) > tolerance:
                    continue

            # Check maxcorr constraint
            if fixed_maxcorr is not None:
                mc = max_correlation(P)
                if abs(float(mc) - fixed_maxcorr) > tolerance:
                    continue

            return P

        # Failed to find suitable matrix by sampling — try a constructive fallback
        if fixed_mi is not None and size is not None:
            def build_nmi_target_matrix(shape, target_nmi, tol=tolerance, max_iter=60):
                n, m = shape
                k = min(n, m)
                # Deterministic-like base: diagonal with random weights
                w = torch.distributions.Dirichlet(torch.ones(k, dtype=torch.float64)).sample()
                D = torch.zeros((n, m), dtype=torch.float64)
                for i in range(k):
                    D[i, i] = w[i]
                # Independent uniform background
                U = torch.full((n, m), 1.0 / (n * m), dtype=torch.float64)
                # Bisection on mixture weight eps in [0,1]
                lo, hi = 0.0, 1.0
                bestP, bestErr = None, float('inf')
                for _ in range(max_iter):
                    mid = 0.5 * (lo + hi)
                    Pm = (1 - mid) * D + mid * U
                    nmi = normalized_mi(Pm)
                    err = abs(nmi - target_nmi)
                    if err < bestErr:
                        bestErr, bestP = err, Pm
                    if err <= tol:
                        return Pm
                    if nmi > target_nmi:
                        lo = mid  # mix more uniform to decrease MI
                    else:
                        hi = mid
                return bestP
            P = build_nmi_target_matrix(size, fixed_mi)
            if P is not None:
                return P
        # If still unsuccessful, raise an error
        constraints = []
        if fixed_mi is not None:
            constraints.append(f"normalized_MI={fixed_mi}")
        if fixed_maxcorr is not None:
            constraints.append(f"maxcorr={fixed_maxcorr}")
        raise ValueError(f"Could not find matrix satisfying constraints {', '.join(constraints)} "
                         f"after {max_samples} attempts and constructive fallback.")

    if family == 'teleport':
        # P_eps = (1 - eps) * P0 + eps * R, with R having same marginals as P0
        # Determine shape
        if size is not None:
            n, m = size
        else:
            n, m = matrix.shape

        # Choose marginals
        if pq is not None and pu is not None:
            PX = pq.clone().to(torch.float64)
            PY = pu.clone().to(torch.float64)
        else:
            PX = torch.full((n,), 1.0 / n, dtype=torch.float64)
            PY = torch.full((m,), 1.0 / m, dtype=torch.float64)

        # Base independent P0
        P0 = torch.outer(PX, PY)

        # Build R with same marginals via Sinkhorn on a random Dirichlet draw
        from torch.distributions import Dirichlet
        prior = torch.ones(n * m, dtype=torch.float64)
        bestP = None
        for _ in range(max(1, teleport_trials)):
            R = Dirichlet(prior).sample().reshape(n, m)
            R = sinkhorn_iterations(R, PX, PY)
            # Form P_eps and enforce nonnegativity if necessary by shrinking eps
            eps = float(max(0.0, min(1.0, teleport_eps)))
            P = (1.0 - eps) * P0 + eps * R
            # Numerical safety
            P = torch.clamp(P, min=0.0)
            s = P.sum()
            if s <= 0:
                continue
            P = P / s

            # Check optional constraints
            ok = True
            if fixed_mi is not None:
                nmi = normalized_mi(P)
                if abs(nmi - fixed_mi) > tolerance:
                    ok = False
            if ok and fixed_maxcorr is not None:
                mc = float(max_correlation(P))
                if abs(mc - fixed_maxcorr) > tolerance:
                    ok = False
            if ok:
                return P
            bestP = P  # keep last tried

        # Fallback: return last attempted P even if constraints missed
        if bestP is not None:
            return bestP

        # As a last resort, return P0
        return P0

    if family == 'star':
        # Build P(x,y) = pi(x) K(x,y) for lazy random walk on a star graph
        # Nodes: index 0 is center; 1..n-1 are leaves. Must be square.
        if size is not None:
            n, m = size
        else:
            n, m = matrix.shape
        if n != m:
            raise ValueError("star family requires a square size (n x n)")
        if n < 2:
            raise ValueError("star family requires n >= 2")
        m_leaves = n - 1
        # If fixed_maxcorr provided, use it as p_stay (matches leaf-difference eigenvalue)
        p_stay = float(max(0.0, min(1.0, fixed_maxcorr))) if fixed_maxcorr is not None else float(max(0.0, min(1.0, star_p_stay)))
        # Stationary distribution proportional to degree: center m, each leaf 1
        pi = torch.empty(n, dtype=torch.float64)
        pi[0] = m_leaves / (2.0 * m_leaves)
        pi[1:] = 1.0 / (2.0 * m_leaves)
        # Transition kernel K
        K = torch.zeros((n, n), dtype=torch.float64)
        # Center row
        K[0, 0] = p_stay
        if m_leaves > 0:
            K[0, 1:] = (1.0 - p_stay) / m_leaves
        # Leaves rows
        for i in range(1, n):
            K[i, i] = p_stay
            K[i, 0] = 1.0 - p_stay
        # Optional multi-step walk
        steps = max(1, int(walk_steps))
        if steps > 1:
            K = torch.matrix_power(K, steps)
        P = pi.unsqueeze(1) * K
        return P

    if family == 'er':
        # Erdos–Renyi G(n,p) undirected graph → lazy random walk kernel
        # Build K = er_lazy * I + (1-er_lazy) * D^{-1} A, with A symmetric 0-diagonal
        # Stationary pi ∝ degree; ensure no isolated vertices by resampling/patching
        if size is not None:
            n, m = size
        else:
            n, m = matrix.shape
        if n != m:
            raise ValueError("er family requires a square size (n x n)")
        rng = np.random.default_rng()
        for _ in range(max(1, er_trials)):
            A = np.zeros((n, n), dtype=np.int64)
            # Sample upper triangle
            U = rng.random((n, n))
            mask = (np.triu(U, k=1) < float(er_p))
            A[mask] = 1
            A = A + A.T
            deg = A.sum(axis=1)
            # Patch isolated nodes by connecting to a random other node
            iso = np.where(deg == 0)[0]
            if iso.size > 0:
                for i in iso:
                    # connect to a random j != i
                    j = int(rng.integers(0, n - 1))
                    if j >= i:
                        j += 1
                    A[i, j] = A[j, i] = 1
                deg = A.sum(axis=1)
            # Construct K
            d = torch.from_numpy(deg.astype(np.float64))
            K = torch.zeros((n, n), dtype=torch.float64)
            with torch.no_grad():
                for i in range(n):
                    if d[i] > 0:
                        nbrs = torch.from_numpy(A[i].astype(np.float64))
                        K[i] = (1.0 - er_lazy) * (nbrs / d[i])
                    else:
                        # Shouldn't happen after patch, but keep safe
                        K[i, i] = 1.0
                # Add lazy self-loop
                K = K + er_lazy * torch.eye(n, dtype=torch.float64)
            # Optional multi-step walk
            steps = max(1, int(walk_steps))
            if steps > 1:
                K = torch.matrix_power(K, steps)
            # Stationary distribution proportional to degree
            pi = d / d.sum()
            P = pi.unsqueeze(1) * K
            # Check constraints if any
            ok = True
            if fixed_mi is not None:
                nmi = normalized_mi(P)
                if abs(nmi - fixed_mi) > tolerance:
                    ok = False
            if ok and fixed_maxcorr is not None:
                mc = float(max_correlation(P))
                if abs(mc - fixed_maxcorr) > tolerance:
                    ok = False
            if ok:
                return P
        # Fallback: return last constructed P even if constraints missed
        return P

    if family == 'reg':
        # Deterministic simple k-regular circulant graph → lazy random walk kernel
        # This is simpler and guaranteed when n*k is even and 1 <= k < n.
        if size is not None:
            n, m = size
        else:
            n, m = matrix.shape
        if n != m:
            raise ValueError("reg family requires a square size (n x n)")
        k = int(reg_degree)
        # Clamp k into valid range [1, n-1]
        if k >= n:
            k = n - 1
        if k <= 0:
            k = 1
        # Ensure parity condition: n*k must be even
        if (n * k) % 2 != 0:
            # Flip degree parity minimally
            k = k + 1 if (k + 1) < n else k - 1
            print(f"[reg] Adjusted reg_degree to {k} to satisfy n*k even with n={n}.")
        # Build circulant adjacency: connect ±1..±floor(k/2), and if k odd (only if n even), connect opposite
        A = np.zeros((n, n), dtype=np.int8)
        half = k // 2
        for s in range(1, half + 1):
            for i in range(n):
                j1 = (i + s) % n
                j2 = (i - s) % n
                A[i, j1] = 1; A[j1, i] = 1
                A[i, j2] = 1; A[j2, i] = 1
        if k % 2 == 1:
            if n % 2 != 0:
                # This should be unreachable due to parity check above
                raise ValueError("Cannot build odd-degree circulant when n is odd (n*k must be even)")
            s = n // 2
            for i in range(n):
                j = (i + s) % n
                A[i, j] = 1; A[j, i] = 1
        np.fill_diagonal(A, 0)
        d = torch.full((n,), float(k), dtype=torch.float64)
        K = torch.zeros((n, n), dtype=torch.float64)
        with torch.no_grad():
            for i in range(n):
                nbrs = torch.from_numpy(A[i].astype(np.float64))
                if k > 0:
                    K[i] = (1.0 - reg_lazy) * (nbrs / k)
                else:
                    K[i, i] = 1.0
            K = K + reg_lazy * torch.eye(n, dtype=torch.float64)
            # Optional multi-step walk
            steps = max(1, int(walk_steps))
            if steps > 1:
                K = torch.matrix_power(K, steps)
            # Stationary distribution is uniform on regular graphs
            pi = torch.full((n,), 1.0 / n, dtype=torch.float64)
            P = pi.unsqueeze(1) * K
        return P

    return matrix


def torch_kl_divergence(q: torch.Tensor, p: torch.Tensor, eps: float = 1e-12) -> float:
    q = torch.clamp(q, min=eps)
    p = torch.clamp(p, min=eps)
    return float(torch.sum(q * (torch.log(q) - torch.log(p))))


def compute_rho_torch(P: torch.Tensor, T: torch.Tensor, eps: float = 1e-12):
    PX = P.sum(dim=1)
    PY = P.sum(dim=0)
    TX = T.sum(dim=1)
    TY = T.sum(dim=0)

    J = torch_kl_divergence(T, P, eps)
    d_q = torch_kl_divergence(TX, PX, eps)
    d_u = torch_kl_divergence(TY, PY, eps)

    if d_u < eps:
        return None

    rho_q = (J - d_q) / d_u
    rho_u = (J - d_u) / d_u
    return rho_q, rho_u


def run_boyd(P: torch.Tensor, alpha: float, beta: float):
    configs = [
        dict(ag=True, its=120, reps=160),
        dict(ag=False, its=120, reps=160),
    ]
    for cfg in configs:
        T, _ = boyd2(P, alpha=alpha, beta=beta, **cfg)
        if torch.isnan(T).any():
            continue
        result = compute_rho_torch(P, T)
        if result is not None:
            TX = T.sum(dim=1).detach().cpu().numpy()
            TY = T.sum(dim=0).detach().cpu().numpy()
            rho_q, rho_u = result
            return rho_q, rho_u, TX, TY
    return None


def christiani_bound(rc: float, num: int = 400):
    lam = np.linspace(-1.0, 1.0, num)
    denom = max(1e-12, 1 - rc ** 2)
    rho_q = (1 - rc ** (1 + lam)) ** 2 / denom
    rho_u = (np.maximum(0.0, rc ** lam - rc)) ** 2 / denom
    return rho_q, rho_u


def _eval_beta_worker(P_arr: np.ndarray, beta: float):
    """Worker entry point to evaluate one beta in a separate process.

    Converts numpy array to torch tensor locally to avoid heavy pickling of torch.
    Limits torch threads per worker to avoid oversubscription.
    Returns (beta, rho_q, rho_u, TQ, TU) or None on failure.
    """
    try:
        # Keep workers light and deterministic in dtype
        torch.set_default_dtype(torch.float64)
        try:
            torch.set_num_threads(1)
        except Exception:
            pass
        P = torch.tensor(P_arr, dtype=torch.float64)
        res = run_boyd(P, alpha=1.0, beta=float(beta))
        if res is None:
            return None
        rho_q, rho_u, TQ, TU = res
        return float(beta), float(rho_q), float(rho_u), TQ, TU
    except Exception:
        return None

def propose_betas_via_christiani(P: torch.Tensor, beta_lo: float, beta_hi: float,
                                 points: int = 41, num_lambda: int = 1000) -> np.ndarray:
    """Propose a fixed-count set of betas that yields near-uniform spacing
    along the frontier by using the Christiani bound as a proxy curve.

    - Compute rc
    - Map beta bracket to lambda bracket via beta=(1-lam)/(1+lam)
    - Sample the bound curve on a dense lambda grid, compute arc-length in
      sqrt-rho space, then pick `points` equally spaced arc positions.
    - Convert selected lambdas back to betas.
    """
    rc = float(max_correlation(P))
    # Map beta -> lambda: lambda = (1 - beta)/(1 + beta)
    def beta_to_lambda(beta: float) -> float:
        return (1.0 - beta) / (1.0 + beta)
    lam_lo = beta_to_lambda(beta_hi)
    lam_hi = beta_to_lambda(beta_lo)
    # Clip to open interval to avoid numerical issues at +/-1
    eps = 1e-6
    lam_lo = max(-1 + eps, min(1 - eps, lam_lo))
    lam_hi = max(-1 + eps, min(1 - eps, lam_hi))
    if lam_hi < lam_lo:
        lam_lo, lam_hi = lam_hi, lam_lo

    # Dense lambda sampling
    lam_grid = np.linspace(lam_lo, lam_hi, num_lambda)
    rho_q_chr, rho_u_chr = christiani_bound(rc, num=num_lambda)
    # Subselect the segment matching lam range
    # Note: christiani_bound uses uniform lam in [-1,1]; rebuild accordingly
    lam_full = np.linspace(-1.0, 1.0, num_lambda)
    # Interpolate onto lam_grid
    x_full = np.sqrt(np.clip(rho_q_chr, 0.0, None))
    y_full = np.sqrt(np.clip(rho_u_chr, 0.0, None))
    x_seg = np.interp(lam_grid, lam_full, x_full)
    y_seg = np.interp(lam_grid, lam_full, y_full)
    # Arc-length
    dx = np.diff(x_seg)
    dy = np.diff(y_seg)
    seg = np.hypot(dx, dy)
    s_cum = np.concatenate([[0.0], np.cumsum(seg)])
    total = s_cum[-1]
    if total <= 0:
        # Fallback to log-uniform betas
        return np.logspace(np.log10(beta_lo), np.log10(beta_hi), points)
    s_target = np.linspace(0.0, total, points)
    lam_sel = np.interp(s_target, s_cum, lam_grid)
    # Map lambda back to beta: beta = (1 - lam)/(1 + lam)
    betas = (1.0 - lam_sel) / (1.0 + lam_sel)
    # Clip into bracket
    betas = np.clip(betas, beta_lo, beta_hi)
    return betas

def _eval_beta_point(P: torch.Tensor, beta: float):
    res = run_boyd(P, alpha=1.0, beta=float(beta))
    if res is None:
        return None
    rq, ru, TQ, TU = res
    x = float(np.sqrt(max(0.0, rq)))
    y = float(np.sqrt(max(0.0, ru)))
    return dict(beta=float(beta), rho_q=float(rq), rho_u=float(ru), x=x, y=y, TQ=TQ, TU=TU)

def uniform_arc_beta_sampling(P: torch.Tensor, beta_lo: float, beta_hi: float,
                              points: int = 41, iters: int = 2):
    """Return fixed-count samples roughly uniform in sqrt-rho arc-length.

    Procedure:
    - Initialize betas on a logspace grid between [beta_lo, beta_hi]
    - Repeat for `iters`:
        * Evaluate curve points (x, y) for current betas
        * Sort by x, compute cumulative arc-length s
        * Interpolate new betas at uniformly spaced s using log(beta)
    - Return final evaluated samples sorted by x
    """
    log_lo, log_hi = np.log10(beta_lo), np.log10(beta_hi)
    betas = np.logspace(log_lo, log_hi, points)
    for k in range(iters):
        samples = []
        for b in tqdm(betas, desc=f"Arc-uniform pass {k+1}/{iters}"):
            s = _eval_beta_point(P, b)
            if s is not None:
                samples.append(s)
        if len(samples) < 2:
            break
        samples.sort(key=lambda d: d['x'])
        # cumulative arc length
        xs = np.array([s['x'] for s in samples])
        ys = np.array([s['y'] for s in samples])
        lb = np.log10(np.array([s['beta'] for s in samples]))
        dx = np.diff(xs)
        dy = np.diff(ys)
        seg = np.hypot(dx, dy)
        s_cum = np.concatenate([[0.0], np.cumsum(seg)])
        # guard against zero total length
        total = s_cum[-1]
        if total <= 0:
            break
        s_target = np.linspace(0.0, total, points)
        lb_new = np.interp(s_target, s_cum, lb)
        betas = 10 ** lb_new
        # Ensure within bracket due to numeric drift
        betas = np.clip(betas, beta_lo, beta_hi)
    # Final eval on the last betas to return full dicts
    final_samples = []
    for b in tqdm(betas, desc="Final beta evals"):
        s = _eval_beta_point(P, b)
        if s is not None:
            final_samples.append(s)
    final_samples.sort(key=lambda d: d['x'])
    # Ensure we don't exceed requested count
    if len(final_samples) > points:
        # Downsample uniformly by index if surplus due to duplicates
        idx = np.linspace(0, len(final_samples) - 1, points).round().astype(int)
        final_samples = [final_samples[i] for i in idx]
    return final_samples


def main(matrix: torch.Tensor, family: str = None, size: tuple = None,
         fixed_mi: float = None, fixed_maxcorr: float = None,
         pq: torch.Tensor = None, pu: torch.Tensor = None,
         tolerance: float = 0.01, max_samples: int = 10000,
         output_format: str = "png",
         teleport_eps: float = 0.1, teleport_trials: int = 2000,
         star_p_stay: float = 0.5,
         er_p: float = 0.2, er_lazy: float = 0.5, er_trials: int = 200,
         reg_degree: int = 3, reg_lazy: float = 0.5, reg_trials: int = 500,
         walk_steps: int = 1):
    torch.set_default_dtype(torch.float64)
    # torch.manual_seed(1234)

    # Configure matplotlib for pgf output if requested
    if output_format == "pgf":
        matplotlib.rcParams.update({
            "pgf.texsystem": "pdflatex",
            "font.family": "serif",
            "text.usetex": True,
            "pgf.rcfonts": False,
        })

    # Generate P matrix based on family and constraints
    if family is not None:
        P = generate_matrix_with_constraints(
            family=family, matrix=matrix, size=size,
            fixed_mi=fixed_mi, fixed_maxcorr=fixed_maxcorr,
            pq=pq, pu=pu, tolerance=tolerance, max_samples=max_samples,
            teleport_eps=teleport_eps, teleport_trials=teleport_trials,
            star_p_stay=star_p_stay,
            er_p=er_p, er_lazy=er_lazy, er_trials=er_trials,
            reg_degree=reg_degree, reg_lazy=reg_lazy, reg_trials=reg_trials,
            walk_steps=walk_steps
        )
    else:
        # Use matrix directly, applying marginal constraints if specified
        P = matrix
        if pq is not None and pu is not None:
            P = sinkhorn_iterations(P, pq, pu)

    # Print matrix information
    print("=" * 60)
    print("Matrix P:")
    print(P.numpy())
    print()
    PQ = P.sum(dim=1).numpy()
    PU = P.sum(dim=0).numpy()
    print(f"Row marginals (PQ): {PQ}")
    print(f"Col marginals (PU): {PU}")

    # Print information-theoretic measures
    mi = float(mutual_information(P))
    nmi = normalized_mi(P)
    mc = float(max_correlation(P))
    print(f"\nMutual Information: {mi:.6f} nats")
    print(f"Normalized MI (I/H_XY): {nmi:.6f}")
    print(f"Maximal Correlation: {mc:.6f}")

    if fixed_mi is not None:
        print(f"  (target normalized MI: {fixed_mi:.6f}, error: {abs(nmi - fixed_mi):.6f})")
    if fixed_maxcorr is not None:
        print(f"  (target ρ: {fixed_maxcorr:.6f}, error: {abs(mc - fixed_maxcorr):.6f})")
    print("=" * 60)
    print()

    # Choose beta range from likelihood-ratio radii and rc, widened for tails
    beta_lo_lr, beta_hi_lr = beta_range_from_radii(P, R0=1e4)
    rc = mc
    rc2 = rc * rc
    pad_rc = 1e3
    beta_lo_rc = max((rc2 / pad_rc) if rc2 > 0 else 0.0, 1e-6)
    beta_hi_rc = min(((1.0 / rc2) * pad_rc) if rc2 > 0 else 1e6, 1e6)
    beta_lo = min(beta_lo_lr, beta_lo_rc)
    beta_hi = max(beta_hi_lr, beta_hi_rc)
    if not (beta_hi > beta_lo):
        beta_hi = beta_lo * 1e3
    # Enforce a minimum width of ~4 decades to avoid overly narrow ranges
    min_decades = 4.0
    span = np.log10(beta_hi) - np.log10(beta_lo)
    if span < min_decades:
        center = np.sqrt(beta_lo * beta_hi)
        half = 10 ** (min_decades / 2)
        beta_lo, beta_hi = center / half, center * half
        beta_lo = max(beta_lo, 1e-6)
        beta_hi = min(beta_hi, 1e6)
    print(
        f"Beta (theory-based) bracket: [{beta_lo:.4g}, {beta_hi:.4g}] "
        f"(LR: [{beta_lo_lr:.4g}, {beta_hi_lr:.4g}], rc={rc:.4g})"
    )
    betas = propose_betas_via_christiani(P, beta_lo, beta_hi, points=25, num_lambda=1200)
    curves = {}
    boyd_results = []  # list of tuples: (beta, rho_q, rho_u, TQ, TU)

    # Parallel evaluation of betas using a small process pool
    workers = max(1, min(len(betas), args.workers if args.workers else os.cpu_count() or 1))
    P_arr = P.detach().cpu().numpy()
    if workers == 1:
        for beta in tqdm(betas, desc="Boyd beta sweep"):
            out = _eval_beta_worker(P_arr, float(beta))
            if out is None:
                continue
            b, rq, ru, TQ, TU = out
            boyd_results.append((b, rq, ru, TQ, TU))
    else:
        with ProcessPoolExecutor(max_workers=workers) as ex:
            futures = [ex.submit(_eval_beta_worker, P_arr, float(b)) for b in betas]
            for _ in tqdm(as_completed(futures), total=len(futures), desc=f"Boyd beta sweep x{workers}"):
                pass
            # Collect results preserving available outputs
            for fut in futures:
                out = fut.result()
                if out is None:
                    continue
                b, rq, ru, TQ, TU = out
                boyd_results.append((b, rq, ru, TQ, TU))
    if boyd_results:
        # Separate rhos and marginals, then sort by rho_q
        rho_data = np.array([(rq, ru) for (_b, rq, ru, _TX, _TU) in boyd_results])
        order = np.argsort(rho_data[:, 0])
        data = rho_data[order]
        betas_sorted = np.array([boyd_results[i][0] for i in order])
        TQ = np.vstack([boyd_results[i][3] for i in order])
        TU = np.vstack([boyd_results[i][4] for i in order])
        curves['Boyd search'] = data
    # (Removed fixed-grid boyd_results path; using adaptive sampling above.)

    rho_q_chr, rho_u_chr = christiani_bound(mc)

    plt.figure(figsize=(8, 5))
    style_boyd = dict(color="#1f77b4", linestyle="-", marker="o", linewidth=1.8, alpha=0.9)
    # (Plot handled below with transform_xy)

    # Axis transform: x := (p_q), y := (p_u). Optional sqrt via --sqrt.
    def transform_xy(pq_arr, pu_arr, use_sqrt: bool):
        if use_sqrt:
            return np.sqrt(np.clip(pq_arr, 0.0, None)), np.sqrt(np.clip(pu_arr, 0.0, None))
        else:
            return pq_arr, pu_arr

    # Plot Boyd search curve with chosen transform
    if 'Boyd search' in curves:
        data = curves['Boyd search']
        if data.size:
            x_plot, y_plot = transform_xy(data[:, 0], data[:, 1], use_sqrt=args.sqrt)
            plt.plot(x_plot, y_plot, label='Theorem 1', **style_boyd)

    # Plot Christiani bound with same transform
    x_chr, y_chr = transform_xy(rho_q_chr, rho_u_chr, use_sqrt=args.sqrt)
    plt.plot(x_chr, y_chr, linestyle='-.', color='purple', linewidth=1.6, label='Maximal Correlation Bound')

    # Labels according to transform (x: pq, y: pu)
    if args.sqrt:
        plt.xlabel(r"$\sqrt{pq}$")
        plt.ylabel(r"$\sqrt{pu}$")
    else:
        plt.xlabel(r"$pq$")
        plt.ylabel(r"$pu$")
    if output_format != "pgf":
        plt.title("Boyd Frontier vs. Max-Correlation Bounds")
    plt.grid(True, alpha=0.3)
    plt.legend(loc='upper right', fontsize='small')
    plt.tight_layout()

    output_file = str(PLOTS_DIR / f"frontier_boyd.{output_format}")
    print(f"Saving figure to {output_file}")
    if output_format == "png":
        plt.savefig(output_file, dpi=200)
    else:
        plt.savefig(output_file)

    np.save(DATA_DIR / "frontier_matrix.npy", P.detach().cpu().numpy())
    np.save(DATA_DIR / "frontier_maxcorr_christiani.npy", np.column_stack((rho_q_chr, rho_u_chr)))

    if 'Boyd search' in curves:
        np.save(DATA_DIR / "frontier_points_boyd.npy", curves['Boyd search'])
        np.save(DATA_DIR / "frontier_points.npy", curves['Boyd search'])
        # Save the corresponding optimized marginals T_Q and T_U and metadata in a single NPZ
        np.save(DATA_DIR / "frontier_marginals_TQ.npy", TQ)
        np.save(DATA_DIR / "frontier_marginals_TU.npy", TU)
        np.savez(
            DATA_DIR / "frontier_marginals_bundle.npz",
            betas=betas_sorted,
            rho_q=curves['Boyd search'][:, 0],
            rho_u=curves['Boyd search'][:, 1],
            T_Q=TQ,
            T_U=TU,
        )

        # Always print marginals to the console
        print("Marginals (sorted by rho_q):")
        for i, b in enumerate(betas_sorted):
            rq = curves['Boyd search'][i, 0]
            ru = curves['Boyd search'][i, 1]
            print(f"beta={b:.5g}, rho_q={rq:.6g}, rho_u={ru:.6g}")
            print(f"  T_Q={TQ[i]}")
            print(f"  T_U={TU[i]}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description='Generate frontier plot')

    # Output format
    parser.add_argument('--format', type=str, default='png',
                        choices=['png', 'pdf', 'pgf'],
                        help='Output format (default: png)')

    # Matrix specification
    parser.add_argument('--matrix', type=str, default='0.25,0.25|0.25,0.25',
                        help='Matrix in format "val,val|val,val" (default: 2x2 uniform)')

    # Distribution family
    parser.add_argument('--family', type=str, choices=['dirichlet','teleport','star','er','reg'],
                        help='Distribution family for sampling')
    parser.add_argument('--size', type=int, nargs='+',
                        help='Matrix size as N or N M (only with --family)')

    # Axis transform
    parser.add_argument('--sqrt', action='store_true',
                        help='Plot sqrt(pq) on y-axis and sqrt(pu) on x-axis')

    # Beta grid: fixed logspace inside the script (no CLI)
    parser.add_argument('--workers', type=int, default=os.cpu_count(),
                        help='Number of parallel workers for Boyd solves (default: CPU cores)')

    # Constraints for generator families
    parser.add_argument('--fixed-mi', type=float,
                        help='Target normalized mutual information I(X;Y)/H(X,Y) in [0,1] (use with --family)')
    parser.add_argument('--fixed-maxcorr', type=float,
                        help='Target maximal correlation (use with --family)')
    parser.add_argument('--tolerance', type=float, default=0.01,
                        help='Tolerance for constraint matching (default: 0.01)')
    parser.add_argument('--max-samples', type=int, default=10000,
                        help='Maximum samples before giving up (default: 10000)')
    # Teleport/star/er/reg parameters
    parser.add_argument('--teleport-eps', type=float, default=0.1,
                        help='Epsilon weight for teleport family')
    parser.add_argument('--teleport-trials', type=int, default=2000,
                        help='Trials for teleport family to meet constraints')
    parser.add_argument('--star-lazy', type=float, default=0.5,
                        help='p_stay for lazy random walk in star family')
    parser.add_argument('--er-p', type=float, default=0.2,
                        help='Edge sampling probability for Erdos–Renyi graph')
    parser.add_argument('--er-lazy', type=float, default=0.5,
                        help='Lazy stay probability for er family')
    parser.add_argument('--er-trials', type=int, default=200,
                        help='Resampling attempts to avoid isolated vertices in er family')
    parser.add_argument('--reg-degree', type=int, default=3,
                        help='Degree k for random k-regular graph in reg family')
    parser.add_argument('--reg-lazy', type=float, default=0.5,
                        help='Lazy stay probability for reg family')
    parser.add_argument('--reg-trials', type=int, default=500,
                        help='Rejection sampling attempts for simple k-regular graph in reg family')
    parser.add_argument('--walk-steps', type=int, default=1,
                        help='Use K^steps (steps of the Markov kernel) when forming P=pi*K^steps (default: 1)')

    # Marginal constraints
    parser.add_argument('--pq', type=str,
                        help='Target row marginals as "val,val,..."')
    parser.add_argument('--pu', type=str,
                        help='Target column marginals as "val,val,..."')

    # No flag needed: marginals always printed

    args = parser.parse_args()

    # Validate arguments
    if args.size is not None and args.family is None:
        parser.error("--size can only be used with --family")

    if args.size is not None and args.matrix != '0.25,0.25|0.25,0.25':
        parser.error("Cannot specify both --matrix and --size")

    if (args.fixed_mi is not None or args.fixed_maxcorr is not None) and args.family is None:
        parser.error("--fixed-mi and --fixed-maxcorr require --family")

    if args.fixed_mi is not None and args.fixed_maxcorr is not None:
        parser.error("Cannot specify both --fixed-mi and --fixed-maxcorr")

    if (args.pq is None) != (args.pu is None):
        parser.error("--pq and --pu must be specified together")

    # Parse matrix
    matrix = parse_matrix(args.matrix)

    # Parse marginals if specified
    pq = parse_vector(args.pq) if args.pq else None
    pu = parse_vector(args.pu) if args.pu else None

    # Validate marginals
    if pq is not None:
        if not torch.isclose(pq.sum(), torch.tensor(1.0, dtype=torch.float64), atol=1e-6):
            parser.error(f"--pq values must sum to 1.0, got {pq.sum()}")
        if not torch.isclose(pu.sum(), torch.tensor(1.0, dtype=torch.float64), atol=1e-6):
            parser.error(f"--pu values must sum to 1.0, got {pu.sum()}")
        if len(pq) != matrix.shape[0]:
            parser.error(f"--pq length ({len(pq)}) must match matrix rows ({matrix.shape[0]})")
        if len(pu) != matrix.shape[1]:
            parser.error(f"--pu length ({len(pu)}) must match matrix columns ({matrix.shape[1]})")

    # Determine size for dirichlet
    size = None
    if args.size is not None:
        if len(args.size) == 1:
            size = (args.size[0], args.size[0])
        elif len(args.size) == 2:
            size = tuple(args.size)
        else:
            parser.error("--size must be N or N M")

    main(matrix=matrix, family=args.family, size=size,
         fixed_mi=args.fixed_mi, fixed_maxcorr=args.fixed_maxcorr,
         pq=pq, pu=pu, tolerance=args.tolerance, max_samples=args.max_samples,
         output_format=args.format,
         teleport_eps=getattr(args, 'teleport_eps', 0.1),
         teleport_trials=getattr(args, 'teleport_trials', 2000),
         star_p_stay=getattr(args, 'star_lazy', 0.5),
         er_p=getattr(args, 'er_p', 0.2),
         er_lazy=getattr(args, 'er_lazy', 0.5),
         er_trials=getattr(args, 'er_trials', 200),
         reg_degree=getattr(args, 'reg_degree', 3),
         reg_lazy=getattr(args, 'reg_lazy', 0.5),
         reg_trials=getattr(args, 'reg_trials', 500),
         walk_steps=getattr(args, 'walk_steps', 1))
