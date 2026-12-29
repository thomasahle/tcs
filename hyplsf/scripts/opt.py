import numpy as np
import cvxpy as cp
import torch

from frontier_plot import generate_matrix_with_constraints
from boyd import logboyd

def _geometric_taus(n_tangents: int, tau_min: float = 1e-6) -> np.ndarray:
    """Return geometrically spaced points in (tau_min, 1] with density near 0."""
    if n_tangents <= 0:
        return np.array([], dtype=float)
    ratios = np.linspace(0.0, 1.0, n_tangents)
    return tau_min * (1.0 / max(tau_min, 1e-12)) ** ratios

def jstar_lower_bound_lp(
    P,
    r,
    s,
    n_tangents: int = 32,
    solver: str = "ECOS",
    tangent_spacing: str = "geometric",
    tau_min: float = 1e-6,
    adaptive_rounds: int = 3,
    adaptive_k: int = 2,
    adaptive_tol: float = 1e-4,
    return_info: bool = False,
):
    """
    Certified lower bound on J*(P,r,s) via LP relaxation:
      - tangent envelopes for x^r, x^s  (global upper bounds)
      - McCormick convex hull for products
    Works with free solvers (ECOS or SCS). Returns (LB, z_lp).
    """
    # accept torch tensors too
    try:
        P = P.detach().cpu().numpy()
    except Exception:
        P = np.asarray(P, dtype=float)

    assert np.all(P >= 0)
    P = P / P.sum()
    nx, ny = P.shape
    PX = P.sum(axis=1); PY = P.sum(axis=0)

    # kernel K_{xy} = P / (PX^r * PY^s) on support; zero elsewhere
    mask = (PX[:, None] > 0) & (PY[None, :] > 0)
    denom = (PX[:, None]**r) * (PY[None, :]**s)
    K = np.zeros_like(P)
    with np.errstate(divide='ignore', invalid='ignore'):
        K[mask] = P[mask] / denom[mask]
    if not np.all(np.isfinite(K)):
        raise RuntimeError("Non-finite entries in K; check P, r, s")

    # variables
    f = cp.Variable(nx)
    g = cp.Variable(ny)
    F = cp.Variable(nx)   # envelope of f^r
    G = cp.Variable(ny)   # envelope of g^s
    W = cp.Variable((nx, ny))  # product relax

    cons = []
    # simplices
    cons += [f >= 0, cp.sum(f) == 1, g >= 0, cp.sum(g) == 1]
    # ranges
    cons += [F >= 0, F <= 1, G >= 0, G <= 1, W >= 0]

    # McCormick convex hull on [0,1]^2
    cons += [W <= F[:, None], W <= G[None, :], W >= F[:, None] + G[None, :] - 1]

    # tangent envelopes for x^r and x^s
    # avoid tau=0 (derivative infinite). Use small tau_min for stability.
    if tangent_spacing == "geometric":
        taus_f = _geometric_taus(n_tangents, tau_min=tau_min)
        taus_g = _geometric_taus(n_tangents, tau_min=tau_min)
    else:
        taus_f = np.linspace(max(tau_min, 1e-6), 1.0, n_tangents)
        taus_g = np.linspace(max(tau_min, 1e-6), 1.0, n_tangents)

    def add_tangent_bundle(_cons, _f, _F, _g, _G, _taus_f, _taus_g):
        for tau in _taus_f:
            slope = r * (tau ** (r - 1))
            intercept = (tau ** r) - slope * tau  # (1-r)*tau^r
            _cons += [_F <= slope * _f + intercept]
        for tau in _taus_g:
            slope = s * (tau ** (s - 1))
            intercept = (tau ** s) - slope * tau
            _cons += [_G <= slope * _g + intercept]
        return _cons

    cons = add_tangent_bundle(cons, f, F, g, G, taus_f, taus_g)

    # objective: maximize sum_{x,y} K_{xy} W_{xy}
    obj = cp.Maximize(cp.sum(cp.multiply(K, W)))

    def _solve_lp(_cons):
        _prob = cp.Problem(obj, _cons)
        try:
            if solver.upper() == "ECOS":
                _prob.solve(solver=cp.ECOS, verbose=False)
            elif solver.upper() == "SCS":
                _prob.solve(solver=cp.SCS, verbose=False, max_iters=80000, eps=1e-8)
            else:
                _prob.solve(solver=solver, verbose=False)
        except Exception:
            _prob.solve(solver=cp.SCS, verbose=False, max_iters=80000, eps=1e-8)
        return _prob

    prob = _solve_lp(cons)
    if prob.status not in ("optimal", "optimal_inaccurate"):
        raise RuntimeError(f"LP failed: status={prob.status}")

    # Adaptive tangents (cutting-plane): add tangents at current (f,g) where envelope is loose
    rounds = 0
    max_violation = 0.0
    while rounds < max(0, adaptive_rounds):
        rounds += 1
        f_val = np.clip(np.array(f.value).reshape(-1), 0.0, 1.0)
        g_val = np.clip(np.array(g.value).reshape(-1), 0.0, 1.0)
        F_val = np.clip(np.array(F.value).reshape(-1), 0.0, 1.0)
        G_val = np.clip(np.array(G.value).reshape(-1), 0.0, 1.0)
        viol_f = F_val - np.power(f_val, r)
        viol_g = G_val - np.power(g_val, s)
        max_violation = float(max(viol_f.max(initial=0.0), viol_g.max(initial=0.0)))
        if max_violation <= adaptive_tol:
            break
        # add tangents at the k most violated coords for f and g
        idx_f = np.argsort(viol_f)[::-1][:max(0, adaptive_k)]
        idx_g = np.argsort(viol_g)[::-1][:max(0, adaptive_k)]
        for i in idx_f:
            tau = max(float(f_val[i]), tau_min)
            slope = r * (tau ** (r - 1))
            intercept = (tau ** r) - slope * tau
            cons += [F[i] <= slope * f[i] + intercept]
        for j in idx_g:
            tau = max(float(g_val[j]), tau_min)
            slope = s * (tau ** (s - 1))
            intercept = (tau ** s) - slope * tau
            cons += [G[j] <= slope * g[j] + intercept]

        prob = _solve_lp(cons)
        if prob.status not in ("optimal", "optimal_inaccurate"):
            raise RuntimeError(f"LP (adaptive) failed: status={prob.status}")

    z_lp = float(prob.value)
    if z_lp <= 0 or not np.isfinite(z_lp):
        raise RuntimeError("LP returned invalid objective; check model/solver.")

    LB = -np.log(z_lp)
    if return_info:
        return LB, z_lp, {"max_violation": max_violation, "rounds": rounds}
    return LB, z_lp

def main():
    import torch
    n, m = 3, 3
    P = generate_matrix_with_constraints(
        family='dirichlet', matrix=torch.ones(n, m), size=(n, m),
    ).to(torch.float64)
    print(P)
    LB, z_lp, info = jstar_lower_bound_lp(
        P, r=2/3, s=2/3,
        n_tangents=32,
        tangent_spacing="geometric",
        tau_min=1e-6,
        adaptive_rounds=3,
        adaptive_k=2,
        adaptive_tol=1e-4,
        return_info=True,
    )
    print("Lower bound LB =", LB, " (z_lp =", z_lp, ", max_violation=", info["max_violation"], ", rounds=", info["rounds"], ")")
    # Upper bound via primal ascent (Boyd routine): J* ≈ value ≤ 0
    UB_t = logboyd(P, 2/3, 2/3, batch_size=512, early_stop_on_gt_one=False)
    UB = float(UB_t.detach().cpu().numpy()) if isinstance(UB_t, torch.Tensor) else float(UB_t)
    print("Upper bound (logboyd) ≈", UB)
    print("Gap (UB - LB) =", UB - LB)

if __name__ == "__main__":
    main()
