"""
Certified HC boundary computation using primal-dual bounds.
Based on monotonicity in r for fixed s with rigorous certificates.
"""
import torch
import torch.nn.functional as F
import numpy as np
from tqdm import tqdm
from distributions import max_correlation
from concurrent.futures import ProcessPoolExecutor, as_completed
import sys
from typing import Iterable, Tuple, List, Dict, Any, Optional


@torch.no_grad()
def evaluate_jstar_batched_adaptive_torch(
    P,
    r,
    s,
    batch: int = 512,
    target_gap: float = 1e-4,
    max_epochs: int = 20,
    iters_per_epoch: int = 200,
    growth: float = 1.5,
    reseed_frac: float = 0.25,
    patience: int = 2,
    seed: int = 0,
    verbose: bool = False,
    chunk_for_dual: int | None = None,
    device=None,
):
    """
    Batched, adaptive evaluator of J*(P,r,s) in torch (log-domain throughout).

    Keeps `batch` candidates (f,g) in parallel, runs fixed-point updates, and
    forms a certified bracket [LB, UB] at each epoch:
      - UB = -max_b S_b, with S_b = logsum_{x,y} exp(logPmi + r f_b + s g_b)
      - LB = -min_b t_b, with (alpha_b, beta_b) dual-feasible from (f_b, g_b)

    Returns a dict: {UB, LB, gap, f_log, g_log, epochs, iters_per_epoch, batch}.
    """
    if device is None:
        device = P.device
    P = P.to(dtype=torch.float64, device=device)
    P = P / P.sum()
    nx, ny = P.shape

    PX = P.sum(dim=1)
    PY = P.sum(dim=0)
    logPX = torch.where(PX > 0, PX.log(), torch.full_like(PX, -float("inf")))
    logPY = torch.where(PY > 0, PY.log(), torch.full_like(PY, -float("inf")))
    logP  = torch.where(P > 0,  P.log(),  torch.full_like(P,  -float("inf")))
    logPmi = logP - r * logPX[:, None] - s * logPY[None, :]

    rng = torch.Generator(device=device)
    rng.manual_seed(seed)

    # Initialize g for the whole batch
    g = torch.randn(batch, ny, dtype=torch.float64, generator=rng, device=device)
    g = F.log_softmax(g, dim=1)

    best_S = -float("inf")
    best_f = None
    best_g = None
    ub_hist = []
    epochs_no_improve = 0
    iters = iters_per_epoch

    for epoch in range(max_epochs):
        # ----- inner fixed-point iterations (batched) -----
        for _ in range(int(iters)):
            eps = 1e-12
            logPmi_b = logPmi.unsqueeze(0)  # [1,nx,ny]

            # f: [B,nx]
            zf = torch.logsumexp(logPmi_b + s * g[:, None, :], dim=-1) / max(eps, 1.0 - r)
            f = F.log_softmax(zf, dim=1)

            # g: [B,ny]
            zg = torch.logsumexp(logPmi_b + r * f[:, :, None], dim=-2) / max(eps, 1.0 - s)
            g = F.log_softmax(zg, dim=1)

        # Primal S per candidate
        M = logPmi.unsqueeze(0) + r * f[:, :, None] + s * g[:, None, :]
        S_b = torch.logsumexp(M.view(batch, -1), dim=1)

        # UB from best S across batch
        bstar = int(torch.argmax(S_b).item())
        S_star = float(S_b[bstar].item())
        UB = -S_star
        if S_star > best_S + 1e-12:
            best_S = S_star
            best_f = f[bstar].clone()
            best_g = g[bstar].clone()
            epochs_no_improve = 0
        else:
            epochs_no_improve += 1

        # Dual feasible (alpha,beta) for all candidates
        alpha0 = f  # [B,nx]
        beta0  = g  # [B,ny]
        A_b = torch.logsumexp(logPX.unsqueeze(0) + (1 - r) * alpha0, dim=1)  # [B]
        B_b = torch.logsumexp(logPY.unsqueeze(0) + (1 - s) * beta0,  dim=1)  # [B]
        alpha = alpha0 - (A_b / max(1e-12, 1 - r)).unsqueeze(1)
        beta  = beta0  - (B_b / max(1e-12, 1 - s)).unsqueeze(1)

        # t_b for all candidates (chunked if necessary)
        if chunk_for_dual is None:
            Texp = (
                logP.unsqueeze(0)
                + (r * alpha - r * logPX.unsqueeze(0)).unsqueeze(2)
                + (s * beta  - s * logPY.unsqueeze(0)).unsqueeze(1)
            )
            t_b = torch.logsumexp(Texp.view(batch, -1), dim=1)
        else:
            t_chunks = []
            for i0 in range(0, batch, chunk_for_dual):
                i1 = min(i0 + chunk_for_dual, batch)
                A_blk = (r * alpha[i0:i1] - r * logPX.unsqueeze(0)).unsqueeze(2)
                B_blk = (s * beta[i0:i1]  - s * logPY.unsqueeze(0)).unsqueeze(1)
                Texp_blk = logP.unsqueeze(0) + A_blk + B_blk
                t_chunks.append(torch.logsumexp(Texp_blk.view(i1 - i0, -1), dim=1))
            t_b = torch.cat(t_chunks, dim=0)

        LB = -float(torch.min(t_b).item())
        gap = UB - LB
        ub_hist.append(UB)

        if verbose:
            print(f"[epoch {epoch+1}] UB={UB:.6g}  LB={LB:.6g}  gap={gap:.6g}  iters={int(iters)}")

        if gap <= target_gap:
            return {
                "UB": UB, "LB": LB, "gap": gap,
                "f_log": best_f.detach().cpu().numpy() if best_f is not None else None,
                "g_log": best_g.detach().cpu().numpy() if best_g is not None else None,
                "epochs": epoch + 1, "iters_per_epoch": int(iters),
                "batch": batch,
            }

        # Reseed a fraction of worst candidates if no UB progress
        if epochs_no_improve >= patience and reseed_frac > 0:
            k = max(1, int(reseed_frac * batch))
            worst_idx = torch.argsort(S_b)[:k]
            g[worst_idx] = F.log_softmax(torch.randn(k, ny, dtype=torch.float64, generator=rng, device=device), dim=1)
            epochs_no_improve = 0

        # Increase compute per epoch
        iters = min(int(iters * growth), 20000)

    # Budget exhausted; return best so far
    return {
        "UB": UB, "LB": LB, "gap": gap,
        "f_log": best_f.detach().cpu().numpy() if best_f is not None else None,
        "g_log": best_g.detach().cpu().numpy() if best_g is not None else None,
        "epochs": max_epochs, "iters_per_epoch": int(iters),
        "batch": batch,
    }


# --- Concavity-guided bracketing helpers ---
def _secant_upper_predict(s_prev: float, r_prev: float, s_cur: float, r_cur: float, s_next: float) -> float:
    m = (r_cur - r_prev) / max(1e-12, (s_cur - s_prev))
    return r_cur + m * (s_next - s_cur)


@torch.no_grad()
def build_bracket_from_concavity_torch(
    P,
    s_prev: float,
    r_prev_mid: float,
    s_cur: float,
    r_cur_mid: float,
    s_next: float,
    tol: float = 1e-4,
    device=None,
    seed: int = 0,
    iters_fast: int = 200,
    iters_strong: int = 600,
    B_fast: int = 96,
    B_strong: int = 256,
):
    """
    Use concavity + monotonicity to propose a tight initial bracket at s_next.
    Returns (r_lo_init, r_hi_init, rec_lo, rec_hi).
    """
    # Upper prediction from secant (concavity ⇒ outside)
    r_hi = float(np.clip(_secant_upper_predict(s_prev, r_prev_mid, s_cur, r_cur_mid, s_next), 0.0, 0.99))
    rec_hi = eval_jstar_primal_dual_torch(P, r_hi, s_next, iters=iters_fast, seed=seed, device=device, batch_size=B_fast)
    tries = 0
    while rec_hi["UB"] > -tol and r_hi < 0.99 and tries < 2:
        r_hi = 0.5 * (r_hi + 0.99)
        rec_hi = eval_jstar_primal_dual_torch(P, r_hi, s_next, iters=iters_fast, seed=seed + tries + 1, device=device, batch_size=B_fast)
        tries += 1
    if rec_hi["UB"] > -tol:
        rec_hi = eval_jstar_primal_dual_torch(P, r_hi, s_next, iters=iters_strong, seed=seed + 9, device=device, batch_size=B_strong)

    # Lower prediction: step below r_cur proportional to slope magnitude
    m_k = (r_cur_mid - r_prev_mid) / max(1e-12, (s_cur - s_prev))
    step = abs(m_k) * (s_next - s_cur)
    r_lo = max(0.0, min(r_cur_mid, r_hi) - 1.25 * step)
    rec_lo = eval_jstar_primal_dual_torch(P, r_lo, s_next, iters=iters_fast, seed=seed + 100, device=device, batch_size=B_fast)
    tries = 0
    while rec_lo["LB"] <= -tol and r_lo > 0.0 and tries < 2:
        r_lo *= 0.5
        rec_lo = eval_jstar_primal_dual_torch(P, r_lo, s_next, iters=iters_fast, seed=seed + 101 + tries, device=device, batch_size=B_fast)
        tries += 1
    if rec_lo["LB"] <= -tol:
        rec_lo = eval_jstar_primal_dual_torch(P, r_lo, s_next, iters=iters_strong, seed=seed + 109, device=device, batch_size=B_strong)

    if r_lo >= r_hi:
        r_lo = max(0.0, r_hi - max(1e-3, 0.1 * step))

    return r_lo, r_hi, rec_lo, rec_hi

# Legacy (serial restarts) evaluator kept for comparison/benchmarking
@torch.no_grad()
def eval_jstar_primal_dual_torch_legacy(P, r, s, restarts=8, iters=600, seed=0, device=None):
    """
    Legacy serial-restart evaluator of J*(P,r,s) for comparison.
    Returns dict with UB, LB, gap, and best f,g (log-space).
    """
    if device is None:
        device = P.device
    P = P.to(dtype=torch.float64, device=device)
    P = P / P.sum()
    PX = P.sum(dim=1)
    PY = P.sum(dim=0)

    logPX = torch.where(PX>0, PX.log(), torch.full_like(PX, -float("inf")))
    logPY = torch.where(PY>0, PY.log(), torch.full_like(PY, -float("inf")))
    logP  = torch.where(P >0,  P.log(),  torch.full_like(P,  -float("inf")))
    logPmi = logP - r*logPX[:,None] - s*logPY[None,:]

    S_best = -float("inf")
    f_best = None
    g_best = None
    ny = PY.numel()

    rng = torch.Generator(device=device)
    rng.manual_seed(seed)

    for _ in range(restarts):
        g = F.log_softmax(torch.randn(ny, dtype=torch.float64, generator=rng, device=device), dim=0)
        last = -float("inf")

        for _ in range(iters):
            eps = 1e-12
            zf = torch.logsumexp(logPmi + s*g[None,:], dim=1) / max(eps, 1.0 - r)
            f  = F.log_softmax(zf, dim=0)

            zg = torch.logsumexp(logPmi + r*f[:,None], dim=0) / max(eps, 1.0 - s)
            g  = F.log_softmax(zg, dim=0)

            M = logPmi + r*f[:,None] + s*g[None,:]
            S_val = torch.logsumexp(M, (0,1)).item()

            if S_val > S_best + 1e-12:
                S_best = S_val
                f_best = f.clone()
                g_best = g.clone()

            if S_val <= last + 1e-12:
                break
            last = S_val

    UB = -S_best

    # Dual from (f_best, g_best)
    alpha0 = f_best
    beta0  = g_best
    A = torch.logsumexp(torch.log(PX) + (1 - r) * alpha0, dim=0).item()
    B = torch.logsumexp(torch.log(PY) + (1 - s) * beta0, dim=0).item()
    alpha = alpha0 - A / max(1e-12, 1 - r)
    beta  = beta0  - B / max(1e-12, 1 - s)

    Texp = logP + r*alpha[:,None] + s*beta[None,:] - r*logPX[:,None] - s*logPY[None,:]
    t_dual = torch.logsumexp(Texp, (0,1)).item()
    LB = -t_dual
    gap = UB - LB
    return {
        "UB": float(UB), "LB": float(LB), "gap": float(gap),
        "f_log": f_best.detach().cpu().numpy() if f_best is not None else None,
        "g_log": g_best.detach().cpu().numpy() if g_best is not None else None,
    }

@torch.no_grad()
def boundary_r_given_s_batched_torch(
    P,
    s: float,
    r_lo: float = 0.0,
    r_hi: float = 0.98,
    zero_tol: float = 1e-3,
    target_gap: float = 5e-4,
    max_bisect: int = 30,
    eval_kwargs: dict | None = None,
    use_holder_bracket: bool = True,
    use_maxcorr_bracket: bool = True,
    rho: Optional[float] = None,
):
    """
    Certified bracket for r*(s) (where J*(P,r,s)=0) using batched adaptive evaluator.
    Monotone in r: classify midpoints by UB/LB and refine [r_lo, r_hi].
    """
    eval_kwargs = eval_kwargs or {}
    left = evaluate_jstar_batched_adaptive_torch(P, r_lo, s, target_gap=target_gap, **eval_kwargs)
    right = evaluate_jstar_batched_adaptive_torch(P, r_hi, s, target_gap=target_gap, **eval_kwargs)

    lo_cert = r_lo if left["LB"] > -zero_tol else None
    hi_cert = r_hi if right["UB"] < -zero_tol else None

    # Optional: tighten the initial bracket using the Hölder line r + s = 1
    if use_holder_bracket:
        r_hold = max(0.0, min(0.999, 1.0 - s))
        # Always cap the upper bracket by the Hölder line (safe geometric bound)
        if r_lo < r_hold < r_hi:
            r_hi = min(r_hi, r_hold)
            # Optionally certify the upper endpoint at the Hölder line
            mid_h = evaluate_jstar_batched_adaptive_torch(P, r_hold, s, target_gap=target_gap, **eval_kwargs)
            if mid_h["UB"] < -zero_tol:
                right = mid_h
                hi_cert = r_hold

    # Optional: tighten using maximal-correlation envelope
    if use_maxcorr_bracket:
        rho_val = float(max_correlation(P)) if rho is None else float(rho)
        rho2 = max(0.0, rho_val) ** 2
        denom = (1.0 - s) + s * rho2
        if denom > 1e-12:
            r_mc = (1.0 - s) / denom
            if r_lo < r_mc < r_hi:
                r_hi = min(r_hi, r_mc)
                mid_mc = evaluate_jstar_batched_adaptive_torch(P, r_mc, s, target_gap=target_gap, **eval_kwargs)
                if mid_mc["UB"] < -zero_tol:
                    right = mid_mc
                    hi_cert = r_mc

    tries = 0
    while right["UB"] > -zero_tol and r_hi < 0.999 and tries < 5:
        r_hi = 0.5 * (1.0 + r_hi)
        right = evaluate_jstar_batched_adaptive_torch(P, r_hi, s, target_gap=target_gap, **eval_kwargs)
        tries += 1

    for _ in range(max_bisect):
        r_mid = 0.5 * (r_lo + r_hi)
        mid = evaluate_jstar_batched_adaptive_torch(P, r_mid, s, target_gap=target_gap, **eval_kwargs)

        if mid["UB"] < -zero_tol:
            r_hi, right = r_mid, mid
            hi_cert = r_mid
        elif mid["LB"] > -zero_tol:
            r_lo, left = r_mid, mid
            lo_cert = r_mid
        else:
            if -mid["UB"] > -left["UB"]:
                r_hi, right = r_mid, mid
            else:
                r_lo, left = r_mid, mid

        if r_hi - r_lo < 1e-6:
            break

    return {
        "r_lo_cert": lo_cert if lo_cert is not None else r_lo,
        "r_hi_cert": hi_cert if hi_cert is not None else r_hi,
        "r_lo": r_lo,
        "r_hi": r_hi,
        "left": left,
        "right": right,
    }

@torch.no_grad()
def eval_jstar_primal_dual_torch(P, r, s, iters=600, seed=0, device=None, batch_size=256):
    """
    Certified evaluation of J*(P,r,s) with only sums/logs over P.
    Batched over `batch_size` random initializations (like logboyd). This
    fully replaces serial restarts: increase `batch_size` instead of restarts.

    Args:
      P (Tensor): joint distribution on device (any dtype; cast to float64 internally)
      r, s (float): hypercontractive parameters in [0,1]
      iters (int): fixed-point iterations per wave
      seed (int): RNG seed
      device (torch.device|None): target device (defaults to P.device)
      batch_size (int): number of parallel initializations per wave

    Returns:
      dict with keys:
        - 'UB' (float): primal upper bound on J* (<= 0)
        - 'LB' (float): dual lower bound on J*
        - 'gap' (float): UB - LB
        - 'f_log', 'g_log' (np.ndarray): best log-potentials achieving UB
    """
    if device is None:
        device = P.device
    P = P.to(dtype=torch.float64, device=device)
    P = P / P.sum()
    PX = P.sum(dim=1)
    PY = P.sum(dim=0)

    logPX = torch.where(PX>0, PX.log(), torch.full_like(PX, -float("inf")))
    logPY = torch.where(PY>0, PY.log(), torch.full_like(PY, -float("inf")))
    logP  = torch.where(P >0,  P.log(),  torch.full_like(P,  -float("inf")))
    logPmi = logP - r*logPX[:,None] - s*logPY[None,:]

    S_best = -float("inf")
    f_best = None
    g_best = None
    ny = PY.numel()

    rng = torch.Generator(device=device)
    rng.manual_seed(seed)

    # Single batched wave of initializations replaces restarts
    g = F.log_softmax(
        torch.randn(batch_size, ny, dtype=torch.float64, generator=rng, device=device), dim=1
    )
    last = -float("inf")

    # Broadcasted fixed-point iterations across the batch
    for _ in range(iters):
        eps = 1e-12
        logPmi_b = logPmi.unsqueeze(0)  # [1,nx,ny]

        # f: [B,nx]
        zf = torch.logsumexp(logPmi_b + s * g[:, None, :], dim=-1) / max(eps, 1.0 - r)
        f = F.log_softmax(zf, dim=1)

        # g: [B,ny]
        zg = torch.logsumexp(logPmi_b + r * f[:, :, None], dim=-2) / max(eps, 1.0 - s)
        g = F.log_softmax(zg, dim=1)

        # Objective per batch element
        M = logPmi_b + r * f[:, :, None] + s * g[:, None, :]
        S_vals = torch.logsumexp(M, dim=(1, 2))  # [B]
        S_val = S_vals.max().item()

        # Track global best across all batches/iters
        if S_val > S_best + 1e-12:
            S_best = S_val
            idx = int(torch.argmax(S_vals).item())
            f_best = f[idx].clone()
            g_best = g[idx].clone()

        # Simple early-stop if no improvement
        if S_val <= last + 1e-12:
            break
        last = S_val

    # PRIMAL UB on J*
    UB = -S_best

    # Dual from (f_best, g_best)
    alpha0 = f_best
    beta0  = g_best
    A = torch.logsumexp(torch.log(PX) + (1 - r) * alpha0, dim=0).item()
    B = torch.logsumexp(torch.log(PY) + (1 - s) * beta0, dim=0).item()
    alpha = alpha0 - A / max(1e-12, 1 - r)
    beta  = beta0  - B / max(1e-12, 1 - s)

    Texp = logP + r*alpha[:,None] + s*beta[None,:] - r*logPX[:,None] - s*logPY[None,:]
    t_dual = torch.logsumexp(Texp, (0,1)).item()
    LB = -t_dual
    gap = UB - LB
    return {
        "UB": float(UB), "LB": float(LB), "gap": float(gap),
        "f_log": f_best.detach().cpu().numpy(),
        "g_log": g_best.detach().cpu().numpy()
    }


@torch.no_grad()
def find_r_star_for_s(P, s, r_lo=0.0, r_hi=0.95, tol=1e-3, gap_tol=5e-4, max_bisect=24,
                      iters=600, seed=0, device=None, batch_size=256):
    """
    Certified bisection for r*(s) using monotonicity in r.
    'Outside' if UB < -tol. 'Inside/near' if LB > -tol.
    Returns (r_low_cert, r_high_cert, left_record, right_record).
    """
    left  = eval_jstar_primal_dual_torch(P, r_lo, s, iters, seed, device, batch_size)
    right = eval_jstar_primal_dual_torch(P, r_hi, s, iters, seed+1, device, batch_size)

    # Ensure we have an 'outside' end
    tries = 0
    while right["UB"] > -tol and r_hi < 0.999 and tries < 5:
        r_hi = 0.5*(1.0 + r_hi)
        right = eval_jstar_primal_dual_torch(P, r_hi, s, iters, seed+2+tries, device, batch_size)
        tries += 1

    # Bisection
    for k in range(max_bisect):
        r_mid = 0.5*(r_lo + r_hi)
        mid = eval_jstar_primal_dual_torch(P, r_mid, s, iters, seed+50+k, device, batch_size)

        # Tight enough at mid?
        if (mid["gap"] <= gap_tol) and (abs(mid["UB"]) <= tol or abs(mid["LB"]) <= tol):
            return r_mid, r_mid, mid, mid

        if mid["UB"] < -tol:          # Certified outside
            r_hi, right = r_mid, mid
        elif mid["LB"] > -tol:        # Certified inside/near
            r_lo, left  = r_mid, mid
        else:
            # Inconclusive: move toward stronger certificate
            if -mid["UB"] > -left["UB"]:
                r_hi, right = r_mid, mid
            else:
                r_lo, left  = r_mid, mid

    return r_lo, r_hi, left, right


@torch.no_grad()
def compute_hc_boundary_certified(P, s_list, r_lo=0.0, r_hi=0.95,
                                  tol=1e-3, gap_tol=5e-4, max_bisect=24,
                                  iters=600, device=None, batch_size=256,
                                  use_concavity: bool = False,
                                  use_holder_bracket: bool = True,
                                  use_maxcorr_bracket: bool = True,
                                  use_monotonic_warmstart: bool = False):
    """
    Sweep s and compute a certified bracket [r_low(s), r_high(s)] for the boundary J*=0.
    """
    r_low, r_high = [], []
    records = []
    r_mid_hist = []
    for i, s in enumerate(tqdm(s_list, desc="Computing certified HC boundary")):
        # Optional: monotonic warm-start from previous point(s)
        if use_monotonic_warmstart and i > 0:
            r_lo = max(r_lo, r_low[-1])
            r_hi = min(0.99, max(r_hi, r_high[-1]))

        # Concavity-guided bracket if we have two previous midpoints
        if use_concavity and i >= 2:
            s_prev, s_cur = float(s_list[i-2]), float(s_list[i-1])
            r_prev_mid, r_cur_mid = float(r_mid_hist[-2]), float(r_mid_hist[-1])
            # Build a tight initial bracket
            r_lo_init, r_hi_init, _, _ = build_bracket_from_concavity_torch(
                P, s_prev, r_prev_mid, s_cur, r_cur_mid, float(s),
                tol=tol, device=device, seed=777 + i,
                iters_fast=min(200, iters//2), iters_strong=iters,
                B_fast=min(128, batch_size), B_strong=batch_size,
            )
            r_lo = max(r_lo, r_lo_init)
            r_hi = min(r_hi, r_hi_init)

        # Always cap the upper endpoint by the Hölder line if requested
        if use_holder_bracket:
            r_hold = max(0.0, min(0.999, 1.0 - float(s)))
            r_hi = min(r_hi, r_hold)

        # Also cap by maximal-correlation envelope if requested
        if use_maxcorr_bracket:
            rho_val = float(max_correlation(P))
            rho2 = max(0.0, rho_val) ** 2
            denom = (1.0 - float(s)) + float(s) * rho2
            if denom > 1e-12:
                r_mc = (1.0 - float(s)) / denom
                r_hi = min(r_hi, r_mc)

        lo, hi, rec_lo, rec_hi = find_r_star_for_s(
            P, s, r_lo, r_hi, tol, gap_tol, max_bisect, iters, seed=1234+i, device=device, batch_size=batch_size
        )
        r_low.append(float(lo))
        r_high.append(float(hi))
        records.append((rec_lo, rec_hi))
        r_mid_hist.append(0.5 * (float(lo) + float(hi)))
    return torch.tensor(r_low), torch.tensor(r_high), records


# --- Parallel sweep over s with fixed geometric bounds ---
def _boundary_task(payload: Tuple[int, np.ndarray, float, Dict[str, Any]]) -> Tuple[int, float, float, float, float, Dict[str, Any]]:
    idx, P_np, s, opts = payload
    P_t = torch.tensor(P_np, dtype=torch.float64)
    res = boundary_r_given_s_batched_torch(
        P_t,
        s=float(s),
        r_lo=opts.get("r_lo", 0.0),
        r_hi=opts.get("r_hi", 0.95),
        zero_tol=opts.get("tol", 1e-3),
        target_gap=opts.get("gap_tol", 5e-4),
        max_bisect=opts.get("max_bisect", 24),
        eval_kwargs=dict(
            batch=opts.get("batch_size", 256),
            iters_per_epoch=opts.get("iters_per_epoch", 200),
            max_epochs=opts.get("max_epochs", 4),
            seed=opts.get("seed", 0) + int(1e6 * (s % 1)),
        ),
        use_holder_bracket=opts.get("use_holder_bracket", True),
        use_maxcorr_bracket=opts.get("use_maxcorr_bracket", True),
        rho=opts.get("rho", None),
    )
    return (
        idx,
        float(res["r_lo_cert"]), float(res["r_hi_cert"]),
        float(res["r_lo"]), float(res["r_hi"]),
        {"left": res["left"], "right": res["right"]}
    )


def compute_hc_boundary_certified_parallel(
    P: torch.Tensor,
    s_list: Iterable[float],
    *,
    workers: int = 0,
    r_lo: float = 0.0,
    r_hi: float = 0.95,
    tol: float = 1e-3,
    gap_tol: float = 5e-4,
    max_bisect: int = 24,
    batch_size: int = 256,
    iters_per_epoch: int = 200,
    max_epochs: int = 4,
    seed: int = 0,
    use_holder_bracket: bool = True,
    use_maxcorr_bracket: bool = True,
) -> Tuple[torch.Tensor, torch.Tensor, List[Dict[str, Any]]]:
    """
    Compute certified brackets for r*(s) independently for each s in parallel.

    - workers: 0 => no parallelism; >0 => number of processes for ProcessPoolExecutor
    - Uses Hölder and max-corr envelopes to bound the upper endpoint safely.
    """
    P_np = P.detach().cpu().to(dtype=torch.float64).numpy()
    # Precompute rho for efficiency and pass into each task
    try:
        rho_val = float(max_correlation(P)) if use_maxcorr_bracket else None
    except Exception:
        rho_val = None

    opts = dict(
        r_lo=r_lo,
        r_hi=r_hi,
        tol=tol,
        gap_tol=gap_tol,
        max_bisect=max_bisect,
        batch_size=batch_size,
        iters_per_epoch=iters_per_epoch,
        max_epochs=max_epochs,
        seed=seed,
        use_holder_bracket=use_holder_bracket,
        use_maxcorr_bracket=use_maxcorr_bracket,
        rho=rho_val,
    )

    s_list = list(s_list)
    tasks = [(i, P_np, float(s), opts) for i, s in enumerate(s_list)]

    n = len(tasks)
    r_los_cert: List[Optional[float]] = [None]*n
    r_his_cert: List[Optional[float]] = [None]*n
    r_los: List[Optional[float]] = [None]*n
    r_his: List[Optional[float]] = [None]*n
    recs: List[Optional[Dict[str, Any]]] = [None]*n

    can_parallel = bool(workers and workers > 0 and hasattr(sys.modules.get("__main__", object()), "__file__"))
    if can_parallel:
        try:
            with ProcessPoolExecutor(max_workers=workers) as ex:
                futs = [ex.submit(_boundary_task, t) for t in tasks]
                for fu in as_completed(futs):
                    idx, lo_c, hi_c, lo, hi, rec = fu.result()
                    r_los_cert[idx] = lo_c
                    r_his_cert[idx] = hi_c
                    r_los[idx] = lo
                    r_his[idx] = hi
                    recs[idx]  = rec
        except Exception:
            # Fallback to sequential if spawning fails (e.g., interactive session)
            can_parallel = False

    if not can_parallel:
        for t in tasks:
            idx, lo_c, hi_c, lo, hi, rec = _boundary_task(t)
            r_los_cert[idx] = lo_c
            r_his_cert[idx] = hi_c
            r_los[idx] = lo
            r_his[idx] = hi
            recs[idx]  = rec

    return torch.tensor(r_los, dtype=torch.float64), torch.tensor(r_his, dtype=torch.float64), recs  # type: ignore[arg-type]
