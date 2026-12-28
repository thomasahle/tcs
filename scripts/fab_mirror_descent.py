
from __future__ import annotations
import numpy as np
from dataclasses import dataclass
from typing import Tuple, Optional, Dict

np.set_printoptions(precision=6, suppress=True)

def _safe_normalize(vec: np.ndarray, eps: float = 1e-18) -> np.ndarray:
    s = vec.sum()
    if s <= eps:
        return np.ones_like(vec) / len(vec)
    return vec / s

def weighted_Lr_norm(x: np.ndarray, P: np.ndarray, r: float) -> float:
    if r == 1.0:
        return float(np.sum(P * np.abs(x)))
    return float(np.power(np.sum(P * np.abs(x) ** r), 1.0 / r))

def weighted_Lr_normalize(x: np.ndarray, P: np.ndarray, r: float, eps: float = 1e-18) -> np.ndarray:
    n = weighted_Lr_norm(x, P, r)
    if n <= eps:
        u = np.ones_like(x)
        return u / weighted_Lr_norm(u, P, r)
    return x / n

def logsumexp(a: np.ndarray, axis=None, keepdims=False):
    a_max = np.max(a, axis=axis, keepdims=True)
    out = a_max + np.log(np.sum(np.exp(a - a_max), axis=axis, keepdims=True))
    if not keepdims:
        out = np.squeeze(out, axis=axis)
    return out

def weighted_Lr_normalize_log(u: np.ndarray, logP: np.ndarray, r: float) -> np.ndarray:
    if r == 1.0:
        logZ = logsumexp(logP + u)
        return u - logZ
    logZr = logsumexp(logP + r * u)  # log sum P_i * exp(r u_i)
    logZ = logZr / r
    return u - logZ

def sinkhorn_to_marginals(A: np.ndarray, row: np.ndarray, col: np.ndarray, 
                          max_iter: int = 10000, tol: float = 1e-12) -> np.ndarray:
    A = np.maximum(A, 1e-32)
    r = A.shape[0]; c = A.shape[1]
    u = np.ones(r)
    v = np.ones(c)
    K = A.copy()
    for _ in range(max_iter):
        Ku = K @ v
        u_new = np.where(Ku > 0, row / Ku, 0.0)
        Kv = K.T @ u_new
        v_new = np.where(Kv > 0, col / Kv, 0.0)
        delta = max(np.max(np.abs(u_new - u)), np.max(np.abs(v_new - v)))
        u, v = u_new, v_new
        if delta < tol:
            break
    scaled = (u[:, None]) * K * (v[None, :])
    return scaled

def random_joint_with_marginals(m: int, n: int, seed: int = 0) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
    rng = np.random.default_rng(seed)
    PX = rng.gamma(1.0, 1.0, size=m); PX = PX / PX.sum()
    PY = rng.gamma(1.0, 1.0, size=n); PY = PY / PY.sum()
    base = rng.gamma(1.0, 1.0, size=(m, n))
    Pc = sinkhorn_to_marginals(base, PX, PY)
    return Pc, PX, PY

def mix_and_match_marginals(PX: np.ndarray, PY: np.ndarray, alpha: float, seed: int = 1) -> np.ndarray:
    rng = np.random.default_rng(seed)
    outer = np.outer(PX, PY)
    noise = rng.gamma(1.0, 1.0, size=outer.shape)
    proto = (1 - alpha) * outer + alpha * noise
    Pf = sinkhorn_to_marginals(proto, PX, PY)
    return Pf

@dataclass
class FABMirrorOptions:
    r: float = 1.5
    s: float = 1.5
    step: str = "infinite"     # "infinite" or "finite"
    eta_x: float = 1.0
    eta_y: float = 1.0
    max_iter: int = 200
    tol: float = 1e-9
    eps: float = 1e-12
    damping: float = 1.0       # convex combination with previous iterate
    logspace: bool = False
    hardmax_smoothing: float = 1e-12

def compute_score(x: np.ndarray, y: np.ndarray, Pc: np.ndarray, Pf: np.ndarray, eps: float) -> float:
    num = x @ (Pc @ y)
    den = x @ (Pf @ y) + eps
    return float(num / den)

def compute_filters(x: np.ndarray, y: np.ndarray, Pc: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
    TQ = x * (Pc @ y); TQ = _safe_normalize(TQ)
    TU = y * (x @ Pc); TU = _safe_normalize(TU)
    return TQ, TU

def KL(p: np.ndarray, q: np.ndarray, eps: float = 1e-18) -> float:
    p = np.maximum(p, eps); q = np.maximum(q, eps)
    return float(np.sum(p * (np.log(p) - np.log(q))))

def fab_mirror_descent(Pc: np.ndarray,
                       Pf: np.ndarray,
                       PX: Optional[np.ndarray] = None,
                       PY: Optional[np.ndarray] = None,
                       opts: FABMirrorOptions = FABMirrorOptions(),
                       x0: Optional[np.ndarray] = None,
                       y0: Optional[np.ndarray] = None,
                      ) -> Dict[str, np.ndarray]:
    m, n = Pc.shape
    if PX is None or PY is None:
        PX = Pc.sum(axis=1)
        PY = Pc.sum(axis=0)
    err_rows = np.linalg.norm(Pf.sum(axis=1) - PX, 1)
    err_cols = np.linalg.norm(Pf.sum(axis=0) - PY, 1)
    if err_rows > 1e-6 or err_cols > 1e-6:
        Pf = sinkhorn_to_marginals(Pf, PX, PY)
    if x0 is None:
        x = np.ones(m);  x = weighted_Lr_normalize(x, PX, opts.r)
    else:
        x = weighted_Lr_normalize(np.asarray(x0).copy(), PX, opts.r)
    if y0 is None:
        y = np.ones(n);  y = weighted_Lr_normalize(y, PY, opts.s)
    else:
        y = weighted_Lr_normalize(np.asarray(y0).copy(), PY, opts.s)
    logPX = np.log(np.maximum(PX, opts.eps))
    logPY = np.log(np.maximum(PY, opts.eps))
    hist = []
    score_prev = compute_score(x, y, Pc, Pf, opts.eps)
    hist.append(score_prev)
    for it in range(opts.max_iter):
        my = (Pc @ y) / (np.maximum(Pf @ y, opts.eps))
        gx = my / np.maximum(PX, opts.eps)
        if opts.r == 1.0:
            if opts.step == "infinite":
                i = int(np.argmax(gx))
                x_new = np.zeros_like(x)
                x_new[i] = 1.0 / max(PX[i], opts.eps)
                if opts.hardmax_smoothing > 0:
                    x_new += opts.hardmax_smoothing / np.maximum(PX, opts.eps)
            else:
                if opts.logspace:
                    u = np.log(np.maximum(x, opts.eps))
                    u_new = u + opts.eta_x * gx
                    u_new = weighted_Lr_normalize_log(u_new, logPX, r=1.0)
                    x_new = np.exp(u_new)
                else:
                    x_new = x * np.exp(opts.eta_x * gx)
                    x_new = weighted_Lr_normalize(x_new, PX, r=1.0)
        else:
            if opts.step == "infinite":
                if opts.logspace:
                    u_new = (np.log(np.maximum(my, opts.eps)) - logPX) / (opts.r - 1.0)
                    u_new = weighted_Lr_normalize_log(u_new, logPX, r=opts.r)
                    x_new = np.exp(u_new)
                else:
                    x_new = np.power(np.maximum(gx, opts.eps), 1.0 / (opts.r - 1.0))
                    x_new = weighted_Lr_normalize(x_new, PX, r=opts.r)
            else:
                base = np.power(np.maximum(x, opts.eps), opts.r - 1.0) + opts.eta_x * gx
                base = np.maximum(base, opts.eps)
                x_new = np.power(base, 1.0 / (opts.r - 1.0))
                x_new = weighted_Lr_normalize(x_new, PX, r=opts.r)
        x = weighted_Lr_normalize(opts.damping * x_new + (1 - opts.damping) * x, PX, opts.r)
        mx = (x @ Pc) / (np.maximum(x @ Pf, opts.eps))
        gy = mx / np.maximum(PY, opts.eps)
        if opts.s == 1.0:
            if opts.step == "infinite":
                j = int(np.argmax(gy))
                y_new = np.zeros_like(y)
                y_new[j] = 1.0 / max(PY[j], opts.eps)
                if opts.hardmax_smoothing > 0:
                    y_new += opts.hardmax_smoothing / np.maximum(PY, opts.eps)
            else:
                if opts.logspace:
                    v = np.log(np.maximum(y, opts.eps))
                    v_new = v + opts.eta_y * gy
                    v_new = weighted_Lr_normalize_log(v_new, logPY, r=1.0)
                    y_new = np.exp(v_new)
                else:
                    y_new = y * np.exp(opts.eta_y * gy)
                    y_new = weighted_Lr_normalize(y_new, PY, r=1.0)
        else:
            if opts.step == "infinite":
                if opts.logspace:
                    v_new = (np.log(np.maximum(mx, opts.eps)) - logPY) / (opts.s - 1.0)
                    v_new = weighted_Lr_normalize_log(v_new, logPY, r=opts.s)
                    y_new = np.exp(v_new)
                else:
                    y_new = np.power(np.maximum(gy, opts.eps), 1.0 / (opts.s - 1.0))
                    y_new = weighted_Lr_normalize(y_new, PY, r=opts.s)
            else:
                base = np.power(np.maximum(y, opts.eps), opts.s - 1.0) + opts.eta_y * gy
                base = np.maximum(base, opts.eps)
                y_new = np.power(base, 1.0 / (opts.s - 1.0))
                y_new = weighted_Lr_normalize(y_new, PY, r=opts.s)
        y = weighted_Lr_normalize(opts.damping * y_new + (1 - opts.damping) * y, PY, opts.s)
        score = compute_score(x, y, Pc, Pf, opts.eps)
        hist.append(score)
        if abs(score - score_prev) < opts.tol:
            break
        score_prev = score
    TQ, TU = compute_filters(x, y, Pc)
    PX = Pc.sum(axis=1); PY = Pc.sum(axis=0)
    d_q = KL(TQ, PX, eps=opts.eps); d_u = KL(TU, PY, eps=opts.eps)
    return {
        "x": x, "y": y, "TQ": TQ, "TU": TU,
        "PX": PX, "PY": PY,
        "score_history": np.array(hist),
        "final_score": hist[-1],
        "d_q": d_q, "d_u": d_u
    }

# ---------------
# Self-test CLI
# ---------------
def _run_tests():
    rng = np.random.default_rng(42)
    print("=== FAB Mirror Descent: smoke tests on small random joints ===\\n")
    for (m, n) in [(2,2), (3,3)]:
        print(f\"--- Shape {m}x{n} ---\")
        Pc, PX, PY = random_joint_with_marginals(m, n, seed=rng.integers(1_000_000))
        Pf_ind = np.outer(PX, PY)
        Pf_mid = mix_and_match_marginals(PX, PY, alpha=0.3, seed=rng.integers(1_000_000))
        Pf_hard = sinkhorn_to_marginals(0.9*Pc + 0.1*np.outer(PX, PY), PX, PY)
        scenarios = [
            (\"independent far\", Pf_ind),
            (\"mildly correlated far\", Pf_mid),
            (\"near-close far (hard)\", Pf_hard),
        ]
        for label, Pf in scenarios:
            print(f\"\\nScenario: {label}\")
            opts_inf = FABMirrorOptions(r=1.6, s=1.4, step=\"infinite\", max_iter=200, tol=1e-12, logspace=False)
            out_inf = fab_mirror_descent(Pc, Pf, PX, PY, opts=opts_inf)
            print(f\"  [∞-step r>1,s>1] final ratio = {out_inf['final_score']:.6f}; d_q={out_inf['d_q']:.6f}, d_u={out_inf['d_u']:.6f}; iters={len(out_inf['score_history'])-1}\")
            opts_fin = FABMirrorOptions(r=1.6, s=1.4, step=\"finite\", eta_x=0.7, eta_y=0.7, max_iter=400, tol=1e-12, logspace=False, damping=0.9)
            out_fin = fab_mirror_descent(Pc, Pf, PX, PY, opts=opts_fin)
            print(f\"  [finite r>1,s>1] final ratio = {out_fin['final_score']:.6f}; d_q={out_fin['d_q']:.6f}, d_u={out_fin['d_u']:.6f}; iters={len(out_fin['score_history'])-1}\")
            opts_ent = FABMirrorOptions(r=1.0, s=1.5, step=\"finite\", eta_x=0.8, eta_y=0.8, max_iter=400, tol=1e-12, logspace=True, damping=0.9)
            out_ent = fab_mirror_descent(Pc, Pf, PX, PY, opts=opts_ent)
            print(f\"  [r=1 (EG), finite] final ratio = {out_ent['final_score']:.6f}; d_q={out_ent['d_q']:.6f}, d_u={out_ent['d_u']:.6f}; iters={len(out_ent['score_history'])-1}\")
            opts_hm = FABMirrorOptions(r=1.4, s=1.0, step=\"infinite\", max_iter=200, tol=1e-12, logspace=False, hardmax_smoothing=1e-10)
            out_hm = fab_mirror_descent(Pc, Pf, PX, PY, opts=opts_hm)
            print(f\"  [s=1 (hardmax), ∞-step] final ratio = {out_hm['final_score']:.6f}; d_q={out_hm['d_q']:.6f}, d_u={out_hm['d_u']:.6f}; iters={len(out_hm['score_history'])-1}\")
            opts_log = FABMirrorOptions(r=1.7, s=1.7, step=\"infinite\", max_iter=200, tol=1e-12, logspace=True)
            out_log = fab_mirror_descent(Pc, Pf, PX, PY, opts=opts_log)
            print(f\"  [log-space ∞-step] final ratio = {out_log['final_score']:.6f}; d_q={out_log['d_q']:.6f}, d_u={out_log['d_u']:.6f}; iters={len(out_log['score_history'])-1}\")
    print(\"\\nAll tests executed. Inspect ratios: they should be > 1 in easy scenarios and ≈1 in the hard case.\")

if __name__ == \"__main__\":
    _run_tests()
