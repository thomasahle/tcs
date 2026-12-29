import argparse
import math
import time
from typing import Tuple, Optional

import numpy as np
import torch
import torch.nn.functional as F

from boyd import logboyd, _epsilon_simplex_points
from distributions import max_correlation


@torch.no_grad()
def compute_hc_band_alpha_beta(
    P: torch.Tensor,
    n_directions: int = 24,
    threshold: float = -1e-4,
    logboyd_tol: float = 1e-5,
    max_bisect_iter: int = 30,
    iterations: int = 12,
    batch_size: int = 64,
    init: str = 'net',
    seed: Optional[int] = 0,
):
    """Return (alpha, beta) band via logboyd bisection between r+s=1 and rho-curve.

    All computations are in alpha,beta ∈ (0,1]. Uses a single reusable g_init.
    """
    P = P.to(dtype=torch.float64)
    P = P / P.sum()
    rho = float(max_correlation(P))
    rho2 = rho * rho

    def beta_rho(alpha: float) -> float:
        denom = (1.0 - alpha) + alpha * rho2
        return (1.0 - alpha) / denom if denom > 1e-18 else float('nan')

    # Precompute init
    y_size = P.shape[1]
    if init == 'random':
        rng = torch.Generator().manual_seed(0 if seed is None else seed)
        g_init = torch.randn(batch_size, y_size, dtype=torch.float64, generator=rng)
        g_init = F.log_softmax(g_init, dim=1)
    else:
        eps_net = _epsilon_simplex_points(y_size, batch_size)
        g_init = torch.log(torch.clamp(eps_net, min=1e-300))
        g_init = g_init - torch.logsumexp(g_init, dim=1, keepdim=True)

    thetas = np.linspace(0.02, math.pi/2 - 0.02, n_directions)
    alpha_band: list[float] = []
    beta_band: list[float] = []

    for theta in thetas:
        a_dir = math.cos(theta)
        b_dir = math.sin(theta)

        # Brackets
        t_left = 1.0 / max(1e-12, (a_dir + b_dir))
        eps = 1e-9
        t_hi_bound = min((1.0 - eps) / max(a_dir, eps), (1.0 - eps) / max(b_dir, eps))

        def gfun(t: float) -> float:
            return b_dir * t - beta_rho(a_dir * t)

        t_lo = max(t_left, eps)
        t_hi = max(t_hi_bound, t_lo + 1e-6)
        g_lo = gfun(t_lo)
        g_hi = gfun(t_hi)
        if math.isfinite(g_lo) and math.isfinite(g_hi) and g_lo * g_hi <= 0:
            # Root-find right bracket against rho curve
            for _ in range(60):
                tm = 0.5 * (t_lo + t_hi)
                gm = gfun(tm)
                if not math.isfinite(gm):
                    break
                if abs(gm) < 1e-10:
                    t_hi = tm
                    break
                if g_lo * gm <= 0:
                    t_hi = tm
                    g_hi = gm
                else:
                    t_lo = tm
                    g_lo = gm
            t_right = t_hi
        else:
            t_right = t_hi_bound

        t_min = t_left
        t_max = max(t_right, t_min + 1e-6)

        # Bisection for logboyd ~ threshold
        for _ in range(max_bisect_iter):
            tm = 0.5 * (t_min + t_max)
            a_mid = a_dir * tm
            b_mid = b_dir * tm
            val = float(logboyd(P, a_mid, b_mid, its=iterations, batch_size=batch_size, init=init, seed=seed, g_init=g_init, early_stop_on_gt_one=True))
            if abs(val - threshold) < logboyd_tol:
                t_min = t_max = tm
                break
            if val > threshold:
                t_min = tm
            else:
                t_max = tm

        t_final = 0.5 * (t_min + t_max)
        alpha_band.append(a_dir * t_final)
        beta_band.append(b_dir * t_final)

    a = np.array(alpha_band, dtype=float)
    b = np.array(beta_band, dtype=float)
    # Sort descending alpha and dedupe
    idx = np.argsort(-a)
    a = a[idx]; b = b[idx]
    keep = [0]
    for i in range(1, len(a)):
        if abs(a[i] - a[keep[-1]]) > 1e-6 or abs(b[i] - b[keep[-1]]) > 1e-6:
            keep.append(i)
    return a[keep], b[keep], rho


def areas_against_bounds(alpha: np.ndarray, beta: np.ndarray, rho: float) -> Tuple[float, float]:
    """Return (area_red_to_true, area_true_to_rho) using trapezoids over alpha."""
    if alpha.size < 2:
        return 0.0, 0.0
    order = np.argsort(alpha)
    a = alpha[order]
    b = beta[order]
    beta_red = 1.0 - a
    rho2 = rho * rho
    beta_rho = (1.0 - a) / (1.0 - a + a * rho2 + 1e-18)

    def trapz_pos(x, y_top, y_bot):
        dy = np.maximum(0.0, y_top - y_bot)
        return float(np.trapz(dy, x))

    return trapz_pos(a, b, beta_red), trapz_pos(a, beta_rho, b)


def gen_constructive(n: int, m: int, K: int, eta: float, seed: Optional[int] = None) -> torch.Tensor:
    rng = np.random.default_rng(seed)
    A = np.zeros((n, m), dtype=np.float64)
    for _ in range(K):
        u = rng.integers(0, 2, size=n) * 2 - 1
        u = u - u.mean()
        un = np.linalg.norm(u) + 1e-12
        u = u / un
        v = rng.integers(0, 2, size=m) * 2 - 1
        v = v - v.mean()
        vn = np.linalg.norm(v) + 1e-12
        v = v / vn
        A += np.outer(u, v)
    X = eta * A
    P = torch.tensor(np.exp(X), dtype=torch.float64)
    P /= P.sum()
    return P


def spectral_spread(P: torch.Tensor, eps: float = 1e-12) -> float:
    PX = P.sum(dim=1)
    PY = P.sum(dim=0)
    sqrt_PX = torch.clamp(PX, min=eps).sqrt().unsqueeze(1)
    sqrt_PY = torch.clamp(PY, min=eps).sqrt().unsqueeze(0)
    Q = P / (sqrt_PX * sqrt_PY)
    s = torch.linalg.svdvals(Q)
    if s.numel() < 3:
        return 0.0
    sigma2_sq = float(s[1].item() ** 2)
    if sigma2_sq < eps:
        return 0.0
    higher = float(torch.sum(s[2:] ** 2).item())
    return higher / sigma2_sq


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--size', type=int, default=6)
    ap.add_argument('--iters', type=int, default=12)
    ap.add_argument('--batch', type=int, default=64)
    ap.add_argument('--dirs', type=int, default=24)
    ap.add_argument('--time', type=int, default=60, help='time budget in seconds')
    ap.add_argument('--target_ratio', type=float, default=0.2)
    ap.add_argument('--seed0', type=int, default=0)
    args = ap.parse_args()

    n = m = int(args.size)
    best = None
    start = time.time()
    seed = args.seed0

    # Sweep grid of K, eta while under time budget
    Ks = [24, 32, 48, 64]
    Etas = [0.06, 0.10, 0.14, 0.18]
    THS = [-1e-4, -5e-5, -1e-5, -5e-6, -1e-6, -1e-7, -1e-8]

    tried = 0
    while time.time() - start < args.time:
        for K in Ks:
            for eta in Etas:
                if time.time() - start >= args.time:
                    break
                P = gen_constructive(n, m, K=K, eta=eta, seed=seed)
                seed += 1
                tried += 1
                sp = spectral_spread(P)
                for th in THS:
                    a, b, rho = compute_hc_band_alpha_beta(P, n_directions=args.dirs,
                                                           iterations=args.iters, batch_size=args.batch,
                                                           init='net', seed=seed, threshold=th)
                    area_red, area_rho = areas_against_bounds(a, b, rho)
                    ratio = area_red / max(area_rho, 1e-12)
                    print(f"K={K} eta={eta:.3f} rho={rho:.3f} spread={sp:.3f} th={th:.0e} areas: red->true={area_red:.4f}, true->rho={area_rho:.4f}, ratio={ratio:.3f}")
                    if best is None or ratio < best['ratio']:
                        best = dict(P=P, a=a, b=b, rho=rho, spread=sp, area_red=area_red, area_rho=area_rho, ratio=ratio, K=K, eta=eta, th=th)
                    if ratio <= args.target_ratio:
                        duration = time.time() - start
                        print(f"Found candidate under target in {duration:.1f}s after {tried} tries: K={K}, eta={eta:.3f}, th={th:.0e}, ratio={ratio:.3f}")
                        print(f"Areas: red->true={area_red:.6f}, true->rho={area_rho:.6f}, rho={rho:.4f}, spread={sp:.3f}")
                        return

    if best is not None:
        print(f"Best found (time budget {args.time}s): K={best['K']} eta={best['eta']:.3f} rho={best['rho']:.3f} spread={best['spread']:.3f}")
        print(f"Areas: red->true={best['area_red']:.6f}, true->rho={best['area_rho']:.6f}, ratio={best['ratio']:.3f}")
    else:
        print("No candidate evaluated.")


if __name__ == '__main__':
    main()
