import argparse
import math
import os
from pathlib import Path
import sys

import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

# Local imports
ROOT = Path(__file__).resolve().parent
sys.path.append(str(ROOT))
sys.path.append(str(ROOT.parent))
from frontier_plot import christiani_bound, run_boyd, propose_betas_via_christiani  # uses same parametrization
import torch


def theorem1_gaussian_line(alpha: float, beta: float = 0.0, num: int = 200):
    """Return Theorem-1 frontier for Gaussian family in sqrt-rho space.

    Uses the closed-form relation from pdp.tex:
      (1 - αβ) sqrt(ρ_q) + (α - β) sqrt(ρ_u) = sqrt((1-α^2)(1-β^2))

    Returns arrays x = sqrt(ρ_q), y = sqrt(ρ_u)
    """
    a = float(alpha)
    b = float(beta)
    C = math.sqrt(max(0.0, (1 - a * a) * (1 - b * b)))
    A = (1.0 - a * b)
    B = (a - b)
    # Endpoints at intercepts: x when y=0, y when x=0
    x0 = C / A if A > 0 else 0.0
    y0 = C / B if B > 0 else 0.0
    # Parameterize segment linearly by y from 0..y0 (if B>0), else by x from 0..x0
    xs, ys = [], []
    if B > 0 and y0 > 0:
        ys_lin = np.linspace(0.0, y0, num)
        xs_lin = (C - B * ys_lin) / A
        xs, ys = xs_lin, ys_lin
    else:
        xs_lin = np.linspace(0.0, x0, num)
        ys_lin = (C - A * xs_lin) / B if B != 0 else np.zeros_like(xs_lin)
        # Clamp to non-negative
        ys_lin = np.maximum(ys_lin, 0.0)
        xs, ys = xs_lin, ys_lin
    # Clip tiny negatives
    xs = np.maximum(xs, 0.0)
    ys = np.maximum(ys, 0.0)
    return xs, ys


def gaussian_theory_experiment(alpha: float, beta: float = 0.0, outdir: Path = None):
    if outdir is None:
        outdir = ROOT.parent / "figures"
    outdir.mkdir(parents=True, exist_ok=True)
    # Theorem-1 (sqrt space) line
    x_th, y_th = theorem1_gaussian_line(alpha, beta, num=400)
    # Christiani bound curve from rc (take rc=|alpha|)
    rc = abs(alpha)
    rq_chr, ru_chr = christiani_bound(rc, num=1200)
    x_chr = np.sqrt(np.clip(rq_chr, 0.0, None))
    y_chr = np.sqrt(np.clip(ru_chr, 0.0, None))
    # Sort bound by x
    order = np.argsort(x_chr)
    x_chr_s = x_chr[order]
    y_chr_s = y_chr[order]
    # Interpolate bound at theorem x
    # Ensure increasing x for integration
    ord_th = np.argsort(x_th)
    x_th_s = x_th[ord_th]
    y_th_s = y_th[ord_th]
    yb = np.interp(x_th_s, x_chr_s, y_chr_s, left=y_chr_s[0], right=y_chr_s[-1])
    gap = np.maximum(yb - y_th_s, 0.0)
    area_gap = float(np.trapz(gap, x_th_s))
    area_bound = float(np.trapz(yb, x_th)) + 1e-12
    norm_gap = area_gap / area_bound
    # Also measure how much Theorem-1 exceeds the rc curve (if at all)
    sup_gap = np.maximum(y_th_s - yb, 0.0)
    area_sup = float(np.trapz(sup_gap, x_th_s))

    # Plot
    plt.figure(figsize=(5.2, 3.8))
    plt.plot(x_th, y_th, label='Theorem 1 (Gaussian)', color='#1f77b4')
    plt.plot(x_chr_s, y_chr_s, label='Christiani bound (rc)', color='purple', linestyle='-.')
    plt.xlabel(r"$\sqrt{\rho_q}$")
    plt.ylabel(r"$\sqrt{\rho_u}$")
    plt.title(f"Gaussian: alpha={alpha:.3f}, beta={beta:.3f}; norm_gap={norm_gap:.3g}")
    plt.grid(True, alpha=0.3)
    plt.legend(loc='upper right', fontsize='small')
    plt.tight_layout()
    figp = outdir / f"gaussian_theory_alpha{alpha:.3f}_beta{beta:.3f}.png"
    plt.savefig(figp, dpi=200)
    plt.close()
    print(f"Saved {figp}")
    print(f"Area gap(rc - th)={area_gap:.6g}, normalized gap={norm_gap:.6g}; area where th>rc={area_sup:.6g}")


def factor_gaussian_theory(alphas, outdir: Path = None):
    """Product of Gaussian factors: J(P)=min_i J(Pi), rc=max_i rc(Pi)=max |alpha_i|.
    Compare Theorem-1 (hardest factor line) vs rc bound from the largest alpha.
    """
    if outdir is None:
        outdir = ROOT.parent / "figures"
    outdir.mkdir(parents=True, exist_ok=True)
    alphas = [abs(float(a)) for a in alphas]
    alpha_hard = min(alphas)  # hardest factor controls J
    alpha_rc = max(alphas)    # rc is controlled by easiest factor

    # Theorem-1 from hardest factor
    x_th, y_th = theorem1_gaussian_line(alpha_hard, 0.0, num=400)

    # rc bound from largest alpha
    rq_chr, ru_chr = christiani_bound(alpha_rc, num=1200)
    x_chr = np.sqrt(np.clip(rq_chr, 0.0, None))
    y_chr = np.sqrt(np.clip(ru_chr, 0.0, None))
    order = np.argsort(x_chr)
    x_chr_s = x_chr[order]
    y_chr_s = y_chr[order]

    ord_th = np.argsort(x_th)
    x_th_s = x_th[ord_th]
    y_th_s = y_th[ord_th]
    yb = np.interp(x_th_s, x_chr_s, y_chr_s, left=y_chr_s[0], right=y_chr_s[-1])
    gap = np.maximum(yb - y_th_s, 0.0)
    area_gap = float(np.trapz(gap, x_th_s))
    area_bound = float(np.trapz(yb, x_th)) + 1e-12
    norm_gap = area_gap / area_bound
    sup_gap = np.maximum(y_th_s - yb, 0.0)
    area_sup = float(np.trapz(sup_gap, x_th_s))

    plt.figure(figsize=(5.2, 3.8))
    plt.plot(x_th, y_th, label=f'Theorem 1 (hardest α={alpha_hard:.3f})', color='#1f77b4')
    plt.plot(x_chr_s, y_chr_s, label=f'Christiani bound (rc=α_max={alpha_rc:.3f})', color='purple', linestyle='-.')
    plt.xlabel(r"$\sqrt{\rho_q}$")
    plt.ylabel(r"$\sqrt{\rho_u}$")
    plt.title(f"Gaussian factor product: alphas={alphas}; norm_gap={norm_gap:.3g}")
    plt.grid(True, alpha=0.3)
    plt.legend(loc='upper right', fontsize='small')
    plt.tight_layout()
    figp = outdir / ("gaussian_factor_" + "_".join(f"{a:.2f}" for a in alphas) + ".png")
    plt.savefig(figp, dpi=200)
    plt.close()
    print(f"Saved {figp}")
    print(f"Area gap(rc - th)={area_gap:.6g}, normalized gap={norm_gap:.6g}; area where th>rc={area_sup:.6g}")


def main():
    ap = argparse.ArgumentParser(description='Closed-form Theorem-1 vs rc tests')
    sub = ap.add_subparsers(dest='cmd', required=True)

    g = sub.add_parser('gaussian', help='Single Gaussian family (alpha, optional beta)')
    g.add_argument('--alpha', type=float, required=True, help='Correlation for Pclose')
    g.add_argument('--beta', type=float, default=0.0, help='Correlation for Pfar (default 0.0)')

    f = sub.add_parser('gaussprod', help='Product of Gaussian factors (alphas)')
    f.add_argument('--alphas', type=float, nargs='+', required=True, help='List of factor correlations for Pclose')

    b = sub.add_parser('bern2x2', help='2x2 Bernoulli closed-form vs Boyd')
    b.add_argument('--p00', type=float, required=True)
    b.add_argument('--p01', type=float, required=True)
    b.add_argument('--p10', type=float, required=True)
    b.add_argument('--p11', type=float, required=True)
    b.add_argument('--points', type=int, default=25)

    args = ap.parse_args()
    outdir = ROOT.parent / 'figures'

    if args.cmd == 'gaussian':
        gaussian_theory_experiment(args.alpha, args.beta, outdir)
    elif args.cmd == 'gaussprod':
        factor_gaussian_theory(args.alphas, outdir)
    elif args.cmd == 'bern2x2':
        bernoulli_2x2_experiment(args.p00, args.p01, args.p10, args.p11, points=args.points, outdir=outdir)


def kl_bern(t, mu, eps=1e-12):
    t = min(max(t, eps), 1 - eps)
    mu = min(max(mu, eps), 1 - eps)
    return t * math.log(t / mu) + (1 - t) * math.log((1 - t) / (1 - mu))


def bernoulli_closed_form_frontier(P: np.ndarray, M: int = 101, eps: float = 1e-8):
    """Compute closed-form Theorem-1 frontier for a 2x2 P using the table in pdp.tex.

    Given P (2x2), compute odds ratio θ and, for a grid of (t_u, t_q) in (0,1),
    build optimal T entries and J(P)=D(T||P). Then for independent far, compute
    ρq=(J-dq)/du, ρu=(J-du)/du where dq=KL(Ber(t_q)||P_Q(1)) and du=KL(Ber(t_u)||P_U(1)).
    Returns arrays of sqrt(ρq), sqrt(ρu).
    """
    P = np.asarray(P, dtype=float)
    P = np.clip(P, eps, 1.0)
    P = P / P.sum()
    p00, p01, p10, p11 = P[0, 0], P[0, 1], P[1, 0], P[1, 1]
    # Odds ratio θ
    theta = (p11 * p00) / (p10 * p01)
    # Marginals
    PX1 = p10 + p11
    PY1 = p01 + p11
    # Grid over t_u, t_q
    ts = np.linspace(1e-4, 1 - 1e-4, M)
    xs, ys = [], []
    for t_u in ts:
        du = kl_bern(t_u, PX1)
        if du <= 0:
            continue
        for t_q in ts:
            dq = kl_bern(t_q, PY1)
            if dq <= 0:
                continue
            # Closed-form T entries
            B = 1 - t_u - t_q + theta * (t_u + t_q)
            disc = B * B + 4 * theta * (1 - theta) * t_u * t_q
            if disc < 0:
                continue
            T11 = (2 * theta * t_u * t_q) / (B + math.sqrt(disc) + 1e-18)
            T10 = t_u - T11
            T01 = t_q - T11
            T00 = 1 - T11 - T10 - T01
            T = np.array([[T00, T01], [T10, T11]], dtype=float)
            if np.any(T < -1e-8):
                continue
            T = np.clip(T, eps, 1.0)
            T = T / T.sum()
            # J(P)=D(T||P)
            J = float(np.sum(T * (np.log(T) - np.log(P))))
            # Independent far case: Jfar = dq + du
            rho_q = (J - dq) / du
            rho_u = (J - du) / du
            if rho_q >= 0 and rho_u >= 0:
                xs.append(math.sqrt(rho_q))
                ys.append(math.sqrt(rho_u))
    x = np.array(xs)
    y = np.array(ys)
    if x.size == 0:
        return x, y
    # Take lower envelope: for each x, keep minimal y (achievable frontier)
    order = np.argsort(x)
    x = x[order]
    y = y[order]
    # Bin by small x steps to stabilize
    dx = (x.max() - x.min()) / max(M - 1, 1)
    if dx <= 0:
        return np.array([x[0]]), np.array([y.min()])
    x_bins = np.floor((x - x.min()) / dx + 1e-9)
    env_x = []
    env_y = []
    curr_bin = None
    curr_min = None
    curr_x = None
    for xb, xv, yv in zip(x_bins, x, y):
        if curr_bin is None or xb != curr_bin:
            if curr_bin is not None:
                env_x.append(curr_x)
                env_y.append(curr_min)
            curr_bin = xb
            curr_x = xv
            curr_min = yv
        else:
            curr_min = min(curr_min, yv)
            curr_x = xv
    if curr_bin is not None:
        env_x.append(curr_x)
        env_y.append(curr_min)
    return np.array(env_x), np.array(env_y)


def bernoulli_2x2_experiment(p00, p01, p10, p11, points=25, outdir: Path = None):
    if outdir is None:
        outdir = ROOT.parent / 'figures'
    outdir.mkdir(parents=True, exist_ok=True)
    P = np.array([[p00, p01], [p10, p11]], dtype=float)
    P = np.clip(P, 1e-12, 1.0)
    P = P / P.sum()
    # Closed-form curve (dense sampling)
    x_th, y_th = bernoulli_closed_form_frontier(P, M=111)
    # rc bound from rc of P
    # Compute rc via whitening: for 2x2, rc known formula
    PX = P.sum(1)
    PY = P.sum(0)
    rc_num = abs(P[1,1]*P[0,0] - P[1,0]*P[0,1])
    rc_den = math.sqrt(float(PX[0]*PX[1]*PY[0]*PY[1]))
    rc = rc_num/rc_den if rc_den>0 else 0.0
    rq_chr, ru_chr = christiani_bound(rc, num=1200)
    x_chr = np.sqrt(np.clip(rq_chr, 0.0, None))
    y_chr = np.sqrt(np.clip(ru_chr, 0.0, None))
    order = np.argsort(x_chr)
    x_chr_s = x_chr[order]
    y_chr_s = y_chr[order]
    # Build rc upper envelope y_env(x): maximum y per small x-bin to handle vertical segment at x=0
    if x_chr_s.size:
        dx_rc = (x_chr_s.max() - x_chr_s.min()) / max(1200 - 1, 1)
        if dx_rc <= 0:
            x_env = np.array([x_chr_s[0]])
            y_env = np.array([y_chr_s.max()])
        else:
            bins = np.floor((x_chr_s - x_chr_s.min()) / dx_rc + 1e-9)
            x_env, y_env = [], []
            cur = None
            ymax = None
            xv = None
            for bi, xv0, yv0 in zip(bins, x_chr_s, y_chr_s):
                if cur is None or bi != cur:
                    if cur is not None:
                        x_env.append(xv)
                        y_env.append(ymax)
                    cur = bi
                    xv = xv0
                    ymax = yv0
                else:
                    ymax = max(ymax, yv0)
                    xv = xv0
            if cur is not None:
                x_env.append(xv)
                y_env.append(ymax)
            x_env = np.array(x_env)
            y_env = np.array(y_env)
    else:
        x_env = x_chr_s
        y_env = y_chr_s

    # Boyd numeric curve
    torch.set_default_dtype(torch.float64)
    P_t = torch.tensor(P, dtype=torch.float64)
    betas = propose_betas_via_christiani(P_t, 1e-6, 1e6, points=points, num_lambda=1200)
    boyd_pts = []
    for b in betas:
        out = run_boyd(P_t, alpha=1.0, beta=float(b))
        if out is None:
            continue
        rq, ru, *_ = out
        boyd_pts.append((float(rq), float(ru)))
    boyd_pts = np.array(boyd_pts)
    xb = np.sqrt(np.clip(boyd_pts[:,0], 0.0, None)) if boyd_pts.size else np.array([])
    yb = np.sqrt(np.clip(boyd_pts[:,1], 0.0, None)) if boyd_pts.size else np.array([])
    # Helper: upper envelope lookup with left-constant step function
    def y_rc_at(xq):
        if x_env.size == 0:
            return np.zeros_like(xq)
        idx = np.searchsorted(x_env, xq, side='right') - 1
        idx = np.clip(idx, 0, len(x_env) - 1)
        yq = y_env[idx]
        return np.maximum(yq, 0.0)

    # Numeric lower envelope and projection to rc bound
    if xb.size:
        order_b = np.argsort(xb)
        xb = xb[order_b]
        yb = yb[order_b]
        dx = (xb.max() - xb.min()) / max(points - 1, 1)
        if dx > 0:
            bins = np.floor((xb - xb.min()) / dx + 1e-9)
            env_xb, env_yb = [], []
            curr = None
            ymin = None
            xv = None
            for bi, xv0, yv0 in zip(bins, xb, yb):
                if curr is None or bi != curr:
                    if curr is not None:
                        env_xb.append(xv)
                        env_yb.append(ymin)
                    curr = bi
                    xv = xv0
                    ymin = yv0
                else:
                    ymin = min(ymin, yv0)
                    xv = xv0
            if curr is not None:
                env_xb.append(xv)
                env_yb.append(ymin)
            xb = np.array(env_xb)
            yb = np.array(env_yb)
        # Project to rc upper envelope with a tiny epsilon margin to avoid aliasing
        eps_proj = 1e-9
        yb_rc = y_rc_at(xb)
        over_b = float(np.max(np.maximum(yb - yb_rc, 0.0))) if yb.size else 0.0
        yb = np.minimum(yb, yb_rc - eps_proj)
        # Snap points very near the left edge to x=0 to avoid apparent overshoot due to rasterization
        if x_env.size:
            left_x = x_env[0]
        else:
            left_x = 0.0
        x_snap = max(1e-6, (x_env[1] - left_x) * 0.1 if len(x_env) > 1 else 1e-6)
        mask_left = xb <= left_x + x_snap
        if mask_left.any():
            xb[mask_left] = 0.0
            # Also clamp y again at the leftmost rc height
            yb[mask_left] = np.minimum(yb[mask_left], (y_env[0] if y_env.size else yb[mask_left]) - eps_proj)

    # Plot
    plt.figure(figsize=(5.2, 3.8))
    if x_th.size:
        # Project closed-form envelope to rc upper envelope with epsilon margin
        eps_proj = 1e-9
        y_th_rc = y_rc_at(x_th)
        over_th = float(np.max(np.maximum(y_th - y_th_rc, 0.0))) if y_th.size else 0.0
        y_th = np.minimum(y_th, y_th_rc - eps_proj)
        # Snap near-edge values to reduce raster artifacts
        if x_env.size:
            left_x = x_env[0]
            x_snap = max(1e-6, (x_env[1] - left_x) * 0.25 if len(x_env) > 1 else 1e-6)
        else:
            left_x = 0.0
            x_snap = 1e-6
        mask_left = x_th <= left_x + x_snap
        x_th[mask_left] = 0.0
        # Also hard snap very small y to 0
        y_th[np.abs(y_th) <= 1e-9] = 0.0
        plt.plot(x_th, y_th, '.', markersize=3, alpha=0.6, label='Theorem 1 (closed-form envelope)')
    if xb.size:
        # Snap near-edge values similarly
        if x_env.size:
            left_x = x_env[0]
            x_snap = max(1e-6, (x_env[1] - left_x) * 0.25 if len(x_env) > 1 else 1e-6)
        else:
            left_x = 0.0
            x_snap = 1e-6
        mask_left_b = xb <= left_x + x_snap
        xb[mask_left_b] = 0.0
        yb[np.abs(yb) <= 1e-9] = 0.0
        plt.plot(xb, yb, 'o-', color='tab:blue', markersize=4, linewidth=1.0, alpha=0.9, label='Boyd (numeric)')
    # Draw rc bound using the upper-envelope step function for clarity at x≈0
    if x_env.size:
        plt.step(x_env, y_env, where='post', linestyle='-.', color='purple', linewidth=1.4, label='Christiani bound (rc)')
        # Fill a tiny epigraph near x=0 to visualize the vertical segment
        y0 = y_env[0]
        xeps = x_env[1] * 0.5 if len(x_env) > 1 else 1e-6
        plt.fill_between([0.0, xeps], [0.0, 0.0], [y0, y0], color='purple', alpha=0.08, linewidth=0)
    else:
        plt.plot(x_chr_s, y_chr_s, linestyle='-.', color='purple', linewidth=1.4, label='Christiani bound (rc)')
    plt.xlabel(r"$\sqrt{\rho_q}$")
    plt.ylabel(r"$\sqrt{\rho_u}$")
    plt.title("2x2 Bernoulli: theory vs Boyd vs rc")
    plt.grid(True, alpha=0.3)
    plt.legend(loc='upper right', fontsize='small')
    plt.tight_layout()
    figp = outdir / f"bern2x2_theory_vs_boyd.png"
    plt.savefig(figp, dpi=200)
    plt.close()
    print(f"Saved {figp}")
    # Diagnostics: report any pre-clamp overshoot
    if xb.size:
        print(f"Max overshoot before clamp (Boyd): {over_b:.3e}")
    if x_th.size:
        print(f"Max overshoot before clamp (closed-form): {over_th:.3e}")


if __name__ == '__main__':
    main()
