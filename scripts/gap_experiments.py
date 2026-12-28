import argparse
import os
from concurrent.futures import ProcessPoolExecutor, as_completed
from typing import Tuple, List, Dict
import time
from concurrent.futures import TimeoutError as FuturesTimeout

import numpy as np
import torch
import sys
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

# Ensure local package imports work when running directly
ROOT = Path(__file__).resolve().parent
sys.path.append(str(ROOT))
sys.path.append(str(ROOT.parent))

# Local imports
from distributions import randomP, mutual_information, max_correlation
from boyd import boyd2
from frontier_plot import (
    propose_betas_via_christiani,
    beta_range_from_radii,
    christiani_bound,
    compute_rho_torch,
    likelihood_radii,
)


def normalized_mi(P: torch.Tensor, eps: float = 1e-12) -> float:
    Pc = torch.clamp(P, min=eps)
    Hxy = -torch.sum(Pc * torch.log(Pc))
    mi = mutual_information(P)
    return float(mi / Hxy) if Hxy > eps else 0.0


def metrics_on_P(P: torch.Tensor) -> Dict[str, float]:
    PX = P.sum(dim=1)
    PY = P.sum(dim=0)

    eps = 1e-12
    Pc = torch.clamp(P, min=eps)
    PXc = torch.clamp(PX, min=eps)
    PYc = torch.clamp(PY, min=eps)

    Hxy = float(-torch.sum(Pc * torch.log(Pc)))
    Hx = float(-torch.sum(PXc * torch.log(PXc)))
    Hy = float(-torch.sum(PYc * torch.log(PYc)))
    mi = float(mutual_information(P))
    nmi = mi / Hxy if Hxy > eps else 0.0
    rc = float(max_correlation(P))

    # Frobenius energy (sparsity proxy)
    frob = float(torch.sum(P ** 2))

    # Marginal imbalance vs uniform (KL to uniform)
    n, m = P.shape
    unif_x = torch.full_like(PXc, 1.0 / n)
    unif_y = torch.full_like(PYc, 1.0 / m)
    klx = float(torch.sum(PXc * (torch.log(PXc) - torch.log(unif_x))))
    kly = float(torch.sum(PYc * (torch.log(PYc) - torch.log(unif_y))))

    # SVD spectrum of Q = P / sqrt(PX PY)
    Q = P / (torch.outer(PXc, PYc) ** 0.5)
    # Use economical SVD
    U, S, Vh = torch.linalg.svd(Q)
    # S[0] typically ~1 (constant mode); rc ~ S[1]
    s2 = float(S[1]) if S.numel() > 1 else 0.0
    s3 = float(S[2]) if S.numel() > 2 else 0.0
    tail_l1 = float(S[2:].sum()) if S.numel() > 2 else 0.0
    tail_l2 = float(torch.sum(S[2:] ** 2)) if S.numel() > 2 else 0.0

    # Max-correlation vectors norms (concentration proxy)
    rc_val, (f_mc, g_mc) = max_correlation(P, return_vectors=True)
    kappa_f = float((torch.max(torch.abs(f_mc)) / torch.linalg.norm(f_mc)) ** 2)
    kappa_g = float((torch.max(torch.abs(g_mc)) / torch.linalg.norm(g_mc)) ** 2)

    # Likelihood radii
    L_Y, L_X = likelihood_radii(P)

    # Marginal concentration (Simpson/HHI indices)
    HHI_X = float(torch.sum(PXc ** 2))
    HHI_Y = float(torch.sum(PYc ** 2))

    # Variation across conditional channels (average TV distance)
    # Columns: K(x|y)
    K_cols = P / PYc.unsqueeze(0)  # (n, m)
    mcols = K_cols.shape[1]
    tv_col_sum, tv_col_cnt = 0.0, 0
    for j in range(mcols):
        for k in range(j + 1, mcols):
            tv_col_sum += 0.5 * float(torch.sum(torch.abs(K_cols[:, j] - K_cols[:, k])))
            tv_col_cnt += 1
    TV_cols = tv_col_sum / tv_col_cnt if tv_col_cnt > 0 else 0.0

    # Rows: K(y|x)
    K_rows = P / PXc.unsqueeze(1)  # (n, m)
    nrows = K_rows.shape[0]
    tv_row_sum, tv_row_cnt = 0.0, 0
    for i in range(nrows):
        for k in range(i + 1, nrows):
            tv_row_sum += 0.5 * float(torch.sum(torch.abs(K_rows[i, :] - K_rows[k, :])))
            tv_row_cnt += 1
    TV_rows = tv_row_sum / tv_row_cnt if tv_row_cnt > 0 else 0.0

    # Derived asymmetry features
    ENT_DIFF = Hx - Hy
    nrmHx = Hx / (np.log(n) if n > 1 else 1.0)
    nrmHy = Hy / (np.log(m) if m > 1 else 1.0)
    NENT_DIFF = nrmHx - nrmHy

    return {
        "Hxy": Hxy,
        "Hx": Hx,
        "Hy": Hy,
        "ENT_DIFF": ENT_DIFF,
        "NENT_DIFF": NENT_DIFF,
        "MI": mi,
        "NMI": nmi,
        "rc": rc,
        "frob": frob,
        "KLX_unif": klx,
        "KLY_unif": kly,
        "KL_DIFF": klx - kly,
        "sv2": s2,
        "sv3": s3,
        "sv_tail_l1": tail_l1,
        "sv_tail_l2": tail_l2,
        "kappa_f": kappa_f,
        "kappa_g": kappa_g,
        "KAPPA_DIFF": kappa_f - kappa_g,
        "L_Y": float(L_Y),
        "L_X": float(L_X),
        "L_sum": float(L_Y + L_X),
        "L_ratio": float((L_Y / L_X) if L_X > 0 else 0.0),
        "HHI_X": HHI_X,
        "HHI_Y": HHI_Y,
        "TV_cols": TV_cols,
        "TV_rows": TV_rows,
        "HHI_DIFF": HHI_X - HHI_Y,
        "TV_DIFF": TV_cols - TV_rows,
        "n": float(n),
        "m": float(m),
    }


def run_boyd_fast(P: torch.Tensor, beta: float, its: int, reps: int, ag_only: bool = False):
    # Light-weight version of frontier_plot.run_boyd with fewer iterations
    configs = [dict(ag=True, its=its, reps=reps)] if ag_only else [
        dict(ag=True, its=its, reps=reps),
        dict(ag=False, its=its, reps=reps),
    ]
    for cfg in configs:
        T, _ = boyd2(P, alpha=1.0, beta=float(beta), **cfg)
        if torch.isnan(T).any():
            continue
        result = compute_rho_torch(P, T)
        if result is not None:
            TX = T.sum(dim=1).detach().cpu().numpy()
            TY = T.sum(dim=0).detach().cpu().numpy()
            rho_q, rho_u = result
            return float(rho_q), float(rho_u), TX, TY
    return None


def _eval_beta_worker(args_tuple):
    P_arr, beta, its, reps, ag_only = args_tuple
    try:
        torch.set_default_dtype(torch.float64)
        try:
            torch.set_num_threads(1)
        except Exception:
            pass
        P = torch.tensor(P_arr, dtype=torch.float64)
        out = run_boyd_fast(P, beta=float(beta), its=its, reps=reps, ag_only=ag_only)
        if out is None:
            return None
        rho_q, rho_u, TQ, TU = out
        return float(beta), rho_q, rho_u, TQ, TU
    except Exception:
        return None


def curve_gap(P: torch.Tensor, points: int, workers: int, its: int, reps: int,
              use_sqrt: bool, ag_only: bool = False) -> Tuple[float, Dict[str, float]]:
    # Compute theory-based bracket and proposal betas
    beta_lo_lr, beta_hi_lr = beta_range_from_radii(P, R0=1e4)
    rc = float(max_correlation(P))
    rc2 = rc * rc
    pad_rc = 1e3
    beta_lo_rc = max((rc2 / pad_rc) if rc2 > 0 else 0.0, 1e-6)
    beta_hi_rc = min(((1.0 / rc2) * pad_rc) if rc2 > 0 else 1e6, 1e6)
    beta_lo = min(beta_lo_lr, beta_lo_rc)
    beta_hi = max(beta_hi_lr, beta_hi_rc)
    if not (beta_hi > beta_lo):
        beta_hi = beta_lo * 1e3
    betas = propose_betas_via_christiani(P, beta_lo, beta_hi, points=points, num_lambda=1200)

    P_arr = P.detach().cpu().numpy()
    jobs = [(P_arr, float(b), its, reps, ag_only) for b in betas]

    # Parallel beta evaluation
    results = []
    if workers > 1:
        with ProcessPoolExecutor(max_workers=workers) as ex:
            futures = [ex.submit(_eval_beta_worker, job) for job in jobs]
            for fut in as_completed(futures):
                out = fut.result()
                if out is not None:
                    results.append(out)
    else:
        for job in jobs:
            out = _eval_beta_worker(job)
            if out is not None:
                results.append(out)

    if not results:
        return float('nan'), {}

    # Sort by rho_q ascending
    results.sort(key=lambda t: t[1])
    rho_q = np.array([r[1] for r in results])
    rho_u = np.array([r[2] for r in results])

    # Transform axes
    if use_sqrt:
        x = np.sqrt(np.clip(rho_q, 0.0, None))
        y = np.sqrt(np.clip(rho_u, 0.0, None))
    else:
        x = rho_q
        y = rho_u

    # Christiani bound curve
    rho_q_chr, rho_u_chr = christiani_bound(rc, num=1200)
    if use_sqrt:
        x_chr = np.sqrt(np.clip(rho_q_chr, 0.0, None))
        y_chr = np.sqrt(np.clip(rho_u_chr, 0.0, None))
    else:
        x_chr = rho_q_chr
        y_chr = rho_u_chr

    # Interpolate bound at theorem x
    # Ensure monotonic increasing x_chr for interpolation: lam already monotone
    # but x_chr may not be strictly monotone; sort by x
    order_chr = np.argsort(x_chr)
    x_chr_s = x_chr[order_chr]
    y_chr_s = y_chr[order_chr]
    yb = np.interp(x, x_chr_s, y_chr_s, left=y_chr_s[0], right=y_chr_s[-1])

    # Gap metrics
    # Clamp negative gaps to zero (in case of minor numerical exceedance)
    gap = np.maximum(yb - y, 0.0)
    # Area gap over x domain using trapezoidal integration
    area_gap = float(np.trapz(gap, x))
    # Area under bound for normalization
    area_bound = float(np.trapz(np.maximum(y_chr_s[np.searchsorted(x_chr_s, x[0], side='left'):np.searchsorted(x_chr_s, x[-1], side='right')],0.0),
                                 x[np.argsort(x)])) if len(x) > 1 else max(yb[0],0.0)
    # Average vertical gap normalized by x-span
    xspan = float(x[-1] - x[0]) if len(x) > 1 else 1.0
    avg_gap = area_gap / xspan
    # Normalized area gap by area under bound segment
    norm_gap = area_gap / (area_bound + 1e-12)
    # Max vertical gap
    max_gap = float(np.max(gap))
    # Mean log-ratio (avoid log(0) by epsilon)
    eps = 1e-12
    mean_log_ratio = float(np.mean(np.log((yb + eps) / (y + eps))))

    return avg_gap, {
        "area_gap": area_gap,
        "area_bound": area_bound,
        "norm_gap": norm_gap,
        "max_gap": max_gap,
        "avg_gap": avg_gap,
        "mean_log_ratio": mean_log_ratio,
    }


def corrcoef(x: np.ndarray, y: np.ndarray) -> float:
    if x.size < 2:
        return float('nan')
    return float(np.corrcoef(x, y)[0, 1])


def rankdata(a: np.ndarray) -> np.ndarray:
    # Simple average-rank implementation for ties
    sorter = np.argsort(a)
    inv = np.empty_like(sorter)
    inv[sorter] = np.arange(len(a))
    a_sorted = a[sorter]
    obs = np.r_[True, a_sorted[1:] != a_sorted[:-1]]
    dense_rank = np.cumsum(obs) - 1
    counts = np.bincount(dense_rank)
    csum = np.cumsum(counts)
    ranks = (csum[dense_rank] + csum[dense_rank] - counts[dense_rank] + 1) / 2.0
    return ranks[inv]


def spearmanr(x: np.ndarray, y: np.ndarray) -> float:
    rx = rankdata(x)
    ry = rankdata(y)
    return corrcoef(rx, ry)


def partial_corr(x: np.ndarray, y: np.ndarray, z: np.ndarray) -> float:
    """Linear partial correlation between x and y controlling for z."""
    # Remove NaNs
    mask = np.isfinite(x) & np.isfinite(y) & np.isfinite(z)
    x, y, z = x[mask], y[mask], z[mask]
    if x.size < 3:
        return float('nan')
    # Regress out z
    Z = np.c_[np.ones_like(z), z]
    bx, *_ = np.linalg.lstsq(Z, x, rcond=None)
    by, *_ = np.linalg.lstsq(Z, y, rcond=None)
    rx = x - Z @ bx
    ry = y - Z @ by
    return corrcoef(rx, ry)


def main():
    ap = argparse.ArgumentParser(description="Explore predictors for Theorem-1 vs Christiani gap")
    ap.add_argument("--num", type=int, default=30, help="Number of random matrices P to sample")
    ap.add_argument("--n", type=int, default=3, help="Square size n (n x n)")
    ap.add_argument("--alpha_low", type=float, default=0.3, help="Min Dirichlet alpha (log-uniform)")
    ap.add_argument("--alpha_high", type=float, default=3.0, help="Max Dirichlet alpha (log-uniform)")
    ap.add_argument("--family", type=str, default="dirichlet", choices=["dirichlet","diagmixed"], help="Sampling family for P")
    ap.add_argument("--diag_weight", type=float, default=None, help="Diagonal weight for diagmixed family (None=random in (0,1))")
    ap.add_argument("--points", type=int, default=15, help="Frontier points per P (default: 15)")
    ap.add_argument("--workers", type=int, default=os.cpu_count(), help="Parallel workers per P")
    ap.add_argument("--outer_workers", type=int, default=1, help="Parallel workers across different P")
    ap.add_argument("--its", type=int, default=20, help="Boyd inner iterations per rep (fast)")
    ap.add_argument("--reps", type=int, default=30, help="Boyd reps per beta (fast)")
    ap.add_argument("--sqrt", action="store_true", help="Use sqrt axis transform for gap measure")
    ap.add_argument("--ag-only", action="store_true", help="Use only ag=True initialization for speed")
    ap.add_argument("--fast", action="store_true", help="Shortcut: points=11, its=15, reps=20, ag-only")
    ap.add_argument("--timeout-per-P", type=float, default=60.0, help="Timeout (s) per P in outer parallel loop")
    ap.add_argument("--plot", action="store_true", help="Generate scatter plots for top predictors vs gap")
    ap.add_argument("--plot-topk", type=int, default=6, help="Number of top predictors to plot")
    ap.add_argument("--plot-target", type=str, default='avg', choices=['avg','norm'], help="Plot avg or normalized gap")
    ap.add_argument("--seed", type=int, default=123, help="Random seed")
    args = ap.parse_args()

    rng = np.random.default_rng(args.seed)
    results = []

    def run_one(idx: int):
        # Build P from chosen family
        if args.family == "dirichlet":
            a = float(np.exp(rng.uniform(np.log(args.alpha_low), np.log(args.alpha_high))))
            P = torch.distributions.Dirichlet(a * torch.ones(args.n * args.n, dtype=torch.float64)).sample().reshape(args.n, args.n)
            fam_info = {"alpha": a}
        elif args.family == "diagmixed":
            n = args.n
            # random diagonal weights and a uniform background
            w = torch.distributions.Dirichlet(torch.ones(n, dtype=torch.float64)).sample()
            D = torch.zeros((n, n), dtype=torch.float64)
            for i in range(n):
                D[i, i] = w[i]
            U = torch.full((n, n), 1.0 / (n * n), dtype=torch.float64)
            # choose mix in (0,1)
            if args.diag_weight is None:
                mix = float(rng.uniform(0.0, 1.0))
            else:
                mix = float(args.diag_weight)
            P = (1 - mix) * D + mix * U
            fam_info = {"mix": mix}
        else:
            raise ValueError("Unknown family")
        # Compute metrics and gap
        mets = metrics_on_P(P)
        avg_gap, gap_all = curve_gap(P, points=args.points, workers=args.workers, its=args.its, reps=args.reps, use_sqrt=args.sqrt, ag_only=args.ag_only)
        rec = {"idx": idx, **fam_info, **mets, **gap_all, "avg_gap": avg_gap}
        return rec

    # Apply fast preset if requested
    if args.fast:
        args.points = 11
        args.its = 15
        args.reps = 20
        args.ag_only = True

    if args.outer_workers > 1:
        with ProcessPoolExecutor(max_workers=args.outer_workers) as ex:
            futs = [ex.submit(run_one, i) for i in range(args.num)]
            for fut in as_completed(futs):
                try:
                    results.append(fut.result(timeout=args.timeout_per_P))
                except FuturesTimeout:
                    continue
                except Exception:
                    pass
    else:
        for i in range(args.num):
            try:
                results.append(run_one(i))
            except Exception:
                pass

    if not results:
        print("No results produced.")
        return

    # Aggregate and compute correlations
    keys = list(results[0].keys())
    # Focus targets
    target = np.array([r["avg_gap"] for r in results], dtype=np.float64)
    target_norm = np.array([r.get("norm_gap", np.nan) for r in results], dtype=np.float64)

    def arr(k):
        return np.array([r[k] for r in results], dtype=np.float64)

    predictors = [
        "NMI", "MI", "rc", "Hxy", "Hx", "Hy",
        "ENT_DIFF", "NENT_DIFF",
        "frob", "KLX_unif", "KLY_unif", "sv2", "sv3",
        "KL_DIFF", "sv_tail_l1", "sv_tail_l2", "kappa_f", "kappa_g", "KAPPA_DIFF",
        "L_X", "L_Y", "L_sum", "L_ratio", "HHI_X", "HHI_Y", "HHI_DIFF", "TV_cols", "TV_rows", "TV_DIFF",
    ]

    print("\nPredictor correlations with avg_gap (Pearson, Spearman):")
    rows = []
    for k in predictors:
        x = arr(k)
        pr = corrcoef(x, target)
        sr = spearmanr(x, target)
        rows.append((k, pr, sr))
    rows.sort(key=lambda t: -abs(t[1]))
    for k, pr, sr in rows:
        print(f"  {k:10s}  Pearson={pr:+.3f}  Spearman={sr:+.3f}")

    # Also report correlations with normalized gap
    print("\nPredictor correlations with norm_gap (Pearson, Spearman):")
    rows2 = []
    for k in predictors:
        x = arr(k)
        pr = corrcoef(x, target_norm)
        sr = spearmanr(x, target_norm)
        rows2.append((k, pr, sr))
    rows2.sort(key=lambda t: -abs(t[1]) if np.isfinite(t[1]) else -np.inf)
    for k, pr, sr in rows2:
        print(f"  {k:10s}  Pearson={pr:+.3f}  Spearman={sr:+.3f}")

    # Partial correlations controlling for rc (maximal correlation)
    rc_arr = arr("rc")
    print("\nPartial correlations with avg_gap controlling for rc:")
    for k in ["kappa_f","kappa_g","sv3","sv_tail_l2","L_Y","L_X","KLX_unif","KLY_unif","Hx","Hy"]:
        x = arr(k)
        pc = partial_corr(x, target, rc_arr)
        print(f"  {k:10s}  partial(r|rc)={pc:+.3f}")

    # Simple OLS regression: avg_gap ~ rc + kappa_f + KLX_unif + L_X + L_Y (+ bias)
    print("\nOLS (standardized) regression for avg_gap:")
    X_keys = ["rc", "kappa_f", "KLX_unif", "L_X", "L_Y"]
    X = np.column_stack([arr(k) for k in X_keys])
    # Standardize
    mu = X.mean(axis=0)
    sd = X.std(axis=0) + 1e-12
    Xs = (X - mu) / sd
    y = target
    ymu, ysd = y.mean(), y.std() + 1e-12
    ys = (y - ymu) / ysd
    # Add bias term
    Xd = np.column_stack([np.ones(len(ys)), Xs])
    beta, *_ = np.linalg.lstsq(Xd, ys, rcond=None)
    yhat = Xd @ beta
    r2 = 1.0 - float(np.sum((ys - yhat) ** 2) / np.sum((ys - ys.mean()) ** 2))
    print(f"  R^2={r2:.3f}  Coefs:(bias,{','.join(X_keys)}) = {beta}")

    # Optional scatter plots for top predictors vs gap
    if getattr(args, 'plot', False):
        outdir = ROOT / "data" / "plots"
        outdir.mkdir(parents=True, exist_ok=True)
        # Rank by |Pearson| with avg gap target
        ranking = sorted([(k, abs(corrcoef(arr(k), target))) for k in predictors], key=lambda t: -t[1])
        topk = min(getattr(args, 'plot_topk', 6), len(ranking))
        for i in range(topk):
            k = ranking[i][0]
            x = arr(k)
            y = target if getattr(args, 'plot_target', 'avg') == 'avg' else target_norm
            plt.figure(figsize=(4.0, 3.0))
            plt.scatter(x, y, s=14, alpha=0.7)
            # Linear fit
            try:
                A = np.c_[np.ones_like(x), x]
                beta, *_ = np.linalg.lstsq(A, y, rcond=None)
                xs = np.linspace(np.min(x), np.max(x), 100)
                ys = beta[0] + beta[1] * xs
                plt.plot(xs, ys, color='tab:red', linewidth=1.4, alpha=0.9)
            except Exception:
                pass
            plt.xlabel(k)
            plt.ylabel('avg_gap' if getattr(args, 'plot_target', 'avg') == 'avg' else 'norm_gap')
            plt.title(f"{k} vs {getattr(args, 'plot_target', 'avg')}")
            fn = outdir / f"gap_scatter_{getattr(args, 'plot_target', 'avg')}_{i+1}_{k}.png"
            plt.tight_layout()
            plt.savefig(fn, dpi=160)
            plt.close()
        print(f"Saved {topk} scatter plots to {outdir}/")

    # Save CSV for deeper analysis
    data_dir = ROOT / "data"
    os.makedirs(data_dir, exist_ok=True)
    import csv
    outp = os.path.join(str(data_dir), "gap_experiment.csv")
    with open(outp, "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=sorted(results[0].keys()))
        w.writeheader()
        for r in results:
            w.writerow(r)
    print(f"\nWrote {len(results)} rows to {outp}")


if __name__ == "__main__":
    main()
