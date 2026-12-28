#!/usr/bin/env python3
"""
Bayesian optimization over 3x3 probability matrices P to minimize
  ratio = Area(red → true) / Area(true → max-corr),
where "true" is the logboyd-net-bisect band in (alpha, beta).

Usage examples:
  python3 bo_search_P.py --calls 100 --seed 0
  python3 bo_search_P.py --calls 200 --dirs 24 --iters 14 --batch 128 \
                         --thresholds -1e-5,-5e-6,-1e-6

Results: prints best ratio found and the corresponding P.
Optionally saves to scripts/data/best_P_bo.npz
"""
import argparse
import math
import sys
from typing import Optional, Sequence

import numpy as np
import torch

from sweep_true_areas import (
    compute_hc_band_alpha_beta,
    areas_against_bounds,
)
from pathlib import Path

DATA_DIR = Path(__file__).resolve().parent / "data"


def softmax_to_P(w: np.ndarray, n: int = 3, m: int = 3) -> torch.Tensor:
    w = w.astype(np.float64)
    w = w - w.max()  # stabilize
    e = np.exp(w)
    e = e / e.sum()
    P = torch.tensor(e.reshape(n, m), dtype=torch.float64)
    return P


def eval_ratio(
    P: torch.Tensor,
    dirs: int,
    iters: int,
    batch: int,
    thresholds: Sequence[float],
    seed: Optional[int] = 0,
) -> tuple[float, float, float]:
    """Evaluate (ratio, area_red, area_rho) using best threshold from list."""
    best_ratio = float("inf")
    best_pair = (float("inf"), float("inf"))
    for th in thresholds:
        a, b, rho = compute_hc_band_alpha_beta(
            P, n_directions=dirs, iterations=iters, batch_size=batch,
            init='net', seed=seed, threshold=th,
        )
        area_red, area_rho = areas_against_bounds(a, b, rho)
        if area_rho <= 1e-12:
            ratio = float("inf")
        else:
            ratio = area_red / area_rho
        if ratio < best_ratio:
            best_ratio = ratio
            best_pair = (area_red, area_rho)
    return best_ratio, best_pair[0], best_pair[1]


def try_import_skopt():
    try:
        from skopt import gp_minimize
        from skopt.space import Real
        from skopt.utils import use_named_args
        return gp_minimize, Real, use_named_args
    except Exception:
        return None, None, None


def random_search(
    calls: int,
    dirs: int,
    iters: int,
    batch: int,
    thresholds: Sequence[float],
    seed: int,
):
    rng = np.random.default_rng(seed)
    best = None
    for i in range(calls):
        w = rng.normal(size=9)
        # encourage spread by adding a small structured perturbation
        if i % 3 == 0:
            w += rng.uniform(-0.5, 0.5, size=9)
        P = softmax_to_P(w)
        ratio, a_red, a_rho = eval_ratio(P, dirs, iters, batch, thresholds, seed)
        print(f"[{i+1}/{calls}] ratio={ratio:.3f}  areas: red->true={a_red:.4f}, true->rho={a_rho:.4f}")
        if best is None or ratio < best['ratio']:
            best = dict(P=P, ratio=ratio, area_red=a_red, area_rho=a_rho, w=w.copy())
    return best


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--calls', type=int, default=100)
    ap.add_argument('--dirs', type=int, default=24)
    ap.add_argument('--iters', type=int, default=12)
    ap.add_argument('--batch', type=int, default=96)
    ap.add_argument('--thresholds', type=str, default='-1e-5,-5e-6,-1e-6,-1e-7')
    ap.add_argument('--seed', type=int, default=0)
    ap.add_argument('--save', type=str, default=str(DATA_DIR / 'best_P_bo.npz'))
    args = ap.parse_args()

    thresholds = [float(t) for t in args.thresholds.split(',') if t]

    gp_minimize, Real, use_named_args = try_import_skopt()
    if gp_minimize is None:
        print("[info] scikit-optimize not available; falling back to random search.")
        best = random_search(args.calls, args.dirs, args.iters, args.batch, thresholds, args.seed)
    else:
        # BO space: unconstrained w in R^9 → softmax → P
        space = [Real(-3.0, 3.0, name=f"w{i}") for i in range(9)]

        @use_named_args(space)
        def objective(**kwargs):
            w = np.array([kwargs[f"w{i}"] for i in range(9)])
            P = softmax_to_P(w)
            ratio, a_red, a_rho = eval_ratio(P, args.dirs, args.iters, args.batch, thresholds, args.seed)
            # skopt minimizes; we want small ratio. Penalize invalid
            if not math.isfinite(ratio):
                return 1e6
            return float(ratio)

        res = gp_minimize(
            objective,
            dimensions=space,
            n_calls=args.calls,
            n_initial_points=min(20, args.calls // 3 + 1),
            random_state=args.seed,
            acq_func='EI',
        )
        w_best = np.array(res.x)
        P_best = softmax_to_P(w_best)
        ratio, a_red, a_rho = eval_ratio(P_best, args.dirs, args.iters, args.batch, thresholds, args.seed)
        best = dict(P=P_best, ratio=ratio, area_red=a_red, area_rho=a_rho, w=w_best)

    if best is None:
        print("No result produced.")
        sys.exit(1)

    print("\nBest result:")
    print(f"ratio={best['ratio']:.6f}  areas: red->true={best['area_red']:.6f}, true->rho={best['area_rho']:.6f}")
    print("P=\n", best['P'].numpy())

    # Save
    try:
        import os
        os.makedirs(DATA_DIR, exist_ok=True)
        np.savez(args.save, P=best['P'].numpy(), ratio=best['ratio'],
                 area_red=best['area_red'], area_rho=best['area_rho'], w=best['w'])
        print(f"Saved to {args.save}")
    except Exception as e:
        print(f"[warn] Could not save result: {e}")


if __name__ == '__main__':
    main()

