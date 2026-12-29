#!/usr/bin/env python3
"""
Bayesian optimization (Optuna) over a 3x3 probability matrix P to minimize
  ratio = Area(red → true) / Area(true → max-corr),
where "true" is the logboyd-net-bisect band in (alpha, beta).

Examples
  - Quick smoke test (few trials):
      python3.12 bo_optuna.py --trials 50 --dirs 16 --iters 10 --batch 96

  - Longer run (budget by time):
      python3.12 bo_optuna.py --timeout 3600 --dirs 24 --iters 14 --batch 128 \
                              --thresholds -1e-5,-5e-6,-1e-6,-1e-7

The script prints the best ratio and P found; it also saves to scripts/data/best_P_optuna.npz.
"""
import argparse
import math
import os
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
    e = e / max(e.sum(), 1e-18)
    return torch.tensor(e.reshape(n, m), dtype=torch.float64)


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
        ratio = float("inf") if area_rho <= 1e-12 else area_red / area_rho
        if math.isfinite(ratio) and ratio < best_ratio:
            best_ratio = ratio
            best_pair = (area_red, area_rho)
    return best_ratio, best_pair[0], best_pair[1]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--trials', type=int, default=200, help='Optuna trials (if timeout is None)')
    ap.add_argument('--timeout', type=int, default=None, help='Time budget in seconds (overrides trials)')
    ap.add_argument('--dirs', type=int, default=24)
    ap.add_argument('--iters', type=int, default=12)
    ap.add_argument('--batch', type=int, default=96)
    ap.add_argument('--thresholds', type=str, default='-1e-5,-5e-6,-1e-6,-1e-7')
    ap.add_argument('--seed', type=int, default=0)
    ap.add_argument('--save', type=str, default=str(DATA_DIR / 'best_P_optuna.npz'))
    ap.add_argument('--storage', type=str, default=f"sqlite:///{DATA_DIR / 'optuna.db'}", help='Optuna storage URL (sqlite recommended)')
    ap.add_argument('--study-name', type=str, default='bo_P', help='Optuna study name')
    args = ap.parse_args()

    thresholds = [float(t) for t in args.thresholds.split(',') if t]

    try:
        import optuna
    except Exception as e:
        print('[error] optuna is not installed. Install with: pip install optuna')
        raise

    os.makedirs(DATA_DIR, exist_ok=True)
    sampler = optuna.samplers.TPESampler(seed=args.seed, multivariate=True)
    pruner = optuna.pruners.MedianPruner(n_warmup_steps=20)
    study = optuna.create_study(direction='minimize', sampler=sampler, pruner=pruner,
                                storage=args.storage, study_name=args.study_name, load_if_exists=True)

    def objective(trial: 'optuna.trial.Trial') -> float:  # type: ignore[name-defined]
        # Sample unconstrained weights; softmax → P
        w = np.array([trial.suggest_float(f'w{i}', -3.0, 3.0) for i in range(9)])
        P = softmax_to_P(w)
        ratio, area_red, area_rho = eval_ratio(P, args.dirs, args.iters, args.batch, thresholds, args.seed)
        # Log for inspection
        trial.set_user_attr('area_red', area_red)
        trial.set_user_attr('area_rho', area_rho)
        return ratio if math.isfinite(ratio) else 1e6

    def _cb(st: 'optuna.study.Study', tr: 'optuna.trial.FrozenTrial'):
        # Save best-so-far after each trial
        bt = st.best_trial
        w_best = np.array([bt.params.get(f'w{i}', 0.0) for i in range(9)])
        P_best = softmax_to_P(w_best)
        ratio, area_red, area_rho = eval_ratio(P_best, args.dirs, args.iters, args.batch, thresholds, args.seed)
        try:
            np.savez(args.save, P=P_best.numpy(), ratio=ratio, area_red=area_red, area_rho=area_rho, w=w_best)
        except Exception:
            pass

    study.optimize(objective, n_trials=None if args.timeout else args.trials, timeout=args.timeout, callbacks=[_cb])

    best = study.best_trial
    w_best = np.array([best.params[f'w{i}'] for i in range(9)])
    P_best = softmax_to_P(w_best)
    ratio, area_red, area_rho = eval_ratio(P_best, args.dirs, args.iters, args.batch, thresholds, args.seed)

    print('\nBest result:')
    print(f'ratio={ratio:.6f}  areas: red->true={area_red:.6f}, true->rho={area_rho:.6f}')
    print('P=\n', P_best.numpy())

    try:
        os.makedirs(DATA_DIR, exist_ok=True)
        np.savez(args.save, P=P_best.numpy(), ratio=ratio, area_red=area_red, area_rho=area_rho, w=w_best)
        print(f'Saved to {args.save}')
    except Exception as e:
        print(f'[warn] Could not save result: {e}')


if __name__ == '__main__':
    main()
