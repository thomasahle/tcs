#!/usr/bin/env python3
"""
Optuna search over a parametric family P_eps = (1-eps) P_X P_Y + eps R
with controlled spectrum for R (same marginals, uniform by default).

We build R via a whitened correlation expansion with mean-zero modes:
  R = P_X P_Y + sum_{k=2}^K sigma_k * (sqrt(P_X) u_k)(sqrt(P_Y) v_k)^T,
so R shares the marginals of P_X P_Y. Then
  P_eps = P_X P_Y + eps * sum_k sigma_k L_k,
and we scale the coefficients if needed to maintain nonnegativity.

Objective: minimize ratio = Area(red→true) / Area(true→rho)
where the true band is computed by logboyd-net-bisect in (alpha,beta).
"""
import argparse
import math
import os
from typing import Optional, Tuple

import numpy as np
import torch

from sweep_true_areas import compute_hc_band_alpha_beta, areas_against_bounds
from pathlib import Path

DATA_DIR = Path(__file__).resolve().parent / "data"


def make_mean_zero_modes(n: int, seed: int) -> np.ndarray:
    """Return an (n x (n-1)) matrix whose columns are mean-zero and orthonormal in L2(uniform).

    For uniform PX, L2(PX)-norm is (1/n) * sum u_i^2 = 1 ⇒ Euclidean norm sqrt(n).
    We build an orthonormal basis of the mean-zero subspace by Gram–Schmidt.
    """
    rng = np.random.default_rng(seed)
    # Start with random matrix and enforce mean-zero rows
    M = rng.normal(size=(n, n-1))
    M = M - (M.mean(axis=0, keepdims=True))  # zero-mean for each column
    # Gram–Schmidt w.r.t. weighted inner product <u,v> = (1/n) u^T v
    B = []
    for j in range(M.shape[1]):
        v = M[:, j].astype(np.float64)
        # subtract projections
        for b in B:
            v = v - (np.dot(v, b) / np.dot(b, b)) * b
        # normalize so (1/n) ||v||^2 = 1 ⇒ ||v|| = sqrt(n)
        norm = np.linalg.norm(v)
        if norm < 1e-12:
            # resample if degenerate
            v = rng.normal(size=n)
            v -= v.mean()
            norm = np.linalg.norm(v)
        v = v * (math.sqrt(n) / norm)
        B.append(v)
    return np.stack(B, axis=1)  # n x (n-1)


def build_P_eps(n: int, m: int, eps: float, sigmas: np.ndarray, seed_u: int = 0, seed_v: int = 1) -> torch.Tensor:
    """Construct P_eps = P0 + eps * sum_k sigma_k L_k with uniform marginals.

    P0 = 1/(nm). Modes L_k = (u_k/√n) (v_k/√m)^T with u_k, v_k mean-zero and
    ||u_k||^2 = n, ||v_k||^2 = m (L2(PX/PY)-orthonormal). This preserves row/col sums.

    We rescale sigmas by a factor t ∈ (0,1] if needed to keep P_eps ≥ 0.
    """
    assert n >= 2 and m >= 2
    K = min(n - 1, m - 1)
    sigmas = np.asarray(sigmas, dtype=np.float64)
    if sigmas.size != K:
        raise ValueError(f"sigmas must have length {K} for {n}x{m}")
    # Mean-zero orthonormal modes in L2(uniform)
    U = make_mean_zero_modes(n, seed_u)[:, :K]  # n x K
    V = make_mean_zero_modes(m, seed_v)[:, :K]  # m x K
    # Baseline independent
    P0 = np.full((n, m), 1.0 / (n * m), dtype=np.float64)
    # Perturbation S = sum_k sigma_k (u_k/√n)(v_k/√m)^T
    S = np.zeros((n, m), dtype=np.float64)
    for k in range(K):
        uk = U[:, k] / math.sqrt(n)
        vk = V[:, k] / math.sqrt(m)
        S += sigmas[k] * np.outer(uk, vk)
    # Apply epsilon and ensure nonnegativity: P = P0 + eps * S
    P = P0 + eps * S
    min_val = P.min()
    if min_val < 0:
        t = min(1.0, float((P0.min()) / (P0.min() - (P0 + eps * S).min())))
        # safer: scale S by t so P >= 0
        P = P0 + eps * t * S
    # Normalize for safety (should already sum to 1)
    P = np.maximum(P, 0.0)
    s = P.sum()
    if s <= 0:
        raise ValueError("P became degenerate (sum=0) after scaling.")
    P /= s
    return torch.tensor(P, dtype=torch.float64)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--dirs', type=int, default=24)
    ap.add_argument('--iters', type=int, default=12)
    ap.add_argument('--batch', type=int, default=96)
    ap.add_argument('--threshold', type=float, default=-1e-6)
    ap.add_argument('--size', type=int, default=3)
    ap.add_argument('--seed', type=int, default=0)
    ap.add_argument('--trials', type=int, default=50)
    ap.add_argument('--timeout', type=int, default=None)
    ap.add_argument('--save', type=str, default=str(DATA_DIR / 'best_P_param_eps.npz'))
    args = ap.parse_args()

    try:
        import optuna
    except Exception:
        print('[error] optuna not installed. Run scripts/dev_setup.sh')
        return

    n = m = int(args.size)
    K = min(n - 1, m - 1)

    def objective(trial: 'optuna.trial.Trial') -> float:  # type: ignore[name-defined]
        eps = trial.suggest_float('eps', 1e-3, 2e-1, log=True)
        sigmas = np.array([trial.suggest_float(f'sigma{k+2}', -0.9, 0.9) for k in range(K)])
        P = build_P_eps(n, m, eps, sigmas, seed_u=args.seed, seed_v=args.seed + 1)
        a, b, rho = compute_hc_band_alpha_beta(P, n_directions=args.dirs,
                                               iterations=args.iters, batch_size=args.batch,
                                               init='net', seed=args.seed, threshold=args.threshold)
        area_red, area_rho = areas_against_bounds(a, b, rho)
        ratio = float('inf') if area_rho <= 1e-12 else area_red / area_rho
        # log
        trial.set_user_attr('area_red', area_red)
        trial.set_user_attr('area_rho', area_rho)
        trial.set_user_attr('rho', rho)
        return ratio

    sampler = optuna.samplers.TPESampler(seed=args.seed, multivariate=True)
    pruner = optuna.pruners.MedianPruner(n_warmup_steps=10)
    study = optuna.create_study(direction='minimize', sampler=sampler, pruner=pruner)
    study.optimize(objective, n_trials=None if args.timeout else args.trials, timeout=args.timeout)

    best = study.best_trial
    eps = best.params['eps']
    sigmas = np.array([best.params[f'sigma{k+2}'] for k in range(K)])
    P = build_P_eps(n, m, eps, sigmas, seed_u=args.seed, seed_v=args.seed + 1)
    a, b, rho = compute_hc_band_alpha_beta(P, n_directions=args.dirs,
                                           iterations=args.iters, batch_size=args.batch,
                                           init='net', seed=args.seed, threshold=args.threshold)
    area_red, area_rho = areas_against_bounds(a, b, rho)
    ratio = float('inf') if area_rho <= 1e-12 else area_red / area_rho
    print("\nBest:")
    print(f"eps={eps:.6f} sigmas={sigmas}")
    print(f"rho={rho:.6f} areas: red->true={area_red:.6f} true->rho={area_rho:.6f} ratio={ratio:.6f}")
    print("P=\n", P.numpy())
    os.makedirs(os.path.dirname(args.save), exist_ok=True)
    np.savez(args.save, P=P.numpy(), eps=eps, sigmas=sigmas, rho=rho,
             area_red=area_red, area_rho=area_rho, ratio=ratio)
    print(f"Saved to {args.save}")


if __name__ == '__main__':
    main()

