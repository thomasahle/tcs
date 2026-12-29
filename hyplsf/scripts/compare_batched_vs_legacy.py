#!/usr/bin/env python3
import argparse
import time
import os
import sys
import numpy as np
import torch

# Ensure parent directory (repo root) is on sys.path so we can import certified_hc
THIS_DIR = os.path.dirname(os.path.abspath(__file__))
PARENT_DIR = os.path.dirname(THIS_DIR)
if PARENT_DIR not in sys.path:
    sys.path.insert(0, PARENT_DIR)

from certified_hc import (
    boundary_r_given_s_batched_torch,
    evaluate_jstar_batched_adaptive_torch,
    eval_jstar_primal_dual_torch_legacy,
)


def parse_matrix(matrix_str: str) -> torch.Tensor:
    rows = matrix_str.split("|")
    arr = []
    for r in rows:
        arr.append([float(x.strip()) for x in r.split(",")])
    P = torch.tensor(arr, dtype=torch.float64)
    P /= P.sum()
    return P


def random_P(n: int, m: int, seed: int) -> torch.Tensor:
    rng = np.random.default_rng(seed)
    P = rng.random((n, m)) + 1e-3
    P = P / P.sum()
    return torch.tensor(P, dtype=torch.float64)


def boundary_r_given_s_legacy(
    P: torch.Tensor,
    s: float,
    r_lo: float = 0.0,
    r_hi: float = 0.95,
    tol: float = 1e-3,
    gap_tol: float = 5e-4,
    max_bisect: int = 24,
    restarts: int = 8,
    iters: int = 600,
    seed: int = 0,
    device=None,
):
    # Evaluate ends
    left = eval_jstar_primal_dual_torch_legacy(P, r_lo, s, restarts, iters, seed, device)
    right = eval_jstar_primal_dual_torch_legacy(P, r_hi, s, restarts, iters, seed + 1, device)

    lo_cert = r_lo if left["LB"] > -tol else None
    hi_cert = r_hi if right["UB"] < -tol else None

    # Ensure 'outside' at right if possible
    tries = 0
    while right["UB"] > -tol and r_hi < 0.999 and tries < 5:
        r_hi = 0.5 * (1.0 + r_hi)
        right = eval_jstar_primal_dual_torch_legacy(P, r_hi, s, restarts, iters, seed + 2 + tries, device)
        tries += 1

    # Optional: tighten with Hölder line r + s = 1
    r_hold = max(0.0, min(0.999, 1.0 - s))
    if r_lo < r_hold < r_hi:
        mid_h = eval_jstar_primal_dual_torch_legacy(P, r_hold, s, restarts, iters, seed + 25, device)
        if mid_h["UB"] < -tol:
            r_hi, right = r_hold, mid_h
            hi_cert = r_hold
        elif mid_h["LB"] > -tol:
            r_lo, left = r_hold, mid_h
            lo_cert = r_hold

    # Bisection
    for k in range(max_bisect):
        r_mid = 0.5 * (r_lo + r_hi)
        mid = eval_jstar_primal_dual_torch_legacy(P, r_mid, s, restarts, iters, seed + 50 + k, device)
        if (mid["gap"] <= gap_tol) and (abs(mid["UB"]) <= tol or abs(mid["LB"]) <= tol):
            return r_mid, r_mid, mid, mid

        if mid["UB"] < -tol:
            r_hi, right = r_mid, mid
            hi_cert = r_mid
        elif mid["LB"] > -tol:
            r_lo, left = r_mid, mid
            lo_cert = r_mid
        else:
            if -mid["UB"] > -left["UB"]:
                r_hi, right = r_mid, mid
            else:
                r_lo, left = r_mid, mid

    # Return last certified endpoints if available; otherwise, current bracket
    return (lo_cert if lo_cert is not None else r_lo,
            hi_cert if hi_cert is not None else r_hi,
            left, right)


def main():
    ap = argparse.ArgumentParser(description="Compare batched vs legacy certified HC boundary")
    ap.add_argument("--matrix", type=str, default=None, help="Matrix 'a,b|c,d' (overrides --size)")
    ap.add_argument("--size", type=int, nargs=2, default=[4, 4], help="N M if --matrix not set")
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--s-min", type=float, default=0.2)
    ap.add_argument("--s-max", type=float, default=0.9)
    ap.add_argument("--s-points", type=int, default=5)
    ap.add_argument("--device", type=str, default=None)

    # Batched evaluator params
    ap.add_argument("--batch", type=int, default=512)
    ap.add_argument("--target-gap", type=float, default=5e-4)
    ap.add_argument("--max-epochs", type=int, default=6)
    ap.add_argument("--iters-per-epoch", type=int, default=200)

    # Legacy params
    ap.add_argument("--restarts", type=int, default=8)
    ap.add_argument("--iters", type=int, default=600)

    args = ap.parse_args()

    if args.matrix is not None:
        P = parse_matrix(args.matrix)
    else:
        n, m = args.size
        P = random_P(n, m, args.seed)

    device = torch.device(args.device) if args.device else None
    if device:
        P = P.to(device)

    s_values = np.linspace(args.s_min, args.s_max, args.s_points)

    print("s, r_lo_batched, r_hi_batched, time_batched_sec, r_lo_legacy, r_hi_legacy, time_legacy_sec")
    for i, s in enumerate(s_values):
        # Batched
        t0 = time.perf_counter()
        out_b = boundary_r_given_s_batched_torch(
            P, float(s), r_lo=0.0, r_hi=0.95, zero_tol=1e-3, target_gap=args.target_gap,
            eval_kwargs=dict(batch=args.batch, max_epochs=args.max_epochs, iters_per_epoch=args.iters_per_epoch, seed=args.seed + i)
        )
        tb = time.perf_counter() - t0

        # Legacy
        t1 = time.perf_counter()
        lo_l, hi_l, _, _ = boundary_r_given_s_legacy(
            P, float(s), r_lo=0.0, r_hi=0.95, tol=1e-3, gap_tol=5e-4, max_bisect=24,
            restarts=args.restarts, iters=args.iters, seed=args.seed + 100 + i, device=device
        )
        tl = time.perf_counter() - t1

        print(
            f"{s:.5f}, {out_b['r_lo_cert']:.6f}, {out_b['r_hi_cert']:.6f}, {tb:.3f}, {lo_l:.6f}, {hi_l:.6f}, {tl:.3f}"
        )


if __name__ == "__main__":
    main()
