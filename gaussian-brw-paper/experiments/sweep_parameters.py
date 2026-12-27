#!/usr/bin/env python3
"""Finite engineering sweep at approximately fixed filter count.

For every branching/slack choice we estimate both the BRW traversal cost and
the cost of a flat table with the same endpoint slack. The latter is the
relevant finite baseline because both methods then have the same one-table
filter event. The output is deliberately a plug-in estimate, just as in the
main experiment.
"""
from __future__ import annotations

import csv
import math
from pathlib import Path

import matplotlib.pyplot as plt
import numpy as np

import compare_brw_flat as exp

TRIALS = 1000
CONFIGS = [(2, 16), (4, 8), (8, 5)]
OMEGAS = [0.5, 1.0, 1.5]


def estimate_brw(B: int, k: int, omega: float, rng: np.random.Generator) -> tuple[float, int, float]:
    exp.B = B
    exp.OMEGA_CONSTANT = omega
    hits: list[bool] = []
    tests: list[int] = []
    for _ in range(TRIALS):
        hit, work, _ = exp.brw_trial(k, rng)
        hits.append(hit)
        tests.append(work)
    p = float(np.mean(hits))
    return p, exp.repeats(p), float(np.mean(tests))


def estimate_flat(B: int, k: int, omega: float, rng: np.random.Generator) -> tuple[float, int]:
    exp.B = B
    exp.OMEGA_CONSTANT = omega
    hits = [exp.flat_trial(k, rng, slack=True)[0] for _ in range(TRIALS)]
    p = float(np.mean(hits))
    return p, exp.repeats(p)


def main() -> None:
    # Separate streams keep the flat reference independent of the amount of
    # work spent in the BRW traversal and make reruns stable under refactoring.
    seed = np.random.SeedSequence(exp.SEED + 1)
    brw_seed, flat_seed = seed.spawn(2)
    brw_rng = np.random.default_rng(brw_seed)
    flat_rng = np.random.default_rng(flat_seed)
    rows = []
    for B, k in CONFIGS:
        for omega in OMEGAS:
            p_b, reps_b, mean_tests = estimate_brw(B, k, omega, brw_rng)
            p_f, reps_f = estimate_flat(B, k, omega, flat_rng)
            N = B ** k
            brw_work = reps_b * mean_tests
            flat_work = reps_f * N
            b_lo, b_hi = exp.wilson_interval(round(p_b * TRIALS), TRIALS)
            f_lo, f_hi = exp.wilson_interval(round(p_f * TRIALS), TRIALS)
            rows.append({
                "B": B, "k": k, "omega": omega, "N": N,
                "brw_hit": p_b, "brw_hit_lo95": b_lo, "brw_hit_hi95": b_hi,
                "brw_repetitions_95": reps_b,
                "brw_tests_per_table": mean_tests, "brw_work95": brw_work,
                "flat_slack_hit": p_f, "flat_slack_hit_lo95": f_lo,
                "flat_slack_hit_hi95": f_hi, "flat_slack_repetitions_95": reps_f,
                "flat_slack_work95": flat_work,
                "brw_work95_over_nrho": brw_work / N ** exp.N_RHO_EXPONENT,
                "flat_slack_work95_over_nrho": flat_work / N ** exp.N_RHO_EXPONENT,
                "speedup": flat_work / brw_work if brw_work > 0 else math.inf,
            })

    out = Path(__file__).with_name("parameter-sweep.csv")
    with out.open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=rows[0].keys())
        writer.writeheader()
        writer.writerows(rows)

    labels = [f"B={B}\nk={k}" for B, k in CONFIGS]
    fig, (ax_work, ax_speed) = plt.subplots(1, 2, figsize=(10.2, 4.0))
    for omega in OMEGAS:
        subset = [r for r in rows if r["omega"] == omega]
        line, = ax_work.plot(labels, [r["brw_work95_over_nrho"] for r in subset], "o-",
                             label=fr"BRW, $\omega={omega}$")
        color = line.get_color()
        ax_work.plot(labels, [r["flat_slack_work95_over_nrho"] for r in subset], "s--",
                     color=color, alpha=0.45, label=fr"flat, $\omega={omega}$")
        ax_speed.plot(labels, [r["speedup"] for r in subset], "o-",
                      color=color, label=fr"$\omega={omega}$")
    ax_work.set_yscale("log")
    ax_work.set_ylabel(r"estimated tests / $n^\rho$ for 95% hit probability")
    ax_work.set_title(r"Overhead-normalized work ($n^\rho=N^{1/8}$)")
    ax_work.grid(True, which="both", alpha=.25)
    ax_work.legend(fontsize=8, ncol=2)
    ax_speed.set_yscale("log")
    ax_speed.axhline(1.0, color="black", linewidth=.8)
    ax_speed.set_ylabel("flat work / BRW work")
    ax_speed.set_title("Finite speedup")
    ax_speed.grid(True, which="both", alpha=.25)
    ax_speed.legend(fontsize=8)
    fig.tight_layout()
    fig.savefig(Path(__file__).with_name("parameter-sweep.png"), dpi=180)

    for r in rows:
        print(f"B={r['B']} k={r['k']} omega={r['omega']:.1f} "
              f"BRW hit={r['brw_hit']:.3f} flat hit={r['flat_slack_hit']:.3f} "
              f"BRW work95={r['brw_work95']:.1f} flat work95={r['flat_slack_work95']:.1f} "
              f"speedup={r['speedup']:.1f}x")


if __name__ == "__main__":
    main()
