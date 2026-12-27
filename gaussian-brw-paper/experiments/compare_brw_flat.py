#!/usr/bin/env python3
"""Finite Monte Carlo comparison of BRW traversal and flat Gaussian filters.

This is an experiment, not a proof.  Both schemes use the same Gaussian
thresholds and the same exact near correlation.  The flat baseline scans all
N iid filters.  BRW reports only prefixes passing its slackened barrier.
Repetition counts are chosen from the measured single-table hit probabilities
so that the two schemes target the same 95% success probability.
"""
from __future__ import annotations
import csv
import math
from pathlib import Path
import numpy as np
import matplotlib.pyplot as plt

SEED = 20261227
B = 2
S = 0.75                 # c=2 spherical boundary correlation
A = math.sqrt((1 + S) / 2)  # balanced ALRW thresholds
# At the balanced point, N=n^L with L=1+rho. Therefore n^rho is
# N^(rho/L), which is N^(1/8) for c=2. The plots divide by this quantity.
RHO = (1 - S) / (1 + S)
L = 1 + RHO
N_RHO_EXPONENT = RHO / L
OMEGA_CONSTANT = 1.0
TRIALS = 2000
KS = [8, 10, 12, 14, 16]


def brw_trial(k: int, rng: np.random.Generator) -> tuple[bool, int, int]:
    """Return (hit, query child tests, reached planted leaves) for one tree."""
    omega = OMEGA_CONSTANT * k ** (1 / 3)
    # Keep only prefixes reached by the query.  Expanding dead prefixes would
    # be an implementation detail of the simulator and must not be charged as
    # query work.  ``dlive`` records whether the planted data point also passes
    # the barrier on the same prefix.
    qscore = np.array([0.0])
    dscore = np.array([0.0])
    dlive = np.array([True])
    tests = 0
    for depth in range(1, k + 1):
        parents = qscore.size
        if parents == 0:
            break
        zq = rng.standard_normal((parents, B))
        zd = rng.standard_normal((parents, B))
        qinc = zq / math.sqrt(k)
        dinc = (S * zq + math.sqrt(1 - S * S) * zd) / math.sqrt(k)
        qchild = np.repeat(qscore, B) + qinc.reshape(-1)
        dchild = np.repeat(dscore, B) + dinc.reshape(-1)
        # The edge scores have variance 1/k, so S_v has variance depth/k.
        # The theorem's barrier is (depth/k) z with
        # z=A*sqrt(2*log(N))=A*sqrt(2*k*log(B)).  Keeping the
        # explicit sqrt(k) here is important.  Omitting it would simulate a
        # much lower barrier and would make the comparison meaningless.
        endpoint = A * math.sqrt(2 * k * math.log(B))
        threshold_q = (depth / k) * endpoint
        threshold_d = threshold_q
        qkeep = qchild >= threshold_q - omega / math.sqrt(k)
        dlive_child = np.repeat(dlive, B) & (dchild >= threshold_d - omega / math.sqrt(k))
        qscore = qchild[qkeep]
        dscore = dchild[qkeep]
        dlive = dlive_child[qkeep]
        tests += B * parents
    hit = bool(np.any(dlive))
    return hit, tests, int(dlive.sum())


def flat_trial(k: int, rng: np.random.Generator, slack: bool = False) -> tuple[bool, int, int]:
    """Return (near hit, filters scanned, candidate leaves) for one flat table."""
    N = B ** k
    zq = rng.standard_normal(N)
    zd = rng.standard_normal(N)
    q = zq
    d = S * zq + math.sqrt(1 - S * S) * zd
    threshold = A * math.sqrt(2 * math.log(N))
    if slack:
        threshold -= OMEGA_CONSTANT * k ** (1 / 3) / math.sqrt(k)
    qok = q >= threshold
    dok = d >= threshold
    return bool(np.any(qok & dok)), N, int(np.sum(qok & dok))


def repeats(p: float, target: float = .95) -> int:
    if p <= 0:
        return 10**9
    if p >= 1:
        return 1
    return int(math.ceil(math.log1p(-target) / math.log1p(-p)))


def wilson_interval(successes: int, trials: int, z: float = 1.959963984540054) -> tuple[float, float]:
    """Two-sided Wilson 95% interval for a binomial success probability.

    The Wilson interval behaves well for the small failure rates occurring in
    this experiment, unlike a normal approximation clipped to ``[0, 1]``.
    ``z`` is exposed only to make the confidence level explicit in the CSV
    output and is otherwise kept at the standard 95% value.
    """
    if trials <= 0:
        raise ValueError("trials must be positive")
    phat = successes / trials
    z2 = z * z
    denom = 1.0 + z2 / trials
    centre = (phat + z2 / (2.0 * trials)) / denom
    radius = z / denom * math.sqrt(phat * (1.0 - phat) / trials + z2 / (4.0 * trials * trials))
    return max(0.0, centre - radius), min(1.0, centre + radius)


def main() -> None:
    rng = np.random.default_rng(SEED)
    rows = []
    for k in KS:
        brw_hits, brw_tests, brw_data = [], [], []
        flat_hits, flat_tests, flat_data = [], [], []
        flat_slack_hits, flat_slack_tests = [], []
        for _ in range(TRIALS):
            h, t, d = brw_trial(k, rng)
            brw_hits.append(h); brw_tests.append(t); brw_data.append(d)
            h, t, d = flat_trial(k, rng)
            flat_hits.append(h); flat_tests.append(t); flat_data.append(d)
            h, t, _ = flat_trial(k, rng, slack=True)
            flat_slack_hits.append(h); flat_slack_tests.append(t)
        p_b = float(np.mean(brw_hits)); p_f = float(np.mean(flat_hits)); p_fs = float(np.mean(flat_slack_hits))
        b_lo, b_hi = wilson_interval(int(np.sum(brw_hits)), TRIALS)
        f_lo, f_hi = wilson_interval(int(np.sum(flat_hits)), TRIALS)
        fs_lo, fs_hi = wilson_interval(int(np.sum(flat_slack_hits)), TRIALS)
        r_b = repeats(p_b); r_f = repeats(p_f); r_fs = repeats(p_fs)
        rows.append({
            "k": k, "N": B ** k,
            "brw_hit": p_b, "flat_hit": p_f, "flat_slack_hit": p_fs,
            "brw_hit_lo95": b_lo, "brw_hit_hi95": b_hi,
            "flat_hit_lo95": f_lo, "flat_hit_hi95": f_hi,
            "flat_slack_hit_lo95": fs_lo, "flat_slack_hit_hi95": fs_hi,
            "brw_repetitions_95": r_b, "flat_repetitions_95": r_f, "flat_slack_repetitions_95": r_fs,
            "brw_query_tests_per_table": float(np.mean(brw_tests)),
            "flat_query_tests_per_table": float(np.mean(flat_tests)),
            "brw_reached_planted_leaves_per_table": float(np.mean(brw_data)),
            "flat_candidates_per_table": float(np.mean(flat_data)),
            "brw_query_tests_95": r_b * float(np.mean(brw_tests)),
            "flat_query_tests_95": r_f * float(np.mean(flat_tests)),
            "flat_slack_query_tests_95": r_fs * float(np.mean(flat_slack_tests)),
        })
    out = Path(__file__).with_name("results.csv")
    with out.open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=rows[0].keys()); w.writeheader(); w.writerows(rows)
    fig, ax = plt.subplots(figsize=(6.2, 4.0))
    Ns = [r["N"] for r in rows]
    normalization = [N ** N_RHO_EXPONENT for N in Ns]
    ax.loglog(Ns, [r["brw_query_tests_95"] / z for r, z in zip(rows, normalization)],
              "o-", label="BRW traversal")
    ax.loglog(Ns, [r["flat_query_tests_95"] / z for r, z in zip(rows, normalization)],
              "s--", label="flat scan, no slack")
    ax.loglog(Ns, [r["flat_slack_query_tests_95"] / z for r, z in zip(rows, normalization)],
              "^:", label="flat scan, same slack")
    ax.set_xlabel("number of filters $N$")
    ax.set_ylabel(r"estimated tests / $n^\rho$ for 95\% hit probability")
    ax.set_title(r"Overhead-normalized work ($n^\rho=N^{1/8}$)")
    ax.grid(True, which="both", alpha=.25); ax.legend(); fig.tight_layout()
    fig.savefig(Path(__file__).with_name("query-work.png"), dpi=180)
    print("k,N,BRW hit (95% CI),flat hit (95% CI),flat+slack hit (95% CI),BRW work,flat work,flat+slack work")
    for r in rows:
        print(f"{r['k']},{r['N']},{r['brw_hit']:.3f} [{r['brw_hit_lo95']:.3f},{r['brw_hit_hi95']:.3f}],"
              f"{r['flat_hit']:.3f} [{r['flat_hit_lo95']:.3f},{r['flat_hit_hi95']:.3f}],"
              f"{r['flat_slack_hit']:.3f} [{r['flat_slack_hit_lo95']:.3f},{r['flat_slack_hit_hi95']:.3f}],"
              f"{r['brw_query_tests_95']:.1f},{r['flat_query_tests_95']:.1f},"
              f"{r['flat_slack_query_tests_95']:.1f}")

if __name__ == "__main__":
    main()
