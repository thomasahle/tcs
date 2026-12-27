#!/usr/bin/env python3
"""Finite engineering sweep at approximately fixed filter count."""
from __future__ import annotations
import csv
from pathlib import Path
import numpy as np
import compare_brw_flat as exp

TRIALS = 300
CONFIGS = [(2, 16), (4, 8), (8, 5)]
OMEGAS = [0.5, 1.0, 1.5]
rng = np.random.default_rng(exp.SEED + 1)
rows = []
for B, K in CONFIGS:
    for omega in OMEGAS:
        exp.B = B; exp.OMEGA_CONSTANT = omega
        hits=[]; tests=[]
        for _ in range(TRIALS):
            h,t,_ = exp.brw_trial(K,rng); hits.append(h); tests.append(t)
        p=float(np.mean(hits)); reps=exp.repeats(p)
        rows.append(dict(B=B,k=K,omega=omega,N=B**K,hit=p,repetitions=reps,
                         work95=reps*float(np.mean(tests))))
out=Path(__file__).with_name('parameter-sweep.csv')
with out.open('w',newline='') as f:
    w=csv.DictWriter(f,fieldnames=rows[0].keys()); w.writeheader(); w.writerows(rows)
for r in rows:
    print(f"B={r['B']} k={r['k']} omega={r['omega']:.1f} hit={r['hit']:.3f} work95={r['work95']:.1f}")
