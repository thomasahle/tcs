# BRW versus flat Gaussian filters

Run

```text
python3 compare_brw_flat.py
```

The script uses a fixed random seed and 2000 trials at each depth. The score
pairs are sampled directly as correlated Gaussians, which is exact for a fixed
planted spherical pair because all other coordinates are irrelevant to the
filter scores. It compares
three finite-table experiments:

* `BRW traversal` tests children of live query prefixes and uses the
  slackened barrier from the paper.
* `flat scan, no slack` scans all iid Gaussian filters at the unmodified
  endpoint threshold.
* `flat scan, same slack` scans all iid Gaussian filters after applying the
  same additive slack as BRW.

For each method, repetitions are chosen from the measured single-table hit
probability to target 95 percent success. `results.csv` contains the complete
summary. The hit-rate columns also include Wilson 95 percent confidence bounds
(`*_lo95` and `*_hi95`), which quantify Monte Carlo uncertainty without
attaching confidence intervals to the plug-in repetition estimate.
`query-work.png` plots the estimated query work.

The plotted work is normalized by the balanced ALRW term \(n^\rho\). In this
experiment \(c=2\), so \(\rho=1/7\), \(N=n^{1+\rho}=n^{8/7}\), and the
normalizing factor is \(n^\rho=N^{1/8}\). The CSV retains the unnormalized work
columns and also records the normalized sweep values.

The edge increments in the simulation have variance `1/k`. Accordingly, the
BRW endpoint barrier is `(j/k)*A*sqrt(2*k*log(B))`, and the slack is
`omega/sqrt(k)`. Keeping this normalization is essential for reproducing the
theorem's threshold. The traversal simulator expands only live query prefixes,
so its work counter charges exactly the child tests that a lazy implementation
would perform.

The experiment is deliberately modest. It is evidence that prefix traversal
reduces finite query work. It is not a proof of an asymptotic ANN theorem and
is not a comparison against every optimized ALRW implementation.

`sweep_parameters.py` performs a small engineering sweep over branching
factors and tube multipliers at approximately fixed filter count. It estimates
the same-slack flat baseline for every configuration, writes Wilson intervals
and speedups to `parameter-sweep.csv`, and writes the two-panel figure
`parameter-sweep.png`.
