"""Fast regression tests certifying GapSS table baselines and strict separation.

Complements the full refined-grid certification script
``scripts/verify_gapss_table.py``.
"""

from __future__ import annotations

import math
from pathlib import Path
import sys

import numpy as np

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import compute_gapss_frontier as cgf  # noqa: E402
from practical_pdp_solver import PracticalPDPSolver, SolverOptions  # noqa: E402
from verify_gapss_table import exact_hc_violation  # noqa: E402


def test_gapss_strict_separation_certified_primal_dual() -> None:
    """Independently certify Theorem ``thm:gapss-strict-separation`` at theta=3/5."""
    wq, wu, w1, w2 = 0.25, 0.5, 0.25, 3.0 / 16.0
    theta = 0.6

    # Analytic witness (80/169, 36/169) achieves 24/65 < 2/5.
    witness_val = theta * (80.0 / 169.0) + (1.0 - theta) * (36.0 / 169.0)
    assert abs(witness_val - 24.0 / 65.0) < 1e-12

    # ALRW baseline strictly exceeds 2/5.
    v_alrw, _ = cgf.alrw_val_theta(wq, wu, w1, w2, theta)
    assert v_alrw > 0.401

    # Independent primal-dual certification of all single-coordinate score filters.
    p_c = np.array([[1.0 - wu - wq + w1, wq - w1], [wu - w1, w1]], dtype=float)
    p_f = np.array([[1.0 - wu - wq + w2, wq - w2], [wu - w2, w2]], dtype=float)
    sol = PracticalPDPSolver(
        [p_c],
        [p_f],
        options=SolverOptions(weight_q=theta, weight_u=1.0 - theta, max_outer=40, restarts=3),
    )
    res = sol.solve()
    assert bool(res["certified"])
    assert float(res["certified_objective"]) > 0.436

    # 4-constraint LP lower bound on A_DD must sit <= 24/65 and have valid atoms.
    pts = cgf.build_marginal_grid(wq, wu, w2, n_uniform=26)
    _, v_dd, basis = cgf.dd_worker((wq, wu, w1, w2, theta, pts))
    assert v_dd <= 24.0 / 65.0 + 1e-4
    r_prime = 1.0 / (1.0 - theta)
    s_val = 1.0 / (1.0 - theta + v_dd)
    for _, (p, q, _, z) in basis:
        if 1e-10 < p < 1.0 - 1e-10 and 1e-10 < q < 1.0 - 1e-10:
            hv, hg = exact_hc_violation(p, q, z, r_prime, s_val)
            assert hv <= 1e-4 and hg <= 1e-5


def test_gapss_table_analytic_baselines_and_lp_atoms() -> None:
    """Reproduce Table ``tab:gapss-body`` / ``tab:gapss-summary`` baselines and check theta=0.5 atoms."""
    expected_baselines = {
        "panel_a": {
            "alrw": (0.1103, 0.5570, 0.3577),
            "di_sph": (0.1304, 0.6896, 0.4082),
            "cp_mh_sh": (0.1386, 0.1488, 0.3517),
        },
        "panel_b": {
            "alrw": (0.2858, 2.2400, 0.6914),
            "di_sph": (0.3333, 3.0000, 0.7500),
            "cp_mh_sh": (0.5000, 0.4307, 0.5728),
        },
    }
    for name, (wq, wu, w1, w2) in cgf.BENCHMARK_PANELS.items():
        di_sph, alrw, alpha, beta, _ = cgf.compute_spherical_curves(wq, wu, w1, w2)
        exp = expected_baselines[name]
        assert abs(cgf.balanced_point(alrw) - exp["alrw"][0]) < 1e-4
        assert abs(alrw[0][1] - exp["alrw"][1]) < 1e-4
        assert abs(alrw[-1][0] - exp["alrw"][2]) < 1e-4
        assert abs(cgf.balanced_point(di_sph) - exp["di_sph"][0]) < 1e-4
        assert abs(di_sph[0][1] - exp["di_sph"][1]) < 1e-4
        assert abs(di_sph[-1][0] - exp["di_sph"][2]) < 1e-4

        j1 = w1 / (wq + wu - w1)
        j2 = w2 / (wq + wu - w2)
        cp = math.log(w1 / max(wq, wu)) / math.log(w2 / max(wq, wu))
        mh = math.log(j1) / math.log(j2)
        sh = math.log(1.0 - math.acos(alpha) / math.pi) / math.log(
            1.0 - math.acos(beta) / math.pi
        )
        assert abs(cp - exp["cp_mh_sh"][0]) < 1e-4
        assert abs(mh - exp["cp_mh_sh"][1]) < 1e-4
        assert abs(sh - exp["cp_mh_sh"][2]) < 1e-4

        # Check LP adversary at theta = 0.5 against independent PracticalPDPSolver on every atom.
        pts = cgf.build_marginal_grid(wq, wu, w2, n_uniform=26)
        _, v_dd, basis = cgf.dd_worker((wq, wu, w1, w2, 0.5, pts))
        sum_pi = sum(pi_w for pi_w, _ in basis)
        sum_p = sum(pi_w * col[0] for pi_w, col in basis)
        sum_q = sum(pi_w * col[1] for pi_w, col in basis)
        sum_pq = sum(pi_w * col[2] for pi_w, col in basis)
        sum_z = sum(pi_w * col[3] for pi_w, col in basis)
        assert abs(sum_pi - 1.0) < 1e-9
        assert abs(sum_p - wu) < 1e-9
        assert abs(sum_q - wq) < 1e-9
        assert sum_pq <= w2 + 1e-9
        assert sum_z >= w1 - 1e-6

        for _, (p, q, _, z) in basis:
            if 1e-10 < p < 1.0 - 1e-10 and 1e-10 < q < 1.0 - 1e-10 and z > p * q + 1e-10:
                p_w = np.array([[1.0 - p - q + z, q - z], [p - z, z]], dtype=float)
                p_w /= p_w.sum()
                p_ind = np.outer(p_w.sum(axis=1), p_w.sum(axis=0))
                sol = PracticalPDPSolver(
                    [p_w],
                    [p_ind],
                    options=SolverOptions(weight_q=0.5, weight_u=0.5, max_outer=35, restarts=2),
                )
                r = sol.solve()
                assert float(r["certified_objective"]) >= v_dd - 1e-3
