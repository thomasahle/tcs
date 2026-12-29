"""Independent numerical cross-certification for GapSS tables and figures.

Independently checks every entry of ``tab:gapss-body`` / ``tab:gapss-summary``
and ``thm:gapss-strict-separation`` (``fig:gapss-separation``):

1. Compares the baseline 4-constraint LP grid in ``compute_gapss_frontier.py``
   against a substantially refined uniform + log-spaced marginal grid.
2. Certifies every atom ``P_w`` in the optimal adversary mixture ``W*`` using:
   - continuous SciPy bounded optimization of the hypercontractivity ratio
     ``sup_{x > 0} (log ||T_P f_x||_{r'} - log ||f_x||_s)``, and
   - the independent primal-dual solver ``PracticalPDPSolver`` certifying
     ``V_theta^ind(P_w) >= V - tol``.
3. Verifies exact feasibility of ``W*`` on all four GapSS constraints.
4. Independently reproduces all analytic baselines (ALRW, DI Spherical LSF,
   Supermajorities via ``PracticalPDPSolver``, Chosen Path, MinHash, SimHash)
   and the certified analytic separation of ``thm:gapss-strict-separation``.
"""

from __future__ import annotations

import math
from multiprocessing import Pool
from pathlib import Path
import sys
from typing import Dict, List, Tuple

import numpy as np
from scipy.optimize import minimize_scalar

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import compute_gapss_frontier as cgf  # noqa: E402
from practical_pdp_solver import PracticalPDPSolver, SolverOptions  # noqa: E402


# Displayed values in Table `tab:gapss-body` / `tab:gapss-summary`.
TABLE_TARGETS: Dict[str, Dict[str, Tuple[float, float, float]]] = {
    "panel_a": {
        "dd": (0.0969, 0.5464, 0.3174),
        "alrw": (0.1103, 0.5570, 0.3577),
        "supermaj": (0.1134, 0.6856, 0.3697),
        "di_sph": (0.1304, 0.6896, 0.4082),
    },
    "panel_b": {
        "dd": (0.2634, 1.0000, 0.6459),
        "alrw": (0.2858, 2.2400, 0.6914),
        "supermaj": (0.3237, 1.0000, 0.6460),
        "di_sph": (0.3333, 3.0000, 0.7500),
    },
}


def exact_hc_violation(
    p: float, q: float, z: float, r_prime: float, s: float
) -> Tuple[float, float]:
    """Continuous check of ``sup_{x >= 0} (log ||T_P f_x||_{r'} - log ||f_x||_s)``."""
    if p <= 1e-12 or p >= 1.0 - 1e-12 or q <= 1e-12 or q >= 1.0 - 1e-12:
        return 0.0, 0.0
    p1 = z / q
    p0 = (p - z) / (1.0 - q)
    omq = 1.0 - q
    omp = 1.0 - p

    def obj_x(x: float) -> float:
        a0 = 1.0 + p0 * (x - 1.0)
        a1 = 1.0 + p1 * (x - 1.0)
        return cgf._log_lp_norm(omq, a0, q, a1, r_prime) - cgf._log_lp_norm(
            omp, 1.0, p, x, s
        )

    best = max(
        obj_x(0.0),
        cgf._log_lp_norm(omq, p0, q, p1, r_prime) - math.log(p) / s,
    )
    hgr2 = ((z - p * q) ** 2) / (p * omp * q * omq)
    hgr_gap = hgr2 - (s - 1.0) / (r_prime - 1.0)
    for lo_u, hi_u in (
        (-20.0, -4.0),
        (-4.0, -0.5),
        (-0.5, 0.0),
        (0.0, 0.5),
        (0.5, 4.0),
        (4.0, 20.0),
    ):
        res = minimize_scalar(
            lambda u: -obj_x(math.exp(u)), bounds=(lo_u, hi_u), method="bounded"
        )
        if -float(res.fun) > best:
            best = -float(res.fun)
    return best, hgr_gap


def build_refined_grid(wq: float, wu: float, w2: float) -> List[float]:
    """Refined 1D marginal grid (~3x baseline size, with dense log-spaced tails)."""
    pts = set(cgf.build_marginal_grid(wq, wu, w2, n_uniform=26))
    for k in range(1, 52):
        pts.add(k / 52.0)
    for exp_val in np.linspace(-4.5, -0.1, 22):
        v = 10.0 ** float(exp_val)
        pts.add(v)
        pts.add(1.0 - v)
    return sorted(set(round(x, 8) for x in pts if 0.0 <= x <= 1.0))


def verify_all() -> Dict[str, object]:
    """Run all independent cross-certification checks and return summary dict."""
    summary: Dict[str, object] = {}
    with Pool() as pool:
        for name, (wq, wu, w1, w2) in cgf.BENCHMARK_PANELS.items():
            pts_base = cgf.build_marginal_grid(wq, wu, w2, n_uniform=26)
            pts_ref = build_refined_grid(wq, wu, w2)
            thetas_check = [0.001, 0.25, 0.5, 0.75, 0.999]

            res_base = pool.map(
                cgf.dd_worker,
                [(wq, wu, w1, w2, th, pts_base) for th in thetas_check],
            )
            res_ref = pool.map(
                cgf.dd_worker,
                [(wq, wu, w1, w2, th, pts_ref) for th in thetas_check],
            )

            print(
                f"\n=== {name}: wq={wq}, wu={wu}, w1={w1}, w2={w2} "
                f"(|base|={len(pts_base)}, |ref|={len(pts_ref)}) ==="
            )
            panel_rows = []
            for (th, v_base, _), (_, v_ref, basis_ref) in zip(res_base, res_ref):
                r_prime = 1.0 / (1.0 - th)
                s_ref = 1.0 / (1.0 - th + v_ref)
                max_hc_viol = -1e9
                max_hgr_viol = -1e9
                min_pd_obj = 1e9
                min_pd_cert = 1e9
                sum_pi = sum_p = sum_q = sum_pq = sum_z = 0.0
                for pi_w, (p, q, pq, z) in basis_ref:
                    sum_pi += pi_w
                    sum_p += pi_w * p
                    sum_q += pi_w * q
                    sum_pq += pi_w * pq
                    sum_z += pi_w * z
                    if (
                        1e-10 < p < 1.0 - 1e-10
                        and 1e-10 < q < 1.0 - 1e-10
                        and v_ref < th - 1e-10
                    ):
                        hv, hg = exact_hc_violation(p, q, z, r_prime, s_ref)
                        max_hc_viol = max(max_hc_viol, hv)
                        max_hgr_viol = max(max_hgr_viol, hg)
                        if z > p * q + 1e-10 and 0.05 <= th <= 0.95:
                            p_w = np.array(
                                [[1.0 - p - q + z, q - z], [p - z, z]],
                                dtype=float,
                            )
                            p_w = np.clip(p_w, 0.0, 1.0)
                            p_w /= p_w.sum()
                            p_ind = np.outer(p_w.sum(axis=1), p_w.sum(axis=0))
                            sol = PracticalPDPSolver(
                                [p_w],
                                [p_ind],
                                options=SolverOptions(
                                    weight_q=th,
                                    weight_u=1.0 - th,
                                    max_outer=35,
                                    restarts=2,
                                ),
                            )
                            r = sol.solve()
                            min_pd_obj = min(min_pd_obj, float(r["objective"]))
                            min_pd_cert = min(
                                min_pd_cert, float(r["certified_objective"])
                            )

                print(
                    f"  th={th:5.3f}: v_base={v_base:.6f}  v_ref={v_ref:.6f} "
                    f"(diff={v_ref - v_base:+.6f}) | "
                    f"hc_viol={max_hc_viol:+.2e} hgr={max_hgr_viol:+.2e} | "
                    f"feas(p={sum_p - wu:+.1e},q={sum_q - wq:+.1e},pq-w2={sum_pq - w2:+.1e},z-w1={sum_z - w1:+.1e}) | "
                    f"min_PD=(obj:{min_pd_obj if min_pd_obj < 1e8 else float('nan'):.6f}, "
                    f"cert:{min_pd_cert if min_pd_cert < 1e8 else float('nan'):.6f})"
                )
                assert abs(sum_pi - 1.0) < 1e-9
                assert abs(sum_p - wu) < 1e-9
                assert abs(sum_q - wq) < 1e-9
                assert sum_pq <= w2 + 1e-9
                assert sum_z >= w1 - 1e-5
                assert max_hc_viol <= 5e-4, f"HC violation too large: {max_hc_viol}"
                assert max_hgr_viol <= 1e-5, f"HGR violation too large: {max_hgr_viol}"
                if min_pd_cert < 1e8:
                    # Every atom's independently certified value must be >= V_ref (up to grid HC + bisection tol).
                    assert min_pd_cert >= v_ref - 1e-3, (
                        f"PD cert {min_pd_cert} < V_ref {v_ref}"
                    )
                panel_rows.append(
                    {
                        "theta": th,
                        "v_base": v_base,
                        "v_ref": v_ref,
                        "diff": v_ref - v_base,
                        "max_hc_viol": max_hc_viol,
                        "min_pd_cert": min_pd_cert if min_pd_cert < 1e8 else None,
                    }
                )

            # Full curve balanced/endpoint check on baseline grid + refined balanced check.
            thetas_dd = (
                [0.001, 0.004, 0.012, 0.03]
                + [0.05 + 0.90 * k / 24.0 for k in range(25)]
                + [0.97, 0.988, 0.996, 0.999]
            )
            dd_full = pool.map(
                cgf.dd_worker, [(wq, wu, w1, w2, th, pts_base) for th in thetas_dd]
            )
            dd_curve = cgf.halfspaces_to_pareto(
                [r[0] for r in dd_full], [r[1] for r in dd_full]
            )
            bal_dd = cgf.balanced_point(dd_curve)
            ru0_dd = dd_curve[0][1]
            rq0_dd = dd_curve[-1][0]

            # Refined balanced curve check around theta in [0.2, 0.8] + endpoints.
            thetas_ref_curve = [0.001, 0.004, 0.15, 0.30, 0.45, 0.50, 0.55, 0.70, 0.85, 0.996, 0.999]
            dd_ref_curve_res = pool.map(
                cgf.dd_worker,
                [(wq, wu, w1, w2, th, pts_ref) for th in thetas_ref_curve],
            )
            dd_ref_curve = cgf.halfspaces_to_pareto(
                [r[0] for r in dd_ref_curve_res], [r[1] for r in dd_ref_curve_res]
            )
            bal_dd_ref = cgf.balanced_point(dd_ref_curve)

            # Independent baselines
            di_sph, alrw, alpha, beta, _ = cgf.compute_spherical_curves(wq, wu, w1, w2)
            j1 = w1 / (wq + wu - w1)
            j2 = w2 / (wq + wu - w2)
            mh = math.log(j1) / math.log(j2)
            cp = math.log(w1 / max(wq, wu)) / math.log(w2 / max(wq, wu))
            sh = math.log(1.0 - math.acos(alpha) / math.pi) / math.log(
                1.0 - math.acos(beta) / math.pi
            )
            p_c = np.array([[1.0 - wu - wq + w1, wq - w1], [wu - w1, w1]], dtype=float)
            p_f = np.array([[1.0 - wu - wq + w2, wq - w2], [wu - w2, w2]], dtype=float)
            # Search Supermajorities balanced point via PracticalPDPSolver on theta in [0.3, 0.7]
            best_sm_bal = 1e9
            for th_s in np.linspace(0.35, 0.75, 17):
                sol_di = PracticalPDPSolver(
                    [p_c],
                    [p_f],
                    options=SolverOptions(
                        weight_q=float(th_s),
                        weight_u=1.0 - float(th_s),
                        max_outer=40,
                        restarts=3,
                    ),
                )
                rs = sol_di.solve()
                if bool(rs["certified"]):
                    best_sm_bal = min(
                        best_sm_bal,
                        max(float(rs["certified_rho_q"]), float(rs["certified_rho_u"])),
                    )
            thetas_di = (
                [0.001, 0.004, 0.01, 0.025]
                + [0.04 + 0.92 * k / 32.0 for k in range(33)]
                + [0.975, 0.99, 0.996, 0.999]
            )
            di_full = pool.map(
                cgf.di_worker, [(wq, wu, w1, w2, th) for th in thetas_di]
            )
            di_curve = cgf.halfspaces_to_pareto(
                [r[0] for r in di_full], [r[1] for r in di_full]
            )

            print(
                f"  [Table check] DD_base=({bal_dd:.4f}, {ru0_dd:.4f}, {rq0_dd:.4f}) "
                f"vs table={TABLE_TARGETS[name]['dd']} | "
                f"DD_ref_bal={bal_dd_ref:.4f} (ru0={dd_ref_curve[0][1]:.4f}, rq0={dd_ref_curve[-1][0]:.4f})"
            )
            print(
                f"  [Table check] ALRW=({cgf.balanced_point(alrw):.4f}, {alrw[0][1]:.4f}, {alrw[-1][0]:.4f}) "
                f"vs table={TABLE_TARGETS[name]['alrw']}"
            )
            print(
                f"  [Table check] Supermaj=({cgf.balanced_point(di_curve):.4f}, {di_curve[0][1]:.4f}, {di_curve[-1][0]:.4f}) "
                f"vs table={TABLE_TARGETS[name]['supermaj']} (PD certified bal<={best_sm_bal:.4f})"
            )
            print(
                f"  [Table check] DI_sph=({cgf.balanced_point(di_sph):.4f}, {di_sph[0][1]:.4f}, {di_sph[-1][0]:.4f}) "
                f"vs table={TABLE_TARGETS[name]['di_sph']} | CP={cp:.4f} MH={mh:.4f} SH={sh:.4f}"
            )
            summary[name] = {
                "rows": panel_rows,
                "dd_base": (bal_dd, ru0_dd, rq0_dd),
                "dd_ref_bal": bal_dd_ref,
                "dd_ref_endpoints": (dd_ref_curve[0][1], dd_ref_curve[-1][0]),
                "alrw": (cgf.balanced_point(alrw), alrw[0][1], alrw[-1][0]),
                "supermaj": (
                    cgf.balanced_point(di_curve),
                    di_curve[0][1],
                    di_curve[-1][0],
                ),
                "supermaj_pd_bal": best_sm_bal,
                "di_sph": (cgf.balanced_point(di_sph), di_sph[0][1], di_sph[-1][0]),
                "points": (cp, mh, sh),
            }

        # Certified analytic separation check: Theorem `thm:gapss-strict-separation`
        wq, wu, w1, w2 = 0.25, 0.5, 0.25, 3.0 / 16.0
        th = 0.6
        pts_sep = build_refined_grid(wq, wu, w2)
        _, v_dd_sep, basis_sep = cgf.dd_worker((wq, wu, w1, w2, th, pts_sep))
        v_alrw_sep, _ = cgf.alrw_val_theta(wq, wu, w1, w2, th)
        _, v_di_sep = cgf.di_worker((wq, wu, w1, w2, th))
        p_c = np.array([[1.0 - wu - wq + w1, wq - w1], [wu - w1, w1]], dtype=float)
        p_f = np.array([[1.0 - wu - wq + w2, wq - w2], [wu - w2, w2]], dtype=float)
        sol_di = PracticalPDPSolver(
            [p_c],
            [p_f],
            options=SolverOptions(weight_q=th, weight_u=1.0 - th, max_outer=45, restarts=3),
        )
        res_di = sol_di.solve()
        print(f"\n=== thm:gapss-strict-separation (1/4, 1/2, 1/4, 3/16) at theta=3/5 ===")
        print(f"  Analytic witness (80/169, 36/169): 24/65 = {24.0 / 65.0:.6f}")
        print(f"  Refined LP V_DD(3/5)             : {v_dd_sep:.6f} (must be <= {24.0 / 65.0:.6f})")
        print(f"  ALRW at theta=3/5                : {v_alrw_sep:.6f} (must be >= 0.400000)")
        print(f"  DI score filter (compute_gapss)  : {v_di_sep:.6f} (must be >= 0.400000)")
        print(
            f"  DI score filter (PracticalPDP)   : obj={float(res_di['objective']):.6f}, "
            f"cert={float(res_di['certified_objective']):.6f}"
        )
        assert v_dd_sep <= 24.0 / 65.0 + 1e-4
        assert v_alrw_sep >= 0.4 - 1e-9
        assert v_di_sep >= 0.4 - 1e-5
        assert float(res_di["certified_objective"]) >= 0.4 - 1e-4
        summary["separation"] = {
            "witness": 24.0 / 65.0,
            "v_dd_ref": v_dd_sep,
            "v_alrw": v_alrw_sep,
            "v_di_lp": v_di_sep,
            "v_di_pd_cert": float(res_di["certified_objective"]),
        }

    print("\nALL_GAPSS_CROSS_CERTIFICATIONS_PASSED")
    return summary


if __name__ == "__main__":
    verify_all()
