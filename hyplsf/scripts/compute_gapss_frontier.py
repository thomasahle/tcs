"""Reproducible computation of time-space trade-off frontiers for binary GapSS.

Computes the exact half-space intersection characterizing A_DD(w_q, w_u, w_1, w_2)
(Proposition `prop:dd-halfspace` in `dnns.tex`), together with the
Ahle-Knudsen (2020) Supermajorities, ALRW Spherical LSF, DI Spherical LSF,
Chosen Path, MinHash, and SimHash baselines displayed in Figure 1 and Table 1.

Usage:
    python scripts/compute_gapss_frontier.py
    python scripts/compute_gapss_frontier.py --out scripts/data/gapss_frontier.json
"""

from __future__ import annotations

import argparse
import json
import math
from multiprocessing import Pool
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple


X_GRID_BASE: List[float] = (
    [0.0]
    + [math.exp(k * 0.45) for k in range(-14, 15)]
    + [0.85, 0.95, 0.99, 1.01, 1.05, 1.15, 3.0, 15.0, 200.0]
)

BENCHMARK_PANELS: Dict[str, Tuple[float, float, float, float]] = {
    "panel_a": (0.001, 0.0009, 0.0008, 0.0002),
    "panel_b": (0.1, 0.2, 0.1, 0.05),
}


def binary_kl(t: float, p: float) -> float:
    """Binary KL divergence d(t || p) for t, p in [0, 1]."""
    if t <= 0.0:
        return -math.log(1.0 - p) if p < 1.0 else float("inf")
    if t >= 1.0:
        return -math.log(p) if p > 0.0 else float("inf")
    if p <= 0.0 or p >= 1.0:
        return float("inf")
    return t * math.log(t / p) + (1.0 - t) * math.log((1.0 - t) / (1.0 - p))


def kl2x2_fixed_marginals(
    tq: float, tu: float, wq: float, wu: float, w: float
) -> float:
    """Exact inf_{T: E[Q]=tq, E[U]=tu} D(T || P) for binary 2x2 law P(wq, wu, w).

    Solves the closed-form quadratic equation for the I-projection t1 = T(1, 1).
    Parameters satisfy 0 <= w <= min(wq, wu) and tq, tu in [0, 1].
    """
    p11 = w
    p10 = wq - w
    p01 = wu - w
    p00 = 1.0 - wq - wu + w
    lo = max(0.0, tq + tu - 1.0)
    hi = min(tq, tu)
    if lo > hi + 1e-15:
        return float("inf")

    if p10 <= 1e-15:
        if tq > tu + 1e-12:
            return float("inf")
        t1 = tq
    elif p01 <= 1e-15:
        if tu > tq + 1e-12:
            return float("inf")
        t1 = tu
    elif p11 <= 1e-15:
        if lo > 1e-12:
            return float("inf")
        t1 = 0.0
    elif p00 <= 1e-15:
        if hi < tq + tu - 1.0 - 1e-12:
            return float("inf")
        t1 = tq + tu - 1.0
    else:
        cross_ratio = (p11 * p00) / (p10 * p01)
        if abs(cross_ratio - 1.0) < 1e-12:
            t1 = tq * tu
        else:
            a_coef = cross_ratio - 1.0
            b_coef = -(cross_ratio * (tq + tu) + (1.0 - tq - tu))
            c_coef = cross_ratio * tq * tu
            sdisc = math.sqrt(max(0.0, b_coef * b_coef - 4.0 * a_coef * c_coef))
            r1 = (-b_coef - sdisc) / (2.0 * a_coef)
            r2 = (-b_coef + sdisc) / (2.0 * a_coef)
            t1 = r1 if (lo - 1e-12 <= r1 <= hi + 1e-12) else r2
            t1 = max(lo, min(hi, t1))

    res = 0.0
    for tv, pv in (
        (t1, p11),
        (max(0.0, tq - t1), p10),
        (max(0.0, tu - t1), p01),
        (max(0.0, 1.0 - tq - tu + t1), p00),
    ):
        if tv > 1e-15:
            if pv <= 1e-15:
                return float("inf")
            res += tv * math.log(tv / pv)
    return max(0.0, res)


def alrw_val_theta(
    wq: float, wu: float, w1: float, w2: float, theta: float
) -> Tuple[float, Tuple[float, float]]:
    """Exact inf (theta*rho_q + (1-theta)*rho_u) for ALRW spherical LSF."""
    denom = math.sqrt(wq * (1.0 - wq) * wu * (1.0 - wu))
    alpha = (w1 - wq * wu) / denom
    beta = (w2 - wq * wu) / denom
    a_eff = (alpha - beta) / (1.0 - beta)
    radius = math.sqrt(max(0.0, 1.0 - a_eff * a_eff))
    if theta <= 1e-12:
        return 0.0, (radius * radius, 0.0)
    if theta >= 1.0 - 1e-12:
        return 0.0, (0.0, (radius / a_eff) ** 2)
    denom_l = 1.0 / theta + (a_eff * a_eff) / (1.0 - theta)
    x = (radius / denom_l) / theta
    y = (radius / denom_l) * a_eff / (1.0 - theta)
    return theta * x * x + (1.0 - theta) * y * y, (x * x, y * y)


def _log_lp_norm(
    w0: float, a0: float, w1: float, a1: float, exp_p: float
) -> float:
    """Overflow-safe log((w0 * a0^exp_p + w1 * a1^exp_p)^(1/exp_p))."""
    m = a0 if a0 >= a1 else a1
    if m <= 0.0:
        return -1e300
    r0 = a0 / m
    r1 = a1 / m
    t0 = (
        w0 * math.exp(exp_p * math.log(r0))
        if (r0 > 0.0 and exp_p * math.log(r0) > -700.0)
        else (w0 if r0 == 1.0 else 0.0)
    )
    t1 = (
        w1 * math.exp(exp_p * math.log(r1))
        if (r1 > 0.0 and exp_p * math.log(r1) > -700.0)
        else (w1 if r1 == 1.0 else 0.0)
    )
    return math.log(m) + math.log(t0 + t1) / exp_p


def in_hc_exact(
    p: float, q: float, z: float, r_prime: float, s: float
) -> bool:
    """Check whether (r, s) belongs to HC(P(q, p, z)) where 1/r + 1/r' = 1.

    Uses the exact second-order (HGR/chi^2) necessary condition, the x -> inf
    extreme test function f = (0, 1), and a rich adaptive grid of f = (1, x).
    """
    hgr2 = ((z - p * q) ** 2) / (p * (1.0 - p) * q * (1.0 - q))
    if hgr2 > (s - 1.0) / (r_prime - 1.0) + 1e-11:
        return False
    p1 = z / q
    p0 = (p - z) / (1.0 - q)
    omq = 1.0 - q
    omp = 1.0 - p
    if _log_lp_norm(omq, p0, q, p1, r_prime) > math.log(p) / s + 1e-11:
        return False
    eps_s = min(0.05, 0.5 / r_prime)
    extra_x = (1.0 - eps_s, 1.0 + eps_s, 1.0 - 3.0 * eps_s, 1.0 + 3.0 * eps_s)
    for x in X_GRID_BASE:
        xm1 = x - 1.0
        a0 = 1.0 + p0 * xm1
        a1 = 1.0 + p1 * xm1
        if (
            _log_lp_norm(omq, a0, q, a1, r_prime)
            > _log_lp_norm(omp, 1.0, p, x, s) + 1e-11
        ):
            return False
    for x in extra_x:
        if x > 0.0:
            xm1 = x - 1.0
            a0 = 1.0 + p0 * xm1
            a1 = 1.0 + p1 * xm1
            if (
                _log_lp_norm(omq, a0, q, a1, r_prime)
                > _log_lp_norm(omp, 1.0, p, x, s) + 1e-11
            ):
                return False
    return True


def z_max_hc_exact(p: float, q: float, val_v: float, theta: float) -> float:
    """Largest z in [p*q, min(p, q)] with (1/theta, 1/(1-theta+V)) in HC(P)."""
    if p <= 1e-12 or p >= 1.0 - 1e-12 or q <= 1e-12 or q >= 1.0 - 1e-12:
        return min(p, q)
    if val_v >= theta - 1e-12:
        return p * q
    r_prime = 1.0 / (1.0 - theta)
    s = 1.0 / (1.0 - theta + val_v)
    hgr_cap = p * q + math.sqrt(
        max(0.0, (s - 1.0) / (r_prime - 1.0))
        * p
        * (1.0 - p)
        * q
        * (1.0 - q)
    )
    lo = p * q
    hi = min(min(p, q), hgr_cap)
    if hi <= lo + 1e-14:
        return lo
    if in_hc_exact(p, q, hi, r_prime, s):
        return hi
    for _ in range(18):
        mid = 0.5 * (lo + hi)
        if in_hc_exact(p, q, mid, r_prime, s):
            lo = mid
        else:
            hi = mid
    return lo


def solve_4var_lp(
    columns: Sequence[Tuple[float, float, float, float]],
    b_vec: Tuple[float, float, float, float],
) -> Tuple[float, Optional[List[Tuple[float, Tuple[float, float, float, float]]]]]:
    """Two-phase revised simplex for the 4-constraint GapSS adversary LP.

    Maximizes sum_j c_j x_j subject to:
        sum_j x_j = 1, sum_j p_j x_j = w_u, sum_j q_j x_j = w_q,
        sum_j p_j q_j x_j <= w_2, x_j >= 0.
    """
    n_orig = len(columns)
    cols = [(1.0, p, q, pq, z) for (p, q, pq, z) in columns]
    cols.append((0.0, 0.0, 0.0, 1.0, 0.0))  # slack for pq <= w2
    n_real = len(cols)
    art_cols = [
        (1.0, 0.0, 0.0, 0.0, -1.0),
        (0.0, 1.0, 0.0, 0.0, -1.0),
        (0.0, 0.0, 1.0, 0.0, -1.0),
    ]
    all_cols = cols + art_cols

    def solve_4x4(
        mat: List[List[float]], rhs: List[float]
    ) -> Optional[List[float]]:
        aug = [mat[i][:] + [rhs[i]] for i in range(4)]
        for col in range(4):
            piv = max(range(col, 4), key=lambda r: abs(aug[r][col]))
            if abs(aug[piv][col]) < 1e-14:
                return None
            aug[col], aug[piv] = aug[piv], aug[col]
            div = aug[col][col]
            for j in range(col, 5):
                aug[col][j] /= div
            for r in range(4):
                if r != col:
                    fac = aug[r][col]
                    for j in range(col, 5):
                        aug[r][j] -= fac * aug[col][j]
        return [aug[i][4] for i in range(4)]

    def run_simplex(
        basis: List[int],
        col_list: List[Tuple[float, float, float, float, float]],
        obj_override: List[float],
        max_iter: int = 400,
    ) -> Tuple[Optional[float], Optional[List[int]], Optional[List[float]]]:
        n_c = len(col_list)
        for _ in range(max_iter):
            b_mat = [[col_list[basis[j]][i] for j in range(4)] for i in range(4)]
            c_b = [obj_override[basis[j]] for j in range(4)]
            b_t = [[b_mat[j][i] for j in range(4)] for i in range(4)]
            y = solve_4x4(b_t, c_b)
            if y is None:
                return None, None, None
            best_rc = 1e-10
            enter = -1
            for j in range(n_c):
                col = col_list[j]
                rc = obj_override[j] - (
                    y[0] * col[0] + y[1] * col[1] + y[2] * col[2] + y[3] * col[3]
                )
                if rc > best_rc:
                    best_rc = rc
                    enter = j
            if enter == -1:
                x_b = solve_4x4(b_mat, list(b_vec))
                if x_b is None:
                    return None, None, None
                val = sum(c_b[i] * x_b[i] for i in range(4))
                return val, basis, x_b
            d_vec = solve_4x4(b_mat, list(col_list[enter][:4]))
            x_b = solve_4x4(b_mat, list(b_vec))
            if d_vec is None or x_b is None:
                return None, None, None
            leave = -1
            min_ratio = float("inf")
            for i in range(4):
                if d_vec[i] > 1e-12:
                    ratio = max(0.0, x_b[i]) / d_vec[i]
                    if ratio < min_ratio - 1e-13 or (
                        abs(ratio - min_ratio) <= 1e-13
                        and (leave == -1 or basis[i] < basis[leave])
                    ):
                        min_ratio = ratio
                        leave = i
            if leave == -1:
                return float("inf"), basis, x_b
            basis[leave] = enter
        b_mat = [[col_list[basis[j]][i] for j in range(4)] for i in range(4)]
        c_b = [obj_override[basis[j]] for j in range(4)]
        x_b = solve_4x4(b_mat, list(b_vec))
        if x_b is None:
            return None, None, None
        return sum(c_b[i] * x_b[i] for i in range(4)), basis, x_b

    obj1 = [0.0] * n_real + [-1.0, -1.0, -1.0]
    basis = [n_real, n_real + 1, n_real + 2, n_orig]
    val1, basis, _ = run_simplex(basis, all_cols, obj1)
    if val1 is None or basis is None or val1 < -1e-7:
        return -1.0, None
    obj2 = [c[4] for c in cols] + [-1e6, -1e6, -1e6]
    val2, basis, x_b = run_simplex(basis, all_cols, obj2)
    if val2 is None or basis is None or x_b is None:
        return -1.0, None
    atoms = []
    for i in range(4):
        idx = basis[i]
        if idx < n_orig and x_b[i] > 1e-9:
            atoms.append((x_b[i], columns[idx]))
    return val2, atoms


def dd_worker(
    args: Tuple[float, float, float, float, float, Sequence[float]]
) -> Tuple[float, float, Optional[List[Tuple[float, Tuple[float, float, float, float]]]]]:
    """Compute underline{V}_DD(theta) by bisection on the 4-constraint LP."""
    wq, wu, w1, w2, theta, pts = args
    b_vec = (1.0, wu, wq, w2)
    v_alrw, _ = alrw_val_theta(wq, wu, w1, w2, theta)
    lo_v = 0.0
    hi_v = min(theta, v_alrw * 1.02 + 1e-6)
    best_atoms = None
    for _ in range(18):
        mid_v = 0.5 * (lo_v + hi_v)
        columns = [
            (p, q, p * q, z_max_hc_exact(p, q, mid_v, theta))
            for p in pts
            for q in pts
        ]
        max_z, atoms = solve_4var_lp(columns, b_vec)
        if max_z >= w1 - 1e-8:
            lo_v = mid_v
            best_atoms = atoms
        else:
            hi_v = mid_v
    return theta, 0.5 * (lo_v + hi_v), best_atoms


def di_sph_val_theta(
    wq: float, wu: float, w1: float, w2: float, theta: float
) -> float:
    """Exact inf (theta*rho_q + (1-theta)*rho_u) for DI Spherical LSF."""
    denom = math.sqrt(wq * (1.0 - wq) * wu * (1.0 - wu))
    alpha = (w1 - wq * wu) / denom
    beta = (w2 - wq * wu) / denom
    best = float("inf")
    for k in range(401):
        t = k / 400.0
        x = alpha * ((1.0 / (alpha * alpha)) ** t)
        rq = ((1.0 - alpha * x) ** 2 / (1.0 - alpha * alpha)) / (
            (1.0 - beta * x) ** 2 / (1.0 - beta * beta)
        )
        ru = ((x - alpha) ** 2 / (1.0 - alpha * alpha)) / (
            (1.0 - beta * x) ** 2 / (1.0 - beta * beta)
        )
        val = theta * rq + (1.0 - theta) * ru
        if val < best:
            best = val
    return best


def di_worker(
    args: Tuple[float, float, float, float, float]
) -> Tuple[float, float]:
    """Compute inf (theta*rho_q + (1-theta)*rho_u) for Supermajorities."""
    wq, wu, w1, w2, theta = args
    best = di_sph_val_theta(wq, wu, w1, w2, theta)

    def make_grid(p: float) -> List[float]:
        pts = [0.0, 1.0]
        for k in range(1, 50):
            pts.append(k / 50.0)
        for eps in (1e-4, 3e-4, 1e-3, 3e-3, 1e-2, 3e-2, 0.08):
            if 0.0 < p + eps < 1.0:
                pts.append(p + eps)
            if 0.0 < p - eps < 1.0:
                pts.append(p - eps)
        if p < 0.05:
            for k in range(-6, 25):
                x = p * (1.35 ** k)
                if 0.0 < x < 1.0:
                    pts.append(x)
        return sorted(set(pts))

    tqs = make_grid(wq)
    tus = make_grid(wu)
    best_pt: Optional[Tuple[float, float]] = None

    def try_pair(tq: float, tu: float) -> None:
        nonlocal best, best_pt
        dq = binary_kl(tq, wq)
        du = binary_kl(tu, wu)
        dt1 = kl2x2_fixed_marginals(tq, tu, wq, wu, w1)
        dt2 = kl2x2_fixed_marginals(tq, tu, wq, wu, w2)
        if dt2 > dq + 1e-13 and dt2 > dt1:
            rq = max(0.0, (dt1 - dq) / (dt2 - dq))
            ru = max(0.0, (dt1 - du) / (dt2 - dq))
            obj = theta * rq + (1.0 - theta) * ru
            if obj < best:
                best = obj
                best_pt = (tq, tu)

    for tu in tus:
        for tq in tqs:
            try_pair(tq, tu)
    for tq in tqs:
        tu = tq * (w1 / wq) + (1.0 - tq) * ((wu - w1) / (1.0 - wq))
        try_pair(tq, tu)
    for tu in tus:
        tq = tu * (w1 / wu) + (1.0 - tu) * ((wq - w1) / (1.0 - wu))
        try_pair(tq, tu)

    if best_pt is not None:
        tq0, tu0 = best_pt
        step = max(1e-4, min(0.02, 0.5 * abs(tq0 - wq) + 1e-4))
        for _ in range(12):
            for dtq in (-step, -step / 3.0, 0.0, step / 3.0, step):
                for dtu in (-step, -step / 3.0, 0.0, step / 3.0, step):
                    tq = max(0.0, min(1.0, tq0 + dtq))
                    tu = max(0.0, min(1.0, tu0 + dtu))
                    try_pair(tq, tu)
            if best_pt is not None:
                tq0, tu0 = best_pt
            step *= 0.45
    return theta, best


def halfspaces_to_pareto(
    thetas: Sequence[float], vals: Sequence[float]
) -> List[Tuple[float, float]]:
    """Intersect half-spaces {theta*x + (1-theta)*y >= val} in R_{>=0}^2."""
    box = 10.0
    poly = [(0.0, 0.0), (box, 0.0), (box, box), (0.0, box)]
    for th, val in zip(thetas, vals):
        a, b, c = th, 1.0 - th, val
        new_poly: List[Tuple[float, float]] = []
        n_v = len(poly)
        for i in range(n_v):
            p1 = poly[i]
            p2 = poly[(i + 1) % n_v]
            d1 = a * p1[0] + b * p1[1] - c
            d2 = a * p2[0] + b * p2[1] - c
            in1 = d1 >= -1e-12
            in2 = d2 >= -1e-12
            if in1:
                new_poly.append(p1)
            if in1 != in2:
                t = d1 / (d1 - d2)
                new_poly.append(
                    (p1[0] + t * (p2[0] - p1[0]), p1[1] + t * (p2[1] - p1[1]))
                )
        poly = new_poly
        if not poly:
            break
    pts = [(x, y) for (x, y) in poly if x < box - 1e-4 and y < box - 1e-4]
    pts.sort(key=lambda p: (p[0], -p[1]))
    clean: List[Tuple[float, float]] = []
    for x, y in pts:
        if not clean or math.hypot(x - clean[-1][0], y - clean[-1][1]) > 1e-4:
            clean.append((max(0.0, x), max(0.0, y)))
    mono: List[Tuple[float, float]] = []
    for x, y in clean:
        while mono and y > mono[-1][1] + 1e-6:
            mono.pop()
        mono.append((x, y))
    return mono


def compute_spherical_curves(
    wq: float, wu: float, w1: float, w2: float, n_pts: int = 60
) -> Tuple[
    List[Tuple[float, float]],
    List[Tuple[float, float]],
    float,
    float,
    float,
]:
    """Compute exact DI Spherical LSF and ALRW curves via affine embedding."""
    denom = math.sqrt(wq * (1.0 - wq) * wu * (1.0 - wu))
    alpha = (w1 - wq * wu) / denom
    beta = (w2 - wq * wu) / denom

    di_sph = []
    for k in range(n_pts + 1):
        t = k / n_pts
        x = alpha * ((1.0 / (alpha * alpha)) ** t)
        rq = ((1.0 - alpha * x) ** 2 / (1.0 - alpha * alpha)) / (
            (1.0 - beta * x) ** 2 / (1.0 - beta * beta)
        )
        ru = ((x - alpha) ** 2 / (1.0 - alpha * alpha)) / (
            (1.0 - beta * x) ** 2 / (1.0 - beta * beta)
        )
        di_sph.append((rq, ru))
    di_sph.sort(key=lambda p: p[0])

    a_eff = (alpha - beta) / (1.0 - beta)
    radius = math.sqrt(1.0 - a_eff * a_eff)
    alrw = []
    for k in range(n_pts + 1):
        s_rq = radius * (k / n_pts)
        s_ru = (radius - s_rq) / a_eff
        alrw.append((s_rq * s_rq, s_ru * s_ru))
    alrw.sort(key=lambda p: p[0])
    return di_sph, alrw, alpha, beta, a_eff


def balanced_point(curve: Sequence[Tuple[float, float]]) -> Optional[float]:
    """Interpolate the balanced exponent rho_q = rho_u on a Pareto curve."""
    for i in range(len(curve) - 1):
        x1, y1 = curve[i]
        x2, y2 = curve[i + 1]
        d1 = y1 - x1
        d2 = y2 - x2
        if d1 >= -1e-9 and d2 <= 1e-9:
            t = d1 / (d1 - d2) if abs(d1 - d2) > 1e-12 else 0.0
            return x1 + t * (x2 - x1)
    return None


def build_marginal_grid(
    wq: float, wu: float, w2: float, n_uniform: int = 26
) -> List[float]:
    """Construct the 1D marginal grid for the four-constraint GapSS LP."""
    pts = [0.0, 1.0, wu, wq]
    for candidate in (
        w2 / wq if wq > 0.0 else -1.0,
        w2 / wu if wu > 0.0 else -1.0,
        (wu - w2) / (1.0 - wq) if 1.0 - wq > 1e-9 else -1.0,
        (wq - w2) / (1.0 - wu) if 1.0 - wu > 1e-9 else -1.0,
    ):
        if 0.0 <= candidate <= 1.0:
            pts.append(candidate)
    for k in range(1, n_uniform):
        pts.append(k / float(n_uniform))
    for p0 in (wu, wq):
        if p0 < 0.05:
            for mult in (0.5, 2.0, 5.0, 20.0):
                if p0 * mult < 1.0:
                    pts.append(p0 * mult)
    return sorted(set(round(x, 8) for x in pts if 0.0 <= x <= 1.0))


def run_panel(
    pool: Pool, key: str, wq: float, wu: float, w1: float, w2: float
) -> Dict[str, object]:
    """Compute all curves and summary exponents for one GapSS benchmark panel."""
    pts = build_marginal_grid(wq, wu, w2)
    thetas_di = (
        [0.001, 0.004, 0.01, 0.025]
        + [0.04 + 0.92 * k / 32.0 for k in range(33)]
        + [0.975, 0.99, 0.996, 0.999]
    )
    thetas_dd = (
        [0.001, 0.004, 0.012, 0.03]
        + [0.05 + 0.90 * k / 24.0 for k in range(25)]
        + [0.97, 0.988, 0.996, 0.999]
    )

    di_res = pool.map(di_worker, [(wq, wu, w1, w2, th) for th in thetas_di])
    dd_res = pool.map(
        dd_worker, [(wq, wu, w1, w2, th, pts) for th in thetas_dd]
    )

    # Verify Proposition `prop:gapss-dominance` against ALRW at every theta.
    for th, v_dd, _ in dd_res:
        v_alrw, _ = alrw_val_theta(wq, wu, w1, w2, th)
        assert v_dd <= v_alrw + 2e-3, (
            f"DD > ALRW at theta={th}: {v_dd} vs {v_alrw}"
        )

    di_sm = halfspaces_to_pareto([r[0] for r in di_res], [r[1] for r in di_res])
    dd_pdp = halfspaces_to_pareto([r[0] for r in dd_res], [r[1] for r in dd_res])
    di_sph, alrw, alpha, beta, a_eff = compute_spherical_curves(wq, wu, w1, w2)

    # Verify Proposition `prop:dd-halfspace`: gap between V_env and V_underline.
    max_concave_gap = max(
        min(th * x + (1.0 - th) * y for x, y in dd_pdp) - v_dd
        for th, v_dd, _ in dd_res
    )

    j1 = w1 / (wq + wu - w1)
    j2 = w2 / (wq + wu - w2)
    mh = math.log(j1) / math.log(j2)
    cp = math.log(w1 / max(wq, wu)) / math.log(w2 / max(wq, wu))
    sh = math.log(1.0 - math.acos(alpha) / math.pi) / math.log(
        1.0 - math.acos(beta) / math.pi
    )

    bal_dd = balanced_point(dd_pdp)
    bal_alrw = balanced_point(alrw)
    bal_sm = balanced_point(di_sm)
    bal_sph = balanced_point(di_sph)
    assert bal_dd is not None and bal_alrw is not None
    assert bal_sm is not None and bal_sph is not None

    print(f"\n[{key}] wq={wq}, wu={wu}, w1={w1}, w2={w2}")
    print(f"  max(V_env - V_underline) = {max_concave_gap:.3e}")
    print(
        f"  DD-PDP (this paper) : bal={bal_dd:.4f} | "
        f"rho_u(0)={dd_pdp[0][1]:.4f}, rho_q(0)={dd_pdp[-1][0]:.4f}"
    )
    print(
        f"  Spherical LSF (ALRW): bal={bal_alrw:.4f} | "
        f"rho_u(0)={alrw[0][1]:.4f}, rho_q(0)={alrw[-1][0]:.4f}"
    )
    print(
        f"  Supermajorities     : bal={bal_sm:.4f} | "
        f"rho_u(0)={di_sm[0][1]:.4f}, rho_q(0)={di_sm[-1][0]:.4f}"
    )
    print(
        f"  DI Spherical LSF    : bal={bal_sph:.4f} | "
        f"rho_u(0)={di_sph[0][1]:.4f}, rho_q(0)={di_sph[-1][0]:.4f}"
    )
    print(f"  ChosenPath={cp:.4f}, MinHash={mh:.4f}, SimHash={sh:.4f}")

    return {
        "params": {
            "wq": wq,
            "wu": wu,
            "w1": w1,
            "w2": w2,
            "alpha": alpha,
            "beta": beta,
            "a_eff": a_eff,
        },
        "max_concave_gap": max_concave_gap,
        "dd_pdp": dd_pdp,
        "di_sm": di_sm,
        "alrw": alrw,
        "di_sph": di_sph,
        "points": {"minhash": mh, "chosen_path": cp, "simhash": sh},
        "balanced": {
            "dd_pdp": bal_dd,
            "alrw": bal_alrw,
            "di_sm": bal_sm,
            "di_sph": bal_sph,
        },
        "endpoints": {
            "dd_pdp": {"rho_u0": dd_pdp[0][1], "rho_q0": dd_pdp[-1][0]},
            "alrw": {"rho_u0": alrw[0][1], "rho_q0": alrw[-1][0]},
            "di_sm": {"rho_u0": di_sm[0][1], "rho_q0": di_sm[-1][0]},
            "di_sph": {"rho_u0": di_sph[0][1], "rho_q0": di_sph[-1][0]},
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--out",
        type=Path,
        default=Path(__file__).resolve().parent / "data" / "gapss_frontier.json",
        help="Path to write JSON frontier data.",
    )
    args = parser.parse_args()

    with Pool() as pool:
        data = {
            key: run_panel(pool, key, *params)
            for key, params in BENCHMARK_PANELS.items()
        }

    args.out.parent.mkdir(parents=True, exist_ok=True)
    with args.out.open("w", encoding="utf-8") as fh:
        json.dump(data, fh, indent=2)
    print(f"\nSaved frontier data to {args.out}")


if __name__ == "__main__":
    main()
