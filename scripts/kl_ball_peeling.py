"""Practical 1-Point L2-Ball-or-Filter Peeling & Dimension-Free Feature Peeling.

Implements the upgraded data-dependent algorithms of Appendices F--G of
``dnns.tex``:

* **Case 1 (Hilbert-Space 1-Point L2^2-Ball Peeling, ``lem:hilbert-peeling``):**
  Embeds finite-alphabet strings ``u in U^d`` into the one-hot Hilbert space
  ``H_{U,d} = (R^U)^d`` on the root sphere ``R_0 = 1 - 1/|U|`` around
  ``w_0 = Unif(U)^d``.  Each trial draws a *single* point ``u* in S`` (no
  ``m``-sample ``beta^{-m}`` blowup and no Laplace smoothing), forms the convex
  update ``hat_w = (1 - eta) w + eta delta_{u*}``, and peels dense balls
  ``C = S cap B_2(hat_w, R_v - eta_drop)`` whenever ``|C| >= beta_prime * |S|``.
  (The legacy multi-sample KL-ball peeling utilities remain available for
  backward compatibility.)
* **Exact M-Capped Relative Entropy (``lem:capped-kl``):**
  Computes ``D(T || w)^{(M)} = sup_{h in [M^{-1}, M], E_w[h] = 1} E_T[log h]``
  exactly in ``O(|U| log |U|)`` operations via sorting the at most ``2|U|``
  KKT breakpoints (and in exact closed form for binary ``|U| = 2``).
* **Case 2 (Universal Sanov KL-Filter Node, ``thm:kl-peeling``):**
  Quantizes coordinate marginals ``w_1, ..., w_d`` using decoupled mesh
  ``sigma_net`` and exact bucket centroids ``bar_w_k``, splits marginal
  outliers ``S_out`` using ``sigma_out = sigma_net / |U|``, and builds either:
  - **Universal Sanov filters** (default when ``local_close_fn=None``):
    ``M_eff``-capped Sanov-``U`` buckets ``D(U_hat_{S_j} || bar_w_k)^{(M_eff)}``
    paired with uncapped Sanov-``Q`` query routing ``D(Q_hat_{S_j} || Q^{(k)})``
    (Equation ``eq:routing-rule``), requiring *no* update or query log-tilt
    grids and working natively on inverted, permuted, or asymmetric
    ``|U| != |Q|`` channels; or
  - **Tuned 1- or 2-bucket independent-far filters** (when ``local_close_fn``
    is supplied) via ``DataDependentPDPSolver``.
* **Dimension-Free 1D Feature-Space Peeling (``thm:feature-peeling``,
  ``lem:explicit-second-order-tilts``, ``cor:quantized-alrw-poly``):**
  ``FeatureSpacePeelingIndex`` runs 1-point ``L2^2``-ball peeling directly in
  ``H_{1,d} = R^d`` on bounded observables ``f(u_i) / B in [-1, 1]`` with a 1D
  centroid net on ``[-1, 1]`` and explicit affine tilts—achieving the
  data-dependent Gaussian/ALRW frontier with *zero* dependence on ``|U|`` or
  ``|Q|`` (including continuous real-valued data and ``B``-bin quantized
  Gaussians).

Also provides a matching ``DataIndependentLSFIndex`` baseline and clustered
synthetic dataset generators (binary, inverted/asymmetric multi-alphabet, and
continuous/quantized-Gaussian) for validation and benchmarking.
"""

from __future__ import annotations

from dataclasses import dataclass
import math
from time import perf_counter
from typing import Callable, Dict, List, Optional, Sequence, Tuple

import numpy as np

from practical_pdp_solver import (
    Array,
    DataDependentPDPSolver,
    PracticalPDPSolver,
    SolverOptions,
    _marginals,
)


# ---------------------------------------------------------------------------
# Coordinate marginals & Hilbert / Bregman parallel-axis identities
# ---------------------------------------------------------------------------


def empirical_coordinate_marginals(data: Array, alphabet_size: int) -> Array:
    """Return empirical coordinate marginals P_bar_{S, i} of shape ``(d, |U|)``."""
    n, d = data.shape
    if n == 0:
        return np.full((d, alphabet_size), 1.0 / alphabet_size, dtype=float)
    if alphabet_size == 2:
        p1 = data.mean(axis=0, dtype=float)
        return np.stack([1.0 - p1, p1], axis=1)
    out = np.zeros((d, alphabet_size), dtype=float)
    for x in range(alphabet_size):
        out[:, x] = np.mean(data == x, axis=0)
    return out


def l2_onehot_radii(data: Array, w: Array) -> Array:
    """Compute R_2(u, w) = (1/d) sum_i ||delta_{u_i} - w_i||_2^2 for rows of ``data``.

    Parameters
    ----------
    data : Array, shape (n, d)
        Integer entries in ``{0, ..., |U| - 1}``.
    w : Array, shape (d, |U|)
        Coordinate centers (rows typically in the simplex ``Delta(U)``).
    """
    d = data.shape[1]
    w_norm2 = float(np.sum(w * w)) / d
    if w.shape[1] == 2:
        # 1 + ||w_i||^2 - 2 w_i(u_i) = (1 + ||w_i||^2 - 2 w_{i,0}) - 2(w_{i,1} - w_{i,0}) u_i
        base = 1.0 + w_norm2 - 2.0 * float(w[:, 0].mean())
        diff = (-2.0 * (w[:, 1] - w[:, 0])) / d
        return base + data.astype(float) @ diff
    wu = w[np.arange(d)[None, :], data].mean(axis=1)
    return 1.0 + w_norm2 - 2.0 * wu


def hilbert_parallel_axis_check(
    data: Array, w: Array, alphabet_size: int
) -> Tuple[float, float, float]:
    """Verify Lemma ``lem:hilbert-peeling``(i) on one-hot embeddings.

    Checks ``E[R_2(u, w)] == E[R_2(u, P_bar)] + (1/d) sum_i ||P_bar_i - w_i||_2^2``.
    Returns ``(lhs, rhs, abs_error)``.
    """
    lhs = float(l2_onehot_radii(data, w).mean())
    p_bar = empirical_coordinate_marginals(data, alphabet_size)
    r_bar = float(l2_onehot_radii(data, p_bar).mean())
    shift = float(np.sum((p_bar - w) ** 2)) / data.shape[1]
    rhs = r_bar + shift
    return lhs, rhs, abs(lhs - rhs)


def kl_radii(data: Array, w: Array) -> Array:
    """Compute R_KL(u, w) = (1/d) sum_i log(1 / w[i, u_i]) for all rows u of ``data``."""
    d = data.shape[1]
    log_inv_w = -np.log(np.maximum(w, 1e-300))
    if w.shape[1] == 2:
        c0 = float(log_inv_w[:, 0].mean())
        diff = (log_inv_w[:, 1] - log_inv_w[:, 0]) / d
        return c0 + data.astype(float) @ diff
    return log_inv_w[np.arange(d)[None, :], data].mean(axis=1)


def bregman_parallel_axis_check(
    data: Array, w: Array, alphabet_size: int
) -> Tuple[float, float, float]:
    """Verify the Bregman parallel-axis identity E[R_KL(u, w)] == E[R_KL(u, P_bar)] + D(P_bar || w)."""
    lhs = float(kl_radii(data, w).mean())
    p_bar = empirical_coordinate_marginals(data, alphabet_size)
    r_bar = float(kl_radii(data, np.maximum(p_bar, 1e-300)).mean())
    mask = p_bar > 0.0
    kl_shift = (
        float(np.sum(p_bar[mask] * np.log(p_bar[mask] / np.maximum(w[mask], 1e-300))))
        / data.shape[1]
    )
    rhs = r_bar + kl_shift
    return lhs, rhs, abs(lhs - rhs)


# ---------------------------------------------------------------------------
# Exact M-capped relative entropy KKT solver (lem:capped-kl) & Sanov KL
# ---------------------------------------------------------------------------


def exact_kl_divergence(t_dist: Array, w_dist: Array) -> float:
    """Compute exact relative entropy D(T || w) in nats (inf if T not << w)."""
    t = np.asarray(t_dist, dtype=float)
    w = np.asarray(w_dist, dtype=float)
    pos = t > 0.0
    if not np.any(pos):
        return 0.0
    if np.any(w[pos] <= 0.0):
        return float("inf")
    val = float(np.sum(t[pos] * np.log(t[pos] / w[pos])))
    return max(0.0, val)


def capped_kl_divergence(
    t_dist: Array, w_dist: Array, m_cap: float
) -> Tuple[float, Array]:
    """Exact ``O(|U| log |U|)`` KKT solver for M-capped relative entropy (``lem:capped-kl``).

    Computes
        ``D(T || w)^{(M)} = sup_{h: U -> [M^{-1}, M], E_w[h] = 1} E_T[log h]``
    and returns ``(value, h_star)``.

    Parameters
    ----------
    t_dist : Array, shape (|U|,)
        Empirical distribution ``T in Delta(U)``.
    w_dist : Array, shape (|U|,)
        Reference distribution ``w in Delta(U)``.
    m_cap : float
        Likelihood-ratio cap ``M >= 2.0``.
    """
    t = np.asarray(t_dist, dtype=float)
    w = np.asarray(w_dist, dtype=float)
    m_val = float(m_cap)
    if m_val < 1.0:
        raise ValueError("m_cap must be >= 1.0")
    if t.shape != w.shape or t.ndim != 1:
        raise ValueError("t_dist and w_dist must be 1D arrays of equal length")
    if m_val == 1.0:
        return 0.0, np.ones_like(w)

    inv_m = 1.0 / m_val
    u_size = t.size
    h_star = np.ones(u_size, dtype=float)

    supp_w = w > 0.0
    zero_w_pos_t = (~supp_w) & (t > 0.0)
    h_star[zero_w_pos_t] = m_val

    w_s = w[supp_w]
    t_s = t[supp_w]
    w_sum = float(w_s.sum())
    if w_sum <= 0.0:
        val = max(0.0, float(np.sum(t[t > 0.0] * np.log(h_star[t > 0.0]))))
        return val, h_star
    w_s = w_s / w_sum

    pos_t_in_s = t_s > 0.0
    w_pos = float(w_s[pos_t_in_s].sum())
    w_zero = 1.0 - w_pos

    # Limit g(0^+) = M * w_pos + M^{-1} * w_zero.
    # If g(0^+) <= 1, saturation at h = M on supp(T) cap supp(w) is feasible (nu = 0).
    if m_val * w_pos + inv_m * w_zero <= 1.0 + 1e-15:
        h_s = np.full_like(w_s, inv_m)
        h_s[pos_t_in_s] = m_val
        if w_zero > 0.0:
            fill = (1.0 - m_val * w_pos) / w_zero
            h_s[~pos_t_in_s] = min(m_val, max(inv_m, fill))
        h_star[supp_w] = h_s
        pos = t > 0.0
        val = max(0.0, float(np.sum(t[pos] * np.log(h_star[pos]))))
        return val, h_star

    # Strictly positive ratios r_x = T(x) / w(x) on supp(w) cap supp(T).
    r_s = np.zeros_like(w_s)
    r_s[pos_t_in_s] = t_s[pos_t_in_s] / w_s[pos_t_in_s]
    r_pos = r_s[pos_t_in_s]

    # Sort the at most 2|U| strictly positive KKT breakpoints {M^{-1} r_x, M r_x}.
    bps = np.sort(np.concatenate([inv_m * r_pos, m_val * r_pos]))
    # Keep unique breakpoints (guarding against identical ratios).
    bps = np.unique(bps)

    def _eval_g(nu: float) -> float:
        return float(np.sum(w_s * np.clip(r_s / nu, inv_m, m_val)))

    # Binary search for bracket [bps[lo], bps[hi]] with g(lo) >= 1 >= g(hi).
    lo = 0
    hi = bps.size - 1
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if _eval_g(float(bps[mid])) >= 1.0:
            lo = mid
        else:
            hi = mid

    nu_lo = float(bps[lo])
    nu_hi = float(bps[hi])
    nu_mid = 0.5 * (nu_lo + nu_hi)

    # Active/clamped sets are constant across the open interval (nu_lo, nu_hi).
    ratio_mid = r_s / nu_mid
    is_hi = ratio_mid >= m_val
    is_lo = ratio_mid <= inv_m
    is_mid = (~is_hi) & (~is_lo)

    t_mid_sum = float(t_s[is_mid].sum())
    rem_mass = 1.0 - m_val * float(w_s[is_hi].sum()) - inv_m * float(w_s[is_lo].sum())
    if t_mid_sum > 0.0 and rem_mass > 0.0:
        nu_star = t_mid_sum / rem_mass
    else:
        nu_star = nu_lo if abs(_eval_g(nu_lo) - 1.0) <= abs(_eval_g(nu_hi) - 1.0) else nu_hi

    h_s = np.clip(r_s / nu_star, inv_m, m_val)
    h_star[supp_w] = h_s
    pos = t > 0.0
    val = max(0.0, float(np.sum(t[pos] * np.log(h_star[pos]))))
    return val, h_star


def capped_kl_batch(
    emp_types: Array,
    w_dist: Array,
    m_cap: float,
    cache: Optional[Dict[Tuple[int, ...], float]] = None,
    ell: Optional[int] = None,
) -> Array:
    """Evaluate D(T_i || w)^{(M)} for every row ``T_i`` of ``emp_types`` (shape ``(n, |U|)``).

    Uses an exact vectorized closed form for binary ``|U| == 2`` and exact
    deduplicated (and optionally subtree-cached) KKT solves via
    ``capped_kl_divergence`` for ``|U| >= 3``.
    """
    t_mat = np.asarray(emp_types, dtype=float)
    w = np.asarray(w_dist, dtype=float)
    m_val = float(m_cap)
    inv_m = 1.0 / m_val
    n, u_size = t_mat.shape
    if n == 0:
        return np.empty(0, dtype=float)

    if u_size == 2 and w[0] > 0.0 and w[1] > 0.0:
        # Exact closed form: w0 * h0 + w1 * h1 = 1 uniquely ties h1 to h0,
        # so h0* is the unconstrained ratio T0 / w0 clipped to the feasible interval.
        w0 = float(w[0]) / float(w[0] + w[1])
        w1 = 1.0 - w0
        lo_h0 = max(inv_m, (1.0 - w1 * m_val) / w0)
        hi_h0 = min(m_val, (1.0 - w1 * inv_m) / w0)
        h0 = np.clip(t_mat[:, 0] / w0, lo_h0, hi_h0)
        h1 = np.clip((1.0 - w0 * h0) / w1, inv_m, m_val)
        out = np.zeros(n, dtype=float)
        m0 = t_mat[:, 0] > 0.0
        m1 = t_mat[:, 1] > 0.0
        out[m0] += t_mat[m0, 0] * np.log(h0[m0])
        out[m1] += t_mat[m1, 1] * np.log(h1[m1])
        return np.maximum(0.0, out)

    # Deduplicate empirical types via integer counts when ell is provided (avoids
    # expensive float sorting and enables O(1) cache hits across Case-2 subtrees).
    if ell is not None and ell > 0:
        counts = np.rint(t_mat * ell).astype(np.int64)
        uniq_c, inv_idx = np.unique(counts, axis=0, return_inverse=True)
        vals = np.empty(uniq_c.shape[0], dtype=float)
        inv_ell = 1.0 / float(ell)
        for idx in range(uniq_c.shape[0]):
            key = tuple(int(v) for v in uniq_c[idx])
            if cache is not None and key in cache:
                vals[idx] = cache[key]
            else:
                v, _ = capped_kl_divergence(uniq_c[idx].astype(float) * inv_ell, w, m_val)
                vals[idx] = v
                if cache is not None:
                    cache[key] = v
        return vals[inv_idx]

    uniq, inv_idx = np.unique(t_mat, axis=0, return_inverse=True)
    vals = np.empty(uniq.shape[0], dtype=float)
    for idx in range(uniq.shape[0]):
        vals[idx], _ = capped_kl_divergence(uniq[idx], w, m_val)
    return vals[inv_idx]


def _empirical_types_on_coords(sub_data: Array, alphabet_size: int) -> Array:
    """Return per-row empirical type matrix of shape ``(n, |U|)`` on ``sub_data`` ``(n, ell)``."""
    n, ell = sub_data.shape
    if alphabet_size == 2:
        p1 = sub_data.mean(axis=1, dtype=float)
        return np.stack([1.0 - p1, p1], axis=1)
    out = np.zeros((n, alphabet_size), dtype=float)
    inv_ell = 1.0 / max(1, ell)
    for x in range(alphabet_size):
        out[:, x] = np.sum(sub_data == x, axis=1) * inv_ell
    return out


# ---------------------------------------------------------------------------
# Case-1 Dense Ball Finding: 1-Point L2^2 (lem:hilbert-peeling) + Legacy KL
# ---------------------------------------------------------------------------


def find_dense_l2_ball(
    data: Array,
    w: Array,
    radius: float,
    eta_drop: float,
    beta_prime: float,
    n_trials: int,
    alphabet_size: int,
    rng: np.random.Generator,
    step_eta: Optional[float] = None,
) -> Optional[Tuple[Array, Array, float]]:
    """Lemma ``lem:hilbert-peeling``(iii): 1-point ``L2^2``-ball peeling in ``H_{U,d}``.

    Draws ``n_trials`` *single* random points ``u* in S`` (no multi-sample
    ``beta^{-m}`` blowup and no Laplace smoothing), forms the convex update
    ``hat_w = (1 - eta) w + eta delta_{u*} in Delta(U)^d``, and checks for a
    dense ball ``C = S cap B_2(hat_w, radius - eta_drop)`` of size
    ``>= beta_prime * N``.  Refines the winning center to the exact empirical
    centroid ``P_bar_C in Delta(U)^d`` (which strictly lowers mean squared
    radius by Lemma ``lem:hilbert-peeling``(i)).

    Returns ``(in_ball_mask, new_w, new_radius)`` or ``None``.
    """
    n, d = data.shape
    target_radius = radius - eta_drop
    if n == 0 or target_radius <= 1e-9:
        return None
    min_count = max(1, int(math.ceil(beta_prime * n)))
    # In lem:hilbert-peeling(iii), radius drop eta^2 / 4 uses step weight eta = 2 sqrt(eta_drop).
    eta = (
        min(0.50, max(0.05, 2.0 * math.sqrt(max(1e-9, eta_drop))))
        if step_eta is None
        else float(step_eta)
    )
    if not (0.0 < eta < 1.0):
        raise ValueError("step_eta must lie in (0, 1)")

    # Identity: R_2(u, hat_w) = R_2(u, w) + eta^2 R_2(u*, w) - 2 eta <delta_u - w, delta_{u*} - w>.
    w_norm2 = float(np.sum(w * w)) / d
    if alphabet_size == 2:
        data_f = data.astype(float)
        wu = float(w[:, 0].mean()) + data_f @ ((w[:, 1] - w[:, 0]) / d)
    else:
        data_f = None
        wu = w[np.arange(d)[None, :], data].mean(axis=1)
    r_cur = 1.0 + w_norm2 - 2.0 * wu  # (n,)

    trial_idx = rng.integers(0, n, size=n_trials)
    if alphabet_size == 2:
        pm = 2.0 * data_f - 1.0  # (n, d) in {-1, +1}
        agr = 0.5 * (1.0 + (pm @ pm[trial_idx].T) / d)  # (n, n_trials)
    else:
        agr = np.zeros((n, n_trials), dtype=float)
        sub_t = data[trial_idx]  # (n_trials, d)
        for x in range(alphabet_size):
            agr += ((data == x).astype(float) @ (sub_t == x).astype(float).T) / d

    inner = agr - wu[:, None] - wu[trial_idx][None, :] + w_norm2
    radii_all = r_cur[:, None] + (eta * eta) * r_cur[trial_idx][None, :] - (2.0 * eta) * inner
    masks = radii_all <= target_radius + 1e-12

    best_count = 0
    best_t = -1
    for t in range(n_trials):
        m_t = masks[:, t]
        cnt = int(m_t.sum())
        if cnt < min_count or cnt <= best_count:
            continue
        # Require at least min_count points excluding the single sampled pivot u*.
        held_cnt = cnt - int(m_t[trial_idx[t]])
        if held_cnt >= min_count:
            best_count = cnt
            best_t = t
    if best_t < 0:
        return None

    best_mask = masks[:, best_t]
    pivot = data[trial_idx[best_t]]
    best_w = (1.0 - eta) * w
    best_w[np.arange(d), pivot] += eta

    # Refine center to exact empirical centroid P_bar_C in Delta(U)^d (no smoothing needed).
    refined_w = empirical_coordinate_marginals(data[best_mask], alphabet_size)
    all_radii = l2_onehot_radii(data, refined_w)
    c_radii = all_radii[best_mask]
    tight_radius = min(target_radius, float(np.quantile(c_radii, 0.99)) + 1e-6)
    refined_mask = all_radii <= tight_radius + 1e-12
    if int(refined_mask.sum()) >= min_count:
        return refined_mask, refined_w, tight_radius
    return best_mask, best_w, target_radius


def find_dense_kl_ball(
    data: Array,
    radius: float,
    eta_drop: float,
    beta_prime: float,
    sample_size: int,
    n_trials: int,
    alphabet_size: int,
    rng: np.random.Generator,
    lambda_smooth: Optional[float] = None,
) -> Optional[Tuple[Array, Array, float]]:
    """Legacy Laplace-smoothed m-sample search for a dense KL-ball (retained for comparison)."""
    n, d = data.shape
    target_radius = radius - eta_drop
    if n == 0 or target_radius <= 1e-9:
        return None
    min_count = max(1, int(math.ceil(beta_prime * n)))
    lam_s = min(0.25, max(1e-3, 0.25 * eta_drop)) if lambda_smooth is None else float(lambda_smooth)
    unif = 1.0 / alphabet_size
    if alphabet_size == 2:
        data_f = data.astype(float)
        idx_all = rng.integers(0, n, size=(n_trials, sample_size))
        p1_hat = data_f[idx_all].mean(axis=1)
        w1 = (1.0 - lam_s) * p1_hat + lam_s * 0.5
        w0 = 1.0 - w1
        log_inv0 = -np.log(np.maximum(w0, 1e-300))
        log_inv1 = -np.log(np.maximum(w1, 1e-300))
        c0 = log_inv0.mean(axis=1)
        diff = ((log_inv1 - log_inv0) / d).T
        radii_all = c0[None, :] + data_f @ diff
        masks = radii_all <= target_radius + 1e-12

        best_count = 0
        best_t = -1
        for t in range(n_trials):
            m_t = masks[:, t]
            cnt = int(m_t.sum())
            if cnt < min_count or cnt <= best_count:
                continue
            held = m_t.copy()
            held[idx_all[t]] = False
            if int(held.sum()) >= min_count:
                best_count = cnt
                best_t = t
        if best_t < 0:
            return None
        best_mask = masks[:, best_t]
        best_w = np.stack([w0[best_t], w1[best_t]], axis=1)
    else:
        col_idx = np.arange(d)[None, :]
        best_count = 0
        best_mask = None
        best_w = None
        for _ in range(n_trials):
            idx = rng.integers(0, n, size=sample_size)
            sub = data[idx]
            p_hat = empirical_coordinate_marginals(sub, alphabet_size)
            hat_w = (1.0 - lam_s) * p_hat + lam_s * unif
            radii = (-np.log(np.maximum(hat_w, 1e-300)))[col_idx, data].mean(axis=1)
            mask = radii <= target_radius + 1e-12
            heldout_mask = mask.copy()
            heldout_mask[idx] = False
            cnt = int(mask.sum())
            if int(heldout_mask.sum()) >= min_count and cnt > best_count:
                best_count = cnt
                best_mask = mask
                best_w = hat_w
                if cnt >= int(0.40 * n):
                    break
        if best_mask is None or best_w is None:
            return None
        data_f = None

    c_data = data[best_mask]
    p_bar = empirical_coordinate_marginals(c_data, alphabet_size)
    refined_w = (1.0 - lam_s) * p_bar + lam_s * unif
    if alphabet_size == 2:
        log_inv = -np.log(np.maximum(refined_w, 1e-300))
        all_radii = float(log_inv[:, 0].mean()) + data_f @ ((log_inv[:, 1] - log_inv[:, 0]) / d)
    else:
        all_radii = (-np.log(np.maximum(refined_w, 1e-300)))[np.arange(d)[None, :], data].mean(axis=1)
    c_radii = all_radii[best_mask]
    tight_radius = min(target_radius, float(np.quantile(c_radii, 0.99)) + 1e-6)
    refined_mask = all_radii <= tight_radius + 1e-12
    if int(refined_mask.sum()) >= min_count:
        return refined_mask, refined_w, tight_radius
    return best_mask, best_w, target_radius


# ---------------------------------------------------------------------------
# Coordinate bucketing & marginal outlier splitting (Step (P4) of thm:kl-peeling)
# ---------------------------------------------------------------------------


def bucket_coordinates(
    w: Array,
    sigma: float = 0.25,
    eps_tiny: float = 0.02,
) -> Tuple[List[Array], List[Array], List[int]]:
    """Quantize coordinate marginals ``w`` (shape ``(d, |U|)``) into L1-ball buckets.

    Guarantees ``||w_i - center_k||_1 <= sigma`` for every ``i`` in bucket ``k``,
    then returns exact bucket centroids ``bar_w_k = (1/|I_k|) sum_{i in I_k} w_i``
    (matching Step (P4) of ``thm:kl-peeling``) and ``good_buckets`` with
    ``|I_k| / d >= eps_tiny``.
    """
    d = w.shape[0]
    centers: List[Array] = []
    buckets_lists: List[List[int]] = []
    for i in range(d):
        wi = w[i]
        assigned = -1
        best_dist = sigma + 1.0
        for k, ck in enumerate(centers):
            dist = float(np.sum(np.abs(wi - ck)))
            if dist <= sigma and dist < best_dist:
                best_dist = dist
                assigned = k
        if assigned == -1:
            centers.append(wi.copy())
            buckets_lists.append([i])
        else:
            buckets_lists[assigned].append(i)

    buckets = [np.asarray(b, dtype=np.intp) for b in buckets_lists]
    exact_centroids = [w[b].mean(axis=0) for b in buckets]
    good = [k for k, b in enumerate(buckets) if (b.size / d) >= eps_tiny]
    if not good:
        good = [int(np.argmax([b.size for b in buckets]))]
    return buckets, exact_centroids, good


def split_marginal_outliers(
    data: Array,
    buckets: Sequence[Array],
    centers: Sequence[Array],
    good_buckets: Sequence[int],
    outlier_tol: float,
    alphabet_size: int,
) -> Array:
    """Return mask of points deviating from exact bucket centroid ``bar_w_k`` by ``> outlier_tol``."""
    n = data.shape[0]
    is_outlier = np.zeros(n, dtype=bool)
    for k in good_buckets:
        cols = buckets[k]
        sub = data[:, cols]
        ck = centers[k]
        for x in range(alphabet_size):
            emp = np.mean(sub == x, axis=1)
            is_outlier |= np.abs(emp - ck[x]) > outlier_tol
    return is_outlier


# ---------------------------------------------------------------------------
# Peeling options & upgraded KLBallPeelingIndex (thm:kl-peeling)
# ---------------------------------------------------------------------------


@dataclass
class PeelingOptions:
    """Hyperparameters for the upgraded 1-Point L2^2-Ball-or-Filter Peeling Tree.

    Defaults follow the upgraded ``thm:kl-peeling``:
    - ``peel_geometry="l2_1pt"`` (1-point Hilbert ``L2^2``-ball peeling, ``lem:hilbert-peeling``),
    - ``universal_mode="sanov"`` (``M_eff``-capped Sanov-``U`` + uncapped Sanov-``Q``
      filters, ``lem:capped-kl`` and Equation ``eq:routing-rule``).
    Legacy ``peel_geometry="kl_msample"`` and ``universal_mode="symbol_dict"``
    remain supported for head-to-head ablations.
    """

    n_trees: int = 8
    leaf_size: int = 16
    peel_geometry: str = "l2_1pt"  # "l2_1pt" (new thm:kl-peeling) or "kl_msample" (legacy)
    universal_mode: str = "sanov"  # "sanov" (new thm:kl-peeling) or "symbol_dict" (legacy)
    m_cap: float = 6.0  # M_eff cap for lem:capped-kl in universal Sanov mode
    eta_drop: float = 0.06
    peel_step_eta: Optional[float] = None  # defaults to min(0.5, 2*sqrt(eta_drop))
    beta_prime: float = 0.08
    sample_size: int = 8  # only used when peel_geometry == "kl_msample"
    peel_trials: int = 32
    sigma_bucket: float = 0.25
    eps_tiny: float = 0.03
    outlier_tol: float = 0.30
    outlier_cap: float = 0.35
    gamma_0: float = 0.20
    bucket_cap_factor: float = 3.5
    min_block_len: int = 2
    max_block_len: int = 24
    sanov_block_len: int = 12
    rel_threshold_slack: float = 0.15
    survival_multiplier: float = 1.6
    max_filters_per_node: int = 20
    target_rho_q: float = 0.45
    target_rho_u: float = 0.45
    routing_slack: float = 0.15
    enable_routing_rule: bool = True
    min_bucket_entropy: float = 0.05
    max_depth: int = 16
    seed: int = 0


@dataclass
class _FilterBranch:
    """One stored AND-filtered bucket configuration at a Case-2 LSF node."""

    mode: str  # "tilt" or "sanov"
    bucket_1: int
    bucket_2: int
    lambda_block: float
    ell_1: int
    ell_2: int
    d_u1: float
    d_u2: float
    d_q1: float
    d_q2: float
    rho_u_hat: float
    rho_q_hat: float
    coords_1: List[Array]
    coords_2: List[Array]
    children: List["_TreeNode"]
    log_b1: Optional[Array] = None
    log_b2: Optional[Array] = None
    log_a1: Optional[Array] = None
    log_a2: Optional[Array] = None
    w_bar_1: Optional[Array] = None
    w_bar_2: Optional[Array] = None
    m_cap: float = 6.0
    thr_u: float = 0.0
    thr_q: float = 0.0


@dataclass
class _TreeNode:
    """Node in one Binary Ball-or-Filter Peeling tree."""

    kind: str  # "leaf", "peel", or "lsf"
    radius: float
    size: int
    indices: Optional[Array] = None
    left: Optional["_TreeNode"] = None
    right: Optional["_TreeNode"] = None
    outlier_child: Optional["_TreeNode"] = None
    buckets: Optional[List[Array]] = None
    good_buckets: Optional[List[int]] = None
    branches: Optional[List[_FilterBranch]] = None


def _rescale_tilt_if_extreme(
    p_close: Array,
    log_b: Array,
    log_a: Array,
    d_u: float,
    d_q: float,
    max_du: float,
) -> Tuple[Array, Array, float, float]:
    """Scale down an extreme tilt along its ray so ``d_u <= max_du``."""
    if d_u <= max_du or max_du <= 0.0:
        return log_b, log_a, d_u, d_q
    pu, pq = _marginals(p_close)
    u_mask = pu > 0.0
    q_mask = pq > 0.0
    pu_sub = pu[u_mask]
    pq_sub = pq[q_mask]
    log_pu = np.log(pu_sub)
    log_pq = np.log(pq_sub)
    th_u = log_b[u_mask]
    th_q = log_a[q_mask]

    def _eval_scale(c: float) -> Tuple[Array, Array, float, float]:
        lu = log_pu + c * th_u
        mu = float(np.max(lu))
        wu = np.exp(lu - mu)
        tu = wu / float(wu.sum())
        lb_sub = (lu - mu) - math.log(float(wu.sum())) - log_pu
        du_c = max(0.0, float(np.dot(tu, lb_sub)))

        lq = log_pq + c * th_q
        mq = float(np.max(lq))
        wq = np.exp(lq - mq)
        tq = wq / float(wq.sum())
        la_sub = (lq - mq) - math.log(float(wq.sum())) - log_pq
        dq_c = max(0.0, float(np.dot(tq, la_sub)))

        lb = np.zeros_like(log_b)
        la = np.zeros_like(log_a)
        lb[u_mask] = lb_sub
        la[q_mask] = la_sub
        return lb, la, du_c, dq_c

    lo, hi = 0.0, 1.0
    for _ in range(18):
        mid = 0.5 * (lo + hi)
        _, _, du_m, _ = _eval_scale(mid)
        if du_m > max_du:
            hi = mid
        else:
            lo = mid
    return _eval_scale(lo)


def _flip_tilt_on_law(
    p_close: Array,
    log_b: Array,
    log_a: Array,
    max_du: float,
) -> Optional[Tuple[Array, Array, float, float]]:
    """Build the complementary (opposite-sign) tilt ``(-log_b, -log_a)`` on ``p_close``."""
    pu, pq = _marginals(p_close)
    u_mask = pu > 0.0
    q_mask = pq > 0.0
    pu_sub, pq_sub = pu[u_mask], pq[q_mask]
    log_pu, log_pq = np.log(pu_sub), np.log(pq_sub)
    th_u = -log_b[u_mask]
    th_q = -log_a[q_mask]
    lu = log_pu + th_u
    mu = float(np.max(lu))
    wu = np.exp(lu - mu)
    tu = wu / float(wu.sum())
    lb_sub = (lu - mu) - math.log(float(wu.sum())) - log_pu
    du = max(0.0, float(np.dot(tu, lb_sub)))

    lq = log_pq + th_q
    mq = float(np.max(lq))
    wq = np.exp(lq - mq)
    tq = wq / float(wq.sum())
    la_sub = (lq - mq) - math.log(float(wq.sum())) - log_pq
    dq = max(0.0, float(np.dot(tq, la_sub)))

    if du <= 1e-4 or dq <= 1e-4:
        return None
    lb = np.zeros_like(log_b)
    la = np.zeros_like(log_a)
    lb[u_mask] = lb_sub
    la[q_mask] = la_sub
    return _rescale_tilt_if_extreme(p_close, lb, la, du, dq, max_du)


class KLBallPeelingIndex:
    """End-to-end 1-Point L2^2-Ball-or-Filter Peeling forest (``thm:kl-peeling``).

    Parameters
    ----------
    data : Array, shape (n, d)
        Integer-encoded database matrix with entries in ``{0, ..., alphabet_u - 1}``.
    alphabet_u : int
        Database alphabet size ``|U| >= 2``.
    alphabet_q : int, optional
        Query alphabet size ``|Q| >= 2`` (defaults to ``alphabet_u``).
    local_close_fn : callable, optional
        Optional function ``local_close_fn(w_k, pi_k) -> P_k`` returning the
        expected local close joint law ``P_k`` of shape ``(|U|, |Q|)`` on a
        bucket with centroid ``w_k``.  When omitted and
        ``options.universal_mode == "sanov"`` (default), Case-2 nodes use
        universal ``M_eff``-capped Sanov-``U`` and uncapped Sanov-``Q`` KL
        filters (``thm:kl-peeling``), with zero log-tilt grids and full
        invariance to symbol permutations and asymmetric alphabets ``|U| != |Q|``.
    options : PeelingOptions, optional
        Tree and peeling hyperparameters.
    solver_options : SolverOptions, optional
        Options forwarded to ``DataDependentPDPSolver`` when ``local_close_fn``
        is provided.
    """

    def __init__(
        self,
        data: Array,
        alphabet_u: int,
        alphabet_q: int | None = None,
        local_close_fn: Optional[Callable[[Array, float], Optional[Array]]] = None,
        options: PeelingOptions | None = None,
        solver_options: SolverOptions | None = None,
    ) -> None:
        self.data = np.asarray(data, dtype=np.intp)
        if self.data.ndim != 2 or self.data.shape[0] == 0:
            raise ValueError("data must be a nonempty 2D integer array of shape (n, d)")
        self.n, self.d = self.data.shape
        self.alphabet_u = int(alphabet_u)
        self.alphabet_q = int(alphabet_u if alphabet_q is None else alphabet_q)
        if self.alphabet_u < 2 or self.alphabet_q < 2:
            raise ValueError("alphabets must have size at least 2")
        self.local_close_fn = local_close_fn
        self.options = options or PeelingOptions()
        if self.options.peel_geometry not in ("l2_1pt", "kl_msample"):
            raise ValueError("peel_geometry must be 'l2_1pt' or 'kl_msample'")
        if self.options.universal_mode not in ("sanov", "symbol_dict"):
            raise ValueError("universal_mode must be 'sanov' or 'symbol_dict'")

        min_div = math.log(1.0 / self.options.gamma_0) / max(1, self.options.max_block_len)
        self.solver_options = solver_options or SolverOptions(
            max_outer=25,
            restarts=2,
            rate_maxiter=50,
            separation_margin=max(1e-3, 0.6 * min_div),
        )
        self.rng = np.random.default_rng(self.options.seed)
        self._config_cache: Dict[Tuple[Tuple[int, ...], ...], List[Dict[str, object]]] = {}

        # Initialize on universal root sphere: R_0 = 1 - 1/|U| (L2^2) or log|U| (legacy KL).
        start = perf_counter()
        w0 = np.full((self.d, self.alphabet_u), 1.0 / self.alphabet_u, dtype=float)
        r0 = (
            1.0 - 1.0 / self.alphabet_u
            if self.options.peel_geometry == "l2_1pt"
            else math.log(self.alphabet_u)
        )
        all_idx = np.arange(self.n, dtype=np.intp)
        self.trees: List[_TreeNode] = [
            self._build_node(all_idx, w0, r0, depth=0) for _ in range(self.options.n_trees)
        ]
        self.build_seconds = perf_counter() - start

    def _design_case2_configs(
        self,
        buckets: Sequence[Array],
        centers: Sequence[Array],
        good_buckets: Sequence[int],
    ) -> List[Dict[str, object]]:
        """Design Case-2 filter configurations (tuned tilts or universal Sanov KL)."""
        opts = self.options
        configs: List[Dict[str, object]] = []

        if self.local_close_fn is not None:
            laws: List[Array] = []
            weights: List[float] = []
            bucket_map: List[int] = []
            cache_key_parts: List[Tuple[int, ...]] = []
            cand_buckets = []
            for k in good_buckets:
                ck = centers[k]
                h_u = -float(np.sum(ck[ck > 0.0] * np.log(ck[ck > 0.0])))
                if h_u > opts.min_bucket_entropy:
                    cand_buckets.append((h_u * buckets[k].size, k, ck))
            cand_buckets.sort(reverse=True)
            for _, k, ck in cand_buckets[:2]:
                pi_k = float(buckets[k].size) / self.d
                p_k = self.local_close_fn(ck, pi_k)
                if p_k is not None:
                    laws.append(p_k)
                    weights.append(pi_k)
                    bucket_map.append(k)
                    cache_key_parts.append(tuple(int(round(v * 10)) for v in ck))
            cache_key = tuple(cache_key_parts)
            if cache_key and cache_key in self._config_cache:
                cached = self._config_cache[cache_key]
                remapped = []
                for item in cached:
                    cp = dict(item)
                    cp["k1"] = bucket_map[int(item["_local_b1"])]
                    cp["k2"] = bucket_map[int(item["_local_b2"])]
                    remapped.append(cp)
                return remapped
            if laws:
                dd_solver = DataDependentPDPSolver(
                    laws, weights, options=self.solver_options, min_entropy=opts.min_bucket_entropy
                )
                if len(dd_solver.active_buckets) == 1:
                    single = dd_solver.solve()
                    sol = (
                        {
                            "feasible": True,
                            "bucket_1": int(single["bucket_index"]),
                            "bucket_2": int(single["bucket_index"]),
                            "lambda_block": 1.0,
                            "tilt_1": single,
                            "tilt_2": single,
                            "rho_u": float(single["rho_u"]),
                            "rho_q": float(single["rho_q"]),
                            "rho_u1": float(single["rho_u"]),
                            "rho_u2": float(single["rho_u"]),
                            "rho_q1": float(single["rho_q"]),
                            "rho_q2": float(single["rho_q"]),
                        }
                        if bool(single["feasible"])
                        else {"feasible": False}
                    )
                else:
                    sol = dd_solver.solve_two_bucket_balanced(weight_grid=(0.2, 0.5, 0.8))
                if bool(sol["feasible"]):
                    t1 = sol["tilt_1"]
                    t2 = sol["tilt_2"]
                    b1_local = int(sol["bucket_1"])
                    b2_local = int(sol["bucket_2"])
                    max_du = math.log(1.0 / opts.gamma_0) / 10.0
                    lb1, la1, du1, dq1 = _rescale_tilt_if_extreme(
                        laws[b1_local],
                        np.asarray(t1["log_b_full"], dtype=float),
                        np.asarray(t1["log_a_full"], dtype=float),
                        float(t1["d_u"]),
                        float(t1["d_q"]),
                        max_du,
                    )
                    lb2, la2, du2, dq2 = _rescale_tilt_if_extreme(
                        laws[b2_local],
                        np.asarray(t2["log_b_full"], dtype=float),
                        np.asarray(t2["log_a_full"], dtype=float),
                        float(t2["d_u"]),
                        float(t2["d_q"]),
                        max_du,
                    )
                    cfg_item = {
                        "mode": "tilt",
                        "_local_b1": b1_local,
                        "_local_b2": b2_local,
                        "k1": bucket_map[b1_local],
                        "k2": bucket_map[b2_local],
                        "lambda_block": float(sol["lambda_block"]),
                        "log_b1": lb1,
                        "log_b2": lb2,
                        "log_a1": la1,
                        "log_a2": la2,
                        "d_u1": du1,
                        "d_u2": du2,
                        "d_q1": dq1,
                        "d_q2": dq2,
                        "p_close_1": laws[b1_local],
                        "p_close_2": laws[b2_local],
                        "rho_u_hat": float(sol["rho_u"]),
                        "rho_q_hat": float(sol["rho_q"]),
                        "rho_u1": float(t1["rho_u"]),
                        "rho_u2": float(t2["rho_u"]),
                        "rho_q1": float(t1["rho_q"]),
                        "rho_q2": float(t2["rho_q"]),
                        "J_close": float(sol["lambda_block"]) * float(t1["J_close"])
                        + (1.0 - float(sol["lambda_block"])) * float(t2["J_close"]),
                    }
                    configs.append(cfg_item)
                    comp = _flip_tilt_on_law(laws[b1_local], lb1, la1, max_du)
                    if comp is not None:
                        clb, cla, cdu, cdq = comp
                        configs.append({
                            "mode": "tilt",
                            "_local_b1": b1_local,
                            "_local_b2": b1_local,
                            "k1": bucket_map[b1_local],
                            "k2": bucket_map[b1_local],
                            "lambda_block": 1.0,
                            "log_b1": clb,
                            "log_b2": clb,
                            "log_a1": cla,
                            "log_a2": cla,
                            "d_u1": cdu,
                            "d_u2": cdu,
                            "d_q1": cdq,
                            "d_q2": cdq,
                            "p_close_1": laws[b1_local],
                            "p_close_2": laws[b1_local],
                            "rho_u_hat": float(sol["rho_u"]),
                            "rho_q_hat": float(sol["rho_q"]),
                            "rho_u1": float(sol["rho_u"]),
                            "rho_u2": float(sol["rho_u"]),
                            "rho_q1": float(sol["rho_q"]),
                            "rho_q2": float(sol["rho_q"]),
                            "J_close": (1.0 + float(sol["rho_u"])) * cdu,
                        })
                    self._config_cache[cache_key] = list(configs)
                    return configs

        # Rank active buckets by entropy-weighted coordinate mass.
        scored_buckets = []
        for k in good_buckets:
            ck = centers[k]
            h_u = -float(np.sum(ck[ck > 0.0] * np.log(ck[ck > 0.0])))
            if h_u > opts.min_bucket_entropy:
                scored_buckets.append((h_u * buckets[k].size, k))
        scored_buckets.sort(reverse=True)

        if opts.universal_mode == "sanov":
            # Upgraded thm:kl-peeling: universal M_eff-capped Sanov-U + uncapped Sanov-Q
            # (zero update/query log-tilt grids; invariant to permutations & |U| != |Q|).
            ell = max(opts.min_block_len, min(opts.max_block_len, opts.sanov_block_len))
            # Scale d_u slightly with alphabet size so typical chi^2 fluctuation
            # ((|U|-1)/(2*ell)) stays below the Sanov bucket threshold.
            chi2_floor = 0.5 * (self.alphabet_u - 1) / max(1, ell)
            d_u_target = max(math.log(1.0 / opts.gamma_0) / ell, chi2_floor + math.log(1.0 / opts.gamma_0) / (1.5 * ell))
            for _, k in scored_buckets[:1]:
                w_bar = np.asarray(centers[k], dtype=float)
                w_bar = w_bar / max(1e-12, float(w_bar.sum()))
                configs.append({
                    "mode": "sanov",
                    "k1": k,
                    "k2": k,
                    "lambda_block": 1.0,
                    "ell": ell,
                    "w_bar_1": w_bar,
                    "w_bar_2": w_bar,
                    "sanov_cache": {},
                    "d_u1": d_u_target,
                    "d_u2": d_u_target,
                    "d_q1": 0.0,
                    "d_q2": 0.0,
                    "rho_u_hat": opts.target_rho_u,
                    "rho_q_hat": opts.target_rho_q,
                    "rho_u1": opts.target_rho_u,
                    "rho_u2": opts.target_rho_u,
                    "rho_q1": opts.target_rho_q,
                    "rho_q2": opts.target_rho_q,
                    "J_close": (1.0 + opts.target_rho_u) * d_u_target,
                })
            return configs

        # Legacy symbol-tilt dictionary fallback.
        for _, k in scored_buckets[:2]:
            ck = np.maximum(centers[k], 1e-12)
            ck = ck / ck.sum()
            for sym in range(self.alphabet_u):
                p_sym = float(ck[sym])
                if p_sym < 0.04 or p_sym > 0.96:
                    continue
                theta = np.zeros(self.alphabet_u, dtype=float)
                theta[sym] = 1.1
                log_t = np.log(ck) + theta
                m_lt = float(np.max(log_t))
                log_t -= m_lt + math.log(float(np.sum(np.exp(log_t - m_lt))))
                t_u = np.exp(log_t)
                log_b = log_t - np.log(ck)
                d_u = max(1e-6, float(np.dot(t_u, log_b)))
                configs.append({
                    "mode": "tilt",
                    "k1": k,
                    "k2": k,
                    "lambda_block": 1.0,
                    "log_b1": log_b,
                    "log_b2": log_b,
                    "log_a1": None,
                    "log_a2": None,
                    "d_u1": d_u,
                    "d_u2": d_u,
                    "d_q1": 0.0,
                    "d_q2": 0.0,
                    "rho_u_hat": opts.target_rho_u,
                    "rho_q_hat": opts.target_rho_q,
                    "rho_u1": opts.target_rho_u,
                    "rho_u2": opts.target_rho_u,
                    "rho_q1": opts.target_rho_q,
                    "rho_q2": opts.target_rho_q,
                    "J_close": (1.0 + opts.target_rho_u) * d_u,
                    "target_sym": sym,
                })
        return configs

    def _build_node(
        self,
        indices: Array,
        w: Array,
        radius: float,
        depth: int,
        cached_case2: Optional[
            Tuple[List[Array], List[Array], List[int], List[Dict[str, object]]]
        ] = None,
    ) -> _TreeNode:
        opts = self.options
        n_cur = int(indices.size)
        if n_cur <= opts.leaf_size or depth >= opts.max_depth:
            return _TreeNode(kind="leaf", radius=radius, size=n_cur, indices=indices)

        sub_data = self.data[indices]

        # Case 1: Dense ball peeling (1-point L2^2 by default, or legacy m-sample KL).
        if cached_case2 is None and radius > opts.eta_drop + 1e-9:
            if opts.peel_geometry == "l2_1pt":
                peeled = find_dense_l2_ball(
                    sub_data,
                    w=w,
                    radius=radius,
                    eta_drop=opts.eta_drop,
                    beta_prime=opts.beta_prime,
                    n_trials=opts.peel_trials,
                    alphabet_size=self.alphabet_u,
                    rng=self.rng,
                    step_eta=opts.peel_step_eta,
                )
            else:
                peeled = find_dense_kl_ball(
                    sub_data,
                    radius=radius,
                    eta_drop=opts.eta_drop,
                    beta_prime=opts.beta_prime,
                    sample_size=opts.sample_size,
                    n_trials=opts.peel_trials,
                    alphabet_size=self.alphabet_u,
                    rng=self.rng,
                )
            if peeled is not None:
                in_ball, hat_w, new_radius = peeled
                c_idx = indices[in_ball]
                rem_idx = indices[~in_ball]
                left = self._build_node(c_idx, hat_w, new_radius, depth + 1, cached_case2=None)
                right = (
                    self._build_node(rem_idx, w, radius, depth + 1, cached_case2=None)
                    if rem_idx.size > 0
                    else None
                )
                return _TreeNode(
                    kind="peel", radius=radius, size=n_cur, left=left, right=right
                )

        # Case 2: Pseudo-Random Bucketed Filter Node (exact centroids bar_w_k).
        if cached_case2 is not None:
            buckets, centers, good_buckets, configs = cached_case2
        else:
            buckets, centers, good_buckets = bucket_coordinates(
                w, sigma=opts.sigma_bucket, eps_tiny=opts.eps_tiny
            )
            configs = self._design_case2_configs(buckets, centers, good_buckets)
            cached_case2 = (buckets, centers, good_buckets, configs)

        out_mask = split_marginal_outliers(
            sub_data, buckets, centers, good_buckets, opts.outlier_tol, self.alphabet_u
        )
        n_out = int(out_mask.sum())
        if n_out > int(opts.outlier_cap * n_cur):
            return _TreeNode(kind="leaf", radius=radius, size=n_cur, indices=indices)

        out_child = (
            self._build_node(indices[out_mask], w, radius, depth + 1, cached_case2=None)
            if n_out > 0
            else None
        )
        clean_idx = indices[~out_mask]
        if clean_idx.size <= opts.leaf_size:
            leaf_clean = _TreeNode(
                kind="leaf", radius=radius, size=int(clean_idx.size), indices=clean_idx
            )
            if out_child is None:
                return leaf_clean
            return _TreeNode(
                kind="peel", radius=radius, size=n_cur, left=leaf_clean, right=out_child
            )

        clean_data = self.data[clean_idx]
        if not configs:
            return _TreeNode(kind="leaf", radius=radius, size=n_cur, indices=indices)

        cap_size = max(
            opts.leaf_size, int(math.ceil(opts.bucket_cap_factor * opts.gamma_0 * clean_idx.size))
        )
        cap_size = min(cap_size, int(0.75 * clean_idx.size))
        branches: List[_FilterBranch] = []

        for cfg in configs:
            mode = str(cfg.get("mode", "tilt"))
            k1 = int(cfg["k1"])
            k2 = int(cfg["k2"])
            lam_b = float(cfg["lambda_block"])
            du1 = float(cfg["d_u1"])
            du2 = float(cfg["d_u2"])
            cols_k1 = buckets[k1]
            cols_k2 = buckets[k2]

            if mode == "sanov":
                ell = int(cfg["ell"])
                ell_1, ell_2 = ell, 0
                w_bar_1 = np.asarray(cfg["w_bar_1"], dtype=float)
                s_cache = cfg.get("sanov_cache")
                # Calibrate practical Sanov threshold on a small pilot probe so far
                # acceptance is genuinely near gamma_0 (avoiding discrete-lattice bloat).
                probe_s = cols_k1[self.rng.integers(0, cols_k1.size, size=ell_1)]
                probe_types = _empirical_types_on_coords(clean_data[:, probe_s], self.alphabet_u)
                probe_d = capped_kl_batch(probe_types, w_bar_1, opts.m_cap, cache=s_cache, ell=ell_1)
                emp_thr = float(np.quantile(probe_d, max(0.50, 1.0 - opts.gamma_0)))
                thr_u = max(1e-4, emp_thr)
                if float(np.mean(probe_d >= thr_u)) > max(0.35, 1.8 * opts.gamma_0):
                    above = probe_d[probe_d > thr_u]
                    if above.size > 0:
                        thr_u = float(np.min(above))
                e_c = max(0.0, 1.0 + opts.target_rho_u - opts.target_rho_q - opts.routing_slack)
                thr_q = max(1e-4, e_c * thr_u)

                # Universal Sanov captures all deviating types simultaneously, so moderate
                # filter multiplicity suffices without subtree blowup.
                p1_est = max(0.12, opts.gamma_0 ** (0.55 + opts.target_rho_u))
                n_filt = max(
                    3,
                    min(
                        opts.max_filters_per_node,
                        int(math.ceil(opts.survival_multiplier / p1_est)),
                    ),
                )
                sanov_cap = min(cap_size, max(opts.leaf_size, int(0.40 * clean_idx.size)))

                c1_list: List[Array] = []
                c2_list: List[Array] = []
                child_list: List[_TreeNode] = []
                for _ in range(n_filt):
                    s1 = cols_k1[self.rng.integers(0, cols_k1.size, size=ell_1)]
                    emp_u = _empirical_types_on_coords(clean_data[:, s1], self.alphabet_u)
                    d_vals = capped_kl_batch(emp_u, w_bar_1, opts.m_cap, cache=s_cache, ell=ell_1)
                    ok = d_vals >= thr_u
                    b_cnt = int(ok.sum())
                    if 0 < b_cnt <= sanov_cap:
                        c1_list.append(s1)
                        c2_list.append(np.empty(0, dtype=np.intp))
                        child_list.append(
                            self._build_node(
                                clean_idx[ok], w, radius, depth + 1, cached_case2=cached_case2
                            )
                        )
                if child_list:
                    branches.append(
                        _FilterBranch(
                            mode="sanov",
                            bucket_1=k1,
                            bucket_2=k2,
                            lambda_block=1.0,
                            ell_1=ell_1,
                            ell_2=0,
                            d_u1=thr_u,
                            d_u2=thr_u,
                            d_q1=thr_q,
                            d_q2=thr_q,
                            rho_u_hat=opts.target_rho_u,
                            rho_q_hat=opts.target_rho_q,
                            coords_1=c1_list,
                            coords_2=c2_list,
                            children=child_list,
                            w_bar_1=w_bar_1,
                            w_bar_2=w_bar_1,
                            m_cap=opts.m_cap,
                            thr_u=thr_u,
                            thr_q=thr_q,
                        )
                    )
                continue

            # Explicit-tilt mode (tuned local_close_fn or legacy symbol_dict).
            d_u_mix = max(1e-6, lam_b * du1 + (1.0 - lam_b) * du2)
            ell = int(math.ceil(math.log(1.0 / opts.gamma_0) / d_u_mix))
            ell = max(opts.min_block_len, min(opts.max_block_len, ell))
            if lam_b >= 1.0 - 1e-6:
                ell_1, ell_2 = ell, 0
            else:
                ell_1 = max(1, min(ell - 1, int(round(lam_b * ell))))
                ell_2 = ell - ell_1

            log_b1 = np.asarray(cfg["log_b1"], dtype=float)
            log_b2 = np.asarray(cfg["log_b2"], dtype=float)
            lam_actual = float(ell_1) / float(ell)
            ru1 = float(cfg.get("rho_u1", cfg["rho_u_hat"]))
            ru2 = float(cfg.get("rho_u2", cfg["rho_u_hat"]))
            rq1 = float(cfg.get("rho_q1", cfg["rho_q_hat"]))
            rq2 = float(cfg.get("rho_q2", cfg["rho_q_hat"]))
            rho_u_actual = lam_actual * ru1 + (1.0 - lam_actual) * ru2
            rho_q_actual = lam_actual * rq1 + (1.0 - lam_actual) * rq2
            thr_u1 = (1.0 - opts.rel_threshold_slack) * du1
            thr_u2 = (1.0 - opts.rel_threshold_slack) * du2

            if "p_close_1" in cfg and cfg["log_a1"] is not None:
                p1_prob = self._estimate_finite_ell_survival(
                    cfg["p_close_1"],
                    log_b1,
                    np.asarray(cfg["log_a1"], dtype=float),
                    thr_u1,
                    (1.0 - opts.rel_threshold_slack) * float(cfg["d_q1"]),
                    ell_1,
                )
                if ell_2 > 0:
                    p1_prob *= self._estimate_finite_ell_survival(
                        cfg["p_close_2"],
                        log_b2,
                        np.asarray(cfg["log_a2"], dtype=float),
                        thr_u2,
                        (1.0 - opts.rel_threshold_slack) * float(cfg["d_q2"]),
                        ell_2,
                    )
                p1_est = max(1e-2, p1_prob)
            else:
                j_close = float(cfg["J_close"])
                p1_est = max(1e-2, math.exp(-ell * j_close))
            n_filt = int(math.ceil(opts.survival_multiplier / p1_est))
            n_filt = max(2, min(opts.max_filters_per_node, n_filt))

            c1_list = []
            c2_list = []
            child_list = []
            for _ in range(n_filt):
                s1 = cols_k1[self.rng.integers(0, cols_k1.size, size=ell_1)]
                ok = log_b1[clean_data[:, s1]].mean(axis=1) >= thr_u1
                if ell_2 > 0:
                    s2 = cols_k2[self.rng.integers(0, cols_k2.size, size=ell_2)]
                    ok &= log_b2[clean_data[:, s2]].mean(axis=1) >= thr_u2
                else:
                    s2 = np.empty(0, dtype=np.intp)
                b_cnt = int(ok.sum())
                if 0 < b_cnt <= cap_size:
                    c1_list.append(s1)
                    c2_list.append(s2)
                    child_list.append(
                        self._build_node(
                            clean_idx[ok], w, radius, depth + 1, cached_case2=cached_case2
                        )
                    )

            if child_list:
                branches.append(
                    _FilterBranch(
                        mode="tilt",
                        bucket_1=k1,
                        bucket_2=k2,
                        lambda_block=lam_actual,
                        ell_1=ell_1,
                        ell_2=ell_2,
                        log_b1=log_b1,
                        log_b2=log_b2,
                        log_a1=cfg["log_a1"],
                        log_a2=cfg["log_a2"],
                        d_u1=du1,
                        d_u2=du2,
                        d_q1=float(cfg["d_q1"]),
                        d_q2=float(cfg["d_q2"]),
                        rho_u_hat=float(rho_u_actual),
                        rho_q_hat=float(rho_q_actual),
                        coords_1=c1_list,
                        coords_2=c2_list,
                        children=child_list,
                    )
                )

        if not branches:
            return _TreeNode(kind="leaf", radius=radius, size=n_cur, indices=indices)

        return _TreeNode(
            kind="lsf",
            radius=radius,
            size=n_cur,
            outlier_child=out_child,
            buckets=buckets,
            good_buckets=good_buckets,
            branches=branches,
        )

    def _estimate_finite_ell_survival(
        self,
        p_close: Array,
        log_b: Array,
        log_a: Array,
        thr_u: float,
        thr_q: float,
        ell: int,
        mc_samples: int = 400,
    ) -> float:
        """Fast Monte-Carlo estimate of Pr_{P_close^{otimes ell}}[both u and q accept]."""
        flat = np.asarray(p_close, dtype=float).ravel()
        flat = flat / float(flat.sum())
        n_q = p_close.shape[1]
        draws = self.rng.choice(flat.size, size=(mc_samples, ell), p=flat)
        u_vals = draws // n_q
        q_vals = draws % n_q
        ok_u = log_b[u_vals].mean(axis=1) >= thr_u
        ok_q = log_a[q_vals].mean(axis=1) >= thr_q
        return float(np.mean(ok_u & ok_q))

    def _query_tilt_on_marginal(self, q_marg: Array, theta_q: Array) -> Tuple[Array, float]:
        """Normalize an exponential query tilt against the realized bucket marginal Q^{(k)}."""
        qm = np.asarray(q_marg, dtype=float)
        support = qm > 0.0
        if not np.any(support):
            return np.zeros(self.alphabet_q, dtype=float), 0.0
        qm_sub = qm[support]
        qm_sub = qm_sub / float(qm_sub.sum())
        th = np.asarray(theta_q, dtype=float)
        if th.size < self.alphabet_q:
            th = np.pad(th, (0, self.alphabet_q - th.size))
        th_sub = th[: self.alphabet_q][support]
        log_qm = np.log(qm_sub)
        log_t = log_qm + th_sub
        m_val = float(np.max(log_t))
        w = np.exp(log_t - m_val)
        s = float(w.sum())
        t_q = w / s
        log_a = np.zeros(self.alphabet_q, dtype=float)
        log_a_sub = (log_t - m_val) - math.log(s) - log_qm
        log_a[support] = log_a_sub
        d_q = max(0.0, float(np.dot(t_q, log_a_sub)))
        return log_a, d_q

    def query(
        self,
        q: Array,
        is_close_fn: Callable[[int, Array], bool],
    ) -> Tuple[Optional[int], Dict[str, int]]:
        """Query the forest for a close point ``u_I``."""
        q_arr = np.asarray(q, dtype=np.intp)
        checked: set[int] = set()
        stats = {
            "candidate_checks": 0,
            "filter_evals": 0,
            "peel_nodes": 0,
            "lsf_nodes": 0,
            "leaf_nodes": 0,
            "routed_skipped": 0,
        }
        opts = self.options

        def _visit(node: Optional[_TreeNode]) -> Optional[int]:
            if node is None:
                return None
            if node.kind == "leaf":
                stats["leaf_nodes"] += 1
                assert node.indices is not None
                for idx in node.indices:
                    idx_int = int(idx)
                    if idx_int in checked:
                        continue
                    checked.add(idx_int)
                    stats["candidate_checks"] += 1
                    if is_close_fn(idx_int, self.data[idx_int]):
                        return idx_int
                return None

            if node.kind == "peel":
                stats["peel_nodes"] += 1
                hit = _visit(node.left)
                if hit is not None:
                    return hit
                return _visit(node.right)

            # Case-2 LSF / Universal Sanov node.
            stats["lsf_nodes"] += 1
            hit = _visit(node.outlier_child)
            if hit is not None:
                return hit

            assert node.buckets is not None and node.branches is not None
            q_marginals: Dict[int, Array] = {}
            for br in node.branches:
                for bk in (br.bucket_1, br.bucket_2):
                    if bk not in q_marginals:
                        sub_q = q_arr[node.buckets[bk]]
                        q_marginals[bk] = np.bincount(sub_q, minlength=self.alphabet_q) / max(
                            1, sub_q.size
                        )

                if br.mode == "sanov":
                    # Universal Sanov-Q routing (Equation eq:routing-rule of thm:kl-peeling):
                    # visit child j iff (ell_1/ell) D(Q_hat_{S_j,1} || Q^{(k1)}) + ... >= thr_q.
                    q_k1 = q_marginals[br.bucket_1]
                    q_k2 = q_marginals[br.bucket_2]
                    # Skip degenerate constant-query buckets cleanly.
                    h_q1 = -float(np.sum(q_k1[q_k1 > 0.0] * np.log(q_k1[q_k1 > 0.0])))
                    if h_q1 <= 1e-6 and br.ell_2 == 0:
                        stats["routed_skipped"] += 1
                        continue
                    ell_tot = br.ell_1 + br.ell_2
                    for s1, s2, child in zip(br.coords_1, br.coords_2, br.children):
                        stats["filter_evals"] += 1
                        q_emp_1 = np.bincount(q_arr[s1], minlength=self.alphabet_q) / float(br.ell_1)
                        score_q = (br.ell_1 / ell_tot) * exact_kl_divergence(q_emp_1, q_k1)
                        if br.ell_2 > 0:
                            q_emp_2 = np.bincount(q_arr[s2], minlength=self.alphabet_q) / float(
                                br.ell_2
                            )
                            score_q += (br.ell_2 / ell_tot) * exact_kl_divergence(q_emp_2, q_k2)
                        if score_q < br.thr_q:
                            continue
                        hit = _visit(child)
                        if hit is not None:
                            return hit
                    continue

                # Explicit-tilt routing (tuned local_close_fn or legacy symbol_dict).
                assert br.log_b1 is not None and br.log_b2 is not None
                th_q1 = br.log_a1 if br.log_a1 is not None else br.log_b1
                th_q2 = br.log_a2 if br.log_a2 is not None else br.log_b2
                log_a1, d_q1 = self._query_tilt_on_marginal(q_marginals[br.bucket_1], th_q1)
                log_a2, d_q2 = (
                    self._query_tilt_on_marginal(q_marginals[br.bucket_2], th_q2)
                    if br.ell_2 > 0
                    else (log_a1, d_q1)
                )

                ell_tot = br.ell_1 + br.ell_2
                d_u_bar = (br.ell_1 * br.d_u1 + br.ell_2 * br.d_u2) / ell_tot
                d_q_bar = (br.ell_1 * d_q1 + br.ell_2 * d_q2) / ell_tot

                if opts.enable_routing_rule:
                    eff_rho_q = min(opts.target_rho_q, br.rho_q_hat)
                    rhs = (1.0 + br.rho_u_hat - eff_rho_q - opts.routing_slack) * d_u_bar
                    if d_q_bar < rhs:
                        stats["routed_skipped"] += 1
                        continue

                thr_q1 = (1.0 - opts.rel_threshold_slack) * d_q1
                thr_q2 = (1.0 - opts.rel_threshold_slack) * d_q2
                for s1, s2, child in zip(br.coords_1, br.coords_2, br.children):
                    stats["filter_evals"] += 1
                    if float(log_a1[q_arr[s1]].mean()) < thr_q1:
                        continue
                    if br.ell_2 > 0 and float(log_a2[q_arr[s2]].mean()) < thr_q2:
                        continue
                    hit = _visit(child)
                    if hit is not None:
                        return hit
            return None

        for tree in self.trees:
            hit = _visit(tree)
            if hit is not None:
                return hit, stats
        return None, stats

    def tree_stats(self) -> Dict[str, float]:
        """Summarize structural statistics across the built forest."""
        peel = lsf = leaf = space_refs = max_d = 0
        min_rad = (
            1.0 - 1.0 / self.alphabet_u
            if self.options.peel_geometry == "l2_1pt"
            else math.log(self.alphabet_u)
        )

        def _walk(node: Optional[_TreeNode], d: int) -> None:
            nonlocal peel, lsf, leaf, space_refs, max_d, min_rad
            if node is None:
                return
            max_d = max(max_d, d)
            min_rad = min(min_rad, node.radius)
            if node.kind == "leaf":
                leaf += 1
                space_refs += int(node.indices.size) if node.indices is not None else 0
            elif node.kind == "peel":
                peel += 1
                _walk(node.left, d + 1)
                _walk(node.right, d + 1)
            else:
                lsf += 1
                _walk(node.outlier_child, d + 1)
                if node.branches:
                    for br in node.branches:
                        for ch in br.children:
                            _walk(ch, d + 1)

        for t in self.trees:
            _walk(t, 0)
        return {
            "n_trees": float(len(self.trees)),
            "peel_nodes": float(peel),
            "lsf_nodes": float(lsf),
            "leaf_nodes": float(leaf),
            "space_refs": float(space_refs),
            "space_expansion": float(space_refs) / max(1, self.n),
            "max_depth": float(max_d),
            "min_peeled_radius": float(min_rad),
            "build_seconds": float(self.build_seconds),
        }


# ---------------------------------------------------------------------------
# Explicit second-order tilts (lem:explicit-second-order-tilts) &
# Dimension-free 1D feature-space peeling (thm:feature-peeling)
# ---------------------------------------------------------------------------


def explicit_second_order_tilt(
    p_joint: Array,
    tilde_f: Array,
    tilde_g: Array,
    rho_0: float,
    rho_q: float,
    rho_u: float,
    b_bound: float,
    xi: float,
) -> Dict[str, object]:
    """Construct the explicit single-atom tilt of Lemma ``lem:explicit-second-order-tilts``.

    Returns tilts ``a_eps, b_eps in [1/2, 2]``, primal law ``R_eps << P``,
    dual multipliers ``(mu_q, mu_u) in [0, 1]^2``, divergences ``d_u, d_q``,
    and exact primal/dual rate bounds verifying properties (i)--(iii) of
    ``lem:compact-tilts`` with ``M_tilt = 2`` and ``Lambda = 1``.
    """
    p = np.asarray(p_joint, dtype=float)
    f = np.asarray(tilde_f, dtype=float)
    g = np.asarray(tilde_g, dtype=float)
    if not (0.0 < rho_0 < 1.0) or b_bound < 1.0 or not (0.0 < xi < 0.25):
        raise ValueError("invalid (rho_0, b_bound, xi) parameters")

    pu, pq = _marginals(p)
    rho = float(np.sum(p * np.outer(f, g)))
    if rho < rho_0 - 1e-12:
        raise ValueError(f"correlation rho={rho:.6f} < rho_0={rho_0:.6f}")
    rho_clamped = min(1.0, max(rho_0, rho))

    x = rho_0 + math.sqrt(max(0.0, (1.0 - rho_0 * rho_0) * rho_u))
    x_cap = max(x, 1.0)
    delta_p = xi / (16.0 * (2.0 + rho_u))
    eps = min(
        1.0 / (4.0 * (1.0 + delta_p) * (1.0 + x_cap) * b_bound),
        xi / (128.0 * ((1.0 + x_cap) ** 3) * (2.0 + rho_u) * b_bound),
    )

    if rho_clamped >= 1.0 - 1e-15:
        x_rho = 1.0
        mu_q, mu_u = 0.0, 1.0
    else:
        x_rho = min(max(x, rho_clamped), 1.0 / rho_clamped)
        denom = 1.0 - rho_clamped * rho_clamped
        mu_q = min(1.0, max(0.0, (1.0 - rho_clamped / x_rho) / denom))
        mu_u = min(1.0, max(0.0, (1.0 - rho_clamped * x_rho) / denom))

    lam_q = mu_q * x_rho
    lam_u = mu_u
    j_g = 0.5 * (lam_q * lam_q + lam_u * lam_u + 2.0 * rho_clamped * lam_q * lam_u)

    t_q = eps * x_rho * g
    t_u = eps * f
    a_eps = 1.0 + t_q
    b_eps = 1.0 + t_u
    w_eps = eps * (1.0 + delta_p) * (lam_u * f[:, None] + lam_q * g[None, :])
    r_eps = (1.0 + w_eps) * p

    # Cancellation-free evaluations of (1 + t) log(1 + t) - t for small |t| <= 1/4.
    def _kl_1pt(t_arr: Array, marg: Array) -> float:
        kl_terms = np.where(
            np.abs(t_arr) < 1e-4,
            0.5 * t_arr**2 - (1.0 / 6.0) * t_arr**3 + (1.0 / 12.0) * t_arr**4,
            (1.0 + t_arr) * np.log1p(t_arr) - t_arr,
        )
        return max(0.0, float(np.sum(marg * kl_terms)))

    d_u = _kl_1pt(t_u, pu)
    d_q = _kl_1pt(t_q, pq)
    e_r_log_a = float(np.sum(r_eps * np.log1p(t_q)[None, :]))
    e_r_log_b = float(np.sum(r_eps * np.log1p(t_u)[:, None]))
    kl_r_p = float(
        np.sum(
            p
            * np.where(
                np.abs(w_eps) < 1e-4,
                0.5 * w_eps**2 - (1.0 / 6.0) * w_eps**3 + (1.0 / 12.0) * w_eps**4,
                (1.0 + w_eps) * np.log1p(w_eps) - w_eps,
            )
        )
    )
    mgf = float(np.sum(p * np.outer(np.power(b_eps, mu_u), np.power(a_eps, mu_q))))
    dual_lb = mu_q * d_q + mu_u * d_u - math.log(max(mgf, 1e-300))

    return {
        "eps": eps,
        "x_rho": x_rho,
        "rho": rho,
        "a_eps": a_eps,
        "b_eps": b_eps,
        "R_eps": r_eps,
        "mu_q": mu_q,
        "mu_u": mu_u,
        "J_g": j_g,
        "d_u": d_u,
        "d_q": d_q,
        "E_R_log_a": e_r_log_a,
        "E_R_log_b": e_r_log_b,
        "primal_D_R_P": kl_r_p,
        "dual_lower_bound": dual_lb,
        "primal_rho_q": (kl_r_p - d_q) / max(d_u, 1e-300),
        "primal_rho_u": (kl_r_p - d_u) / max(d_u, 1e-300),
    }


def find_dense_l2_ball_1d(
    phi_data: Array,
    w: Array,
    radius: float,
    eta_drop: float,
    beta_prime: float,
    n_trials: int,
    rng: np.random.Generator,
    step_eta: Optional[float] = None,
) -> Optional[Tuple[Array, Array, float]]:
    """1-point ``L2^2``-ball peeling in the 1D-per-coordinate Hilbert space ``H_{1,d} = R^d``.

    Parameters
    ----------
    phi_data : Array, shape (n, d)
        Normalized bounded features ``Phi(u)_i = f(u_i) / B in [-1, 1]``.
    w : Array, shape (d,)
        Current coordinate centroid in ``[-1, 1]^d``.
    """
    n, d = phi_data.shape
    target_radius = radius - eta_drop
    if n == 0 or target_radius <= 1e-9:
        return None
    min_count = max(1, int(math.ceil(beta_prime * n)))
    eta = (
        min(0.50, max(0.05, 2.0 * math.sqrt(max(1e-9, eta_drop))))
        if step_eta is None
        else float(step_eta)
    )

    diff = phi_data - w[None, :]  # (n, d)
    r_cur = np.mean(diff * diff, axis=1)  # (n,)
    trial_idx = rng.integers(0, n, size=n_trials)
    inner = (diff @ diff[trial_idx].T) / d  # (n, n_trials) via BLAS dgemm
    radii_all = r_cur[:, None] + (eta * eta) * r_cur[trial_idx][None, :] - (2.0 * eta) * inner
    masks = radii_all <= target_radius + 1e-12

    best_count = 0
    best_t = -1
    for t in range(n_trials):
        m_t = masks[:, t]
        cnt = int(m_t.sum())
        if cnt < min_count or cnt <= best_count:
            continue
        if cnt - int(m_t[trial_idx[t]]) >= min_count:
            best_count = cnt
            best_t = t
    if best_t < 0:
        return None

    best_mask = masks[:, best_t]
    best_w = (1.0 - eta) * w + eta * phi_data[trial_idx[best_t]]

    # Refine to exact empirical centroid bar_Phi_C in [-1, 1]^d.
    refined_w = phi_data[best_mask].mean(axis=0)
    all_radii = np.mean((phi_data - refined_w[None, :]) ** 2, axis=1)
    tight_radius = min(target_radius, float(np.quantile(all_radii[best_mask], 0.99)) + 1e-6)
    refined_mask = all_radii <= tight_radius + 1e-12
    if int(refined_mask.sum()) >= min_count:
        return refined_mask, refined_w, tight_radius
    return best_mask, best_w, target_radius


@dataclass
class FeaturePeelingOptions:
    """Hyperparameters for ``FeatureSpacePeelingIndex`` (``thm:feature-peeling``)."""

    n_trees: int = 12
    leaf_size: int = 16
    eta_drop: float = 0.015
    peel_step_eta: Optional[float] = None
    beta_prime: float = 0.08
    peel_trials: int = 32
    sigma_net: float = 0.25
    eps_tiny: float = 0.03
    outlier_tol: float = 0.30
    outlier_cap: float = 0.35
    gamma_0: float = 0.20
    bucket_cap_factor: float = 2.5
    block_len: int = 14
    alpha_u_scale: float = 0.35  # scales affine update tilt in [-0.45, +0.45]
    alpha_q_scale: float = 0.35  # scales affine query tilt on standardized g_tilde
    rel_threshold_slack: float = 0.15
    survival_multiplier: float = 1.4
    max_filters_per_node: int = 8
    target_rho_q: float = 0.45
    target_rho_u: float = 0.45
    routing_slack: float = 0.15
    min_bucket_std: float = 0.08
    max_depth: int = 10
    seed: int = 0


@dataclass
class _FeatureBranch:
    bucket: int
    sign: float
    alpha_u: float
    bar_w: float
    ell: int
    thr_u: float
    thr_q: float
    coords: List[Array]
    children: List["_FeatureTreeNode"]


@dataclass
class _FeatureTreeNode:
    kind: str  # "leaf", "peel", or "lsf"
    radius: float
    size: int
    indices: Optional[Array] = None
    left: Optional["_FeatureTreeNode"] = None
    right: Optional["_FeatureTreeNode"] = None
    outlier_child: Optional["_FeatureTreeNode"] = None
    buckets: Optional[List[Array]] = None
    branches: Optional[List[_FeatureBranch]] = None


class FeatureSpacePeelingIndex:
    """Dimension-free 1D feature-space peeling index (``thm:feature-peeling``).

    Operates directly on bounded real-valued observables ``f(u) in [-B, B]^d``
    and ``g(q) in [-B, B]^d`` with *zero* dependence on alphabet sizes ``|U|``
    or ``|Q|`` (supporting arbitrary finite, large-alphabet quantized-Gaussian,
    or continuous data).

    Parameters
    ----------
    features_u : Array, shape (n, d)
        Real-valued database feature matrix ``f(u_j)_i in [-b_bound, b_bound]``.
    b_bound : float, optional
        Uniform bound ``B >= 1.0`` on ``|f|, |g|`` (inferred from data if omitted).
    options : FeaturePeelingOptions, optional
        Peeling and filter hyperparameters.
    """

    def __init__(
        self,
        features_u: Array,
        b_bound: Optional[float] = None,
        options: Optional[FeaturePeelingOptions] = None,
    ) -> None:
        self.features_u = np.asarray(features_u, dtype=float)
        if self.features_u.ndim != 2 or self.features_u.shape[0] == 0:
            raise ValueError("features_u must be a nonempty 2D float array of shape (n, d)")
        self.n, self.d = self.features_u.shape
        max_abs = float(np.max(np.abs(self.features_u)))
        self.b_bound = max(1.0, max_abs) if b_bound is None else float(b_bound)
        if self.b_bound < max(1.0, max_abs - 1e-9):
            raise ValueError("b_bound must be >= max(1.0, max |features_u|)")
        self.phi_u = self.features_u / self.b_bound  # in [-1, 1]^{n x d}
        self.options = options or FeaturePeelingOptions()
        self.rng = np.random.default_rng(self.options.seed)

        start = perf_counter()
        w0 = np.zeros(self.d, dtype=float)
        r0 = float(np.max(np.mean(self.phi_u * self.phi_u, axis=1)))
        r0 = min(1.0, max(r0, 1e-6))
        all_idx = np.arange(self.n, dtype=np.intp)
        self.trees: List[_FeatureTreeNode] = [
            self._build_node(all_idx, w0, r0, depth=0) for _ in range(self.options.n_trees)
        ]
        self.build_seconds = perf_counter() - start

    def _bucket_1d(self, w: Array) -> Tuple[List[Array], List[float], List[int]]:
        """Partition coordinates by a 1D uniform interval grid on [-1, 1] (Step (F4))."""
        opts = self.options
        k_grid = max(1, int(math.ceil(2.0 / opts.sigma_net)))
        bin_ids = np.clip(
            np.floor((w + 1.0) * (k_grid / 2.0)).astype(np.intp), 0, k_grid - 1
        )
        buckets: List[Array] = []
        bar_ws: List[float] = []
        for b in range(k_grid):
            cols = np.nonzero(bin_ids == b)[0]
            if cols.size > 0:
                buckets.append(cols)
                bar_ws.append(float(w[cols].mean()))
        good = [k for k, cols in enumerate(buckets) if (cols.size / self.d) >= opts.eps_tiny]
        if not good:
            good = [int(np.argmax([cols.size for cols in buckets]))]
        return buckets, bar_ws, good

    def _build_node(
        self,
        indices: Array,
        w: Array,
        radius: float,
        depth: int,
        cached_case2: Optional[Tuple[List[Array], List[float], List[int]]] = None,
    ) -> _FeatureTreeNode:
        opts = self.options
        n_cur = int(indices.size)
        if n_cur <= opts.leaf_size or depth >= opts.max_depth:
            return _FeatureTreeNode(kind="leaf", radius=radius, size=n_cur, indices=indices)

        sub_phi = self.phi_u[indices]

        # Case 1: 1-point L2^2-ball peeling in H_{1,d} = R^d.
        if cached_case2 is None and radius > opts.eta_drop + 1e-9:
            peeled = find_dense_l2_ball_1d(
                sub_phi,
                w=w,
                radius=radius,
                eta_drop=opts.eta_drop,
                beta_prime=opts.beta_prime,
                n_trials=opts.peel_trials,
                rng=self.rng,
                step_eta=opts.peel_step_eta,
            )
            if peeled is not None:
                in_ball, hat_w, new_radius = peeled
                c_idx = indices[in_ball]
                rem_idx = indices[~in_ball]
                left = self._build_node(c_idx, hat_w, new_radius, depth + 1, cached_case2=None)
                right = (
                    self._build_node(rem_idx, w, radius, depth + 1, cached_case2=None)
                    if rem_idx.size > 0
                    else None
                )
                return _FeatureTreeNode(
                    kind="peel", radius=radius, size=n_cur, left=left, right=right
                )

        # Case 2: 1D interval net + exact centroids + affine update tilts.
        if cached_case2 is not None:
            buckets, bar_ws, good_buckets = cached_case2
        else:
            buckets, bar_ws, good_buckets = self._bucket_1d(w)
            cached_case2 = (buckets, bar_ws, good_buckets)

        is_out = np.zeros(n_cur, dtype=bool)
        for k in good_buckets:
            emp = sub_phi[:, buckets[k]].mean(axis=1)
            is_out |= np.abs(emp - bar_ws[k]) > opts.outlier_tol
        n_out = int(is_out.sum())
        if n_out > int(opts.outlier_cap * n_cur):
            return _FeatureTreeNode(kind="leaf", radius=radius, size=n_cur, indices=indices)

        out_child = (
            self._build_node(indices[is_out], w, radius, depth + 1, cached_case2=None)
            if n_out > 0
            else None
        )
        clean_idx = indices[~is_out]
        if clean_idx.size <= opts.leaf_size:
            leaf_clean = _FeatureTreeNode(
                kind="leaf", radius=radius, size=int(clean_idx.size), indices=clean_idx
            )
            if out_child is None:
                return leaf_clean
            return _FeatureTreeNode(
                kind="peel", radius=radius, size=n_cur, left=leaf_clean, right=out_child
            )

        clean_f = self.features_u[clean_idx]
        # Rank good buckets by empirical feature variance * weight.
        scored = []
        for k in good_buckets:
            cols = buckets[k]
            mu_k = self.b_bound * bar_ws[k]
            std_k = float(np.sqrt(np.mean((clean_f[:, cols] - mu_k) ** 2)))
            if std_k >= opts.min_bucket_std:
                scored.append((std_k * std_k * cols.size, k, std_k))
        scored.sort(reverse=True)
        if not scored:
            return _FeatureTreeNode(kind="leaf", radius=radius, size=n_cur, indices=indices)

        cap_size = max(
            opts.leaf_size, int(math.ceil(opts.bucket_cap_factor * opts.gamma_0 * clean_idx.size))
        )
        cap_size = min(cap_size, max(opts.leaf_size, int(0.40 * clean_idx.size)))
        ell = max(2, opts.block_len)
        p1_est = max(0.16, opts.gamma_0 ** (0.50 + opts.target_rho_u))
        n_filt = max(
            2, min(opts.max_filters_per_node, int(math.ceil(opts.survival_multiplier / p1_est)))
        )

        branches: List[_FeatureBranch] = []
        for _, k, std_k in scored[:1]:
            cols = buckets[k]
            bar_w = bar_ws[k]
            mu_k = self.b_bound * bar_w
            # Keep affine tilt 1 + s * alpha_u * (f(x) - B * bar_w) strictly inside [1/2, 3/2].
            alpha_u = min(0.24 / self.b_bound, opts.alpha_u_scale / max(std_k, 1e-6))
            # Both +1 and -1 directions guarantee coverage for both tails of the correlation.
            for sign in (1.0, -1.0):
                probe_s = cols[self.rng.integers(0, cols.size, size=ell)]
                probe_b = 1.0 + (sign * alpha_u) * (clean_f[:, probe_s] - mu_k)
                probe_scores = np.log(np.maximum(probe_b, 0.25)).mean(axis=1)
                thr_u = max(1e-5, float(np.quantile(probe_scores, max(0.50, 1.0 - opts.gamma_0))))
                e_c = max(0.0, 1.0 + opts.target_rho_u - opts.target_rho_q - opts.routing_slack)
                # Theoretical query divergence matches (alpha_q / (alpha_u * std_k))^2 * d_u.
                eff_eps_u = max(1e-4, alpha_u * std_k)
                q_scale = (opts.alpha_q_scale / eff_eps_u) ** 2
                thr_q = max(1e-5, e_c * q_scale * thr_u * (1.0 - opts.rel_threshold_slack))

                c_list: List[Array] = []
                ch_list: List[_FeatureTreeNode] = []
                for _ in range(n_filt):
                    s = cols[self.rng.integers(0, cols.size, size=ell)]
                    b_vals = 1.0 + (sign * alpha_u) * (clean_f[:, s] - mu_k)
                    ok = np.log(np.maximum(b_vals, 0.25)).mean(axis=1) >= thr_u
                    b_cnt = int(ok.sum())
                    if 0 < b_cnt <= cap_size:
                        c_list.append(s)
                        ch_list.append(
                            self._build_node(
                                clean_idx[ok], w, radius, depth + 1, cached_case2=cached_case2
                            )
                        )
                if ch_list:
                    branches.append(
                        _FeatureBranch(
                            bucket=k,
                            sign=sign,
                            alpha_u=alpha_u,
                            bar_w=bar_w,
                            ell=ell,
                            thr_u=thr_u,
                            thr_q=thr_q,
                            coords=c_list,
                            children=ch_list,
                        )
                    )

        if not branches:
            return _FeatureTreeNode(kind="leaf", radius=radius, size=n_cur, indices=indices)
        return _FeatureTreeNode(
            kind="lsf",
            radius=radius,
            size=n_cur,
            outlier_child=out_child,
            buckets=buckets,
            branches=branches,
        )

    def query(
        self,
        g_q: Array,
        is_close_fn: Callable[[int, Array], bool],
    ) -> Tuple[Optional[int], Dict[str, int]]:
        """Query using the bounded query feature vector ``g_q`` of shape ``(d,)``."""
        gq = np.asarray(g_q, dtype=float)
        checked: set[int] = set()
        stats = {
            "candidate_checks": 0,
            "filter_evals": 0,
            "peel_nodes": 0,
            "lsf_nodes": 0,
            "leaf_nodes": 0,
            "routed_skipped": 0,
        }
        opts = self.options

        def _visit(node: Optional[_FeatureTreeNode]) -> Optional[int]:
            if node is None:
                return None
            if node.kind == "leaf":
                stats["leaf_nodes"] += 1
                assert node.indices is not None
                for idx in node.indices:
                    idx_int = int(idx)
                    if idx_int in checked:
                        continue
                    checked.add(idx_int)
                    stats["candidate_checks"] += 1
                    if is_close_fn(idx_int, self.features_u[idx_int]):
                        return idx_int
                return None
            if node.kind == "peel":
                stats["peel_nodes"] += 1
                hit = _visit(node.left)
                if hit is not None:
                    return hit
                return _visit(node.right)

            stats["lsf_nodes"] += 1
            hit = _visit(node.outlier_child)
            if hit is not None:
                return hit

            assert node.buckets is not None and node.branches is not None
            # Precompute exact standardized query features tilde_g_k on each touched bucket.
            q_std_cache: Dict[int, Optional[Tuple[Array, float]]] = {}
            for br in node.branches:
                if br.bucket not in q_std_cache:
                    cols = node.buckets[br.bucket]
                    sub_q = gq[cols]
                    mu_q = float(sub_q.mean())
                    sd_q = float(np.sqrt(np.mean((sub_q - mu_q) ** 2)))
                    if sd_q < opts.min_bucket_std:
                        q_std_cache[br.bucket] = None
                    else:
                        # Store standardized g on full coordinate indexing for O(ell) lookup.
                        tilde_g_sub = (sub_q - mu_q) / sd_q
                        b_max_q = max(1.0, float(np.max(np.abs(tilde_g_sub))))
                        aq = min(opts.alpha_q_scale, 0.48 / b_max_q)
                        q_std_cache[br.bucket] = ((gq - mu_q) / sd_q, aq)

                cached = q_std_cache[br.bucket]
                if cached is None:
                    stats["routed_skipped"] += 1
                    continue
                tilde_g_full, aq = cached
                # Rescale thr_q if aq had to be clamped to keep 1 + aq * tilde_g in [0.52, 1.48].
                eff_thr_q = br.thr_q * ((aq / max(opts.alpha_q_scale, 1e-9)) ** 2)
                for s, child in zip(br.coords, br.children):
                    stats["filter_evals"] += 1
                    a_vals = 1.0 + (br.sign * aq) * tilde_g_full[s]
                    if float(np.log(np.maximum(a_vals, 0.25)).mean()) < eff_thr_q:
                        continue
                    hit = _visit(child)
                    if hit is not None:
                        return hit
            return None

        for tree in self.trees:
            hit = _visit(tree)
            if hit is not None:
                return hit, stats
        return None, stats

    def tree_stats(self) -> Dict[str, float]:
        """Summarize structural statistics across the built feature-peeling forest."""
        peel = lsf = leaf = space_refs = max_d = 0
        min_rad = 1.0

        def _walk(node: Optional[_FeatureTreeNode], d: int) -> None:
            nonlocal peel, lsf, leaf, space_refs, max_d, min_rad
            if node is None:
                return
            max_d = max(max_d, d)
            min_rad = min(min_rad, node.radius)
            if node.kind == "leaf":
                leaf += 1
                space_refs += int(node.indices.size) if node.indices is not None else 0
            elif node.kind == "peel":
                peel += 1
                _walk(node.left, d + 1)
                _walk(node.right, d + 1)
            else:
                lsf += 1
                _walk(node.outlier_child, d + 1)
                if node.branches:
                    for br in node.branches:
                        for ch in br.children:
                            _walk(ch, d + 1)

        for t in self.trees:
            _walk(t, 0)
        return {
            "n_trees": float(len(self.trees)),
            "peel_nodes": float(peel),
            "lsf_nodes": float(lsf),
            "leaf_nodes": float(leaf),
            "space_refs": float(space_refs),
            "space_expansion": float(space_refs) / max(1, self.n),
            "max_depth": float(max_d),
            "min_peeled_radius": float(min_rad),
            "build_seconds": float(self.build_seconds),
        }


# ---------------------------------------------------------------------------
# Data-independent baseline & clustered synthetic datasets
# ---------------------------------------------------------------------------


class DataIndependentLSFIndex:
    """Matching data-independent branching-tree LSF baseline (Theorem 1)."""

    def __init__(
        self,
        data: Array,
        global_close: Sequence[Array],
        global_far: Sequence[Array],
        n_trees: int = 8,
        leaf_size: int = 16,
        gamma_0: float = 0.20,
        rel_threshold_slack: float = 0.15,
        survival_multiplier: float = 1.6,
        max_block_len: int = 24,
        max_filters_per_node: int = 16,
        max_depth: int = 16,
        seed: int = 0,
    ) -> None:
        self.data = np.asarray(data, dtype=np.intp)
        self.n, self.d = self.data.shape
        self.leaf_size = leaf_size
        self.rel_threshold_slack = rel_threshold_slack
        self.max_depth = max_depth
        self.rng = np.random.default_rng(seed)

        min_delta = math.log(1.0 / gamma_0) / max(1, max_block_len)
        solver = PracticalPDPSolver(
            global_close,
            global_far,
            SolverOptions(
                max_outer=35,
                restarts=4,
                separation_margin=max(1e-3, 0.5 * min_delta),
                seed=seed,
            ),
        )
        self.tilt_result = solver.solve()
        if not bool(self.tilt_result["feasible"]):
            solver = PracticalPDPSolver(
                global_close,
                global_far,
                SolverOptions(max_outer=35, restarts=4, separation_margin=1e-4, seed=seed),
            )
            self.tilt_result = solver.solve()
        t_u = np.asarray(self.tilt_result["T_U"], dtype=float)
        t_q = np.asarray(self.tilt_result["T_Q"], dtype=float)
        self.log_b = np.log(t_u / solver.p_u)
        self.log_a = np.log(t_q / solver.p_q)
        self.d_u = float(self.tilt_result["d_u"])
        self.d_q = float(self.tilt_result["d_q"])
        j_c = float(self.tilt_result["J_close"])
        delta = max(1e-6, float(self.tilt_result["delta"]))
        self.ell = max(2, min(max_block_len, int(math.ceil(math.log(1.0 / gamma_0) / delta))))
        p1_est = max(1e-2, math.exp(-self.ell * j_c))
        self.n_filt = max(
            2, min(max_filters_per_node, int(math.ceil(survival_multiplier / p1_est)))
        )

        start = perf_counter()
        all_idx = np.arange(self.n, dtype=np.intp)
        self.trees = [self._build(all_idx, 0) for _ in range(n_trees)]
        self.build_seconds = perf_counter() - start

    def _build(self, indices: Array, depth: int) -> Dict[str, object]:
        if indices.size <= self.leaf_size or depth >= self.max_depth:
            return {"leaf": True, "indices": indices}
        sub = self.data[indices]
        thr_u = (1.0 - self.rel_threshold_slack) * self.d_u
        coords = []
        children = []
        cap = int(0.85 * indices.size)
        for _ in range(self.n_filt):
            s = self.rng.integers(0, self.d, size=self.ell)
            ok = self.log_b[sub[:, s]].mean(axis=1) >= thr_u
            cnt = int(ok.sum())
            if 0 < cnt <= cap:
                coords.append(s)
                children.append(self._build(indices[ok], depth + 1))
        if not children:
            return {"leaf": True, "indices": indices}
        return {"leaf": False, "coords": coords, "children": children}

    def query(
        self,
        q: Array,
        is_close_fn: Callable[[int, Array], bool],
    ) -> Tuple[Optional[int], Dict[str, int]]:
        q_arr = np.asarray(q, dtype=np.intp)
        checked: set[int] = set()
        stats = {"candidate_checks": 0, "filter_evals": 0}
        thr_q = (1.0 - self.rel_threshold_slack) * self.d_q

        def _visit(node: Dict[str, object]) -> Optional[int]:
            if bool(node["leaf"]):
                for idx in node["indices"]:
                    idx_int = int(idx)
                    if idx_int in checked:
                        continue
                    checked.add(idx_int)
                    stats["candidate_checks"] += 1
                    if is_close_fn(idx_int, self.data[idx_int]):
                        return idx_int
                return None
            for s, child in zip(node["coords"], node["children"]):
                stats["filter_evals"] += 1
                if float(self.log_a[q_arr[s]].mean()) >= thr_q:
                    hit = _visit(child)
                    if hit is not None:
                        return hit
            return None

        for t in self.trees:
            hit = _visit(t)
            if hit is not None:
                return hit, stats
        return None, stats


def make_clustered_binary_dataset(
    n_points: int = 1600,
    d: int = 240,
    n_clusters: int = 4,
    active_frac: float = 0.40,
    p_active: float = 0.25,
    close_flip: float = 0.08,
    n_queries: int = 40,
    seed: int = 0,
    invert_query: bool = False,
) -> Dict[str, object]:
    """Generate a correlated-far binary dataset with zero-core/one-core clusters.

    When ``invert_query=True``, active query bits are inverted (``Q = 1 - U``
    with noise ``close_flip``), exercising permutation-invariant Universal Sanov
    filtering where identity-tilt dictionaries fail completely.
    """
    rng = np.random.default_rng(seed)
    core_len = max(4, int(round(0.15 * d)))
    active_len = max(8, int(round(active_frac * d)))
    if core_len + active_len > d:
        raise ValueError("core_len + active_len must be <= d")

    data = np.zeros((n_points, d), dtype=np.intp)
    labels = np.repeat(np.arange(n_clusters), (n_points + n_clusters - 1) // n_clusters)[:n_points]
    rng.shuffle(labels)

    cluster_cores: List[Array] = []
    cluster_actives: List[Array] = []
    perm = rng.permutation(d)
    for c in range(n_clusters):
        shift = (c * (d // n_clusters)) % d
        rolled = np.roll(perm, shift)
        core_cols = rolled[:core_len]
        act_cols = rolled[core_len : core_len + active_len]
        cluster_cores.append(core_cols)
        cluster_actives.append(act_cols)
        idx = np.nonzero(labels == c)[0]
        data[np.ix_(idx, core_cols)] = 1
        data[np.ix_(idx, act_cols)] = (rng.random((idx.size, active_len)) < p_active).astype(
            np.intp
        )

    q_targets = rng.choice(n_points, size=n_queries, replace=False)
    queries = np.zeros((n_queries, d), dtype=np.intp)
    for qi, target in enumerate(q_targets):
        c = int(labels[target])
        q = data[target].copy()
        act_cols = cluster_actives[c]
        redraw = rng.random(act_cols.size) < close_flip
        q[act_cols[redraw]] = (rng.random(int(redraw.sum())) < p_active).astype(np.intp)
        if invert_query:
            q[act_cols] = 1 - q[act_cols]
        queries[qi] = q

    w_global = (core_len + active_len * p_active) / d
    p_act_11 = p_active * ((1.0 - close_flip) + close_flip * p_active)
    p_close_11 = (core_len + active_len * p_act_11) / d
    p_far_same_11 = (core_len + active_len * p_active * p_active) / d
    global_close = np.array(
        [
            [1.0 - 2 * w_global + p_close_11, w_global - p_close_11],
            [w_global - p_close_11, p_close_11],
        ],
        dtype=float,
    )
    global_far_same = np.array(
        [
            [1.0 - 2 * w_global + p_far_same_11, w_global - p_far_same_11],
            [w_global - p_far_same_11, p_far_same_11],
        ],
        dtype=float,
    )
    global_far_ind = np.outer([1.0 - w_global, w_global], [1.0 - w_global, w_global])

    def local_close_fn(w_k: Array, _pi_k: float) -> Optional[Array]:
        p = float(w_k[1])
        if p <= 0.03 or p >= 0.97:
            return None
        p11 = p * ((1.0 - close_flip) + close_flip * p)
        if not invert_query:
            return np.array(
                [
                    [1.0 - 2 * p + p11, p - p11],
                    [p - p11, p11],
                ],
                dtype=float,
            )
        # Inverted active channel: Q_act = 1 - U_act (marginals (1-p, p) vs (p, 1-p)).
        return np.array(
            [
                [p - p11, 1.0 - 2 * p + p11],
                [p11, p - p11],
            ],
            dtype=float,
        )

    return {
        "data": data,
        "labels": labels,
        "queries": queries,
        "targets": q_targets,
        "global_close": global_close,
        "global_far_same": global_far_same,
        "global_far_ind": global_far_ind,
        "local_close_fn": local_close_fn,
        "w_global": w_global,
        "p_close_11": p_close_11,
        "p_far_same_11": p_far_same_11,
    }


def make_clustered_asymmetric_dataset(
    n_points: int = 1200,
    d: int = 240,
    alphabet_u: int = 4,
    alphabet_q: int = 3,
    n_clusters: int = 4,
    active_frac: float = 0.45,
    noise_prob: float = 0.10,
    n_queries: int = 30,
    seed: int = 0,
) -> Dict[str, object]:
    """Generate a clustered correlated-far dataset with asymmetric alphabets ``|U| != |Q|``.

    On active coordinates, ``Q`` is a noisy surjective non-identity function
    ``phi(U) = (alphabet_q - 1 - (U % alphabet_q))`` (testing Universal Sanov
    without any knowledge of ``|Q|`` or symbol alignment).
    """
    rng = np.random.default_rng(seed)
    core_len = max(6, int(round(0.20 * d)))
    active_len = max(12, int(round(active_frac * d)))
    data = np.zeros((n_points, d), dtype=np.intp)
    labels = np.repeat(np.arange(n_clusters), (n_points + n_clusters - 1) // n_clusters)[:n_points]
    rng.shuffle(labels)

    perm = rng.permutation(d)
    cluster_actives: List[Array] = []
    for c in range(n_clusters):
        shift = (c * (d // n_clusters)) % d
        rolled = np.roll(perm, shift)
        core_cols = rolled[:core_len]
        act_cols = rolled[core_len : core_len + active_len]
        cluster_actives.append(act_cols)
        idx = np.nonzero(labels == c)[0]
        # Cluster-specific core symbol creates strong within-cluster correlation.
        data[np.ix_(idx, core_cols)] = (c % (alphabet_u - 1)) + 1
        data[np.ix_(idx, act_cols)] = rng.integers(0, alphabet_u, size=(idx.size, active_len))

    q_targets = rng.choice(n_points, size=n_queries, replace=False)
    queries = np.zeros((n_queries, d), dtype=np.intp)
    for qi, target in enumerate(q_targets):
        c = int(labels[target])
        u = data[target]
        q = (alphabet_q - 1) - (u % alphabet_q)
        act_cols = cluster_actives[c]
        redraw = rng.random(act_cols.size) < noise_prob
        q[act_cols[redraw]] = rng.integers(0, alphabet_q, size=int(redraw.sum()))
        queries[qi] = q

    return {
        "data": data,
        "labels": labels,
        "queries": queries,
        "targets": q_targets,
        "alphabet_u": alphabet_u,
        "alphabet_q": alphabet_q,
    }


def make_clustered_continuous_dataset(
    n_points: int = 1200,
    d: int = 200,
    n_clusters: int = 4,
    b_bound: float = 2.5,
    close_rho: float = 0.85,
    cluster_shift: float = 0.85,
    n_queries: int = 30,
    seed: int = 0,
) -> Dict[str, object]:
    """Generate a clustered continuous bounded dataset in ``[-B, B]^d`` for ``thm:feature-peeling``.

    Database points live in ``n_clusters`` shifted clusters (creating strong
    positive far correlation within each cluster) plus local i.i.d. bounded
    variation.  Planted queries correlate with their target at local correlation
    ``close_rho`` on the non-constant coordinates.
    """
    rng = np.random.default_rng(seed)
    labels = np.repeat(np.arange(n_clusters), (n_points + n_clusters - 1) // n_clusters)[:n_points]
    rng.shuffle(labels)

    # Cluster centers live on disjoint coordinate blocks with shift +/- cluster_shift.
    block = d // (2 * n_clusters)
    centers = np.zeros((n_clusters, d), dtype=float)
    active_masks = np.ones((n_clusters, d), dtype=bool)
    for c in range(n_clusters):
        s = c * block
        centers[c, s : s + block] = cluster_shift * (1.0 if c % 2 == 0 else -1.0)
        active_masks[c, s : s + block] = False

    noise_scale = math.sqrt(max(0.05, 1.0 - (block / d) * cluster_shift * cluster_shift))
    raw_z = rng.normal(0.0, noise_scale, size=(n_points, d))
    features_u = np.empty((n_points, d), dtype=float)
    for c in range(n_clusters):
        idx = np.nonzero(labels == c)[0]
        mat = np.broadcast_to(centers[c], (idx.size, d)).copy()
        act = active_masks[c]
        mat[:, act] = raw_z[np.ix_(idx, act)]
        features_u[idx] = np.clip(mat, -b_bound, b_bound)

    q_targets = rng.choice(n_points, size=n_queries, replace=False)
    queries = np.empty((n_queries, d), dtype=float)
    perp_scale = math.sqrt(max(0.0, 1.0 - close_rho * close_rho)) * noise_scale
    for qi, target in enumerate(q_targets):
        c = int(labels[target])
        q = features_u[target].copy()
        act = active_masks[c]
        q[act] = close_rho * features_u[target, act] + rng.normal(0.0, perp_scale, size=int(act.sum()))
        queries[qi] = np.clip(q, -b_bound, b_bound)

    return {
        "features_u": features_u,
        "labels": labels,
        "queries": queries,
        "targets": q_targets,
        "b_bound": b_bound,
    }
