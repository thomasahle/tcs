"""Practical finite-alphabet PDP filter-design solver.

Searches over marginal exponential tilts

    T_U(u) proportional to P_U(u) * exp(theta_U(u)),
    T_Q(q) proportional to P_Q(q) * exp(theta_Q(q)),

to minimize a weighted combination ``weight_q * rho_q + weight_u * rho_u`` of
the data-independent PDP exponents from Corollary 1 of the compact-type PDP
paper:

    rho_q = (J_close - d_q) / (J_far - d_q),
    rho_u = (J_close - d_u) / (J_far - d_q).

Key algorithmic features:
* Exact zero-support-preserving 2D active-set damped Newton solver for the
  concave Chernoff inner problem J(P; a, b), with warm starting across outer
  iterations.
* Two-sided primal-dual certification (``certify``): strict primal KL upper
  bounds on every close law and dual Chernoff lower bounds on every far law,
  yielding guaranteed upper bounds on the returned tilt's true (rho_q, rho_u).
* True HGR/SVD and contrastive (close-minus-far) spectral starts at multiple
  scales, plus random starts, L-BFGS-B on the exact envelope gradient, optional
  smooth homotopy refinement at scenario ties, and a short coordinate polish.

The outer problem is nonconvex in (theta_U, theta_Q), so the solver is a
practical local optimizer with certified upper bounds for the returned tilt
rather than a global optimality solver.
"""

from __future__ import annotations

from dataclasses import dataclass
import math
from time import perf_counter
from typing import Dict, Iterable, List, Sequence, Tuple

import numpy as np
from scipy.optimize import minimize


Array = np.ndarray


def _normalize_table(p: Array) -> Array:
    """Validate and normalize a nonnegative joint probability table, preserving zeros."""
    arr = np.asarray(p, dtype=float)
    if arr.ndim != 2 or arr.size == 0:
        raise ValueError("joint law must be a nonempty 2D array")
    if not np.all(np.isfinite(arr)):
        raise ValueError("joint law contains non-finite entries")
    if np.any(arr < -1e-15):
        raise ValueError("joint law contains negative entries")
    arr = np.maximum(arr, 0.0)
    total = float(arr.sum())
    if total <= 0.0:
        raise ValueError("joint law must have strictly positive total mass")
    return arr / total


def _marginals(p: Array) -> Tuple[Array, Array]:
    """Return row (U) and column (Q) marginals of a normalized joint table."""
    pu = p.sum(axis=1)
    pq = p.sum(axis=0)
    pu_sum = float(pu.sum())
    pq_sum = float(pq.sum())
    return pu / pu_sum, pq / pq_sum


def balance_joint(
    p: Array,
    target_u: Array | None = None,
    target_q: Array | None = None,
    iterations: int = 500,
    tol: float = 1e-12,
) -> Array:
    """Project a nonnegative table onto prescribed row and column marginals.

    Uses iterative proportional fitting (Sinkhorn raking) with exact support
    preservation and early stopping once marginal error is below ``tol``.

    Parameters
    ----------
    p : Array, shape (|U|, |Q|)
        Nonnegative joint table.
    target_u : Array, shape (|U|,), optional
        Desired row marginal (defaults to row marginal of ``p``).
    target_q : Array, shape (|Q|,), optional
        Desired column marginal (defaults to column marginal of ``p``).
    iterations : int
        Maximum number of Sinkhorn sweeps.
    tol : float
        Max-norm marginal stopping tolerance.
    """
    arr = _normalize_table(p).copy()
    row, col = _marginals(arr)
    tu = row if target_u is None else np.asarray(target_u, dtype=float)
    tq = col if target_q is None else np.asarray(target_q, dtype=float)
    if arr.shape != (tu.size, tq.size):
        raise ValueError("target marginals have incompatible dimensions")
    if np.any(tu < 0.0) or np.any(tq < 0.0) or float(tu.sum()) <= 0.0 or float(tq.sum()) <= 0.0:
        raise ValueError("target marginals must be nonnegative with positive sum")
    tu = tu / float(tu.sum())
    tq = tq / float(tq.sum())

    for _ in range(iterations):
        r_sum = arr.sum(axis=1)
        scale_r = np.divide(tu, r_sum, out=np.zeros_like(tu), where=r_sum > 0.0)
        arr *= scale_r[:, None]
        c_sum = arr.sum(axis=0)
        scale_c = np.divide(tq, c_sum, out=np.zeros_like(tq), where=c_sum > 0.0)
        arr *= scale_c[None, :]
        if max(float(np.max(np.abs(arr.sum(axis=1) - tu))),
               float(np.max(np.abs(arr.sum(axis=0) - tq)))) <= tol:
            break
    total = float(arr.sum())
    if total <= 0.0:
        raise ValueError("Sinkhorn scaling collapsed to zero; check table support vs. target marginals")
    arr = arr / total
    residual = max(float(np.max(np.abs(arr.sum(axis=1) - tu))),
                   float(np.max(np.abs(arr.sum(axis=0) - tq))))
    if residual > max(10.0 * tol, 1e-10):
        raise ValueError(
            f"target marginals are incompatible with table support (residual={residual:.3e})"
        )
    return arr


def _softmax_tilt(base: Array, log_base: Array, theta: Array) -> Tuple[Array, Array, float]:
    """Return T, log(T/base), and D(T || base) for full-support base."""
    log_t = log_base + theta
    m = float(np.max(log_t))
    w = np.exp(log_t - m)
    inv_s = 1.0 / float(w.sum())
    t = w * inv_s
    log_ratio = (log_t - m) + math.log(inv_s) - log_base
    kl = max(0.0, float(np.dot(t, log_ratio)))
    return t, log_ratio, kl


class _PreparedLaw:
    """Precomputed support-preserving representation of a joint table P(u, q)."""

    __slots__ = ("p", "shape", "is_dense", "log_p", "ui", "qi", "log_p_nz")

    def __init__(self, p: Array) -> None:
        self.p = _normalize_table(p)
        self.shape = self.p.shape
        mask = self.p > 0.0
        self.is_dense = bool(np.all(mask))
        if self.is_dense:
            self.log_p = np.log(self.p)
            self.ui = np.empty(0, dtype=np.intp)
            self.qi = np.empty(0, dtype=np.intp)
            self.log_p_nz = np.empty(0, dtype=float)
        else:
            self.log_p = np.empty((0, 0), dtype=float)
            self.ui, self.qi = np.nonzero(mask)
            self.log_p_nz = np.log(self.p[self.ui, self.qi])


def _eval_dual_2d(
    law: _PreparedLaw,
    phi_u: Array,
    phi_q: Array,
    d_q: float,
    d_u: float,
    lam0: float,
    lam1: float,
    phi_u_max: float,
    phi_q_max: float,
    use_fast_gemv: bool,
) -> Tuple[float, float, float, float, float, float, Array, Array]:
    """Evaluate dual F(lam), gradient (g0, g1), negative Hessian (h00, h01, h11),
    and tilted marginals (r_u, r_q)."""
    if use_fast_gemv:
        # Rank-1 diagonal scaling avoids O(|U||Q|) exp() calls and 2D
        # temporary allocations while preserving exact zeros in P.
        au = np.exp(lam1 * (phi_u - phi_u_max))
        aq = np.exp(lam0 * (phi_q - phi_q_max))
        paq = law.p @ aq
        s = float(np.dot(au, paq))
        if s > 1e-300 and math.isfinite(s):
            inv_s = 1.0 / s
            log_norm = lam0 * phi_q_max + lam1 * phi_u_max + math.log(s)
            r_u = (au * paq) * inv_s
            r_q = (aq * (au @ law.p)) * inv_s
            eq = float(np.dot(r_q, phi_q))
            eu = float(np.dot(r_u, phi_u))
            dq_c = phi_q - eq
            du_c = phi_u - eu
            h00 = float(np.dot(r_q, dq_c * dq_c))
            h11 = float(np.dot(r_u, du_c * du_c))
            h01 = float(np.dot(au * du_c, law.p @ (aq * dq_c))) * inv_s
            val = lam0 * d_q + lam1 * d_u - log_norm
            return val, d_q - eq, d_u - eu, h00, h01, h11, r_u, r_q

    # Overflow/underflow-safe log-domain fallback for extreme multipliers.
    if law.is_dense:
        z = law.log_p + lam0 * phi_q[None, :] + lam1 * phi_u[:, None]
        z_max = float(z.max())
        w = np.exp(z - z_max)
        s = float(w.sum())
        log_norm = z_max + math.log(s)
        r = w * (1.0 / s)
        r_q = r.sum(axis=0)
        r_u = r.sum(axis=1)
        eq = float(np.dot(r_q, phi_q))
        eu = float(np.dot(r_u, phi_u))
        dq_c = phi_q - eq
        du_c = phi_u - eu
        h00 = float(np.dot(r_q, dq_c * dq_c))
        h11 = float(np.dot(r_u, du_c * du_c))
        h01 = float(np.dot(du_c, r @ dq_c))
    else:
        fu = phi_u[law.ui]
        fq = phi_q[law.qi]
        z = law.log_p_nz + lam0 * fq + lam1 * fu
        z_max = float(z.max())
        w = np.exp(z - z_max)
        s = float(w.sum())
        log_norm = z_max + math.log(s)
        r_nz = w * (1.0 / s)
        eq = float(np.dot(r_nz, fq))
        eu = float(np.dot(r_nz, fu))
        dq_c = fq - eq
        du_c = fu - eu
        h00 = float(np.dot(r_nz, dq_c * dq_c))
        h11 = float(np.dot(r_nz, du_c * du_c))
        h01 = float(np.dot(r_nz, du_c * dq_c))
        r_u = np.bincount(law.ui, weights=r_nz, minlength=law.shape[0])
        r_q = np.bincount(law.qi, weights=r_nz, minlength=law.shape[1])

    val = lam0 * d_q + lam1 * d_u - log_norm
    return val, d_q - eq, d_u - eu, h00, h01, h11, r_u, r_q


def _eval_dual_value_only(
    law: _PreparedLaw,
    phi_u: Array,
    phi_q: Array,
    d_q: float,
    d_u: float,
    lam0: float,
    lam1: float,
    phi_u_max: float,
    phi_q_max: float,
    use_fast_gemv: bool,
) -> float:
    """Fast scalar dual evaluation for Armijo backtracking."""
    if use_fast_gemv:
        au = np.exp(lam1 * (phi_u - phi_u_max))
        aq = np.exp(lam0 * (phi_q - phi_q_max))
        s = float(np.dot(au, law.p @ aq))
        if s > 1e-300 and math.isfinite(s):
            return lam0 * (d_q - phi_q_max) + lam1 * (d_u - phi_u_max) - math.log(s)

    if law.is_dense:
        z = law.log_p + lam0 * phi_q[None, :] + lam1 * phi_u[:, None]
    else:
        z = law.log_p_nz + lam0 * phi_q[law.qi] + lam1 * phi_u[law.ui]
    z_max = float(z.max())
    log_norm = z_max + math.log(float(np.exp(z - z_max).sum()))
    return lam0 * d_q + lam1 * d_u - log_norm


def _solve_chernoff_prepared(
    law: _PreparedLaw,
    phi_u: Array,
    phi_q: Array,
    d_q: float,
    d_u: float,
    warm_start: Array | None = None,
    maxiter: int = 60,
    gtol: float = 1e-11,
    max_lambda: float = 1e4,
) -> Tuple[float, Array, Array, Array, float, float]:
    """Solve the 2D concave Chernoff dual via active-set damped Newton.

    Returns ``(value, lam, r_u, r_q, g0, g1)`` where ``g0 = d_q - E_R[phi_q]``
    and ``g1 = d_u - E_R[phi_u]``.
    """
    if warm_start is None:
        lam0 = 0.0
        lam1 = 0.0
    else:
        lam0 = min(max_lambda, max(0.0, float(warm_start[0])))
        lam1 = min(max_lambda, max(0.0, float(warm_start[1])))

    phi_u_max = float(phi_u.max())
    phi_q_max = float(phi_q.max())
    span_u = max(1e-12, phi_u_max - float(phi_u.min()))
    span_q = max(1e-12, phi_q_max - float(phi_q.min()))

    fast = (lam0 * span_q <= 250.0) and (lam1 * span_u <= 250.0)
    val, g0, g1, h00, h01, h11, r_u, r_q = _eval_dual_2d(
        law, phi_u, phi_q, d_q, d_u, lam0, lam1, phi_u_max, phi_q_max, fast
    )

    for _ in range(maxiter):
        pg0 = g0 if (0.0 < lam0 < max_lambda) else (max(0.0, g0) if lam0 <= 0.0 else min(0.0, g0))
        pg1 = g1 if (0.0 < lam1 < max_lambda) else (max(0.0, g1) if lam1 <= 0.0 else min(0.0, g1))
        if max(abs(pg0), abs(pg1)) <= gtol:
            break

        free0 = (0.0 < lam0 < max_lambda) or (lam0 <= 0.0 and g0 > 0.0) or (lam0 >= max_lambda and g0 < 0.0)
        free1 = (0.0 < lam1 < max_lambda) or (lam1 <= 0.0 and g1 > 0.0) or (lam1 >= max_lambda and g1 < 0.0)
        reg = 1e-12 * max(1.0, h00 + h11)

        if free0 and free1:
            a00 = h00 + reg
            a11 = h11 + reg
            det = a00 * a11 - h01 * h01
            if det > 1e-18 * (a00 * a11 + 1.0):
                d0 = (a11 * g0 - h01 * g1) / det
                d1 = (-h01 * g0 + a00 * g1) / det
            else:
                damp = 1e-6 * max(1.0, h00 + h11)
                a00 = h00 + damp
                a11 = h11 + damp
                det = a00 * a11 - h01 * h01
                d0 = (a11 * g0 - h01 * g1) / det
                d1 = (-h01 * g0 + a00 * g1) / det
        elif free0:
            d0 = g0 / (h00 + reg)
            d1 = 0.0
        elif free1:
            d0 = 0.0
            d1 = g1 / (h11 + reg)
        else:
            break

        step_norm = max(abs(d0), abs(d1))
        if step_norm > 50.0:
            scale = 50.0 / step_norm
            d0 *= scale
            d1 *= scale

        alpha = 1.0
        accepted = False
        for _ in range(25):
            n0 = min(max_lambda, max(0.0, lam0 + alpha * d0))
            n1 = min(max_lambda, max(0.0, lam1 + alpha * d1))
            dx0 = n0 - lam0
            dx1 = n1 - lam1
            slope = g0 * dx0 + g1 * dx1
            if slope <= 0.0:
                d0, d1 = pg0, pg1
                n0 = min(max_lambda, max(0.0, lam0 + alpha * d0))
                n1 = min(max_lambda, max(0.0, lam1 + alpha * d1))
                dx0 = n0 - lam0
                dx1 = n1 - lam1
                slope = g0 * dx0 + g1 * dx1
                if slope <= 0.0:
                    break
            nfast = (n0 * span_q <= 250.0) and (n1 * span_u <= 250.0)
            nval = _eval_dual_value_only(
                law, phi_u, phi_q, d_q, d_u, n0, n1, phi_u_max, phi_q_max, nfast
            )
            if nval >= val + 1e-4 * slope - 1e-14:
                lam0, lam1 = n0, n1
                accepted = True
                break
            alpha *= 0.5

        if not accepted:
            break
        fast = (lam0 * span_q <= 250.0) and (lam1 * span_u <= 250.0)
        val, g0, g1, h00, h01, h11, r_u, r_q = _eval_dual_2d(
            law, phi_u, phi_q, d_q, d_u, lam0, lam1, phi_u_max, phi_q_max, fast
        )

    return max(0.0, float(val)), np.array([lam0, lam1], dtype=float), r_u, r_q, g0, g1


def chernoff_rate(
    p: Array,
    log_b_u: Array,
    log_a_q: Array,
    d_q: float,
    d_u: float,
    warm_start: Array | None = None,
    maxiter: int = 60,
) -> Tuple[float, Array]:
    """Compute J(P; a, b) and a maximizing Chernoff multiplier lam >= 0.

    The dual objective is concave in ``lam >= 0``.  Any returned dual value is
    a valid lower bound on the exact rate J(P; a, b).
    """
    law = _PreparedLaw(p)
    phi_u = np.asarray(log_b_u, dtype=float)
    phi_q = np.asarray(log_a_q, dtype=float)
    val, lam, _, _, _, _ = _solve_chernoff_prepared(
        law, phi_u, phi_q, float(d_q), float(d_u), warm_start=warm_start, maxiter=maxiter
    )
    return val, lam


def _primal_upper_certificate(
    law: _PreparedLaw,
    phi_u: Array,
    phi_q: Array,
    d_q: float,
    d_u: float,
    lam: Array,
) -> Tuple[float, float, bool]:
    """Construct a primal feasible coupling R << P to upper-bound J(P; a, b).

    Starts from the tilted law R(lam).  If tiny dual solver residuals cause
    E_R[phi_q] < d_q or E_R[phi_u] < d_u, re-solves with slightly tightened
    targets (d_q + tau, d_u + tau) to obtain a strictly feasible R << P.

    Returns ``(kl_upper, max_violation, strictly_feasible)``.
    """
    def _kl_and_violation(l0: float, l1: float) -> Tuple[float, float]:
        if law.is_dense:
            z = law.log_p + l0 * phi_q[None, :] + l1 * phi_u[:, None]
            z_max = float(z.max())
            w = np.exp(z - z_max)
            s = float(w.sum())
            log_norm = z_max + math.log(s)
            r = w * (1.0 / s)
            eq = float(np.dot(r.sum(axis=0), phi_q))
            eu = float(np.dot(r.sum(axis=1), phi_u))
            kl = float(np.sum(r * (z - log_norm - law.log_p)))
        else:
            fu = phi_u[law.ui]
            fq = phi_q[law.qi]
            z = law.log_p_nz + l0 * fq + l1 * fu
            z_max = float(z.max())
            w = np.exp(z - z_max)
            s = float(w.sum())
            log_norm = z_max + math.log(s)
            r_nz = w * (1.0 / s)
            eq = float(np.dot(r_nz, fq))
            eu = float(np.dot(r_nz, fu))
            kl = float(np.dot(r_nz, z - log_norm - law.log_p_nz))
        viol = max(0.0, d_q - eq, d_u - eu)
        return max(0.0, kl), viol

    kl, viol = _kl_and_violation(float(lam[0]), float(lam[1]))
    if viol == 0.0:
        return kl, 0.0, True

    # Tighten targets slightly so the primal coupling is strictly feasible.
    best_kl, best_viol = kl, viol
    cur_lam = lam.copy()
    for tau in (1e-11, 1e-9, 1e-7, 1e-5):
        _, cur_lam, _, _, _, _ = _solve_chernoff_prepared(
            law, phi_u, phi_q, d_q + tau, d_u + tau, warm_start=cur_lam, maxiter=40, gtol=1e-12
        )
        t_kl, t_viol = _kl_and_violation(float(cur_lam[0]), float(cur_lam[1]))
        if t_viol == 0.0:
            return t_kl, 0.0, True
        if t_viol < best_viol:
            best_kl, best_viol = t_kl, t_viol
    return best_kl, best_viol, False


@dataclass
class SolverOptions:
    weight_q: float = 0.5
    weight_u: float = 0.5
    separation_margin: float = 1e-4
    max_theta: float = 6.0
    initial_step: float = 0.5
    min_step: float = 2e-3
    max_outer: int = 80
    restarts: int = 4
    rate_maxiter: int = 60
    seed: int = 0


class PracticalPDPSolver:
    """Optimize marginal exponential tilts for finite close/far scenario families."""

    def __init__(
        self,
        close: Sequence[Array],
        far: Sequence[Array],
        options: SolverOptions | None = None,
    ) -> None:
        if len(close) == 0 or len(far) == 0:
            raise ValueError("close and far scenario lists must be nonempty")
        self._close_laws = [_PreparedLaw(x) for x in close]
        self._far_laws = [_PreparedLaw(x) for x in far]
        self.close = [law.p for law in self._close_laws]
        self.far = [law.p for law in self._far_laws]

        self.p_u, self.p_q = _marginals(self.close[0])
        if np.any(self.p_u <= 0.0) or np.any(self.p_q <= 0.0):
            raise ValueError("common marginals P_U and P_Q must have full support (drop zero-mass symbols first)")
        self._log_p_u = np.log(self.p_u)
        self._log_p_q = np.log(self.p_q)

        shape = self.close[0].shape
        if any(x.shape != shape for x in self.close + self.far):
            raise ValueError("all scenarios must have the same shape")
        for x in self.close + self.far:
            pu, pq = _marginals(x)
            if np.max(np.abs(pu - self.p_u)) > 1e-8 or np.max(np.abs(pq - self.p_q)) > 1e-8:
                raise ValueError("scenario families must have common marginals (use balance_joint to align them)")

        self.options = options or SolverOptions()
        if self.options.weight_q < 0.0 or self.options.weight_u < 0.0 or (self.options.weight_q + self.options.weight_u) <= 0.0:
            raise ValueError("weight_q and weight_u must be nonnegative with positive sum")
        self.rng = np.random.default_rng(self.options.seed)

        # Detect exact product far laws P_U x P_Q where J(P) = d_q + d_u in O(1).
        prod = np.outer(self.p_u, self.p_q)
        self._far_is_product = [
            bool(np.max(np.abs(law.p - prod)) <= 1e-13) for law in self._far_laws
        ]

        # Warm-start cache for inner 2D Newton solves.
        self._warm_close = [np.zeros(2, dtype=float) for _ in self._close_laws]
        self._warm_far = [np.zeros(2, dtype=float) for _ in self._far_laws]

    @property
    def dimension(self) -> int:
        return self.p_u.size + self.p_q.size

    def _center_theta(self, theta: Array) -> Array:
        """Remove gauge invariance by centering theta_U and theta_Q."""
        m = self.p_u.size
        t = np.asarray(theta, dtype=float).copy()
        t[:m] -= float(np.mean(t[:m]))
        t[m:] -= float(np.mean(t[m:]))
        return np.clip(t, -self.options.max_theta, self.options.max_theta)

    def _reset_warm_starts(self) -> None:
        for arr in self._warm_close:
            arr[:] = 0.0
        for arr in self._warm_far:
            arr[:] = 0.0

    def _evaluate_core(self, theta: Array, use_warm: bool = True, smooth_beta: float = 0.0) -> Dict[str, object]:
        m = self.p_u.size
        n = self.p_q.size
        theta_u = np.asarray(theta[:m], dtype=float)
        theta_q = np.asarray(theta[m : m + n], dtype=float)
        t_u, log_b, d_u = _softmax_tilt(self.p_u, self._log_p_u, theta_u)
        t_q, log_a, d_q = _softmax_tilt(self.p_q, self._log_p_q, theta_q)

        close_rates = np.empty(len(self._close_laws), dtype=float)
        far_rates = np.empty(len(self._far_laws), dtype=float)
        close_lam: List[Array] = []
        far_lam: List[Array] = []
        close_ru: List[Array] = []
        close_rq: List[Array] = []
        far_ru: List[Array] = []
        far_rq: List[Array] = []

        for idx, law in enumerate(self._close_laws):
            ws = self._warm_close[idx] if use_warm else None
            rate, lam, r_u, r_q, _, _ = _solve_chernoff_prepared(
                law, log_b, log_a, d_q, d_u, warm_start=ws, maxiter=self.options.rate_maxiter
            )
            if use_warm:
                self._warm_close[idx] = lam
            close_rates[idx] = rate
            close_lam.append(lam)
            close_ru.append(r_u)
            close_rq.append(r_q)

        for idx, law in enumerate(self._far_laws):
            if self._far_is_product[idx]:
                # Exact Corollary 2 identity: J(P_U x P_Q; a, b) = d_q + d_u with lam = (1, 1).
                far_rates[idx] = d_q + d_u
                far_lam.append(np.ones(2, dtype=float))
                far_ru.append(t_u)
                far_rq.append(t_q)
                continue
            ws = self._warm_far[idx] if use_warm else None
            rate, lam, r_u, r_q, _, _ = _solve_chernoff_prepared(
                law, log_b, log_a, d_q, d_u, warm_start=ws, maxiter=self.options.rate_maxiter
            )
            if use_warm:
                self._warm_far[idx] = lam
            far_rates[idx] = rate
            far_lam.append(lam)
            far_ru.append(r_u)
            far_rq.append(r_q)

        if smooth_beta > 0.0 and (close_rates.size > 1 or far_rates.size > 1):
            c_max = float(np.max(close_rates))
            cw = np.exp(smooth_beta * (close_rates - c_max))
            cw_sum = float(cw.sum())
            j_c = c_max + math.log(cw_sum) / smooth_beta
            close_weights = cw / cw_sum

            f_min = float(np.min(far_rates))
            fw = np.exp(-smooth_beta * (far_rates - f_min))
            fw_sum = float(fw.sum())
            j_f = f_min - math.log(fw_sum) / smooth_beta
            far_weights = fw / fw_sum
        else:
            c_idx = int(np.argmax(close_rates))
            f_idx = int(np.argmin(far_rates))
            j_c = float(close_rates[c_idx])
            j_f = float(far_rates[f_idx])
            close_weights = np.zeros(close_rates.size, dtype=float)
            close_weights[c_idx] = 1.0
            far_weights = np.zeros(far_rates.size, dtype=float)
            far_weights[f_idx] = 1.0

        delta = j_f - d_q
        separation = j_f - j_c
        margin = self.options.separation_margin
        feasible = (delta > margin) and (separation > margin)
        if not feasible:
            v_delta = max(0.0, margin - delta)
            v_sep = max(0.0, margin - separation)
            objective = 1e6 + 1e4 * (v_delta + v_sep + v_delta * v_delta + v_sep * v_sep)
            rho_q = float("inf")
            rho_u = float("inf")
        else:
            # Data processing guarantees J_close >= max(d_q, d_u); clamp tiny
            # floating-point noise at the rho_q = 0 or rho_u = 0 endpoints.
            rho_q = max(0.0, (j_c - d_q) / delta)
            rho_u = max(0.0, (j_c - d_u) / delta)
            objective = self.options.weight_q * rho_q + self.options.weight_u * rho_u

        return {
            "objective": float(objective),
            "feasible": bool(feasible),
            "rho_q": float(rho_q),
            "rho_u": float(rho_u),
            "J_close": float(j_c),
            "J_far": float(j_f),
            "d_q": float(d_q),
            "d_u": float(d_u),
            "separation": float(separation),
            "delta": float(delta),
            "T_U": t_u,
            "T_Q": t_q,
            "close_rates": close_rates,
            "far_rates": far_rates,
            "close_lambda": close_lam,
            "far_lambda": far_lam,
            "_log_b": log_b,
            "_log_a": log_a,
            "_close_ru": close_ru,
            "_close_rq": close_rq,
            "_far_ru": far_ru,
            "_far_rq": far_rq,
            "_close_weights": close_weights,
            "_far_weights": far_weights,
        }

    def evaluate(self, theta: Array) -> Dict[str, object]:
        """Evaluate the exact PDP objective at ``theta`` (cold-started for reproducibility)."""
        raw = self._evaluate_core(theta, use_warm=False, smooth_beta=0.0)
        return {k: v for k, v in raw.items() if not k.startswith("_")}

    def _compute_gradient_from_core(self, raw: Dict[str, object]) -> Array:
        m = self.p_u.size
        n = self.p_q.size
        t_u = np.asarray(raw["T_U"], dtype=float)
        t_q = np.asarray(raw["T_Q"], dtype=float)
        d_u = float(raw["d_u"])
        d_q = float(raw["d_q"])
        log_b = np.asarray(raw["_log_b"], dtype=float)
        log_a = np.asarray(raw["_log_a"], dtype=float)
        grad_du = t_u * (log_b - d_u)
        grad_dq = t_q * (log_a - d_q)
        grad_dq_full = np.concatenate([np.zeros(m), grad_dq])
        grad_du_full = np.concatenate([grad_du, np.zeros(n)])

        close_weights = np.asarray(raw["_close_weights"], dtype=float)
        far_weights = np.asarray(raw["_far_weights"], dtype=float)
        close_lam = raw["close_lambda"]
        far_lam = raw["far_lambda"]
        close_ru = raw["_close_ru"]
        close_rq = raw["_close_rq"]
        far_ru = raw["_far_ru"]
        far_rq = raw["_far_rq"]

        grad_jc = np.zeros(m + n, dtype=float)
        for idx, w in enumerate(close_weights):
            if w <= 0.0:
                continue
            lam = close_lam[idx]
            grad_jc[:m] += w * lam[1] * (grad_du - close_ru[idx] + t_u)
            grad_jc[m:] += w * lam[0] * (grad_dq - close_rq[idx] + t_q)

        grad_jf = np.zeros(m + n, dtype=float)
        for idx, w in enumerate(far_weights):
            if w <= 0.0:
                continue
            lam = far_lam[idx]
            grad_jf[:m] += w * lam[1] * (grad_du - far_ru[idx] + t_u)
            grad_jf[m:] += w * lam[0] * (grad_dq - far_rq[idx] + t_q)

        grad_delta = grad_jf - grad_dq_full
        if not bool(raw["feasible"]):
            margin = self.options.separation_margin
            v_delta = max(0.0, margin - float(raw["delta"]))
            v_sep = max(0.0, margin - float(raw["separation"]))
            grad = np.zeros(m + n, dtype=float)
            if v_delta > 0.0:
                grad -= 1e4 * (1.0 + 2.0 * v_delta) * grad_delta
            if v_sep > 0.0:
                grad -= 1e4 * (1.0 + 2.0 * v_sep) * (grad_jf - grad_jc)
            return grad

        weight_q = self.options.weight_q
        weight_u = self.options.weight_u
        delta = float(raw["delta"])
        j_c = float(raw["J_close"])
        raw_rq = (j_c - d_q) / delta
        raw_ru = (j_c - d_u) / delta
        wq_eff = weight_q if raw_rq > 0.0 else 0.0
        wu_eff = weight_u if raw_ru > 0.0 else 0.0
        numerator = wq_eff * (j_c - d_q) + wu_eff * (j_c - d_u)
        grad_numerator = (wq_eff + wu_eff) * grad_jc - wq_eff * grad_dq_full - wu_eff * grad_du_full
        return (grad_numerator * delta - numerator * grad_delta) / (delta * delta)

    def evaluate_with_gradient(self, theta: Array) -> Dict[str, object]:
        """Evaluate the exact objective and its envelope gradient at ``theta``."""
        raw = self._evaluate_core(theta, use_warm=False, smooth_beta=0.0)
        grad = self._compute_gradient_from_core(raw)
        out = {k: v for k, v in raw.items() if not k.startswith("_")}
        out["gradient"] = grad
        return out

    def certify(self, theta: Array) -> Dict[str, object]:
        """Compute two-sided primal-dual certified bounds for the tilt ``theta``.

        * Every close law is upper-bounded by D(R || P) for a strictly feasible
          primal coupling R << P satisfying E_R[log a] >= d_q, E_R[log b] >= d_u.
        * Every far law is lower-bounded by its exact Chernoff dual value.

        When ``certified`` is True, ``(certified_rho_q, certified_rho_u)`` are
        guaranteed upper bounds on the true PDP exponents of ``(T_U, T_Q)``.
        """
        ev = self.evaluate(theta)
        m = self.p_u.size
        t_u = np.asarray(ev["T_U"], dtype=float)
        t_q = np.asarray(ev["T_Q"], dtype=float)
        log_b = np.log(t_u) - self._log_p_u
        log_a = np.log(t_q) - self._log_p_q
        d_q = float(ev["d_q"])
        d_u = float(ev["d_u"])

        close_upper = []
        max_viol = 0.0
        all_strict = True
        for idx, law in enumerate(self._close_laws):
            kl_up, viol, strict = _primal_upper_certificate(
                law, log_b, log_a, d_q, d_u, np.asarray(ev["close_lambda"][idx], dtype=float)
            )
            close_upper.append(kl_up)
            max_viol = max(max_viol, viol)
            all_strict = all_strict and strict

        j_c_upper = max(close_upper)
        j_f_lower = float(ev["J_far"])
        delta_lower = j_f_lower - d_q
        sep_lower = j_f_lower - j_c_upper
        certified = all_strict and (delta_lower > 0.0) and (sep_lower > 0.0)
        if certified:
            cert_rq = max(0.0, (j_c_upper - d_q) / delta_lower)
            cert_ru = max(0.0, (j_c_upper - d_u) / delta_lower)
            cert_obj = self.options.weight_q * cert_rq + self.options.weight_u * cert_ru
        else:
            cert_rq = cert_ru = cert_obj = float("inf")

        return {
            "certified": bool(certified),
            "J_close_upper": float(j_c_upper),
            "J_far_lower": float(j_f_lower),
            "primal_dual_gap": float(max(0.0, j_c_upper - float(ev["J_close"]))),
            "max_feasibility_violation": float(max_viol),
            "certified_rho_q": float(cert_rq),
            "certified_rho_u": float(cert_ru),
            "certified_objective": float(cert_obj),
        }

    def _spectral_starts(self) -> List[Array]:
        """Generate true HGR/SVD and contrastive (close - far) spectral starts."""
        m, n = self.p_u.size, self.p_q.size
        inv_sqrt = 1.0 / np.sqrt(np.outer(self.p_u, self.p_q))
        prod = np.outer(self.p_u, self.p_q)
        p_close_mean = np.mean(self.close, axis=0)
        p_far_mean = np.mean(self.far, axis=0)

        matrices = [
            (p_close_mean - p_far_mean) * inv_sqrt,  # contrastive close vs. far
            (p_close_mean - prod) * inv_sqrt,        # centered HGR of mean close law
        ]
        # Asymmetric ratio hint when weight_q != weight_u.
        ratio_u = 1.0
        ratio_q = 1.0
        if self.options.weight_q > 3.0 * self.options.weight_u:
            ratio_q = 1.6
            ratio_u = 0.6
        elif self.options.weight_u > 3.0 * self.options.weight_q:
            ratio_u = 1.6
            ratio_q = 0.6

        starts: List[Array] = []
        for mat in matrices:
            try:
                u, s, vh = np.linalg.svd(mat, full_matrices=False)
            except np.linalg.LinAlgError:
                continue
            if s.size == 0 or s[0] <= 1e-12:
                continue
            # Convert singular vectors of the whitened operator back to functions on U, Q.
            fu = u[:, 0] / np.sqrt(self.p_u)
            fq = vh[0, :] / np.sqrt(self.p_q)
            fu = fu - float(np.mean(fu))
            fq = fq - float(np.mean(fq))
            norm_u = float(np.max(np.abs(fu)))
            norm_q = float(np.max(np.abs(fq)))
            if norm_u <= 1e-12 or norm_q <= 1e-12:
                continue
            fu /= norm_u
            fq /= norm_q
            for scale in (0.6, 1.8):
                for sign in (1.0, -1.0):
                    starts.append(self._center_theta(np.concatenate([
                        sign * scale * ratio_u * fu,
                        sign * scale * ratio_q * fq,
                    ])))
        return starts

    def _initial_points(self) -> List[Array]:
        m, n = self.p_u.size, self.p_q.size
        starts = self._spectral_starts()
        for _ in range(max(1, self.options.restarts)):
            starts.append(self._center_theta(self.rng.normal(scale=0.8, size=m + n)))
        return starts

    def _make_feasible_start(self, theta0: Array) -> Tuple[Array, Dict[str, object]]:
        """Try mild rescalings if a spectral/random start has tiny delta/separation."""
        best_theta = self._center_theta(theta0)
        best_eval = self._evaluate_core(best_theta, use_warm=False)
        if bool(best_eval["feasible"]):
            return best_theta, best_eval
        for factor in (2.0, 4.0, 0.5):
            cand_theta = self._center_theta(best_theta * factor)
            cand_eval = self._evaluate_core(cand_theta, use_warm=False)
            if bool(cand_eval["feasible"]):
                return cand_theta, cand_eval
            if float(cand_eval["objective"]) < float(best_eval["objective"]):
                best_theta, best_eval = cand_theta, cand_eval
        return best_theta, best_eval

    def _solve_pattern(self) -> Dict[str, object]:
        best: Dict[str, object] | None = None
        start_time = perf_counter()
        for theta0 in self._initial_points():
            theta = self._center_theta(theta0)
            self._reset_warm_starts()
            current = self._evaluate_core(theta, use_warm=True)
            step = self.options.initial_step
            for _ in range(self.options.max_outer):
                improved = False
                order = self.rng.permutation(theta.size)
                for j in order:
                    candidate_best = current
                    candidate_theta = theta
                    for direction in (-1.0, 1.0):
                        trial = theta.copy()
                        trial[j] = np.clip(trial[j] + direction * step, -self.options.max_theta, self.options.max_theta)
                        trial_eval = self._evaluate_core(trial, use_warm=True)
                        if float(trial_eval["objective"]) < float(candidate_best["objective"]):
                            candidate_best = trial_eval
                            candidate_theta = trial
                    if candidate_best is not current:
                        theta, current = candidate_theta, candidate_best
                        improved = True
                if not improved:
                    step *= 0.5
                    if step < self.options.min_step:
                        break
            exact = self.evaluate(self._center_theta(theta))
            exact["theta"] = self._center_theta(theta)
            if best is None or float(exact["objective"]) < float(best["objective"]):
                best = exact
        assert best is not None
        best = dict(best)
        best["runtime_seconds"] = perf_counter() - start_time
        best["optimizer"] = "pattern"
        return best

    def _pattern_polish(self, theta: Array, current: Dict[str, object], max_outer: int) -> Dict[str, object]:
        """Short coordinate polish to refine non-smooth kinks after L-BFGS-B."""
        theta = self._center_theta(theta)
        self._reset_warm_starts()
        cur = self._evaluate_core(theta, use_warm=True)
        step = min(self.options.initial_step, 0.15)
        for _ in range(max_outer):
            start_obj = float(cur["objective"])
            improved = False
            for j in self.rng.permutation(theta.size):
                candidate_best = cur
                candidate_theta = theta
                for direction in (-1.0, 1.0):
                    trial = theta.copy()
                    trial[j] = np.clip(trial[j] + direction * step, -self.options.max_theta, self.options.max_theta)
                    trial_eval = self._evaluate_core(trial, use_warm=True)
                    if float(trial_eval["objective"]) < float(candidate_best["objective"]):
                        candidate_best = trial_eval
                        candidate_theta = trial
                if candidate_best is not cur:
                    theta, cur = candidate_theta, candidate_best
                    improved = True
            if not improved or (start_obj - float(cur["objective"])) < 1e-7:
                step *= 0.5
                if step < self.options.min_step:
                    break
        theta = self._center_theta(theta)
        exact = self.evaluate(theta)
        exact["theta"] = theta
        return exact

    def _run_lbfgs(self, theta0: Array, maxiter: int, smooth_beta: float = 0.0) -> Tuple[Array, Dict[str, object]]:
        self._reset_warm_starts()
        best_feas_theta: Array | None = None
        best_feas_obj = float("inf")

        def obj_grad(x: Array) -> Tuple[float, Array]:
            nonlocal best_feas_theta, best_feas_obj
            raw = self._evaluate_core(x, use_warm=True, smooth_beta=smooth_beta)
            grad = self._compute_gradient_from_core(raw)
            obj = float(raw["objective"])
            if smooth_beta == 0.0 and bool(raw["feasible"]) and obj < best_feas_obj:
                best_feas_obj = obj
                best_feas_theta = np.asarray(x, dtype=float).copy()
            return obj, grad

        bounds = [(-self.options.max_theta, self.options.max_theta)] * theta0.size
        res = minimize(
            obj_grad,
            theta0,
            jac=True,
            bounds=bounds,
            method="L-BFGS-B",
            options={"maxiter": maxiter, "ftol": 1e-11, "gtol": 1e-8, "maxls": 20},
        )
        cand_theta = self._center_theta(res.x)
        cand_eval = self.evaluate(cand_theta)
        if best_feas_theta is not None:
            tracked_theta = self._center_theta(best_feas_theta)
            tracked_eval = self.evaluate(tracked_theta)
            if float(tracked_eval["objective"]) < float(cand_eval["objective"]):
                return tracked_theta, tracked_eval
        return cand_theta, cand_eval

    def solve_fast(self) -> Dict[str, object]:
        """Solve with multi-start L-BFGS-B from spectral/random starts + polish.

        For multi-scenario families where two scenarios tie near the optimum,
        performs a short smooth-envelope homotopy refinement before exact
        polishing.  Falls back to derivative-free pattern search if no gradient
        start yields a feasible tilt.
        """
        start_time = perf_counter()
        raw_starts = self._initial_points()

        # Screen starts and keep the best feasible starts (plus top infeasible
        # fallback if none are initially feasible).
        scored: List[Tuple[float, bool, Array]] = []
        for s in raw_starts:
            th, ev = self._make_feasible_start(s)
            scored.append((float(ev["objective"]), bool(ev["feasible"]), th))
        scored.sort(key=lambda item: (not item[1], item[0]))

        # Run L-BFGS-B from up to max(4, restarts) top diverse starts.
        n_lbfgs = min(len(scored), max(4, self.options.restarts + 1))
        best: Dict[str, object] | None = None
        used_gradient = False

        for _, is_feas, theta0 in scored[:n_lbfgs]:
            cand_theta, cand_eval = self._run_lbfgs(theta0, maxiter=self.options.max_outer, smooth_beta=0.0)
            cand_eval["theta"] = cand_theta
            if bool(cand_eval["feasible"]):
                used_gradient = True
                if best is None or float(cand_eval["objective"]) < float(best["objective"]):
                    best = cand_eval

        if best is None or not bool(best["feasible"]):
            best = self._solve_pattern()
        else:
            # If multiple close or far scenarios nearly tie, run a short
            # smooth-envelope homotopy pass to navigate the minimax kink.
            best_theta = np.asarray(best["theta"], dtype=float)
            c_rates = np.asarray(best["close_rates"], dtype=float)
            f_rates = np.asarray(best["far_rates"], dtype=float)
            near_tie = (
                (c_rates.size > 1 and float(np.sort(c_rates)[-1] - np.sort(c_rates)[-2]) < 5e-3)
                or (f_rates.size > 1 and float(np.sort(f_rates)[1] - np.sort(f_rates)[0]) < 5e-3)
            )
            if near_tie:
                cur_theta = best_theta
                for beta in (150.0, 1500.0):
                    cur_theta, _ = self._run_lbfgs(cur_theta, maxiter=max(10, self.options.max_outer // 3), smooth_beta=beta)
                cur_theta, refined = self._run_lbfgs(cur_theta, maxiter=max(10, self.options.max_outer // 2), smooth_beta=0.0)
                refined["theta"] = cur_theta
                if bool(refined["feasible"]) and float(refined["objective"]) < float(best["objective"]):
                    best = refined

            # Only run coordinate polish if L-BFGS-B did not reach a smooth
            # stationary point (e.g. near a scenario tie or box boundary).
            best_theta = np.asarray(best["theta"], dtype=float)
            g_check = self.evaluate_with_gradient(best_theta)
            grad = np.asarray(g_check["gradient"], dtype=float)
            proj_grad = np.where(
                ((best_theta <= -self.options.max_theta + 1e-9) & (grad > 0.0))
                | ((best_theta >= self.options.max_theta - 1e-9) & (grad < 0.0)),
                0.0,
                grad,
            )
            if near_tie or float(np.max(np.abs(proj_grad))) > 1e-4:
                polished = self._pattern_polish(
                    best_theta,
                    best,
                    max_outer=max(3, min(8, self.options.max_outer // 4)),
                )
                if bool(polished["feasible"]) and float(polished["objective"]) < float(best["objective"]):
                    best = polished

        best = dict(best)
        cert = self.certify(np.asarray(best["theta"], dtype=float))
        best.update(cert)
        best["runtime_seconds"] = perf_counter() - start_time
        best["optimizer"] = "gradient" if used_gradient else "pattern"
        return best

    def solve(self) -> Dict[str, object]:
        """Solve using the fast gradient method with a robust fallback."""
        return self.solve_fast()


class DataDependentPDPSolver:
    """Multi-bucket independent-far filter designer for KL-ball peeling leaves.

    At a pseudo-random leaf of the binary KL-ball-or-filter peeling tree
    (Theorem 6), coordinates are partitioned into buckets ``k = 0, ..., K - 1``
    with weights ``pi_k > 0`` and local close laws ``P_k`` whose far points are
    locally independent (``P_{k,U} x P_{k,Q}``).  This solver:

    1. Solves each non-degenerate bucket's independent-far tilt problem (using
       the exact ``J_far = d_q + d_u`` shortcut and primal-dual certification).
    2. Traces the lower convex hull of ``union_k A(P_k)`` to construct optimal
       1-bucket or 2-bucket AND-filtered convex combinations for any target
       trade-off (linear weight, balanced ``rho_q = rho_u``, or bounded space).
    """

    def __init__(
        self,
        bucket_close_laws: Sequence[Array],
        bucket_weights: Sequence[float] | None = None,
        options: SolverOptions | None = None,
        min_entropy: float = 1e-8,
    ) -> None:
        if len(bucket_close_laws) == 0:
            raise ValueError("bucket_close_laws must be nonempty")
        self.bucket_close_laws = [_normalize_table(p) for p in bucket_close_laws]
        if bucket_weights is None:
            self.bucket_weights = np.full(len(self.bucket_close_laws), 1.0 / len(self.bucket_close_laws))
        else:
            w = np.asarray(bucket_weights, dtype=float)
            if w.size != len(self.bucket_close_laws) or np.any(w < 0.0) or float(w.sum()) <= 0.0:
                raise ValueError("bucket_weights must be nonnegative with positive sum")
            self.bucket_weights = w / float(w.sum())
        self.options = options or SolverOptions()
        self.min_entropy = float(min_entropy)
        self.active_buckets: List[int] = []
        for idx, p in enumerate(self.bucket_close_laws):
            if self.bucket_weights[idx] <= 0.0:
                continue
            pu, pq = _marginals(p)
            h_u = -float(np.sum(pu[pu > 0.0] * np.log(pu[pu > 0.0])))
            h_q = -float(np.sum(pq[pq > 0.0] * np.log(pq[pq > 0.0])))
            # Skip Dirac/degenerate atoms (e.g. shared all-1 or all-0 cores).
            if h_u > self.min_entropy and h_q > self.min_entropy:
                self.active_buckets.append(idx)

    def _solve_single_bucket(self, bucket_idx: int, weight_q: float, weight_u: float) -> Dict[str, object] | None:
        p = self.bucket_close_laws[bucket_idx]
        pu, pq = _marginals(p)
        # Restrict to positive-marginal support so zero-mass symbols never break tilts.
        u_mask = pu > 0.0
        q_mask = pq > 0.0
        p_sub = p[np.ix_(u_mask, q_mask)]
        pu_sub, pq_sub = _marginals(p_sub)
        prod_sub = np.outer(pu_sub, pq_sub)
        if float(np.max(np.abs(p_sub - prod_sub))) <= 1e-12:
            return None

        opts = SolverOptions(
            weight_q=weight_q,
            weight_u=weight_u,
            separation_margin=self.options.separation_margin,
            max_theta=self.options.max_theta,
            initial_step=self.options.initial_step,
            min_step=self.options.min_step,
            max_outer=self.options.max_outer,
            restarts=self.options.restarts,
            rate_maxiter=self.options.rate_maxiter,
            seed=self.options.seed + 31 * bucket_idx,
        )
        res = PracticalPDPSolver([p_sub], [prod_sub], opts).solve()
        if not bool(res["feasible"]):
            return None

        # Lift tilts back to full alphabet size (0 on zero-mass symbols).
        t_u_full = np.zeros(p.shape[0], dtype=float)
        t_q_full = np.zeros(p.shape[1], dtype=float)
        t_u_full[u_mask] = np.asarray(res["T_U"], dtype=float)
        t_q_full[q_mask] = np.asarray(res["T_Q"], dtype=float)
        log_b_full = np.zeros(p.shape[0], dtype=float)
        log_a_full = np.zeros(p.shape[1], dtype=float)
        log_b_full[u_mask] = np.log(np.asarray(res["T_U"], dtype=float) / pu_sub)
        log_a_full[q_mask] = np.log(np.asarray(res["T_Q"], dtype=float) / pq_sub)
        res["bucket_index"] = bucket_idx
        res["T_U_full"] = t_u_full
        res["T_Q_full"] = t_q_full
        res["log_b_full"] = log_b_full
        res["log_a_full"] = log_a_full
        return res

    def solve(self) -> Dict[str, object]:
        """Minimize ``weight_q * rho_q + weight_u * rho_u`` over all active buckets."""
        start_time = perf_counter()
        best: Dict[str, object] | None = None
        for idx in self.active_buckets:
            cand = self._solve_single_bucket(idx, self.options.weight_q, self.options.weight_u)
            if cand is not None and (best is None or float(cand["objective"]) < float(best["objective"])):
                best = cand
        if best is None:
            return {
                "feasible": False,
                "certified": False,
                "objective": float("inf"),
                "rho_q": float("inf"),
                "rho_u": float("inf"),
                "runtime_seconds": perf_counter() - start_time,
            }
        best = dict(best)
        best["runtime_seconds"] = perf_counter() - start_time
        return best

    def solve_two_bucket_balanced(
        self,
        weight_grid: Sequence[float] = (0.02, 0.1, 0.25, 0.5, 0.75, 0.9, 0.98),
    ) -> Dict[str, object]:
        """Find the best 1- or 2-bucket AND-filter minimizing ``max(rho_q, rho_u)``.

        Sweeps linear trade-off weights across all active buckets and computes
        the exact optimal convex combination of at most two bucket tilts, along
        with the block-length fraction ``lambda_block`` for AND-filtering
        ``ell_1 = floor(lambda_block * ell)`` coordinates from bucket ``k1`` and
        ``ell_2 = ell - ell_1`` from bucket ``k2`` (Section 8, Theorem 6).
        """
        start_time = perf_counter()
        candidates: List[Dict[str, object]] = []
        for idx in self.active_buckets:
            for wq in weight_grid:
                cand = self._solve_single_bucket(idx, float(wq), 1.0 - float(wq))
                if cand is not None and bool(cand["feasible"]):
                    candidates.append(cand)

        if not candidates:
            return {
                "feasible": False,
                "certified": False,
                "balanced_rho": float("inf"),
                "rho_q": float("inf"),
                "rho_u": float("inf"),
                "runtime_seconds": perf_counter() - start_time,
            }

        # Best single-bucket balanced point.
        best_single = min(candidates, key=lambda c: max(float(c["rho_q"]), float(c["rho_u"])))
        best_val = max(float(best_single["rho_q"]), float(best_single["rho_u"]))
        best_pair: Tuple[Dict[str, object], Dict[str, object], float] = (best_single, best_single, 1.0)

        # Check all pairs (c1, c2) crossing the diagonal rho_q = rho_u for exact
        # 2-bucket convexification: alpha * p1 + (1 - alpha) * p2 on diagonal.
        for i in range(len(candidates)):
            c1 = candidates[i]
            rq1, ru1 = float(c1["rho_q"]), float(c1["rho_u"])
            for j in range(i + 1, len(candidates)):
                c2 = candidates[j]
                rq2, ru2 = float(c2["rho_q"]), float(c2["rho_u"])
                diff1 = rq1 - ru1
                diff2 = rq2 - ru2
                if diff1 * diff2 < 0.0:
                    alpha = -diff2 / (diff1 - diff2)
                    val = alpha * rq1 + (1.0 - alpha) * rq2
                    if val < best_val:
                        best_val = val
                        best_pair = (c1, c2, alpha)

        c1, c2, alpha = best_pair
        du1 = max(1e-12, float(c1["d_u"]))
        du2 = max(1e-12, float(c2["d_u"]))
        if alpha >= 1.0 - 1e-9:
            alpha = 1.0
            lam_block = 1.0
            c2 = c1
        elif alpha <= 1e-9:
            alpha = 1.0
            lam_block = 1.0
            c1 = c2
        else:
            lam_block = (alpha / du1) / (alpha / du1 + (1.0 - alpha) / du2)

        rq = alpha * float(c1["rho_q"]) + (1.0 - alpha) * float(c2["rho_q"])
        ru = alpha * float(c1["rho_u"]) + (1.0 - alpha) * float(c2["rho_u"])
        cert = bool(c1["certified"]) and bool(c2["certified"])
        cert_rq = alpha * float(c1["certified_rho_q"]) + (1.0 - alpha) * float(c2["certified_rho_q"]) if cert else float("inf")
        cert_ru = alpha * float(c1["certified_rho_u"]) + (1.0 - alpha) * float(c2["certified_rho_u"]) if cert else float("inf")

        return {
            "feasible": True,
            "certified": cert,
            "balanced_rho": float(max(rq, ru)),
            "single_bucket_balanced_rho": float(max(float(best_single["rho_q"]), float(best_single["rho_u"]))),
            "rho_q": float(rq),
            "rho_u": float(ru),
            "certified_rho_q": float(cert_rq),
            "certified_rho_u": float(cert_ru),
            "alpha": float(alpha),
            "lambda_block": float(lam_block),
            "bucket_1": int(c1["bucket_index"]),
            "bucket_2": int(c2["bucket_index"]),
            "tilt_1": c1,
            "tilt_2": c2,
            "runtime_seconds": perf_counter() - start_time,
        }


def make_binary_correlation(correlation: float) -> Array:
    """Uniform binary law with E[(-1)^U (-1)^Q] = correlation."""
    if not np.isfinite(correlation) or correlation < -1.0 or correlation > 1.0:
        raise ValueError("correlation must lie in [-1, 1]")
    same = (1.0 + correlation) / 4.0
    diff = (1.0 - correlation) / 4.0
    return np.array([[same, diff], [diff, same]], dtype=float)


def _bivariate_gaussian_cell_table(correlation: float, edges: Array, quad_order: int = 32) -> Array:
    """Compute bivariate-Gaussian cell probabilities for a prescribed partition.

    ``edges`` has length ``bins + 1`` with ``edges[0] = -inf`` and ``edges[-1] = +inf``.
    For ``|rho| < 1``, the conditional Gaussian CDF is evaluated with fixed-order
    Gauss--Legendre quadrature. The singular endpoint laws are handled by interval
    intersections under ``Z_2 = +/- Z_1``.
    """
    from scipy.stats import norm

    bins = edges.size - 1
    rho = float(correlation)
    if not np.isfinite(rho) or rho < -1.0 or rho > 1.0:
        raise ValueError("correlation must lie in [-1, 1]")
    u_edges = norm.cdf(edges)
    marg = np.diff(u_edges)
    if abs(rho) == 1.0:
        table = np.zeros((bins, bins), dtype=float)
        for i in range(bins):
            lo_i, hi_i = float(edges[i]), float(edges[i + 1])
            for j in range(bins):
                lo_j, hi_j = float(edges[j]), float(edges[j + 1])
                if rho > 0.0:
                    lo, hi = max(lo_i, lo_j), min(hi_i, hi_j)
                else:
                    lo, hi = max(lo_i, -hi_j), min(hi_i, -lo_j)
                if lo < hi:
                    table[i, j] = float(norm.cdf(hi) - norm.cdf(lo))
        return balance_joint(table, marg, marg, iterations=200, tol=1e-14)
    if abs(rho) < 1e-15:
        return np.outer(marg, marg)

    nodes, weights = np.polynomial.legendre.leggauss(quad_order)
    inv_sigma = 1.0 / math.sqrt(1.0 - rho * rho)
    inner_edges = edges[1:-1]

    table = np.empty((bins, bins), dtype=float)
    for i in range(bins):
        lo, hi = float(u_edges[i]), float(u_edges[i + 1])
        half = 0.5 * (hi - lo)
        mid = 0.5 * (hi + lo)
        u_pts = np.clip(mid + half * nodes, 1e-15, 1.0 - 1e-15)
        x_pts = norm.ppf(u_pts)
        cdfs = norm.cdf((inner_edges[None, :] - rho * x_pts[:, None]) * inv_sigma)
        probs = np.empty((quad_order, bins), dtype=float)
        probs[:, 0] = cdfs[:, 0]
        if bins > 2:
            probs[:, 1:-1] = cdfs[:, 1:] - cdfs[:, :-1]
        probs[:, -1] = 1.0 - cdfs[:, -1]
        table[i, :] = half * (weights @ probs)

    table = np.maximum(0.5 * (table + table.T), 0.0)
    return balance_joint(table, marg, marg, iterations=200, tol=1e-14)


def gaussian_grid(correlation: float, bins: int = 9, radius: float = 3.5) -> Array:
    """Numerically integrated bivariate standard Gaussian discretization.

    Uses ``bins - 1`` interior cutpoints equally spaced on ``[-radius, radius]``
    with open outer tails ``(-inf, e_1]`` and ``[e_{bins-1}, +inf)``.
    All correlations share the same marginals, which are restored to numerical
    precision after quadrature.
    """
    if bins < 2:
        raise ValueError("bins must be at least 2")
    interior = np.linspace(-radius, radius, bins + 1)[1:-1]
    edges = np.concatenate([[-np.inf], interior, [np.inf]])
    return _bivariate_gaussian_cell_table(correlation, edges)


def gaussian_quantile_grid(correlation: float, bins: int = 8) -> Array:
    """Numerically integrated equiprobable quantile-binned Gaussian law."""
    from scipy.stats import norm

    if bins < 2:
        raise ValueError("bins must be at least 2")
    probs = np.linspace(0.0, 1.0, bins + 1)
    edges = np.concatenate([[-np.inf], norm.ppf(probs[1:-1]), [np.inf]])
    return _bivariate_gaussian_cell_table(correlation, edges)
