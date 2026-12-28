"""Far-aware Boyd iteration with Chernoff/DV evaluation.

This module implements a lean pipeline for sweeping the hypercontractive
trade-off frontier:
  * run the far-aware Boyd updates (ratio of messages) to obtain a rank-one
    close-side tilt `T`,
  * extract the filters as the marginals of `T`,
  * evaluate the close/far Chernoff objectives with a tiny 2-D dual ascent,
  * convert the resulting pair into `(rho_q, rho_u)` via Theorem 1, and
  * keep the Pareto envelope over a grid of exponents `(r, s)`.
"""
from __future__ import annotations

import math
from typing import Iterable, Tuple

import numpy as np
import torch
import matplotlib.pyplot as plt
from distributions import max_correlation
from torch.distributions import Dirichlet


def _norm_log_r(w: torch.Tensor, r: float, mu: torch.Tensor, eps: float = 1e-12) -> torch.Tensor:
    """Normalize `w` so that E_mu[exp(r w)] = 1."""
    if r == 0:
        raise ValueError("r must be non-zero for normalization")
    c = torch.log((mu * torch.exp(r * w)).sum() + eps) / r
    return w - c


def _one_block_ratio(
    Pc: torch.Tensor,
    Pf: torch.Tensor,
    w: torch.Tensor,
    r: float,
    mu: torch.Tensor,
    lr: float = 1.0,
    eps: float = 1e-12,
) -> torch.Tensor:
    """One Boyd block update using the close/far ratio of messages."""
    if r <= 1 + 1e-8:
        scores = (Pc @ torch.exp(w) + eps) / (Pf @ torch.exp(w) + eps)
        y = torch.zeros_like(w)
        y[scores.argmax()] = 1.0
        y = y / (mu @ y + eps)
        return torch.log(y + eps)

    msg = torch.log(Pc @ torch.exp(w) + eps) - torch.log(Pf @ torch.exp(w) + eps)
    u = (1 - lr) * w + lr * (msg / (r - 1))
    return _norm_log_r(u, r, mu, eps)


def far_aware_boyd(
    Pc: torch.Tensor,
    Pf: torch.Tensor,
    r: float,
    s: float,
    its: int = 150,
    lr: float = 1.0,
    tol: float = 1e-8,
) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
    """Run the far-aware Boyd loop and return the tilt `T` and its marginals."""
    if Pc.shape != Pf.shape:
        raise ValueError("Pc and Pf must share the same shape")

    PX, PY = Pc.sum(dim=1), Pc.sum(dim=0)
    f = 1e-3 * torch.randn_like(PX)
    g = 1e-3 * torch.randn_like(PY)
    prev_ratio: float | None = None

    for _ in range(its):
        f = _one_block_ratio(Pc, Pf, g, r, PX, lr)
        g = _one_block_ratio(Pc.T, Pf.T, f, s, PY, lr)
        num = (torch.exp(f) @ Pc @ torch.exp(g)).item()
        den = (torch.exp(f) @ Pf @ torch.exp(g)).item()
        ratio = num / max(den, 1e-18)
        if prev_ratio is not None and abs(ratio - prev_ratio) < tol:
            break
        prev_ratio = ratio

    x, y = torch.exp(f), torch.exp(g)
    T_raw = Pc * (x[:, None] * y[None, :])
    T = T_raw / (T_raw.sum() + 1e-18)
    TQ = T.sum(dim=1)
    TU = T.sum(dim=0)
    return T, TQ, TU


def J_dual_ascent(
    P: torch.Tensor,
    a: torch.Tensor,
    b: torch.Tensor,
    d_q: torch.Tensor,
    d_u: torch.Tensor,
    steps: int = 2000,
    eta: float = 0.05,
    eps: float = 1e-12,
) -> float:
    """Evaluate the Chernoff/DV functional via robust 2-D ascent with fallback."""
    loga = torch.log(torch.clamp(a, min=eps))
    logb = torch.log(torch.clamp(b, min=eps))
    logP = torch.log(torch.clamp(P, min=eps))

    lam = torch.zeros(2, dtype=P.dtype, device=P.device)
    # evaluate objective at lambda = 0 upfront (baseline equals KL when budgets vanish)
    logw0 = logP
    logZ0 = torch.logsumexp(logw0.reshape(-1), dim=0)
    base_obj = float(-logZ0)
    best_obj = base_obj
    best_lam = lam.clone()

    for _ in range(steps):
        logw = logP + lam[0] * loga[:, None] + lam[1] * logb[None, :]
        logZ = torch.logsumexp(logw.reshape(-1), dim=0)
        obj = lam[0] * d_q + lam[1] * d_u - logZ
        if torch.isfinite(obj) and obj.item() > best_obj:
            best_obj = obj.item()
            best_lam = lam.clone()

        W = torch.exp(logw - logZ)
        Ex = torch.dot(W.sum(dim=1), loga)
        Ey = torch.dot(W.sum(dim=0), logb)
        grad = torch.stack([d_q - Ex, d_u - Ey])
        if torch.max(torch.abs(grad)).item() < 1e-10:
            break
        lam = torch.clamp(lam + eta * grad, min=0.0)

    if math.isfinite(best_obj):
        return best_obj

    # fallback to coarse grid search if gradient ascent stalled
    grid = torch.linspace(0.0, 32.0, steps=129, dtype=P.dtype, device=P.device)
    for lam_q in grid:
        for lam_u in grid:
            logw = logP + lam_q * loga[:, None] + lam_u * logb[None, :]
            logZ = torch.logsumexp(logw.reshape(-1), dim=0)
            obj = lam_q * d_q + lam_u * d_u - logZ
            if torch.isfinite(obj) and obj.item() > best_obj:
                best_obj = obj.item()
                best_lam = torch.tensor([lam_q.item(), lam_u.item()], dtype=P.dtype, device=P.device)

    if not math.isfinite(best_obj):
        raise RuntimeError("Dual ascent failed to find a finite value")
    return best_obj


def rhos_from_T(
    Pc: torch.Tensor,
    Pf: torch.Tensor,
    T: torch.Tensor,
    eps: float = 1e-18,
) -> Tuple[float, float, float, float] | None:
    """Compute `(rho_q, rho_u)` along with `(d_q, d_u)` for a given tilt `T`."""
    PX, PY = Pc.sum(dim=1), Pc.sum(dim=0)
    TQ = T.sum(dim=1)
    TU = T.sum(dim=0)

    d_q = (TQ * (torch.log(TQ + eps) - torch.log(PX + eps))).sum()
    d_u = (TU * (torch.log(TU + eps) - torch.log(PY + eps))).sum()
    a = TQ / (PX + eps)
    b = TU / (PY + eps)

    try:
        Jc = J_dual_ascent(Pc, a, b, d_q, d_u)
    except RuntimeError:
        Jc = float((T * (torch.log(T + eps) - torch.log(Pc + eps))).sum())
    try:
        Jf = J_dual_ascent(Pf, a, b, d_q, d_u)
    except RuntimeError:
        Jf = float((T * (torch.log(T + eps) - torch.log(Pf + eps))).sum())

    d_q_val = float(d_q)
    d_u_val = float(d_u)
    denom = Jf - d_q_val
    if denom <= 1e-12 or (abs(d_q_val) + abs(d_u_val) < 1e-12):
        return None
    rho_q = np.clip((Jc - d_q_val) / denom, 0.0, 1.0)
    rho_u = np.clip((Jc - d_u_val) / denom, 0.0, 1.0)
    return rho_q, rho_u, d_q_val, d_u_val


def pareto_front(rhos_q: Iterable[float], rhos_u: Iterable[float]) -> Tuple[np.ndarray, np.ndarray]:
    """Return the Pareto-minimal subset of `(rho_q, rho_u)` pairs."""
    pts = sorted(zip(rhos_q, rhos_u))
    env_q: list[float] = []
    env_u: list[float] = []
    best_u = float("inf")
    for rq, ru in pts:
        if ru < best_u - 1e-6:
            if env_q and abs(rq - env_q[-1]) < 1e-3 and abs(ru - env_u[-1]) < 1e-3:
                continue
            env_q.append(rq)
            env_u.append(ru)
            best_u = ru
    if not env_q:
        return np.array([]), np.array([])
    return np.array(env_q), np.array(env_u)


def sweep_frontier(
    Pc: torch.Tensor,
    Pf: torch.Tensor,
    kappas: Iterable[float] | None = None,
    thetas: Iterable[float] | None = None,
    its: int = 150,
    lr: float = 1.0,
) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Sweep a grid of `(r, s)` exponents and collect the frontier."""
    if kappas is None:
        kappas = np.logspace(-2, 1, 12)
    if thetas is None:
        thetas = np.linspace(0.0, 1.0, 21)

    rq_all, ru_all = [], []
    for kappa in kappas:
        for theta in thetas:
            r = 1.0 + max(1e-3, kappa * theta)
            s = 1.0 + max(1e-3, kappa * (1.0 - theta))
            T, _, _ = far_aware_boyd(Pc, Pf, r, s, its=its, lr=lr)
            res = rhos_from_T(Pc, Pf, T)
            if res is None:
                continue
            rq, ru, _, _ = res
            rq_all.append(rq)
            ru_all.append(ru)

    rq_env, ru_env = pareto_front(rq_all, ru_all)
    return rq_env, ru_env, np.array(rq_all), np.array(ru_all)


def christiani_bound(rc: float, rf: float, num: int = 400) -> Tuple[np.ndarray, np.ndarray]:
    """Compute the Christiani et al. analytic upper bound curve."""
    lam = np.linspace(-1.0, 1.0, num)
    rc = min(float(abs(rc)), 1 - 1e-9)
    rf = min(float(abs(rf)), 1 - 1e-9)
    with np.errstate(over='ignore', divide='ignore', invalid='ignore'):
        base = max(1e-12, 1 - rc) ** 2
        denom = base * (1 - (rc ** lam) * rf) ** 2
        denom = denom / max(1e-12, 1 - rf ** 2)
        rho_q = (1 - rc ** (1 + lam)) ** 2 / denom
        rho_u = (rc ** lam - rc) ** 2 / denom
    mask = np.isfinite(rho_q) & np.isfinite(rho_u)
    if not np.any(mask):
        return np.array([]), np.array([])
    rho_q = np.clip(rho_q[mask], 0.0, 1.0)
    rho_u = np.clip(rho_u[mask], 0.0, 1.0)
    return rho_q, rho_u


def sample_P(PX: torch.Tensor, PY: torch.Tensor, noise_scale: float = 1.0) -> torch.Tensor:
    """Sample a correlated joint with prescribed marginals via Sinkhorn scaling."""
    base = torch.outer(PX, PY)
    tol = 1e-8
    for _ in range(10):
        perturb = torch.exp(noise_scale * torch.randn_like(base))
        P = base * perturb
        for _ in range(5000):
            row_sums = torch.clamp(P.sum(dim=1, keepdim=True), min=tol)
            P *= PX[:, None] / row_sums
            col_sums = torch.clamp(P.sum(dim=0, keepdim=True), min=tol)
            P *= PY[None, :] / col_sums
            if torch.allclose(P.sum(dim=1), PX, atol=tol) and torch.allclose(P.sum(dim=0), PY, atol=tol):
                return P
        noise_scale *= 0.7
    raise RuntimeError("Sinkhorn scaling failed to match marginals")


if __name__ == "__main__":
    torch.set_default_dtype(torch.double)

    n = 5
    PX = Dirichlet(torch.ones(n, dtype=torch.double)).sample()
    PY = Dirichlet(torch.ones(n, dtype=torch.double)).sample()
    rc = rf = None
    for _ in range(20):
        Pc = sample_P(PX, PY)
        Pf = sample_P(PX, PY)
        rc = max_correlation(Pc)
        rf = max_correlation(Pf)
        if rc >= rf - 1e-4:
            if rc < rf:
                Pc, Pf = Pf, Pc
                rc, rf = rf, rc
            break
    else:
        raise RuntimeError("Failed to sample P_close with larger correlation than P_far")

    env_q, env_u, rq_all, ru_all = sweep_frontier(Pc, Pf)

    rho_q_chr, rho_u_chr = christiani_bound(rc, rf)

    print("# sampled (rho_q, rho_u) pairs:", len(rq_all))
    print("# Pareto frontier points:", len(env_q))
    print("# Christiani samples:", rho_q_chr.size)
    for rq, ru in zip(env_q, env_u):
        print(f"frontier: rho_q={rq:.6f}, rho_u={ru:.6f}")

    plt.figure(figsize=(6, 4))
    plt.scatter(rq_all, ru_all, s=12, alpha=0.25, color="tab:blue", label="samples")
    plt.plot(env_q, env_u, marker="o", color="tab:orange", linewidth=1.5, label="Pareto frontier")
    if rho_q_chr.size and rho_u_chr.size:
        plt.plot(rho_q_chr, rho_u_chr, linestyle="-.", linewidth=2.0, color="purple", label="Christiani bound")
    plt.xlabel(r"$\rho_q$")
    plt.ylabel(r"$\rho_u$")
    plt.title("Far-aware Boyd Frontier")
    plt.xlim(0, 1)
    plt.ylim(0, 1)
    plt.legend()
    plt.tight_layout()
    plt.savefig("boyd_frontier.png", dpi=200)
    plt.show()
