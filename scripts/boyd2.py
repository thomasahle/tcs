from torch.distributions import Dirichlet, Categorical
import torch.nn.functional as F
import torch
import random
from distributions import max_correlation
import matplotlib.pyplot as plt
import numpy as np
import tqdm
import argparse


def norm(x, p, mu=None):
    xp = torch.abs(x)**p
    if mu is None:
        norm = torch.sum(xp)**(1/p)
    else:
        norm = (mu @ xp)**(1/p)
    return x / (norm + 1e-8)

def boyd_op(Pc, Pf, x, r, mu):
    Pxm = (Pc @ x) / (Pf @ x)
    print('pxm', Pxm)
    if r > 1:
        y = Pxm ** (1/(r-1))
    else:
        y = torch.zeros_like(x)
        y[Pxm.argmax()] = 1
    return norm(y, r, mu)

def log_boyd_op(Pc, Pf, x, r, mu, lr=1e-1):
    if r == 1:
        # r=1 just picks the max
        y = torch.zeros_like(x)
        y[(Pc @ torch.exp(x) / (Pf @ torch.exp(x))).argmax()] = 1
        return torch.log(norm(y, r, mu) + 1e-8)
        

    Pxm = torch.log(Pc @ torch.exp(x)) - torch.log(Pf @ torch.exp(x))
    Pxm = Pxm / (r-1)
    
    Pxm = (1-lr) * x + lr * Pxm

    Pxm = Pxm - Pxm.max()
    Pxm = Pxm - torch.log(mu @ torch.exp(r * Pxm)) / r
    assert abs(mu @ (Pxm.exp() ** r) - 1) < 1e-3 # sanity check
    # return norm(y, r, mu)
    return Pxm

def boyd(Pc, Pf, r, s, its=100, lr=1.0, stop_early=False):
    """ Tries to find f and g such that f^T P g = ||f||_r ||g||_s

    Solution follows from Lagrange optimization:
    Maximize <f, v> given ||f||_p^p = 1
                          sum_i PX_i f_i^p = 1

    L(f, l) = <f, v> - l (sum_i PX_i f_i^p)
    grad_f L(f, l) = v - p l (PX o f^(p-1)) = 0
    v / (p l PX) = f^(p-1)
    f ~ (v / PX)^(1/(p-1)), then normalize.
    """
    n = len(Pc)
    PX, PY = Pc.sum(axis=1), Pc.sum(axis=0)
    PfX, PfY = Pf.sum(axis=1), Pf.sum(axis=0)
    best, bestfg = -1, None
    for i in range(1, 2**n):
        # We can assume that f and g are non-negative
        # g = Dirichlet(PY).sample()
        g = torch.tensor([1 if (i >> j) & 1 else 0 for j in range(n)], dtype=torch.float32)
        g = torch.log(norm(g, s, mu=PY) + 1e-8)
        resi = -1
        #while True:
        for it in range(its):
            f = log_boyd_op(Pc, Pf, g, r, PX, lr)
            g = log_boyd_op(Pc.T, Pf.T, f, s, PY, lr)
            res = torch.exp(f) @ Pc @ torch.exp(g)
            res /= torch.exp(f) @ Pf @ torch.exp(g)
            if res >= best:
                best, bestfg = res, (f.exp(), g.exp())
            if abs(res - resi) < 1e-5:
                break
            resi = res
        if stop_early and best > 1 + 1e-8:
            break
    f, g = bestfg
    return best, torch.outer(f, g)


def binary_search(Pc, Pf, t):
    low, high = 1.0, 2.0
    for _ in range(20):
        mid = (low + high) / 2
        r, s = mid * max(t, 1), mid * max(1/t, 1)
        b, tilt = boyd(Pc, Pf, r, s)
        if b > 1 + 1e-8:
            low = mid
        else:
            high = mid
    return mid, tilt



def sample_P(PX, PY):
    n = len(PX)
    # P = Dirichlet(n**2 * torch.outer(PX, PY)).sample()
    P = Dirichlet(torch.ones(n, n)).sample()
    while True:
        P *= PX[:, None] / P.sum(axis=1, keepdim=True)
        P *= PY[None, :] / P.sum(axis=0, keepdim=True)
        if torch.allclose(P.sum(axis=1), PX, atol=1e-5) and torch.allclose(P.sum(axis=0), PY, atol=1e-5):
            break
    return P


def christiani_bound(rc: float, rf: float, num: int = 400):
    lam = np.linspace(-1.0, 1.0, num)
    denom = max(1e-12, 1 - rc) ** 2 * (1 - rc**lam * rf)**2 / max(1e-12, 1 - rf ** 2)
    rho_q = (1 - rc ** (1 + lam))**2 / denom
    rho_u = (rc ** lam - rc)**2 / denom
    return rho_q, rho_u


def kl_divergence(q: torch.Tensor, p: torch.Tensor, eps: float = 1e-12) -> float:
    q = torch.clamp(q, min=eps)
    p = torch.clamp(p, min=eps)
    return float(torch.sum(q * (torch.log(q) - torch.log(p))))


def compute_rho(Pc, Pf, tilt):
    PX = Pc.sum(dim=1)
    PY = Pc.sum(dim=0)
    assert torch.allclose(PX, Pf.sum(dim=1), atol=1e-5)
    assert torch.allclose(PY, Pf.sum(dim=0), atol=1e-5)

    Tc = Pc * tilt
    Tc /= Tc.sum()
    Tf = Pf * tilt
    Tf /= Tf.sum()

    Jc = kl_divergence(Tc, Pc)
    Jf = kl_divergence(Tf, Pf)

    TcX = Tc.sum(dim=1)
    TcY = Tc.sum(dim=0)
    d_q = kl_divergence(TcX, PX)
    d_u = kl_divergence(TcY, PY)

    # What we expect for T is that the kl divergences are the same,
    # not neccessarily that the marginals are the same.
    TfX = Tf.sum(dim=1)
    TfY = Tf.sum(dim=0)
    assert abs(d_q - kl_divergence(TfX, PX)) < 1e-3
    assert abs(d_u - kl_divergence(TfY, PY)) < 1e-3

    rho_q = (Jc - d_q) / (Jf - d_q)
    rho_u = (Jc - d_u) / (Jf - d_q)
    return rho_q, rho_u


# gpt code


def _normalize_log_r(w, r, mu, eps=1e-12):
    c = torch.log((mu * torch.exp(r * w)).sum() + eps) / r
    return w - c

def log_boyd_op_ratio(Pc, Pf, w, r, mu, lr=1.0, eps=1e-12):
    if r == 1:
        scores = (Pc @ torch.exp(w) + eps) / (Pf @ torch.exp(w) + eps)
        y = torch.zeros_like(w); y[scores.argmax()] = 1.0
        y = y / (mu @ y + eps)          # L1(mu) normalize
        return torch.log(y + eps)
    msg = torch.log(Pc @ torch.exp(w) + eps) - torch.log(Pf @ torch.exp(w) + eps)
    u = (1 - lr) * w + lr * (msg / (r - 1))   # full step if lr=1
    return _normalize_log_r(u, r, mu, eps)

def far_aware_boyd(Pc, Pf, r, s, its=200, lr=1.0, tol=1e-8):
    PX, PY = Pc.sum(dim=1), Pc.sum(dim=0)
    f = torch.zeros_like(PX)  # log x
    g = torch.zeros_like(PY)  # log y
    prev = None
    for _ in range(its):
        f = log_boyd_op_ratio(Pc, Pf, g, r, PX, lr)
        g = log_boyd_op_ratio(Pc.T, Pf.T, f, s, PY, lr)
        num = (torch.exp(f) @ Pc @ torch.exp(g)).item()
        den = (torch.exp(f) @ Pf @ torch.exp(g)).item()
        ratio = num / (den + 1e-18)
        if prev is not None and abs(ratio - prev) < tol: break
        prev = ratio
    x, y = torch.exp(f), torch.exp(g)
    Zq, Zu = (PX * x).sum(), (PY * y).sum()
    TQ, TU = (PX * x) / (Zq + 1e-18), (PY * y) / (Zu + 1e-18)
    return TQ, TU

def kl(p, q, eps=1e-18):
    return (p * (torch.log(p + eps) - torch.log(q + eps))).sum()

def J_value(P, a, b, d_q, d_u, it=60, eps=1e-12):
    # 2-D Newton on the concave objective in (λ_q, λ_u)
    lam = torch.zeros(2, dtype=P.dtype, device=P.device)
    loga, logb = torch.log(a + eps), torch.log(b + eps)
    for _ in range(it):
        W_num = P * torch.exp(lam[0] * loga[:, None] + lam[1] * logb[None, :])
        Z = W_num.sum()
        W = W_num / (Z + eps)
        Ex = (W.sum(dim=1) * loga).sum()
        Ey = (W.sum(dim=0) * logb).sum()
        # gradient of sup objective
        g = torch.stack([d_q - Ex, d_u - Ey])
        if g.norm() < 1e-10: break
        # Hessian = -Cov under W
        Ex2 = (W.sum(dim=1) * (loga ** 2)).sum()
        Ey2 = (W.sum(dim=0) * (logb ** 2)).sum()
        Exy = (W * (loga[:, None] * logb[None, :])).sum()
        H = -torch.tensor([[Ex2 - Ex * Ex, Exy - Ex * Ey],
                           [Exy - Ex * Ey, Ey2 - Ey * Ey]], dtype=P.dtype, device=P.device)
        # damped Newton
        try:
            step = torch.linalg.solve(-H + 1e-8*torch.eye(2, device=P.device), g)
        except RuntimeError:
            step = g / (g.norm() + 1e-12)
        lam = torch.clamp(lam + step, min=0.0)  # λ ≥ 0
    psi = torch.log(Z + eps)
    return lam[0] * d_q + lam[1] * d_u - psi

def rhos_from_filters(Pc, Pf, TQ, TU):
    PX, PY = Pc.sum(dim=1), Pc.sum(dim=0)
    a = TQ / (PX + 1e-18)   # a = TQ / P_X
    b = TU / (PY + 1e-18)   # b = TU / P_Y
    d_q, d_u = kl(TQ, PX), kl(TU, PY)
    Jc = J_value(Pc, a, b, d_q, d_u)
    Jf = J_value(Pf, a, b, d_q, d_u)
    rho_q = (Jc - d_q) / max(Jf - d_q, 1e-18)
    rho_u = (Jc - d_u) / max(Jf - d_q, 1e-18)
    return rho_q.item(), rho_u.item(), d_q.item(), d_u.item()

def solve_for_t(Pc, Pf, t, beta_lo=0.2, beta_hi=10.0, tol=1e-3, maxit=30):
    # choose r,s with r/s ≈ t and tune β so that realized d_q/d_u ≈ t
    def rs(beta):
        return (1 + beta * max(t, 1.0), 1 + beta * max(1.0/t, 1.0))
    lo, hi = beta_lo, beta_hi
    TQ_best = TU_best = None
    for _ in range(maxit):
        beta = 0.5 * (lo + hi)
        r, s = rs(beta)
        TQ, TU = far_aware_boyd(Pc, Pf, r, s)
        _, _, d_q, d_u = rhos_from_filters(Pc, Pf, TQ, TU)
        t_hat = d_q / max(d_u, 1e-18)
        if abs(t_hat - t) < tol:
            TQ_best, TU_best = TQ, TU
            break
        if t_hat > t:
            # too much query tilt → reduce r vs s ⇒ decrease β
            hi = beta
        else:
            lo = beta
        TQ_best, TU_best = TQ, TU  # keep last
    return TQ_best, TU_best

# gpt code ends

def main(n: int):
    # torch.manual_seed(2)

    parser = argparse.ArgumentParser()
    parser.add_argument('--indep', action='store_true', help='Use independent P_far')
    parser.add_argument('--frontier', action='store_true')
    parser.add_argument('--single', action='store_true')
    args = parser.parse_args()

    PX = Dirichlet(torch.ones(n)).sample()
    PY = Dirichlet(torch.ones(n)).sample()

    if args.indep:
        while True:
            Pc = sample_P(PX, PY)
            Pf = torch.outer(PX, PY)
            rc, rf = max_correlation(Pc), max_correlation(Pf)
            assert abs(rf) < 1e-5
            if rc > rf:
                break
    else:
        Pc, Pf = sample_P(PX, PY), sample_P(PX, PY)
        rc, rf = max_correlation(Pc), max_correlation(Pf)
        if rc < rf:
            rc, rf = rf, rc
            Pc, Pf = Pf, Pc

    if args.single:
        rs = np.linspace(1, 5)
        #lrs = [.1, .4, .9, 1.0]
        lrs = [.9, 1.0, 1.1]
        for lr in lrs:
            vals = []
            for r in tqdm.tqdm(rs):
                b, _ = boyd(Pc, Pf, r, r, its=100, lr=lr)
                vals.append(b.item())
            plt.plot(rs, vals, label=f"lr={lr}")

    if args.frontier:
        ts = np.logspace(-2, 2, 20)
        rho_q_boyd, rho_u_boyd = [], []
        for t in tqdm.tqdm(ts):
            # mid, tilt = binary_search(Pc, Pf, t)
            # rq, ru = compute_rho_torch(Pc, Pf, tilt)
            TQ, TU = solve_for_t(Pc, Pf, t)
            rq, ru, _, _ = rhos_from_filters(Pc, Pf, TQ, TU)
            rho_q_boyd.append(rq)
            rho_u_boyd.append(ru)
        plt.plot(rho_q_boyd, rho_u_boyd, label='Boyd search', marker='o', linestyle='-', color='blue')

        rho_q_chr, rho_u_chr = christiani_bound(rc, rf)
        plt.plot(rho_q_chr, rho_u_chr, linestyle='-.', color='purple', label='Christiani bound')

    plt.legend()
    plt.show()





if __name__ == "__main__":
    main(5)
