from torch.distributions import Dirichlet, Categorical
import torch.nn.functional as F
import torch
import random
from distributions import max_correlation
import math
from functools import lru_cache


def myloss(P, T, alpha, beta):
    if torch.allclose(T, P):
        return 1
    PX = P.sum(dim=1)
    PY = P.sum(dim=0)
    TX = T.sum(dim=1)
    TY = T.sum(dim=0)
    D1 = F.kl_div(torch.log(P).flatten(), T.flatten(), reduction='sum')
    DX = F.kl_div(torch.log(PX), TX, reduction='sum')  # D(T_X | P_X)
    DY = F.kl_div(torch.log(PY), TY, reduction='sum')  # D(T_Y | P_Y)
    return D1/(DX/alpha + DY/beta)


def norm(x, p, mu=None):
    xp = torch.abs(x)**p
    if mu is None:
        norm = torch.sum(xp)**(1/p)
    else:
        norm = (mu @ xp)**(1/p)
    return x / (norm + 1e-8)


def boyd_op(P, x, r, mu):
    Pxm = P @ x / mu
    if r > 1:
        y = Pxm ** (1/(r-1))
    else:
        # When r <= 1, pick a one-hot on the target dimension (rows of P)
        # matching the size of Pxm (and mu), not the input x.
        y = torch.zeros_like(Pxm)
        y[Pxm.argmax()] = 1
    return norm(y, r, mu)


def boyd(P, r, s, its=10, reps=10):
    """ Tries to find f and g such that f^T P g = ||f||_r ||g||_s

    Solution follows from Lagrange optimization:
    Maximize <f, v> given ||f||_p^p = 1
                          sum_i PX_i f_i^p = 1

    L(f, l) = <f, v> - l (sum_i PX_i f_i^p)
    grad_f L(f, l) = v - p l (PX o f^(p-1)) = 0
    v / (p l PX) = f^(p-1)
    f ~ (v / PX)^(1/(p-1)), then normalize.
    """
    PX = P.sum(axis=1)
    PY = P.sum(axis=0)
    best = -1
    bestfg = None
    i = 0
    while i < reps:
        i += 1
        # We can assume that f and g are non-negative
        g = norm(Dirichlet(PY).sample(), s, mu=PY)
        for _ in range(its):
            f = (P @ g / PX)**(1/(r-1))
            f = norm(f, r, mu=PX)
            g = (f @ P / PY)**(1/(s-1))
            g = norm(g, s, mu=PY)
            if (res := f @ P @ g) >= best:
                best = res
                bestfg = (f, g)
    if bestfg is None:
        # print(f"{best=}, {res=}, {f=}, {g=}")
        f = Dirichlet(PX).sample()**(1/r)
        g = Dirichlet(PY).sample()**(1/s)
        bestfg = (f, g)
    f, g = bestfg
    T = torch.outer(f, g) * P
    T /= T.sum()
    return best, T


def fancy_boyd(P, r, s, verbose=False, return_rs=False):
    lo, hi = 1., 1.
    while True:
        ran = random.random()
        m = lo * ran + hi * (1 - ran)
        score, T = boyd(P, r*m, s*m, its=30, reps=100)
        if score < 1 + 1e-8:
            # If the inequality is "too easy" (such as r=s=2, Cauchy-Schwarz)
            # we can always pick f = g = 1 constant to get equality.
            # Hence, we want to make it a tiny bit "too hard", by lowering
            # r and s until E[fg] is a bit _larger_ than ||f||_r ||g||_s.
            # In this region the optimal f and g have to work hard to minimize
            # the left hand size, which will be slightly bigger than 1, since
            # the right hand side is normalized to equal 1.
            lo *= 1 - 1e-2
            if verbose:
                print(f"{score=:.5}, {m=:.5}, Updated {lo=:.5}, {hi=:.5}")
        else:
            break

    if return_rs:
        return score, T, r*m, s*m
    else:
        return score, T


def one_sided_binary_search(P, alpha, beta, reps=30):
    # The idea is to keep track of low, and repeatedly try a sequence
    # lo+eps, lo+eps/2, lo+eps/4, etc.
    # and if we find a large norm, set lo=that and restart.
    eps0 = eps = .2
    lo = 1
    for _ in range(reps):
        m = lo + eps
        c, _ = boyd(P, alpha * m, beta * m, its=30, reps=100)
        # print(f"osbs, {c=}, {m=}")
        if c > 1+1e-8:
            lo = m
            eps = eps0
        else:
            eps *= .5
    return lo


def boyd2(P, alpha, beta, its=20, reps=10, ag=False, seed=None, verbose=False, return_rs=False):
    """Tries to find f and g such that f^T P g = ||f||_r ||g||_s.

    If the lhs becomes bigger than 1, we increase r and s by a small
    factor. That way we can hopefully find the real HC parameters.

    Returns:
        - If `return_rs` is False (default): returns a tuple `(T, bestx)` where `T` is
          the transport plan and `bestx` is the accumulated scaling factor.
        - If `return_rs` is True: returns a tuple `(T, best_r, best_s)`.
    """
    # Scale r and s so that min(x*alpha, x*beta) = 1
    x = 1 / min(alpha, beta)
    r = x * alpha
    s = x * beta
    assert abs(min(r, s) - 1) < 1e-8

    if ag:
        r, (f_mc, g_mc) = max_correlation(P, return_vectors=True)
        r2 = r ** 2  # Solve (x a - 1)(x b - 1) = r^2
        d = (alpha-beta)**2 + 4*alpha*beta*r2
        z = (alpha + beta + d.sqrt())/(2*alpha*beta)
        r = alpha * z
        s = beta * z

    r0, s0 = r, s

    PX = P.sum(axis=1)
    PY = P.sum(axis=0)

    bestfg, bestx, best_r, best_s = None, 1, r, s
    sum_l = 0
    # TODO: We could do the reps batched
    for rep in range(reps):
        if verbose:
            print("new rep")
        # r, s = r0, s0
        if ag:
            # Use absolute value of max-correlation vector as a positive initializer
            _, (f_mc, g_mc) = max_correlation(P, return_vectors=True)
            g = norm(torch.abs(g_mc), s, mu=PY)
        else:
            #g = norm(Dirichlet(1/PX).sample(), s, mu=PY)
            #g = norm(Dirichlet(PX/PY).sample(), s, mu=PY)
            #g = norm(Dirichlet(PY/PX).sample(), s, mu=PY)
            #g = norm(Dirichlet(torch.ones_like(PY)).sample(), s, mu=PY)

            #i = P.flatten().argmax() % P.shape[0]
            #i = Categorical(P).sample() % P.shape[0]
            if rep < P.shape[0]:
                i = (-P.flatten()).argsort()[rep] % P.shape[0]
                g = torch.zeros_like(PX)
                g[i] = 1
            else:
                g = norm(Dirichlet(torch.ones_like(PY)).sample(), s, mu=PY)
            f, g = ose_init(P, r, s)

        prodx = 1
        for i in range(its):

            f = boyd_op(P, g, r, mu=PX)
            g = boyd_op(P.T, f, s, mu=PY)

            c = f @ P @ g
            if c > 1:
                grad = PX @ torch.xlogy(f**r, f) + PY @ torch.xlogy(g**s, g)
                x = 1 + (c - 1) / grad  # Newton's method

                # This should help us not overshoot. But doesn it actually result in better solutions?
                # While the norm is mostly always concave, sometimes it's not.
                # This means we can overshoot, which we wouldn't be able to
                # recover from. So we
                while x > 1+1e-6 and norm(f, x*r, mu=PX) @ P @ norm(g, x*s, mu=PY) <= 1:
                    x = (x - 1) * .9 + 1

                if verbose:
                    print(f"{c=}, {grad=}, {x=}, {s=}, {r=} reduced to {s*x=}, {r*x=}")
                    fn = norm(f, x*r, mu=PX)
                    gn = norm(g, x*s, mu=PY)
                    ca = fn @ P @ gn
                    print(f"C after: {ca}")
                    if ca < 1:
                        print("Warning: We overshot. r and s are now too high.")
                s, r = s*x, r*x
                prodx *= x

        # We check after the iterations, since even if prodx doesn't increase
        # anymore, the vectors f and g may still improve.
        if prodx > bestx:
            bestx = prodx
            bestfg = (f, g)
            best_r = r
            best_s = s

        # Calc loss
        T = torch.outer(f, g) * P
        T /= T.sum()
        l = myloss(P,T,alpha,beta)
        sum_l += l

        #print('f1', f)
        #print('g1', g)
        #print('l', l)
        #print()
        if verbose:
            print(rep, l)
            print(f"{l=}, {c=}")
    if verbose:
        print("avg loss", sum_l / (reps))
    if bestfg is not None:
        f, g = bestfg
    T = torch.outer(f, g) * P

    if return_rs:
        return T / T.sum(), best_r, best_s
    else:
        # Default API returns (T, bestx)
        return T / T.sum(), bestx


@lru_cache(maxsize=128)
def _epsilon_simplex_points(dim: int, target_points: int, max_L: int = 100) -> torch.Tensor:
    """Deterministic epsilon-net on the simplex Δ^{dim-1} using a lattice with denominator L.

    Chooses the minimal L such that C(L+dim-1, dim-1) >= target_points (up to max_L),
    enumerates all compositions of L into `dim` parts, and subsamples evenly to `target_points`.

    Returns a tensor of shape [target_points, dim] with rows summing to 1.
    """
    if dim <= 0 or target_points <= 0:
        raise ValueError("dim and target_points must be positive")

    # Find minimal L with enough lattice points
    L = 1
    def n_points(L_):
        return math.comb(L_ + dim - 1, dim - 1)
    while n_points(L) < target_points and L < max_L:
        L += 1

    total = n_points(L)

    # Enumerate compositions of L into dim parts
    comps = []
    def rec(rem: int, m: int, prefix: list[int]):
        if m == 1:
            comps.append(prefix + [rem])
            return
        for i in range(rem + 1):
            rec(rem - i, m - 1, prefix + [i])
    rec(L, dim, [])

    # Subsample evenly if too many
    if len(comps) > target_points:
        step = len(comps) / float(target_points)
        idxs = [int(i * step) for i in range(target_points)]
        comps = [comps[i] for i in idxs]

    pts = torch.tensor(comps, dtype=torch.float64)
    pts /= max(1, L)
    return pts


@torch.no_grad()
def logboyd(P, r, s, its=100, batch_size=100, verbose=False,
            init: str = "net", seed: int | None = None,
            g_init: torch.Tensor | None = None,
            early_stop_on_gt_one: bool = False):
    """
    Returns inf_{T<<P} D(T||P) - r D(T_X||P_X) - s D(T_Y||P_Y).
    Returns:
        value  (scalar): the minimized objective value (= -max logZ)
        (optionally) T (x,y): the optimal transport plan Q/Z
    """
    # Returns the minimum of D(T|P) - r D(T_X|P_X) - s D(T_Y|P_Y)
    # for the given P, r, s.
    # This is equivalent to maximizing
    # ((f/P_X)^r P (g/P_Y)^s) over f, g with ||f||_1 = ||g||_1 = 1
    # In fact
    # D(T|P) - r D(T_X|P_X) - s D(T_Y|P_Y)
    # = - (logP + r log(T_x/P_X) + s log(T_Y/P_Y))
    # Note that we can always pick
    # f = P_X and g = P_y to get ((f/P_X)^r P (g/P_Y)^s) = 1^T P 1,
    # so this function should always return <= 0.

    # P = P[:, :-1]  # Remove last column to test assymetric case
    # P /= P.sum()  # Renormalize

    assert torch.all(P >= 0), "P must be non-negative"
    assert abs(P.sum() - 1) < 1e-8, "P must be a probability distribution"
    PX = P.sum(dim=1)
    PY = P.sum(dim=0)
    x_size, y_size = P.shape

    # Saled version of P/(PX^r * PY^s)
    logPX = torch.where(PX > 0, PX.log(), torch.full_like(PX, float("-inf")))
    logPY = torch.where(PY > 0, PY.log(), torch.full_like(PY, float("-inf")))
    logP = torch.where(P > 0, P.log(), torch.full_like(P, float("-inf")))
    # Compute pointwise mutual information
    logPmi = logP - r * logPX[:, None] - s * logPY[None, :]
    logPmi = logPmi.unsqueeze(0)  # For broadcasting later

    # Initialize g once, allow external init reuse
    if g_init is not None:
        g = g_init.clone().to(dtype=torch.float64)
    else:
        if init == "random":
            if seed is not None:
                torch.manual_seed(seed)
            g = F.log_softmax(torch.randn(batch_size, y_size, dtype=torch.float64), dim=1)
        else:  # init == "net" (default)
            # Deterministic epsilon-net over Δ^{y_size-1}
            eps_net = _epsilon_simplex_points(y_size, batch_size)
            g = torch.log(torch.clamp(eps_net, min=1e-300))
            g = g - torch.logsumexp(g, dim=1, keepdim=True)
    last = None
    while True:
        # Try to enforce f^r P g^s = 1 by setting f^r = P g^s and normalizing:
        # f = log (P @ exp(b * g)) / a
        eps = 1e-6
        zf = torch.logsumexp(logPmi + s * g.unsqueeze(-2), dim=-1) / max(eps, 1-r)
        f = F.log_softmax(zf, dim=1)  # Renormalize
        # Then repeat for g
        zg = torch.logsumexp(logPmi + r * f.unsqueeze(-1), dim=-2) / max(eps, 1-s)
        g = F.log_softmax(zg, dim=1)

        M = logPmi + r * f.unsqueeze(-1) + s * g.unsqueeze(-2)
        logc = M.logsumexp(dim=(1, 2))
        # If any candidate achieves logc > 0 (i.e., >1 in the primal), we can
        # classify the point as outside and optionally stop early.
        max_logc = logc.max()
        if early_stop_on_gt_one and max_logc > eps:
            #last = max_logc
            last = logc
            break
        #if last is None or max_logc - last > 0:
        if last is None or (logc > last + 1e-10).any():
            #last = max_logc
            last = logc
        else:
            break

    # print(logc.sort(descending=True).values)

    return -last.max()



def ose_old(P, r, s, k=10):
    n, _ = P.shape
    PX = P.sum(axis=1)
    PY = P.sum(axis=0)
    f = torch.zeros(n)
    for i in range(n):
        best, best_fi = -1, None
        for j in range(k):
            f[i] = 2 * j / k * 10
            fn = norm(f, r, mu=PX)
            g = (fn @ P / PY)**(1/(s-1))
            g = norm(g, s, mu=PY)
            # print(f[i], fn @ P @ g)
            if (res := fn @ P @ g) >= best:
                best = res
                best_fi = f[i]
        f[i] = best_fi
    # print("fs", f)
    f = norm(f, r, mu=PX)
    g = (f @ P / PY)**(1/(s-1))
    g = norm(g, s, mu=PY)
    T = torch.outer(f, g) * P
    T /= T.sum()
    return f @ P @ g, T

def ose_(P, r, s, alpha, beta, m=10):
    n, _ = P.shape
    PX = P.sum(axis=1)
    PY = P.sum(axis=0)
    f = torch.zeros(n)
    g = torch.zeros(n)
    for ij in (-P.flatten()).argsort():
        i = ij // n
        j = ij % n
        best, best_fg = 100, None
        for k in range(m+1):
            p = k / m
            fn, gn = (1 - p) * f, (1 - p) * g
            # FIXME: What if (i,j) is already set?
            fn[i] = p
            gn[j] = p

            #c = norm(fn, r, mu=PX) @ P @ norm(gn, s, mu=PY)
            #fnn = norm(fn, r, mu=PX)
            #gnn = norm(gn, s, mu=PY)
            #T = torch.outer(fnn, gnn) * P
            T = torch.outer(fn, gn) * P
            T /= T.sum()
            l = myloss(P,T,alpha,beta)
            
            if p == 0:
                print(f"p=0, {l=}")

            #if c >= best:
            if l <= best:
                best = l
                best_fg = (fn, gn)
        print(f"{ij=}, {best=}")
        f, g = best_fg
    print(f)
    print(g)
    f = norm(f, r, mu=PX)
    g = norm(g, s, mu=PY)
    T = torch.outer(f, g) * P
    T /= T.sum()
    return f @ P @ g, T

def ose(P, r, s, alpha, beta, m=10):
    n, _ = P.shape
    PX = P.sum(axis=1)
    PY = P.sum(axis=0)
    f = torch.zeros(n)
    f[PX.argmax()] = 1
    #for i in (-PX).argsort()[1:]:
    for i in range(1, n):
    #for i in (PX).argsort()[1:]:
        #best, best_fg = 100, None
        best, best_fg = -1, None
        for k in range(m+1):
            p = k / m
            fn = (1 - p) * f
            fn[i] = p
            gn = (f @ P / PY)**(1/(s-1))

            #T = torch.outer(fn, gn) * P
            #T /= T.sum()
            #l = myloss(P,T,alpha,beta)
            #if l <= best:
            #    best = l
            #    best_fg = (fn, gn)

            fn = norm(fn, r, mu=PX)
            gn = norm(gn, s, mu=PY)
            c = fn @ P @ gn
            if c >= best:
                best = c
                best_fg = (fn,gn)

        #print(f"{i=}, {best=}")
        f, g = best_fg
    f = norm(f, r, mu=PX)
    g = norm(g, s, mu=PY)
    T = torch.outer(f, g) * P
    T /= T.sum()
    return f @ P @ g, T

def ose_init(P, r, s, m=10):
    n, _ = P.shape
    PX = P.sum(axis=1)
    PY = P.sum(axis=0)
    PX2 = (P**2).sum(axis=1)
    f = None
    #for i in (-PX2).argsort()[1:]:
    #for i in (-PX).argsort()[1:]:
    #for i in (PX).argsort()[1:]:
    for _ in range(1):
        for i in range(n):
            if f is None:
                f = torch.zeros(n)
                f[i] = 1
                continue
            #best, best_fg = 100, None
            best, best_fg = -1, None
            for k in range(m+1):
                p = k / m
                fn = (1 - p) * f
                fn[i] = p
                gn = boyd_op(P.T, fn, s, mu=PY)
                # gn = (f @ P / PY)**(1/(s-1))

                #T = torch.outer(fn, gn) * P
                #T /= T.sum()
                #l = myloss(P,T,alpha,beta)
                #if l <= best:
                #    best = l
                #    best_fg = (fn, gn)

                fn = norm(fn, r, mu=PX)
                gn = norm(gn, s, mu=PY)
                c = fn @ P @ gn
                if c >= best:
                    best = c
                    best_fg = (fn,gn)
            f, g = best_fg
    f = norm(f, r, mu=PX)
    g = norm(g, s, mu=PY)
    return f, g
