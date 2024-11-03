from torch.distributions import Dirichlet, Categorical
import torch.nn.functional as F
import torch
import random
from distributions import max_correlation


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
        y = torch.zeros_like(x)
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


def fancy_boyd(P, r, s, verbose=False):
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


def boyd2(P, alpha, beta, its=20, reps=10, ag=False, seed=None, verbose=False):
    """ Tries to find f and g such that f^T P g = ||f||_r ||g||_s
    If the lhs becomes bigger than 1, we increase r and s by a small
    factor. That way we can hopefully find the real HC parameters.
    """
    # Scale r and s so that min(x*alpha, x*beta) = 1
    x = 1 / min(alpha, beta)
    r = x * alpha
    s = x * beta
    assert min(r, s) == 1

    if ag:
        r, (f, g) = max_correlation(P, return_vectors=True)
        r2 = r ** 2  # Solve (x a - 1)(x b - 1) = r^2
        d = (alpha-beta)**2 + 4*alpha*beta*r2
        z = (alpha + beta + d.sqrt())/(2*alpha*beta)
        r = alpha * z
        s = beta * z

    r0, s0 = r, s

    PX = P.sum(axis=1)
    PY = P.sum(axis=0)

    bestfg, bestx = None, 1
    sum_l = 0
    # TODO: We could do the reps batched
    for rep in range(reps):
        if verbose:
            print("new rep")
        # r, s = r0, s0
        if ag:
            _, (logf, logg) = max_correlation(P, return_vectors=True)
            g = norm(torch.exp(logg), s, mu=PY)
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
    #if bestfg is not None:
    #    f, g = bestfg
    T = torch.outer(f, g) * P
    return T / T.sum()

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
