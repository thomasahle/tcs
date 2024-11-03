import numpy as np
from matplotlib import pyplot as plt
import scipy.optimize as opt
from scipy.special import logsumexp
import scipy


def scipy_minimize(P, p, q, return_fg=False, verbose=False):
    """ Returns the smallest 'c' such that
        f @ P @ g <= c E_{PX}[f^p]^{1/p} E_{PY}[g^q]^{1/q}
        for all vectors `f` and `g`. """
    n, _ = P.shape
    P1 = P.sum(axis=1)
    P2 = P.sum(axis=0)
    # We find `c` by maximizing he quantity
    # q = (f @ P @ g) / (fn * gn)
    # since if q* is the largest possible such value, than we have shown
    # q <= q* for all f,g meaning the required inequality holds
    # with c = q*.
    # Note that if we don't find the optimal maximum, we will have returned
    # a c value that is too small.
    def inner(fg):
        f, g  = fg[:n], fg[n:]
        fn = (P1 @ np.abs(f)**p)**(1/p)
        gn = (P2 @ np.abs(g)**q)**(1/q)
        return - (f @ P @ g) / (fn * gn)
    best = 0
    best_res = None
    for _ in range(10):
        f = np.abs(np.random.randn(n))
        g = np.abs(np.random.randn(n))
        x0 = np.hstack((f, g))
        res = opt.minimize(inner, x0)
        if best < -res.fun:
            best = -res.fun
            best_res = res
    if verbose:
        print(best_res)
    if return_fg:
        fg = best_res.x
        return best, fg[:n], fg[n:]
    return best

def scipy_minimize_single(P, p, q, verbose=False):
    """ Same as scipy_minimize, but uses the dual norms to half the number of parameters.
        f P g = <f, T* g>_PX <= ||f||L_p(P_X) ||f||L_q(P_Y)
        iff ||T*g||L_p'(P_X) <= ||g||L_q(P_Y)
        See Lemma 3.6 in
        https://thomasahle.com/papers/supermajority.pdf
        """
    n, _ = P.shape
    PX = P.sum(axis=1)
    PY = P.sum(axis=0)
    # We get T from
    # sum px_i f_i (T*g)_i = E_P[fg] = f P g
    # = sum px_i f_i (T*_i g)
    # = sum f_i <T*_i/px_i, g>
    # So P = T*/px and T* = P*px where we multiply onto the rows
    T = P / PX.reshape(-1,1) # this multiplies onto the rows
    # A test to make sure we did it right
    f, g = np.random.randn(n), np.random.randn(n)
    assert np.isclose(f @ P @ g, (PX * f) @ T @ g)
    pm = p/(p-1) # The Hoelder converse
    def inner(g):
        # Compute ||Tg||_Lp'(PX) / ||g||_Lq(PY).
        # Note q <= 2 <= p'
        lhs = (PX @ np.abs(T @ g)**pm)**(1/pm)
        rhs = (PY @ np.abs(g)**q)**(1/q)
        return - lhs/rhs
    best = 0
    best_res = None
    for _ in range(10):
        res = opt.minimize(inner, np.random.randn(n))
        if best < -res.fun:
            best = -res.fun
            best_res = res
    if verbose:
        print(best_res)
    return best



def scipy_minimize_DP_rank1(P, p, q, verbose=False):
    """ Find the smallest `c` such that
        1/p D(Q_X|P_X) + 1/q D(Q_Y|P_Y) <= c D(Q_XY|P_XY)
        for all distributions Q.
        """
    n, m = P.shape
    assert n == m
    P1 = P.sum(axis=1)
    P2 = P.sum(axis=0)
    logP = np.log(P)

    def makeQ(x):
        x = np.clip(x, -20, 20)
        x, y = x[:n], x[n:]
        Q0 = np.add.outer(x, y)
        Q = np.exp(logP + Q0)
        return norm(Q, 1)

    def inner(x):
        Q = makeQ(x)
        Q1 = Q.sum(axis=1)
        Q2 = Q.sum(axis=0)
        d1_old = np.sum(scipy.special.rel_entr(Q1, P1))
        d2_old = np.sum(scipy.special.rel_entr(Q2, P2))
        d_old = np.sum(scipy.special.rel_entr(Q, P))


        x = np.clip(x, -20, 20)
        x, y = x[:n], x[n:]
        # Normalize
        outer = np.add.outer(x, y)
        K = logsumexp(np.add.outer(x, y), b=P) # log E_P[e^{A+B}]

        d = np.einsum('ij,ij,ij',
                (np.add.outer(x, y) - K),
                np.exp(np.add.outer(x, y) - K),
                P)
        assert np.isclose(d, d_old)

        Q_new = np.exp(np.add.outer(x, y) - K) * P
        Q1_new = Q_new.sum(axis=1)
        Q2_new = Q_new.sum(axis=0)

        # The funny thing seems to be, that when optimizing the KL-formulation
        # we end up having to normalize with the complete P, rather than just
        # the marginals, even though we are using a rank1 type tilt on Q.

        # Meanwhile, the Boyd method appears to find the marginals of Q directly,
        # but as far as I can tell can't easily be used to find the actual Q.
        # This is odd, but maybe to be expected, that we can't use the same tilting
        # for both the marginals and the main.

        #print('norm1, norm2')
        #print(x - np.log(Q1_new / P1))
        #print(logsumexp(x, b=P1))
        #print(y - np.log(Q2_new / P2))
        #Kx = (x - np.log(Q1_new / P1)).mean()
        #d1 = np.einsum('i,i,i', x-Kx, np.exp(x-Kx), P1)
        #print(d1, d1_old)
        #assert np.isclose(d1, d1_old)
        #print((np.log(Q1_new / P1) - x)*
        #print((np.log(Q2_new / P2) - y)*

        d1 = np.sum(scipy.special.rel_entr(Q1_new, P1))
        d2 = np.sum(scipy.special.rel_entr(Q2_new, P2))

        if d2 < 0:
            print(y)
            print(y*np.exp(y)*P2)
        assert d > 0 and d1 > 0 and d2 > 0
        if np.isinf(d1) or np.isinf(d2) or np.isinf(d):
            return np.inf
        return d/(d1/p + d2/q)

    # Take the minimum of some random starting points
    best_res = None
    successes = 0
    runs = 100
    for _ in range(runs):
        x0 = np.random.randn(2*n)
        res = opt.minimize(inner, x0)
        if verbose:
            print(res.fun, res.success, res.message, np.linalg.norm(res.x))
        if res.success:
            successes += 1
            x, y = res.x[:n], res.x[n:]
            if best_res is None or res.fun < best_res.fun:
                best_res = res

                # print(logsumexp(x, b=P1), logsumexp(y, b=P2))
                # K = logsumexp(np.add.outer(x, y), b=P) # log E_P[e^{A+B}]
                # Q_new = np.exp(np.add.outer(x, y) - K) * P
                # Q1_new = Q_new.sum(axis=1)
                # Q2_new = Q_new.sum(axis=0)
                # print(x - np.log(Q1_new / P1))
                # print(y - np.log(Q2_new / P2))

    print(f'Optimization success rate: {successes/runs}.')

    if verbose:
        print(best_res)

    Q = makeQ(best_res.x)
    print(f'{np.sum(Q)}')
    return best_res.fun, Q




def scipy_minimize_DP(P, p, q, rank1=False, verbose=False):
    """ Find the smallest `c` such that
        1/p D(Q_X|P_X) + 1/q D(Q_Y|P_Y) <= c D(Q_XY|P_XY)
        for all distributions Q.
        """
    n, m = P.shape
    assert n == m
    P1 = P.sum(axis=1)
    P2 = P.sum(axis=0)
    logP = np.log(P)

    def makeQ(x):
        # We're assuming Q = exp(log(P) + Q0),
        # This is just a simple little "residual optimization" trick.
        # Q0 often seems to be low rank, so we have the option of forcing
        # rank=1 to improve convergence
        x = np.clip(x, -20, 20)
        if rank1:
            x, y = x[:n], x[n:]
            Q0 = np.add.outer(x, y)
        else:
            Q0 = np.reshape(x, (n, n))
        Q = np.exp(logP + Q0)
        return norm(Q, 1)

    def inner(x):
        Q = makeQ(x)
        Q1 = Q.sum(axis=1)
        Q2 = Q.sum(axis=0)
        d1 = np.sum(scipy.special.rel_entr(Q1, P1))
        d2 = np.sum(scipy.special.rel_entr(Q2, P2))
        d = np.sum(scipy.special.rel_entr(Q, P))
        assert d > 0 and d1 > 0 and d2 > 0
        if np.isinf(d1) or np.isinf(d2) or np.isinf(d):
            return np.inf
        return d/(d1/p + d2/q)

    # Take the minimum of some random starting points
    best_res = None
    successes = 0
    runs = 100
    for _ in range(runs):
        x0 = np.random.randn(2*n if rank1 else n**2)
        #x0 /= np.linalg.norm(x0)
        res = opt.minimize(inner, x0)
        if verbose:
            print(res.fun, res.success, res.message, np.linalg.norm(res.x))
        successes += bool(res.success)
        if res.success and (best_res is None or res.fun < best_res.fun):
            best_res = res

    print(f'Optimization success rate: {successes/runs}.')

    if verbose:
        print(best_res)

    Q = makeQ(best_res.x)
    print(f'{np.sum(Q)}')
    return best_res.fun, Q

def norm(x, p, mu=None):
    if mu is None:
        return x / np.sum(np.abs(x)**p)**(1/p)
    return x / (mu @ np.abs(x)**p)**(1/p)

def it_single(P, g, p, q):
    """ Boyd iteration using the "single vector" method described earlier.
        This is actually much more similar to the real Boyd. """
    # TODO

def it(P, f, g, p, q):
    """ Boyd’s nonlinear power method.
        We differentiate with respect to g and f
        and iterate the fixed point. """
    PX = P.sum(axis=1)
    PY = P.sum(axis=0)

    f2 = (P @ g / PX)**(1/(p-1))
    f2 = norm(f2, p, mu=PX)
    # For some reason f2 here is _much_ better than f
    g2 = (f2 @ P / PY)**(1/(q-1))
    g2 = norm(g2, q, mu=PY)
    # We can normalize after, or in-between. It doesnt matter.
    return f2, g2

def it(P, f, g, p, q):
    """ Boyd’s nonlinear power method.
        We differentiate with respect to g and f
        and iterate the fixed point. """
    # dg f P g = f P
    # dg ||g||_PY(q) = dg (sum PY_i g_i^q)^(1/q)
    # = 1/q*(sum PY_i g_i^q)^(1/q-1) * (PY o qg^(q-1))
    # = (sum PY_i g_i^q)^(1/q-1) * (PY o g^(q-1))
    # = constant * (PY o g^(q-1)).
    # So g' = ((f P)/PY) ^ (1/(q-1)) normalized

    #assert np.all(g >= 0)
    #assert np.all(f >= 0)

    PX = P.sum(axis=1)
    PY = P.sum(axis=0)

    # We just assume f and g are non-negative
    # f2 = (P @ np.abs(g) / PX)**(1/(p-1)) * np.sign(g)
    # g2 = (np.abs(f2) @ P / PY)**(1/(q-1)) * np.sign(f2)

    f2 = (P @ g / PX)**(1/(p-1))
    f2 = norm(f2, p, mu=PX)
    # For some reason f2 here is _much_ better than f
    g2 = (f2 @ P / PY)**(1/(q-1))
    g2 = norm(g2, q, mu=PY)
    # We can normalize after, or in-between. It doesnt matter.
    return f2, g2


def boyd(P, p, q, its=10, reps=10, return_fg=False):
    PX = P.sum(axis=1)
    PY = P.sum(axis=0)
    best = 0
    bestfg = None
    for _ in range(reps):
        # We can assume that f and g are non-negative
        #f = norm(PX * np.exp(np.random.randn(n)), p, mu=PX)
        #g = norm(PY * np.exp(np.random.randn(n)), q, mu=PY)
        #f = np.ones(n)
        #g = np.ones(n)
        #f = np.exp(np.random.randn(n))
        #g = np.exp(np.random.randn(n))
        f = np.random.dirichlet(PX)**(1/p)
        g = np.random.dirichlet(PY)**(1/q)
        for _ in range(its):
            f, g = it(P, f, g, p, q)
            #f, g = norm(f, p, mu=PX), norm(g, q, mu=PY) # What if we only normalize in the end?
            if (res := f @ P @ g) >= best:
                best = res
                bestfg = (f, g)
    if return_fg:
        return best, bestfg
    return best


def mono_boyd(P, r, its=10, reps=10, return_fg=False):
    PX = P.sum(axis=1)
    PY = P.sum(axis=0)
    best = 0
    bestfg = None
    for _ in range(reps):
        # We can assume that f and g are non-negative
        f = np.random.dirichlet(PX)**(1/p)
        g = np.random.dirichlet(PY)**(1/q)
        for _ in range(its):
            f, g = it(P, f, g, p, q)
            #f, g = norm(f, p, mu=PX), norm(g, q, mu=PY) # What if we only normalize in the end?
            if (res := f @ P @ g) >= best:
                best = res
                bestfg = (f, g)
    if return_fg:
        return best, bestfg
    return best


def curve(P, p, q, verbose=False):
    """ Plot a bunch of convergence curves for Boyd’s nonlinear power method. """
    #np.random.seed(123124)
    if 1/p+1/q <= 1:
        print('Warning: You are in the Holder area')

    n, _ = P.shape
    P1 = P.sum(axis=1)
    P2 = P.sum(axis=0)

    best = 0
    bestfg = ()
    for _ in range(100):
        f = norm(np.exp(np.random.randn(n)), p, mu=P1)
        g = norm(np.exp(np.random.randn(n)), q, mu=P2)
        xs = range(10)
        ys = []
        for _ in xs:
            y = f @ P @ g
            ys.append(y)
            f, g = it(P, f, g, p, q)
        plt.plot(xs, ys)
        if ys[-1] > best:
            best = ys[-1]
            bestfg = (f, g)
    print('best curve constant', best)
    if verbose:
        print(bestfg)
    plt.show()

def test(n, p, q):
    """ Determine the region in which the iterated method works.
        We do this by running a number of random matrices and starting points,
        and testing whether the outcome of "the last run" is nearly always as
        good as "the best run".
        """
    res = True
    for _ in range(3):
        P = norm(np.abs(np.random.randn(n,n))**4,1)
        last = []
        max_seen = 0
        for _ in range(160):
            f = norm(np.abs(np.random.randn(n)),p)
            g = norm(np.abs(np.random.randn(n)),q)
            for _ in range(20):
                y = f @ P @ g
                max_seen = max(max_seen, y)
                f, g = it(P, f, g, p, q)
            last.append(y)
        # We want the last values to all be the same, and be
        # as big as the largest value seen so far
        last.sort()
        #res &= np.isclose(min(last), max_seen)
        # Maybbe they don't all have to converge. Just a few of them.
        res &= np.isclose(last[-2], max_seen)
    return res

def run_test():
    """ Runs the test() procedure above and plots the result with imshow. """
    bounds = [.9, 2]
    mat = []
    for p in np.linspace(bounds[0], bounds[1], 20):
        mat.append([])
        for q in np.linspace(bounds[0], bounds[1], 20):
            res = test(10, p, q)
            mat[-1].append(res)
            print(int(res), end=' ')
        print()
    plt.imshow(mat, extent=bounds*2)
    plt.show()

def contour_plot(P, method=boyd):
    G = 100
    ps = np.linspace(1, 2, G, endpoint=False)
    qs = np.linspace(1, 2, G, endpoint=False)
    Z = []
    for i in range(G):
        print(f'{i}/{G}', end='\r')
        Z.append([np.log(method(P, ps[i], qs[j])) for j in range(G)])
    print()
    X, Y = np.meshgrid(ps, qs)
    fig,ax=plt.subplots(1,1)
    cp = ax.contourf(X, Y, Z)
    fig.colorbar(cp) # Add a colorbar to a plot

    # Plot the critical line
    ax.contour(X, Y, Z, levels=[0], colors='red', linewidths=2)

    # Plot the Hoelder line 1/r + 1/s = 1
    # r_vals = np.linspace(1.5, 3, 1000, endpoint=False)  # Generating 1000 points for smoother curve
    # s_vals = 1/(1-1/r_vals)
    # ax.plot(r_vals, s_vals, 'k--', label='1/r + 1/s = 1')  # 'k--' makes the line black and dashed

    ax.set_title('log(xPy)')
    ax.set_xlabel('r (or p)')
    ax.set_ylabel('s (or q)')
    plt.show()


def one_sided_binary_search(lo=1, hi=2, method=scipy_minimize_single, reps=20, verbose=False):
    # The idea is to keep track of low, and repeatedly try a sequence
    # lo+eps, lo+eps/2, lo+eps/4, etc.
    # and if we find a large norm, set lo=that and restart.
    eps0 = eps = .2
    lo = 1
    for _ in range(reps):
        m = lo + eps
        c = method(P, m, m, its=30, reps=100)
        if verbose:
            print(m, c)
        if c > 1+1e-8:
            lo = m
            #eps = eps0
        else:
            eps *= .5
    return lo



def noisy_binary_search(lo=1, hi=2, method=scipy_minimize_single, reps=20, verbose=False):
    for _ in range(reps):
        m = (lo + hi) / 2
        #c = scipy_minimize(P, m, m)
        #c = scipy_minimize_single(P, m, m)
        c = method(P, m, m, its=30, reps=100)
        if verbose:
            print(m, c)
        if c > 1+1e-8:
            # m is too small
            # Somewhat more careful binary search, due to noise
            # TODO: Can you really do noise robust binary search like this?
            lo = m # We trust large values
        else:
            hi = (lo + 9*hi)/10 # We don't trust low values
    return m

def dumb_descent(lo, hi, method=boyd, verbose=False):
    mid = (lo + hi)/2
    step = (hi - lo)/10
    for t in range(100):
        r = 10+t#
        c = method(P, mid, mid, its=int(10+t**.5), reps=10+t)
        #c = method(P, mid, mid)
        # TODO: We should trust large values as being too big:
        # If we found a large norm, it must be possible to be that big.
        # However, we don't necessarily trust values that are small (<= 1)
        # since that might just mean we failed in the optimization problem.
        if verbose:
            print(mid, c)
        if c > 1+1e-8 or np.isnan(c):
            mid += step
        else:
            mid -= step
        step *= .9
    return mid


def calc_rho(p, q):
    while True:
        v, (f, g) = boyd(P, p, q, return_fg=True, its=30, reps=100)
        print(f'{v=}')
        # In the v >= 1 area, all pairs (f,g) are equally good,
        # so they convey no information. For this reason we need to lower p,g a tiny bit.
        # FIXME: So shouldn't we break at v smaller than 1, rather than larger?
        if v > 1+1e-8:
            break
        # Reduce p and q a tiny bit to get into the critical region.
        p, q = p*(1-1e-5), q*(1-1e-5)
    f = norm(f, p, P.sum(axis=1))
    g = norm(g, q, P.sum(axis=0))
    PX = P.sum(axis=1)
    PY = P.sum(axis=0)
    QX = f**p * PX
    QY = g**q * PY
    # For large n it seems we often have very high sparsity.
    # Basically the model is just focusing on counting a single event.
    # How can we interpret that?
    print('QX sparsity')
    for (a,b) in [(1,.1), (.1, .01), (.01, .001), (.001, 0)]:
        print((a,b), ((QX <= a).sum() - (QX < b).sum())/n)
    #QX[QX<.1] = 0 # let's try to sparsify, and see what happens
    #QY[QY<.1] = 0
    #QX, QY = norm(QX, 1), norm(QY, 1)
    #print(f'{PX.round(2)=}')
    #print(f'{QX.round(2)=}')
    #print(f'{(f**p).round(2)=}')
    dx = np.sum(scipy.special.rel_entr(QX, PX))
    dy = np.sum(scipy.special.rel_entr(QY, PY))
    d = dx/p + dy/q
    print(f'{d=}, {dx=}, {dy=}')
    return (d - dx)/dy, (d - dy)/dy


def recreate_Q(P, m):
    print('Running DP method')
    rat, Qr2 = scipy_minimize_DP_rank1(P, m, m)
    print(f'Got: {rat} with rank1, specialized')
    rat, Qr1 = scipy_minimize_DP(P, m, m, rank1=True)
    print(f'Got: {rat} with rank1')
    rat, Q = scipy_minimize_DP(P, m, m, rank1=False)
    print(f'Got: {rat} with full rank')

    #_, (f, g) = boyd(P, m, m, return_fg=True, its=100, reps=100)
    _, (f, g) = boyd(P, m, m, return_fg=True, its=100, reps=100)
    f = norm(f, m, P.sum(axis=1))
    g = norm(g, m, P.sum(axis=0))

    # The optimal QX and QY distributions for the algorithm are just f and g
    # This says that the marginals of Q are a tilting of the marginals of P.
    QX = f**m * P.sum(axis=1)
    QY = g**m * P.sum(axis=0)
    print()
    print('Testing marginal Qs based on f and g:')
    print(f'{QX - Q.sum(axis=1)=}')
    print(f'{QY - Q.sum(axis=0)=}')
    #assert np.isclose(QY, Q.sum(axis=0), rtol=1e-3).all()
    print()


    def testQ(Q, p, q):
        P1 = P.sum(axis=1)
        P2 = P.sum(axis=0)
        Q1 = Q.sum(axis=1)
        Q2 = Q.sum(axis=0)
        d1 = np.sum(scipy.special.rel_entr(Q1, P1))
        d2 = np.sum(scipy.special.rel_entr(Q2, P2))
        d = np.sum(scipy.special.rel_entr(Q, P))
        assert d > 0 and d1 > 0 and d2 > 0
        if np.isinf(d1) or np.isinf(d2) or np.isinf(d):
            return np.inf
        return d/(d1/p + d2/q), (d-d1)/d2, (d-d2)/d2

    print('Testing the complete Q created from f and g:')
    myQ = norm(np.outer(f**m, g**m) * P, 1)
    print('New', myQ.round(3))
    print(testQ(myQ, m, m))



    print('Q', Q.round(3))
    print(testQ(Q, m, m))
    print('Qr1', Qr1.round(3))
    print(testQ(Qr1, m, m))
    print('Qr2', Qr2.round(3))
    print(testQ(Qr2, m, m))
    # We should also be able to go the other way and recover f ang g from Q
    alt_f = Q.sum(axis=1)/P.sum(axis=1)
    alt_g = Q.sum(axis=0)/P.sum(axis=0)
    alt_Q = norm(np.outer(alt_f**m, alt_g**m) * P, 1)
    print('Alt', alt_Q.round(3))
    print(testQ(alt_Q, m, m))



# Make a positive matrix
np.random.seed(23425)
n = 10 # Luckily it seems not too hard to solve ns in the 1000s.
#P = norm(np.exp(np.random.randn(n,n)), 1) # This is boltzmann distribution
P = np.random.dirichlet([10]*n**2).reshape(n,n) # dirichlet seems harder than softmax.
# Make it symmetric?
#P = norm(P+P.T, 1)


# contour_plot(P)


# # Let's do a simple +/-1 vector.
# # Note that our algorithm doesn't actually care about the values themselves.
# P = norm(np.array([[1, .2], [.2, 1]]), 1)
# print(P)
# #cov = EXY - EXEY
# cov = P[0,0]+P[1,1]-P[0,1]-P[1,0] \
#         - (P[0,0]+P[0,1]-P[1,0]-P[1,1]) \
#         * (P[0,0]+P[1,0]-P[0,1]-P[1,1])
# print(f'{cov=}')
# print(f'rho {(1-cov)/(1+cov)=}')
# # Let's make it sparse
# s = .95
# P = np.kron(P, np.outer([1-s,s],[1-s,s]))
# P[2] += P[3]     # Collapse last two rows
# P[:,2] += P[:,3] # Collapse last two columns
# P = P[:3,:3]
# assert np.isclose(P.sum(), 1)
# # Interesting. Sparsity seems to make no difference, neither good nor bad.

# # What about something like what you get with product-quantization?
# # n = 8
# # P = norm(np.ones((n, n)) + 5*np.eye(n), 1)
# # Here is an array I got from PQ on Glove:
# P = np.array(
# [[0.037, 0.001, 0.001, 0.011, 0.021, 0.005, 0.009, 0.   ],
#  [0.   , 0.039, 0.001, 0.016, 0.004, 0.02 , 0.   , 0.008],
#  [0.002, 0.001, 0.047, 0.002, 0.022, 0.024, 0.014, 0.013],
#  [0.012, 0.014, 0.002, 0.058, 0.018, 0.02 , 0.001, 0.001],
#  [0.02 , 0.003, 0.015, 0.015, 0.08 , 0.036, 0.019, 0.005],
#  [0.004, 0.015, 0.018, 0.023, 0.04 , 0.071, 0.004, 0.017],
#  [0.009, 0.   , 0.014, 0.001, 0.022, 0.004, 0.043, 0.001],
#  [0.001, 0.01 , 0.015, 0.002, 0.006, 0.025, 0.001, 0.036]]
# )
# # We can't have P values that are 0. That breaks the KL divergence comp.
# # This is nothing fundemental, just a lazy KL-div implementation.
# P = norm(P + 1e-9, 1)

#P = np.kron(P, norm(np.array([[1, .1], [.1, 1]]), 1))
# Cool! It seems that if the distribution is mixed (kronecker
# product of different distributions), the optimal choice is to
# just focus on the easiest one of them, and our method automatically
# does just that!

print(P.round(3))
n, n = P.shape

#contour_plot(P)

# Find the largest 'm' such that the matrix is m,m contractive
print("Running binary search")
#m = noisy_binary_search(1, 2, method=scipy_minimize_single, verbose=True)
#print(f'Bin search suggest: {m}')
#m = noisy_binary_search(1, 2, method=boyd, reps=30, verbose=True)
m = one_sided_binary_search(1, 2, method=boyd, reps=100, verbose=True)
#m = dumb_descent(1, 2, boyd, verbose=True)
print(f'Boyd rw suggests: {m}')

# Simple test to see that our "single" version gives the same result.
# print(scipy_minimize_single(P, m, m), scipy_minimize(P, m, m))
# assert np.isclose(scipy_minimize_single(P, m, m), scipy_minimize(P, m, m))


print('Computing rho vals')
rho_q, rho_u = calc_rho(m, m)
print(f'{rho_q=}, {rho_u=}')

# We run some power iterations with the critical norm we found.
# curve(P, m, m)

recreate_Q(P, m)

print("Note, if the curve constant was close to 1, we got a good set of rho values on the critical path.")

