import numpy as np
from matplotlib import pyplot as plt
import scipy.optimize as opt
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
    T = P / PX.reshape(-1,1)
    # Hopefully this multiplies onto the rows
    f, g = np.random.randn(n), np.random.randn(n)
    assert np.isclose(f @ P @ g, (PX * f) @ T @ g)
    pm = p/(p-1) # The Hoelder converse
    def inner(g):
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
            Q0 = np.outer(x, y)
        else:
            Q0 = np.reshape(x, (n, n))
        #Q = np.exp(logP + Q0)
        Q = np.exp(Q0)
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
    best = np.inf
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
        if res.success and res.fun < best:
            best = res.fun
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

    # f2 = (P @ g / PX)**(1/(p-1))
    # # For some reason f2 here is _much_ better than f
    # g2 = (f2 @ P / PY)**(1/(q-1))

    f2 = (P @ np.abs(g) / PX)**(1/(p-1)) * np.sign(g)
    # For some reason f2 here is _much_ better than f
    g2 = (np.abs(f2) @ P / PY)**(1/(q-1)) * np.sign(f2)
    return norm(f2, p, mu=PX), norm(g2, q, mu=PY)

def boyd(P, p, q, its=10, reps=30):
    best = 0
    for _ in range(reps):
        #f = norm(np.random.randn(n), p, mu=P.sum(axis=1))
        #g = norm(np.random.randn(n), q, mu=P.sum(axis=0))
        # We can assume that f and g are non-negative
        f = norm(np.exp(np.random.randn(n)), p, mu=P.sum(axis=1))
        g = norm(np.exp(np.random.randn(n)), q, mu=P.sum(axis=0))
        for _ in range(its):
            f, g = it(P, f, g, p, q)
            best = max(f @ P @ g, best)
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
        xs = range(20)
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
    ax.set_title('Filled Contours Plot')
    #ax.set_xlabel('x (cm)')
    ax.set_ylabel('y (cm)')
    plt.show()

def noisy_binary_search(lo=1, hi=2, method=scipy_minimize_single):
    for _ in range(20):
        m = (lo + hi) / 2
        #c = scipy_minimize(P, m, m)
        #c = scipy_minimize_single(P, m, m)
        c = method(P, m, m)
        print(m, c)
        if c > 1:
            # m is too small
            # Somewhat more careful binary search, due to noise
            # TODO: Can you really do noise robust binary search like this?
            lo = (2*lo + hi)/3
        else:
            hi = (lo + 2*hi)/3
    return m

def dumb_descent(lo, hi, method=boyd):
    mid = (lo + hi)/2
    step = (hi - lo)/10
    for _ in range(100):
        c = method(P, mid, mid)
        print(mid, c)
        if c >= 1:
            mid -= step
        else:
            mid += step
        step *= .99
    return mid

# Make a positive matrix
#np.random.seed(23425)
n = 5
P = norm(np.abs(np.random.randn(n,n)), 1)
# Make it symmetric?
#P = norm(P+P.T, 1)

#contour_plot(P)

# Find the largest 'm' such that the matrix is m,m contractive
print("Running binary search")
m = noisy_binary_search(1, 2, method=scipy_minimize_single)
print(f'Bin search suggest: {m}')
#m2 = dumb_descent(1, 2, boyd)
#print(f'Boyd rw suggests: {m2}')

# Simple test to see that our "single" version gives the same result.
# print(scipy_minimize_single(P, m, m), scipy_minimize(P, m, m))
# assert np.isclose(scipy_minimize_single(P, m, m), scipy_minimize(P, m, m))


print('Running DP method')
rat, Q = scipy_minimize_DP(P, m, m, rank1=False)
print(f'Got: {1/rat} with full rank')
#Q0 = np.log(Q) - np.log(P)
#uhs, svs, vhs = np.linalg.svd(Q0)
#print(f'{svs=}')
#print(uhs)
#print(vhs)
#plt.imshow(Q0)
#plt.show()

_, f, g = scipy_minimize(P, m, m, return_fg=True)
f = norm(f, m, P.sum(axis=1))
g = norm(g, m, P.sum(axis=0))
# The optimal QX and QY distributions for the algorithm are just f and g
QX = f**m * P.sum(axis=1)
QY = g**m * P.sum(axis=0)
print()
print(f'{QX=}')
print(f'{Q.sum(axis=1)=}')
print()
print(f'{QY=}')
print(f'{Q.sum(axis=0)=}')

print('Is this Q?')
print('New', norm(np.outer(f**m, g**m) * P, 1))
print('Q', Q)

# We run some power iterations with the critical norm we found.
curve(P, m, m)


