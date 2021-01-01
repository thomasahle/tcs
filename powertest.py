import numpy as np
from matplotlib import pyplot as plt
import scipy.optimize as opt
import scipy
def scipy_minimize(P, p, q, verbose=False):
    n, _ = P.shape
    P1 = P.sum(axis=1)
    P2 = P.sum(axis=0)
    def inner(fg):
        f, g  = fg[:n], fg[n:]
        fn = (P1 @ np.abs(f)**p)**(1/p)
        gn = (P2 @ np.abs(g)**q)**(1/q)
        y = f @ P @ g / fn / gn
        #print(y)
        return -y
    #x0 = np.abs(np.random.randn(2*n))
    #res = opt.minimize(inner, x0, method='Nelder-Mead')
    #print(-res.fun)
    #res = opt.minimize(inner, x0, method='Powell')
    #print(-res.fun)
    best = 0
    best_res = None
    for _ in range(10):
        #f = np.array([1]*n)
        #g = np.array([1]*n)
        #f, g = it(P, f, g, p, q)
        #f = norm(np.abs(np.random.randn(n)), p, mu=P1)
        #g = norm(np.abs(np.random.randn(n)), q, mu=P2)
        f = P1 * np.abs(np.random.randn(n))
        g = P2 * np.abs(np.random.randn(n))
        #for _ in range(1):
            #f, g = it(P, f, g, p, q)
        x0 = np.hstack((f, g))
        #x0 = np.abs(np.random.randn(2*n))**2
        res = opt.minimize(inner, x0)
        #print(inner(x0), -res.fun)
        if best < -res.fun:
            best = -res.fun
            best_res = res
    #res = opt.basinhopping(inner, x0)
    #print(-res.fun)
    if verbose:
        print(best_res)
    return best

def scipy_minimize_DP(P, p, q, verbose=False):
    n, _ = P.shape
    P1 = P.sum(axis=1)
    P2 = P.sum(axis=0)
    def inner(Q):
        #Q1, Q2 = Q[:n], Q[n:]
        Q1, Q2 = Q, Q
        Q = np.reshape(Q1, (n,1)) @ np.reshape(Q2, (1,n))
        Q = norm(np.exp(np.log(P)+Q), 1)
        #Q = norm(np.abs(Q.reshape(n, n)), 1)
        Q1 = Q.sum(axis=1)
        Q2 = Q.sum(axis=0)
        d1 = np.sum(scipy.special.rel_entr(Q1, P1))
        d2 = np.sum(scipy.special.rel_entr(Q2, P2))
        d = np.sum(scipy.special.rel_entr(Q, P))
        if np.isinf(d1) or np.isinf(d2) or np.isinf(d):
            return np.inf
        return d/(d1/p + d2/q)

    # Take the minimum of smoe random starting points
    best = 10
    best_res = None
    for _ in range(100):
        #x0 = np.reshape(P,n**2) * np.exp(np.random.randn(n**2))
        #x0 = np.random.randn(n**2)
        #x0 = np.log(np.reshape(P,n**2)) + np.random.randn(n**2)
        #x0 = np.log(np.reshape(P,n**2)) + np.reshape(np.random.randn(n,1)@np.random.randn(1,n),n**2)/10
        #x0 = np.random.randn(2*n)
        x0 = np.random.randn(n)
        #x0 = np.hstack((x0,x0))
        #x0 = np.log(np.reshape(P,n**2)) + np.random.laplace(size=n**2)
        #x0 = np.log(np.reshape(P,n**2)) + np.reshape(np.random.laplace(size=(n,1)) @ np.random.laplace(size=(1,n)), n**2)/10
        res = opt.minimize(inner, x0)
        if res.fun < best:
            best = res.fun
            best_res = res

    #x0 = np.reshape(np.exp(n*P), n**2)
    #x0 = np.ones(n**2)
    #res = opt.minimize(inner, x0)
    if verbose:
        print(best_res)
    return best_res

def scipy_minimize_DP_2step(P, p, q, verbose=False):
    n, _ = P.shape
    P1 = P.sum(axis=1)
    P2 = P.sum(axis=0)
    def inner(qs):
        Q1, Q2 = qs[:n], qs[n:]
        def inner2(Q):
            # Fix Q to have Q1,Q2 as marginals
            # Or maybe just add some regularization term...
            pass
        Q = 
        Q = np.reshape(Q1, (n,1)) @ np.reshape(Q2, (1,n))
        Q = norm(np.exp(np.log(P)+Q), 1)
        #Q = norm(np.abs(Q.reshape(n, n)), 1)
        Q1 = Q.sum(axis=1)
        Q2 = Q.sum(axis=0)
        d1 = np.sum(scipy.special.rel_entr(Q1, P1))
        d2 = np.sum(scipy.special.rel_entr(Q2, P2))
        d = np.sum(scipy.special.rel_entr(Q, P))
        if np.isinf(d1) or np.isinf(d2) or np.isinf(d):
            return np.inf
        return d/(d1/p + d2/q)

    # Take the minimum of smoe random starting points
    best = 10
    best_res = None
    for _ in range(100):
        #x0 = np.reshape(P,n**2) * np.exp(np.random.randn(n**2))
        #x0 = np.random.randn(n**2)
        #x0 = np.log(np.reshape(P,n**2)) + np.random.randn(n**2)
        #x0 = np.log(np.reshape(P,n**2)) + np.reshape(np.random.randn(n,1)@np.random.randn(1,n),n**2)/10
        #x0 = np.random.randn(2*n)
        x0 = np.random.randn(n)
        #x0 = np.hstack((x0,x0))
        #x0 = np.log(np.reshape(P,n**2)) + np.random.laplace(size=n**2)
        #x0 = np.log(np.reshape(P,n**2)) + np.reshape(np.random.laplace(size=(n,1)) @ np.random.laplace(size=(1,n)), n**2)/10
        res = opt.minimize(inner, x0)
        if res.fun < best:
            best = res.fun
            best_res = res

    #x0 = np.reshape(np.exp(n*P), n**2)
    #x0 = np.ones(n**2)
    #res = opt.minimize(inner, x0)
    if verbose:
        print(best_res)
    return best_res


def norm(x, p, mu=None):
    if mu is None:
        return x / np.sum(np.abs(x)**p)**(1/p)
    return x / (mu @ np.abs(x)**p)**(1/p)

def it(P, f, g, p, q):
    #f2 = (P @ g)**(1/(p-1))
    #g2 = (f2 @ P)**(1/(q-1))
    f2, g2 = (P @ g)**(1/(p-1)), (f @ P)**(1/(q-1))
    P1 = P.sum(axis=1)
    P2 = P.sum(axis=0)
    return norm(f2, p, mu=P1), norm(g2, q, mu=P2)

def curve(P, p, q):
    #np.random.seed(123124)
    if 1/p+1/q <= 1:
        print('Warning: You are in the Holder area')

    n, _ = P.shape
    P1 = P.sum(axis=1)
    P2 = P.sum(axis=0)

    best = 0
    bestfg = ()
    for _ in range(100):
        f = norm(np.abs(np.random.randn(n)), p, mu=P1)
        g = norm(np.abs(np.random.randn(n)), q, mu=P2)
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
    print('best', best)
    print(bestfg)
    plt.show()
def test(n, p, q):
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
#if True:
if False:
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
#print(test(10, 2, 3.1))
#curve(100, 1.15, 1.27)
np.random.seed(23425)
n = 10
P = norm(np.exp(np.random.randn(n,n)),1)
P = norm(P+P.T,1) 

print("Running binary search")
lo, hi = 1, 2
for _ in range(20):
    m = (lo + hi) / 2
    c = scipy_minimize(P, m, m)
    print(m, c)
    if c > 1:
        # m is too small
        #lo = m
        # Somewhat more careful binary search, due to noise
        lo = (2*lo + hi)/3
    else:
        #hi = m
        hi = (lo + 2*hi)/3
print(f'Got: {(lo+hi)/2}')

print('Running DP method')
res = scipy_minimize_DP(P, 1, 1)
rat = res.fun
print(f'Got: {1/rat}')

print(np.log(P))
#Q = norm(np.abs(res.x.reshape(n, n)), 1)
#Q = norm(np.exp(res.x.reshape(n, n)), 1)
#q1, q2 = res.x[:n], res.x[n:]
q1, q2 = res.x, res.x
Q = norm(np.exp(np.log(P) + np.outer(q1, q2)), 1)
print(np.log(Q))
print(P/Q)
print(np.log(P/Q))
print(Q*np.log(P/Q))


#plt.imshow(np.log(P).reshape(n,n))
#plt.show()
#plt.imshow(res.x.reshape(n,n))
#plt.show()
plt.imshow(np.log(Q/P))
plt.show()

print(np.linalg.eigvals(np.log(Q/P)))


p = q = 1/rat

# In the optimum we might as well pick the uniform distribution,
# since anything is equally good.
# but that shouldn't trick us to thinking that this is
# the only vector we should be considering in general
scipy_minimize(P, p, q, verbose=True)
curve(P, p, q)
