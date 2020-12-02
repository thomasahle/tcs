import numpy as np
from matplotlib import pyplot as plt
def norm(x, p):
    return x / np.sum(np.abs(x)**p)**(1/p)
def it(P, f, g, p, q):
    f2 = (P @ g)**(1/(p-1))
    g2 = (f2 @ P)**(1/(q-1))
    return norm(f2,p), norm(g2,q)
def curve(n, p, q):
    for _ in range(1):
        P = norm(np.abs(np.random.randn(n,n)),1)
        for _ in range(100):
            f = norm(np.abs(np.random.randn(n)+0),p)
            g = norm(np.abs(np.random.randn(n)+0),q)
            xs = range(20)
            ys = []
            for _ in xs:
                y = f @ P @ g
                ys.append(y)
                f, g = it(P, f, g, p, q)
            plt.plot(xs, ys)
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
curve(100, 1.15, 1.27)

