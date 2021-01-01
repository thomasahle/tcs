import numpy as np

def test(alpha, Delta):
    xs = np.random.randn(Delta)
    zs = np.random.randn(Delta)
    ys = xs * alpha + zs * (1-alpha**2)**.5
    ma = np.exp(np.max([xs, ys], axis=0)).sum()
    mi = np.exp(np.min([xs, ys], axis=0)).sum()
    return mi / ma

def test2(alpha, Delta):
    xs = np.random.randn(Delta)
    zs = np.random.randn(Delta)
    ys = xs * alpha + zs * (1-alpha**2)**.5
    dist1 = np.exp(xs)
    dist2 = np.exp(ys)
    #ma = np.exp(np.max([xs, ys], axis=0)).sum()
    #mi = np.exp(np.min([xs, ys], axis=0)).sum()

    iis = np.argsort(dist2/dist1)
    jp, sx, sy = 0, 0, np.sum(dist2)
    for i in iis:
        sx += dist1[i]
        sy -= dist2[i]
        jp += 1/(sx/dist1[i] + sy/dist2[i])
    return jp

from math import exp, erfc, pi
import matplotlib.pyplot as plt
rs = np.linspace(.7,1)
reps = 100
#for r in [-1,0,1]:
#    print(sum(test(r) for _ in range(reps))/reps)
#for r in [-1,0,1]:
#    print(sum(test2(r) for _ in range(reps))/reps)
for Delta in [10,100,1000,10000]:
    reps = 10**4 // Delta
    plt.plot(rs, [sum(test(r, Delta) for _ in range(reps))/reps for r in rs], label=f'j, D{Delta}')
    plt.plot(rs, [sum(test2(r, Delta) for _ in range(reps))/reps for r in rs], label=f'j2, D{Delta}')
plt.plot(rs, [exp(-(1-r)**.5 * 2/pi**.5) for r in rs], label='e^(-(1-r)^.5 * 2/pi^.5)')
plt.plot(rs, [erfc((1-r)**.5/2**.5) for r in rs], label='erfc((1-r)^.5/2^.5)')
#plt.plot(rs, [exp(-2*(1-r)) for r in rs], label='e^(-2(1-r))')
#plt.plot(rs, [erfc((1-r)) for r in rs], label='erfc((1-r))')
plt.legend()
plt.show()
