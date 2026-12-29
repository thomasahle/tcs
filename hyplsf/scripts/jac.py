import numpy as np
import matplotlib.pyplot as plt

d = 100
Delta = 100

def gen_xs():
    xs = np.random.randn(Delta, d)
    xs /= np.linalg.norm(xs, axis=1)[:, np.newaxis]
    return xs

def test(xs, alpha):
    c1 = np.random.randn(d)
    c1 /= np.linalg.norm(c1)
    c2 = np.random.randn(d)
    c2 -= c1 @ c2 * c1
    c2 /= np.linalg.norm(c2)
    p1 = c1
    p2 = p1 * alpha + (1-alpha**2)**.5 * c2

    p2 = p1*alpha + np.random.randn(d)*(1-alpha**2)**.5
    dist1 = np.exp(xs @ p1)
    dist2 = np.exp(xs @ p2)

    indep = (dist1 @ dist2) / np.sum(dist1) / np.sum(dist2)

    maxp = int(np.argmax(dist1) == np.argmax(dist2))

    j =   sum(min(d1, d2) for d1, d2 in zip(dist1, dist2)) \
        / sum(max(d1, d2) for d1, d2 in zip(dist1, dist2))

    #jp = sum(1/sum(max(dist1[j]/dist1[i], dist2[j]/dist2[i]) for j in range(Delta)) for i in range(Delta))
    # Linear time JP
    iis = np.argsort(dist2/dist1)
    jp, sx, sy = 0, 0, np.sum(dist2)
    for i in iis:
        sx += dist1[i]
        sy -= dist2[i]
        jp += 1/(sx/dist1[i] + sy/dist2[i])
    return maxp, j, jp

alphas = np.linspace(-1,1)
idps = [0] * len(alphas)
js = [0] * len(alphas)
jps = [0] * len(alphas)
sds = [0] * len(alphas)
reps = 1000
for _ in range(reps):
    xs = gen_xs()
    for i, a in enumerate(alphas):
        idp, j, jp = test(xs, a)
        idps[i] += idp
        js[i] += j
        jps[i] += jp
        sds[i] += 2*j/(1+j)
for i in range(len(alphas)):
    idps[i] /= reps
    js[i] /= reps
    jps[i] /= reps
    sds[i] /= reps
plt.plot(alphas, idps, label='idp')
plt.plot(alphas, js, label='j')
plt.plot(alphas, jps, label='jp')
plt.plot(alphas, sds, label='sd')
plt.legend()
plt.show()

