"""Does ONE test pair (f, g) certify that the condensed mixture is the adversary's optimum?

For theta and V = V0(theta) on the boundary of HC(P0), take the extremal f = (1, x) and
g = (Tf)^(r'-1).  The pair gives the bound  Z(p,q) <= B(p,q) for every 2x2 law.  The dual
certificate wanted is  B(p,q) <= lu*p + lq*q + mu*p*q  on [0,1]^2 with mu >= 0 and equality
at (0,0) and (p0,q0).
"""
import sys, math
import numpy as np
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import compute_gapss_frontier as G
import gapss_condensed as C

def single_test_certificate(inst, theta):
    p0, q0, z0 = C.condensed_law(*inst)
    V = C.v_ind(p0, q0, z0, theta)
    rp, s = 1 / (1 - theta), 1 / (1 - theta + V)
    r = 1 / theta
    c1, c0 = z0 / q0, (p0 - z0) / (1 - q0)
    lx = np.linspace(-16, 16, 64001)
    with np.errstate(divide="ignore"):
        la0 = np.logaddexp(np.log(1 - c0), np.log(c0) + lx)
        la1 = np.logaddexp(np.log(1 - c1), np.log(c1) + lx)
    gap = np.logaddexp(math.log1p(-q0) + rp * la0, math.log(q0) + rp * la1) / rp \
        - np.logaddexp(math.log1p(-p0), math.log(p0) + s * lx) / s
    gap[np.abs(lx) < 0.05] = -1  # exclude the trivial constant test
    k = int(np.argmax(gap)); x = math.exp(lx[k])
    # the indicator test is the limit x -> infinity
    g0, g1 = (1 + c0 * (x - 1)) ** (rp - 1), (1 + c1 * (x - 1)) ** (rp - 1)
    df, dg = x - 1, g1 - g0
    def B(p, q):
        return (((1 - p) + p * x ** s) ** (1 / s) * ((1 - q) * g0 ** r + q * g1 ** r) ** (1 / r)
                - g0 - p * df * g0 - q * dg) / (df * dg)
    h = 1e-6
    b = B(p0, q0); bp = (B(p0 + h, q0) - B(p0 - h, q0)) / (2 * h); bq = (B(p0, q0 + h) - B(p0, q0 - h)) / (2 * h)
    mu = (p0 * bp + q0 * bq - b) / (p0 * q0); lu = bp - mu * q0; lq = bq - mu * p0
    P, Q = np.meshgrid(np.linspace(0, 1, 801), np.linspace(0, 1, 801), indexing="ij")
    raw = B(P, Q) - (lu * P + lq * Q + mu * P * Q)
    # Z <= min(p, q) always (z is a probability), and Z <= p^(1/s) q^(1/r) (indicator test)
    viol = np.minimum(np.minimum(B(P, Q), np.minimum(P, Q)), P ** (1 / s) * Q ** (1 / r)) - (lu * P + lq * Q + mu * P * Q)
    rawmax = raw.max()
    i = np.unravel_index(np.argmax(viol), viol.shape)
    wq, wu, w1, w2 = inst
    dual = lu * wu + lq * wq + mu * w2
    return dict(V=V, x=x, gap=gap[k], Bz=b - z0, mu=mu, lu=lu, lq=lq, maxviol=viol[i], at=(P[i], Q[i]), dual_minus_w1=dual - w1, rawmax=rawmax)

insts = {"sparse bench": G.BENCHMARK_PANELS["panel_a"], "subset bench": G.BENCHMARK_PANELS["panel_b"],
         "J(.9,.1)": C.jaccard_instance(.001, .9, .1), "J(.5,.1)": C.jaccard_instance(.001, .5, .1),
         "J(.5,.25)": C.jaccard_instance(.001, .5, .25), "J(.3,.02)": C.jaccard_instance(.001, .3, .02),
         "J(.5,.1) w=.05": C.jaccard_instance(.05, .5, .1)}
for name, inst in insts.items():
    print(name, inst)
    for theta in (0.15, 0.35, 0.5, 0.6, 0.75, 0.9):
        c = single_test_certificate(inst, theta)
        print("  theta %.2f V %.4f x* %9.3g  tight %+.1e  mu %+.3e  lu %+.3f lq %+.3f | one test %+.1e | with z<=min(p,q), indicator %+.1e at (%.3f,%.3f)" % (
            theta, c["V"], c["x"], c["Bz"], c["mu"], c["lu"], c["lq"], c["rawmax"], c["maxviol"], *c["at"]))
