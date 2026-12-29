"""Numerical hypercontractivity test for a general finite joint law, and V_theta.

A multi-start search for a test function f with ||T f||_{r'} > ||f||_s.  A violation
that is found is real; "no violation found" is numerical.  So `v_theta` can only
overestimate sup{V : (1/theta, 1/(1 - theta + V)) in HC(P)}.

Usage (from `scripts/`):
    python hc_general_check.py      # BLOSUM62, about 15 s
"""
import sys, math, time
import numpy as np
from scipy.optimize import minimize

class Law:
    def __init__(self, P, seed=0):
        self.P = P / P.sum()                      # rows: data symbol a, columns: query symbol b
        self.pu, self.pq = self.P.sum(1), self.P.sum(0)
        self.cond = self.P / self.pq              # cond[a, b] = P(a | b)
        self.rng = np.random.default_rng(seed)
        M = self.P / np.sqrt(np.outer(self.pu, self.pq))
        U, S, Vt = np.linalg.svd(M)
        self.sing = S
        self.dirs = (U / np.sqrt(self.pu)[:, None]).T     # candidate directions for f
    def gap(self, phi, rp, s):
        """log||Tf||_{r'} - log||f||_s for f = exp(phi), and its gradient in phi."""
        phi = phi - phi.max()
        f = np.exp(phi)
        tf = f @ self.cond                                  # (Tf)(b)
        A = (self.pq * tf ** rp).sum(); B = (self.pu * f ** s).sum()
        val = math.log(A) / rp - math.log(B) / s
        g = (self.cond * (self.pq * tf ** (rp - 1))).sum(1) * f / A - self.pu * f ** s / B
        return val, g
    def hc_violation(self, rp, s, starts=40):
        """Largest gap found (0 means no violating test function was found)."""
        if self.sing[1] ** 2 > (s - 1) / (rp - 1) + 1e-12:
            return 1.0
        best = 0.0
        n = len(self.pu)
        cands = []
        for k in range(1, min(n, 6)):
            for c in (0.3, 1.0, 3.0, -0.3, -1.0, -3.0):
                cands.append(c * self.dirs[k])
        for a in range(n):
            for c in (2.0, 6.0, -2.0):
                v = np.zeros(n); v[a] = c; cands.append(v)
        while len(cands) < starts + 100:
            cands.append(self.rng.normal(size=n) * self.rng.choice([0.5, 2.0, 5.0]))
        for phi0 in cands:
            res = minimize(lambda x: tuple(-t for t in self.gap(x, rp, s)), phi0, jac=True, method="L-BFGS-B",
                           options={"maxiter": 200})
            best = max(best, -res.fun)
            if best > 1e-9:
                return best
        return best
    def v_theta(self, theta):
        lo, hi = 0.0, theta
        for _ in range(26):
            mid = (lo + hi) / 2
            if self.hc_violation(1 / (1 - theta), 1 / (1 - theta + mid)) <= 1e-9:
                lo = mid
            else:
                hi = mid
        return (lo + hi) / 2

if __name__ == "__main__":
    import protein_seeds as PS
    q, lam = PS.target_frequencies()
    law = Law(q)
    # sanity check on a binary symmetric law: V(theta) has a closed form
    k = 0.5; bsc = Law(np.array([[(1 + k) / 4, (1 - k) / 4], [(1 - k) / 4, (1 + k) / 4]]))
    th = 2 / 3
    print("BSC(0.5) check: V(2/3) = %.4f, closed form %.4f" % (bsc.v_theta(th), th * (1 - th) * (1 - k * k) / ((1 - th) + k * k * th)))
    t0 = time.time()
    vals = []
    for theta in (0.3, 0.4, 0.45, 0.5, 0.55, 0.6, 0.7):
        v = law.v_theta(theta)
        vals.append((v, theta))
        print("theta %.2f: V_HC = %.4f   (%.0fs)" % (theta, v, time.time() - t0), flush=True)
    print("max over theta (lower bound on the balanced exponent of any list-of-points structure): %.4f at theta %.2f" % max(vals))
