"""Phase-0 pre-screen: how much close/far correlation does an L2/inner-product
retriever leave on the table?

For a dataset we have *close pairs* (q, u+) of embeddings (query side and item
side).  An inner-product / cosine retriever can only exploit the *linear*
canonical correlation between the two sides.  The PDP theory says the achievable
LSF exponent is governed by the Hirschfeld--Gebelein--Renyi *maximal*
correlation, i.e. the best correlation over arbitrary nonlinear f, g.

So the cheap predictor of "will a theory-given space beat the L2 monoculture
here?" is the ratio

    gain = r_HGR / r_lin

  r_lin : top linear canonical correlation (what cosine can use)
  r_HGR : maximal correlation, estimated with random Fourier features

gain ~ 1  -> L2 is already optimal here (e.g. jointly Gaussian); expect a tie.
gain >> 1 -> nonlinear coupling cosine cannot see; PDP predicted to win.

This module is metric-only.  It is validated below on synthetic distributions
where the answer is known; real embedding arrays plug in via `prescreen(Xq, Xu)`.
"""

import argparse
from pathlib import Path

import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parent


# --------------------------------------------------------------------------
# Regularised canonical correlation
# --------------------------------------------------------------------------
def _inv_sqrt(C, reg):
    """Symmetric inverse square root of a PSD matrix with ridge `reg`."""
    w, V = np.linalg.eigh(C)
    w = np.clip(w, 0.0, None) + reg
    return (V / np.sqrt(w)) @ V.T


def top_canonical_correlation(X, Y, reg=1e-3, split=0.5, seed=0):
    """Largest canonical correlation between feature matrices X, Y, estimated
    *out-of-sample* to remove the optimistic bias of high-dimensional CCA.

    X : (n, p), Y : (n, q).  Returns a scalar in [0, 1].

    The canonical directions are fit on a train split and their correlation is
    measured on a held-out split.  Overfit directions (e.g. spurious alignment
    found among many random features on independent data) do not reproduce
    out-of-sample, so the null collapses to ~0 as it should.  Centring removes
    the constant direction, so this is the maximal correlation restricted to the
    span of the supplied features -- linear features give r_lin, random-Fourier
    features give the r_HGR estimate.
    """
    rng = np.random.default_rng(seed)
    perm = rng.permutation(X.shape[0])
    ntr = X.shape[0] // 2 if split == 0.5 else int(X.shape[0] * split)
    tr, te = perm[:ntr], perm[ntr:]

    mux, muy = X[tr].mean(0), Y[tr].mean(0)
    Xtr, Ytr = X[tr] - mux, Y[tr] - muy
    Cxx = Xtr.T @ Xtr / ntr
    Cyy = Ytr.T @ Ytr / ntr
    Cxy = Xtr.T @ Ytr / ntr
    rx = reg * np.trace(Cxx) / Cxx.shape[0]
    ry = reg * np.trace(Cyy) / Cyy.shape[0]
    Wx, Wy = _inv_sqrt(Cxx, rx), _inv_sqrt(Cyy, ry)
    U, _, Vt = np.linalg.svd(Wx @ Cxy @ Wy)
    a, b = Wx @ U[:, 0], Wy @ Vt[0]          # top canonical directions (train)

    p = (X[te] - mux) @ a                    # project held-out split
    q = (Y[te] - muy) @ b
    p, q = p - p.mean(), q - q.mean()
    denom = np.sqrt((p @ p) * (q @ q))
    corr = (p @ q) / denom if denom > 0 else 0.0
    return float(np.clip(corr, 0.0, 1.0))


def _median_bandwidth(X, sample=1000, rng=None):
    rng = rng or np.random.default_rng(0)
    idx = rng.choice(X.shape[0], size=min(sample, X.shape[0]), replace=False)
    Xs = X[idx]
    # squared pairwise distances via ||x||^2 + ||y||^2 - 2 x.y  (no (n,n,d) tensor)
    G = Xs @ Xs.T
    sq = np.diag(G)[:, None] + np.diag(G)[None, :] - 2 * G
    med = np.median(sq[sq > 1e-12])
    return med if med > 0 else 1.0


def random_fourier_features(X, n_features=512, bandwidth=None, rng=None):
    """Gaussian-kernel random Fourier features.  Approximates the RKHS in which
    linear CCA recovers the kernel maximal correlation (a lower bound on HGR)."""
    rng = rng or np.random.default_rng(0)
    n, d = X.shape
    if bandwidth is None:
        bandwidth = _median_bandwidth(X, rng=rng)
    W = rng.normal(scale=np.sqrt(2.0 / bandwidth), size=(d, n_features))
    b = rng.uniform(0, 2 * np.pi, size=n_features)
    return np.sqrt(2.0 / n_features) * np.cos(X @ W + b)


def prescreen(Xq, Xu, n_features=512, reg=1e-3, seed=0):
    """Return (r_lin, r_hgr, gain) for close pairs (Xq[i], Xu[i])."""
    rng = np.random.default_rng(seed)
    r_lin = top_canonical_correlation(Xq, Xu, reg=reg, seed=seed)
    Fq = random_fourier_features(Xq, n_features, rng=rng)
    Fu = random_fourier_features(Xu, n_features, rng=rng)
    r_hgr = top_canonical_correlation(Fq, Fu, reg=reg, seed=seed)
    # HGR >= linear always; clip guards estimator noise.
    r_hgr = max(r_hgr, r_lin)
    floor = 0.02                       # below this there is no retrievable signal
    if r_hgr < floor:
        gain = 1.0                     # nothing to exploit -> no advantage either way
    elif r_lin < floor:
        gain = float("inf")            # real structure that cosine is blind to
    else:
        gain = r_hgr / r_lin
    return r_lin, r_hgr, gain


# --------------------------------------------------------------------------
# Synthetic distributions with known answers (validation)
# --------------------------------------------------------------------------
def gaussian_pairs(n, dim=16, rho=0.6, seed=0):
    """Jointly Gaussian, per-coordinate correlation rho.  L2-native:
    maximal correlation == linear correlation == rho, so gain ~ 1."""
    rng = np.random.default_rng(seed)
    Z = rng.normal(size=(n, dim))
    E = rng.normal(size=(n, dim))
    Xq = Z
    Xu = rho * Z + np.sqrt(1 - rho ** 2) * E
    return Xq, Xu


def nonlinear_pairs(n, dim=16, noise=0.3, seed=0):
    """Even (quadratic) coupling: Xu carries Xq's *squared* coordinates.
    Linear correlation ~ 0, but maximal correlation is high -> gain >> 1.
    This is the regime cosine retrieval cannot see at all."""
    rng = np.random.default_rng(seed)
    Xq = rng.normal(size=(n, dim))
    Xu = (Xq ** 2 - 1.0) + noise * rng.normal(size=(n, dim))
    return Xq, Xu


def independent_pairs(n, dim=16, seed=0):
    """No relationship: both r_lin and r_hgr ~ 0 (sanity floor)."""
    rng = np.random.default_rng(seed)
    return rng.normal(size=(n, dim)), rng.normal(size=(n, dim))


SYNTHETIC = {
    "gaussian rho=0.3 (L2-native)": lambda n, s: gaussian_pairs(n, rho=0.3, seed=s),
    "gaussian rho=0.6 (L2-native)": lambda n, s: gaussian_pairs(n, rho=0.6, seed=s),
    "gaussian rho=0.9 (L2-native)": lambda n, s: gaussian_pairs(n, rho=0.9, seed=s),
    "quadratic coupling (non-L2)": lambda n, s: nonlinear_pairs(n, seed=s),
    "independent (null)": lambda n, s: independent_pairs(n, seed=s),
}


def run_synthetic(n=20000, seed=0):
    rows = []
    print(f"{'dataset':<32}{'r_lin':>8}{'r_HGR':>8}{'gain':>8}")
    print("-" * 56)
    for name, gen in SYNTHETIC.items():
        Xq, Xu = gen(n, seed)
        r_lin, r_hgr, gain = prescreen(Xq, Xu, seed=seed)
        rows.append((name, r_lin, r_hgr, gain))
        g = f"{gain:6.2f}" if np.isfinite(gain) else "   inf"
        print(f"{name:<32}{r_lin:8.3f}{r_hgr:8.3f}{g:>8}")
    return rows


def plot(rows, path):
    names = [r[0] for r in rows]
    gains = [min(r[3], 10) for r in rows]  # clip inf/large for display
    colors = ["#4c72b0" if g < 1.3 else "#c44e52" for g in gains]
    fig, ax = plt.subplots(figsize=(8, 3.2))
    ax.barh(names, gains, color=colors)
    ax.axvline(1.0, color="k", ls="--", lw=1, label="L2 optimal (gain=1)")
    ax.set_xlabel("predicted gain  r_HGR / r_lin   (>1 favours theory-given space)")
    ax.set_title("Phase-0 pre-screen (synthetic validation)")
    ax.legend(loc="lower right", fontsize=8)
    fig.tight_layout()
    fig.savefig(path, dpi=130)
    print(f"\nsaved plot -> {path}")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--n", type=int, default=20000, help="samples per synthetic set")
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--npy", type=str, default=None,
                    help="optional .npz with arrays Xq, Xu (close pairs) for a real dataset")
    args = ap.parse_args()

    if args.npy:
        d = np.load(args.npy)
        r_lin, r_hgr, gain = prescreen(d["Xq"], d["Xu"], seed=args.seed)
        print(f"{args.npy}: r_lin={r_lin:.3f} r_HGR={r_hgr:.3f} gain={gain:.2f}")
        return

    rows = run_synthetic(args.n, args.seed)
    plot(rows, ROOT / "prescreen_synthetic.png")


if __name__ == "__main__":
    main()
