"""Pre-screen on real data with EXTERNAL ground truth (not inner-product NN) and
features NOT trained for retrieval -- the conditions under which a theory-given
space could actually beat the L2 monoculture.

Cases here (symmetric, so the current metric applies):
  * MNIST     : close pair = two images of the same digit (GT = class label),
                features = raw pixels (nobody linearised them for cosine).
  * MovieLens : close pair = a true (user, item) rating >= 4 (GT = the rating),
                features = raw co-rating profiles, target entry masked.

Staged separately (see notes at bottom of file):
  * Genomics k-mer counts  -- heaviest data + matches closed-form calibration.
  * Entailment / taxonomy  -- needs an ASYMMETRIC metric variant; the directional
                              L2 failure is invisible to symmetric correlation.
"""

import gzip
import io
import struct
import urllib.request
import zipfile
from pathlib import Path

import numpy as np

from prescreen import prescreen

CACHE = Path("/tmp/prescreen_real")
CACHE.mkdir(exist_ok=True)

MNIST = "https://storage.googleapis.com/cvdf-datasets/mnist/"
ML100K = "https://files.grouplens.org/datasets/movielens/ml-100k.zip"


def _fetch(url, path):
    if path.exists() and path.stat().st_size > 0:
        return path
    print(f"  downloading {path.name} ...")
    with urllib.request.urlopen(url, timeout=120) as r, open(path, "wb") as f:
        f.write(r.read())
    return path


def load_mnist():
    img = _fetch(MNIST + "train-images-idx3-ubyte.gz", CACHE / "mnist_x.gz")
    lab = _fetch(MNIST + "train-labels-idx1-ubyte.gz", CACHE / "mnist_y.gz")
    with gzip.open(img, "rb") as f:
        _, n, r, c = struct.unpack(">IIII", f.read(16))
        X = np.frombuffer(f.read(), np.uint8).reshape(n, r * c).astype(np.float64) / 255.0
    with gzip.open(lab, "rb") as f:
        f.read(8)
        y = np.frombuffer(f.read(), np.uint8)
    return X, y


def mnist_pairs(n_pairs=20000, seed=0):
    X, y = load_mnist()
    rng = np.random.default_rng(seed)
    by_class = [np.where(y == c)[0] for c in range(10)]
    classes = rng.integers(0, 10, size=n_pairs)
    ia = np.empty(n_pairs, int)
    ib = np.empty(n_pairs, int)
    for k, c in enumerate(classes):
        ia[k], ib[k] = rng.choice(by_class[c], 2, replace=False)
    return X[ia], X[ib]


def load_movielens():
    z = _fetch(ML100K, CACHE / "ml-100k.zip")
    with zipfile.ZipFile(z) as zf:
        raw = zf.read("ml-100k/u.data").decode()
    rows = [line.split("\t") for line in raw.strip().splitlines()]
    d = np.array([[int(u), int(i), int(r)] for u, i, r, _ in rows])
    nu, ni = d[:, 0].max(), d[:, 1].max()
    R = np.zeros((nu + 1, ni + 1))
    R[d[:, 0], d[:, 1]] = d[:, 2]
    return R[1:, 1:]            # drop the 0 index (1-indexed ids)


def movielens_pairs(n_pairs=30000, seed=0):
    R = load_movielens()
    rng = np.random.default_rng(seed)
    pos = np.argwhere(R >= 4)               # true positive (user, item) pairs
    sel = pos[rng.choice(len(pos), size=min(n_pairs, len(pos)), replace=False)]
    users, items = sel[:, 0], sel[:, 1]
    Xq = R[users].copy()                    # user's rating profile over items
    Xq[np.arange(len(sel)), items] = 0.0    # mask target -> no leakage
    Xu = R[:, items].T.copy()               # item's rating profile over users
    Xu[np.arange(len(sel)), users] = 0.0
    return Xq, Xu


CASES = {
    "MNIST (raw pixels, same-digit)": mnist_pairs,
    "MovieLens-100k (true rating>=4)": movielens_pairs,
}


def main():
    print(f"{'dataset':<34}{'r_lin':>8}{'r_HGR':>8}{'gain':>9}")
    print("-" * 59)
    for name, gen in CASES.items():
        Xq, Xu = gen()
        r_lin, r_hgr, gain = prescreen(Xq, Xu, n_features=512, seed=0)
        g = f"{gain:.2f}" if np.isfinite(gain) else "inf"
        print(f"{name:<34}{r_lin:8.3f}{r_hgr:8.3f}{g:>9}")


if __name__ == "__main__":
    main()
