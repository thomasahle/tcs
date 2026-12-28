"""Build real cross-modal close pairs from big-ann Yandex Text-to-Image (10M, OOD).

Close pair = (text query embedding, its ground-truth nearest image embedding).
Query side: DSSM text embeddings.  Item side: SE-ResNeXt-101 image embeddings.
Two different encoders / modalities -> the canonical non-L2 test case.

Disk-frugal: the base is the 800GB base.1B.fbin, but base order is arbitrary, so
we Range-fetch only the first PREFIX rows and keep queries whose top-1 GT neighbour
falls inside that prefix.  Everything is cached under /tmp/t2i.
"""

import os
import urllib.request
from pathlib import Path

import numpy as np

from prescreen import prescreen

CACHE = Path("/tmp/t2i")
CACHE.mkdir(exist_ok=True)

BASE_URL = "https://storage.yandexcloud.net/yandex-research/ann-datasets/T2I/base.1B.fbin"
QS_URL = "https://storage.yandexcloud.net/yandex-research/ann-datasets/T2I/query.public.100K.fbin"
GT_URL = "https://dl.fbaipublicfiles.com/billion-scale-ann-benchmarks/GT_10M/text2image-10M"

DIM = 200
PREFIX = 2_000_000          # base rows to fetch (~1.6 GB at 800 B/row)


def _download(url, path, byte_range=None):
    if path.exists() and path.stat().st_size > 0:
        print(f"  cached {path.name} ({path.stat().st_size/1e6:.0f} MB)")
        return
    req = urllib.request.Request(url)
    if byte_range:
        req.add_header("Range", f"bytes={byte_range[0]}-{byte_range[1]}")
    print(f"  downloading {path.name} ...")
    with urllib.request.urlopen(req, timeout=120) as r, open(path, "wb") as f:
        while chunk := r.read(1 << 20):
            f.write(chunk)
    print(f"  got {path.name} ({path.stat().st_size/1e6:.0f} MB)")


def read_fbin(path, dim=DIM):
    """Read an .fbin (8-byte n,d header then float32 rows).  Trust file size for
    row count -- a Range-fetched prefix keeps the original (huge) header n."""
    nbytes = path.stat().st_size - 8
    n = nbytes // (dim * 4)
    v = np.fromfile(path, dtype=np.float32, count=8 // 4 + n * dim)[2:]
    return v.reshape(n, dim)


def read_gt_indices(path):
    """big-ann knn result: (n,K) uint32 header, then n*K int32 idx, then float32 dist."""
    n, k = np.fromfile(path, dtype=np.uint32, count=2)
    I = np.fromfile(path, dtype=np.int32, count=8 // 4 + n * k)[2:].reshape(n, k)
    return I


def main():
    print("Fetching T2I-10M (OOD) files:")
    _download(QS_URL, CACHE / "query.100K.fbin")
    _download(GT_URL, CACHE / "gt.10M.bin")
    _download(BASE_URL, CACHE / f"base.{PREFIX//10**6}M.fbin",
              byte_range=(0, 8 + PREFIX * DIM * 4 - 1))

    queries = read_fbin(CACHE / "query.100K.fbin")
    base = read_fbin(CACHE / f"base.{PREFIX//10**6}M.fbin")
    gt = read_gt_indices(CACHE / "gt.10M.bin")
    print(f"\nqueries {queries.shape}, base prefix {base.shape}, gt {gt.shape}")

    nn = gt[:, 0]                              # top-1 image neighbour per query
    keep = nn < base.shape[0]                  # neighbour available in our prefix
    Xq = queries[keep]
    Xu = base[nn[keep]]
    print(f"usable close pairs: {keep.sum()} / {len(queries)}")

    r_lin, r_hgr, gain = prescreen(Xq, Xu, n_features=512, seed=0)
    g = f"{gain:.2f}" if np.isfinite(gain) else "inf"
    print("\n=== T2I-10M (text->image, cross-modal OOD) ===")
    print(f"  r_lin (cosine ceiling) = {r_lin:.3f}")
    print(f"  r_HGR (theory ceiling) = {r_hgr:.3f}")
    print(f"  predicted gain         = {g}")

    np.savez(CACHE / "t2i_pairs.npz", Xq=Xq, Xu=Xu)
    print(f"\nsaved pairs -> {CACHE/'t2i_pairs.npz'}")


if __name__ == "__main__":
    main()
