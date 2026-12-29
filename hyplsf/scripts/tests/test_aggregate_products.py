"""Checks for `aggregate_products.py`: aggregates of O(1) Hamming distances.

Run from `scripts/`:  python -m pytest tests/test_aggregate_products.py
"""

from __future__ import annotations

from pathlib import Path
import sys

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import aggregate_products as agg  # noqa: E402


def test_some_atom_has_correlation_at_least_one_minus_one_over_c():
    for k, trials in ((2, 1500), (3, 400)):
        for name, (count, margin) in agg.check_random_mixtures(k=k, trials=trials, seed=7 + k).items():
            assert count > 20, name
            assert margin > -1e-9, (k, name, margin)


def test_cross_distances_and_aggregates_on_a_product_law():
    law = agg.product_law(agg.bsc(0.8), agg.bsc(0.6))        # parts at distances 0.1 and 0.2
    d = agg.cross_distances(law, 2)
    assert np.allclose(np.diag(d), [0.1, 0.2])
    assert np.allclose([d[0, 1], d[1, 0]], [0.5, 0.5])        # the two parts are independent
    assert abs(agg.AGGREGATES["max over matched pairs"](d) - 0.2) < 1e-12
    assert abs(agg.AGGREGATES["discrete Frechet"](d) - 0.2) < 1e-12
    assert abs(agg.AGGREGATES["Hausdorff"](d) - 0.2) < 1e-12
    assert abs(agg.AGGREGATES["sum over matched pairs"](d) - 0.3) < 1e-12


def test_frechet_uses_the_best_traversal():
    d = np.array([[0.1, 0.1, 0.9], [0.9, 0.2, 0.3], [0.9, 0.9, 0.1]])
    assert abs(agg.frechet(d) - 0.2) < 1e-12                  # (0,0) (0,1) (1,1) (2,2)
    assert abs(agg.frechet(d.T) - 0.2) < 1e-12


def test_correlation_model_has_an_atom_with_correlation_one_minus_one_over_c_squared():
    for k, trials in ((2, 1200), (3, 500)):
        for name, (count, margin) in agg.check_random_mixtures_euclidean(k=k, trials=trials, seed=3 + k).items():
            assert count > 20, name
            assert margin > -1e-9, (k, name, margin)


def test_lsh_lower_bound_for_max_products_is_respected_by_and_compositions():
    def collision(tau_a, tau_b, bits_a, bits_b):
        return ((1 + np.exp(-tau_a)) / 2) ** bits_a * ((1 + np.exp(-tau_b)) / 2) ** bits_b

    for r, c in ((0.1, 2.0), (0.05, 3.0), (0.2, 1.5), (0.02, 4.0)):
        tau_r, tau_cr = -np.log(1 - 2 * r), -np.log(1 - 2 * c * r)
        bound = agg.lsh_lower_bound(r, c)
        assert bound <= agg.and_of_bit_sampling(r, c) + 1e-12
        assert bound > 1 / (2 * c - 1)                         # data-dependent search is strictly better
        for bits_a in range(1, 25):
            for bits_b in range(0, 25):                        # unequal numbers of bits do not help
                p1 = collision(tau_r, tau_r, bits_a, bits_b)
                p2 = max(collision(tau_cr, 0.0, bits_a, bits_b), collision(0.0, tau_cr, bits_a, bits_b))
                if p2 < 1:
                    assert np.log(p1) / np.log(p2) >= bound - 1e-12
    assert agg.lsh_lower_bound(0.2, 1.5) == 1.0                # no LSH at all for c <= 2 - 2r
    assert abs(agg.lsh_lower_bound(0.001, 4.0, k=3) - 0.75) < 5e-3   # about k / c for small r
