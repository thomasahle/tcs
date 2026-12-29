"""Checks for the numbers of Figure `fig:minimax-game`."""

import math
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))

import gapss_condensed as C  # noqa: E402
import minimax_game_figure as M  # noqa: E402


def test_splits_are_valid_adversaries():
    wq, wu, w1, w2 = M.INSTANCE
    for split in M.SPLITS.values():
        close, far = M.check_split(split)
        assert abs(close - w1) < 1e-12 and far <= w2 + 1e-12
    # The best split spends the whole far budget; the other two do not.
    assert abs(M.check_split(M.BEST_SPLIT)[1] - w2) < 1e-12
    assert M.check_split(M.NO_SPLIT)[1] < w2 and M.check_split(M.CARELESS_SPLIT)[1] < w2


def test_values_printed_in_the_figure():
    assert abs(M.split_value(M.NO_SPLIT)[0] - 0.6634) < 2e-4
    value, parts = M.split_value(M.CARELESS_SPLIT)
    assert abs(parts[0] - 0.5565) < 2e-4 and abs(parts[1] - 0.7813) < 2e-4
    assert value == parts[0]  # the algorithm filters on the sparse half
    value, parts = M.split_value(M.BEST_SPLIT)
    assert math.isinf(parts[0]) and math.isinf(parts[2])  # constant coordinates
    assert abs(value - 10.0 / 13.0) < 1e-5  # the bound of thm:gapss-strict-separation


def test_order_of_the_three_splits():
    careless = M.split_value(M.CARELESS_SPLIT)[0]
    none = M.split_value(M.NO_SPLIT)[0]
    best = M.split_value(M.BEST_SPLIT)[0]
    assert careless < none < best


def test_infimum_agrees_with_hypercontractivity():
    for law in M.CURVES.values():
        direct = M.best_tilt(law)[0]
        from_hc = C.v_ind(law[0], law[1], law[2], M.THETA) + 1.0 - M.THETA
        assert abs(direct - from_hc) < 1e-4


def test_best_split_is_approached_at_the_typical_share():
    law = M.BEST_SPLIT[1][1]
    near = M.profile(law, law[0] + 1e-3)[0]
    assert abs(near - 10.0 / 13.0) < 1e-6
    assert M.profile(law, 0.4)[0] > near and M.profile(law, 0.8)[0] > near
