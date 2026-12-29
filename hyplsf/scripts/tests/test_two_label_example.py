"""Tests for `two_label_example.py` (run from `scripts/` with `python -m pytest`)."""

import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))

import gapss_condensed as C  # noqa: E402
import two_label_example as T  # noqa: E402


def test_two_labels_beat_either_label_at_balance():
    law = (0.05, 0.5, 0.05)
    single = min(T.balanced(law), T.balanced(T.transpose(law)))
    both = T.balanced_two_labels(law, T.transpose(law))
    assert abs(single - 0.5794) < 2e-3
    assert abs(both - 0.5640) < 2e-3
    assert both < single - 0.01


def test_no_gain_for_a_single_law_and_bounded_gain_for_two():
    law = (0.1, 0.4, 0.08)
    other = T.transpose(law)
    # With the same law on both labels there is nothing to combine.
    assert abs(T.balanced_two_labels(law, law) - T.balanced(law)) < 1e-6
    # The hull cannot beat the better label in the direction theta = 1/2.
    both = T.balanced_two_labels(law, other)
    assert both >= min(C.v_ind(*law, 0.5), C.v_ind(*other, 0.5)) - 1e-9
    assert both <= min(T.balanced(law), T.balanced(other)) + 1e-9


def test_labels_are_good_at_different_ends():
    law = (0.05, 0.5, 0.05)
    lin_a, fast_a = T.end_points(law)
    lin_b, fast_b = T.end_points(T.transpose(law))
    assert lin_a < lin_b      # sparse data inside a dense query: better with little space
    assert fast_b < fast_a    # the transpose: better when queries must be fast


def test_numbers_of_the_hidden_label_figure():
    one = T.balanced(T.FIGURE_LABEL_1)
    two = T.balanced(T.FIGURE_LABEL_2)
    both = T.balanced_two_labels(T.FIGURE_LABEL_1, T.FIGURE_LABEL_2)
    assert abs(one - 0.3118) < 1e-3 and abs(two - 0.3118) < 1e-3
    assert abs(both - 0.2975) < 1e-3
    # Label 1 is better with little space, label 2 when queries must be fast.
    assert T.end_points(T.FIGURE_LABEL_1)[0] < T.end_points(T.FIGURE_LABEL_2)[0]
    assert T.end_points(T.FIGURE_LABEL_2)[1] < T.end_points(T.FIGURE_LABEL_1)[1]
