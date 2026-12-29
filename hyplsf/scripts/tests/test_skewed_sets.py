"""Checks for the skewed-data comparison quoted in Section 6.2 of `dnns.tex`."""

import math
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))

import gapss_condensed as C  # noqa: E402
import skewed_sets as S  # noqa: E402

ALPHA = 2.0 / 3.0


def test_numbers_quoted_in_the_paper():
    # (their Theorem 1, their bound on the rare half alone, the hidden-label hull)
    quoted = {
        0.1: (0.144, 0.091, 0.090),
        0.4: (0.213, 0.127, 0.124),
    }
    for row in S.rows(ALPHA, sorted(quoted)):
        p, _, theorem_1, best_class, _, _, hidden = row
        want = quoted[p]
        assert abs(theorem_1 - want[0]) < 6e-4
        assert abs(best_class - want[1]) < 6e-4
        assert abs(hidden - want[2]) < 6e-4


def test_theorem_1_solves_its_equation_and_lies_between_the_classes():
    classes = [(1.0, 0.5), (1.0, 0.0625)]
    rho = S.mmp_exponent(classes, ALPHA)
    lhs = sum(m * p ** (1 + rho) / S.p_hat(p, ALPHA) for m, p in classes)
    assert abs(lhs - sum(m * p for m, p in classes)) < 1e-10
    singles = [S.single_class_exponent(p, ALPHA) for _, p in classes]
    assert min(singles) < rho < max(singles)
    # One class: the equation reduces to p^rho = phat, the Chosen Path exponent.
    assert abs(S.mmp_exponent([(3.0, 0.2)], ALPHA) - S.single_class_exponent(0.2, ALPHA)) < 1e-10


def test_order_of_the_bounds():
    for row in S.rows(ALPHA, (0.1, 0.25, 0.4)):
        _, chosen_path, theorem_1, best_class, sm_common, sm_rare, hidden = row
        assert hidden <= min(sm_common, sm_rare) + 1e-9
        assert sm_rare < best_class < theorem_1 < chosen_path


def test_supermajority_column_matches_the_gapss_routine():
    for p in (0.0625, 0.25, 0.5):
        direct = S.supermajority_exponent(p, ALPHA)
        gapss = C.balanced_supermajorities(p, p, p * S.p_hat(p, ALPHA), p * p)
        assert abs(direct - gapss) < 2e-4
    # Unbiased bits with correlation alpha: the spherical exponent (1 - alpha) / (1 + alpha).
    assert abs(S.supermajority_exponent(0.5, ALPHA) - (1 - ALPHA) / (1 + ALPHA)) < 2e-4


def test_gap_over_chosen_path_closes_for_rare_elements():
    gaps = [S.single_class_exponent(p, ALPHA) - S.supermajority_exponent(p, ALPHA) for p in (0.25, 0.05, 0.01, 0.001)]
    assert all(g >= -1e-6 for g in gaps)
    assert gaps[0] > gaps[1] > gaps[2] > gaps[3]
    assert gaps[3] < 2e-4
    assert math.isclose(S.planted_law(0.2, ALPHA)[2], 0.2 * (ALPHA + (1 - ALPHA) * 0.2))
