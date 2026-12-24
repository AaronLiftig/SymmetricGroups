from math import factorial

import pytest

from symgroups import brute_force_tables, distribution_row, peak_table, pinnacle_table
from symgroups.reference import PEAK_SET_COUNTS, PINNACLE_SET_COUNTS, TABLE_3


def test_n3_by_hand():
    # 132 has length 1 and 231 has length 2, and both have a peak at position 2.
    assert peak_table(3) == {(): [1, 1, 1, 1], (2,): [0, 1, 1, 0]}
    assert pinnacle_table(3) == {(): [1, 1, 1, 1], (3,): [0, 1, 1, 0]}


def test_n4_by_hand():
    # Exactly four permutations of [4] have pinnacle set {3}: 1324, 2314, 4132 and
    # 4231, of lengths 1, 2, 4 and 5.
    assert pinnacle_table(4)[(3,)] == [0, 1, 1, 0, 1, 1, 0]
    assert pinnacle_table(4)[(4,)] == [0, 1, 3, 4, 3, 1, 0]
    assert peak_table(4)[(2,)] == peak_table(4)[(3,)] == [0, 1, 2, 2, 2, 1, 0]
    assert peak_table(4)[()] == [1, 1, 1, 2, 1, 1, 1]


@pytest.mark.parametrize("n", range(1, 9))
def test_totals_and_number_of_sets(n):
    peak, pin = brute_force_tables(n)
    assert sum(sum(r) for r in peak.values()) == factorial(n)
    assert sum(sum(r) for r in pin.values()) == factorial(n)
    assert len(peak) == PEAK_SET_COUNTS[n]
    if n >= 3:
        assert len(pin) == PINNACLE_SET_COUNTS[n]


@pytest.mark.parametrize("n", range(1, 10))
def test_fast_recursion_agrees_with_brute_force(n):
    assert peak_table(n) == brute_force_tables(n)[0]


@pytest.mark.parametrize("n", [4, 5, 6])
def test_single_set_reference_agrees(n):
    peak, pin = brute_force_tables(n)
    for S, row in peak.items():
        assert distribution_row("peak", S, n) == row
    for P, row in pin.items():
        assert distribution_row("pinnacle", P, n) == row


def test_table_3_of_the_paper_for_n_8():
    table = pinnacle_table(8)
    assert set(table) == set(TABLE_3)
    for P, total in TABLE_3.items():
        assert sum(table[P]) == total
    assert sum(pinnacle_table(8)[(5,)]) == 448


def test_number_of_peak_sets_up_to_n_20():
    assert len(peak_table(20)) == 6765
