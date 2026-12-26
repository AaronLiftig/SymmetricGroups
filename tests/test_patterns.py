import pytest

from symgroups import peak_table, pinnacle_table
from symgroups.patterns import (coincident_rows, count_sum_relations, difference,
                                distinct_rows, is_log_concave, is_palindromic,
                                is_symmetric_difference, is_unimodal, modality,
                                peak_classes, strip_zeros, sum_relations)


def test_shape_tests_on_small_rows():
    assert strip_zeros([0, 0, 1, 2, 0]) == [1, 2]
    assert is_palindromic([1, 2, 2, 1]) and not is_palindromic([1, 2, 3])
    assert is_unimodal([0, 1, 3, 3, 2, 0]) and not is_unimodal([1, 0, 1])
    assert is_log_concave([1, 2, 3, 2, 1]) and not is_log_concave([1, 1, 1, 2, 1, 1, 1])


def test_modality_of_the_smallest_non_unimodal_row():
    # Q_4({3}) = 0 1 1 0 1 1 0 has a valley in the centre.
    assert modality(pinnacle_table(4)[(3,)]) == "valley"
    assert modality(pinnacle_table(4)[(4,)]) == "unimodal"


def test_palindromic_rows_for_small_n():
    for n in range(3, 9):
        assert all(is_palindromic(r) for r in peak_table(n).values())
        assert all(is_palindromic(r) for r in pinnacle_table(n).values())


def test_first_sum_relation_is_in_s5():
    # K_5({2}) + K_5({2,4}) = K_5({3}), the first coloured triple in the sheet.
    t = peak_table(5)
    assert [a + b for a, b in zip(t[(2,)], t[(2, 4)])] == t[(3,)]
    assert count_sum_relations(t, 5) == (1, 1)
    assert ((2,), (2, 4), (3,)) in sum_relations(t, 5)


def test_known_counts_of_sum_relations():
    # Sheet triples for n = 5..8 are 1, 1, 3, 5; n = 9 and 10 have 11 and 19.
    got = [count_sum_relations(peak_table(n), n)[0] for n in range(3, 11)]
    assert got == [0, 0, 1, 1, 3, 5, 11, 19]


def test_first_coincident_rows_are_in_s9():
    assert all(not coincident_rows(peak_table(n), n) for n in range(3, 9))
    groups = coincident_rows(peak_table(9), 9)
    assert groups == [[(2, 4, 7), (2, 5, 7)]]
    assert coincident_rows(peak_table(10), 10) == [[(2, 4, 8), (2, 6, 8)]]
    assert distinct_rows(peak_table(9), 9) == len(peak_classes(peak_table(9), 9)) - 1


def test_difference_symmetry_examples():
    t6, t5 = peak_table(6), peak_table(5)
    assert not is_symmetric_difference(difference(t6, t5, (3,)))    # sheet: 11 and 10
    assert is_symmetric_difference(difference(t6, t5, (4,)))        # max S = n - 2


# Propositions, checked for small n.

def mul_q_int(row, n):
    out = [0] * (len(row) + n - 1)
    for i, x in enumerate(row):
        for j in range(n):
            out[i + j] += x
    return out


def trimmed(row):
    return strip_zeros(row)


@pytest.mark.parametrize("n", range(4, 13))
def test_proposition_2_first_and_last_letter(n):
    cur, prev = peak_table(n), peak_table(n - 1)
    for S, row in prev.items():
        target = trimmed(mul_q_int(row, n))
        if 2 in S:
            assert trimmed(cur[tuple(s + 1 for s in S)]) == target
        if not S or max(S) <= n - 3:
            summed = [a + b for a, b in zip(cur[S], cur[S + (n - 1,)])]
            assert trimmed(summed) == target


@pytest.mark.parametrize("n", range(9, 14))
def test_proposition_3_equal_rows(n):
    table = peak_table(n)
    for S in table:
        if len(S) >= 3 and S[0] == 2 and S[-1] == n - 2:
            other = tuple(sorted((2,) + tuple(n - m for m in S[1:-1]) + (n - 2,)))
            if other in table:
                assert table[S] == table[other]


@pytest.mark.parametrize("n", range(4, 10))
def test_proposition_5_removing_the_largest_value(n):
    cur, prev = pinnacle_table(n), pinnacle_table(n - 1)
    factor = [1] + [0] * (n - 2) + [1]
    for P, row in cur.items():
        if n not in P:
            expected = [0] * (len(row))
            for i, x in enumerate(prev[P]):
                for j, y in enumerate(factor):
                    expected[i + j] += x * y
            assert row == expected


def test_proposition_6_small_n():
    for n in range(7, 14):
        t = peak_table(n)
        assert [a + b for a, b in zip(t[(2, n - 1)], t[(2, 4, n - 1)])] == t[(2, 5)]
        for R in t:
            if R and max(R) + 5 <= n:
                left = [a + b for a, b in zip(t[R + (n - 1,)], t[R + (max(R) + 2, n - 1)])]
                assert left == t[R + (max(R) + 3,)]
