from symgroups import inversions, peaks, pinnacles
from symgroups.permutations import canonical, is_peak_set, peak_sets, reverse_set


def test_inversions_by_hand():
    assert inversions((1, 2, 3)) == 0
    assert inversions((3, 2, 1)) == 3
    assert inversions((2, 5, 1, 4, 3)) == 5   # 21, 51, 54, 53, 43


def test_peaks_and_pinnacles_by_hand():
    w = (2, 5, 1, 4, 3)
    assert peaks(w) == (2, 4)
    assert pinnacles(w) == (4, 5)
    assert peaks((1, 2, 3, 4)) == ()          # ends are never peaks
    assert peaks((4, 3, 2, 1)) == ()
    assert peaks((1, 3, 2)) == (2,)


def test_peak_sets_are_nonadjacent_subsets_of_2_to_n_minus_1():
    assert peak_sets(3) == [(), (2,)]
    assert peak_sets(5) == [(), (2,), (3,), (4,), (2, 4)]
    assert is_peak_set((2, 4), 5) and not is_peak_set((2, 3), 5) and not is_peak_set((1,), 5)


def test_reverse_set():
    assert reverse_set((2,), 5) == (4,)
    assert reverse_set((2, 4), 5) == (2, 4)
    assert canonical((4,), 5) == (2,)
