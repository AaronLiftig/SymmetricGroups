"""Basic statistics of a permutation: length, peaks and pinnacles.

A permutation of [n] = {1, ..., n} is a sequence ``w`` of distinct integers
written in one-line notation, for example ``(2, 5, 1, 4, 3)``.

* The length (number of inversions) counts the pairs i < j with w[i] > w[j].
* A peak is a position i with 1 < i < n and w[i-1] < w[i] > w[i+1].
  Positions are counted from 1.
* The peak set is the set of peak positions.
* The pinnacle set is the set of values found at the peaks.

Sets are stored as sorted tuples, so the empty set is ``()``.
"""

from itertools import combinations


def inversions(w):
    """Number of inversions (the length) of the permutation ``w``."""
    n = len(w)
    return sum(1 for i in range(n) for j in range(i + 1, n) if w[i] > w[j])


def peaks(w):
    """Peak set of ``w``: the 1-based positions i with w[i-1] < w[i] > w[i+1]."""
    return tuple(i + 1 for i in range(1, len(w) - 1) if w[i - 1] < w[i] > w[i + 1])


def pinnacles(w):
    """Pinnacle set of ``w``: the values sitting at its peaks, sorted."""
    return tuple(sorted(w[i - 1] for i in peaks(w)))


def is_peak_set(S, n):
    """True if ``S`` can be the peak set of some permutation of [n].

    That means every element lies in 2..n-1 and no two elements are adjacent.
    """
    S = tuple(sorted(S))
    return all(2 <= s <= n - 1 for s in S) and all(b - a >= 2 for a, b in zip(S, S[1:]))


def peak_sets(n):
    """All peak sets of [n], in order of size and then lexicographically."""
    candidates = range(2, n)
    result = []
    for size in range(len(candidates) + 1):
        for S in combinations(candidates, size):
            if is_peak_set(S, n):
                result.append(S)
    return result


def reverse_set(S, n):
    """Peak set of the reversed permutation: each position i becomes n + 1 - i."""
    return tuple(sorted(n + 1 - s for s in S))


def canonical(S, n):
    """The smaller of ``S`` and its reverse, used to name a pair {S, reverse(S)}."""
    S = tuple(sorted(S))
    return min(S, reverse_set(S, n))
