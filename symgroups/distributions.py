"""Length distributions of permutations with a fixed peak set or pinnacle set.

For a set S, ``K_n(S; q)`` is the sum of q**length(w) over all permutations w of
[n] whose peak set is S. For a set P, ``Q_n(P; q)`` is the same sum over the
permutations whose pinnacle set is P. A *row* is the coefficient list of one of
these polynomials: entry k is the number of such permutations of length k, for
k = 0, 1, ..., n(n-1)/2.

A *table* is a dict that maps each set (a sorted tuple) to its row.

Three independent ways to get rows are provided:

* ``distribution_row``: filters all permutations of [n] for one set. Slow and
  obviously correct, so it is the reference for the other two.
* ``brute_force_tables``: one pass over all permutations, producing both the
  peak table and the pinnacle table. Practical up to n = 10 or 11.
* ``peak_table``: a recursion that builds permutations letter by letter and never
  lists them. Fast, so it reaches n = 20.

Tables are cached in memory. Treat the returned dicts as read-only. If the
environment variable ``SYMGROUPS_CACHE`` names a folder, brute-force results are
also saved there as JSON.
"""

import json
import os
from functools import lru_cache
from itertools import permutations

import numpy as np

from .permutations import inversions, peaks, pinnacles


def max_length(n):
    """Largest possible number of inversions in S_n."""
    return n * (n - 1) // 2


# ---------------------------------------------------------------------------
# Reference: one set at a time
# ---------------------------------------------------------------------------

def distribution_row(kind, S, n):
    """Row for one peak set or pinnacle set, by filtering all permutations of [n].

    ``kind`` is ``"peak"`` or ``"pinnacle"``. Use for n up to about 9.
    """
    statistic = {"peak": peaks, "pinnacle": pinnacles}[kind]
    S = tuple(sorted(S))
    row = [0] * (max_length(n) + 1)
    for w in permutations(range(1, n + 1)):
        if statistic(w) == S:
            row[inversions(w)] += 1
    return row


# ---------------------------------------------------------------------------
# Brute force over all permutations, both tables at once
# ---------------------------------------------------------------------------

def _enumerate(n):
    """Walk every permutation of [n] once, recording peak and pinnacle rows."""
    size = max_length(n) + 1
    peak, pin = {}, {}
    w = [0] * n

    def extend(pos, used, inv, pk, pn):
        if pos == n:
            peak.setdefault(pk, [0] * size)[inv] += 1
            pin.setdefault(tuple(sorted(pn)), [0] * size)[inv] += 1
            return
        for v in range(1, n + 1):
            bit = 1 << v
            if used & bit:
                continue
            # Letters already placed that exceed v each form an inversion with v.
            inv_added = (used >> (v + 1)).bit_count()
            new_pk, new_pn = pk, pn
            if pos >= 2 and w[pos - 2] < w[pos - 1] > v:
                new_pk = pk + (pos,)          # w[pos-1] sits at 1-based position pos
                new_pn = pn + (w[pos - 1],)
            w[pos] = v
            extend(pos + 1, used | bit, inv + inv_added, new_pk, new_pn)

    extend(0, 0, 0, (), ())
    return dict(sorted(peak.items())), dict(sorted(pin.items()))


def _cache_path(n):
    folder = os.environ.get("SYMGROUPS_CACHE")
    return os.path.join(folder, "brute_%d.json" % n) if folder else None


@lru_cache(maxsize=None)
def brute_force_tables(n):
    """``(peak_table, pinnacle_table)`` for S_n, by enumerating every permutation."""
    path = _cache_path(n)
    if path and os.path.exists(path):
        with open(path) as f:
            data = json.load(f)
        decode = lambda d: {tuple(int(x) for x in k.split(",") if x): v for k, v in d.items()}
        return decode(data["peak"]), decode(data["pinnacle"])
    peak, pin = _enumerate(n)
    if path:
        os.makedirs(os.path.dirname(path), exist_ok=True)
        encode = lambda d: {",".join(map(str, k)): v for k, v in d.items()}
        with open(path, "w") as f:
            json.dump({"n": n, "peak": encode(peak), "pinnacle": encode(pin)}, f)
    return peak, pin


def pinnacle_table(n):
    """Table of ``Q_n(P)`` for every pinnacle set P of [n] (brute force)."""
    return brute_force_tables(n)[1]


# ---------------------------------------------------------------------------
# Fast peak tables
# ---------------------------------------------------------------------------

@lru_cache(maxsize=None)
def peak_table(n):
    """Table of ``K_n(S)`` for every peak set S of [n], without listing permutations.

    A permutation is built left to right. After k letters the state is
    (peaks so far, rank r of the last letter among the k letters, whether the last
    step was an ascent). Appending a letter of rank j among the k + 1 letters adds
    k - j inversions, and the step is an ascent exactly when j > r. A descent that
    follows an ascent makes the previous letter, at position k, a peak.
    """
    size = max_length(n) + 1
    start = np.zeros(size, dtype=object)
    start[0] = 1
    states = {((), 0, False): start}
    for k in range(1, n):
        new = {}
        for (pk, r, up), counts in states.items():
            for j in range(k + 1):
                ascent = j > r
                new_pk = pk + (k,) if (up and not ascent and k >= 2) else pk
                target = new.get((new_pk, j, ascent))
                if target is None:
                    target = new[(new_pk, j, ascent)] = np.zeros(size, dtype=object)
                shift = k - j
                if shift:
                    target[shift:] += counts[:-shift]
                else:
                    target += counts
        states = new
    table = {}
    for (pk, _, _), counts in states.items():
        table[pk] = table.get(pk, np.zeros(size, dtype=object)) + counts
    return {pk: [int(x) for x in counts] for pk, counts in sorted(table.items())}
