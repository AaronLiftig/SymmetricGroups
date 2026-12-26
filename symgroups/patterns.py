"""Shape tests and relations for rows of length distributions.

A row is a list of coefficients. "Strip" means removing zeros at both ends,
which is how unimodality and log-concavity are tested here: zeros in the middle
of a row count against it.
"""

from itertools import combinations_with_replacement

from .permutations import canonical, reverse_set


# ---------------------------------------------------------------------------
# Shape of one row
# ---------------------------------------------------------------------------

def strip_zeros(row):
    """``row`` without its leading and trailing zeros."""
    row = list(row)
    start, stop = 0, len(row)
    while start < stop and row[start] == 0:
        start += 1
    while stop > start and row[stop - 1] == 0:
        stop -= 1
    return row[start:stop]


def is_palindromic(row):
    """True if row[k] == row[N - k] for every k."""
    row = list(row)
    return row == row[::-1]


def is_unimodal(row):
    """True if the stripped row weakly increases and then weakly decreases."""
    a = strip_zeros(row)
    i = 0
    while i + 1 < len(a) and a[i] <= a[i + 1]:
        i += 1
    while i + 1 < len(a) and a[i] >= a[i + 1]:
        i += 1
    return i >= len(a) - 1


def is_log_concave(row):
    """True if a[k]**2 >= a[k-1] * a[k+1] for every interior k of the stripped row."""
    a = strip_zeros(row)
    return all(a[k] ** 2 >= a[k - 1] * a[k + 1] for k in range(1, len(a) - 1))


def modality(row):
    """Classify a palindromic row the way the Google Sheet colours it.

    * ``"unimodal"``: the row is unimodal (green).
    * ``"peak"``: not unimodal, and the central coefficient is a local maximum
      (orange).
    * ``"valley"``: not unimodal, and the central coefficient is a local minimum
      (cyan).

    For a row of even length the two middle coefficients are equal, and a run of
    equal values around the centre is treated as one value.
    """
    if is_unimodal(row):
        return "unimodal"
    last = len(row) - 1
    centre = last // 2
    value = row[centre]
    i = centre - 1
    while i >= 0 and row[i] == value:
        i -= 1
    left = row[i] if i >= 0 else -1
    return "peak" if value > left else "valley"


# ---------------------------------------------------------------------------
# Relations between the rows of a peak table
# ---------------------------------------------------------------------------

def peak_classes(table, n):
    """Peak sets of [n] up to reversal, as canonical representatives.

    A peak set and its reverse always have the same row, so the sheet lists them
    together. Sorted by size and then lexicographically.
    """
    return sorted({canonical(S, n) for S in table}, key=lambda S: (len(S), S))


def _class_rows(table, n):
    return {c: tuple(table[c]) for c in peak_classes(table, n)}


def distinct_rows(table, n):
    """Number of different rows among the peak sets of [n]."""
    return len(set(_class_rows(table, n).values()))


def coincident_rows(table, n):
    """Groups of peak classes that share a row without being reverses of each other."""
    by_row = {}
    for c, row in _class_rows(table, n).items():
        by_row.setdefault(row, []).append(c)
    return [group for group in by_row.values() if len(group) > 1]


def sum_relations(table, n):
    """All triples (A, B, C) of peak classes with row(A) + row(B) = row(C).

    A and B range over unordered pairs (A may equal B). C is any class with the
    right row, so two classes with the same row give two relations. Use
    ``count_sum_relations`` for the two ways of counting.
    """
    rows = _class_rows(table, n)
    by_row = {}
    for c, row in rows.items():
        by_row.setdefault(row, []).append(c)
    found = []
    for a, b in combinations_with_replacement(list(rows), 2):
        total = tuple(x + y for x, y in zip(rows[a], rows[b]))
        for c in by_row.get(total, []):
            found.append((a, b, c))
    return found


def count_sum_relations(table, n):
    """``(with_duplicates, distinct)``: relations counting classes, and relations
    counting each different triple of rows once."""
    rows = _class_rows(table, n)
    found = sum_relations(table, n)
    distinct = {(tuple(sorted([rows[a], rows[b]])), rows[c]) for a, b, c in found}
    return len(found), len(distinct)


def shift(S):
    """The set S + 1."""
    return tuple(s + 1 for s in S)


def instances_of_sum_rule(table, n):
    """Relations of the form K_n(S) + K_n(S + {n-1}) = K_n(S + 1), with 2 in S and
    max S <= n - 3 (Proposition 2), as sets of canonical triples."""
    out = set()
    for S in table:
        if S and 2 in S and max(S) <= n - 3:
            a, b, c = canonical(S, n), canonical(S + (n - 1,), n), canonical(shift(S), n)
            out.add((frozenset([a, b]), c))
    return out


def instances_of_prop_6(table, n):
    """Relations K_n(R + {n-1}) + K_n(R + {r+2, n-1}) = K_n(R + {r+3}), with r = max R
    and n >= r + 5 (Proposition 6), as sets of canonical triples."""
    out = set()
    for R in table:
        if R and max(R) + 5 <= n:
            r = max(R)
            a, b, c = canonical(R + (n - 1,), n), canonical(R + (r + 2, n - 1), n), canonical(R + (r + 3,), n)
            out.add((frozenset([a, b]), c))
    return out


def explained_relations(tables_by_n, n_max, with_prop_6=False):
    """For each n, the set of sum relations that follow from Proposition 2, and
    from Proposition 6 as well if ``with_prop_6`` is true.

    A relation is explained if it is an instance of the sum rule, or if it is the
    lift of an explained relation in S_{n-1}: when 2 lies in all three sets,
    shifting every set by one multiplies each row by the same factor [n]_q
    (Proposition 2(a)). Sets may be replaced by their reverses throughout.

    ``tables_by_n`` maps n to a peak table. Returns ``{n: {relation: 'rule'|'lift'}}``
    where a relation is ``(frozenset({A, B}), C)`` in canonical form.
    """
    def key(a, b, c, n):
        return (frozenset([canonical(a, n), canonical(b, n)]), canonical(c, n))

    def both(S, n):
        S = tuple(sorted(S))
        return {S, reverse_set(S, n)}

    explained = {}
    for n in range(3, n_max + 1):
        found = {rel: "rule" for rel in instances_of_sum_rule(tables_by_n[n], n)}
        if with_prop_6:
            for rel in instances_of_prop_6(tables_by_n[n], n):
                found.setdefault(rel, "rule")
        for (pair, c), _ in explained.get(n - 1, {}).items():
            first, second = sorted(pair)[0], sorted(pair)[-1]
            for A in both(first, n - 1):
                for B in both(second, n - 1):
                    for C in both(c, n - 1):
                        if 2 in A and 2 in B and 2 in C:
                            found.setdefault(key(shift(A), shift(B), shift(C), n), "lift")
        explained[n] = found
    return explained


def count_unexplained(tables_by_n, n, with_prop_6=False):
    """``(total, explained)`` counts of sum relations in S_n, explained as above."""
    explained = explained_relations(tables_by_n, n, with_prop_6)[n]
    relations = sum_relations(tables_by_n[n], n)
    hit = sum(1 for a, b, c in relations
              if (frozenset([a, b]), c) in explained)
    return len(relations), hit


# ---------------------------------------------------------------------------
# Differences between consecutive symmetric groups
# ---------------------------------------------------------------------------

def difference(table_n, table_prev, S):
    """Row of K_n(S) - K_{n-1}(S), padded to the length of the row for n."""
    a = table_n[S]
    b = table_prev[S] + [0] * (len(a) - len(table_prev[S]))
    return [x - y for x, y in zip(a, b)]


def is_symmetric_difference(row):
    """True if the difference row is palindromic once its end zeros are removed."""
    a = strip_zeros(row)
    return a == a[::-1]
