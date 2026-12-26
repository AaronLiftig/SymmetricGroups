"""Checks of the counts and tables reported in the README."""
from symgroups import peak_table, pinnacle_table
from symgroups.patterns import (count_sum_relations, count_unexplained, distinct_rows,
                                 coincident_rows, explained_relations, modality, peak_classes)
from symgroups.permutations import canonical
from symgroups.reference import (DISTINCT_PEAK_ROWS, MODALITY_COUNTS, PEAK_SET_COUNTS,
                                 PINNACLE_SET_COUNTS, SUM_RELATIONS, SUM_RELATIONS_DISTINCT)

from . import Result
from .propositions import poly_mul, one_plus_q_power


def set_counts(peak_max, pin_max):
    peak_ok = all(len(peak_table(n)) == PEAK_SET_COUNTS[n] for n in range(1, min(peak_max, 12) + 1))
    pin_ok = all(len(pinnacle_table(n)) == PINNACLE_SET_COUNTS[n] for n in range(3, min(pin_max, 12) + 1))
    totals = all(sum(sum(r) for r in peak_table(n).values()) == __import__("math").factorial(n)
                 for n in range(1, min(peak_max, 12) + 1))
    return [Result("Number of peak sets is the Fibonacci number F(n)", peak_ok, "n <= %d" % min(peak_max, 12)),
            Result("Number of pinnacle sets is binomial(n-1, floor((n-1)/2))", pin_ok, "n <= %d" % min(pin_max, 12)),
            Result("Peak rows add up to n! permutations", totals, "")]


def distinct_and_relations(peak_max):
    top = min(peak_max, 15)
    distinct_ok = [distinct_rows(peak_table(n), n) for n in range(1, top + 1)] == DISTINCT_PEAK_ROWS[:top]
    pairs = {n: count_sum_relations(peak_table(n), n) for n in range(3, top + 1)}
    rel_ok = all(pairs[n][0] == SUM_RELATIONS[n] for n in pairs)
    uniq_ok = all(pairs[n][1] == SUM_RELATIONS_DISTINCT[n] for n in pairs)
    sheet_triples = pairs.get(8) == (5, 5) and pairs.get(7) == (3, 3)
    coincide = {n: len(coincident_rows(peak_table(n), n)) for n in range(3, min(peak_max, 12) + 1)}
    first = min((n for n, c in coincide.items() if c), default=None)
    return [
        Result("Distinct peak rows, n = 1..%d: %s" % (top, DISTINCT_PEAK_ROWS[:top]), distinct_ok, ""),
        Result("Sum relations counting every class with the right row, n = 3..%d" % top, rel_ok, ""),
        Result("Sum relations counting distinct triples of rows, n = 3..%d" % top, uniq_ok, ""),
        Result("Coincident rows first appear at n = 9", first == 9 or top < 9, "first n = %s" % first),
    ]


def explanation_of_relations(peak_max):
    top = min(peak_max, 15)
    tables = {n: peak_table(n) for n in range(3, top + 1)}
    detail = []
    for n in sorted({9, 10, 11, 12, 15} & set(tables)):
        total, explained = count_unexplained(tables, n)
        detail.append("n=%d: %d of %d explained" % (n, explained, total))
    # The total at n = 15 is the number quoted in docs/DETAILS.md.
    if top >= 15:
        total, explained = count_unexplained(tables, 15)
        ok = (total, explained) == (806, 89)
        total, explained = count_unexplained(tables, 15, with_prop_6=True)
        ok &= explained == 234
        detail.append("n=15 with Proposition 6: %d of %d" % (explained, total))
    else:
        ok = True
    return Result("Share of sum relations explained by Proposition 2 and lifting", ok, "; ".join(detail))


# The ten coloured triples of the sheet's Peak tab (columns AW to BC): n, A, B, C
# with K_n(A) + K_n(B) = K_n(C).
SHEET_TRIPLES = [
    (5, (2, 4), (2,), (3,)), (6, (2,), (2, 5), (3,)), (7, (2,), (2, 6), (3,)),
    (7, (2, 6), (2, 4, 6), (2, 5)), (7, (2, 4, 6), (2, 4), (3, 5)),
    (8, (2,), (2, 7), (3,)), (8, (2, 7), (2, 4, 7), (2, 5)),
    (8, (2, 4), (2, 4, 7), (3, 5)), (8, (2, 4, 7), (2, 5), (3, 6)),
    (8, (2, 6), (2, 4, 6), (3, 6)),
]


def sheet_triples():
    tables = {n: peak_table(n) for n in range(3, 9)}
    holds = all([x + y for x, y in zip(tables[n][a], tables[n][b])] == tables[n][c]
                for n, a, b, c in SHEET_TRIPLES)
    explained = explained_relations(tables, 8)
    unexplained = [(n, a, b, c) for n, a, b, c in SHEET_TRIPLES
                   if (frozenset([canonical(a, n), canonical(b, n)]), canonical(c, n)) not in explained[n]]
    expected = [(7, (2, 6), (2, 4, 6), (2, 5)), (8, (2, 7), (2, 4, 7), (2, 5)), (8, (2, 6), (2, 4, 6), (3, 6))]
    return [Result("All ten coloured triples of the Peak tab are true sum relations", holds, ""),
            Result("Seven of them follow from Proposition 2, the other three are the n = 7 and 8 cases of Proposition 6 and the shift of the n = 7 case",
                   unexplained == expected, "unexplained: %s" % unexplained)]


def modality_counts(pin_max):
    results = []
    ok = True
    for n in range(3, min(pin_max, 12) + 1):
        counts = {"unimodal": 0, "peak": 0, "valley": 0}
        for P, row in pinnacle_table(n).items():
            if P:
                counts[modality(row)] += 1
        ok &= (counts["unimodal"], counts["peak"], counts["valley"]) == MODALITY_COUNTS[n]
    results.append(Result("Pinnacle modality counts match the README table, n = 3..%d" % min(pin_max, 12), ok, ""))
    empty_ok = all(modality(pinnacle_table(n)[()]) == "unimodal" for n in range(3, pin_max + 1))
    results.append(Result("The empty pinnacle set has a unimodal row", empty_ok, ""))
    return results


def pinnacle_extension(pin_max, extend_to=20, base_max=9):
    """Extend every P with max P <= base_max to larger n using Proposition 5."""
    base_max = min(base_max, pin_max)
    base = {}
    for m in range(3, base_max + 1):
        for P, row in pinnacle_table(m).items():
            if P and max(P) == m:
                base[P] = (m, row)
    shapes = {}
    for P, (m, row) in base.items():
        cur, word = row, ""
        for n in range(m, extend_to + 1):
            if n > m:
                cur = poly_mul(cur, one_plus_q_power(n - 1))
            word += {"unimodal": "U", "peak": "p", "valley": "v"}[modality(cur)]
        shapes[P] = word
    never = [P for P, w in shapes.items() if "U" not in w]
    always = [P for P, w in shapes.items() if set(w) == {"U"}]
    ok = base_max < 9 or (len(shapes) == 69 and len(never) == 34
                          and sorted(always) == [(5, 8), (6, 9)])
    return Result("Extension to n = %d of the %d pinnacle sets with max P <= %d" % (extend_to, len(shapes), base_max), ok,
                  "never unimodal: %d; always unimodal: %s" % (len(never), sorted(always)))


def run(peak_max, pin_max):
    results = set_counts(peak_max, pin_max)
    results += distinct_and_relations(peak_max)
    results.append(explanation_of_relations(peak_max))
    results += sheet_triples()
    results += modality_counts(pin_max)
    results.append(pinnacle_extension(pin_max))
    return results
