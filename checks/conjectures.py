"""Checks of the three conjectures (A, B, C in the README) up to a bound.

These are tests on every case up to the bound, not proofs.
"""
from symgroups import peak_table
from symgroups.patterns import difference, is_log_concave, is_symmetric_difference, is_unimodal

from . import Result


def conjecture_a(n_max):
    """K_n({2, n-1}) + K_n({2, 4, n-1}) = K_n({2, 5}) for n >= 7."""
    failures = []
    for n in range(7, n_max + 1):
        t = peak_table(n)
        total = [x + y for x, y in zip(t[(2, n - 1)], t[(2, 4, n - 1)])]
        if total != t[(2, 5)]:
            failures.append(n)
    return Result("Conjecture A: K_n({2,n-1}) + K_n({2,4,n-1}) = K_n({2,5}), 7 <= n <= %d" % n_max,
                  not failures, "failures at n = %s" % failures)


def conjecture_b(n_max):
    """K_n(S) - K_{n-1}(S) is symmetric iff max S = n-2 or S = {2}."""
    failures, cases = [], 0
    for n in range(4, n_max + 1):
        cur, prev = peak_table(n), peak_table(n - 1)
        for S in cur:
            if S and S in prev:
                cases += 1
                symmetric = is_symmetric_difference(difference(cur, prev, S))
                if symmetric != (max(S) == n - 2 or S == (2,)):
                    failures.append((n, S))
    return Result("Conjecture B: symmetric differences only for max S = n-2 or S = {2}, n <= %d" % n_max,
                  not failures, "%d cases; failures %s" % (cases, failures[:3]))


def conjecture_c(n_max):
    """Every peak row is unimodal, and log-concave unless S is {}, {2} or {n-1}."""
    not_unimodal, wrong_lc, cases = [], [], 0
    for n in range(3, n_max + 1):
        for S, row in peak_table(n).items():
            cases += 1
            if not is_unimodal(row):
                not_unimodal.append((n, S))
            expected_failure = n >= 6 and S in ((), (2,), (n - 1,))
            if n >= 6 and is_log_concave(row) == expected_failure:
                wrong_lc.append((n, S))
    return [
        Result("Conjecture C: every peak row is unimodal, n <= %d" % n_max, not not_unimodal,
               "%d rows; exceptions %s" % (cases, not_unimodal[:3])),
        Result("Conjecture C: peak rows are log-concave except {}, {2}, {n-1} (n >= 6), n <= %d" % n_max,
               not wrong_lc, "exceptions %s" % wrong_lc[:3]),
    ]


def run(peak_max, pin_max):
    return [conjecture_a(peak_max), conjecture_b(peak_max)] + conjecture_c(peak_max)
