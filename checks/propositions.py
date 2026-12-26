"""Checks of the proved statements (Propositions 1 to 6 in docs/DETAILS.md).

Each statement is proved in the README. These checks test it on every case up to
the given bounds, which catches a misstatement but is not a proof.
"""
from itertools import permutations

from symgroups import inversions, peak_table, peaks, pinnacle_table
from symgroups.patterns import is_palindromic, shift, strip_zeros
from symgroups.permutations import reverse_set

from . import Result


def poly_mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return out


def q_int(n):
    """Coefficients of [n]_q = 1 + q + ... + q^(n-1)."""
    return [1] * n


def one_plus_q_power(k):
    return [1] + [0] * (k - 1) + [1]


def product_one_plus(lo, hi):
    """Coefficients of the product of (1 + q^k) for k from lo to hi."""
    out = [1]
    for k in range(lo, hi + 1):
        out = poly_mul(out, one_plus_q_power(k))
    return out


def trimmed(row):
    return strip_zeros(row) or [0]


def add(a, b):
    return [x + y for x, y in zip(a, b)]


def palindromic_peak_rows(n_max):
    bad = [(n, S) for n in range(3, n_max + 1) for S, row in peak_table(n).items()
           if not is_palindromic(row)]
    return Result("Every peak row is palindromic (known theorem), n <= %d" % n_max, not bad, "exceptions: %s" % bad[:3])


def proposition_1(pin_max):
    """Proposition 1: palindromic pinnacle rows, and reversal."""
    n_pin = pin_max
    bad = [(n, P) for n in range(3, n_pin + 1) for P, row in pinnacle_table(n).items()
           if not is_palindromic(row)]
    return Result("Prop 1: every pinnacle row is palindromic, n <= %d" % n_pin, not bad, "exceptions: %s" % bad[:3])


def proposition_2(n_max):
    """Proposition 2 (a), (b), (c): first-letter and last-letter recursions."""
    a_ok = b_ok = c_ok = True
    counts = [0, 0, 0]
    for n in range(4, n_max + 1):
        prev, cur = peak_table(n - 1), peak_table(n)
        for S, row in prev.items():
            target = poly_mul(q_int(n), row)
            if 2 in S:
                counts[0] += 1
                a_ok &= trimmed(cur[shift(S)]) == trimmed(target)
            if not S or max(S) <= n - 3:
                counts[1] += 1
                b_ok &= trimmed(add(cur[S], cur[S + (n - 1,)])) == trimmed(target)
            if 2 in S and max(S) <= n - 3:
                counts[2] += 1
                c_ok &= add(cur[S], cur[S + (n - 1,)]) == cur[shift(S)]
    return [
        Result("Prop 2(a): K_n(S+1) = [n]_q K_{n-1}(S) when 2 in S, n <= %d" % n_max, a_ok, "%d cases" % counts[0]),
        Result("Prop 2(b): K_n(S) + K_n(S+{n-1}) = [n]_q K_{n-1}(S), n <= %d" % n_max, b_ok, "%d cases" % counts[1]),
        Result("Prop 2(c): K_n(S) + K_n(S+{n-1}) = K_n(S+1), n <= %d" % n_max, c_ok, "%d cases" % counts[2]),
    ]


def proposition_3(n_max):
    """Proposition 3: equal rows for {2} + M + {n-2} and {2} + (n-M) + {n-2}."""
    ok, cases = True, 0
    for n in range(7, n_max + 1):
        table = peak_table(n)
        for S, row in table.items():
            if len(S) >= 3 and S[0] == 2 and S[-1] == n - 2:
                other = tuple(sorted((2,) + tuple(n - m for m in S[1:-1]) + (n - 2,)))
                if other in table and other != S:
                    cases += 1
                    ok &= table[other] == row
    return Result("Prop 3: K_n({2}+M+{n-2}) = K_n({2}+(n-M)+{n-2}), n <= %d" % n_max, ok,
                  "%d ordered pairs of distinct sets" % cases)


def proposition_4(n_max):
    """Proposition 4: when max S = n-2, K_n(S) = [n]_q K_{n-1}(S); formulas for S = {} and {2}."""
    ok, cases = True, 0
    for n in range(4, n_max + 1):
        cur, prev = peak_table(n), peak_table(n - 1)
        for S, row in cur.items():
            if S and max(S) == n - 2 and S in prev:
                cases += 1
                ok &= trimmed(row) == trimmed(poly_mul(q_int(n), prev[S]))
    forms = True
    for n in range(4, n_max + 1):
        cur = peak_table(n)
        forms &= cur[()] == product_one_plus(1, n - 1)
        expected = poly_mul([0] + q_int(n - 2), product_one_plus(1, n - 2))
        forms &= cur[(2,)] == expected + [0] * (len(cur[(2,)]) - len(expected))
        if n >= 5:
            diff_expected = poly_mul([0] * (n - 2) + q_int(n - 1), product_one_plus(1, n - 3))
            diff = [x - y for x, y in zip(cur[(2,)], peak_table(n - 1)[(2,)] + [0] * (len(cur[(2,)]) - len(peak_table(n - 1)[(2,)])))]
            forms &= diff == diff_expected + [0] * (len(diff) - len(diff_expected))
    return [
        Result("Prop 4: K_n(S) = [n]_q K_{n-1}(S) when max S = n-2, n <= %d" % n_max, ok, "%d cases" % cases),
        Result("Prop 4: closed forms for S = {} and S = {2} and the difference, n <= %d" % n_max, forms, ""),
    ]


def proposition_5(pin_max):
    """Proposition 5: Q_n(P) = (1 + q^(n-1)) Q_{n-1}(P) when n is not in P."""
    ok, cases = True, 0
    for n in range(4, pin_max + 1):
        cur, prev = pinnacle_table(n), pinnacle_table(n - 1)
        for P, row in cur.items():
            if n not in P:
                cases += 1
                ok &= trimmed(row) == trimmed(poly_mul(one_plus_q_power(n - 1), prev[P]))
    return Result("Prop 5: Q_n(P) = (1 + q^(n-1)) Q_{n-1}(P) for n not in P, n <= %d" % pin_max, ok, "%d cases" % cases)


def proposition_6(n_max):
    """K_n(R+{n-1}) + K_n(R+{r+2, n-1}) = K_n(R+{r+3}) with r = max R and n >= r + 5."""
    ok, cases = True, 0
    for n in range(7, n_max + 1):
        t = peak_table(n)
        for R in t:
            if R and max(R) + 5 <= n:
                r = max(R)
                cases += 1
                ok &= add(t[R + (n - 1,)], t[R + (r + 2, n - 1)]) == t[R + (r + 3,)]
    return Result("Prop 6: K_n(R+{n-1}) + K_n(R+{r+2,n-1}) = K_n(R+{r+3}), n <= %d" % n_max, ok, "%d cases" % cases)


def last_letter_reading(n_max=8):
    """K_n(S) - K_{n-1}(S) counts permutations of [n] with peak set S and last letter not n."""
    ok = True
    for n in range(4, min(n_max, 8) + 1):
        counts = {}
        for w in permutations(range(1, n + 1)):
            if w[-1] != n:
                counts.setdefault(peaks(w), [0] * (n * (n - 1) // 2 + 1))[inversions(w)] += 1
        cur, prev = peak_table(n), peak_table(n - 1)
        for S, row in cur.items():
            if S in prev:
                diff = [x - y for x, y in zip(row, prev[S] + [0] * (len(row) - len(prev[S])))]
                ok &= counts.get(S, [0] * len(row)) == diff
    return Result("Reading of the difference: last letter not n, by brute force, n <= %d" % min(n_max, 8), ok, "")


def reversal_symmetry(n_max):
    """Reversing a permutation sends peak set S to reverse(S) with the same row."""
    ok = all(peak_table(n)[S] == peak_table(n)[reverse_set(S, n)] for n in range(3, n_max + 1) for S in peak_table(n))
    return Result("A peak set and its reverse have the same row, n <= %d" % n_max, ok, "")


def run(peak_max, pin_max):
    results = [palindromic_peak_rows(peak_max), reversal_symmetry(peak_max), proposition_1(pin_max)]
    results += proposition_2(peak_max)
    results.append(proposition_3(peak_max))
    results += proposition_4(peak_max)
    results.append(proposition_5(pin_max))
    results.append(proposition_6(peak_max))
    results.append(last_letter_reading())
    return results
