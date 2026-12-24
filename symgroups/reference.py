"""Reference values that the computations are checked against.

All are exact counts that can be recomputed; they are kept here as fixed data so
a mistake in the code cannot also change the expected answer.
"""

# Number of peak sets of [n] is the Fibonacci number F(n). Index 1 is n = 1.
PEAK_SET_COUNTS = {1: 1, 2: 1, 3: 2, 4: 3, 5: 5, 6: 8, 7: 13, 8: 21, 9: 34, 10: 55,
                   11: 89, 12: 144}

# Number of pinnacle sets of [n] is binomial(n-1, floor((n-1)/2)), OEIS A001405.
PINNACLE_SET_COUNTS = {3: 2, 4: 3, 5: 6, 6: 10, 7: 20, 8: 35, 9: 70, 10: 126,
                       11: 252, 12: 462}

# Total number of permutations with each pinnacle set P of [8]. These are the
# numbers |Pin(P; 8)| listed for all 35 pinnacle sets in Table 3 of
# arXiv:2001.07325.
TABLE_3 = {
    (): 128, (3,): 64, (4,): 192, (5,): 448, (6,): 960, (7,): 1984, (8,): 4032,
    (3, 5): 32, (3, 6): 96, (3, 7): 224, (3, 8): 480, (4, 5): 96, (4, 6): 288,
    (4, 7): 672, (4, 8): 1440, (5, 6): 576, (5, 7): 1376, (5, 8): 2976,
    (6, 7): 2400, (6, 8): 5280, (7, 8): 8640,
    (3, 5, 7): 16, (3, 5, 8): 48, (3, 6, 7): 48, (3, 6, 8): 144, (3, 7, 8): 288,
    (4, 5, 7): 48, (4, 5, 8): 144, (4, 6, 7): 144, (4, 6, 8): 432, (4, 7, 8): 864,
    (5, 6, 7): 288, (5, 6, 8): 864, (5, 7, 8): 1728, (6, 7, 8): 2880,
}

# Counts found by this repository, n = 1..15 and n = 3..15 (see the README).
DISTINCT_PEAK_ROWS = [1, 1, 2, 2, 4, 5, 9, 12, 20, 29, 47, 70, 111, 169, 267]
SUM_RELATIONS = {n: v for n, v in zip(range(3, 16), [0, 0, 1, 1, 3, 5, 11, 19, 45, 77, 191, 347, 806])}
SUM_RELATIONS_DISTINCT = {n: v for n, v in zip(range(3, 16), [0, 0, 1, 1, 3, 5, 9, 17, 31, 51, 87, 156, 254])}

# Pinnacle rows by shape, n = 3..12: (unimodal, peak in centre, valley in centre),
# counting non-empty pinnacle sets.
MODALITY_COUNTS = {
    3: (1, 0, 0), 4: (1, 0, 1), 5: (2, 1, 2), 6: (2, 2, 5), 7: (5, 6, 8),
    8: (9, 10, 15), 9: (18, 22, 29), 10: (36, 41, 48), 11: (76, 80, 95),
    12: (138, 146, 177),
}
