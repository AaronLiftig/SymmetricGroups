"""Checks against numbers printed in arXiv:2001.07325 that the tables also contain."""
from symgroups import pinnacle_table
from symgroups.reference import TABLE_3

from . import Result


def table_3():
    table = pinnacle_table(8)
    ok = set(table) == set(TABLE_3) and all(sum(table[P]) == v for P, v in TABLE_3.items())
    return [Result("Row sums of the pinnacle rows for n = 8 equal the 35 totals of Table 3", ok, "%d sets" % len(table)),
            Result("|Pin({5}; 8)| = 448", sum(table[(5,)]) == 448, "")]


def run(peak_max, pin_max):
    return table_3()
