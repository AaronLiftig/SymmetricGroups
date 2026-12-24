"""Row labels as written in the Google Sheet, for example ``[2, 4, 7] [3, 6, 8]``."""

import re

from .permutations import reverse_set


def format_set(S):
    return "[" + ", ".join(str(s) for s in S) + "]"


def peak_label(S, n):
    """Label for a peak class: the set and its reverse, or one set if they agree."""
    other = reverse_set(S, n)
    if other == tuple(sorted(S)):
        return format_set(S)
    first, second = sorted([tuple(sorted(S)), other])
    return format_set(first) + " " + format_set(second)


def pinnacle_label(P):
    return format_set(P)


def parse_label(text):
    """Sets named in a label, as a list of sorted tuples: ``'[2] [5]'`` gives
    ``[(2,), (5,)]``."""
    sets = []
    for group in re.findall(r"\[([^\]]*)\]", text):
        group = group.strip()
        sets.append(tuple(int(x) for x in group.split(",")) if group else ())
    return sets
