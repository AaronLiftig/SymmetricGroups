"""Checks of every proposition and conjecture stated in the README.

Run all of them with ``python -m checks`` from the repository root.
"""
from collections import namedtuple

Result = namedtuple("Result", "name ok detail")
