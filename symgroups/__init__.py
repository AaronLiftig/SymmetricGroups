"""Length distributions of permutations with a fixed peak set or pinnacle set."""

from .distributions import brute_force_tables, distribution_row, peak_table, pinnacle_table
from .permutations import inversions, peaks, pinnacles

__version__ = "1.0.0"
__all__ = [
    "brute_force_tables", "distribution_row", "peak_table", "pinnacle_table",
    "inversions", "peaks", "pinnacles",
]
