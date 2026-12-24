"""Read the tables from a downloaded copy of the Google Sheet and check them.

Download the sheet as .xlsx (File, Download, Microsoft Excel) and pass the path to
``check_workbook``. Needs ``openpyxl``. Cached cell values are read, so formulas
that mirror the second half of a row are compared by their value.

Layout assumed (the layout of the published sheet):

* Tab ``Peak``, rows 2 to 102, and tab ``Pinnacle``, rows 2 to 300, hold the main
  tables. A cell of column A reading ``s8`` starts the block for n = 8. Each row
  after it starts with a label such as ``[2] [5]`` or ``[3, 8]`` and then holds
  the row from length 0 (column B) to length n(n-1)/2.
* The label of a pinnacle row is coloured green, orange or cyan by modality.
"""

import re
from dataclasses import dataclass, field

from .distributions import peak_table, pinnacle_table
from .labels import parse_label
from .patterns import modality

MAIN_TABLES = {"Peak": 102, "Pinnacle": 300}
FILL_NAMES = {
    "FF00FF00": "green", "FFFF9900": "orange", "FF00FFFF": "cyan",
    "FFFFFF00": "yellow", "FF0000FF": "blue", "FFFF00FF": "magenta",
}
COLOUR_TO_MODALITY = {"green": "unimodal", "orange": "peak", "cyan": "valley"}


@dataclass
class SheetRow:
    tab: str
    row: int
    n: int
    label: str
    sets: list
    values: list
    label_fill: str = None


@dataclass
class Mismatch:
    cell: str
    n: int
    set: tuple
    length: int
    sheet: object
    computed: int

    def __str__(self):
        return ("%s n=%d set=%s length=%d: sheet=%s computed=%d"
                % (self.cell, self.n, list(self.set), self.length, self.sheet, self.computed))


@dataclass
class TabReport:
    tab: str
    rows: int = 0
    cells: int = 0
    mismatches: list = field(default_factory=list)
    unknown_sets: list = field(default_factory=list)
    colour_checked: int = 0
    colour_disagreements: list = field(default_factory=list)


def _fill_name(cell):
    if cell.fill is None or not cell.fill.fill_type:
        return None
    rgb = str(cell.fill.fgColor.rgb)
    return FILL_NAMES.get(rgb, rgb)


def read_main_tables(path):
    """Rows of the main tables of both tabs: ``{tab: [SheetRow, ...]}``."""
    import openpyxl
    workbook = openpyxl.load_workbook(path, data_only=True)
    tables = {}
    for tab, last_row in MAIN_TABLES.items():
        ws = workbook[tab]
        rows, n = [], None
        for r in range(2, last_row + 1):
            a = ws.cell(r, 1).value
            if isinstance(a, str) and re.fullmatch(r"s\d+", a.strip()):
                n = int(a.strip()[1:])
                continue
            if n is None or not isinstance(a, str) or not a.strip().startswith("["):
                continue
            values = []
            for k in range(n * (n - 1) // 2 + 1):
                v = ws.cell(r, 2 + k).value
                values.append(None if v is None else int(v))
            rows.append(SheetRow(tab, r, n, a.strip(), parse_label(a), values,
                                 _fill_name(ws.cell(r, 1))))
        tables[tab] = rows
    return tables


def check_workbook(path):
    """Compare every row of the main tables with a fresh computation.

    Returns ``{tab: TabReport}``. Empty cells count as zero, as in the sheet. A
    peak row labelled with two sets (a set and its reverse) is compared against
    both, so a wrong cell in such a row is reported once for each set.
    """
    from openpyxl.utils import get_column_letter
    tables = read_main_tables(path)
    reports = {}
    for tab, rows in tables.items():
        computed = {}
        report = TabReport(tab)
        for row in rows:
            if row.n not in computed:
                computed[row.n] = peak_table(row.n) if tab == "Peak" else pinnacle_table(row.n)
            report.rows += 1
            for S in row.sets:
                expected = computed[row.n].get(S)
                if expected is None:
                    report.unknown_sets.append("%s!A%d %s: %s is not a valid set for n=%d"
                                               % (tab, row.row, row.label, list(S), row.n))
                    continue
                for k, (got, want) in enumerate(zip(row.values, expected)):
                    report.cells += 1
                    if (got or 0) != want:
                        cell = "%s!%s%d" % (tab, get_column_letter(2 + k), row.row)
                        report.mismatches.append(Mismatch(cell, row.n, S, k, got, want))
            if tab == "Pinnacle" and row.sets != [()]:
                wanted = COLOUR_TO_MODALITY.get(row.label_fill)
                actual = modality(computed[row.n][row.sets[0]])
                report.colour_checked += 1
                if wanted != actual:
                    report.colour_disagreements.append(
                        "Pinnacle!A%d n=%d %s: colour %s, computed %s"
                        % (row.row, row.n, row.label, row.label_fill, actual))
        reports[tab] = report
    return reports
