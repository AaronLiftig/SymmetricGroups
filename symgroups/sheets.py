"""Optional export of the tables to a Google Sheet.

This reproduces the purpose of the original 2019 script: write the computed rows
into a worksheet, one row per set, with the label in column A and the counts for
length 0, 1, 2, ... in columns B onward.

It needs the ``gspread`` package and a Google service-account key file. The key
file is read from the path given as ``credentials`` or, if that is ``None``, from
the environment variable ``SYMGROUPS_CREDENTIALS``. Never commit the key file.
Share the spreadsheet with the service account's e-mail address first.

Only ``build_rows`` is exercised by the tests. The calls to Google were not run
against a live sheet when this module was written, so try ``dry_run=True`` first.
"""

import os

from .distributions import peak_table, pinnacle_table
from .labels import peak_label, pinnacle_label
from .patterns import modality, peak_classes

CREDENTIALS_ENV = "SYMGROUPS_CREDENTIALS"
# Background colours used for modality, as red, green, blue fractions.
MODALITY_COLOURS = {
    "unimodal": {"red": 0.0, "green": 1.0, "blue": 0.0},
    "peak": {"red": 1.0, "green": 0.6, "blue": 0.0},
    "valley": {"red": 0.0, "green": 1.0, "blue": 1.0},
}


def build_rows(kind, n):
    """Rows to write for S_n: ``[(label, row, modality_or_None), ...]``.

    Peak rows are one per pair {S, reverse of S}. Pinnacle rows are one per set
    and carry their modality, which is what the sheet colours.
    """
    if kind == "peak":
        table = peak_table(n)
        return [(peak_label(S, n), table[S], None) for S in peak_classes(table, n)]
    if kind == "pinnacle":
        table = pinnacle_table(n)
        sets = sorted(table, key=lambda P: (len(P), P))
        return [(pinnacle_label(P), table[P], modality(table[P])) for P in sets]
    raise ValueError("kind must be 'peak' or 'pinnacle'")


def open_worksheet(spreadsheet, worksheet=0, credentials=None):
    """Open one worksheet of a spreadsheet, by spreadsheet title and worksheet
    index or title."""
    try:
        import gspread
    except ImportError as error:
        raise SystemExit("Exporting needs the gspread package: pip install gspread") from error
    path = credentials or os.environ.get(CREDENTIALS_ENV)
    if not path:
        raise SystemExit("Give a credentials file with --credentials or set %s." % CREDENTIALS_ENV)
    client = gspread.service_account(filename=path)
    book = client.open(spreadsheet)
    if isinstance(worksheet, int):
        return book.get_worksheet(worksheet)
    return book.worksheet(worksheet)


def export_table(ws, kind, n, start_row, colour=False):
    """Write the table for S_n into ``ws`` starting at ``start_row`` (1-based).

    One request writes every row. With ``colour=True`` the label cells of pinnacle
    rows are filled by modality. Returns the number of rows written.
    """
    rows = build_rows(kind, n)
    values = [[label] + list(row) for label, row, _ in rows]
    ws.update(range_name="A%d" % start_row, values=values)
    if colour and kind == "pinnacle":
        for offset, (_, _, shape) in enumerate(rows):
            ws.format("A%d" % (start_row + offset),
                      {"backgroundColor": MODALITY_COLOURS[shape]})
    return len(rows)
