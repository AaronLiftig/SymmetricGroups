"""Checks of the sheet reader, on a small workbook built here, and optionally on
the real sheet."""
import os

import pytest

openpyxl = pytest.importorskip("openpyxl")

from symgroups import peak_table, pinnacle_table
from symgroups.labels import peak_label, pinnacle_label
from symgroups.patterns import modality, peak_classes
from symgroups.workbook import check_workbook


def build_workbook(path, damage=False):
    wb = openpyxl.Workbook()
    ws = wb.active
    ws.title = "Peak"
    row = 2
    for n in (3, 4, 5):
        ws.cell(row, 1, "s%d" % n)
        row += 1
        table = peak_table(n)
        for S in peak_classes(table, n):
            ws.cell(row, 1, peak_label(S, n))
            for k, v in enumerate(table[S]):
                ws.cell(row, 2 + k, v)
            row += 1
    if damage:
        ws.cell(4, 3).value = 99       # a wrong cell in the n = 3 block
    wp = wb.create_sheet("Pinnacle")
    colours = {"unimodal": "FF00FF00", "peak": "FFFF9900", "valley": "FF00FFFF"}
    from openpyxl.styles import PatternFill
    row = 2
    for n in (3, 4, 5):
        wp.cell(row, 1, "s%d" % n)
        row += 1
        table = pinnacle_table(n)
        for P in sorted(table, key=lambda P: (len(P), P)):
            wp.cell(row, 1, pinnacle_label(P))
            if P:
                wp.cell(row, 1).fill = PatternFill("solid", fgColor=colours[modality(table[P])])
            for k, v in enumerate(table[P]):
                wp.cell(row, 2 + k, v)
            row += 1
    wb.save(path)


def test_correct_workbook_has_no_mismatches(tmp_path):
    path = tmp_path / "sheet.xlsx"
    build_workbook(path)
    reports = check_workbook(str(path))
    assert all(not r.mismatches and not r.colour_disagreements for r in reports.values())
    assert reports["Peak"].cells > 0 and reports["Pinnacle"].cells > 0


def test_a_wrong_cell_is_located(tmp_path):
    path = tmp_path / "sheet.xlsx"
    build_workbook(path, damage=True)
    reports = check_workbook(str(path))
    assert [m.cell for m in reports["Peak"].mismatches] == ["Peak!C4"]
    assert reports["Peak"].mismatches[0].sheet == 99
    assert not reports["Pinnacle"].mismatches


REAL = os.environ.get("SYMGROUPS_SHEET")


@pytest.mark.skipif(not REAL, reason="set SYMGROUPS_SHEET to a downloaded copy of the Google Sheet")
def test_real_sheet_has_the_known_entry_errors():
    reports = check_workbook(REAL)
    assert (reports["Peak"].rows, reports["Peak"].cells, len(reports["Peak"].mismatches)) == (85, 4895, 4)
    assert (reports["Pinnacle"].rows, reports["Pinnacle"].cells, len(reports["Pinnacle"].mismatches)) == (272, 10096, 16)
    assert len(reports["Pinnacle"].colour_disagreements) == 1
