import pytest

from symgroups.sheets import build_rows, export_table


class FakeWorksheet:
    def __init__(self):
        self.updates, self.formats = [], []

    def update(self, range_name, values):
        self.updates.append((range_name, values))

    def format(self, cell, style):
        self.formats.append((cell, style))


def test_peak_rows_are_labelled_like_the_sheet():
    rows = build_rows("peak", 6)
    labels = [label for label, _, _ in rows]
    assert "[2] [5]" in labels and "[2, 4] [3, 5]" in labels
    assert len(rows) == 5      # 8 peak sets of [6], 5 up to reversal


def test_export_writes_label_then_counts_in_one_request():
    ws = FakeWorksheet()
    written = export_table(ws, "pinnacle", 4, start_row=10, colour=True)
    assert written == 3
    (range_name, values), = ws.updates
    assert range_name == "A10"
    assert values[1] == ["[3]", 0, 1, 1, 0, 1, 1, 0]
    assert ws.formats[1][0] == "A11"        # the [3] row has a valley in the centre
    assert ws.formats[1][1]["backgroundColor"]["blue"] == 1.0


def test_bad_kind():
    with pytest.raises(ValueError):
        build_rows("pinnacles", 4)
