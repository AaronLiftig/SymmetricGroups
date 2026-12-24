import csv
import io

from symgroups.cli import main


def test_table_text(capsys):
    main(["table", "--kind", "pinnacle", "--n", "4"])
    out = capsys.readouterr().out
    assert "[3]: 0 1 1 0 1 1 0" in out
    assert "[4]: 0 1 3 4 3 1 0" in out


def test_table_csv_for_n_8_totals(capsys):
    main(["table", "--kind", "pinnacle", "--n", "8", "--format", "csv"])
    rows = list(csv.reader(io.StringIO(capsys.readouterr().out)))
    assert len(rows) == 1 + 35
    totals = {r[0]: sum(map(int, r[1:])) for r in rows[1:]}
    assert totals["[5]"] == 448


def test_peak_table_pairs_sets_with_their_reverses(capsys):
    main(["table", "--kind", "peak", "--n", "5"])
    out = capsys.readouterr().out
    assert "[2] [4]" in out and "[2, 4]" in out


def test_single_set(capsys):
    main(["table", "--kind", "peak", "--n", "6", "--set", "2,5", "--format", "csv"])
    rows = list(csv.reader(io.StringIO(capsys.readouterr().out)))
    assert len(rows) == 2 and rows[1][0] == "[2, 5]"


def test_patterns_runs(capsys):
    main(["patterns", "--n-max", "9", "--pinnacle-max", "7"])
    out = capsys.readouterr().out
    assert "Peak sets" in out and "peak in centre" in out
