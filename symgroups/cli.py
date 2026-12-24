"""Command line interface: ``python -m symgroups COMMAND ...``."""

import argparse
import csv
import sys

from .distributions import peak_table, pinnacle_table
from .labels import format_set, peak_label, pinnacle_label
from .patterns import (coincident_rows, count_sum_relations, distinct_rows, is_log_concave,
                       is_palindromic, is_unimodal, modality, peak_classes)


def _parse_set(text):
    return tuple(sorted(int(x) for x in text.split(",") if x.strip()))


def _table_rows(kind, n):
    """``[(label, row), ...]`` for one table, in the order of the sheet's columns."""
    if kind == "peak":
        table = peak_table(n)
        return [(peak_label(S, n), table[S]) for S in peak_classes(table, n)]
    table = pinnacle_table(n)
    return [(pinnacle_label(P), table[P]) for P in sorted(table, key=lambda P: (len(P), P))]


def cmd_table(args):
    rows = _table_rows(args.kind, args.n)
    if args.set is not None:
        wanted = _parse_set(args.set)
        rows = [(label, row) for label, row in rows
                if wanted in _labelled_sets(label)]
        if not rows:
            sys.exit("No %s set %s for n = %d." % (args.kind, format_set(wanted), args.n))
    if args.format == "csv":
        out = csv.writer(sys.stdout, lineterminator="\n")
        out.writerow(["set"] + ["length_%d" % k for k in range(len(rows[0][1]))])
        for label, row in rows:
            out.writerow([label] + row)
    else:
        print("%s sets of S_%d: number of permutations of each length 0, 1, 2, ..." % (args.kind, args.n))
        for label, row in rows:
            print("%s: %s" % (label, " ".join(map(str, row))))


def _labelled_sets(label):
    from .labels import parse_label
    return parse_label(label)


def cmd_check_sheet(args):
    from .workbook import check_workbook
    reports = check_workbook(args.path)
    failed = False
    for tab, report in reports.items():
        print("%s: %d rows, %d cells compared, %d mismatches"
              % (tab, report.rows, report.cells, len(report.mismatches)))
        for line in report.unknown_sets:
            print("  " + line)
        for mismatch in report.mismatches:
            print("  " + str(mismatch))
        if report.colour_checked:
            print("%s label colours: %d of %d agree with the computed shape"
                  % (tab, report.colour_checked - len(report.colour_disagreements), report.colour_checked))
            for line in report.colour_disagreements:
                print("  " + line)
        failed = failed or report.mismatches or report.unknown_sets
    return 1 if failed else 0


def cmd_patterns(args):
    tables = {n: peak_table(n) for n in range(3, args.n_max + 1)}
    print("Peak sets (fast recursion), n = 3 to %d" % args.n_max)
    print("classes = sets up to reversal; distinct = different rows; relations = K(A) + K(B) = K(C)")
    print("%3s %6s %8s %9s %10s %12s %6s %6s  %s"
          % ("n", "sets", "classes", "distinct", "relations", "distinct rel.", "palin.", "unimod", "not log-concave"))
    for n, table in tables.items():
        relations, distinct_rel = count_sum_relations(table, n)
        bad = [format_set(S) if S else "empty set" for S in table if not is_log_concave(table[S])]
        print("%3d %6d %8d %9d %10d %12d %6s %6s  %s"
              % (n, len(table), len(peak_classes(table, n)), distinct_rows(table, n),
                 relations, distinct_rel,
                 all(is_palindromic(r) for r in table.values()),
                 all(is_unimodal(r) for r in table.values()),
                 ", ".join(bad) or "none"))
    print()
    print("Pinnacle sets (brute force), n = 3 to %d" % args.pinnacle_max)
    print("%3s %6s %9s %14s %16s" % ("n", "sets", "unimodal", "peak in centre", "valley in centre"))
    for n in range(3, args.pinnacle_max + 1):
        counts = {"unimodal": 0, "peak": 0, "valley": 0}
        table = pinnacle_table(n)
        for P, row in table.items():
            if P:
                counts[modality(row)] += 1
        print("%3d %6d %9d %14d %16d" % (n, len(table), counts["unimodal"], counts["peak"], counts["valley"]))
    print("(The empty set is unimodal for every n and is counted only under 'sets'.)")


def cmd_export_sheet(args):
    from .sheets import build_rows, export_table, open_worksheet
    if args.dry_run:
        for label, row, shape in build_rows(args.kind, args.n):
            print(label, row, shape or "")
        return 0
    worksheet = open_worksheet(args.spreadsheet, args.worksheet, args.credentials)
    written = export_table(worksheet, args.kind, args.n, args.start_row, colour=args.colour)
    print("Wrote %d rows starting at row %d." % (written, args.start_row))
    return 0


def build_parser():
    parser = argparse.ArgumentParser(
        prog="python -m symgroups",
        description="Length distributions of permutations with a fixed peak set or pinnacle set.")
    sub = parser.add_subparsers(dest="command", required=True)

    p = sub.add_parser("table", help="print the table for one n")
    p.add_argument("--kind", choices=["peak", "pinnacle"], required=True)
    p.add_argument("--n", type=int, required=True)
    p.add_argument("--set", help="only the row for this set, for example 2,5")
    p.add_argument("--format", choices=["text", "csv"], default="text")
    p.set_defaults(func=cmd_table)

    p = sub.add_parser("check-sheet", help="compare a downloaded .xlsx of the sheet with the computed tables")
    p.add_argument("path")
    p.set_defaults(func=cmd_check_sheet)

    p = sub.add_parser("patterns", help="summary counts and shape tests")
    p.add_argument("--n-max", type=int, default=12, help="largest n for peak sets (default 12)")
    p.add_argument("--pinnacle-max", type=int, default=9,
                   help="largest n for pinnacle sets, by brute force (default 9; 11 takes a few minutes)")
    p.set_defaults(func=cmd_patterns)

    p = sub.add_parser("export-sheet", help="write a table into a Google Sheet (needs gspread)")
    p.add_argument("--kind", choices=["peak", "pinnacle"], required=True)
    p.add_argument("--n", type=int, required=True)
    p.add_argument("--spreadsheet", help="title of the spreadsheet")
    p.add_argument("--worksheet", default=0, type=lambda x: int(x) if x.isdigit() else x,
                   help="worksheet index or title (default 0)")
    p.add_argument("--start-row", type=int, default=1)
    p.add_argument("--credentials", help="service-account key file (or set SYMGROUPS_CREDENTIALS)")
    p.add_argument("--colour", action="store_true", help="colour pinnacle labels by shape")
    p.add_argument("--dry-run", action="store_true", help="print the rows instead of writing them")
    p.set_defaults(func=cmd_export_sheet)
    return parser


def main(argv=None):
    args = build_parser().parse_args(argv)
    if args.command == "export-sheet" and not args.dry_run and not args.spreadsheet:
        sys.exit("export-sheet needs --spreadsheet (or use --dry-run).")
    return args.func(args) or 0


if __name__ == "__main__":
    sys.exit(main())
