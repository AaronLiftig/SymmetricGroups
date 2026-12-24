"""Run every check. Usage: python -m checks [--peak-max 20] [--pinnacle-max 10] [--sheet FILE.xlsx]"""
import argparse
import sys
import time

from . import conjectures, counts, paper, propositions


def main(argv=None):
    parser = argparse.ArgumentParser(prog="python -m checks", description=__doc__)
    parser.add_argument("--peak-max", type=int, default=20,
                        help="largest n for peak sets (default 20, about a minute)")
    parser.add_argument("--pinnacle-max", type=int, default=10,
                        help="largest n for pinnacle sets, by brute force (default 10, about 10 seconds; 11 takes a few minutes)")
    parser.add_argument("--sheet", help="optional: also compare a downloaded .xlsx of the Google Sheet")
    args = parser.parse_args(argv)

    started = time.time()
    results = []
    for module in (propositions, conjectures, counts, paper):
        results += module.run(args.peak_max, args.pinnacle_max)
    for r in results:
        print("%s  %s%s" % ("PASS" if r.ok else "FAIL", r.name, ("  [" + r.detail + "]") if r.detail else ""))
    failed = [r for r in results if not r.ok]

    if args.sheet:
        from symgroups.workbook import check_workbook
        reports = check_workbook(args.sheet)
        print("\nSheet comparison (differences are known entry errors in the sheet, not failures here):")
        for tab, rep in reports.items():
            print("  %s: %d rows, %d cells, %d mismatches" % (tab, rep.rows, rep.cells, len(rep.mismatches)))

    print("\n%d checks, %d passed, %d failed, %.0f seconds" % (len(results), len(results) - len(failed), len(failed), time.time() - started))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
