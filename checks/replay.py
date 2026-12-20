"""Reproduce the finite numerical checks against the bundled Lean sources."""
import argparse
import csv
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent / "Lean"
SOURCES = LEAN / "Extension"
CHECKS = LEAN / "checks"
TESTS = ("examples", "miace", "separator", "barrier", "peak")


def compare_table(new_csv, end):
    """Match outward-rounded strings as well as indices, never binary floats."""
    with (HERE / "bounds.csv").open(newline="", encoding="utf-8") as f:
        reference = list(csv.reader(f))
    with new_csv.open(newline="", encoding="utf-8") as f:
        replay = list(csv.reader(f))
    if len(reference) != 2049 or len(replay) != end + 1:
        raise ValueError("Unexpected number of rows in the interval table")
    for j, (saved, computed) in enumerate(zip(reference, replay)):
        if saved != computed:
            raise ValueError(f"CSV mismatch at row {j}: {saved} vs. {computed}")
    print(f"Matched {end:,} enclosures in checks/bounds.csv.", flush=True)


def run(script, *args):
    print(f"\n--- {script.name} ---", flush=True)
    subprocess.run([sys.executable, "-B", str(script), *map(str, args)], check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("test", choices=("all", *TESTS), nargs="?", default="all")
    parser.add_argument("--end", type=int, default=1024, metavar="N",
                        help="last contact in the peak check (478–2048, default 1024)")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Use Python without -O or PYTHONOPTIMIZE.")
    if not 478 <= args.end <= 2048:
        parser.error("The peak check needs both neighbours of 477. The table ends at 2048.")
    if args.test not in ("all", "peak") and args.end != 1024:
        parser.error("--end applies only to the peak check.")
    for name in TESTS if args.test == "all" else (args.test,):
        if name == "peak":
            with tempfile.TemporaryDirectory() as work:
                csv_path = Path(work) / "replay.csv"
                run(CHECKS / "check_peak.py", SOURCES, "--end", args.end, "--csv", csv_path)
                compare_table(csv_path, args.end)
        elif name == "miace":
            run(HERE / "check_miace.py", SOURCES)
        elif name == "separator":
            run(CHECKS / "check_separator.py", SOURCES)
        else:
            run(CHECKS / f"check_{name}.py")
    print("\nAll requested numerical checks passed.")


if __name__ == "__main__":
    main()
