"""Run after the combined build with lake env python3 scripts/check_tests.py."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import subprocess
import sys


ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED = {
    "StackMHS.Main.schemes",
    "StackMHS.Main.smoothProjective",
    "StackMHS.Main.stackWeights",
    "StackMHS.Main.smoothStack",
    "StackMHS.Main.openComparison",
    "StackMHS.Main.topWeight",
    "StackMHS.Boundary.NCAtlas.stackPairing_perfect",
    "StackMHS.Boundary.NCAtlas.stackPoincareIso",
    "StackMHS.Boundary.NCAtlas.stackBoundary_surjective",
    "StackMHS.Boundary.NCAtlas.stackBoundary_shortExact",
    "StackMHS.Boundary.NCAtlas.orbitBoundary_surjective",
    "StackMHS.Examples.ClassifyingS3.degreeZero",
    "StackMHS.Examples.ClassifyingS3.degreeTwo",
    "StackMHS.Examples.MultiplicativeGroup.cohomology",
    "StackMHS.Examples.PuncturedCurve.weights",
    "StackMHS.Examples.NodalCurve.genus_two",
}
REPORT = re.compile(
    r"^'(.+?)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",
    re.MULTILINE,
)


def audit(output, expected):
    """Require one complete report per query, including multiline axiom lists."""
    reports = REPORT.findall(output)
    if len(reports) != expected or output.count("depends on axioms:") != sum(
        bool(items) for _, items in reports
    ):
        raise ValueError(f"expected {expected} complete axiom reports, parsed {len(reports)}")
    for name, items in reports:
        extra = {item.strip() for item in items.split(",")} - ALLOWED - {""}
        if extra:
            raise ValueError(f"{name} requires {sorted(extra)}")
    return [name for name, _ in reports]


def check(path, logs):
    result = subprocess.run(
        ["lean", "-j1", str(path)], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True
    )
    if logs:
        (logs / (path.stem + ".log")).write_text(result.stdout)
    if result.returncode:
        raise ValueError(f"Lean exited with code {result.returncode}\n{result.stdout}")
    queries = re.findall(r"^\s*#print\s+axioms\b", path.read_text(), re.MULTILINE)
    return audit(result.stdout, len(queries))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1, help="parallel Lean processes")
    parser.add_argument("--logs", type=Path, help="directory for per-test Lean output")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if args.logs:
        args.logs.mkdir(parents=True, exist_ok=True)
    paths = sorted(Path("tests").glob("*.lean"))
    names, failures = [], []
    with ThreadPoolExecutor(args.jobs) as pool:
        tasks = {path: pool.submit(check, path, args.logs) for path in paths}
        for path, task in tasks.items():
            try:
                checked = task.result()
                names.extend(checked)
                print(f"PASS {path} ({len(checked)} reports)", flush=True)
            except (OSError, ValueError) as err:
                failures.append(path)
                print(f"FAIL {path}\n{err}", file=sys.stderr, flush=True)
    missing = REQUIRED - set(names)
    if missing:
        print("Missing required reports", *sorted(missing), sep="\n", file=sys.stderr)
    print(f"{len(paths) - len(failures)}/{len(paths)} tests passed, "
          f"{len(names)} reports for {len(set(names))} distinct declarations")
    return int(bool(failures or missing))


if __name__ == "__main__":
    sys.exit(main())
