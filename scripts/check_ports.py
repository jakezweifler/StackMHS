'''Check full OpenAI ports against the pinned Lean tree.

From the project root run
    python3 scripts/check_ports.py .lake/research/openai-math/lean
Compare stdout with docs/PORTS.tsv. The upstream copy can be sparse if it
contains all ported files and LICENSE. For a Git checkout we check HEAD too.
'''

import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

REV = "25d68c071b4859f800ddbe07a3d51f37830104d2"
PREFIX = "OAI.NumberTheory.Transcendence."
IMPORT = re.compile(r"^([ \t]*(?:public |meta |all )*import )(OAI\.[\w.]+)", re.M)
SOURCE = re.compile(r"^Source lean/(OAI/\S+\.lean)\.", re.M)


def module(path):
    return ".".join(path.with_suffix("").parts)


def require(test, message):
    if not test:
        raise SystemExit(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean_root", type=Path)
    root = parser.parse_args().lean_root.resolve()
    if (root.parent / ".git").exists():
        head = subprocess.check_output(
            ["git", "-C", str(root.parent), "rev-parse", "HEAD"], text=True
        ).strip()
        require(head == REV, f"Unexpected upstream revision {head}")
    license_file = Path("licenses/OpenAI-math-Apache-2.0.txt")
    require((root / "LICENSE").read_bytes() == license_file.read_bytes(), "License mismatch")
    names = {}
    ports = {}
    for path in sorted(Path("StackMHS").rglob("*.lean")):
        data = path.read_bytes().decode()
        if not data.startswith("/-\nAdapted from OpenAI, openai/math,"):
            continue
        notice, delimiter, body = data.partition("-/\n")
        src = SOURCE.search(notice)
        require(delimiter and src and REV in notice and "Apache License 2.0" in notice,
                f"Incomplete port header in {path}")
        source = Path(src[1])
        name = module(source)
        require(name not in names, f"Two full ports of {source}")
        names[name] = module(path)
        ports[source] = path, body
    require(ports, "No source ports found. Run at the root of StackMHS.")
    graph = {}
    for row in Path("docs/OpenAI-imports.tsv").read_text().splitlines()[1:]:
        name, deps = row.split("\t")
        graph[name] = deps.split()
    subset = {s.removeprefix(PREFIX) for s in names}
    for name in sorted(subset.intersection(graph)):
        missing = (set(graph[name]) & graph.keys()) - subset
        require(not missing, f"Unported imports of {name}: {sorted(missing)}")
    counts = Counter()
    print("upstream\tsha256\tlocal\tbody_after_import_rewrite")
    for source, (path, body) in sorted(ports.items()):
        original = (root / source).read_bytes()
        expected = IMPORT.sub(lambda m: m[1] + names[m[2]], original.decode())
        require(not IMPORT.search(body), f"External OAI import remains in {path}")
        kind = "identical" if body == expected else "modified"
        counts[kind] += 1
        print("lean" / source, sha256(original).hexdigest(), path, kind, sep="\t")
    print(f"{len(ports)} full ports, {counts['identical']} identical bodies after imports, "
          f"{counts['modified']} modified, {len(subset.intersection(graph))}/{len(graph)} "
          "in the geometric proof graph", file=sys.stderr)


if __name__ == "__main__":
    main()
