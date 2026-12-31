'''Audit OpenAI ports against pinned Lean sources.

From the project root run
    python3 scripts/check_ports.py .lake/research/openai-math/lean
Compare stdout with docs/PORTS.tsv. The upstream copy can be sparse if it
contains all ported files and LICENSE. For a Git checkout we check HEAD too.
Use --singular-root for the separate singular cohomology revision. This
checks its source files and notices without adding partial ports to stdout.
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

SINGULAR_REV = "0364b3e06d1c3b91010358658966a9ae79491f15"
SINGULAR = Path("OAI/AlgebraicTopology/Cohomology/Singular")
SINGULAR_SOURCES = {
    "Basic": "6d5248af55793f2c6d0ad85485dc96634fb25a541b40c5ac3185bb15d6a6512a",
    "Coefficients": "36b8f4a62d054714c47e1b9713c68581e3fd1fc0113ca9d59af3938e9e55e33c",
    "ContinuousFormulas": "15239a851c3adf604320fe20e08af9d3f6cbb288d7000f7ffe315d4d894c2889",
    "Formulas": "dc5c18b9929ce1b52b02865b3d7bcc4e0e3c19232a05ede1d09e4be0e5c9e589",
    "Functor": "ddf77e639a3e36c7b80cb14644461613fb898e294be7beb2023e9b6ffcb1952f",
}
SINGULAR_EXTRACTS = {
    "Basic": {"Basic"},
    "Evaluation": {"Coefficients", "Formulas", "ContinuousFormulas"},
    "Functor": {"Functor"},
    "Pullback": {"Formulas", "ContinuousFormulas"},
}


def module(path):
    return ".".join(path.with_suffix("").parts)


def require(test, message):
    if not test:
        raise SystemExit(message)


def check_root(root, revision):
    if (root.parent / ".git").exists():
        head = subprocess.check_output(
            ["git", "-C", str(root.parent), "rev-parse", "HEAD"],
            universal_newlines=True,
        ).strip()
        require(head == revision, f"Unexpected upstream revision {head}")
    license_file = Path("licenses/OpenAI-math-Apache-2.0.txt")
    require((root / "LICENSE").read_bytes() == license_file.read_bytes(), "License mismatch")


def check_singular(root):
    check_root(root, SINGULAR_REV)
    for name, expected in SINGULAR_SOURCES.items():
        source = root / SINGULAR / f"{name}.lean"
        require(sha256(source.read_bytes()).hexdigest() == expected, f"Source mismatch in {source}")
    for module_name, sources in SINGULAR_EXTRACTS.items():
        path = Path("StackMHS/Betti/Classical") / f"{module_name}.lean"
        header, sep, body = path.read_text().partition("-/\n")
        expected = {str(SINGULAR / f"{name}.lean") for name in sources}
        require(sep and SINGULAR_REV in header and "Apache License 2.0" in header
                and "openai/math" in header and set(SOURCE.findall(header)) == expected,
                f"Incomplete singular cohomology notice in {path}")
        require(not IMPORT.search(body), f"External OAI import remains in {path}")
    print(f"Checked {len(SINGULAR_SOURCES)} singular cohomology sources and "
          f"{len(SINGULAR_EXTRACTS)} adaptation notices.", file=sys.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean_root", type=Path)
    parser.add_argument("--singular-root", type=Path, help="lean/ at the second OpenAI revision")
    args = parser.parse_args()
    root = args.lean_root.resolve()
    check_root(root, REV)
    if args.singular_root:
        check_singular(args.singular_root.resolve())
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
    require(all(s.startswith(PREFIX) for s in names), "Unexpected full-port namespace")
    subset = {s[len(PREFIX):] for s in names}
    graph = {}
    coverage = []
    for label in ("OpenAI", "Poincare", "PoincareMHS"):
        rows = Path(f"docs/{label}-imports.tsv").read_text().splitlines()[1:]
        dependencies = {}
        for row in rows:
            name, deps = row.split("\t")
            require(name not in dependencies, f"Duplicate {name} in {label} graph")
            require(name not in graph or deps == graph[name], f"Imports disagree for {name}")
            for dep in deps.split():
                if not dep.startswith(("Mathlib.", "Lean.")):
                    require(dep in dependencies, f"Missing prerequisite {dep} of {name} in {label}")
            dependencies[name] = deps
        missing = dependencies.keys() - subset
        require(not missing, f"Unported modules in {label} graph: {sorted(missing)}")
        graph.update(dependencies)
        coverage.append(f"{label} graph {len(dependencies)}")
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
          f"{counts['modified']} modified, {', '.join(coverage)}, "
          f"{len(graph)} in their union", file=sys.stderr)


if __name__ == "__main__":
    main()
