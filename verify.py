#!/usr/bin/env python3
"""Build the project, recheck imported modules, and audit theorem axioms."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FINAL_THEOREM = "Planar.planar_gates_of_hell_bound"


def run(command: list[str], destination: Path) -> None:
    with destination.open("w", encoding="utf-8") as stream:
        result = subprocess.run(command, cwd=ROOT, stdout=stream,
                                stderr=subprocess.STDOUT, text=True)
    if result.returncode:
        print(destination.read_text(encoding="utf-8"), file=sys.stderr)
        raise SystemExit(f"Command failed with exit {result.returncode}: {command}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default="lake", help="Lake executable (default: lake)")
    parser.add_argument("--fetch-cache", action="store_true",
                        help="Fetch the mathlib cache for the imports used by this project")
    args = parser.parse_args()
    report = ROOT / "verification"
    report.mkdir(exist_ok=True)
    sources = [ROOT / "Planar.lean", ROOT / "AxiomAudit.lean"] + sorted((ROOT / "Planar").glob("*.lean"))
    forbidden = re.compile(r"\b(?:sorry|admit|axiom|unsafe|implemented_by|extern|native_decide)\b")
    for source in sources:
        for lineno, line in enumerate(source.read_text(encoding="utf-8").splitlines(), 1):
            if forbidden.search(line):
                raise SystemExit(f"Forbidden proof/admission token: {source.relative_to(ROOT)}:{lineno}")
    if args.fetch_cache:
        imports = sorted({name for source in sources
                          for name in re.findall(r"^import (Mathlib\.[\w.]+)$",
                                                 source.read_text(encoding="utf-8"), re.M)})
        run([args.lake, "exe", "cache", "get", *imports], report / "cache.log")
    run([args.lake, "env", "lean", "--version"], report / "lean_version.txt")
    run([args.lake, "build"], report / "build.log")
    # Lean's --trust=0 also type-checks all imported modules.
    run([args.lake, "env", "lean", "--trust=0", "AxiomAudit.lean"], report / "axioms.log")
    audit = (report / "axioms.log").read_text(encoding="utf-8")
    results = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", audit)
    if len(results) != 15 or FINAL_THEOREM not in {name for name, _ in results}:
        raise SystemExit("The expected 15 theorem audits, including the final theorem, were not found.")
    theorem_axioms = {}
    for name, names in results:
        axioms = {item.strip() for item in names.split(",") if item.strip()}
        if not axioms <= ALLOWED_AXIOMS:
            raise SystemExit(f"Unexpected axioms in {name}: {axioms - ALLOWED_AXIOMS}")
        theorem_axioms[name] = sorted(axioms)
    if "sorryAx" in audit:
        raise SystemExit("An admitted proof appears in the axiom audit.")
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    mathlib = next(package for package in manifest["packages"] if package["name"] == "mathlib")
    summary = {
        "result": "PASS",
        "lean_version": (report / "lean_version.txt").read_text(encoding="utf-8").strip(),
        "mathlib_revision": mathlib["rev"],
        "build_exit_code": 0,
        "trust_zero_audit_exit_code": 0,
        "forbidden_source_tokens": [],
        "theorem_axioms": theorem_axioms,
        "source_sha256": {str(path.relative_to(ROOT)): hashlib.sha256(path.read_bytes()).hexdigest()
                          for path in sources},
    }
    (report / "summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print("PASS: full build, trust-zero recheck, source scan, and all 15 axiom audits.")
    print(f"Final theorem: {FINAL_THEOREM}")
    print("Allowed foundational axioms only: propext, Classical.choice, Quot.sound.")


if __name__ == "__main__":
    main()
