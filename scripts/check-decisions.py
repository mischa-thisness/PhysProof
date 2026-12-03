#!/usr/bin/env python3
"""Check that docs/decisions/README.md registers every decision id cited in Lean.

Lean comments cite owner decisions by id, in the form prop-YYYY-MM-DD-NNN.
docs/decisions/README.md holds one table row per id. This script fails when
an id is cited in PhysProof.lean or under PhysProof/ without a row, when a
row's id is no longer cited anywhere, when an id has two rows, or when a
row's status is not one of the documented values.

Usage:
  python3 scripts/check-decisions.py              # check (exit 1 on a mismatch)
  python3 scripts/check-decisions.py --list       # print each cited id and its files
  python3 scripts/check-decisions.py --self-test  # run the script's own tests
"""

from __future__ import annotations

import argparse
import re
import sys
import tempfile
from pathlib import Path

ID_RE = re.compile(r"\bprop-\d{4}-\d{2}-\d{2}-\d{3}\b")
# A register row: | `prop-...` | status ... | ...
ROW_RE = re.compile(r"^\|\s*`?(prop-\d{4}-\d{2}-\d{2}-\d{3})`?\s*\|\s*([a-z-]+)")
STATUSES = {"open", "approved", "rejected", "expired", "done", "unrecorded"}
REGISTER = Path("docs/decisions/README.md")


def lean_sources(root: Path) -> list[Path]:
    files = []
    top = root / "PhysProof.lean"
    if top.is_file():
        files.append(top)
    tree = root / "PhysProof"
    if tree.is_dir():
        files.extend(sorted(tree.rglob("*.lean")))
    return files


def cited_ids(root: Path) -> dict[str, list[str]]:
    cites: dict[str, list[str]] = {}
    for path in lean_sources(root):
        text = path.read_text(encoding="utf-8", errors="replace")
        rel = path.relative_to(root).as_posix()
        for pid in sorted(set(ID_RE.findall(text))):
            cites.setdefault(pid, []).append(rel)
    return cites


def register_rows(root: Path) -> list[tuple[int, str, str]]:
    path = root / REGISTER
    if not path.is_file():
        return []
    rows = []
    for n, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        m = ROW_RE.match(line)
        if m:
            rows.append((n, m.group(1), m.group(2)))
    return rows


def check(root: Path) -> list[str]:
    problems = []
    if not (root / REGISTER).is_file():
        return [f"{REGISTER.as_posix()} is missing"]
    cites = cited_ids(root)
    rows = register_rows(root)
    seen: dict[str, int] = {}
    for line, pid, status in rows:
        if pid in seen:
            problems.append(f"{REGISTER.as_posix()}:{line}: {pid} is registered twice "
                            f"(first at line {seen[pid]})")
        seen.setdefault(pid, line)
        if status not in STATUSES:
            problems.append(f"{REGISTER.as_posix()}:{line}: {pid} has status '{status}'; "
                            f"expected one of {', '.join(sorted(STATUSES))}")
        if pid not in cites:
            problems.append(f"{REGISTER.as_posix()}:{line}: {pid} is not cited in any Lean "
                            f"file; remove the row or restore the citation")
    for pid in sorted(cites):
        if pid not in seen:
            problems.append(f"{pid} is cited in {', '.join(cites[pid])} but has no row in "
                            f"{REGISTER.as_posix()}")
    return problems


def self_test() -> int:
    failures = []

    def case(name: str, lean: dict[str, str], register: str | None, expect: list[str]) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for rel, text in lean.items():
                p = root / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(text, encoding="utf-8")
            if register is not None:
                p = root / REGISTER
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(register, encoding="utf-8")
            got = check(root)
            for needle in expect:
                if not any(needle in g for g in got):
                    failures.append(f"{name}: expected a problem containing '{needle}', got {got}")
            if not expect and got:
                failures.append(f"{name}: expected no problems, got {got}")

    head = "| Id | Status | Subject |\n| --- | --- | --- |\n"
    a = "prop-2026-01-02-001"
    b = "prop-2026-01-02-002"
    case("clean", {"PhysProof.lean": f"-- see {a}\n", "PhysProof/X.lean": f"/- {b} -/\n"},
         head + f"| `{a}` | approved | x |\n| `{b}` | expired | y |\n", [])
    case("missing row", {"PhysProof/X.lean": f"-- {a} and {b}\n"},
         head + f"| `{a}` | open | x |\n", [f"{b} is cited in PhysProof/X.lean"])
    case("stale row", {"PhysProof/X.lean": f"-- {a}\n"},
         head + f"| `{a}` | open | x |\n| `{b}` | open | y |\n", [f"{b} is not cited"])
    case("duplicate row", {"PhysProof/X.lean": f"-- {a}\n"},
         head + f"| `{a}` | open | x |\n| `{a}` | done | x |\n", ["registered twice"])
    case("bad status", {"PhysProof/X.lean": f"-- {a}\n"},
         head + f"| `{a}` | maybe | x |\n", ["has status 'maybe'"])
    case("no register", {"PhysProof/X.lean": f"-- {a}\n"}, None, ["is missing"])
    case("ignores other trees", {"vendor/Y.lean": f"-- {a}\n"}, head, [])
    case("id must be whole", {"PhysProof/X.lean": "-- prop-2026-01-02-0011\n"}, head, [])

    for f in failures:
        print(f"FAIL {f}")
    print(f"check-decisions self-test: {8 - len(failures)}/8 cases passed")
    return 1 if failures else 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--root", type=Path, default=Path(__file__).resolve().parent.parent)
    ap.add_argument("--list", action="store_true", help="print each cited id and its files")
    ap.add_argument("--self-test", action="store_true", help="run the built-in tests")
    args = ap.parse_args()
    if args.self_test:
        return self_test()
    if args.list:
        for pid, files in sorted(cited_ids(args.root).items()):
            print(pid)
            for f in files:
                print(f"  {f}")
        return 0
    problems = check(args.root)
    cites = cited_ids(args.root)
    print(f"decision ids cited in Lean: {len(cites)}")
    print(f"rows in {REGISTER.as_posix()}: {len(register_rows(args.root))}")
    if problems:
        print()
        for p in problems:
            print(f"error: {p}")
        return 1
    print("\nOK: every cited decision id is registered.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
