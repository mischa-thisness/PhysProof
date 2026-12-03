#!/usr/bin/env python3
"""check-orphans.py: fail if a module under PhysProof/ is not imported, directly
or transitively, by the root module PhysProof.lean.

Why: the whole-library gates (axiom confinement, live-axiom inventory, the root
`assert_pure_kernel` pins and `#lint`) run in PhysProof.lean and see only the
modules it imports. The `globs` in lakefile.toml make `lake build` compile every
module, but a module the root does not import still escapes those gates. This
check keeps every module reachable from the root.

Ported from the upstream repository (see MIRROR.md), where it was
scripts/check-orphans.sh. The 2026-05-29 audit recorded there found 8 modules
that nothing imported, so CI never compiled them.

Deliberate standalone modules can be listed in scripts/orphan-allowlist.txt,
one fully qualified module name per line; `#` starts a comment.

Usage:
    python3 scripts/check-orphans.py               # or: make orphan-check
    python3 scripts/check-orphans.py --self-test   # check the checker

Exit status: 0 when no module outside the allowlist is unreachable, 1 when
some are (they are listed), 2 on a usage or setup error.
"""

from __future__ import annotations

import re
import sys
import tempfile
from pathlib import Path

ROOT_MODULE = "PhysProof"
LIB_DIR = "PhysProof"
ALLOWLIST = Path("scripts") / "orphan-allowlist.txt"

# `import A B`, optionally prefixed as in the Lean module system.
IMPORT_RE = re.compile(r"^(?:public\s+|private\s+)?(?:meta\s+)?import\s+(.+)$")
HEADER_KEYWORD_RE = re.compile(r"^(?:module|prelude)\s*$")


def strip_comments(src: str) -> str:
    """Remove `--` line comments and nested `/- ... -/` block comments,
    keeping newlines so that line structure survives."""
    out: list[str] = []
    i, n, depth = 0, len(src), 0
    while i < n:
        two = src[i:i + 2]
        if depth == 0 and two == "--":
            j = src.find("\n", i)
            i = n if j < 0 else j
            continue
        if two == "/-":
            depth += 1
            i += 2
            continue
        if depth > 0 and two == "-/":
            depth -= 1
            i += 2
            continue
        if depth > 0:
            if src[i] == "\n":
                out.append("\n")
            i += 1
            continue
        out.append(src[i])
        i += 1
    return "".join(out)


def header_imports(src: str) -> list[str]:
    """Module names imported in the header of a Lean source file. The header
    ends at the first line that is not blank, `module`, `prelude` or an import."""
    mods: list[str] = []
    for line in strip_comments(src).splitlines():
        line = line.strip()
        if not line or HEADER_KEYWORD_RE.match(line):
            continue
        m = IMPORT_RE.match(line)
        if not m:
            break
        mods.extend(m.group(1).split())
    return mods


def module_path(root: Path, mod: str) -> Path:
    return root.joinpath(*mod.split(".")).with_suffix(".lean")


def all_modules(root: Path) -> set[str]:
    lib = root / LIB_DIR
    return {
        ".".join(p.relative_to(root).with_suffix("").parts)
        for p in lib.rglob("*.lean")
        if p.is_file()
    }


def reachable_modules(root: Path) -> set[str]:
    seen: set[str] = set()
    stack = [ROOT_MODULE]
    while stack:
        mod = stack.pop()
        if mod in seen:
            continue
        seen.add(mod)
        path = module_path(root, mod)
        if not path.is_file():
            continue  # Mathlib, the vendored libraries, Lean core
        src = path.read_text(encoding="utf-8")
        stack.extend(m for m in header_imports(src) if m not in seen)
    return seen


def read_allowlist(path: Path) -> set[str]:
    if not path.is_file():
        return set()
    allowed: set[str] = set()
    for line in path.read_text(encoding="utf-8").splitlines():
        name = line.split("#", 1)[0].strip()
        if name:
            allowed.add(name)
    return allowed


def find_orphans(root: Path, allowlist: set[str]) -> tuple[set[str], list[str], list[str]]:
    mods = all_modules(root)
    unreachable = mods - reachable_modules(root)
    return mods, sorted(unreachable - allowlist), sorted(unreachable & allowlist)


def run(root: Path) -> int:
    if not module_path(root, ROOT_MODULE).is_file() or not (root / LIB_DIR).is_dir():
        print(f"check-orphans: {root} does not contain {ROOT_MODULE}.lean and {LIB_DIR}/",
              file=sys.stderr)
        return 2
    allowlist = read_allowlist(root / ALLOWLIST)
    mods, orphans, allowed = find_orphans(root, allowlist)
    print(f"modules under {LIB_DIR}/: {len(mods)}")
    print(f"reachable from {ROOT_MODULE}.lean: {len(mods) - len(orphans) - len(allowed)}")
    if allowed:
        print(f"allowlisted standalone ({len(allowed)}): " + ", ".join(allowed))
    stale = sorted(allowlist - mods)
    if stale:
        print(f"note: allowlist names modules that do not exist: {', '.join(stale)}")
    if orphans:
        print(f"\nFAIL: {len(orphans)} module(s) not imported from {ROOT_MODULE}.lean, "
              "so the root gates never see them:")
        for o in orphans:
            print(f"  - {o}")
        print(f"\nFix: add `import <Module>` to {ROOT_MODULE}.lean, or, for a deliberate "
              f"standalone module, list it in {ALLOWLIST.as_posix()} with a reason.")
        return 1
    print("\nOK: every module is reachable from the root.")
    return 0


def self_test() -> int:
    files = {
        "PhysProof.lean": "/- doc\nimport PhysProof.Hidden -/\n-- import PhysProof.Hidden\n"
                          "import Mathlib.Data.Real.Basic\nimport PhysProof.A PhysProof.B\n\n"
                          "def x := 1\nimport PhysProof.Late\n",
        "PhysProof/A.lean": "module\n\npublic import PhysProof.Sub.C\n",
        "PhysProof/B.lean": "/-! header -/\n",
        "PhysProof/Sub/C.lean": "",
        "PhysProof/Hidden.lean": "",
        "PhysProof/Late.lean": "",
        "PhysProof/Standalone.lean": "",
        "scripts/orphan-allowlist.txt": "# comment\nPhysProof.Standalone  # scratch\n",
    }
    with tempfile.TemporaryDirectory() as td:
        root = Path(td)
        for rel, text in files.items():
            p = root / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(text, encoding="utf-8")
        mods, orphans, allowed = find_orphans(root, read_allowlist(root / ALLOWLIST))
        checks = [
            (len(mods) == 6, f"module count {len(mods)} != 6"),
            (orphans == ["PhysProof.Hidden", "PhysProof.Late"], f"orphans {orphans}"),
            (allowed == ["PhysProof.Standalone"], f"allowlisted {allowed}"),
            (run(root) == 1, "run() should fail on orphans"),
        ]
        (root / "PhysProof/A.lean").write_text(
            "import PhysProof.Sub.C\nimport PhysProof.Hidden\nimport PhysProof.Late\n",
            encoding="utf-8")
        checks.append((run(root) == 0, "run() should pass once every module is imported"))
    failed = [msg for ok, msg in checks if not ok]
    for msg in failed:
        print(f"self-test FAILED: {msg}", file=sys.stderr)
    print("self-test:", "FAIL" if failed else "OK")
    return 1 if failed else 0


def main(argv: list[str]) -> int:
    if argv == ["--self-test"]:
        return self_test()
    if argv:
        print(__doc__, file=sys.stderr)
        return 2
    return run(Path(__file__).resolve().parent.parent)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
