#!/usr/bin/env python3
"""Checks that the compiled files of the vendored libraries are the ones that a clean build made.

`record` runs once, on a machine that compiled the vendored libraries from nothing. It writes one checksum over all
their compiled files to PhysProof/Validation/pins/vendored_build.json, which only changes with a `tcb-override`.
`check` runs on a machine that got these files from a download, before the build. If anything differs, it exits with 1,
and the files have to be deleted and compiled again. Without a recorded checksum it also exits with 1.

Lake alone is not enough: it accepts a false compiled file if the record next to it fits.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
import sys
import tomllib
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

SCHEMA = "physproof-vendored-build/v1"
PIN = "PhysProof/Validation/pins/vendored_build.json"
BUILD = ".lake/build/lib/lean"
LIBRARIES = ("OAI", "EllipticPdes")
# Everything that Lean loads for an import. The proofs of a sealed module are in `.olean.private`.
LOADED = (".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig")
# What the compiled files depend on. If one of these changes, the recorded checksum no longer counts. The sources import
# nothing but each other, Lean and Mathlib, so other vendored libraries make no difference.
SOURCES = ("vendor/elliptic-pde", "vendor/openai-pi-exponent", "vendor/openai-math")
VERSIONS = ("lean-toolchain", "lake-manifest.json")
LAKEFILE = "lakefile.toml"


def git(repo: Path, *cmd: str) -> str:
    return subprocess.run(["git", "-C", str(repo), *cmd], check=True, capture_output=True, text=True).stdout.strip()


def inputs(repo: Path) -> dict[str, str]:
    changed = git(repo, "status", "--porcelain", "--ignored", "--", *SOURCES, *VERSIONS, LAKEFILE)
    if changed:
        raise SystemExit(f"These files differ from the commit:\n{changed}")
    lake = tomllib.loads((repo / LAKEFILE).read_text(encoding="utf-8"))
    lake["lean_lib"] = [lib for lib in lake.get("lean_lib", []) if lib.get("srcDir") in SOURCES]
    lake.pop("lean_exe", None)
    settings = hashlib.sha256(json.dumps(lake, sort_keys=True).encode()).hexdigest()
    return {**{p: git(repo, "rev-parse", f"HEAD:{p}") for p in (*SOURCES, *VERSIONS)}, "settings of these libraries": settings}


def compiled_files(repo: Path) -> dict[str, str | int]:
    """One checksum over the names and contents of all files, so that a missing or an extra file changes it too."""
    root = repo / BUILD
    found = [p for lib in LIBRARIES for p in (root / lib).rglob("*")] + [p for lib in LIBRARIES for p in root.glob(f"{lib}.*")]
    files = sorted((p.relative_to(root).as_posix(), p) for p in found if p.is_file() and p.name.endswith(LOADED))

    def checksum(path: Path) -> str:
        with path.open("rb") as f:
            return hashlib.file_digest(f, "sha256").hexdigest()

    with ThreadPoolExecutor() as pool:
        sums = pool.map(checksum, (p for _, p in files))
        lines = "".join(f"{s}  {name}\n" for s, (name, _) in zip(sums, files, strict=True))
    return {
        "modules": sum(name.endswith(".olean") for name, _ in files),
        "files": len(files),
        "bytes": sum(p.stat().st_size for _, p in files),
        "sha256": hashlib.sha256(lines.encode()).hexdigest(),
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("command", choices=("record", "check"))
    ap.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[2])
    args = ap.parse_args(argv)
    pin = args.repo / PIN

    if args.command == "check" and not pin.is_file():
        print(f"No clean build is recorded in {PIN}. Compile the vendored libraries.")
        return 1
    now = {"schema": SCHEMA, "inputs": inputs(args.repo), "compiled": compiled_files(args.repo)}
    count = f"{now['compiled']['files']} compiled files of {now['compiled']['modules']} modules"
    if args.command == "record":
        if not now["compiled"]["files"]:
            print("There are no compiled vendored files to record.")
            return 1
        now["commit"] = git(args.repo, "rev-parse", "HEAD")
        pin.write_text(json.dumps(now, indent=2) + "\n", encoding="utf-8")
        print(f"Recorded {count}.")
        return 0

    want = json.loads(pin.read_text(encoding="utf-8"))
    for part in ("schema", "inputs", "compiled"):
        if want.get(part) != now[part]:
            print(f"The vendored files do not match the recorded clean build ({part}).\n  recorded: {want.get(part)}\n  here:     {now[part]}")
            return 1
    print(f"All {count} match the recorded clean build.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
