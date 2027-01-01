#!/usr/bin/env python3
"""Checks that the compiled files of the vendored libraries are the ones that a clean build made.

`record` runs once, on a machine that compiled the vendored libraries from nothing. It writes one checksum over all
their compiled files to PhysProof/Validation/pins/vendored_build.json, which only changes with a `tcb-override`.
`check` runs on a machine that got these files from a download, before the build. If anything differs, it exits with 1,
and the files have to be deleted and compiled again. Without a recorded checksum it also exits with 1.
Run it as `python3 -I`: otherwise Python first looks for its own modules next to this file.

Lake alone is not enough: it accepts a false compiled file if the record next to it fits.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import sys
import tomllib
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

SCHEMA = "physproof-vendored-build/v1"
PIN = "PhysProof/Validation/pins/vendored_build.json"
BUILD = ".lake/build"
FOLDERS = ("lib/lean", "ir")
LIBRARIES = ("OAI", "EllipticPdes")
# Everything that Lean, its editor support or the C compiler reads. The proofs of a sealed module are in `.olean.private`.
RECORDED = (".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig", ".ilean", ".c")
# Lake's own notes. They hold paths and messages of the machine, so they are not recorded. No other kind of file may be
# there: Lake would unpack a `.ltar` over the files that were just checked.
NOTES = (".trace", ".hash", ".setup.json")
# What the compiled files depend on. If one of these changes, the recorded checksum no longer counts. The sources import
# nothing but each other, Lean and Mathlib, so other vendored libraries make no difference.
SOURCES = ("vendor/elliptic-pde", "vendor/openai-pi-exponent", "vendor/openai-math", "vendor/openai-cosmic-censorship")
VERSIONS = ("lean-toolchain", "lake-manifest.json")
LAKEFILE = "lakefile.toml"
# First names of the modules they import, directly or through Mathlib. A library of this project that uses one of these
# names could put its own module in the place of the real one.
IMPORTED = ("Mathlib", "Batteries", "Aesop", "Qq", "ProofWidgets", "Plausible", "ImportGraph", "LeanSearchClient", "Cli", "Lean", "Lake", "Init", "Std")


def checksum(files: list[tuple[str, Path]]) -> str:
    """One checksum over names and contents, so that a missing or an extra file changes it too."""

    def one(path: Path) -> str:
        with path.open("rb") as f:
            return hashlib.file_digest(f, "sha256").hexdigest()

    with ThreadPoolExecutor() as pool:
        sums = list(pool.map(one, (p for _, p in files)))
    return hashlib.sha256(json.dumps([[name, x] for (name, _), x in zip(files, sums, strict=True)]).encode()).hexdigest()


def files_in(repo: Path, folder: str) -> list[Path]:
    """All files in a folder. A link, there or on the way to it, is refused: its target could change unnoticed."""
    top = repo / folder
    paths = sorted(top.rglob("*"))
    for p in (top, *(d for d in top.parents if d.is_relative_to(repo) and d != repo), *paths):
        if p.is_symlink() or (p.exists() and not p.is_file() and not p.is_dir()):
            raise SystemExit(f"{p} is a link or a special file.")
    return [p for p in paths if p.is_file()]


def nothing_planted(repo: Path) -> None:
    """Lake keeps dependencies and compiled files in .lake. Files of a commit there would be used without being seen."""
    tracked = subprocess.run(["git", "-C", str(repo), "ls-files", "--", ".lake"], check=True, capture_output=True, text=True).stdout
    if tracked:
        raise SystemExit(f"The repository itself has files in .lake:\n{tracked[:500]}")
    if (repo / ".lake/package-overrides.json").exists():
        raise SystemExit("There is a .lake/package-overrides.json, which replaces dependencies.")


def concerns_them(entry: object) -> bool:
    text = json.dumps(entry, ensure_ascii=False)
    first_names = re.findall(r'["«]([A-Za-z]+)(?=["».])', text)
    return any(word in text for word in (*LIBRARIES, *SOURCES)) or any(name in IMPORTED for name in first_names)


def settings(repo: Path) -> str:
    """The part of the Lake configuration that can reach these libraries: everything that holds for the whole package,
    and each library or program that names them, their folders or something they import."""
    if (repo / "lakefile.lean").exists():
        raise SystemExit("There is a lakefile.lean. Lake would use it, and this script cannot read it.")
    lake = tomllib.loads((repo / LAKEFILE).read_text(encoding="utf-8"))
    for kind in ("lean_lib", "lean_exe"):
        lake[kind] = [x for x in lake.get(kind, []) if concerns_them(x)]
    return hashlib.sha256(json.dumps(lake, sort_keys=True).encode()).hexdigest()


def inputs(repo: Path) -> dict[str, str]:
    """Read from the files that Lean will see, not from git, which can show another content than the folder has."""
    found = {folder: checksum([(p.relative_to(repo).as_posix(), p) for p in files_in(repo, folder)]) for folder in SOURCES}
    for name in VERSIONS:
        found[name] = checksum([(name, repo / name)])
    return {**found, f"{LAKEFILE}, as far as it concerns them": settings(repo)}


def compiled_files(repo: Path) -> dict[str, str | int]:
    files = []
    for folder in FOLDERS:
        top = repo / BUILD / folder
        for p in (p for p in files_in(repo, f"{BUILD}/{folder}") if p.relative_to(top).parts[0].split(".")[0] in LIBRARIES):
            if p.name.endswith(RECORDED):
                files.append((p.relative_to(repo / BUILD).as_posix(), p))
            elif not p.name.endswith(NOTES):
                raise SystemExit(f"{p} is of a kind that does not belong there.")
            elif p.suffix == ".trace" and not is_full_trace(p):
                raise SystemExit(f"{p} is not a complete record of Lake.")
    return {
        "modules": sum(name.endswith(".olean") for name, _ in files),
        "files": len(files),
        "bytes": sum(p.stat().st_size for _, p in files),
        "sha256": checksum(files),
    }


def is_full_trace(path: Path) -> bool:
    """Lake also accepts an old, shorter form. With that it may fetch or unpack other files in place of the checked ones."""
    try:
        trace = json.loads(path.read_text(encoding="utf-8"))
    except ValueError:
        return False
    return isinstance(trace, dict) and "schemaVersion" in trace and isinstance(trace.get("outputs"), dict)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("command", choices=("record", "check"))
    ap.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[2])
    args = ap.parse_args(argv)
    pin = args.repo / PIN

    nothing_planted(args.repo)
    if args.command == "check" and not pin.is_file():
        print(f"No clean build is recorded in {PIN}. Compile the vendored libraries.")
        return 1
    now = {"schema": SCHEMA, "inputs": inputs(args.repo), "compiled": compiled_files(args.repo)}
    count = f"{now['compiled']['files']} compiled files of {now['compiled']['modules']} modules"
    if args.command == "record":
        if not now["compiled"]["files"]:
            print("There are no compiled vendored files to record.")
            return 1
        head = subprocess.run(["git", "-C", str(args.repo), "rev-parse", "HEAD"], check=True, capture_output=True, text=True)
        now["commit"] = head.stdout.strip()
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
