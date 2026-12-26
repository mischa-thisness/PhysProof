#!/usr/bin/env python3
"""Tests of vendored_build.py in a temporary repository."""
from __future__ import annotations

import contextlib
import io
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import vendored_build as vb  # noqa: E402


class VendoredBuildTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.repo = Path(tmp.name)
        self.git("init", "-q")
        for name in (*(f"{d}/A.lean" for d in vb.SOURCES), *vb.VERSIONS, "PhysProof/Validation/pins/x", "PhysProof/B.lean"):
            self.write(name, name)
        self.lakefile()
        self.write(".gitignore", ".lake/\n")
        self.commit()
        for name in ("OAI/A.olean", "OAI/A.olean.private", "OAI/A.ir", "OAI/A.trace", "EllipticPdes.olean", "PhysProof/B.olean"):
            self.write(f"{vb.BUILD}/{name}", name)

    def git(self, *cmd: str) -> None:
        ident = ["-c", "user.name=t", "-c", "user.email=t@example.com", "-c", "commit.gpgsign=false"]
        subprocess.run(["git", "-C", str(self.repo), *ident, *cmd], check=True, capture_output=True)

    def write(self, name: str, text: str) -> None:
        path = self.repo / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")

    def lakefile(self, *, package: bool = False, library: bool = False, extra: str = "") -> None:
        libs = "".join(f'[[lean_lib]]\nname = "L{i}"\nsrcDir = "{d}"\nleanOptions = {{ x = {str(library).lower()} }}\n' for i, d in enumerate(vb.SOURCES))
        self.write("lakefile.toml", f'name = "P"\n[leanOptions]\ny = {str(package).lower()}\n{libs}{extra}')

    def commit(self) -> None:
        self.git("add", "-A")
        self.git("commit", "-q", "-m", "x")

    def run_it(self, command: str) -> tuple[int, str]:
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            code = vb.main([command, "--repo", str(self.repo)])
        return code, out.getvalue()

    def test_nothing_recorded_is_a_failure(self) -> None:
        code, out = self.run_it("check")
        self.assertEqual(code, 1)
        self.assertIn("No clean build is recorded", out)

    def test_the_same_files_pass_also_after_a_change_elsewhere(self) -> None:
        self.assertEqual(self.run_it("record"), (0, "Recorded 4 compiled files of 2 modules.\n"))
        self.write("PhysProof/B.lean", "new")
        self.commit()
        self.write(f"{vb.BUILD}/PhysProof/B.olean", "new")
        self.write(f"{vb.BUILD}/OAI/A.trace", "new")
        self.assertEqual(self.run_it("check")[0], 0)

    def test_a_changed_missing_extra_or_renamed_file_fails(self) -> None:
        self.run_it("record")
        a = f"{vb.BUILD}/OAI/A"
        for name, text in ((f"{a}.olean", "false"), (f"{a}.olean.private", "false"), (f"{a}.ir", None), (f"{vb.BUILD}/OAI/New.olean", "x"), (f"{vb.BUILD}/OAI.olean", "x")):
            with self.subTest(name=name):
                path = self.repo / name
                before = path.read_text(encoding="utf-8") if path.exists() else None
                path.unlink() if text is None else self.write(name, text)
                self.assertEqual(self.run_it("check")[0], 1)
                path.unlink() if before is None else self.write(name, before)
                self.assertEqual(self.run_it("check")[0], 0)
        (self.repo / f"{a}.ir").rename(self.repo / f"{a}2.ir")
        self.assertEqual(self.run_it("check")[0], 1)

    def test_a_change_of_what_they_were_built_from_fails(self) -> None:
        changes = [lambda p=p: self.write(p, "new") for p in (*(f"{d}/A.lean" for d in vb.SOURCES), *vb.VERSIONS)]
        changes += [lambda: self.lakefile(package=True), lambda: self.lakefile(library=True)]
        self.run_it("record")
        for number, change in enumerate(changes):
            with self.subTest(number=number):
                change()
                with self.assertRaises(SystemExit):  # not committed yet
                    self.run_it("check")
                self.commit()
                code, out = self.run_it("check")
                self.assertEqual(code, 1)
                self.assertIn("(inputs)", out)
                self.run_it("record")

    def test_another_vendored_library_makes_no_difference(self) -> None:
        self.run_it("record")
        self.write("vendor/other/New.lean", "new")
        self.lakefile(extra='[[lean_lib]]\nname = "Other"\nsrcDir = "vendor/other"\n')
        self.commit()
        self.assertEqual(self.run_it("check")[0], 0)

    def test_no_compiled_files_cannot_be_recorded(self) -> None:
        for path in list((self.repo / vb.BUILD).rglob("*")):
            if path.is_file():
                path.unlink()
        self.assertEqual(self.run_it("record")[0], 1)
        self.assertFalse((self.repo / vb.PIN).exists())


if __name__ == "__main__":
    unittest.main()
