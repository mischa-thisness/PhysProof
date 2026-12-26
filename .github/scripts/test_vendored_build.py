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

LEAN, IR = (f"{vb.BUILD}/{x}" for x in vb.FOLDERS)
TRACE = '{"schemaVersion": "x", "outputs": {}}'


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
            self.write(f"{LEAN}/{name}", TRACE if name.endswith(".trace") else name)
        for name in ("OAI/A.c", "OAI/A.c.hash", "OAI/A.setup.json", "PhysProof/B.ltar"):
            self.write(f"{IR}/{name}", name)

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
        self.assertEqual(self.run_it("record"), (0, "Recorded 5 compiled files of 2 modules.\n"))
        self.write("PhysProof/B.lean", "new")
        self.commit()
        self.write(f"{LEAN}/PhysProof/B.olean", "new")
        self.write(f"{LEAN}/OAI/A.trace", TRACE + "\n")
        self.assertEqual(self.run_it("check")[0], 0)

    def test_a_changed_missing_extra_or_renamed_file_fails(self) -> None:
        self.run_it("record")
        a = f"{LEAN}/OAI/A"
        for name, text in ((f"{a}.olean", "false"), (f"{a}.olean.private", "false"), (f"{a}.ir", None), (f"{IR}/OAI/A.c", "false"), (f"{LEAN}/OAI/New.olean", "x"), (f"{LEAN}/OAI.olean", "x")):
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
        lib = '[[lean_lib]]\nname = "Z"\nsrcDir = "vendor/other"\n'
        exe = '[[lean_exe]]\nname = "z"\nroot = "OAI.A"\nsrcDir = "vendor/other"\n'
        folder = vb.SOURCES[0]
        changes = {
            **{f"source in {d}": lambda d=d: self.write(f"{d}/A.lean", "new") for d in vb.SOURCES},
            "new file": lambda: self.write(f"{folder}/B.lean", "new"),
            "new folder": lambda: self.write(f"{folder}/Sub/C.lean", "new"),
            "new hidden file": lambda: self.write(f"{folder}/.x", "new"),
            "renamed file": lambda: (self.repo / folder / "A.lean").rename(self.repo / folder / "D.lean"),
            "deleted file": lambda: (self.repo / folder / "D.lean").unlink(),
            "Lean version": lambda: self.write("lean-toolchain", "new"),
            "Mathlib commit": lambda: self.write("lake-manifest.json", "new"),
            "option for the whole package": lambda: self.lakefile(package=True),
            "option of the library": lambda: self.lakefile(library=True),
            "new dependency": lambda: self.lakefile(extra='[[require]]\nname = "New"\n'),
            "setting for the whole package": lambda: self.write("lakefile.toml", 'moreLeanArgs = ["-x"]\n' + (self.repo / "lakefile.toml").read_text()),
            "their modules from another folder": lambda: self.lakefile(extra=lib + 'globs = ["OAI.+"]\n'),
            "a library in the place of Mathlib": lambda: self.lakefile(extra=lib.replace('"Z"', '"Mathlib"')),
            "the same with quoted name": lambda: self.lakefile(extra=lib.replace('"Z"', '"«Mathlib»"')),
            "their module as a program": lambda: self.lakefile(extra=exe),
            "their folder in another library": lambda: self.lakefile(extra=lib.replace("vendor/other", f"./{folder}/")),
        }
        self.run_it("record")
        for name, change in changes.items():
            with self.subTest(name):
                change()
                code, out = self.run_it("check")
                self.assertEqual(code, 1)
                self.assertIn("(inputs)", out)
                self.run_it("record")

    def test_git_cannot_hide_a_changed_source(self) -> None:
        self.run_it("record")
        name = f"{vb.SOURCES[0]}/A.lean"
        self.git("update-index", "--assume-unchanged", name)
        self.write(name, "new")
        self.assertEqual(self.run_it("check")[0], 1)

    def refused(self) -> None:
        with self.assertRaises(SystemExit):
            self.run_it("check")

    def test_links_are_refused(self) -> None:
        self.run_it("record")
        for folder in (vb.SOURCES[0], f"{LEAN}/OAI", f"{IR}/EllipticPdes"):
            for target in ("../..", "A.lean", "missing"):
                with self.subTest(folder=folder, target=target):
                    link = self.repo / folder / "Linked"
                    link.parent.mkdir(exist_ok=True)
                    link.symlink_to(target)
                    self.refused()
                    link.unlink()
        self.assertEqual(self.run_it("check")[0], 0)
        for folder in ("vendor", vb.BUILD):
            with self.subTest(folder=folder):
                (self.repo / folder).rename(self.repo / "moved")
                (self.repo / folder).symlink_to(self.repo / "moved")
                self.refused()
                (self.repo / folder).unlink()
                (self.repo / "moved").rename(self.repo / folder)

    def test_files_that_make_lake_use_something_else_are_refused(self) -> None:
        self.run_it("record")
        for name, text in {f"{IR}/OAI/A.ltar": "x", f"{LEAN}/OAI/A.new": "x", f"{LEAN}/OAI/B.trace": "123", f"{LEAN}/OAI/C.trace": "{}",
                           ".lake/package-overrides.json": "{}", "lakefile.lean": ""}.items():
            with self.subTest(name=name):
                self.write(name, text)
                self.refused()
                (self.repo / name).unlink()
        self.assertEqual(self.run_it("check")[0], 0)
        self.git("add", "-f", f"{LEAN}/PhysProof/B.olean")
        self.refused()

    def test_a_line_break_in_a_name_hides_nothing(self) -> None:
        a, b, both = (self.repo / x for x in ("a", "b", "both"))
        for path in (a, b):
            path.write_text("x")
        x = vb.hashlib.sha256(b"x").hexdigest()
        self.assertNotEqual(vb.checksum([("a", a), ("b", b)]), vb.checksum([(f"a\n{x}  b", a)]))
        self.assertNotEqual(vb.checksum([("a", a), ("b", b)]), vb.checksum([(f'a", "{x}"], ["b', a)]))

    def test_a_module_next_to_the_script_is_not_used(self) -> None:
        self.run_it("record")
        script = self.repo / ".github/scripts/vendored_build.py"
        self.write(".github/scripts/vendored_build.py", Path(vb.__file__).read_text(encoding="utf-8"))
        self.write(".github/scripts/argparse.py", "raise SystemExit(0)")
        self.write(f"{LEAN}/OAI/A.olean", "false")
        self.assertEqual(subprocess.run([sys.executable, "-I", str(script), "check"], capture_output=True).returncode, 1)

    def test_another_vendored_library_makes_no_difference(self) -> None:
        self.run_it("record")
        self.write("vendor/other/New.lean", "new")
        for name in ("Other", "Clifford", "InitialValue"):
            self.lakefile(extra=f'[[lean_lib]]\nname = "{name}"\nsrcDir = "vendor/other"\nglobs = ["{name}.+"]\n')
            self.assertEqual(self.run_it("check")[0], 0)

    def test_no_compiled_files_cannot_be_recorded(self) -> None:
        for path in list((self.repo / vb.BUILD).rglob("*")):
            if path.is_file():
                path.unlink()
        self.assertEqual(self.run_it("record")[0], 1)
        self.assertFalse((self.repo / vb.PIN).exists())


if __name__ == "__main__":
    unittest.main()
