#!/usr/bin/env python3
"""Comprehensive unittest suite covering all 6 Tau Ceti roadmap scripts and the Pages builder.

Includes both positive end-to-end verification against the live PhysProof repository and
isolated negative fixture tests (broken metadata.toml, overlapping source_dirs, drifted
issue dropdown, unresolved *Needs:* references, dependency cycles, held blockers,
comment-stripped Lean scanning, and full git-ref CAS lease lifecycle).
"""
from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parents[1]
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import build_pages_blueprint  # noqa: E402
import check_roadmap_areas  # noqa: E402
import claim_lease  # noqa: E402
import gen_goals  # noqa: E402
import section_fingerprints  # noqa: E402
import sync_github_project  # noqa: E402
import update_status  # noqa: E402


def _make_mini_repo(tmp: Path) -> Path:
    """Create a minimal valid 2-pillar roadmap fixture for isolated positive/negative tests."""
    (tmp / "PhysProof" / "Alpha").mkdir(parents=True)
    (tmp / "PhysProof" / "Beta").mkdir(parents=True)
    (tmp / "PhysProof" / "Alpha" / "Core.lean").write_text(
        "-- comment with sorry and axiom fake : Prop\n"
        "/- block comment\n"
        "   /- nested sorry axiom -/\n"
        "   sorry -/\n"
        'def msg : String := "sorry axiom theorem"\n'
        "theorem alpha_ok : True := trivial\n"
        "public lemma alpha_helper : True := trivial\n"
        "protected theorem α_norm : True := trivial\n",
        encoding="utf-8",
    )
    (tmp / "PhysProof" / "Beta" / "Core.lean").write_text(
        "axiom beta_postulate : Prop\n"
        "theorem beta_open : beta_postulate := by sorry\n",
        encoding="utf-8",
    )

    (tmp / "roadmaps" / "P1_Alpha").mkdir(parents=True)
    (tmp / "roadmaps" / "P2_Beta").mkdir(parents=True)
    (tmp / "goals").mkdir(parents=True)
    (tmp / ".github" / "ISSUE_TEMPLATE").mkdir(parents=True)

    (tmp / "roadmaps" / "P1_Alpha" / "metadata.toml").write_text(
        'id = "P1"\n'
        'pillar = "alpha-core"\n'
        'title = "Alpha Core"\n'
        'arxiv_classes = ["math.FA"]\n'
        'facades = ["PhysProof.Alpha"]\n'
        'source_dirs = ["PhysProof/Alpha"]\n'
        "est_sessions = 1\n"
        "est_cu = 2\n"
        'github_project_pillar = "P1 · alpha-core"\n',
        encoding="utf-8",
    )
    (tmp / "roadmaps" / "P1_Alpha" / "README.md").write_text(
        "# P1 · Alpha\n\n"
        "## 1. [x] Alpha Foundation\n"
        "- **Tags:** `PP-0006`\n"
        "- **Est. Sessions:** `0` · **Colab CU:** `0`\n"
        "- *Needs:* (none)\n"
        "- **Done criteria:** Proved.\n\n"
        "## 2. [ ] Alpha Extension\n"
        "- **Tags:** `PP-0101`\n"
        "- **Est. Sessions:** `1` · **Colab CU:** `2`\n"
        "- *Needs:* `P1.1`\n"
        "- **Done criteria:** Pass build.\n",
        encoding="utf-8",
    )
    (tmp / "roadmaps" / "P1_Alpha" / "STATUS.md").write_text("# placeholder\n", encoding="utf-8")
    (tmp / "roadmaps" / "P1_Alpha" / "PROGRESS.md").write_text("- Landed Alpha.\n", encoding="utf-8")

    (tmp / "roadmaps" / "P2_Beta" / "metadata.toml").write_text(
        'id = "P2"\n'
        'pillar = "beta-core"\n'
        'title = "Beta Core"\n'
        'arxiv_classes = ["quant-ph"]\n'
        'facades = ["PhysProof.Beta"]\n'
        'source_dirs = ["PhysProof/Beta"]\n'
        "est_sessions = 1\n"
        "est_cu = 3\n"
        'github_project_pillar = "P2 · beta-core"\n',
        encoding="utf-8",
    )
    (tmp / "roadmaps" / "P2_Beta" / "README.md").write_text(
        "# P2 · Beta\n\n"
        "## 1. [ ] Beta Bridge\n"
        "- **Tags:** `SOC-001`\n"
        "- **Est. Sessions:** `1` · **Colab CU:** `3`\n"
        "- *Needs:* `P1.2`\n"
        "- **Done criteria:** Bridge verified.\n",
        encoding="utf-8",
    )
    (tmp / "roadmaps" / "P2_Beta" / "STATUS.md").write_text("# placeholder\n", encoding="utf-8")
    (tmp / "roadmaps" / "P2_Beta" / "PROGRESS.md").write_text("- Started Beta.\n", encoding="utf-8")

    (tmp / "roadmaps" / "README.md").write_text(
        "# Index\n\n<!-- BEGIN:PILLAR_TABLE -->\nold\n<!-- END:PILLAR_TABLE -->\n",
        encoding="utf-8",
    )
    (tmp / ".github" / "ISSUE_TEMPLATE" / "session-goal.yml").write_text(
        "name: Test\nbody:\n  - type: dropdown\n    id: pillar\n    attributes:\n"
        "      label: Pillar\n      options:\n"
        "        # BEGIN:PILLAR_OPTIONS\n"
        '        - "STALE"\n'
        "        # END:PILLAR_OPTIONS\n",
        encoding="utf-8",
    )
    (tmp / "goals" / "MAIN.toml").write_text(
        'id = "MAIN"\n'
        'title = "Main Goal"\n'
        'description = "Top-level goal."\n'
        'github_issues = ["PhysProof#1"]\n'
        'targets = ["P2.1"]\n',
        encoding="utf-8",
    )
    return tmp


class LivePhysProofRepoTests(unittest.TestCase):
    """End-to-end verification against the live PhysProof repository."""

    def test_check_roadmap_areas_passes(self) -> None:
        errors, fixed = check_roadmap_areas.validate_repo(REPO_ROOT, fix=False)
        self.assertEqual(errors, [], f"Parity errors: {errors}")
        self.assertEqual(fixed, [])

    def test_section_fingerprints_nine_pillars(self) -> None:
        pillars, sections = section_fingerprints.load_all_sections(REPO_ROOT)
        self.assertEqual(len(pillars), 9)
        self.assertGreaterEqual(len(sections), 25)
        keys = [s.key for s in sections]
        self.assertEqual(len(keys), len(set(keys)), "Duplicate section keys detected")
        for p in pillars:
            self.assertLessEqual(len(p.pillar), 20)
        total_sessions = sum(p.est_sessions for p in pillars)
        total_cu = sum(p.est_cu for p in pillars)
        self.assertTrue(8 <= total_sessions <= 22, f"Unexpected session total {total_sessions}")
        self.assertTrue(20 <= total_cu <= 60, f"Unexpected CU total {total_cu}")

    def test_gen_goals_check_passes_zero_diagnostics_errors(self) -> None:
        rc, msgs = gen_goals.run_gen_goals(REPO_ROOT, write=False, check=True)
        self.assertEqual(rc, 0, f"gen_goals --check failed: {msgs}")
        diag = (REPO_ROOT / "goals" / "DIAGNOSTICS.md").read_text(encoding="utf-8")
        self.assertIn("- **Status:** `PASS` (`0` blocking errors)", diag)
        self.assertIn("- **Unresolved `*Needs:*` References:** `0`", diag)
        self.assertIn("- **Held Items Blocking Active Cones:** `0`", diag)

    def test_update_status_check_passes_when_tags_present(self) -> None:
        tags_path = update_status.discover_tags_json(REPO_ROOT, None)
        if tags_path is None:
            # Standalone CI without sibling physproof-live: still verify STATUS.md files exist & parse cleanly
            pillars = section_fingerprints.load_pillar_metadata(REPO_ROOT)
            for p in pillars:
                st = build_pages_blueprint.parse_status_md(
                    REPO_ROOT / "roadmaps" / p.directory / "STATUS.md"
                )
                self.assertGreater(st["files"], 0)
            return
        rc, msgs = update_status.run_update_status(REPO_ROOT, write=False, check=True)
        self.assertEqual(rc, 0, f"update_status --check failed: {msgs}")

    def test_sync_github_project_offline_validates(self) -> None:
        rc = sync_github_project.main(["--repo", str(REPO_ROOT), "--offline"])
        self.assertEqual(rc, 0)

    def test_build_pages_blueprint_temp_output(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td) / "_site"
            data = build_pages_blueprint.build_site(REPO_ROOT, out_dir)
            self.assertEqual(len(data["pillars"]), 9)
            self.assertEqual(len(data["goals"]), 4)
            self.assertEqual(data["diagnostics"]["blocking_errors"], 0)
            index_txt = (out_dir / "index.html").read_text(encoding="utf-8")
            data_txt = (out_dir / "data.json").read_text(encoding="utf-8")
            self.assertIn("#000000", index_txt)
            self.assertNotIn("https://cdn.", index_txt)
            self.assertNotIn("unpkg.com", index_txt)
            self.assertNotRegex(index_txt, r"\(\d+ HEADLINES\)")
            for grade in update_status.GRADE_ORDER:
                self.assertIn(f'["{grade}", "#', index_txt)
            # Zero PII & zero banned marketing terms check
            import re as _re
            pii_pat = _re.compile(
                r"(?:C:\\\\?Users\\\\?[A-Za-z0-9._-]+|(?<!github\.com)/Users/[A-Za-z0-9._-]+/|"
                + r"\bm-legion-" + r"win\b|\bm-" + r"book\b|\bm-" + r"zima\b|\bm-" + r"pixel\b|braid-" + r"discus|"
                + r"\b" + "sover" + r"eign\b|\b" + "zero-" + r"cloud\b|\b" + "local-" + r"first\b)",
                _re.IGNORECASE,
            )
            self.assertIsNone(pii_pat.search(index_txt))
            self.assertIsNone(pii_pat.search(data_txt))
            parsed = json.loads(data_txt)
            self.assertGreaterEqual(parsed["totals"]["files"], 1784)
            self.assertEqual(
                parsed["totals"]["files"],
                sum(p["status"]["files"] for p in parsed["pillars"]),
            )


class IsolatedFixtureAndNegativeTests(unittest.TestCase):
    """Negative and edge-case tests across all 6 roadmap scripts."""

    def test_fix_mode_repairs_readme_and_dropdown(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = _make_mini_repo(Path(td))
            errors, _ = check_roadmap_areas.validate_repo(repo, fix=False)
            self.assertEqual(len(errors), 2)
            errors2, fixed = check_roadmap_areas.validate_repo(repo, fix=True)
            self.assertEqual(errors2, [])
            self.assertEqual(
                sorted(fixed),
                [".github/ISSUE_TEMPLATE/session-goal.yml", "roadmaps/README.md"],
            )
            errors3, _ = check_roadmap_areas.validate_repo(repo, fix=False)
            self.assertEqual(errors3, [])

    def test_negative_broken_metadata_toml_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = _make_mini_repo(Path(td))
            (repo / "roadmaps" / "P1_Alpha" / "metadata.toml").write_text(
                'id = "P1"\npillar = "this-pillar-slug-is-way-too-long"\n',
                encoding="utf-8",
            )
            errors, _ = check_roadmap_areas.validate_repo(repo, fix=False)
            self.assertTrue(any("missing required field" in e for e in errors), errors)

    def test_negative_overlapping_source_dirs_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = _make_mini_repo(Path(td))
            p2_meta = (repo / "roadmaps" / "P2_Beta" / "metadata.toml").read_text(encoding="utf-8")
            p2_meta = p2_meta.replace(
                'source_dirs = ["PhysProof/Beta"]',
                'source_dirs = ["PhysProof/Beta", "PhysProof/Alpha"]',
            )
            (repo / "roadmaps" / "P2_Beta" / "metadata.toml").write_text(p2_meta, encoding="utf-8")
            errors, _ = check_roadmap_areas.validate_repo(repo, fix=False)
            self.assertTrue(any("Overlapping source_dirs" in e for e in errors), errors)

    def test_negative_unresolved_needs_caught_in_diagnostics(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = _make_mini_repo(Path(td))
            readme = (repo / "roadmaps" / "P2_Beta" / "README.md").read_text(encoding="utf-8")
            (repo / "roadmaps" / "P2_Beta" / "README.md").write_text(
                readme.replace("`P1.2`", "`P9.99`"),
                encoding="utf-8",
            )
            rc, msgs = gen_goals.run_gen_goals(repo, write=True, check=True)
            self.assertNotEqual(rc, 0)
            diag = (repo / "goals" / "DIAGNOSTICS.md").read_text(encoding="utf-8")
            self.assertIn("Unresolved `*Needs:*`", diag)
            self.assertIn("P9.99", diag)

    def test_negative_dependency_cycle_detected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = _make_mini_repo(Path(td))
            r1 = (repo / "roadmaps" / "P1_Alpha" / "README.md").read_text(encoding="utf-8")
            (repo / "roadmaps" / "P1_Alpha" / "README.md").write_text(
                r1.replace("- *Needs:* `P1.1`", "- *Needs:* `P2.1`"),
                encoding="utf-8",
            )
            rc, _ = gen_goals.run_gen_goals(repo, write=True, check=True)
            self.assertNotEqual(rc, 0)
            diag = (repo / "goals" / "DIAGNOSTICS.md").read_text(encoding="utf-8")
            self.assertIn("Dependency Cycle", diag)

    def test_negative_held_item_in_active_cone_flagged(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = _make_mini_repo(Path(td))
            r1 = (repo / "roadmaps" / "P1_Alpha" / "README.md").read_text(encoding="utf-8")
            (repo / "roadmaps" / "P1_Alpha" / "README.md").write_text(
                r1.replace("## 2. [ ] Alpha Extension", "## 2. [~] held: Council Gate — Alpha Extension"),
                encoding="utf-8",
            )
            rc, _ = gen_goals.run_gen_goals(repo, write=True, check=True)
            self.assertNotEqual(rc, 0)
            diag = (repo / "goals" / "DIAGNOSTICS.md").read_text(encoding="utf-8")
            self.assertIn("Held Item in Active Cone", diag)

    def test_update_status_comment_stripping_exact_counts(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = _make_mini_repo(Path(td))
            rc, _ = update_status.run_update_status(
                repo, write=True, check=True, sha_override="deadbeef1234567890"
            )
            self.assertEqual(rc, 0)
            st1 = build_pages_blueprint.parse_status_md(repo / "roadmaps" / "P1_Alpha" / "STATUS.md")
            self.assertEqual(st1["short_sha"], "deadbeef")
            self.assertEqual(st1["files"], 1)
            self.assertEqual(st1["theorems"], 3)
            self.assertEqual(st1["axioms"], 0)
            self.assertEqual(st1["sorrys"], 0)
            st2 = build_pages_blueprint.parse_status_md(repo / "roadmaps" / "P2_Beta" / "STATUS.md")
            self.assertEqual(st2["axioms"], 1)
            self.assertEqual(st2["sorrys"], 1)
            self.assertEqual(st2["theorems"], 1)

    def test_update_status_check_accepts_later_commits_and_catches_planted_errors(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = _make_mini_repo(Path(td) / "repo")

            def git(*args: str) -> str:
                ident = ["-c", "user.name=t", "-c", "user.email=t@example.invalid", "-c", "commit.gpgsign=false"]
                return subprocess.run(
                    ["git", "-C", str(repo), *ident, *args], check=True, capture_output=True, text=True
                ).stdout.strip()

            def check(where: Path = repo) -> tuple:
                rc, msgs = update_status.run_update_status(where, check=True)
                return rc, " ".join(msgs)

            git("init", "-q")
            git("add", "-A")
            git("commit", "-q", "-m", "proofs")
            pin = git("rev-parse", "HEAD")
            self.assertEqual(update_status.run_update_status(repo, write=True)[0], 0)
            git("add", "-A")
            git("commit", "-q", "-m", "status")
            self.assertNotEqual(pin, git("rev-parse", "HEAD"))
            rc, out = check()
            self.assertEqual(rc, 0, out)
            self.assertIn(f"@ {pin[:8]}", out)

            first = repo / "roadmaps" / "P1_Alpha" / "STATUS.md"
            good = first.read_text(encoding="utf-8")
            side = git("commit-tree", "HEAD^{tree}", "-m", "unrelated")
            for name, bad, expected in (
                ("wrong figure", good.replace("Declarations | 3 |", "Declarations | 4 |"), "Drifted"),
                ("unknown commit", good.replace(pin, "f" * 40).replace(pin[:8], "f" * 8), "doesn't know"),
                ("commit outside the history", good.replace(pin, side).replace(pin[:8], side[:8]), "not an ancestor"),
                ("short id of another commit", good.replace(f"`{pin[:8]}`", "`ffffffff`"), "Drifted"),
                ("branch name for a commit", good.replace(pin, "HEAD"), "not a full commit id"),
                ("no commit", good.replace("Pinned", "Named"), "names no commit"),
                ("older commit in one file", good.replace(pin, git("rev-parse", "HEAD")), "different commits"),
            ):
                with self.subTest(name):
                    self.assertNotEqual(bad, good)
                    first.write_text(bad, encoding="utf-8")
                    rc, out = check()
                    self.assertEqual(rc, 1, out)
                    self.assertIn(expected, out)
            first.write_text(good, encoding="utf-8")
            self.assertEqual(check()[0], 0)

            shallow = Path(td) / "shallow"
            subprocess.run(["git", "clone", "-q", "--depth", "1", repo.as_uri(), str(shallow)], check=True)
            rc, out = check(shallow)
            self.assertEqual(rc, 1, out)
            self.assertIn("--unshallow", out)

            # A new theorem without new status files.
            lean = repo / "PhysProof" / "Alpha" / "Core.lean"
            lean.write_text(lean.read_text(encoding="utf-8") + "\ntheorem later : True := trivial\n", encoding="utf-8")
            rc, out = check()
            self.assertEqual(rc, 1, out)
            self.assertIn("Drifted", out)

            # --write names no commit that doesn't hold the measured files, new ones included.
            before = git("rev-parse", "HEAD")
            for step in ("changed", "untracked"):
                with self.subTest(step):
                    rc, msgs = update_status.run_update_status(repo, write=True)
                    self.assertEqual(rc, 1, msgs)
                    self.assertIn("Commit them first", msgs[0])
                    self.assertEqual(first.read_text(encoding="utf-8"), good)
                if step == "changed":
                    git("stash", "-q")
                    (repo / "PhysProof" / "Alpha" / "New.lean").write_text("theorem n : True := trivial\n", encoding="utf-8")
            (repo / "PhysProof" / "Alpha" / "New.lean").unlink()
            git("stash", "pop", "-q")

            # Proof and figures in one commit, under the name of the commit before: 4 theorems now, 3 there.
            self.assertEqual(update_status.run_update_status(repo, write=True, sha_override=before)[0], 0)
            git("add", "-A")
            git("commit", "-q", "-m", "proof and figures together")
            self.assertIn("Declarations | 4 |", first.read_text(encoding="utf-8"))
            rc, out = check()
            self.assertEqual(rc, 1, out)
            self.assertIn(f"changed since the commit that the STATUS.md files name, {before[:8]}", out)

            # The right order: the proof is committed, so the figures can name its commit.
            self.assertEqual(update_status.run_update_status(repo, write=True, check=True)[0], 0)
            git("commit", "-q", "-a", "-m", "figures")
            rc, out = check()
            self.assertEqual(rc, 0, out)

            # Another statement with the same figures, first uncommitted, then committed.
            source = lean.read_text(encoding="utf-8")
            lean.write_text(source.replace("theorem later : True", "theorem later : 1=1 "), encoding="utf-8")
            self.assertNotEqual(source, lean.read_text(encoding="utf-8"))
            for step in ("uncommitted", "committed"):
                with self.subTest(step):
                    rc, out = check()
                    self.assertEqual(rc, 1, out)
                    self.assertNotIn("Drifted", out)
                    self.assertIn("1 measured file(s) changed since", out)
                git("commit", "-q", "-a", "--allow-empty", "-m", "statement")

    def test_update_status_counts_open_proofs_but_not_the_option_name(self) -> None:
        for line, expected in (
            ("theorem a : True := by sorry", 1),
            ("set_option warn.sorry false", 0),
            ("  withOptions (·.setBool `warn.sorry false) do", 0),
            ("set_option warn.sorry false in theorem a : True := by sorry", 1),
            ("theorem a : True := by sorry -- hidden by warn.sorry", 1),
            ("example : True := by exact my_warn.sorry", 1),
            ("theorem a : True := h.sorry", 1),
        ):
            with self.subTest(line=line), tempfile.TemporaryDirectory() as td:
                lean = Path(td) / "A.lean"
                lean.write_text(line + "\n", encoding="utf-8")
                self.assertEqual(update_status.scan_lean_files([lean]).sorrys, expected)

    def test_update_status_writes_nothing_when_tags_have_no_module(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = _make_mini_repo(Path(td))
            registry = repo / "PhysProof" / "Validation" / "TagRegistry.lean"
            registry.parent.mkdir(parents=True, exist_ok=True)
            registry.write_text('add_to_phys_tag "PP-0001" "x" PhysProof.Alpha.foo\n', encoding="utf-8")
            rc, msgs = update_status.run_update_status(repo, write=True, sha_override="deadbeef")
            self.assertEqual(rc, 1)
            self.assertIn("--tags-json", msgs[0])
            for status in repo.glob("roadmaps/*/STATUS.md"):
                self.assertEqual(status.read_text(encoding="utf-8"), "# placeholder\n")

    def test_claim_lease_full_cas_lifecycle(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            subprocess.run(["git", "init", "-q", str(repo)], check=True)

            # 1. Acquire lease
            rc, res = claim_lease.cmd_claim(
                repo,
                goal_id="P1.2",
                session="sess-a",
                host="worker-1",
                runtime="colab-highram",
                ttl_minutes=60,
                now_iso="2026-12-17T01:00:00Z",
            )
            self.assertEqual(rc, 0)
            self.assertTrue(res["ok"])

            # 2. Competing session blocked while active
            rc_conflict, conflict = claim_lease.cmd_claim(
                repo,
                goal_id="P1.2",
                session="sess-b",
                host="worker-2",
                runtime="colab-highram",
                ttl_minutes=60,
                now_iso="2026-12-17T01:30:00Z",
            )
            self.assertEqual(rc_conflict, 2)
            self.assertEqual(conflict["error"], "already_claimed")

            # 3. List active leases
            _, listed = claim_lease.cmd_list(repo, now_iso="2026-12-17T01:30:00Z")
            self.assertEqual(len(listed), 1)
            self.assertEqual(listed[0]["goal_id"], "P1.2")

            # 4. Wrong session cannot release without --force
            rc_bad_rel, _ = claim_lease.cmd_release(repo, "P1.2", session="sess-b")
            self.assertEqual(rc_bad_rel, 2)

            # 5. Expired lease can be garbage-collected
            _, gc_res = claim_lease.cmd_gc(repo, dry_run=False, now_iso="2026-12-17T03:00:00Z")
            self.assertEqual(gc_res["removed"], ["P1.2"])

            # 6. Reclaim after GC succeeds & explicit release cleans up
            rc2, _ = claim_lease.cmd_claim(
                repo,
                goal_id="P1.2",
                session="sess-b",
                host="worker-2",
                runtime="ci",
                ttl_minutes=30,
                now_iso="2026-12-17T03:05:00Z",
            )
            self.assertEqual(rc2, 0)
            rc_rel, _ = claim_lease.cmd_release(repo, "P1.2", session="sess-b")
            self.assertEqual(rc_rel, 0)
            _, listed_empty = claim_lease.cmd_list(repo, include_expired=True)
            self.assertEqual(listed_empty, [])

    def test_sync_github_project_validates_fields_and_builds_plan(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = _make_mini_repo(Path(td))
            pillars = section_fingerprints.load_pillar_metadata(repo)
            fields_ok = {
                "fields": [
                    {
                        "id": "F1",
                        "name": "Pillar",
                        "options": [
                            {"id": "O1", "name": "P1 · alpha-core"},
                            {"id": "O2", "name": "P2 · beta-core"},
                            {"id": "OX", "name": "Cross-Pillar"},
                        ],
                    },
                    {"id": "F2", "name": "Est. Sessions"},
                    {"id": "F3", "name": "Colab CU Budget"},
                ]
            }
            errs, _ = sync_github_project.validate_project_fields(pillars, fields_ok)
            self.assertEqual(errs, [])

            fields_missing = {"fields": [{"id": "F1", "name": "Pillar", "options": []}]}
            errs_bad, _ = sync_github_project.validate_project_fields(pillars, fields_missing)
            self.assertTrue(len(errs_bad) >= 2)

            items = {
                "items": [
                    {"id": "IT1", "title": "Shipped item", "status": "Shipped"},
                    {"id": "IT2", "title": "Open item", "status": "Active / In Progress"},
                ]
            }
            plan = sync_github_project.build_sync_plan(pillars, items)
            self.assertEqual(len(plan), 1)
            self.assertEqual(plan[0]["item_id"], "IT2")


if __name__ == "__main__":
    unittest.main()
