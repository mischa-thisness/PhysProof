#!/usr/bin/env python3
"""Validate 1:1 parity across roadmaps/P*/metadata.toml, roadmaps/README.md, and session-goal.yml.

Supports ``--fix`` to deterministically rewrite the auto-managed pillar rollup table in
``roadmaps/README.md`` and the Pillar dropdown options in ``.github/ISSUE_TEMPLATE/session-goal.yml``.
"""
from __future__ import annotations

import argparse
import re
import sys
import tomllib
from pathlib import Path
from typing import Dict, List, Optional, Set, Tuple

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from section_fingerprints import (  # noqa: E402
    DEFAULT_REPO_ROOT,
    PillarMeta,
    load_all_sections,
)

REQUIRED_METADATA_FIELDS = (
    "id",
    "pillar",
    "title",
    "arxiv_classes",
    "facades",
    "source_dirs",
    "est_sessions",
    "est_cu",
    "github_project_pillar",
)

TABLE_START = "<!-- BEGIN:PILLAR_TABLE -->"
TABLE_END = "<!-- END:PILLAR_TABLE -->"
DROPDOWN_START = "# BEGIN:PILLAR_OPTIONS"
DROPDOWN_END = "# END:PILLAR_OPTIONS"


def expand_source_entry(repo_root: Path, entry: str) -> List[Path]:
    """Resolve a metadata.toml source_dirs entry (directory, .lean file, or non-recursive *.lean glob)."""
    norm = entry.replace("\\", "/").strip()
    if not norm:
        return []
    if norm.endswith("/*.lean"):
        parent = repo_root / norm[: -len("/*.lean")]
        if not parent.is_dir():
            return []
        return sorted(p for p in parent.glob("*.lean") if p.is_file())
    target = repo_root / norm
    if target.is_file() and target.suffix == ".lean":
        return [target]
    if target.is_dir():
        return sorted(p for p in target.rglob("*.lean") if p.is_file())
    return []


def resolve_pillar_lean_files(repo_root: Path, pillar: PillarMeta) -> List[Path]:
    seen: Dict[str, Path] = {}
    for entry in pillar.source_dirs:
        for fp in expand_source_entry(repo_root, entry):
            seen[fp.relative_to(repo_root).as_posix()] = fp
    return [seen[k] for k in sorted(seen)]


def facade_exists_on_disk(repo_root: Path, facade: str) -> bool:
    rel = facade.replace(".", "/")
    if (repo_root / f"{rel}.lean").is_file():
        return True
    if (repo_root / rel).is_dir() and any((repo_root / rel).rglob("*.lean")):
        return True
    return False


def format_cu(val: float) -> str:
    return f"{int(val)}" if float(val).is_integer() else f"{val:.1f}"


def render_pillar_table(
    repo_root: Path,
    pillars: List[PillarMeta],
    sections_by_pillar: Dict[str, List],
) -> str:
    lines = [
        TABLE_START,
        "| ID | Pillar Directory | Canonical Slug | Project #3 Pillar | `.lean` Files | Open / Total Goals | Est. Sessions | Colab CU |",
        "| :---: | :--- | :--- | :--- | ---: | :---: | ---: | ---: |",
    ]
    total_files = 0
    total_open = 0
    total_all = 0
    total_sessions = 0
    total_cu = 0.0

    for p in pillars:
        files = resolve_pillar_lean_files(repo_root, p)
        secs = sections_by_pillar.get(p.id, [])
        open_cnt = sum(1 for s in secs if s.status != "done")
        total_files += len(files)
        total_open += open_cnt
        total_all += len(secs)
        total_sessions += p.est_sessions
        total_cu += p.est_cu
        lines.append(
            f"| **`{p.id}`** | [`{p.directory}/`]({p.directory}/README.md) | "
            f"`{p.pillar}` | `{p.github_project_pillar}` | "
            f"{len(files)} | {open_cnt} / {len(secs)} | "
            f"{p.est_sessions} | {format_cu(p.est_cu)} |"
        )

    lines.append(
        f"| **Total** | **9 GUT-PCI Pillars + [`Completed/`](Completed/)** | — | "
        f"`9 + Cross-Pillar` | **{total_files}** | **{total_open} / {total_all}** | "
        f"**{total_sessions}** | **{format_cu(total_cu)}** |"
    )
    lines.append(TABLE_END)
    return "\n".join(lines)


def render_issue_dropdown_options(pillars: List[PillarMeta]) -> str:
    lines = [f"        {DROPDOWN_START}"]
    for p in pillars:
        lines.append(f'        - "{p.github_project_pillar}"')
    lines.append('        - "Cross-Pillar"')
    lines.append(f"        {DROPDOWN_END}")
    return "\n".join(lines)


def validate_repo(repo_root: Path, fix: bool = False) -> Tuple[List[str], List[str]]:
    errors: List[str] = []
    fixed: List[str] = []

    roadmaps_dir = repo_root / "roadmaps"
    if not roadmaps_dir.is_dir():
        return [f"Missing roadmaps/ directory at {roadmaps_dir}"], fixed

    # 1. Validate raw metadata.toml files & required schema
    pillar_dirs = sorted(
        d for d in roadmaps_dir.iterdir() if d.is_dir() and re.match(r"^P\d+_", d.name)
    )
    if not pillar_dirs:
        errors.append("No P*_ pillar directories found under roadmaps/")
        return errors, fixed

    seen_ids: Set[str] = set()
    seen_slugs: Set[str] = set()
    seen_project_pillars: Set[str] = set()
    file_owners: Dict[str, str] = {}

    for pdir in pillar_dirs:
        meta_path = pdir / "metadata.toml"
        if not meta_path.is_file():
            errors.append(f"{pdir.name}: missing metadata.toml")
            continue
        try:
            raw = tomllib.loads(meta_path.read_text(encoding="utf-8"))
        except Exception as exc:
            errors.append(f"{pdir.name}/metadata.toml: TOML parse error: {exc}")
            continue

        for req in REQUIRED_METADATA_FIELDS:
            if req not in raw:
                errors.append(f"{pdir.name}/metadata.toml: missing required field '{req}'")
        if any(req not in raw for req in REQUIRED_METADATA_FIELDS):
            continue

        pid = str(raw["id"])
        slug = str(raw["pillar"])
        gpp = str(raw["github_project_pillar"])

        if not re.match(r"^P\d+$", pid):
            errors.append(f"{pdir.name}/metadata.toml: invalid id '{pid}' (expected P<n>)")
        if pid in seen_ids:
            errors.append(f"{pdir.name}/metadata.toml: duplicate pillar id '{pid}'")
        seen_ids.add(pid)

        if len(slug) > 20 or not re.match(r"^[a-z0-9-]+$", slug):
            errors.append(
                f"{pdir.name}/metadata.toml: invalid slug '{slug}' (must be <=20 lowercase ASCII/hyphen)"
            )
        if slug in seen_slugs:
            errors.append(f"{pdir.name}/metadata.toml: duplicate pillar slug '{slug}'")
        seen_slugs.add(slug)

        expected_gpp = f"{pid} · {slug}"
        if gpp != expected_gpp:
            errors.append(
                f"{pdir.name}/metadata.toml: github_project_pillar '{gpp}' != expected '{expected_gpp}'"
            )
        seen_project_pillars.add(gpp)

        if not isinstance(raw["arxiv_classes"], list) or not raw["arxiv_classes"]:
            errors.append(f"{pdir.name}/metadata.toml: arxiv_classes must be a non-empty list")
        if not isinstance(raw["facades"], list) or not raw["facades"]:
            errors.append(f"{pdir.name}/metadata.toml: facades must be a non-empty list")
        else:
            for fac in raw["facades"]:
                if not facade_exists_on_disk(repo_root, str(fac)):
                    errors.append(
                        f"{pdir.name}/metadata.toml: facade '{fac}' does not resolve to any .lean module on disk"
                    )

        if not isinstance(raw["source_dirs"], list) or not raw["source_dirs"]:
            errors.append(f"{pdir.name}/metadata.toml: source_dirs must be a non-empty list")
        else:
            for entry in raw["source_dirs"]:
                matched = expand_source_entry(repo_root, str(entry))
                if not matched:
                    errors.append(
                        f"{pdir.name}/metadata.toml: source_dirs entry '{entry}' matched 0 .lean files"
                    )
                for fp in matched:
                    rel = fp.relative_to(repo_root).as_posix()
                    prev = file_owners.get(rel)
                    if prev is not None and prev != pid:
                        errors.append(
                            f"Overlapping source_dirs: '{rel}' claimed by both {prev} and {pid}"
                        )
                    file_owners[rel] = pid

        for fname in ("README.md", "STATUS.md", "PROGRESS.md"):
            if not (pdir / fname).is_file():
                errors.append(f"{pdir.name}: missing required file {fname}")

    if errors:
        return errors, fixed

    pillars, sections = load_all_sections(repo_root)
    sections_by_pillar: Dict[str, List] = {p.id: [] for p in pillars}
    for s in sections:
        sections_by_pillar.setdefault(s.pillar_id, []).append(s)

    # Check section est_sessions / est_cu rollups match metadata.toml
    for p in pillars:
        secs = sections_by_pillar.get(p.id, [])
        if not secs:
            errors.append(f"{p.directory}/README.md: contains 0 numbered sections")
            continue
        open_secs = [s for s in secs if s.status != "done"]
        sum_sess = sum(s.est_sessions for s in open_secs)
        sum_cu = sum(s.est_cu for s in open_secs)
        if sum_sess != p.est_sessions:
            errors.append(
                f"{p.directory}: metadata.toml est_sessions={p.est_sessions} != README open sections sum {sum_sess}"
            )
        if abs(sum_cu - p.est_cu) > 1e-6:
            errors.append(
                f"{p.directory}: metadata.toml est_cu={p.est_cu} != README open sections sum {sum_cu}"
            )

    # 2. Validate roadmaps/README.md managed pillar table
    readme_path = roadmaps_dir / "README.md"
    expected_table = render_pillar_table(repo_root, pillars, sections_by_pillar)
    if not readme_path.is_file():
        errors.append("roadmaps/README.md: missing master index")
    else:
        readme_txt = readme_path.read_text(encoding="utf-8")
        pattern = re.compile(
            re.escape(TABLE_START) + r".*?" + re.escape(TABLE_END),
            re.DOTALL,
        )
        m = pattern.search(readme_txt)
        if not m:
            errors.append(
                f"roadmaps/README.md: missing {TABLE_START} ... {TABLE_END} marker block"
            )
        elif m.group(0) != expected_table:
            if fix:
                updated = pattern.sub(expected_table, readme_txt, count=1)
                readme_path.write_text(updated, encoding="utf-8", newline="\n")
                fixed.append("roadmaps/README.md")
            else:
                errors.append(
                    "roadmaps/README.md: pillar rollup table out of sync with metadata.toml (run with --fix)"
                )

    # 3. Validate .github/ISSUE_TEMPLATE/session-goal.yml Pillar dropdown
    tpl_path = repo_root / ".github" / "ISSUE_TEMPLATE" / "session-goal.yml"
    expected_dropdown = render_issue_dropdown_options(pillars)
    if not tpl_path.is_file():
        errors.append(".github/ISSUE_TEMPLATE/session-goal.yml: missing issue template")
    else:
        tpl_txt = tpl_path.read_text(encoding="utf-8")
        dpat = re.compile(
            r"[ \t]*" + re.escape(DROPDOWN_START) + r".*?" + re.escape(DROPDOWN_END),
            re.DOTALL,
        )
        dm = dpat.search(tpl_txt)
        if not dm:
            errors.append(
                f".github/ISSUE_TEMPLATE/session-goal.yml: missing {DROPDOWN_START} ... {DROPDOWN_END} block"
            )
        elif dm.group(0) != expected_dropdown:
            if fix:
                updated = dpat.sub(expected_dropdown, tpl_txt, count=1)
                tpl_path.write_text(updated, encoding="utf-8", newline="\n")
                fixed.append(".github/ISSUE_TEMPLATE/session-goal.yml")
            else:
                errors.append(
                    ".github/ISSUE_TEMPLATE/session-goal.yml: Pillar dropdown out of sync with metadata.toml (run with --fix)"
                )

    return errors, fixed


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Check (and optionally --fix) 1:1 parity across roadmaps/ metadata, README, and issue form."
    )
    parser.add_argument("--repo", type=Path, default=DEFAULT_REPO_ROOT, help="PhysProof repo root")
    parser.add_argument("--fix", action="store_true", help="Auto-update roadmaps/README.md and session-goal.yml")
    args = parser.parse_args(argv)

    repo_root = args.repo.resolve()
    errors, fixed = validate_repo(repo_root, fix=args.fix)
    for item in fixed:
        print(f"[FIXED] {item}")
    if errors:
        for err in errors:
            print(f"[ERROR] {err}", file=sys.stderr)
        return 1
    print("OK: 1:1 parity verified across roadmaps/P*/metadata.toml, roadmaps/README.md, and session-goal.yml.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
