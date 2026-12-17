#!/usr/bin/env python3
"""Deterministically scan on-disk .lean files and tags.json to generate SHA-headed STATUS.md snapshots.

Fact-first scanner: strips Lean 4 block comments (nested ``/- ... -/``), line comments (``-- ...``),
and string literals before counting ``theorem``/``lemma`` declarations, ``axiom`` declarations, and
``sorry`` tokens under each pillar's ``source_dirs``. Enriches every pillar snapshot with live
``tags.json`` headline/tag metrics (falling back cleanly to in-repo TagRegistry/HeadlineScopeLedger
parsing when running standalone without a sibling ``physproof-live`` checkout).
"""
from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Optional, Tuple

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from check_roadmap_areas import resolve_pillar_lean_files  # noqa: E402
from section_fingerprints import (  # noqa: E402
    DEFAULT_REPO_ROOT,
    PillarMeta,
    load_pillar_metadata,
)

DECL_THEOREM_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*(?:theorem|lemma)\s+[A-Za-z_]",
    re.MULTILINE,
)
DECL_AXIOM_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe)\s+)*axiom\s+[A-Za-z_]",
    re.MULTILINE,
)
SORRY_TOKEN_RE = re.compile(r"\bsorry\b")

GRADE_ORDER = (
    "whole",
    "clauses",
    "special_case",
    "conditional_on",
    "toy_model",
    "more_general",
    "statement_only",
    "refutes",
)


@dataclass
class LeanScanStats:
    files: int
    loc: int
    theorems: int
    axioms: int
    sorrys: int


@dataclass
class PillarTagStats:
    tag_count: int
    headline_count: int
    grades: Dict[str, int]
    sample_tags: List[str]
    source_label: str


def strip_lean_comments_and_strings(text: str) -> str:
    """Nesting-aware Lean 4 comment and string-literal stripper preserving newlines."""
    out: List[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    in_string = False
    in_line_comment = False

    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""

        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
                out.append("\n")
            i += 1
            continue

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
                continue
            if ch == "\n":
                out.append("\n")
            i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                if nxt == "\n":
                    out.append("\n")
                i += 2
                continue
            if ch == '"':
                in_string = False
                out.append(" ")
                i += 1
                continue
            if ch == "\n":
                out.append("\n")
            i += 1
            continue

        if ch == "-" and nxt == "-":
            in_line_comment = True
            i += 2
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
            continue
        if ch == '"':
            in_string = True
            out.append(" ")
            i += 1
            continue

        out.append(ch)
        i += 1

    return "".join(out)


def scan_lean_files(files: List[Path]) -> LeanScanStats:
    loc = 0
    theorems = 0
    axioms = 0
    sorrys = 0
    for fp in files:
        raw = fp.read_text(encoding="utf-8", errors="ignore")
        loc += raw.count("\n") + (0 if not raw or raw.endswith("\n") else 1)
        cleaned = strip_lean_comments_and_strings(raw)
        theorems += len(DECL_THEOREM_RE.findall(cleaned))
        axioms += len(DECL_AXIOM_RE.findall(cleaned))
        sorrys += len(SORRY_TOKEN_RE.findall(cleaned))
    return LeanScanStats(
        files=len(files),
        loc=loc,
        theorems=theorems,
        axioms=axioms,
        sorrys=sorrys,
    )


def get_head_sha(repo_root: Path, override: Optional[str] = None) -> Tuple[str, str]:
    if override:
        return override[:8], override
    try:
        full = subprocess.check_output(
            ["git", "-C", str(repo_root), "rev-parse", "HEAD"],
            text=True,
            stderr=subprocess.DEVNULL,
        ).strip()
        return full[:8], full
    except Exception:
        return "00000000", "0000000000000000000000000000000000000000"


def discover_tags_json(repo_root: Path, explicit: Optional[Path]) -> Optional[Path]:
    if explicit is not None:
        return explicit if explicit.is_file() else None
    candidates = [
        repo_root.parent / "physproof-live" / "public" / "data" / "tags.json",
        repo_root / "docs" / "data" / "tags.json",
    ]
    for cand in candidates:
        if cand.is_file():
            return cand
    return None


def _relpath_to_module(rel_posix: str) -> str:
    if rel_posix == "PhysProof.lean":
        return "PhysProof"
    if rel_posix.endswith(".lean"):
        return rel_posix[:-5].replace("/", ".")
    return rel_posix.replace("/", ".")


def load_tags_by_module(
    repo_root: Path,
    tags_json_path: Optional[Path],
) -> Tuple[Dict[str, List[dict]], int, int, str]:
    """Return (tags_by_module, total_tags, total_headlines, source_label)."""
    if tags_json_path and tags_json_path.is_file():
        data = json.loads(tags_json_path.read_text(encoding="utf-8"))
        tags_list = data.get("tags", [])
        scopes_list = data.get("scopes", [])
        by_mod: Dict[str, List[dict]] = {}
        for t in tags_list:
            mod = str(t.get("module", ""))
            by_mod.setdefault(mod, []).append(t)
        return by_mod, len(tags_list), len(scopes_list), "tags.json"

    # Standalone fallback: parse TagRegistry.lean + HeadlineScopeLedger.lean + Shards/Wave*.lean
    # (maps PP-XXXX and headline_scope declarations to repo-level totals when sibling tags.json is absent)
    tag_files = [
        repo_root / "PhysProof" / "Validation" / "TagRegistry.lean",
        *(sorted((repo_root / "PhysProof" / "Validation" / "Shards").glob("*.lean"))
          if (repo_root / "PhysProof" / "Validation" / "Shards").is_dir() else []),
    ]
    scope_files = [
        repo_root / "PhysProof" / "Validation" / "HeadlineScopeLedger.lean",
        *(sorted((repo_root / "PhysProof" / "Validation" / "Shards").glob("*.lean"))
          if (repo_root / "PhysProof" / "Validation" / "Shards").is_dir() else []),
    ]
    decl_grade: Dict[str, str] = {}
    for sf in scope_files:
        if not sf.is_file():
            continue
        cleaned = strip_lean_comments_and_strings(sf.read_text(encoding="utf-8", errors="ignore"))
        # Exclude #guard_msgs negative-control blocks
        cleaned = re.sub(r"#guard_msgs[\s\S]*?(?=\nheadline_scope\s|\Z)", "", cleaned)
        for m in re.finditer(
            r"headline_scope\s+([A-Za-z0-9_.']+)[\s\S]*?\(grade\s*:=\s*([a-z_]+)",
            cleaned,
        ):
            decl_grade[m.group(1)] = m.group(2)

    tags_found: List[Tuple[str, str]] = []
    for tf in tag_files:
        if not tf.is_file():
            continue
        raw = tf.read_text(encoding="utf-8", errors="ignore")
        for m in re.finditer(r'add_to_phys_tag\s+"(PP-\d{4})"\s+"[^"]*"\s+([A-Za-z0-9_.\']+)', raw):
            tags_found.append((m.group(1), m.group(2)))

    by_mod: Dict[str, List[dict]] = {}
    for tid, decl in tags_found:
        grade = decl_grade.get(decl)
        entry = {"id": tid, "decl": decl, "scope": {"grade": grade} if grade else None}
        # Infer prefix module heuristically for fallback display
        parts = decl.split(".")
        mod_guess = ".".join(parts[:-1]) if len(parts) > 1 else "PhysProof"
        by_mod.setdefault(mod_guess, []).append(entry)

    return by_mod, len(tags_found), len(decl_grade), "in-repo-fallback"


def compute_pillar_tags(
    repo_root: Path,
    pillar_files: List[Path],
    tags_by_mod: Dict[str, List[dict]],
    source_label: str,
) -> PillarTagStats:
    mod_set = {_relpath_to_module(fp.relative_to(repo_root).as_posix()) for fp in pillar_files}
    matched: List[dict] = []
    for mod in sorted(mod_set):
        matched.extend(tags_by_mod.get(mod, []))
    grades: Dict[str, int] = {g: 0 for g in GRADE_ORDER}
    headlines = 0
    for item in matched:
        sc = item.get("scope")
        if isinstance(sc, dict) and sc.get("grade"):
            headlines += 1
            g = str(sc["grade"])
            grades[g] = grades.get(g, 0) + 1
    sample_tags = sorted({str(item["id"]) for item in matched if item.get("id")})
    return PillarTagStats(
        tag_count=len(matched),
        headline_count=headlines,
        grades=grades,
        sample_tags=sample_tags,
        source_label=source_label,
    )


def render_status_md(
    pillar: PillarMeta,
    short_sha: str,
    full_sha: str,
    scan: LeanScanStats,
    tstats: PillarTagStats,
    corpus_tags: int,
    corpus_headlines: int,
) -> str:
    grade_parts = [
        f"`{g}={tstats.grades[g]}`"
        for g in GRADE_ORDER
        if tstats.grades.get(g, 0) > 0
    ]
    grade_summary = ", ".join(grade_parts) if grade_parts else "`none`"
    tag_preview = ", ".join(f"`{t}`" for t in tstats.sample_tags[:16])
    if len(tstats.sample_tags) > 16:
        tag_preview += f", ... (+{len(tstats.sample_tags) - 16} more)"
    if not tag_preview:
        tag_preview = "*(none assigned directly in this subtree)*"

    lines = [
        f"# {pillar.id} · {pillar.title} — Status Snapshot (`{short_sha}`)",
        "",
        "<!-- Auto-generated by .github/scripts/update_status.py — do not hand-edit. -->",
        "",
        f"- **Pinned `PhysProof` Commit:** `{short_sha}` (`{full_sha}`)",
        f"- **Canonical Pillar:** `{pillar.pillar}` · **Project #3 Field:** `{pillar.github_project_pillar}`",
        f"- **Corpus Registry Anchor:** `{corpus_headlines}` graded headlines / `{corpus_tags}` `PP-XXXX` tags (`source: {tstats.source_label}`)",
        "",
        "## Deterministic On-Disk Lean 4 Metrics",
        "",
        "| Metric | Observed Value |",
        "| :--- | ---: |",
        f"| `.lean` Files | {scan.files:,} |",
        f"| Total LOC | {scan.loc:,} |",
        f"| `theorem` / `lemma` Declarations | {scan.theorems:,} |",
        f"| `axiom` Declarations (comment-stripped) | {scan.axioms:,} |",
        f"| `sorry` Tokens (comment-stripped) | {scan.sorrys:,} |",
        f"| Pillar `PP-XXXX` Tags | {tstats.tag_count:,} |",
        f"| Pillar Graded Headlines | {tstats.headline_count:,} |",
        "",
        f"- **Headline Grade Breakdown:** {grade_summary}",
        f"- **Tagged Anchors:** {tag_preview}",
        "",
        "## Scanned `source_dirs`",
        "",
    ]
    for sd in pillar.source_dirs:
        lines.append(f"- `{sd}`")
    lines.append("")
    return "\n".join(lines)


def run_update_status(
    repo_root: Path,
    write: bool = False,
    check: bool = False,
    tags_json: Optional[Path] = None,
    sha_override: Optional[str] = None,
) -> Tuple[int, List[str]]:
    messages: List[str] = []
    pillars = load_pillar_metadata(repo_root)
    if not pillars:
        return 1, ["No roadmaps/P*/metadata.toml found."]

    short_sha, full_sha = get_head_sha(repo_root, override=sha_override)
    resolved_tags = discover_tags_json(repo_root, tags_json)
    tags_by_mod, corpus_tags, corpus_headlines, src_label = load_tags_by_module(
        repo_root, resolved_tags
    )

    drifted: List[str] = []
    totals = {"files": 0, "loc": 0, "theorems": 0, "axioms": 0, "sorrys": 0, "tags": 0, "headlines": 0}

    for pillar in pillars:
        lean_files = resolve_pillar_lean_files(repo_root, pillar)
        scan = scan_lean_files(lean_files)
        tstats = compute_pillar_tags(repo_root, lean_files, tags_by_mod, src_label)
        totals["files"] += scan.files
        totals["loc"] += scan.loc
        totals["theorems"] += scan.theorems
        totals["axioms"] += scan.axioms
        totals["sorrys"] += scan.sorrys
        totals["tags"] += tstats.tag_count
        totals["headlines"] += tstats.headline_count

        expected = render_status_md(
            pillar=pillar,
            short_sha=short_sha,
            full_sha=full_sha,
            scan=scan,
            tstats=tstats,
            corpus_tags=corpus_tags,
            corpus_headlines=corpus_headlines,
        )
        status_path = repo_root / "roadmaps" / pillar.directory / "STATUS.md"
        rel = status_path.relative_to(repo_root).as_posix()

        if write:
            status_path.write_text(expected, encoding="utf-8", newline="\n")
            messages.append(
                f"[WRITE] {rel} ({scan.files} files, {scan.loc:,} LOC, {scan.theorems:,} thms, "
                f"{scan.axioms} axioms, {scan.sorrys} sorrys, {tstats.headline_count} headlines/{tstats.tag_count} tags)"
            )
        if check:
            if not status_path.is_file():
                drifted.append(f"Missing {rel}")
            elif status_path.read_text(encoding="utf-8") != expected:
                drifted.append(f"Drifted {rel} (run update_status.py --write)")

    if drifted:
        for d in drifted:
            messages.append(f"[ERROR] {d}")
        return 1, messages

    messages.append(
        f"OK: {len(pillars)} STATUS.md snapshots @ {short_sha} "
        f"({totals['files']:,} files, {totals['loc']:,} LOC, {totals['theorems']:,} thms/lemmas, "
        f"{totals['axioms']} axioms, {totals['sorrys']} sorrys; "
        f"{totals['headlines']}/{corpus_headlines} headlines, {totals['tags']}/{corpus_tags} tags via {src_label})."
    )
    return 0, messages


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Deterministically regenerate or check SHA-headed roadmaps/P*/STATUS.md snapshots."
    )
    parser.add_argument("--repo", type=Path, default=DEFAULT_REPO_ROOT, help="PhysProof repo root")
    parser.add_argument("--tags-json", type=Path, default=None, help="Optional explicit path to tags.json")
    parser.add_argument("--sha", default=None, help="Override commit SHA (for deterministic tests)")
    parser.add_argument("--write", action="store_true", help="Write updated STATUS.md files")
    parser.add_argument("--check", action="store_true", help="Verify STATUS.md files match live scan")
    args = parser.parse_args(argv)

    do_write = args.write
    do_check = args.check or not args.write
    rc, msgs = run_update_status(
        args.repo.resolve(),
        write=do_write,
        check=do_check,
        tags_json=args.tags_json,
        sha_override=args.sha,
    )
    for m in msgs:
        stream = sys.stderr if m.startswith("[ERROR]") else sys.stdout
        print(m, file=stream)
    return rc


if __name__ == "__main__":
    sys.exit(main())
