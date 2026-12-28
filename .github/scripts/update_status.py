#!/usr/bin/env python3
"""Deterministically scan on-disk .lean files and tags.json to generate SHA-headed STATUS.md snapshots.

Fact-first scanner: strips Lean 4 block comments (nested ``/- ... -/``), line comments (``-- ...``),
and string literals before counting ``theorem``/``lemma`` declarations, ``axiom`` declarations, and
``sorry`` tokens under each pillar's ``source_dirs``. Enriches every pillar snapshot with live
``tags.json`` headline/tag metrics. The registries in this repository name declarations, not modules,
so without a sibling ``physproof-live`` checkout nothing is written if they hold any tag.

``--write`` pins the present commit, and stops if a Lean file differs from it. A committed file can't
hold the id of its own commit, so ``--check`` asks for three things: the pinned commit is the present
one or an ancestor of it, every figure recomputed now is the one in the file, and so is every figure
recomputed on the pinned commit.
"""
from __future__ import annotations

import argparse
import io
import json
import re
import subprocess
import sys
import tarfile
import tempfile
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
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:public|private|protected|noncomputable|unsafe|partial)\s+)*(?:theorem|lemma)\s+(?:[^\W\d]|«)",
    re.MULTILINE,
)
DECL_AXIOM_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:public|private|protected|noncomputable|unsafe)\s+)*axiom\s+(?:[^\W\d]|«)",
    re.MULTILINE,
)
# `warn.sorry` is the name of a Lean option, not an open proof.
SORRY_TOKEN_RE = re.compile(r"(?<!\bwarn\.)\bsorry\b")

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


PIN_RE = re.compile(r"^- \*\*Pinned `PhysProof` Commit:\*\* `[^`]*` \(`([^`]*)`\)$", re.MULTILINE)


def pinned_commit(status_text: str) -> Optional[str]:
    """The full commit id that a STATUS.md names, or None unless there is exactly one."""
    found = PIN_RE.findall(status_text)
    return found[0] if len(found) == 1 else None


def pin_problem(repo_root: Path, pin: str, override: Optional[str] = None) -> Optional[str]:
    """Why ``pin`` is not the present commit or an ancestor of it, or None if it is."""
    if override:
        return None if pin == override else f"names commit {pin}, not {override}"
    if not re.fullmatch(r"[0-9a-f]{40}", pin):
        return f"names {pin!r}, which is not a full commit id"

    def git(*args: str) -> subprocess.CompletedProcess:
        return subprocess.run(["git", "-C", str(repo_root), *args], capture_output=True, text=True)

    code = git("merge-base", "--is-ancestor", pin, "HEAD").returncode
    if code == 0:
        return None
    if git("rev-parse", "--is-shallow-repository").stdout.strip() == "true":
        return f"names commit {pin[:8]}, which this shallow clone can't check (run git fetch --unshallow)"
    if code == 1:
        return f"names commit {pin[:8]}, which is not an ancestor of the present commit"
    return f"names commit {pin[:8]}, which this repository doesn't know"


# Every file that the figures are computed from, apart from tags.json.
MEASURED_PATHS = (":(glob)**/*.lean", ":(glob)roadmaps/*/metadata.toml")


def uncommitted_sources(repo_root: Path) -> Optional[List[str]]:
    """The measured files that differ from the present commit, or None if git can't tell."""
    res = subprocess.run(
        ["git", "-C", str(repo_root), "status", "--porcelain", "--untracked-files=all", "--", *MEASURED_PATHS],
        capture_output=True, text=True,
    )
    return res.stdout.splitlines() if res.returncode == 0 else None


def unpack_commit(repo_root: Path, commit: str, target: Path) -> None:
    """Write the measured files, as they are in ``commit``, below ``target``."""
    res = subprocess.run(
        ["git", "-C", str(repo_root), "archive", "--format=tar", commit, "--", *MEASURED_PATHS],
        capture_output=True, check=True,
    )
    with tarfile.open(fileobj=io.BytesIO(res.stdout)) as tar:
        tar.extractall(target, filter="data")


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

    # Without tags.json: repo-level totals from TagRegistry.lean + HeadlineScopeLedger.lean + Shards/Wave*.lean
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
            r"headline_scope\s+([^\s(]+)[\s\S]*?\(grade\s*:=\s*([a-z_]+)",
            cleaned,
        ):
            decl_grade[m.group(1)] = m.group(2)

    tags_found: List[Tuple[str, str]] = []
    for tf in tag_files:
        if not tf.is_file():
            continue
        raw = tf.read_text(encoding="utf-8", errors="ignore")
        for m in re.finditer(r'add_to_phys_tag\s+"(PP-\d{4})"\s+"[^"]*"\s+([^\s"]+)', raw):
            tags_found.append((m.group(1), m.group(2)))

    return {}, len(tags_found), len(decl_grade), "in-repo-fallback"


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

    _, full_sha = get_head_sha(repo_root, override=sha_override)
    resolved_tags = discover_tags_json(repo_root, tags_json)
    tags_by_mod, corpus_tags, corpus_headlines, src_label = load_tags_by_module(
        repo_root, resolved_tags
    )
    if resolved_tags is None and corpus_tags:
        return 1, [
            "[ERROR] No tags.json, so the tags can't be assigned to pillars. Nothing was written. "
            "Clone physproof-live beside this repository or pass --tags-json."
        ]
    if write and not sha_override:
        changed = uncommitted_sources(repo_root)
        if changed is None:
            return 1, ["[ERROR] No git repository, so there is no commit to name. Nothing was written."]
        if changed:
            return 1, [
                f"[ERROR] {len(changed)} measured file(s) differ from the present commit, so its figures would be "
                f"wrong. Nothing was written. Commit them first: {', '.join(c[3:] for c in changed[:3])}"
            ]

    def measure(root: Path, pillar: PillarMeta) -> Tuple[LeanScanStats, PillarTagStats]:
        lean_files = resolve_pillar_lean_files(root, pillar)
        return scan_lean_files(lean_files), compute_pillar_tags(root, lean_files, tags_by_mod, src_label)

    def render(pillar: PillarMeta, sha: str, scan: LeanScanStats, tstats: PillarTagStats) -> str:
        return render_status_md(
            pillar=pillar,
            short_sha=sha[:8],
            full_sha=sha,
            scan=scan,
            tstats=tstats,
            corpus_tags=corpus_tags,
            corpus_headlines=corpus_headlines,
        )

    drifted: List[str] = []
    texts: Dict[str, str] = {}
    pins: Dict[str, Optional[str]] = {}
    totals = {"files": 0, "loc": 0, "theorems": 0, "axioms": 0, "sorrys": 0, "tags": 0, "headlines": 0}

    for pillar in pillars:
        scan, tstats = measure(repo_root, pillar)
        totals["files"] += scan.files
        totals["loc"] += scan.loc
        totals["theorems"] += scan.theorems
        totals["axioms"] += scan.axioms
        totals["sorrys"] += scan.sorrys
        totals["tags"] += tstats.tag_count
        totals["headlines"] += tstats.headline_count

        rel = f"roadmaps/{pillar.directory}/STATUS.md"
        status_path = repo_root / rel
        if write:
            status_path.write_text(render(pillar, full_sha, scan, tstats), encoding="utf-8", newline="\n")
            messages.append(
                f"[WRITE] {rel} ({scan.files} files, {scan.loc:,} LOC, {scan.theorems:,} thms, "
                f"{scan.axioms} axioms, {scan.sorrys} sorrys, {tstats.headline_count} headlines/{tstats.tag_count} tags)"
            )
        if check:
            if not status_path.is_file():
                drifted.append(f"Missing {rel}")
                continue
            text = texts[rel] = status_path.read_text(encoding="utf-8")
            pin = pins[rel] = pinned_commit(text)
            if pin is None:
                drifted.append(f"{rel} names no commit, or more than one (run update_status.py --write)")
                continue
            if text != render(pillar, pin, scan, tstats):
                drifted.append(f"Drifted {rel} (run update_status.py --write)")
            problem = pin_problem(repo_root, pin, sha_override)
            if problem:
                drifted.append(f"{rel} {problem}")

    if len(set(pins.values())) > 1:
        drifted.append("The STATUS.md files name different commits (run update_status.py --write)")
    if check and not drifted and not sha_override:
        # The files are right for the present state. Are they also right for the commit that they name?
        pin = next(iter(pins.values()))
        with tempfile.TemporaryDirectory() as td:
            unpack_commit(repo_root, pin, Path(td))
            then = {f"roadmaps/{p.directory}/STATUS.md": p for p in load_pillar_metadata(Path(td))}
            for rel, text in texts.items():
                if rel not in then or text != render(then[rel], pin, *measure(Path(td), then[rel])):
                    drifted.append(
                        f"{rel} has figures that aren't those of the commit it names, {pin[:8]} "
                        "(commit the Lean files, then run update_status.py --write)"
                    )

    if drifted:
        for d in drifted:
            messages.append(f"[ERROR] {d}")
        return 1, messages

    pinned = next(iter(pins.values()), None) or full_sha
    messages.append(
        f"OK: {len(pillars)} STATUS.md snapshots @ {pinned[:8]} "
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
