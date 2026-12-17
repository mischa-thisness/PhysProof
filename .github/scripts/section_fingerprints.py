#!/usr/bin/env python3
"""Extract numbered roadmap sections, stable slugs/keys, status markers, and *Needs:* edges.

Parses every ``roadmaps/P*/README.md`` paired with its ``metadata.toml`` and produces
deterministic section fingerprints used by ``gen_goals.py``, ``check_roadmap_areas.py``,
``sync_github_project.py``, and ``build_pages_blueprint.py``.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
import tomllib
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Dict, Iterable, List, Optional, Tuple

DEFAULT_REPO_ROOT = Path(__file__).resolve().parents[2]

SECTION_HEADER_RE = re.compile(
    r"^##\s+(\d+)\.\s+\[(x|X| |~)\]\s+(?:held:\s*([^—\-\n]+?)\s*(?:—|--|-)\s*)?(.+?)\s*$"
)
PLAIN_HEADER_RE = re.compile(r"^##\s+(\d+)\.\s+(.+?)\s*$")
NEEDS_RE = re.compile(r"^\s*[-*]?\s*\*Needs:\*\s*(.+?)\s*$", re.IGNORECASE)
EST_SESSIONS_RE = re.compile(r"\*\*Est\.\s*Sessions:\*\*\s*`?(\d+)`?", re.IGNORECASE)
EST_CU_RE = re.compile(r"\*\*Colab\s*CU:\*\*\s*`?(\d+(?:\.\d+)?)`?", re.IGNORECASE)
DONE_CRITERIA_RE = re.compile(r"^\s*[-*]\s*\*\*Done\s+criteria:\*\*\s*(.+?)\s*$", re.IGNORECASE)
TAG_ID_RE = re.compile(r"\b(?:PP|SOC)-\d{3,4}\b")
KEY_TOKEN_RE = re.compile(r"`([^`]+)`")


@dataclass(frozen=True)
class PillarMeta:
    id: str
    pillar: str
    title: str
    directory: str
    arxiv_classes: Tuple[str, ...]
    facades: Tuple[str, ...]
    source_dirs: Tuple[str, ...]
    est_sessions: int
    est_cu: float
    github_project_pillar: str


@dataclass(frozen=True)
class RoadmapSection:
    pillar_id: str
    pillar_slug: str
    pillar_dir: str
    number: int
    key: str
    slug: str
    qualified_slug: str
    title: str
    status: str  # "done" | "open" | "held"
    held_reason: Optional[str]
    needs: Tuple[str, ...]
    tags: Tuple[str, ...]
    est_sessions: int
    est_cu: float
    done_criteria: str
    fingerprint: str
    readme_relpath: str
    line_number: int


def slugify(text: str) -> str:
    cleaned = re.sub(r"`([^`]*)`", r"\1", text)
    cleaned = re.sub(r"[^a-zA-Z0-9]+", "-", cleaned.lower()).strip("-")
    cleaned = re.sub(r"-{2,}", "-", cleaned)
    return cleaned[:64].strip("-") or "section"


def compute_fingerprint(
    pillar_id: str,
    number: int,
    title: str,
    needs: Iterable[str],
) -> str:
    norm_title = re.sub(r"\s+", " ", title.strip().lower())
    payload = "|".join([pillar_id, str(number), norm_title, ",".join(sorted(needs))])
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()[:12]


def load_pillar_metadata(repo_root: Path) -> List[PillarMeta]:
    roadmaps_dir = repo_root / "roadmaps"
    if not roadmaps_dir.is_dir():
        return []
    pillars: List[PillarMeta] = []
    for child in sorted(roadmaps_dir.iterdir()):
        if not child.is_dir() or not re.match(r"^P\d+_", child.name):
            continue
        meta_file = child / "metadata.toml"
        if not meta_file.is_file():
            continue
        raw = tomllib.loads(meta_file.read_text(encoding="utf-8"))
        pillars.append(
            PillarMeta(
                id=str(raw["id"]),
                pillar=str(raw["pillar"]),
                title=str(raw["title"]),
                directory=child.name,
                arxiv_classes=tuple(str(x) for x in raw.get("arxiv_classes", [])),
                facades=tuple(str(x) for x in raw.get("facades", [])),
                source_dirs=tuple(str(x) for x in raw.get("source_dirs", [])),
                est_sessions=int(raw.get("est_sessions", 0)),
                est_cu=float(raw.get("est_cu", 0)),
                github_project_pillar=str(raw.get("github_project_pillar", "")),
            )
        )
    pillars.sort(key=lambda p: (int(p.id[1:]) if p.id[1:].isdigit() else 999, p.id))
    return pillars


def _parse_needs(raw_needs: str) -> Tuple[str, ...]:
    trimmed = raw_needs.strip().rstrip(".")
    if not trimmed or trimmed.lower() in {"(none)", "none", "n/a", "-", "—"}:
        return ()
    backticked = [m.strip() for m in KEY_TOKEN_RE.findall(trimmed) if m.strip()]
    if backticked:
        return tuple(dict.fromkeys(backticked))
    parts = [p.strip().strip("`") for p in re.split(r"[,;]+", trimmed) if p.strip()]
    return tuple(
        dict.fromkeys(
            p for p in parts if p.lower() not in {"(none)", "none", "n/a", "-", "—"}
        )
    )


def parse_pillar_sections(repo_root: Path, pillar: PillarMeta) -> List[RoadmapSection]:
    readme_path = repo_root / "roadmaps" / pillar.directory / "README.md"
    if not readme_path.is_file():
        return []
    lines = readme_path.read_text(encoding="utf-8").splitlines()
    blocks: List[Tuple[int, int, str, Optional[str], str, List[str]]] = []

    current: Optional[Tuple[int, int, str, Optional[str], str, List[str]]] = None
    for idx, line in enumerate(lines, start=1):
        m = SECTION_HEADER_RE.match(line)
        if m:
            if current is not None:
                blocks.append(current)
            num = int(m.group(1))
            marker = m.group(2)
            held_reason = m.group(3).strip() if m.group(3) else None
            title = m.group(4).strip()
            if marker in ("x", "X"):
                status = "done"
            elif marker == "~":
                status = "held"
                if not held_reason and title.lower().startswith("held:"):
                    held_reason = title.split(":", 1)[1].strip()
            else:
                status = "open"
            current = (idx, num, status, held_reason, title, [])
            continue

        if line.startswith("## "):
            pm = PLAIN_HEADER_RE.match(line)
            if pm:
                if current is not None:
                    blocks.append(current)
                current = (idx, int(pm.group(1)), "open", None, pm.group(2).strip(), [])
                continue
            if current is not None:
                blocks.append(current)
                current = None
            continue

        if current is not None:
            current[5].append(line)

    if current is not None:
        blocks.append(current)

    sections: List[RoadmapSection] = []
    rel = readme_path.relative_to(repo_root).as_posix()
    for line_no, num, status, held_reason, title, body_lines in blocks:
        needs: Tuple[str, ...] = ()
        est_sessions = 0
        est_cu = 0.0
        done_criteria = ""
        body_text = "\n".join(body_lines)
        for bl in body_lines:
            nm = NEEDS_RE.match(bl)
            if nm:
                needs = _parse_needs(nm.group(1))
            sm = EST_SESSIONS_RE.search(bl)
            if sm:
                est_sessions = int(sm.group(1))
            cm = EST_CU_RE.search(bl)
            if cm:
                est_cu = float(cm.group(1))
            dm = DONE_CRITERIA_RE.match(bl)
            if dm:
                done_criteria = dm.group(1).strip()
            if status == "held" and held_reason is None:
                hm = re.search(r"held:\s*(.+)$", bl, re.IGNORECASE)
                if hm:
                    held_reason = hm.group(1).strip()

        tags = tuple(dict.fromkeys(TAG_ID_RE.findall(title + "\n" + body_text)))
        key = f"{pillar.id}.{num}"
        slug = slugify(title)
        qualified_slug = f"{pillar.pillar}/{slug}"
        fp = compute_fingerprint(pillar.id, num, title, needs)
        sections.append(
            RoadmapSection(
                pillar_id=pillar.id,
                pillar_slug=pillar.pillar,
                pillar_dir=pillar.directory,
                number=num,
                key=key,
                slug=slug,
                qualified_slug=qualified_slug,
                title=title,
                status=status,
                held_reason=held_reason,
                needs=needs,
                tags=tags,
                est_sessions=est_sessions,
                est_cu=est_cu,
                done_criteria=done_criteria,
                fingerprint=fp,
                readme_relpath=rel,
                line_number=line_no,
            )
        )
    return sections


def load_all_sections(repo_root: Path) -> Tuple[List[PillarMeta], List[RoadmapSection]]:
    pillars = load_pillar_metadata(repo_root)
    sections: List[RoadmapSection] = []
    for p in pillars:
        sections.extend(parse_pillar_sections(repo_root, p))
    return pillars, sections


def build_section_index(sections: Iterable[RoadmapSection]) -> Dict[str, RoadmapSection]:
    idx: Dict[str, RoadmapSection] = {}
    for sec in sections:
        idx[sec.key] = sec
        idx[sec.qualified_slug] = sec
    return idx


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Extract numbered PhysProof roadmap sections, slugs, and *Needs:* edges."
    )
    parser.add_argument("--repo", type=Path, default=DEFAULT_REPO_ROOT, help="PhysProof repo root")
    parser.add_argument("--json", action="store_true", help="Emit JSON output")
    args = parser.parse_args(argv)

    repo_root = args.repo.resolve()
    pillars, sections = load_all_sections(repo_root)
    if args.json:
        payload = {
            "pillars": [asdict(p) for p in pillars],
            "sections": [asdict(s) for s in sections],
        }
        print(json.dumps(payload, indent=2))
        return 0

    print(f"Pillars: {len(pillars)} | Sections: {len(sections)}")
    for sec in sections:
        mark = {"done": "[x]", "open": "[ ]", "held": "[~]"}[sec.status]
        needs_str = ", ".join(sec.needs) if sec.needs else "-"
        print(
            f"  {sec.key:5s} {mark} {sec.fingerprint} | "
            f"{sec.est_sessions}s / {sec.est_cu:g}CU | needs=[{needs_str}] | {sec.title}"
        )
    return 0


if __name__ == "__main__":
    sys.exit(main())
