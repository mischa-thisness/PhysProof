#!/usr/bin/env python3
"""Build the static OLED (#000000) PhysProof 9-Pillar Tau Ceti Blueprint & Goal-Cone Portal.

Reads roadmaps/P*/{metadata.toml,README.md,STATUS.md,PROGRESS.md} and goals/*.toml cleanly
(100% standalone inside PhysProof; zero external CDNs) and emits:
  - <out>/index.html
  - <out>/data.json
  - <out>/.nojekyll
  - <out>/assets/{logo.svg,icon.png} (when present in docs/assets/)
"""
from __future__ import annotations

import argparse
import json
import re
import shutil
import sys
from dataclasses import asdict
from pathlib import Path
from typing import Any, Dict, List, Optional

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from gen_goals import compute_goal_cone, load_goal_specs, render_diagnostics_md  # noqa: E402
from section_fingerprints import (  # noqa: E402
    DEFAULT_REPO_ROOT,
    build_section_index,
    load_all_sections,
)

REPO_URL = "https://github.com/mischa-thisness/PhysProof"
PROJECT_URL = "https://github.com/users/mischa-thisness/projects/3"
OBSERVATORY_URL = "https://physproof.thisness.us/"

PILLAR_COLORS = {
    "P1": "#A855F7",
    "P2": "#00E5FF",
    "P3": "#FF2A6D",
    "P4": "#00FF94",
    "P5": "#FFB800",
    "P6": "#38BDF8",
    "P7": "#FF5E1A",
    "P8": "#F59E0B",
    "P9": "#C084FC",
}

def parse_status_md(status_path: Path) -> Dict[str, Any]:
    out: Dict[str, Any] = {
        "short_sha": "unknown",
        "full_sha": "",
        "files": 0,
        "loc": 0,
        "theorems": 0,
        "axioms": 0,
        "sorrys": 0,
        "tags": 0,
        "headlines": 0,
        "grades": {},
        "sample_tags": [],
        "corpus_headlines": 0,
        "corpus_tags": 0,
    }
    if not status_path.is_file():
        return out
    txt = status_path.read_text(encoding="utf-8")

    m_sha = re.search(r"\*\*Pinned `PhysProof` Commit:\*\*\s*`([0-9a-f]+)`\s*\(`([0-9a-f]+)`\)", txt)
    if m_sha:
        out["short_sha"] = m_sha.group(1)
        out["full_sha"] = m_sha.group(2)

    m_reg = re.search(
        r"\*\*Corpus Registry Anchor:\*\*\s*`(\d+)` graded headlines / `(\d+)` `PP-XXXX` tags",
        txt,
    )
    if m_reg:
        out["corpus_headlines"] = int(m_reg.group(1))
        out["corpus_tags"] = int(m_reg.group(2))

    row_map = {
        "`.lean` Files": "files",
        "Total LOC": "loc",
        "`theorem` / `lemma` Declarations": "theorems",
        "`axiom` Declarations (comment-stripped)": "axioms",
        "`sorry` Tokens (comment-stripped)": "sorrys",
        "Pillar `PP-XXXX` Tags": "tags",
        "Pillar Graded Headlines": "headlines",
    }
    for label, key in row_map.items():
        m = re.search(r"\|\s*" + re.escape(label) + r"\s*\|\s*([\d,]+)\s*\|", txt)
        if m:
            out[key] = int(m.group(1).replace(",", ""))

    m_grades = re.search(r"\*\*Headline Grade Breakdown:\*\*\s*(.+)", txt)
    if m_grades:
        for gm in re.finditer(r"`([a-z_]+)=(\d+)`", m_grades.group(1)):
            out["grades"][gm.group(1)] = int(gm.group(2))

    m_tags = re.search(r"\*\*Tagged Anchors:\*\*\s*(.+)", txt)
    if m_tags:
        out["sample_tags"] = re.findall(r"`(PP-\d{4})`", m_tags.group(1))

    return out

def parse_progress_md(progress_path: Path) -> List[str]:
    if not progress_path.is_file():
        return []
    entries: List[str] = []
    for line in progress_path.read_text(encoding="utf-8").splitlines():
        s = line.strip()
        if s.startswith("- "):
            entries.append(s[2:].strip())
    return entries

def collect_portal_data(repo_root: Path) -> Dict[str, Any]:
    pillars, sections = load_all_sections(repo_root)
    sec_index = build_section_index(sections)
    goal_specs = load_goal_specs(repo_root)
    goal_results = [compute_goal_cone(gs, sec_index) for gs in goal_specs]
    _, diag_errors = render_diagnostics_md(sections, sec_index, goal_results)

    secs_by_pillar: Dict[str, List[Dict[str, Any]]] = {p.id: [] for p in pillars}
    for sec in sections:
        secs_by_pillar.setdefault(sec.pillar_id, []).append(asdict(sec))

    pillar_cards: List[Dict[str, Any]] = []
    totals = {
        "files": 0,
        "loc": 0,
        "theorems": 0,
        "axioms": 0,
        "sorrys": 0,
        "tags": 0,
        "headlines": 0,
        "est_sessions": 0,
        "est_cu": 0.0,
        "sections_total": len(sections),
        "sections_done": sum(1 for s in sections if s.status == "done"),
        "sections_open": sum(1 for s in sections if s.status == "open"),
        "sections_held": sum(1 for s in sections if s.status == "held"),
    }
    grade_totals: Dict[str, int] = {}
    pinned_sha = "unknown"
    full_sha = ""

    for p in pillars:
        pdir = repo_root / "roadmaps" / p.directory
        st = parse_status_md(pdir / "STATUS.md")
        prog = parse_progress_md(pdir / "PROGRESS.md")
        if pinned_sha == "unknown" and st["short_sha"] != "unknown":
            pinned_sha = st["short_sha"]
            full_sha = st["full_sha"]

        for k in ("files", "loc", "theorems", "axioms", "sorrys", "tags", "headlines"):
            totals[k] += int(st[k])
        for gk, gv in st["grades"].items():
            grade_totals[gk] = grade_totals.get(gk, 0) + int(gv)
        totals["est_sessions"] += p.est_sessions
        totals["est_cu"] += p.est_cu

        psecs = secs_by_pillar.get(p.id, [])
        pillar_cards.append(
            {
                "id": p.id,
                "pillar": p.pillar,
                "title": p.title,
                "directory": p.directory,
                "color": PILLAR_COLORS.get(p.id, "#A855F7"),
                "arxiv_classes": list(p.arxiv_classes),
                "facades": list(p.facades),
                "source_dirs": list(p.source_dirs),
                "est_sessions": p.est_sessions,
                "est_cu": p.est_cu,
                "github_project_pillar": p.github_project_pillar,
                "status": st,
                "progress": prog,
                "sections": psecs,
                "done_sections": sum(1 for s in psecs if s["status"] == "done"),
                "open_sections": sum(1 for s in psecs if s["status"] != "done"),
            }
        )

    goals_payload: List[Dict[str, Any]] = []
    for res in goal_results:
        target_set = set(res.spec.targets)
        goals_payload.append(
            {
                "id": res.spec.id,
                "name": res.spec.name,
                "title": res.spec.title,
                "description": res.spec.description,
                "github_issues": list(res.spec.github_issues),
                "targets": list(res.spec.targets),
                "cone_size": len(res.ordered_sections),
                "done_count": res.done_count,
                "open_count": res.open_count,
                "held_count": res.held_count,
                "remaining_sessions": res.remaining_sessions,
                "remaining_cu": res.remaining_cu,
                "unresolved_targets": res.unresolved_targets,
                "unresolved_needs": [list(x) for x in res.unresolved_needs],
                "cycles": [list(c) for c in res.cycles],
                "items": [
                    {
                        "key": s.key,
                        "pillar_id": s.pillar_id,
                        "pillar_slug": s.pillar_slug,
                        "title": s.title,
                        "status": s.status,
                        "is_target": s.key in target_set or s.qualified_slug in target_set,
                        "est_sessions": 0 if s.status == "done" else s.est_sessions,
                        "est_cu": 0.0 if s.status == "done" else s.est_cu,
                        "needs": list(s.needs),
                        "tags": list(s.tags),
                        "done_criteria": s.done_criteria,
                        "readme_relpath": s.readme_relpath,
                    }
                    for s in res.ordered_sections
                ],
            }
        )

    return {
        "schema": "physproof-tauceti-blueprint/v1",
        "repo": "mischa-thisness/PhysProof",
        "repo_url": REPO_URL,
        "project_url": PROJECT_URL,
        "observatory_url": OBSERVATORY_URL,
        "pinned_sha": pinned_sha,
        "full_sha": full_sha,
        "diagnostics": {
            "status": "PASS" if diag_errors == 0 else "FAIL",
            "blocking_errors": diag_errors,
            "goal_count": len(goals_payload),
        },
        "totals": totals,
        "grade_totals": grade_totals,
        "pillars": pillar_cards,
        "goals": goals_payload,
        "sections": [asdict(s) for s in sections],
    }

def render_index_html(data: Dict[str, Any], has_logo: bool) -> str:
    # Escape </script> defensively in inline JSON bootstrap
    safe_json = json.dumps(data, ensure_ascii=False).replace("</", "<\\/")
    favicon_tag = '<link rel="icon" href="assets/icon.png" />' if has_logo else ""
    logo_img = (
        '<img src="assets/logo.svg" alt="PhysProof" class="brand-logo" />'
        if has_logo
        else '<span class="brand-dot" aria-hidden="true"></span>'
    )

    return f"""<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="utf-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1" />
  <title>PhysProof · 9-Pillar Tau Ceti Blueprint &amp; Goal-Cone Portal</title>
  <meta name="description" content="Out-of-band 9-Pillar GUT-PCI blueprint, topological goal cones, live on-disk Lean 4 metrics, and Colab CU burn-down for PhysProof." />
  {favicon_tag}
  <style>
    :root {{
      --bg: #000000;
      --surface: #07070b;
      --surface-2: #0e0e16;
      --border: #1e1e2e;
      --border-hi: #342b4d;
      --text: #f4f4f8;
      --muted: #9ca3af;
      --violet: #A855F7;
      --cyan: #00E5FF;
      --emerald: #00FF94;
      --gold: #FFB800;
      --crimson: #FF2A6D;
      --orange: #FF5E1A;
      --mono: ui-monospace, "Cascadia Code", "SFMono-Regular", Menlo, Consolas, monospace;
      --sans: system-ui, -apple-system, "Segoe UI", Roboto, Helvetica, Arial, sans-serif;
    }}
    * {{ box-sizing: border-box; }}
    html, body {{
      margin: 0;
      padding: 0;
      background: var(--bg);
      color: var(--text);
      font-family: var(--sans);
      line-height: 1.5;
      -webkit-font-smoothing: antialiased;
    }}
    a {{ color: var(--cyan); text-decoration: none; }}
    a:hover {{ text-decoration: underline; }}
    code {{
      font-family: var(--mono);
      font-size: 0.86em;
      background: rgba(168, 85, 247, 0.12);
      border: 1px solid rgba(168, 85, 247, 0.25);
      border-radius: 5px;
      padding: 0.08rem 0.36rem;
      color: #e9d5ff;
    }}
    .wrap {{
      max-width: 1380px;
      margin: 0 auto;
      padding: 1.5rem 1.25rem 4rem;
    }}
    header.hero {{
      border: 1px solid var(--border-hi);
      border-radius: 16px;
      background: radial-gradient(circle at 88% 12%, rgba(168, 85, 247, 0.22), transparent 44%),
                  radial-gradient(circle at 12% 90%, rgba(0, 229, 255, 0.12), transparent 42%),
                  var(--surface);
      padding: 1.75rem 1.85rem;
      margin-bottom: 1.5rem;
    }}
    .hero-top {{
      display: flex;
      flex-wrap: wrap;
      align-items: center;
      justify-content: space-between;
      gap: 1rem;
    }}
    .brand {{
      display: flex;
      align-items: center;
      gap: 0.9rem;
    }}
    .brand-logo {{ width: 46px; height: 46px; border-radius: 10px; }}
    .brand-dot {{
      width: 36px; height: 36px; border-radius: 10px;
      background: linear-gradient(135deg, var(--violet), var(--cyan));
      box-shadow: 0 0 24px rgba(168, 85, 247, 0.65);
    }}
    h1 {{
      margin: 0;
      font-size: clamp(1.35rem, 2.5vw, 2.05rem);
      letter-spacing: -0.02em;
    }}
    .subtitle {{
      margin: 0.25rem 0 0;
      color: var(--muted);
      font-size: 0.95rem;
      max-width: 78ch;
    }}
    .hero-links {{
      display: flex;
      flex-wrap: wrap;
      gap: 0.55rem;
    }}
    .btn-link {{
      display: inline-flex;
      align-items: center;
      gap: 0.4rem;
      padding: 0.48rem 0.85rem;
      border-radius: 9px;
      border: 1px solid var(--border-hi);
      background: #0d0c15;
      color: var(--text);
      font-size: 0.84rem;
      font-weight: 600;
      transition: border-color 0.15s, box-shadow 0.15s;
    }}
    .btn-link:hover {{
      text-decoration: none;
      border-color: var(--violet);
      box-shadow: 0 0 14px rgba(168, 85, 247, 0.35);
    }}
    .telemetry-grid {{
      display: grid;
      grid-template-columns: repeat(auto-fit, minmax(150px, 1fr));
      gap: 0.75rem;
      margin-top: 1.35rem;
    }}
    .stat-card {{
      background: #050509;
      border: 1px solid var(--border);
      border-radius: 12px;
      padding: 0.85rem 0.95rem;
    }}
    .stat-label {{
      font-size: 0.73rem;
      text-transform: uppercase;
      letter-spacing: 0.08em;
      color: var(--muted);
      font-family: var(--mono);
    }}
    .stat-val {{
      margin-top: 0.25rem;
      font-size: 1.45rem;
      font-weight: 700;
      font-family: var(--mono);
    }}
    .stat-sub {{
      font-size: 0.76rem;
      color: var(--muted);
      margin-top: 0.12rem;
      font-family: var(--mono);
    }}
    section.panel {{
      border: 1px solid var(--border);
      border-radius: 14px;
      background: var(--surface);
      padding: 1.35rem 1.45rem;
      margin-bottom: 1.4rem;
    }}
    .panel-head {{
      display: flex;
      flex-wrap: wrap;
      align-items: center;
      justify-content: space-between;
      gap: 0.75rem;
      margin-bottom: 1rem;
    }}
    .panel-head h2 {{
      margin: 0;
      font-size: 1.15rem;
      letter-spacing: -0.01em;
    }}
    .pill-row {{
      display: flex;
      flex-wrap: wrap;
      gap: 0.45rem;
      align-items: center;
    }}
    .pill {{
      border: 1px solid var(--border);
      background: #090910;
      color: var(--muted);
      border-radius: 999px;
      padding: 0.34rem 0.75rem;
      font-size: 0.8rem;
      font-family: var(--mono);
      cursor: pointer;
      transition: all 0.15s;
    }}
    .pill:hover {{ border-color: var(--violet); color: var(--text); }}
    .pill.active {{
      background: rgba(168, 85, 247, 0.2);
      border-color: var(--violet);
      color: #fff;
      box-shadow: 0 0 12px rgba(168, 85, 247, 0.32);
    }}
    .search-input {{
      width: min(360px, 100%);
      background: #040408;
      border: 1px solid var(--border-hi);
      border-radius: 10px;
      color: var(--text);
      padding: 0.5rem 0.8rem;
      font-size: 0.88rem;
      font-family: var(--mono);
    }}
    .search-input:focus {{ outline: none; border-color: var(--cyan); }}
    .dashboard-split {{
      display: grid;
      grid-template-columns: 1.35fr 1fr;
      gap: 1.1rem;
    }}
    @media (max-width: 960px) {{
      .dashboard-split {{ grid-template-columns: 1fr; }}
    }}
    .chart-box {{
      background: #030307;
      border: 1px solid var(--border);
      border-radius: 12px;
      padding: 1rem;
      overflow-x: auto;
    }}
    .grade-bars {{
      display: flex;
      flex-direction: column;
      gap: 0.6rem;
    }}
    .grade-row {{
      display: grid;
      grid-template-columns: 125px 1fr 48px;
      gap: 0.65rem;
      align-items: center;
      font-family: var(--mono);
      font-size: 0.8rem;
    }}
    .bar-track {{
      height: 10px;
      background: #141422;
      border-radius: 999px;
      overflow: hidden;
    }}
    .bar-fill {{
      height: 100%;
      border-radius: 999px;
    }}
    .pillar-grid {{
      display: grid;
      grid-template-columns: repeat(auto-fill, minmax(390px, 1fr));
      gap: 1rem;
    }}
    @media (max-width: 480px) {{
      .pillar-grid {{ grid-template-columns: 1fr; }}
    }}
    .pillar-card {{
      background: #05050a;
      border: 1px solid var(--border);
      border-top: 3px solid var(--violet);
      border-radius: 13px;
      padding: 1.1rem 1.15rem;
      display: flex;
      flex-direction: column;
      gap: 0.75rem;
    }}
    .pillar-card-head {{
      display: flex;
      justify-content: space-between;
      align-items: flex-start;
      gap: 0.7rem;
    }}
    .pillar-id {{
      font-family: var(--mono);
      font-size: 0.78rem;
      font-weight: 700;
      padding: 0.16rem 0.5rem;
      border-radius: 6px;
      border: 1px solid currentColor;
    }}
    .pillar-title {{
      margin: 0.35rem 0 0;
      font-size: 1.02rem;
      line-height: 1.3;
    }}
    .pillar-metrics {{
      display: grid;
      grid-template-columns: repeat(4, 1fr);
      gap: 0.45rem;
      background: #090912;
      border: 1px solid var(--border);
      border-radius: 9px;
      padding: 0.55rem;
      font-family: var(--mono);
      font-size: 0.74rem;
    }}
    .pm-cell b {{
      display: block;
      font-size: 0.9rem;
      color: var(--text);
    }}
    .pm-cell span {{ color: var(--muted); }}
    .section-list {{
      display: flex;
      flex-direction: column;
      gap: 0.55rem;
    }}
    .sec-item {{
      border: 1px solid var(--border);
      border-radius: 9px;
      padding: 0.6rem 0.75rem;
      background: #090910;
    }}
    .sec-item.done {{ border-left: 3px solid var(--emerald); }}
    .sec-item.open {{ border-left: 3px solid var(--cyan); }}
    .sec-item.held {{ border-left: 3px solid var(--crimson); }}
    .sec-head {{
      display: flex;
      justify-content: space-between;
      gap: 0.5rem;
      align-items: baseline;
      font-size: 0.87rem;
      font-weight: 600;
    }}
    .sec-meta {{
      margin-top: 0.3rem;
      font-size: 0.76rem;
      color: var(--muted);
      font-family: var(--mono);
      display: flex;
      flex-wrap: wrap;
      gap: 0.45rem;
    }}
    .sec-done-crit {{
      margin-top: 0.35rem;
      font-size: 0.8rem;
      color: #cbd5e1;
    }}
    .badge {{
      display: inline-block;
      padding: 0.1rem 0.42rem;
      border-radius: 5px;
      font-size: 0.72rem;
      font-family: var(--mono);
      font-weight: 600;
    }}
    .b-done {{ background: rgba(0, 255, 148, 0.14); color: var(--emerald); border: 1px solid rgba(0, 255, 148, 0.35); }}
    .b-open {{ background: rgba(0, 229, 255, 0.14); color: var(--cyan); border: 1px solid rgba(0, 229, 255, 0.35); }}
    .b-held {{ background: rgba(255, 42, 109, 0.14); color: var(--crimson); border: 1px solid rgba(255, 42, 109, 0.35); }}
    .b-goal {{ background: rgba(255, 184, 0, 0.16); color: var(--gold); border: 1px solid rgba(255, 184, 0, 0.4); }}
    .b-prereq {{ background: rgba(168, 85, 247, 0.12); color: #d8b4fe; border: 1px solid rgba(168, 85, 247, 0.32); }}
    table.cone-table {{
      width: 100%;
      border-collapse: collapse;
      font-size: 0.84rem;
    }}
    table.cone-table th, table.cone-table td {{
      text-align: left;
      padding: 0.58rem 0.65rem;
      border-bottom: 1px solid var(--border);
      vertical-align: top;
    }}
    table.cone-table th {{
      font-family: var(--mono);
      font-size: 0.74rem;
      text-transform: uppercase;
      color: var(--muted);
      background: #05050a;
    }}
    details.prog-details {{
      border-top: 1px solid var(--border);
      padding-top: 0.55rem;
      font-size: 0.8rem;
      color: var(--muted);
    }}
    details.prog-details summary {{
      cursor: pointer;
      font-family: var(--mono);
      color: #d8b4fe;
    }}
    details.prog-details ul {{
      margin: 0.45rem 0 0 1.1rem;
      padding: 0;
    }}
    details.prog-details li {{ margin-bottom: 0.35rem; }}
    .dag-hint {{
      font-size: 0.8rem;
      color: var(--muted);
      font-family: var(--mono);
      margin-bottom: 0.6rem;
    }}
    footer {{
      text-align: center;
      color: var(--muted);
      font-size: 0.82rem;
      font-family: var(--mono);
      margin-top: 2rem;
      padding-top: 1rem;
      border-top: 1px solid var(--border);
    }}
  </style>
</head>
<body>
  <div class="wrap">
    <header class="hero">
      <div class="hero-top">
        <div class="brand">
          {logo_img}
          <div>
            <h1>PhysProof · 9-Pillar Tau Ceti Blueprint &amp; Goal-Cone Portal</h1>
            <p class="subtitle">Out-of-band dependency cones, on-disk Lean 4 metrics, graded headline breakdowns, and single-session /goal + Colab CU burn-down — zero compile-time harness interference.</p>
          </div>
        </div>
        <div class="hero-links">
          <a class="btn-link" href="{REPO_URL}">GitHub Repo</a>
          <a class="btn-link" href="{PROJECT_URL}">Project #3 Board</a>
          <a class="btn-link" href="{OBSERVATORY_URL}">Live Observatory</a>
          <a class="btn-link" href="data.json">Raw data.json</a>
        </div>
      </div>
      <div id="telemetry-grid" class="telemetry-grid"></div>
    </header>

    <section class="panel">
      <div class="panel-head">
        <h2>Session &amp; Colab CU Burn-Down Dashboard</h2>
        <div id="diag-pill" class="pill-row"></div>
      </div>
      <div class="dashboard-split">
        <div class="chart-box">
          <div style="font-family: var(--mono); font-size: 0.78rem; color: var(--muted); margin-bottom: 0.6rem;">REMAINING SESSIONS &amp; COLAB CU BUDGET BY GUT-PCI PILLAR</div>
          <div id="burndown-svg"></div>
        </div>
        <div class="chart-box">
          <div style="font-family: var(--mono); font-size: 0.78rem; color: var(--muted); margin-bottom: 0.7rem;">GRADED HEADLINE SCOPE LEDGER (<span id="ledger-count"></span> HEADLINES)</div>
          <div id="grade-bars" class="grade-bars"></div>
        </div>
      </div>
    </section>

    <section class="panel">
      <div class="panel-head">
        <h2>North-Star Goal Cones (Topological Backward Closure)</h2>
        <div id="goal-tabs" class="pill-row"></div>
      </div>
      <div id="goal-summary" style="margin-bottom: 0.9rem;"></div>
      <div style="overflow-x: auto;">
        <table class="cone-table">
          <thead>
            <tr>
              <th>#</th>
              <th>Key</th>
              <th>Status</th>
              <th>Role</th>
              <th>Pillar</th>
              <th>Sessions</th>
              <th>CU</th>
              <th>Needs</th>
              <th>Single-Session /goal Target</th>
            </tr>
          </thead>
          <tbody id="goal-tbody"></tbody>
        </table>
      </div>
    </section>

    <section class="panel">
      <div class="panel-head">
        <h2>Cross-Pillar Dependency DAG</h2>
        <div id="dag-selected" class="dag-hint">Click any node to highlight prerequisites (cyan) and dependents (gold).</div>
      </div>
      <div class="chart-box" id="dag-box"></div>
    </section>

    <section class="panel">
      <div class="panel-head">
        <h2>9 Canonical GUT-PCI Pillar Blueprints</h2>
        <input id="search-box" class="search-input" type="search" placeholder="Filter pillars, PP-XXXX, SOC-XXXX, facades..." aria-label="Filter blueprint" />
      </div>
      <div id="pillar-filters" class="pill-row" style="margin-bottom: 1rem;"></div>
      <div id="pillar-grid" class="pillar-grid"></div>
    </section>

    <footer>
      <span id="footer-meta"></span> · Static OLED Blueprint · Zero External CDNs · CC0-1.0
    </footer>
  </div>

  <script id="blueprint-data" type="application/json">{safe_json}</script>
  <script>
    (function () {{
      const DATA = JSON.parse(document.getElementById("blueprint-data").textContent);
      const ns = "http://www.w3.org/2000/svg";

      function el(tag, attrs, text) {{
        const node = document.createElement(tag);
        if (attrs) {{
          for (const [k, v] of Object.entries(attrs)) {{
            if (k === "className") node.className = v;
            else node.setAttribute(k, v);
          }}
        }}
        if (text !== undefined && text !== null) node.textContent = String(text);
        return node;
      }}

      function svgEl(tag, attrs, text) {{
        const node = document.createElementNS(ns, tag);
        if (attrs) {{
          for (const [k, v] of Object.entries(attrs)) node.setAttribute(k, String(v));
        }}
        if (text !== undefined && text !== null) node.textContent = String(text);
        return node;
      }}

      function fmtNum(n) {{ return Number(n || 0).toLocaleString("en-US"); }}
      function fmtCU(n) {{ return Number.isInteger(n) ? String(n) : Number(n).toFixed(1); }}

      // 1. Telemetry ribbon
      const tGrid = document.getElementById("telemetry-grid");
      const t = DATA.totals;
      const cards = [
        ["Pinned Commit", DATA.pinned_sha, "zero .lean edits", "#A855F7"],
        ["Lean 4 Files", fmtNum(t.files), fmtNum(t.loc) + " LOC", "#00E5FF"],
        ["Theorems / Lemmas", fmtNum(t.theorems), t.axioms + " axioms · " + t.sorrys + " sorrys", "#00FF94"],
        ["Graded Headlines", fmtNum(t.headlines), fmtNum(t.tags) + " PP-XXXX tags", "#FFB800"],
        ["Open /goal Slices", String(t.est_sessions), t.sections_done + " shipped · " + t.sections_open + " open", "#FF5E1A"],
        ["Colab CU Budget", fmtCU(t.est_cu) + " CU", "across 9 pillars", "#38BDF8"]
      ];
      cards.forEach(([label, val, sub, color]) => {{
        const c = el("div", {{ className: "stat-card" }});
        c.appendChild(el("div", {{ className: "stat-label" }}, label));
        c.appendChild(el("div", {{ className: "stat-val", style: "color:" + color }}, val));
        c.appendChild(el("div", {{ className: "stat-sub" }}, sub));
        tGrid.appendChild(c);
      }});

      // Diagnostics pill
      const dPill = document.getElementById("diag-pill");
      const okDiag = DATA.diagnostics.blocking_errors === 0;
      dPill.appendChild(el("span", {{ className: "badge " + (okDiag ? "b-done" : "b-held") }},
        "DIAGNOSTICS: " + DATA.diagnostics.status + " (" + DATA.diagnostics.blocking_errors + " errors)"));
      dPill.appendChild(el("span", {{ className: "badge b-prereq" }},
        DATA.diagnostics.goal_count + " North-Star Cones"));

      // 2. Burn-down SVG chart
      const burnHost = document.getElementById("burndown-svg");
      const maxCU = Math.max(1, ...DATA.pillars.map(p => p.est_cu));
      const rowH = 29;
      const svgH = DATA.pillars.length * rowH + 22;
      const svgW = 640;
      const bSvg = svgEl("svg", {{ viewBox: "0 0 " + svgW + " " + svgH, width: "100%", height: svgH }});
      DATA.pillars.forEach((p, idx) => {{
        const y = idx * rowH + 8;
        bSvg.appendChild(svgEl("text", {{
          x: 4, y: y + 14, fill: p.color, "font-family": "monospace", "font-size": 12, "font-weight": 700
        }}, p.id + " " + p.pillar));
        const trackX = 205;
        const trackW = 290;
        bSvg.appendChild(svgEl("rect", {{
          x: trackX, y: y + 3, width: trackW, height: 14, rx: 4, fill: "#131320"
        }}));
        const fillW = Math.max(6, Math.round((p.est_cu / maxCU) * trackW));
        bSvg.appendChild(svgEl("rect", {{
          x: trackX, y: y + 3, width: fillW, height: 14, rx: 4, fill: p.color, "fill-opacity": 0.85
        }}));
        bSvg.appendChild(svgEl("text", {{
          x: trackX + trackW + 10, y: y + 14, fill: "#e5e7eb", "font-family": "monospace", "font-size": 11
        }}, p.est_sessions + "s · " + fmtCU(p.est_cu) + " CU (" + p.status.files + "f)"));
      }});
      burnHost.appendChild(bSvg);

      // 3. Grade bars
      const gHost = document.getElementById("grade-bars");
      const gradeSpec = [
        ["whole", "#00FF94"],
        ["clauses", "#00E5FF"],
        ["special_case", "#FFB800"],
        ["conditional_on", "#A855F7"],
        ["toy_model", "#FF2A6D"],
        ["more_general", "#94A3B8"],
        ["statement_only", "#64748B"],
        ["refutes", "#F97316"]
      ].filter(([g]) => DATA.grade_totals[g]);
      const totalH = Math.max(1, t.headlines);
      document.getElementById("ledger-count").textContent = String(t.headlines);
      gradeSpec.forEach(([g, color]) => {{
        const cnt = DATA.grade_totals[g] || 0;
        const row = el("div", {{ className: "grade-row" }});
        row.appendChild(el("span", {{ style: "color:" + color }}, g));
        const track = el("div", {{ className: "bar-track" }});
        track.appendChild(el("div", {{
          className: "bar-fill",
          style: "width:" + Math.round((cnt / totalH) * 100) + "%;background:" + color
        }}));
        row.appendChild(track);
        row.appendChild(el("span", {{ style: "text-align:right;color:#e5e7eb" }}, String(cnt)));
        gHost.appendChild(row);
      }});

      // 4. Goal Cone Viewer
      let activeGoalIdx = 0;
      const goalTabs = document.getElementById("goal-tabs");
      const goalSummary = document.getElementById("goal-summary");
      const goalTbody = document.getElementById("goal-tbody");

      function renderGoalCone() {{
        goalTabs.textContent = "";
        DATA.goals.forEach((g, idx) => {{
          const btn = el("button", {{
            className: "pill" + (idx === activeGoalIdx ? " active" : ""),
            type: "button"
          }}, g.id + " (" + g.remaining_sessions + "s / " + fmtCU(g.remaining_cu) + " CU)");
          btn.addEventListener("click", () => {{ activeGoalIdx = idx; renderGoalCone(); }});
          goalTabs.appendChild(btn);
        }});

        const g = DATA.goals[activeGoalIdx];
        goalSummary.textContent = "";
        const sumWrap = el("div", {{ style: "display:flex;flex-wrap:wrap;justify-content:space-between;gap:0.8rem;align-items:center;" }});
        const left = el("div");
        left.appendChild(el("div", {{ style: "font-weight:700;font-size:1.02rem;" }}, g.title));
        left.appendChild(el("div", {{ style: "color:var(--muted);font-size:0.86rem;margin-top:0.2rem;max-width:84ch;" }}, g.description));
        sumWrap.appendChild(left);

        const right = el("div", {{ className: "pill-row" }});
        right.appendChild(el("span", {{ className: "badge b-done" }}, g.done_count + " shipped"));
        right.appendChild(el("span", {{ className: "badge b-open" }}, g.open_count + " open"));
        right.appendChild(el("span", {{ className: "badge b-goal" }}, g.remaining_sessions + " sessions · " + fmtCU(g.remaining_cu) + " CU"));
        g.github_issues.forEach(iss => {{
          const [repoShort, num] = iss.split("#");
          const a = el("a", {{
            className: "badge b-prereq",
            href: "https://github.com/mischa-thisness/" + repoShort + "/issues/" + num
          }}, iss);
          right.appendChild(a);
        }});
        sumWrap.appendChild(right);
        goalSummary.appendChild(sumWrap);

        goalTbody.textContent = "";
        g.items.forEach((item, i) => {{
          const tr = el("tr");
          tr.appendChild(el("td", {{ style: "font-family:var(--mono);color:var(--muted)" }}, String(i + 1)));
          tr.appendChild(el("td", null)).appendChild(el("code", null, item.key));
          const stBadge = item.status === "done" ? "b-done" : (item.status === "held" ? "b-held" : "b-open");
          const stLbl = item.status === "done" ? "[x] done" : (item.status === "held" ? "[~] held" : "[ ] open");
          tr.appendChild(el("td")).appendChild(el("span", {{ className: "badge " + stBadge }}, stLbl));
          tr.appendChild(el("td")).appendChild(el("span", {{ className: "badge " + (item.is_target ? "b-goal" : "b-prereq") }}, item.is_target ? "Goal" : "Prereq"));
          tr.appendChild(el("td", {{ style: "font-family:var(--mono);font-size:0.78rem;" }}, item.pillar_slug));
          tr.appendChild(el("td", {{ style: "font-family:var(--mono)" }}, String(item.est_sessions)));
          tr.appendChild(el("td", {{ style: "font-family:var(--mono)" }}, fmtCU(item.est_cu)));
          tr.appendChild(el("td", {{ style: "font-family:var(--mono);font-size:0.78rem;color:var(--muted)" }}, item.needs.length ? item.needs.join(", ") : "—"));
          const titleTd = el("td");
          titleTd.appendChild(el("a", {{ href: DATA.repo_url + "/blob/main/" + item.readme_relpath }}, item.title));
          tr.appendChild(titleTd);
          goalTbody.appendChild(tr);
        }});
      }}
      renderGoalCone();

      // 5. Interactive Cross-Pillar SVG DAG
      const dagBox = document.getElementById("dag-box");
      const dagHint = document.getElementById("dag-selected");
      const byPillarIdx = {{}};
      DATA.pillars.forEach((p, idx) => {{ byPillarIdx[p.id] = idx; }});
      const maxCols = Math.max(...DATA.pillars.map(p => p.sections.length));
      const dagW = Math.max(820, maxCols * 185 + 160);
      const dagH = DATA.pillars.length * 52 + 30;
      const dagSvg = svgEl("svg", {{ viewBox: "0 0 " + dagW + " " + dagH, width: "100%", height: dagH }});
      const posMap = {{}};
      DATA.pillars.forEach((p, r) => {{
        const y = r * 52 + 28;
        dagSvg.appendChild(svgEl("text", {{
          x: 8, y: y + 4, fill: p.color, "font-family": "monospace", "font-size": 11, "font-weight": 700
        }}, p.id));
        p.sections.forEach((s, c) => {{
          posMap[s.key] = {{ x: 64 + c * 185, y: y, sec: s, color: p.color }};
        }});
      }});
      const edgeEls = [];
      DATA.sections.forEach(s => {{
        const to = posMap[s.key];
        if (!to) return;
        s.needs.forEach(dep => {{
          const fr = posMap[dep];
          if (!fr) return;
          const path = svgEl("path", {{
            d: "M " + (fr.x + 122) + " " + fr.y + " C " + (fr.x + 152) + " " + fr.y + ", " + (to.x - 30) + " " + to.y + ", " + to.x + " " + to.y,
            fill: "none",
            stroke: "#2b2b42",
            "stroke-width": 1.4
          }});
          edgeEls.push({{ el: path, from: dep, to: s.key }});
          dagSvg.appendChild(path);
        }});
      }});
      const nodeEls = {{}};
      Object.entries(posMap).forEach(([key, info]) => {{
        const g = svgEl("g", {{ style: "cursor:pointer" }});
        const rect = svgEl("rect", {{
          x: info.x, y: info.y - 14, width: 122, height: 28, rx: 7,
          fill: info.sec.status === "done" ? "#081b14" : "#0b0b18",
          stroke: info.sec.status === "done" ? "#00FF94" : info.color,
          "stroke-width": 1.3
        }});
        const lbl = svgEl("text", {{
          x: info.x + 8, y: info.y + 4, fill: "#f4f4f8", "font-family": "monospace", "font-size": 11
        }}, key + " " + (info.sec.status === "done" ? "[x]" : "[" + info.sec.est_sessions + "s]"));
        g.appendChild(rect);
        g.appendChild(lbl);
        g.addEventListener("click", () => highlightNode(key));
        dagSvg.appendChild(g);
        nodeEls[key] = rect;
      }});
      dagBox.appendChild(dagSvg);

      function highlightNode(key) {{
        const prereqs = new Set();
        const deps = new Set();
        const stack = [key];
        while (stack.length) {{
          const cur = stack.pop();
          const s = posMap[cur]?.sec;
          if (!s) continue;
          s.needs.forEach(n => {{ if (!prereqs.has(n)) {{ prereqs.add(n); stack.push(n); }} }});
        }}
        DATA.sections.forEach(s => {{ if (s.needs.includes(key)) deps.add(s.key); }});
        Object.entries(nodeEls).forEach(([k, r]) => {{
          if (k === key) {{ r.setAttribute("stroke", "#FFFFFF"); r.setAttribute("stroke-width", "2.4"); }}
          else if (prereqs.has(k)) {{ r.setAttribute("stroke", "#00E5FF"); r.setAttribute("stroke-width", "2.1"); }}
          else if (deps.has(k)) {{ r.setAttribute("stroke", "#FFB800"); r.setAttribute("stroke-width", "2.1"); }}
          else {{ r.setAttribute("stroke", posMap[k].sec.status === "done" ? "#00FF94" : posMap[k].color); r.setAttribute("stroke-width", "1.1"); }}
        }});
        edgeEls.forEach(e => {{
          if (e.to === key || (prereqs.has(e.to) && prereqs.has(e.from))) {{
            e.el.setAttribute("stroke", "#00E5FF"); e.el.setAttribute("stroke-width", "2.2");
          }} else if (e.from === key) {{
            e.el.setAttribute("stroke", "#FFB800"); e.el.setAttribute("stroke-width", "2.2");
          }} else {{
            e.el.setAttribute("stroke", "#242438"); e.el.setAttribute("stroke-width", "1.1");
          }}
        }});
        const sec = posMap[key]?.sec;
        dagHint.textContent = key + ": " + (sec ? sec.title : "") + " · prereqs=[" + Array.from(prereqs).join(", ") + "] · unlocks=[" + Array.from(deps).join(", ") + "]";
      }}

      // 6. Filterable 9-Pillar Blueprint Grid
      let selectedPillar = "ALL";
      let statusFilter = "ALL";
      let searchQuery = "";
      const pFilters = document.getElementById("pillar-filters");
      const pGrid = document.getElementById("pillar-grid");
      const searchBox = document.getElementById("search-box");

      function renderFilters() {{
        pFilters.textContent = "";
        const addBtn = (label, isActive, onClick) => {{
          const b = el("button", {{ className: "pill" + (isActive ? " active" : ""), type: "button" }}, label);
          b.addEventListener("click", onClick);
          pFilters.appendChild(b);
        }};
        addBtn("All 9 Pillars", selectedPillar === "ALL", () => {{ selectedPillar = "ALL"; renderFilters(); renderPillars(); }});
        DATA.pillars.forEach(p => {{
          addBtn(p.id + " · " + p.pillar, selectedPillar === p.id, () => {{ selectedPillar = p.id; renderFilters(); renderPillars(); }});
        }});
        addBtn("Open Only", statusFilter === "OPEN", () => {{ statusFilter = statusFilter === "OPEN" ? "ALL" : "OPEN"; renderFilters(); renderPillars(); }});
        addBtn("Shipped Only", statusFilter === "DONE", () => {{ statusFilter = statusFilter === "DONE" ? "ALL" : "DONE"; renderFilters(); renderPillars(); }});
      }}

      function renderPillars() {{
        pGrid.textContent = "";
        const q = searchQuery.trim().toLowerCase();
        DATA.pillars.forEach(p => {{
          if (selectedPillar !== "ALL" && p.id !== selectedPillar) return;
          const hay = JSON.stringify(p).toLowerCase();
          if (q && !hay.includes(q)) return;

          const visibleSecs = p.sections.filter(s => {{
            if (statusFilter === "OPEN" && s.status === "done") return false;
            if (statusFilter === "DONE" && s.status !== "done") return false;
            return true;
          }});

          const card = el("article", {{ className: "pillar-card", style: "border-top-color:" + p.color }});
          const head = el("div", {{ className: "pillar-card-head" }});
          const left = el("div");
          left.appendChild(el("span", {{ className: "pillar-id", style: "color:" + p.color }}, p.github_project_pillar));
          left.appendChild(el("h3", {{ className: "pillar-title" }}, p.title));
          head.appendChild(left);
          head.appendChild(el("span", {{ className: "badge b-goal" }}, p.est_sessions + "s · " + fmtCU(p.est_cu) + " CU"));
          card.appendChild(head);

          const m = el("div", {{ className: "pillar-metrics" }});
          [
            [fmtNum(p.status.files), "files"],
            [fmtNum(p.status.theorems), "theorems"],
            [p.status.axioms + "/" + p.status.sorrys, "ax/sorry"],
            [p.status.headlines + "/" + p.status.tags, "hd/tags"]
          ].forEach(([v, k]) => {{
            const cell = el("div", {{ className: "pm-cell" }});
            cell.appendChild(el("b", null, v));
            cell.appendChild(el("span", null, k));
            m.appendChild(cell);
          }});
          card.appendChild(m);

          const facRow = el("div", {{ style: "font-size:0.76rem;color:var(--muted);font-family:var(--mono);" }},
            "arXiv: " + p.arxiv_classes.join(", ") + " · " + fmtNum(p.status.loc) + " LOC");
          card.appendChild(facRow);

          const sList = el("div", {{ className: "section-list" }});
          visibleSecs.forEach(s => {{
            const item = el("div", {{ className: "sec-item " + s.status }});
            const sh = el("div", {{ className: "sec-head" }});
            sh.appendChild(el("span", null, s.key + " · " + s.title));
            const stB = s.status === "done" ? "b-done" : (s.status === "held" ? "b-held" : "b-open");
            sh.appendChild(el("span", {{ className: "badge " + stB }},
              s.status === "done" ? "[x]" : (s.est_sessions + "s / " + fmtCU(s.est_cu) + " CU")));
            item.appendChild(sh);
            const sm = el("div", {{ className: "sec-meta" }});
            sm.appendChild(el("span", null, "needs: " + (s.needs.length ? s.needs.join(", ") : "none")));
            if (s.tags.length) sm.appendChild(el("span", null, "tags: " + s.tags.slice(0, 6).join(", ") + (s.tags.length > 6 ? " +" + (s.tags.length - 6) : "")));
            item.appendChild(sm);
            if (s.done_criteria) item.appendChild(el("div", {{ className: "sec-done-crit" }}, s.done_criteria));
            sList.appendChild(item);
          }});
          card.appendChild(sList);

          if (p.progress.length) {{
            const det = el("details", {{ className: "prog-details" }});
            det.appendChild(el("summary", null, "Progress Log (" + p.progress.length + " milestones)"));
            const ul = el("ul");
            p.progress.forEach(line => ul.appendChild(el("li", null, line)));
            det.appendChild(ul);
            card.appendChild(det);
          }}

          const linkRow = el("div", {{ style: "display:flex;gap:0.8rem;font-size:0.78rem;font-family:var(--mono);margin-top:auto;" }});
          ["README.md", "STATUS.md", "PROGRESS.md", "metadata.toml"].forEach(fn => {{
            linkRow.appendChild(el("a", {{ href: DATA.repo_url + "/blob/main/roadmaps/" + p.directory + "/" + fn }}, fn));
          }});
          card.appendChild(linkRow);
          pGrid.appendChild(card);
        }});
      }}

      searchBox.addEventListener("input", e => {{ searchQuery = e.target.value; renderPillars(); }});
      renderFilters();
      renderPillars();

      document.getElementById("footer-meta").textContent =
        "PhysProof @ " + DATA.pinned_sha + " · " + fmtNum(t.files) + " modules · " + t.est_sessions + " open /goal slices · " + fmtCU(t.est_cu) + " Colab CU";
    }})();
  </script>
</body>
</html>
"""

def build_site(repo_root: Path, out_dir: Path) -> Dict[str, Any]:
    data = collect_portal_data(repo_root)
    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / ".nojekyll").write_text("", encoding="utf-8")

    has_logo = False
    assets_src = repo_root / "docs" / "assets"
    if assets_src.is_dir():
        assets_dst = out_dir / "assets"
        assets_dst.mkdir(parents=True, exist_ok=True)
        for fn in ("logo.svg", "icon.png"):
            fp = assets_src / fn
            if fp.is_file():
                shutil.copy2(fp, assets_dst / fn)
                if fn == "logo.svg":
                    has_logo = True

    (out_dir / "data.json").write_text(
        json.dumps(data, indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8",
        newline="\n",
    )
    (out_dir / "index.html").write_text(
        render_index_html(data, has_logo=has_logo),
        encoding="utf-8",
        newline="\n",
    )
    return data

def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Build static OLED PhysProof 9-Pillar Tau Ceti Blueprint & Goal-Cone Portal."
    )
    parser.add_argument("--repo", type=Path, default=DEFAULT_REPO_ROOT, help="PhysProof repo root")
    parser.add_argument("--out", type=Path, default=Path("_site"), help="Output directory")
    args = parser.parse_args(argv)

    repo_root = args.repo.resolve()
    out_dir = args.out.resolve()
    data = build_site(repo_root, out_dir)
    print(
        f"Built PhysProof Blueprint Portal -> {out_dir} "
        f"({len(data['pillars'])} pillars, {len(data['goals'])} goal cones, "
        f"{data['totals']['files']} files @ {data['pinned_sha']}, "
        f"index.html={ (out_dir / 'index.html').stat().st_size:,} B, "
        f"data.json={ (out_dir / 'data.json').stat().st_size:,} B)."
    )
    return 0

if __name__ == "__main__":
    sys.exit(main())
