#!/usr/bin/env python3
"""Compute topological backward dependency cones for every goals/*.toml manifest.

Generates deterministic ``goals/<NAME>-items.md`` checklists and ``goals/DIAGNOSTICS.md``,
checking for unresolved references, dependency cycles, and held items in active cones.
"""
from __future__ import annotations

import argparse
import heapq
import sys
import tomllib
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Optional, Set, Tuple

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from section_fingerprints import (  # noqa: E402
    DEFAULT_REPO_ROOT,
    RoadmapSection,
    build_section_index,
    load_all_sections,
)


@dataclass(frozen=True)
class GoalSpec:
    name: str
    id: str
    title: str
    description: str
    github_issues: Tuple[str, ...]
    targets: Tuple[str, ...]
    path: Path


@dataclass
class GoalConeResult:
    spec: GoalSpec
    ordered_sections: List[RoadmapSection]
    unresolved_targets: List[str]
    unresolved_needs: List[Tuple[str, str]]
    cycles: List[Tuple[str, ...]]
    held_in_cone: List[RoadmapSection]
    done_count: int
    open_count: int
    held_count: int
    remaining_sessions: int
    remaining_cu: float


def _fmt_cu(val: float) -> str:
    return f"{int(val)}" if float(val).is_integer() else f"{val:.1f}"


def _section_sort_key(sec: RoadmapSection) -> Tuple[int, str, int]:
    num_part = int(sec.pillar_id[1:]) if sec.pillar_id[1:].isdigit() else 999
    return (num_part, sec.pillar_id, sec.number)


def load_goal_specs(repo_root: Path) -> List[GoalSpec]:
    goals_dir = repo_root / "goals"
    if not goals_dir.is_dir():
        return []
    specs: List[GoalSpec] = []
    for toml_path in sorted(goals_dir.glob("*.toml")):
        raw = tomllib.loads(toml_path.read_text(encoding="utf-8"))
        specs.append(
            GoalSpec(
                name=toml_path.stem,
                id=str(raw.get("id", toml_path.stem)),
                title=str(raw.get("title", toml_path.stem)),
                description=str(raw.get("description", "")).strip(),
                github_issues=tuple(str(x) for x in raw.get("github_issues", [])),
                targets=tuple(str(x) for x in raw.get("targets", [])),
                path=toml_path,
            )
        )
    return specs


def compute_goal_cone(
    spec: GoalSpec,
    sec_index: Dict[str, RoadmapSection],
) -> GoalConeResult:
    unresolved_targets: List[str] = []
    unresolved_needs: List[Tuple[str, str]] = []
    cone_keys: Set[str] = set()
    queue: List[str] = []

    for tgt in spec.targets:
        sec = sec_index.get(tgt)
        if sec is None:
            unresolved_targets.append(tgt)
            continue
        if sec.key not in cone_keys:
            cone_keys.add(sec.key)
            queue.append(sec.key)

    # Backward BFS over *Needs:* edges
    idx = 0
    while idx < len(queue):
        cur_key = queue[idx]
        idx += 1
        cur = sec_index[cur_key]
        for dep_ref in cur.needs:
            dep = sec_index.get(dep_ref)
            if dep is None:
                pair = (cur.key, dep_ref)
                if pair not in unresolved_needs:
                    unresolved_needs.append(pair)
                continue
            if dep.key not in cone_keys:
                cone_keys.add(dep.key)
                queue.append(dep.key)

    # Topological sort (prereq -> dependent) using deterministic Kahn's algorithm
    cone_secs: Dict[str, RoadmapSection] = {k: sec_index[k] for k in cone_keys}
    indeg: Dict[str, int] = {k: 0 for k in cone_secs}
    dependents: Dict[str, List[str]] = {k: [] for k in cone_secs}

    for k, sec in cone_secs.items():
        seen_deps: Set[str] = set()
        for dep_ref in sec.needs:
            dep = sec_index.get(dep_ref)
            if dep is not None and dep.key in cone_secs and dep.key not in seen_deps:
                seen_deps.add(dep.key)
                dependents[dep.key].append(k)
                indeg[k] += 1

    heap: List[Tuple[int, str, int, str]] = []
    for k, d in indeg.items():
        if d == 0:
            sk = _section_sort_key(cone_secs[k])
            heapq.heappush(heap, (sk[0], sk[1], sk[2], k))

    ordered: List[RoadmapSection] = []
    while heap:
        _, _, _, cur_key = heapq.heappop(heap)
        ordered.append(cone_secs[cur_key])
        for nxt in dependents[cur_key]:
            indeg[nxt] -= 1
            if indeg[nxt] == 0:
                sk = _section_sort_key(cone_secs[nxt])
                heapq.heappush(heap, (sk[0], sk[1], sk[2], nxt))

    cycles: List[Tuple[str, ...]] = []
    if len(ordered) < len(cone_secs):
        remaining = sorted(
            (k for k in cone_secs if indeg[k] > 0),
            key=lambda k: _section_sort_key(cone_secs[k]),
        )
        cycles.append(tuple(remaining))
        for k in remaining:
            ordered.append(cone_secs[k])

    held_in_cone = [s for s in ordered if s.status == "held"]
    done_cnt = sum(1 for s in ordered if s.status == "done")
    open_cnt = sum(1 for s in ordered if s.status == "open")
    held_cnt = len(held_in_cone)
    rem_sess = sum(s.est_sessions for s in ordered if s.status != "done")
    rem_cu = sum(s.est_cu for s in ordered if s.status != "done")

    return GoalConeResult(
        spec=spec,
        ordered_sections=ordered,
        unresolved_targets=sorted(set(unresolved_targets)),
        unresolved_needs=sorted(set(unresolved_needs)),
        cycles=cycles,
        held_in_cone=held_in_cone,
        done_count=done_cnt,
        open_count=open_cnt,
        held_count=held_cnt,
        remaining_sessions=rem_sess,
        remaining_cu=rem_cu,
    )


def render_goal_items_md(res: GoalConeResult) -> str:
    spec = res.spec
    target_set = set(spec.targets)
    lines = [
        f"# Goal Cone: {spec.title} (`{spec.id}`)",
        "",
        "<!-- Auto-generated by .github/scripts/gen_goals.py — do not hand-edit. -->",
        "",
        f"> {spec.description}",
        "",
        f"- **Manifest:** [`goals/{spec.name}.toml`]({spec.name}.toml)",
    ]
    if spec.github_issues:
        issues_str = ", ".join(f"`{i}`" for i in spec.github_issues)
        lines.append(f"- **Tracked Issues:** {issues_str}")
    lines.extend(
        [
            f"- **Cone Size:** `{len(res.ordered_sections)}` items (`{res.done_count}` shipped `[x]`, `{res.open_count}` open `[ ]`, `{res.held_count}` held `[~]`)",
            f"- **Remaining Budget:** **`{res.remaining_sessions}` single-session `/goal` slices** · **`{_fmt_cu(res.remaining_cu)}` Colab CU**",
            "",
            "## Topological Execution Order",
            "",
            "| # | Key | Status | Pillar | Target | Est. Sessions | Colab CU | Needs | Title |",
            "| :---: | :---: | :---: | :--- | :---: | ---: | ---: | :--- | :--- |",
        ]
    )

    for pos, sec in enumerate(res.ordered_sections, start=1):
        badge = {"done": "`[x]`", "open": "`[ ]`", "held": "`[~]`"}[sec.status]
        is_target = "Goal" if (sec.key in target_set or sec.qualified_slug in target_set) else "Prereq"
        needs_str = ", ".join(f"`{n}`" for n in sec.needs) if sec.needs else "—"
        sess = 0 if sec.status == "done" else sec.est_sessions
        cu = 0.0 if sec.status == "done" else sec.est_cu
        link = f"[{sec.title}](../{sec.readme_relpath})"
        lines.append(
            f"| {pos} | `{sec.key}` | {badge} | `{sec.pillar_slug}` | {is_target} | "
            f"{sess} | {_fmt_cu(cu)} | {needs_str} | {link} |"
        )

    lines.append("")
    return "\n".join(lines)


def render_diagnostics_md(
    all_sections: List[RoadmapSection],
    sec_index: Dict[str, RoadmapSection],
    results: List[GoalConeResult],
) -> Tuple[str, int]:
    global_unresolved_needs: List[Tuple[str, str]] = []
    for sec in all_sections:
        for dep in sec.needs:
            if dep not in sec_index:
                global_unresolved_needs.append((sec.key, dep))

    goal_unresolved_targets: List[Tuple[str, str]] = []
    cycles: List[Tuple[str, Tuple[str, ...]]] = []
    held_errors: List[Tuple[str, RoadmapSection]] = []
    covered_open: Set[str] = set()

    for res in results:
        for t in res.unresolved_targets:
            goal_unresolved_targets.append((res.spec.id, t))
        for cyc in res.cycles:
            cycles.append((res.spec.id, cyc))
        for h in res.held_in_cone:
            held_errors.append((res.spec.id, h))
        for sec in res.ordered_sections:
            if sec.status != "done":
                covered_open.add(sec.key)

    orphan_open = [s for s in all_sections if s.status != "done" and s.key not in covered_open]
    error_count = (
        len(global_unresolved_needs)
        + len(goal_unresolved_targets)
        + len(cycles)
        + len(held_errors)
    )

    unique_open = [s for s in all_sections if s.status != "done"]
    unique_sessions = sum(s.est_sessions for s in unique_open)
    unique_cu = sum(s.est_cu for s in unique_open)

    lines = [
        "# Goal-Cone Diagnostics",
        "",
        "<!-- Auto-generated by .github/scripts/gen_goals.py — do not hand-edit. -->",
        "",
        f"- **Status:** `{'PASS' if error_count == 0 else 'FAIL'}` (`{error_count}` blocking errors)",
        f"- **Unresolved `*Needs:*` References:** `{len(global_unresolved_needs)}`",
        f"- **Unresolved Goal Targets:** `{len(goal_unresolved_targets)}`",
        f"- **Dependency Cycles:** `{len(cycles)}`",
        f"- **Held Items Blocking Active Cones:** `{len(held_errors)}`",
        f"- **Orphan Open Sections (outside all goal cones):** `{len(orphan_open)}`",
        f"- **Unique Corpus Remaining Budget:** `{len(unique_open)}` open sections · `{unique_sessions}` sessions · `{_fmt_cu(unique_cu)}` Colab CU",
        "",
        "## Per-Goal Rollup",
        "",
        "| Goal | Cone Items | Shipped `[x]` | Open `[ ]` | Held `[~]` | Remaining Sessions | Remaining Colab CU | Generated Cone |",
        "| :--- | ---: | ---: | ---: | ---: | ---: | ---: | :--- |",
    ]
    for res in results:
        lines.append(
            f"| **`{res.spec.id}`** | {len(res.ordered_sections)} | {res.done_count} | "
            f"{res.open_count} | {res.held_count} | {res.remaining_sessions} | "
            f"{_fmt_cu(res.remaining_cu)} | [`{res.spec.name}-items.md`]({res.spec.name}-items.md) |"
        )

    lines.append("")
    lines.append("## Findings")
    lines.append("")
    if error_count == 0 and not orphan_open:
        lines.append("- None. All goal cones are acyclic, fully resolved, and cover 100% of open roadmap sections.")
    else:
        for src, dep in sorted(set(global_unresolved_needs)):
            lines.append(f"- **[ERROR] Unresolved `*Needs:*`:** `{src}` references missing section `{dep}`.")
        for gid, tgt in sorted(set(goal_unresolved_targets)):
            lines.append(f"- **[ERROR] Unresolved Goal Target:** `{gid}` references missing section `{tgt}`.")
        for gid, cyc in cycles:
            lines.append(f"- **[ERROR] Dependency Cycle:** `{gid}` contains cycle over `{', '.join(cyc)}`.")
        for gid, sec in held_errors:
            reason = sec.held_reason or "unspecified"
            lines.append(f"- **[ERROR] Held Item in Active Cone:** `{gid}` depends on held section `{sec.key}` ({reason}).")
        for sec in orphan_open:
            lines.append(f"- **[WARN] Orphan Open Section:** `{sec.key}` (`{sec.title}`) is not referenced by any `goals/*.toml`.")

    lines.append("")
    return "\n".join(lines), error_count


def run_gen_goals(repo_root: Path, write: bool = False, check: bool = False) -> Tuple[int, List[str]]:
    messages: List[str] = []
    _, all_sections = load_all_sections(repo_root)
    sec_index = build_section_index(all_sections)
    specs = load_goal_specs(repo_root)
    if not specs:
        return 1, ["No goals/*.toml manifests found."]

    results = [compute_goal_cone(spec, sec_index) for spec in specs]
    expected_files: Dict[Path, str] = {}
    for res in results:
        out_path = repo_root / "goals" / f"{res.spec.name}-items.md"
        expected_files[out_path] = render_goal_items_md(res)

    diag_md, error_count = render_diagnostics_md(all_sections, sec_index, results)
    expected_files[repo_root / "goals" / "DIAGNOSTICS.md"] = diag_md

    if write:
        for path, content in expected_files.items():
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content, encoding="utf-8", newline="\n")
            messages.append(f"[WRITE] {path.relative_to(repo_root).as_posix()}")

    drifted: List[str] = []
    if check:
        for path, content in expected_files.items():
            rel = path.relative_to(repo_root).as_posix()
            if not path.is_file():
                drifted.append(f"Missing generated file: {rel}")
            elif path.read_text(encoding="utf-8") != content:
                drifted.append(f"Drifted generated file: {rel} (run gen_goals.py --write)")

    if error_count > 0:
        messages.append(f"[ERROR] DIAGNOSTICS.md reported {error_count} blocking error(s).")
    for d in drifted:
        messages.append(f"[ERROR] {d}")

    if error_count > 0 or drifted:
        return 1, messages
    messages.append(
        f"OK: {len(specs)} goal cones verified (0 unresolved references, 0 cycles, 0 held errors)."
    )
    return 0, messages


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Generate and check Tau Ceti topological goal cones under goals/."
    )
    parser.add_argument("--repo", type=Path, default=DEFAULT_REPO_ROOT, help="PhysProof repo root")
    parser.add_argument("--write", action="store_true", help="Write goals/*-items.md and goals/DIAGNOSTICS.md")
    parser.add_argument("--check", action="store_true", help="Verify generated files match disk and 0 diagnostic errors")
    args = parser.parse_args(argv)

    do_write = args.write
    do_check = args.check or not args.write
    rc, msgs = run_gen_goals(args.repo.resolve(), write=do_write, check=do_check)
    for m in msgs:
        stream = sys.stderr if m.startswith("[ERROR]") else sys.stdout
        print(m, file=stream)
    return rc


if __name__ == "__main__":
    sys.exit(main())
