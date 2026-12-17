#!/usr/bin/env python3
"""Deterministic validator & dry-run syncer aligning roadmaps/ + goals/ + GitHub Project #3.

Validates 1:1 parity between ``roadmaps/P*/metadata.toml`` ``github_project_pillar`` values and
GitHub Project #3's ``Pillar``, ``Est. Sessions``, and ``Colab CU Budget`` custom fields.
Defaults to dry-run (zero GitHub mutations); pass ``--apply`` to execute ``gh project item-edit``
calls explicitly.
"""
from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from gen_goals import compute_goal_cone, load_goal_specs  # noqa: E402
from section_fingerprints import (  # noqa: E402
    DEFAULT_REPO_ROOT,
    PillarMeta,
    build_section_index,
    load_all_sections,
)

DEFAULT_OWNER = "mischa-thisness"
DEFAULT_PROJECT_NUMBER = 3
REQUIRED_FIELDS = ("Pillar", "Est. Sessions", "Colab CU Budget")

# Deterministic keyword rules mapping Project #3 item titles/tracks to canonical Pillar options
PILLAR_RULES: List[Tuple[str, re.Pattern[str]]] = [
    ("P1 · operator-spectral", re.compile(r"\b(operator|spectral|sobolev|coulomb|275|rellich|jentzsch|modular|crossed-product|mathlib)\b", re.I)),
    ("P2 · quantum-info", re.compile(r"\b(quantum.?info|qip|dupuis|renyi|pp-0039|darwinism|diamond.?sdp|lieb.?robinson|qkd|channel)\b", re.I)),
    ("P3 · qft-gauge-geometry", re.compile(r"\b(qft|yang.?mills|wightman|gauge|fiber.?bundle|reeh.?schlieder|v4\.37|tauceti|anomaly|spin\(10\)|e8)\b", re.I)),
    ("P4 · many-body-condensed", re.compile(r"\b(condensed|many.?body|bkt|heisenberg|kms|laughlin|bec|spin.?phase|ising|grid.?subvolume)\b", re.I)),
    ("P5 · classical-pde", re.compile(r"\b(symplectic|crown|ct-bab|neural.?control|duffing|vlasov|navier|boltzmann|ode|noether|pde)\b", re.I)),
    ("P6 · gravity-holography", re.compile(r"\b(gravity|kerr|holograph|happy|cosmology|cyclic|pregeometry|benincasa|cauchy.?horizon)\b", re.I)),
    ("P7 · compute-info-silicon", re.compile(r"\b(silicon|soc|rtl|isa|riscv|rv64|landauer|mac61|pp_ct_mul|cegis|rom|elf|cic_0|tier.?0|cell.?probe|2612\.15100|busy.?beaver|mcy|egglog)\b", re.I)),
    ("P8 · number-theory-zeta", re.compile(r"\b(pi.?lab|382|pipoly|zeta|riemann|borel|stoneham|strogatz|diophantine|number.?theory)\b", re.I)),
    ("P9 · empirical-epistemic", re.compile(r"\b(empirical|omnibus|e4|raw.?data|codata|pdg|cms|leptoquark|c3b|council|revisit|anti-goodhart|pple|engine-attest|dossier|blind.?audit|debt.?burn|class|sbi|llm2cert|shinka)\b", re.I)),
]


def infer_pillar(title: str, repo_name: str = "") -> str:
    hay = f"{title} {repo_name}"
    if re.search(r"\b(gut-pci|9-pillar|grand roadmap|cross-stack|full-stack|upstream tauceti)\b", hay, re.I):
        return "Cross-Pillar"
    for label, pat in PILLAR_RULES:
        if pat.search(hay):
            return label
    return "Cross-Pillar"


def infer_budget(title: str, item_type: str = "") -> Tuple[int, float]:
    t = title.lower()
    if "epic" in item_type.lower() or "multi-session" in t or "6-wave" in t:
        return 3, 8.0
    if "council" in item_type.lower() or "revisit" in t:
        return 1, 0.0
    if "research" in item_type.lower():
        return 1, 0.0
    if any(k in t for k in ("v4.37", "build", "colab", "coulomb", "dupuis", "pp-0039", "class")):
        return 1, 3.0
    return 1, 2.0


def _gh_json(args: List[str]) -> Dict[str, Any]:
    res = subprocess.run(["gh", *args], capture_output=True, text=True, check=True)
    return json.loads(res.stdout)


def validate_project_fields(
    pillars: List[PillarMeta],
    fields_payload: Dict[str, Any],
) -> Tuple[List[str], Dict[str, Any]]:
    errors: List[str] = []
    fields_by_name = {f.get("name"): f for f in fields_payload.get("fields", [])}

    for req in REQUIRED_FIELDS:
        if req not in fields_by_name:
            errors.append(f"Project #3 missing required field '{req}'")

    pillar_field = fields_by_name.get("Pillar")
    expected_options = [p.github_project_pillar for p in pillars] + ["Cross-Pillar"]
    option_ids: Dict[str, str] = {}
    if pillar_field:
        actual_options = [opt.get("name") for opt in pillar_field.get("options", [])]
        for opt in pillar_field.get("options", []):
            option_ids[str(opt.get("name"))] = str(opt.get("id"))
        missing = [o for o in expected_options if o not in actual_options]
        if missing:
            errors.append(f"Project #3 Pillar field missing options: {missing}")

    meta = {
        "fields_by_name": fields_by_name,
        "pillar_option_ids": option_ids,
        "expected_pillar_options": expected_options,
    }
    return errors, meta


def build_sync_plan(
    pillars: List[PillarMeta],
    items_payload: Dict[str, Any],
) -> List[Dict[str, Any]]:
    valid_options = {p.github_project_pillar for p in pillars} | {"Cross-Pillar"}
    plan: List[Dict[str, Any]] = []
    for it in items_payload.get("items", []):
        status = str(it.get("status", ""))
        if status == "Shipped":
            continue
        title = str(it.get("title", ""))
        repo_name = str(it.get("repository", ""))
        item_type = str(it.get("item Type", it.get("item_type", "")))
        cur_pillar = it.get("pillar") or it.get("Pillar") or ""
        cur_sess = it.get("est. Sessions") or it.get("est. sessions") or it.get("Est. Sessions")
        cur_cu = it.get("colab CU Budget") or it.get("colab cu budget") or it.get("Colab CU Budget")

        target_pillar = cur_pillar if cur_pillar in valid_options else infer_pillar(title, repo_name)
        def_sess, def_cu = infer_budget(title, item_type)
        target_sess = cur_sess if cur_sess not in (None, "") else def_sess
        target_cu = cur_cu if cur_cu not in (None, "") else def_cu

        deltas: Dict[str, Any] = {}
        if cur_pillar != target_pillar:
            deltas["Pillar"] = target_pillar
        if cur_sess != target_sess:
            deltas["Est. Sessions"] = target_sess
        if cur_cu != target_cu:
            deltas["Colab CU Budget"] = target_cu

        if deltas:
            plan.append(
                {
                    "item_id": it.get("id", ""),
                    "title": title,
                    "status": status,
                    "deltas": deltas,
                }
            )
    return plan


def summarize_roadmap_budget(repo_root: Path) -> Dict[str, Any]:
    pillars, sections = load_all_sections(repo_root)
    sec_index = build_section_index(sections)
    goal_specs = load_goal_specs(repo_root)
    goal_rollups = []
    for gs in goal_specs:
        cone = compute_goal_cone(gs, sec_index)
        goal_rollups.append(
            {
                "id": gs.id,
                "remaining_sessions": cone.remaining_sessions,
                "remaining_cu": cone.remaining_cu,
                "open_items": cone.open_count,
                "done_items": cone.done_count,
            }
        )
    return {
        "pillars": [
            {
                "id": p.id,
                "github_project_pillar": p.github_project_pillar,
                "est_sessions": p.est_sessions,
                "est_cu": p.est_cu,
            }
            for p in pillars
        ],
        "total_est_sessions": sum(p.est_sessions for p in pillars),
        "total_est_cu": sum(p.est_cu for p in pillars),
        "goals": goal_rollups,
    }


def apply_sync_plan(
    project_id: str,
    plan: List[Dict[str, Any]],
    field_meta: Dict[str, Any],
) -> List[str]:
    applied: List[str] = []
    fields = field_meta["fields_by_name"]
    pillar_opts = field_meta["pillar_option_ids"]
    for entry in plan:
        item_id = entry["item_id"]
        if not item_id:
            continue
        for fname, val in entry["deltas"].items():
            finfo = fields.get(fname)
            if not finfo:
                continue
            fid = finfo["id"]
            if fname == "Pillar":
                opt_id = pillar_opts.get(val)
                if not opt_id:
                    continue
                cmd = [
                    "gh", "project", "item-edit",
                    "--id", item_id,
                    "--project-id", project_id,
                    "--field-id", fid,
                    "--single-select-option-id", opt_id,
                ]
            else:
                cmd = [
                    "gh", "project", "item-edit",
                    "--id", item_id,
                    "--project-id", project_id,
                    "--field-id", fid,
                    "--number", str(val),
                ]
            subprocess.run(cmd, check=True, capture_output=True, text=True)
            applied.append(f"{item_id}: {fname}={val}")
    return applied


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Validate and optionally sync roadmaps/ + goals/ with GitHub Project #3."
    )
    parser.add_argument("--repo", type=Path, default=DEFAULT_REPO_ROOT, help="PhysProof repo root")
    parser.add_argument("--owner", default=DEFAULT_OWNER, help="GitHub project owner")
    parser.add_argument("--project", type=int, default=DEFAULT_PROJECT_NUMBER, help="GitHub Project number")
    parser.add_argument("--offline", action="store_true", help="Validate roadmap/goal budget locally without gh API")
    parser.add_argument("--fields-json", type=Path, default=None, help="Load Project fields from JSON file")
    parser.add_argument("--items-json", type=Path, default=None, help="Load Project items from JSON file")
    parser.add_argument("--apply", action="store_true", help="Apply field updates to GitHub Project via gh CLI")
    parser.add_argument("--json", action="store_true", help="Emit JSON summary")
    args = parser.parse_args(argv)

    repo_root = args.repo.resolve()
    pillars, _ = load_all_sections(repo_root)
    if not pillars:
        print("[ERROR] No pillars found under roadmaps/", file=sys.stderr)
        return 1

    budget = summarize_roadmap_budget(repo_root)
    if args.offline and not args.fields_json and not args.items_json:
        report = {
            "mode": "offline",
            "ok": True,
            "pillar_count": len(pillars),
            "expected_project_pillars": [p.github_project_pillar for p in pillars] + ["Cross-Pillar"],
            "budget": budget,
        }
        if args.json:
            print(json.dumps(report, indent=2))
        else:
            print(
                f"OK (offline): {len(pillars)} pillars | "
                f"{budget['total_est_sessions']} sessions | {budget['total_est_cu']:g} Colab CU | "
                f"{len(budget['goals'])} goal cones."
            )
        return 0

    if args.fields_json:
        fields_payload = json.loads(args.fields_json.read_text(encoding="utf-8"))
    else:
        fields_payload = _gh_json(["project", "field-list", str(args.project), "--owner", args.owner, "--format", "json"])

    if args.items_json:
        items_payload = json.loads(args.items_json.read_text(encoding="utf-8"))
    else:
        items_payload = _gh_json(
            ["project", "item-list", str(args.project), "--owner", args.owner, "--limit", "200", "--format", "json"]
        )

    errors, field_meta = validate_project_fields(pillars, fields_payload)
    if errors:
        for e in errors:
            print(f"[ERROR] {e}", file=sys.stderr)
        return 1

    plan = build_sync_plan(pillars, items_payload)
    applied: List[str] = []
    if args.apply:
        proj_info = _gh_json(["project", "view", str(args.project), "--owner", args.owner, "--format", "json"])
        applied = apply_sync_plan(str(proj_info["id"]), plan, field_meta)

    report = {
        "mode": "apply" if args.apply else "dry-run",
        "ok": True,
        "owner": args.owner,
        "project": args.project,
        "roadmap_budget": budget,
        "planned_item_updates": len(plan),
        "applied_updates": len(applied),
        "sample_plan": plan[:10],
    }
    if args.json:
        print(json.dumps(report, indent=2))
    else:
        print(
            f"OK ({report['mode']}): Project #{args.project} fields verified (Pillar / Est. Sessions / Colab CU Budget); "
            f"{len(plan)} open item update(s) planned; roadmap totals = "
            f"{budget['total_est_sessions']} sessions / {budget['total_est_cu']:g} Colab CU."
        )
    return 0


if __name__ == "__main__":
    sys.exit(main())
