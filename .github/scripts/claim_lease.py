#!/usr/bin/env python3
"""Zero-DB cooperative git-ref session lease CLI modeled on TauCetiProject/tauceti-claims.

Stores lightweight JSON lease payloads as orphan commit messages under
``refs/physproof-claims/<goal-id>`` using atomic compare-and-swap (``git update-ref`` locally
and optional ``git push --force-with-lease`` when ``--remote`` is provided).
"""
from __future__ import annotations

import argparse
import datetime as dt
import json
import os
import re
import socket
import subprocess
import sys
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

DEFAULT_REPO_ROOT = Path(__file__).resolve().parents[2]
REF_PREFIX = "refs/physproof-claims/"
EMPTY_TREE_OID = "4b825dc642cb6eb9a060e54bf8d69288fbee4904"
GOAL_ID_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._/-]{0,95}$")
ZERO_OID = "0" * 40


def utc_now(override_iso: Optional[str] = None) -> dt.datetime:
    if override_iso:
        return parse_utc(override_iso)
    return dt.datetime.now(dt.timezone.utc).replace(microsecond=0)


def fmt_utc(ts: dt.datetime) -> str:
    return ts.astimezone(dt.timezone.utc).replace(microsecond=0).isoformat().replace("+00:00", "Z")


def parse_utc(raw: str) -> dt.datetime:
    s = raw.strip()
    if s.endswith("Z"):
        s = s[:-1] + "+00:00"
    parsed = dt.datetime.fromisoformat(s)
    if parsed.tzinfo is None:
        parsed = parsed.replace(tzinfo=dt.timezone.utc)
    return parsed.astimezone(dt.timezone.utc)


def validate_goal_id(goal_id: str) -> str:
    gid = goal_id.strip()
    if not GOAL_ID_RE.match(gid) or ".." in gid or gid.endswith("/") or "//" in gid:
        raise ValueError(f"Invalid goal-id '{goal_id}' for git ref namespace")
    return gid


def _git(repo_root: Path, *args: str, input_text: Optional[str] = None, check: bool = True) -> subprocess.CompletedProcess:
    env = dict(os.environ)
    env.setdefault("GIT_AUTHOR_NAME", "physproof-claims")
    env.setdefault("GIT_AUTHOR_EMAIL", "claims@physproof.invalid")
    env.setdefault("GIT_COMMITTER_NAME", "physproof-claims")
    env.setdefault("GIT_COMMITTER_EMAIL", "claims@physproof.invalid")
    return subprocess.run(
        ["git", "-C", str(repo_root), *args],
        input=input_text,
        capture_output=True,
        text=True,
        check=check,
        env=env,
    )


def _ensure_empty_tree(repo_root: Path) -> str:
    res = _git(repo_root, "mktree", input_text="", check=True)
    return res.stdout.strip() or EMPTY_TREE_OID


def _read_ref(repo_root: Path, ref_name: str) -> Optional[Tuple[str, Dict[str, Any]]]:
    rev = _git(repo_root, "rev-parse", "--verify", "--quiet", ref_name, check=False)
    if rev.returncode != 0:
        return None
    oid = rev.stdout.strip()
    msg = _git(repo_root, "log", "-1", "--format=%B", oid, check=True).stdout.strip()
    try:
        payload = json.loads(msg)
    except json.JSONDecodeError:
        payload = {"raw_message": msg}
    return oid, payload


def _is_expired(payload: Dict[str, Any], now: dt.datetime) -> bool:
    exp = payload.get("expires_utc")
    if not isinstance(exp, str) or not exp:
        return True
    try:
        return parse_utc(exp) <= now
    except Exception:
        return True


def _create_lease_commit(repo_root: Path, payload: Dict[str, Any]) -> str:
    tree_oid = _ensure_empty_tree(repo_root)
    msg = json.dumps(payload, indent=2, sort_keys=True) + "\n"
    res = _git(repo_root, "commit-tree", tree_oid, input_text=msg, check=True)
    return res.stdout.strip()


def cmd_claim(
    repo_root: Path,
    goal_id: str,
    session: str,
    host: str,
    runtime: str,
    ttl_minutes: int,
    remote: Optional[str] = None,
    now_iso: Optional[str] = None,
) -> Tuple[int, Dict[str, Any]]:
    gid = validate_goal_id(goal_id)
    ref_name = REF_PREFIX + gid
    now = utc_now(now_iso)
    expires = now + dt.timedelta(minutes=max(1, ttl_minutes))

    existing = _read_ref(repo_root, ref_name)
    expected_old_oid = ZERO_OID
    if existing is not None:
        old_oid, old_payload = existing
        active = not _is_expired(old_payload, now)
        if active and old_payload.get("session") != session:
            return 2, {
                "ok": False,
                "error": "already_claimed",
                "goal_id": gid,
                "ref": ref_name,
                "holder": old_payload,
            }
        expected_old_oid = old_oid

    payload: Dict[str, Any] = {
        "schema": "physproof-claim/v1",
        "goal_id": gid,
        "host": host,
        "session": session,
        "runtime": runtime,
        "acquired_utc": fmt_utc(now),
        "expires_utc": fmt_utc(expires),
    }
    new_oid = _create_lease_commit(repo_root, payload)
    upd = _git(repo_root, "update-ref", ref_name, new_oid, expected_old_oid, check=False)
    if upd.returncode != 0:
        return 2, {
            "ok": False,
            "error": "cas_conflict",
            "goal_id": gid,
            "stderr": upd.stderr.strip(),
        }

    if remote:
        lease_arg = f"--force-with-lease={ref_name}:{'' if expected_old_oid == ZERO_OID else expected_old_oid}"
        push = _git(repo_root, "push", lease_arg, remote, f"{new_oid}:{ref_name}", check=False)
        if push.returncode != 0:
            return 2, {
                "ok": False,
                "error": "remote_cas_conflict",
                "goal_id": gid,
                "stderr": push.stderr.strip(),
            }

    return 0, {"ok": True, "action": "claimed", "ref": ref_name, "oid": new_oid, "lease": payload}


def cmd_release(
    repo_root: Path,
    goal_id: str,
    session: Optional[str] = None,
    force: bool = False,
    remote: Optional[str] = None,
) -> Tuple[int, Dict[str, Any]]:
    gid = validate_goal_id(goal_id)
    ref_name = REF_PREFIX + gid
    existing = _read_ref(repo_root, ref_name)
    if existing is None:
        return 1, {"ok": False, "error": "not_found", "goal_id": gid, "ref": ref_name}

    old_oid, old_payload = existing
    if not force and session and old_payload.get("session") != session:
        return 2, {
            "ok": False,
            "error": "session_mismatch",
            "goal_id": gid,
            "holder_session": old_payload.get("session"),
        }

    if remote:
        push = _git(
            repo_root,
            "push",
            f"--force-with-lease={ref_name}:{old_oid}",
            remote,
            f":{ref_name}",
            check=False,
        )
        if push.returncode != 0:
            return 2, {"ok": False, "error": "remote_release_failed", "stderr": push.stderr.strip()}

    upd = _git(repo_root, "update-ref", "-d", ref_name, old_oid, check=False)
    if upd.returncode != 0:
        return 2, {"ok": False, "error": "cas_delete_failed", "stderr": upd.stderr.strip()}
    return 0, {"ok": True, "action": "released", "ref": ref_name, "previous_oid": old_oid}


def cmd_list(
    repo_root: Path,
    include_expired: bool = False,
    now_iso: Optional[str] = None,
) -> Tuple[int, List[Dict[str, Any]]]:
    now = utc_now(now_iso)
    res = _git(
        repo_root,
        "for-each-ref",
        "--format=%(refname) %(objectname)",
        REF_PREFIX,
        check=True,
    )
    leases: List[Dict[str, Any]] = []
    for line in res.stdout.splitlines():
        line = line.strip()
        if not line:
            continue
        ref_name, oid = line.split(" ", 1)
        read = _read_ref(repo_root, ref_name)
        if read is None:
            continue
        _, payload = read
        expired = _is_expired(payload, now)
        if expired and not include_expired:
            continue
        leases.append(
            {
                "ref": ref_name,
                "oid": oid,
                "goal_id": ref_name[len(REF_PREFIX) :],
                "expired": expired,
                "lease": payload,
            }
        )
    leases.sort(key=lambda x: x["goal_id"])
    return 0, leases


def cmd_gc(
    repo_root: Path,
    dry_run: bool = False,
    remote: Optional[str] = None,
    now_iso: Optional[str] = None,
) -> Tuple[int, Dict[str, Any]]:
    _, all_leases = cmd_list(repo_root, include_expired=True, now_iso=now_iso)
    removed: List[str] = []
    kept: List[str] = []
    for entry in all_leases:
        if not entry["expired"]:
            kept.append(entry["goal_id"])
            continue
        if not dry_run:
            rc, _ = cmd_release(repo_root, entry["goal_id"], force=True, remote=remote)
            if rc == 0:
                removed.append(entry["goal_id"])
        else:
            removed.append(entry["goal_id"])
    return 0, {"ok": True, "dry_run": dry_run, "removed": removed, "kept_active": kept}


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Zero-DB cooperative git-ref session lease CLI (refs/physproof-claims/<goal-id>)."
    )
    parser.add_argument("--repo", type=Path, default=DEFAULT_REPO_ROOT, help="Git repository root")
    parser.add_argument("--json", action="store_true", help="Emit JSON output")
    sub = parser.add_subparsers(dest="command", required=True)

    p_claim = sub.add_parser("claim", help="Acquire or renew a cooperative session lease")
    p_claim.add_argument("goal_id", help="Goal or section ID (e.g. P1.2 or GUT-PCI)")
    p_claim.add_argument("--session", required=True, help="Unique session identifier")
    p_claim.add_argument("--host", default=socket.gethostname(), help="Logical worker host label")
    p_claim.add_argument("--runtime", default="local-cli", help="Execution runtime (e.g. colab-highram, ci)")
    p_claim.add_argument("--ttl-minutes", type=int, default=120, help="Lease TTL in minutes")
    p_claim.add_argument("--remote", default=None, help="Optional git remote for CAS push")
    p_claim.add_argument("--now-utc", default=None, help="Override UTC timestamp (for deterministic tests)")

    p_rel = sub.add_parser("release", help="Release an existing lease")
    p_rel.add_argument("goal_id", help="Goal or section ID")
    p_rel.add_argument("--session", default=None, help="Session ID owning the lease")
    p_rel.add_argument("--force", action="store_true", help="Force release regardless of session owner")
    p_rel.add_argument("--remote", default=None, help="Optional git remote for CAS delete")

    p_list = sub.add_parser("list", help="List active session leases")
    p_list.add_argument("--include-expired", action="store_true", help="Include expired leases")
    p_list.add_argument("--now-utc", default=None, help="Override UTC timestamp (for deterministic tests)")

    p_gc = sub.add_parser("gc", help="Garbage-collect expired session leases")
    p_gc.add_argument("--dry-run", action="store_true", help="Report expired leases without deleting")
    p_gc.add_argument("--remote", default=None, help="Optional git remote for CAS delete")
    p_gc.add_argument("--now-utc", default=None, help="Override UTC timestamp (for deterministic tests)")

    args = parser.parse_args(argv)
    repo_root = args.repo.resolve()

    try:
        if args.command == "claim":
            rc, data = cmd_claim(
                repo_root,
                goal_id=args.goal_id,
                session=args.session,
                host=args.host,
                runtime=args.runtime,
                ttl_minutes=args.ttl_minutes,
                remote=args.remote,
                now_iso=args.now_utc,
            )
        elif args.command == "release":
            rc, data = cmd_release(
                repo_root,
                goal_id=args.goal_id,
                session=args.session,
                force=args.force,
                remote=args.remote,
            )
        elif args.command == "list":
            rc, data = cmd_list(
                repo_root,
                include_expired=args.include_expired,
                now_iso=args.now_utc,
            )
        else:
            rc, data = cmd_gc(
                repo_root,
                dry_run=args.dry_run,
                remote=args.remote,
                now_iso=args.now_utc,
            )
    except ValueError as exc:
        if args.json:
            print(json.dumps({"ok": False, "error": str(exc)}, indent=2))
        else:
            print(f"[ERROR] {exc}", file=sys.stderr)
        return 1

    if args.json:
        print(json.dumps(data, indent=2))
    else:
        if args.command == "list":
            if not data:
                print("No matching claims under refs/physproof-claims/.")
            for item in data:
                lease = item["lease"]
                state = "EXPIRED" if item["expired"] else "ACTIVE"
                print(
                    f"  [{state:7s}] {item['goal_id']:20s} session={lease.get('session','?')} "
                    f"host={lease.get('host','?')} runtime={lease.get('runtime','?')} "
                    f"expires={lease.get('expires_utc','?')}"
                )
        else:
            print(json.dumps(data, indent=2))
    return rc


if __name__ == "__main__":
    sys.exit(main())
