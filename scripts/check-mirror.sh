#!/usr/bin/env bash
# check-mirror.sh: compare the Lean tree of this repository with the upstream
# repository it was exported from (see MIRROR.md).
#
#   bash scripts/check-mirror.sh UPSTREAM_CHECKOUT [UPSTREAM_COMMIT [LOCAL_REV]]
#
# UPSTREAM_CHECKOUT  a local clone of the upstream repository that contains
#                    UPSTREAM_COMMIT (it is only read, never modified)
# UPSTREAM_COMMIT    default: the source commit recorded in MIRROR.md
# LOCAL_REV          default: HEAD of this repository
#
# Files are compared by git object id, so "identical" means byte identical.
# vendor/lean-quantuminfo/README.md exists only upstream and is ignored. Run
# with LOCAL_REV = the import commit recorded in MIRROR.md to confirm the
# provenance claim; run with the default HEAD to list what has diverged since
# (expected once local fixes land; port them by hand in either direction).
#
# Exit status: 0 when every path is identical, 1 when any file differs,
# 2 on a usage or setup error.
set -euo pipefail

UPSTREAM_SOURCE_COMMIT=3d9ccaa1b3f30fc81fe61a9668a90c382d47463e
MIRRORED_PATHS=(PhysProof PhysProof.lean lakefile.toml lake-manifest.json lean-toolchain
                vendor/lean-quantuminfo)
UPSTREAM_ONLY='vendor/lean-quantuminfo/README.md'

if [ "$#" -lt 1 ] || [ "$#" -gt 3 ]; then
  sed -n '2,19p' "$0" >&2
  exit 2
fi
if [ ! -d "$1" ]; then
  echo "check-mirror: $1 is not a directory" >&2
  exit 2
fi
# Resolve before the cd below, so a relative path works from any directory.
upstream=$(cd "$1" && pwd)
upstream_rev=${2:-$UPSTREAM_SOURCE_COMMIT}
local_rev=${3:-HEAD}
cd "$(dirname "$0")/.."

if ! git -C "$upstream" rev-parse --verify --quiet "$upstream_rev^{commit}" >/dev/null; then
  echo "check-mirror: $upstream has no commit $upstream_rev (fetch it first)" >&2
  exit 2
fi
if ! git rev-parse --verify --quiet "$local_rev^{commit}" >/dev/null; then
  echo "check-mirror: this repository has no revision $local_rev" >&2
  exit 2
fi

# One "<object id> <path>" line per file under PATH at REV.
listing() {  # listing REPO REV PATH
  git -C "$1" ls-tree -r --format='%(objectname) %(path)' "$2" -- "$3" |
    grep -v -F " $UPSTREAM_ONLY" || true
}

echo "upstream $(git -C "$upstream" rev-parse --short=12 "$upstream_rev")" \
     " vs  local $(git rev-parse --short=12 "$local_rev")"
status=0
for p in "${MIRRORED_PATHS[@]}"; do
  up=$(listing "$upstream" "$upstream_rev" "$p")
  here=$(listing . "$local_rev" "$p")
  if [ -n "$up" ] && [ "$up" = "$here" ]; then
    printf '  identical  %s (%d files)\n' "$p" "$(printf '%s\n' "$up" | wc -l)"
    continue
  fi
  status=1
  changed=$(diff <(printf '%s\n' "$up") <(printf '%s\n' "$here") |
            sed -n 's/^[<>] [0-9a-f]* //p' | sort -u || true)
  printf '  DIFFERS    %s (%d files)\n' "$p" "$(printf '%s\n' "$changed" | grep -c . || true)"
  printf '%s\n' "$changed" | head -n 20 | sed 's/^/               /'
done
exit "$status"
