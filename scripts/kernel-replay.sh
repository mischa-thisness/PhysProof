#!/usr/bin/env bash
# kernel-replay.sh: replay compiled modules through the Lean kernel with the
# `leanchecker` binary that ships with the pinned toolchain (lean-toolchain).
#
#   bash scripts/kernel-replay.sh [MODULE_PREFIX ...]
#       (default: PhysProof ClassicalInfo QuantumInfo, i.e. the project modules
#       and the vendored Lean-QuantumInfo subset they import)
#
# Run `lake build` first: the script checks the .olean files under
# .lake/build/lib/lean and refuses to run when a module's source is newer than
# its .olean. For every compiled module whose name equals a prefix or starts
# with "<prefix>.", it runs `lake env leanchecker <Module>`, which re-adds that
# module's declarations to the environment of its imports and re-checks each
# one with the kernel. This detects environment hacking (metaprograms that add
# constants without kernel checking). It is not an independent kernel: imports
# (Mathlib, Lean core) are trusted, and axioms are accepted as declared.
#
# Each module runs in its own process. `leanchecker PhysProof` (one process,
# one task per module) was observed to crash with SIGSEGV on a multi-module
# prefix, and holds one full imported environment per task in memory; separate
# processes keep the peak at REPLAY_JOBS environments.
#
# Environment:
#   REPLAY_JOBS     parallel processes (default 2; each loads Mathlib, ~3-5 GB)
#   REPLAY_TIMEOUT  seconds per module, 0 = unlimited (default 1800)
#   REPLAY_LOG      file that receives one line per module (default
#                   .lake/kernel-replay.log)
#   REPLAY_SHARD    "K/N" replays only every N-th module of the sorted list,
#                   starting at the K-th (1-based), so N runners can split the
#                   work; default "1/1" (everything)
#   REPLAY_TRUST_OLEANS=1  skip the source-newer-than-.olean check. File times
#                   are meaningless after a fresh checkout plus a restored
#                   build cache, so CI sets this after `lake build --no-build`
#                   has confirmed from Lake's content hashes that every
#                   module is up to date.
#
# Exit status: 0 when every module replays, 1 when any module fails or times
# out, 2 on a usage or setup error.
set -euo pipefail

if [ "$#" -eq 0 ]; then
  set -- PhysProof ClassicalInfo QuantumInfo
fi

jobs="${REPLAY_JOBS:-2}"
per_module_timeout="${REPLAY_TIMEOUT:-1800}"
log="${REPLAY_LOG:-.lake/kernel-replay.log}"
shard="${REPLAY_SHARD:-1/1}"
olean_root=".lake/build/lib/lean"

if ! [[ "$jobs" =~ ^[1-9][0-9]*$ ]] || ! [[ "$per_module_timeout" =~ ^[0-9]+$ ]]; then
  echo "error: REPLAY_JOBS must be a positive integer and REPLAY_TIMEOUT a non-negative integer" >&2
  exit 2
fi
if ! [[ "$shard" =~ ^([1-9][0-9]*)/([1-9][0-9]*)$ ]] || [ "${BASH_REMATCH[1]}" -gt "${BASH_REMATCH[2]}" ]; then
  echo "error: REPLAY_SHARD must be K/N with 1 <= K <= N" >&2
  exit 2
fi
shard_index=$((BASH_REMATCH[1] - 1))
shard_count=${BASH_REMATCH[2]}
if [ ! -f lakefile.toml ] || [ ! -d "$olean_root" ]; then
  echo "error: run from the repository root after 'lake build' ($olean_root not found)" >&2
  exit 2
fi

lean_bin="$(elan which lean 2>/dev/null || command -v lean || true)"
checker=""
for candidate in "$(dirname "$lean_bin")/leanchecker" "$(dirname "$lean_bin")/leanchecker.exe"; do
  if [ -n "$lean_bin" ] && [ -x "$candidate" ]; then
    checker="$candidate"
    break
  fi
done
if [ -z "$checker" ]; then
  echo "error: the toolchain in lean-toolchain does not ship leanchecker" >&2
  exit 2
fi

# Source file of a module, or empty when the module has no source in this tree
# (a stale .olean left over in a restored build cache).
source_of() {
  local rel="${1//.//}.lean"
  local dir
  for dir in . vendor/lean-quantuminfo; do
    if [ -f "$dir/$rel" ]; then
      printf '%s\n' "$dir/$rel"
      return
    fi
  done
}

modules=()
position=-1
while IFS= read -r olean; do
  rel="${olean#"$olean_root"/}"
  module="${rel%.olean}"
  module="${module//\//.}"
  for prefix in "$@"; do
    if [ "$module" = "$prefix" ] || [[ "$module" == "$prefix".* ]]; then
      src="$(source_of "$module")"
      if [ -z "$src" ]; then
        continue
      fi
      if [ "${REPLAY_TRUST_OLEANS:-0}" != 1 ] && [ "$src" -nt "$olean" ]; then
        echo "error: $src is newer than its .olean; run 'lake build' first" >&2
        exit 2
      fi
      position=$((position + 1))
      if [ $((position % shard_count)) -eq "$shard_index" ]; then
        modules+=("$module")
      fi
      break
    fi
  done
done < <(find "$olean_root" -name '*.olean' -type f | LC_ALL=C sort)

if [ "${#modules[@]}" -eq 0 ]; then
  echo "error: no compiled modules match $* (shard $shard)" >&2
  exit 2
fi

replay_one() {
  local module="$1" status=0
  if [ "$REPLAY_TIMEOUT" -gt 0 ]; then
    timeout -k 30 "$REPLAY_TIMEOUT" lake env "$REPLAY_CHECKER" "$module" >/dev/null 2>"$REPLAY_ERRDIR/$module.err" || status=$?
  else
    lake env "$REPLAY_CHECKER" "$module" >/dev/null 2>"$REPLAY_ERRDIR/$module.err" || status=$?
  fi
  if [ "$status" -eq 0 ]; then
    echo "ok      $module"
  elif [ "$status" -eq 124 ] || [ "$status" -eq 137 ]; then
    echo "TIMEOUT $module"
  else
    echo "FAIL    $module (exit $status)"
  fi
}
export -f replay_one

REPLAY_ERRDIR="$(mktemp -d)"
trap 'rm -rf "$REPLAY_ERRDIR"' EXIT
export REPLAY_CHECKER="$checker" REPLAY_TIMEOUT="$per_module_timeout" REPLAY_ERRDIR

mkdir -p "$(dirname "$log")"
echo "kernel replay: ${#modules[@]} modules (shard $shard), $jobs parallel, checker $checker"
start=$SECONDS
printf '%s\0' "${modules[@]}" \
  | xargs -0 -n 1 -P "$jobs" bash -c 'replay_one "$1"' _ \
  | tee "$log"

# Count successes rather than failures, so a module that left no line in the
# log (a killed worker) still counts as failed.
ok_count=$(grep -c '^ok ' "$log" || true)
failed=$((${#modules[@]} - ok_count))
echo "kernel replay: $((${#modules[@]} - failed)) ok, $failed failed or timed out, $((SECONDS - start)) s"
if [ "$failed" -ne 0 ]; then
  grep -v '^ok ' "$log" | while read -r _ module _; do
    echo "--- $module"
    head -n 20 "$REPLAY_ERRDIR/$module.err" 2>/dev/null || true
  done
  exit 1
fi
