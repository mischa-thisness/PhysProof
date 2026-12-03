#!/usr/bin/env bash
# Runs once when the dev container is created (see devcontainer.json).
# Installs elan if it is missing, then fetches Mathlib and its prebuilt
# oleans. elan installs the Lean version named in lean-toolchain on the first
# `lake` call. PhysProof itself is not built here.
set -euo pipefail

export PATH="$HOME/.elan/bin:$PATH"

if ! command -v elan >/dev/null 2>&1; then
  installer="$(mktemp)"
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o "$installer"
  sh "$installer" -y --default-toolchain none
  rm -f "$installer"
fi

lake exe cache get

cat <<'EOF'

Mathlib is ready. Quick first builds (see README.md):
  lake build PhysProof.Validation.HeadlineScopeLedger
  lake build PhysProof.Interactive.Explore
The full `lake build` takes hours on a cold cache.
EOF
