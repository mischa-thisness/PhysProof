# Entry point for the repository's checks. Each target is a thin wrapper, so
# the commands also work without make (see README.md). CI runs the same ones.
#
#   make cache          fetch Mathlib and its prebuilt oleans (before the first build)
#   make build          lake build: every module plus the root gates
#   make orphan-check   every module under PhysProof/ is imported from PhysProof.lean
#   make decisions-check every prop-* id cited in Lean has a row in docs/decisions/
#   make tools-test     self-tests of the scripts in scripts/
#   make check          orphan-check, decisions-check, tools-test, then build
#   make kernel-replay  replay compiled modules through leanchecker (after build)
#   make mirror-check UPSTREAM=../PhysProof-early
#                       compare the Lean tree with the upstream repository (MIRROR.md)

PYTHON ?= python3
UPSTREAM ?=

.PHONY: help cache build orphan-check decisions-check tools-test check kernel-replay mirror-check

help:
	@sed -n '4,12p' Makefile

cache:
	lake exe cache get

build:
	lake build

orphan-check:
	$(PYTHON) scripts/check-orphans.py

decisions-check:
	$(PYTHON) scripts/check-decisions.py

tools-test:
	$(PYTHON) scripts/check-orphans.py --self-test
	$(PYTHON) scripts/check-decisions.py --self-test

check: orphan-check decisions-check tools-test build

kernel-replay:
	bash scripts/kernel-replay.sh

mirror-check:
	@test -n "$(UPSTREAM)" || { echo "usage: make mirror-check UPSTREAM=<path to a PhysProof-early clone>" >&2; exit 2; }
	bash scripts/check-mirror.sh "$(UPSTREAM)"
