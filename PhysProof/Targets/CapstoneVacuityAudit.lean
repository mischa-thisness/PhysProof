/-
Copyright (c) 2026 PhysProof Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/- @dashboard
id: capstone_vacuity_audit
label: Capstone vacuity certificate
phase: 11
difficulty: easy
blocks:
blockedBy: assert_not_vacuous
desc: A build-gated certificate that five headline capstones have conclusions that are not vacuous in shape (assert_not_vacuous) and that no cheap tactic portfolio proves without their own proofs (assert_not_degenerate). Locks those statements against a silent weakening. It does not certify content: the AWARENESS capstone passes both and is a statement about a stub witness (graded toy_model in the headline scope ledger).
relevance: The honest-count framework's whole point is that a proof's strength lives in its statement. A capstone "simplified" down to a trivially-true conclusion would pass every sorry census while proving nothing. assert_not_vacuous and assert_not_degenerate make that regression a compile error for the five capstones below.
ref: PhysProof/Util/AssertNotVacuous.lean, detect-vacuous.py
links:
  - de Moura & Ullrich, The Lean 4 Theorem Prover and Programming Language, CADE 28 (2021) | https://doi.org/10.1007/978-3-030-79876-5_37 | paper
integrity: 100
findings: 0
contagion: 0
---
# Capstone vacuity certificate

A build-gated certificate that the headline `_unconditional` capstones
have non-vacuous conclusions.
-/

/- NARRATIVE
Core Principle 5 (honesty): "Preserve the strength of every type signature.
Weakening a conclusion to `True` or `∃ x, True` forfeits the proof's content."
This file makes that principle mechanical for five headline capstones. Each
`assert_not_vacuous` below fails the build if the named theorem's conclusion
ever reduces to `True` or a nested `∃ _, True`, and each `assert_not_degenerate`
(2026-12 audit) fails it if a cheap tactic portfolio proves the statement
without the theorem's own proof.

A future refactor that quietly trades a hard conclusion for a trivially-true
one would sail past every sorry census; here it becomes a compile error. The
companion `assert_no_sorry` / `assert_not_axiom` guards live with their own
subsystems; this one guards statement shape. It does not show that a statement
has content: a statement about a stub witness passes both checks, and the
AWARENESS capstone is one (graded `toy_model` in the headline scope ledger).
-/

/- PLAIN
Imagine a quality inspector who, before letting any flagship contract leave the building, doesn't read the signature but checks that the contract still **says something** — stamping the ones whose terms are intact and rejecting any one quietly blanked down to "I promise that something exists." This file runs exactly that check, at compile time, on five of the project's headline results: it fails the whole build if any of their conclusions has been silently softened into a do-nothing statement. The honesty seal is the **assert_not_vacuous** command, and the file's only job is to keep passing it.
confidence: 80
breaks: A 'blank page' suggests an empty conclusion, but a vacuous statement can be symbol-rich yet content-free (True, a reflexive a R a, a forced-witness exists x, x = c); the seal also guards only these five named theorems, and a statement about a stub witness passes it.
<svg viewBox="0 0 80 80" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round">
  <rect x="9" y="15" width="27" height="48" rx="2.5" stroke="var(--text2)" />
  <line x1="14" y1="27" x2="31" y2="27" stroke="var(--green)" />
  <line x1="14" y1="35" x2="29" y2="35" stroke="var(--green)" />
  <line x1="14" y1="43" x2="31" y2="43" stroke="var(--green)" />
  <circle cx="22" cy="54" r="6" stroke="var(--green)" />
  <polyline points="19,54 21.5,56.5 26,50.5" stroke="var(--green)" stroke-width="2" />
  <rect x="44" y="15" width="27" height="48" rx="2.5" stroke="var(--text2)" />
  <line x1="49" y1="33" x2="66" y2="33" stroke="var(--amber)" />
  <line x1="51" y1="46" x2="64" y2="59" stroke="var(--red)" />
  <line x1="64" y1="46" x2="51" y2="59" stroke="var(--red)" />
</svg>
-/

import PhysProof.Util.AssertNotVacuous
import PhysProof.Util.ProbeDegenerate
import PhysProof.Foundations.Awareness.PhysProof
import PhysProof.Foundations.Awareness.Rich
import PhysProof.Targets.DigitalPhysicsBootstrap
import PhysProof.Targets.MassGapFromLattice
import PhysProof.Targets.NeuralVerification

-- What these checks do and do not certify (2026-12 audit). `assert_not_vacuous` reads the
-- conclusion's syntax; `assert_not_degenerate` tries a heartbeat-capped tactic portfolio on
-- the statement without its own proof. Both pass on a statement whose content was emptied by
-- the definitions it is about, which neither check unfolds. The AWARENESS capstone below is
-- such a statement.

-- AWARENESS capstone (sorry-free since s258). The conclusion is not ∃ _, True in shape, and
-- no portfolio tactic proves it, but it is IsAware for the stub `physproofSystem` (maps
-- `fun _ => []`, a classifier that returns genuine on `[]`, a 0-vs-0 benchmark row): graded
-- `toy_model` in Validation/HeadlineScopeLedger.lean. These two lines lock the statement's
-- shape only.
assert_not_vacuous PhysProof.Awareness.physproof_isAware_unconditional
assert_not_degenerate PhysProof.Awareness.physproof_isAware_unconditional

-- Rich-grade capstone (s706): four rich conditions over the BF-witnessed
-- system — the statement must never soften to a trivial conclusion.
assert_not_vacuous PhysProof.Awareness.physproof_isAwareRich
assert_not_degenerate PhysProof.Awareness.physproof_isAwareRich

-- It-from-Bit / Bell: ruling out the local-hidden-variable misreading — a
-- genuine non-existence claim, not a vacuous one.
assert_not_vacuous PhysProof.it_from_bit_not_LHV_unconditional
assert_not_degenerate PhysProof.it_from_bit_not_LHV_unconditional

-- Lattice → Wightman (mass-gap road): the strong unconditional form carries a
-- real reconstruction conclusion.
assert_not_vacuous PhysProof.lattice_to_wightman_unconditional_strong
assert_not_degenerate PhysProof.lattice_to_wightman_unconditional_strong

-- Universal approximation (neural verification): a real approximation bound.
assert_not_vacuous PhysProof.universal_approximation_scalar_unconditional
assert_not_degenerate PhysProof.universal_approximation_scalar_unconditional
