/- @dashboard
id: metatheory_lean4lean_adapter
label: Lean4Lean Adapter (Local Stub)
phase: 9
difficulty: medium
blocks: metatheory_soundness
blockedBy: metatheory_vexpr
desc: Local adapter layer bridging PhysProof's VCtx = List VLocalDecl to \
  Lean4Lean's Γ = List VExpr, with compatibility work still required. Upstream now uses v4.33.0-rc2; \
  importing its verified machinery at PhysProof's pin remains a local task.
relevance: Rechecked 2026-10-07 at Lean4Lean commit 8223d223ed98661882e95d9d6a7126df7097cd76: upstream uses v4.33.0-rc2, ahead of PhysProof v4.30.0-rc1. The April 2026 toolchain observation below is historical. This adapter remains a local stub; no upstream soundness proof is imported.
diffRationale: Medium. The adapter itself is a structural mapping. \
  The glue propositions (CtxClosed, OnCtx, VEnv.WF) are stated here but \
  proved upstream; we carry them as axioms with named signatures.
ref: Carneiro (2024), arXiv:2403.14064, Section 2.4
url: https://arxiv.org/abs/2403.14064
links:
  - Lean4Lean paper | https://arxiv.org/abs/2403.14064 | paper
  - Lean4Lean Theory/Typing/Basic.lean | https://github.com/digama0/lean4lean/blob/master/Lean4Lean/Theory/Typing/Basic.lean | code
  - Lean4Lean Theory/VExpr.lean | https://github.com/digama0/lean4lean/blob/master/Lean4Lean/Theory/VExpr.lean | code
integrity: 100
findings: 0
contagion: 0
auditDate: 2026-04-21
---
# Lean4Lean Adapter (Local Stub)

This file is the **adapter layer** that prepares PhysProof for the
eventual discharge of its `IsDefEq` axiom family after a reviewed compatibility
port. Upstream has advanced beyond the PhysProof pin, so waiting for an upstream
bump is no longer the task. Session 252 (Agent 7) found the
two APIs diverged in four structural ways:

- PhysProof: `IsDefEq (env : VEnv) (n : Nat) (ctx : VCtx) (e e' α : VExpr) : Prop`
  — free-standing axiom.
  Lean4Lean: `VEnv.IsDefEq (env : VEnv) (uvars : Nat) : List VExpr →`
  `VExpr → VExpr → VExpr → Prop` — inductive method.
- PhysProof: `VCtx = List VLocalDecl` (lambda or let entries).
  Lean4Lean: `Γ : List VExpr` (flat list of binder types).
- PhysProof: no explicit side conditions.
  Lean4Lean: requires `CtxClosed`, `OnCtx`, `VEnv.WF`.
- PhysProof: `IsDefEq.weakN : ctx ++ ctx'` extension.
  Lean4Lean: `Ctx.LiftN n k Γ Γ'` lift relation.

Historical observation, session 253 (2026-04-21): Lean4Lean master was on
`leanprover/lean4:v4.29.0` (commit `9e068dc21e6bebb8642e00c91305d03794355c46`,
2026-04-13) with branches {bitvec_example, cpp2025, cpp2026, itp2024,
logrel, master, types2025, v4.27.0-rc1} and no tags. No v4.30 branch
exists; the direct `[[require]]` still fails at
`Batteries/Data/List/Basic.lean:114:4` with the `List.splitOnP` clash.

Current source check (2026-10-07): commit
`8223d223ed98661882e95d9d6a7126df7097cd76` declares `leanprover/lean4:v4.33.0-rc2`
in `lean-toolchain`. PhysProof remains on v4.30.0-rc1. This file is the
**local adapter stub**; after compatibility and definition review, each `IsDefEq.*` axiom in `Soundness.lean` can be replaced with
a thin wrapper theorem delegating through `toVExprCtx`.

## Contents

1. `toVExpr : VLocalDecl → VExpr` — extract the type component of a
   local decl (vlam stores type; vlet stores type+value, we take type).
2. `toVExprCtx : VCtx → List VExpr` — pointwise map.
3. `CtxClosed`, `OnCtx`, `WFCtx` — structural side conditions.
4. Glue axioms linking PhysProof's `IsDefEq env n ctx e e' α` to the
   to-be-imported `env.IsDefEq uvars (toVExprCtx ctx) e e' α`.
5. **No proofs of the IsDefEq metatheorems themselves** — only the
   adapter shape. Discharge requires a local compatibility port and checked glue.

## Discharge Path (future)

After reviewing a compatible Lean4Lean revision or port:

1. Pin that exact revision, or port the required definitions at PhysProof’s pin.
2. Replace each `axiom` in this file with a `theorem` delegating to
   `Lean4Lean.VEnv.IsDefEq.*`.
3. In `Soundness.lean`, replace each `axiom IsDefEq.*` with a
   `theorem IsDefEq.*` whose body is one line: `adapter_name args`.
4. Run `#print axioms` on each discharged theorem — the new axiom set
   should reference only Lean4Lean + Lean kernel axioms.
-/

/- PLAIN
This file is like a **certificate of calibration** for the ruler everyone in the workshop measures with: instead of just trusting the ruler, it points at the separate effort to check that the ruler itself is accurate. The folder is already labeled and clipped to the ruler — the heading is written and the conversion that connects the two sides is in place — but the calibration pages themselves are not yet filed inside.
confidence: 72
breaks: The calibration-certificate image suggests a verification already on file; really this is an empty interface stub that only names the Lean4Lean connection — the genuine soundness proof lives upstream and is not imported or re-proved here.
<svg viewBox="0 0 80 80" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round">
  <rect x="14" y="8" width="52" height="9" rx="1.5" stroke="var(--text2)"/>
  <line x1="24" y1="8" x2="24" y2="12" stroke="var(--text2)"/>
  <line x1="36" y1="8" x2="36" y2="12" stroke="var(--text2)"/>
  <line x1="48" y1="8" x2="48" y2="12" stroke="var(--text2)"/>
  <line x1="60" y1="8" x2="60" y2="12" stroke="var(--text2)"/>
  <line x1="40" y1="17" x2="32" y2="31" stroke="var(--green)" stroke-width="2.4"/>
  <rect x="24" y="31" width="16" height="6" rx="1" stroke="var(--green)"/>
  <rect x="22" y="37" width="36" height="24" rx="2" stroke="var(--amber)"/>
  <rect x="28" y="43" width="24" height="12" rx="1.5" stroke="var(--amber)" stroke-dasharray="3 3"/>
</svg>
-/

import PhysProof.Foundations.Metatheory.VExpr
import PhysProof.ThirdParty.DeepMind.Lean4Lean.Metatheory
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/- REFERENCES
PAPER: Carneiro 2024
  url: https://arxiv.org/abs/2403.14064
  "Lean4Lean: Verifying a Typechecker for Lean, in Lean"
  Section 2.4 covers VEnv.IsDefEq and its context representation.

REPO: digama0/lean4lean, master, commit 9e068dc (2026-04-13)
  https://github.com/digama0/lean4lean/blob/master/Lean4Lean/Theory/Typing/Basic.lean
  Inductive `VEnv.IsDefEq : List VExpr -> VExpr -> VExpr -> VExpr -> Prop`
-/

/- NARRATIVE
This file is the scaffolding laid between PhysProof's local axiomatization of Lean's
type-theoretic judgment (IsDefEq, HasType) and the verified upstream development in
Mario Carneiro's Lean4Lean (arXiv:2403.14064). It does not prove any new metatheorem.
It names a prospective boundary for discharging PhysProof's IsDefEq axiom family
once a compatible Lean4Lean port and its side conditions are checked. Sessions
252–253 recorded upstream v4.29 and a Batteries List.splitOnP collision; that is
historical evidence, not the present toolchain state. The 2026-10-07 source check
found upstream v4.33.0-rc2, ahead of this repository's v4.30.0-rc1. No compatible
import has been built here. Four independent
API divergences were catalogued: IsDefEq as an axiom vs. an inductive, VCtx of
VLocalDecl vs. Γ of VExpr, absent vs. present well-formedness side conditions
(CtxClosed, OnCtx, VEnv.WF), and weakening via list concatenation vs. a Ctx.LiftN
lift relation. This adapter resolves each divergence by introducing a conversion
function toVExprCtx : VCtx -> List VExpr, abstract Prop-valued predicates that mirror
Lean4Lean's side conditions, and a set of glue axioms that relate PhysProof's
free-standing IsDefEq to the to-be-imported inductive judgment up to that conversion.
The Soundness.lean docstrings are refreshed to point readers here, and each IsDefEq
axiom now carries a named target in the adapter so that a future session can replace
the axiom with a `theorem := adapter.toLean4Lean …` in a single edit.
-/

set_option autoImplicit false

namespace PhysProof.Metatheory.Lean4LeanAdapter

open PhysProof.Metatheory

/-! ## Part I: Context Conversion

PhysProof uses `VCtx = List VLocalDecl` where each entry is either a
lambda-bound `vlam t` or a let-bound `vlet t v`. Lean4Lean uses a flat
`List VExpr` where each entry is just the binder's type. The conversion
projects out the type. -/

/-- Extract the type component from a local declaration.

- `vlam t` carries only a type, so `toVExpr (vlam t) = t`.
- `vlet t v` carries a type `t` and a body `v`; we return the type.

The value portion of `vlet` is preserved through definitional equality
in Lean4Lean's environment, not through the context. So dropping the
value here is faithful to the upstream representation. -/
def toVExpr : VLocalDecl → VExpr
  | .vlam t     => t
  | .vlet t _   => t

/-- Pointwise conversion of a PhysProof local context to a Lean4Lean
binder-type list. -/
def toVExprCtx (ctx : VCtx) : List VExpr :=
  ctx.map toVExpr

@[simp] theorem toVExprCtx_nil : toVExprCtx [] = [] := rfl

@[simp] theorem toVExprCtx_cons (d : VLocalDecl) (ctx : VCtx) :
    toVExprCtx (d :: ctx) = toVExpr d :: toVExprCtx ctx := rfl

@[simp] theorem toVExprCtx_length (ctx : VCtx) :
    (toVExprCtx ctx).length = ctx.length := by
  induction ctx with
  | nil => simp [toVExprCtx]
  | cons d ctx ih => simp [toVExprCtx]

/-- Appending converts pointwise: the conversion is a list homomorphism. -/
theorem toVExprCtx_append (ctx ctx' : VCtx) :
    toVExprCtx (ctx ++ ctx') = toVExprCtx ctx ++ toVExprCtx ctx' := by
  induction ctx with
  | nil => rfl
  | cons d ctx ih => simp [toVExprCtx]

/-! ## Part II: Side Conditions

Lean4Lean's IsDefEq is well-defined only when the environment is
well-formed, the context is closed, and every binder type is itself
well-typed. These three conditions are absent from PhysProof's
axiomatization (they were considered "soundness caveats" — captured
by IsDefEq.closedN' in Soundness.lean). The adapter surfaces them
here as abstract Props so that the discharge lemmas can take them
as hypotheses. -/

/-- Every expression in `Γ` is closed with respect to its prefix.

In Lean4Lean this is the condition that `Γ[i]` uses only de Bruijn
indices `< i`. The PhysProof `VExpr.Closed` predicate captures this
for a single expression; `CtxClosed` folds it over the context via
an inductive predicate (vs. a recursive-to-True def) so that
`CtxClosed_nil` is a constructor rather than a `True.intro`
that the `truePropDecl` linter flags as vacuous. -/
inductive CtxClosed : List VExpr → Prop
  | nil : CtxClosed []
  | cons (A : VExpr) (Γ : List VExpr)
         (hA : A.Closed Γ.length) (hΓ : CtxClosed Γ) :
         CtxClosed (A :: Γ)

@[simp] theorem CtxClosed_cons_iff (A : VExpr) (Γ : List VExpr) :
    CtxClosed (A :: Γ) ↔ A.Closed Γ.length ∧ CtxClosed Γ :=
  ⟨fun h => match h with | .cons _ _ hA hΓ => ⟨hA, hΓ⟩,
   fun ⟨hA, hΓ⟩ => .cons A Γ hA hΓ⟩

/-! ## Part II-A: Representation Bridge to Ported `DeepMind.Lean4Lean` (`arXiv:2403.14064`)

PhysProof's `VLevel`, `VExpr`, `VConstant`, `VDefEq`, and `VEnv` in `VExpr.lean`
are structurally isomorphic to the ported types in
`PhysProof.ThirdParty.DeepMind.Lean4Lean`. We translate between the two layers
without altering `VExpr.lean`, preserving byte-level compatibility for all
downstream consumers (`DigitalPhysicsBootstrap.lean`,
`Lean4LeanContextErasureBoundary.lean`, and `no_injective_venv_byte_encoder`). -/

/-- Structural translation from PhysProof `VLevel` to `DeepMind.Lean4Lean.VLevel`. -/
def toDmLevel : VLevel → PhysProof.ThirdParty.DeepMind.Lean4Lean.VLevel
  | .zero => .zero
  | .succ l => .succ (toDmLevel l)
  | .max l₁ l₂ => .max (toDmLevel l₁) (toDmLevel l₂)
  | .imax l₁ l₂ => .imax (toDmLevel l₁) (toDmLevel l₂)
  | .param i => .param i

/-- Inverse translation from `DeepMind.Lean4Lean.VLevel` to PhysProof `VLevel`. -/
def ofDmLevel : PhysProof.ThirdParty.DeepMind.Lean4Lean.VLevel → VLevel
  | .zero => .zero
  | .succ l => .succ (ofDmLevel l)
  | .max l₁ l₂ => .max (ofDmLevel l₁) (ofDmLevel l₂)
  | .imax l₁ l₂ => .imax (ofDmLevel l₁) (ofDmLevel l₂)
  | .param i => .param i

@[simp] theorem toDmLevel_ofDmLevel (l : PhysProof.ThirdParty.DeepMind.Lean4Lean.VLevel) :
    toDmLevel (ofDmLevel l) = l := by
  induction l with
  | zero => rfl
  | succ l ih => simp only [ofDmLevel, toDmLevel, ih]
  | max l₁ l₂ ih₁ ih₂ => simp only [ofDmLevel, toDmLevel, ih₁, ih₂]
  | imax l₁ l₂ ih₁ ih₂ => simp only [ofDmLevel, toDmLevel, ih₁, ih₂]
  | param _ => rfl

@[simp] theorem ofDmLevel_toDmLevel (l : VLevel) :
    ofDmLevel (toDmLevel l) = l := by
  induction l with
  | zero => rfl
  | succ l ih => simp only [toDmLevel, ofDmLevel, ih]
  | max l₁ l₂ ih₁ ih₂ => simp only [toDmLevel, ofDmLevel, ih₁, ih₂]
  | imax l₁ l₂ ih₁ ih₂ => simp only [toDmLevel, ofDmLevel, ih₁, ih₂]
  | param _ => rfl

/-- Structural translation from PhysProof `VExpr` to `DeepMind.Lean4Lean.VExpr`. -/
def toDmExpr : VExpr → PhysProof.ThirdParty.DeepMind.Lean4Lean.VExpr
  | .bvar i => .bvar i
  | .sort u => .sort (toDmLevel u)
  | .const c us => .const c (us.map toDmLevel)
  | .app f a => .app (toDmExpr f) (toDmExpr a)
  | .lam A e => .lam (toDmExpr A) (toDmExpr e)
  | .forallE A B => .forallE (toDmExpr A) (toDmExpr B)

/-- Inverse translation from `DeepMind.Lean4Lean.VExpr` to PhysProof `VExpr`. -/
def ofDmExpr : PhysProof.ThirdParty.DeepMind.Lean4Lean.VExpr → VExpr
  | .bvar i => .bvar i
  | .sort u => .sort (ofDmLevel u)
  | .const c us => .const c (us.map ofDmLevel)
  | .app f a => .app (ofDmExpr f) (ofDmExpr a)
  | .lam A e => .lam (ofDmExpr A) (ofDmExpr e)
  | .forallE A B => .forallE (ofDmExpr A) (ofDmExpr B)

@[simp] theorem toDmExpr_ofDmExpr (e : PhysProof.ThirdParty.DeepMind.Lean4Lean.VExpr) :
    toDmExpr (ofDmExpr e) = e := by
  induction e with
  | bvar _ => rfl
  | sort u => simp only [ofDmExpr, toDmExpr, toDmLevel_ofDmLevel]
  | const c us =>
    simp only [ofDmExpr, toDmExpr, List.map_map]
    congr 1
    induction us with
    | nil => rfl
    | cons u us ih => simp only [List.map_cons, Function.comp_apply, toDmLevel_ofDmLevel, ih]
  | app f a ihf iha => simp only [ofDmExpr, toDmExpr, ihf, iha]
  | lam A e ihA ihe => simp only [ofDmExpr, toDmExpr, ihA, ihe]
  | forallE A B ihA ihB => simp only [ofDmExpr, toDmExpr, ihA, ihB]

@[simp] theorem ofDmExpr_toDmExpr (e : VExpr) :
    ofDmExpr (toDmExpr e) = e := by
  induction e with
  | bvar _ => rfl
  | sort u => simp only [toDmExpr, ofDmExpr, ofDmLevel_toDmLevel]
  | const c us =>
    simp only [toDmExpr, ofDmExpr, List.map_map]
    congr 1
    induction us with
    | nil => rfl
    | cons u us ih => simp only [List.map_cons, Function.comp_apply, ofDmLevel_toDmLevel, ih]
  | app f a ihf iha => simp only [toDmExpr, ofDmExpr, ihf, iha]
  | lam A e ihA ihe => simp only [toDmExpr, ofDmExpr, ihA, ihe]
  | forallE A B ihA ihB => simp only [toDmExpr, ofDmExpr, ihA, ihB]

/-- Structural translation of a constant declaration to `DeepMind.Lean4Lean.VConstant`. -/
def toDmConst (c : VConstant) : PhysProof.ThirdParty.DeepMind.Lean4Lean.VConstant :=
  ⟨c.uvars, toDmExpr c.type⟩

/-- Structural translation of a `DeepMind.Lean4Lean.VDefEq` back to PhysProof `VDefEq`. -/
def ofDmDefEq (d : PhysProof.ThirdParty.DeepMind.Lean4Lean.VDefEq) : VDefEq :=
  ⟨d.uvars, ofDmExpr d.lhs, ofDmExpr d.rhs, ofDmExpr d.type⟩

/-- Structural translation of a PhysProof `VEnv` to `DeepMind.Lean4Lean.VEnv`. -/
def toDmEnv (env : VEnv) : PhysProof.ThirdParty.DeepMind.Lean4Lean.VEnv where
  constants n := (env.constants n).map (Option.map toDmConst)
  defeqs := { d | env.defeqs (ofDmDefEq d) }

/-- Pointwise translation of a flat binder-type context to `DeepMind.Lean4Lean`. -/
def toDmCtx (Γ : List VExpr) : List PhysProof.ThirdParty.DeepMind.Lean4Lean.VExpr :=
  Γ.map toDmExpr

/-- PhysProof's `VExpr.Closed` agrees identically with `DeepMind.Lean4Lean.VExpr.ClosedN`. -/
theorem closed_iff_dm_closedN (e : VExpr) (n : Nat) :
    e.Closed n ↔ (toDmExpr e).ClosedN n := by
  induction e generalizing n with
  | bvar _ => rfl
  | sort _ => rfl
  | const _ _ => rfl
  | app f a ihf iha => exact and_congr (ihf n) (iha n)
  | lam A e ihA ihe => exact and_congr (ihA n) (ihe (n + 1))
  | forallE A B ihA ihB => exact and_congr (ihA n) (ihB (n + 1))

/-- Context closedness transports forward to `DeepMind.Lean4Lean.CtxClosed`. -/
theorem ctxClosed_to_dm {Γ : List VExpr} (h : CtxClosed Γ) :
    PhysProof.ThirdParty.DeepMind.Lean4Lean.CtxClosed (toDmCtx Γ) := by
  induction h with
  | nil => exact .nil
  | cons A Γ hA _ ih =>
    refine .cons ih ?_
    simp only [List.length_map]
    exact (closed_iff_dm_closedN A Γ.length).mp hA

/-- Context closedness reflects back from `DeepMind.Lean4Lean.CtxClosed`. -/
theorem ctxClosed_of_dm {Γ : List VExpr}
    (h : PhysProof.ThirdParty.DeepMind.Lean4Lean.CtxClosed (toDmCtx Γ)) :
    CtxClosed Γ := by
  induction Γ with
  | nil => exact .nil
  | cons A Γ ih =>
    cases h with
    | cons hΓ' hA =>
      refine .cons A Γ ?_ (ih hΓ')
      simp only [List.length_map] at hA
      exact (closed_iff_dm_closedN A Γ.length).mpr hA

/-- Right-append weakening for a closed context `Γ₁`: inserting `Δ` below all
binders of `Γ₁` leaves every binder type in `Γ₁` unchanged because each binder
at height `j` is closed at `j`. -/
private theorem weakN_append_right_of_ctxClosed
    {Γ₁ : List PhysProof.ThirdParty.DeepMind.Lean4Lean.VExpr}
    (hΓ : PhysProof.ThirdParty.DeepMind.Lean4Lean.CtxClosed Γ₁)
    (Δ : List PhysProof.ThirdParty.DeepMind.Lean4Lean.VExpr) :
    PhysProof.ThirdParty.DeepMind.Lean4Lean.WeakN Δ.length Γ₁.length Γ₁ (Γ₁ ++ Δ) := by
  induction hΓ with
  | nil =>
    simpa only [List.append_nil, List.length_nil, List.nil_append] using
      PhysProof.ThirdParty.DeepMind.Lean4Lean.WeakN.append_left Δ []
  | @cons A Γ' _ hA ih =>
    have hsucc := PhysProof.ThirdParty.DeepMind.Lean4Lean.WeakN.succ (A := A) ih
    rw [hA.liftN_eq Δ.length (Nat.le_refl _)] at hsucc
    exact hsucc

/-- Well-formedness of context `Γ` in environment `env` with `n` universe
parameters: every binder type in `Γ` is itself well-typed at some sort in the
ported `DeepMind.Lean4Lean` inductive judgment (`arXiv:2403.14064`). -/
def OnCtx (env : VEnv) (n : Nat) (Γ : List VExpr) : Prop :=
  (toDmEnv env).OnCtx n (toDmCtx Γ)

/-- Global environment well-formedness: `toDmEnv env` is inductively ordered
(`VEnv.Ordered` in `PhysProof.ThirdParty.DeepMind.Lean4Lean.Typing`), built
sequentially from the empty environment by well-typed constant, block, and
definitional equality declarations. -/
def WFEnv (env : VEnv) : Prop :=
  (toDmEnv env).Ordered

/-- Every well-formed context in a well-formed environment is closed. -/
theorem onCtx_ctxClosed {env : VEnv} {n : Nat} {Γ : List VExpr}
    (hWF : WFEnv env) (hOn : OnCtx env n Γ) : CtxClosed Γ :=
  ctxClosed_of_dm (PhysProof.ThirdParty.DeepMind.Lean4Lean.VEnv.OnCtx.ctxClosed hWF hOn)

/-! ## Part III: The Concrete Typing Relation

`AgreesWithLean4Lean env n ctx e e' α` is now the concrete inductive typing and
definitional equality judgment `(toDmEnv env).IsDefEq n (toDmCtx (toVExprCtx ctx)) ...`
ported from `arXiv:2403.14064` (`PhysProof.ThirdParty.DeepMind.Lean4Lean.Typing`). -/

/-- Concrete inductive typing and definitional equality relation via the ported
`DeepMind.Lean4Lean` (`arXiv:2403.14064`) `VEnv.IsDefEq` judgment after context
erasure `toVExprCtx` and structural translation `toDmEnv`/`toDmExpr`. -/
def AgreesWithLean4Lean
    (env : VEnv) (n : Nat) (ctx : VCtx) (e e' α : VExpr) : Prop :=
  (toDmEnv env).IsDefEq n (toDmCtx (toVExprCtx ctx)) (toDmExpr e) (toDmExpr e') (toDmExpr α)

/-! ## Part IV: Discharged Metatheory Theorems & Remaining Open Conjecture

Three of the four adapter targets (`closedN'_through_adapter`,
`weakN_through_adapter`, `isType_through_adapter`) are now pure-kernel theorems
proved from `PhysProof.ThirdParty.DeepMind.Lean4Lean.Metatheory`. Only
`uniq_through_adapter` remains an axiom (`UniqueTypingConjecture` is kept open in
`arXiv:2403.14064/Conjectures.lean`). -/

/-- **Adapter for `IsDefEq.uniq`** — type uniqueness through the
context conversion.

If two type derivations agree on the same term in a context that
PhysProof and Lean4Lean agree upon, their type-levels are defeq at a
common sort.

Discharge target: the upstream `Lean4Lean.Theory.Typing.Uniq.IsDefEq.uniq`
(proved in Lean4Lean master as of 2026-04-13 — this is NOT conjectural
anymore; `arXiv:2403.14064/Conjectures.lean` keeps `UniqueTypingConjecture`
open as a `Prop` predicate).

**s647 restatement.** The conclusion previously fixed the universe to
the placeholder `VExpr.sort (.param 0)`, which does not match the
upstream theorem (it concludes defeq at SOME type, `IsDefEqU`) and is
out of scope in environments with zero universe parameters. The
conclusion now existentially quantifies the common sort, matching the
s647 restatement of `IsDefEq.uniq` in `Soundness.lean`, so the
discharge route is actually executable. -/
axiom uniq_through_adapter
    (env : VEnv) (n : Nat) (ctx : VCtx) (e α β : VExpr)
    (_hWF : WFEnv env) (_hOn : OnCtx env n (toVExprCtx ctx))
    (_hCl : CtxClosed (toVExprCtx ctx))
    (_ha : AgreesWithLean4Lean env n ctx e e α)
    (_hb : AgreesWithLean4Lean env n ctx e e β) :
    ∃ u : VLevel, AgreesWithLean4Lean env n ctx α β (VExpr.sort u)
  -- DISCHARGE: replace with `theorem` delegating to
  -- `Lean4Lean.VEnv.IsDefEq.uniq` after a compatible port and API check.
  -- REFERENCE: arXiv:2403.14064, Conjecture 2.7 (now proved upstream).

/-- Minimal-hypothesis closedness lemma (without unused `OnCtx`). -/
theorem closedN'_of_ctxClosed
    (env : VEnv) (n : Nat) (ctx : VCtx) (e e' α : VExpr)
    (hWF : WFEnv env) (hCl : CtxClosed (toVExprCtx ctx))
    (ha : AgreesWithLean4Lean env n ctx e e' α) :
    e.Closed ctx.length ∧ e'.Closed ctx.length ∧ α.Closed ctx.length := by
  have ⟨h1, h2, h3⟩ :=
    PhysProof.ThirdParty.DeepMind.Lean4Lean.VEnv.IsDefEq.closedN hWF (ctxClosed_to_dm hCl) ha
  simp only [toDmCtx, List.length_map, toVExprCtx_length] at h1 h2 h3
  exact ⟨(closed_iff_dm_closedN e ctx.length).mpr h1,
         (closed_iff_dm_closedN e' ctx.length).mpr h2,
         (closed_iff_dm_closedN α ctx.length).mpr h3⟩

/-- **Adapter for `IsDefEq.closedN'`** — closedness through the
context conversion (proved from `DeepMind.Lean4Lean.VEnv.IsDefEq.closedN`,
Lemma 2.1.1 of `arXiv:2403.14064`).

The context-level bound `ctx.length` matches `(toVExprCtx ctx).length`
by `toVExprCtx_length`, so the closedness claim at the PhysProof level
corresponds directly to the ported Lean4Lean proof. -/
theorem closedN'_through_adapter
    (env : VEnv) (n : Nat) (ctx : VCtx) (e e' α : VExpr)
    (hWF : WFEnv env) (_hOn : OnCtx env n (toVExprCtx ctx))
    (hCl : CtxClosed (toVExprCtx ctx))
    (ha : AgreesWithLean4Lean env n ctx e e' α) :
    e.Closed ctx.length ∧ e'.Closed ctx.length ∧ α.Closed ctx.length :=
  closedN'_of_ctxClosed env n ctx e e' α hWF hCl ha

/-- Minimal-hypothesis right-append weakening lemma (without unused `OnCtx`). -/
theorem weakN_of_ctxClosed
    (env : VEnv) (n : Nat) (ctx ctx' : VCtx) (e e' α : VExpr)
    (hWF : WFEnv env) (hCl : CtxClosed (toVExprCtx ctx))
    (ha : AgreesWithLean4Lean env n ctx e e' α) :
    AgreesWithLean4Lean env n (ctx ++ ctx') e e' α := by
  have hΓ := ctxClosed_to_dm hCl
  have ⟨he, he', hα⟩ :=
    PhysProof.ThirdParty.DeepMind.Lean4Lean.VEnv.IsDefEq.closedN hWF hΓ ha
  have hW := weakN_append_right_of_ctxClosed hΓ (toDmCtx (toVExprCtx ctx'))
  have hw := PhysProof.ThirdParty.DeepMind.Lean4Lean.VEnv.IsDefEq.weakN hWF hW ha
  rw [he.liftN_eq _ (Nat.le_refl _), he'.liftN_eq _ (Nat.le_refl _),
      hα.liftN_eq _ (Nat.le_refl _)] at hw
  simpa only [AgreesWithLean4Lean, toVExprCtx_append, toDmCtx, List.map_append] using hw

/-- **Adapter for `IsDefEq.weakN`** — weakening through the context
conversion (proved from `DeepMind.Lean4Lean.VEnv.IsDefEq.weakN`,
Lemma 2.1.2 of `arXiv:2403.14064`).

PhysProof appends on the right (`ctx ++ ctx'`); for a closed prefix context
`ctx`, `weakN_append_right_of_ctxClosed` constructs the exact `WeakN` witness
and `ClosedN.liftN_eq` discharges all index shifts cleanly. -/
theorem weakN_through_adapter
    (env : VEnv) (n : Nat) (ctx ctx' : VCtx) (e e' α : VExpr)
    (hWF : WFEnv env) (_hOn : OnCtx env n (toVExprCtx ctx))
    (hCl : CtxClosed (toVExprCtx ctx))
    (_hOn' : OnCtx env n (toVExprCtx (ctx ++ ctx')))
    (ha : AgreesWithLean4Lean env n ctx e e' α) :
    AgreesWithLean4Lean env n (ctx ++ ctx') e e' α :=
  weakN_of_ctxClosed env n ctx ctx' e e' α hWF hCl ha

/-- **Adapter for `IsDefEq.isType`** — the type of a well-typed
expression is itself well-typed (proved from `DeepMind.Lean4Lean.VEnv.IsDefEq.isType`,
Theorem 2.5 of `arXiv:2403.14064`).

Bug fix: the legacy stub conclusion erroneously wrote
`AgreesWithLean4Lean env n ctx α (VExpr.sort u) (VExpr.sort u)` (`α ≡ Sort u : Sort u`,
false in CIC); corrected to `AgreesWithLean4Lean env n ctx α α (VExpr.sort u)`
(`HasType env n ctx α (Sort u)`), matching `Soundness.lean` and Theorem 2.5. -/
theorem isType_through_adapter
    (env : VEnv) (n : Nat) (ctx : VCtx) (e α : VExpr)
    (hWF : WFEnv env) (hOn : OnCtx env n (toVExprCtx ctx))
    (_hCl : CtxClosed (toVExprCtx ctx))
    (ha : AgreesWithLean4Lean env n ctx e e α) :
    ∃ u : VLevel, AgreesWithLean4Lean env n ctx α α (VExpr.sort u) := by
  rcases (PhysProof.ThirdParty.DeepMind.Lean4Lean.VEnv.isType_iff).mp
      (PhysProof.ThirdParty.DeepMind.Lean4Lean.VEnv.IsDefEq.isType hWF hOn ha) with ⟨u, hu⟩
  refine ⟨ofDmLevel u, ?_⟩
  simpa only [AgreesWithLean4Lean, toDmExpr, toDmLevel_ofDmLevel] using
    (PhysProof.ThirdParty.DeepMind.Lean4Lean.VEnv.hasType_iff).mp hu

/-! ## Part V: Sanity #checks

Each adapter target has a concrete signature; `#check` probes the
types to catch accidental drift before the real discharge lands. -/

-- Probe: toVExpr is total and type-correct on both VLocalDecl constructors.
#check @toVExpr
#check @toVExprCtx

-- Probe: the four adapter axioms have the expected shape.
#check @uniq_through_adapter
#check @closedN'_through_adapter
#check @weakN_through_adapter
#check @isType_through_adapter

-- Probe: example instances of the conversion on simple contexts.
example : toVExprCtx [] = ([] : List VExpr) := rfl
example (t : VExpr) :
    toVExprCtx [VLocalDecl.vlam t] = [t] := rfl
example (t v : VExpr) :
    toVExprCtx [VLocalDecl.vlet t v] = [t] := rfl

assert_pure_kernel PhysProof.Metatheory.Lean4LeanAdapter.closedN'_through_adapter
assert_pure_kernel PhysProof.Metatheory.Lean4LeanAdapter.weakN_through_adapter
assert_pure_kernel PhysProof.Metatheory.Lean4LeanAdapter.isType_through_adapter

end PhysProof.Metatheory.Lean4LeanAdapter
