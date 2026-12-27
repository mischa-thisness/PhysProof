import PhysProof.Linter
import PhysProof.Foundations.Metatheory.Soundness
import PhysProof.Foundations.Metatheory.VerifiedTypeInferenceCore
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! Verified type inference — A real fuel-bounded type checker for VExpr, proved sound for HasType in every environment and context; it is incomplete and never unfolds definitions or uses the defeqs field. -/

namespace PhysProof.Metatheory

open Lean4LeanAdapter

theorem typeCheck_sound_of_never_accepts (env : VEnv) (decl : VConstant) (fuel : Nat) :
    typeCheck env decl fuel = .accepted →
      ∃ u : VLevel, HasType env decl.uvars [] decl.type (.sort u) :=
  fun h => nomatch h

namespace VerifiedInference

def run (env : VEnv) (n fuel : Nat) : Ops := ops (toDmEnv env) n fuel

def infer (env : VEnv) (n fuel : Nat) (ctx : VCtx) (e : VExpr) : Option VExpr :=
  ((run env n fuel).infer (toDmCtx (toVExprCtx ctx)) (toDmExpr e)).map ofDmExpr

def isDefEq (env : VEnv) (n fuel : Nat) (ctx : VCtx) (a b : VExpr) : Option VExpr :=
  ((run env n fuel).eq (toDmCtx (toVExprCtx ctx)) (toDmExpr a) (toDmExpr b)).map ofDmExpr

def check (env : VEnv) (n fuel : Nat) (ctx : VCtx) (e α : VExpr) : Bool :=
  match (run env n fuel).infer (toDmCtx (toVExprCtx ctx)) (toDmExpr e) with
  | some T => (run env n fuel).conv (toDmCtx (toVExprCtx ctx)) T (toDmExpr α)
  | none => false

def inferSort (env : VEnv) (n fuel : Nat) (ctx : VCtx) (e : VExpr) : Option VLevel :=
  ((run env n fuel).infer (toDmCtx (toVExprCtx ctx)) (toDmExpr e)).bind fun T =>
    ((run env n fuel).toSort (toDmCtx (toVExprCtx ctx)) T).map ofDmLevel

def checkConstant (env : VEnv) (decl : VConstant) : Nat → TypeCheckResult
  | 0 => .outOfFuel
  | fuel + 1 =>
    match inferSort env decl.uvars (fuel + 1) [] decl.type with
    | some _ => .accepted
    | none => .rejected "no sort was found for the type within the given fuel"

theorem infer_sound {env : VEnv} {n fuel : Nat} {ctx : VCtx} {e α : VExpr}
    (h : infer env n fuel ctx e = some α) : HasType env n ctx e α := by
  simp only [infer, Option.map_eq_some_iff] at h
  obtain ⟨T, hT, rfl⟩ := h
  have h1 := (ops_sound (E := toDmEnv env) n fuel).infer hT
  unfold HasType IsDefEq AgreesWithLean4Lean
  rw [toDmExpr_ofDmExpr]
  exact h1

theorem isDefEq_sound {env : VEnv} {n fuel : Nat} {ctx : VCtx} {a b α : VExpr}
    (h : isDefEq env n fuel ctx a b = some α) : IsDefEq env n ctx a b α := by
  simp only [isDefEq, Option.map_eq_some_iff] at h
  obtain ⟨T, hT, rfl⟩ := h
  have h1 := (ops_sound (E := toDmEnv env) n fuel).eq hT
  unfold IsDefEq AgreesWithLean4Lean
  rw [toDmExpr_ofDmExpr]
  exact h1

theorem check_sound {env : VEnv} {n fuel : Nat} {ctx : VCtx} {e α : VExpr}
    (h : check env n fuel ctx e α = true) : HasType env n ctx e α := by
  unfold check at h
  split at h
  · rename_i T hT
    have hS := ops_sound (E := toDmEnv env) n fuel
    exact (hS.conv h).cast (hS.infer hT)
  · cases h

theorem inferSort_sound {env : VEnv} {n fuel : Nat} {ctx : VCtx} {e : VExpr} {u : VLevel}
    (h : inferSort env n fuel ctx e = some u) : HasType env n ctx e (.sort u) := by
  simp only [inferSort, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨T, hT, l, hl, rfl⟩ := h
  have hS := ops_sound (E := toDmEnv env) n fuel
  have h1 := (hS.toSort hl).cast (hS.infer hT)
  unfold HasType IsDefEq AgreesWithLean4Lean
  rw [toDmExpr, toDmLevel_ofDmLevel]
  exact h1

theorem checkConstant_sound (env : VEnv) (decl : VConstant) (fuel : Nat)
    (h : checkConstant env decl fuel = .accepted) :
    ∃ u : VLevel, HasType env decl.uvars [] decl.type (.sort u) := by
  cases fuel with
  | zero => cases h
  | succ fuel =>
    simp only [checkConstant] at h
    split at h
    · rename_i u hu
      exact ⟨u, inferSort_sound hu⟩
    · cases h

end VerifiedInference

assert_no_sorry typeCheck_sound_of_never_accepts
assert_pure_kernel typeCheck_sound_of_never_accepts
assert_no_sorry VerifiedInference.infer_sound
assert_pure_kernel VerifiedInference.infer_sound
assert_no_sorry VerifiedInference.isDefEq_sound
assert_pure_kernel VerifiedInference.isDefEq_sound
assert_no_sorry VerifiedInference.check_sound
assert_pure_kernel VerifiedInference.check_sound
assert_no_sorry VerifiedInference.checkConstant_sound
assert_pure_kernel VerifiedInference.checkConstant_sound

end PhysProof.Metatheory
