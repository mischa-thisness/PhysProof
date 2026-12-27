import Mathlib.Logic.Equiv.Defs
import PhysProof.Foundations.Metatheory.Lean4LeanAdapter
import PhysProof.Util.AssertPureKernel

/-! What the existing context adapter forgets — The existing `toVExprCtx` retains declaration types but drops both let values and the distinction between lambda and let declarations. -/

namespace PhysProof.Metatheory.Lean4LeanContextErasureBoundary

open Lean4LeanAdapter

theorem erases_declaration_kind (A v : VExpr) :
    toVExprCtx [VLocalDecl.vlam A] = toVExprCtx [VLocalDecl.vlet A v] := rfl

theorem erases_let_value (A v w : VExpr) :
    toVExprCtx [VLocalDecl.vlet A v] = toVExprCtx [VLocalDecl.vlet A w] := rfl

theorem closed_let_collision :
    ∃ A v w : VExpr, A.Closed 0 ∧ v.Closed 0 ∧ w.Closed 0 ∧ v ≠ w ∧
      toVExprCtx [VLocalDecl.vlet A v] = toVExprCtx [VLocalDecl.vlet A w] ∧
      ([VLocalDecl.vlet A v] : VCtx) ≠ [VLocalDecl.vlet A w] := by
  refine ⟨.sort .zero, .sort .zero, .sort (.succ .zero), ?_, ?_, ?_, ?_, rfl, ?_⟩
  · trivial
  · trivial
  · trivial
  · intro he
    cases he
  · intro he
    cases he

def lambdaContext (Γ : List VExpr) : VCtx := Γ.map VLocalDecl.vlam

theorem erase_lambdaContext (Γ : List VExpr) : toVExprCtx (lambdaContext Γ) = Γ := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih =>
    simpa only [lambdaContext, List.map_cons, toVExprCtx_cons, toVExpr] using
      (congrArg (List.cons A) ih)

theorem erasure_surjective : Function.Surjective toVExprCtx :=
  fun Γ => ⟨lambdaContext Γ, erase_lambdaContext Γ⟩

theorem erasure_not_injective : ¬ Function.Injective toVExprCtx := by
  intro hi
  obtain ⟨A, v, w, _, _, _, _, he, hn⟩ := closed_let_collision
  exact hn (hi he)

theorem no_left_inverse :
    ¬ ∃ restore : List VExpr → VCtx, Function.LeftInverse restore toVExprCtx := by
  rintro ⟨restore, hrestore⟩
  exact erasure_not_injective hrestore.injective

def retainDecl : VLocalDecl → VExpr × Option VExpr
  | .vlam A => (A, none)
  | .vlet A v => (A, some v)

def restoreDecl : VExpr × Option VExpr → VLocalDecl
  | (A, none) => .vlam A
  | (A, some v) => .vlet A v

theorem restore_retain (d : VLocalDecl) : restoreDecl (retainDecl d) = d := by
  cases d <;> rfl

theorem retain_restore (p : VExpr × Option VExpr) : retainDecl (restoreDecl p) = p := by
  rcases p with ⟨A, v⟩
  cases v <;> rfl

def contextWithValuesEquiv : VCtx ≃ List (VExpr × Option VExpr) where
  toFun Γ := Γ.map retainDecl
  invFun Γ := Γ.map restoreDecl
  left_inv Γ := by
    induction Γ with
    | nil => rfl
    | cons d Γ ih => simpa only [List.map_cons, restore_retain] using congrArg (List.cons d) ih
  right_inv Γ := by
    induction Γ with
    | nil => rfl
    | cons d Γ ih => simpa only [List.map_cons, retain_restore] using congrArg (List.cons d) ih

theorem erasure_eq_type_projection (Γ : VCtx) :
    toVExprCtx Γ = (contextWithValuesEquiv Γ).map Prod.fst := by
  induction Γ with
  | nil => rfl
  | cons d Γ ih =>
    cases d <;> simpa only [toVExprCtx, contextWithValuesEquiv, Equiv.coe_fn_mk,
      List.map_cons, retainDecl, toVExpr] using congrArg (List.cons _) ih

example (A v : VExpr) :
    contextWithValuesEquiv [VLocalDecl.vlet A v] = [(A, some v)] := rfl

assert_pure_kernel closed_let_collision
assert_pure_kernel erase_lambdaContext
assert_pure_kernel erasure_surjective
assert_pure_kernel erasure_not_injective
assert_pure_kernel no_left_inverse
assert_pure_kernel contextWithValuesEquiv
assert_pure_kernel erasure_eq_type_projection

end PhysProof.Metatheory.Lean4LeanContextErasureBoundary
