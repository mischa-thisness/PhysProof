import PhysProof.Foundations.Metatheory.VExpr
import Mathlib.Util.AssertNoSorry

/-! Lean4Lean Adapter (Local Stub) — Local adapter layer bridging PhysProof's VCtx = List VLocalDecl to Lean4Lean's Γ = List VExpr, with compatibility work still required. -/

namespace PhysProof.Metatheory.Lean4LeanAdapter

open PhysProof.Metatheory

def toVExpr : VLocalDecl → VExpr
  | .vlam t     => t
  | .vlet t _   => t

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

theorem toVExprCtx_append (ctx ctx' : VCtx) :
    toVExprCtx (ctx ++ ctx') = toVExprCtx ctx ++ toVExprCtx ctx' := by
  induction ctx with
  | nil => rfl
  | cons d ctx ih => simp [toVExprCtx]

inductive CtxClosed : List VExpr → Prop
  | nil : CtxClosed []
  | cons (A : VExpr) (Γ : List VExpr)
         (hA : A.Closed Γ.length) (hΓ : CtxClosed Γ) :
         CtxClosed (A :: Γ)

@[simp] theorem CtxClosed_cons_iff (A : VExpr) (Γ : List VExpr) :
    CtxClosed (A :: Γ) ↔ A.Closed Γ.length ∧ CtxClosed Γ :=
  ⟨fun h => match h with | .cons _ _ hA hΓ => ⟨hA, hΓ⟩,
   fun ⟨hA, hΓ⟩ => .cons A Γ hA hΓ⟩

opaque OnCtx (env : VEnv) (n : Nat) (Γ : List VExpr) : Prop

opaque WFEnv (env : VEnv) : Prop

opaque AgreesWithLean4Lean
    (env : VEnv) (n : Nat) (ctx : VCtx) (e e' α : VExpr) : Prop

axiom uniq_through_adapter
    (env : VEnv) (n : Nat) (ctx : VCtx) (e α β : VExpr)
    (_hWF : WFEnv env) (_hOn : OnCtx env n (toVExprCtx ctx))
    (_hCl : CtxClosed (toVExprCtx ctx))
    (_ha : AgreesWithLean4Lean env n ctx e e α)
    (_hb : AgreesWithLean4Lean env n ctx e e β) :
    ∃ u : VLevel, AgreesWithLean4Lean env n ctx α β (VExpr.sort u)

axiom closedN'_through_adapter
    (env : VEnv) (n : Nat) (ctx : VCtx) (e e' α : VExpr)
    (_hWF : WFEnv env) (_hOn : OnCtx env n (toVExprCtx ctx))
    (_hCl : CtxClosed (toVExprCtx ctx))
    (_ha : AgreesWithLean4Lean env n ctx e e' α) :
    e.Closed ctx.length ∧ e'.Closed ctx.length ∧ α.Closed ctx.length

axiom weakN_through_adapter
    (env : VEnv) (n : Nat) (ctx ctx' : VCtx) (e e' α : VExpr)
    (_hWF : WFEnv env) (_hOn : OnCtx env n (toVExprCtx ctx))
    (_hCl : CtxClosed (toVExprCtx ctx))
    (_hOn' : OnCtx env n (toVExprCtx (ctx ++ ctx')))
    (_ha : AgreesWithLean4Lean env n ctx e e' α) :
    AgreesWithLean4Lean env n (ctx ++ ctx') e e' α

axiom isType_through_adapter
    (env : VEnv) (n : Nat) (ctx : VCtx) (e α : VExpr)
    (_hWF : WFEnv env) (_hOn : OnCtx env n (toVExprCtx ctx))
    (_hCl : CtxClosed (toVExprCtx ctx))
    (_ha : AgreesWithLean4Lean env n ctx e e α) :
    ∃ u : VLevel, AgreesWithLean4Lean env n ctx α (VExpr.sort u) (VExpr.sort u)

example : toVExprCtx [] = ([] : List VExpr) := rfl
example (t : VExpr) :
    toVExprCtx [VLocalDecl.vlam t] = [t] := rfl
example (t v : VExpr) :
    toVExprCtx [VLocalDecl.vlet t v] = [t] := rfl

end PhysProof.Metatheory.Lean4LeanAdapter
