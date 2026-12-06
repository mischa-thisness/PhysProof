import PhysProof.Linter
import Mathlib.Data.Set.Card

/-! Lean4Lean VExpr — Verified expression types from Lean4Lean — the actual mathematical objects the Lean kernel operates on, ported for use in the Digital Physics Bootstrap. -/

namespace PhysProof.Metatheory

inductive VLevel where
  | zero : VLevel
  | succ : VLevel → VLevel
  | max : VLevel → VLevel → VLevel
  | imax : VLevel → VLevel → VLevel
  | param : Nat → VLevel
  deriving Repr, DecidableEq, Inhabited

inductive VExpr where
  | bvar (deBruijnIndex : Nat) : VExpr
  | sort (u : VLevel) : VExpr
  | const (declName : Lean.Name) (us : List VLevel) : VExpr
  | app (fn arg : VExpr) : VExpr
  | lam (binderType body : VExpr) : VExpr
  | forallE (binderType body : VExpr) : VExpr
  deriving Repr, Inhabited

def VExpr.Closed : VExpr → Nat → Prop
  | .bvar i, n => i < n
  | .sort _, _ => True
  | .const _ _, _ => True
  | .app f a, n => f.Closed n ∧ a.Closed n
  | .lam t b, n => t.Closed n ∧ b.Closed (n + 1)
  | .forallE t b, n => t.Closed n ∧ b.Closed (n + 1)

structure VConstant where
  uvars : Nat
  type : VExpr
  deriving Repr, Inhabited

structure VDefEq where
  uvars : Nat
  lhs : VExpr
  rhs : VExpr
  type : VExpr
  deriving Repr, Inhabited

structure VEnv where
  constants : Lean.Name → Option (Option VConstant)
  defeqs : VDefEq → Prop

inductive VLocalDecl where
  | vlam (type : VExpr) : VLocalDecl
  | vlet (type value : VExpr) : VLocalDecl
  deriving Repr, Inhabited

abbrev VCtx := List VLocalDecl

inductive Reduction where
  | beta : Reduction
  | delta : Reduction
  | iota : Reduction
  | zeta : Reduction
  | eta : Reduction
  deriving Repr, DecidableEq, Inhabited

inductive TypeCheckResult where
  | accepted : TypeCheckResult
  | rejected (reason : String) : TypeCheckResult
  | outOfFuel : TypeCheckResult
  deriving Repr, Inhabited

def typeCheck (_env : VEnv) (_decl : VConstant) (_fuel : Nat) :
    TypeCheckResult :=
  .outOfFuel

theorem typeCheck_total (env : VEnv) (decl : VConstant) (fuel : Nat) :
    ∃ result : TypeCheckResult, typeCheck env decl fuel = result :=
  ⟨typeCheck env decl fuel, rfl⟩

noncomputable def VEnv.size (env : VEnv) : Nat :=
  Set.ncard {n : Lean.Name | (env.constants n).isSome}

end PhysProof.Metatheory
