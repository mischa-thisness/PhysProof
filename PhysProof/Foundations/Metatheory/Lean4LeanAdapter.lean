import PhysProof.Foundations.Metatheory.VExpr
import PhysProof.ThirdParty.DeepMind.Lean4Lean.Metatheory
import PhysProof.Util.AssertPureKernel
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

def toDmLevel : VLevel → PhysProof.ThirdParty.DeepMind.Lean4Lean.VLevel
  | .zero => .zero
  | .succ l => .succ (toDmLevel l)
  | .max l₁ l₂ => .max (toDmLevel l₁) (toDmLevel l₂)
  | .imax l₁ l₂ => .imax (toDmLevel l₁) (toDmLevel l₂)
  | .param i => .param i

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

def toDmExpr : VExpr → PhysProof.ThirdParty.DeepMind.Lean4Lean.VExpr
  | .bvar i => .bvar i
  | .sort u => .sort (toDmLevel u)
  | .const c us => .const c (us.map toDmLevel)
  | .app f a => .app (toDmExpr f) (toDmExpr a)
  | .lam A e => .lam (toDmExpr A) (toDmExpr e)
  | .forallE A B => .forallE (toDmExpr A) (toDmExpr B)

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

def toDmConst (c : VConstant) : PhysProof.ThirdParty.DeepMind.Lean4Lean.VConstant :=
  ⟨c.uvars, toDmExpr c.type⟩

def ofDmDefEq (d : PhysProof.ThirdParty.DeepMind.Lean4Lean.VDefEq) : VDefEq :=
  ⟨d.uvars, ofDmExpr d.lhs, ofDmExpr d.rhs, ofDmExpr d.type⟩

def toDmEnv (env : VEnv) : PhysProof.ThirdParty.DeepMind.Lean4Lean.VEnv where
  constants n := (env.constants n).map (Option.map toDmConst)
  defeqs := { d | env.defeqs (ofDmDefEq d) }

def toDmCtx (Γ : List VExpr) : List PhysProof.ThirdParty.DeepMind.Lean4Lean.VExpr :=
  Γ.map toDmExpr

theorem closed_iff_dm_closedN (e : VExpr) (n : Nat) :
    e.Closed n ↔ (toDmExpr e).ClosedN n := by
  induction e generalizing n with
  | bvar _ => rfl
  | sort _ => rfl
  | const _ _ => rfl
  | app f a ihf iha => exact and_congr (ihf n) (iha n)
  | lam A e ihA ihe => exact and_congr (ihA n) (ihe (n + 1))
  | forallE A B ihA ihB => exact and_congr (ihA n) (ihB (n + 1))

theorem ctxClosed_to_dm {Γ : List VExpr} (h : CtxClosed Γ) :
    PhysProof.ThirdParty.DeepMind.Lean4Lean.CtxClosed (toDmCtx Γ) := by
  induction h with
  | nil => exact .nil
  | cons A Γ hA _ ih =>
    refine .cons ih ?_
    simp only [List.length_map]
    exact (closed_iff_dm_closedN A Γ.length).mp hA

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

def OnCtx (env : VEnv) (n : Nat) (Γ : List VExpr) : Prop :=
  (toDmEnv env).OnCtx n (toDmCtx Γ)

def WFEnv (env : VEnv) : Prop :=
  (toDmEnv env).Ordered

theorem onCtx_ctxClosed {env : VEnv} {n : Nat} {Γ : List VExpr}
    (hWF : WFEnv env) (hOn : OnCtx env n Γ) : CtxClosed Γ :=
  ctxClosed_of_dm (PhysProof.ThirdParty.DeepMind.Lean4Lean.VEnv.OnCtx.ctxClosed hWF hOn)

def AgreesWithLean4Lean
    (env : VEnv) (n : Nat) (ctx : VCtx) (e e' α : VExpr) : Prop :=
  (toDmEnv env).IsDefEq n (toDmCtx (toVExprCtx ctx)) (toDmExpr e) (toDmExpr e') (toDmExpr α)

axiom uniq_through_adapter
    (env : VEnv) (n : Nat) (ctx : VCtx) (e α β : VExpr)
    (_hWF : WFEnv env) (_hOn : OnCtx env n (toVExprCtx ctx))
    (_hCl : CtxClosed (toVExprCtx ctx))
    (_ha : AgreesWithLean4Lean env n ctx e e α)
    (_hb : AgreesWithLean4Lean env n ctx e e β) :
    ∃ u : VLevel, AgreesWithLean4Lean env n ctx α β (VExpr.sort u)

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

theorem closedN'_through_adapter
    (env : VEnv) (n : Nat) (ctx : VCtx) (e e' α : VExpr)
    (hWF : WFEnv env) (_hOn : OnCtx env n (toVExprCtx ctx))
    (hCl : CtxClosed (toVExprCtx ctx))
    (ha : AgreesWithLean4Lean env n ctx e e' α) :
    e.Closed ctx.length ∧ e'.Closed ctx.length ∧ α.Closed ctx.length :=
  closedN'_of_ctxClosed env n ctx e e' α hWF hCl ha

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

theorem weakN_through_adapter
    (env : VEnv) (n : Nat) (ctx ctx' : VCtx) (e e' α : VExpr)
    (hWF : WFEnv env) (_hOn : OnCtx env n (toVExprCtx ctx))
    (hCl : CtxClosed (toVExprCtx ctx))
    (_hOn' : OnCtx env n (toVExprCtx (ctx ++ ctx')))
    (ha : AgreesWithLean4Lean env n ctx e e' α) :
    AgreesWithLean4Lean env n (ctx ++ ctx') e e' α :=
  weakN_of_ctxClosed env n ctx ctx' e e' α hWF hCl ha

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

example : toVExprCtx [] = ([] : List VExpr) := rfl
example (t : VExpr) :
    toVExprCtx [VLocalDecl.vlam t] = [t] := rfl
example (t v : VExpr) :
    toVExprCtx [VLocalDecl.vlet t v] = [t] := rfl

assert_pure_kernel PhysProof.Metatheory.Lean4LeanAdapter.closedN'_through_adapter
assert_pure_kernel PhysProof.Metatheory.Lean4LeanAdapter.weakN_through_adapter
assert_pure_kernel PhysProof.Metatheory.Lean4LeanAdapter.isType_through_adapter

end PhysProof.Metatheory.Lean4LeanAdapter
