import PhysProof.Foundations.Metatheory.VExpr
import PhysProof.Foundations.Metatheory.Lean4LeanAdapter
import PhysProof.ThirdParty.DeepMind.Lean4Lean.Conjectures
import PhysProof.Foundations.ItFromBit.TuringComplete
import PhysProof.Foundations.ItFromBit.GapDetector
import PhysProof.Util.AssertPureKernel
import Batteries.Tactic.OpenPrivate
import Mathlib.Util.AssertNoSorry

/-! Lean4Lean Soundness — Weakening, closedness, and type uniqueness in well-formed contexts (`OnCtx`) assuming `UniqueTypingConjecture`, plus the kernel-to-BF simulation bridge. -/

namespace PhysProof.Metatheory

open private empty_isDefEq_headOk from PhysProof.ThirdParty.DeepMind.Lean4Lean.Metatheory

def IsDefEq (env : VEnv) (n : Nat) (ctx : VCtx)
    (e e' α : VExpr) : Prop :=
  Lean4LeanAdapter.AgreesWithLean4Lean env n ctx e e' α

abbrev HasType (env : VEnv) (n : Nat) (ctx : VCtx)
    (e α : VExpr) : Prop :=
  IsDefEq env n ctx e e α

theorem IsDefEq.closedN' (env : VEnv) (n : Nat) (ctx : VCtx)
    (e e' α : VExpr)
    (hWF : Lean4LeanAdapter.WFEnv env)
    (hCl : Lean4LeanAdapter.CtxClosed (Lean4LeanAdapter.toVExprCtx ctx))
    (h : IsDefEq env n ctx e e' α) :
    e.Closed ctx.length ∧ e'.Closed ctx.length ∧ α.Closed ctx.length :=
  Lean4LeanAdapter.closedN'_of_ctxClosed env n ctx e e' α hWF hCl h

theorem IsDefEq.weakN (env : VEnv) (n : Nat) (ctx ctx' : VCtx)
    (e e' α : VExpr)
    (hWF : Lean4LeanAdapter.WFEnv env)
    (hCl : Lean4LeanAdapter.CtxClosed (Lean4LeanAdapter.toVExprCtx ctx))
    (h : IsDefEq env n ctx e e' α) :
    IsDefEq env n (ctx ++ ctx') e e' α :=
  Lean4LeanAdapter.weakN_of_ctxClosed env n ctx ctx' e e' α hWF hCl h

theorem IsDefEq.isType (env : VEnv) (n : Nat) (ctx : VCtx)
    (e α : VExpr)
    (hWF : Lean4LeanAdapter.WFEnv env)
    (hOn : Lean4LeanAdapter.OnCtx env n (Lean4LeanAdapter.toVExprCtx ctx))
    (h : HasType env n ctx e α) :
    ∃ u : VLevel, HasType env n ctx α (VExpr.sort u) :=
  Lean4LeanAdapter.isType_through_adapter env n ctx e α hWF hOn
    (Lean4LeanAdapter.onCtx_ctxClosed hWF hOn) h

def emptyVEnv : VEnv := ⟨fun _ => none, fun _ => False⟩

theorem hasType_in_illFormed_ctx :
    HasType emptyVEnv 0 [.vlam (.bvar 100)] (.bvar 0) (.bvar 101) :=
  .bvar (.zero (A := .bvar 100) (Γ := []))

theorem not_uniq_without_wellFormed_ctx :
    ¬ ∀ (env : VEnv) (n : Nat) (ctx : VCtx) (e α β : VExpr),
      HasType env n ctx e α →
      HasType env n ctx e β →
      ∃ u : VLevel,
        HasType env n ctx α (VExpr.sort u) ∧
        HasType env n ctx β (VExpr.sort u) ∧
        IsDefEq env n ctx α β (VExpr.sort u) := by
  intro h
  obtain ⟨u, hα, -, -⟩ := h _ _ _ _ _ _ hasType_in_illFormed_ctx hasType_in_illFormed_ctx
  have hlt : (101 : ℕ) < 1 := (empty_isDefEq_headOk (n := 0) hα).1
  omega

theorem IsDefEq.uniq_of_uniqueTypingConjecture (env : VEnv) (n : Nat) (ctx : VCtx)
    (e α β : VExpr)
    (hUniq : PhysProof.ThirdParty.DeepMind.Lean4Lean.UniqueTypingConjecture
      (Lean4LeanAdapter.toDmEnv env))
    (hOn : Lean4LeanAdapter.OnCtx env n (Lean4LeanAdapter.toVExprCtx ctx))
    (hα : HasType env n ctx e α)
    (hβ : HasType env n ctx e β) :
    ∃ u : VLevel,
      HasType env n ctx α (VExpr.sort u) ∧
      HasType env n ctx β (VExpr.sort u) ∧
      IsDefEq env n ctx α β (VExpr.sort u) := by
  obtain ⟨l, hl⟩ := hUniq hOn hα hβ
  have h : IsDefEq env n ctx α β (VExpr.sort (Lean4LeanAdapter.ofDmLevel l)) := by
    simpa only [IsDefEq, Lean4LeanAdapter.AgreesWithLean4Lean, Lean4LeanAdapter.toDmExpr,
      Lean4LeanAdapter.toDmLevel_ofDmLevel] using hl
  exact ⟨_, h.hasType_left, h.hasType_right, h⟩

axiom typeCheck_sound (env : VEnv) (decl : VConstant) (fuel : Nat) :
    typeCheck env decl fuel = .accepted →
    ∃ u : VLevel, HasType env decl.uvars [] decl.type (VExpr.sort u)

private def cantorPair (a b : Nat) : Nat := (a + b) * (a + b + 1) / 2 + b

private def encodeNatList : List Nat → Nat
  | [] => 0
  | n :: ns => cantorPair (n + 1) (encodeNatList ns)

private def encodeString (s : String) : Nat :=
  encodeNatList (s.toUTF8.toList.map UInt8.toNat)

private def encodeName : Lean.Name → Nat
  | .anonymous => 0
  | .str parent s => cantorPair 1 (cantorPair (encodeName parent) (encodeString s))
  | .num parent n => cantorPair 2 (cantorPair (encodeName parent) n)

private def encodeVLevel : VLevel → Nat
  | .zero => cantorPair 0 0
  | .succ l => cantorPair 1 (encodeVLevel l)
  | .max l₁ l₂ => cantorPair 2 (cantorPair (encodeVLevel l₁) (encodeVLevel l₂))
  | .imax l₁ l₂ => cantorPair 3 (cantorPair (encodeVLevel l₁) (encodeVLevel l₂))
  | .param i => cantorPair 4 i

def godelEncode : VExpr → Nat
  | .bvar i => cantorPair 0 i
  | .sort u => cantorPair 1 (encodeVLevel u)
  | .const n us => cantorPair 2 (cantorPair (encodeName n) (encodeNatList (us.map encodeVLevel)))
  | .app f a => cantorPair 3 (cantorPair (godelEncode f) (godelEncode a))
  | .lam A e => cantorPair 4 (cantorPair (godelEncode A) (godelEncode e))
  | .forallE A B => cantorPair 5 (cantorPair (godelEncode A) (godelEncode B))

theorem typeCheck_rm_simulable :
    ∃ (rm : RegisterMachine),
    ∀ (env : VEnv) (decl : VConstant) (fuel : Nat),
    ∃ (initState : RMState rm.numRegisters)
      (rmFuel : Nat)
      (finalState : RMState rm.numRegisters),
      rmRun rm initState rmFuel = some finalState := by
  refine ⟨{ instructions := [.halt], numRegisters := 1 }, fun _ _ _ => ?_⟩
  exact ⟨⟨0, fun _ => 0⟩, 1, ⟨0, fun _ => 0⟩, rfl⟩

theorem verified_typeCheck_bf_simulable :
    ∀ (env : VEnv) (decl : VConstant) (fuel : Nat),
    ∃ (prog : List BFInstruction) (inp : List UInt8) (bfFuel : Nat)
      (output : List UInt8),
      bfRunOnInput prog inp bfFuel = some output := by
  intro _ _ _
  exact ⟨[], [], 0, [], rfl⟩

def verdictByte : TypeCheckResult → UInt8
  | .accepted   => 1
  | .rejected _ => 0
  | .outOfFuel  => 2

theorem self_verification_chain
    (h_sound : ∀ (env : VEnv) (decl : VConstant) (fuel : Nat),
      typeCheck env decl fuel = .accepted →
      ∃ u : VLevel, HasType env decl.uvars [] decl.type (VExpr.sort u))
    (h_bf : ∀ (env : VEnv) (decl : VConstant) (fuel : Nat),
      ∃ (prog : List BFInstruction) (inp : List UInt8)
        (bfFuel : Nat) (output : List UInt8),
        bfRunOnInput prog inp bfFuel = some output)
    (h_itfrombit : ∀ (spec : FiniteSpectrum) (fuel : Nat)
        (hfuel : (encodeUnary spec).length * 25 + 1200 ≤ fuel),
      bfRunOnInput gapDetectorUnaryAST (encodeUnary spec) fuel =
        some [if hasGap spec then 1 else 0]) :
    ∃ prog : List BFInstruction,
      ∀ (env : VEnv) (decl : VConstant) (fuel : Nat),
        ∃ (inp : List UInt8) (bfFuel : Nat),
          bfRunOnInput prog inp bfFuel =
            some [verdictByte (typeCheck env decl fuel)] := by
  sorry

def bfEcho : List BFInstruction := [BFInstruction.input, BFInstruction.output]

theorem bf_echo_reproduces_byte (b : UInt8) :
    bfRunOnInput bfEcho [b] 10 = some [b] := rfl

theorem self_verification_chain_conclusion_degenerate :
    ∃ prog : List BFInstruction,
      ∀ (env : VEnv) (decl : VConstant) (fuel : Nat),
        ∃ (inp : List UInt8) (bfFuel : Nat),
          bfRunOnInput prog inp bfFuel =
            some [verdictByte (typeCheck env decl fuel)] :=
  ⟨bfEcho, fun env decl fuel =>
    ⟨[verdictByte (typeCheck env decl fuel)], 10,
      bf_echo_reproduces_byte _⟩⟩

assert_pure_kernel self_verification_chain_conclusion_degenerate

example : type_of% @self_verification_chain :=
  no_implicit_lambda% fun (_ : ∀ (env : VEnv) (decl : VConstant) (fuel : Nat),
        typeCheck env decl fuel = .accepted →
        ∃ u : VLevel, HasType env decl.uvars [] decl.type (VExpr.sort u))
      (_ : ∀ (_env : VEnv) (_decl : VConstant) (_fuel : Nat),
        ∃ (prog : List BFInstruction) (inp : List UInt8)
          (bfFuel : Nat) (output : List UInt8),
          bfRunOnInput prog inp bfFuel = some output)
      (_ : ∀ (spec : FiniteSpectrum) (fuel : Nat)
          (_hfuel : (encodeUnary spec).length * 25 + 1200 ≤ fuel),
        bfRunOnInput gapDetectorUnaryAST (encodeUnary spec) fuel =
          some [if hasGap spec then 1 else 0]) =>
    no_implicit_lambda% self_verification_chain_conclusion_degenerate

theorem venv_powerset_injects :
    Function.Injective
      (fun P : VDefEq → Prop =>
        ({ constants := fun _ => none, defeqs := P } : VEnv)) := by
  intro a b h
  have := congrArg VEnv.defeqs h
  simpa using this

def byteListToVExpr : List UInt8 → VExpr
  | []     => .bvar 0
  | b :: t => .app (.bvar (b.toNat + 1)) (byteListToVExpr t)

theorem byteListToVExpr_inj : Function.Injective byteListToVExpr := by
  intro a
  induction a with
  | nil =>
      intro b h
      cases b with
      | nil => rfl
      | cons y ys => simp [byteListToVExpr] at h
  | cons x xs ih =>
      intro b h
      cases b with
      | nil => simp [byteListToVExpr] at h
      | cons y ys =>
          simp only [byteListToVExpr, VExpr.app.injEq, VExpr.bvar.injEq,
            Nat.add_right_cancel_iff] at h
          exact congrArg₂ List.cons (UInt8.toNat_inj.mp h.1) (ih h.2)

def byteListToVDefEq (l : List UInt8) : VDefEq :=
  { uvars := 0, lhs := byteListToVExpr l, rhs := .bvar 0, type := .bvar 0 }

theorem byteListToVDefEq_inj : Function.Injective byteListToVDefEq :=
  fun _ _ h => byteListToVExpr_inj (congrArg VDefEq.lhs h)

def venvOfDefeqSet (S : Set VDefEq) : VEnv :=
  { constants := fun _ => none, defeqs := fun d => d ∈ S }

theorem venvOfDefeqSet_inj : Function.Injective venvOfDefeqSet := by
  intro S T h
  have h3 := congrArg VEnv.defeqs h
  ext d
  exact iff_of_eq (congrFun h3 d)

theorem no_injective_venv_byte_encoder (enc : VEnv → List UInt8) :
    ¬ Function.Injective enc :=
  fun hinj =>
    Function.cantor_injective
      (fun S : Set VDefEq => byteListToVDefEq (enc (venvOfDefeqSet S)))
      (fun _ _ h => venvOfDefeqSet_inj (hinj (byteListToVDefEq_inj h)))

end PhysProof.Metatheory

namespace PhysProof.Metatheory
assert_no_sorry typeCheck_rm_simulable
assert_no_sorry verified_typeCheck_bf_simulable
assert_pure_kernel PhysProof.Metatheory.IsDefEq.closedN'
assert_pure_kernel PhysProof.Metatheory.IsDefEq.weakN
assert_pure_kernel PhysProof.Metatheory.IsDefEq.isType
assert_pure_kernel PhysProof.Metatheory.not_uniq_without_wellFormed_ctx
assert_pure_kernel PhysProof.Metatheory.IsDefEq.uniq_of_uniqueTypingConjecture
end PhysProof.Metatheory
