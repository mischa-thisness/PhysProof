import PhysProof.Linter
import PhysProof.ThirdParty.DeepMind.Lean4Lean.Typing
import PhysProof.Foundations.Metatheory.VerifiedTypeInferenceLevels
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! Verified type inference core — A fuel-indexed inferrer, weak head normaliser and conversion test (beta, eta, proof irrelevance, levels) that is sound for the Lean4Lean typing judgement. -/

namespace PhysProof.Metatheory.VerifiedInference

open PhysProof.ThirdParty.DeepMind.Lean4Lean

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure Ops where
  infer : List VExpr → VExpr → Option VExpr
  whnf : List VExpr → VExpr → Option (VExpr × VExpr)
  eq : List VExpr → VExpr → VExpr → Option VExpr

structure Ops.Sound (E : VEnv) (n : Nat) (R : Ops) : Prop where
  infer : ∀ {Γ e T}, R.infer Γ e = some T → E.HasType n Γ e T
  whnf : ∀ {Γ e r}, R.whnf Γ e = some r → E.IsDefEq n Γ e r.1 r.2
  eq : ∀ {Γ a b T}, R.eq Γ a b = some T → E.IsDefEq n Γ a b T

def asSort : VExpr → Option VLevel
  | .sort l => some l
  | _ => none

theorem asSort_eq {e : VExpr} {l : VLevel} (h : asSort e = some l) : e = .sort l := by
  cases e <;> cases h
  rfl

def asPi : VExpr → Option (VExpr × VExpr)
  | .forallE A B => some (A, B)
  | _ => none

theorem asPi_eq {e : VExpr} {p : VExpr × VExpr} (h : asPi e = some p) :
    e = .forallE p.1 p.2 := by
  cases e <;> cases h
  rfl

def asLam : VExpr → Option (VExpr × VExpr)
  | .lam A e => some (A, e)
  | _ => none

theorem asLam_eq {e : VExpr} {p : VExpr × VExpr} (h : asLam e = some p) :
    e = .lam p.1 p.2 := by
  cases e <;> cases h
  rfl

namespace Ops

def toSort (R : Ops) (Γ : List VExpr) (T : VExpr) : Option VLevel :=
  match asSort T with
  | some l => some l
  | none => (R.whnf Γ T).bind fun r =>
      (asSort r.1).bind fun l => (asSort r.2).map fun _ => l

def reduceType (R : Ops) (Γ : List VExpr) (T : VExpr) : Option VExpr :=
  (R.whnf Γ T).bind fun r => (R.toSort Γ r.2).map fun _ => r.1

def toPi (R : Ops) (Γ : List VExpr) (T : VExpr) : Option (VExpr × VExpr) :=
  match asPi T with
  | some p => some p
  | none => (R.reduceType Γ T).bind asPi

def conv (R : Ops) (Γ : List VExpr) (A B : VExpr) : Bool :=
  decide (A = B) ||
    match R.eq Γ A B with
    | some T => (R.toSort Γ T).isSome
    | none => false

end Ops

section Soundness

variable {E : VEnv} {n : Nat} {R : Ops} {Γ : List VExpr}

def TyEq (E : VEnv) (n : Nat) (Γ : List VExpr) (A B : VExpr) : Prop :=
  A = B ∨ ∃ l, E.IsDefEq n Γ A B (.sort l)

theorem TyEq.cast {A B e e' : VExpr} (h : TyEq E n Γ A B) (he : E.IsDefEq n Γ e e' A) :
    E.IsDefEq n Γ e e' B := by
  rcases h with rfl | ⟨l, hl⟩
  · exact he
  · exact .defeqDF hl he

theorem Ops.Sound.toSort (hR : R.Sound E n) {T : VExpr}
    {l : VLevel} (h : R.toSort Γ T = some l) : TyEq E n Γ T (.sort l) := by
  unfold Ops.toSort at h
  split at h
  · rename_i l' hl
    cases h
    exact .inl (asSort_eq hl)
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨r, hr, l', hl', s, hs, rfl⟩ := h
    have := hR.whnf hr
    rw [asSort_eq hl', asSort_eq hs] at this
    exact .inr ⟨_, this⟩

theorem Ops.Sound.reduceType (hR : R.Sound E n)
    {T T' : VExpr} (h : R.reduceType Γ T = some T') : TyEq E n Γ T T' := by
  simp only [Ops.reduceType, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨r, hr, l, hl, rfl⟩ := h
  have h1 := hR.whnf hr
  exact .inr ⟨l, (hR.toSort hl).cast h1⟩

theorem Ops.Sound.toPi (hR : R.Sound E n) {T : VExpr}
    {p : VExpr × VExpr} (h : R.toPi Γ T = some p) :
    TyEq E n Γ T (.forallE p.1 p.2) := by
  unfold Ops.toPi at h
  split at h
  · rename_i q hq
    cases h
    exact .inl (asPi_eq hq)
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨T', hT', hp⟩ := h
    rw [← asPi_eq hp]
    exact hR.reduceType hT'

theorem Ops.Sound.conv (hR : R.Sound E n) {A B : VExpr} (h : R.conv Γ A B = true) :
    TyEq E n Γ A B := by
  simp only [Ops.conv, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact .inl h
  · split at h
    · rename_i T hT
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp h
      have h1 := hR.eq hT
      exact .inr ⟨l, (hR.toSort hl).cast h1⟩
    · cases h

end Soundness

def lookupVar : List VExpr → Nat → Option VExpr
  | [], _ => none
  | A :: _, 0 => some A.lift
  | _ :: Γ, i + 1 => (lookupVar Γ i).map VExpr.lift

theorem lookupVar_sound : ∀ {Γ : List VExpr} {i : Nat} {A : VExpr},
    lookupVar Γ i = some A → Lookup Γ i A
  | [], _, _, h => by cases h
  | A :: _, 0, _, h => by
    cases h
    exact .zero
  | _ :: Γ, i + 1, _, h => by
    simp only [lookupVar, Option.map_eq_some_iff] at h
    obtain ⟨B, hB, rfl⟩ := h
    exact .succ (lookupVar_sound hB)

def levelsEq (n : Nat) : List VLevel → List VLevel → Bool
  | [], [] => true
  | a :: as, b :: bs => levelEq n a b && levelsEq n as bs
  | _, _ => false

theorem levelsEq_sound {n : Nat} : ∀ {as bs : List VLevel},
    levelsEq n as bs = true → List.Forall₂ VLevel.Equiv as bs
  | [], [], _ => .nil
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: as, b :: bs, h => by
    simp only [levelsEq, Bool.and_eq_true] at h
    exact .cons (levelEq_sound h.1) (levelsEq_sound h.2)

def inferWith (E : VEnv) (n : Nat) (R : Ops) : List VExpr → VExpr → Option VExpr
  | Γ, .bvar i => lookupVar Γ i
  | _, .sort u => if wfLevel n u then some (.sort (.succ u)) else none
  | _, .const c us =>
    match E.constants c with
    | some (some ci) =>
      if us.all (wfLevel n) && decide (us.length = ci.uvars) then some (ci.type.instL us) else none
    | _ => none
  | Γ, .app f a =>
    (inferWith E n R Γ f).bind fun F => (R.toPi Γ F).bind fun p =>
      (inferWith E n R Γ a).bind fun A => if R.conv Γ A p.1 then some (p.2.inst a 0) else none
  | Γ, .lam A e =>
    (inferWith E n R Γ A).bind fun S => (R.toSort Γ S).bind fun _ =>
      (inferWith E n R (A :: Γ) e).map fun B => .forallE A B
  | Γ, .forallE A B =>
    (inferWith E n R Γ A).bind fun S => (R.toSort Γ S).bind fun l =>
      (inferWith E n R (A :: Γ) B).bind fun S' => (R.toSort (A :: Γ) S').map fun l' =>
        .sort (.imax l l')

theorem hasType_const {E : VEnv} {n : Nat} {Γ : List VExpr} {c : Lean.Name} {ci : VConstant}
    {us vs : List VLevel} (hc : E.constants c = some (some ci))
    (hu : us.all (wfLevel n) = true) (hv : vs.all (wfLevel n) = true)
    (hl : us.length = ci.uvars) (h : List.Forall₂ VLevel.Equiv us vs) :
    E.IsDefEq n Γ (.const c us) (.const c vs) (ci.type.instL us) := by
  simp only [List.all_eq_true, wfLevel_iff] at hu hv
  exact .constDF hc hu hv hl h

theorem inferWith_sound {E : VEnv} {n : Nat} {R : Ops} (hR : R.Sound E n)
    (e : VExpr) : ∀ {Γ : List VExpr} {T : VExpr}, inferWith E n R Γ e = some T →
      E.HasType n Γ e T := by
  induction e with
  | bvar i => exact fun h => .bvar (lookupVar_sound h)
  | sort u =>
    intro Γ T h
    simp only [inferWith] at h
    split at h
    · rename_i hu
      cases h
      have hw := (wfLevel_iff n u).mp hu
      exact .sortDF hw hw (.refl u)
    · cases h
  | const c us =>
    intro Γ T h
    simp only [inferWith] at h
    split at h
    · rename_i ci hc
      split at h
      · rename_i hu
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
        exact hasType_const hc hu.1 hu.1 hu.2 (List.forall₂_same.mpr fun l _ => .refl l)
      · cases h
    · cases h
  | app f a ihf iha =>
    intro Γ T h
    simp only [inferWith, Option.bind_eq_some_iff] at h
    obtain ⟨F, hF, p, hp, A, hA, h⟩ := h
    split at h
    · rename_i hc
      cases h
      have h1 := ihf hF
      have h2 := iha hA
      exact .appDF ((hR.toPi hp).cast h1)
        ((hR.conv hc).cast h2)
    · cases h
  | lam A e ihA ihe =>
    intro Γ T h
    simp only [inferWith, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨S, hS, l, hl, B, hB, rfl⟩ := h
    have h1 := ihA hS
    have h2 := (hR.toSort hl).cast h1
    exact .lamDF h2 (ihe hB)
  | forallE A B ihA ihB =>
    intro Γ T h
    simp only [inferWith, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨S, hS, l, hl, S', hS', l', hl', rfl⟩ := h
    have h1 := ihA hS
    have h2 := (hR.toSort hl).cast h1
    have h3 := ihB hS'
    exact .forallEDF h2 ((hR.toSort hl').cast h3)

def betaStep (E : VEnv) (n : Nat) (R : Ops) (Γ : List VExpr) (f a A T : VExpr) :
    Option VExpr :=
  (asLam f).bind fun q => (inferWith E n R Γ q.1).bind fun S => (R.toSort Γ S).bind fun _ =>
    (inferWith E n R (q.1 :: Γ) q.2).bind fun C =>
      if R.conv Γ A q.1 && R.conv Γ (C.inst a 0) T then some (q.2.inst a 0) else none

theorem betaStep_sound {E : VEnv} {n : Nat} {R : Ops} (hR : R.Sound E n)
    {Γ : List VExpr} {f a A T r : VExpr} (ha : E.HasType n Γ a A)
    (h : betaStep E n R Γ f a A T = some r) : E.IsDefEq n Γ (.app f a) r T := by
  simp only [betaStep, Option.bind_eq_some_iff] at h
  obtain ⟨q, hq, S, hS, l, hl, C, hC, h⟩ := h
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true] at hc
    have h1 := inferWith_sound hR _ hS
    have h2 := (hR.toSort hl).cast h1
    have h3 := inferWith_sound hR _ hC
    have h4 := (hR.conv hc.1).cast ha
    have h5 := VEnv.IsDefEq.beta h3 h4
    rw [asLam_eq hq]
    exact (hR.conv hc.2).cast h5
  · cases h

def continueWith (R : Ops) (Γ : List VExpr) (e T : VExpr) : VExpr :=
  match R.whnf Γ e with
  | some r => if R.conv Γ r.2 T then r.1 else e
  | none => e

theorem continueWith_sound {E : VEnv} {n : Nat} {R : Ops} (hR : R.Sound E n)
    {Γ : List VExpr} {e e' T : VExpr} (h : E.IsDefEq n Γ e e' T) :
    E.IsDefEq n Γ e (continueWith R Γ e' T) T := by
  unfold continueWith
  split
  · rename_i r hr
    split
    · rename_i hc
      have h1 := hR.whnf hr
      exact .trans h ((hR.conv hc).cast h1)
    · exact h
  · exact h

def whnfWith (E : VEnv) (n : Nat) (R : Ops) (Γ : List VExpr) : VExpr → Option (VExpr × VExpr)
  | .app f a =>
    (whnfWith E n R Γ f).bind fun s => (R.toPi Γ s.2).bind fun p =>
      (inferWith E n R Γ a).bind fun A =>
        if R.conv Γ A p.1 then
          match betaStep E n R Γ s.1 a A (p.2.inst a 0) with
          | some r => some (continueWith R Γ r (p.2.inst a 0), p.2.inst a 0)
          | none => some (.app s.1 a, p.2.inst a 0)
        else none
  | e => (inferWith E n R Γ e).map fun T => (e, T)

theorem whnfWith_sound {E : VEnv} {n : Nat} {R : Ops} (hR : R.Sound E n)
    {Γ : List VExpr} (e : VExpr) : ∀ {r : VExpr × VExpr},
      whnfWith E n R Γ e = some r → E.IsDefEq n Γ e r.1 r.2 := by
  induction e with
  | app f a ihf _ =>
    intro r h
    simp only [whnfWith, Option.bind_eq_some_iff] at h
    obtain ⟨s, hs, p, hp, A, hA, h⟩ := h
    have h1 := ihf hs
    have h2 := (hR.toPi hp).cast h1
    have ha := inferWith_sound hR _ hA
    split at h
    · rename_i hc
      have h3 := (hR.conv hc).cast ha
      have h4 := VEnv.IsDefEq.appDF h2 h3
      split at h
      · rename_i t ht
        cases h
        exact continueWith_sound hR (.trans h4 (betaStep_sound hR ha ht))
      · cases h
        exact h4
    · cases h
  | _ =>
    intro r h
    simp only [whnfWith, Option.map_eq_some_iff] at h
    obtain ⟨T, hT, rfl⟩ := h
    exact inferWith_sound hR _ hT

def congrWith (E : VEnv) (n : Nat) (R : Ops) (Γ : List VExpr) : VExpr → VExpr → Option VExpr
  | .sort u, .sort v =>
    if wfLevel n u && wfLevel n v && levelEq n u v then some (.sort (.succ u)) else none
  | .const c us, .const d vs =>
    match E.constants c with
    | some (some ci) =>
      if decide (c = d) && us.all (wfLevel n) && vs.all (wfLevel n) &&
          decide (us.length = ci.uvars) && levelsEq n us vs then
        some (ci.type.instL us)
      else none
    | _ => none
  | .app f a, .app g b =>
    (R.eq Γ f g).bind fun F => (R.toPi Γ F).bind fun p => (R.eq Γ a b).bind fun A =>
      if R.conv Γ A p.1 then some (p.2.inst a 0) else none
  | .lam A e, .lam B d =>
    (R.eq Γ A B).bind fun S => (R.toSort Γ S).bind fun _ =>
      (R.eq (A :: Γ) e d).map fun C => .forallE A C
  | .forallE A C, .forallE B D =>
    (R.eq Γ A B).bind fun S => (R.toSort Γ S).bind fun l =>
      (R.eq (A :: Γ) C D).bind fun S' => (R.toSort (A :: Γ) S').map fun l' => .sort (.imax l l')
  | _, _ => none

theorem congrWith_sound {E : VEnv} {n : Nat} {R : Ops} (hR : R.Sound E n)
    {Γ : List VExpr} {a b T : VExpr} (h : congrWith E n R Γ a b = some T) :
    E.IsDefEq n Γ a b T := by
  unfold congrWith at h
  split at h
  · split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, wfLevel_iff] at hc
      exact .sortDF hc.1.1 hc.1.2 (levelEq_sound hc.2)
    · cases h
  · split at h
    · rename_i ci hci
      split at h
      · rename_i hc
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨⟨rfl, hu⟩, hv⟩, hl⟩, he⟩ := hc
        exact hasType_const hci hu hv hl (levelsEq_sound he)
      · cases h
    · cases h
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨F, hF, p, hp, A, hA, h⟩ := h
    split at h
    · rename_i hc
      cases h
      have h1 := hR.eq hF
      have h2 := hR.eq hA
      exact .appDF ((hR.toPi hp).cast h1)
        ((hR.conv hc).cast h2)
    · cases h
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨S, hS, l, hl, C, hC, rfl⟩ := h
    have h1 := hR.eq hS
    have h2 := (hR.toSort hl).cast h1
    exact .lamDF h2 (hR.eq hC)
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨S, hS, l, hl, S', hS', l', hl', rfl⟩ := h
    have h1 := hR.eq hS
    have h2 := (hR.toSort hl).cast h1
    have h3 := hR.eq hS'
    exact .forallEDF h2 ((hR.toSort hl').cast h3)
  · cases h

def reduceEq (E : VEnv) (n : Nat) (R : Ops) (Γ : List VExpr) (a b : VExpr) : Option VExpr :=
  (whnfWith E n R Γ a).bind fun r => (whnfWith E n R Γ b).bind fun s =>
    if r.1 = a ∧ s.1 = b then none
    else (R.eq Γ r.1 s.1).bind fun T =>
      if R.conv Γ r.2 T && R.conv Γ s.2 T then some T else none

theorem reduceEq_sound {E : VEnv} {n : Nat} {R : Ops} (hR : R.Sound E n)
    {Γ : List VExpr} {a b T : VExpr} (h : reduceEq E n R Γ a b = some T) :
    E.IsDefEq n Γ a b T := by
  simp only [reduceEq, Option.bind_eq_some_iff] at h
  obtain ⟨r, hr, s, hs, h⟩ := h
  split at h
  · cases h
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨T', hT, h⟩ := h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true] at hc
      have h1 := whnfWith_sound hR a hr
      have h2 := whnfWith_sound hR b hs
      exact .trans ((hR.conv hc.1).cast h1)
        (.trans (hR.eq hT) (.symm ((hR.conv hc.2).cast h2)))
    · cases h

def etaEq (E : VEnv) (n : Nat) (R : Ops) (Γ : List VExpr) (a b : VExpr) : Option VExpr :=
  (asLam a).bind fun _ => (inferWith E n R Γ b).bind fun T => (R.toPi Γ T).bind fun p =>
    (R.eq Γ a (.lam p.1 (.app b.lift (.bvar 0)))).bind fun T' =>
      if R.conv Γ T' (.forallE p.1 p.2) then some (.forallE p.1 p.2) else none

theorem etaEq_sound {E : VEnv} {n : Nat} {R : Ops} (hR : R.Sound E n)
    {Γ : List VExpr} {a b T : VExpr} (h : etaEq E n R Γ a b = some T) :
    E.IsDefEq n Γ a b T := by
  simp only [etaEq, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, S, hS, p, hp, T', hT', h⟩ := h
  split at h
  · rename_i hc
    cases h
    have h1 := inferWith_sound hR b hS
    have h2 := (hR.toPi hp).cast h1
    have h3 := hR.eq hT'
    exact .trans ((hR.conv hc).cast h3) (.eta h2)
  · cases h

def proofEq (E : VEnv) (n : Nat) (R : Ops) (Γ : List VExpr) (a b : VExpr) : Option VExpr :=
  (inferWith E n R Γ a).bind fun P => (inferWith E n R Γ b).bind fun Q =>
    (R.infer Γ P).bind fun S => (R.toSort Γ S).bind fun l =>
      if wfLevel n l && levelEq n l .zero && R.conv Γ Q P then some P else none

theorem proofEq_sound {E : VEnv} {n : Nat} {R : Ops} (hR : R.Sound E n)
    {Γ : List VExpr} {a b T : VExpr} (h : proofEq E n R Γ a b = some T) :
    E.IsDefEq n Γ a b T := by
  simp only [proofEq, Option.bind_eq_some_iff] at h
  obtain ⟨P, hP, Q, hQ, S, hS, l, hl, h⟩ := h
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true] at hc
    have h1 := inferWith_sound hR a hP
    have h2 := inferWith_sound hR b hQ
    have h3 := hR.infer hS
    have h4 := (hR.toSort hl).cast h3
    have h5 : E.IsDefEq n Γ (.sort l) (.sort .zero) (.sort (.succ l)) :=
      .sortDF ((wfLevel_iff n l).mp hc.1.1) (VLevel.wf_zero n) (levelEq_sound hc.1.2)
    exact .proofIrrel (.defeqDF h5 h4) h1 ((hR.conv hc.2).cast h2)
  · cases h

def eqWith (E : VEnv) (n : Nat) (R : Ops) (Γ : List VExpr) (a b : VExpr) : Option VExpr :=
  if a = b then inferWith E n R Γ a
  else (congrWith E n R Γ a b).or ((reduceEq E n R Γ a b).or ((etaEq E n R Γ a b).or
    ((etaEq E n R Γ b a).or (proofEq E n R Γ a b))))

theorem eqWith_sound {E : VEnv} {n : Nat} {R : Ops} (hR : R.Sound E n)
    {Γ : List VExpr} {a b T : VExpr} (h : eqWith E n R Γ a b = some T) :
    E.IsDefEq n Γ a b T := by
  unfold eqWith at h
  split at h
  · rename_i hab
    subst hab
    exact inferWith_sound hR a h
  · simp only [Option.or_eq_some_iff] at h
    rcases h with h | ⟨_, h | ⟨_, h | ⟨_, h | ⟨_, h⟩⟩⟩⟩
    · exact congrWith_sound hR h
    · exact reduceEq_sound hR h
    · exact etaEq_sound hR h
    · exact .symm (etaEq_sound hR h)
    · exact proofEq_sound hR h

def ops (E : VEnv) (n : Nat) : Nat → Ops
  | 0 => ⟨fun _ _ => none, fun _ _ => none, fun _ _ _ => none⟩
  | k + 1 => ⟨inferWith E n (ops E n k), whnfWith E n (ops E n k), eqWith E n (ops E n k)⟩

theorem ops_sound {E : VEnv} (n : Nat) : ∀ fuel, (ops E n fuel).Sound E n
  | 0 => { infer := (nomatch ·), whnf := (nomatch ·), eq := (nomatch ·) }
  | k + 1 =>
    have hR := ops_sound n k
    ⟨fun h => inferWith_sound hR _ h, fun h => whnfWith_sound hR _ h,
      fun h => eqWith_sound hR h⟩

assert_no_sorry ops_sound
assert_pure_kernel ops_sound

end PhysProof.Metatheory.VerifiedInference
