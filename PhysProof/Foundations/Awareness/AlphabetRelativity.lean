import PhysProof.Foundations.Awareness.Core
import PhysProof.Foundations.Awareness.RichWitness
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! A1 alphabet-relativity — execution, not expression — A1 alphabetization-closure carries an undeclared parameter — the alphabet is a FIELD of PhysicalAwareSystem. -/

set_option linter.style.longLine false

namespace PhysProof.Awareness.AlphabetRelativity

open PhysicalAwareSystem

def Closure {P : PhysicalSystem} {A : DiscreteAlphabet}
    (g : Alphabetizer P A) : Prop :=
  ∃ code : List A.sym, ∀ p : P.state, g.interp code (g.enc p) = g.f p

theorem closure_iff_alphabetizationClosure (S : PhysicalAwareSystem) :
    Closure S.f ↔ AlphabetizationClosure S := Iff.rfl

private lemma map_retract {A B : Type} (σ : A → B) (ρ : B → A)
    (hρσ : ∀ a, ρ (σ a) = a) : ∀ l : List A, (l.map σ).map ρ = l := by
  intro l
  induction l with
  | nil => rfl
  | cons a t ih => simp [hρσ a, ih]

private lemma map_cancel {A B : Type} (σ : A → B) (ρ : B → A)
    (hρσ : ∀ a, ρ (σ a) = a) {l₁ l₂ : List A}
    (h : l₁.map σ = l₂.map σ) : l₁ = l₂ := by
  have h' := congrArg (fun l => List.map ρ l) h
  simpa [map_retract σ ρ hρσ] using h'

def pushforward {P : PhysicalSystem} {A B : DiscreteAlphabet}
    (g : Alphabetizer P A) (σ : A.sym → B.sym) (ρ : B.sym → A.sym) :
    Alphabetizer P B where
  interp := fun c x => (g.interp (c.map ρ) (x.map ρ)).map σ
  enc := fun p => (g.enc p).map σ
  f := fun p => (g.f p).map σ

theorem closure_iff_pushforward {P : PhysicalSystem} {A B : DiscreteAlphabet}
    (g : Alphabetizer P A) (σ : A.sym → B.sym) (ρ : B.sym → A.sym)
    (hρσ : ∀ a, ρ (σ a) = a) :
    Closure (pushforward g σ ρ) ↔ Closure g := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c.map ρ, fun p => ?_⟩
    have h := hc p
    simp only [pushforward, map_retract σ ρ hρσ] at h
    exact map_cancel σ ρ hρσ h
  · rintro ⟨c, hc⟩
    refine ⟨c.map σ, fun p => ?_⟩
    simp only [pushforward, map_retract σ ρ hρσ]
    exact congrArg (List.map σ) (hc p)

theorem closure_transfers_along_simulation
    {P : PhysicalSystem} {A B : DiscreteAlphabet}
    (gA : Alphabetizer P A) (gB : Alphabetizer P B)
    (τ : List A.sym → List B.sym)
    (henc : ∀ p, gB.enc p = τ (gA.enc p))
    (hsim : ∀ c x, gB.interp (τ c) (τ x) = τ (gA.interp c x))
    (hf : ∀ p, gB.f p = τ (gA.f p))
    (h : Closure gA) : Closure gB := by
  obtain ⟨code, hcode⟩ := h
  refine ⟨τ code, fun p => ?_⟩
  rw [henc p, hsim code (gA.enc p), hcode p, hf p]

def twoState : PhysicalSystem where
  state := Bool
  evolution := not
  temperature := 295

def boolAlphabet : DiscreteAlphabet where
  sym := Bool
  decEq := inferInstance

def execAlph : Alphabetizer twoState boolAlphabet where
  interp := fun code input => code ++ input
  enc := fun p => [p]
  f := fun p => [true, p]

def inertAlph : Alphabetizer twoState boolAlphabet where
  interp := fun _code input => input
  enc := fun p => [p]
  f := fun p => [true, p]

theorem exec_inert_same_enc : execAlph.enc = inertAlph.enc := rfl

theorem exec_inert_same_target : execAlph.f = inertAlph.f := rfl

theorem enc_injective : Function.Injective execAlph.enc := by
  change Function.Injective (fun p : Bool => [p])
  intro a b hab
  simpa using hab

theorem execAlph_closure : Closure execAlph :=
  ⟨[true], fun _ => rfl⟩

theorem inertAlph_not_closure : ¬ Closure inertAlph := by
  rintro ⟨code, h⟩
  have hb := h true
  change ([true] : List Bool) = [true, true] at hb
  simp at hb

theorem inertAlph_interp_codeBlind :
    ∀ c₀ c₁ x, inertAlph.interp c₀ x = inertAlph.interp c₁ x :=
  fun _ _ _ => rfl

theorem execAlph_interp_codeSensitive :
    ∃ c₀ c₁ x, execAlph.interp c₀ x ≠ execAlph.interp c₁ x := by
  refine ⟨[true], [], [], ?_⟩
  simp [execAlph]

theorem closure_not_determined_by_expressibility :
    ∃ (P : PhysicalSystem) (A : DiscreteAlphabet) (g h : Alphabetizer P A),
      g.enc = h.enc ∧ g.f = h.f ∧
      Function.Injective g.enc ∧
      Closure g ∧ ¬ Closure h :=
  ⟨twoState, boolAlphabet, execAlph, inertAlph,
   exec_inert_same_enc, exec_inert_same_target, enc_injective,
   execAlph_closure, inertAlph_not_closure⟩

def boolClassifier : HonestClassifier boolAlphabet where
  classify := fun d => match d with
    | []      => ProofKind.genuine
    | _ :: _  => ProofKind.unclassified
  decGenuine := fun _ => inferInstance

def sharedBenchmark : EmpiricalBenchmark where
  experiments := [{ predicted := 0, measured := 0, errorBound := 1 }]
  nonempty := by simp

def execSystem : PhysicalAwareSystem where
  P := twoState
  A := boolAlphabet
  f := execAlph
  classifier := boolClassifier
  benchmark := sharedBenchmark

def inertSystem : PhysicalAwareSystem where
  P := twoState
  A := boolAlphabet
  f := inertAlph
  classifier := boolClassifier
  benchmark := sharedBenchmark

theorem execSystem_isAware : PhysicalAwareSystem.IsAware execSystem 0.03 := by
  refine ⟨execAlph_closure, ?_, ⟨[], rfl⟩, ?_⟩
  · norm_num [ThermodynamicGrounding, execSystem, twoState]
  · intro e he
    simp only [execSystem, sharedBenchmark, List.mem_singleton] at he
    subst he
    norm_num

theorem inertSystem_not_isAware :
    ¬ PhysicalAwareSystem.IsAware inertSystem 0.03 := by
  rintro ⟨h1, -, -, -⟩
  exact inertAlph_not_closure h1

theorem isAware_not_determined_by_expressive_data :
    execSystem.P = inertSystem.P ∧
    execSystem.A = inertSystem.A ∧
    execSystem.f.enc = inertSystem.f.enc ∧
    execSystem.f.f = inertSystem.f.f ∧
    execSystem.classifier = inertSystem.classifier ∧
    execSystem.benchmark = inertSystem.benchmark ∧
    PhysicalAwareSystem.IsAware execSystem 0.03 ∧
    ¬ PhysicalAwareSystem.IsAware inertSystem 0.03 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, execSystem_isAware, inertSystem_not_isAware⟩

theorem execSystem_A1Rich : A1Rich execSystem :=
  ⟨execAlph_closure,
   ⟨true, false, by
     change ([true, true] : List Bool) ≠ [true, false]
     simp⟩,
   ⟨[true], [], [], by simp [execSystem, execAlph]⟩⟩

theorem inertSystem_not_A1Rich : ¬ A1Rich inertSystem := by
  rintro ⟨h1, -⟩
  exact inertAlph_not_closure h1

theorem a1Rich_not_determined_by_expressive_data :
    execSystem.f.enc = inertSystem.f.enc ∧
    execSystem.f.f = inertSystem.f.f ∧
    A1Rich execSystem ∧ ¬ A1Rich inertSystem :=
  ⟨rfl, rfl, execSystem_A1Rich, inertSystem_not_A1Rich⟩

example : Closure (pushforward execAlph id id) :=
  (closure_iff_pushforward execAlph id id (fun _ => rfl)).mpr execAlph_closure

example : ¬ Closure (pushforward inertAlph id id) := by
  intro h
  exact inertAlph_not_closure
    ((closure_iff_pushforward inertAlph id id (fun _ => rfl)).mp h)

example : execSystem.A = inertSystem.A ∧ execSystem.f.enc = inertSystem.f.enc :=
  ⟨rfl, rfl⟩

end PhysProof.Awareness.AlphabetRelativity

namespace PhysProof.Awareness.AlphabetRelativity
assert_no_sorry closure_iff_alphabetizationClosure
assert_no_sorry closure_iff_pushforward
assert_no_sorry closure_transfers_along_simulation
assert_no_sorry closure_not_determined_by_expressibility
assert_no_sorry execSystem_isAware
assert_no_sorry inertSystem_not_isAware
assert_no_sorry isAware_not_determined_by_expressive_data
assert_no_sorry execSystem_A1Rich
assert_no_sorry inertSystem_not_A1Rich
assert_no_sorry a1Rich_not_determined_by_expressive_data
assert_pure_kernel closure_iff_pushforward
assert_pure_kernel closure_transfers_along_simulation
assert_pure_kernel closure_not_determined_by_expressibility
assert_pure_kernel execSystem_isAware
assert_pure_kernel inertSystem_not_isAware
assert_pure_kernel isAware_not_determined_by_expressive_data
assert_pure_kernel execSystem_A1Rich
assert_pure_kernel inertSystem_not_A1Rich
assert_pure_kernel a1Rich_not_determined_by_expressive_data
end PhysProof.Awareness.AlphabetRelativity
