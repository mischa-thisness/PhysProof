import Mathlib.Data.Set.Basic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.Metatheory.StatementCoupling

/-! Local KD Non-Entailment — Under local propositional serial KD consequence, satisfiable descriptive theories entail none of O φ, O ¬φ, or ¬O φ → O ¬φ for contingent descriptive φ; bridge premises and mixed p ∨ O q are excluded. -/

namespace PhysProof.Metatheory.DeonticNonEntailment

set_option genInjectivity false in
set_option genSizeOfSpec false in
inductive DeonticForm (Atom : Type) where
  | atom : Atom → DeonticForm Atom
  | bot  : DeonticForm Atom
  | imp  : DeonticForm Atom → DeonticForm Atom → DeonticForm Atom
  | ob   : DeonticForm Atom → DeonticForm Atom

def DeonticForm.neg {Atom : Type} (φ : DeonticForm Atom) : DeonticForm Atom :=
  .imp φ .bot

def IsDescriptive {Atom : Type} : DeonticForm Atom → Prop
  | .atom _  => True
  | .bot     => True
  | .imp φ ψ => IsDescriptive φ ∧ IsDescriptive ψ
  | .ob _    => False

def evalClassical {Atom : Type} (v : Atom → Prop) : DeonticForm Atom → Prop
  | .atom a  => v a
  | .bot     => False
  | .imp φ ψ => evalClassical v φ → evalClassical v ψ
  | .ob _    => False

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure KDModel (Atom : Type) where
  W      : Type
  R      : W → W → Prop
  serial : ∀ w : W, ∃ v : W, R w v
  V      : W → Atom → Prop

def Forces {Atom : Type} (M : KDModel Atom) : M.W → DeonticForm Atom → Prop
  | w, .atom a  => M.V w a
  | _, .bot     => False
  | w, .imp φ ψ => Forces M w φ → Forces M w ψ
  | w, .ob φ    => ∀ v, M.R w v → Forces M v φ

def KDEntails {Atom : Type} (Γ : Set (DeonticForm Atom)) (ψ : DeonticForm Atom) : Prop :=
  ∀ (M : KDModel Atom) (w : M.W), (∀ γ ∈ Γ, Forces M w γ) → Forces M w ψ

private lemma forces_iff_evalClassical {Atom : Type} (M : KDModel Atom) (w : M.W) :
    ∀ {ψ : DeonticForm Atom}, IsDescriptive ψ → (Forces M w ψ ↔ evalClassical (M.V w) ψ)
  | .atom _, _ => Iff.rfl
  | .bot, _ => Iff.rfl
  | .imp _ _, ⟨hφ, hψ⟩ =>
    let ihφ := forces_iff_evalClassical M w hφ
    let ihψ := forces_iff_evalClassical M w hψ
    ⟨fun h hp => ihψ.mp (h (ihφ.mpr hp)), fun h hp => ihψ.mpr (h (ihφ.mp hp))⟩
  | .ob _, h => False.elim h

theorem kd_descriptive_does_not_entail_ought
    {Atom : Type} (Γ : Set (DeonticForm Atom)) (φ : DeonticForm Atom)
    (hΓ_desc : ∀ γ ∈ Γ, IsDescriptive γ)
    (hφ_desc : IsDescriptive φ)
    (hΓ_sat  : ∃ v₀ : Atom → Prop, ∀ γ ∈ Γ, evalClassical v₀ γ)
    (hφ_pos  : ∃ v₁ : Atom → Prop, evalClassical v₁ φ)
    (hφ_neg  : ∃ v₂ : Atom → Prop, ¬ evalClassical v₂ φ) :
    ¬ KDEntails Γ (.ob φ) ∧
    ¬ KDEntails Γ (.ob φ.neg) ∧
    ¬ KDEntails Γ (.imp (.neg (.ob φ)) (.ob φ.neg)) := by
  rcases hΓ_sat with ⟨v₀, hv₀⟩
  rcases hφ_pos with ⟨v₁, hv₁⟩
  rcases hφ_neg with ⟨v₂, hv₂⟩
  let M : KDModel Atom := {
    W := Option Bool
    R := fun _ v =>
      match v with
      | none => False
      | some _ => True
    serial := fun _ => ⟨some true, trivial⟩
    V := fun w =>
      match w with
      | none => v₀
      | some true => v₁
      | some false => v₂
  }
  have hΓ_M : ∀ γ ∈ Γ, Forces M none γ := fun γ hγ =>
    (forces_iff_evalClassical M none (hΓ_desc γ hγ)).mpr (hv₀ γ hγ)
  have h_not_ob : ¬ Forces M none (.ob φ) := fun h =>
    hv₂ ((forces_iff_evalClassical M (some false) hφ_desc).mp (h (some false) trivial))
  have h_not_ob_neg : ¬ Forces M none (.ob φ.neg) := fun h =>
    h (some true) trivial ((forces_iff_evalClassical M (some true) hφ_desc).mpr hv₁)
  exact ⟨fun h => h_not_ob (h M none hΓ_M),
    fun h => h_not_ob_neg (h M none hΓ_M),
    fun h => h_not_ob_neg (h M none hΓ_M h_not_ob)⟩

theorem kd_example_and_hypothesis_controls :
    (let Γ : Set (DeonticForm Bool) :=
        { .atom false, .imp (.atom false) (.atom true) };
      let φ : DeonticForm Bool := .atom true;
      (∀ γ ∈ Γ, IsDescriptive γ) ∧
      IsDescriptive φ ∧
      (∃ v₀ : Bool → Prop, ∀ γ ∈ Γ, evalClassical v₀ γ) ∧
      (∀ v : Bool → Prop, (∀ γ ∈ Γ, evalClassical v γ) → evalClassical v φ) ∧
      (∃ v₁ : Bool → Prop, evalClassical v₁ φ) ∧
      (∃ v₂ : Bool → Prop, ¬ evalClassical v₂ φ) ∧
      ¬ KDEntails Γ (.ob φ) ∧
      ¬ KDEntails Γ (.ob φ.neg) ∧
      ¬ KDEntails Γ (.imp (.neg (.ob φ)) (.ob φ.neg))) ∧
    (let Γ : Set (DeonticForm Bool) :=
        { .atom false, .imp (.atom false) (.ob (.atom true)) };
      let φ : DeonticForm Bool := .atom true;
      (¬ ∀ γ ∈ Γ, IsDescriptive γ) ∧
      IsDescriptive φ ∧
      (∃ (M : KDModel Bool) (w : M.W), ∀ γ ∈ Γ, Forces M w γ) ∧
      (∃ v₁ : Bool → Prop, evalClassical v₁ φ) ∧
      (∃ v₂ : Bool → Prop, ¬ evalClassical v₂ φ) ∧
      KDEntails Γ (.ob φ) ∧
      ¬ KDEntails Γ (.ob φ.neg)) ∧
    (let Γ : Set (DeonticForm Bool) := { .atom false };
      let φ : DeonticForm Bool := .imp (.atom true) (.atom true);
      (∀ γ ∈ Γ, IsDescriptive γ) ∧
      IsDescriptive φ ∧
      (∃ v₀ : Bool → Prop, ∀ γ ∈ Γ, evalClassical v₀ γ) ∧
      (∃ v₁ : Bool → Prop, evalClassical v₁ φ) ∧
      (¬ ∃ v₂ : Bool → Prop, ¬ evalClassical v₂ φ) ∧
      KDEntails Γ (.ob φ)) ∧
    (let Γ : Set (DeonticForm Bool) := { .atom false };
      let φ : DeonticForm Bool := .bot;
      (∀ γ ∈ Γ, IsDescriptive γ) ∧
      IsDescriptive φ ∧
      (∃ v₀ : Bool → Prop, ∀ γ ∈ Γ, evalClassical v₀ γ) ∧
      (¬ ∃ v₁ : Bool → Prop, evalClassical v₁ φ) ∧
      (∃ v₂ : Bool → Prop, ¬ evalClassical v₂ φ) ∧
      KDEntails Γ (.ob φ.neg)) ∧
    (let Γ : Set (DeonticForm Bool) := { .atom false, (DeonticForm.atom false).neg };
      let φ : DeonticForm Bool := .atom true;
      (∀ γ ∈ Γ, IsDescriptive γ) ∧
      IsDescriptive φ ∧
      (¬ ∃ v₀ : Bool → Prop, ∀ γ ∈ Γ, evalClassical v₀ γ) ∧
      (∃ v₁ : Bool → Prop, evalClassical v₁ φ) ∧
      (∃ v₂ : Bool → Prop, ¬ evalClassical v₂ φ) ∧
      KDEntails Γ (.ob φ) ∧
      KDEntails Γ (.ob φ.neg)) ∧
    (let Γ : Set (DeonticForm Bool) := ∅;
      let φ : DeonticForm Bool :=
        .imp (DeonticForm.ob (.imp (.atom false) (.atom false))).neg (.atom false);
      (∀ γ ∈ Γ, IsDescriptive γ) ∧
      ¬ IsDescriptive φ ∧
      (∃ v₀ : Bool → Prop, ∀ γ ∈ Γ, evalClassical v₀ γ) ∧
      (∃ v₁ : Bool → Prop, evalClassical v₁ φ) ∧
      (∃ v₂ : Bool → Prop, ¬ evalClassical v₂ φ) ∧
      KDEntails Γ (.ob φ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hΓ_desc : ∀ γ ∈ ({ .atom false, .imp (.atom false) (.atom true) } :
        Set (DeonticForm Bool)), IsDescriptive γ := by
      rintro γ (rfl | rfl)
      · trivial
      · exact ⟨trivial, trivial⟩
    have hφ_desc : IsDescriptive (DeonticForm.atom true) := trivial
    have hΓ_sat : ∃ v₀ : Bool → Prop,
        ∀ γ ∈ ({ .atom false, .imp (.atom false) (.atom true) } : Set (DeonticForm Bool)),
          evalClassical v₀ γ :=
      ⟨fun _ => True, by
        rintro γ (rfl | rfl)
        · trivial
        · exact fun _ => trivial⟩
    have h_ent : ∀ v : Bool → Prop,
        (∀ γ ∈ ({ .atom false, .imp (.atom false) (.atom true) } : Set (DeonticForm Bool)),
          evalClassical v γ) → evalClassical v (.atom true) :=
      fun _ hΓ => hΓ _ (Or.inr rfl) (hΓ _ (Or.inl rfl))
    have hφ_pos : ∃ v₁ : Bool → Prop, evalClassical v₁ (.atom true) :=
      ⟨fun _ => True, trivial⟩
    have hφ_neg : ∃ v₂ : Bool → Prop, ¬ evalClassical v₂ (.atom true) :=
      ⟨fun _ => False, id⟩
    have h_non := kd_descriptive_does_not_entail_ought
      { .atom false, .imp (.atom false) (.atom true) } (.atom true)
      hΓ_desc hφ_desc hΓ_sat hφ_pos hφ_neg
    exact ⟨hΓ_desc, hφ_desc, hΓ_sat, h_ent, hφ_pos, hφ_neg, h_non.1, h_non.2.1, h_non.2.2⟩
  · let M : KDModel Bool := {
      W := Unit
      R := fun _ _ => True
      serial := fun _ => ⟨(), trivial⟩
      V := fun _ _ => True
    }
    have hM : ∀ γ ∈ ({ .atom false, .imp (.atom false) (.ob (.atom true)) } :
        Set (DeonticForm Bool)), Forces M () γ := by
      rintro γ (rfl | rfl)
      · trivial
      · exact fun _ _ _ => trivial
    refine ⟨fun h => (h _ (Or.inr rfl)).2, trivial, ⟨M, (), hM⟩,
      ⟨fun _ => True, trivial⟩, ⟨fun _ => False, id⟩, ?_, ?_⟩
    · intro M' w hΓ
      exact hΓ _ (Or.inr rfl) (hΓ _ (Or.inl rfl))
    · intro hEnt
      exact hEnt M () hM () trivial trivial
  · refine ⟨by rintro γ rfl; trivial, ⟨trivial, trivial⟩,
      ⟨fun _ => True, by rintro γ rfl; trivial⟩,
      ⟨fun _ => True, id⟩, fun ⟨_, h⟩ => h id, fun _ _ _ _ _ hp => hp⟩
  · refine ⟨by rintro γ rfl; trivial, trivial,
      ⟨fun _ => True, by rintro γ rfl; trivial⟩,
      fun ⟨_, h⟩ => h, ⟨fun _ => False, id⟩, fun _ _ _ _ _ hp => hp⟩
  · refine ⟨?_, trivial, ?_, ⟨fun _ => True, trivial⟩, ⟨fun _ => False, id⟩, ?_, ?_⟩
    · rintro γ (rfl | rfl)
      · trivial
      · exact ⟨trivial, trivial⟩
    · rintro ⟨v₀, hv₀⟩
      exact hv₀ _ (Or.inr rfl) (hv₀ _ (Or.inl rfl))
    · intro M w hΓ
      exact False.elim (hΓ _ (Or.inr rfl) (hΓ _ (Or.inl rfl)))
    · intro M w hΓ
      exact False.elim (hΓ _ (Or.inr rfl) (hΓ _ (Or.inl rfl)))
  · refine ⟨fun _ h => False.elim h, fun h => h.1.1,
      ⟨fun _ => True, fun _ h => False.elim h⟩,
      ⟨fun _ => True, fun _ => trivial⟩,
      ⟨fun _ => False, fun h => h id⟩, ?_⟩
    intro M w _ v _ hnot
    exact False.elim (hnot (fun _ _ hp => hp))

assert_no_sorry kd_descriptive_does_not_entail_ought
assert_no_sorry kd_example_and_hypothesis_controls
assert_pure_kernel kd_descriptive_does_not_entail_ought
assert_pure_kernel kd_example_and_hypothesis_controls
assert_statement_coupled kd_descriptive_does_not_entail_ought
  [DeonticForm, DeonticForm.neg, IsDescriptive, evalClassical, KDModel, Forces, KDEntails]
assert_statement_coupled kd_example_and_hypothesis_controls
  [DeonticForm, DeonticForm.neg, IsDescriptive, evalClassical, KDModel, Forces, KDEntails]

end PhysProof.Metatheory.DeonticNonEntailment
