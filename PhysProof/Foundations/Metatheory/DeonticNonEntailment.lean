import Mathlib.Data.Set.Basic

/-! Deontic Non-Entailment in KD — Satisfiable descriptive theories in propositional serial KD entail neither O φ nor O ¬φ for contingent descriptive φ; normative bridge premises and mixed sentences like p ∨ O q are not covered. -/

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

theorem kd_descriptive_does_not_entail_ought
    {Atom : Type} (Γ : Set (DeonticForm Atom)) (φ : DeonticForm Atom)
    (hΓ_desc : ∀ γ ∈ Γ, IsDescriptive γ)
    (hφ_desc : IsDescriptive φ)
    (hΓ_sat  : ∃ v₀ : Atom → Prop, ∀ γ ∈ Γ, evalClassical v₀ γ)
    (hφ_pos  : ∃ v₁ : Atom → Prop, evalClassical v₁ φ)
    (hφ_neg  : ∃ v₂ : Atom → Prop, ¬ evalClassical v₂ φ) :
    ¬ KDEntails Γ (.ob φ) ∧ ¬ KDEntails Γ (.ob φ.neg) := by
  sorry

theorem kd_example_factual_modus_ponens_does_not_entail_ought :
    let Γ : Set (DeonticForm Bool) :=
      { .atom false, .imp (.atom false) (.atom true) }
    let φ : DeonticForm Bool := .atom true
    (∀ γ ∈ Γ, IsDescriptive γ) ∧
    IsDescriptive φ ∧
    (∃ v₀ : Bool → Prop, ∀ γ ∈ Γ, evalClassical v₀ γ) ∧
    (∀ v : Bool → Prop, (∀ γ ∈ Γ, evalClassical v γ) → evalClassical v φ) ∧
    (∃ v₁ : Bool → Prop, evalClassical v₁ φ) ∧
    (∃ v₂ : Bool → Prop, ¬ evalClassical v₂ φ) ∧
    ¬ KDEntails Γ (.ob φ) ∧
    ¬ KDEntails Γ (.ob φ.neg) := by
  sorry

theorem kd_control_bridge_premise_entails_ought :
    let Γ : Set (DeonticForm Bool) :=
      { .atom false, .imp (.atom false) (.ob (.atom true)) }
    let φ : DeonticForm Bool := .atom true
    (¬ ∀ γ ∈ Γ, IsDescriptive γ) ∧
    IsDescriptive φ ∧
    (∃ (M : KDModel Bool) (w : M.W), ∀ γ ∈ Γ, Forces M w γ) ∧
    (∃ v₁ : Bool → Prop, evalClassical v₁ φ) ∧
    (∃ v₂ : Bool → Prop, ¬ evalClassical v₂ φ) ∧
    KDEntails Γ (.ob φ) ∧
    ¬ KDEntails Γ (.ob φ.neg) := by
  sorry

theorem kd_control_tautology_entails_ought :
    let Γ : Set (DeonticForm Bool) := { .atom false }
    let φ : DeonticForm Bool := .imp (.atom true) (.atom true)
    (∀ γ ∈ Γ, IsDescriptive γ) ∧
    IsDescriptive φ ∧
    (∃ v₀ : Bool → Prop, ∀ γ ∈ Γ, evalClassical v₀ γ) ∧
    (∃ v₁ : Bool → Prop, evalClassical v₁ φ) ∧
    (¬ ∃ v₂ : Bool → Prop, ¬ evalClassical v₂ φ) ∧
    KDEntails Γ (.ob φ) := by
  sorry

theorem kd_control_contradiction_entails_ought_neg :
    let Γ : Set (DeonticForm Bool) := { .atom false }
    let φ : DeonticForm Bool := .bot
    (∀ γ ∈ Γ, IsDescriptive γ) ∧
    IsDescriptive φ ∧
    (∃ v₀ : Bool → Prop, ∀ γ ∈ Γ, evalClassical v₀ γ) ∧
    (¬ ∃ v₁ : Bool → Prop, evalClassical v₁ φ) ∧
    (∃ v₂ : Bool → Prop, ¬ evalClassical v₂ φ) ∧
    KDEntails Γ (.ob φ.neg) := by
  sorry

theorem kd_control_inconsistent_descriptive_entails_ought :
    let Γ : Set (DeonticForm Bool) := { .atom false, (DeonticForm.atom false).neg }
    let φ : DeonticForm Bool := .atom true
    (∀ γ ∈ Γ, IsDescriptive γ) ∧
    IsDescriptive φ ∧
    (¬ ∃ v₀ : Bool → Prop, ∀ γ ∈ Γ, evalClassical v₀ γ) ∧
    (∃ v₁ : Bool → Prop, evalClassical v₁ φ) ∧
    (∃ v₂ : Bool → Prop, ¬ evalClassical v₂ φ) ∧
    KDEntails Γ (.ob φ) ∧
    KDEntails Γ (.ob φ.neg) := by
  sorry

theorem kd_control_mixed_target_entails_ought :
    let Γ : Set (DeonticForm Bool) := ∅
    let φ : DeonticForm Bool :=
      .imp (DeonticForm.ob (.imp (.atom false) (.atom false))).neg (.atom false)
    (∀ γ ∈ Γ, IsDescriptive γ) ∧
    ¬ IsDescriptive φ ∧
    (∃ v₀ : Bool → Prop, ∀ γ ∈ Γ, evalClassical v₀ γ) ∧
    (∃ v₁ : Bool → Prop, evalClassical v₁ φ) ∧
    (∃ v₂ : Bool → Prop, ¬ evalClassical v₂ φ) ∧
    KDEntails Γ (.ob φ) := by
  sorry

end PhysProof.Metatheory.DeonticNonEntailment
