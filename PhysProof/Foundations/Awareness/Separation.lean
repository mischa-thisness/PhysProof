import PhysProof.Foundations.Awareness.Core
import PhysProof.Foundations.Awareness.PhysProof
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! AWARENESS · underdetermination + falsifiability decomposition — "aware systems lack consciousness" — which is unprovable and false as stated. -/

set_option linter.style.longLine false

namespace PhysProof.Awareness

open PhysicalAwareSystem

structure DecoratedSystem where
  sys : PhysicalAwareSystem
  valence : Bool

def CarriesValence (D : DecoratedSystem) : Prop := D.valence = true

def DecoratedSystem.IsAware (D : DecoratedSystem) (ε : ℝ) : Prop :=
  PhysicalAwareSystem.IsAware D.sys ε

theorem isAware_underdetermines_valence :
    ∃ D₁ D₂ : DecoratedSystem,
      D₁.sys = D₂.sys ∧
      D₁.IsAware 0.03 ∧ D₂.IsAware 0.03 ∧
      (CarriesValence D₁ ∧ ¬ CarriesValence D₂) := by
  refine ⟨⟨physproofSystem, true⟩, ⟨physproofSystem, false⟩, rfl, ?_, ?_, ?_, ?_⟩
  · exact physproof_isAware_unconditional
  · exact physproof_isAware_unconditional
  · rfl
  · simp [CarriesValence]

theorem isAware_does_not_imply_valence :
    ¬ ∀ D : DecoratedSystem, D.IsAware 0.03 → CarriesValence D := by
  intro hall
  have h := hall ⟨physproofSystem, false⟩ physproof_isAware_unconditional
  simp [CarriesValence] at h

theorem isAware_does_not_imply_not_valence :
    ¬ ∀ D : DecoratedSystem, D.IsAware 0.03 → ¬ CarriesValence D := by
  intro hall
  have h := hall ⟨physproofSystem, true⟩ physproof_isAware_unconditional
  exact h rfl

theorem isAware_iff_core_and_witnessed (S : PhysicalAwareSystem) (ε : ℝ) :
    PhysicalAwareSystem.IsAware S ε ↔
      (AlphabetizationClosure S ∧ HonestlyClassifies S) ∧
      (ThermodynamicGrounding S ∧ EmpiricallyAnchored S ε) := by
  constructor
  · rintro ⟨a1, a2, a3, a4⟩
    exact ⟨⟨a1, a3⟩, a2, a4⟩
  · rintro ⟨⟨a1, a3⟩, a2, a4⟩
    exact ⟨a1, a2, a3, a4⟩

noncomputable def decidableThermodynamicGrounding (S : PhysicalAwareSystem) :
    Decidable (ThermodynamicGrounding S) :=
  inferInstanceAs (Decidable (0 < S.P.temperature))

noncomputable def decidableEmpiricallyAnchored (S : PhysicalAwareSystem) (ε : ℝ) :
    Decidable (EmpiricallyAnchored S ε) :=
  inferInstanceAs (Decidable (∀ e ∈ S.benchmark.experiments,
    |e.predicted - e.measured| ≤ ε * e.errorBound))

end PhysProof.Awareness

namespace PhysProof.Awareness
assert_no_sorry isAware_underdetermines_valence
assert_no_sorry isAware_does_not_imply_valence
assert_no_sorry isAware_does_not_imply_not_valence
assert_no_sorry isAware_iff_core_and_witnessed
assert_pure_kernel isAware_underdetermines_valence
assert_pure_kernel isAware_does_not_imply_valence
assert_pure_kernel isAware_does_not_imply_not_valence
assert_pure_kernel isAware_iff_core_and_witnessed
end PhysProof.Awareness
