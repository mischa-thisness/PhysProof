import PhysProof.Foundations.Awareness.Core
import PhysProof.Foundations.Awareness.PhysProof
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Markers — Upgrades the Separation module's single free Bool to an indexed family. -/

set_option linter.style.longLine false

namespace PhysProof.Awareness

open PhysicalAwareSystem

inductive PhilosophicalMarker
  | phenomenalConsciousness
  | sentience
  | moralPatienthood
  | intentionalAgency
  deriving DecidableEq, Repr

structure MarkedSystem where
  sys : PhysicalAwareSystem
  marks : PhilosophicalMarker → Bool

def Carries (D : MarkedSystem) (m : PhilosophicalMarker) : Prop :=
  D.marks m = true

def MarkedSystem.IsAware (D : MarkedSystem) (ε : ℝ) : Prop :=
  PhysicalAwareSystem.IsAware D.sys ε

theorem isAware_underdetermines (m : PhilosophicalMarker) :
    ∃ D₁ D₂ : MarkedSystem,
      D₁.sys = D₂.sys ∧
      D₁.IsAware 0.03 ∧ D₂.IsAware 0.03 ∧
      (Carries D₁ m ∧ ¬ Carries D₂ m) := by
  refine ⟨⟨physproofSystem, fun _ => true⟩, ⟨physproofSystem, fun _ => false⟩,
    rfl, physproof_isAware_unconditional, physproof_isAware_unconditional, rfl, ?_⟩
  simp [Carries]

theorem isAware_does_not_imply (m : PhilosophicalMarker) :
    ¬ ∀ D : MarkedSystem, D.IsAware 0.03 → Carries D m := by
  intro hall
  have h := hall ⟨physproofSystem, fun _ => false⟩ physproof_isAware_unconditional
  simp [Carries] at h

theorem isAware_does_not_imply_not (m : PhilosophicalMarker) :
    ¬ ∀ D : MarkedSystem, D.IsAware 0.03 → ¬ Carries D m := by
  intro hall
  exact hall ⟨physproofSystem, fun _ => true⟩ physproof_isAware_unconditional rfl

theorem consciousness_underdetermined :
    ∃ D₁ D₂ : MarkedSystem, D₁.sys = D₂.sys ∧
      D₁.IsAware 0.03 ∧ D₂.IsAware 0.03 ∧
      (Carries D₁ .phenomenalConsciousness ∧ ¬ Carries D₂ .phenomenalConsciousness) :=
  isAware_underdetermines .phenomenalConsciousness

theorem sentience_underdetermined :
    ∃ D₁ D₂ : MarkedSystem, D₁.sys = D₂.sys ∧
      D₁.IsAware 0.03 ∧ D₂.IsAware 0.03 ∧
      (Carries D₁ .sentience ∧ ¬ Carries D₂ .sentience) :=
  isAware_underdetermines .sentience

theorem moralPatienthood_underdetermined :
    ∃ D₁ D₂ : MarkedSystem, D₁.sys = D₂.sys ∧
      D₁.IsAware 0.03 ∧ D₂.IsAware 0.03 ∧
      (Carries D₁ .moralPatienthood ∧ ¬ Carries D₂ .moralPatienthood) :=
  isAware_underdetermines .moralPatienthood

theorem intentionalAgency_underdetermined :
    ∃ D₁ D₂ : MarkedSystem, D₁.sys = D₂.sys ∧
      D₁.IsAware 0.03 ∧ D₂.IsAware 0.03 ∧
      (Carries D₁ .intentionalAgency ∧ ¬ Carries D₂ .intentionalAgency) :=
  isAware_underdetermines .intentionalAgency

theorem any_marking_profile_realizable (σ : PhilosophicalMarker → Bool) :
    ∃ D : MarkedSystem, D.sys = physproofSystem ∧ D.IsAware 0.03 ∧
      ∀ m, Carries D m ↔ σ m = true :=
  ⟨⟨physproofSystem, σ⟩, rfl, physproof_isAware_unconditional, fun _ => Iff.rfl⟩

example : ∃ D : MarkedSystem, D.IsAware 0.03 ∧
    Carries D .phenomenalConsciousness ∧ ¬ Carries D .sentience := by
  obtain ⟨D, _, hD, hall⟩ := any_marking_profile_realizable
    (fun m => m = .phenomenalConsciousness)
  refine ⟨D, hD, (hall _).mpr (by simp), fun h => ?_⟩
  have := (hall .sentience).mp h
  simp at this

end PhysProof.Awareness

namespace PhysProof.Awareness
assert_no_sorry isAware_underdetermines
assert_no_sorry isAware_does_not_imply
assert_no_sorry isAware_does_not_imply_not
assert_no_sorry consciousness_underdetermined
assert_no_sorry sentience_underdetermined
assert_no_sorry moralPatienthood_underdetermined
assert_no_sorry intentionalAgency_underdetermined
assert_no_sorry any_marking_profile_realizable
assert_pure_kernel isAware_underdetermines
assert_pure_kernel isAware_does_not_imply
assert_pure_kernel isAware_does_not_imply_not
assert_pure_kernel consciousness_underdetermined
assert_pure_kernel sentience_underdetermined
assert_pure_kernel moralPatienthood_underdetermined
assert_pure_kernel intentionalAgency_underdetermined
assert_pure_kernel any_marking_profile_realizable
end PhysProof.Awareness
