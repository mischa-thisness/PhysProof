import PhysProof.Foundations.Awareness.Core
import PhysProof.Foundations.Awareness.Separation
import PhysProof.Foundations.InformationThermodynamics.SolarComputeSubstrate
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! AWARENESS audit of the Sun — capacity yes, organization open — The four-condition AWARENESS predicate, applied to the Sun — the Lean anchor for the paper The Aware Sun, Compiled. -/

set_option linter.style.longLine false

namespace PhysProof.Awareness

open PhysicalAwareSystem
open PhysProof.InformationThermodynamics

def sunSubstrate : PhysicalSystem where
  state := Unit
  evolution := id
  temperature := 5772

def sunCharAlphabet : DiscreteAlphabet where
  sym := Char
  decEq := inferInstance

def sunAlphabetizer : Alphabetizer sunSubstrate sunCharAlphabet where
  interp := fun _ _ => []
  enc := fun _ => []
  f := fun _ => []

def sunClassifier : HonestClassifier sunCharAlphabet where
  classify := fun _ => ProofKind.unclassified
  decGenuine := fun _ => inferInstance

def sunBenchmark : EmpiricalBenchmark where
  experiments := [{ predicted := 0, measured := 0, errorBound := 1 }]
  nonempty := by simp

def sunAwareSystem : PhysicalAwareSystem where
  P := sunSubstrate
  A := sunCharAlphabet
  f := sunAlphabetizer
  classifier := sunClassifier
  benchmark := sunBenchmark

theorem sun_thermodynamic_grounding :
    ThermodynamicGrounding sunAwareSystem := by
  change (0 : ℝ) < (5772 : ℝ)
  norm_num

theorem sun_fails_core_A3 :
    ¬ HonestlyClassifies sunAwareSystem := by
  rintro ⟨d, hd⟩
  have h : sunAwareSystem.classifier.classify d = ProofKind.unclassified := rfl
  rw [h] at hd
  exact absurd hd (by decide)

theorem sun_not_isAware (ε : ℝ) : ¬ PhysicalAwareSystem.IsAware sunAwareSystem ε := by
  rintro ⟨_, _, hA3, _⟩
  exact sun_fails_core_A3 hA3

theorem sun_satisfies_capacity_not_organization :
    ThermodynamicGrounding sunAwareSystem ∧
    biosphereNeuronalRate_ops_per_s < sunLandauerRate_ops_per_s ∧
    biosphereInfo_bits < sunBekensteinCapacity_bits :=
  ⟨sun_thermodynamic_grounding,
   sun_landauer_rate_exceeds_biosphere,
   sun_bekenstein_capacity_exceeds_biosphere⟩

theorem sun_isAware_iff_organized (ε : ℝ) :
    PhysicalAwareSystem.IsAware sunAwareSystem ε ↔
      (AlphabetizationClosure sunAwareSystem ∧ HonestlyClassifies sunAwareSystem) ∧
      (ThermodynamicGrounding sunAwareSystem ∧ EmpiricallyAnchored sunAwareSystem ε) :=
  isAware_iff_core_and_witnessed sunAwareSystem ε

theorem sun_alphabetization_closure_open :
    ∃ (selfCode : List Char) (intrinsicAnchor : EmpiricalBenchmark),
      (∀ p : Unit, sunAlphabetizer.interp selfCode (sunAlphabetizer.enc p)
        = sunAlphabetizer.f p) ∧
      intrinsicAnchor ≠ sunAwareSystem.benchmark := by
  sorry

theorem sun_honest_classifier_absent :
    ∃ (selfAudit : List Char → ProofKind),
      (∃ d : List Char, selfAudit d = ProofKind.genuine) ∧
      selfAudit ≠ sunClassifier.classify := by
  sorry

theorem sun_empirical_self_coupling_open :
    ∃ (selfBenchmark : EmpiricalBenchmark),
      selfBenchmark ≠ sunAwareSystem.benchmark ∧
      selfBenchmark.experiments ≠ [] := by
  sorry

def sunPermanentGaps : List String :=
  [ "sun_alphabetization_closure_open"
  , "sun_honest_classifier_absent"
  , "sun_empirical_self_coupling_open" ]

example : sunPermanentGaps.length = 3 := rfl

example : ThermodynamicGrounding sunAwareSystem ∧ ¬ PhysicalAwareSystem.IsAware sunAwareSystem 0.03 :=
  ⟨sun_thermodynamic_grounding, sun_not_isAware 0.03⟩

end PhysProof.Awareness

namespace PhysProof.Awareness
assert_no_sorry sun_thermodynamic_grounding
assert_no_sorry sun_fails_core_A3
assert_no_sorry sun_not_isAware
assert_no_sorry sun_satisfies_capacity_not_organization
assert_no_sorry sun_isAware_iff_organized
assert_pure_kernel sun_thermodynamic_grounding
assert_pure_kernel sun_fails_core_A3
assert_pure_kernel sun_not_isAware
assert_pure_kernel sun_satisfies_capacity_not_organization
assert_pure_kernel sun_isAware_iff_organized
end PhysProof.Awareness
