import PhysProof.Validation.CosmologyGravity.GravitationalWaveTest
import PhysProof.Validation.QuantumGravity.BekensteinTest
import PhysProof.Util.AssertPureKernel

/-! Hawking Area Theorem — GW150914 witness — Formalisation of Hawking' area theorem. -/

set_option linter.style.longLine false

namespace PhysProof
namespace Holography

theorem gw150914_primary_initial_mass_value :
    (gw150914_primary_initial_mass.value : ℝ) = 36 := by
  simp [gw150914_primary_initial_mass]

theorem gw150914_secondary_initial_mass_value :
    (gw150914_secondary_initial_mass.value : ℝ) = 29 := by
  simp [gw150914_secondary_initial_mass]

theorem gw150914_final_area_exceeds_initial_sum :
    (gw150914_final_mass.value : ℝ) ^ 2 >
      (gw150914_primary_initial_mass.value : ℝ) ^ 2 +
      (gw150914_secondary_initial_mass.value : ℝ) ^ 2 := by
  simp only [gw150914_final_mass, gw150914_primary_initial_mass,
             gw150914_secondary_initial_mass]
  push_cast
  norm_num

theorem gw150914_area_ratio_above_one :
    1 < (gw150914_final_mass.value : ℝ) ^ 2 /
      ((gw150914_primary_initial_mass.value : ℝ) ^ 2 +
       (gw150914_secondary_initial_mass.value : ℝ) ^ 2) := by
  have h_denom_pos :
      (0 : ℝ) < (gw150914_primary_initial_mass.value : ℝ) ^ 2 +
                (gw150914_secondary_initial_mass.value : ℝ) ^ 2 := by
    simp only [gw150914_primary_initial_mass,
               gw150914_secondary_initial_mass]
    push_cast
    norm_num
  have h_ineq := gw150914_final_area_exceeds_initial_sum
  rw [lt_div_iff₀ h_denom_pos]
  linarith

theorem gw150914_mass_energy_conservation_consistent :
    |((gw150914_primary_initial_mass.value : ℝ) +
      (gw150914_secondary_initial_mass.value : ℝ)) -
     ((gw150914_final_mass.value : ℝ) +
      (gw150914_energy_radiated.value : ℝ))| ≤
    ((gw150914_primary_initial_mass.uncertainty : ℝ) +
     (gw150914_secondary_initial_mass.uncertainty : ℝ)) := by
  simp only [gw150914_primary_initial_mass, gw150914_secondary_initial_mass,
             gw150914_final_mass, gw150914_energy_radiated]
  push_cast
  rw [abs_le]
  refine ⟨?_, ?_⟩ <;> norm_num

structure HawkingAreaWitness where
  initial_primary : Measurement
  initial_secondary : Measurement
  final : Measurement

def canonicalHawkingAreaWitness : HawkingAreaWitness where
  initial_primary := gw150914_primary_initial_mass
  initial_secondary := gw150914_secondary_initial_mass
  final := gw150914_final_mass

theorem canonicalHawkingAreaWitness_verified :
    (canonicalHawkingAreaWitness.final.value : ℝ) ^ 2 >
      (canonicalHawkingAreaWitness.initial_primary.value : ℝ) ^ 2 +
      (canonicalHawkingAreaWitness.initial_secondary.value : ℝ) ^ 2 := by
  simp only [canonicalHawkingAreaWitness]
  exact gw150914_final_area_exceeds_initial_sum

theorem canonicalHawkingAreaWitness_dimensions :
    canonicalHawkingAreaWitness.initial_primary.dimension =
      Dimension.mass_ ∧
    canonicalHawkingAreaWitness.initial_secondary.dimension =
      Dimension.mass_ ∧
    canonicalHawkingAreaWitness.final.dimension = Dimension.mass_ := by
  refine ⟨?_, ?_, ?_⟩
  · rfl
  · rfl
  · rfl

theorem area_theorem_falsifier (T : Prop)
    (hT : T → (gw150914_final_mass.value : ℝ) ^ 2 <
              (gw150914_primary_initial_mass.value : ℝ) ^ 2 +
              (gw150914_secondary_initial_mass.value : ℝ) ^ 2) : ¬ T := by
  intro ht
  have := hT ht
  have := gw150914_final_area_exceeds_initial_sum
  linarith

theorem gw150914_horizon_area_theorem_matches_derived :
    schwarzschildHorizonArea (gw150914_final_mass.value : ℝ) >
      schwarzschildHorizonArea (gw150914_primary_initial_mass.value : ℝ) +
      schwarzschildHorizonArea (gw150914_secondary_initial_mass.value : ℝ) := by
  unfold schwarzschildHorizonArea schwarzschildRadius
  have h := gw150914_final_area_exceeds_initial_sum
  nlinarith [Real.pi_pos, h]

end Holography
end PhysProof

namespace PhysProof.Holography
assert_pure_kernel gw150914_final_area_exceeds_initial_sum
assert_pure_kernel canonicalHawkingAreaWitness_verified
assert_pure_kernel area_theorem_falsifier
end PhysProof.Holography
