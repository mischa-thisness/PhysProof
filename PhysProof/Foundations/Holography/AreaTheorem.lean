import PhysProof.Validation.CosmologyGravity.GravitationalWaveTest
import PhysProof.Validation.QuantumGravity.BekensteinTest
import PhysProof.Util.AssertPureKernel

/-! Hawking Area Theorem Non-Spinning Proxy — Quarantined Schwarzschild M^2 proxy on full-IMR GW150914 masses with explicit Kerr spin-reduction bound. -/

set_option linter.style.longLine false

namespace PhysProof
namespace Holography

noncomputable def kerrHorizonAreaFactor (χ : ℝ) : ℝ :=
  (1 + Real.sqrt (1 - χ ^ 2)) / 2

noncomputable def kerrHorizonArea (M χ : ℝ) : ℝ :=
  schwarzschildHorizonArea M * kerrHorizonAreaFactor χ

theorem kerrHorizonArea_zero_spin (M : ℝ) :
    kerrHorizonArea M 0 = schwarzschildHorizonArea M := by
  unfold kerrHorizonArea kerrHorizonAreaFactor
  norm_num

theorem kerrHorizonAreaFactor_sq_identity {χ : ℝ} (h1 : χ ^ 2 ≤ 1) :
    (2 * kerrHorizonAreaFactor χ - 1) ^ 2 = 1 - χ ^ 2 := by
  unfold kerrHorizonAreaFactor
  have hsub : 0 ≤ 1 - χ ^ 2 := by linarith
  have h : 2 * ((1 + Real.sqrt (1 - χ ^ 2)) / 2) - 1 = Real.sqrt (1 - χ ^ 2) := by ring
  rw [h, Real.sq_sqrt hsub]

theorem kerrHorizonAreaFactor_lt_one {χ : ℝ} (h0 : χ ≠ 0) :
    kerrHorizonAreaFactor χ < 1 := by
  unfold kerrHorizonAreaFactor
  have hsq : 0 < χ ^ 2 := sq_pos_of_ne_zero h0
  have hrt : Real.sqrt (1 - χ ^ 2) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  linarith

theorem kerrHorizonArea_lt_schwarzschild {M χ : ℝ} (hM : M ≠ 0) (hχ : χ ≠ 0) :
    kerrHorizonArea M χ < schwarzschildHorizonArea M := by
  unfold kerrHorizonArea
  have hS : 0 < schwarzschildHorizonArea M := by
    unfold schwarzschildHorizonArea schwarzschildRadius
    have hM2 : 0 < M ^ 2 := sq_pos_of_ne_zero hM
    positivity
  have hf := kerrHorizonAreaFactor_lt_one hχ
  nlinarith

theorem kerrHorizonAreaFactor_gw150914_remnant_bounds :
    (871 / 1000 : ℝ) < kerrHorizonAreaFactor (67 / 100) ∧
    kerrHorizonAreaFactor (67 / 100) < 872 / 1000 := by
  unfold kerrHorizonAreaFactor
  have hlo : (742 / 1000 : ℝ) < Real.sqrt (1 - (67 / 100 : ℝ) ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hhi : Real.sqrt (1 - (67 / 100 : ℝ) ^ 2) < 744 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  constructor <;> linarith

theorem kerrHorizonAreaFactor_gw250114_remnant_bounds :
    (866 / 1000 : ℝ) < kerrHorizonAreaFactor (68 / 100) ∧
    kerrHorizonAreaFactor (68 / 100) < 867 / 1000 := by
  unfold kerrHorizonAreaFactor
  have hlo : (732 / 1000 : ℝ) < Real.sqrt (1 - (68 / 100 : ℝ) ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hhi : Real.sqrt (1 - (68 / 100 : ℝ) ^ 2) < 734 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  constructor <;> linarith

namespace HistoricalSchwarzschildProxy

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

instance : PriorRegimeOf HawkingAreaWitness where
  priorRegime := .GlobalFitQuarantined
  priorNote := "Non-spinning Schwarzschild M^2 proxy evaluated on full-IMR GR-fitted GW150914 masses; omits Kerr spin factor (1 + sqrt(1 - chi^2))/2 and disjoint inspiral/ringdown posteriors."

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

end HistoricalSchwarzschildProxy

end Holography
end PhysProof

namespace PhysProof.Holography
assert_pure_kernel kerrHorizonArea_zero_spin
assert_pure_kernel kerrHorizonAreaFactor_sq_identity
assert_pure_kernel kerrHorizonAreaFactor_lt_one
assert_pure_kernel kerrHorizonArea_lt_schwarzschild
assert_pure_kernel kerrHorizonAreaFactor_gw150914_remnant_bounds
assert_pure_kernel kerrHorizonAreaFactor_gw250114_remnant_bounds
assert_pure_kernel HistoricalSchwarzschildProxy.gw150914_final_area_exceeds_initial_sum
assert_pure_kernel HistoricalSchwarzschildProxy.canonicalHawkingAreaWitness_verified
assert_pure_kernel HistoricalSchwarzschildProxy.area_theorem_falsifier
end PhysProof.Holography
