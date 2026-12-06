import PhysProof.Validation.CosmologyGravity.GravitationalWaveTest

/-! Hawking Area Theorem — GW250114 witness (LIGO 2025) — Second observational witness of Hawking' area theorem, via the GW250114 binary-black-hole merger. -/

set_option linter.style.longLine false

namespace PhysProof
namespace Holography

theorem gw250114_initial_area_value :
    (gw250114_initial_total_area.value : ℝ) = 240000 := by
  simp [gw250114_initial_total_area]

theorem gw250114_final_area_value :
    (gw250114_final_area.value : ℝ) = 400000 := by
  simp [gw250114_final_area]

theorem gw250114_final_area_exceeds_initial :
    (gw250114_initial_total_area.value : ℝ) <
      (gw250114_final_area.value : ℝ) := by
  simp only [gw250114_initial_total_area, gw250114_final_area]
  push_cast
  norm_num

theorem gw250114_area_ratio_above_one :
    1 < (gw250114_final_area.value : ℝ) / (gw250114_initial_total_area.value : ℝ) := by
  have h_denom_pos :
      (0 : ℝ) < (gw250114_initial_total_area.value : ℝ) := by
    simp only [gw250114_initial_total_area]; push_cast; norm_num
  have h_ineq := gw250114_final_area_exceeds_initial
  rw [lt_div_iff₀ h_denom_pos]
  linarith

structure HawkingAreaWitnessGW250114 where
  initial : Measurement
  final : Measurement

def canonicalHawkingAreaWitnessGW250114 : HawkingAreaWitnessGW250114 where
  initial := gw250114_initial_total_area
  final := gw250114_final_area

theorem canonicalHawkingAreaWitnessGW250114_verified :
    (canonicalHawkingAreaWitnessGW250114.initial.value : ℝ) <
      (canonicalHawkingAreaWitnessGW250114.final.value : ℝ) := by
  simp only [canonicalHawkingAreaWitnessGW250114]
  exact gw250114_final_area_exceeds_initial

theorem canonicalHawkingAreaWitnessGW250114_dimensions :
    canonicalHawkingAreaWitnessGW250114.initial.dimension =
      Dimension.area ∧
    canonicalHawkingAreaWitnessGW250114.final.dimension =
      Dimension.area := by
  refine ⟨?_, ?_⟩
  · rfl
  · rfl

theorem area_theorem_falsifier_gw250114 (T : Prop)
    (hT : T → (gw250114_final_area.value : ℝ) <
              (gw250114_initial_total_area.value : ℝ)) : ¬ T := by
  intro ht
  have h_falsify := hT ht
  have h_truth := gw250114_final_area_exceeds_initial
  linarith

end Holography
end PhysProof
