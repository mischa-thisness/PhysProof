import PhysProof.Foundations.InformationThermodynamics.ThermoTriangle

/-! Ultimate Laptop — Lloyd 2000 Computational Capacity Synthesis — Promotes Seth Lloyd' Nature synthesis of MT/ML/Bekenstein into a structural Foundations module. -/

set_option linter.style.longLine false

namespace PhysProof
namespace InformationThermodynamics

structure UltimateLaptop where
  mass_kg : ℚ
  volume_m3 : ℚ
  ops_per_second_ceiling : ℚ
  bit_capacity_ceiling : ℚ
  mass_pos : 0 < mass_kg
  volume_nonneg : 0 ≤ volume_m3

def liter_laptop : UltimateLaptop where
  mass_kg := 1
  volume_m3 := 1 / 1000
  ops_per_second_ceiling := 54258 * 10 ^ 46
  bit_capacity_ceiling := 213 * 10 ^ 29
  mass_pos := by norm_num
  volume_nonneg := by norm_num

def black_hole_computer : UltimateLaptop where
  mass_kg := 1
  volume_m3 := 0
  ops_per_second_ceiling := 54258 * 10 ^ 46
  bit_capacity_ceiling := 3827 * 10 ^ 13
  mass_pos := by norm_num
  volume_nonneg := by norm_num

theorem liter_laptop_lloyd_ceiling :
    liter_laptop.ops_per_second_ceiling = 54258 * 10 ^ 46 := rfl

theorem black_hole_computer_lloyd_ceiling :
    black_hole_computer.ops_per_second_ceiling = 54258 * 10 ^ 46 := rfl

theorem liter_and_black_hole_share_ops_ceiling :
    liter_laptop.ops_per_second_ceiling =
      black_hole_computer.ops_per_second_ceiling := rfl

theorem black_hole_below_liter_bit_capacity :
    black_hole_computer.bit_capacity_ceiling <
      liter_laptop.bit_capacity_ceiling := by
  simp only [black_hole_computer, liter_laptop]
  norm_num

theorem liter_laptop_ceilings_positive :
    (0 : ℚ) < liter_laptop.ops_per_second_ceiling ∧
    (0 : ℚ) < liter_laptop.bit_capacity_ceiling := by
  refine ⟨?_, ?_⟩ <;> simp only [liter_laptop] <;> positivity

theorem black_hole_computer_ceilings_positive :
    (0 : ℚ) < black_hole_computer.ops_per_second_ceiling ∧
    (0 : ℚ) < black_hole_computer.bit_capacity_ceiling := by
  refine ⟨?_, ?_⟩ <;> simp only [black_hole_computer] <;> positivity

theorem lloyd_coefficient_in_tetrahedron :
    ∃ side ∈ ({canonicalTetrahedron.landauer_side,
               canonicalTetrahedron.szilard_side,
               canonicalTetrahedron.speed_limit_side,
               canonicalTetrahedron.operational_time_side} : Set _),
      side.year = 1945 ∨ side.year = 1929 ∨ side.year = 2014 := by
  refine ⟨canonicalTetrahedron.speed_limit_side, ?_, ?_⟩
  · simp
  · left
    simp [canonicalTetrahedron, mandelstam_tamm_saturation_coefficient]

theorem operational_vertex_year_2014 :
    canonicalTetrahedron.operational_time_side.year = 2014 := by
  simp [canonicalTetrahedron, moreva_2014_external_visibility]

def lloyd_rational_ceiling : ℚ := 6366 / 10000

theorem lloyd_rational_ceiling_lt_one :
    lloyd_rational_ceiling < 1 := by
  simp [lloyd_rational_ceiling]; norm_num

theorem lloyd_rational_ceiling_eq_qsl_value :
    lloyd_rational_ceiling = lloyd_computation_ceiling_coefficient.value := by
  simp [lloyd_rational_ceiling, lloyd_computation_ceiling_coefficient]

theorem lloyd_2000_ultimate_laptop_synthesis :
    liter_laptop.ops_per_second_ceiling =
      black_hole_computer.ops_per_second_ceiling ∧
    black_hole_computer.bit_capacity_ceiling <
      liter_laptop.bit_capacity_ceiling ∧
    (0 : ℚ) < liter_laptop.ops_per_second_ceiling ∧
    lloyd_rational_ceiling < 1 := by
  refine ⟨liter_and_black_hole_share_ops_ceiling, ?_, ?_, ?_⟩
  · exact black_hole_below_liter_bit_capacity
  · exact liter_laptop_ceilings_positive.1
  · exact lloyd_rational_ceiling_lt_one

end InformationThermodynamics
end PhysProof
