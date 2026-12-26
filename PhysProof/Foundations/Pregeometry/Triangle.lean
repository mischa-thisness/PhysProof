import PhysProof.Validation.QuantumGravity.BenincasaDowkerTest
import PhysProof.Validation.QuantumGravity.SpinNetworkTest
import PhysProof.Validation.QuantumGravity.LoopQuantumCosmologyBounceTest
import PhysProof.Util.AssertPureKernel

/-! Pregeometry Triangle — Discrete-Minimum Discretizations — Third Triangle family in PhysProof's structural-foundations catalogue. -/

set_option linter.style.longLine false

namespace PhysProof
namespace Pregeometry

structure Triangle where
  causal_set_side : Measurement
  spin_network_side : Measurement
  lqc_bounce_side : Measurement

def canonicalTriangle : Triangle where
  causal_set_side := bd_2d_single_element_action
  spin_network_side := lqg_min_nonzero_spin_label
  lqc_bounce_side := lqc_area_gap_over_planck_squared

theorem canonicalTriangle_causal_set :
    canonicalTriangle.causal_set_side = bd_2d_single_element_action := rfl

theorem canonicalTriangle_spin_network :
    canonicalTriangle.spin_network_side = lqg_min_nonzero_spin_label := rfl

theorem canonicalTriangle_lqc_bounce :
    canonicalTriangle.lqc_bounce_side = lqc_area_gap_over_planck_squared := rfl

theorem causal_set_value_eq_one :
    (canonicalTriangle.causal_set_side.value : ℝ) = 1 := by
  simp [canonicalTriangle, bd_2d_single_element_action]

theorem spin_network_value_eq_one :
    (canonicalTriangle.spin_network_side.value : ℝ) = 1 := by
  simp [canonicalTriangle, lqg_min_nonzero_spin_label]

theorem lqc_bounce_value_eq_five_seventeen :
    (canonicalTriangle.lqc_bounce_side.value : ℝ) = 517 / 100 := by
  simp [canonicalTriangle, lqc_area_gap_over_planck_squared]

theorem triangle_minimum_quantum :
    (canonicalTriangle.causal_set_side.value : ℝ) ≥ 1 ∧
    (canonicalTriangle.spin_network_side.value : ℝ) ≥ 1 ∧
    (canonicalTriangle.lqc_bounce_side.value : ℝ) ≥ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [canonicalTriangle, bd_2d_single_element_action]; norm_num
  · simp only [canonicalTriangle, lqg_min_nonzero_spin_label]; norm_num
  · simp only [canonicalTriangle, lqc_area_gap_over_planck_squared]; norm_num

theorem triangle_all_positive :
    (0 : ℝ) < (canonicalTriangle.causal_set_side.value : ℝ) ∧
    (0 : ℝ) < (canonicalTriangle.spin_network_side.value : ℝ) ∧
    (0 : ℝ) < (canonicalTriangle.lqc_bounce_side.value : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [canonicalTriangle, bd_2d_single_element_action]; norm_num
  · simp only [canonicalTriangle, lqg_min_nonzero_spin_label]; norm_num
  · simp only [canonicalTriangle, lqc_area_gap_over_planck_squared]; norm_num

theorem triangle_sides_dimensional_types :
    canonicalTriangle.causal_set_side.dimension = Dimension.dimensionless ∧
    canonicalTriangle.spin_network_side.dimension = Dimension.dimensionless ∧
    canonicalTriangle.lqc_bounce_side.dimension = Dimension.dimensionless := by
  refine ⟨?_, ?_, ?_⟩
  · rfl
  · rfl
  · rfl

structure Tetrahedron extends Triangle where
  operational_calibration_side : Measurement

def canonicalTetrahedron : Tetrahedron where
  causal_set_side := bd_2d_single_element_action
  spin_network_side := lqg_min_nonzero_spin_label
  lqc_bounce_side := lqc_area_gap_over_planck_squared
  operational_calibration_side := lqg_barbero_immirzi_parameter

theorem canonicalTetrahedron_toTriangle :
    canonicalTetrahedron.toTriangle = canonicalTriangle := rfl

theorem canonicalTetrahedron_operational :
    canonicalTetrahedron.operational_calibration_side =
      lqg_barbero_immirzi_parameter := rfl

theorem canonicalTetrahedron_operational_positive :
    (0 : ℝ) <
      (canonicalTetrahedron.operational_calibration_side.value : ℝ) := by
  simp only [canonicalTetrahedron, lqg_barbero_immirzi_parameter]
  norm_num

theorem operational_below_minimum_quantum_threshold :
    (canonicalTetrahedron.operational_calibration_side.value : ℝ) < 1 := by
  simp only [canonicalTetrahedron, lqg_barbero_immirzi_parameter]
  norm_num

theorem tetrahedron_all_positive :
    (0 : ℝ) < (canonicalTetrahedron.causal_set_side.value : ℝ) ∧
    (0 : ℝ) < (canonicalTetrahedron.spin_network_side.value : ℝ) ∧
    (0 : ℝ) < (canonicalTetrahedron.lqc_bounce_side.value : ℝ) ∧
    (0 : ℝ) <
      (canonicalTetrahedron.operational_calibration_side.value : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [canonicalTetrahedron, bd_2d_single_element_action]; norm_num
  · simp only [canonicalTetrahedron, lqg_min_nonzero_spin_label]; norm_num
  · simp only [canonicalTetrahedron, lqc_area_gap_over_planck_squared]
    norm_num
  · simp only [canonicalTetrahedron, lqg_barbero_immirzi_parameter]
    norm_num

end Pregeometry
end PhysProof

namespace PhysProof.Pregeometry
assert_pure_kernel canonicalTriangle_causal_set
assert_pure_kernel canonicalTriangle_spin_network
assert_pure_kernel canonicalTriangle_lqc_bounce
assert_pure_kernel triangle_minimum_quantum
assert_pure_kernel tetrahedron_all_positive
end PhysProof.Pregeometry
