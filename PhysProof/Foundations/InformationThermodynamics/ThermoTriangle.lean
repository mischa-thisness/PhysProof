import PhysProof.Validation.LandauerTest
import PhysProof.Validation.InformationEngineTest
import PhysProof.Validation.QuantumSpeedLimitTest
import PhysProof.Validation.PageWoottersTimeEmergenceTest
import PhysProof.Util.AssertPureKernel

/-! Thermo Triangle — Structural module formalising the session-271 observation that three information-theoretic bounds in PhysProof. -/

set_option linter.style.longLine false

namespace PhysProof
namespace InformationThermodynamics

structure Triangle where
  landauer_side : Measurement
  szilard_side : Measurement
  speed_limit_side : Measurement

def canonicalTriangle : Triangle where
  landauer_side := landauer_erasure_jun
  szilard_side := szilard_theoretical_ceiling
  speed_limit_side := mandelstam_tamm_saturation_coefficient

theorem canonicalTriangle_landauer :
    canonicalTriangle.landauer_side = landauer_erasure_jun := rfl

theorem canonicalTriangle_szilard :
    canonicalTriangle.szilard_side = szilard_theoretical_ceiling := rfl

theorem canonicalTriangle_speed_limit :
    canonicalTriangle.speed_limit_side = mandelstam_tamm_saturation_coefficient := rfl

theorem landauer_jun_szilard_normalized_agree :
    |((landauer_erasure_jun.value : ℝ) - 1)| ≤
      (landauer_erasure_jun.uncertainty : ℝ) := by
  simp only [landauer_erasure_jun]
  rw [abs_le]
  refine ⟨?_, ?_⟩ <;> push_cast <;> norm_num

theorem landauer_berut_above_saturation :
    1 < (landauer_erasure_berut.value : ℝ) := by
  simp only [landauer_erasure_berut]; norm_num

theorem szilard_ceiling_in_kt_ln2_units :
    (szilard_theoretical_ceiling.value : ℝ) / (693 / 1000) = 1 := by
  simp only [szilard_theoretical_ceiling]; norm_num

theorem triangle_sides_dimensional_types :
    canonicalTriangle.landauer_side.dimension = Dimension.energy ∧
    canonicalTriangle.szilard_side.dimension = Dimension.dimensionless ∧
    canonicalTriangle.speed_limit_side.dimension = Dimension.dimensionless := by
  refine ⟨?_, ?_, ?_⟩
  · rfl
  · rfl
  · rfl

theorem triangle_numeric_hierarchy :
    (landauer_erasure_jun.value : ℝ) <
      (landauer_erasure_berut.value : ℝ) ∧
    (landauer_erasure_berut.value : ℝ) <
      (mandelstam_tamm_saturation_coefficient.value : ℝ) := by
  refine ⟨?_, ?_⟩
  · simp only [landauer_erasure_berut, landauer_erasure_jun]; norm_num
  · simp only [landauer_erasure_berut,
               mandelstam_tamm_saturation_coefficient]
    norm_num

theorem page_wootters_ceiling_below_mt_coefficient :
    (page_wootters_qm_ceiling.value : ℝ) <
      (mandelstam_tamm_saturation_coefficient.value : ℝ) := by
  simp only [page_wootters_qm_ceiling,
             mandelstam_tamm_saturation_coefficient]
  norm_num

theorem moreva_below_both_side_3_coefficients :
    (moreva_2014_external_visibility.value : ℝ) <
      (page_wootters_qm_ceiling.value : ℝ) ∧
    (moreva_2014_external_visibility.value : ℝ) <
      (mandelstam_tamm_saturation_coefficient.value : ℝ) := by
  refine ⟨?_, ?_⟩
  · simp only [moreva_2014_external_visibility, page_wootters_qm_ceiling]
    norm_num
  · simp only [moreva_2014_external_visibility,
               mandelstam_tamm_saturation_coefficient]
    norm_num

structure Tetrahedron extends Triangle where
  operational_time_side : Measurement

def canonicalTetrahedron : Tetrahedron where
  landauer_side := landauer_erasure_jun
  szilard_side := szilard_theoretical_ceiling
  speed_limit_side := mandelstam_tamm_saturation_coefficient
  operational_time_side := moreva_2014_external_visibility

theorem canonicalTetrahedron_toTriangle :
    canonicalTetrahedron.toTriangle = canonicalTriangle := rfl

theorem canonicalTetrahedron_operational :
    canonicalTetrahedron.operational_time_side =
      moreva_2014_external_visibility := rfl

theorem operational_below_mt_theoretical :
    (canonicalTetrahedron.operational_time_side.value : ℝ) <
      (canonicalTetrahedron.speed_limit_side.value : ℝ) := by
  simp only [canonicalTetrahedron,
             moreva_2014_external_visibility,
             mandelstam_tamm_saturation_coefficient]
  norm_num

theorem operational_below_pw_ceiling :
    (canonicalTetrahedron.operational_time_side.value : ℝ) <
      (page_wootters_qm_ceiling.value : ℝ) := by
  simp only [canonicalTetrahedron,
             moreva_2014_external_visibility,
             page_wootters_qm_ceiling]
  norm_num

theorem tetrahedron_four_vertex_hierarchy :
    (canonicalTetrahedron.operational_time_side.value : ℝ) <
      (canonicalTetrahedron.landauer_side.value : ℝ) ∧
    (canonicalTetrahedron.landauer_side.value : ℝ) <
      (landauer_erasure_berut.value : ℝ) ∧
    (landauer_erasure_berut.value : ℝ) <
      (canonicalTetrahedron.speed_limit_side.value : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [canonicalTetrahedron,
               moreva_2014_external_visibility,
               landauer_erasure_jun]
    norm_num
  · simp only [canonicalTetrahedron,
               landauer_erasure_jun,
               landauer_erasure_berut]
    norm_num
  · simp only [canonicalTetrahedron,
               landauer_erasure_berut,
               mandelstam_tamm_saturation_coefficient]
    norm_num

def face_theoretical_triangle : Triangle := canonicalTetrahedron.toTriangle

def face_landauer_szilard_operational : Triangle where
  landauer_side := canonicalTetrahedron.landauer_side
  szilard_side := canonicalTetrahedron.szilard_side
  speed_limit_side := canonicalTetrahedron.operational_time_side

def face_landauer_mt_operational : Triangle where
  landauer_side := canonicalTetrahedron.landauer_side
  szilard_side := canonicalTetrahedron.speed_limit_side
  speed_limit_side := canonicalTetrahedron.operational_time_side

def face_szilard_mt_operational : Triangle where
  landauer_side := canonicalTetrahedron.szilard_side
  szilard_side := canonicalTetrahedron.speed_limit_side
  speed_limit_side := canonicalTetrahedron.operational_time_side

theorem face_theoretical_triangle_eq :
    face_theoretical_triangle = canonicalTriangle := rfl

theorem tetrahedron_all_vertices_positive :
    (0 : ℝ) < (canonicalTetrahedron.landauer_side.value : ℝ) ∧
    (0 : ℝ) < (canonicalTetrahedron.szilard_side.value : ℝ) ∧
    (0 : ℝ) < (canonicalTetrahedron.speed_limit_side.value : ℝ) ∧
    (0 : ℝ) < (canonicalTetrahedron.operational_time_side.value : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [canonicalTetrahedron, landauer_erasure_jun]; norm_num
  · simp only [canonicalTetrahedron, szilard_theoretical_ceiling]; norm_num
  · simp only [canonicalTetrahedron,
               mandelstam_tamm_saturation_coefficient]; norm_num
  · simp only [canonicalTetrahedron,
               moreva_2014_external_visibility]; norm_num

end InformationThermodynamics
end PhysProof

namespace PhysProof.InformationThermodynamics
assert_pure_kernel canonicalTriangle_landauer
assert_pure_kernel canonicalTriangle_szilard
assert_pure_kernel canonicalTriangle_speed_limit
assert_pure_kernel triangle_numeric_hierarchy
assert_pure_kernel tetrahedron_four_vertex_hierarchy
end PhysProof.InformationThermodynamics
