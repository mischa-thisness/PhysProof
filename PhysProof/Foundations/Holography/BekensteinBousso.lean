import PhysProof.Validation.QuantumGravity.BekensteinTest
import PhysProof.Validation.QuantumGravity.BoussoBoundTest
import PhysProof.Validation.CosmologyGravity.GravitationalWaveTest
import PhysProof.Util.AssertPureKernel

/-! Bekenstein-Bousso Holographic Triangle — Structural module formalising the three regimes of the holographic entropy bound as a type-level Triangle. -/

set_option linter.style.longLine false

namespace PhysProof
namespace Holography

structure BekensteinBoussoTriangle where
  bekenstein_side : Measurement
  bousso_side : Measurement
  saturation_side : Measurement

def canonicalBekensteinBoussoTriangle : BekensteinBoussoTriangle where
  bekenstein_side := m87_mass
  bousso_side := universe_entropy_egan_lineweaver_log10
  saturation_side := schwarzschild_bousso_saturation_ratio

theorem canonicalBekensteinBoussoTriangle_bekenstein :
    canonicalBekensteinBoussoTriangle.bekenstein_side = m87_mass := rfl

theorem canonicalBekensteinBoussoTriangle_bousso :
    canonicalBekensteinBoussoTriangle.bousso_side =
      universe_entropy_egan_lineweaver_log10 := rfl

theorem canonicalBekensteinBoussoTriangle_saturation :
    canonicalBekensteinBoussoTriangle.saturation_side =
      schwarzschild_bousso_saturation_ratio := rfl

theorem canonicalTriangle_saturation_equals_one :
    (canonicalBekensteinBoussoTriangle.saturation_side.value : ℝ) = 1 := by
  simp [canonicalBekensteinBoussoTriangle, schwarzschild_bousso_saturation_ratio]

theorem canonicalTriangle_bousso_consistent :
    (canonicalBekensteinBoussoTriangle.bousso_side.value : ℝ) +
      (canonicalBekensteinBoussoTriangle.bousso_side.uncertainty : ℝ) <
      (cosmic_horizon_bousso_bound_log10.value : ℝ) -
      (cosmic_horizon_bousso_bound_log10.uncertainty : ℝ) := by
  simp only [canonicalBekensteinBoussoTriangle,
             universe_entropy_egan_lineweaver_log10,
             cosmic_horizon_bousso_bound_log10]
  norm_num

theorem canonicalTriangle_bekenstein_positive :
    (0 : ℝ) < (canonicalBekensteinBoussoTriangle.bekenstein_side.value : ℝ) := by
  simp only [canonicalBekensteinBoussoTriangle, m87_mass]
  norm_num

theorem bekenstein_bousso_triangle_sides_dimensional_types :
    canonicalBekensteinBoussoTriangle.bekenstein_side.dimension =
      Dimension.mass_ ∧
    canonicalBekensteinBoussoTriangle.bousso_side.dimension =
      Dimension.dimensionless ∧
    canonicalBekensteinBoussoTriangle.saturation_side.dimension =
      Dimension.dimensionless := by
  refine ⟨?_, ?_, ?_⟩
  · rfl
  · rfl
  · rfl

theorem bekenstein_bousso_triangle_all_nonneg :
    (0 : ℝ) ≤ (canonicalBekensteinBoussoTriangle.bekenstein_side.value : ℝ) ∧
    (0 : ℝ) ≤ (canonicalBekensteinBoussoTriangle.bousso_side.value : ℝ) ∧
    (0 : ℝ) ≤ (canonicalBekensteinBoussoTriangle.saturation_side.value : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [canonicalBekensteinBoussoTriangle, m87_mass]; norm_num
  · simp only [canonicalBekensteinBoussoTriangle,
               universe_entropy_egan_lineweaver_log10]; norm_num
  · simp only [canonicalBekensteinBoussoTriangle,
               schwarzschild_bousso_saturation_ratio]; norm_num

structure BekensteinBoussoTetrahedron extends BekensteinBoussoTriangle where
  dynamic_formation_side : Measurement

def canonicalBekensteinBoussoTetrahedron : BekensteinBoussoTetrahedron where
  bekenstein_side := m87_mass
  bousso_side := universe_entropy_egan_lineweaver_log10
  saturation_side := schwarzschild_bousso_saturation_ratio
  dynamic_formation_side := gw150914_final_mass

theorem canonicalTetrahedron_toTriangle :
    canonicalBekensteinBoussoTetrahedron.toBekensteinBoussoTriangle =
      canonicalBekensteinBoussoTriangle := rfl

theorem canonicalTetrahedron_dynamic :
    canonicalBekensteinBoussoTetrahedron.dynamic_formation_side =
      gw150914_final_mass := rfl

theorem canonicalTetrahedron_dynamic_positive :
    (0 : ℝ) < (canonicalBekensteinBoussoTetrahedron.dynamic_formation_side.value : ℝ) := by
  simp only [canonicalBekensteinBoussoTetrahedron, gw150914_final_mass]
  norm_num

theorem canonicalTetrahedron_dynamic_exceeds_secondary :
    (canonicalBekensteinBoussoTetrahedron.dynamic_formation_side.value : ℝ) >
      (gw150914_secondary_initial_mass.value : ℝ) := by
  simp only [canonicalBekensteinBoussoTetrahedron, gw150914_final_mass,
             gw150914_secondary_initial_mass]
  norm_num

theorem canonicalTetrahedron_dynamic_exceeds_primary :
    (canonicalBekensteinBoussoTetrahedron.dynamic_formation_side.value : ℝ) >
      (gw150914_primary_initial_mass.value : ℝ) := by
  simp only [canonicalBekensteinBoussoTetrahedron, gw150914_final_mass,
             gw150914_primary_initial_mass]
  norm_num

theorem bekenstein_bousso_tetrahedron_all_positive :
    (0 : ℝ) < (canonicalBekensteinBoussoTetrahedron.bekenstein_side.value : ℝ) ∧
    (0 : ℝ) < (canonicalBekensteinBoussoTetrahedron.bousso_side.value : ℝ) ∧
    (0 : ℝ) < (canonicalBekensteinBoussoTetrahedron.saturation_side.value : ℝ) ∧
    (0 : ℝ) <
      (canonicalBekensteinBoussoTetrahedron.dynamic_formation_side.value : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [canonicalBekensteinBoussoTetrahedron, m87_mass]; norm_num
  · simp only [canonicalBekensteinBoussoTetrahedron,
               universe_entropy_egan_lineweaver_log10]; norm_num
  · simp only [canonicalBekensteinBoussoTetrahedron,
               schwarzschild_bousso_saturation_ratio]; norm_num
  · simp only [canonicalBekensteinBoussoTetrahedron, gw150914_final_mass]
    norm_num

def face_static_triangle : BekensteinBoussoTriangle :=
  canonicalBekensteinBoussoTetrahedron.toBekensteinBoussoTriangle

def face_bekenstein_saturation_dynamic : BekensteinBoussoTriangle where
  bekenstein_side := canonicalBekensteinBoussoTetrahedron.bekenstein_side
  bousso_side := canonicalBekensteinBoussoTetrahedron.saturation_side
  saturation_side := canonicalBekensteinBoussoTetrahedron.dynamic_formation_side

def face_bekenstein_bousso_dynamic : BekensteinBoussoTriangle where
  bekenstein_side := canonicalBekensteinBoussoTetrahedron.bekenstein_side
  bousso_side := canonicalBekensteinBoussoTetrahedron.bousso_side
  saturation_side := canonicalBekensteinBoussoTetrahedron.dynamic_formation_side

def face_saturation_bousso_dynamic : BekensteinBoussoTriangle where
  bekenstein_side := canonicalBekensteinBoussoTetrahedron.saturation_side
  bousso_side := canonicalBekensteinBoussoTetrahedron.bousso_side
  saturation_side := canonicalBekensteinBoussoTetrahedron.dynamic_formation_side

theorem face_static_triangle_eq :
    face_static_triangle = canonicalBekensteinBoussoTriangle := rfl

end Holography
end PhysProof

namespace PhysProof.Holography
assert_pure_kernel canonicalBekensteinBoussoTriangle_bekenstein
assert_pure_kernel canonicalBekensteinBoussoTriangle_bousso
assert_pure_kernel canonicalBekensteinBoussoTriangle_saturation
assert_pure_kernel canonicalTriangle_saturation_equals_one
assert_pure_kernel bekenstein_bousso_tetrahedron_all_positive
end PhysProof.Holography
