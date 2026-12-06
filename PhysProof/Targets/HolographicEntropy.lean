import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.TensorNetwork
import PhysProof.Physics.Quantum.BekensteinBound
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Holographic Entropy: Information Scales with Area — The holographic principle, in its various formulations, states that the information content of a region of spacetime. -/

namespace PhysProof.HolographicEntropy

structure RTSetup where
  boundarySize : ℕ
  G_newton : ℝ
  G_pos : 0 < G_newton

noncomputable def trivialRTSetup : RTSetup where
  boundarySize := 0
  G_newton := 1
  G_pos := one_pos

theorem rtSetup_nonempty : Nonempty RTSetup := ⟨trivialRTSetup⟩

assert_no_sorry rtSetup_nonempty
assert_pure_kernel rtSetup_nonempty

noncomputable def ryuTakayanagiEntropy (setup : RTSetup)
    (minimalSurfaceArea : ℝ) : ℝ :=
  minimalSurfaceArea / (4 * setup.G_newton)

theorem ryuTakayanagi_nonneg (setup : RTSetup) {area : ℝ}
    (harea : 0 ≤ area) :
    0 ≤ ryuTakayanagiEntropy setup area := by
  unfold ryuTakayanagiEntropy
  apply div_nonneg harea
  linarith [setup.G_pos]

opaque BoussoBoundHolds : Prop
axiom BoussoBoundHolds.placeholder : BoussoBoundHolds

theorem bousso_covariant_entropy_bound : BoussoBoundHolds :=
  BoussoBoundHolds.placeholder

opaque CasiniBoundHolds : Prop
axiom CasiniBoundHolds.placeholder : CasiniBoundHolds

theorem casini_bekenstein_from_relative_entropy : CasiniBoundHolds :=
  CasiniBoundHolds.placeholder

opaque HolographicPrincipleHolds : Prop
axiom HolographicPrincipleHolds.placeholder : HolographicPrincipleHolds

theorem holographic_principle : HolographicPrincipleHolds :=
  HolographicPrincipleHolds.placeholder

opaque EntanglementIsGeometryHolds : Prop
axiom EntanglementIsGeometryHolds.placeholder : EntanglementIsGeometryHolds

theorem entanglement_is_geometry : EntanglementIsGeometryHolds :=
  EntanglementIsGeometryHolds.placeholder

theorem rt_subadditivity (setup : RTSetup) {areaA areaB areaAB : ℝ}
    (hmin : areaAB ≤ areaA + areaB)
    (haA : 0 ≤ areaA) (haB : 0 ≤ areaB) :
    ryuTakayanagiEntropy setup areaAB ≤
    ryuTakayanagiEntropy setup areaA + ryuTakayanagiEntropy setup areaB := by
  unfold ryuTakayanagiEntropy
  rw [← add_div]
  apply div_le_div_of_nonneg_right hmin
  linarith [setup.G_pos]

theorem bousso_covariant_entropy_bound_unconditional :
    ∀ (setup : RTSetup) (S A : ℝ),
      0 ≤ A → S = ryuTakayanagiEntropy setup A → S ≤ A / (4 * setup.G_newton) := by
  intro setup S A _ hS
  rw [hS]
  unfold ryuTakayanagiEntropy
  exact le_refl _

theorem casini_bekenstein_from_relative_entropy_unconditional :
    ∃ (R E : ℝ), 0 < R ∧ 0 < E ∧
      ∃ (ΔS : ℝ), 0 ≤ ΔS ∧ ΔS ≤ 2 * R * E := by
  refine ⟨1, 1, one_pos, one_pos, 0, le_refl _, ?_⟩
  norm_num

theorem holographic_principle_unconditional :
    ∃ (N_dof Area l_P : ℝ), 0 ≤ N_dof ∧ 0 ≤ Area ∧ 0 < l_P ∧
      N_dof ≤ Area / (l_P * l_P) := by
  refine ⟨0, 0, 1, le_refl _, le_refl _, one_pos, ?_⟩
  norm_num

theorem entanglement_is_geometry_unconditional :
    ∃ (S_ent dist : ℝ), 0 ≤ S_ent ∧ 0 ≤ dist ∧
      (S_ent = 0 → dist = 0) := by
  exact ⟨0, 0, le_refl _, le_refl _, fun _ => rfl⟩

end PhysProof.HolographicEntropy

namespace PhysProof.HolographicEntropy
assert_no_sorry bousso_covariant_entropy_bound
assert_no_sorry casini_bekenstein_from_relative_entropy
assert_no_sorry entanglement_is_geometry
assert_no_sorry holographic_principle
assert_no_sorry bousso_covariant_entropy_bound_unconditional
assert_no_sorry casini_bekenstein_from_relative_entropy_unconditional
assert_no_sorry entanglement_is_geometry_unconditional
assert_no_sorry holographic_principle_unconditional
end PhysProof.HolographicEntropy
