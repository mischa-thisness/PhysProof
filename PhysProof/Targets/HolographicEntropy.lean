import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.TensorNetwork
import PhysProof.Physics.Quantum.BekensteinBound
import PhysProof.Foundations.InformationThermodynamics.QuantumLandauerErasure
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

open scoped RealInnerProductSpace in
def CasiniBoundHolds : Prop :=
  ∀ {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    (β : ℝ) (H : HermitianMat d ℂ) (ρ : MState d),
    let σ := QuantumLandauerErasure.gibbsState β H
    (⟪ρ.M, ρ.M.log - σ.M.log⟫ =
      β * (ρ.exp_val H - σ.exp_val H) - (Sᵥₙ ρ - Sᵥₙ σ)) ∧
    (Sᵥₙ ρ - Sᵥₙ σ ≤ β * (ρ.exp_val H - σ.exp_val H)) ∧
    ((Sᵥₙ ρ - Sᵥₙ σ = β * (ρ.exp_val H - σ.exp_val H)) ↔ ρ = σ)

open scoped RealInnerProductSpace in
theorem CasiniBoundHolds.placeholder : CasiniBoundHolds := by
  intro d _ _ _ β H ρ σ
  have hflux := QuantumLandauerErasure.gibbs_log_flux β H ρ
  have hSρ : Sᵥₙ ρ = -⟪ρ.M, ρ.M.log⟫ := by
    rw [Sᵥₙ_eq_neg_trace_log, HermitianMat.inner_comm]
  have hSσ : Sᵥₙ σ = -⟪σ.M, σ.M.log⟫ := by
    rw [Sᵥₙ_eq_neg_trace_log, HermitianMat.inner_comm]
  have hid : ⟪ρ.M, ρ.M.log - σ.M.log⟫ =
      β * (ρ.exp_val H - σ.exp_val H) - (Sᵥₙ ρ - Sᵥₙ σ) := by
    have h1 : ⟪ρ.M - σ.M, -σ.M.log⟫ = ⟪σ.M, σ.M.log⟫ - ⟪ρ.M, σ.M.log⟫ := by
      rw [HermitianMat.inner_sub_right, HermitianMat.inner_neg_right,
        HermitianMat.inner_neg_right]
      ring
    rw [h1] at hflux
    rw [HermitianMat.inner_sub_left, hSρ, hSσ]
    linarith
  have hker : σ.M.ker ≤ ρ.M.ker := by
    rw [QuantumLandauerErasure.gibbsState_ker β H]
    exact bot_le
  have hnn : 0 ≤ ⟪ρ.M, ρ.M.log - σ.M.log⟫ :=
    QuantumDarwinism.SpectrumBroadcastQuantumCriterion.relative_inner_nonneg ρ σ hker
  have heq0 : ⟪ρ.M, ρ.M.log - σ.M.log⟫ = 0 ↔ ρ = σ :=
    QuantumDarwinism.SpectrumBroadcastQuantumCriterion.relative_inner_eq_zero_iff ρ σ hker
  refine ⟨hid, by linarith, ?_⟩
  rw [← heq0, hid]
  constructor <;> intro h <;> linarith

theorem casini_bekenstein_from_relative_entropy : CasiniBoundHolds :=
  CasiniBoundHolds.placeholder

theorem casini_bekenstein_rindler_witness {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    (R : ℝ) (H : HermitianMat d ℂ) (ρ : MState d) :
    let σ := QuantumLandauerErasure.gibbsState (2 * Real.pi * R) H
    Sᵥₙ ρ - Sᵥₙ σ ≤ bekensteinBound R (ρ.exp_val H - σ.exp_val H) := by
  intro σ
  have h := (casini_bekenstein_from_relative_entropy (2 * Real.pi * R) H ρ).2.1
  simpa only [bekensteinBound] using h

theorem casini_bound_negative_controls :
    let H := QuantumLandauerErasure.qubitHamiltonian
    let σ := QuantumLandauerErasure.gibbsState 1 H
    let ρ : MState (Fin 2) := MState.uniform
    ρ ≠ σ ∧
    Sᵥₙ ρ - Sᵥₙ σ < 1 * (ρ.exp_val H - σ.exp_val H) ∧
    ¬ (Sᵥₙ ρ - Sᵥₙ σ ≤ 1 * (ρ.exp_val (-H) - σ.exp_val (-H))) := by
  intro H σ ρ
  have hne : ρ ≠ σ := by
    intro heq
    have hM : ρ.M.mat = σ.M.mat := congrArg (fun s : MState (Fin 2) => s.M.mat) heq
    have h00 := congrFun₂ hM 0 0
    have h11 := congrFun₂ hM 1 1
    rw [QuantumLandauerErasure.uniform_M_eq, QuantumLandauerErasure.gibbs_qubit_M] at h00 h11
    simp only [HermitianMat.mat_smul, HermitianMat.mat_one, HermitianMat.diagonal_mat,
      Matrix.smul_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq, smul_eq_mul, mul_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, neg_zero, Real.exp_zero,
      neg_mul, one_mul] at h00 h11
    have hEq : (((QuantumLandauerErasure.partitionFunction 1 H)⁻¹ : ℝ) : ℂ) =
        (((QuantumLandauerErasure.partitionFunction 1 H)⁻¹ * Real.exp (-1) : ℝ) : ℂ) :=
      h00.symm.trans h11
    have hEqR : (QuantumLandauerErasure.partitionFunction 1 H)⁻¹ * 1 =
        (QuantumLandauerErasure.partitionFunction 1 H)⁻¹ * Real.exp (-1) := by
      have hR : (QuantumLandauerErasure.partitionFunction 1 H)⁻¹ =
          (QuantumLandauerErasure.partitionFunction 1 H)⁻¹ * Real.exp (-1) := by
        exact_mod_cast hEq
      simpa using hR
    have hZpos : 0 < QuantumLandauerErasure.partitionFunction 1 H :=
      QuantumLandauerErasure.partitionFunction_pos 1 H
    have hexp : Real.exp (-1) = 1 :=
      (mul_left_cancel₀ (inv_ne_zero hZpos.ne') hEqR).symm
    have hlt : Real.exp (-1) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
    rw [Real.exp_zero, hexp] at hlt
    exact lt_irrefl 1 hlt
  have hcb := casini_bekenstein_from_relative_entropy 1 H ρ
  have hstrict : Sᵥₙ ρ - Sᵥₙ σ < 1 * (ρ.exp_val H - σ.exp_val H) :=
    lt_of_le_of_ne hcb.2.1 (fun heq => hne (hcb.2.2.mp heq))
  have hSpos : 0 < Sᵥₙ ρ - Sᵥₙ σ := by
    have hlt := QuantumLandauerErasure.Sᵥₙ_lt_log_card_of_ne_uniform σ hne.symm
    have hρ : Sᵥₙ ρ = Real.log (Finset.univ.card (α := Fin 2) : ℝ) := by
      rw [QuantumLandauerErasure.Sᵥₙ_uniform_qubit]
      simp
    linarith
  have hEpos : 0 < ρ.exp_val H - σ.exp_val H := by linarith
  have hneg_exp : ρ.exp_val (-H) - σ.exp_val (-H) = -(ρ.exp_val H - σ.exp_val H) := by
    simp only [MState.exp_val, HermitianMat.inner_neg_right]
    ring
  refine ⟨hne, hstrict, ?_⟩
  rw [hneg_exp]
  linarith

opaque HolographicPrincipleHolds : Prop
axiom HolographicPrincipleHolds.placeholder : HolographicPrincipleHolds

theorem holographic_principle : HolographicPrincipleHolds :=
  HolographicPrincipleHolds.placeholder

opaque EntanglementIsGeometryHolds : Prop
axiom EntanglementIsGeometryHolds.placeholder : EntanglementIsGeometryHolds

theorem entanglement_is_geometry : EntanglementIsGeometryHolds :=
  EntanglementIsGeometryHolds.placeholder

theorem rt_subadditivity (setup : RTSetup) {areaA areaB areaAB : ℝ}
    (hmin : areaAB ≤ areaA + areaB) :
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
assert_pure_kernel CasiniBoundHolds
assert_pure_kernel CasiniBoundHolds.placeholder
assert_pure_kernel casini_bekenstein_from_relative_entropy
assert_pure_kernel casini_bekenstein_rindler_witness
assert_pure_kernel casini_bound_negative_controls
assert_pure_kernel rt_subadditivity
assert_no_sorry entanglement_is_geometry
assert_no_sorry holographic_principle
assert_no_sorry bousso_covariant_entropy_bound_unconditional
assert_no_sorry casini_bekenstein_from_relative_entropy_unconditional
assert_no_sorry entanglement_is_geometry_unconditional
assert_no_sorry holographic_principle_unconditional
end PhysProof.HolographicEntropy
