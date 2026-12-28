import PhysProof.Physics.Quantum.OppenheimDecoherenceTradeoff
import PhysProof.Validation.Measurement
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.Metatheory.StatementCoupling

/-! OSSWD Matter-Wave Wedge — Pairs PP-0417 CQ bound with LISA Pathfinder PSD; symbolic bridge. -/

namespace PhysProof.Validation.QuantumGravity.OSSWDMatterWaveWedge

open PhysProof.Physics.Quantum.OppenheimDecoherenceTradeoff

def lpf2016ASDLowRat : ℚ := 51 / 10 ^ 16

def lpf2016ASDUppRat : ℚ := 53 / 10 ^ 16

def lpf2018ASDLowRat : ℚ := 173 / 10 ^ 17

def lpf2018ASDUppRat : ℚ := 175 / 10 ^ 17

def lpf2016AccelerationPSD : PhysProof.Measurement where
  experimentName := "LISA Pathfinder 2016 differential acceleration PSD floor (0.7-20 mHz)"
  source := "Armano et al. (LISA Pathfinder), Phys. Rev. Lett. 116, 231101 (2016)"
  doi := "10.1103/PhysRevLett.116.231101"
  year := 2016
  value := (lpf2016ASDLowRat ^ 2 + lpf2016ASDUppRat ^ 2) / 2
  uncertainty := (lpf2016ASDUppRat ^ 2 - lpf2016ASDLowRat ^ 2) / 2
  uncertainty_nonneg := by
    norm_num [lpf2016ASDLowRat, lpf2016ASDUppRat]
  dimension := ⟨2, 0, -3, 0, 0, 0, 0⟩

def lpf2018AccelerationPSD : PhysProof.Measurement where
  experimentName := "LISA Pathfinder 2018 differential acceleration PSD floor (>2 mHz)"
  source := "Armano et al. (LISA Pathfinder), Phys. Rev. Lett. 120, 061101 (2018)"
  doi := "10.1103/PhysRevLett.120.061101"
  year := 2018
  value := (lpf2018ASDLowRat ^ 2 + lpf2018ASDUppRat ^ 2) / 2
  uncertainty := (lpf2018ASDUppRat ^ 2 - lpf2018ASDLowRat ^ 2) / 2
  uncertainty_nonneg := by
    norm_num [lpf2018ASDLowRat, lpf2018ASDUppRat]
  dimension := ⟨2, 0, -3, 0, 0, 0, 0⟩

noncomputable def lpf2016PSDLow : ℝ :=
  (lpf2016AccelerationPSD.value : ℝ) - lpf2016AccelerationPSD.uncertainty

noncomputable def lpf2016PSDUpp : ℝ :=
  (lpf2016AccelerationPSD.value : ℝ) + lpf2016AccelerationPSD.uncertainty

noncomputable def lpf2018PSDLow : ℝ :=
  (lpf2018AccelerationPSD.value : ℝ) - lpf2018AccelerationPSD.uncertainty

noncomputable def lpf2018PSDUpp : ℝ :=
  (lpf2018AccelerationPSD.value : ℝ) + lpf2018AccelerationPSD.uncertainty

theorem osswd_wedge_product_bound
    {ι μIdx iIdx : Type*}
    [Fintype ι] [Fintype μIdx] [Fintype iIdx]
    (K : CQJumpKernel ι (Fin 1) μIdx iIdx) (μ : μIdx) (i : iIdx)
    (Γ_max D2_max : ℝ)
    (hD0 : (K.D0 0 0).re ≤ Γ_max)
    (hD2 : (K.D2 (μ, i) (μ, i)).re ≤ D2_max) :
    0 ≤ Γ_max ∧ 0 ≤ D2_max ∧ ‖K.D1 (μ, i) 0‖ ^ 2 ≤ 2 * D2_max * Γ_max := by
  classical
  have htr := oppenheim_scalar_tradeoff K μ i
  dsimp only at htr
  rcases htr with ⟨hd0_nn, hd2_nn, hbound⟩
  have hΓ_nn : 0 ≤ Γ_max := le_trans hd0_nn hD0
  have hD2_nn : 0 ≤ D2_max := le_trans hd2_nn hD2
  have hprod : (K.D2 (μ, i) (μ, i)).re * (K.D0 0 0).re ≤ D2_max * Γ_max :=
    mul_le_mul hD2 hD0 hd0_nn hD2_nn
  refine ⟨hΓ_nn, hD2_nn, ?_⟩
  linarith

theorem osswd_wedge_exclusion_abstract
    {ι μIdx iIdx : Type*}
    [Fintype ι] [Fintype μIdx] [Fintype iIdx]
    (K : CQJumpKernel ι (Fin 1) μIdx iIdx) (μ : μIdx) (i : iIdx)
    (Γ_max D2_max : ℝ)
    (hD0 : (K.D0 0 0).re ≤ Γ_max)
    (hD2 : (K.D2 (μ, i) (μ, i)).re ≤ D2_max)
    (hGap : 2 * D2_max * Γ_max < ‖K.D1 (μ, i) 0‖ ^ 2) :
    False := by
  have hle := (osswd_wedge_product_bound K μ i Γ_max D2_max hD0 hD2).2.2
  linarith

theorem lpf_2018_psd_improves_2016 :
    0 < lpf2018PSDLow ∧
      lpf2018PSDLow < lpf2018PSDUpp ∧
      8 * lpf2018PSDUpp < lpf2016PSDLow ∧
      9 * lpf2018PSDUpp < lpf2016PSDUpp ∧
      lpf2016PSDUpp < 10 * lpf2018PSDUpp := by
  unfold lpf2018PSDLow lpf2018PSDUpp lpf2016PSDLow lpf2016PSDUpp
    lpf2018AccelerationPSD lpf2016AccelerationPSD
    lpf2018ASDLowRat lpf2018ASDUppRat lpf2016ASDLowRat lpf2016ASDUppRat
  norm_num

theorem osswd_lpf2018_model_wedge_exclusion
    {ι μIdx iIdx : Type*}
    [Fintype ι] [Fintype μIdx] [Fintype iIdx]
    (K : CQJumpKernel ι (Fin 1) μIdx iIdx) (μ : μIdx) (i : iIdx)
    (Γ_max κ_model : ℝ)
    (hκ : 0 < κ_model)
    (hD0 : (K.D0 0 0).re ≤ Γ_max)
    (hLPF : κ_model * (K.D2 (μ, i) (μ, i)).re ≤ lpf2018PSDUpp)
    (hGap : 2 * lpf2018PSDUpp * Γ_max < κ_model * ‖K.D1 (μ, i) 0‖ ^ 2) :
    False := by
  classical
  have htr := oppenheim_scalar_tradeoff K μ i
  dsimp only at htr
  rcases htr with ⟨hd0_nn, hd2_nn, hbound⟩
  have hΓ_nn : 0 ≤ Γ_max := le_trans hd0_nn hD0
  have hκ_d1 : κ_model * ‖K.D1 (μ, i) 0‖ ^ 2 ≤
      κ_model * (2 * (K.D2 (μ, i) (μ, i)).re * (K.D0 0 0).re) :=
    mul_le_mul_of_nonneg_left hbound hκ.le
  have hκ_d2_nn : 0 ≤ κ_model * (K.D2 (μ, i) (μ, i)).re := mul_nonneg hκ.le hd2_nn
  have hlpf_nn : 0 ≤ lpf2018PSDUpp := le_trans hκ_d2_nn hLPF
  have hprod :
      (κ_model * (K.D2 (μ, i) (μ, i)).re) * (K.D0 0 0).re ≤ lpf2018PSDUpp * Γ_max :=
    mul_le_mul hLPF hD0 hd0_nn hlpf_nn
  have hupper : κ_model * ‖K.D1 (μ, i) 0‖ ^ 2 ≤ 2 * lpf2018PSDUpp * Γ_max := by
    linarith
  linarith

noncomputable def lpf2018AllowedKernel : CQJumpKernel (Fin 1) (Fin 1) (Fin 2) (Fin 1) :=
  sharpRankOneKernel 1 1 (1 / 10 ^ 15)

noncomputable def lpf2016OnlyKernel : CQJumpKernel (Fin 1) (Fin 1) (Fin 2) (Fin 1) :=
  sharpRankOneKernel 1 1 (4 / 10 ^ 15)

private theorem sharp_unit_D0 (Δ : ℝ) :
    ((sharpRankOneKernel 1 1 Δ).D0 0 0).re = 1 := by
  have hem : (sharpRankOneKernel 1 1 Δ).embed 0 = 1 := rfl
  unfold RawCQJumpData.D0
  rw [Matrix.of_apply, Fin.sum_univ_one, hem]
  change ((Matrix.vecMulVec (![1, 1] : Fin 2 → ℂ) (star ![1, 1])) 1 1).re = 1
  simp [Matrix.vecMulVec_apply]

private theorem sharp_unit_D2 (Δ : ℝ) :
    ((sharpRankOneKernel 1 1 Δ).D2 (0, 0) (0, 0)).re = Δ ^ 2 / 2 := by
  unfold sharpRankOneKernel RawCQJumpData.D2
  simp only [Matrix.of_apply, Fin.sum_univ_one, Matrix.vecMulVec_apply, Pi.star_apply,
    Matrix.cons_val_zero, star_one, mul_one]
  have h : ((2 : ℂ)⁻¹) * ((Δ : ℂ) * (Δ : ℂ)) = ((Δ ^ 2 / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h, Complex.ofReal_re]

private theorem sharp_unit_D1_norm (Δ : ℝ) (hΔ : 0 ≤ Δ) :
    ‖(sharpRankOneKernel 1 1 Δ).D1 (0, 0) 0‖ = Δ := by
  have hem : (sharpRankOneKernel 1 1 Δ).embed 0 = 1 := rfl
  unfold RawCQJumpData.D1
  rw [Matrix.of_apply, Fin.sum_univ_one, hem]
  change ‖(Δ : ℂ) * (Matrix.vecMulVec (![1, 1] : Fin 2 → ℂ) (star ![1, 1])) 0 1‖ = Δ
  simp [Matrix.vecMulVec_apply, Complex.norm_real, Real.norm_of_nonneg hΔ]

theorem osswd_lpf2018_allowed_witness :
    let K := lpf2018AllowedKernel
    (K.D0 0 0).re ≤ 1 ∧
      1 * (K.D2 (0, 0) (0, 0)).re ≤ lpf2018PSDUpp ∧
      0 < ‖K.D1 (0, 0) 0‖ ∧
      ‖K.D1 (0, 0) 0‖ ^ 2 = 2 * (K.D2 (0, 0) (0, 0)).re * (K.D0 0 0).re := by
  dsimp only [lpf2018AllowedKernel]
  rw [sharp_unit_D0, sharp_unit_D2, sharp_unit_D1_norm _ (by norm_num)]
  unfold lpf2018PSDUpp lpf2018AccelerationPSD lpf2018ASDLowRat lpf2018ASDUppRat
  norm_num

theorem lpf_2018_excludes_2016_allowed_witness :
    let K := lpf2016OnlyKernel
    (K.D0 0 0).re ≤ 1 ∧
      1 * (K.D2 (0, 0) (0, 0)).re ≤ lpf2016PSDUpp ∧
      lpf2018PSDUpp < 1 * (K.D2 (0, 0) (0, 0)).re ∧
      2 * lpf2018PSDUpp * 1 < 1 * ‖K.D1 (0, 0) 0‖ ^ 2 := by
  dsimp only [lpf2016OnlyKernel]
  rw [sharp_unit_D0, sharp_unit_D2, sharp_unit_D1_norm _ (by norm_num)]
  unfold lpf2016PSDUpp lpf2018PSDUpp lpf2016AccelerationPSD lpf2018AccelerationPSD
    lpf2016ASDLowRat lpf2016ASDUppRat lpf2018ASDLowRat lpf2018ASDUppRat
  norm_num

theorem osswd_wedge_fails_without_cp :
    let R := nonCPTransposeJumpData
    let μ0 : Fin 2 × Fin 2 := (0, 1)
    ¬ transposeMap.IsCompletelyPositive ∧
      (R.D0 0 0).re ≤ 0 ∧
      1 * (R.D2 (μ0, 0) (μ0, 0)).re ≤ lpf2018PSDUpp ∧
      2 * lpf2018PSDUpp * 0 < 1 * ‖R.D1 (μ0, 0) 0‖ ^ 2 := by
  have hnc := non_cp_negative_control_violates_tradeoff
  dsimp only at hnc
  rcases hnc with ⟨hnotcp, _, hD0, hD2, hD1, _, _⟩
  have hlpf_pos : 0 < lpf2018PSDUpp :=
    lt_trans lpf_2018_psd_improves_2016.1 lpf_2018_psd_improves_2016.2.1
  dsimp only
  rw [hD0, hD2, hD1]
  refine ⟨hnotcp, by simp, ?_, ?_⟩
  · simpa using hlpf_pos.le
  · norm_num

assert_no_sorry osswd_wedge_product_bound
assert_no_sorry osswd_wedge_exclusion_abstract
assert_no_sorry lpf_2018_psd_improves_2016
assert_no_sorry osswd_lpf2018_model_wedge_exclusion
assert_no_sorry osswd_lpf2018_allowed_witness
assert_no_sorry lpf_2018_excludes_2016_allowed_witness
assert_no_sorry osswd_wedge_fails_without_cp

assert_pure_kernel osswd_wedge_product_bound
assert_pure_kernel osswd_wedge_exclusion_abstract
assert_pure_kernel lpf_2018_psd_improves_2016
assert_pure_kernel osswd_lpf2018_model_wedge_exclusion
assert_pure_kernel osswd_lpf2018_allowed_witness
assert_pure_kernel lpf_2018_excludes_2016_allowed_witness
assert_pure_kernel osswd_wedge_fails_without_cp

assert_statement_coupled osswd_wedge_product_bound [CQJumpKernel]
assert_statement_coupled osswd_wedge_exclusion_abstract [CQJumpKernel]
assert_statement_coupled lpf_2018_psd_improves_2016
  [lpf2018PSDLow, lpf2018PSDUpp, lpf2016PSDLow, lpf2016PSDUpp]
assert_statement_coupled osswd_lpf2018_model_wedge_exclusion [CQJumpKernel, lpf2018PSDUpp]
assert_statement_coupled osswd_lpf2018_allowed_witness [lpf2018AllowedKernel, lpf2018PSDUpp]
assert_statement_coupled lpf_2018_excludes_2016_allowed_witness
  [lpf2016OnlyKernel, lpf2016PSDUpp, lpf2018PSDUpp]
assert_statement_coupled osswd_wedge_fails_without_cp
  [nonCPTransposeJumpData, transposeMap, lpf2018PSDUpp]

end PhysProof.Validation.QuantumGravity.OSSWDMatterWaveWedge
