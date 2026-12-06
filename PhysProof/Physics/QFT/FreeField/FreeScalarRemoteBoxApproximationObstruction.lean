import PhysProof.Physics.QFT.FreeField.FreeScalarTubeApproximationError
import PhysProof.Physics.QFT.FreeField.FreeScalarSpatialExponentialClustering

/-! A uniform approximation obstruction in distant translated boxes — An actual nonzero target covariance forces a positive forward-vacuum error for every operator in a sufficiently. -/

noncomputable section
open Set Filter
open scoped Topology

namespace PhysProof.FreeScalarRemoteBoxApproximationObstruction

open BoseFockSpace FreeScalarVacuumAlgebraNet FreeScalarNormControlledApproximation
open FreeScalarUniformCovarianceTransfer FreeScalarTubeApproximationError
open FreeScalarSpatialExponentialClustering FreeScalarCompactLocalMode
open FreeScalarSeparatedCovarianceNonzero FreeScalarFiniteTubeCovarianceReduction

variable (m : ℝ) (hm : 0 < m)

theorem translated_box_covariance_le_norms (A : regionAlgebra m hm box)
    {L : ℝ} (hL : 4 < L) (B : regionAlgebra m hm (translatedBox L)) :
    ‖vacuumCovariance m hm A B‖ ≤ ‖(A : Op m hm)‖ * ‖(B : Op m hm)‖ *
      Real.exp (-(2 * Real.pi * m) * (L - 4)) := by
  rw [vacuumCovariance_eq_public]
  exact FreeScalarLocalityDecay.vacuum_covariance_le_norms m hm box (translatedBox L)
    (by linarith : 0 < L - 4) (translatedBox_time_collar hL) A B

theorem covariance_norm_le_remote_error (A : regionAlgebra m hm box) (D : Op m hm)
    (K : ℝ) {L : ℝ} (hL : 4 < L) (B : regionAlgebra m hm (translatedBox L))
    (hB : ‖(B : Op m hm)‖ ≤ K) :
    ‖vacuumCovariance m hm A D‖ ≤
      ‖(A : Op m hm)‖ * K * Real.exp (-(2 * Real.pi * m) * (L - 4)) +
        ‖(A : Op m hm)‖ *
          ‖((B : Op m hm) - D) (vacuum (OneParticleSpace m hm))‖ := by
  have hmaj : ‖vacuumCovariance m hm A B‖ ≤
      ‖(A : Op m hm)‖ * K * Real.exp (-(2 * Real.pi * m) * (L - 4)) :=
    (translated_box_covariance_le_norms m hm A hL B).trans (by gcongr)
  have herr := covariance_error_le_one m hm A B D
  have htri := norm_sub_le (vacuumCovariance m hm A B)
    (vacuumCovariance m hm A B - vacuumCovariance m hm A D)
  rw [sub_sub_cancel] at htri
  exact htri.trans (add_le_add hmaj herr)

theorem remote_box_norm_cost_lower_bound (A : regionAlgebra m hm box) (D : Op m hm)
    (hne : vacuumCovariance m hm A D ≠ 0) {L : ℝ} (hL : 4 < L)
    (B : regionAlgebra m hm (translatedBox L))
    (herr : ‖((B : Op m hm) - D) (vacuum (OneParticleSpace m hm))‖ ≤
      ‖vacuumCovariance m hm A D‖ / (2 * ‖(A : Op m hm)‖)) :
    (‖vacuumCovariance m hm A D‖ / (2 * ‖(A : Op m hm)‖)) *
      Real.exp ((2 * Real.pi * m) * (L - 4)) ≤ ‖(B : Op m hm)‖ := by
  have hA := (positive_norms_of_nonzero_covariance m hm A D hne).1
  have hsmall := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hA)).mp herr
  have hfinite := covariance_norm_le_remote_error m hm A D ‖(B : Op m hm)‖ hL B
    (le_refl _)
  have hweighted : ‖vacuumCovariance m hm A D‖ / (2 * ‖(A : Op m hm)‖) ≤
      ‖(B : Op m hm)‖ * Real.exp (-(2 * Real.pi * m) * (L - 4)) := by
    apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hA)).mpr
    nlinarith
  have hexp : Real.exp (-(2 * Real.pi * m) * (L - 4)) *
      Real.exp ((2 * Real.pi * m) * (L - 4)) = 1 := by
    rw [neg_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    _ ≤ (‖(B : Op m hm)‖ * Real.exp (-(2 * Real.pi * m) * (L - 4))) *
        Real.exp ((2 * Real.pi * m) * (L - 4)) :=
      mul_le_mul_of_nonneg_right hweighted (Real.exp_pos _).le
    _ = ‖(B : Op m hm)‖ := by rw [mul_assoc, hexp, mul_one]

include hm in
theorem translated_box_rate_tendsto_zero :
    Tendsto (fun L : ℝ => Real.exp (-(2 * Real.pi * m) * (L - 4))) atTop (𝓝 0) := by
  have hμ : 0 < 2 * Real.pi * m := mul_pos (mul_pos (by norm_num) Real.pi_pos) hm
  have hshift : Tendsto (fun L : ℝ => L - 4) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using
      tendsto_atTop_add_const_right atTop (-4 : ℝ) tendsto_id
  simpa only [Function.comp_def, neg_mul] using
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop hμ hshift)

theorem eventually_remote_box_error_floor (A : regionAlgebra m hm box) (D : Op m hm)
    (hne : vacuumCovariance m hm A D ≠ 0) (K : ℝ) (_hK : 0 ≤ K) :
    0 < ‖vacuumCovariance m hm A D‖ / (2 * ‖(A : Op m hm)‖) ∧
    ∀ᶠ L : ℝ in atTop, ∀ B : regionAlgebra m hm (translatedBox L),
      ‖(B : Op m hm)‖ ≤ K →
        ‖vacuumCovariance m hm A D‖ / (2 * ‖(A : Op m hm)‖) ≤
          ‖((B : Op m hm) - D) (vacuum (OneParticleSpace m hm))‖ := by
  have hA := (positive_norms_of_nonzero_covariance m hm A D hne).1
  have hc : 0 < ‖vacuumCovariance m hm A D‖ := norm_pos_iff.mpr hne
  refine ⟨div_pos hc (mul_pos (by norm_num) hA), ?_⟩
  have hmaj : Tendsto
      (fun L : ℝ => ‖(A : Op m hm)‖ * K * Real.exp (-(2 * Real.pi * m) * (L - 4)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (translated_box_rate_tendsto_zero m hm).const_mul (‖(A : Op m hm)‖ * K)
  filter_upwards [eventually_gt_atTop (4 : ℝ),
    hmaj.eventually (gt_mem_nhds (half_pos hc))] with L hL hsmall
  intro B hB
  have hfloor := covariance_norm_le_remote_error m hm A D K hL B hB
  apply (div_le_iff₀ (mul_pos (by norm_num) hA)).mpr
  nlinarith

theorem actual_pair_generous_budget_control :
    ∃ A : regionAlgebra m hm box, ∃ D : regionAlgebra m hm separatedBox,
      vacuumCovariance m hm A D ≠ 0 ∧
      ‖(D : Op m hm)‖ < ‖(D : Op m hm)‖ + 1 ∧
      ‖(D : Op m hm) (vacuum (OneParticleSpace m hm))‖ < ‖(D : Op m hm)‖ + 1 ∧
      0 < ‖vacuumCovariance m hm A D‖ / (2 * ‖(A : Op m hm)‖) ∧
      ∀ᶠ L : ℝ in atTop, ∀ B : regionAlgebra m hm (translatedBox L),
        ‖(B : Op m hm)‖ ≤ ‖(D : Op m hm)‖ + 1 →
          ‖vacuumCovariance m hm A D‖ / (2 * ‖(A : Op m hm)‖) ≤
            ‖((B : Op m hm) - (D : Op m hm)) (vacuum (OneParticleSpace m hm))‖ := by
  obtain ⟨A, D, hne, _⟩ := actual_pair_incompatibility_control m hm
  have hnorm : ‖(D : Op m hm) (vacuum (OneParticleSpace m hm))‖ ≤ ‖(D : Op m hm)‖ := by
    let Ω : ScalarFockSpace m hm := vacuum (OneParticleSpace m hm)
    have hΩ : ‖Ω‖ = 1 := vacuum_norm _
    simpa only [hΩ, mul_one] using! (D : Op m hm).le_opNorm Ω
  have hbudget : 0 ≤ ‖(D : Op m hm)‖ + 1 := by positivity
  obtain ⟨hpos, hfloor⟩ := eventually_remote_box_error_floor m hm A D hne
    (‖(D : Op m hm)‖ + 1) hbudget
  exact ⟨A, D, hne, by linarith, by linarith, hpos, hfloor⟩

theorem zero_target_control (K : ℝ) (hK : 0 ≤ K) (L : ℝ) :
    ∃ B : regionAlgebra m hm (translatedBox L), ‖(B : Op m hm)‖ ≤ K ∧
      ‖((B : Op m hm) - 0) (vacuum (OneParticleSpace m hm))‖ = 0 := by
  refine ⟨0, ?_, ?_⟩
  · change ‖(0 : Op m hm)‖ ≤ K
    simpa only [norm_zero] using hK
  · change ‖((0 : Op m hm) - 0) (vacuum (OneParticleSpace m hm))‖ = 0
    rw [sub_self]
    change ‖(0 : ScalarFockSpace m hm)‖ = 0
    exact norm_zero

theorem identity_target_control (A : Op m hm) (L : ℝ) :
    vacuumCovariance m hm A 1 = 0 ∧
    ∃ B : regionAlgebra m hm (translatedBox L), ‖(B : Op m hm)‖ ≤ 1 ∧
      ‖((B : Op m hm) - 1) (vacuum (OneParticleSpace m hm))‖ = 0 := by
  refine ⟨(FreeScalarUniformCovarianceTransfer.identity_covariance_control m hm A).2,
    1, ?_, ?_⟩
  · change ‖(1 : Op m hm)‖ ≤ 1
    exact le_of_eq (empty_region_identity_control m hm).2
  · change ‖((1 : Op m hm) - 1) (vacuum (OneParticleSpace m hm))‖ = 0
    rw [sub_self]
    change ‖(0 : ScalarFockSpace m hm)‖ = 0
    exact norm_zero

example (L : ℝ) : ∃ B : regionAlgebra 1 (by norm_num) (translatedBox L),
    ‖(B : Op 1 (by norm_num))‖ ≤ 3 ∧
      ‖((B : Op 1 (by norm_num)) - 0) (vacuum (OneParticleSpace 1 (by norm_num)))‖ = 0 :=
  zero_target_control 1 (by norm_num) 3 (by norm_num) L

example (A : Op m hm) : vacuumCovariance m hm A 1 = 0 ∧
    ∃ B : regionAlgebra m hm (translatedBox 5), ‖(B : Op m hm)‖ ≤ 1 ∧
      ‖((B : Op m hm) - 1) (vacuum (OneParticleSpace m hm))‖ = 0 :=
  identity_target_control m hm A 5

example (A : regionAlgebra m hm box) (D : Op m hm)
    (hne : vacuumCovariance m hm A D ≠ 0) (B : regionAlgebra m hm (translatedBox 5))
    (herr : ‖((B : Op m hm) - D) (vacuum (OneParticleSpace m hm))‖ ≤
      ‖vacuumCovariance m hm A D‖ / (2 * ‖(A : Op m hm)‖)) :
    (‖vacuumCovariance m hm A D‖ / (2 * ‖(A : Op m hm)‖)) *
      Real.exp (2 * Real.pi * m) ≤ ‖(B : Op m hm)‖ := by
  simpa only [show (5 : ℝ) - 4 = 1 by norm_num, mul_one] using
    remote_box_norm_cost_lower_bound m hm A D hne (by norm_num : (4 : ℝ) < 5) B herr

assert_pure_kernel translated_box_covariance_le_norms
assert_pure_kernel covariance_norm_le_remote_error
assert_pure_kernel remote_box_norm_cost_lower_bound
assert_pure_kernel translated_box_rate_tendsto_zero
assert_pure_kernel eventually_remote_box_error_floor
assert_pure_kernel actual_pair_generous_budget_control
assert_pure_kernel zero_target_control
assert_pure_kernel identity_target_control

end PhysProof.FreeScalarRemoteBoxApproximationObstruction
