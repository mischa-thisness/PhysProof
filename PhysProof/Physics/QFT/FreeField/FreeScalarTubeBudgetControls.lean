import PhysProof.Physics.QFT.FreeField.FreeScalarTubeApproximationError

/-! Exact scalar-identity controls for finite-tube norm budgets — For the actual target `c • 1` and every nonnegative operator-norm budget `K`. -/

noncomputable section
open Set

namespace PhysProof.FreeScalarTubeBudgetControls

open BoseFockSpace FreeScalarVacuumAlgebraNet FreeScalarNormControlledApproximation
open FreeScalarUniformCovarianceTransfer FreeScalarFiniteTubeGeometry
open FreeScalarTubeApproximationError

def clippedScalar (c : ℂ) (K : ℝ) : ℂ :=
  if ‖c‖ ≤ K then c else (K / ‖c‖ : ℝ) • c

theorem norm_clippedScalar (c : ℂ) (K : ℝ) (hK : 0 ≤ K) :
    ‖clippedScalar c K‖ = min ‖c‖ K := by
  unfold clippedScalar
  split_ifs with hc
  · exact (min_eq_left hc).symm
  · have hlt : K < ‖c‖ := lt_of_not_ge hc
    have hpos : 0 < ‖c‖ := hK.trans_lt hlt
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hK (norm_nonneg c)),
      div_mul_cancel₀ _ (ne_of_gt hpos), min_eq_right hlt.le]

theorem clippedScalar_error (c : ℂ) (K : ℝ) (hK : 0 ≤ K) :
    ‖clippedScalar c K - c‖ = max (‖c‖ - K) 0 := by
  unfold clippedScalar
  split_ifs with hc
  · simp only [sub_self, norm_zero, max_eq_right (sub_nonpos.mpr hc)]
  · have hlt : K < ‖c‖ := lt_of_not_ge hc
    have hpos : 0 < ‖c‖ := hK.trans_lt hlt
    have hr : K / ‖c‖ ≤ 1 := by
      apply (div_le_iff₀ hpos).mpr
      simpa only [one_mul] using hlt.le
    have he : (K / ‖c‖ : ℝ) • c - c = (K / ‖c‖ - 1 : ℝ) • c := by
      rw [sub_smul, one_smul]
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hr),
      neg_sub, sub_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hpos),
      max_eq_left (sub_nonneg.mpr hlt.le)]

variable (m : ℝ) (hm : 0 < m)

theorem bestError_ge_vacuum_norm_sub_budget (D : Op m hm) (K : ℝ)
    (hK : 0 ≤ K) (n : ℕ) :
    max (‖D (vacuum (OneParticleSpace m hm))‖ - K) 0 ≤ bestError m hm D K n := by
  apply le_csInf (errorSet_nonempty m hm D K hK n)
  rintro e ⟨B, hB, rfl⟩
  apply max_le _ (norm_nonneg _)
  let Ω : ScalarFockSpace m hm := vacuum (OneParticleSpace m hm)
  have hΩ : ‖Ω‖ = 1 := vacuum_norm _
  have himage : ‖(B : Op m hm) Ω‖ ≤ K := by
    apply le_trans _ hB
    simpa only [hΩ, mul_one] using! (B : Op m hm).le_opNorm Ω
  have htri := norm_sub_norm_le (D Ω) ((B : Op m hm) Ω)
  rw [norm_sub_rev] at htri
  change ‖D Ω‖ - K ≤ ‖(B : Op m hm) Ω - D Ω‖
  linarith

theorem scalar_vacuum_norm (c : ℂ) :
    ‖(c • (1 : Op m hm)) (vacuum (OneParticleSpace m hm))‖ = ‖c‖ := by
  change ‖c • vacuum (OneParticleSpace m hm)‖ = ‖c‖
  rw [norm_smul, vacuum_norm, mul_one]

theorem scalar_vacuum_error (b c : ℂ) :
    ‖((b • (1 : Op m hm)) - c • 1) (vacuum (OneParticleSpace m hm))‖ = ‖b - c‖ := by
  rw [← sub_smul]
  exact scalar_vacuum_norm m hm (b - c)

def scalarOptimizer (c : ℂ) (K : ℝ) (n : ℕ) : regionAlgebra m hm (tubeSequence n) :=
  clippedScalar c K • 1

theorem scalarOptimizer_norm (c : ℂ) (K : ℝ) (hK : 0 ≤ K) (n : ℕ) :
    ‖(scalarOptimizer m hm c K n : Op m hm)‖ = min ‖c‖ K := by
  change ‖clippedScalar c K • (1 : Op m hm)‖ = _
  rw [norm_smul, (empty_region_identity_control m hm).2, mul_one,
    norm_clippedScalar c K hK]

theorem scalarOptimizer_error (c : ℂ) (K : ℝ) (hK : 0 ≤ K) (n : ℕ) :
    ‖((scalarOptimizer m hm c K n : Op m hm) - c • 1)
      (vacuum (OneParticleSpace m hm))‖ = max (‖c‖ - K) 0 := by
  change ‖((clippedScalar c K • (1 : Op m hm)) - c • 1)
    (vacuum (OneParticleSpace m hm))‖ = _
  rw [scalar_vacuum_error, clippedScalar_error c K hK]

theorem bestError_scalar (c : ℂ) (K : ℝ) (hK : 0 ≤ K) (n : ℕ) :
    bestError m hm (c • (1 : Op m hm)) K n = max (‖c‖ - K) 0 := by
  apply le_antisymm
  · apply csInf_le (errorSet_bddBelow m hm (c • (1 : Op m hm)) K n)
    refine ⟨scalarOptimizer m hm c K n, ?_, ?_⟩
    · rw [scalarOptimizer_norm m hm c K hK n]
      exact min_le_right _ _
    · exact (scalarOptimizer_error m hm c K hK n).symm
  · simpa only [scalar_vacuum_norm] using
      bestError_ge_vacuum_norm_sub_budget m hm (c • (1 : Op m hm)) K hK n

theorem scalarOptimizer_attains (c : ℂ) (K : ℝ) (hK : 0 ≤ K) (n : ℕ) :
    ‖(scalarOptimizer m hm c K n : Op m hm)‖ ≤ K ∧
    ‖((scalarOptimizer m hm c K n : Op m hm) - c • 1)
      (vacuum (OneParticleSpace m hm))‖ = bestError m hm (c • (1 : Op m hm)) K n := by
  constructor
  · rw [scalarOptimizer_norm m hm c K hK n]
    exact min_le_right _ _
  · rw [scalarOptimizer_error m hm c K hK n, bestError_scalar m hm c K hK n]

theorem bestError_identity (K : ℝ) (hK : 0 ≤ K) (n : ℕ) :
    bestError m hm (1 : Op m hm) K n = max (1 - K) 0 := by
  simpa only [one_smul, norm_one] using bestError_scalar m hm (1 : ℂ) K hK n

theorem scalar_covariance_zero (A : Op m hm) (c : ℂ) :
    vacuumCovariance m hm A (c • (1 : Op m hm)) = 0 := by
  let Ω : ScalarFockSpace m hm := vacuum (OneParticleSpace m hm)
  change inner ℂ Ω (A (c • Ω)) - inner ℂ Ω (A Ω) * inner ℂ Ω (c • Ω) = 0
  have hc : A (c • Ω) = c • A Ω := A.map_smul c Ω
  have hΩ : inner ℂ Ω Ω = 1 := vacuum_inner_self
  have hi (x y : ScalarFockSpace m hm) :
      inner ℂ x (c • y) = c * inner ℂ x y := inner_smul_right _ _ _
  rw [hc, hi, hi, hΩ]
  ring

example (n : ℕ) : bestError m hm (0 : Op m hm) 3 n = 0 :=
  bestError_zero_target m hm 3 (by norm_num) n

example (c : ℂ) (n : ℕ) : bestError m hm (c • (1 : Op m hm)) 0 n = ‖c‖ := by
  rw [bestError_scalar m hm c 0 (le_refl 0) n]
  simp only [sub_zero, max_eq_left (norm_nonneg c)]

example (n : ℕ) : bestError m hm (1 : Op m hm) (1 / 2) n = 1 / 2 := by
  rw [bestError_identity m hm (1 / 2) (by norm_num) n]
  norm_num

example (n : ℕ) : bestError m hm (1 : Op m hm) 2 n = 0 := by
  rw [bestError_identity m hm 2 (by norm_num) n]
  norm_num

example (n : ℕ) :
    bestError m hm (Complex.I • (1 : Op m hm)) (1 / 2) n = 1 / 2 := by
  rw [bestError_scalar m hm Complex.I (1 / 2) (by norm_num) n]
  norm_num

example (n : ℕ) :
    bestError m hm ((-2 : ℂ) • (1 : Op m hm)) 1 n = 1 := by
  rw [bestError_scalar m hm (-2 : ℂ) 1 (by norm_num) n]
  norm_num

example (c : ℂ) (n : ℕ) :
    bestError m hm (c • (1 : Op m hm)) ‖c‖ n = 0 := by
  rw [bestError_scalar m hm c ‖c‖ (norm_nonneg c) n]
  simp only [sub_self, max_self]

example (n : ℕ) :
    ‖(scalarOptimizer m hm (1 : ℂ) (1 / 2) n : Op m hm)‖ = 1 / 2 := by
  rw [scalarOptimizer_norm m hm (1 : ℂ) (1 / 2) (by norm_num) n]
  norm_num

assert_pure_kernel clippedScalar
assert_pure_kernel norm_clippedScalar
assert_pure_kernel clippedScalar_error
assert_pure_kernel bestError_ge_vacuum_norm_sub_budget
assert_pure_kernel scalar_vacuum_norm
assert_pure_kernel scalar_vacuum_error
assert_pure_kernel scalarOptimizer
assert_pure_kernel scalarOptimizer_norm
assert_pure_kernel scalarOptimizer_error
assert_pure_kernel bestError_scalar
assert_pure_kernel scalarOptimizer_attains
assert_pure_kernel bestError_identity
assert_pure_kernel scalar_covariance_zero

end PhysProof.FreeScalarTubeBudgetControls
