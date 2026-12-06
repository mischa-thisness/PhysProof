import PhysProof.Physics.QFT.FreeField.FreeScalarTubeApproximationCost
import PhysProof.Physics.QFT.FreeField.FreeScalarEuclideanDecay

/-! Best finite-tube approximation error under a norm budget — The best error is the infimum over all tube-local bounded operators within a nonnegative norm budget. -/

noncomputable section
open Set Filter
open scoped Topology

namespace PhysProof.FreeScalarTubeApproximationError

open BoseFockSpace FreeScalarVacuumAlgebraNet FreeScalarNormControlledApproximation
open FreeScalarUniformCovarianceTransfer FreeScalarFiniteTubeGeometry
open FreeScalarFiniteTubeCovarianceReduction FreeScalarCompactLocalMode
open FreeScalarSeparatedCovarianceNonzero FreeScalarMassiveJointSupport

variable (m : ℝ) (hm : 0 < m)

theorem covariance_difference_eq_connected (A B D : Op m hm) :
    vacuumCovariance m hm A B - vacuumCovariance m hm A D =
      FreeScalarEuclideanDecay.connected m hm
        (star A (vacuum (OneParticleSpace m hm)))
        ((B - D) (vacuum (OneParticleSpace m hm))) 0 (le_refl 0) := by
  let Ω : ScalarFockSpace m hm := vacuum (OneParticleSpace m hm)
  have hstar : inner ℂ (star A Ω) Ω = inner ℂ Ω (A Ω) := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact ContinuousLinearMap.adjoint_inner_left A _ _
  have hsub (x y z : ScalarFockSpace m hm) :
      inner ℂ x (y - z) = inner ℂ x y - inner ℂ x z := inner_sub_right x y z
  simp only [vacuumCovariance_eq_inner_star, FreeScalarEuclideanDecay.connected,
    FreeScalarEuclideanDecay.evolution_zero]
  change (inner ℂ (star A Ω) (B Ω) - inner ℂ Ω (A Ω) * inner ℂ Ω (B Ω)) -
      (inner ℂ (star A Ω) (D Ω) - inner ℂ Ω (A Ω) * inner ℂ Ω (D Ω)) =
    inner ℂ (star A Ω) (B Ω - D Ω) - inner ℂ (star A Ω) Ω * inner ℂ Ω (B Ω - D Ω)
  rw [hsub, hsub, hstar]
  ring

theorem covariance_error_le_centered (A B D : Op m hm) :
    ‖vacuumCovariance m hm A B - vacuumCovariance m hm A D‖ ≤
      ‖FreeScalarEuclideanDecay.centered m hm
        (star A (vacuum (OneParticleSpace m hm)))‖ *
      ‖FreeScalarEuclideanDecay.centered m hm
        ((B - D) (vacuum (OneParticleSpace m hm)))‖ := by
  rw [covariance_difference_eq_connected]
  simpa only [mul_zero, Real.exp_zero, one_mul] using
    FreeScalarEuclideanDecay.norm_connected_le m hm _ _ 0 (le_refl 0)

theorem covariance_error_le_one (A B D : Op m hm) :
    ‖vacuumCovariance m hm A B - vacuumCovariance m hm A D‖ ≤
      ‖A‖ * ‖(B - D) (vacuum (OneParticleSpace m hm))‖ := by
  have hA : ‖FreeScalarEuclideanDecay.centered m hm
      (star A (vacuum (OneParticleSpace m hm)))‖ ≤ ‖A‖ := by
    apply (FreeScalarEuclideanDecay.norm_centered_le m hm _).trans
    let Ω : ScalarFockSpace m hm := vacuum (OneParticleSpace m hm)
    have hΩ : ‖Ω‖ = 1 := vacuum_norm _
    simpa only [hΩ, mul_one, norm_star] using! (star A).le_opNorm Ω
  exact (covariance_error_le_centered m hm A B D).trans
    (mul_le_mul hA (FreeScalarEuclideanDecay.norm_centered_le m hm _)
      (norm_nonneg _) (norm_nonneg _))

def errorSet (D : Op m hm) (K : ℝ) (n : ℕ) : Set ℝ :=
  {e | ∃ B : regionAlgebra m hm (tubeSequence n), ‖(B : Op m hm)‖ ≤ K ∧
    e = ‖((B : Op m hm) - D) (vacuum (OneParticleSpace m hm))‖}

def bestError (D : Op m hm) (K : ℝ) (n : ℕ) : ℝ := sInf (errorSet m hm D K n)

theorem zero_operator_error (D : Op m hm) :
    ‖((0 : Op m hm) - D) (vacuum (OneParticleSpace m hm))‖ =
      ‖D (vacuum (OneParticleSpace m hm))‖ := by
  rw [zero_sub]
  change ‖-(D (vacuum (OneParticleSpace m hm)))‖ = _
  exact norm_neg _

theorem errorSet_nonempty (D : Op m hm) (K : ℝ) (hK : 0 ≤ K) (n : ℕ) :
    (errorSet m hm D K n).Nonempty := by
  refine ⟨‖D (vacuum (OneParticleSpace m hm))‖, 0, ?_, ?_⟩
  · change ‖(0 : Op m hm)‖ ≤ K
    simpa only [norm_zero] using hK
  · change _ = ‖((0 : Op m hm) - D) (vacuum (OneParticleSpace m hm))‖
    exact (zero_operator_error m hm D).symm

theorem errorSet_bddBelow (D : Op m hm) (K : ℝ) (n : ℕ) :
    BddBelow (errorSet m hm D K n) := by
  refine ⟨0, ?_⟩
  rintro e ⟨B, _, rfl⟩
  exact norm_nonneg _

theorem bestError_nonneg (D : Op m hm) (K : ℝ) (hK : 0 ≤ K) (n : ℕ) :
    0 ≤ bestError m hm D K n := by
  apply le_csInf (errorSet_nonempty m hm D K hK n)
  rintro e ⟨B, _, rfl⟩
  exact norm_nonneg _

theorem bestError_le_zero_error (D : Op m hm) (K : ℝ) (hK : 0 ≤ K) (n : ℕ) :
    bestError m hm D K n ≤ ‖D (vacuum (OneParticleSpace m hm))‖ := by
  apply csInf_le (errorSet_bddBelow m hm D K n)
  refine ⟨0, ?_, ?_⟩
  · change ‖(0 : Op m hm)‖ ≤ K
    simpa only [norm_zero] using hK
  · exact (zero_operator_error m hm D).symm

theorem bestError_zero_budget (D : Op m hm) (n : ℕ) :
    bestError m hm D 0 n = ‖D (vacuum (OneParticleSpace m hm))‖ := by
  apply le_antisymm (bestError_le_zero_error m hm D 0 (le_refl 0) n)
  apply le_csInf (errorSet_nonempty m hm D 0 (le_refl 0) n)
  rintro e ⟨B, hB, rfl⟩
  have hzero : (B : Op m hm) = 0 := norm_le_zero_iff.mp hB
  rw [hzero, zero_operator_error]

theorem bestError_zero_target (K : ℝ) (hK : 0 ≤ K) (n : ℕ) :
    bestError m hm 0 K n = 0 := by
  apply le_antisymm _ (bestError_nonneg m hm 0 K hK n)
  have h := bestError_le_zero_error m hm 0 K hK n
  change bestError m hm 0 K n ≤ ‖(0 : ScalarFockSpace m hm)‖ at h
  simpa only [norm_zero] using h

theorem covariance_norm_le_vacuum_image (A D : Op m hm) :
    ‖vacuumCovariance m hm A D‖ ≤ ‖A‖ * ‖D (vacuum (OneParticleSpace m hm))‖ := by
  have h := covariance_error_le_one m hm A D 0
  rw [(FreeScalarUniformCovarianceTransfer.zero_covariance_control m hm A).2,
    sub_zero, sub_zero] at h
  exact h

theorem positive_norms_of_nonzero_covariance (A D : Op m hm)
    (hne : vacuumCovariance m hm A D ≠ 0) :
    0 < ‖A‖ ∧ 0 < ‖D (vacuum (OneParticleSpace m hm))‖ := by
  have hpos : 0 < ‖A‖ * ‖D (vacuum (OneParticleSpace m hm))‖ :=
    (norm_pos_iff.mpr hne).trans_le (covariance_norm_le_vacuum_image m hm A D)
  exact ⟨pos_of_mul_pos_left hpos (norm_nonneg _),
    pos_of_mul_pos_right hpos (norm_nonneg _)⟩

theorem bestError_lower_bound_of_bounded_estimate
    (A : regionAlgebra m hm box) (D : Op m hm)
    (hA : 0 < ‖(A : Op m hm)‖) (K : ℝ) (hK : 0 ≤ K)
    (Δ C : ℝ) (hC : 0 ≤ C) (hbounded : BoundedCovarianceEstimate m hm Δ C)
    (n : ℕ) :
    (‖vacuumCovariance m hm A D‖ -
      C * ‖(A : Op m hm)‖ * K * Real.exp (-Δ * separation n)) / ‖(A : Op m hm)‖ ≤
      bestError m hm D K n := by
  apply le_csInf (errorSet_nonempty m hm D K hK n)
  rintro e ⟨B, hB, rfl⟩
  apply (div_le_iff₀ hA).mpr
  have hn : 8 ≤ (n : ℝ) + 8 := by
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  have hmaj := hbounded box (tubeSequence n) box_bounded (tube_bounded hn)
    A B (tube_locality hn) (separation n) (separation_pos n) (sequence_separation n)
  have hbudget : ‖vacuumCovariance m hm A B‖ ≤
      C * ‖(A : Op m hm)‖ * K * Real.exp (-Δ * separation n) :=
    hmaj.trans (by gcongr)
  have herr := covariance_error_le_one m hm A B D
  have htri := norm_sub_le (vacuumCovariance m hm A B)
    (vacuumCovariance m hm A B - vacuumCovariance m hm A D)
  rw [sub_sub_cancel] at htri
  nlinarith

theorem eventually_bestError_pos_of_weighted_budget
    (A : regionAlgebra m hm box) (D : Op m hm)
    (hne : vacuumCovariance m hm A D ≠ 0)
    (K : ℕ → ℝ) (hK : ∀ n, 0 ≤ K n)
    (Δ C : ℝ) (hC : 0 ≤ C) (hbounded : BoundedCovarianceEstimate m hm Δ C)
    (hbudget : Tendsto (fun n => K n * Real.exp (-Δ * separation n))
      atTop (𝓝 0)) :
    0 < ‖vacuumCovariance m hm A D‖ / (2 * ‖(A : Op m hm)‖) ∧
    ∀ᶠ n in atTop, ‖vacuumCovariance m hm A D‖ / (2 * ‖(A : Op m hm)‖) ≤
      bestError m hm D (K n) n := by
  have hA := (positive_norms_of_nonzero_covariance m hm A D hne).1
  have hc : 0 < ‖vacuumCovariance m hm A D‖ := norm_pos_iff.mpr hne
  refine ⟨div_pos hc (mul_pos (by norm_num) hA), ?_⟩
  have hmaj : Tendsto
      (fun n => C * ‖(A : Op m hm)‖ * K n * Real.exp (-Δ * separation n))
      atTop (𝓝 0) := by
    simpa only [mul_zero, mul_assoc] using hbudget.const_mul (C * ‖(A : Op m hm)‖)
  filter_upwards [hmaj.eventually (gt_mem_nhds (half_pos hc))] with n hn
  have hfloor := bestError_lower_bound_of_bounded_estimate m hm A D hA
    (K n) (hK n) Δ C hC hbounded n
  have hmul := (div_le_iff₀ hA).mp hfloor
  apply (div_le_iff₀ (mul_pos (by norm_num) hA)).mpr
  nlinarith

theorem actual_pair_zero_budget_control :
    ∃ A : regionAlgebra m hm box, ∃ D : regionAlgebra m hm separatedBox,
      vacuumCovariance m hm A D ≠ 0 ∧ ∀ n, 0 < bestError m hm D 0 n := by
  obtain ⟨A, D, hne, _⟩ := actual_pair_incompatibility_control m hm
  refine ⟨A, D, hne, fun n => ?_⟩
  rw [bestError_zero_budget]
  exact (positive_norms_of_nonzero_covariance m hm A D hne).2

example (n : ℕ) : bestError m hm (1 : Op m hm) 0 n = 1 := by
  rw [bestError_zero_budget]
  change ‖vacuum (OneParticleSpace m hm)‖ = 1
  exact vacuum_norm _

example (n : ℕ) : bestError m hm 0 3 n = 0 :=
  bestError_zero_target m hm 3 (by norm_num) n

assert_pure_kernel covariance_difference_eq_connected
assert_pure_kernel covariance_error_le_centered
assert_pure_kernel covariance_error_le_one
assert_pure_kernel errorSet
assert_pure_kernel bestError
assert_pure_kernel zero_operator_error
assert_pure_kernel errorSet_nonempty
assert_pure_kernel errorSet_bddBelow
assert_pure_kernel bestError_nonneg
assert_pure_kernel bestError_le_zero_error
assert_pure_kernel bestError_zero_budget
assert_pure_kernel bestError_zero_target
assert_pure_kernel covariance_norm_le_vacuum_image
assert_pure_kernel positive_norms_of_nonzero_covariance
assert_pure_kernel bestError_lower_bound_of_bounded_estimate
assert_pure_kernel eventually_bestError_pos_of_weighted_budget
assert_pure_kernel actual_pair_zero_budget_control

end PhysProof.FreeScalarTubeApproximationError
