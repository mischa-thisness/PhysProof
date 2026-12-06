import PhysProof.Physics.QFT.FreeField.FreeScalarTubeApproximationError

/-! Stability of norm-budget best finite-tube error — The best-error infimum is 1-Lipschitz in the target's vacuum image. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter

namespace PhysProof.FreeScalarTubeErrorStability

open BoseFockSpace FreeScalarVacuumAlgebraNet FreeScalarNormControlledApproximation
open FreeScalarFiniteTubeGeometry FreeScalarTubeApproximationError

variable (m : ℝ) (hm : 0 < m)

theorem trial_error_le (B D E : Op m hm) :
    ‖(B - D) (vacuum (OneParticleSpace m hm))‖ ≤
      ‖(B - E) (vacuum (OneParticleSpace m hm))‖ +
        ‖(D - E) (vacuum (OneParticleSpace m hm))‖ := by
  simp only [sub_apply]
  simpa only [norm_sub_rev (E _) (D _)] using
    norm_sub_le_norm_sub_add_norm_sub
      (B (vacuum (OneParticleSpace m hm)))
      (E (vacuum (OneParticleSpace m hm)))
      (D (vacuum (OneParticleSpace m hm)))

theorem bestError_sub_le (D E : Op m hm) (K : ℝ) (hK : 0 ≤ K) (n : ℕ) :
    bestError m hm D K n - ‖(D - E) (vacuum (OneParticleSpace m hm))‖ ≤
      bestError m hm E K n := by
  apply le_csInf (errorSet_nonempty m hm E K hK n)
  rintro e ⟨B, hB, rfl⟩
  have htrial : bestError m hm D K n ≤
      ‖((B : Op m hm) - D) (vacuum (OneParticleSpace m hm))‖ :=
    csInf_le (errorSet_bddBelow m hm D K n) ⟨B, hB, rfl⟩
  have hcompare := trial_error_le m hm B D E
  linarith

theorem abs_bestError_sub_le (D E : Op m hm) (K : ℝ) (hK : 0 ≤ K) (n : ℕ) :
    |bestError m hm D K n - bestError m hm E K n| ≤
      ‖(D - E) (vacuum (OneParticleSpace m hm))‖ := by
  have hDE := bestError_sub_le m hm D E K hK n
  have hED := bestError_sub_le m hm E D K hK n
  have hsym : ‖(E - D) (vacuum (OneParticleSpace m hm))‖ =
      ‖(D - E) (vacuum (OneParticleSpace m hm))‖ := by
    simp only [sub_apply, norm_sub_rev]
  rw [hsym] at hED
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem bestError_eq_of_vacuum_image_eq (D E : Op m hm)
    (hDE : D (vacuum (OneParticleSpace m hm)) = E (vacuum (OneParticleSpace m hm)))
    (K : ℝ) (hK : 0 ≤ K) (n : ℕ) :
    bestError m hm D K n = bestError m hm E K n := by
  have h := abs_bestError_sub_le m hm D E K hK n
  simp only [sub_apply, hDE, sub_self, norm_zero] at h
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))

theorem abs_bestError_sub_le_opNorm (D E : Op m hm)
    (K : ℝ) (hK : 0 ≤ K) (n : ℕ) :
    |bestError m hm D K n - bestError m hm E K n| ≤ ‖D - E‖ := by
  apply (abs_bestError_sub_le m hm D E K hK n).trans
  let Ω : ScalarFockSpace m hm := vacuum (OneParticleSpace m hm)
  have hΩ : ‖Ω‖ = 1 := vacuum_norm _
  simpa only [hΩ, mul_one] using! (D - E).le_opNorm Ω

theorem bestError_lower_bound_of_target_perturbation
    (D E : Op m hm) (K : ℝ) (hK : 0 ≤ K) (n : ℕ) (a δ : ℝ)
    (hfloor : a ≤ bestError m hm D K n)
    (hperturb : ‖(D - E) (vacuum (OneParticleSpace m hm))‖ ≤ δ) :
    a - δ ≤ bestError m hm E K n := by
  have h := bestError_sub_le m hm D E K hK n
  linarith

theorem bestError_positive_floor_of_target_perturbation
    (D E : Op m hm) (K : ℝ) (hK : 0 ≤ K) (n : ℕ) (a δ : ℝ)
    (hfloor : a ≤ bestError m hm D K n)
    (hperturb : ‖(D - E) (vacuum (OneParticleSpace m hm))‖ ≤ δ)
    (hsmall : δ < a) :
    0 < a - δ ∧ a - δ ≤ bestError m hm E K n :=
  ⟨sub_pos.mpr hsmall,
    bestError_lower_bound_of_target_perturbation m hm D E K hK n a δ hfloor hperturb⟩

theorem eventually_bestError_positive_floor_of_target_perturbation
    (D E : Op m hm) (K : ℕ → ℝ) (hK : ∀ n, 0 ≤ K n) (a δ : ℝ)
    (hfloor : ∀ᶠ n in atTop, a ≤ bestError m hm D (K n) n)
    (hperturb : ‖(D - E) (vacuum (OneParticleSpace m hm))‖ ≤ δ)
    (hsmall : δ < a) :
    0 < a - δ ∧ ∀ᶠ n in atTop, a - δ ≤ bestError m hm E (K n) n := by
  refine ⟨sub_pos.mpr hsmall, ?_⟩
  filter_upwards [hfloor] with n hn
  exact bestError_lower_bound_of_target_perturbation m hm D E (K n) (hK n) n a δ hn hperturb

theorem bestError_antitone_budget (D : Op m hm) (K₁ K₂ : ℝ)
    (hK₁ : 0 ≤ K₁) (hK : K₁ ≤ K₂) (n : ℕ) :
    bestError m hm D K₂ n ≤ bestError m hm D K₁ n := by
  apply le_csInf (errorSet_nonempty m hm D K₁ hK₁ n)
  rintro e ⟨B, hB, rfl⟩
  exact csInf_le (errorSet_bddBelow m hm D K₂ n) ⟨B, hB.trans hK, rfl⟩

theorem bestError_budget_difference (D : Op m hm) (K L : ℝ)
    (hK : 0 ≤ K) (hKL : K ≤ L) (n : ℕ) :
    0 ≤ bestError m hm D K n - bestError m hm D L n ∧
      bestError m hm D K n - bestError m hm D L n ≤ L - K := by
  refine ⟨sub_nonneg.mpr (bestError_antitone_budget m hm D K L hK hKL n), ?_⟩
  by_cases hL : L = 0
  · have hK0 : K = 0 := le_antisymm (hL ▸ hKL) hK
    simp [hL, hK0]
  have hLpos : 0 < L := lt_of_le_of_ne (hK.trans hKL) (Ne.symm hL)
  let r : ℝ := K / L
  have hr0 : 0 ≤ r := div_nonneg hK hLpos.le
  have hr1 : r ≤ 1 := (div_le_one hLpos).mpr hKL
  have hrL : r * L = K := div_mul_cancel₀ K hL
  have hbound : bestError m hm D K n - (L - K) ≤ bestError m hm D L n := by
    apply le_csInf (errorSet_nonempty m hm D L (hK.trans hKL) n)
    rintro e ⟨B, hB, rfl⟩
    let B' : regionAlgebra m hm (tubeSequence n) :=
      ⟨(r : ℂ) • (B : Op m hm),
        (regionAlgebra m hm (tubeSequence n)).smul_mem B.property (r : ℂ)⟩
    have hB' : ‖(B' : Op m hm)‖ ≤ K := by
      change ‖(r : ℂ) • (B : Op m hm)‖ ≤ K
      rw [norm_smul, Complex.norm_of_nonneg hr0]
      exact (mul_le_mul_of_nonneg_left hB hr0).trans_eq hrL
    have hdiff : (B' : Op m hm) - B = ((r - 1 : ℝ) : ℂ) • (B : Op m hm) := by
      change (r : ℂ) • (B : Op m hm) - B = _
      simp only [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    have hdiffNorm : ‖(B' : Op m hm) - B‖ ≤ L - K := by
      rw [hdiff, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr hr1)]
      have hmul := mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr hr1)
      nlinarith [hrL]
    let Ω : ScalarFockSpace m hm := vacuum (OneParticleSpace m hm)
    have hΩ : ‖Ω‖ = 1 := vacuum_norm _
    have hshift : ‖((B' : Op m hm) - B) Ω‖ ≤ L - K := by
      have hop : ‖((B' : Op m hm) - B) Ω‖ ≤ ‖(B' : Op m hm) - B‖ := by
        simpa only [hΩ, mul_one] using! ((B' : Op m hm) - B).le_opNorm Ω
      exact hop.trans hdiffNorm
    have htrial : bestError m hm D K n ≤ ‖((B' : Op m hm) - D) Ω‖ :=
      csInf_le (errorSet_bddBelow m hm D K n) ⟨B', hB', rfl⟩
    have htriangle : ‖((B' : Op m hm) - D) Ω‖ ≤
        ‖((B : Op m hm) - D) Ω‖ + ‖((B' : Op m hm) - B) Ω‖ := by
      simpa only [sub_apply, add_comm] using
        norm_sub_le_norm_sub_add_norm_sub ((B' : Op m hm) Ω) ((B : Op m hm) Ω) (D Ω)
    linarith
  linarith

theorem abs_bestError_sub_le_budget (D : Op m hm) (K L : ℝ)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (n : ℕ) :
    |bestError m hm D K n - bestError m hm D L n| ≤ |K - L| := by
  rcases le_total K L with hKL | hLK
  · obtain ⟨h0, h1⟩ := bestError_budget_difference m hm D K L hK hKL n
    rw [abs_of_nonneg h0, abs_of_nonpos (sub_nonpos.mpr hKL)]
    linarith
  · obtain ⟨h0, h1⟩ := bestError_budget_difference m hm D L K hL hLK n
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (sub_nonneg.mpr hLK)]
    linarith

theorem abs_bestError_sub_le_target_budget (D E : Op m hm) (K L : ℝ)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (n : ℕ) :
    |bestError m hm D K n - bestError m hm E L n| ≤
      ‖(D - E) (vacuum (OneParticleSpace m hm))‖ + |K - L| := by
  have ht := abs_bestError_sub_le m hm D E K hK n
  have hb := abs_bestError_sub_le_budget m hm E K L hK hL n
  have htriangle := abs_add_le (bestError m hm D K n - bestError m hm E K n)
    (bestError m hm E K n - bestError m hm E L n)
  have hsum : (bestError m hm D K n - bestError m hm E K n) +
      (bestError m hm E K n - bestError m hm E L n) =
      bestError m hm D K n - bestError m hm E L n := by ring
  rw [hsum] at htriangle
  exact htriangle.trans (add_le_add ht hb)

theorem zero_budget_stability_sharp (n : ℕ) :
    |bestError m hm (1 : Op m hm) 0 n - bestError m hm 0 0 n| = 1 ∧
      ‖((1 : Op m hm) - 0) (vacuum (OneParticleSpace m hm))‖ = 1 := by
  rw [bestError_zero_budget, bestError_zero_target m hm 0 (le_refl 0) n]
  simp only [sub_zero]
  change |‖vacuum (OneParticleSpace m hm)‖| = 1 ∧
    ‖vacuum (OneParticleSpace m hm)‖ = 1
  rw [vacuum_norm]
  norm_num

example (n : ℕ) : bestError m hm 0 3 n = 0 :=
  bestError_zero_target m hm 3 (by norm_num) n

example (n : ℕ) :
    |bestError m hm (1 : Op m hm) 0 n - bestError m hm 0 0 n| = 1 :=
  (zero_budget_stability_sharp m hm n).1

example (n : ℕ) :
    bestError m hm (1 : Op m hm) 0 n - bestError m hm (1 : Op m hm) 1 n = 1 := by
  have hzero : bestError m hm (1 : Op m hm) 1 n = 0 := by
    apply le_antisymm _ (bestError_nonneg m hm 1 1 zero_le_one n)
    apply csInf_le (errorSet_bddBelow m hm 1 1 n)
    refine ⟨(1 : regionAlgebra m hm (tubeSequence n)), ?_, ?_⟩
    · change ‖(1 : Op m hm)‖ ≤ 1
      exact ContinuousLinearMap.norm_id_le
    · change 0 = ‖((1 : Op m hm) - 1) (vacuum (OneParticleSpace m hm))‖
      simp
  rw [hzero, bestError_zero_budget]
  change ‖vacuum (OneParticleSpace m hm)‖ - 0 = 1
  simp only [vacuum_norm, sub_zero]

example (E : Op m hm) (n : ℕ)
    (hE : ‖((1 : Op m hm) - E) (vacuum (OneParticleSpace m hm))‖ ≤ (1 : ℝ) / 4) :
    (3 : ℝ) / 4 ≤ bestError m hm E 0 n := by
  have hfloor : (1 : ℝ) ≤ bestError m hm (1 : Op m hm) 0 n := by
    rw [bestError_zero_budget]
    change 1 ≤ ‖vacuum (OneParticleSpace m hm)‖
    rw [vacuum_norm]
  have h := bestError_lower_bound_of_target_perturbation m hm 1 E 0 (le_refl 0) n
    1 ((1 : ℝ) / 4) hfloor hE
  norm_num at h ⊢
  exact h

assert_pure_kernel trial_error_le
assert_pure_kernel bestError_sub_le
assert_pure_kernel abs_bestError_sub_le
assert_pure_kernel bestError_eq_of_vacuum_image_eq
assert_pure_kernel abs_bestError_sub_le_opNorm
assert_pure_kernel bestError_lower_bound_of_target_perturbation
assert_pure_kernel bestError_positive_floor_of_target_perturbation
assert_pure_kernel eventually_bestError_positive_floor_of_target_perturbation
assert_pure_kernel bestError_antitone_budget
assert_pure_kernel bestError_budget_difference
assert_pure_kernel abs_bestError_sub_le_budget
assert_pure_kernel abs_bestError_sub_le_target_budget
assert_pure_kernel zero_budget_stability_sharp

end PhysProof.FreeScalarTubeErrorStability
