import Mathlib.NumberTheory.LSeries.HardyZ
import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import PhysProof.Analysis.ComplexAnalysis.ZetaRealAxisNegative
import PhysProof.Util.AssertPureKernel

/-! Zeros of `riemannZeta` in the critical strip: symmetry, finiteness, and Hardy's `Z` at `0` — Formalizes `criticalZeros`, `mem_criticalZeros`, `reflection_iff_needs_both_bounds`. -/

noncomputable section
open Complex Set Filter
open scoped ComplexConjugate Real

namespace PhysProof.ZetaZeroSymmetry

def criticalZeros : Set ℂ := {s | 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0}

theorem mem_criticalZeros {s : ℂ} :
    s ∈ criticalZeros ↔ 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0 := Iff.rfl

private theorem ne_neg_natCast_of_re_pos {s : ℂ} (h0 : 0 < s.re) : ∀ n : ℕ, s ≠ -n := by
  intro n hn
  have h := congrArg re hn
  rw [neg_re, natCast_re] at h
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

theorem functionalEquation_factor_ne_zero {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    2 * (2 * (π : ℂ)) ^ (-s) * Gamma s * cos (π * s / 2) ≠ 0 := by
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_)
    (Gamma_ne_zero (ne_neg_natCast_of_re_pos h0))) ?_
  · rw [cpow_def_of_ne_zero (mul_ne_zero two_ne_zero hpi)]
    exact exp_ne_zero _
  · intro hc
    obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hc
    have hsk : s = 2 * k + 1 := by
      have h2 : (π : ℂ) * s = π * (2 * k + 1) := by linear_combination 2 * hk
      exact mul_left_cancel₀ hpi h2
    have hre : s.re = 2 * k + 1 := by rw [hsk]; simp
    rw [hre] at h0 h1
    have hk0 : k < 0 := by exact_mod_cast (by linarith : (k : ℝ) < 0)
    have hk1 : k ≤ -1 := by omega
    have : (k : ℝ) ≤ -1 := by exact_mod_cast hk1
    linarith

theorem riemannZeta_one_sub_eq_zero_iff {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    riemannZeta (1 - s) = 0 ↔ riemannZeta s = 0 := by
  have hs1 : s ≠ 1 := fun h => by rw [h, one_re] at h1; exact lt_irrefl _ h1
  rw [riemannZeta_one_sub (ne_neg_natCast_of_re_pos h0) hs1, mul_eq_zero,
    or_iff_right (functionalEquation_factor_ne_zero h0 h1)]

theorem one_sub_mem_iff {s : ℂ} : 1 - s ∈ criticalZeros ↔ s ∈ criticalZeros := by
  simp only [mem_criticalZeros, sub_re, one_re]
  constructor
  · rintro ⟨h0, h1, hz⟩
    have h0' : 0 < s.re := by linarith
    have h1' : s.re < 1 := by linarith
    exact ⟨h0', h1', (riemannZeta_one_sub_eq_zero_iff h0' h1').mp hz⟩
  · rintro ⟨h0, h1, hz⟩
    exact ⟨by linarith, by linarith, (riemannZeta_one_sub_eq_zero_iff h0 h1).mpr hz⟩

theorem conj_mem_iff {s : ℂ} : conj s ∈ criticalZeros ↔ s ∈ criticalZeros := by
  simp only [mem_criticalZeros, conj_re, riemannZeta_conj, map_eq_zero]

theorem one_sub_conj_mem_iff {s : ℂ} : 1 - conj s ∈ criticalZeros ↔ s ∈ criticalZeros :=
  one_sub_mem_iff.trans conj_mem_iff

theorem criticalZeros_inter_abs_im_le_finite (T : ℝ) :
    {s | s ∈ criticalZeros ∧ |s.im| ≤ T}.Finite := by
  refine ((isCompact_closedBall (0 : ℂ) (1 + T)).inter_riemannZetaZeros_finite).subset ?_
  rintro s ⟨⟨h0, h1, hz⟩, hT⟩
  refine ⟨?_, hz⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
    _ ≤ 1 + T := by rw [abs_of_pos h0]; linarith

theorem one_sub_conj_eq_self_iff (s : ℂ) : 1 - conj s = s ↔ s.re = 1 / 2 := by
  constructor
  · intro h
    have := congrArg re h
    simp only [sub_re, one_re, conj_re] at this
    linarith
  · intro h
    apply Complex.ext
    · simp only [sub_re, one_re, conj_re, h]; norm_num
    · simp

theorem offLine_criticalZero_four_distinct {s : ℂ} (hs : s ∈ criticalZeros)
    (hre : s.re ≠ 1 / 2) : [s, conj s, 1 - s, 1 - conj s].Nodup := by
  have him : s.im ≠ 0 :=
    ZetaRealAxisNegative.im_ne_zero_of_riemannZeta_eq_zero hs.2.2 hs.1.le
  have hre' : s.re ≠ 1 - s.re := fun h => hre (by linarith)
  have key : ∀ a b : ℂ, (a.re ≠ b.re ∨ a.im ≠ b.im) → a ≠ b := by
    rintro a b (h | h) rfl <;> exact h rfl
  have h12 : s ≠ conj s :=
    key _ _ (Or.inr (by simp only [conj_im]; intro h; apply him; linarith))
  have h13 : s ≠ 1 - s := key _ _ (Or.inl (by simpa using hre'))
  have h14 : s ≠ 1 - conj s := key _ _ (Or.inl (by simpa using hre'))
  have h23 : conj s ≠ 1 - s := key _ _ (Or.inl (by simpa using hre'))
  have h24 : conj s ≠ 1 - conj s := key _ _ (Or.inl (by simpa using hre'))
  have h34 : 1 - s ≠ 1 - conj s :=
    key _ _ (Or.inr (by simp only [sub_im, one_im, conj_im]; intro h; apply him; linarith))
  simp [List.nodup_cons, h12, h13, h14, h23, h24, h34]

theorem not_nodup_of_re_eq_half {s : ℂ} (hre : s.re = 1 / 2) :
    ¬ [s, conj s, 1 - s, 1 - conj s].Nodup := by
  rw [(one_sub_conj_eq_self_iff s).mpr hre]
  simp

theorem forall_nodup_iff_not_exists_zero_on_critical_line :
    (∀ s ∈ criticalZeros, [s, conj s, 1 - s, 1 - conj s].Nodup) ↔
      ¬ ∃ t : ℝ, riemannZeta (1 / 2 + t * I) = 0 := by
  constructor
  · rintro h ⟨t, ht⟩
    have hmem : (1 / 2 + t * I) ∈ criticalZeros := by
      refine ⟨?_, ?_, ht⟩ <;> norm_num
    exact not_nodup_of_re_eq_half (by simp) (h _ hmem)
  · intro h s hs
    by_cases hre : s.re = 1 / 2
    · refine absurd ⟨s.im, ?_⟩ h
      have hs' : (1 / 2 + (s.im : ℂ) * I) = s := Complex.ext (by simp [hre]) (by simp)
      rw [hs']
      exact hs.2.2
    · exact offLine_criticalZero_four_distinct hs hre

example : ¬ [(1 / 4 : ℂ), conj (1 / 4), 1 - 1 / 4, 1 - conj (1 / 4)].Nodup := by
  have : conj (1 / 4 : ℂ) = 1 / 4 := by simp [conj_ofNat]
  rw [this]
  simp

theorem forall_re_eq_half_iff_forall_re_le_half :
    (∀ s ∈ criticalZeros, s.re = 1 / 2) ↔ ∀ s ∈ criticalZeros, s.re ≤ 1 / 2 := by
  constructor
  · intro h s hs
    exact (h s hs).le
  · intro h s hs
    have h2 := h (1 - s) (one_sub_mem_iff.mpr hs)
    rw [sub_re, one_re] at h2
    linarith [h s hs]

theorem hardyZ_zero_eq : hardyZ 0 = (riemannZeta (1 / 2)).re := by
  have hG : Gammaℝ (1 / 2) = ((π ^ (-(1 / 4 : ℝ)) * Real.Gamma (1 / 4) : ℝ) : ℂ) := by
    rw [Gammaℝ_def, ofReal_mul, ofReal_cpow Real.pi_pos.le, ← Gamma_ofReal]
    congr 2 <;> push_cast <;> ring
  have hg : 0 < π ^ (-(1 / 4 : ℝ)) * Real.Gamma (1 / 4) :=
    mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by norm_num))
  have hΛ : completedRiemannZeta (1 / 2) = riemannZeta (1 / 2) * Gammaℝ (1 / 2) := by
    rw [riemannZeta_def_of_ne_zero (by norm_num),
      div_mul_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos (by norm_num))]
  simp only [hardyZ, ofReal_zero, zero_mul, add_zero]
  rw [hΛ, hG, norm_real, Real.norm_eq_abs, abs_of_pos hg, re_mul_ofReal,
    mul_div_cancel_right₀ _ hg.ne']

theorem hardyZ_zero_le_neg_one : hardyZ 0 ≤ -1 := by
  have h := ZetaRealAxisNegative.riemannZeta_re_le_of_mem_Ioo (σ := 1 / 2)
    (by norm_num) (by norm_num)
  rw [hardyZ_zero_eq]
  push_cast at h
  norm_num at h
  exact h

theorem hardyZ_zero_neg : hardyZ 0 < 0 := by
  linarith [hardyZ_zero_le_neg_one]

theorem exists_zero_of_hardyZ_nonneg {t : ℝ} (ht : 0 ≤ hardyZ t) :
    ∃ c : ℝ, 0 < c ∧ c ≤ |t| ∧ riemannZeta (1 / 2 + c * I) = 0 := by
  have habs : hardyZ |t| = hardyZ t := by
    rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
    · rw [h, hardyZ_neg]
  have h0 := hardyZ_zero_neg
  have hge : (0 : ℝ) ≤ hardyZ |t| := by rw [habs]; exact ht
  obtain ⟨c, ⟨hc0, hct⟩, hc⟩ :=
    intermediate_value_Icc (abs_nonneg t) continuous_hardyZ.continuousOn
      (show (0 : ℝ) ∈ Icc (hardyZ 0) (hardyZ |t|) from ⟨h0.le, hge⟩)
  refine ⟨c, ?_, hct, (hardyZ_eq_zero_iff c).mp hc⟩
  rcases hc0.eq_or_lt with rfl | hpos
  · rw [hc] at h0
    exact absurd h0 (lt_irrefl 0)
  · exact hpos

theorem exists_zero_on_critical_line_iff_exists_hardyZ_nonneg :
    (∃ t : ℝ, riemannZeta (1 / 2 + t * I) = 0) ↔ ∃ t : ℝ, 0 ≤ hardyZ t := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, ((hardyZ_eq_zero_iff t).mpr ht).ge⟩
  · rintro ⟨t, ht⟩
    obtain ⟨c, -, -, hc⟩ := exists_zero_of_hardyZ_nonneg ht
    exact ⟨c, hc⟩

theorem exists_zero_mem_Ioc_iff_exists_hardyZ_nonneg (T : ℝ) :
    (∃ c ∈ Ioc 0 T, riemannZeta (1 / 2 + c * I) = 0) ↔ ∃ t ∈ Icc (-T) T, 0 ≤ hardyZ t := by
  constructor
  · rintro ⟨c, ⟨hc0, hcT⟩, hc⟩
    exact ⟨c, ⟨by linarith, hcT⟩, ((hardyZ_eq_zero_iff c).mpr hc).ge⟩
  · rintro ⟨t, htT, ht⟩
    obtain ⟨c, hc0, hct, hc⟩ := exists_zero_of_hardyZ_nonneg ht
    exact ⟨c, ⟨hc0, hct.trans (abs_le.mpr htT)⟩, hc⟩

theorem mem_criticalZeros_of_hardyZ_eq_zero {t : ℝ} (ht : hardyZ t = 0) :
    (1 / 2 + t * I) ∈ criticalZeros := by
  refine ⟨?_, ?_, (hardyZ_eq_zero_iff t).mp ht⟩ <;> norm_num

open scoped ComplexOrder in
theorem riemannZeta_neg_of_mem_Ioo_neg_two_zero {σ : ℝ} (h2 : -2 < σ) (h0 : σ < 0) :
    (riemannZeta σ).re < 0 ∧ (riemannZeta σ).im = 0 := by
  set s : ℝ := 1 - σ with hs
  have hs1 : 1 < s := by linarith
  have hs3 : s < 3 := by linarith
  have hn : ∀ n : ℕ, (s : ℂ) ≠ -n := ne_neg_natCast_of_re_pos (by simp; linarith)
  have hne1 : (s : ℂ) ≠ 1 := by
    intro h
    have := congrArg re h
    simp at this
    linarith
  have hfe := riemannZeta_one_sub hn hne1
  have hσ : (1 : ℂ) - s = σ := by rw [hs]; push_cast; ring
  rw [hσ] at hfe
  obtain ⟨hζre, hζim⟩ := Complex.pos_iff.mp (riemannZeta_pos_of_one_lt hs1)
  have hζeq : riemannZeta s = ((riemannZeta s).re : ℂ) :=
    Complex.ext (by simp) (by simp [← hζim])
  have hval : riemannZeta σ = ((2 * (2 * π) ^ (-s) * Real.Gamma s *
      Real.cos (π * s / 2) * (riemannZeta s).re : ℝ) : ℂ) := by
    rw [hfe, ofReal_mul, ofReal_mul, ofReal_mul, ofReal_mul, ← hζeq, ← Gamma_ofReal,
      ofReal_cpow (by positivity), ofReal_cos]
    push_cast
    ring_nf
  rw [hval, ofReal_re, ofReal_im]
  refine ⟨?_, rfl⟩
  have hc : Real.cos (π * s / 2) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have ha : 0 < (2 * π) ^ (-s) := Real.rpow_pos_of_pos (by positivity) _
  have hb : 0 < Real.Gamma s := Real.Gamma_pos_of_pos (by linarith)
  have hneg : 2 * (2 * π) ^ (-s) * Real.Gamma s * Real.cos (π * s / 2) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (mul_pos two_pos ha) hb) hc
  exact mul_neg_of_neg_of_pos hneg hζre

theorem riemannZeta_neg_of_mem_Ioo_neg_two_one {σ : ℝ} (h2 : -2 < σ) (h1 : σ < 1) :
    (riemannZeta σ).re < 0 ∧ (riemannZeta σ).im = 0 := by
  rcases lt_or_ge σ 0 with h0 | h0
  · exact riemannZeta_neg_of_mem_Ioo_neg_two_zero h2 h0
  · exact ZetaRealAxisNegative.riemannZeta_neg_of_mem_Ico h0 h1

open scoped ComplexOrder in
theorem riemannZeta_ofReal_lt_zero_of_mem_Ioo_neg_two_one {σ : ℝ} (h2 : -2 < σ)
    (h1 : σ < 1) : riemannZeta σ < 0 :=
  Complex.lt_def.mpr ⟨(riemannZeta_neg_of_mem_Ioo_neg_two_one h2 h1).1,
    (riemannZeta_neg_of_mem_Ioo_neg_two_one h2 h1).2⟩

theorem reflection_iff_needs_both_bounds :
    (¬ ∀ s : ℂ, s.re < 1 → (riemannZeta (1 - s) = 0 ↔ riemannZeta s = 0)) ∧
      ¬ ∀ s : ℂ, 0 < s.re → (riemannZeta (1 - s) = 0 ↔ riemannZeta s = 0) := by
  have hz : riemannZeta (-2) = 0 := by
    have := riemannZeta_neg_two_mul_nat_add_one 0
    norm_num at this
    exact this
  have h3 : riemannZeta 3 ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by norm_num)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (h (-2) (by norm_num)).mpr hz
    norm_num at this
    exact h3 this
  · have := (h 3 (by norm_num)).mp (by norm_num; exact hz)
    exact h3 this

theorem negativity_fails_below_neg_two :
    ¬ ∀ σ : ℝ, σ < 0 → (riemannZeta σ).re < 0 := by
  intro h
  have h3 := h (-3) (by norm_num)
  have hv : riemannZeta (-3) = 1 / 120 := by
    have := riemannZeta_neg_nat_eq_bernoulli' 3
    norm_num [bernoulli'_four] at this
    exact this
  push_cast at h3
  rw [hv] at h3
  norm_num at h3

example : riemannZeta (-1) = -1 / 12 ∧ (riemannZeta ((-1 : ℝ) : ℂ)).re < 0 := by
  refine ⟨?_, (riemannZeta_neg_of_mem_Ioo_neg_two_zero (by norm_num) (by norm_num)).1⟩
  have := riemannZeta_neg_nat_eq_bernoulli' 1
  norm_num [bernoulli'_two] at this
  rw [this]
  norm_num

example (s : ℂ) (hs : s ∈ criticalZeros) :
    1 - s ∈ criticalZeros ∧ conj s ∈ criticalZeros ∧ 1 - conj s ∈ criticalZeros :=
  ⟨one_sub_mem_iff.mpr hs, conj_mem_iff.mpr hs, one_sub_conj_mem_iff.mpr hs⟩

assert_pure_kernel criticalZeros
assert_pure_kernel mem_criticalZeros
assert_pure_kernel functionalEquation_factor_ne_zero
assert_pure_kernel riemannZeta_one_sub_eq_zero_iff
assert_pure_kernel one_sub_mem_iff
assert_pure_kernel conj_mem_iff
assert_pure_kernel one_sub_conj_mem_iff
assert_pure_kernel criticalZeros_inter_abs_im_le_finite
assert_pure_kernel one_sub_conj_eq_self_iff
assert_pure_kernel offLine_criticalZero_four_distinct
assert_pure_kernel not_nodup_of_re_eq_half
assert_pure_kernel forall_nodup_iff_not_exists_zero_on_critical_line
assert_pure_kernel forall_re_eq_half_iff_forall_re_le_half
assert_pure_kernel hardyZ_zero_eq
assert_pure_kernel hardyZ_zero_le_neg_one
assert_pure_kernel hardyZ_zero_neg
assert_pure_kernel exists_zero_of_hardyZ_nonneg
assert_pure_kernel exists_zero_on_critical_line_iff_exists_hardyZ_nonneg
assert_pure_kernel exists_zero_mem_Ioc_iff_exists_hardyZ_nonneg
assert_pure_kernel mem_criticalZeros_of_hardyZ_eq_zero
assert_pure_kernel riemannZeta_neg_of_mem_Ioo_neg_two_zero
assert_pure_kernel riemannZeta_neg_of_mem_Ioo_neg_two_one
assert_pure_kernel riemannZeta_ofReal_lt_zero_of_mem_Ioo_neg_two_one
assert_pure_kernel reflection_iff_needs_both_bounds
assert_pure_kernel negativity_fails_below_neg_two

end PhysProof.ZetaZeroSymmetry
