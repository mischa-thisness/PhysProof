import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Data.Finset.Max
import PhysProof.Analysis.ComplexAnalysis.ZetaZeroSymmetry

/-! Zeta on the real segment — ζ(σ)<0 for 0<σ<1, real zeros only trivial, other zeros symmetric under s↦1−s and conjugation, none with 0<|Im s|<δ (δ not explicit), RH equivalent to its part Re s≥1/2, Im s>0. RH stays open. -/

noncomputable section

namespace PhysProof.RiemannHypothesis.RealSegment

open Complex
open scoped ComplexConjugate

open PhysProof.ZetaZeroSymmetry (criticalZeros)

theorem riemannZeta_real_and_neg_of_mem_Ioo {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    riemannZeta σ = ((riemannZeta σ).re : ℂ) ∧ (riemannZeta σ).re < 0 := by
  have h := PhysProof.ZetaRealAxisNegative.riemannZeta_neg_of_mem_Ioo h0 h1
  refine ⟨Complex.ext (by simp) (by simp [h.2]), h.1⟩

theorem riemannZeta_re_le_of_mem_Ioo {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    (riemannZeta σ).re ≤ σ / (σ - 1) :=
  PhysProof.ZetaRealAxisNegative.riemannZeta_re_le_of_mem_Ioo h0 h1

theorem riemannZeta_ne_zero_of_mem_Ioo {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    riemannZeta σ ≠ 0 :=
  PhysProof.ZetaRealAxisNegative.riemannZeta_ne_zero_of_real_mem_Ioo h0 h1

theorem riemannZeta_conj_eq (s : ℂ) : riemannZeta (conj s) = conj (riemannZeta s) :=
  riemannZeta_conj s

theorem im_ne_zero_of_mem_criticalZeros {s : ℂ} (hs : s ∈ criticalZeros) : s.im ≠ 0 :=
  PhysProof.ZetaRealAxisNegative.im_ne_zero_of_riemannZeta_eq_zero hs.2.2 hs.1.le

theorem quadruple_mem_criticalZeros {s : ℂ} (hs : s ∈ criticalZeros) :
    s.im ≠ 0 ∧ 1 - s ∈ criticalZeros ∧ conj s ∈ criticalZeros ∧
      1 - conj s ∈ criticalZeros :=
  ⟨im_ne_zero_of_mem_criticalZeros hs, ZetaZeroSymmetry.one_sub_mem_iff.mpr hs,
    ZetaZeroSymmetry.conj_mem_iff.mpr hs, ZetaZeroSymmetry.one_sub_conj_mem_iff.mpr hs⟩

theorem re_pos_of_riemannZeta_eq_zero {s : ℂ} (hz : riemannZeta s = 0)
    (hnt : ¬∃ n : ℕ, s = -2 * (n + 1)) : 0 < s.re := by
  by_contra hlt
  have hle : s.re ≤ 0 := not_lt.mp hlt
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [riemannZeta_zero] at hz
    norm_num at hz
  set t : ℂ := 1 - s with ht
  have hre : 1 ≤ t.re := by
    rw [ht, sub_re, one_re]
    linarith
  have htn : ∀ n : ℕ, t ≠ -n := by
    intro n hn
    have h := congrArg Complex.re hn
    rw [neg_re, natCast_re] at h
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hst : 1 - t = s := by rw [ht]; ring
  have ht1 : t ≠ 1 := by
    intro h
    apply hs0
    rw [← hst, h, sub_self]
  have hfe := riemannZeta_one_sub htn ht1
  rw [hst, hz] at hfe
  have hzt : riemannZeta t ≠ 0 := riemannZeta_ne_zero_of_one_le_re hre
  have hG : Complex.Gamma t ≠ 0 := Complex.Gamma_ne_zero htn
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hpow : (2 * (Real.pi : ℂ)) ^ (-t) ≠ 0 := by
    rw [cpow_def_of_ne_zero (mul_ne_zero two_ne_zero hpi)]
    exact exp_ne_zero _
  have hcos : Complex.cos (Real.pi * t / 2) = 0 := by
    by_contra hc
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpow) hG) hc) hzt
      hfe.symm
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos
  have htk : t = 2 * k + 1 := by
    have h2 : (Real.pi : ℂ) * t = Real.pi * (2 * k + 1) := by linear_combination 2 * hk
    exact mul_left_cancel₀ hpi h2
  have hsk : s = -2 * (k : ℂ) := by
    rw [← hst, htk]
    ring
  have hkre : s.re = -2 * (k : ℝ) := by
    rw [hsk, mul_re, intCast_re, intCast_im]
    norm_num
  have hk0 : 0 ≤ k := by
    by_contra hnonneg
    have hneg : k < 0 := not_le.mp hnonneg
    have : (k : ℝ) < 0 := by exact_mod_cast hneg
    linarith
  rcases hk0.eq_or_lt with hk00 | hkpos
  · apply hs0
    rw [hsk, ← hk00, Int.cast_zero, mul_zero]
  · apply hnt
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hk0
    refine ⟨m - 1, ?_⟩
    have hm1 : 1 ≤ m := by omega
    rw [hsk, hm]
    push_cast [hm1]
    ring

theorem mem_criticalZeros_of_riemannZeta_eq_zero {s : ℂ} (hz : riemannZeta s = 0)
    (hnt : ¬∃ n : ℕ, s = -2 * (n + 1)) : s ∈ criticalZeros := by
  refine ⟨re_pos_of_riemannZeta_eq_zero hz hnt, ?_, hz⟩
  by_contra hge
  exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hge) hz

theorem im_ne_zero_of_nontrivial_zero {s : ℂ} (hz : riemannZeta s = 0)
    (hnt : ¬∃ n : ℕ, s = -2 * (n + 1)) : s.im ≠ 0 :=
  im_ne_zero_of_mem_criticalZeros (mem_criticalZeros_of_riemannZeta_eq_zero hz hnt)

theorem riemannZeta_ofReal_eq_zero_iff (σ : ℝ) :
    riemannZeta σ = 0 ↔ ∃ n : ℕ, (σ : ℂ) = -2 * (n + 1) := by
  constructor
  · intro hz
    by_contra hnt
    exact im_ne_zero_of_nontrivial_zero hz hnt (ofReal_im σ)
  · rintro ⟨n, hn⟩
    rw [hn]
    exact riemannZeta_neg_two_mul_nat_add_one n

theorem exists_upper_right_quadruple_member {s : ℂ} (hs : s ∈ criticalZeros) :
    ∃ ρ : ℂ, (ρ = s ∨ ρ = conj s ∨ ρ = 1 - s ∨ ρ = 1 - conj s) ∧ ρ ∈ criticalZeros ∧
      0 < ρ.im ∧ 1 / 2 ≤ ρ.re ∧ (ρ.re = 1 / 2 ↔ s.re = 1 / 2) := by
  have him : s.im ≠ 0 := im_ne_zero_of_mem_criticalZeros hs
  rcases lt_or_gt_of_ne him with hneg | hpos
  · rcases le_or_gt (1 / 2 : ℝ) s.re with hre | hre
    · refine ⟨conj s, Or.inr (Or.inl rfl), ZetaZeroSymmetry.conj_mem_iff.mpr hs, ?_, ?_, ?_⟩
      · rw [conj_im]; linarith
      · rw [conj_re]; exact hre
      · simp only [conj_re]
    · refine ⟨1 - s, Or.inr (Or.inr (Or.inl rfl)), ZetaZeroSymmetry.one_sub_mem_iff.mpr hs,
        ?_, ?_, ?_⟩
      · rw [sub_im, one_im]; linarith
      · rw [sub_re, one_re]; linarith
      · rw [sub_re, one_re]; constructor <;> intro h <;> linarith
  · rcases le_or_gt (1 / 2 : ℝ) s.re with hre | hre
    · exact ⟨s, Or.inl rfl, hs, hpos, hre, Iff.rfl⟩
    · refine ⟨1 - conj s, Or.inr (Or.inr (Or.inr rfl)),
        ZetaZeroSymmetry.one_sub_conj_mem_iff.mpr hs, ?_, ?_, ?_⟩
      · rw [sub_im, one_im, conj_im]; linarith
      · rw [sub_re, one_re, conj_re]; linarith
      · rw [sub_re, one_re, conj_re]; constructor <;> intro h <;> linarith

theorem riemannHypothesis_iff_upper_right :
    _root_.RiemannHypothesis ↔
      ∀ s : ℂ, riemannZeta s = 0 → 0 < s.im → 1 / 2 ≤ s.re → s.re = 1 / 2 := by
  constructor
  · intro h s hz him _
    refine h s hz ?_ ?_
    · rintro ⟨n, rfl⟩
      have h0 : (-2 * ((n : ℂ) + 1)).im = 0 := by simp
      linarith
    · rintro rfl
      rw [one_im] at him
      exact lt_irrefl 0 him
  · intro h s hz hnt _
    obtain ⟨ρ, -, hρ, him, hre, hiff⟩ :=
      exists_upper_right_quadruple_member (mem_criticalZeros_of_riemannZeta_eq_zero hz hnt)
    exact hiff.mp (h ρ hρ.2.2 him hre)

theorem exists_zeroFree_band :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℂ, riemannZeta s = 0 → |s.im| < δ → ∃ n : ℕ, s = -2 * (n + 1) := by
  classical
  have hfin := ZetaZeroSymmetry.criticalZeros_inter_abs_im_le_finite 1
  let F : Finset ℝ := insert 1 (hfin.toFinset.image fun s : ℂ => |s.im|)
  have h1F : (1 : ℝ) ∈ F := Finset.mem_insert_self _ _
  have hne : F.Nonempty := ⟨1, h1F⟩
  refine ⟨F.min' hne, ?_, ?_⟩
  · rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.mp hy with hy1 | hy
    · rw [hy1]; exact one_pos
    · obtain ⟨s, hs, hsy⟩ := Finset.mem_image.mp hy
      have hs' : s ∈ criticalZeros ∧ |s.im| ≤ 1 := hfin.mem_toFinset.mp hs
      rw [← hsy]
      exact abs_pos.mpr (im_ne_zero_of_mem_criticalZeros hs'.1)
  · intro s hz hlt
    by_contra hnt
    have hcrit := mem_criticalZeros_of_riemannZeta_eq_zero hz hnt
    have hmin1 : F.min' hne ≤ 1 := Finset.min'_le F 1 h1F
    have hmem : s ∈ hfin.toFinset :=
      hfin.mem_toFinset.mpr (show s ∈ criticalZeros ∧ |s.im| ≤ 1 from ⟨hcrit, by linarith⟩)
    have hle : F.min' hne ≤ |s.im| :=
      Finset.min'_le F _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hmem))
    linarith

theorem exists_pos_le_abs_im_of_mem_criticalZeros :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ criticalZeros, δ ≤ |s.im| := by
  obtain ⟨δ, hδ, h⟩ := exists_zeroFree_band
  refine ⟨δ, hδ, fun s hs => ?_⟩
  by_contra hlt
  obtain ⟨n, hn⟩ := h s hs.2.2 (not_le.mp hlt)
  have hre : s.re = (-2 * ((n : ℂ) + 1)).re := congrArg Complex.re hn
  have h2 : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpos : 0 < s.re := hs.1
  linarith

example : riemannZeta ((-2 : ℝ) : ℂ) = 0 :=
  (riemannZeta_ofReal_eq_zero_iff (-2)).mpr ⟨0, by norm_num⟩

example : riemannZeta ((1 / 2 : ℝ) : ℂ) ≠ 0 :=
  riemannZeta_ne_zero_of_mem_Ioo (by norm_num) (by norm_num)

example : ¬ ∀ s : ℂ, riemannZeta s = 0 → s.im ≠ 0 := by
  intro h
  exact h (-2) (by simpa using riemannZeta_neg_two_mul_nat_add_one 0) (by simp)

assert_no_sorry riemannZeta_real_and_neg_of_mem_Ioo
assert_no_sorry quadruple_mem_criticalZeros
assert_no_sorry riemannZeta_ofReal_eq_zero_iff
assert_no_sorry im_ne_zero_of_nontrivial_zero
assert_no_sorry exists_upper_right_quadruple_member
assert_no_sorry riemannHypothesis_iff_upper_right
assert_no_sorry exists_zeroFree_band
assert_no_sorry exists_pos_le_abs_im_of_mem_criticalZeros
assert_pure_kernel riemannZeta_real_and_neg_of_mem_Ioo
assert_pure_kernel riemannZeta_re_le_of_mem_Ioo
assert_pure_kernel riemannZeta_conj_eq
assert_pure_kernel quadruple_mem_criticalZeros
assert_pure_kernel re_pos_of_riemannZeta_eq_zero
assert_pure_kernel mem_criticalZeros_of_riemannZeta_eq_zero
assert_pure_kernel riemannZeta_ofReal_eq_zero_iff
assert_pure_kernel im_ne_zero_of_nontrivial_zero
assert_pure_kernel exists_upper_right_quadruple_member
assert_pure_kernel riemannHypothesis_iff_upper_right
assert_pure_kernel exists_zeroFree_band
assert_pure_kernel exists_pos_le_abs_im_of_mem_criticalZeros

end PhysProof.RiemannHypothesis.RealSegment
