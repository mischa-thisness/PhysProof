import PhysProof.Validation.ParticlePhysics.QEDTwoLoopClosedForm
import PhysProof.Util.AssertPureKernel
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Electron g-2 three-loop coefficient from its closed form — Evaluates the Laporta–Remiddi closed form of the three-loop QED coefficient of the electron anomalous magnetic moment. -/

set_option linter.style.longLine false

namespace PhysProof.QEDThreeLoop

open Filter Topology
open PhysProof.QEDTwoLoop

theorem tsum_le_sum_range_add_of_telescoping_from {f u : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (M : ℕ) (hu : ∀ n, M ≤ n → 0 ≤ u n) (hstep : ∀ n, M ≤ n → f n ≤ u n - u (n + 1)) :
    ∑' n, f n ≤ ∑ n ∈ Finset.range M, f n + u M := by
  have h := tsum_le_sum_range_add_of_telescoping (u := fun n => u (max n M)) hf
    (fun n => hu _ (le_max_right n M)) M (fun n hn => ?_)
  · simpa using h
  · have h1 : max n M = n := max_eq_left hn
    have h2 : max (n + 1) M = n + 1 := max_eq_left (Nat.le_succ_of_le hn)
    simp only [h1, h2]
    exact hstep n hn

theorem apery_upper_step_twenty (n : ℕ) (hn : 20 ≤ n) :
    1 / ((n : ℝ) + 1) ^ 3 ≤
      1 / (2 * (n : ℝ) ^ 2 + 2 * n + 1763 / 1764) -
        1 / (2 * ((n + 1 : ℕ) : ℝ) ^ 2 + 2 * ((n + 1 : ℕ) : ℝ) + 1763 / 1764) := by
  have hx : (20 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  have h1 : (0 : ℝ) < 2 * (n : ℝ) ^ 2 + 2 * n + 1763 / 1764 := by positivity
  have h2 : (0 : ℝ) < 2 * ((n : ℝ) + 1) ^ 2 + 2 * ((n : ℝ) + 1) + 1763 / 1764 := by positivity
  have h3 : (0 : ℝ) < ((n : ℝ) + 1) ^ 3 := by positivity
  have key : 1 / (2 * (n : ℝ) ^ 2 + 2 * n + 1763 / 1764) -
        1 / (2 * ((n : ℝ) + 1) ^ 2 + 2 * ((n : ℝ) + 1) + 1763 / 1764) - 1 / ((n : ℝ) + 1) ^ 3 =
      (((n : ℝ) + 1) ^ 2 / 441 - (1763 / 1764) ^ 2) /
        (((n : ℝ) + 1) ^ 3 * (2 * (n : ℝ) ^ 2 + 2 * n + 1763 / 1764) *
          (2 * ((n : ℝ) + 1) ^ 2 + 2 * ((n : ℝ) + 1) + 1763 / 1764)) := by
    field_simp
    ring
  have hnum : 0 ≤ ((n : ℝ) + 1) ^ 2 / 441 - (1763 / 1764) ^ 2 := by nlinarith
  have : 0 ≤ (((n : ℝ) + 1) ^ 2 / 441 - (1763 / 1764) ^ 2) /
        (((n : ℝ) + 1) ^ 3 * (2 * (n : ℝ) ^ 2 + 2 * n + 1763 / 1764) *
          (2 * ((n : ℝ) + 1) ^ 2 + 2 * ((n : ℝ) + 1) + 1763 / 1764)) := by
    apply div_nonneg hnum
    positivity
  linarith

theorem apery_partial_twenty :
    ∑ n ∈ Finset.range 20, 1 / ((n : ℝ) + 1) ^ 3 =
      336658814638864376538323 / 280346265322438720204800 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

theorem aperyConstant_bracket_twenty :
    (336658814638864376538323 / 280346265322438720204800 : ℝ) + 1 / 841 ≤ aperyConstant ∧
      aperyConstant ≤ 336658814638864376538323 / 280346265322438720204800 + 1764 / 1483523 := by
  have hf : ∀ n : ℕ, 0 ≤ 1 / ((n : ℝ) + 1) ^ 3 := fun n => by positivity
  constructor
  · have h := sum_range_add_le_tsum_of_telescoping hf aperyConstant_summable 20
      (l := fun n : ℕ => 1 / (2 * (n : ℝ) ^ 2 + 2 * n + 1))
      (fun n _ => apery_lower_step n) apery_lower_tendsto
    rw [apery_partial_twenty] at h
    unfold aperyConstant
    norm_num at h ⊢
    linarith
  · have h := tsum_le_sum_range_add_of_telescoping hf
      (u := fun n : ℕ => 1 / (2 * (n : ℝ) ^ 2 + 2 * n + 1763 / 1764))
      (fun n => by positivity) 20 (fun n hn => apery_upper_step_twenty n hn)
    rw [apery_partial_twenty] at h
    unfold aperyConstant
    norm_num at h ⊢
    linarith

theorem aperyConstant_bracket_tight :
    (12020569026005 / 10 ^ 13 : ℝ) ≤ aperyConstant ∧ aperyConstant ≤ 12020569034021 / 10 ^ 13 := by
  obtain ⟨h1, h2⟩ := aperyConstant_bracket_twenty
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

noncomputable def zetaFive : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 5

theorem zetaFive_summable : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 5) := by
  have h := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 5))
  refine h.congr (fun n => ?_)
  push_cast
  ring

theorem riemannZeta_five_eq_zetaFive : riemannZeta 5 = (zetaFive : ℂ) := by
  have h := zeta_nat_eq_tsum_of_gt_one (k := 5) (by norm_num)
  have hs : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℂ) ^ 5) := by
    refine (Complex.summable_ofReal.mpr zetaFive_summable).congr (fun n => ?_)
    push_cast
    ring
  rw [show ((5 : ℕ) : ℂ) = 5 by norm_num] at h
  rw [h, tsum_eq_zero_add' hs, zetaFive, Complex.ofReal_tsum]
  simp only [CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    div_zero, zero_add]
  congr 1
  funext n
  push_cast
  ring

theorem zetaFive_upper_step (n : ℕ) (hn : 1 ≤ n) :
    1 / ((n : ℝ) + 1) ^ 5 ≤
      9 / (36 * ((n : ℝ) ^ 2 + n) ^ 2 + 48 * ((n : ℝ) ^ 2 + n) - 2) -
        9 / (36 * (((n + 1 : ℕ) : ℝ) ^ 2 + ((n + 1 : ℕ) : ℝ)) ^ 2 +
          48 * (((n + 1 : ℕ) : ℝ) ^ 2 + ((n + 1 : ℕ) : ℝ)) - 2) := by
  have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  have h1 : (0 : ℝ) < 36 * ((n : ℝ) ^ 2 + n) ^ 2 + 48 * ((n : ℝ) ^ 2 + n) - 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) ^ 2 + n := by nlinarith
    nlinarith
  have h2 : (0 : ℝ) < 36 * (((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1)) ^ 2 +
      48 * (((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1)) - 2 := by
    have : (2 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1) := by nlinarith
    nlinarith
  have h3 : (0 : ℝ) < ((n : ℝ) + 1) ^ 5 := by positivity
  have h1' := h1.ne'
  have h2' := h2.ne'
  have h3' := h3.ne'
  have key : 9 / (36 * ((n : ℝ) ^ 2 + n) ^ 2 + 48 * ((n : ℝ) ^ 2 + n) - 2) -
        9 / (36 * (((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1)) ^ 2 +
          48 * (((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1)) - 2) - 1 / ((n : ℝ) + 1) ^ 5 =
      (2640 * ((n : ℝ) + 1) ^ 2 - 4) /
        (((n : ℝ) + 1) ^ 5 * (36 * ((n : ℝ) ^ 2 + n) ^ 2 + 48 * ((n : ℝ) ^ 2 + n) - 2) *
          (36 * (((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1)) ^ 2 +
            48 * (((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1)) - 2)) := by
    rw [div_sub_div _ _ h1' h2', div_sub_div _ _ (mul_ne_zero h1' h2') h3',
      div_eq_div_iff (mul_ne_zero (mul_ne_zero h1' h2') h3')
        (mul_ne_zero (mul_ne_zero h3' h1') h2')]
    ring
  have hnum : 0 ≤ 2640 * ((n : ℝ) + 1) ^ 2 - 4 := by nlinarith
  have : 0 ≤ (2640 * ((n : ℝ) + 1) ^ 2 - 4) /
        (((n : ℝ) + 1) ^ 5 * (36 * ((n : ℝ) ^ 2 + n) ^ 2 + 48 * ((n : ℝ) ^ 2 + n) - 2) *
          (36 * (((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1)) ^ 2 +
            48 * (((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1)) - 2)) := by
    apply div_nonneg hnum
    positivity
  linarith

theorem zetaFive_lower_step (n : ℕ) (hn : 3 ≤ n) :
    9 / (36 * ((n : ℝ) ^ 2 + n) ^ 2 + 48 * ((n : ℝ) ^ 2 + n) + 1) -
        9 / (36 * (((n + 1 : ℕ) : ℝ) ^ 2 + ((n + 1 : ℕ) : ℝ)) ^ 2 +
          48 * (((n + 1 : ℕ) : ℝ) ^ 2 + ((n + 1 : ℕ) : ℝ)) + 1)
      ≤ 1 / ((n : ℝ) + 1) ^ 5 := by
  have hx : (3 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  have h1 : (0 : ℝ) < 36 * ((n : ℝ) ^ 2 + n) ^ 2 + 48 * ((n : ℝ) ^ 2 + n) + 1 := by positivity
  have h2 : (0 : ℝ) < 36 * (((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1)) ^ 2 +
      48 * (((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1)) + 1 := by positivity
  have h3 : (0 : ℝ) < ((n : ℝ) + 1) ^ 5 := by positivity
  have key : 1 / ((n : ℝ) + 1) ^ 5 -
        (9 / (36 * ((n : ℝ) ^ 2 + n) ^ 2 + 48 * ((n : ℝ) ^ 2 + n) + 1) -
          9 / (36 * (((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1)) ^ 2 +
            48 * (((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1)) + 1)) =
      (216 * ((n : ℝ) + 1) ^ 4 - 2136 * ((n : ℝ) + 1) ^ 2 + 1) /
        (((n : ℝ) + 1) ^ 5 * (36 * ((n : ℝ) ^ 2 + n) ^ 2 + 48 * ((n : ℝ) ^ 2 + n) + 1) *
          (36 * (((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1)) ^ 2 +
            48 * (((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1)) + 1)) := by
    field_simp
    ring
  have hk : (16 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  have hnum : 0 ≤ 216 * ((n : ℝ) + 1) ^ 4 - 2136 * ((n : ℝ) + 1) ^ 2 + 1 := by
    have : 216 * ((n : ℝ) + 1) ^ 4 - 2136 * ((n : ℝ) + 1) ^ 2 + 1 =
        ((n : ℝ) + 1) ^ 2 * (216 * ((n : ℝ) + 1) ^ 2 - 2136) + 1 := by ring
    rw [this]
    have : 0 ≤ 216 * ((n : ℝ) + 1) ^ 2 - 2136 := by linarith
    positivity
  have : 0 ≤ (216 * ((n : ℝ) + 1) ^ 4 - 2136 * ((n : ℝ) + 1) ^ 2 + 1) /
        (((n : ℝ) + 1) ^ 5 * (36 * ((n : ℝ) ^ 2 + n) ^ 2 + 48 * ((n : ℝ) ^ 2 + n) + 1) *
          (36 * (((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1)) ^ 2 +
            48 * (((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1)) + 1)) := by
    apply div_nonneg hnum
    positivity
  linarith

theorem zetaFive_lower_tendsto :
    Tendsto (fun n : ℕ => 9 / (36 * ((n : ℝ) ^ 2 + n) ^ 2 + 48 * ((n : ℝ) ^ 2 + n) + 1))
      atTop (𝓝 0) := by
  have h9 : Tendsto (fun n : ℕ => 9 * (1 / ((n : ℝ) + 1))) atTop (𝓝 (9 * 0)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 9
  rw [mul_zero] at h9
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h9 (fun n => ?_) (fun n => ?_)
  · positivity
  · have hx : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [mul_one_div]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith

theorem zetaFive_partial_ten :
    ∑ n ∈ Finset.range 10, 1 / ((n : ℝ) + 1) ^ 5 = 105376229094957931 / 101625502003200000 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

theorem zetaFive_bracket_exact :
    (105376229094957931 / 101625502003200000 : ℝ) + 9 / 440881 ≤ zetaFive ∧
      zetaFive ≤ 105376229094957931 / 101625502003200000 + 9 / 440878 := by
  have hf : ∀ n : ℕ, 0 ≤ 1 / ((n : ℝ) + 1) ^ 5 := fun n => by positivity
  constructor
  · have h := sum_range_add_le_tsum_of_telescoping hf zetaFive_summable 10
      (l := fun n : ℕ => 9 / (36 * ((n : ℝ) ^ 2 + n) ^ 2 + 48 * ((n : ℝ) ^ 2 + n) + 1))
      (fun n hn => zetaFive_lower_step n (by omega)) zetaFive_lower_tendsto
    rw [zetaFive_partial_ten] at h
    unfold zetaFive
    norm_num at h ⊢
    linarith
  · have h := tsum_le_sum_range_add_of_telescoping_from hf
      (u := fun n : ℕ => 9 / (36 * ((n : ℝ) ^ 2 + n) ^ 2 + 48 * ((n : ℝ) ^ 2 + n) - 2)) 10
      (fun n hn => by
        have hx : (10 : ℝ) ≤ n := by exact_mod_cast hn
        have : (0 : ℝ) < 36 * ((n : ℝ) ^ 2 + n) ^ 2 + 48 * ((n : ℝ) ^ 2 + n) - 2 := by
          nlinarith
        positivity)
      (fun n hn => zetaFive_upper_step n (by omega))
    rw [zetaFive_partial_ten] at h
    unfold zetaFive
    norm_num at h ⊢
    linarith

theorem zetaFive_bracket :
    (10369277550164 / 10 ^ 13 : ℝ) ≤ zetaFive ∧ zetaFive ≤ 10369277551554 / 10 ^ 13 := by
  obtain ⟨h1, h2⟩ := zetaFive_bracket_exact
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

noncomputable def polylogFourHalf : ℝ := ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 4

theorem polylogFourHalf_summable :
    Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 4) := by
  have hg : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) :=
    (summable_geometric_two.mul_left (1 / 2)).congr (fun n => by ring)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hg
  apply div_le_self (by positivity)
  have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  exact one_le_pow₀ this

theorem polylogFourHalf_upper_step (n : ℕ) :
    (1 / 2 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 4 ≤
      (1 / 2 : ℝ) ^ n / ((n : ℝ) + 1) ^ 4 -
        (1 / 2 : ℝ) ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + 1) ^ 4 := by
  have h0 : (0 : ℝ) < ((n : ℝ) + 1) ^ 4 := by positivity
  have hle : ((n : ℝ) + 1) ^ 4 ≤ (((n + 1 : ℕ) : ℝ) + 1) ^ 4 := by
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    linarith
  have h1 : (1 / 2 : ℝ) ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + 1) ^ 4 ≤
      (1 / 2 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 4 :=
    div_le_div_of_nonneg_left (by positivity) h0 hle
  have h2 : (1 / 2 : ℝ) ^ n / ((n : ℝ) + 1) ^ 4 =
      2 * ((1 / 2 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 4) := by
    rw [pow_succ]
    ring
  linarith

theorem polylogFourHalf_partial_sixteen :
    ∑ n ∈ Finset.range 16, (1 / 2 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 4 =
      9150377432880296242199353649 / 17682604212000062082908160000 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

theorem polylogFourHalf_bracket_exact :
    (9150377432880296242199353649 / 17682604212000062082908160000 : ℝ) + 1 / 10947264512 ≤
        polylogFourHalf ∧
      polylogFourHalf ≤
        9150377432880296242199353649 / 17682604212000062082908160000 + 1 / 5473632256 := by
  have hf : ∀ n : ℕ, 0 ≤ (1 / 2 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 4 := fun n => by positivity
  constructor
  · have h := sum_range_add_le_tsum_of_telescoping hf polylogFourHalf_summable 16
      (l := fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 4)
      (fun n _ => sub_le_self _ (hf (n + 1))) polylogFourHalf_summable.tendsto_atTop_zero
    rw [polylogFourHalf_partial_sixteen] at h
    unfold polylogFourHalf
    norm_num at h ⊢
    linarith
  · have h := tsum_le_sum_range_add_of_telescoping hf
      (u := fun n : ℕ => (1 / 2 : ℝ) ^ n / ((n : ℝ) + 1) ^ 4)
      (fun n => by positivity) 16 (fun n _ => polylogFourHalf_upper_step n)
    rw [polylogFourHalf_partial_sixteen] at h
    unfold polylogFourHalf
    norm_num at h ⊢
    linarith

theorem polylogFourHalf_bracket :
    (5174790616127 / 10 ^ 13 : ℝ) ≤ polylogFourHalf ∧
      polylogFourHalf ≤ 5174790617042 / 10 ^ 13 := by
  obtain ⟨h1, h2⟩ := polylogFourHalf_bracket_exact
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

noncomputable def laportaRemiddi : ℝ :=
  28259 / 5184 + 17101 / 810 * Real.pi ^ 2 - 298 / 9 * Real.pi ^ 2 * Real.log 2
    + 139 / 18 * aperyConstant - 239 / 2160 * Real.pi ^ 4
    + 83 / 72 * Real.pi ^ 2 * aperyConstant - 215 / 24 * zetaFive
    + 100 / 3 * (polylogFourHalf + Real.log 2 ^ 4 / 24 - Real.pi ^ 2 * Real.log 2 ^ 2 / 24)

theorem laportaRemiddi_eq_riemannZeta_form :
    laportaRemiddi =
      28259 / 5184 + 17101 / 810 * Real.pi ^ 2 - 298 / 9 * Real.pi ^ 2 * Real.log 2
        + 139 / 18 * (riemannZeta 3).re - 239 / 2160 * Real.pi ^ 4
        + 83 / 72 * Real.pi ^ 2 * (riemannZeta 3).re - 215 / 24 * (riemannZeta 5).re
        + 100 / 3 * (polylogFourHalf + Real.log 2 ^ 4 / 24 - Real.pi ^ 2 * Real.log 2 ^ 2 / 24) := by
  rw [riemannZeta_three_eq_aperyConstant, riemannZeta_five_eq_zetaFive, Complex.ofReal_re,
    Complex.ofReal_re]
  rfl

theorem laportaRemiddi_bracket :
    (118124140 / 10 ^ 8 : ℝ) < laportaRemiddi ∧ laportaRemiddi < 118124150 / 10 ^ 8 := by
  have hπlo : (3141592653589793 / 10 ^ 15 : ℝ) < Real.pi := by
    have := Real.pi_gt_d20
    norm_num at this ⊢
    linarith
  have hπhi : Real.pi < 3141592653589794 / 10 ^ 15 := by
    have := Real.pi_lt_d20
    norm_num at this ⊢
    linarith
  have hL := Real.log_two_near_10
  rw [abs_le] at hL
  have hLlo : (693147180457734 / 10 ^ 15 : ℝ) ≤ Real.log 2 := by
    have := hL.1
    norm_num at this ⊢
    linarith
  have hLhi : Real.log 2 ≤ 693147180657735 / 10 ^ 15 := by
    have := hL.2
    norm_num at this ⊢
    linarith
  have hL0 : (0 : ℝ) ≤ Real.log 2 := by linarith
  have hP0 : (0 : ℝ) ≤ Real.pi ^ 2 := by positivity
  have hPlo : (9869604401089357 / 10 ^ 15 : ℝ) ≤ Real.pi ^ 2 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hπlo.le 2)
  have hPhi : Real.pi ^ 2 ≤ 9869604401089364 / 10 ^ 15 :=
    le_trans (pow_le_pow_left₀ Real.pi_pos.le hπhi.le 2) (by norm_num)
  have hPLlo : (6841088462848330 / 10 ^ 15 : ℝ) ≤ Real.pi ^ 2 * Real.log 2 :=
    le_trans (by norm_num) (mul_le_mul hPlo hLlo (by norm_num) hP0)
  have hPLhi : Real.pi ^ 2 * Real.log 2 ≤ 6841088464822266 / 10 ^ 15 :=
    le_trans (mul_le_mul hPhi hLhi hL0 (by norm_num)) (by norm_num)
  have hP2lo : (97409091034002405 / 10 ^ 15 : ℝ) ≤ Real.pi ^ 2 * Real.pi ^ 2 :=
    le_trans (by norm_num) (mul_le_mul hPlo hPlo (by norm_num) hP0)
  have hP2hi : Real.pi ^ 2 * Real.pi ^ 2 ≤ 97409091034002544 / 10 ^ 15 :=
    le_trans (mul_le_mul hPhi hPhi hP0 (by norm_num)) (by norm_num)
  have hL20 : (0 : ℝ) ≤ Real.log 2 * Real.log 2 := by positivity
  have hL2lo : (480453013776506 / 10 ^ 15 : ℝ) ≤ Real.log 2 * Real.log 2 :=
    le_trans (by norm_num) (mul_le_mul hLlo hLlo (by norm_num) hL0)
  have hL2hi : Real.log 2 * Real.log 2 ≤ 480453014053767 / 10 ^ 15 :=
    le_trans (mul_le_mul hLhi hLhi hL0 (by norm_num)) (by norm_num)
  have hL4lo : (230835098446927 / 10 ^ 15 : ℝ) ≤
      (Real.log 2 * Real.log 2) * (Real.log 2 * Real.log 2) :=
    le_trans (by norm_num) (mul_le_mul hL2lo hL2lo (by norm_num) hL20)
  have hL4hi : (Real.log 2 * Real.log 2) * (Real.log 2 * Real.log 2) ≤
      230835098713350 / 10 ^ 15 :=
    le_trans (mul_le_mul hL2hi hL2hi hL20 (by norm_num)) (by norm_num)
  have hPL2lo : (4741881179285249 / 10 ^ 15 : ℝ) ≤ Real.pi ^ 2 * (Real.log 2 * Real.log 2) :=
    le_trans (by norm_num) (mul_le_mul hPlo hL2lo (by norm_num) hP0)
  have hPL2hi : Real.pi ^ 2 * (Real.log 2 * Real.log 2) ≤ 4741881182021709 / 10 ^ 15 :=
    le_trans (mul_le_mul hPhi hL2hi hL20 (by norm_num)) (by norm_num)
  obtain ⟨hZ3lo, hZ3hi⟩ := aperyConstant_bracket_tight
  have hZ30 : (0 : ℝ) ≤ aperyConstant := le_trans (by norm_num) hZ3lo
  have hPZ3lo : (11863826096265735 / 10 ^ 15 : ℝ) ≤ Real.pi ^ 2 * aperyConstant :=
    le_trans (by norm_num) (mul_le_mul hPlo hZ3lo (by norm_num) hP0)
  have hPZ3hi : Real.pi ^ 2 * aperyConstant ≤ 11863826104177219 / 10 ^ 15 :=
    le_trans (mul_le_mul hPhi hZ3hi hZ30 (by norm_num)) (by norm_num)
  obtain ⟨hZ5lo, hZ5hi⟩ := zetaFive_bracket
  obtain ⟨hA4lo, hA4hi⟩ := polylogFourHalf_bracket
  unfold laportaRemiddi
  constructor
  · linarith
  · linarith

theorem qedThreeLoopCoeff_matches_closed_form_sharp :
    |laportaRemiddi - (eg2_w6_qedThreeLoopCoeff : ℝ)| < 6 / 10 ^ 8 := by
  obtain ⟨h1, h2⟩ := laportaRemiddi_bracket
  have hq : (eg2_w6_qedThreeLoopCoeff : ℝ) = 1181241456 / 10 ^ 9 := by
    simp only [eg2_w6_qedThreeLoopCoeff]
    push_cast
    ring
  rw [hq, abs_lt]
  constructor <;> linarith

theorem qedThreeLoopCoeff_matches_closed_form :
    |laportaRemiddi - (eg2_w6_qedThreeLoopCoeff : ℝ)| < 3 / 10 ^ 7 := by
  have := qedThreeLoopCoeff_matches_closed_form_sharp
  have h : (6 / 10 ^ 8 : ℝ) < 3 / 10 ^ 7 := by norm_num
  linarith

theorem alpha_over_pi_bracket :
    (2322819464195320 / 10 ^ 18 : ℝ) < alphaCODATA2022 / Real.pi ∧
      alphaCODATA2022 / Real.pi < 2322819464195340 / 10 ^ 18 := by
  have hα : alphaCODATA2022 = 10 ^ 9 / 137035999177 := by
    unfold alphaCODATA2022
    simp only [alpha_inverse_codata2022]
    push_cast
    norm_num
  have hπlo : (3141592653589793 / 10 ^ 15 : ℝ) < Real.pi := by
    have := Real.pi_gt_d20
    norm_num at this ⊢
    linarith
  have hπhi : Real.pi < 3141592653589794 / 10 ^ 15 := by
    have := Real.pi_lt_d20
    norm_num at this ⊢
    linarith
  rw [hα]
  constructor
  · rw [lt_div_iff₀ Real.pi_pos]
    linarith
  · rw [div_lt_iff₀ Real.pi_pos]
    linarith

theorem three_loop_qed_residual_from_closed_form_bracket :
    (-52 / 10 ^ 12 : ℝ) <
        (electron_ae_measured.value : ℝ) -
          (alphaCODATA2022 / (2 * Real.pi)
            + petermannSommerfield * (alphaCODATA2022 / Real.pi) ^ 2
            + laportaRemiddi * (alphaCODATA2022 / Real.pi) ^ 3) ∧
    (electron_ae_measured.value : ℝ) -
          (alphaCODATA2022 / (2 * Real.pi)
            + petermannSommerfield * (alphaCODATA2022 / Real.pi) ^ 2
            + laportaRemiddi * (alphaCODATA2022 / Real.pi) ^ 3)
        < -49 / 10 ^ 12 := by
  have hval : (electron_ae_measured.value : ℝ) = 115965218059 / 100000000000000 := by
    simp [electron_ae_measured]
  have ha1 : alphaCODATA2022 / (2 * Real.pi) = alphaCODATA2022 / Real.pi / 2 := by ring
  obtain ⟨hxlo, hxhi⟩ := alpha_over_pi_bracket
  obtain ⟨hAlo, hAhi⟩ := petermannSommerfield_bracket
  obtain ⟨hBlo, hBhi⟩ := laportaRemiddi_bracket
  rw [ha1, hval]
  set x := alphaCODATA2022 / Real.pi with hx
  have hx0 : 0 < x := lt_trans (by norm_num) hxlo
  have hx2pos : 0 < x ^ 2 := by positivity
  have hx3pos : 0 < x ^ 3 := by positivity
  have hx2lo : (2322819464195320 / 10 ^ 18 : ℝ) ^ 2 < x ^ 2 :=
    pow_lt_pow_left₀ hxlo (by norm_num) (by norm_num)
  have hx2hi : x ^ 2 < (2322819464195340 / 10 ^ 18 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hxhi hx0.le (by norm_num)
  have hx3lo : (2322819464195320 / 10 ^ 18 : ℝ) ^ 3 < x ^ 3 :=
    pow_lt_pow_left₀ hxlo (by norm_num) (by norm_num)
  have hx3hi : x ^ 3 < (2322819464195340 / 10 ^ 18 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ hxhi hx0.le (by norm_num)
  have hA2lo : (-32847900 / 10 ^ 8 : ℝ) * (2322819464195340 / 10 ^ 18) ^ 2 <
      petermannSommerfield * x ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hAlo) hx2pos,
      mul_pos (by norm_num : (0 : ℝ) < 32847900 / 10 ^ 8) (sub_pos.mpr hx2hi)]
  have hA2hi : petermannSommerfield * x ^ 2 <
      (-32847895 / 10 ^ 8 : ℝ) * (2322819464195320 / 10 ^ 18) ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hAhi) hx2pos,
      mul_pos (by norm_num : (0 : ℝ) < 32847895 / 10 ^ 8) (sub_pos.mpr hx2lo)]
  have hB3lo : (118124140 / 10 ^ 8 : ℝ) * (2322819464195320 / 10 ^ 18) ^ 3 <
      laportaRemiddi * x ^ 3 :=
    mul_lt_mul'' hBlo hx3lo (by norm_num) (by positivity)
  have hB3hi : laportaRemiddi * x ^ 3 <
      (118124150 / 10 ^ 8 : ℝ) * (2322819464195340 / 10 ^ 18) ^ 3 :=
    mul_lt_mul'' hBhi hx3hi (by linarith) hx3pos.le
  constructor <;> linarith

theorem threeLoopSum_closed_form_near_literal_sum :
    |(alphaCODATA2022 / (2 * Real.pi)
        + petermannSommerfield * (alphaCODATA2022 / Real.pi) ^ 2
        + laportaRemiddi * (alphaCODATA2022 / Real.pi) ^ 3) - eg2_w6_threeLoopSum| <
      6 / 10 ^ 13 := by
  obtain ⟨hxlo, hxhi⟩ := alpha_over_pi_bracket
  have h2 := qedTwoLoopCoeff_matches_closed_form_sharp
  have h3 := qedThreeLoopCoeff_matches_closed_form_sharp
  rw [abs_lt] at h2 h3
  unfold eg2_w6_threeLoopSum
  set x := alphaCODATA2022 / Real.pi with hx
  have hx0 : 0 < x := lt_trans (by norm_num) hxlo
  have hx2pos : 0 < x ^ 2 := by positivity
  have hx3pos : 0 < x ^ 3 := by positivity
  have hx2hi : x ^ 2 < 6 / 10 ^ 6 :=
    lt_trans (pow_lt_pow_left₀ hxhi hx0.le (by norm_num)) (by norm_num)
  have hx3hi : x ^ 3 < 13 / 10 ^ 9 :=
    lt_trans (pow_lt_pow_left₀ hxhi hx0.le (by norm_num)) (by norm_num)
  have hd : alphaCODATA2022 / (2 * Real.pi) + petermannSommerfield * x ^ 2
        + laportaRemiddi * x ^ 3 -
      (alphaCODATA2022 / (2 * Real.pi) + (qedTwoLoopCoeff : ℝ) * x ^ 2
        + (eg2_w6_qedThreeLoopCoeff : ℝ) * x ^ 3) =
      (petermannSommerfield - (qedTwoLoopCoeff : ℝ)) * x ^ 2 +
        (laportaRemiddi - (eg2_w6_qedThreeLoopCoeff : ℝ)) * x ^ 3 := by ring
  rw [hd, abs_lt]
  have e2hi : (petermannSommerfield - (qedTwoLoopCoeff : ℝ)) * x ^ 2 < 1 / 10 ^ 7 * (6 / 10 ^ 6) := by
    nlinarith
  have e2lo : -(1 / 10 ^ 7) * (6 / 10 ^ 6) < (petermannSommerfield - (qedTwoLoopCoeff : ℝ)) * x ^ 2 := by
    nlinarith
  have e3hi : (laportaRemiddi - (eg2_w6_qedThreeLoopCoeff : ℝ)) * x ^ 3 < 6 / 10 ^ 8 * (13 / 10 ^ 9) := by
    nlinarith
  have e3lo : -(6 / 10 ^ 8) * (13 / 10 ^ 9) < (laportaRemiddi - (eg2_w6_qedThreeLoopCoeff : ℝ)) * x ^ 3 := by
    nlinarith
  constructor <;> nlinarith

theorem closed_form_without_zetaFive_misses :
    (9 : ℝ) < |(28259 / 5184 + 17101 / 810 * Real.pi ^ 2 - 298 / 9 * Real.pi ^ 2 * Real.log 2
        + 139 / 18 * aperyConstant - 239 / 2160 * Real.pi ^ 4
        + 83 / 72 * Real.pi ^ 2 * aperyConstant
        + 100 / 3 * (polylogFourHalf + Real.log 2 ^ 4 / 24 - Real.pi ^ 2 * Real.log 2 ^ 2 / 24)) -
        (eg2_w6_qedThreeLoopCoeff : ℝ)| := by
  have hdef : (28259 / 5184 + 17101 / 810 * Real.pi ^ 2 - 298 / 9 * Real.pi ^ 2 * Real.log 2
        + 139 / 18 * aperyConstant - 239 / 2160 * Real.pi ^ 4
        + 83 / 72 * Real.pi ^ 2 * aperyConstant
        + 100 / 3 * (polylogFourHalf + Real.log 2 ^ 4 / 24 - Real.pi ^ 2 * Real.log 2 ^ 2 / 24)) =
      laportaRemiddi + 215 / 24 * zetaFive := by
    unfold laportaRemiddi
    ring
  have hA := qedThreeLoopCoeff_matches_closed_form_sharp
  rw [abs_lt] at hA
  obtain ⟨hz, -⟩ := zetaFive_bracket
  rw [hdef, lt_abs]
  left
  linarith [hA.1, hA.2]

theorem closed_form_without_polylog_misses :
    (17 : ℝ) < |(28259 / 5184 + 17101 / 810 * Real.pi ^ 2 - 298 / 9 * Real.pi ^ 2 * Real.log 2
        + 139 / 18 * aperyConstant - 239 / 2160 * Real.pi ^ 4
        + 83 / 72 * Real.pi ^ 2 * aperyConstant - 215 / 24 * zetaFive
        + 100 / 3 * (Real.log 2 ^ 4 / 24 - Real.pi ^ 2 * Real.log 2 ^ 2 / 24)) -
        (eg2_w6_qedThreeLoopCoeff : ℝ)| := by
  have hdef : (28259 / 5184 + 17101 / 810 * Real.pi ^ 2 - 298 / 9 * Real.pi ^ 2 * Real.log 2
        + 139 / 18 * aperyConstant - 239 / 2160 * Real.pi ^ 4
        + 83 / 72 * Real.pi ^ 2 * aperyConstant - 215 / 24 * zetaFive
        + 100 / 3 * (Real.log 2 ^ 4 / 24 - Real.pi ^ 2 * Real.log 2 ^ 2 / 24)) =
      laportaRemiddi - 100 / 3 * polylogFourHalf := by
    unfold laportaRemiddi
    ring
  have hA := qedThreeLoopCoeff_matches_closed_form_sharp
  rw [abs_lt] at hA
  obtain ⟨ha, -⟩ := polylogFourHalf_bracket
  rw [hdef, lt_abs]
  right
  linarith [hA.1, hA.2]

theorem closed_form_with_partial_zetaFive_misses :
    (1 / 10 ^ 4 : ℝ) < |(28259 / 5184 + 17101 / 810 * Real.pi ^ 2 - 298 / 9 * Real.pi ^ 2 * Real.log 2
        + 139 / 18 * aperyConstant - 239 / 2160 * Real.pi ^ 4
        + 83 / 72 * Real.pi ^ 2 * aperyConstant
        - 215 / 24 * ∑ n ∈ Finset.range 10, 1 / ((n : ℝ) + 1) ^ 5
        + 100 / 3 * (polylogFourHalf + Real.log 2 ^ 4 / 24 - Real.pi ^ 2 * Real.log 2 ^ 2 / 24)) -
        (eg2_w6_qedThreeLoopCoeff : ℝ)| := by
  have hdef : (28259 / 5184 + 17101 / 810 * Real.pi ^ 2 - 298 / 9 * Real.pi ^ 2 * Real.log 2
        + 139 / 18 * aperyConstant - 239 / 2160 * Real.pi ^ 4
        + 83 / 72 * Real.pi ^ 2 * aperyConstant
        - 215 / 24 * ∑ n ∈ Finset.range 10, 1 / ((n : ℝ) + 1) ^ 5
        + 100 / 3 * (polylogFourHalf + Real.log 2 ^ 4 / 24 - Real.pi ^ 2 * Real.log 2 ^ 2 / 24)) =
      laportaRemiddi + 215 / 24 * (zetaFive - ∑ n ∈ Finset.range 10, 1 / ((n : ℝ) + 1) ^ 5) := by
    unfold laportaRemiddi
    ring
  have hA := qedThreeLoopCoeff_matches_closed_form_sharp
  rw [abs_lt] at hA
  obtain ⟨hz, -⟩ := zetaFive_bracket_exact
  rw [hdef, zetaFive_partial_ten, lt_abs]
  left
  linarith [hA.1, hA.2]

theorem apery_upper_step_twenty_fails_at_nineteen :
    ¬ (1 / ((19 : ℝ) + 1) ^ 3 ≤
      1 / (2 * (19 : ℝ) ^ 2 + 2 * 19 + 1763 / 1764) -
        1 / (2 * (20 : ℝ) ^ 2 + 2 * 20 + 1763 / 1764)) := by
  norm_num

theorem zetaFive_upper_step_fails_at_zero :
    ¬ (1 / ((0 : ℝ) + 1) ^ 5 ≤
      9 / (36 * ((0 : ℝ) ^ 2 + 0) ^ 2 + 48 * ((0 : ℝ) ^ 2 + 0) - 2) -
        9 / (36 * ((1 : ℝ) ^ 2 + 1) ^ 2 + 48 * ((1 : ℝ) ^ 2 + 1) - 2)) := by
  norm_num

theorem zetaFive_lower_step_fails_at_two :
    ¬ (9 / (36 * ((2 : ℝ) ^ 2 + 2) ^ 2 + 48 * ((2 : ℝ) ^ 2 + 2) + 1) -
        9 / (36 * ((3 : ℝ) ^ 2 + 3) ^ 2 + 48 * ((3 : ℝ) ^ 2 + 3) + 1) ≤
      1 / ((2 : ℝ) + 1) ^ 5) := by
  norm_num

example : (10369 / 10000 : ℝ) < zetaFive ∧ zetaFive < 1037 / 1000 ∧ zetaFive < aperyConstant := by
  obtain ⟨h1, h2⟩ := zetaFive_bracket
  obtain ⟨h3, -⟩ := aperyConstant_bracket_tight
  refine ⟨by linarith, by linarith, by linarith⟩

example : (10369277550164 / 10 ^ 13 : ℝ) ≤ (riemannZeta 5).re := by
  rw [riemannZeta_five_eq_zetaFive, Complex.ofReal_re]
  exact zetaFive_bracket.1

example : (1 / 2 : ℝ) < polylogFourHalf ∧ polylogFourHalf < 52 / 100 := by
  obtain ⟨h1, h2⟩ := polylogFourHalf_bracket
  constructor <;> linarith

example : 1 < laportaRemiddi ∧ laportaRemiddi < 6 / 5 := by
  obtain ⟨h1, h2⟩ := laportaRemiddi_bracket
  constructor <;> linarith

example : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) ≤
    ∑ n ∈ Finset.range 1, (1 / 2 : ℝ) ^ (n + 1) + ((1 / 2 : ℝ) ^ 1 - if 1 = 0 then 5 else 0) := by
  refine tsum_le_sum_range_add_of_telescoping_from
    (u := fun n : ℕ => (1 / 2 : ℝ) ^ n - if n = 0 then 5 else 0)
    (fun n => by positivity) 1 (fun n hn => ?_) (fun n hn => ?_)
  · have hn0 : n ≠ 0 := by omega
    simp only [hn0, ↓reduceIte, sub_zero]
    positivity
  · have hn0 : n ≠ 0 := by omega
    simp only [hn0, Nat.add_one_ne_zero n, ↓reduceIte, sub_zero]
    rw [pow_succ]
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]

assert_pure_kernel tsum_le_sum_range_add_of_telescoping_from
assert_pure_kernel apery_upper_step_twenty
assert_pure_kernel apery_partial_twenty
assert_pure_kernel aperyConstant_bracket_twenty
assert_pure_kernel aperyConstant_bracket_tight
assert_pure_kernel zetaFive_summable
assert_pure_kernel riemannZeta_five_eq_zetaFive
assert_pure_kernel zetaFive_upper_step
assert_pure_kernel zetaFive_lower_step
assert_pure_kernel zetaFive_lower_tendsto
assert_pure_kernel zetaFive_partial_ten
assert_pure_kernel zetaFive_bracket_exact
assert_pure_kernel zetaFive_bracket
assert_pure_kernel polylogFourHalf_summable
assert_pure_kernel polylogFourHalf_upper_step
assert_pure_kernel polylogFourHalf_partial_sixteen
assert_pure_kernel polylogFourHalf_bracket_exact
assert_pure_kernel polylogFourHalf_bracket
assert_pure_kernel laportaRemiddi_eq_riemannZeta_form
assert_pure_kernel laportaRemiddi_bracket
assert_pure_kernel qedThreeLoopCoeff_matches_closed_form_sharp
assert_pure_kernel qedThreeLoopCoeff_matches_closed_form
assert_pure_kernel alpha_over_pi_bracket
assert_pure_kernel three_loop_qed_residual_from_closed_form_bracket
assert_pure_kernel threeLoopSum_closed_form_near_literal_sum
assert_pure_kernel closed_form_without_zetaFive_misses
assert_pure_kernel closed_form_without_polylog_misses
assert_pure_kernel closed_form_with_partial_zetaFive_misses
assert_pure_kernel apery_upper_step_twenty_fails_at_nineteen
assert_pure_kernel zetaFive_upper_step_fails_at_zero
assert_pure_kernel zetaFive_lower_step_fails_at_two

end PhysProof.QEDThreeLoop
