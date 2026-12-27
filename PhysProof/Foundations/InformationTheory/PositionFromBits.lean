import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PhysProof.Util.AssertPureKernel

/-! Position from Finitely Many States — A classical record with M states fixes a uniform position on a length L no better than L²/(12 M²) in mean square, attained by M equal cells. Quantum records not covered; no physics enters. -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace PhysProof.InformationTheory.PositionFromBits

def meanSquareError {S : Type*} (L : ℝ) (record : ℝ → S) (estimate : S → ℝ) : ℝ :=
  (∫ x in Icc 0 L, (x - estimate (record x)) ^ 2) / L

theorem integral_window (c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∫ x in Icc (c - r) (c + r), ((x - c) ^ 2 - r ^ 2) = -(4 / 3 * r ^ 3) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  rw [intervalIntegral.integral_comp_sub_right (fun x => x ^ 2 - r ^ 2) c]
  rw [intervalIntegral.integral_sub (by simp) (by simp)]
  simp only [integral_pow, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem meanSquareError_ge {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {L : ℝ} (hL : 0 < L) (record : ℝ → S)
    (hrecord : Measurable record) (estimate : S → ℝ) :
    L ^ 2 ≤ 12 * (Fintype.card S : ℝ) ^ 2 * meanSquareError L record estimate := by
  classical
  have hne : Nonempty S := ⟨record 0⟩
  have hM : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  set M : ℝ := (Fintype.card S : ℝ) with hMdef
  set r : ℝ := L / (2 * M) with hr
  have hr0 : 0 < r := by positivity
  let w : S → ℝ → ℝ := fun s =>
    (Icc (estimate s - r) (estimate s + r)).indicator fun x => (x - estimate s) ^ 2 - r ^ 2
  have hw0 : ∀ s x, w s x ≤ 0 := by
    intro s x
    by_cases hx : x ∈ Icc (estimate s - r) (estimate s + r)
    · simp only [w, indicator_of_mem hx]
      nlinarith [hx.1, hx.2]
    · simp only [w, indicator_of_notMem hx, le_refl]
  have hwle : ∀ s x, w s x ≤ (x - estimate s) ^ 2 - r ^ 2 := by
    intro s x
    by_cases hx : x ∈ Icc (estimate s - r) (estimate s + r)
    · simp only [w, indicator_of_mem hx, le_refl]
    · simp only [w, indicator_of_notMem hx]
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hx | hx <;> nlinarith
  have hwi : ∀ s, Integrable (w s) := fun s =>
    (integrable_indicator_iff measurableSet_Icc).mpr
      (Continuous.integrableOn_Icc (by fun_prop))
  have hwint : ∀ s, ∫ x, w s x = -(4 / 3 * r ^ 3) := fun s => by
    rw [integral_indicator measurableSet_Icc, integral_window _ hr0.le]
  have hpoint : ∀ x, r ^ 2 + ∑ s, w s x ≤ (x - estimate (record x)) ^ 2 := by
    intro x
    have h1 : ∑ s, w s x ≤ w (record x) x := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (record x))]
      linarith [Finset.sum_nonpos fun s (_ : s ∈ Finset.univ.erase (record x)) => hw0 s x]
    linarith [hwle (record x) x]
  have hmeas : Measurable fun x => (x - estimate (record x)) ^ 2 :=
    (measurable_id.sub ((measurable_of_finite estimate).comp hrecord)).pow_const 2
  obtain ⟨C, hC⟩ : ∃ C, ∀ s, |estimate s| ≤ C :=
    ⟨∑ s, |estimate s|, fun s =>
      Finset.single_le_sum (f := fun s => |estimate s|) (fun _ _ => abs_nonneg _) (Finset.mem_univ s)⟩
  have hint : IntegrableOn (fun x => (x - estimate (record x)) ^ 2) (Icc 0 L) := by
    refine Measure.integrableOn_of_bounded (M := (L + C) ^ 2) (by simp) hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun x hx => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq_le_sq]
    have h1 := hC (record x)
    have h2 := abs_sub x (estimate (record x))
    rw [abs_of_nonneg hx.1] at h2
    have hC0 : 0 ≤ C := (abs_nonneg _).trans h1
    rw [abs_of_nonneg (by linarith : 0 ≤ L + C)]
    linarith [hx.2]
  have hsumi : Integrable (fun x => ∑ s, w s x) := integrable_finsetSum _ fun s _ => hwi s
  have hlow : r ^ 2 * L - M * (4 / 3 * r ^ 3) ≤ ∫ x in Icc 0 L, (r ^ 2 + ∑ s, w s x) := by
    rw [integral_add (by simp) hsumi.integrableOn, integral_finsetSum _ fun s _ => (hwi s).integrableOn]
    have h1 : ∀ s, -(4 / 3 * r ^ 3) ≤ ∫ x in Icc 0 L, w s x := by
      intro s
      rw [← hwint s, ← integral_add_compl measurableSet_Icc (hwi s) (s := Icc 0 L)]
      linarith [setIntegral_nonpos (μ := volume) (s := (Icc 0 L)ᶜ) measurableSet_Icc.compl
        fun x _ => hw0 s x]
    have h2 := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => h1 s
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hMdef] at h2
    have h3 : ∫ _ in Icc 0 L, r ^ 2 = r ^ 2 * L := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le hL.le, smul_eq_mul]
      ring
    rw [h3]
    linarith
  have hmono : ∫ x in Icc 0 L, (r ^ 2 + ∑ s, w s x) ≤
      ∫ x in Icc 0 L, (x - estimate (record x)) ^ 2 :=
    setIntegral_mono ((integrable_const (μ := volume.restrict (Icc 0 L)) _).add hsumi.integrableOn) hint hpoint
  suffices h : L ^ 2 / (12 * M ^ 2) ≤ meanSquareError L record estimate by
    rwa [div_le_iff₀' (by positivity)] at h
  rw [meanSquareError, le_div_iff₀ hL]
  refine le_trans (le_of_eq ?_) (hlow.trans hmono)
  rw [hr]
  field_simp
  ring

def equalCells (M : ℕ) [NeZero M] (L : ℝ) (x : ℝ) : Fin M := Fin.ofNat M ⌊x * M / L⌋₊

def midpoint (M : ℕ) (L : ℝ) (k : Fin M) : ℝ := (k.val + 1 / 2) * (L / M)

theorem measurable_equalCells (M : ℕ) [NeZero M] (L : ℝ) : Measurable (equalCells M L) :=
  (measurable_of_countable (Fin.ofNat M)).comp
    (Nat.measurable_floor.comp ((measurable_id.mul_const _).div_const _))

theorem equalCells_attains (M : ℕ) [NeZero M] {L : ℝ} (hL : 0 < L) :
    meanSquareError L (equalCells M L) (midpoint M L) = L ^ 2 / (12 * (M : ℝ) ^ 2) := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  set a : ℕ → ℝ := fun k => k * (L / M) with ha
  have hstep : ∀ k, a k ≤ a (k + 1) := fun k => by
    simp only [ha]; push_cast; nlinarith [div_pos hL hM]
  have hcell : ∀ k < M, EqOn (fun x => (x - midpoint M L (equalCells M L x)) ^ 2)
      (fun x => (x - (k + 1 / 2) * (L / M)) ^ 2) (Ioo (a k) (a (k + 1))) := by
    intro k hk x hx
    have h1 : (k : ℝ) ≤ x * M / L := by
      rw [le_div_iff₀ hL]
      have := hx.1.le
      simp only [ha] at this
      calc (k : ℝ) * L = k * (L / M) * M := by field_simp
        _ ≤ x * M := mul_le_mul_of_nonneg_right this hM.le
    have h2 : x * M / L < (k + 1 : ℕ) := by
      rw [div_lt_iff₀ hL]
      have := hx.2
      simp only [ha] at this
      calc x * M < ((k + 1 : ℕ) : ℝ) * (L / M) * M := mul_lt_mul_of_pos_right this hM
        _ = ((k + 1 : ℕ) : ℝ) * L := by field_simp
    have hfl : ⌊x * M / L⌋₊ = k := by
      rw [Nat.floor_eq_iff ((Nat.cast_nonneg k).trans h1)]
      exact ⟨h1, by exact_mod_cast h2⟩
    have hval : (equalCells M L x).val = k := by
      simp [equalCells, hfl, Nat.mod_eq_of_lt hk]
    simp only [midpoint, hval]
  have hcont : ∀ k : ℕ, Continuous fun x : ℝ => (x - (k + 1 / 2) * (L / M)) ^ 2 := fun k => by
    fun_prop
  have hae : ∀ k < M, ∀ᵐ x, x ∈ uIoc (a k) (a (k + 1)) →
      (x - (k + 1 / 2) * (L / M)) ^ 2 = (x - midpoint M L (equalCells M L x)) ^ 2 := by
    intro k hk
    have hne : ∀ᵐ x : ℝ, x ≠ a (k + 1) := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with x hx hmem
    rw [uIoc_of_le (hstep k)] at hmem
    exact (hcell k hk ⟨hmem.1, lt_of_le_of_ne hmem.2 hx⟩).symm
  have hint : ∀ k < M, IntervalIntegrable (fun x => (x - midpoint M L (equalCells M L x)) ^ 2)
      volume (a k) (a (k + 1)) := fun k hk =>
    ((hcont k).intervalIntegrable _ _).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (hae k hk))
  have hval : ∀ k < M, ∫ x in a k..a (k + 1), (x - midpoint M L (equalCells M L x)) ^ 2 =
      (L / M) ^ 3 / 12 := by
    intro k hk
    rw [← intervalIntegral.integral_congr_ae (hae k hk),
      intervalIntegral.integral_comp_sub_right (fun x => x ^ 2)]
    simp only [integral_pow, ha]
    push_cast
    ring
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (n := M) hint
  have ha0 : a 0 = 0 := by simp [ha]
  have haM : a M = L := by simp only [ha]; field_simp
  rw [ha0, haM, Finset.sum_congr rfl fun k hk => hval k (Finset.mem_range.mp hk)] at hsum
  rw [meanSquareError, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL.le, ← hsum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

assert_pure_kernel meanSquareError_ge
assert_pure_kernel equalCells_attains

end PhysProof.InformationTheory.PositionFromBits
