import PhysProof.Analysis.UnboundedOperator.SpectralMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Util.AssertNoSorry

/-! PVM Measure Integration Bridge — Bridge lemmas linking scalarPVMMeasure with Mathlib's lintegral; base cases for indicator and simple-function integration. -/

noncomputable section

namespace PhysProof
namespace ProjectionValuedMeasure

open MeasureTheory Set Function
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem lintegral_indicator_scalarPVMMeasure
    (E : ProjectionValuedMeasure H) (x : H) (a b : ℝ) :
    lintegral (scalarPVMMeasure E x)
      (fun t => Set.indicator (Set.Ico a b) (fun _ => (1 : ℝ≥0∞)) t) =
      scalarPVMMeasure E x (Set.Ico a b) := by
  have hIco : MeasurableSet (Set.Ico a b) := measurableSet_Ico
  have hone : (fun _ : ℝ => (1 : ℝ≥0∞)) = (1 : ℝ → ℝ≥0∞) := by
    funext _; rfl
  change (∫⁻ t, (Set.Ico a b).indicator (fun _ => (1 : ℝ≥0∞)) t
    ∂(scalarPVMMeasure E x)) = _
  rw [hone]
  exact lintegral_indicator_one hIco

theorem lintegral_simpleFun_scalarPVMMeasure
    (E : ProjectionValuedMeasure H) (x : H) (n : ℕ)
    (a : ℕ → ℝ) (c : ℕ → ℝ≥0∞) (_h_mono : Monotone a) :
    (∫⁻ t, (Finset.range n).sum (fun k =>
      c k * Set.indicator (Set.Ico (a k) (a (k+1))) (fun _ => (1 : ℝ≥0∞)) t)
      ∂(scalarPVMMeasure E x)) =
    (Finset.range n).sum (fun k => c k * scalarPVMMeasure E x (Set.Ico (a k) (a (k+1)))) := by
  have hmeas : ∀ k ∈ Finset.range n,
      Measurable (fun t => c k * Set.indicator (Set.Ico (a k) (a (k+1)))
        (fun _ => (1 : ℝ≥0∞)) t) := by
    intro k _
    refine Measurable.const_mul ?_ (c k)
    exact (measurable_indicator_const_iff (1 : ℝ≥0∞)).mpr measurableSet_Ico
  rw [lintegral_finsetSum (Finset.range n) hmeas]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hind_meas : Measurable fun t =>
      Set.indicator (Set.Ico (a k) (a (k+1))) (fun _ => (1 : ℝ≥0∞)) t :=
    (measurable_indicator_const_iff (1 : ℝ≥0∞)).mpr measurableSet_Ico
  rw [lintegral_const_mul (c k) hind_meas]
  rw [lintegral_indicator_scalarPVMMeasure E x (a k) (a (k+1))]

example (E : ProjectionValuedMeasure H) (x : H)
    (a : ℕ → ℝ) (c : ℕ → ℝ≥0∞) (h_mono : Monotone a) :
    (∫⁻ t, (Finset.range 0).sum (fun k =>
      c k * Set.indicator (Set.Ico (a k) (a (k+1))) (fun _ => (1 : ℝ≥0∞)) t)
      ∂(scalarPVMMeasure E x)) = 0 := by
  rw [lintegral_simpleFun_scalarPVMMeasure E x 0 a c h_mono]
  simp

noncomputable def dyadicLeft (n : ℕ) (k : ℕ) : ℝ :=
  ((-(n : ℤ) * 2^n + (k : ℤ) : ℤ) : ℝ) / (2 : ℝ)^n

lemma dyadicLeft_succ (n k : ℕ) :
    dyadicLeft n (k + 1) =
      (((-(n : ℤ) * 2^n + (k : ℤ)) + 1 : ℤ) : ℝ) / (2 : ℝ)^n := by
  unfold dyadicLeft
  congr 1
  push_cast
  ring

lemma dyadicLeft_mono (n : ℕ) : Monotone (dyadicLeft n) := by
  intro i j hij
  unfold dyadicLeft
  have h2n : (0 : ℝ) < (2 : ℝ)^n := pow_pos two_pos n
  rw [div_le_div_iff_of_pos_right h2n]
  have : ((-(n : ℤ) * 2^n + (i : ℤ) : ℤ) : ℝ) ≤ ((-(n : ℤ) * 2^n + (j : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast by omega
  exact this

noncomputable def stepFunTrunc (f : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ≥0∞ :=
  (Finset.range (2 * n * 2^n)).sum (fun k =>
    ENNReal.ofReal (f (dyadicLeft n k)) *
      Set.indicator (Set.Ico (dyadicLeft n k) (dyadicLeft n (k+1)))
        (fun _ => (1 : ℝ≥0∞)) t)

theorem lintegral_stepFun_eq_sum_scalarPVM
    (E : ProjectionValuedMeasure H) (y : H) (f : ℝ → ℝ) (n : ℕ) :
    (∫⁻ t, stepFunTrunc f n t ∂(scalarPVMMeasure E y)) =
    (Finset.range (2 * n * 2^n)).sum (fun k =>
      ENNReal.ofReal (f (dyadicLeft n k)) *
        scalarPVMMeasure E y (Set.Ico (dyadicLeft n k) (dyadicLeft n (k+1)))) := by
  unfold stepFunTrunc
  exact lintegral_simpleFun_scalarPVMMeasure E y (2 * n * 2^n)
    (dyadicLeft n) (fun k => ENNReal.ofReal (f (dyadicLeft n k))) (dyadicLeft_mono n)

end ProjectionValuedMeasure
end PhysProof
