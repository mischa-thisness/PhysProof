import PhysProof.Physics.QFT.Constructive.RectangleExpectation
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! The Wilson observable is not almost-everywhere zero — road-003 U4b sub-unit (ii), the non-degeneracy half — the VALUE of g′(β) positive. -/

namespace PhysProof
namespace LatticeRectangle

open MeasureTheory Matrix WilsonConfiguration WilsonGibbs

instance suHaar_isOpenPosMeasure (N : ℕ) : (suHaar N).IsOpenPosMeasure := by
  unfold suHaar
  infer_instance

variable {N : ℕ} {E : Type*}

@[simp] theorem edgeFactor_one (eb : E × Bool) :
    edgeFactor (1 : ConfigSpace N E) eb = 1 := by
  unfold edgeFactor
  by_cases h : eb.2 <;> simp [h]

@[simp] theorem loopHolonomy_one (l : List (E × Bool)) :
    loopHolonomy (1 : ConfigSpace N E) l = 1 := by
  induction l with
  | nil => rfl
  | cons eb t ih => rw [loopHolonomy_cons, edgeFactor_one, ih, one_mul]

theorem loopObservable_one (hN : 0 < N) (l : List (E × Bool)) :
    loopObservable (N := N) l (1 : ConfigSpace N E) = 1 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [loopObservable, Matrix.trace_one]
  field_simp

theorem integral_pos_of_continuous_nonneg {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (h : X → ℝ) (hc : Continuous h) (hnn : 0 ≤ h)
    (hi : Integrable h μ) (x₀ : X) (hx : 0 < h x₀) : 0 < ∫ x, h x ∂μ := by
  rw [integral_pos_iff_support_of_nonneg hnn hi]
  have hopen : IsOpen {x | 0 < h x} := isOpen_lt continuous_const hc
  have hsub : {x | 0 < h x} ⊆ Function.support h := fun x hx' => ne_of_gt hx'
  exact lt_of_lt_of_le (hopen.measure_pos μ ⟨x₀, hx⟩) (measure_mono hsub)

theorem integral_sq_exp_loopObservable_pos [Fintype E] (hN : 0 < N)
    (l : List (E × Bool)) (β : ℝ) :
    0 < ∫ U, (loopObservable (N := N) l U) ^ 2 *
          Real.exp (β * loopObservable (N := N) l U) ∂(configMeasure N E) := by
  set h : ConfigSpace N E → ℝ :=
    fun U => (loopObservable (N := N) l U) ^ 2 *
      Real.exp (β * loopObservable (N := N) l U) with hh
  have hcont : Continuous h := by
    have hf := continuous_loopObservable (N := N) (E := E) l
    exact (hf.pow 2).mul (Real.continuous_exp.comp (continuous_const.mul hf))
  have hnn : 0 ≤ h := fun U => by
    exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hint : Integrable h (configMeasure N E) := by
    obtain ⟨M, _, hM⟩ := exists_abs_le h hcont
    exact Integrable.mono' (integrable_const M) hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun U => by
        rw [Real.norm_eq_abs]; exact hM U)
  have hx : 0 < h (1 : ConfigSpace N E) := by
    rw [hh]
    simp only [loopObservable_one hN l, one_pow, one_mul, mul_one]
    exact Real.exp_pos _
  exact integral_pos_of_continuous_nonneg _ h hcont hnn hint 1 hx

end LatticeRectangle
end PhysProof

namespace PhysProof.LatticeRectangle
assert_no_sorry loopHolonomy_one
assert_no_sorry loopObservable_one
assert_no_sorry integral_pos_of_continuous_nonneg
assert_no_sorry integral_sq_exp_loopObservable_pos
end PhysProof.LatticeRectangle

namespace PhysProof.LatticeRectangle
assert_pure_kernel loopObservable_one
assert_pure_kernel integral_sq_exp_loopObservable_pos
end PhysProof.LatticeRectangle
