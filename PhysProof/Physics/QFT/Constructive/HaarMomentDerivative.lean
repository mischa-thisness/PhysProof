import PhysProof.Physics.QFT.Constructive.LoopObservableNondegenerate
import PhysProof.Physics.QFT.Constructive.RectangleHaarPoint
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! road-003 U4b sub-unit (ii), the analytic step — differentiation under the integral sign for the Haar moment g(β) = ∫ f·exp(β·f) d(product Haar), giving g′(β) = ∫ f²·exp(β·f). -/

namespace PhysProof
namespace LatticeRectangle

open MeasureTheory Matrix WilsonConfiguration WilsonGibbs

variable {N : ℕ} {E : Type*} [Fintype E]

noncomputable def haarMoment (l : List (E × Bool)) (β : ℝ) : ℝ :=
  ∫ U, loopObservable (N := N) l U *
    Real.exp (β * loopObservable (N := N) l U) ∂(configMeasure N E)

@[simp] theorem haarMoment_zero (l : List (E × Bool)) :
    haarMoment (N := N) (E := E) l 0
      = ∫ U, loopObservable (N := N) l U ∂(configMeasure N E) := by
  simp [haarMoment]

theorem hasDerivAt_pointwise (c β : ℝ) :
    HasDerivAt (fun b : ℝ => c * Real.exp (b * c)) (c ^ 2 * Real.exp (β * c)) β := by
  have hlin : HasDerivAt (fun b : ℝ => b * c) c β := by
    simpa using (hasDerivAt_id β).mul_const c
  have h : HasDerivAt (fun b : ℝ => Real.exp (b * c)) (Real.exp (β * c) * c) β := by
    simpa using HasDerivAt.exp hlin
  have := h.const_mul c
  convert this using 1
  ring

theorem hasDerivAt_haarMoment (l : List (E × Bool)) (β : ℝ) :
    HasDerivAt (haarMoment (N := N) (E := E) l)
      (∫ U, (loopObservable (N := N) l U) ^ 2 *
        Real.exp (β * loopObservable (N := N) l U) ∂(configMeasure N E)) β := by
  set μ := configMeasure N E with hμ
  set f : ConfigSpace N E → ℝ := loopObservable (N := N) l with hf
  have hfc : Continuous f := continuous_loopObservable l
  have hfb : ∀ U, |f U| ≤ 1 := fun U => abs_loopObservable_le_one l U
  set F : ℝ → ConfigSpace N E → ℝ := fun b U => f U * Real.exp (b * f U) with hF
  set F' : ℝ → ConfigSpace N E → ℝ :=
    fun b U => (f U) ^ 2 * Real.exp (b * f U) with hF'
  have hFc : ∀ b, Continuous (F b) := fun b =>
    hfc.mul (Real.continuous_exp.comp (continuous_const.mul hfc))
  have hF'c : ∀ b, Continuous (F' b) := fun b =>
    (hfc.pow 2).mul (Real.continuous_exp.comp (continuous_const.mul hfc))
  set C : ℝ := Real.exp (|β| + 1) with hC
  have hbound : ∀ᵐ U ∂μ, ∀ b ∈ Metric.ball β 1, ‖F' b U‖ ≤ C := by
    refine Filter.Eventually.of_forall fun U b hb => ?_
    rw [Real.norm_eq_abs, hF', abs_mul, abs_of_pos (Real.exp_pos _), abs_pow]
    have h1 : |f U| ^ 2 ≤ 1 := by
      have := hfb U
      nlinarith [abs_nonneg (f U)]
    have hbb : |b| ≤ |β| + 1 := by
      have hd := Metric.mem_ball.mp hb
      rw [Real.dist_eq] at hd
      have := abs_sub_abs_le_abs_sub b β
      linarith
    have h2 : Real.exp (b * f U) ≤ C := by
      rw [hC]
      apply Real.exp_le_exp.mpr
      calc b * f U ≤ |b * f U| := le_abs_self _
        _ = |b| * |f U| := abs_mul _ _
        _ ≤ (|β| + 1) * 1 := by
            apply mul_le_mul hbb (hfb U) (abs_nonneg _)
            linarith [abs_nonneg β]
        _ = |β| + 1 := by ring
    calc |f U| ^ 2 * Real.exp (b * f U) ≤ 1 * C := by
          apply mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
      _ = C := one_mul C
  have hint : ∀ b, Integrable (F b) μ := by
    intro b
    obtain ⟨M, _, hM⟩ := exists_abs_le (F b) (hFc b)
    exact Integrable.mono' (integrable_const M) (hFc b).aestronglyMeasurable
      (Filter.Eventually.of_forall fun U => by rw [Real.norm_eq_abs]; exact hM U)
  have hdiff : ∀ᵐ U ∂μ, ∀ b ∈ Metric.ball β 1, HasDerivAt (F · U) (F' b U) b :=
    Filter.Eventually.of_forall fun U b _ => hasDerivAt_pointwise (f U) b
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ => C) (F' := F')
    (Metric.ball_mem_nhds β one_pos)
    (Filter.Eventually.of_forall fun b => (hFc b).aestronglyMeasurable)
    (hint β) (hF'c β).aestronglyMeasurable hbound (integrable_const C) hdiff).2

theorem haarMoment_pos_of_zero (hN : 0 < N) (l : List (E × Bool))
    (h0 : haarMoment (N := N) (E := E) l 0 = 0) {β : ℝ} (hβ : 0 < β) :
    0 < haarMoment (N := N) (E := E) l β := by
  have hderiv : ∀ b : ℝ, HasDerivAt (haarMoment (N := N) (E := E) l)
      (∫ U, (loopObservable (N := N) l U) ^ 2 *
        Real.exp (b * loopObservable (N := N) l U) ∂(configMeasure N E)) b :=
    fun b => hasDerivAt_haarMoment l b
  have hmono : StrictMono (haarMoment (N := N) (E := E) l) := by
    apply strictMono_of_deriv_pos
    intro b
    rw [(hderiv b).deriv]
    exact integral_sq_exp_loopObservable_pos hN l b
  have := hmono hβ
  rwa [h0] at this

theorem haarMoment_rectangle_pos {d L : ℕ} [NeZero L] (x : Site d L)
    (μ ν : Fin d) (hμν : μ ≠ ν) (I J : ℕ) (hI : 0 < I) (hIL : I ≤ L)
    (hJ : ¬ (L ∣ J)) {β : ℝ} (hβ : 0 < β) :
    0 < haarMoment (N := 2) (rectangleLoop x μ ν I J) β := by
  refine haarMoment_pos_of_zero (by norm_num) _ ?_ hβ
  have h := wilsonW_haar_zero_of_ne
    (P := (∅ : Finset (Fin 4 → Edge d L × Bool))) x μ ν hμν I J hI hIL hJ
  unfold wilsonW loopExpectation at h
  rw [wilsonGibbs_zero] at h
  rw [haarMoment_zero]
  exact h

theorem haarMoment_rectangle_pos_dual {d L : ℕ} [NeZero L] (x : Site d L)
    (μ ν : Fin d) (hμν : μ ≠ ν) (I J : ℕ) (hJ : 0 < J) (hJL : J ≤ L)
    (hI : ¬ (L ∣ I)) {β : ℝ} (hβ : 0 < β) :
    0 < haarMoment (N := 2) (rectangleLoop x μ ν I J) β := by
  refine haarMoment_pos_of_zero (by norm_num) _ ?_ hβ
  have h := wilsonW_haar_zero_of_ne_dual
    (P := (∅ : Finset (Fin 4 → Edge d L × Bool))) x μ ν hμν I J hJ hJL hI
  unfold wilsonW loopExpectation at h
  rw [wilsonGibbs_zero] at h
  rw [haarMoment_zero]
  exact h

end LatticeRectangle
end PhysProof

namespace PhysProof.LatticeRectangle
assert_no_sorry hasDerivAt_pointwise
assert_no_sorry hasDerivAt_haarMoment
assert_no_sorry haarMoment_pos_of_zero
assert_no_sorry haarMoment_rectangle_pos
assert_no_sorry haarMoment_rectangle_pos_dual
end PhysProof.LatticeRectangle

namespace PhysProof.LatticeRectangle
assert_pure_kernel hasDerivAt_haarMoment
assert_pure_kernel haarMoment_pos_of_zero
assert_pure_kernel haarMoment_rectangle_pos
end PhysProof.LatticeRectangle
