import PhysProof.Physics.QFT.Constructive.LatticeRectangle
import PhysProof.Physics.QFT.Constructive.PlaquetteExpectation
import PhysProof.Physics.QFT.Constructive.LatticeGaugeTheory
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! The rectangular Wilson loop expectation W(I,J), constructed — road-003 U4b sub-unit (i-b) — the rectangular Wilson loop expectation as a genuine Bochner integral against. -/

namespace PhysProof
namespace LatticeRectangle

open MeasureTheory Matrix WilsonConfiguration WilsonGibbs

variable {N : ℕ} {E : Type*} [Fintype E]

noncomputable def loopObservable (l : List (E × Bool))
    (U : ConfigSpace N E) : ℝ :=
  (1 / (N : ℝ)) * ((loopHolonomy U l : Matrix (Fin N) (Fin N) ℂ).trace).re

omit [Fintype E] in
theorem continuous_loopObservable (l : List (E × Bool)) :
    Continuous (loopObservable (N := N) (E := E) l) := by
  unfold loopObservable
  exact continuous_const.mul (Complex.continuous_re.comp
    ((continuous_subtype_val.comp (continuous_loopHolonomy l)).matrix_trace))

omit [Fintype E] in
theorem abs_loopObservable_le_one (l : List (E × Bool))
    (U : ConfigSpace N E) : |loopObservable (N := N) l U| ≤ 1 := by
  unfold loopObservable
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp
  · have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 1 / (N : ℝ) by positivity)]
    calc 1 / (N : ℝ) * |((loopHolonomy U l :
            Matrix (Fin N) (Fin N) ℂ).trace).re|
        ≤ 1 / (N : ℝ) * (N : ℝ) := by
          have := abs_re_trace_le (loopHolonomy U l)
          gcongr
      _ = 1 := by field_simp

omit [Fintype E] in
theorem loopObservable_nil (hN : 0 < N) (U : ConfigSpace N E) :
    loopObservable (N := N) ([] : List (E × Bool)) U = 1 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [loopObservable, Matrix.trace_one]
  field_simp

omit [Fintype E] in
theorem loopObservable_rectangle_one_one {d L : ℕ} [NeZero L]
    (U : ConfigSpace N (Edge d L)) (x : Site d L) (μ ν : Fin d) :
    loopObservable (N := N) (rectangleLoop x μ ν 1 1) U =
      plaqObservable (N := N)
        ![((x, μ), true), ((shift x μ, ν), true),
          ((shift x ν, μ), false), ((x, ν), false)] U := by
  simp [loopObservable, plaqObservable, loopHolonomy_eq_plaqHolonomy]

theorem integrable_loopObservable (P : Finset (Fin 4 → E × Bool)) (β : ℝ)
    (l : List (E × Bool)) :
    Integrable (loopObservable (N := N) l)
      (wilsonGibbs (N := N) (E := E) P β) := by
  haveI := wilsonGibbs_isProbability (N := N) (E := E) P β
  refine Integrable.mono' (integrable_const 1)
    (continuous_loopObservable l).aestronglyMeasurable
    (Filter.Eventually.of_forall fun U => ?_)
  rw [Real.norm_eq_abs]
  exact abs_loopObservable_le_one l U

noncomputable def loopExpectation (P : Finset (Fin 4 → E × Bool)) (β : ℝ)
    (l : List (E × Bool)) : ℝ :=
  ∫ U, loopObservable l U ∂(wilsonGibbs (N := N) (E := E) P β)

theorem abs_loopExpectation_le_one (P : Finset (Fin 4 → E × Bool)) (β : ℝ)
    (l : List (E × Bool)) :
    |loopExpectation (N := N) (E := E) P β l| ≤ 1 := by
  haveI := wilsonGibbs_isProbability (N := N) (E := E) P β
  have h := norm_integral_le_of_norm_le_const
    (μ := wilsonGibbs (N := N) (E := E) P β)
    (f := loopObservable (N := N) l) (C := 1)
    (Filter.Eventually.of_forall fun U => by
      rw [Real.norm_eq_abs]; exact abs_loopObservable_le_one l U)
  rw [Real.norm_eq_abs] at h
  simpa [loopExpectation, probReal_univ] using h

noncomputable def wilsonW {d L : ℕ} [NeZero L]
    (P : Finset (Fin 4 → Edge d L × Bool)) (β : ℝ)
    (x : Site d L) (μ ν : Fin d) : ℕ → ℕ → ℝ :=
  fun I J => loopExpectation (N := N) P β (rectangleLoop x μ ν I J)

theorem abs_wilsonW_le_one {d L : ℕ} [NeZero L]
    (P : Finset (Fin 4 → Edge d L × Bool)) (β : ℝ)
    (x : Site d L) (μ ν : Fin d) (I J : ℕ) :
    |wilsonW (N := N) P β x μ ν I J| ≤ 1 :=
  abs_loopExpectation_le_one _ _ _

theorem wilsonW_one_one {d L : ℕ} [NeZero L]
    (P : Finset (Fin 4 → Edge d L × Bool)) (β : ℝ)
    (x : Site d L) (μ ν : Fin d) :
    wilsonW (N := N) P β x μ ν 1 1 =
      plaqExpectation (N := N) P β
        ![((x, μ), true), ((shift x μ, ν), true),
          ((shift x ν, μ), false), ((x, ν), false)] := by
  unfold wilsonW loopExpectation plaqExpectation
  exact integral_congr_ae (Filter.Eventually.of_forall fun U =>
    loopObservable_rectangle_one_one U x μ ν)

theorem wilsonW_zero_zero {d L : ℕ} [NeZero L] (hN : 0 < N)
    (P : Finset (Fin 4 → Edge d L × Bool)) (β : ℝ)
    (x : Site d L) (μ ν : Fin d) :
    wilsonW (N := N) P β x μ ν 0 0 = 1 := by
  haveI := wilsonGibbs_isProbability (N := N) (E := Edge d L) P β
  have hnil : rectangleLoop x μ ν 0 0 = [] := by
    simp [rectangleLoop, forwardLeg, reverseWalk]
  unfold wilsonW loopExpectation
  rw [hnil]
  simp [loopObservable_nil hN]

noncomputable def anchorW (β : ℝ) : ℕ → ℕ → ℝ :=
  wilsonW (N := 2) (d := 2) (L := 2)
    {![((fun _ => 0, 0), true), ((shift (fun _ => 0) 0, 1), true),
       ((shift (fun _ => 0) 1, 0), false), (((fun _ => 0), 1), false)]}
    β (fun _ => 0) 0 1

theorem anchorW_zero_zero (β : ℝ) : anchorW β 0 0 = 1 :=
  wilsonW_zero_zero (by norm_num) _ _ _ _ _

theorem abs_anchorW_le_one (β : ℝ) (I J : ℕ) : |anchorW β I J| ≤ 1 :=
  abs_wilsonW_le_one _ _ _ _ _ _ _

noncomputable def anchorCreutzRatio (β : ℝ) (I J : ℕ) : ℝ :=
  Constructive.creutzRatio (anchorW β) I J

example (β : ℝ) : |anchorW β 3 2| ≤ 1 := abs_anchorW_le_one β 3 2

end LatticeRectangle
end PhysProof

namespace PhysProof.LatticeRectangle
assert_no_sorry abs_loopObservable_le_one
assert_no_sorry loopObservable_nil
assert_no_sorry integrable_loopObservable
assert_no_sorry abs_loopExpectation_le_one
assert_no_sorry wilsonW_one_one
assert_no_sorry wilsonW_zero_zero
assert_no_sorry anchorW_zero_zero
end PhysProof.LatticeRectangle

namespace PhysProof.LatticeRectangle
assert_pure_kernel abs_loopObservable_le_one
assert_pure_kernel loopObservable_nil
assert_pure_kernel wilsonW_one_one
assert_pure_kernel wilsonW_zero_zero
assert_pure_kernel anchorW_zero_zero
end PhysProof.LatticeRectangle
