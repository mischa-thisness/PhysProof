import PhysProof.Physics.QFT.Constructive.HaarMomentDerivative
import PhysProof.Physics.QFT.Constructive.GibbsDensityIntegral
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! expectation_pos, for the constructed measure at β > 0 — road-003 U4b sub-unit (ii), CLOSED — the plaquette expectation against the constructed Wilson-Gibbs measure is strictly. -/

namespace PhysProof
namespace LatticeRectangle

open MeasureTheory Matrix WilsonConfiguration WilsonGibbs

variable {N : ℕ} {E : Type*} [Fintype E]

theorem wilsonGibbsAction_singleton (p : Fin 4 → E × Bool)
    (U : ConfigSpace N E) :
    wilsonGibbsAction {p} U = 1 - plaqObservable (N := N) p U := by
  simp [wilsonGibbsAction, plaqObservable]

theorem loopObservable_ofPlaq (p : Fin 4 → E × Bool) (U : ConfigSpace N E) :
    loopObservable (N := N) [p 0, p 1, p 2, p 3] U = plaqObservable p U := by
  simp [loopObservable, plaqObservable, loopHolonomy, plaqHolonomy, mul_assoc]

theorem plaqIntegrand_eq (p : Fin 4 → E × Bool) (β : ℝ)
    (U : ConfigSpace N E) :
    Real.exp (-β * wilsonGibbsAction {p} U) * plaqObservable (N := N) p U
      = Real.exp (-β) *
        (plaqObservable (N := N) p U *
          Real.exp (β * plaqObservable (N := N) p U)) := by
  rw [wilsonGibbsAction_singleton]
  rw [show -β * (1 - plaqObservable (N := N) p U)
      = -β + β * plaqObservable (N := N) p U by ring, Real.exp_add]
  ring

theorem plaqExpectation_pos [DecidableEq E] (e₀ : E) (p : Fin 4 → E × Bool)
    (hp0 : p 0 = (e₀, true)) (h1 : (p 1).1 ≠ e₀) (h2 : (p 2).1 ≠ e₀)
    (h3 : (p 3).1 ≠ e₀) {β : ℝ} (hβ : 0 < β) :
    0 < plaqExpectation (N := 2) (E := E) {p} β p := by
  set l : List (E × Bool) := [p 0, p 1, p 2, p 3] with hl
  have hobs : ∀ U : ConfigSpace 2 E,
      loopObservable (N := 2) l U = plaqObservable (N := 2) p U :=
    fun U => loopObservable_ofPlaq p U
  have hzero : haarMoment (N := 2) (E := E) l 0 = 0 := by
    rw [haarMoment_zero]
    have h : plaqExpectation (N := 2) (E := E) {p} 0 p = 0 :=
      plaqExpectation_haar_zero {p} e₀ p hp0 h1 h2 h3
    unfold plaqExpectation at h
    rw [wilsonGibbs_zero] at h
    simpa [hobs] using h
  have hpos : 0 < haarMoment (N := 2) (E := E) l β :=
    haarMoment_pos_of_zero (by norm_num) l hzero hβ
  rw [show plaqExpectation (N := 2) (E := E) {p} β p
      = ∫ U, plaqObservable (N := 2) p U ∂(wilsonGibbs {p} β) from rfl]
  rw [show wilsonGibbs (N := 2) (E := E) {p} β
      = gibbsMeasure (configMeasure 2 E) (wilsonGibbsAction {p}) β from rfl]
  rw [gibbs_expectation_pos_iff (configMeasure 2 E) (wilsonGibbsAction {p})
    (continuous_wilsonGibbsAction {p}) β (plaqObservable (N := 2) p)]
  have hsplit : ∫ U, Real.exp (-β * wilsonGibbsAction {p} U) *
        plaqObservable (N := 2) p U ∂(configMeasure 2 E)
      = Real.exp (-β) * haarMoment (N := 2) (E := E) l β := by
    unfold haarMoment
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    simp only [hobs]
    exact plaqIntegrand_eq p β U
  rw [hsplit]
  exact mul_pos (Real.exp_pos _) hpos

theorem su2_plaqExpectation_pos {β : ℝ} (hβ : 0 < β) :
    0 < plaqExpectation (N := 2) (E := Fin 8) {anchorPlaquette} β
      anchorPlaquette :=
  plaqExpectation_pos 0 anchorPlaquette rfl (by decide) (by decide) (by decide)
    hβ

theorem su2_anchor_zero_at_haar_positive_beyond :
    plaqExpectation (N := 2) (E := Fin 8) {anchorPlaquette} 0 anchorPlaquette = 0
      ∧ ∀ β : ℝ, 0 < β →
        0 < plaqExpectation (N := 2) (E := Fin 8) {anchorPlaquette} β
          anchorPlaquette :=
  ⟨su2_haar_point_anchor, fun _ hβ => su2_plaqExpectation_pos hβ⟩

end LatticeRectangle
end PhysProof

namespace PhysProof.LatticeRectangle
assert_no_sorry wilsonGibbsAction_singleton
assert_no_sorry loopObservable_ofPlaq
assert_no_sorry plaqIntegrand_eq
assert_no_sorry plaqExpectation_pos
assert_no_sorry su2_plaqExpectation_pos
assert_no_sorry su2_anchor_zero_at_haar_positive_beyond
end PhysProof.LatticeRectangle

namespace PhysProof.LatticeRectangle
assert_pure_kernel wilsonGibbsAction_singleton
assert_pure_kernel plaqExpectation_pos
assert_pure_kernel su2_anchor_zero_at_haar_positive_beyond
end PhysProof.LatticeRectangle
