import PhysProof.Physics.QFT.Constructive.WilsonTorusGaugeMeasure
import PhysProof.Physics.QFT.Constructive.WilsonTorusNondegenerate

/-! Open-path center selection under the full Wilson law — Holonomy along an actual lattice walk transforms by its endpoint site gauges. -/

noncomputable section
namespace PhysProof.WilsonOpenPathSelection

open MeasureTheory ProbabilityTheory WilsonConfiguration WilsonGibbs LatticeRectangle
open WilsonPlaquetteGraph WilsonTorusGauge WilsonTorusGaugeMeasure WilsonTorusNondegenerate

variable {N d L : ℕ}

theorem edgeFactor_siteGauge (g : Site d L → GaugeGroup N)
    (U : ConfigSpace N (Edge d L)) (eb : Edge d L × Bool) :
    edgeFactor (siteGauge g U) eb =
      g (edgeSrc eb) * edgeFactor U eb * (g (edgeTgt eb))⁻¹ := by
  rcases eb with ⟨e, b⟩
  cases b <;> simp [edgeFactor, siteGauge, edgeSrc, edgeTgt, mul_assoc]

theorem loopHolonomy_siteGauge (g : Site d L → GaugeGroup N)
    (U : ConfigSpace N (Edge d L)) (l : List (Edge d L × Bool))
    {a b : Site d L} (hwalk : IsWalk l a b) :
    loopHolonomy (siteGauge g U) l = g a * loopHolonomy U l * (g b)⁻¹ := by
  induction l generalizing a with
  | nil =>
      have hab : a = b := hwalk
      subst b
      simp
  | cons e t ih =>
      rw [loopHolonomy_cons, edgeFactor_siteGauge, ih hwalk.2,
        loopHolonomy_cons, hwalk.1]
      group

def siteCenterGauge (a : Site d L) : Site d L → GaugeGroup 2 :=
  Function.update 1 a negOneSU2

@[simp] theorem siteCenterGauge_self (a : Site d L) : siteCenterGauge a a = negOneSU2 := by
  simp [siteCenterGauge]

theorem siteCenterGauge_other {a b : Site d L} (hab : a ≠ b) :
    siteCenterGauge a b = 1 := by
  simp [siteCenterGauge, Ne.symm hab]

theorem loopObservable_siteCenterGauge (l : List (Edge d L × Bool))
    {a b : Site d L} (hwalk : IsWalk l a b) (hab : a ≠ b)
    (U : ConfigSpace 2 (Edge d L)) :
    loopObservable l (siteGauge (siteCenterGauge a) U) = -loopObservable l U := by
  have hh := loopHolonomy_siteGauge (siteCenterGauge a) U l hwalk
  simp only [siteCenterGauge_self, siteCenterGauge_other hab, inv_one, mul_one] at hh
  have hcoe : ((negOneSU2 * loopHolonomy U l : GaugeGroup 2) :
      Matrix (Fin 2) (Fin 2) ℂ) = -(loopHolonomy U l : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp [coe_negOneSU2]
  unfold loopObservable
  rw [hh, hcoe, Matrix.trace_neg, Complex.neg_re, mul_neg]

theorem loopExpectation_openPath_eq_zero [NeZero L] (β : ℝ)
    (l : List (Edge d L × Bool)) {a b : Site d L}
    (hwalk : IsWalk l a b) (hab : a ≠ b) :
    loopExpectation (N := 2) (torusPlaquettes d L) β l = 0 := by
  have h := integral_siteGauge (siteCenterGauge a) β (loopObservable (N := 2) l)
  simp_rw [loopObservable_siteCenterGauge l hwalk hab] at h
  rw [integral_neg] at h
  unfold loopExpectation
  linarith

theorem openPath_integrable_and_zero [NeZero L] (β : ℝ)
    (l : List (Edge d L × Bool)) {a b : Site d L}
    (hwalk : IsWalk l a b) (hab : a ≠ b) :
    Integrable (loopObservable (N := 2) l) (wilsonGibbs (torusPlaquettes d L) β) ∧
      loopExpectation (N := 2) (torusPlaquettes d L) β l = 0 :=
  ⟨integrable_loopObservable _ _ _, loopExpectation_openPath_eq_zero β l hwalk hab⟩

theorem openPath_observable_nonconstant (l : List (Edge d L × Bool))
    {a b : Site d L} (hwalk : IsWalk l a b) (hab : a ≠ b) :
    ∃ U V : ConfigSpace 2 (Edge d L), loopObservable l U ≠ loopObservable l V := by
  refine ⟨1, siteGauge (siteCenterGauge a) 1, ?_⟩
  rw [loopObservable_siteCenterGauge l hwalk hab, loopObservable_one (by decide)]
  norm_num

theorem openPath_variance_pos [NeZero L] (β : ℝ)
    (l : List (Edge d L × Bool)) {a b : Site d L}
    (hwalk : IsWalk l a b) (hab : a ≠ b) :
    0 < variance (loopObservable (N := 2) l) (wilsonGibbs (torusPlaquettes d L) β) :=
  variance_wilsonGibbs_pos_of_nonconstant _ β _ (continuous_loopObservable l)
    (openPath_observable_nonconstant l hwalk hab)

theorem affine_openPath_not_gaugeInvariant (l : List (Edge d L × Bool))
    {a b : Site d L} (hwalk : IsWalk l a b) (hab : a ≠ b) :
    ¬ (∀ (g : Site d L → GaugeGroup 2) (U : ConfigSpace 2 (Edge d L)),
      1 + loopObservable l (siteGauge g U) = 1 + loopObservable l U) := by
  intro h
  have hh := h (siteCenterGauge a) 1
  rw [loopObservable_siteCenterGauge l hwalk hab, loopObservable_one (by decide)] at hh
  norm_num at hh

theorem affine_openPath_mean_one [NeZero L] (β : ℝ)
    (l : List (Edge d L × Bool)) {a b : Site d L}
    (hwalk : IsWalk l a b) (hab : a ≠ b) :
    (∫ U, (1 + loopObservable (N := 2) l U) ∂wilsonGibbs (torusPlaquettes d L) β) = 1 := by
  letI := wilsonGibbs_isProbability (N := 2) (torusPlaquettes d L) β
  rw [integral_add (integrable_const 1) (integrable_loopObservable _ _ _)]
  have hz : (∫ U, loopObservable (N := 2) l U ∂wilsonGibbs (torusPlaquettes d L) β) = 0 :=
    loopExpectation_openPath_eq_zero β l hwalk hab
  rw [hz]
  simp

theorem closed_backtrack_mean_one [NeZero L] (β : ℝ) (e : Edge d L) :
    loopExpectation (N := 2) (torusPlaquettes d L) β [(e, true), (e, false)] = 1 := by
  letI := wilsonGibbs_isProbability (N := 2) (torusPlaquettes d L) β
  have hobs (U : ConfigSpace 2 (Edge d L)) :
      loopObservable [(e, true), (e, false)] U = 1 := by
    have he : loopObservable [(e, true), (e, false)] U =
        loopObservable ([] : List (Edge d L × Bool)) U := by
      simp [loopObservable, loopHolonomy, edgeFactor]
    exact he.trans (loopObservable_nil (by decide) U)
  simp [loopExpectation, hobs]

theorem empty_path_mean_one [NeZero L] (β : ℝ) :
    loopExpectation (N := 2) (torusPlaquettes d L) β [] = 1 := by
  letI := wilsonGibbs_isProbability (N := 2) (torusPlaquettes d L) β
  simp [loopExpectation, loopObservable_nil (by decide : 0 < 2)]

theorem side_one_no_open_path (l : List (Edge d 1 × Bool)) (a b : Site d 1) :
    ¬ (IsWalk l a b ∧ a ≠ b) := by
  rintro ⟨_, h⟩
  exact h (Subsingleton.elim a b)

def controlSite : Site 4 4 := ![0, 0, 0, 0]
def controlEdge : Edge 4 4 := (controlSite, 0)

def controlPath : List (Edge 4 4 × Bool) :=
  [(controlEdge, true), (controlEdge, false), (controlEdge, true)]

theorem controlPath_isWalk : IsWalk controlPath controlSite (shift controlSite 0) := by
  simp [controlPath, controlEdge, IsWalk, edgeSrc, edgeTgt]

theorem control_endpoints_ne : controlSite ≠ shift controlSite 0 := by decide

theorem control_openPath :
    loopExpectation (N := 2) (torusPlaquettes 4 4) (1 / 320) controlPath = 0 ∧
      0 < variance (loopObservable (N := 2) controlPath)
        (wilsonGibbs (torusPlaquettes 4 4) (1 / 320)) ∧
      (∫ U, (1 + loopObservable (N := 2) controlPath U)
        ∂wilsonGibbs (torusPlaquettes 4 4) (1 / 320)) = 1 :=
  ⟨loopExpectation_openPath_eq_zero _ _ controlPath_isWalk control_endpoints_ne,
    openPath_variance_pos _ _ controlPath_isWalk control_endpoints_ne,
    affine_openPath_mean_one _ _ controlPath_isWalk control_endpoints_ne⟩

example : ¬ (∀ (g : Site 4 4 → GaugeGroup 2) (U : ConfigSpace 2 (Edge 4 4)),
    1 + loopObservable controlPath (siteGauge g U) = 1 + loopObservable controlPath U) :=
  affine_openPath_not_gaugeInvariant _ controlPath_isWalk control_endpoints_ne

example : loopExpectation (N := 2) (torusPlaquettes 4 4) (1 / 320)
    [(controlEdge, true), (controlEdge, false)] = 1 := closed_backtrack_mean_one _ _

example : loopExpectation (N := 2) (torusPlaquettes 4 4) (-1) controlPath = 0 :=
  loopExpectation_openPath_eq_zero _ _ controlPath_isWalk control_endpoints_ne

assert_no_sorry loopHolonomy_siteGauge
assert_no_sorry loopExpectation_openPath_eq_zero
assert_no_sorry openPath_variance_pos
assert_no_sorry affine_openPath_mean_one
assert_no_sorry control_openPath
assert_pure_kernel edgeFactor_siteGauge
assert_pure_kernel loopHolonomy_siteGauge
assert_pure_kernel loopObservable_siteCenterGauge
assert_pure_kernel loopExpectation_openPath_eq_zero
assert_pure_kernel openPath_integrable_and_zero
assert_pure_kernel openPath_observable_nonconstant
assert_pure_kernel openPath_variance_pos
assert_pure_kernel affine_openPath_not_gaugeInvariant
assert_pure_kernel affine_openPath_mean_one
assert_pure_kernel closed_backtrack_mean_one
assert_pure_kernel empty_path_mean_one
assert_pure_kernel side_one_no_open_path
assert_pure_kernel controlPath_isWalk
assert_pure_kernel control_endpoints_ne
assert_pure_kernel control_openPath

end PhysProof.WilsonOpenPathSelection
