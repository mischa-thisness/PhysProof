import PhysProof.Physics.QFT.Constructive.WilsonTorusGauge
import PhysProof.Physics.QFT.Constructive.GibbsDensityIntegral
import PhysProof.Physics.QFT.Constructive.LoopObservableNondegenerate
import Mathlib.Probability.Moments.Variance

/-! Positive Variances of Local Wilson Observables — A continuous nonconstant real observable on a finite SU(N) configuration space has strictly positive variance under the Wilson Gibbs law at every real coupling. -/

noncomputable section
namespace PhysProof.WilsonTorusNondegenerate

open MeasureTheory ProbabilityTheory WilsonConfiguration WilsonGibbs
open LatticeRectangle WilsonPlaquetteGraph WilsonActivatedConnectivity WilsonTorusGauge

theorem variance_wilsonGibbs_pos_of_nonconstant {N : ℕ} {E : Type*} [Fintype E]
    (P : Finset (Fin 4 → E × Bool)) (β : ℝ) (F : ConfigSpace N E → ℝ)
    (hF : Continuous F) (hnc : ∃ U V, F U ≠ F V) :
    0 < variance F (wilsonGibbs P β) := by
  let c : ℝ := ∫ U, F U ∂wilsonGibbs P β
  let h : ConfigSpace N E → ℝ := fun U =>
    Real.exp (-β * wilsonGibbsAction P U) * (F U - c) ^ 2
  have hc : Continuous h :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_wilsonGibbsAction P))).mul
      ((hF.sub continuous_const).pow 2)
  have hnn : 0 ≤ h := fun U => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hi : Integrable h (configMeasure N E) := by
    obtain ⟨M, _, hM⟩ := exists_abs_le h hc
    exact Integrable.mono' (integrable_const M) hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun U => by simpa only [Real.norm_eq_abs] using hM U)
  obtain ⟨U, V, hUV⟩ := hnc
  have hw : ∃ W, F W ≠ c := by
    by_cases hU : F U = c
    · refine ⟨V, fun hV => hUV (hU.trans hV.symm)⟩
    · exact ⟨U, hU⟩
  obtain ⟨W, hW⟩ := hw
  have hpos : 0 < h W :=
    mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hW))
  have hint := integral_pos_of_continuous_nonneg (configMeasure N E) h hc hnn hi W hpos
  rw [variance_eq_integral hF.measurable.aemeasurable]
  exact (wilsonGibbs_expectation_pos_iff P β (fun U => (F U - c) ^ 2)).mpr hint

theorem originObservable_variance_pos (β : ℝ) :
    0 < variance originObservable (wilsonGibbs (torusPlaquettes 2 4) β) :=
  variance_wilsonGibbs_pos_of_nonconstant _ β originObservable
    continuous_originObservable square_observables_nonconstant.1

theorem displacedObservable_variance_pos (β : ℝ) :
    0 < variance displacedObservable (wilsonGibbs (torusPlaquettes 2 4) β) :=
  variance_wilsonGibbs_pos_of_nonconstant _ β displacedObservable
    continuous_displacedObservable square_observables_nonconstant.2

def fourOriginSquare : TorusPlaq 4 4 := (![0, 0, 0, 0], ⟨(0, 1), by decide⟩)

def fourDisplacedSquare : TorusPlaq 4 4 := (![2, 1, 0, 0], ⟨(0, 1), by decide⟩)

theorem four_square_supports_card : (plaqEdges fourOriginSquare).card = 4 ∧
    (plaqEdges fourDisplacedSquare).card = 4 := by decide

theorem four_square_supports_disjoint :
    Disjoint (plaqEdges fourOriginSquare) (plaqEdges fourDisplacedSquare) := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem four_square_touching_disjoint :
    Disjoint (touching (plaqEdges fourOriginSquare))
      (touching (plaqEdges fourDisplacedSquare)) := by decide

def fourOriginObservable : ConfigSpace 2 (Edge 4 4) → ℝ :=
  plaqObservable (plaqTuple fourOriginSquare)

def fourDisplacedObservable : ConfigSpace 2 (Edge 4 4) → ℝ :=
  plaqObservable (plaqTuple fourDisplacedSquare)

theorem continuous_fourOriginObservable : Continuous fourOriginObservable :=
  continuous_plaqObservable _

theorem continuous_fourDisplacedObservable : Continuous fourDisplacedObservable :=
  continuous_plaqObservable _

theorem abs_fourOriginObservable_le_one (U : ConfigSpace 2 (Edge 4 4)) :
    |fourOriginObservable U| ≤ 1 := abs_plaqObservable_le_one_general _ U

theorem abs_fourDisplacedObservable_le_one (U : ConfigSpace 2 (Edge 4 4)) :
    |fourDisplacedObservable U| ≤ 1 := abs_plaqObservable_le_one_general _ U

theorem fourOriginObservable_dependsOn :
    DependsOn fourOriginObservable (plaqEdges fourOriginSquare : Set (Edge 4 4)) :=
  plaqObservable_dependsOn _

theorem fourDisplacedObservable_dependsOn :
    DependsOn fourDisplacedObservable (plaqEdges fourDisplacedSquare : Set (Edge 4 4)) :=
  plaqObservable_dependsOn _

theorem fourOriginObservable_siteGauge (g : Site 4 4 → GaugeGroup 2)
    (U : ConfigSpace 2 (Edge 4 4)) :
    fourOriginObservable (siteGauge g U) = fourOriginObservable U :=
  plaqObservable_siteGauge g _ U

theorem fourDisplacedObservable_siteGauge (g : Site 4 4 → GaugeGroup 2)
    (U : ConfigSpace 2 (Edge 4 4)) :
    fourDisplacedObservable (siteGauge g U) = fourDisplacedObservable U :=
  plaqObservable_siteGauge g _ U

theorem fourOriginObservable_one : fourOriginObservable 1 = 1 :=
  plaqObservable_one (by decide) _

theorem fourDisplacedObservable_one : fourDisplacedObservable 1 = 1 :=
  plaqObservable_one (by decide) _

theorem fourOriginObservable_centerFlip :
    fourOriginObservable (centerFlip (fourOriginSquare.1, (0 : Fin 4))) = -1 := by
  have h := plaqObservable_centerFlip_mul (fourOriginSquare.1, (0 : Fin 4))
    (plaqTuple fourOriginSquare) rfl (by decide) (by decide) (by decide)
    (1 : ConfigSpace 2 (Edge 4 4))
  simpa only [fourOriginObservable, mul_one, plaqObservable_one (N := 2) (by decide)] using h

theorem fourDisplacedObservable_centerFlip :
    fourDisplacedObservable (centerFlip (fourDisplacedSquare.1, (0 : Fin 4))) = -1 := by
  have h := plaqObservable_centerFlip_mul (fourDisplacedSquare.1, (0 : Fin 4))
    (plaqTuple fourDisplacedSquare) rfl (by decide) (by decide) (by decide)
    (1 : ConfigSpace 2 (Edge 4 4))
  simpa only [fourDisplacedObservable, mul_one, plaqObservable_one (N := 2) (by decide)] using h

theorem four_square_observables_nonconstant :
    (∃ U V, fourOriginObservable U ≠ fourOriginObservable V) ∧
      (∃ U V, fourDisplacedObservable U ≠ fourDisplacedObservable V) := by
  constructor
  · exact ⟨1, centerFlip (fourOriginSquare.1, (0 : Fin 4)), by
      rw [fourOriginObservable_one, fourOriginObservable_centerFlip]; norm_num⟩
  · exact ⟨1, centerFlip (fourDisplacedSquare.1, (0 : Fin 4)), by
      rw [fourDisplacedObservable_one, fourDisplacedObservable_centerFlip]; norm_num⟩

theorem fourOriginObservable_variance_pos (β : ℝ) :
    0 < variance fourOriginObservable (wilsonGibbs (torusPlaquettes 4 4) β) :=
  variance_wilsonGibbs_pos_of_nonconstant _ β fourOriginObservable
    continuous_fourOriginObservable four_square_observables_nonconstant.1

theorem fourDisplacedObservable_variance_pos (β : ℝ) :
    0 < variance fourDisplacedObservable (wilsonGibbs (torusPlaquettes 4 4) β) :=
  variance_wilsonGibbs_pos_of_nonconstant _ β fourDisplacedObservable
    continuous_fourDisplacedObservable four_square_observables_nonconstant.2

example : 0 < variance fourOriginObservable (wilsonGibbs (torusPlaquettes 4 4) 0) :=
  fourOriginObservable_variance_pos 0

example : 0 < variance originObservable (wilsonGibbs (torusPlaquettes 2 4) (-1)) :=
  originObservable_variance_pos (-1)

assert_no_sorry variance_wilsonGibbs_pos_of_nonconstant
assert_no_sorry originObservable_variance_pos
assert_no_sorry displacedObservable_variance_pos
assert_no_sorry four_square_touching_disjoint
assert_no_sorry fourOriginObservable_variance_pos
assert_no_sorry fourDisplacedObservable_variance_pos
assert_pure_kernel variance_wilsonGibbs_pos_of_nonconstant
assert_pure_kernel originObservable_variance_pos
assert_pure_kernel displacedObservable_variance_pos
assert_pure_kernel four_square_supports_card
assert_pure_kernel four_square_supports_disjoint
assert_pure_kernel four_square_touching_disjoint
assert_pure_kernel continuous_fourOriginObservable
assert_pure_kernel continuous_fourDisplacedObservable
assert_pure_kernel abs_fourOriginObservable_le_one
assert_pure_kernel abs_fourDisplacedObservable_le_one
assert_pure_kernel fourOriginObservable_dependsOn
assert_pure_kernel fourDisplacedObservable_dependsOn
assert_pure_kernel fourOriginObservable_siteGauge
assert_pure_kernel fourDisplacedObservable_siteGauge
assert_pure_kernel fourOriginObservable_one
assert_pure_kernel fourDisplacedObservable_one
assert_pure_kernel fourOriginObservable_centerFlip
assert_pure_kernel fourDisplacedObservable_centerFlip
assert_pure_kernel four_square_observables_nonconstant
assert_pure_kernel fourOriginObservable_variance_pos
assert_pure_kernel fourDisplacedObservable_variance_pos

end PhysProof.WilsonTorusNondegenerate
