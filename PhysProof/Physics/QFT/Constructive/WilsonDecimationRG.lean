import PhysProof.Physics.QFT.Constructive.WilsonBlockConditionalExpectation
import PhysProof.Physics.QFT.Constructive.WilsonFiniteTorusSign
import PhysProof.Util.AssertPureKernel

/-! The exact block-marginal effective action of the actual Wilson-Gibbs law — Formalizes `blockEffAction`, `measurable_blockEffAction`, `const_mutant_fails_exactness`. -/

noncomputable section
namespace PhysProof.WilsonDecimationRG

open MeasureTheory WilsonConfiguration WilsonGibbs LatticeRectangle WilsonPlaquetteGraph
open WilsonTorusNondegenerate WilsonBlockResampling WilsonBlockConditionalExpectation

variable {N : ℕ} {E : Type*} [Fintype E]

def blockEffAction (P : Finset (Fin 4 → E × Bool)) (B : Finset E) (β : ℝ)
    (U : ConfigSpace N E) : ℝ :=
  -Real.log (fiberZ P B β U)

theorem measurable_blockEffAction (P : Finset (Fin 4 → E × Bool)) (B : Finset E) (β : ℝ) :
    Measurable (blockEffAction (N := N) P B β) :=
  (Real.measurable_log.comp (measurable_fiberZ P B β)).neg

@[simp] theorem blockEffAction_replace (P : Finset (Fin 4 → E × Bool)) (B : Finset E)
    (β : ℝ) (U V : ConfigSpace N E) :
    blockEffAction P B β (replaceBlock B U V) = blockEffAction P B β U := by
  simp [blockEffAction]

theorem exp_neg_blockEffAction (P : Finset (Fin 4 → E × Bool)) (B : Finset E) (β : ℝ)
    (U : ConfigSpace N E) :
    Real.exp (-blockEffAction P B β U) = fiberZ P B β U := by
  simp [blockEffAction, Real.exp_log (fiberZ_pos P B β U)]

theorem blockEffAction_empty (P : Finset (Fin 4 → E × Bool)) (β : ℝ)
    (U : ConfigSpace N E) :
    blockEffAction P ∅ β U = β * wilsonGibbsAction P U := by
  have hZ : fiberZ P ∅ β U = Real.exp (-β * wilsonGibbsAction P U) := by
    simp [fiberZ, partitionZ, fiberAction]
  rw [blockEffAction, hZ, Real.log_exp]
  ring

theorem blockEffAction_univ (P : Finset (Fin 4 → E × Bool)) (β : ℝ)
    (U : ConfigSpace N E) :
    blockEffAction P Finset.univ β U =
      -Real.log (partitionZ (configMeasure N E) (wilsonGibbsAction P) β) := by
  have : fiberAction P Finset.univ U = wilsonGibbsAction P := by
    funext V; simp [fiberAction]
  simp [blockEffAction, fiberZ, this]

theorem blockEffAction_zero_coupling (P : Finset (Fin 4 → E × Bool)) (B : Finset E)
    (U : ConfigSpace N E) :
    blockEffAction P B 0 U = 0 := by
  simp [blockEffAction, fiberZ, partitionZ]

private theorem integrable_of_abs_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {F : X → ℝ} (hF : Measurable F)
    {M : ℝ} (hbound : ∀ x, |F x| ≤ M) : Integrable F μ :=
  Integrable.mono' (integrable_const M) hF.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hbound x)

theorem integral_mul_fiberZ (P : Finset (Fin 4 → E × Bool)) (B : Finset E) (β : ℝ)
    {F : ConfigSpace N E → ℝ} (hF : Measurable F) {M : ℝ} (hM : ∀ U, |F U| ≤ M)
    (hdep : DependsOn F (B : Set E)ᶜ) :
    ∫ U, F U * fiberZ P B β U ∂configMeasure N E =
      ∫ U, F U * Real.exp (-β * wilsonGibbsAction P U) ∂configMeasure N E := by
  classical
  have hrep (U V : ConfigSpace N E) : F (replaceBlock B U V) = F U := by
    apply hdep
    intro e he
    simp only [Set.mem_compl_iff, Finset.mem_coe] at he
    simp [replaceBlock, swapBlock, he]
  have hwc : Continuous (fun U : ConfigSpace N E => Real.exp (-β * wilsonGibbsAction P U)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_wilsonGibbsAction P))
  obtain ⟨K, -, hK⟩ := exists_abs_le _ hwc
  let g : ConfigSpace N E × ConfigSpace N E → ℝ :=
    fun W => F W.1 * Real.exp (-β * wilsonGibbsAction P W.1)
  have hgm : Measurable g := (hF.comp measurable_fst).mul (hwc.measurable.comp measurable_fst)
  have hgb (W : ConfigSpace N E × ConfigSpace N E) : |g W| ≤ M * K := by
    simp only [g, abs_mul]
    exact mul_le_mul (hM _) (hK _) (abs_nonneg _) ((abs_nonneg _).trans (hM W.1))
  have : IsProbabilityMeasure (configPairMeasure (N := N) (E := E)) := by
    unfold configPairMeasure; infer_instance
  have hmeas : Measurable (fun W => g (swapBlock B W)) := hgm.comp (measurable_swapBlock B)
  have hint : Integrable (fun W => g (swapBlock B W)) (configPairMeasure (N := N) (E := E)) :=
    integrable_of_abs_le _ hmeas (fun W => hgb _)
  have h1 : ∫ U, F U * fiberZ P B β U ∂configMeasure N E =
      ∫ W, g (swapBlock B W) ∂(configPairMeasure (N := N) (E := E)) := by
    unfold configPairMeasure; rw [integral_prod _ hint]
    apply integral_congr_ae
    filter_upwards [] with U
    change F U * fiberZ P B β U =
      ∫ V, F (replaceBlock B U V) * Real.exp (-β * wilsonGibbsAction P (replaceBlock B U V))
        ∂configMeasure N E
    simp only [hrep]
    rw [integral_const_mul]
    rfl
  have h2 : ∫ W, g (swapBlock B W) ∂(configPairMeasure (N := N) (E := E)) =
      ∫ W, g W ∂(configPairMeasure (N := N) (E := E)) := by
    conv_rhs => rw [← (measurePreserving_swapBlock (N := N) B).map_eq]
    rw [integral_map (measurable_swapBlock B).aemeasurable hgm.aestronglyMeasurable]
  have h3 : ∫ W, g W ∂(configPairMeasure (N := N) (E := E)) =
      ∫ U, F U * Real.exp (-β * wilsonGibbsAction P U) ∂configMeasure N E := by
    unfold configPairMeasure; rw [integral_prod _ (integrable_of_abs_le _ hgm hgb)]
    simp [g]
  rw [h1, h2, h3]

theorem integral_fiberZ (P : Finset (Fin 4 → E × Bool)) (B : Finset E) (β : ℝ) :
    ∫ U, fiberZ P B β U ∂configMeasure N E =
      partitionZ (configMeasure N E) (wilsonGibbsAction P) β := by
  have h := integral_mul_fiberZ (N := N) P B β (F := fun _ => (1 : ℝ)) measurable_const
    (M := 1) (fun _ => by simp) (fun _ _ _ => rfl)
  simp only [one_mul] at h
  rw [h]
  rfl

theorem integral_wilsonGibbs_eq_effective (P : Finset (Fin 4 → E × Bool)) (B : Finset E)
    (β : ℝ) {F : ConfigSpace N E → ℝ} (hF : Measurable F) {M : ℝ} (hM : ∀ U, |F U| ≤ M)
    (hdep : DependsOn F (B : Set E)ᶜ) :
    ∫ U, F U ∂wilsonGibbs P β =
      (partitionZ (configMeasure N E) (wilsonGibbsAction P) β)⁻¹ *
        ∫ U, Real.exp (-blockEffAction P B β U) * F U ∂configMeasure N E := by
  rw [integral_wilsonGibbs]
  congr 1
  simp only [exp_neg_blockEffAction]
  have h := integral_mul_fiberZ P B β hF hM hdep
  simp only [mul_comm (F _)] at h
  exact h.symm

theorem const_mutant_normalizes (P : Finset (Fin 4 → E × Bool)) (β : ℝ) :
    ∫ _U, Real.exp (-(-Real.log (partitionZ (configMeasure N E) (wilsonGibbsAction P) β)))
      ∂configMeasure N E = partitionZ (configMeasure N E) (wilsonGibbsAction P) β := by
  rw [neg_neg, Real.exp_log (partitionZ_pos _ _ (continuous_wilsonGibbsAction P) β)]
  simp

private theorem origin_haar_zero_wilson_pos {β : ℝ} (hβ : 0 < β) :
    ∫ U, fourOriginObservable U ∂configMeasure 2 (Edge 4 4) = 0 ∧
    0 < ∫ U, Real.exp (-β * wilsonGibbsAction (torusPlaquettes 4 4) U) *
      fourOriginObservable U ∂configMeasure 2 (Edge 4 4) := by
  constructor
  · have := WilsonFiniteTorusSign.plaqExpectation_zero (d := 4) (L := 4) (by norm_num)
      (torusPlaquettes 4 4) fourOriginSquare
    simpa only [plaqExpectation, wilsonGibbs_zero, fourOriginObservable] using this
  · have hpos := WilsonFiniteTorusSign.plaqExpectation_pos (d := 4) (L := 4) (by norm_num)
      (by norm_num) hβ fourOriginSquare
    rw [plaqExpectation, integral_wilsonGibbs] at hpos
    have hZ := partitionZ_pos (configMeasure 2 (Edge 4 4))
      (wilsonGibbsAction (torusPlaquettes 4 4)) (continuous_wilsonGibbsAction _) β
    have h := (mul_pos_iff_of_pos_left (inv_pos.mpr hZ)).mp hpos
    simpa only [fourOriginObservable] using h

theorem const_mutant_fails_exactness {β : ℝ} (hβ : 0 < β) :
    DependsOn fourOriginObservable (retainedBlock : Set (Edge 4 4))ᶜ ∧
    ∫ U, fourOriginObservable U *
        Real.exp (-(-Real.log (partitionZ (configMeasure 2 (Edge 4 4))
          (wilsonGibbsAction (torusPlaquettes 4 4)) β))) ∂configMeasure 2 (Edge 4 4) ≠
      ∫ U, fourOriginObservable U *
        Real.exp (-β * wilsonGibbsAction (torusPlaquettes 4 4) U) ∂configMeasure 2 (Edge 4 4) := by
  refine ⟨origin_dependsOn_retained_outside, ?_⟩
  obtain ⟨h0, hpos⟩ := origin_haar_zero_wilson_pos hβ
  rw [integral_mul_const, h0, zero_mul]
  intro h
  have hcomm : ∫ U, Real.exp (-β * wilsonGibbsAction (torusPlaquettes 4 4) U) *
        fourOriginObservable U ∂configMeasure 2 (Edge 4 4) =
      ∫ U, fourOriginObservable U *
        Real.exp (-β * wilsonGibbsAction (torusPlaquettes 4 4) U) ∂configMeasure 2 (Edge 4 4) := by
    apply integral_congr_ae
    filter_upwards [] with U
    ring
  exact (ne_of_gt hpos) (hcomm.trans h.symm)

theorem retained_blockEffAction_nonconstant {β : ℝ} (hβ : 0 < β) :
    ¬ ∃ c : ℝ, ∀ U : ConfigSpace 2 (Edge 4 4),
      blockEffAction (torusPlaquettes 4 4) retainedBlock β U = c := by
  rintro ⟨c, hc⟩
  obtain ⟨h0, hpos⟩ := origin_haar_zero_wilson_pos hβ
  have h := integral_mul_fiberZ (N := 2) (torusPlaquettes 4 4) retainedBlock β
    continuous_fourOriginObservable.measurable abs_fourOriginObservable_le_one
    origin_dependsOn_retained_outside
  have hz (U : ConfigSpace 2 (Edge 4 4)) :
      fiberZ (torusPlaquettes 4 4) retainedBlock β U = Real.exp (-c) := by
    rw [← exp_neg_blockEffAction, hc U]
  simp only [hz] at h
  rw [integral_mul_const, h0, zero_mul] at h
  have hr : ∫ U, Real.exp (-β * wilsonGibbsAction (torusPlaquettes 4 4) U) *
      fourOriginObservable U ∂configMeasure 2 (Edge 4 4) = 0 := by
    rw [h]
    apply integral_congr_ae
    filter_upwards [] with U
    ring
  exact (ne_of_gt hpos) hr

example (U : ConfigSpace 2 (Edge 4 4)) :
    blockEffAction (torusPlaquettes 4 4) ∅ 1 U = wilsonGibbsAction (torusPlaquettes 4 4) U := by
  rw [blockEffAction_empty, one_mul]

example (β : ℝ) :
    ∫ U, fiberZ (torusPlaquettes 4 4) retainedBlock β U ∂configMeasure 2 (Edge 4 4) =
      partitionZ (configMeasure 2 (Edge 4 4)) (wilsonGibbsAction (torusPlaquettes 4 4)) β :=
  integral_fiberZ _ _ β

example : ¬ ∃ c : ℝ, ∀ U : ConfigSpace 2 (Edge 4 4),
    blockEffAction (torusPlaquettes 4 4) retainedBlock (1 / 2) U = c :=
  retained_blockEffAction_nonconstant (by norm_num)

example : DependsOn fourOriginObservable (retainedBlock : Set (Edge 4 4))ᶜ ∧
    ∫ U, fourOriginObservable U *
        Real.exp (-(-Real.log (partitionZ (configMeasure 2 (Edge 4 4))
          (wilsonGibbsAction (torusPlaquettes 4 4)) 1))) ∂configMeasure 2 (Edge 4 4) ≠
      ∫ U, fourOriginObservable U *
        Real.exp (-1 * wilsonGibbsAction (torusPlaquettes 4 4) U) ∂configMeasure 2 (Edge 4 4) :=
  const_mutant_fails_exactness one_pos

assert_no_sorry blockEffAction
assert_no_sorry integral_mul_fiberZ
assert_no_sorry integral_fiberZ
assert_no_sorry integral_wilsonGibbs_eq_effective
assert_no_sorry const_mutant_normalizes
assert_no_sorry const_mutant_fails_exactness
assert_no_sorry retained_blockEffAction_nonconstant
assert_no_sorry measurable_blockEffAction
assert_no_sorry blockEffAction_replace
assert_no_sorry exp_neg_blockEffAction
assert_no_sorry blockEffAction_empty
assert_no_sorry blockEffAction_univ
assert_no_sorry blockEffAction_zero_coupling
assert_no_sorry integrable_of_abs_le
assert_no_sorry origin_haar_zero_wilson_pos
assert_pure_kernel blockEffAction
assert_pure_kernel integrable_of_abs_le
assert_pure_kernel origin_haar_zero_wilson_pos
assert_pure_kernel measurable_blockEffAction
assert_pure_kernel blockEffAction_replace
assert_pure_kernel exp_neg_blockEffAction
assert_pure_kernel blockEffAction_empty
assert_pure_kernel blockEffAction_univ
assert_pure_kernel blockEffAction_zero_coupling
assert_pure_kernel integral_mul_fiberZ
assert_pure_kernel integral_fiberZ
assert_pure_kernel integral_wilsonGibbs_eq_effective
assert_pure_kernel const_mutant_normalizes
assert_pure_kernel const_mutant_fails_exactness
assert_pure_kernel retained_blockEffAction_nonconstant

end PhysProof.WilsonDecimationRG
