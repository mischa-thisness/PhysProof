import PhysProof.Foundations.Pregeometry.MyrheimMeyer4DSprinkling
import PhysProof.Foundations.Pregeometry.MyrheimMeyerPoissonConsistency
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! 4D Myrheim-Meyer Poisson Consistency — Spatial-Poisson 1/10 & 1/20 laws and 2D-vs-4D discrimination as density grows; flat 2D/4D diamonds only (no curvature), convergence in probability/mean, finite densities fluctuate. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace PhysProof.MyrheimMeyer4DPoissonConsistency

open PhysProof.Pregeometry.BenincasaDowkerFourDimensional (Event4)
open MyrheimMeyer4DSprinkling
open MyrheimMeyerTwoDimensional (Event)
open MyrheimMeyerDiamondTransport (Diamond)
open Pregeometry

section Definitions

def poissonLaw4 (D : Diamond4) (r : ℝ≥0) : Measure (ℕ × (ℕ → Event4)) :=
  PoissonSpatial.spatialLaw r D.law

scoped instance poissonLaw4_isProbabilityMeasure (D : Diamond4) (r : ℝ≥0) :
    IsProbabilityMeasure (poissonLaw4 D r) :=
  inferInstanceAs (IsProbabilityMeasure (PoissonSpatial.spatialLaw r D.law))

scoped instance regionVolume4_finite (D : Diamond4) :
    IsFiniteMeasure ((volume : Measure Event4).restrict D.region) :=
  ⟨by simpa only [Measure.restrict_apply_univ] using D.volume_region_ne_top.lt_top⟩

scoped instance regionVolume4_neZero (D : Diamond4) :
    NeZero ((volume : Measure Event4).restrict D.region) := by
  constructor
  intro h
  have hv := congrArg (fun μ : Measure Event4 => μ univ) h
  apply D.volume_region_ne_zero
  simpa using hv

scoped instance diamond4Law_noAtoms (D : Diamond4) : NullSingletonClass D.law := by
  constructor
  intro x
  have hsub : ({x} : Set Event4) ⊆ nullCone4 x := by
    intro z hz
    simp only [mem_singleton_iff] at hz
    subst hz
    simp [nullCone4]
  rw [Diamond4.law, smul_apply, Measure.restrict_apply (measurableSet_singleton x),
    measure_mono_null (inter_subset_left.trans hsub) (volume_nullCone4 x), smul_zero]

def intensity4 (D : Diamond4) (density : ℝ≥0) : ℝ≥0 :=
  density * ((volume : Measure Event4) D.region).toNNReal

def pairCount4 (ω : ℕ × (ℕ → Event4)) : ℝ :=
  causalCount4 (samplePrefix4 ω.1 ω.2)

def fraction4 (ω : ℕ × (ℕ → Event4)) : ℝ :=
  causalFraction4 (samplePrefix4 ω.1 ω.2)

def directedFraction4Poisson (ω : ℕ × (ℕ → Event4)) : ℝ :=
  directedFraction4 (samplePrefix4 ω.1 ω.2)

def deviationEvent4 (ε : ℝ) : Set (ℕ × (ℕ → Event4)) :=
  {ω | ε ≤ |fraction4 ω - 1 / 10|}

def directedDeviationEvent4 (ε : ℝ) : Set (ℕ × (ℕ → Event4)) :=
  {ω | ε ≤ |directedFraction4Poisson ω - 1 / 20|}

def sliceProbability4 (D : Diamond4) (ε : ℝ) (n : ℕ) : ℝ :=
  (PoissonSpatial.placementLaw D.law).real {ω | ε ≤ |prefixFraction4 n ω - 1 / 10|}

def boostedDiamond2 : Diamond :=
  ⟨(-1, 0), (4, 3), by simp only [MyrheimMeyerTwoDimensional.Chronological]; norm_num⟩

end Definitions

section PrivateHelpers

private theorem measurable_pairCount4 : Measurable pairCount4 := by
  apply measurable_from_prod_countable_right
  intro n
  exact (measurable_causalCount4 n).comp (measurable_samplePrefix4 n)

private theorem measurable_fraction4 : Measurable fraction4 := by
  apply measurable_from_prod_countable_right
  intro n
  exact (measurable_causalFraction4 n).comp (measurable_samplePrefix4 n)

private theorem measurable_deviationEvent4 (ε : ℝ) : MeasurableSet (deviationEvent4 ε) := by
  apply measurableSet_le measurable_const
  simpa only [Real.norm_eq_abs] using (measurable_fraction4.sub_const (1 / 10)).norm

private theorem pairCount4_nonneg (ω : ℕ × (ℕ → Event4)) : 0 ≤ pairCount4 ω :=
  causalCount4_nonneg (samplePrefix4 ω.1 ω.2)

private theorem pairCount4_le_square (ω : ℕ × (ℕ → Event4)) : pairCount4 ω ≤ (ω.1 : ℝ) ^ 2 := by
  unfold pairCount4 causalCount4
  calc
    _ ≤ ∑ _ ∈ (Finset.univ : Finset (Fin ω.1)).offDiag, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro ij _
      exact (pairScore4_bounds ij _).2
    _ = ((Finset.univ : Finset (Fin ω.1)).offDiag.card : ℝ) := by simp
    _ ≤ (ω.1 : ℝ) ^ 2 := by
      simp only [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
      have h := Nat.sub_le (ω.1 * ω.1) ω.1
      norm_cast
      simpa only [pow_two] using h

private theorem integrable_pairCount4_slice (D : Diamond4) (n : ℕ) :
    Integrable (fun x => pairCount4 (n, x)) (PoissonSpatial.placementLaw D.law) :=
  (samplePrefix4_preserving D n).integrable_comp_of_integrable
    ((causalCount4_memLp D n).integrable one_le_two)

private theorem expected_pairCount4_slice (D : Diamond4) (n : ℕ) :
    (∫ x, pairCount4 (n, x) ∂PoissonSpatial.placementLaw D.law) =
      (n : ℝ) * ((n : ℝ) - 1) / 20 := by
  rw [← expected_causalCount4 D n, ← (samplePrefix4_preserving D n).map_eq,
    integral_map_of_stronglyMeasurable (measurable_samplePrefix4 n)
      (measurable_causalCount4 n).stronglyMeasurable]
  rfl

private theorem pairCount4_integrable (D : Diamond4) (r : ℝ≥0) :
    Integrable pairCount4 (poissonLaw4 D r) := by
  apply ((MyrheimMeyerPoisson.integrable_size_square r).comp_fst
    (PoissonSpatial.placementLaw D.law)).mono_nonneg
    measurable_pairCount4.aestronglyMeasurable
  · exact Filter.Eventually.of_forall pairCount4_nonneg
  · exact Filter.Eventually.of_forall pairCount4_le_square

private theorem fraction4_small (ω : ℕ × (ℕ → Event4)) (h : ω.1 < 2) : fraction4 ω = 0 := by
  have hn : ω.1 = 0 ∨ ω.1 = 1 := by omega
  rcases hn with hn | hn <;> simp [fraction4, causalFraction4, hn]

private theorem fraction4_bounds (ω : ℕ × (ℕ → Event4)) : 0 ≤ fraction4 ω ∧ fraction4 ω ≤ 4 := by
  by_cases h : ω.1 < 2
  · rw [fraction4_small ω h]
    norm_num
  have hn : (2 : ℝ) ≤ ω.1 := by exact_mod_cast (by omega : 2 ≤ ω.1)
  have hd : 0 < (ω.1 : ℝ) * ((ω.1 : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  change 0 ≤ 2 / ((ω.1 : ℝ) * ((ω.1 : ℝ) - 1)) * pairCount4 ω ∧
    2 / ((ω.1 : ℝ) * ((ω.1 : ℝ) - 1)) * pairCount4 ω ≤ 4
  constructor
  · exact mul_nonneg (div_nonneg (by norm_num) hd.le) (pairCount4_nonneg ω)
  · rw [div_mul_eq_mul_div, div_le_iff₀ hd]
    have hc := pairCount4_le_square ω
    nlinarith

private theorem fraction4_integrable_product (D : Diamond4) (ν : Measure ℕ) [IsFiniteMeasure ν] :
    Integrable fraction4 (ν.prod (PoissonSpatial.placementLaw D.law)) := by
  apply (integrable_const (4 : ℝ)).mono' measurable_fraction4.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (fraction4_bounds ω).1]
    exact (fraction4_bounds ω).2

private theorem expected_fraction4_slice (D : Diamond4) (n : ℕ) (hn : 2 ≤ n) :
    (∫ x, fraction4 (n, x) ∂PoissonSpatial.placementLaw D.law) = 1 / 10 := by
  simp only [fraction4, causalFraction4]
  rw [integral_const_mul]
  change 2 / ((n : ℝ) * ((n : ℝ) - 1)) *
    (∫ x, pairCount4 (n, x) ∂PoissonSpatial.placementLaw D.law) = _
  rw [expected_pairCount4_slice]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (n : ℝ) ≠ 0 := by linarith
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp [h0, h1]
  ring

private theorem expected_fraction4_slice_all (D : Diamond4) (n : ℕ) :
    (∫ x, fraction4 (n, x) ∂PoissonSpatial.placementLaw D.law) =
      (Ici (2 : ℕ)).indicator (fun _ => (1 : ℝ) / 10) n := by
  by_cases h : 2 ≤ n
  · rw [Set.indicator_of_mem (show n ∈ Ici 2 from h)]
    exact expected_fraction4_slice D n h
  · rw [Set.indicator_of_notMem (show n ∉ Ici 2 from h)]
    have hz : ∀ x : ℕ → Event4, fraction4 (n, x) = 0 := fun x => fraction4_small _ (by omega)
    simp_rw [hz]
    simp

private theorem conditional_size_set_law4 (D : Diamond4) (r : ℝ≥0) (S : Set ℕ) :
    ProbabilityTheory.cond (poissonLaw4 D r) (S ×ˢ (univ : Set (ℕ → Event4))) =
      (ProbabilityTheory.cond (poissonMeasure r) S).prod (PoissonSpatial.placementLaw D.law) := by
  simp only [ProbabilityTheory.cond, poissonLaw4, PoissonSpatial.spatialLaw,
    Measure.prod_prod, measure_univ, mul_one, ← Measure.prod_restrict,
    Measure.restrict_univ, Measure.prod_smul_left]

private theorem placement4_mem_region_ae (D : Diamond4) : ∀ᵐ p ∂D.law, p ∈ D.region := by
  apply (mem_ae_iff_prob_eq_one D.measurableSet_region).mpr
  rw [Diamond4.law, smul_apply, Measure.restrict_apply D.measurableSet_region, inter_self,
    smul_eq_mul, ENNReal.inv_mul_cancel D.volume_region_ne_zero D.volume_region_ne_top]

private theorem sliceProbability4_bounds (D : Diamond4) (ε : ℝ) (n : ℕ) :
    0 ≤ sliceProbability4 D ε n ∧ sliceProbability4 D ε n ≤ 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

private theorem sliceProbability4_integrable (D : Diamond4) (ε : ℝ) (r : ℝ≥0) :
    Integrable (sliceProbability4 D ε) (poissonMeasure r) := by
  apply (integrable_const (1 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
  exact ae_of_all _ fun n => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sliceProbability4_bounds D ε n).1]
    exact (sliceProbability4_bounds D ε n).2

end PrivateHelpers

section SpatialPoissonLawAndMoments

theorem fraction4_eq_two_mul_directedFraction4Poisson (ω : ℕ × (ℕ → Event4)) :
    fraction4 ω = 2 * directedFraction4Poisson ω :=
  causalFraction4_eq_two_mul_directedFraction4 (samplePrefix4 ω.1 ω.2)

theorem directedDeviationEvent4_eq (ε : ℝ) :
    directedDeviationEvent4 ε = deviationEvent4 (2 * ε) := by
  ext ω
  simp only [directedDeviationEvent4, deviationEvent4, mem_ofPred_eq,
    fraction4_eq_two_mul_directedFraction4Poisson]
  have h : |2 * directedFraction4Poisson ω - 1 / 10| =
      2 * |directedFraction4Poisson ω - 1 / 20| := by
    rw [show (2 * directedFraction4Poisson ω - 1 / 10 : ℝ) =
        2 * (directedFraction4Poisson ω - 1 / 20) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [h]
  constructor <;> intro hle <;> linarith

theorem intensity4_coe (D : Diamond4) (density : ℝ≥0) :
    (intensity4 D density : ℝ) = (density : ℝ) * (Real.pi * D.properTime ^ 4 / 24) := by
  rw [intensity4, NNReal.coe_mul]
  change (density : ℝ) * ((volume : Measure Event4) D.region).toReal = _
  rw [← measureReal_def, D.volume_real_region]

theorem intensity4_pos (D : Diamond4) {density : ℝ≥0} (hd : 0 < density) :
    0 < intensity4 D density :=
  mul_pos hd (ENNReal.toNNReal_pos D.volume_region_ne_zero D.volume_region_ne_top)

theorem intensity4_tendsto (D : Diamond4) : Tendsto (intensity4 D) atTop atTop := by
  apply NNReal.tendsto_coe_atTop.mp
  have hv : 0 < (((volume : Measure Event4) D.region).toNNReal : ℝ) :=
    ENNReal.toNNReal_pos D.volume_region_ne_zero D.volume_region_ne_top
  have h := (NNReal.tendsto_coe_atTop.mpr
    (tendsto_id : Tendsto (id : ℝ≥0 → ℝ≥0) atTop atTop)).const_mul_atTop hv
  simpa only [intensity4, NNReal.coe_mul, mul_comm] using! h

theorem poissonLaw4_eq_finiteVolume (D : Diamond4) (density : ℝ≥0) :
    poissonLaw4 D (intensity4 D density) =
      PoissonSpatial.finiteVolumeLaw density ((volume : Measure Event4).restrict D.region) := by
  simp only [poissonLaw4, PoissonSpatial.finiteVolumeLaw, Measure.restrict_apply_univ,
    intensity4, Diamond4.law]

theorem size_probability4 (D : Diamond4) (r : ℝ≥0) (n : ℕ) :
    poissonLaw4 D r ({n} ×ˢ (univ : Set (ℕ → Event4))) = poissonMeasure r {n} := by
  simp [poissonLaw4, PoissonSpatial.spatialLaw, Measure.prod_prod]

theorem conditional_size_law4 (D : Diamond4) {r : ℝ≥0} (hr : 0 < r) (n : ℕ) :
    ProbabilityTheory.cond (poissonLaw4 D r) ({n} ×ˢ (univ : Set (ℕ → Event4))) =
      (Measure.dirac n).prod (PoissonSpatial.placementLaw D.law) := by
  have hp : poissonMeasure r {n} ≠ 0 := by
    have h := poissonMeasure_real_singleton_pos n hr
    exact ne_of_gt (ENNReal.toReal_pos_iff.mp h).1
  rw [ProbabilityTheory.cond, size_probability4 D, poissonLaw4, PoissonSpatial.spatialLaw,
    ← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_singleton,
    Measure.prod_smul_left, smul_smul, ENNReal.inv_mul_cancel hp (measure_ne_top _ _), one_smul]

theorem expected_size4 (D : Diamond4) (r : ℝ≥0) :
    (∫ ω, (ω.1 : ℝ) ∂poissonLaw4 D r) = (r : ℝ) := by
  have hint : Integrable (fun ω : ℕ × (ℕ → Event4) => (ω.1 : ℝ)) (poissonLaw4 D r) :=
    (PoissonCount.integrable_count r).comp_fst (PoissonSpatial.placementLaw D.law)
  rw [poissonLaw4, PoissonSpatial.spatialLaw, integral_prod _ hint]
  simp only [integral_const, probReal_univ, one_smul]
  exact PoissonCount.integral_count r

theorem variance_size4 (D : Diamond4) (r : ℝ≥0) :
    Var[fun ω : ℕ × (ℕ → Event4) => (ω.1 : ℝ); poissonLaw4 D r] = (r : ℝ) := by
  have hm : Measurable (fun ω : ℕ × (ℕ → Event4) => (ω.1 : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp measurable_fst
  rw [variance_eq_integral hm.aemeasurable, expected_size4 D r]
  have hint : Integrable (fun ω : ℕ × (ℕ → Event4) => ((ω.1 : ℝ) - (r : ℝ)) ^ 2)
      (poissonLaw4 D r) :=
    (PoissonCount.integrable_centeredSquare r).comp_fst (PoissonSpatial.placementLaw D.law)
  rw [poissonLaw4, PoissonSpatial.spatialLaw, integral_prod _ hint]
  simp only [integral_const, probReal_univ, one_smul]
  exact PoissonCount.integral_centeredSquare r

theorem expected_region_count4 (D : Diamond4) (density : ℝ≥0) (A : Set Event4)
    (hA : MeasurableSet A) :
    (∫ ω, PoissonSpatial.countIn A ω ∂poissonLaw4 D (intensity4 D density)) =
      (density : ℝ) * (volume : Measure Event4).real (A ∩ D.region) := by
  rw [poissonLaw4_eq_finiteVolume, PoissonSpatial.expected_count_volume density _ A hA]
  simp only [measureReal_def, Measure.restrict_apply hA]

theorem retained_mem_region_ae4 (D : Diamond4) (r : ℝ≥0) :
    ∀ᵐ ω ∂poissonLaw4 D r, ∀ i : Fin ω.1, ω.2 i ∈ D.region := by
  have hi : ∀ i : ℕ, ∀ᵐ x ∂PoissonSpatial.placementLaw D.law, x i ∈ D.region := fun i =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => D.law) i).quasiMeasurePreserving.ae
      (placement4_mem_region_ae D)
  have hall : ∀ᵐ x ∂PoissonSpatial.placementLaw D.law, ∀ i : ℕ, x i ∈ D.region :=
    ae_all_iff.mpr hi
  have h := (Measure.quasiMeasurePreserving_snd (μ := poissonMeasure r)).ae hall
  filter_upwards [h] with ω hω i
  exact hω i

theorem retained_injective_ae4 (D : Diamond4) (r : ℝ≥0) :
    ∀ᵐ ω ∂poissonLaw4 D r, Function.Injective (samplePrefix4 ω.1 ω.2) :=
  PoissonSpatial.spatialLaw_ae_noCollisions r D.law

theorem expected_pairCount4 (D : Diamond4) (r : ℝ≥0) :
    (∫ ω, pairCount4 ω ∂poissonLaw4 D r) = (r : ℝ) ^ 2 / 20 := by
  rw [poissonLaw4, PoissonSpatial.spatialLaw, integral_prod _ (pairCount4_integrable D r)]
  simp_rw [expected_pairCount4_slice]
  rw [integral_div, integral_poissonMeasure]
  have h := (PoissonCount.hasSum_factorialSecondMoment r).tsum_eq
  simpa only [smul_eq_mul, mul_assoc] using congrArg (fun x : ℝ => x / 20) h

theorem expected_fraction4 (D : Diamond4) (r : ℝ≥0) :
    (∫ ω, fraction4 ω ∂poissonLaw4 D r) = (1 - Real.exp (-(r : ℝ)) * (1 + r)) / 10 := by
  rw [poissonLaw4, PoissonSpatial.spatialLaw,
    integral_prod _ (fraction4_integrable_product D (poissonMeasure r))]
  simp_rw [expected_fraction4_slice_all]
  rw [integral_indicator measurableSet_Ici, setIntegral_const]
  simp only [measureReal_def, smul_eq_mul]
  have htail := MyrheimMeyerPoisson.size_tail_real r
  rw [measureReal_def] at htail
  rw [htail]
  ring

theorem expected_directedFraction4Poisson (D : Diamond4) (r : ℝ≥0) :
    (∫ ω, directedFraction4Poisson ω ∂poissonLaw4 D r) =
      (1 - Real.exp (-(r : ℝ)) * (1 + r)) / 20 := by
  have heq : directedFraction4Poisson = fun ω => fraction4 ω / 2 := by
    funext ω
    linarith [fraction4_eq_two_mul_directedFraction4Poisson ω]
  rw [heq, integral_div, expected_fraction4 D r]
  ring

theorem expected_fraction4_conditioned (D : Diamond4) {r : ℝ≥0} (hr : 0 < r) :
    (∫ ω, fraction4 ω ∂ProbabilityTheory.cond (poissonLaw4 D r)
      (Ici 2 ×ˢ (univ : Set (ℕ → Event4)))) = 1 / 10 := by
  rw [conditional_size_set_law4]
  let ν := ProbabilityTheory.cond (poissonMeasure r) (Ici 2)
  let : IsProbabilityMeasure ν := cond_isProbabilityMeasure (MyrheimMeyerPoisson.size_tail_pos hr)
  rw [integral_prod _ (fraction4_integrable_product D ν)]
  have he : ∀ᵐ n ∂ν,
      (∫ x, fraction4 (n, x) ∂PoissonSpatial.placementLaw D.law) = (1 : ℝ) / 10 := by
    filter_upwards [ae_cond_mem (μ := poissonMeasure r) measurableSet_Ici] with n hn
    exact expected_fraction4_slice D n hn
  rw [integral_congr_ae he]
  simp

theorem expected_directedFraction4Poisson_conditioned (D : Diamond4) {r : ℝ≥0} (hr : 0 < r) :
    (∫ ω, directedFraction4Poisson ω ∂ProbabilityTheory.cond (poissonLaw4 D r)
      (Ici 2 ×ˢ (univ : Set (ℕ → Event4)))) = 1 / 20 := by
  have heq : directedFraction4Poisson = fun ω => fraction4 ω / 2 := by
    funext ω
    linarith [fraction4_eq_two_mul_directedFraction4Poisson ω]
  rw [heq, integral_div, expected_fraction4_conditioned D hr]
  norm_num

theorem expected_fraction4_given_size (D : Diamond4) {r : ℝ≥0} (hr : 0 < r)
    (n : ℕ) (hn : 2 ≤ n) :
    (∫ ω, fraction4 ω ∂ProbabilityTheory.cond (poissonLaw4 D r)
      ({n} ×ˢ (univ : Set (ℕ → Event4)))) = 1 / 10 := by
  rw [conditional_size_law4 D hr, Measure.dirac_prod,
    integral_map_of_stronglyMeasurable (by fun_prop) measurable_fraction4.stronglyMeasurable]
  exact expected_fraction4_slice D n hn

theorem expected_directedFraction4Poisson_given_size (D : Diamond4) {r : ℝ≥0} (hr : 0 < r)
    (n : ℕ) (hn : 2 ≤ n) :
    (∫ ω, directedFraction4Poisson ω ∂ProbabilityTheory.cond (poissonLaw4 D r)
      ({n} ×ˢ (univ : Set (ℕ → Event4)))) = 1 / 20 := by
  have heq : directedFraction4Poisson = fun ω => fraction4 ω / 2 := by
    funext ω
    linarith [fraction4_eq_two_mul_directedFraction4Poisson ω]
  rw [heq, integral_div, expected_fraction4_given_size D hr n hn]
  norm_num

end SpatialPoissonLawAndMoments

section PoissonConsistency4D

theorem deviation_probability_mixture4 (D : Diamond4) (r : ℝ≥0) (ε : ℝ) :
    (poissonLaw4 D r).real (deviationEvent4 ε) =
      ∫ n, sliceProbability4 D ε n ∂poissonMeasure r := by
  have hm := measurable_deviationEvent4 ε
  have hi : Integrable ((deviationEvent4 ε).indicator (fun _ => (1 : ℝ))) (poissonLaw4 D r) :=
    (integrable_const _).indicator hm
  have hind : (∫ ω, (deviationEvent4 ε).indicator (fun _ => (1 : ℝ)) ω ∂poissonLaw4 D r) =
      (poissonLaw4 D r).real (deviationEvent4 ε) := by
    simpa only [smul_eq_mul, mul_one] using
      integral_indicator_const (μ := poissonLaw4 D r) (1 : ℝ) hm
  rw [← hind, poissonLaw4, PoissonSpatial.spatialLaw, integral_prod _ hi]
  congr 1
  ext n
  have hs : MeasurableSet {ω : ℕ → Event4 | ε ≤ |prefixFraction4 n ω - 1 / 10|} := by
    apply measurableSet_le measurable_const
    have hmp : Measurable (prefixFraction4 n) :=
      (measurable_causalFraction4 n).comp (measurable_samplePrefix4 n)
    simpa only [Real.norm_eq_abs] using (hmp.sub_const (1 / 10)).norm
  simpa only [smul_eq_mul, mul_one] using!
    integral_indicator_const (μ := PoissonSpatial.placementLaw D.law) (1 : ℝ) hs

theorem deviation_probability_cutoff4 (D : Diamond4) (r : ℝ≥0) (ε : ℝ) (hε : 0 < ε)
    (K : ℕ) (hK : 2 ≤ K) :
    (poissonLaw4 D r).real (deviationEvent4 ε) ≤
      (poissonMeasure r).real {n | n < K} + (8 / (5 * (K : ℝ))) / ε ^ 2 := by
  classical
  rw [deviation_probability_mixture4]
  have hm : MeasurableSet {n : ℕ | n < K} := measurableSet_lt measurable_id measurable_const
  calc
    _ ≤ ∫ n : ℕ, {n : ℕ | n < K}.indicator (fun _ => (1 : ℝ)) n +
        (8 / (5 * (K : ℝ))) / ε ^ 2 ∂poissonMeasure r := by
      apply integral_mono (sliceProbability4_integrable D ε r)
        (((integrable_const (1 : ℝ)).indicator hm).add (integrable_const _))
      intro n
      change sliceProbability4 D ε n ≤
        {n : ℕ | n < K}.indicator (fun _ => (1 : ℝ)) n + (8 / (5 * (K : ℝ))) / ε ^ 2
      by_cases hn : n < K
      · rw [Set.indicator_of_mem (show n ∈ {n : ℕ | n < K} from hn)]
        exact (sliceProbability4_bounds D ε n).2.trans (le_add_of_nonneg_right (by positivity))
      · rw [Set.indicator_of_notMem (show n ∉ {n : ℕ | n < K} from hn), zero_add]
        have hKn : K ≤ n := by omega
        calc
          sliceProbability4 D ε n ≤ (8 / (5 * (n : ℝ))) / ε ^ 2 := by
            rw [sliceProbability4, prefixFraction4_deviation_law]
            exact causalFraction4_deviation_bound D n (hK.trans hKn) ε hε
          _ ≤ (8 / (5 * (K : ℝ))) / ε ^ 2 := by
            gcongr
    _ = _ := by
      rw [integral_add ((integrable_const (1 : ℝ)).indicator hm) (integrable_const _),
        integral_indicator_const (1 : ℝ) hm, integral_const]
      simp

theorem directed_deviation_probability_cutoff4 (D : Diamond4) (r : ℝ≥0) (ε : ℝ) (hε : 0 < ε)
    (K : ℕ) (hK : 2 ≤ K) :
    (poissonLaw4 D r).real (directedDeviationEvent4 ε) ≤
      (poissonMeasure r).real {n | n < K} + (2 / (5 * (K : ℝ))) / ε ^ 2 := by
  rw [directedDeviationEvent4_eq]
  have h := deviation_probability_cutoff4 D r (2 * ε) (by positivity) K hK
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hK)
  have hcalc : (8 / (5 * (K : ℝ))) / (2 * ε) ^ 2 = (2 / (5 * (K : ℝ))) / ε ^ 2 := by
    field_simp [hKpos.ne', hε.ne']
    ring
  rwa [hcalc] at h

theorem deviation_probability_tendsto4 (D : Diamond4) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun r : ℝ≥0 => (poissonLaw4 D r).real (deviationEvent4 ε)) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun _ => ha.trans_le measureReal_nonneg
  · intro b hb
    have hKlim : Tendsto (fun K : ℕ => (8 / (5 * (K : ℝ))) / ε ^ 2) atTop (𝓝 0) := by
      have h5 : Tendsto (fun K : ℕ => 5 * (K : ℝ)) atTop atTop :=
        (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num)
      simpa only [zero_div] using (tendsto_const_nhds.div_atTop h5).div_const (ε ^ 2)
    obtain ⟨K, hK, hKb⟩ := ((eventually_ge_atTop 2).and
      (hKlim (gt_mem_nhds (half_pos hb)))).exists
    filter_upwards [MyrheimMeyerPoissonConsistency.lower_tail_tendsto_zero K
      (gt_mem_nhds (half_pos hb))] with r hr
    dsimp at hr hKb
    have hbound := deviation_probability_cutoff4 D r ε hε K hK
    linarith

theorem finiteVolume_deviation_probability_tendsto4 (D : Diamond4) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun density : ℝ≥0 =>
      (PoissonSpatial.finiteVolumeLaw density
        ((volume : Measure Event4).restrict D.region)).real (deviationEvent4 ε))
      atTop (𝓝 0) := by
  simp_rw [← poissonLaw4_eq_finiteVolume D]
  exact (deviation_probability_tendsto4 D ε hε).comp (intensity4_tendsto D)

theorem directed_deviation_probability_tendsto4 (D : Diamond4) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun r : ℝ≥0 => (poissonLaw4 D r).real (directedDeviationEvent4 ε)) atTop (𝓝 0) := by
  simp_rw [directedDeviationEvent4_eq]
  exact deviation_probability_tendsto4 D (2 * ε) (by positivity)

theorem finiteVolume_directed_deviation_probability_tendsto4 (D : Diamond4) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun density : ℝ≥0 =>
      (PoissonSpatial.finiteVolumeLaw density
        ((volume : Measure Event4).restrict D.region)).real (directedDeviationEvent4 ε))
      atTop (𝓝 0) := by
  simp_rw [directedDeviationEvent4_eq]
  exact finiteVolume_deviation_probability_tendsto4 D (2 * ε) (by positivity)

theorem mean_fraction4_tendsto (D : Diamond4) :
    Tendsto (fun r : ℝ≥0 => ∫ ω, fraction4 ω ∂poissonLaw4 D r) atTop (𝓝 (1 / 10 : ℝ)) := by
  have hco : Tendsto (fun r : ℝ≥0 => (r : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp hco
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hco
  have h := ((h0.add h1).const_sub 1).div_const 10
  norm_num only [pow_zero, one_mul, pow_one, zero_add, sub_zero] at h
  apply h.congr'
  exact Eventually.of_forall fun r => by
    dsimp
    rw [expected_fraction4]
    ring

theorem density_mean_fraction4_tendsto (D : Diamond4) :
    Tendsto (fun density : ℝ≥0 =>
      ∫ ω, fraction4 ω ∂poissonLaw4 D (intensity4 D density)) atTop (𝓝 (1 / 10 : ℝ)) :=
  (mean_fraction4_tendsto D).comp (intensity4_tendsto D)

theorem finiteVolume_mean_fraction4_tendsto (D : Diamond4) :
    Tendsto (fun density : ℝ≥0 =>
      ∫ ω, fraction4 ω ∂PoissonSpatial.finiteVolumeLaw density
        ((volume : Measure Event4).restrict D.region))
      atTop (𝓝 (1 / 10 : ℝ)) := by
  simp_rw [← poissonLaw4_eq_finiteVolume D]
  exact density_mean_fraction4_tendsto D

theorem mean_directedFraction4Poisson_tendsto (D : Diamond4) :
    Tendsto (fun r : ℝ≥0 => ∫ ω, directedFraction4Poisson ω ∂poissonLaw4 D r)
      atTop (𝓝 (1 / 20 : ℝ)) := by
  have h := (mean_fraction4_tendsto D).div_const 2
  norm_num only [div_div] at h
  apply h.congr
  intro r
  rw [expected_fraction4 D r, expected_directedFraction4Poisson D r]
  ring

theorem density_mean_directedFraction4Poisson_tendsto (D : Diamond4) :
    Tendsto (fun density : ℝ≥0 =>
      ∫ ω, directedFraction4Poisson ω ∂poissonLaw4 D (intensity4 D density))
      atTop (𝓝 (1 / 20 : ℝ)) :=
  (mean_directedFraction4Poisson_tendsto D).comp (intensity4_tendsto D)

theorem finiteVolume_mean_directedFraction4Poisson_tendsto (D : Diamond4) :
    Tendsto (fun density : ℝ≥0 =>
      ∫ ω, directedFraction4Poisson ω ∂PoissonSpatial.finiteVolumeLaw density
        ((volume : Measure Event4).restrict D.region))
      atTop (𝓝 (1 / 20 : ℝ)) := by
  simp_rw [← poissonLaw4_eq_finiteVolume D]
  exact density_mean_directedFraction4Poisson_tendsto D

end PoissonConsistency4D

section DimensionDiscrimination2Dvs4D

theorem poisson_misclassify_4D_as_2D_tendsto (D4 : Diamond4) {τ : ℝ} (hlo : (1 : ℝ) / 10 < τ) :
    Tendsto (fun density : ℝ≥0 =>
      (PoissonSpatial.finiteVolumeLaw density
        ((volume : Measure Event4).restrict D4.region)).real {ω | τ ≤ fraction4 ω})
      atTop (𝓝 0) := by
  have hsub : {ω : ℕ × (ℕ → Event4) | τ ≤ fraction4 ω} ⊆ deviationEvent4 (τ - 1 / 10) := by
    intro ω hω
    change τ ≤ fraction4 ω at hω
    change τ - 1 / 10 ≤ |fraction4 ω - 1 / 10|
    rw [abs_of_nonneg (by linarith)]
    linarith
  exact squeeze_zero (fun _ => measureReal_nonneg) (fun _ => measureReal_mono hsub)
    (finiteVolume_deviation_probability_tendsto4 D4 (τ - 1 / 10) (by linarith))

theorem poisson_misclassify_2D_as_4D_tendsto (D2 : Diamond) {τ : ℝ} (hhi : τ < (1 : ℝ) / 2) :
    Tendsto (fun density : ℝ≥0 =>
      (PoissonSpatial.finiteVolumeLaw density
        ((volume : Measure Event).restrict D2.region)).real
          {ω | MyrheimMeyerPoisson.fraction ω ≤ τ})
      atTop (𝓝 0) := by
  have hsub : {ω : ℕ × (ℕ → Event) | MyrheimMeyerPoisson.fraction ω ≤ τ} ⊆
      MyrheimMeyerPoissonConsistency.deviationEvent (1 / 2 - τ) := by
    intro ω hω
    change MyrheimMeyerPoisson.fraction ω ≤ τ at hω
    change 1 / 2 - τ ≤ |MyrheimMeyerPoisson.fraction ω - 1 / 2|
    rw [abs_of_nonpos (by linarith)]
    linarith
  exact squeeze_zero (fun _ => measureReal_nonneg) (fun _ => measureReal_mono hsub)
    (MyrheimMeyerPoissonConsistency.finiteVolume_deviation_probability_tendsto D2
      (1 / 2 - τ) (by linarith))

theorem poisson_dimension_discrimination_2d_vs_4d (D2 : Diamond) (D4 : Diamond4)
    {τ : ℝ} (hlo : (1 : ℝ) / 10 < τ) (hhi : τ < (1 : ℝ) / 2) :
    Tendsto (fun density : ℝ≥0 =>
      (PoissonSpatial.finiteVolumeLaw density
        ((volume : Measure Event4).restrict D4.region)).real {ω | τ ≤ fraction4 ω})
      atTop (𝓝 0) ∧
    Tendsto (fun density : ℝ≥0 =>
      (PoissonSpatial.finiteVolumeLaw density
        ((volume : Measure Event).restrict D2.region)).real
          {ω | MyrheimMeyerPoisson.fraction ω ≤ τ})
      atTop (𝓝 0) ∧
    Tendsto (fun density : ℝ≥0 =>
      (PoissonSpatial.finiteVolumeLaw density
        ((volume : Measure Event4).restrict D4.region)).real {ω | τ ≤ fraction4 ω} +
      (PoissonSpatial.finiteVolumeLaw density
        ((volume : Measure Event).restrict D2.region)).real
          {ω | MyrheimMeyerPoisson.fraction ω ≤ τ})
      atTop (𝓝 0) := by
  have h4 := poisson_misclassify_4D_as_2D_tendsto D4 hlo
  have h2 := poisson_misclassify_2D_as_4D_tendsto D2 hhi
  refine ⟨h4, h2, ?_⟩
  simpa only [add_zero] using h4.add h2

theorem poisson_dimension_discrimination_2d_vs_4d_midpoint (D2 : Diamond) (D4 : Diamond4) :
    Tendsto (fun density : ℝ≥0 =>
      (PoissonSpatial.finiteVolumeLaw density
        ((volume : Measure Event4).restrict D4.region)).real
          {ω | (3 : ℝ) / 10 ≤ fraction4 ω})
      atTop (𝓝 0) ∧
    Tendsto (fun density : ℝ≥0 =>
      (PoissonSpatial.finiteVolumeLaw density
        ((volume : Measure Event).restrict D2.region)).real
          {ω | MyrheimMeyerPoisson.fraction ω ≤ (3 : ℝ) / 10})
      atTop (𝓝 0) :=
  let h := poisson_dimension_discrimination_2d_vs_4d D2 D4 (τ := (3 : ℝ) / 10)
    (by norm_num) (by norm_num)
  ⟨h.1, h.2.1⟩

theorem poisson_dimension_discrimination_2d_vs_4d_cutoff (D2 : Diamond) (D4 : Diamond4)
    (density : ℝ≥0) (K : ℕ) (hK : 2 ≤ K) :
    (PoissonSpatial.finiteVolumeLaw density
      ((volume : Measure Event4).restrict D4.region)).real
        {ω | (3 : ℝ) / 10 ≤ fraction4 ω} ≤
      (poissonMeasure (intensity4 D4 density)).real {n | n < K} + 40 / (K : ℝ) ∧
    (PoissonSpatial.finiteVolumeLaw density
      ((volume : Measure Event).restrict D2.region)).real
        {ω | MyrheimMeyerPoisson.fraction ω ≤ (3 : ℝ) / 10} ≤
      (poissonMeasure (MyrheimMeyerPoisson.intensity D2 density)).real {n | n < K} +
        1600 / (K : ℝ) := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hK)
  constructor
  · rw [← poissonLaw4_eq_finiteVolume D4 density]
    have hsub : {ω : ℕ × (ℕ → Event4) | (3 : ℝ) / 10 ≤ fraction4 ω} ⊆
        deviationEvent4 (1 / 5) := by
      intro ω hω
      change (3 : ℝ) / 10 ≤ fraction4 ω at hω
      change (1 : ℝ) / 5 ≤ |fraction4 ω - 1 / 10|
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hcut := deviation_probability_cutoff4 D4 (intensity4 D4 density)
      (1 / 5) (by norm_num) K hK
    have hcalc : (8 / (5 * (K : ℝ))) / ((1 : ℝ) / 5) ^ 2 = 40 / (K : ℝ) := by
      field_simp [hKpos.ne']
      ring
    rw [hcalc] at hcut
    exact (measureReal_mono hsub).trans hcut
  · rw [← MyrheimMeyerPoisson.poissonLaw_eq_finiteVolume D2 density]
    have hsub : {ω : ℕ × (ℕ → Event) | MyrheimMeyerPoisson.fraction ω ≤ (3 : ℝ) / 10} ⊆
        MyrheimMeyerPoissonConsistency.deviationEvent (1 / 5) := by
      intro ω hω
      change MyrheimMeyerPoisson.fraction ω ≤ (3 : ℝ) / 10 at hω
      change (1 : ℝ) / 5 ≤ |MyrheimMeyerPoisson.fraction ω - 1 / 2|
      rw [abs_of_nonpos (by linarith)]
      linarith
    have hcut := MyrheimMeyerPoissonConsistency.deviation_probability_cutoff D2
      (MyrheimMeyerPoisson.intensity D2 density) (1 / 5) (by norm_num) K hK
    have hcalc : (64 / (K : ℝ)) / ((1 : ℝ) / 5) ^ 2 = 1600 / (K : ℝ) := by
      field_simp [hKpos.ne']
      ring
    rw [hcalc] at hcut
    exact (measureReal_mono hsub).trans hcut

theorem poisson_threshold_below_tenth_fails_4D (D4 : Diamond4) {τ : ℝ} (hlo : τ < (1 : ℝ) / 10) :
    Tendsto (fun density : ℝ≥0 =>
      (PoissonSpatial.finiteVolumeLaw density
        ((volume : Measure Event4).restrict D4.region)).real {ω | τ ≤ fraction4 ω})
      atTop (𝓝 1) := by
  have hm : MeasurableSet {ω : ℕ × (ℕ → Event4) | fraction4 ω < τ} :=
    measurableSet_lt measurable_fraction4 measurable_const
  have hcompl : {ω : ℕ × (ℕ → Event4) | τ ≤ fraction4 ω} =
      {ω : ℕ × (ℕ → Event4) | fraction4 ω < τ}ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_compl_iff, not_lt]
  have hsub : {ω : ℕ × (ℕ → Event4) | fraction4 ω < τ} ⊆ deviationEvent4 (1 / 10 - τ) := by
    intro ω hω
    change fraction4 ω < τ at hω
    change 1 / 10 - τ ≤ |fraction4 ω - 1 / 10|
    rw [abs_of_neg (by linarith)]
    linarith
  have hzero : Tendsto (fun density : ℝ≥0 =>
      (PoissonSpatial.finiteVolumeLaw density
        ((volume : Measure Event4).restrict D4.region)).real {ω | fraction4 ω < τ})
      atTop (𝓝 0) :=
    squeeze_zero (fun _ => measureReal_nonneg) (fun _ => measureReal_mono hsub)
      (finiteVolume_deviation_probability_tendsto4 D4 (1 / 10 - τ) (by linarith))
  have h1 := hzero.const_sub 1
  norm_num only [sub_zero] at h1
  apply h1.congr
  intro density
  rw [hcompl, measureReal_compl hm, probReal_univ]

theorem poisson_threshold_above_half_fails_2D (D2 : Diamond) {τ : ℝ} (hhi : (1 : ℝ) / 2 < τ) :
    Tendsto (fun density : ℝ≥0 =>
      (PoissonSpatial.finiteVolumeLaw density
        ((volume : Measure Event).restrict D2.region)).real
          {ω | MyrheimMeyerPoisson.fraction ω ≤ τ})
      atTop (𝓝 1) := by
  have hm : MeasurableSet {ω : ℕ × (ℕ → Event) | τ < MyrheimMeyerPoisson.fraction ω} :=
    measurableSet_lt measurable_const MyrheimMeyerPoisson.measurable_fraction
  have hcompl : {ω : ℕ × (ℕ → Event) | MyrheimMeyerPoisson.fraction ω ≤ τ} =
      {ω : ℕ × (ℕ → Event) | τ < MyrheimMeyerPoisson.fraction ω}ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_compl_iff, not_lt]
  have hsub : {ω : ℕ × (ℕ → Event) | τ < MyrheimMeyerPoisson.fraction ω} ⊆
      MyrheimMeyerPoissonConsistency.deviationEvent (τ - 1 / 2) := by
    intro ω hω
    change τ < MyrheimMeyerPoisson.fraction ω at hω
    change τ - 1 / 2 ≤ |MyrheimMeyerPoisson.fraction ω - 1 / 2|
    rw [abs_of_pos (by linarith)]
    linarith
  have hzero : Tendsto (fun density : ℝ≥0 =>
      (PoissonSpatial.finiteVolumeLaw density
        ((volume : Measure Event).restrict D2.region)).real
          {ω | τ < MyrheimMeyerPoisson.fraction ω})
      atTop (𝓝 0) :=
    squeeze_zero (fun _ => measureReal_nonneg) (fun _ => measureReal_mono hsub)
      (MyrheimMeyerPoissonConsistency.finiteVolume_deviation_probability_tendsto D2
        (τ - 1 / 2) (by linarith))
  have h1 := hzero.const_sub 1
  norm_num only [sub_zero] at h1
  apply h1.congr
  intro density
  rw [hcompl, measureReal_compl hm, probReal_univ]

end DimensionDiscrimination2Dvs4D

section ControlsAndWitnesses

theorem empty_sample_deviation_bound_4D (D : Diamond4) (r : ℝ≥0) :
    Real.exp (-(r : ℝ)) ≤ (poissonLaw4 D r).real (deviationEvent4 (1 / 20)) := by
  have hs : ({0} ×ˢ (univ : Set (ℕ → Event4))) ⊆ deviationEvent4 (1 / 20) := by
    rintro ⟨n, x⟩ ⟨hn, _⟩
    have hn0 : n = 0 := hn
    subst n
    change (1 / 20 : ℝ) ≤ |fraction4 (0, x) - 1 / 10|
    rw [fraction4_small (0, x) (by norm_num)]
    norm_num
  calc
    Real.exp (-(r : ℝ)) = (poissonLaw4 D r).real ({0} ×ˢ (univ : Set (ℕ → Event4))) := by
      rw [measureReal_def, size_probability4 D]
      change Real.exp (-(r : ℝ)) = (poissonMeasure r).real {0}
      rw [poissonMeasure_real_singleton]
      norm_num
    _ ≤ _ := measureReal_mono hs

theorem expected_fraction4_lt_tenth (D : Diamond4) (r : ℝ≥0) :
    (∫ ω, fraction4 ω ∂poissonLaw4 D r) < 1 / 10 := by
  rw [expected_fraction4]
  have h : 0 < Real.exp (-(r : ℝ)) * (1 + r) :=
    mul_pos (Real.exp_pos _) (by positivity)
  linarith

theorem finite_intensity_control_4D (D : Diamond4) (r : ℝ≥0) :
    Real.exp (-(r : ℝ)) ≤ (poissonLaw4 D r).real (deviationEvent4 (1 / 20)) ∧
    0 < (poissonLaw4 D r).real (deviationEvent4 (1 / 20)) ∧
    (∫ ω, fraction4 ω ∂poissonLaw4 D r) < 1 / 10 :=
  ⟨empty_sample_deviation_bound_4D D r,
    (Real.exp_pos _).trans_le (empty_sample_deviation_bound_4D D r),
    expected_fraction4_lt_tenth D r⟩

theorem zero_intensity_control_4D (D : Diamond4) :
    (poissonLaw4 D 0).real (deviationEvent4 (1 / 20)) = 1 ∧
    (∫ ω, pairCount4 ω ∂poissonLaw4 D 0) = 0 ∧
    (∫ ω, fraction4 ω ∂poissonLaw4 D 0) = 0 ∧
    (∫ ω, directedFraction4Poisson ω ∂poissonLaw4 D 0) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply le_antisymm measureReal_le_one
    simpa only [NNReal.coe_zero, neg_zero, Real.exp_zero] using empty_sample_deviation_bound_4D D 0
  · rw [expected_pairCount4]
    norm_num
  · rw [expected_fraction4]
    norm_num
  · rw [expected_directedFraction4Poisson]
    norm_num

theorem finite_density_discrimination_errors_pos (D2 : Diamond) (D4 : Diamond4)
    {density : ℝ≥0} (hd : 0 < density) :
    0 < (PoissonSpatial.finiteVolumeLaw density
      ((volume : Measure Event4).restrict D4.region)).real
        {ω | (3 : ℝ) / 10 ≤ fraction4 ω} ∧
    0 < (PoissonSpatial.finiteVolumeLaw density
      ((volume : Measure Event).restrict D2.region)).real
        {ω | MyrheimMeyerPoisson.fraction ω ≤ (3 : ℝ) / 10} := by
  constructor
  · rw [← poissonLaw4_eq_finiteVolume D4 density]
    let r4 : ℝ≥0 := intensity4 D4 density
    have hr4 : 0 < r4 := intensity4_pos D4 hd
    let B : Set (ℕ → Event4) := {x | Precedes4 (x 0) (x 1)}
    have hsub : ({2} ×ˢ B : Set (ℕ × (ℕ → Event4))) ⊆ {ω | (3 : ℝ) / 10 ≤ fraction4 ω} := by
      rintro ⟨n, x⟩ ⟨hn, hx⟩
      have hn2 : n = 2 := hn
      subst n
      change (3 : ℝ) / 10 ≤ causalFraction4 (samplePrefix4 2 x)
      have h1 : pairScore4 ((0 : Fin 2), (1 : Fin 2)) (samplePrefix4 2 x) = 1 := by
        unfold pairScore4
        exact Set.indicator_of_mem hx (fun _ => (1 : ℝ))
      have hmem : ((0 : Fin 2), (1 : Fin 2)) ∈ (Finset.univ : Finset (Fin 2)).offDiag := by decide
      have hge : (1 : ℝ) ≤ causalCount4 (samplePrefix4 2 x) := by
        calc
          (1 : ℝ) = pairScore4 ((0 : Fin 2), (1 : Fin 2)) (samplePrefix4 2 x) := h1.symm
          _ ≤ causalCount4 (samplePrefix4 2 x) :=
            Finset.single_le_sum (fun ij _ => (pairScore4_bounds ij _).1) hmem
      unfold causalFraction4
      norm_num
      linarith
    have hP : MeasurableSet {p : Event4 × Event4 | Precedes4 p.1 p.2} :=
      measurableSet_le (by fun_prop) (by fun_prop)
    have hB : (PoissonSpatial.placementLaw D4.law) B = 1 / 20 := by
      have hpre1 : B = samplePrefix4 2 ⁻¹'
          ((fun y : Fin 2 → Event4 => (y 0, y 1)) ⁻¹' {p | Precedes4 p.1 p.2}) := rfl
      have hmpair : MeasurableSet
          ((fun y : Fin 2 → Event4 => (y 0, y 1)) ⁻¹' {p : Event4 × Event4 | Precedes4 p.1 p.2}) :=
        (by fun_prop : Measurable (fun y : Fin 2 → Event4 => (y 0, y 1))) hP
      rw [hpre1, (samplePrefix4_preserving D4 2).measure_preimage hmpair.nullMeasurableSet,
        (D4.pair_preserving 0 1 (by decide)).measure_preimage hP.nullMeasurableSet, D4.law_precedes]
    have hpos : 0 < (poissonLaw4 D4 r4).real ({2} ×ˢ B) := by
      rw [measureReal_def, poissonLaw4, PoissonSpatial.spatialLaw, Measure.prod_prod, hB,
        ENNReal.toReal_mul]
      have hp2 : 0 < (poissonMeasure r4).real {2} := poissonMeasure_real_singleton_pos 2 hr4
      have h20 : (0 : ℝ) < ((1 : ℝ≥0∞) / 20).toReal := by
        rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
        norm_num
      exact mul_pos hp2 h20
    exact hpos.trans_le (measureReal_mono hsub)
  · rw [← MyrheimMeyerPoisson.poissonLaw_eq_finiteVolume D2 density]
    let r2 : ℝ≥0 := MyrheimMeyerPoisson.intensity D2 density
    have hsub : ({0} ×ˢ (univ : Set (ℕ → Event))) ⊆
        {ω | MyrheimMeyerPoisson.fraction ω ≤ (3 : ℝ) / 10} := by
      rintro ⟨n, x⟩ ⟨hn, _⟩
      have hn0 : n = 0 := hn
      subst n
      change MyrheimMeyerPoisson.fraction (0, x) ≤ (3 : ℝ) / 10
      rw [MyrheimMeyerPoisson.fraction_small (0, x) (by norm_num)]
      norm_num
    have hpos : 0 < (MyrheimMeyerPoisson.poissonLaw D2 r2).real
        ({0} ×ˢ (univ : Set (ℕ → Event))) := by
      rw [measureReal_def, MyrheimMeyerPoisson.size_probability D2]
      change 0 < (poissonMeasure r2).real {0}
      rw [poissonMeasure_real_singleton]
      norm_num
      exact Real.exp_pos _
    exact hpos.trans_le (measureReal_mono hsub)

theorem boostedDiamond4_poisson_witness :
    boostedDiamond4.properTime = 4 ∧
    boostedDiamond4.deltaX ≠ 0 ∧
    (volume : Measure Event4).real boostedDiamond4.region = 32 * Real.pi / 3 ∧
    (∀ density : ℝ≥0,
      poissonLaw4 boostedDiamond4 (intensity4 boostedDiamond4 density) =
        PoissonSpatial.finiteVolumeLaw density
          ((volume : Measure Event4).restrict boostedDiamond4.region)) ∧
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun density : ℝ≥0 =>
        (PoissonSpatial.finiteVolumeLaw density
          ((volume : Measure Event4).restrict boostedDiamond4.region)).real
            (deviationEvent4 ε))
        atTop (𝓝 0)) ∧
    Tendsto (fun density : ℝ≥0 =>
      ∫ ω, fraction4 ω ∂poissonLaw4 boostedDiamond4 (intensity4 boostedDiamond4 density))
      atTop (𝓝 (1 / 10 : ℝ)) ∧
    (∀ r : ℝ≥0,
      0 < (poissonLaw4 boostedDiamond4 r).real (deviationEvent4 (1 / 20)) ∧
      (∫ ω, fraction4 ω ∂poissonLaw4 boostedDiamond4 r) < 1 / 10) ∧
    0 < intensity4 boostedDiamond4 1 ∧
    (∫ ω, PoissonSpatial.countIn boostedDiamond4.openRegion ω
      ∂poissonLaw4 boostedDiamond4 (intensity4 boostedDiamond4 1)) = 32 * Real.pi / 3 ∧
    (∫ ω, fraction4 ω ∂ProbabilityTheory.cond (poissonLaw4 boostedDiamond4 1)
      (Ici 2 ×ˢ (univ : Set (ℕ → Event4)))) = 1 / 10 ∧
    (∫ ω, fraction4 ω ∂ProbabilityTheory.cond (poissonLaw4 boostedDiamond4 1)
      ({2} ×ˢ (univ : Set (ℕ → Event4)))) = 1 / 10 ∧
    (poissonLaw4 boostedDiamond4 1).real (deviationEvent4 (1 / 20)) ≤
      (poissonMeasure 1).real {n | n < 10} + (8 / (5 * (10 : ℝ))) / ((1 : ℝ) / 20) ^ 2 := by
  refine ⟨boostedDiamond4_properTime, ?_, ?_,
    poissonLaw4_eq_finiteVolume boostedDiamond4,
    finiteVolume_deviation_probability_tendsto4 boostedDiamond4,
    density_mean_fraction4_tendsto boostedDiamond4,
    fun r => ⟨(finite_intensity_control_4D boostedDiamond4 r).2.1,
      (finite_intensity_control_4D boostedDiamond4 r).2.2⟩,
    intensity4_pos boostedDiamond4 one_pos, ?_,
    expected_fraction4_conditioned boostedDiamond4 one_pos,
    expected_fraction4_given_size boostedDiamond4 one_pos 2 le_rfl,
    deviation_probability_cutoff4 boostedDiamond4 1 (1 / 20) (by norm_num) 10 (by decide)⟩
  · intro h0
    have hnorm : ‖boostedDiamond4.deltaX‖ = 3 := by
      simp only [boostedDiamond4, Diamond4.deltaX, sub_zero, norm_smul, norm_unitAxis0,
        Real.norm_eq_abs, mul_one]
      norm_num
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  · rw [boostedDiamond4.volume_real_region, boostedDiamond4_properTime]
    ring
  · rw [expected_region_count4 boostedDiamond4 1 boostedDiamond4.openRegion
      boostedDiamond4.isOpen_openRegion.measurableSet]
    have hinter : boostedDiamond4.openRegion ∩ boostedDiamond4.region =
        boostedDiamond4.openRegion :=
      inter_eq_left.mpr fun z hz => ⟨le_of_lt hz.1, le_of_lt hz.2⟩
    rw [hinter, measureReal_def, boostedDiamond4.volume_openRegion, boostedDiamond4_properTime,
      ENNReal.toReal_ofReal (by positivity)]
    norm_num
    ring

theorem boosted_2d_vs_4d_poisson_discrimination_witness :
    boostedDiamond2.widthU = 8 ∧
    boostedDiamond2.widthV = 2 ∧
    boostedDiamond4.properTime = 4 ∧
    Tendsto (fun density : ℝ≥0 =>
      (PoissonSpatial.finiteVolumeLaw density
        ((volume : Measure Event4).restrict boostedDiamond4.region)).real
          {ω | (3 : ℝ) / 10 ≤ fraction4 ω})
      atTop (𝓝 0) ∧
    Tendsto (fun density : ℝ≥0 =>
      (PoissonSpatial.finiteVolumeLaw density
        ((volume : Measure Event).restrict boostedDiamond2.region)).real
          {ω | MyrheimMeyerPoisson.fraction ω ≤ (3 : ℝ) / 10})
      atTop (𝓝 0) ∧
    0 < (PoissonSpatial.finiteVolumeLaw 1
      ((volume : Measure Event4).restrict boostedDiamond4.region)).real
        {ω | (3 : ℝ) / 10 ≤ fraction4 ω} ∧
    0 < (PoissonSpatial.finiteVolumeLaw 1
      ((volume : Measure Event).restrict boostedDiamond2.region)).real
        {ω | MyrheimMeyerPoisson.fraction ω ≤ (3 : ℝ) / 10} ∧
    Tendsto (fun density : ℝ≥0 =>
      (PoissonSpatial.finiteVolumeLaw density
        ((volume : Measure Event4).restrict boostedDiamond4.region)).real
          {ω | (1 : ℝ) / 20 ≤ fraction4 ω})
      atTop (𝓝 1) ∧
    Tendsto (fun density : ℝ≥0 =>
      (PoissonSpatial.finiteVolumeLaw density
        ((volume : Measure Event).restrict boostedDiamond2.region)).real
          {ω | MyrheimMeyerPoisson.fraction ω ≤ (3 : ℝ) / 4})
      atTop (𝓝 1) := by
  have hmid := poisson_dimension_discrimination_2d_vs_4d_midpoint boostedDiamond2 boostedDiamond4
  have hpos := finite_density_discrimination_errors_pos boostedDiamond2 boostedDiamond4 one_pos
  refine ⟨?_, ?_, boostedDiamond4_properTime, hmid.1, hmid.2, hpos.1, hpos.2,
    poisson_threshold_below_tenth_fails_4D boostedDiamond4 (by norm_num),
    poisson_threshold_above_half_fails_2D boostedDiamond2 (by norm_num)⟩
  · simp only [boostedDiamond2, Diamond.widthU]
    norm_num
  · simp only [boostedDiamond2, Diamond.widthV]
    norm_num

end ControlsAndWitnesses

assert_no_sorry fraction4_eq_two_mul_directedFraction4Poisson
assert_no_sorry directedDeviationEvent4_eq
assert_no_sorry intensity4_coe
assert_no_sorry intensity4_pos
assert_no_sorry intensity4_tendsto
assert_no_sorry poissonLaw4_eq_finiteVolume
assert_no_sorry size_probability4
assert_no_sorry conditional_size_law4
assert_no_sorry expected_size4
assert_no_sorry variance_size4
assert_no_sorry expected_region_count4
assert_no_sorry retained_mem_region_ae4
assert_no_sorry retained_injective_ae4
assert_no_sorry expected_pairCount4
assert_no_sorry expected_fraction4
assert_no_sorry expected_directedFraction4Poisson
assert_no_sorry expected_fraction4_conditioned
assert_no_sorry expected_directedFraction4Poisson_conditioned
assert_no_sorry expected_fraction4_given_size
assert_no_sorry expected_directedFraction4Poisson_given_size
assert_no_sorry deviation_probability_mixture4
assert_no_sorry deviation_probability_cutoff4
assert_no_sorry directed_deviation_probability_cutoff4
assert_no_sorry deviation_probability_tendsto4
assert_no_sorry finiteVolume_deviation_probability_tendsto4
assert_no_sorry directed_deviation_probability_tendsto4
assert_no_sorry finiteVolume_directed_deviation_probability_tendsto4
assert_no_sorry mean_fraction4_tendsto
assert_no_sorry density_mean_fraction4_tendsto
assert_no_sorry finiteVolume_mean_fraction4_tendsto
assert_no_sorry mean_directedFraction4Poisson_tendsto
assert_no_sorry density_mean_directedFraction4Poisson_tendsto
assert_no_sorry finiteVolume_mean_directedFraction4Poisson_tendsto
assert_no_sorry poisson_misclassify_4D_as_2D_tendsto
assert_no_sorry poisson_misclassify_2D_as_4D_tendsto
assert_no_sorry poisson_dimension_discrimination_2d_vs_4d
assert_no_sorry poisson_dimension_discrimination_2d_vs_4d_midpoint
assert_no_sorry poisson_dimension_discrimination_2d_vs_4d_cutoff
assert_no_sorry poisson_threshold_below_tenth_fails_4D
assert_no_sorry poisson_threshold_above_half_fails_2D
assert_no_sorry empty_sample_deviation_bound_4D
assert_no_sorry expected_fraction4_lt_tenth
assert_no_sorry finite_intensity_control_4D
assert_no_sorry zero_intensity_control_4D
assert_no_sorry finite_density_discrimination_errors_pos
assert_no_sorry boostedDiamond4_poisson_witness
assert_no_sorry boosted_2d_vs_4d_poisson_discrimination_witness

assert_pure_kernel poissonLaw4
assert_pure_kernel intensity4
assert_pure_kernel pairCount4
assert_pure_kernel fraction4
assert_pure_kernel directedFraction4Poisson
assert_pure_kernel deviationEvent4
assert_pure_kernel directedDeviationEvent4
assert_pure_kernel sliceProbability4
assert_pure_kernel boostedDiamond2
assert_pure_kernel fraction4_eq_two_mul_directedFraction4Poisson
assert_pure_kernel directedDeviationEvent4_eq
assert_pure_kernel intensity4_coe
assert_pure_kernel intensity4_pos
assert_pure_kernel intensity4_tendsto
assert_pure_kernel poissonLaw4_eq_finiteVolume
assert_pure_kernel size_probability4
assert_pure_kernel conditional_size_law4
assert_pure_kernel expected_size4
assert_pure_kernel variance_size4
assert_pure_kernel expected_region_count4
assert_pure_kernel retained_mem_region_ae4
assert_pure_kernel retained_injective_ae4
assert_pure_kernel expected_pairCount4
assert_pure_kernel expected_fraction4
assert_pure_kernel expected_directedFraction4Poisson
assert_pure_kernel expected_fraction4_conditioned
assert_pure_kernel expected_directedFraction4Poisson_conditioned
assert_pure_kernel expected_fraction4_given_size
assert_pure_kernel expected_directedFraction4Poisson_given_size
assert_pure_kernel deviation_probability_mixture4
assert_pure_kernel deviation_probability_cutoff4
assert_pure_kernel directed_deviation_probability_cutoff4
assert_pure_kernel deviation_probability_tendsto4
assert_pure_kernel finiteVolume_deviation_probability_tendsto4
assert_pure_kernel directed_deviation_probability_tendsto4
assert_pure_kernel finiteVolume_directed_deviation_probability_tendsto4
assert_pure_kernel mean_fraction4_tendsto
assert_pure_kernel density_mean_fraction4_tendsto
assert_pure_kernel finiteVolume_mean_fraction4_tendsto
assert_pure_kernel mean_directedFraction4Poisson_tendsto
assert_pure_kernel density_mean_directedFraction4Poisson_tendsto
assert_pure_kernel finiteVolume_mean_directedFraction4Poisson_tendsto
assert_pure_kernel poisson_misclassify_4D_as_2D_tendsto
assert_pure_kernel poisson_misclassify_2D_as_4D_tendsto
assert_pure_kernel poisson_dimension_discrimination_2d_vs_4d
assert_pure_kernel poisson_dimension_discrimination_2d_vs_4d_midpoint
assert_pure_kernel poisson_dimension_discrimination_2d_vs_4d_cutoff
assert_pure_kernel poisson_threshold_below_tenth_fails_4D
assert_pure_kernel poisson_threshold_above_half_fails_2D
assert_pure_kernel empty_sample_deviation_bound_4D
assert_pure_kernel expected_fraction4_lt_tenth
assert_pure_kernel finite_intensity_control_4D
assert_pure_kernel zero_intensity_control_4D
assert_pure_kernel finite_density_discrimination_errors_pos
assert_pure_kernel boostedDiamond4_poisson_witness
assert_pure_kernel boosted_2d_vs_4d_poisson_discrimination_witness

assert_statement_coupled poissonLaw4_eq_finiteVolume
  [Diamond4, poissonLaw4, intensity4, PoissonSpatial.finiteVolumeLaw, Diamond4.region]
assert_statement_coupled size_probability4
  [Diamond4, poissonLaw4, poissonMeasure]
assert_statement_coupled conditional_size_law4
  [Diamond4, poissonLaw4, PoissonSpatial.placementLaw, Diamond4.law]
assert_statement_coupled expected_size4
  [Diamond4, poissonLaw4]
assert_statement_coupled variance_size4
  [Diamond4, poissonLaw4]
assert_statement_coupled expected_region_count4
  [Diamond4, poissonLaw4, intensity4, PoissonSpatial.countIn, Diamond4.region]
assert_statement_coupled retained_mem_region_ae4
  [Diamond4, poissonLaw4, Diamond4.region]
assert_statement_coupled retained_injective_ae4
  [Diamond4, poissonLaw4, samplePrefix4]
assert_statement_coupled expected_pairCount4
  [Diamond4, poissonLaw4, pairCount4]
assert_statement_coupled expected_fraction4
  [Diamond4, poissonLaw4, fraction4]
assert_statement_coupled expected_directedFraction4Poisson
  [Diamond4, poissonLaw4, directedFraction4Poisson]
assert_statement_coupled expected_fraction4_conditioned
  [Diamond4, poissonLaw4, fraction4]
assert_statement_coupled expected_directedFraction4Poisson_conditioned
  [Diamond4, poissonLaw4, directedFraction4Poisson]
assert_statement_coupled deviation_probability_cutoff4
  [Diamond4, poissonLaw4, deviationEvent4, poissonMeasure]
assert_statement_coupled directed_deviation_probability_cutoff4
  [Diamond4, poissonLaw4, directedDeviationEvent4, poissonMeasure]
assert_statement_coupled finiteVolume_deviation_probability_tendsto4
  [Diamond4, PoissonSpatial.finiteVolumeLaw, Diamond4.region, deviationEvent4]
assert_statement_coupled finiteVolume_directed_deviation_probability_tendsto4
  [Diamond4, PoissonSpatial.finiteVolumeLaw, Diamond4.region, directedDeviationEvent4]
assert_statement_coupled finiteVolume_mean_fraction4_tendsto
  [Diamond4, PoissonSpatial.finiteVolumeLaw, Diamond4.region, fraction4]
assert_statement_coupled finiteVolume_mean_directedFraction4Poisson_tendsto
  [Diamond4, PoissonSpatial.finiteVolumeLaw, Diamond4.region, directedFraction4Poisson]
assert_statement_coupled poisson_dimension_discrimination_2d_vs_4d
  [Diamond, Diamond4, PoissonSpatial.finiteVolumeLaw, Diamond4.region, Diamond.region,
    fraction4, MyrheimMeyerPoisson.fraction]
assert_statement_coupled poisson_dimension_discrimination_2d_vs_4d_midpoint
  [Diamond, Diamond4, PoissonSpatial.finiteVolumeLaw, Diamond4.region, Diamond.region,
    fraction4, MyrheimMeyerPoisson.fraction]
assert_statement_coupled poisson_dimension_discrimination_2d_vs_4d_cutoff
  [Diamond, Diamond4, PoissonSpatial.finiteVolumeLaw, Diamond4.region, Diamond.region,
    fraction4, MyrheimMeyerPoisson.fraction, poissonMeasure, intensity4,
    MyrheimMeyerPoisson.intensity]
assert_statement_coupled poisson_threshold_below_tenth_fails_4D
  [Diamond4, PoissonSpatial.finiteVolumeLaw, Diamond4.region, fraction4]
assert_statement_coupled poisson_threshold_above_half_fails_2D
  [Diamond, PoissonSpatial.finiteVolumeLaw, Diamond.region, MyrheimMeyerPoisson.fraction]
assert_statement_coupled finite_intensity_control_4D
  [Diamond4, poissonLaw4, deviationEvent4, fraction4]
assert_statement_coupled zero_intensity_control_4D
  [Diamond4, poissonLaw4, deviationEvent4, pairCount4, fraction4, directedFraction4Poisson]
assert_statement_coupled finite_density_discrimination_errors_pos
  [Diamond, Diamond4, PoissonSpatial.finiteVolumeLaw, Diamond4.region, Diamond.region,
    fraction4, MyrheimMeyerPoisson.fraction]
assert_statement_coupled boostedDiamond4_poisson_witness
  [boostedDiamond4, poissonLaw4, intensity4, PoissonSpatial.finiteVolumeLaw,
    PoissonSpatial.countIn, deviationEvent4, fraction4, poissonMeasure]
assert_statement_coupled boosted_2d_vs_4d_poisson_discrimination_witness
  [boostedDiamond2, boostedDiamond4, PoissonSpatial.finiteVolumeLaw, Diamond4.region,
    Diamond.region, fraction4, MyrheimMeyerPoisson.fraction]

end PhysProof.MyrheimMeyer4DPoissonConsistency
