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

section SpatialPoissonLawAndMoments

theorem fraction4_eq_two_mul_directedFraction4Poisson (ω : ℕ × (ℕ → Event4)) :
    fraction4 ω = 2 * directedFraction4Poisson ω := by
  sorry

theorem directedDeviationEvent4_eq (ε : ℝ) :
    directedDeviationEvent4 ε = deviationEvent4 (2 * ε) := by
  sorry

theorem intensity4_coe (D : Diamond4) (density : ℝ≥0) :
    (intensity4 D density : ℝ) = (density : ℝ) * (Real.pi * D.properTime ^ 4 / 24) := by
  sorry

theorem intensity4_pos (D : Diamond4) {density : ℝ≥0} (hd : 0 < density) :
    0 < intensity4 D density := by
  sorry

theorem intensity4_tendsto (D : Diamond4) : Tendsto (intensity4 D) atTop atTop := by
  sorry

theorem poissonLaw4_eq_finiteVolume (D : Diamond4) (density : ℝ≥0) :
    poissonLaw4 D (intensity4 D density) =
      PoissonSpatial.finiteVolumeLaw density ((volume : Measure Event4).restrict D.region) := by
  sorry

theorem size_probability4 (D : Diamond4) (r : ℝ≥0) (n : ℕ) :
    poissonLaw4 D r ({n} ×ˢ (univ : Set (ℕ → Event4))) = poissonMeasure r {n} := by
  sorry

theorem conditional_size_law4 (D : Diamond4) {r : ℝ≥0} (hr : 0 < r) (n : ℕ) :
    ProbabilityTheory.cond (poissonLaw4 D r) ({n} ×ˢ (univ : Set (ℕ → Event4))) =
      (Measure.dirac n).prod (PoissonSpatial.placementLaw D.law) := by
  sorry

theorem expected_size4 (D : Diamond4) (r : ℝ≥0) :
    (∫ ω, (ω.1 : ℝ) ∂poissonLaw4 D r) = (r : ℝ) := by
  sorry

theorem variance_size4 (D : Diamond4) (r : ℝ≥0) :
    Var[fun ω : ℕ × (ℕ → Event4) => (ω.1 : ℝ); poissonLaw4 D r] = (r : ℝ) := by
  sorry

theorem expected_region_count4 (D : Diamond4) (density : ℝ≥0) (A : Set Event4)
    (hA : MeasurableSet A) :
    (∫ ω, PoissonSpatial.countIn A ω ∂poissonLaw4 D (intensity4 D density)) =
      (density : ℝ) * (volume : Measure Event4).real (A ∩ D.region) := by
  sorry

theorem retained_mem_region_ae4 (D : Diamond4) (r : ℝ≥0) :
    ∀ᵐ ω ∂poissonLaw4 D r, ∀ i : Fin ω.1, ω.2 i ∈ D.region := by
  sorry

theorem retained_injective_ae4 (D : Diamond4) (r : ℝ≥0) :
    ∀ᵐ ω ∂poissonLaw4 D r, Function.Injective (samplePrefix4 ω.1 ω.2) := by
  sorry

theorem expected_pairCount4 (D : Diamond4) (r : ℝ≥0) :
    (∫ ω, pairCount4 ω ∂poissonLaw4 D r) = (r : ℝ) ^ 2 / 20 := by
  sorry

theorem expected_fraction4 (D : Diamond4) (r : ℝ≥0) :
    (∫ ω, fraction4 ω ∂poissonLaw4 D r) = (1 - Real.exp (-(r : ℝ)) * (1 + r)) / 10 := by
  sorry

theorem expected_directedFraction4Poisson (D : Diamond4) (r : ℝ≥0) :
    (∫ ω, directedFraction4Poisson ω ∂poissonLaw4 D r) =
      (1 - Real.exp (-(r : ℝ)) * (1 + r)) / 20 := by
  sorry

theorem expected_fraction4_conditioned (D : Diamond4) {r : ℝ≥0} (hr : 0 < r) :
    (∫ ω, fraction4 ω ∂ProbabilityTheory.cond (poissonLaw4 D r)
      (Ici 2 ×ˢ (univ : Set (ℕ → Event4)))) = 1 / 10 := by
  sorry

theorem expected_directedFraction4Poisson_conditioned (D : Diamond4) {r : ℝ≥0} (hr : 0 < r) :
    (∫ ω, directedFraction4Poisson ω ∂ProbabilityTheory.cond (poissonLaw4 D r)
      (Ici 2 ×ˢ (univ : Set (ℕ → Event4)))) = 1 / 20 := by
  sorry

theorem expected_fraction4_given_size (D : Diamond4) {r : ℝ≥0} (hr : 0 < r)
    (n : ℕ) (hn : 2 ≤ n) :
    (∫ ω, fraction4 ω ∂ProbabilityTheory.cond (poissonLaw4 D r)
      ({n} ×ˢ (univ : Set (ℕ → Event4)))) = 1 / 10 := by
  sorry

theorem expected_directedFraction4Poisson_given_size (D : Diamond4) {r : ℝ≥0} (hr : 0 < r)
    (n : ℕ) (hn : 2 ≤ n) :
    (∫ ω, directedFraction4Poisson ω ∂ProbabilityTheory.cond (poissonLaw4 D r)
      ({n} ×ˢ (univ : Set (ℕ → Event4)))) = 1 / 20 := by
  sorry

end SpatialPoissonLawAndMoments

section PoissonConsistency4D

theorem deviation_probability_mixture4 (D : Diamond4) (r : ℝ≥0) (ε : ℝ) :
    (poissonLaw4 D r).real (deviationEvent4 ε) =
      ∫ n, sliceProbability4 D ε n ∂poissonMeasure r := by
  sorry

theorem deviation_probability_cutoff4 (D : Diamond4) (r : ℝ≥0) (ε : ℝ) (hε : 0 < ε)
    (K : ℕ) (hK : 2 ≤ K) :
    (poissonLaw4 D r).real (deviationEvent4 ε) ≤
      (poissonMeasure r).real {n | n < K} + (8 / (5 * (K : ℝ))) / ε ^ 2 := by
  sorry

theorem directed_deviation_probability_cutoff4 (D : Diamond4) (r : ℝ≥0) (ε : ℝ) (hε : 0 < ε)
    (K : ℕ) (hK : 2 ≤ K) :
    (poissonLaw4 D r).real (directedDeviationEvent4 ε) ≤
      (poissonMeasure r).real {n | n < K} + (2 / (5 * (K : ℝ))) / ε ^ 2 := by
  sorry

theorem deviation_probability_tendsto4 (D : Diamond4) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun r : ℝ≥0 => (poissonLaw4 D r).real (deviationEvent4 ε)) atTop (𝓝 0) := by
  sorry

theorem finiteVolume_deviation_probability_tendsto4 (D : Diamond4) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun density : ℝ≥0 =>
      (PoissonSpatial.finiteVolumeLaw density
        ((volume : Measure Event4).restrict D.region)).real (deviationEvent4 ε))
      atTop (𝓝 0) := by
  sorry

theorem directed_deviation_probability_tendsto4 (D : Diamond4) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun r : ℝ≥0 => (poissonLaw4 D r).real (directedDeviationEvent4 ε)) atTop (𝓝 0) := by
  sorry

theorem finiteVolume_directed_deviation_probability_tendsto4 (D : Diamond4) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun density : ℝ≥0 =>
      (PoissonSpatial.finiteVolumeLaw density
        ((volume : Measure Event4).restrict D.region)).real (directedDeviationEvent4 ε))
      atTop (𝓝 0) := by
  sorry

theorem mean_fraction4_tendsto (D : Diamond4) :
    Tendsto (fun r : ℝ≥0 => ∫ ω, fraction4 ω ∂poissonLaw4 D r) atTop (𝓝 (1 / 10 : ℝ)) := by
  sorry

theorem density_mean_fraction4_tendsto (D : Diamond4) :
    Tendsto (fun density : ℝ≥0 =>
      ∫ ω, fraction4 ω ∂poissonLaw4 D (intensity4 D density)) atTop (𝓝 (1 / 10 : ℝ)) := by
  sorry

theorem finiteVolume_mean_fraction4_tendsto (D : Diamond4) :
    Tendsto (fun density : ℝ≥0 =>
      ∫ ω, fraction4 ω ∂PoissonSpatial.finiteVolumeLaw density
        ((volume : Measure Event4).restrict D.region))
      atTop (𝓝 (1 / 10 : ℝ)) := by
  sorry

theorem mean_directedFraction4Poisson_tendsto (D : Diamond4) :
    Tendsto (fun r : ℝ≥0 => ∫ ω, directedFraction4Poisson ω ∂poissonLaw4 D r)
      atTop (𝓝 (1 / 20 : ℝ)) := by
  sorry

theorem density_mean_directedFraction4Poisson_tendsto (D : Diamond4) :
    Tendsto (fun density : ℝ≥0 =>
      ∫ ω, directedFraction4Poisson ω ∂poissonLaw4 D (intensity4 D density))
      atTop (𝓝 (1 / 20 : ℝ)) := by
  sorry

theorem finiteVolume_mean_directedFraction4Poisson_tendsto (D : Diamond4) :
    Tendsto (fun density : ℝ≥0 =>
      ∫ ω, directedFraction4Poisson ω ∂PoissonSpatial.finiteVolumeLaw density
        ((volume : Measure Event4).restrict D.region))
      atTop (𝓝 (1 / 20 : ℝ)) := by
  sorry

end PoissonConsistency4D

section DimensionDiscrimination2Dvs4D

theorem poisson_misclassify_4D_as_2D_tendsto (D4 : Diamond4) {τ : ℝ} (hlo : (1 : ℝ) / 10 < τ) :
    Tendsto (fun density : ℝ≥0 =>
      (PoissonSpatial.finiteVolumeLaw density
        ((volume : Measure Event4).restrict D4.region)).real {ω | τ ≤ fraction4 ω})
      atTop (𝓝 0) := by
  sorry

theorem poisson_misclassify_2D_as_4D_tendsto (D2 : Diamond) {τ : ℝ} (hhi : τ < (1 : ℝ) / 2) :
    Tendsto (fun density : ℝ≥0 =>
      (PoissonSpatial.finiteVolumeLaw density
        ((volume : Measure Event).restrict D2.region)).real
          {ω | MyrheimMeyerPoisson.fraction ω ≤ τ})
      atTop (𝓝 0) := by
  sorry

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
  sorry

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
      atTop (𝓝 0) := by
  sorry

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
  sorry

theorem poisson_threshold_below_tenth_fails_4D (D4 : Diamond4) {τ : ℝ} (hlo : τ < (1 : ℝ) / 10) :
    Tendsto (fun density : ℝ≥0 =>
      (PoissonSpatial.finiteVolumeLaw density
        ((volume : Measure Event4).restrict D4.region)).real {ω | τ ≤ fraction4 ω})
      atTop (𝓝 1) := by
  sorry

theorem poisson_threshold_above_half_fails_2D (D2 : Diamond) {τ : ℝ} (hhi : (1 : ℝ) / 2 < τ) :
    Tendsto (fun density : ℝ≥0 =>
      (PoissonSpatial.finiteVolumeLaw density
        ((volume : Measure Event).restrict D2.region)).real
          {ω | MyrheimMeyerPoisson.fraction ω ≤ τ})
      atTop (𝓝 1) := by
  sorry

end DimensionDiscrimination2Dvs4D

section ControlsAndWitnesses

theorem empty_sample_deviation_bound_4D (D : Diamond4) (r : ℝ≥0) :
    Real.exp (-(r : ℝ)) ≤ (poissonLaw4 D r).real (deviationEvent4 (1 / 20)) := by
  sorry

theorem expected_fraction4_lt_tenth (D : Diamond4) (r : ℝ≥0) :
    (∫ ω, fraction4 ω ∂poissonLaw4 D r) < 1 / 10 := by
  sorry

theorem finite_intensity_control_4D (D : Diamond4) (r : ℝ≥0) :
    Real.exp (-(r : ℝ)) ≤ (poissonLaw4 D r).real (deviationEvent4 (1 / 20)) ∧
    0 < (poissonLaw4 D r).real (deviationEvent4 (1 / 20)) ∧
    (∫ ω, fraction4 ω ∂poissonLaw4 D r) < 1 / 10 := by
  sorry

theorem zero_intensity_control_4D (D : Diamond4) :
    (poissonLaw4 D 0).real (deviationEvent4 (1 / 20)) = 1 ∧
    (∫ ω, pairCount4 ω ∂poissonLaw4 D 0) = 0 ∧
    (∫ ω, fraction4 ω ∂poissonLaw4 D 0) = 0 ∧
    (∫ ω, directedFraction4Poisson ω ∂poissonLaw4 D 0) = 0 := by
  sorry

theorem finite_density_discrimination_errors_pos (D2 : Diamond) (D4 : Diamond4)
    {density : ℝ≥0} (hd : 0 < density) :
    0 < (PoissonSpatial.finiteVolumeLaw density
      ((volume : Measure Event4).restrict D4.region)).real
        {ω | (3 : ℝ) / 10 ≤ fraction4 ω} ∧
    0 < (PoissonSpatial.finiteVolumeLaw density
      ((volume : Measure Event).restrict D2.region)).real
        {ω | MyrheimMeyerPoisson.fraction ω ≤ (3 : ℝ) / 10} := by
  sorry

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
  sorry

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
  sorry

end ControlsAndWitnesses

assert_pure_kernel poissonLaw4
assert_pure_kernel intensity4
assert_pure_kernel pairCount4
assert_pure_kernel fraction4
assert_pure_kernel directedFraction4Poisson
assert_pure_kernel deviationEvent4
assert_pure_kernel directedDeviationEvent4
assert_pure_kernel sliceProbability4
assert_pure_kernel boostedDiamond2

end PhysProof.MyrheimMeyer4DPoissonConsistency
