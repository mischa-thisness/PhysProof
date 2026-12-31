import PhysProof.Foundations.Pregeometry.FlatFourDimDiamondActionLimit
import PhysProof.Foundations.Pregeometry.PoissonSpatialLaw
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! Conformal Causal Order and Interval-Volume Sprinkling — Precedes4 is the causal order of conformallyFlatMetric4 Ω (Ω > 0); fixes point-image VolumeFaithfulEmbedding defect via region-between mean/scatter; conformally flat ℝ⁴ only. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open PhysProof.Pregeometry
open PhysProof.Pregeometry.FlatFourDimDiamondActionLimit
open PhysProof.Pregeometry.CurvedVolumeMetricRecovery
open PhysProof.Pregeometry.BenincasaDowkerFourDimensional
open PhysProof.MyrheimMeyer4DSprinkling
open PhysProof.MyrheimMeyer4DPoissonConsistency
open PhysProof.SpacetimePointDictionary
open PhysProof.CoordinateCurvature
open PhysProof.EinsteinFromClausius (Coordinates eta quad)
open scoped BigOperators ENNReal NNReal ContDiff

namespace PhysProof.Pregeometry.ConformalCausalAndSprinklingFaithfulness

section ConformalCausalDefinitions

def IsFutureDirectedCausalVec (g : Coordinates → Matrix (Fin 4) (Fin 4) ℝ)
    (x v : Coordinates) : Prop :=
  v ≠ 0 ∧ 0 ≤ v 0 ∧ quad (g x) v v ≤ 0

def IsFutureDirectedTimelikeVec (g : Coordinates → Matrix (Fin 4) (Fin 4) ℝ)
    (x v : Coordinates) : Prop :=
  0 < v 0 ∧ quad (g x) v v < 0

def IsFutureDirectedNullVec (g : Coordinates → Matrix (Fin 4) (Fin 4) ℝ)
    (x v : Coordinates) : Prop :=
  v ≠ 0 ∧ 0 ≤ v 0 ∧ quad (g x) v v = 0

def CausalCurveSegment (g : Coordinates → Matrix (Fin 4) (Fin 4) ℝ)
    (x y : Coordinates) : Prop :=
  ∃ (γ γ' : ℝ → Coordinates),
    γ 0 = x ∧ γ 1 = y ∧ ContinuousOn γ (Icc 0 1) ∧ ContinuousOn γ' (Icc 0 1) ∧
    ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt γ (γ' t) (Icc 0 1) t ∧ IsFutureDirectedCausalVec g (γ t) (γ' t)

def MetricCausalOrder (g : Coordinates → Matrix (Fin 4) (Fin 4) ℝ)
    (x y : Coordinates) : Prop :=
  Relation.ReflTransGen (CausalCurveSegment g) x y

def MetricChronologicalOrder (g : Coordinates → Matrix (Fin 4) (Fin 4) ℝ)
    (x y : Coordinates) : Prop :=
  AlexandrovZeeman.CurvedChronological (fun z u v => quad (g z) u v) x y

def expConformalFactor4 (x : Coordinates) : ℝ :=
  Real.exp (2 * x 0)

end ConformalCausalDefinitions

section IntervalSprinklingDefinitions

def alexandrovInterval (M : LorentzianManifold) (p q : M.carrier) : Set M.carrier :=
  {z : M.carrier | M.causalOrder p z ∧ M.causalOrder z q}

def intervalSprinkledCount (M : LorentzianManifold) (p q : M.carrier)
    (s : ℕ × (ℕ → M.carrier)) : ℝ :=
  PoissonSpatial.countIn (alexandrovInterval M p q) s

def intervalVolumeEstimator (M : LorentzianManifold) (ρ : ℝ≥0) (p q : M.carrier)
    (s : ℕ × (ℕ → M.carrier)) : ℝ :=
  if (ρ : ℝ) = 0 then 0 else intervalSprinkledCount M p q s / (ρ : ℝ)

def intervalRelativeScatter (M : LorentzianManifold) [MeasurableSpace M.carrier]
    (law : ℝ≥0 → Measure (ℕ × (ℕ → M.carrier))) (ρ : ℝ≥0) (p q : M.carrier) : ℝ :=
  if (∫ s, intervalSprinkledCount M p q s ∂law ρ) = 0 then 0
  else Real.sqrt (Var[intervalSprinkledCount M p q; law ρ]) /
    (∫ s, intervalSprinkledCount M p q s ∂law ρ)

def conformalVolumeMeasure4 (Ω : Coordinates → ℝ) : Measure Event4 :=
  (volume : Measure Event4).withDensity
    (fun z => ENNReal.ofReal (volDensity (conformallyFlatMetric4 Ω) (event4ToCoordinates z)))

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure IntervalSprinklingFaithful
    (M : LorentzianManifold) [MeasurableSpace M.carrier]
    (W : Set M.carrier)
    (law : ℝ≥0 → Measure (ℕ × (ℕ → M.carrier))) : Prop where
  causally_convex : ∀ p ∈ W, ∀ q ∈ W, alexandrovInterval M p q ⊆ W
  prob_law : ∀ ρ : ℝ≥0, IsProbabilityMeasure (law ρ)
  interval_measurable : ∀ p ∈ W, ∀ q ∈ W, MeasurableSet (alexandrovInterval M p q)
  interval_count_memLp : ∀ (ρ : ℝ≥0) (p : M.carrier), p ∈ W → ∀ q ∈ W,
    MemLp (intervalSprinkledCount M p q) 2 (law ρ)
  mean_eq_density_mul_volume : ∀ (ρ : ℝ≥0) (p : M.carrier), p ∈ W → ∀ q ∈ W,
    (∫ s, intervalSprinkledCount M p q s ∂law ρ) =
      (ρ : ℝ) * M.volume (alexandrovInterval M p q)
  variance_eq_density_mul_volume : ∀ (ρ : ℝ≥0) (p : M.carrier), p ∈ W → ∀ q ∈ W,
    Var[intervalSprinkledCount M p q; law ρ] =
      (ρ : ℝ) * M.volume (alexandrovInterval M p q)

end IntervalSprinklingDefinitions

section ConformalCausalTheorems

theorem conformallyFlatMetric4_quad (Ω : Coordinates → ℝ) (x u v : Coordinates) :
    quad (conformallyFlatMetric4 Ω x) u v = Ω x * quad eta u v ∧
    quad (conformallyFlatMetric4 Ω x) u v = Ω x * AlexandrovZeeman.minkowskiInner u v := by
  sorry

theorem conformallyFlatMetric4_tangent_cones_iff {Ω : Coordinates → ℝ}
    (hΩ : ∀ x : Coordinates, 0 < Ω x) (x v : Coordinates) :
    (IsFutureDirectedCausalVec (conformallyFlatMetric4 Ω) x v ↔
      IsFutureDirectedCausalVec flatMinkowskiMetric4 x v) ∧
    (IsFutureDirectedTimelikeVec (conformallyFlatMetric4 Ω) x v ↔
      IsFutureDirectedTimelikeVec flatMinkowskiMetric4 x v) ∧
    (IsFutureDirectedNullVec (conformallyFlatMetric4 Ω) x v ↔
      IsFutureDirectedNullVec flatMinkowskiMetric4 x v) ∧
    (IsFutureDirectedCausalVec (conformallyFlatMetric4 Ω) x v → 0 < v 0) := by
  sorry

theorem causalCurveSegment_conformallyFlat_iff {Ω : Coordinates → ℝ}
    (hΩ : ∀ x : Coordinates, 0 < Ω x) (x y : Coordinates) :
    (CausalCurveSegment (conformallyFlatMetric4 Ω) x y ↔
      CausalCurveSegment flatMinkowskiMetric4 x y) ∧
    (CausalCurveSegment (conformallyFlatMetric4 Ω) x y ↔
      coordinatesCausal x y ∧ x ≠ y) := by
  sorry

theorem metricCausalOrder_conformallyFlat_iff_coordinatesCausal {Ω : Coordinates → ℝ}
    (hΩ : ∀ x : Coordinates, 0 < Ω x) (x y : Coordinates) :
    MetricCausalOrder (conformallyFlatMetric4 Ω) x y ↔ coordinatesCausal x y := by
  sorry

theorem metricCausalOrder_conformallyFlat_iff_precedes4 {Ω : Coordinates → ℝ}
    (hΩ : ∀ x : Coordinates, 0 < Ω x) (p q : Event4) :
    (MetricCausalOrder (conformallyFlatMetric4 Ω)
      (event4ToCoordinates p) (event4ToCoordinates q) ↔ Precedes4 p q) ∧
    ((metricFieldSpacetime Ω).causalOrder p q ↔
      MetricCausalOrder (conformallyFlatMetric4 Ω)
        (event4ToCoordinates p) (event4ToCoordinates q)) := by
  sorry

theorem metricChronologicalOrder_conformallyFlat_iff_chronological4 {Ω : Coordinates → ℝ}
    (hΩ : ∀ x : Coordinates, 0 < Ω x) (p q : Event4) :
    MetricChronologicalOrder (conformallyFlatMetric4 Ω)
      (event4ToCoordinates p) (event4ToCoordinates q) ↔ Chronological4 p q := by
  sorry

theorem metricFieldSpacetime_smooth_conformal_causalOrder {Ω : Coordinates → ℝ}
    (hΩ_smooth : ContDiff ℝ ∞ Ω) (hΩ_pos : ∀ x : Coordinates, 0 < Ω x) :
    IsMetricOn (conformallyFlatMetric4 Ω) Set.univ ∧
    (∀ x : Coordinates, volDensity (conformallyFlatMetric4 Ω) x = Ω x ^ 2) ∧
    (∀ p q : Event4,
      (metricFieldSpacetime Ω).causalOrder p q ↔
        MetricCausalOrder (conformallyFlatMetric4 Ω)
          (event4ToCoordinates p) (event4ToCoordinates q)) ∧
    (∀ p q : Event4,
      Chronological4 p q ↔
        MetricChronologicalOrder (conformallyFlatMetric4 Ω)
          (event4ToCoordinates p) (event4ToCoordinates q)) := by
  sorry

theorem expConformalMetric4_causalOrder_witness :
    let e1 : Space3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    ContDiff ℝ ∞ expConformalFactor4 ∧
    (∀ x : Coordinates, 0 < expConformalFactor4 x) ∧
    conformallyFlatMetric4 expConformalFactor4 ≠ flatMinkowskiMetric4 ∧
    (∀ x : Coordinates, scalarCurvature (conformallyFlatMetric4 expConformalFactor4) x ≠ 0) ∧
    IsMetricOn (conformallyFlatMetric4 expConformalFactor4) Set.univ ∧
    (∀ p q : Event4,
      (metricFieldSpacetime expConformalFactor4).causalOrder p q ↔
        MetricCausalOrder (conformallyFlatMetric4 expConformalFactor4)
          (event4ToCoordinates p) (event4ToCoordinates q)) ∧
    MetricChronologicalOrder (conformallyFlatMetric4 expConformalFactor4)
      (event4ToCoordinates (0, 0)) (event4ToCoordinates (1, 0)) ∧
    MetricCausalOrder (conformallyFlatMetric4 expConformalFactor4)
      (event4ToCoordinates (0, 0)) (event4ToCoordinates (1, e1)) ∧
    ¬ MetricChronologicalOrder (conformallyFlatMetric4 expConformalFactor4)
      (event4ToCoordinates (0, 0)) (event4ToCoordinates (1, e1)) ∧
    ¬ MetricCausalOrder (conformallyFlatMetric4 expConformalFactor4)
      (event4ToCoordinates (0, 0)) (event4ToCoordinates (0, e1)) := by
  sorry

theorem negConformalFactor4_breaks_causalOrder :
    let e1 : Space3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    IsFutureDirectedTimelikeVec flatMinkowskiMetric4 0 (Pi.single 0 1) ∧
    ¬ IsFutureDirectedCausalVec (conformallyFlatMetric4 (fun _ => -1)) 0 (Pi.single 0 1) ∧
    ¬ Precedes4 ((0 : ℝ), (0 : Space3)) ((0 : ℝ), e1) ∧
    MetricCausalOrder (conformallyFlatMetric4 (fun _ => -1))
      (event4ToCoordinates (0, 0)) (event4ToCoordinates (0, e1)) ∧
    ¬ (∀ p q : Event4,
      (metricFieldSpacetime (fun _ => -1)).causalOrder p q ↔
        MetricCausalOrder (conformallyFlatMetric4 (fun _ => -1))
          (event4ToCoordinates p) (event4ToCoordinates q)) := by
  sorry

end ConformalCausalTheorems

section IntervalSprinklingTheorems

theorem intervalVolumeEstimator_mean_and_variance
    {M : LorentzianManifold} [MeasurableSpace M.carrier]
    {W : Set M.carrier} {law : ℝ≥0 → Measure (ℕ × (ℕ → M.carrier))}
    (h : IntervalSprinklingFaithful M W law)
    {ρ : ℝ≥0} (hρ : 0 < ρ) {p q : M.carrier} (hp : p ∈ W) (hq : q ∈ W) :
    (∫ s, intervalVolumeEstimator M ρ p q s ∂law ρ) =
      M.volume (alexandrovInterval M p q) ∧
    Var[intervalVolumeEstimator M ρ p q; law ρ] =
      M.volume (alexandrovInterval M p q) / (ρ : ℝ) := by
  sorry

theorem intervalSprinkledCount_relative_scatter
    {M : LorentzianManifold} [MeasurableSpace M.carrier]
    {W : Set M.carrier} {law : ℝ≥0 → Measure (ℕ × (ℕ → M.carrier))}
    (h : IntervalSprinklingFaithful M W law)
    {p q : M.carrier} (hp : p ∈ W) (hq : q ∈ W)
    (hV : 0 < M.volume (alexandrovInterval M p q)) :
    (∀ ρ : ℝ≥0, 0 < ρ →
      0 < intervalRelativeScatter M law ρ p q ∧
      intervalRelativeScatter M law ρ p q *
        Real.sqrt ((ρ : ℝ) * M.volume (alexandrovInterval M p q)) = 1) ∧
    Tendsto (fun ρ : ℝ≥0 => intervalRelativeScatter M law ρ p q) atTop (𝓝 0) := by
  sorry

theorem intervalVolumeEstimator_chebyshev_and_tendsto
    {M : LorentzianManifold} [MeasurableSpace M.carrier]
    {W : Set M.carrier} {law : ℝ≥0 → Measure (ℕ × (ℕ → M.carrier))}
    (h : IntervalSprinklingFaithful M W law)
    {p q : M.carrier} (hp : p ∈ W) (hq : q ∈ W)
    {δ : ℝ} (hδ : 0 < δ) :
    (∀ ρ : ℝ≥0, 0 < ρ →
      (law ρ).real
        {s | δ ≤ |intervalVolumeEstimator M ρ p q s - M.volume (alexandrovInterval M p q)|} ≤
          M.volume (alexandrovInterval M p q) / ((ρ : ℝ) * δ ^ 2)) ∧
    Tendsto (fun ρ : ℝ≥0 =>
      (law ρ).real
        {s | δ ≤ |intervalVolumeEstimator M ρ p q s - M.volume (alexandrovInterval M p q)|})
      atTop (𝓝 0) := by
  sorry

theorem intervalSprinkledCount_not_ae_const_of_pos
    {M : LorentzianManifold} [MeasurableSpace M.carrier]
    {W : Set M.carrier} {law : ℝ≥0 → Measure (ℕ × (ℕ → M.carrier))}
    (h : IntervalSprinklingFaithful M W law)
    {ρ : ℝ≥0} (hρ : 0 < ρ) {p q : M.carrier} (hp : p ∈ W) (hq : q ∈ W)
    (hV : 0 < M.volume (alexandrovInterval M p q)) :
    0 < Var[intervalSprinkledCount M p q; law ρ] ∧
    ¬ (∀ᵐ s ∂law ρ, intervalSprinkledCount M p q s =
        (ρ : ℝ) * M.volume (alexandrovInterval M p q)) := by
  sorry

theorem sprinkledCausalVolume_eq_intervalSprinkledCount
    (Ω : Coordinates → ℝ) (s : ℕ × (ℕ → Event4))
    (hinj : Function.Injective (samplePrefix4 s.1 s.2))
    (x y : SprinkledEvent4 (sprinkledFinset4 s)) :
    letI : CausalSet (SprinkledEvent4 (sprinkledFinset4 s)) :=
      sprinkledCausalSet4 (sprinkledFinset4 s)
    (causalVolume x y : ℝ) =
      intervalSprinkledCount (metricFieldSpacetime Ω)
        ((sprinkledFaithfulEmbedding4 (sprinkledFinset4 s) Ω).map x)
        ((sprinkledFaithfulEmbedding4 (sprinkledFinset4 s) Ω).map y) s := by
  sorry

theorem poissonSpatial_finiteVolume_intervalSprinklingFaithful
    {M : LorentzianManifold} [MeasurableSpace M.carrier]
    {W : Set M.carrier} {ν : Measure M.carrier}
    [IsFiniteMeasure ν] [NeZero ν]
    (hconv : ∀ p ∈ W, ∀ q ∈ W, alexandrovInterval M p q ⊆ W)
    (hmeas : ∀ p ∈ W, ∀ q ∈ W, MeasurableSet (alexandrovInterval M p q))
    (hvol : ∀ p ∈ W, ∀ q ∈ W,
      ν.real (alexandrovInterval M p q) = M.volume (alexandrovInterval M p q)) :
    IntervalSprinklingFaithful M W (fun ρ => PoissonSpatial.finiteVolumeLaw ρ ν) ∧
    ∀ (ρ : ℝ≥0) (p : M.carrier), p ∈ W → ∀ q ∈ W,
      (PoissonSpatial.finiteVolumeLaw ρ ν).map (intervalSprinkledCount M p q) =
        (poissonMeasure (ρ * (ν (alexandrovInterval M p q)).toNNReal)).map
          (fun n : ℕ => (n : ℝ)) := by
  sorry

theorem minkowskiMetricSpacetime_intervalSprinklingFaithful (D : Diamond4) :
    @IntervalSprinklingFaithful minkowskiMetricSpacetime
      (inferInstanceAs (MeasurableSpace Event4)) D.region
      (fun ρ => poissonLaw4 D (intensity4 D ρ)) := by
  sorry

theorem metricFieldSpacetime_exists_intervalSprinklingFaithful
    {Ω : Coordinates → ℝ} (hΩ_cont : Continuous Ω) (hΩ_pos : ∀ x : Coordinates, 0 < Ω x)
    (D : Diamond4) :
    ∃ (hfin : IsFiniteMeasure ((conformalVolumeMeasure4 Ω).restrict D.region))
      (hne : NeZero ((conformalVolumeMeasure4 Ω).restrict D.region)),
      @IntervalSprinklingFaithful (metricFieldSpacetime Ω)
        (inferInstanceAs (MeasurableSpace Event4)) D.region
        (fun ρ => @PoissonSpatial.finiteVolumeLaw Event4 _ ρ
          ((conformalVolumeMeasure4 Ω).restrict D.region) hfin hne) := by
  sorry

end IntervalSprinklingTheorems

section WitnessesAndControls

theorem minkowskiUnitDiamond_intervalSprinklingFaithful :
    @IntervalSprinklingFaithful minkowskiMetricSpacetime
      (inferInstanceAs (MeasurableSpace Event4)) unitDiamond4.region
      (fun ρ => poissonLaw4 unitDiamond4 (intensity4 unitDiamond4 ρ)) := by
  sorry

theorem minkowskiUnitDiamond_intervalSprinklingFaithful_nontrivial :
    let I := alexandrovInterval minkowskiMetricSpacetime
      unitDiamond4.past unitDiamond4.future
    let μ := poissonLaw4 unitDiamond4 (intensity4 unitDiamond4 1)
    let S : Finset Event4 := {(0, 0), (1, 0)}
    minkowskiMetricSpacetime.volume I = Real.pi / 24 ∧
    0 < minkowskiMetricSpacetime.volume I ∧
    (∫ s, intervalSprinkledCount minkowskiMetricSpacetime
      unitDiamond4.past unitDiamond4.future s ∂μ) = Real.pi / 24 ∧
    Var[intervalSprinkledCount minkowskiMetricSpacetime
      unitDiamond4.past unitDiamond4.future; μ] = Real.pi / 24 ∧
    IsEmpty (@VolumeFaithfulEmbedding (SprinkledEvent4 S)
      (sprinkledCausalSet4 S) minkowskiMetricSpacetime) := by
  sorry

theorem expConformalUnitDiamond_intervalSprinklingFaithful_witness :
    let S : Finset Event4 := {(0, 0), (1, 0)}
    0 < (metricFieldSpacetime expConformalFactor4).volume unitDiamond4.region ∧
    (∃ (hfin : IsFiniteMeasure
        ((conformalVolumeMeasure4 expConformalFactor4).restrict unitDiamond4.region))
      (hne : NeZero
        ((conformalVolumeMeasure4 expConformalFactor4).restrict unitDiamond4.region)),
      @IntervalSprinklingFaithful (metricFieldSpacetime expConformalFactor4)
        (inferInstanceAs (MeasurableSpace Event4)) unitDiamond4.region
        (fun ρ => @PoissonSpatial.finiteVolumeLaw Event4 _ ρ
          ((conformalVolumeMeasure4 expConformalFactor4).restrict unitDiamond4.region)
          hfin hne)) ∧
    IsEmpty (@VolumeFaithfulEmbedding (SprinkledEvent4 S)
      (sprinkledCausalSet4 S) (metricFieldSpacetime expConformalFactor4)) := by
  sorry

theorem intervalSprinklingFaithful_negative_controls :
    ¬ @IntervalSprinklingFaithful minkowskiMetricSpacetime
      (inferInstanceAs (MeasurableSpace Event4)) unitDiamond4.region
      (fun ρ => poissonLaw4 unitDiamond4 (intensity4 unitDiamond4 (2 * ρ))) ∧
    ¬ @IntervalSprinklingFaithful (metricFieldSpacetime (fun _ => 2))
      (inferInstanceAs (MeasurableSpace Event4)) unitDiamond4.region
      (fun ρ => poissonLaw4 unitDiamond4 (intensity4 unitDiamond4 ρ)) ∧
    ¬ @IntervalSprinklingFaithful minkowskiMetricSpacetime
      (inferInstanceAs (MeasurableSpace Event4)) unitDiamond4.region
      (fun _ => (Measure.dirac ((0 : ℕ), fun _ : ℕ => ((0 : ℝ), (0 : Space3))) :
        Measure (ℕ × (ℕ → Event4)))) ∧
    ¬ @IntervalSprinklingFaithful minkowskiMetricSpacetime
      (inferInstanceAs (MeasurableSpace Event4))
      (unitDiamond4.region \ {((1 / 2 : ℝ), (0 : Space3))})
      (fun ρ => poissonLaw4 unitDiamond4 (intensity4 unitDiamond4 ρ)) := by
  sorry

end WitnessesAndControls

assert_pure_kernel IsFutureDirectedCausalVec
assert_pure_kernel IsFutureDirectedTimelikeVec
assert_pure_kernel IsFutureDirectedNullVec
assert_pure_kernel CausalCurveSegment
assert_pure_kernel MetricCausalOrder
assert_pure_kernel MetricChronologicalOrder
assert_pure_kernel expConformalFactor4
assert_pure_kernel alexandrovInterval
assert_pure_kernel intervalSprinkledCount
assert_pure_kernel intervalVolumeEstimator
assert_pure_kernel intervalRelativeScatter
assert_pure_kernel conformalVolumeMeasure4
assert_pure_kernel IntervalSprinklingFaithful

end PhysProof.Pregeometry.ConformalCausalAndSprinklingFaithfulness
