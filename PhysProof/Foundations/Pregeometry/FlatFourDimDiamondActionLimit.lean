import PhysProof.Foundations.Pregeometry.BenincasaDowkerAction
import PhysProof.Foundations.Pregeometry.BenincasaDowkerFourDimensionalCoefficients
import PhysProof.Foundations.Pregeometry.BenincasaDowkerFourDimensionalCone
import PhysProof.Foundations.Pregeometry.BenincasaDowkerFourDimensionalVolume
import PhysProof.Foundations.Pregeometry.MyrheimMeyer4DSprinkling
import PhysProof.Foundations.Pregeometry.MyrheimMeyer4DPoissonConsistency
import PhysProof.Foundations.Pregeometry.FaithfulEmbedding
import PhysProof.Foundations.Pregeometry.CurvedVolumeMetricRecovery
import PhysProof.Physics.Gravity.SpacetimePointDictionary
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! Flat 4D Diamond Action Limit and Metric Embedding — Mean 4D BD action on a flat height-2τ diamond tends to 4πτ² as ρ → ∞, and finite sprinklings embed in real metric fields; mean only, flat 4D only. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open PhysProof.Pregeometry
open PhysProof.Pregeometry.BenincasaDowkerFourDimensional
open PhysProof.Pregeometry.CurvedVolumeMetricRecovery
open PhysProof.MyrheimMeyer4DSprinkling
open PhysProof.MyrheimMeyer4DPoissonConsistency
open PhysProof.SpacetimePointDictionary
open PhysProof.CoordinateCurvature
open PhysProof.EinsteinFromClausius (Coordinates)
open scoped BigOperators ENNReal NNReal ContDiff

namespace PhysProof.Pregeometry.FlatFourDimDiamondActionLimit

section MetricFieldSpacetimeDefinitions

def conformallyFlatMetric4 (Ω : Coordinates → ℝ) : Coordinates → Matrix (Fin 4) (Fin 4) ℝ :=
  fun x => Ω x • CurvedNullToTensor.minkowskiMat (d := 4)

def flatMinkowskiMetric4 : Coordinates → Matrix (Fin 4) (Fin 4) ℝ :=
  conformallyFlatMetric4 (fun _ => 1)

private theorem precedes4_antisymm {p q : Event4} (hpq : Precedes4 p q) (hqp : Precedes4 q p) :
    p = q := by
  unfold Precedes4 at hpq hqp
  have h1 : p.1 = q.1 := by
    have hnn1 : 0 ≤ ‖q.2 - p.2‖ := norm_nonneg _
    have hnn2 : 0 ≤ ‖p.2 - q.2‖ := norm_nonneg _
    linarith
  have h2 : ‖q.2 - p.2‖ = 0 := by
    have hnn : 0 ≤ ‖q.2 - p.2‖ := norm_nonneg _
    linarith
  have h3 : q.2 = p.2 := sub_eq_zero.mp (norm_eq_zero.mp h2)
  exact Prod.ext h1 h3.symm

def metricFieldSpacetime (Ω : Coordinates → ℝ) : LorentzianManifold where
  carrier := Event4
  dim := 4
  causalOrder := Precedes4
  volume := fun S => (lorentzianVolume (conformallyFlatMetric4 Ω) (event4ToCoordinates '' S)).toReal
  causal_refl := precedes4_refl
  causal_antisymm := fun _ _ => precedes4_antisymm
  causal_trans := fun _ _ _ => precedes4_trans
  volume_nonneg := fun _ => ENNReal.toReal_nonneg

def minkowskiMetricSpacetime : LorentzianManifold :=
  metricFieldSpacetime (fun _ => 1)

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure SprinkledEvent4 (S : Finset Event4) where
  val : Event4
  mem : val ∈ S

private theorem sprinkledEvent4_ext {S : Finset Event4} {a b : SprinkledEvent4 S}
    (h : a.val = b.val) : a = b := by
  cases a
  cases b
  cases h
  rfl

def sprinkledEvent4Equiv (S : Finset Event4) : SprinkledEvent4 S ≃ {x : Event4 // x ∈ S} where
  toFun a := ⟨a.val, a.mem⟩
  invFun a := ⟨a.val, a.property⟩
  left_inv a := by cases a; rfl
  right_inv a := by cases a; rfl

set_option warn.classDefReducibility false in
def sprinkledFintype4 (S : Finset Event4) : Fintype (SprinkledEvent4 S) :=
  Fintype.ofEquiv {x : Event4 // x ∈ S} (sprinkledEvent4Equiv S).symm

set_option warn.classDefReducibility false in
def sprinkledPartialOrder4 (S : Finset Event4) : PartialOrder (SprinkledEvent4 S) where
  le a b := Precedes4 a.val b.val
  lt a b := Precedes4 a.val b.val ∧ ¬ Precedes4 b.val a.val
  le_refl a := precedes4_refl a.val
  le_trans _ _ _ := precedes4_trans
  le_antisymm _ _ h1 h2 := sprinkledEvent4_ext (precedes4_antisymm h1 h2)
  lt_iff_le_not_ge _ _ := Iff.rfl

set_option warn.classDefReducibility false in
def sprinkledCausalSet4 (S : Finset Event4) : CausalSet (SprinkledEvent4 S) :=
  letI : PartialOrder (SprinkledEvent4 S) := sprinkledPartialOrder4 S
  letI : Fintype (SprinkledEvent4 S) := sprinkledFintype4 S
  letI : DecidableLE (SprinkledEvent4 S) := Classical.decRel _
  letI : DecidableLT (SprinkledEvent4 S) := Classical.decRel _
  { toPartialOrder := sprinkledPartialOrder4 S
    toLocallyFiniteOrder := Fintype.toLocallyFiniteOrder
    countable := Finite.to_countable }

def sprinkledFaithfulEmbedding4 (S : Finset Event4) (Ω : Coordinates → ℝ) :
    @FaithfulEmbedding (SprinkledEvent4 S) (sprinkledCausalSet4 S) (metricFieldSpacetime Ω) :=
  letI : CausalSet (SprinkledEvent4 S) := sprinkledCausalSet4 S
  { map := SprinkledEvent4.val
    injective := fun _ _ h => sprinkledEvent4_ext h
    order_preserving := fun _ _ => Iff.rfl }

end MetricFieldSpacetimeDefinitions

section SprinkledActionDefinitions

def sprinkledFinset4 (s : ℕ × (ℕ → Event4)) : Finset Event4 :=
  (Finset.univ : Finset (Fin s.1)).image (samplePrefix4 s.1 s.2)

def causalSetIntervalCount4 (k : ℕ) (S : Finset Event4) : ℝ :=
  open Classical in
  ∑ x ∈ S, ∑ y ∈ S,
    if Precedes4 x y ∧ x ≠ y then
      if (S.filter (fun z => z ≠ x ∧ z ≠ y ∧ Precedes4 x z ∧ Precedes4 z y)).card = k
      then (1 : ℝ) else 0
    else 0

def causalSetAction4d (S : Finset Event4) : ℝ :=
  bdElementCoefficient 4 * (S.card : ℝ) +
    ∑ k ∈ Finset.range 4, bdCoefficient 4 k * causalSetIntervalCount4 k S

def sprinkledIntervalCount4 (k : ℕ) (s : ℕ × (ℕ → Event4)) : ℝ :=
  causalSetIntervalCount4 k (sprinkledFinset4 s)

def sprinkledAction4d (s : ℕ × (ℕ → Event4)) : ℝ :=
  causalSetAction4d (sprinkledFinset4 s)

def diamondMomentFactor (n : ℕ) : ℝ :=
  3 / (((n + 1 : ℕ) : ℝ) ^ 2 * (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3))

def diamondIntervalSeriesTerm (r : ℝ) (k m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m * r ^ (k + m + 2) / ((k.factorial : ℝ) * (m.factorial : ℝ)) *
    diamondMomentFactor (k + m) * diamondMomentFactor (k + m + 1)

def flat4DBracketSeriesTerm (N : ℝ) (i : ℕ) : ℝ :=
  (-1 : ℝ) ^ i * N ^ (i + 1) / (((i + 1).factorial : ℕ) : ℝ) *
    (3 / (((i + 1 : ℕ) : ℝ) * (2 * (i : ℝ) + 1) * (2 * (i : ℝ) + 3)))

def flat4DActionBracket (N : ℝ) : ℝ :=
  if N ≤ 0 then 0
  else 3 * Real.sqrt N *
    ∫ u in Set.Ioo (0 : ℝ) (Real.sqrt N),
      ((1 - Real.exp (-(u ^ 2))) / u ^ 2) * (1 - u / Real.sqrt N) ^ 2

def normalizedFlat4DActionBracket (N : ℝ) : ℝ :=
  if N ≤ 0 then 0 else flat4DActionBracket N / Real.sqrt N

def scaledMeanAction4D (D : Diamond4) (ρ : ℝ≥0) : ℝ :=
  if (ρ : ℝ) = 0 then 0
  else (Real.sqrt (ρ : ℝ))⁻¹ * ∫ s, sprinkledAction4d s ∂poissonLaw4 D (intensity4 D ρ)

def diamondJointArea (D : Diamond4) : ℝ :=
  Real.pi * D.properTime ^ 2

def heightTwoTauDiamond (τ : ℝ) (hτ : 0 < τ) : Diamond4 :=
  centeredDiamond4 (2 * τ) (by positivity)

def boostedDiamond4 : Diamond4 :=
  ⟨(0, 0), (5, (3 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)), by
    change ‖(3 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) - 0‖ < 5 - 0
    rw [sub_zero, sub_zero, norm_smul, Real.norm_of_nonneg (by norm_num),
      PiLp.norm_single, norm_one, mul_one]
    norm_num⟩

end SprinkledActionDefinitions

section MetricFieldEmbeddingTheorems

theorem conformallyFlatMetric4_isMetricOn {Ω : Coordinates → ℝ}
    (hΩ_smooth : ContDiff ℝ ∞ Ω) (hΩ_pos : ∀ x : Coordinates, 0 < Ω x) :
    IsMetricOn (conformallyFlatMetric4 Ω) Set.univ ∧
    ∀ x : Coordinates, volDensity (conformallyFlatMetric4 Ω) x = Ω x ^ 2 := by
  sorry

theorem minkowskiMetricSpacetime_causalOrder_iff_metric (p q : Event4) :
    minkowskiMetricSpacetime.causalOrder p q ↔
      coordinatesCausal (event4ToCoordinates p) (event4ToCoordinates q) := by
  sorry

theorem minkowskiMetricSpacetime_volume_diamond (D : Diamond4) :
    minkowskiMetricSpacetime.volume D.region = Real.pi * D.properTime ^ 4 / 24 ∧
    minkowskiMetricSpacetime.volume D.openRegion = Real.pi * D.properTime ^ 4 / 24 := by
  sorry

theorem metricFieldSpacetime_no_volumeFaithfulEmbedding {C : Type*} [CausalSet C]
    (x : C) (Ω : Coordinates → ℝ) :
    IsEmpty (VolumeFaithfulEmbedding C (metricFieldSpacetime Ω)) := by
  sorry

theorem sprinkledFaithfulEmbedding4_minkowski_witness :
    let S : Finset Event4 := {(0, 0), (1, 0)}
    let e := sprinkledFaithfulEmbedding4 S (fun _ => 1)
    minkowskiMetricSpacetime.dim = 4 ∧
    IsMetricOn flatMinkowskiMetric4 Set.univ ∧
    minkowskiMetricSpacetime.volume unitDiamond4.region = Real.pi / 24 ∧
    minkowskiMetricSpacetime.causalOrder
      (@FaithfulEmbedding.map _ (sprinkledCausalSet4 S) _ e ⟨(0, 0), by simp [S]⟩)
      (@FaithfulEmbedding.map _ (sprinkledCausalSet4 S) _ e ⟨(1, 0), by simp [S]⟩) ∧
    IsEmpty (@VolumeFaithfulEmbedding (SprinkledEvent4 S) (sprinkledCausalSet4 S)
      (metricFieldSpacetime (fun _ => 1))) := by
  sorry

end MetricFieldEmbeddingTheorems

section FlatFourDimActionLimitTheorems

theorem benincasaDowkerAction_four_eq_causalSetAction4d (S : Finset Event4) {maxK : ℕ}
    (hmaxK : 3 ≤ maxK) :
    @benincasaDowkerAction (SprinkledEvent4 S) (sprinkledCausalSet4 S)
      (Classical.decEq _) (sprinkledFintype4 S) (Classical.decRel _) 4 maxK =
      causalSetAction4d S := by
  sorry

theorem benincasaDowkerAction_four_eq_sprinkledAction4d (s : ℕ × (ℕ → Event4)) {maxK : ℕ}
    (hmaxK : 3 ≤ maxK) :
    @benincasaDowkerAction (SprinkledEvent4 (sprinkledFinset4 s))
      (sprinkledCausalSet4 (sprinkledFinset4 s))
      (Classical.decEq _) (sprinkledFintype4 (sprinkledFinset4 s)) (Classical.decRel _) 4 maxK =
      sprinkledAction4d s := by
  sorry

theorem integrable_sprinkledAction4d (D : Diamond4) (r : ℝ≥0) :
    Integrable sprinkledAction4d (poissonLaw4 D r) := by
  sorry

theorem expected_sprinkledIntervalCount4_series (D : Diamond4) (r : ℝ≥0) (k : ℕ) :
    HasSum (diamondIntervalSeriesTerm (r : ℝ) k)
      (∫ s, sprinkledIntervalCount4 k s ∂poissonLaw4 D r) := by
  sorry

theorem flat4DActionBracket_hasSum {N : ℝ} (hN : 0 ≤ N) :
    HasSum (flat4DBracketSeriesTerm N) (flat4DActionBracket N) := by
  sorry

theorem expected_sprinkledAction4d_eq_exact (D : Diamond4) (ρ : ℝ≥0) :
    ∫ s, sprinkledAction4d s ∂poissonLaw4 D (intensity4 D ρ) =
      bdElementCoefficient 4 * flat4DActionBracket (intensity4 D ρ : ℝ) := by
  sorry

theorem expected_sprinkledAction4d_finiteVolume_eq_exact (D : Diamond4) (ρ : ℝ≥0) :
    ∫ s, sprinkledAction4d s
        ∂PoissonSpatial.finiteVolumeLaw ρ ((volume : Measure Event4).restrict D.region) =
      bdElementCoefficient 4 * flat4DActionBracket (intensity4 D ρ : ℝ) := by
  sorry

theorem flat4DActionBracket_pos_and_lt_limit {N : ℝ} (hN : 0 < N) :
    0 < flat4DActionBracket N ∧
    normalizedFlat4DActionBracket N < 3 * Real.sqrt Real.pi := by
  sorry

theorem normalizedFlat4DActionBracket_tendsto :
    Tendsto normalizedFlat4DActionBracket atTop (𝓝 (3 * Real.sqrt Real.pi)) := by
  sorry

theorem scaledMeanAction4D_tendsto_jointArea (D : Diamond4) :
    Tendsto (scaledMeanAction4D D) atTop (𝓝 (diamondJointArea D)) := by
  sorry

theorem scaledMeanAction4D_heightTwoTau_tendsto {τ : ℝ} (hτ : 0 < τ) :
    diamondJointArea (heightTwoTauDiamond τ hτ) = 4 * Real.pi * τ ^ 2 ∧
    (volume : Measure Event4).real (heightTwoTauDiamond τ hτ).region =
      2 * Real.pi / 3 * τ ^ 4 ∧
    Tendsto (scaledMeanAction4D (heightTwoTauDiamond τ hτ)) atTop
      (𝓝 (4 * Real.pi * τ ^ 2)) := by
  sorry

end FlatFourDimActionLimitTheorems

section Witnesses

theorem heightTwoTau_unit_witness :
    let D := heightTwoTauDiamond 1 one_pos
    D.properTime = 2 ∧
    (volume : Measure Event4).real D.region = 2 * Real.pi / 3 ∧
    diamondJointArea D = 4 * Real.pi ∧
    0 < scaledMeanAction4D D 1 ∧
    scaledMeanAction4D D 1 < 4 * Real.pi ∧
    Tendsto (scaledMeanAction4D D) atTop (𝓝 (4 * Real.pi)) := by
  sorry

theorem boosted_diamond_witness :
    boostedDiamond4.properTime = 4 ∧
    diamondJointArea boostedDiamond4 = 16 * Real.pi ∧
    Tendsto (scaledMeanAction4D boostedDiamond4) atTop (𝓝 (16 * Real.pi)) := by
  sorry

theorem causalSetAction4d_singleton_and_chain_witness :
    causalSetAction4d ({((0 : ℝ), (0 : Space3))} : Finset Event4) = bdElementCoefficient 4 ∧
    causalSetAction4d ({((0 : ℝ), (0 : Space3))} : Finset Event4) * Real.sqrt 6 = 4 ∧
    causalSetAction4d ({((0 : ℝ), (0 : Space3)), ((1 : ℝ), (0 : Space3))} : Finset Event4) =
      bdElementCoefficient 4 ∧
    causalSetAction4d
      ({((0 : ℝ), (0 : Space3)), ((1 : ℝ), (0 : Space3)), ((2 : ℝ), (0 : Space3))} : Finset Event4) =
      10 * bdElementCoefficient 4 := by
  sorry

end Witnesses

assert_pure_kernel conformallyFlatMetric4
assert_pure_kernel flatMinkowskiMetric4
assert_pure_kernel metricFieldSpacetime
assert_pure_kernel minkowskiMetricSpacetime
assert_pure_kernel sprinkledEvent4Equiv
assert_pure_kernel sprinkledFintype4
assert_pure_kernel sprinkledPartialOrder4
assert_pure_kernel sprinkledCausalSet4
assert_pure_kernel sprinkledFaithfulEmbedding4
assert_pure_kernel sprinkledFinset4
assert_pure_kernel causalSetIntervalCount4
assert_pure_kernel causalSetAction4d
assert_pure_kernel sprinkledIntervalCount4
assert_pure_kernel sprinkledAction4d
assert_pure_kernel diamondMomentFactor
assert_pure_kernel diamondIntervalSeriesTerm
assert_pure_kernel flat4DBracketSeriesTerm
assert_pure_kernel flat4DActionBracket
assert_pure_kernel normalizedFlat4DActionBracket
assert_pure_kernel scaledMeanAction4D
assert_pure_kernel diamondJointArea
assert_pure_kernel heightTwoTauDiamond
assert_pure_kernel boostedDiamond4

end PhysProof.Pregeometry.FlatFourDimDiamondActionLimit
