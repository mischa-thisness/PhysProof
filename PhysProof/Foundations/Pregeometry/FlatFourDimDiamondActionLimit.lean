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

/-! Flat 4D Diamond Action Limit and Metric Embedding — (√ρ)⁻¹-scaled mean 4D BD action on a flat height-2τ diamond tends to 4πτ² as ρ → ∞; finite sets order-embed in conformally flat metrics (no volume-faithful); mean, flat 4D only. -/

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

private theorem minkowskiMat4_symm :
    Matrix.transpose (CurvedNullToTensor.minkowskiMat (d := 4)) =
      CurvedNullToTensor.minkowskiMat (d := 4) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [CurvedNullToTensor.minkowskiMat, CurvedNullToTensor.minkowskiDiag]

theorem conformallyFlatMetric4_isMetricOn {Ω : Coordinates → ℝ}
    (hΩ_smooth : ContDiff ℝ ∞ Ω) (hΩ_pos : ∀ x : Coordinates, 0 < Ω x) :
    IsMetricOn (conformallyFlatMetric4 Ω) Set.univ ∧
    ∀ x : Coordinates, volDensity (conformallyFlatMetric4 Ω) x = Ω x ^ 2 := by
  have hdet : ∀ x : Coordinates, (conformallyFlatMetric4 Ω x).det = -(Ω x ^ 4) := by
    intro x
    unfold conformallyFlatMetric4
    rw [Matrix.det_smul, Fintype.card_fin, CurvedVolumeMetricRecovery.minkowskiMat_det (d := 4)]
    ring
  refine ⟨?_, ?_⟩
  · refine ⟨isOpen_univ, ?_, ?_, ?_⟩
    · intro a b
      have heq : (fun x : Coordinates => conformallyFlatMetric4 Ω x a b) =
          fun x => Ω x * CurvedNullToTensor.minkowskiMat (d := 4) a b := funext fun _ => rfl
      rw [heq]
      exact (hΩ_smooth.mul contDiff_const).contDiffOn
    · intro x _
      unfold conformallyFlatMetric4
      rw [Matrix.transpose_smul, minkowskiMat4_symm]
    · intro x _
      rw [hdet x]
      have hpos := hΩ_pos x
      exact neg_ne_zero.mpr (pow_ne_zero 4 hpos.ne')
  · intro x
    unfold volDensity
    rw [hdet x, abs_neg, abs_of_nonneg (pow_nonneg (hΩ_pos x).le 4)]
    have hsq : Ω x ^ 4 = (Ω x ^ 2) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (sq_nonneg _)]

theorem minkowskiMetricSpacetime_causalOrder_iff_metric (p q : Event4) :
    minkowskiMetricSpacetime.causalOrder p q ↔
      coordinatesCausal (event4ToCoordinates p) (event4ToCoordinates q) :=
  precedes4_iff_coordinatesCausal p q

private theorem volume_event4ToCoordinates_image {S : Set Event4} (hS : MeasurableSet S) :
    (volume : Measure Coordinates) (event4ToCoordinates '' S) = (volume : Measure Event4) S := by
  have himg : event4ToCoordinates '' S = event4ToCoordinates.symm ⁻¹' S := by
    ext y
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro hy
      exact ⟨event4ToCoordinates.symm y, hy, by simp⟩
  rw [himg]
  exact event4ToCoordinates_symm_measurePreserving.measure_preimage hS.nullMeasurableSet

theorem minkowskiMetricSpacetime_volume_diamond (D : Diamond4) :
    minkowskiMetricSpacetime.volume D.region = Real.pi * D.properTime ^ 4 / 24 ∧
    minkowskiMetricSpacetime.volume D.openRegion = Real.pi * D.properTime ^ 4 / 24 := by
  have hvol1 : ∀ x : Coordinates, volDensity (conformallyFlatMetric4 (fun _ => 1)) x = 1 := by
    intro x
    have h := (conformallyFlatMetric4_isMetricOn contDiff_const (fun _ => one_pos)).2 x
    simpa using h
  have hlor : ∀ S : Set Event4, MeasurableSet S →
      minkowskiMetricSpacetime.volume S = ((volume : Measure Event4) S).toReal := by
    intro S hS
    change (lorentzianVolume (conformallyFlatMetric4 (fun _ => 1))
      (event4ToCoordinates '' S)).toReal = _
    unfold lorentzianVolume
    simp_rw [hvol1, ENNReal.ofReal_one]
    rw [setLIntegral_one, volume_event4ToCoordinates_image hS]
  have hτ : 0 < D.properTime := D.properTime_pos
  refine ⟨?_, ?_⟩
  · rw [hlor D.region D.measurableSet_region, D.volume_region,
      ENNReal.toReal_ofReal (by positivity)]
  · rw [hlor D.openRegion D.isOpen_openRegion.measurableSet, D.volume_openRegion,
      ENNReal.toReal_ofReal (by positivity)]

theorem metricFieldSpacetime_no_volumeFaithfulEmbedding {C : Type*} [CausalSet C]
    (x : C) (Ω : Coordinates → ℝ) :
    IsEmpty (VolumeFaithfulEmbedding C (metricFieldSpacetime Ω)) := by
  constructor
  intro e
  have hv := e.interval_volume x x
  rw [causalVolume_self x, Nat.cast_one, Set.Icc_self, Set.image_singleton] at hv
  change (lorentzianVolume (conformallyFlatMetric4 Ω)
    (event4ToCoordinates '' {e.toFaithfulEmbedding.map x})).toReal = 1 at hv
  have himg : (event4ToCoordinates : Event4 → Coordinates) '' {e.toFaithfulEmbedding.map x} =
      {event4ToCoordinates (e.toFaithfulEmbedding.map x)} := Set.image_singleton
  rw [himg] at hv
  have hzero : lorentzianVolume (conformallyFlatMetric4 Ω)
      {event4ToCoordinates (e.toFaithfulEmbedding.map x)} = 0 := by
    unfold lorentzianVolume
    rw [Measure.restrict_eq_zero.mpr (measure_singleton _), lintegral_zero_measure]
  rw [hzero, ENNReal.toReal_zero] at hv
  norm_num at hv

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
  let S : Finset Event4 := {(0, 0), (1, 0)}
  refine ⟨rfl, (conformallyFlatMetric4_isMetricOn contDiff_const fun _ => one_pos).1, ?_, ?_, ?_⟩
  · have h := (minkowskiMetricSpacetime_volume_diamond unitDiamond4).1
    rw [unitDiamond4_properTime] at h
    simpa using h
  · change Precedes4 ((0 : ℝ), (0 : Space3)) ((1 : ℝ), (0 : Space3))
    unfold Precedes4
    norm_num
  · let : CausalSet (SprinkledEvent4 S) := sprinkledCausalSet4 S
    exact metricFieldSpacetime_no_volumeFaithfulEmbedding
      (⟨(0, 0), by simp [S]⟩ : SprinkledEvent4 S) (fun _ => 1)

end MetricFieldEmbeddingTheorems

section FlatFourDimActionLimitTheorems

theorem benincasaDowkerAction_four_eq_causalSetAction4d (S : Finset Event4) {maxK : ℕ}
    (hmaxK : 3 ≤ maxK) :
    @benincasaDowkerAction (SprinkledEvent4 S) (sprinkledCausalSet4 S)
      (Classical.decEq _) (sprinkledFintype4 S) (Classical.decRel _) 4 maxK =
      causalSetAction4d S := by
  classical
  let : CausalSet (SprinkledEvent4 S) := sprinkledCausalSet4 S
  let : Fintype (SprinkledEvent4 S) := sprinkledFintype4 S
  have hcard : Fintype.card (SprinkledEvent4 S) = S.card := by
    rw [Fintype.card_congr (sprinkledEvent4Equiv S), Fintype.card_coe]
  have hinter : ∀ a b : SprinkledEvent4 S,
      (@openCausalInterval (SprinkledEvent4 S) (sprinkledCausalSet4 S) (Classical.decEq _)
        (sprinkledFintype4 S) (Classical.decRel _) a b).card =
      (S.filter (fun z => z ≠ a.val ∧ z ≠ b.val ∧ Precedes4 a.val z ∧ Precedes4 z b.val)).card := by
    intro a b
    refine Finset.card_bij (fun z _ => z.val) ?_ ?_ ?_
    · intro z hz
      simp only [openCausalInterval, causalInterval, Finset.mem_filter, Finset.mem_Icc] at hz ⊢
      refine ⟨z.mem, fun h => hz.2.1 (sprinkledEvent4_ext h),
        fun h => hz.2.2 (sprinkledEvent4_ext h), hz.1.1, hz.1.2⟩
    · intro z₁ _ z₂ _ h
      exact sprinkledEvent4_ext h
    · intro z hz
      simp only [Finset.mem_filter] at hz
      refine ⟨⟨z, hz.1⟩, ?_, rfl⟩
      simp only [openCausalInterval, causalInterval, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hz.2.2.2.1, hz.2.2.2.2⟩,
        fun h => hz.2.1 (congrArg SprinkledEvent4.val h),
        fun h => hz.2.2.1 (congrArg SprinkledEvent4.val h)⟩
  have hrange : ∀ a b : SprinkledEvent4 S,
      (∑ k ∈ Finset.range (maxK + 1),
        bdCoefficient 4 k *
          ((@orderIntervalCount (SprinkledEvent4 S) (sprinkledCausalSet4 S) (Classical.decEq _)
            (sprinkledFintype4 S) (Classical.decRel _) a b k : ℕ) : ℝ)) =
      ∑ k ∈ Finset.range 4,
        bdCoefficient 4 k *
          (if (S.filter (fun z => z ≠ a.val ∧ z ≠ b.val ∧
              Precedes4 a.val z ∧ Precedes4 z b.val)).card = k then (1 : ℝ) else 0) := by
    intro a b
    have hsub : Finset.range 4 ⊆ Finset.range (maxK + 1) :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k _ => ?_
      unfold orderIntervalCount
      rw [hinter a b]
      split_ifs <;> simp
    · intro k hk hnot
      have hge : 4 ≤ k := by
        simp only [Finset.mem_range] at hk hnot
        omega
      rw [bdCoefficient_four_values.2.2.2.2 k hge, zero_mul]
  have hsum_eq : ∀ f : Event4 → Event4 → ℝ,
      (∑ a : SprinkledEvent4 S, ∑ b : SprinkledEvent4 S, f a.val b.val) =
      ∑ x ∈ S, ∑ y ∈ S, f x y := by
    intro f
    have h1 : ∀ g : Event4 → ℝ, (∑ a : SprinkledEvent4 S, g a.val) = ∑ x ∈ S, g x := by
      intro g
      refine Finset.sum_bij (fun a _ => a.val) (fun a _ => a.mem)
        (fun _ _ _ _ h => sprinkledEvent4_ext h) (fun x hx => ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    calc
      (∑ a : SprinkledEvent4 S, ∑ b : SprinkledEvent4 S, f a.val b.val)
        = ∑ a : SprinkledEvent4 S, ∑ y ∈ S, f a.val y :=
          Finset.sum_congr rfl fun a _ => h1 (f a.val)
      _ = ∑ x ∈ S, ∑ y ∈ S, f x y := h1 (fun x => ∑ y ∈ S, f x y)
  unfold benincasaDowkerAction causalSetAction4d causalSetIntervalCount4
  rw [hcard]
  congr 1
  have hpair : ∀ a b : SprinkledEvent4 S,
      (if a ≤ b ∧ a ≠ b then
        ∑ k ∈ Finset.range (maxK + 1),
          bdCoefficient 4 k *
            ((@orderIntervalCount (SprinkledEvent4 S) (sprinkledCausalSet4 S) (Classical.decEq _)
              (sprinkledFintype4 S) (Classical.decRel _) a b k : ℕ) : ℝ)
      else 0) =
      ∑ k ∈ Finset.range 4,
        bdCoefficient 4 k *
          (if Precedes4 a.val b.val ∧ a.val ≠ b.val then
            if (S.filter (fun z => z ≠ a.val ∧ z ≠ b.val ∧
                Precedes4 a.val z ∧ Precedes4 z b.val)).card = k then (1 : ℝ) else 0
          else 0) := by
    intro a b
    have hiff : (a ≤ b ∧ a ≠ b) ↔ (Precedes4 a.val b.val ∧ a.val ≠ b.val) :=
      and_congr Iff.rfl ⟨fun h heq => h (sprinkledEvent4_ext heq),
        fun h heq => h (congrArg SprinkledEvent4.val heq)⟩
    by_cases hp : Precedes4 a.val b.val ∧ a.val ≠ b.val
    · rw [ite_eq_left (hiff.mpr hp), hrange a b]
      refine Finset.sum_congr rfl fun k _ => by rw [ite_eq_left hp]
    · rw [ite_eq_right (fun h => hp (hiff.mp h))]
      symm
      refine Finset.sum_eq_zero fun k _ => by rw [ite_eq_right hp, mul_zero]
  simp_rw [hpair]
  rw [hsum_eq (fun x y => ∑ k ∈ Finset.range 4, bdCoefficient 4 k *
    if Precedes4 x y ∧ x ≠ y then
      if (S.filter (fun z => z ≠ x ∧ z ≠ y ∧ Precedes4 x z ∧ Precedes4 z y)).card = k
      then (1 : ℝ) else 0
    else 0)]
  rw [Finset.sum_comm]
  have hswap : ∀ x ∈ S,
      (∑ y ∈ S, ∑ k ∈ Finset.range 4, bdCoefficient 4 k *
        if Precedes4 x y ∧ x ≠ y then
          if (S.filter (fun z => z ≠ x ∧ z ≠ y ∧ Precedes4 x z ∧ Precedes4 z y)).card = k
          then (1 : ℝ) else 0
        else 0) =
      ∑ k ∈ Finset.range 4, ∑ y ∈ S, bdCoefficient 4 k *
        if Precedes4 x y ∧ x ≠ y then
          if (S.filter (fun z => z ≠ x ∧ z ≠ y ∧ Precedes4 x z ∧ Precedes4 z y)).card = k
          then (1 : ℝ) else 0
        else 0 := fun x _ => Finset.sum_comm
  rw [Finset.sum_comm]
  calc
    (∑ x ∈ S, ∑ y ∈ S, ∑ k ∈ Finset.range 4, bdCoefficient 4 k *
        if Precedes4 x y ∧ x ≠ y then
          if (S.filter (fun z => z ≠ x ∧ z ≠ y ∧ Precedes4 x z ∧ Precedes4 z y)).card = k
          then (1 : ℝ) else 0
        else 0)
      = ∑ x ∈ S, ∑ k ∈ Finset.range 4, ∑ y ∈ S, bdCoefficient 4 k *
          if Precedes4 x y ∧ x ≠ y then
            if (S.filter (fun z => z ≠ x ∧ z ≠ y ∧ Precedes4 x z ∧ Precedes4 z y)).card = k
            then (1 : ℝ) else 0
          else 0 := Finset.sum_congr rfl hswap
    _ = ∑ k ∈ Finset.range 4, ∑ x ∈ S, ∑ y ∈ S, bdCoefficient 4 k *
          if Precedes4 x y ∧ x ≠ y then
            if (S.filter (fun z => z ≠ x ∧ z ≠ y ∧ Precedes4 x z ∧ Precedes4 z y)).card = k
            then (1 : ℝ) else 0
          else 0 := Finset.sum_comm
    _ = ∑ k ∈ Finset.range 4, bdCoefficient 4 k *
          ∑ x ∈ S, ∑ y ∈ S,
            if Precedes4 x y ∧ x ≠ y then
              if (S.filter (fun z => z ≠ x ∧ z ≠ y ∧ Precedes4 x z ∧ Precedes4 z y)).card = k
              then (1 : ℝ) else 0
            else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]

theorem benincasaDowkerAction_four_eq_sprinkledAction4d (s : ℕ × (ℕ → Event4)) {maxK : ℕ}
    (hmaxK : 3 ≤ maxK) :
    @benincasaDowkerAction (SprinkledEvent4 (sprinkledFinset4 s))
      (sprinkledCausalSet4 (sprinkledFinset4 s))
      (Classical.decEq _) (sprinkledFintype4 (sprinkledFinset4 s)) (Classical.decRel _) 4 maxK =
      sprinkledAction4d s :=
  benincasaDowkerAction_four_eq_causalSetAction4d (sprinkledFinset4 s) hmaxK

private def isFirstIdx {n : ℕ} (f : Fin n → Event4) (i : Fin n) : Prop :=
  ∀ i' : Fin n, i' < i → f i' ≠ f i

private theorem measurableSet_isFirstIdx {n : ℕ} (i : Fin n) :
    MeasurableSet {f : Fin n → Event4 | isFirstIdx f i} := by
  have heq : {f : Fin n → Event4 | isFirstIdx f i} =
      ⋂ (i' : Fin n) (_ : i' < i), {f : Fin n → Event4 | f i' ≠ f i} := by
    ext f
    simp [isFirstIdx]
  rw [heq]
  refine MeasurableSet.iInter fun i' => MeasurableSet.iInter fun _ => ?_
  exact (measurableSet_eq_fun (measurable_pi_apply i') (measurable_pi_apply i)).compl

private theorem measurableSet_precedes4_pair {n : ℕ} (i j : Fin n) :
    MeasurableSet {f : Fin n → Event4 | Precedes4 (f i) (f j)} := by
  change MeasurableSet {f : Fin n → Event4 | ‖(f j).2 - (f i).2‖ ≤ (f j).1 - (f i).1}
  exact measurableSet_le (by fun_prop) (by fun_prop)

private theorem image_sum_eq_firstIdx {n : ℕ} {α : Type*} [AddCommMonoid α]
    (f : Fin n → Event4) (g : Event4 → α) :
    open Classical in
    ∑ x ∈ (Finset.univ : Finset (Fin n)).image f, g x =
      ∑ i : Fin n, if isFirstIdx f i then g (f i) else 0 := by
  classical
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun i _ => f i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _
    exact Finset.mem_image_of_mem f (Finset.mem_univ i)
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 : isFirstIdx f i₁ := (Finset.mem_filter.mp hi₁).2
    have h2 : isFirstIdx f i₂ := (Finset.mem_filter.mp hi₂).2
    rcases lt_trichotomy i₁ i₂ with hlt | he | hgt
    · exact (h2 i₁ hlt heq).elim
    · exact he
    · exact (h1 i₂ hgt heq.symm).elim
  · intro x hx
    obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hx
    let T : Finset (Fin n) := Finset.univ.filter (fun j => f j = f i₀)
    have hT : T.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    let i := T.min' hT
    have hiT : i ∈ T := Finset.min'_mem T hT
    have hfi : f i = f i₀ := (Finset.mem_filter.mp hiT).2
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i' hi' heq => ?_⟩, hfi⟩
    have hi'T : i' ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.trans hfi⟩
    exact (not_le_of_gt hi') (Finset.min'_le T i' hi'T)

private theorem fixedCard4_eq_sum {n : ℕ} (f : Fin n → Event4) :
    open Classical in
    (((Finset.univ : Finset (Fin n)).image f).card : ℝ) =
      ∑ i : Fin n, if isFirstIdx f i then (1 : ℝ) else 0 := by
  classical
  have h := image_sum_eq_firstIdx f (fun _ => (1 : ℝ))
  simpa using h

private theorem measurable_fixedCard4 (n : ℕ) :
    Measurable (fun f : Fin n → Event4 =>
      (((Finset.univ : Finset (Fin n)).image f).card : ℝ)) := by
  classical
  have heq : (fun f : Fin n → Event4 =>
      (((Finset.univ : Finset (Fin n)).image f).card : ℝ)) =
      fun f => ∑ i : Fin n, if isFirstIdx f i then (1 : ℝ) else 0 :=
    funext fixedCard4_eq_sum
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun i _ =>
    Measurable.ite (measurableSet_isFirstIdx i) measurable_const measurable_const

private theorem fixedIntervalCount4_eq_sum {n : ℕ} (k : ℕ) (f : Fin n → Event4) :
    open Classical in
    causalSetIntervalCount4 k ((Finset.univ : Finset (Fin n)).image f) =
      ∑ i : Fin n, ∑ j : Fin n,
        if isFirstIdx f i ∧ isFirstIdx f j ∧ Precedes4 (f i) (f j) ∧ f i ≠ f j then
          if (∑ l : Fin n,
              if isFirstIdx f l ∧ f l ≠ f i ∧ f l ≠ f j ∧
                  Precedes4 (f i) (f l) ∧ Precedes4 (f l) (f j)
              then (1 : ℕ) else 0) = k
          then (1 : ℝ) else 0
        else 0 := by
  classical
  unfold causalSetIntervalCount4
  rw [image_sum_eq_firstIdx]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : isFirstIdx f i
  · rw [ite_eq_left hi, image_sum_eq_firstIdx]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : isFirstIdx f j
    · rw [ite_eq_left hj]
      have hcard :
          ((((Finset.univ : Finset (Fin n)).image f).filter
            (fun z => z ≠ f i ∧ z ≠ f j ∧ Precedes4 (f i) z ∧ Precedes4 z (f j))).card : ℕ) =
          ∑ l : Fin n,
            if isFirstIdx f l ∧ f l ≠ f i ∧ f l ≠ f j ∧
                Precedes4 (f i) (f l) ∧ Precedes4 (f l) (f j)
            then (1 : ℕ) else 0 := by
        rw [Finset.card_filter, image_sum_eq_firstIdx]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : isFirstIdx f l <;> simp [hl]
      rw [hcard]
      by_cases hp : Precedes4 (f i) (f j) ∧ f i ≠ f j
      · have hall : isFirstIdx f i ∧ isFirstIdx f j ∧ Precedes4 (f i) (f j) ∧ f i ≠ f j :=
          ⟨hi, hj, hp.1, hp.2⟩
        rw [ite_eq_left hp, ite_eq_left hall]
      · have hnot : ¬ (isFirstIdx f i ∧ isFirstIdx f j ∧ Precedes4 (f i) (f j) ∧ f i ≠ f j) :=
          fun h => hp ⟨h.2.2.1, h.2.2.2⟩
        rw [ite_eq_right hp, ite_eq_right hnot]
    · rw [ite_eq_right hj, ite_eq_right (fun h => hj h.2.1)]
  · rw [ite_eq_right hi]
    symm
    refine Finset.sum_eq_zero fun j _ => ite_eq_right (fun h => hi h.1)

private theorem measurable_fixedIntervalCount4 (n k : ℕ) :
    Measurable (fun f : Fin n → Event4 =>
      causalSetIntervalCount4 k ((Finset.univ : Finset (Fin n)).image f)) := by
  classical
  have heq := funext (fixedIntervalCount4_eq_sum (n := n) k)
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun i _ =>
    Finset.measurable_sum Finset.univ fun j _ => ?_
  have hcond : MeasurableSet {f : Fin n → Event4 |
      isFirstIdx f i ∧ isFirstIdx f j ∧ Precedes4 (f i) (f j) ∧ f i ≠ f j} :=
    (measurableSet_isFirstIdx i).inter
      ((measurableSet_isFirstIdx j).inter
        ((measurableSet_precedes4_pair i j).inter
          (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl))
  have hcnt : Measurable (fun f : Fin n → Event4 =>
      ∑ l : Fin n,
        if isFirstIdx f l ∧ f l ≠ f i ∧ f l ≠ f j ∧
            Precedes4 (f i) (f l) ∧ Precedes4 (f l) (f j)
        then (1 : ℕ) else 0) := by
    refine Finset.measurable_sum Finset.univ fun l _ => ?_
    have hP : MeasurableSet {f : Fin n → Event4 |
        isFirstIdx f l ∧ f l ≠ f i ∧ f l ≠ f j ∧
          Precedes4 (f i) (f l) ∧ Precedes4 (f l) (f j)} :=
      (measurableSet_isFirstIdx l).inter
        ((measurableSet_eq_fun (measurable_pi_apply l) (measurable_pi_apply i)).compl.inter
          ((measurableSet_eq_fun (measurable_pi_apply l) (measurable_pi_apply j)).compl.inter
            ((measurableSet_precedes4_pair i l).inter (measurableSet_precedes4_pair l j))))
    exact Measurable.ite hP measurable_const measurable_const
  exact Measurable.ite hcond
    (Measurable.ite (hcnt (measurableSet_singleton k)) measurable_const measurable_const)
    measurable_const

private theorem measurable_sprinkledCard4 :
    Measurable (fun s : ℕ × (ℕ → Event4) => ((sprinkledFinset4 s).card : ℝ)) := by
  refine measurable_from_prod_countable_right fun n => ?_
  exact (measurable_fixedCard4 n).comp (measurable_samplePrefix4 n)

private theorem measurable_sprinkledIntervalCount4 (k : ℕ) :
    Measurable (sprinkledIntervalCount4 k) := by
  refine measurable_from_prod_countable_right fun n => ?_
  exact (measurable_fixedIntervalCount4 n k).comp (measurable_samplePrefix4 n)

private theorem measurable_sprinkledAction4d : Measurable sprinkledAction4d := by
  unfold sprinkledAction4d causalSetAction4d
  refine (measurable_const.mul measurable_sprinkledCard4).add ?_
  exact Finset.measurable_sum (Finset.range 4) fun k _ =>
    measurable_const.mul (measurable_sprinkledIntervalCount4 k)

private theorem causalSetIntervalCount4_nonneg (k : ℕ) (S : Finset Event4) :
    0 ≤ causalSetIntervalCount4 k S := by
  classical
  unfold causalSetIntervalCount4
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  split_ifs <;> norm_num

private theorem causalSetIntervalCount4_le_card_sq (k : ℕ) (S : Finset Event4) :
    causalSetIntervalCount4 k S ≤ (S.card : ℝ) ^ 2 := by
  classical
  unfold causalSetIntervalCount4
  calc
    (∑ x ∈ S, ∑ y ∈ S,
        if Precedes4 x y ∧ x ≠ y then
          if (S.filter (fun z => z ≠ x ∧ z ≠ y ∧ Precedes4 x z ∧ Precedes4 z y)).card = k
          then (1 : ℝ) else 0
        else 0)
      ≤ ∑ _x ∈ S, ∑ _y ∈ S, (1 : ℝ) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        split_ifs <;> norm_num
    _ = (S.card : ℝ) ^ 2 := by
        simp [sq]

private theorem sprinkledFinset4_card_le (s : ℕ × (ℕ → Event4)) :
    ((sprinkledFinset4 s).card : ℝ) ≤ (s.1 : ℝ) := by
  have h : (sprinkledFinset4 s).card ≤ s.1 := by
    unfold sprinkledFinset4
    calc
      ((Finset.univ : Finset (Fin s.1)).image (samplePrefix4 s.1 s.2)).card
        ≤ (Finset.univ : Finset (Fin s.1)).card := Finset.card_image_le
      _ = s.1 := by simp
  exact_mod_cast h

private theorem sprinkledIntervalCount4_le_sq (k : ℕ) (s : ℕ × (ℕ → Event4)) :
    sprinkledIntervalCount4 k s ≤ (s.1 : ℝ) ^ 2 := by
  unfold sprinkledIntervalCount4
  have h1 := causalSetIntervalCount4_le_card_sq k (sprinkledFinset4 s)
  have h2 := sprinkledFinset4_card_le s
  have h3 : (0 : ℝ) ≤ ((sprinkledFinset4 s).card : ℝ) := Nat.cast_nonneg _
  nlinarith

private theorem integrable_sprinkledCard4 (D : Diamond4) (r : ℝ≥0) :
    Integrable (fun s : ℕ × (ℕ → Event4) => ((sprinkledFinset4 s).card : ℝ))
      (poissonLaw4 D r) := by
  refine ((PoissonCount.integrable_count r).comp_fst
    (PoissonSpatial.placementLaw D.law)).mono_nonneg
    measurable_sprinkledCard4.aestronglyMeasurable
    (Eventually.of_forall fun _ => Nat.cast_nonneg _)
    (Eventually.of_forall sprinkledFinset4_card_le)

private theorem integrable_sprinkledIntervalCount4 (D : Diamond4) (r : ℝ≥0) (k : ℕ) :
    Integrable (sprinkledIntervalCount4 k) (poissonLaw4 D r) := by
  refine ((MyrheimMeyerPoisson.integrable_size_square r).comp_fst
    (PoissonSpatial.placementLaw D.law)).mono_nonneg
    (measurable_sprinkledIntervalCount4 k).aestronglyMeasurable
    (Eventually.of_forall fun s => causalSetIntervalCount4_nonneg k (sprinkledFinset4 s))
    (Eventually.of_forall (sprinkledIntervalCount4_le_sq k))

theorem integrable_sprinkledAction4d (D : Diamond4) (r : ℝ≥0) :
    Integrable sprinkledAction4d (poissonLaw4 D r) := by
  unfold sprinkledAction4d causalSetAction4d
  refine ((integrable_sprinkledCard4 D r).const_mul (bdElementCoefficient 4)).add ?_
  exact integrable_finsetSum (Finset.range 4) fun k _ =>
    (integrable_sprinkledIntervalCount4 D r k).const_mul (bdCoefficient 4 k)

private theorem causalSetIntervalCount4_image_fromUnit (D : Diamond4) (k : ℕ)
    (S : Finset Event4) :
    causalSetIntervalCount4 k (S.image D.fromUnit) = causalSetIntervalCount4 k S := by
  classical
  have hinj : Function.Injective D.fromUnit := fun a b h => by
    unfold Diamond4.fromUnit at h
    exact D.linearPart.injective (add_left_cancel h)
  unfold causalSetIntervalCount4
  rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hcond : (Precedes4 (D.fromUnit x) (D.fromUnit y) ∧ D.fromUnit x ≠ D.fromUnit y) ↔
      (Precedes4 x y ∧ x ≠ y) :=
    and_congr (D.fromUnit_precedes_iff x y) ⟨fun h heq => h (congrArg D.fromUnit heq),
      fun h heq => h (hinj heq)⟩
  have hcard :
      ((S.image D.fromUnit).filter (fun z => z ≠ D.fromUnit x ∧ z ≠ D.fromUnit y ∧
          Precedes4 (D.fromUnit x) z ∧ Precedes4 z (D.fromUnit y))).card =
      (S.filter (fun z => z ≠ x ∧ z ≠ y ∧ Precedes4 x z ∧ Precedes4 z y)).card := by
    refine Finset.card_bij (fun z _ => D.linearPart.symm (z - D.past)) ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_image] at hz ⊢
      obtain ⟨⟨w, hwS, rfl⟩, hne1, hne2, hp1, hp2⟩ := hz
      have hinv : D.linearPart.symm (D.fromUnit w - D.past) = w := by
        simp [Diamond4.fromUnit]
      rw [hinv]
      exact ⟨hwS, fun h => hne1 (congrArg D.fromUnit h), fun h => hne2 (congrArg D.fromUnit h),
        (D.fromUnit_precedes_iff x w).mp hp1, (D.fromUnit_precedes_iff w y).mp hp2⟩
    · intro z₁ hz₁ z₂ hz₂ heq
      have h1 := congrArg D.linearPart heq
      simp only [LinearEquiv.apply_symm_apply] at h1
      exact sub_left_inj.mp h1
    · intro w hw
      simp only [Finset.mem_filter] at hw
      refine ⟨D.fromUnit w, ?_, by simp [Diamond4.fromUnit]⟩
      simp only [Finset.mem_filter, Finset.mem_image]
      exact ⟨⟨w, hw.1, rfl⟩, fun h => hw.2.1 (hinj h), fun h => hw.2.2.1 (hinj h),
        (D.fromUnit_precedes_iff x w).mpr hw.2.2.2.1,
        (D.fromUnit_precedes_iff w y).mpr hw.2.2.2.2⟩
  by_cases hp : Precedes4 x y ∧ x ≠ y
  · rw [ite_eq_left (hcond.mpr hp), ite_eq_left hp, hcard]
  · rw [ite_eq_right (fun h => hp (hcond.mp h)), ite_eq_right hp]

private theorem measurePreserving_placement_fromUnit (D : Diamond4) :
    MeasurePreserving (fun seq : ℕ → Event4 => fun i => D.fromUnit (seq i))
      (PoissonSpatial.placementLaw unitDiamond4.law) (PoissonSpatial.placementLaw D.law) := by
  have hm : Measurable (fun seq : ℕ → Event4 => fun i => D.fromUnit (seq i)) :=
    measurable_pi_iff.mpr fun i => D.measurable_fromUnit.comp (measurable_pi_apply i)
  refine ⟨hm, ?_⟩
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hpi : MeasurableSet (Set.pi (s : Set ℕ) t) :=
    MeasurableSet.pi s.countable_toSet fun i hi => ht i hi
  have hpre : (fun seq : ℕ → Event4 => fun i => D.fromUnit (seq i)) ⁻¹' Set.pi (s : Set ℕ) t =
      Set.pi (s : Set ℕ) (fun i => D.fromUnit ⁻¹' t i) := by
    ext seq
    simp [Set.mem_pi]
  have hpre_meas : ∀ i ∈ s, MeasurableSet (D.fromUnit ⁻¹' t i) := fun i hi =>
    D.measurable_fromUnit (ht i hi)
  rw [Measure.map_apply hm hpi, hpre, PoissonSpatial.placementLaw,
    Measure.infinitePi_pi _ hpre_meas]
  refine Finset.prod_congr rfl fun i hi => ?_
  exact D.fromUnit_measurePreserving.measure_preimage (ht i hi).nullMeasurableSet

private theorem expected_sprinkledIntervalCount4_eq_unit (D : Diamond4) (r : ℝ≥0) (k : ℕ) :
    (∫ s, sprinkledIntervalCount4 k s ∂poissonLaw4 D r) =
      ∫ s, sprinkledIntervalCount4 k s ∂poissonLaw4 unitDiamond4 r := by
  let Φ : ℕ × (ℕ → Event4) → ℕ × (ℕ → Event4) := fun s => (s.1, fun i => D.fromUnit (s.2 i))
  have hmp : MeasurePreserving Φ (poissonLaw4 unitDiamond4 r) (poissonLaw4 D r) :=
    (MeasurePreserving.id (poissonMeasure r)).prod (measurePreserving_placement_fromUnit D)
  have heq : ∀ s, sprinkledIntervalCount4 k (Φ s) = sprinkledIntervalCount4 k s := by
    intro s
    unfold sprinkledIntervalCount4 sprinkledFinset4 Φ
    have himg : (Finset.univ : Finset (Fin s.1)).image
        (samplePrefix4 s.1 (fun i => D.fromUnit (s.2 i))) =
        ((Finset.univ : Finset (Fin s.1)).image (samplePrefix4 s.1 s.2)).image D.fromUnit := by
      ext x
      simp [samplePrefix4]
    rw [himg]
    exact causalSetIntervalCount4_image_fromUnit D k _
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
    (measurable_sprinkledIntervalCount4 k).aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall heq)

private def binomWeight4 (m k : ℕ) (a : ℝ) : ℝ :=
  if k ≤ m then (Nat.choose m k : ℝ) * a ^ k * (1 - a) ^ (m - k) else 0

private theorem binomWeight4_nonneg {m k : ℕ} {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    0 ≤ binomWeight4 m k a := by
  unfold binomWeight4
  split_ifs
  · have h1 : 0 ≤ 1 - a := by linarith
    positivity
  · exact le_rfl

private theorem binomWeight4_le_one {m k : ℕ} {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    binomWeight4 m k a ≤ 1 := by
  unfold binomWeight4
  split_ifs with hkm
  · have hsum : ∑ j ∈ Finset.range (m + 1),
        (Nat.choose m j : ℝ) * a ^ j * (1 - a) ^ (m - j) = 1 := by
      have h := add_pow a (1 - a) m
      rw [add_sub_cancel, one_pow] at h
      calc
        ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * a ^ j * (1 - a) ^ (m - j)
          = ∑ j ∈ Finset.range (m + 1), a ^ j * (1 - a) ^ (m - j) * (Nat.choose m j : ℝ) :=
            Finset.sum_congr rfl fun j _ => by ring
        _ = 1 := h.symm
    have hmem : k ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hkm)
    have hle := Finset.single_le_sum (s := Finset.range (m + 1))
      (f := fun j => (Nat.choose m j : ℝ) * a ^ j * (1 - a) ^ (m - j))
      (fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ha0 j))
        (pow_nonneg (by linarith) (m - j))) hmem
    linarith
  · norm_num

private theorem binomial_count_real4 {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (m k : ℕ) {B : Set X} (hB : MeasurableSet B) :
    (Measure.pi fun _ : Fin m => P).real
      {z : Fin m → X | ∑ l : Fin m, B.indicator (fun _ => (1 : ℕ)) (z l) = k} =
    binomWeight4 m k (P.real B) := by
  classical
  let E : Finset (Fin m) → Set (Fin m → X) := fun T =>
    Set.univ.pi (fun l => if l ∈ T then B else Bᶜ)
  have hE_meas : ∀ T : Finset (Fin m), MeasurableSet (E T) := fun T =>
    MeasurableSet.univ_pi fun l => by
      by_cases hl : l ∈ T
      · simp [hl, hB]
      · simp [hl, hB.compl]
  have hsum : ∀ z : Fin m → X, ∑ l : Fin m, B.indicator (fun _ => (1 : ℕ)) (z l) =
      (Finset.univ.filter (fun l : Fin m => z l ∈ B)).card := by
    intro z
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun l _ => by
      by_cases hl : z l ∈ B <;> simp [hl]
  have hE_eq :
      {z : Fin m → X | ∑ l : Fin m, B.indicator (fun _ => (1 : ℕ)) (z l) = k} =
      ⋃ T ∈ (Finset.univ : Finset (Fin m)).powersetCard k, E T := by
    ext z
    simp only [hsum, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, E, Set.mem_univ_pi]
    constructor
    · intro hcard
      refine ⟨Finset.univ.filter (fun l : Fin m => z l ∈ B), hcard, fun l => ?_⟩
      by_cases hl : z l ∈ B <;> simp [hl]
    · rintro ⟨T, hTcard, hzT⟩
      have hf : Finset.univ.filter (fun l : Fin m => z l ∈ B) = T := by
        ext l
        have hl := hzT l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hmem : l ∈ T
        · rw [ite_eq_left hmem] at hl
          exact ⟨fun _ => hmem, fun _ => hl⟩
        · rw [ite_eq_right hmem] at hl
          exact ⟨fun h => (hl h).elim, fun h => (hmem h).elim⟩
      rw [hf, hTcard]
  have hdisj : Set.PairwiseDisjoint
      (((Finset.univ : Finset (Fin m)).powersetCard k : Finset (Finset (Fin m))) :
        Set (Finset (Fin m))) E := by
    intro T₁ _ T₂ _ hne
    change Disjoint (E T₁) (E T₂)
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    apply hne
    ext l
    have h1 := hz₁ l (Set.mem_univ l)
    have h2 := hz₂ l (Set.mem_univ l)
    dsimp only at h1 h2
    by_cases hl₁ : l ∈ T₁
    · rw [ite_eq_left hl₁] at h1
      by_cases hl₂ : l ∈ T₂
      · exact ⟨fun _ => hl₂, fun _ => hl₁⟩
      · rw [ite_eq_right hl₂] at h2
        exact (h2 h1).elim
    · rw [ite_eq_right hl₁] at h1
      by_cases hl₂ : l ∈ T₂
      · rw [ite_eq_left hl₂] at h2
        exact (h1 h2).elim
      · exact ⟨fun h => (hl₁ h).elim, fun h => (hl₂ h).elim⟩
  have hE_prob : ∀ T ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
      (Measure.pi fun _ : Fin m => P).real (E T) =
        (P.real B) ^ k * (1 - P.real B) ^ (m - k) := by
    intro T hT
    have hTcard : T.card = k := (Finset.mem_powersetCard.mp hT).2
    rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    have hfactor : ∀ l : Fin m,
        (P (if l ∈ T then B else Bᶜ)).toReal =
          if l ∈ T then P.real B else 1 - P.real B := by
      intro l
      by_cases hl : l ∈ T
      · simp [hl, measureReal_def]
      · simp only [hl, ↓reduceIte]
        rw [← measureReal_def, measureReal_compl hB, probReal_univ]
    simp_rw [hfactor]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have h1 : (Finset.univ.filter (fun l : Fin m => l ∈ T)).card = k := by simpa using hTcard
    have h2 : (Finset.univ.filter (fun l : Fin m => l ∉ T)).card = m - k := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
        (p := fun l => l ∈ T)
      rw [h1, Finset.card_univ, Fintype.card_fin] at htot
      omega
    rw [h1, h2]
  rw [hE_eq, measureReal_biUnion_finset hdisj (fun T _ => hE_meas T)]
  rw [Finset.sum_congr rfl hE_prob, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold binomWeight4
  by_cases hkm : k ≤ m
  · rw [ite_eq_left hkm]; ring
  · rw [ite_eq_right hkm, Nat.choose_eq_zero_of_lt (not_le.mp hkm)]; simp

private theorem hasSum_poisson_binomWeight4 (r : ℝ≥0) (k : ℕ) (a : ℝ) :
    HasSum (fun m : ℕ =>
      (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 2) / ((m + 2).factorial : ℝ)) *
        (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * binomWeight4 m k a))
      ((r : ℝ) ^ 2 * (((r : ℝ) * a) ^ k / (k.factorial : ℝ) * Real.exp (-((r : ℝ) * a)))) := by
  let f : ℕ → ℝ := fun m =>
    (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 2) / ((m + 2).factorial : ℝ)) *
      (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * binomWeight4 m k a)
  change HasSum f _
  rw [← hasSum_nat_add_iff' k]
  have hzero : ∑ i ∈ Finset.range k, f i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hlt : ¬ k ≤ i := not_le.mpr (Finset.mem_range.mp hi)
    simp [f, binomWeight4, hlt]
  rw [hzero, sub_zero]
  have hexp : HasSum (fun j : ℕ => ((r : ℝ) * (1 - a)) ^ j / (j.factorial : ℝ))
      (Real.exp ((r : ℝ) * (1 - a))) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * (1 - a))
  have hscaled := hexp.mul_left
    ((r : ℝ) ^ 2 * Real.exp (-(r : ℝ)) * (((r : ℝ) * a) ^ k / (k.factorial : ℝ)))
  have htarget : (r : ℝ) ^ 2 * Real.exp (-(r : ℝ)) * (((r : ℝ) * a) ^ k / (k.factorial : ℝ)) *
      Real.exp ((r : ℝ) * (1 - a)) =
      (r : ℝ) ^ 2 * (((r : ℝ) * a) ^ k / (k.factorial : ℝ) * Real.exp (-((r : ℝ) * a))) := by
    have hexp_mul : Real.exp (-(r : ℝ)) * Real.exp ((r : ℝ) * (1 - a)) =
        Real.exp (-((r : ℝ) * a)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      (r : ℝ) ^ 2 * Real.exp (-(r : ℝ)) * (((r : ℝ) * a) ^ k / (k.factorial : ℝ)) *
          Real.exp ((r : ℝ) * (1 - a))
        = (r : ℝ) ^ 2 * (((r : ℝ) * a) ^ k / (k.factorial : ℝ) *
            (Real.exp (-(r : ℝ)) * Real.exp ((r : ℝ) * (1 - a)))) := by ring
      _ = (r : ℝ) ^ 2 * (((r : ℝ) * a) ^ k / (k.factorial : ℝ) *
            Real.exp (-((r : ℝ) * a))) := by rw [hexp_mul]
  rw [htarget] at hscaled
  refine hscaled.congr_fun fun j => ?_
  dsimp [f, binomWeight4]
  have hle : k ≤ j + k := Nat.le_add_left k j
  rw [ite_eq_left hle, Nat.add_sub_cancel]
  have hfact : ((j + k + 2).factorial : ℝ) =
      ((j + k + 2 : ℕ) : ℝ) * ((j + k + 1 : ℕ) : ℝ) * ((j + k).factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have hchoose : (Nat.choose (j + k) k : ℝ) * (k.factorial : ℝ) * (j.factorial : ℝ) =
      ((j + k).factorial : ℝ) := by
    have hnat : Nat.choose (j + k) k * k.factorial * j.factorial = (j + k).factorial := by
      simpa [Nat.add_sub_cancel] using Nat.choose_mul_factorial_mul_factorial hle
    exact_mod_cast hnat
  have hne1 : ((j + k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne2 : ((j + k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hnek : (k.factorial : ℝ) ≠ 0 := by positivity
  have hnej : (j.factorial : ℝ) ≠ 0 := by positivity
  have hnejk : ((j + k).factorial : ℝ) ≠ 0 := by positivity
  have hchoose_eq : (Nat.choose (j + k) k : ℝ) =
      ((j + k).factorial : ℝ) / ((k.factorial : ℝ) * (j.factorial : ℝ)) := by
    rw [eq_div_iff (mul_ne_zero hnek hnej)]
    linarith [hchoose]
  rw [hfact, hchoose_eq]
  have hpow : (r : ℝ) ^ (j + k + 2) = (r : ℝ) ^ 2 * (r : ℝ) ^ k * (r : ℝ) ^ j := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [hpow, mul_pow, mul_pow]
  field_simp [hne1, hne2, hnek, hnej, hnejk]

private def openPairCount4 {n : ℕ} (x : Fin n → Event4) (i j : Fin n) : ℕ :=
  open Classical in
  (Finset.univ.filter (fun l : Fin n => x l ∈ openInterval (x i) (x j))).card

private def openPairIndicator4 {n : ℕ} (k : ℕ) (i j : Fin n) (x : Fin n → Event4) : ℝ :=
  open Classical in
  if Chronological4 (x i) (x j) ∧ openPairCount4 x i j = k then 1 else 0

private theorem measurable_openPairIndicator4 {n : ℕ} (k : ℕ) (i j : Fin n) :
    Measurable (openPairIndicator4 (n := n) k i j) := by
  classical
  have hcnt : Measurable (fun x : Fin n → Event4 => openPairCount4 x i j) := by
    have heq : (fun x : Fin n → Event4 => openPairCount4 x i j) =
        fun x => ∑ l : Fin n,
          if ‖(x l).2 - (x i).2‖ < (x l).1 - (x i).1 ∧
              ‖(x j).2 - (x l).2‖ < (x j).1 - (x l).1
          then (1 : ℕ) else 0 := by
      ext x
      rw [openPairCount4, Finset.card_filter]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases h : ‖(x l).2 - (x i).2‖ < (x l).1 - (x i).1 ∧
          ‖(x j).2 - (x l).2‖ < (x j).1 - (x l).1
      · have hm : x l ∈ openInterval (x i) (x j) := h
        rw [ite_eq_left hm, ite_eq_left h]
      · have hm : x l ∉ openInterval (x i) (x j) := h
        rw [ite_eq_right hm, ite_eq_right h]
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun l _ => ?_
    have h1 : Measurable (fun x : Fin n → Event4 => ‖(x l).2 - (x i).2‖) :=
      ((measurable_snd.comp (measurable_pi_apply l)).sub
        (measurable_snd.comp (measurable_pi_apply i))).norm
    have h2 : Measurable (fun x : Fin n → Event4 => (x l).1 - (x i).1) :=
      (measurable_fst.comp (measurable_pi_apply l)).sub
        (measurable_fst.comp (measurable_pi_apply i))
    have h3 : Measurable (fun x : Fin n → Event4 => ‖(x j).2 - (x l).2‖) :=
      ((measurable_snd.comp (measurable_pi_apply j)).sub
        (measurable_snd.comp (measurable_pi_apply l))).norm
    have h4 : Measurable (fun x : Fin n → Event4 => (x j).1 - (x l).1) :=
      (measurable_fst.comp (measurable_pi_apply j)).sub
        (measurable_fst.comp (measurable_pi_apply l))
    exact Measurable.ite ((measurableSet_lt h1 h2).inter (measurableSet_lt h3 h4))
      measurable_const measurable_const
  have hchr : MeasurableSet {x : Fin n → Event4 | Chronological4 (x i) (x j)} := by
    change MeasurableSet {x : Fin n → Event4 | ‖(x j).2 - (x i).2‖ < (x j).1 - (x i).1}
    exact measurableSet_lt
      ((measurable_snd.comp (measurable_pi_apply j)).sub
        (measurable_snd.comp (measurable_pi_apply i))).norm
      ((measurable_fst.comp (measurable_pi_apply j)).sub
        (measurable_fst.comp (measurable_pi_apply i)))
  exact Measurable.ite (hchr.inter (hcnt (measurableSet_singleton k)))
    measurable_const measurable_const

private theorem integrable_openPairIndicator4 {n : ℕ} (k : ℕ) (i j : Fin n) :
    Integrable (openPairIndicator4 (n := n) k i j)
      (Measure.pi fun _ : Fin n => unitDiamond4.law) := by
  refine (integrable_const (1 : ℝ)).mono'
    (measurable_openPairIndicator4 k i j).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  unfold openPairIndicator4
  split_ifs <;> norm_num

private theorem unitLaw_nullCone_zero (p : Event4) :
    unitDiamond4.law (nullCone4 p) = 0 := by
  rw [Diamond4.law, smul_apply, Measure.restrict_apply (measurableSet_nullCone4 p),
    measure_mono_null inter_subset_left (volume_nullCone4 p), smul_zero]

private theorem ae_noNullPairs_pi (n : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n => unitDiamond4.law),
      ∀ i j : Fin n, i ≠ j → x j ∉ nullCone4 (x i) := by
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  by_cases hij : i = j
  · subst hij
    exact Eventually.of_forall fun _ h => (h rfl).elim
  · have hpi : IsProbabilityMeasure (Measure.pi fun _ : Fin n => unitDiamond4.law) := by
      refine ⟨?_⟩
      have hu : (Set.univ : Set (Fin n → Event4)) = Set.univ.pi fun _ => Set.univ := by
        ext x; simp
      rw [hu, Measure.pi_pi]
      simp
    have hmp : MeasurePreserving (fun x : Fin n → Event4 => (x i, x j))
        (Measure.pi fun _ : Fin n => unitDiamond4.law)
        (unitDiamond4.law.prod unitDiamond4.law) := by
      have hind : IndepFun (fun x : Fin n → Event4 => x i) (fun x : Fin n → Event4 => x j)
          (Measure.pi fun _ : Fin n => unitDiamond4.law) :=
        (iIndepFun_pi (fun _ : Fin n => aemeasurable_id)).indepFun hij
      refine ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j), ?_⟩
      rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
        (measurable_pi_apply j).aemeasurable).mp hind,
        (measurePreserving_eval (fun _ : Fin n => unitDiamond4.law) i).map_eq,
        (measurePreserving_eval (fun _ : Fin n => unitDiamond4.law) j).map_eq]
    have hset : MeasurableSet {pq : Event4 × Event4 | pq.2 ∈ nullCone4 pq.1} := by
      change MeasurableSet {pq : Event4 × Event4 | ‖pq.2.2 - pq.1.2‖ = pq.2.1 - pq.1.1}
      exact measurableSet_eq_fun (by fun_prop) (by fun_prop)
    have hzero : (unitDiamond4.law.prod unitDiamond4.law)
        {pq : Event4 × Event4 | pq.2 ∈ nullCone4 pq.1} = 0 := by
      rw [Measure.prod_apply hset]
      have hsec : ∀ p : Event4,
          unitDiamond4.law (Prod.mk p ⁻¹' {pq : Event4 × Event4 | pq.2 ∈ nullCone4 pq.1}) = 0 :=
        fun p => unitLaw_nullCone_zero p
      simp_rw [hsec]
      simp
    have hnull : (Measure.pi fun _ : Fin n => unitDiamond4.law)
        {x : Fin n → Event4 | x j ∈ nullCone4 (x i)} = 0 := by
      have hpre : (fun x : Fin n → Event4 => (x i, x j)) ⁻¹'
          {pq : Event4 × Event4 | pq.2 ∈ nullCone4 pq.1} =
          {x : Fin n → Event4 | x j ∈ nullCone4 (x i)} := rfl
      rw [← hpre, ← Measure.map_apply hmp.measurable hset, hmp.map_eq, hzero]
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) hnull
    push Not at hx
    exact hx.2

private theorem fixedIntervalCount4_ae_openPairSum (n k : ℕ) :
    (fun x : Fin n → Event4 =>
      causalSetIntervalCount4 k ((Finset.univ : Finset (Fin n)).image x))
    =ᵐ[Measure.pi fun _ : Fin n => unitDiamond4.law]
    fun x => ∑ ij ∈ (Finset.univ : Finset (Fin n)).offDiag,
      openPairIndicator4 k ij.1 ij.2 x := by
  classical
  filter_upwards [ae_noNullPairs_pi n] with x hx
  have hinj : Function.Injective x := fun i j hij => by
    by_contra hne
    apply hx i j hne
    rw [hij]
    simp [nullCone4]
  unfold causalSetIntervalCount4
  rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
  have h1 : ∀ i : Fin n,
      (∑ y ∈ (Finset.univ : Finset (Fin n)).image x,
        if Precedes4 (x i) y ∧ x i ≠ y then
          if (((Finset.univ : Finset (Fin n)).image x).filter
              (fun z => z ≠ x i ∧ z ≠ y ∧ Precedes4 (x i) z ∧ Precedes4 z y)).card = k
          then (1 : ℝ) else 0
        else 0) =
      ∑ j : Fin n, if i = j then 0 else openPairIndicator4 k i j x := by
    intro i
    rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      simp
    · rw [ite_eq_right hij]
      have hne : x i ≠ x j := fun h => hij (hinj h)
      have hchr_iff : (Precedes4 (x i) (x j) ∧ x i ≠ x j) ↔ Chronological4 (x i) (x j) := by
        constructor
        · rintro ⟨hp, _⟩
          exact lt_of_le_of_ne hp (hx i j hij)
        · intro hc
          exact ⟨le_of_lt hc, hne⟩
      have hcard :
          (((Finset.univ : Finset (Fin n)).image x).filter
            (fun z => z ≠ x i ∧ z ≠ x j ∧ Precedes4 (x i) z ∧ Precedes4 z (x j))).card =
          openPairCount4 x i j := by
        unfold openPairCount4
        refine Finset.card_bij
          (fun z _ => (Finset.mem_image.mp (Finset.mem_filter.mp ‹_›).1).choose)
          ?_ ?_ ?_
        · intro z hz
          have hmem := (Finset.mem_filter.mp hz).1
          have hspec := (Finset.mem_image.mp hmem).choose_spec
          set l := (Finset.mem_image.mp hmem).choose
          have hxl : x l = z := hspec.2
          have hp := (Finset.mem_filter.mp hz).2
          rw [← hxl] at hp
          have hli : i ≠ l := fun h => hp.1 (congrArg x h.symm)
          have hlj : l ≠ j := fun h => hp.2.1 (congrArg x h)
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ l, ?_, ?_⟩
          · exact lt_of_le_of_ne hp.2.2.1 (hx i l hli)
          · exact lt_of_le_of_ne hp.2.2.2 (hx l j hlj)
        · intro z₁ hz₁ z₂ hz₂ heq
          have h1 := (Finset.mem_image.mp (Finset.mem_filter.mp hz₁).1).choose_spec.2
          have h2 := (Finset.mem_image.mp (Finset.mem_filter.mp hz₂).1).choose_spec.2
          rw [← h1, ← h2, heq]
        · intro l hl
          have hopen : x l ∈ openInterval (x i) (x j) := (Finset.mem_filter.mp hl).2
          have hli : x l ≠ x i := fun h => by
            have := hopen.1; rw [h] at this; simp at this
          have hlj : x l ≠ x j := fun h => by
            have := hopen.2; rw [h] at this; simp at this
          have hmem : x l ∈ ((Finset.univ : Finset (Fin n)).image x).filter
              (fun z => z ≠ x i ∧ z ≠ x j ∧ Precedes4 (x i) z ∧ Precedes4 z (x j)) := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem x (Finset.mem_univ l),
              hli, hlj, le_of_lt hopen.1, le_of_lt hopen.2⟩
          refine ⟨x l, hmem, ?_⟩
          exact hinj (Finset.mem_image.mp (Finset.mem_filter.mp hmem).1).choose_spec.2
      unfold openPairIndicator4
      by_cases hc : Chronological4 (x i) (x j)
      · rw [ite_eq_left (hchr_iff.mpr hc), hcard]
        by_cases hk : openPairCount4 x i j = k
        · rw [ite_eq_left hk, ite_eq_left ⟨hc, hk⟩]
        · rw [ite_eq_right hk, ite_eq_right (fun h => hk h.2)]
      · rw [ite_eq_right (fun h => hc (hchr_iff.mp h)), ite_eq_right (fun h => hc h.1)]
  simp_rw [h1]
  have hoff : (Finset.univ : Finset (Fin n)).offDiag =
      ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter
        (fun ij => ij.1 ≠ ij.2) := by
    ext ⟨i, j⟩
    simp
  rw [hoff, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j <;> simp [hij]

private theorem expected_openPairIndicator4_perm {m : ℕ} (k : ℕ)
    (i j : Fin (m + 2)) (hij : i ≠ j) :
    (∫ x : Fin (m + 2) → Event4, openPairIndicator4 k i j x
      ∂Measure.pi fun _ : Fin (m + 2) => unitDiamond4.law) =
    ∫ x : Fin (m + 2) → Event4, openPairIndicator4 k 0 1 x
      ∂Measure.pi fun _ : Fin (m + 2) => unitDiamond4.law := by
  let τ₁ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 i
  let j' : Fin (m + 2) := τ₁.symm j
  have hj'0 : j' ≠ 0 := by
    intro h
    have : j = i := by
      have h1 := congrArg τ₁ h
      simpa [j', τ₁] using h1
    exact hij this.symm
  let τ₂ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 1 j'
  let perm : Equiv.Perm (Fin (m + 2)) := τ₂.trans τ₁
  have hperm0 : perm 0 = i := by
    dsimp [perm, τ₂, τ₁]
    have h01 : (0 : Fin (m + 2)) ≠ 1 := by
      intro h; have hv := congrArg Fin.val h; simp at hv
    rw [Equiv.swap_apply_of_ne_of_ne h01 hj'0.symm, Equiv.swap_apply_left]
  have hperm1 : perm 1 = j := by
    dsimp [perm, τ₂, τ₁]
    rw [Equiv.swap_apply_left]
    exact τ₁.apply_symm_apply j
  have hmp : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 2) => Event4) perm.symm)
      (Measure.pi fun _ : Fin (m + 2) => unitDiamond4.law)
      (Measure.pi fun _ : Fin (m + 2) => unitDiamond4.law) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin (m + 2) => unitDiamond4.law) perm.symm
  have hmap := integral_map_of_stronglyMeasurable
    (μ := Measure.pi fun _ : Fin (m + 2) => unitDiamond4.law)
    hmp.measurable (measurable_openPairIndicator4 (n := m + 2) k 0 1).stronglyMeasurable
  rw [hmp.map_eq] at hmap
  rw [hmap]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have heval : ∀ t : Fin (m + 2),
      MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 2) => Event4) perm.symm x t = x (perm t) :=
    fun t => by
      change Equiv.piCongrLeft (fun _ : Fin (m + 2) => Event4) perm.symm x t = x (perm t)
      simp [Equiv.piCongrLeft_apply]
  classical
  unfold openPairIndicator4 openPairCount4
  simp_rw [heval, hperm0, hperm1]
  have hcard :
      (Finset.univ.filter (fun l : Fin (m + 2) => x (perm l) ∈ openInterval (x i) (x j))).card =
      (Finset.univ.filter (fun l : Fin (m + 2) => x l ∈ openInterval (x i) (x j))).card := by
    refine Finset.card_bij (fun l _ => perm l) ?_ ?_ ?_
    · intro l hl
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hl
    · intro a _ b _ h; exact perm.injective h
    · intro l hl
      refine ⟨perm.symm l, ?_, perm.apply_symm_apply l⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      simpa only [Equiv.apply_symm_apply] using hl
  rw [hcard]

private theorem openPairCount4_split {m : ℕ} (x : Fin (m + 2) → Event4) (p q : Event4)
    (z : Fin m → Event4) (h0 : x 0 = p) (h1 : x 1 = q)
    (hsucc : ∀ l : Fin m, x l.succ.succ = z l) :
    openPairCount4 x 0 1 =
      ∑ l : Fin m, (openInterval p q).indicator (fun _ => (1 : ℕ)) (z l) := by
  classical
  have hsum : ∑ l : Fin m, (openInterval p q).indicator (fun _ => (1 : ℕ)) (z l) =
      (Finset.univ.filter (fun l : Fin m => z l ∈ openInterval p q)).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : z l ∈ openInterval p q <;> simp [hl]
  rw [hsum]
  unfold openPairCount4
  rw [h0, h1]
  refine Finset.card_bij (fun l hl =>
    ⟨l.val - 2, by
      have hne0 : l ≠ 0 := by
        intro hl0; have hlt := (Finset.mem_filter.mp hl).2.1
        rw [hl0, h0] at hlt; simp at hlt
      have hne1 : l ≠ 1 := by
        intro hl1; have hlt := (Finset.mem_filter.mp hl).2.2
        rw [hl1, h1] at hlt; simp at hlt
      have hv0 : l.val ≠ 0 := fun h => hne0 (Fin.ext h)
      have hv1 : l.val ≠ 1 := fun h => hne1 (Fin.ext h)
      omega⟩) ?_ ?_ ?_
  · intro l hl
    have hne0 : l ≠ 0 := by
      intro hl0; have hlt := (Finset.mem_filter.mp hl).2.1
      rw [hl0, h0] at hlt; simp at hlt
    have hne1 : l ≠ 1 := by
      intro hl1; have hlt := (Finset.mem_filter.mp hl).2.2
      rw [hl1, h1] at hlt; simp at hlt
    have hv0 : l.val ≠ 0 := fun h => hne0 (Fin.ext h)
    have hv1 : l.val ≠ 1 := fun h => hne1 (Fin.ext h)
    have hidx : (⟨l.val - 2, by omega⟩ : Fin m).succ.succ = l := by ext; simp; omega
    have hzl : z ⟨l.val - 2, by omega⟩ = x l := by rw [← hsucc, hidx]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hzl]; exact (Finset.mem_filter.mp hl).2⟩
  · intro l₁ hl₁ l₂ hl₂ heq
    have h1_0 : l₁.val ≠ 0 := fun h => by
      have hlt := (Finset.mem_filter.mp hl₁).2.1
      rw [show l₁ = 0 from Fin.ext h, h0] at hlt; simp at hlt
    have h1_1 : l₁.val ≠ 1 := fun h => by
      have hlt := (Finset.mem_filter.mp hl₁).2.2
      rw [show l₁ = 1 from Fin.ext h, h1] at hlt; simp at hlt
    have h2_0 : l₂.val ≠ 0 := fun h => by
      have hlt := (Finset.mem_filter.mp hl₂).2.1
      rw [show l₂ = 0 from Fin.ext h, h0] at hlt; simp at hlt
    have h2_1 : l₂.val ≠ 1 := fun h => by
      have hlt := (Finset.mem_filter.mp hl₂).2.2
      rw [show l₂ = 1 from Fin.ext h, h1] at hlt; simp at hlt
    have hv : l₁.val - 2 = l₂.val - 2 := congrArg Fin.val heq
    exact Fin.ext (by omega)
  · intro l hl
    refine ⟨l.succ.succ, ?_, by ext; simp⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [hsucc]; exact (Finset.mem_filter.mp hl).2⟩

private theorem isOpen_openInterval4 (p q : Event4) : IsOpen (openInterval p q) := by
  change IsOpen ({z : Event4 | ‖z.2 - p.2‖ < z.1 - p.1} ∩ {z : Event4 | ‖q.2 - z.2‖ < q.1 - z.1})
  exact (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))

private theorem expected_openPairIndicator4_zero_one (m k : ℕ) :
    open Classical in
    (∫ x : Fin (m + 2) → Event4, openPairIndicator4 k 0 1 x
      ∂Measure.pi fun _ : Fin (m + 2) => unitDiamond4.law) =
    ∫ p : Event4, ∫ q : Event4,
      (if Chronological4 p q then
        binomWeight4 m k (unitDiamond4.law.real (openInterval p q))
      else 0) ∂unitDiamond4.law ∂unitDiamond4.law := by
  classical
  have hP1 : IsProbabilityMeasure (Measure.pi fun _ : Fin (m + 1) => unitDiamond4.law) := by
    refine ⟨?_⟩
    have hu : (Set.univ : Set (Fin (m + 1) → Event4)) = Set.univ.pi fun _ => Set.univ := by
      ext x; simp
    rw [hu, Measure.pi_pi]; simp
  have hP0 : IsProbabilityMeasure (Measure.pi fun _ : Fin m => unitDiamond4.law) := by
    refine ⟨?_⟩
    have hu : (Set.univ : Set (Fin m → Event4)) = Set.univ.pi fun _ => Set.univ := by
      ext x; simp
    rw [hu, Measure.pi_pi]; simp
  let e₁ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => Event4) 0
  let e₂ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Event4) 0
  have hmp₁ := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 2) => unitDiamond4.law) 0
  have hmp₂ := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => unitDiamond4.law) 0
  let g₁ : Event4 × (Fin (m + 1) → Event4) → ℝ := fun px =>
    openPairIndicator4 k 0 1 (e₁.symm px)
  have hg₁_meas : Measurable g₁ :=
    (measurable_openPairIndicator4 k 0 1).comp e₁.symm.measurable
  have hcomp : (fun x : Fin (m + 2) → Event4 => g₁ (e₁ x)) = openPairIndicator4 k 0 1 := by
    ext x
    change openPairIndicator4 k 0 1 (e₁.symm (e₁ x)) = openPairIndicator4 k 0 1 x
    rw [e₁.symm_apply_apply]
  have hg₁_int : Integrable g₁
      (unitDiamond4.law.prod (Measure.pi fun _ : Fin (m + 1) => unitDiamond4.law)) := by
    rw [← hmp₁.map_eq]
    refine (integrable_map_measure hg₁_meas.aestronglyMeasurable hmp₁.aemeasurable).mpr ?_
    change Integrable (fun x : Fin (m + 2) → Event4 => g₁ (e₁ x)) _
    rw [hcomp]
    exact integrable_openPairIndicator4 (n := m + 2) k 0 1
  have hstep1 : (∫ x : Fin (m + 2) → Event4, openPairIndicator4 k 0 1 x
      ∂Measure.pi fun _ : Fin (m + 2) => unitDiamond4.law) =
      ∫ p : Event4, ∫ x' : Fin (m + 1) → Event4, g₁ (p, x')
        ∂Measure.pi fun _ : Fin (m + 1) => unitDiamond4.law ∂unitDiamond4.law := by
    have hmap := integral_map_of_stronglyMeasurable
      (μ := Measure.pi fun _ : Fin (m + 2) => unitDiamond4.law)
      hmp₁.measurable hg₁_meas.stronglyMeasurable
    rw [hmp₁.map_eq, hcomp] at hmap
    rw [← hmap, integral_prod _ hg₁_int]
  rw [hstep1]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  let g₂ : Event4 × (Fin m → Event4) → ℝ := fun qz => g₁ (p, e₂.symm qz)
  have hg₂_meas : Measurable g₂ := hg₁_meas.comp (measurable_const.prodMk e₂.symm.measurable)
  have hg₂_int : Integrable g₂
      (unitDiamond4.law.prod (Measure.pi fun _ : Fin m => unitDiamond4.law)) := by
    refine (integrable_const (1 : ℝ)).mono' hg₂_meas.aestronglyMeasurable
      (Eventually.of_forall fun qz => ?_)
    dsimp [g₂, g₁, openPairIndicator4]
    split_ifs <;> norm_num
  have hmap2 := integral_map_of_stronglyMeasurable
    (μ := Measure.pi fun _ : Fin (m + 1) => unitDiamond4.law)
    hmp₂.measurable hg₂_meas.stronglyMeasurable
  rw [hmp₂.map_eq] at hmap2
  have hcomp2 : (fun x' : Fin (m + 1) → Event4 => g₂ (e₂ x')) = fun x' => g₁ (p, x') := by
    ext x'
    change g₁ (p, e₂.symm (e₂ x')) = g₁ (p, x')
    rw [e₂.symm_apply_apply]
  rw [hcomp2] at hmap2
  rw [← hmap2, integral_prod _ hg₂_int]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  dsimp only
  have hval : ∀ z : Fin m → Event4,
      g₂ (q, z) =
        if Chronological4 p q then
          ({z' : Fin m → Event4 | ∑ l : Fin m,
            (openInterval p q).indicator (fun _ => (1 : ℕ)) (z' l) = k}).indicator
            (fun _ => (1 : ℝ)) z
        else 0 := by
    intro z
    dsimp [g₂, g₁, openPairIndicator4]
    have h0 : e₁.symm (p, e₂.symm (q, z)) 0 = p :=
      congrArg Prod.fst (e₁.apply_symm_apply (p, e₂.symm (q, z)))
    have hsucc1 : ∀ j : Fin (m + 1),
        e₁.symm (p, e₂.symm (q, z)) j.succ = e₂.symm (q, z) j := fun j =>
      congrArg (fun x => x.2 j) (e₁.apply_symm_apply (p, e₂.symm (q, z)))
    have h1 : e₁.symm (p, e₂.symm (q, z)) 1 = q :=
      (hsucc1 0).trans (congrArg Prod.fst (e₂.apply_symm_apply (q, z)))
    have hsucc : ∀ l : Fin m, e₁.symm (p, e₂.symm (q, z)) l.succ.succ = z l := fun l =>
      (hsucc1 l.succ).trans (congrArg (fun x => x.2 l) (e₂.apply_symm_apply (q, z)))
    rw [h0, h1]
    by_cases hpq : Chronological4 p q
    · rw [ite_eq_left hpq]
      have hcnt := openPairCount4_split (e₁.symm (p, e₂.symm (q, z))) p q z h0 h1 hsucc
      simp only [hpq, true_and, hcnt, Set.indicator, Set.mem_ofPred_eq]
    · rw [ite_eq_right hpq, ite_eq_right (fun h => hpq h.1)]
  simp_rw [hval]
  by_cases hpq : Chronological4 p q
  · simp_rw [ite_eq_left hpq]
    have hB : MeasurableSet (openInterval p q) := (isOpen_openInterval4 p q).measurableSet
    have hset : MeasurableSet
        {z' : Fin m → Event4 | ∑ l : Fin m,
          (openInterval p q).indicator (fun _ => (1 : ℕ)) (z' l) = k} :=
      (Finset.measurable_sum Finset.univ fun l _ =>
        (measurable_const.indicator hB).comp (measurable_pi_apply l)) (measurableSet_singleton k)
    rw [integral_indicator_const _ hset, smul_eq_mul, mul_one,
      binomial_count_real4 unitDiamond4.law m k hB]
  · simp [hpq]

private def intervalFrac4 (p q : Event4) : ℝ :=
  ((q.1 - p.1) ^ 2 - ‖q.2 - p.2‖ ^ 2) ^ 2

private theorem unitLaw_real_openInterval_eq {p q : Event4}
    (hp : p ∈ unitDiamond4.openRegion) (hq : q ∈ unitDiamond4.openRegion)
    (hpq : Chronological4 p q) :
    unitDiamond4.law.real (openInterval p q) = intervalFrac4 p q := by
  have hsub : openInterval p q ⊆ unitDiamond4.region := by
    intro z hz
    have h1 : Chronological4 unitDiamond4.past z := chronological4_trans hp.1 hz.1
    have h2 : Chronological4 z unitDiamond4.future := chronological4_trans hz.2 hq.2
    exact ⟨le_of_lt h1, le_of_lt h2⟩
  rw [measureReal_def, Diamond4.law, smul_apply,
    Measure.restrict_apply (isOpen_openInterval4 p q).measurableSet,
    Set.inter_eq_left.mpr hsub, volume_openInterval hpq, unitDiamond4.volume_region,
    unitDiamond4_properTime]
  have hpi : 0 < Real.pi / 24 := by positivity
  have hqpos : 0 < (q.1 - p.1) ^ 2 - ‖q.2 - p.2‖ ^ 2 := by
    have h0 : 0 ≤ ‖q.2 - p.2‖ := norm_nonneg _
    have hlt : ‖q.2 - p.2‖ < q.1 - p.1 := hpq
    nlinarith
  have hfrac_nn : 0 ≤ intervalFrac4 p q := sq_nonneg _
  rw [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    show Real.pi * (1 : ℝ) ^ 4 / 24 = Real.pi / 24 by ring,
    ENNReal.toReal_ofReal hpi.le, ENNReal.toReal_ofReal (by positivity)]
  unfold intervalFrac4
  field_simp [hpi.ne']

private theorem ae_mem_unitOpenRegion :
    ∀ᵐ p ∂unitDiamond4.law, p ∈ unitDiamond4.openRegion := by
  rw [ae_iff]
  change unitDiamond4.law unitDiamond4.openRegionᶜ = 0
  rw [unitDiamond4.law_eq_open, smul_apply,
    Measure.restrict_apply unitDiamond4.isOpen_openRegion.measurableSet.compl,
    Set.compl_inter_self, measure_empty, smul_zero]

private theorem expected_fixedIntervalCount4_eq_doubleIntegral (m k : ℕ) :
    open Classical in
    (∫ y, causalSetIntervalCount4 k ((Finset.univ : Finset (Fin (m + 2))).image y)
      ∂Measure.pi fun _ : Fin (m + 2) => unitDiamond4.law) =
    ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
      ∫ p : Event4, ∫ q : Event4,
        (if Chronological4 p q then
          binomWeight4 m k (unitDiamond4.law.real (openInterval p q))
        else 0) ∂unitDiamond4.law ∂unitDiamond4.law := by
  classical
  rw [integral_congr_ae (fixedIntervalCount4_ae_openPairSum (m + 2) k),
    integral_finsetSum _ fun ij _ => integrable_openPairIndicator4 k ij.1 ij.2]
  have hconst : ∀ ij ∈ (Finset.univ : Finset (Fin (m + 2))).offDiag,
      (∫ x : Fin (m + 2) → Event4, openPairIndicator4 k ij.1 ij.2 x
        ∂Measure.pi fun _ : Fin (m + 2) => unitDiamond4.law) =
      ∫ p : Event4, ∫ q : Event4,
        (if Chronological4 p q then
          binomWeight4 m k (unitDiamond4.law.real (openInterval p q))
        else 0) ∂unitDiamond4.law ∂unitDiamond4.law := by
    intro ij hij
    rw [expected_openPairIndicator4_perm k ij.1 ij.2 (Finset.mem_offDiag.mp hij).2.2,
      expected_openPairIndicator4_zero_one m k]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.offDiag_card,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcard : (((m + 2) * (m + 2) - (m + 2) : ℕ) : ℝ) =
      ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
    have hnat : (m + 2) * (m + 2) - (m + 2) = (m + 2) * (m + 1) := by
      have : (m + 2) * (m + 2) = (m + 2) * (m + 1) + (m + 2) := by ring
      omega
    exact_mod_cast hnat
  rw [hcard]

private theorem expected_sprinkledIntervalCount4_doubleIntegral (r : ℝ≥0) (k : ℕ) :
    open Classical in
    (∫ s, sprinkledIntervalCount4 k s ∂poissonLaw4 unitDiamond4 r) =
      (r : ℝ) ^ 2 *
        ∫ pq : Event4 × Event4,
          (if Chronological4 pq.1 pq.2 then
            ((r : ℝ) * intervalFrac4 pq.1 pq.2) ^ k / (k.factorial : ℝ) *
              Real.exp (-((r : ℝ) * intervalFrac4 pq.1 pq.2))
          else 0) ∂(unitDiamond4.law.prod unitDiamond4.law) := by
  classical
  have hint := integrable_sprinkledIntervalCount4 unitDiamond4 r k
  rw [poissonLaw4, PoissonSpatial.spatialLaw, integral_prod _ hint]
  have hslice : ∀ n : ℕ,
      (∫ x, sprinkledIntervalCount4 k (n, x) ∂PoissonSpatial.placementLaw unitDiamond4.law) =
        ∫ y, causalSetIntervalCount4 k ((Finset.univ : Finset (Fin n)).image y)
          ∂Measure.pi fun _ : Fin n => unitDiamond4.law := fun n => by
    have hmp := samplePrefix4_preserving unitDiamond4 n
    have h := integral_map (μ := PoissonSpatial.placementLaw unitDiamond4.law)
      hmp.measurable.aemeasurable (measurable_fixedIntervalCount4 n k).aestronglyMeasurable
    rw [hmp.map_eq] at h
    exact h.symm
  simp_rw [hslice]
  rw [integral_poissonMeasure]
  let c : ℕ → ℝ := fun n => Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)
  have hc0 : ∀ n, 0 ≤ c n := fun n => by
    have hr0 : (0 : ℝ) ≤ r := r.coe_nonneg
    dsimp only [c]; positivity
  let g : ℕ → ℝ := fun n =>
    c n * ∫ y, causalSetIntervalCount4 k ((Finset.univ : Finset (Fin n)).image y)
      ∂Measure.pi fun _ : Fin n => unitDiamond4.law
  have hg_sum : Summable g := by
    have houter := hint.integral_prod_left
    simp_rw [hslice] at houter
    rw [integrable_poissonMeasure_iff] at houter
    refine houter.congr fun n => ?_
    have h0 : 0 ≤ ∫ y, causalSetIntervalCount4 k ((Finset.univ : Finset (Fin n)).image y)
        ∂Measure.pi fun _ : Fin n => unitDiamond4.law :=
      integral_nonneg fun y => causalSetIntervalCount4_nonneg k _
    rw [Real.norm_of_nonneg h0]
  have hg0 : g 0 = 0 := by
    dsimp only [g]
    have h0 : ∀ y : Fin 0 → Event4,
        causalSetIntervalCount4 k ((Finset.univ : Finset (Fin 0)).image y) = 0 := by
      intro y; simp [causalSetIntervalCount4]
    simp_rw [h0]; simp
  have hg1 : g 1 = 0 := by
    dsimp only [g]
    have h1 : ∀ y : Fin 1 → Event4,
        causalSetIntervalCount4 k ((Finset.univ : Finset (Fin 1)).image y) = 0 := by
      intro y
      have himg : (Finset.univ : Finset (Fin 1)).image y = {y 0} := by
        ext z; simp
      rw [himg]
      simp [causalSetIntervalCount4]
    simp_rw [h1]; simp
  have hshift := hg_sum.tsum_eq_zero_add.trans
    (congrArg (g 0 + ·) (hg_sum.comp_injective Nat.succ_injective).tsum_eq_zero_add)
  change (∑' n : ℕ, g n) = _
  rw [hshift]
  dsimp only [Function.comp_apply]
  rw [hg0, hg1, zero_add, zero_add]
  have hchr_meas : MeasurableSet {pq : Event4 × Event4 | Chronological4 pq.1 pq.2} := by
    change MeasurableSet {pq : Event4 × Event4 | ‖pq.2.2 - pq.1.2‖ < pq.2.1 - pq.1.1}
    exact measurableSet_lt (by fun_prop) (by fun_prop)
  have hfrac_cont : Continuous (fun pq : Event4 × Event4 => intervalFrac4 pq.1 pq.2) := by
    unfold intervalFrac4
    fun_prop
  have hae_open : ∀ᵐ pq ∂(unitDiamond4.law.prod unitDiamond4.law),
      pq.1 ∈ unitDiamond4.openRegion ∧ pq.2 ∈ unitDiamond4.openRegion :=
    (Measure.quasiMeasurePreserving_fst.ae ae_mem_unitOpenRegion).and
      (Measure.quasiMeasurePreserving_snd.ae ae_mem_unitOpenRegion)
  have hae_frac_le : ∀ᵐ pq ∂(unitDiamond4.law.prod unitDiamond4.law),
      Chronological4 pq.1 pq.2 → 0 ≤ intervalFrac4 pq.1 pq.2 ∧ intervalFrac4 pq.1 pq.2 ≤ 1 := by
    filter_upwards [hae_open] with pq ⟨hp, hq⟩ hpq
    rw [← unitLaw_real_openInterval_eq hp hq hpq]
    exact ⟨measureReal_nonneg, measureReal_le_one⟩
  let term : ℕ → Event4 × Event4 → ℝ := fun m pq =>
    c (m + 2) * (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
      if Chronological4 pq.1 pq.2 then binomWeight4 m k (intervalFrac4 pq.1 pq.2) else 0)
  have hterm_meas : ∀ m, Measurable (term m) := fun m => by
    have hbc : Continuous (fun pq : Event4 × Event4 =>
        binomWeight4 m k (intervalFrac4 pq.1 pq.2)) := by
      unfold binomWeight4
      split_ifs
      · fun_prop
      · exact continuous_const
    exact measurable_const.mul (measurable_const.mul
      (Measurable.ite hchr_meas hbc.measurable measurable_const))
  have hcoef2 : ∀ m : ℕ,
      c (m + 2) * (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) = (r : ℝ) ^ 2 * c m := fun m => by
    dsimp only [c]
    have hfact : ((m + 2).factorial : ℝ) =
        ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have h1 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h3 : (m.factorial : ℝ) ≠ 0 := by positivity
    rw [hfact, pow_add]
    field_simp [h1, h2, h3]
  have hterm_le : ∀ m, ∀ᵐ pq ∂(unitDiamond4.law.prod unitDiamond4.law),
      ‖term m pq‖ ≤ (r : ℝ) ^ 2 * c m := by
    intro m
    filter_upwards [hae_frac_le] with pq hpq_le
    have hrc : 0 ≤ (r : ℝ) ^ 2 * c m := mul_nonneg (sq_nonneg _) (hc0 m)
    have hrw : term m pq = ((r : ℝ) ^ 2 * c m) *
        if Chronological4 pq.1 pq.2 then binomWeight4 m k (intervalFrac4 pq.1 pq.2) else 0 := by
      dsimp only [term]
      rw [← hcoef2 m]; ring
    rw [hrw, norm_mul, Real.norm_of_nonneg hrc]
    split_ifs with hpq
    · obtain ⟨h0, h1⟩ := hpq_le hpq
      rw [Real.norm_of_nonneg (binomWeight4_nonneg h0 h1)]
      exact mul_le_of_le_one_right hrc (binomWeight4_le_one h0 h1)
    · rw [norm_zero, mul_zero]; exact hrc
  have hterm_int : ∀ m, Integrable (term m) (unitDiamond4.law.prod unitDiamond4.law) := fun m =>
    (integrable_const ((r : ℝ) ^ 2 * c m)).mono' (hterm_meas m).aestronglyMeasurable (hterm_le m)
  have hterm_eq : ∀ m, (∫ pq, term m pq ∂(unitDiamond4.law.prod unitDiamond4.law)) = g (m + 2) := by
    intro m
    have hslice_m := expected_fixedIntervalCount4_eq_doubleIntegral m k
    have hcongr_pq :
        (∫ pq, term m pq ∂(unitDiamond4.law.prod unitDiamond4.law)) =
        ∫ pq, c (m + 2) * (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
          if Chronological4 pq.1 pq.2 then
            binomWeight4 m k (unitDiamond4.law.real (openInterval pq.1 pq.2))
          else 0) ∂(unitDiamond4.law.prod unitDiamond4.law) := by
      refine integral_congr_ae ?_
      filter_upwards [hae_open] with pq ⟨hp, hq⟩
      dsimp only [term]
      by_cases hpq : Chronological4 pq.1 pq.2
      · rw [ite_eq_left hpq, ite_eq_left hpq, unitLaw_real_openInterval_eq hp hq hpq]
      · rw [ite_eq_right hpq, ite_eq_right hpq]
    rw [hcongr_pq]
    have hint2 : Integrable (fun pq : Event4 × Event4 =>
        c (m + 2) * (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
          if Chronological4 pq.1 pq.2 then
            binomWeight4 m k (unitDiamond4.law.real (openInterval pq.1 pq.2))
          else 0)) (unitDiamond4.law.prod unitDiamond4.law) := by
      refine (hterm_int m).congr ?_
      filter_upwards [hae_open] with pq ⟨hp, hq⟩
      dsimp only [term]
      by_cases hpq : Chronological4 pq.1 pq.2
      · rw [ite_eq_left hpq, ite_eq_left hpq, unitLaw_real_openInterval_eq hp hq hpq]
      · rw [ite_eq_right hpq, ite_eq_right hpq]
    rw [integral_prod _ hint2]
    dsimp only [g]
    rw [hslice_m]
    simp_rw [integral_const_mul]
  have hbound_sum : Summable (fun m : ℕ => (r : ℝ) ^ 2 * c m) := by
    have hexp : HasSum (fun m : ℕ => (r : ℝ) ^ m / (m.factorial : ℝ)) (Real.exp (r : ℝ)) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (r : ℝ)
    refine (hexp.mul_left ((r : ℝ) ^ 2 * Real.exp (-(r : ℝ)))).summable.congr fun m => ?_
    dsimp only [c]; ring
  have hhs_pt : ∀ pq : Event4 × Event4,
      HasSum (fun m => term m pq)
        ((r : ℝ) ^ 2 *
          if Chronological4 pq.1 pq.2 then
            ((r : ℝ) * intervalFrac4 pq.1 pq.2) ^ k / (k.factorial : ℝ) *
              Real.exp (-((r : ℝ) * intervalFrac4 pq.1 pq.2))
          else 0) := by
    intro pq
    by_cases hpq : Chronological4 pq.1 pq.2
    · simp only [term, ite_eq_left hpq]
      exact hasSum_poisson_binomWeight4 r k (intervalFrac4 pq.1 pq.2)
    · simp only [term, ite_eq_right hpq, mul_zero]
      exact hasSum_zero
  have hswap := hasSum_integral_of_dominated_convergence
    (μ := unitDiamond4.law.prod unitDiamond4.law)
    (fun m => fun _ => (r : ℝ) ^ 2 * c m)
    (fun m => (hterm_meas m).aestronglyMeasurable)
    (fun m => hterm_le m)
    (Eventually.of_forall fun _ => hbound_sum)
    (integrable_const _)
    (Eventually.of_forall hhs_pt)
  simp_rw [hterm_eq] at hswap
  rw [hswap.tsum_eq, integral_const_mul]

private theorem twoD_upper_triangle_moment (n : ℕ) :
    (∫ a in Set.Ioo (0 : ℝ) 1, ∫ b in Set.Ioo a 1, (b - a) ^ 2 * a ^ (2 * n) * b ^ (2 * n)) =
    (1 / 2 : ℝ) *
      (1 / (2 * (((n + 1 : ℕ) : ℝ) ^ 2) * (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3))) := by
  let K : ℝ × ℝ → ℝ := fun ab => (ab.2 - ab.1) ^ 2 * ab.1 ^ (2 * n) * ab.2 ^ (2 * n)
  have hK_cont : Continuous K := by unfold K; fun_prop
  have hK_int : Integrable K
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
    have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      isCompact_Icc.prod isCompact_Icc
    have hi : IntegrableOn K (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) volume :=
      hK_cont.continuousOn.integrableOn_compact hcomp
    rw [Measure.prod_restrict]
    exact hi.mono_set (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  have hupper_eq :
      (∫ a in Set.Ioo (0 : ℝ) 1, ∫ b in Set.Ioo a 1, K (a, b)) =
      ∫ ab, (if ab.1 < ab.2 then K ab else 0)
        ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
    have hint_u : Integrable (fun ab : ℝ × ℝ => if ab.1 < ab.2 then K ab else 0)
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
      refine hK_int.norm.mono'
        (Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
          hK_cont.measurable measurable_const).aestronglyMeasurable
        (Eventually.of_forall fun ab => ?_)
      split_ifs
      · exact le_rfl
      · rw [norm_zero]; exact norm_nonneg _
    rw [integral_prod _ hint_u]
    refine setIntegral_congr_fun measurableSet_Ioo fun a ha => ?_
    have hsub : Set.Ioo a 1 ⊆ Set.Ioo (0 : ℝ) 1 := fun b hb => ⟨ha.1.trans hb.1, hb.2⟩
    have hind :
        (∫ b in Set.Ioo (0 : ℝ) 1, if a < b then K (a, b) else 0) =
        ∫ b in Set.Ioo (0 : ℝ) 1, (Set.Ioo a 1).indicator (fun b => K (a, b)) b := by
      refine setIntegral_congr_fun measurableSet_Ioo fun b hb => ?_
      by_cases hlt : a < b
      · rw [ite_eq_left hlt, Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hlt, hb.2⟩)]
      · rw [ite_eq_right hlt, Set.indicator_of_notMem (fun h => hlt (Set.mem_Ioo.mp h).1)]
    rw [hind, setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub]
  have hlower_eq :
      (∫ ab, (if ab.1 < ab.2 then K ab else 0)
        ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1)))) =
      ∫ ab, (if ab.2 < ab.1 then K ab else 0)
        ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
    have hmp := Measure.measurePreserving_swap
      (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) (ν := volume.restrict (Set.Ioo (0 : ℝ) 1))
    have hcomp := hmp.integral_comp MeasurableEquiv.prodComm.measurableEmbedding
      (fun ab : ℝ × ℝ => if ab.2 < ab.1 then K ab else 0)
    rw [← hcomp]
    refine integral_congr_ae (Eventually.of_forall fun ab => ?_)
    simp only [Prod.fst_swap, Prod.snd_swap, K]
    by_cases hlt : ab.1 < ab.2
    · rw [ite_eq_left hlt, ite_eq_left hlt]; ring
    · rw [ite_eq_right hlt, ite_eq_right hlt]
  have hdiag_zero :
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1)))
        {ab : ℝ × ℝ | ab.1 = ab.2} = 0 := by
    rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
    have hsec : ∀ a : ℝ, (volume.restrict (Set.Ioo (0 : ℝ) 1))
        (Prod.mk a ⁻¹' {ab : ℝ × ℝ | ab.1 = ab.2}) = 0 := by
      intro a
      have hset : Prod.mk a ⁻¹' {ab : ℝ × ℝ | ab.1 = ab.2} = {a} := by
        ext b; simp [eq_comm]
      rw [hset, Measure.restrict_apply (measurableSet_singleton a)]
      exact measure_mono_null inter_subset_left (measure_singleton a)
    simp_rw [hsec]; simp
  have hsplit_sum :
      (∫ ab, (if ab.1 < ab.2 then K ab else 0)
        ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1)))) +
      (∫ ab, (if ab.2 < ab.1 then K ab else 0)
        ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1)))) =
      ∫ ab, K ab
        ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
    have hint1 : Integrable (fun ab : ℝ × ℝ => if ab.1 < ab.2 then K ab else 0)
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) :=
      hK_int.norm.mono'
        (Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
          hK_cont.measurable measurable_const).aestronglyMeasurable
        (Eventually.of_forall fun ab => by split_ifs <;> [exact le_rfl; simp])
    have hint2 : Integrable (fun ab : ℝ × ℝ => if ab.2 < ab.1 then K ab else 0)
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) :=
      hK_int.norm.mono'
        (Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
          hK_cont.measurable measurable_const).aestronglyMeasurable
        (Eventually.of_forall fun ab => by split_ifs <;> [exact le_rfl; simp])
    rw [← integral_add hint1 hint2]
    refine integral_congr_ae ?_
    have hae_ne : ∀ᵐ ab ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
        (volume.restrict (Set.Ioo (0 : ℝ) 1))), ab.1 ≠ ab.2 := by
      rw [ae_iff]
      simpa using hdiag_zero
    filter_upwards [hae_ne] with ab hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [ite_eq_left hlt, ite_eq_right (not_lt_of_gt hlt), add_zero]
    · rw [ite_eq_right (not_lt_of_gt hgt), ite_eq_left hgt, zero_add]
  have hfull :
      (∫ ab, K ab
        ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1)))) =
      1 / (2 * (((n + 1 : ℕ) : ℝ) ^ 2) * (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3)) := by
    rw [integral_prod K hK_int]
    have hpow01 : ∀ k : ℕ, (∫ x in Set.Ioo (0 : ℝ) 1, x ^ k) = 1 / ((k : ℝ) + 1) := by
      intro k
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        integral_pow]
      simp
    have hinnerK : ∀ a : ℝ, (∫ b in Set.Ioo (0 : ℝ) 1, K (a, b)) =
        a ^ (2 * n) / (2 * (n : ℝ) + 3) - 2 * a ^ (2 * n + 1) / (2 * (n : ℝ) + 2) +
          a ^ (2 * n + 2) / (2 * (n : ℝ) + 1) := by
      intro a
      have hexp : ∀ b : ℝ, K (a, b) =
          a ^ (2 * n) * b ^ (2 * n + 2) + (-(2 * a ^ (2 * n + 1))) * b ^ (2 * n + 1) +
            a ^ (2 * n + 2) * b ^ (2 * n) := fun b => by
        dsimp only [K]; ring
      simp_rw [hexp]
      have hi : ∀ c : ℝ, ∀ k : ℕ, IntegrableOn (fun b : ℝ => c * b ^ k) (Set.Ioo (0 : ℝ) 1) :=
        fun c k => ((Continuous.continuousOn (by fun_prop)).integrableOn_compact
          isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
      have h12 : IntegrableOn (fun b : ℝ =>
          a ^ (2 * n) * b ^ (2 * n + 2) + (-(2 * a ^ (2 * n + 1))) * b ^ (2 * n + 1))
          (Set.Ioo (0 : ℝ) 1) :=
        (hi (a ^ (2 * n)) (2 * n + 2)).add (hi (-(2 * a ^ (2 * n + 1))) (2 * n + 1))
      rw [integral_add h12 (hi (a ^ (2 * n + 2)) (2 * n)),
        integral_add (hi (a ^ (2 * n)) (2 * n + 2)) (hi (-(2 * a ^ (2 * n + 1))) (2 * n + 1)),
        integral_const_mul, integral_const_mul, integral_const_mul,
        hpow01 (2 * n + 2), hpow01 (2 * n + 1), hpow01 (2 * n)]
      push_cast
      ring
    simp_rw [hinnerK]
    have hi : ∀ c : ℝ, ∀ k : ℕ, IntegrableOn (fun a : ℝ => a ^ k / c) (Set.Ioo (0 : ℝ) 1) :=
      fun c k => ((Continuous.continuousOn (by fun_prop)).integrableOn_compact
        isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
    have hi2 : IntegrableOn (fun a : ℝ => 2 * a ^ (2 * n + 1) / (2 * (n : ℝ) + 2))
        (Set.Ioo (0 : ℝ) 1) :=
      ((Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc).mono_set
        Set.Ioo_subset_Icc_self
    have h12 : IntegrableOn (fun a : ℝ =>
        a ^ (2 * n) / (2 * (n : ℝ) + 3) - 2 * a ^ (2 * n + 1) / (2 * (n : ℝ) + 2))
        (Set.Ioo (0 : ℝ) 1) :=
      (hi (2 * (n : ℝ) + 3) (2 * n)).sub hi2
    rw [integral_add h12 (hi (2 * (n : ℝ) + 1) (2 * n + 2)),
      integral_sub (hi (2 * (n : ℝ) + 3) (2 * n)) hi2]
    have hr1 : (∫ a in Set.Ioo (0 : ℝ) 1, a ^ (2 * n) / (2 * (n : ℝ) + 3)) =
        (1 / (2 * (n : ℝ) + 1)) / (2 * (n : ℝ) + 3) := by
      rw [integral_div, hpow01 (2 * n)]; push_cast; rfl
    have hr2 : (∫ a in Set.Ioo (0 : ℝ) 1, 2 * a ^ (2 * n + 1) / (2 * (n : ℝ) + 2)) =
        2 * (1 / (2 * (n : ℝ) + 2)) / (2 * (n : ℝ) + 2) := by
      rw [integral_div, integral_const_mul, hpow01 (2 * n + 1)]; push_cast; ring
    have hr3 : (∫ a in Set.Ioo (0 : ℝ) 1, a ^ (2 * n + 2) / (2 * (n : ℝ) + 1)) =
        (1 / (2 * (n : ℝ) + 3)) / (2 * (n : ℝ) + 1) := by
      rw [integral_div, hpow01 (2 * n + 2)]; push_cast; ring
    rw [hr1, hr2, hr3]
    have h1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
    have h3 : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
    have h4 : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    push_cast
    field_simp [h1, h2, h3, h4]
    ring
  change (∫ a in Set.Ioo (0 : ℝ) 1, ∫ b in Set.Ioo a 1, K (a, b)) = _
  rw [hupper_eq]
  linarith [hlower_eq, hsplit_sum, hfull]

private theorem twoD_null_triangle_integral (n : ℕ) :
    ∫ r in Set.Ioo (0 : ℝ) (1 / 2),
      r ^ 2 * ∫ t in Set.Ioo r (1 - r), (t ^ 2 - r ^ 2) ^ (2 * n) =
    (1 / 96 : ℝ) * diamondMomentFactor n := by
  have hinner : ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2),
      r ^ 2 * ∫ t in Set.Ioo r (1 - r), (t ^ 2 - r ^ 2) ^ (2 * n) =
      ∫ a in Set.Ioo (0 : ℝ) 1,
        if a < 1 - 2 * r then r ^ 2 * (a * (a + 2 * r)) ^ (2 * n) else 0 := by
    intro r hr
    have hr0 : 0 < r := hr.1
    have hr1 : r < 1 - r := by linarith [hr.2]
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hr1.le]
    have hshift :
        (∫ t in r..(1 - r), (t ^ 2 - r ^ 2) ^ (2 * n)) =
        ∫ a in (0 : ℝ)..(1 - 2 * r), (a * (a + 2 * r)) ^ (2 * n) := by
      have hc := intervalIntegral.integral_comp_add_right
        (fun t : ℝ => (t ^ 2 - r ^ 2) ^ (2 * n)) r (a := (0 : ℝ)) (b := 1 - 2 * r)
      have h0 : (0 : ℝ) + r = r := by ring
      have h1 : (1 - 2 * r) + r = 1 - r := by ring
      rw [h0, h1] at hc
      rw [← hc]
      refine intervalIntegral.integral_congr fun a _ => ?_
      congr 1; ring
    rw [hshift, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (by linarith [hr.2]),
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hsub : Set.Ioo (0 : ℝ) (1 - 2 * r) ⊆ Set.Ioo (0 : ℝ) 1 :=
      fun a ha => ⟨ha.1, by linarith [ha.2]⟩
    have hind :
        (∫ a in Set.Ioo (0 : ℝ) 1,
          if a < 1 - 2 * r then r ^ 2 * (a * (a + 2 * r)) ^ (2 * n) else 0) =
        ∫ a in Set.Ioo (0 : ℝ) 1,
          (Set.Ioo (0 : ℝ) (1 - 2 * r)).indicator
            (fun a => r ^ 2 * (a * (a + 2 * r)) ^ (2 * n)) a := by
      refine setIntegral_congr_fun measurableSet_Ioo fun a ha => ?_
      by_cases hlt : a < 1 - 2 * r
      · rw [ite_eq_left hlt, Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨ha.1, hlt⟩)]
      · rw [ite_eq_right hlt, Set.indicator_of_notMem (fun h => hlt (Set.mem_Ioo.mp h).2)]
    rw [hind, setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub]
  rw [setIntegral_congr_fun measurableSet_Ioo hinner]
  let F : ℝ × ℝ → ℝ := fun ra =>
    if ra.2 < 1 - 2 * ra.1 then ra.1 ^ 2 * (ra.2 * (ra.2 + 2 * ra.1)) ^ (2 * n) else 0
  have hF_meas : Measurable F := by
    refine Measurable.ite (measurableSet_lt measurable_snd (by fun_prop))
      (by fun_prop) measurable_const
  have hF_int : Integrable F
      ((volume.restrict (Set.Ioo (0 : ℝ) (1 / 2))).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
    refine (integrable_const ((2 : ℝ) ^ (2 * n))).mono' hF_meas.aestronglyMeasurable ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with ra hra
    obtain ⟨hr, ha⟩ := hra
    dsimp only [F]
    split_ifs
    · have hr0 : 0 ≤ ra.1 := hr.1.le
      have hr1 : ra.1 ≤ 1 := by linarith [hr.2]
      have ha0 : 0 ≤ ra.2 := ha.1.le
      have ha1 : ra.2 ≤ 1 := ha.2.le
      have hprod_nn : 0 ≤ ra.2 * (ra.2 + 2 * ra.1) := by positivity
      have hprod_le : ra.2 * (ra.2 + 2 * ra.1) ≤ 2 := by nlinarith
      rw [Real.norm_of_nonneg (by positivity)]
      calc
        ra.1 ^ 2 * (ra.2 * (ra.2 + 2 * ra.1)) ^ (2 * n)
          ≤ 1 * (ra.2 * (ra.2 + 2 * ra.1)) ^ (2 * n) := by
            have hr2 : ra.1 ^ 2 ≤ 1 := by nlinarith
            exact mul_le_mul_of_nonneg_right hr2 (by positivity)
        _ = (ra.2 * (ra.2 + 2 * ra.1)) ^ (2 * n) := one_mul _
        _ ≤ 2 ^ (2 * n) := pow_le_pow_left₀ hprod_nn hprod_le (2 * n)
    · rw [norm_zero]; positivity
  rw [← integral_prod F hF_int, integral_prod_symm F hF_int]
  have hinner2 : ∀ a ∈ Set.Ioo (0 : ℝ) 1,
      (∫ r in Set.Ioo (0 : ℝ) (1 / 2), F (r, a)) =
      (1 / 8 : ℝ) * ∫ b in Set.Ioo a 1, (b - a) ^ 2 * a ^ (2 * n) * b ^ (2 * n) := by
    intro a ha
    have ha0 : 0 < a := ha.1
    have ha1 : a < 1 := ha.2
    have hsub : Set.Ioo (0 : ℝ) ((1 - a) / 2) ⊆ Set.Ioo (0 : ℝ) (1 / 2) :=
      fun r hr => ⟨hr.1, by linarith [hr.2]⟩
    have hind :
        (∫ r in Set.Ioo (0 : ℝ) (1 / 2), F (r, a)) =
        ∫ r in Set.Ioo (0 : ℝ) (1 / 2),
          (Set.Ioo (0 : ℝ) ((1 - a) / 2)).indicator
            (fun r => r ^ 2 * (a * (a + 2 * r)) ^ (2 * n)) r := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      dsimp only [F]
      by_cases hlt : a < 1 - 2 * r
      · rw [ite_eq_left hlt, Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hr.1, by linarith⟩)]
      · rw [ite_eq_right hlt,
          Set.indicator_of_notMem (fun h => hlt (by linarith [(Set.mem_Ioo.mp h).2]))]
    rw [hind, setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ (1 - a) / 2)]
    have hscale :
        (2 : ℝ) * ∫ r in (0 : ℝ)..((1 - a) / 2),
          ((2 * r) / 2) ^ 2 * (a * (a + 2 * r)) ^ (2 * n) =
        ∫ u in (0 : ℝ)..(1 - a), (u / 2) ^ 2 * (a * (a + u)) ^ (2 * n) := by
      have h := intervalIntegral.mul_integral_comp_mul_left (a := (0 : ℝ)) (b := (1 - a) / 2)
        (f := fun u : ℝ => (u / 2) ^ 2 * (a * (a + u)) ^ (2 * n)) (c := (2 : ℝ))
      simpa [mul_zero, show (2 : ℝ) * ((1 - a) / 2) = 1 - a by ring] using h
    have hshift :
        (∫ u in (0 : ℝ)..(1 - a), (u / 2) ^ 2 * (a * (a + u)) ^ (2 * n)) =
        ∫ b in a..1, ((b - a) / 2) ^ 2 * (a * b) ^ (2 * n) := by
      have h := intervalIntegral.integral_comp_add_left
        (fun b : ℝ => ((b - a) / 2) ^ 2 * (a * b) ^ (2 * n)) a (a := (0 : ℝ)) (b := 1 - a)
      have h0 : a + 0 = a := by ring
      have h1 : a + (1 - a) = 1 := by ring
      rw [h0, h1] at h
      rw [← h]
      refine intervalIntegral.integral_congr fun u _ => ?_
      congr 1; ring
    have heq_l : (∫ r in (0 : ℝ)..((1 - a) / 2), r ^ 2 * (a * (a + 2 * r)) ^ (2 * n)) =
        ∫ r in (0 : ℝ)..((1 - a) / 2), ((2 * r) / 2) ^ 2 * (a * (a + 2 * r)) ^ (2 * n) :=
      intervalIntegral.integral_congr fun r _ => by ring
    have heq_r : (∫ b in a..1, ((b - a) / 2) ^ 2 * (a * b) ^ (2 * n)) =
        (1 / 4 : ℝ) * ∫ b in a..1, (b - a) ^ 2 * a ^ (2 * n) * b ^ (2 * n) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun b _ => ?_
      rw [mul_pow]; ring
    rw [heq_l, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le ha1.le]
    linarith
  rw [setIntegral_congr_fun measurableSet_Ioo hinner2, integral_const_mul,
    twoD_upper_triangle_moment n]
  unfold diamondMomentFactor
  have hden : (((n + 1 : ℕ) : ℝ) ^ 2 * (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3)) ≠ 0 := by
    positivity
  field_simp [hden]
  ring

private theorem tipDiamond_moment_static {τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    (∫ z in tipDiamond (τ, 0), (z.1 ^ 2 - ‖z.2‖ ^ 2) ^ (2 * n)) =
      (Real.pi / 24) * diamondMomentFactor n * τ ^ (4 * n + 4) := by
  let f : Event4 → ℝ := fun z => (z.1 ^ 2 - ‖z.2‖ ^ 2) ^ (2 * n)
  let g : Event4 → ℝ := (tipDiamond (τ, 0)).indicator f
  have hg_cont : Continuous f := by dsimp only [f]; fun_prop
  have hbdd : ∀ z ∈ tipDiamond (τ, 0), ‖z‖ ≤ τ := by
    intro z hz
    have h1 : ‖z.2‖ < z.1 := hz.1
    have h2 : ‖0 - z.2‖ < τ - z.1 := hz.2
    rw [zero_sub, norm_neg] at h2
    have hz1_pos : 0 < z.1 := (norm_nonneg _).trans_lt h1
    have hz1_le : z.1 ≤ τ := by linarith [norm_nonneg z.2]
    have hz2_le : ‖z.2‖ ≤ τ := by linarith
    exact max_le (by rw [Real.norm_eq_abs, abs_of_pos hz1_pos]; exact hz1_le) hz2_le
  have hg_int : Integrable g := by
    have hsub : tipDiamond (τ, 0) ⊆ Metric.closedBall (0 : Event4) τ := fun z hz => by
      simpa [Metric.mem_closedBall, dist_zero_right] using hbdd z hz
    exact ((hg_cont.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Event4) τ)).mono_set hsub).integrable_indicator
      (isOpen_tipDiamond _).measurableSet
  rw [← integral_indicator (isOpen_tipDiamond _).measurableSet]
  change ∫ z : Event4, g z = _
  rw [Measure.volume_eq_prod, integral_prod_symm g hg_int]
  have hslice_int : Integrable (fun y : Space3 => ∫ t : ℝ, g (t, y)) := hg_int.integral_prod_right
  rw [integral_polar hslice_int]
  have hinner : ∀ u : Sphere2,
      (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ∫ t : ℝ, g (t, r • (u : Space3))) =
      (1 / 96 : ℝ) * diamondMomentFactor n * τ ^ (4 * n + 4) := by
    intro u
    have hval : ∀ r ∈ Set.Ioi (0 : ℝ),
        r ^ 2 * (∫ t : ℝ, g (t, r • (u : Space3))) =
        (Set.Ioo (0 : ℝ) (τ / 2)).indicator
          (fun r => r ^ 2 * ∫ t in Set.Ioo r (τ - r), (t ^ 2 - r ^ 2) ^ (2 * n)) r := by
      intro r hr
      have hr_pos : 0 < r := hr
      have hnorm : ‖r • (u : Space3)‖ = r := by
        rw [norm_smul_sphere, abs_of_pos hr_pos]
      have hset : (fun t : ℝ => (t, r • (u : Space3))) ⁻¹' tipDiamond (τ, 0) =
          Set.Ioo r (τ - r) := by
        ext t
        simp only [tipDiamond, futureCone, mem_preimage, mem_ofPred_eq, Prod.fst_sub, Prod.snd_sub,
          zero_sub, norm_neg, hnorm, mem_Ioo]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      have hg_eq : (fun t : ℝ => g (t, r • (u : Space3))) =
          (Set.Ioo r (τ - r)).indicator (fun t => (t ^ 2 - r ^ 2) ^ (2 * n)) := by
        funext t
        dsimp only [g, f]
        by_cases ht : t ∈ Set.Ioo r (τ - r)
        · have hmem : (t, r • (u : Space3)) ∈ tipDiamond (τ, 0) := by rw [← hset] at ht; exact ht
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem ht, hnorm]
        · have hnot : (t, r • (u : Space3)) ∉ tipDiamond (τ, 0) := by rw [← hset] at ht; exact ht
          rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem ht]
      rw [hg_eq, integral_indicator measurableSet_Ioo]
      by_cases hlt : r < τ / 2
      · rw [Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hr_pos, hlt⟩)]
      · rw [Set.indicator_of_notMem (fun h => hlt (Set.mem_Ioo.mp h).2)]
        have hemp : Set.Ioo r (τ - r) = ∅ := Set.Ioo_eq_empty (by linarith)
        rw [hemp, setIntegral_empty, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hval, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self]
    have hscale_t : ∀ r ∈ Set.Ioo (0 : ℝ) (τ / 2),
        r ^ 2 * (∫ t in Set.Ioo r (τ - r), (t ^ 2 - r ^ 2) ^ (2 * n)) =
        τ ^ (4 * n + 3) *
          ((r / τ) ^ 2 * ∫ s in Set.Ioo (r / τ) (1 - r / τ), (s ^ 2 - (r / τ) ^ 2) ^ (2 * n)) := by
      intro r hr
      have h1 : r ≤ τ - r := by linarith [(Set.mem_Ioo.mp hr).2]
      have h2 : r / τ ≤ 1 - r / τ := by
        rw [le_sub_iff_add_le]; field_simp [hτ.ne']; linarith [(Set.mem_Ioo.mp hr).2]
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le h1,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le h2]
      have hsub_t := intervalIntegral.mul_integral_comp_mul_left (a := r / τ) (b := 1 - r / τ)
        (f := fun t : ℝ => (t ^ 2 - r ^ 2) ^ (2 * n)) (c := τ)
      have ha : τ * (r / τ) = r := mul_div_cancel₀ r hτ.ne'
      have hb : τ * (1 - r / τ) = τ - r := by field_simp [hτ.ne']
      rw [ha, hb] at hsub_t
      rw [← hsub_t]
      have hpull : ∀ s : ℝ, ((τ * s) ^ 2 - r ^ 2) ^ (2 * n) =
          τ ^ (4 * n) * (s ^ 2 - (r / τ) ^ 2) ^ (2 * n) := fun s => by
        have hsq : (τ * s) ^ 2 - r ^ 2 = τ ^ 2 * (s ^ 2 - (r / τ) ^ 2) := by
          field_simp [hτ.ne']
        rw [hsq, mul_pow, ← pow_mul]
        congr 1; ring
      simp_rw [hpull]
      rw [intervalIntegral.integral_const_mul]
      have hr_sq : r ^ 2 = τ ^ 2 * (r / τ) ^ 2 := by field_simp [hτ.ne']
      rw [hr_sq]
      have hpow : τ ^ 2 * (τ * τ ^ (4 * n)) = τ ^ (4 * n + 3) := by ring
      linear_combination (r / τ) ^ 2 *
        (∫ s in (r / τ)..(1 - r / τ), (s ^ 2 - (r / τ) ^ 2) ^ (2 * n)) * hpow
    rw [setIntegral_congr_fun measurableSet_Ioo hscale_t, integral_const_mul,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ τ / 2)]
    have hscale_r := intervalIntegral.mul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1 / 2)
      (f := fun r : ℝ =>
        (r / τ) ^ 2 * ∫ s in Set.Ioo (r / τ) (1 - r / τ), (s ^ 2 - (r / τ) ^ 2) ^ (2 * n))
      (c := τ)
    simp only [mul_zero, show τ * (1 / 2 : ℝ) = τ / 2 by ring,
      mul_div_cancel_left₀ _ hτ.ne'] at hscale_r
    rw [← hscale_r, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, twoD_null_triangle_integral n]
    ring
  simp_rw [hinner]
  rw [integral_const, sphereMeasure_real_univ, smul_eq_mul]
  ring

private theorem tipDiamond_moment {p : Event4} (hp : p ∈ futureCone) (n : ℕ) :
    (∫ z in tipDiamond p, (z.1 ^ 2 - ‖z.2‖ ^ 2) ^ (2 * n)) =
      (Real.pi / 24) * diamondMomentFactor n * (p.1 ^ 2 - ‖p.2‖ ^ 2) ^ (2 * n + 2) := by
  obtain ⟨hT, hq⟩ := (mem_futureCone_iff p).mp hp
  obtain ⟨T, a⟩ := p
  simp only at hT hq ⊢
  let τ := Real.sqrt (T ^ 2 - ‖a‖ ^ 2)
  have hτ : 0 < τ := Real.sqrt_pos.mpr hq
  have hτ2 : τ ^ 2 = T ^ 2 - ‖a‖ ^ 2 := Real.sq_sqrt hq.le
  have h : ‖a‖ ^ 2 = T ^ 2 - τ ^ 2 := by linarith
  have hdet := boost_det_sq hT hτ h
  have hne : LinearMap.det (boost T τ a) ≠ 0 := by
    intro h0; rw [h0] at hdet; norm_num at hdet
  have habs : |LinearMap.det (boost T τ a)| = 1 :=
    (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).mp (by rw [sq_abs, hdet])
  let e : Event4 ≃ₗ[ℝ] Event4 :=
    LinearEquiv.ofLinearMap (boost T τ a) (boost T τ (-a))
      (by
        have hneg : ‖-a‖ ^ 2 = T ^ 2 - τ ^ 2 := by rw [norm_neg]; exact h
        simpa using boost_neg_comp hT hτ hneg)
      (boost_neg_comp hT hτ h)
  have hmp : MeasurePreserving e (volume : Measure Event4) (volume : Measure Event4) := by
    have hh := volume_event_isAddHaar
    refine ⟨e.toContinuousLinearEquiv.continuous.measurable, ?_⟩
    have hm := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure Event4) hne
    have hinv : |(LinearMap.det (boost T τ a))⁻¹| = 1 := by rw [abs_inv, habs, inv_one]
    change Measure.map (boost T τ a) (volume : Measure Event4) = volume
    rw [hm, hinv, ENNReal.ofReal_one, one_smul]
  have hquad : ∀ z : Event4, (boost T τ a z).1 ^ 2 - ‖(boost T τ a z).2‖ ^ 2 =
      z.1 ^ 2 - ‖z.2‖ ^ 2 := by
    intro z
    have hs : T + τ ≠ 0 := by positivity
    have hτ' := hτ.ne'
    rw [boost_apply]
    simp only
    rw [norm_add_sq_real, norm_smul, mul_pow, h, inner_smul_right, real_inner_comm,
      Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  rw [← integral_indicator (isOpen_tipDiamond _).measurableSet,
    ← hmp.integral_comp e.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
      ((tipDiamond (T, a)).indicator fun z => (z.1 ^ 2 - ‖z.2‖ ^ 2) ^ (2 * n))]
  have hpre : (fun z : Event4 =>
      ((tipDiamond (T, a)).indicator fun w => (w.1 ^ 2 - ‖w.2‖ ^ 2) ^ (2 * n)) (e z)) =
      (tipDiamond (τ, 0)).indicator (fun z => (z.1 ^ 2 - ‖z.2‖ ^ 2) ^ (2 * n)) := by
    funext z
    change ((tipDiamond (T, a)).indicator fun w => (w.1 ^ 2 - ‖w.2‖ ^ 2) ^ (2 * n))
      (boost T τ a z) = _
    have hiff : boost T τ a z ∈ tipDiamond (T, a) ↔ z ∈ tipDiamond (τ, 0) :=
      Set.ext_iff.mp (boost_preimage hT hτ h) z
    by_cases hz : z ∈ tipDiamond (τ, 0)
    · rw [Set.indicator_of_mem (hiff.mpr hz), Set.indicator_of_mem hz, hquad z]
    · rw [Set.indicator_of_notMem (fun h => hz (hiff.mp h)), Set.indicator_of_notMem hz]
  rw [hpre, integral_indicator (isOpen_tipDiamond _).measurableSet, tipDiamond_moment_static hτ n]
  have hpow : τ ^ (4 * n + 4) = (T ^ 2 - ‖a‖ ^ 2) ^ (2 * n + 2) := by
    rw [← hτ2, ← pow_mul]; congr 1; ring
  rw [hpow]

private theorem double_moment_unit (n : ℕ) :
    open Classical in
    (∫ pq : Event4 × Event4,
      (if Chronological4 pq.1 pq.2 then intervalFrac4 pq.1 pq.2 ^ n else 0)
      ∂(unitDiamond4.law.prod unitDiamond4.law)) =
    diamondMomentFactor n * diamondMomentFactor (n + 1) := by
  classical
  let _ : Measure.IsAddHaarMeasure (volume : Measure Event4) := volume_event_isAddHaar
  have hchr_meas : MeasurableSet {pq : Event4 × Event4 | Chronological4 pq.1 pq.2} := by
    change MeasurableSet {pq : Event4 × Event4 | ‖pq.2.2 - pq.1.2‖ < pq.2.1 - pq.1.1}
    exact measurableSet_lt (by fun_prop) (by fun_prop)
  have hfrac_cont : Continuous (fun pq : Event4 × Event4 => intervalFrac4 pq.1 pq.2 ^ n) := by
    unfold intervalFrac4; fun_prop
  have hae_open : ∀ᵐ pq ∂(unitDiamond4.law.prod unitDiamond4.law),
      pq.1 ∈ unitDiamond4.openRegion ∧ pq.2 ∈ unitDiamond4.openRegion :=
    (Measure.quasiMeasurePreserving_fst.ae ae_mem_unitOpenRegion).and
      (Measure.quasiMeasurePreserving_snd.ae ae_mem_unitOpenRegion)
  have hint : Integrable (fun pq : Event4 × Event4 =>
      if Chronological4 pq.1 pq.2 then intervalFrac4 pq.1 pq.2 ^ n else 0)
      (unitDiamond4.law.prod unitDiamond4.law) := by
    refine (integrable_const (1 : ℝ)).mono'
      (Measurable.ite hchr_meas hfrac_cont.measurable measurable_const).aestronglyMeasurable ?_
    filter_upwards [hae_open] with pq ⟨hp, hq⟩
    split_ifs with hpq
    · have hle : intervalFrac4 pq.1 pq.2 ≤ 1 := by
        rw [← unitLaw_real_openInterval_eq hp hq hpq]; exact measureReal_le_one
      have h0 : 0 ≤ intervalFrac4 pq.1 pq.2 := sq_nonneg _
      rw [Real.norm_of_nonneg (pow_nonneg h0 n)]
      exact pow_le_one₀ h0 hle
    · rw [norm_zero]; norm_num
  rw [integral_prod _ hint]
  have hvol : (volume : Measure Event4) unitDiamond4.openRegion =
      ENNReal.ofReal (Real.pi / 24) := by
    rw [unitDiamond4.volume_openRegion, unitDiamond4_properTime]; congr 1; ring
  have hpi : 0 < Real.pi / 24 := by positivity
  have hinner : ∀ p ∈ unitDiamond4.openRegion,
      (∫ q : Event4, (if Chronological4 p q then intervalFrac4 p q ^ n else 0) ∂unitDiamond4.law) =
      diamondMomentFactor n *
        ((((1 : ℝ) - p.1) ^ 2 - ‖(0 : Space3) - p.2‖ ^ 2) ^ (2 * (n + 1))) := by
    intro p hp
    rw [unitDiamond4.law_eq_open, integral_smul_measure, hvol, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hpi.le, smul_eq_mul]
    have hp1 : Chronological4 ((0 : ℝ), (0 : Space3)) p := hp.1
    have hset : {q : Event4 | q ∈ unitDiamond4.openRegion ∧ Chronological4 p q} =
        openInterval p (1, 0) := by
      ext q
      change (Chronological4 ((0 : ℝ), (0 : Space3)) q ∧
          Chronological4 q ((1 : ℝ), (0 : Space3))) ∧ Chronological4 p q ↔
        Chronological4 p q ∧ Chronological4 q ((1 : ℝ), (0 : Space3))
      exact ⟨fun ⟨⟨_, hq2⟩, hpq⟩ => ⟨hpq, hq2⟩,
        fun ⟨hpq, hq2⟩ => ⟨⟨chronological4_trans hp1 hpq, hq2⟩, hpq⟩⟩
    have h_eq :
        (∫ q in unitDiamond4.openRegion,
          if Chronological4 p q then intervalFrac4 p q ^ n else 0) =
        ∫ q in openInterval p (1, 0), intervalFrac4 p q ^ n := by
      have hind :
          (∫ q in unitDiamond4.openRegion,
            if Chronological4 p q then intervalFrac4 p q ^ n else 0) =
          ∫ q in unitDiamond4.openRegion,
            (openInterval p (1, 0)).indicator (fun q => intervalFrac4 p q ^ n) q := by
        refine setIntegral_congr_fun unitDiamond4.isOpen_openRegion.measurableSet fun q hq => ?_
        by_cases hpq : Chronological4 p q
        · have hmem : q ∈ openInterval p (1, 0) := by rw [← hset]; exact ⟨hq, hpq⟩
          rw [ite_eq_left hpq, Set.indicator_of_mem hmem]
        · have hnot : q ∉ openInterval p (1, 0) := by rw [← hset]; exact fun h => hpq h.2
          rw [ite_eq_right hpq, Set.indicator_of_notMem hnot]
      rw [hind, setIntegral_indicator (isOpen_openInterval4 _ _).measurableSet]
      have hsub : openInterval p (1, 0) ⊆ unitDiamond4.openRegion := by
        rw [← hset]; exact fun _ h => h.1
      rw [Set.inter_eq_right.mpr hsub]
    rw [h_eq, ← integral_indicator (isOpen_openInterval4 _ _).measurableSet,
      ← MeasureTheory.integral_add_left_eq_self
        (μ := volume) ((openInterval p (1, 0)).indicator fun q => intervalFrac4 p q ^ n) p]
    have hpre : (fun z : Event4 =>
        ((openInterval p (1, 0)).indicator fun q => intervalFrac4 p q ^ n) (p + z)) =
        (tipDiamond (((1 : ℝ), (0 : Space3)) - p)).indicator
          (fun z => (z.1 ^ 2 - ‖z.2‖ ^ 2) ^ (2 * n)) := by
      funext z
      have hiff : p + z ∈ openInterval p (1, 0) ↔ z ∈ tipDiamond (((1 : ℝ), (0 : Space3)) - p) := by
        simp only [openInterval, tipDiamond, futureCone, mem_ofPred_eq, Prod.fst_add, Prod.snd_add,
          Prod.fst_sub, Prod.snd_sub, add_sub_cancel_left, sub_add_eq_sub_sub]
      by_cases hz : z ∈ tipDiamond (((1 : ℝ), (0 : Space3)) - p)
      · rw [Set.indicator_of_mem (hiff.mpr hz), Set.indicator_of_mem hz]
        unfold intervalFrac4
        simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_left, ← pow_mul]
      · rw [Set.indicator_of_notMem (fun h => hz (hiff.mp h)), Set.indicator_of_notMem hz]
    rw [hpre, integral_indicator (isOpen_tipDiamond _).measurableSet]
    have hfc : ((1 : ℝ), (0 : Space3)) - p ∈ futureCone := hp.2
    rw [tipDiamond_moment hfc n]
    have hpow : 2 * n + 2 = 2 * (n + 1) := by ring
    rw [hpow]
    change (Real.pi / 24)⁻¹ *
      (Real.pi / 24 * diamondMomentFactor n *
        ((1 - p.1) ^ 2 - ‖(0 : Space3) - p.2‖ ^ 2) ^ (2 * (n + 1))) = _
    field_simp [hpi.ne']
  have houter_congr :
      (∫ p : Event4, ∫ q : Event4,
        (if Chronological4 p q then intervalFrac4 p q ^ n else 0)
        ∂unitDiamond4.law ∂unitDiamond4.law) =
      ∫ p : Event4,
        diamondMomentFactor n * ((((1 : ℝ) - p.1) ^ 2 - ‖(0 : Space3) - p.2‖ ^ 2) ^ (2 * (n + 1)))
        ∂unitDiamond4.law := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_unitOpenRegion] with p hp
    exact hinner p hp
  rw [houter_congr, integral_const_mul, unitDiamond4.law_eq_open, integral_smul_measure,
    hvol, ENNReal.toReal_inv, ENNReal.toReal_ofReal hpi.le, smul_eq_mul, unitDiamond4_openRegion,
    ← integral_indicator (isOpen_tipDiamond _).measurableSet,
    ← MeasureTheory.integral_sub_left_eq_self
      ((tipDiamond ((1 : ℝ), (0 : Space3))).indicator
        fun p => (((1 : ℝ) - p.1) ^ 2 - ‖(0 : Space3) - p.2‖ ^ 2) ^ (2 * (n + 1)))
      volume ((1 : ℝ), (0 : Space3))]
  have hpre2 : (fun w : Event4 =>
      ((tipDiamond ((1 : ℝ), (0 : Space3))).indicator
        fun p => (((1 : ℝ) - p.1) ^ 2 - ‖(0 : Space3) - p.2‖ ^ 2) ^ (2 * (n + 1)))
        (((1 : ℝ), (0 : Space3)) - w)) =
      (tipDiamond ((1 : ℝ), (0 : Space3))).indicator
        (fun w => (w.1 ^ 2 - ‖w.2‖ ^ 2) ^ (2 * (n + 1))) := by
    funext w
    have hiff : ((1 : ℝ), (0 : Space3)) - w ∈ tipDiamond ((1 : ℝ), (0 : Space3)) ↔
        w ∈ tipDiamond ((1 : ℝ), (0 : Space3)) := by
      simp only [tipDiamond, mem_ofPred_eq, sub_sub_cancel, and_comm]
    by_cases hw : w ∈ tipDiamond ((1 : ℝ), (0 : Space3))
    · rw [Set.indicator_of_mem (hiff.mpr hw), Set.indicator_of_mem hw]
      simp only [Prod.fst_sub, Prod.snd_sub, sub_sub_cancel]
    · rw [Set.indicator_of_notMem (fun h => hw (hiff.mp h)), Set.indicator_of_notMem hw]
  rw [hpre2, integral_indicator (isOpen_tipDiamond _).measurableSet,
    tipDiamond_moment_static one_pos (n + 1)]
  simp only [one_pow, mul_one]
  field_simp [hpi.ne']

theorem expected_sprinkledIntervalCount4_series (D : Diamond4) (r : ℝ≥0) (k : ℕ) :
    HasSum (diamondIntervalSeriesTerm (r : ℝ) k)
      (∫ s, sprinkledIntervalCount4 k s ∂poissonLaw4 D r) := by
  classical
  rw [expected_sprinkledIntervalCount4_eq_unit D r k,
    expected_sprinkledIntervalCount4_doubleIntegral r k]
  have hchr_meas : MeasurableSet {pq : Event4 × Event4 | Chronological4 pq.1 pq.2} := by
    change MeasurableSet {pq : Event4 × Event4 | ‖pq.2.2 - pq.1.2‖ < pq.2.1 - pq.1.1}
    exact measurableSet_lt (by fun_prop) (by fun_prop)
  have hae_open : ∀ᵐ pq ∂(unitDiamond4.law.prod unitDiamond4.law),
      pq.1 ∈ unitDiamond4.openRegion ∧ pq.2 ∈ unitDiamond4.openRegion :=
    (Measure.quasiMeasurePreserving_fst.ae ae_mem_unitOpenRegion).and
      (Measure.quasiMeasurePreserving_snd.ae ae_mem_unitOpenRegion)
  let F : ℕ → Event4 × Event4 → ℝ := fun m pq =>
    (r : ℝ) ^ 2 *
      if Chronological4 pq.1 pq.2 then
        (-1 : ℝ) ^ m * (r : ℝ) ^ (k + m) / ((k.factorial : ℝ) * (m.factorial : ℝ)) *
          intervalFrac4 pq.1 pq.2 ^ (k + m)
      else 0
  have hF_meas : ∀ m, Measurable (F m) := fun m => by
    have hc : Continuous (fun pq : Event4 × Event4 =>
        (-1 : ℝ) ^ m * (r : ℝ) ^ (k + m) / ((k.factorial : ℝ) * (m.factorial : ℝ)) *
          intervalFrac4 pq.1 pq.2 ^ (k + m)) := by
      unfold intervalFrac4; fun_prop
    exact measurable_const.mul (Measurable.ite hchr_meas hc.measurable measurable_const)
  let bound : ℕ → ℝ := fun m =>
    (r : ℝ) ^ 2 * ((r : ℝ) ^ (k + m) / ((k.factorial : ℝ) * (m.factorial : ℝ)))
  have hF_le : ∀ m, ∀ᵐ pq ∂(unitDiamond4.law.prod unitDiamond4.law), ‖F m pq‖ ≤ bound m := by
    intro m
    filter_upwards [hae_open] with pq ⟨hp, hq⟩
    have hr0 : (0 : ℝ) ≤ r := r.coe_nonneg
    have hbd0 : 0 ≤ bound m := by dsimp only [bound]; positivity
    dsimp only [F]
    split_ifs with hpq
    · have hle : intervalFrac4 pq.1 pq.2 ≤ 1 := by
        rw [← unitLaw_real_openInterval_eq hp hq hpq]; exact measureReal_le_one
      have h0 : 0 ≤ intervalFrac4 pq.1 pq.2 := sq_nonneg _
      simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Real.norm_of_nonneg hr0, Real.norm_of_nonneg h0,
        Real.norm_of_nonneg (Nat.cast_nonneg k.factorial),
        Real.norm_of_nonneg (Nat.cast_nonneg m.factorial)]
      have hpow : intervalFrac4 pq.1 pq.2 ^ (k + m) ≤ 1 := pow_le_one₀ h0 hle
      dsimp only [bound]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (by positivity) hpow) (sq_nonneg _)
    · rw [mul_zero, norm_zero]; exact hbd0
  have hbound_sum : Summable bound := by
    have hexp : HasSum (fun m : ℕ => (r : ℝ) ^ m / (m.factorial : ℝ)) (Real.exp (r : ℝ)) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (r : ℝ)
    refine (hexp.mul_left ((r : ℝ) ^ 2 * ((r : ℝ) ^ k / (k.factorial : ℝ)))).summable.congr
      fun m => ?_
    dsimp only [bound]
    rw [pow_add]; ring
  have hhs_pt : ∀ pq : Event4 × Event4,
      HasSum (fun m => F m pq)
        ((r : ℝ) ^ 2 *
          if Chronological4 pq.1 pq.2 then
            ((r : ℝ) * intervalFrac4 pq.1 pq.2) ^ k / (k.factorial : ℝ) *
              Real.exp (-((r : ℝ) * intervalFrac4 pq.1 pq.2))
          else 0) := by
    intro pq
    dsimp only [F]
    by_cases hpq : Chronological4 pq.1 pq.2
    · simp only [ite_eq_left hpq]
      have hexp :
          HasSum (fun m : ℕ => (-((r : ℝ) * intervalFrac4 pq.1 pq.2)) ^ m / (m.factorial : ℝ))
          (Real.exp (-((r : ℝ) * intervalFrac4 pq.1 pq.2))) := by
        simpa [Real.exp_eq_exp_ℝ] using
          NormedSpace.expSeries_div_hasSum_exp (-((r : ℝ) * intervalFrac4 pq.1 pq.2))
      have hsc := hexp.mul_left
        ((r : ℝ) ^ 2 * (((r : ℝ) * intervalFrac4 pq.1 pq.2) ^ k / (k.factorial : ℝ)))
      have hsum_eq :
          (r : ℝ) ^ 2 * (((r : ℝ) * intervalFrac4 pq.1 pq.2) ^ k / (k.factorial : ℝ)) *
            Real.exp (-((r : ℝ) * intervalFrac4 pq.1 pq.2)) =
          (r : ℝ) ^ 2 *
            (((r : ℝ) * intervalFrac4 pq.1 pq.2) ^ k / (k.factorial : ℝ) *
              Real.exp (-((r : ℝ) * intervalFrac4 pq.1 pq.2))) := by ring
      rw [← hsum_eq]
      refine hsc.congr_fun fun m => ?_
      have hneg : (-((r : ℝ) * intervalFrac4 pq.1 pq.2)) ^ m =
          (-1 : ℝ) ^ m * (r : ℝ) ^ m * intervalFrac4 pq.1 pq.2 ^ m := by
        rw [neg_eq_neg_one_mul, mul_pow, mul_pow]; ring
      rw [hneg, mul_pow, pow_add, pow_add]
      ring
    · simp only [ite_eq_right hpq, mul_zero]
      exact hasSum_zero
  have hswap := hasSum_integral_of_dominated_convergence
    (μ := unitDiamond4.law.prod unitDiamond4.law)
    (fun m => fun _ => bound m)
    (fun m => (hF_meas m).aestronglyMeasurable)
    hF_le
    (Eventually.of_forall fun _ => hbound_sum)
    (integrable_const _)
    (Eventually.of_forall hhs_pt)
  rw [integral_const_mul] at hswap
  refine hswap.congr_fun fun m => ?_
  have hpull : (∫ pq, F m pq ∂(unitDiamond4.law.prod unitDiamond4.law)) =
      (-1 : ℝ) ^ m * (r : ℝ) ^ (k + m + 2) / ((k.factorial : ℝ) * (m.factorial : ℝ)) *
        ∫ pq, (if Chronological4 pq.1 pq.2 then intervalFrac4 pq.1 pq.2 ^ (k + m) else 0)
          ∂(unitDiamond4.law.prod unitDiamond4.law) := by
    have heq : F m = fun pq =>
        ((-1 : ℝ) ^ m * (r : ℝ) ^ (k + m + 2) / ((k.factorial : ℝ) * (m.factorial : ℝ))) *
          if Chronological4 pq.1 pq.2 then intervalFrac4 pq.1 pq.2 ^ (k + m) else 0 := by
      funext pq
      dsimp only [F]
      split_ifs
      · rw [pow_add (r : ℝ) (k + m) 2]; ring
      · ring
    rw [heq, integral_const_mul]
  rw [hpull, double_moment_unit (k + m)]
  unfold diamondIntervalSeriesTerm
  ring

theorem flat4DActionBracket_hasSum {N : ℝ} (hN : 0 ≤ N) :
    HasSum (flat4DBracketSeriesTerm N) (flat4DActionBracket N) := by
  rcases eq_or_lt_of_le hN with rfl | hNpos
  · have hz : flat4DBracketSeriesTerm 0 = fun _ => 0 := by
      funext i; unfold flat4DBracketSeriesTerm; simp [zero_pow (Nat.succ_ne_zero i)]
    rw [hz, flat4DActionBracket, ite_eq_left le_rfl]
    exact hasSum_zero
  · let M := Real.sqrt N
    have hM : 0 < M := Real.sqrt_pos.mpr hNpos
    have hM2 : M ^ 2 = N := Real.sq_sqrt hN
    rw [flat4DActionBracket, ite_eq_right (not_le_of_gt hNpos)]
    change HasSum (flat4DBracketSeriesTerm N)
      (3 * M * ∫ u in Set.Ioo (0 : ℝ) M,
        ((1 - Real.exp (-(u ^ 2))) / u ^ 2) * (1 - u / M) ^ 2)
    let f : ℕ → ℝ → ℝ := fun i u =>
      3 * M * (((-1 : ℝ) ^ i * u ^ (2 * i) / (((i + 1).factorial : ℕ) : ℝ)) * (1 - u / M) ^ 2)
    let bound : ℕ → ℝ := fun i =>
      3 * M * (M ^ (2 * i) / (((i + 1).factorial : ℕ) : ℝ))
    have hf_meas : ∀ i, Measurable (f i) := fun i => by dsimp only [f]; fun_prop
    have hf_le : ∀ i, ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) M)), ‖f i u‖ ≤ bound i := by
      intro i
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hu0 : 0 ≤ u := hu.1.le
      have huM : u ≤ M := hu.2.le
      have h1u : 0 ≤ 1 - u / M := by
        have : u / M ≤ 1 := (div_le_one hM).mpr huM
        linarith
      have h1u_le : (1 - u / M) ^ 2 ≤ 1 := by
        have hdiv0 : 0 ≤ u / M := div_nonneg hu0 hM.le
        nlinarith
      dsimp only [f, bound]
      rw [norm_mul, norm_mul, norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one,
        one_pow, one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hM.le,
        Real.norm_of_nonneg (pow_nonneg hu0 _), Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (sq_nonneg _)]
      have hupow : u ^ (2 * i) ≤ M ^ (2 * i) := pow_le_pow_left₀ hu0 huM (2 * i)
      have hstep : u ^ (2 * i) / (((i + 1).factorial : ℕ) : ℝ) * (1 - u / M) ^ 2 ≤
          M ^ (2 * i) / (((i + 1).factorial : ℕ) : ℝ) := by
        calc
          u ^ (2 * i) / (((i + 1).factorial : ℕ) : ℝ) * (1 - u / M) ^ 2
            ≤ u ^ (2 * i) / (((i + 1).factorial : ℕ) : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left h1u_le (by positivity)
          _ = u ^ (2 * i) / (((i + 1).factorial : ℕ) : ℝ) := mul_one _
          _ ≤ M ^ (2 * i) / (((i + 1).factorial : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right hupow (by positivity)
      exact mul_le_mul_of_nonneg_left hstep (by positivity)
    have hbound_sum : Summable bound := by
      have hexp : HasSum (fun j : ℕ => (M ^ 2) ^ j / (j.factorial : ℝ)) (Real.exp (M ^ 2)) := by
        simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (M ^ 2)
      have hsh := (hasSum_nat_add_iff' 1).mpr hexp
      refine (hsh.summable.mul_left (3 * M / M ^ 2)).congr fun i => ?_
      dsimp only [bound]
      have hpow : (M ^ 2) ^ (i + 1) = M ^ 2 * M ^ (2 * i) := by
        rw [pow_succ, ← pow_mul]; ring
      rw [hpow]
      field_simp [hM.ne']
    have hhs_pt : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) M)),
        HasSum (fun i => f i u)
          (3 * M * (((1 - Real.exp (-(u ^ 2))) / u ^ 2) * (1 - u / M) ^ 2)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hu_ne : u ≠ 0 := hu.1.ne'
      have hexp : HasSum (fun j : ℕ => (-(u ^ 2)) ^ j / (j.factorial : ℝ))
          (Real.exp (-(u ^ 2))) := by
        simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (-(u ^ 2))
      have hsh := (hasSum_nat_add_iff' 1).mpr hexp
      simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hsh
      have hneg := hsh.neg
      have hdiv := hneg.div_const (u ^ 2)
      have hmul := (hdiv.mul_right ((1 - u / M) ^ 2)).mul_left (3 * M)
      have hsum_eq :
          3 * M * (-(Real.exp (-(u ^ 2)) - 1) / u ^ 2 * (1 - u / M) ^ 2) =
          3 * M * (((1 - Real.exp (-(u ^ 2))) / u ^ 2) * (1 - u / M) ^ 2) := by ring
      rw [← hsum_eq]
      refine hmul.congr_fun fun i => ?_
      dsimp only [f]
      have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu_ne
      have hneg : (-(u ^ 2)) ^ (i + 1) = -((-1 : ℝ) ^ i) * (u ^ 2 * u ^ (2 * i)) := by
        rw [neg_eq_neg_one_mul, mul_pow, pow_succ (-1 : ℝ) i, pow_succ (u ^ 2) i, ← pow_mul]
        ring
      rw [hneg]
      field_simp [hu2]
    have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) M)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    have hswap := hasSum_integral_of_dominated_convergence
      (μ := volume.restrict (Set.Ioo (0 : ℝ) M))
      (fun i => fun _ => bound i)
      (fun i => (hf_meas i).aestronglyMeasurable)
      hf_le
      (Eventually.of_forall fun _ => hbound_sum)
      (integrable_const _)
      hhs_pt
    rw [integral_const_mul] at hswap
    refine hswap.congr_fun fun i => ?_
    have hint_i :
        (∫ u in Set.Ioo (0 : ℝ) M, f i u) =
        3 * M * ((-1 : ℝ) ^ i / (((i + 1).factorial : ℕ) : ℝ)) *
          ∫ u in (0 : ℝ)..M, u ^ (2 * i) * (1 - u / M) ^ 2 := by
      have heq : f i = fun u =>
          (3 * M * ((-1 : ℝ) ^ i / (((i + 1).factorial : ℕ) : ℝ))) *
            (u ^ (2 * i) * (1 - u / M) ^ 2) := by
        funext u; dsimp only [f]; ring
      rw [heq, integral_const_mul, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le hM.le]
    have hpoly :
        (∫ u in (0 : ℝ)..M, u ^ (2 * i) * (1 - u / M) ^ 2) =
        M ^ (2 * i + 1) / (((i + 1 : ℕ) : ℝ) * (2 * (i : ℝ) + 1) * (2 * (i : ℝ) + 3)) := by
      have hexp : ∀ u : ℝ, u ^ (2 * i) * (1 - u / M) ^ 2 =
          u ^ (2 * i) + (-(2 / M)) * u ^ (2 * i + 1) + (1 / M ^ 2) * u ^ (2 * i + 2) := by
        intro u; ring
      simp_rw [hexp]
      have hi : ∀ g : ℝ → ℝ, Continuous g → IntervalIntegrable g volume 0 M :=
        fun g hg => hg.intervalIntegrable 0 M
      rw [intervalIntegral.integral_add ((hi _ (by fun_prop)).add (hi _ (by fun_prop)))
          (hi _ (by fun_prop)),
        intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_pow, integral_pow, integral_pow]
      simp only [zero_pow (Nat.succ_ne_zero _), sub_zero]
      have h1 : (2 * (i : ℝ) + 1) ≠ 0 := by positivity
      have h2 : (2 * (i : ℝ) + 2) ≠ 0 := by positivity
      have h3 : (2 * (i : ℝ) + 3) ≠ 0 := by positivity
      have h4 : (((i + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      have hp1 : M ^ (2 * i + 2) = M * M ^ (2 * i + 1) := by rw [pow_succ]; ring
      have hp2 : M ^ (2 * i + 3) = M ^ 2 * M ^ (2 * i + 1) := by rw [pow_succ, pow_succ]; ring
      rw [hp1, hp2]
      push_cast
      field_simp [hM.ne', h1, h2, h3, h4]
      ring
    rw [hint_i, hpoly]
    unfold flat4DBracketSeriesTerm
    have hMN : M * M ^ (2 * i + 1) = N ^ (i + 1) := by
      rw [← pow_succ', show 2 * i + 1 + 1 = 2 * (i + 1) by omega, pow_mul, hM2]
    symm
    calc
      3 * M * ((-1 : ℝ) ^ i / (((i + 1).factorial : ℕ) : ℝ)) *
          (M ^ (2 * i + 1) / (((i + 1 : ℕ) : ℝ) * (2 * (i : ℝ) + 1) * (2 * (i : ℝ) + 3)))
        = (-1 : ℝ) ^ i * (M * M ^ (2 * i + 1)) / (((i + 1).factorial : ℕ) : ℝ) *
            (3 / (((i + 1 : ℕ) : ℝ) * (2 * (i : ℝ) + 1) * (2 * (i : ℝ) + 3))) := by ring
      _ = (-1 : ℝ) ^ i * N ^ (i + 1) / (((i + 1).factorial : ℕ) : ℝ) *
            (3 / (((i + 1 : ℕ) : ℝ) * (2 * (i : ℝ) + 1) * (2 * (i : ℝ) + 3))) := by rw [hMN]

private theorem bd4_series_combination_identity (N : ℝ) (n : ℕ) :
    -(diamondIntervalSeriesTerm N 0 n) +
      9 * (if 1 ≤ n then diamondIntervalSeriesTerm N 1 (n - 1) else 0) -
      16 * (if 2 ≤ n then diamondIntervalSeriesTerm N 2 (n - 2) else 0) +
      8 * (if 3 ≤ n then diamondIntervalSeriesTerm N 3 (n - 3) else 0) =
    flat4DBracketSeriesTerm N (n + 1) := by
  have h0 : diamondIntervalSeriesTerm N 0 n =
      (-1 : ℝ) ^ n * N ^ (n + 2) / (n.factorial : ℝ) *
        diamondMomentFactor n * diamondMomentFactor (n + 1) := by
    unfold diamondIntervalSeriesTerm; simp
  have h1 : (if 1 ≤ n then diamondIntervalSeriesTerm N 1 (n - 1) else 0) =
      -((n : ℝ) * (-1 : ℝ) ^ n * N ^ (n + 2) / (n.factorial : ℝ) *
        diamondMomentFactor n * diamondMomentFactor (n + 1)) := by
    by_cases hn : 1 ≤ n
    · rw [ite_eq_left hn]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      unfold diamondIntervalSeriesTerm
      simp only [Nat.add_sub_cancel, Nat.factorial_one, Nat.cast_one, one_mul,
        show 1 + m = m + 1 by omega]
      rw [Nat.factorial_succ, pow_succ (-1 : ℝ) m]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hm1, hmf]
    · have hn0 : n = 0 := by omega
      subst hn0
      simp
  have h2 : (if 2 ≤ n then diamondIntervalSeriesTerm N 2 (n - 2) else 0) =
      ((n : ℝ) * ((n : ℝ) - 1) / 2) * (-1 : ℝ) ^ n * N ^ (n + 2) / (n.factorial : ℝ) *
        diamondMomentFactor n * diamondMomentFactor (n + 1) := by
    by_cases hn : 2 ≤ n
    · rw [ite_eq_left hn]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      unfold diamondIntervalSeriesTerm
      simp only [Nat.add_sub_cancel, show 2 + m = m + 2 by omega]
      have h2f : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
      rw [h2f, Nat.factorial_succ, Nat.factorial_succ, pow_add (-1 : ℝ) m 2]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hm1, hm2, hmf]
      ring
    · have hn01 : n = 0 ∨ n = 1 := by omega
      rcases hn01 with rfl | rfl <;> simp
  have h3 : (if 3 ≤ n then diamondIntervalSeriesTerm N 3 (n - 3) else 0) =
      -(((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6) * (-1 : ℝ) ^ n * N ^ (n + 2) /
        (n.factorial : ℝ) * diamondMomentFactor n * diamondMomentFactor (n + 1)) := by
    by_cases hn : 3 ≤ n
    · rw [ite_eq_left hn]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      unfold diamondIntervalSeriesTerm
      simp only [Nat.add_sub_cancel, show 3 + m = m + 3 by omega]
      have h3f : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
      rw [h3f, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, pow_add (-1 : ℝ) m 3]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hm3 : ((m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
      have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hm1, hm2, hm3, hmf]
      ring
    · have hn012 : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases hn012 with rfl | rfl | rfl <;> simp
  rw [h0, h1, h2, h3]
  unfold diamondMomentFactor flat4DBracketSeriesTerm
  rw [Nat.factorial_succ (n + 1), Nat.factorial_succ n, pow_succ (-1 : ℝ) n]
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  have ha : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hb : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hc : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have hd : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
  have he : (2 * ((n + 1 : ℕ) : ℝ) + 3) ≠ 0 := by positivity
  push_cast
  field_simp [hf, ha, hb, hc, hd, he]
  ring

theorem expected_sprinkledAction4d_eq_exact (D : Diamond4) (ρ : ℝ≥0) :
    ∫ s, sprinkledAction4d s ∂poissonLaw4 D (intensity4 D ρ) =
      bdElementCoefficient 4 * flat4DActionBracket (intensity4 D ρ : ℝ) := by
  let r := intensity4 D ρ
  let N : ℝ := (r : ℝ)
  have hcard_ae : (fun s : ℕ × (ℕ → Event4) => ((sprinkledFinset4 s).card : ℝ))
      =ᵐ[poissonLaw4 D r] fun s => (s.1 : ℝ) := by
    filter_upwards [retained_injective_ae4 D r] with s hs
    unfold sprinkledFinset4
    rw [Finset.card_image_of_injective _ hs, Finset.card_univ, Fintype.card_fin]
  have hEcard : (∫ s, ((sprinkledFinset4 s).card : ℝ) ∂poissonLaw4 D r) = N := by
    rw [integral_congr_ae hcard_ae, expected_size4 D r]
  have hsplit : (∫ s, sprinkledAction4d s ∂poissonLaw4 D r) =
      bdElementCoefficient 4 * N +
        ∑ k ∈ Finset.range 4,
          bdCoefficient 4 k * ∫ s, sprinkledIntervalCount4 k s ∂poissonLaw4 D r := by
    have hfun : sprinkledAction4d = fun s =>
        bdElementCoefficient 4 * ((sprinkledFinset4 s).card : ℝ) +
          ∑ k ∈ Finset.range 4, bdCoefficient 4 k * sprinkledIntervalCount4 k s := rfl
    rw [hfun,
      integral_add ((integrable_sprinkledCard4 D r).const_mul _)
        (integrable_finsetSum (Finset.range 4) fun k _ =>
          (integrable_sprinkledIntervalCount4 D r k).const_mul _),
      integral_const_mul, hEcard,
      integral_finsetSum (Finset.range 4) fun k _ =>
        (integrable_sprinkledIntervalCount4 D r k).const_mul _]
    congr 1
    refine Finset.sum_congr rfl fun k _ => integral_const_mul _ _
  rw [hsplit]
  obtain ⟨hc0, hc1, hc2, hc3, -⟩ := bdCoefficient_four_values
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    hc0, hc1, hc2, hc3, ← bdElementCoefficient_four]
  have hs0 := expected_sprinkledIntervalCount4_series D r 0
  have hs1 : HasSum (fun n : ℕ => if 1 ≤ n then diamondIntervalSeriesTerm N 1 (n - 1) else 0)
      (∫ s, sprinkledIntervalCount4 1 s ∂poissonLaw4 D r) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, show ¬ (1 ≤ 0) by omega, ↓reduceIte, sub_zero,
      show ∀ m : ℕ, 1 ≤ m + 1 by intro m; omega, Nat.add_sub_cancel]
    exact expected_sprinkledIntervalCount4_series D r 1
  have hs2 : HasSum (fun n : ℕ => if 2 ≤ n then diamondIntervalSeriesTerm N 2 (n - 2) else 0)
      (∫ s, sprinkledIntervalCount4 2 s ∂poissonLaw4 D r) := by
    rw [← hasSum_nat_add_iff' 2]
    have hz : ∑ i ∈ Finset.range 2,
        (if 2 ≤ i then diamondIntervalSeriesTerm N 2 (i - 2) else 0) = 0 := by
      simp [Finset.sum_range_succ]
    rw [hz, sub_zero]
    refine (expected_sprinkledIntervalCount4_series D r 2).congr_fun fun m => ?_
    have hle : 2 ≤ m + 2 := by omega
    rw [ite_eq_left hle, Nat.add_sub_cancel]
  have hs3 : HasSum (fun n : ℕ => if 3 ≤ n then diamondIntervalSeriesTerm N 3 (n - 3) else 0)
      (∫ s, sprinkledIntervalCount4 3 s ∂poissonLaw4 D r) := by
    rw [← hasSum_nat_add_iff' 3]
    have hz : ∑ i ∈ Finset.range 3,
        (if 3 ≤ i then diamondIntervalSeriesTerm N 3 (i - 3) else 0) = 0 := by
      simp [Finset.sum_range_succ]
    rw [hz, sub_zero]
    refine (expected_sprinkledIntervalCount4_series D r 3).congr_fun fun m => ?_
    have hle : 3 ≤ m + 3 := by omega
    rw [ite_eq_left hle, Nat.add_sub_cancel]
  have hcomb := (((hs0.neg.add (hs1.mul_left 9)).sub (hs2.mul_left 16)).add (hs3.mul_left 8))
  have hcomb_eq : HasSum (fun n : ℕ => flat4DBracketSeriesTerm N (n + 1))
      (-(∫ s, sprinkledIntervalCount4 0 s ∂poissonLaw4 D r) +
        9 * (∫ s, sprinkledIntervalCount4 1 s ∂poissonLaw4 D r) -
        16 * (∫ s, sprinkledIntervalCount4 2 s ∂poissonLaw4 D r) +
        8 * (∫ s, sprinkledIntervalCount4 3 s ∂poissonLaw4 D r)) :=
    hcomb.congr_fun (fun n => (bd4_series_combination_identity N n).symm)
  have hterm0 : flat4DBracketSeriesTerm N 0 = N := by
    unfold flat4DBracketSeriesTerm; norm_num
  have hbr_shift := (hasSum_nat_add_iff' 1).mpr (flat4DActionBracket_hasSum (N := N) r.coe_nonneg)
  simp only [Finset.sum_range_one, hterm0] at hbr_shift
  have hdiff := hcomb_eq.unique hbr_shift
  have hbr_eq :
      N - (∫ s, sprinkledIntervalCount4 0 s ∂poissonLaw4 D r) +
        9 * (∫ s, sprinkledIntervalCount4 1 s ∂poissonLaw4 D r) -
        16 * (∫ s, sprinkledIntervalCount4 2 s ∂poissonLaw4 D r) +
        8 * (∫ s, sprinkledIntervalCount4 3 s ∂poissonLaw4 D r) =
      flat4DActionBracket N := by
    linarith
  calc
    bdElementCoefficient 4 * N +
        (-(bdElementCoefficient 4) * (∫ s, sprinkledIntervalCount4 0 s ∂poissonLaw4 D r) +
          9 * bdElementCoefficient 4 * (∫ s, sprinkledIntervalCount4 1 s ∂poissonLaw4 D r) +
          -(16 * bdElementCoefficient 4) * (∫ s, sprinkledIntervalCount4 2 s ∂poissonLaw4 D r) +
          8 * bdElementCoefficient 4 * (∫ s, sprinkledIntervalCount4 3 s ∂poissonLaw4 D r))
      = bdElementCoefficient 4 *
          (N - (∫ s, sprinkledIntervalCount4 0 s ∂poissonLaw4 D r) +
            9 * (∫ s, sprinkledIntervalCount4 1 s ∂poissonLaw4 D r) -
            16 * (∫ s, sprinkledIntervalCount4 2 s ∂poissonLaw4 D r) +
            8 * (∫ s, sprinkledIntervalCount4 3 s ∂poissonLaw4 D r)) := by ring
    _ = bdElementCoefficient 4 * flat4DActionBracket N := by rw [hbr_eq]

theorem expected_sprinkledAction4d_finiteVolume_eq_exact (D : Diamond4) (ρ : ℝ≥0) :
    ∫ s, sprinkledAction4d s
        ∂PoissonSpatial.finiteVolumeLaw ρ ((volume : Measure Event4).restrict D.region) =
      bdElementCoefficient 4 * flat4DActionBracket (intensity4 D ρ : ℝ) := by
  rw [← poissonLaw4_eq_finiteVolume D ρ]
  exact expected_sprinkledAction4d_eq_exact D ρ

private theorem one_sub_exp_sq_bounds {u : ℝ} (hu : 0 < u) :
    0 < (1 - Real.exp (-(u ^ 2))) / u ^ 2 ∧
    (1 - Real.exp (-(u ^ 2))) / u ^ 2 ≤ 1 ∧
    (1 - Real.exp (-(u ^ 2))) / u ^ 2 ≤ 1 / u ^ 2 := by
  have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu
  have hexp_lt : Real.exp (-(u ^ 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hexp_ge : 1 - u ^ 2 ≤ Real.exp (-(u ^ 2)) := by
    have h := Real.add_one_le_exp (-(u ^ 2))
    linarith
  have hexp_pos : 0 < Real.exp (-(u ^ 2)) := Real.exp_pos _
  refine ⟨div_pos (by linarith) hu2, (div_le_one hu2).mpr (by linarith),
    div_le_div_of_nonneg_right (by linarith) hu2.le⟩

private noncomputable def gaussianTailKernel (u : ℝ) : ℝ :=
  (1 - Real.exp (-(u ^ 2))) / u ^ 2

private theorem integrableOn_one_sub_exp_sq_div_sq :
    IntegrableOn gaussianTailKernel (Set.Ioi (0 : ℝ)) := by
  unfold gaussianTailKernel
  have hcont : ContinuousOn (fun u : ℝ => (1 - Real.exp (-(u ^ 2))) / u ^ 2) (Set.Ioi (0 : ℝ)) :=
    (continuous_const.sub (Real.continuous_exp.comp (continuous_pow 2).neg)).continuousOn.div
      (continuous_pow 2).continuousOn (fun u hu => pow_ne_zero 2 (Set.mem_Ioi.mp hu).ne')
  have h1 : IntegrableOn (fun u : ℝ => (1 - Real.exp (-(u ^ 2))) / u ^ 2) (Set.Ioc (0 : ℝ) 1) := by
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).mono'
      ((hcont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    obtain ⟨hp, hle, _⟩ := one_sub_exp_sq_bounds hu.1
    rw [Real.norm_of_nonneg hp.le]
    exact hle
  have h2 : IntegrableOn (fun u : ℝ => (1 - Real.exp (-(u ^ 2))) / u ^ 2) (Set.Ioi (1 : ℝ)) := by
    have hrpow : IntegrableOn (fun u : ℝ => u ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one
    refine hrpow.mono'
      ((hcont.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := zero_lt_one.trans hu
    obtain ⟨hp, _, hle⟩ := one_sub_exp_sq_bounds hu0
    rw [Real.norm_of_nonneg hp.le]
    have heq : u ^ (-2 : ℝ) = 1 / u ^ 2 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu0.le, Real.rpow_natCast,
        one_div]
    rw [heq]
    exact hle
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) :=
    (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hunion]
  exact h1.union h2

private theorem integrable_exp_neg_sq : Integrable (fun u : ℝ => Real.exp (-(u ^ 2))) := by
  have h := integrable_exp_neg_mul_sq zero_lt_one
  refine h.congr (Eventually.of_forall fun u => ?_)
  dsimp only
  congr 1; ring

private theorem integral_Ioi_exp_neg_sq :
    (∫ u in Set.Ioi (0 : ℝ), Real.exp (-(u ^ 2))) = Real.sqrt Real.pi / 2 := by
  have hfull : (∫ u : ℝ, Real.exp (-(u ^ 2))) = Real.sqrt Real.pi := by
    have h := integral_gaussian (1 : ℝ)
    have heq : (fun u : ℝ => Real.exp (-(u ^ 2))) = fun u : ℝ => Real.exp (-1 * u ^ 2) := by
      funext u; congr 1; ring
    rw [heq]
    simpa only [div_one] using h
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ))
    integrable_exp_neg_sq.integrableOn integrable_exp_neg_sq.integrableOn
  have hneg := integral_comp_neg_Ioi (0 : ℝ) (fun u : ℝ => Real.exp (-(u ^ 2)))
  simp only [neg_zero, neg_sq] at hneg
  linarith

private theorem integral_Ioi_one_sub_exp_sq_div_sq :
    (∫ u in Set.Ioi (0 : ℝ), gaussianTailKernel u) = Real.sqrt Real.pi := by
  let h : ℝ → ℝ := gaussianTailKernel
  let g : ℝ → ℝ := fun u => h u - 2 * Real.exp (-(u ^ 2))
  let F : ℝ → ℝ := fun u => -(1 - Real.exp (-(u ^ 2))) / u
  have hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) :=
    integrableOn_one_sub_exp_sq_div_sq.sub (integrable_exp_neg_sq.integrableOn.const_mul 2)
  have hderiv : ∀ u : ℝ, 0 < u → HasDerivAt F (g u) u := by
    intro u hu
    have hnum : HasDerivAt (fun x : ℝ => -(1 - Real.exp (-(x ^ 2))))
        (-(2 * u * Real.exp (-(u ^ 2)))) u := by
      have hsq : HasDerivAt (fun x : ℝ => -(x ^ 2)) (-(2 * u)) u :=
        ((hasDerivAt_pow 2 u).neg).congr_deriv (by simp)
      have hexp : HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2)))
          (Real.exp (-(u ^ 2)) * (-(2 * u))) u := hsq.exp
      have hsub := (hasDerivAt_const u (1 : ℝ)).sub hexp
      have hneg := hsub.neg
      refine hneg.congr_deriv ?_
      ring
    have hq := hnum.div (hasDerivAt_id u) hu.ne'
    refine hq.congr_deriv ?_
    dsimp only [g, h, gaussianTailKernel]
    simp only [id_eq]
    field_simp [hu.ne']
    ring
  have hstep : ∀ n : ℕ,
      (∫ u in Set.Ioi (0 : ℝ),
        (Set.Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)).indicator g u) =
      F ((n : ℝ) + 1) - F (1 / ((n : ℝ) + 1)) := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hle : 1 / ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
      rw [div_le_iff₀ hn]; nlinarith
    have hsub : Set.Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) ⊆ Set.Ioi (0 : ℝ) :=
      fun u hu => lt_trans (by positivity) hu.1
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub,
      ← intervalIntegral.integral_of_le hle]
    have hint_g : IntervalIntegrable g volume (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
      exact hg_int.mono_set hsub
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu => ?_) hint_g
    rw [Set.uIcc_of_le hle] at hu
    exact hderiv u (lt_of_lt_of_le (by positivity) hu.1)
  have htend_lhs :
      Tendsto (fun n : ℕ =>
        ∫ u in Set.Ioi (0 : ℝ),
          (Set.Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)).indicator g u)
      atTop (𝓝 (∫ u in Set.Ioi (0 : ℝ), g u)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => ‖g u‖)
      (Eventually.of_forall fun n => hg_int.aestronglyMeasurable.indicator measurableSet_Ioc)
      (Eventually.of_forall fun n => Eventually.of_forall fun u => ?_)
      hg_int.norm ?_
    · by_cases hu : u ∈ Set.Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)
      · rw [Set.indicator_of_mem hu]
      · rw [Set.indicator_of_notMem hu, norm_zero]; exact norm_nonneg _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hu
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / u)
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt u
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (max N₁ N₂)] with n hn
      have h1 : 1 / ((n : ℝ) + 1) < u := by
        have hlt : 1 / u < (n : ℝ) + 1 := by
          have : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left N₁ N₂).trans hn
          linarith
        rw [div_lt_iff₀ (by positivity)]
        have hlt' := (div_lt_iff₀ hu0).mp hlt
        linarith
      have h2 : u ≤ (n : ℝ) + 1 := by
        have : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right N₁ N₂).trans hn
        linarith
      exact (Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨h1, h2⟩) g).symm
  have htend_rhs : Tendsto (fun n : ℕ => F ((n : ℝ) + 1) - F (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have hinv0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hF1 : Tendsto (fun n : ℕ => F ((n : ℝ) + 1)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) hinv0
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hexp0 : 0 < Real.exp (-(((n : ℝ) + 1) ^ 2)) := Real.exp_pos _
      have hexp1 : Real.exp (-(((n : ℝ) + 1) ^ 2)) < 1 :=
        Real.exp_lt_one_iff.mpr (by nlinarith)
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (by linarith), abs_of_pos hn]
      exact div_le_div_of_nonneg_right (by linarith) hn.le
    have hF2 : Tendsto (fun n : ℕ => F (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) hinv0
      have hε : 0 < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨hp, hle, _⟩ := one_sub_exp_sq_bounds hε
      dsimp only [F]
      have hnum_le : 1 - Real.exp (-((1 / ((n : ℝ) + 1)) ^ 2)) ≤ (1 / ((n : ℝ) + 1)) ^ 2 :=
        (div_le_one (sq_pos_of_pos hε)).mp hle
      have hnum_pos : 0 < 1 - Real.exp (-((1 / ((n : ℝ) + 1)) ^ 2)) :=
        (div_pos_iff_of_pos_right (sq_pos_of_pos hε)).mp hp
      rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hnum_pos, abs_of_pos hε,
        div_le_iff₀ hε]
      simpa [sq] using hnum_le
    simpa only [sub_zero] using hF1.sub hF2
  have hg_zero : (∫ u in Set.Ioi (0 : ℝ), g u) = 0 := by
    simp_rw [hstep] at htend_lhs
    exact tendsto_nhds_unique htend_lhs htend_rhs
  have hsub_int : (∫ u in Set.Ioi (0 : ℝ), g u) =
      (∫ u in Set.Ioi (0 : ℝ), h u) - 2 * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(u ^ 2)) := by
    dsimp only [g]
    rw [integral_sub integrableOn_one_sub_exp_sq_div_sq
      (integrable_exp_neg_sq.integrableOn.const_mul 2), integral_const_mul]
  rw [hsub_int, integral_Ioi_exp_neg_sq] at hg_zero
  linarith

theorem flat4DActionBracket_pos_and_lt_limit {N : ℝ} (hN : 0 < N) :
    0 < flat4DActionBracket N ∧
    normalizedFlat4DActionBracket N < 3 * Real.sqrt Real.pi := by
  let M := Real.sqrt N
  have hM : 0 < M := Real.sqrt_pos.mpr hN
  let h : ℝ → ℝ := gaussianTailKernel
  let f : ℝ → ℝ := fun u => h u * (1 - u / M) ^ 2
  have hf_int : IntegrableOn f (Set.Ioo (0 : ℝ) M) := by
    refine (integrableOn_one_sub_exp_sq_div_sq.mono_set Set.Ioo_subset_Ioi_self).mono' ?_ ?_
    · have hcont : ContinuousOn f (Set.Ioo (0 : ℝ) M) := by
        dsimp only [f, h, gaussianTailKernel]
        refine ((continuous_const.sub
          (Real.continuous_exp.comp (continuous_pow 2).neg)).continuousOn.div
          (continuous_pow 2).continuousOn
          (fun u hu => pow_ne_zero 2 (Set.mem_Ioo.mp hu).1.ne')).mul (by fun_prop)
      exact hcont.aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      obtain ⟨hp, _, _⟩ := one_sub_exp_sq_bounds hu.1
      have hle : (1 - u / M) ^ 2 ≤ 1 := by
        have h1 : 0 ≤ u / M := div_nonneg hu.1.le hM.le
        have h2 : u / M ≤ 1 := (div_le_one hM).mpr hu.2.le
        nlinarith
      dsimp only [f, h, gaussianTailKernel]
      rw [Real.norm_of_nonneg (mul_nonneg hp.le (sq_nonneg _))]
      exact mul_le_of_le_one_right hp.le hle
  have hpos_int : 0 < ∫ u in Set.Ioo (0 : ℝ) M, f u := by
    have hsub : Set.Ioo (M / 4) (M / 2) ⊆ Set.Ioo (0 : ℝ) M :=
      fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hc : 0 < ((1 - Real.exp (-((M / 4) ^ 2))) / (M / 2) ^ 2) * (1 / 2 : ℝ) ^ 2 := by
      have hm4 : 0 < (M / 4) ^ 2 := by positivity
      have hexp : Real.exp (-((M / 4) ^ 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      positivity
    have hlower :
        (∫ u in Set.Ioo (M / 4) (M / 2),
          ((1 - Real.exp (-((M / 4) ^ 2))) / (M / 2) ^ 2) * (1 / 2 : ℝ) ^ 2) ≤
        ∫ u in Set.Ioo (M / 4) (M / 2), f u := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
        (hf_int.mono_set hsub) measurableSet_Ioo fun u hu => ?_
      have hu1 : M / 4 < u := hu.1
      have hu2 : u < M / 2 := hu.2
      have hu0 : 0 < u := by linarith
      have hexp_le : Real.exp (-(u ^ 2)) ≤ Real.exp (-((M / 4) ^ 2)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hh_ge : (1 - Real.exp (-((M / 4) ^ 2))) / (M / 2) ^ 2 ≤ h u := by
        dsimp only [h, gaussianTailKernel]
        have hnum : 1 - Real.exp (-((M / 4) ^ 2)) ≤ 1 - Real.exp (-(u ^ 2)) := by linarith
        have hden : u ^ 2 ≤ (M / 2) ^ 2 := by nlinarith
        calc
          (1 - Real.exp (-((M / 4) ^ 2))) / (M / 2) ^ 2
            ≤ (1 - Real.exp (-(u ^ 2))) / (M / 2) ^ 2 :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ ≤ (1 - Real.exp (-(u ^ 2))) / u ^ 2 :=
              div_le_div_of_nonneg_left
                (by linarith [Real.exp_lt_one_iff.mpr (by nlinarith : -(u ^ 2) < 0)])
                (sq_pos_of_pos hu0) hden
      have hfac_ge : (1 / 2 : ℝ) ^ 2 ≤ (1 - u / M) ^ 2 := by
        have hdiv : u / M ≤ 1 / 2 := by rw [div_le_div_iff₀ hM two_pos]; linarith
        nlinarith
      exact mul_le_mul hh_ge hfac_ge (by positivity) (one_sub_exp_sq_bounds hu0).1.le
    have hconst_pos :
        0 < ∫ _u in Set.Ioo (M / 4) (M / 2),
          ((1 - Real.exp (-((M / 4) ^ 2))) / (M / 2) ^ 2) * (1 / 2 : ℝ) ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith)]
      have hlen : 0 < M / 2 - M / 4 := by linarith
      exact mul_pos hlen hc
    have hmono : (∫ u in Set.Ioo (M / 4) (M / 2), f u) ≤ ∫ u in Set.Ioo (0 : ℝ) M, f u :=
      setIntegral_mono_set hf_int
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          exact mul_nonneg (one_sub_exp_sq_bounds hu.1).1.le (sq_nonneg _))
        (Eventually.of_forall hsub)
    linarith
  have hlt_pi : (∫ u in Set.Ioo (0 : ℝ) M, f u) < Real.sqrt Real.pi := by
    rw [← integral_Ioi_one_sub_exp_sq_div_sq]
    have hf_le_h : (∫ u in Set.Ioo (0 : ℝ) M, f u) ≤ ∫ u in Set.Ioo (0 : ℝ) M, h u := by
      refine setIntegral_mono_on hf_int
        (integrableOn_one_sub_exp_sq_div_sq.mono_set Set.Ioo_subset_Ioi_self)
        measurableSet_Ioo fun u hu => ?_
      have hle : (1 - u / M) ^ 2 ≤ 1 := by
        have h1 : 0 ≤ u / M := div_nonneg hu.1.le hM.le
        have h2 : u / M ≤ 1 := (div_le_one hM).mpr hu.2.le
        nlinarith
      exact mul_le_of_le_one_right (one_sub_exp_sq_bounds hu.1).1.le hle
    have htail_pos : 0 < ∫ u in Set.Ioi M, h u := by
      have hsub : Set.Ioo M (M + 1) ⊆ Set.Ioi M := fun u hu => hu.1
      have hc : 0 < (1 - Real.exp (-(M ^ 2))) / (M + 1) ^ 2 := by
        have hexp : Real.exp (-(M ^ 2)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
        positivity
      have hlow : (∫ _u in Set.Ioo M (M + 1), (1 - Real.exp (-(M ^ 2))) / (M + 1) ^ 2) ≤
          ∫ u in Set.Ioo M (M + 1), h u := by
        refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
          (integrableOn_one_sub_exp_sq_div_sq.mono_set fun u hu => hM.trans hu.1)
          measurableSet_Ioo fun u hu => ?_
        have hu0 : 0 < u := hM.trans hu.1
        have hexp : Real.exp (-(u ^ 2)) ≤ Real.exp (-(M ^ 2)) :=
          Real.exp_le_exp.mpr (by nlinarith [hu.1])
        have hden : u ^ 2 ≤ (M + 1) ^ 2 := by nlinarith [hu.2]
        dsimp only [h, gaussianTailKernel]
        calc
          (1 - Real.exp (-(M ^ 2))) / (M + 1) ^ 2
            ≤ (1 - Real.exp (-(u ^ 2))) / (M + 1) ^ 2 :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
          _ ≤ (1 - Real.exp (-(u ^ 2))) / u ^ 2 :=
              div_le_div_of_nonneg_left
                (by linarith [Real.exp_lt_one_iff.mpr (by nlinarith : -(u ^ 2) < 0)])
                (sq_pos_of_pos hu0) hden
      have hcp : 0 < ∫ _u in Set.Ioo M (M + 1), (1 - Real.exp (-(M ^ 2))) / (M + 1) ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
          ENNReal.toReal_ofReal (by linarith)]
        have hlen : 0 < M + 1 - M := by linarith
        exact mul_pos hlen hc
      have hmono : (∫ u in Set.Ioo M (M + 1), h u) ≤ ∫ u in Set.Ioi M, h u :=
        setIntegral_mono_set
          (integrableOn_one_sub_exp_sq_div_sq.mono_set (Set.Ioi_subset_Ioi hM.le))
          (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
            exact (one_sub_exp_sq_bounds (hM.trans hu)).1.le)
          (Eventually.of_forall hsub)
      linarith
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) M ∪ Set.Ioi M :=
      (Set.Ioc_union_Ioi_eq_Ioi hM.le).symm
    have hadd : (∫ u in Set.Ioi (0 : ℝ), h u) =
        (∫ u in Set.Ioo (0 : ℝ) M, h u) + ∫ u in Set.Ioi M, h u := by
      rw [hunion, setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
          (integrableOn_one_sub_exp_sq_div_sq.mono_set Set.Ioc_subset_Ioi_self)
          (integrableOn_one_sub_exp_sq_div_sq.mono_set (Set.Ioi_subset_Ioi hM.le)),
        Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    linarith
  refine ⟨?_, ?_⟩
  · rw [flat4DActionBracket, ite_eq_right (not_le_of_gt hN)]
    exact mul_pos (by positivity) hpos_int
  · rw [normalizedFlat4DActionBracket, ite_eq_right (not_le_of_gt hN),
      flat4DActionBracket, ite_eq_right (not_le_of_gt hN)]
    have hsimp : 3 * M * (∫ u in Set.Ioo (0 : ℝ) M, f u) / M =
        3 * ∫ u in Set.Ioo (0 : ℝ) M, f u := by
      field_simp [hM.ne']
    change 3 * M * (∫ u in Set.Ioo (0 : ℝ) M, f u) / M < 3 * Real.sqrt Real.pi
    rw [hsimp]
    linarith

theorem normalizedFlat4DActionBracket_tendsto :
    Tendsto normalizedFlat4DActionBracket atTop (𝓝 (3 * Real.sqrt Real.pi)) := by
  let h : ℝ → ℝ := gaussianTailKernel
  let F : ℝ → ℝ → ℝ := fun N u =>
    (Set.Ioo (0 : ℝ) (Real.sqrt N)).indicator (fun u => h u * (1 - u / Real.sqrt N) ^ 2) u
  have hnorm_eq : ∀ᶠ N : ℝ in atTop,
      normalizedFlat4DActionBracket N = 3 * ∫ u in Set.Ioi (0 : ℝ), F N u := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with N hN
    have hM : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
    rw [normalizedFlat4DActionBracket, ite_eq_right (not_le_of_gt hN),
      flat4DActionBracket, ite_eq_right (not_le_of_gt hN)]
    have hdiv : 3 * Real.sqrt N *
        (∫ u in Set.Ioo (0 : ℝ) (Real.sqrt N), h u * (1 - u / Real.sqrt N) ^ 2) / Real.sqrt N =
        3 * ∫ u in Set.Ioo (0 : ℝ) (Real.sqrt N), h u * (1 - u / Real.sqrt N) ^ 2 := by
      field_simp [hM.ne']
    change 3 * Real.sqrt N *
        (∫ u in Set.Ioo (0 : ℝ) (Real.sqrt N), h u * (1 - u / Real.sqrt N) ^ 2) / Real.sqrt N = _
    rw [hdiv]
    congr 1
    dsimp only [F]
    rw [setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self]
  have htend_int :
      Tendsto (fun N : ℝ => ∫ u in Set.Ioi (0 : ℝ), F N u) atTop
        (𝓝 (∫ u in Set.Ioi (0 : ℝ), h u)) := by
    refine tendsto_integral_filter_of_dominated_convergence h ?_ ?_
      integrableOn_one_sub_exp_sq_div_sq ?_
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with N _
      have hm : Measurable (F N) := by
        dsimp only [F, h, gaussianTailKernel]
        refine Measurable.indicator ?_ measurableSet_Ioo
        fun_prop
      exact hm.aestronglyMeasurable
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with N hN
      have hM : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      dsimp only [F]
      by_cases hmem : u ∈ Set.Ioo (0 : ℝ) (Real.sqrt N)
      · rw [Set.indicator_of_mem hmem]
        obtain ⟨hp, _, _⟩ := one_sub_exp_sq_bounds hu
        have hle : (1 - u / Real.sqrt N) ^ 2 ≤ 1 := by
          have h1 : 0 ≤ u / Real.sqrt N := div_nonneg hu.le hM.le
          have h2 : u / Real.sqrt N ≤ 1 := (div_le_one hM).mpr hmem.2.le
          nlinarith
        dsimp only [h, gaussianTailKernel]
        rw [Real.norm_of_nonneg (mul_nonneg hp.le (sq_nonneg _))]
        exact mul_le_of_le_one_right hp.le hle
      · rw [Set.indicator_of_notMem hmem, norm_zero]
        exact (one_sub_exp_sq_bounds hu).1.le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hsqrt_top : Tendsto Real.sqrt atTop atTop :=
        tendsto_atTop_atTop.mpr fun b =>
          ⟨max 0 b ^ 2, fun x hx =>
            (le_max_right 0 b).trans (by
              rw [← Real.sqrt_sq (le_max_left 0 b)]
              exact Real.sqrt_le_sqrt hx)⟩
      have hdiv0 : Tendsto (fun N : ℝ => u / Real.sqrt N) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hsqrt_top
      have hfac1 : Tendsto (fun N : ℝ => h u * (1 - u / Real.sqrt N) ^ 2) atTop (𝓝 (h u)) := by
        have h1 : Tendsto (fun N : ℝ => (1 - u / Real.sqrt N) ^ 2) atTop (𝓝 1) := by
          simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv0).pow 2
        simpa using (tendsto_const_nhds (x := h u)).mul h1
      refine hfac1.congr' ?_
      filter_upwards [hsqrt_top.eventually_gt_atTop u] with N hN
      dsimp only [F]
      exact (Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨Set.mem_Ioi.mp hu, hN⟩)
        (fun x => h x * (1 - x / Real.sqrt N) ^ 2)).symm
  have hmul := htend_int.const_mul 3
  rw [integral_Ioi_one_sub_exp_sq_div_sq] at hmul
  exact hmul.congr' (hnorm_eq.mono fun _ h => h.symm)

private theorem scaledMeanAction4D_eq_normalized (D : Diamond4) {ρ : ℝ≥0} (hρ : 0 < ρ) :
    scaledMeanAction4D D ρ =
      bdElementCoefficient 4 * Real.sqrt (Real.pi * D.properTime ^ 4 / 24) *
        normalizedFlat4DActionBracket (intensity4 D ρ : ℝ) := by
  have hρR : 0 < (ρ : ℝ) := hρ
  have hNpos : 0 < (intensity4 D ρ : ℝ) := intensity4_pos D hρ
  have hVpos : 0 < Real.pi * D.properTime ^ 4 / 24 := by
    have hτ := D.properTime_pos; positivity
  rw [scaledMeanAction4D, ite_eq_right hρR.ne', expected_sprinkledAction4d_eq_exact,
    normalizedFlat4DActionBracket, ite_eq_right (not_le_of_gt hNpos)]
  have hN : (intensity4 D ρ : ℝ) = (ρ : ℝ) * (Real.pi * D.properTime ^ 4 / 24) :=
    intensity4_coe D ρ
  have hsqrtN : Real.sqrt (intensity4 D ρ : ℝ) =
      Real.sqrt (ρ : ℝ) * Real.sqrt (Real.pi * D.properTime ^ 4 / 24) := by
    rw [hN, Real.sqrt_mul hρR.le]
  have hsρ : Real.sqrt (ρ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hρR).ne'
  have hsV : Real.sqrt (Real.pi * D.properTime ^ 4 / 24) ≠ 0 := (Real.sqrt_pos.mpr hVpos).ne'
  rw [hsqrtN]
  field_simp [hsρ, hsV]

private theorem prefactor_mul_three_sqrt_pi (D : Diamond4) :
    bdElementCoefficient 4 * Real.sqrt (Real.pi * D.properTime ^ 4 / 24) * (3 * Real.sqrt Real.pi) =
      diamondJointArea D := by
  unfold diamondJointArea
  rw [bdElementCoefficient_four]
  have hτ : 0 ≤ D.properTime ^ 2 := sq_nonneg _
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  have h1 : Real.sqrt (Real.pi * D.properTime ^ 4 / 24) =
      Real.sqrt Real.pi * D.properTime ^ 2 / (2 * Real.sqrt 6) := by
    have hsq : Real.pi * D.properTime ^ 4 / 24 =
        Real.pi * (D.properTime ^ 2) ^ 2 / (2 ^ 2 * 6) := by ring
    rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_mul hpi, Real.sqrt_sq hτ,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [h1]
  have h6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h6sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hpisq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi
  field_simp [h6]
  rw [h6sq, hpisq]
  ring

theorem scaledMeanAction4D_tendsto_jointArea (D : Diamond4) :
    Tendsto (scaledMeanAction4D D) atTop (𝓝 (diamondJointArea D)) := by
  have hN_top : Tendsto (fun ρ : ℝ≥0 => (intensity4 D ρ : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr (intensity4_tendsto D)
  have hcomp := (normalizedFlat4DActionBracket_tendsto.comp hN_top).const_mul
    (bdElementCoefficient 4 * Real.sqrt (Real.pi * D.properTime ^ 4 / 24))
  rw [prefactor_mul_three_sqrt_pi D] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ≥0)] with ρ hρ
  exact (scaledMeanAction4D_eq_normalized D hρ).symm

theorem scaledMeanAction4D_heightTwoTau_tendsto {τ : ℝ} (hτ : 0 < τ) :
    diamondJointArea (heightTwoTauDiamond τ hτ) = 4 * Real.pi * τ ^ 2 ∧
    (volume : Measure Event4).real (heightTwoTauDiamond τ hτ).region =
      2 * Real.pi / 3 * τ ^ 4 ∧
    Tendsto (scaledMeanAction4D (heightTwoTauDiamond τ hτ)) atTop
      (𝓝 (4 * Real.pi * τ ^ 2)) := by
  have hpt : (heightTwoTauDiamond τ hτ).properTime = 2 * τ :=
    centeredDiamond4_properTime (by positivity)
  have harea : diamondJointArea (heightTwoTauDiamond τ hτ) = 4 * Real.pi * τ ^ 2 := by
    unfold diamondJointArea
    rw [hpt]; ring
  have hvol : (volume : Measure Event4).real (heightTwoTauDiamond τ hτ).region =
      2 * Real.pi / 3 * τ ^ 4 := by
    rw [(heightTwoTauDiamond τ hτ).volume_real_region, hpt]
    ring
  refine ⟨harea, hvol, ?_⟩
  rw [← harea]
  exact scaledMeanAction4D_tendsto_jointArea (heightTwoTauDiamond τ hτ)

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
  let D := heightTwoTauDiamond 1 one_pos
  obtain ⟨harea, hvol, htend⟩ := scaledMeanAction4D_heightTwoTau_tendsto one_pos
  have hpt : D.properTime = 2 := by
    change (centeredDiamond4 (2 * (1 : ℝ)) _).properTime = 2
    rw [centeredDiamond4_properTime]
    norm_num
  have hNpos : 0 < (intensity4 D 1 : ℝ) := intensity4_pos D one_pos
  obtain ⟨hbr_pos, hbr_lt⟩ := flat4DActionBracket_pos_and_lt_limit hNpos
  have hsc := scaledMeanAction4D_eq_normalized D one_pos
  have hpref_pos :
      0 < bdElementCoefficient 4 * Real.sqrt (Real.pi * D.properTime ^ 4 / 24) := by
    rw [bdElementCoefficient_four]
    have hτ := D.properTime_pos; positivity
  refine ⟨hpt, by simpa using hvol, by simpa using harea, ?_, ?_, by simpa using htend⟩
  · rw [hsc, normalizedFlat4DActionBracket, ite_eq_right (not_le_of_gt hNpos)]
    exact mul_pos hpref_pos (div_pos hbr_pos (Real.sqrt_pos.mpr hNpos))
  · rw [hsc]
    have h1 := mul_lt_mul_of_pos_left hbr_lt hpref_pos
    rw [prefactor_mul_three_sqrt_pi D, harea] at h1
    simpa using h1

theorem boosted_diamond_witness :
    boostedDiamond4.properTime = 4 ∧
    diamondJointArea boostedDiamond4 = 16 * Real.pi ∧
    Tendsto (scaledMeanAction4D boostedDiamond4) atTop (𝓝 (16 * Real.pi)) := by
  have hpt : boostedDiamond4.properTime = 4 := by
    unfold boostedDiamond4 Diamond4.properTime Diamond4.deltaT Diamond4.deltaX
    simp only [sub_zero, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
      PiLp.norm_single, norm_one, mul_one]
    have h16 : (5 : ℝ) ^ 2 - 3 ^ 2 = 4 ^ 2 := by norm_num
    rw [h16, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  have harea : diamondJointArea boostedDiamond4 = 16 * Real.pi := by
    unfold diamondJointArea
    rw [hpt]; ring
  refine ⟨hpt, harea, ?_⟩
  rw [← harea]
  exact scaledMeanAction4D_tendsto_jointArea boostedDiamond4

theorem causalSetAction4d_singleton_and_chain_witness :
    causalSetAction4d ({((0 : ℝ), (0 : Space3))} : Finset Event4) = bdElementCoefficient 4 ∧
    causalSetAction4d ({((0 : ℝ), (0 : Space3))} : Finset Event4) * Real.sqrt 6 = 4 ∧
    causalSetAction4d ({((0 : ℝ), (0 : Space3)), ((1 : ℝ), (0 : Space3))} : Finset Event4) =
      bdElementCoefficient 4 ∧
    causalSetAction4d
      ({((0 : ℝ), (0 : Space3)), ((1 : ℝ), (0 : Space3)), ((2 : ℝ), (0 : Space3))} : Finset Event4) =
      10 * bdElementCoefficient 4 := by
  classical
  let e0 : Event4 := ((0 : ℝ), (0 : Space3))
  let e1 : Event4 := ((1 : ℝ), (0 : Space3))
  let e2 : Event4 := ((2 : ℝ), (0 : Space3))
  have h01_ne : e0 ≠ e1 := fun h => by have := congrArg Prod.fst h; norm_num [e0, e1] at this
  have h02_ne : e0 ≠ e2 := fun h => by have := congrArg Prod.fst h; norm_num [e0, e2] at this
  have h12_ne : e1 ≠ e2 := fun h => by have := congrArg Prod.fst h; norm_num [e1, e2] at this
  have hp01 : Precedes4 e0 e1 := by unfold Precedes4; norm_num [e0, e1]
  have hp02 : Precedes4 e0 e2 := by unfold Precedes4; norm_num [e0, e2]
  have hp12 : Precedes4 e1 e2 := by unfold Precedes4; norm_num [e1, e2]
  have hnp10 : ¬ Precedes4 e1 e0 := by unfold Precedes4; norm_num [e0, e1]
  have hnp20 : ¬ Precedes4 e2 e0 := by unfold Precedes4; norm_num [e0, e2]
  have hnp21 : ¬ Precedes4 e2 e1 := by unfold Precedes4; norm_num [e1, e2]
  obtain ⟨hc0, hc1, hc2, hc3, -⟩ := bdCoefficient_four_values
  have hs1 : causalSetAction4d ({e0} : Finset Event4) = bdElementCoefficient 4 := by
    unfold causalSetAction4d causalSetIntervalCount4
    simp
  have hs1_sqrt : causalSetAction4d ({e0} : Finset Event4) * Real.sqrt 6 = 4 := by
    rw [hs1, bdElementCoefficient_four]
    have h6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [h6]
  have hs2 : causalSetAction4d ({e0, e1} : Finset Event4) = bdElementCoefficient 4 := by
    have hcard : ({e0, e1} : Finset Event4).card = 2 := Finset.card_pair h01_ne
    have hf01 : (({e0, e1} : Finset Event4).filter
        (fun z => z ≠ e0 ∧ z ≠ e1 ∧ Precedes4 e0 z ∧ Precedes4 z e1)).card = 0 := by
      have : ({e0, e1} : Finset Event4).filter
          (fun z => z ≠ e0 ∧ z ≠ e1 ∧ Precedes4 e0 z ∧ Precedes4 z e1) = ∅ := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false]
        rintro ⟨rfl | rfl, h1, h2, _, _⟩
        · exact h1 rfl
        · exact h2 rfl
      rw [this]; rfl
    have hN : ∀ k : ℕ, causalSetIntervalCount4 k ({e0, e1} : Finset Event4) =
        if k = 0 then 1 else 0 := by
      intro k
      unfold causalSetIntervalCount4
      rw [Finset.sum_pair h01_ne, Finset.sum_pair h01_ne, Finset.sum_pair h01_ne]
      simp [h01_ne, h01_ne.symm, hp01, hnp10, hf01, eq_comm]
    unfold causalSetAction4d
    rw [hcard, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, hN 0, hN 1, hN 2, hN 3, hc0, ← bdElementCoefficient_four]
    norm_num
    ring
  have hs3 : causalSetAction4d ({e0, e1, e2} : Finset Event4) =
      10 * bdElementCoefficient 4 := by
    have he0_not : e0 ∉ ({e1, e2} : Finset Event4) := by simp [h01_ne, h02_ne]
    have hcard : ({e0, e1, e2} : Finset Event4).card = 3 := by
      rw [Finset.card_insert_of_notMem he0_not, Finset.card_pair h12_ne]
    have hf01 : (({e0, e1, e2} : Finset Event4).filter
        (fun z => z ≠ e0 ∧ z ≠ e1 ∧ Precedes4 e0 z ∧ Precedes4 z e1)).card = 0 := by
      have : ({e0, e1, e2} : Finset Event4).filter
          (fun z => z ≠ e0 ∧ z ≠ e1 ∧ Precedes4 e0 z ∧ Precedes4 z e1) = ∅ := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false]
        rintro ⟨rfl | rfl | rfl, h1, h2, _, h4⟩
        · exact h1 rfl
        · exact h2 rfl
        · exact hnp21 h4
      rw [this]; rfl
    have hf12 : (({e0, e1, e2} : Finset Event4).filter
        (fun z => z ≠ e1 ∧ z ≠ e2 ∧ Precedes4 e1 z ∧ Precedes4 z e2)).card = 0 := by
      have : ({e0, e1, e2} : Finset Event4).filter
          (fun z => z ≠ e1 ∧ z ≠ e2 ∧ Precedes4 e1 z ∧ Precedes4 z e2) = ∅ := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false]
        rintro ⟨rfl | rfl | rfl, h1, h2, h3, _⟩
        · exact hnp10 h3
        · exact h1 rfl
        · exact h2 rfl
      rw [this]; rfl
    have hf02 : (({e0, e1, e2} : Finset Event4).filter
        (fun z => z ≠ e0 ∧ z ≠ e2 ∧ Precedes4 e0 z ∧ Precedes4 z e2)).card = 1 := by
      have : ({e0, e1, e2} : Finset Event4).filter
          (fun z => z ≠ e0 ∧ z ≠ e2 ∧ Precedes4 e0 z ∧ Precedes4 z e2) = {e1} := by
        ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, h1, h2, _, _⟩
          · exact (h1 rfl).elim
          · rfl
          · exact (h2 rfl).elim
        · rintro rfl
          exact ⟨Or.inr (Or.inl rfl), h01_ne.symm, h12_ne, hp01, hp12⟩
      rw [this]; rfl
    have hN : ∀ k : ℕ, causalSetIntervalCount4 k ({e0, e1, e2} : Finset Event4) =
        (if 0 = k then (2 : ℝ) else 0) + (if 1 = k then (1 : ℝ) else 0) := by
      intro k
      unfold causalSetIntervalCount4
      rw [Finset.sum_insert he0_not, Finset.sum_pair h12_ne,
        Finset.sum_insert he0_not, Finset.sum_pair h12_ne,
        Finset.sum_insert he0_not, Finset.sum_pair h12_ne,
        Finset.sum_insert he0_not, Finset.sum_pair h12_ne]
      simp [h01_ne, h02_ne, h12_ne, h01_ne.symm, h02_ne.symm, h12_ne.symm,
        hp01, hp02, hp12, hnp10, hnp20, hnp21, hf01, hf12, hf02]
      split_ifs <;> norm_num
    unfold causalSetAction4d
    rw [hcard, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, hN 0, hN 1, hN 2, hN 3, hc0, hc1, ← bdElementCoefficient_four]
    norm_num
    ring
  exact ⟨hs1, hs1_sqrt, hs2, hs3⟩

end Witnesses

assert_no_sorry conformallyFlatMetric4_isMetricOn
assert_no_sorry minkowskiMetricSpacetime_causalOrder_iff_metric
assert_no_sorry minkowskiMetricSpacetime_volume_diamond
assert_no_sorry metricFieldSpacetime_no_volumeFaithfulEmbedding
assert_no_sorry sprinkledFaithfulEmbedding4_minkowski_witness
assert_no_sorry benincasaDowkerAction_four_eq_causalSetAction4d
assert_no_sorry benincasaDowkerAction_four_eq_sprinkledAction4d
assert_no_sorry integrable_sprinkledAction4d
assert_no_sorry expected_sprinkledIntervalCount4_series
assert_no_sorry flat4DActionBracket_hasSum
assert_no_sorry expected_sprinkledAction4d_eq_exact
assert_no_sorry expected_sprinkledAction4d_finiteVolume_eq_exact
assert_no_sorry flat4DActionBracket_pos_and_lt_limit
assert_no_sorry normalizedFlat4DActionBracket_tendsto
assert_no_sorry scaledMeanAction4D_tendsto_jointArea
assert_no_sorry scaledMeanAction4D_heightTwoTau_tendsto
assert_no_sorry heightTwoTau_unit_witness
assert_no_sorry boosted_diamond_witness
assert_no_sorry causalSetAction4d_singleton_and_chain_witness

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
assert_pure_kernel conformallyFlatMetric4_isMetricOn
assert_pure_kernel minkowskiMetricSpacetime_causalOrder_iff_metric
assert_pure_kernel minkowskiMetricSpacetime_volume_diamond
assert_pure_kernel metricFieldSpacetime_no_volumeFaithfulEmbedding
assert_pure_kernel sprinkledFaithfulEmbedding4_minkowski_witness
assert_pure_kernel benincasaDowkerAction_four_eq_causalSetAction4d
assert_pure_kernel benincasaDowkerAction_four_eq_sprinkledAction4d
assert_pure_kernel integrable_sprinkledAction4d
assert_pure_kernel expected_sprinkledIntervalCount4_series
assert_pure_kernel flat4DActionBracket_hasSum
assert_pure_kernel expected_sprinkledAction4d_eq_exact
assert_pure_kernel expected_sprinkledAction4d_finiteVolume_eq_exact
assert_pure_kernel flat4DActionBracket_pos_and_lt_limit
assert_pure_kernel normalizedFlat4DActionBracket_tendsto
assert_pure_kernel scaledMeanAction4D_tendsto_jointArea
assert_pure_kernel scaledMeanAction4D_heightTwoTau_tendsto
assert_pure_kernel heightTwoTau_unit_witness
assert_pure_kernel boosted_diamond_witness
assert_pure_kernel causalSetAction4d_singleton_and_chain_witness

assert_statement_coupled conformallyFlatMetric4_isMetricOn
  [IsMetricOn, conformallyFlatMetric4, volDensity]
assert_statement_coupled minkowskiMetricSpacetime_causalOrder_iff_metric
  [minkowskiMetricSpacetime, coordinatesCausal, event4ToCoordinates]
assert_statement_coupled minkowskiMetricSpacetime_volume_diamond
  [minkowskiMetricSpacetime]
assert_statement_coupled metricFieldSpacetime_no_volumeFaithfulEmbedding
  [VolumeFaithfulEmbedding, metricFieldSpacetime]
assert_statement_coupled sprinkledFaithfulEmbedding4_minkowski_witness
  [sprinkledFaithfulEmbedding4, minkowskiMetricSpacetime, IsMetricOn, flatMinkowskiMetric4,
    unitDiamond4, VolumeFaithfulEmbedding, metricFieldSpacetime]
assert_statement_coupled benincasaDowkerAction_four_eq_causalSetAction4d
  [benincasaDowkerAction, causalSetAction4d]
assert_statement_coupled benincasaDowkerAction_four_eq_sprinkledAction4d
  [benincasaDowkerAction, sprinkledFinset4, sprinkledAction4d]
assert_statement_coupled integrable_sprinkledAction4d
  [sprinkledAction4d, poissonLaw4]
assert_statement_coupled expected_sprinkledIntervalCount4_series
  [diamondIntervalSeriesTerm, sprinkledIntervalCount4, poissonLaw4]
assert_statement_coupled flat4DActionBracket_hasSum
  [flat4DBracketSeriesTerm, flat4DActionBracket]
assert_statement_coupled expected_sprinkledAction4d_eq_exact
  [sprinkledAction4d, poissonLaw4, intensity4, bdElementCoefficient, flat4DActionBracket]
assert_statement_coupled expected_sprinkledAction4d_finiteVolume_eq_exact
  [sprinkledAction4d, PoissonSpatial.finiteVolumeLaw, bdElementCoefficient, flat4DActionBracket,
    intensity4]
assert_statement_coupled flat4DActionBracket_pos_and_lt_limit
  [flat4DActionBracket, normalizedFlat4DActionBracket]
assert_statement_coupled normalizedFlat4DActionBracket_tendsto
  [normalizedFlat4DActionBracket]
assert_statement_coupled scaledMeanAction4D_tendsto_jointArea
  [scaledMeanAction4D, diamondJointArea]
assert_statement_coupled scaledMeanAction4D_heightTwoTau_tendsto
  [diamondJointArea, heightTwoTauDiamond, scaledMeanAction4D]
assert_statement_coupled heightTwoTau_unit_witness
  [heightTwoTauDiamond, diamondJointArea, scaledMeanAction4D]
assert_statement_coupled boosted_diamond_witness
  [boostedDiamond4, diamondJointArea, scaledMeanAction4D]
assert_statement_coupled causalSetAction4d_singleton_and_chain_witness
  [causalSetAction4d, bdElementCoefficient]

end PhysProof.Pregeometry.FlatFourDimDiamondActionLimit
