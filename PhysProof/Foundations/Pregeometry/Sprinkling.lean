import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.CausalSet
import PhysProof.Foundations.Pregeometry.FaithfulEmbedding
import PhysProof.Foundations.Pregeometry.MyrheimMeyerPoisson
import PhysProof.Foundations.Pregeometry.MyrheimMeyerDimensionConsistency
import PhysProof.Foundations.Pregeometry.MyrheimMeyerPoissonConsistency
import PhysProof.Foundations.Pregeometry.SprinklingExpectedCountBoundary
import Mathlib.Data.Finset.Basic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Sprinkling: Poisson Process on Lorentzian Manifolds — A sprinkling is a Poisson point process on a Lorentzian manifold (M, g) at density rho. -/

namespace PhysProof.Pregeometry

structure Sprinkling (M : LorentzianManifold) (density : ℝ) where
  Points : Type*
  [fintype : Fintype Points]
  [deceq : DecidableEq Points]
  embed : Points → M.carrier
  embed_injective : Function.Injective embed
  density_pos : 0 < density

attribute [instance] Sprinkling.fintype Sprinkling.deceq

universe u

def trivialSprinkling (M : LorentzianManifold) (x : M.carrier)
    {density : ℝ} (hρ : 0 < density) : Sprinkling.{u} M density where
  Points := PUnit.{u + 1}
  embed := fun _ => x
  embed_injective := fun _ _ _ => Subsingleton.elim _ _
  density_pos := hρ

theorem sprinkling_nonempty (M : LorentzianManifold) (x : M.carrier)
    {density : ℝ} (hρ : 0 < density) : Nonempty (Sprinkling.{u} M density) :=
  ⟨trivialSprinkling M x hρ⟩

assert_no_sorry sprinkling_nonempty
assert_pure_kernel sprinkling_nonempty

def sprinklingCausalOrder {M : LorentzianManifold} {density : ℝ}
    (S : Sprinkling M density) (p q : S.Points) : Prop :=
  M.causalOrder (S.embed p) (S.embed q)

theorem sprinklingCausalOrder_refl {M : LorentzianManifold} {density : ℝ}
    (S : Sprinkling M density) (p : S.Points) :
    sprinklingCausalOrder S p p :=
  M.causal_refl _

theorem sprinklingCausalOrder_trans {M : LorentzianManifold} {density : ℝ}
    (S : Sprinkling M density) (p q r : S.Points)
    (hpq : sprinklingCausalOrder S p q) (hqr : sprinklingCausalOrder S q r) :
    sprinklingCausalOrder S p r :=
  M.causal_trans _ _ _ hpq hqr

theorem sprinklingCausalOrder_antisymm {M : LorentzianManifold} {density : ℝ}
    (S : Sprinkling M density) (p q : S.Points)
    (hpq : sprinklingCausalOrder S p q) (hqp : sprinklingCausalOrder S q p) :
    p = q := by
  have := M.causal_antisymm _ _ hpq hqp
  exact S.embed_injective this

theorem sprinklingIsFaithful {M : LorentzianManifold} {density : ℝ}
    (S : Sprinkling M density) :
    Function.Injective S.embed ∧
      ∀ (p q : S.Points),
        sprinklingCausalOrder S p q ↔ M.causalOrder (S.embed p) (S.embed q) :=
  ⟨S.embed_injective, fun _ _ => Iff.rfl⟩

theorem sprinklingLocallyFinite {M : LorentzianManifold} {density : ℝ}
    (S : Sprinkling M density) (region : Set M.carrier) :
    Set.Finite {p : S.Points | S.embed p ∈ region} :=
  Set.toFinite _

open MeasureTheory
open scoped NNReal ENNReal
open MyrheimMeyerTwoDimensional (Event Precedes)
open MyrheimMeyerDiamondTransport (Diamond)

def SprinklingExpectedCountHolds : Prop :=
  (∀ (X : Type) [MeasurableSpace X] (density : ℝ≥0) (vol : Measure X)
      [IsFiniteMeasure vol] [NeZero vol] (A : Set X), MeasurableSet A →
      (∫ ω, PoissonSpatial.countIn A ω ∂PoissonSpatial.finiteVolumeLaw density vol) =
        (density : ℝ) * vol.real A) ∧
  (∀ (D : Diamond) (density : ℝ≥0) (A : Set Event), MeasurableSet A →
      (∫ ω, PoissonSpatial.countIn A ω ∂MyrheimMeyerPoisson.poissonLaw D
        (MyrheimMeyerPoisson.intensity D density)) =
        (density : ℝ) * (volume : Measure Event).real (A ∩ D.region))

theorem SprinklingExpectedCountHolds.placeholder : SprinklingExpectedCountHolds :=
  ⟨fun _ _ density vol _ _ A hA => PoissonSpatial.expected_count_volume density vol A hA,
   fun D density A hA => MyrheimMeyerPoisson.expected_region_count D density A hA⟩

theorem sprinklingExpectedCount : SprinklingExpectedCountHolds :=
  SprinklingExpectedCountHolds.placeholder

theorem sprinklingExpectedCount_positive_control :
    (∫ ω, PoissonSpatial.countIn Set.univ ω ∂PoissonSpatial.finiteVolumeLaw 2
        (Measure.dirac ())) = 2 ∧
    ∀ {r : ℝ≥0}, 0 < r →
      0 < ∫ ω, PoissonSpatial.countIn Set.univ ω
        ∂PoissonSpatial.spatialLaw r (Measure.dirac ()) := by
  refine ⟨?_, fun hr => ?_⟩
  · simpa using
      PoissonSpatial.expected_count_volume 2 (Measure.dirac ()) Set.univ MeasurableSet.univ
  · exact PoissonSpatial.expected_count_pos hr (Measure.dirac ()) Set.univ MeasurableSet.univ
      (by simp)

theorem sprinklingExpectedCount_negative_controls :
    (∀ ρ : ℝ, 0 < ρ →
      ¬ ∃ μ : Measure (Set (Fin 2)), IsProbabilityMeasure μ ∧
        ∀ A : Set (Fin 2),
          (∫ S, SprinklingExpectedCountBoundary.count A S ∂μ) =
            ρ * SprinklingExpectedCountBoundary.twoPointModel.volume A) ∧
    (∀ ρ : ℝ, 1 < ρ →
      ¬ ∃ μ : Measure (Set (Fin 2)), IsProbabilityMeasure μ ∧
        ∀ A : Set (Fin 2),
          (∫ S, SprinklingExpectedCountBoundary.count A S ∂μ) = ρ * (A.ncard : ℝ)) :=
  ⟨SprinklingExpectedCountBoundary.no_expected_count_law,
   SprinklingExpectedCountBoundary.no_counting_volume_law_above_one⟩

def MyrheimMeyerDimensionHolds : Prop :=
  StrictAntiOn MyrheimMeyerGammaRatio.ratio (Set.Ici 2) ∧
  MyrheimMeyerGammaRatio.ratio '' Set.Ici 2 = Set.Ioc 0 (1 / 4) ∧
  (∀ r : ℝ, 0 < r → r ≤ 1 / 4 →
    ∃! d : ℝ, 2 ≤ d ∧ MyrheimMeyerGammaRatio.ratio d = r) ∧
  (∀ d : ℝ, 2 ≤ d →
    MyrheimMeyerDimensionConsistency.estimate (MyrheimMeyerGammaRatio.ratio d) = some d) ∧
  MyrheimMeyerGammaRatio.ratio 2 = 1 / 4 ∧
  MyrheimMeyerGammaRatio.ratio 4 = 1 / 20 ∧
  (∀ D : Diamond,
    ∀ᵐ ω ∂PoissonSpatial.placementLaw D.law,
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, ∃ d : ℝ,
        MyrheimMeyerDimensionConsistency.estimate
          (MyrheimMeyerStrongLaw.prefixCount n ω / (n : ℝ) ^ 2) = some d ∧ |d - 2| < ε) ∧
  (∀ (D : Diamond) (ε : ℝ), 0 < ε →
    Filter.Tendsto (fun density : ℝ≥0 =>
      (PoissonSpatial.finiteVolumeLaw density
        ((volume : Measure Event).restrict D.region)).real
        (MyrheimMeyerPoissonConsistency.deviationEvent ε))
      Filter.atTop (nhds 0))

theorem MyrheimMeyerDimensionHolds.placeholder : MyrheimMeyerDimensionHolds :=
  ⟨MyrheimMeyerGammaRatio.ratio_strictAnti,
   MyrheimMeyerGammaRatio.ratio_image,
   fun _ hr hr2 => MyrheimMeyerGammaRatio.existsUnique_dimension hr hr2,
   fun _ hd => MyrheimMeyerDimensionConsistency.estimate_ratio hd,
   MyrheimMeyerGammaRatio.ratio_two,
   MyrheimMeyerGammaRatio.ratio_four,
   MyrheimMeyerDimensionConsistency.ae_dimension_consistency,
   fun D ε hε => MyrheimMeyerPoissonConsistency.finiteVolume_deviation_probability_tendsto D ε hε⟩

theorem myrheimMeyerDimension : MyrheimMeyerDimensionHolds :=
  MyrheimMeyerDimensionHolds.placeholder

theorem myrheimMeyerDimension_positive_controls :
    MyrheimMeyerDimensionConsistency.estimate (1 / 4) = some 2 ∧
    MyrheimMeyerDimensionConsistency.estimate (1 / 20) = some 4 :=
  ⟨MyrheimMeyerDimensionConsistency.estimate_quarter,
   MyrheimMeyerDimensionConsistency.estimate_twentieth⟩

theorem myrheimMeyerDimension_negative_controls :
    MyrheimMeyerDimensionConsistency.estimate 0 = none ∧
    MyrheimMeyerDimensionConsistency.estimate (-1) = none ∧
    (¬ ∃ d : ℝ, 2 ≤ d ∧ MyrheimMeyerGammaRatio.ratio d = 0) ∧
    MyrheimMeyerGammaRatio.ratio 4 ≠ 1 / 60 := by
  refine ⟨MyrheimMeyerDimensionConsistency.estimate_zero,
    MyrheimMeyerDimensionConsistency.estimate_negative, ?_,
    MyrheimMeyerGammaRatio.ratio_four_ne_one_sixtieth⟩
  rintro ⟨d, hd, he⟩
  have hpos := MyrheimMeyerGammaRatio.ratio_pos (by linarith : 0 < d)
  linarith

def MyrheimMeyer2dHolds : Prop :=
  ∀ D : Diamond,
    (D.law.prod D.law) {p | Precedes p.1 p.2 ∨ Precedes p.2 p.1} = 1/2 ∧
    (∀ n : ℕ, 2 ≤ n →
      (∫ ω, Diamond.causalFraction ω ∂D.iidLaw n) = 1/2) ∧
    (∀ r : ℝ≥0,
      (∫ ω, MyrheimMeyerPoisson.pairCount ω ∂MyrheimMeyerPoisson.poissonLaw D r) =
        (r:ℝ)^2/4) ∧
    (∀ r : ℝ≥0,
      (∫ ω, MyrheimMeyerPoisson.fraction ω ∂MyrheimMeyerPoisson.poissonLaw D r) =
        (1-Real.exp (-(r:ℝ))*(1+r))/2) ∧
    (∀ r : ℝ≥0, 0 < r →
      (∫ ω, MyrheimMeyerPoisson.fraction ω ∂ProbabilityTheory.cond
        (MyrheimMeyerPoisson.poissonLaw D r)
        (Set.Ici 2 ×ˢ (Set.univ : Set (ℕ → Event)))) = 1/2)

theorem MyrheimMeyer2dHolds.placeholder : MyrheimMeyer2dHolds := by
  intro D
  exact ⟨D.law_comparable, D.expected_causalFraction,
    MyrheimMeyerPoisson.expected_pairCount D, MyrheimMeyerPoisson.expected_fraction D,
    fun r hr => MyrheimMeyerPoisson.expected_fraction_conditioned D hr⟩

theorem myrheimMeyer_2d : MyrheimMeyer2dHolds :=
  MyrheimMeyer2dHolds.placeholder

theorem myrheimMeyer_2d_finite_poisson_bias (D : Diamond) (r : ℝ≥0) :
    (∫ ω, MyrheimMeyerPoisson.fraction ω ∂MyrheimMeyerPoisson.poissonLaw D r) < 1/2 :=
  MyrheimMeyerPoisson.unconditional_fraction_lt_half D r

theorem myrheimMeyer_2d_realized_controls (D : Diamond) :
    Diamond.causalFraction (D.sampleMap MyrheimMeyerTwoDimensional.timelikeSample) = 1 ∧
    Diamond.causalFraction (D.sampleMap MyrheimMeyerTwoDimensional.spacelikeSample) = 0 :=
  D.finite_sample_control

example :
    Diamond.causalFraction (MyrheimMeyerDiamondTransport.tiltedDiamond.sampleMap
      MyrheimMeyerTwoDimensional.timelikeSample) = 1 :=
  (myrheimMeyer_2d_realized_controls MyrheimMeyerDiamondTransport.tiltedDiamond).1

assert_pure_kernel SprinklingExpectedCountHolds
assert_pure_kernel SprinklingExpectedCountHolds.placeholder
assert_pure_kernel sprinklingExpectedCount
assert_pure_kernel sprinklingExpectedCount_positive_control
assert_pure_kernel sprinklingExpectedCount_negative_controls
assert_pure_kernel MyrheimMeyerDimensionHolds
assert_pure_kernel MyrheimMeyerDimensionHolds.placeholder
assert_pure_kernel myrheimMeyerDimension
assert_pure_kernel myrheimMeyerDimension_positive_controls
assert_pure_kernel myrheimMeyerDimension_negative_controls
assert_pure_kernel MyrheimMeyer2dHolds
assert_pure_kernel MyrheimMeyer2dHolds.placeholder
assert_pure_kernel myrheimMeyer_2d
assert_pure_kernel myrheimMeyer_2d_finite_poisson_bias
assert_pure_kernel myrheimMeyer_2d_realized_controls

end PhysProof.Pregeometry

namespace PhysProof.Pregeometry
assert_no_sorry myrheimMeyerDimension
assert_no_sorry myrheimMeyer_2d
assert_no_sorry sprinklingExpectedCount
end PhysProof.Pregeometry
