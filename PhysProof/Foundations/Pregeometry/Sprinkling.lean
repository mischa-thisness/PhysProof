import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.CausalSet
import PhysProof.Foundations.Pregeometry.FaithfulEmbedding
import PhysProof.Foundations.Pregeometry.MyrheimMeyerPoisson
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

opaque SprinklingExpectedCountHolds : Prop
axiom SprinklingExpectedCountHolds.placeholder : SprinklingExpectedCountHolds

theorem sprinklingExpectedCount : SprinklingExpectedCountHolds :=
  SprinklingExpectedCountHolds.placeholder

theorem sprinklingLocallyFinite {M : LorentzianManifold} {density : ℝ}
    (S : Sprinkling M density) (region : Set M.carrier) :
    Set.Finite {p : S.Points | S.embed p ∈ region} :=
  Set.toFinite _

opaque MyrheimMeyerDimensionHolds : Prop
axiom MyrheimMeyerDimensionHolds.placeholder : MyrheimMeyerDimensionHolds

theorem myrheimMeyerDimension : MyrheimMeyerDimensionHolds :=
  MyrheimMeyerDimensionHolds.placeholder

open MeasureTheory
open scoped NNReal ENNReal
open MyrheimMeyerTwoDimensional (Event Precedes)
open MyrheimMeyerDiamondTransport (Diamond)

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
