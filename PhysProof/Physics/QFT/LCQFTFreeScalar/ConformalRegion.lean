import PhysProof.Physics.QFT.LCQFTFreeScalar.Minkowski2LCQFT

/-! Conformally flat 1+1D regions: an open causally convex subset of the flat plane with the metric `factor · (-dt² + dx²)`, a smooth positive factor on the region. Only this class of curved spacetimes is covered. -/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace PhysProof.LCQFT.FreeScalar.Minkowski2

set_option genSizeOfSpec false in
set_option genInjectivity false in
structure ConformalRegion where
  region : Minkowski2Region
  factor : ℝ × ℝ → ℝ
  factor_smooth : ContDiffOn ℝ ∞ factor region.carrier
  factor_pos : ∀ p ∈ region.carrier, 0 < factor p

def ConformalRegion.metric (A : ConformalRegion) (p v w : ℝ × ℝ) : ℝ :=
  A.factor p * mink2Inner v w

def ConformalRegion.box (A : ConformalRegion) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (A.factor p)⁻¹ * box2 φ p

def ConformalRegion.toGlobHypSpacetime (A : ConformalRegion) : GlobHypSpacetime.{0} :=
  A.region.toGlobHypSpacetime

set_option genSizeOfSpec false in
set_option genInjectivity false in
structure ConformalIsoMorphism (A B : ConformalRegion) where
  map : ℝ × ℝ → ℝ × ℝ
  mapsTo : MapsTo map A.region.carrier B.region.carrier
  contDiffOn : ContDiffOn ℝ ∞ map A.region.carrier
  injOn : InjOn map A.region.carrier
  isometric : ∀ x ∈ A.region.carrier, ∀ v w : ℝ × ℝ,
    B.metric (map x) (fderiv ℝ map x v) (fderiv ℝ map x w) = A.metric x v w
  orientPreserving : ∀ x ∈ A.region.carrier, 0 < (fderiv ℝ map x).det
  timeOrientPreserving : ∀ x ∈ A.region.carrier, 0 < (fderiv ℝ map x (1, 0)).1
  causallyConvex : ∀ x ∈ A.region.carrier, ∀ y ∈ A.region.carrier, ∀ z ∈ B.region.carrier,
    PlanePrecedes (map x) z → PlanePrecedes z (map y) → z ∈ map '' A.region.carrier
  preservesCausalOrder : ∀ x ∈ A.region.carrier, ∀ y ∈ A.region.carrier,
    PlanePrecedes (map x) (map y) ↔ PlanePrecedes x y

def PotentialSolvableRet : Prop :=
  ∀ V f : ℝ × ℝ → ℝ, ContDiff ℝ ∞ V → ContDiff ℝ ∞ f → HasCompactSupport f →
    ∃ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ p, box2 φ p + V p * φ p = f p) ∧
      tsupport φ ⊆ planeCausalFuture (tsupport f)

def PotentialSolvableAdv : Prop :=
  ∀ V f : ℝ × ℝ → ℝ, ContDiff ℝ ∞ V → ContDiff ℝ ∞ f → HasCompactSupport f →
    ∃ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ p, box2 φ p + V p * φ p = f p) ∧
      tsupport φ ⊆ planeCausalPast (tsupport f)

end PhysProof.LCQFT.FreeScalar.Minkowski2
