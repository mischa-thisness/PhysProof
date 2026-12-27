import PhysProof.Physics.QFT.LCQFTFreeScalar.ConformalCurvatureNaturality
import PhysProof.Physics.QFT.LCQFTFreeScalar.ConformalFunctor
import PhysProof.Physics.QFT.LCQFTFreeScalar.PotentialWave
import PhysProof.Physics.QFT.LCQFTFreeScalar.RegionPotentialGreen

/-! Free scalar field with any mass and curvature coupling, `(-□_g + m² + ξR)φ = 0`, as a locally covariant theory on conformally flat 1+1D regions and their isometric embeddings. No other spacetimes, no interactions. -/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff
open scoped PhysProof.LCQFT.FreeScalar.GreenHyperbolicSystem
open scoped PhysProof.LCQFT.FreeScalar.GreenHyperbolicMorphism

namespace PhysProof.LCQFT.FreeScalar.Minkowski2

set_option genSizeOfSpec false in
set_option genInjectivity false in
structure NaturalPotential where
  val : ConformalRegion → ℝ × ℝ → ℝ
  smooth : ∀ A : ConformalRegion, ContDiffOn ℝ ∞ (val A) A.region.carrier
  natural : ∀ {A B : ConformalRegion} (ψ : ConformalIsoMorphism A B) {x : ℝ × ℝ},
    x ∈ A.region.carrier → val B (ψ.map x) = val A x

theorem ConformalRegion.contDiffOn_scalarCurvature (A : ConformalRegion) :
    ContDiffOn ℝ ∞ A.scalarCurvature A.region.carrier := by
  have hlog : ContDiffOn ℝ ∞ (fun q => Real.log (A.factor q)) A.region.carrier :=
    A.factor_smooth.log fun p hp => (A.factor_pos p hp).ne'
  refine ((A.factor_smooth.inv fun p hp => (A.factor_pos p hp).ne').mul
    (contDiffOn_box2 A.region.isOpen hlog)).congr fun p hp => ?_
  exact A.scalarCurvature_eq_box hp

def massCurvaturePotential (m ξ : ℝ) : NaturalPotential where
  val A p := m ^ 2 + ξ * A.scalarCurvature p
  smooth A := contDiffOn_const.add (contDiffOn_const.mul A.contDiffOn_scalarCurvature)
  natural {_ _} ψ {_} hx := by rw [ψ.scalarCurvature_map hx]

section System

variable (q : NaturalPotential) (A : ConformalRegion)

theorem NaturalPotential.contDiffOn_factor_mul :
    ContDiffOn ℝ ∞ (fun p => A.factor p * q.val A p) A.region.carrier :=
  A.factor_smooth.mul (q.smooth A)

def NaturalPotential.flatSystem : GreenHyperbolicSystem A.region.toGlobHypSpacetime :=
  regionPotentialGreenSystem A.region (fun p => A.factor p * q.val A p)
    (q.contDiffOn_factor_mul A) potentialSolvableRet potentialSolvableAdv

theorem NaturalPotential.flatSystem_pair_mul
    (f : (q.flatSystem A).TestFn) (u : (q.flatSystem A).SmoothFn) :
    (q.flatSystem A).pair ((q.flatSystem A).mulTestSmooth f A.factorFn) u =
      (q.flatSystem A).pair f ((q.flatSystem A).mulSmooth A.factorFn u) :=
  regionGreen_pair_mul A.region A.factorFn f u

def NaturalPotential.toGreenSystem : GreenHyperbolicSystem A.region.toGlobHypSpacetime :=
  (q.flatSystem A).conformalRescale A.factorFn A.factorInvFn A.factor_mul_inv
    (q.flatSystem_pair_mul A)

theorem NaturalPotential.toGreenSystem_P_apply (u : regionSmoothSubmodule A.region)
    (x : A.region.carrier) :
    (q.toGreenSystem A).eval ((q.toGreenSystem A).P u) x =
      A.box (extendZero A.region u.val) x.val + q.val A x.val * u.val x := by
  have h0 := (A.factor_pos x.val x.property).ne'
  change (A.factor x.val)⁻¹ * (box2 (extendZero A.region u.val) x.val +
      A.factor x.val * q.val A x.val * u.val x) =
    (A.factor x.val)⁻¹ * box2 (extendZero A.region u.val) x.val + q.val A x.val * u.val x
  field_simp

theorem NaturalPotential.toGreenSystem_pair_apply (f : regionTestSubmodule A.region)
    (u : regionSmoothSubmodule A.region) :
    (q.toGreenSystem A).pair f u =
      ∫ p : ℝ × ℝ, f.val p * A.factor p * extendZero A.region u.val p :=
  A.toGreenSystem_pair_apply f u

theorem NaturalPotential.toGreenSystem_hasAllSmooth : HasAllSmooth (q.toGreenSystem A) :=
  fun φ hφ => ⟨(⟨φ, hφ⟩ : regionSmoothSubmodule A.region), rfl⟩

abbrev NaturalPotential.weylCStar : Type := (q.toGreenSystem A).weylCStar

end System

def ConformalIsoMorphism.toPotentialMorphism {A B : ConformalRegion}
    (q : NaturalPotential) (ψ : ConformalIsoMorphism A B) :
    GreenHyperbolicMorphism (q.toGreenSystem A) (q.toGreenSystem B) where
  loc := ψ.toLocMorphism
  pushTest :=
    { toFun := fun f => ψ.pushTest f
      map_add' := fun f g => ψ.pushTest.map_add f g
      map_smul' := fun c f => ψ.pushTest.map_smul c f }
  pullSmooth :=
    { toFun := fun u => ψ.pullSmooth u
      map_add' := fun u v => ψ.pullSmooth.map_add u v
      map_smul' := fun c u => ψ.pullSmooth.map_smul c u }
  eval_pullSmooth _ _ := rfl
  eval_pushTest_map f x := ψ.pushTest_map f x.property
  eval_pushTest_notMem f {y} hy :=
    ψ.pushTest_notMem f fun ⟨x, hx, hxy⟩ => hy ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  tsupport_pushTest f := ψ.tsupport_pushTest_restrict f
  pull_P u := by
    apply Subtype.ext
    funext x
    refine (q.toGreenSystem_P_apply A (ψ.pullSmooth u) x).trans
      (Eq.trans ?_ (q.toGreenSystem_P_apply B u ⟨ψ.map x.val, ψ.mapsTo x.property⟩).symm)
    rw [ψ.box_pullSmooth u x.property, q.natural ψ x.property]
    rfl
  pair_push f u := by
    refine (q.toGreenSystem_pair_apply B (ψ.pushTest f) u).trans
      (Eq.trans ?_ (q.toGreenSystem_pair_apply A f (ψ.pullSmooth u)).symm)
    have h := ψ.integral_pushTest f u
    simp only [mul_comm (B.factor _), mul_comm (A.factor _)] at h
    exact h

section Functor

variable (q : NaturalPotential) {A B C : ConformalRegion}

def potentialPush (ψ : ConformalIsoMorphism A B) : q.weylCStar A →⋆ₐ[ℂ] q.weylCStar B :=
  (ψ.toPotentialMorphism q).pushWeylCStar

theorem potentialPush_isometry (ψ : ConformalIsoMorphism A B) : Isometry (potentialPush q ψ) :=
  (ψ.toPotentialMorphism q).pushWeylCStar_isometry

theorem potentialPush_injective (ψ : ConformalIsoMorphism A B) :
    Function.Injective (potentialPush q ψ) :=
  (ψ.toPotentialMorphism q).pushWeylCStar_injective

theorem potential_toSympHom_id (A : ConformalRegion) :
    ((ConformalIsoMorphism.id A).toPotentialMorphism q).toSympHom =
      SympHom.id (q.toGreenSystem A).symplecticSpace.toPresymplecticSpace := by
  ext x
  induction x using Submodule.Quotient.induction_on with
  | _ f => exact congrArg (q.toGreenSystem A).phaseMk (ConformalIsoMorphism.pushTest_id f)

theorem potential_toSympHom_comp (ψ₂ : ConformalIsoMorphism B C)
    (ψ₁ : ConformalIsoMorphism A B) :
    ((ψ₂.comp ψ₁).toPotentialMorphism q).toSympHom =
      (ψ₂.toPotentialMorphism q).toSympHom.comp (ψ₁.toPotentialMorphism q).toSympHom := by
  ext x
  induction x using Submodule.Quotient.induction_on with
  | _ f => exact congrArg (q.toGreenSystem C).phaseMk (ψ₂.pushTest_comp ψ₁ f)

theorem potentialPush_id (A : ConformalRegion) (a : q.weylCStar A) :
    potentialPush q (ConformalIsoMorphism.id A) a = a := by
  have h : ∀ (T : SympHom (q.toGreenSystem A).symplecticSpace.toPresymplecticSpace
      (q.toGreenSystem A).symplecticSpace.toPresymplecticSpace)
      (hT : Function.Injective T.toLinearMap),
      T = SympHom.id _ → WeylCStar.map T hT a = a := by
    rintro _ _ rfl
    exact WeylCStar.map_id _ a
  exact h _ _ (potential_toSympHom_id q A)

theorem potentialPush_comp (ψ₂ : ConformalIsoMorphism B C) (ψ₁ : ConformalIsoMorphism A B)
    (a : q.weylCStar A) :
    potentialPush q (ψ₂.comp ψ₁) a = potentialPush q ψ₂ (potentialPush q ψ₁ a) := by
  have h : ∀ (T : SympHom (q.toGreenSystem A).symplecticSpace.toPresymplecticSpace
      (q.toGreenSystem C).symplecticSpace.toPresymplecticSpace)
      (hT : Function.Injective T.toLinearMap),
      T = (ψ₂.toPotentialMorphism q).toSympHom.comp (ψ₁.toPotentialMorphism q).toSympHom →
      WeylCStar.map T hT a = potentialPush q ψ₂ (potentialPush q ψ₁ a) := by
    rintro _ _ rfl
    exact WeylCStar.map_comp (ψ₂.toPotentialMorphism q).toSympHom
      (ψ₂.toPotentialMorphism q).toSympHom_injective (ψ₁.toPotentialMorphism q).toSympHom
      (ψ₁.toPotentialMorphism q).toSympHom_injective a
  exact h _ _ (potential_toSympHom_comp q ψ₂ ψ₁)

theorem potential_einsteinCausality {A₁ A₂ B : ConformalRegion}
    (ψ₁ : ConformalIsoMorphism A₁ B) (ψ₂ : ConformalIsoMorphism A₂ B)
    (hsep : SpacelikeSeparated A₁.region.toGlobHypSpacetime A₂.region.toGlobHypSpacetime
      B.region.toGlobHypSpacetime ψ₁.toLocMorphism ψ₂.toLocMorphism)
    (a₁ : q.weylCStar A₁) (a₂ : q.weylCStar A₂) :
    Commute (potentialPush q ψ₁ a₁) (potentialPush q ψ₂ a₂) :=
  GreenHyperbolicMorphism.einsteinCausality (ψ₁.toPotentialMorphism q)
    (ψ₂.toPotentialMorphism q) hsep a₁ a₂

theorem potential_timeSlice (ψ : ConformalIsoMorphism A B)
    (hCauchy : IsCauchyMorphism A.region.toGlobHypSpacetime B.region.toGlobHypSpacetime
      ψ.toLocMorphism) :
    Function.Surjective (potentialPush q ψ) :=
  regionSystem_timeSlice (q.toGreenSystem_hasAllSmooth B) (ψ.toPotentialMorphism q) hCauchy

end Functor

theorem kleinGordon_P_apply (m ξ : ℝ) (A : ConformalRegion)
    (u : regionSmoothSubmodule A.region) (x : A.region.carrier) :
    ((massCurvaturePotential m ξ).toGreenSystem A).eval
        (((massCurvaturePotential m ξ).toGreenSystem A).P u) x =
      A.box (extendZero A.region u.val) x.val +
        (m ^ 2 + ξ * A.scalarCurvature x.val) * u.val x :=
  (massCurvaturePotential m ξ).toGreenSystem_P_apply A u x

theorem kleinGordon_deSitterPatch_P_apply (m ξ : ℝ)
    (u : regionSmoothSubmodule deSitterPatch.region) (x : deSitterPatch.region.carrier) :
    ((massCurvaturePotential m ξ).toGreenSystem deSitterPatch).eval
        (((massCurvaturePotential m ξ).toGreenSystem deSitterPatch).P u) x =
      x.val.1 ^ 2 * box2 (extendZero deSitterPatch.region u.val) x.val +
        (m ^ 2 + 2 * ξ) * u.val x := by
  rw [kleinGordon_P_apply, deSitterPatch_scalarCurvature x.property, mul_comm ξ 2]
  change ((x.val.1 ^ 2)⁻¹)⁻¹ * box2 (extendZero deSitterPatch.region u.val) x.val +
    (m ^ 2 + 2 * ξ) * u.val x = _
  rw [inv_inv]

end PhysProof.LCQFT.FreeScalar.Minkowski2

assert_no_sorry PhysProof.LCQFT.FreeScalar.Minkowski2.potentialPush_comp
assert_no_sorry PhysProof.LCQFT.FreeScalar.Minkowski2.potential_timeSlice
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.NaturalPotential.toGreenSystem
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.potentialPush_isometry
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.potentialPush_id
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.potentialPush_comp
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.potential_einsteinCausality
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.potential_timeSlice
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.kleinGordon_deSitterPatch_P_apply
