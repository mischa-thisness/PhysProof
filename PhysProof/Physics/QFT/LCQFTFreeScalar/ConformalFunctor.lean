import PhysProof.Physics.QFT.LCQFTFreeScalar.ConformalMorphism
import PhysProof.Physics.QFT.LCQFTFreeScalar.ConformalRescaling
import PhysProof.Physics.QFT.LCQFTFreeScalar.RegionTimeSlice

/-! Massless scalar field as a locally covariant theory on conformally flat 1+1D regions and their isometric embeddings: functor, Einstein causality, time slice. No mass, no other dimension, no metric outside this class. -/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff
open scoped PhysProof.LCQFT.FreeScalar.GreenHyperbolicSystem
open scoped PhysProof.LCQFT.FreeScalar.GreenHyperbolicMorphism

namespace PhysProof.LCQFT.FreeScalar.Minkowski2

namespace ConformalIsoMorphism

variable {A B C : ConformalRegion}

def toGreenMorphism (ψ : ConformalIsoMorphism A B) :
    GreenHyperbolicMorphism A.toGreenSystem B.toGreenSystem where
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
    exact ψ.box_pullSmooth u x.property
  pair_push f u := by
    refine (B.toGreenSystem_pair_apply (ψ.pushTest f) u).trans
      (Eq.trans ?_ (A.toGreenSystem_pair_apply f (ψ.pullSmooth u)).symm)
    have h := ψ.integral_pushTest f u
    simp only [mul_comm (B.factor _), mul_comm (A.factor _)] at h
    exact h

end ConformalIsoMorphism

section Functor

variable {A B C : ConformalRegion}

def conformalPush (ψ : ConformalIsoMorphism A B) :
    A.masslessWeylCStar →⋆ₐ[ℂ] B.masslessWeylCStar :=
  ψ.toGreenMorphism.pushWeylCStar

theorem conformalPush_isometry (ψ : ConformalIsoMorphism A B) : Isometry (conformalPush ψ) :=
  ψ.toGreenMorphism.pushWeylCStar_isometry

theorem conformalPush_injective (ψ : ConformalIsoMorphism A B) :
    Function.Injective (conformalPush ψ) :=
  ψ.toGreenMorphism.pushWeylCStar_injective

theorem conformal_toSympHom_id (A : ConformalRegion) :
    (ConformalIsoMorphism.id A).toGreenMorphism.toSympHom =
      SympHom.id A.masslessSymp.toPresymplecticSpace := by
  ext x
  induction x using Submodule.Quotient.induction_on with
  | _ f => exact congrArg A.toGreenSystem.phaseMk (ConformalIsoMorphism.pushTest_id f)

theorem conformal_toSympHom_comp (ψ₂ : ConformalIsoMorphism B C)
    (ψ₁ : ConformalIsoMorphism A B) :
    (ψ₂.comp ψ₁).toGreenMorphism.toSympHom =
      ψ₂.toGreenMorphism.toSympHom.comp ψ₁.toGreenMorphism.toSympHom := by
  ext x
  induction x using Submodule.Quotient.induction_on with
  | _ f => exact congrArg C.toGreenSystem.phaseMk (ψ₂.pushTest_comp ψ₁ f)

theorem conformalPush_id (A : ConformalRegion) (a : A.masslessWeylCStar) :
    conformalPush (ConformalIsoMorphism.id A) a = a := by
  have h : ∀ (T : SympHom A.masslessSymp.toPresymplecticSpace
      A.masslessSymp.toPresymplecticSpace) (hT : Function.Injective T.toLinearMap),
      T = SympHom.id _ → WeylCStar.map T hT a = a := by
    rintro _ _ rfl
    exact WeylCStar.map_id _ a
  exact h _ _ (conformal_toSympHom_id A)

theorem conformalPush_comp (ψ₂ : ConformalIsoMorphism B C) (ψ₁ : ConformalIsoMorphism A B)
    (a : A.masslessWeylCStar) :
    conformalPush (ψ₂.comp ψ₁) a = conformalPush ψ₂ (conformalPush ψ₁ a) := by
  have h : ∀ (T : SympHom A.masslessSymp.toPresymplecticSpace
      C.masslessSymp.toPresymplecticSpace) (hT : Function.Injective T.toLinearMap),
      T = ψ₂.toGreenMorphism.toSympHom.comp ψ₁.toGreenMorphism.toSympHom →
      WeylCStar.map T hT a = conformalPush ψ₂ (conformalPush ψ₁ a) := by
    rintro _ _ rfl
    exact WeylCStar.map_comp ψ₂.toGreenMorphism.toSympHom ψ₂.toGreenMorphism.toSympHom_injective
      ψ₁.toGreenMorphism.toSympHom ψ₁.toGreenMorphism.toSympHom_injective a
  exact h _ _ (conformal_toSympHom_comp ψ₂ ψ₁)

theorem conformal_einsteinCausality {A₁ A₂ B : ConformalRegion}
    (ψ₁ : ConformalIsoMorphism A₁ B) (ψ₂ : ConformalIsoMorphism A₂ B)
    (hsep : SpacelikeSeparated A₁.region.toGlobHypSpacetime A₂.region.toGlobHypSpacetime
      B.region.toGlobHypSpacetime ψ₁.toLocMorphism ψ₂.toLocMorphism)
    (a₁ : A₁.masslessWeylCStar) (a₂ : A₂.masslessWeylCStar) :
    Commute (conformalPush ψ₁ a₁) (conformalPush ψ₂ a₂) :=
  GreenHyperbolicMorphism.einsteinCausality ψ₁.toGreenMorphism ψ₂.toGreenMorphism hsep a₁ a₂

theorem toGreenSystem_hasAllSmooth (A : ConformalRegion) : HasAllSmooth A.toGreenSystem :=
  fun φ hφ => ⟨(⟨φ, hφ⟩ : regionSmoothSubmodule A.region), rfl⟩

theorem conformal_timeSlice (ψ : ConformalIsoMorphism A B)
    (hCauchy : IsCauchyMorphism A.region.toGlobHypSpacetime B.region.toGlobHypSpacetime
      ψ.toLocMorphism) :
    Function.Surjective (conformalPush ψ) :=
  regionSystem_timeSlice (toGreenSystem_hasAllSmooth B) ψ.toGreenMorphism hCauchy

def conformalTimeSliceEquiv (ψ : ConformalIsoMorphism A B)
    (hCauchy : IsCauchyMorphism A.region.toGlobHypSpacetime B.region.toGlobHypSpacetime
      ψ.toLocMorphism) :
    A.masslessWeylCStar ≃⋆ₐ[ℂ] B.masslessWeylCStar :=
  StarAlgEquiv.ofBijective (conformalPush ψ)
    ⟨conformalPush_injective ψ, conformal_timeSlice ψ hCauchy⟩

end Functor

end PhysProof.LCQFT.FreeScalar.Minkowski2

assert_no_sorry PhysProof.LCQFT.FreeScalar.Minkowski2.ConformalIsoMorphism.toGreenMorphism
assert_no_sorry PhysProof.LCQFT.FreeScalar.Minkowski2.conformalPush_comp
assert_no_sorry PhysProof.LCQFT.FreeScalar.Minkowski2.conformal_timeSlice
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.ConformalIsoMorphism.toGreenMorphism
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.conformalPush_isometry
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.conformalPush_id
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.conformalPush_comp
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.conformal_einsteinCausality
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.conformal_timeSlice
