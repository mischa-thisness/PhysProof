import PhysProof.Physics.QFT.LCQFTFreeScalar.ConformalRegion

/-! Massless scalar field on conformally flat 1+1D regions. The construction rescales the flat field and works because the massless field is conformally invariant in 1+1D. No mass term, other dimension or other metric is covered. -/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace PhysProof.LCQFT.FreeScalar

universe u

open scoped GreenHyperbolicSystem

namespace GreenHyperbolicSystem

variable {M : GlobHypSpacetime.{u}} (G : GreenHyperbolicSystem M)

theorem eval_mulTestSmooth (f : G.TestFn) (w : G.SmoothFn) (x : M.carrier) :
    G.eval (G.toSmooth (G.mulTestSmooth f w)) x = G.eval (G.toSmooth f) x * G.eval w x := by
  rw [G.toSmooth_mulTestSmooth, G.eval_mulSmooth]

theorem test_ext {f g : G.TestFn}
    (h : ∀ x, G.eval (G.toSmooth f) x = G.eval (G.toSmooth g) x) : f = g :=
  G.toSmooth_injective (G.eval_injective (funext h))

def mulTestLinear (w : G.SmoothFn) : G.TestFn →ₗ[ℝ] G.TestFn where
  toFun f := G.mulTestSmooth f w
  map_add' f g := by
    apply G.toSmooth_injective
    rw [G.toSmooth_mulTestSmooth, map_add, map_add, map_add, G.toSmooth_mulTestSmooth,
      G.toSmooth_mulTestSmooth, LinearMap.add_apply]
  map_smul' c f := by
    apply G.toSmooth_injective
    rw [G.toSmooth_mulTestSmooth, map_smul, map_smul, map_smul, G.toSmooth_mulTestSmooth,
      LinearMap.smul_apply, RingHom.id_apply]

theorem mulTestLinear_apply (w : G.SmoothFn) (f : G.TestFn) :
    G.mulTestLinear w f = G.mulTestSmooth f w := rfl

theorem tsupport_mulTestSmooth_subset (f : G.TestFn) (w : G.SmoothFn) :
    tsupport (G.eval (G.toSmooth (G.mulTestSmooth f w))) ⊆
      tsupport (G.eval (G.toSmooth f)) := by
  refine closure_mono fun x hx => ?_
  rw [Function.mem_support, G.eval_mulTestSmooth] at hx
  exact left_ne_zero_of_mul hx

theorem mulTest_cancel {w winv : G.SmoothFn} (hinv : ∀ x, G.eval w x * G.eval winv x = 1)
    (f : G.TestFn) : G.mulTestSmooth (G.mulTestSmooth f winv) w = f := by
  apply G.test_ext
  intro x
  rw [G.eval_mulTestSmooth, G.eval_mulTestSmooth, mul_assoc, mul_comm (G.eval winv x), hinv,
    mul_one]

theorem mulSmooth_cancel {w winv : G.SmoothFn} (hinv : ∀ x, G.eval w x * G.eval winv x = 1)
    (v : G.SmoothFn) : G.mulSmooth w (G.mulSmooth winv v) = v := by
  apply G.eval_injective
  ext x
  rw [G.eval_mulSmooth, G.eval_mulSmooth, ← mul_assoc, hinv, one_mul]

theorem mulSmooth_mulTest_cancel {w winv : G.SmoothFn}
    (hinv : ∀ x, G.eval w x * G.eval winv x = 1) (f : G.TestFn) :
    G.mulSmooth winv (G.toSmooth (G.mulTestSmooth f w)) = G.toSmooth f := by
  apply G.eval_injective
  ext x
  rw [G.eval_mulSmooth, G.eval_mulTestSmooth, mul_comm, mul_assoc, hinv, mul_one]

theorem conformalRescale_pair_aux {w winv : G.SmoothFn}
    (hinv : ∀ x, G.eval w x * G.eval winv x = 1)
    (hpair : ∀ (f : G.TestFn) (u : G.SmoothFn),
      G.pair (G.mulTestSmooth f w) u = G.pair f (G.mulSmooth w u))
    (f h : G.TestFn) (u : G.SmoothFn)
    (hh : G.toSmooth h = G.mulSmooth winv (G.P (G.toSmooth f))) :
    G.pair (G.mulTestSmooth f w) (G.mulSmooth winv (G.P u)) =
      G.pair (G.mulTestSmooth h w) u := by
  have hP : G.mulTestSmooth h w = G.PTest f := by
    apply G.test_ext
    intro x
    rw [G.eval_mulTestSmooth, hh, G.eval_mulSmooth, G.toSmooth_PTest, mul_comm, ← mul_assoc,
      hinv, one_mul]
  rw [hpair, G.mulSmooth_cancel hinv, hP, G.pair_PTest]

theorem conformalRescale_hasCompactSupport (winv : G.SmoothFn) (f : G.TestFn) :
    HasCompactSupport
      (G.eval (((G.mulSmooth winv).comp G.P) (G.toSmooth f))) := by
  refine IsCompact.of_isClosed_subset (G.hasCompactSupport_P f) isClosed_closure
    (closure_mono fun x hx => ?_)
  rw [LinearMap.comp_apply, Function.mem_support, G.eval_mulSmooth] at hx
  exact right_ne_zero_of_mul hx

def conformalRescale (w winv : G.SmoothFn)
    (hinv : ∀ x, G.eval w x * G.eval winv x = 1)
    (hpair : ∀ (f : G.TestFn) (u : G.SmoothFn),
      G.pair (G.mulTestSmooth f w) u = G.pair f (G.mulSmooth w u)) :
    GreenHyperbolicSystem M where
  isClosed_causalFuture := G.isClosed_causalFuture
  isClosed_causalPast := G.isClosed_causalPast
  isCompact_causalInter := G.isCompact_causalInter
  SmoothFn := G.SmoothFn
  smoothAdd := G.smoothAdd
  smoothMod := G.smoothMod
  eval := G.eval
  eval_injective := G.eval_injective
  mulSmooth := G.mulSmooth
  eval_mulSmooth := G.eval_mulSmooth
  TestFn := G.TestFn
  testAdd := G.testAdd
  testMod := G.testMod
  toSmooth := G.toSmooth
  toSmooth_injective := G.toSmooth_injective
  hasCompactSupport := G.hasCompactSupport
  ofCompactSupport := G.ofCompactSupport
  exists_cutoff := G.exists_cutoff
  P := (G.mulSmooth winv).comp G.P
  P_local {u v U} hU huv x hx := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, G.eval_mulSmooth, G.eval_mulSmooth,
      G.P_local hU huv x hx]
  E_ret := G.E_ret.comp (G.mulTestLinear w)
  E_adv := G.E_adv.comp (G.mulTestLinear w)
  P_E_ret f := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, G.P_E_ret, G.mulTestLinear_apply,
      G.mulSmooth_mulTest_cancel hinv]
  P_E_adv f := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, G.P_E_adv, G.mulTestLinear_apply,
      G.mulSmooth_mulTest_cancel hinv]
  tsupport_E_ret f :=
    (G.tsupport_E_ret (G.mulTestSmooth f w)).trans
      (causalFuture_mono M (G.tsupport_mulTestSmooth_subset f w))
  tsupport_E_adv f :=
    (G.tsupport_E_adv (G.mulTestSmooth f w)).trans
      (causalPast_mono M (G.tsupport_mulTestSmooth_subset f w))
  pair := G.pair.comp (G.mulTestLinear w)
  pair_local f u h := by
    refine G.pair_local (G.mulTestSmooth f w) u fun x => ?_
    rcases h x with h0 | h0
    · left
      rw [G.eval_mulTestSmooth, h0, zero_mul]
    · exact Or.inr h0
  pair_faithful u hu := by
    apply G.pair_faithful
    intro f
    have h := hu (G.mulTestSmooth f winv)
    rw [LinearMap.comp_apply, G.mulTestLinear_apply, G.mulTest_cancel hinv] at h
    exact h
  pair_symm f g := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, G.mulTestLinear_apply,
      G.mulTestLinear_apply, hpair, ← G.pair_symm f (G.mulTestSmooth g w)]
    congr 1
    apply G.eval_injective
    ext x
    rw [G.eval_mulSmooth, G.eval_mulTestSmooth, mul_comm]
  pair_P_symm f u :=
    G.conformalRescale_pair_aux hinv hpair f _ u
      (G.ofCompactSupport _ (G.conformalRescale_hasCompactSupport winv f)).choose_spec

section Equivalence

variable (w winv : G.SmoothFn) (hinv : ∀ x, G.eval w x * G.eval winv x = 1)
  (hpair : ∀ (f : G.TestFn) (u : G.SmoothFn),
    G.pair (G.mulTestSmooth f w) u = G.pair f (G.mulSmooth w u))

theorem conformalRescale_mulTest_PTest (f : G.TestFn) :
    G.mulTestSmooth ((G.conformalRescale w winv hinv hpair).PTest f) w = G.PTest f := by
  apply G.test_ext
  intro x
  have h : G.toSmooth ((G.conformalRescale w winv hinv hpair).PTest f) =
      G.mulSmooth winv (G.P (G.toSmooth f)) :=
    (G.conformalRescale w winv hinv hpair).toSmooth_PTest f
  rw [G.eval_mulTestSmooth, h, G.eval_mulSmooth, G.toSmooth_PTest, mul_comm, ← mul_assoc, hinv,
    one_mul]

def conformalRescaleSympHom :
    SympHom (G.conformalRescale w winv hinv hpair).symplecticSpace.toPresymplecticSpace
      G.symplecticSpace.toPresymplecticSpace where
  toLinearMap :=
    Submodule.liftQ (LinearMap.range (G.conformalRescale w winv hinv hpair).PTest)
      (G.phaseMk.comp (G.mulTestLinear w)) (by
        rintro _ ⟨φ, rfl⟩
        refine LinearMap.mem_ker.2 ?_
        change G.phaseMk
          (G.mulTestSmooth ((G.conformalRescale w winv hinv hpair).PTest φ) w) = 0
        rw [G.conformalRescale_mulTest_PTest, GreenHyperbolicSystem.phaseMk,
          Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact ⟨φ, rfl⟩)
  map_form x y := by
    induction x using Submodule.Quotient.induction_on with
    | _ f =>
      induction y using Submodule.Quotient.induction_on with
      | _ h => rfl

theorem conformalRescaleSympHom_surjective :
    Function.Surjective (G.conformalRescaleSympHom w winv hinv hpair).toLinearMap := by
  intro y
  induction y using Submodule.Quotient.induction_on with
  | _ f =>
    refine ⟨(G.conformalRescale w winv hinv hpair).phaseMk (G.mulTestSmooth f winv), ?_⟩
    change G.phaseMk (G.mulTestSmooth (G.mulTestSmooth f winv) w) = G.phaseMk f
    rw [G.mulTest_cancel hinv]

def conformalRescaleSympEquiv :
    SympEquiv (G.conformalRescale w winv hinv hpair).symplecticSpace.toPresymplecticSpace
      G.symplecticSpace.toPresymplecticSpace :=
  SympEquiv.ofSurjective (G.conformalRescaleSympHom w winv hinv hpair)
    (G.conformalRescaleSympHom_surjective w winv hinv hpair)

def conformalRescaleWeylEquiv :
    (G.conformalRescale w winv hinv hpair).weylCStar ≃⋆ₐ[ℂ] G.weylCStar :=
  WeylCStar.equiv (G.conformalRescaleSympEquiv w winv hinv hpair)

end Equivalence

end GreenHyperbolicSystem

namespace Minkowski2

theorem regionGreen_P_apply (U : Minkowski2Region) (u : regionSmoothSubmodule U)
    (x : U.carrier) :
    (regionGreenSystem U).eval ((regionGreenSystem U).P u) x =
      box2 (extendZero U u.val) x.val := rfl

theorem regionGreen_pair_apply (U : Minkowski2Region) (f : regionTestSubmodule U)
    (u : regionSmoothSubmodule U) :
    (regionGreenSystem U).pair f u = ∫ p : ℝ × ℝ, f.val p * extendZero U u.val p := rfl

theorem regionGreen_mulTest_val (U : Minkowski2Region) (f : regionTestSubmodule U)
    (w : regionSmoothSubmodule U) (p : ℝ × ℝ) :
    (show regionTestSubmodule U from (regionGreenSystem U).mulTestSmooth f w).val p =
      f.val p * extendZero U w.val p := by
  by_cases hp : p ∈ U.carrier
  · rw [extendZero_val U w.val ⟨p, hp⟩]
    exact (regionGreenSystem U).eval_mulTestSmooth f w ⟨p, hp⟩
  · rw [extendZero_notMem U w.val hp, mul_zero]
    exact image_eq_zero_of_notMem_tsupport fun h => hp (test_tsupport _ h)

theorem regionGreen_pair_mul (U : Minkowski2Region) (w : regionSmoothSubmodule U)
    (f : regionTestSubmodule U) (u : regionSmoothSubmodule U) :
    (regionGreenSystem U).pair ((regionGreenSystem U).mulTestSmooth f w) u =
      (regionGreenSystem U).pair f ((regionGreenSystem U).mulSmooth w u) := by
  change ∫ p : ℝ × ℝ,
      (show regionTestSubmodule U from (regionGreenSystem U).mulTestSmooth f w).val p *
        extendZero U u.val p =
    ∫ p : ℝ × ℝ, f.val p * extendZero U (w.val * u.val) p
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  rw [regionGreen_mulTest_val, extendZero_mul, Pi.mul_apply, mul_assoc]

def ConformalRegion.factorFn (A : ConformalRegion) : regionSmoothSubmodule A.region :=
  ⟨fun x => A.factor x.val, by
    change ContDiffOn ℝ ∞ (extendZero A.region fun x => A.factor x.val) A.region.carrier
    exact A.factor_smooth.congr fun p hp =>
      extendZero_val A.region (fun x => A.factor x.val) ⟨p, hp⟩⟩

def ConformalRegion.factorInvFn (A : ConformalRegion) : regionSmoothSubmodule A.region :=
  ⟨fun x => (A.factor x.val)⁻¹, by
    change ContDiffOn ℝ ∞ (extendZero A.region fun x => (A.factor x.val)⁻¹) A.region.carrier
    exact (A.factor_smooth.inv fun p hp => (A.factor_pos p hp).ne').congr fun p hp =>
      extendZero_val A.region (fun x => (A.factor x.val)⁻¹) ⟨p, hp⟩⟩

theorem ConformalRegion.factor_mul_inv (A : ConformalRegion) (x : A.region.carrier) :
    (regionGreenSystem A.region).eval A.factorFn x *
      (regionGreenSystem A.region).eval A.factorInvFn x = 1 :=
  mul_inv_cancel₀ (A.factor_pos x.val x.property).ne'

def ConformalRegion.toGreenSystem (A : ConformalRegion) :
    GreenHyperbolicSystem A.region.toGlobHypSpacetime :=
  (regionGreenSystem A.region).conformalRescale A.factorFn A.factorInvFn A.factor_mul_inv
    (regionGreen_pair_mul A.region A.factorFn)

theorem ConformalRegion.toGreenSystem_P_apply (A : ConformalRegion)
    (u : regionSmoothSubmodule A.region) (x : A.region.carrier) :
    A.toGreenSystem.eval (A.toGreenSystem.P u) x = A.box (extendZero A.region u.val) x.val :=
  rfl

theorem ConformalRegion.toGreenSystem_pair_apply (A : ConformalRegion)
    (f : regionTestSubmodule A.region) (u : regionSmoothSubmodule A.region) :
    A.toGreenSystem.pair f u =
      ∫ p : ℝ × ℝ, f.val p * A.factor p * extendZero A.region u.val p := by
  change ∫ p : ℝ × ℝ,
      (show regionTestSubmodule A.region from
        (regionGreenSystem A.region).mulTestSmooth f A.factorFn).val p *
          extendZero A.region u.val p = _
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  rw [regionGreen_mulTest_val]
  by_cases hp : p ∈ A.region.carrier
  · rw [extendZero_val A.region A.factorFn.val ⟨p, hp⟩]
    rfl
  · rw [extendZero_notMem A.region _ hp, extendZero_notMem A.region _ hp, mul_zero, mul_zero]

abbrev ConformalRegion.masslessSymp (A : ConformalRegion) : SymplecticSpace.{0} :=
  A.toGreenSystem.symplecticSpace

abbrev ConformalRegion.masslessWeylCStar (A : ConformalRegion) : Type :=
  A.toGreenSystem.weylCStar

def ConformalRegion.masslessWeylEquivFlat (A : ConformalRegion) :
    A.masslessWeylCStar ≃⋆ₐ[ℂ] freeScalarWeylCStar A.region :=
  (regionGreenSystem A.region).conformalRescaleWeylEquiv A.factorFn A.factorInvFn
    A.factor_mul_inv (regionGreen_pair_mul A.region A.factorFn)

theorem ConformalRegion.massless_noncommutative_of_nonempty (A : ConformalRegion)
    (hne : A.region.carrier.Nonempty) :
    ∃ a b : A.masslessWeylCStar, ¬ Commute a b := by
  obtain ⟨a, b, hab⟩ := freeScalar_noncommutative_of_nonempty A.region hne
  refine ⟨A.masslessWeylEquivFlat.symm a, A.masslessWeylEquivFlat.symm b, fun h => hab ?_⟩
  have h2 := h.map A.masslessWeylEquivFlat
  rwa [StarAlgEquiv.apply_symm_apply, StarAlgEquiv.apply_symm_apply] at h2

end Minkowski2

end PhysProof.LCQFT.FreeScalar

assert_pure_kernel PhysProof.LCQFT.FreeScalar.GreenHyperbolicSystem.conformalRescale
assert_pure_kernel PhysProof.LCQFT.FreeScalar.GreenHyperbolicSystem.conformalRescaleWeylEquiv
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.ConformalRegion.toGreenSystem
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.ConformalRegion.toGreenSystem_pair_apply
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.ConformalRegion.massless_noncommutative_of_nonempty
