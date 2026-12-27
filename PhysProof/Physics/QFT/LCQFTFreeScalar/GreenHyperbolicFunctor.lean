import PhysProof.Physics.QFT.Axioms.LCQFT
import PhysProof.Physics.QFT.LCQFTFreeScalar.WeylAlgebra
import Mathlib.Topology.Algebra.Support
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Green-Hyperbolic Functor — Weyl C*-algebras for abstract causal spacetimes with Green operators. -/

noncomputable section

open scoped ContDiff Manifold

namespace PhysProof.LCQFT

universe u v w

section SmoothBridge

@[reducible] def SmoothGlobHypSpacetime.causalOrder {n : ℕ}
    (S : SmoothGlobHypSpacetime.{u} n) : HasCausalOrder S.carrier where
  causallyPrecedes := TauCeti.Manifold.CausalLe S.timeOrientation
  refl := TauCeti.Manifold.CausalLe.refl S.timeOrientation
  trans := fun hxy hyz => hxy.trans hyz

def SmoothGlobHypSpacetime.toGlobHypSpacetime {n : ℕ}
    (S : SmoothGlobHypSpacetime.{u} n) : GlobHypSpacetime.{u} where
  carrier := S.carrier
  dim := n + 1
  topology := S.instTopologicalSpace
  order := S.causalOrder
  isGloballyHyperbolic :=
    @IsGloballyHyperbolicOrder.mk S.carrier S.instTopologicalSpace S.causalOrder
      S.isGloballyHyperbolic.2.1 S.isGloballyHyperbolic.2.2

set_option genSizeOfSpec false in
set_option genInjectivity false in
structure SmoothLocMorphism {n : ℕ} (M N : SmoothGlobHypSpacetime.{u} n) where
  map : M.carrier → N.carrier
  contMDiff : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ map
  isOpenEmbedding : Topology.IsOpenEmbedding map
  isometric : ∀ (x : M.carrier) (v w : TangentSpace (𝓡 (n + 1)) x),
    N.metric (map x)
      (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) map x v)
      (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) map x w) = M.metric x v w
  preservesTimeOrientation : ∀ x : M.carrier,
    TauCeti.Manifold.IsFutureTimelikeVector N.timeOrientation (map x)
      (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) map x (M.timeOrientation x))
  causallyConvex : ∀ (x y : M.carrier) (z : N.carrier),
    TauCeti.Manifold.CausalLe N.timeOrientation (map x) z →
    TauCeti.Manifold.CausalLe N.timeOrientation z (map y) → z ∈ Set.range map
  preservesCausalOrder : ∀ x y : M.carrier,
    TauCeti.Manifold.CausalLe N.timeOrientation (map x) (map y) ↔
      TauCeti.Manifold.CausalLe M.timeOrientation x y

def SmoothLocMorphism.toLocMorphism {n : ℕ} {M N : SmoothGlobHypSpacetime.{u} n}
    (f : SmoothLocMorphism M N) :
    LocMorphism M.toGlobHypSpacetime N.toGlobHypSpacetime where
  map := f.map
  isOpenEmbedding := f.isOpenEmbedding
  causallyConvex := f.causallyConvex
  preservesCausalOrder := f.preservesCausalOrder

def SmoothLocMorphism.id {n : ℕ} (M : SmoothGlobHypSpacetime.{u} n) :
    SmoothLocMorphism M M where
  map := _root_.id
  contMDiff := contMDiff_id
  isOpenEmbedding := Topology.IsOpenEmbedding.id
  isometric x v w := by simp [mfderiv_id]
  preservesTimeOrientation x := by
    simp only [id_eq, mfderiv_id, ContinuousLinearMap.id_apply]
    exact M.timeOrientation.isFutureTimelikeVector_self x
  causallyConvex _ _ z _ _ := ⟨z, rfl⟩
  preservesCausalOrder _ _ := Iff.rfl

def SmoothLocMorphism.comp {n : ℕ} {M N P : SmoothGlobHypSpacetime.{u} n}
    (f : SmoothLocMorphism N P) (g : SmoothLocMorphism M N) :
    SmoothLocMorphism M P where
  map := f.map ∘ g.map
  contMDiff := f.contMDiff.comp g.contMDiff
  isOpenEmbedding := f.isOpenEmbedding.comp g.isOpenEmbedding
  isometric x v w := by
    have hcomp := mfderiv_comp x (f.contMDiff.mdifferentiable (by simp) (g.map x))
      (g.contMDiff.mdifferentiable (by simp) x)
    change P.metric (f.map (g.map x))
      (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (f.map ∘ g.map) x v)
      (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (f.map ∘ g.map) x w) = M.metric x v w
    rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      f.isometric, g.isometric]
  preservesTimeOrientation x := by
    have hcomp := mfderiv_comp x (f.contMDiff.mdifferentiable (by simp) (g.map x))
      (g.contMDiff.mdifferentiable (by simp) x)
    change TauCeti.Manifold.IsFutureTimelikeVector P.timeOrientation (f.map (g.map x))
      (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (f.map ∘ g.map) x (M.timeOrientation x))
    rw [hcomp, ContinuousLinearMap.comp_apply]
    set v : TangentSpace (𝓡 (n + 1)) (g.map x) :=
      mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) g.map x (M.timeOrientation x)
    have hv : TauCeti.Manifold.IsFutureTimelikeVector N.timeOrientation (g.map x) v :=
      g.preservesTimeOrientation x
    have hfτ : TauCeti.Manifold.IsFutureTimelikeVector P.timeOrientation (f.map (g.map x))
        (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) f.map (g.map x) (N.timeOrientation (g.map x))) :=
      f.preservesTimeOrientation (g.map x)
    set w : TangentSpace (𝓡 (n + 1)) (f.map (g.map x)) :=
      mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) f.map (g.map x) v
    set u : TangentSpace (𝓡 (n + 1)) (f.map (g.map x)) :=
      mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) f.map (g.map x) (N.timeOrientation (g.map x))
    have hneg_self : P.metric (f.map (g.map x)) w w < 0 := by
      rw [f.isometric]
      exact hv.1
    have hneg_pair : P.metric (f.map (g.map x)) u w < 0 := by
      rw [f.isometric]
      exact hv.2
    refine ⟨hneg_self, ?_⟩
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hpos
    · have hnn := P.isGloballyHyperbolic.1.nonneg_of_ortho_timelike
        (P.timeOrientation.timelike (f.map (g.map x))) heq.symm
      linarith
    · have hnegw :
          TauCeti.Manifold.IsFutureTimelikeVector P.timeOrientation (f.map (g.map x)) (-w) :=
        ⟨by simpa using hneg_self, by simp only [map_neg]; linarith⟩
      have hbad := P.isGloballyHyperbolic.1.apply_neg_of_isFutureTimelikeVector
        hfτ hnegw.isFutureCausalVector
      simp only [map_neg] at hbad
      linarith
  causallyConvex x y z hxz hzy := by
    obtain ⟨w, rfl⟩ := f.causallyConvex (g.map x) (g.map y) z hxz hzy
    obtain ⟨u, rfl⟩ := g.causallyConvex x y w ((f.preservesCausalOrder _ _).1 hxz)
      ((f.preservesCausalOrder _ _).1 hzy)
    exact ⟨u, rfl⟩
  preservesCausalOrder x y :=
    (f.preservesCausalOrder _ _).trans (g.preservesCausalOrder x y)

def SmoothSpacelikeSeparated {n : ℕ} {M₁ M₂ N : SmoothGlobHypSpacetime.{u} n}
    (f₁ : SmoothLocMorphism M₁ N) (f₂ : SmoothLocMorphism M₂ N) : Prop :=
  SpacelikeSeparated M₁.toGlobHypSpacetime M₂.toGlobHypSpacetime N.toGlobHypSpacetime
    f₁.toLocMorphism f₂.toLocMorphism

def IsSmoothCauchyMorphism {n : ℕ} {M N : SmoothGlobHypSpacetime.{u} n}
    (f : SmoothLocMorphism M N) : Prop :=
  ∃ S ⊆ Set.range f.map, TauCeti.Manifold.IsCauchySurface N.timeOrientation S

set_option genSizeOfSpec false in
set_option genInjectivity false in
structure SmoothLocCovCStarQFT (n : ℕ) where
  algebra : SmoothGlobHypSpacetime.{u} n → Type u
  [cstarInst : ∀ M, CStarAlgebra (algebra M)]
  push : ∀ {M N : SmoothGlobHypSpacetime.{u} n},
    SmoothLocMorphism M N → (algebra M →⋆ₐ[ℂ] algebra N)
  push_id : ∀ (M : SmoothGlobHypSpacetime.{u} n) (a : algebra M),
    push (SmoothLocMorphism.id M) a = a
  push_comp : ∀ {M N P : SmoothGlobHypSpacetime.{u} n}
    (f : SmoothLocMorphism N P) (g : SmoothLocMorphism M N) (a : algebra M),
    push (SmoothLocMorphism.comp f g) a = push f (push g a)
  push_injective : ∀ {M N : SmoothGlobHypSpacetime.{u} n} (f : SmoothLocMorphism M N),
    Function.Injective (push f)
  einsteinCausality : ∀ {M₁ M₂ N : SmoothGlobHypSpacetime.{u} n}
    (f₁ : SmoothLocMorphism M₁ N) (f₂ : SmoothLocMorphism M₂ N),
    SmoothSpacelikeSeparated f₁ f₂ →
    ∀ (a₁ : algebra M₁) (a₂ : algebra M₂), Commute (push f₁ a₁) (push f₂ a₂)
  timeSlice : ∀ {M N : SmoothGlobHypSpacetime.{u} n} (f : SmoothLocMorphism M N),
    IsSmoothCauchyMorphism f → Function.Surjective (push f)

attribute [instance] SmoothLocCovCStarQFT.cstarInst

end SmoothBridge

namespace FreeScalar

open scoped WeylAlg WeylCStar

def causalFuture (M : GlobHypSpacetime.{u}) (K : Set M.carrier) : Set M.carrier :=
  {z | ∃ x ∈ K, causallyPrecedes x z}

def causalPast (M : GlobHypSpacetime.{u}) (K : Set M.carrier) : Set M.carrier :=
  {z | ∃ y ∈ K, causallyPrecedes z y}

theorem subset_causalFuture (M : GlobHypSpacetime.{u}) (K : Set M.carrier) :
    K ⊆ causalFuture M K :=
  fun x hx => ⟨x, hx, HasCausalOrder.refl x⟩

theorem subset_causalPast (M : GlobHypSpacetime.{u}) (K : Set M.carrier) :
    K ⊆ causalPast M K :=
  fun x hx => ⟨x, hx, HasCausalOrder.refl x⟩

theorem causalFuture_mono (M : GlobHypSpacetime.{u}) {K₁ K₂ : Set M.carrier} (h : K₁ ⊆ K₂) :
    causalFuture M K₁ ⊆ causalFuture M K₂ :=
  fun _ ⟨x, hx, hxz⟩ => ⟨x, h hx, hxz⟩

theorem causalPast_mono (M : GlobHypSpacetime.{u}) {K₁ K₂ : Set M.carrier} (h : K₁ ⊆ K₂) :
    causalPast M K₁ ⊆ causalPast M K₂ :=
  fun _ ⟨y, hy, hzy⟩ => ⟨y, h hy, hzy⟩

theorem disjoint_causalFuture_of_spacelike {M : GlobHypSpacetime.{u}}
    {O₁ O₂ : Set M.carrier} (hsep : SpacelikeSeparatedRegions O₁ O₂) :
    Disjoint O₁ (causalFuture M O₂) := by
  rw [Set.disjoint_left]
  rintro x hx ⟨y, hy, hyx⟩
  exact (hsep x hx y hy).2 hyx

theorem disjoint_causalPast_of_spacelike {M : GlobHypSpacetime.{u}}
    {O₁ O₂ : Set M.carrier} (hsep : SpacelikeSeparatedRegions O₁ O₂) :
    Disjoint O₁ (causalPast M O₂) := by
  rw [Set.disjoint_left]
  rintro x hx ⟨y, hy, hxy⟩
  exact (hsep x hx y hy).1 hxy

set_option genSizeOfSpec false in
set_option genInjectivity false in
structure GreenHyperbolicSystem (M : GlobHypSpacetime.{u}) where
  isClosed_causalFuture : ∀ {K : Set M.carrier}, IsCompact K → IsClosed (causalFuture M K)
  isClosed_causalPast : ∀ {K : Set M.carrier}, IsCompact K → IsClosed (causalPast M K)
  isCompact_causalInter : ∀ {K₁ K₂ : Set M.carrier},
    IsCompact K₁ → IsCompact K₂ → IsCompact (causalFuture M K₁ ∩ causalPast M K₂)
  SmoothFn : Type u
  [smoothAdd : AddCommGroup SmoothFn]
  [smoothMod : Module ℝ SmoothFn]
  eval : SmoothFn →ₗ[ℝ] (M.carrier → ℝ)
  eval_injective : Function.Injective eval
  mulSmooth : SmoothFn →ₗ[ℝ] SmoothFn →ₗ[ℝ] SmoothFn
  eval_mulSmooth : ∀ u v x, eval (mulSmooth u v) x = eval u x * eval v x
  TestFn : Type u
  [testAdd : AddCommGroup TestFn]
  [testMod : Module ℝ TestFn]
  toSmooth : TestFn →ₗ[ℝ] SmoothFn
  toSmooth_injective : Function.Injective toSmooth
  hasCompactSupport : ∀ f : TestFn, HasCompactSupport (eval (toSmooth f))
  ofCompactSupport : ∀ u : SmoothFn, HasCompactSupport (eval u) → ∃ f : TestFn, toSmooth f = u
  exists_cutoff : ∀ {K : Set M.carrier}, IsCompact K →
    ∃ (ρ : TestFn) (W : Set M.carrier),
      IsOpen W ∧ K ⊆ W ∧ ∀ x ∈ W, eval (toSmooth ρ) x = 1
  P : SmoothFn →ₗ[ℝ] SmoothFn
  P_local : ∀ {u v : SmoothFn} {U : Set M.carrier},
    IsOpen U → (∀ x ∈ U, eval u x = eval v x) → ∀ x ∈ U, eval (P u) x = eval (P v) x
  E_ret : TestFn →ₗ[ℝ] SmoothFn
  E_adv : TestFn →ₗ[ℝ] SmoothFn
  P_E_ret : ∀ f, P (E_ret f) = toSmooth f
  P_E_adv : ∀ f, P (E_adv f) = toSmooth f
  tsupport_E_ret : ∀ f,
    tsupport (eval (E_ret f)) ⊆ causalFuture M (tsupport (eval (toSmooth f)))
  tsupport_E_adv : ∀ f,
    tsupport (eval (E_adv f)) ⊆ causalPast M (tsupport (eval (toSmooth f)))
  pair : TestFn →ₗ[ℝ] SmoothFn →ₗ[ℝ] ℝ
  pair_local : ∀ f u, (∀ x, eval (toSmooth f) x = 0 ∨ eval u x = 0) → pair f u = 0
  pair_faithful : ∀ u, (∀ f, pair f u = 0) → u = 0
  pair_symm : ∀ f g, pair f (toSmooth g) = pair g (toSmooth f)
  pair_P_symm : ∀ f u, pair f (P u) =
    pair (ofCompactSupport (P (toSmooth f)) (by
      refine IsCompact.of_isClosed_subset (hasCompactSupport f) isClosed_closure ?_
      refine closure_minimal (fun x hx => ?_) isClosed_closure
      by_contra hnot
      have h0 : eval (P (toSmooth f)) x = eval (P 0) x :=
        P_local isClosed_closure.isOpen_compl
          (fun y hy => by
            rw [map_zero, Pi.zero_apply]
            exact image_eq_zero_of_notMem_tsupport hy) x hnot
      rw [map_zero, map_zero, Pi.zero_apply] at h0
      exact hx h0)).choose u

attribute [instance]
  GreenHyperbolicSystem.smoothAdd
  GreenHyperbolicSystem.smoothMod
  GreenHyperbolicSystem.testAdd
  GreenHyperbolicSystem.testMod

namespace GreenHyperbolicSystem

variable {M : GlobHypSpacetime.{u}} (G : GreenHyperbolicSystem M)

theorem tsupport_P_subset (u : G.SmoothFn) :
    tsupport (G.eval (G.P u)) ⊆ tsupport (G.eval u) := by
  refine closure_minimal (fun x hx => ?_) isClosed_closure
  by_contra hnot
  have h0 : G.eval (G.P u) x = G.eval (G.P 0) x :=
    G.P_local isClosed_closure.isOpen_compl
      (fun y hy => by
        rw [map_zero, Pi.zero_apply]
        exact image_eq_zero_of_notMem_tsupport hy) x hnot
  rw [map_zero, map_zero, Pi.zero_apply] at h0
  exact hx h0

theorem hasCompactSupport_P (f : G.TestFn) :
    HasCompactSupport (G.eval (G.P (G.toSmooth f))) :=
  IsCompact.of_isClosed_subset (G.hasCompactSupport f) isClosed_closure
    (G.tsupport_P_subset (G.toSmooth f))

def ofCompact (u : G.SmoothFn) (hu : HasCompactSupport (G.eval u)) : G.TestFn :=
  (G.ofCompactSupport u hu).choose

@[scoped simp] theorem toSmooth_ofCompact (u : G.SmoothFn) (hu : HasCompactSupport (G.eval u)) :
    G.toSmooth (G.ofCompact u hu) = u :=
  (G.ofCompactSupport u hu).choose_spec

theorem hasCompactSupport_mulSmooth_left (f : G.TestFn) (u : G.SmoothFn) :
    HasCompactSupport (G.eval (G.mulSmooth (G.toSmooth f) u)) := by
  refine IsCompact.of_isClosed_subset (G.hasCompactSupport f) isClosed_closure ?_
  refine closure_minimal (fun x hx => ?_) isClosed_closure
  by_contra hnot
  have hf0 : G.eval (G.toSmooth f) x = 0 := image_eq_zero_of_notMem_tsupport hnot
  exact hx (by rw [G.eval_mulSmooth, hf0, zero_mul])

def mulTestSmooth (f : G.TestFn) (u : G.SmoothFn) : G.TestFn :=
  G.ofCompact (G.mulSmooth (G.toSmooth f) u) (G.hasCompactSupport_mulSmooth_left f u)

@[scoped simp] theorem toSmooth_mulTestSmooth (f : G.TestFn) (u : G.SmoothFn) :
    G.toSmooth (G.mulTestSmooth f u) = G.mulSmooth (G.toSmooth f) u :=
  G.toSmooth_ofCompact _ _

def PTest : G.TestFn →ₗ[ℝ] G.TestFn where
  toFun f := G.ofCompact (G.P (G.toSmooth f)) (G.hasCompactSupport_P f)
  map_add' f g := by
    apply G.toSmooth_injective
    simp only [toSmooth_ofCompact, map_add]
  map_smul' c f := by
    apply G.toSmooth_injective
    simp only [toSmooth_ofCompact, map_smul, RingHom.id_apply]

@[scoped simp] theorem toSmooth_PTest (f : G.TestFn) :
    G.toSmooth (G.PTest f) = G.P (G.toSmooth f) :=
  G.toSmooth_ofCompact _ (G.hasCompactSupport_P f)

theorem pair_PTest (f : G.TestFn) (u : G.SmoothFn) :
    G.pair (G.PTest f) u = G.pair f (G.P u) :=
  (G.pair_P_symm f u).symm

theorem pair_eq_of_eq_on_support {f₁ f₂ : G.TestFn} {u : G.SmoothFn}
    (h : ∀ x, G.eval u x ≠ 0 → G.eval (G.toSmooth f₁) x = G.eval (G.toSmooth f₂) x) :
    G.pair f₁ u = G.pair f₂ u := by
  have hsub : G.pair (f₁ - f₂) u = 0 := by
    refine G.pair_local (f₁ - f₂) u fun x => ?_
    by_cases hu : G.eval u x = 0
    · exact Or.inr hu
    · left
      rw [map_sub, map_sub, Pi.sub_apply, sub_eq_zero]
      exact h x hu
  rw [map_sub, LinearMap.sub_apply] at hsub
  linarith

theorem pair_eq_of_eq_on_test_support {f : G.TestFn} {u₁ u₂ : G.SmoothFn}
    (h : ∀ x, G.eval (G.toSmooth f) x ≠ 0 → G.eval u₁ x = G.eval u₂ x) :
    G.pair f u₁ = G.pair f u₂ := by
  have hsub : G.pair f (u₁ - u₂) = 0 := by
    refine G.pair_local f (u₁ - u₂) fun x => ?_
    by_cases hf : G.eval (G.toSmooth f) x = 0
    · exact Or.inl hf
    · right
      rw [map_sub, Pi.sub_apply, sub_eq_zero]
      exact h x hf
  rw [map_sub] at hsub
  linarith

theorem eq_zero_of_P_eq_zero_of_future {u : G.SmoothFn} {K : Set M.carrier}
    (hK : IsCompact K) (hPu : G.P u = 0)
    (hsupp : tsupport (G.eval u) ⊆ causalFuture M K) : u = 0 := by
  apply G.pair_faithful
  intro h
  let Kh : Set M.carrier := tsupport (G.eval (G.toSmooth h))
  have hKh : IsCompact Kh := G.hasCompactSupport h
  let L : Set M.carrier := causalFuture M K ∩ causalPast M Kh
  have hL : IsCompact L := G.isCompact_causalInter hK hKh
  obtain ⟨ρ, W, hWopen, hLW, hρW⟩ := G.exists_cutoff hL
  let v : G.SmoothFn := G.E_adv h
  let ρv : G.TestFn := G.mulTestSmooth ρ v
  have hmatch : ∀ x, G.eval u x ≠ 0 →
      G.eval (G.toSmooth h) x = G.eval (G.toSmooth (G.PTest ρv)) x := by
    intro x hux
    have hxF : x ∈ causalFuture M K := hsupp (subset_tsupport _ hux)
    by_cases hxW : x ∈ W
    · have hloc : G.eval (G.P (G.toSmooth ρv)) x = G.eval (G.P v) x :=
        G.P_local hWopen (fun y hy => by
          rw [toSmooth_mulTestSmooth, G.eval_mulSmooth, hρW y hy, one_mul]) x hxW
      rw [G.toSmooth_PTest, hloc, G.P_E_adv]
    · have hxNotPast : x ∉ causalPast M Kh := fun hxP => hxW (hLW ⟨hxF, hxP⟩)
      have hopenPast : IsOpen (causalPast M Kh)ᶜ := (G.isClosed_causalPast hKh).isOpen_compl
      have hzero_on : ∀ y ∈ (causalPast M Kh)ᶜ, G.eval (G.toSmooth ρv) y = G.eval 0 y := by
        intro y hy
        rw [toSmooth_mulTestSmooth, G.eval_mulSmooth, map_zero, Pi.zero_apply]
        have hyNot : y ∉ tsupport (G.eval v) := fun hmem => hy (G.tsupport_E_adv h hmem)
        rw [image_eq_zero_of_notMem_tsupport hyNot, mul_zero]
      have hloc := G.P_local hopenPast hzero_on x hxNotPast
      rw [map_zero, map_zero, Pi.zero_apply] at hloc
      have hxNotKh : x ∉ Kh := fun hmem => hxNotPast (subset_causalPast M Kh hmem)
      rw [G.toSmooth_PTest, hloc, image_eq_zero_of_notMem_tsupport hxNotKh]
  rw [G.pair_eq_of_eq_on_support hmatch, G.pair_PTest, hPu, map_zero]

theorem eq_zero_of_P_eq_zero_of_past {u : G.SmoothFn} {K : Set M.carrier}
    (hK : IsCompact K) (hPu : G.P u = 0)
    (hsupp : tsupport (G.eval u) ⊆ causalPast M K) : u = 0 := by
  apply G.pair_faithful
  intro h
  let Kh : Set M.carrier := tsupport (G.eval (G.toSmooth h))
  have hKh : IsCompact Kh := G.hasCompactSupport h
  let L : Set M.carrier := causalFuture M Kh ∩ causalPast M K
  have hL : IsCompact L := G.isCompact_causalInter hKh hK
  obtain ⟨ρ, W, hWopen, hLW, hρW⟩ := G.exists_cutoff hL
  let v : G.SmoothFn := G.E_ret h
  let ρv : G.TestFn := G.mulTestSmooth ρ v
  have hmatch : ∀ x, G.eval u x ≠ 0 →
      G.eval (G.toSmooth h) x = G.eval (G.toSmooth (G.PTest ρv)) x := by
    intro x hux
    have hxP : x ∈ causalPast M K := hsupp (subset_tsupport _ hux)
    by_cases hxW : x ∈ W
    · have hloc : G.eval (G.P (G.toSmooth ρv)) x = G.eval (G.P v) x :=
        G.P_local hWopen (fun y hy => by
          rw [toSmooth_mulTestSmooth, G.eval_mulSmooth, hρW y hy, one_mul]) x hxW
      rw [G.toSmooth_PTest, hloc, G.P_E_ret]
    · have hxNotFut : x ∉ causalFuture M Kh := fun hxF => hxW (hLW ⟨hxF, hxP⟩)
      have hopenFut : IsOpen (causalFuture M Kh)ᶜ := (G.isClosed_causalFuture hKh).isOpen_compl
      have hzero_on : ∀ y ∈ (causalFuture M Kh)ᶜ, G.eval (G.toSmooth ρv) y = G.eval 0 y := by
        intro y hy
        rw [toSmooth_mulTestSmooth, G.eval_mulSmooth, map_zero, Pi.zero_apply]
        have hyNot : y ∉ tsupport (G.eval v) := fun hmem => hy (G.tsupport_E_ret h hmem)
        rw [image_eq_zero_of_notMem_tsupport hyNot, mul_zero]
      have hloc := G.P_local hopenFut hzero_on x hxNotFut
      rw [map_zero, map_zero, Pi.zero_apply] at hloc
      have hxNotKh : x ∉ Kh := fun hmem => hxNotFut (subset_causalFuture M Kh hmem)
      rw [G.toSmooth_PTest, hloc, image_eq_zero_of_notMem_tsupport hxNotKh]
  rw [G.pair_eq_of_eq_on_support hmatch, G.pair_PTest, hPu, map_zero]

theorem E_ret_PTest (f : G.TestFn) : G.E_ret (G.PTest f) = G.toSmooth f := by
  apply sub_eq_zero.1
  refine G.eq_zero_of_P_eq_zero_of_future (G.hasCompactSupport f) ?_ ?_
  · rw [map_sub, G.P_E_ret, G.toSmooth_PTest, sub_self]
  · refine closure_minimal (fun x hx => ?_) (G.isClosed_causalFuture (G.hasCompactSupport f))
    rw [Function.mem_support, map_sub, Pi.sub_apply] at hx
    by_cases h1 : G.eval (G.E_ret (G.PTest f)) x ≠ 0
    · have hret := G.tsupport_E_ret (G.PTest f) (subset_tsupport _ h1)
      rw [G.toSmooth_PTest] at hret
      exact causalFuture_mono M (G.tsupport_P_subset (G.toSmooth f)) hret
    · push Not at h1
      have h2 : G.eval (G.toSmooth f) x ≠ 0 := fun h => hx (by rw [h1, h, sub_zero])
      exact subset_causalFuture M _ (subset_tsupport _ h2)

theorem E_adv_PTest (f : G.TestFn) : G.E_adv (G.PTest f) = G.toSmooth f := by
  apply sub_eq_zero.1
  refine G.eq_zero_of_P_eq_zero_of_past (G.hasCompactSupport f) ?_ ?_
  · rw [map_sub, G.P_E_adv, G.toSmooth_PTest, sub_self]
  · refine closure_minimal (fun x hx => ?_) (G.isClosed_causalPast (G.hasCompactSupport f))
    rw [Function.mem_support, map_sub, Pi.sub_apply] at hx
    by_cases h1 : G.eval (G.E_adv (G.PTest f)) x ≠ 0
    · have hadv := G.tsupport_E_adv (G.PTest f) (subset_tsupport _ h1)
      rw [G.toSmooth_PTest] at hadv
      exact causalPast_mono M (G.tsupport_P_subset (G.toSmooth f)) hadv
    · push Not at h1
      have h2 : G.eval (G.toSmooth f) x ≠ 0 := fun h => hx (by rw [h1, h, sub_zero])
      exact subset_causalPast M _ (subset_tsupport _ h2)

theorem pair_E_ret_eq_E_adv (f h : G.TestFn) :
    G.pair f (G.E_ret h) = G.pair h (G.E_adv f) := by
  let Kf : Set M.carrier := tsupport (G.eval (G.toSmooth f))
  let Kh : Set M.carrier := tsupport (G.eval (G.toSmooth h))
  have hKf : IsCompact Kf := G.hasCompactSupport f
  have hKh : IsCompact Kh := G.hasCompactSupport h
  let L : Set M.carrier := causalFuture M Kh ∩ causalPast M Kf
  have hL : IsCompact L := G.isCompact_causalInter hKh hKf
  obtain ⟨ρ, W, hWopen, hLW, hρW⟩ := G.exists_cutoff hL
  let u : G.SmoothFn := G.E_ret h
  let v : G.SmoothFn := G.E_adv f
  let ρv : G.TestFn := G.mulTestSmooth ρ v
  have hmatch1 : ∀ x, G.eval u x ≠ 0 →
      G.eval (G.toSmooth f) x = G.eval (G.toSmooth (G.PTest ρv)) x := by
    intro x hux
    have hxF : x ∈ causalFuture M Kh := G.tsupport_E_ret h (subset_tsupport _ hux)
    by_cases hxW : x ∈ W
    · have hloc : G.eval (G.P (G.toSmooth ρv)) x = G.eval (G.P v) x :=
        G.P_local hWopen (fun y hy => by
          rw [toSmooth_mulTestSmooth, G.eval_mulSmooth, hρW y hy, one_mul]) x hxW
      rw [G.toSmooth_PTest, hloc, G.P_E_adv]
    · have hxNotPast : x ∉ causalPast M Kf := fun hxP => hxW (hLW ⟨hxF, hxP⟩)
      have hopenPast : IsOpen (causalPast M Kf)ᶜ := (G.isClosed_causalPast hKf).isOpen_compl
      have hzero_on : ∀ y ∈ (causalPast M Kf)ᶜ, G.eval (G.toSmooth ρv) y = G.eval 0 y := by
        intro y hy
        rw [toSmooth_mulTestSmooth, G.eval_mulSmooth, map_zero, Pi.zero_apply]
        have hyNot : y ∉ tsupport (G.eval v) := fun hmem => hy (G.tsupport_E_adv f hmem)
        rw [image_eq_zero_of_notMem_tsupport hyNot, mul_zero]
      have hloc := G.P_local hopenPast hzero_on x hxNotPast
      rw [map_zero, map_zero, Pi.zero_apply] at hloc
      have hxNotKf : x ∉ Kf := fun hmem => hxNotPast (subset_causalPast M Kf hmem)
      rw [G.toSmooth_PTest, hloc, image_eq_zero_of_notMem_tsupport hxNotKf]
  have hmatch2 : ∀ x, G.eval (G.toSmooth h) x ≠ 0 →
      G.eval (G.toSmooth ρv) x = G.eval v x := by
    intro x hhx
    rw [toSmooth_mulTestSmooth, G.eval_mulSmooth]
    by_cases hvx : G.eval v x = 0
    · rw [hvx, mul_zero]
    · have hxF : x ∈ causalFuture M Kh := subset_causalFuture M Kh (subset_tsupport _ hhx)
      have hxP : x ∈ causalPast M Kf := G.tsupport_E_adv f (subset_tsupport _ hvx)
      rw [hρW x (hLW ⟨hxF, hxP⟩), one_mul]
  calc
    G.pair f u = G.pair (G.PTest ρv) u := G.pair_eq_of_eq_on_support hmatch1
    _ = G.pair ρv (G.P u) := G.pair_PTest ρv u
    _ = G.pair ρv (G.toSmooth h) := by rw [G.P_E_ret]
    _ = G.pair h (G.toSmooth ρv) := G.pair_symm ρv h
    _ = G.pair h v := G.pair_eq_of_eq_on_test_support hmatch2

def E : G.TestFn →ₗ[ℝ] G.SmoothFn := G.E_ret - G.E_adv

theorem E_apply (f : G.TestFn) : G.E f = G.E_ret f - G.E_adv f := rfl

theorem P_E (f : G.TestFn) : G.P (G.E f) = 0 := by
  rw [E_apply, map_sub, G.P_E_ret, G.P_E_adv, sub_self]

theorem E_PTest (f : G.TestFn) : G.E (G.PTest f) = 0 := by
  rw [E_apply, G.E_ret_PTest, G.E_adv_PTest, sub_self]

theorem tsupport_E (f : G.TestFn) :
    tsupport (G.eval (G.E f)) ⊆
      causalFuture M (tsupport (G.eval (G.toSmooth f))) ∪
      causalPast M (tsupport (G.eval (G.toSmooth f))) := by
  have hcl : IsClosed (causalFuture M (tsupport (G.eval (G.toSmooth f))) ∪
      causalPast M (tsupport (G.eval (G.toSmooth f)))) :=
    (G.isClosed_causalFuture (G.hasCompactSupport f)).union
      (G.isClosed_causalPast (G.hasCompactSupport f))
  refine closure_minimal (fun x hx => ?_) hcl
  rw [Function.mem_support, E_apply, map_sub, Pi.sub_apply] at hx
  by_cases h1 : G.eval (G.E_ret f) x ≠ 0
  · exact Or.inl (G.tsupport_E_ret f (subset_tsupport _ h1))
  · push Not at h1
    have h2 : G.eval (G.E_adv f) x ≠ 0 := fun h => hx (by rw [h1, h, sub_zero])
    exact Or.inr (G.tsupport_E_adv f (subset_tsupport _ h2))

theorem exact_ker_E (f : G.TestFn) :
    G.E f = 0 ↔ f ∈ LinearMap.range G.PTest := by
  constructor
  · intro hEf
    have heq : G.E_ret f = G.E_adv f := sub_eq_zero.1 hEf
    have hcomp : HasCompactSupport (G.eval (G.E_ret f)) := by
      refine IsCompact.of_isClosed_subset
        (G.isCompact_causalInter (G.hasCompactSupport f) (G.hasCompactSupport f))
        isClosed_closure ?_
      intro x hx
      refine ⟨G.tsupport_E_ret f hx, ?_⟩
      rw [heq] at hx
      exact G.tsupport_E_adv f hx
    refine ⟨G.ofCompact (G.E_ret f) hcomp, ?_⟩
    apply G.toSmooth_injective
    rw [G.toSmooth_PTest, G.toSmooth_ofCompact, G.P_E_ret]
  · rintro ⟨φ, rfl⟩
    exact G.E_PTest φ

theorem pair_E_skew (f h : G.TestFn) : G.pair f (G.E h) = -G.pair h (G.E f) := by
  rw [E_apply, E_apply, map_sub, map_sub, G.pair_E_ret_eq_E_adv f h, G.pair_E_ret_eq_E_adv h f]
  ring

theorem pair_E_self (f : G.TestFn) : G.pair f (G.E f) = 0 := by
  have h := G.pair_E_skew f f
  linarith

abbrev PhaseCarrier := G.TestFn ⧸ LinearMap.range G.PTest

def phaseMk : G.TestFn →ₗ[ℝ] G.PhaseCarrier := Submodule.mkQ (LinearMap.range G.PTest)

private def rawForm : G.TestFn →ₗ[ℝ] G.TestFn →ₗ[ℝ] ℝ where
  toFun f := (G.pair f).comp G.E
  map_add' f₁ f₂ := by ext h; simp
  map_smul' c f := by ext h; simp

private theorem rawForm_apply (f h : G.TestFn) : G.rawForm f h = G.pair f (G.E h) := rfl

private theorem rawForm_left_range (f : G.TestFn) (hf : f ∈ LinearMap.range G.PTest)
    (h : G.TestFn) : G.rawForm f h = 0 := by
  rw [rawForm_apply, G.pair_E_skew, (G.exact_ker_E f).2 hf, map_zero, neg_zero]

private theorem rawForm_right_range (f h : G.TestFn) (hh : h ∈ LinearMap.range G.PTest) :
    G.rawForm f h = 0 := by
  rw [rawForm_apply, (G.exact_ker_E h).2 hh, map_zero]

def phaseForm : G.PhaseCarrier →ₗ[ℝ] G.PhaseCarrier →ₗ[ℝ] ℝ :=
  Submodule.liftQ (LinearMap.range G.PTest)
    { toFun := fun f =>
        Submodule.liftQ (LinearMap.range G.PTest) (G.rawForm f) (by
          intro h hh
          exact LinearMap.mem_ker.2 (G.rawForm_right_range f h hh))
      map_add' := fun f₁ f₂ => by
        apply LinearMap.ext
        intro q
        induction q using Submodule.Quotient.induction_on with
        | _ h =>
          change G.rawForm (f₁ + f₂) h = G.rawForm f₁ h + G.rawForm f₂ h
          simp only [map_add, LinearMap.add_apply]
      map_smul' := fun c f => by
        apply LinearMap.ext
        intro q
        induction q using Submodule.Quotient.induction_on with
        | _ h =>
          change G.rawForm (c • f) h = c * G.rawForm f h
          simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] }
    (by
      intro f hf
      rw [LinearMap.mem_ker]
      apply LinearMap.ext
      intro q
      induction q using Submodule.Quotient.induction_on with
      | _ h => exact G.rawForm_left_range f hf h)

@[scoped simp] theorem phaseForm_mk (f h : G.TestFn) :
    G.phaseForm (G.phaseMk f) (G.phaseMk h) = G.pair f (G.E h) := rfl

theorem E_ret_unique (f : G.TestFn) {u : G.SmoothFn} (hPu : G.P u = G.toSmooth f)
    (hsupp : tsupport (G.eval u) ⊆ causalFuture M (tsupport (G.eval (G.toSmooth f)))) :
    u = G.E_ret f := by
  have hsub : u - G.E_ret f = 0 := by
    refine G.eq_zero_of_P_eq_zero_of_future (G.hasCompactSupport f) ?_ ?_
    · rw [map_sub, hPu, G.P_E_ret, sub_self]
    · rw [map_sub]
      exact (tsupport_sub (G.eval u) (G.eval (G.E_ret f))).trans
        (Set.union_subset hsupp (G.tsupport_E_ret f))
  exact sub_eq_zero.1 hsub

theorem E_adv_unique (f : G.TestFn) {u : G.SmoothFn} (hPu : G.P u = G.toSmooth f)
    (hsupp : tsupport (G.eval u) ⊆ causalPast M (tsupport (G.eval (G.toSmooth f)))) :
    u = G.E_adv f := by
  have hsub : u - G.E_adv f = 0 := by
    refine G.eq_zero_of_P_eq_zero_of_past (G.hasCompactSupport f) ?_ ?_
    · rw [map_sub, hPu, G.P_E_adv, sub_self]
    · rw [map_sub]
      exact (tsupport_sub (G.eval u) (G.eval (G.E_adv f))).trans
        (Set.union_subset hsupp (G.tsupport_E_adv f))
  exact sub_eq_zero.1 hsub

def symplecticSpace : SymplecticSpace.{u} where
  carrier := G.PhaseCarrier
  form := G.phaseForm
  self_zero x := by
    induction x using Submodule.Quotient.induction_on with
    | _ f => exact G.pair_E_self f
  nondegenerate x hx := by
    induction x using Submodule.Quotient.induction_on with
    | _ f =>
      change G.phaseMk f = 0
      rw [phaseMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← G.exact_ker_E]
      apply G.pair_faithful
      intro h
      have h0 : G.phaseForm (G.phaseMk f) (G.phaseMk h) = 0 := hx (G.phaseMk h)
      rw [phaseForm_mk, G.pair_E_skew] at h0
      linarith

def weylCStar := WeylCStar.alg G.symplecticSpace.toPresymplecticSpace

scoped instance : CStarAlgebra G.weylCStar :=
  WeylCStar.alg_cstarAlgebra G.symplecticSpace.toPresymplecticSpace

end GreenHyperbolicSystem

set_option genSizeOfSpec false in
set_option genInjectivity false in
structure GreenHyperbolicMorphism {M N : GlobHypSpacetime.{u}}
    (GM : GreenHyperbolicSystem M) (GN : GreenHyperbolicSystem N) where
  loc : LocMorphism M N
  pushTest : GM.TestFn →ₗ[ℝ] GN.TestFn
  pullSmooth : GN.SmoothFn →ₗ[ℝ] GM.SmoothFn
  eval_pullSmooth : ∀ u x, GM.eval (pullSmooth u) x = GN.eval u (loc.map x)
  eval_pushTest_map : ∀ f x,
    GN.eval (GN.toSmooth (pushTest f)) (loc.map x) = GM.eval (GM.toSmooth f) x
  eval_pushTest_notMem : ∀ f {y}, y ∉ Set.range loc.map →
    GN.eval (GN.toSmooth (pushTest f)) y = 0
  tsupport_pushTest : ∀ f,
    tsupport (GN.eval (GN.toSmooth (pushTest f))) ⊆
      loc.map '' tsupport (GM.eval (GM.toSmooth f))
  pull_P : ∀ u, GM.P (pullSmooth u) = pullSmooth (GN.P u)
  pair_push : ∀ f u, GN.pair (pushTest f) u = GM.pair f (pullSmooth u)

namespace GreenHyperbolicMorphism

open scoped GreenHyperbolicSystem

variable {M N P : GlobHypSpacetime.{u}}
  {GM : GreenHyperbolicSystem M} {GN : GreenHyperbolicSystem N} {GP : GreenHyperbolicSystem P}

theorem pushTest_PTest (ψ : GreenHyperbolicMorphism GM GN) (f : GM.TestFn) :
    ψ.pushTest (GM.PTest f) = GN.PTest (ψ.pushTest f) := by
  apply GN.toSmooth_injective
  apply GN.eval_injective
  ext y
  rw [GN.toSmooth_PTest]
  by_cases hy : y ∈ Set.range ψ.loc.map
  · obtain ⟨x, rfl⟩ := hy
    rw [ψ.eval_pushTest_map, GM.toSmooth_PTest]
    have hlocal : GN.eval (GN.P (GN.toSmooth (ψ.pushTest f))) (ψ.loc.map x) =
        GM.eval (GM.P (ψ.pullSmooth (GN.toSmooth (ψ.pushTest f)))) x := by
      rw [ψ.pull_P, ψ.eval_pullSmooth]
    rw [hlocal]
    have hpull : ψ.pullSmooth (GN.toSmooth (ψ.pushTest f)) = GM.toSmooth f := by
      apply GM.eval_injective
      ext z
      rw [ψ.eval_pullSmooth, ψ.eval_pushTest_map]
    rw [hpull]
  · rw [ψ.eval_pushTest_notMem _ hy]
    have hnot : y ∉ tsupport (GN.eval (GN.toSmooth (ψ.pushTest f))) := by
      intro hmem
      obtain ⟨x, -, rfl⟩ := ψ.tsupport_pushTest f hmem
      exact hy ⟨x, rfl⟩
    have h0 := GN.P_local (u := GN.toSmooth (ψ.pushTest f)) (v := 0)
      isClosed_closure.isOpen_compl
      (fun z hz => by
        rw [map_zero, Pi.zero_apply]
        exact image_eq_zero_of_notMem_tsupport hz) y hnot
    rw [map_zero, map_zero, Pi.zero_apply] at h0
    exact h0.symm

theorem pull_E_ret (ψ : GreenHyperbolicMorphism GM GN) (f : GM.TestFn) :
    ψ.pullSmooth (GN.E_ret (ψ.pushTest f)) = GM.E_ret f := by
  apply sub_eq_zero.1
  refine GM.eq_zero_of_P_eq_zero_of_future (GM.hasCompactSupport f) ?_ ?_
  · rw [map_sub, ψ.pull_P, GN.P_E_ret, GM.P_E_ret]
    apply sub_eq_zero.2
    apply GM.eval_injective
    ext x
    rw [ψ.eval_pullSmooth, ψ.eval_pushTest_map]
  · refine closure_minimal (fun x hx => ?_) (GM.isClosed_causalFuture (GM.hasCompactSupport f))
    rw [Function.mem_support, map_sub, Pi.sub_apply] at hx
    by_cases h1 : GM.eval (ψ.pullSmooth (GN.E_ret (ψ.pushTest f))) x ≠ 0
    · rw [ψ.eval_pullSmooth] at h1
      have hmem : ψ.loc.map x ∈ causalFuture N (tsupport (GN.eval (GN.toSmooth (ψ.pushTest f)))) :=
        GN.tsupport_E_ret (ψ.pushTest f) (subset_tsupport _ h1)
      obtain ⟨y, hy, hyx⟩ := hmem
      obtain ⟨z, hz, rfl⟩ := ψ.tsupport_pushTest f hy
      exact ⟨z, hz, (ψ.loc.preservesCausalOrder z x).1 hyx⟩
    · push Not at h1
      have h2 : GM.eval (GM.E_ret f) x ≠ 0 := fun h => hx (by rw [h1, h, sub_zero])
      exact GM.tsupport_E_ret f (subset_tsupport _ h2)

theorem pull_E_adv (ψ : GreenHyperbolicMorphism GM GN) (f : GM.TestFn) :
    ψ.pullSmooth (GN.E_adv (ψ.pushTest f)) = GM.E_adv f := by
  apply sub_eq_zero.1
  refine GM.eq_zero_of_P_eq_zero_of_past (GM.hasCompactSupport f) ?_ ?_
  · rw [map_sub, ψ.pull_P, GN.P_E_adv, GM.P_E_adv]
    apply sub_eq_zero.2
    apply GM.eval_injective
    ext x
    rw [ψ.eval_pullSmooth, ψ.eval_pushTest_map]
  · refine closure_minimal (fun x hx => ?_) (GM.isClosed_causalPast (GM.hasCompactSupport f))
    rw [Function.mem_support, map_sub, Pi.sub_apply] at hx
    by_cases h1 : GM.eval (ψ.pullSmooth (GN.E_adv (ψ.pushTest f))) x ≠ 0
    · rw [ψ.eval_pullSmooth] at h1
      have hmem : ψ.loc.map x ∈ causalPast N (tsupport (GN.eval (GN.toSmooth (ψ.pushTest f)))) :=
        GN.tsupport_E_adv (ψ.pushTest f) (subset_tsupport _ h1)
      obtain ⟨y, hy, hxy⟩ := hmem
      obtain ⟨z, hz, rfl⟩ := ψ.tsupport_pushTest f hy
      exact ⟨z, hz, (ψ.loc.preservesCausalOrder x z).1 hxy⟩
    · push Not at h1
      have h2 : GM.eval (GM.E_adv f) x ≠ 0 := fun h => hx (by rw [h1, h, sub_zero])
      exact GM.tsupport_E_adv f (subset_tsupport _ h2)

theorem pull_E (ψ : GreenHyperbolicMorphism GM GN) (f : GM.TestFn) :
    ψ.pullSmooth (GN.E (ψ.pushTest f)) = GM.E f := by
  rw [GreenHyperbolicSystem.E_apply, GreenHyperbolicSystem.E_apply, map_sub,
    ψ.pull_E_ret, ψ.pull_E_adv]

def toSympHom (ψ : GreenHyperbolicMorphism GM GN) :
    SympHom GM.symplecticSpace.toPresymplecticSpace GN.symplecticSpace.toPresymplecticSpace where
  toLinearMap :=
    Submodule.liftQ (LinearMap.range GM.PTest) (GN.phaseMk.comp ψ.pushTest) (by
      rintro _ ⟨φ, rfl⟩
      exact LinearMap.mem_ker.2 (by
        change GN.phaseMk (ψ.pushTest (GM.PTest φ)) = 0
        rw [ψ.pushTest_PTest, GreenHyperbolicSystem.phaseMk, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact ⟨ψ.pushTest φ, rfl⟩))
  map_form x y := by
    induction x using Submodule.Quotient.induction_on with
    | _ f =>
      induction y using Submodule.Quotient.induction_on with
      | _ h =>
        change GN.phaseForm (GN.phaseMk (ψ.pushTest f)) (GN.phaseMk (ψ.pushTest h)) =
          GM.phaseForm (GM.phaseMk f) (GM.phaseMk h)
        rw [GN.phaseForm_mk, GM.phaseForm_mk, ψ.pair_push, ψ.pull_E]

@[scoped simp] theorem toSympHom_mk (ψ : GreenHyperbolicMorphism GM GN) (f : GM.TestFn) :
    ψ.toSympHom.toLinearMap (GM.phaseMk f) = GN.phaseMk (ψ.pushTest f) := rfl

theorem toSympHom_injective (ψ : GreenHyperbolicMorphism GM GN) :
    Function.Injective ψ.toSympHom.toLinearMap :=
  ψ.toSympHom.injective_of_nondegenerate

def id (GM : GreenHyperbolicSystem M) : GreenHyperbolicMorphism GM GM where
  loc := LocMorphism.id M
  pushTest := LinearMap.id
  pullSmooth := LinearMap.id
  eval_pullSmooth _ _ := rfl
  eval_pushTest_map _ _ := rfl
  eval_pushTest_notMem _ {_} hy := (hy ⟨_, rfl⟩).elim
  tsupport_pushTest _ := by simp [LocMorphism.id]
  pull_P _ := rfl
  pair_push _ _ := rfl

def comp (ψ₂ : GreenHyperbolicMorphism GN GP) (ψ₁ : GreenHyperbolicMorphism GM GN) :
    GreenHyperbolicMorphism GM GP where
  loc := LocMorphism.comp ψ₂.loc ψ₁.loc
  pushTest := ψ₂.pushTest.comp ψ₁.pushTest
  pullSmooth := ψ₁.pullSmooth.comp ψ₂.pullSmooth
  eval_pullSmooth u x := by
    simp only [LinearMap.comp_apply, ψ₁.eval_pullSmooth, ψ₂.eval_pullSmooth]
    rfl
  eval_pushTest_map f x := by
    simp only [LinearMap.comp_apply]
    change GP.eval (GP.toSmooth (ψ₂.pushTest (ψ₁.pushTest f))) (ψ₂.loc.map (ψ₁.loc.map x)) = _
    rw [ψ₂.eval_pushTest_map, ψ₁.eval_pushTest_map]
  eval_pushTest_notMem f {z} hz := by
    simp only [LinearMap.comp_apply]
    by_cases hy : z ∈ Set.range ψ₂.loc.map
    · obtain ⟨y, rfl⟩ := hy
      rw [ψ₂.eval_pushTest_map]
      refine ψ₁.eval_pushTest_notMem f fun ⟨x, hx⟩ => hz ⟨x, ?_⟩
      change ψ₂.loc.map (ψ₁.loc.map x) = ψ₂.loc.map y
      rw [hx]
    · exact ψ₂.eval_pushTest_notMem _ hy
  tsupport_pushTest f := by
    refine (ψ₂.tsupport_pushTest (ψ₁.pushTest f)).trans ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := ψ₁.tsupport_pushTest f hy
    exact ⟨x, hx, rfl⟩
  pull_P u := by
    simp only [LinearMap.comp_apply, ψ₁.pull_P, ψ₂.pull_P]
  pair_push f u := by
    simp only [LinearMap.comp_apply, ψ₂.pair_push, ψ₁.pair_push]

theorem toSympHom_id (GM : GreenHyperbolicSystem M) :
    (id GM).toSympHom = SympHom.id GM.symplecticSpace.toPresymplecticSpace := by
  ext x
  induction x using Submodule.Quotient.induction_on with
  | _ f => rfl

theorem toSympHom_comp (ψ₂ : GreenHyperbolicMorphism GN GP)
    (ψ₁ : GreenHyperbolicMorphism GM GN) :
    (comp ψ₂ ψ₁).toSympHom = ψ₂.toSympHom.comp ψ₁.toSympHom := by
  ext x
  induction x using Submodule.Quotient.induction_on with
  | _ f => rfl

def pushWeylCStar (ψ : GreenHyperbolicMorphism GM GN) :
    GM.weylCStar →⋆ₐ[ℂ] GN.weylCStar :=
  WeylCStar.map ψ.toSympHom ψ.toSympHom_injective

theorem pushWeylCStar_id (GM : GreenHyperbolicSystem M) (a : GM.weylCStar) :
    (id GM).pushWeylCStar a = a := by
  have h : ∀ (T : SympHom GM.symplecticSpace.toPresymplecticSpace
      GM.symplecticSpace.toPresymplecticSpace)
      (hT : Function.Injective T.toLinearMap),
      T = SympHom.id _ → WeylCStar.map T hT a = a := by
    rintro _ _ rfl
    exact WeylCStar.map_id _ a
  exact h _ _ (toSympHom_id GM)

theorem pushWeylCStar_comp (ψ₂ : GreenHyperbolicMorphism GN GP)
    (ψ₁ : GreenHyperbolicMorphism GM GN) (a : GM.weylCStar) :
    (comp ψ₂ ψ₁).pushWeylCStar a = ψ₂.pushWeylCStar (ψ₁.pushWeylCStar a) := by
  have h : ∀ (T : SympHom GM.symplecticSpace.toPresymplecticSpace
      GP.symplecticSpace.toPresymplecticSpace)
      (hT : Function.Injective T.toLinearMap),
      T = ψ₂.toSympHom.comp ψ₁.toSympHom →
      WeylCStar.map T hT a = ψ₂.pushWeylCStar (ψ₁.pushWeylCStar a) := by
    rintro _ _ rfl
    exact WeylCStar.map_comp ψ₂.toSympHom ψ₂.toSympHom_injective
      ψ₁.toSympHom ψ₁.toSympHom_injective a
  exact h _ _ (toSympHom_comp ψ₂ ψ₁)

theorem pushWeylCStar_isometry (ψ : GreenHyperbolicMorphism GM GN) :
    Isometry ψ.pushWeylCStar :=
  WeylCStar.map_isometry ψ.toSympHom ψ.toSympHom_injective

theorem pushWeylCStar_injective (ψ : GreenHyperbolicMorphism GM GN) :
    Function.Injective ψ.pushWeylCStar :=
  WeylCStar.map_injective ψ.toSympHom ψ.toSympHom_injective

theorem einsteinCausality {M₁ M₂ N : GlobHypSpacetime.{u}}
    {G₁ : GreenHyperbolicSystem M₁} {G₂ : GreenHyperbolicSystem M₂}
    {GN : GreenHyperbolicSystem N}
    (ψ₁ : GreenHyperbolicMorphism G₁ GN) (ψ₂ : GreenHyperbolicMorphism G₂ GN)
    (hsep : SpacelikeSeparated M₁ M₂ N ψ₁.loc ψ₂.loc)
    (a₁ : G₁.weylCStar) (a₂ : G₂.weylCStar) :
    Commute (ψ₁.pushWeylCStar a₁) (ψ₂.pushWeylCStar a₂) := by
  refine WeylCStar.commute_of_sympOrthogonal ψ₁.toSympHom ψ₁.toSympHom_injective
    ψ₂.toSympHom ψ₂.toSympHom_injective ?_ a₁ a₂
  intro x₁ x₂
  induction x₁ using Submodule.Quotient.induction_on with
  | _ f₁ =>
    induction x₂ using Submodule.Quotient.induction_on with
    | _ f₂ =>
      change GN.phaseForm (GN.phaseMk (ψ₁.pushTest f₁)) (GN.phaseMk (ψ₂.pushTest f₂)) = 0
      rw [GN.phaseForm_mk]
      refine GN.pair_local (ψ₁.pushTest f₁) (GN.E (ψ₂.pushTest f₂)) fun z => ?_
      by_cases h1 : GN.eval (GN.toSmooth (ψ₁.pushTest f₁)) z = 0
      · exact Or.inl h1
      · right
        by_contra h2
        have hz1 : z ∈ Set.range ψ₁.loc.map := by
          obtain ⟨x, -, rfl⟩ := ψ₁.tsupport_pushTest f₁ (subset_tsupport _ h1)
          exact ⟨x, rfl⟩
        have hz2 := GN.tsupport_E (ψ₂.pushTest f₂) (subset_tsupport _ h2)
        have hsub2 : tsupport (GN.eval (GN.toSmooth (ψ₂.pushTest f₂))) ⊆ Set.range ψ₂.loc.map := by
          intro w hw
          obtain ⟨x, -, rfl⟩ := ψ₂.tsupport_pushTest f₂ hw
          exact ⟨x, rfl⟩
        rcases hz2 with hzF | hzP
        · exact Set.disjoint_left.1 (disjoint_causalFuture_of_spacelike hsep) hz1
            (causalFuture_mono N hsub2 hzF)
        · exact Set.disjoint_left.1 (disjoint_causalPast_of_spacelike hsep) hz1
            (causalPast_mono N hsub2 hzP)

set_option genSizeOfSpec false in
set_option genInjectivity false in
structure TemporalCutoffWitness (ψ : GreenHyperbolicMorphism GM GN) (f : GN.TestFn) where
  φ : GN.TestFn
  g : GM.TestFn
  eq_sub : f - GN.PTest φ = ψ.pushTest g

theorem TemporalCutoffWitness.ofSmoothCutoff (ψ : GreenHyperbolicMorphism GM GN) (f : GN.TestFn)
    (χ oneMinusχ : GN.SmoothFn)
    (hsum : ∀ x, GN.eval χ x + GN.eval oneMinusχ x = 1)
    (hcomp : HasCompactSupport (GN.eval (GN.mulSmooth χ (GN.E_adv f) +
      GN.mulSmooth oneMinusχ (GN.E_ret f))))
    (U₁ U₀ : Set N.carrier) (hU₁ : IsOpen U₁) (hU₀ : IsOpen U₀)
    (hχ₁ : ∀ x ∈ U₁, GN.eval χ x = 1) (hχ₀ : ∀ x ∈ U₀, GN.eval χ x = 0)
    (hpre : ∀ h : GN.TestFn,
      (∀ y, y ∈ U₁ ∨ y ∈ U₀ ∨
        y ∉ causalFuture N (tsupport (GN.eval (GN.toSmooth f))) ∪
          causalPast N (tsupport (GN.eval (GN.toSmooth f))) →
        GN.eval (GN.toSmooth h) y = 0) →
      ∃ g : GM.TestFn, ψ.pushTest g = h) :
    Nonempty (TemporalCutoffWitness ψ f) := by
  let φS : GN.SmoothFn := GN.mulSmooth χ (GN.E_adv f) + GN.mulSmooth oneMinusχ (GN.E_ret f)
  let φ : GN.TestFn := GN.ofCompact φS hcomp
  let rem : GN.TestFn := f - GN.PTest φ
  have hrem_zero : ∀ y, y ∈ U₁ ∨ y ∈ U₀ ∨
      y ∉ causalFuture N (tsupport (GN.eval (GN.toSmooth f))) ∪
        causalPast N (tsupport (GN.eval (GN.toSmooth f))) →
      GN.eval (GN.toSmooth rem) y = 0 := by
    intro y hy
    change GN.eval (GN.toSmooth (f - GN.PTest φ)) y = 0
    rw [map_sub, map_sub, Pi.sub_apply, GN.toSmooth_PTest, GN.toSmooth_ofCompact]
    rcases hy with hy₁ | hy₀ | hyOut
    · have hloc := GN.P_local (u := φS) (v := GN.E_adv f) hU₁ (fun z hz => by
        rw [map_add, Pi.add_apply, GN.eval_mulSmooth, GN.eval_mulSmooth, hχ₁ z hz, one_mul]
        have h0 : GN.eval oneMinusχ z = 0 := by linarith [hsum z, hχ₁ z hz]
        rw [h0, zero_mul, add_zero]) y hy₁
      rw [hloc, GN.P_E_adv, sub_self]
    · have hloc := GN.P_local (u := φS) (v := GN.E_ret f) hU₀ (fun z hz => by
        rw [map_add, Pi.add_apply, GN.eval_mulSmooth, GN.eval_mulSmooth, hχ₀ z hz, zero_mul,
          zero_add]
        have h1 : GN.eval oneMinusχ z = 1 := by linarith [hsum z, hχ₀ z hz]
        rw [h1, one_mul]) y hy₀
      rw [hloc, GN.P_E_ret, sub_self]
    · have hopenOut : IsOpen (causalFuture N (tsupport (GN.eval (GN.toSmooth f))) ∪
          causalPast N (tsupport (GN.eval (GN.toSmooth f))))ᶜ :=
        ((GN.isClosed_causalFuture (GN.hasCompactSupport f)).union
          (GN.isClosed_causalPast (GN.hasCompactSupport f))).isOpen_compl
      have hloc := GN.P_local (u := φS) (v := 0) hopenOut (fun z hz => by
        rw [map_add, Pi.add_apply, GN.eval_mulSmooth, GN.eval_mulSmooth, map_zero, Pi.zero_apply]
        have hzAdv : z ∉ tsupport (GN.eval (GN.E_adv f)) :=
          fun h => hz (Or.inr (GN.tsupport_E_adv f h))
        have hzRet : z ∉ tsupport (GN.eval (GN.E_ret f)) :=
          fun h => hz (Or.inl (GN.tsupport_E_ret f h))
        rw [image_eq_zero_of_notMem_tsupport hzAdv, image_eq_zero_of_notMem_tsupport hzRet,
          mul_zero, mul_zero, add_zero]) y hyOut
      rw [map_zero, map_zero, Pi.zero_apply] at hloc
      have hyNotf : y ∉ tsupport (GN.eval (GN.toSmooth f)) :=
        fun h => hyOut (Or.inl (subset_causalFuture N _ h))
      rw [hloc, image_eq_zero_of_notMem_tsupport hyNotf, sub_zero]
  obtain ⟨g, hg⟩ := hpre rem hrem_zero
  exact ⟨⟨φ, g, hg.symm⟩⟩

theorem toSympHom_surjective_of_cutoffs (ψ : GreenHyperbolicMorphism GM GN)
    (hcut : ∀ f : GN.TestFn, Nonempty (TemporalCutoffWitness ψ f)) :
    Function.Surjective ψ.toSympHom.toLinearMap := by
  intro y
  induction y using Submodule.Quotient.induction_on with
  | _ f =>
    obtain ⟨⟨φ, g, hfg⟩⟩ := hcut f
    refine ⟨GM.phaseMk g, ?_⟩
    rw [toSympHom_mk]
    change GN.phaseMk (ψ.pushTest g) = GN.phaseMk f
    rw [← hfg, map_sub]
    have hP0 : GN.phaseMk (GN.PTest φ) = 0 := by
      rw [GreenHyperbolicSystem.phaseMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨φ, rfl⟩
    rw [hP0, sub_zero]

def toSympEquiv_of_cutoffs (ψ : GreenHyperbolicMorphism GM GN)
    (hcut : ∀ f : GN.TestFn, Nonempty (TemporalCutoffWitness ψ f)) :
    SympEquiv GM.symplecticSpace.toPresymplecticSpace GN.symplecticSpace.toPresymplecticSpace :=
  SympEquiv.ofSurjective ψ.toSympHom (ψ.toSympHom_surjective_of_cutoffs hcut)

theorem timeSlice_of_cutoffs (ψ : GreenHyperbolicMorphism GM GN)
    (hcut : ∀ f : GN.TestFn, Nonempty (TemporalCutoffWitness ψ f)) :
    Function.Surjective ψ.pushWeylCStar :=
  WeylCStar.map_surjective_of_sympEquiv (ψ.toSympEquiv_of_cutoffs hcut)

def pushWeylCStarEquiv_of_cutoffs (ψ : GreenHyperbolicMorphism GM GN)
    (hcut : ∀ f : GN.TestFn, Nonempty (TemporalCutoffWitness ψ f)) :
    GM.weylCStar ≃⋆ₐ[ℂ] GN.weylCStar :=
  WeylCStar.equiv (ψ.toSympEquiv_of_cutoffs hcut)

end GreenHyperbolicMorphism

end FreeScalar

end PhysProof.LCQFT

assert_no_sorry PhysProof.LCQFT.SmoothGlobHypSpacetime.toGlobHypSpacetime
assert_no_sorry PhysProof.LCQFT.SmoothLocMorphism.comp
assert_no_sorry PhysProof.LCQFT.FreeScalar.GreenHyperbolicSystem.eq_zero_of_P_eq_zero_of_future
assert_no_sorry PhysProof.LCQFT.FreeScalar.GreenHyperbolicSystem.E_ret_PTest
assert_no_sorry PhysProof.LCQFT.FreeScalar.GreenHyperbolicSystem.pair_E_ret_eq_E_adv
assert_no_sorry PhysProof.LCQFT.FreeScalar.GreenHyperbolicSystem.exact_ker_E
assert_no_sorry PhysProof.LCQFT.FreeScalar.GreenHyperbolicSystem.symplecticSpace
assert_no_sorry PhysProof.LCQFT.FreeScalar.GreenHyperbolicMorphism.pull_E_ret
assert_no_sorry PhysProof.LCQFT.FreeScalar.GreenHyperbolicMorphism.einsteinCausality
assert_no_sorry PhysProof.LCQFT.FreeScalar.GreenHyperbolicMorphism.timeSlice_of_cutoffs
assert_pure_kernel PhysProof.LCQFT.SmoothGlobHypSpacetime.toGlobHypSpacetime
assert_pure_kernel PhysProof.LCQFT.SmoothLocMorphism.comp
assert_pure_kernel PhysProof.LCQFT.FreeScalar.GreenHyperbolicSystem.eq_zero_of_P_eq_zero_of_future
assert_pure_kernel PhysProof.LCQFT.FreeScalar.GreenHyperbolicSystem.E_ret_PTest
assert_pure_kernel PhysProof.LCQFT.FreeScalar.GreenHyperbolicSystem.pair_E_ret_eq_E_adv
assert_pure_kernel PhysProof.LCQFT.FreeScalar.GreenHyperbolicSystem.exact_ker_E
assert_pure_kernel PhysProof.LCQFT.FreeScalar.GreenHyperbolicSystem.symplecticSpace
assert_pure_kernel PhysProof.LCQFT.FreeScalar.GreenHyperbolicMorphism.pull_E_ret
assert_pure_kernel PhysProof.LCQFT.FreeScalar.GreenHyperbolicMorphism.toSympHom_injective
assert_pure_kernel PhysProof.LCQFT.FreeScalar.GreenHyperbolicMorphism.pushWeylCStar_id
assert_pure_kernel PhysProof.LCQFT.FreeScalar.GreenHyperbolicMorphism.pushWeylCStar_comp
assert_pure_kernel PhysProof.LCQFT.FreeScalar.GreenHyperbolicMorphism.pushWeylCStar_isometry
assert_pure_kernel PhysProof.LCQFT.FreeScalar.GreenHyperbolicMorphism.einsteinCausality
assert_pure_kernel PhysProof.LCQFT.FreeScalar.GreenHyperbolicSystem.E_ret_unique
assert_pure_kernel PhysProof.LCQFT.FreeScalar.GreenHyperbolicSystem.E_adv_unique
namespace PhysProof.LCQFT.FreeScalar
assert_pure_kernel GreenHyperbolicMorphism.TemporalCutoffWitness.ofSmoothCutoff
end PhysProof.LCQFT.FreeScalar
assert_pure_kernel PhysProof.LCQFT.FreeScalar.GreenHyperbolicMorphism.timeSlice_of_cutoffs
