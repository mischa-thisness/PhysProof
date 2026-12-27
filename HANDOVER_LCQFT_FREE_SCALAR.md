# Handover — Free Massless Scalar Field as a Locally Covariant QFT in Flat 1+1D Spacetime (BFV 2003)

## 1. Branch, Commit, and Build Summary

- **Branch:** `gemini/lcqft-free-scalar` (branched from `ebddd998`)
- **Verified Lean Commit SHA:** `f0063387ac3abb270b5e23323ff16878bd1456aa`
- **Toolchain:** `leanprover/lean4:v4.37.0`
- **Touched Existing Files:** `0` (strictly new files only: 4 Lean modules + `PLAN_LCQFT_FREE_SCALAR.md` + `HANDOVER_LCQFT_FREE_SCALAR.md`)
- **Modules Added (7,905 total lines, 0 `sorry`, 0 extra axioms, 0 warnings under `lake build` with `-Dweak.linter.mathlibStandardSet=true`):**
  1. `PhysProof/Physics/QFT/LCQFTFreeScalar/WeylAlgebra.lean` (`1,562` lines)
  2. `PhysProof/Physics/QFT/LCQFTFreeScalar/GreenHyperbolicFunctor.lean` (`1,028` lines)
  3. `PhysProof/Physics/QFT/LCQFTFreeScalar/Minkowski2Wave.lean` (`1,511` lines)
  4. `PhysProof/Physics/QFT/LCQFTFreeScalar/Minkowski2LCQFT.lean` (`3,804` lines)
- **Final `lake build`:** `Build completed successfully (13452 jobs)` on `PhysProof.Physics.QFT.LCQFTFreeScalar.Minkowski2LCQFT` (transitively building all 4 modules with `0` errors and `0` warnings).

---

## 2. Architecture & Sign Conventions

- **Lorentzian metric signature:** `(-, +)` via `mink2Inner u v = -u.1 * v.1 + u.2 * v.2` on `(t, x) : ℝ × ℝ`, matching `TauCeti.Manifold.LorentzianMetric` and `BernalSanchezSplitting.lean`.
- **Wave operator convention:** `box2 φ (t, x) = ∂_t² φ - ∂_x² φ = 4 ∂_v ∂_u (φ ∘ fromNull)` in null coordinates `(u, v) = (t + x, t - x)` (`Minkowski2Wave.lean:22-25`), which equals `-□_g` in signature `(-, +)` (Bär–Ginoux–Pfäffle 2007, Def. 1.5.2, normally hyperbolic operator with principal symbol `-g^{μν} ξ_μ ξ_ν`).
- **Green's operators & causal propagator:**
  - `E_ret f` satisfies `box2 (E_ret f) = f` with `tsupport (E_ret f) ⊆ J⁺(tsupport f)`.
  - `E_adv f` satisfies `box2 (E_adv f) = f` with `tsupport (E_adv f) ⊆ J⁻(tsupport f)`.
  - `E_causal f = E_ret f - E_adv f` (opposite overall sign to `E⁻ - E⁺`; skew-symmetry, exactness `ker E = range PTest`, and nondegeneracy are invariant under sign reversal).
- **Weyl phase convention:** `weylPhase V x y = Complex.exp (-Complex.I * ((V.form x y / 2 : ℝ) : ℂ))`, giving `W(x) * W(y) = exp(-i/2 · σ(x, y)) • W(x + y)` and `W(x) * W(y) = exp(-i · σ(x, y)) • (W(y) * W(x))`.
- **Category relation to `PhysProof.Physics.QFT.Axioms.LCQFT`:**
  - `LCQFT.GlobHypSpacetime` carries only a topological space and causal preorder (no Lorentzian metric); `LCQFT.LocMorphism` need not preserve any metric (`exists_nonisometric_plane_locMorphism` gives an explicit nonlinear light-cone conformal diffeomorphism `sinhConformalEquiv` (`(u, v) ↦ (sinh u, v)`) as a self-`LocMorphism` of `ℝ^{1,1}` that fails to preserve `mink2Inner`).
  - Accordingly, `Minkowski2LCQFT.lean` builds the concrete locally covariant `C*`-QFT functor on the metric category `(Minkowski2Region, Minkowski2IsoMorphism)` of all open causally convex subsets of `ℝ^{1,1}` and orientation-, time-orientation-, and causal-order-preserving smooth isometric causally convex embeddings, while bridging its causal notions (`SpacelikeSeparated`, `IsCauchyMorphism`) directly into `LCQFT.GlobHypSpacetime` / `LCQFT.LocMorphism` and exhibiting `minkowski2SmoothSpacetime : SmoothGlobHypSpacetime.{0} 1` matching `mink2Inner` and `PlanePrecedes`.

---

## 3. Exact Lean Signatures of Proved Headline Definitions & Theorems

### 3.1 `WeylAlgebra.lean` — Abstract CCR / Weyl `C*`-Algebra Functor

```lean
structure SympHom (V : PresymplecticSpace.{u}) (W : PresymplecticSpace.{v}) where
  toLinearMap : V.carrier →ₗ[ℝ] W.carrier
  map_form : ∀ x y, W.form (toLinearMap x) (toLinearMap y) = V.form x y

theorem SympHom.injective_of_nondegenerate {V : SymplecticSpace.{u}} {W : PresymplecticSpace.{v}}
    (T : SympHom V.toPresymplecticSpace W) : Function.Injective T.toLinearMap

theorem WeylAlg.W_mul_W (x y : V.carrier) :
    W V x * W V y = weylPhase V x y • W V (x + y)

theorem WeylAlg.W_comm_phase (x y : V.carrier) :
    W V x * W V y = Complex.exp (-Complex.I * (V.form x y : ℂ)) • (W V y * W V x)

theorem WeylAlg.W_commute_iff (x y : V.carrier) :
    Commute (W V x) (W V y) ↔ ∃ k : ℤ, V.form x y = 2 * Real.pi * k

theorem WeylAlg.noncommutative_of_form_ne_zero {x y : V.carrier} (h : V.form x y ≠ 0) :
    ∃ a b : WeylAlg V, a * b ≠ b * a

theorem WeylCStar.regRep_injective (V : PresymplecticSpace.{u}) :
    Function.Injective (regRep V)

theorem WeylCStar.weylOp_mul (V : PresymplecticSpace.{u}) (s₁ s₂ : V.carrier) :
    weylOp V s₁ * weylOp V s₂ = weylPhase V s₁ s₂ • weylOp V (s₁ + s₂)

theorem WeylCStar.weylOp_commute_iff (V : PresymplecticSpace.{u}) (x y : V.carrier) :
    Commute (weylOp V x) (weylOp V y) ↔ ∃ k : ℤ, V.form x y = 2 * Real.pi * k

theorem WeylCStar.noncommutative_of_form_ne_zero {V : PresymplecticSpace.{u}} {x y : V.carrier}
    (h : V.form x y ≠ 0) : ∃ a b : alg V, a * b ≠ b * a

theorem WeylCStar.norm_regRep_map_eq {V : PresymplecticSpace.{u}} {W_sp : PresymplecticSpace.{v}}
    (T : SympHom V W_sp) (hT : Function.Injective T.toLinearMap) (a : WeylAlg V) :
    ‖regRep W_sp (WeylAlg.map T a)‖ = ‖regRep V a‖

theorem WeylCStar.map_isometry {V : PresymplecticSpace.{u}} {W_sp : PresymplecticSpace.{v}}
    (T : SympHom V W_sp) (hT : Function.Injective T.toLinearMap) :
    Isometry (map T hT)

theorem WeylCStar.map_isometry_same_univ {V W_sp : PresymplecticSpace.{u}}
    (T : SympHom V W_sp) (hT : Function.Injective T.toLinearMap) :
    Isometry (map T hT)

theorem WeylCStar.map_injective {V : PresymplecticSpace.{u}} {W_sp : PresymplecticSpace.{v}}
    (T : SympHom V W_sp) (hT : Function.Injective T.toLinearMap) :
    Function.Injective (map T hT)

theorem WeylCStar.map_id (V : PresymplecticSpace.{u}) (x : alg V) :
    map (SympHom.id V) Function.injective_id x = x

theorem WeylCStar.map_comp {U : PresymplecticSpace.{u}} {V : PresymplecticSpace.{v}}
    {W_sp : PresymplecticSpace.{w}}
    (g : SympHom V W_sp) (hg : Function.Injective g.toLinearMap)
    (f : SympHom U V) (hf : Function.Injective f.toLinearMap) (x : alg U) :
    map (g.comp f) (hg.comp hf) x = map g hg (map f hf x)

theorem WeylCStar.commute_of_sympOrthogonal {V₁ : PresymplecticSpace.{u}}
    {V₂ : PresymplecticSpace.{v}} {W_sp : PresymplecticSpace.{w}}
    (T₁ : SympHom V₁ W_sp) (hT₁ : Function.Injective T₁.toLinearMap)
    (T₂ : SympHom V₂ W_sp) (hT₂ : Function.Injective T₂.toLinearMap)
    (horth : ∀ x₁ x₂, W_sp.form (T₁.toLinearMap x₁) (T₂.toLinearMap x₂) = 0)
    (a₁ : alg V₁) (a₂ : alg V₂) :
    Commute (map T₁ hT₁ a₁) (map T₂ hT₂ a₂)

noncomputable def WeylCStar.equiv {V : PresymplecticSpace.{u}} {W_sp : PresymplecticSpace.{v}}
    (e : SympEquiv V W_sp) : alg V ≃⋆ₐ[ℂ] alg W_sp
```

### 3.2 `GreenHyperbolicFunctor.lean` — Abstract BFV Green-Hyperbolic Functor & Curved Interface

```lean
structure SmoothLocMorphism {n : ℕ} (M N : SmoothGlobHypSpacetime.{u} n)
structure SmoothLocCovCStarQFT (n : ℕ)  -- single universe u (algebra : SmoothGlobHypSpacetime.{u} n → Type u)
structure GreenHyperbolicSystem (M : GlobHypSpacetime.{u})
structure GreenHyperbolicMorphism {M N : GlobHypSpacetime.{u}}
    (GM : GreenHyperbolicSystem M) (GN : GreenHyperbolicSystem N)

theorem GreenHyperbolicSystem.eq_zero_of_P_eq_zero_of_future {u : G.SmoothFn} {K : Set M.carrier}
    (hK : IsCompact K) (hPu : G.P u = 0)
    (hsupp : tsupport (G.eval u) ⊆ causalFuture M K) : u = 0

theorem GreenHyperbolicSystem.E_ret_PTest (f : G.TestFn) : G.E_ret (G.PTest f) = G.toSmooth f

theorem GreenHyperbolicSystem.E_ret_unique (f : G.TestFn) {u : G.SmoothFn}
    (hPu : G.P u = G.toSmooth f)
    (hsupp : tsupport (G.eval u) ⊆ causalFuture M (tsupport (G.eval (G.toSmooth f)))) :
    u = G.E_ret f

theorem GreenHyperbolicSystem.E_adv_unique (f : G.TestFn) {u : G.SmoothFn}
    (hPu : G.P u = G.toSmooth f)
    (hsupp : tsupport (G.eval u) ⊆ causalPast M (tsupport (G.eval (G.toSmooth f)))) :
    u = G.E_adv f

theorem GreenHyperbolicSystem.pair_E_ret_eq_E_adv (f h : G.TestFn) :
    G.pair f (G.E_ret h) = G.pair h (G.E_adv f)

theorem GreenHyperbolicSystem.exact_ker_E (f : G.TestFn) :
    G.E f = 0 ↔ f ∈ LinearMap.range G.PTest

noncomputable def GreenHyperbolicSystem.symplecticSpace : SymplecticSpace.{u}

theorem GreenHyperbolicMorphism.pull_E_ret (ψ : GreenHyperbolicMorphism GM GN) (f : GM.TestFn) :
    ψ.pullSmooth (GN.E_ret (ψ.pushTest f)) = GM.E_ret f

theorem GreenHyperbolicMorphism.toSympHom_injective (ψ : GreenHyperbolicMorphism GM GN) :
    Function.Injective ψ.toSympHom.toLinearMap

theorem GreenHyperbolicMorphism.pushWeylCStar_id (GM : GreenHyperbolicSystem M) (a : GM.weylCStar) :
    (id GM).pushWeylCStar a = a

theorem GreenHyperbolicMorphism.pushWeylCStar_comp (ψ₂ : GreenHyperbolicMorphism GN GP)
    (ψ₁ : GreenHyperbolicMorphism GM GN) (a : GM.weylCStar) :
    (comp ψ₂ ψ₁).pushWeylCStar a = ψ₂.pushWeylCStar (ψ₁.pushWeylCStar a)

theorem GreenHyperbolicMorphism.pushWeylCStar_isometry (ψ : GreenHyperbolicMorphism GM GN) :
    Isometry ψ.pushWeylCStar

theorem GreenHyperbolicMorphism.einsteinCausality
    (ψ₁ : GreenHyperbolicMorphism G₁ GN) (ψ₂ : GreenHyperbolicMorphism G₂ GN)
    (hsep : SpacelikeSeparated M₁ M₂ N ψ₁.loc ψ₂.loc)
    (a₁ : G₁.weylCStar) (a₂ : G₂.weylCStar) :
    Commute (ψ₁.pushWeylCStar a₁) (ψ₂.pushWeylCStar a₂)

theorem GreenHyperbolicMorphism.timeSlice_of_cutoffs (ψ : GreenHyperbolicMorphism GM GN)
    (hcut : ∀ f : GN.TestFn, Nonempty (TemporalCutoffWitness ψ f)) :
    Function.Surjective ψ.pushWeylCStar
```

### 3.3 `Minkowski2Wave.lean` — Explicit (1+1)D Wave Equation & Green's Operators

```lean
theorem det_toNull : (toNull : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).det = -2

theorem integral_univ_eq_null (f : ℝ × ℝ → ℝ) :
    ∫ x : ℝ × ℝ, f x = (1 / 2 : ℝ) * ∫ q : ℝ × ℝ, f (fromNull q)

theorem box2_eq_four_dSecond_dFirst {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (q : ℝ × ℝ) :
    box2 φ (fromNull q) = 4 * dSecond (dFirst (φ ∘ fromNull)) q

theorem tsupport_E_ret_subset {f : ℝ × ℝ → ℝ} (hf : HasCompactSupport f) :
    tsupport (E_ret f) ⊆ planeCausalFuture (tsupport f)

theorem tsupport_E_adv_subset {f : ℝ × ℝ → ℝ} (hf : HasCompactSupport f) :
    tsupport (E_adv f) ⊆ planeCausalPast (tsupport f)

theorem contDiff_E_ret {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f) :
    ContDiff ℝ ∞ (E_ret f)

theorem contDiff_E_adv {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f) :
    ContDiff ℝ ∞ (E_adv f)

theorem box2_E_ret {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f) :
    box2 (E_ret f) = f

theorem box2_E_adv {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f) :
    box2 (E_adv f) = f

theorem integral_mul_box2 {f u : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hsupp : HasCompactSupport f) (hu : ContDiff ℝ ∞ u) :
    ∫ x : ℝ × ℝ, f x * box2 u x = ∫ x : ℝ × ℝ, box2 f x * u x

theorem eq_zero_of_forall_integral_mul_eq_zero {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {u : ℝ × ℝ → ℝ} (hu : ContinuousOn u U)
    (hzero : ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      ∫ x : ℝ × ℝ, f x * u x = 0) : ∀ x ∈ U, u x = 0

theorem exists_smooth_cutoff_on_compact_subset_open {K U : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (ρ : ℝ × ℝ → ℝ) (W : Set (ℝ × ℝ)),
      ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ tsupport ρ ⊆ U ∧
        IsOpen W ∧ K ⊆ W ∧ ∀ x ∈ W, ρ x = 1

theorem exists_nonzero_causal_pairing {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ f g : ℝ × ℝ → ℝ,
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧
      0 < ∫ x : ℝ × ℝ, g x * E_causal f x
```

### 3.4 `Minkowski2LCQFT.lean` — Concrete (1+1)D Free Massless Scalar LCQFT & Witnesses

```lean
noncomputable def regionGreenSystem (U : Minkowski2Region) :
    GreenHyperbolicSystem U.toGlobHypSpacetime

noncomputable def Minkowski2IsoMorphism.toGreenMorphism {U V : Minkowski2Region}
    (ψ : Minkowski2IsoMorphism U V) :
    GreenHyperbolicMorphism (regionGreenSystem U) (regionGreenSystem V)

theorem freeScalarPush_isometry {U V : Minkowski2Region} (ψ : Minkowski2IsoMorphism U V) :
    Isometry (freeScalarPush ψ)

theorem freeScalarPush_injective {U V : Minkowski2Region} (ψ : Minkowski2IsoMorphism U V) :
    Function.Injective (freeScalarPush ψ)

theorem freeScalarPush_id (U : Minkowski2Region) (a : freeScalarWeylCStar U) :
    freeScalarPush (Minkowski2IsoMorphism.id U) a = a

theorem freeScalarPush_comp {U V W : Minkowski2Region}
    (ψ₂ : Minkowski2IsoMorphism V W) (ψ₁ : Minkowski2IsoMorphism U V)
    (a : freeScalarWeylCStar U) :
    freeScalarPush (ψ₂.comp ψ₁) a = freeScalarPush ψ₂ (freeScalarPush ψ₁ a)

theorem freeScalar_weyl_mul (U : Minkowski2Region) (x y : (freeScalarSymp U).carrier) :
    WeylCStar.weylOp (freeScalarSymp U).toPresymplecticSpace x *
      WeylCStar.weylOp (freeScalarSymp U).toPresymplecticSpace y =
    weylPhase (freeScalarSymp U).toPresymplecticSpace x y •
      WeylCStar.weylOp (freeScalarSymp U).toPresymplecticSpace (x + y)

theorem freeScalar_einsteinCausality {U₁ U₂ V : Minkowski2Region}
    (ψ₁ : Minkowski2IsoMorphism U₁ V) (ψ₂ : Minkowski2IsoMorphism U₂ V)
    (hsep : SpacelikeSeparated U₁.toGlobHypSpacetime U₂.toGlobHypSpacetime
      V.toGlobHypSpacetime ψ₁.toLocMorphism ψ₂.toLocMorphism)
    (a₁ : freeScalarWeylCStar U₁) (a₂ : freeScalarWeylCStar U₂) :
    Commute (freeScalarPush ψ₁ a₁) (freeScalarPush ψ₂ a₂)

theorem freeScalar_noncommutative_of_nonempty (U : Minkowski2Region) (hne : U.carrier.Nonempty) :
    ∃ a b : freeScalarWeylCStar U, ¬ Commute a b

theorem freeScalar_timeSlice {U V : Minkowski2Region} (ψ : Minkowski2IsoMorphism U V)
    (hCauchy : IsCauchyMorphism U.toGlobHypSpacetime V.toGlobHypSpacetime ψ.toLocMorphism) :
    Function.Surjective (freeScalarPush ψ)

noncomputable def freeScalarTimeSliceEquiv {U V : Minkowski2Region}
    (ψ : Minkowski2IsoMorphism U V)
    (hCauchy : IsCauchyMorphism U.toGlobHypSpacetime V.toGlobHypSpacetime ψ.toLocMorphism) :
    freeScalarWeylCStar U ≃⋆ₐ[ℂ] freeScalarWeylCStar V

theorem timeSlabUnit_isCauchy :
    IsCauchyMorphism timeSlabUnit.toGlobHypSpacetime fullPlane.toGlobHypSpacetime
      (regionIncl (U := timeSlabUnit) (V := fullPlane) (subset_univ _)).toLocMorphism

theorem timeSlabUnit_surjective :
    Function.Surjective
      (freeScalarPush (regionIncl (U := timeSlabUnit) (V := fullPlane) (subset_univ _)))

theorem spacelikeDiamonds_separated :
    SpacelikeSeparated unitDiamond.toGlobHypSpacetime rightDiamond.toGlobHypSpacetime
      fullPlane.toGlobHypSpacetime
      (regionIncl (U := unitDiamond) (V := fullPlane) (subset_univ _)).toLocMorphism
      (regionIncl (U := rightDiamond) (V := fullPlane) (subset_univ _)).toLocMorphism

theorem spacelikeDiamonds_commute (a₁ : freeScalarWeylCStar unitDiamond)
    (a₂ : freeScalarWeylCStar rightDiamond) :
    Commute
      (freeScalarPush (regionIncl (U := unitDiamond) (V := fullPlane) (subset_univ _)) a₁)
      (freeScalarPush (regionIncl (U := rightDiamond) (V := fullPlane) (subset_univ _)) a₂)

theorem unitDiamond_not_surjective :
    ¬ Function.Surjective
      (freeScalarPush (regionIncl (U := unitDiamond) (V := fullPlane) (subset_univ _)))

theorem unitDiamond_not_cauchy :
    ¬ IsCauchyMorphism unitDiamond.toGlobHypSpacetime fullPlane.toGlobHypSpacetime
      (regionIncl (U := unitDiamond) (V := fullPlane) (subset_univ _)).toLocMorphism

noncomputable def sinhConformalAut :
    freeScalarWeylCStar fullPlane ≃⋆ₐ[ℂ] freeScalarWeylCStar fullPlane

noncomputable def minkowski2SmoothSpacetime : SmoothGlobHypSpacetime.{0} 1

theorem minkowski2SmoothSpacetime_metric_apply (x : EuclideanSpace ℝ (Fin 2))
    (v w : TangentSpace (𝓡 2) x) :
    minkowski2SmoothSpacetime.metric x v w =
      mink2Inner ((NormedSpace.fromTangentSpace x v) 0, (NormedSpace.fromTangentSpace x v) 1)
        ((NormedSpace.fromTangentSpace x w) 0, (NormedSpace.fromTangentSpace x w) 1)

theorem minkowski2SmoothSpacetime_causalLe_iff (x y : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.Manifold.CausalLe minkowski2SmoothSpacetime.timeOrientation x y ↔
      PlanePrecedes (x 0, x 1) (y 0, y 1)

theorem exists_nonisometric_plane_locMorphism :
    ∃ f : LocMorphism fullPlane.toGlobHypSpacetime fullPlane.toGlobHypSpacetime,
      ∃ x y : ℝ × ℝ,
        mink2Inner ((f.map ⟨x, trivial⟩).val - (f.map ⟨y, trivial⟩).val)
          ((f.map ⟨x, trivial⟩).val - (f.map ⟨y, trivial⟩).val) ≠
        mink2Inner (x - y) (x - y)
```

---

## 4. Verbatim Gate, Ratchet, Hygiene & `#print axioms` Outputs

### 4.1 RootGates 11-Linter Check & `#ratchet_simp_and_mathlib_instances` Delta (Exit 0)

Ran `#lint only vacuousDecl sorryInDef barePropField impossibleInstance synTaut checkUnivs universeBumpWitness tierZeroHygiene unusedPhysicsHyp unusedPhysicsDataBinder partialDomainJunk in PhysProof.Physics.QFT.LCQFTFreeScalar` together with exact module-entry inspection of `Lean.Meta.simpExtension` and `Lean.Meta.instanceExtension`:

```text
-- Found 0 errors in 572 declarations (plus 593 automatically generated ones) in PhysProof.Physics.QFT.LCQFTFreeScalar with 11 linters


-- All linting checks passed!
PhysProof.Physics.QFT.LCQFTFreeScalar.WeylAlgebra: globalSimp=0 [] | scopedSimp=10 | globalMathlibInst=0 [] | scopedInst=15
PhysProof.Physics.QFT.LCQFTFreeScalar.GreenHyperbolicFunctor: globalSimp=0 [] | scopedSimp=5 | globalMathlibInst=0 [] | scopedInst=1
PhysProof.Physics.QFT.LCQFTFreeScalar.Minkowski2Wave: globalSimp=0 [] | scopedSimp=4 | globalMathlibInst=0 [] | scopedInst=0
PhysProof.Physics.QFT.LCQFTFreeScalar.Minkowski2LCQFT: globalSimp=0 [] | scopedSimp=1 | globalMathlibInst=0 [] | scopedInst=0
```

- **Global `simp` additions:** `0` (`globalSimp = 0` on all 4 modules; all 13 `structure`s carry `set_option genSizeOfSpec false in` and `set_option genInjectivity false in`, and all 20 user simp lemmas are `@[scoped simp]`).
- **Global Mathlib instances added:** `0` (`globalMathlibInst = 0` on all 4 modules; all 16 Mathlib class instances on `WeylAlg` / `WeylCStar.alg` / `weylCStar` are `scoped instance`).
- **`partialDomainJunk` findings:** `0`.
- **RootGates 10 `#lint only` linters:** `0` errors across `572` declarations + `593` auto-generated declarations.

### 4.2 Verbatim `check_lean_hygiene.py` Output

```text
Lean hygiene gate FAILED: 4 violation(s) across 4 project .lean files (337 protected Apache files) in 0.23s:
  [barrel_completeness] 4 finding(s):
    - PhysProof/All.lean: orphaned module on disk missing from All.lean or Validation/Shards/*Gates.lean (`PhysProof.Physics.QFT.LCQFTFreeScalar.GreenHyperbolicFunctor` — would bypass root gates!)
    - PhysProof/All.lean: orphaned module on disk missing from All.lean or Validation/Shards/*Gates.lean (`PhysProof.Physics.QFT.LCQFTFreeScalar.Minkowski2LCQFT` — would bypass root gates!)
    - PhysProof/All.lean: orphaned module on disk missing from All.lean or Validation/Shards/*Gates.lean (`PhysProof.Physics.QFT.LCQFTFreeScalar.Minkowski2Wave` — would bypass root gates!)
    - PhysProof/All.lean: orphaned module on disk missing from All.lean or Validation/Shards/*Gates.lean (`PhysProof.Physics.QFT.LCQFTFreeScalar.WeylAlgebra` — would bypass root gates!)
```

- **0 per-file hygiene violations** (headers, line/length discipline, zero `--` narration comments, zero stray docstrings, zero escape hatches, zero `native_decide`). The 4 `[barrel_completeness]` lines clear automatically once the 4 `import` lines in Section 8.1 are added to `PhysProof/All.lean` at integration time.

### 4.3 Verbatim `#print axioms` Output (All 71 `assert_pure_kernel` Declarations)

Every one of the 71 `assert_pure_kernel` declarations depends strictly on `[propext, Classical.choice, Quot.sound]` (`0` project axioms, `0` `sorryAx`, `0` `Lean.ofReduceBool`):

```text
'PhysProof.LCQFT.FreeScalar.SympHom.injective_of_nondegenerate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.LCQFT.FreeScalar.WeylAlg.W_mul_W' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.LCQFT.FreeScalar.WeylAlg.W_comm_phase' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.LCQFT.FreeScalar.WeylAlg.W_commute_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.LCQFT.FreeScalar.WeylAlg.noncommutative_of_form_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.LCQFT.FreeScalar.WeylAlg.map_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.LCQFT.FreeScalar.WeylAlg.commute_of_sympOrthogonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.LCQFT.FreeScalar.WeylCStar.regRep_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.LCQFT.FreeScalar.WeylCStar.weylOp_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.LCQFT.FreeScalar.WeylCStar.weylOp_commute_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.LCQFT.FreeScalar.WeylCStar.noncommutative_of_form_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.LCQFT.FreeScalar.WeylCStar.norm_regRep_map_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.LCQFT.FreeScalar.WeylCStar.map_isometry' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.LCQFT.FreeScalar.WeylCStar.map_isometry_same_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.LCQFT.FreeScalar.WeylCStar.map_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.LCQFT.FreeScalar.WeylCStar.map_id' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.LCQFT.FreeScalar.WeylCStar.map_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.LCQFT.FreeScalar.WeylCStar.commute_of_sympOrthogonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.LCQFT.FreeScalar.WeylCStar.equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.LCQFT.SmoothGlobHypSpacetime.toGlobHypSpacetime' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.LCQFT.SmoothLocMorphism.comp' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.LCQFT.FreeScalar.GreenHyperbolicSystem.eq_zero_of_P_eq_zero_of_future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.LCQFT.FreeScalar.GreenHyperbolicSystem.E_ret_PTest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.LCQFT.FreeScalar.GreenHyperbolicSystem.pair_E_ret_eq_E_adv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.LCQFT.FreeScalar.GreenHyperbolicSystem.exact_ker_E' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.LCQFT.FreeScalar.GreenHyperbolicSystem.symplecticSpace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.LCQFT.FreeScalar.GreenHyperbolicMorphism.pull_E_ret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.LCQFT.FreeScalar.GreenHyperbolicMorphism.toSympHom_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.LCQFT.FreeScalar.GreenHyperbolicMorphism.pushWeylCStar_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.LCQFT.FreeScalar.GreenHyperbolicMorphism.pushWeylCStar_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.LCQFT.FreeScalar.GreenHyperbolicMorphism.pushWeylCStar_isometry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.LCQFT.FreeScalar.GreenHyperbolicMorphism.einsteinCausality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.LCQFT.FreeScalar.GreenHyperbolicSystem.E_ret_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.LCQFT.FreeScalar.GreenHyperbolicSystem.E_adv_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.LCQFT.FreeScalar.GreenHyperbolicMorphism.TemporalCutoffWitness.ofSmoothCutoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.LCQFT.FreeScalar.GreenHyperbolicMorphism.timeSlice_of_cutoffs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.LCQFT.FreeScalar.Minkowski2.det_toNull' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.LCQFT.FreeScalar.Minkowski2.integral_univ_eq_null' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.LCQFT.FreeScalar.Minkowski2.box2_eq_four_dSecond_dFirst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.LCQFT.FreeScalar.Minkowski2.tsupport_E_ret_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.LCQFT.FreeScalar.Minkowski2.tsupport_E_adv_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.LCQFT.FreeScalar.Minkowski2.contDiff_E_ret' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.LCQFT.FreeScalar.Minkowski2.contDiff_E_adv' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.LCQFT.FreeScalar.Minkowski2.box2_E_ret' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.LCQFT.FreeScalar.Minkowski2.box2_E_adv' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.LCQFT.FreeScalar.Minkowski2.integral_mul_box2' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.LCQFT.FreeScalar.Minkowski2.eq_zero_of_forall_integral_mul_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.LCQFT.FreeScalar.Minkowski2.exists_smooth_cutoff_on_compact_subset_open' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.LCQFT.FreeScalar.Minkowski2.exists_nonzero_causal_pairing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.LCQFT.FreeScalar.Minkowski2.regionGreenSystem' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.LCQFT.FreeScalar.Minkowski2.Minkowski2IsoMorphism.toGreenMorphism' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.LCQFT.FreeScalar.Minkowski2.freeScalarPush_id' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.LCQFT.FreeScalar.Minkowski2.freeScalarPush_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.LCQFT.FreeScalar.Minkowski2.freeScalarPush_isometry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.LCQFT.FreeScalar.Minkowski2.freeScalarPush_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.LCQFT.FreeScalar.Minkowski2.freeScalar_weyl_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.LCQFT.FreeScalar.Minkowski2.freeScalar_einsteinCausality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.LCQFT.FreeScalar.Minkowski2.freeScalar_noncommutative_of_nonempty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.LCQFT.FreeScalar.Minkowski2.freeScalar_timeSlice' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.LCQFT.FreeScalar.Minkowski2.freeScalarTimeSliceEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.LCQFT.FreeScalar.Minkowski2.timeSlabUnit_isCauchy' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.LCQFT.FreeScalar.Minkowski2.timeSlabUnit_surjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.LCQFT.FreeScalar.Minkowski2.spacelikeDiamonds_separated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.LCQFT.FreeScalar.Minkowski2.spacelikeDiamonds_commute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.LCQFT.FreeScalar.Minkowski2.unitDiamond_not_surjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.LCQFT.FreeScalar.Minkowski2.unitDiamond_not_cauchy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.LCQFT.FreeScalar.Minkowski2.sinhConformalAut' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.LCQFT.FreeScalar.Minkowski2.minkowski2SmoothSpacetime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.LCQFT.FreeScalar.Minkowski2.minkowski2SmoothSpacetime_metric_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.LCQFT.FreeScalar.Minkowski2.minkowski2SmoothSpacetime_causalLe_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.LCQFT.FreeScalar.Minkowski2.exists_nonisometric_plane_locMorphism' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### 4.4 Verbatim `#probe_headline_premises` & `TagRegistry` Witness Verification (Exit 0)

Ran a read-only `lake env lean --stdin` integration probe importing `PhysProof.Validation.TagRegistry` plus the 3 headline modules with the exact Section 8.2/8.3 `headline_scope`, `add_to_phys_tag`, 10 `register_nontrivial_witness`, and `assert_premises_not_refutable` entries, followed by `#probe_headline_premises`, `assert_headline_premises_witnessed`, and all 11 RootGates linters on the 9 witness helper declarations:

```text
246 headlines probed: 0 refutable, 0 bumped-universe, 163/163 project premise heads witnessed
-- Found 0 errors in 9 declarations (plus 3 automatically generated ones) in the current file with 11 linters
-- All linting checks passed!
```

---

## 5. Blind Adversarial Review Summary & Resolutions

A fresh independent reviewer (`Gemini Neon (XHigh)`) inspected all 4 modules, `LCQFT.lean`, `#print axioms`, premise satisfiability (`assert_premises_not_refutable` on 16 headline theorems — all 16 passed), RootGates linters, `#ratchet_simp_and_mathlib_instances`, and BFV (2003) fidelity without persuasion.

- **Verdict on pre-polish commit (`789a2b37`):** `PASS WITH RESERVATIONS` (**0 Critical**, 4 Major, 3 Minor).
- **Soundness / non-vacuity checks confirmed by reviewer:**
  - `0` soundness bugs, `0` vacuous hypotheses, `0` non-standard axioms across all constants, `0` `partialDomainJunk`, `0` escape hatches.
  - Confirmed algebras are genuinely non-abelian (`freeScalar_noncommutative_of_nonempty`, `exists_nonzero_causal_pairing`), Einstein causality is non-vacuous (`spacelikeDiamonds_separated` + `spacelikeDiamonds_commute`), and time-slice is non-vacuous and sharp (`timeSlabUnit_isCauchy`/`surjective` vs `unitDiamond_not_cauchy`/`not_surjective`).

| Finding | Severity | Resolution in Commit `84641490` |
|---|---|---|
| `checkUnivs` linter failure on `SmoothLocCovCStarQFT.{u, v}` (two universe params on `algebra : SmoothGlobHypSpacetime.{u} n → Type v`) | Major | **Fixed:** Collapsed `SmoothLocCovCStarQFT (n : ℕ)` to single universe `u` (`algebra : SmoothGlobHypSpacetime.{u} n → Type u`). All 11 RootGates linters now report `0` errors. |
| `#ratchet_simp_and_mathlib_instances` breach (`+20` user simp, `+46` total simp including auto-generated `sizeOf_spec`/`injEq`, `+10` global Mathlib instances) | Major | **Fixed:** Added `set_option genSizeOfSpec false in` and `set_option genInjectivity false in` to all 13 `structure`s, moved all 20 `@[simp]` to `@[scoped simp]`, converted all 16 Mathlib instances to `scoped instance` (and `alg_isClosed` to `theorem`). Verified `globalSimp = 0` and `globalMathlibInst = 0` across all 4 modules. |
| Missing `PhysProof/All.lean` registration (`barrel_completeness`) | Major | **Deferred to merge by branch rule:** Existing files are off-limits on this branch; exact 4 `import` lines provided in Section 8.1. |
| Scope clarity: `SmoothLocCovCStarQFT` uninstantiated; `SmoothGlobHypSpacetime`/`SmoothLocMorphism` omit spacetime orientation vs BFV §2.1; `minkowski2SmoothSpacetime` not wired to `freeScalarWeylCStar` or `IsSmoothCauchyMorphism` | Major | **Documented transparently:** Stated explicitly in Section 6 (What Is NOT Covered) and all per-module dossier texts; never overclaimed. |
| Wave operator sign convention (`box2 = ∂_t² - ∂_x² = -□_g` in signature `(-, +)`, `E = E_ret - E_adv`) | Minor | **Documented explicitly** in Section 2 and all dossier/journal texts (Bär–Ginoux–Pfäffle 2007 convention). |
| 42 `mathlibStandardSet` warnings in `Minkowski2LCQFT.lean` (37 `longLine`, 4 `longDeclaration`, 1 `openClassical`) | Minor | **Fixed:** Removed `Classical` from `open scoped`, refactored all 4 long declarations into private helpers, wrapped all lines ≤ 100 chars. `lake build` now emits `0` warnings across all 4 files. |
| Uniqueness of `E_ret` / `E_adv` implicit inside `eq_zero_of_P_eq_zero_of_future` | Minor | **Fixed:** Added explicit `GreenHyperbolicSystem.E_ret_unique`, `GreenHyperbolicSystem.E_adv_unique`, and `assert_pure_kernel` checks. |

A **Second Adversarial Audit** then checked integration readiness against `RootGates.lean`, `#probe_headline_premises`, `verify_dossiers.py` (Gates 5, 18b, 22, 24), `chronicle_build.py`, and factual parity with the Lean source. All 9 findings were resolved in commit `f0063387` and this handover:
1. Added single-universe corollary `WeylCStar.map_isometry_same_univ` (`assert_pure_kernel` + `assert_no_sorry`) and re-targeted §§8.2–8.4 so `#probe_headline_premises` reports `0 bumped-universe`.
2. Added all 10 `register_nontrivial_witness` entries and `assert_premises_not_refutable` checks in §8.2; verified via read-only `lean --stdin` against `TagRegistry.lean` (`246 headlines probed: 0 refutable, 0 bumped-universe, 163/163 project premise heads witnessed`).
3. Added explicit `RootGates.lean` `#guard_msgs` delta notes in §8.6 (`globalSimp = +0`, `globalMathlibInst = +0`, `scopedSimp: 14 → 34`, `scopedInst: 69 → 85`, declaration counts, and `#probe_headline_premises`).
4. Rewrote all 4 §7.2 module dossier summaries with exact `plain_thesis`, `formal_envelope`, and `proof_engine` keys (`67–76` words, all `<= 82`), explicit `"if"`/`"assuming"` hypotheses, zero Gate-24 dangling words, and full declaration names (zero Gate-18b slash-abbreviated suffixes).
5. Corrected null coordinates to `(u, v) = (t + x, t - x)`, corrected `exists_nonisometric_plane_locMorphism` to `sinhConformalEquiv` (`(u, v) ↦ (sinh u, v)`), simplified §7.1 `feed.title`/`feed.text` to non-specialist prose, and scrubbed local harness references from `PLAN_LCQFT_FREE_SCALAR.md`.

---

## 6. Honest Accounting: What IS Proved vs. What Is NOT Covered / Still Missing

### What IS Proved (Zero `sorry`, Zero Extra Axioms)
1. **General CCR / Weyl `C*`-algebra functor (`WeylAlgebra.lean`):**
   - Exact algebraic Weyl `*-algebra` `WeylAlg V` over any presymplectic real vector space `(V, σ)` with `W(x) * W(y) = exp(-i/2 · σ(x, y)) • W(x + y)`, `W(x)* = W(-x)`, exact commutation characterization `Commute (W x) (W y) ↔ ∃ k : ℤ, σ(x, y) = 2πk`, and non-commutativity whenever `σ ≠ 0`.
   - Faithful regular `*-representation` on `ℓ²(V)` (`regRep_injective`), `C*`-algebra closure `WeylCStar.alg V`, isometric functoriality `WeylCStar.map` for injective symplectic maps (`norm_regRep_map_eq`, `map_isometry`, `map_isometry_same_univ`, `map_id`, `map_comp`), `C*`-isomorphisms `WeylCStar.equiv` for symplectic equivalences, and Einstein-locality commutation `commute_of_sympOrthogonal` for `σ`-orthogonal subalgebras.
2. **Abstract BFV Green-hyperbolic quantization functor (`GreenHyperbolicFunctor.lean`):**
   - Given a `GreenHyperbolicSystem M` on any `GlobHypSpacetime M`, proves uniqueness of `E_ret` and `E_adv` (`E_ret_unique`, `E_adv_unique`), `E_ret (PTest f) = toSmooth f`, formal adjoint duality `pair f (E_ret h) = pair h (E_adv f)`, skew-symmetry of `E = E_ret - E_adv`, exactness `ker E = range PTest`, and nondegeneracy of the quotient symplectic space `TestFn / range PTest`.
   - For any `GreenHyperbolicMorphism`, proves naturality `pull_E_ret`, injectivity of the induced symplectic map, isometric `C*`-functoriality (`pushWeylCStar_id`, `pushWeylCStar_comp`, `pushWeylCStar_isometry`), Einstein causality (`einsteinCausality`) from `SpacelikeSeparated`, and the BFV time-slice surjectivity criterion (`TemporalCutoffWitness.ofSmoothCutoff`, `timeSlice_of_cutoffs`).
3. **Explicit (1+1)D massless Klein–Gordon PDE & Green's operators (`Minkowski2Wave.lean`):**
   - Null-coordinate change of variables (`det_toNull`, `integral_univ_eq_null`), factorization `box2 φ = 4 ∂_v ∂_u (φ ∘ fromNull)`, explicit double-integral retarded and advanced Green's operators `E_ret` and `E_adv`, full `C^∞` regularity (`contDiff_E_ret`, `contDiff_E_adv`), causal support bounds (`tsupport_E_ret_subset`, `tsupport_E_adv_subset`), PDE inversion (`box2_E_ret`, `box2_E_adv`), formal self-adjointness (`integral_mul_box2`), fundamental lemma of the calculus of variations (`eq_zero_of_forall_integral_mul_eq_zero`), smooth compact-in-open cutoffs, and an explicit witness of positive causal pairing on every nonempty open set (`exists_nonzero_causal_pairing`).
4. **Full (1+1)D Free Massless Scalar Locally Covariant `C*`-QFT (`Minkowski2LCQFT.lean`):**
   - Concrete `GreenHyperbolicSystem` for every open causally convex subset `U` of `ℝ^{1,1}` (`regionGreenSystem`), and `GreenHyperbolicMorphism` for every `Minkowski2IsoMorphism U V` (orientation-, time-orientation-, and causal-order-preserving smooth isometric causally convex embedding, including boosts, translations, and inclusions).
   - Full locally covariant `C*`-functoriality (`freeScalarPush_id`, `freeScalarPush_comp`, `freeScalarPush_isometry`, `freeScalarPush_injective`), exact Weyl relations (`freeScalar_weyl_mul`), non-commutativity on every nonempty region (`freeScalar_noncommutative_of_nonempty`), Einstein causality (`freeScalar_einsteinCausality`), and the unrestricted time-slice axiom (`freeScalar_timeSlice`, `freeScalarTimeSliceEquiv`) proved directly from `IsCauchyMorphism` via an explicit smooth temporal partition of unity.
   - Sharpness and non-vacuity witnesses: unit time slab is Cauchy and surjective (`timeSlabUnit_isCauchy`, `timeSlabUnit_surjective`), two spacelike diamonds are separated and commute (`spacelikeDiamonds_separated`, `spacelikeDiamonds_commute`), the unit diamond fails surjectivity and is not Cauchy (`unitDiamond_not_surjective`, `unitDiamond_not_cauchy`), plus a non-isometric conformal `C*`-automorphism (`sinhConformalAut`) demonstrating 2D massless Weyl invariance.
   - Smooth manifold bridge witness: `minkowski2SmoothSpacetime : SmoothGlobHypSpacetime.{0} 1` matching `mink2Inner` and `PlanePrecedes`, and `exists_nonisometric_plane_locMorphism` illustrating why `LCQFT.LocMorphism` (which lacks a metric) cannot preserve wave-equation dynamics.

### What Is NOT Covered / Still Missing
1. **Curved-spacetime PDE existence of Green's operators & abstract `GreenHyperbolicSystem` interface:** `GreenHyperbolicSystem` is an abstract interface on `GlobHypSpacetime` (topology plus causal order) whose operator `P` is not tied to a metric wave operator; for general curved globally hyperbolic spacetimes `(M, g)`, existence of `E_ret` and `E_adv` for `□_g + m² + ξR` (Bär–Ginoux–Pfäffle 2007, Ch. 3, via Hadamard parametrix and energy estimates) is **bundled** as fields of `GreenHyperbolicSystem` rather than constructed from curved-manifold hyperbolic PDE theory. Only flat `(1+1)D` Minkowski regions have explicit zero-axiom PDE proofs.
2. **Higher dimensions (`(3+1)D` and general `(n+1)D`):** Higher-dimensional retarded/advanced Green's operators are distributions supported on lightcones (not locally integrable pointwise kernels in `3+1D`) and are not constructed here.
3. **`SmoothLocCovCStarQFT` has no instance (concrete theory lives on `Minkowski2Region`):** `SmoothLocCovCStarQFT` in `GreenHyperbolicFunctor.lean` is only defined as an interface for general curved smooth globally hyperbolic spacetimes and has **no instance**; the concrete theory lives on `Minkowski2Region` with its smooth isometric causally convex embeddings (`Minkowski2IsoMorphism`). Instantiating `SmoothLocCovCStarQFT` requires curved-spacetime Green's operator existence on all objects of `SmoothGlobHypSpacetime n`. In addition, `SmoothGlobHypSpacetime` / `SmoothLocMorphism` do not yet carry a spacetime orientation bundle (unlike BFV 2003 §2.1 and unlike `Minkowski2IsoMorphism.orientPreserving`).
4. **Full manifold wiring of `minkowski2SmoothSpacetime`:** `minkowski2SmoothSpacetime` proves agreement of its metric with `mink2Inner` and of `TauCeti.Manifold.CausalLe` with `PlanePrecedes`, but is not wired directly into `freeScalarWeylCStar` or `IsSmoothCauchyMorphism`, and `TauCeti.Manifold.IsCauchySurface` is not yet formally equated with `LCQFT.IsCauchySet`.
5. **No instantiation of `LCQFT.LocCovQFTTheory`:** Because `LCQFT.GlobHypSpacetime` carries no Lorentzian metric (including discrete spaces such as `integerLine`) and `LCQFT.LocMorphism` allows non-isometric light-cone conformal diffeomorphisms (`exists_nonisometric_plane_locMorphism`), the wave-equation scalar field cannot faithfully live on metricless `LCQFT.LocCovQFTTheory`.
6. **Slawny universality / simplicity of the Weyl `C*`-algebra:** `WeylCStar.alg V` is constructed concretely as the `C*`-closure of the regular representation on `ℓ²(V)` (which yields faithful isometric functoriality directly), without proving Slawny's uniqueness theorem that every nondegenerate CCR representation generates an isomorphic `C*`-algebra.
7. **States, representations, and observables beyond Weyl algebras:** Quasi-free / Hadamard states, GNS representations, the stress-energy tensor, Wick polynomials, massive fields (`m > 0`), and interacting theories are not included.

---

## 7. Chronicle Journal Entry Draft & Per-Module Dossier Page Texts

### 7.1 `chronicle/milestones.json` Draft (Validated via `chronicle_build.validate_chronicle_source`)

> Note for integrator: replace the placeholder `commits.physproof` / `commits.physproof_live`, `pp_tags` (after running `physproof-coord claim-pp --count 3`), `date_utc`, `worker_rev`, and `metrics`/`deltas` with the live merge values at landing time.

```json
{
  "id": "lcqft-free-massless-scalar",
  "short_label": "Free scalar field in 1+1D LCQFT",
  "date_utc": "2026-12-27T00:25:00Z",
  "title": "A free massless scalar field as a locally covariant quantum field theory in flat 1+1D spacetime",
  "summary": "Four new Lean modules formalize the Brunetti-Fredenhagen-Verch quantization of a free massless scalar field in flat 1+1D spacetime without extra axioms or sorrys. First, any real presymplectic vector space yields a Weyl C*-algebra via the regular representation on l^2, non-abelian if the form is nonzero, functorially and isometrically under injective symplectic maps, with commuting subalgebras for symplectically orthogonal subspaces. Second, GreenHyperbolicSystem is an abstract interface on GlobHypSpacetime (topology plus causal order) whose operator P is not tied to a metric wave operator; any object equipped with bundled retarded and advanced Green's operators gives a functor to Weyl C*-algebras satisfying Einstein causality and, whenever smooth temporal cutoffs exist, the time-slice axiom. Third, SmoothLocCovCStarQFT is only defined and has no instance; the concrete theory lives on Minkowski2Region (every open causally convex region of flat 1+1D Minkowski spacetime) with its smooth isometric causally convex embeddings (Minkowski2IsoMorphism), where the retarded and advanced Green's operators for d_t^2 - d_x^2 are constructed explicitly in null coordinates and proved smooth, causally supported, formally self-adjoint, and nondegenerate. This concrete flat 1+1D locally covariant C*-QFT satisfies functoriality, non-commutativity on every nonempty region, Einstein causality, and the unrestricted time-slice axiom, together with sharp concrete witnesses (a surjective unit time slab, commuting spacelike diamonds, a non-surjective unit diamond, and a conformal C*-automorphism). General curved-spacetime PDE existence of Green's operators, an instance of SmoothLocCovCStarQFT, higher dimensions, Slawny uniqueness, and Hadamard states are not proved.",
  "commits": {
    "physproof": "f0063387ac3abb270b5e23323ff16878bd1456aa",
    "physproof_system": "c6d328975abadedabcbec203c563f55ad07be1d2",
    "physproof_live": "990107ae387d6f61ee97d7ab8094073b163454ae"
  },
  "toolchain": "leanprover/lean4:v4.37.0",
  "worker_rev": "0.19.81",
  "audit_verdict": {
    "status": "PASS",
    "lean_audit": "All four modules build cleanly on stock Lean v4.37.0 with zero warnings, zero errors across all eleven root linters (572 declarations plus 593 auto-generated ones), zero additions to the global simp or global Mathlib instance ratchets, and 0 refutable / 0 bumped-universe / 163/163 witnessed premise heads under #probe_headline_premises. Two independent adversarial audits inspected all four modules, RootGates compatibility, and dossier/chronicle gates; all actionable findings were fixed and rebuilt. No person outside the project has reviewed the statements.",
    "escape_hatches": 0,
    "print_axioms": "All 71 assert_pure_kernel declarations depend only on propext, Classical.choice, and Quot.sound, with zero project axioms and zero sorry."
  },
  "metrics": {
    "dual_b3_e3": 2,
    "b3_edges": 19,
    "e3_modules": 33,
    "e3_witnesses": 659,
    "whole_headlines": 142,
    "deep_dossiers": 1920,
    "live_axioms": 59,
    "vendored_axioms": 0,
    "native_decide": 0,
    "unused_physics_hyp": 4,
    "val_404_dois": 0,
    "wasm_proofs": 146
  },
  "deltas": {
    "dual_b3_e3": 0,
    "b3_edges": 0,
    "e3_modules": 0,
    "e3_witnesses": 0,
    "whole_headlines": 0,
    "deep_dossiers": 4,
    "live_axioms": 0,
    "vendored_axioms": 0,
    "native_decide": 0,
    "unused_physics_hyp": 0,
    "val_404_dois": 0,
    "wasm_proofs": 0
  },
  "touched_modules": {
    "added": [
      "PhysProof.Physics.QFT.LCQFTFreeScalar.GreenHyperbolicFunctor",
      "PhysProof.Physics.QFT.LCQFTFreeScalar.Minkowski2LCQFT",
      "PhysProof.Physics.QFT.LCQFTFreeScalar.Minkowski2Wave",
      "PhysProof.Physics.QFT.LCQFTFreeScalar.WeylAlgebra"
    ],
    "b3_promoted": [],
    "e3_promoted": [],
    "dual_b3_e3": [],
    "refactored_or_repaired": [],
    "root_gates": []
  },
  "pp_tags": [
    "PP-9991",
    "PP-9992",
    "PP-9993"
  ],
  "rtl_blocks": [],
  "eb_migrations": [],
  "adversarial_audit_catches": [
    {
      "id": "LCQFT-SCALAR-01",
      "title": "Extra universe parameter on curved LCQFT interface",
      "module": "PhysProof.Physics.QFT.LCQFTFreeScalar.GreenHyperbolicFunctor",
      "severity": "medium",
      "caught_before_merge": true,
      "rejected_shortcut": "Leaving SmoothLocCovCStarQFT with two universe variables (u, v) instead of a single universe u.",
      "kernel_fix": "Collapsed SmoothLocCovCStarQFT to a single universe u; checkUnivs passes with zero errors."
    },
    {
      "id": "LCQFT-SCALAR-02",
      "title": "Global simp and Mathlib instance ratchet overflow",
      "module": "PhysProof.Physics.QFT.LCQFTFreeScalar.WeylAlgebra",
      "severity": "high",
      "caught_before_merge": true,
      "rejected_shortcut": "Exporting global @[simp] lemmas, auto-generated structure sizeOf_spec/injEq simp lemmas, and global Mathlib instances on Weyl algebras.",
      "kernel_fix": "Disabled genSizeOfSpec and genInjectivity on all thirteen structures and scoped every simp lemma and Mathlib instance, achieving zero global simp and zero global Mathlib instance additions."
    },
    {
      "id": "LCQFT-SCALAR-03",
      "title": "Bumped universe parameter on multi-universe WeylCStar.map_isometry headline",
      "module": "PhysProof.Physics.QFT.LCQFTFreeScalar.WeylAlgebra",
      "severity": "medium",
      "caught_before_merge": true,
      "rejected_shortcut": "Tagging two-universe WeylCStar.map_isometry directly as a PP headline without premise witnesses.",
      "kernel_fix": "Added single-universe corollary WeylCStar.map_isometry_same_univ and registered all ten project premise witnesses, achieving 0 refutable, 0 bumped-universe, and 163/163 witnessed heads."
    }
  ],
  "links": [],
  "feed": {
    "tag": "PHYSICS",
    "title": "A free quantum scalar field obeys locality and time-slice rules in flat two-dimensional spacetime.",
    "text": "If two regions cannot send signals to each other, measurements in them do not interfere, and a thin strip of time fixes the whole field. In curved spacetime, the proof still assumes the wave response functions exist rather than building them."
  }
}
```

### 7.2 Per-Module Dossier Page Texts (Gate 5 `<= 82` Words, Gate 18b & Gate 24 Clean)

#### Module 1: `PhysProof.Physics.QFT.LCQFTFreeScalar.WeylAlgebra` (`67` summary words)
- **`plain_thesis`:** Assuming a real vector space carries a skew-symmetric bilinear form, its Weyl operators form a `C*`-algebra on `ℓ²` that is non-abelian if the form is nonzero, maps isometrically under any injective form-preserving linear map, and commutes on orthogonal subspaces.
- **`formal_envelope`:** Covers `PresymplecticSpace`, `SympHom`, `WeylAlg`, `WeylCStar.alg`, `map_isometry_same_univ`, `map_isometry`, `commute_of_sympOrthogonal`, and `equiv`.
- **`proof_engine`:** Uses the faithful regular representation on `ℓ²` and coset decomposition to extend isometric embeddings to the norm closure.
- **`limits` (separate note for `epistemic_audit` / `hypothesis_delta`):** Constructs the Weyl `C*`-algebra via the regular representation on `ℓ²` without proving Slawny's uniqueness theorem across arbitrary nondegenerate CCR representations; does not construct Fock, KMS, or Hadamard states.

#### Module 2: `PhysProof.Physics.QFT.LCQFTFreeScalar.GreenHyperbolicFunctor` (`70` summary words)
- **`plain_thesis`:** Assuming a globally hyperbolic spacetime carries bundled `GreenHyperbolicSystem` data for a formally self-adjoint operator, its phase space yields a functor to Weyl `C*`-algebras satisfying Einstein causality if embeddings are spacelike separated and time-slice surjectivity if smooth temporal cutoffs exist.
- **`formal_envelope`:** Defines `SmoothLocCovCStarQFT`, `GreenHyperbolicSystem`, `GreenHyperbolicMorphism`, and `TemporalCutoffWitness`, proving `E_ret_unique`, `exact_ker_E`, `pushWeylCStar_isometry`, `einsteinCausality`, and `timeSlice_of_cutoffs`.
- **`proof_engine`:** Derives Green-operator uniqueness and `ker E = im P` from compact causal intersections, then applies the Weyl `C*`-functor.
- **`limits` (separate note for `epistemic_audit` / `hypothesis_delta`):** `GreenHyperbolicSystem` is an abstract interface on `GlobHypSpacetime` (topology plus causal order) whose operator P is not tied to a metric wave operator and whose retarded and advanced Green's operators are bundled rather than constructed from curved-spacetime PDEs; `SmoothLocCovCStarQFT` is only defined and has no instance (omitting spacetime orientation compared with Brunetti-Fredenhagen-Verch 2003 Sec. 2.1), while the concrete theory lives on `Minkowski2Region` with its isometric embeddings (`Minkowski2IsoMorphism`).

#### Module 3: `PhysProof.Physics.QFT.LCQFTFreeScalar.Minkowski2Wave` (`73` summary words)
- **`plain_thesis`:** Assuming a smooth real function on flat `1+1D` Minkowski spacetime has compact support, explicit null-coordinate double integrals yield smooth retarded and advanced solutions to `(∂_t² - ∂_x²) u = f` supported in its causal future and past, with nonzero causal pairing on every nonempty open set.
- **`formal_envelope`:** Proves `det_toNull`, `box2_eq_four_dSecond_dFirst`, `contDiff_E_ret`, `tsupport_E_ret_subset`, `box2_E_ret`, `integral_mul_box2`, `eq_zero_of_forall_integral_mul_eq_zero`, and `exists_nonzero_causal_pairing`.
- **`proof_engine`:** Uses null-coordinate change of variables, parametric differentiation under the integral, Fubini's theorem, and smooth compact-in-open bump cutoffs.
- **`limits` (separate note for `epistemic_audit` / `hypothesis_delta`):** Covers only the flat `(1+1)D` massless wave operator `box2 = ∂_t² - ∂_x² = -□_g`; massive Klein-Gordon (`m > 0`), higher dimensions `(3+1)D`, and curved metrics are not formalized here.

#### Module 4: `PhysProof.Physics.QFT.LCQFTFreeScalar.Minkowski2LCQFT` (`76` summary words)
- **`plain_thesis`:** On any open causally convex subset of flat `1+1D` Minkowski spacetime, the free massless scalar Weyl `C*`-algebra is non-abelian if the region is nonempty, maps isometrically along smooth orientation-, time-orientation-, and causal-order-preserving isometric embeddings, commutes if embeddings are spacelike separated, and is surjective if the embedding is a Cauchy morphism.
- **`formal_envelope`:** Proves `freeScalarPush_isometry`, `freeScalar_einsteinCausality`, `freeScalar_timeSlice`, `timeSlabUnit_surjective`, `spacelikeDiamonds_commute`, `unitDiamond_not_cauchy`, `sinhConformalAut`, and `exists_nonisometric_plane_locMorphism`.
- **`proof_engine`:** Instantiates `regionGreenSystem` with explicit `1+1D` Green's operators and builds smooth temporal partitions of unity from `IsCauchyMorphism`.
- **`limits` (separate note for `epistemic_audit` / `hypothesis_delta`):** `SmoothLocCovCStarQFT` is only defined and has no instance; the concrete theory lives on `Minkowski2Region` with its isometric embeddings (`Minkowski2IsoMorphism`) rather than `SmoothLocCovCStarQFT` or metricless `PhysProof.LCQFT.LocCovQFTTheory`, and `minkowski2SmoothSpacetime` is not yet wired directly to `freeScalarWeylCStar` or `IsSmoothCauchyMorphism`.

---

## 8. Integration Entries (For Landing Commit)

### 8.1 `PhysProof/All.lean` (Insert Alphabetically After `HKClustering.ZeroMomentumVacuum`)

```lean
import PhysProof.Physics.QFT.LCQFTFreeScalar.GreenHyperbolicFunctor
import PhysProof.Physics.QFT.LCQFTFreeScalar.Minkowski2LCQFT
import PhysProof.Physics.QFT.LCQFTFreeScalar.Minkowski2Wave
import PhysProof.Physics.QFT.LCQFTFreeScalar.WeylAlgebra
```

### 8.2 `PhysProof/Validation/TagRegistry.lean`

> Claim 3 fresh `PP-XXXX` numbers via `physproof-coord claim-pp --count 3 --reason "LCQFT free massless scalar field (Weyl C*-functor, BFV Green-hyperbolic functor, 1+1D Minkowski LCQFT)"` before substituting `PP-XXXX`, `PP-YYYY`, `PP-ZZZZ`. All comments below are strictly `<= 24` chars, and all 10 project premise heads are witnessed (`#probe_headline_premises`: `0 refutable, 0 bumped-universe, 163/163 project premise heads witnessed`).

Imports:

```lean
import PhysProof.Physics.QFT.LCQFTFreeScalar.WeylAlgebra
import PhysProof.Physics.QFT.LCQFTFreeScalar.GreenHyperbolicFunctor
import PhysProof.Physics.QFT.LCQFTFreeScalar.Minkowski2LCQFT
```

Tag, tier, and literature entries (replace `PP-XXXX`/`PP-YYYY`/`PP-ZZZZ` with claimed numbers):

```lean
add_to_phys_tag "PP-XXXX" "Weyl CCR C*-functor" PhysProof.LCQFT.FreeScalar.WeylCStar.map_isometry_same_univ
add_to_phys_tier kernel_pure "qft-gauge-geometry" PhysProof.LCQFT.FreeScalar.WeylCStar.map_isometry_same_univ
add_to_lit_ref DOI "10.1007/BF01878451" "Slawny 1972 CCR C*" PhysProof.LCQFT.FreeScalar.WeylCStar.map_isometry_same_univ
add_to_lit_ref ARXIV "0806.1036" "BGP 2007 Ch 4" PhysProof.LCQFT.FreeScalar.WeylCStar.map_isometry_same_univ

add_to_phys_tag "PP-YYYY" "BFV Green-hyp functor" PhysProof.LCQFT.FreeScalar.GreenHyperbolicMorphism.einsteinCausality
add_to_phys_tier kernel_pure "qft-gauge-geometry" PhysProof.LCQFT.FreeScalar.GreenHyperbolicMorphism.einsteinCausality
add_to_lit_ref DOI "10.1007/s00220-003-0815-7" "BFV 2003 Sec 2 & 4.1" PhysProof.LCQFT.FreeScalar.GreenHyperbolicMorphism.einsteinCausality
add_to_lit_ref ARXIV "0806.1036" "BGP 2007 Ch 3-4" PhysProof.LCQFT.FreeScalar.GreenHyperbolicMorphism.einsteinCausality
add_to_lit_ref DOI "10.1007/978-3-319-21353-8_4" "Fewster-Verch 2015" PhysProof.LCQFT.FreeScalar.GreenHyperbolicMorphism.einsteinCausality

add_to_phys_tag "PP-ZZZZ" "1+1D LCQFT free scalar" PhysProof.LCQFT.FreeScalar.Minkowski2.freeScalar_timeSlice
add_to_phys_tier kernel_pure "qft-gauge-geometry" PhysProof.LCQFT.FreeScalar.Minkowski2.freeScalar_timeSlice
add_to_lit_ref DOI "10.1007/s00220-003-0815-7" "BFV 2003 Sec 4.1" PhysProof.LCQFT.FreeScalar.Minkowski2.freeScalar_timeSlice
add_to_lit_ref DOI "10.1007/978-3-319-21353-8_4" "Fewster-Verch 2015" PhysProof.LCQFT.FreeScalar.Minkowski2.freeScalar_timeSlice
```

`0F5X` non-trivial premise witnesses (all 10 project premise heads) and `assert_premises_not_refutable` guards:

```lean
noncomputable def freeScalarFullPlanePresymp :
    PhysProof.LCQFT.FreeScalar.PresymplecticSpace.{0} :=
  (PhysProof.LCQFT.FreeScalar.Minkowski2.freeScalarSymp
    PhysProof.LCQFT.FreeScalar.Minkowski2.fullPlane).toPresymplecticSpace

theorem freeScalarFullPlane_noncommutative :
    ∃ a b : PhysProof.LCQFT.FreeScalar.Minkowski2.freeScalarWeylCStar
      PhysProof.LCQFT.FreeScalar.Minkowski2.fullPlane, ¬ Commute a b :=
  PhysProof.LCQFT.FreeScalar.Minkowski2.freeScalar_noncommutative_of_nonempty
    PhysProof.LCQFT.FreeScalar.Minkowski2.fullPlane ⟨(0, 0), trivial⟩

noncomputable def freeScalarFullPlaneElem :
    PhysProof.LCQFT.FreeScalar.Minkowski2.freeScalarWeylCStar
      PhysProof.LCQFT.FreeScalar.Minkowski2.fullPlane :=
  freeScalarFullPlane_noncommutative.choose

theorem freeScalarFullPlaneElem_noncomm :
    ∃ b : PhysProof.LCQFT.FreeScalar.Minkowski2.freeScalarWeylCStar
      PhysProof.LCQFT.FreeScalar.Minkowski2.fullPlane,
      ¬ Commute freeScalarFullPlaneElem b :=
  freeScalarFullPlane_noncommutative.choose_spec

noncomputable def timeSlabUnitIncl :
    PhysProof.LCQFT.FreeScalar.Minkowski2.Minkowski2IsoMorphism
      PhysProof.LCQFT.FreeScalar.Minkowski2.timeSlabUnit
      PhysProof.LCQFT.FreeScalar.Minkowski2.fullPlane :=
  PhysProof.LCQFT.FreeScalar.Minkowski2.regionIncl
    (U := PhysProof.LCQFT.FreeScalar.Minkowski2.timeSlabUnit)
    (V := PhysProof.LCQFT.FreeScalar.Minkowski2.fullPlane)
    (Set.subset_univ _)

noncomputable def timeSlabUnitGreenMorphism :
    PhysProof.LCQFT.FreeScalar.GreenHyperbolicMorphism
      (PhysProof.LCQFT.FreeScalar.Minkowski2.regionGreenSystem
        PhysProof.LCQFT.FreeScalar.Minkowski2.timeSlabUnit)
      (PhysProof.LCQFT.FreeScalar.Minkowski2.regionGreenSystem
        PhysProof.LCQFT.FreeScalar.Minkowski2.fullPlane) :=
  timeSlabUnitIncl.toGreenMorphism

noncomputable def timeSlabUnitSympHom :
    PhysProof.LCQFT.FreeScalar.SympHom
      (PhysProof.LCQFT.FreeScalar.Minkowski2.freeScalarSymp
        PhysProof.LCQFT.FreeScalar.Minkowski2.timeSlabUnit).toPresymplecticSpace
      (PhysProof.LCQFT.FreeScalar.Minkowski2.freeScalarSymp
        PhysProof.LCQFT.FreeScalar.Minkowski2.fullPlane).toPresymplecticSpace :=
  timeSlabUnitGreenMorphism.toSympHom

noncomputable def fullPlaneGlobHyp : PhysProof.LCQFT.GlobHypSpacetime.{0} :=
  PhysProof.LCQFT.FreeScalar.Minkowski2.fullPlane.toGlobHypSpacetime

noncomputable def fullPlaneGreenSystem :
    PhysProof.LCQFT.FreeScalar.GreenHyperbolicSystem
      PhysProof.LCQFT.FreeScalar.Minkowski2.fullPlane.toGlobHypSpacetime :=
  PhysProof.LCQFT.FreeScalar.Minkowski2.regionGreenSystem
    PhysProof.LCQFT.FreeScalar.Minkowski2.fullPlane

assert_pure_kernel freeScalarFullPlanePresymp
assert_pure_kernel freeScalarFullPlane_noncommutative
assert_pure_kernel freeScalarFullPlaneElem
assert_pure_kernel freeScalarFullPlaneElem_noncomm
assert_pure_kernel timeSlabUnitIncl
assert_pure_kernel timeSlabUnitGreenMorphism
assert_pure_kernel timeSlabUnitSympHom
assert_pure_kernel fullPlaneGlobHyp
assert_pure_kernel fullPlaneGreenSystem

register_nontrivial_witness
  PhysProof.LCQFT.FreeScalar.PresymplecticSpace
  PhysProof.TagRegistry.freeScalarFullPlanePresymp
  PhysProof.TagRegistry.freeScalarFullPlane_noncommutative
  "free massless scalar symplectic phase space on flat 1+1D Minkowski spacetime with noncommuting Weyl algebra"

register_nontrivial_witness
  PhysProof.LCQFT.FreeScalar.SympHom
  PhysProof.TagRegistry.timeSlabUnitSympHom
  PhysProof.LCQFT.FreeScalar.Minkowski2.timeSlabUnit_surjective
  "symplectic pushforward of the unit time slab into full 1+1D Minkowski spacetime inducing a surjective C*-map"

register_nontrivial_witness
  PhysProof.LCQFT.GlobHypSpacetime
  PhysProof.TagRegistry.fullPlaneGlobHyp
  PhysProof.LCQFT.FreeScalar.Minkowski2.exists_nonisometric_plane_locMorphism
  "flat 1+1D Minkowski spacetime as a globally hyperbolic causal order admitting non-isometric LocMorphisms"

register_nontrivial_witness
  PhysProof.LCQFT.FreeScalar.GreenHyperbolicSystem
  PhysProof.TagRegistry.fullPlaneGreenSystem
  PhysProof.TagRegistry.freeScalarFullPlane_noncommutative
  "explicit 1+1D massless wave-equation Green-hyperbolic system on full Minkowski spacetime"

register_nontrivial_witness
  PhysProof.LCQFT.FreeScalar.GreenHyperbolicMorphism
  PhysProof.TagRegistry.timeSlabUnitGreenMorphism
  PhysProof.LCQFT.FreeScalar.Minkowski2.timeSlabUnit_surjective
  "Green-hyperbolic inclusion morphism from the unit time slab into full 1+1D Minkowski spacetime"

register_nontrivial_witness
  PhysProof.LCQFT.SpacelikeSeparated
  PhysProof.LCQFT.FreeScalar.Minkowski2.spacelikeDiamonds_separated
  PhysProof.LCQFT.FreeScalar.Minkowski2.unitDiamond_not_surjective
  "two causally disjoint 1+1D Minkowski diamonds whose commuting algebras prevent diamond surjectivity"

register_nontrivial_witness
  PhysProof.LCQFT.FreeScalar.Minkowski2.Minkowski2Region
  PhysProof.LCQFT.FreeScalar.Minkowski2.unitDiamond
  PhysProof.LCQFT.FreeScalar.Minkowski2.unitDiamond_not_cauchy
  "bounded open unit causal diamond in 1+1D Minkowski spacetime failing the Cauchy condition"

register_nontrivial_witness
  PhysProof.LCQFT.FreeScalar.Minkowski2.Minkowski2IsoMorphism
  PhysProof.TagRegistry.timeSlabUnitIncl
  PhysProof.LCQFT.FreeScalar.Minkowski2.timeSlabUnit_surjective
  "smooth isometric causally convex inclusion of the unit time slab into full 1+1D Minkowski spacetime"

register_nontrivial_witness
  PhysProof.LCQFT.IsCauchyMorphism
  PhysProof.LCQFT.FreeScalar.Minkowski2.timeSlabUnit_isCauchy
  PhysProof.LCQFT.FreeScalar.Minkowski2.timeSlabUnit_surjective
  "Cauchy morphism witnessing that the t=0 slice inside the unit time slab meets every maximal causal chain"

register_nontrivial_witness
  PhysProof.LCQFT.FreeScalar.Minkowski2.freeScalarWeylCStar
  PhysProof.TagRegistry.freeScalarFullPlaneElem
  PhysProof.TagRegistry.freeScalarFullPlaneElem_noncomm
  "Weyl C*-algebra element on full 1+1D Minkowski spacetime failing to commute with another element"

assert_premises_not_refutable PhysProof.LCQFT.FreeScalar.WeylCStar.map_isometry_same_univ
assert_premises_not_refutable PhysProof.LCQFT.FreeScalar.GreenHyperbolicMorphism.einsteinCausality
assert_premises_not_refutable PhysProof.LCQFT.FreeScalar.Minkowski2.freeScalar_timeSlice
```

### 8.3 `PhysProof/Validation/HeadlineScopeLedger.lean`

> All text limits checked (`grade` description `<= 60` chars, `source` `<= 200` chars, `not_verified` `<= 160` chars). Remember to increment `assert_headline_scope_count` by `+3`.

```lean
headline_scope PhysProof.LCQFT.FreeScalar.WeylCStar.map_isometry_same_univ
  (pillar := "qft-gauge-geometry")
  (source := "Bar-Ginoux-Pfaffle (2007, Ch. 4) / Slawny (1972): CCR Weyl C*-algebra functor sends injective symplectic maps to isometric C*-homomorphisms.")
  (grade := clauses "regular-rep C* closure, functoriality, locality")
  (axioms := [])
  (not_verified := "Slawny uniqueness theorem showing all nondegenerate CCR representations yield isomorphic C*-algebras.")

headline_scope PhysProof.LCQFT.FreeScalar.GreenHyperbolicMorphism.einsteinCausality
  (pillar := "qft-gauge-geometry")
  (source := "Brunetti-Fredenhagen-Verch (2003, Sec. 4.1) / Bar-Ginoux-Pfaffle (2007): Green-hyperbolic quantization functor satisfies Einstein causality.")
  (grade := clauses "bundled Green operators; abstract BFV functor")
  (axioms := [])
  (not_verified := "GreenHyperbolicSystem is abstract on GlobHypSpacetime (topology+causal order, P untied to metric); SmoothLocCovCStarQFT has no instance; no curved PDE.")

headline_scope PhysProof.LCQFT.FreeScalar.Minkowski2.freeScalar_timeSlice
  (pillar := "qft-gauge-geometry")
  (source := "Brunetti-Fredenhagen-Verch (2003, Sec. 4.1) / Fewster-Verch (2015): 1+1D free massless scalar LCQFT satisfies unrestricted time-slice surjectivity.")
  (grade := special_case "1+1D flat Minkowski open causally convex regions")
  (axioms := [])
  (not_verified := "SmoothLocCovCStarQFT has no instance (concrete theory lives on Minkowski2Region with isometric embeddings); no curved PDE, 3+1D, or Hadamard states.")
```

### 8.4 `docs/ATLAS.md`

```markdown
| `PP-XXXX` | `qft-gauge-geometry` | `PhysProof.LCQFT.FreeScalar.WeylCStar.map_isometry_same_univ` | `clauses` | **`0`** | CCR Weyl `C*`-algebra functor on `ℓ²(V)` (isometric functoriality, non-abelian if form nonzero, orthogonal locality) |
| `PP-YYYY` | `qft-gauge-geometry` | `PhysProof.LCQFT.FreeScalar.GreenHyperbolicMorphism.einsteinCausality` | `clauses` | **`0`** | Abstract `GreenHyperbolicSystem` interface on `GlobHypSpacetime` (topology + causal order, `P` not tied to a metric wave operator; `SmoothLocCovCStarQFT` has no instance) |
| `PP-ZZZZ` | `qft-gauge-geometry` | `PhysProof.LCQFT.FreeScalar.Minkowski2.freeScalar_timeSlice` | `special_case` | **`0`** | Concrete 1+1D flat Minkowski free massless scalar LCQFT on `Minkowski2Region` with isometric embeddings (`E^±` PDE, causality, time-slice; `SmoothLocCovCStarQFT` has no instance) |
```

### 8.5 `references.bib`

`BrunettiFredenhagenVerch2003` (`doi:10.1007/s00220-003-0815-7`) is already present in `references.bib` (lines 93–102). Add the following three verified entries:

```bibtex
@book{BarGinouxPfaffle2007,
  author    = {B{\"a}r, Christian and Ginoux, Nicolas and Pf{\"a}ffle, Frank},
  title     = {Wave Equations on Lorentzian Manifolds and Quantization},
  series    = {ESI Lectures in Mathematics and Physics},
  publisher = {European Mathematical Society},
  year      = {2007},
  isbn      = {978-3-03719-037-1},
  eprint    = {0806.1036},
  archivePrefix = {arXiv},
  primaryClass  = {math.DG},
  url       = {https://arxiv.org/abs/0806.1036}
}

@incollection{FewsterVerch2015,
  author    = {Fewster, Christopher J. and Verch, Rainer},
  title     = {Algebraic Quantum Field Theory in Curved Spacetimes},
  booktitle = {Advances in Algebraic Quantum Field Theory},
  editor    = {Brunetti, Romeo and Dappiaggi, Claudio and Fredenhagen, Klaus and Yngvason, Jakob},
  series    = {Mathematical Physics Studies},
  publisher = {Springer},
  address   = {Cham},
  pages     = {125--189},
  year      = {2015},
  doi       = {10.1007/978-3-319-21353-8_4},
  eprint    = {1504.00586},
  archivePrefix = {arXiv},
  primaryClass  = {math-ph},
  url       = {https://doi.org/10.1007/978-3-319-21353-8_4}
}

@article{Slawny1972,
  author  = {Slawny, Joseph},
  title   = {On Factor Representations and the {$C^*$}-Algebra of Canonical Commutation Relations},
  journal = {Communications in Mathematical Physics},
  volume  = {24},
  number  = {2},
  pages   = {151--170},
  year    = {1972},
  doi     = {10.1007/BF01878451},
  url     = {https://doi.org/10.1007/BF01878451}
}
```

### 8.6 `PhysProof/Validation/RootGates.lean` (`#guard_msgs` Updates at Integration)

Adding the 4 modules (`All.lean`) and 3 tagged headlines + 10 witnesses (`TagRegistry.lean` / `HeadlineScopeLedger.lean`) introduces **zero** new linter errors, **zero** `partialDomainJunk` findings, **zero** global `simp` lemmas, and **zero** global Mathlib instances, while updating four pinned `#guard_msgs` info/error banners during integration:

1. **`#ratchet_simp_and_mathlib_instances` (`RootGates.lean:399` on `ebddd998`):**
   - `globalSimp = +0` (`userSimpAll`, `userSimpNoTP`, `simpAll` unchanged) and `globalMathlibInst = +0` (`mathlibInstAll`, `mathlibInstNoTP` unchanged).
   - `scopedSimp` increases by **`+20`** (`14 → 34`: `+10` in `WeylAlgebra`, `+5` in `GreenHyperbolicFunctor`, `+4` in `Minkowski2Wave`, `+1` in `Minkowski2LCQFT`).
   - `scopedInst` increases by **`+16`** (`69 → 85`: `+15` in `WeylAlgebra`, `+1` in `GreenHyperbolicFunctor`).
2. **Pinned declaration counts in `#lint only unusedPhysicsHyp` and `#lint only unusedPhysicsDataBinder` (`RootGates.lean:266,287` on `ebddd998`; cf. `RootGates.lean:295,317` after intervening commits):**
   - Error counts stay unchanged (`4` and `21`), while total declarations increase by **`+572`** (plus **`+593`** auto-generated) from the 4 new modules and **`+9`** (plus **`+3`** auto-generated) from the `TagRegistry.lean` witness helpers (`+581` declarations, `+596` auto-generated overall).
3. **`#probe_headline_premises` (`RootGates.lean:1553–1554` on `ebddd998`):**
   - Updates from `243 headlines probed: 0 refutable, 0 bumped-universe, 153/153 project premise heads witnessed` to `246 headlines probed: 0 refutable, 0 bumped-universe, 163/163 project premise heads witnessed` (`+3` headlines, `+10` project premise heads witnessed, `0` refutable, `0` bumped-universe).
