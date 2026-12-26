# Plan: Free Massless Scalar Field as a Locally Covariant QFT (Brunetti–Fredenhagen–Verch 2003)

## 1. Architectural Analysis of `LCQFT.lean` on `ebddd998`

Inspecting `PhysProof/Physics/QFT/Axioms/LCQFT.lean`, `LCQFTCausalLocality.lean`, `LCQFTLightRay.lean`, `MinkowskiCausalRigidity.lean`, and `BernalSanchezSplitting.lean` reveals three distinct spacetime layers already present in the library:

1. **Metric-free causal orders (`GlobHypSpacetime`, `LocMorphism`, `LocCovQFTTheory`)**:
   - `GlobHypSpacetime` bundles only `(carrier, dim, TopologicalSpace, HasCausalOrder, IsGloballyHyperbolicOrder)` with **no smooth structure and no Lorentzian metric** (e.g., `integerLine : GlobHypSpacetime` has discrete carrier `ℤ`).
   - `LocMorphism M N` requires only `IsOpenEmbedding`, `CausallyConvexM`, and `PreservesCausalOrderM`. `LCQFT.lean` proves `locMorphism_need_not_be_isometric`, and `MinkowskiCausalRigidity.lean` proves `exists_plane_causalIso_not_affine` (in 1+1D, arbitrary order homeomorphisms `(u, v) ↦ (e(u), v)` preserve `PlanePrecedes` without being isometric or even differentiable).
   - Consequently, a genuine differential wave operator $\Box_g \phi = 0$ on $C_c^\infty(M)$ **cannot** be defined natively on arbitrary `GlobHypSpacetime` objects or non-smooth `LocMorphism` maps without either trivializing the algebra outside smooth spacetimes or weakening the physics.
2. **Interval-equipped causal orders (`LorentzianGlobHypSpacetime`, `IsometricLocMorphism`)**:
   - Adds a symmetric interval function `interval : carrier → carrier → ℝ`, still without manifold charts or differential operators.
3. **Genuine smooth globally hyperbolic Lorentzian manifolds (`SmoothGlobHypSpacetime n`)**:
   - Bundles a Hausdorff, second-countable, connected smooth $(n+1)$-manifold with `TauCeti.Manifold.ContMDiffNondegenerateMetric`, `TimeOrientation`, `IsGloballyHyperbolic n g τ`, and the Bernal–Sánchez smooth Cauchy splitting theorem (`exists_smooth_cauchy_splitting`).
   - Every `SmoothGlobHypSpacetime n` canonically carries a `GlobHypSpacetime` structure via `CausalLe τ` (antisymmetric by `IsCausalSpacetime τ`, compact causal segments by `IsGloballyHyperbolic`).

### Resolution (Honest, Zero-Trivialization Architecture)
Following Brunetti, Fredenhagen & Verch (2003, *Commun. Math. Phys.* **237**, 31–68, §2 & §4.1), Bär, Ginoux & Pfäffle (2007, *Wave Equations on Lorentzian Manifolds and Quantization*, Ch. 3–4), and Fewster & Verch (2015, *Algebraic Quantum Field Theory in Curved Spacetimes*, §3), we build a **four-module, zero-sorry, zero-extra-axiom** formalization under `PhysProof/Physics/QFT/LCQFTFreeScalar/` that:
1. Constructs the general **CCR / Weyl functor** from real (pre)symplectic spaces to both unital `*`-algebras (`WeylAlg`) and genuine Mathlib **`CStarAlgebra`s** (`WeylCStar` via the faithful regular representation on $\ell^2(S)$ and an exact coset-decomposition isometry proof).
2. Defines the exact BFV smooth locally covariant category (`SmoothLocMorphism` on `LCQFT.SmoothGlobHypSpacetime n`, with a canonical forgetful functor to `LCQFT.GlobHypSpacetime` + `LCQFT.LocMorphism`) and proves the **General Curved-Spacetime Green-Hyperbolic BFV Functor Theorem** in arbitrary dimension $n + 1$.
3. Explicitly constructs, with **zero axioms and zero sorry**, the **(1+1)D free massless scalar field** ($\Box = \partial_t^2 - \partial_x^2 = 4 \partial_u \partial_v$) on **all open causally convex regions $U \subseteq \mathbb{R}^{1,1}$** (connecting directly to `PlanePrecedes`, `LCQFT.GlobHypSpacetime`, `LCQFT.LocMorphism`, `LCQFT.SpacelikeSeparated`, `LCQFT.IsCauchySet`, `LCQFT.IsCauchyMorphism`, and `TauCeti.Manifold.minkowskiMetric2`), with explicit Lebesgue-integral retarded and advanced Green's operators $E^\pm$, proving:
   - Exactness $\ker(E_U) = \Box C_c^\infty(U)$ and non-degeneracy of $\sigma_U$ on $S(U) = C_c^\infty(U) / \Box C_c^\infty(U)$,
   - Strict **non-commutativity** of $\mathfrak{W}(U)$ on **every nonempty** open causally convex region $U$ via explicit smooth compactly supported bump functions,
   - Functoriality and isometric injectivity under all smooth orientation- and time-orientation-preserving isometric embeddings (inclusions, translations, boosts) — plus conformal covariance under density pushforward for smooth null-coordinate diffeomorphisms $(u, v) \mapsto (\alpha(u), \beta(v))$,
   - **Einstein causality** directly in terms of `LCQFT.SpacelikeSeparated`,
   - **Full unrestricted Time-Slice Axiom** directly in terms of `LCQFT.IsCauchyMorphism` (every open causally convex $U \hookrightarrow V$ containing a `LCQFT.IsCauchySet` induces a surjective isometric $C^*$-isomorphism $\mathfrak{W}(U) \xrightarrow{\sim} \mathfrak{W}(V)$),
   - **Sharpness / Non-vacuity**: explicit time-slab Cauchy isomorphism vs. explicit bounded-diamond non-surjectivity (proved via Einstein causality against a spacelike non-commuting pair).

---

## 2. Module-by-Module Implementation Plan

All new files live under `PhysProof/Physics/QFT/LCQFTFreeScalar/` (zero edits to existing files).

### Stage 1 — `PhysProof/Physics/QFT/LCQFTFreeScalar/WeylAlgebra.lean`
**Goal**: Universal CCR / Weyl algebra functor `Symp → *-Alg` and `Symp → C*Alg`.
- `PresymplecticSpace` and `SymplecticSpace` (real vector space + bilinear alternating `σ : S →ₗ[ℝ] S →ₗ[ℝ] ℝ`, plus non-degeneracy `∀ x, (∀ y, σ x y = 0) → x = 0`).
- `SympHom` (linear map preserving `σ`; automatic injectivity when domain is non-degenerate) and `SympEquiv` (bijective `SympHom`), with `id` and `comp`.
- **Algebraic Weyl `*`-algebra** `WeylAlg S σ` on `S →₀ ℂ`:
  - Generators `W s := Finsupp.single s 1`, phase cocycle `phase σ x y := Complex.exp (-Complex.I * ((σ x y / 2 : ℝ) : ℂ))`.
  - `Ring`, `Algebra ℂ`, `StarRing`, `StarModule ℂ`.
  - Exact CCR relations: `W x * W y = phase σ x y • W (x + y)`, `star (W x) = W (-x)`, `W 0 = 1`, `W x * W (-x) = 1`, `W x * W y = Complex.exp (-Complex.I * (σ x y : ℂ)) • (W y * W x)`.
  - Exact commutativity characterization: `Commute (W x) (W y) ↔ ∃ k : ℤ, σ x y = 2 * Real.pi * k`; non-commutativity theorem `σ x y ≠ 0 → ∃ a b, a * b ≠ b * a` (via scaling `t = π / σ x y` giving anticommuting unitaries `W (t • x) * W y = -(W y * W (t • x))`).
  - Functorial pushforward `WeylAlg.map T : WeylAlg S₁ σ₁ →⋆ₐ[ℂ] WeylAlg S₂ σ₂` (`map_id`, `map_comp`, `map_injective`, `map_surjective`, `commute_of_sympOrthogonal`).
- **Regular Representation & `CStarAlgebra` Functor** `WeylCStar S σ`:
  - Hilbert space `WeylHilbert S := lp (fun _ : S => ℂ) 2`.
  - Unitary operators `weylUnitary S σ s : WeylHilbert S →L[ℂ] WeylHilbert S` acting by `(U(s) ψ)(y) = e^{-i σ(s, y)/2} ψ(y - s)`.
  - Faithful `*`-homomorphism `regRep S σ : WeylAlg S σ →⋆ₐ[ℂ] (WeylHilbert S →L[ℂ] WeylHilbert S)` with `(regRep a (δ₀)) y = a y`, giving injectivity in one line.
  - `WeylCStar S σ := (regRep S σ).range.topologicalClosure` with Mathlib `CStarAlgebra` instance (`StarSubalgebra.cstarAlgebra`).
  - **Coset-Decomposition Isometry Theorem**: for any injective `T : SympHom S₁ S₂`, decomposing `S₂` into cosets of `T.range` shows `‖regRep₂ (WeylAlg.map T a)‖ = ‖regRep₁ a‖`.
  - Continuous isometric extension `WeylCStar.map T : WeylCStar S₁ σ₁ →⋆ₐ[ℂ] WeylCStar S₂ σ₂` proving: `isometry`, `injective`, `map_id`, `map_comp`, `weylOp` CCR relations & non-commutativity when `σ ≠ 0`, Einstein causality (`commute_of_sympOrthogonal`), and `WeylCStar.equiv : SympEquiv S₁ S₂ → (WeylCStar S₁ σ₁ ≃⋆ₐ[ℂ] WeylCStar S₂ σ₂)`.

### Stage 2 — `PhysProof/Physics/QFT/LCQFTFreeScalar/GreenHyperbolicFunctor.lean`
**Goal**: Smooth BFV category on `LCQFT.SmoothGlobHypSpacetime` + general curved-spacetime Green-hyperbolic free scalar functor.
- Canonical forgetful functor from `LCQFT.SmoothGlobHypSpacetime n` to `LCQFT.GlobHypSpacetime` (using `TauCeti.Manifold.CausalLe`, `IsCausalSpacetime`, `IsGloballyHyperbolic`).
- `SmoothLocMorphism M N` between `LCQFT.SmoothGlobHypSpacetime n` (smooth open isometric time-orientation-preserving causally convex causal-order-preserving embedding), `id`, `comp`, `toLocMorphism`, `SmoothSpacelikeSeparated`, `IsSmoothCauchyMorphism`, and `SmoothLocCovCStarQFT n`.
- `GreenHyperbolicSystem`: abstract curved-spacetime wave system bundling:
  - Causal order `(X, ⪯)` (antisymmetric, compact causal diamonds) and topology,
  - Real vector spaces `TestFn` ($\subseteq C_c^\infty$) and `SmoothFn` ($\subseteq C^\infty$) with `tsupport` containment and multiplication by smooth functions,
  - Local formally symmetric linear operator `P : SmoothFn →ₗ[ℝ] SmoothFn` preserving `TestFn`,
  - Retarded/advanced Green's operators `E_ret, E_adv : TestFn →ₗ[ℝ] SmoothFn` with $P E^\pm = \mathrm{id}$, $E^\pm P = \mathrm{id}$ on `TestFn`, $\mathrm{tsupport}(E^- f) \subseteq J^+(\mathrm{tsupport}\,f)$, $\mathrm{tsupport}(E^+ f) \subseteq J^-(\mathrm{tsupport}\,f)$,
  - Local faithful bilinear pairing `pair : TestFn →ₗ[ℝ] SmoothFn →ₗ[ℝ] ℝ` with formal symmetry `pair (P f) u = pair f (P u)` and duality `pair f (E_ret h) = pair h (E_adv f)`.
- **General Curved-Spacetime Theorems** (proved abstractly, 0 sorry):
  1. Causal propagator `E = E_ret - E_adv`: `P (E f) = 0`, `E (P f) = 0`, causal support `tsupport (E f) ⊆ J⁺(tsupport f) ∪ J⁻(tsupport f)`.
  2. **Exactness** (BGP Thm 3.4.7 / BFV Lemma 4.1): `E f = 0 ↔ ∃ φ, P φ = f`, using compactness of $J^+(K) \cap J^-(K)$.
  3. **Non-degenerate symplectic space** `sympSpace := TestFn / range P` with `σ([f], [h]) = pair f (E h)`.
  4. **Uniqueness of retarded/advanced solutions & automatic naturality of $E^\pm$** (BGP Prop. 3.5.1): any causally convex embedding intertwining `(P, pair)` automatically satisfies `(E_N^± (ψ_* f)) ∘ ψ = E_M^± f` and induces an injective `SympHom`!
  5. **Einstein causality**: spacelike-separated embeddings have `σ`-orthogonal images, hence commuting Weyl $C^*$-subalgebras.
  6. **Time-slice axiom**: if for every $f \in \mathrm{TestFn}_N$ there exists a smooth temporal cutoff $\chi$ with $\chi \cdot E_N^+ f + (1 - \chi) \cdot E_N^- f \in \mathrm{TestFn}_N$ and $\chi$ locally $1$ / $0$ outside a compact subset of $\psi(M)$, then $\psi_* : S(M) \to S(N)$ is surjective (`SympEquiv`), hence `WeylCStar.map` is a bijective $C^*$-isomorphism!

### Stage 3A — `PhysProof/Physics/QFT/LCQFTFreeScalar/Minkowski2Wave.lean`
**Goal**: Zero-axiom, zero-sorry analytic construction of the (1+1)D massless wave operator $\Box = \partial_t^2 - \partial_x^2$ and explicit retarded/advanced Green's operators $E^\pm$ on $\mathbb{R}^{1,1}$.
- Null-coordinate linear equivalence `toNull (t, x) = (t + x, t - x)` and `fromNull (u, v) = ((u + v)/2, (u - v)/2)` bridging `PlanePrecedes` (`x.1 ≤ y.1 ∧ (y.2 - x.2)^2 ≤ (y.1 - x.1)^2`) to componentwise order `u₁ ≤ u₂ ∧ v₁ ≤ v₂`.
- Physical wave operator `box φ := ∂_t (∂_t φ) - ∂_x (∂_x φ)` proved equal to `4 * ∂_v (∂_u (φ ∘ fromNull)) ∘ toNull` using Schwarz symmetry (`ContDiffAt.isSymmSndFDerivAt`).
- Explicit Lebesgue-integral Green's operators:
  $$(E^- f)(t, x) = \frac{1}{4} \int_{-\infty}^{t+x} \int_{-\infty}^{t-x} f\!\left(\frac{u+v}{2}, \frac{u-v}{2}\right) dv\,du = \frac{1}{2} \iint_{J^-(t, x)} f(s, y)\,d(s, y)$$
  $$(E^+ f)(t, x) = \frac{1}{4} \int_{t+x}^{\infty} \int_{t-x}^{\infty} f\!\left(\frac{u+v}{2}, \frac{u-v}{2}\right) dv\,du = \frac{1}{2} \iint_{J^+(t, x)} f(s, y)\,d(s, y)$$
- Proofs of:
  - `ContDiff ℝ ∞ (E_ret f)` and `ContDiff ℝ ∞ (E_adv f)` via `ContDiff.parametric_integral` after shifting to a fixed compact rectangle `[0, R]²`,
  - `box (E_ret f) = f` and `box (E_adv f) = f` via `intervalIntegral.integral_hasDerivAt_right`,
  - `E_ret (box f) = f` and `E_adv (box f) = f` for $f \in C_c^\infty(\mathbb{R}^{1,1})$ via FTC,
  - Causal support `tsupport (E_ret f) ⊆ J⁺(tsupport f)` and `tsupport (E_adv f) ⊆ J⁻(tsupport f)`,
  - Formal duality `∫ f * E_ret h = ∫ h * E_adv f` via Fubini and formal symmetry `∫ f * box h = ∫ box f * h` via integration by parts,
  - Faithfulness of the $L^2$-pairing against smooth functions via smooth bump functions.

### Stage 3B — `PhysProof/Physics/QFT/LCQFTFreeScalar/Minkowski2LCQFT.lean`
**Goal**: Full zero-axiom instantiation of the (1+1)D free massless scalar field as a locally covariant $C^*$-QFT on all open causally convex regions $U \subseteq \mathbb{R}^{1,1}$, with complete bridges to `LCQFT.lean` and non-triviality/sharpness witnesses.
- `Minkowski2Region` (open causally convex $U \subseteq \mathbb{R}^{1,1}$) with `toGlobHypSpacetime : Minkowski2Region → LCQFT.GlobHypSpacetime` and explicit bridge of $\mathbb{R}^{1,1}$ to `LCQFT.SmoothGlobHypSpacetime 1` (`minkowskiMetric2`, `minkowskiTimeOrientation2`).
- `Minkowski2IsoMorphism U V`: smooth, open, isometric (preserving `-(v.1*w.1) + v.2*w.2` via `fderiv`), orientation- & time-orientation-preserving, causally convex, causal-order-preserving embeddings $U \to V$, plus constructors for region inclusions, translations, and Lorentz boosts `boost2 η`, and forgetful map `toLocMorphism`.
  - Proves `Minkowski2IsoMorphism` is locally a proper orthochronous 1+1D Poincaré transformation, hence automatically intertwines `box` and preserves Lebesgue measure (`|det fderiv| = 1`).
- Instantiates `GreenHyperbolicSystem` for every `U : Minkowski2Region` (0 sorry, 0 axioms) and builds:
  - Symplectic functor `freeScalarSymp`, algebraic Weyl functor `freeScalarWeylAlg`, and $C^*$-Weyl functor `freeScalarWeylCStar`.
- **Full Verification Suite**:
  1. Functoriality (`push_id`, `push_comp`) & isometric injectivity (`push_isometry`, `push_injective`).
  2. Exact Weyl CCR relations.
  3. **Einstein causality** directly in terms of `LCQFT.SpacelikeSeparated`.
  4. **Full unrestricted Time-Slice Axiom**: every `Minkowski2IsoMorphism U V` whose `toLocMorphism` is a `LCQFT.IsCauchyMorphism` induces a surjective $C^*$-isomorphism (proved by showing every nonempty null slice of an open causally convex $V \subseteq \mathbb{R}^{1,1}$ is a maximal causal chain, so any `IsCauchySet S` in $V$ is the graph of a strictly decreasing continuous function $\beta$, giving compact $J_V^\mp(K) \cap V_\pm$ and constructing the smooth temporal cutoff $\chi$ via `IsOpen.exists_contDiff_support_eq`).
  5. **Strict Non-Commutativity on Every Nonempty Region**: explicit smooth compactly supported bump tests $f, g \in C_c^\infty(U)$ with $\sigma_U([f],[g]) \neq 0$, yielding anticommuting unitaries in `freeScalarWeylCStar U`.
  6. **Time-Slice Non-Vacuity & Sharpness**:
     - `timeSlab2` (`|t| < 1`): `IsCauchyMorphism` holds → surjective $C^*$-isomorphism onto `freeScalarWeylCStar univ`.
     - `unitDiamond2` (`|t| + |x| < 1`): `¬ IsCauchyMorphism` AND `¬ Function.Surjective` (proved via Einstein causality against a spacelike non-commuting pair).
  7. **Conformal Covariance**: explicit demonstration that smooth conformal causal embeddings `(u, v) ↦ (α(u), β(v))` ($\alpha', \beta' > 0$) also act by isometric $C^*$-homomorphisms under density pushforward.
  8. **Metric-Free Obstruction Bridge**: explicit theorem recording why `LCQFT.LocCovQFTTheory` (which includes `LCQFT.integerLine` and non-smooth 1+1D causal isomorphisms) strictly generalizes the smooth Lorentzian BFV category.

---

## 3. Verification & Audit Protocol
- Compile every module individually via `lean-slot.sh <worktree> lean <file>` and `build <module>` (max 2 Lean processes globally, 6 GB scope).
- Verify `assert_pure_kernel` / `assert_no_sorry` and check verbatim `#print axioms` (standard axioms only: `propext`, `Classical.choice`, `Quot.sound`).
- Run `check_lean_hygiene.py` on every new file (0 violations: 1-line `/-! ... -/` <= 240 chars, zero `--` comments, zero `/--` docstrings, zero stray `#check`/`#print`).
- Commit and push to the feature branch `gemini/lcqft-free-scalar` after each proved module.
- Launch a fresh blind reviewer (`Gemini Neon (XHigh)`) to audit all Lean files, `#print axioms`, `LCQFT.lean`, and BFV (2003) claims, fix any genuine findings, and produce `HANDOVER_LCQFT_FREE_SCALAR.md`.
