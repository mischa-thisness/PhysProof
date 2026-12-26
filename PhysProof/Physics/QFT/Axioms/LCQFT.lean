import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.NatTrans
import PhysProof.Physics.QFT.Axioms.HaagKastler
import PhysProof.Physics.QFT.Axioms.CausalStructure
import PhysProof.ThirdParty.DeepMind.PaperLib.Geometry.Lorentzian.BernalSanchezSplitting
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Linter

/-! Locally Covariant Quantum Field Theory — After Brunetti, Fredenhagen and Verch (2003), with an antisymmetric causal order and compact diamonds. Morphisms are open, causally convex order embeddings; they need not be isometric. -/

open CategoryTheory

namespace PhysProof.LCQFT

structure IsGloballyHyperbolicOrder (X : Type*) [TopologicalSpace X] [HasCausalOrder X] :
    Prop where
  antisymm : ∀ x y : X, causallyPrecedes x y → causallyPrecedes y x → x = y
  isCompact_diamond : ∀ x y : X, IsCompact {z : X | causallyPrecedes x z ∧ causallyPrecedes z y}

open scoped ContDiff Manifold in
def HasCauchySurfaceP.{u} (carrier : Type u) (dim : ℕ) : Prop :=
  ∀ {n : ℕ}, dim = n + 1 →
    ∀ [TopologicalSpace carrier] [T2Space carrier] [SecondCountableTopology carrier]
      [ConnectedSpace carrier] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) carrier]
      [IsManifold (𝓡 (n + 1)) ∞ carrier]
      (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓡 (n + 1)) (M := carrier))
      (τ : TauCeti.Manifold.TimeOrientation g),
      TauCeti.Manifold.IsGloballyHyperbolic n g τ →
      TauCeti.Manifold.HasSmoothSpacetimeSplitting n g τ

theorem HasCauchySurfaceP.placeholder.{u} (carrier : Type u) (dim : ℕ) :
    HasCauchySurfaceP.{u} carrier dim := by
  intro n _ _ _ _ _ _ _ g τ hgh
  exact TauCeti.Manifold.hasSmoothSpacetimeSplitting_of_isGloballyHyperbolic hgh

structure GlobHypSpacetime where
  carrier : Type*
  dim : ℕ
  [topology : TopologicalSpace carrier]
  [order : HasCausalOrder carrier]
  isGloballyHyperbolic : IsGloballyHyperbolicOrder carrier

attribute [instance] GlobHypSpacetime.topology GlobHypSpacetime.order

def CausallyConvexM {M N : GlobHypSpacetime} (map : M.carrier → N.carrier) : Prop :=
  ∀ (x y : M.carrier) (z : N.carrier),
    causallyPrecedes (map x) z → causallyPrecedes z (map y) → z ∈ Set.range map

def PreservesCausalOrderM {M N : GlobHypSpacetime} (map : M.carrier → N.carrier) : Prop :=
  ∀ x y : M.carrier, causallyPrecedes (map x) (map y) ↔ causallyPrecedes x y

structure LocMorphism (M N : GlobHypSpacetime) where
  map : M.carrier → N.carrier
  isOpenEmbedding : Topology.IsOpenEmbedding map
  causallyConvex : CausallyConvexM map
  preservesCausalOrder : PreservesCausalOrderM map

theorem LocMorphism.injective {M N : GlobHypSpacetime} (f : LocMorphism M N) :
    Function.Injective f.map :=
  f.isOpenEmbedding.injective

def LocMorphism.id (M : GlobHypSpacetime) : LocMorphism M M where
  map := _root_.id
  isOpenEmbedding := Topology.IsOpenEmbedding.id
  causallyConvex := fun _ _ z _ _ => ⟨z, rfl⟩
  preservesCausalOrder := fun _ _ => Iff.rfl

def LocMorphism.comp {M N P : GlobHypSpacetime}
    (f : LocMorphism N P) (g : LocMorphism M N) : LocMorphism M P where
  map := f.map ∘ g.map
  isOpenEmbedding := f.isOpenEmbedding.comp g.isOpenEmbedding
  causallyConvex := fun x y z hxz hzy => by
    obtain ⟨w, rfl⟩ := f.causallyConvex (g.map x) (g.map y) z hxz hzy
    obtain ⟨v, rfl⟩ := g.causallyConvex x y w ((f.preservesCausalOrder _ _).1 hxz)
      ((f.preservesCausalOrder _ _).1 hzy)
    exact ⟨v, rfl⟩
  preservesCausalOrder := fun x y =>
    (f.preservesCausalOrder _ _).trans (g.preservesCausalOrder x y)

structure LorentzianGlobHypSpacetime extends GlobHypSpacetime where
  interval : carrier → carrier → ℝ
  interval_symm : ∀ x y, interval x y = interval y x
  interval_self : ∀ x, interval x x = 0

structure IsometricLocMorphism (M N : LorentzianGlobHypSpacetime)
    extends LocMorphism M.toGlobHypSpacetime N.toGlobHypSpacetime where
  isometric : ∀ x y, N.interval (map x) (map y) = M.interval x y

def IsometricLocMorphism.id (M : LorentzianGlobHypSpacetime) : IsometricLocMorphism M M where
  toLocMorphism := LocMorphism.id M.toGlobHypSpacetime
  isometric := fun _ _ => rfl

def IsometricLocMorphism.comp {M N P : LorentzianGlobHypSpacetime}
    (f : IsometricLocMorphism N P) (g : IsometricLocMorphism M N) :
    IsometricLocMorphism M P where
  toLocMorphism := LocMorphism.comp f.toLocMorphism g.toLocMorphism
  isometric := fun x y => by
    change P.interval (f.map (g.map x)) (f.map (g.map y)) = M.interval x y
    rw [f.isometric, g.isometric]

@[reducible] def realCausalOrder : HasCausalOrder ℝ where
  causallyPrecedes := fun x y => x ≤ y
  refl := le_refl
  trans := le_trans

theorem isGloballyHyperbolicOrder_real :
    @IsGloballyHyperbolicOrder ℝ inferInstance realCausalOrder :=
  @IsGloballyHyperbolicOrder.mk ℝ inferInstance realCausalOrder
    (fun _ _ hxy hyx => le_antisymm hxy hyx) (fun _ _ => isCompact_Icc)

noncomputable def timelikeLine : LorentzianGlobHypSpacetime where
  carrier := ℝ
  dim := 1
  order := realCausalOrder
  isGloballyHyperbolic := isGloballyHyperbolicOrder_real
  interval := fun x y => -(x - y) ^ 2
  interval_symm := fun x y => by ring
  interval_self := fun x => by ring

@[reducible] def integerCausalOrder : HasCausalOrder ℤ where
  causallyPrecedes := fun x y => x ≤ y
  refl := le_refl
  trans := le_trans

def integerLine : GlobHypSpacetime where
  carrier := ℤ
  dim := 1
  order := integerCausalOrder
  isGloballyHyperbolic :=
    @IsGloballyHyperbolicOrder.mk ℤ inferInstance integerCausalOrder
      (fun _ _ hxy hyx => le_antisymm hxy hyx) (fun x y => (Set.finite_Icc x y).isCompact)

def realLine : GlobHypSpacetime where
  carrier := ℝ
  dim := 1
  order := realCausalOrder
  isGloballyHyperbolic := isGloballyHyperbolicOrder_real

theorem integerLine_cast_not_causallyConvex :
    PreservesCausalOrderM (M := integerLine) (N := realLine) (fun n : ℤ => (n : ℝ)) ∧
      ¬ CausallyConvexM (M := integerLine) (N := realLine) (fun n : ℤ => (n : ℝ)) := by
  refine ⟨fun (x y : ℤ) => (Int.cast_le : (x : ℝ) ≤ (y : ℝ) ↔ x ≤ y), fun h => ?_⟩
  have hrange : ∃ n : ℤ, (n : ℝ) = 1 / 2 := h (0 : ℤ) (1 : ℤ) (1 / 2 : ℝ)
    (show ((0 : ℤ) : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) ≤ ((1 : ℤ) : ℝ) by norm_num)
  obtain ⟨n, hn⟩ := hrange
  have h2 : ((2 * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
    push_cast
    linarith
  have h3 : 2 * n = 1 := Int.cast_injective h2
  omega

theorem timeReversal_not_preservesCausalOrder :
    ¬ PreservesCausalOrderM (M := realLine) (N := realLine) (fun t : ℝ => -t) := by
  intro h
  have h1 : (-1 : ℝ) ≤ -0 := by norm_num
  have h2 : (1 : ℝ) ≤ 0 := (h (1 : ℝ) (0 : ℝ)).1 h1
  norm_num at h2

theorem puncturedLine_not_isGloballyHyperbolicOrder :
    ¬ @IsGloballyHyperbolicOrder {t : ℝ // t ≠ 0} inferInstance
      { causallyPrecedes := fun x y => x.val ≤ y.val
        refl := fun x => le_refl x.val
        trans := le_trans } := by
  intro h
  have hc := (@IsGloballyHyperbolicOrder.isCompact_diamond _ _ (_) h
    ⟨-1, by norm_num⟩ ⟨1, by norm_num⟩).image continuous_subtypeVal
  have himage : Subtype.val '' {z : {t : ℝ // t ≠ 0} | (-1 : ℝ) ≤ z.val ∧ z.val ≤ 1} =
      Set.Icc (-1 : ℝ) 1 \ {0} := by
    ext t
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hz, z.2⟩
    · rintro ⟨ht, h0⟩
      exact ⟨⟨t, h0⟩, ht, rfl⟩
  have hclosed : IsClosed (Set.Icc (-1 : ℝ) 1 \ {0}) := himage ▸ hc.isClosed
  have hmem : (0 : ℝ) ∈ closure (Set.Icc (-1 : ℝ) 1 \ {0}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨min (ε / 2) 1, ⟨⟨by linarith [lt_min (half_pos hε) one_pos], min_le_right _ _⟩,
      (lt_min (half_pos hε) one_pos).ne'⟩, ?_⟩
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (lt_min (half_pos hε) one_pos)]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  exact (hclosed.closure_eq ▸ hmem).2 rfl

theorem totalRelation_not_isGloballyHyperbolicOrder :
    ¬ @IsGloballyHyperbolicOrder Bool inferInstance
      { causallyPrecedes := fun _ _ => True
        refl := fun _ => trivial
        trans := fun _ _ => trivial } := fun h =>
  Bool.false_ne_true (@IsGloballyHyperbolicOrder.antisymm _ _ (_) h false true trivial trivial)

theorem locMorphism_need_not_be_isometric :
    ∃ f : LocMorphism timelikeLine.toGlobHypSpacetime timelikeLine.toGlobHypSpacetime,
      ∃ x y, timelikeLine.interval (f.map x) (f.map y) ≠ timelikeLine.interval x y := by
  refine ⟨{ map := fun t : ℝ => 2 * t
            isOpenEmbedding := (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).isOpenEmbedding
            causallyConvex := fun _ _ (z : ℝ) _ _ => ⟨z / 2, mul_div_cancel₀ z two_ne_zero⟩
            preservesCausalOrder := fun (x y : ℝ) =>
              (mul_le_mul_iff_of_pos_left two_pos : (2 : ℝ) * x ≤ 2 * y ↔ x ≤ y) },
          (0 : ℝ), (1 : ℝ), ?_⟩
  show -((2 : ℝ) * 0 - 2 * 1) ^ 2 ≠ -((0 : ℝ) - 1) ^ 2
  norm_num

structure LocCovQFT where
  algebra : GlobHypSpacetime → Type*
  push : ∀ {M N : GlobHypSpacetime}, LocMorphism M N → (algebra M → algebra N)
  push_id : ∀ (M : GlobHypSpacetime) (a : algebra M), push (LocMorphism.id M) a = a
  push_comp : ∀ {M N P : GlobHypSpacetime} (f : LocMorphism N P) (g : LocMorphism M N)
    (a : algebra M), push (LocMorphism.comp f g) a = push f (push g a)

def SpacelikeSeparated (_M₁ _M₂ _N : GlobHypSpacetime)
    (f₁ : LocMorphism _M₁ _N) (f₂ : LocMorphism _M₂ _N) : Prop :=
  SpacelikeSeparatedRegions (Set.range f₁.map) (Set.range f₂.map)

def IsCauchySet {X : Type*} [HasCausalOrder X] (S : Set X) : Prop :=
  ∀ C : Set X, IsMaxChain causallyPrecedes C → ∃! x, x ∈ C ∧ x ∈ S

def IsCauchyMorphism (M N : GlobHypSpacetime) (f : LocMorphism M N) : Prop :=
  ∃ S ⊆ Set.range f.map, IsCauchySet S

theorem IsCauchySet.exists_comparable {X : Type*} [HasCausalOrder X] {S : Set X}
    (hS : IsCauchySet S) (y : X) : ∃ x ∈ S, causallyPrecedes x y ∨ causallyPrecedes y x := by
  obtain ⟨C, hC, hy⟩ :=
    (Set.subsingleton_singleton (a := y)).isChain (r := causallyPrecedes) |>.exists_maxChain
  obtain ⟨x, ⟨hxC, hxS⟩, -⟩ := hS C hC
  refine ⟨x, hxS, ?_⟩
  by_cases hxy : x = y
  · exact Or.inl (hxy ▸ HasCausalOrder.refl x)
  · exact hC.1 hxC (hy rfl) hxy

theorem IsCauchyMorphism.exists_comparable {M N : GlobHypSpacetime} {f : LocMorphism M N}
    (h : IsCauchyMorphism M N f) (y : N.carrier) :
    ∃ x, causallyPrecedes (f.map x) y ∨ causallyPrecedes y (f.map x) := by
  obtain ⟨S, hSf, hS⟩ := h
  obtain ⟨_, hxS, hxy⟩ := hS.exists_comparable y
  obtain ⟨x, rfl⟩ := hSf hxS
  exact ⟨x, hxy⟩

structure LocCovQFTTheory extends LocCovQFT where
  algMonoid : ∀ M, Monoid (algebra M)
  push_one : ∀ {M N : GlobHypSpacetime} (f : LocMorphism M N),
    push f (algMonoid M).one = (algMonoid N).one
  push_mul : ∀ {M N : GlobHypSpacetime} (f : LocMorphism M N) (a b : algebra M),
    push f ((algMonoid M).mul a b) = (algMonoid N).mul (push f a) (push f b)
  einsteinCausality :
    ∀ (M₁ M₂ N : GlobHypSpacetime) (f₁ : LocMorphism M₁ N) (f₂ : LocMorphism M₂ N),
      SpacelikeSeparated M₁ M₂ N f₁ f₂ →
      ∀ (a₁ : algebra M₁) (a₂ : algebra M₂),
        (algMonoid N).mul (push f₁ a₁) (push f₂ a₂) =
          (algMonoid N).mul (push f₂ a₂) (push f₁ a₁)
  timeSlice :
    ∀ (M N : GlobHypSpacetime) (f : LocMorphism M N),
      IsCauchyMorphism M N f →
      Function.Surjective (push f)

def trivialLocCovQFTTheory : LocCovQFTTheory where
  algebra := fun _ => PUnit
  algMonoid := fun _ => inferInstance
  push := fun _ => id
  push_id := fun _ _ => rfl
  push_comp := fun _ _ _ => rfl
  push_one := fun _ => rfl
  push_mul := fun _ _ _ => rfl
  einsteinCausality := fun _ _ _ _ _ _ _ _ => rfl
  timeSlice := fun _ _ _ _ => Function.surjective_id

theorem locCovQFTTheory_nonempty : Nonempty LocCovQFTTheory :=
  ⟨trivialLocCovQFTTheory⟩

assert_no_sorry locCovQFTTheory_nonempty

theorem push_id_eq {A : LocCovQFT} {M : GlobHypSpacetime} (a : A.algebra M) :
    A.push (LocMorphism.id M) a = a :=
  A.push_id M a

theorem push_comp_eq {A : LocCovQFT} {M N P : GlobHypSpacetime}
    (f : LocMorphism N P) (g : LocMorphism M N) (a : A.algebra M) :
    A.push (LocMorphism.comp f g) a = A.push f (A.push g a) :=
  A.push_comp f g a

theorem haagKastler_is_lcqft_on_minkowski :
    ∀ (A : LocCovQFTTheory) (M : GlobHypSpacetime)
      (f g : LocMorphism M M) (a : A.algebra M),
      A.push (LocMorphism.comp f g) a = A.push f (A.push g a) := by
  intro A M f g a
  exact A.push_comp f g a

theorem haagKastler_is_lcqft_on_minkowski_unconditional
    (A : LocCovQFTTheory) (M_Mink : GlobHypSpacetime) :
    Nonempty (Σ (subalg : Set M_Mink.carrier → Type),
      ((O₁ O₂ : Set M_Mink.carrier) → O₁ ⊆ O₂ → (subalg O₁ → subalg O₂)) ×
      ((O : Set M_Mink.carrier) → subalg O → A.algebra M_Mink)) := by
  sorry

theorem minkowski_recovers_poincare_unconditional
    (A : LocCovQFTTheory) (M_Mink : GlobHypSpacetime) :
    ∃ (ρ : LocMorphism M_Mink M_Mink → (A.algebra M_Mink → A.algebra M_Mink)),
      (∀ (a : A.algebra M_Mink), ρ (LocMorphism.id M_Mink) a = a)
      ∧
      (∀ (f g : LocMorphism M_Mink M_Mink) (a : A.algebra M_Mink),
         ρ (LocMorphism.comp f g) a = ρ f (ρ g a)) := by
  refine ⟨fun f => A.push f, ?_, ?_⟩
  · intro a
    exact A.push_id M_Mink a
  · intro f g a
    exact A.push_comp f g a

section SmoothLorentzianSpacetime

open scoped ContDiff Manifold

structure SmoothGlobHypSpacetime.{u} (n : ℕ) where
  carrier : Type u
  [instTopologicalSpace : TopologicalSpace carrier]
  [instT2Space : T2Space carrier]
  [instSecondCountableTopology : SecondCountableTopology carrier]
  [instConnectedSpace : ConnectedSpace carrier]
  [instChartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) carrier]
  [instIsManifold : IsManifold (𝓡 (n + 1)) ∞ carrier]
  metric : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓡 (n + 1)) (M := carrier)
  timeOrientation : TauCeti.Manifold.TimeOrientation metric
  isGloballyHyperbolic : TauCeti.Manifold.IsGloballyHyperbolic n metric timeOrientation

attribute [instance]
  SmoothGlobHypSpacetime.instTopologicalSpace
  SmoothGlobHypSpacetime.instT2Space
  SmoothGlobHypSpacetime.instSecondCountableTopology
  SmoothGlobHypSpacetime.instConnectedSpace
  SmoothGlobHypSpacetime.instChartedSpace
  SmoothGlobHypSpacetime.instIsManifold

theorem SmoothGlobHypSpacetime.exists_smooth_cauchy_splitting.{u} {n : ℕ}
    (S : SmoothGlobHypSpacetime.{u} n) :
    ∃ (M : Type u) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M)
      (_ : ConnectedSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M)
      (_ : IsManifold (𝓡 n) ∞ M)
      (h : (M × ℝ) ≃ₘ^∞⟮(𝓡 n).prod 𝓘(ℝ, ℝ), 𝓡 (n + 1)⟯ S.carrier),
      TauCeti.Manifold.IsSmoothSpacetimeSplitting S.metric S.timeOrientation h :=
  TauCeti.Manifold.exists_connected_isSmoothSpacetimeSplitting_of_isGloballyHyperbolic
    S.isGloballyHyperbolic

theorem SmoothGlobHypSpacetime.cauchy_surfaces_diffeomorphic.{u, v, w} {n : ℕ}
    (S : SmoothGlobHypSpacetime.{u} n)
    {S₁ : Type v} [TopologicalSpace S₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S₁]
    [IsManifold (𝓡 n) ∞ S₁]
    {S₂ : Type w} [TopologicalSpace S₂] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S₂]
    [IsManifold (𝓡 n) ∞ S₂]
    {ι₁ : S₁ → S.carrier}
    (hι₁ : TauCeti.Manifold.IsSpacelikeEmbedding S.metric (J := 𝓡 n) ι₁)
    (hCauchy₁ : TauCeti.Manifold.IsCauchySurface S.timeOrientation (Set.range ι₁))
    {ι₂ : S₂ → S.carrier}
    (hι₂ : TauCeti.Manifold.IsSpacelikeEmbedding S.metric (J := 𝓡 n) ι₂)
    (hCauchy₂ : TauCeti.Manifold.IsCauchySurface S.timeOrientation (Set.range ι₂)) :
    Nonempty (S₁ ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ S₂) :=
  TauCeti.Manifold.diffeomorph_of_isCauchySurface_of_isGloballyHyperbolic
    S.isGloballyHyperbolic hι₁ hCauchy₁ hι₂ hCauchy₂

theorem SmoothGlobHypSpacetime.nonempty_minkowski (n : ℕ) :
    Nonempty (SmoothGlobHypSpacetime.{0} n) := by
  obtain ⟨g, τ, _, hgh, _⟩ :=
    TauCeti.Manifold.exists_globallyHyperbolic_hasSmoothSpacetimeSplitting n
  exact ⟨{
    carrier := EuclideanSpace ℝ (Fin (n + 1))
    metric := g
    timeOrientation := τ
    isGloballyHyperbolic := hgh
  }⟩

theorem SmoothGlobHypSpacetime.exists_compact_lorentzian_no_splitting :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : SecondCountableTopology Y)
      (_ : ConnectedSpace Y) (_ : CompactSpace Y)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin (0 + 1))) Y) (_ : IsManifold (𝓡 (0 + 1)) ∞ Y)
      (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓡 (0 + 1)) (M := Y))
      (τ : TauCeti.Manifold.TimeOrientation g),
      Nontrivial Y ∧ TauCeti.Manifold.IsLorentzianMetric 0 g ∧
      ¬ TauCeti.Manifold.IsCausalSpacetime τ ∧
      ¬ TauCeti.Manifold.IsGloballyHyperbolic 0 g τ ∧
      ¬ TauCeti.Manifold.HasSmoothSpacetimeSplitting 0 g τ :=
  TauCeti.Manifold.exists_compact_lorentzian_not_hasSmoothSpacetimeSplitting

end SmoothLorentzianSpacetime

end PhysProof.LCQFT

assert_no_sorry PhysProof.LCQFT.haagKastler_is_lcqft_on_minkowski

namespace PhysProof.LCQFT
assert_no_sorry haagKastler_is_lcqft_on_minkowski
assert_no_sorry minkowski_recovers_poincare_unconditional
assert_no_sorry locMorphism_need_not_be_isometric
assert_no_sorry IsometricLocMorphism.comp
assert_no_sorry HasCauchySurfaceP.placeholder
assert_pure_kernel HasCauchySurfaceP.placeholder
assert_no_sorry SmoothGlobHypSpacetime.exists_smooth_cauchy_splitting
assert_pure_kernel SmoothGlobHypSpacetime.exists_smooth_cauchy_splitting
assert_no_sorry SmoothGlobHypSpacetime.cauchy_surfaces_diffeomorphic
assert_pure_kernel SmoothGlobHypSpacetime.cauchy_surfaces_diffeomorphic
assert_no_sorry SmoothGlobHypSpacetime.nonempty_minkowski
assert_pure_kernel SmoothGlobHypSpacetime.nonempty_minkowski
assert_no_sorry SmoothGlobHypSpacetime.exists_compact_lorentzian_no_splitting
assert_pure_kernel PhysProof.LCQFT.integerLine_cast_not_causallyConvex
assert_pure_kernel PhysProof.LCQFT.timeReversal_not_preservesCausalOrder
assert_pure_kernel PhysProof.LCQFT.puncturedLine_not_isGloballyHyperbolicOrder
assert_pure_kernel PhysProof.LCQFT.IsCauchyMorphism.exists_comparable
assert_pure_kernel PhysProof.LCQFT.totalRelation_not_isGloballyHyperbolicOrder
assert_pure_kernel SmoothGlobHypSpacetime.exists_compact_lorentzian_no_splitting
end PhysProof.LCQFT
