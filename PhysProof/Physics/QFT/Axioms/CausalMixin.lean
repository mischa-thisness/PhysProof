import PhysProof.Physics.QFT.Axioms.LCQFT
import PhysProof.Physics.QFT.Axioms.MinkowskiCausal
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Causal order attached — the optional mixin — The attachment decision of prop-2026-08-05-005, executed in the optional-mixin shape. -/

namespace PhysProof

instance HasCausalOrder.instSubtype {α : Type*} [HasCausalOrder α] (p : α → Prop) :
    HasCausalOrder (Subtype p) where
  causallyPrecedes x y := causallyPrecedes x.val y.val
  refl x := HasCausalOrder.refl x.val
  trans := fun hxy hyz => HasCausalOrder.trans hxy hyz

@[simp] theorem causallyPrecedes_subtype_iff {α : Type*} [HasCausalOrder α]
    {p : α → Prop} (x y : Subtype p) :
    causallyPrecedes x y ↔ causallyPrecedes x.val y.val :=
  Iff.rfl

structure IsCausalSymmetry (g : MinkowskiSpace → MinkowskiSpace) : Prop where
  map_precedes : ∀ x y, MinkowskiPrecedes x y → MinkowskiPrecedes (g x) (g y)
  exists_inverse : ∃ g' : MinkowskiSpace → MinkowskiSpace,
    (∀ x y, MinkowskiPrecedes x y → MinkowskiPrecedes (g' x) (g' y)) ∧
    Function.LeftInverse g' g ∧ Function.RightInverse g' g

theorem IsCausalSymmetry.injective {g : MinkowskiSpace → MinkowskiSpace}
    (hg : IsCausalSymmetry g) : Function.Injective g := by
  obtain ⟨g', -, hli, -⟩ := hg.exists_inverse
  exact hli.injective

theorem IsCausalSymmetry.reflect {g : MinkowskiSpace → MinkowskiSpace}
    (hg : IsCausalSymmetry g) {x y : MinkowskiSpace}
    (h : MinkowskiPrecedes (g x) (g y)) : MinkowskiPrecedes x y := by
  obtain ⟨g', hg', hli, -⟩ := hg.exists_inverse
  have hxy := hg' _ _ h
  rwa [hli x, hli y] at hxy

theorem isCausalSymmetry_id : IsCausalSymmetry (id : MinkowskiSpace → MinkowskiSpace) :=
  ⟨fun _ _ h => h, ⟨id, fun _ _ h => h, fun _ => rfl, fun _ => rfl⟩⟩

theorem IsLorentzMap.isCausalSymmetry {L L' : MinkowskiSpace → MinkowskiSpace}
    (hL : IsLorentzMap L) (hO : IsOrthochronous L)
    (hL' : IsLorentzMap L') (hO' : IsOrthochronous L')
    (hli : Function.LeftInverse L' L) (hri : Function.RightInverse L' L) :
    IsCausalSymmetry L :=
  ⟨fun _ _ h => minkowskiPrecedes_lorentz_invariant hL hO h,
   ⟨L', fun _ _ h => minkowskiPrecedes_lorentz_invariant hL' hO' h, hli, hri⟩⟩

theorem isCausalSymmetry_translation (a : MinkowskiSpace) :
    IsCausalSymmetry (fun x => x + a) := by
  refine ⟨fun _ _ h => minkowskiPrecedes_translation_invariant a h,
    ⟨fun x => x + (-a), fun _ _ h => minkowskiPrecedes_translation_invariant (-a) h,
     ?_, ?_⟩⟩
  · intro x
    simp
  · intro x
    simp

theorem SpacelikeSeparated.image {g : MinkowskiSpace → MinkowskiSpace}
    (hg : IsCausalSymmetry g) {x y : MinkowskiSpace}
    (h : SpacelikeSeparated x y) : SpacelikeSeparated (g x) (g y) :=
  ⟨fun hc => h.1 (hg.reflect hc), fun hc => h.2 (hg.reflect hc)⟩

theorem SpacelikeSeparatedRegions.image {g : MinkowskiSpace → MinkowskiSpace}
    (hg : IsCausalSymmetry g) {O₁ O₂ : Set MinkowskiSpace}
    (h : SpacelikeSeparatedRegions O₁ O₂) :
    SpacelikeSeparatedRegions (g '' O₁) (g '' O₂) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact (h x hx y hy).image hg

theorem spacelikeSeparatedRegions_nonvacuous :
    ∃ O₁ O₂ : Set MinkowskiSpace, O₁.Nonempty ∧ O₂.Nonempty ∧
      SpacelikeSeparatedRegions O₁ O₂ := by
  refine ⟨{0}, {![0, 1, 0, 0]}, ⟨0, rfl⟩, ⟨![0, 1, 0, 0], rfl⟩, ?_⟩
  intro x hx y hy
  rw [Set.mem_singleton_iff] at hx hy
  subst hx
  subst hy
  exact spacelikeSeparated_spatial_displacement

namespace LCQFT

def einsteinCausalityOn (M : GlobHypSpacetime)
    {A : Type*} (alg : Set M.carrier → A) (commutes : A → A → Prop) : Prop :=
  localityIsTypeable alg commutes

theorem minkowskiPrecedes_antisymm {x y : MinkowskiSpace} (hxy : MinkowskiPrecedes x y)
    (hyx : MinkowskiPrecedes y x) : x = y := by
  have h0 : x 0 = y 0 := le_antisymm hxy.1 hyx.1
  have h := hxy.2
  rw [lorentzInner_apply] at h
  simp only [Pi.sub_apply, h0, sub_self, mul_zero, neg_zero, zero_add] at h
  have h1 : y 1 - x 1 = 0 := by
    nlinarith [sq_nonneg (y 1 - x 1), sq_nonneg (y 2 - x 2), sq_nonneg (y 3 - x 3)]
  have h2 : y 2 - x 2 = 0 := by
    nlinarith [sq_nonneg (y 1 - x 1), sq_nonneg (y 2 - x 2), sq_nonneg (y 3 - x 3)]
  have h3 : y 3 - x 3 = 0 := by
    nlinarith [sq_nonneg (y 1 - x 1), sq_nonneg (y 2 - x 2), sq_nonneg (y 3 - x 3)]
  funext i
  fin_cases i
  · exact h0
  · exact (sub_eq_zero.1 h1).symm
  · exact (sub_eq_zero.1 h2).symm
  · exact (sub_eq_zero.1 h3).symm

theorem isClosed_minkowskiFuture (x : MinkowskiSpace) : IsClosed {z | MinkowskiPrecedes x z} := by
  have h1 : IsClosed {z : MinkowskiSpace | x 0 ≤ z 0} := isClosed_le (by fun_prop) (by fun_prop)
  have h2 : IsClosed {z : MinkowskiSpace | lorentzInner (z - x) (z - x) ≤ 0} := by
    simp only [lorentzInner_apply, Pi.sub_apply]
    exact isClosed_le (by fun_prop) (by fun_prop)
  exact h1.inter h2

theorem isClosed_minkowskiPast (y : MinkowskiSpace) : IsClosed {z | MinkowskiPrecedes z y} := by
  have h1 : IsClosed {z : MinkowskiSpace | z 0 ≤ y 0} := isClosed_le (by fun_prop) (by fun_prop)
  have h2 : IsClosed {z : MinkowskiSpace | lorentzInner (y - z) (y - z) ≤ 0} := by
    simp only [lorentzInner_apply, Pi.sub_apply]
    exact isClosed_le (by fun_prop) (by fun_prop)
  exact h1.inter h2

theorem abs_sub_le_of_minkowskiPrecedes {x z : MinkowskiSpace} (h : MinkowskiPrecedes x z)
    (i : Fin 4) : |z i - x i| ≤ z 0 - x 0 := by
  obtain ⟨h0, h1⟩ := h
  rw [lorentzInner_apply] at h1
  simp only [Pi.sub_apply] at h1
  refine abs_le_of_sq_le_sq ?_ (by linarith)
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    nlinarith [sq_nonneg (z 1 - x 1), sq_nonneg (z 2 - x 2), sq_nonneg (z 3 - x 3)]

theorem isCompact_minkowskiDiamond (x y : MinkowskiSpace) :
    IsCompact {z | MinkowskiPrecedes x z ∧ MinkowskiPrecedes z y} := by
  refine IsCompact.of_isClosed_subset
    (isCompact_Icc (a := fun i => x i - (y 0 - x 0)) (b := fun i => x i + (y 0 - x 0)))
    ((isClosed_minkowskiFuture x).inter (isClosed_minkowskiPast y)) ?_
  rintro z ⟨hxz, hzy⟩
  have hi := fun i => abs_le.1 (abs_sub_le_of_minkowskiPrecedes hxz i)
  have h0 := hzy.1
  exact ⟨fun i => by linarith [(hi i).1], fun i => by linarith [(hi i).2]⟩

@[reducible] def minkowskiGlobHyp : GlobHypSpacetime where
  carrier := MinkowskiSpace
  dim := 4
  isGloballyHyperbolic :=
    { antisymm := fun _ _ => minkowskiPrecedes_antisymm
      isCompact_diamond := isCompact_minkowskiDiamond }
  hasCauchySurface := HasCauchySurfaceP.placeholder _ _

theorem minkowskiGlobHyp_causal_order_is_minkowskiPrecedes :
    (causallyPrecedes (α := minkowskiGlobHyp.carrier)) = MinkowskiPrecedes :=
  rfl

theorem minkowskiGlobHyp_causallyPrecedes_iff (x y : minkowskiGlobHyp.carrier) :
    causallyPrecedes x y ↔ MinkowskiPrecedes x y :=
  Iff.rfl

structure ConvexRegion where
  set : Set MinkowskiSpace
  convex : ∀ x ∈ set, ∀ y ∈ set, ∀ z, MinkowskiPrecedes x z → MinkowskiPrecedes z y → z ∈ set

def ConvexRegion.univ : ConvexRegion where
  set := Set.univ
  convex := fun _ _ _ _ _ _ _ => Set.mem_univ _

def ConvexRegion.point (p : MinkowskiSpace) : ConvexRegion where
  set := {p}
  convex := by
    rintro x rfl y rfl z hxz hzy
    exact (minkowskiPrecedes_antisymm hxz hzy).symm

def ConvexRegion.image {g : MinkowskiSpace → MinkowskiSpace} (hg : IsCausalSymmetry g)
    (O : ConvexRegion) : ConvexRegion where
  set := g '' O.set
  convex := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ z hxz hzy
    obtain ⟨g', -, -, hri⟩ := id hg.exists_inverse
    rw [← hri z] at hxz hzy ⊢
    exact ⟨g' z, O.convex x hx y hy _ (hg.reflect hxz) (hg.reflect hzy), rfl⟩

theorem ConvexRegion.isGloballyHyperbolicOrder (O : ConvexRegion) :
    IsGloballyHyperbolicOrder ↥O.set where
  antisymm := fun _ _ hxy hyx => Subtype.ext (minkowskiPrecedes_antisymm hxy hyx)
  isCompact_diamond := fun x y => by
    rw [Subtype.isCompact_iff]
    convert isCompact_minkowskiDiamond x.val y.val using 1
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · rintro ⟨hxz, hzy⟩
      exact ⟨⟨z, O.convex _ x.2 _ y.2 z hxz hzy⟩, ⟨hxz, hzy⟩, rfl⟩

@[reducible] def minkowskiRegion (O : ConvexRegion) : GlobHypSpacetime where
  carrier := ↥O.set
  dim := 4
  isGloballyHyperbolic := O.isGloballyHyperbolicOrder
  hasCauchySurface := HasCauchySurfaceP.placeholder _ _

def minkowskiRegionEmbed (O : ConvexRegion) :
    LocMorphism (minkowskiRegion O) minkowskiGlobHyp where
  map := Subtype.val
  injective := Subtype.val_injective
  causallyConvex := fun x y z hxz hzy => ⟨⟨z, O.convex _ x.2 _ y.2 z hxz hzy⟩, rfl⟩
  preservesCausalOrder := fun _ _ => Iff.rfl

def minkowskiRegionIncl {O₁ O₂ : ConvexRegion} (h : O₁.set ⊆ O₂.set) :
    LocMorphism (minkowskiRegion O₁) (minkowskiRegion O₂) where
  map := Set.inclusion h
  injective := Set.inclusion_injective h
  causallyConvex := fun x y z hxz hzy =>
    ⟨⟨z.val, O₁.convex _ x.2 _ y.2 z.val hxz hzy⟩, rfl⟩
  preservesCausalOrder := fun _ _ => Iff.rfl

theorem minkowskiRegionIncl_refl (O : ConvexRegion) :
    minkowskiRegionIncl (Set.Subset.refl O.set) = LocMorphism.id (minkowskiRegion O) :=
  rfl

theorem minkowskiRegionIncl_trans {O₁ O₂ O₃ : ConvexRegion}
    (h₁ : O₁.set ⊆ O₂.set) (h₂ : O₂.set ⊆ O₃.set) :
    minkowskiRegionIncl (h₁.trans h₂)
      = LocMorphism.comp (minkowskiRegionIncl h₂) (minkowskiRegionIncl h₁) :=
  rfl

theorem minkowskiRegionEmbed_incl {O₁ O₂ : ConvexRegion} (h : O₁.set ⊆ O₂.set) :
    LocMorphism.comp (minkowskiRegionEmbed O₂) (minkowskiRegionIncl h)
      = minkowskiRegionEmbed O₁ :=
  rfl

def canonicalNet (A : LocCovQFTTheory) (O : ConvexRegion) : Type _ :=
  A.algebra (minkowskiRegion O)

def canonicalIncl (A : LocCovQFTTheory) {O₁ O₂ : ConvexRegion} (h : O₁.set ⊆ O₂.set) :
    canonicalNet A O₁ → canonicalNet A O₂ :=
  A.push (minkowskiRegionIncl h)

def canonicalEmbed (A : LocCovQFTTheory) (O : ConvexRegion) :
    canonicalNet A O → A.algebra minkowskiGlobHyp :=
  A.push (minkowskiRegionEmbed O)

theorem canonicalIncl_refl (A : LocCovQFTTheory) (O : ConvexRegion)
    (x : canonicalNet A O) : canonicalIncl A (Set.Subset.refl O.set) x = x := by
  show A.push (minkowskiRegionIncl (Set.Subset.refl O.set)) x = x
  rw [minkowskiRegionIncl_refl]
  exact A.push_id _ x

theorem canonicalIncl_trans (A : LocCovQFTTheory) {O₁ O₂ O₃ : ConvexRegion}
    (h₁ : O₁.set ⊆ O₂.set) (h₂ : O₂.set ⊆ O₃.set) (x : canonicalNet A O₁) :
    canonicalIncl A (h₁.trans h₂) x = canonicalIncl A h₂ (canonicalIncl A h₁ x) := by
  show A.push (minkowskiRegionIncl (h₁.trans h₂)) x
      = A.push (minkowskiRegionIncl h₂) (A.push (minkowskiRegionIncl h₁) x)
  rw [minkowskiRegionIncl_trans h₁ h₂]
  exact A.push_comp _ _ x

theorem canonicalEmbed_incl (A : LocCovQFTTheory) {O₁ O₂ : ConvexRegion}
    (h : O₁.set ⊆ O₂.set) (x : canonicalNet A O₁) :
    canonicalEmbed A O₂ (canonicalIncl A h x) = canonicalEmbed A O₁ x := by
  show A.push (minkowskiRegionEmbed O₂) (A.push (minkowskiRegionIncl h) x)
      = A.push (minkowskiRegionEmbed O₁) x
  rw [← minkowskiRegionEmbed_incl h]
  exact (A.push_comp _ _ x).symm

theorem spacelikeSeparatedRegions_locMorphism_separated {O₁ O₂ : ConvexRegion}
    (h : SpacelikeSeparatedRegions O₁.set O₂.set) :
    SpacelikeSeparated (minkowskiRegion O₁) (minkowskiRegion O₂) minkowskiGlobHyp
      (minkowskiRegionEmbed O₁) (minkowskiRegionEmbed O₂) := by
  change Disjoint (Set.range (minkowskiRegionEmbed O₁).map)
      (Set.range (minkowskiRegionEmbed O₂).map)
  have h₁ : Set.range (minkowskiRegionEmbed O₁).map = O₁.set := Subtype.range_val
  have h₂ : Set.range (minkowskiRegionEmbed O₂).map = O₂.set := Subtype.range_val
  rw [h₁, h₂, Set.disjoint_left]
  intro x hx₁ hx₂
  exact not_spacelikeSeparated_self x (h x hx₁ x hx₂)

def causalSymmetryMorphism {g : MinkowskiSpace → MinkowskiSpace}
    (hg : IsCausalSymmetry g) : LocMorphism minkowskiGlobHyp minkowskiGlobHyp where
  map := g
  injective := hg.injective
  causallyConvex := fun _ _ z _ _ => by
    obtain ⟨g', -, -, hri⟩ := id hg.exists_inverse
    exact ⟨g' z, hri z⟩
  preservesCausalOrder := fun x y => ⟨hg.reflect, hg.map_precedes x y⟩

def causalSymmetryOnRegion {g : MinkowskiSpace → MinkowskiSpace}
    (hg : IsCausalSymmetry g) (O : ConvexRegion) :
    LocMorphism (minkowskiRegion O) (minkowskiRegion (O.image hg)) where
  map := fun x => ⟨g x.val, ⟨x.val, x.property, rfl⟩⟩
  injective := fun _ _ hxy => Subtype.ext (hg.injective (congrArg Subtype.val hxy))
  causallyConvex := fun _ _ z _ _ => by
    obtain ⟨_, x, hx, rfl⟩ := z
    exact ⟨⟨x, hx⟩, rfl⟩
  preservesCausalOrder := fun x y => ⟨hg.reflect, hg.map_precedes x.val y.val⟩

theorem causalSymmetry_embed_comm {g : MinkowskiSpace → MinkowskiSpace}
    (hg : IsCausalSymmetry g) (O : ConvexRegion) :
    LocMorphism.comp (minkowskiRegionEmbed (O.image hg)) (causalSymmetryOnRegion hg O)
      = LocMorphism.comp (causalSymmetryMorphism hg) (minkowskiRegionEmbed O) :=
  rfl

theorem canonical_covariance (A : LocCovQFTTheory) {g : MinkowskiSpace → MinkowskiSpace}
    (hg : IsCausalSymmetry g) (O : ConvexRegion) (x : canonicalNet A O) :
    canonicalEmbed A (O.image hg) (A.push (causalSymmetryOnRegion hg O) x)
      = A.push (causalSymmetryMorphism hg) (canonicalEmbed A O x) := by
  change A.push (minkowskiRegionEmbed (O.image hg)) (A.push (causalSymmetryOnRegion hg O) x)
      = A.push (causalSymmetryMorphism hg) (A.push (minkowskiRegionEmbed O) x)
  exact (A.push_comp (minkowskiRegionEmbed (O.image hg))
    (causalSymmetryOnRegion hg O) x).symm.trans
      (A.push_comp (causalSymmetryMorphism hg) (minkowskiRegionEmbed O) x)

theorem haagKastler_is_lcqft_on_minkowski_causal (A : LocCovQFTTheory) :
    (∀ (O : ConvexRegion) (x : canonicalNet A O),
        canonicalIncl A (Set.Subset.refl O.set) x = x)
    ∧ (∀ (O₁ O₂ O₃ : ConvexRegion) (h₁ : O₁.set ⊆ O₂.set) (h₂ : O₂.set ⊆ O₃.set)
        (x : canonicalNet A O₁),
        canonicalIncl A (h₁.trans h₂) x = canonicalIncl A h₂ (canonicalIncl A h₁ x))
    ∧ (∀ (O₁ O₂ : ConvexRegion) (h : O₁.set ⊆ O₂.set) (x : canonicalNet A O₁),
        canonicalEmbed A O₂ (canonicalIncl A h x) = canonicalEmbed A O₁ x)
    ∧ (∀ (O₁ O₂ : ConvexRegion), SpacelikeSeparatedRegions O₁.set O₂.set →
        SpacelikeSeparated (minkowskiRegion O₁) (minkowskiRegion O₂) minkowskiGlobHyp
          (minkowskiRegionEmbed O₁) (minkowskiRegionEmbed O₂))
    ∧ (∀ (g : MinkowskiSpace → MinkowskiSpace) (hg : IsCausalSymmetry g)
        (O : ConvexRegion) (x : canonicalNet A O),
        canonicalEmbed A (O.image hg) (A.push (causalSymmetryOnRegion hg O) x)
          = A.push (causalSymmetryMorphism hg) (canonicalEmbed A O x)) :=
  ⟨canonicalIncl_refl A,
   fun _ _ _ h₁ h₂ x => canonicalIncl_trans A h₁ h₂ x,
   fun _ _ h x => canonicalEmbed_incl A h x,
   fun _ _ h => spacelikeSeparatedRegions_locMorphism_separated h,
   fun _ hg O x => canonical_covariance A hg O x⟩

example (A : LocCovQFTTheory) (O : ConvexRegion) (x : canonicalNet A O) :
    canonicalEmbed A (O.image isCausalSymmetry_id) (A.push (causalSymmetryOnRegion isCausalSymmetry_id O) x)
      = A.push (causalSymmetryMorphism isCausalSymmetry_id) (canonicalEmbed A O x) :=
  canonical_covariance A isCausalSymmetry_id O x

end LCQFT

assert_pure_kernel IsCausalSymmetry.injective
assert_pure_kernel IsCausalSymmetry.reflect
assert_pure_kernel isCausalSymmetry_id
assert_pure_kernel IsLorentzMap.isCausalSymmetry
assert_pure_kernel isCausalSymmetry_translation
assert_pure_kernel SpacelikeSeparated.image
assert_pure_kernel SpacelikeSeparatedRegions.image
assert_pure_kernel spacelikeSeparatedRegions_nonvacuous
assert_no_sorry PhysProof.LCQFT.isCompact_minkowskiDiamond
assert_no_sorry PhysProof.LCQFT.ConvexRegion.isGloballyHyperbolicOrder
assert_no_sorry PhysProof.LCQFT.einsteinCausalityOn
assert_no_sorry PhysProof.LCQFT.minkowskiGlobHyp_causal_order_is_minkowskiPrecedes
assert_no_sorry PhysProof.LCQFT.canonicalIncl_refl
assert_no_sorry PhysProof.LCQFT.canonicalIncl_trans
assert_no_sorry PhysProof.LCQFT.canonicalEmbed_incl
assert_no_sorry PhysProof.LCQFT.spacelikeSeparatedRegions_locMorphism_separated
assert_no_sorry PhysProof.LCQFT.canonical_covariance
assert_no_sorry PhysProof.LCQFT.haagKastler_is_lcqft_on_minkowski_causal

end PhysProof
