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

class CausalOrderOn (M : GlobHypSpacetime) where
  order : HasCausalOrder M.carrier

instance CausalOrderOn.toHasCausalOrder (M : GlobHypSpacetime) [c : CausalOrderOn M] :
    HasCausalOrder M.carrier :=
  c.order

def einsteinCausalityOn (M : GlobHypSpacetime) [CausalOrderOn M]
    {A : Type*} (alg : Set M.carrier → A) (commutes : A → A → Prop) : Prop :=
  localityIsTypeable alg commutes

@[reducible] def minkowskiGlobHyp : GlobHypSpacetime where
  carrier := MinkowskiSpace
  dim := 4
  isGloballyHyperbolic := IsGloballyHyperbolicP.placeholder _ _
  hasCauchySurface := HasCauchySurfaceP.placeholder _ _

instance : CausalOrderOn minkowskiGlobHyp :=
  ⟨inferInstanceAs (HasCausalOrder MinkowskiSpace)⟩

theorem minkowskiGlobHyp_causal_order_is_minkowskiPrecedes :
    (causallyPrecedes (α := minkowskiGlobHyp.carrier)) = MinkowskiPrecedes :=
  rfl

theorem minkowskiGlobHyp_causallyPrecedes_iff (x y : minkowskiGlobHyp.carrier) :
    causallyPrecedes x y ↔ MinkowskiPrecedes x y :=
  Iff.rfl

@[reducible] def minkowskiRegion (O : Set MinkowskiSpace) : GlobHypSpacetime where
  carrier := ↥O
  dim := 4
  isGloballyHyperbolic := IsGloballyHyperbolicP.placeholder _ _
  hasCauchySurface := HasCauchySurfaceP.placeholder _ _

instance (O : Set MinkowskiSpace) : CausalOrderOn (minkowskiRegion O) :=
  ⟨inferInstanceAs (HasCausalOrder ↥O)⟩

def minkowskiRegionEmbed (O : Set MinkowskiSpace) :
    LocMorphism (minkowskiRegion O) minkowskiGlobHyp where
  map := Subtype.val
  injective := Subtype.val_injective
  causallyConvex := CausallyConvexM.placeholder _
  preservesOrientation := PreservesOrientationM.placeholder _

def minkowskiRegionIncl {O₁ O₂ : Set MinkowskiSpace} (h : O₁ ⊆ O₂) :
    LocMorphism (minkowskiRegion O₁) (minkowskiRegion O₂) where
  map := Set.inclusion h
  injective := Set.inclusion_injective h
  causallyConvex := CausallyConvexM.placeholder _
  preservesOrientation := PreservesOrientationM.placeholder _

theorem minkowskiRegionIncl_refl (O : Set MinkowskiSpace) :
    minkowskiRegionIncl (Set.Subset.refl O) = LocMorphism.id (minkowskiRegion O) :=
  rfl

theorem minkowskiRegionIncl_trans {O₁ O₂ O₃ : Set MinkowskiSpace}
    (h₁ : O₁ ⊆ O₂) (h₂ : O₂ ⊆ O₃) :
    minkowskiRegionIncl (h₁.trans h₂)
      = LocMorphism.comp (minkowskiRegionIncl h₂) (minkowskiRegionIncl h₁) :=
  rfl

theorem minkowskiRegionEmbed_incl {O₁ O₂ : Set MinkowskiSpace} (h : O₁ ⊆ O₂) :
    LocMorphism.comp (minkowskiRegionEmbed O₂) (minkowskiRegionIncl h)
      = minkowskiRegionEmbed O₁ :=
  rfl

def canonicalNet (A : LocCovQFTTheory) (O : Set MinkowskiSpace) : Type _ :=
  A.algebra (minkowskiRegion O)

def canonicalIncl (A : LocCovQFTTheory) {O₁ O₂ : Set MinkowskiSpace} (h : O₁ ⊆ O₂) :
    canonicalNet A O₁ → canonicalNet A O₂ :=
  A.push (minkowskiRegionIncl h)

def canonicalEmbed (A : LocCovQFTTheory) (O : Set MinkowskiSpace) :
    canonicalNet A O → A.algebra minkowskiGlobHyp :=
  A.push (minkowskiRegionEmbed O)

theorem canonicalIncl_refl (A : LocCovQFTTheory) (O : Set MinkowskiSpace)
    (x : canonicalNet A O) : canonicalIncl A (Set.Subset.refl O) x = x := by
  show A.push (minkowskiRegionIncl (Set.Subset.refl O)) x = x
  rw [minkowskiRegionIncl_refl]
  exact A.push_id _ x

theorem canonicalIncl_trans (A : LocCovQFTTheory) {O₁ O₂ O₃ : Set MinkowskiSpace}
    (h₁ : O₁ ⊆ O₂) (h₂ : O₂ ⊆ O₃) (x : canonicalNet A O₁) :
    canonicalIncl A (h₁.trans h₂) x = canonicalIncl A h₂ (canonicalIncl A h₁ x) := by
  show A.push (minkowskiRegionIncl (h₁.trans h₂)) x
      = A.push (minkowskiRegionIncl h₂) (A.push (minkowskiRegionIncl h₁) x)
  rw [minkowskiRegionIncl_trans h₁ h₂]
  exact A.push_comp _ _ x

theorem canonicalEmbed_incl (A : LocCovQFTTheory) {O₁ O₂ : Set MinkowskiSpace}
    (h : O₁ ⊆ O₂) (x : canonicalNet A O₁) :
    canonicalEmbed A O₂ (canonicalIncl A h x) = canonicalEmbed A O₁ x := by
  show A.push (minkowskiRegionEmbed O₂) (A.push (minkowskiRegionIncl h) x)
      = A.push (minkowskiRegionEmbed O₁) x
  rw [← minkowskiRegionEmbed_incl h]
  exact (A.push_comp _ _ x).symm

theorem spacelikeSeparatedRegions_locMorphism_separated {O₁ O₂ : Set MinkowskiSpace}
    (h : SpacelikeSeparatedRegions O₁ O₂) :
    SpacelikeSeparated (minkowskiRegion O₁) (minkowskiRegion O₂) minkowskiGlobHyp
      (minkowskiRegionEmbed O₁) (minkowskiRegionEmbed O₂) := by
  change Disjoint (Set.range (minkowskiRegionEmbed O₁).map)
      (Set.range (minkowskiRegionEmbed O₂).map)
  have h₁ : Set.range (minkowskiRegionEmbed O₁).map = O₁ := Subtype.range_val
  have h₂ : Set.range (minkowskiRegionEmbed O₂).map = O₂ := Subtype.range_val
  rw [h₁, h₂, Set.disjoint_left]
  intro x hx₁ hx₂
  exact not_spacelikeSeparated_self x (h x hx₁ x hx₂)

def causalSymmetryMorphism {g : MinkowskiSpace → MinkowskiSpace}
    (hg : IsCausalSymmetry g) : LocMorphism minkowskiGlobHyp minkowskiGlobHyp where
  map := g
  injective := hg.injective
  causallyConvex := CausallyConvexM.placeholder _
  preservesOrientation := PreservesOrientationM.placeholder _

def causalSymmetryOnRegion {g : MinkowskiSpace → MinkowskiSpace}
    (hg : IsCausalSymmetry g) (O : Set MinkowskiSpace) :
    LocMorphism (minkowskiRegion O) (minkowskiRegion (g '' O)) where
  map := fun x => ⟨g x.val, ⟨x.val, x.property, rfl⟩⟩
  injective := fun _ _ hxy => Subtype.ext (hg.injective (congrArg Subtype.val hxy))
  causallyConvex := CausallyConvexM.placeholder _
  preservesOrientation := PreservesOrientationM.placeholder _

theorem causalSymmetry_embed_comm {g : MinkowskiSpace → MinkowskiSpace}
    (hg : IsCausalSymmetry g) (O : Set MinkowskiSpace) :
    LocMorphism.comp (minkowskiRegionEmbed (g '' O)) (causalSymmetryOnRegion hg O)
      = LocMorphism.comp (causalSymmetryMorphism hg) (minkowskiRegionEmbed O) :=
  rfl

theorem canonical_covariance (A : LocCovQFTTheory) {g : MinkowskiSpace → MinkowskiSpace}
    (hg : IsCausalSymmetry g) (O : Set MinkowskiSpace) (x : canonicalNet A O) :
    canonicalEmbed A (g '' O) (A.push (causalSymmetryOnRegion hg O) x)
      = A.push (causalSymmetryMorphism hg) (canonicalEmbed A O x) := by
  change A.push (minkowskiRegionEmbed (g '' O)) (A.push (causalSymmetryOnRegion hg O) x)
      = A.push (causalSymmetryMorphism hg) (A.push (minkowskiRegionEmbed O) x)
  exact (A.push_comp (minkowskiRegionEmbed (g '' O))
    (causalSymmetryOnRegion hg O) x).symm.trans
      (A.push_comp (causalSymmetryMorphism hg) (minkowskiRegionEmbed O) x)

theorem haagKastler_is_lcqft_on_minkowski_causal (A : LocCovQFTTheory) :
    (∀ (O : Set MinkowskiSpace) (x : canonicalNet A O),
        canonicalIncl A (Set.Subset.refl O) x = x)
    ∧ (∀ (O₁ O₂ O₃ : Set MinkowskiSpace) (h₁ : O₁ ⊆ O₂) (h₂ : O₂ ⊆ O₃)
        (x : canonicalNet A O₁),
        canonicalIncl A (h₁.trans h₂) x = canonicalIncl A h₂ (canonicalIncl A h₁ x))
    ∧ (∀ (O₁ O₂ : Set MinkowskiSpace) (h : O₁ ⊆ O₂) (x : canonicalNet A O₁),
        canonicalEmbed A O₂ (canonicalIncl A h x) = canonicalEmbed A O₁ x)
    ∧ (∀ (O₁ O₂ : Set MinkowskiSpace), SpacelikeSeparatedRegions O₁ O₂ →
        SpacelikeSeparated (minkowskiRegion O₁) (minkowskiRegion O₂) minkowskiGlobHyp
          (minkowskiRegionEmbed O₁) (minkowskiRegionEmbed O₂))
    ∧ (∀ (g : MinkowskiSpace → MinkowskiSpace) (hg : IsCausalSymmetry g)
        (O : Set MinkowskiSpace) (x : canonicalNet A O),
        canonicalEmbed A (g '' O) (A.push (causalSymmetryOnRegion hg O) x)
          = A.push (causalSymmetryMorphism hg) (canonicalEmbed A O x)) :=
  ⟨canonicalIncl_refl A,
   fun _ _ _ h₁ h₂ x => canonicalIncl_trans A h₁ h₂ x,
   fun _ _ h x => canonicalEmbed_incl A h x,
   fun _ _ h => spacelikeSeparatedRegions_locMorphism_separated h,
   fun _ hg O x => canonical_covariance A hg O x⟩

example (carrier : Type) : GlobHypSpacetime :=
  { carrier := carrier, dim := 4,
    isGloballyHyperbolic := IsGloballyHyperbolicP.placeholder _ _,
    hasCauchySurface := HasCauchySurfaceP.placeholder _ _ }

example (A : LocCovQFTTheory) (O : Set MinkowskiSpace) (x : canonicalNet A O) :
    canonicalEmbed A (id '' O) (A.push (causalSymmetryOnRegion isCausalSymmetry_id O) x)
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
assert_no_sorry PhysProof.LCQFT.CausalOrderOn
assert_no_sorry PhysProof.LCQFT.einsteinCausalityOn
assert_no_sorry PhysProof.LCQFT.minkowskiGlobHyp_causal_order_is_minkowskiPrecedes
assert_no_sorry PhysProof.LCQFT.canonicalIncl_refl
assert_no_sorry PhysProof.LCQFT.canonicalIncl_trans
assert_no_sorry PhysProof.LCQFT.canonicalEmbed_incl
assert_no_sorry PhysProof.LCQFT.spacelikeSeparatedRegions_locMorphism_separated
assert_no_sorry PhysProof.LCQFT.canonical_covariance
assert_no_sorry PhysProof.LCQFT.haagKastler_is_lcqft_on_minkowski_causal

end PhysProof
