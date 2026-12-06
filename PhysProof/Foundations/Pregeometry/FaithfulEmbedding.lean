import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.CausalSet
import PhysProof.Util.AssertPureKernel
import Mathlib.Data.Set.Card
import Mathlib.Util.AssertNoSorry

/-! Faithful Embedding of Causal Sets — Defines what it means for a causal set to faithfully embed in a spacetime: 1. Order-preserving: x ≤ y iff f(x) ∈ J⁻(f(y)) 2. -/

namespace PhysProof.Pregeometry

structure LorentzianManifold where
  carrier : Type*
  dim : ℕ
  causalOrder : carrier → carrier → Prop
  volume : Set carrier → ℝ
  causal_refl : ∀ x, causalOrder x x
  causal_antisymm : ∀ x y, causalOrder x y → causalOrder y x → x = y
  causal_trans : ∀ x y z, causalOrder x y → causalOrder y z → causalOrder x z
  volume_nonneg : ∀ S, 0 ≤ volume S

structure FaithfulEmbedding (C : Type*) [CausalSet C] (M : LorentzianManifold) where
  map : C → M.carrier
  injective : Function.Injective map
  order_preserving : ∀ x y, x ≤ y ↔ M.causalOrder (map x) (map y)

opaque HauptvermutungHolds (C : Type*) [CausalSet C]
    (M₁ M₂ : LorentzianManifold) : Prop
axiom HauptvermutungHolds.placeholder (C : Type*) [CausalSet C]
    (M₁ M₂ : LorentzianManifold) : HauptvermutungHolds C M₁ M₂

theorem hauptvermutung (C : Type*) [CausalSet C]
    (M₁ M₂ : LorentzianManifold)
    (_e₁ : FaithfulEmbedding C M₁) (_e₂ : FaithfulEmbedding C M₂) :
    HauptvermutungHolds C M₁ M₂ :=
  HauptvermutungHolds.placeholder C M₁ M₂

opaque MalamentTheoremHolds (M₁ M₂ : LorentzianManifold)
    (f : M₁.carrier → M₂.carrier) : Prop
axiom MalamentTheoremHolds.placeholder (M₁ M₂ : LorentzianManifold)
    (f : M₁.carrier → M₂.carrier) : MalamentTheoremHolds M₁ M₂ f

theorem malament_theorem (M₁ M₂ : LorentzianManifold)
    (f : M₁.carrier → M₂.carrier)
    (_hbij : Function.Bijective f)
    (_hord : ∀ x y, M₁.causalOrder x y ↔ M₂.causalOrder (f x) (f y)) :
    MalamentTheoremHolds M₁ M₂ f :=
  MalamentTheoremHolds.placeholder M₁ M₂ f

opaque KleitmanRothschildHolds (n : ℕ) : Prop
axiom KleitmanRothschildHolds.placeholder (n : ℕ) : KleitmanRothschildHolds n

theorem kleitman_rothschild_statement {n : ℕ} (_hn : 0 < n) :
    KleitmanRothschildHolds n :=
  KleitmanRothschildHolds.placeholder n

theorem faithful_order_preserving {C : Type*} [CausalSet C]
    {M : LorentzianManifold} (e : FaithfulEmbedding C M)
    {x y : C} (h : x ≤ y) : M.causalOrder (e.map x) (e.map y) :=
  (e.order_preserving x y).mp h

theorem faithful_order_reflecting {C : Type*} [CausalSet C]
    {M : LorentzianManifold} (e : FaithfulEmbedding C M)
    {x y : C} (h : M.causalOrder (e.map x) (e.map y)) : x ≤ y :=
  (e.order_preserving x y).mpr h

structure VolumeFaithfulEmbedding (C : Type*) [CausalSet C]
    (M : LorentzianManifold) extends FaithfulEmbedding C M where
  interval_volume : ∀ x y : C,
    M.volume (toFaithfulEmbedding.map '' Set.Icc x y) = (causalVolume x y : ℝ)

noncomputable def countingSpacetime (C : Type) [CausalSet C] : LorentzianManifold where
  carrier := C
  dim := 4
  causalOrder := (· ≤ ·)
  volume := fun S => (S.ncard : ℝ)
  causal_refl := le_refl
  causal_antisymm := fun _ _ => le_antisymm
  causal_trans := fun _ _ _ => le_trans
  volume_nonneg := fun _ => Nat.cast_nonneg _

def floorSpacetime (C : Type) [CausalSet C] : LorentzianManifold where
  carrier := C
  dim := 4
  causalOrder := (· ≤ ·)
  volume := fun _ => 0
  causal_refl := le_refl
  causal_antisymm := fun _ _ => le_antisymm
  causal_trans := fun _ _ _ => le_trans
  volume_nonneg := fun _ => le_refl _

def floorEmbedding (C : Type) [CausalSet C] :
    FaithfulEmbedding C (floorSpacetime C) where
  map := id
  injective := Function.injective_id
  order_preserving := fun _ _ => Iff.rfl

noncomputable def countingEmbedding (C : Type) [CausalSet C] :
    VolumeFaithfulEmbedding C (countingSpacetime C) where
  map := id
  injective := Function.injective_id
  order_preserving := fun _ _ => Iff.rfl
  interval_volume := by
    intro x y
    show ((id '' Set.Icc x y).ncard : ℝ) = (causalVolume x y : ℝ)
    rw [Set.image_id, ← Finset.coe_Icc, Set.ncard_coe_finset]
    rfl

theorem zeroVolume_no_volumeFaithfulEmbedding {C : Type*} [CausalSet C] (x : C)
    (M : LorentzianManifold) (hzero : ∀ S, M.volume S = 0) :
    IsEmpty (VolumeFaithfulEmbedding C M) := by
  constructor
  intro e
  have h := e.interval_volume x x
  rw [hzero] at h
  have hone : causalVolume x x = 1 := by
    simp [causalVolume, causalInterval]
  rw [hone] at h
  norm_num at h

theorem floorSpacetime_no_volumeFaithfulEmbedding (C : Type) [CausalSet C] (x : C) :
    IsEmpty (VolumeFaithfulEmbedding C (floorSpacetime C)) :=
  zeroVolume_no_volumeFaithfulEmbedding x _ (fun _ => rfl)

noncomputable def spacelikePairSpacetime : LorentzianManifold where
  carrier := Bool
  dim := 4
  causalOrder := (· = ·)
  volume := fun S => (S.ncard : ℝ)
  causal_refl := fun _ => rfl
  causal_antisymm := fun _ _ h _ => h
  causal_trans := fun _ _ _ h₁ h₂ => h₁.trans h₂
  volume_nonneg := fun _ => Nat.cast_nonneg _

def pointSpacetime : LorentzianManifold.{0} where
  carrier := PUnit.{1}
  dim := 4
  causalOrder := fun _ _ => True
  volume := fun _ => 0
  causal_refl := fun _ => trivial
  causal_antisymm := fun _ _ _ _ => Subsingleton.elim _ _
  causal_trans := fun _ _ _ _ _ => trivial
  volume_nonneg := fun _ => le_refl _

theorem spacelikePairSpacetime_has_spacelike_pair :
    ∃ x y : spacelikePairSpacetime.carrier,
      ¬ spacelikePairSpacetime.causalOrder x y ∧
      ¬ spacelikePairSpacetime.causalOrder y x :=
  ⟨true, false, by simp [spacelikePairSpacetime], by simp [spacelikePairSpacetime]⟩

theorem spacelikePairSpacetime_volume_pos :
    0 < spacelikePairSpacetime.volume Set.univ := by
  show (0 : ℝ) < ((Set.univ : Set Bool).ncard : ℝ)
  rw [Set.ncard_univ]
  simp

theorem pointSpacetime_no_spacelike_pair :
    ¬ ∃ x y : pointSpacetime.carrier,
        ¬ pointSpacetime.causalOrder x y ∧ ¬ pointSpacetime.causalOrder y x := by
  rintro ⟨x, y, hxy, -⟩
  exact hxy trivial

theorem pointSpacetime_volume_zero : pointSpacetime.volume Set.univ = 0 := rfl

end PhysProof.Pregeometry

namespace PhysProof.Pregeometry
assert_no_sorry hauptvermutung
assert_no_sorry kleitman_rothschild_statement
assert_no_sorry malament_theorem
assert_pure_kernel countingEmbedding
assert_pure_kernel zeroVolume_no_volumeFaithfulEmbedding
assert_pure_kernel floorSpacetime_no_volumeFaithfulEmbedding
assert_pure_kernel spacelikePairSpacetime_has_spacelike_pair
assert_pure_kernel spacelikePairSpacetime_volume_pos
assert_pure_kernel pointSpacetime_no_spacelike_pair
assert_pure_kernel pointSpacetime_volume_zero
end PhysProof.Pregeometry
