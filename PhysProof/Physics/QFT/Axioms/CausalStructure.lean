import Mathlib.Order.Defs.Unbundled
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import Mathlib.Data.Set.Basic

/-! Causal structure — the missing bracket — An abstract causal-order interface with spacelike separation for regions. -/

namespace PhysProof

class HasCausalOrder (α : Type*) where
  causallyPrecedes : α → α → Prop
  refl : ∀ x, causallyPrecedes x x
  trans : ∀ {x y z}, causallyPrecedes x y → causallyPrecedes y z → causallyPrecedes x z

export HasCausalOrder (causallyPrecedes)

variable {α : Type*} [HasCausalOrder α]

def SpacelikeSeparated (x y : α) : Prop :=
  ¬ causallyPrecedes x y ∧ ¬ causallyPrecedes y x

theorem spacelikeSeparated_symm {x y : α} (h : SpacelikeSeparated x y) :
    SpacelikeSeparated y x :=
  ⟨h.2, h.1⟩

theorem not_spacelikeSeparated_self (x : α) : ¬ SpacelikeSeparated x x :=
  fun h => h.1 (HasCausalOrder.refl x)

def SpacelikeSeparatedRegions (O₁ O₂ : Set α) : Prop :=
  ∀ x ∈ O₁, ∀ y ∈ O₂, SpacelikeSeparated x y

theorem spacelikeSeparatedRegions_symm {O₁ O₂ : Set α}
    (h : SpacelikeSeparatedRegions O₁ O₂) : SpacelikeSeparatedRegions O₂ O₁ :=
  fun x hx y hy => spacelikeSeparated_symm (h y hy x hx)

theorem spacelikeSeparatedRegions_mono {O₁ O₂ P₁ P₂ : Set α}
    (h : SpacelikeSeparatedRegions O₁ O₂) (h₁ : P₁ ⊆ O₁) (h₂ : P₂ ⊆ O₂) :
    SpacelikeSeparatedRegions P₁ P₂ :=
  fun x hx y hy => h x (h₁ hx) y (h₂ hy)

theorem spacelikeSeparatedRegions_empty (O : Set α) :
    SpacelikeSeparatedRegions (∅ : Set α) O :=
  fun _ hx => absurd hx (Set.notMem_empty _)

theorem spacelikeSeparatedRegions_self_iff (O : Set α) :
    SpacelikeSeparatedRegions O O ↔ O = ∅ := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
    exact not_spacelikeSeparated_self x (h x hx x hx)
  · rintro rfl
    exact spacelikeSeparatedRegions_empty _

def localityIsTypeable {A : Type*} (alg : Set α → A) (commutes : A → A → Prop) : Prop :=
  ∀ O₁ O₂ : Set α, SpacelikeSeparatedRegions O₁ O₂ → commutes (alg O₁) (alg O₂)

example {A : Type*} (alg : Set α → A) :
    localityIsTypeable alg (fun _ _ => True) :=
  fun _ _ _ => trivial

assert_no_sorry SpacelikeSeparated
assert_no_sorry SpacelikeSeparatedRegions
assert_no_sorry localityIsTypeable
assert_pure_kernel spacelikeSeparated_symm
assert_pure_kernel not_spacelikeSeparated_self
assert_pure_kernel spacelikeSeparatedRegions_symm
assert_pure_kernel spacelikeSeparatedRegions_mono
assert_pure_kernel spacelikeSeparatedRegions_empty
assert_pure_kernel spacelikeSeparatedRegions_self_iff

end PhysProof
