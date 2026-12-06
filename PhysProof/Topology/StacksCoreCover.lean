/-
Dedicated to the public domain under CC0 1.0 Universal (see LICENSE),
with third-party Apache-2.0 exceptions recorded in NOTICE.md.

Ported from AxiomMath/Stacks (Apache-2.0 license; original authors:
Kenny Lau, Brian Nugent, Ashvin A. Swaminathan, Yunzhou Xie)
at commits `f8e70c5dd04bfabcb423d5e325461f527c85a5d6` and
`5ed82d14634e8d9576bb844c7bd4e3da66d450e7` (all eight files byte-identical across those commits):
- `StacksCore/Topology/Compact/ShrinkCover.lean` (Stacks Tag 09UV)
- `StacksCore/Topology/Bases/RefineCover.lean` (Stacks Tag 004Q)
- `StacksCore/Topology/Bases/OfCollection.lean` (Stacks Tag 0D5P)
- `StacksCore/Topology/Compact/LocallyQuasiCompact.lean` (Stacks Tag 0068)
- `StacksCore/Topology/Proper/TubeLemma.lean` (Stacks Tag 005N)
- `StacksCore/Topology/Profinite/ClopenRefinement.lean` (Stacks Tag 08ZZ)
- `StacksCore/Topology/Stratification/LocallyFiniteFamily.lean` (Stacks Tag 0BDS)
- `StacksCore/Topology/Compact/FiniteIntersection.lean` (Stacks Tag 005D)
-/

import Mathlib.Topology.ShrinkingLemma
import Mathlib.Topology.Bases
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Separation.DisjointCover
import PhysProof.Util.PhysTagAttribute
import PhysProof.Linter

/-! This module ports self-contained topological cover and basis refinement results from `AxiomMath/Stacks` (`StacksCore/Topology/*`) to Lean `v4.36.0-rc2` and registers them. -/

open Set

namespace PhysProof.Topology.StacksCoreCover

@[phys_tier kernel_pure "shrinking lemma",
  lit_ref STACKS "09UV" "closure V_i ⊆ U_i"]
theorem relatively_compact_refinement
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {I : Type*} (U : I → Set X) (hUopen : ∀ i, IsOpen (U i))
    (hUcov : ⋃ i, U i = Set.univ) :
    ∃ V : I → Set X, (∀ i, IsOpen (V i)) ∧ (⋃ i, V i = Set.univ) ∧
      (∀ i, closure (V i) ⊆ U i) := by
  classical
  obtain ⟨J, hJ⟩ : ∃ J : Finset I, (Set.univ : Set X) ⊆ ⋃ i ∈ J, U i :=
    isCompact_univ.elim_finite_subcover U hUopen hUcov.ge
  let U' : I → Set X := fun i ↦ if i ∈ J then U i else ∅
  have hU'_subset (i) : U' i ⊆ U i := by by_cases h : i ∈ J <;> simp [U', h]
  have hU'_open (i) : IsOpen (U' i) := by by_cases h : i ∈ J <;> simp [U', h, hUopen i]
  have hU'_cov : ⋃ i, U' i = Set.univ := by
    refine eq_univ_of_univ_subset fun x hx ↦ ?_
    obtain ⟨i, hiJ, hxU⟩ := mem_iUnion₂.mp (hJ hx)
    exact mem_iUnion.mpr ⟨i, by simp [U', hiJ, hxU]⟩
  have hU'_pointFinite (x : X) : {i | x ∈ U' i}.Finite :=
    J.finite_toSet.subset fun i hi ↦ by
      have hi' : i ∈ J ∧ x ∈ U i := by simpa [U'] using hi
      exact hi'.1
  obtain ⟨V, hVcov, hVopen, hVcl⟩ :=
    exists_iUnion_eq_closure_subset hU'_open hU'_pointFinite hU'_cov
  exact ⟨V, hVopen, hVcov, fun i ↦ (hVcl i).trans (hU'_subset i)⟩

@[phys_tier kernel_pure "basis refines cover",
  lit_ref STACKS "004Q" "basis cover refinement"]
theorem refine_open_cover_by_basis
    {X : Type*} [TopologicalSpace X]
    {ℬ : Set (Set X)} (hℬ : TopologicalSpace.IsTopologicalBasis ℬ)
    {U : Set X}
    {I : Type*} (𝓤 : I → Set X) (h𝓤 : ∀ i, IsOpen (𝓤 i)) (hU : U = ⋃ i, 𝓤 i) :
    ∃ V : Set (Set X),
      V ⊆ ℬ ∧
      ⋃₀ V = U ∧
      ∀ v ∈ V, ∃ i, v ⊆ 𝓤 i := by
  refine ⟨{B | B ∈ ℬ ∧ ∃ i, B ⊆ 𝓤 i}, fun _ hB ↦ hB.left, ?_, fun _ hv ↦ hv.right⟩
  rw [hU]
  ext x
  simp only [Set.mem_sUnion, Set.mem_ofPred_eq, Set.mem_iUnion]
  refine ⟨fun ⟨_, ⟨_, i, hvi⟩, hxv⟩ ↦ ⟨i, hvi hxv⟩, fun ⟨i, hxi⟩ ↦ ?_⟩
  obtain ⟨B, hBℬ, hxB, hBUi⟩ := hℬ.exists_subset_of_mem_open hxi (h𝓤 i)
  exact ⟨B, ⟨hBℬ, i, hBUi⟩, hxB⟩

@[phys_tier kernel_pure "basis from collection",
  lit_ref STACKS "0D5P" "existence"]
theorem isTopologicalBasis_generateFrom {X : Type*} {B : Set (Set X)}
    (hcov : ⋃₀ B = univ)
    (hinter : ∀ B₁ ∈ B, ∀ B₂ ∈ B, ∀ x ∈ B₁ ∩ B₂, ∃ B₃ ∈ B, x ∈ B₃ ∧ B₃ ⊆ B₁ ∩ B₂) :
    @TopologicalSpace.IsTopologicalBasis X (TopologicalSpace.generateFrom B) B :=
  @TopologicalSpace.IsTopologicalBasis.mk X (TopologicalSpace.generateFrom B) B hinter hcov rfl

add_to_lit_ref STACKS "0D5P" "uniqueness" TopologicalSpace.IsTopologicalBasis.eq_generateFrom

add_to_lit_ref STACKS "0068" "locally quasi-compact" LocallyCompactSpace

@[phys_tier kernel_pure "compact-open nhds push"]
theorem IsOpenMap.hasBasis_nhds_isOpen_isCompact {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hopen : IsOpenMap f) (hcont : Continuous f)
    (hsurj : Function.Surjective f)
    (hbasis : ∀ x : X, (nhds x).HasBasis (fun U : Set X ↦ IsOpen U ∧ IsCompact U ∧ x ∈ U) id)
    (y : Y) :
    (nhds y).HasBasis (fun V : Set Y ↦ IsOpen V ∧ IsCompact V ∧ y ∈ V) id := by
  obtain ⟨x, rfl⟩ := hsurj y
  have himage := (hbasis x).map f
  rw [hopen.map_nhds_eq hcont.continuousAt] at himage
  refine himage.to_hasBasis' ?_ ?_
  · rintro U ⟨hU, hUc, hxU⟩
    exact ⟨f '' U, ⟨hopen U hU, hUc.image hcont, ⟨x, hxU, rfl⟩⟩, Set.Subset.rfl⟩
  · rintro V ⟨hV, -, hxV⟩
    exact hV.mem_nhds hxV

add_to_lit_ref STACKS "005N" "tube lemma" generalized_tube_lemma

add_to_lit_ref STACKS "08ZZ" "disjoint clopen cover"
  TopologicalSpace.IsOpenCover.exists_finite_nonempty_disjoint_clopen_cover

add_to_lit_ref STACKS "0BDS" "locally finite family" LocallyFinite

add_to_lit_ref STACKS "005D" "finite intersection" CompactSpace.iInter_nonempty

verify_phys_tier_kernel_pure
assert_pure_kernel relatively_compact_refinement
assert_pure_kernel refine_open_cover_by_basis
assert_pure_kernel isTopologicalBasis_generateFrom
assert_pure_kernel IsOpenMap.hasBasis_nhds_isOpen_isCompact

#phys_tiers?
#lit_refs?

example :
    ∃ V : Unit → Set Unit,
      (∀ i, IsOpen (V i)) ∧ (⋃ i, V i = Set.univ) ∧ (∀ i, closure (V i) ⊆ Set.univ) :=
  relatively_compact_refinement (fun (_ : Unit) => (Set.univ : Set Unit))
    (fun _ => isOpen_univ) (iUnion_const Set.univ)

end PhysProof.Topology.StacksCoreCover

#lint only vacuousDecl sorryInDef barePropField universeBumpWitness unusedPhysicsHyp
