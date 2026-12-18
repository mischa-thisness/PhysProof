/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (see LICENSES/Apache-2.0.txt).
Ported from google-deepmind/formal-papers at commit 642cfe616ff9cac7357068d0bb3f4043ef4a7be6
(PaperLib/GroupTheory/ArithmeticLattice/Cocompact.lean).
Modifications: rewrote `PaperLib.*`/`Papers.*` imports to `PhysProof.ThirdParty.DeepMind.*`.
-/

module

public import Mathlib.GroupTheory.Commensurable
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Homeomorph.Quotient
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup
import Mathlib.Topology.Instances.AddCircle.Real
import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic

/-! Cocompact Subgroups, Weil's Compact-Transversal Criterion, and Uniform Lattices — Formalizes the setting where let $G$ be a topological group and $H \le G$ a subgroup. The subgroup $H$ is *cocompact* if the left. -/

public section

open Topology
open scoped Pointwise

private theorem homeomorph_compactSpace_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : CompactSpace X ↔ CompactSpace Y :=
  ⟨fun _ ↦ e.compactSpace, fun _ ↦ e.symm.compactSpace⟩

class AddSubgroup.IsCocompact {G : Type*} [AddGroup G] [TopologicalSpace G]
    (H : AddSubgroup G) : Prop where
  compactSpace_quotient : CompactSpace (G ⧸ H)

@[to_additive]
class Subgroup.IsCocompact {G : Type*} [Group G] [TopologicalSpace G]
    (H : Subgroup G) : Prop where
  compactSpace_quotient : CompactSpace (G ⧸ H)

attribute [instance] Subgroup.IsCocompact.compactSpace_quotient
  AddSubgroup.IsCocompact.compactSpace_quotient

namespace QuotientGroup

section QuotientBot
variable {G : Type*} [Group G] [TopologicalSpace G]

@[to_additive  ]
def quotientBotContinuousMulEquiv : G ⧸ (⊥ : Subgroup G) ≃ₜ* G where
  toMulEquiv := QuotientGroup.quotientBot
  continuous_toFun := (QuotientGroup.isQuotientMap_mk ⊥).continuous_iff.mpr continuous_id
  continuous_invFun := QuotientGroup.continuous_mk

@[to_additive (attr := simp)  ]
theorem coe_quotientBotContinuousMulEquiv :
    (quotientBotContinuousMulEquiv (G := G) : G ⧸ (⊥ : Subgroup G) ≃* G) =
      QuotientGroup.quotientBot := by rfl

@[to_additive (attr := simp)  ]
theorem quotientBotContinuousMulEquiv_mk (g : G) :
    quotientBotContinuousMulEquiv (g : G ⧸ (⊥ : Subgroup G)) = g := by rfl

@[to_additive (attr := simp)  ]
theorem quotientBotContinuousMulEquiv_symm_apply (g : G) :
    quotientBotContinuousMulEquiv.symm g = (g : G ⧸ (⊥ : Subgroup G)) := by rfl
end QuotientBot

@[to_additive  ]
theorem image_mk_eq_univ_iff {G : Type*} [Group G] (H : Subgroup G) (K : Set G) :
    (QuotientGroup.mk : G → G ⧸ H) '' K = Set.univ ↔ K * (H : Set G) = Set.univ := by
  rw [Set.eq_univ_iff_forall, Set.eq_univ_iff_forall]
  refine ⟨fun h g ↦ ?_, fun h q ↦ ?_⟩
  · obtain ⟨k, hk, hkg⟩ := h (QuotientGroup.mk g)
    exact ⟨k, hk, k⁻¹ * g, QuotientGroup.eq.mp hkg, mul_inv_cancel_left k g⟩
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨k, hk, x, hx, rfl⟩ := Set.mem_mul.mp (h g)
    exact ⟨k, hk, QuotientGroup.eq.mpr (by simpa using hx)⟩
end QuotientGroup

namespace Subgroup

section Basic
variable {G : Type*} [Group G] [TopologicalSpace G]

@[to_additive  ]
theorem isCocompact_def (H : Subgroup G) : H.IsCocompact = CompactSpace (G ⧸ H) :=
  propext ⟨fun h ↦ h.compactSpace_quotient, fun h ↦ ⟨h⟩⟩

@[to_additive (attr := simp, grind =)  ]
theorem isCocompact_iff (H : Subgroup G) : H.IsCocompact ↔ CompactSpace (G ⧸ H) :=
  ⟨fun h ↦ h.compactSpace_quotient, fun h ↦ ⟨h⟩⟩

@[to_additive  ]
instance instIsCocompactTop : (⊤ : Subgroup G).IsCocompact where
  compactSpace_quotient := inferInstance

@[to_additive  ]
instance instIsCocompactOfCompactSpace [CompactSpace G] (H : Subgroup G) : H.IsCocompact where
  compactSpace_quotient := inferInstance

@[to_additive (attr := simp)  ]
theorem compactSpace_quotient_bot : CompactSpace (G ⧸ (⊥ : Subgroup G)) ↔ CompactSpace G :=
  homeomorph_compactSpace_iff (QuotientGroup.quotientBotContinuousMulEquiv (G := G)).toHomeomorph

@[to_additive (attr := grind =)  ]
theorem isCocompact_bot_iff : (⊥ : Subgroup G).IsCocompact ↔ CompactSpace G := by
  rw [isCocompact_iff, compactSpace_quotient_bot]

@[to_additive  ]
theorem not_isCocompact_bot_of_not_compactSpace (hG : ¬ CompactSpace G) :
    ¬ (⊥ : Subgroup G).IsCocompact :=
  mt isCocompact_bot_iff.mp hG
end Basic

section CompactCover
@[to_additive  ]
theorem coe_mul_eq_univ_iff_inv_mul_eq_univ {G : Type*} [Group G] (H : Subgroup G) (K : Set G) :
    (H : Set G) * K = Set.univ ↔ K⁻¹ * (H : Set G) = Set.univ := by
  rw [Set.eq_univ_iff_forall, Set.eq_univ_iff_forall]
  refine ⟨fun h g ↦ ?_, fun h g ↦ ?_⟩
  · obtain ⟨x, hx, k, hk, hxk⟩ := Set.mem_mul.mp (h g⁻¹)
    refine Set.mem_mul.mpr ⟨k⁻¹, Set.mem_inv.mpr (by simpa only [inv_inv] using hk),
      x⁻¹, H.inv_mem hx, ?_⟩
    rw [← mul_inv_rev, hxk, inv_inv]
  · obtain ⟨k, hk, x, hx, hkx⟩ := Set.mem_mul.mp (h g⁻¹)
    refine Set.mem_mul.mpr ⟨x⁻¹, H.inv_mem hx, k⁻¹, by simpa using hk, ?_⟩
    rw [← mul_inv_rev, hkx, inv_inv]

@[to_additive  ]
theorem IsCocompact.of_isCompact_image_mk_eq_univ {G : Type*} [Group G] [TopologicalSpace G]
    {H : Subgroup G} {K : Set G} (hK : IsCompact K)
    (hKH : (QuotientGroup.mk : G → G ⧸ H) '' K = Set.univ) : H.IsCocompact :=
  ⟨⟨hKH ▸ hK.image QuotientGroup.continuous_mk⟩⟩

@[to_additive  ]
theorem IsCocompact.of_isCompact_mul_eq_univ {G : Type*} [Group G] [TopologicalSpace G]
    {H : Subgroup G} {K : Set G} (hK : IsCompact K) (hKH : K * (H : Set G) = Set.univ) :
    H.IsCocompact :=
  IsCocompact.of_isCompact_image_mk_eq_univ hK ((QuotientGroup.image_mk_eq_univ_iff H K).mpr hKH)

@[to_additive  ]
theorem IsCocompact.of_isCompact_coe_mul_eq_univ {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousInv G] {H : Subgroup G} {K : Set G} (hK : IsCompact K)
    (hHK : (H : Set G) * K = Set.univ) : H.IsCocompact :=
  IsCocompact.of_isCompact_mul_eq_univ hK.inv ((H.coe_mul_eq_univ_iff_inv_mul_eq_univ K).mp hHK)

@[to_additive  ]
theorem IsCocompact.exists_isCompact_mul_eq_univ {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [LocallyCompactSpace G] (H : Subgroup G) [H.IsCocompact] :
    ∃ K : Set G, IsCompact K ∧ K * (H : Set G) = Set.univ := by
  choose g hg using QuotientGroup.mk_surjective (s := H)
  choose U hU_comp hU_nhds using fun q : G ⧸ H ↦ exists_compact_mem_nhds (g q)
  have hopen : ∀ q : G ⧸ H, IsOpen ((QuotientGroup.mk : G → G ⧸ H) '' interior (U q)) :=
    fun q ↦ QuotientGroup.isOpenQuotientMap_mk.isOpenMap _ isOpen_interior
  have hcover : (Set.univ : Set (G ⧸ H)) ⊆
      ⋃ q : G ⧸ H, (QuotientGroup.mk : G → G ⧸ H) '' interior (U q) := fun q _ ↦
    Set.mem_iUnion.mpr ⟨q, g q, mem_interior_iff_mem_nhds.mpr (hU_nhds q), hg q⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ hopen hcover
  refine ⟨⋃ q ∈ s, U q, s.isCompact_biUnion fun q _ ↦ hU_comp q, ?_⟩
  rw [← QuotientGroup.image_mk_eq_univ_iff, Set.eq_univ_iff_forall]
  intro q
  obtain ⟨q₀, hq₀s, x, hx, hxq⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ q))
  exact ⟨x, Set.mem_biUnion hq₀s (interior_subset hx), hxq⟩

@[to_additive  ]
theorem IsCocompact.exists_isCompact_coe_mul_eq_univ {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (H : Subgroup G) [H.IsCocompact] :
    ∃ K : Set G, IsCompact K ∧ (H : Set G) * K = Set.univ := by
  obtain ⟨K, hK, hKH⟩ := IsCocompact.exists_isCompact_mul_eq_univ H
  exact ⟨K⁻¹, hK.inv, (coe_mul_eq_univ_iff_inv_mul_eq_univ H K⁻¹).mpr (by rwa [inv_inv])⟩

@[to_additive  ]
theorem isCocompact_iff_exists_isCompact_mul_eq_univ {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [LocallyCompactSpace G] (H : Subgroup G) :
    H.IsCocompact ↔ ∃ K : Set G, IsCompact K ∧ K * (H : Set G) = Set.univ :=
  ⟨fun _ ↦ IsCocompact.exists_isCompact_mul_eq_univ H,
    fun ⟨_, hK, hKH⟩ ↦ IsCocompact.of_isCompact_mul_eq_univ hK hKH⟩

@[to_additive  ]
theorem isCocompact_iff_exists_isCompact_coe_mul_eq_univ {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (H : Subgroup G) :
    H.IsCocompact ↔ ∃ K : Set G, IsCompact K ∧ (H : Set G) * K = Set.univ :=
  ⟨fun _ ↦ IsCocompact.exists_isCompact_coe_mul_eq_univ H,
    fun ⟨_, hK, hHK⟩ ↦ IsCocompact.of_isCompact_coe_mul_eq_univ hK hHK⟩
end CompactCover
end Subgroup

class AddSubgroup.IsUniformLattice {G : Type*} [AddGroup G] [TopologicalSpace G]
    (Γ : AddSubgroup G) : Prop extends Γ.IsCocompact where
  discreteTopology : DiscreteTopology Γ

@[to_additive]
class Subgroup.IsUniformLattice {G : Type*} [Group G] [TopologicalSpace G]
    (Γ : Subgroup G) : Prop extends Γ.IsCocompact where
  discreteTopology : DiscreteTopology Γ

attribute [instance] Subgroup.IsUniformLattice.discreteTopology
  AddSubgroup.IsUniformLattice.discreteTopology

namespace Subgroup

section UniformBasic
variable {G : Type*} [Group G] [TopologicalSpace G]

@[to_additive  ]
theorem isUniformLattice_def (Γ : Subgroup G) :
    Γ.IsUniformLattice = (DiscreteTopology Γ ∧ CompactSpace (G ⧸ Γ)) :=
  propext ⟨fun h ↦ ⟨h.discreteTopology, h.compactSpace_quotient⟩,
    fun ⟨hd, hc⟩ ↦ { toIsCocompact := ⟨hc⟩, discreteTopology := hd }⟩

@[to_additive (attr := simp, grind =)  ]
theorem isUniformLattice_iff (Γ : Subgroup G) :
    Γ.IsUniformLattice ↔ DiscreteTopology Γ ∧ CompactSpace (G ⧸ Γ) :=
  ⟨fun h ↦ ⟨h.discreteTopology, h.compactSpace_quotient⟩,
    fun ⟨hd, hc⟩ ↦ { toIsCocompact := ⟨hc⟩, discreteTopology := hd }⟩

@[to_additive  ]
theorem isUniformLattice_iff_isCocompact (Γ : Subgroup G) :
    Γ.IsUniformLattice ↔ DiscreteTopology Γ ∧ Γ.IsCocompact :=
  ⟨fun h ↦ ⟨h.discreteTopology, h.toIsCocompact⟩,
    fun ⟨hd, hc⟩ ↦ { toIsCocompact := hc, discreteTopology := hd }⟩

@[to_additive  ]
theorem isUniformLattice_top_iff : (⊤ : Subgroup G).IsUniformLattice ↔ DiscreteTopology G := by
  rw [isUniformLattice_iff_isCocompact, and_iff_left instIsCocompactTop]
  exact (Homeomorph.Set.univ G).discreteTopology_iff

@[to_additive  ]
theorem isUniformLattice_bot_iff : (⊥ : Subgroup G).IsUniformLattice ↔ CompactSpace G := by
  rw [isUniformLattice_iff_isCocompact, isCocompact_bot_iff,
    and_iff_right (inferInstance : DiscreteTopology (⊥ : Subgroup G))]

@[to_additive  ]
instance instIsUniformLatticeBot [CompactSpace G] : (⊥ : Subgroup G).IsUniformLattice :=
  isUniformLattice_bot_iff.mpr inferInstance

@[to_additive  ]
theorem isUniformLattice_iff_exists_isCompact_mul_eq_univ [SeparatelyContinuousMul G]
    [LocallyCompactSpace G] (Γ : Subgroup G) :
    Γ.IsUniformLattice ↔
      DiscreteTopology Γ ∧ ∃ K : Set G, IsCompact K ∧ K * (Γ : Set G) = Set.univ := by
  rw [isUniformLattice_iff_isCocompact, isCocompact_iff_exists_isCompact_mul_eq_univ]

@[to_additive  ]
theorem isUniformLattice_iff_exists_isCompact_coe_mul_eq_univ [IsTopologicalGroup G]
    [LocallyCompactSpace G] (Γ : Subgroup G) :
    Γ.IsUniformLattice ↔
      DiscreteTopology Γ ∧ ∃ K : Set G, IsCompact K ∧ (Γ : Set G) * K = Set.univ := by
  rw [isUniformLattice_iff_isCocompact, isCocompact_iff_exists_isCompact_coe_mul_eq_univ]
end UniformBasic

section ContainmentAndCommensurability
@[to_additive  ]
theorem continuous_quotientMapOfLE {G : Type*} [Group G] [TopologicalSpace G]
    {H K : Subgroup G} (hHK : H ≤ K) : Continuous (quotientMapOfLE hHK) :=
  (QuotientGroup.isQuotientMap_mk H).continuous_iff.mpr <|
    QuotientGroup.continuous_mk.congr fun g ↦ (quotientMapOfLE_apply_mk hHK g).symm

@[to_additive  ]
theorem surjective_quotientMapOfLE {G : Type*} [Group G] {H K : Subgroup G} (hHK : H ≤ K) :
    Function.Surjective (quotientMapOfLE hHK) := fun q ↦ by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨QuotientGroup.mk g, quotientMapOfLE_apply_mk hHK g⟩

@[to_additive  ]
theorem IsCocompact.mono {G : Type*} [Group G] [TopologicalSpace G] {H K : Subgroup G}
    (hHK : H ≤ K) [H.IsCocompact] : K.IsCocompact :=
  ⟨(surjective_quotientMapOfLE hHK).compactSpace (continuous_quotientMapOfLE hHK)⟩

@[to_additive  ]
theorem isCompact_mul_and_mul_eq_univ_of_finite_mul_eq {G : Type*} [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] {L H : Subgroup G} {K F : Set G}
    (hK : IsCompact K) (hKH : K * (H : Set G) = Set.univ) (hF : F.Finite)
    (hFL : (H : Set G) = F * (L : Set G)) :
    IsCompact (K * F) ∧ (K * F) * (L : Set G) = Set.univ :=
  ⟨Set.iUnion_mul_right_image (s := K) (t := F) ▸
    hF.isCompact_biUnion fun f _ ↦ hK.image (continuous_mul_const f),
    by rw [mul_assoc, ← hFL, hKH]⟩

@[to_additive  ]
theorem IsCocompact.of_isCompact_mul_eq_univ_of_finite_mul_eq {G : Type*} [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] {L H : Subgroup G} {K F : Set G}
    (hK : IsCompact K) (hKH : K * (H : Set G) = Set.univ) (hF : F.Finite)
    (hFL : (H : Set G) = F * (L : Set G)) : L.IsCocompact :=
  let ⟨hKF, hKFL⟩ := isCompact_mul_and_mul_eq_univ_of_finite_mul_eq hK hKH hF hFL
  IsCocompact.of_isCompact_mul_eq_univ hKF hKFL

@[to_additive  ]
theorem exists_isCompact_mul_eq_univ_of_isFiniteRelIndex {G : Type*} [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] {L H : Subgroup G} [L.IsFiniteRelIndex H]
    {K : Set G} (hK : IsCompact K) (hKH : K * (H : Set G) = Set.univ) :
    ∃ K' : Set G, IsCompact K' ∧ K' * (L : Set G) = Set.univ := by
  have : (L.subgroupOf H).FiniteIndex := IsFiniteRelIndex.to_finiteIndex_subgroupOf
  let F : Set G := Set.range fun q : H ⧸ L.subgroupOf H ↦ ((Quotient.out q : H) : G)
  have hFL : (H : Set G) = F * ((L ⊓ H : Subgroup G) : Set G) := Set.ext fun x ↦
    ⟨fun hx ↦ let q : H ⧸ L.subgroupOf H := QuotientGroup.mk ⟨x, hx⟩
      ⟨_, ⟨q, rfl⟩, _, ⟨mem_subgroupOf.mp (QuotientGroup.eq.mp (QuotientGroup.out_eq' q)),
        H.mul_mem (H.inv_mem (Quotient.out q).2) hx⟩, mul_inv_cancel_left _ x⟩,
      fun ⟨_, ⟨q, rfl⟩, _, hy, hxy⟩ ↦ hxy ▸ H.mul_mem (Quotient.out q).2 hy.2⟩
  obtain ⟨hKF, hKFL⟩ :=
    isCompact_mul_and_mul_eq_univ_of_finite_mul_eq hK hKH (Set.finite_range _) hFL
  exact ⟨K * F, hKF, Set.univ_subset_iff.mp
    (hKFL ▸ Set.mul_subset_mul_left (show ((L ⊓ H : Subgroup G) : Set G) ⊆ L from inf_le_left))⟩

@[to_additive  ]
theorem IsCocompact.of_isCompact_mul_eq_univ_of_isFiniteRelIndex {G : Type*} [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] {L H : Subgroup G} [L.IsFiniteRelIndex H]
    {K : Set G} (hK : IsCompact K) (hKH : K * (H : Set G) = Set.univ) : L.IsCocompact := by
  obtain ⟨K', hK', hK'L⟩ := exists_isCompact_mul_eq_univ_of_isFiniteRelIndex (L := L) hK hKH
  exact IsCocompact.of_isCompact_mul_eq_univ hK' hK'L

@[to_additive  ]
theorem IsCocompact.of_isFiniteRelIndex {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [LocallyCompactSpace G] {L H : Subgroup G} [L.IsFiniteRelIndex H]
    [H.IsCocompact] : L.IsCocompact := by
  obtain ⟨K, hK, hKH⟩ := IsCocompact.exists_isCompact_mul_eq_univ H
  exact IsCocompact.of_isCompact_mul_eq_univ_of_isFiniteRelIndex hK hKH

@[to_additive  ]
theorem isCocompact_iff_of_isFiniteRelIndex {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [LocallyCompactSpace G] {L H : Subgroup G} (hLH : L ≤ H)
    [L.IsFiniteRelIndex H] : L.IsCocompact ↔ H.IsCocompact :=
  ⟨fun _ ↦ IsCocompact.mono hLH, fun _ ↦ IsCocompact.of_isFiniteRelIndex (L := L) (H := H)⟩

@[to_additive  ]
theorem isUniformLattice_iff_of_isFiniteRelIndex {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] {L H : Subgroup G} (hLH : L ≤ H)
    [L.IsFiniteRelIndex H] : L.IsUniformLattice ↔ H.IsUniformLattice := by
  rw [isUniformLattice_iff_isCocompact, isUniformLattice_iff_isCocompact,
    discreteTopology_iff_of_isFiniteRelIndex hLH, isCocompact_iff_of_isFiniteRelIndex hLH]

@[to_additive  ]
theorem Commensurable.isCocompact_iff {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [LocallyCompactSpace G] {H K : Subgroup G}
    (h : H.Commensurable K) : H.IsCocompact ↔ K.IsCocompact :=
  have := h.1; have := h.2
  ⟨fun _ ↦ IsCocompact.of_isFiniteRelIndex (L := K) (H := H),
    fun _ ↦ IsCocompact.of_isFiniteRelIndex (L := H) (H := K)⟩

@[to_additive  ]
theorem Commensurable.isCocompact_inf {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [LocallyCompactSpace G] {H K : Subgroup G}
    (h : H.Commensurable K) [H.IsCocompact] : (H ⊓ K).IsCocompact := by
  have : (H ⊓ K).IsFiniteRelIndex H := ⟨inf_relIndex_left H K ▸ h.2.relIndex_ne_zero⟩
  exact IsCocompact.of_isFiniteRelIndex (L := H ⊓ K) (H := H)

@[to_additive  ]
theorem Commensurable.isUniformLattice_iff {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] {H K : Subgroup G}
    (h : H.Commensurable K) : H.IsUniformLattice ↔ K.IsUniformLattice := by
  rw [isUniformLattice_iff_isCocompact, isUniformLattice_iff_isCocompact,
    h.discreteTopology_iff, h.isCocompact_iff]

@[to_additive  ]
theorem Commensurable.isUniformLattice_inf {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] {H K : Subgroup G}
    (h : H.Commensurable K) [H.IsUniformLattice] : (H ⊓ K).IsUniformLattice := by
  have : (H ⊓ K).IsFiniteRelIndex H := ⟨inf_relIndex_left H K ▸ h.2.relIndex_ne_zero⟩
  exact (isUniformLattice_iff_of_isFiniteRelIndex (inf_le_left : H ⊓ K ≤ H)).mpr inferInstance
end ContainmentAndCommensurability
end Subgroup

namespace ContinuousMulEquiv

section Transport
variable {G G' : Type*} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']

@[to_additive  ]
def quotientHomeomorph (e : G ≃ₜ* G') (H : Subgroup G) :
    G ⧸ H ≃ₜ G' ⧸ H.map ((e : G ≃* G') : G →* G') :=
  Homeomorph.Quotient.congr e.toHomeomorph fun x₁ x₂ ↦ by
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
    change x₁⁻¹ * x₂ ∈ H ↔ (e x₁)⁻¹ * e x₂ ∈ H.map ((e : G ≃* G') : G →* G')
    rw [← map_inv, ← map_mul]
    exact ⟨fun h ↦ ⟨x₁⁻¹ * x₂, h, rfl⟩, fun ⟨y, hy, hyeq⟩ ↦ e.injective hyeq ▸ hy⟩

@[to_additive (attr := simp)  ]
theorem quotientHomeomorph_mk (e : G ≃ₜ* G') (H : Subgroup G) (g : G) :
    e.quotientHomeomorph H (g : G ⧸ H) = (e g : G' ⧸ H.map ((e : G ≃* G') : G →* G')) := by rfl

@[to_additive (attr := simp)  ]
theorem quotientHomeomorph_symm_mk (e : G ≃ₜ* G') (H : Subgroup G) (g' : G') :
    (e.quotientHomeomorph H).symm (g' : G' ⧸ H.map ((e : G ≃* G') : G →* G')) =
      (e.symm g' : G ⧸ H) := by rfl

@[to_additive  ]
def subgroupMapEquiv (e : G ≃ₜ* G') (H : Subgroup G) :
    H ≃ₜ* H.map ((e : G ≃* G') : G →* G') where
  toMulEquiv := (e : G ≃* G').subgroupMap H
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

@[to_additive (attr := simp)  ]
theorem coe_subgroupMapEquiv_apply (e : G ≃ₜ* G') (H : Subgroup G) (x : H) :
    (e.subgroupMapEquiv H x : G') = e x := by rfl

@[to_additive (attr := simp)  ]
theorem coe_subgroupMapEquiv_symm_apply (e : G ≃ₜ* G') (H : Subgroup G)
    (y : H.map ((e : G ≃* G') : G →* G')) : ((e.subgroupMapEquiv H).symm y : G) = e.symm y := by
  rfl
end Transport
end ContinuousMulEquiv

namespace Subgroup

section EquivAndConjugation
variable {G G' : Type*} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']

@[to_additive (attr := simp)  ]
theorem compactSpace_quotient_map_continuousMulEquiv (e : G ≃ₜ* G') (H : Subgroup G) :
    CompactSpace (G' ⧸ H.map ((e : G ≃* G') : G →* G')) ↔ CompactSpace (G ⧸ H) :=
  homeomorph_compactSpace_iff (e.quotientHomeomorph H).symm

@[to_additive (attr := simp)  ]
theorem discreteTopology_map_continuousMulEquiv (e : G ≃ₜ* G') (H : Subgroup G) :
    DiscreteTopology (H.map ((e : G ≃* G') : G →* G')) ↔ DiscreteTopology H :=
  (e.subgroupMapEquiv H).symm.toHomeomorph.discreteTopology_iff

@[to_additive (attr := grind =)  ]
theorem isCocompact_map_continuousMulEquiv_iff (e : G ≃ₜ* G') (H : Subgroup G) :
    (H.map e.toMonoidHom).IsCocompact ↔ H.IsCocompact := by simp

@[to_additive  ]
instance instIsCocompactMapContinuousMulEquiv (e : G ≃ₜ* G') (H : Subgroup G) [H.IsCocompact] :
    (H.map e.toMonoidHom).IsCocompact :=
  (isCocompact_map_continuousMulEquiv_iff e H).mpr ‹_›

@[to_additive (attr := grind =)  ]
theorem isUniformLattice_map_continuousMulEquiv_iff (e : G ≃ₜ* G') (H : Subgroup G) :
    (H.map e.toMonoidHom).IsUniformLattice ↔ H.IsUniformLattice := by simp

@[to_additive  ]
instance instIsUniformLatticeMapContinuousMulEquiv (e : G ≃ₜ* G') (H : Subgroup G)
    [H.IsUniformLattice] : (H.map e.toMonoidHom).IsUniformLattice :=
  (isUniformLattice_map_continuousMulEquiv_iff e H).mpr ‹_›

section Conjugation
variable [SeparatelyContinuousMul G]

private theorem mulAut_conj_smul_eq_map_continuousAut (g : G) (H : Subgroup G) :
    MulAut.conj g • H = H.map ((TauCeti.ContinuousAut.conj g : G ≃* G) : G →* G) := by
  ext x
  simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, Subgroup.mem_map]
  refine ⟨fun hx ↦ ⟨g⁻¹ * x * g, hx, by simp [mul_assoc]⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩
  simpa [mul_assoc] using hy

@[simp]
theorem compactSpace_quotient_mulAut_conj_smul (g : G) (H : Subgroup G) :
    CompactSpace (G ⧸ (MulAut.conj g • H)) ↔ CompactSpace (G ⧸ H) := by
  rw [mulAut_conj_smul_eq_map_continuousAut]
  exact compactSpace_quotient_map_continuousMulEquiv (TauCeti.ContinuousAut.conj g) H

@[simp]
theorem compactSpace_quotient_conjAct_smul (g : G) (H : Subgroup G) :
    CompactSpace (G ⧸ (ConjAct.toConjAct g • H)) ↔ CompactSpace (G ⧸ H) :=
  compactSpace_quotient_mulAut_conj_smul g H

@[simp]
theorem discreteTopology_mulAut_conj_smul (g : G) (H : Subgroup G) :
    DiscreteTopology (MulAut.conj g • H : Subgroup G) ↔ DiscreteTopology H := by
  rw [mulAut_conj_smul_eq_map_continuousAut]
  exact discreteTopology_map_continuousMulEquiv (TauCeti.ContinuousAut.conj g) H

@[simp]
theorem discreteTopology_conjAct_smul (g : G) (H : Subgroup G) :
    DiscreteTopology (ConjAct.toConjAct g • H : Subgroup G) ↔ DiscreteTopology H :=
  discreteTopology_mulAut_conj_smul g H

@[grind =]
theorem isCocompact_mulAut_conj_smul_iff (g : G) (H : Subgroup G) :
    (MulAut.conj g • H).IsCocompact ↔ H.IsCocompact := by simp

@[grind =]
theorem isCocompact_conjAct_smul_iff (g : G) (H : Subgroup G) :
    (ConjAct.toConjAct g • H).IsCocompact ↔ H.IsCocompact := by simp

@[grind =]
theorem isUniformLattice_mulAut_conj_smul_iff (g : G) (H : Subgroup G) :
    (MulAut.conj g • H).IsUniformLattice ↔ H.IsUniformLattice := by simp

@[grind =]
theorem isUniformLattice_conjAct_smul_iff (g : G) (H : Subgroup G) :
    (ConjAct.toConjAct g • H).IsUniformLattice ↔ H.IsUniformLattice := by simp

instance instIsCocompactMulAutConjSMul (g : G) (H : Subgroup G) [H.IsCocompact] :
    (MulAut.conj g • H).IsCocompact :=
  (isCocompact_mulAut_conj_smul_iff g H).mpr ‹_›

instance instIsCocompactConjActSMul (g : G) (H : Subgroup G) [H.IsCocompact] :
    (ConjAct.toConjAct g • H).IsCocompact :=
  (isCocompact_conjAct_smul_iff g H).mpr ‹_›

instance instIsUniformLatticeMulAutConjSMul (g : G) (H : Subgroup G) [H.IsUniformLattice] :
    (MulAut.conj g • H).IsUniformLattice :=
  (isUniformLattice_mulAut_conj_smul_iff g H).mpr ‹_›

instance instIsUniformLatticeConjActSMul (g : G) (H : Subgroup G) [H.IsUniformLattice] :
    (ConjAct.toConjAct g • H).IsUniformLattice :=
  (isUniformLattice_conjAct_smul_iff g H).mpr ‹_›
end Conjugation
end EquivAndConjugation
end Subgroup

namespace QuotientGroup

section Prod
variable {G₁ G₂ : Type*} [Group G₁] [TopologicalSpace G₁] [SeparatelyContinuousMul G₁]
  [Group G₂] [TopologicalSpace G₂] [SeparatelyContinuousMul G₂]

@[to_additive  ]
def prodHomeomorph (H₁ : Subgroup G₁) (H₂ : Subgroup G₂) :
    (G₁ × G₂) ⧸ (H₁.prod H₂) ≃ₜ (G₁ ⧸ H₁) × (G₂ ⧸ H₂) where
  toEquiv := QuotientGroup.prodEquiv H₁ H₂
  continuous_toFun := (QuotientGroup.isQuotientMap_mk (H₁.prod H₂)).continuous_iff.mpr <|
    (QuotientGroup.continuous_mk.comp continuous_fst).prodMk
      (QuotientGroup.continuous_mk.comp continuous_snd)
  continuous_invFun :=
    ((QuotientGroup.isOpenQuotientMap_mk (N := H₁)).prodMap
      (QuotientGroup.isOpenQuotientMap_mk (N := H₂))).isQuotientMap.continuous_iff.mpr <|
      QuotientGroup.continuous_mk.congr fun p ↦
        ((QuotientGroup.prodEquiv H₁ H₂).symm_apply_apply (QuotientGroup.mk p)).symm

@[to_additive (attr := simp)  ]
theorem prodHomeomorph_mk (H₁ : Subgroup G₁) (H₂ : Subgroup G₂) (g₁ : G₁) (g₂ : G₂) :
    prodHomeomorph H₁ H₂ ((g₁, g₂) : (G₁ × G₂) ⧸ H₁.prod H₂) =
      ((g₁ : G₁ ⧸ H₁), (g₂ : G₂ ⧸ H₂)) := by rfl

@[to_additive (attr := simp)  ]
theorem prodHomeomorph_symm_mk (H₁ : Subgroup G₁) (H₂ : Subgroup G₂) (g₁ : G₁) (g₂ : G₂) :
    (prodHomeomorph H₁ H₂).symm ((g₁ : G₁ ⧸ H₁), (g₂ : G₂ ⧸ H₂)) =
      ((g₁, g₂) : (G₁ × G₂) ⧸ H₁.prod H₂) :=
  (prodHomeomorph H₁ H₂).symm_apply_apply ((g₁, g₂) : (G₁ × G₂) ⧸ H₁.prod H₂)
end Prod
end QuotientGroup

namespace Subgroup

section Prod
variable {G₁ G₂ : Type*} [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]

@[to_additive  ]
def prodContinuousMulEquiv (H₁ : Subgroup G₁) (H₂ : Subgroup G₂) :
    ↥(H₁.prod H₂) ≃ₜ* H₁ × H₂ where
  toMulEquiv := H₁.prodEquiv H₂
  continuous_toFun :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  continuous_invFun :=
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _

@[to_additive (attr := simp)  ]
theorem prodContinuousMulEquiv_apply (H₁ : Subgroup G₁) (H₂ : Subgroup G₂) (x : H₁.prod H₂) :
    prodContinuousMulEquiv H₁ H₂ x = (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩) := by rfl

@[to_additive (attr := simp)  ]
theorem coe_prodContinuousMulEquiv_symm_apply (H₁ : Subgroup G₁) (H₂ : Subgroup G₂) (x : H₁ × H₂) :
    ((prodContinuousMulEquiv H₁ H₂).symm x : G₁ × G₂) = ((x.1 : G₁), (x.2 : G₂)) := by rfl

@[to_additive (attr := simp)  ]
theorem discreteTopology_prod (H₁ : Subgroup G₁) (H₂ : Subgroup G₂) :
    DiscreteTopology ↥(H₁.prod H₂) ↔ DiscreteTopology H₁ ∧ DiscreteTopology H₂ := by
  rw [(prodContinuousMulEquiv H₁ H₂).toHomeomorph.discreteTopology_iff]
  refine ⟨fun _ ↦ ⟨discreteTopology_iff_forall_isOpen.mpr fun U ↦ ?_,
    discreteTopology_iff_forall_isOpen.mpr fun V ↦ ?_⟩, fun ⟨_, _⟩ ↦ inferInstance⟩
  · have hU : U = (fun x : H₁ ↦ (x, (1 : H₂))) ⁻¹' (U ×ˢ Set.univ) := by ext; simp
    rw [hU]
    exact (isOpen_discrete _).preimage (continuous_id.prodMk continuous_const)
  · have hV : V = (fun y : H₂ ↦ ((1 : H₁), y)) ⁻¹' (Set.univ ×ˢ V) := by ext; simp
    rw [hV]
    exact (isOpen_discrete _).preimage (continuous_const.prodMk continuous_id)

section SeparatelyContinuous
variable [SeparatelyContinuousMul G₁] [SeparatelyContinuousMul G₂]

@[to_additive (attr := simp)  ]
theorem compactSpace_quotient_prod (H₁ : Subgroup G₁) (H₂ : Subgroup G₂) :
    CompactSpace ((G₁ × G₂) ⧸ H₁.prod H₂) ↔ CompactSpace (G₁ ⧸ H₁) ∧ CompactSpace (G₂ ⧸ H₂) := by
  rw [homeomorph_compactSpace_iff (QuotientGroup.prodHomeomorph H₁ H₂)]
  refine ⟨fun _ ↦ ⟨?_, ?_⟩, fun ⟨_, _⟩ ↦ inferInstance⟩
  · have h₁ : Function.Surjective (Prod.fst : (G₁ ⧸ H₁) × (G₂ ⧸ H₂) → G₁ ⧸ H₁) :=
      fun q₁ ↦ ⟨(q₁, QuotientGroup.mk 1), rfl⟩
    exact h₁.compactSpace continuous_fst
  · have h₂ : Function.Surjective (Prod.snd : (G₁ ⧸ H₁) × (G₂ ⧸ H₂) → G₂ ⧸ H₂) :=
      fun q₂ ↦ ⟨(QuotientGroup.mk 1, q₂), rfl⟩
    exact h₂.compactSpace continuous_snd

@[to_additive (attr := grind =)  ]
theorem isCocompact_prod_iff (H₁ : Subgroup G₁) (H₂ : Subgroup G₂) :
    (H₁.prod H₂).IsCocompact ↔ H₁.IsCocompact ∧ H₂.IsCocompact := by simp

@[to_additive  ]
instance instIsCocompactProd (H₁ : Subgroup G₁) (H₂ : Subgroup G₂)
    [H₁.IsCocompact] [H₂.IsCocompact] : (H₁.prod H₂).IsCocompact :=
  (isCocompact_prod_iff H₁ H₂).mpr ⟨‹_›, ‹_›⟩

@[to_additive (attr := grind =)  ]
theorem isUniformLattice_prod_iff (H₁ : Subgroup G₁) (H₂ : Subgroup G₂) :
    (H₁.prod H₂).IsUniformLattice ↔ H₁.IsUniformLattice ∧ H₂.IsUniformLattice := by
  rw [isUniformLattice_iff, isUniformLattice_iff, isUniformLattice_iff, discreteTopology_prod,
    compactSpace_quotient_prod, and_and_and_comm]

@[to_additive  ]
instance instIsUniformLatticeProd (H₁ : Subgroup G₁) (H₂ : Subgroup G₂)
    [H₁.IsUniformLattice] [H₂.IsUniformLattice] : (H₁.prod H₂).IsUniformLattice :=
  (isUniformLattice_prod_iff H₁ H₂).mpr ⟨‹_›, ‹_›⟩
end SeparatelyContinuous
end Prod

section CompactAmbient
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T1Space G]
  [CompactSpace G]

@[to_additive  ]
theorem discreteTopology_iff_finite_of_compactSpace (Γ : Subgroup G) :
    DiscreteTopology Γ ↔ Finite Γ :=
  ⟨fun _ ↦ have : CompactSpace Γ :=
      isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_discreteTopology (U := Γ)).isCompact
    finite_of_compact_of_discrete, fun _ ↦ inferInstance⟩

@[to_additive  ]
theorem isUniformLattice_iff_finite_of_compactSpace (Γ : Subgroup G) :
    Γ.IsUniformLattice ↔ Finite Γ := by
  rw [isUniformLattice_iff_isCocompact, and_iff_left (instIsCocompactOfCompactSpace Γ),
    discreteTopology_iff_finite_of_compactSpace]
end CompactAmbient
end Subgroup

@[to_additive  ]
theorem Subgroup.indiscreteTopology_quotient_of_dense {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] {H : Subgroup G} (hH : Dense (H : Set G)) :
    IndiscreteTopology (G ⧸ H) := by
  have hmem : ∀ {x y : G} {U : Set (G ⧸ H)}, IsOpen U → (x : G ⧸ H) ∈ U → (y : G ⧸ H) ∈ U := by
    intro x y U hU hx
    have hopen : IsOpen ((fun z : G ↦ y * z) ⁻¹' ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' U)) :=
      (hU.preimage QuotientGroup.continuous_mk).preimage (continuous_const_mul y)
    have hne : ((fun z : G ↦ y * z) ⁻¹' ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' U)).Nonempty :=
      ⟨y⁻¹ * x, by simpa using hx⟩
    obtain ⟨z, hzU, hzH⟩ := hH.inter_open_nonempty _ hopen hne
    have hmk : (QuotientGroup.mk (y * z) : G ⧸ H) = QuotientGroup.mk y :=
      QuotientGroup.eq.mpr (by simpa using H.inv_mem hzH)
    exact hmk ▸ hzU
  refine IndiscreteTopology.of_forall_inseparable fun q₁ q₂ ↦ ?_
  obtain ⟨x₁, rfl⟩ := QuotientGroup.mk_surjective q₁
  obtain ⟨x₂, rfl⟩ := QuotientGroup.mk_surjective q₂
  exact inseparable_iff_forall_isOpen.mpr fun U hU ↦ ⟨hmem hU, hmem hU⟩

namespace AddSubgroup

theorem isCocompact_zmultiples_real {p : ℝ} (hp : p ≠ 0) :
    (AddSubgroup.zmultiples p).IsCocompact := by
  rcases lt_or_gt_of_ne hp with hp_neg | hp_pos
  · rw [← zmultiples_neg]
    have : Fact (0 < -p) := ⟨neg_pos.mpr hp_neg⟩
    exact ⟨(inferInstance : CompactSpace (AddCircle (-p)))⟩
  · have : Fact (0 < p) := ⟨hp_pos⟩
    exact ⟨(inferInstance : CompactSpace (AddCircle p))⟩

theorem isUniformLattice_zmultiples_real {p : ℝ} (hp : p ≠ 0) :
    (AddSubgroup.zmultiples p).IsUniformLattice where
  toIsCocompact := isCocompact_zmultiples_real hp
  discreteTopology := inferInstance

instance instIsCocompactZMultiplesOneReal : (AddSubgroup.zmultiples (1 : ℝ)).IsCocompact :=
  isCocompact_zmultiples_real one_ne_zero

instance instIsUniformLatticeZMultiplesOneReal :
    (AddSubgroup.zmultiples (1 : ℝ)).IsUniformLattice :=
  isUniformLattice_zmultiples_real one_ne_zero

theorem not_isCocompact_bot_real : ¬ (⊥ : AddSubgroup ℝ).IsCocompact :=
  not_isCocompact_bot_of_not_compactSpace (not_compactSpace_iff.mpr inferInstance)

theorem not_isUniformLattice_bot_real : ¬ (⊥ : AddSubgroup ℝ).IsUniformLattice := fun h ↦
  not_isCocompact_bot_real h.toIsCocompact

theorem dense_range_ratCast_real :
    Dense (((Rat.castHom ℝ).toAddMonoidHom.range : AddSubgroup ℝ) : Set ℝ) :=
  Rat.denseRange_cast

instance instIndiscreteTopologyQuotientRangeRatCastReal :
    IndiscreteTopology (ℝ ⧸ ((Rat.castHom ℝ).toAddMonoidHom.range : AddSubgroup ℝ)) :=
  AddSubgroup.indiscreteTopology_quotient_of_dense dense_range_ratCast_real

instance instIsCocompactRangeRatCastReal :
    ((Rat.castHom ℝ).toAddMonoidHom.range : AddSubgroup ℝ).IsCocompact := by
  refine IsCocompact.mono (H := AddSubgroup.zmultiples (1 : ℝ)) ?_
  exact zmultiples_le.mpr ⟨1, map_one (Rat.castHom ℝ)⟩

theorem not_discreteTopology_range_ratCast_real :
    ¬ DiscreteTopology ((Rat.castHom ℝ).toAddMonoidHom.range : AddSubgroup ℝ) := fun _ ↦ by
  let Q : AddSubgroup ℝ := (Rat.castHom ℝ).toAddMonoidHom.range
  have huniv : (Q : Set ℝ) = Set.univ :=
    (AddSubgroup.isClosed_of_discreteTopology (U := Q)).closure_eq ▸
      dense_range_ratCast_real.closure_eq
  exact irrational_sqrt_two (show Real.sqrt 2 ∈ (Q : Set ℝ) from huniv ▸ Set.mem_univ _)

theorem not_isUniformLattice_range_ratCast_real :
    ¬ ((Rat.castHom ℝ).toAddMonoidHom.range : AddSubgroup ℝ).IsUniformLattice := fun h ↦
  not_discreteTopology_range_ratCast_real h.discreteTopology

theorem exists_isUniformLattice_real : ∃ Γ : AddSubgroup ℝ, Γ.IsUniformLattice :=
  ⟨AddSubgroup.zmultiples (1 : ℝ), inferInstance⟩

theorem exists_discrete_not_isCocompact_real :
    ∃ Γ : AddSubgroup ℝ, DiscreteTopology Γ ∧ ¬ Γ.IsCocompact :=
  ⟨⊥, inferInstance, not_isCocompact_bot_real⟩

theorem exists_isCocompact_not_discrete_real :
    ∃ Γ : AddSubgroup ℝ, Γ.IsCocompact ∧ ¬ DiscreteTopology Γ :=
  ⟨(Rat.castHom ℝ).toAddMonoidHom.range, inferInstance, not_discreteTopology_range_ratCast_real⟩
end AddSubgroup

namespace Subgroup

private def toSubgroupHomeomorph {A : Type*} [AddGroup A] [TopologicalSpace A]
    (H : AddSubgroup A) : ↥(AddSubgroup.toSubgroup H) ≃ₜ H where
  toFun x := ⟨Multiplicative.toAdd x.1, x.2⟩
  invFun y := ⟨Multiplicative.ofAdd y.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_toAdd.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_ofAdd.comp continuous_subtype_val).subtype_mk _

private def quotientToSubgroupHomeomorph {A : Type*} [AddGroup A] [TopologicalSpace A]
    (H : AddSubgroup A) : Multiplicative A ⧸ AddSubgroup.toSubgroup H ≃ₜ A ⧸ H :=
  Homeomorph.Quotient.congr ⟨Multiplicative.toAdd, continuous_toAdd, continuous_ofAdd⟩ fun x y ↦ by
    rw [QuotientGroup.leftRel_apply, QuotientAddGroup.leftRel_apply]
    rfl

theorem exists_isUniformLattice_multiplicative_real :
    ∃ Γ : Subgroup (Multiplicative ℝ), Γ.IsUniformLattice := by
  let H : AddSubgroup ℝ := AddSubgroup.zmultiples (1 : ℝ)
  refine ⟨AddSubgroup.toSubgroup H, ?_⟩
  rw [isUniformLattice_iff, (toSubgroupHomeomorph H).discreteTopology_iff,
    homeomorph_compactSpace_iff (quotientToSubgroupHomeomorph H)]
  exact ⟨inferInstance, inferInstance⟩

theorem exists_discrete_not_isCocompact_multiplicative_real :
    ∃ Γ : Subgroup (Multiplicative ℝ), DiscreteTopology Γ ∧ ¬ Γ.IsCocompact := by
  refine ⟨⊥, inferInstance, not_isCocompact_bot_of_not_compactSpace ?_⟩
  have hhomeo : Multiplicative ℝ ≃ₜ ℝ := ⟨Multiplicative.toAdd, continuous_toAdd, continuous_ofAdd⟩
  exact fun hc ↦ (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℝ))
    ((homeomorph_compactSpace_iff hhomeo).mp hc)

theorem exists_isCocompact_not_discrete_multiplicative_real :
    ∃ Γ : Subgroup (Multiplicative ℝ), Γ.IsCocompact ∧ ¬ DiscreteTopology Γ := by
  let Q : AddSubgroup ℝ := (Rat.castHom ℝ).toAddMonoidHom.range
  refine ⟨AddSubgroup.toSubgroup Q, ?_, (toSubgroupHomeomorph Q).discreteTopology_iff.not.mpr
    AddSubgroup.not_discreteTopology_range_ratCast_real⟩
  exact ⟨(homeomorph_compactSpace_iff (quotientToSubgroupHomeomorph Q)).mpr inferInstance⟩
end Subgroup
