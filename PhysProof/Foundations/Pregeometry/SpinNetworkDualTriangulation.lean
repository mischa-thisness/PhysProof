import PhysProof.Foundations.Pregeometry.SpinNetwork
import PhysProof.Util.AssertPureKernel

/-! Spin Network Dual to a Triangulation — A closed triangulation is a set of tetrahedra, with every triangle in exactly two. Spins on its triangles make the dual graph a 4-valent spin network. It may be empty, disconnected, or singular. -/

namespace PhysProof.Pregeometry

open PhysProof.SU2Irreps

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure ClosedTriangulation (P : Type*) [DecidableEq P] where
  tetrahedra : Finset (Finset P)
  card_eq_four : ∀ t ∈ tetrahedra, t.card = 4
  two_tetrahedra : ∀ t ∈ tetrahedra, ∀ f ⊆ t, f.card = 3 →
    (tetrahedra.filter (fun s => f ⊆ s)).card = 2

namespace ClosedTriangulation

variable {P : Type*} [DecidableEq P] (T : ClosedTriangulation P)

def dualGraph : SimpleGraph T.tetrahedra where
  Adj s t := s ≠ t ∧ (s.val ∩ t.val).card = 3
  symm := ⟨fun s t h => ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel T.dualGraph.Adj :=
  fun s t => inferInstanceAs (Decidable (s ≠ t ∧ (s.val ∩ t.val).card = 3))

def dualSpinNetwork (spin : Finset P → SpinLabel) : SpinNetwork T.tetrahedra where
  graph := T.dualGraph
  edgeLabel s t := if T.dualGraph.Adj s t then spin (s.val ∩ t.val) else 0
  edgeLabel_symm s t := by
    simp only [T.dualGraph.adj_comm s t, Finset.inter_comm s.val t.val]
  edgeLabel_zero _ _ h := ite_eq_right h

private lemma inter_eq_of_subset_card_three (s t : T.tetrahedra) (hst : s ≠ t)
    {f : Finset P} (hf_card : f.card = 3) (hfs : f ⊆ s.val) (hft : f ⊆ t.val) :
    s.val ∩ t.val = f := by
  have hsub : f ⊆ s.val ∩ t.val := Finset.subset_inter hfs hft
  have hge : f.card ≤ (s.val ∩ t.val).card := Finset.card_le_card hsub
  have hs4 : s.val.card = 4 := T.card_eq_four s.val s.property
  have ht4 : t.val.card = 4 := T.card_eq_four t.val t.property
  have hle : (s.val ∩ t.val).card ≤ s.val.card :=
    Finset.card_le_card Finset.inter_subset_left
  have hne4 : (s.val ∩ t.val).card ≠ 4 := by
    intro h4
    have h1 : s.val ∩ t.val = s.val :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have h2 : s.val ∩ t.val = t.val :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hst (Subtype.ext (h1.symm.trans h2))
  have hcard : (s.val ∩ t.val).card = 3 := by omega
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

theorem dualSpinNetwork_valence (spin : Finset P → SpinLabel) (t : T.tetrahedra) :
    (T.dualSpinNetwork spin).valence t = 4 := by
  unfold SpinNetwork.valence
  refine Eq.trans (b := (t.val.powersetCard 3).card) ?_ ?_
  · refine Finset.card_bij (fun s _ => s.val ∩ t.val) ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_filter] at hw
      have hadj : t ≠ w ∧ (t.val ∩ w.val).card = 3 := hw.2
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.inter_subset_right, ?_⟩
      rw [Finset.inter_comm]
      exact hadj.2
    · intro w₁ hw₁ w₂ hw₂ heq
      rw [Finset.mem_filter] at hw₁ hw₂
      have hadj₁ : t ≠ w₁ ∧ (t.val ∩ w₁.val).card = 3 := hw₁.2
      have hadj₂ : t ≠ w₂ ∧ (t.val ∩ w₂.val).card = 3 := hw₂.2
      let f : Finset P := w₁.val ∩ t.val
      have hf_sub_t : f ⊆ t.val := Finset.inter_subset_right
      have hf_card : f.card = 3 := by
        dsimp only [f]
        rw [Finset.inter_comm]
        exact hadj₁.2
      have hcard2 : (T.tetrahedra.filter (fun s => f ⊆ s)).card = 2 :=
        T.two_tetrahedra t.val t.property f hf_sub_t hf_card
      have ht_mem : t.val ∈ T.tetrahedra.filter (fun s => f ⊆ s) :=
        Finset.mem_filter.mpr ⟨t.property, hf_sub_t⟩
      have hw₁_mem : w₁.val ∈ T.tetrahedra.filter (fun s => f ⊆ s) :=
        Finset.mem_filter.mpr ⟨w₁.property, Finset.inter_subset_left⟩
      have hw₂_mem : w₂.val ∈ T.tetrahedra.filter (fun s => f ⊆ s) := by
        refine Finset.mem_filter.mpr ⟨w₂.property, ?_⟩
        dsimp only [f]
        rw [heq]
        exact Finset.inter_subset_left
      have hpair_sub : ({t.val, w₁.val} : Finset (Finset P)) ⊆
          T.tetrahedra.filter (fun s => f ⊆ s) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ht_mem
        · exact hw₁_mem
      have hpair_card : ({t.val, w₁.val} : Finset (Finset P)).card = 2 :=
        Finset.card_pair (fun h => hadj₁.1 (Subtype.ext h))
      have hpair_eq : ({t.val, w₁.val} : Finset (Finset P)) =
          T.tetrahedra.filter (fun s => f ⊆ s) :=
        Finset.eq_of_subset_of_card_le hpair_sub (by rw [hcard2, hpair_card])
      rw [← hpair_eq] at hw₂_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw₂_mem
      rcases hw₂_mem with h | h
      · exact False.elim (hadj₂.1 (Subtype.ext h.symm))
      · exact Subtype.ext h.symm
    · intro f hf
      rw [Finset.mem_powersetCard] at hf
      have hcard2 : (T.tetrahedra.filter (fun s => f ⊆ s)).card = 2 :=
        T.two_tetrahedra t.val t.property f hf.1 hf.2
      have ht_mem : t.val ∈ T.tetrahedra.filter (fun s => f ⊆ s) :=
        Finset.mem_filter.mpr ⟨t.property, hf.1⟩
      have herase_pos : 0 < ((T.tetrahedra.filter (fun s => f ⊆ s)).erase t.val).card := by
        rw [Finset.card_erase_of_mem ht_mem, hcard2]
        omega
      obtain ⟨s, hs⟩ := Finset.card_pos.mp herase_pos
      rw [Finset.mem_erase, Finset.mem_filter] at hs
      let w : T.tetrahedra := ⟨s, hs.2.1⟩
      have hwt : w ≠ t := fun h => hs.1 (congrArg Subtype.val h)
      have hinter : w.val ∩ t.val = f :=
        T.inter_eq_of_subset_card_three w t hwt hf.2 hs.2.2 hf.1
      refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, ⟨hwt.symm, ?_⟩⟩, hinter⟩
      rw [Finset.inter_comm, hinter]
      exact hf.2
  · rw [Finset.card_powersetCard, T.card_eq_four t.val t.property]
    rfl

theorem dualSpinNetwork_edge_iff_shared_triangle (spin : Finset P → SpinLabel)
    (s t : T.tetrahedra) (hst : s ≠ t) :
    (T.dualSpinNetwork spin).graph.Adj s t ↔ ∃ f : Finset P, f.card = 3 ∧ f ⊆ s ∧ f ⊆ t := by
  constructor
  · intro h
    exact ⟨s.val ∩ t.val, h.2, Finset.inter_subset_left, Finset.inter_subset_right⟩
  · rintro ⟨f, hf_card, hfs, hft⟩
    refine ⟨hst, ?_⟩
    rw [T.inter_eq_of_subset_card_three s t hst hf_card hfs hft]
    exact hf_card

def fourSimplexBoundary : ClosedTriangulation (Fin 5) where
  tetrahedra := Finset.univ.powersetCard 4
  card_eq_four := by decide
  two_tetrahedra := by decide

theorem fourSimplexBoundary_card : fourSimplexBoundary.tetrahedra.card = 5 := by
  change ((Finset.univ : Finset (Fin 5)).powersetCard 4).card = 5
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rfl

end ClosedTriangulation

end PhysProof.Pregeometry

assert_pure_kernel PhysProof.Pregeometry.ClosedTriangulation.dualSpinNetwork_valence
assert_pure_kernel PhysProof.Pregeometry.ClosedTriangulation.dualSpinNetwork_edge_iff_shared_triangle
assert_pure_kernel PhysProof.Pregeometry.ClosedTriangulation.fourSimplexBoundary_card
