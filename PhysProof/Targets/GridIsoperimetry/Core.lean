import PhysProof.Targets.Grid.GridCircuitBoundary
import PhysProof.Physics.Quantum.GridEntropy
import PhysProof.Physics.Quantum.GridEntropySubadditivity
import PhysProof.Physics.Quantum.GridEntropySubmodularity
import PhysProof.Physics.Quantum.GridEntropyRegionDistance
import PhysProof.Physics.Quantum.GridEntropyConditional
import PhysProof.Physics.Quantum.GridEntropyRegionStability
import PhysProof.Physics.Quantum.GridEntropyConditionerStability
import PhysProof.Util.AssertPureKernel

/-! Core — Base shard of `PhysProof.Targets.GridIsoperimetry` (sections 1–10): - Discrete intermediate-value lemma (`exists_flip`) and mixed-line crossing edges. -/

noncomputable section
namespace PhysProof.GridAreaLaw
open GridQuantumState

theorem exists_flip_aux {P : ℕ → Prop} :
    ∀ n a : ℕ, ¬ (P a ↔ P (a + n)) →
      ∃ k, a ≤ k ∧ k + 1 ≤ a + n ∧ ¬ (P k ↔ P (k + 1))
  | 0, a, h => absurd Iff.rfl h
  | n + 1, a, h => by
    by_cases hn : P (a + n) ↔ P (a + n + 1)
    · obtain ⟨k, hk1, hk2, hk⟩ := exists_flip_aux n a (fun h' => h (h'.trans hn))
      exact ⟨k, hk1, by omega, hk⟩
    · exact ⟨a + n, by omega, by omega, hn⟩

theorem exists_flip {P : ℕ → Prop} {a b : ℕ} (ha : P a) (hb : ¬ P b) :
    ∃ k, min a b ≤ k ∧ k + 1 ≤ max a b ∧ ¬ (P k ↔ P (k + 1)) := by
  rcases le_total a b with hab | hab
  · obtain ⟨k, h1, h2, hk⟩ := exists_flip_aux (P := P) (b - a) a
      (by rw [Nat.add_sub_cancel' hab]; exact fun h => hb (h.mp ha))
    exact ⟨k, by rw [min_eq_left hab]; exact h1, by rw [max_eq_right hab]; omega, hk⟩
  · obtain ⟨k, h1, h2, hk⟩ := exists_flip_aux (P := P) (a - b) b
      (by rw [Nat.add_sub_cancel' hab]; exact fun h => hb (h.mpr ha))
    exact ⟨k, by rw [min_eq_right hab]; exact h1, by rw [max_eq_left hab]; omega, hk⟩

variable {L : ℕ}

theorem exists_rowEdge_crossing (A : Finset (Vertex L)) (i : Fin L) {j j' : Fin L}
    (hj : (i, j) ∈ A) (hj' : (i, j') ∉ A) :
    ∃ (k k' : Fin L) (hk : k.val + 1 = k'.val),
      Crosses (⟨((i, k), (i, k')), Or.inr ⟨rfl, hk⟩⟩ : Edge L) A := by
  let P : ℕ → Prop := fun m => ∃ h : m < L, (i, (⟨m, h⟩ : Fin L)) ∈ A
  have hPj : P j.val := ⟨j.isLt, hj⟩
  have hPj' : ¬ P j'.val := fun ⟨_, hm⟩ => hj' hm
  obtain ⟨m, -, hm, hflip⟩ := exists_flip hPj hPj'
  have hmL : m + 1 < L := lt_of_le_of_lt hm (max_lt j.isLt j'.isLt)
  have hm0 : m < L := by omega
  have e0 : P m ↔ (i, (⟨m, hm0⟩ : Fin L)) ∈ A := ⟨fun ⟨_, h⟩ => h, fun h => ⟨hm0, h⟩⟩
  have e1 : P (m + 1) ↔ (i, (⟨m + 1, hmL⟩ : Fin L)) ∈ A :=
    ⟨fun ⟨_, h⟩ => h, fun h => ⟨hmL, h⟩⟩
  refine ⟨⟨m, hm0⟩, ⟨m + 1, hmL⟩, rfl, ?_⟩
  change ((i, (⟨m, hm0⟩ : Fin L)) ∈ A ∧ (i, (⟨m + 1, hmL⟩ : Fin L)) ∉ A) ∨
    ((i, (⟨m, hm0⟩ : Fin L)) ∉ A ∧ (i, (⟨m + 1, hmL⟩ : Fin L)) ∈ A)
  rw [e0, e1] at hflip
  tauto

theorem exists_colEdge_crossing (A : Finset (Vertex L)) (j : Fin L) {i i' : Fin L}
    (hi : (i, j) ∈ A) (hi' : (i', j) ∉ A) :
    ∃ (k k' : Fin L) (hk : k.val + 1 = k'.val),
      Crosses (⟨((k, j), (k', j)), Or.inl ⟨hk, rfl⟩⟩ : Edge L) A := by
  let P : ℕ → Prop := fun m => ∃ h : m < L, ((⟨m, h⟩ : Fin L), j) ∈ A
  have hPi : P i.val := ⟨i.isLt, hi⟩
  have hPi' : ¬ P i'.val := fun ⟨_, hm⟩ => hi' hm
  obtain ⟨m, -, hm, hflip⟩ := exists_flip hPi hPi'
  have hmL : m + 1 < L := lt_of_le_of_lt hm (max_lt i.isLt i'.isLt)
  have hm0 : m < L := by omega
  have e0 : P m ↔ ((⟨m, hm0⟩ : Fin L), j) ∈ A := ⟨fun ⟨_, h⟩ => h, fun h => ⟨hm0, h⟩⟩
  have e1 : P (m + 1) ↔ ((⟨m + 1, hmL⟩ : Fin L), j) ∈ A :=
    ⟨fun ⟨_, h⟩ => h, fun h => ⟨hmL, h⟩⟩
  refine ⟨⟨m, hm0⟩, ⟨m + 1, hmL⟩, rfl, ?_⟩
  change (((⟨m, hm0⟩ : Fin L), j) ∈ A ∧ ((⟨m + 1, hmL⟩ : Fin L), j) ∉ A) ∨
    (((⟨m, hm0⟩ : Fin L), j) ∉ A ∧ ((⟨m + 1, hmL⟩ : Fin L), j) ∈ A)
  rw [e0, e1] at hflip
  tauto

def rowsCrossing (A : Finset (Vertex L)) : Finset (Fin L) :=
  Finset.univ.filter (fun i => (∃ j, (i, j) ∈ A) ∧ ∃ j, (i, j) ∉ A)

def colsCrossing (A : Finset (Vertex L)) : Finset (Fin L) :=
  Finset.univ.filter (fun j => (∃ i, (i, j) ∈ A) ∧ ∃ i, (i, j) ∉ A)

theorem exists_crossingEdge_of_mem_rowsCrossing {A : Finset (Vertex L)} {i : Fin L}
    (hi : i ∈ rowsCrossing A) :
    ∃ e : CrossingEdge A, e.val.val.1.1 = i ∧ e.val.val.2.1 = i := by
  obtain ⟨-, ⟨j, hj⟩, ⟨j', hj'⟩⟩ := Finset.mem_filter.mp hi
  obtain ⟨k, k', hk, hc⟩ := exists_rowEdge_crossing A i hj hj'
  exact ⟨⟨_, hc⟩, rfl, rfl⟩

theorem exists_crossingEdge_of_mem_colsCrossing {A : Finset (Vertex L)} {j : Fin L}
    (hj : j ∈ colsCrossing A) :
    ∃ e : CrossingEdge A, e.val.val.1.2 = j ∧ e.val.val.2.2 = j ∧
      e.val.val.1.1 ≠ e.val.val.2.1 := by
  obtain ⟨-, ⟨i, hi⟩, ⟨i', hi'⟩⟩ := Finset.mem_filter.mp hj
  obtain ⟨k, k', hk, hc⟩ := exists_colEdge_crossing A j hi hi'
  refine ⟨⟨_, hc⟩, rfl, rfl, ?_⟩
  change k ≠ k'
  intro h
  subst h
  omega

def lineOf (e : Edge L) : Fin L ⊕ Fin L :=
  if e.val.1.1 = e.val.2.1 then Sum.inl e.val.1.1 else Sum.inr e.val.1.2

theorem card_rowsCrossing_add_card_colsCrossing_le (A : Finset (Vertex L)) :
    (rowsCrossing A).card + (colsCrossing A).card ≤ Fintype.card (CrossingEdge A) := by
  have hsub : (rowsCrossing A).disjSum (colsCrossing A) ⊆
      Finset.univ.image (fun e : CrossingEdge A => lineOf e.val) := by
    intro x hx
    rcases x with i | j
    · rw [Finset.inl_mem_disjSum] at hx
      obtain ⟨e, he1, he2⟩ := exists_crossingEdge_of_mem_rowsCrossing hx
      exact Finset.mem_image.mpr ⟨e, Finset.mem_univ _, by simp [lineOf, he1, he2]⟩
    · rw [Finset.inr_mem_disjSum] at hx
      obtain ⟨e, he1, -, hne⟩ := exists_crossingEdge_of_mem_colsCrossing hx
      exact Finset.mem_image.mpr ⟨e, Finset.mem_univ _, by simp [lineOf, hne, he1]⟩
  calc (rowsCrossing A).card + (colsCrossing A).card
      = ((rowsCrossing A).disjSum (colsCrossing A)).card := (Finset.card_disjSum _ _).symm
    _ ≤ (Finset.univ.image (fun e : CrossingEdge A => lineOf e.val)).card :=
      Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (CrossingEdge A)).card := Finset.card_image_le
    _ = Fintype.card (CrossingEdge A) := Finset.card_univ

theorem crosses_compl_iff (e : Edge L) (A : Finset (Vertex L)) :
    Crosses e Aᶜ ↔ Crosses e A := by
  unfold Crosses
  simp only [Finset.mem_compl]
  tauto

theorem card_crossingEdge_compl (A : Finset (Vertex L)) :
    Fintype.card (CrossingEdge Aᶜ) = Fintype.card (CrossingEdge A) :=
  Fintype.card_congr (Equiv.subtypeEquivRight (fun e => crosses_compl_iff e A))

theorem four_mul_card_le_crossing_sq_of_noFullLine (A : Finset (Vertex L))
    (hrow : ∀ i : Fin L, ∃ j, (i, j) ∉ A) (hcol : ∀ j : Fin L, ∃ i, (i, j) ∉ A) :
    4 * A.card ≤ Fintype.card (CrossingEdge A) ^ 2 := by
  have hsub : A ⊆ rowsCrossing A ×ˢ colsCrossing A := by
    rintro ⟨i, j⟩ hij
    rw [Finset.mem_product]
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hij⟩, hrow i⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, hij⟩, hcol j⟩⟩
  have h1 : A.card ≤ (rowsCrossing A).card * (colsCrossing A).card := by
    rw [← Finset.card_product]
    exact Finset.card_le_card hsub
  have h2 := card_rowsCrossing_add_card_colsCrossing_le A
  have h3 := four_mul_le_sq_add (rowsCrossing A).card (colsCrossing A).card
  have h4 : ((rowsCrossing A).card + (colsCrossing A).card) ^ 2 ≤
      Fintype.card (CrossingEdge A) ^ 2 := Nat.pow_le_pow_left h2 2
  calc 4 * A.card ≤ 4 * ((rowsCrossing A).card * (colsCrossing A).card) :=
        Nat.mul_le_mul_left 4 h1
    _ = 4 * (rowsCrossing A).card * (colsCrossing A).card := by ring
    _ ≤ ((rowsCrossing A).card + (colsCrossing A).card) ^ 2 := h3
    _ ≤ Fintype.card (CrossingEdge A) ^ 2 := h4

theorem le_card_crossingEdge_of_full_rows (A : Finset (Vertex L)) {i i' : Fin L}
    (hi : ∀ j, (i, j) ∈ A) (hi' : ∀ j, (i', j) ∉ A) :
    L ≤ Fintype.card (CrossingEdge A) := by
  have hc : colsCrossing A = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro j
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, hi j⟩, ⟨i', hi' j⟩⟩
  have h := card_rowsCrossing_add_card_colsCrossing_le A
  rw [hc, Finset.card_univ, Fintype.card_fin] at h
  omega

theorem le_card_crossingEdge_of_full_cols (A : Finset (Vertex L)) {j j' : Fin L}
    (hj : ∀ i, (i, j) ∈ A) (hj' : ∀ i, (i, j') ∉ A) :
    L ≤ Fintype.card (CrossingEdge A) := by
  have hr : rowsCrossing A = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hj i⟩, ⟨j', hj' i⟩⟩
  have h := card_rowsCrossing_add_card_colsCrossing_le A
  rw [hr, Finset.card_univ, Fintype.card_fin] at h
  omega

theorem two_mul_min_card_le_crossing_sq (A : Finset (Vertex L)) :
    2 * min A.card Aᶜ.card ≤ Fintype.card (CrossingEdge A) ^ 2 := by
  have hmA := min_le_left A.card Aᶜ.card
  have hmB := min_le_right A.card Aᶜ.card
  by_cases hA : (∀ i : Fin L, ∃ j, (i, j) ∉ A) ∧ (∀ j : Fin L, ∃ i, (i, j) ∉ A)
  · have h := four_mul_card_le_crossing_sq_of_noFullLine A hA.1 hA.2
    omega
  by_cases hB : (∀ i : Fin L, ∃ j, (i, j) ∈ A) ∧ (∀ j : Fin L, ∃ i, (i, j) ∈ A)
  · have h := four_mul_card_le_crossing_sq_of_noFullLine Aᶜ
      (fun i => by
        obtain ⟨j, hj⟩ := hB.1 i
        exact ⟨j, fun h => Finset.mem_compl.mp h hj⟩)
      (fun j => by
        obtain ⟨i, hi⟩ := hB.2 j
        exact ⟨i, fun h => Finset.mem_compl.mp h hi⟩)
    rw [card_crossingEdge_compl] at h
    omega
  have hL : L ≤ Fintype.card (CrossingEdge A) := by
    rw [not_and_or] at hA hB
    simp only [not_forall, not_exists, not_not] at hA hB
    rcases hA with ⟨i, hi⟩ | ⟨j, hj⟩ <;> rcases hB with ⟨i', hi'⟩ | ⟨j', hj'⟩
    · exact le_card_crossingEdge_of_full_rows A hi hi'
    · exact absurd (hi j') (hj' i)
    · exact absurd (hj i') (hi' j)
    · exact le_card_crossingEdge_of_full_cols A hj hj'
  have hsum : A.card + Aᶜ.card = L * L := by
    rw [Finset.card_add_card_compl]
    simp
  have hsq : L * L ≤ Fintype.card (CrossingEdge A) ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul hL hL
  omega

theorem two_mul_min_card_le_boundary_sq (A : Finset (Vertex L)) :
    (2 * min A.card Aᶜ.card : ℝ) ≤ boundary A ^ 2 := by
  rw [← card_crossingEdge]
  exact_mod_cast two_mul_min_card_le_crossing_sq A

theorem vonNeumannEntropy_le_half_log_boundary_sq {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A : Finset (Vertex L)) :
    vonNeumannEntropy Ω A ≤ (Real.log q / 2) * boundary A ^ 2 := by
  have hlog : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  have hiso := two_mul_min_card_le_boundary_sq A
  rcases le_total A.card Aᶜ.card with h | h
  · rw [min_eq_left h] at hiso
    have hv := vonNeumannEntropy_le_volume Ω hΩ A
    have hp := mul_le_mul_of_nonneg_right hiso hlog
    nlinarith
  · rw [min_eq_right h] at hiso
    have hv := vonNeumannEntropy_le_compl_volume Ω hΩ A
    have hp := mul_le_mul_of_nonneg_right hiso hlog
    nlinarith

theorem boundary_nonneg (A : Finset (Vertex L)) : 0 ≤ boundary A := by
  rw [← card_crossingEdge]
  positivity

theorem boundary_compl (A : Finset (Vertex L)) : boundary Aᶜ = boundary A := by
  rw [← card_crossingEdge, ← card_crossingEdge, card_crossingEdge_compl]

theorem card_crossingEdge_eq_zero_iff (A : Finset (Vertex L)) :
    Fintype.card (CrossingEdge A) = 0 ↔ boundary A = 0 := by
  rw [← card_crossingEdge, Nat.cast_eq_zero]

theorem min_card_eq_zero_of_boundary_eq_zero {A : Finset (Vertex L)}
    (hb : boundary A = 0) : min A.card Aᶜ.card = 0 := by
  have hc : Fintype.card (CrossingEdge A) = 0 :=
    (card_crossingEdge_eq_zero_iff A).mpr hb
  have hiso := two_mul_min_card_le_crossing_sq A
  rw [hc] at hiso
  omega

theorem eq_empty_or_eq_univ_of_boundary_eq_zero {A : Finset (Vertex L)}
    (hb : boundary A = 0) : A = ∅ ∨ A = Finset.univ := by
  have hmin := min_card_eq_zero_of_boundary_eq_zero hb
  rcases min_cases A.card Aᶜ.card with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h] at hmin
    exact Or.inl (Finset.card_eq_zero.mp hmin)
  · rw [h] at hmin
    have hc : Aᶜ = ∅ := Finset.card_eq_zero.mp hmin
    refine Or.inr ?_
    rw [← compl_compl A, hc, Finset.compl_empty]

theorem vonNeumannEntropy_eq_zero_of_boundary_eq_zero {q : ℕ} (Ω : State L q)
    (hΩ : ‖Ω‖ = 1) {A : Finset (Vertex L)} (hb : boundary A = 0) :
    vonNeumannEntropy Ω A = 0 := by
  rcases eq_empty_or_eq_univ_of_boundary_eq_zero hb with rfl | rfl
  · exact vonNeumannEntropy_empty Ω hΩ
  · exact vonNeumannEntropy_univ Ω hΩ

theorem vonNeumannEntropy_le_linear_boundary_of_boundary_le {q : ℕ} (Ω : State L q)
    (hΩ : ‖Ω‖ = 1) {A : Finset (Vertex L)} {B : ℝ} (hB : boundary A ≤ B) :
    vonNeumannEntropy Ω A ≤ (Real.log q / 2 * B) * boundary A := by
  have hb0 : 0 ≤ boundary A := boundary_nonneg A
  have hsq : boundary A ^ 2 ≤ B * boundary A := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hB hb0
  calc vonNeumannEntropy Ω A
      ≤ (Real.log q / 2) * boundary A ^ 2 :=
        vonNeumannEntropy_le_half_log_boundary_sq Ω hΩ A
    _ ≤ (Real.log q / 2) * (B * boundary A) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (Real.log q / 2 * B) * boundary A := by ring

@[simp] theorem boundary_empty : boundary (∅ : Finset (Vertex L)) = 0 :=
  Targets.HolographicEntropyCone.cut_empty (grid L)

@[simp] theorem boundary_univ : boundary (Finset.univ : Finset (Vertex L)) = 0 := by
  rw [← Finset.compl_empty, boundary_compl, boundary_empty]

theorem boundary_submodular (A B : Finset (Vertex L)) :
    boundary (A ∪ B) + boundary (A ∩ B) ≤ boundary A + boundary B :=
  Targets.HolographicEntropyCone.cut_submodular (grid L) A B

theorem boundary_union_le (A B : Finset (Vertex L)) :
    boundary (A ∪ B) ≤ boundary A + boundary B := by
  linarith [boundary_submodular A B, boundary_nonneg (A ∩ B)]

theorem boundary_inter_le (A B : Finset (Vertex L)) :
    boundary (A ∩ B) ≤ boundary A + boundary B := by
  linarith [boundary_submodular A B, boundary_nonneg (A ∪ B)]

theorem boundary_biUnion_le {ι : Type*} (s : Finset ι)
    (f : ι → Finset (Vertex L)) :
    boundary (s.biUnion f) ≤ ∑ i ∈ s, boundary (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [boundary_empty]
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    linarith [boundary_union_le (f a) (s.biUnion f), ih]

theorem vonNeumannEntropy_union_le_half_log_add_boundary_sq {q : ℕ} (Ω : State L q)
    (hΩ : ‖Ω‖ = 1) (A B : Finset (Vertex L)) :
    vonNeumannEntropy Ω (A ∪ B) ≤ (Real.log q / 2) * (boundary A + boundary B) ^ 2 := by
  have hsub : boundary (A ∪ B) ≤ boundary A + boundary B := boundary_union_le A B
  have h0 : 0 ≤ boundary (A ∪ B) := boundary_nonneg (A ∪ B)
  have hsq : boundary (A ∪ B) ^ 2 ≤ (boundary A + boundary B) ^ 2 :=
    sq_le_sq' (by linarith [boundary_nonneg A, boundary_nonneg B]) hsub
  exact (vonNeumannEntropy_le_half_log_boundary_sq Ω hΩ (A ∪ B)).trans
    (mul_le_mul_of_nonneg_left hsq (by positivity))

theorem vonNeumannEntropy_biUnion_le_half_log_sum_boundary_sq {q : ℕ} (Ω : State L q)
    (hΩ : ‖Ω‖ = 1) {ι : Type*} (s : Finset ι)
    (f : ι → Finset (Vertex L)) :
    vonNeumannEntropy Ω (s.biUnion f) ≤ (Real.log q / 2) * (∑ i ∈ s, boundary (f i)) ^ 2 := by
  have hsub : boundary (s.biUnion f) ≤ ∑ i ∈ s, boundary (f i) := boundary_biUnion_le s f
  have h0 : 0 ≤ boundary (s.biUnion f) := boundary_nonneg (s.biUnion f)
  have hsq : boundary (s.biUnion f) ^ 2 ≤ (∑ i ∈ s, boundary (f i)) ^ 2 :=
    sq_le_sq' (by linarith) hsub
  exact (vonNeumannEntropy_le_half_log_boundary_sq Ω hΩ (s.biUnion f)).trans
    (mul_le_mul_of_nonneg_left hsq (by positivity))

theorem boundary_sdiff_add_boundary_sdiff_le (A B : Finset (Vertex L)) :
    boundary (A \ B) + boundary (B \ A) ≤ boundary A + boundary B := by
  have hsub := boundary_submodular A (Bᶜ)
  have hsdiff1 : A ∩ Bᶜ = A \ B := (Finset.sdiff_eq_inter_compl A B).symm
  have hsdiff2 : (A ∪ Bᶜ)ᶜ = B \ A := by
    ext v
    simp [and_comm]
  have hcompl1 : boundary (A ∪ Bᶜ) = boundary (B \ A) := by
    rw [← boundary_compl (A ∪ Bᶜ), hsdiff2]
  have hcompl2 : boundary (Bᶜ) = boundary B := boundary_compl B
  rw [hsdiff1, hcompl1, hcompl2] at hsub
  linarith

theorem boundary_sdiff_le (A B : Finset (Vertex L)) :
    boundary (A \ B) ≤ boundary A + boundary B := by
  linarith [boundary_sdiff_add_boundary_sdiff_le A B, boundary_nonneg (B \ A)]

theorem boundary_symmDiff_le (A B : Finset (Vertex L)) :
    boundary (symmDiff A B) ≤ boundary A + boundary B := by
  have hdef : symmDiff A B = (A \ B) ∪ (B \ A) := rfl
  rw [hdef]
  linarith [boundary_union_le (A \ B) (B \ A), boundary_sdiff_add_boundary_sdiff_le A B]

theorem boundary_le_add_boundary_symmDiff (A B : Finset (Vertex L)) :
    boundary A ≤ boundary B + boundary (symmDiff A B) := by
  have hid : symmDiff B (symmDiff A B) = A := by
    ext v
    simp only [Finset.mem_symmDiff]
    tauto
  have h := boundary_symmDiff_le B (symmDiff A B)
  rwa [hid] at h

theorem abs_boundary_sub_boundary_le_boundary_symmDiff (A B : Finset (Vertex L)) :
    |boundary A - boundary B| ≤ boundary (symmDiff A B) := by
  have h1 := boundary_le_add_boundary_symmDiff A B
  have h2 := boundary_le_add_boundary_symmDiff B A
  have hcomm : symmDiff B A = symmDiff A B := by
    ext v
    simp only [Finset.mem_symmDiff]
    tauto
  rw [hcomm] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

theorem vonNeumannEntropy_inter_le_half_log_add_boundary_sq {q : ℕ} (Ω : State L q)
    (hΩ : ‖Ω‖ = 1) (A B : Finset (Vertex L)) :
    vonNeumannEntropy Ω (A ∩ B) ≤ (Real.log q / 2) * (boundary A + boundary B) ^ 2 := by
  have hsub : boundary (A ∩ B) ≤ boundary A + boundary B := boundary_inter_le A B
  have hsq : boundary (A ∩ B) ^ 2 ≤ (boundary A + boundary B) ^ 2 :=
    sq_le_sq' (by linarith [boundary_nonneg A, boundary_nonneg B, boundary_nonneg (A ∩ B)]) hsub
  exact (vonNeumannEntropy_le_half_log_boundary_sq Ω hΩ (A ∩ B)).trans
    (mul_le_mul_of_nonneg_left hsq (by positivity))

theorem vonNeumannEntropy_sdiff_le_half_log_add_boundary_sq {q : ℕ} (Ω : State L q)
    (hΩ : ‖Ω‖ = 1) (A B : Finset (Vertex L)) :
    vonNeumannEntropy Ω (A \ B) ≤ (Real.log q / 2) * (boundary A + boundary B) ^ 2 := by
  have hsub : boundary (A \ B) ≤ boundary A + boundary B := boundary_sdiff_le A B
  have hsq : boundary (A \ B) ^ 2 ≤ (boundary A + boundary B) ^ 2 :=
    sq_le_sq' (by linarith [boundary_nonneg A, boundary_nonneg B, boundary_nonneg (A \ B)]) hsub
  exact (vonNeumannEntropy_le_half_log_boundary_sq Ω hΩ (A \ B)).trans
    (mul_le_mul_of_nonneg_left hsq (by positivity))

theorem vonNeumannEntropy_symmDiff_le_half_log_add_boundary_sq {q : ℕ} (Ω : State L q)
    (hΩ : ‖Ω‖ = 1) (A B : Finset (Vertex L)) :
    vonNeumannEntropy Ω (symmDiff A B) ≤ (Real.log q / 2) * (boundary A + boundary B) ^ 2 := by
  have hsub : boundary (symmDiff A B) ≤ boundary A + boundary B := boundary_symmDiff_le A B
  have hsq : boundary (symmDiff A B) ^ 2 ≤ (boundary A + boundary B) ^ 2 :=
    sq_le_sq'
      (by linarith [boundary_nonneg A, boundary_nonneg B, boundary_nonneg (symmDiff A B)]) hsub
  exact (vonNeumannEntropy_le_half_log_boundary_sq Ω hΩ (symmDiff A B)).trans
    (mul_le_mul_of_nonneg_left hsq (by positivity))

theorem symmDiff_compl_compl (A B : Finset (Vertex L)) :
    symmDiff Aᶜ Bᶜ = symmDiff A B := by
  ext v
  simp only [Finset.mem_symmDiff, Finset.mem_compl]
  tauto

theorem symmDiff_compl_left (A B : Finset (Vertex L)) :
    symmDiff Aᶜ B = (symmDiff A B)ᶜ := by
  ext v
  simp only [Finset.mem_symmDiff, Finset.mem_compl]
  tauto

theorem symmDiff_compl_right (A B : Finset (Vertex L)) :
    symmDiff A Bᶜ = (symmDiff A B)ᶜ := by
  ext v
  simp only [Finset.mem_symmDiff, Finset.mem_compl]
  tauto

theorem boundary_symmDiff_compl_compl (A B : Finset (Vertex L)) :
    boundary (symmDiff Aᶜ Bᶜ) = boundary (symmDiff A B) := by
  rw [symmDiff_compl_compl]

theorem boundary_symmDiff_compl_left (A B : Finset (Vertex L)) :
    boundary (symmDiff Aᶜ B) = boundary (symmDiff A B) := by
  rw [symmDiff_compl_left, boundary_compl]

theorem boundary_symmDiff_compl_right (A B : Finset (Vertex L)) :
    boundary (symmDiff A Bᶜ) = boundary (symmDiff A B) := by
  rw [symmDiff_compl_right, boundary_compl]

@[simp] theorem boundary_symmDiff_self (A : Finset (Vertex L)) :
    boundary (symmDiff A A) = 0 := by
  simp [boundary_empty]

theorem boundary_symmDiff_comm (A B : Finset (Vertex L)) :
    boundary (symmDiff A B) = boundary (symmDiff B A) := by
  rw [symmDiff_comm]

theorem boundary_symmDiff_triangle (A B C : Finset (Vertex L)) :
    boundary (symmDiff A C) ≤ boundary (symmDiff A B) + boundary (symmDiff B C) := by
  have hid : symmDiff (symmDiff A B) (symmDiff B C) = symmDiff A C := by
    ext v
    simp only [Finset.mem_symmDiff]
    tauto
  have h := boundary_symmDiff_le (symmDiff A B) (symmDiff B C)
  rwa [hid] at h

theorem eq_or_eq_compl_of_boundary_symmDiff_eq_zero {A B : Finset (Vertex L)}
    (hb : boundary (symmDiff A B) = 0) : A = B ∨ A = Bᶜ := by
  rcases eq_empty_or_eq_univ_of_boundary_eq_zero hb with h0 | huniv
  · left
    ext v
    have hv : v ∉ symmDiff A B := by simp [h0]
    simp only [Finset.mem_symmDiff] at hv
    tauto
  · right
    ext v
    have hv : v ∈ symmDiff A B := by simp [huniv]
    simp only [Finset.mem_symmDiff, Finset.mem_compl] at hv ⊢
    tauto

theorem vonNeumannEntropy_eq_of_boundary_symmDiff_eq_zero {q : ℕ} (Ω : State L q)
    (hΩ : ‖Ω‖ = 1) {A B : Finset (Vertex L)}
    (hb : boundary (symmDiff A B) = 0) :
    vonNeumannEntropy Ω A = vonNeumannEntropy Ω B := by
  rcases eq_or_eq_compl_of_boundary_symmDiff_eq_zero hb with rfl | rfl
  · rfl
  · exact vonNeumannEntropy_compl Ω hΩ B

theorem vonNeumannEntropy_le_half_log_add_boundary_symmDiff_sq {q : ℕ} (Ω : State L q)
    (hΩ : ‖Ω‖ = 1) (A B : Finset (Vertex L)) :
    vonNeumannEntropy Ω A ≤
      (Real.log q / 2) * (boundary B + boundary (symmDiff A B)) ^ 2 := by
  have hsub : boundary A ≤ boundary B + boundary (symmDiff A B) :=
    boundary_le_add_boundary_symmDiff A B
  have hsq : boundary A ^ 2 ≤ (boundary B + boundary (symmDiff A B)) ^ 2 :=
    sq_le_sq'
      (by linarith [boundary_nonneg A, boundary_nonneg B, boundary_nonneg (symmDiff A B)]) hsub
  exact (vonNeumannEntropy_le_half_log_boundary_sq Ω hΩ A).trans
    (mul_le_mul_of_nonneg_left hsq (by positivity))

@[simp] theorem symmDiff_symmDiff_cancel_left (A B : Finset (Vertex L)) :
    symmDiff A (symmDiff A B) = B :=
  _root_.symmDiff_symmDiff_cancel_left A B

@[simp] theorem symmDiff_symmDiff_cancel_right (A B : Finset (Vertex L)) :
    symmDiff (symmDiff A B) B = A := by
  ext v
  simp only [Finset.mem_symmDiff]
  tauto

theorem symmDiff_assoc (A B C : Finset (Vertex L)) :
    symmDiff (symmDiff A B) C = symmDiff A (symmDiff B C) :=
  _root_.symmDiff_assoc A B C

@[simp] theorem symmDiff_symmDiff_right (A B C : Finset (Vertex L)) :
    symmDiff (symmDiff A C) (symmDiff B C) = symmDiff A B := by
  ext v
  simp only [Finset.mem_symmDiff]
  tauto

@[simp] theorem symmDiff_symmDiff_left (A B C : Finset (Vertex L)) :
    symmDiff (symmDiff C A) (symmDiff C B) = symmDiff A B := by
  ext v
  simp only [Finset.mem_symmDiff]
  tauto

@[simp] theorem boundary_symmDiff_symmDiff_right (A B C : Finset (Vertex L)) :
    boundary (symmDiff (symmDiff A C) (symmDiff B C)) = boundary (symmDiff A B) := by
  rw [symmDiff_symmDiff_right]

@[simp] theorem boundary_symmDiff_symmDiff_left (A B C : Finset (Vertex L)) :
    boundary (symmDiff (symmDiff C A) (symmDiff C B)) = boundary (symmDiff A B) := by
  rw [symmDiff_symmDiff_left]

theorem abs_boundary_symmDiff_sub_boundary_symmDiff_le (A B C : Finset (Vertex L)) :
    |boundary (symmDiff A C) - boundary (symmDiff B C)| ≤ boundary (symmDiff A B) := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · linarith [boundary_symmDiff_triangle A B C]
  · linarith [boundary_symmDiff_triangle B A C, boundary_symmDiff_comm A B]

theorem abs_boundary_symmDiff_sub_boundary_symmDiff_le_add (A B C D : Finset (Vertex L)) :
    |boundary (symmDiff A B) - boundary (symmDiff C D)| ≤
      boundary (symmDiff A C) + boundary (symmDiff B D) := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · linarith [boundary_symmDiff_triangle A C B, boundary_symmDiff_triangle C D B,
      boundary_symmDiff_comm B D]
  · linarith [boundary_symmDiff_triangle C A D, boundary_symmDiff_triangle A B D,
      boundary_symmDiff_comm A C]

theorem boundary_eq_of_boundary_symmDiff_eq_zero {A B : Finset (Vertex L)}
    (hb : boundary (symmDiff A B) = 0) : boundary A = boundary B := by
  have habs := abs_boundary_sub_boundary_le_boundary_symmDiff A B
  rw [hb] at habs
  exact sub_eq_zero.mp (abs_nonpos_iff.mp habs)

theorem vonNeumannEntropy_le_linear_boundary_of_boundary_symmDiff_le {q : ℕ} (Ω : State L q)
    (hΩ : ‖Ω‖ = 1) {A B : Finset (Vertex L)} {b c : ℝ}
    (hB : boundary B ≤ b) (hd : boundary (symmDiff A B) ≤ c) :
    vonNeumannEntropy Ω A ≤ ((Real.log q / 2) * (b + c)) * boundary A := by
  apply vonNeumannEntropy_le_linear_boundary_of_boundary_le Ω hΩ
  linarith [boundary_le_add_boundary_symmDiff A B]

theorem vonNeumannEntropy_le_linear_boundary_of_boundary_symmDiff_eq_zero {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) {A B : Finset (Vertex L)} {b : ℝ}
    (hB : boundary B ≤ b) (hd : boundary (symmDiff A B) = 0) :
    vonNeumannEntropy Ω A ≤ ((Real.log q / 2) * b) * boundary A := by
  simpa using vonNeumannEntropy_le_linear_boundary_of_boundary_symmDiff_le Ω hΩ hB (le_of_eq hd)

def mutualInformation {q : ℕ} (Ω : State L q) (A B : Finset (Vertex L)) : ℝ :=
  vonNeumannEntropy Ω A + vonNeumannEntropy Ω B - vonNeumannEntropy Ω (A ∪ B)

theorem mutualInformation_comm {q : ℕ} (Ω : State L q) (A B : Finset (Vertex L)) :
    mutualInformation Ω A B = mutualInformation Ω B A := by
  unfold mutualInformation
  rw [Finset.union_comm, add_comm]

@[simp] theorem mutualInformation_empty_left {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A : Finset (Vertex L)) :
    mutualInformation Ω ∅ A = 0 := by
  unfold mutualInformation
  simp [vonNeumannEntropy_empty Ω hΩ]

@[simp] theorem mutualInformation_empty_right {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A : Finset (Vertex L)) :
    mutualInformation Ω A ∅ = 0 := by
  rw [mutualInformation_comm, mutualInformation_empty_left Ω hΩ]

@[simp] theorem mutualInformation_self {q : ℕ} (Ω : State L q)
    (A : Finset (Vertex L)) :
    mutualInformation Ω A A = vonNeumannEntropy Ω A := by
  unfold mutualInformation
  rw [Finset.union_idempotent]
  ring

@[simp] theorem mutualInformation_compl_right {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A : Finset (Vertex L)) :
    mutualInformation Ω A Aᶜ = 2 * vonNeumannEntropy Ω A := by
  unfold mutualInformation
  rw [Finset.union_compl, vonNeumannEntropy_univ Ω hΩ, vonNeumannEntropy_compl Ω hΩ A]
  ring

@[simp] theorem mutualInformation_compl_left {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A : Finset (Vertex L)) :
    mutualInformation Ω Aᶜ A = 2 * vonNeumannEntropy Ω A := by
  rw [mutualInformation_comm, mutualInformation_compl_right Ω hΩ]

theorem mutualInformation_subset_right {q : ℕ} (Ω : State L q)
    {A B : Finset (Vertex L)} (hAB : A ⊆ B) :
    mutualInformation Ω A B = vonNeumannEntropy Ω A := by
  unfold mutualInformation
  rw [Finset.union_eq_right.mpr hAB]
  ring

theorem mutualInformation_subset_left {q : ℕ} (Ω : State L q)
    {A B : Finset (Vertex L)} (hBA : B ⊆ A) :
    mutualInformation Ω A B = vonNeumannEntropy Ω B := by
  rw [mutualInformation_comm, mutualInformation_subset_right Ω hBA]

theorem mutualInformation_le_add_vonNeumannEntropy {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A B : Finset (Vertex L)) :
    mutualInformation Ω A B ≤ vonNeumannEntropy Ω A + vonNeumannEntropy Ω B := by
  unfold mutualInformation
  linarith [vonNeumannEntropy_nonneg Ω hΩ (A ∪ B)]

theorem mutualInformation_le_half_log_add_boundary_sq {q : ℕ} (Ω : State L q)
    (hΩ : ‖Ω‖ = 1) (A B : Finset (Vertex L)) :
    mutualInformation Ω A B ≤
      (Real.log q / 2) * (boundary A ^ 2 + boundary B ^ 2) := by
  linarith [mutualInformation_le_add_vonNeumannEntropy Ω hΩ A B,
    vonNeumannEntropy_le_half_log_boundary_sq Ω hΩ A,
    vonNeumannEntropy_le_half_log_boundary_sq Ω hΩ B]

theorem mutualInformation_eq_of_boundary_symmDiff_eq_zero [NeZero L] {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) {A B : Finset (Vertex L)}
    (hb : boundary (symmDiff A B) = 0) :
    mutualInformation Ω A B = vonNeumannEntropy Ω A ∨
      mutualInformation Ω A B = 2 * vonNeumannEntropy Ω A := by
  rcases eq_or_eq_compl_of_boundary_symmDiff_eq_zero hb with rfl | rfl
  · exact Or.inl (mutualInformation_self Ω A)
  · rw [mutualInformation_compl_left Ω hΩ, vonNeumannEntropy_compl Ω hΩ]
    exact Or.inr rfl

theorem mutualInformation_le_linear_boundary_of_boundary_le {q : ℕ} (Ω : State L q)
    (hΩ : ‖Ω‖ = 1) {A B : Finset (Vertex L)} {bA bB : ℝ}
    (hA : boundary A ≤ bA) (hB : boundary B ≤ bB) :
    mutualInformation Ω A B ≤
      (Real.log q / 2 * bA) * boundary A + (Real.log q / 2 * bB) * boundary B := by
  linarith [mutualInformation_le_add_vonNeumannEntropy Ω hΩ A B,
    vonNeumannEntropy_le_linear_boundary_of_boundary_le Ω hΩ hA,
    vonNeumannEntropy_le_linear_boundary_of_boundary_le Ω hΩ hB]

def conditionalEntropy {q : ℕ} (Ω : State L q) (A B : Finset (Vertex L)) : ℝ :=
  vonNeumannEntropy Ω (A ∪ B) - vonNeumannEntropy Ω B

@[simp] theorem conditionalEntropy_add_mutualInformation {q : ℕ} (Ω : State L q)
    (A B : Finset (Vertex L)) :
    conditionalEntropy Ω A B + mutualInformation Ω A B = vonNeumannEntropy Ω A := by
  unfold conditionalEntropy mutualInformation
  ring

theorem mutualInformation_eq_vonNeumannEntropy_sub_conditionalEntropy {q : ℕ} (Ω : State L q)
    (A B : Finset (Vertex L)) :
    mutualInformation Ω A B = vonNeumannEntropy Ω A - conditionalEntropy Ω A B := by
  unfold conditionalEntropy mutualInformation
  ring

@[simp] theorem conditionalEntropy_empty_left {q : ℕ} (Ω : State L q)
    (B : Finset (Vertex L)) :
    conditionalEntropy Ω ∅ B = 0 := by
  unfold conditionalEntropy
  simp

@[simp] theorem conditionalEntropy_empty_right {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A : Finset (Vertex L)) :
    conditionalEntropy Ω A ∅ = vonNeumannEntropy Ω A := by
  unfold conditionalEntropy
  simp [vonNeumannEntropy_empty Ω hΩ]

@[simp] theorem conditionalEntropy_self {q : ℕ} (Ω : State L q)
    (A : Finset (Vertex L)) :
    conditionalEntropy Ω A A = 0 := by
  unfold conditionalEntropy
  rw [Finset.union_idempotent, sub_self]

theorem conditionalEntropy_subset {q : ℕ} (Ω : State L q)
    {A B : Finset (Vertex L)} (hAB : A ⊆ B) :
    conditionalEntropy Ω A B = 0 := by
  unfold conditionalEntropy
  rw [Finset.union_eq_right.mpr hAB, sub_self]

@[simp] theorem conditionalEntropy_compl_right {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A : Finset (Vertex L)) :
    conditionalEntropy Ω A Aᶜ = -vonNeumannEntropy Ω A := by
  unfold conditionalEntropy
  rw [Finset.union_compl, vonNeumannEntropy_univ Ω hΩ, vonNeumannEntropy_compl Ω hΩ A, zero_sub]

@[simp] theorem conditionalEntropy_compl_left {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A : Finset (Vertex L)) :
    conditionalEntropy Ω Aᶜ A = -vonNeumannEntropy Ω A := by
  unfold conditionalEntropy
  rw [Finset.union_comm, Finset.union_compl, vonNeumannEntropy_univ Ω hΩ, zero_sub]

theorem conditionalEntropy_chain_rule {q : ℕ} (Ω : State L q)
    (A B C : Finset (Vertex L)) :
    conditionalEntropy Ω (A ∪ B) C =
      conditionalEntropy Ω A (B ∪ C) + conditionalEntropy Ω B C := by
  unfold conditionalEntropy
  rw [Finset.union_assoc]
  ring

theorem mutualInformation_chain_rule {q : ℕ} (Ω : State L q)
    (A B C : Finset (Vertex L)) :
    mutualInformation Ω A (B ∪ C) - mutualInformation Ω A C =
      conditionalEntropy Ω A C - conditionalEntropy Ω A (B ∪ C) := by
  rw [mutualInformation_eq_vonNeumannEntropy_sub_conditionalEntropy,
    mutualInformation_eq_vonNeumannEntropy_sub_conditionalEntropy]
  ring

theorem conditionalEntropy_le_vonNeumannEntropy_union {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A B : Finset (Vertex L)) :
    conditionalEntropy Ω A B ≤ vonNeumannEntropy Ω (A ∪ B) := by
  unfold conditionalEntropy
  linarith [vonNeumannEntropy_nonneg Ω hΩ B]

theorem neg_conditionalEntropy_le_vonNeumannEntropy {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A B : Finset (Vertex L)) :
    -conditionalEntropy Ω A B ≤ vonNeumannEntropy Ω B := by
  unfold conditionalEntropy
  linarith [vonNeumannEntropy_nonneg Ω hΩ (A ∪ B)]

theorem conditionalEntropy_le_half_log_add_boundary_sq {q : ℕ} (Ω : State L q)
    (hΩ : ‖Ω‖ = 1) (A B : Finset (Vertex L)) :
    conditionalEntropy Ω A B ≤
      (Real.log q / 2) * (boundary A + boundary B) ^ 2 :=
  (conditionalEntropy_le_vonNeumannEntropy_union Ω hΩ A B).trans
    (vonNeumannEntropy_union_le_half_log_add_boundary_sq Ω hΩ A B)

theorem abs_conditionalEntropy_le_half_log_add_boundary_sq {q : ℕ} (Ω : State L q)
    (hΩ : ‖Ω‖ = 1) (A B : Finset (Vertex L)) :
    |conditionalEntropy Ω A B| ≤
      (Real.log q / 2) * (boundary A + boundary B) ^ 2 := by
  rw [abs_le]
  refine ⟨?_, conditionalEntropy_le_half_log_add_boundary_sq Ω hΩ A B⟩
  have hlog : 0 ≤ Real.log q / 2 := div_nonneg (Real.log_natCast_nonneg q) (by norm_num)
  have hbA : 0 ≤ boundary A := boundary_nonneg A
  have hbB : 0 ≤ boundary B := boundary_nonneg B
  have hsq : boundary B ^ 2 ≤ (boundary A + boundary B) ^ 2 := by nlinarith
  have h1 := (neg_conditionalEntropy_le_vonNeumannEntropy Ω hΩ A B).trans
    (vonNeumannEntropy_le_half_log_boundary_sq Ω hΩ B)
  have h2 : (Real.log q / 2) * boundary B ^ 2 ≤
      (Real.log q / 2) * (boundary A + boundary B) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq hlog
  linarith

noncomputable def conditionalMutualInformation {q : ℕ} (Ω : State L q)
    (A B C : Finset (Vertex L)) : ℝ :=
  conditionalEntropy Ω A C - conditionalEntropy Ω A (B ∪ C)

theorem conditionalMutualInformation_eq_vonNeumannEntropy {q : ℕ} (Ω : State L q)
    (A B C : Finset (Vertex L)) :
    conditionalMutualInformation Ω A B C =
      vonNeumannEntropy Ω (A ∪ C) + vonNeumannEntropy Ω (B ∪ C) -
        vonNeumannEntropy Ω (A ∪ B ∪ C) - vonNeumannEntropy Ω C := by
  unfold conditionalMutualInformation conditionalEntropy
  rw [Finset.union_assoc]
  ring

theorem conditionalMutualInformation_comm {q : ℕ} (Ω : State L q)
    (A B C : Finset (Vertex L)) :
    conditionalMutualInformation Ω A B C = conditionalMutualInformation Ω B A C := by
  rw [conditionalMutualInformation_eq_vonNeumannEntropy,
    conditionalMutualInformation_eq_vonNeumannEntropy,
    Finset.union_comm A B]
  ring

theorem conditionalMutualInformation_eq_mutualInformation_sub {q : ℕ} (Ω : State L q)
    (A B C : Finset (Vertex L)) :
    conditionalMutualInformation Ω A B C =
      mutualInformation Ω A (B ∪ C) - mutualInformation Ω A C := by
  rw [mutualInformation_chain_rule]
  rfl

theorem mutualInformation_union_right_eq_add_conditionalMutualInformation {q : ℕ} (Ω : State L q)
    (A B C : Finset (Vertex L)) :
    mutualInformation Ω A (B ∪ C) =
      mutualInformation Ω A C + conditionalMutualInformation Ω A B C := by
  rw [conditionalMutualInformation_eq_mutualInformation_sub]
  ring

@[simp] theorem conditionalMutualInformation_empty_left {q : ℕ} (Ω : State L q)
    (B C : Finset (Vertex L)) :
    conditionalMutualInformation Ω ∅ B C = 0 := by
  unfold conditionalMutualInformation
  simp

@[simp] theorem conditionalMutualInformation_empty_right {q : ℕ} (Ω : State L q)
    (A C : Finset (Vertex L)) :
    conditionalMutualInformation Ω A ∅ C = 0 := by
  rw [conditionalMutualInformation_comm, conditionalMutualInformation_empty_left]

@[simp] theorem conditionalMutualInformation_empty_cond {q : ℕ} (Ω : State L q)
    (hΩ : ‖Ω‖ = 1) (A B : Finset (Vertex L)) :
    conditionalMutualInformation Ω A B ∅ = mutualInformation Ω A B := by
  rw [conditionalMutualInformation_eq_mutualInformation_sub,
    Finset.union_empty, mutualInformation_empty_right Ω hΩ A, sub_zero]

theorem conditionalMutualInformation_subset_left {q : ℕ} (Ω : State L q)
    {A B C : Finset (Vertex L)} (hAC : A ⊆ C) :
    conditionalMutualInformation Ω A B C = 0 := by
  unfold conditionalMutualInformation
  rw [conditionalEntropy_subset Ω hAC,
    conditionalEntropy_subset Ω (hAC.trans Finset.subset_union_right), sub_self]

theorem conditionalMutualInformation_subset_right {q : ℕ} (Ω : State L q)
    {A B C : Finset (Vertex L)} (hBC : B ⊆ C) :
    conditionalMutualInformation Ω A B C = 0 := by
  rw [conditionalMutualInformation_comm]
  exact conditionalMutualInformation_subset_left Ω hBC

@[simp] theorem conditionalMutualInformation_self {q : ℕ} (Ω : State L q)
    (A C : Finset (Vertex L)) :
    conditionalMutualInformation Ω A A C = conditionalEntropy Ω A C := by
  unfold conditionalMutualInformation
  rw [conditionalEntropy_subset Ω (Finset.subset_union_left : A ⊆ A ∪ C), sub_zero]

noncomputable def tripartiteInformation {q : ℕ} (Ω : State L q)
    (A B C : Finset (Vertex L)) : ℝ :=
  mutualInformation Ω A B + mutualInformation Ω A C - mutualInformation Ω A (B ∪ C)

theorem tripartiteInformation_eq_mutualInformation_sub_conditionalMutualInformation
    {q : ℕ} (Ω : State L q) (A B C : Finset (Vertex L)) :
    tripartiteInformation Ω A B C =
      mutualInformation Ω A B - conditionalMutualInformation Ω A B C := by
  unfold tripartiteInformation
  rw [conditionalMutualInformation_eq_mutualInformation_sub]
  ring

theorem tripartiteInformation_eq_vonNeumannEntropy {q : ℕ} (Ω : State L q)
    (A B C : Finset (Vertex L)) :
    tripartiteInformation Ω A B C =
      vonNeumannEntropy Ω A + vonNeumannEntropy Ω B + vonNeumannEntropy Ω C -
        vonNeumannEntropy Ω (A ∪ B) - vonNeumannEntropy Ω (A ∪ C) -
        vonNeumannEntropy Ω (B ∪ C) + vonNeumannEntropy Ω (A ∪ B ∪ C) := by
  unfold tripartiteInformation mutualInformation
  rw [Finset.union_assoc]
  ring

theorem tripartiteInformation_comm_right {q : ℕ} (Ω : State L q)
    (A B C : Finset (Vertex L)) :
    tripartiteInformation Ω A B C = tripartiteInformation Ω A C B := by
  unfold tripartiteInformation
  rw [Finset.union_comm B C]
  ring

theorem tripartiteInformation_comm_left {q : ℕ} (Ω : State L q)
    (A B C : Finset (Vertex L)) :
    tripartiteInformation Ω A B C = tripartiteInformation Ω B A C := by
  rw [tripartiteInformation_eq_vonNeumannEntropy,
    tripartiteInformation_eq_vonNeumannEntropy,
    Finset.union_comm A B]
  ring

theorem tripartiteInformation_rotate {q : ℕ} (Ω : State L q)
    (A B C : Finset (Vertex L)) :
    tripartiteInformation Ω A B C = tripartiteInformation Ω B C A := by
  rw [tripartiteInformation_comm_left, tripartiteInformation_comm_right]

@[simp] theorem tripartiteInformation_empty_left {q : ℕ} (Ω : State L q)
    (hΩ : ‖Ω‖ = 1) (B C : Finset (Vertex L)) :
    tripartiteInformation Ω ∅ B C = 0 := by
  rw [tripartiteInformation_eq_mutualInformation_sub_conditionalMutualInformation,
    mutualInformation_empty_left Ω hΩ B, conditionalMutualInformation_empty_left, sub_self]

@[simp] theorem tripartiteInformation_empty_mid {q : ℕ} (Ω : State L q)
    (hΩ : ‖Ω‖ = 1) (A C : Finset (Vertex L)) :
    tripartiteInformation Ω A ∅ C = 0 := by
  rw [tripartiteInformation_comm_left, tripartiteInformation_empty_left Ω hΩ]

@[simp] theorem tripartiteInformation_empty_right {q : ℕ} (Ω : State L q)
    (hΩ : ‖Ω‖ = 1) (A B : Finset (Vertex L)) :
    tripartiteInformation Ω A B ∅ = 0 := by
  rw [tripartiteInformation_comm_right, tripartiteInformation_empty_mid Ω hΩ]

theorem tripartiteInformation_compl_union_eq_zero {q : ℕ} (Ω : State L q)
    (hΩ : ‖Ω‖ = 1) {A B : Finset (Vertex L)} (hAB : Disjoint A B) :
    tripartiteInformation Ω A B (A ∪ B)ᶜ = 0 := by
  have hAC : A ∪ (A ∪ B)ᶜ = Bᶜ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_compl]
    have hd : v ∈ A → v ∉ B := fun hv => Finset.disjoint_left.mp hAB hv
    tauto
  have hBC : B ∪ (A ∪ B)ᶜ = Aᶜ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_compl]
    have hd : v ∈ A → v ∉ B := fun hv => Finset.disjoint_left.mp hAB hv
    tauto
  rw [tripartiteInformation_eq_vonNeumannEntropy, hAC, hBC,
    Finset.union_compl, vonNeumannEntropy_univ Ω hΩ,
    vonNeumannEntropy_compl Ω hΩ (A ∪ B),
    vonNeumannEntropy_compl Ω hΩ B,
    vonNeumannEntropy_compl Ω hΩ A]
  ring

theorem conditionalMutualInformation_compl_union_eq_mutualInformation {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) {A B : Finset (Vertex L)} (hAB : Disjoint A B) :
    conditionalMutualInformation Ω A B (A ∪ B)ᶜ = mutualInformation Ω A B := by
  have h := tripartiteInformation_compl_union_eq_zero Ω hΩ hAB
  rw [tripartiteInformation_eq_mutualInformation_sub_conditionalMutualInformation] at h
  linarith

theorem abs_conditionalMutualInformation_le_half_log_boundary_sq {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B C : Finset (Vertex L)) :
    |conditionalMutualInformation Ω A B C| ≤
      (Real.log q / 2) *
        ((boundary A + boundary C) ^ 2 +
          (boundary A + boundary B + boundary C) ^ 2) := by
  unfold conditionalMutualInformation
  have hlog : 0 ≤ Real.log q / 2 := div_nonneg (Real.log_natCast_nonneg q) (by norm_num)
  have h1 := abs_conditionalEntropy_le_half_log_add_boundary_sq Ω hΩ A C
  have h2 := abs_conditionalEntropy_le_half_log_add_boundary_sq Ω hΩ A (B ∪ C)
  have hbA : 0 ≤ boundary A := boundary_nonneg A
  have hbBC : 0 ≤ boundary (B ∪ C) := boundary_nonneg (B ∪ C)
  have hbu : boundary (B ∪ C) ≤ boundary B + boundary C := boundary_union_le B C
  have hsq : (boundary A + boundary (B ∪ C)) ^ 2 ≤
      (boundary A + boundary B + boundary C) ^ 2 := by nlinarith
  have h3 : (Real.log q / 2) * (boundary A + boundary (B ∪ C)) ^ 2 ≤
      (Real.log q / 2) * (boundary A + boundary B + boundary C) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq hlog
  have htri := abs_sub (conditionalEntropy Ω A C) (conditionalEntropy Ω A (B ∪ C))
  linarith

theorem four_mul_card_le_boundary_sq_of_noFullLine (A : Finset (Vertex L))
    (hrow : ∀ i : Fin L, ∃ j, (i, j) ∉ A) (hcol : ∀ j : Fin L, ∃ i, (i, j) ∉ A) :
    (4 * A.card : ℝ) ≤ boundary A ^ 2 := by
  rw [← card_crossingEdge]
  exact_mod_cast four_mul_card_le_crossing_sq_of_noFullLine A hrow hcol

theorem vonNeumannEntropy_le_quarter_log_boundary_sq_of_noFullLine {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A : Finset (Vertex L))
    (hrow : ∀ i : Fin L, ∃ j, (i, j) ∉ A) (hcol : ∀ j : Fin L, ∃ i, (i, j) ∉ A) :
    vonNeumannEntropy Ω A ≤ (Real.log q / 4) * boundary A ^ 2 := by
  have hlog : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  have hiso := four_mul_card_le_boundary_sq_of_noFullLine A hrow hcol
  have hv := vonNeumannEntropy_le_volume Ω hΩ A
  have hp := mul_le_mul_of_nonneg_right hiso hlog
  nlinarith

theorem card_le_card_rowsCrossing_mul_colSupport_of_noFullRow (A : Finset (Vertex L))
    (S : Finset (Fin L)) (hrow : ∀ i : Fin L, ∃ j, (i, j) ∉ A)
    (hS : ∀ i j : Fin L, (i, j) ∈ A → j ∈ S) :
    A.card ≤ (rowsCrossing A).card * S.card := by
  have hsub : A ⊆ rowsCrossing A ×ˢ S := by
    rintro ⟨i, j⟩ hij
    rw [Finset.mem_product]
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hij⟩, hrow i⟩, hS i j hij⟩
  rw [← Finset.card_product]
  exact Finset.card_le_card hsub

theorem card_le_colSupport_mul_boundary_of_noFullRow (A : Finset (Vertex L))
    (S : Finset (Fin L)) (hrow : ∀ i : Fin L, ∃ j, (i, j) ∉ A)
    (hS : ∀ i j : Fin L, (i, j) ∈ A → j ∈ S) :
    (A.card : ℝ) ≤ (S.card : ℝ) * boundary A := by
  have h1 := card_le_card_rowsCrossing_mul_colSupport_of_noFullRow A S hrow hS
  have h2 : (rowsCrossing A).card ≤ Fintype.card (CrossingEdge A) := by
    have h := card_rowsCrossing_add_card_colsCrossing_le A
    omega
  have h3 : A.card ≤ S.card * Fintype.card (CrossingEdge A) := by
    calc A.card ≤ (rowsCrossing A).card * S.card := h1
      _ = S.card * (rowsCrossing A).card := Nat.mul_comm _ _
      _ ≤ S.card * Fintype.card (CrossingEdge A) := Nat.mul_le_mul_left S.card h2
  rw [← card_crossingEdge]
  exact_mod_cast h3

theorem vonNeumannEntropy_le_colSupport_mul_log_boundary_of_noFullRow {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A : Finset (Vertex L)) (S : Finset (Fin L))
    (hrow : ∀ i : Fin L, ∃ j, (i, j) ∉ A)
    (hS : ∀ i j : Fin L, (i, j) ∈ A → j ∈ S) :
    vonNeumannEntropy Ω A ≤ ((S.card : ℝ) * Real.log q) * boundary A := by
  have hlog : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  have hcard := card_le_colSupport_mul_boundary_of_noFullRow A S hrow hS
  have hv := vonNeumannEntropy_le_volume Ω hΩ A
  have hp := mul_le_mul_of_nonneg_right hcard hlog
  nlinarith

theorem card_le_rowSupport_mul_card_colsCrossing_of_noFullCol (A : Finset (Vertex L))
    (R : Finset (Fin L)) (hcol : ∀ j : Fin L, ∃ i, (i, j) ∉ A)
    (hR : ∀ i j : Fin L, (i, j) ∈ A → i ∈ R) :
    A.card ≤ R.card * (colsCrossing A).card := by
  have hsub : A ⊆ R ×ˢ colsCrossing A := by
    rintro ⟨i, j⟩ hij
    rw [Finset.mem_product]
    exact ⟨hR i j hij, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, hij⟩, hcol j⟩⟩
  rw [← Finset.card_product]
  exact Finset.card_le_card hsub

theorem card_le_rowSupport_mul_boundary_of_noFullCol (A : Finset (Vertex L))
    (R : Finset (Fin L)) (hcol : ∀ j : Fin L, ∃ i, (i, j) ∉ A)
    (hR : ∀ i j : Fin L, (i, j) ∈ A → i ∈ R) :
    (A.card : ℝ) ≤ (R.card : ℝ) * boundary A := by
  have h1 := card_le_rowSupport_mul_card_colsCrossing_of_noFullCol A R hcol hR
  have h2 : (colsCrossing A).card ≤ Fintype.card (CrossingEdge A) := by
    have h := card_rowsCrossing_add_card_colsCrossing_le A
    omega
  have h3 : A.card ≤ R.card * Fintype.card (CrossingEdge A) :=
    h1.trans (Nat.mul_le_mul_left R.card h2)
  rw [← card_crossingEdge]
  exact_mod_cast h3

theorem vonNeumannEntropy_le_rowSupport_mul_log_boundary_of_noFullCol {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A : Finset (Vertex L)) (R : Finset (Fin L))
    (hcol : ∀ j : Fin L, ∃ i, (i, j) ∉ A)
    (hR : ∀ i j : Fin L, (i, j) ∈ A → i ∈ R) :
    vonNeumannEntropy Ω A ≤ ((R.card : ℝ) * Real.log q) * boundary A := by
  have hlog : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  have hcard := card_le_rowSupport_mul_boundary_of_noFullCol A R hcol hR
  have hv := vonNeumannEntropy_le_volume Ω hΩ A
  have hp := mul_le_mul_of_nonneg_right hcard hlog
  nlinarith

theorem four_mul_card_compl_le_boundary_sq_of_everyLine (A : Finset (Vertex L))
    (hrow : ∀ i : Fin L, ∃ j, (i, j) ∈ A) (hcol : ∀ j : Fin L, ∃ i, (i, j) ∈ A) :
    (4 * Aᶜ.card : ℝ) ≤ boundary A ^ 2 := by
  have hrow' : ∀ i : Fin L, ∃ j, (i, j) ∉ Aᶜ := by
    intro i
    rcases hrow i with ⟨j, hj⟩
    exact ⟨j, by simpa using hj⟩
  have hcol' : ∀ j : Fin L, ∃ i, (i, j) ∉ Aᶜ := by
    intro j
    rcases hcol j with ⟨i, hi⟩
    exact ⟨i, by simpa using hi⟩
  rw [← boundary_compl A]
  exact four_mul_card_le_boundary_sq_of_noFullLine Aᶜ hrow' hcol'

theorem vonNeumannEntropy_le_quarter_log_boundary_sq_of_everyLine {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A : Finset (Vertex L))
    (hrow : ∀ i : Fin L, ∃ j, (i, j) ∈ A) (hcol : ∀ j : Fin L, ∃ i, (i, j) ∈ A) :
    vonNeumannEntropy Ω A ≤ (Real.log q / 4) * boundary A ^ 2 := by
  have hrow' : ∀ i : Fin L, ∃ j, (i, j) ∉ Aᶜ := by
    intro i
    rcases hrow i with ⟨j, hj⟩
    exact ⟨j, by simpa using hj⟩
  have hcol' : ∀ j : Fin L, ∃ i, (i, j) ∉ Aᶜ := by
    intro j
    rcases hcol j with ⟨i, hi⟩
    exact ⟨i, by simpa using hi⟩
  rw [← vonNeumannEntropy_compl Ω hΩ A, ← boundary_compl A]
  exact vonNeumannEntropy_le_quarter_log_boundary_sq_of_noFullLine Ω hΩ Aᶜ hrow' hcol'

theorem four_mul_min_card_le_boundary_sq_of_noFullLine_or_everyLine (A : Finset (Vertex L))
    (h : ((∀ i : Fin L, ∃ j, (i, j) ∉ A) ∧ (∀ j : Fin L, ∃ i, (i, j) ∉ A)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ A) ∧ (∀ j : Fin L, ∃ i, (i, j) ∈ A))) :
    (4 * min A.card Aᶜ.card : ℝ) ≤ boundary A ^ 2 := by
  rcases h with ⟨hrow, hcol⟩ | ⟨hrow, hcol⟩
  · have hm : ((min A.card Aᶜ.card : ℕ) : ℝ) ≤ A.card := Nat.cast_le.mpr (min_le_left A.card Aᶜ.card)
    linarith [four_mul_card_le_boundary_sq_of_noFullLine A hrow hcol]
  · have hm : ((min A.card Aᶜ.card : ℕ) : ℝ) ≤ Aᶜ.card :=
      Nat.cast_le.mpr (min_le_right A.card Aᶜ.card)
    linarith [four_mul_card_compl_le_boundary_sq_of_everyLine A hrow hcol]

theorem vonNeumannEntropy_le_quarter_log_boundary_sq_of_noFullLine_or_everyLine {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A : Finset (Vertex L))
    (h : ((∀ i : Fin L, ∃ j, (i, j) ∉ A) ∧ (∀ j : Fin L, ∃ i, (i, j) ∉ A)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ A) ∧ (∀ j : Fin L, ∃ i, (i, j) ∈ A))) :
    vonNeumannEntropy Ω A ≤ (Real.log q / 4) * boundary A ^ 2 := by
  rcases h with ⟨hrow, hcol⟩ | ⟨hrow, hcol⟩
  · exact vonNeumannEntropy_le_quarter_log_boundary_sq_of_noFullLine Ω hΩ A hrow hcol
  · exact vonNeumannEntropy_le_quarter_log_boundary_sq_of_everyLine Ω hΩ A hrow hcol

theorem mutualInformation_le_quarter_log_add_boundary_sq_of_noFullLine {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B : Finset (Vertex L))
    (hArow : ∀ i : Fin L, ∃ j, (i, j) ∉ A) (hAcol : ∀ j : Fin L, ∃ i, (i, j) ∉ A)
    (hBrow : ∀ i : Fin L, ∃ j, (i, j) ∉ B) (hBcol : ∀ j : Fin L, ∃ i, (i, j) ∉ B) :
    mutualInformation Ω A B ≤
      (Real.log q / 4) * (boundary A ^ 2 + boundary B ^ 2) := by
  linarith [mutualInformation_le_add_vonNeumannEntropy Ω hΩ A B,
    vonNeumannEntropy_le_quarter_log_boundary_sq_of_noFullLine Ω hΩ A hArow hAcol,
    vonNeumannEntropy_le_quarter_log_boundary_sq_of_noFullLine Ω hΩ B hBrow hBcol]

theorem mutualInformation_compl_right_le_half_log_boundary_sq_of_noFullLine {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A : Finset (Vertex L))
    (hrow : ∀ i : Fin L, ∃ j, (i, j) ∉ A) (hcol : ∀ j : Fin L, ∃ i, (i, j) ∉ A) :
    mutualInformation Ω A Aᶜ ≤ (Real.log q / 2) * boundary A ^ 2 := by
  rw [mutualInformation_compl_right Ω hΩ A]
  linarith [vonNeumannEntropy_le_quarter_log_boundary_sq_of_noFullLine Ω hΩ A hrow hcol]

theorem mutualInformation_compl_right_le_two_colSupport_mul_log_boundary_of_noFullRow {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A : Finset (Vertex L)) (S : Finset (Fin L))
    (hrow : ∀ i : Fin L, ∃ j, (i, j) ∉ A)
    (hS : ∀ i j : Fin L, (i, j) ∈ A → j ∈ S) :
    mutualInformation Ω A Aᶜ ≤ (2 * (S.card : ℝ) * Real.log q) * boundary A := by
  rw [mutualInformation_compl_right Ω hΩ A]
  linarith [vonNeumannEntropy_le_colSupport_mul_log_boundary_of_noFullRow Ω hΩ A S hrow hS]

theorem mutualInformation_compl_right_le_two_rowSupport_mul_log_boundary_of_noFullCol {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A : Finset (Vertex L)) (R : Finset (Fin L))
    (hcol : ∀ j : Fin L, ∃ i, (i, j) ∉ A)
    (hR : ∀ i j : Fin L, (i, j) ∈ A → i ∈ R) :
    mutualInformation Ω A Aᶜ ≤ (2 * (R.card : ℝ) * Real.log q) * boundary A := by
  rw [mutualInformation_compl_right Ω hΩ A]
  linarith [vonNeumannEntropy_le_rowSupport_mul_log_boundary_of_noFullCol Ω hΩ A R hcol hR]

theorem mutualInformation_le_quarter_log_add_boundary_sq_of_everyLine {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B : Finset (Vertex L))
    (hArow : ∀ i : Fin L, ∃ j, (i, j) ∈ A) (hAcol : ∀ j : Fin L, ∃ i, (i, j) ∈ A)
    (hBrow : ∀ i : Fin L, ∃ j, (i, j) ∈ B) (hBcol : ∀ j : Fin L, ∃ i, (i, j) ∈ B) :
    mutualInformation Ω A B ≤
      (Real.log q / 4) * (boundary A ^ 2 + boundary B ^ 2) := by
  linarith [mutualInformation_le_add_vonNeumannEntropy Ω hΩ A B,
    vonNeumannEntropy_le_quarter_log_boundary_sq_of_everyLine Ω hΩ A hArow hAcol,
    vonNeumannEntropy_le_quarter_log_boundary_sq_of_everyLine Ω hΩ B hBrow hBcol]

theorem mutualInformation_le_quarter_log_add_boundary_sq_of_noFullLine_or_everyLine {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B : Finset (Vertex L))
    (hA : ((∀ i : Fin L, ∃ j, (i, j) ∉ A) ∧ (∀ j : Fin L, ∃ i, (i, j) ∉ A)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ A) ∧ (∀ j : Fin L, ∃ i, (i, j) ∈ A)))
    (hB : ((∀ i : Fin L, ∃ j, (i, j) ∉ B) ∧ (∀ j : Fin L, ∃ i, (i, j) ∉ B)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ B) ∧ (∀ j : Fin L, ∃ i, (i, j) ∈ B))) :
    mutualInformation Ω A B ≤
      (Real.log q / 4) * (boundary A ^ 2 + boundary B ^ 2) := by
  linarith [mutualInformation_le_add_vonNeumannEntropy Ω hΩ A B,
    vonNeumannEntropy_le_quarter_log_boundary_sq_of_noFullLine_or_everyLine Ω hΩ A hA,
    vonNeumannEntropy_le_quarter_log_boundary_sq_of_noFullLine_or_everyLine Ω hΩ B hB]

theorem mutualInformation_compl_right_le_half_log_boundary_sq_of_everyLine {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A : Finset (Vertex L))
    (hrow : ∀ i : Fin L, ∃ j, (i, j) ∈ A) (hcol : ∀ j : Fin L, ∃ i, (i, j) ∈ A) :
    mutualInformation Ω A Aᶜ ≤ (Real.log q / 2) * boundary A ^ 2 := by
  rw [mutualInformation_compl_right Ω hΩ A]
  linarith [vonNeumannEntropy_le_quarter_log_boundary_sq_of_everyLine Ω hΩ A hrow hcol]

theorem mutualInformation_compl_right_le_half_log_boundary_sq_of_noFullLine_or_everyLine {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A : Finset (Vertex L))
    (h : ((∀ i : Fin L, ∃ j, (i, j) ∉ A) ∧ (∀ j : Fin L, ∃ i, (i, j) ∉ A)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ A) ∧ (∀ j : Fin L, ∃ i, (i, j) ∈ A))) :
    mutualInformation Ω A Aᶜ ≤ (Real.log q / 2) * boundary A ^ 2 := by
  rw [mutualInformation_compl_right Ω hΩ A]
  linarith [vonNeumannEntropy_le_quarter_log_boundary_sq_of_noFullLine_or_everyLine Ω hΩ A h]

theorem card_compl_le_colSupport_mul_boundary_of_everyRow (A : Finset (Vertex L))
    (S : Finset (Fin L)) (hrow : ∀ i : Fin L, ∃ j, (i, j) ∈ A)
    (hS : ∀ i j : Fin L, (i, j) ∉ A → j ∈ S) :
    (Aᶜ.card : ℝ) ≤ (S.card : ℝ) * boundary A := by
  have hrow' : ∀ i : Fin L, ∃ j, (i, j) ∉ Aᶜ := by
    intro i
    rcases hrow i with ⟨j, hj⟩
    exact ⟨j, by simpa using hj⟩
  have hS' : ∀ i j : Fin L, (i, j) ∈ Aᶜ → j ∈ S := by
    intro i j hij
    exact hS i j (by simpa using hij)
  rw [← boundary_compl A]
  exact card_le_colSupport_mul_boundary_of_noFullRow Aᶜ S hrow' hS'

theorem vonNeumannEntropy_le_colSupport_compl_mul_log_boundary_of_everyRow {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A : Finset (Vertex L)) (S : Finset (Fin L))
    (hrow : ∀ i : Fin L, ∃ j, (i, j) ∈ A)
    (hS : ∀ i j : Fin L, (i, j) ∉ A → j ∈ S) :
    vonNeumannEntropy Ω A ≤ ((S.card : ℝ) * Real.log q) * boundary A := by
  have hrow' : ∀ i : Fin L, ∃ j, (i, j) ∉ Aᶜ := by
    intro i
    rcases hrow i with ⟨j, hj⟩
    exact ⟨j, by simpa using hj⟩
  have hS' : ∀ i j : Fin L, (i, j) ∈ Aᶜ → j ∈ S := by
    intro i j hij
    exact hS i j (by simpa using hij)
  rw [← vonNeumannEntropy_compl Ω hΩ A, ← boundary_compl A]
  exact vonNeumannEntropy_le_colSupport_mul_log_boundary_of_noFullRow Ω hΩ Aᶜ S hrow' hS'

theorem card_compl_le_rowSupport_mul_boundary_of_everyCol (A : Finset (Vertex L))
    (R : Finset (Fin L)) (hcol : ∀ j : Fin L, ∃ i, (i, j) ∈ A)
    (hR : ∀ i j : Fin L, (i, j) ∉ A → i ∈ R) :
    (Aᶜ.card : ℝ) ≤ (R.card : ℝ) * boundary A := by
  have hcol' : ∀ j : Fin L, ∃ i, (i, j) ∉ Aᶜ := by
    intro j
    rcases hcol j with ⟨i, hi⟩
    exact ⟨i, by simpa using hi⟩
  have hR' : ∀ i j : Fin L, (i, j) ∈ Aᶜ → i ∈ R := by
    intro i j hij
    exact hR i j (by simpa using hij)
  rw [← boundary_compl A]
  exact card_le_rowSupport_mul_boundary_of_noFullCol Aᶜ R hcol' hR'

theorem vonNeumannEntropy_le_rowSupport_compl_mul_log_boundary_of_everyCol {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A : Finset (Vertex L)) (R : Finset (Fin L))
    (hcol : ∀ j : Fin L, ∃ i, (i, j) ∈ A)
    (hR : ∀ i j : Fin L, (i, j) ∉ A → i ∈ R) :
    vonNeumannEntropy Ω A ≤ ((R.card : ℝ) * Real.log q) * boundary A := by
  have hcol' : ∀ j : Fin L, ∃ i, (i, j) ∉ Aᶜ := by
    intro j
    rcases hcol j with ⟨i, hi⟩
    exact ⟨i, by simpa using hi⟩
  have hR' : ∀ i j : Fin L, (i, j) ∈ Aᶜ → i ∈ R := by
    intro i j hij
    exact hR i j (by simpa using hij)
  rw [← vonNeumannEntropy_compl Ω hΩ A, ← boundary_compl A]
  exact vonNeumannEntropy_le_rowSupport_mul_log_boundary_of_noFullCol Ω hΩ Aᶜ R hcol' hR'

theorem mutualInformation_compl_right_le_two_colSupport_compl_log_boundary_of_everyRow {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A : Finset (Vertex L)) (S : Finset (Fin L))
    (hrow : ∀ i : Fin L, ∃ j, (i, j) ∈ A)
    (hS : ∀ i j : Fin L, (i, j) ∉ A → j ∈ S) :
    mutualInformation Ω A Aᶜ ≤ (2 * (S.card : ℝ) * Real.log q) * boundary A := by
  rw [mutualInformation_compl_right Ω hΩ A]
  linarith [vonNeumannEntropy_le_colSupport_compl_mul_log_boundary_of_everyRow Ω hΩ A S hrow hS]

theorem mutualInformation_compl_right_le_two_rowSupport_compl_log_boundary_of_everyCol {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A : Finset (Vertex L)) (R : Finset (Fin L))
    (hcol : ∀ j : Fin L, ∃ i, (i, j) ∈ A)
    (hR : ∀ i j : Fin L, (i, j) ∉ A → i ∈ R) :
    mutualInformation Ω A Aᶜ ≤ (2 * (R.card : ℝ) * Real.log q) * boundary A := by
  rw [mutualInformation_compl_right Ω hΩ A]
  linarith [vonNeumannEntropy_le_rowSupport_compl_mul_log_boundary_of_everyCol Ω hΩ A R hcol hR]

theorem min_card_le_colSupport_mul_boundary_of_noFullRow_or_everyRow (A : Finset (Vertex L))
    (S : Finset (Fin L))
    (h : ((∀ i : Fin L, ∃ j, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → j ∈ S))) :
    (min A.card Aᶜ.card : ℝ) ≤ (S.card : ℝ) * boundary A := by
  rcases h with ⟨hrow, hS⟩ | ⟨hrow, hS⟩
  · have hle : (min A.card Aᶜ.card : ℝ) ≤ (A.card : ℝ) := by
      exact_mod_cast min_le_left A.card Aᶜ.card
    exact hle.trans (card_le_colSupport_mul_boundary_of_noFullRow A S hrow hS)
  · have hle : (min A.card Aᶜ.card : ℝ) ≤ (Aᶜ.card : ℝ) := by
      exact_mod_cast min_le_right A.card Aᶜ.card
    exact hle.trans (card_compl_le_colSupport_mul_boundary_of_everyRow A S hrow hS)

theorem vonNeumannEntropy_le_colSupport_mul_log_boundary_of_noFullRow_or_everyRow {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A : Finset (Vertex L)) (S : Finset (Fin L))
    (h : ((∀ i : Fin L, ∃ j, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → j ∈ S))) :
    vonNeumannEntropy Ω A ≤ ((S.card : ℝ) * Real.log q) * boundary A := by
  rcases h with ⟨hrow, hS⟩ | ⟨hrow, hS⟩
  · exact vonNeumannEntropy_le_colSupport_mul_log_boundary_of_noFullRow Ω hΩ A S hrow hS
  · exact vonNeumannEntropy_le_colSupport_compl_mul_log_boundary_of_everyRow Ω hΩ A S hrow hS

theorem mutualInformation_compl_right_le_two_colSupport_log_bdry_of_noFullRow_or_everyRow
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A : Finset (Vertex L)) (S : Finset (Fin L))
    (h : ((∀ i : Fin L, ∃ j, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → j ∈ S))) :
    mutualInformation Ω A Aᶜ ≤ (2 * (S.card : ℝ) * Real.log q) * boundary A := by
  rw [mutualInformation_compl_right Ω hΩ A]
  linarith [vonNeumannEntropy_le_colSupport_mul_log_boundary_of_noFullRow_or_everyRow Ω hΩ A S h]

theorem min_card_le_rowSupport_mul_boundary_of_noFullCol_or_everyCol (A : Finset (Vertex L))
    (R : Finset (Fin L))
    (h : ((∀ j : Fin L, ∃ i, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → i ∈ R))) :
    (min A.card Aᶜ.card : ℝ) ≤ (R.card : ℝ) * boundary A := by
  rcases h with ⟨hcol, hR⟩ | ⟨hcol, hR⟩
  · have hle : (min A.card Aᶜ.card : ℝ) ≤ (A.card : ℝ) := by
      exact_mod_cast min_le_left A.card Aᶜ.card
    exact hle.trans (card_le_rowSupport_mul_boundary_of_noFullCol A R hcol hR)
  · have hle : (min A.card Aᶜ.card : ℝ) ≤ (Aᶜ.card : ℝ) := by
      exact_mod_cast min_le_right A.card Aᶜ.card
    exact hle.trans (card_compl_le_rowSupport_mul_boundary_of_everyCol A R hcol hR)

theorem vonNeumannEntropy_le_rowSupport_mul_log_boundary_of_noFullCol_or_everyCol {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A : Finset (Vertex L)) (R : Finset (Fin L))
    (h : ((∀ j : Fin L, ∃ i, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → i ∈ R))) :
    vonNeumannEntropy Ω A ≤ ((R.card : ℝ) * Real.log q) * boundary A := by
  rcases h with ⟨hcol, hR⟩ | ⟨hcol, hR⟩
  · exact vonNeumannEntropy_le_rowSupport_mul_log_boundary_of_noFullCol Ω hΩ A R hcol hR
  · exact vonNeumannEntropy_le_rowSupport_compl_mul_log_boundary_of_everyCol Ω hΩ A R hcol hR

theorem mutualInformation_compl_right_le_two_rowSupport_log_bdry_of_noFullCol_or_everyCol
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A : Finset (Vertex L)) (R : Finset (Fin L))
    (h : ((∀ j : Fin L, ∃ i, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → i ∈ R))) :
    mutualInformation Ω A Aᶜ ≤ (2 * (R.card : ℝ) * Real.log q) * boundary A := by
  rw [mutualInformation_compl_right Ω hΩ A]
  linarith [vonNeumannEntropy_le_rowSupport_mul_log_boundary_of_noFullCol_or_everyCol Ω hΩ A R h]

theorem mutualInformation_le_colSupport_mul_log_add_boundary_of_noFullRow {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B : Finset (Vertex L)) (S : Finset (Fin L))
    (hrowA : ∀ i : Fin L, ∃ j, (i, j) ∉ A) (hSA : ∀ i j : Fin L, (i, j) ∈ A → j ∈ S)
    (hrowB : ∀ i : Fin L, ∃ j, (i, j) ∉ B) (hSB : ∀ i j : Fin L, (i, j) ∈ B → j ∈ S) :
    mutualInformation Ω A B ≤
      ((S.card : ℝ) * Real.log q) * (boundary A + boundary B) := by
  linarith [mutualInformation_le_add_vonNeumannEntropy Ω hΩ A B,
    vonNeumannEntropy_le_colSupport_mul_log_boundary_of_noFullRow Ω hΩ A S hrowA hSA,
    vonNeumannEntropy_le_colSupport_mul_log_boundary_of_noFullRow Ω hΩ B S hrowB hSB]

theorem mutualInformation_le_rowSupport_mul_log_add_boundary_of_noFullCol {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B : Finset (Vertex L)) (R : Finset (Fin L))
    (hcolA : ∀ j : Fin L, ∃ i, (i, j) ∉ A) (hRA : ∀ i j : Fin L, (i, j) ∈ A → i ∈ R)
    (hcolB : ∀ j : Fin L, ∃ i, (i, j) ∉ B) (hRB : ∀ i j : Fin L, (i, j) ∈ B → i ∈ R) :
    mutualInformation Ω A B ≤
      ((R.card : ℝ) * Real.log q) * (boundary A + boundary B) := by
  linarith [mutualInformation_le_add_vonNeumannEntropy Ω hΩ A B,
    vonNeumannEntropy_le_rowSupport_mul_log_boundary_of_noFullCol Ω hΩ A R hcolA hRA,
    vonNeumannEntropy_le_rowSupport_mul_log_boundary_of_noFullCol Ω hΩ B R hcolB hRB]

theorem mutualInformation_le_colSupport_compl_mul_log_add_boundary_of_everyRow {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B : Finset (Vertex L)) (S : Finset (Fin L))
    (hrowA : ∀ i : Fin L, ∃ j, (i, j) ∈ A) (hSA : ∀ i j : Fin L, (i, j) ∉ A → j ∈ S)
    (hrowB : ∀ i : Fin L, ∃ j, (i, j) ∈ B) (hSB : ∀ i j : Fin L, (i, j) ∉ B → j ∈ S) :
    mutualInformation Ω A B ≤
      ((S.card : ℝ) * Real.log q) * (boundary A + boundary B) := by
  linarith [mutualInformation_le_add_vonNeumannEntropy Ω hΩ A B,
    vonNeumannEntropy_le_colSupport_compl_mul_log_boundary_of_everyRow Ω hΩ A S hrowA hSA,
    vonNeumannEntropy_le_colSupport_compl_mul_log_boundary_of_everyRow Ω hΩ B S hrowB hSB]

theorem mutualInformation_le_rowSupport_compl_mul_log_add_boundary_of_everyCol {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B : Finset (Vertex L)) (R : Finset (Fin L))
    (hcolA : ∀ j : Fin L, ∃ i, (i, j) ∈ A) (hRA : ∀ i j : Fin L, (i, j) ∉ A → i ∈ R)
    (hcolB : ∀ j : Fin L, ∃ i, (i, j) ∈ B) (hRB : ∀ i j : Fin L, (i, j) ∉ B → i ∈ R) :
    mutualInformation Ω A B ≤
      ((R.card : ℝ) * Real.log q) * (boundary A + boundary B) := by
  linarith [mutualInformation_le_add_vonNeumannEntropy Ω hΩ A B,
    vonNeumannEntropy_le_rowSupport_compl_mul_log_boundary_of_everyCol Ω hΩ A R hcolA hRA,
    vonNeumannEntropy_le_rowSupport_compl_mul_log_boundary_of_everyCol Ω hΩ B R hcolB hRB]

theorem mutualInformation_le_colSupport_mul_log_add_bdry_of_noFullRow_or_everyRow {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B : Finset (Vertex L)) (S : Finset (Fin L))
    (hA : ((∀ i : Fin L, ∃ j, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → j ∈ S)))
    (hB : ((∀ i : Fin L, ∃ j, (i, j) ∉ B) ∧ (∀ i j : Fin L, (i, j) ∈ B → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ B) ∧ (∀ i j : Fin L, (i, j) ∉ B → j ∈ S))) :
    mutualInformation Ω A B ≤
      ((S.card : ℝ) * Real.log q) * (boundary A + boundary B) := by
  linarith [mutualInformation_le_add_vonNeumannEntropy Ω hΩ A B,
    vonNeumannEntropy_le_colSupport_mul_log_boundary_of_noFullRow_or_everyRow Ω hΩ A S hA,
    vonNeumannEntropy_le_colSupport_mul_log_boundary_of_noFullRow_or_everyRow Ω hΩ B S hB]

theorem mutualInformation_le_rowSupport_mul_log_add_bdry_of_noFullCol_or_everyCol {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B : Finset (Vertex L)) (R : Finset (Fin L))
    (hA : ((∀ j : Fin L, ∃ i, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → i ∈ R)))
    (hB : ((∀ j : Fin L, ∃ i, (i, j) ∉ B) ∧ (∀ i j : Fin L, (i, j) ∈ B → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ B) ∧ (∀ i j : Fin L, (i, j) ∉ B → i ∈ R))) :
    mutualInformation Ω A B ≤
      ((R.card : ℝ) * Real.log q) * (boundary A + boundary B) := by
  linarith [mutualInformation_le_add_vonNeumannEntropy Ω hΩ A B,
    vonNeumannEntropy_le_rowSupport_mul_log_boundary_of_noFullCol_or_everyCol Ω hΩ A R hA,
    vonNeumannEntropy_le_rowSupport_mul_log_boundary_of_noFullCol_or_everyCol Ω hΩ B R hB]

theorem mutualInformation_le_add_colSupport_mul_log_bdry_of_noFullRow_or_everyRow {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B : Finset (Vertex L)) (SA SB : Finset (Fin L))
    (hA : ((∀ i : Fin L, ∃ j, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → j ∈ SA)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → j ∈ SA)))
    (hB : ((∀ i : Fin L, ∃ j, (i, j) ∉ B) ∧ (∀ i j : Fin L, (i, j) ∈ B → j ∈ SB)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ B) ∧ (∀ i j : Fin L, (i, j) ∉ B → j ∈ SB))) :
    mutualInformation Ω A B ≤
      ((SA.card : ℝ) * Real.log q) * boundary A +
        ((SB.card : ℝ) * Real.log q) * boundary B := by
  linarith [mutualInformation_le_add_vonNeumannEntropy Ω hΩ A B,
    vonNeumannEntropy_le_colSupport_mul_log_boundary_of_noFullRow_or_everyRow Ω hΩ A SA hA,
    vonNeumannEntropy_le_colSupport_mul_log_boundary_of_noFullRow_or_everyRow Ω hΩ B SB hB]

theorem mutualInformation_le_add_rowSupport_mul_log_bdry_of_noFullCol_or_everyCol {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B : Finset (Vertex L)) (RA RB : Finset (Fin L))
    (hA : ((∀ j : Fin L, ∃ i, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → i ∈ RA)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → i ∈ RA)))
    (hB : ((∀ j : Fin L, ∃ i, (i, j) ∉ B) ∧ (∀ i j : Fin L, (i, j) ∈ B → i ∈ RB)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ B) ∧ (∀ i j : Fin L, (i, j) ∉ B → i ∈ RB))) :
    mutualInformation Ω A B ≤
      ((RA.card : ℝ) * Real.log q) * boundary A +
        ((RB.card : ℝ) * Real.log q) * boundary B := by
  linarith [mutualInformation_le_add_vonNeumannEntropy Ω hΩ A B,
    vonNeumannEntropy_le_rowSupport_mul_log_boundary_of_noFullCol_or_everyCol Ω hΩ A RA hA,
    vonNeumannEntropy_le_rowSupport_mul_log_boundary_of_noFullCol_or_everyCol Ω hΩ B RB hB]

theorem abs_condEntropy_compl_right_le_colSupport_log_bdry_of_noFullRow_or_everyRow
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A : Finset (Vertex L)) (S : Finset (Fin L))
    (h : ((∀ i : Fin L, ∃ j, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → j ∈ S))) :
    |conditionalEntropy Ω A Aᶜ| ≤ ((S.card : ℝ) * Real.log q) * boundary A := by
  rw [conditionalEntropy_compl_right Ω hΩ A, abs_neg,
    abs_of_nonneg (vonNeumannEntropy_nonneg Ω hΩ A)]
  exact vonNeumannEntropy_le_colSupport_mul_log_boundary_of_noFullRow_or_everyRow Ω hΩ A S h

theorem abs_condEntropy_compl_right_le_rowSupport_log_bdry_of_noFullCol_or_everyCol
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A : Finset (Vertex L)) (R : Finset (Fin L))
    (h : ((∀ j : Fin L, ∃ i, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → i ∈ R))) :
    |conditionalEntropy Ω A Aᶜ| ≤ ((R.card : ℝ) * Real.log q) * boundary A := by
  rw [conditionalEntropy_compl_right Ω hΩ A, abs_neg,
    abs_of_nonneg (vonNeumannEntropy_nonneg Ω hΩ A)]
  exact vonNeumannEntropy_le_rowSupport_mul_log_boundary_of_noFullCol_or_everyCol Ω hΩ A R h

theorem neg_conditionalEntropy_le_colSupport_mul_log_bdry_of_noFullRow_or_everyRow {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B : Finset (Vertex L)) (S : Finset (Fin L))
    (hB : ((∀ i : Fin L, ∃ j, (i, j) ∉ B) ∧ (∀ i j : Fin L, (i, j) ∈ B → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ B) ∧ (∀ i j : Fin L, (i, j) ∉ B → j ∈ S))) :
    -conditionalEntropy Ω A B ≤ ((S.card : ℝ) * Real.log q) * boundary B :=
  (neg_conditionalEntropy_le_vonNeumannEntropy Ω hΩ A B).trans
    (vonNeumannEntropy_le_colSupport_mul_log_boundary_of_noFullRow_or_everyRow Ω hΩ B S hB)

theorem neg_conditionalEntropy_le_rowSupport_mul_log_bdry_of_noFullCol_or_everyCol {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B : Finset (Vertex L)) (R : Finset (Fin L))
    (hB : ((∀ j : Fin L, ∃ i, (i, j) ∉ B) ∧ (∀ i j : Fin L, (i, j) ∈ B → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ B) ∧ (∀ i j : Fin L, (i, j) ∉ B → i ∈ R))) :
    -conditionalEntropy Ω A B ≤ ((R.card : ℝ) * Real.log q) * boundary B :=
  (neg_conditionalEntropy_le_vonNeumannEntropy Ω hΩ A B).trans
    (vonNeumannEntropy_le_rowSupport_mul_log_boundary_of_noFullCol_or_everyCol Ω hΩ B R hB)

theorem vonNeumannEntropy_union_le_colSupport_compl_log_add_bdry_of_everyRow_right
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B : Finset (Vertex L)) (S : Finset (Fin L))
    (hrowB : ∀ i : Fin L, ∃ j, (i, j) ∈ B)
    (hSB : ∀ i j : Fin L, (i, j) ∉ B → j ∈ S) :
    vonNeumannEntropy Ω (A ∪ B) ≤
      ((S.card : ℝ) * Real.log q) * (boundary A + boundary B) := by
  have hrowAB : ∀ i : Fin L, ∃ j, (i, j) ∈ A ∪ B := by
    intro i
    rcases hrowB i with ⟨j, hj⟩
    exact ⟨j, Finset.mem_union_right A hj⟩
  have hSAB : ∀ i j : Fin L, (i, j) ∉ A ∪ B → j ∈ S := by
    intro i j hij
    exact hSB i j (fun hB => hij (Finset.mem_union_right A hB))
  have h1 := vonNeumannEntropy_le_colSupport_compl_mul_log_boundary_of_everyRow
    Ω hΩ (A ∪ B) S hrowAB hSAB
  have h2 := boundary_union_le A B
  have hnonneg : 0 ≤ (S.card : ℝ) * Real.log q :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q)
  linarith [mul_le_mul_of_nonneg_left h2 hnonneg]

theorem vonNeumannEntropy_union_le_rowSupport_compl_log_add_bdry_of_everyCol_right
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B : Finset (Vertex L)) (R : Finset (Fin L))
    (hcolB : ∀ j : Fin L, ∃ i, (i, j) ∈ B)
    (hRB : ∀ i j : Fin L, (i, j) ∉ B → i ∈ R) :
    vonNeumannEntropy Ω (A ∪ B) ≤
      ((R.card : ℝ) * Real.log q) * (boundary A + boundary B) := by
  have hcolAB : ∀ j : Fin L, ∃ i, (i, j) ∈ A ∪ B := by
    intro j
    rcases hcolB j with ⟨i, hi⟩
    exact ⟨i, Finset.mem_union_right A hi⟩
  have hRAB : ∀ i j : Fin L, (i, j) ∉ A ∪ B → i ∈ R := by
    intro i j hij
    exact hRB i j (fun hB => hij (Finset.mem_union_right A hB))
  have h1 := vonNeumannEntropy_le_rowSupport_compl_mul_log_boundary_of_everyCol
    Ω hΩ (A ∪ B) R hcolAB hRAB
  have h2 := boundary_union_le A B
  have hnonneg : 0 ≤ (R.card : ℝ) * Real.log q :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q)
  linarith [mul_le_mul_of_nonneg_left h2 hnonneg]

theorem abs_conditionalEntropy_le_colSupport_compl_mul_log_add_boundary_of_everyRow {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B : Finset (Vertex L)) (S : Finset (Fin L))
    (hrowB : ∀ i : Fin L, ∃ j, (i, j) ∈ B)
    (hSB : ∀ i j : Fin L, (i, j) ∉ B → j ∈ S) :
    |conditionalEntropy Ω A B| ≤
      ((S.card : ℝ) * Real.log q) * (boundary A + boundary B) := by
  rw [abs_le]
  refine ⟨?_, (conditionalEntropy_le_vonNeumannEntropy_union Ω hΩ A B).trans
    (vonNeumannEntropy_union_le_colSupport_compl_log_add_bdry_of_everyRow_right
      Ω hΩ A B S hrowB hSB)⟩
  have h1 := (neg_conditionalEntropy_le_vonNeumannEntropy Ω hΩ A B).trans
    (vonNeumannEntropy_le_colSupport_compl_mul_log_boundary_of_everyRow Ω hΩ B S hrowB hSB)
  have hbA : 0 ≤ boundary A := boundary_nonneg A
  have hnonneg : 0 ≤ (S.card : ℝ) * Real.log q :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q)
  nlinarith

theorem abs_conditionalEntropy_le_rowSupport_compl_mul_log_add_boundary_of_everyCol {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B : Finset (Vertex L)) (R : Finset (Fin L))
    (hcolB : ∀ j : Fin L, ∃ i, (i, j) ∈ B)
    (hRB : ∀ i j : Fin L, (i, j) ∉ B → i ∈ R) :
    |conditionalEntropy Ω A B| ≤
      ((R.card : ℝ) * Real.log q) * (boundary A + boundary B) := by
  rw [abs_le]
  refine ⟨?_, (conditionalEntropy_le_vonNeumannEntropy_union Ω hΩ A B).trans
    (vonNeumannEntropy_union_le_rowSupport_compl_log_add_bdry_of_everyCol_right
      Ω hΩ A B R hcolB hRB)⟩
  have h1 := (neg_conditionalEntropy_le_vonNeumannEntropy Ω hΩ A B).trans
    (vonNeumannEntropy_le_rowSupport_compl_mul_log_boundary_of_everyCol Ω hΩ B R hcolB hRB)
  have hbA : 0 ≤ boundary A := boundary_nonneg A
  have hnonneg : 0 ≤ (R.card : ℝ) * Real.log q :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q)
  nlinarith

theorem condMutualInfo_compl_union_le_add_colSupport_log_bdry_of_noFullRow_or_everyRow
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1) {A B : Finset (Vertex L)} (hAB : Disjoint A B)
    (SA SB : Finset (Fin L))
    (hA : ((∀ i : Fin L, ∃ j, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → j ∈ SA)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → j ∈ SA)))
    (hB : ((∀ i : Fin L, ∃ j, (i, j) ∉ B) ∧ (∀ i j : Fin L, (i, j) ∈ B → j ∈ SB)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ B) ∧ (∀ i j : Fin L, (i, j) ∉ B → j ∈ SB))) :
    conditionalMutualInformation Ω A B (A ∪ B)ᶜ ≤
      ((SA.card : ℝ) * Real.log q) * boundary A +
        ((SB.card : ℝ) * Real.log q) * boundary B := by
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation Ω hΩ hAB]
  exact mutualInformation_le_add_colSupport_mul_log_bdry_of_noFullRow_or_everyRow
    Ω hΩ A B SA SB hA hB

theorem condMutualInfo_compl_union_le_add_rowSupport_log_bdry_of_noFullCol_or_everyCol
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1) {A B : Finset (Vertex L)} (hAB : Disjoint A B)
    (RA RB : Finset (Fin L))
    (hA : ((∀ j : Fin L, ∃ i, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → i ∈ RA)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → i ∈ RA)))
    (hB : ((∀ j : Fin L, ∃ i, (i, j) ∉ B) ∧ (∀ i j : Fin L, (i, j) ∈ B → i ∈ RB)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ B) ∧ (∀ i j : Fin L, (i, j) ∉ B → i ∈ RB))) :
    conditionalMutualInformation Ω A B (A ∪ B)ᶜ ≤
      ((RA.card : ℝ) * Real.log q) * boundary A +
        ((RB.card : ℝ) * Real.log q) * boundary B := by
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation Ω hΩ hAB]
  exact mutualInformation_le_add_rowSupport_mul_log_bdry_of_noFullCol_or_everyCol
    Ω hΩ A B RA RB hA hB

theorem card_le_colSupport_mul_boundary_of_properColStrip (A : Finset (Vertex L))
    (S : Finset (Fin L)) (hproper : ∃ j₀ : Fin L, j₀ ∉ S)
    (hS : ∀ i j : Fin L, (i, j) ∈ A → j ∈ S) :
    (A.card : ℝ) ≤ (S.card : ℝ) * boundary A := by
  rcases hproper with ⟨j₀, hj₀⟩
  refine card_le_colSupport_mul_boundary_of_noFullRow A S (fun i => ⟨j₀, ?_⟩) hS
  intro hij₀
  exact hj₀ (hS i j₀ hij₀)

theorem card_le_rowSupport_mul_boundary_of_properRowStrip (A : Finset (Vertex L))
    (R : Finset (Fin L)) (hproper : ∃ i₀ : Fin L, i₀ ∉ R)
    (hR : ∀ i j : Fin L, (i, j) ∈ A → i ∈ R) :
    (A.card : ℝ) ≤ (R.card : ℝ) * boundary A := by
  rcases hproper with ⟨i₀, hi₀⟩
  refine card_le_rowSupport_mul_boundary_of_noFullCol A R (fun j => ⟨i₀, ?_⟩) hR
  intro hi₀j
  exact hi₀ (hR i₀ j hi₀j)

theorem vonNeumannEntropy_le_colSupport_mul_log_boundary_of_properColStrip {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A : Finset (Vertex L)) (S : Finset (Fin L))
    (hproper : ∃ j₀ : Fin L, j₀ ∉ S)
    (hS : ∀ i j : Fin L, (i, j) ∈ A → j ∈ S) :
    vonNeumannEntropy Ω A ≤ ((S.card : ℝ) * Real.log q) * boundary A := by
  rcases hproper with ⟨j₀, hj₀⟩
  refine vonNeumannEntropy_le_colSupport_mul_log_boundary_of_noFullRow
    Ω hΩ A S (fun i => ⟨j₀, ?_⟩) hS
  intro hij₀
  exact hj₀ (hS i j₀ hij₀)

theorem vonNeumannEntropy_le_rowSupport_mul_log_boundary_of_properRowStrip {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A : Finset (Vertex L)) (R : Finset (Fin L))
    (hproper : ∃ i₀ : Fin L, i₀ ∉ R)
    (hR : ∀ i j : Fin L, (i, j) ∈ A → i ∈ R) :
    vonNeumannEntropy Ω A ≤ ((R.card : ℝ) * Real.log q) * boundary A := by
  rcases hproper with ⟨i₀, hi₀⟩
  refine vonNeumannEntropy_le_rowSupport_mul_log_boundary_of_noFullCol
    Ω hΩ A R (fun j => ⟨i₀, ?_⟩) hR
  intro hi₀j
  exact hi₀ (hR i₀ j hi₀j)

theorem vonNeumannEntropy_union_le_colSupport_mul_log_add_bdry_of_properColStrip {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B : Finset (Vertex L)) (S : Finset (Fin L))
    (hproper : ∃ j₀ : Fin L, j₀ ∉ S)
    (hSA : ∀ i j : Fin L, (i, j) ∈ A → j ∈ S)
    (hSB : ∀ i j : Fin L, (i, j) ∈ B → j ∈ S) :
    vonNeumannEntropy Ω (A ∪ B) ≤
      ((S.card : ℝ) * Real.log q) * (boundary A + boundary B) := by
  have hSAB : ∀ i j : Fin L, (i, j) ∈ A ∪ B → j ∈ S := by
    intro i j hij
    rcases Finset.mem_union.mp hij with hA | hB
    · exact hSA i j hA
    · exact hSB i j hB
  have h1 := vonNeumannEntropy_le_colSupport_mul_log_boundary_of_properColStrip
    Ω hΩ (A ∪ B) S hproper hSAB
  have hbu : boundary (A ∪ B) ≤ boundary A + boundary B := boundary_union_le A B
  have hnonneg : 0 ≤ (S.card : ℝ) * Real.log q :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q)
  nlinarith

theorem vonNeumannEntropy_union_le_rowSupport_mul_log_add_bdry_of_properRowStrip {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B : Finset (Vertex L)) (R : Finset (Fin L))
    (hproper : ∃ i₀ : Fin L, i₀ ∉ R)
    (hRA : ∀ i j : Fin L, (i, j) ∈ A → i ∈ R)
    (hRB : ∀ i j : Fin L, (i, j) ∈ B → i ∈ R) :
    vonNeumannEntropy Ω (A ∪ B) ≤
      ((R.card : ℝ) * Real.log q) * (boundary A + boundary B) := by
  have hRAB : ∀ i j : Fin L, (i, j) ∈ A ∪ B → i ∈ R := by
    intro i j hij
    rcases Finset.mem_union.mp hij with hA | hB
    · exact hRA i j hA
    · exact hRB i j hB
  have h1 := vonNeumannEntropy_le_rowSupport_mul_log_boundary_of_properRowStrip
    Ω hΩ (A ∪ B) R hproper hRAB
  have hbu : boundary (A ∪ B) ≤ boundary A + boundary B := boundary_union_le A B
  have hnonneg : 0 ≤ (R.card : ℝ) * Real.log q :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q)
  nlinarith

theorem abs_conditionalEntropy_le_colSupport_mul_log_add_bdry_of_properColStrip {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B : Finset (Vertex L)) (S : Finset (Fin L))
    (hproper : ∃ j₀ : Fin L, j₀ ∉ S)
    (hSA : ∀ i j : Fin L, (i, j) ∈ A → j ∈ S)
    (hSB : ∀ i j : Fin L, (i, j) ∈ B → j ∈ S) :
    |conditionalEntropy Ω A B| ≤
      ((S.card : ℝ) * Real.log q) * (boundary A + boundary B) := by
  refine abs_le.mpr ⟨?_, (conditionalEntropy_le_vonNeumannEntropy_union Ω hΩ A B).trans
    (vonNeumannEntropy_union_le_colSupport_mul_log_add_bdry_of_properColStrip
      Ω hΩ A B S hproper hSA hSB)⟩
  have h1 := (neg_conditionalEntropy_le_vonNeumannEntropy Ω hΩ A B).trans
    (vonNeumannEntropy_le_colSupport_mul_log_boundary_of_properColStrip
      Ω hΩ B S hproper hSB)
  have hbA : 0 ≤ boundary A := boundary_nonneg A
  have hnonneg : 0 ≤ (S.card : ℝ) * Real.log q :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q)
  nlinarith

theorem abs_conditionalEntropy_le_rowSupport_mul_log_add_bdry_of_properRowStrip {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B : Finset (Vertex L)) (R : Finset (Fin L))
    (hproper : ∃ i₀ : Fin L, i₀ ∉ R)
    (hRA : ∀ i j : Fin L, (i, j) ∈ A → i ∈ R)
    (hRB : ∀ i j : Fin L, (i, j) ∈ B → i ∈ R) :
    |conditionalEntropy Ω A B| ≤
      ((R.card : ℝ) * Real.log q) * (boundary A + boundary B) := by
  refine abs_le.mpr ⟨?_, (conditionalEntropy_le_vonNeumannEntropy_union Ω hΩ A B).trans
    (vonNeumannEntropy_union_le_rowSupport_mul_log_add_bdry_of_properRowStrip
      Ω hΩ A B R hproper hRA hRB)⟩
  have h1 := (neg_conditionalEntropy_le_vonNeumannEntropy Ω hΩ A B).trans
    (vonNeumannEntropy_le_rowSupport_mul_log_boundary_of_properRowStrip
      Ω hΩ B R hproper hRB)
  have hbA : 0 ≤ boundary A := boundary_nonneg A
  have hnonneg : 0 ≤ (R.card : ℝ) * Real.log q :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q)
  nlinarith

theorem abs_condMutualInfo_le_colSupport_mul_log_bdry_of_properColStrip {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B C : Finset (Vertex L)) (S : Finset (Fin L))
    (hproper : ∃ j₀ : Fin L, j₀ ∉ S)
    (hSA : ∀ i j : Fin L, (i, j) ∈ A → j ∈ S)
    (hSB : ∀ i j : Fin L, (i, j) ∈ B → j ∈ S)
    (hSC : ∀ i j : Fin L, (i, j) ∈ C → j ∈ S) :
    |conditionalMutualInformation Ω A B C| ≤
      ((S.card : ℝ) * Real.log q) *
        (2 * boundary A + boundary B + 2 * boundary C) := by
  unfold conditionalMutualInformation
  have hSBC : ∀ i j : Fin L, (i, j) ∈ B ∪ C → j ∈ S := by
    intro i j hij
    rcases Finset.mem_union.mp hij with hB | hC
    · exact hSB i j hB
    · exact hSC i j hC
  have h1 := abs_conditionalEntropy_le_colSupport_mul_log_add_bdry_of_properColStrip
    Ω hΩ A C S hproper hSA hSC
  have h2 := abs_conditionalEntropy_le_colSupport_mul_log_add_bdry_of_properColStrip
    Ω hΩ A (B ∪ C) S hproper hSA hSBC
  have hbu : boundary (B ∪ C) ≤ boundary B + boundary C := boundary_union_le B C
  have hnonneg : 0 ≤ (S.card : ℝ) * Real.log q :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q)
  have h3 : ((S.card : ℝ) * Real.log q) * (boundary A + boundary (B ∪ C)) ≤
      ((S.card : ℝ) * Real.log q) * (boundary A + boundary B + boundary C) := by
    nlinarith
  have htri := abs_sub (conditionalEntropy Ω A C) (conditionalEntropy Ω A (B ∪ C))
  linarith

theorem abs_condMutualInfo_le_rowSupport_mul_log_bdry_of_properRowStrip {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B C : Finset (Vertex L)) (R : Finset (Fin L))
    (hproper : ∃ i₀ : Fin L, i₀ ∉ R)
    (hRA : ∀ i j : Fin L, (i, j) ∈ A → i ∈ R)
    (hRB : ∀ i j : Fin L, (i, j) ∈ B → i ∈ R)
    (hRC : ∀ i j : Fin L, (i, j) ∈ C → i ∈ R) :
    |conditionalMutualInformation Ω A B C| ≤
      ((R.card : ℝ) * Real.log q) *
        (2 * boundary A + boundary B + 2 * boundary C) := by
  unfold conditionalMutualInformation
  have hRBC : ∀ i j : Fin L, (i, j) ∈ B ∪ C → i ∈ R := by
    intro i j hij
    rcases Finset.mem_union.mp hij with hB | hC
    · exact hRB i j hB
    · exact hRC i j hC
  have h1 := abs_conditionalEntropy_le_rowSupport_mul_log_add_bdry_of_properRowStrip
    Ω hΩ A C R hproper hRA hRC
  have h2 := abs_conditionalEntropy_le_rowSupport_mul_log_add_bdry_of_properRowStrip
    Ω hΩ A (B ∪ C) R hproper hRA hRBC
  have hbu : boundary (B ∪ C) ≤ boundary B + boundary C := boundary_union_le B C
  have hnonneg : 0 ≤ (R.card : ℝ) * Real.log q :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q)
  have h3 : ((R.card : ℝ) * Real.log q) * (boundary A + boundary (B ∪ C)) ≤
      ((R.card : ℝ) * Real.log q) * (boundary A + boundary B + boundary C) := by
    nlinarith
  have htri := abs_sub (conditionalEntropy Ω A C) (conditionalEntropy Ω A (B ∪ C))
  linarith

theorem abs_condMutualInfo_le_colSupport_compl_log_bdry_of_everyRow_cond {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B C : Finset (Vertex L)) (S : Finset (Fin L))
    (hrowC : ∀ i : Fin L, ∃ j, (i, j) ∈ C)
    (hSC : ∀ i j : Fin L, (i, j) ∉ C → j ∈ S) :
    |conditionalMutualInformation Ω A B C| ≤
      ((S.card : ℝ) * Real.log q) *
        (2 * boundary A + boundary B + 2 * boundary C) := by
  unfold conditionalMutualInformation
  have hrowBC : ∀ i : Fin L, ∃ j, (i, j) ∈ B ∪ C := by
    intro i
    rcases hrowC i with ⟨j, hj⟩
    exact ⟨j, Finset.mem_union_right B hj⟩
  have hSBC : ∀ i j : Fin L, (i, j) ∉ B ∪ C → j ∈ S := by
    intro i j hij
    exact hSC i j (fun hjC => hij (Finset.mem_union_right B hjC))
  have h1 := abs_conditionalEntropy_le_colSupport_compl_mul_log_add_boundary_of_everyRow
    Ω hΩ A C S hrowC hSC
  have h2 := abs_conditionalEntropy_le_colSupport_compl_mul_log_add_boundary_of_everyRow
    Ω hΩ A (B ∪ C) S hrowBC hSBC
  have hbu : boundary (B ∪ C) ≤ boundary B + boundary C := boundary_union_le B C
  have hnonneg : 0 ≤ (S.card : ℝ) * Real.log q :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q)
  have h3 : ((S.card : ℝ) * Real.log q) * (boundary A + boundary (B ∪ C)) ≤
      ((S.card : ℝ) * Real.log q) * (boundary A + boundary B + boundary C) := by
    nlinarith
  have htri := abs_sub (conditionalEntropy Ω A C) (conditionalEntropy Ω A (B ∪ C))
  linarith

theorem abs_condMutualInfo_le_rowSupport_compl_log_bdry_of_everyCol_cond {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B C : Finset (Vertex L)) (R : Finset (Fin L))
    (hcolC : ∀ j : Fin L, ∃ i, (i, j) ∈ C)
    (hRC : ∀ i j : Fin L, (i, j) ∉ C → i ∈ R) :
    |conditionalMutualInformation Ω A B C| ≤
      ((R.card : ℝ) * Real.log q) *
        (2 * boundary A + boundary B + 2 * boundary C) := by
  unfold conditionalMutualInformation
  have hcolBC : ∀ j : Fin L, ∃ i, (i, j) ∈ B ∪ C := by
    intro j
    rcases hcolC j with ⟨i, hi⟩
    exact ⟨i, Finset.mem_union_right B hi⟩
  have hRBC : ∀ i j : Fin L, (i, j) ∉ B ∪ C → i ∈ R := by
    intro i j hij
    exact hRC i j (fun hjC => hij (Finset.mem_union_right B hjC))
  have h1 := abs_conditionalEntropy_le_rowSupport_compl_mul_log_add_boundary_of_everyCol
    Ω hΩ A C R hcolC hRC
  have h2 := abs_conditionalEntropy_le_rowSupport_compl_mul_log_add_boundary_of_everyCol
    Ω hΩ A (B ∪ C) R hcolBC hRBC
  have hbu : boundary (B ∪ C) ≤ boundary B + boundary C := boundary_union_le B C
  have hnonneg : 0 ≤ (R.card : ℝ) * Real.log q :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q)
  have h3 : ((R.card : ℝ) * Real.log q) * (boundary A + boundary (B ∪ C)) ≤
      ((R.card : ℝ) * Real.log q) * (boundary A + boundary B + boundary C) := by
    nlinarith
  have htri := abs_sub (conditionalEntropy Ω A C) (conditionalEntropy Ω A (B ∪ C))
  linarith

theorem neg_mutualInformation_le_vonNeumannEntropy_union {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B : Finset (Vertex L)) :
    -mutualInformation Ω A B ≤ vonNeumannEntropy Ω (A ∪ B) := by
  unfold mutualInformation
  linarith [vonNeumannEntropy_nonneg Ω hΩ A, vonNeumannEntropy_nonneg Ω hΩ B]

theorem abs_mutualInformation_le_colSupport_mul_log_add_bdry_of_properColStrip {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B : Finset (Vertex L)) (S : Finset (Fin L))
    (hproper : ∃ j₀ : Fin L, j₀ ∉ S)
    (hSA : ∀ i j : Fin L, (i, j) ∈ A → j ∈ S)
    (hSB : ∀ i j : Fin L, (i, j) ∈ B → j ∈ S) :
    |mutualInformation Ω A B| ≤
      ((S.card : ℝ) * Real.log q) * (boundary A + boundary B) := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h1 := (neg_mutualInformation_le_vonNeumannEntropy_union Ω hΩ A B).trans
      (vonNeumannEntropy_union_le_colSupport_mul_log_add_bdry_of_properColStrip
        Ω hΩ A B S hproper hSA hSB)
    linarith
  · have hA := vonNeumannEntropy_le_colSupport_mul_log_boundary_of_properColStrip
      Ω hΩ A S hproper hSA
    have hB := vonNeumannEntropy_le_colSupport_mul_log_boundary_of_properColStrip
      Ω hΩ B S hproper hSB
    linarith [mutualInformation_le_add_vonNeumannEntropy Ω hΩ A B]

theorem abs_mutualInformation_le_rowSupport_mul_log_add_bdry_of_properRowStrip {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B : Finset (Vertex L)) (R : Finset (Fin L))
    (hproper : ∃ i₀ : Fin L, i₀ ∉ R)
    (hRA : ∀ i j : Fin L, (i, j) ∈ A → i ∈ R)
    (hRB : ∀ i j : Fin L, (i, j) ∈ B → i ∈ R) :
    |mutualInformation Ω A B| ≤
      ((R.card : ℝ) * Real.log q) * (boundary A + boundary B) := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h1 := (neg_mutualInformation_le_vonNeumannEntropy_union Ω hΩ A B).trans
      (vonNeumannEntropy_union_le_rowSupport_mul_log_add_bdry_of_properRowStrip
        Ω hΩ A B R hproper hRA hRB)
    linarith
  · have hA := vonNeumannEntropy_le_rowSupport_mul_log_boundary_of_properRowStrip
      Ω hΩ A R hproper hRA
    have hB := vonNeumannEntropy_le_rowSupport_mul_log_boundary_of_properRowStrip
      Ω hΩ B R hproper hRB
    linarith [mutualInformation_le_add_vonNeumannEntropy Ω hΩ A B]

theorem abs_mutualInformation_le_colSupport_compl_log_add_bdry_of_everyRow {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B : Finset (Vertex L)) (S : Finset (Fin L))
    (hA : ((∀ i : Fin L, ∃ j, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → j ∈ S)))
    (hrowB : ∀ i : Fin L, ∃ j, (i, j) ∈ B)
    (hSB : ∀ i j : Fin L, (i, j) ∉ B → j ∈ S) :
    |mutualInformation Ω A B| ≤
      ((S.card : ℝ) * Real.log q) * (boundary A + boundary B) := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h1 := (neg_mutualInformation_le_vonNeumannEntropy_union Ω hΩ A B).trans
      (vonNeumannEntropy_union_le_colSupport_compl_log_add_bdry_of_everyRow_right
        Ω hΩ A B S hrowB hSB)
    linarith
  · exact mutualInformation_le_colSupport_mul_log_add_bdry_of_noFullRow_or_everyRow
      Ω hΩ A B S hA (Or.inr ⟨hrowB, hSB⟩)

theorem abs_mutualInformation_le_rowSupport_compl_log_add_bdry_of_everyCol {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B : Finset (Vertex L)) (R : Finset (Fin L))
    (hA : ((∀ j : Fin L, ∃ i, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → i ∈ R)))
    (hcolB : ∀ j : Fin L, ∃ i, (i, j) ∈ B)
    (hRB : ∀ i j : Fin L, (i, j) ∉ B → i ∈ R) :
    |mutualInformation Ω A B| ≤
      ((R.card : ℝ) * Real.log q) * (boundary A + boundary B) := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h1 := (neg_mutualInformation_le_vonNeumannEntropy_union Ω hΩ A B).trans
      (vonNeumannEntropy_union_le_rowSupport_compl_log_add_bdry_of_everyCol_right
        Ω hΩ A B R hcolB hRB)
    linarith
  · exact mutualInformation_le_rowSupport_mul_log_add_bdry_of_noFullCol_or_everyCol
      Ω hΩ A B R hA (Or.inr ⟨hcolB, hRB⟩)

theorem abs_mutualInfo_union_right_le_colSupport_log_bdry_of_properColStrip {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B C : Finset (Vertex L)) (S : Finset (Fin L))
    (hproper : ∃ j₀ : Fin L, j₀ ∉ S)
    (hSA : ∀ i j : Fin L, (i, j) ∈ A → j ∈ S)
    (hSB : ∀ i j : Fin L, (i, j) ∈ B → j ∈ S)
    (hSC : ∀ i j : Fin L, (i, j) ∈ C → j ∈ S) :
    |mutualInformation Ω A (B ∪ C)| ≤
      ((S.card : ℝ) * Real.log q) * (boundary A + boundary B + boundary C) := by
  have hSBC : ∀ i j : Fin L, (i, j) ∈ B ∪ C → j ∈ S := by
    intro i j hij
    rcases Finset.mem_union.mp hij with hB | hC
    · exact hSB i j hB
    · exact hSC i j hC
  have h1 := abs_mutualInformation_le_colSupport_mul_log_add_bdry_of_properColStrip
    Ω hΩ A (B ∪ C) S hproper hSA hSBC
  have hbu : boundary (B ∪ C) ≤ boundary B + boundary C := boundary_union_le B C
  have hnonneg : 0 ≤ (S.card : ℝ) * Real.log q :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q)
  nlinarith

theorem abs_mutualInfo_union_right_le_rowSupport_log_bdry_of_properRowStrip {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B C : Finset (Vertex L)) (R : Finset (Fin L))
    (hproper : ∃ i₀ : Fin L, i₀ ∉ R)
    (hRA : ∀ i j : Fin L, (i, j) ∈ A → i ∈ R)
    (hRB : ∀ i j : Fin L, (i, j) ∈ B → i ∈ R)
    (hRC : ∀ i j : Fin L, (i, j) ∈ C → i ∈ R) :
    |mutualInformation Ω A (B ∪ C)| ≤
      ((R.card : ℝ) * Real.log q) * (boundary A + boundary B + boundary C) := by
  have hRBC : ∀ i j : Fin L, (i, j) ∈ B ∪ C → i ∈ R := by
    intro i j hij
    rcases Finset.mem_union.mp hij with hB | hC
    · exact hRB i j hB
    · exact hRC i j hC
  have h1 := abs_mutualInformation_le_rowSupport_mul_log_add_bdry_of_properRowStrip
    Ω hΩ A (B ∪ C) R hproper hRA hRBC
  have hbu : boundary (B ∪ C) ≤ boundary B + boundary C := boundary_union_le B C
  have hnonneg : 0 ≤ (R.card : ℝ) * Real.log q :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q)
  nlinarith

theorem tripartiteInfo_le_colSupport_mul_log_bdry_of_dichotomy_and_everyRow_cond {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B C : Finset (Vertex L)) (S : Finset (Fin L))
    (hA : ((∀ i : Fin L, ∃ j, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → j ∈ S)))
    (hB : ((∀ i : Fin L, ∃ j, (i, j) ∉ B) ∧ (∀ i j : Fin L, (i, j) ∈ B → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ B) ∧ (∀ i j : Fin L, (i, j) ∉ B → j ∈ S)))
    (hrowC : ∀ i : Fin L, ∃ j, (i, j) ∈ C)
    (hSC : ∀ i j : Fin L, (i, j) ∉ C → j ∈ S) :
    tripartiteInformation Ω A B C ≤
      ((S.card : ℝ) * Real.log q) *
        (3 * boundary A + 2 * boundary B + 2 * boundary C) := by
  rw [tripartiteInformation_eq_mutualInformation_sub_conditionalMutualInformation]
  have hMI := mutualInformation_le_colSupport_mul_log_add_bdry_of_noFullRow_or_everyRow
    Ω hΩ A B S hA hB
  have hCMI := (neg_le_abs (conditionalMutualInformation Ω A B C)).trans
    (abs_condMutualInfo_le_colSupport_compl_log_bdry_of_everyRow_cond
      Ω hΩ A B C S hrowC hSC)
  linarith

theorem tripartiteInfo_le_rowSupport_mul_log_bdry_of_dichotomy_and_everyCol_cond {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B C : Finset (Vertex L)) (R : Finset (Fin L))
    (hA : ((∀ j : Fin L, ∃ i, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → i ∈ R)))
    (hB : ((∀ j : Fin L, ∃ i, (i, j) ∉ B) ∧ (∀ i j : Fin L, (i, j) ∈ B → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ B) ∧ (∀ i j : Fin L, (i, j) ∉ B → i ∈ R)))
    (hcolC : ∀ j : Fin L, ∃ i, (i, j) ∈ C)
    (hRC : ∀ i j : Fin L, (i, j) ∉ C → i ∈ R) :
    tripartiteInformation Ω A B C ≤
      ((R.card : ℝ) * Real.log q) *
        (3 * boundary A + 2 * boundary B + 2 * boundary C) := by
  rw [tripartiteInformation_eq_mutualInformation_sub_conditionalMutualInformation]
  have hMI := mutualInformation_le_rowSupport_mul_log_add_bdry_of_noFullCol_or_everyCol
    Ω hΩ A B R hA hB
  have hCMI := (neg_le_abs (conditionalMutualInformation Ω A B C)).trans
    (abs_condMutualInfo_le_rowSupport_compl_log_bdry_of_everyCol_cond
      Ω hΩ A B C R hcolC hRC)
  linarith

theorem abs_tripartiteInfo_le_colSupport_mul_log_bdry_of_properColStrip {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B C : Finset (Vertex L)) (S : Finset (Fin L))
    (hproper : ∃ j₀ : Fin L, j₀ ∉ S)
    (hSA : ∀ i j : Fin L, (i, j) ∈ A → j ∈ S)
    (hSB : ∀ i j : Fin L, (i, j) ∈ B → j ∈ S)
    (hSC : ∀ i j : Fin L, (i, j) ∈ C → j ∈ S) :
    |tripartiteInformation Ω A B C| ≤
      ((S.card : ℝ) * Real.log q) *
        (3 * boundary A + 2 * boundary B + 2 * boundary C) := by
  rw [tripartiteInformation_eq_mutualInformation_sub_conditionalMutualInformation]
  have hMI := abs_mutualInformation_le_colSupport_mul_log_add_bdry_of_properColStrip
    Ω hΩ A B S hproper hSA hSB
  have hCMI := abs_condMutualInfo_le_colSupport_mul_log_bdry_of_properColStrip
    Ω hΩ A B C S hproper hSA hSB hSC
  have htri := abs_sub (mutualInformation Ω A B) (conditionalMutualInformation Ω A B C)
  linarith

theorem abs_tripartiteInfo_le_rowSupport_mul_log_bdry_of_properRowStrip {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B C : Finset (Vertex L)) (R : Finset (Fin L))
    (hproper : ∃ i₀ : Fin L, i₀ ∉ R)
    (hRA : ∀ i j : Fin L, (i, j) ∈ A → i ∈ R)
    (hRB : ∀ i j : Fin L, (i, j) ∈ B → i ∈ R)
    (hRC : ∀ i j : Fin L, (i, j) ∈ C → i ∈ R) :
    |tripartiteInformation Ω A B C| ≤
      ((R.card : ℝ) * Real.log q) *
        (3 * boundary A + 2 * boundary B + 2 * boundary C) := by
  rw [tripartiteInformation_eq_mutualInformation_sub_conditionalMutualInformation]
  have hMI := abs_mutualInformation_le_rowSupport_mul_log_add_bdry_of_properRowStrip
    Ω hΩ A B R hproper hRA hRB
  have hCMI := abs_condMutualInfo_le_rowSupport_mul_log_bdry_of_properRowStrip
    Ω hΩ A B C R hproper hRA hRB hRC
  have htri := abs_sub (mutualInformation Ω A B) (conditionalMutualInformation Ω A B C)
  linarith

theorem abs_tripartiteInfo_le_colSupport_compl_log_bdry_of_everyRow {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B C : Finset (Vertex L)) (S : Finset (Fin L))
    (hA : ((∀ i : Fin L, ∃ j, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → j ∈ S)))
    (hrowB : ∀ i : Fin L, ∃ j, (i, j) ∈ B)
    (hSB : ∀ i j : Fin L, (i, j) ∉ B → j ∈ S)
    (hrowC : ∀ i : Fin L, ∃ j, (i, j) ∈ C)
    (hSC : ∀ i j : Fin L, (i, j) ∉ C → j ∈ S) :
    |tripartiteInformation Ω A B C| ≤
      ((S.card : ℝ) * Real.log q) *
        (3 * boundary A + 2 * boundary B + 2 * boundary C) := by
  rw [tripartiteInformation_eq_mutualInformation_sub_conditionalMutualInformation]
  have hMI := abs_mutualInformation_le_colSupport_compl_log_add_bdry_of_everyRow
    Ω hΩ A B S hA hrowB hSB
  have hCMI := abs_condMutualInfo_le_colSupport_compl_log_bdry_of_everyRow_cond
    Ω hΩ A B C S hrowC hSC
  have htri := abs_sub (mutualInformation Ω A B) (conditionalMutualInformation Ω A B C)
  linarith

theorem abs_tripartiteInfo_le_rowSupport_compl_log_bdry_of_everyCol {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B C : Finset (Vertex L)) (R : Finset (Fin L))
    (hA : ((∀ j : Fin L, ∃ i, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → i ∈ R)))
    (hcolB : ∀ j : Fin L, ∃ i, (i, j) ∈ B)
    (hRB : ∀ i j : Fin L, (i, j) ∉ B → i ∈ R)
    (hcolC : ∀ j : Fin L, ∃ i, (i, j) ∈ C)
    (hRC : ∀ i j : Fin L, (i, j) ∉ C → i ∈ R) :
    |tripartiteInformation Ω A B C| ≤
      ((R.card : ℝ) * Real.log q) *
        (3 * boundary A + 2 * boundary B + 2 * boundary C) := by
  rw [tripartiteInformation_eq_mutualInformation_sub_conditionalMutualInformation]
  have hMI := abs_mutualInformation_le_rowSupport_compl_log_add_bdry_of_everyCol
    Ω hΩ A B R hA hcolB hRB
  have hCMI := abs_condMutualInfo_le_rowSupport_compl_log_bdry_of_everyCol_cond
    Ω hΩ A B C R hcolC hRC
  have htri := abs_sub (mutualInformation Ω A B) (conditionalMutualInformation Ω A B C)
  linarith

theorem tripartiteInformation_le_add_vonNeumannEntropy_union {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B C : Finset (Vertex L)) :
    tripartiteInformation Ω A B C ≤
      vonNeumannEntropy Ω A + vonNeumannEntropy Ω B +
        vonNeumannEntropy Ω C + vonNeumannEntropy Ω (A ∪ B ∪ C) := by
  rw [tripartiteInformation_eq_vonNeumannEntropy]
  have hAB : 0 ≤ vonNeumannEntropy Ω (A ∪ B) := vonNeumannEntropy_nonneg Ω hΩ (A ∪ B)
  have hAC : 0 ≤ vonNeumannEntropy Ω (A ∪ C) := vonNeumannEntropy_nonneg Ω hΩ (A ∪ C)
  have hBC : 0 ≤ vonNeumannEntropy Ω (B ∪ C) := vonNeumannEntropy_nonneg Ω hΩ (B ∪ C)
  linarith

theorem neg_tripartiteInformation_le_add_vonNeumannEntropy_pairwise_union {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B C : Finset (Vertex L)) :
    -tripartiteInformation Ω A B C ≤
      vonNeumannEntropy Ω (A ∪ B) + vonNeumannEntropy Ω (A ∪ C) +
        vonNeumannEntropy Ω (B ∪ C) := by
  rw [tripartiteInformation_eq_vonNeumannEntropy]
  have hA : 0 ≤ vonNeumannEntropy Ω A := vonNeumannEntropy_nonneg Ω hΩ A
  have hB : 0 ≤ vonNeumannEntropy Ω B := vonNeumannEntropy_nonneg Ω hΩ B
  have hC : 0 ≤ vonNeumannEntropy Ω C := vonNeumannEntropy_nonneg Ω hΩ C
  have hABC : 0 ≤ vonNeumannEntropy Ω (A ∪ B ∪ C) := vonNeumannEntropy_nonneg Ω hΩ (A ∪ B ∪ C)
  linarith

theorem vonNeumannEntropy_union₃_le_colSupport_mul_log_add_bdry_of_properColStrip {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B C : Finset (Vertex L)) (S : Finset (Fin L))
    (hproper : ∃ j₀ : Fin L, j₀ ∉ S)
    (hSA : ∀ i j : Fin L, (i, j) ∈ A → j ∈ S)
    (hSB : ∀ i j : Fin L, (i, j) ∈ B → j ∈ S)
    (hSC : ∀ i j : Fin L, (i, j) ∈ C → j ∈ S) :
    vonNeumannEntropy Ω (A ∪ B ∪ C) ≤
      ((S.card : ℝ) * Real.log q) * (boundary A + boundary B + boundary C) := by
  have hSAB : ∀ i j : Fin L, (i, j) ∈ A ∪ B → j ∈ S := by
    intro i j hij
    rcases Finset.mem_union.mp hij with hA | hB
    · exact hSA i j hA
    · exact hSB i j hB
  have h1 := vonNeumannEntropy_union_le_colSupport_mul_log_add_bdry_of_properColStrip
    Ω hΩ (A ∪ B) C S hproper hSAB hSC
  have hbu : boundary (A ∪ B) ≤ boundary A + boundary B := boundary_union_le A B
  have hS0 : 0 ≤ (S.card : ℝ) * Real.log q :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q)
  have h2 : ((S.card : ℝ) * Real.log q) * (boundary (A ∪ B) + boundary C) ≤
      ((S.card : ℝ) * Real.log q) * (boundary A + boundary B + boundary C) :=
    mul_le_mul_of_nonneg_left (by linarith) hS0
  linarith

theorem vonNeumannEntropy_union₃_le_rowSupport_mul_log_add_bdry_of_properRowStrip {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B C : Finset (Vertex L)) (R : Finset (Fin L))
    (hproper : ∃ i₀ : Fin L, i₀ ∉ R)
    (hRA : ∀ i j : Fin L, (i, j) ∈ A → i ∈ R)
    (hRB : ∀ i j : Fin L, (i, j) ∈ B → i ∈ R)
    (hRC : ∀ i j : Fin L, (i, j) ∈ C → i ∈ R) :
    vonNeumannEntropy Ω (A ∪ B ∪ C) ≤
      ((R.card : ℝ) * Real.log q) * (boundary A + boundary B + boundary C) := by
  have hRAB : ∀ i j : Fin L, (i, j) ∈ A ∪ B → i ∈ R := by
    intro i j hij
    rcases Finset.mem_union.mp hij with hA | hB
    · exact hRA i j hA
    · exact hRB i j hB
  have h1 := vonNeumannEntropy_union_le_rowSupport_mul_log_add_bdry_of_properRowStrip
    Ω hΩ (A ∪ B) C R hproper hRAB hRC
  have hbu : boundary (A ∪ B) ≤ boundary A + boundary B := boundary_union_le A B
  have hR0 : 0 ≤ (R.card : ℝ) * Real.log q :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q)
  have h2 : ((R.card : ℝ) * Real.log q) * (boundary (A ∪ B) + boundary C) ≤
      ((R.card : ℝ) * Real.log q) * (boundary A + boundary B + boundary C) :=
    mul_le_mul_of_nonneg_left (by linarith) hR0
  linarith

theorem vonNeumannEntropy_union₃_le_colSupport_compl_log_add_bdry_of_everyRow_right {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B C : Finset (Vertex L)) (S : Finset (Fin L))
    (hrowC : ∀ i : Fin L, ∃ j, (i, j) ∈ C)
    (hSC : ∀ i j : Fin L, (i, j) ∉ C → j ∈ S) :
    vonNeumannEntropy Ω (A ∪ B ∪ C) ≤
      ((S.card : ℝ) * Real.log q) * (boundary A + boundary B + boundary C) := by
  have h1 := vonNeumannEntropy_union_le_colSupport_compl_log_add_bdry_of_everyRow_right
    Ω hΩ (A ∪ B) C S hrowC hSC
  have hbu : boundary (A ∪ B) ≤ boundary A + boundary B := boundary_union_le A B
  have hS0 : 0 ≤ (S.card : ℝ) * Real.log q :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q)
  have h2 : ((S.card : ℝ) * Real.log q) * (boundary (A ∪ B) + boundary C) ≤
      ((S.card : ℝ) * Real.log q) * (boundary A + boundary B + boundary C) :=
    mul_le_mul_of_nonneg_left (by linarith) hS0
  linarith

theorem vonNeumannEntropy_union₃_le_rowSupport_compl_log_add_bdry_of_everyCol_right {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B C : Finset (Vertex L)) (R : Finset (Fin L))
    (hcolC : ∀ j : Fin L, ∃ i, (i, j) ∈ C)
    (hRC : ∀ i j : Fin L, (i, j) ∉ C → i ∈ R) :
    vonNeumannEntropy Ω (A ∪ B ∪ C) ≤
      ((R.card : ℝ) * Real.log q) * (boundary A + boundary B + boundary C) := by
  have h1 := vonNeumannEntropy_union_le_rowSupport_compl_log_add_bdry_of_everyCol_right
    Ω hΩ (A ∪ B) C R hcolC hRC
  have hbu : boundary (A ∪ B) ≤ boundary A + boundary B := boundary_union_le A B
  have hR0 : 0 ≤ (R.card : ℝ) * Real.log q :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q)
  have h2 : ((R.card : ℝ) * Real.log q) * (boundary (A ∪ B) + boundary C) ≤
      ((R.card : ℝ) * Real.log q) * (boundary A + boundary B + boundary C) :=
    mul_le_mul_of_nonneg_left (by linarith) hR0
  linarith

theorem tripartiteInfo_le_two_colSupport_mul_log_bdry_of_dichotomy_and_everyRow_cond {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B C : Finset (Vertex L)) (S : Finset (Fin L))
    (hA : ((∀ i : Fin L, ∃ j, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → j ∈ S)))
    (hB : ((∀ i : Fin L, ∃ j, (i, j) ∉ B) ∧ (∀ i j : Fin L, (i, j) ∈ B → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ B) ∧ (∀ i j : Fin L, (i, j) ∉ B → j ∈ S)))
    (hrowC : ∀ i : Fin L, ∃ j, (i, j) ∈ C)
    (hSC : ∀ i j : Fin L, (i, j) ∉ C → j ∈ S) :
    tripartiteInformation Ω A B C ≤
      2 * ((S.card : ℝ) * Real.log q) *
        (boundary A + boundary B + boundary C) := by
  have hP := tripartiteInformation_le_add_vonNeumannEntropy_union Ω hΩ A B C
  have hSA := vonNeumannEntropy_le_colSupport_mul_log_boundary_of_noFullRow_or_everyRow
    Ω hΩ A S hA
  have hSB := vonNeumannEntropy_le_colSupport_mul_log_boundary_of_noFullRow_or_everyRow
    Ω hΩ B S hB
  have hSC' := vonNeumannEntropy_le_colSupport_compl_mul_log_boundary_of_everyRow
    Ω hΩ C S hrowC hSC
  have hSABC := vonNeumannEntropy_union₃_le_colSupport_compl_log_add_bdry_of_everyRow_right
    Ω hΩ A B C S hrowC hSC
  linarith

theorem tripartiteInfo_le_two_rowSupport_mul_log_bdry_of_dichotomy_and_everyCol_cond {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B C : Finset (Vertex L)) (R : Finset (Fin L))
    (hA : ((∀ j : Fin L, ∃ i, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → i ∈ R)))
    (hB : ((∀ j : Fin L, ∃ i, (i, j) ∉ B) ∧ (∀ i j : Fin L, (i, j) ∈ B → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ B) ∧ (∀ i j : Fin L, (i, j) ∉ B → i ∈ R)))
    (hcolC : ∀ j : Fin L, ∃ i, (i, j) ∈ C)
    (hRC : ∀ i j : Fin L, (i, j) ∉ C → i ∈ R) :
    tripartiteInformation Ω A B C ≤
      2 * ((R.card : ℝ) * Real.log q) *
        (boundary A + boundary B + boundary C) := by
  have hP := tripartiteInformation_le_add_vonNeumannEntropy_union Ω hΩ A B C
  have hRA := vonNeumannEntropy_le_rowSupport_mul_log_boundary_of_noFullCol_or_everyCol
    Ω hΩ A R hA
  have hRB := vonNeumannEntropy_le_rowSupport_mul_log_boundary_of_noFullCol_or_everyCol
    Ω hΩ B R hB
  have hRC' := vonNeumannEntropy_le_rowSupport_compl_mul_log_boundary_of_everyCol
    Ω hΩ C R hcolC hRC
  have hRABC := vonNeumannEntropy_union₃_le_rowSupport_compl_log_add_bdry_of_everyCol_right
    Ω hΩ A B C R hcolC hRC
  linarith

theorem abs_tripartiteInfo_le_two_colSupport_mul_log_bdry_of_properColStrip {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B C : Finset (Vertex L)) (S : Finset (Fin L))
    (hproper : ∃ j₀ : Fin L, j₀ ∉ S)
    (hSA : ∀ i j : Fin L, (i, j) ∈ A → j ∈ S)
    (hSB : ∀ i j : Fin L, (i, j) ∈ B → j ∈ S)
    (hSC : ∀ i j : Fin L, (i, j) ∈ C → j ∈ S) :
    |tripartiteInformation Ω A B C| ≤
      2 * ((S.card : ℝ) * Real.log q) *
        (boundary A + boundary B + boundary C) := by
  have hP := tripartiteInformation_le_add_vonNeumannEntropy_union Ω hΩ A B C
  have hN := neg_tripartiteInformation_le_add_vonNeumannEntropy_pairwise_union Ω hΩ A B C
  have hA := vonNeumannEntropy_le_colSupport_mul_log_boundary_of_properColStrip
    Ω hΩ A S hproper hSA
  have hB := vonNeumannEntropy_le_colSupport_mul_log_boundary_of_properColStrip
    Ω hΩ B S hproper hSB
  have hC := vonNeumannEntropy_le_colSupport_mul_log_boundary_of_properColStrip
    Ω hΩ C S hproper hSC
  have hABC := vonNeumannEntropy_union₃_le_colSupport_mul_log_add_bdry_of_properColStrip
    Ω hΩ A B C S hproper hSA hSB hSC
  have hAB := vonNeumannEntropy_union_le_colSupport_mul_log_add_bdry_of_properColStrip
    Ω hΩ A B S hproper hSA hSB
  have hAC := vonNeumannEntropy_union_le_colSupport_mul_log_add_bdry_of_properColStrip
    Ω hΩ A C S hproper hSA hSC
  have hBC := vonNeumannEntropy_union_le_colSupport_mul_log_add_bdry_of_properColStrip
    Ω hΩ B C S hproper hSB hSC
  rw [abs_le]
  constructor <;> linarith

theorem abs_tripartiteInfo_le_two_rowSupport_mul_log_bdry_of_properRowStrip {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B C : Finset (Vertex L)) (R : Finset (Fin L))
    (hproper : ∃ i₀ : Fin L, i₀ ∉ R)
    (hRA : ∀ i j : Fin L, (i, j) ∈ A → i ∈ R)
    (hRB : ∀ i j : Fin L, (i, j) ∈ B → i ∈ R)
    (hRC : ∀ i j : Fin L, (i, j) ∈ C → i ∈ R) :
    |tripartiteInformation Ω A B C| ≤
      2 * ((R.card : ℝ) * Real.log q) *
        (boundary A + boundary B + boundary C) := by
  have hP := tripartiteInformation_le_add_vonNeumannEntropy_union Ω hΩ A B C
  have hN := neg_tripartiteInformation_le_add_vonNeumannEntropy_pairwise_union Ω hΩ A B C
  have hA := vonNeumannEntropy_le_rowSupport_mul_log_boundary_of_properRowStrip
    Ω hΩ A R hproper hRA
  have hB := vonNeumannEntropy_le_rowSupport_mul_log_boundary_of_properRowStrip
    Ω hΩ B R hproper hRB
  have hC := vonNeumannEntropy_le_rowSupport_mul_log_boundary_of_properRowStrip
    Ω hΩ C R hproper hRC
  have hABC := vonNeumannEntropy_union₃_le_rowSupport_mul_log_add_bdry_of_properRowStrip
    Ω hΩ A B C R hproper hRA hRB hRC
  have hAB := vonNeumannEntropy_union_le_rowSupport_mul_log_add_bdry_of_properRowStrip
    Ω hΩ A B R hproper hRA hRB
  have hAC := vonNeumannEntropy_union_le_rowSupport_mul_log_add_bdry_of_properRowStrip
    Ω hΩ A C R hproper hRA hRC
  have hBC := vonNeumannEntropy_union_le_rowSupport_mul_log_add_bdry_of_properRowStrip
    Ω hΩ B C R hproper hRB hRC
  rw [abs_le]
  constructor <;> linarith

theorem abs_tripartiteInfo_le_two_colSupport_compl_log_bdry_of_everyRow {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B C : Finset (Vertex L)) (S : Finset (Fin L))
    (hA : ((∀ i : Fin L, ∃ j, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → j ∈ S)))
    (hrowB : ∀ i : Fin L, ∃ j, (i, j) ∈ B)
    (hSB : ∀ i j : Fin L, (i, j) ∉ B → j ∈ S)
    (hrowC : ∀ i : Fin L, ∃ j, (i, j) ∈ C)
    (hSC : ∀ i j : Fin L, (i, j) ∉ C → j ∈ S) :
    |tripartiteInformation Ω A B C| ≤
      2 * ((S.card : ℝ) * Real.log q) *
        (boundary A + boundary B + boundary C) := by
  have hB : ((∀ i : Fin L, ∃ j, (i, j) ∉ B) ∧ (∀ i j : Fin L, (i, j) ∈ B → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ B) ∧ (∀ i j : Fin L, (i, j) ∉ B → j ∈ S)) :=
    Or.inr ⟨hrowB, hSB⟩
  have hupper := tripartiteInfo_le_two_colSupport_mul_log_bdry_of_dichotomy_and_everyRow_cond
    Ω hΩ A B C S hA hB hrowC hSC
  have hN := neg_tripartiteInformation_le_add_vonNeumannEntropy_pairwise_union Ω hΩ A B C
  have hAB := vonNeumannEntropy_union_le_colSupport_compl_log_add_bdry_of_everyRow_right
    Ω hΩ A B S hrowB hSB
  have hAC := vonNeumannEntropy_union_le_colSupport_compl_log_add_bdry_of_everyRow_right
    Ω hΩ A C S hrowC hSC
  have hBC := vonNeumannEntropy_union_le_colSupport_compl_log_add_bdry_of_everyRow_right
    Ω hΩ B C S hrowC hSC
  rw [abs_le]
  constructor <;> linarith

theorem abs_tripartiteInfo_le_two_rowSupport_compl_log_bdry_of_everyCol {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B C : Finset (Vertex L)) (R : Finset (Fin L))
    (hA : ((∀ j : Fin L, ∃ i, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → i ∈ R)))
    (hcolB : ∀ j : Fin L, ∃ i, (i, j) ∈ B)
    (hRB : ∀ i j : Fin L, (i, j) ∉ B → i ∈ R)
    (hcolC : ∀ j : Fin L, ∃ i, (i, j) ∈ C)
    (hRC : ∀ i j : Fin L, (i, j) ∉ C → i ∈ R) :
    |tripartiteInformation Ω A B C| ≤
      2 * ((R.card : ℝ) * Real.log q) *
        (boundary A + boundary B + boundary C) := by
  have hB : ((∀ j : Fin L, ∃ i, (i, j) ∉ B) ∧ (∀ i j : Fin L, (i, j) ∈ B → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ B) ∧ (∀ i j : Fin L, (i, j) ∉ B → i ∈ R)) :=
    Or.inr ⟨hcolB, hRB⟩
  have hupper := tripartiteInfo_le_two_rowSupport_mul_log_bdry_of_dichotomy_and_everyCol_cond
    Ω hΩ A B C R hA hB hcolC hRC
  have hN := neg_tripartiteInformation_le_add_vonNeumannEntropy_pairwise_union Ω hΩ A B C
  have hAB := vonNeumannEntropy_union_le_rowSupport_compl_log_add_bdry_of_everyCol_right
    Ω hΩ A B R hcolB hRB
  have hAC := vonNeumannEntropy_union_le_rowSupport_compl_log_add_bdry_of_everyCol_right
    Ω hΩ A C R hcolC hRC
  have hBC := vonNeumannEntropy_union_le_rowSupport_compl_log_add_bdry_of_everyCol_right
    Ω hΩ B C R hcolC hRC
  rw [abs_le]
  constructor <;> linarith

theorem card_le_min_colSupport_rowSupport_mul_boundary_of_properBox
    (A : Finset (Vertex L)) (S R : Finset (Fin L))
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S)
    (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hSA : ∀ i j : Fin L, (i, j) ∈ A → j ∈ S)
    (hRA : ∀ i j : Fin L, (i, j) ∈ A → i ∈ R) :
    (A.card : ℝ) ≤ min (S.card : ℝ) (R.card : ℝ) * boundary A := by
  rcases le_total (S.card : ℝ) (R.card : ℝ) with hSR | hRS
  · rw [min_eq_left hSR]
    exact card_le_colSupport_mul_boundary_of_properColStrip A S hproperS hSA
  · rw [min_eq_right hRS]
    exact card_le_rowSupport_mul_boundary_of_properRowStrip A R hproperR hRA

theorem vonNeumannEntropy_le_min_colSupport_rowSupport_mul_log_bdry_of_properBox {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A : Finset (Vertex L)) (S R : Finset (Fin L))
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S)
    (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hSA : ∀ i j : Fin L, (i, j) ∈ A → j ∈ S)
    (hRA : ∀ i j : Fin L, (i, j) ∈ A → i ∈ R) :
    vonNeumannEntropy Ω A ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) * boundary A := by
  rcases le_total (S.card : ℝ) (R.card : ℝ) with hSR | hRS
  · rw [min_eq_left hSR]
    exact vonNeumannEntropy_le_colSupport_mul_log_boundary_of_properColStrip
      Ω hΩ A S hproperS hSA
  · rw [min_eq_right hRS]
    exact vonNeumannEntropy_le_rowSupport_mul_log_boundary_of_properRowStrip
      Ω hΩ A R hproperR hRA

theorem vonNeumannEntropy_union_le_min_colSupport_rowSupport_log_add_bdry_of_properBox {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B : Finset (Vertex L)) (S R : Finset (Fin L))
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S)
    (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hSA : ∀ i j : Fin L, (i, j) ∈ A → j ∈ S)
    (hSB : ∀ i j : Fin L, (i, j) ∈ B → j ∈ S)
    (hRA : ∀ i j : Fin L, (i, j) ∈ A → i ∈ R)
    (hRB : ∀ i j : Fin L, (i, j) ∈ B → i ∈ R) :
    vonNeumannEntropy Ω (A ∪ B) ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) * (boundary A + boundary B) := by
  rcases le_total (S.card : ℝ) (R.card : ℝ) with hSR | hRS
  · rw [min_eq_left hSR]
    exact vonNeumannEntropy_union_le_colSupport_mul_log_add_bdry_of_properColStrip
      Ω hΩ A B S hproperS hSA hSB
  · rw [min_eq_right hRS]
    exact vonNeumannEntropy_union_le_rowSupport_mul_log_add_bdry_of_properRowStrip
      Ω hΩ A B R hproperR hRA hRB

theorem abs_conditionalEntropy_le_min_colSupport_rowSupport_log_add_bdry_of_properBox {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B : Finset (Vertex L)) (S R : Finset (Fin L))
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S)
    (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hSA : ∀ i j : Fin L, (i, j) ∈ A → j ∈ S)
    (hSB : ∀ i j : Fin L, (i, j) ∈ B → j ∈ S)
    (hRA : ∀ i j : Fin L, (i, j) ∈ A → i ∈ R)
    (hRB : ∀ i j : Fin L, (i, j) ∈ B → i ∈ R) :
    |conditionalEntropy Ω A B| ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) * (boundary A + boundary B) := by
  rcases le_total (S.card : ℝ) (R.card : ℝ) with hSR | hRS
  · rw [min_eq_left hSR]
    exact abs_conditionalEntropy_le_colSupport_mul_log_add_bdry_of_properColStrip
      Ω hΩ A B S hproperS hSA hSB
  · rw [min_eq_right hRS]
    exact abs_conditionalEntropy_le_rowSupport_mul_log_add_bdry_of_properRowStrip
      Ω hΩ A B R hproperR hRA hRB

theorem abs_mutualInformation_le_min_colSupport_rowSupport_log_add_bdry_of_properBox {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B : Finset (Vertex L)) (S R : Finset (Fin L))
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S)
    (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hSA : ∀ i j : Fin L, (i, j) ∈ A → j ∈ S)
    (hSB : ∀ i j : Fin L, (i, j) ∈ B → j ∈ S)
    (hRA : ∀ i j : Fin L, (i, j) ∈ A → i ∈ R)
    (hRB : ∀ i j : Fin L, (i, j) ∈ B → i ∈ R) :
    |mutualInformation Ω A B| ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) * (boundary A + boundary B) := by
  rcases le_total (S.card : ℝ) (R.card : ℝ) with hSR | hRS
  · rw [min_eq_left hSR]
    exact abs_mutualInformation_le_colSupport_mul_log_add_bdry_of_properColStrip
      Ω hΩ A B S hproperS hSA hSB
  · rw [min_eq_right hRS]
    exact abs_mutualInformation_le_rowSupport_mul_log_add_bdry_of_properRowStrip
      Ω hΩ A B R hproperR hRA hRB

theorem vonNeumannEntropy_union₃_le_min_colSupport_rowSupport_log_add_bdry_of_properBox {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B C : Finset (Vertex L)) (S R : Finset (Fin L))
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S)
    (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hSA : ∀ i j : Fin L, (i, j) ∈ A → j ∈ S)
    (hSB : ∀ i j : Fin L, (i, j) ∈ B → j ∈ S)
    (hSC : ∀ i j : Fin L, (i, j) ∈ C → j ∈ S)
    (hRA : ∀ i j : Fin L, (i, j) ∈ A → i ∈ R)
    (hRB : ∀ i j : Fin L, (i, j) ∈ B → i ∈ R)
    (hRC : ∀ i j : Fin L, (i, j) ∈ C → i ∈ R) :
    vonNeumannEntropy Ω (A ∪ B ∪ C) ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (boundary A + boundary B + boundary C) := by
  rcases le_total (S.card : ℝ) (R.card : ℝ) with hSR | hRS
  · rw [min_eq_left hSR]
    exact vonNeumannEntropy_union₃_le_colSupport_mul_log_add_bdry_of_properColStrip
      Ω hΩ A B C S hproperS hSA hSB hSC
  · rw [min_eq_right hRS]
    exact vonNeumannEntropy_union₃_le_rowSupport_mul_log_add_bdry_of_properRowStrip
      Ω hΩ A B C R hproperR hRA hRB hRC

theorem abs_condMutualInfo_le_min_colSupport_rowSupport_log_bdry_of_properBox {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B C : Finset (Vertex L)) (S R : Finset (Fin L))
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S)
    (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hSA : ∀ i j : Fin L, (i, j) ∈ A → j ∈ S)
    (hSB : ∀ i j : Fin L, (i, j) ∈ B → j ∈ S)
    (hSC : ∀ i j : Fin L, (i, j) ∈ C → j ∈ S)
    (hRA : ∀ i j : Fin L, (i, j) ∈ A → i ∈ R)
    (hRB : ∀ i j : Fin L, (i, j) ∈ B → i ∈ R)
    (hRC : ∀ i j : Fin L, (i, j) ∈ C → i ∈ R) :
    |conditionalMutualInformation Ω A B C| ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (2 * boundary A + boundary B + 2 * boundary C) := by
  rcases le_total (S.card : ℝ) (R.card : ℝ) with hSR | hRS
  · rw [min_eq_left hSR]
    exact abs_condMutualInfo_le_colSupport_mul_log_bdry_of_properColStrip
      Ω hΩ A B C S hproperS hSA hSB hSC
  · rw [min_eq_right hRS]
    exact abs_condMutualInfo_le_rowSupport_mul_log_bdry_of_properRowStrip
      Ω hΩ A B C R hproperR hRA hRB hRC

theorem abs_tripartiteInfo_le_two_min_colSupport_rowSupport_log_bdry_of_properBox {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B C : Finset (Vertex L)) (S R : Finset (Fin L))
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S)
    (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hSA : ∀ i j : Fin L, (i, j) ∈ A → j ∈ S)
    (hSB : ∀ i j : Fin L, (i, j) ∈ B → j ∈ S)
    (hSC : ∀ i j : Fin L, (i, j) ∈ C → j ∈ S)
    (hRA : ∀ i j : Fin L, (i, j) ∈ A → i ∈ R)
    (hRB : ∀ i j : Fin L, (i, j) ∈ B → i ∈ R)
    (hRC : ∀ i j : Fin L, (i, j) ∈ C → i ∈ R) :
    |tripartiteInformation Ω A B C| ≤
      2 * (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (boundary A + boundary B + boundary C) := by
  rcases le_total (S.card : ℝ) (R.card : ℝ) with hSR | hRS
  · rw [min_eq_left hSR]
    exact abs_tripartiteInfo_le_two_colSupport_mul_log_bdry_of_properColStrip
      Ω hΩ A B C S hproperS hSA hSB hSC
  · rw [min_eq_right hRS]
    exact abs_tripartiteInfo_le_two_rowSupport_mul_log_bdry_of_properRowStrip
      Ω hΩ A B C R hproperR hRA hRB hRC

theorem vonNeumannEntropy_le_min_colSupport_rowSupport_compl_log_bdry_of_everyLine {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A : Finset (Vertex L)) (S R : Finset (Fin L))
    (hrowA : ∀ i : Fin L, ∃ j, (i, j) ∈ A)
    (hcolA : ∀ j : Fin L, ∃ i, (i, j) ∈ A)
    (hSA : ∀ i j : Fin L, (i, j) ∉ A → j ∈ S)
    (hRA : ∀ i j : Fin L, (i, j) ∉ A → i ∈ R) :
    vonNeumannEntropy Ω A ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) * boundary A := by
  rcases le_total (S.card : ℝ) (R.card : ℝ) with hSR | hRS
  · rw [min_eq_left hSR]
    exact vonNeumannEntropy_le_colSupport_compl_mul_log_boundary_of_everyRow
      Ω hΩ A S hrowA hSA
  · rw [min_eq_right hRS]
    exact vonNeumannEntropy_le_rowSupport_compl_mul_log_boundary_of_everyCol
      Ω hΩ A R hcolA hRA

theorem vonNeumannEntropy_union_le_min_colSupport_rowSupport_compl_log_bdry_of_everyLine
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B : Finset (Vertex L)) (S R : Finset (Fin L))
    (hrowB : ∀ i : Fin L, ∃ j, (i, j) ∈ B)
    (hcolB : ∀ j : Fin L, ∃ i, (i, j) ∈ B)
    (hSB : ∀ i j : Fin L, (i, j) ∉ B → j ∈ S)
    (hRB : ∀ i j : Fin L, (i, j) ∉ B → i ∈ R) :
    vonNeumannEntropy Ω (A ∪ B) ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) * (boundary A + boundary B) := by
  rcases le_total (S.card : ℝ) (R.card : ℝ) with hSR | hRS
  · rw [min_eq_left hSR]
    exact vonNeumannEntropy_union_le_colSupport_compl_log_add_bdry_of_everyRow_right
      Ω hΩ A B S hrowB hSB
  · rw [min_eq_right hRS]
    exact vonNeumannEntropy_union_le_rowSupport_compl_log_add_bdry_of_everyCol_right
      Ω hΩ A B R hcolB hRB

theorem abs_conditionalEntropy_le_min_colSupport_rowSupport_compl_log_bdry_of_everyLine {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B : Finset (Vertex L)) (S R : Finset (Fin L))
    (hrowB : ∀ i : Fin L, ∃ j, (i, j) ∈ B)
    (hcolB : ∀ j : Fin L, ∃ i, (i, j) ∈ B)
    (hSB : ∀ i j : Fin L, (i, j) ∉ B → j ∈ S)
    (hRB : ∀ i j : Fin L, (i, j) ∉ B → i ∈ R) :
    |conditionalEntropy Ω A B| ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) * (boundary A + boundary B) := by
  rcases le_total (S.card : ℝ) (R.card : ℝ) with hSR | hRS
  · rw [min_eq_left hSR]
    exact abs_conditionalEntropy_le_colSupport_compl_mul_log_add_boundary_of_everyRow
      Ω hΩ A B S hrowB hSB
  · rw [min_eq_right hRS]
    exact abs_conditionalEntropy_le_rowSupport_compl_mul_log_add_boundary_of_everyCol
      Ω hΩ A B R hcolB hRB

theorem vonNeumannEntropy_union₃_le_min_colSupport_rowSupport_compl_log_bdry_of_everyLine
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B C : Finset (Vertex L)) (S R : Finset (Fin L))
    (hrowC : ∀ i : Fin L, ∃ j, (i, j) ∈ C)
    (hcolC : ∀ j : Fin L, ∃ i, (i, j) ∈ C)
    (hSC : ∀ i j : Fin L, (i, j) ∉ C → j ∈ S)
    (hRC : ∀ i j : Fin L, (i, j) ∉ C → i ∈ R) :
    vonNeumannEntropy Ω (A ∪ B ∪ C) ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (boundary A + boundary B + boundary C) := by
  rcases le_total (S.card : ℝ) (R.card : ℝ) with hSR | hRS
  · rw [min_eq_left hSR]
    exact vonNeumannEntropy_union₃_le_colSupport_compl_log_add_bdry_of_everyRow_right
      Ω hΩ A B C S hrowC hSC
  · rw [min_eq_right hRS]
    exact vonNeumannEntropy_union₃_le_rowSupport_compl_log_add_bdry_of_everyCol_right
      Ω hΩ A B C R hcolC hRC

theorem abs_condMutualInfo_le_min_colSupport_rowSupport_compl_log_bdry_of_everyLine_cond
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B C : Finset (Vertex L)) (S R : Finset (Fin L))
    (hrowC : ∀ i : Fin L, ∃ j, (i, j) ∈ C)
    (hcolC : ∀ j : Fin L, ∃ i, (i, j) ∈ C)
    (hSC : ∀ i j : Fin L, (i, j) ∉ C → j ∈ S)
    (hRC : ∀ i j : Fin L, (i, j) ∉ C → i ∈ R) :
    |conditionalMutualInformation Ω A B C| ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (2 * boundary A + boundary B + 2 * boundary C) := by
  rcases le_total (S.card : ℝ) (R.card : ℝ) with hSR | hRS
  · rw [min_eq_left hSR]
    exact abs_condMutualInfo_le_colSupport_compl_log_bdry_of_everyRow_cond
      Ω hΩ A B C S hrowC hSC
  · rw [min_eq_right hRS]
    exact abs_condMutualInfo_le_rowSupport_compl_log_bdry_of_everyCol_cond
      Ω hΩ A B C R hcolC hRC

theorem abs_tripartiteInfo_le_two_min_colSupport_rowSupport_compl_log_bdry_of_everyLine {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B C : Finset (Vertex L)) (S R : Finset (Fin L))
    (hAS : ((∀ i : Fin L, ∃ j, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → j ∈ S)))
    (hAR : ((∀ j : Fin L, ∃ i, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → i ∈ R)))
    (hrowB : ∀ i : Fin L, ∃ j, (i, j) ∈ B)
    (hcolB : ∀ j : Fin L, ∃ i, (i, j) ∈ B)
    (hSB : ∀ i j : Fin L, (i, j) ∉ B → j ∈ S)
    (hRB : ∀ i j : Fin L, (i, j) ∉ B → i ∈ R)
    (hrowC : ∀ i : Fin L, ∃ j, (i, j) ∈ C)
    (hcolC : ∀ j : Fin L, ∃ i, (i, j) ∈ C)
    (hSC : ∀ i j : Fin L, (i, j) ∉ C → j ∈ S)
    (hRC : ∀ i j : Fin L, (i, j) ∉ C → i ∈ R) :
    |tripartiteInformation Ω A B C| ≤
      2 * (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (boundary A + boundary B + boundary C) := by
  rcases le_total (S.card : ℝ) (R.card : ℝ) with hSR | hRS
  · rw [min_eq_left hSR]
    exact abs_tripartiteInfo_le_two_colSupport_compl_log_bdry_of_everyRow
      Ω hΩ A B C S hAS hrowB hSB hrowC hSC
  · rw [min_eq_right hRS]
    exact abs_tripartiteInfo_le_two_rowSupport_compl_log_bdry_of_everyCol
      Ω hΩ A B C R hAR hcolB hRB hcolC hRC

theorem min_card_le_min_colSupport_rowSupport_mul_boundary_of_dichotomy (A : Finset (Vertex L))
    (S R : Finset (Fin L))
    (hAS : ((∀ i : Fin L, ∃ j, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → j ∈ S)))
    (hAR : ((∀ j : Fin L, ∃ i, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → i ∈ R))) :
    (min A.card Aᶜ.card : ℝ) ≤ min (S.card : ℝ) (R.card : ℝ) * boundary A := by
  rcases le_total (S.card : ℝ) (R.card : ℝ) with hSR | hRS
  · rw [min_eq_left hSR]
    exact min_card_le_colSupport_mul_boundary_of_noFullRow_or_everyRow A S hAS
  · rw [min_eq_right hRS]
    exact min_card_le_rowSupport_mul_boundary_of_noFullCol_or_everyCol A R hAR

theorem vonNeumannEntropy_le_min_colSupport_rowSupport_mul_log_bdry_of_dichotomy {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A : Finset (Vertex L)) (S R : Finset (Fin L))
    (hAS : ((∀ i : Fin L, ∃ j, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → j ∈ S)))
    (hAR : ((∀ j : Fin L, ∃ i, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → i ∈ R))) :
    vonNeumannEntropy Ω A ≤ (min (S.card : ℝ) (R.card : ℝ) * Real.log q) * boundary A := by
  rcases le_total (S.card : ℝ) (R.card : ℝ) with hSR | hRS
  · rw [min_eq_left hSR]
    exact vonNeumannEntropy_le_colSupport_mul_log_boundary_of_noFullRow_or_everyRow Ω hΩ A S hAS
  · rw [min_eq_right hRS]
    exact vonNeumannEntropy_le_rowSupport_mul_log_boundary_of_noFullCol_or_everyCol Ω hΩ A R hAR

theorem mutualInfo_compl_right_le_two_min_colSupport_rowSupport_log_bdry_of_dichotomy {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A : Finset (Vertex L)) (S R : Finset (Fin L))
    (hAS : ((∀ i : Fin L, ∃ j, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → j ∈ S)))
    (hAR : ((∀ j : Fin L, ∃ i, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → i ∈ R))) :
    mutualInformation Ω A Aᶜ ≤
      (2 * min (S.card : ℝ) (R.card : ℝ) * Real.log q) * boundary A := by
  rcases le_total (S.card : ℝ) (R.card : ℝ) with hSR | hRS
  · rw [min_eq_left hSR]
    exact mutualInformation_compl_right_le_two_colSupport_log_bdry_of_noFullRow_or_everyRow
      Ω hΩ A S hAS
  · rw [min_eq_right hRS]
    exact mutualInformation_compl_right_le_two_rowSupport_log_bdry_of_noFullCol_or_everyCol
      Ω hΩ A R hAR

theorem abs_condEntropy_compl_right_le_min_colSupport_rowSupport_log_bdry_of_dichotomy {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A : Finset (Vertex L)) (S R : Finset (Fin L))
    (hAS : ((∀ i : Fin L, ∃ j, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → j ∈ S)))
    (hAR : ((∀ j : Fin L, ∃ i, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → i ∈ R))) :
    |conditionalEntropy Ω A Aᶜ| ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) * boundary A := by
  rcases le_total (S.card : ℝ) (R.card : ℝ) with hSR | hRS
  · rw [min_eq_left hSR]
    exact abs_condEntropy_compl_right_le_colSupport_log_bdry_of_noFullRow_or_everyRow Ω hΩ A S hAS
  · rw [min_eq_right hRS]
    exact abs_condEntropy_compl_right_le_rowSupport_log_bdry_of_noFullCol_or_everyCol Ω hΩ A R hAR

theorem neg_conditionalEntropy_le_min_colSupport_rowSupport_mul_log_bdry_of_dichotomy {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B : Finset (Vertex L)) (S R : Finset (Fin L))
    (hBS : ((∀ i : Fin L, ∃ j, (i, j) ∉ B) ∧ (∀ i j : Fin L, (i, j) ∈ B → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ B) ∧ (∀ i j : Fin L, (i, j) ∉ B → j ∈ S)))
    (hBR : ((∀ j : Fin L, ∃ i, (i, j) ∉ B) ∧ (∀ i j : Fin L, (i, j) ∈ B → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ B) ∧ (∀ i j : Fin L, (i, j) ∉ B → i ∈ R))) :
    -conditionalEntropy Ω A B ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) * boundary B := by
  rcases le_total (S.card : ℝ) (R.card : ℝ) with hSR | hRS
  · rw [min_eq_left hSR]
    exact neg_conditionalEntropy_le_colSupport_mul_log_bdry_of_noFullRow_or_everyRow Ω hΩ A B S hBS
  · rw [min_eq_right hRS]
    exact neg_conditionalEntropy_le_rowSupport_mul_log_bdry_of_noFullCol_or_everyCol Ω hΩ A B R hBR

theorem mutualInformation_le_min_colSupport_rowSupport_log_add_bdry_of_dichotomy {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B : Finset (Vertex L)) (S R : Finset (Fin L))
    (hAS : ((∀ i : Fin L, ∃ j, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → j ∈ S)))
    (hAR : ((∀ j : Fin L, ∃ i, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → i ∈ R)))
    (hBS : ((∀ i : Fin L, ∃ j, (i, j) ∉ B) ∧ (∀ i j : Fin L, (i, j) ∈ B → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ B) ∧ (∀ i j : Fin L, (i, j) ∉ B → j ∈ S)))
    (hBR : ((∀ j : Fin L, ∃ i, (i, j) ∉ B) ∧ (∀ i j : Fin L, (i, j) ∈ B → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ B) ∧ (∀ i j : Fin L, (i, j) ∉ B → i ∈ R))) :
    mutualInformation Ω A B ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) * (boundary A + boundary B) := by
  rcases le_total (S.card : ℝ) (R.card : ℝ) with hSR | hRS
  · rw [min_eq_left hSR]
    exact mutualInformation_le_colSupport_mul_log_add_bdry_of_noFullRow_or_everyRow
      Ω hΩ A B S hAS hBS
  · rw [min_eq_right hRS]
    exact mutualInformation_le_rowSupport_mul_log_add_bdry_of_noFullCol_or_everyCol
      Ω hΩ A B R hAR hBR

theorem mutualInformation_le_add_min_colSupport_rowSupport_log_bdry_of_dichotomy {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B : Finset (Vertex L))
    (SA RA SB RB : Finset (Fin L))
    (hAS : ((∀ i : Fin L, ∃ j, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → j ∈ SA)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → j ∈ SA)))
    (hAR : ((∀ j : Fin L, ∃ i, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → i ∈ RA)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → i ∈ RA)))
    (hBS : ((∀ i : Fin L, ∃ j, (i, j) ∉ B) ∧ (∀ i j : Fin L, (i, j) ∈ B → j ∈ SB)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ B) ∧ (∀ i j : Fin L, (i, j) ∉ B → j ∈ SB)))
    (hBR : ((∀ j : Fin L, ∃ i, (i, j) ∉ B) ∧ (∀ i j : Fin L, (i, j) ∈ B → i ∈ RB)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ B) ∧ (∀ i j : Fin L, (i, j) ∉ B → i ∈ RB))) :
    mutualInformation Ω A B ≤
      (min (SA.card : ℝ) (RA.card : ℝ) * Real.log q) * boundary A +
        (min (SB.card : ℝ) (RB.card : ℝ) * Real.log q) * boundary B := by
  linarith [mutualInformation_le_add_vonNeumannEntropy Ω hΩ A B,
    vonNeumannEntropy_le_min_colSupport_rowSupport_mul_log_bdry_of_dichotomy
      Ω hΩ A SA RA hAS hAR,
    vonNeumannEntropy_le_min_colSupport_rowSupport_mul_log_bdry_of_dichotomy
      Ω hΩ B SB RB hBS hBR]

theorem condMutualInfo_compl_union_le_add_min_colSupport_rowSupport_log_bdry_of_dichotomy
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1) {A B : Finset (Vertex L)} (hAB : Disjoint A B)
    (SA RA SB RB : Finset (Fin L))
    (hAS : ((∀ i : Fin L, ∃ j, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → j ∈ SA)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → j ∈ SA)))
    (hAR : ((∀ j : Fin L, ∃ i, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → i ∈ RA)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → i ∈ RA)))
    (hBS : ((∀ i : Fin L, ∃ j, (i, j) ∉ B) ∧ (∀ i j : Fin L, (i, j) ∈ B → j ∈ SB)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ B) ∧ (∀ i j : Fin L, (i, j) ∉ B → j ∈ SB)))
    (hBR : ((∀ j : Fin L, ∃ i, (i, j) ∉ B) ∧ (∀ i j : Fin L, (i, j) ∈ B → i ∈ RB)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ B) ∧ (∀ i j : Fin L, (i, j) ∉ B → i ∈ RB))) :
    conditionalMutualInformation Ω A B (A ∪ B)ᶜ ≤
      (min (SA.card : ℝ) (RA.card : ℝ) * Real.log q) * boundary A +
        (min (SB.card : ℝ) (RB.card : ℝ) * Real.log q) * boundary B := by
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation Ω hΩ hAB]
  exact mutualInformation_le_add_min_colSupport_rowSupport_log_bdry_of_dichotomy
    Ω hΩ A B SA RA SB RB hAS hAR hBS hBR

theorem abs_mutualInformation_le_min_colSupport_rowSupport_compl_log_bdry_of_everyLine {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B : Finset (Vertex L)) (S R : Finset (Fin L))
    (hAS : ((∀ i : Fin L, ∃ j, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → j ∈ S)))
    (hAR : ((∀ j : Fin L, ∃ i, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → i ∈ R)))
    (hrowB : ∀ i : Fin L, ∃ j, (i, j) ∈ B)
    (hcolB : ∀ j : Fin L, ∃ i, (i, j) ∈ B)
    (hSB : ∀ i j : Fin L, (i, j) ∉ B → j ∈ S)
    (hRB : ∀ i j : Fin L, (i, j) ∉ B → i ∈ R) :
    |mutualInformation Ω A B| ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) * (boundary A + boundary B) := by
  rcases le_total (S.card : ℝ) (R.card : ℝ) with hSR | hRS
  · rw [min_eq_left hSR]
    exact abs_mutualInformation_le_colSupport_compl_log_add_bdry_of_everyRow
      Ω hΩ A B S hAS hrowB hSB
  · rw [min_eq_right hRS]
    exact abs_mutualInformation_le_rowSupport_compl_log_add_bdry_of_everyCol
      Ω hΩ A B R hAR hcolB hRB

theorem abs_mutualInfo_union_right_le_min_colSupport_rowSupport_log_bdry_of_properBox {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B C : Finset (Vertex L)) (S R : Finset (Fin L))
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hSA : ∀ i j : Fin L, (i, j) ∈ A → j ∈ S)
    (hRA : ∀ i j : Fin L, (i, j) ∈ A → i ∈ R)
    (hSB : ∀ i j : Fin L, (i, j) ∈ B → j ∈ S)
    (hRB : ∀ i j : Fin L, (i, j) ∈ B → i ∈ R)
    (hSC : ∀ i j : Fin L, (i, j) ∈ C → j ∈ S)
    (hRC : ∀ i j : Fin L, (i, j) ∈ C → i ∈ R) :
    |mutualInformation Ω A (B ∪ C)| ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (boundary A + boundary B + boundary C) := by
  rcases le_total (S.card : ℝ) (R.card : ℝ) with hSR | hRS
  · rw [min_eq_left hSR]
    exact abs_mutualInfo_union_right_le_colSupport_log_bdry_of_properColStrip
      Ω hΩ A B C S hproperS hSA hSB hSC
  · rw [min_eq_right hRS]
    exact abs_mutualInfo_union_right_le_rowSupport_log_bdry_of_properRowStrip
      Ω hΩ A B C R hproperR hRA hRB hRC

theorem tripartiteInfo_le_min_colSupport_rowSupport_log_bdry_of_everyLine_cond {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B C : Finset (Vertex L)) (S R : Finset (Fin L))
    (hAS : ((∀ i : Fin L, ∃ j, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → j ∈ S)))
    (hAR : ((∀ j : Fin L, ∃ i, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → i ∈ R)))
    (hBS : ((∀ i : Fin L, ∃ j, (i, j) ∉ B) ∧ (∀ i j : Fin L, (i, j) ∈ B → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ B) ∧ (∀ i j : Fin L, (i, j) ∉ B → j ∈ S)))
    (hBR : ((∀ j : Fin L, ∃ i, (i, j) ∉ B) ∧ (∀ i j : Fin L, (i, j) ∈ B → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ B) ∧ (∀ i j : Fin L, (i, j) ∉ B → i ∈ R)))
    (hrowC : ∀ i : Fin L, ∃ j, (i, j) ∈ C)
    (hcolC : ∀ j : Fin L, ∃ i, (i, j) ∈ C)
    (hSC : ∀ i j : Fin L, (i, j) ∉ C → j ∈ S)
    (hRC : ∀ i j : Fin L, (i, j) ∉ C → i ∈ R) :
    tripartiteInformation Ω A B C ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (3 * boundary A + 2 * boundary B + 2 * boundary C) := by
  rcases le_total (S.card : ℝ) (R.card : ℝ) with hSR | hRS
  · rw [min_eq_left hSR]
    exact tripartiteInfo_le_colSupport_mul_log_bdry_of_dichotomy_and_everyRow_cond
      Ω hΩ A B C S hAS hBS hrowC hSC
  · rw [min_eq_right hRS]
    exact tripartiteInfo_le_rowSupport_mul_log_bdry_of_dichotomy_and_everyCol_cond
      Ω hΩ A B C R hAR hBR hcolC hRC

theorem tripartiteInfo_le_two_min_colSupport_rowSupport_log_bdry_of_everyLine_cond {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B C : Finset (Vertex L)) (S R : Finset (Fin L))
    (hAS : ((∀ i : Fin L, ∃ j, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → j ∈ S)))
    (hAR : ((∀ j : Fin L, ∃ i, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → i ∈ R)))
    (hBS : ((∀ i : Fin L, ∃ j, (i, j) ∉ B) ∧ (∀ i j : Fin L, (i, j) ∈ B → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ B) ∧ (∀ i j : Fin L, (i, j) ∉ B → j ∈ S)))
    (hBR : ((∀ j : Fin L, ∃ i, (i, j) ∉ B) ∧ (∀ i j : Fin L, (i, j) ∈ B → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ B) ∧ (∀ i j : Fin L, (i, j) ∉ B → i ∈ R)))
    (hrowC : ∀ i : Fin L, ∃ j, (i, j) ∈ C)
    (hcolC : ∀ j : Fin L, ∃ i, (i, j) ∈ C)
    (hSC : ∀ i j : Fin L, (i, j) ∉ C → j ∈ S)
    (hRC : ∀ i j : Fin L, (i, j) ∉ C → i ∈ R) :
    tripartiteInformation Ω A B C ≤
      2 * (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (boundary A + boundary B + boundary C) := by
  rcases le_total (S.card : ℝ) (R.card : ℝ) with hSR | hRS
  · rw [min_eq_left hSR]
    exact tripartiteInfo_le_two_colSupport_mul_log_bdry_of_dichotomy_and_everyRow_cond
      Ω hΩ A B C S hAS hBS hrowC hSC
  · rw [min_eq_right hRS]
    exact tripartiteInfo_le_two_rowSupport_mul_log_bdry_of_dichotomy_and_everyCol_cond
      Ω hΩ A B C R hAR hBR hcolC hRC

theorem conditionalMutualInformation_le_add_vonNeumannEntropy_union {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B C : Finset (Vertex L)) :
    conditionalMutualInformation Ω A B C ≤
      vonNeumannEntropy Ω (A ∪ C) + vonNeumannEntropy Ω (B ∪ C) := by
  rw [conditionalMutualInformation_eq_vonNeumannEntropy]
  have hABC := vonNeumannEntropy_nonneg Ω hΩ (A ∪ B ∪ C)
  have hC := vonNeumannEntropy_nonneg Ω hΩ C
  linarith

theorem neg_conditionalMutualInformation_le_add_vonNeumannEntropy_union₃ {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B C : Finset (Vertex L)) :
    -conditionalMutualInformation Ω A B C ≤
      vonNeumannEntropy Ω (A ∪ B ∪ C) + vonNeumannEntropy Ω C := by
  rw [conditionalMutualInformation_eq_vonNeumannEntropy]
  have hAC := vonNeumannEntropy_nonneg Ω hΩ (A ∪ C)
  have hBC := vonNeumannEntropy_nonneg Ω hΩ (B ∪ C)
  linarith

theorem abs_condMutualInfo_le_symm_min_colSupport_rowSupport_log_bdry_of_properBox {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B C : Finset (Vertex L)) (S R : Finset (Fin L))
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hSA : ∀ i j : Fin L, (i, j) ∈ A → j ∈ S)
    (hRA : ∀ i j : Fin L, (i, j) ∈ A → i ∈ R)
    (hSB : ∀ i j : Fin L, (i, j) ∈ B → j ∈ S)
    (hRB : ∀ i j : Fin L, (i, j) ∈ B → i ∈ R)
    (hSC : ∀ i j : Fin L, (i, j) ∈ C → j ∈ S)
    (hRC : ∀ i j : Fin L, (i, j) ∈ C → i ∈ R) :
    |conditionalMutualInformation Ω A B C| ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (boundary A + boundary B + 2 * boundary C) := by
  have hP := conditionalMutualInformation_le_add_vonNeumannEntropy_union Ω hΩ A B C
  have hN := neg_conditionalMutualInformation_le_add_vonNeumannEntropy_union₃ Ω hΩ A B C
  have hAC := vonNeumannEntropy_union_le_min_colSupport_rowSupport_log_add_bdry_of_properBox
    Ω hΩ A C S R hproperS hproperR hSA hSC hRA hRC
  have hBC := vonNeumannEntropy_union_le_min_colSupport_rowSupport_log_add_bdry_of_properBox
    Ω hΩ B C S R hproperS hproperR hSB hSC hRB hRC
  have hABC := vonNeumannEntropy_union₃_le_min_colSupport_rowSupport_log_add_bdry_of_properBox
    Ω hΩ A B C S R hproperS hproperR hSA hSB hSC hRA hRB hRC
  have hC := vonNeumannEntropy_le_min_colSupport_rowSupport_mul_log_bdry_of_properBox
    Ω hΩ C S R hproperS hproperR hSC hRC
  rw [abs_le]
  constructor <;> linarith

theorem abs_condMutualInfo_le_symm_min_colSupport_rowSupport_compl_log_bdry_of_everyLine
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B C : Finset (Vertex L)) (S R : Finset (Fin L))
    (hrowC : ∀ i : Fin L, ∃ j, (i, j) ∈ C)
    (hcolC : ∀ j : Fin L, ∃ i, (i, j) ∈ C)
    (hSC : ∀ i j : Fin L, (i, j) ∉ C → j ∈ S)
    (hRC : ∀ i j : Fin L, (i, j) ∉ C → i ∈ R) :
    |conditionalMutualInformation Ω A B C| ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (boundary A + boundary B + 2 * boundary C) := by
  have hP := conditionalMutualInformation_le_add_vonNeumannEntropy_union Ω hΩ A B C
  have hN := neg_conditionalMutualInformation_le_add_vonNeumannEntropy_union₃ Ω hΩ A B C
  have hAC := vonNeumannEntropy_union_le_min_colSupport_rowSupport_compl_log_bdry_of_everyLine
    Ω hΩ A C S R hrowC hcolC hSC hRC
  have hBC := vonNeumannEntropy_union_le_min_colSupport_rowSupport_compl_log_bdry_of_everyLine
    Ω hΩ B C S R hrowC hcolC hSC hRC
  have hABC := vonNeumannEntropy_union₃_le_min_colSupport_rowSupport_compl_log_bdry_of_everyLine
    Ω hΩ A B C S R hrowC hcolC hSC hRC
  have hC := vonNeumannEntropy_le_min_colSupport_rowSupport_compl_log_bdry_of_everyLine
    Ω hΩ C S R hrowC hcolC hSC hRC
  rw [abs_le]
  constructor <;> linarith

theorem isoperimetry_equality_two_by_two :
    boundary ({(0, 0), (0, 1)} : Finset (Vertex 2)) = 2 ∧
      (2 * min ({(0, 0), (0, 1)} : Finset (Vertex 2)).card
        ({(0, 0), (0, 1)} : Finset (Vertex 2))ᶜ.card : ℝ) =
        boundary ({(0, 0), (0, 1)} : Finset (Vertex 2)) ^ 2 := by
  have hb : boundary ({(0, 0), (0, 1)} : Finset (Vertex 2)) = 2 := by
    norm_num [boundary, Targets.HolographicEntropyCone.cut, grid, ForwardAdjacent,
      Fintype.sum_prod_type, Fin.sum_univ_two]; norm_cast
  refine ⟨hb, ?_⟩
  rw [hb]
  have h1 : ({(0, 0), (0, 1)} : Finset (Vertex 2)).card = 2 := by decide
  have h2 : ({(0, 0), (0, 1)} : Finset (Vertex 2))ᶜ.card = 2 := by decide
  rw [h1, h2]
  norm_num

example : vonNeumannEntropy bellGridState ({(0, 1)} : Finset (Vertex 2)) ≤
    (Real.log (2 : ℕ) / 2) * boundary ({(0, 1)} : Finset (Vertex 2)) ^ 2 :=
  vonNeumannEntropy_le_half_log_boundary_sq bellGridState bellGridState_norm _

example : vonNeumannEntropy bellGridState (∅ : Finset (Vertex 2)) = 0 :=
  vonNeumannEntropy_eq_zero_of_boundary_eq_zero bellGridState bellGridState_norm
    (by simp [boundary, Targets.HolographicEntropyCone.cut_empty])

example : boundary (({(0, 0)} : Finset (Vertex 2)) ∪ {(0, 1)}) ≤
    boundary ({(0, 0)} : Finset (Vertex 2)) + boundary ({(0, 1)} : Finset (Vertex 2)) :=
  boundary_union_le _ _

example : boundary (symmDiff ({(0, 0)} : Finset (Vertex 2)) {(0, 1)}) ≤
    boundary ({(0, 0)} : Finset (Vertex 2)) + boundary ({(0, 1)} : Finset (Vertex 2)) :=
  boundary_symmDiff_le _ _

example : |boundary ({(0, 0)} : Finset (Vertex 2)) - boundary ({(0, 1)} : Finset (Vertex 2))| ≤
    boundary (symmDiff ({(0, 0)} : Finset (Vertex 2)) {(0, 1)}) :=
  abs_boundary_sub_boundary_le_boundary_symmDiff _ _

example : boundary (symmDiff ({(0, 0)} : Finset (Vertex 2)) {(1, 1)}) ≤
    boundary (symmDiff ({(0, 0)} : Finset (Vertex 2)) {(0, 1)}) +
      boundary (symmDiff ({(0, 1)} : Finset (Vertex 2)) {(1, 1)}) :=
  boundary_symmDiff_triangle _ _ _

example : |boundary (symmDiff ({(0, 0)} : Finset (Vertex 2)) {(1, 1)}) -
      boundary (symmDiff ({(0, 1)} : Finset (Vertex 2)) {(1, 1)})| ≤
    boundary (symmDiff ({(0, 0)} : Finset (Vertex 2)) {(0, 1)}) :=
  abs_boundary_symmDiff_sub_boundary_symmDiff_le _ _ _

example : vonNeumannEntropy bellGridState ({(0, 1)} : Finset (Vertex 2)) ≤
    (Real.log (2 : ℕ) / 2) *
      (boundary ({(0, 0)} : Finset (Vertex 2)) +
        boundary (symmDiff ({(0, 1)} : Finset (Vertex 2)) {(0, 0)})) ^ 2 :=
  vonNeumannEntropy_le_half_log_add_boundary_symmDiff_sq bellGridState bellGridState_norm _ _

example : mutualInformation bellGridState ({(0, 1)} : Finset (Vertex 2))
    ({(0, 1)} : Finset (Vertex 2))ᶜ =
    2 * vonNeumannEntropy bellGridState ({(0, 1)} : Finset (Vertex 2)) :=
  mutualInformation_compl_right bellGridState bellGridState_norm _

example : mutualInformation bellGridState ({(0, 0)} : Finset (Vertex 2))
    ({(0, 1)} : Finset (Vertex 2)) ≤
    (Real.log (2 : ℕ) / 2) *
      (boundary ({(0, 0)} : Finset (Vertex 2)) ^ 2 +
        boundary ({(0, 1)} : Finset (Vertex 2)) ^ 2) :=
  mutualInformation_le_half_log_add_boundary_sq bellGridState bellGridState_norm _ _

example : |conditionalEntropy bellGridState ({(0, 0)} : Finset (Vertex 2))
    ({(0, 1)} : Finset (Vertex 2))| ≤
    (Real.log (2 : ℕ) / 2) *
      (boundary ({(0, 0)} : Finset (Vertex 2)) +
        boundary ({(0, 1)} : Finset (Vertex 2))) ^ 2 :=
  abs_conditionalEntropy_le_half_log_add_boundary_sq bellGridState bellGridState_norm _ _

example : tripartiteInformation bellGridState ({(0, 0)} : Finset (Vertex 2))
    ({(0, 1)} : Finset (Vertex 2))
    (({(0, 0)} : Finset (Vertex 2)) ∪ {(0, 1)})ᶜ = 0 :=
  tripartiteInformation_compl_union_eq_zero bellGridState bellGridState_norm (by decide)

example : (4 * ({(0, 1)} : Finset (Vertex 2)).card : ℝ) ≤
    boundary ({(0, 1)} : Finset (Vertex 2)) ^ 2 :=
  four_mul_card_le_boundary_sq_of_noFullLine ({(0, 1)} : Finset (Vertex 2))
    (by decide) (by decide)

example : vonNeumannEntropy bellGridState ({(0, 1)} : Finset (Vertex 2)) ≤
    (Real.log (2 : ℕ) / 4) * boundary ({(0, 1)} : Finset (Vertex 2)) ^ 2 :=
  vonNeumannEntropy_le_quarter_log_boundary_sq_of_noFullLine
    bellGridState bellGridState_norm ({(0, 1)} : Finset (Vertex 2))
    (by decide) (by decide)

set_option linter.style.longLine false in
example (L q : ℕ) (c : Configuration L q) (C : ℝ) (hC : 0 < C) : IsGridHamiltonian 1 (productOnsite c) (fun _ => 0) ∧ UniqueGround (Hamiltonian (productOnsite c) (fun _ => 0)) (productGround c) 0 ∧ FullSystemGap (Hamiltonian (productOnsite c) (fun _ => 0)) (productGround c) 0 1 ∧ ∀ A : Finset (Vertex L), vonNeumannEntropy (productGround c) A ≤ C * boundary A := ⟨productHamiltonian_isGrid c, productHamiltonian_uniqueGround c, productHamiltonian_gap c, fun A => by rw [vonNeumannEntropy_productGround]; exact mul_nonneg hC.le (Targets.HolographicEntropyCone.cut_nonneg _ _)⟩

set_option linter.style.longLine false in
example (L q : ℕ) (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A : Finset (Vertex L)) (C : ℝ) : vonNeumannEntropy Ω ∅ ≤ C * boundary (∅ : Finset (Vertex L)) ∧ vonNeumannEntropy Ω Finset.univ ≤ C * boundary (Finset.univ : Finset (Vertex L)) ∧ vonNeumannEntropy Ω Aᶜ = vonNeumannEntropy Ω A := by refine ⟨?_, ?_, vonNeumannEntropy_compl Ω hΩ A⟩ <;> [simp [vonNeumannEntropy_empty Ω hΩ, boundary, Targets.HolographicEntropyCone.cut_empty]; simp [vonNeumannEntropy_univ Ω hΩ, boundary, Targets.HolographicEntropyCone.cut]]

set_option linter.style.longLine false in
example (C : ℝ) (h : ∀ (hv : Vertex 2 → Operator 2 2) (he : Edge 2 → Operator 2 2) (Ω : State 2 2) (E₀ : ℝ), IsGridHamiltonian 2 hv he → UniqueGround (Hamiltonian hv he) Ω E₀ → FullSystemGap (Hamiltonian hv he) Ω E₀ 1 → ∀ A : Finset (Vertex 2), vonNeumannEntropy Ω A ≤ C * boundary A) : Real.log 2 ≤ C * boundary ({(0, 1)} : Finset (Vertex 2)) := by have hg := bellGrid_ground_gap; have hA := h bellOnsite bellInteraction bellGridState 0 hg.1 hg.2.1 hg.2.2 {(0, 1)}; rwa [bellGridState_entropy] at hA

set_option linter.style.longLine false in
example : boundary ({(0, 1)} : Finset (Vertex 2)) = 2 := by norm_num [boundary, Targets.HolographicEntropyCone.cut, grid, ForwardAdjacent, Fintype.sum_prod_type, Fin.sum_univ_two]; norm_cast

set_option linter.style.longLine false in
example (C : ℝ) (h : ∀ (hv : Vertex 2 → Operator 2 2) (he : Edge 2 → Operator 2 2) (Ω : State 2 2) (E₀ : ℝ), IsGridHamiltonian 2 hv he → UniqueGround (Hamiltonian hv he) Ω E₀ → FullSystemGap (Hamiltonian hv he) Ω E₀ 1 → ∀ A : Finset (Vertex 2), vonNeumannEntropy Ω A ≤ C * boundary A) : Real.log 2 / 2 ≤ C := by
  have hg := bellGrid_ground_gap
  have hA := h bellOnsite bellInteraction bellGridState 0 hg.1 hg.2.1 hg.2.2 {(0, 1)}
  have hb : boundary ({(0, 1)} : Finset (Vertex 2)) = 2 := by
    norm_num [boundary, Targets.HolographicEntropyCone.cut, grid, ForwardAdjacent, Fintype.sum_prod_type, Fin.sum_univ_two]; norm_cast
  rw [bellGridState_entropy, hb] at hA
  linarith

assert_pure_kernel exists_flip_aux
assert_pure_kernel exists_flip
assert_pure_kernel exists_rowEdge_crossing
assert_pure_kernel exists_colEdge_crossing
assert_pure_kernel exists_crossingEdge_of_mem_rowsCrossing
assert_pure_kernel exists_crossingEdge_of_mem_colsCrossing
assert_pure_kernel card_rowsCrossing_add_card_colsCrossing_le
assert_pure_kernel crosses_compl_iff
assert_pure_kernel card_crossingEdge_compl
assert_pure_kernel four_mul_card_le_crossing_sq_of_noFullLine
assert_pure_kernel le_card_crossingEdge_of_full_rows
assert_pure_kernel le_card_crossingEdge_of_full_cols
assert_pure_kernel two_mul_min_card_le_crossing_sq
assert_pure_kernel two_mul_min_card_le_boundary_sq
assert_pure_kernel vonNeumannEntropy_le_half_log_boundary_sq
assert_pure_kernel boundary_nonneg
assert_pure_kernel boundary_compl
assert_pure_kernel card_crossingEdge_eq_zero_iff
assert_pure_kernel min_card_eq_zero_of_boundary_eq_zero
assert_pure_kernel eq_empty_or_eq_univ_of_boundary_eq_zero
assert_pure_kernel vonNeumannEntropy_eq_zero_of_boundary_eq_zero
assert_pure_kernel vonNeumannEntropy_le_linear_boundary_of_boundary_le
assert_pure_kernel boundary_empty
assert_pure_kernel boundary_univ
assert_pure_kernel boundary_submodular
assert_pure_kernel boundary_union_le
assert_pure_kernel boundary_inter_le
assert_pure_kernel boundary_biUnion_le
assert_pure_kernel vonNeumannEntropy_union_le_half_log_add_boundary_sq
assert_pure_kernel vonNeumannEntropy_biUnion_le_half_log_sum_boundary_sq
assert_pure_kernel boundary_sdiff_add_boundary_sdiff_le
assert_pure_kernel boundary_sdiff_le
assert_pure_kernel boundary_symmDiff_le
assert_pure_kernel boundary_le_add_boundary_symmDiff
assert_pure_kernel abs_boundary_sub_boundary_le_boundary_symmDiff
assert_pure_kernel vonNeumannEntropy_inter_le_half_log_add_boundary_sq
assert_pure_kernel vonNeumannEntropy_sdiff_le_half_log_add_boundary_sq
assert_pure_kernel vonNeumannEntropy_symmDiff_le_half_log_add_boundary_sq
assert_pure_kernel symmDiff_compl_compl
assert_pure_kernel symmDiff_compl_left
assert_pure_kernel symmDiff_compl_right
assert_pure_kernel boundary_symmDiff_compl_compl
assert_pure_kernel boundary_symmDiff_compl_left
assert_pure_kernel boundary_symmDiff_compl_right
assert_pure_kernel boundary_symmDiff_self
assert_pure_kernel boundary_symmDiff_comm
assert_pure_kernel boundary_symmDiff_triangle
assert_pure_kernel eq_or_eq_compl_of_boundary_symmDiff_eq_zero
assert_pure_kernel vonNeumannEntropy_eq_of_boundary_symmDiff_eq_zero
assert_pure_kernel vonNeumannEntropy_le_half_log_add_boundary_symmDiff_sq
assert_pure_kernel symmDiff_symmDiff_cancel_left
assert_pure_kernel symmDiff_symmDiff_cancel_right
assert_pure_kernel symmDiff_assoc
assert_pure_kernel symmDiff_symmDiff_right
assert_pure_kernel symmDiff_symmDiff_left
assert_pure_kernel boundary_symmDiff_symmDiff_right
assert_pure_kernel boundary_symmDiff_symmDiff_left
assert_pure_kernel abs_boundary_symmDiff_sub_boundary_symmDiff_le
assert_pure_kernel abs_boundary_symmDiff_sub_boundary_symmDiff_le_add
assert_pure_kernel boundary_eq_of_boundary_symmDiff_eq_zero
assert_pure_kernel vonNeumannEntropy_le_linear_boundary_of_boundary_symmDiff_le
assert_pure_kernel vonNeumannEntropy_le_linear_boundary_of_boundary_symmDiff_eq_zero
assert_pure_kernel mutualInformation
assert_pure_kernel mutualInformation_comm
assert_pure_kernel mutualInformation_empty_left
assert_pure_kernel mutualInformation_empty_right
assert_pure_kernel mutualInformation_self
assert_pure_kernel mutualInformation_compl_right
assert_pure_kernel mutualInformation_compl_left
assert_pure_kernel mutualInformation_subset_right
assert_pure_kernel mutualInformation_subset_left
assert_pure_kernel mutualInformation_le_add_vonNeumannEntropy
assert_pure_kernel mutualInformation_le_half_log_add_boundary_sq
assert_pure_kernel mutualInformation_eq_of_boundary_symmDiff_eq_zero
assert_pure_kernel mutualInformation_le_linear_boundary_of_boundary_le
assert_pure_kernel conditionalEntropy
assert_pure_kernel conditionalEntropy_add_mutualInformation
assert_pure_kernel mutualInformation_eq_vonNeumannEntropy_sub_conditionalEntropy
assert_pure_kernel conditionalEntropy_empty_left
assert_pure_kernel conditionalEntropy_empty_right
assert_pure_kernel conditionalEntropy_self
assert_pure_kernel conditionalEntropy_subset
assert_pure_kernel conditionalEntropy_compl_right
assert_pure_kernel conditionalEntropy_compl_left
assert_pure_kernel conditionalEntropy_chain_rule
assert_pure_kernel mutualInformation_chain_rule
assert_pure_kernel conditionalEntropy_le_vonNeumannEntropy_union
assert_pure_kernel neg_conditionalEntropy_le_vonNeumannEntropy
assert_pure_kernel conditionalEntropy_le_half_log_add_boundary_sq
assert_pure_kernel abs_conditionalEntropy_le_half_log_add_boundary_sq
assert_pure_kernel conditionalMutualInformation
assert_pure_kernel conditionalMutualInformation_eq_vonNeumannEntropy
assert_pure_kernel conditionalMutualInformation_comm
assert_pure_kernel conditionalMutualInformation_eq_mutualInformation_sub
assert_pure_kernel mutualInformation_union_right_eq_add_conditionalMutualInformation
assert_pure_kernel conditionalMutualInformation_empty_left
assert_pure_kernel conditionalMutualInformation_empty_right
assert_pure_kernel conditionalMutualInformation_empty_cond
assert_pure_kernel conditionalMutualInformation_subset_left
assert_pure_kernel conditionalMutualInformation_subset_right
assert_pure_kernel conditionalMutualInformation_self
assert_pure_kernel tripartiteInformation
assert_pure_kernel tripartiteInformation_eq_mutualInformation_sub_conditionalMutualInformation
assert_pure_kernel tripartiteInformation_eq_vonNeumannEntropy
assert_pure_kernel tripartiteInformation_comm_right
assert_pure_kernel tripartiteInformation_comm_left
assert_pure_kernel tripartiteInformation_rotate
assert_pure_kernel tripartiteInformation_empty_left
assert_pure_kernel tripartiteInformation_empty_mid
assert_pure_kernel tripartiteInformation_empty_right
assert_pure_kernel tripartiteInformation_compl_union_eq_zero
assert_pure_kernel conditionalMutualInformation_compl_union_eq_mutualInformation
assert_pure_kernel abs_conditionalMutualInformation_le_half_log_boundary_sq
assert_pure_kernel four_mul_card_le_boundary_sq_of_noFullLine
assert_pure_kernel vonNeumannEntropy_le_quarter_log_boundary_sq_of_noFullLine
assert_pure_kernel card_le_card_rowsCrossing_mul_colSupport_of_noFullRow
assert_pure_kernel card_le_colSupport_mul_boundary_of_noFullRow
assert_pure_kernel vonNeumannEntropy_le_colSupport_mul_log_boundary_of_noFullRow
assert_pure_kernel card_le_rowSupport_mul_card_colsCrossing_of_noFullCol
assert_pure_kernel card_le_rowSupport_mul_boundary_of_noFullCol
assert_pure_kernel vonNeumannEntropy_le_rowSupport_mul_log_boundary_of_noFullCol
assert_pure_kernel four_mul_card_compl_le_boundary_sq_of_everyLine
assert_pure_kernel vonNeumannEntropy_le_quarter_log_boundary_sq_of_everyLine
assert_pure_kernel four_mul_min_card_le_boundary_sq_of_noFullLine_or_everyLine
assert_pure_kernel vonNeumannEntropy_le_quarter_log_boundary_sq_of_noFullLine_or_everyLine
assert_pure_kernel mutualInformation_le_quarter_log_add_boundary_sq_of_noFullLine
assert_pure_kernel mutualInformation_compl_right_le_half_log_boundary_sq_of_noFullLine
assert_pure_kernel mutualInformation_compl_right_le_two_colSupport_mul_log_boundary_of_noFullRow
assert_pure_kernel mutualInformation_compl_right_le_two_rowSupport_mul_log_boundary_of_noFullCol
assert_pure_kernel mutualInformation_le_quarter_log_add_boundary_sq_of_everyLine
assert_pure_kernel mutualInformation_le_quarter_log_add_boundary_sq_of_noFullLine_or_everyLine
assert_pure_kernel mutualInformation_compl_right_le_half_log_boundary_sq_of_everyLine
assert_pure_kernel mutualInformation_compl_right_le_half_log_boundary_sq_of_noFullLine_or_everyLine
assert_pure_kernel card_compl_le_colSupport_mul_boundary_of_everyRow
assert_pure_kernel vonNeumannEntropy_le_colSupport_compl_mul_log_boundary_of_everyRow
assert_pure_kernel card_compl_le_rowSupport_mul_boundary_of_everyCol
assert_pure_kernel vonNeumannEntropy_le_rowSupport_compl_mul_log_boundary_of_everyCol
assert_pure_kernel mutualInformation_compl_right_le_two_colSupport_compl_log_boundary_of_everyRow
assert_pure_kernel mutualInformation_compl_right_le_two_rowSupport_compl_log_boundary_of_everyCol
assert_pure_kernel min_card_le_colSupport_mul_boundary_of_noFullRow_or_everyRow
assert_pure_kernel vonNeumannEntropy_le_colSupport_mul_log_boundary_of_noFullRow_or_everyRow
assert_pure_kernel mutualInformation_compl_right_le_two_colSupport_log_bdry_of_noFullRow_or_everyRow
assert_pure_kernel min_card_le_rowSupport_mul_boundary_of_noFullCol_or_everyCol
assert_pure_kernel vonNeumannEntropy_le_rowSupport_mul_log_boundary_of_noFullCol_or_everyCol
assert_pure_kernel mutualInformation_compl_right_le_two_rowSupport_log_bdry_of_noFullCol_or_everyCol
assert_pure_kernel mutualInformation_le_colSupport_mul_log_add_boundary_of_noFullRow
assert_pure_kernel mutualInformation_le_rowSupport_mul_log_add_boundary_of_noFullCol
assert_pure_kernel mutualInformation_le_colSupport_compl_mul_log_add_boundary_of_everyRow
assert_pure_kernel mutualInformation_le_rowSupport_compl_mul_log_add_boundary_of_everyCol
assert_pure_kernel mutualInformation_le_colSupport_mul_log_add_bdry_of_noFullRow_or_everyRow
assert_pure_kernel mutualInformation_le_rowSupport_mul_log_add_bdry_of_noFullCol_or_everyCol
assert_pure_kernel mutualInformation_le_add_colSupport_mul_log_bdry_of_noFullRow_or_everyRow
assert_pure_kernel mutualInformation_le_add_rowSupport_mul_log_bdry_of_noFullCol_or_everyCol
assert_pure_kernel abs_condEntropy_compl_right_le_colSupport_log_bdry_of_noFullRow_or_everyRow
assert_pure_kernel abs_condEntropy_compl_right_le_rowSupport_log_bdry_of_noFullCol_or_everyCol
assert_pure_kernel neg_conditionalEntropy_le_colSupport_mul_log_bdry_of_noFullRow_or_everyRow
assert_pure_kernel neg_conditionalEntropy_le_rowSupport_mul_log_bdry_of_noFullCol_or_everyCol
assert_pure_kernel vonNeumannEntropy_union_le_colSupport_compl_log_add_bdry_of_everyRow_right
assert_pure_kernel vonNeumannEntropy_union_le_rowSupport_compl_log_add_bdry_of_everyCol_right
assert_pure_kernel abs_conditionalEntropy_le_colSupport_compl_mul_log_add_boundary_of_everyRow
assert_pure_kernel abs_conditionalEntropy_le_rowSupport_compl_mul_log_add_boundary_of_everyCol
assert_pure_kernel condMutualInfo_compl_union_le_add_colSupport_log_bdry_of_noFullRow_or_everyRow
assert_pure_kernel condMutualInfo_compl_union_le_add_rowSupport_log_bdry_of_noFullCol_or_everyCol
assert_pure_kernel card_le_colSupport_mul_boundary_of_properColStrip
assert_pure_kernel card_le_rowSupport_mul_boundary_of_properRowStrip
assert_pure_kernel vonNeumannEntropy_le_colSupport_mul_log_boundary_of_properColStrip
assert_pure_kernel vonNeumannEntropy_le_rowSupport_mul_log_boundary_of_properRowStrip
assert_pure_kernel vonNeumannEntropy_union_le_colSupport_mul_log_add_bdry_of_properColStrip
assert_pure_kernel vonNeumannEntropy_union_le_rowSupport_mul_log_add_bdry_of_properRowStrip
assert_pure_kernel abs_conditionalEntropy_le_colSupport_mul_log_add_bdry_of_properColStrip
assert_pure_kernel abs_conditionalEntropy_le_rowSupport_mul_log_add_bdry_of_properRowStrip
assert_pure_kernel abs_condMutualInfo_le_colSupport_mul_log_bdry_of_properColStrip
assert_pure_kernel abs_condMutualInfo_le_rowSupport_mul_log_bdry_of_properRowStrip
assert_pure_kernel abs_condMutualInfo_le_colSupport_compl_log_bdry_of_everyRow_cond
assert_pure_kernel abs_condMutualInfo_le_rowSupport_compl_log_bdry_of_everyCol_cond
assert_pure_kernel neg_mutualInformation_le_vonNeumannEntropy_union
assert_pure_kernel abs_mutualInformation_le_colSupport_mul_log_add_bdry_of_properColStrip
assert_pure_kernel abs_mutualInformation_le_rowSupport_mul_log_add_bdry_of_properRowStrip
assert_pure_kernel abs_mutualInformation_le_colSupport_compl_log_add_bdry_of_everyRow
assert_pure_kernel abs_mutualInformation_le_rowSupport_compl_log_add_bdry_of_everyCol
assert_pure_kernel abs_mutualInfo_union_right_le_colSupport_log_bdry_of_properColStrip
assert_pure_kernel abs_mutualInfo_union_right_le_rowSupport_log_bdry_of_properRowStrip
assert_pure_kernel tripartiteInfo_le_colSupport_mul_log_bdry_of_dichotomy_and_everyRow_cond
assert_pure_kernel tripartiteInfo_le_rowSupport_mul_log_bdry_of_dichotomy_and_everyCol_cond
assert_pure_kernel abs_tripartiteInfo_le_colSupport_mul_log_bdry_of_properColStrip
assert_pure_kernel abs_tripartiteInfo_le_rowSupport_mul_log_bdry_of_properRowStrip
assert_pure_kernel abs_tripartiteInfo_le_colSupport_compl_log_bdry_of_everyRow
assert_pure_kernel abs_tripartiteInfo_le_rowSupport_compl_log_bdry_of_everyCol
assert_pure_kernel tripartiteInformation_le_add_vonNeumannEntropy_union
assert_pure_kernel neg_tripartiteInformation_le_add_vonNeumannEntropy_pairwise_union
assert_pure_kernel vonNeumannEntropy_union₃_le_colSupport_mul_log_add_bdry_of_properColStrip
assert_pure_kernel vonNeumannEntropy_union₃_le_rowSupport_mul_log_add_bdry_of_properRowStrip
assert_pure_kernel vonNeumannEntropy_union₃_le_colSupport_compl_log_add_bdry_of_everyRow_right
assert_pure_kernel vonNeumannEntropy_union₃_le_rowSupport_compl_log_add_bdry_of_everyCol_right
assert_pure_kernel tripartiteInfo_le_two_colSupport_mul_log_bdry_of_dichotomy_and_everyRow_cond
assert_pure_kernel tripartiteInfo_le_two_rowSupport_mul_log_bdry_of_dichotomy_and_everyCol_cond
assert_pure_kernel abs_tripartiteInfo_le_two_colSupport_mul_log_bdry_of_properColStrip
assert_pure_kernel abs_tripartiteInfo_le_two_rowSupport_mul_log_bdry_of_properRowStrip
assert_pure_kernel abs_tripartiteInfo_le_two_colSupport_compl_log_bdry_of_everyRow
assert_pure_kernel abs_tripartiteInfo_le_two_rowSupport_compl_log_bdry_of_everyCol
assert_pure_kernel card_le_min_colSupport_rowSupport_mul_boundary_of_properBox
assert_pure_kernel vonNeumannEntropy_le_min_colSupport_rowSupport_mul_log_bdry_of_properBox
assert_pure_kernel vonNeumannEntropy_union_le_min_colSupport_rowSupport_log_add_bdry_of_properBox
assert_pure_kernel abs_conditionalEntropy_le_min_colSupport_rowSupport_log_add_bdry_of_properBox
assert_pure_kernel abs_mutualInformation_le_min_colSupport_rowSupport_log_add_bdry_of_properBox
assert_pure_kernel vonNeumannEntropy_union₃_le_min_colSupport_rowSupport_log_add_bdry_of_properBox
assert_pure_kernel abs_condMutualInfo_le_min_colSupport_rowSupport_log_bdry_of_properBox
assert_pure_kernel abs_tripartiteInfo_le_two_min_colSupport_rowSupport_log_bdry_of_properBox
assert_pure_kernel vonNeumannEntropy_le_min_colSupport_rowSupport_compl_log_bdry_of_everyLine
assert_pure_kernel vonNeumannEntropy_union_le_min_colSupport_rowSupport_compl_log_bdry_of_everyLine
assert_pure_kernel abs_conditionalEntropy_le_min_colSupport_rowSupport_compl_log_bdry_of_everyLine
assert_pure_kernel vonNeumannEntropy_union₃_le_min_colSupport_rowSupport_compl_log_bdry_of_everyLine
assert_pure_kernel abs_condMutualInfo_le_min_colSupport_rowSupport_compl_log_bdry_of_everyLine_cond
assert_pure_kernel abs_tripartiteInfo_le_two_min_colSupport_rowSupport_compl_log_bdry_of_everyLine
assert_pure_kernel min_card_le_min_colSupport_rowSupport_mul_boundary_of_dichotomy
assert_pure_kernel vonNeumannEntropy_le_min_colSupport_rowSupport_mul_log_bdry_of_dichotomy
assert_pure_kernel mutualInfo_compl_right_le_two_min_colSupport_rowSupport_log_bdry_of_dichotomy
assert_pure_kernel abs_condEntropy_compl_right_le_min_colSupport_rowSupport_log_bdry_of_dichotomy
assert_pure_kernel neg_conditionalEntropy_le_min_colSupport_rowSupport_mul_log_bdry_of_dichotomy
assert_pure_kernel mutualInformation_le_min_colSupport_rowSupport_log_add_bdry_of_dichotomy
assert_pure_kernel mutualInformation_le_add_min_colSupport_rowSupport_log_bdry_of_dichotomy
assert_pure_kernel condMutualInfo_compl_union_le_add_min_colSupport_rowSupport_log_bdry_of_dichotomy
assert_pure_kernel abs_mutualInformation_le_min_colSupport_rowSupport_compl_log_bdry_of_everyLine
assert_pure_kernel abs_mutualInfo_union_right_le_min_colSupport_rowSupport_log_bdry_of_properBox
assert_pure_kernel tripartiteInfo_le_min_colSupport_rowSupport_log_bdry_of_everyLine_cond
assert_pure_kernel tripartiteInfo_le_two_min_colSupport_rowSupport_log_bdry_of_everyLine_cond
assert_pure_kernel conditionalMutualInformation_le_add_vonNeumannEntropy_union
assert_pure_kernel neg_conditionalMutualInformation_le_add_vonNeumannEntropy_union₃
assert_pure_kernel abs_condMutualInfo_le_symm_min_colSupport_rowSupport_log_bdry_of_properBox
assert_pure_kernel abs_condMutualInfo_le_symm_min_colSupport_rowSupport_compl_log_bdry_of_everyLine
assert_pure_kernel isoperimetry_equality_two_by_two
end PhysProof.GridAreaLaw
