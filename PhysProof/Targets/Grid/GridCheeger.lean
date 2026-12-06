import PhysProof.Targets.Grid.GridStripSharpness
import PhysProof.Targets.Grid.GridCheegerProfile

/-! The sharp finite-grid linear entropy coefficient — Row fibers connect the number of mixed rows and the range of row populations to the actual open-grid edge boundary. -/

noncomputable section
open scoped BigOperators
namespace PhysProof.GridAreaLaw
open GridQuantumState

variable {L : ℕ}

def rowFiber (A : Finset (Vertex L)) (i : Fin L) : Finset (Fin L) :=
  Finset.univ.filter (fun j => (i, j) ∈ A)

@[simp] theorem mem_rowFiber (A : Finset (Vertex L)) (i j : Fin L) :
    j ∈ rowFiber A i ↔ (i, j) ∈ A := by
  simp [rowFiber]

theorem card_rowFiber_le (A : Finset (Vertex L)) (i : Fin L) :
    (rowFiber A i).card ≤ L := by
  simpa only [Fintype.card_fin] using (rowFiber A i).card_le_univ

theorem sum_card_rowFiber (A : Finset (Vertex L)) :
    ∑ i : Fin L, (rowFiber A i).card = A.card := by
  classical
  calc
    _ = ∑ i : Fin L, ∑ j : Fin L, if (i, j) ∈ A then (1 : ℕ) else 0 := by
      simp only [rowFiber, Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ v : Vertex L, if v ∈ A then (1 : ℕ) else 0 :=
      (Fintype.sum_prod_type (fun v : Fin L × Fin L =>
        if v ∈ A then (1 : ℕ) else 0)).symm
    _ = A.card := by simp

theorem mem_rowsCrossing_iff_card_rowFiber (A : Finset (Vertex L)) (i : Fin L) :
    i ∈ rowsCrossing A ↔ 0 < (rowFiber A i).card ∧ (rowFiber A i).card < L := by
  classical
  simp only [rowsCrossing, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨j, hj⟩, ⟨k, hk⟩⟩
    refine ⟨Finset.card_pos.mpr ⟨j, (mem_rowFiber A i j).mpr hj⟩, ?_⟩
    have hn : k ∉ rowFiber A i := by simpa only [mem_rowFiber] using hk
    simpa only [Fintype.card_fin] using Finset.card_lt_univ_of_notMem hn
  · rintro ⟨hp, hl⟩
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hp
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (rowFiber A i).card < (Finset.univ : Finset (Fin L)).card by simpa using hl)
    exact ⟨⟨j, (mem_rowFiber A i j).mp hj⟩,
      ⟨k, by simpa only [mem_rowFiber] using hk⟩⟩

theorem card_rowFiber_sub_le_colsCrossing (A : Finset (Vertex L)) (i j : Fin L) :
    (rowFiber A i).card - (rowFiber A j).card ≤ (colsCrossing A).card := by
  have hs : rowFiber A i \ rowFiber A j ⊆ colsCrossing A := by
    intro k hk
    simp only [Finset.mem_sdiff, mem_rowFiber] at hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, hk.1⟩, ⟨j, hk.2⟩⟩
  exact (Finset.le_card_sdiff (rowFiber A j) (rowFiber A i)).trans
    (Finset.card_le_card hs)

theorem mixedRows_add_rowRange_le_crossingEdges (A : Finset (Vertex L)) (i j : Fin L) :
    (rowsCrossing A).card + ((rowFiber A i).card - (rowFiber A j).card) ≤
      Fintype.card (CrossingEdge A) :=
  (Nat.add_le_add_left (card_rowFiber_sub_le_colsCrossing A i j) _).trans
    (card_rowsCrossing_add_card_colsCrossing_le A)

theorem min_card_le_half_mul_crossingEdges (A : Finset (Vertex L)) :
    min A.card Aᶜ.card ≤ (L / 2) * Fintype.card (CrossingEdge A) := by
  classical
  by_cases hL : L = 0
  · subst L
    have hA : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      (fun v => Fin.elim0 v.1)
    simp [hA]
  have hLp : 0 < L := by omega
  have hu : (Finset.univ : Finset (Fin L)).Nonempty :=
    ⟨⟨0, hLp⟩, Finset.mem_univ _⟩
  obtain ⟨imin, _, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun i : Fin L => (rowFiber A i).card) hu
  obtain ⟨imax, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin L => (rowFiber A i).card) hu
  have hp := profile_cheeger L hLp (fun i => (rowFiber A i).card)
    (rowFiber A imin).card (rowFiber A imax).card
    (fun i => hmin i (Finset.mem_univ _))
    (fun i => hmax i (Finset.mem_univ _)) (card_rowFiber_le A imax)
    ⟨imin, rfl⟩ ⟨imax, rfl⟩
  have hm : profileMixedCount L (fun i => (rowFiber A i).card) =
      (rowsCrossing A).card := by
    unfold profileMixedCount
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      mem_rowsCrossing_iff_card_rowFiber]
  have hc : L ^ 2 - A.card = Aᶜ.card := by
    rw [Finset.card_compl]
    simp [pow_two]
  rw [sum_card_rowFiber, hc, hm] at hp
  exact hp.trans (Nat.mul_le_mul_left (L / 2)
    (mixedRows_add_rowRange_le_crossingEdges A imax imin))

theorem min_card_le_half_mul_boundary (A : Finset (Vertex L)) :
    ((min A.card Aᶜ.card : ℕ) : ℝ) ≤ ((L / 2 : ℕ) : ℝ) * boundary A := by
  rw [← card_crossingEdge]
  exact_mod_cast min_card_le_half_mul_crossingEdges A

theorem vonNeumannEntropy_le_half_mul_log_boundary {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A : Finset (Vertex L)) :
    vonNeumannEntropy Ω A ≤
      (((L / 2 : ℕ) : ℝ) * Real.log q) * boundary A := by
  have hlog : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  have hiso := min_card_le_half_mul_boundary A
  rcases le_total A.card Aᶜ.card with h | h
  · rw [min_eq_left h] at hiso
    have hv := vonNeumannEntropy_le_volume Ω hΩ A
    have hp := mul_le_mul_of_nonneg_right hiso hlog
    nlinarith
  · rw [min_eq_right h] at hiso
    have hv := vonNeumannEntropy_le_compl_volume Ω hΩ A
    have hp := mul_le_mul_of_nonneg_right hiso hlog
    nlinarith

theorem all_state_entropy_boundary_iff {q : ℕ} (hL : 2 ≤ L) (hq : 0 < q) (C : ℝ) :
    (∀ Ω : State L q, ‖Ω‖ = 1 → ∀ A : Finset (Vertex L),
      vonNeumannEntropy Ω A ≤ C * boundary A) ↔
    ((L / 2 : ℕ) : ℝ) * Real.log q ≤ C := by
  constructor
  · intro hC
    have hk : 0 < L / 2 := by omega
    have hkL : L / 2 < L := by omega
    obtain ⟨Ω, hΩ, _, hS, _⟩ :=
      exists_rowPrefix_entropy_mutualInfo_saturation L (L / 2) q hq hk (by omega)
    have hb : 0 < boundary (rowPrefix L (L / 2)) := by
      rw [boundary_rowPrefix L (L / 2) hk hkL]
      exact_mod_cast (show 0 < L by omega)
    have h := hC Ω hΩ (rowPrefix L (L / 2))
    rw [hS] at h
    exact (mul_le_mul_iff_left₀ hb).mp h
  · intro hC Ω hΩ A
    exact (vonNeumannEntropy_le_half_mul_log_boundary Ω hΩ A).trans
      (mul_le_mul_of_nonneg_right hC (boundary_nonneg A))

theorem mutualInformation_le_half_mul_log_add_boundary {q : ℕ}
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B : Finset (Vertex L)) :
    mutualInformation Ω A B ≤
      (((L / 2 : ℕ) : ℝ) * Real.log q) * (boundary A + boundary B) := by
  calc
    _ ≤ vonNeumannEntropy Ω A + vonNeumannEntropy Ω B :=
      mutualInformation_le_add_vonNeumannEntropy Ω hΩ A B
    _ ≤ (((L / 2 : ℕ) : ℝ) * Real.log q) * boundary A +
        (((L / 2 : ℕ) : ℝ) * Real.log q) * boundary B :=
      add_le_add (vonNeumannEntropy_le_half_mul_log_boundary Ω hΩ A)
        (vonNeumannEntropy_le_half_mul_log_boundary Ω hΩ B)
    _ = _ := by ring

theorem all_state_disjoint_mutualInformation_boundary_iff {q : ℕ}
    (hL : 2 ≤ L) (hq : 0 < q) (C : ℝ) :
    (∀ Ω : State L q, ‖Ω‖ = 1 → ∀ A B : Finset (Vertex L), Disjoint A B →
      mutualInformation Ω A B ≤ C * (boundary A + boundary B)) ↔
    ((L / 2 : ℕ) : ℝ) * Real.log q ≤ C := by
  constructor
  · intro hC
    have hk : 0 < L / 2 := by omega
    have hkL : L / 2 < L := by omega
    obtain ⟨Ω, hΩ, _, _, hI⟩ :=
      exists_rowPrefix_entropy_mutualInfo_saturation L (L / 2) q hq hk (by omega)
    have hb : 0 < boundary (rowPrefix L (L / 2)) := by
      rw [boundary_rowPrefix L (L / 2) hk hkL]
      exact_mod_cast (show 0 < L by omega)
    have h := hC Ω hΩ (rowPrefix L (L / 2)) (rowPrefix L (L / 2))ᶜ
      disjoint_compl_right
    rw [hI, boundary_compl] at h
    have h' : (((L / 2 : ℕ) : ℝ) * Real.log q) * boundary (rowPrefix L (L / 2)) ≤
        C * boundary (rowPrefix L (L / 2)) := by nlinarith
    exact (mul_le_mul_iff_left₀ hb).mp h'
  · intro hC Ω hΩ A B _
    exact (mutualInformation_le_half_mul_log_add_boundary Ω hΩ A B).trans
      (mul_le_mul_of_nonneg_right hC (add_nonneg (boundary_nonneg A) (boundary_nonneg B)))

example : (rowFiber (rowPrefix 3 1) 0).card = 3 ∧
    (rowFiber (rowPrefix 3 1) 1).card = 0 := by
  norm_num [rowFiber, rowPrefix]

example (C : ℝ) :
    (∀ Ω : State 3 3, ‖Ω‖ = 1 → ∀ A : Finset (Vertex 3),
      vonNeumannEntropy Ω A ≤ C * boundary A) ↔ Real.log 3 ≤ C := by
  simpa using all_state_entropy_boundary_iff (L := 3) (q := 3)
    (by norm_num) (by norm_num) C

example (C : ℝ) :
    (∀ Ω : State 3 3, ‖Ω‖ = 1 → ∀ A B : Finset (Vertex 3), Disjoint A B →
      mutualInformation Ω A B ≤ C * (boundary A + boundary B)) ↔ Real.log 3 ≤ C := by
  simpa using all_state_disjoint_mutualInformation_boundary_iff (L := 3) (q := 3)
    (by norm_num) (by norm_num) C

example : ¬ (∀ Ω : State 2 1, ‖Ω‖ = 1 → ∀ A : Finset (Vertex 2),
    vonNeumannEntropy Ω A ≤ (-1 : ℝ) * boundary A) := by
  rw [all_state_entropy_boundary_iff (by norm_num) (by norm_num)]
  norm_num

example (Ω : State 1 1) (hΩ : ‖Ω‖ = 1) (A : Finset (Vertex 1)) :
    vonNeumannEntropy Ω A ≤ (-1 : ℝ) * boundary A := by
  have hb : boundary A = 0 := by
    simp [boundary, Targets.HolographicEntropyCone.cut, grid, ForwardAdjacent]
  have hv := vonNeumannEntropy_le_volume Ω hΩ A
  simpa [hb] using hv

assert_pure_kernel rowFiber
assert_pure_kernel mem_rowFiber
assert_pure_kernel card_rowFiber_le
assert_pure_kernel sum_card_rowFiber
assert_pure_kernel mem_rowsCrossing_iff_card_rowFiber
assert_pure_kernel card_rowFiber_sub_le_colsCrossing
assert_pure_kernel mixedRows_add_rowRange_le_crossingEdges
assert_pure_kernel min_card_le_half_mul_crossingEdges
assert_pure_kernel min_card_le_half_mul_boundary
assert_pure_kernel vonNeumannEntropy_le_half_mul_log_boundary
assert_pure_kernel all_state_entropy_boundary_iff
assert_pure_kernel mutualInformation_le_half_mul_log_add_boundary
assert_pure_kernel all_state_disjoint_mutualInformation_boundary_iff
end PhysProof.GridAreaLaw
