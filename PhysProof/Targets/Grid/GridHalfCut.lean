import PhysProof.Targets.Grid.GridCircuitBoundary

/-! Exact half-grid cuts and sharp quadratic isoperimetry — On the open `2n × 2n` grid, the first `n` rows contain `2n²` vertices, their complement contains `2n²` vertices. -/

noncomputable section
namespace PhysProof.GridAreaLaw
open GridQuantumState

def halfGrid (n : ℕ) : Finset (Vertex (2 * n)) :=
  Finset.univ.filter (fun v => v.1.val < n)

@[simp] theorem mem_halfGrid {n : ℕ} (v : Vertex (2 * n)) :
    v ∈ halfGrid n ↔ v.1.val < n := by
  simp [halfGrid]

def halfGridEquiv (n : ℕ) : {v : Vertex (2 * n) // v ∈ halfGrid n} ≃
    Fin n × Fin (2 * n) where
  toFun v := (⟨v.val.1.val, (mem_halfGrid v.val).mp v.property⟩, v.val.2)
  invFun v := ⟨(⟨v.1.val, by have := v.1.isLt; omega⟩, v.2), by
    simp only [mem_halfGrid]; exact v.1.isLt⟩
  left_inv v := by apply Subtype.ext; rfl
  right_inv v := by rfl

theorem card_halfGrid (n : ℕ) : (halfGrid n).card = 2 * n ^ 2 := by
  have h := Fintype.card_congr (halfGridEquiv n)
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] at h
  rw [h]
  ring

theorem card_compl_halfGrid (n : ℕ) : (halfGrid n)ᶜ.card = 2 * n ^ 2 := by
  rw [Finset.card_compl, card_halfGrid]
  simp only [Vertex, Fintype.card_prod, Fintype.card_fin]
  have h : (2 * n) * (2 * n) = 2 * n ^ 2 + 2 * n ^ 2 := by ring
  rw [h, Nat.add_sub_cancel]

theorem crossingEdge_halfGrid_coordinates {n : ℕ} (e : CrossingEdge (halfGrid n)) :
    e.val.val.1.1.val = n - 1 ∧ e.val.val.2.1.val = n ∧
      e.val.val.1.2 = e.val.val.2.2 := by
  have ha := e.val.property
  have hc := e.property
  simp only [Crosses, mem_halfGrid] at hc
  rcases ha with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · exact ⟨by omega, by omega, hj⟩
  · have hr := congrArg Fin.val hi
    omega

def halfGridCrossingEdge (n : ℕ) (hn : 0 < n) (j : Fin (2 * n)) :
    CrossingEdge (halfGrid n) :=
  ⟨⟨((⟨n - 1, by omega⟩, j), (⟨n, by omega⟩, j)),
    Or.inl ⟨by dsimp; omega, rfl⟩⟩,
    Or.inl ⟨by simp only [mem_halfGrid]; omega,
      by simp only [mem_halfGrid]; omega⟩⟩

def halfGridCrossingEdgeEquiv (n : ℕ) (hn : 0 < n) :
    CrossingEdge (halfGrid n) ≃ Fin (2 * n) where
  toFun e := e.val.val.1.2
  invFun j := halfGridCrossingEdge n hn j
  left_inv e := by
    obtain ⟨hi, hj, hc⟩ := crossingEdge_halfGrid_coordinates e
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · apply Prod.ext
      · apply Fin.ext
        exact hi.symm
      · rfl
    · apply Prod.ext
      · apply Fin.ext
        exact hj.symm
      · exact hc
  right_inv j := rfl

theorem boundary_halfGrid (n : ℕ) (hn : 0 < n) :
    boundary (halfGrid n) = (2 * n : ℕ) := by
  rw [← card_crossingEdge, Fintype.card_congr (halfGridCrossingEdgeEquiv n hn),
    Fintype.card_fin]

theorem isoperimetry_equality_halfGrid (n : ℕ) (hn : 0 < n) :
    (2 * min (halfGrid n).card (halfGrid n)ᶜ.card : ℝ) =
      boundary (halfGrid n) ^ 2 := by
  rw [card_halfGrid, card_compl_halfGrid, min_self, boundary_halfGrid n hn]
  push_cast
  ring

theorem exists_halfGrid_volume_gt_boundary_mul (C : ℝ) :
    ∃ n : ℕ, 0 < n ∧
      C * boundary (halfGrid n) <
        (min (halfGrid n).card (halfGrid n)ᶜ.card : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max C 0)
  have hnC : C < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (le_max_right _ _) hn
  have hnNat : 0 < n := by exact_mod_cast hn0
  refine ⟨n, hnNat, ?_⟩
  rw [boundary_halfGrid n hnNat, card_halfGrid, card_compl_halfGrid, min_self]
  push_cast
  nlinarith

theorem not_uniform_linear_volume_bound :
    ¬ ∃ C : ℝ, ∀ L : ℕ, ∀ A : Finset (Vertex L),
      (min A.card Aᶜ.card : ℝ) ≤ C * boundary A := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn, hlt⟩ := exists_halfGrid_volume_gt_boundary_mul C
  exact (not_le_of_gt hlt) (hC (2 * n) (halfGrid n))

example : (halfGrid 0).card = 0 := by rw [card_halfGrid]; norm_num
example : (halfGrid 1).card = 2 := by rw [card_halfGrid]; norm_num
example : (halfGrid 2)ᶜ.card = 8 := by rw [card_compl_halfGrid]; norm_num
example : boundary (halfGrid 2) = 4 := by rw [boundary_halfGrid 2 (by norm_num)]; norm_num
example : ¬ (min (halfGrid 2).card (halfGrid 2)ᶜ.card : ℝ) ≤
    boundary (halfGrid 2) := by
  rw [card_halfGrid, card_compl_halfGrid, boundary_halfGrid 2 (by norm_num)]
  norm_num

assert_pure_kernel mem_halfGrid
assert_pure_kernel card_halfGrid
assert_pure_kernel card_compl_halfGrid
assert_pure_kernel crossingEdge_halfGrid_coordinates
assert_pure_kernel boundary_halfGrid
assert_pure_kernel isoperimetry_equality_halfGrid
assert_pure_kernel exists_halfGrid_volume_gt_boundary_mul
assert_pure_kernel not_uniform_linear_volume_bound
end PhysProof.GridAreaLaw
