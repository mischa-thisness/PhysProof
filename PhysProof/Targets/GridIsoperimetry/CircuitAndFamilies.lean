import PhysProof.Targets.GridIsoperimetry.Core

/-! Circuit And Families — First parallel arm shard of `PhysProof.Targets.GridIsoperimetry` (imports `Core` only): - Bounded-use edge-circuit linear area-law hierarchy (`2 D log q`). -/

noncomputable section
namespace PhysProof.GridAreaLaw
open GridQuantumState

variable {L : ℕ}

theorem vonNeumannEntropy_union_edge_circuit_le_add_boundary {q : ℕ}
    (gs : List (EdgeGate L q)) (A B : Finset (Vertex L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D) :
    vonNeumannEntropy (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)) (A ∪ B) ≤
      (2 * D * Real.log q) * (boundary A + boundary B) := by
  have h1 := entropy_edge_circuit_le_boundary gs (A ∪ B) c D hD
  have hbu : boundary (A ∪ B) ≤ boundary A + boundary B := boundary_union_le A B
  have hnonneg : 0 ≤ 2 * (D : ℝ) * Real.log q := by positivity
  linarith [mul_le_mul_of_nonneg_left hbu hnonneg]

theorem vonNeumannEntropy_biUnion_edge_circuit_le_sum_boundary {q : ℕ} {ι : Type*}
    (gs : List (EdgeGate L q)) (s : Finset ι) (f : ι → Finset (Vertex L))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D) :
    vonNeumannEntropy (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) ≤
      (2 * D * Real.log q) * ∑ i ∈ s, boundary (f i) := by
  classical
  have h1 := entropy_edge_circuit_le_boundary gs (s.biUnion f) c D hD
  have hbu : boundary (s.biUnion f) ≤ ∑ i ∈ s, boundary (f i) := boundary_biUnion_le s f
  have hnonneg : 0 ≤ 2 * (D : ℝ) * Real.log q := by positivity
  linarith [mul_le_mul_of_nonneg_left hbu hnonneg]

theorem vonNeumannEntropy_union₃_edge_circuit_le_add_boundary {q : ℕ}
    (gs : List (EdgeGate L q)) (A B C : Finset (Vertex L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D) :
    vonNeumannEntropy (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (A ∪ B ∪ C) ≤
      (2 * D * Real.log q) * (boundary A + boundary B + boundary C) := by
  have h1 := vonNeumannEntropy_union_edge_circuit_le_add_boundary gs (A ∪ B) C c D hD
  have hbu : boundary (A ∪ B) ≤ boundary A + boundary B := boundary_union_le A B
  have hnonneg : 0 ≤ 2 * (D : ℝ) * Real.log q := by positivity
  have h2 : (2 * (D : ℝ) * Real.log q) * (boundary (A ∪ B) + boundary C) ≤
      (2 * (D : ℝ) * Real.log q) * (boundary A + boundary B + boundary C) :=
    mul_le_mul_of_nonneg_left (by linarith) hnonneg
  exact h1.trans h2

theorem mutualInfo_compl_right_edge_circuit_le_boundary {q : ℕ}
    (gs : List (EdgeGate L q)) (A : Finset (Vertex L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D) :
    mutualInformation (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)) A Aᶜ ≤
      (4 * D * Real.log q) * boundary A := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rw [mutualInformation_compl_right _ hΩ A]
  linarith [entropy_edge_circuit_le_boundary gs A c D hD]

theorem abs_condEntropy_compl_right_edge_circuit_le_boundary {q : ℕ}
    (gs : List (EdgeGate L q)) (A : Finset (Vertex L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D) :
    |conditionalEntropy (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)) A Aᶜ| ≤
      (2 * D * Real.log q) * boundary A := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rw [conditionalEntropy_compl_right _ hΩ A, abs_neg,
    abs_of_nonneg (vonNeumannEntropy_nonneg _ hΩ A)]
  exact entropy_edge_circuit_le_boundary gs A c D hD

theorem neg_conditionalEntropy_edge_circuit_le_boundary {q : ℕ}
    (gs : List (EdgeGate L q)) (A B : Finset (Vertex L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D) :
    -conditionalEntropy (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)) A B ≤
      (2 * D * Real.log q) * boundary B := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  exact (neg_conditionalEntropy_le_vonNeumannEntropy _ hΩ A B).trans
    (entropy_edge_circuit_le_boundary gs B c D hD)

theorem abs_conditionalEntropy_edge_circuit_le_add_boundary {q : ℕ}
    (gs : List (EdgeGate L q)) (A B : Finset (Vertex L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D) :
    |conditionalEntropy (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)) A B| ≤
      (2 * D * Real.log q) * (boundary A + boundary B) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  refine abs_le.mpr ⟨?_, (conditionalEntropy_le_vonNeumannEntropy_union _ hΩ A B).trans
    (vonNeumannEntropy_union_edge_circuit_le_add_boundary gs A B c D hD)⟩
  have h1 := neg_conditionalEntropy_edge_circuit_le_boundary gs A B c D hD
  have hbA : 0 ≤ boundary A := boundary_nonneg A
  have hnonneg : 0 ≤ 2 * (D : ℝ) * Real.log q := by positivity
  nlinarith

theorem mutualInformation_edge_circuit_le_add_boundary {q : ℕ}
    (gs : List (EdgeGate L q)) (A B : Finset (Vertex L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D) :
    mutualInformation (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)) A B ≤
      (2 * D * Real.log q) * (boundary A + boundary B) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  have hA := entropy_edge_circuit_le_boundary gs A c D hD
  have hB := entropy_edge_circuit_le_boundary gs B c D hD
  linarith [mutualInformation_le_add_vonNeumannEntropy _ hΩ A B]

theorem abs_mutualInformation_edge_circuit_le_add_boundary {q : ℕ}
    (gs : List (EdgeGate L q)) (A B : Finset (Vertex L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D) :
    |mutualInformation (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)) A B| ≤
      (2 * D * Real.log q) * (boundary A + boundary B) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  refine abs_le.mpr ⟨?_, mutualInformation_edge_circuit_le_add_boundary gs A B c D hD⟩
  have h1 := (neg_mutualInformation_le_vonNeumannEntropy_union _ hΩ A B).trans
    (vonNeumannEntropy_union_edge_circuit_le_add_boundary gs A B c D hD)
  linarith

theorem abs_condMutualInfo_compl_union_edge_circuit_le_add_boundary {q : ℕ}
    (gs : List (EdgeGate L q)) {A B : Finset (Vertex L)} (hAB : Disjoint A B)
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D) :
    |conditionalMutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)) A B (A ∪ B)ᶜ| ≤
      (2 * D * Real.log q) * (boundary A + boundary B) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation _ hΩ hAB]
  exact abs_mutualInformation_edge_circuit_le_add_boundary gs A B c D hD

theorem abs_condMutualInfo_edge_circuit_le_boundary {q : ℕ}
    (gs : List (EdgeGate L q)) (A B C : Finset (Vertex L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D) :
    |conditionalMutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)) A B C| ≤
      (2 * D * Real.log q) * (boundary A + boundary B + 2 * boundary C) := by
  let Ω := runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)
  have hΩ : ‖Ω‖ = 1 := (runLocalGates_norm _ _).trans (productGround_norm c)
  have hP := conditionalMutualInformation_le_add_vonNeumannEntropy_union Ω hΩ A B C
  have hN := neg_conditionalMutualInformation_le_add_vonNeumannEntropy_union₃ Ω hΩ A B C
  have hAC := vonNeumannEntropy_union_edge_circuit_le_add_boundary gs A C c D hD
  have hBC := vonNeumannEntropy_union_edge_circuit_le_add_boundary gs B C c D hD
  have hABC := vonNeumannEntropy_union₃_edge_circuit_le_add_boundary gs A B C c D hD
  have hC := entropy_edge_circuit_le_boundary gs C c D hD
  rw [abs_le]
  constructor <;> linarith

theorem abs_tripartiteInfo_edge_circuit_le_add_boundary {q : ℕ}
    (gs : List (EdgeGate L q)) (A B C : Finset (Vertex L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D) :
    |tripartiteInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)) A B C| ≤
      (4 * D * Real.log q) * (boundary A + boundary B + boundary C) := by
  let Ω := runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)
  have hΩ : ‖Ω‖ = 1 := (runLocalGates_norm _ _).trans (productGround_norm c)
  have hP := tripartiteInformation_le_add_vonNeumannEntropy_union Ω hΩ A B C
  have hN := neg_tripartiteInformation_le_add_vonNeumannEntropy_pairwise_union Ω hΩ A B C
  have hA := entropy_edge_circuit_le_boundary gs A c D hD
  have hB := entropy_edge_circuit_le_boundary gs B c D hD
  have hC := entropy_edge_circuit_le_boundary gs C c D hD
  have hABC := vonNeumannEntropy_union₃_edge_circuit_le_add_boundary gs A B C c D hD
  have hAB := vonNeumannEntropy_union_edge_circuit_le_add_boundary gs A B c D hD
  have hAC := vonNeumannEntropy_union_edge_circuit_le_add_boundary gs A C c D hD
  have hBC := vonNeumannEntropy_union_edge_circuit_le_add_boundary gs B C c D hD
  rw [abs_le]
  constructor <;> linarith

theorem vonNeumannEntropy_edge_circuit_le_min_depth_dichotomy {q : ℕ}
    (gs : List (EdgeGate L q)) (A : Finset (Vertex L)) (S R : Finset (Fin L))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hAS : ((∀ i : Fin L, ∃ j, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → j ∈ S)))
    (hAR : ((∀ j : Fin L, ∃ i, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → i ∈ R))) :
    vonNeumannEntropy (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)) A ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) * boundary A := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact entropy_edge_circuit_le_boundary gs A c D hD
  · rw [min_eq_right hSR_le]
    exact vonNeumannEntropy_le_min_colSupport_rowSupport_mul_log_bdry_of_dichotomy
      _ hΩ A S R hAS hAR

theorem abs_mutualInfo_union_right_le_min_colRow_compl_log_bdry_of_everyLine
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1) (A B C : Finset (Vertex L)) (S R : Finset (Fin L))
    (hAS : ((∀ i : Fin L, ∃ j, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → j ∈ S)))
    (hAR : ((∀ j : Fin L, ∃ i, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → i ∈ R)))
    (hrowC : ∀ i : Fin L, ∃ j, (i, j) ∈ C)
    (hcolC : ∀ j : Fin L, ∃ i, (i, j) ∈ C)
    (hSC : ∀ i j : Fin L, (i, j) ∉ C → j ∈ S)
    (hRC : ∀ i j : Fin L, (i, j) ∉ C → i ∈ R) :
    |mutualInformation Ω A (B ∪ C)| ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (boundary A + boundary B + boundary C) := by
  have hP := mutualInformation_le_add_vonNeumannEntropy Ω hΩ A (B ∪ C)
  have hN := neg_mutualInformation_le_vonNeumannEntropy_union Ω hΩ A (B ∪ C)
  rw [← Finset.union_assoc] at hN
  have hA := vonNeumannEntropy_le_min_colSupport_rowSupport_mul_log_bdry_of_dichotomy
    Ω hΩ A S R hAS hAR
  have hBC := vonNeumannEntropy_union_le_min_colSupport_rowSupport_compl_log_bdry_of_everyLine
    Ω hΩ B C S R hrowC hcolC hSC hRC
  have hABC := vonNeumannEntropy_union₃_le_min_colSupport_rowSupport_compl_log_bdry_of_everyLine
    Ω hΩ A B C S R hrowC hcolC hSC hRC
  rw [abs_le]
  constructor <;> linarith

theorem abs_mutualInfo_union_right_edge_circuit_le_add_boundary {q : ℕ}
    (gs : List (EdgeGate L q)) (A B C : Finset (Vertex L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D) :
    |mutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)) A (B ∪ C)| ≤
      (2 * D * Real.log q) * (boundary A + boundary B + boundary C) := by
  let Ω := runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)
  have hΩ : ‖Ω‖ = 1 := (runLocalGates_norm _ _).trans (productGround_norm c)
  have hP := mutualInformation_le_add_vonNeumannEntropy Ω hΩ A (B ∪ C)
  have hN := neg_mutualInformation_le_vonNeumannEntropy_union Ω hΩ A (B ∪ C)
  rw [← Finset.union_assoc] at hN
  have hA := entropy_edge_circuit_le_boundary gs A c D hD
  have hBC := vonNeumannEntropy_union_edge_circuit_le_add_boundary gs B C c D hD
  have hABC := vonNeumannEntropy_union₃_edge_circuit_le_add_boundary gs A B C c D hD
  rw [abs_le]
  constructor <;> linarith

theorem mutualInfo_compl_right_edge_circuit_le_two_min_depth_dichotomy {q : ℕ}
    (gs : List (EdgeGate L q)) (A : Finset (Vertex L)) (S R : Finset (Fin L))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hAS : ((∀ i : Fin L, ∃ j, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → j ∈ S)))
    (hAR : ((∀ j : Fin L, ∃ i, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → i ∈ R))) :
    mutualInformation (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)) A Aᶜ ≤
      (2 * min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) * boundary A := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    linarith [mutualInfo_compl_right_edge_circuit_le_boundary gs A c D hD]
  · rw [min_eq_right hSR_le]
    exact mutualInfo_compl_right_le_two_min_colSupport_rowSupport_log_bdry_of_dichotomy
      _ hΩ A S R hAS hAR

theorem abs_condEntropy_compl_right_edge_circuit_le_min_depth_dichotomy {q : ℕ}
    (gs : List (EdgeGate L q)) (A : Finset (Vertex L)) (S R : Finset (Fin L))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hAS : ((∀ i : Fin L, ∃ j, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → j ∈ S)))
    (hAR : ((∀ j : Fin L, ∃ i, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → i ∈ R))) :
    |conditionalEntropy (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)) A Aᶜ| ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) * boundary A := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact abs_condEntropy_compl_right_edge_circuit_le_boundary gs A c D hD
  · rw [min_eq_right hSR_le]
    exact abs_condEntropy_compl_right_le_min_colSupport_rowSupport_log_bdry_of_dichotomy
      _ hΩ A S R hAS hAR

theorem neg_conditionalEntropy_edge_circuit_le_min_depth_dichotomy {q : ℕ}
    (gs : List (EdgeGate L q)) (A B : Finset (Vertex L)) (S R : Finset (Fin L))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hBS : ((∀ i : Fin L, ∃ j, (i, j) ∉ B) ∧ (∀ i j : Fin L, (i, j) ∈ B → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ B) ∧ (∀ i j : Fin L, (i, j) ∉ B → j ∈ S)))
    (hBR : ((∀ j : Fin L, ∃ i, (i, j) ∉ B) ∧ (∀ i j : Fin L, (i, j) ∈ B → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ B) ∧ (∀ i j : Fin L, (i, j) ∉ B → i ∈ R))) :
    -conditionalEntropy (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)) A B ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) * boundary B := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact neg_conditionalEntropy_edge_circuit_le_boundary gs A B c D hD
  · rw [min_eq_right hSR_le]
    exact neg_conditionalEntropy_le_min_colSupport_rowSupport_mul_log_bdry_of_dichotomy
      _ hΩ A B S R hBS hBR

theorem mutualInformation_edge_circuit_le_min_depth_dichotomy {q : ℕ}
    (gs : List (EdgeGate L q)) (A B : Finset (Vertex L)) (S R : Finset (Fin L))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hAS : ((∀ i : Fin L, ∃ j, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → j ∈ S)))
    (hAR : ((∀ j : Fin L, ∃ i, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → i ∈ R)))
    (hBS : ((∀ i : Fin L, ∃ j, (i, j) ∉ B) ∧ (∀ i j : Fin L, (i, j) ∈ B → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ B) ∧ (∀ i j : Fin L, (i, j) ∉ B → j ∈ S)))
    (hBR : ((∀ j : Fin L, ∃ i, (i, j) ∉ B) ∧ (∀ i j : Fin L, (i, j) ∈ B → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ B) ∧ (∀ i j : Fin L, (i, j) ∉ B → i ∈ R))) :
    mutualInformation (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)) A B ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (boundary A + boundary B) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact mutualInformation_edge_circuit_le_add_boundary gs A B c D hD
  · rw [min_eq_right hSR_le]
    exact mutualInformation_le_min_colSupport_rowSupport_log_add_bdry_of_dichotomy
      _ hΩ A B S R hAS hAR hBS hBR

theorem mutualInformation_edge_circuit_le_add_min_depth_dichotomy {q : ℕ}
    (gs : List (EdgeGate L q)) (A B : Finset (Vertex L)) (SA RA SB RB : Finset (Fin L))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hAS : ((∀ i : Fin L, ∃ j, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → j ∈ SA)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → j ∈ SA)))
    (hAR : ((∀ j : Fin L, ∃ i, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → i ∈ RA)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → i ∈ RA)))
    (hBS : ((∀ i : Fin L, ∃ j, (i, j) ∉ B) ∧ (∀ i j : Fin L, (i, j) ∈ B → j ∈ SB)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ B) ∧ (∀ i j : Fin L, (i, j) ∉ B → j ∈ SB)))
    (hBR : ((∀ j : Fin L, ∃ i, (i, j) ∉ B) ∧ (∀ i j : Fin L, (i, j) ∈ B → i ∈ RB)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ B) ∧ (∀ i j : Fin L, (i, j) ∉ B → i ∈ RB))) :
    mutualInformation (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)) A B ≤
      (min (2 * (D : ℝ)) (min (SA.card : ℝ) (RA.card : ℝ)) * Real.log q) * boundary A +
        (min (2 * (D : ℝ)) (min (SB.card : ℝ) (RB.card : ℝ)) * Real.log q) * boundary B := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  linarith [mutualInformation_le_add_vonNeumannEntropy _ hΩ A B,
    vonNeumannEntropy_edge_circuit_le_min_depth_dichotomy gs A SA RA c D hD hAS hAR,
    vonNeumannEntropy_edge_circuit_le_min_depth_dichotomy gs B SB RB c D hD hBS hBR]

theorem condMutualInfo_compl_union_edge_circuit_le_add_min_depth_dichotomy {q : ℕ}
    (gs : List (EdgeGate L q)) {A B : Finset (Vertex L)} (hAB : Disjoint A B)
    (SA RA SB RB : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hAS : ((∀ i : Fin L, ∃ j, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → j ∈ SA)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → j ∈ SA)))
    (hAR : ((∀ j : Fin L, ∃ i, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → i ∈ RA)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → i ∈ RA)))
    (hBS : ((∀ i : Fin L, ∃ j, (i, j) ∉ B) ∧ (∀ i j : Fin L, (i, j) ∈ B → j ∈ SB)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ B) ∧ (∀ i j : Fin L, (i, j) ∉ B → j ∈ SB)))
    (hBR : ((∀ j : Fin L, ∃ i, (i, j) ∉ B) ∧ (∀ i j : Fin L, (i, j) ∈ B → i ∈ RB)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ B) ∧ (∀ i j : Fin L, (i, j) ∉ B → i ∈ RB))) :
    conditionalMutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)) A B (A ∪ B)ᶜ ≤
      (min (2 * (D : ℝ)) (min (SA.card : ℝ) (RA.card : ℝ)) * Real.log q) * boundary A +
        (min (2 * (D : ℝ)) (min (SB.card : ℝ) (RB.card : ℝ)) * Real.log q) * boundary B := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation _ hΩ hAB]
  exact mutualInformation_edge_circuit_le_add_min_depth_dichotomy
    gs A B SA RA SB RB c D hD hAS hAR hBS hBR

theorem vonNeumannEntropy_union_edge_circuit_le_min_depth_properBox {q : ℕ}
    (gs : List (EdgeGate L q)) (A B : Finset (Vertex L)) (S R : Finset (Fin L))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hSA : ∀ i j : Fin L, (i, j) ∈ A → j ∈ S)
    (hRA : ∀ i j : Fin L, (i, j) ∈ A → i ∈ R)
    (hSB : ∀ i j : Fin L, (i, j) ∈ B → j ∈ S)
    (hRB : ∀ i j : Fin L, (i, j) ∈ B → i ∈ R) :
    vonNeumannEntropy (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)) (A ∪ B) ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (boundary A + boundary B) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact vonNeumannEntropy_union_edge_circuit_le_add_boundary gs A B c D hD
  · rw [min_eq_right hSR_le]
    exact vonNeumannEntropy_union_le_min_colSupport_rowSupport_log_add_bdry_of_properBox
      _ hΩ A B S R hproperS hproperR hSA hSB hRA hRB

theorem abs_conditionalEntropy_edge_circuit_le_min_depth_properBox {q : ℕ}
    (gs : List (EdgeGate L q)) (A B : Finset (Vertex L)) (S R : Finset (Fin L))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hSA : ∀ i j : Fin L, (i, j) ∈ A → j ∈ S)
    (hRA : ∀ i j : Fin L, (i, j) ∈ A → i ∈ R)
    (hSB : ∀ i j : Fin L, (i, j) ∈ B → j ∈ S)
    (hRB : ∀ i j : Fin L, (i, j) ∈ B → i ∈ R) :
    |conditionalEntropy (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)) A B| ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (boundary A + boundary B) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact abs_conditionalEntropy_edge_circuit_le_add_boundary gs A B c D hD
  · rw [min_eq_right hSR_le]
    exact abs_conditionalEntropy_le_min_colSupport_rowSupport_log_add_bdry_of_properBox
      _ hΩ A B S R hproperS hproperR hSA hSB hRA hRB

theorem abs_mutualInformation_edge_circuit_le_min_depth_properBox {q : ℕ}
    (gs : List (EdgeGate L q)) (A B : Finset (Vertex L)) (S R : Finset (Fin L))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hSA : ∀ i j : Fin L, (i, j) ∈ A → j ∈ S)
    (hRA : ∀ i j : Fin L, (i, j) ∈ A → i ∈ R)
    (hSB : ∀ i j : Fin L, (i, j) ∈ B → j ∈ S)
    (hRB : ∀ i j : Fin L, (i, j) ∈ B → i ∈ R) :
    |mutualInformation (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)) A B| ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (boundary A + boundary B) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact abs_mutualInformation_edge_circuit_le_add_boundary gs A B c D hD
  · rw [min_eq_right hSR_le]
    exact abs_mutualInformation_le_min_colSupport_rowSupport_log_add_bdry_of_properBox
      _ hΩ A B S R hproperS hproperR hSA hSB hRA hRB

theorem vonNeumannEntropy_union₃_edge_circuit_le_min_depth_properBox {q : ℕ}
    (gs : List (EdgeGate L q)) (A B C : Finset (Vertex L)) (S R : Finset (Fin L))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hSA : ∀ i j : Fin L, (i, j) ∈ A → j ∈ S)
    (hRA : ∀ i j : Fin L, (i, j) ∈ A → i ∈ R)
    (hSB : ∀ i j : Fin L, (i, j) ∈ B → j ∈ S)
    (hRB : ∀ i j : Fin L, (i, j) ∈ B → i ∈ R)
    (hSC : ∀ i j : Fin L, (i, j) ∈ C → j ∈ S)
    (hRC : ∀ i j : Fin L, (i, j) ∈ C → i ∈ R) :
    vonNeumannEntropy (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (A ∪ B ∪ C) ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (boundary A + boundary B + boundary C) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact vonNeumannEntropy_union₃_edge_circuit_le_add_boundary gs A B C c D hD
  · rw [min_eq_right hSR_le]
    exact vonNeumannEntropy_union₃_le_min_colSupport_rowSupport_log_add_bdry_of_properBox
      _ hΩ A B C S R hproperS hproperR hSA hSB hSC hRA hRB hRC

theorem abs_mutualInfo_union_right_edge_circuit_le_min_depth_properBox {q : ℕ}
    (gs : List (EdgeGate L q)) (A B C : Finset (Vertex L)) (S R : Finset (Fin L))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hSA : ∀ i j : Fin L, (i, j) ∈ A → j ∈ S)
    (hRA : ∀ i j : Fin L, (i, j) ∈ A → i ∈ R)
    (hSB : ∀ i j : Fin L, (i, j) ∈ B → j ∈ S)
    (hRB : ∀ i j : Fin L, (i, j) ∈ B → i ∈ R)
    (hSC : ∀ i j : Fin L, (i, j) ∈ C → j ∈ S)
    (hRC : ∀ i j : Fin L, (i, j) ∈ C → i ∈ R) :
    |mutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)) A (B ∪ C)| ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (boundary A + boundary B + boundary C) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact abs_mutualInfo_union_right_edge_circuit_le_add_boundary gs A B C c D hD
  · rw [min_eq_right hSR_le]
    exact abs_mutualInfo_union_right_le_min_colSupport_rowSupport_log_bdry_of_properBox
      _ hΩ A B C S R hproperS hproperR hSA hRA hSB hRB hSC hRC

theorem abs_condMutualInfo_edge_circuit_le_symm_min_depth_properBox {q : ℕ}
    (gs : List (EdgeGate L q)) (A B C : Finset (Vertex L)) (S R : Finset (Fin L))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hSA : ∀ i j : Fin L, (i, j) ∈ A → j ∈ S)
    (hRA : ∀ i j : Fin L, (i, j) ∈ A → i ∈ R)
    (hSB : ∀ i j : Fin L, (i, j) ∈ B → j ∈ S)
    (hRB : ∀ i j : Fin L, (i, j) ∈ B → i ∈ R)
    (hSC : ∀ i j : Fin L, (i, j) ∈ C → j ∈ S)
    (hRC : ∀ i j : Fin L, (i, j) ∈ C → i ∈ R) :
    |conditionalMutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)) A B C| ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (boundary A + boundary B + 2 * boundary C) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact abs_condMutualInfo_edge_circuit_le_boundary gs A B C c D hD
  · rw [min_eq_right hSR_le]
    exact abs_condMutualInfo_le_symm_min_colSupport_rowSupport_log_bdry_of_properBox
      _ hΩ A B C S R hproperS hproperR hSA hRA hSB hRB hSC hRC

theorem abs_tripartiteInfo_edge_circuit_le_two_min_depth_properBox {q : ℕ}
    (gs : List (EdgeGate L q)) (A B C : Finset (Vertex L)) (S R : Finset (Fin L))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hSA : ∀ i j : Fin L, (i, j) ∈ A → j ∈ S)
    (hRA : ∀ i j : Fin L, (i, j) ∈ A → i ∈ R)
    (hSB : ∀ i j : Fin L, (i, j) ∈ B → j ∈ S)
    (hRB : ∀ i j : Fin L, (i, j) ∈ B → i ∈ R)
    (hSC : ∀ i j : Fin L, (i, j) ∈ C → j ∈ S)
    (hRC : ∀ i j : Fin L, (i, j) ∈ C → i ∈ R) :
    |tripartiteInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)) A B C| ≤
      2 * (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (boundary A + boundary B + boundary C) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    linarith [abs_tripartiteInfo_edge_circuit_le_add_boundary gs A B C c D hD]
  · rw [min_eq_right hSR_le]
    exact abs_tripartiteInfo_le_two_min_colSupport_rowSupport_log_bdry_of_properBox
      _ hΩ A B C S R hproperS hproperR hSA hSB hSC hRA hRB hRC

theorem vonNeumannEntropy_union_edge_circuit_le_min_depth_everyLine {q : ℕ}
    (gs : List (EdgeGate L q)) (A B : Finset (Vertex L)) (S R : Finset (Fin L))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hrowB : ∀ i : Fin L, ∃ j, (i, j) ∈ B)
    (hcolB : ∀ j : Fin L, ∃ i, (i, j) ∈ B)
    (hSB : ∀ i j : Fin L, (i, j) ∉ B → j ∈ S)
    (hRB : ∀ i j : Fin L, (i, j) ∉ B → i ∈ R) :
    vonNeumannEntropy (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)) (A ∪ B) ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (boundary A + boundary B) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact vonNeumannEntropy_union_edge_circuit_le_add_boundary gs A B c D hD
  · rw [min_eq_right hSR_le]
    exact vonNeumannEntropy_union_le_min_colSupport_rowSupport_compl_log_bdry_of_everyLine
      _ hΩ A B S R hrowB hcolB hSB hRB

theorem abs_conditionalEntropy_edge_circuit_le_min_depth_everyLine {q : ℕ}
    (gs : List (EdgeGate L q)) (A B : Finset (Vertex L)) (S R : Finset (Fin L))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hrowB : ∀ i : Fin L, ∃ j, (i, j) ∈ B)
    (hcolB : ∀ j : Fin L, ∃ i, (i, j) ∈ B)
    (hSB : ∀ i j : Fin L, (i, j) ∉ B → j ∈ S)
    (hRB : ∀ i j : Fin L, (i, j) ∉ B → i ∈ R) :
    |conditionalEntropy (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)) A B| ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (boundary A + boundary B) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact abs_conditionalEntropy_edge_circuit_le_add_boundary gs A B c D hD
  · rw [min_eq_right hSR_le]
    exact abs_conditionalEntropy_le_min_colSupport_rowSupport_compl_log_bdry_of_everyLine
      _ hΩ A B S R hrowB hcolB hSB hRB

theorem abs_mutualInformation_edge_circuit_le_min_depth_everyLine {q : ℕ}
    (gs : List (EdgeGate L q)) (A B : Finset (Vertex L)) (S R : Finset (Fin L))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hAS : ((∀ i : Fin L, ∃ j, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → j ∈ S)))
    (hAR : ((∀ j : Fin L, ∃ i, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → i ∈ R)))
    (hrowB : ∀ i : Fin L, ∃ j, (i, j) ∈ B)
    (hcolB : ∀ j : Fin L, ∃ i, (i, j) ∈ B)
    (hSB : ∀ i j : Fin L, (i, j) ∉ B → j ∈ S)
    (hRB : ∀ i j : Fin L, (i, j) ∉ B → i ∈ R) :
    |mutualInformation (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)) A B| ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (boundary A + boundary B) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact abs_mutualInformation_edge_circuit_le_add_boundary gs A B c D hD
  · rw [min_eq_right hSR_le]
    exact abs_mutualInformation_le_min_colSupport_rowSupport_compl_log_bdry_of_everyLine
      _ hΩ A B S R hAS hAR hrowB hcolB hSB hRB

theorem vonNeumannEntropy_union₃_edge_circuit_le_min_depth_everyLine {q : ℕ}
    (gs : List (EdgeGate L q)) (A B C : Finset (Vertex L)) (S R : Finset (Fin L))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hrowC : ∀ i : Fin L, ∃ j, (i, j) ∈ C)
    (hcolC : ∀ j : Fin L, ∃ i, (i, j) ∈ C)
    (hSC : ∀ i j : Fin L, (i, j) ∉ C → j ∈ S)
    (hRC : ∀ i j : Fin L, (i, j) ∉ C → i ∈ R) :
    vonNeumannEntropy (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (A ∪ B ∪ C) ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (boundary A + boundary B + boundary C) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact vonNeumannEntropy_union₃_edge_circuit_le_add_boundary gs A B C c D hD
  · rw [min_eq_right hSR_le]
    exact vonNeumannEntropy_union₃_le_min_colSupport_rowSupport_compl_log_bdry_of_everyLine
      _ hΩ A B C S R hrowC hcolC hSC hRC

theorem abs_mutualInfo_union_right_edge_circuit_le_min_depth_everyLine {q : ℕ}
    (gs : List (EdgeGate L q)) (A B C : Finset (Vertex L)) (S R : Finset (Fin L))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hAS : ((∀ i : Fin L, ∃ j, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → j ∈ S)))
    (hAR : ((∀ j : Fin L, ∃ i, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → i ∈ R)))
    (hrowC : ∀ i : Fin L, ∃ j, (i, j) ∈ C)
    (hcolC : ∀ j : Fin L, ∃ i, (i, j) ∈ C)
    (hSC : ∀ i j : Fin L, (i, j) ∉ C → j ∈ S)
    (hRC : ∀ i j : Fin L, (i, j) ∉ C → i ∈ R) :
    |mutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)) A (B ∪ C)| ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (boundary A + boundary B + boundary C) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact abs_mutualInfo_union_right_edge_circuit_le_add_boundary gs A B C c D hD
  · rw [min_eq_right hSR_le]
    exact abs_mutualInfo_union_right_le_min_colRow_compl_log_bdry_of_everyLine
      _ hΩ A B C S R hAS hAR hrowC hcolC hSC hRC

theorem abs_condMutualInfo_edge_circuit_le_symm_min_depth_everyLine {q : ℕ}
    (gs : List (EdgeGate L q)) (A B C : Finset (Vertex L)) (S R : Finset (Fin L))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hrowC : ∀ i : Fin L, ∃ j, (i, j) ∈ C)
    (hcolC : ∀ j : Fin L, ∃ i, (i, j) ∈ C)
    (hSC : ∀ i j : Fin L, (i, j) ∉ C → j ∈ S)
    (hRC : ∀ i j : Fin L, (i, j) ∉ C → i ∈ R) :
    |conditionalMutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)) A B C| ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (boundary A + boundary B + 2 * boundary C) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact abs_condMutualInfo_edge_circuit_le_boundary gs A B C c D hD
  · rw [min_eq_right hSR_le]
    exact abs_condMutualInfo_le_symm_min_colSupport_rowSupport_compl_log_bdry_of_everyLine
      _ hΩ A B C S R hrowC hcolC hSC hRC

theorem abs_tripartiteInfo_edge_circuit_le_two_min_depth_everyLine {q : ℕ}
    (gs : List (EdgeGate L q)) (A B C : Finset (Vertex L)) (S R : Finset (Fin L))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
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
    |tripartiteInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)) A B C| ≤
      2 * (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (boundary A + boundary B + boundary C) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    linarith [abs_tripartiteInfo_edge_circuit_le_add_boundary gs A B C c D hD]
  · rw [min_eq_right hSR_le]
    exact abs_tripartiteInfo_le_two_min_colSupport_rowSupport_compl_log_bdry_of_everyLine
      _ hΩ A B C S R hAS hAR hrowB hcolB hSB hRB hrowC hcolC hSC hRC

theorem vonNeumannEntropy_biUnion_le_colSupport_mul_log_sum_bdry_of_properColStrip
    {q : ℕ} {ι : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L)) (S : Finset (Fin L))
    (hproper : ∃ j₀ : Fin L, j₀ ∉ S)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S) :
    vonNeumannEntropy Ω (s.biUnion f) ≤
      ((S.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) := by
  classical
  have hS : ∀ i j : Fin L, (i, j) ∈ s.biUnion f → j ∈ S := by
    intro i j hij
    rcases Finset.mem_biUnion.mp hij with ⟨k, hk, hijk⟩
    exact hfS k hk i j hijk
  have h1 := vonNeumannEntropy_le_colSupport_mul_log_boundary_of_properColStrip
    Ω hΩ (s.biUnion f) S hproper hS
  have hbu : boundary (s.biUnion f) ≤ ∑ k ∈ s, boundary (f k) := boundary_biUnion_le s f
  have hnonneg : 0 ≤ (S.card : ℝ) * Real.log q :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q)
  linarith [mul_le_mul_of_nonneg_left hbu hnonneg]

theorem vonNeumannEntropy_biUnion_le_rowSupport_mul_log_sum_bdry_of_properRowStrip
    {q : ℕ} {ι : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L)) (R : Finset (Fin L))
    (hproper : ∃ i₀ : Fin L, i₀ ∉ R)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R) :
    vonNeumannEntropy Ω (s.biUnion f) ≤
      ((R.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) := by
  classical
  have hR : ∀ i j : Fin L, (i, j) ∈ s.biUnion f → i ∈ R := by
    intro i j hij
    rcases Finset.mem_biUnion.mp hij with ⟨k, hk, hijk⟩
    exact hfR k hk i j hijk
  have h1 := vonNeumannEntropy_le_rowSupport_mul_log_boundary_of_properRowStrip
    Ω hΩ (s.biUnion f) R hproper hR
  have hbu : boundary (s.biUnion f) ≤ ∑ k ∈ s, boundary (f k) := boundary_biUnion_le s f
  have hnonneg : 0 ≤ (R.card : ℝ) * Real.log q :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q)
  linarith [mul_le_mul_of_nonneg_left hbu hnonneg]

theorem vonNeumannEntropy_biUnion_le_min_colSupport_rowSupport_log_sum_bdry_of_properBox
    {q : ℕ} {ι : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L)) (S R : Finset (Fin L))
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R) :
    vonNeumannEntropy Ω (s.biUnion f) ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) := by
  rcases le_total (S.card : ℝ) (R.card : ℝ) with hSR | hRS
  · rw [min_eq_left hSR]
    exact vonNeumannEntropy_biUnion_le_colSupport_mul_log_sum_bdry_of_properColStrip
      Ω hΩ s f S hproperS hfS
  · rw [min_eq_right hRS]
    exact vonNeumannEntropy_biUnion_le_rowSupport_mul_log_sum_bdry_of_properRowStrip
      Ω hΩ s f R hproperR hfR

theorem vonNeumannEntropy_biUnion_le_colSupport_compl_log_sum_bdry_of_everyRow
    {q : ℕ} {ι : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L)) (S : Finset (Fin L))
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrow₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hS₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S) :
    vonNeumannEntropy Ω (s.biUnion f) ≤
      ((S.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) := by
  classical
  have hrow : ∀ i : Fin L, ∃ j, (i, j) ∈ s.biUnion f := by
    intro i
    rcases hrow₀ i with ⟨j, hj⟩
    exact ⟨j, Finset.mem_biUnion.mpr ⟨k₀, hk₀, hj⟩⟩
  have hS : ∀ i j : Fin L, (i, j) ∉ s.biUnion f → j ∈ S := by
    intro i j hij
    exact hS₀ i j (fun hmem => hij (Finset.mem_biUnion.mpr ⟨k₀, hk₀, hmem⟩))
  have h1 := vonNeumannEntropy_le_colSupport_compl_mul_log_boundary_of_everyRow
    Ω hΩ (s.biUnion f) S hrow hS
  have hbu : boundary (s.biUnion f) ≤ ∑ k ∈ s, boundary (f k) := boundary_biUnion_le s f
  have hnonneg : 0 ≤ (S.card : ℝ) * Real.log q :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q)
  linarith [mul_le_mul_of_nonneg_left hbu hnonneg]

theorem vonNeumannEntropy_biUnion_le_rowSupport_compl_log_sum_bdry_of_everyCol
    {q : ℕ} {ι : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L)) (R : Finset (Fin L))
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hcol₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hR₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R) :
    vonNeumannEntropy Ω (s.biUnion f) ≤
      ((R.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) := by
  classical
  have hcol : ∀ j : Fin L, ∃ i, (i, j) ∈ s.biUnion f := by
    intro j
    rcases hcol₀ j with ⟨i, hi⟩
    exact ⟨i, Finset.mem_biUnion.mpr ⟨k₀, hk₀, hi⟩⟩
  have hR : ∀ i j : Fin L, (i, j) ∉ s.biUnion f → i ∈ R := by
    intro i j hij
    exact hR₀ i j (fun hmem => hij (Finset.mem_biUnion.mpr ⟨k₀, hk₀, hmem⟩))
  have h1 := vonNeumannEntropy_le_rowSupport_compl_mul_log_boundary_of_everyCol
    Ω hΩ (s.biUnion f) R hcol hR
  have hbu : boundary (s.biUnion f) ≤ ∑ k ∈ s, boundary (f k) := boundary_biUnion_le s f
  have hnonneg : 0 ≤ (R.card : ℝ) * Real.log q :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q)
  linarith [mul_le_mul_of_nonneg_left hbu hnonneg]

theorem vonNeumannEntropy_biUnion_le_min_colRow_compl_log_sum_bdry_of_everyLine
    {q : ℕ} {ι : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L)) (S R : Finset (Fin L))
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrow₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcol₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S)
    (hR₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R) :
    vonNeumannEntropy Ω (s.biUnion f) ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) := by
  rcases le_total (S.card : ℝ) (R.card : ℝ) with hSR | hRS
  · rw [min_eq_left hSR]
    exact vonNeumannEntropy_biUnion_le_colSupport_compl_log_sum_bdry_of_everyRow
      Ω hΩ s f S hk₀ hrow₀ hS₀
  · rw [min_eq_right hRS]
    exact vonNeumannEntropy_biUnion_le_rowSupport_compl_log_sum_bdry_of_everyCol
      Ω hΩ s f R hk₀ hcol₀ hR₀

theorem vonNeumannEntropy_union_biUnion_le_min_colRow_log_bdry_of_properBox
    {q : ℕ} {ι : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A : Finset (Vertex L)) (s : Finset ι) (f : ι → Finset (Vertex L))
    (S R : Finset (Fin L))
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hSA : ∀ i j : Fin L, (i, j) ∈ A → j ∈ S)
    (hRA : ∀ i j : Fin L, (i, j) ∈ A → i ∈ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R) :
    vonNeumannEntropy Ω (A ∪ s.biUnion f) ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (boundary A + ∑ k ∈ s, boundary (f k)) := by
  classical
  have hS : ∀ i j : Fin L, (i, j) ∈ s.biUnion f → j ∈ S := by
    intro i j hij
    rcases Finset.mem_biUnion.mp hij with ⟨k, hk, hijk⟩
    exact hfS k hk i j hijk
  have hR : ∀ i j : Fin L, (i, j) ∈ s.biUnion f → i ∈ R := by
    intro i j hij
    rcases Finset.mem_biUnion.mp hij with ⟨k, hk, hijk⟩
    exact hfR k hk i j hijk
  have h1 := vonNeumannEntropy_union_le_min_colSupport_rowSupport_log_add_bdry_of_properBox
    Ω hΩ A (s.biUnion f) S R hproperS hproperR hSA hS hRA hR
  have hbu : boundary (s.biUnion f) ≤ ∑ k ∈ s, boundary (f k) := boundary_biUnion_le s f
  have hnonneg : 0 ≤ min (S.card : ℝ) (R.card : ℝ) * Real.log q :=
    mul_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.log_natCast_nonneg q)
  linarith [mul_le_mul_of_nonneg_left hbu hnonneg]

theorem vonNeumannEntropy_union_biUnion_le_min_colRow_compl_log_bdry_of_everyLine
    {q : ℕ} {ι : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A : Finset (Vertex L)) (s : Finset ι) (f : ι → Finset (Vertex L))
    (S R : Finset (Fin L)) {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrow₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcol₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S)
    (hR₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R) :
    vonNeumannEntropy Ω (A ∪ s.biUnion f) ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (boundary A + ∑ k ∈ s, boundary (f k)) := by
  classical
  have hrow : ∀ i : Fin L, ∃ j, (i, j) ∈ s.biUnion f := by
    intro i
    rcases hrow₀ i with ⟨j, hj⟩
    exact ⟨j, Finset.mem_biUnion.mpr ⟨k₀, hk₀, hj⟩⟩
  have hcol : ∀ j : Fin L, ∃ i, (i, j) ∈ s.biUnion f := by
    intro j
    rcases hcol₀ j with ⟨i, hi⟩
    exact ⟨i, Finset.mem_biUnion.mpr ⟨k₀, hk₀, hi⟩⟩
  have hS : ∀ i j : Fin L, (i, j) ∉ s.biUnion f → j ∈ S := by
    intro i j hij
    exact hS₀ i j (fun hmem => hij (Finset.mem_biUnion.mpr ⟨k₀, hk₀, hmem⟩))
  have hR : ∀ i j : Fin L, (i, j) ∉ s.biUnion f → i ∈ R := by
    intro i j hij
    exact hR₀ i j (fun hmem => hij (Finset.mem_biUnion.mpr ⟨k₀, hk₀, hmem⟩))
  have h1 := vonNeumannEntropy_union_le_min_colSupport_rowSupport_compl_log_bdry_of_everyLine
    Ω hΩ A (s.biUnion f) S R hrow hcol hS hR
  have hbu : boundary (s.biUnion f) ≤ ∑ k ∈ s, boundary (f k) := boundary_biUnion_le s f
  have hnonneg : 0 ≤ min (S.card : ℝ) (R.card : ℝ) * Real.log q :=
    mul_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.log_natCast_nonneg q)
  linarith [mul_le_mul_of_nonneg_left hbu hnonneg]

theorem vonNeumannEntropy_union_biUnion_edge_circuit_le_add_sum_boundary
    {q : ℕ} {ι : Type*} (gs : List (EdgeGate L q))
    (A : Finset (Vertex L)) (s : Finset ι) (f : ι → Finset (Vertex L))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D) :
    vonNeumannEntropy (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (A ∪ s.biUnion f) ≤
      (2 * D * Real.log q) * (boundary A + ∑ k ∈ s, boundary (f k)) := by
  classical
  have h1 := vonNeumannEntropy_union_edge_circuit_le_add_boundary gs A (s.biUnion f) c D hD
  have hbu : boundary (s.biUnion f) ≤ ∑ k ∈ s, boundary (f k) := boundary_biUnion_le s f
  have hnonneg : 0 ≤ 2 * (D : ℝ) * Real.log q := by positivity
  linarith [mul_le_mul_of_nonneg_left hbu hnonneg]

theorem abs_condEntropy_biUnion_right_le_min_colRow_log_bdry_of_properBox
    {q : ℕ} {ι : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A : Finset (Vertex L)) (s : Finset ι) (f : ι → Finset (Vertex L))
    (S R : Finset (Fin L))
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hSA : ∀ i j : Fin L, (i, j) ∈ A → j ∈ S)
    (hRA : ∀ i j : Fin L, (i, j) ∈ A → i ∈ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R) :
    |conditionalEntropy Ω A (s.biUnion f)| ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (boundary A + ∑ k ∈ s, boundary (f k)) := by
  classical
  have hS : ∀ i j : Fin L, (i, j) ∈ s.biUnion f → j ∈ S := by
    intro i j hij
    rcases Finset.mem_biUnion.mp hij with ⟨k, hk, hijk⟩
    exact hfS k hk i j hijk
  have hR : ∀ i j : Fin L, (i, j) ∈ s.biUnion f → i ∈ R := by
    intro i j hij
    rcases Finset.mem_biUnion.mp hij with ⟨k, hk, hijk⟩
    exact hfR k hk i j hijk
  have h1 := abs_conditionalEntropy_le_min_colSupport_rowSupport_log_add_bdry_of_properBox
    Ω hΩ A (s.biUnion f) S R hproperS hproperR hSA hS hRA hR
  have hbu : boundary (s.biUnion f) ≤ ∑ k ∈ s, boundary (f k) := boundary_biUnion_le s f
  have hnonneg : 0 ≤ min (S.card : ℝ) (R.card : ℝ) * Real.log q :=
    mul_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.log_natCast_nonneg q)
  linarith [mul_le_mul_of_nonneg_left hbu hnonneg]

theorem abs_condEntropy_biUnion_right_le_min_colRow_compl_log_bdry_of_everyLine
    {q : ℕ} {ι : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A : Finset (Vertex L)) (s : Finset ι) (f : ι → Finset (Vertex L))
    (S R : Finset (Fin L)) {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrow₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcol₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S)
    (hR₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R) :
    |conditionalEntropy Ω A (s.biUnion f)| ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (boundary A + ∑ k ∈ s, boundary (f k)) := by
  classical
  have hrow : ∀ i : Fin L, ∃ j, (i, j) ∈ s.biUnion f := by
    intro i
    rcases hrow₀ i with ⟨j, hj⟩
    exact ⟨j, Finset.mem_biUnion.mpr ⟨k₀, hk₀, hj⟩⟩
  have hcol : ∀ j : Fin L, ∃ i, (i, j) ∈ s.biUnion f := by
    intro j
    rcases hcol₀ j with ⟨i, hi⟩
    exact ⟨i, Finset.mem_biUnion.mpr ⟨k₀, hk₀, hi⟩⟩
  have hS : ∀ i j : Fin L, (i, j) ∉ s.biUnion f → j ∈ S := by
    intro i j hij
    exact hS₀ i j (fun hmem => hij (Finset.mem_biUnion.mpr ⟨k₀, hk₀, hmem⟩))
  have hR : ∀ i j : Fin L, (i, j) ∉ s.biUnion f → i ∈ R := by
    intro i j hij
    exact hR₀ i j (fun hmem => hij (Finset.mem_biUnion.mpr ⟨k₀, hk₀, hmem⟩))
  have h1 := abs_conditionalEntropy_le_min_colSupport_rowSupport_compl_log_bdry_of_everyLine
    Ω hΩ A (s.biUnion f) S R hrow hcol hS hR
  have hbu : boundary (s.biUnion f) ≤ ∑ k ∈ s, boundary (f k) := boundary_biUnion_le s f
  have hnonneg : 0 ≤ min (S.card : ℝ) (R.card : ℝ) * Real.log q :=
    mul_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.log_natCast_nonneg q)
  linarith [mul_le_mul_of_nonneg_left hbu hnonneg]

theorem abs_condEntropy_biUnion_right_edge_circuit_le_add_sum_boundary
    {q : ℕ} {ι : Type*} (gs : List (EdgeGate L q))
    (A : Finset (Vertex L)) (s : Finset ι) (f : ι → Finset (Vertex L))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D) :
    |conditionalEntropy
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)) A (s.biUnion f)| ≤
      (2 * D * Real.log q) * (boundary A + ∑ k ∈ s, boundary (f k)) := by
  classical
  have h1 := abs_conditionalEntropy_edge_circuit_le_add_boundary gs A (s.biUnion f) c D hD
  have hbu : boundary (s.biUnion f) ≤ ∑ k ∈ s, boundary (f k) := boundary_biUnion_le s f
  have hnonneg : 0 ≤ 2 * (D : ℝ) * Real.log q := by positivity
  linarith [mul_le_mul_of_nonneg_left hbu hnonneg]

theorem abs_mutualInfo_biUnion_right_le_min_colRow_log_bdry_of_properBox
    {q : ℕ} {ι : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A : Finset (Vertex L)) (s : Finset ι) (f : ι → Finset (Vertex L))
    (S R : Finset (Fin L))
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hSA : ∀ i j : Fin L, (i, j) ∈ A → j ∈ S)
    (hRA : ∀ i j : Fin L, (i, j) ∈ A → i ∈ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R) :
    |mutualInformation Ω A (s.biUnion f)| ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (boundary A + ∑ k ∈ s, boundary (f k)) := by
  classical
  have hS : ∀ i j : Fin L, (i, j) ∈ s.biUnion f → j ∈ S := by
    intro i j hij
    rcases Finset.mem_biUnion.mp hij with ⟨k, hk, hijk⟩
    exact hfS k hk i j hijk
  have hR : ∀ i j : Fin L, (i, j) ∈ s.biUnion f → i ∈ R := by
    intro i j hij
    rcases Finset.mem_biUnion.mp hij with ⟨k, hk, hijk⟩
    exact hfR k hk i j hijk
  have h1 := abs_mutualInformation_le_min_colSupport_rowSupport_log_add_bdry_of_properBox
    Ω hΩ A (s.biUnion f) S R hproperS hproperR hSA hS hRA hR
  have hbu : boundary (s.biUnion f) ≤ ∑ k ∈ s, boundary (f k) := boundary_biUnion_le s f
  have hnonneg : 0 ≤ min (S.card : ℝ) (R.card : ℝ) * Real.log q :=
    mul_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.log_natCast_nonneg q)
  linarith [mul_le_mul_of_nonneg_left hbu hnonneg]

theorem abs_mutualInfo_biUnion_right_le_min_colRow_compl_log_bdry_of_everyLine
    {q : ℕ} {ι : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A : Finset (Vertex L)) (s : Finset ι) (f : ι → Finset (Vertex L))
    (S R : Finset (Fin L))
    (hAS : ((∀ i : Fin L, ∃ j, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → j ∈ S)))
    (hAR : ((∀ j : Fin L, ∃ i, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → i ∈ R)))
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrow₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcol₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S)
    (hR₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R) :
    |mutualInformation Ω A (s.biUnion f)| ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (boundary A + ∑ k ∈ s, boundary (f k)) := by
  classical
  have hrow : ∀ i : Fin L, ∃ j, (i, j) ∈ s.biUnion f := by
    intro i
    rcases hrow₀ i with ⟨j, hj⟩
    exact ⟨j, Finset.mem_biUnion.mpr ⟨k₀, hk₀, hj⟩⟩
  have hcol : ∀ j : Fin L, ∃ i, (i, j) ∈ s.biUnion f := by
    intro j
    rcases hcol₀ j with ⟨i, hi⟩
    exact ⟨i, Finset.mem_biUnion.mpr ⟨k₀, hk₀, hi⟩⟩
  have hS : ∀ i j : Fin L, (i, j) ∉ s.biUnion f → j ∈ S := by
    intro i j hij
    exact hS₀ i j (fun hmem => hij (Finset.mem_biUnion.mpr ⟨k₀, hk₀, hmem⟩))
  have hR : ∀ i j : Fin L, (i, j) ∉ s.biUnion f → i ∈ R := by
    intro i j hij
    exact hR₀ i j (fun hmem => hij (Finset.mem_biUnion.mpr ⟨k₀, hk₀, hmem⟩))
  have h1 := abs_mutualInformation_le_min_colSupport_rowSupport_compl_log_bdry_of_everyLine
    Ω hΩ A (s.biUnion f) S R hAS hAR hrow hcol hS hR
  have hbu : boundary (s.biUnion f) ≤ ∑ k ∈ s, boundary (f k) := boundary_biUnion_le s f
  have hnonneg : 0 ≤ min (S.card : ℝ) (R.card : ℝ) * Real.log q :=
    mul_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.log_natCast_nonneg q)
  linarith [mul_le_mul_of_nonneg_left hbu hnonneg]

theorem abs_mutualInfo_biUnion_right_edge_circuit_le_add_sum_boundary
    {q : ℕ} {ι : Type*} (gs : List (EdgeGate L q))
    (A : Finset (Vertex L)) (s : Finset ι) (f : ι → Finset (Vertex L))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D) :
    |mutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)) A (s.biUnion f)| ≤
      (2 * D * Real.log q) * (boundary A + ∑ k ∈ s, boundary (f k)) := by
  classical
  have h1 := abs_mutualInformation_edge_circuit_le_add_boundary gs A (s.biUnion f) c D hD
  have hbu : boundary (s.biUnion f) ≤ ∑ k ∈ s, boundary (f k) := boundary_biUnion_le s f
  have hnonneg : 0 ≤ 2 * (D : ℝ) * Real.log q := by positivity
  linarith [mul_le_mul_of_nonneg_left hbu hnonneg]

theorem abs_condMutualInfo_biUnion_cond_le_symm_min_colRow_log_bdry_of_properBox
    {q : ℕ} {ι : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A B : Finset (Vertex L)) (s : Finset ι) (f : ι → Finset (Vertex L))
    (S R : Finset (Fin L))
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hSA : ∀ i j : Fin L, (i, j) ∈ A → j ∈ S)
    (hRA : ∀ i j : Fin L, (i, j) ∈ A → i ∈ R)
    (hSB : ∀ i j : Fin L, (i, j) ∈ B → j ∈ S)
    (hRB : ∀ i j : Fin L, (i, j) ∈ B → i ∈ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R) :
    |conditionalMutualInformation Ω A B (s.biUnion f)| ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (boundary A + boundary B + 2 * ∑ k ∈ s, boundary (f k)) := by
  classical
  have hS : ∀ i j : Fin L, (i, j) ∈ s.biUnion f → j ∈ S := by
    intro i j hij
    rcases Finset.mem_biUnion.mp hij with ⟨k, hk, hijk⟩
    exact hfS k hk i j hijk
  have hR : ∀ i j : Fin L, (i, j) ∈ s.biUnion f → i ∈ R := by
    intro i j hij
    rcases Finset.mem_biUnion.mp hij with ⟨k, hk, hijk⟩
    exact hfR k hk i j hijk
  have h1 := abs_condMutualInfo_le_symm_min_colSupport_rowSupport_log_bdry_of_properBox
    Ω hΩ A B (s.biUnion f) S R hproperS hproperR hSA hRA hSB hRB hS hR
  have hbu : boundary (s.biUnion f) ≤ ∑ k ∈ s, boundary (f k) := boundary_biUnion_le s f
  have h2bu : 2 * boundary (s.biUnion f) ≤ 2 * ∑ k ∈ s, boundary (f k) := by linarith
  have hnonneg : 0 ≤ min (S.card : ℝ) (R.card : ℝ) * Real.log q :=
    mul_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.log_natCast_nonneg q)
  linarith [mul_le_mul_of_nonneg_left h2bu hnonneg]

theorem abs_condMutualInfo_biUnion_cond_le_symm_min_colRow_compl_log_bdry_of_everyLine
    {q : ℕ} {ι : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A B : Finset (Vertex L)) (s : Finset ι) (f : ι → Finset (Vertex L))
    (S R : Finset (Fin L)) {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrow₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcol₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S)
    (hR₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R) :
    |conditionalMutualInformation Ω A B (s.biUnion f)| ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (boundary A + boundary B + 2 * ∑ k ∈ s, boundary (f k)) := by
  classical
  have hrow : ∀ i : Fin L, ∃ j, (i, j) ∈ s.biUnion f := by
    intro i
    rcases hrow₀ i with ⟨j, hj⟩
    exact ⟨j, Finset.mem_biUnion.mpr ⟨k₀, hk₀, hj⟩⟩
  have hcol : ∀ j : Fin L, ∃ i, (i, j) ∈ s.biUnion f := by
    intro j
    rcases hcol₀ j with ⟨i, hi⟩
    exact ⟨i, Finset.mem_biUnion.mpr ⟨k₀, hk₀, hi⟩⟩
  have hS : ∀ i j : Fin L, (i, j) ∉ s.biUnion f → j ∈ S := by
    intro i j hij
    exact hS₀ i j (fun hmem => hij (Finset.mem_biUnion.mpr ⟨k₀, hk₀, hmem⟩))
  have hR : ∀ i j : Fin L, (i, j) ∉ s.biUnion f → i ∈ R := by
    intro i j hij
    exact hR₀ i j (fun hmem => hij (Finset.mem_biUnion.mpr ⟨k₀, hk₀, hmem⟩))
  have h1 := abs_condMutualInfo_le_symm_min_colSupport_rowSupport_compl_log_bdry_of_everyLine
    Ω hΩ A B (s.biUnion f) S R hrow hcol hS hR
  have hbu : boundary (s.biUnion f) ≤ ∑ k ∈ s, boundary (f k) := boundary_biUnion_le s f
  have h2bu : 2 * boundary (s.biUnion f) ≤ 2 * ∑ k ∈ s, boundary (f k) := by linarith
  have hnonneg : 0 ≤ min (S.card : ℝ) (R.card : ℝ) * Real.log q :=
    mul_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.log_natCast_nonneg q)
  linarith [mul_le_mul_of_nonneg_left h2bu hnonneg]

theorem abs_condMutualInfo_biUnion_cond_edge_circuit_le_add_sum_boundary
    {q : ℕ} {ι : Type*} (gs : List (EdgeGate L q))
    (A B : Finset (Vertex L)) (s : Finset ι) (f : ι → Finset (Vertex L))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D) :
    |conditionalMutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)) A B (s.biUnion f)| ≤
      (2 * D * Real.log q) *
        (boundary A + boundary B + 2 * ∑ k ∈ s, boundary (f k)) := by
  classical
  have h1 := abs_condMutualInfo_edge_circuit_le_boundary gs A B (s.biUnion f) c D hD
  have hbu : boundary (s.biUnion f) ≤ ∑ k ∈ s, boundary (f k) := boundary_biUnion_le s f
  have h2bu : 2 * boundary (s.biUnion f) ≤ 2 * ∑ k ∈ s, boundary (f k) := by linarith
  have hnonneg : 0 ≤ 2 * (D : ℝ) * Real.log q := by positivity
  linarith [mul_le_mul_of_nonneg_left h2bu hnonneg]

theorem vonNeumannEntropy_biUnion_edge_circuit_le_min_depth_properBox
    {q : ℕ} {ι : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L)) (S R : Finset (Fin L))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R) :
    vonNeumannEntropy (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        ∑ k ∈ s, boundary (f k) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact vonNeumannEntropy_biUnion_edge_circuit_le_sum_boundary gs s f c D hD
  · rw [min_eq_right hSR_le]
    exact vonNeumannEntropy_biUnion_le_min_colSupport_rowSupport_log_sum_bdry_of_properBox
      _ hΩ s f S R hproperS hproperR hfS hfR

theorem vonNeumannEntropy_biUnion_edge_circuit_le_min_depth_everyLine
    {q : ℕ} {ι : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L)) (S R : Finset (Fin L))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrow₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcol₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S)
    (hR₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R) :
    vonNeumannEntropy (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        ∑ k ∈ s, boundary (f k) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact vonNeumannEntropy_biUnion_edge_circuit_le_sum_boundary gs s f c D hD
  · rw [min_eq_right hSR_le]
    exact vonNeumannEntropy_biUnion_le_min_colRow_compl_log_sum_bdry_of_everyLine
      _ hΩ s f S R hk₀ hrow₀ hcol₀ hS₀ hR₀

theorem vonNeumannEntropy_union_biUnion_edge_circuit_le_min_depth_properBox
    {q : ℕ} {ι : Type*} (gs : List (EdgeGate L q))
    (A : Finset (Vertex L)) (s : Finset ι) (f : ι → Finset (Vertex L))
    (S R : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hSA : ∀ i j : Fin L, (i, j) ∈ A → j ∈ S)
    (hRA : ∀ i j : Fin L, (i, j) ∈ A → i ∈ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R) :
    vonNeumannEntropy (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (A ∪ s.biUnion f) ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (boundary A + ∑ k ∈ s, boundary (f k)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact vonNeumannEntropy_union_biUnion_edge_circuit_le_add_sum_boundary gs A s f c D hD
  · rw [min_eq_right hSR_le]
    exact vonNeumannEntropy_union_biUnion_le_min_colRow_log_bdry_of_properBox
      _ hΩ A s f S R hproperS hproperR hSA hRA hfS hfR

theorem vonNeumannEntropy_union_biUnion_edge_circuit_le_min_depth_everyLine
    {q : ℕ} {ι : Type*} (gs : List (EdgeGate L q))
    (A : Finset (Vertex L)) (s : Finset ι) (f : ι → Finset (Vertex L))
    (S R : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrow₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcol₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S)
    (hR₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R) :
    vonNeumannEntropy (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (A ∪ s.biUnion f) ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (boundary A + ∑ k ∈ s, boundary (f k)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact vonNeumannEntropy_union_biUnion_edge_circuit_le_add_sum_boundary gs A s f c D hD
  · rw [min_eq_right hSR_le]
    exact vonNeumannEntropy_union_biUnion_le_min_colRow_compl_log_bdry_of_everyLine
      _ hΩ A s f S R hk₀ hrow₀ hcol₀ hS₀ hR₀

theorem abs_condEntropy_biUnion_right_edge_circuit_le_min_depth_properBox
    {q : ℕ} {ι : Type*} (gs : List (EdgeGate L q))
    (A : Finset (Vertex L)) (s : Finset ι) (f : ι → Finset (Vertex L))
    (S R : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hSA : ∀ i j : Fin L, (i, j) ∈ A → j ∈ S)
    (hRA : ∀ i j : Fin L, (i, j) ∈ A → i ∈ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R) :
    |conditionalEntropy
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)) A (s.biUnion f)| ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (boundary A + ∑ k ∈ s, boundary (f k)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact abs_condEntropy_biUnion_right_edge_circuit_le_add_sum_boundary gs A s f c D hD
  · rw [min_eq_right hSR_le]
    exact abs_condEntropy_biUnion_right_le_min_colRow_log_bdry_of_properBox
      _ hΩ A s f S R hproperS hproperR hSA hRA hfS hfR

theorem abs_condEntropy_biUnion_right_edge_circuit_le_min_depth_everyLine
    {q : ℕ} {ι : Type*} (gs : List (EdgeGate L q))
    (A : Finset (Vertex L)) (s : Finset ι) (f : ι → Finset (Vertex L))
    (S R : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrow₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcol₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S)
    (hR₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R) :
    |conditionalEntropy
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)) A (s.biUnion f)| ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (boundary A + ∑ k ∈ s, boundary (f k)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact abs_condEntropy_biUnion_right_edge_circuit_le_add_sum_boundary gs A s f c D hD
  · rw [min_eq_right hSR_le]
    exact abs_condEntropy_biUnion_right_le_min_colRow_compl_log_bdry_of_everyLine
      _ hΩ A s f S R hk₀ hrow₀ hcol₀ hS₀ hR₀

theorem abs_mutualInfo_biUnion_right_edge_circuit_le_min_depth_properBox
    {q : ℕ} {ι : Type*} (gs : List (EdgeGate L q))
    (A : Finset (Vertex L)) (s : Finset ι) (f : ι → Finset (Vertex L))
    (S R : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hSA : ∀ i j : Fin L, (i, j) ∈ A → j ∈ S)
    (hRA : ∀ i j : Fin L, (i, j) ∈ A → i ∈ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R) :
    |mutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)) A (s.biUnion f)| ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (boundary A + ∑ k ∈ s, boundary (f k)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact abs_mutualInfo_biUnion_right_edge_circuit_le_add_sum_boundary gs A s f c D hD
  · rw [min_eq_right hSR_le]
    exact abs_mutualInfo_biUnion_right_le_min_colRow_log_bdry_of_properBox
      _ hΩ A s f S R hproperS hproperR hSA hRA hfS hfR

theorem abs_mutualInfo_biUnion_right_edge_circuit_le_min_depth_everyLine
    {q : ℕ} {ι : Type*} (gs : List (EdgeGate L q))
    (A : Finset (Vertex L)) (s : Finset ι) (f : ι → Finset (Vertex L))
    (S R : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hAS : ((∀ i : Fin L, ∃ j, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → j ∈ S)))
    (hAR : ((∀ j : Fin L, ∃ i, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → i ∈ R)))
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrow₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcol₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S)
    (hR₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R) :
    |mutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)) A (s.biUnion f)| ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (boundary A + ∑ k ∈ s, boundary (f k)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact abs_mutualInfo_biUnion_right_edge_circuit_le_add_sum_boundary gs A s f c D hD
  · rw [min_eq_right hSR_le]
    exact abs_mutualInfo_biUnion_right_le_min_colRow_compl_log_bdry_of_everyLine
      _ hΩ A s f S R hAS hAR hk₀ hrow₀ hcol₀ hS₀ hR₀

theorem abs_condMutualInfo_biUnion_cond_edge_circuit_le_symm_min_depth_properBox
    {q : ℕ} {ι : Type*} (gs : List (EdgeGate L q))
    (A B : Finset (Vertex L)) (s : Finset ι) (f : ι → Finset (Vertex L))
    (S R : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hSA : ∀ i j : Fin L, (i, j) ∈ A → j ∈ S)
    (hRA : ∀ i j : Fin L, (i, j) ∈ A → i ∈ R)
    (hSB : ∀ i j : Fin L, (i, j) ∈ B → j ∈ S)
    (hRB : ∀ i j : Fin L, (i, j) ∈ B → i ∈ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R) :
    |conditionalMutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)) A B (s.biUnion f)| ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (boundary A + boundary B + 2 * ∑ k ∈ s, boundary (f k)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact abs_condMutualInfo_biUnion_cond_edge_circuit_le_add_sum_boundary gs A B s f c D hD
  · rw [min_eq_right hSR_le]
    exact abs_condMutualInfo_biUnion_cond_le_symm_min_colRow_log_bdry_of_properBox
      _ hΩ A B s f S R hproperS hproperR hSA hRA hSB hRB hfS hfR

theorem abs_condMutualInfo_biUnion_cond_edge_circuit_le_symm_min_depth_everyLine
    {q : ℕ} {ι : Type*} (gs : List (EdgeGate L q))
    (A B : Finset (Vertex L)) (s : Finset ι) (f : ι → Finset (Vertex L))
    (S R : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrow₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcol₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S)
    (hR₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R) :
    |conditionalMutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)) A B (s.biUnion f)| ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (boundary A + boundary B + 2 * ∑ k ∈ s, boundary (f k)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact abs_condMutualInfo_biUnion_cond_edge_circuit_le_add_sum_boundary gs A B s f c D hD
  · rw [min_eq_right hSR_le]
    exact abs_condMutualInfo_biUnion_cond_le_symm_min_colRow_compl_log_bdry_of_everyLine
      _ hΩ A B s f S R hk₀ hrow₀ hcol₀ hS₀ hR₀

theorem abs_tripartiteInfo_biUnion_right_le_two_min_colRow_log_bdry_of_properBox
    {q : ℕ} {ι : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A B : Finset (Vertex L)) (s : Finset ι) (f : ι → Finset (Vertex L))
    (S R : Finset (Fin L))
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hSA : ∀ i j : Fin L, (i, j) ∈ A → j ∈ S)
    (hRA : ∀ i j : Fin L, (i, j) ∈ A → i ∈ R)
    (hSB : ∀ i j : Fin L, (i, j) ∈ B → j ∈ S)
    (hRB : ∀ i j : Fin L, (i, j) ∈ B → i ∈ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R) :
    |tripartiteInformation Ω A B (s.biUnion f)| ≤
      2 * (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (boundary A + boundary B + ∑ k ∈ s, boundary (f k)) := by
  have hCS : ∀ i j : Fin L, (i, j) ∈ s.biUnion f → j ∈ S := by
    intro i j hij
    rcases Finset.mem_biUnion.mp hij with ⟨k, hk, hijk⟩
    exact hfS k hk i j hijk
  have hCR : ∀ i j : Fin L, (i, j) ∈ s.biUnion f → i ∈ R := by
    intro i j hij
    rcases Finset.mem_biUnion.mp hij with ⟨k, hk, hijk⟩
    exact hfR k hk i j hijk
  have h1 := abs_tripartiteInfo_le_two_min_colSupport_rowSupport_log_bdry_of_properBox
    Ω hΩ A B (s.biUnion f) S R hproperS hproperR hSA hSB hCS hRA hRB hCR
  have hbdry : (boundary (s.biUnion f) : ℝ) ≤ ∑ k ∈ s, (boundary (f k) : ℝ) := by
    exact_mod_cast boundary_biUnion_le s f
  have hcoef : 0 ≤ 2 * (min (S.card : ℝ) (R.card : ℝ) * Real.log q) :=
    mul_nonneg (by norm_num)
      (mul_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (Real.log_natCast_nonneg q))
  exact le_trans h1 (mul_le_mul_of_nonneg_left (by linarith) hcoef)

theorem abs_tripartiteInfo_biUnion_right_le_two_min_colRow_compl_log_bdry_of_everyLine
    {q : ℕ} {ι : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A B : Finset (Vertex L)) (s : Finset ι) (f : ι → Finset (Vertex L))
    (S R : Finset (Fin L))
    (hAS : ((∀ i : Fin L, ∃ j, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → j ∈ S)))
    (hAR : ((∀ j : Fin L, ∃ i, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → i ∈ R)))
    (hrowB : ∀ i : Fin L, ∃ j, (i, j) ∈ B)
    (hcolB : ∀ j : Fin L, ∃ i, (i, j) ∈ B)
    (hSB : ∀ i j : Fin L, (i, j) ∉ B → j ∈ S)
    (hRB : ∀ i j : Fin L, (i, j) ∉ B → i ∈ R)
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrow₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcol₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S)
    (hR₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R) :
    |tripartiteInformation Ω A B (s.biUnion f)| ≤
      2 * (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (boundary A + boundary B + ∑ k ∈ s, boundary (f k)) := by
  have hrowC : ∀ i : Fin L, ∃ j, (i, j) ∈ s.biUnion f := by
    intro i
    rcases hrow₀ i with ⟨j, hj⟩
    exact ⟨j, Finset.mem_biUnion.mpr ⟨k₀, hk₀, hj⟩⟩
  have hcolC : ∀ j : Fin L, ∃ i, (i, j) ∈ s.biUnion f := by
    intro j
    rcases hcol₀ j with ⟨i, hi⟩
    exact ⟨i, Finset.mem_biUnion.mpr ⟨k₀, hk₀, hi⟩⟩
  have hSC : ∀ i j : Fin L, (i, j) ∉ s.biUnion f → j ∈ S := by
    intro i j hij
    exact hS₀ i j (fun h0 => hij (Finset.mem_biUnion.mpr ⟨k₀, hk₀, h0⟩))
  have hRC : ∀ i j : Fin L, (i, j) ∉ s.biUnion f → i ∈ R := by
    intro i j hij
    exact hR₀ i j (fun h0 => hij (Finset.mem_biUnion.mpr ⟨k₀, hk₀, h0⟩))
  have h1 := abs_tripartiteInfo_le_two_min_colSupport_rowSupport_compl_log_bdry_of_everyLine
    Ω hΩ A B (s.biUnion f) S R hAS hAR hrowB hcolB hSB hRB hrowC hcolC hSC hRC
  have hbdry : (boundary (s.biUnion f) : ℝ) ≤ ∑ k ∈ s, (boundary (f k) : ℝ) := by
    exact_mod_cast boundary_biUnion_le s f
  have hcoef : 0 ≤ 2 * (min (S.card : ℝ) (R.card : ℝ) * Real.log q) :=
    mul_nonneg (by norm_num)
      (mul_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (Real.log_natCast_nonneg q))
  exact le_trans h1 (mul_le_mul_of_nonneg_left (by linarith) hcoef)

theorem abs_tripartiteInfo_biUnion_right_edge_circuit_le_add_sum_boundary
    {q : ℕ} {ι : Type*} (gs : List (EdgeGate L q))
    (A B : Finset (Vertex L)) (s : Finset ι) (f : ι → Finset (Vertex L))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D) :
    |tripartiteInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)) A B (s.biUnion f)| ≤
      (4 * D * Real.log q) * (boundary A + boundary B + ∑ k ∈ s, boundary (f k)) := by
  have h1 := abs_tripartiteInfo_edge_circuit_le_add_boundary gs A B (s.biUnion f) c D hD
  have hbdry : (boundary (s.biUnion f) : ℝ) ≤ ∑ k ∈ s, (boundary (f k) : ℝ) := by
    exact_mod_cast boundary_biUnion_le s f
  have hcoef : 0 ≤ 4 * (D : ℝ) * Real.log q :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg D))
      (Real.log_natCast_nonneg q)
  exact le_trans h1 (mul_le_mul_of_nonneg_left (by linarith) hcoef)

theorem abs_tripartiteInfo_biUnion_right_edge_circuit_le_two_min_depth_properBox
    {q : ℕ} {ι : Type*} (gs : List (EdgeGate L q))
    (A B : Finset (Vertex L)) (s : Finset ι) (f : ι → Finset (Vertex L))
    (S R : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hSA : ∀ i j : Fin L, (i, j) ∈ A → j ∈ S)
    (hRA : ∀ i j : Fin L, (i, j) ∈ A → i ∈ R)
    (hSB : ∀ i j : Fin L, (i, j) ∈ B → j ∈ S)
    (hRB : ∀ i j : Fin L, (i, j) ∈ B → i ∈ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R) :
    |tripartiteInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)) A B (s.biUnion f)| ≤
      2 * (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (boundary A + boundary B + ∑ k ∈ s, boundary (f k)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    linarith [abs_tripartiteInfo_biUnion_right_edge_circuit_le_add_sum_boundary
      gs A B s f c D hD]
  · rw [min_eq_right hSR_le]
    exact abs_tripartiteInfo_biUnion_right_le_two_min_colRow_log_bdry_of_properBox
      _ hΩ A B s f S R hproperS hproperR hSA hRA hSB hRB hfS hfR

theorem abs_tripartiteInfo_biUnion_right_edge_circuit_le_two_min_depth_everyLine
    {q : ℕ} {ι : Type*} (gs : List (EdgeGate L q))
    (A B : Finset (Vertex L)) (s : Finset ι) (f : ι → Finset (Vertex L))
    (S R : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hAS : ((∀ i : Fin L, ∃ j, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → j ∈ S)))
    (hAR : ((∀ j : Fin L, ∃ i, (i, j) ∉ A) ∧ (∀ i j : Fin L, (i, j) ∈ A → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ A) ∧ (∀ i j : Fin L, (i, j) ∉ A → i ∈ R)))
    (hrowB : ∀ i : Fin L, ∃ j, (i, j) ∈ B)
    (hcolB : ∀ j : Fin L, ∃ i, (i, j) ∈ B)
    (hSB : ∀ i j : Fin L, (i, j) ∉ B → j ∈ S)
    (hRB : ∀ i j : Fin L, (i, j) ∉ B → i ∈ R)
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrow₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcol₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S)
    (hR₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R) :
    |tripartiteInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)) A B (s.biUnion f)| ≤
      2 * (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (boundary A + boundary B + ∑ k ∈ s, boundary (f k)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    linarith [abs_tripartiteInfo_biUnion_right_edge_circuit_le_add_sum_boundary
      gs A B s f c D hD]
  · rw [min_eq_right hSR_le]
    exact abs_tripartiteInfo_biUnion_right_le_two_min_colRow_compl_log_bdry_of_everyLine
      _ hΩ A B s f S R hAS hAR hrowB hcolB hSB hRB hk₀ hrow₀ hcol₀ hS₀ hR₀

theorem vonNeumannEntropy_biUnion_union_biUnion_le_min_colRow_log_bdry_of_properBox
    {q : ℕ} {ι κ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (S R : Finset (Fin L))
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R)
    (hgS : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S)
    (hgR : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R) :
    vonNeumannEntropy Ω (s.biUnion f ∪ t.biUnion g) ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l)) := by
  have hAS : ∀ i j : Fin L, (i, j) ∈ s.biUnion f → j ∈ S := by
    intro i j hij
    rcases Finset.mem_biUnion.mp hij with ⟨k, hk, hijk⟩
    exact hfS k hk i j hijk
  have hAR : ∀ i j : Fin L, (i, j) ∈ s.biUnion f → i ∈ R := by
    intro i j hij
    rcases Finset.mem_biUnion.mp hij with ⟨k, hk, hijk⟩
    exact hfR k hk i j hijk
  have h1 := vonNeumannEntropy_union_biUnion_le_min_colRow_log_bdry_of_properBox
    Ω hΩ (s.biUnion f) t g S R hproperS hproperR hAS hAR hgS hgR
  have hbdry : (boundary (s.biUnion f) : ℝ) ≤ ∑ k ∈ s, (boundary (f k) : ℝ) := by
    exact_mod_cast boundary_biUnion_le s f
  have hcoef : 0 ≤ min (S.card : ℝ) (R.card : ℝ) * Real.log q :=
    mul_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Real.log_natCast_nonneg q)
  exact le_trans h1 (mul_le_mul_of_nonneg_left (by linarith) hcoef)

theorem vonNeumannEntropy_biUnion_union_biUnion_le_min_colRow_compl_log_bdry_of_everyLine
    {q : ℕ} {ι κ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (S R : Finset (Fin L))
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrow₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcol₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S)
    (hR₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R) :
    vonNeumannEntropy Ω (s.biUnion f ∪ t.biUnion g) ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l)) := by
  have h1 := vonNeumannEntropy_union_biUnion_le_min_colRow_compl_log_bdry_of_everyLine
    Ω hΩ (s.biUnion f) t g S R hl₀ hrow₀ hcol₀ hS₀ hR₀
  have hbdry : (boundary (s.biUnion f) : ℝ) ≤ ∑ k ∈ s, (boundary (f k) : ℝ) := by
    exact_mod_cast boundary_biUnion_le s f
  have hcoef : 0 ≤ min (S.card : ℝ) (R.card : ℝ) * Real.log q :=
    mul_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Real.log_natCast_nonneg q)
  exact le_trans h1 (mul_le_mul_of_nonneg_left (by linarith) hcoef)

theorem vonNeumannEntropy_biUnion_union_biUnion_edge_circuit_le_add_sum_boundary
    {q : ℕ} {ι κ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D) :
    vonNeumannEntropy (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f ∪ t.biUnion g) ≤
      (2 * D * Real.log q) * (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l)) := by
  have h1 := vonNeumannEntropy_union_biUnion_edge_circuit_le_add_sum_boundary
    gs (s.biUnion f) t g c D hD
  have hbdry : (boundary (s.biUnion f) : ℝ) ≤ ∑ k ∈ s, (boundary (f k) : ℝ) := by
    exact_mod_cast boundary_biUnion_le s f
  have hcoef : 0 ≤ 2 * (D : ℝ) * Real.log q :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg D))
      (Real.log_natCast_nonneg q)
  exact le_trans h1 (mul_le_mul_of_nonneg_left (by linarith) hcoef)

theorem vonNeumannEntropy_biUnion_union_biUnion_edge_circuit_le_min_depth_properBox
    {q : ℕ} {ι κ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (S R : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R)
    (hgS : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S)
    (hgR : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R) :
    vonNeumannEntropy (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f ∪ t.biUnion g) ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact vonNeumannEntropy_biUnion_union_biUnion_edge_circuit_le_add_sum_boundary
      gs s f t g c D hD
  · rw [min_eq_right hSR_le]
    exact vonNeumannEntropy_biUnion_union_biUnion_le_min_colRow_log_bdry_of_properBox
      _ hΩ s f t g S R hproperS hproperR hfS hfR hgS hgR

theorem vonNeumannEntropy_biUnion_union_biUnion_edge_circuit_le_min_depth_everyLine
    {q : ℕ} {ι κ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (S R : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrow₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcol₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S)
    (hR₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R) :
    vonNeumannEntropy (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f ∪ t.biUnion g) ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact vonNeumannEntropy_biUnion_union_biUnion_edge_circuit_le_add_sum_boundary
      gs s f t g c D hD
  · rw [min_eq_right hSR_le]
    exact vonNeumannEntropy_biUnion_union_biUnion_le_min_colRow_compl_log_bdry_of_everyLine
      _ hΩ s f t g S R hl₀ hrow₀ hcol₀ hS₀ hR₀

theorem abs_condEntropy_biUnion_biUnion_le_min_colRow_log_bdry_of_properBox
    {q : ℕ} {ι κ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (S R : Finset (Fin L))
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R)
    (hgS : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S)
    (hgR : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R) :
    |conditionalEntropy Ω (s.biUnion f) (t.biUnion g)| ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l)) := by
  have hAS : ∀ i j : Fin L, (i, j) ∈ s.biUnion f → j ∈ S := by
    intro i j hij
    rcases Finset.mem_biUnion.mp hij with ⟨k, hk, hijk⟩
    exact hfS k hk i j hijk
  have hAR : ∀ i j : Fin L, (i, j) ∈ s.biUnion f → i ∈ R := by
    intro i j hij
    rcases Finset.mem_biUnion.mp hij with ⟨k, hk, hijk⟩
    exact hfR k hk i j hijk
  have h1 := abs_condEntropy_biUnion_right_le_min_colRow_log_bdry_of_properBox
    Ω hΩ (s.biUnion f) t g S R hproperS hproperR hAS hAR hgS hgR
  have hbdry : (boundary (s.biUnion f) : ℝ) ≤ ∑ k ∈ s, (boundary (f k) : ℝ) := by
    exact_mod_cast boundary_biUnion_le s f
  have hcoef : 0 ≤ min (S.card : ℝ) (R.card : ℝ) * Real.log q :=
    mul_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Real.log_natCast_nonneg q)
  exact le_trans h1 (mul_le_mul_of_nonneg_left (by linarith) hcoef)

theorem abs_condEntropy_biUnion_biUnion_le_min_colRow_compl_log_bdry_of_everyLine
    {q : ℕ} {ι κ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (S R : Finset (Fin L))
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrow₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcol₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S)
    (hR₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R) :
    |conditionalEntropy Ω (s.biUnion f) (t.biUnion g)| ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l)) := by
  have h1 := abs_condEntropy_biUnion_right_le_min_colRow_compl_log_bdry_of_everyLine
    Ω hΩ (s.biUnion f) t g S R hl₀ hrow₀ hcol₀ hS₀ hR₀
  have hbdry : (boundary (s.biUnion f) : ℝ) ≤ ∑ k ∈ s, (boundary (f k) : ℝ) := by
    exact_mod_cast boundary_biUnion_le s f
  have hcoef : 0 ≤ min (S.card : ℝ) (R.card : ℝ) * Real.log q :=
    mul_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Real.log_natCast_nonneg q)
  exact le_trans h1 (mul_le_mul_of_nonneg_left (by linarith) hcoef)

theorem abs_condEntropy_biUnion_biUnion_edge_circuit_le_add_sum_boundary
    {q : ℕ} {ι κ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D) :
    |conditionalEntropy
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g)| ≤
      (2 * D * Real.log q) * (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l)) := by
  have h1 := abs_condEntropy_biUnion_right_edge_circuit_le_add_sum_boundary
    gs (s.biUnion f) t g c D hD
  have hbdry : (boundary (s.biUnion f) : ℝ) ≤ ∑ k ∈ s, (boundary (f k) : ℝ) := by
    exact_mod_cast boundary_biUnion_le s f
  have hcoef : 0 ≤ 2 * (D : ℝ) * Real.log q :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg D))
      (Real.log_natCast_nonneg q)
  exact le_trans h1 (mul_le_mul_of_nonneg_left (by linarith) hcoef)

theorem abs_condEntropy_biUnion_biUnion_edge_circuit_le_min_depth_properBox
    {q : ℕ} {ι κ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (S R : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R)
    (hgS : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S)
    (hgR : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R) :
    |conditionalEntropy
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g)| ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact abs_condEntropy_biUnion_biUnion_edge_circuit_le_add_sum_boundary gs s f t g c D hD
  · rw [min_eq_right hSR_le]
    exact abs_condEntropy_biUnion_biUnion_le_min_colRow_log_bdry_of_properBox
      _ hΩ s f t g S R hproperS hproperR hfS hfR hgS hgR

theorem abs_condEntropy_biUnion_biUnion_edge_circuit_le_min_depth_everyLine
    {q : ℕ} {ι κ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (S R : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrow₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcol₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S)
    (hR₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R) :
    |conditionalEntropy
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g)| ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact abs_condEntropy_biUnion_biUnion_edge_circuit_le_add_sum_boundary gs s f t g c D hD
  · rw [min_eq_right hSR_le]
    exact abs_condEntropy_biUnion_biUnion_le_min_colRow_compl_log_bdry_of_everyLine
      _ hΩ s f t g S R hl₀ hrow₀ hcol₀ hS₀ hR₀

theorem abs_mutualInfo_biUnion_biUnion_le_min_colRow_log_bdry_of_properBox
    {q : ℕ} {ι κ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (S R : Finset (Fin L))
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R)
    (hgS : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S)
    (hgR : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R) :
    |mutualInformation Ω (s.biUnion f) (t.biUnion g)| ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l)) := by
  have hAS : ∀ i j : Fin L, (i, j) ∈ s.biUnion f → j ∈ S := by
    intro i j hij
    rcases Finset.mem_biUnion.mp hij with ⟨k, hk, hijk⟩
    exact hfS k hk i j hijk
  have hAR : ∀ i j : Fin L, (i, j) ∈ s.biUnion f → i ∈ R := by
    intro i j hij
    rcases Finset.mem_biUnion.mp hij with ⟨k, hk, hijk⟩
    exact hfR k hk i j hijk
  have h1 := abs_mutualInfo_biUnion_right_le_min_colRow_log_bdry_of_properBox
    Ω hΩ (s.biUnion f) t g S R hproperS hproperR hAS hAR hgS hgR
  have hbdry : (boundary (s.biUnion f) : ℝ) ≤ ∑ k ∈ s, (boundary (f k) : ℝ) := by
    exact_mod_cast boundary_biUnion_le s f
  have hcoef : 0 ≤ min (S.card : ℝ) (R.card : ℝ) * Real.log q :=
    mul_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Real.log_natCast_nonneg q)
  exact le_trans h1 (mul_le_mul_of_nonneg_left (by linarith) hcoef)

theorem abs_mutualInfo_biUnion_biUnion_le_min_colRow_compl_log_bdry_of_everyLine
    {q : ℕ} {ι κ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (S R : Finset (Fin L))
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hSf₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S)
    (hRf₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hSg₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S)
    (hRg₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R) :
    |mutualInformation Ω (s.biUnion f) (t.biUnion g)| ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l)) := by
  have hAS : ((∀ i : Fin L, ∃ j, (i, j) ∉ s.biUnion f) ∧
        (∀ i j : Fin L, (i, j) ∈ s.biUnion f → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ s.biUnion f) ∧
        (∀ i j : Fin L, (i, j) ∉ s.biUnion f → j ∈ S)) :=
    Or.inr ⟨fun i => let ⟨j, hj⟩ := hrowf₀ i; ⟨j, Finset.mem_biUnion.mpr ⟨k₀, hk₀, hj⟩⟩,
      fun i j hij => hSf₀ i j (fun h0 => hij (Finset.mem_biUnion.mpr ⟨k₀, hk₀, h0⟩))⟩
  have hAR : ((∀ j : Fin L, ∃ i, (i, j) ∉ s.biUnion f) ∧
        (∀ i j : Fin L, (i, j) ∈ s.biUnion f → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ s.biUnion f) ∧
        (∀ i j : Fin L, (i, j) ∉ s.biUnion f → i ∈ R)) :=
    Or.inr ⟨fun j => let ⟨i, hi⟩ := hcolf₀ j; ⟨i, Finset.mem_biUnion.mpr ⟨k₀, hk₀, hi⟩⟩,
      fun i j hij => hRf₀ i j (fun h0 => hij (Finset.mem_biUnion.mpr ⟨k₀, hk₀, h0⟩))⟩
  have h1 := abs_mutualInfo_biUnion_right_le_min_colRow_compl_log_bdry_of_everyLine
    Ω hΩ (s.biUnion f) t g S R hAS hAR hl₀ hrowg₀ hcolg₀ hSg₀ hRg₀
  have hbdry : (boundary (s.biUnion f) : ℝ) ≤ ∑ k ∈ s, (boundary (f k) : ℝ) := by
    exact_mod_cast boundary_biUnion_le s f
  have hcoef : 0 ≤ min (S.card : ℝ) (R.card : ℝ) * Real.log q :=
    mul_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Real.log_natCast_nonneg q)
  exact le_trans h1 (mul_le_mul_of_nonneg_left (by linarith) hcoef)

theorem abs_mutualInfo_biUnion_biUnion_le_min_colRow_log_bdry_of_properBox_everyLine
    {q : ℕ} {ι κ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (S R : Finset (Fin L))
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hSg₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S)
    (hRg₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R) :
    |mutualInformation Ω (s.biUnion f) (t.biUnion g)| ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l)) := by
  rcases hproperS with ⟨j₀, hj₀⟩
  rcases hproperR with ⟨i₀, hi₀⟩
  have hAS₀ : ∀ i j : Fin L, (i, j) ∈ s.biUnion f → j ∈ S := by
    intro i j hij
    rcases Finset.mem_biUnion.mp hij with ⟨k, hk, hijk⟩
    exact hfS k hk i j hijk
  have hAR₀ : ∀ i j : Fin L, (i, j) ∈ s.biUnion f → i ∈ R := by
    intro i j hij
    rcases Finset.mem_biUnion.mp hij with ⟨k, hk, hijk⟩
    exact hfR k hk i j hijk
  have hAS : ((∀ i : Fin L, ∃ j, (i, j) ∉ s.biUnion f) ∧
        (∀ i j : Fin L, (i, j) ∈ s.biUnion f → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ s.biUnion f) ∧
        (∀ i j : Fin L, (i, j) ∉ s.biUnion f → j ∈ S)) :=
    Or.inl ⟨fun i => ⟨j₀, fun h => hj₀ (hAS₀ i j₀ h)⟩, hAS₀⟩
  have hAR : ((∀ j : Fin L, ∃ i, (i, j) ∉ s.biUnion f) ∧
        (∀ i j : Fin L, (i, j) ∈ s.biUnion f → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ s.biUnion f) ∧
        (∀ i j : Fin L, (i, j) ∉ s.biUnion f → i ∈ R)) :=
    Or.inl ⟨fun j => ⟨i₀, fun h => hi₀ (hAR₀ i₀ j h)⟩, hAR₀⟩
  have h1 := abs_mutualInfo_biUnion_right_le_min_colRow_compl_log_bdry_of_everyLine
    Ω hΩ (s.biUnion f) t g S R hAS hAR hl₀ hrowg₀ hcolg₀ hSg₀ hRg₀
  have hbdry : (boundary (s.biUnion f) : ℝ) ≤ ∑ k ∈ s, (boundary (f k) : ℝ) := by
    exact_mod_cast boundary_biUnion_le s f
  have hcoef : 0 ≤ min (S.card : ℝ) (R.card : ℝ) * Real.log q :=
    mul_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Real.log_natCast_nonneg q)
  exact le_trans h1 (mul_le_mul_of_nonneg_left (by linarith) hcoef)

theorem abs_mutualInfo_biUnion_biUnion_edge_circuit_le_add_sum_boundary
    {q : ℕ} {ι κ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D) :
    |mutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g)| ≤
      (2 * D * Real.log q) * (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l)) := by
  have h1 := abs_mutualInfo_biUnion_right_edge_circuit_le_add_sum_boundary
    gs (s.biUnion f) t g c D hD
  have hbdry : (boundary (s.biUnion f) : ℝ) ≤ ∑ k ∈ s, (boundary (f k) : ℝ) := by
    exact_mod_cast boundary_biUnion_le s f
  have hcoef : 0 ≤ 2 * (D : ℝ) * Real.log q :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg D))
      (Real.log_natCast_nonneg q)
  exact le_trans h1 (mul_le_mul_of_nonneg_left (by linarith) hcoef)

theorem abs_mutualInfo_biUnion_biUnion_edge_circuit_le_min_depth_properBox
    {q : ℕ} {ι κ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (S R : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R)
    (hgS : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S)
    (hgR : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R) :
    |mutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g)| ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact abs_mutualInfo_biUnion_biUnion_edge_circuit_le_add_sum_boundary gs s f t g c D hD
  · rw [min_eq_right hSR_le]
    exact abs_mutualInfo_biUnion_biUnion_le_min_colRow_log_bdry_of_properBox
      _ hΩ s f t g S R hproperS hproperR hfS hfR hgS hgR

theorem abs_mutualInfo_biUnion_biUnion_edge_circuit_le_min_depth_everyLine
    {q : ℕ} {ι κ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (S R : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hSf₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S)
    (hRf₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hSg₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S)
    (hRg₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R) :
    |mutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g)| ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact abs_mutualInfo_biUnion_biUnion_edge_circuit_le_add_sum_boundary gs s f t g c D hD
  · rw [min_eq_right hSR_le]
    exact abs_mutualInfo_biUnion_biUnion_le_min_colRow_compl_log_bdry_of_everyLine
      _ hΩ s f t g S R hk₀ hrowf₀ hcolf₀ hSf₀ hRf₀ hl₀ hrowg₀ hcolg₀ hSg₀ hRg₀

theorem abs_condMutualInfo_biUnion₃_le_symm_min_colRow_log_bdry_of_properBox
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S R : Finset (Fin L))
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R)
    (hgS : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S)
    (hgR : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R)
    (hhS : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S)
    (hhR : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R) :
    |conditionalMutualInformation Ω (s.biUnion f) (t.biUnion g) (u.biUnion h)| ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l) + 2 * ∑ m ∈ u, boundary (h m)) := by
  have hAS : ∀ i j : Fin L, (i, j) ∈ s.biUnion f → j ∈ S := by
    intro i j hij
    rcases Finset.mem_biUnion.mp hij with ⟨k, hk, hijk⟩
    exact hfS k hk i j hijk
  have hAR : ∀ i j : Fin L, (i, j) ∈ s.biUnion f → i ∈ R := by
    intro i j hij
    rcases Finset.mem_biUnion.mp hij with ⟨k, hk, hijk⟩
    exact hfR k hk i j hijk
  have hBS : ∀ i j : Fin L, (i, j) ∈ t.biUnion g → j ∈ S := by
    intro i j hij
    rcases Finset.mem_biUnion.mp hij with ⟨l, hl, hijl⟩
    exact hgS l hl i j hijl
  have hBR : ∀ i j : Fin L, (i, j) ∈ t.biUnion g → i ∈ R := by
    intro i j hij
    rcases Finset.mem_biUnion.mp hij with ⟨l, hl, hijl⟩
    exact hgR l hl i j hijl
  have h1 := abs_condMutualInfo_biUnion_cond_le_symm_min_colRow_log_bdry_of_properBox
    Ω hΩ (s.biUnion f) (t.biUnion g) u h S R hproperS hproperR hAS hAR hBS hBR hhS hhR
  have hbdryf : (boundary (s.biUnion f) : ℝ) ≤ ∑ k ∈ s, (boundary (f k) : ℝ) := by
    exact_mod_cast boundary_biUnion_le s f
  have hbdryg : (boundary (t.biUnion g) : ℝ) ≤ ∑ l ∈ t, (boundary (g l) : ℝ) := by
    exact_mod_cast boundary_biUnion_le t g
  have hcoef : 0 ≤ min (S.card : ℝ) (R.card : ℝ) * Real.log q :=
    mul_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Real.log_natCast_nonneg q)
  exact le_trans h1 (mul_le_mul_of_nonneg_left (by linarith) hcoef)

theorem abs_condMutualInfo_biUnion₃_le_symm_min_colRow_compl_log_bdry_of_everyLine
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S R : Finset (Fin L))
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrow₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcol₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hS₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S)
    (hR₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R) :
    |conditionalMutualInformation Ω (s.biUnion f) (t.biUnion g) (u.biUnion h)| ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l) + 2 * ∑ m ∈ u, boundary (h m)) := by
  have h1 := abs_condMutualInfo_biUnion_cond_le_symm_min_colRow_compl_log_bdry_of_everyLine
    Ω hΩ (s.biUnion f) (t.biUnion g) u h S R hm₀ hrow₀ hcol₀ hS₀ hR₀
  have hbdryf : (boundary (s.biUnion f) : ℝ) ≤ ∑ k ∈ s, (boundary (f k) : ℝ) := by
    exact_mod_cast boundary_biUnion_le s f
  have hbdryg : (boundary (t.biUnion g) : ℝ) ≤ ∑ l ∈ t, (boundary (g l) : ℝ) := by
    exact_mod_cast boundary_biUnion_le t g
  have hcoef : 0 ≤ min (S.card : ℝ) (R.card : ℝ) * Real.log q :=
    mul_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Real.log_natCast_nonneg q)
  exact le_trans h1 (mul_le_mul_of_nonneg_left (by linarith) hcoef)

theorem abs_condMutualInfo_biUnion₃_edge_circuit_le_add_sum_boundary
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D) :
    |conditionalMutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g) (u.biUnion h)| ≤
      (2 * D * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l) + 2 * ∑ m ∈ u, boundary (h m)) := by
  have h1 := abs_condMutualInfo_biUnion_cond_edge_circuit_le_add_sum_boundary
    gs (s.biUnion f) (t.biUnion g) u h c D hD
  have hbdryf : (boundary (s.biUnion f) : ℝ) ≤ ∑ k ∈ s, (boundary (f k) : ℝ) := by
    exact_mod_cast boundary_biUnion_le s f
  have hbdryg : (boundary (t.biUnion g) : ℝ) ≤ ∑ l ∈ t, (boundary (g l) : ℝ) := by
    exact_mod_cast boundary_biUnion_le t g
  have hcoef : 0 ≤ 2 * (D : ℝ) * Real.log q :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg D))
      (Real.log_natCast_nonneg q)
  exact le_trans h1 (mul_le_mul_of_nonneg_left (by linarith) hcoef)

theorem abs_condMutualInfo_biUnion₃_edge_circuit_le_symm_min_depth_properBox
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S R : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R)
    (hgS : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S)
    (hgR : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R)
    (hhS : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S)
    (hhR : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R) :
    |conditionalMutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g) (u.biUnion h)| ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l) + 2 * ∑ m ∈ u, boundary (h m)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact abs_condMutualInfo_biUnion₃_edge_circuit_le_add_sum_boundary gs s f t g u h c D hD
  · rw [min_eq_right hSR_le]
    exact abs_condMutualInfo_biUnion₃_le_symm_min_colRow_log_bdry_of_properBox
      _ hΩ s f t g u h S R hproperS hproperR hfS hfR hgS hgR hhS hhR

theorem abs_condMutualInfo_biUnion₃_edge_circuit_le_symm_min_depth_everyLine
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S R : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrow₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcol₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hS₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S)
    (hR₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R) :
    |conditionalMutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g) (u.biUnion h)| ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l) + 2 * ∑ m ∈ u, boundary (h m)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact abs_condMutualInfo_biUnion₃_edge_circuit_le_add_sum_boundary gs s f t g u h c D hD
  · rw [min_eq_right hSR_le]
    exact abs_condMutualInfo_biUnion₃_le_symm_min_colRow_compl_log_bdry_of_everyLine
      _ hΩ s f t g u h S R hm₀ hrow₀ hcol₀ hS₀ hR₀

theorem abs_tripartiteInfo_biUnion₃_le_two_min_colRow_log_bdry_of_properBox
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S R : Finset (Fin L))
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R)
    (hgS : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S)
    (hgR : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R)
    (hhS : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S)
    (hhR : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R) :
    |tripartiteInformation Ω (s.biUnion f) (t.biUnion g) (u.biUnion h)| ≤
      2 * (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hAS : ∀ i j : Fin L, (i, j) ∈ s.biUnion f → j ∈ S := by
    intro i j hij
    rcases Finset.mem_biUnion.mp hij with ⟨k, hk, hijk⟩
    exact hfS k hk i j hijk
  have hAR : ∀ i j : Fin L, (i, j) ∈ s.biUnion f → i ∈ R := by
    intro i j hij
    rcases Finset.mem_biUnion.mp hij with ⟨k, hk, hijk⟩
    exact hfR k hk i j hijk
  have hBS : ∀ i j : Fin L, (i, j) ∈ t.biUnion g → j ∈ S := by
    intro i j hij
    rcases Finset.mem_biUnion.mp hij with ⟨l, hl, hijl⟩
    exact hgS l hl i j hijl
  have hBR : ∀ i j : Fin L, (i, j) ∈ t.biUnion g → i ∈ R := by
    intro i j hij
    rcases Finset.mem_biUnion.mp hij with ⟨l, hl, hijl⟩
    exact hgR l hl i j hijl
  have h1 := abs_tripartiteInfo_biUnion_right_le_two_min_colRow_log_bdry_of_properBox
    Ω hΩ (s.biUnion f) (t.biUnion g) u h S R hproperS hproperR hAS hAR hBS hBR hhS hhR
  have hbdryf : (boundary (s.biUnion f) : ℝ) ≤ ∑ k ∈ s, (boundary (f k) : ℝ) := by
    exact_mod_cast boundary_biUnion_le s f
  have hbdryg : (boundary (t.biUnion g) : ℝ) ≤ ∑ l ∈ t, (boundary (g l) : ℝ) := by
    exact_mod_cast boundary_biUnion_le t g
  have hcoef : 0 ≤ 2 * (min (S.card : ℝ) (R.card : ℝ) * Real.log q) :=
    mul_nonneg (by norm_num)
      (mul_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (Real.log_natCast_nonneg q))
  exact le_trans h1 (mul_le_mul_of_nonneg_left (by linarith) hcoef)

theorem abs_tripartiteInfo_biUnion₃_le_two_min_colRow_compl_log_bdry_of_everyLine
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S R : Finset (Fin L))
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hSf₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S)
    (hRf₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hSg₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S)
    (hRg₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrowh₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcolh₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hSh₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S)
    (hRh₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R) :
    |tripartiteInformation Ω (s.biUnion f) (t.biUnion g) (u.biUnion h)| ≤
      2 * (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hAS : ((∀ i : Fin L, ∃ j, (i, j) ∉ s.biUnion f) ∧
        (∀ i j : Fin L, (i, j) ∈ s.biUnion f → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ s.biUnion f) ∧
        (∀ i j : Fin L, (i, j) ∉ s.biUnion f → j ∈ S)) :=
    Or.inr ⟨fun i => let ⟨j, hj⟩ := hrowf₀ i; ⟨j, Finset.mem_biUnion.mpr ⟨k₀, hk₀, hj⟩⟩,
      fun i j hij => hSf₀ i j (fun h0 => hij (Finset.mem_biUnion.mpr ⟨k₀, hk₀, h0⟩))⟩
  have hAR : ((∀ j : Fin L, ∃ i, (i, j) ∉ s.biUnion f) ∧
        (∀ i j : Fin L, (i, j) ∈ s.biUnion f → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ s.biUnion f) ∧
        (∀ i j : Fin L, (i, j) ∉ s.biUnion f → i ∈ R)) :=
    Or.inr ⟨fun j => let ⟨i, hi⟩ := hcolf₀ j; ⟨i, Finset.mem_biUnion.mpr ⟨k₀, hk₀, hi⟩⟩,
      fun i j hij => hRf₀ i j (fun h0 => hij (Finset.mem_biUnion.mpr ⟨k₀, hk₀, h0⟩))⟩
  have hrowB : ∀ i : Fin L, ∃ j, (i, j) ∈ t.biUnion g := by
    intro i
    rcases hrowg₀ i with ⟨j, hj⟩
    exact ⟨j, Finset.mem_biUnion.mpr ⟨l₀, hl₀, hj⟩⟩
  have hcolB : ∀ j : Fin L, ∃ i, (i, j) ∈ t.biUnion g := by
    intro j
    rcases hcolg₀ j with ⟨i, hi⟩
    exact ⟨i, Finset.mem_biUnion.mpr ⟨l₀, hl₀, hi⟩⟩
  have hSB : ∀ i j : Fin L, (i, j) ∉ t.biUnion g → j ∈ S := by
    intro i j hij
    exact hSg₀ i j (fun h0 => hij (Finset.mem_biUnion.mpr ⟨l₀, hl₀, h0⟩))
  have hRB : ∀ i j : Fin L, (i, j) ∉ t.biUnion g → i ∈ R := by
    intro i j hij
    exact hRg₀ i j (fun h0 => hij (Finset.mem_biUnion.mpr ⟨l₀, hl₀, h0⟩))
  have h1 := abs_tripartiteInfo_biUnion_right_le_two_min_colRow_compl_log_bdry_of_everyLine
    Ω hΩ (s.biUnion f) (t.biUnion g) u h S R hAS hAR hrowB hcolB hSB hRB
    hm₀ hrowh₀ hcolh₀ hSh₀ hRh₀
  have hbdryf : (boundary (s.biUnion f) : ℝ) ≤ ∑ k ∈ s, (boundary (f k) : ℝ) := by
    exact_mod_cast boundary_biUnion_le s f
  have hbdryg : (boundary (t.biUnion g) : ℝ) ≤ ∑ l ∈ t, (boundary (g l) : ℝ) := by
    exact_mod_cast boundary_biUnion_le t g
  have hcoef : 0 ≤ 2 * (min (S.card : ℝ) (R.card : ℝ) * Real.log q) :=
    mul_nonneg (by norm_num)
      (mul_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (Real.log_natCast_nonneg q))
  exact le_trans h1 (mul_le_mul_of_nonneg_left (by linarith) hcoef)

theorem abs_tripartiteInfo_biUnion₃_edge_circuit_le_add_sum_boundary
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D) :
    |tripartiteInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g) (u.biUnion h)| ≤
      (4 * D * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have h1 := abs_tripartiteInfo_biUnion_right_edge_circuit_le_add_sum_boundary
    gs (s.biUnion f) (t.biUnion g) u h c D hD
  have hbdryf : (boundary (s.biUnion f) : ℝ) ≤ ∑ k ∈ s, (boundary (f k) : ℝ) := by
    exact_mod_cast boundary_biUnion_le s f
  have hbdryg : (boundary (t.biUnion g) : ℝ) ≤ ∑ l ∈ t, (boundary (g l) : ℝ) := by
    exact_mod_cast boundary_biUnion_le t g
  have hcoef : 0 ≤ 4 * (D : ℝ) * Real.log q :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg D))
      (Real.log_natCast_nonneg q)
  exact le_trans h1 (mul_le_mul_of_nonneg_left (by linarith) hcoef)

theorem abs_tripartiteInfo_biUnion₃_edge_circuit_le_two_min_depth_properBox
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S R : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R)
    (hgS : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S)
    (hgR : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R)
    (hhS : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S)
    (hhR : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R) :
    |tripartiteInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g) (u.biUnion h)| ≤
      2 * (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    linarith [abs_tripartiteInfo_biUnion₃_edge_circuit_le_add_sum_boundary gs s f t g u h c D hD]
  · rw [min_eq_right hSR_le]
    exact abs_tripartiteInfo_biUnion₃_le_two_min_colRow_log_bdry_of_properBox
      _ hΩ s f t g u h S R hproperS hproperR hfS hfR hgS hgR hhS hhR

theorem abs_tripartiteInfo_biUnion₃_edge_circuit_le_two_min_depth_everyLine
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S R : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hSf₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S)
    (hRf₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hSg₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S)
    (hRg₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrowh₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcolh₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hSh₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S)
    (hRh₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R) :
    |tripartiteInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g) (u.biUnion h)| ≤
      2 * (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    linarith [abs_tripartiteInfo_biUnion₃_edge_circuit_le_add_sum_boundary gs s f t g u h c D hD]
  · rw [min_eq_right hSR_le]
    exact abs_tripartiteInfo_biUnion₃_le_two_min_colRow_compl_log_bdry_of_everyLine
      _ hΩ s f t g u h S R hk₀ hrowf₀ hcolf₀ hSf₀ hRf₀ hl₀ hrowg₀ hcolg₀ hSg₀ hRg₀
      hm₀ hrowh₀ hcolh₀ hSh₀ hRh₀

theorem vonNeumannEntropy_biUnion₃_union_le_min_colRow_log_bdry_of_properBox
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S R : Finset (Fin L))
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R)
    (hgS : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S)
    (hgR : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R)
    (hhS : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S)
    (hhR : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R) :
    vonNeumannEntropy Ω (s.biUnion f ∪ t.biUnion g ∪ u.biUnion h) ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hABS : ∀ i j : Fin L, (i, j) ∈ s.biUnion f ∪ t.biUnion g → j ∈ S := by
    intro i j hij
    rcases Finset.mem_union.mp hij with hf | hg
    · rcases Finset.mem_biUnion.mp hf with ⟨k, hk, hijk⟩
      exact hfS k hk i j hijk
    · rcases Finset.mem_biUnion.mp hg with ⟨l, hl, hijl⟩
      exact hgS l hl i j hijl
  have hABR : ∀ i j : Fin L, (i, j) ∈ s.biUnion f ∪ t.biUnion g → i ∈ R := by
    intro i j hij
    rcases Finset.mem_union.mp hij with hf | hg
    · rcases Finset.mem_biUnion.mp hf with ⟨k, hk, hijk⟩
      exact hfR k hk i j hijk
    · rcases Finset.mem_biUnion.mp hg with ⟨l, hl, hijl⟩
      exact hgR l hl i j hijl
  have h1 := vonNeumannEntropy_union_biUnion_le_min_colRow_log_bdry_of_properBox
    Ω hΩ (s.biUnion f ∪ t.biUnion g) u h S R hproperS hproperR hABS hABR hhS hhR
  have hbu : (boundary (s.biUnion f ∪ t.biUnion g) : ℝ) ≤
      boundary (s.biUnion f) + boundary (t.biUnion g) := by
    exact_mod_cast boundary_union_le (s.biUnion f) (t.biUnion g)
  have hbdryf : (boundary (s.biUnion f) : ℝ) ≤ ∑ k ∈ s, (boundary (f k) : ℝ) := by
    exact_mod_cast boundary_biUnion_le s f
  have hbdryg : (boundary (t.biUnion g) : ℝ) ≤ ∑ l ∈ t, (boundary (g l) : ℝ) := by
    exact_mod_cast boundary_biUnion_le t g
  have hcoef : 0 ≤ min (S.card : ℝ) (R.card : ℝ) * Real.log q :=
    mul_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Real.log_natCast_nonneg q)
  exact le_trans h1 (mul_le_mul_of_nonneg_left (by linarith) hcoef)

theorem vonNeumannEntropy_biUnion₃_union_le_min_colRow_compl_log_bdry_of_everyLine
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S R : Finset (Fin L))
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrow₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcol₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hS₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S)
    (hR₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R) :
    vonNeumannEntropy Ω (s.biUnion f ∪ t.biUnion g ∪ u.biUnion h) ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have h1 := vonNeumannEntropy_union_biUnion_le_min_colRow_compl_log_bdry_of_everyLine
    Ω hΩ (s.biUnion f ∪ t.biUnion g) u h S R hm₀ hrow₀ hcol₀ hS₀ hR₀
  have hbu : (boundary (s.biUnion f ∪ t.biUnion g) : ℝ) ≤
      boundary (s.biUnion f) + boundary (t.biUnion g) := by
    exact_mod_cast boundary_union_le (s.biUnion f) (t.biUnion g)
  have hbdryf : (boundary (s.biUnion f) : ℝ) ≤ ∑ k ∈ s, (boundary (f k) : ℝ) := by
    exact_mod_cast boundary_biUnion_le s f
  have hbdryg : (boundary (t.biUnion g) : ℝ) ≤ ∑ l ∈ t, (boundary (g l) : ℝ) := by
    exact_mod_cast boundary_biUnion_le t g
  have hcoef : 0 ≤ min (S.card : ℝ) (R.card : ℝ) * Real.log q :=
    mul_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Real.log_natCast_nonneg q)
  exact le_trans h1 (mul_le_mul_of_nonneg_left (by linarith) hcoef)

theorem vonNeumannEntropy_biUnion₃_union_edge_circuit_le_add_sum_boundary
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D) :
    vonNeumannEntropy (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f ∪ t.biUnion g ∪ u.biUnion h) ≤
      (2 * D * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have h1 := vonNeumannEntropy_union_biUnion_edge_circuit_le_add_sum_boundary
    gs (s.biUnion f ∪ t.biUnion g) u h c D hD
  have hbu : (boundary (s.biUnion f ∪ t.biUnion g) : ℝ) ≤
      boundary (s.biUnion f) + boundary (t.biUnion g) := by
    exact_mod_cast boundary_union_le (s.biUnion f) (t.biUnion g)
  have hbdryf : (boundary (s.biUnion f) : ℝ) ≤ ∑ k ∈ s, (boundary (f k) : ℝ) := by
    exact_mod_cast boundary_biUnion_le s f
  have hbdryg : (boundary (t.biUnion g) : ℝ) ≤ ∑ l ∈ t, (boundary (g l) : ℝ) := by
    exact_mod_cast boundary_biUnion_le t g
  have hcoef : 0 ≤ 2 * (D : ℝ) * Real.log q :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg D))
      (Real.log_natCast_nonneg q)
  exact le_trans h1 (mul_le_mul_of_nonneg_left (by linarith) hcoef)

theorem vonNeumannEntropy_biUnion₃_union_edge_circuit_le_min_depth_properBox
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S R : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R)
    (hgS : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S)
    (hgR : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R)
    (hhS : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S)
    (hhR : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R) :
    vonNeumannEntropy (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f ∪ t.biUnion g ∪ u.biUnion h) ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact vonNeumannEntropy_biUnion₃_union_edge_circuit_le_add_sum_boundary gs s f t g u h c D hD
  · rw [min_eq_right hSR_le]
    exact vonNeumannEntropy_biUnion₃_union_le_min_colRow_log_bdry_of_properBox
      _ hΩ s f t g u h S R hproperS hproperR hfS hfR hgS hgR hhS hhR

theorem vonNeumannEntropy_biUnion₃_union_edge_circuit_le_min_depth_everyLine
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S R : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrow₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcol₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hS₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S)
    (hR₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R) :
    vonNeumannEntropy (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f ∪ t.biUnion g ∪ u.biUnion h) ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact vonNeumannEntropy_biUnion₃_union_edge_circuit_le_add_sum_boundary gs s f t g u h c D hD
  · rw [min_eq_right hSR_le]
    exact vonNeumannEntropy_biUnion₃_union_le_min_colRow_compl_log_bdry_of_everyLine
      _ hΩ s f t g u h S R hm₀ hrow₀ hcol₀ hS₀ hR₀

theorem abs_mutualInfo_biUnion_union_right_le_min_colRow_log_bdry_of_properBox
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S R : Finset (Fin L))
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R)
    (hgS : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S)
    (hgR : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R)
    (hhS : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S)
    (hhR : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R) :
    |mutualInformation Ω (s.biUnion f) (t.biUnion g ∪ u.biUnion h)| ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hAS : ∀ i j : Fin L, (i, j) ∈ s.biUnion f → j ∈ S := by
    intro i j hij
    rcases Finset.mem_biUnion.mp hij with ⟨k, hk, hijk⟩
    exact hfS k hk i j hijk
  have hAR : ∀ i j : Fin L, (i, j) ∈ s.biUnion f → i ∈ R := by
    intro i j hij
    rcases Finset.mem_biUnion.mp hij with ⟨k, hk, hijk⟩
    exact hfR k hk i j hijk
  have hBS : ∀ i j : Fin L, (i, j) ∈ t.biUnion g → j ∈ S := by
    intro i j hij
    rcases Finset.mem_biUnion.mp hij with ⟨l, hl, hijl⟩
    exact hgS l hl i j hijl
  have hBR : ∀ i j : Fin L, (i, j) ∈ t.biUnion g → i ∈ R := by
    intro i j hij
    rcases Finset.mem_biUnion.mp hij with ⟨l, hl, hijl⟩
    exact hgR l hl i j hijl
  have hCS : ∀ i j : Fin L, (i, j) ∈ u.biUnion h → j ∈ S := by
    intro i j hij
    rcases Finset.mem_biUnion.mp hij with ⟨m, hm, hijm⟩
    exact hhS m hm i j hijm
  have hCR : ∀ i j : Fin L, (i, j) ∈ u.biUnion h → i ∈ R := by
    intro i j hij
    rcases Finset.mem_biUnion.mp hij with ⟨m, hm, hijm⟩
    exact hhR m hm i j hijm
  have h1 := abs_mutualInfo_union_right_le_min_colSupport_rowSupport_log_bdry_of_properBox
    Ω hΩ (s.biUnion f) (t.biUnion g) (u.biUnion h) S R hproperS hproperR hAS hAR hBS hBR hCS hCR
  have hbdryf : (boundary (s.biUnion f) : ℝ) ≤ ∑ k ∈ s, (boundary (f k) : ℝ) := by
    exact_mod_cast boundary_biUnion_le s f
  have hbdryg : (boundary (t.biUnion g) : ℝ) ≤ ∑ l ∈ t, (boundary (g l) : ℝ) := by
    exact_mod_cast boundary_biUnion_le t g
  have hbdryh : (boundary (u.biUnion h) : ℝ) ≤ ∑ m ∈ u, (boundary (h m) : ℝ) := by
    exact_mod_cast boundary_biUnion_le u h
  have hcoef : 0 ≤ min (S.card : ℝ) (R.card : ℝ) * Real.log q :=
    mul_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Real.log_natCast_nonneg q)
  exact le_trans h1 (mul_le_mul_of_nonneg_left (by linarith) hcoef)

theorem abs_mutualInfo_biUnion_union_right_le_min_colRow_compl_log_bdry_of_everyLine
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S R : Finset (Fin L))
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hSf₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S)
    (hRf₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrowh₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcolh₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hSh₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S)
    (hRh₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R) :
    |mutualInformation Ω (s.biUnion f) (t.biUnion g ∪ u.biUnion h)| ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hAS : ((∀ i : Fin L, ∃ j, (i, j) ∉ s.biUnion f) ∧
        (∀ i j : Fin L, (i, j) ∈ s.biUnion f → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ s.biUnion f) ∧
        (∀ i j : Fin L, (i, j) ∉ s.biUnion f → j ∈ S)) :=
    Or.inr ⟨fun i => let ⟨j, hj⟩ := hrowf₀ i; ⟨j, Finset.mem_biUnion.mpr ⟨k₀, hk₀, hj⟩⟩,
      fun i j hij => hSf₀ i j (fun h0 => hij (Finset.mem_biUnion.mpr ⟨k₀, hk₀, h0⟩))⟩
  have hAR : ((∀ j : Fin L, ∃ i, (i, j) ∉ s.biUnion f) ∧
        (∀ i j : Fin L, (i, j) ∈ s.biUnion f → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ s.biUnion f) ∧
        (∀ i j : Fin L, (i, j) ∉ s.biUnion f → i ∈ R)) :=
    Or.inr ⟨fun j => let ⟨i, hi⟩ := hcolf₀ j; ⟨i, Finset.mem_biUnion.mpr ⟨k₀, hk₀, hi⟩⟩,
      fun i j hij => hRf₀ i j (fun h0 => hij (Finset.mem_biUnion.mpr ⟨k₀, hk₀, h0⟩))⟩
  have hrowC : ∀ i : Fin L, ∃ j, (i, j) ∈ u.biUnion h := by
    intro i
    rcases hrowh₀ i with ⟨j, hj⟩
    exact ⟨j, Finset.mem_biUnion.mpr ⟨m₀, hm₀, hj⟩⟩
  have hcolC : ∀ j : Fin L, ∃ i, (i, j) ∈ u.biUnion h := by
    intro j
    rcases hcolh₀ j with ⟨i, hi⟩
    exact ⟨i, Finset.mem_biUnion.mpr ⟨m₀, hm₀, hi⟩⟩
  have hSC : ∀ i j : Fin L, (i, j) ∉ u.biUnion h → j ∈ S := by
    intro i j hij
    exact hSh₀ i j (fun h0 => hij (Finset.mem_biUnion.mpr ⟨m₀, hm₀, h0⟩))
  have hRC : ∀ i j : Fin L, (i, j) ∉ u.biUnion h → i ∈ R := by
    intro i j hij
    exact hRh₀ i j (fun h0 => hij (Finset.mem_biUnion.mpr ⟨m₀, hm₀, h0⟩))
  have h1 := abs_mutualInfo_union_right_le_min_colRow_compl_log_bdry_of_everyLine
    Ω hΩ (s.biUnion f) (t.biUnion g) (u.biUnion h) S R hAS hAR hrowC hcolC hSC hRC
  have hbdryf : (boundary (s.biUnion f) : ℝ) ≤ ∑ k ∈ s, (boundary (f k) : ℝ) := by
    exact_mod_cast boundary_biUnion_le s f
  have hbdryg : (boundary (t.biUnion g) : ℝ) ≤ ∑ l ∈ t, (boundary (g l) : ℝ) := by
    exact_mod_cast boundary_biUnion_le t g
  have hbdryh : (boundary (u.biUnion h) : ℝ) ≤ ∑ m ∈ u, (boundary (h m) : ℝ) := by
    exact_mod_cast boundary_biUnion_le u h
  have hcoef : 0 ≤ min (S.card : ℝ) (R.card : ℝ) * Real.log q :=
    mul_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Real.log_natCast_nonneg q)
  exact le_trans h1 (mul_le_mul_of_nonneg_left (by linarith) hcoef)

theorem abs_mutualInfo_biUnion_union_right_le_min_colRow_log_bdry_of_properBox_everyLine
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S R : Finset (Fin L))
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrowh₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcolh₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hSh₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S)
    (hRh₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R) :
    |mutualInformation Ω (s.biUnion f) (t.biUnion g ∪ u.biUnion h)| ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  rcases hproperS with ⟨j₀, hj₀⟩
  rcases hproperR with ⟨i₀, hi₀⟩
  have hAS₀ : ∀ i j : Fin L, (i, j) ∈ s.biUnion f → j ∈ S := by
    intro i j hij
    rcases Finset.mem_biUnion.mp hij with ⟨k, hk, hijk⟩
    exact hfS k hk i j hijk
  have hAR₀ : ∀ i j : Fin L, (i, j) ∈ s.biUnion f → i ∈ R := by
    intro i j hij
    rcases Finset.mem_biUnion.mp hij with ⟨k, hk, hijk⟩
    exact hfR k hk i j hijk
  have hAS : ((∀ i : Fin L, ∃ j, (i, j) ∉ s.biUnion f) ∧
        (∀ i j : Fin L, (i, j) ∈ s.biUnion f → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ s.biUnion f) ∧
        (∀ i j : Fin L, (i, j) ∉ s.biUnion f → j ∈ S)) :=
    Or.inl ⟨fun i => ⟨j₀, fun h => hj₀ (hAS₀ i j₀ h)⟩, hAS₀⟩
  have hAR : ((∀ j : Fin L, ∃ i, (i, j) ∉ s.biUnion f) ∧
        (∀ i j : Fin L, (i, j) ∈ s.biUnion f → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ s.biUnion f) ∧
        (∀ i j : Fin L, (i, j) ∉ s.biUnion f → i ∈ R)) :=
    Or.inl ⟨fun j => ⟨i₀, fun h => hi₀ (hAR₀ i₀ j h)⟩, hAR₀⟩
  have hrowC : ∀ i : Fin L, ∃ j, (i, j) ∈ u.biUnion h := by
    intro i
    rcases hrowh₀ i with ⟨j, hj⟩
    exact ⟨j, Finset.mem_biUnion.mpr ⟨m₀, hm₀, hj⟩⟩
  have hcolC : ∀ j : Fin L, ∃ i, (i, j) ∈ u.biUnion h := by
    intro j
    rcases hcolh₀ j with ⟨i, hi⟩
    exact ⟨i, Finset.mem_biUnion.mpr ⟨m₀, hm₀, hi⟩⟩
  have hSC : ∀ i j : Fin L, (i, j) ∉ u.biUnion h → j ∈ S := by
    intro i j hij
    exact hSh₀ i j (fun h0 => hij (Finset.mem_biUnion.mpr ⟨m₀, hm₀, h0⟩))
  have hRC : ∀ i j : Fin L, (i, j) ∉ u.biUnion h → i ∈ R := by
    intro i j hij
    exact hRh₀ i j (fun h0 => hij (Finset.mem_biUnion.mpr ⟨m₀, hm₀, h0⟩))
  have h1 := abs_mutualInfo_union_right_le_min_colRow_compl_log_bdry_of_everyLine
    Ω hΩ (s.biUnion f) (t.biUnion g) (u.biUnion h) S R hAS hAR hrowC hcolC hSC hRC
  have hbdryf : (boundary (s.biUnion f) : ℝ) ≤ ∑ k ∈ s, (boundary (f k) : ℝ) := by
    exact_mod_cast boundary_biUnion_le s f
  have hbdryg : (boundary (t.biUnion g) : ℝ) ≤ ∑ l ∈ t, (boundary (g l) : ℝ) := by
    exact_mod_cast boundary_biUnion_le t g
  have hbdryh : (boundary (u.biUnion h) : ℝ) ≤ ∑ m ∈ u, (boundary (h m) : ℝ) := by
    exact_mod_cast boundary_biUnion_le u h
  have hcoef : 0 ≤ min (S.card : ℝ) (R.card : ℝ) * Real.log q :=
    mul_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Real.log_natCast_nonneg q)
  exact le_trans h1 (mul_le_mul_of_nonneg_left (by linarith) hcoef)

theorem abs_mutualInfo_biUnion_union_right_edge_circuit_le_add_sum_boundary
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D) :
    |mutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g ∪ u.biUnion h)| ≤
      (2 * D * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have h1 := abs_mutualInfo_union_right_edge_circuit_le_add_boundary
    gs (s.biUnion f) (t.biUnion g) (u.biUnion h) c D hD
  have hbdryf : (boundary (s.biUnion f) : ℝ) ≤ ∑ k ∈ s, (boundary (f k) : ℝ) := by
    exact_mod_cast boundary_biUnion_le s f
  have hbdryg : (boundary (t.biUnion g) : ℝ) ≤ ∑ l ∈ t, (boundary (g l) : ℝ) := by
    exact_mod_cast boundary_biUnion_le t g
  have hbdryh : (boundary (u.biUnion h) : ℝ) ≤ ∑ m ∈ u, (boundary (h m) : ℝ) := by
    exact_mod_cast boundary_biUnion_le u h
  have hcoef : 0 ≤ 2 * (D : ℝ) * Real.log q :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg D))
      (Real.log_natCast_nonneg q)
  exact le_trans h1 (mul_le_mul_of_nonneg_left (by linarith) hcoef)

theorem abs_mutualInfo_biUnion_union_right_edge_circuit_le_min_depth_properBox
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S R : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R)
    (hgS : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S)
    (hgR : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R)
    (hhS : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S)
    (hhR : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R) :
    |mutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g ∪ u.biUnion h)| ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact abs_mutualInfo_biUnion_union_right_edge_circuit_le_add_sum_boundary gs s f t g u h c D hD
  · rw [min_eq_right hSR_le]
    exact abs_mutualInfo_biUnion_union_right_le_min_colRow_log_bdry_of_properBox
      _ hΩ s f t g u h S R hproperS hproperR hfS hfR hgS hgR hhS hhR

theorem abs_mutualInfo_biUnion_union_right_edge_circuit_le_min_depth_everyLine
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S R : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hSf₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S)
    (hRf₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrowh₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcolh₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hSh₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S)
    (hRh₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R) :
    |mutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g ∪ u.biUnion h)| ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact abs_mutualInfo_biUnion_union_right_edge_circuit_le_add_sum_boundary gs s f t g u h c D hD
  · rw [min_eq_right hSR_le]
    exact abs_mutualInfo_biUnion_union_right_le_min_colRow_compl_log_bdry_of_everyLine
      _ hΩ s f t g u h S R hk₀ hrowf₀ hcolf₀ hSf₀ hRf₀ hm₀ hrowh₀ hcolh₀ hSh₀ hRh₀

theorem abs_tripartiteInfo_biUnion₃_le_two_min_colRow_log_bdry_of_properBox_everyLine
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S R : Finset (Fin L))
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hSg₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S)
    (hRg₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrowh₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcolh₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hSh₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S)
    (hRh₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R) :
    |tripartiteInformation Ω (s.biUnion f) (t.biUnion g) (u.biUnion h)| ≤
      2 * (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  rcases hproperS with ⟨j₀, hj₀⟩
  rcases hproperR with ⟨i₀, hi₀⟩
  have hAS₀ : ∀ i j : Fin L, (i, j) ∈ s.biUnion f → j ∈ S := by
    intro i j hij
    rcases Finset.mem_biUnion.mp hij with ⟨k, hk, hijk⟩
    exact hfS k hk i j hijk
  have hAR₀ : ∀ i j : Fin L, (i, j) ∈ s.biUnion f → i ∈ R := by
    intro i j hij
    rcases Finset.mem_biUnion.mp hij with ⟨k, hk, hijk⟩
    exact hfR k hk i j hijk
  have hAS : ((∀ i : Fin L, ∃ j, (i, j) ∉ s.biUnion f) ∧
        (∀ i j : Fin L, (i, j) ∈ s.biUnion f → j ∈ S)) ∨
      ((∀ i : Fin L, ∃ j, (i, j) ∈ s.biUnion f) ∧
        (∀ i j : Fin L, (i, j) ∉ s.biUnion f → j ∈ S)) :=
    Or.inl ⟨fun i => ⟨j₀, fun h => hj₀ (hAS₀ i j₀ h)⟩, hAS₀⟩
  have hAR : ((∀ j : Fin L, ∃ i, (i, j) ∉ s.biUnion f) ∧
        (∀ i j : Fin L, (i, j) ∈ s.biUnion f → i ∈ R)) ∨
      ((∀ j : Fin L, ∃ i, (i, j) ∈ s.biUnion f) ∧
        (∀ i j : Fin L, (i, j) ∉ s.biUnion f → i ∈ R)) :=
    Or.inl ⟨fun j => ⟨i₀, fun h => hi₀ (hAR₀ i₀ j h)⟩, hAR₀⟩
  have hrowB : ∀ i : Fin L, ∃ j, (i, j) ∈ t.biUnion g := by
    intro i
    rcases hrowg₀ i with ⟨j, hj⟩
    exact ⟨j, Finset.mem_biUnion.mpr ⟨l₀, hl₀, hj⟩⟩
  have hcolB : ∀ j : Fin L, ∃ i, (i, j) ∈ t.biUnion g := by
    intro j
    rcases hcolg₀ j with ⟨i, hi⟩
    exact ⟨i, Finset.mem_biUnion.mpr ⟨l₀, hl₀, hi⟩⟩
  have hSB : ∀ i j : Fin L, (i, j) ∉ t.biUnion g → j ∈ S := by
    intro i j hij
    exact hSg₀ i j (fun h0 => hij (Finset.mem_biUnion.mpr ⟨l₀, hl₀, h0⟩))
  have hRB : ∀ i j : Fin L, (i, j) ∉ t.biUnion g → i ∈ R := by
    intro i j hij
    exact hRg₀ i j (fun h0 => hij (Finset.mem_biUnion.mpr ⟨l₀, hl₀, h0⟩))
  have h1 := abs_tripartiteInfo_biUnion_right_le_two_min_colRow_compl_log_bdry_of_everyLine
    Ω hΩ (s.biUnion f) (t.biUnion g) u h S R hAS hAR hrowB hcolB hSB hRB
    hm₀ hrowh₀ hcolh₀ hSh₀ hRh₀
  have hbdryf : (boundary (s.biUnion f) : ℝ) ≤ ∑ k ∈ s, (boundary (f k) : ℝ) := by
    exact_mod_cast boundary_biUnion_le s f
  have hbdryg : (boundary (t.biUnion g) : ℝ) ≤ ∑ l ∈ t, (boundary (g l) : ℝ) := by
    exact_mod_cast boundary_biUnion_le t g
  have hcoef : 0 ≤ 2 * (min (S.card : ℝ) (R.card : ℝ) * Real.log q) :=
    mul_nonneg (by norm_num)
      (mul_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (Real.log_natCast_nonneg q))
  exact le_trans h1 (mul_le_mul_of_nonneg_left (by linarith) hcoef)

theorem abs_tripartiteInfo_biUnion₃_edge_circuit_le_two_min_depth_properBox_everyLine
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S R : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hSg₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S)
    (hRg₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrowh₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcolh₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hSh₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S)
    (hRh₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R) :
    |tripartiteInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g) (u.biUnion h)| ≤
      2 * (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    linarith [abs_tripartiteInfo_biUnion₃_edge_circuit_le_add_sum_boundary gs s f t g u h c D hD]
  · rw [min_eq_right hSR_le]
    exact abs_tripartiteInfo_biUnion₃_le_two_min_colRow_log_bdry_of_properBox_everyLine
      _ hΩ s f t g u h S R hproperS hproperR hfS hfR hl₀ hrowg₀ hcolg₀ hSg₀ hRg₀
      hm₀ hrowh₀ hcolh₀ hSh₀ hRh₀

theorem mutualInfo_biUnion_compl_right_le_two_min_colRow_log_sum_bdry_of_properBox
    {q : ℕ} {ι : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L)) (S R : Finset (Fin L))
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R) :
    mutualInformation Ω (s.biUnion f) (s.biUnion f)ᶜ ≤
      2 * (min (S.card : ℝ) (R.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) := by
  rw [mutualInformation_compl_right Ω hΩ (s.biUnion f)]
  linarith [vonNeumannEntropy_biUnion_le_min_colSupport_rowSupport_log_sum_bdry_of_properBox
    Ω hΩ s f S R hproperS hproperR hfS hfR]

theorem mutualInfo_biUnion_compl_right_le_two_min_colRow_compl_log_sum_bdry_of_everyLine
    {q : ℕ} {ι : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L)) (S R : Finset (Fin L))
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrow₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcol₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S)
    (hR₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R) :
    mutualInformation Ω (s.biUnion f) (s.biUnion f)ᶜ ≤
      2 * (min (S.card : ℝ) (R.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) := by
  rw [mutualInformation_compl_right Ω hΩ (s.biUnion f)]
  linarith [vonNeumannEntropy_biUnion_le_min_colRow_compl_log_sum_bdry_of_everyLine
    Ω hΩ s f S R hk₀ hrow₀ hcol₀ hS₀ hR₀]

theorem mutualInfo_biUnion_compl_right_edge_circuit_le_sum_boundary
    {q : ℕ} {ι : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D) :
    mutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (s.biUnion f)ᶜ ≤
      (4 * D * Real.log q) * ∑ k ∈ s, boundary (f k) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rw [mutualInformation_compl_right _ hΩ (s.biUnion f)]
  linarith [vonNeumannEntropy_biUnion_edge_circuit_le_sum_boundary gs s f c D hD]

theorem mutualInfo_biUnion_compl_right_edge_circuit_le_two_min_depth_properBox
    {q : ℕ} {ι : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L)) (S R : Finset (Fin L))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R) :
    mutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (s.biUnion f)ᶜ ≤
      2 * (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        ∑ k ∈ s, boundary (f k) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    linarith [mutualInfo_biUnion_compl_right_edge_circuit_le_sum_boundary gs s f c D hD]
  · rw [min_eq_right hSR_le]
    exact mutualInfo_biUnion_compl_right_le_two_min_colRow_log_sum_bdry_of_properBox
      _ hΩ s f S R hproperS hproperR hfS hfR

theorem mutualInfo_biUnion_compl_right_edge_circuit_le_two_min_depth_everyLine
    {q : ℕ} {ι : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L)) (S R : Finset (Fin L))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrow₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcol₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S)
    (hR₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R) :
    mutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (s.biUnion f)ᶜ ≤
      2 * (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        ∑ k ∈ s, boundary (f k) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    linarith [mutualInfo_biUnion_compl_right_edge_circuit_le_sum_boundary gs s f c D hD]
  · rw [min_eq_right hSR_le]
    exact mutualInfo_biUnion_compl_right_le_two_min_colRow_compl_log_sum_bdry_of_everyLine
      _ hΩ s f S R hk₀ hrow₀ hcol₀ hS₀ hR₀

theorem abs_condEntropy_biUnion_compl_right_le_min_colRow_log_sum_bdry_of_properBox
    {q : ℕ} {ι : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L)) (S R : Finset (Fin L))
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R) :
    |conditionalEntropy Ω (s.biUnion f) (s.biUnion f)ᶜ| ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) := by
  rw [conditionalEntropy_compl_right Ω hΩ (s.biUnion f), abs_neg,
    abs_of_nonneg (vonNeumannEntropy_nonneg Ω hΩ (s.biUnion f))]
  exact vonNeumannEntropy_biUnion_le_min_colSupport_rowSupport_log_sum_bdry_of_properBox
    Ω hΩ s f S R hproperS hproperR hfS hfR

theorem abs_condEntropy_biUnion_compl_right_le_min_colRow_compl_log_sum_bdry_of_everyLine
    {q : ℕ} {ι : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L)) (S R : Finset (Fin L))
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrow₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcol₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S)
    (hR₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R) :
    |conditionalEntropy Ω (s.biUnion f) (s.biUnion f)ᶜ| ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) := by
  rw [conditionalEntropy_compl_right Ω hΩ (s.biUnion f), abs_neg,
    abs_of_nonneg (vonNeumannEntropy_nonneg Ω hΩ (s.biUnion f))]
  exact vonNeumannEntropy_biUnion_le_min_colRow_compl_log_sum_bdry_of_everyLine
    Ω hΩ s f S R hk₀ hrow₀ hcol₀ hS₀ hR₀

theorem abs_condEntropy_biUnion_compl_right_edge_circuit_le_sum_boundary
    {q : ℕ} {ι : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D) :
    |conditionalEntropy
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (s.biUnion f)ᶜ| ≤
      (2 * D * Real.log q) * ∑ k ∈ s, boundary (f k) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rw [conditionalEntropy_compl_right _ hΩ (s.biUnion f), abs_neg,
    abs_of_nonneg (vonNeumannEntropy_nonneg _ hΩ (s.biUnion f))]
  exact vonNeumannEntropy_biUnion_edge_circuit_le_sum_boundary gs s f c D hD

theorem abs_condEntropy_biUnion_compl_right_edge_circuit_le_min_depth_properBox
    {q : ℕ} {ι : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L)) (S R : Finset (Fin L))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R) :
    |conditionalEntropy
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (s.biUnion f)ᶜ| ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        ∑ k ∈ s, boundary (f k) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact abs_condEntropy_biUnion_compl_right_edge_circuit_le_sum_boundary gs s f c D hD
  · rw [min_eq_right hSR_le]
    exact abs_condEntropy_biUnion_compl_right_le_min_colRow_log_sum_bdry_of_properBox
      _ hΩ s f S R hproperS hproperR hfS hfR

theorem abs_condEntropy_biUnion_compl_right_edge_circuit_le_min_depth_everyLine
    {q : ℕ} {ι : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L)) (S R : Finset (Fin L))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrow₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcol₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S)
    (hR₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R) :
    |conditionalEntropy
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (s.biUnion f)ᶜ| ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        ∑ k ∈ s, boundary (f k) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact abs_condEntropy_biUnion_compl_right_edge_circuit_le_sum_boundary gs s f c D hD
  · rw [min_eq_right hSR_le]
    exact abs_condEntropy_biUnion_compl_right_le_min_colRow_compl_log_sum_bdry_of_everyLine
      _ hΩ s f S R hk₀ hrow₀ hcol₀ hS₀ hR₀

theorem abs_condMutualInfo_biUnion_compl_union_le_min_colRow_log_bdry_of_properBox
    {q : ℕ} {ι κ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g))
    (S R : Finset (Fin L))
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R)
    (hgS : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S)
    (hgR : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R) :
    |conditionalMutualInformation Ω (s.biUnion f) (t.biUnion g)
        (s.biUnion f ∪ t.biUnion g)ᶜ| ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l)) := by
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation Ω hΩ hdisj]
  exact abs_mutualInfo_biUnion_biUnion_le_min_colRow_log_bdry_of_properBox
    Ω hΩ s f t g S R hproperS hproperR hfS hfR hgS hgR

theorem abs_condMutualInfo_biUnion_compl_union_le_min_colRow_compl_log_bdry_of_everyLine
    {q : ℕ} {ι κ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g))
    (S R : Finset (Fin L))
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hSf₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S)
    (hRf₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hSg₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S)
    (hRg₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R) :
    |conditionalMutualInformation Ω (s.biUnion f) (t.biUnion g)
        (s.biUnion f ∪ t.biUnion g)ᶜ| ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l)) := by
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation Ω hΩ hdisj]
  exact abs_mutualInfo_biUnion_biUnion_le_min_colRow_compl_log_bdry_of_everyLine
    Ω hΩ s f t g S R hk₀ hrowf₀ hcolf₀ hSf₀ hRf₀ hl₀ hrowg₀ hcolg₀ hSg₀ hRg₀

theorem abs_condMutualInfo_biUnion_compl_union_edge_circuit_le_add_sum_boundary
    {q : ℕ} {ι κ : Type*} (gs : List (EdgeGate L q))
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D) :
    |conditionalMutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g) (s.biUnion f ∪ t.biUnion g)ᶜ| ≤
      (2 * D * Real.log q) * (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation _ hΩ hdisj]
  exact abs_mutualInfo_biUnion_biUnion_edge_circuit_le_add_sum_boundary gs s f t g c D hD

theorem abs_condMutualInfo_biUnion_compl_union_edge_circuit_le_min_depth_properBox
    {q : ℕ} {ι κ : Type*} (gs : List (EdgeGate L q))
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g))
    (S R : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R)
    (hgS : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S)
    (hgR : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R) :
    |conditionalMutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g) (s.biUnion f ∪ t.biUnion g)ᶜ| ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact abs_condMutualInfo_biUnion_compl_union_edge_circuit_le_add_sum_boundary gs hdisj c D hD
  · rw [min_eq_right hSR_le]
    exact abs_condMutualInfo_biUnion_compl_union_le_min_colRow_log_bdry_of_properBox
      _ hΩ hdisj S R hproperS hproperR hfS hfR hgS hgR

theorem abs_condMutualInfo_biUnion_compl_union_edge_circuit_le_min_depth_everyLine
    {q : ℕ} {ι κ : Type*} (gs : List (EdgeGate L q))
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g))
    (S R : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hSf₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S)
    (hRf₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hSg₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S)
    (hRg₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R) :
    |conditionalMutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g) (s.biUnion f ∪ t.biUnion g)ᶜ| ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact abs_condMutualInfo_biUnion_compl_union_edge_circuit_le_add_sum_boundary gs hdisj c D hD
  · rw [min_eq_right hSR_le]
    exact abs_condMutualInfo_biUnion_compl_union_le_min_colRow_compl_log_bdry_of_everyLine
      _ hΩ hdisj S R hk₀ hrowf₀ hcolf₀ hSf₀ hRf₀ hl₀ hrowg₀ hcolg₀ hSg₀ hRg₀

theorem abs_mutualInfo_biUnion_biUnion_edge_circuit_le_min_depth_properBox_everyLine
    {q : ℕ} {ι κ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (S R : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hSg₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S)
    (hRg₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R) :
    |mutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g)| ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact abs_mutualInfo_biUnion_biUnion_edge_circuit_le_add_sum_boundary gs s f t g c D hD
  · rw [min_eq_right hSR_le]
    exact abs_mutualInfo_biUnion_biUnion_le_min_colRow_log_bdry_of_properBox_everyLine
      _ hΩ s f t g S R hproperS hproperR hfS hfR hl₀ hrowg₀ hcolg₀ hSg₀ hRg₀

theorem abs_mutualInfo_biUnion_union_right_edge_circuit_le_min_depth_properBox_everyLine
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S R : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrowh₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcolh₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hSh₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S)
    (hRh₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R) :
    |mutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g ∪ u.biUnion h)| ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact abs_mutualInfo_biUnion_union_right_edge_circuit_le_add_sum_boundary
      gs s f t g u h c D hD
  · rw [min_eq_right hSR_le]
    exact abs_mutualInfo_biUnion_union_right_le_min_colRow_log_bdry_of_properBox_everyLine
      _ hΩ s f t g u h S R hproperS hproperR hfS hfR hm₀ hrowh₀ hcolh₀ hSh₀ hRh₀

theorem abs_condMutualInfo_biUnion_compl_union_le_min_colRow_log_bdry_of_properBox_everyLine
    {q : ℕ} {ι κ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g))
    (S R : Finset (Fin L))
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hSg₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S)
    (hRg₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R) :
    |conditionalMutualInformation Ω (s.biUnion f) (t.biUnion g)
        (s.biUnion f ∪ t.biUnion g)ᶜ| ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l)) := by
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation Ω hΩ hdisj]
  exact abs_mutualInfo_biUnion_biUnion_le_min_colRow_log_bdry_of_properBox_everyLine
    Ω hΩ s f t g S R hproperS hproperR hfS hfR hl₀ hrowg₀ hcolg₀ hSg₀ hRg₀

theorem abs_condMutualInfo_biUnion_compl_union_edge_circuit_le_min_depth_properBox_everyLine
    {q : ℕ} {ι κ : Type*} (gs : List (EdgeGate L q))
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g))
    (S R : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hSg₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S)
    (hRg₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R) :
    |conditionalMutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g) (s.biUnion f ∪ t.biUnion g)ᶜ| ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact abs_condMutualInfo_biUnion_compl_union_edge_circuit_le_add_sum_boundary gs hdisj c D hD
  · rw [min_eq_right hSR_le]
    exact abs_condMutualInfo_biUnion_compl_union_le_min_colRow_log_bdry_of_properBox_everyLine
      _ hΩ hdisj S R hproperS hproperR hfS hfR hl₀ hrowg₀ hcolg₀ hSg₀ hRg₀

theorem mutualInfo_biUnion_union_biUnion_compl_right_le_two_min_colRow_log_bdry_of_properBox
    {q : ℕ} {ι κ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (S R : Finset (Fin L))
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R)
    (hgS : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S)
    (hgR : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R) :
    mutualInformation Ω (s.biUnion f ∪ t.biUnion g) (s.biUnion f ∪ t.biUnion g)ᶜ ≤
      2 * (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l)) := by
  rw [mutualInformation_compl_right Ω hΩ (s.biUnion f ∪ t.biUnion g)]
  linarith [vonNeumannEntropy_biUnion_union_biUnion_le_min_colRow_log_bdry_of_properBox
    Ω hΩ s f t g S R hproperS hproperR hfS hfR hgS hgR]

theorem mutualInfo_biUnion_union_biUnion_compl_right_le_two_min_colRow_compl_log_bdry_of_everyLine
    {q : ℕ} {ι κ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (S R : Finset (Fin L))
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrow₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcol₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S)
    (hR₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R) :
    mutualInformation Ω (s.biUnion f ∪ t.biUnion g) (s.biUnion f ∪ t.biUnion g)ᶜ ≤
      2 * (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l)) := by
  rw [mutualInformation_compl_right Ω hΩ (s.biUnion f ∪ t.biUnion g)]
  linarith [vonNeumannEntropy_biUnion_union_biUnion_le_min_colRow_compl_log_bdry_of_everyLine
    Ω hΩ s f t g S R hl₀ hrow₀ hcol₀ hS₀ hR₀]

theorem mutualInfo_biUnion_union_biUnion_compl_right_edge_circuit_le_add_sum_boundary
    {q : ℕ} {ι κ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D) :
    mutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f ∪ t.biUnion g) (s.biUnion f ∪ t.biUnion g)ᶜ ≤
      (4 * D * Real.log q) * (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rw [mutualInformation_compl_right _ hΩ (s.biUnion f ∪ t.biUnion g)]
  linarith [vonNeumannEntropy_biUnion_union_biUnion_edge_circuit_le_add_sum_boundary
    gs s f t g c D hD]

theorem mutualInfo_biUnion_union_biUnion_compl_right_edge_circuit_le_two_min_depth_properBox
    {q : ℕ} {ι κ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (S R : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R)
    (hgS : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S)
    (hgR : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R) :
    mutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f ∪ t.biUnion g) (s.biUnion f ∪ t.biUnion g)ᶜ ≤
      2 * (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    linarith [mutualInfo_biUnion_union_biUnion_compl_right_edge_circuit_le_add_sum_boundary
      gs s f t g c D hD]
  · rw [min_eq_right hSR_le]
    exact mutualInfo_biUnion_union_biUnion_compl_right_le_two_min_colRow_log_bdry_of_properBox
      _ hΩ s f t g S R hproperS hproperR hfS hfR hgS hgR

theorem mutualInfo_biUnion_union_biUnion_compl_right_edge_circuit_le_two_min_depth_everyLine
    {q : ℕ} {ι κ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (S R : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrow₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcol₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S)
    (hR₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R) :
    mutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f ∪ t.biUnion g) (s.biUnion f ∪ t.biUnion g)ᶜ ≤
      2 * (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    linarith [mutualInfo_biUnion_union_biUnion_compl_right_edge_circuit_le_add_sum_boundary
      gs s f t g c D hD]
  · rw [min_eq_right hSR_le]
    exact mutualInfo_biUnion_union_biUnion_compl_right_le_two_min_colRow_compl_log_bdry_of_everyLine
      _ hΩ s f t g S R hl₀ hrow₀ hcol₀ hS₀ hR₀

theorem abs_condEntropy_biUnion_union_biUnion_compl_right_le_min_colRow_log_bdry_of_properBox
    {q : ℕ} {ι κ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (S R : Finset (Fin L))
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R)
    (hgS : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S)
    (hgR : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R) :
    |conditionalEntropy Ω (s.biUnion f ∪ t.biUnion g) (s.biUnion f ∪ t.biUnion g)ᶜ| ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l)) := by
  rw [conditionalEntropy_compl_right Ω hΩ (s.biUnion f ∪ t.biUnion g), abs_neg,
    abs_of_nonneg (vonNeumannEntropy_nonneg Ω hΩ (s.biUnion f ∪ t.biUnion g))]
  exact vonNeumannEntropy_biUnion_union_biUnion_le_min_colRow_log_bdry_of_properBox
    Ω hΩ s f t g S R hproperS hproperR hfS hfR hgS hgR

theorem abs_condEntropy_biUnion_union_biUnion_compl_right_le_min_colRow_compl_log_bdry_of_everyLine
    {q : ℕ} {ι κ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (S R : Finset (Fin L))
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrow₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcol₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S)
    (hR₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R) :
    |conditionalEntropy Ω (s.biUnion f ∪ t.biUnion g) (s.biUnion f ∪ t.biUnion g)ᶜ| ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l)) := by
  rw [conditionalEntropy_compl_right Ω hΩ (s.biUnion f ∪ t.biUnion g), abs_neg,
    abs_of_nonneg (vonNeumannEntropy_nonneg Ω hΩ (s.biUnion f ∪ t.biUnion g))]
  exact vonNeumannEntropy_biUnion_union_biUnion_le_min_colRow_compl_log_bdry_of_everyLine
    Ω hΩ s f t g S R hl₀ hrow₀ hcol₀ hS₀ hR₀

theorem abs_condEntropy_biUnion_union_biUnion_compl_right_edge_circuit_le_add_sum_boundary
    {q : ℕ} {ι κ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D) :
    |conditionalEntropy
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f ∪ t.biUnion g) (s.biUnion f ∪ t.biUnion g)ᶜ| ≤
      (2 * D * Real.log q) * (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rw [conditionalEntropy_compl_right _ hΩ (s.biUnion f ∪ t.biUnion g), abs_neg,
    abs_of_nonneg (vonNeumannEntropy_nonneg _ hΩ (s.biUnion f ∪ t.biUnion g))]
  exact vonNeumannEntropy_biUnion_union_biUnion_edge_circuit_le_add_sum_boundary
    gs s f t g c D hD

theorem abs_condEntropy_biUnion_union_biUnion_compl_right_edge_circuit_le_min_depth_properBox
    {q : ℕ} {ι κ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (S R : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R)
    (hgS : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S)
    (hgR : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R) :
    |conditionalEntropy
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f ∪ t.biUnion g) (s.biUnion f ∪ t.biUnion g)ᶜ| ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact abs_condEntropy_biUnion_union_biUnion_compl_right_edge_circuit_le_add_sum_boundary
      gs s f t g c D hD
  · rw [min_eq_right hSR_le]
    exact abs_condEntropy_biUnion_union_biUnion_compl_right_le_min_colRow_log_bdry_of_properBox
      _ hΩ s f t g S R hproperS hproperR hfS hfR hgS hgR

theorem abs_condEntropy_biUnion_union_biUnion_compl_right_edge_circuit_le_min_depth_everyLine
    {q : ℕ} {ι κ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (S R : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrow₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcol₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S)
    (hR₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R) :
    |conditionalEntropy
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f ∪ t.biUnion g) (s.biUnion f ∪ t.biUnion g)ᶜ| ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact abs_condEntropy_biUnion_union_biUnion_compl_right_edge_circuit_le_add_sum_boundary
      gs s f t g c D hD
  · rw [min_eq_right hSR_le]
    exact abs_condEntropy_biUnion_union_biUnion_compl_right_le_min_colRow_compl_log_bdry_of_everyLine
      _ hΩ s f t g S R hl₀ hrow₀ hcol₀ hS₀ hR₀

theorem mutualInfo_biUnion₃_union_compl_right_le_two_min_colRow_log_bdry_of_properBox
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S R : Finset (Fin L))
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R)
    (hgS : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S)
    (hgR : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R)
    (hhS : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S)
    (hhR : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R) :
    mutualInformation Ω (s.biUnion f ∪ t.biUnion g ∪ u.biUnion h)
        (s.biUnion f ∪ t.biUnion g ∪ u.biUnion h)ᶜ ≤
      2 * (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  rw [mutualInformation_compl_right Ω hΩ (s.biUnion f ∪ t.biUnion g ∪ u.biUnion h)]
  linarith [vonNeumannEntropy_biUnion₃_union_le_min_colRow_log_bdry_of_properBox
    Ω hΩ s f t g u h S R hproperS hproperR hfS hfR hgS hgR hhS hhR]

theorem mutualInfo_biUnion₃_union_compl_right_le_two_min_colRow_compl_log_bdry_of_everyLine
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S R : Finset (Fin L))
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrow₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcol₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hS₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S)
    (hR₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R) :
    mutualInformation Ω (s.biUnion f ∪ t.biUnion g ∪ u.biUnion h)
        (s.biUnion f ∪ t.biUnion g ∪ u.biUnion h)ᶜ ≤
      2 * (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  rw [mutualInformation_compl_right Ω hΩ (s.biUnion f ∪ t.biUnion g ∪ u.biUnion h)]
  linarith [vonNeumannEntropy_biUnion₃_union_le_min_colRow_compl_log_bdry_of_everyLine
    Ω hΩ s f t g u h S R hm₀ hrow₀ hcol₀ hS₀ hR₀]

theorem mutualInfo_biUnion₃_union_compl_right_edge_circuit_le_add_sum_boundary
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D) :
    mutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f ∪ t.biUnion g ∪ u.biUnion h)
        (s.biUnion f ∪ t.biUnion g ∪ u.biUnion h)ᶜ ≤
      (4 * D * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rw [mutualInformation_compl_right _ hΩ (s.biUnion f ∪ t.biUnion g ∪ u.biUnion h)]
  linarith [vonNeumannEntropy_biUnion₃_union_edge_circuit_le_add_sum_boundary
    gs s f t g u h c D hD]

theorem mutualInfo_biUnion₃_union_compl_right_edge_circuit_le_two_min_depth_properBox
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S R : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R)
    (hgS : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S)
    (hgR : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R)
    (hhS : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S)
    (hhR : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R) :
    mutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f ∪ t.biUnion g ∪ u.biUnion h)
        (s.biUnion f ∪ t.biUnion g ∪ u.biUnion h)ᶜ ≤
      2 * (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    linarith [mutualInfo_biUnion₃_union_compl_right_edge_circuit_le_add_sum_boundary
      gs s f t g u h c D hD]
  · rw [min_eq_right hSR_le]
    exact mutualInfo_biUnion₃_union_compl_right_le_two_min_colRow_log_bdry_of_properBox
      _ hΩ s f t g u h S R hproperS hproperR hfS hfR hgS hgR hhS hhR

theorem mutualInfo_biUnion₃_union_compl_right_edge_circuit_le_two_min_depth_everyLine
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S R : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrow₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcol₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hS₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S)
    (hR₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R) :
    mutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f ∪ t.biUnion g ∪ u.biUnion h)
        (s.biUnion f ∪ t.biUnion g ∪ u.biUnion h)ᶜ ≤
      2 * (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    linarith [mutualInfo_biUnion₃_union_compl_right_edge_circuit_le_add_sum_boundary
      gs s f t g u h c D hD]
  · rw [min_eq_right hSR_le]
    exact mutualInfo_biUnion₃_union_compl_right_le_two_min_colRow_compl_log_bdry_of_everyLine
      _ hΩ s f t g u h S R hm₀ hrow₀ hcol₀ hS₀ hR₀

theorem abs_condEntropy_biUnion₃_union_compl_right_le_min_colRow_log_bdry_of_properBox
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S R : Finset (Fin L))
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R)
    (hgS : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S)
    (hgR : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R)
    (hhS : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S)
    (hhR : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R) :
    |conditionalEntropy Ω (s.biUnion f ∪ t.biUnion g ∪ u.biUnion h)
        (s.biUnion f ∪ t.biUnion g ∪ u.biUnion h)ᶜ| ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  rw [conditionalEntropy_compl_right Ω hΩ (s.biUnion f ∪ t.biUnion g ∪ u.biUnion h), abs_neg,
    abs_of_nonneg (vonNeumannEntropy_nonneg Ω hΩ (s.biUnion f ∪ t.biUnion g ∪ u.biUnion h))]
  exact vonNeumannEntropy_biUnion₃_union_le_min_colRow_log_bdry_of_properBox
    Ω hΩ s f t g u h S R hproperS hproperR hfS hfR hgS hgR hhS hhR

theorem abs_condEntropy_biUnion₃_union_compl_right_le_min_colRow_compl_log_bdry_of_everyLine
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S R : Finset (Fin L))
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrow₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcol₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hS₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S)
    (hR₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R) :
    |conditionalEntropy Ω (s.biUnion f ∪ t.biUnion g ∪ u.biUnion h)
        (s.biUnion f ∪ t.biUnion g ∪ u.biUnion h)ᶜ| ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  rw [conditionalEntropy_compl_right Ω hΩ (s.biUnion f ∪ t.biUnion g ∪ u.biUnion h), abs_neg,
    abs_of_nonneg (vonNeumannEntropy_nonneg Ω hΩ (s.biUnion f ∪ t.biUnion g ∪ u.biUnion h))]
  exact vonNeumannEntropy_biUnion₃_union_le_min_colRow_compl_log_bdry_of_everyLine
    Ω hΩ s f t g u h S R hm₀ hrow₀ hcol₀ hS₀ hR₀

theorem abs_condEntropy_biUnion₃_union_compl_right_edge_circuit_le_add_sum_boundary
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D) :
    |conditionalEntropy
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f ∪ t.biUnion g ∪ u.biUnion h)
        (s.biUnion f ∪ t.biUnion g ∪ u.biUnion h)ᶜ| ≤
      (2 * D * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rw [conditionalEntropy_compl_right _ hΩ (s.biUnion f ∪ t.biUnion g ∪ u.biUnion h), abs_neg,
    abs_of_nonneg (vonNeumannEntropy_nonneg _ hΩ (s.biUnion f ∪ t.biUnion g ∪ u.biUnion h))]
  exact vonNeumannEntropy_biUnion₃_union_edge_circuit_le_add_sum_boundary
    gs s f t g u h c D hD

theorem abs_condEntropy_biUnion₃_union_compl_right_edge_circuit_le_min_depth_properBox
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S R : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R)
    (hgS : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S)
    (hgR : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R)
    (hhS : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S)
    (hhR : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R) :
    |conditionalEntropy
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f ∪ t.biUnion g ∪ u.biUnion h)
        (s.biUnion f ∪ t.biUnion g ∪ u.biUnion h)ᶜ| ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact abs_condEntropy_biUnion₃_union_compl_right_edge_circuit_le_add_sum_boundary
      gs s f t g u h c D hD
  · rw [min_eq_right hSR_le]
    exact abs_condEntropy_biUnion₃_union_compl_right_le_min_colRow_log_bdry_of_properBox
      _ hΩ s f t g u h S R hproperS hproperR hfS hfR hgS hgR hhS hhR

theorem abs_condEntropy_biUnion₃_union_compl_right_edge_circuit_le_min_depth_everyLine
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S R : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrow₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcol₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hS₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S)
    (hR₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R) :
    |conditionalEntropy
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f ∪ t.biUnion g ∪ u.biUnion h)
        (s.biUnion f ∪ t.biUnion g ∪ u.biUnion h)ᶜ| ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact abs_condEntropy_biUnion₃_union_compl_right_edge_circuit_le_add_sum_boundary
      gs s f t g u h c D hD
  · rw [min_eq_right hSR_le]
    exact abs_condEntropy_biUnion₃_union_compl_right_le_min_colRow_compl_log_bdry_of_everyLine
      _ hΩ s f t g u h S R hm₀ hrow₀ hcol₀ hS₀ hR₀

theorem abs_condMutualInfo_biUnion_union_right_compl_union_le_min_colRow_log_bdry_of_properBox
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    {u : Finset μ} {h : μ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g ∪ u.biUnion h))
    (S R : Finset (Fin L))
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R)
    (hgS : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S)
    (hgR : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R)
    (hhS : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S)
    (hhR : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R) :
    |conditionalMutualInformation Ω (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
        (s.biUnion f ∪ (t.biUnion g ∪ u.biUnion h))ᶜ| ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation Ω hΩ hdisj]
  exact abs_mutualInfo_biUnion_union_right_le_min_colRow_log_bdry_of_properBox
    Ω hΩ s f t g u h S R hproperS hproperR hfS hfR hgS hgR hhS hhR

theorem abs_condMutualInfo_biUnion_union_right_compl_union_le_min_colRow_compl_log_bdry_of_everyLine
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    {u : Finset μ} {h : μ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g ∪ u.biUnion h))
    (S R : Finset (Fin L))
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hSf₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S)
    (hRf₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrowh₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcolh₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hSh₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S)
    (hRh₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R) :
    |conditionalMutualInformation Ω (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
        (s.biUnion f ∪ (t.biUnion g ∪ u.biUnion h))ᶜ| ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation Ω hΩ hdisj]
  exact abs_mutualInfo_biUnion_union_right_le_min_colRow_compl_log_bdry_of_everyLine
    Ω hΩ s f t g u h S R hk₀ hrowf₀ hcolf₀ hSf₀ hRf₀ hm₀ hrowh₀ hcolh₀ hSh₀ hRh₀

theorem abs_condMutualInfo_biUnion_union_right_compl_union_le_min_colRow_log_bdry_of_properBox_everyLine
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    {u : Finset μ} {h : μ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g ∪ u.biUnion h))
    (S R : Finset (Fin L))
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrowh₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcolh₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hSh₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S)
    (hRh₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R) :
    |conditionalMutualInformation Ω (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
        (s.biUnion f ∪ (t.biUnion g ∪ u.biUnion h))ᶜ| ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation Ω hΩ hdisj]
  exact abs_mutualInfo_biUnion_union_right_le_min_colRow_log_bdry_of_properBox_everyLine
    Ω hΩ s f t g u h S R hproperS hproperR hfS hfR hm₀ hrowh₀ hcolh₀ hSh₀ hRh₀

theorem abs_condMutualInfo_biUnion_union_right_compl_union_edge_circuit_le_add_sum_boundary
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    {u : Finset μ} {h : μ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g ∪ u.biUnion h))
    (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D) :
    |conditionalMutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
        (s.biUnion f ∪ (t.biUnion g ∪ u.biUnion h))ᶜ| ≤
      (2 * D * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation _ hΩ hdisj]
  exact abs_mutualInfo_biUnion_union_right_edge_circuit_le_add_sum_boundary gs s f t g u h c D hD

theorem abs_condMutualInfo_biUnion_union_right_compl_union_edge_circuit_le_min_depth_properBox
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    {u : Finset μ} {h : μ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g ∪ u.biUnion h))
    (S R : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R)
    (hgS : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S)
    (hgR : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R)
    (hhS : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S)
    (hhR : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R) :
    |conditionalMutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
        (s.biUnion f ∪ (t.biUnion g ∪ u.biUnion h))ᶜ| ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact abs_condMutualInfo_biUnion_union_right_compl_union_edge_circuit_le_add_sum_boundary
      gs hdisj c D hD
  · rw [min_eq_right hSR_le]
    exact abs_condMutualInfo_biUnion_union_right_compl_union_le_min_colRow_log_bdry_of_properBox
      _ hΩ hdisj S R hproperS hproperR hfS hfR hgS hgR hhS hhR

theorem abs_condMutualInfo_biUnion_union_right_compl_union_edge_circuit_le_min_depth_everyLine
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    {u : Finset μ} {h : μ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g ∪ u.biUnion h))
    (S R : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hSf₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S)
    (hRf₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrowh₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcolh₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hSh₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S)
    (hRh₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R) :
    |conditionalMutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
        (s.biUnion f ∪ (t.biUnion g ∪ u.biUnion h))ᶜ| ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact abs_condMutualInfo_biUnion_union_right_compl_union_edge_circuit_le_add_sum_boundary
      gs hdisj c D hD
  · rw [min_eq_right hSR_le]
    exact abs_condMutualInfo_biUnion_union_right_compl_union_le_min_colRow_compl_log_bdry_of_everyLine
      _ hΩ hdisj S R hk₀ hrowf₀ hcolf₀ hSf₀ hRf₀ hm₀ hrowh₀ hcolh₀ hSh₀ hRh₀

theorem abs_condMutualInfo_biUnion_union_right_compl_union_edge_circuit_le_min_depth_properBox_everyLine
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    {u : Finset μ} {h : μ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g ∪ u.biUnion h))
    (S R : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    (hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S)
    (hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrowh₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcolh₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hSh₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S)
    (hRh₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R) :
    |conditionalMutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
        (s.biUnion f ∪ (t.biUnion g ∪ u.biUnion h))ᶜ| ≤
      (min (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ)) (min (S.card : ℝ) (R.card : ℝ)) with hD_le | hSR_le
  · rw [min_eq_left hD_le]
    exact abs_condMutualInfo_biUnion_union_right_compl_union_edge_circuit_le_add_sum_boundary
      gs hdisj c D hD
  · rw [min_eq_right hSR_le]
    exact abs_condMutualInfo_biUnion_union_right_compl_union_le_min_colRow_log_bdry_of_properBox_everyLine
      _ hΩ hdisj S R hproperS hproperR hfS hfR hm₀ hrowh₀ hcolh₀ hSh₀ hRh₀

example :
    |conditionalMutualInformation bellGridState
        (({0} : Finset (Fin 1)).biUnion (fun _ => ({(0, 0)} : Finset (Vertex 2))))
        (({0} : Finset (Fin 1)).biUnion
          (fun _ => ({(0, 1), (1, 0), (1, 1)} : Finset (Vertex 2))))
        ((({0} : Finset (Fin 1)).biUnion (fun _ => ({(0, 0)} : Finset (Vertex 2)))) ∪
          (({0} : Finset (Fin 1)).biUnion
            (fun _ => ({(0, 1), (1, 0), (1, 1)} : Finset (Vertex 2)))))ᶜ| ≤
      (min (({0} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ) *
          Real.log (2 : ℕ)) *
        (∑ _ ∈ ({0} : Finset (Fin 1)), boundary ({(0, 0)} : Finset (Vertex 2)) +
          ∑ _ ∈ ({0} : Finset (Fin 1)),
            boundary ({(0, 1), (1, 0), (1, 1)} : Finset (Vertex 2))) :=
  abs_condMutualInfo_biUnion_compl_union_le_min_colRow_log_bdry_of_properBox_everyLine
    bellGridState bellGridState_norm (by decide) ({0} : Finset (Fin 2)) ({0} : Finset (Fin 2))
    ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide) (l₀ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide)

assert_pure_kernel vonNeumannEntropy_union_edge_circuit_le_add_boundary
assert_pure_kernel vonNeumannEntropy_biUnion_edge_circuit_le_sum_boundary
assert_pure_kernel vonNeumannEntropy_union₃_edge_circuit_le_add_boundary
assert_pure_kernel mutualInfo_compl_right_edge_circuit_le_boundary
assert_pure_kernel abs_condEntropy_compl_right_edge_circuit_le_boundary
assert_pure_kernel neg_conditionalEntropy_edge_circuit_le_boundary
assert_pure_kernel abs_conditionalEntropy_edge_circuit_le_add_boundary
assert_pure_kernel mutualInformation_edge_circuit_le_add_boundary
assert_pure_kernel abs_mutualInformation_edge_circuit_le_add_boundary
assert_pure_kernel abs_condMutualInfo_compl_union_edge_circuit_le_add_boundary
assert_pure_kernel abs_condMutualInfo_edge_circuit_le_boundary
assert_pure_kernel abs_tripartiteInfo_edge_circuit_le_add_boundary
assert_pure_kernel vonNeumannEntropy_edge_circuit_le_min_depth_dichotomy
assert_pure_kernel abs_mutualInfo_union_right_le_min_colRow_compl_log_bdry_of_everyLine
assert_pure_kernel abs_mutualInfo_union_right_edge_circuit_le_add_boundary
assert_pure_kernel mutualInfo_compl_right_edge_circuit_le_two_min_depth_dichotomy
assert_pure_kernel abs_condEntropy_compl_right_edge_circuit_le_min_depth_dichotomy
assert_pure_kernel neg_conditionalEntropy_edge_circuit_le_min_depth_dichotomy
assert_pure_kernel mutualInformation_edge_circuit_le_min_depth_dichotomy
assert_pure_kernel mutualInformation_edge_circuit_le_add_min_depth_dichotomy
assert_pure_kernel condMutualInfo_compl_union_edge_circuit_le_add_min_depth_dichotomy
assert_pure_kernel vonNeumannEntropy_union_edge_circuit_le_min_depth_properBox
assert_pure_kernel abs_conditionalEntropy_edge_circuit_le_min_depth_properBox
assert_pure_kernel abs_mutualInformation_edge_circuit_le_min_depth_properBox
assert_pure_kernel vonNeumannEntropy_union₃_edge_circuit_le_min_depth_properBox
assert_pure_kernel abs_mutualInfo_union_right_edge_circuit_le_min_depth_properBox
assert_pure_kernel abs_condMutualInfo_edge_circuit_le_symm_min_depth_properBox
assert_pure_kernel abs_tripartiteInfo_edge_circuit_le_two_min_depth_properBox
assert_pure_kernel vonNeumannEntropy_union_edge_circuit_le_min_depth_everyLine
assert_pure_kernel abs_conditionalEntropy_edge_circuit_le_min_depth_everyLine
assert_pure_kernel abs_mutualInformation_edge_circuit_le_min_depth_everyLine
assert_pure_kernel vonNeumannEntropy_union₃_edge_circuit_le_min_depth_everyLine
assert_pure_kernel abs_mutualInfo_union_right_edge_circuit_le_min_depth_everyLine
assert_pure_kernel abs_condMutualInfo_edge_circuit_le_symm_min_depth_everyLine
assert_pure_kernel abs_tripartiteInfo_edge_circuit_le_two_min_depth_everyLine
assert_pure_kernel vonNeumannEntropy_biUnion_le_colSupport_mul_log_sum_bdry_of_properColStrip
assert_pure_kernel vonNeumannEntropy_biUnion_le_rowSupport_mul_log_sum_bdry_of_properRowStrip
assert_pure_kernel vonNeumannEntropy_biUnion_le_min_colSupport_rowSupport_log_sum_bdry_of_properBox
assert_pure_kernel vonNeumannEntropy_biUnion_le_colSupport_compl_log_sum_bdry_of_everyRow
assert_pure_kernel vonNeumannEntropy_biUnion_le_rowSupport_compl_log_sum_bdry_of_everyCol
assert_pure_kernel vonNeumannEntropy_biUnion_le_min_colRow_compl_log_sum_bdry_of_everyLine
assert_pure_kernel vonNeumannEntropy_union_biUnion_le_min_colRow_log_bdry_of_properBox
assert_pure_kernel vonNeumannEntropy_union_biUnion_le_min_colRow_compl_log_bdry_of_everyLine
assert_pure_kernel vonNeumannEntropy_union_biUnion_edge_circuit_le_add_sum_boundary
assert_pure_kernel abs_condEntropy_biUnion_right_le_min_colRow_log_bdry_of_properBox
assert_pure_kernel abs_condEntropy_biUnion_right_le_min_colRow_compl_log_bdry_of_everyLine
assert_pure_kernel abs_condEntropy_biUnion_right_edge_circuit_le_add_sum_boundary
assert_pure_kernel abs_mutualInfo_biUnion_right_le_min_colRow_log_bdry_of_properBox
assert_pure_kernel abs_mutualInfo_biUnion_right_le_min_colRow_compl_log_bdry_of_everyLine
assert_pure_kernel abs_mutualInfo_biUnion_right_edge_circuit_le_add_sum_boundary
assert_pure_kernel abs_condMutualInfo_biUnion_cond_le_symm_min_colRow_log_bdry_of_properBox
assert_pure_kernel abs_condMutualInfo_biUnion_cond_le_symm_min_colRow_compl_log_bdry_of_everyLine
assert_pure_kernel abs_condMutualInfo_biUnion_cond_edge_circuit_le_add_sum_boundary
assert_pure_kernel vonNeumannEntropy_biUnion_edge_circuit_le_min_depth_properBox
assert_pure_kernel vonNeumannEntropy_biUnion_edge_circuit_le_min_depth_everyLine
assert_pure_kernel vonNeumannEntropy_union_biUnion_edge_circuit_le_min_depth_properBox
assert_pure_kernel vonNeumannEntropy_union_biUnion_edge_circuit_le_min_depth_everyLine
assert_pure_kernel abs_condEntropy_biUnion_right_edge_circuit_le_min_depth_properBox
assert_pure_kernel abs_condEntropy_biUnion_right_edge_circuit_le_min_depth_everyLine
assert_pure_kernel abs_mutualInfo_biUnion_right_edge_circuit_le_min_depth_properBox
assert_pure_kernel abs_mutualInfo_biUnion_right_edge_circuit_le_min_depth_everyLine
assert_pure_kernel abs_condMutualInfo_biUnion_cond_edge_circuit_le_symm_min_depth_properBox
assert_pure_kernel abs_condMutualInfo_biUnion_cond_edge_circuit_le_symm_min_depth_everyLine
assert_pure_kernel abs_tripartiteInfo_biUnion_right_le_two_min_colRow_log_bdry_of_properBox
assert_pure_kernel abs_tripartiteInfo_biUnion_right_le_two_min_colRow_compl_log_bdry_of_everyLine
assert_pure_kernel abs_tripartiteInfo_biUnion_right_edge_circuit_le_add_sum_boundary
assert_pure_kernel abs_tripartiteInfo_biUnion_right_edge_circuit_le_two_min_depth_properBox
assert_pure_kernel abs_tripartiteInfo_biUnion_right_edge_circuit_le_two_min_depth_everyLine
assert_pure_kernel vonNeumannEntropy_biUnion_union_biUnion_le_min_colRow_log_bdry_of_properBox
assert_pure_kernel vonNeumannEntropy_biUnion_union_biUnion_le_min_colRow_compl_log_bdry_of_everyLine
assert_pure_kernel vonNeumannEntropy_biUnion_union_biUnion_edge_circuit_le_add_sum_boundary
assert_pure_kernel vonNeumannEntropy_biUnion_union_biUnion_edge_circuit_le_min_depth_properBox
assert_pure_kernel vonNeumannEntropy_biUnion_union_biUnion_edge_circuit_le_min_depth_everyLine
assert_pure_kernel abs_condEntropy_biUnion_biUnion_le_min_colRow_log_bdry_of_properBox
assert_pure_kernel abs_condEntropy_biUnion_biUnion_le_min_colRow_compl_log_bdry_of_everyLine
assert_pure_kernel abs_condEntropy_biUnion_biUnion_edge_circuit_le_add_sum_boundary
assert_pure_kernel abs_condEntropy_biUnion_biUnion_edge_circuit_le_min_depth_properBox
assert_pure_kernel abs_condEntropy_biUnion_biUnion_edge_circuit_le_min_depth_everyLine
assert_pure_kernel abs_mutualInfo_biUnion_biUnion_le_min_colRow_log_bdry_of_properBox
assert_pure_kernel abs_mutualInfo_biUnion_biUnion_le_min_colRow_compl_log_bdry_of_everyLine
assert_pure_kernel abs_mutualInfo_biUnion_biUnion_le_min_colRow_log_bdry_of_properBox_everyLine
assert_pure_kernel abs_mutualInfo_biUnion_biUnion_edge_circuit_le_add_sum_boundary
assert_pure_kernel abs_mutualInfo_biUnion_biUnion_edge_circuit_le_min_depth_properBox
assert_pure_kernel abs_mutualInfo_biUnion_biUnion_edge_circuit_le_min_depth_everyLine
assert_pure_kernel abs_condMutualInfo_biUnion₃_le_symm_min_colRow_log_bdry_of_properBox
assert_pure_kernel abs_condMutualInfo_biUnion₃_le_symm_min_colRow_compl_log_bdry_of_everyLine
assert_pure_kernel abs_condMutualInfo_biUnion₃_edge_circuit_le_add_sum_boundary
assert_pure_kernel abs_condMutualInfo_biUnion₃_edge_circuit_le_symm_min_depth_properBox
assert_pure_kernel abs_condMutualInfo_biUnion₃_edge_circuit_le_symm_min_depth_everyLine
assert_pure_kernel abs_tripartiteInfo_biUnion₃_le_two_min_colRow_log_bdry_of_properBox
assert_pure_kernel abs_tripartiteInfo_biUnion₃_le_two_min_colRow_compl_log_bdry_of_everyLine
assert_pure_kernel abs_tripartiteInfo_biUnion₃_edge_circuit_le_add_sum_boundary
assert_pure_kernel abs_tripartiteInfo_biUnion₃_edge_circuit_le_two_min_depth_properBox
assert_pure_kernel abs_tripartiteInfo_biUnion₃_edge_circuit_le_two_min_depth_everyLine
assert_pure_kernel vonNeumannEntropy_biUnion₃_union_le_min_colRow_log_bdry_of_properBox
assert_pure_kernel vonNeumannEntropy_biUnion₃_union_le_min_colRow_compl_log_bdry_of_everyLine
assert_pure_kernel vonNeumannEntropy_biUnion₃_union_edge_circuit_le_add_sum_boundary
assert_pure_kernel vonNeumannEntropy_biUnion₃_union_edge_circuit_le_min_depth_properBox
assert_pure_kernel vonNeumannEntropy_biUnion₃_union_edge_circuit_le_min_depth_everyLine
assert_pure_kernel abs_mutualInfo_biUnion_union_right_le_min_colRow_log_bdry_of_properBox
assert_pure_kernel abs_mutualInfo_biUnion_union_right_le_min_colRow_compl_log_bdry_of_everyLine
assert_pure_kernel abs_mutualInfo_biUnion_union_right_le_min_colRow_log_bdry_of_properBox_everyLine
assert_pure_kernel abs_mutualInfo_biUnion_union_right_edge_circuit_le_add_sum_boundary
assert_pure_kernel abs_mutualInfo_biUnion_union_right_edge_circuit_le_min_depth_properBox
assert_pure_kernel abs_mutualInfo_biUnion_union_right_edge_circuit_le_min_depth_everyLine
assert_pure_kernel abs_tripartiteInfo_biUnion₃_le_two_min_colRow_log_bdry_of_properBox_everyLine
assert_pure_kernel abs_tripartiteInfo_biUnion₃_edge_circuit_le_two_min_depth_properBox_everyLine
assert_pure_kernel mutualInfo_biUnion_compl_right_le_two_min_colRow_log_sum_bdry_of_properBox
assert_pure_kernel mutualInfo_biUnion_compl_right_le_two_min_colRow_compl_log_sum_bdry_of_everyLine
assert_pure_kernel mutualInfo_biUnion_compl_right_edge_circuit_le_sum_boundary
assert_pure_kernel mutualInfo_biUnion_compl_right_edge_circuit_le_two_min_depth_properBox
assert_pure_kernel mutualInfo_biUnion_compl_right_edge_circuit_le_two_min_depth_everyLine
assert_pure_kernel abs_condEntropy_biUnion_compl_right_le_min_colRow_log_sum_bdry_of_properBox
assert_pure_kernel abs_condEntropy_biUnion_compl_right_le_min_colRow_compl_log_sum_bdry_of_everyLine
assert_pure_kernel abs_condEntropy_biUnion_compl_right_edge_circuit_le_sum_boundary
assert_pure_kernel abs_condEntropy_biUnion_compl_right_edge_circuit_le_min_depth_properBox
assert_pure_kernel abs_condEntropy_biUnion_compl_right_edge_circuit_le_min_depth_everyLine
assert_pure_kernel abs_condMutualInfo_biUnion_compl_union_le_min_colRow_log_bdry_of_properBox
assert_pure_kernel abs_condMutualInfo_biUnion_compl_union_le_min_colRow_compl_log_bdry_of_everyLine
assert_pure_kernel abs_condMutualInfo_biUnion_compl_union_edge_circuit_le_add_sum_boundary
assert_pure_kernel abs_condMutualInfo_biUnion_compl_union_edge_circuit_le_min_depth_properBox
assert_pure_kernel abs_condMutualInfo_biUnion_compl_union_edge_circuit_le_min_depth_everyLine
assert_pure_kernel abs_mutualInfo_biUnion_biUnion_edge_circuit_le_min_depth_properBox_everyLine
assert_pure_kernel abs_mutualInfo_biUnion_union_right_edge_circuit_le_min_depth_properBox_everyLine
assert_pure_kernel abs_condMutualInfo_biUnion_compl_union_le_min_colRow_log_bdry_of_properBox_everyLine
assert_pure_kernel abs_condMutualInfo_biUnion_compl_union_edge_circuit_le_min_depth_properBox_everyLine
assert_pure_kernel mutualInfo_biUnion_union_biUnion_compl_right_le_two_min_colRow_log_bdry_of_properBox
assert_pure_kernel mutualInfo_biUnion_union_biUnion_compl_right_le_two_min_colRow_compl_log_bdry_of_everyLine
assert_pure_kernel mutualInfo_biUnion_union_biUnion_compl_right_edge_circuit_le_add_sum_boundary
assert_pure_kernel mutualInfo_biUnion_union_biUnion_compl_right_edge_circuit_le_two_min_depth_properBox
assert_pure_kernel mutualInfo_biUnion_union_biUnion_compl_right_edge_circuit_le_two_min_depth_everyLine
assert_pure_kernel abs_condEntropy_biUnion_union_biUnion_compl_right_le_min_colRow_log_bdry_of_properBox
assert_pure_kernel abs_condEntropy_biUnion_union_biUnion_compl_right_le_min_colRow_compl_log_bdry_of_everyLine
assert_pure_kernel abs_condEntropy_biUnion_union_biUnion_compl_right_edge_circuit_le_add_sum_boundary
assert_pure_kernel abs_condEntropy_biUnion_union_biUnion_compl_right_edge_circuit_le_min_depth_properBox
assert_pure_kernel abs_condEntropy_biUnion_union_biUnion_compl_right_edge_circuit_le_min_depth_everyLine
assert_pure_kernel mutualInfo_biUnion₃_union_compl_right_le_two_min_colRow_log_bdry_of_properBox
assert_pure_kernel mutualInfo_biUnion₃_union_compl_right_le_two_min_colRow_compl_log_bdry_of_everyLine
assert_pure_kernel mutualInfo_biUnion₃_union_compl_right_edge_circuit_le_add_sum_boundary
assert_pure_kernel mutualInfo_biUnion₃_union_compl_right_edge_circuit_le_two_min_depth_properBox
assert_pure_kernel mutualInfo_biUnion₃_union_compl_right_edge_circuit_le_two_min_depth_everyLine
assert_pure_kernel abs_condEntropy_biUnion₃_union_compl_right_le_min_colRow_log_bdry_of_properBox
assert_pure_kernel abs_condEntropy_biUnion₃_union_compl_right_le_min_colRow_compl_log_bdry_of_everyLine
assert_pure_kernel abs_condEntropy_biUnion₃_union_compl_right_edge_circuit_le_add_sum_boundary
assert_pure_kernel abs_condEntropy_biUnion₃_union_compl_right_edge_circuit_le_min_depth_properBox
assert_pure_kernel abs_condEntropy_biUnion₃_union_compl_right_edge_circuit_le_min_depth_everyLine
assert_pure_kernel abs_condMutualInfo_biUnion_union_right_compl_union_le_min_colRow_log_bdry_of_properBox
assert_pure_kernel abs_condMutualInfo_biUnion_union_right_compl_union_le_min_colRow_compl_log_bdry_of_everyLine
assert_pure_kernel abs_condMutualInfo_biUnion_union_right_compl_union_le_min_colRow_log_bdry_of_properBox_everyLine
assert_pure_kernel abs_condMutualInfo_biUnion_union_right_compl_union_edge_circuit_le_add_sum_boundary
assert_pure_kernel abs_condMutualInfo_biUnion_union_right_compl_union_edge_circuit_le_min_depth_properBox
assert_pure_kernel abs_condMutualInfo_biUnion_union_right_compl_union_edge_circuit_le_min_depth_everyLine
assert_pure_kernel abs_condMutualInfo_biUnion_union_right_compl_union_edge_circuit_le_min_depth_properBox_everyLine
end PhysProof.GridAreaLaw
