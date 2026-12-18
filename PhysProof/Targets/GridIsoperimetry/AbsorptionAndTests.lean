import PhysProof.Targets.GridIsoperimetry.PerturbationStability

/-! Absorption And Tests — Continuation of the perturbation arm (`Core` -> `PerturbationStability` -> `AbsorptionAndTests`). -/

noncomputable section
namespace PhysProof.GridAreaLaw
open GridQuantumState

variable {L : ℕ}

theorem abs_vonNeumannEntropy_sub_le_of_sum_singleton_le
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' : Finset (Vertex L)) (EA : ℝ)
    (hA : ∑ x ∈ symmDiff A A', vonNeumannEntropy Ω {x} ≤ EA) :
    |vonNeumannEntropy Ω A - vonNeumannEntropy Ω A'| ≤ EA :=
  (abs_vonNeumannEntropy_sub_le_sum_singleton Ω hΩ A A').trans hA

theorem abs_vonNeumannEntropy_sub_le_of_card_le
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' : Finset (Vertex L)) (CA : ℝ)
    (hA : ((symmDiff A A').card : ℝ) ≤ CA) :
    |vonNeumannEntropy Ω A - vonNeumannEntropy Ω A'| ≤ CA * Real.log q :=
  (abs_vonNeumannEntropy_sub_le_card_symmDiff Ω hΩ A A').trans
    (mul_le_mul_of_nonneg_right hA (Real.log_natCast_nonneg q))

theorem sum_singleton_vonNeumannEntropy_union_le
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A B : Finset (Vertex L)) :
    ∑ x ∈ A ∪ B, vonNeumannEntropy Ω {x} ≤
      (∑ x ∈ A, vonNeumannEntropy Ω {x}) + ∑ x ∈ B, vonNeumannEntropy Ω {x} := by
  classical
  have hsplit := Finset.sum_union_inter (s₁ := A) (s₂ := B)
    (f := fun x => vonNeumannEntropy Ω {x})
  have hnonneg : 0 ≤ ∑ x ∈ A ∩ B, vonNeumannEntropy Ω {x} :=
    Finset.sum_nonneg (fun x _ => vonNeumannEntropy_nonneg Ω hΩ ({x} : Finset (Vertex L)))
  linarith

theorem symmDiff_symmDiff_eq_symmDiff_symmDiff
    {α : Type*} [DecidableEq α] (A A' B B' : Finset α) :
    symmDiff (symmDiff A B) (symmDiff A' B') =
      symmDiff (symmDiff A A') (symmDiff B B') := by
  ext x
  simp only [Finset.mem_symmDiff]
  tauto

theorem symmDiff_symmDiff_subset_union
    {α : Type*} [DecidableEq α] (A A' B B' : Finset α) :
    symmDiff (symmDiff A B) (symmDiff A' B') ⊆
      symmDiff A A' ∪ symmDiff B B' := by
  intro x hx
  simp only [Finset.mem_symmDiff, Finset.mem_union] at hx ⊢
  tauto

theorem card_symmDiff_symmDiff_le
    {α : Type*} [DecidableEq α] (A A' B B' : Finset α) :
    (symmDiff (symmDiff A B) (symmDiff A' B')).card ≤
      (symmDiff A A').card + (symmDiff B B').card :=
  (Finset.card_le_card (symmDiff_symmDiff_subset_union A A' B B')).trans
    (Finset.card_union_le _ _)

theorem card_symmDiff_symmDiff_le_real
    {α : Type*} [DecidableEq α] (A A' B B' : Finset α) :
    ((symmDiff (symmDiff A B) (symmDiff A' B')).card : ℝ) ≤
      ((symmDiff A A').card : ℝ) + ((symmDiff B B').card : ℝ) := by
  exact_mod_cast card_symmDiff_symmDiff_le A A' B B'

theorem sum_singleton_symmDiff_symmDiff_le
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' : Finset (Vertex L)) :
    ∑ x ∈ symmDiff (symmDiff A B) (symmDiff A' B'), vonNeumannEntropy Ω {x} ≤
      (∑ x ∈ symmDiff A A', vonNeumannEntropy Ω {x}) +
        ∑ x ∈ symmDiff B B', vonNeumannEntropy Ω {x} :=
  (sum_singleton_vonNeumannEntropy_le_of_subset Ω hΩ
    (symmDiff_symmDiff_subset_union A A' B B')).trans
    (sum_singleton_vonNeumannEntropy_union_le Ω hΩ (symmDiff A A') (symmDiff B B'))

theorem card_symmDiff_symmDiff_le_add_min_colRow_mul_bdry_of_properBox₂
    (A A' B B' : Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hAS₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → j ∈ S₁)
    (hAR₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hBS₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → j ∈ S₂)
    (hBR₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → i ∈ R₂) :
    ((symmDiff (symmDiff A B) (symmDiff A' B')).card : ℝ) ≤
      min (S₁.card : ℝ) (R₁.card : ℝ) * boundary (symmDiff A A') +
        min (S₂.card : ℝ) (R₂.card : ℝ) * boundary (symmDiff B B') :=
  (card_symmDiff_symmDiff_le_real A A' B B').trans (add_le_add
    (card_le_min_colSupport_rowSupport_mul_boundary_of_properBox
      (symmDiff A A') S₁ R₁ hproperS₁ hproperR₁ hAS₁ hAR₁)
    (card_le_min_colSupport_rowSupport_mul_boundary_of_properBox
      (symmDiff B B') S₂ R₂ hproperS₂ hproperR₂ hBS₂ hBR₂))

theorem symmDiff_sdiff_subset_union
    {α : Type*} [DecidableEq α] (A A' B B' : Finset α) :
    symmDiff (A \ B) (A' \ B') ⊆
      symmDiff A A' ∪ symmDiff B B' := by
  intro x hx
  simp only [Finset.mem_symmDiff, Finset.mem_sdiff, Finset.mem_union] at hx ⊢
  tauto

theorem card_symmDiff_sdiff_le
    {α : Type*} [DecidableEq α] (A A' B B' : Finset α) :
    (symmDiff (A \ B) (A' \ B')).card ≤
      (symmDiff A A').card + (symmDiff B B').card :=
  (Finset.card_le_card (symmDiff_sdiff_subset_union A A' B B')).trans
    (Finset.card_union_le _ _)

theorem card_symmDiff_sdiff_le_real
    {α : Type*} [DecidableEq α] (A A' B B' : Finset α) :
    ((symmDiff (A \ B) (A' \ B')).card : ℝ) ≤
      ((symmDiff A A').card : ℝ) + ((symmDiff B B').card : ℝ) := by
  exact_mod_cast card_symmDiff_sdiff_le A A' B B'

theorem sum_singleton_symmDiff_sdiff_le
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' : Finset (Vertex L)) :
    ∑ x ∈ symmDiff (A \ B) (A' \ B'), vonNeumannEntropy Ω {x} ≤
      (∑ x ∈ symmDiff A A', vonNeumannEntropy Ω {x}) +
        ∑ x ∈ symmDiff B B', vonNeumannEntropy Ω {x} :=
  (sum_singleton_vonNeumannEntropy_le_of_subset Ω hΩ
    (symmDiff_sdiff_subset_union A A' B B')).trans
    (sum_singleton_vonNeumannEntropy_union_le Ω hΩ (symmDiff A A') (symmDiff B B'))

theorem card_symmDiff_sdiff_le_add_min_colRow_mul_bdry_of_properBox₂
    (A A' B B' : Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hAS₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → j ∈ S₁)
    (hAR₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hBS₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → j ∈ S₂)
    (hBR₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → i ∈ R₂) :
    ((symmDiff (A \ B) (A' \ B')).card : ℝ) ≤
      min (S₁.card : ℝ) (R₁.card : ℝ) * boundary (symmDiff A A') +
        min (S₂.card : ℝ) (R₂.card : ℝ) * boundary (symmDiff B B') :=
  (card_symmDiff_sdiff_le_real A A' B B').trans (add_le_add
    (card_le_min_colSupport_rowSupport_mul_boundary_of_properBox
      (symmDiff A A') S₁ R₁ hproperS₁ hproperR₁ hAS₁ hAR₁)
    (card_le_min_colSupport_rowSupport_mul_boundary_of_properBox
      (symmDiff B B') S₂ R₂ hproperS₂ hproperR₂ hBS₂ hBR₂))

theorem abs_vonNeumannEntropy_symmDiff_sub_le_sum_singleton
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' : Finset (Vertex L)) :
    |vonNeumannEntropy Ω (symmDiff A B) - vonNeumannEntropy Ω (symmDiff A' B')| ≤
      (∑ x ∈ symmDiff A A', vonNeumannEntropy Ω {x}) +
        ∑ x ∈ symmDiff B B', vonNeumannEntropy Ω {x} :=
  abs_vonNeumannEntropy_sub_le_of_sum_singleton_le Ω hΩ (symmDiff A B) (symmDiff A' B') _
    (sum_singleton_symmDiff_symmDiff_le Ω hΩ A A' B B')

theorem abs_vonNeumannEntropy_symmDiff_sub_le_card
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' : Finset (Vertex L)) :
    |vonNeumannEntropy Ω (symmDiff A B) - vonNeumannEntropy Ω (symmDiff A' B')| ≤
      (((symmDiff A A').card : ℝ) + (symmDiff B B').card) * Real.log q :=
  abs_vonNeumannEntropy_sub_le_of_card_le Ω hΩ (symmDiff A B) (symmDiff A' B') _
    (card_symmDiff_symmDiff_le_real A A' B B')

set_option linter.style.longLine false in
theorem abs_vonNeumannEntropy_symmDiff_sub_le_add_min_colRow_log_bdry_of_properBox₂
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' : Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hAS₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → j ∈ S₁)
    (hAR₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hBS₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → j ∈ S₂)
    (hBR₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → i ∈ R₂) :
    |vonNeumannEntropy Ω (symmDiff A B) - vonNeumannEntropy Ω (symmDiff A' B')| ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * boundary (symmDiff A A') +
        (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * boundary (symmDiff B B') := by
  have h0 := abs_vonNeumannEntropy_sub_le_of_card_le Ω hΩ (symmDiff A B) (symmDiff A' B') _
    (card_symmDiff_symmDiff_le_add_min_colRow_mul_bdry_of_properBox₂ A A' B B' S₁ R₁ S₂ R₂
      hproperS₁ hproperR₁ hAS₁ hAR₁ hproperS₂ hproperR₂ hBS₂ hBR₂)
  linarith

theorem abs_vonNeumannEntropy_sdiff_sub_le_sum_singleton
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' : Finset (Vertex L)) :
    |vonNeumannEntropy Ω (A \ B) - vonNeumannEntropy Ω (A' \ B')| ≤
      (∑ x ∈ symmDiff A A', vonNeumannEntropy Ω {x}) +
        ∑ x ∈ symmDiff B B', vonNeumannEntropy Ω {x} :=
  abs_vonNeumannEntropy_sub_le_of_sum_singleton_le Ω hΩ (A \ B) (A' \ B') _
    (sum_singleton_symmDiff_sdiff_le Ω hΩ A A' B B')

theorem abs_vonNeumannEntropy_sdiff_sub_le_card
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' : Finset (Vertex L)) :
    |vonNeumannEntropy Ω (A \ B) - vonNeumannEntropy Ω (A' \ B')| ≤
      (((symmDiff A A').card : ℝ) + (symmDiff B B').card) * Real.log q :=
  abs_vonNeumannEntropy_sub_le_of_card_le Ω hΩ (A \ B) (A' \ B') _
    (card_symmDiff_sdiff_le_real A A' B B')

set_option linter.style.longLine false in
theorem abs_vonNeumannEntropy_sdiff_sub_le_add_min_colRow_log_bdry_of_properBox₂
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' : Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hAS₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → j ∈ S₁)
    (hAR₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hBS₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → j ∈ S₂)
    (hBR₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → i ∈ R₂) :
    |vonNeumannEntropy Ω (A \ B) - vonNeumannEntropy Ω (A' \ B')| ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * boundary (symmDiff A A') +
        (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * boundary (symmDiff B B') := by
  have h0 := abs_vonNeumannEntropy_sub_le_of_card_le Ω hΩ (A \ B) (A' \ B') _
    (card_symmDiff_sdiff_le_add_min_colRow_mul_bdry_of_properBox₂ A A' B B' S₁ R₁ S₂ R₂
      hproperS₁ hproperR₁ hAS₁ hAR₁ hproperS₂ hproperR₂ hBS₂ hBR₂)
  linarith

theorem abs_conditionalEntropy_symmDiff_left_sub_le_sum_singleton
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' : Finset (Vertex L)) :
    |conditionalEntropy Ω (symmDiff A B) C - conditionalEntropy Ω (symmDiff A' B') C'| ≤
      (∑ x ∈ symmDiff A A', vonNeumannEntropy Ω {x}) +
        (∑ x ∈ symmDiff B B', vonNeumannEntropy Ω {x}) +
        2 * ∑ x ∈ symmDiff C C', vonNeumannEntropy Ω {x} :=
  abs_conditionalEntropy_both_sub_le_of_sum_singleton_le Ω hΩ
    (symmDiff A B) (symmDiff A' B') C C' _ _
    (sum_singleton_symmDiff_symmDiff_le Ω hΩ A A' B B') le_rfl

theorem abs_conditionalEntropy_symmDiff_left_sub_le_card
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' : Finset (Vertex L)) :
    |conditionalEntropy Ω (symmDiff A B) C - conditionalEntropy Ω (symmDiff A' B') C'| ≤
      (((symmDiff A A').card : ℝ) + (symmDiff B B').card +
        2 * (symmDiff C C').card) * Real.log q :=
  abs_conditionalEntropy_both_sub_le_of_card_le Ω hΩ
    (symmDiff A B) (symmDiff A' B') C C' _ _
    (card_symmDiff_symmDiff_le_real A A' B B') le_rfl

set_option linter.style.longLine false in
theorem abs_conditionalEntropy_symmDiff_left_sub_le_add_min_colRow_log_bdry_of_properBox₃
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' : Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hAS₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → j ∈ S₁)
    (hAR₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hBS₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → j ∈ S₂)
    (hBR₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hCS₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → j ∈ S₃)
    (hCR₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → i ∈ R₃) :
    |conditionalEntropy Ω (symmDiff A B) C - conditionalEntropy Ω (symmDiff A' B') C'| ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * boundary (symmDiff A A') +
        (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * boundary (symmDiff B B') +
        (2 * min (S₃.card : ℝ) (R₃.card : ℝ) * Real.log q) * boundary (symmDiff C C') := by
  have h0 := abs_conditionalEntropy_both_sub_le_of_card_le Ω hΩ
    (symmDiff A B) (symmDiff A' B') C C' _ _
    (card_symmDiff_symmDiff_le_add_min_colRow_mul_bdry_of_properBox₂ A A' B B' S₁ R₁ S₂ R₂
      hproperS₁ hproperR₁ hAS₁ hAR₁ hproperS₂ hproperR₂ hBS₂ hBR₂)
    (card_le_min_colSupport_rowSupport_mul_boundary_of_properBox
      (symmDiff C C') S₃ R₃ hproperS₃ hproperR₃ hCS₃ hCR₃)
  linarith

theorem abs_conditionalEntropy_sdiff_left_sub_le_sum_singleton
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' : Finset (Vertex L)) :
    |conditionalEntropy Ω (A \ B) C - conditionalEntropy Ω (A' \ B') C'| ≤
      (∑ x ∈ symmDiff A A', vonNeumannEntropy Ω {x}) +
        (∑ x ∈ symmDiff B B', vonNeumannEntropy Ω {x}) +
        2 * ∑ x ∈ symmDiff C C', vonNeumannEntropy Ω {x} :=
  abs_conditionalEntropy_both_sub_le_of_sum_singleton_le Ω hΩ
    (A \ B) (A' \ B') C C' _ _
    (sum_singleton_symmDiff_sdiff_le Ω hΩ A A' B B') le_rfl

theorem abs_conditionalEntropy_sdiff_left_sub_le_card
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' : Finset (Vertex L)) :
    |conditionalEntropy Ω (A \ B) C - conditionalEntropy Ω (A' \ B') C'| ≤
      (((symmDiff A A').card : ℝ) + (symmDiff B B').card +
        2 * (symmDiff C C').card) * Real.log q :=
  abs_conditionalEntropy_both_sub_le_of_card_le Ω hΩ
    (A \ B) (A' \ B') C C' _ _
    (card_symmDiff_sdiff_le_real A A' B B') le_rfl

set_option linter.style.longLine false in
theorem abs_conditionalEntropy_sdiff_left_sub_le_add_min_colRow_log_bdry_of_properBox₃
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' : Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hAS₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → j ∈ S₁)
    (hAR₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hBS₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → j ∈ S₂)
    (hBR₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hCS₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → j ∈ S₃)
    (hCR₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → i ∈ R₃) :
    |conditionalEntropy Ω (A \ B) C - conditionalEntropy Ω (A' \ B') C'| ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * boundary (symmDiff A A') +
        (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * boundary (symmDiff B B') +
        (2 * min (S₃.card : ℝ) (R₃.card : ℝ) * Real.log q) * boundary (symmDiff C C') := by
  have h0 := abs_conditionalEntropy_both_sub_le_of_card_le Ω hΩ
    (A \ B) (A' \ B') C C' _ _
    (card_symmDiff_sdiff_le_add_min_colRow_mul_bdry_of_properBox₂ A A' B B' S₁ R₁ S₂ R₂
      hproperS₁ hproperR₁ hAS₁ hAR₁ hproperS₂ hproperR₂ hBS₂ hBR₂)
    (card_le_min_colSupport_rowSupport_mul_boundary_of_properBox
      (symmDiff C C') S₃ R₃ hproperS₃ hproperR₃ hCS₃ hCR₃)
  linarith

theorem abs_mutualInformation_symmDiff_left_sub_le_sum_singleton
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' : Finset (Vertex L)) :
    |mutualInformation Ω (symmDiff A B) C - mutualInformation Ω (symmDiff A' B') C'| ≤
      2 * ((∑ x ∈ symmDiff A A', vonNeumannEntropy Ω {x}) +
        (∑ x ∈ symmDiff B B', vonNeumannEntropy Ω {x}) +
        ∑ x ∈ symmDiff C C', vonNeumannEntropy Ω {x}) :=
  abs_mutualInformation_both_sub_le_of_sum_singleton_le Ω hΩ
    (symmDiff A B) (symmDiff A' B') C C' _ _
    (sum_singleton_symmDiff_symmDiff_le Ω hΩ A A' B B') le_rfl

theorem abs_mutualInformation_symmDiff_left_sub_le_card
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' : Finset (Vertex L)) :
    |mutualInformation Ω (symmDiff A B) C - mutualInformation Ω (symmDiff A' B') C'| ≤
      2 * (((symmDiff A A').card : ℝ) + (symmDiff B B').card +
        (symmDiff C C').card) * Real.log q :=
  abs_mutualInformation_both_sub_le_of_card_le Ω hΩ
    (symmDiff A B) (symmDiff A' B') C C' _ _
    (card_symmDiff_symmDiff_le_real A A' B B') le_rfl

set_option linter.style.longLine false in
theorem abs_mutualInformation_symmDiff_left_sub_le_add_two_min_colRow_log_bdry_of_properBox₃
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' : Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hAS₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → j ∈ S₁)
    (hAR₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hBS₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → j ∈ S₂)
    (hBR₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hCS₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → j ∈ S₃)
    (hCR₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → i ∈ R₃) :
    |mutualInformation Ω (symmDiff A B) C - mutualInformation Ω (symmDiff A' B') C'| ≤
      (2 * min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * boundary (symmDiff A A') +
        (2 * min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * boundary (symmDiff B B') +
        (2 * min (S₃.card : ℝ) (R₃.card : ℝ) * Real.log q) * boundary (symmDiff C C') := by
  have h0 := abs_mutualInformation_both_sub_le_of_card_le Ω hΩ
    (symmDiff A B) (symmDiff A' B') C C' _ _
    (card_symmDiff_symmDiff_le_add_min_colRow_mul_bdry_of_properBox₂ A A' B B' S₁ R₁ S₂ R₂
      hproperS₁ hproperR₁ hAS₁ hAR₁ hproperS₂ hproperR₂ hBS₂ hBR₂)
    (card_le_min_colSupport_rowSupport_mul_boundary_of_properBox
      (symmDiff C C') S₃ R₃ hproperS₃ hproperR₃ hCS₃ hCR₃)
  linarith

theorem abs_mutualInformation_sdiff_left_sub_le_sum_singleton
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' : Finset (Vertex L)) :
    |mutualInformation Ω (A \ B) C - mutualInformation Ω (A' \ B') C'| ≤
      2 * ((∑ x ∈ symmDiff A A', vonNeumannEntropy Ω {x}) +
        (∑ x ∈ symmDiff B B', vonNeumannEntropy Ω {x}) +
        ∑ x ∈ symmDiff C C', vonNeumannEntropy Ω {x}) :=
  abs_mutualInformation_both_sub_le_of_sum_singleton_le Ω hΩ
    (A \ B) (A' \ B') C C' _ _
    (sum_singleton_symmDiff_sdiff_le Ω hΩ A A' B B') le_rfl

theorem abs_mutualInformation_sdiff_left_sub_le_card
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' : Finset (Vertex L)) :
    |mutualInformation Ω (A \ B) C - mutualInformation Ω (A' \ B') C'| ≤
      2 * (((symmDiff A A').card : ℝ) + (symmDiff B B').card +
        (symmDiff C C').card) * Real.log q :=
  abs_mutualInformation_both_sub_le_of_card_le Ω hΩ
    (A \ B) (A' \ B') C C' _ _
    (card_symmDiff_sdiff_le_real A A' B B') le_rfl

set_option linter.style.longLine false in
theorem abs_mutualInformation_sdiff_left_sub_le_add_two_min_colRow_log_bdry_of_properBox₃
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' : Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hAS₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → j ∈ S₁)
    (hAR₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hBS₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → j ∈ S₂)
    (hBR₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hCS₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → j ∈ S₃)
    (hCR₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → i ∈ R₃) :
    |mutualInformation Ω (A \ B) C - mutualInformation Ω (A' \ B') C'| ≤
      (2 * min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * boundary (symmDiff A A') +
        (2 * min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * boundary (symmDiff B B') +
        (2 * min (S₃.card : ℝ) (R₃.card : ℝ) * Real.log q) * boundary (symmDiff C C') := by
  have h0 := abs_mutualInformation_both_sub_le_of_card_le Ω hΩ
    (A \ B) (A' \ B') C C' _ _
    (card_symmDiff_sdiff_le_add_min_colRow_mul_bdry_of_properBox₂ A A' B B' S₁ R₁ S₂ R₂
      hproperS₁ hproperR₁ hAS₁ hAR₁ hproperS₂ hproperR₂ hBS₂ hBR₂)
    (card_le_min_colSupport_rowSupport_mul_boundary_of_properBox
      (symmDiff C C') S₃ R₃ hproperS₃ hproperR₃ hCS₃ hCR₃)
  linarith

theorem abs_conditionalEntropy_symmDiff_sdiff_sub_le_sum_singleton
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' : Finset (Vertex L)) :
    |conditionalEntropy Ω (symmDiff A B) (A \ B) -
        conditionalEntropy Ω (symmDiff A' B') (A' \ B')| ≤
      3 * ((∑ x ∈ symmDiff A A', vonNeumannEntropy Ω {x}) +
        ∑ x ∈ symmDiff B B', vonNeumannEntropy Ω {x}) := by
  have h0 := abs_conditionalEntropy_both_sub_le_of_sum_singleton_le Ω hΩ
    (symmDiff A B) (symmDiff A' B') (A \ B) (A' \ B') _ _
    (sum_singleton_symmDiff_symmDiff_le Ω hΩ A A' B B')
    (sum_singleton_symmDiff_sdiff_le Ω hΩ A A' B B')
  linarith

theorem abs_conditionalEntropy_symmDiff_sdiff_sub_le_card
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' : Finset (Vertex L)) :
    |conditionalEntropy Ω (symmDiff A B) (A \ B) -
        conditionalEntropy Ω (symmDiff A' B') (A' \ B')| ≤
      3 * (((symmDiff A A').card : ℝ) + (symmDiff B B').card) * Real.log q := by
  have h0 := abs_conditionalEntropy_both_sub_le_of_card_le Ω hΩ
    (symmDiff A B) (symmDiff A' B') (A \ B) (A' \ B') _ _
    (card_symmDiff_symmDiff_le_real A A' B B')
    (card_symmDiff_sdiff_le_real A A' B B')
  linarith

set_option linter.style.longLine false in
theorem abs_conditionalEntropy_symmDiff_sdiff_sub_le_add_three_min_colRow_log_bdry_of_properBox₂
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' : Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hAS₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → j ∈ S₁)
    (hAR₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hBS₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → j ∈ S₂)
    (hBR₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → i ∈ R₂) :
    |conditionalEntropy Ω (symmDiff A B) (A \ B) -
        conditionalEntropy Ω (symmDiff A' B') (A' \ B')| ≤
      (3 * min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * boundary (symmDiff A A') +
        (3 * min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * boundary (symmDiff B B') := by
  have h0 := abs_conditionalEntropy_both_sub_le_of_card_le Ω hΩ
    (symmDiff A B) (symmDiff A' B') (A \ B) (A' \ B') _ _
    (card_symmDiff_symmDiff_le_add_min_colRow_mul_bdry_of_properBox₂ A A' B B' S₁ R₁ S₂ R₂
      hproperS₁ hproperR₁ hAS₁ hAR₁ hproperS₂ hproperR₂ hBS₂ hBR₂)
    (card_symmDiff_sdiff_le_add_min_colRow_mul_bdry_of_properBox₂ A A' B B' S₁ R₁ S₂ R₂
      hproperS₁ hproperR₁ hAS₁ hAR₁ hproperS₂ hproperR₂ hBS₂ hBR₂)
  linarith

theorem abs_mutualInformation_symmDiff_sdiff_sub_le_sum_singleton
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' : Finset (Vertex L)) :
    |mutualInformation Ω (symmDiff A B) (A \ B) -
        mutualInformation Ω (symmDiff A' B') (A' \ B')| ≤
      4 * ((∑ x ∈ symmDiff A A', vonNeumannEntropy Ω {x}) +
        ∑ x ∈ symmDiff B B', vonNeumannEntropy Ω {x}) := by
  have h0 := abs_mutualInformation_both_sub_le_of_sum_singleton_le Ω hΩ
    (symmDiff A B) (symmDiff A' B') (A \ B) (A' \ B') _ _
    (sum_singleton_symmDiff_symmDiff_le Ω hΩ A A' B B')
    (sum_singleton_symmDiff_sdiff_le Ω hΩ A A' B B')
  linarith

theorem abs_mutualInformation_symmDiff_sdiff_sub_le_card
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' : Finset (Vertex L)) :
    |mutualInformation Ω (symmDiff A B) (A \ B) -
        mutualInformation Ω (symmDiff A' B') (A' \ B')| ≤
      4 * (((symmDiff A A').card : ℝ) + (symmDiff B B').card) * Real.log q := by
  have h0 := abs_mutualInformation_both_sub_le_of_card_le Ω hΩ
    (symmDiff A B) (symmDiff A' B') (A \ B) (A' \ B') _ _
    (card_symmDiff_symmDiff_le_real A A' B B')
    (card_symmDiff_sdiff_le_real A A' B B')
  linarith

set_option linter.style.longLine false in
theorem abs_mutualInformation_symmDiff_sdiff_sub_le_add_four_min_colRow_log_bdry_of_properBox₂
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' : Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hAS₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → j ∈ S₁)
    (hAR₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hBS₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → j ∈ S₂)
    (hBR₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → i ∈ R₂) :
    |mutualInformation Ω (symmDiff A B) (A \ B) -
        mutualInformation Ω (symmDiff A' B') (A' \ B')| ≤
      (4 * min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * boundary (symmDiff A A') +
        (4 * min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * boundary (symmDiff B B') := by
  have h0 := abs_mutualInformation_both_sub_le_of_card_le Ω hΩ
    (symmDiff A B) (symmDiff A' B') (A \ B) (A' \ B') _ _
    (card_symmDiff_symmDiff_le_add_min_colRow_mul_bdry_of_properBox₂ A A' B B' S₁ R₁ S₂ R₂
      hproperS₁ hproperR₁ hAS₁ hAR₁ hproperS₂ hproperR₂ hBS₂ hBR₂)
    (card_symmDiff_sdiff_le_add_min_colRow_mul_bdry_of_properBox₂ A A' B B' S₁ R₁ S₂ R₂
      hproperS₁ hproperR₁ hAS₁ hAR₁ hproperS₂ hproperR₂ hBS₂ hBR₂)
  linarith

theorem symmDiff_inter_subset_union
    {α : Type*} [DecidableEq α] (A A' B B' : Finset α) :
    symmDiff (A ∩ B) (A' ∩ B') ⊆
      symmDiff A A' ∪ symmDiff B B' := by
  intro x hx
  simp only [Finset.mem_symmDiff, Finset.mem_inter, Finset.mem_union] at hx ⊢
  tauto

theorem card_symmDiff_inter_le
    {α : Type*} [DecidableEq α] (A A' B B' : Finset α) :
    (symmDiff (A ∩ B) (A' ∩ B')).card ≤
      (symmDiff A A').card + (symmDiff B B').card :=
  (Finset.card_le_card (symmDiff_inter_subset_union A A' B B')).trans
    (Finset.card_union_le _ _)

theorem card_symmDiff_inter_le_real
    {α : Type*} [DecidableEq α] (A A' B B' : Finset α) :
    ((symmDiff (A ∩ B) (A' ∩ B')).card : ℝ) ≤
      ((symmDiff A A').card : ℝ) + ((symmDiff B B').card : ℝ) := by
  exact_mod_cast card_symmDiff_inter_le A A' B B'

theorem sum_singleton_symmDiff_inter_le
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' : Finset (Vertex L)) :
    ∑ x ∈ symmDiff (A ∩ B) (A' ∩ B'), vonNeumannEntropy Ω {x} ≤
      (∑ x ∈ symmDiff A A', vonNeumannEntropy Ω {x}) +
        ∑ x ∈ symmDiff B B', vonNeumannEntropy Ω {x} :=
  (sum_singleton_vonNeumannEntropy_le_of_subset Ω hΩ
    (symmDiff_inter_subset_union A A' B B')).trans
    (sum_singleton_vonNeumannEntropy_union_le Ω hΩ (symmDiff A A') (symmDiff B B'))

theorem card_symmDiff_inter_le_add_min_colRow_mul_bdry_of_properBox₂
    (A A' B B' : Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hAS₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → j ∈ S₁)
    (hAR₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hBS₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → j ∈ S₂)
    (hBR₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → i ∈ R₂) :
    ((symmDiff (A ∩ B) (A' ∩ B')).card : ℝ) ≤
      min (S₁.card : ℝ) (R₁.card : ℝ) * boundary (symmDiff A A') +
        min (S₂.card : ℝ) (R₂.card : ℝ) * boundary (symmDiff B B') :=
  (card_symmDiff_inter_le_real A A' B B').trans (add_le_add
    (card_le_min_colSupport_rowSupport_mul_boundary_of_properBox
      (symmDiff A A') S₁ R₁ hproperS₁ hproperR₁ hAS₁ hAR₁)
    (card_le_min_colSupport_rowSupport_mul_boundary_of_properBox
      (symmDiff B B') S₂ R₂ hproperS₂ hproperR₂ hBS₂ hBR₂))

theorem symmDiff_union_subset_union
    {α : Type*} [DecidableEq α] (A A' B B' : Finset α) :
    symmDiff (A ∪ B) (A' ∪ B') ⊆
      symmDiff A A' ∪ symmDiff B B' := by
  intro x hx
  simp only [Finset.mem_symmDiff, Finset.mem_union] at hx ⊢
  tauto

theorem card_symmDiff_union_le
    {α : Type*} [DecidableEq α] (A A' B B' : Finset α) :
    (symmDiff (A ∪ B) (A' ∪ B')).card ≤
      (symmDiff A A').card + (symmDiff B B').card :=
  (Finset.card_le_card (symmDiff_union_subset_union A A' B B')).trans
    (Finset.card_union_le _ _)

theorem card_symmDiff_union_le_real
    {α : Type*} [DecidableEq α] (A A' B B' : Finset α) :
    ((symmDiff (A ∪ B) (A' ∪ B')).card : ℝ) ≤
      ((symmDiff A A').card : ℝ) + ((symmDiff B B').card : ℝ) := by
  exact_mod_cast card_symmDiff_union_le A A' B B'

theorem sum_singleton_symmDiff_union_le
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' : Finset (Vertex L)) :
    ∑ x ∈ symmDiff (A ∪ B) (A' ∪ B'), vonNeumannEntropy Ω {x} ≤
      (∑ x ∈ symmDiff A A', vonNeumannEntropy Ω {x}) +
        ∑ x ∈ symmDiff B B', vonNeumannEntropy Ω {x} :=
  (sum_singleton_vonNeumannEntropy_le_of_subset Ω hΩ
    (symmDiff_union_subset_union A A' B B')).trans
    (sum_singleton_vonNeumannEntropy_union_le Ω hΩ (symmDiff A A') (symmDiff B B'))

theorem card_symmDiff_union_le_add_min_colRow_mul_bdry_of_properBox₂
    (A A' B B' : Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hAS₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → j ∈ S₁)
    (hAR₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hBS₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → j ∈ S₂)
    (hBR₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → i ∈ R₂) :
    ((symmDiff (A ∪ B) (A' ∪ B')).card : ℝ) ≤
      min (S₁.card : ℝ) (R₁.card : ℝ) * boundary (symmDiff A A') +
        min (S₂.card : ℝ) (R₂.card : ℝ) * boundary (symmDiff B B') :=
  (card_symmDiff_union_le_real A A' B B').trans (add_le_add
    (card_le_min_colSupport_rowSupport_mul_boundary_of_properBox
      (symmDiff A A') S₁ R₁ hproperS₁ hproperR₁ hAS₁ hAR₁)
    (card_le_min_colSupport_rowSupport_mul_boundary_of_properBox
      (symmDiff B B') S₂ R₂ hproperS₂ hproperR₂ hBS₂ hBR₂))

theorem abs_vonNeumannEntropy_inter_sub_le_sum_singleton
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' : Finset (Vertex L)) :
    |vonNeumannEntropy Ω (A ∩ B) - vonNeumannEntropy Ω (A' ∩ B')| ≤
      (∑ x ∈ symmDiff A A', vonNeumannEntropy Ω {x}) +
        ∑ x ∈ symmDiff B B', vonNeumannEntropy Ω {x} :=
  abs_vonNeumannEntropy_sub_le_of_sum_singleton_le Ω hΩ (A ∩ B) (A' ∩ B') _
    (sum_singleton_symmDiff_inter_le Ω hΩ A A' B B')

theorem abs_vonNeumannEntropy_inter_sub_le_card
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' : Finset (Vertex L)) :
    |vonNeumannEntropy Ω (A ∩ B) - vonNeumannEntropy Ω (A' ∩ B')| ≤
      (((symmDiff A A').card : ℝ) + (symmDiff B B').card) * Real.log q :=
  abs_vonNeumannEntropy_sub_le_of_card_le Ω hΩ (A ∩ B) (A' ∩ B') _
    (card_symmDiff_inter_le_real A A' B B')

set_option linter.style.longLine false in
theorem abs_vonNeumannEntropy_inter_sub_le_add_min_colRow_log_bdry_of_properBox₂
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' : Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hAS₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → j ∈ S₁)
    (hAR₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hBS₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → j ∈ S₂)
    (hBR₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → i ∈ R₂) :
    |vonNeumannEntropy Ω (A ∩ B) - vonNeumannEntropy Ω (A' ∩ B')| ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * boundary (symmDiff A A') +
        (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * boundary (symmDiff B B') := by
  have h0 := abs_vonNeumannEntropy_sub_le_of_card_le Ω hΩ (A ∩ B) (A' ∩ B') _
    (card_symmDiff_inter_le_add_min_colRow_mul_bdry_of_properBox₂ A A' B B' S₁ R₁ S₂ R₂
      hproperS₁ hproperR₁ hAS₁ hAR₁ hproperS₂ hproperR₂ hBS₂ hBR₂)
  linarith

theorem abs_vonNeumannEntropy_union_sub_le_sum_singleton
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' : Finset (Vertex L)) :
    |vonNeumannEntropy Ω (A ∪ B) - vonNeumannEntropy Ω (A' ∪ B')| ≤
      (∑ x ∈ symmDiff A A', vonNeumannEntropy Ω {x}) +
        ∑ x ∈ symmDiff B B', vonNeumannEntropy Ω {x} :=
  abs_vonNeumannEntropy_sub_le_of_sum_singleton_le Ω hΩ (A ∪ B) (A' ∪ B') _
    (sum_singleton_symmDiff_union_le Ω hΩ A A' B B')

theorem abs_vonNeumannEntropy_union_sub_le_card
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' : Finset (Vertex L)) :
    |vonNeumannEntropy Ω (A ∪ B) - vonNeumannEntropy Ω (A' ∪ B')| ≤
      (((symmDiff A A').card : ℝ) + (symmDiff B B').card) * Real.log q :=
  abs_vonNeumannEntropy_sub_le_of_card_le Ω hΩ (A ∪ B) (A' ∪ B') _
    (card_symmDiff_union_le_real A A' B B')

set_option linter.style.longLine false in
theorem abs_vonNeumannEntropy_union_sub_le_add_min_colRow_log_bdry_of_properBox₂
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' : Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hAS₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → j ∈ S₁)
    (hAR₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hBS₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → j ∈ S₂)
    (hBR₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → i ∈ R₂) :
    |vonNeumannEntropy Ω (A ∪ B) - vonNeumannEntropy Ω (A' ∪ B')| ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * boundary (symmDiff A A') +
        (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * boundary (symmDiff B B') := by
  have h0 := abs_vonNeumannEntropy_sub_le_of_card_le Ω hΩ (A ∪ B) (A' ∪ B') _
    (card_symmDiff_union_le_add_min_colRow_mul_bdry_of_properBox₂ A A' B B' S₁ R₁ S₂ R₂
      hproperS₁ hproperR₁ hAS₁ hAR₁ hproperS₂ hproperR₂ hBS₂ hBR₂)
  linarith

theorem abs_conditionalEntropy_inter_left_sub_le_sum_singleton
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' : Finset (Vertex L)) :
    |conditionalEntropy Ω (A ∩ B) C - conditionalEntropy Ω (A' ∩ B') C'| ≤
      (∑ x ∈ symmDiff A A', vonNeumannEntropy Ω {x}) +
        (∑ x ∈ symmDiff B B', vonNeumannEntropy Ω {x}) +
        2 * ∑ x ∈ symmDiff C C', vonNeumannEntropy Ω {x} :=
  abs_conditionalEntropy_both_sub_le_of_sum_singleton_le Ω hΩ
    (A ∩ B) (A' ∩ B') C C' _ _
    (sum_singleton_symmDiff_inter_le Ω hΩ A A' B B') le_rfl

theorem abs_conditionalEntropy_inter_left_sub_le_card
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' : Finset (Vertex L)) :
    |conditionalEntropy Ω (A ∩ B) C - conditionalEntropy Ω (A' ∩ B') C'| ≤
      (((symmDiff A A').card : ℝ) + (symmDiff B B').card +
        2 * (symmDiff C C').card) * Real.log q :=
  abs_conditionalEntropy_both_sub_le_of_card_le Ω hΩ
    (A ∩ B) (A' ∩ B') C C' _ _
    (card_symmDiff_inter_le_real A A' B B') le_rfl

set_option linter.style.longLine false in
theorem abs_conditionalEntropy_inter_left_sub_le_add_min_colRow_log_bdry_of_properBox₃
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' : Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hAS₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → j ∈ S₁)
    (hAR₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hBS₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → j ∈ S₂)
    (hBR₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hCS₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → j ∈ S₃)
    (hCR₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → i ∈ R₃) :
    |conditionalEntropy Ω (A ∩ B) C - conditionalEntropy Ω (A' ∩ B') C'| ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * boundary (symmDiff A A') +
        (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * boundary (symmDiff B B') +
        (2 * min (S₃.card : ℝ) (R₃.card : ℝ) * Real.log q) * boundary (symmDiff C C') := by
  have h0 := abs_conditionalEntropy_both_sub_le_of_card_le Ω hΩ
    (A ∩ B) (A' ∩ B') C C' _ _
    (card_symmDiff_inter_le_add_min_colRow_mul_bdry_of_properBox₂ A A' B B' S₁ R₁ S₂ R₂
      hproperS₁ hproperR₁ hAS₁ hAR₁ hproperS₂ hproperR₂ hBS₂ hBR₂)
    (card_le_min_colSupport_rowSupport_mul_boundary_of_properBox
      (symmDiff C C') S₃ R₃ hproperS₃ hproperR₃ hCS₃ hCR₃)
  linarith

theorem abs_conditionalEntropy_union_left_sub_le_sum_singleton
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' : Finset (Vertex L)) :
    |conditionalEntropy Ω (A ∪ B) C - conditionalEntropy Ω (A' ∪ B') C'| ≤
      (∑ x ∈ symmDiff A A', vonNeumannEntropy Ω {x}) +
        (∑ x ∈ symmDiff B B', vonNeumannEntropy Ω {x}) +
        2 * ∑ x ∈ symmDiff C C', vonNeumannEntropy Ω {x} :=
  abs_conditionalEntropy_both_sub_le_of_sum_singleton_le Ω hΩ
    (A ∪ B) (A' ∪ B') C C' _ _
    (sum_singleton_symmDiff_union_le Ω hΩ A A' B B') le_rfl

theorem abs_conditionalEntropy_union_left_sub_le_card
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' : Finset (Vertex L)) :
    |conditionalEntropy Ω (A ∪ B) C - conditionalEntropy Ω (A' ∪ B') C'| ≤
      (((symmDiff A A').card : ℝ) + (symmDiff B B').card +
        2 * (symmDiff C C').card) * Real.log q :=
  abs_conditionalEntropy_both_sub_le_of_card_le Ω hΩ
    (A ∪ B) (A' ∪ B') C C' _ _
    (card_symmDiff_union_le_real A A' B B') le_rfl

set_option linter.style.longLine false in
theorem abs_conditionalEntropy_union_left_sub_le_add_min_colRow_log_bdry_of_properBox₃
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' : Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hAS₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → j ∈ S₁)
    (hAR₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hBS₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → j ∈ S₂)
    (hBR₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hCS₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → j ∈ S₃)
    (hCR₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → i ∈ R₃) :
    |conditionalEntropy Ω (A ∪ B) C - conditionalEntropy Ω (A' ∪ B') C'| ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * boundary (symmDiff A A') +
        (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * boundary (symmDiff B B') +
        (2 * min (S₃.card : ℝ) (R₃.card : ℝ) * Real.log q) * boundary (symmDiff C C') := by
  have h0 := abs_conditionalEntropy_both_sub_le_of_card_le Ω hΩ
    (A ∪ B) (A' ∪ B') C C' _ _
    (card_symmDiff_union_le_add_min_colRow_mul_bdry_of_properBox₂ A A' B B' S₁ R₁ S₂ R₂
      hproperS₁ hproperR₁ hAS₁ hAR₁ hproperS₂ hproperR₂ hBS₂ hBR₂)
    (card_le_min_colSupport_rowSupport_mul_boundary_of_properBox
      (symmDiff C C') S₃ R₃ hproperS₃ hproperR₃ hCS₃ hCR₃)
  linarith

theorem abs_mutualInformation_inter_left_sub_le_sum_singleton
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' : Finset (Vertex L)) :
    |mutualInformation Ω (A ∩ B) C - mutualInformation Ω (A' ∩ B') C'| ≤
      2 * ((∑ x ∈ symmDiff A A', vonNeumannEntropy Ω {x}) +
        (∑ x ∈ symmDiff B B', vonNeumannEntropy Ω {x}) +
        ∑ x ∈ symmDiff C C', vonNeumannEntropy Ω {x}) :=
  abs_mutualInformation_both_sub_le_of_sum_singleton_le Ω hΩ
    (A ∩ B) (A' ∩ B') C C' _ _
    (sum_singleton_symmDiff_inter_le Ω hΩ A A' B B') le_rfl

theorem abs_mutualInformation_inter_left_sub_le_card
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' : Finset (Vertex L)) :
    |mutualInformation Ω (A ∩ B) C - mutualInformation Ω (A' ∩ B') C'| ≤
      2 * (((symmDiff A A').card : ℝ) + (symmDiff B B').card +
        (symmDiff C C').card) * Real.log q :=
  abs_mutualInformation_both_sub_le_of_card_le Ω hΩ
    (A ∩ B) (A' ∩ B') C C' _ _
    (card_symmDiff_inter_le_real A A' B B') le_rfl

set_option linter.style.longLine false in
theorem abs_mutualInformation_inter_left_sub_le_add_two_min_colRow_log_bdry_of_properBox₃
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' : Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hAS₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → j ∈ S₁)
    (hAR₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hBS₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → j ∈ S₂)
    (hBR₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hCS₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → j ∈ S₃)
    (hCR₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → i ∈ R₃) :
    |mutualInformation Ω (A ∩ B) C - mutualInformation Ω (A' ∩ B') C'| ≤
      (2 * min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * boundary (symmDiff A A') +
        (2 * min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * boundary (symmDiff B B') +
        (2 * min (S₃.card : ℝ) (R₃.card : ℝ) * Real.log q) * boundary (symmDiff C C') := by
  have h0 := abs_mutualInformation_both_sub_le_of_card_le Ω hΩ
    (A ∩ B) (A' ∩ B') C C' _ _
    (card_symmDiff_inter_le_add_min_colRow_mul_bdry_of_properBox₂ A A' B B' S₁ R₁ S₂ R₂
      hproperS₁ hproperR₁ hAS₁ hAR₁ hproperS₂ hproperR₂ hBS₂ hBR₂)
    (card_le_min_colSupport_rowSupport_mul_boundary_of_properBox
      (symmDiff C C') S₃ R₃ hproperS₃ hproperR₃ hCS₃ hCR₃)
  linarith

theorem abs_mutualInformation_union_left_sub_le_sum_singleton
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' : Finset (Vertex L)) :
    |mutualInformation Ω (A ∪ B) C - mutualInformation Ω (A' ∪ B') C'| ≤
      2 * ((∑ x ∈ symmDiff A A', vonNeumannEntropy Ω {x}) +
        (∑ x ∈ symmDiff B B', vonNeumannEntropy Ω {x}) +
        ∑ x ∈ symmDiff C C', vonNeumannEntropy Ω {x}) :=
  abs_mutualInformation_both_sub_le_of_sum_singleton_le Ω hΩ
    (A ∪ B) (A' ∪ B') C C' _ _
    (sum_singleton_symmDiff_union_le Ω hΩ A A' B B') le_rfl

theorem abs_mutualInformation_union_left_sub_le_card
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' : Finset (Vertex L)) :
    |mutualInformation Ω (A ∪ B) C - mutualInformation Ω (A' ∪ B') C'| ≤
      2 * (((symmDiff A A').card : ℝ) + (symmDiff B B').card +
        (symmDiff C C').card) * Real.log q :=
  abs_mutualInformation_both_sub_le_of_card_le Ω hΩ
    (A ∪ B) (A' ∪ B') C C' _ _
    (card_symmDiff_union_le_real A A' B B') le_rfl

set_option linter.style.longLine false in
theorem abs_mutualInformation_union_left_sub_le_add_two_min_colRow_log_bdry_of_properBox₃
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' : Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hAS₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → j ∈ S₁)
    (hAR₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hBS₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → j ∈ S₂)
    (hBR₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hCS₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → j ∈ S₃)
    (hCR₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → i ∈ R₃) :
    |mutualInformation Ω (A ∪ B) C - mutualInformation Ω (A' ∪ B') C'| ≤
      (2 * min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * boundary (symmDiff A A') +
        (2 * min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * boundary (symmDiff B B') +
        (2 * min (S₃.card : ℝ) (R₃.card : ℝ) * Real.log q) * boundary (symmDiff C C') := by
  have h0 := abs_mutualInformation_both_sub_le_of_card_le Ω hΩ
    (A ∪ B) (A' ∪ B') C C' _ _
    (card_symmDiff_union_le_add_min_colRow_mul_bdry_of_properBox₂ A A' B B' S₁ R₁ S₂ R₂
      hproperS₁ hproperR₁ hAS₁ hAR₁ hproperS₂ hproperR₂ hBS₂ hBR₂)
    (card_le_min_colSupport_rowSupport_mul_boundary_of_properBox
      (symmDiff C C') S₃ R₃ hproperS₃ hproperR₃ hCS₃ hCR₃)
  linarith

theorem abs_conditionalEntropy_union_inter_sub_le_sum_singleton
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' : Finset (Vertex L)) :
    |conditionalEntropy Ω (A ∪ B) (A ∩ B) -
        conditionalEntropy Ω (A' ∪ B') (A' ∩ B')| ≤
      3 * ((∑ x ∈ symmDiff A A', vonNeumannEntropy Ω {x}) +
        ∑ x ∈ symmDiff B B', vonNeumannEntropy Ω {x}) := by
  have h0 := abs_conditionalEntropy_both_sub_le_of_sum_singleton_le Ω hΩ
    (A ∪ B) (A' ∪ B') (A ∩ B) (A' ∩ B') _ _
    (sum_singleton_symmDiff_union_le Ω hΩ A A' B B')
    (sum_singleton_symmDiff_inter_le Ω hΩ A A' B B')
  linarith

theorem abs_conditionalEntropy_union_inter_sub_le_card
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' : Finset (Vertex L)) :
    |conditionalEntropy Ω (A ∪ B) (A ∩ B) -
        conditionalEntropy Ω (A' ∪ B') (A' ∩ B')| ≤
      3 * (((symmDiff A A').card : ℝ) + (symmDiff B B').card) * Real.log q := by
  have h0 := abs_conditionalEntropy_both_sub_le_of_card_le Ω hΩ
    (A ∪ B) (A' ∪ B') (A ∩ B) (A' ∩ B') _ _
    (card_symmDiff_union_le_real A A' B B')
    (card_symmDiff_inter_le_real A A' B B')
  linarith

set_option linter.style.longLine false in
theorem abs_conditionalEntropy_union_inter_sub_le_add_three_min_colRow_log_bdry_of_properBox₂
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' : Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hAS₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → j ∈ S₁)
    (hAR₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hBS₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → j ∈ S₂)
    (hBR₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → i ∈ R₂) :
    |conditionalEntropy Ω (A ∪ B) (A ∩ B) -
        conditionalEntropy Ω (A' ∪ B') (A' ∩ B')| ≤
      (3 * min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * boundary (symmDiff A A') +
        (3 * min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * boundary (symmDiff B B') := by
  have h0 := abs_conditionalEntropy_both_sub_le_of_card_le Ω hΩ
    (A ∪ B) (A' ∪ B') (A ∩ B) (A' ∩ B') _ _
    (card_symmDiff_union_le_add_min_colRow_mul_bdry_of_properBox₂ A A' B B' S₁ R₁ S₂ R₂
      hproperS₁ hproperR₁ hAS₁ hAR₁ hproperS₂ hproperR₂ hBS₂ hBR₂)
    (card_symmDiff_inter_le_add_min_colRow_mul_bdry_of_properBox₂ A A' B B' S₁ R₁ S₂ R₂
      hproperS₁ hproperR₁ hAS₁ hAR₁ hproperS₂ hproperR₂ hBS₂ hBR₂)
  linarith

theorem abs_mutualInformation_inter_union_sub_le_sum_singleton
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' : Finset (Vertex L)) :
    |mutualInformation Ω (A ∩ B) (A ∪ B) -
        mutualInformation Ω (A' ∩ B') (A' ∪ B')| ≤
      4 * ((∑ x ∈ symmDiff A A', vonNeumannEntropy Ω {x}) +
        ∑ x ∈ symmDiff B B', vonNeumannEntropy Ω {x}) := by
  have h0 := abs_mutualInformation_both_sub_le_of_sum_singleton_le Ω hΩ
    (A ∩ B) (A' ∩ B') (A ∪ B) (A' ∪ B') _ _
    (sum_singleton_symmDiff_inter_le Ω hΩ A A' B B')
    (sum_singleton_symmDiff_union_le Ω hΩ A A' B B')
  linarith

theorem abs_mutualInformation_inter_union_sub_le_card
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' : Finset (Vertex L)) :
    |mutualInformation Ω (A ∩ B) (A ∪ B) -
        mutualInformation Ω (A' ∩ B') (A' ∪ B')| ≤
      4 * (((symmDiff A A').card : ℝ) + (symmDiff B B').card) * Real.log q := by
  have h0 := abs_mutualInformation_both_sub_le_of_card_le Ω hΩ
    (A ∩ B) (A' ∩ B') (A ∪ B) (A' ∪ B') _ _
    (card_symmDiff_inter_le_real A A' B B')
    (card_symmDiff_union_le_real A A' B B')
  linarith

set_option linter.style.longLine false in
theorem abs_mutualInformation_inter_union_sub_le_add_four_min_colRow_log_bdry_of_properBox₂
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' : Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hAS₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → j ∈ S₁)
    (hAR₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hBS₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → j ∈ S₂)
    (hBR₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → i ∈ R₂) :
    |mutualInformation Ω (A ∩ B) (A ∪ B) -
        mutualInformation Ω (A' ∩ B') (A' ∪ B')| ≤
      (4 * min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * boundary (symmDiff A A') +
        (4 * min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * boundary (symmDiff B B') := by
  have h0 := abs_mutualInformation_both_sub_le_of_card_le Ω hΩ
    (A ∩ B) (A' ∩ B') (A ∪ B) (A' ∪ B') _ _
    (card_symmDiff_inter_le_add_min_colRow_mul_bdry_of_properBox₂ A A' B B' S₁ R₁ S₂ R₂
      hproperS₁ hproperR₁ hAS₁ hAR₁ hproperS₂ hproperR₂ hBS₂ hBR₂)
    (card_symmDiff_union_le_add_min_colRow_mul_bdry_of_properBox₂ A A' B B' S₁ R₁ S₂ R₂
      hproperS₁ hproperR₁ hAS₁ hAR₁ hproperS₂ hproperR₂ hBS₂ hBR₂)
  linarith

theorem conditionalEntropy_inter_union_eq_zero
    {q : ℕ} (Ω : State L q) (A B : Finset (Vertex L)) :
    conditionalEntropy Ω (A ∩ B) (A ∪ B) = 0 := by
  unfold conditionalEntropy
  have habs : (A ∩ B) ∪ (A ∪ B) = A ∪ B :=
    Finset.union_eq_right.mpr (Finset.inter_subset_left.trans Finset.subset_union_left)
  rw [habs, sub_self]

theorem mutualInformation_inter_union_eq_vonNeumannEntropy_inter
    {q : ℕ} (Ω : State L q) (A B : Finset (Vertex L)) :
    mutualInformation Ω (A ∩ B) (A ∪ B) = vonNeumannEntropy Ω (A ∩ B) := by
  unfold mutualInformation
  have habs : (A ∩ B) ∪ (A ∪ B) = A ∪ B :=
    Finset.union_eq_right.mpr (Finset.inter_subset_left.trans Finset.subset_union_left)
  rw [habs, add_sub_cancel_right]

theorem abs_conditionalEntropy_union_inter_sub_le_two_sum_singleton
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' : Finset (Vertex L)) :
    |conditionalEntropy Ω (A ∪ B) (A ∩ B) -
        conditionalEntropy Ω (A' ∪ B') (A' ∩ B')| ≤
      2 * ((∑ x ∈ symmDiff A A', vonNeumannEntropy Ω {x}) +
        ∑ x ∈ symmDiff B B', vonNeumannEntropy Ω {x}) := by
  have habs : (A ∪ B) ∪ (A ∩ B) = A ∪ B :=
    Finset.union_eq_left.mpr (Finset.inter_subset_left.trans Finset.subset_union_left)
  have habs' : (A' ∪ B') ∪ (A' ∩ B') = A' ∪ B' :=
    Finset.union_eq_left.mpr (Finset.inter_subset_left.trans Finset.subset_union_left)
  have hrew : conditionalEntropy Ω (A ∪ B) (A ∩ B) -
      conditionalEntropy Ω (A' ∪ B') (A' ∩ B') =
      (vonNeumannEntropy Ω (A ∪ B) - vonNeumannEntropy Ω (A' ∪ B')) -
        (vonNeumannEntropy Ω (A ∩ B) - vonNeumannEntropy Ω (A' ∩ B')) := by
    unfold conditionalEntropy
    rw [habs, habs']
    ring
  rw [hrew]
  have htri := abs_sub (vonNeumannEntropy Ω (A ∪ B) - vonNeumannEntropy Ω (A' ∪ B'))
    (vonNeumannEntropy Ω (A ∩ B) - vonNeumannEntropy Ω (A' ∩ B'))
  have hu := abs_vonNeumannEntropy_union_sub_le_sum_singleton Ω hΩ A A' B B'
  have hi := abs_vonNeumannEntropy_inter_sub_le_sum_singleton Ω hΩ A A' B B'
  linarith

theorem abs_mutualInformation_inter_union_sub_le_sum_singleton_sharp
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' : Finset (Vertex L)) :
    |mutualInformation Ω (A ∩ B) (A ∪ B) -
        mutualInformation Ω (A' ∩ B') (A' ∪ B')| ≤
      (∑ x ∈ symmDiff A A', vonNeumannEntropy Ω {x}) +
        ∑ x ∈ symmDiff B B', vonNeumannEntropy Ω {x} := by
  rw [mutualInformation_inter_union_eq_vonNeumannEntropy_inter,
    mutualInformation_inter_union_eq_vonNeumannEntropy_inter]
  exact abs_vonNeumannEntropy_inter_sub_le_sum_singleton Ω hΩ A A' B B'

theorem abs_conditionalEntropy_union_inter_sub_le_two_card
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' : Finset (Vertex L)) :
    |conditionalEntropy Ω (A ∪ B) (A ∩ B) -
        conditionalEntropy Ω (A' ∪ B') (A' ∩ B')| ≤
      2 * (((symmDiff A A').card : ℝ) + (symmDiff B B').card) * Real.log q := by
  have habs : (A ∪ B) ∪ (A ∩ B) = A ∪ B :=
    Finset.union_eq_left.mpr (Finset.inter_subset_left.trans Finset.subset_union_left)
  have habs' : (A' ∪ B') ∪ (A' ∩ B') = A' ∪ B' :=
    Finset.union_eq_left.mpr (Finset.inter_subset_left.trans Finset.subset_union_left)
  have hrew : conditionalEntropy Ω (A ∪ B) (A ∩ B) -
      conditionalEntropy Ω (A' ∪ B') (A' ∩ B') =
      (vonNeumannEntropy Ω (A ∪ B) - vonNeumannEntropy Ω (A' ∪ B')) -
        (vonNeumannEntropy Ω (A ∩ B) - vonNeumannEntropy Ω (A' ∩ B')) := by
    unfold conditionalEntropy
    rw [habs, habs']
    ring
  rw [hrew]
  have htri := abs_sub (vonNeumannEntropy Ω (A ∪ B) - vonNeumannEntropy Ω (A' ∪ B'))
    (vonNeumannEntropy Ω (A ∩ B) - vonNeumannEntropy Ω (A' ∩ B'))
  have hu := abs_vonNeumannEntropy_union_sub_le_card Ω hΩ A A' B B'
  have hi := abs_vonNeumannEntropy_inter_sub_le_card Ω hΩ A A' B B'
  linarith

set_option linter.style.longLine false in
theorem abs_conditionalEntropy_union_inter_sub_le_add_two_min_colRow_log_bdry_of_properBox₂
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' : Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hAS₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → j ∈ S₁)
    (hAR₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hBS₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → j ∈ S₂)
    (hBR₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → i ∈ R₂) :
    |conditionalEntropy Ω (A ∪ B) (A ∩ B) -
        conditionalEntropy Ω (A' ∪ B') (A' ∩ B')| ≤
      (2 * min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * boundary (symmDiff A A') +
        (2 * min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * boundary (symmDiff B B') := by
  have habs : (A ∪ B) ∪ (A ∩ B) = A ∪ B :=
    Finset.union_eq_left.mpr (Finset.inter_subset_left.trans Finset.subset_union_left)
  have habs' : (A' ∪ B') ∪ (A' ∩ B') = A' ∪ B' :=
    Finset.union_eq_left.mpr (Finset.inter_subset_left.trans Finset.subset_union_left)
  have hrew : conditionalEntropy Ω (A ∪ B) (A ∩ B) -
      conditionalEntropy Ω (A' ∪ B') (A' ∩ B') =
      (vonNeumannEntropy Ω (A ∪ B) - vonNeumannEntropy Ω (A' ∪ B')) -
        (vonNeumannEntropy Ω (A ∩ B) - vonNeumannEntropy Ω (A' ∩ B')) := by
    unfold conditionalEntropy
    rw [habs, habs']
    ring
  rw [hrew]
  have htri := abs_sub (vonNeumannEntropy Ω (A ∪ B) - vonNeumannEntropy Ω (A' ∪ B'))
    (vonNeumannEntropy Ω (A ∩ B) - vonNeumannEntropy Ω (A' ∩ B'))
  have hu := abs_vonNeumannEntropy_union_sub_le_add_min_colRow_log_bdry_of_properBox₂ Ω hΩ
    A A' B B' S₁ R₁ S₂ R₂ hproperS₁ hproperR₁ hAS₁ hAR₁ hproperS₂ hproperR₂ hBS₂ hBR₂
  have hi := abs_vonNeumannEntropy_inter_sub_le_add_min_colRow_log_bdry_of_properBox₂ Ω hΩ
    A A' B B' S₁ R₁ S₂ R₂ hproperS₁ hproperR₁ hAS₁ hAR₁ hproperS₂ hproperR₂ hBS₂ hBR₂
  linarith

theorem abs_mutualInformation_inter_union_sub_le_card_sharp
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' : Finset (Vertex L)) :
    |mutualInformation Ω (A ∩ B) (A ∪ B) -
        mutualInformation Ω (A' ∩ B') (A' ∪ B')| ≤
      (((symmDiff A A').card : ℝ) + (symmDiff B B').card) * Real.log q := by
  rw [mutualInformation_inter_union_eq_vonNeumannEntropy_inter,
    mutualInformation_inter_union_eq_vonNeumannEntropy_inter]
  exact abs_vonNeumannEntropy_inter_sub_le_card Ω hΩ A A' B B'

set_option linter.style.longLine false in
theorem abs_mutualInformation_inter_union_sub_le_add_min_colRow_log_bdry_of_properBox₂_sharp
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' : Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hAS₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → j ∈ S₁)
    (hAR₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hBS₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → j ∈ S₂)
    (hBR₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → i ∈ R₂) :
    |mutualInformation Ω (A ∩ B) (A ∪ B) -
        mutualInformation Ω (A' ∩ B') (A' ∪ B')| ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * boundary (symmDiff A A') +
        (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * boundary (symmDiff B B') := by
  rw [mutualInformation_inter_union_eq_vonNeumannEntropy_inter,
    mutualInformation_inter_union_eq_vonNeumannEntropy_inter]
  exact abs_vonNeumannEntropy_inter_sub_le_add_min_colRow_log_bdry_of_properBox₂ Ω hΩ
    A A' B B' S₁ R₁ S₂ R₂ hproperS₁ hproperR₁ hAS₁ hAR₁ hproperS₂ hproperR₂ hBS₂ hBR₂

theorem conditionalMutualInformation_inter_left_union_cond_eq_zero
    {q : ℕ} (Ω : State L q) (A B C : Finset (Vertex L)) :
    conditionalMutualInformation Ω (A ∩ B) C (A ∪ B) = 0 :=
  conditionalMutualInformation_subset_left Ω
    (Finset.inter_subset_left.trans Finset.subset_union_left)

theorem conditionalMutualInformation_inter_right_union_cond_eq_zero
    {q : ℕ} (Ω : State L q) (A B C : Finset (Vertex L)) :
    conditionalMutualInformation Ω C (A ∩ B) (A ∪ B) = 0 :=
  conditionalMutualInformation_subset_right Ω
    (Finset.inter_subset_left.trans Finset.subset_union_left)

theorem tripartiteInformation_inter_left_union_right_eq_mutualInformation_inter_left
    {q : ℕ} (Ω : State L q) (A B C : Finset (Vertex L)) :
    tripartiteInformation Ω (A ∩ B) C (A ∪ B) = mutualInformation Ω (A ∩ B) C := by
  rw [tripartiteInformation_eq_mutualInformation_sub_conditionalMutualInformation,
    conditionalMutualInformation_inter_left_union_cond_eq_zero, sub_zero]

theorem conditionalMutualInformation_union_right_inter_cond_eq_sub_conditionalEntropy
    {q : ℕ} (Ω : State L q) (A B C : Finset (Vertex L)) :
    conditionalMutualInformation Ω C (A ∪ B) (A ∩ B) =
      conditionalEntropy Ω C (A ∩ B) - conditionalEntropy Ω C (A ∪ B) := by
  unfold conditionalMutualInformation
  have habs : (A ∪ B) ∪ (A ∩ B) = A ∪ B :=
    Finset.union_eq_left.mpr (Finset.inter_subset_left.trans Finset.subset_union_left)
  rw [habs]

theorem conditionalMutualInformation_union_left_inter_cond_eq_sub_conditionalEntropy
    {q : ℕ} (Ω : State L q) (A B C : Finset (Vertex L)) :
    conditionalMutualInformation Ω (A ∪ B) C (A ∩ B) =
      conditionalEntropy Ω C (A ∩ B) - conditionalEntropy Ω C (A ∪ B) := by
  rw [conditionalMutualInformation_comm,
    conditionalMutualInformation_union_right_inter_cond_eq_sub_conditionalEntropy]

theorem tripartiteInformation_inter_union_right_eq_mutualInformation_inter_right
    {q : ℕ} (Ω : State L q) (A B C : Finset (Vertex L)) :
    tripartiteInformation Ω C (A ∩ B) (A ∪ B) = mutualInformation Ω C (A ∩ B) := by
  rw [tripartiteInformation_eq_mutualInformation_sub_conditionalMutualInformation,
    conditionalMutualInformation_inter_right_union_cond_eq_zero, sub_zero]

theorem abs_tripartiteInformation_inter_union_sub_le_sum_singleton_sharp
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' : Finset (Vertex L)) :
    |tripartiteInformation Ω (A ∩ B) C (A ∪ B) -
        tripartiteInformation Ω (A' ∩ B') C' (A' ∪ B')| ≤
      2 * ((∑ x ∈ symmDiff A A', vonNeumannEntropy Ω {x}) +
        (∑ x ∈ symmDiff B B', vonNeumannEntropy Ω {x}) +
        ∑ x ∈ symmDiff C C', vonNeumannEntropy Ω {x}) := by
  rw [tripartiteInformation_inter_left_union_right_eq_mutualInformation_inter_left,
    tripartiteInformation_inter_left_union_right_eq_mutualInformation_inter_left]
  exact abs_mutualInformation_inter_left_sub_le_sum_singleton Ω hΩ A A' B B' C C'

theorem abs_tripartiteInformation_inter_union_sub_le_card_sharp
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' : Finset (Vertex L)) :
    |tripartiteInformation Ω (A ∩ B) C (A ∪ B) -
        tripartiteInformation Ω (A' ∩ B') C' (A' ∪ B')| ≤
      2 * (((symmDiff A A').card : ℝ) + (symmDiff B B').card +
        (symmDiff C C').card) * Real.log q := by
  rw [tripartiteInformation_inter_left_union_right_eq_mutualInformation_inter_left,
    tripartiteInformation_inter_left_union_right_eq_mutualInformation_inter_left]
  exact abs_mutualInformation_inter_left_sub_le_card Ω hΩ A A' B B' C C'

set_option linter.style.longLine false in
theorem abs_tripartiteInformation_inter_union_sub_le_add_two_min_colRow_log_bdry_of_properBox₃_sharp
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' : Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hAS₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → j ∈ S₁)
    (hAR₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hBS₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → j ∈ S₂)
    (hBR₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hCS₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → j ∈ S₃)
    (hCR₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → i ∈ R₃) :
    |tripartiteInformation Ω (A ∩ B) C (A ∪ B) -
        tripartiteInformation Ω (A' ∩ B') C' (A' ∪ B')| ≤
      (2 * min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * boundary (symmDiff A A') +
        (2 * min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * boundary (symmDiff B B') +
        (2 * min (S₃.card : ℝ) (R₃.card : ℝ) * Real.log q) * boundary (symmDiff C C') := by
  rw [tripartiteInformation_inter_left_union_right_eq_mutualInformation_inter_left,
    tripartiteInformation_inter_left_union_right_eq_mutualInformation_inter_left]
  exact abs_mutualInformation_inter_left_sub_le_add_two_min_colRow_log_bdry_of_properBox₃ Ω hΩ
    A A' B B' C C' S₁ R₁ S₂ R₂ S₃ R₃
    hproperS₁ hproperR₁ hAS₁ hAR₁ hproperS₂ hproperR₂ hBS₂ hBR₂ hproperS₃ hproperR₃ hCS₃ hCR₃

theorem tripartiteInformation_union_inter_right_eq_mutualInformation_inter_right
    {q : ℕ} (Ω : State L q) (A B C : Finset (Vertex L)) :
    tripartiteInformation Ω C (A ∪ B) (A ∩ B) = mutualInformation Ω C (A ∩ B) := by
  unfold tripartiteInformation
  have habs : (A ∪ B) ∪ (A ∩ B) = A ∪ B :=
    Finset.union_eq_left.mpr (Finset.inter_subset_left.trans Finset.subset_union_left)
  rw [habs]
  ring

theorem abs_conditionalMutualInformation_inter_left_sub_le_sum_singleton
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' D D' : Finset (Vertex L)) :
    |conditionalMutualInformation Ω (A ∩ B) C D -
        conditionalMutualInformation Ω (A' ∩ B') C' D'| ≤
      2 * ((∑ x ∈ symmDiff A A', vonNeumannEntropy Ω {x}) +
        (∑ x ∈ symmDiff B B', vonNeumannEntropy Ω {x}) +
        (∑ x ∈ symmDiff C C', vonNeumannEntropy Ω {x}) +
        ∑ x ∈ symmDiff D D', vonNeumannEntropy Ω {x}) :=
  abs_conditionalMutualInformation_three_sub_le_of_sum_singleton_le Ω hΩ
    (A ∩ B) (A' ∩ B') C C' D D' _ _ _
    (sum_singleton_symmDiff_inter_le Ω hΩ A A' B B') le_rfl le_rfl

theorem abs_conditionalMutualInformation_inter_left_sub_le_card
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' D D' : Finset (Vertex L)) :
    |conditionalMutualInformation Ω (A ∩ B) C D -
        conditionalMutualInformation Ω (A' ∩ B') C' D'| ≤
      2 * (((symmDiff A A').card : ℝ) + (symmDiff B B').card +
        (symmDiff C C').card + (symmDiff D D').card) * Real.log q :=
  abs_conditionalMutualInformation_three_sub_le_of_card_le Ω hΩ
    (A ∩ B) (A' ∩ B') C C' D D' _ _ _
    (card_symmDiff_inter_le_real A A' B B') le_rfl le_rfl

set_option linter.style.longLine false in
theorem abs_conditionalMutualInformation_inter_left_sub_le_add_two_min_colRow_log_bdry_of_properBox₄
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' D D' : Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ S₄ R₄ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hAS₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → j ∈ S₁)
    (hAR₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hBS₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → j ∈ S₂)
    (hBR₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hCS₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → j ∈ S₃)
    (hCR₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → i ∈ R₃)
    (hproperS₄ : ∃ j₀ : Fin L, j₀ ∉ S₄) (hproperR₄ : ∃ i₀ : Fin L, i₀ ∉ R₄)
    (hDS₄ : ∀ i j : Fin L, (i, j) ∈ symmDiff D D' → j ∈ S₄)
    (hDR₄ : ∀ i j : Fin L, (i, j) ∈ symmDiff D D' → i ∈ R₄) :
    |conditionalMutualInformation Ω (A ∩ B) C D -
        conditionalMutualInformation Ω (A' ∩ B') C' D'| ≤
      (2 * min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * boundary (symmDiff A A') +
        (2 * min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * boundary (symmDiff B B') +
        (2 * min (S₃.card : ℝ) (R₃.card : ℝ) * Real.log q) * boundary (symmDiff C C') +
        (2 * min (S₄.card : ℝ) (R₄.card : ℝ) * Real.log q) * boundary (symmDiff D D') := by
  have h0 := abs_conditionalMutualInformation_three_sub_le_of_card_le Ω hΩ
    (A ∩ B) (A' ∩ B') C C' D D' _ _ _
    (card_symmDiff_inter_le_add_min_colRow_mul_bdry_of_properBox₂ A A' B B' S₁ R₁ S₂ R₂
      hproperS₁ hproperR₁ hAS₁ hAR₁ hproperS₂ hproperR₂ hBS₂ hBR₂)
    (card_le_min_colSupport_rowSupport_mul_boundary_of_properBox
      (symmDiff C C') S₃ R₃ hproperS₃ hproperR₃ hCS₃ hCR₃)
    (card_le_min_colSupport_rowSupport_mul_boundary_of_properBox
      (symmDiff D D') S₄ R₄ hproperS₄ hproperR₄ hDS₄ hDR₄)
  linarith

theorem abs_conditionalMutualInformation_union_left_sub_le_sum_singleton
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' D D' : Finset (Vertex L)) :
    |conditionalMutualInformation Ω (A ∪ B) C D -
        conditionalMutualInformation Ω (A' ∪ B') C' D'| ≤
      2 * ((∑ x ∈ symmDiff A A', vonNeumannEntropy Ω {x}) +
        (∑ x ∈ symmDiff B B', vonNeumannEntropy Ω {x}) +
        (∑ x ∈ symmDiff C C', vonNeumannEntropy Ω {x}) +
        ∑ x ∈ symmDiff D D', vonNeumannEntropy Ω {x}) :=
  abs_conditionalMutualInformation_three_sub_le_of_sum_singleton_le Ω hΩ
    (A ∪ B) (A' ∪ B') C C' D D' _ _ _
    (sum_singleton_symmDiff_union_le Ω hΩ A A' B B') le_rfl le_rfl

theorem abs_conditionalMutualInformation_union_left_sub_le_card
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' D D' : Finset (Vertex L)) :
    |conditionalMutualInformation Ω (A ∪ B) C D -
        conditionalMutualInformation Ω (A' ∪ B') C' D'| ≤
      2 * (((symmDiff A A').card : ℝ) + (symmDiff B B').card +
        (symmDiff C C').card + (symmDiff D D').card) * Real.log q :=
  abs_conditionalMutualInformation_three_sub_le_of_card_le Ω hΩ
    (A ∪ B) (A' ∪ B') C C' D D' _ _ _
    (card_symmDiff_union_le_real A A' B B') le_rfl le_rfl

set_option linter.style.longLine false in
theorem abs_conditionalMutualInformation_union_left_sub_le_add_two_min_colRow_log_bdry_of_properBox₄
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' D D' : Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ S₄ R₄ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hAS₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → j ∈ S₁)
    (hAR₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hBS₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → j ∈ S₂)
    (hBR₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hCS₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → j ∈ S₃)
    (hCR₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → i ∈ R₃)
    (hproperS₄ : ∃ j₀ : Fin L, j₀ ∉ S₄) (hproperR₄ : ∃ i₀ : Fin L, i₀ ∉ R₄)
    (hDS₄ : ∀ i j : Fin L, (i, j) ∈ symmDiff D D' → j ∈ S₄)
    (hDR₄ : ∀ i j : Fin L, (i, j) ∈ symmDiff D D' → i ∈ R₄) :
    |conditionalMutualInformation Ω (A ∪ B) C D -
        conditionalMutualInformation Ω (A' ∪ B') C' D'| ≤
      (2 * min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * boundary (symmDiff A A') +
        (2 * min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * boundary (symmDiff B B') +
        (2 * min (S₃.card : ℝ) (R₃.card : ℝ) * Real.log q) * boundary (symmDiff C C') +
        (2 * min (S₄.card : ℝ) (R₄.card : ℝ) * Real.log q) * boundary (symmDiff D D') := by
  have h0 := abs_conditionalMutualInformation_three_sub_le_of_card_le Ω hΩ
    (A ∪ B) (A' ∪ B') C C' D D' _ _ _
    (card_symmDiff_union_le_add_min_colRow_mul_bdry_of_properBox₂ A A' B B' S₁ R₁ S₂ R₂
      hproperS₁ hproperR₁ hAS₁ hAR₁ hproperS₂ hproperR₂ hBS₂ hBR₂)
    (card_le_min_colSupport_rowSupport_mul_boundary_of_properBox
      (symmDiff C C') S₃ R₃ hproperS₃ hproperR₃ hCS₃ hCR₃)
    (card_le_min_colSupport_rowSupport_mul_boundary_of_properBox
      (symmDiff D D') S₄ R₄ hproperS₄ hproperR₄ hDS₄ hDR₄)
  linarith

theorem abs_conditionalMutualInformation_inter_cond_sub_le_sum_singleton
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' D D' : Finset (Vertex L)) :
    |conditionalMutualInformation Ω A B (C ∩ D) -
        conditionalMutualInformation Ω A' B' (C' ∩ D')| ≤
      2 * ((∑ x ∈ symmDiff A A', vonNeumannEntropy Ω {x}) +
        (∑ x ∈ symmDiff B B', vonNeumannEntropy Ω {x}) +
        (∑ x ∈ symmDiff C C', vonNeumannEntropy Ω {x}) +
        ∑ x ∈ symmDiff D D', vonNeumannEntropy Ω {x}) := by
  have h0 := abs_conditionalMutualInformation_three_sub_le_of_sum_singleton_le Ω hΩ
    A A' B B' (C ∩ D) (C' ∩ D') _ _ _
    le_rfl le_rfl (sum_singleton_symmDiff_inter_le Ω hΩ C C' D D')
  linarith

theorem abs_conditionalMutualInformation_inter_cond_sub_le_card
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' D D' : Finset (Vertex L)) :
    |conditionalMutualInformation Ω A B (C ∩ D) -
        conditionalMutualInformation Ω A' B' (C' ∩ D')| ≤
      2 * (((symmDiff A A').card : ℝ) + (symmDiff B B').card +
        (symmDiff C C').card + (symmDiff D D').card) * Real.log q := by
  have h0 := abs_conditionalMutualInformation_three_sub_le_of_card_le Ω hΩ
    A A' B B' (C ∩ D) (C' ∩ D') _ _ _
    le_rfl le_rfl (card_symmDiff_inter_le_real C C' D D')
  linarith

set_option linter.style.longLine false in
theorem abs_conditionalMutualInformation_inter_cond_sub_le_add_two_min_colRow_log_bdry_of_properBox₄
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' D D' : Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ S₄ R₄ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hAS₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → j ∈ S₁)
    (hAR₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hBS₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → j ∈ S₂)
    (hBR₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hCS₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → j ∈ S₃)
    (hCR₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → i ∈ R₃)
    (hproperS₄ : ∃ j₀ : Fin L, j₀ ∉ S₄) (hproperR₄ : ∃ i₀ : Fin L, i₀ ∉ R₄)
    (hDS₄ : ∀ i j : Fin L, (i, j) ∈ symmDiff D D' → j ∈ S₄)
    (hDR₄ : ∀ i j : Fin L, (i, j) ∈ symmDiff D D' → i ∈ R₄) :
    |conditionalMutualInformation Ω A B (C ∩ D) -
        conditionalMutualInformation Ω A' B' (C' ∩ D')| ≤
      (2 * min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * boundary (symmDiff A A') +
        (2 * min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * boundary (symmDiff B B') +
        (2 * min (S₃.card : ℝ) (R₃.card : ℝ) * Real.log q) * boundary (symmDiff C C') +
        (2 * min (S₄.card : ℝ) (R₄.card : ℝ) * Real.log q) * boundary (symmDiff D D') := by
  have h0 := abs_conditionalMutualInformation_three_sub_le_of_card_le Ω hΩ
    A A' B B' (C ∩ D) (C' ∩ D') _ _ _
    (card_le_min_colSupport_rowSupport_mul_boundary_of_properBox
      (symmDiff A A') S₁ R₁ hproperS₁ hproperR₁ hAS₁ hAR₁)
    (card_le_min_colSupport_rowSupport_mul_boundary_of_properBox
      (symmDiff B B') S₂ R₂ hproperS₂ hproperR₂ hBS₂ hBR₂)
    (card_symmDiff_inter_le_add_min_colRow_mul_bdry_of_properBox₂ C C' D D' S₃ R₃ S₄ R₄
      hproperS₃ hproperR₃ hCS₃ hCR₃ hproperS₄ hproperR₄ hDS₄ hDR₄)
  linarith

theorem abs_conditionalMutualInformation_union_cond_sub_le_sum_singleton
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' D D' : Finset (Vertex L)) :
    |conditionalMutualInformation Ω A B (C ∪ D) -
        conditionalMutualInformation Ω A' B' (C' ∪ D')| ≤
      2 * ((∑ x ∈ symmDiff A A', vonNeumannEntropy Ω {x}) +
        (∑ x ∈ symmDiff B B', vonNeumannEntropy Ω {x}) +
        (∑ x ∈ symmDiff C C', vonNeumannEntropy Ω {x}) +
        ∑ x ∈ symmDiff D D', vonNeumannEntropy Ω {x}) := by
  have h0 := abs_conditionalMutualInformation_three_sub_le_of_sum_singleton_le Ω hΩ
    A A' B B' (C ∪ D) (C' ∪ D') _ _ _
    le_rfl le_rfl (sum_singleton_symmDiff_union_le Ω hΩ C C' D D')
  linarith

theorem abs_conditionalMutualInformation_union_cond_sub_le_card
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' D D' : Finset (Vertex L)) :
    |conditionalMutualInformation Ω A B (C ∪ D) -
        conditionalMutualInformation Ω A' B' (C' ∪ D')| ≤
      2 * (((symmDiff A A').card : ℝ) + (symmDiff B B').card +
        (symmDiff C C').card + (symmDiff D D').card) * Real.log q := by
  have h0 := abs_conditionalMutualInformation_three_sub_le_of_card_le Ω hΩ
    A A' B B' (C ∪ D) (C' ∪ D') _ _ _
    le_rfl le_rfl (card_symmDiff_union_le_real C C' D D')
  linarith

set_option linter.style.longLine false in
theorem abs_conditionalMutualInformation_union_cond_sub_le_add_two_min_colRow_log_bdry_of_properBox₄
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' D D' : Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ S₄ R₄ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hAS₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → j ∈ S₁)
    (hAR₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hBS₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → j ∈ S₂)
    (hBR₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hCS₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → j ∈ S₃)
    (hCR₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → i ∈ R₃)
    (hproperS₄ : ∃ j₀ : Fin L, j₀ ∉ S₄) (hproperR₄ : ∃ i₀ : Fin L, i₀ ∉ R₄)
    (hDS₄ : ∀ i j : Fin L, (i, j) ∈ symmDiff D D' → j ∈ S₄)
    (hDR₄ : ∀ i j : Fin L, (i, j) ∈ symmDiff D D' → i ∈ R₄) :
    |conditionalMutualInformation Ω A B (C ∪ D) -
        conditionalMutualInformation Ω A' B' (C' ∪ D')| ≤
      (2 * min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * boundary (symmDiff A A') +
        (2 * min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * boundary (symmDiff B B') +
        (2 * min (S₃.card : ℝ) (R₃.card : ℝ) * Real.log q) * boundary (symmDiff C C') +
        (2 * min (S₄.card : ℝ) (R₄.card : ℝ) * Real.log q) * boundary (symmDiff D D') := by
  have h0 := abs_conditionalMutualInformation_three_sub_le_of_card_le Ω hΩ
    A A' B B' (C ∪ D) (C' ∪ D') _ _ _
    (card_le_min_colSupport_rowSupport_mul_boundary_of_properBox
      (symmDiff A A') S₁ R₁ hproperS₁ hproperR₁ hAS₁ hAR₁)
    (card_le_min_colSupport_rowSupport_mul_boundary_of_properBox
      (symmDiff B B') S₂ R₂ hproperS₂ hproperR₂ hBS₂ hBR₂)
    (card_symmDiff_union_le_add_min_colRow_mul_bdry_of_properBox₂ C C' D D' S₃ R₃ S₄ R₄
      hproperS₃ hproperR₃ hCS₃ hCR₃ hproperS₄ hproperR₄ hDS₄ hDR₄)
  linarith

theorem abs_tripartiteInformation_inter_left_sub_le_sum_singleton
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' D D' : Finset (Vertex L)) :
    |tripartiteInformation Ω (A ∩ B) C D -
        tripartiteInformation Ω (A' ∩ B') C' D'| ≤
      2 * ((∑ x ∈ symmDiff A A', vonNeumannEntropy Ω {x}) +
        (∑ x ∈ symmDiff B B', vonNeumannEntropy Ω {x}) +
        (∑ x ∈ symmDiff C C', vonNeumannEntropy Ω {x}) +
        ∑ x ∈ symmDiff D D', vonNeumannEntropy Ω {x}) :=
  abs_tripartiteInformation_three_sub_le_of_sum_singleton_le Ω hΩ
    (A ∩ B) (A' ∩ B') C C' D D' _ _ _
    (sum_singleton_symmDiff_inter_le Ω hΩ A A' B B') le_rfl le_rfl

theorem abs_tripartiteInformation_inter_left_sub_le_card
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' D D' : Finset (Vertex L)) :
    |tripartiteInformation Ω (A ∩ B) C D -
        tripartiteInformation Ω (A' ∩ B') C' D'| ≤
      2 * (((symmDiff A A').card : ℝ) + (symmDiff B B').card +
        (symmDiff C C').card + (symmDiff D D').card) * Real.log q :=
  abs_tripartiteInformation_three_sub_le_of_card_le Ω hΩ
    (A ∩ B) (A' ∩ B') C C' D D' _ _ _
    (card_symmDiff_inter_le_real A A' B B') le_rfl le_rfl

set_option linter.style.longLine false in
theorem abs_tripartiteInformation_inter_left_sub_le_add_two_min_colRow_log_bdry_of_properBox₄
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' D D' : Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ S₄ R₄ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hAS₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → j ∈ S₁)
    (hAR₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hBS₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → j ∈ S₂)
    (hBR₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hCS₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → j ∈ S₃)
    (hCR₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → i ∈ R₃)
    (hproperS₄ : ∃ j₀ : Fin L, j₀ ∉ S₄) (hproperR₄ : ∃ i₀ : Fin L, i₀ ∉ R₄)
    (hDS₄ : ∀ i j : Fin L, (i, j) ∈ symmDiff D D' → j ∈ S₄)
    (hDR₄ : ∀ i j : Fin L, (i, j) ∈ symmDiff D D' → i ∈ R₄) :
    |tripartiteInformation Ω (A ∩ B) C D -
        tripartiteInformation Ω (A' ∩ B') C' D'| ≤
      (2 * min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * boundary (symmDiff A A') +
        (2 * min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * boundary (symmDiff B B') +
        (2 * min (S₃.card : ℝ) (R₃.card : ℝ) * Real.log q) * boundary (symmDiff C C') +
        (2 * min (S₄.card : ℝ) (R₄.card : ℝ) * Real.log q) * boundary (symmDiff D D') := by
  have h0 := abs_tripartiteInformation_three_sub_le_of_card_le Ω hΩ
    (A ∩ B) (A' ∩ B') C C' D D' _ _ _
    (card_symmDiff_inter_le_add_min_colRow_mul_bdry_of_properBox₂ A A' B B' S₁ R₁ S₂ R₂
      hproperS₁ hproperR₁ hAS₁ hAR₁ hproperS₂ hproperR₂ hBS₂ hBR₂)
    (card_le_min_colSupport_rowSupport_mul_boundary_of_properBox
      (symmDiff C C') S₃ R₃ hproperS₃ hproperR₃ hCS₃ hCR₃)
    (card_le_min_colSupport_rowSupport_mul_boundary_of_properBox
      (symmDiff D D') S₄ R₄ hproperS₄ hproperR₄ hDS₄ hDR₄)
  linarith

theorem abs_tripartiteInformation_union_left_sub_le_sum_singleton
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' D D' : Finset (Vertex L)) :
    |tripartiteInformation Ω (A ∪ B) C D -
        tripartiteInformation Ω (A' ∪ B') C' D'| ≤
      2 * ((∑ x ∈ symmDiff A A', vonNeumannEntropy Ω {x}) +
        (∑ x ∈ symmDiff B B', vonNeumannEntropy Ω {x}) +
        (∑ x ∈ symmDiff C C', vonNeumannEntropy Ω {x}) +
        ∑ x ∈ symmDiff D D', vonNeumannEntropy Ω {x}) :=
  abs_tripartiteInformation_three_sub_le_of_sum_singleton_le Ω hΩ
    (A ∪ B) (A' ∪ B') C C' D D' _ _ _
    (sum_singleton_symmDiff_union_le Ω hΩ A A' B B') le_rfl le_rfl

theorem abs_tripartiteInformation_union_left_sub_le_card
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' D D' : Finset (Vertex L)) :
    |tripartiteInformation Ω (A ∪ B) C D -
        tripartiteInformation Ω (A' ∪ B') C' D'| ≤
      2 * (((symmDiff A A').card : ℝ) + (symmDiff B B').card +
        (symmDiff C C').card + (symmDiff D D').card) * Real.log q :=
  abs_tripartiteInformation_three_sub_le_of_card_le Ω hΩ
    (A ∪ B) (A' ∪ B') C C' D D' _ _ _
    (card_symmDiff_union_le_real A A' B B') le_rfl le_rfl

set_option linter.style.longLine false in
theorem abs_tripartiteInformation_union_left_sub_le_add_two_min_colRow_log_bdry_of_properBox₄
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' D D' : Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ S₄ R₄ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hAS₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → j ∈ S₁)
    (hAR₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hBS₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → j ∈ S₂)
    (hBR₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hCS₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → j ∈ S₃)
    (hCR₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → i ∈ R₃)
    (hproperS₄ : ∃ j₀ : Fin L, j₀ ∉ S₄) (hproperR₄ : ∃ i₀ : Fin L, i₀ ∉ R₄)
    (hDS₄ : ∀ i j : Fin L, (i, j) ∈ symmDiff D D' → j ∈ S₄)
    (hDR₄ : ∀ i j : Fin L, (i, j) ∈ symmDiff D D' → i ∈ R₄) :
    |tripartiteInformation Ω (A ∪ B) C D -
        tripartiteInformation Ω (A' ∪ B') C' D'| ≤
      (2 * min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * boundary (symmDiff A A') +
        (2 * min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * boundary (symmDiff B B') +
        (2 * min (S₃.card : ℝ) (R₃.card : ℝ) * Real.log q) * boundary (symmDiff C C') +
        (2 * min (S₄.card : ℝ) (R₄.card : ℝ) * Real.log q) * boundary (symmDiff D D') := by
  have h0 := abs_tripartiteInformation_three_sub_le_of_card_le Ω hΩ
    (A ∪ B) (A' ∪ B') C C' D D' _ _ _
    (card_symmDiff_union_le_add_min_colRow_mul_bdry_of_properBox₂ A A' B B' S₁ R₁ S₂ R₂
      hproperS₁ hproperR₁ hAS₁ hAR₁ hproperS₂ hproperR₂ hBS₂ hBR₂)
    (card_le_min_colSupport_rowSupport_mul_boundary_of_properBox
      (symmDiff C C') S₃ R₃ hproperS₃ hproperR₃ hCS₃ hCR₃)
    (card_le_min_colSupport_rowSupport_mul_boundary_of_properBox
      (symmDiff D D') S₄ R₄ hproperS₄ hproperR₄ hDS₄ hDR₄)
  linarith

theorem abs_conditionalMutualInformation_union_left_inter_cond_sub_le_sum_singleton
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' : Finset (Vertex L)) :
    |conditionalMutualInformation Ω (A ∪ B) C (A ∩ B) -
        conditionalMutualInformation Ω (A' ∪ B') C' (A' ∩ B')| ≤
      4 * ((∑ x ∈ symmDiff A A', vonNeumannEntropy Ω {x}) +
        ∑ x ∈ symmDiff B B', vonNeumannEntropy Ω {x}) +
        2 * ∑ x ∈ symmDiff C C', vonNeumannEntropy Ω {x} := by
  have h0 := abs_conditionalMutualInformation_three_sub_le_of_sum_singleton_le Ω hΩ
    (A ∪ B) (A' ∪ B') C C' (A ∩ B) (A' ∩ B') _ _ _
    (sum_singleton_symmDiff_union_le Ω hΩ A A' B B') le_rfl
    (sum_singleton_symmDiff_inter_le Ω hΩ A A' B B')
  linarith

theorem abs_conditionalMutualInformation_union_left_inter_cond_sub_le_card
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' : Finset (Vertex L)) :
    |conditionalMutualInformation Ω (A ∪ B) C (A ∩ B) -
        conditionalMutualInformation Ω (A' ∪ B') C' (A' ∩ B')| ≤
      (4 * (((symmDiff A A').card : ℝ) + (symmDiff B B').card) +
        2 * (symmDiff C C').card) * Real.log q := by
  have h0 := abs_conditionalMutualInformation_three_sub_le_of_card_le Ω hΩ
    (A ∪ B) (A' ∪ B') C C' (A ∩ B) (A' ∩ B') _ _ _
    (card_symmDiff_union_le_real A A' B B') le_rfl
    (card_symmDiff_inter_le_real A A' B B')
  linarith

set_option linter.style.longLine false in
theorem abs_conditionalMutualInformation_union_left_inter_cond_sub_le_add_four_two_min_colRow_log_bdry_of_properBox₃
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' : Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hAS₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → j ∈ S₁)
    (hAR₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hBS₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → j ∈ S₂)
    (hBR₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hCS₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → j ∈ S₃)
    (hCR₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → i ∈ R₃) :
    |conditionalMutualInformation Ω (A ∪ B) C (A ∩ B) -
        conditionalMutualInformation Ω (A' ∪ B') C' (A' ∩ B')| ≤
      (4 * min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * boundary (symmDiff A A') +
        (4 * min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * boundary (symmDiff B B') +
        (2 * min (S₃.card : ℝ) (R₃.card : ℝ) * Real.log q) * boundary (symmDiff C C') := by
  have h0 := abs_conditionalMutualInformation_three_sub_le_of_card_le Ω hΩ
    (A ∪ B) (A' ∪ B') C C' (A ∩ B) (A' ∩ B') _ _ _
    (card_symmDiff_union_le_add_min_colRow_mul_bdry_of_properBox₂ A A' B B' S₁ R₁ S₂ R₂
      hproperS₁ hproperR₁ hAS₁ hAR₁ hproperS₂ hproperR₂ hBS₂ hBR₂)
    (card_le_min_colSupport_rowSupport_mul_boundary_of_properBox
      (symmDiff C C') S₃ R₃ hproperS₃ hproperR₃ hCS₃ hCR₃)
    (card_symmDiff_inter_le_add_min_colRow_mul_bdry_of_properBox₂ A A' B B' S₁ R₁ S₂ R₂
      hproperS₁ hproperR₁ hAS₁ hAR₁ hproperS₂ hproperR₂ hBS₂ hBR₂)
  linarith

theorem abs_tripartiteInformation_union_inter_left_sub_le_sum_singleton
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' : Finset (Vertex L)) :
    |tripartiteInformation Ω (A ∪ B) (A ∩ B) C -
        tripartiteInformation Ω (A' ∪ B') (A' ∩ B') C'| ≤
      4 * ((∑ x ∈ symmDiff A A', vonNeumannEntropy Ω {x}) +
        ∑ x ∈ symmDiff B B', vonNeumannEntropy Ω {x}) +
        2 * ∑ x ∈ symmDiff C C', vonNeumannEntropy Ω {x} := by
  have h0 := abs_tripartiteInformation_three_sub_le_of_sum_singleton_le Ω hΩ
    (A ∪ B) (A' ∪ B') (A ∩ B) (A' ∩ B') C C' _ _ _
    (sum_singleton_symmDiff_union_le Ω hΩ A A' B B')
    (sum_singleton_symmDiff_inter_le Ω hΩ A A' B B') le_rfl
  linarith

theorem abs_tripartiteInformation_union_inter_left_sub_le_card
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' : Finset (Vertex L)) :
    |tripartiteInformation Ω (A ∪ B) (A ∩ B) C -
        tripartiteInformation Ω (A' ∪ B') (A' ∩ B') C'| ≤
      (4 * (((symmDiff A A').card : ℝ) + (symmDiff B B').card) +
        2 * (symmDiff C C').card) * Real.log q := by
  have h0 := abs_tripartiteInformation_three_sub_le_of_card_le Ω hΩ
    (A ∪ B) (A' ∪ B') (A ∩ B) (A' ∩ B') C C' _ _ _
    (card_symmDiff_union_le_real A A' B B')
    (card_symmDiff_inter_le_real A A' B B') le_rfl
  linarith

set_option linter.style.longLine false in
theorem abs_tripartiteInformation_union_inter_left_sub_le_add_four_two_min_colRow_log_bdry_of_properBox₃
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' : Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hAS₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → j ∈ S₁)
    (hAR₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hBS₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → j ∈ S₂)
    (hBR₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hCS₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → j ∈ S₃)
    (hCR₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → i ∈ R₃) :
    |tripartiteInformation Ω (A ∪ B) (A ∩ B) C -
        tripartiteInformation Ω (A' ∪ B') (A' ∩ B') C'| ≤
      (4 * min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * boundary (symmDiff A A') +
        (4 * min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * boundary (symmDiff B B') +
        (2 * min (S₃.card : ℝ) (R₃.card : ℝ) * Real.log q) * boundary (symmDiff C C') := by
  have h0 := abs_tripartiteInformation_three_sub_le_of_card_le Ω hΩ
    (A ∪ B) (A' ∪ B') (A ∩ B) (A' ∩ B') C C' _ _ _
    (card_symmDiff_union_le_add_min_colRow_mul_bdry_of_properBox₂ A A' B B' S₁ R₁ S₂ R₂
      hproperS₁ hproperR₁ hAS₁ hAR₁ hproperS₂ hproperR₂ hBS₂ hBR₂)
    (card_symmDiff_inter_le_add_min_colRow_mul_bdry_of_properBox₂ A A' B B' S₁ R₁ S₂ R₂
      hproperS₁ hproperR₁ hAS₁ hAR₁ hproperS₂ hproperR₂ hBS₂ hBR₂)
    (card_le_min_colSupport_rowSupport_mul_boundary_of_properBox
      (symmDiff C C') S₃ R₃ hproperS₃ hproperR₃ hCS₃ hCR₃)
  linarith

theorem conditionalEntropy_sdiff_symmDiff_eq_zero
    {q : ℕ} (Ω : State L q) (A B : Finset (Vertex L)) :
    conditionalEntropy Ω (A \ B) (symmDiff A B) = 0 := by
  unfold conditionalEntropy
  have hsub : A \ B ⊆ symmDiff A B :=
    fun _ hx => Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hx))
  rw [Finset.union_eq_right.mpr hsub, sub_self]

theorem mutualInformation_symmDiff_sdiff_eq_vonNeumannEntropy_sdiff
    {q : ℕ} (Ω : State L q) (A B : Finset (Vertex L)) :
    mutualInformation Ω (symmDiff A B) (A \ B) = vonNeumannEntropy Ω (A \ B) := by
  unfold mutualInformation
  have hsub : A \ B ⊆ symmDiff A B :=
    fun _ hx => Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hx))
  rw [Finset.union_eq_left.mpr hsub]
  ring

theorem abs_conditionalEntropy_symmDiff_sdiff_sub_le_two_sum_singleton
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' : Finset (Vertex L)) :
    |conditionalEntropy Ω (symmDiff A B) (A \ B) -
        conditionalEntropy Ω (symmDiff A' B') (A' \ B')| ≤
      2 * ((∑ x ∈ symmDiff A A', vonNeumannEntropy Ω {x}) +
        ∑ x ∈ symmDiff B B', vonNeumannEntropy Ω {x}) := by
  have habs : symmDiff A B ∪ (A \ B) = symmDiff A B :=
    Finset.union_eq_left.mpr
      (fun _ hx => Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hx)))
  have habs' : symmDiff A' B' ∪ (A' \ B') = symmDiff A' B' :=
    Finset.union_eq_left.mpr
      (fun _ hx => Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hx)))
  have hrew : conditionalEntropy Ω (symmDiff A B) (A \ B) -
      conditionalEntropy Ω (symmDiff A' B') (A' \ B') =
      (vonNeumannEntropy Ω (symmDiff A B) - vonNeumannEntropy Ω (symmDiff A' B')) -
        (vonNeumannEntropy Ω (A \ B) - vonNeumannEntropy Ω (A' \ B')) := by
    unfold conditionalEntropy
    rw [habs, habs']
    ring
  rw [hrew]
  have htri := abs_sub
    (vonNeumannEntropy Ω (symmDiff A B) - vonNeumannEntropy Ω (symmDiff A' B'))
    (vonNeumannEntropy Ω (A \ B) - vonNeumannEntropy Ω (A' \ B'))
  have hs := abs_vonNeumannEntropy_symmDiff_sub_le_sum_singleton Ω hΩ A A' B B'
  have hd := abs_vonNeumannEntropy_sdiff_sub_le_sum_singleton Ω hΩ A A' B B'
  linarith

theorem abs_conditionalEntropy_symmDiff_sdiff_sub_le_two_card
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' : Finset (Vertex L)) :
    |conditionalEntropy Ω (symmDiff A B) (A \ B) -
        conditionalEntropy Ω (symmDiff A' B') (A' \ B')| ≤
      2 * (((symmDiff A A').card : ℝ) + (symmDiff B B').card) * Real.log q := by
  have habs : symmDiff A B ∪ (A \ B) = symmDiff A B :=
    Finset.union_eq_left.mpr
      (fun _ hx => Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hx)))
  have habs' : symmDiff A' B' ∪ (A' \ B') = symmDiff A' B' :=
    Finset.union_eq_left.mpr
      (fun _ hx => Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hx)))
  have hrew : conditionalEntropy Ω (symmDiff A B) (A \ B) -
      conditionalEntropy Ω (symmDiff A' B') (A' \ B') =
      (vonNeumannEntropy Ω (symmDiff A B) - vonNeumannEntropy Ω (symmDiff A' B')) -
        (vonNeumannEntropy Ω (A \ B) - vonNeumannEntropy Ω (A' \ B')) := by
    unfold conditionalEntropy
    rw [habs, habs']
    ring
  rw [hrew]
  have htri := abs_sub
    (vonNeumannEntropy Ω (symmDiff A B) - vonNeumannEntropy Ω (symmDiff A' B'))
    (vonNeumannEntropy Ω (A \ B) - vonNeumannEntropy Ω (A' \ B'))
  have hs := abs_vonNeumannEntropy_symmDiff_sub_le_card Ω hΩ A A' B B'
  have hd := abs_vonNeumannEntropy_sdiff_sub_le_card Ω hΩ A A' B B'
  linarith

set_option linter.style.longLine false in
theorem abs_conditionalEntropy_symmDiff_sdiff_sub_le_add_two_min_colRow_log_bdry_of_properBox₂
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' : Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hAS₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → j ∈ S₁)
    (hAR₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hBS₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → j ∈ S₂)
    (hBR₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → i ∈ R₂) :
    |conditionalEntropy Ω (symmDiff A B) (A \ B) -
        conditionalEntropy Ω (symmDiff A' B') (A' \ B')| ≤
      (2 * min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * boundary (symmDiff A A') +
        (2 * min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * boundary (symmDiff B B') := by
  have habs : symmDiff A B ∪ (A \ B) = symmDiff A B :=
    Finset.union_eq_left.mpr
      (fun _ hx => Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hx)))
  have habs' : symmDiff A' B' ∪ (A' \ B') = symmDiff A' B' :=
    Finset.union_eq_left.mpr
      (fun _ hx => Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hx)))
  have hrew : conditionalEntropy Ω (symmDiff A B) (A \ B) -
      conditionalEntropy Ω (symmDiff A' B') (A' \ B') =
      (vonNeumannEntropy Ω (symmDiff A B) - vonNeumannEntropy Ω (symmDiff A' B')) -
        (vonNeumannEntropy Ω (A \ B) - vonNeumannEntropy Ω (A' \ B')) := by
    unfold conditionalEntropy
    rw [habs, habs']
    ring
  rw [hrew]
  have htri := abs_sub
    (vonNeumannEntropy Ω (symmDiff A B) - vonNeumannEntropy Ω (symmDiff A' B'))
    (vonNeumannEntropy Ω (A \ B) - vonNeumannEntropy Ω (A' \ B'))
  have hs := abs_vonNeumannEntropy_symmDiff_sub_le_add_min_colRow_log_bdry_of_properBox₂ Ω hΩ
    A A' B B' S₁ R₁ S₂ R₂ hproperS₁ hproperR₁ hAS₁ hAR₁ hproperS₂ hproperR₂ hBS₂ hBR₂
  have hd := abs_vonNeumannEntropy_sdiff_sub_le_add_min_colRow_log_bdry_of_properBox₂ Ω hΩ
    A A' B B' S₁ R₁ S₂ R₂ hproperS₁ hproperR₁ hAS₁ hAR₁ hproperS₂ hproperR₂ hBS₂ hBR₂
  linarith

theorem abs_mutualInformation_symmDiff_sdiff_sub_le_sum_singleton_sharp
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' : Finset (Vertex L)) :
    |mutualInformation Ω (symmDiff A B) (A \ B) -
        mutualInformation Ω (symmDiff A' B') (A' \ B')| ≤
      (∑ x ∈ symmDiff A A', vonNeumannEntropy Ω {x}) +
        ∑ x ∈ symmDiff B B', vonNeumannEntropy Ω {x} := by
  rw [mutualInformation_symmDiff_sdiff_eq_vonNeumannEntropy_sdiff,
    mutualInformation_symmDiff_sdiff_eq_vonNeumannEntropy_sdiff]
  exact abs_vonNeumannEntropy_sdiff_sub_le_sum_singleton Ω hΩ A A' B B'

theorem abs_mutualInformation_symmDiff_sdiff_sub_le_card_sharp
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' : Finset (Vertex L)) :
    |mutualInformation Ω (symmDiff A B) (A \ B) -
        mutualInformation Ω (symmDiff A' B') (A' \ B')| ≤
      (((symmDiff A A').card : ℝ) + (symmDiff B B').card) * Real.log q := by
  rw [mutualInformation_symmDiff_sdiff_eq_vonNeumannEntropy_sdiff,
    mutualInformation_symmDiff_sdiff_eq_vonNeumannEntropy_sdiff]
  exact abs_vonNeumannEntropy_sdiff_sub_le_card Ω hΩ A A' B B'

set_option linter.style.longLine false in
theorem abs_mutualInformation_symmDiff_sdiff_sub_le_add_min_colRow_log_bdry_of_properBox₂_sharp
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' : Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hAS₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → j ∈ S₁)
    (hAR₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hBS₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → j ∈ S₂)
    (hBR₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → i ∈ R₂) :
    |mutualInformation Ω (symmDiff A B) (A \ B) -
        mutualInformation Ω (symmDiff A' B') (A' \ B')| ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * boundary (symmDiff A A') +
        (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * boundary (symmDiff B B') := by
  rw [mutualInformation_symmDiff_sdiff_eq_vonNeumannEntropy_sdiff,
    mutualInformation_symmDiff_sdiff_eq_vonNeumannEntropy_sdiff]
  exact abs_vonNeumannEntropy_sdiff_sub_le_add_min_colRow_log_bdry_of_properBox₂ Ω hΩ
    A A' B B' S₁ R₁ S₂ R₂ hproperS₁ hproperR₁ hAS₁ hAR₁ hproperS₂ hproperR₂ hBS₂ hBR₂

theorem conditionalMutualInformation_sdiff_left_symmDiff_cond_eq_zero
    {q : ℕ} (Ω : State L q) (A B C : Finset (Vertex L)) :
    conditionalMutualInformation Ω (A \ B) C (symmDiff A B) = 0 :=
  conditionalMutualInformation_subset_left Ω
    (fun _ hx => Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hx)))

theorem conditionalMutualInformation_sdiff_right_symmDiff_cond_eq_zero
    {q : ℕ} (Ω : State L q) (A B C : Finset (Vertex L)) :
    conditionalMutualInformation Ω C (A \ B) (symmDiff A B) = 0 :=
  conditionalMutualInformation_subset_right Ω
    (fun _ hx => Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hx)))

theorem tripartiteInformation_sdiff_left_symmDiff_right_eq_mutualInformation_sdiff_left
    {q : ℕ} (Ω : State L q) (A B C : Finset (Vertex L)) :
    tripartiteInformation Ω (A \ B) C (symmDiff A B) = mutualInformation Ω (A \ B) C := by
  rw [tripartiteInformation_eq_mutualInformation_sub_conditionalMutualInformation,
    conditionalMutualInformation_sdiff_left_symmDiff_cond_eq_zero, sub_zero]

theorem conditionalMutualInformation_symmDiff_right_sdiff_cond_eq_sub_conditionalEntropy
    {q : ℕ} (Ω : State L q) (A B C : Finset (Vertex L)) :
    conditionalMutualInformation Ω C (symmDiff A B) (A \ B) =
      conditionalEntropy Ω C (A \ B) - conditionalEntropy Ω C (symmDiff A B) := by
  unfold conditionalMutualInformation
  have habs : symmDiff A B ∪ (A \ B) = symmDiff A B :=
    Finset.union_eq_left.mpr
      (fun _ hx => Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hx)))
  rw [habs]

theorem conditionalMutualInformation_symmDiff_left_sdiff_cond_eq_sub_conditionalEntropy
    {q : ℕ} (Ω : State L q) (A B C : Finset (Vertex L)) :
    conditionalMutualInformation Ω (symmDiff A B) C (A \ B) =
      conditionalEntropy Ω C (A \ B) - conditionalEntropy Ω C (symmDiff A B) := by
  rw [conditionalMutualInformation_comm,
    conditionalMutualInformation_symmDiff_right_sdiff_cond_eq_sub_conditionalEntropy]

theorem tripartiteInformation_sdiff_symmDiff_right_eq_mutualInformation_sdiff_right
    {q : ℕ} (Ω : State L q) (A B C : Finset (Vertex L)) :
    tripartiteInformation Ω C (A \ B) (symmDiff A B) = mutualInformation Ω C (A \ B) := by
  rw [tripartiteInformation_eq_mutualInformation_sub_conditionalMutualInformation,
    conditionalMutualInformation_sdiff_right_symmDiff_cond_eq_zero, sub_zero]

theorem abs_tripartiteInformation_sdiff_symmDiff_sub_le_sum_singleton_sharp
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' : Finset (Vertex L)) :
    |tripartiteInformation Ω (A \ B) C (symmDiff A B) -
        tripartiteInformation Ω (A' \ B') C' (symmDiff A' B')| ≤
      2 * ((∑ x ∈ symmDiff A A', vonNeumannEntropy Ω {x}) +
        (∑ x ∈ symmDiff B B', vonNeumannEntropy Ω {x}) +
        ∑ x ∈ symmDiff C C', vonNeumannEntropy Ω {x}) := by
  rw [tripartiteInformation_sdiff_left_symmDiff_right_eq_mutualInformation_sdiff_left,
    tripartiteInformation_sdiff_left_symmDiff_right_eq_mutualInformation_sdiff_left]
  exact abs_mutualInformation_sdiff_left_sub_le_sum_singleton Ω hΩ A A' B B' C C'

theorem abs_tripartiteInformation_sdiff_symmDiff_sub_le_card_sharp
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' : Finset (Vertex L)) :
    |tripartiteInformation Ω (A \ B) C (symmDiff A B) -
        tripartiteInformation Ω (A' \ B') C' (symmDiff A' B')| ≤
      2 * (((symmDiff A A').card : ℝ) + (symmDiff B B').card +
        (symmDiff C C').card) * Real.log q := by
  rw [tripartiteInformation_sdiff_left_symmDiff_right_eq_mutualInformation_sdiff_left,
    tripartiteInformation_sdiff_left_symmDiff_right_eq_mutualInformation_sdiff_left]
  exact abs_mutualInformation_sdiff_left_sub_le_card Ω hΩ A A' B B' C C'

set_option linter.style.longLine false in
theorem abs_tripartiteInformation_sdiff_symmDiff_sub_le_add_two_min_colRow_log_bdry_of_properBox₃_sharp
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' : Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hAS₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → j ∈ S₁)
    (hAR₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hBS₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → j ∈ S₂)
    (hBR₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hCS₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → j ∈ S₃)
    (hCR₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → i ∈ R₃) :
    |tripartiteInformation Ω (A \ B) C (symmDiff A B) -
        tripartiteInformation Ω (A' \ B') C' (symmDiff A' B')| ≤
      (2 * min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * boundary (symmDiff A A') +
        (2 * min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * boundary (symmDiff B B') +
        (2 * min (S₃.card : ℝ) (R₃.card : ℝ) * Real.log q) * boundary (symmDiff C C') := by
  rw [tripartiteInformation_sdiff_left_symmDiff_right_eq_mutualInformation_sdiff_left,
    tripartiteInformation_sdiff_left_symmDiff_right_eq_mutualInformation_sdiff_left]
  exact abs_mutualInformation_sdiff_left_sub_le_add_two_min_colRow_log_bdry_of_properBox₃ Ω hΩ
    A A' B B' C C' S₁ R₁ S₂ R₂ S₃ R₃
    hproperS₁ hproperR₁ hAS₁ hAR₁ hproperS₂ hproperR₂ hBS₂ hBR₂ hproperS₃ hproperR₃ hCS₃ hCR₃

theorem tripartiteInformation_symmDiff_sdiff_right_eq_mutualInformation_sdiff_right
    {q : ℕ} (Ω : State L q) (A B C : Finset (Vertex L)) :
    tripartiteInformation Ω C (symmDiff A B) (A \ B) = mutualInformation Ω C (A \ B) := by
  unfold tripartiteInformation
  have habs : symmDiff A B ∪ (A \ B) = symmDiff A B :=
    Finset.union_eq_left.mpr
      (fun _ hx => Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hx)))
  rw [habs]
  ring

theorem abs_conditionalMutualInformation_symmDiff_left_sub_le_sum_singleton
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' D D' : Finset (Vertex L)) :
    |conditionalMutualInformation Ω (symmDiff A B) C D -
        conditionalMutualInformation Ω (symmDiff A' B') C' D'| ≤
      2 * ((∑ x ∈ symmDiff A A', vonNeumannEntropy Ω {x}) +
        (∑ x ∈ symmDiff B B', vonNeumannEntropy Ω {x}) +
        (∑ x ∈ symmDiff C C', vonNeumannEntropy Ω {x}) +
        ∑ x ∈ symmDiff D D', vonNeumannEntropy Ω {x}) :=
  abs_conditionalMutualInformation_three_sub_le_of_sum_singleton_le Ω hΩ
    (symmDiff A B) (symmDiff A' B') C C' D D' _ _ _
    (sum_singleton_symmDiff_symmDiff_le Ω hΩ A A' B B') le_rfl le_rfl

theorem abs_conditionalMutualInformation_symmDiff_left_sub_le_card
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' D D' : Finset (Vertex L)) :
    |conditionalMutualInformation Ω (symmDiff A B) C D -
        conditionalMutualInformation Ω (symmDiff A' B') C' D'| ≤
      2 * (((symmDiff A A').card : ℝ) + (symmDiff B B').card +
        (symmDiff C C').card + (symmDiff D D').card) * Real.log q :=
  abs_conditionalMutualInformation_three_sub_le_of_card_le Ω hΩ
    (symmDiff A B) (symmDiff A' B') C C' D D' _ _ _
    (card_symmDiff_symmDiff_le_real A A' B B') le_rfl le_rfl

set_option linter.style.longLine false in
theorem abs_conditionalMutualInformation_symmDiff_left_sub_le_add_two_min_colRow_log_bdry_of_properBox₄
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' D D' : Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ S₄ R₄ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hAS₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → j ∈ S₁)
    (hAR₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hBS₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → j ∈ S₂)
    (hBR₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hCS₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → j ∈ S₃)
    (hCR₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → i ∈ R₃)
    (hproperS₄ : ∃ j₀ : Fin L, j₀ ∉ S₄) (hproperR₄ : ∃ i₀ : Fin L, i₀ ∉ R₄)
    (hDS₄ : ∀ i j : Fin L, (i, j) ∈ symmDiff D D' → j ∈ S₄)
    (hDR₄ : ∀ i j : Fin L, (i, j) ∈ symmDiff D D' → i ∈ R₄) :
    |conditionalMutualInformation Ω (symmDiff A B) C D -
        conditionalMutualInformation Ω (symmDiff A' B') C' D'| ≤
      (2 * min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * boundary (symmDiff A A') +
        (2 * min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * boundary (symmDiff B B') +
        (2 * min (S₃.card : ℝ) (R₃.card : ℝ) * Real.log q) * boundary (symmDiff C C') +
        (2 * min (S₄.card : ℝ) (R₄.card : ℝ) * Real.log q) * boundary (symmDiff D D') := by
  have h0 := abs_conditionalMutualInformation_three_sub_le_of_card_le Ω hΩ
    (symmDiff A B) (symmDiff A' B') C C' D D' _ _ _
    (card_symmDiff_symmDiff_le_add_min_colRow_mul_bdry_of_properBox₂ A A' B B' S₁ R₁ S₂ R₂
      hproperS₁ hproperR₁ hAS₁ hAR₁ hproperS₂ hproperR₂ hBS₂ hBR₂)
    (card_le_min_colSupport_rowSupport_mul_boundary_of_properBox
      (symmDiff C C') S₃ R₃ hproperS₃ hproperR₃ hCS₃ hCR₃)
    (card_le_min_colSupport_rowSupport_mul_boundary_of_properBox
      (symmDiff D D') S₄ R₄ hproperS₄ hproperR₄ hDS₄ hDR₄)
  linarith

theorem abs_conditionalMutualInformation_sdiff_left_sub_le_sum_singleton
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' D D' : Finset (Vertex L)) :
    |conditionalMutualInformation Ω (A \ B) C D -
        conditionalMutualInformation Ω (A' \ B') C' D'| ≤
      2 * ((∑ x ∈ symmDiff A A', vonNeumannEntropy Ω {x}) +
        (∑ x ∈ symmDiff B B', vonNeumannEntropy Ω {x}) +
        (∑ x ∈ symmDiff C C', vonNeumannEntropy Ω {x}) +
        ∑ x ∈ symmDiff D D', vonNeumannEntropy Ω {x}) :=
  abs_conditionalMutualInformation_three_sub_le_of_sum_singleton_le Ω hΩ
    (A \ B) (A' \ B') C C' D D' _ _ _
    (sum_singleton_symmDiff_sdiff_le Ω hΩ A A' B B') le_rfl le_rfl

theorem abs_conditionalMutualInformation_sdiff_left_sub_le_card
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' D D' : Finset (Vertex L)) :
    |conditionalMutualInformation Ω (A \ B) C D -
        conditionalMutualInformation Ω (A' \ B') C' D'| ≤
      2 * (((symmDiff A A').card : ℝ) + (symmDiff B B').card +
        (symmDiff C C').card + (symmDiff D D').card) * Real.log q :=
  abs_conditionalMutualInformation_three_sub_le_of_card_le Ω hΩ
    (A \ B) (A' \ B') C C' D D' _ _ _
    (card_symmDiff_sdiff_le_real A A' B B') le_rfl le_rfl

set_option linter.style.longLine false in
theorem abs_conditionalMutualInformation_sdiff_left_sub_le_add_two_min_colRow_log_bdry_of_properBox₄
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' D D' : Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ S₄ R₄ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hAS₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → j ∈ S₁)
    (hAR₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hBS₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → j ∈ S₂)
    (hBR₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hCS₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → j ∈ S₃)
    (hCR₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → i ∈ R₃)
    (hproperS₄ : ∃ j₀ : Fin L, j₀ ∉ S₄) (hproperR₄ : ∃ i₀ : Fin L, i₀ ∉ R₄)
    (hDS₄ : ∀ i j : Fin L, (i, j) ∈ symmDiff D D' → j ∈ S₄)
    (hDR₄ : ∀ i j : Fin L, (i, j) ∈ symmDiff D D' → i ∈ R₄) :
    |conditionalMutualInformation Ω (A \ B) C D -
        conditionalMutualInformation Ω (A' \ B') C' D'| ≤
      (2 * min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * boundary (symmDiff A A') +
        (2 * min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * boundary (symmDiff B B') +
        (2 * min (S₃.card : ℝ) (R₃.card : ℝ) * Real.log q) * boundary (symmDiff C C') +
        (2 * min (S₄.card : ℝ) (R₄.card : ℝ) * Real.log q) * boundary (symmDiff D D') := by
  have h0 := abs_conditionalMutualInformation_three_sub_le_of_card_le Ω hΩ
    (A \ B) (A' \ B') C C' D D' _ _ _
    (card_symmDiff_sdiff_le_add_min_colRow_mul_bdry_of_properBox₂ A A' B B' S₁ R₁ S₂ R₂
      hproperS₁ hproperR₁ hAS₁ hAR₁ hproperS₂ hproperR₂ hBS₂ hBR₂)
    (card_le_min_colSupport_rowSupport_mul_boundary_of_properBox
      (symmDiff C C') S₃ R₃ hproperS₃ hproperR₃ hCS₃ hCR₃)
    (card_le_min_colSupport_rowSupport_mul_boundary_of_properBox
      (symmDiff D D') S₄ R₄ hproperS₄ hproperR₄ hDS₄ hDR₄)
  linarith

theorem abs_conditionalMutualInformation_symmDiff_cond_sub_le_sum_singleton
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' D D' : Finset (Vertex L)) :
    |conditionalMutualInformation Ω A B (symmDiff C D) -
        conditionalMutualInformation Ω A' B' (symmDiff C' D')| ≤
      2 * ((∑ x ∈ symmDiff A A', vonNeumannEntropy Ω {x}) +
        (∑ x ∈ symmDiff B B', vonNeumannEntropy Ω {x}) +
        (∑ x ∈ symmDiff C C', vonNeumannEntropy Ω {x}) +
        ∑ x ∈ symmDiff D D', vonNeumannEntropy Ω {x}) := by
  have h0 := abs_conditionalMutualInformation_three_sub_le_of_sum_singleton_le Ω hΩ
    A A' B B' (symmDiff C D) (symmDiff C' D') _ _ _
    le_rfl le_rfl (sum_singleton_symmDiff_symmDiff_le Ω hΩ C C' D D')
  linarith

theorem abs_conditionalMutualInformation_symmDiff_cond_sub_le_card
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' D D' : Finset (Vertex L)) :
    |conditionalMutualInformation Ω A B (symmDiff C D) -
        conditionalMutualInformation Ω A' B' (symmDiff C' D')| ≤
      2 * (((symmDiff A A').card : ℝ) + (symmDiff B B').card +
        (symmDiff C C').card + (symmDiff D D').card) * Real.log q := by
  have h0 := abs_conditionalMutualInformation_three_sub_le_of_card_le Ω hΩ
    A A' B B' (symmDiff C D) (symmDiff C' D') _ _ _
    le_rfl le_rfl (card_symmDiff_symmDiff_le_real C C' D D')
  linarith

set_option linter.style.longLine false in
theorem abs_conditionalMutualInformation_symmDiff_cond_sub_le_add_two_min_colRow_log_bdry_of_properBox₄
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' D D' : Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ S₄ R₄ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hAS₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → j ∈ S₁)
    (hAR₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hBS₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → j ∈ S₂)
    (hBR₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hCS₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → j ∈ S₃)
    (hCR₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → i ∈ R₃)
    (hproperS₄ : ∃ j₀ : Fin L, j₀ ∉ S₄) (hproperR₄ : ∃ i₀ : Fin L, i₀ ∉ R₄)
    (hDS₄ : ∀ i j : Fin L, (i, j) ∈ symmDiff D D' → j ∈ S₄)
    (hDR₄ : ∀ i j : Fin L, (i, j) ∈ symmDiff D D' → i ∈ R₄) :
    |conditionalMutualInformation Ω A B (symmDiff C D) -
        conditionalMutualInformation Ω A' B' (symmDiff C' D')| ≤
      (2 * min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * boundary (symmDiff A A') +
        (2 * min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * boundary (symmDiff B B') +
        (2 * min (S₃.card : ℝ) (R₃.card : ℝ) * Real.log q) * boundary (symmDiff C C') +
        (2 * min (S₄.card : ℝ) (R₄.card : ℝ) * Real.log q) * boundary (symmDiff D D') := by
  have h0 := abs_conditionalMutualInformation_three_sub_le_of_card_le Ω hΩ
    A A' B B' (symmDiff C D) (symmDiff C' D') _ _ _
    (card_le_min_colSupport_rowSupport_mul_boundary_of_properBox
      (symmDiff A A') S₁ R₁ hproperS₁ hproperR₁ hAS₁ hAR₁)
    (card_le_min_colSupport_rowSupport_mul_boundary_of_properBox
      (symmDiff B B') S₂ R₂ hproperS₂ hproperR₂ hBS₂ hBR₂)
    (card_symmDiff_symmDiff_le_add_min_colRow_mul_bdry_of_properBox₂ C C' D D' S₃ R₃ S₄ R₄
      hproperS₃ hproperR₃ hCS₃ hCR₃ hproperS₄ hproperR₄ hDS₄ hDR₄)
  linarith

theorem abs_conditionalMutualInformation_sdiff_cond_sub_le_sum_singleton
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' D D' : Finset (Vertex L)) :
    |conditionalMutualInformation Ω A B (C \ D) -
        conditionalMutualInformation Ω A' B' (C' \ D')| ≤
      2 * ((∑ x ∈ symmDiff A A', vonNeumannEntropy Ω {x}) +
        (∑ x ∈ symmDiff B B', vonNeumannEntropy Ω {x}) +
        (∑ x ∈ symmDiff C C', vonNeumannEntropy Ω {x}) +
        ∑ x ∈ symmDiff D D', vonNeumannEntropy Ω {x}) := by
  have h0 := abs_conditionalMutualInformation_three_sub_le_of_sum_singleton_le Ω hΩ
    A A' B B' (C \ D) (C' \ D') _ _ _
    le_rfl le_rfl (sum_singleton_symmDiff_sdiff_le Ω hΩ C C' D D')
  linarith

theorem abs_conditionalMutualInformation_sdiff_cond_sub_le_card
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' D D' : Finset (Vertex L)) :
    |conditionalMutualInformation Ω A B (C \ D) -
        conditionalMutualInformation Ω A' B' (C' \ D')| ≤
      2 * (((symmDiff A A').card : ℝ) + (symmDiff B B').card +
        (symmDiff C C').card + (symmDiff D D').card) * Real.log q := by
  have h0 := abs_conditionalMutualInformation_three_sub_le_of_card_le Ω hΩ
    A A' B B' (C \ D) (C' \ D') _ _ _
    le_rfl le_rfl (card_symmDiff_sdiff_le_real C C' D D')
  linarith

set_option linter.style.longLine false in
theorem abs_conditionalMutualInformation_sdiff_cond_sub_le_add_two_min_colRow_log_bdry_of_properBox₄
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' D D' : Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ S₄ R₄ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hAS₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → j ∈ S₁)
    (hAR₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hBS₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → j ∈ S₂)
    (hBR₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hCS₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → j ∈ S₃)
    (hCR₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → i ∈ R₃)
    (hproperS₄ : ∃ j₀ : Fin L, j₀ ∉ S₄) (hproperR₄ : ∃ i₀ : Fin L, i₀ ∉ R₄)
    (hDS₄ : ∀ i j : Fin L, (i, j) ∈ symmDiff D D' → j ∈ S₄)
    (hDR₄ : ∀ i j : Fin L, (i, j) ∈ symmDiff D D' → i ∈ R₄) :
    |conditionalMutualInformation Ω A B (C \ D) -
        conditionalMutualInformation Ω A' B' (C' \ D')| ≤
      (2 * min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * boundary (symmDiff A A') +
        (2 * min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * boundary (symmDiff B B') +
        (2 * min (S₃.card : ℝ) (R₃.card : ℝ) * Real.log q) * boundary (symmDiff C C') +
        (2 * min (S₄.card : ℝ) (R₄.card : ℝ) * Real.log q) * boundary (symmDiff D D') := by
  have h0 := abs_conditionalMutualInformation_three_sub_le_of_card_le Ω hΩ
    A A' B B' (C \ D) (C' \ D') _ _ _
    (card_le_min_colSupport_rowSupport_mul_boundary_of_properBox
      (symmDiff A A') S₁ R₁ hproperS₁ hproperR₁ hAS₁ hAR₁)
    (card_le_min_colSupport_rowSupport_mul_boundary_of_properBox
      (symmDiff B B') S₂ R₂ hproperS₂ hproperR₂ hBS₂ hBR₂)
    (card_symmDiff_sdiff_le_add_min_colRow_mul_bdry_of_properBox₂ C C' D D' S₃ R₃ S₄ R₄
      hproperS₃ hproperR₃ hCS₃ hCR₃ hproperS₄ hproperR₄ hDS₄ hDR₄)
  linarith

theorem abs_tripartiteInformation_symmDiff_left_sub_le_sum_singleton
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' D D' : Finset (Vertex L)) :
    |tripartiteInformation Ω (symmDiff A B) C D -
        tripartiteInformation Ω (symmDiff A' B') C' D'| ≤
      2 * ((∑ x ∈ symmDiff A A', vonNeumannEntropy Ω {x}) +
        (∑ x ∈ symmDiff B B', vonNeumannEntropy Ω {x}) +
        (∑ x ∈ symmDiff C C', vonNeumannEntropy Ω {x}) +
        ∑ x ∈ symmDiff D D', vonNeumannEntropy Ω {x}) :=
  abs_tripartiteInformation_three_sub_le_of_sum_singleton_le Ω hΩ
    (symmDiff A B) (symmDiff A' B') C C' D D' _ _ _
    (sum_singleton_symmDiff_symmDiff_le Ω hΩ A A' B B') le_rfl le_rfl

theorem abs_tripartiteInformation_symmDiff_left_sub_le_card
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' D D' : Finset (Vertex L)) :
    |tripartiteInformation Ω (symmDiff A B) C D -
        tripartiteInformation Ω (symmDiff A' B') C' D'| ≤
      2 * (((symmDiff A A').card : ℝ) + (symmDiff B B').card +
        (symmDiff C C').card + (symmDiff D D').card) * Real.log q :=
  abs_tripartiteInformation_three_sub_le_of_card_le Ω hΩ
    (symmDiff A B) (symmDiff A' B') C C' D D' _ _ _
    (card_symmDiff_symmDiff_le_real A A' B B') le_rfl le_rfl

set_option linter.style.longLine false in
theorem abs_tripartiteInformation_symmDiff_left_sub_le_add_two_min_colRow_log_bdry_of_properBox₄
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' D D' : Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ S₄ R₄ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hAS₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → j ∈ S₁)
    (hAR₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hBS₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → j ∈ S₂)
    (hBR₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hCS₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → j ∈ S₃)
    (hCR₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → i ∈ R₃)
    (hproperS₄ : ∃ j₀ : Fin L, j₀ ∉ S₄) (hproperR₄ : ∃ i₀ : Fin L, i₀ ∉ R₄)
    (hDS₄ : ∀ i j : Fin L, (i, j) ∈ symmDiff D D' → j ∈ S₄)
    (hDR₄ : ∀ i j : Fin L, (i, j) ∈ symmDiff D D' → i ∈ R₄) :
    |tripartiteInformation Ω (symmDiff A B) C D -
        tripartiteInformation Ω (symmDiff A' B') C' D'| ≤
      (2 * min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * boundary (symmDiff A A') +
        (2 * min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * boundary (symmDiff B B') +
        (2 * min (S₃.card : ℝ) (R₃.card : ℝ) * Real.log q) * boundary (symmDiff C C') +
        (2 * min (S₄.card : ℝ) (R₄.card : ℝ) * Real.log q) * boundary (symmDiff D D') := by
  have h0 := abs_tripartiteInformation_three_sub_le_of_card_le Ω hΩ
    (symmDiff A B) (symmDiff A' B') C C' D D' _ _ _
    (card_symmDiff_symmDiff_le_add_min_colRow_mul_bdry_of_properBox₂ A A' B B' S₁ R₁ S₂ R₂
      hproperS₁ hproperR₁ hAS₁ hAR₁ hproperS₂ hproperR₂ hBS₂ hBR₂)
    (card_le_min_colSupport_rowSupport_mul_boundary_of_properBox
      (symmDiff C C') S₃ R₃ hproperS₃ hproperR₃ hCS₃ hCR₃)
    (card_le_min_colSupport_rowSupport_mul_boundary_of_properBox
      (symmDiff D D') S₄ R₄ hproperS₄ hproperR₄ hDS₄ hDR₄)
  linarith

theorem abs_tripartiteInformation_sdiff_left_sub_le_sum_singleton
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' D D' : Finset (Vertex L)) :
    |tripartiteInformation Ω (A \ B) C D -
        tripartiteInformation Ω (A' \ B') C' D'| ≤
      2 * ((∑ x ∈ symmDiff A A', vonNeumannEntropy Ω {x}) +
        (∑ x ∈ symmDiff B B', vonNeumannEntropy Ω {x}) +
        (∑ x ∈ symmDiff C C', vonNeumannEntropy Ω {x}) +
        ∑ x ∈ symmDiff D D', vonNeumannEntropy Ω {x}) :=
  abs_tripartiteInformation_three_sub_le_of_sum_singleton_le Ω hΩ
    (A \ B) (A' \ B') C C' D D' _ _ _
    (sum_singleton_symmDiff_sdiff_le Ω hΩ A A' B B') le_rfl le_rfl

theorem abs_tripartiteInformation_sdiff_left_sub_le_card
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' D D' : Finset (Vertex L)) :
    |tripartiteInformation Ω (A \ B) C D -
        tripartiteInformation Ω (A' \ B') C' D'| ≤
      2 * (((symmDiff A A').card : ℝ) + (symmDiff B B').card +
        (symmDiff C C').card + (symmDiff D D').card) * Real.log q :=
  abs_tripartiteInformation_three_sub_le_of_card_le Ω hΩ
    (A \ B) (A' \ B') C C' D D' _ _ _
    (card_symmDiff_sdiff_le_real A A' B B') le_rfl le_rfl

set_option linter.style.longLine false in
theorem abs_tripartiteInformation_sdiff_left_sub_le_add_two_min_colRow_log_bdry_of_properBox₄
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' D D' : Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ S₄ R₄ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hAS₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → j ∈ S₁)
    (hAR₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hBS₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → j ∈ S₂)
    (hBR₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hCS₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → j ∈ S₃)
    (hCR₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → i ∈ R₃)
    (hproperS₄ : ∃ j₀ : Fin L, j₀ ∉ S₄) (hproperR₄ : ∃ i₀ : Fin L, i₀ ∉ R₄)
    (hDS₄ : ∀ i j : Fin L, (i, j) ∈ symmDiff D D' → j ∈ S₄)
    (hDR₄ : ∀ i j : Fin L, (i, j) ∈ symmDiff D D' → i ∈ R₄) :
    |tripartiteInformation Ω (A \ B) C D -
        tripartiteInformation Ω (A' \ B') C' D'| ≤
      (2 * min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * boundary (symmDiff A A') +
        (2 * min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * boundary (symmDiff B B') +
        (2 * min (S₃.card : ℝ) (R₃.card : ℝ) * Real.log q) * boundary (symmDiff C C') +
        (2 * min (S₄.card : ℝ) (R₄.card : ℝ) * Real.log q) * boundary (symmDiff D D') := by
  have h0 := abs_tripartiteInformation_three_sub_le_of_card_le Ω hΩ
    (A \ B) (A' \ B') C C' D D' _ _ _
    (card_symmDiff_sdiff_le_add_min_colRow_mul_bdry_of_properBox₂ A A' B B' S₁ R₁ S₂ R₂
      hproperS₁ hproperR₁ hAS₁ hAR₁ hproperS₂ hproperR₂ hBS₂ hBR₂)
    (card_le_min_colSupport_rowSupport_mul_boundary_of_properBox
      (symmDiff C C') S₃ R₃ hproperS₃ hproperR₃ hCS₃ hCR₃)
    (card_le_min_colSupport_rowSupport_mul_boundary_of_properBox
      (symmDiff D D') S₄ R₄ hproperS₄ hproperR₄ hDS₄ hDR₄)
  linarith

theorem abs_conditionalMutualInformation_symmDiff_left_sdiff_cond_sub_le_sum_singleton
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' : Finset (Vertex L)) :
    |conditionalMutualInformation Ω (symmDiff A B) C (A \ B) -
        conditionalMutualInformation Ω (symmDiff A' B') C' (A' \ B')| ≤
      4 * ((∑ x ∈ symmDiff A A', vonNeumannEntropy Ω {x}) +
        ∑ x ∈ symmDiff B B', vonNeumannEntropy Ω {x}) +
        2 * ∑ x ∈ symmDiff C C', vonNeumannEntropy Ω {x} := by
  have h0 := abs_conditionalMutualInformation_three_sub_le_of_sum_singleton_le Ω hΩ
    (symmDiff A B) (symmDiff A' B') C C' (A \ B) (A' \ B') _ _ _
    (sum_singleton_symmDiff_symmDiff_le Ω hΩ A A' B B') le_rfl
    (sum_singleton_symmDiff_sdiff_le Ω hΩ A A' B B')
  linarith

theorem abs_conditionalMutualInformation_symmDiff_left_sdiff_cond_sub_le_card
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' : Finset (Vertex L)) :
    |conditionalMutualInformation Ω (symmDiff A B) C (A \ B) -
        conditionalMutualInformation Ω (symmDiff A' B') C' (A' \ B')| ≤
      (4 * (((symmDiff A A').card : ℝ) + (symmDiff B B').card) +
        2 * (symmDiff C C').card) * Real.log q := by
  have h0 := abs_conditionalMutualInformation_three_sub_le_of_card_le Ω hΩ
    (symmDiff A B) (symmDiff A' B') C C' (A \ B) (A' \ B') _ _ _
    (card_symmDiff_symmDiff_le_real A A' B B') le_rfl
    (card_symmDiff_sdiff_le_real A A' B B')
  linarith

set_option linter.style.longLine false in
theorem abs_conditionalMutualInformation_symmDiff_left_sdiff_cond_sub_le_add_four_two_min_colRow_log_bdry_of_properBox₃
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' : Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hAS₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → j ∈ S₁)
    (hAR₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hBS₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → j ∈ S₂)
    (hBR₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hCS₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → j ∈ S₃)
    (hCR₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → i ∈ R₃) :
    |conditionalMutualInformation Ω (symmDiff A B) C (A \ B) -
        conditionalMutualInformation Ω (symmDiff A' B') C' (A' \ B')| ≤
      (4 * min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * boundary (symmDiff A A') +
        (4 * min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * boundary (symmDiff B B') +
        (2 * min (S₃.card : ℝ) (R₃.card : ℝ) * Real.log q) * boundary (symmDiff C C') := by
  have h0 := abs_conditionalMutualInformation_three_sub_le_of_card_le Ω hΩ
    (symmDiff A B) (symmDiff A' B') C C' (A \ B) (A' \ B') _ _ _
    (card_symmDiff_symmDiff_le_add_min_colRow_mul_bdry_of_properBox₂ A A' B B' S₁ R₁ S₂ R₂
      hproperS₁ hproperR₁ hAS₁ hAR₁ hproperS₂ hproperR₂ hBS₂ hBR₂)
    (card_le_min_colSupport_rowSupport_mul_boundary_of_properBox
      (symmDiff C C') S₃ R₃ hproperS₃ hproperR₃ hCS₃ hCR₃)
    (card_symmDiff_sdiff_le_add_min_colRow_mul_bdry_of_properBox₂ A A' B B' S₁ R₁ S₂ R₂
      hproperS₁ hproperR₁ hAS₁ hAR₁ hproperS₂ hproperR₂ hBS₂ hBR₂)
  linarith

theorem abs_tripartiteInformation_symmDiff_sdiff_left_sub_le_sum_singleton
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' : Finset (Vertex L)) :
    |tripartiteInformation Ω (symmDiff A B) (A \ B) C -
        tripartiteInformation Ω (symmDiff A' B') (A' \ B') C'| ≤
      4 * ((∑ x ∈ symmDiff A A', vonNeumannEntropy Ω {x}) +
        ∑ x ∈ symmDiff B B', vonNeumannEntropy Ω {x}) +
        2 * ∑ x ∈ symmDiff C C', vonNeumannEntropy Ω {x} := by
  have h0 := abs_tripartiteInformation_three_sub_le_of_sum_singleton_le Ω hΩ
    (symmDiff A B) (symmDiff A' B') (A \ B) (A' \ B') C C' _ _ _
    (sum_singleton_symmDiff_symmDiff_le Ω hΩ A A' B B')
    (sum_singleton_symmDiff_sdiff_le Ω hΩ A A' B B') le_rfl
  linarith

theorem abs_tripartiteInformation_symmDiff_sdiff_left_sub_le_card
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' : Finset (Vertex L)) :
    |tripartiteInformation Ω (symmDiff A B) (A \ B) C -
        tripartiteInformation Ω (symmDiff A' B') (A' \ B') C'| ≤
      (4 * (((symmDiff A A').card : ℝ) + (symmDiff B B').card) +
        2 * (symmDiff C C').card) * Real.log q := by
  have h0 := abs_tripartiteInformation_three_sub_le_of_card_le Ω hΩ
    (symmDiff A B) (symmDiff A' B') (A \ B) (A' \ B') C C' _ _ _
    (card_symmDiff_symmDiff_le_real A A' B B')
    (card_symmDiff_sdiff_le_real A A' B B') le_rfl
  linarith

set_option linter.style.longLine false in
theorem abs_tripartiteInformation_symmDiff_sdiff_left_sub_le_add_four_two_min_colRow_log_bdry_of_properBox₃
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A A' B B' C C' : Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hAS₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → j ∈ S₁)
    (hAR₁ : ∀ i j : Fin L, (i, j) ∈ symmDiff A A' → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hBS₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → j ∈ S₂)
    (hBR₂ : ∀ i j : Fin L, (i, j) ∈ symmDiff B B' → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hCS₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → j ∈ S₃)
    (hCR₃ : ∀ i j : Fin L, (i, j) ∈ symmDiff C C' → i ∈ R₃) :
    |tripartiteInformation Ω (symmDiff A B) (A \ B) C -
        tripartiteInformation Ω (symmDiff A' B') (A' \ B') C'| ≤
      (4 * min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * boundary (symmDiff A A') +
        (4 * min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * boundary (symmDiff B B') +
        (2 * min (S₃.card : ℝ) (R₃.card : ℝ) * Real.log q) * boundary (symmDiff C C') := by
  have h0 := abs_tripartiteInformation_three_sub_le_of_card_le Ω hΩ
    (symmDiff A B) (symmDiff A' B') (A \ B) (A' \ B') C C' _ _ _
    (card_symmDiff_symmDiff_le_add_min_colRow_mul_bdry_of_properBox₂ A A' B B' S₁ R₁ S₂ R₂
      hproperS₁ hproperR₁ hAS₁ hAR₁ hproperS₂ hproperR₂ hBS₂ hBR₂)
    (card_symmDiff_sdiff_le_add_min_colRow_mul_bdry_of_properBox₂ A A' B B' S₁ R₁ S₂ R₂
      hproperS₁ hproperR₁ hAS₁ hAR₁ hproperS₂ hproperR₂ hBS₂ hBR₂)
    (card_le_min_colSupport_rowSupport_mul_boundary_of_properBox
      (symmDiff C C') S₃ R₃ hproperS₃ hproperR₃ hCS₃ hCR₃)
  linarith

set_option linter.style.longLine false in
example :
    |vonNeumannEntropy bellGridState
          (symmDiff (∅ : Finset (Vertex 2)) (∅ : Finset (Vertex 2))) -
        vonNeumannEntropy bellGridState
          (symmDiff ({(0, 1)} : Finset (Vertex 2)) (∅ : Finset (Vertex 2)))| =
        Real.log 2 ∧
      |vonNeumannEntropy bellGridState
          (symmDiff (∅ : Finset (Vertex 2)) (∅ : Finset (Vertex 2))) -
        vonNeumannEntropy bellGridState
          (symmDiff ({(0, 1)} : Finset (Vertex 2)) (∅ : Finset (Vertex 2)))| ≤
      (min (({1} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ) *
          Real.log (2 : ℕ)) *
        boundary (symmDiff (∅ : Finset (Vertex 2)) ({(0, 1)} : Finset (Vertex 2))) +
      (min (({0} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ) *
          Real.log (2 : ℕ)) *
        boundary (symmDiff (∅ : Finset (Vertex 2)) (∅ : Finset (Vertex 2))) := by
  refine ⟨?_,
    abs_vonNeumannEntropy_symmDiff_sub_le_add_min_colRow_log_bdry_of_properBox₂
      bellGridState bellGridState_norm
      (∅ : Finset (Vertex 2)) ({(0, 1)} : Finset (Vertex 2))
      (∅ : Finset (Vertex 2)) (∅ : Finset (Vertex 2))
      ({1} : Finset (Fin 2)) ({0} : Finset (Fin 2))
      ({0} : Finset (Fin 2)) ({0} : Finset (Fin 2))
      ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)
      ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)⟩
  have hs : symmDiff (∅ : Finset (Vertex 2)) (∅ : Finset (Vertex 2)) = ∅ := by decide
  have hs' : symmDiff ({(0, 1)} : Finset (Vertex 2)) (∅ : Finset (Vertex 2)) =
      {(0, 1)} := by decide
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [hs, hs', vonNeumannEntropy_empty bellGridState bellGridState_norm,
    bellGridState_entropy, zero_sub, abs_neg, abs_of_pos hlog]

set_option linter.style.longLine false in
example :
    |conditionalEntropy bellGridState
          (symmDiff (∅ : Finset (Vertex 2)) (∅ : Finset (Vertex 2)))
          ((∅ : Finset (Vertex 2)) \ (∅ : Finset (Vertex 2))) -
        conditionalEntropy bellGridState
          (symmDiff (∅ : Finset (Vertex 2)) ({(0, 1)} : Finset (Vertex 2)))
          ((∅ : Finset (Vertex 2)) \ ({(0, 1)} : Finset (Vertex 2)))| =
        Real.log 2 ∧
      |conditionalEntropy bellGridState
          (symmDiff (∅ : Finset (Vertex 2)) (∅ : Finset (Vertex 2)))
          ((∅ : Finset (Vertex 2)) \ (∅ : Finset (Vertex 2))) -
        conditionalEntropy bellGridState
          (symmDiff (∅ : Finset (Vertex 2)) ({(0, 1)} : Finset (Vertex 2)))
          ((∅ : Finset (Vertex 2)) \ ({(0, 1)} : Finset (Vertex 2)))| ≤
      (3 * min (({0} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ) *
          Real.log (2 : ℕ)) *
        boundary (symmDiff (∅ : Finset (Vertex 2)) (∅ : Finset (Vertex 2))) +
      (3 * min (({1} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ) *
          Real.log (2 : ℕ)) *
        boundary (symmDiff (∅ : Finset (Vertex 2)) ({(0, 1)} : Finset (Vertex 2))) := by
  refine ⟨?_,
    abs_conditionalEntropy_symmDiff_sdiff_sub_le_add_three_min_colRow_log_bdry_of_properBox₂
      bellGridState bellGridState_norm
      (∅ : Finset (Vertex 2)) (∅ : Finset (Vertex 2))
      (∅ : Finset (Vertex 2)) ({(0, 1)} : Finset (Vertex 2))
      ({0} : Finset (Fin 2)) ({0} : Finset (Fin 2))
      ({1} : Finset (Fin 2)) ({0} : Finset (Fin 2))
      ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)
      ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)⟩
  have hs : symmDiff (∅ : Finset (Vertex 2)) (∅ : Finset (Vertex 2)) = ∅ := by decide
  have hs' : symmDiff (∅ : Finset (Vertex 2)) ({(0, 1)} : Finset (Vertex 2)) =
      {(0, 1)} := by decide
  have hd : (∅ : Finset (Vertex 2)) \ (∅ : Finset (Vertex 2)) = ∅ := by decide
  have hd' : (∅ : Finset (Vertex 2)) \ ({(0, 1)} : Finset (Vertex 2)) = ∅ := by decide
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [hs, hs', hd, hd', conditionalEntropy_empty_left,
    conditionalEntropy_empty_right bellGridState bellGridState_norm,
    bellGridState_entropy, zero_sub, abs_neg, abs_of_pos hlog]

set_option linter.style.longLine false in
example :
    |mutualInformation bellGridState
          (symmDiff (∅ : Finset (Vertex 2)) (∅ : Finset (Vertex 2)))
          (Finset.univ : Finset (Vertex 2)) -
        mutualInformation bellGridState
          (symmDiff ({(0, 1)} : Finset (Vertex 2)) (∅ : Finset (Vertex 2)))
          ({(0, 1)} : Finset (Vertex 2))ᶜ| =
        2 * Real.log 2 ∧
      |mutualInformation bellGridState
          (symmDiff (∅ : Finset (Vertex 2)) (∅ : Finset (Vertex 2)))
          (Finset.univ : Finset (Vertex 2)) -
        mutualInformation bellGridState
          (symmDiff ({(0, 1)} : Finset (Vertex 2)) (∅ : Finset (Vertex 2)))
          ({(0, 1)} : Finset (Vertex 2))ᶜ| ≤
      (2 * min (({1} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ) *
          Real.log (2 : ℕ)) *
        boundary (symmDiff (∅ : Finset (Vertex 2)) ({(0, 1)} : Finset (Vertex 2))) +
      (2 * min (({0} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ) *
          Real.log (2 : ℕ)) *
        boundary (symmDiff (∅ : Finset (Vertex 2)) (∅ : Finset (Vertex 2))) +
      (2 * min (({1} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ) *
          Real.log (2 : ℕ)) *
        boundary (symmDiff (Finset.univ : Finset (Vertex 2)) ({(0, 1)} : Finset (Vertex 2))ᶜ) := by
  refine ⟨?_,
    abs_mutualInformation_symmDiff_left_sub_le_add_two_min_colRow_log_bdry_of_properBox₃
      bellGridState bellGridState_norm
      (∅ : Finset (Vertex 2)) ({(0, 1)} : Finset (Vertex 2))
      (∅ : Finset (Vertex 2)) (∅ : Finset (Vertex 2))
      (Finset.univ : Finset (Vertex 2)) ({(0, 1)} : Finset (Vertex 2))ᶜ
      ({1} : Finset (Fin 2)) ({0} : Finset (Fin 2))
      ({0} : Finset (Fin 2)) ({0} : Finset (Fin 2))
      ({1} : Finset (Fin 2)) ({0} : Finset (Fin 2))
      ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)
      ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)
      ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)⟩
  have hs : symmDiff (∅ : Finset (Vertex 2)) (∅ : Finset (Vertex 2)) = ∅ := by decide
  have hs' : symmDiff ({(0, 1)} : Finset (Vertex 2)) (∅ : Finset (Vertex 2)) =
      {(0, 1)} := by decide
  have hlog : 0 < 2 * Real.log 2 := mul_pos zero_lt_two (Real.log_pos (by norm_num))
  rw [hs, hs', mutualInformation_empty_left bellGridState bellGridState_norm,
    mutualInformation_compl_right bellGridState bellGridState_norm,
    bellGridState_entropy, zero_sub, abs_neg, abs_of_pos hlog]

set_option linter.style.longLine false in
example :
    |vonNeumannEntropy bellGridState
          ((∅ : Finset (Vertex 2)) ∩ (Finset.univ : Finset (Vertex 2))) -
        vonNeumannEntropy bellGridState
          (({(0, 1)} : Finset (Vertex 2)) ∩ (Finset.univ : Finset (Vertex 2)))| =
        Real.log 2 ∧
      |vonNeumannEntropy bellGridState
          ((∅ : Finset (Vertex 2)) ∩ (Finset.univ : Finset (Vertex 2))) -
        vonNeumannEntropy bellGridState
          (({(0, 1)} : Finset (Vertex 2)) ∩ (Finset.univ : Finset (Vertex 2)))| ≤
      (min (({1} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ) *
          Real.log (2 : ℕ)) *
        boundary (symmDiff (∅ : Finset (Vertex 2)) ({(0, 1)} : Finset (Vertex 2))) +
      (min (({0} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ) *
          Real.log (2 : ℕ)) *
        boundary (symmDiff (Finset.univ : Finset (Vertex 2)) (Finset.univ : Finset (Vertex 2))) := by
  refine ⟨?_,
    abs_vonNeumannEntropy_inter_sub_le_add_min_colRow_log_bdry_of_properBox₂
      bellGridState bellGridState_norm
      (∅ : Finset (Vertex 2)) ({(0, 1)} : Finset (Vertex 2))
      (Finset.univ : Finset (Vertex 2)) (Finset.univ : Finset (Vertex 2))
      ({1} : Finset (Fin 2)) ({0} : Finset (Fin 2))
      ({0} : Finset (Fin 2)) ({0} : Finset (Fin 2))
      ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)
      ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)⟩
  have hi : (∅ : Finset (Vertex 2)) ∩ (Finset.univ : Finset (Vertex 2)) = ∅ := by decide
  have hi' : ({(0, 1)} : Finset (Vertex 2)) ∩ (Finset.univ : Finset (Vertex 2)) =
      {(0, 1)} := by decide
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [hi, hi', vonNeumannEntropy_empty bellGridState bellGridState_norm,
    bellGridState_entropy, zero_sub, abs_neg, abs_of_pos hlog]

set_option linter.style.longLine false in
example :
    |conditionalEntropy bellGridState
          ((∅ : Finset (Vertex 2)) ∪ (∅ : Finset (Vertex 2)))
          ((∅ : Finset (Vertex 2)) ∩ (∅ : Finset (Vertex 2))) -
        conditionalEntropy bellGridState
          (({(0, 1)} : Finset (Vertex 2)) ∪ (∅ : Finset (Vertex 2)))
          (({(0, 1)} : Finset (Vertex 2)) ∩ (∅ : Finset (Vertex 2)))| =
        Real.log 2 ∧
      |conditionalEntropy bellGridState
          ((∅ : Finset (Vertex 2)) ∪ (∅ : Finset (Vertex 2)))
          ((∅ : Finset (Vertex 2)) ∩ (∅ : Finset (Vertex 2))) -
        conditionalEntropy bellGridState
          (({(0, 1)} : Finset (Vertex 2)) ∪ (∅ : Finset (Vertex 2)))
          (({(0, 1)} : Finset (Vertex 2)) ∩ (∅ : Finset (Vertex 2)))| ≤
      (3 * min (({1} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ) *
          Real.log (2 : ℕ)) *
        boundary (symmDiff (∅ : Finset (Vertex 2)) ({(0, 1)} : Finset (Vertex 2))) +
      (3 * min (({0} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ) *
          Real.log (2 : ℕ)) *
        boundary (symmDiff (∅ : Finset (Vertex 2)) (∅ : Finset (Vertex 2))) := by
  refine ⟨?_,
    abs_conditionalEntropy_union_inter_sub_le_add_three_min_colRow_log_bdry_of_properBox₂
      bellGridState bellGridState_norm
      (∅ : Finset (Vertex 2)) ({(0, 1)} : Finset (Vertex 2))
      (∅ : Finset (Vertex 2)) (∅ : Finset (Vertex 2))
      ({1} : Finset (Fin 2)) ({0} : Finset (Fin 2))
      ({0} : Finset (Fin 2)) ({0} : Finset (Fin 2))
      ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)
      ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)⟩
  have hu : (∅ : Finset (Vertex 2)) ∪ (∅ : Finset (Vertex 2)) = ∅ := by decide
  have hu' : ({(0, 1)} : Finset (Vertex 2)) ∪ (∅ : Finset (Vertex 2)) =
      {(0, 1)} := by decide
  have hi : (∅ : Finset (Vertex 2)) ∩ (∅ : Finset (Vertex 2)) = ∅ := by decide
  have hi' : ({(0, 1)} : Finset (Vertex 2)) ∩ (∅ : Finset (Vertex 2)) = ∅ := by decide
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [hu, hu', hi, hi', conditionalEntropy_empty_left,
    conditionalEntropy_empty_right bellGridState bellGridState_norm,
    bellGridState_entropy, zero_sub, abs_neg, abs_of_pos hlog]

set_option linter.style.longLine false in
example :
    |mutualInformation bellGridState
          ((∅ : Finset (Vertex 2)) ∪ (∅ : Finset (Vertex 2)))
          (Finset.univ : Finset (Vertex 2)) -
        mutualInformation bellGridState
          (({(0, 1)} : Finset (Vertex 2)) ∪ (∅ : Finset (Vertex 2)))
          ({(0, 1)} : Finset (Vertex 2))ᶜ| =
        2 * Real.log 2 ∧
      |mutualInformation bellGridState
          ((∅ : Finset (Vertex 2)) ∪ (∅ : Finset (Vertex 2)))
          (Finset.univ : Finset (Vertex 2)) -
        mutualInformation bellGridState
          (({(0, 1)} : Finset (Vertex 2)) ∪ (∅ : Finset (Vertex 2)))
          ({(0, 1)} : Finset (Vertex 2))ᶜ| ≤
      (2 * min (({1} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ) *
          Real.log (2 : ℕ)) *
        boundary (symmDiff (∅ : Finset (Vertex 2)) ({(0, 1)} : Finset (Vertex 2))) +
      (2 * min (({0} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ) *
          Real.log (2 : ℕ)) *
        boundary (symmDiff (∅ : Finset (Vertex 2)) (∅ : Finset (Vertex 2))) +
      (2 * min (({1} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ) *
          Real.log (2 : ℕ)) *
        boundary (symmDiff (Finset.univ : Finset (Vertex 2)) ({(0, 1)} : Finset (Vertex 2))ᶜ) := by
  refine ⟨?_,
    abs_mutualInformation_union_left_sub_le_add_two_min_colRow_log_bdry_of_properBox₃
      bellGridState bellGridState_norm
      (∅ : Finset (Vertex 2)) ({(0, 1)} : Finset (Vertex 2))
      (∅ : Finset (Vertex 2)) (∅ : Finset (Vertex 2))
      (Finset.univ : Finset (Vertex 2)) ({(0, 1)} : Finset (Vertex 2))ᶜ
      ({1} : Finset (Fin 2)) ({0} : Finset (Fin 2))
      ({0} : Finset (Fin 2)) ({0} : Finset (Fin 2))
      ({1} : Finset (Fin 2)) ({0} : Finset (Fin 2))
      ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)
      ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)
      ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)⟩
  have hu : (∅ : Finset (Vertex 2)) ∪ (∅ : Finset (Vertex 2)) = ∅ := by decide
  have hu' : ({(0, 1)} : Finset (Vertex 2)) ∪ (∅ : Finset (Vertex 2)) =
      {(0, 1)} := by decide
  have hlog : 0 < 2 * Real.log 2 := mul_pos zero_lt_two (Real.log_pos (by norm_num))
  rw [hu, hu', mutualInformation_empty_left bellGridState bellGridState_norm,
    mutualInformation_compl_right bellGridState bellGridState_norm,
    bellGridState_entropy, zero_sub, abs_neg, abs_of_pos hlog]

set_option linter.style.longLine false in
example :
    |mutualInformation bellGridState
          ((∅ : Finset (Vertex 2)) ∩ (Finset.univ : Finset (Vertex 2)))
          ((∅ : Finset (Vertex 2)) ∪ (Finset.univ : Finset (Vertex 2))) -
        mutualInformation bellGridState
          (({(0, 1)} : Finset (Vertex 2)) ∩ (Finset.univ : Finset (Vertex 2)))
          (({(0, 1)} : Finset (Vertex 2)) ∪ (Finset.univ : Finset (Vertex 2)))| =
        Real.log 2 ∧
      |mutualInformation bellGridState
          ((∅ : Finset (Vertex 2)) ∩ (Finset.univ : Finset (Vertex 2)))
          ((∅ : Finset (Vertex 2)) ∪ (Finset.univ : Finset (Vertex 2))) -
        mutualInformation bellGridState
          (({(0, 1)} : Finset (Vertex 2)) ∩ (Finset.univ : Finset (Vertex 2)))
          (({(0, 1)} : Finset (Vertex 2)) ∪ (Finset.univ : Finset (Vertex 2)))| ≤
      (min (({1} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ) *
          Real.log (2 : ℕ)) *
        boundary (symmDiff (∅ : Finset (Vertex 2)) ({(0, 1)} : Finset (Vertex 2))) +
      (min (({0} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ) *
          Real.log (2 : ℕ)) *
        boundary (symmDiff (Finset.univ : Finset (Vertex 2)) (Finset.univ : Finset (Vertex 2))) := by
  refine ⟨?_,
    abs_mutualInformation_inter_union_sub_le_add_min_colRow_log_bdry_of_properBox₂_sharp
      bellGridState bellGridState_norm
      (∅ : Finset (Vertex 2)) ({(0, 1)} : Finset (Vertex 2))
      (Finset.univ : Finset (Vertex 2)) (Finset.univ : Finset (Vertex 2))
      ({1} : Finset (Fin 2)) ({0} : Finset (Fin 2))
      ({0} : Finset (Fin 2)) ({0} : Finset (Fin 2))
      ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)
      ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)⟩
  rw [mutualInformation_inter_union_eq_vonNeumannEntropy_inter,
    mutualInformation_inter_union_eq_vonNeumannEntropy_inter]
  have hi : (∅ : Finset (Vertex 2)) ∩ (Finset.univ : Finset (Vertex 2)) = ∅ := by decide
  have hi' : ({(0, 1)} : Finset (Vertex 2)) ∩ (Finset.univ : Finset (Vertex 2)) =
      {(0, 1)} := by decide
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [hi, hi', vonNeumannEntropy_empty bellGridState bellGridState_norm,
    bellGridState_entropy, zero_sub, abs_neg, abs_of_pos hlog]

set_option linter.style.longLine false in
example :
    |tripartiteInformation bellGridState
          ((∅ : Finset (Vertex 2)) ∩ (Finset.univ : Finset (Vertex 2)))
          (Finset.univ : Finset (Vertex 2))
          ((∅ : Finset (Vertex 2)) ∪ (Finset.univ : Finset (Vertex 2))) -
        tripartiteInformation bellGridState
          (({(0, 1)} : Finset (Vertex 2)) ∩ (Finset.univ : Finset (Vertex 2)))
          ({(0, 1)} : Finset (Vertex 2))ᶜ
          (({(0, 1)} : Finset (Vertex 2)) ∪ (Finset.univ : Finset (Vertex 2)))| =
        2 * Real.log 2 ∧
      |tripartiteInformation bellGridState
          ((∅ : Finset (Vertex 2)) ∩ (Finset.univ : Finset (Vertex 2)))
          (Finset.univ : Finset (Vertex 2))
          ((∅ : Finset (Vertex 2)) ∪ (Finset.univ : Finset (Vertex 2))) -
        tripartiteInformation bellGridState
          (({(0, 1)} : Finset (Vertex 2)) ∩ (Finset.univ : Finset (Vertex 2)))
          ({(0, 1)} : Finset (Vertex 2))ᶜ
          (({(0, 1)} : Finset (Vertex 2)) ∪ (Finset.univ : Finset (Vertex 2)))| ≤
      (2 * min (({1} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ) *
          Real.log (2 : ℕ)) *
        boundary (symmDiff (∅ : Finset (Vertex 2)) ({(0, 1)} : Finset (Vertex 2))) +
      (2 * min (({0} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ) *
          Real.log (2 : ℕ)) *
        boundary (symmDiff (Finset.univ : Finset (Vertex 2)) (Finset.univ : Finset (Vertex 2))) +
      (2 * min (({1} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ) *
          Real.log (2 : ℕ)) *
        boundary (symmDiff (Finset.univ : Finset (Vertex 2)) ({(0, 1)} : Finset (Vertex 2))ᶜ) := by
  refine ⟨?_,
    abs_tripartiteInformation_inter_union_sub_le_add_two_min_colRow_log_bdry_of_properBox₃_sharp
      bellGridState bellGridState_norm
      (∅ : Finset (Vertex 2)) ({(0, 1)} : Finset (Vertex 2))
      (Finset.univ : Finset (Vertex 2)) (Finset.univ : Finset (Vertex 2))
      (Finset.univ : Finset (Vertex 2)) ({(0, 1)} : Finset (Vertex 2))ᶜ
      ({1} : Finset (Fin 2)) ({0} : Finset (Fin 2))
      ({0} : Finset (Fin 2)) ({0} : Finset (Fin 2))
      ({1} : Finset (Fin 2)) ({0} : Finset (Fin 2))
      ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)
      ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)
      ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)⟩
  rw [tripartiteInformation_inter_left_union_right_eq_mutualInformation_inter_left,
    tripartiteInformation_inter_left_union_right_eq_mutualInformation_inter_left]
  have hi : (∅ : Finset (Vertex 2)) ∩ (Finset.univ : Finset (Vertex 2)) = ∅ := by decide
  have hi' : ({(0, 1)} : Finset (Vertex 2)) ∩ (Finset.univ : Finset (Vertex 2)) =
      {(0, 1)} := by decide
  have hlog : 0 < 2 * Real.log 2 := mul_pos zero_lt_two (Real.log_pos (by norm_num))
  rw [hi, hi', mutualInformation_empty_left bellGridState bellGridState_norm,
    mutualInformation_compl_right bellGridState bellGridState_norm,
    bellGridState_entropy, zero_sub, abs_neg, abs_of_pos hlog]

set_option linter.style.longLine false in
example :
    |conditionalMutualInformation bellGridState
          ((∅ : Finset (Vertex 2)) ∪ (∅ : Finset (Vertex 2)))
          (Finset.univ : Finset (Vertex 2))
          (∅ : Finset (Vertex 2)) -
        conditionalMutualInformation bellGridState
          (({(0, 1)} : Finset (Vertex 2)) ∪ (∅ : Finset (Vertex 2)))
          ({(0, 1)} : Finset (Vertex 2))ᶜ
          (∅ : Finset (Vertex 2))| =
        2 * Real.log 2 ∧
      |conditionalMutualInformation bellGridState
          ((∅ : Finset (Vertex 2)) ∪ (∅ : Finset (Vertex 2)))
          (Finset.univ : Finset (Vertex 2))
          (∅ : Finset (Vertex 2)) -
        conditionalMutualInformation bellGridState
          (({(0, 1)} : Finset (Vertex 2)) ∪ (∅ : Finset (Vertex 2)))
          ({(0, 1)} : Finset (Vertex 2))ᶜ
          (∅ : Finset (Vertex 2))| ≤
      (2 * min (({1} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ) *
          Real.log (2 : ℕ)) *
        boundary (symmDiff (∅ : Finset (Vertex 2)) ({(0, 1)} : Finset (Vertex 2))) +
      (2 * min (({0} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ) *
          Real.log (2 : ℕ)) *
        boundary (symmDiff (∅ : Finset (Vertex 2)) (∅ : Finset (Vertex 2))) +
      (2 * min (({1} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ) *
          Real.log (2 : ℕ)) *
        boundary (symmDiff (Finset.univ : Finset (Vertex 2)) ({(0, 1)} : Finset (Vertex 2))ᶜ) +
      (2 * min (({0} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ) *
          Real.log (2 : ℕ)) *
        boundary (symmDiff (∅ : Finset (Vertex 2)) (∅ : Finset (Vertex 2))) := by
  refine ⟨?_,
    abs_conditionalMutualInformation_union_left_sub_le_add_two_min_colRow_log_bdry_of_properBox₄
      bellGridState bellGridState_norm
      (∅ : Finset (Vertex 2)) ({(0, 1)} : Finset (Vertex 2))
      (∅ : Finset (Vertex 2)) (∅ : Finset (Vertex 2))
      (Finset.univ : Finset (Vertex 2)) ({(0, 1)} : Finset (Vertex 2))ᶜ
      (∅ : Finset (Vertex 2)) (∅ : Finset (Vertex 2))
      ({1} : Finset (Fin 2)) ({0} : Finset (Fin 2))
      ({0} : Finset (Fin 2)) ({0} : Finset (Fin 2))
      ({1} : Finset (Fin 2)) ({0} : Finset (Fin 2))
      ({0} : Finset (Fin 2)) ({0} : Finset (Fin 2))
      ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)
      ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)
      ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)
      ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)⟩
  have hu : (∅ : Finset (Vertex 2)) ∪ (∅ : Finset (Vertex 2)) = ∅ := by decide
  have hu' : ({(0, 1)} : Finset (Vertex 2)) ∪ (∅ : Finset (Vertex 2)) =
      {(0, 1)} := by decide
  have hlog : 0 < 2 * Real.log 2 := mul_pos zero_lt_two (Real.log_pos (by norm_num))
  rw [hu, hu', conditionalMutualInformation_empty_left,
    conditionalMutualInformation_empty_cond bellGridState bellGridState_norm,
    mutualInformation_compl_right bellGridState bellGridState_norm,
    bellGridState_entropy, zero_sub, abs_neg, abs_of_pos hlog]

set_option linter.style.longLine false in
example :
    |mutualInformation bellGridState
          (symmDiff (∅ : Finset (Vertex 2)) (∅ : Finset (Vertex 2)))
          ((∅ : Finset (Vertex 2)) \ (∅ : Finset (Vertex 2))) -
        mutualInformation bellGridState
          (symmDiff ({(0, 1)} : Finset (Vertex 2)) (∅ : Finset (Vertex 2)))
          (({(0, 1)} : Finset (Vertex 2)) \ (∅ : Finset (Vertex 2)))| =
        Real.log 2 ∧
      |mutualInformation bellGridState
          (symmDiff (∅ : Finset (Vertex 2)) (∅ : Finset (Vertex 2)))
          ((∅ : Finset (Vertex 2)) \ (∅ : Finset (Vertex 2))) -
        mutualInformation bellGridState
          (symmDiff ({(0, 1)} : Finset (Vertex 2)) (∅ : Finset (Vertex 2)))
          (({(0, 1)} : Finset (Vertex 2)) \ (∅ : Finset (Vertex 2)))| ≤
      (min (({1} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ) *
          Real.log (2 : ℕ)) *
        boundary (symmDiff (∅ : Finset (Vertex 2)) ({(0, 1)} : Finset (Vertex 2))) +
      (min (({0} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ) *
          Real.log (2 : ℕ)) *
        boundary (symmDiff (∅ : Finset (Vertex 2)) (∅ : Finset (Vertex 2))) := by
  refine ⟨?_,
    abs_mutualInformation_symmDiff_sdiff_sub_le_add_min_colRow_log_bdry_of_properBox₂_sharp
      bellGridState bellGridState_norm
      (∅ : Finset (Vertex 2)) ({(0, 1)} : Finset (Vertex 2))
      (∅ : Finset (Vertex 2)) (∅ : Finset (Vertex 2))
      ({1} : Finset (Fin 2)) ({0} : Finset (Fin 2))
      ({0} : Finset (Fin 2)) ({0} : Finset (Fin 2))
      ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)
      ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)⟩
  rw [mutualInformation_symmDiff_sdiff_eq_vonNeumannEntropy_sdiff,
    mutualInformation_symmDiff_sdiff_eq_vonNeumannEntropy_sdiff]
  have hd : (∅ : Finset (Vertex 2)) \ (∅ : Finset (Vertex 2)) = ∅ := by decide
  have hd' : ({(0, 1)} : Finset (Vertex 2)) \ (∅ : Finset (Vertex 2)) =
      {(0, 1)} := by decide
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [hd, hd', vonNeumannEntropy_empty bellGridState bellGridState_norm,
    bellGridState_entropy, zero_sub, abs_neg, abs_of_pos hlog]

set_option linter.style.longLine false in
example :
    |tripartiteInformation bellGridState
          ((∅ : Finset (Vertex 2)) \ (∅ : Finset (Vertex 2)))
          (Finset.univ : Finset (Vertex 2))
          (symmDiff (∅ : Finset (Vertex 2)) (∅ : Finset (Vertex 2))) -
        tripartiteInformation bellGridState
          (({(0, 1)} : Finset (Vertex 2)) \ (∅ : Finset (Vertex 2)))
          ({(0, 1)} : Finset (Vertex 2))ᶜ
          (symmDiff ({(0, 1)} : Finset (Vertex 2)) (∅ : Finset (Vertex 2)))| =
        2 * Real.log 2 ∧
      |tripartiteInformation bellGridState
          ((∅ : Finset (Vertex 2)) \ (∅ : Finset (Vertex 2)))
          (Finset.univ : Finset (Vertex 2))
          (symmDiff (∅ : Finset (Vertex 2)) (∅ : Finset (Vertex 2))) -
        tripartiteInformation bellGridState
          (({(0, 1)} : Finset (Vertex 2)) \ (∅ : Finset (Vertex 2)))
          ({(0, 1)} : Finset (Vertex 2))ᶜ
          (symmDiff ({(0, 1)} : Finset (Vertex 2)) (∅ : Finset (Vertex 2)))| ≤
      (2 * min (({1} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ) *
          Real.log (2 : ℕ)) *
        boundary (symmDiff (∅ : Finset (Vertex 2)) ({(0, 1)} : Finset (Vertex 2))) +
      (2 * min (({0} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ) *
          Real.log (2 : ℕ)) *
        boundary (symmDiff (∅ : Finset (Vertex 2)) (∅ : Finset (Vertex 2))) +
      (2 * min (({1} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ) *
          Real.log (2 : ℕ)) *
        boundary (symmDiff (Finset.univ : Finset (Vertex 2)) ({(0, 1)} : Finset (Vertex 2))ᶜ) := by
  refine ⟨?_,
    abs_tripartiteInformation_sdiff_symmDiff_sub_le_add_two_min_colRow_log_bdry_of_properBox₃_sharp
      bellGridState bellGridState_norm
      (∅ : Finset (Vertex 2)) ({(0, 1)} : Finset (Vertex 2))
      (∅ : Finset (Vertex 2)) (∅ : Finset (Vertex 2))
      (Finset.univ : Finset (Vertex 2)) ({(0, 1)} : Finset (Vertex 2))ᶜ
      ({1} : Finset (Fin 2)) ({0} : Finset (Fin 2))
      ({0} : Finset (Fin 2)) ({0} : Finset (Fin 2))
      ({1} : Finset (Fin 2)) ({0} : Finset (Fin 2))
      ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)
      ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)
      ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)⟩
  rw [tripartiteInformation_sdiff_left_symmDiff_right_eq_mutualInformation_sdiff_left,
    tripartiteInformation_sdiff_left_symmDiff_right_eq_mutualInformation_sdiff_left]
  have hd : (∅ : Finset (Vertex 2)) \ (∅ : Finset (Vertex 2)) = ∅ := by decide
  have hd' : ({(0, 1)} : Finset (Vertex 2)) \ (∅ : Finset (Vertex 2)) =
      {(0, 1)} := by decide
  have hlog : 0 < 2 * Real.log 2 := mul_pos zero_lt_two (Real.log_pos (by norm_num))
  rw [hd, hd', mutualInformation_empty_left bellGridState bellGridState_norm,
    mutualInformation_compl_right bellGridState bellGridState_norm,
    bellGridState_entropy, zero_sub, abs_neg, abs_of_pos hlog]

set_option linter.style.longLine false in
example :
    |conditionalMutualInformation bellGridState
          (symmDiff (∅ : Finset (Vertex 2)) (∅ : Finset (Vertex 2)))
          (Finset.univ : Finset (Vertex 2))
          (∅ : Finset (Vertex 2)) -
        conditionalMutualInformation bellGridState
          (symmDiff ({(0, 1)} : Finset (Vertex 2)) (∅ : Finset (Vertex 2)))
          ({(0, 1)} : Finset (Vertex 2))ᶜ
          (∅ : Finset (Vertex 2))| =
        2 * Real.log 2 ∧
      |conditionalMutualInformation bellGridState
          (symmDiff (∅ : Finset (Vertex 2)) (∅ : Finset (Vertex 2)))
          (Finset.univ : Finset (Vertex 2))
          (∅ : Finset (Vertex 2)) -
        conditionalMutualInformation bellGridState
          (symmDiff ({(0, 1)} : Finset (Vertex 2)) (∅ : Finset (Vertex 2)))
          ({(0, 1)} : Finset (Vertex 2))ᶜ
          (∅ : Finset (Vertex 2))| ≤
      (2 * min (({1} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ) *
          Real.log (2 : ℕ)) *
        boundary (symmDiff (∅ : Finset (Vertex 2)) ({(0, 1)} : Finset (Vertex 2))) +
      (2 * min (({0} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ) *
          Real.log (2 : ℕ)) *
        boundary (symmDiff (∅ : Finset (Vertex 2)) (∅ : Finset (Vertex 2))) +
      (2 * min (({1} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ) *
          Real.log (2 : ℕ)) *
        boundary (symmDiff (Finset.univ : Finset (Vertex 2)) ({(0, 1)} : Finset (Vertex 2))ᶜ) +
      (2 * min (({0} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ) *
          Real.log (2 : ℕ)) *
        boundary (symmDiff (∅ : Finset (Vertex 2)) (∅ : Finset (Vertex 2))) := by
  refine ⟨?_,
    abs_conditionalMutualInformation_symmDiff_left_sub_le_add_two_min_colRow_log_bdry_of_properBox₄
      bellGridState bellGridState_norm
      (∅ : Finset (Vertex 2)) ({(0, 1)} : Finset (Vertex 2))
      (∅ : Finset (Vertex 2)) (∅ : Finset (Vertex 2))
      (Finset.univ : Finset (Vertex 2)) ({(0, 1)} : Finset (Vertex 2))ᶜ
      (∅ : Finset (Vertex 2)) (∅ : Finset (Vertex 2))
      ({1} : Finset (Fin 2)) ({0} : Finset (Fin 2))
      ({0} : Finset (Fin 2)) ({0} : Finset (Fin 2))
      ({1} : Finset (Fin 2)) ({0} : Finset (Fin 2))
      ({0} : Finset (Fin 2)) ({0} : Finset (Fin 2))
      ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)
      ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)
      ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)
      ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)⟩
  have hs : symmDiff (∅ : Finset (Vertex 2)) (∅ : Finset (Vertex 2)) = ∅ := by decide
  have hs' : symmDiff ({(0, 1)} : Finset (Vertex 2)) (∅ : Finset (Vertex 2)) =
      {(0, 1)} := by decide
  have hlog : 0 < 2 * Real.log 2 := mul_pos zero_lt_two (Real.log_pos (by norm_num))
  rw [hs, hs', conditionalMutualInformation_empty_left,
    conditionalMutualInformation_empty_cond bellGridState bellGridState_norm,
    mutualInformation_compl_right bellGridState bellGridState_norm,
    bellGridState_entropy, zero_sub, abs_neg, abs_of_pos hlog]

assert_pure_kernel abs_vonNeumannEntropy_sub_le_of_sum_singleton_le
assert_pure_kernel abs_vonNeumannEntropy_sub_le_of_card_le
assert_pure_kernel sum_singleton_vonNeumannEntropy_union_le
assert_pure_kernel symmDiff_symmDiff_eq_symmDiff_symmDiff
assert_pure_kernel symmDiff_symmDiff_subset_union
assert_pure_kernel card_symmDiff_symmDiff_le
assert_pure_kernel card_symmDiff_symmDiff_le_real
assert_pure_kernel sum_singleton_symmDiff_symmDiff_le
assert_pure_kernel card_symmDiff_symmDiff_le_add_min_colRow_mul_bdry_of_properBox₂
assert_pure_kernel symmDiff_sdiff_subset_union
assert_pure_kernel card_symmDiff_sdiff_le
assert_pure_kernel card_symmDiff_sdiff_le_real
assert_pure_kernel sum_singleton_symmDiff_sdiff_le
assert_pure_kernel card_symmDiff_sdiff_le_add_min_colRow_mul_bdry_of_properBox₂
assert_pure_kernel abs_vonNeumannEntropy_symmDiff_sub_le_sum_singleton
assert_pure_kernel abs_vonNeumannEntropy_symmDiff_sub_le_card
set_option linter.style.longLine false in
assert_pure_kernel abs_vonNeumannEntropy_symmDiff_sub_le_add_min_colRow_log_bdry_of_properBox₂
assert_pure_kernel abs_vonNeumannEntropy_sdiff_sub_le_sum_singleton
assert_pure_kernel abs_vonNeumannEntropy_sdiff_sub_le_card
set_option linter.style.longLine false in
assert_pure_kernel abs_vonNeumannEntropy_sdiff_sub_le_add_min_colRow_log_bdry_of_properBox₂
assert_pure_kernel abs_conditionalEntropy_symmDiff_left_sub_le_sum_singleton
assert_pure_kernel abs_conditionalEntropy_symmDiff_left_sub_le_card
set_option linter.style.longLine false in
assert_pure_kernel abs_conditionalEntropy_symmDiff_left_sub_le_add_min_colRow_log_bdry_of_properBox₃
assert_pure_kernel abs_conditionalEntropy_sdiff_left_sub_le_sum_singleton
assert_pure_kernel abs_conditionalEntropy_sdiff_left_sub_le_card
set_option linter.style.longLine false in
assert_pure_kernel abs_conditionalEntropy_sdiff_left_sub_le_add_min_colRow_log_bdry_of_properBox₃
assert_pure_kernel abs_mutualInformation_symmDiff_left_sub_le_sum_singleton
assert_pure_kernel abs_mutualInformation_symmDiff_left_sub_le_card
set_option linter.style.longLine false in
assert_pure_kernel abs_mutualInformation_symmDiff_left_sub_le_add_two_min_colRow_log_bdry_of_properBox₃
assert_pure_kernel abs_mutualInformation_sdiff_left_sub_le_sum_singleton
assert_pure_kernel abs_mutualInformation_sdiff_left_sub_le_card
set_option linter.style.longLine false in
assert_pure_kernel abs_mutualInformation_sdiff_left_sub_le_add_two_min_colRow_log_bdry_of_properBox₃
assert_pure_kernel abs_conditionalEntropy_symmDiff_sdiff_sub_le_sum_singleton
assert_pure_kernel abs_conditionalEntropy_symmDiff_sdiff_sub_le_card
set_option linter.style.longLine false in
assert_pure_kernel abs_conditionalEntropy_symmDiff_sdiff_sub_le_add_three_min_colRow_log_bdry_of_properBox₂
assert_pure_kernel abs_mutualInformation_symmDiff_sdiff_sub_le_sum_singleton
assert_pure_kernel abs_mutualInformation_symmDiff_sdiff_sub_le_card
set_option linter.style.longLine false in
assert_pure_kernel abs_mutualInformation_symmDiff_sdiff_sub_le_add_four_min_colRow_log_bdry_of_properBox₂
assert_pure_kernel symmDiff_inter_subset_union
assert_pure_kernel card_symmDiff_inter_le
assert_pure_kernel card_symmDiff_inter_le_real
assert_pure_kernel sum_singleton_symmDiff_inter_le
assert_pure_kernel card_symmDiff_inter_le_add_min_colRow_mul_bdry_of_properBox₂
assert_pure_kernel symmDiff_union_subset_union
assert_pure_kernel card_symmDiff_union_le
assert_pure_kernel card_symmDiff_union_le_real
assert_pure_kernel sum_singleton_symmDiff_union_le
assert_pure_kernel card_symmDiff_union_le_add_min_colRow_mul_bdry_of_properBox₂
assert_pure_kernel abs_vonNeumannEntropy_inter_sub_le_sum_singleton
assert_pure_kernel abs_vonNeumannEntropy_inter_sub_le_card
set_option linter.style.longLine false in
assert_pure_kernel abs_vonNeumannEntropy_inter_sub_le_add_min_colRow_log_bdry_of_properBox₂
assert_pure_kernel abs_vonNeumannEntropy_union_sub_le_sum_singleton
assert_pure_kernel abs_vonNeumannEntropy_union_sub_le_card
set_option linter.style.longLine false in
assert_pure_kernel abs_vonNeumannEntropy_union_sub_le_add_min_colRow_log_bdry_of_properBox₂
assert_pure_kernel abs_conditionalEntropy_inter_left_sub_le_sum_singleton
assert_pure_kernel abs_conditionalEntropy_inter_left_sub_le_card
set_option linter.style.longLine false in
assert_pure_kernel abs_conditionalEntropy_inter_left_sub_le_add_min_colRow_log_bdry_of_properBox₃
assert_pure_kernel abs_conditionalEntropy_union_left_sub_le_sum_singleton
assert_pure_kernel abs_conditionalEntropy_union_left_sub_le_card
set_option linter.style.longLine false in
assert_pure_kernel abs_conditionalEntropy_union_left_sub_le_add_min_colRow_log_bdry_of_properBox₃
assert_pure_kernel abs_mutualInformation_inter_left_sub_le_sum_singleton
assert_pure_kernel abs_mutualInformation_inter_left_sub_le_card
set_option linter.style.longLine false in
assert_pure_kernel abs_mutualInformation_inter_left_sub_le_add_two_min_colRow_log_bdry_of_properBox₃
assert_pure_kernel abs_mutualInformation_union_left_sub_le_sum_singleton
assert_pure_kernel abs_mutualInformation_union_left_sub_le_card
set_option linter.style.longLine false in
assert_pure_kernel abs_mutualInformation_union_left_sub_le_add_two_min_colRow_log_bdry_of_properBox₃
assert_pure_kernel abs_conditionalEntropy_union_inter_sub_le_sum_singleton
assert_pure_kernel abs_conditionalEntropy_union_inter_sub_le_card
set_option linter.style.longLine false in
assert_pure_kernel abs_conditionalEntropy_union_inter_sub_le_add_three_min_colRow_log_bdry_of_properBox₂
assert_pure_kernel abs_mutualInformation_inter_union_sub_le_sum_singleton
assert_pure_kernel abs_mutualInformation_inter_union_sub_le_card
set_option linter.style.longLine false in
assert_pure_kernel abs_mutualInformation_inter_union_sub_le_add_four_min_colRow_log_bdry_of_properBox₂
assert_pure_kernel conditionalEntropy_inter_union_eq_zero
assert_pure_kernel mutualInformation_inter_union_eq_vonNeumannEntropy_inter
assert_pure_kernel abs_conditionalEntropy_union_inter_sub_le_two_sum_singleton
assert_pure_kernel abs_mutualInformation_inter_union_sub_le_sum_singleton_sharp
assert_pure_kernel abs_conditionalEntropy_union_inter_sub_le_two_card
set_option linter.style.longLine false in
assert_pure_kernel abs_conditionalEntropy_union_inter_sub_le_add_two_min_colRow_log_bdry_of_properBox₂
assert_pure_kernel abs_mutualInformation_inter_union_sub_le_card_sharp
set_option linter.style.longLine false in
assert_pure_kernel abs_mutualInformation_inter_union_sub_le_add_min_colRow_log_bdry_of_properBox₂_sharp
assert_pure_kernel conditionalMutualInformation_inter_left_union_cond_eq_zero
assert_pure_kernel conditionalMutualInformation_inter_right_union_cond_eq_zero
assert_pure_kernel tripartiteInformation_inter_left_union_right_eq_mutualInformation_inter_left
assert_pure_kernel conditionalMutualInformation_union_right_inter_cond_eq_sub_conditionalEntropy
assert_pure_kernel conditionalMutualInformation_union_left_inter_cond_eq_sub_conditionalEntropy
assert_pure_kernel tripartiteInformation_inter_union_right_eq_mutualInformation_inter_right
assert_pure_kernel abs_tripartiteInformation_inter_union_sub_le_sum_singleton_sharp
assert_pure_kernel abs_tripartiteInformation_inter_union_sub_le_card_sharp
set_option linter.style.longLine false in
assert_pure_kernel abs_tripartiteInformation_inter_union_sub_le_add_two_min_colRow_log_bdry_of_properBox₃_sharp
assert_pure_kernel tripartiteInformation_union_inter_right_eq_mutualInformation_inter_right
assert_pure_kernel abs_conditionalMutualInformation_inter_left_sub_le_sum_singleton
assert_pure_kernel abs_conditionalMutualInformation_inter_left_sub_le_card
set_option linter.style.longLine false in
assert_pure_kernel abs_conditionalMutualInformation_inter_left_sub_le_add_two_min_colRow_log_bdry_of_properBox₄
assert_pure_kernel abs_conditionalMutualInformation_union_left_sub_le_sum_singleton
assert_pure_kernel abs_conditionalMutualInformation_union_left_sub_le_card
set_option linter.style.longLine false in
assert_pure_kernel abs_conditionalMutualInformation_union_left_sub_le_add_two_min_colRow_log_bdry_of_properBox₄
assert_pure_kernel abs_conditionalMutualInformation_inter_cond_sub_le_sum_singleton
assert_pure_kernel abs_conditionalMutualInformation_inter_cond_sub_le_card
set_option linter.style.longLine false in
assert_pure_kernel abs_conditionalMutualInformation_inter_cond_sub_le_add_two_min_colRow_log_bdry_of_properBox₄
assert_pure_kernel abs_conditionalMutualInformation_union_cond_sub_le_sum_singleton
assert_pure_kernel abs_conditionalMutualInformation_union_cond_sub_le_card
set_option linter.style.longLine false in
assert_pure_kernel abs_conditionalMutualInformation_union_cond_sub_le_add_two_min_colRow_log_bdry_of_properBox₄
assert_pure_kernel abs_tripartiteInformation_inter_left_sub_le_sum_singleton
assert_pure_kernel abs_tripartiteInformation_inter_left_sub_le_card
set_option linter.style.longLine false in
assert_pure_kernel abs_tripartiteInformation_inter_left_sub_le_add_two_min_colRow_log_bdry_of_properBox₄
assert_pure_kernel abs_tripartiteInformation_union_left_sub_le_sum_singleton
assert_pure_kernel abs_tripartiteInformation_union_left_sub_le_card
set_option linter.style.longLine false in
assert_pure_kernel abs_tripartiteInformation_union_left_sub_le_add_two_min_colRow_log_bdry_of_properBox₄
assert_pure_kernel abs_conditionalMutualInformation_union_left_inter_cond_sub_le_sum_singleton
assert_pure_kernel abs_conditionalMutualInformation_union_left_inter_cond_sub_le_card
set_option linter.style.longLine false in
assert_pure_kernel abs_conditionalMutualInformation_union_left_inter_cond_sub_le_add_four_two_min_colRow_log_bdry_of_properBox₃
assert_pure_kernel abs_tripartiteInformation_union_inter_left_sub_le_sum_singleton
assert_pure_kernel abs_tripartiteInformation_union_inter_left_sub_le_card
set_option linter.style.longLine false in
assert_pure_kernel abs_tripartiteInformation_union_inter_left_sub_le_add_four_two_min_colRow_log_bdry_of_properBox₃
assert_pure_kernel conditionalEntropy_sdiff_symmDiff_eq_zero
assert_pure_kernel mutualInformation_symmDiff_sdiff_eq_vonNeumannEntropy_sdiff
assert_pure_kernel abs_conditionalEntropy_symmDiff_sdiff_sub_le_two_sum_singleton
assert_pure_kernel abs_conditionalEntropy_symmDiff_sdiff_sub_le_two_card
set_option linter.style.longLine false in
assert_pure_kernel abs_conditionalEntropy_symmDiff_sdiff_sub_le_add_two_min_colRow_log_bdry_of_properBox₂
assert_pure_kernel abs_mutualInformation_symmDiff_sdiff_sub_le_sum_singleton_sharp
assert_pure_kernel abs_mutualInformation_symmDiff_sdiff_sub_le_card_sharp
set_option linter.style.longLine false in
assert_pure_kernel abs_mutualInformation_symmDiff_sdiff_sub_le_add_min_colRow_log_bdry_of_properBox₂_sharp
assert_pure_kernel conditionalMutualInformation_sdiff_left_symmDiff_cond_eq_zero
assert_pure_kernel conditionalMutualInformation_sdiff_right_symmDiff_cond_eq_zero
assert_pure_kernel tripartiteInformation_sdiff_left_symmDiff_right_eq_mutualInformation_sdiff_left
assert_pure_kernel conditionalMutualInformation_symmDiff_right_sdiff_cond_eq_sub_conditionalEntropy
assert_pure_kernel conditionalMutualInformation_symmDiff_left_sdiff_cond_eq_sub_conditionalEntropy
assert_pure_kernel tripartiteInformation_sdiff_symmDiff_right_eq_mutualInformation_sdiff_right
assert_pure_kernel abs_tripartiteInformation_sdiff_symmDiff_sub_le_sum_singleton_sharp
assert_pure_kernel abs_tripartiteInformation_sdiff_symmDiff_sub_le_card_sharp
set_option linter.style.longLine false in
assert_pure_kernel abs_tripartiteInformation_sdiff_symmDiff_sub_le_add_two_min_colRow_log_bdry_of_properBox₃_sharp
assert_pure_kernel tripartiteInformation_symmDiff_sdiff_right_eq_mutualInformation_sdiff_right
assert_pure_kernel abs_conditionalMutualInformation_symmDiff_left_sub_le_sum_singleton
assert_pure_kernel abs_conditionalMutualInformation_symmDiff_left_sub_le_card
set_option linter.style.longLine false in
assert_pure_kernel abs_conditionalMutualInformation_symmDiff_left_sub_le_add_two_min_colRow_log_bdry_of_properBox₄
assert_pure_kernel abs_conditionalMutualInformation_sdiff_left_sub_le_sum_singleton
assert_pure_kernel abs_conditionalMutualInformation_sdiff_left_sub_le_card
set_option linter.style.longLine false in
assert_pure_kernel abs_conditionalMutualInformation_sdiff_left_sub_le_add_two_min_colRow_log_bdry_of_properBox₄
assert_pure_kernel abs_conditionalMutualInformation_symmDiff_cond_sub_le_sum_singleton
assert_pure_kernel abs_conditionalMutualInformation_symmDiff_cond_sub_le_card
set_option linter.style.longLine false in
assert_pure_kernel abs_conditionalMutualInformation_symmDiff_cond_sub_le_add_two_min_colRow_log_bdry_of_properBox₄
assert_pure_kernel abs_conditionalMutualInformation_sdiff_cond_sub_le_sum_singleton
assert_pure_kernel abs_conditionalMutualInformation_sdiff_cond_sub_le_card
set_option linter.style.longLine false in
assert_pure_kernel abs_conditionalMutualInformation_sdiff_cond_sub_le_add_two_min_colRow_log_bdry_of_properBox₄
assert_pure_kernel abs_tripartiteInformation_symmDiff_left_sub_le_sum_singleton
assert_pure_kernel abs_tripartiteInformation_symmDiff_left_sub_le_card
set_option linter.style.longLine false in
assert_pure_kernel abs_tripartiteInformation_symmDiff_left_sub_le_add_two_min_colRow_log_bdry_of_properBox₄
assert_pure_kernel abs_tripartiteInformation_sdiff_left_sub_le_sum_singleton
assert_pure_kernel abs_tripartiteInformation_sdiff_left_sub_le_card
set_option linter.style.longLine false in
assert_pure_kernel abs_tripartiteInformation_sdiff_left_sub_le_add_two_min_colRow_log_bdry_of_properBox₄
assert_pure_kernel abs_conditionalMutualInformation_symmDiff_left_sdiff_cond_sub_le_sum_singleton
assert_pure_kernel abs_conditionalMutualInformation_symmDiff_left_sdiff_cond_sub_le_card
set_option linter.style.longLine false in
assert_pure_kernel abs_conditionalMutualInformation_symmDiff_left_sdiff_cond_sub_le_add_four_two_min_colRow_log_bdry_of_properBox₃
assert_pure_kernel abs_tripartiteInformation_symmDiff_sdiff_left_sub_le_sum_singleton
assert_pure_kernel abs_tripartiteInformation_symmDiff_sdiff_left_sub_le_card
set_option linter.style.longLine false in
assert_pure_kernel abs_tripartiteInformation_symmDiff_sdiff_left_sub_le_add_four_two_min_colRow_log_bdry_of_properBox₃
end PhysProof.GridAreaLaw
