import PhysProof.Targets.GridIsoperimetry.CircuitAndFamilies

/-! Separate Box Unions — Continuation of the circuit/multi-family arm (`Core` -> `CircuitAndFamilies` -> `SeparateBoxUnions`). -/

noncomputable section
namespace PhysProof.GridAreaLaw
open GridQuantumState

variable {L : ℕ}

theorem abs_condMutualInfo_biUnion_compl_union_le_min_colRow_log_bdry_of_strip_everyLine
    {q : ℕ} {ι κ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g))
    (S R : Finset (Fin L))
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hSg₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S)
    (hRg₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R) :
    |conditionalMutualInformation Ω (s.biUnion f) (t.biUnion g)
        (s.biUnion f ∪ t.biUnion g)ᶜ| ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l)) := by
  have hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S := by
    intro k hk i j hij
    apply hSg₀ i j
    intro hgl₀
    exact Finset.disjoint_left.mp hdisj
      (Finset.mem_biUnion.mpr ⟨k, hk, hij⟩)
      (Finset.mem_biUnion.mpr ⟨l₀, hl₀, hgl₀⟩)
  have hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R := by
    intro k hk i j hij
    apply hRg₀ i j
    intro hgl₀
    exact Finset.disjoint_left.mp hdisj
      (Finset.mem_biUnion.mpr ⟨k, hk, hij⟩)
      (Finset.mem_biUnion.mpr ⟨l₀, hl₀, hgl₀⟩)
  exact abs_condMutualInfo_biUnion_compl_union_le_min_colRow_log_bdry_of_properBox_everyLine
    Ω hΩ hdisj S R hproperS hproperR hfS hfR hl₀ hrowg₀ hcolg₀ hSg₀ hRg₀

theorem abs_condMutualInfo_biUnion_compl_union_edge_circuit_le_min_depth_strip_everyLine
    {q : ℕ} {ι κ : Type*} (gs : List (EdgeGate L q))
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g))
    (S R : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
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
    exact abs_condMutualInfo_biUnion_compl_union_le_min_colRow_log_bdry_of_strip_everyLine
      _ hΩ hdisj S R hproperS hproperR hl₀ hrowg₀ hcolg₀ hSg₀ hRg₀

theorem abs_condMutualInfo_biUnion_union_compl_le_min_colRow_log_bdry_of_strip_everyLine
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    {u : Finset μ} {h : μ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g ∪ u.biUnion h))
    (S R : Finset (Fin L))
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrowh₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcolh₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hSh₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S)
    (hRh₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R) :
    |conditionalMutualInformation Ω (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
        (s.biUnion f ∪ (t.biUnion g ∪ u.biUnion h))ᶜ| ≤
      (min (S.card : ℝ) (R.card : ℝ) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hfS : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S := by
    intro k hk i j hij
    apply hSh₀ i j
    intro hhm₀
    exact Finset.disjoint_left.mp hdisj
      (Finset.mem_biUnion.mpr ⟨k, hk, hij⟩)
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨m₀, hm₀, hhm₀⟩))
  have hfR : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R := by
    intro k hk i j hij
    apply hRh₀ i j
    intro hhm₀
    exact Finset.disjoint_left.mp hdisj
      (Finset.mem_biUnion.mpr ⟨k, hk, hij⟩)
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨m₀, hm₀, hhm₀⟩))
  exact abs_condMutualInfo_biUnion_union_right_compl_union_le_min_colRow_log_bdry_of_properBox_everyLine
    Ω hΩ hdisj S R hproperS hproperR hfS hfR hm₀ hrowh₀ hcolh₀ hSh₀ hRh₀

theorem abs_condMutualInfo_biUnion_union_compl_edge_circuit_le_min_depth_strip_everyLine
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    {u : Finset μ} {h : μ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g ∪ u.biUnion h))
    (S R : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS : ∃ j₀ : Fin L, j₀ ∉ S) (hproperR : ∃ i₀ : Fin L, i₀ ∉ R)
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
    exact abs_condMutualInfo_biUnion_union_compl_le_min_colRow_log_bdry_of_strip_everyLine
      _ hΩ hdisj S R hproperS hproperR hm₀ hrowh₀ hcolh₀ hSh₀ hRh₀

theorem mutualInfo_biUnion_biUnion_le_add_min_colRow_log_bdry_of_properBox
    {q : ℕ} {ι κ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂) :
    mutualInformation Ω (s.biUnion f) (t.biUnion g) ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) +
        (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * ∑ l ∈ t, boundary (g l) := by
  have hI := mutualInformation_le_add_vonNeumannEntropy Ω hΩ (s.biUnion f) (t.biUnion g)
  have hF := vonNeumannEntropy_biUnion_le_min_colSupport_rowSupport_log_sum_bdry_of_properBox
    Ω hΩ s f S₁ R₁ hproperS₁ hproperR₁ hfS₁ hfR₁
  have hG := vonNeumannEntropy_biUnion_le_min_colSupport_rowSupport_log_sum_bdry_of_properBox
    Ω hΩ t g S₂ R₂ hproperS₂ hproperR₂ hgS₂ hgR₂
  linarith

theorem mutualInfo_biUnion_biUnion_edge_circuit_le_add_min_depth_properBox
    {q : ℕ} {ι κ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂) :
    mutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g) ≤
      (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) +
        (min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          ∑ l ∈ t, boundary (g l) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  have hI := mutualInformation_le_add_vonNeumannEntropy _ hΩ (s.biUnion f) (t.biUnion g)
  have hF := vonNeumannEntropy_biUnion_edge_circuit_le_min_depth_properBox
    gs s f S₁ R₁ c D hD hproperS₁ hproperR₁ hfS₁ hfR₁
  have hG := vonNeumannEntropy_biUnion_edge_circuit_le_min_depth_properBox
    gs t g S₂ R₂ c D hD hproperS₂ hproperR₂ hgS₂ hgR₂
  linarith

theorem condMutualInfo_biUnion_compl_union_le_add_min_colRow_log_bdry_of_properBox
    {q : ℕ} {ι κ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g))
    (S₁ R₁ S₂ R₂ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂) :
    conditionalMutualInformation Ω (s.biUnion f) (t.biUnion g)
        (s.biUnion f ∪ t.biUnion g)ᶜ ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) +
        (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * ∑ l ∈ t, boundary (g l) := by
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation Ω hΩ hdisj]
  exact mutualInfo_biUnion_biUnion_le_add_min_colRow_log_bdry_of_properBox
    Ω hΩ s f t g S₁ R₁ S₂ R₂ hproperS₁ hproperR₁ hfS₁ hfR₁ hproperS₂ hproperR₂ hgS₂ hgR₂

theorem condMutualInfo_biUnion_compl_union_edge_circuit_le_add_min_depth_properBox
    {q : ℕ} {ι κ : Type*} (gs : List (EdgeGate L q))
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g))
    (S₁ R₁ S₂ R₂ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂) :
    conditionalMutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g) (s.biUnion f ∪ t.biUnion g)ᶜ ≤
      (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) +
        (min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          ∑ l ∈ t, boundary (g l) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation _ hΩ hdisj]
  exact mutualInfo_biUnion_biUnion_edge_circuit_le_add_min_depth_properBox
    gs s f t g S₁ R₁ S₂ R₂ c D hD hproperS₁ hproperR₁ hfS₁ hfR₁ hproperS₂ hproperR₂ hgS₂ hgR₂

theorem mutualInfo_biUnion_union_right_le_add_min_colRow_log_bdry_of_properBox
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂)
    (hhS₂ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S₂)
    (hhR₂ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R₂) :
    mutualInformation Ω (s.biUnion f) (t.biUnion g ∪ u.biUnion h) ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) +
        (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) *
          (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hI := mutualInformation_le_add_vonNeumannEntropy Ω hΩ
    (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
  have hF := vonNeumannEntropy_biUnion_le_min_colSupport_rowSupport_log_sum_bdry_of_properBox
    Ω hΩ s f S₁ R₁ hproperS₁ hproperR₁ hfS₁ hfR₁
  have hGH := vonNeumannEntropy_biUnion_union_biUnion_le_min_colRow_log_bdry_of_properBox
    Ω hΩ t g u h S₂ R₂ hproperS₂ hproperR₂ hgS₂ hgR₂ hhS₂ hhR₂
  linarith

theorem mutualInfo_biUnion_union_right_edge_circuit_le_add_min_depth_properBox
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂)
    (hhS₂ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S₂)
    (hhR₂ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R₂) :
    mutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g ∪ u.biUnion h) ≤
      (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) +
        (min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  have hI := mutualInformation_le_add_vonNeumannEntropy _ hΩ
    (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
  have hF := vonNeumannEntropy_biUnion_edge_circuit_le_min_depth_properBox
    gs s f S₁ R₁ c D hD hproperS₁ hproperR₁ hfS₁ hfR₁
  have hGH := vonNeumannEntropy_biUnion_union_biUnion_edge_circuit_le_min_depth_properBox
    gs t g u h S₂ R₂ c D hD hproperS₂ hproperR₂ hgS₂ hgR₂ hhS₂ hhR₂
  linarith

theorem condMutualInfo_biUnion_union_compl_le_add_min_colRow_log_bdry_of_properBox
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    {u : Finset μ} {h : μ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g ∪ u.biUnion h))
    (S₁ R₁ S₂ R₂ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂)
    (hhS₂ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S₂)
    (hhR₂ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R₂) :
    conditionalMutualInformation Ω (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
        (s.biUnion f ∪ (t.biUnion g ∪ u.biUnion h))ᶜ ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) +
        (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) *
          (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation Ω hΩ hdisj]
  exact mutualInfo_biUnion_union_right_le_add_min_colRow_log_bdry_of_properBox
    Ω hΩ s f t g u h S₁ R₁ S₂ R₂ hproperS₁ hproperR₁ hfS₁ hfR₁
    hproperS₂ hproperR₂ hgS₂ hgR₂ hhS₂ hhR₂

theorem condMutualInfo_biUnion_union_compl_edge_circuit_le_add_min_depth_properBox
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    {u : Finset μ} {h : μ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g ∪ u.biUnion h))
    (S₁ R₁ S₂ R₂ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂)
    (hhS₂ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S₂)
    (hhR₂ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R₂) :
    conditionalMutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
        (s.biUnion f ∪ (t.biUnion g ∪ u.biUnion h))ᶜ ≤
      (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) +
        (min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation _ hΩ hdisj]
  exact mutualInfo_biUnion_union_right_edge_circuit_le_add_min_depth_properBox
    gs s f t g u h S₁ R₁ S₂ R₂ c D hD hproperS₁ hproperR₁ hfS₁ hfR₁
    hproperS₂ hproperR₂ hgS₂ hgR₂ hhS₂ hhR₂

theorem mutualInfo_biUnion_biUnion_le_add_min_colRow_log_bdry_of_properBox_everyLine
    {q : ℕ} {ι κ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S₂)
    (hR₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R₂) :
    mutualInformation Ω (s.biUnion f) (t.biUnion g) ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) +
        (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * ∑ l ∈ t, boundary (g l) := by
  have hI := mutualInformation_le_add_vonNeumannEntropy Ω hΩ (s.biUnion f) (t.biUnion g)
  have hF := vonNeumannEntropy_biUnion_le_min_colSupport_rowSupport_log_sum_bdry_of_properBox
    Ω hΩ s f S₁ R₁ hproperS₁ hproperR₁ hfS₁ hfR₁
  have hG := vonNeumannEntropy_biUnion_le_min_colRow_compl_log_sum_bdry_of_everyLine
    Ω hΩ t g S₂ R₂ hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀
  linarith

theorem mutualInfo_biUnion_biUnion_edge_circuit_le_add_min_depth_properBox_everyLine
    {q : ℕ} {ι κ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S₂)
    (hR₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R₂) :
    mutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g) ≤
      (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) +
        (min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          ∑ l ∈ t, boundary (g l) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  have hI := mutualInformation_le_add_vonNeumannEntropy _ hΩ (s.biUnion f) (t.biUnion g)
  have hF := vonNeumannEntropy_biUnion_edge_circuit_le_min_depth_properBox
    gs s f S₁ R₁ c D hD hproperS₁ hproperR₁ hfS₁ hfR₁
  have hG := vonNeumannEntropy_biUnion_edge_circuit_le_min_depth_everyLine
    gs t g S₂ R₂ c D hD hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀
  linarith

theorem abs_mutualInfo_biUnion_biUnion_le_max_min_colRow_log_bdry_of_properBox_everyLine
    {q : ℕ} {ι κ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S₂)
    (hR₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R₂) :
    |mutualInformation Ω (s.biUnion f) (t.biUnion g)| ≤
      (max (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) +
        (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * ∑ l ∈ t, boundary (g l) := by
  have hpos := mutualInfo_biUnion_biUnion_le_add_min_colRow_log_bdry_of_properBox_everyLine
    Ω hΩ s f t g S₁ R₁ S₂ R₂ hproperS₁ hproperR₁ hfS₁ hfR₁ hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀
  have hneg := (neg_mutualInformation_le_vonNeumannEntropy_union
    Ω hΩ (s.biUnion f) (t.biUnion g)).trans
    (vonNeumannEntropy_biUnion_union_biUnion_le_min_colRow_compl_log_bdry_of_everyLine
      Ω hΩ s f t g S₂ R₂ hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀)
  have hbf : 0 ≤ ∑ k ∈ s, boundary (f k) :=
    Finset.sum_nonneg (fun k _ => boundary_nonneg (f k))
  have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
  have hle₁ : (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) ≤
      (max (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
        ∑ k ∈ s, boundary (f k) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog) hbf
  have hle₂ : (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) ≤
      (max (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
        ∑ k ∈ s, boundary (f k) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog) hbf
  rw [abs_le]
  constructor <;> linarith

theorem abs_mutualInfo_biUnion_biUnion_edge_circuit_le_max_min_depth_properBox_everyLine
    {q : ℕ} {ι κ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S₂)
    (hR₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R₂) :
    |mutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g)| ≤
      (min (2 * (D : ℝ))
          (max (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ))) *
          Real.log q) * ∑ k ∈ s, boundary (f k) +
        (min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          ∑ l ∈ t, boundary (g l) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  have hpos := mutualInfo_biUnion_biUnion_edge_circuit_le_add_min_depth_properBox_everyLine
    gs s f t g S₁ R₁ S₂ R₂ c D hD hproperS₁ hproperR₁ hfS₁ hfR₁ hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀
  have hneg := (neg_mutualInformation_le_vonNeumannEntropy_union
    _ hΩ (s.biUnion f) (t.biUnion g)).trans
    (vonNeumannEntropy_biUnion_union_biUnion_edge_circuit_le_min_depth_everyLine
      gs s f t g S₂ R₂ c D hD hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀)
  have hbf : 0 ≤ ∑ k ∈ s, boundary (f k) :=
    Finset.sum_nonneg (fun k _ => boundary_nonneg (f k))
  have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
  have hle₁ :
      (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) ≤
        (min (2 * (D : ℝ))
            (max (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ))) *
            Real.log q) * ∑ k ∈ s, boundary (f k) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_min_left _ (le_max_left _ _)) hlog) hbf
  have hle₂ :
      (min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) ≤
        (min (2 * (D : ℝ))
            (max (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ))) *
            Real.log q) * ∑ k ∈ s, boundary (f k) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_min_left _ (le_max_right _ _)) hlog) hbf
  rw [abs_le]
  constructor <;> linarith

theorem condMutualInfo_biUnion_compl_le_add_min_colRow_log_bdry_of_properBox_everyLine
    {q : ℕ} {ι κ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g))
    (S₁ R₁ S₂ R₂ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S₂)
    (hR₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R₂) :
    conditionalMutualInformation Ω (s.biUnion f) (t.biUnion g)
        (s.biUnion f ∪ t.biUnion g)ᶜ ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) +
        (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * ∑ l ∈ t, boundary (g l) := by
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation Ω hΩ hdisj]
  exact mutualInfo_biUnion_biUnion_le_add_min_colRow_log_bdry_of_properBox_everyLine
    Ω hΩ s f t g S₁ R₁ S₂ R₂ hproperS₁ hproperR₁ hfS₁ hfR₁ hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀

theorem condMutualInfo_biUnion_compl_edge_circuit_le_add_min_depth_properBox_everyLine
    {q : ℕ} {ι κ : Type*} (gs : List (EdgeGate L q))
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g))
    (S₁ R₁ S₂ R₂ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S₂)
    (hR₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R₂) :
    conditionalMutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g) (s.biUnion f ∪ t.biUnion g)ᶜ ≤
      (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) +
        (min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          ∑ l ∈ t, boundary (g l) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation _ hΩ hdisj]
  exact mutualInfo_biUnion_biUnion_edge_circuit_le_add_min_depth_properBox_everyLine
    gs s f t g S₁ R₁ S₂ R₂ c D hD hproperS₁ hproperR₁ hfS₁ hfR₁ hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀

theorem abs_condMutualInfo_biUnion_compl_le_max_min_colRow_bdry_of_properBox_everyLine
    {q : ℕ} {ι κ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g))
    (S₁ R₁ S₂ R₂ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S₂)
    (hR₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R₂) :
    |conditionalMutualInformation Ω (s.biUnion f) (t.biUnion g)
        (s.biUnion f ∪ t.biUnion g)ᶜ| ≤
      (max (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) +
        (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * ∑ l ∈ t, boundary (g l) := by
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation Ω hΩ hdisj]
  exact abs_mutualInfo_biUnion_biUnion_le_max_min_colRow_log_bdry_of_properBox_everyLine
    Ω hΩ s f t g S₁ R₁ S₂ R₂ hproperS₁ hproperR₁ hfS₁ hfR₁ hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀

theorem abs_condMutualInfo_biUnion_compl_edge_circuit_le_max_depth_properBox_everyLine
    {q : ℕ} {ι κ : Type*} (gs : List (EdgeGate L q))
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g))
    (S₁ R₁ S₂ R₂ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S₂)
    (hR₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R₂) :
    |conditionalMutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g) (s.biUnion f ∪ t.biUnion g)ᶜ| ≤
      (min (2 * (D : ℝ))
          (max (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ))) *
          Real.log q) * ∑ k ∈ s, boundary (f k) +
        (min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          ∑ l ∈ t, boundary (g l) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation _ hΩ hdisj]
  exact abs_mutualInfo_biUnion_biUnion_edge_circuit_le_max_min_depth_properBox_everyLine
    gs s f t g S₁ R₁ S₂ R₂ c D hD hproperS₁ hproperR₁ hfS₁ hfR₁ hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀

theorem mutualInfo_biUnion_union_right_le_add_min_colRow_log_bdry_of_properBox_everyLine
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrowh₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcolh₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hS₂h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S₂)
    (hR₂h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R₂) :
    mutualInformation Ω (s.biUnion f) (t.biUnion g ∪ u.biUnion h) ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) +
        (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) *
          (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hI := mutualInformation_le_add_vonNeumannEntropy Ω hΩ
    (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
  have hF := vonNeumannEntropy_biUnion_le_min_colSupport_rowSupport_log_sum_bdry_of_properBox
    Ω hΩ s f S₁ R₁ hproperS₁ hproperR₁ hfS₁ hfR₁
  have hGH := vonNeumannEntropy_biUnion_union_biUnion_le_min_colRow_compl_log_bdry_of_everyLine
    Ω hΩ t g u h S₂ R₂ hm₀ hrowh₀ hcolh₀ hS₂h₀ hR₂h₀
  linarith

theorem mutualInfo_biUnion_union_right_edge_circuit_le_add_min_depth_properBox_everyLine
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrowh₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcolh₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hS₂h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S₂)
    (hR₂h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R₂) :
    mutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g ∪ u.biUnion h) ≤
      (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) +
        (min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  have hI := mutualInformation_le_add_vonNeumannEntropy _ hΩ
    (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
  have hF := vonNeumannEntropy_biUnion_edge_circuit_le_min_depth_properBox
    gs s f S₁ R₁ c D hD hproperS₁ hproperR₁ hfS₁ hfR₁
  have hGH := vonNeumannEntropy_biUnion_union_biUnion_edge_circuit_le_min_depth_everyLine
    gs t g u h S₂ R₂ c D hD hm₀ hrowh₀ hcolh₀ hS₂h₀ hR₂h₀
  linarith

theorem abs_mutualInfo_biUnion_union_le_max_min_colRow_log_bdry_of_properBox_everyLine
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrowh₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcolh₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hS₂h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S₂)
    (hR₂h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R₂) :
    |mutualInformation Ω (s.biUnion f) (t.biUnion g ∪ u.biUnion h)| ≤
      (max (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) +
        (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) *
          (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hpos := mutualInfo_biUnion_union_right_le_add_min_colRow_log_bdry_of_properBox_everyLine
    Ω hΩ s f t g u h S₁ R₁ S₂ R₂ hproperS₁ hproperR₁ hfS₁ hfR₁ hm₀ hrowh₀ hcolh₀ hS₂h₀ hR₂h₀
  have hneg₁ := neg_mutualInformation_le_vonNeumannEntropy_union
    Ω hΩ (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
  rw [← Finset.union_assoc] at hneg₁
  have hneg₂ := vonNeumannEntropy_biUnion₃_union_le_min_colRow_compl_log_bdry_of_everyLine
    Ω hΩ s f t g u h S₂ R₂ hm₀ hrowh₀ hcolh₀ hS₂h₀ hR₂h₀
  have hbf : 0 ≤ ∑ k ∈ s, boundary (f k) :=
    Finset.sum_nonneg (fun k _ => boundary_nonneg (f k))
  have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
  have hle₁ : (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) ≤
      (max (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
        ∑ k ∈ s, boundary (f k) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog) hbf
  have hle₂ : (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) ≤
      (max (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
        ∑ k ∈ s, boundary (f k) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog) hbf
  rw [abs_le]
  constructor <;> linarith

theorem abs_mutualInfo_biUnion_union_edge_circuit_le_max_min_depth_properBox_everyLine
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrowh₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcolh₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hS₂h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S₂)
    (hR₂h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R₂) :
    |mutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g ∪ u.biUnion h)| ≤
      (min (2 * (D : ℝ))
          (max (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ))) *
          Real.log q) * ∑ k ∈ s, boundary (f k) +
        (min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  have hpos := mutualInfo_biUnion_union_right_edge_circuit_le_add_min_depth_properBox_everyLine
    gs s f t g u h S₁ R₁ S₂ R₂ c D hD hproperS₁ hproperR₁ hfS₁ hfR₁ hm₀ hrowh₀ hcolh₀ hS₂h₀ hR₂h₀
  have hneg₁ := neg_mutualInformation_le_vonNeumannEntropy_union
    _ hΩ (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
  rw [← Finset.union_assoc] at hneg₁
  have hneg₂ := vonNeumannEntropy_biUnion₃_union_edge_circuit_le_min_depth_everyLine
    gs s f t g u h S₂ R₂ c D hD hm₀ hrowh₀ hcolh₀ hS₂h₀ hR₂h₀
  have hbf : 0 ≤ ∑ k ∈ s, boundary (f k) :=
    Finset.sum_nonneg (fun k _ => boundary_nonneg (f k))
  have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
  have hle₁ :
      (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) ≤
        (min (2 * (D : ℝ))
            (max (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ))) *
            Real.log q) * ∑ k ∈ s, boundary (f k) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_min_left _ (le_max_left _ _)) hlog) hbf
  have hle₂ :
      (min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) ≤
        (min (2 * (D : ℝ))
            (max (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ))) *
            Real.log q) * ∑ k ∈ s, boundary (f k) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_min_left _ (le_max_right _ _)) hlog) hbf
  rw [abs_le]
  constructor <;> linarith

theorem condMutualInfo_biUnion_union_compl_le_add_min_colRow_log_bdry_of_properBox_everyLine
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    {u : Finset μ} {h : μ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g ∪ u.biUnion h))
    (S₁ R₁ S₂ R₂ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrowh₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcolh₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hS₂h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S₂)
    (hR₂h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R₂) :
    conditionalMutualInformation Ω (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
        (s.biUnion f ∪ (t.biUnion g ∪ u.biUnion h))ᶜ ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) +
        (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) *
          (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation Ω hΩ hdisj]
  exact mutualInfo_biUnion_union_right_le_add_min_colRow_log_bdry_of_properBox_everyLine
    Ω hΩ s f t g u h S₁ R₁ S₂ R₂ hproperS₁ hproperR₁ hfS₁ hfR₁ hm₀ hrowh₀ hcolh₀ hS₂h₀ hR₂h₀

theorem condMutualInfo_biUnion_union_compl_edge_circuit_le_add_min_depth_properBox_everyLine
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    {u : Finset μ} {h : μ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g ∪ u.biUnion h))
    (S₁ R₁ S₂ R₂ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrowh₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcolh₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hS₂h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S₂)
    (hR₂h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R₂) :
    conditionalMutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
        (s.biUnion f ∪ (t.biUnion g ∪ u.biUnion h))ᶜ ≤
      (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) +
        (min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation _ hΩ hdisj]
  exact mutualInfo_biUnion_union_right_edge_circuit_le_add_min_depth_properBox_everyLine
    gs s f t g u h S₁ R₁ S₂ R₂ c D hD hproperS₁ hproperR₁ hfS₁ hfR₁ hm₀ hrowh₀ hcolh₀ hS₂h₀ hR₂h₀

theorem abs_condMutualInfo_biUnion_union_compl_le_max_min_colRow_bdry_of_properBox_everyLine
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    {u : Finset μ} {h : μ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g ∪ u.biUnion h))
    (S₁ R₁ S₂ R₂ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrowh₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcolh₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hS₂h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S₂)
    (hR₂h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R₂) :
    |conditionalMutualInformation Ω (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
        (s.biUnion f ∪ (t.biUnion g ∪ u.biUnion h))ᶜ| ≤
      (max (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) +
        (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) *
          (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation Ω hΩ hdisj]
  exact abs_mutualInfo_biUnion_union_le_max_min_colRow_log_bdry_of_properBox_everyLine
    Ω hΩ s f t g u h S₁ R₁ S₂ R₂ hproperS₁ hproperR₁ hfS₁ hfR₁ hm₀ hrowh₀ hcolh₀ hS₂h₀ hR₂h₀

theorem abs_condMutualInfo_biUnion_union_compl_edge_circuit_le_max_depth_properBox_everyLine
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    {u : Finset μ} {h : μ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g ∪ u.biUnion h))
    (S₁ R₁ S₂ R₂ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrowh₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcolh₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hS₂h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S₂)
    (hR₂h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R₂) :
    |conditionalMutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
        (s.biUnion f ∪ (t.biUnion g ∪ u.biUnion h))ᶜ| ≤
      (min (2 * (D : ℝ))
          (max (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ))) *
          Real.log q) * ∑ k ∈ s, boundary (f k) +
        (min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation _ hΩ hdisj]
  exact abs_mutualInfo_biUnion_union_edge_circuit_le_max_min_depth_properBox_everyLine
    gs s f t g u h S₁ R₁ S₂ R₂ c D hD hproperS₁ hproperR₁ hfS₁ hfR₁ hm₀ hrowh₀ hcolh₀ hS₂h₀ hR₂h₀

theorem mutualInfo_biUnion_biUnion_le_add_min_colRow_log_bdry_of_everyLine_properBox
    {q : ℕ} {ι κ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L))
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S₁)
    (hR₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂) :
    mutualInformation Ω (s.biUnion f) (t.biUnion g) ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) +
        (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * ∑ l ∈ t, boundary (g l) := by
  rw [mutualInformation_comm, add_comm]
  exact mutualInfo_biUnion_biUnion_le_add_min_colRow_log_bdry_of_properBox_everyLine
    Ω hΩ t g s f S₂ R₂ S₁ R₁ hproperS₂ hproperR₂ hgS₂ hgR₂ hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀

theorem mutualInfo_biUnion_biUnion_edge_circuit_le_add_min_depth_everyLine_properBox
    {q : ℕ} {ι κ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S₁)
    (hR₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂) :
    mutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g) ≤
      (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) +
        (min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          ∑ l ∈ t, boundary (g l) := by
  rw [mutualInformation_comm, add_comm]
  exact mutualInfo_biUnion_biUnion_edge_circuit_le_add_min_depth_properBox_everyLine
    gs t g s f S₂ R₂ S₁ R₁ c D hD hproperS₂ hproperR₂ hgS₂ hgR₂ hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀

theorem abs_mutualInfo_biUnion_biUnion_le_max_min_colRow_log_bdry_of_everyLine_properBox
    {q : ℕ} {ι κ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L))
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S₁)
    (hR₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂) :
    |mutualInformation Ω (s.biUnion f) (t.biUnion g)| ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) +
        (max (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          ∑ l ∈ t, boundary (g l) := by
  rw [mutualInformation_comm, add_comm, max_comm]
  exact abs_mutualInfo_biUnion_biUnion_le_max_min_colRow_log_bdry_of_properBox_everyLine
    Ω hΩ t g s f S₂ R₂ S₁ R₁ hproperS₂ hproperR₂ hgS₂ hgR₂ hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀

theorem abs_mutualInfo_biUnion_biUnion_edge_circuit_le_max_min_depth_everyLine_properBox
    {q : ℕ} {ι κ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S₁)
    (hR₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂) :
    |mutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g)| ≤
      (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) +
        (min (2 * (D : ℝ))
            (max (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ))) *
            Real.log q) * ∑ l ∈ t, boundary (g l) := by
  rw [mutualInformation_comm, add_comm, max_comm]
  exact abs_mutualInfo_biUnion_biUnion_edge_circuit_le_max_min_depth_properBox_everyLine
    gs t g s f S₂ R₂ S₁ R₁ c D hD hproperS₂ hproperR₂ hgS₂ hgR₂ hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀

theorem condMutualInfo_biUnion_compl_le_add_min_colRow_log_bdry_of_everyLine_properBox
    {q : ℕ} {ι κ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g))
    (S₁ R₁ S₂ R₂ : Finset (Fin L))
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S₁)
    (hR₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂) :
    conditionalMutualInformation Ω (s.biUnion f) (t.biUnion g)
        (s.biUnion f ∪ t.biUnion g)ᶜ ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) +
        (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * ∑ l ∈ t, boundary (g l) := by
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation Ω hΩ hdisj]
  exact mutualInfo_biUnion_biUnion_le_add_min_colRow_log_bdry_of_everyLine_properBox
    Ω hΩ s f t g S₁ R₁ S₂ R₂ hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀ hproperS₂ hproperR₂ hgS₂ hgR₂

theorem condMutualInfo_biUnion_compl_edge_circuit_le_add_min_depth_everyLine_properBox
    {q : ℕ} {ι κ : Type*} (gs : List (EdgeGate L q))
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g))
    (S₁ R₁ S₂ R₂ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S₁)
    (hR₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂) :
    conditionalMutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g) (s.biUnion f ∪ t.biUnion g)ᶜ ≤
      (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) +
        (min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          ∑ l ∈ t, boundary (g l) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation _ hΩ hdisj]
  exact mutualInfo_biUnion_biUnion_edge_circuit_le_add_min_depth_everyLine_properBox
    gs s f t g S₁ R₁ S₂ R₂ c D hD hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀ hproperS₂ hproperR₂ hgS₂ hgR₂

theorem abs_condMutualInfo_biUnion_compl_le_max_min_colRow_bdry_of_everyLine_properBox
    {q : ℕ} {ι κ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g))
    (S₁ R₁ S₂ R₂ : Finset (Fin L))
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S₁)
    (hR₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂) :
    |conditionalMutualInformation Ω (s.biUnion f) (t.biUnion g)
        (s.biUnion f ∪ t.biUnion g)ᶜ| ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) +
        (max (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          ∑ l ∈ t, boundary (g l) := by
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation Ω hΩ hdisj]
  exact abs_mutualInfo_biUnion_biUnion_le_max_min_colRow_log_bdry_of_everyLine_properBox
    Ω hΩ s f t g S₁ R₁ S₂ R₂ hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀ hproperS₂ hproperR₂ hgS₂ hgR₂

theorem abs_condMutualInfo_biUnion_compl_edge_circuit_le_max_depth_everyLine_properBox
    {q : ℕ} {ι κ : Type*} (gs : List (EdgeGate L q))
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g))
    (S₁ R₁ S₂ R₂ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S₁)
    (hR₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂) :
    |conditionalMutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g) (s.biUnion f ∪ t.biUnion g)ᶜ| ≤
      (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) +
        (min (2 * (D : ℝ))
            (max (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ))) *
            Real.log q) * ∑ l ∈ t, boundary (g l) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation _ hΩ hdisj]
  exact abs_mutualInfo_biUnion_biUnion_edge_circuit_le_max_min_depth_everyLine_properBox
    gs s f t g S₁ R₁ S₂ R₂ c D hD hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀ hproperS₂ hproperR₂ hgS₂ hgR₂

theorem mutualInfo_biUnion_union_right_le_add_min_colRow_log_bdry_of_everyLine_properBox
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L))
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S₁)
    (hR₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂)
    (hhS₂ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S₂)
    (hhR₂ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R₂) :
    mutualInformation Ω (s.biUnion f) (t.biUnion g ∪ u.biUnion h) ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) +
        (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) *
          (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hI := mutualInformation_le_add_vonNeumannEntropy Ω hΩ
    (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
  have hF := vonNeumannEntropy_biUnion_le_min_colRow_compl_log_sum_bdry_of_everyLine
    Ω hΩ s f S₁ R₁ hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀
  have hGH := vonNeumannEntropy_biUnion_union_biUnion_le_min_colRow_log_bdry_of_properBox
    Ω hΩ t g u h S₂ R₂ hproperS₂ hproperR₂ hgS₂ hgR₂ hhS₂ hhR₂
  linarith

theorem mutualInfo_biUnion_union_right_edge_circuit_le_add_min_depth_everyLine_properBox
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S₁)
    (hR₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂)
    (hhS₂ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S₂)
    (hhR₂ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R₂) :
    mutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g ∪ u.biUnion h) ≤
      (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) +
        (min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  have hI := mutualInformation_le_add_vonNeumannEntropy _ hΩ
    (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
  have hF := vonNeumannEntropy_biUnion_edge_circuit_le_min_depth_everyLine
    gs s f S₁ R₁ c D hD hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀
  have hGH := vonNeumannEntropy_biUnion_union_biUnion_edge_circuit_le_min_depth_properBox
    gs t g u h S₂ R₂ c D hD hproperS₂ hproperR₂ hgS₂ hgR₂ hhS₂ hhR₂
  linarith

theorem abs_mutualInfo_biUnion_union_le_max_min_colRow_log_bdry_of_everyLine_properBox
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L))
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S₁)
    (hR₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂)
    (hhS₂ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S₂)
    (hhR₂ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R₂) :
    |mutualInformation Ω (s.biUnion f) (t.biUnion g ∪ u.biUnion h)| ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) +
        (max (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hpos := mutualInfo_biUnion_union_right_le_add_min_colRow_log_bdry_of_everyLine_properBox
    Ω hΩ s f t g u h S₁ R₁ S₂ R₂ hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀
    hproperS₂ hproperR₂ hgS₂ hgR₂ hhS₂ hhR₂
  have hneg₁ := neg_mutualInformation_le_vonNeumannEntropy_union
    Ω hΩ (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
  rw [Finset.union_comm (s.biUnion f) (t.biUnion g ∪ u.biUnion h)] at hneg₁
  have hneg₂ := vonNeumannEntropy_biUnion₃_union_le_min_colRow_compl_log_bdry_of_everyLine
    Ω hΩ t g u h s f S₁ R₁ hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀
  have hbgh : 0 ≤ ∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m) :=
    add_nonneg (Finset.sum_nonneg (fun l _ => boundary_nonneg (g l)))
      (Finset.sum_nonneg (fun m _ => boundary_nonneg (h m)))
  have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
  have hle₁ :
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) *
          (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) ≤
        (max (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog) hbgh
  have hle₂ :
      (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) *
          (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) ≤
        (max (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog) hbgh
  rw [abs_le]
  constructor <;> linarith

theorem abs_mutualInfo_biUnion_union_edge_circuit_le_max_min_depth_everyLine_properBox
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S₁)
    (hR₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂)
    (hhS₂ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S₂)
    (hhR₂ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R₂) :
    |mutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g ∪ u.biUnion h)| ≤
      (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) +
        (min (2 * (D : ℝ))
            (max (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ))) *
            Real.log q) * (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  have hpos := mutualInfo_biUnion_union_right_edge_circuit_le_add_min_depth_everyLine_properBox
    gs s f t g u h S₁ R₁ S₂ R₂ c D hD hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀
    hproperS₂ hproperR₂ hgS₂ hgR₂ hhS₂ hhR₂
  have hneg₁ := neg_mutualInformation_le_vonNeumannEntropy_union
    _ hΩ (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
  rw [Finset.union_comm (s.biUnion f) (t.biUnion g ∪ u.biUnion h)] at hneg₁
  have hneg₂ := vonNeumannEntropy_biUnion₃_union_edge_circuit_le_min_depth_everyLine
    gs t g u h s f S₁ R₁ c D hD hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀
  have hbgh : 0 ≤ ∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m) :=
    add_nonneg (Finset.sum_nonneg (fun l _ => boundary_nonneg (g l)))
      (Finset.sum_nonneg (fun m _ => boundary_nonneg (h m)))
  have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
  have hle₁ :
      (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) ≤
        (min (2 * (D : ℝ))
            (max (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ))) *
            Real.log q) * (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_min_left _ (le_max_left _ _)) hlog) hbgh
  have hle₂ :
      (min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) ≤
        (min (2 * (D : ℝ))
            (max (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ))) *
            Real.log q) * (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_min_left _ (le_max_right _ _)) hlog) hbgh
  rw [abs_le]
  constructor <;> linarith

theorem condMutualInfo_biUnion_union_compl_le_add_min_colRow_log_bdry_of_everyLine_properBox
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    {u : Finset μ} {h : μ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g ∪ u.biUnion h))
    (S₁ R₁ S₂ R₂ : Finset (Fin L))
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S₁)
    (hR₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂)
    (hhS₂ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S₂)
    (hhR₂ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R₂) :
    conditionalMutualInformation Ω (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
        (s.biUnion f ∪ (t.biUnion g ∪ u.biUnion h))ᶜ ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) +
        (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) *
          (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation Ω hΩ hdisj]
  exact mutualInfo_biUnion_union_right_le_add_min_colRow_log_bdry_of_everyLine_properBox
    Ω hΩ s f t g u h S₁ R₁ S₂ R₂ hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀
    hproperS₂ hproperR₂ hgS₂ hgR₂ hhS₂ hhR₂

theorem condMutualInfo_biUnion_union_compl_edge_circuit_le_add_min_depth_everyLine_properBox
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    {u : Finset μ} {h : μ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g ∪ u.biUnion h))
    (S₁ R₁ S₂ R₂ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S₁)
    (hR₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂)
    (hhS₂ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S₂)
    (hhR₂ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R₂) :
    conditionalMutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
        (s.biUnion f ∪ (t.biUnion g ∪ u.biUnion h))ᶜ ≤
      (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) +
        (min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation _ hΩ hdisj]
  exact mutualInfo_biUnion_union_right_edge_circuit_le_add_min_depth_everyLine_properBox
    gs s f t g u h S₁ R₁ S₂ R₂ c D hD hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀
    hproperS₂ hproperR₂ hgS₂ hgR₂ hhS₂ hhR₂

theorem abs_condMutualInfo_biUnion_union_compl_le_max_min_colRow_bdry_of_everyLine_properBox
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    {u : Finset μ} {h : μ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g ∪ u.biUnion h))
    (S₁ R₁ S₂ R₂ : Finset (Fin L))
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S₁)
    (hR₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂)
    (hhS₂ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S₂)
    (hhR₂ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R₂) :
    |conditionalMutualInformation Ω (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
        (s.biUnion f ∪ (t.biUnion g ∪ u.biUnion h))ᶜ| ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) +
        (max (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation Ω hΩ hdisj]
  exact abs_mutualInfo_biUnion_union_le_max_min_colRow_log_bdry_of_everyLine_properBox
    Ω hΩ s f t g u h S₁ R₁ S₂ R₂ hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀
    hproperS₂ hproperR₂ hgS₂ hgR₂ hhS₂ hhR₂

theorem abs_condMutualInfo_biUnion_union_compl_edge_circuit_le_max_depth_everyLine_properBox
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    {u : Finset μ} {h : μ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g ∪ u.biUnion h))
    (S₁ R₁ S₂ R₂ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S₁)
    (hR₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂)
    (hhS₂ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S₂)
    (hhR₂ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R₂) :
    |conditionalMutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
        (s.biUnion f ∪ (t.biUnion g ∪ u.biUnion h))ᶜ| ≤
      (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) +
        (min (2 * (D : ℝ))
            (max (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ))) *
            Real.log q) * (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation _ hΩ hdisj]
  exact abs_mutualInfo_biUnion_union_edge_circuit_le_max_min_depth_everyLine_properBox
    gs s f t g u h S₁ R₁ S₂ R₂ c D hD hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀
    hproperS₂ hproperR₂ hgS₂ hgR₂ hhS₂ hhR₂

theorem vonNeumannEntropy_biUnion_union_biUnion_le_min_box_compl_log_bdry_of_everyLine₂
    {q : ℕ} {ι κ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L))
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S₁)
    (hR₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R₁)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S₂)
    (hR₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R₂) :
    vonNeumannEntropy Ω (s.biUnion f ∪ t.biUnion g) ≤
      (min (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l)) := by
  rcases le_total (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) with
    h12 | h21
  · rw [min_eq_left h12, Finset.union_comm (s.biUnion f) (t.biUnion g)]
    have h1 := vonNeumannEntropy_biUnion_union_biUnion_le_min_colRow_compl_log_bdry_of_everyLine
      Ω hΩ t g s f S₁ R₁ hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀
    linarith
  · rw [min_eq_right h21]
    exact vonNeumannEntropy_biUnion_union_biUnion_le_min_colRow_compl_log_bdry_of_everyLine
      Ω hΩ s f t g S₂ R₂ hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀

theorem vonNeumannEntropy_biUnion_union_biUnion_edge_circuit_le_min_depth_everyLine₂
    {q : ℕ} {ι κ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S₁)
    (hR₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R₁)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S₂)
    (hR₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R₂) :
    vonNeumannEntropy (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f ∪ t.biUnion g) ≤
      (min (2 * (D : ℝ))
          (min (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ))) *
          Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ))
      (min (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ))) with
    hD_le | hbox_le
  · rw [min_eq_left hD_le]
    exact vonNeumannEntropy_biUnion_union_biUnion_edge_circuit_le_add_sum_boundary
      gs s f t g c D hD
  · rw [min_eq_right hbox_le]
    exact vonNeumannEntropy_biUnion_union_biUnion_le_min_box_compl_log_bdry_of_everyLine₂
      _ hΩ s f t g S₁ R₁ S₂ R₂ hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀
      hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀

theorem vonNeumannEntropy_biUnion₃_union_le_min_box_compl_log_bdry_of_everyLine₂
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L))
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₁g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S₁)
    (hR₁g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R₁)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrowh₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcolh₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hS₂h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S₂)
    (hR₂h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R₂) :
    vonNeumannEntropy Ω (s.biUnion f ∪ t.biUnion g ∪ u.biUnion h) ≤
      (min (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  rcases le_total (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) with
    h12 | h21
  · rw [min_eq_left h12]
    have hcomm : s.biUnion f ∪ t.biUnion g ∪ u.biUnion h =
        s.biUnion f ∪ u.biUnion h ∪ t.biUnion g := by
      rw [Finset.union_assoc, Finset.union_comm (t.biUnion g) (u.biUnion h), ← Finset.union_assoc]
    rw [hcomm]
    have h1 := vonNeumannEntropy_biUnion₃_union_le_min_colRow_compl_log_bdry_of_everyLine
      Ω hΩ s f u h t g S₁ R₁ hl₀ hrowg₀ hcolg₀ hS₁g₀ hR₁g₀
    linarith
  · rw [min_eq_right h21]
    exact vonNeumannEntropy_biUnion₃_union_le_min_colRow_compl_log_bdry_of_everyLine
      Ω hΩ s f t g u h S₂ R₂ hm₀ hrowh₀ hcolh₀ hS₂h₀ hR₂h₀

theorem vonNeumannEntropy_biUnion₃_union_edge_circuit_le_min_depth_everyLine₂
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₁g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S₁)
    (hR₁g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R₁)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrowh₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcolh₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hS₂h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S₂)
    (hR₂h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R₂) :
    vonNeumannEntropy (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f ∪ t.biUnion g ∪ u.biUnion h) ≤
      (min (2 * (D : ℝ))
          (min (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ))) *
          Real.log q) *
        (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rcases le_total (2 * (D : ℝ))
      (min (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ))) with
    hD_le | hbox_le
  · rw [min_eq_left hD_le]
    exact vonNeumannEntropy_biUnion₃_union_edge_circuit_le_add_sum_boundary gs s f t g u h c D hD
  · rw [min_eq_right hbox_le]
    exact vonNeumannEntropy_biUnion₃_union_le_min_box_compl_log_bdry_of_everyLine₂
      _ hΩ s f t g u h S₁ R₁ S₂ R₂ hl₀ hrowg₀ hcolg₀ hS₁g₀ hR₁g₀
      hm₀ hrowh₀ hcolh₀ hS₂h₀ hR₂h₀

theorem mutualInfo_biUnion_union_right_le_add_min_colRow_log_bdry_of_properBox_everyLine₂
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S₂)
    (hR₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R₂)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrowh₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcolh₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hS₃h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S₃)
    (hR₃h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R₃) :
    mutualInformation Ω (s.biUnion f) (t.biUnion g ∪ u.biUnion h) ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) +
        (min (min (S₂.card : ℝ) (R₂.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ)) *
            Real.log q) *
          (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hI := mutualInformation_le_add_vonNeumannEntropy Ω hΩ
    (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
  have hF := vonNeumannEntropy_biUnion_le_min_colSupport_rowSupport_log_sum_bdry_of_properBox
    Ω hΩ s f S₁ R₁ hproperS₁ hproperR₁ hfS₁ hfR₁
  have hGH := vonNeumannEntropy_biUnion_union_biUnion_le_min_box_compl_log_bdry_of_everyLine₂
    Ω hΩ t g u h S₂ R₂ S₃ R₃ hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀ hm₀ hrowh₀ hcolh₀ hS₃h₀ hR₃h₀
  linarith

theorem mutualInfo_biUnion_union_right_edge_circuit_le_add_min_depth_properBox_everyLine₂
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S₂)
    (hR₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R₂)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrowh₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcolh₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hS₃h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S₃)
    (hR₃h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R₃) :
    mutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g ∪ u.biUnion h) ≤
      (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) +
        (min (2 * (D : ℝ))
            (min (min (S₂.card : ℝ) (R₂.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ))) *
            Real.log q) *
          (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  have hI := mutualInformation_le_add_vonNeumannEntropy _ hΩ
    (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
  have hF := vonNeumannEntropy_biUnion_edge_circuit_le_min_depth_properBox
    gs s f S₁ R₁ c D hD hproperS₁ hproperR₁ hfS₁ hfR₁
  have hGH := vonNeumannEntropy_biUnion_union_biUnion_edge_circuit_le_min_depth_everyLine₂
    gs t g u h S₂ R₂ S₃ R₃ c D hD hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀
    hm₀ hrowh₀ hcolh₀ hS₃h₀ hR₃h₀
  linarith

theorem abs_mutualInfo_biUnion_union_le_max_min_colRow_log_bdry_of_properBox_everyLine₂
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S₂)
    (hR₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R₂)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrowh₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcolh₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hS₃h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S₃)
    (hR₃h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R₃) :
    |mutualInformation Ω (s.biUnion f) (t.biUnion g ∪ u.biUnion h)| ≤
      (max (min (S₁.card : ℝ) (R₁.card : ℝ))
          (min (min (S₂.card : ℝ) (R₂.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ))) *
          Real.log q) * ∑ k ∈ s, boundary (f k) +
        (min (min (S₂.card : ℝ) (R₂.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ)) *
            Real.log q) *
          (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hpos := mutualInfo_biUnion_union_right_le_add_min_colRow_log_bdry_of_properBox_everyLine₂
    Ω hΩ s f t g u h S₁ R₁ S₂ R₂ S₃ R₃ hproperS₁ hproperR₁ hfS₁ hfR₁
    hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀ hm₀ hrowh₀ hcolh₀ hS₃h₀ hR₃h₀
  have hneg₁ := neg_mutualInformation_le_vonNeumannEntropy_union
    Ω hΩ (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
  rw [← Finset.union_assoc] at hneg₁
  have hneg₂ := vonNeumannEntropy_biUnion₃_union_le_min_box_compl_log_bdry_of_everyLine₂
    Ω hΩ s f t g u h S₂ R₂ S₃ R₃ hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀
    hm₀ hrowh₀ hcolh₀ hS₃h₀ hR₃h₀
  have hbf : 0 ≤ ∑ k ∈ s, boundary (f k) :=
    Finset.sum_nonneg (fun k _ => boundary_nonneg (f k))
  have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
  have hle₁ :
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) ≤
        (max (min (S₁.card : ℝ) (R₁.card : ℝ))
            (min (min (S₂.card : ℝ) (R₂.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ))) *
            Real.log q) * ∑ k ∈ s, boundary (f k) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog) hbf
  have hle₂ :
      (min (min (S₂.card : ℝ) (R₂.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ)) *
          Real.log q) * ∑ k ∈ s, boundary (f k) ≤
        (max (min (S₁.card : ℝ) (R₁.card : ℝ))
            (min (min (S₂.card : ℝ) (R₂.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ))) *
            Real.log q) * ∑ k ∈ s, boundary (f k) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog) hbf
  rw [abs_le]
  constructor <;> linarith

theorem abs_mutualInfo_biUnion_union_edge_circuit_le_max_min_depth_properBox_everyLine₂
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S₂)
    (hR₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R₂)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrowh₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcolh₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hS₃h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S₃)
    (hR₃h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R₃) :
    |mutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g ∪ u.biUnion h)| ≤
      (min (2 * (D : ℝ))
          (max (min (S₁.card : ℝ) (R₁.card : ℝ))
            (min (min (S₂.card : ℝ) (R₂.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ)))) *
          Real.log q) * ∑ k ∈ s, boundary (f k) +
        (min (2 * (D : ℝ))
            (min (min (S₂.card : ℝ) (R₂.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ))) *
            Real.log q) *
          (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  have hpos := mutualInfo_biUnion_union_right_edge_circuit_le_add_min_depth_properBox_everyLine₂
    gs s f t g u h S₁ R₁ S₂ R₂ S₃ R₃ c D hD hproperS₁ hproperR₁ hfS₁ hfR₁
    hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀ hm₀ hrowh₀ hcolh₀ hS₃h₀ hR₃h₀
  have hneg₁ := neg_mutualInformation_le_vonNeumannEntropy_union
    _ hΩ (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
  rw [← Finset.union_assoc] at hneg₁
  have hneg₂ := vonNeumannEntropy_biUnion₃_union_edge_circuit_le_min_depth_everyLine₂
    gs s f t g u h S₂ R₂ S₃ R₃ c D hD hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀
    hm₀ hrowh₀ hcolh₀ hS₃h₀ hR₃h₀
  have hbf : 0 ≤ ∑ k ∈ s, boundary (f k) :=
    Finset.sum_nonneg (fun k _ => boundary_nonneg (f k))
  have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
  have hle₁ :
      (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) ≤
        (min (2 * (D : ℝ))
            (max (min (S₁.card : ℝ) (R₁.card : ℝ))
              (min (min (S₂.card : ℝ) (R₂.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ)))) *
            Real.log q) * ∑ k ∈ s, boundary (f k) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_min_left _ (le_max_left _ _)) hlog) hbf
  have hle₂ :
      (min (2 * (D : ℝ))
          (min (min (S₂.card : ℝ) (R₂.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ))) *
          Real.log q) * ∑ k ∈ s, boundary (f k) ≤
        (min (2 * (D : ℝ))
            (max (min (S₁.card : ℝ) (R₁.card : ℝ))
              (min (min (S₂.card : ℝ) (R₂.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ)))) *
            Real.log q) * ∑ k ∈ s, boundary (f k) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_min_left _ (le_max_right _ _)) hlog) hbf
  rw [abs_le]
  constructor <;> linarith

theorem condMutualInfo_biUnion_union_compl_le_add_min_colRow_log_bdry_of_properBox_everyLine₂
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    {u : Finset μ} {h : μ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g ∪ u.biUnion h))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S₂)
    (hR₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R₂)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrowh₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcolh₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hS₃h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S₃)
    (hR₃h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R₃) :
    conditionalMutualInformation Ω (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
        (s.biUnion f ∪ (t.biUnion g ∪ u.biUnion h))ᶜ ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) +
        (min (min (S₂.card : ℝ) (R₂.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ)) *
            Real.log q) *
          (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation Ω hΩ hdisj]
  exact mutualInfo_biUnion_union_right_le_add_min_colRow_log_bdry_of_properBox_everyLine₂
    Ω hΩ s f t g u h S₁ R₁ S₂ R₂ S₃ R₃ hproperS₁ hproperR₁ hfS₁ hfR₁
    hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀ hm₀ hrowh₀ hcolh₀ hS₃h₀ hR₃h₀

theorem condMutualInfo_biUnion_union_compl_edge_circuit_le_add_min_depth_properBox_everyLine₂
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    {u : Finset μ} {h : μ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g ∪ u.biUnion h))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S₂)
    (hR₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R₂)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrowh₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcolh₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hS₃h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S₃)
    (hR₃h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R₃) :
    conditionalMutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
        (s.biUnion f ∪ (t.biUnion g ∪ u.biUnion h))ᶜ ≤
      (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) +
        (min (2 * (D : ℝ))
            (min (min (S₂.card : ℝ) (R₂.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ))) *
            Real.log q) *
          (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation _ hΩ hdisj]
  exact mutualInfo_biUnion_union_right_edge_circuit_le_add_min_depth_properBox_everyLine₂
    gs s f t g u h S₁ R₁ S₂ R₂ S₃ R₃ c D hD hproperS₁ hproperR₁ hfS₁ hfR₁
    hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀ hm₀ hrowh₀ hcolh₀ hS₃h₀ hR₃h₀

theorem abs_condMutualInfo_biUnion_union_compl_le_max_min_colRow_bdry_of_properBox_everyLine₂
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    {u : Finset μ} {h : μ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g ∪ u.biUnion h))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S₂)
    (hR₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R₂)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrowh₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcolh₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hS₃h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S₃)
    (hR₃h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R₃) :
    |conditionalMutualInformation Ω (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
        (s.biUnion f ∪ (t.biUnion g ∪ u.biUnion h))ᶜ| ≤
      (max (min (S₁.card : ℝ) (R₁.card : ℝ))
          (min (min (S₂.card : ℝ) (R₂.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ))) *
          Real.log q) * ∑ k ∈ s, boundary (f k) +
        (min (min (S₂.card : ℝ) (R₂.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ)) *
            Real.log q) *
          (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation Ω hΩ hdisj]
  exact abs_mutualInfo_biUnion_union_le_max_min_colRow_log_bdry_of_properBox_everyLine₂
    Ω hΩ s f t g u h S₁ R₁ S₂ R₂ S₃ R₃ hproperS₁ hproperR₁ hfS₁ hfR₁
    hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀ hm₀ hrowh₀ hcolh₀ hS₃h₀ hR₃h₀

theorem abs_condMutualInfo_biUnion_union_compl_edge_circuit_le_max_depth_properBox_everyLine₂
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    {u : Finset μ} {h : μ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g ∪ u.biUnion h))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S₂)
    (hR₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R₂)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrowh₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcolh₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hS₃h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S₃)
    (hR₃h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R₃) :
    |conditionalMutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
        (s.biUnion f ∪ (t.biUnion g ∪ u.biUnion h))ᶜ| ≤
      (min (2 * (D : ℝ))
          (max (min (S₁.card : ℝ) (R₁.card : ℝ))
            (min (min (S₂.card : ℝ) (R₂.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ)))) *
          Real.log q) * ∑ k ∈ s, boundary (f k) +
        (min (2 * (D : ℝ))
            (min (min (S₂.card : ℝ) (R₂.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ))) *
            Real.log q) *
          (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation _ hΩ hdisj]
  exact abs_mutualInfo_biUnion_union_edge_circuit_le_max_min_depth_properBox_everyLine₂
    gs s f t g u h S₁ R₁ S₂ R₂ S₃ R₃ c D hD hproperS₁ hproperR₁ hfS₁ hfR₁
    hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀ hm₀ hrowh₀ hcolh₀ hS₃h₀ hR₃h₀

theorem condMutualInfo_biUnion₃_le_add_min_colRow_compl_log_bdry_of_everyLine₂
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L))
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S₁)
    (hR₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R₁)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S₂)
    (hR₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R₂) :
    conditionalMutualInformation Ω (s.biUnion f) (t.biUnion g) (u.biUnion h) ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) +
        (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * ∑ l ∈ t, boundary (g l) +
        ((min (S₁.card : ℝ) (R₁.card : ℝ) + min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          ∑ m ∈ u, boundary (h m) := by
  have hpos := conditionalMutualInformation_le_add_vonNeumannEntropy_union
    Ω hΩ (s.biUnion f) (t.biUnion g) (u.biUnion h)
  rw [Finset.union_comm (s.biUnion f) (u.biUnion h),
    Finset.union_comm (t.biUnion g) (u.biUnion h)] at hpos
  have hFH := vonNeumannEntropy_biUnion_union_biUnion_le_min_colRow_compl_log_bdry_of_everyLine
    Ω hΩ u h s f S₁ R₁ hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀
  have hGH := vonNeumannEntropy_biUnion_union_biUnion_le_min_colRow_compl_log_bdry_of_everyLine
    Ω hΩ u h t g S₂ R₂ hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀
  linarith

theorem condMutualInfo_biUnion₃_edge_circuit_le_add_min_depth_everyLine₂
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S₁)
    (hR₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R₁)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S₂)
    (hR₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R₂) :
    conditionalMutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g) (u.biUnion h) ≤
      (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) +
        (min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          ∑ l ∈ t, boundary (g l) +
        ((min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) +
            min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ))) * Real.log q) *
          ∑ m ∈ u, boundary (h m) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  have hpos := conditionalMutualInformation_le_add_vonNeumannEntropy_union
    _ hΩ (s.biUnion f) (t.biUnion g) (u.biUnion h)
  rw [Finset.union_comm (s.biUnion f) (u.biUnion h),
    Finset.union_comm (t.biUnion g) (u.biUnion h)] at hpos
  have hFH := vonNeumannEntropy_biUnion_union_biUnion_edge_circuit_le_min_depth_everyLine
    gs u h s f S₁ R₁ c D hD hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀
  have hGH := vonNeumannEntropy_biUnion_union_biUnion_edge_circuit_le_min_depth_everyLine
    gs u h t g S₂ R₂ c D hD hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀
  linarith

theorem neg_condMutualInfo_biUnion₃_le_add_min_colRow_log_bdry_of_everyLine₂_properBox
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L))
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S₁)
    (hR₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R₁)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S₂)
    (hR₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hhS₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S₃)
    (hhR₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R₃) :
    -conditionalMutualInformation Ω (s.biUnion f) (t.biUnion g) (u.biUnion h) ≤
      (min (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l)) +
        ((min (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) +
            min (S₃.card : ℝ) (R₃.card : ℝ)) * Real.log q) *
          ∑ m ∈ u, boundary (h m) := by
  have hneg := neg_conditionalMutualInformation_le_add_vonNeumannEntropy_union₃
    Ω hΩ (s.biUnion f) (t.biUnion g) (u.biUnion h)
  have hcomm : s.biUnion f ∪ t.biUnion g ∪ u.biUnion h =
      u.biUnion h ∪ s.biUnion f ∪ t.biUnion g := by
    rw [Finset.union_comm (s.biUnion f ∪ t.biUnion g) (u.biUnion h), Finset.union_assoc]
  rw [hcomm] at hneg
  have hFGH := vonNeumannEntropy_biUnion₃_union_le_min_box_compl_log_bdry_of_everyLine₂
    Ω hΩ u h s f t g S₁ R₁ S₂ R₂ hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀
    hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀
  have hH := vonNeumannEntropy_biUnion_le_min_colSupport_rowSupport_log_sum_bdry_of_properBox
    Ω hΩ u h S₃ R₃ hproperS₃ hproperR₃ hhS₃ hhR₃
  linarith

theorem neg_condMutualInfo_biUnion₃_edge_circuit_le_add_min_depth_everyLine₂_properBox
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S₁)
    (hR₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R₁)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S₂)
    (hR₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hhS₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S₃)
    (hhR₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R₃) :
    -conditionalMutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g) (u.biUnion h) ≤
      (min (2 * (D : ℝ))
          (min (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ))) *
          Real.log q) * (∑ k ∈ s, boundary (f k) + ∑ l ∈ t, boundary (g l)) +
        ((min (2 * (D : ℝ))
              (min (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ))) +
            min (2 * (D : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ))) * Real.log q) *
          ∑ m ∈ u, boundary (h m) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  have hneg := neg_conditionalMutualInformation_le_add_vonNeumannEntropy_union₃
    _ hΩ (s.biUnion f) (t.biUnion g) (u.biUnion h)
  have hcomm : s.biUnion f ∪ t.biUnion g ∪ u.biUnion h =
      u.biUnion h ∪ s.biUnion f ∪ t.biUnion g := by
    rw [Finset.union_comm (s.biUnion f ∪ t.biUnion g) (u.biUnion h), Finset.union_assoc]
  rw [hcomm] at hneg
  have hFGH := vonNeumannEntropy_biUnion₃_union_edge_circuit_le_min_depth_everyLine₂
    gs u h s f t g S₁ R₁ S₂ R₂ c D hD hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀
    hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀
  have hH := vonNeumannEntropy_biUnion_edge_circuit_le_min_depth_properBox
    gs u h S₃ R₃ c D hD hproperS₃ hproperR₃ hhS₃ hhR₃
  linarith

theorem abs_condMutualInfo_biUnion₃_le_max_min_colRow_log_bdry_of_everyLine₂_properBox
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L))
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S₁)
    (hR₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R₁)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S₂)
    (hR₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hhS₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S₃)
    (hhR₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R₃) :
    |conditionalMutualInformation Ω (s.biUnion f) (t.biUnion g) (u.biUnion h)| ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) +
        (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * ∑ l ∈ t, boundary (g l) +
        (max (min (S₁.card : ℝ) (R₁.card : ℝ) + min (S₂.card : ℝ) (R₂.card : ℝ))
            (min (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) +
              min (S₃.card : ℝ) (R₃.card : ℝ)) * Real.log q) *
          ∑ m ∈ u, boundary (h m) := by
  have hpos := condMutualInfo_biUnion₃_le_add_min_colRow_compl_log_bdry_of_everyLine₂
    Ω hΩ s f t g u h S₁ R₁ S₂ R₂ hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀
    hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀
  have hneg := neg_condMutualInfo_biUnion₃_le_add_min_colRow_log_bdry_of_everyLine₂_properBox
    Ω hΩ s f t g u h S₁ R₁ S₂ R₂ S₃ R₃ hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀
    hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀ hproperS₃ hproperR₃ hhS₃ hhR₃
  have hbf : 0 ≤ ∑ k ∈ s, boundary (f k) :=
    Finset.sum_nonneg (fun k _ => boundary_nonneg (f k))
  have hbg : 0 ≤ ∑ l ∈ t, boundary (g l) :=
    Finset.sum_nonneg (fun l _ => boundary_nonneg (g l))
  have hbh : 0 ≤ ∑ m ∈ u, boundary (h m) :=
    Finset.sum_nonneg (fun m _ => boundary_nonneg (h m))
  have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
  have hle_f :
      (min (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) ≤
        (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hlog) hbf
  have hle_g :
      (min (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          ∑ l ∈ t, boundary (g l) ≤
        (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * ∑ l ∈ t, boundary (g l) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hlog) hbg
  have hle_h₁ :
      ((min (S₁.card : ℝ) (R₁.card : ℝ) + min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          ∑ m ∈ u, boundary (h m) ≤
        (max (min (S₁.card : ℝ) (R₁.card : ℝ) + min (S₂.card : ℝ) (R₂.card : ℝ))
            (min (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) +
              min (S₃.card : ℝ) (R₃.card : ℝ)) * Real.log q) *
          ∑ m ∈ u, boundary (h m) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog) hbh
  have hle_h₂ :
      ((min (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) +
          min (S₃.card : ℝ) (R₃.card : ℝ)) * Real.log q) *
          ∑ m ∈ u, boundary (h m) ≤
        (max (min (S₁.card : ℝ) (R₁.card : ℝ) + min (S₂.card : ℝ) (R₂.card : ℝ))
            (min (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) +
              min (S₃.card : ℝ) (R₃.card : ℝ)) * Real.log q) *
          ∑ m ∈ u, boundary (h m) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog) hbh
  rw [abs_le]
  constructor <;> linarith

theorem abs_condMutualInfo_biUnion₃_edge_circuit_le_max_min_depth_everyLine₂_properBox
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S₁)
    (hR₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R₁)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S₂)
    (hR₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hhS₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S₃)
    (hhR₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R₃) :
    |conditionalMutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g) (u.biUnion h)| ≤
      (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) +
        (min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          ∑ l ∈ t, boundary (g l) +
        (max (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) +
              min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)))
            (min (2 * (D : ℝ))
                (min (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ))) +
              min (2 * (D : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ))) * Real.log q) *
          ∑ m ∈ u, boundary (h m) := by
  have hpos := condMutualInfo_biUnion₃_edge_circuit_le_add_min_depth_everyLine₂
    gs s f t g u h S₁ R₁ S₂ R₂ c D hD hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀
    hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀
  have hneg := neg_condMutualInfo_biUnion₃_edge_circuit_le_add_min_depth_everyLine₂_properBox
    gs s f t g u h S₁ R₁ S₂ R₂ S₃ R₃ c D hD hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀
    hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀ hproperS₃ hproperR₃ hhS₃ hhR₃
  have hbf : 0 ≤ ∑ k ∈ s, boundary (f k) :=
    Finset.sum_nonneg (fun k _ => boundary_nonneg (f k))
  have hbg : 0 ≤ ∑ l ∈ t, boundary (g l) :=
    Finset.sum_nonneg (fun l _ => boundary_nonneg (g l))
  have hbh : 0 ≤ ∑ m ∈ u, boundary (h m) :=
    Finset.sum_nonneg (fun m _ => boundary_nonneg (h m))
  have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
  have hle_f :
      (min (2 * (D : ℝ))
          (min (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ))) *
          Real.log q) * ∑ k ∈ s, boundary (f k) ≤
        (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_min_left _ (min_le_left _ _)) hlog) hbf
  have hle_g :
      (min (2 * (D : ℝ))
          (min (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ))) *
          Real.log q) * ∑ l ∈ t, boundary (g l) ≤
        (min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          ∑ l ∈ t, boundary (g l) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_min_left _ (min_le_right _ _)) hlog) hbg
  have hle_h₁ :
      ((min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) +
          min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ))) * Real.log q) *
          ∑ m ∈ u, boundary (h m) ≤
        (max (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) +
              min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)))
            (min (2 * (D : ℝ))
                (min (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ))) +
              min (2 * (D : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ))) * Real.log q) *
          ∑ m ∈ u, boundary (h m) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog) hbh
  have hle_h₂ :
      ((min (2 * (D : ℝ))
            (min (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ))) +
          min (2 * (D : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ))) * Real.log q) *
          ∑ m ∈ u, boundary (h m) ≤
        (max (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) +
              min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)))
            (min (2 * (D : ℝ))
                (min (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ))) +
              min (2 * (D : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ))) * Real.log q) *
          ∑ m ∈ u, boundary (h m) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog) hbh
  rw [abs_le]
  constructor <;> linarith

theorem tripartiteInfo_biUnion₃_le_add_min_colRow_log_bdry_of_properBox_everyLine₂
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S₂)
    (hR₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R₂)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrowh₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcolh₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hS₃h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S₃)
    (hR₃h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R₃) :
    tripartiteInformation Ω (s.biUnion f) (t.biUnion g) (u.biUnion h) ≤
      ((min (S₁.card : ℝ) (R₁.card : ℝ) +
          min (min (S₂.card : ℝ) (R₂.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ))) *
          Real.log q) * ∑ k ∈ s, boundary (f k) +
        ((min (S₂.card : ℝ) (R₂.card : ℝ) +
            min (min (S₂.card : ℝ) (R₂.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ))) *
            Real.log q) * ∑ l ∈ t, boundary (g l) +
        ((min (S₃.card : ℝ) (R₃.card : ℝ) +
            min (min (S₂.card : ℝ) (R₂.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ))) *
            Real.log q) * ∑ m ∈ u, boundary (h m) := by
  have hI3 := tripartiteInformation_le_add_vonNeumannEntropy_union
    Ω hΩ (s.biUnion f) (t.biUnion g) (u.biUnion h)
  have hF := vonNeumannEntropy_biUnion_le_min_colSupport_rowSupport_log_sum_bdry_of_properBox
    Ω hΩ s f S₁ R₁ hproperS₁ hproperR₁ hfS₁ hfR₁
  have hG := vonNeumannEntropy_biUnion_le_min_colRow_compl_log_sum_bdry_of_everyLine
    Ω hΩ t g S₂ R₂ hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀
  have hH := vonNeumannEntropy_biUnion_le_min_colRow_compl_log_sum_bdry_of_everyLine
    Ω hΩ u h S₃ R₃ hm₀ hrowh₀ hcolh₀ hS₃h₀ hR₃h₀
  have hFGH := vonNeumannEntropy_biUnion₃_union_le_min_box_compl_log_bdry_of_everyLine₂
    Ω hΩ s f t g u h S₂ R₂ S₃ R₃ hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀
    hm₀ hrowh₀ hcolh₀ hS₃h₀ hR₃h₀
  linarith

theorem tripartiteInfo_biUnion₃_edge_circuit_le_add_min_depth_properBox_everyLine₂
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S₂)
    (hR₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R₂)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrowh₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcolh₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hS₃h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S₃)
    (hR₃h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R₃) :
    tripartiteInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g) (u.biUnion h) ≤
      ((min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) +
          min (2 * (D : ℝ))
            (min (min (S₂.card : ℝ) (R₂.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ)))) *
          Real.log q) * ∑ k ∈ s, boundary (f k) +
        ((min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) +
            min (2 * (D : ℝ))
              (min (min (S₂.card : ℝ) (R₂.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ)))) *
            Real.log q) * ∑ l ∈ t, boundary (g l) +
        ((min (2 * (D : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ)) +
            min (2 * (D : ℝ))
              (min (min (S₂.card : ℝ) (R₂.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ)))) *
            Real.log q) * ∑ m ∈ u, boundary (h m) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  have hI3 := tripartiteInformation_le_add_vonNeumannEntropy_union
    _ hΩ (s.biUnion f) (t.biUnion g) (u.biUnion h)
  have hF := vonNeumannEntropy_biUnion_edge_circuit_le_min_depth_properBox
    gs s f S₁ R₁ c D hD hproperS₁ hproperR₁ hfS₁ hfR₁
  have hG := vonNeumannEntropy_biUnion_edge_circuit_le_min_depth_everyLine
    gs t g S₂ R₂ c D hD hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀
  have hH := vonNeumannEntropy_biUnion_edge_circuit_le_min_depth_everyLine
    gs u h S₃ R₃ c D hD hm₀ hrowh₀ hcolh₀ hS₃h₀ hR₃h₀
  have hFGH := vonNeumannEntropy_biUnion₃_union_edge_circuit_le_min_depth_everyLine₂
    gs s f t g u h S₂ R₂ S₃ R₃ c D hD hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀
    hm₀ hrowh₀ hcolh₀ hS₃h₀ hR₃h₀
  linarith

theorem mutualInformation_nonneg_of_disjoint
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A B : Finset (Vertex L)) (hAB : Disjoint A B) :
    0 ≤ mutualInformation Ω A B := by
  have hsub := vonNeumannEntropy_union_le_add Ω hΩ A B hAB
  linarith [show mutualInformation Ω A B =
    vonNeumannEntropy Ω A + vonNeumannEntropy Ω B - vonNeumannEntropy Ω (A ∪ B) from rfl]

theorem abs_mutualInformation_eq_of_disjoint
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A B : Finset (Vertex L)) (hAB : Disjoint A B) :
    |mutualInformation Ω A B| = mutualInformation Ω A B :=
  abs_of_nonneg (mutualInformation_nonneg_of_disjoint Ω hΩ A B hAB)

theorem abs_mutualInfo_biUnion_union_le_add_min_colRow_log_bdry_of_disjoint_properBox_everyLine₂
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g ∪ u.biUnion h))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S₂)
    (hR₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R₂)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrowh₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcolh₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hS₃h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S₃)
    (hR₃h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R₃) :
    |mutualInformation Ω (s.biUnion f) (t.biUnion g ∪ u.biUnion h)| ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) +
        (min (min (S₂.card : ℝ) (R₂.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ)) *
            Real.log q) *
          (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  rw [abs_mutualInformation_eq_of_disjoint Ω hΩ _ _ hdisj]
  exact mutualInfo_biUnion_union_right_le_add_min_colRow_log_bdry_of_properBox_everyLine₂
    Ω hΩ s f t g u h S₁ R₁ S₂ R₂ S₃ R₃ hproperS₁ hproperR₁ hfS₁ hfR₁
    hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀ hm₀ hrowh₀ hcolh₀ hS₃h₀ hR₃h₀

theorem abs_mutualInfo_biUnion_union_edge_circuit_le_add_min_depth_disjoint_properBox_everyLine₂
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g ∪ u.biUnion h))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S₂)
    (hR₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R₂)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrowh₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcolh₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hS₃h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S₃)
    (hR₃h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R₃) :
    |mutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g ∪ u.biUnion h)| ≤
      (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) +
        (min (2 * (D : ℝ))
            (min (min (S₂.card : ℝ) (R₂.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ))) *
            Real.log q) *
          (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rw [abs_mutualInformation_eq_of_disjoint _ hΩ _ _ hdisj]
  exact mutualInfo_biUnion_union_right_edge_circuit_le_add_min_depth_properBox_everyLine₂
    gs s f t g u h S₁ R₁ S₂ R₂ S₃ R₃ c D hD hproperS₁ hproperR₁ hfS₁ hfR₁
    hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀ hm₀ hrowh₀ hcolh₀ hS₃h₀ hR₃h₀

theorem abs_condMutualInfo_biUnion_union_compl_le_add_min_colRow_bdry_of_properBox_everyLine₂
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    {u : Finset μ} {h : μ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g ∪ u.biUnion h))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S₂)
    (hR₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R₂)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrowh₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcolh₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hS₃h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S₃)
    (hR₃h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R₃) :
    |conditionalMutualInformation Ω (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
        (s.biUnion f ∪ (t.biUnion g ∪ u.biUnion h))ᶜ| ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) +
        (min (min (S₂.card : ℝ) (R₂.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ)) *
            Real.log q) *
          (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation Ω hΩ hdisj]
  exact abs_mutualInfo_biUnion_union_le_add_min_colRow_log_bdry_of_disjoint_properBox_everyLine₂
    Ω hΩ s f t g u h hdisj S₁ R₁ S₂ R₂ S₃ R₃ hproperS₁ hproperR₁ hfS₁ hfR₁
    hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀ hm₀ hrowh₀ hcolh₀ hS₃h₀ hR₃h₀

theorem abs_condMutualInfo_biUnion_union_compl_edge_circuit_le_add_min_depth_properBox_everyLine₂
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    {u : Finset μ} {h : μ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g ∪ u.biUnion h))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S₂)
    (hR₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R₂)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrowh₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcolh₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hS₃h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S₃)
    (hR₃h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R₃) :
    |conditionalMutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
        (s.biUnion f ∪ (t.biUnion g ∪ u.biUnion h))ᶜ| ≤
      (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) +
        (min (2 * (D : ℝ))
            (min (min (S₂.card : ℝ) (R₂.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ))) *
            Real.log q) *
          (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation _ hΩ hdisj]
  exact abs_mutualInfo_biUnion_union_edge_circuit_le_add_min_depth_disjoint_properBox_everyLine₂
    gs s f t g u h hdisj S₁ R₁ S₂ R₂ S₃ R₃ c D hD hproperS₁ hproperR₁ hfS₁ hfR₁
    hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀ hm₀ hrowh₀ hcolh₀ hS₃h₀ hR₃h₀

theorem vonNeumannEntropy_biUnion_union_biUnion_le_add_min_colRow_log_bdry_of_disjoint_properBox₂
    {q : ℕ} {ι κ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g))
    (S₁ R₁ S₂ R₂ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂) :
    vonNeumannEntropy Ω (s.biUnion f ∪ t.biUnion g) ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) +
        (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * ∑ l ∈ t, boundary (g l) := by
  have hsub := vonNeumannEntropy_union_le_add Ω hΩ (s.biUnion f) (t.biUnion g) hdisj
  have hf := vonNeumannEntropy_biUnion_le_min_colSupport_rowSupport_log_sum_bdry_of_properBox
    Ω hΩ s f S₁ R₁ hproperS₁ hproperR₁ hfS₁ hfR₁
  have hg := vonNeumannEntropy_biUnion_le_min_colSupport_rowSupport_log_sum_bdry_of_properBox
    Ω hΩ t g S₂ R₂ hproperS₂ hproperR₂ hgS₂ hgR₂
  linarith

theorem vonNeumannEntropy_biUnion_union_biUnion_edge_circuit_le_add_min_depth_disjoint_properBox₂
    {q : ℕ} {ι κ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g))
    (S₁ R₁ S₂ R₂ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂) :
    vonNeumannEntropy
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f ∪ t.biUnion g) ≤
      (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) +
        (min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          ∑ l ∈ t, boundary (g l) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  have hsub := vonNeumannEntropy_union_le_add _ hΩ (s.biUnion f) (t.biUnion g) hdisj
  have hf := vonNeumannEntropy_biUnion_edge_circuit_le_min_depth_properBox
    gs s f S₁ R₁ c D hD hproperS₁ hproperR₁ hfS₁ hfR₁
  have hg := vonNeumannEntropy_biUnion_edge_circuit_le_min_depth_properBox
    gs t g S₂ R₂ c D hD hproperS₂ hproperR₂ hgS₂ hgR₂
  linarith

theorem mutualInfo_biUnion_union_right_le_add_min_colRow_log_bdry_of_everyLine_disjoint_properBox₂
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (hdisj_gh : Disjoint (t.biUnion g) (u.biUnion h))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L))
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S₁)
    (hR₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hhS₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S₃)
    (hhR₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R₃) :
    mutualInformation Ω (s.biUnion f) (t.biUnion g ∪ u.biUnion h) ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) +
        (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * ∑ l ∈ t, boundary (g l) +
        (min (S₃.card : ℝ) (R₃.card : ℝ) * Real.log q) * ∑ m ∈ u, boundary (h m) := by
  have hpos := mutualInformation_le_add_vonNeumannEntropy
    Ω hΩ (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
  have hf := vonNeumannEntropy_biUnion_le_min_colRow_compl_log_sum_bdry_of_everyLine
    Ω hΩ s f S₁ R₁ hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀
  have hgh := vonNeumannEntropy_biUnion_union_biUnion_le_add_min_colRow_log_bdry_of_disjoint_properBox₂
    Ω hΩ t g u h hdisj_gh S₂ R₂ S₃ R₃ hproperS₂ hproperR₂ hgS₂ hgR₂
    hproperS₃ hproperR₃ hhS₃ hhR₃
  linarith

theorem mutualInfo_biUnion_union_right_edge_circuit_le_add_min_depth_everyLine_disjoint_properBox₂
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (hdisj_gh : Disjoint (t.biUnion g) (u.biUnion h))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S₁)
    (hR₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hhS₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S₃)
    (hhR₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R₃) :
    mutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g ∪ u.biUnion h) ≤
      (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) +
        (min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          ∑ l ∈ t, boundary (g l) +
        (min (2 * (D : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ)) * Real.log q) *
          ∑ m ∈ u, boundary (h m) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  have hpos := mutualInformation_le_add_vonNeumannEntropy
    (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)) hΩ
    (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
  have hf := vonNeumannEntropy_biUnion_edge_circuit_le_min_depth_everyLine
    gs s f S₁ R₁ c D hD hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀
  have hgh := vonNeumannEntropy_biUnion_union_biUnion_edge_circuit_le_add_min_depth_disjoint_properBox₂
    gs t g u h hdisj_gh S₂ R₂ S₃ R₃ c D hD hproperS₂ hproperR₂ hgS₂ hgR₂
    hproperS₃ hproperR₃ hhS₃ hhR₃
  linarith

theorem abs_mutualInfo_biUnion_union_le_max_min_colRow_log_bdry_of_everyLine_disjoint_properBox₂
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (hdisj_gh : Disjoint (t.biUnion g) (u.biUnion h))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L))
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S₁)
    (hR₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hhS₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S₃)
    (hhR₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R₃) :
    |mutualInformation Ω (s.biUnion f) (t.biUnion g ∪ u.biUnion h)| ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) +
        (max (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          ∑ l ∈ t, boundary (g l) +
        (max (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ)) * Real.log q) *
          ∑ m ∈ u, boundary (h m) := by
  have hpos := mutualInfo_biUnion_union_right_le_add_min_colRow_log_bdry_of_everyLine_disjoint_properBox₂
    Ω hΩ s f t g u h hdisj_gh S₁ R₁ S₂ R₂ S₃ R₃ hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀
    hproperS₂ hproperR₂ hgS₂ hgR₂ hproperS₃ hproperR₃ hhS₃ hhR₃
  have hneg₁ := neg_mutualInformation_le_vonNeumannEntropy_union
    Ω hΩ (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
  rw [Finset.union_comm (s.biUnion f) (t.biUnion g ∪ u.biUnion h)] at hneg₁
  have hneg₂ := vonNeumannEntropy_biUnion₃_union_le_min_colRow_compl_log_bdry_of_everyLine
    Ω hΩ t g u h s f S₁ R₁ hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀
  have hbg : 0 ≤ ∑ l ∈ t, boundary (g l) :=
    Finset.sum_nonneg (fun l _ => boundary_nonneg (g l))
  have hbh : 0 ≤ ∑ m ∈ u, boundary (h m) :=
    Finset.sum_nonneg (fun m _ => boundary_nonneg (h m))
  have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
  have hle_g₁ :
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * ∑ l ∈ t, boundary (g l) ≤
        (max (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          ∑ l ∈ t, boundary (g l) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog) hbg
  have hle_g₂ :
      (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * ∑ l ∈ t, boundary (g l) ≤
        (max (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          ∑ l ∈ t, boundary (g l) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog) hbg
  have hle_h₁ :
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * ∑ m ∈ u, boundary (h m) ≤
        (max (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ)) * Real.log q) *
          ∑ m ∈ u, boundary (h m) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog) hbh
  have hle_h₂ :
      (min (S₃.card : ℝ) (R₃.card : ℝ) * Real.log q) * ∑ m ∈ u, boundary (h m) ≤
        (max (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ)) * Real.log q) *
          ∑ m ∈ u, boundary (h m) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog) hbh
  rw [abs_le]
  constructor <;> linarith

set_option linter.style.longLine false in
theorem abs_mutualInfo_biUnion_union_edge_circuit_le_max_min_depth_everyLine_disjoint_properBox₂
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (hdisj_gh : Disjoint (t.biUnion g) (u.biUnion h))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S₁)
    (hR₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hhS₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S₃)
    (hhR₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R₃) :
    |mutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g ∪ u.biUnion h)| ≤
      (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) +
        (min (2 * (D : ℝ)) (max (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ))) *
            Real.log q) * ∑ l ∈ t, boundary (g l) +
        (min (2 * (D : ℝ)) (max (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ))) *
            Real.log q) * ∑ m ∈ u, boundary (h m) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  have hpos := mutualInfo_biUnion_union_right_edge_circuit_le_add_min_depth_everyLine_disjoint_properBox₂
    gs s f t g u h hdisj_gh S₁ R₁ S₂ R₂ S₃ R₃ c D hD hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀
    hproperS₂ hproperR₂ hgS₂ hgR₂ hproperS₃ hproperR₃ hhS₃ hhR₃
  have hneg₁ := neg_mutualInformation_le_vonNeumannEntropy_union
    _ hΩ (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
  rw [Finset.union_comm (s.biUnion f) (t.biUnion g ∪ u.biUnion h)] at hneg₁
  have hneg₂ := vonNeumannEntropy_biUnion₃_union_edge_circuit_le_min_depth_everyLine
    gs t g u h s f S₁ R₁ c D hD hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀
  have hbg : 0 ≤ ∑ l ∈ t, boundary (g l) :=
    Finset.sum_nonneg (fun l _ => boundary_nonneg (g l))
  have hbh : 0 ≤ ∑ m ∈ u, boundary (h m) :=
    Finset.sum_nonneg (fun m _ => boundary_nonneg (h m))
  have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
  have hle_g₁ :
      (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          ∑ l ∈ t, boundary (g l) ≤
        (min (2 * (D : ℝ))
            (max (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ))) *
            Real.log q) * ∑ l ∈ t, boundary (g l) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_min_left _ (le_max_left _ _)) hlog) hbg
  have hle_g₂ :
      (min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          ∑ l ∈ t, boundary (g l) ≤
        (min (2 * (D : ℝ))
            (max (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ))) *
            Real.log q) * ∑ l ∈ t, boundary (g l) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_min_left _ (le_max_right _ _)) hlog) hbg
  have hle_h₁ :
      (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          ∑ m ∈ u, boundary (h m) ≤
        (min (2 * (D : ℝ))
            (max (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ))) *
            Real.log q) * ∑ m ∈ u, boundary (h m) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_min_left _ (le_max_left _ _)) hlog) hbh
  have hle_h₂ :
      (min (2 * (D : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ)) * Real.log q) *
          ∑ m ∈ u, boundary (h m) ≤
        (min (2 * (D : ℝ))
            (max (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ))) *
            Real.log q) * ∑ m ∈ u, boundary (h m) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_min_left _ (le_max_right _ _)) hlog) hbh
  rw [abs_le]
  constructor <;> linarith

set_option linter.style.longLine false in
theorem condMutualInfo_biUnion_union_compl_le_add_min_colRow_log_bdry_of_everyLine_disjoint_properBox₂
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    {u : Finset μ} {h : μ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g ∪ u.biUnion h))
    (hdisj_gh : Disjoint (t.biUnion g) (u.biUnion h))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L))
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S₁)
    (hR₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hhS₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S₃)
    (hhR₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R₃) :
    conditionalMutualInformation Ω (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
        (s.biUnion f ∪ (t.biUnion g ∪ u.biUnion h))ᶜ ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) +
        (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * ∑ l ∈ t, boundary (g l) +
        (min (S₃.card : ℝ) (R₃.card : ℝ) * Real.log q) * ∑ m ∈ u, boundary (h m) := by
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation Ω hΩ hdisj]
  exact mutualInfo_biUnion_union_right_le_add_min_colRow_log_bdry_of_everyLine_disjoint_properBox₂
    Ω hΩ s f t g u h hdisj_gh S₁ R₁ S₂ R₂ S₃ R₃ hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀
    hproperS₂ hproperR₂ hgS₂ hgR₂ hproperS₃ hproperR₃ hhS₃ hhR₃

set_option linter.style.longLine false in
theorem condMutualInfo_biUnion_union_compl_edge_circuit_le_add_min_depth_everyLine_disjoint_properBox₂
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    {u : Finset μ} {h : μ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g ∪ u.biUnion h))
    (hdisj_gh : Disjoint (t.biUnion g) (u.biUnion h))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S₁)
    (hR₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hhS₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S₃)
    (hhR₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R₃) :
    conditionalMutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
        (s.biUnion f ∪ (t.biUnion g ∪ u.biUnion h))ᶜ ≤
      (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) +
        (min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          ∑ l ∈ t, boundary (g l) +
        (min (2 * (D : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ)) * Real.log q) *
          ∑ m ∈ u, boundary (h m) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation _ hΩ hdisj]
  exact mutualInfo_biUnion_union_right_edge_circuit_le_add_min_depth_everyLine_disjoint_properBox₂
    gs s f t g u h hdisj_gh S₁ R₁ S₂ R₂ S₃ R₃ c D hD hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀
    hproperS₂ hproperR₂ hgS₂ hgR₂ hproperS₃ hproperR₃ hhS₃ hhR₃

set_option linter.style.longLine false in
theorem abs_condMutualInfo_biUnion_union_compl_le_add_min_colRow_bdry_of_everyLine_disjoint_properBox₂
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    {u : Finset μ} {h : μ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g ∪ u.biUnion h))
    (hdisj_gh : Disjoint (t.biUnion g) (u.biUnion h))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L))
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S₁)
    (hR₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hhS₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S₃)
    (hhR₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R₃) :
    |conditionalMutualInformation Ω (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
        (s.biUnion f ∪ (t.biUnion g ∪ u.biUnion h))ᶜ| ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) +
        (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * ∑ l ∈ t, boundary (g l) +
        (min (S₃.card : ℝ) (R₃.card : ℝ) * Real.log q) * ∑ m ∈ u, boundary (h m) := by
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation Ω hΩ hdisj,
    abs_mutualInformation_eq_of_disjoint Ω hΩ _ _ hdisj]
  exact mutualInfo_biUnion_union_right_le_add_min_colRow_log_bdry_of_everyLine_disjoint_properBox₂
    Ω hΩ s f t g u h hdisj_gh S₁ R₁ S₂ R₂ S₃ R₃ hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀
    hproperS₂ hproperR₂ hgS₂ hgR₂ hproperS₃ hproperR₃ hhS₃ hhR₃

set_option linter.style.longLine false in
theorem abs_condMutualInfo_biUnion_union_compl_edge_circuit_le_add_min_depth_everyLine_disjoint_properBox₂
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    {u : Finset μ} {h : μ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g ∪ u.biUnion h))
    (hdisj_gh : Disjoint (t.biUnion g) (u.biUnion h))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S₁)
    (hR₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hhS₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S₃)
    (hhR₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R₃) :
    |conditionalMutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
        (s.biUnion f ∪ (t.biUnion g ∪ u.biUnion h))ᶜ| ≤
      (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) +
        (min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          ∑ l ∈ t, boundary (g l) +
        (min (2 * (D : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ)) * Real.log q) *
          ∑ m ∈ u, boundary (h m) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation _ hΩ hdisj,
    abs_mutualInformation_eq_of_disjoint _ hΩ _ _ hdisj]
  exact mutualInfo_biUnion_union_right_edge_circuit_le_add_min_depth_everyLine_disjoint_properBox₂
    gs s f t g u h hdisj_gh S₁ R₁ S₂ R₂ S₃ R₃ c D hD hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀
    hproperS₂ hproperR₂ hgS₂ hgR₂ hproperS₃ hproperR₃ hhS₃ hhR₃

theorem mutualInfo_biUnion_union_right_le_add_min_colRow_compl_log_bdry_of_everyLine₂
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L))
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S₁)
    (hR₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R₁)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S₂)
    (hR₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R₂) :
    mutualInformation Ω (s.biUnion f) (t.biUnion g ∪ u.biUnion h) ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) +
        (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) *
          (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hpos := mutualInformation_le_add_vonNeumannEntropy
    Ω hΩ (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
  have hf := vonNeumannEntropy_biUnion_le_min_colRow_compl_log_sum_bdry_of_everyLine
    Ω hΩ s f S₁ R₁ hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀
  have hgh := vonNeumannEntropy_biUnion_union_biUnion_le_min_colRow_compl_log_bdry_of_everyLine
    Ω hΩ u h t g S₂ R₂ hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀
  rw [Finset.union_comm (u.biUnion h) (t.biUnion g)] at hgh
  linarith

theorem mutualInfo_biUnion_union_right_edge_circuit_le_add_min_depth_everyLine₂
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S₁)
    (hR₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R₁)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S₂)
    (hR₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R₂) :
    mutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g ∪ u.biUnion h) ≤
      (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) +
        (min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  have hpos := mutualInformation_le_add_vonNeumannEntropy
    (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)) hΩ
    (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
  have hf := vonNeumannEntropy_biUnion_edge_circuit_le_min_depth_everyLine
    gs s f S₁ R₁ c D hD hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀
  have hgh := vonNeumannEntropy_biUnion_union_biUnion_edge_circuit_le_min_depth_everyLine
    gs u h t g S₂ R₂ c D hD hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀
  rw [Finset.union_comm (u.biUnion h) (t.biUnion g)] at hgh
  linarith

theorem abs_mutualInfo_biUnion_union_le_add_min_colRow_compl_log_bdry_of_everyLine₂
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L))
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S₁)
    (hR₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R₁)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S₂)
    (hR₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R₂) :
    |mutualInformation Ω (s.biUnion f) (t.biUnion g ∪ u.biUnion h)| ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) +
        (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) *
          (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hpos := mutualInfo_biUnion_union_right_le_add_min_colRow_compl_log_bdry_of_everyLine₂
    Ω hΩ s f t g u h S₁ R₁ S₂ R₂ hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀
    hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀
  have hneg₁ := neg_mutualInformation_le_vonNeumannEntropy_union
    Ω hΩ (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
  have hcomm : s.biUnion f ∪ (t.biUnion g ∪ u.biUnion h) =
      u.biUnion h ∪ s.biUnion f ∪ t.biUnion g := by
    rw [← Finset.union_assoc, Finset.union_comm (s.biUnion f ∪ t.biUnion g) (u.biUnion h),
      Finset.union_assoc]
  rw [hcomm] at hneg₁
  have hneg₂ := vonNeumannEntropy_biUnion₃_union_le_min_box_compl_log_bdry_of_everyLine₂
    Ω hΩ u h s f t g S₁ R₁ S₂ R₂ hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀
    hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀
  have hbf : 0 ≤ ∑ k ∈ s, boundary (f k) :=
    Finset.sum_nonneg (fun k _ => boundary_nonneg (f k))
  have hbgh : 0 ≤ ∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m) :=
    add_nonneg (Finset.sum_nonneg (fun l _ => boundary_nonneg (g l)))
      (Finset.sum_nonneg (fun m _ => boundary_nonneg (h m)))
  have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
  have hle_f :
      (min (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) ≤
        (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hlog) hbf
  have hle_gh :
      (min (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) ≤
        (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) *
          (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hlog) hbgh
  rw [abs_le]
  constructor <;> linarith

theorem abs_mutualInfo_biUnion_union_edge_circuit_le_add_min_depth_everyLine₂
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S₁)
    (hR₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R₁)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S₂)
    (hR₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R₂) :
    |mutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g ∪ u.biUnion h)| ≤
      (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) +
        (min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  have hpos := mutualInfo_biUnion_union_right_edge_circuit_le_add_min_depth_everyLine₂
    gs s f t g u h S₁ R₁ S₂ R₂ c D hD hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀
    hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀
  have hneg₁ := neg_mutualInformation_le_vonNeumannEntropy_union
    _ hΩ (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
  have hcomm : s.biUnion f ∪ (t.biUnion g ∪ u.biUnion h) =
      u.biUnion h ∪ s.biUnion f ∪ t.biUnion g := by
    rw [← Finset.union_assoc, Finset.union_comm (s.biUnion f ∪ t.biUnion g) (u.biUnion h),
      Finset.union_assoc]
  rw [hcomm] at hneg₁
  have hneg₂ := vonNeumannEntropy_biUnion₃_union_edge_circuit_le_min_depth_everyLine₂
    gs u h s f t g S₁ R₁ S₂ R₂ c D hD hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀
    hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀
  have hbf : 0 ≤ ∑ k ∈ s, boundary (f k) :=
    Finset.sum_nonneg (fun k _ => boundary_nonneg (f k))
  have hbgh : 0 ≤ ∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m) :=
    add_nonneg (Finset.sum_nonneg (fun l _ => boundary_nonneg (g l)))
      (Finset.sum_nonneg (fun m _ => boundary_nonneg (h m)))
  have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
  have hle_f :
      (min (2 * (D : ℝ))
          (min (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ))) *
          Real.log q) * ∑ k ∈ s, boundary (f k) ≤
        (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_min_left _ (min_le_left _ _)) hlog) hbf
  have hle_gh :
      (min (2 * (D : ℝ))
          (min (min (S₁.card : ℝ) (R₁.card : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ))) *
          Real.log q) * (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) ≤
        (min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_min_left _ (min_le_right _ _)) hlog) hbgh
  rw [abs_le]
  constructor <;> linarith

theorem neg_tripartiteInfo_biUnion₃_le_add_min_colRow_compl_log_bdry_of_everyLine₂
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S₂ R₂ S₃ R₃ : Finset (Fin L))
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S₂)
    (hR₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R₂)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrowh₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcolh₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hS₃h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S₃)
    (hR₃h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R₃) :
    -tripartiteInformation Ω (s.biUnion f) (t.biUnion g) (u.biUnion h) ≤
      ((min (S₂.card : ℝ) (R₂.card : ℝ) + min (S₃.card : ℝ) (R₃.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) +
        ((min (S₂.card : ℝ) (R₂.card : ℝ) +
            min (min (S₂.card : ℝ) (R₂.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ))) *
            Real.log q) * ∑ l ∈ t, boundary (g l) +
        ((min (S₃.card : ℝ) (R₃.card : ℝ) +
            min (min (S₂.card : ℝ) (R₂.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ))) *
            Real.log q) * ∑ m ∈ u, boundary (h m) := by
  have hneg := neg_tripartiteInformation_le_add_vonNeumannEntropy_pairwise_union
    Ω hΩ (s.biUnion f) (t.biUnion g) (u.biUnion h)
  have hFG := vonNeumannEntropy_biUnion_union_biUnion_le_min_colRow_compl_log_bdry_of_everyLine
    Ω hΩ s f t g S₂ R₂ hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀
  have hFH := vonNeumannEntropy_biUnion_union_biUnion_le_min_colRow_compl_log_bdry_of_everyLine
    Ω hΩ s f u h S₃ R₃ hm₀ hrowh₀ hcolh₀ hS₃h₀ hR₃h₀
  have hGH := vonNeumannEntropy_biUnion_union_biUnion_le_min_box_compl_log_bdry_of_everyLine₂
    Ω hΩ t g u h S₂ R₂ S₃ R₃ hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀
    hm₀ hrowh₀ hcolh₀ hS₃h₀ hR₃h₀
  linarith

theorem neg_tripartiteInfo_biUnion₃_edge_circuit_le_add_min_depth_everyLine₂
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S₂ R₂ S₃ R₃ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S₂)
    (hR₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R₂)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrowh₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcolh₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hS₃h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S₃)
    (hR₃h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R₃) :
    -tripartiteInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g) (u.biUnion h) ≤
      ((min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) +
          min (2 * (D : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ))) * Real.log q) *
          ∑ k ∈ s, boundary (f k) +
        ((min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) +
            min (2 * (D : ℝ))
              (min (min (S₂.card : ℝ) (R₂.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ)))) *
            Real.log q) * ∑ l ∈ t, boundary (g l) +
        ((min (2 * (D : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ)) +
            min (2 * (D : ℝ))
              (min (min (S₂.card : ℝ) (R₂.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ)))) *
            Real.log q) * ∑ m ∈ u, boundary (h m) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  have hneg := neg_tripartiteInformation_le_add_vonNeumannEntropy_pairwise_union
    _ hΩ (s.biUnion f) (t.biUnion g) (u.biUnion h)
  have hFG := vonNeumannEntropy_biUnion_union_biUnion_edge_circuit_le_min_depth_everyLine
    gs s f t g S₂ R₂ c D hD hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀
  have hFH := vonNeumannEntropy_biUnion_union_biUnion_edge_circuit_le_min_depth_everyLine
    gs s f u h S₃ R₃ c D hD hm₀ hrowh₀ hcolh₀ hS₃h₀ hR₃h₀
  have hGH := vonNeumannEntropy_biUnion_union_biUnion_edge_circuit_le_min_depth_everyLine₂
    gs t g u h S₂ R₂ S₃ R₃ c D hD hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀
    hm₀ hrowh₀ hcolh₀ hS₃h₀ hR₃h₀
  linarith

theorem abs_tripartiteInfo_biUnion₃_le_max_min_colRow_log_bdry_of_properBox_everyLine₂
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S₂)
    (hR₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R₂)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrowh₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcolh₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hS₃h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S₃)
    (hR₃h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R₃) :
    |tripartiteInformation Ω (s.biUnion f) (t.biUnion g) (u.biUnion h)| ≤
      (max
          (min (S₁.card : ℝ) (R₁.card : ℝ) +
            min (min (S₂.card : ℝ) (R₂.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ)))
          (min (S₂.card : ℝ) (R₂.card : ℝ) + min (S₃.card : ℝ) (R₃.card : ℝ)) *
          Real.log q) * ∑ k ∈ s, boundary (f k) +
        ((min (S₂.card : ℝ) (R₂.card : ℝ) +
            min (min (S₂.card : ℝ) (R₂.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ))) *
            Real.log q) * ∑ l ∈ t, boundary (g l) +
        ((min (S₃.card : ℝ) (R₃.card : ℝ) +
            min (min (S₂.card : ℝ) (R₂.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ))) *
            Real.log q) * ∑ m ∈ u, boundary (h m) := by
  have hpos := tripartiteInfo_biUnion₃_le_add_min_colRow_log_bdry_of_properBox_everyLine₂
    Ω hΩ s f t g u h S₁ R₁ S₂ R₂ S₃ R₃ hproperS₁ hproperR₁ hfS₁ hfR₁
    hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀ hm₀ hrowh₀ hcolh₀ hS₃h₀ hR₃h₀
  have hneg := neg_tripartiteInfo_biUnion₃_le_add_min_colRow_compl_log_bdry_of_everyLine₂
    Ω hΩ s f t g u h S₂ R₂ S₃ R₃ hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀
    hm₀ hrowh₀ hcolh₀ hS₃h₀ hR₃h₀
  have hbf : 0 ≤ ∑ k ∈ s, boundary (f k) :=
    Finset.sum_nonneg (fun k _ => boundary_nonneg (f k))
  have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
  have hle₁ :
      ((min (S₁.card : ℝ) (R₁.card : ℝ) +
          min (min (S₂.card : ℝ) (R₂.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ))) *
          Real.log q) * ∑ k ∈ s, boundary (f k) ≤
        (max
            (min (S₁.card : ℝ) (R₁.card : ℝ) +
              min (min (S₂.card : ℝ) (R₂.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ)))
            (min (S₂.card : ℝ) (R₂.card : ℝ) + min (S₃.card : ℝ) (R₃.card : ℝ)) *
            Real.log q) * ∑ k ∈ s, boundary (f k) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog) hbf
  have hle₂ :
      ((min (S₂.card : ℝ) (R₂.card : ℝ) + min (S₃.card : ℝ) (R₃.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) ≤
        (max
            (min (S₁.card : ℝ) (R₁.card : ℝ) +
              min (min (S₂.card : ℝ) (R₂.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ)))
            (min (S₂.card : ℝ) (R₂.card : ℝ) + min (S₃.card : ℝ) (R₃.card : ℝ)) *
            Real.log q) * ∑ k ∈ s, boundary (f k) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog) hbf
  rw [abs_le]
  constructor <;> linarith

theorem abs_tripartiteInfo_biUnion₃_edge_circuit_le_max_min_depth_properBox_everyLine₂
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S₂)
    (hR₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R₂)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrowh₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcolh₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hS₃h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S₃)
    (hR₃h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R₃) :
    |tripartiteInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g) (u.biUnion h)| ≤
      (max
          (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) +
            min (2 * (D : ℝ))
              (min (min (S₂.card : ℝ) (R₂.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ))))
          (min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) +
            min (2 * (D : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ))) *
          Real.log q) * ∑ k ∈ s, boundary (f k) +
        ((min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) +
            min (2 * (D : ℝ))
              (min (min (S₂.card : ℝ) (R₂.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ)))) *
            Real.log q) * ∑ l ∈ t, boundary (g l) +
        ((min (2 * (D : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ)) +
            min (2 * (D : ℝ))
              (min (min (S₂.card : ℝ) (R₂.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ)))) *
            Real.log q) * ∑ m ∈ u, boundary (h m) := by
  have hpos := tripartiteInfo_biUnion₃_edge_circuit_le_add_min_depth_properBox_everyLine₂
    gs s f t g u h S₁ R₁ S₂ R₂ S₃ R₃ c D hD hproperS₁ hproperR₁ hfS₁ hfR₁
    hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀ hm₀ hrowh₀ hcolh₀ hS₃h₀ hR₃h₀
  have hneg := neg_tripartiteInfo_biUnion₃_edge_circuit_le_add_min_depth_everyLine₂
    gs s f t g u h S₂ R₂ S₃ R₃ c D hD hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀
    hm₀ hrowh₀ hcolh₀ hS₃h₀ hR₃h₀
  have hbf : 0 ≤ ∑ k ∈ s, boundary (f k) :=
    Finset.sum_nonneg (fun k _ => boundary_nonneg (f k))
  have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
  have hle₁ :
      ((min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) +
          min (2 * (D : ℝ))
            (min (min (S₂.card : ℝ) (R₂.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ)))) *
          Real.log q) * ∑ k ∈ s, boundary (f k) ≤
        (max
            (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) +
              min (2 * (D : ℝ))
                (min (min (S₂.card : ℝ) (R₂.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ))))
            (min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) +
              min (2 * (D : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ))) *
            Real.log q) * ∑ k ∈ s, boundary (f k) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog) hbf
  have hle₂ :
      ((min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) +
          min (2 * (D : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ))) * Real.log q) *
          ∑ k ∈ s, boundary (f k) ≤
        (max
            (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) +
              min (2 * (D : ℝ))
                (min (min (S₂.card : ℝ) (R₂.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ))))
            (min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) +
              min (2 * (D : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ))) *
            Real.log q) * ∑ k ∈ s, boundary (f k) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog) hbf
  rw [abs_le]
  constructor <;> linarith

theorem vonNeumannEntropy_inter_le_mutualInformation
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A B : Finset (Vertex L)) :
    vonNeumannEntropy Ω (A ∩ B) ≤ mutualInformation Ω A B := by
  have hsub := vonNeumannEntropy_submodular Ω hΩ A B
  linarith [show mutualInformation Ω A B =
    vonNeumannEntropy Ω A + vonNeumannEntropy Ω B - vonNeumannEntropy Ω (A ∪ B) from rfl]

theorem mutualInformation_nonneg
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A B : Finset (Vertex L)) :
    0 ≤ mutualInformation Ω A B :=
  (vonNeumannEntropy_nonneg Ω hΩ (A ∩ B)).trans
    (vonNeumannEntropy_inter_le_mutualInformation Ω hΩ A B)

theorem abs_mutualInformation_eq
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A B : Finset (Vertex L)) :
    |mutualInformation Ω A B| = mutualInformation Ω A B :=
  abs_of_nonneg (mutualInformation_nonneg Ω hΩ A B)

theorem abs_mutualInfo_biUnion_union_le_add_min_colRow_log_bdry_of_properBox_everyLine₂
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S₂)
    (hR₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R₂)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrowh₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcolh₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hS₃h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S₃)
    (hR₃h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R₃) :
    |mutualInformation Ω (s.biUnion f) (t.biUnion g ∪ u.biUnion h)| ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) +
        (min (min (S₂.card : ℝ) (R₂.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ)) *
            Real.log q) *
          (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  rw [abs_mutualInformation_eq Ω hΩ]
  exact mutualInfo_biUnion_union_right_le_add_min_colRow_log_bdry_of_properBox_everyLine₂
    Ω hΩ s f t g u h S₁ R₁ S₂ R₂ S₃ R₃ hproperS₁ hproperR₁ hfS₁ hfR₁
    hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀ hm₀ hrowh₀ hcolh₀ hS₃h₀ hR₃h₀

theorem abs_mutualInfo_biUnion_union_edge_circuit_le_add_min_depth_properBox_everyLine₂
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    {l₀ : κ} (hl₀ : l₀ ∈ t)
    (hrowg₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ g l₀)
    (hcolg₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ g l₀)
    (hS₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → j ∈ S₂)
    (hR₂g₀ : ∀ i j : Fin L, (i, j) ∉ g l₀ → i ∈ R₂)
    {m₀ : μ} (hm₀ : m₀ ∈ u)
    (hrowh₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ h m₀)
    (hcolh₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ h m₀)
    (hS₃h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → j ∈ S₃)
    (hR₃h₀ : ∀ i j : Fin L, (i, j) ∉ h m₀ → i ∈ R₃) :
    |mutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g ∪ u.biUnion h)| ≤
      (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) +
        (min (2 * (D : ℝ))
            (min (min (S₂.card : ℝ) (R₂.card : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ))) *
            Real.log q) *
          (∑ l ∈ t, boundary (g l) + ∑ m ∈ u, boundary (h m)) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rw [abs_mutualInformation_eq _ hΩ]
  exact mutualInfo_biUnion_union_right_edge_circuit_le_add_min_depth_properBox_everyLine₂
    gs s f t g u h S₁ R₁ S₂ R₂ S₃ R₃ c D hD hproperS₁ hproperR₁ hfS₁ hfR₁
    hl₀ hrowg₀ hcolg₀ hS₂g₀ hR₂g₀ hm₀ hrowh₀ hcolh₀ hS₃h₀ hR₃h₀

theorem vonNeumannEntropy_biUnion_union_biUnion_le_add_min_colRow_log_bdry_of_properBox₂
    {q : ℕ} {ι κ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂) :
    vonNeumannEntropy Ω (s.biUnion f ∪ t.biUnion g) ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) +
        (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * ∑ l ∈ t, boundary (g l) := by
  have hsub := vonNeumannEntropy_union_le_add_general Ω hΩ (s.biUnion f) (t.biUnion g)
  have hf := vonNeumannEntropy_biUnion_le_min_colSupport_rowSupport_log_sum_bdry_of_properBox
    Ω hΩ s f S₁ R₁ hproperS₁ hproperR₁ hfS₁ hfR₁
  have hg := vonNeumannEntropy_biUnion_le_min_colSupport_rowSupport_log_sum_bdry_of_properBox
    Ω hΩ t g S₂ R₂ hproperS₂ hproperR₂ hgS₂ hgR₂
  linarith

theorem vonNeumannEntropy_biUnion_union_biUnion_edge_circuit_le_add_min_depth_properBox₂
    {q : ℕ} {ι κ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂) :
    vonNeumannEntropy
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f ∪ t.biUnion g) ≤
      (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) +
        (min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          ∑ l ∈ t, boundary (g l) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  have hsub := vonNeumannEntropy_union_le_add_general _ hΩ (s.biUnion f) (t.biUnion g)
  have hf := vonNeumannEntropy_biUnion_edge_circuit_le_min_depth_properBox
    gs s f S₁ R₁ c D hD hproperS₁ hproperR₁ hfS₁ hfR₁
  have hg := vonNeumannEntropy_biUnion_edge_circuit_le_min_depth_properBox
    gs t g S₂ R₂ c D hD hproperS₂ hproperR₂ hgS₂ hgR₂
  linarith

theorem mutualInfo_biUnion_union_right_le_add_min_colRow_log_bdry_of_everyLine_properBox₂
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L))
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S₁)
    (hR₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hhS₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S₃)
    (hhR₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R₃) :
    mutualInformation Ω (s.biUnion f) (t.biUnion g ∪ u.biUnion h) ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) +
        (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * ∑ l ∈ t, boundary (g l) +
        (min (S₃.card : ℝ) (R₃.card : ℝ) * Real.log q) * ∑ m ∈ u, boundary (h m) := by
  have hpos := mutualInformation_le_add_vonNeumannEntropy
    Ω hΩ (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
  have hf := vonNeumannEntropy_biUnion_le_min_colRow_compl_log_sum_bdry_of_everyLine
    Ω hΩ s f S₁ R₁ hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀
  have hgh := vonNeumannEntropy_biUnion_union_biUnion_le_add_min_colRow_log_bdry_of_properBox₂
    Ω hΩ t g u h S₂ R₂ S₃ R₃ hproperS₂ hproperR₂ hgS₂ hgR₂
    hproperS₃ hproperR₃ hhS₃ hhR₃
  linarith

theorem mutualInfo_biUnion_union_right_edge_circuit_le_add_min_depth_everyLine_properBox₂
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S₁)
    (hR₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hhS₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S₃)
    (hhR₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R₃) :
    mutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g ∪ u.biUnion h) ≤
      (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) +
        (min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          ∑ l ∈ t, boundary (g l) +
        (min (2 * (D : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ)) * Real.log q) *
          ∑ m ∈ u, boundary (h m) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  have hpos := mutualInformation_le_add_vonNeumannEntropy
    (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)) hΩ
    (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
  have hf := vonNeumannEntropy_biUnion_edge_circuit_le_min_depth_everyLine
    gs s f S₁ R₁ c D hD hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀
  have hgh := vonNeumannEntropy_biUnion_union_biUnion_edge_circuit_le_add_min_depth_properBox₂
    gs t g u h S₂ R₂ S₃ R₃ c D hD hproperS₂ hproperR₂ hgS₂ hgR₂
    hproperS₃ hproperR₃ hhS₃ hhR₃
  linarith

theorem abs_mutualInfo_biUnion_union_le_add_min_colRow_log_bdry_of_everyLine_properBox₂
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L))
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S₁)
    (hR₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hhS₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S₃)
    (hhR₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R₃) :
    |mutualInformation Ω (s.biUnion f) (t.biUnion g ∪ u.biUnion h)| ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) +
        (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * ∑ l ∈ t, boundary (g l) +
        (min (S₃.card : ℝ) (R₃.card : ℝ) * Real.log q) * ∑ m ∈ u, boundary (h m) := by
  rw [abs_mutualInformation_eq Ω hΩ]
  exact mutualInfo_biUnion_union_right_le_add_min_colRow_log_bdry_of_everyLine_properBox₂
    Ω hΩ s f t g u h S₁ R₁ S₂ R₂ S₃ R₃ hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀
    hproperS₂ hproperR₂ hgS₂ hgR₂ hproperS₃ hproperR₃ hhS₃ hhR₃

theorem abs_mutualInfo_biUnion_union_edge_circuit_le_add_min_depth_everyLine_properBox₂
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S₁)
    (hR₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hhS₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S₃)
    (hhR₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R₃) :
    |mutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g ∪ u.biUnion h)| ≤
      (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) +
        (min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          ∑ l ∈ t, boundary (g l) +
        (min (2 * (D : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ)) * Real.log q) *
          ∑ m ∈ u, boundary (h m) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rw [abs_mutualInformation_eq _ hΩ]
  exact mutualInfo_biUnion_union_right_edge_circuit_le_add_min_depth_everyLine_properBox₂
    gs s f t g u h S₁ R₁ S₂ R₂ S₃ R₃ c D hD hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀
    hproperS₂ hproperR₂ hgS₂ hgR₂ hproperS₃ hproperR₃ hhS₃ hhR₃

theorem condMutualInfo_biUnion_union_compl_le_add_min_colRow_log_bdry_of_everyLine_properBox₂
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    {u : Finset μ} {h : μ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g ∪ u.biUnion h))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L))
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S₁)
    (hR₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hhS₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S₃)
    (hhR₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R₃) :
    conditionalMutualInformation Ω (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
        (s.biUnion f ∪ (t.biUnion g ∪ u.biUnion h))ᶜ ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) +
        (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * ∑ l ∈ t, boundary (g l) +
        (min (S₃.card : ℝ) (R₃.card : ℝ) * Real.log q) * ∑ m ∈ u, boundary (h m) := by
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation Ω hΩ hdisj]
  exact mutualInfo_biUnion_union_right_le_add_min_colRow_log_bdry_of_everyLine_properBox₂
    Ω hΩ s f t g u h S₁ R₁ S₂ R₂ S₃ R₃ hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀
    hproperS₂ hproperR₂ hgS₂ hgR₂ hproperS₃ hproperR₃ hhS₃ hhR₃

theorem condMutualInfo_biUnion_union_compl_edge_circuit_le_add_min_depth_everyLine_properBox₂
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    {u : Finset μ} {h : μ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g ∪ u.biUnion h))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S₁)
    (hR₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hhS₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S₃)
    (hhR₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R₃) :
    conditionalMutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
        (s.biUnion f ∪ (t.biUnion g ∪ u.biUnion h))ᶜ ≤
      (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) +
        (min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          ∑ l ∈ t, boundary (g l) +
        (min (2 * (D : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ)) * Real.log q) *
          ∑ m ∈ u, boundary (h m) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation _ hΩ hdisj]
  exact mutualInfo_biUnion_union_right_edge_circuit_le_add_min_depth_everyLine_properBox₂
    gs s f t g u h S₁ R₁ S₂ R₂ S₃ R₃ c D hD hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀
    hproperS₂ hproperR₂ hgS₂ hgR₂ hproperS₃ hproperR₃ hhS₃ hhR₃

theorem abs_condMutualInfo_biUnion_union_compl_le_add_min_colRow_bdry_of_everyLine_properBox₂
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    {u : Finset μ} {h : μ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g ∪ u.biUnion h))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L))
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S₁)
    (hR₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hhS₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S₃)
    (hhR₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R₃) :
    |conditionalMutualInformation Ω (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
        (s.biUnion f ∪ (t.biUnion g ∪ u.biUnion h))ᶜ| ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) +
        (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * ∑ l ∈ t, boundary (g l) +
        (min (S₃.card : ℝ) (R₃.card : ℝ) * Real.log q) * ∑ m ∈ u, boundary (h m) := by
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation Ω hΩ hdisj]
  exact abs_mutualInfo_biUnion_union_le_add_min_colRow_log_bdry_of_everyLine_properBox₂
    Ω hΩ s f t g u h S₁ R₁ S₂ R₂ S₃ R₃ hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀
    hproperS₂ hproperR₂ hgS₂ hgR₂ hproperS₃ hproperR₃ hhS₃ hhR₃

theorem abs_condMutualInfo_biUnion_union_compl_edge_circuit_le_add_min_depth_everyLine_properBox₂
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    {u : Finset μ} {h : μ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g ∪ u.biUnion h))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hrowf₀ : ∀ i : Fin L, ∃ j, (i, j) ∈ f k₀)
    (hcolf₀ : ∀ j : Fin L, ∃ i, (i, j) ∈ f k₀)
    (hS₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → j ∈ S₁)
    (hR₁f₀ : ∀ i j : Fin L, (i, j) ∉ f k₀ → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hhS₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S₃)
    (hhR₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R₃) :
    |conditionalMutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
        (s.biUnion f ∪ (t.biUnion g ∪ u.biUnion h))ᶜ| ≤
      (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) +
        (min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          ∑ l ∈ t, boundary (g l) +
        (min (2 * (D : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ)) * Real.log q) *
          ∑ m ∈ u, boundary (h m) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation _ hΩ hdisj]
  exact abs_mutualInfo_biUnion_union_edge_circuit_le_add_min_depth_everyLine_properBox₂
    gs s f t g u h S₁ R₁ S₂ R₂ S₃ R₃ c D hD hk₀ hrowf₀ hcolf₀ hS₁f₀ hR₁f₀
    hproperS₂ hproperR₂ hgS₂ hgR₂ hproperS₃ hproperR₃ hhS₃ hhR₃

theorem mutualInfo_biUnion_union_right_le_add_min_colRow_log_bdry_of_properBox₃
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hhS₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S₃)
    (hhR₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R₃) :
    mutualInformation Ω (s.biUnion f) (t.biUnion g ∪ u.biUnion h) ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) +
        (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * ∑ l ∈ t, boundary (g l) +
        (min (S₃.card : ℝ) (R₃.card : ℝ) * Real.log q) * ∑ m ∈ u, boundary (h m) := by
  have hpos := mutualInformation_le_add_vonNeumannEntropy
    Ω hΩ (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
  have hf := vonNeumannEntropy_biUnion_le_min_colSupport_rowSupport_log_sum_bdry_of_properBox
    Ω hΩ s f S₁ R₁ hproperS₁ hproperR₁ hfS₁ hfR₁
  have hgh := vonNeumannEntropy_biUnion_union_biUnion_le_add_min_colRow_log_bdry_of_properBox₂
    Ω hΩ t g u h S₂ R₂ S₃ R₃ hproperS₂ hproperR₂ hgS₂ hgR₂
    hproperS₃ hproperR₃ hhS₃ hhR₃
  linarith

theorem mutualInfo_biUnion_union_right_edge_circuit_le_add_min_depth_properBox₃
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hhS₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S₃)
    (hhR₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R₃) :
    mutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g ∪ u.biUnion h) ≤
      (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) +
        (min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          ∑ l ∈ t, boundary (g l) +
        (min (2 * (D : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ)) * Real.log q) *
          ∑ m ∈ u, boundary (h m) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  have hpos := mutualInformation_le_add_vonNeumannEntropy
    (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)) hΩ
    (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
  have hf := vonNeumannEntropy_biUnion_edge_circuit_le_min_depth_properBox
    gs s f S₁ R₁ c D hD hproperS₁ hproperR₁ hfS₁ hfR₁
  have hgh := vonNeumannEntropy_biUnion_union_biUnion_edge_circuit_le_add_min_depth_properBox₂
    gs t g u h S₂ R₂ S₃ R₃ c D hD hproperS₂ hproperR₂ hgS₂ hgR₂
    hproperS₃ hproperR₃ hhS₃ hhR₃
  linarith

theorem abs_mutualInfo_biUnion_union_le_add_min_colRow_log_bdry_of_properBox₃
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hhS₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S₃)
    (hhR₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R₃) :
    |mutualInformation Ω (s.biUnion f) (t.biUnion g ∪ u.biUnion h)| ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) +
        (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * ∑ l ∈ t, boundary (g l) +
        (min (S₃.card : ℝ) (R₃.card : ℝ) * Real.log q) * ∑ m ∈ u, boundary (h m) := by
  rw [abs_mutualInformation_eq Ω hΩ]
  exact mutualInfo_biUnion_union_right_le_add_min_colRow_log_bdry_of_properBox₃
    Ω hΩ s f t g u h S₁ R₁ S₂ R₂ S₃ R₃ hproperS₁ hproperR₁ hfS₁ hfR₁
    hproperS₂ hproperR₂ hgS₂ hgR₂ hproperS₃ hproperR₃ hhS₃ hhR₃

theorem abs_mutualInfo_biUnion_union_edge_circuit_le_add_min_depth_properBox₃
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    (s : Finset ι) (f : ι → Finset (Vertex L))
    (t : Finset κ) (g : κ → Finset (Vertex L))
    (u : Finset μ) (h : μ → Finset (Vertex L))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hhS₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S₃)
    (hhR₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R₃) :
    |mutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g ∪ u.biUnion h)| ≤
      (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) +
        (min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          ∑ l ∈ t, boundary (g l) +
        (min (2 * (D : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ)) * Real.log q) *
          ∑ m ∈ u, boundary (h m) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rw [abs_mutualInformation_eq _ hΩ]
  exact mutualInfo_biUnion_union_right_edge_circuit_le_add_min_depth_properBox₃
    gs s f t g u h S₁ R₁ S₂ R₂ S₃ R₃ c D hD hproperS₁ hproperR₁ hfS₁ hfR₁
    hproperS₂ hproperR₂ hgS₂ hgR₂ hproperS₃ hproperR₃ hhS₃ hhR₃

theorem condMutualInfo_biUnion_union_compl_le_add_min_colRow_log_bdry_of_properBox₃
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    {u : Finset μ} {h : μ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g ∪ u.biUnion h))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hhS₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S₃)
    (hhR₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R₃) :
    conditionalMutualInformation Ω (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
        (s.biUnion f ∪ (t.biUnion g ∪ u.biUnion h))ᶜ ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) +
        (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * ∑ l ∈ t, boundary (g l) +
        (min (S₃.card : ℝ) (R₃.card : ℝ) * Real.log q) * ∑ m ∈ u, boundary (h m) := by
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation Ω hΩ hdisj]
  exact mutualInfo_biUnion_union_right_le_add_min_colRow_log_bdry_of_properBox₃
    Ω hΩ s f t g u h S₁ R₁ S₂ R₂ S₃ R₃ hproperS₁ hproperR₁ hfS₁ hfR₁
    hproperS₂ hproperR₂ hgS₂ hgR₂ hproperS₃ hproperR₃ hhS₃ hhR₃

theorem condMutualInfo_biUnion_union_compl_edge_circuit_le_add_min_depth_properBox₃
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    {u : Finset μ} {h : μ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g ∪ u.biUnion h))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hhS₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S₃)
    (hhR₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R₃) :
    conditionalMutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
        (s.biUnion f ∪ (t.biUnion g ∪ u.biUnion h))ᶜ ≤
      (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) +
        (min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          ∑ l ∈ t, boundary (g l) +
        (min (2 * (D : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ)) * Real.log q) *
          ∑ m ∈ u, boundary (h m) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation _ hΩ hdisj]
  exact mutualInfo_biUnion_union_right_edge_circuit_le_add_min_depth_properBox₃
    gs s f t g u h S₁ R₁ S₂ R₂ S₃ R₃ c D hD hproperS₁ hproperR₁ hfS₁ hfR₁
    hproperS₂ hproperR₂ hgS₂ hgR₂ hproperS₃ hproperR₃ hhS₃ hhR₃

theorem abs_condMutualInfo_biUnion_union_compl_le_add_min_colRow_bdry_of_properBox₃
    {q : ℕ} {ι κ μ : Type*} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    {u : Finset μ} {h : μ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g ∪ u.biUnion h))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L))
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hhS₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S₃)
    (hhR₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R₃) :
    |conditionalMutualInformation Ω (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
        (s.biUnion f ∪ (t.biUnion g ∪ u.biUnion h))ᶜ| ≤
      (min (S₁.card : ℝ) (R₁.card : ℝ) * Real.log q) * ∑ k ∈ s, boundary (f k) +
        (min (S₂.card : ℝ) (R₂.card : ℝ) * Real.log q) * ∑ l ∈ t, boundary (g l) +
        (min (S₃.card : ℝ) (R₃.card : ℝ) * Real.log q) * ∑ m ∈ u, boundary (h m) := by
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation Ω hΩ hdisj]
  exact abs_mutualInfo_biUnion_union_le_add_min_colRow_log_bdry_of_properBox₃
    Ω hΩ s f t g u h S₁ R₁ S₂ R₂ S₃ R₃ hproperS₁ hproperR₁ hfS₁ hfR₁
    hproperS₂ hproperR₂ hgS₂ hgR₂ hproperS₃ hproperR₃ hhS₃ hhR₃

theorem abs_condMutualInfo_biUnion_union_compl_edge_circuit_le_add_min_depth_properBox₃
    {q : ℕ} {ι κ μ : Type*} (gs : List (EdgeGate L q))
    {s : Finset ι} {f : ι → Finset (Vertex L)}
    {t : Finset κ} {g : κ → Finset (Vertex L)}
    {u : Finset μ} {h : μ → Finset (Vertex L)}
    (hdisj : Disjoint (s.biUnion f) (t.biUnion g ∪ u.biUnion h))
    (S₁ R₁ S₂ R₂ S₃ R₃ : Finset (Fin L)) (c : Configuration L q) (D : ℕ)
    (hD : ∀ e : Edge L, (gs.map EdgeGate.edge).count e ≤ D)
    (hproperS₁ : ∃ j₀ : Fin L, j₀ ∉ S₁) (hproperR₁ : ∃ i₀ : Fin L, i₀ ∉ R₁)
    (hfS₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → j ∈ S₁)
    (hfR₁ : ∀ k ∈ s, ∀ i j : Fin L, (i, j) ∈ f k → i ∈ R₁)
    (hproperS₂ : ∃ j₀ : Fin L, j₀ ∉ S₂) (hproperR₂ : ∃ i₀ : Fin L, i₀ ∉ R₂)
    (hgS₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → j ∈ S₂)
    (hgR₂ : ∀ l ∈ t, ∀ i j : Fin L, (i, j) ∈ g l → i ∈ R₂)
    (hproperS₃ : ∃ j₀ : Fin L, j₀ ∉ S₃) (hproperR₃ : ∃ i₀ : Fin L, i₀ ∉ R₃)
    (hhS₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → j ∈ S₃)
    (hhR₃ : ∀ m ∈ u, ∀ i j : Fin L, (i, j) ∈ h m → i ∈ R₃) :
    |conditionalMutualInformation
        (runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c))
        (s.biUnion f) (t.biUnion g ∪ u.biUnion h)
        (s.biUnion f ∪ (t.biUnion g ∪ u.biUnion h))ᶜ| ≤
      (min (2 * (D : ℝ)) (min (S₁.card : ℝ) (R₁.card : ℝ)) * Real.log q) *
          ∑ k ∈ s, boundary (f k) +
        (min (2 * (D : ℝ)) (min (S₂.card : ℝ) (R₂.card : ℝ)) * Real.log q) *
          ∑ l ∈ t, boundary (g l) +
        (min (2 * (D : ℝ)) (min (S₃.card : ℝ) (R₃.card : ℝ)) * Real.log q) *
          ∑ m ∈ u, boundary (h m) := by
  have hΩ : ‖runLocalGates (gs.map EdgeGate.toLocalGate) (productGround c)‖ = 1 :=
    (runLocalGates_norm _ _).trans (productGround_norm c)
  rw [conditionalMutualInformation_compl_union_eq_mutualInformation _ hΩ hdisj]
  exact abs_mutualInfo_biUnion_union_edge_circuit_le_add_min_depth_properBox₃
    gs s f t g u h S₁ R₁ S₂ R₂ S₃ R₃ c D hD hproperS₁ hproperR₁ hfS₁ hfR₁
    hproperS₂ hproperR₂ hgS₂ hgR₂ hproperS₃ hproperR₃ hhS₃ hhR₃

theorem mutualInformation_le_add_vonNeumannEntropy_sdiff_left
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A B : Finset (Vertex L)) :
    mutualInformation Ω A B ≤
      vonNeumannEntropy Ω A + vonNeumannEntropy Ω (A \ B) := by
  have hcond := abs_vonNeumannEntropy_conditional_le_sdiff Ω hΩ A B
  rw [abs_le] at hcond
  linarith [show mutualInformation Ω A B =
    vonNeumannEntropy Ω A + vonNeumannEntropy Ω B - vonNeumannEntropy Ω (A ∪ B) from rfl,
    hcond.1]

theorem mutualInformation_le_add_vonNeumannEntropy_sdiff_right
    {q : ℕ} (Ω : State L q) (hΩ : ‖Ω‖ = 1)
    (A B : Finset (Vertex L)) :
    mutualInformation Ω A B ≤
      vonNeumannEntropy Ω B + vonNeumannEntropy Ω (B \ A) := by
  rw [mutualInformation_comm]
  exact mutualInformation_le_add_vonNeumannEntropy_sdiff_left Ω hΩ B A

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
  abs_condMutualInfo_biUnion_compl_union_le_min_colRow_log_bdry_of_strip_everyLine
    bellGridState bellGridState_norm (by decide) ({0} : Finset (Fin 2)) ({0} : Finset (Fin 2))
    ⟨1, by decide⟩ ⟨1, by decide⟩ (l₀ := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide)

example :
    conditionalMutualInformation bellGridState
        (({0} : Finset (Fin 1)).biUnion (fun _ => ({(0, 0)} : Finset (Vertex 2))))
        (({0} : Finset (Fin 1)).biUnion (fun _ => ({(1, 1)} : Finset (Vertex 2))))
        ((({0} : Finset (Fin 1)).biUnion (fun _ => ({(0, 0)} : Finset (Vertex 2)))) ∪
          (({0} : Finset (Fin 1)).biUnion (fun _ => ({(1, 1)} : Finset (Vertex 2)))))ᶜ ≤
      (min (({0} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ) *
          Real.log (2 : ℕ)) *
        ∑ _ ∈ ({0} : Finset (Fin 1)), boundary ({(0, 0)} : Finset (Vertex 2)) +
      (min (({1} : Finset (Fin 2)).card : ℝ) (({1} : Finset (Fin 2)).card : ℝ) *
          Real.log (2 : ℕ)) *
        ∑ _ ∈ ({0} : Finset (Fin 1)), boundary ({(1, 1)} : Finset (Vertex 2)) :=
  condMutualInfo_biUnion_compl_union_le_add_min_colRow_log_bdry_of_properBox
    bellGridState bellGridState_norm (by decide)
    ({0} : Finset (Fin 2)) ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2)) ({1} : Finset (Fin 2))
    ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)
    ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)

example :
    |mutualInformation bellGridState
        (({0} : Finset (Fin 1)).biUnion (fun _ => ({(1, 1)} : Finset (Vertex 2))))
        (({0} : Finset (Fin 1)).biUnion
          (fun _ => ({(0, 1), (1, 0), (1, 1)} : Finset (Vertex 2))))| ≤
      (max
          (min (({1} : Finset (Fin 2)).card : ℝ) (({1} : Finset (Fin 2)).card : ℝ))
          (min (({0} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ)) *
          Real.log (2 : ℕ)) *
        ∑ _ ∈ ({0} : Finset (Fin 1)), boundary ({(1, 1)} : Finset (Vertex 2)) +
      (min (({0} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ) *
          Real.log (2 : ℕ)) *
        ∑ _ ∈ ({0} : Finset (Fin 1)),
          boundary ({(0, 1), (1, 0), (1, 1)} : Finset (Vertex 2)) :=
  abs_mutualInfo_biUnion_biUnion_le_max_min_colRow_log_bdry_of_properBox_everyLine
    bellGridState bellGridState_norm
    ({0} : Finset (Fin 1)) (fun _ => ({(1, 1)} : Finset (Vertex 2)))
    ({0} : Finset (Fin 1)) (fun _ => ({(0, 1), (1, 0), (1, 1)} : Finset (Vertex 2)))
    ({1} : Finset (Fin 2)) ({1} : Finset (Fin 2)) ({0} : Finset (Fin 2)) ({0} : Finset (Fin 2))
    ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
    (l₀ := 0) (by decide) (by decide) (by decide) (by decide) (by decide)

example :
    |mutualInformation bellGridState
        (({0} : Finset (Fin 1)).biUnion
          (fun _ => ({(0, 1), (1, 0), (1, 1)} : Finset (Vertex 2))))
        (({0} : Finset (Fin 1)).biUnion (fun _ => ({(1, 1)} : Finset (Vertex 2))))| ≤
      (min (({0} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ) *
          Real.log (2 : ℕ)) *
        ∑ _ ∈ ({0} : Finset (Fin 1)),
          boundary ({(0, 1), (1, 0), (1, 1)} : Finset (Vertex 2)) +
      (max
          (min (({0} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ))
          (min (({1} : Finset (Fin 2)).card : ℝ) (({1} : Finset (Fin 2)).card : ℝ)) *
          Real.log (2 : ℕ)) *
        ∑ _ ∈ ({0} : Finset (Fin 1)), boundary ({(1, 1)} : Finset (Vertex 2)) :=
  abs_mutualInfo_biUnion_biUnion_le_max_min_colRow_log_bdry_of_everyLine_properBox
    bellGridState bellGridState_norm
    ({0} : Finset (Fin 1)) (fun _ => ({(0, 1), (1, 0), (1, 1)} : Finset (Vertex 2)))
    ({0} : Finset (Fin 1)) (fun _ => ({(1, 1)} : Finset (Vertex 2)))
    ({0} : Finset (Fin 2)) ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2)) ({1} : Finset (Fin 2))
    (k₀ := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)

example :
    |conditionalMutualInformation bellGridState
        (({0} : Finset (Fin 1)).biUnion
          (fun _ => ({(0, 1), (1, 0), (1, 1)} : Finset (Vertex 2))))
        ((({0} : Finset (Fin 1)).biUnion (fun _ => (∅ : Finset (Vertex 2)))) ∪
          (({0} : Finset (Fin 1)).biUnion (fun _ => (∅ : Finset (Vertex 2)))))
        ((({0} : Finset (Fin 1)).biUnion
            (fun _ => ({(0, 1), (1, 0), (1, 1)} : Finset (Vertex 2)))) ∪
          ((({0} : Finset (Fin 1)).biUnion (fun _ => (∅ : Finset (Vertex 2)))) ∪
            (({0} : Finset (Fin 1)).biUnion (fun _ => (∅ : Finset (Vertex 2))))))ᶜ| ≤
      (min (({0} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ) *
          Real.log (2 : ℕ)) *
        ∑ _ ∈ ({0} : Finset (Fin 1)),
          boundary ({(0, 1), (1, 0), (1, 1)} : Finset (Vertex 2)) +
      (max
          (min (({0} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ))
          (min (({1} : Finset (Fin 2)).card : ℝ) (({1} : Finset (Fin 2)).card : ℝ)) *
          Real.log (2 : ℕ)) *
        (∑ _ ∈ ({0} : Finset (Fin 1)), boundary (∅ : Finset (Vertex 2)) +
          ∑ _ ∈ ({0} : Finset (Fin 1)), boundary (∅ : Finset (Vertex 2))) :=
  abs_condMutualInfo_biUnion_union_compl_le_max_min_colRow_bdry_of_everyLine_properBox
    bellGridState bellGridState_norm (by decide)
    ({0} : Finset (Fin 2)) ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2)) ({1} : Finset (Fin 2))
    (k₀ := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide) (by decide) (by decide)

example :
    |mutualInformation bellGridState
        (({0} : Finset (Fin 1)).biUnion (fun _ => ({(0, 0)} : Finset (Vertex 2))))
        ((({0} : Finset (Fin 1)).biUnion
            (fun _ => ({(0, 0), (0, 1), (1, 1)} : Finset (Vertex 2)))) ∪
          (({0} : Finset (Fin 1)).biUnion
            (fun _ => ({(0, 0), (1, 0), (1, 1)} : Finset (Vertex 2)))))| ≤
      (max (min (({0} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ))
          (min
            (min (({0} : Finset (Fin 2)).card : ℝ) (({1} : Finset (Fin 2)).card : ℝ))
            (min (({1} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ))) *
          Real.log (2 : ℕ)) *
        ∑ _ ∈ ({0} : Finset (Fin 1)), boundary ({(0, 0)} : Finset (Vertex 2)) +
      (min
          (min (({0} : Finset (Fin 2)).card : ℝ) (({1} : Finset (Fin 2)).card : ℝ))
          (min (({1} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ)) *
          Real.log (2 : ℕ)) *
        (∑ _ ∈ ({0} : Finset (Fin 1)),
            boundary ({(0, 0), (0, 1), (1, 1)} : Finset (Vertex 2)) +
          ∑ _ ∈ ({0} : Finset (Fin 1)),
            boundary ({(0, 0), (1, 0), (1, 1)} : Finset (Vertex 2))) :=
  abs_mutualInfo_biUnion_union_le_max_min_colRow_log_bdry_of_properBox_everyLine₂
    bellGridState bellGridState_norm
    ({0} : Finset (Fin 1)) (fun _ => ({(0, 0)} : Finset (Vertex 2)))
    ({0} : Finset (Fin 1)) (fun _ => ({(0, 0), (0, 1), (1, 1)} : Finset (Vertex 2)))
    ({0} : Finset (Fin 1)) (fun _ => ({(0, 0), (1, 0), (1, 1)} : Finset (Vertex 2)))
    ({0} : Finset (Fin 2)) ({0} : Finset (Fin 2))
    ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2))
    ({1} : Finset (Fin 2)) ({0} : Finset (Fin 2))
    ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)
    (l₀ := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
    (m₀ := 0) (by decide) (by decide) (by decide) (by decide) (by decide)

example :
    |conditionalMutualInformation bellGridState
        (({0} : Finset (Fin 1)).biUnion
          (fun _ => ({(0, 0), (0, 1), (1, 1)} : Finset (Vertex 2))))
        (({0} : Finset (Fin 1)).biUnion
          (fun _ => ({(0, 0), (1, 0), (1, 1)} : Finset (Vertex 2))))
        (({0} : Finset (Fin 1)).biUnion
          (fun _ => ({(0, 0)} : Finset (Vertex 2))))| ≤
      (min (({0} : Finset (Fin 2)).card : ℝ) (({1} : Finset (Fin 2)).card : ℝ) *
          Real.log (2 : ℕ)) *
        ∑ _ ∈ ({0} : Finset (Fin 1)),
          boundary ({(0, 0), (0, 1), (1, 1)} : Finset (Vertex 2)) +
      (min (({1} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ) *
          Real.log (2 : ℕ)) *
        ∑ _ ∈ ({0} : Finset (Fin 1)),
          boundary ({(0, 0), (1, 0), (1, 1)} : Finset (Vertex 2)) +
      (max
          (min (({0} : Finset (Fin 2)).card : ℝ) (({1} : Finset (Fin 2)).card : ℝ) +
            min (({1} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ))
          (min
              (min (({0} : Finset (Fin 2)).card : ℝ) (({1} : Finset (Fin 2)).card : ℝ))
              (min (({1} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ)) +
            min (({0} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ)) *
          Real.log (2 : ℕ)) *
        ∑ _ ∈ ({0} : Finset (Fin 1)), boundary ({(0, 0)} : Finset (Vertex 2)) :=
  abs_condMutualInfo_biUnion₃_le_max_min_colRow_log_bdry_of_everyLine₂_properBox
    bellGridState bellGridState_norm
    ({0} : Finset (Fin 1)) (fun _ => ({(0, 0), (0, 1), (1, 1)} : Finset (Vertex 2)))
    ({0} : Finset (Fin 1)) (fun _ => ({(0, 0), (1, 0), (1, 1)} : Finset (Vertex 2)))
    ({0} : Finset (Fin 1)) (fun _ => ({(0, 0)} : Finset (Vertex 2)))
    ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2))
    ({1} : Finset (Fin 2)) ({0} : Finset (Fin 2))
    ({0} : Finset (Fin 2)) ({0} : Finset (Fin 2))
    (k₀ := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
    (l₀ := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)

example :
    |mutualInformation bellGridState
        (({0} : Finset (Fin 1)).biUnion
          (fun _ => ({(0, 0), (0, 1), (1, 1)} : Finset (Vertex 2))))
        ((({0} : Finset (Fin 1)).biUnion (fun _ => ({(1, 0)} : Finset (Vertex 2)))) ∪
          (({0} : Finset (Fin 1)).biUnion (fun _ => ({(0, 1)} : Finset (Vertex 2)))))| ≤
      (min (({0} : Finset (Fin 2)).card : ℝ) (({1} : Finset (Fin 2)).card : ℝ) *
          Real.log (2 : ℕ)) *
        ∑ _ ∈ ({0} : Finset (Fin 1)),
          boundary ({(0, 0), (0, 1), (1, 1)} : Finset (Vertex 2)) +
      (max
          (min (({0} : Finset (Fin 2)).card : ℝ) (({1} : Finset (Fin 2)).card : ℝ))
          (min (({0} : Finset (Fin 2)).card : ℝ) (({1} : Finset (Fin 2)).card : ℝ)) *
          Real.log (2 : ℕ)) *
        ∑ _ ∈ ({0} : Finset (Fin 1)), boundary ({(1, 0)} : Finset (Vertex 2)) +
      (max
          (min (({0} : Finset (Fin 2)).card : ℝ) (({1} : Finset (Fin 2)).card : ℝ))
          (min (({1} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ)) *
          Real.log (2 : ℕ)) *
        ∑ _ ∈ ({0} : Finset (Fin 1)), boundary ({(0, 1)} : Finset (Vertex 2)) :=
  abs_mutualInfo_biUnion_union_le_max_min_colRow_log_bdry_of_everyLine_disjoint_properBox₂
    bellGridState bellGridState_norm
    ({0} : Finset (Fin 1)) (fun _ => ({(0, 0), (0, 1), (1, 1)} : Finset (Vertex 2)))
    ({0} : Finset (Fin 1)) (fun _ => ({(1, 0)} : Finset (Vertex 2)))
    ({0} : Finset (Fin 1)) (fun _ => ({(0, 1)} : Finset (Vertex 2)))
    (by decide)
    ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2))
    ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2))
    ({1} : Finset (Fin 2)) ({0} : Finset (Fin 2))
    (k₀ := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
    ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)

example :
    |tripartiteInformation bellGridState
        (({0} : Finset (Fin 1)).biUnion (fun _ => ({(0, 0)} : Finset (Vertex 2))))
        (({0} : Finset (Fin 1)).biUnion
          (fun _ => ({(0, 0), (0, 1), (1, 1)} : Finset (Vertex 2))))
        (({0} : Finset (Fin 1)).biUnion
          (fun _ => ({(0, 0), (1, 0), (1, 1)} : Finset (Vertex 2))))| ≤
      (max
          (min (({0} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ) +
            min
              (min (({0} : Finset (Fin 2)).card : ℝ) (({1} : Finset (Fin 2)).card : ℝ))
              (min (({1} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ)))
          (min (({0} : Finset (Fin 2)).card : ℝ) (({1} : Finset (Fin 2)).card : ℝ) +
            min (({1} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ)) *
          Real.log (2 : ℕ)) *
        ∑ _ ∈ ({0} : Finset (Fin 1)), boundary ({(0, 0)} : Finset (Vertex 2)) +
      ((min (({0} : Finset (Fin 2)).card : ℝ) (({1} : Finset (Fin 2)).card : ℝ) +
          min
            (min (({0} : Finset (Fin 2)).card : ℝ) (({1} : Finset (Fin 2)).card : ℝ))
            (min (({1} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ))) *
          Real.log (2 : ℕ)) *
        ∑ _ ∈ ({0} : Finset (Fin 1)),
          boundary ({(0, 0), (0, 1), (1, 1)} : Finset (Vertex 2)) +
      ((min (({1} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ) +
          min
            (min (({0} : Finset (Fin 2)).card : ℝ) (({1} : Finset (Fin 2)).card : ℝ))
            (min (({1} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ))) *
          Real.log (2 : ℕ)) *
        ∑ _ ∈ ({0} : Finset (Fin 1)),
          boundary ({(0, 0), (1, 0), (1, 1)} : Finset (Vertex 2)) :=
  abs_tripartiteInfo_biUnion₃_le_max_min_colRow_log_bdry_of_properBox_everyLine₂
    bellGridState bellGridState_norm
    ({0} : Finset (Fin 1)) (fun _ => ({(0, 0)} : Finset (Vertex 2)))
    ({0} : Finset (Fin 1)) (fun _ => ({(0, 0), (0, 1), (1, 1)} : Finset (Vertex 2)))
    ({0} : Finset (Fin 1)) (fun _ => ({(0, 0), (1, 0), (1, 1)} : Finset (Vertex 2)))
    ({0} : Finset (Fin 2)) ({0} : Finset (Fin 2))
    ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2))
    ({1} : Finset (Fin 2)) ({0} : Finset (Fin 2))
    ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)
    (l₀ := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
    (m₀ := 0) (by decide) (by decide) (by decide) (by decide) (by decide)

example :
    vonNeumannEntropy bellGridState
        (({(0, 0), (0, 1)} : Finset (Vertex 2)) ∩ ({(0, 1), (1, 1)} : Finset (Vertex 2))) ≤
      mutualInformation bellGridState
        ({(0, 0), (0, 1)} : Finset (Vertex 2))
        ({(0, 1), (1, 1)} : Finset (Vertex 2)) :=
  vonNeumannEntropy_inter_le_mutualInformation
    bellGridState bellGridState_norm
    ({(0, 0), (0, 1)} : Finset (Vertex 2))
    ({(0, 1), (1, 1)} : Finset (Vertex 2))

example :
    |mutualInformation bellGridState
        (({0} : Finset (Fin 1)).biUnion (fun _ => ({(0, 0)} : Finset (Vertex 2))))
        (({0} : Finset (Fin 1)).biUnion (fun _ => ({(1, 0)} : Finset (Vertex 2))) ∪
          ({0} : Finset (Fin 1)).biUnion (fun _ => ({(0, 1)} : Finset (Vertex 2))))| ≤
      (min (({0} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ) *
          Real.log (2 : ℕ)) *
        ∑ _ ∈ ({0} : Finset (Fin 1)), boundary ({(0, 0)} : Finset (Vertex 2)) +
      (min (({0} : Finset (Fin 2)).card : ℝ) (({1} : Finset (Fin 2)).card : ℝ) *
          Real.log (2 : ℕ)) *
        ∑ _ ∈ ({0} : Finset (Fin 1)), boundary ({(1, 0)} : Finset (Vertex 2)) +
      (min (({1} : Finset (Fin 2)).card : ℝ) (({0} : Finset (Fin 2)).card : ℝ) *
          Real.log (2 : ℕ)) *
        ∑ _ ∈ ({0} : Finset (Fin 1)), boundary ({(0, 1)} : Finset (Vertex 2)) :=
  abs_mutualInfo_biUnion_union_le_add_min_colRow_log_bdry_of_properBox₃
    bellGridState bellGridState_norm
    ({0} : Finset (Fin 1)) (fun _ => ({(0, 0)} : Finset (Vertex 2)))
    ({0} : Finset (Fin 1)) (fun _ => ({(1, 0)} : Finset (Vertex 2)))
    ({0} : Finset (Fin 1)) (fun _ => ({(0, 1)} : Finset (Vertex 2)))
    ({0} : Finset (Fin 2)) ({0} : Finset (Fin 2))
    ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2))
    ({1} : Finset (Fin 2)) ({0} : Finset (Fin 2))
    ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)
    ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
    ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)

assert_pure_kernel abs_condMutualInfo_biUnion_compl_union_le_min_colRow_log_bdry_of_strip_everyLine
assert_pure_kernel abs_condMutualInfo_biUnion_compl_union_edge_circuit_le_min_depth_strip_everyLine
assert_pure_kernel abs_condMutualInfo_biUnion_union_compl_le_min_colRow_log_bdry_of_strip_everyLine
assert_pure_kernel abs_condMutualInfo_biUnion_union_compl_edge_circuit_le_min_depth_strip_everyLine
assert_pure_kernel mutualInfo_biUnion_biUnion_le_add_min_colRow_log_bdry_of_properBox
assert_pure_kernel mutualInfo_biUnion_biUnion_edge_circuit_le_add_min_depth_properBox
assert_pure_kernel condMutualInfo_biUnion_compl_union_le_add_min_colRow_log_bdry_of_properBox
assert_pure_kernel condMutualInfo_biUnion_compl_union_edge_circuit_le_add_min_depth_properBox
assert_pure_kernel mutualInfo_biUnion_union_right_le_add_min_colRow_log_bdry_of_properBox
assert_pure_kernel mutualInfo_biUnion_union_right_edge_circuit_le_add_min_depth_properBox
assert_pure_kernel condMutualInfo_biUnion_union_compl_le_add_min_colRow_log_bdry_of_properBox
assert_pure_kernel condMutualInfo_biUnion_union_compl_edge_circuit_le_add_min_depth_properBox
assert_pure_kernel mutualInfo_biUnion_biUnion_le_add_min_colRow_log_bdry_of_properBox_everyLine
assert_pure_kernel mutualInfo_biUnion_biUnion_edge_circuit_le_add_min_depth_properBox_everyLine
assert_pure_kernel abs_mutualInfo_biUnion_biUnion_le_max_min_colRow_log_bdry_of_properBox_everyLine
assert_pure_kernel abs_mutualInfo_biUnion_biUnion_edge_circuit_le_max_min_depth_properBox_everyLine
assert_pure_kernel condMutualInfo_biUnion_compl_le_add_min_colRow_log_bdry_of_properBox_everyLine
assert_pure_kernel condMutualInfo_biUnion_compl_edge_circuit_le_add_min_depth_properBox_everyLine
assert_pure_kernel abs_condMutualInfo_biUnion_compl_le_max_min_colRow_bdry_of_properBox_everyLine
assert_pure_kernel abs_condMutualInfo_biUnion_compl_edge_circuit_le_max_depth_properBox_everyLine
assert_pure_kernel mutualInfo_biUnion_union_right_le_add_min_colRow_log_bdry_of_properBox_everyLine
assert_pure_kernel mutualInfo_biUnion_union_right_edge_circuit_le_add_min_depth_properBox_everyLine
assert_pure_kernel abs_mutualInfo_biUnion_union_le_max_min_colRow_log_bdry_of_properBox_everyLine
assert_pure_kernel abs_mutualInfo_biUnion_union_edge_circuit_le_max_min_depth_properBox_everyLine
assert_pure_kernel condMutualInfo_biUnion_union_compl_le_add_min_colRow_log_bdry_of_properBox_everyLine
assert_pure_kernel condMutualInfo_biUnion_union_compl_edge_circuit_le_add_min_depth_properBox_everyLine
assert_pure_kernel abs_condMutualInfo_biUnion_union_compl_le_max_min_colRow_bdry_of_properBox_everyLine
assert_pure_kernel abs_condMutualInfo_biUnion_union_compl_edge_circuit_le_max_depth_properBox_everyLine
assert_pure_kernel mutualInfo_biUnion_biUnion_le_add_min_colRow_log_bdry_of_everyLine_properBox
assert_pure_kernel mutualInfo_biUnion_biUnion_edge_circuit_le_add_min_depth_everyLine_properBox
assert_pure_kernel abs_mutualInfo_biUnion_biUnion_le_max_min_colRow_log_bdry_of_everyLine_properBox
assert_pure_kernel abs_mutualInfo_biUnion_biUnion_edge_circuit_le_max_min_depth_everyLine_properBox
assert_pure_kernel condMutualInfo_biUnion_compl_le_add_min_colRow_log_bdry_of_everyLine_properBox
assert_pure_kernel condMutualInfo_biUnion_compl_edge_circuit_le_add_min_depth_everyLine_properBox
assert_pure_kernel abs_condMutualInfo_biUnion_compl_le_max_min_colRow_bdry_of_everyLine_properBox
assert_pure_kernel abs_condMutualInfo_biUnion_compl_edge_circuit_le_max_depth_everyLine_properBox
assert_pure_kernel mutualInfo_biUnion_union_right_le_add_min_colRow_log_bdry_of_everyLine_properBox
assert_pure_kernel mutualInfo_biUnion_union_right_edge_circuit_le_add_min_depth_everyLine_properBox
assert_pure_kernel abs_mutualInfo_biUnion_union_le_max_min_colRow_log_bdry_of_everyLine_properBox
assert_pure_kernel abs_mutualInfo_biUnion_union_edge_circuit_le_max_min_depth_everyLine_properBox
assert_pure_kernel condMutualInfo_biUnion_union_compl_le_add_min_colRow_log_bdry_of_everyLine_properBox
assert_pure_kernel condMutualInfo_biUnion_union_compl_edge_circuit_le_add_min_depth_everyLine_properBox
assert_pure_kernel abs_condMutualInfo_biUnion_union_compl_le_max_min_colRow_bdry_of_everyLine_properBox
assert_pure_kernel abs_condMutualInfo_biUnion_union_compl_edge_circuit_le_max_depth_everyLine_properBox
assert_pure_kernel vonNeumannEntropy_biUnion_union_biUnion_le_min_box_compl_log_bdry_of_everyLine₂
assert_pure_kernel vonNeumannEntropy_biUnion_union_biUnion_edge_circuit_le_min_depth_everyLine₂
assert_pure_kernel vonNeumannEntropy_biUnion₃_union_le_min_box_compl_log_bdry_of_everyLine₂
assert_pure_kernel vonNeumannEntropy_biUnion₃_union_edge_circuit_le_min_depth_everyLine₂
assert_pure_kernel mutualInfo_biUnion_union_right_le_add_min_colRow_log_bdry_of_properBox_everyLine₂
assert_pure_kernel mutualInfo_biUnion_union_right_edge_circuit_le_add_min_depth_properBox_everyLine₂
assert_pure_kernel abs_mutualInfo_biUnion_union_le_max_min_colRow_log_bdry_of_properBox_everyLine₂
assert_pure_kernel abs_mutualInfo_biUnion_union_edge_circuit_le_max_min_depth_properBox_everyLine₂
assert_pure_kernel condMutualInfo_biUnion_union_compl_le_add_min_colRow_log_bdry_of_properBox_everyLine₂
assert_pure_kernel condMutualInfo_biUnion_union_compl_edge_circuit_le_add_min_depth_properBox_everyLine₂
assert_pure_kernel abs_condMutualInfo_biUnion_union_compl_le_max_min_colRow_bdry_of_properBox_everyLine₂
assert_pure_kernel abs_condMutualInfo_biUnion_union_compl_edge_circuit_le_max_depth_properBox_everyLine₂
assert_pure_kernel condMutualInfo_biUnion₃_le_add_min_colRow_compl_log_bdry_of_everyLine₂
assert_pure_kernel condMutualInfo_biUnion₃_edge_circuit_le_add_min_depth_everyLine₂
assert_pure_kernel neg_condMutualInfo_biUnion₃_le_add_min_colRow_log_bdry_of_everyLine₂_properBox
assert_pure_kernel neg_condMutualInfo_biUnion₃_edge_circuit_le_add_min_depth_everyLine₂_properBox
assert_pure_kernel abs_condMutualInfo_biUnion₃_le_max_min_colRow_log_bdry_of_everyLine₂_properBox
assert_pure_kernel abs_condMutualInfo_biUnion₃_edge_circuit_le_max_min_depth_everyLine₂_properBox
assert_pure_kernel tripartiteInfo_biUnion₃_le_add_min_colRow_log_bdry_of_properBox_everyLine₂
assert_pure_kernel tripartiteInfo_biUnion₃_edge_circuit_le_add_min_depth_properBox_everyLine₂
assert_pure_kernel mutualInformation_nonneg_of_disjoint
assert_pure_kernel abs_mutualInformation_eq_of_disjoint
set_option linter.style.longLine false in
assert_pure_kernel abs_mutualInfo_biUnion_union_le_add_min_colRow_log_bdry_of_disjoint_properBox_everyLine₂
set_option linter.style.longLine false in
assert_pure_kernel abs_mutualInfo_biUnion_union_edge_circuit_le_add_min_depth_disjoint_properBox_everyLine₂
set_option linter.style.longLine false in
assert_pure_kernel abs_condMutualInfo_biUnion_union_compl_le_add_min_colRow_bdry_of_properBox_everyLine₂
set_option linter.style.longLine false in
assert_pure_kernel abs_condMutualInfo_biUnion_union_compl_edge_circuit_le_add_min_depth_properBox_everyLine₂
set_option linter.style.longLine false in
assert_pure_kernel vonNeumannEntropy_biUnion_union_biUnion_le_add_min_colRow_log_bdry_of_disjoint_properBox₂
set_option linter.style.longLine false in
assert_pure_kernel vonNeumannEntropy_biUnion_union_biUnion_edge_circuit_le_add_min_depth_disjoint_properBox₂
set_option linter.style.longLine false in
assert_pure_kernel mutualInfo_biUnion_union_right_le_add_min_colRow_log_bdry_of_everyLine_disjoint_properBox₂
set_option linter.style.longLine false in
assert_pure_kernel mutualInfo_biUnion_union_right_edge_circuit_le_add_min_depth_everyLine_disjoint_properBox₂
set_option linter.style.longLine false in
assert_pure_kernel abs_mutualInfo_biUnion_union_le_max_min_colRow_log_bdry_of_everyLine_disjoint_properBox₂
set_option linter.style.longLine false in
assert_pure_kernel abs_mutualInfo_biUnion_union_edge_circuit_le_max_min_depth_everyLine_disjoint_properBox₂
set_option linter.style.longLine false in
assert_pure_kernel condMutualInfo_biUnion_union_compl_le_add_min_colRow_log_bdry_of_everyLine_disjoint_properBox₂
set_option linter.style.longLine false in
assert_pure_kernel condMutualInfo_biUnion_union_compl_edge_circuit_le_add_min_depth_everyLine_disjoint_properBox₂
set_option linter.style.longLine false in
assert_pure_kernel abs_condMutualInfo_biUnion_union_compl_le_add_min_colRow_bdry_of_everyLine_disjoint_properBox₂
set_option linter.style.longLine false in
assert_pure_kernel abs_condMutualInfo_biUnion_union_compl_edge_circuit_le_add_min_depth_everyLine_disjoint_properBox₂
assert_pure_kernel mutualInfo_biUnion_union_right_le_add_min_colRow_compl_log_bdry_of_everyLine₂
assert_pure_kernel mutualInfo_biUnion_union_right_edge_circuit_le_add_min_depth_everyLine₂
assert_pure_kernel abs_mutualInfo_biUnion_union_le_add_min_colRow_compl_log_bdry_of_everyLine₂
assert_pure_kernel abs_mutualInfo_biUnion_union_edge_circuit_le_add_min_depth_everyLine₂
assert_pure_kernel neg_tripartiteInfo_biUnion₃_le_add_min_colRow_compl_log_bdry_of_everyLine₂
assert_pure_kernel neg_tripartiteInfo_biUnion₃_edge_circuit_le_add_min_depth_everyLine₂
assert_pure_kernel abs_tripartiteInfo_biUnion₃_le_max_min_colRow_log_bdry_of_properBox_everyLine₂
assert_pure_kernel abs_tripartiteInfo_biUnion₃_edge_circuit_le_max_min_depth_properBox_everyLine₂
assert_pure_kernel vonNeumannEntropy_inter_le_mutualInformation
assert_pure_kernel mutualInformation_nonneg
assert_pure_kernel abs_mutualInformation_eq
set_option linter.style.longLine false in
assert_pure_kernel abs_mutualInfo_biUnion_union_le_add_min_colRow_log_bdry_of_properBox_everyLine₂
set_option linter.style.longLine false in
assert_pure_kernel abs_mutualInfo_biUnion_union_edge_circuit_le_add_min_depth_properBox_everyLine₂
assert_pure_kernel vonNeumannEntropy_biUnion_union_biUnion_le_add_min_colRow_log_bdry_of_properBox₂
set_option linter.style.longLine false in
assert_pure_kernel vonNeumannEntropy_biUnion_union_biUnion_edge_circuit_le_add_min_depth_properBox₂
assert_pure_kernel mutualInfo_biUnion_union_right_le_add_min_colRow_log_bdry_of_everyLine_properBox₂
set_option linter.style.longLine false in
assert_pure_kernel mutualInfo_biUnion_union_right_edge_circuit_le_add_min_depth_everyLine_properBox₂
assert_pure_kernel abs_mutualInfo_biUnion_union_le_add_min_colRow_log_bdry_of_everyLine_properBox₂
set_option linter.style.longLine false in
assert_pure_kernel abs_mutualInfo_biUnion_union_edge_circuit_le_add_min_depth_everyLine_properBox₂
set_option linter.style.longLine false in
assert_pure_kernel condMutualInfo_biUnion_union_compl_le_add_min_colRow_log_bdry_of_everyLine_properBox₂
set_option linter.style.longLine false in
assert_pure_kernel condMutualInfo_biUnion_union_compl_edge_circuit_le_add_min_depth_everyLine_properBox₂
set_option linter.style.longLine false in
assert_pure_kernel abs_condMutualInfo_biUnion_union_compl_le_add_min_colRow_bdry_of_everyLine_properBox₂
set_option linter.style.longLine false in
assert_pure_kernel abs_condMutualInfo_biUnion_union_compl_edge_circuit_le_add_min_depth_everyLine_properBox₂
assert_pure_kernel mutualInfo_biUnion_union_right_le_add_min_colRow_log_bdry_of_properBox₃
assert_pure_kernel mutualInfo_biUnion_union_right_edge_circuit_le_add_min_depth_properBox₃
assert_pure_kernel abs_mutualInfo_biUnion_union_le_add_min_colRow_log_bdry_of_properBox₃
assert_pure_kernel abs_mutualInfo_biUnion_union_edge_circuit_le_add_min_depth_properBox₃
assert_pure_kernel condMutualInfo_biUnion_union_compl_le_add_min_colRow_log_bdry_of_properBox₃
assert_pure_kernel condMutualInfo_biUnion_union_compl_edge_circuit_le_add_min_depth_properBox₃
assert_pure_kernel abs_condMutualInfo_biUnion_union_compl_le_add_min_colRow_bdry_of_properBox₃
assert_pure_kernel abs_condMutualInfo_biUnion_union_compl_edge_circuit_le_add_min_depth_properBox₃
assert_pure_kernel mutualInformation_le_add_vonNeumannEntropy_sdiff_left
assert_pure_kernel mutualInformation_le_add_vonNeumannEntropy_sdiff_right
end PhysProof.GridAreaLaw
