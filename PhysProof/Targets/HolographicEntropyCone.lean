import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Combinatorics.SimpleGraph.Finite
import PhysProof.Foundations.Pregeometry.TensorNetwork
import Mathlib.Tactic
import Mathlib.Util.AssertNoSorry
import PhysProof.Linter

/-! The Holographic Entropy Cone (discrete / graph min-cut) — The provable, finite-combinatorial face of holography. See the module header for the physics. The mathematical spine. -/

namespace PhysProof.Targets.HolographicEntropyCone

variable {ι : Type*} [DecidableEq ι]

structure EntropyVector (ι : Type*) [DecidableEq ι] where
  S : Finset ι → ℝ
  nonneg : ∀ A, 0 ≤ S A
  empty : S ∅ = 0

def mutualInfo (E : EntropyVector ι) (A B : Finset ι) : ℝ :=
  E.S A + E.S B - E.S (A ∪ B)

def Submodular (f : Finset ι → ℝ) : Prop :=
  ∀ X Y, f (X ∪ Y) + f (X ∩ Y) ≤ f X + f Y

def Subadditivity (E : EntropyVector ι) : Prop :=
  ∀ A B, Disjoint A B → E.S (A ∪ B) ≤ E.S A + E.S B

def StrongSubadditivity (E : EntropyVector ι) : Prop :=
  ∀ A B C, Disjoint A B → Disjoint B C → Disjoint A C →
    E.S (A ∪ B ∪ C) + E.S B ≤ E.S (A ∪ B) + E.S (B ∪ C)

def ArakiLieb (E : EntropyVector ι) : Prop :=
  ∀ A B, Disjoint A B → |E.S A - E.S B| ≤ E.S (A ∪ B)

def MonogamyMI (E : EntropyVector ι) : Prop :=
  ∀ A B C, Disjoint A B → Disjoint B C → Disjoint A C →
    E.S A + E.S B + E.S C + E.S (A ∪ B ∪ C)
      ≤ E.S (A ∪ B) + E.S (A ∪ C) + E.S (B ∪ C)

def IsHolographic (E : EntropyVector ι) : Prop :=
  Submodular E.S ∧ MonogamyMI E

theorem subadditivity_of_submodular (E : EntropyVector ι)
    (h : Submodular E.S) : Subadditivity E := by
  intro A B hAB
  have key := h A B
  rw [Finset.disjoint_iff_inter_eq_empty.mp hAB, E.empty] at key
  linarith

theorem strongSubadditivity_of_submodular (E : EntropyVector ι)
    (h : Submodular E.S) : StrongSubadditivity E := by
  intro A B C _ _ hAC
  have hU : (A ∪ B) ∪ (B ∪ C) = A ∪ B ∪ C := by
    ext x; simp only [Finset.mem_union]; tauto
  have hI : (A ∪ B) ∩ (B ∪ C) = B := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hx1, hx2⟩
      rcases hx1 with hA | hB
      · rcases hx2 with hB | hC
        · exact hB
        · exact absurd hC (Finset.disjoint_left.mp hAC hA)
      · exact hB
    · intro hB; exact ⟨Or.inr hB, Or.inl hB⟩
  have key := h (A ∪ B) (B ∪ C)
  rw [hU, hI] at key
  linarith

theorem subadditivity_and_ssa_of_isHolographic (E : EntropyVector ι)
    (h : IsHolographic E) : Subadditivity E ∧ StrongSubadditivity E :=
  ⟨subadditivity_of_submodular E h.1, strongSubadditivity_of_submodular E h.1⟩

def cardModel (ι : Type*) [DecidableEq ι] : EntropyVector ι where
  S := fun A => (A.card : ℝ)
  nonneg := fun A => by positivity
  empty := by simp

private theorem card_union_of_disjoint' {s t : Finset ι} (h : Disjoint s t) :
    (s ∪ t).card = s.card + t.card := by
  have h' := Finset.card_union_add_card_inter s t
  rw [Finset.disjoint_iff_inter_eq_empty.mp h, Finset.card_empty] at h'
  omega

theorem cardModel_submodular (ι : Type*) [DecidableEq ι] :
    Submodular (cardModel ι).S := by
  intro X Y
  change ((X ∪ Y).card : ℝ) + ((X ∩ Y).card : ℝ) ≤ (X.card : ℝ) + (Y.card : ℝ)
  have h : ((X ∪ Y).card : ℝ) + ((X ∩ Y).card : ℝ) = (X.card : ℝ) + (Y.card : ℝ) := by
    exact_mod_cast Finset.card_union_add_card_inter X Y
  linarith

theorem cardModel_monogamy (ι : Type*) [DecidableEq ι] :
    MonogamyMI (cardModel ι) := by
  intro A B C hAB hBC hAC
  change (A.card : ℝ) + (B.card : ℝ) + (C.card : ℝ) + ((A ∪ B ∪ C).card : ℝ)
      ≤ ((A ∪ B).card : ℝ) + ((A ∪ C).card : ℝ) + ((B ∪ C).card : ℝ)
  have eAB := card_union_of_disjoint' hAB
  have eAC := card_union_of_disjoint' hAC
  have eBC := card_union_of_disjoint' hBC
  have hABC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  have eABC := card_union_of_disjoint' hABC
  have keyN : A.card + B.card + C.card + (A ∪ B ∪ C).card
      = (A ∪ B).card + (A ∪ C).card + (B ∪ C).card := by omega
  have keyR : (A.card : ℝ) + (B.card : ℝ) + (C.card : ℝ) + ((A ∪ B ∪ C).card : ℝ)
      = ((A ∪ B).card : ℝ) + ((A ∪ C).card : ℝ) + ((B ∪ C).card : ℝ) := by
    exact_mod_cast keyN
  linarith

theorem cardModel_isHolographic (ι : Type*) [DecidableEq ι] :
    IsHolographic (cardModel ι) :=
  ⟨cardModel_submodular ι, cardModel_monogamy ι⟩

theorem cardModel_arakiLieb (ι : Type*) [DecidableEq ι] : ArakiLieb (cardModel ι) := by
  intro A B hAB
  show |(A.card : ℝ) - (B.card : ℝ)| ≤ ((A ∪ B).card : ℝ)
  rw [card_union_of_disjoint' hAB]
  push_cast
  have hA : (0 : ℝ) ≤ (A.card : ℝ) := by positivity
  have hB : (0 : ℝ) ≤ (B.card : ℝ) := by positivity
  rw [abs_le]
  constructor <;> linarith

def EntropyVector.add (E₁ E₂ : EntropyVector ι) : EntropyVector ι where
  S := fun A => E₁.S A + E₂.S A
  nonneg := fun A => add_nonneg (E₁.nonneg A) (E₂.nonneg A)
  empty := by rw [E₁.empty, E₂.empty]; ring

def EntropyVector.smul (c : ℝ) (hc : 0 ≤ c) (E : EntropyVector ι) : EntropyVector ι where
  S := fun A => c * E.S A
  nonneg := fun A => mul_nonneg hc (E.nonneg A)
  empty := by rw [E.empty]; ring

@[simp] theorem EntropyVector.add_S (E₁ E₂ : EntropyVector ι) (A : Finset ι) :
    (E₁.add E₂).S A = E₁.S A + E₂.S A := rfl

@[simp] theorem EntropyVector.smul_S (c : ℝ) (hc : 0 ≤ c) (E : EntropyVector ι) (A : Finset ι) :
    (E.smul c hc).S A = c * E.S A := rfl

theorem Submodular.add {f g : Finset ι → ℝ} (hf : Submodular f) (hg : Submodular g) :
    Submodular (fun A => f A + g A) := by
  intro X Y
  have h1 := hf X Y
  have h2 := hg X Y
  show (f (X ∪ Y) + g (X ∪ Y)) + (f (X ∩ Y) + g (X ∩ Y)) ≤ (f X + g X) + (f Y + g Y)
  linarith

theorem Submodular.smul {c : ℝ} (hc : 0 ≤ c) {f : Finset ι → ℝ} (hf : Submodular f) :
    Submodular (fun A => c * f A) := by
  intro X Y
  show c * f (X ∪ Y) + c * f (X ∩ Y) ≤ c * f X + c * f Y
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (hf X Y) hc

theorem isHolographic_add {E₁ E₂ : EntropyVector ι}
    (h₁ : IsHolographic E₁) (h₂ : IsHolographic E₂) : IsHolographic (E₁.add E₂) := by
  refine ⟨h₁.1.add h₂.1, ?_⟩
  intro A B C hAB hBC hAC
  have m1 := h₁.2 A B C hAB hBC hAC
  have m2 := h₂.2 A B C hAB hBC hAC
  simp only [EntropyVector.add_S]
  linarith

theorem isHolographic_smul {c : ℝ} (hc : 0 ≤ c) {E : EntropyVector ι}
    (h : IsHolographic E) : IsHolographic (E.smul c hc) := by
  refine ⟨h.1.smul hc, ?_⟩
  intro A B C hAB hBC hAC
  have m := h.2 A B C hAB hBC hAC
  simp only [EntropyVector.smul_S]
  nlinarith [mul_le_mul_of_nonneg_left m hc]

theorem isHolographic_conic_comb {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    {E₁ E₂ : EntropyVector ι} (h₁ : IsHolographic E₁) (h₂ : IsHolographic E₂) :
    IsHolographic ((E₁.smul c₁ hc₁).add (E₂.smul c₂ hc₂)) :=
  isHolographic_add (isHolographic_smul hc₁ h₁) (isHolographic_smul hc₂ h₂)

theorem mutualInfo_nonneg (E : EntropyVector ι) (h : Subadditivity E)
    {A B : Finset ι} (hAB : Disjoint A B) : 0 ≤ mutualInfo E A B := by
  have := h A B hAB
  unfold mutualInfo
  linarith

def tripartiteInfo (E : EntropyVector ι) (A B C : Finset ι) : ℝ :=
  E.S A + E.S B + E.S C - E.S (A ∪ B) - E.S (A ∪ C) - E.S (B ∪ C) + E.S (A ∪ B ∪ C)

theorem tripartiteInfo_eq_mutualInfo (E : EntropyVector ι) (A B C : Finset ι) :
    tripartiteInfo E A B C
      = mutualInfo E A B + mutualInfo E A C - mutualInfo E A (B ∪ C) := by
  unfold tripartiteInfo mutualInfo
  rw [Finset.union_assoc]
  ring

theorem mmi_iff_tripartite_nonpos (E : EntropyVector ι) :
    MonogamyMI E ↔ ∀ A B C : Finset ι, Disjoint A B → Disjoint B C → Disjoint A C →
      tripartiteInfo E A B C ≤ 0 := by
  unfold MonogamyMI tripartiteInfo
  constructor
  · intro h A B C hab hbc hac
    have := h A B C hab hbc hac
    linarith
  · intro h A B C hab hbc hac
    have := h A B C hab hbc hac
    linarith

section GraphMinCut

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def cut (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℝ :=
  ∑ u ∈ S, ∑ v ∈ Sᶜ, if G.Adj u v then (1 : ℝ) else 0

theorem cut_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    0 ≤ cut G S := by
  unfold cut
  refine Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun v _ => ?_))
  split_ifs <;> norm_num

theorem cut_empty (G : SimpleGraph V) [DecidableRel G.Adj] : cut G ∅ = 0 := by
  unfold cut; simp

theorem cut_submodular (G : SimpleGraph V) [DecidableRel G.Adj] :
    Submodular (cut G) := by
  have cutEq : ∀ S : Finset V, cut G S
      = ∑ u, ∑ v, if u ∈ S ∧ v ∉ S then (if G.Adj u v then (1 : ℝ) else 0) else 0 := by
    intro S
    unfold cut
    rw [← Fintype.sum_ite_mem S]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    by_cases hu : u ∈ S
    · simp only [hu, if_true, true_and, ← Finset.mem_compl]
      rw [Fintype.sum_ite_mem Sᶜ]
    · simp [hu]
  intro X Y
  rw [cutEq (X ∪ Y), cutEq (X ∩ Y), cutEq X, cutEq Y,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun u _ => ?_)
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun v _ => ?_)
  have hw : (0 : ℝ) ≤ if G.Adj u v then (1 : ℝ) else 0 := by split_ifs <;> norm_num
  by_cases hux : u ∈ X <;> by_cases huy : u ∈ Y <;>
    by_cases hvx : v ∈ X <;> by_cases hvy : v ∈ Y <;>
    simp [hux, huy, hvx, hvy] <;> linarith [hw]

noncomputable def cutEntropyVector (G : SimpleGraph V) [DecidableRel G.Adj] :
    EntropyVector V where
  S := cut G
  nonneg := cut_nonneg G
  empty := cut_empty G

theorem cutEntropyVector_subadditivity (G : SimpleGraph V) [DecidableRel G.Adj] :
    Subadditivity (cutEntropyVector G) :=
  subadditivity_of_submodular (cutEntropyVector G) (cut_submodular G)

theorem cutEntropyVector_strongSubadditivity (G : SimpleGraph V) [DecidableRel G.Adj] :
    StrongSubadditivity (cutEntropyVector G) :=
  strongSubadditivity_of_submodular (cutEntropyVector G) (cut_submodular G)

theorem cut_monogamyMI (G : SimpleGraph V) [DecidableRel G.Adj] :
    MonogamyMI (cutEntropyVector G) := by
  have cutEq : ∀ S : Finset V, cut G S
      = ∑ u, ∑ v, if u ∈ S ∧ v ∉ S then (if G.Adj u v then (1 : ℝ) else 0) else 0 := by
    intro S
    unfold cut
    rw [← Fintype.sum_ite_mem S]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    by_cases hu : u ∈ S
    · simp only [hu, if_true, true_and, ← Finset.mem_compl]
      rw [Fintype.sum_ite_mem Sᶜ]
    · simp [hu]
  intro A B C hAB hBC hAC
  change cut G A + cut G B + cut G C + cut G (A ∪ B ∪ C) ≤
    cut G (A ∪ B) + cut G (A ∪ C) + cut G (B ∪ C)
  rw [cutEq A, cutEq B, cutEq C, cutEq (A ∪ B ∪ C),
      cutEq (A ∪ B), cutEq (A ∪ C), cutEq (B ∪ C)]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => ?_))
  have hw : (0 : ℝ) ≤ if G.Adj u v then (1 : ℝ) else 0 := by split_ifs <;> norm_num
  have duAB : ¬ (u ∈ A ∧ u ∈ B) := fun ⟨ha, hb⟩ => Finset.disjoint_left.mp hAB ha hb
  have duBC : ¬ (u ∈ B ∧ u ∈ C) := fun ⟨hb, hc⟩ => Finset.disjoint_left.mp hBC hb hc
  have duAC : ¬ (u ∈ A ∧ u ∈ C) := fun ⟨ha, hc⟩ => Finset.disjoint_left.mp hAC ha hc
  have dvAB : ¬ (v ∈ A ∧ v ∈ B) := fun ⟨ha, hb⟩ => Finset.disjoint_left.mp hAB ha hb
  have dvBC : ¬ (v ∈ B ∧ v ∈ C) := fun ⟨hb, hc⟩ => Finset.disjoint_left.mp hBC hb hc
  have dvAC : ¬ (v ∈ A ∧ v ∈ C) := fun ⟨ha, hc⟩ => Finset.disjoint_left.mp hAC ha hc
  by_cases hua : u ∈ A <;> by_cases hub : u ∈ B <;> by_cases huc : u ∈ C <;>
    by_cases hva : v ∈ A <;> by_cases hvb : v ∈ B <;> by_cases hvc : v ∈ C <;>
    (try exact False.elim (duAB ⟨hua, hub⟩)) <;>
    (try exact False.elim (duBC ⟨hub, huc⟩)) <;>
    (try exact False.elim (duAC ⟨hua, huc⟩)) <;>
    (try exact False.elim (dvAB ⟨hva, hvb⟩)) <;>
    (try exact False.elim (dvBC ⟨hvb, hvc⟩)) <;>
    (try exact False.elim (dvAC ⟨hva, hvc⟩)) <;>
    simp [hua, hub, huc, hva, hvb, hvc] <;> linarith [hw]

theorem cutEntropyVector_isHolographic (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsHolographic (cutEntropyVector G) :=
  ⟨cut_submodular G, cut_monogamyMI G⟩

noncomputable def happyCutEntropyVector (code : PhysProof.Pregeometry.HaPPYCode)
    (G : SimpleGraph V) [DecidableRel G.Adj] : EntropyVector V :=
  (cutEntropyVector G).smul (Real.log code.bondDim)
    (Real.log_nonneg (by exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) code.bondDim_ge)))

theorem happyCutEntropyVector_isHolographic (code : PhysProof.Pregeometry.HaPPYCode)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsHolographic (happyCutEntropyVector code G) :=
  isHolographic_smul _ (cutEntropyVector_isHolographic G)

end GraphMinCut

def ghzS (X : Finset (Fin 4)) : ℕ := if X = ∅ ∨ X = Finset.univ then 0 else 1

def ghzModel : EntropyVector (Fin 4) where
  S := fun X => (ghzS X : ℝ)
  nonneg := fun X => by positivity
  empty := by simp [ghzS]

@[simp] private theorem ghzModel_S (X : Finset (Fin 4)) :
    ghzModel.S X = (ghzS X : ℝ) := rfl

theorem mmi_independent_of_sa_ssa :
    ∃ E : EntropyVector (Fin 4),
      Subadditivity E ∧ StrongSubadditivity E ∧ ¬ MonogamyMI E := by
  refine ⟨ghzModel, ?_, ?_, ?_⟩
  ·
    intro A B _
    simp only [ghzModel_S]
    have hN : ∀ A B : Finset (Fin 4), Disjoint A B → ghzS (A ∪ B) ≤ ghzS A + ghzS B := by
      decide
    exact_mod_cast hN A B ‹_›
  ·
    intro A B C _ _ _
    simp only [ghzModel_S]
    have hN : ∀ A B C : Finset (Fin 4), Disjoint A B → Disjoint B C → Disjoint A C →
        ghzS (A ∪ B ∪ C) + ghzS B ≤ ghzS (A ∪ B) + ghzS (B ∪ C) := by
      decide
    exact_mod_cast hN A B C ‹_› ‹_› ‹_›
  ·
    intro hmmi
    have h := hmmi {0} {1} {2} (by decide) (by decide) (by decide)
    have e0 : ghzS ({0} : Finset (Fin 4)) = 1 := by decide
    have e1 : ghzS ({1} : Finset (Fin 4)) = 1 := by decide
    have e2 : ghzS ({2} : Finset (Fin 4)) = 1 := by decide
    have e012 : ghzS (({0} : Finset (Fin 4)) ∪ {1} ∪ {2}) = 1 := by decide
    have e01 : ghzS (({0} : Finset (Fin 4)) ∪ {1}) = 1 := by decide
    have e02 : ghzS (({0} : Finset (Fin 4)) ∪ {2}) = 1 := by decide
    have e12 : ghzS (({1} : Finset (Fin 4)) ∪ {2}) = 1 := by decide
    simp only [ghzModel_S, e0, e1, e2, e012, e01, e02, e12, Nat.cast_one] at h
    norm_num at h

assert_no_sorry subadditivity_of_submodular
assert_no_sorry strongSubadditivity_of_submodular
assert_no_sorry subadditivity_and_ssa_of_isHolographic
assert_no_sorry card_union_of_disjoint'
assert_no_sorry cardModel_submodular
assert_no_sorry cardModel_monogamy
assert_no_sorry cardModel_isHolographic
assert_no_sorry cut_nonneg
assert_no_sorry cut_empty
assert_no_sorry cardModel_arakiLieb
assert_no_sorry cut_submodular
assert_no_sorry cutEntropyVector_subadditivity
assert_no_sorry cutEntropyVector_strongSubadditivity
assert_no_sorry mmi_independent_of_sa_ssa
assert_no_sorry isHolographic_add
assert_no_sorry isHolographic_smul
assert_no_sorry isHolographic_conic_comb
assert_no_sorry mutualInfo_nonneg
assert_no_sorry tripartiteInfo_eq_mutualInfo
assert_no_sorry mmi_iff_tripartite_nonpos

example : Subadditivity (cardModel (Fin 3)) :=
  (subadditivity_and_ssa_of_isHolographic (cardModel (Fin 3))
    (cardModel_isHolographic (Fin 3))).1

example : StrongSubadditivity (cardModel (Fin 3)) :=
  (subadditivity_and_ssa_of_isHolographic (cardModel (Fin 3))
    (cardModel_isHolographic (Fin 3))).2

end PhysProof.Targets.HolographicEntropyCone
