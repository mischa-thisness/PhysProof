import Mathlib.Logic.Relation
import Mathlib.Algebra.Group.End
import PhysProof.Foundations.Awareness.Core

/-! Čech set-cohomology (down-set nerve) — Set-level Čech machinery over the principal down-set cover of an import graph. -/

namespace PhysProof.CategoryTheory.CechSet

open PhysProof.Awareness

variable {V : Type*} {A : Type*}

def MemDown (imp : V → V → Prop) (m v : V) : Prop :=
  Relation.ReflTransGen imp m v

theorem memDown_self (imp : V → V → Prop) (m : V) : MemDown imp m m :=
  Relation.ReflTransGen.refl

theorem memDown_of_imports (imp : V → V → Prop) {m v : V} (h : imp m v) :
    MemDown imp m v :=
  Relation.ReflTransGen.single h

def Overlaps (imp : V → V → Prop) (i j : V) : Prop :=
  ∃ v, MemDown imp i v ∧ MemDown imp j v

theorem overlaps_self (imp : V → V → Prop) (i : V) : Overlaps imp i i :=
  ⟨i, memDown_self imp i, memDown_self imp i⟩

def LocalFamily (imp : V → V → Prop) (A : Type*) : Type _ :=
  ∀ m v : V, MemDown imp m v → A

def restrictFamily (imp : V → V → Prop) (c : V → A) : LocalFamily imp A :=
  fun _ v _ => c v

def IsCompatible (imp : V → V → Prop) (M : List V)
    (fam : LocalFamily imp A) : Prop :=
  ∀ i ∈ M, ∀ j ∈ M, ∀ v : V, ∀ (hi : MemDown imp i v) (hj : MemDown imp j v),
    fam i v hi = fam j v hj

def GluesTo (imp : V → V → Prop) (M : List V)
    (fam : LocalFamily imp A) (c : V → A) : Prop :=
  ∀ m ∈ M, ∀ v : V, ∀ (h : MemDown imp m v), c v = fam m v h

def IsGlobalSection (imp : V → V → Prop) (M : List V) (c : V → A) : Prop :=
  IsCompatible imp M (restrictFamily imp c)

theorem isGlobalSection_of_fun (imp : V → V → Prop) (M : List V) (c : V → A) :
    IsGlobalSection imp M c := by
  intro _ _ _ _ _ _ _
  rfl

theorem constant_isGlobalSection (imp : V → V → Prop) (M : List V) (a : A) :
    IsGlobalSection imp M (fun _ => a) :=
  isGlobalSection_of_fun imp M _

theorem isCompatible_of_gluesTo (imp : V → V → Prop) (M : List V)
    (fam : LocalFamily imp A) (c : V → A) (h : GluesTo imp M fam c) :
    IsCompatible imp M fam := by
  intro i hi j hj v hvi hvj
  rw [← h i hi v hvi, ← h j hj v hvj]

def GluingProperty (imp : V → V → Prop) (M : List V) (A : Type*) : Prop :=
  ∀ fam : LocalFamily imp A, IsCompatible imp M fam →
    ∃ c : V → A, GluesTo imp M fam c

theorem gluingProperty_holds (imp : V → V → Prop) (M : List V)
    (A : Type*) [Inhabited A] : GluingProperty imp M A := by
  intro fam hcomp
  classical
  refine ⟨fun v =>
    if h : ∃ m, m ∈ M ∧ MemDown imp m v
    then fam h.choose v h.choose_spec.2 else default, ?_⟩
  intro m hm v hv
  have hex : ∃ m', m' ∈ M ∧ MemDown imp m' v := ⟨m, hm, hv⟩
  exact (dif_pos hex).trans
    (hcomp _ hex.choose_spec.1 _ hm v hex.choose_spec.2 hv)

theorem gluesTo_unique_on_cover (imp : V → V → Prop) (M : List V)
    (fam : LocalFamily imp A) {c₁ c₂ : V → A}
    (h₁ : GluesTo imp M fam c₁) (h₂ : GluesTo imp M fam c₂) :
    ∀ v : V, (∃ m, m ∈ M ∧ MemDown imp m v) → c₁ v = c₂ v := by
  rintro v ⟨m, hm, hv⟩
  rw [h₁ m hm v hv, h₂ m hm v hv]

section Cochains

variable {Γ : Type*} [Group Γ]

def OneCochain (V : Type*) (Γ : Type*) : Type _ := V → V → Γ

def IsOneCocycle (imp : V → V → Prop) (M : List V) (g : OneCochain V Γ) : Prop :=
  ∀ i ∈ M, ∀ j ∈ M, ∀ k ∈ M,
    (∃ v, MemDown imp i v ∧ MemDown imp j v ∧ MemDown imp k v) →
      g i k = g i j * g j k

def coboundaryOfZero (h : V → Γ) : OneCochain V Γ :=
  fun i j => h i * (h j)⁻¹

def IsOneCoboundary (imp : V → V → Prop) (M : List V) (g : OneCochain V Γ) : Prop :=
  ∃ h : V → Γ, ∀ i ∈ M, ∀ j ∈ M, Overlaps imp i j → g i j = h i * (h j)⁻¹

theorem coboundaryOfZero_isOneCocycle (imp : V → V → Prop) (M : List V)
    (h : V → Γ) : IsOneCocycle imp M (coboundaryOfZero h) := by
  intro i _ j _ k _ _
  simp only [coboundaryOfZero]
  rw [mul_assoc, inv_mul_cancel_left]

theorem coboundaryOfZero_isOneCoboundary (imp : V → V → Prop) (M : List V)
    (h : V → Γ) : IsOneCoboundary imp M (coboundaryOfZero h) :=
  ⟨h, fun _ _ _ _ _ => rfl⟩

def H1Nontrivial (imp : V → V → Prop) (M : List V)
    (Γ : Type*) [Group Γ] : Prop :=
  ∃ g : OneCochain V Γ, IsOneCocycle imp M g ∧ ¬ IsOneCoboundary imp M g

theorem h1_trivial_singleton (imp : V → V → Prop) (m : V)
    (Γ : Type*) [Group Γ] : ¬ H1Nontrivial imp [m] Γ := by
  rintro ⟨g, hg, hnb⟩
  have hmm : g m m = 1 := by
    have h := hg m (by simp) m (by simp) m (by simp)
      ⟨m, memDown_self imp m, memDown_self imp m, memDown_self imp m⟩
    exact left_eq_mul.mp h
  refine hnb ⟨fun _ => 1, ?_⟩
  intro i hi j hj _
  simp only [List.mem_singleton] at hi hj
  subst hi; subst hj
  simp [hmm]

def TwoCochain (V : Type*) (Γ : Type*) : Type _ := V → V → V → Γ

def IsTwoCocycle (imp : V → V → Prop) (M : List V) (w : TwoCochain V Γ) : Prop :=
  ∀ i ∈ M, ∀ j ∈ M, ∀ k ∈ M, ∀ l ∈ M,
    (∃ v, MemDown imp i v ∧ MemDown imp j v ∧ MemDown imp k v ∧ MemDown imp l v) →
      w j k l * (w i k l)⁻¹ * w i j l * (w i j k)⁻¹ = 1

def coboundaryOfOne (g : OneCochain V Γ) : TwoCochain V Γ :=
  fun i j k => g i j * g j k * (g i k)⁻¹

def IsTwoCoboundary (imp : V → V → Prop) (M : List V) (w : TwoCochain V Γ) : Prop :=
  ∃ g : OneCochain V Γ, ∀ i ∈ M, ∀ j ∈ M, ∀ k ∈ M,
    (∃ v, MemDown imp i v ∧ MemDown imp j v ∧ MemDown imp k v) →
      w i j k = g i j * g j k * (g i k)⁻¹

def H2Nontrivial (imp : V → V → Prop) (M : List V)
    (Γ : Type*) [Group Γ] : Prop :=
  ∃ w : TwoCochain V Γ, IsTwoCocycle imp M w ∧ ¬ IsTwoCoboundary imp M w

theorem h2_trivial_nil (imp : V → V → Prop) (Γ : Type*) [Group Γ] :
    ¬ H2Nontrivial imp ([] : List V) Γ := by
  rintro ⟨w, -, hnb⟩
  refine hnb ⟨fun _ _ => 1, ?_⟩
  intro i hi
  simp at hi

theorem h1_trivial_nil (imp : V → V → Prop) (Γ : Type*) [Group Γ] :
    ¬ H1Nontrivial imp ([] : List V) Γ := by
  rintro ⟨g, -, hnb⟩
  refine hnb ⟨fun _ => 1, ?_⟩
  intro i hi
  simp at hi

end Cochains

namespace PairWitness

def edges2 : String → String → Prop := fun x y =>
  (x = "x1" ∧ y = "w") ∨ (x = "x2" ∧ y = "w")

def tops2 : List String := ["x1", "x2"]

def phantomFamily : LocalFamily edges2 (List (String × ProofKind)) :=
  fun m _ _ =>
    if m = "x1" then [("phantom_edge_thm", ProofKind.genuine)]
    else [("phantom_edge_thm", ProofKind.specified)]

theorem memDown_x1_w : MemDown edges2 "x1" "w" :=
  memDown_of_imports _ (Or.inl ⟨rfl, rfl⟩)

theorem memDown_x2_w : MemDown edges2 "x2" "w" :=
  memDown_of_imports _ (Or.inr ⟨rfl, rfl⟩)

theorem phantomFamily_not_compatible :
    ¬ IsCompatible edges2 tops2 phantomFamily := by
  intro h
  have hw := h "x1" (by simp [tops2]) "x2" (by simp [tops2]) "w"
    memDown_x1_w memDown_x2_w
  simp [phantomFamily] at hw

theorem phantomFamily_not_gluable :
    ¬ ∃ c : String → List (String × ProofKind),
        GluesTo edges2 tops2 phantomFamily c := by
  rintro ⟨c, hc⟩
  exact phantomFamily_not_compatible
    (isCompatible_of_gluesTo edges2 tops2 phantomFamily c hc)

end PairWitness

namespace TriangleWitness

def edges : String → String → Prop := fun x y =>
  (x = "a" ∧ y = "p") ∨ (x = "b" ∧ y = "p") ∨ (x = "b" ∧ y = "q") ∨
  (x = "c" ∧ y = "q") ∨ (x = "c" ∧ y = "r") ∨ (x = "a" ∧ y = "r")

def tops : List String := ["a", "b", "c"]

theorem edges_irrefl : ∀ m : String, ¬ edges m m := by
  intro m h
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
    simp at h

theorem memDown_a {v : String} (h : MemDown edges "a" v) :
    v = "a" ∨ v = "p" ∨ v = "r" := by
  have h' : Relation.ReflTransGen edges "a" v := h
  clear h
  induction h' with
  | refl => exact Or.inl rfl
  | tail _ e ih =>
    rcases ih with rfl | rfl | rfl
    · rcases e with ⟨-, rfl⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨-, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · simp at he
      · simp at he
      · simp at he
      · simp at he
      · exact Or.inr (Or.inr rfl)
    · rcases e with ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ <;>
        simp at he
    · rcases e with ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ <;>
        simp at he

theorem memDown_b {v : String} (h : MemDown edges "b" v) :
    v = "b" ∨ v = "p" ∨ v = "q" := by
  have h' : Relation.ReflTransGen edges "b" v := h
  clear h
  induction h' with
  | refl => exact Or.inl rfl
  | tail _ e ih =>
    rcases ih with rfl | rfl | rfl
    · rcases e with ⟨he, -⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩
      · simp at he
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · simp at he
      · simp at he
      · simp at he
    · rcases e with ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ <;>
        simp at he
    · rcases e with ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ <;>
        simp at he

theorem memDown_c {v : String} (h : MemDown edges "c" v) :
    v = "c" ∨ v = "q" ∨ v = "r" := by
  have h' : Relation.ReflTransGen edges "c" v := h
  clear h
  induction h' with
  | refl => exact Or.inl rfl
  | tail _ e ih =>
    rcases ih with rfl | rfl | rfl
    · rcases e with ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨he, -⟩
      · simp at he
      · simp at he
      · simp at he
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · simp at he
    · rcases e with ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ <;>
        simp at he
    · rcases e with ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ <;>
        simp at he

theorem no_common_abc (v : String) (ha : MemDown edges "a" v)
    (hb : MemDown edges "b" v) (hc : MemDown edges "c" v) : False := by
  rcases memDown_a ha with rfl | rfl | rfl
  · rcases memDown_b hb with h | h | h <;> simp at h
  · rcases memDown_c hc with h | h | h <;> simp at h
  · rcases memDown_b hb with h | h | h <;> simp at h

theorem memDown_a_p : MemDown edges "a" "p" :=
  memDown_of_imports _ (Or.inl ⟨rfl, rfl⟩)

theorem memDown_b_p : MemDown edges "b" "p" :=
  memDown_of_imports _ (Or.inr (Or.inl ⟨rfl, rfl⟩))

theorem memDown_b_q : MemDown edges "b" "q" :=
  memDown_of_imports _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

theorem memDown_c_q : MemDown edges "c" "q" :=
  memDown_of_imports _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))

theorem memDown_c_r : MemDown edges "c" "r" :=
  memDown_of_imports _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))

theorem memDown_a_r : MemDown edges "a" "r" :=
  memDown_of_imports _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))

def sigma : Equiv.Perm ProofKind :=
  Equiv.swap ProofKind.genuine ProofKind.specified

theorem sigma_ne_one : sigma ≠ 1 := by
  intro h
  have h2 : ProofKind.genuine = ProofKind.specified :=
    Equiv.swap_eq_one_iff.mp h
  exact absurd h2 (by decide)

def gW : String → String → Equiv.Perm ProofKind := fun i j =>
  if (i = "a" ∧ j = "b") ∨ (i = "b" ∧ j = "a") then sigma else 1

set_option linter.unusedSimpArgs false in
theorem gW_isOneCocycle : IsOneCocycle edges tops gW := by
  intro i hi j hj k hk hov
  simp only [tops, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at hi hj hk
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    rcases hk with rfl | rfl | rfl <;>
    first
      | (obtain ⟨v, h1, h2, h3⟩ := hov
         exact (no_common_abc v (by assumption) (by assumption)
           (by assumption)).elim)
      | simp [gW, sigma, Equiv.swap_mul_self]

theorem gW_not_isOneCoboundary : ¬ IsOneCoboundary edges tops gW := by
  rintro ⟨h, hh⟩
  have hab := hh "a" (by simp [tops]) "b" (by simp [tops])
    ⟨"p", memDown_a_p, memDown_b_p⟩
  have hbc := hh "b" (by simp [tops]) "c" (by simp [tops])
    ⟨"q", memDown_b_q, memDown_c_q⟩
  have hac := hh "a" (by simp [tops]) "c" (by simp [tops])
    ⟨"r", memDown_a_r, memDown_c_r⟩
  rw [show gW "a" "b" = sigma by simp [gW]] at hab
  rw [show gW "b" "c" = 1 by simp [gW]] at hbc
  rw [show gW "a" "c" = 1 by simp [gW]] at hac
  have hbc' : h "b" = h "c" := mul_inv_eq_one.mp hbc.symm
  have hac' : h "a" = h "c" := mul_inv_eq_one.mp hac.symm
  have hσ : sigma = 1 := by
    rw [hab, hac', ← hbc']
    simp
  exact sigma_ne_one hσ

theorem h1Nontrivial_triangle :
    H1Nontrivial edges tops (Equiv.Perm ProofKind) :=
  ⟨gW, gW_isOneCocycle, gW_not_isOneCoboundary⟩

end TriangleWitness

namespace TetrahedronWitness

def edges : String → String → Prop := fun x y =>
  (x = "a" ∧ y = "p") ∨ (x = "b" ∧ y = "p") ∨ (x = "c" ∧ y = "p") ∨
  (x = "a" ∧ y = "q") ∨ (x = "b" ∧ y = "q") ∨ (x = "d" ∧ y = "q") ∨
  (x = "a" ∧ y = "r") ∨ (x = "c" ∧ y = "r") ∨ (x = "d" ∧ y = "r") ∨
  (x = "b" ∧ y = "s") ∨ (x = "c" ∧ y = "s") ∨ (x = "d" ∧ y = "s")

def tops : List String := ["a", "b", "c", "d"]

theorem edges_irrefl : ∀ m : String, ¬ edges m m := by
  intro m h
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
    ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp at h

theorem memDown_a {v : String} (h : MemDown edges "a" v) :
    v = "a" ∨ v = "p" ∨ v = "q" ∨ v = "r" := by
  have h' : Relation.ReflTransGen edges "a" v := h
  clear h
  induction h' with
  | refl => exact Or.inl rfl
  | tail _ e ih =>
    rcases ih with rfl | rfl | rfl | rfl
    · rcases e with ⟨-, rfl⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨-, rfl⟩ | ⟨he, -⟩ | ⟨he, -⟩ |
        ⟨-, rfl⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩
      · exact Or.inr (Or.inl rfl)
      · simp at he
      · simp at he
      · exact Or.inr (Or.inr (Or.inl rfl))
      · simp at he
      · simp at he
      · exact Or.inr (Or.inr (Or.inr rfl))
      · simp at he
      · simp at he
      · simp at he
      · simp at he
      · simp at he
    · rcases e with ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ |
        ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ <;> simp at he
    · rcases e with ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ |
        ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ <;> simp at he
    · rcases e with ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ |
        ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ <;> simp at he

theorem memDown_b {v : String} (h : MemDown edges "b" v) :
    v = "b" ∨ v = "p" ∨ v = "q" ∨ v = "s" := by
  have h' : Relation.ReflTransGen edges "b" v := h
  clear h
  induction h' with
  | refl => exact Or.inl rfl
  | tail _ e ih =>
    rcases ih with rfl | rfl | rfl | rfl
    · rcases e with ⟨he, -⟩ | ⟨-, rfl⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨-, rfl⟩ | ⟨he, -⟩ |
        ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨-, rfl⟩ | ⟨he, -⟩ | ⟨he, -⟩
      · simp at he
      · exact Or.inr (Or.inl rfl)
      · simp at he
      · simp at he
      · exact Or.inr (Or.inr (Or.inl rfl))
      · simp at he
      · simp at he
      · simp at he
      · simp at he
      · exact Or.inr (Or.inr (Or.inr rfl))
      · simp at he
      · simp at he
    · rcases e with ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ |
        ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ <;> simp at he
    · rcases e with ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ |
        ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ <;> simp at he
    · rcases e with ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ |
        ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ <;> simp at he

theorem memDown_c {v : String} (h : MemDown edges "c" v) :
    v = "c" ∨ v = "p" ∨ v = "r" ∨ v = "s" := by
  have h' : Relation.ReflTransGen edges "c" v := h
  clear h
  induction h' with
  | refl => exact Or.inl rfl
  | tail _ e ih =>
    rcases ih with rfl | rfl | rfl | rfl
    · rcases e with ⟨he, -⟩ | ⟨he, -⟩ | ⟨-, rfl⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ |
        ⟨he, -⟩ | ⟨-, rfl⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨-, rfl⟩ | ⟨he, -⟩
      · simp at he
      · simp at he
      · exact Or.inr (Or.inl rfl)
      · simp at he
      · simp at he
      · simp at he
      · simp at he
      · exact Or.inr (Or.inr (Or.inl rfl))
      · simp at he
      · simp at he
      · exact Or.inr (Or.inr (Or.inr rfl))
      · simp at he
    · rcases e with ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ |
        ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ <;> simp at he
    · rcases e with ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ |
        ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ <;> simp at he
    · rcases e with ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ |
        ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ <;> simp at he

theorem memDown_d {v : String} (h : MemDown edges "d" v) :
    v = "d" ∨ v = "q" ∨ v = "r" ∨ v = "s" := by
  have h' : Relation.ReflTransGen edges "d" v := h
  clear h
  induction h' with
  | refl => exact Or.inl rfl
  | tail _ e ih =>
    rcases ih with rfl | rfl | rfl | rfl
    · rcases e with ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨-, rfl⟩ |
        ⟨he, -⟩ | ⟨he, -⟩ | ⟨-, rfl⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨-, rfl⟩
      · simp at he
      · simp at he
      · simp at he
      · simp at he
      · simp at he
      · exact Or.inr (Or.inl rfl)
      · simp at he
      · simp at he
      · exact Or.inr (Or.inr (Or.inl rfl))
      · simp at he
      · simp at he
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rcases e with ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ |
        ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ <;> simp at he
    · rcases e with ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ |
        ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ <;> simp at he
    · rcases e with ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ |
        ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ <;> simp at he

theorem no_common_abcd (v : String) (ha : MemDown edges "a" v)
    (hb : MemDown edges "b" v) (hc : MemDown edges "c" v)
    (hd : MemDown edges "d" v) : False := by
  rcases memDown_a ha with rfl | rfl | rfl | rfl
  · rcases memDown_b hb with h | h | h | h <;> simp at h
  · rcases memDown_d hd with h | h | h | h <;> simp at h
  · rcases memDown_c hc with h | h | h | h <;> simp at h
  · rcases memDown_b hb with h | h | h | h <;> simp at h

theorem memDown_a_p : MemDown edges "a" "p" :=
  memDown_of_imports _ (Or.inl ⟨rfl, rfl⟩)

theorem memDown_b_p : MemDown edges "b" "p" :=
  memDown_of_imports _ (Or.inr (Or.inl ⟨rfl, rfl⟩))

theorem memDown_c_p : MemDown edges "c" "p" :=
  memDown_of_imports _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

theorem memDown_a_q : MemDown edges "a" "q" :=
  memDown_of_imports _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))

theorem memDown_b_q : MemDown edges "b" "q" :=
  memDown_of_imports _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))

theorem memDown_d_q : MemDown edges "d" "q" :=
  memDown_of_imports _
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))

theorem memDown_a_r : MemDown edges "a" "r" :=
  memDown_of_imports _
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))

theorem memDown_c_r : MemDown edges "c" "r" :=
  memDown_of_imports _
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨rfl, rfl⟩))))))))

theorem memDown_d_r : MemDown edges "d" "r" :=
  memDown_of_imports _
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨rfl, rfl⟩)))))))))

theorem memDown_b_s : MemDown edges "b" "s" :=
  memDown_of_imports _
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))))

theorem memDown_c_s : MemDown edges "c" "s" :=
  memDown_of_imports _
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))))

theorem memDown_d_s : MemDown edges "d" "s" :=
  memDown_of_imports _
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))))))))

def onFace (i j k : String) : Prop :=
  (i = "a" ∧ j = "b" ∧ k = "c") ∨ (i = "a" ∧ j = "c" ∧ k = "b") ∨
  (i = "b" ∧ j = "a" ∧ k = "c") ∨ (i = "b" ∧ j = "c" ∧ k = "a") ∨
  (i = "c" ∧ j = "a" ∧ k = "b") ∨ (i = "c" ∧ j = "b" ∧ k = "a")

instance (i j k : String) : Decidable (onFace i j k) := by
  unfold onFace; infer_instance

def wT : String → String → String → Equiv.Perm ProofKind := fun i j k =>
  if onFace i j k then TriangleWitness.sigma else 1

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1600000 in
theorem wT_isTwoCocycle : IsTwoCocycle edges tops wT := by
  intro i hi j hj k hk l hl hov
  simp only [tops, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at hi hj hk hl
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
    rcases hk with rfl | rfl | rfl | rfl <;> rcases hl with rfl | rfl | rfl | rfl <;>
    first
      | (obtain ⟨v, h1, h2, h3, h4⟩ := hov
         exact (no_common_abcd v (by assumption) (by assumption)
           (by assumption) (by assumption)).elim)
      | simp [wT, onFace, TriangleWitness.sigma, Equiv.swap_mul_self,
          Equiv.swap_inv]

theorem wT_not_isTwoCoboundary : ¬ IsTwoCoboundary edges tops wT := by
  rintro ⟨g, hg⟩
  have habc := hg "a" (by simp [tops]) "b" (by simp [tops]) "c" (by simp [tops])
    ⟨"p", memDown_a_p, memDown_b_p, memDown_c_p⟩
  have habd := hg "a" (by simp [tops]) "b" (by simp [tops]) "d" (by simp [tops])
    ⟨"q", memDown_a_q, memDown_b_q, memDown_d_q⟩
  have hacd := hg "a" (by simp [tops]) "c" (by simp [tops]) "d" (by simp [tops])
    ⟨"r", memDown_a_r, memDown_c_r, memDown_d_r⟩
  have hbcd := hg "b" (by simp [tops]) "c" (by simp [tops]) "d" (by simp [tops])
    ⟨"s", memDown_b_s, memDown_c_s, memDown_d_s⟩
  rw [show wT "a" "b" "c" = TriangleWitness.sigma by simp [wT, onFace]] at habc
  rw [show wT "a" "b" "d" = 1 by simp [wT, onFace]] at habd
  rw [show wT "a" "c" "d" = 1 by simp [wT, onFace]] at hacd
  rw [show wT "b" "c" "d" = 1 by simp [wT, onFace]] at hbcd
  have habd' : g "a" "b" * g "b" "d" = g "a" "d" :=
    mul_inv_eq_one.mp habd.symm
  have hacd' : g "a" "c" * g "c" "d" = g "a" "d" :=
    mul_inv_eq_one.mp hacd.symm
  have hbcd' : g "b" "c" * g "c" "d" = g "b" "d" :=
    mul_inv_eq_one.mp hbcd.symm
  have hkey : g "a" "b" * g "b" "c" = g "a" "c" := by
    have hchain : g "a" "b" * g "b" "c" * g "c" "d" = g "a" "c" * g "c" "d" := by
      rw [mul_assoc, hbcd', habd', hacd']
    exact mul_right_cancel hchain
  have hσ : TriangleWitness.sigma = 1 := by
    rw [habc, hkey, mul_inv_cancel]
  exact TriangleWitness.sigma_ne_one hσ

theorem h2Nontrivial_tetrahedron :
    H2Nontrivial edges tops (Equiv.Perm ProofKind) :=
  ⟨wT, wT_isTwoCocycle, wT_not_isTwoCoboundary⟩

end TetrahedronWitness

example : ∃ v, MemDown TetrahedronWitness.edges "a" v ∧
    MemDown TetrahedronWitness.edges "b" v ∧
    MemDown TetrahedronWitness.edges "c" v :=
  ⟨"p", TetrahedronWitness.memDown_a_p, TetrahedronWitness.memDown_b_p,
    TetrahedronWitness.memDown_c_p⟩
example : ∃ v, MemDown TetrahedronWitness.edges "b" v ∧
    MemDown TetrahedronWitness.edges "c" v ∧
    MemDown TetrahedronWitness.edges "d" v :=
  ⟨"s", TetrahedronWitness.memDown_b_s, TetrahedronWitness.memDown_c_s,
    TetrahedronWitness.memDown_d_s⟩

example : ¬ ∃ v, MemDown TetrahedronWitness.edges "a" v ∧
    MemDown TetrahedronWitness.edges "b" v ∧
    MemDown TetrahedronWitness.edges "c" v ∧
    MemDown TetrahedronWitness.edges "d" v := by
  rintro ⟨v, ha, hb, hc, hd⟩
  exact TetrahedronWitness.no_common_abcd v ha hb hc hd

example : Overlaps TriangleWitness.edges "a" "b" :=
  ⟨"p", TriangleWitness.memDown_a_p, TriangleWitness.memDown_b_p⟩
example : Overlaps TriangleWitness.edges "b" "c" :=
  ⟨"q", TriangleWitness.memDown_b_q, TriangleWitness.memDown_c_q⟩
example : Overlaps TriangleWitness.edges "a" "c" :=
  ⟨"r", TriangleWitness.memDown_a_r, TriangleWitness.memDown_c_r⟩

example :
    IsGlobalSection TriangleWitness.edges TriangleWitness.tops
      (fun _ => [("any_thm", ProofKind.genuine)]) :=
  constant_isGlobalSection _ _ _

example : TriangleWitness.sigma * TriangleWitness.sigma = 1 :=
  Equiv.swap_mul_self _ _

end PhysProof.CategoryTheory.CechSet
