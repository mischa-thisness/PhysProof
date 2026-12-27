import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import PhysProof.CategoryTheory.CechSetCohomology
import Mathlib.Logic.Relation
import Mathlib.Algebra.Group.Basic
import Mathlib.Util.AssertNoSorry

/-! Triviality and non-triviality criteria for the down-set Čech classes — Star-shaped, confluent and forest-like import covers have trivial H1; the library's H2 formula, with non-commutative coefficients, only detects overlapping pairs. -/

namespace PhysProof.CategoryTheory.CechSet

variable {V : Type*}

theorem memDown_trans {imp : V → V → Prop} {a b c : V}
    (h₁ : MemDown imp a b) (h₂ : MemDown imp b c) : MemDown imp a c :=
  Relation.ReflTransGen.trans h₁ h₂

theorem overlaps_symm {imp : V → V → Prop} {i j : V} (h : Overlaps imp i j) :
    Overlaps imp j i :=
  let ⟨v, hi, hj⟩ := h
  ⟨v, hj, hi⟩

structure IsLocalCentre (imp : V → V → Prop) (M : List V) (r : V → V) : Prop where
  mem : ∀ i ∈ M, r i ∈ M
  eq_of_overlaps : ∀ i ∈ M, ∀ j ∈ M, Overlaps imp i j → r i = r j
  common : ∀ i ∈ M, ∀ j ∈ M, ∀ k ∈ M, ∀ v, MemDown imp i v → MemDown imp j v →
    MemDown imp k v → ∃ u, MemDown imp i u ∧ MemDown imp j u ∧ MemDown imp k u ∧
      MemDown imp (r i) u

theorem h1_trivial_of_localCentre {imp : V → V → Prop} {M : List V} {r : V → V}
    (hr : IsLocalCentre imp M r) (Γ : Type*) [Group Γ] : ¬ H1Nontrivial imp M Γ := by
  rintro ⟨g, hg, hnb⟩
  refine hnb ⟨fun i => g i (r i), ?_⟩
  intro i hi j hj hov
  obtain ⟨v, hiv, hjv⟩ := hov
  obtain ⟨u, hiu, hju, -, hru⟩ := hr.common i hi j hj j hj v hiv hjv hjv
  have hc := hg i hi j hj (r i) (hr.mem i hi) ⟨u, hiu, hju, hru⟩
  have hij := hr.eq_of_overlaps i hi j hj ⟨v, hiv, hjv⟩
  show g i j = g i (r i) * (g j (r j))⁻¹
  rw [← hij, hc, mul_inv_cancel_right]

theorem h2_trivial_of_localCentre_commutative {imp : V → V → Prop} {M : List V} {r : V → V}
    (hr : IsLocalCentre imp M r) (Γ : Type*) [CommGroup Γ] : ¬ H2Nontrivial imp M Γ := by
  rintro ⟨w, hw, hnb⟩
  refine hnb ⟨fun j k => w (r j) j k, ?_⟩
  rintro i hi j hj k hk ⟨v, hiv, hjv, hkv⟩
  obtain ⟨u, hiu, hju, hku, hru⟩ := hr.common i hi j hj k hk v hiv hjv hkv
  have hc := hw (r i) (hr.mem i hi) i hi j hj k hk ⟨u, hru, hiu, hju, hku⟩
  have hij := hr.eq_of_overlaps i hi j hj ⟨v, hiv, hjv⟩
  show w i j k = w (r i) i j * w (r j) j k * (w (r i) i k)⁻¹
  rw [← hij]
  have h2 := mul_inv_eq_one.mp hc
  have h3 : w i j k = w (r i) i j * (w (r i) i k)⁻¹ * w (r i) j k := by
    rw [← h2]
    simp [mul_comm, mul_left_comm]
  rw [h3, mul_right_comm]

theorem exists_localCentre_of_top {imp : V → V → Prop} {M : List V} {t : V}
    (ht : t ∈ M) (h : ∀ m ∈ M, MemDown imp t m) : ∃ r, IsLocalCentre imp M r :=
  ⟨fun _ => t, fun _ _ => ht, fun _ _ _ _ _ => rfl,
    fun i hi _ _ _ _ v h₁ h₂ h₃ => ⟨v, h₁, h₂, h₃, memDown_trans (h i hi) h₁⟩⟩

theorem exists_localCentre_of_common_dependency {imp : V → V → Prop} {M : List V} {b : V}
    (h : ∀ m ∈ M, MemDown imp m b) : ∃ r, IsLocalCentre imp M r := by
  cases M with
  | nil =>
    exact ⟨id, fun _ hi => hi, fun i hi => by simp at hi, fun i hi => by simp at hi⟩
  | cons t L =>
    have ht : t ∈ t :: L := by simp
    exact ⟨fun _ => t, fun _ _ => ht, fun _ _ _ _ _ => rfl,
      fun i hi j hj k hk _ _ _ _ => ⟨b, h i hi, h j hj, h k hk, h t ht⟩⟩

def IsConfluent (imp : V → V → Prop) : Prop :=
  ∀ a b c, MemDown imp a b → MemDown imp a c → Overlaps imp b c

theorem overlaps_trans_of_confluent {imp : V → V → Prop} (hc : IsConfluent imp)
    {i j k : V} (h₁ : Overlaps imp i j) (h₂ : Overlaps imp j k) : Overlaps imp i k := by
  obtain ⟨v, hiv, hjv⟩ := h₁
  obtain ⟨u, hju, hku⟩ := h₂
  obtain ⟨d, hvd, hud⟩ := hc j v u hjv hju
  exact ⟨d, memDown_trans hiv hvd, memDown_trans hku hud⟩

theorem exists_localCentre_of_confluent {imp : V → V → Prop} (hc : IsConfluent imp)
    (M : List V) : ∃ r, IsLocalCentre imp M r := by
  classical
  let P : V → V → Prop := fun i m => m ∈ M ∧ Overlaps imp i m
  let r : V → V := fun i => @Classical.epsilon V ⟨i⟩ (P i)
  have hr : ∀ i ∈ M, P i (r i) := fun i hi =>
    @Classical.epsilon_spec V (P i) ⟨i, hi, overlaps_self imp i⟩
  refine ⟨r, fun i hi => (hr i hi).1, ?_, ?_⟩
  · intro i _ j _ hij
    have hP : P i = P j := by
      funext m
      exact propext ⟨fun h => ⟨h.1, overlaps_trans_of_confluent hc (overlaps_symm hij) h.2⟩,
        fun h => ⟨h.1, overlaps_trans_of_confluent hc hij h.2⟩⟩
    show @Classical.epsilon V ⟨i⟩ (P i) = @Classical.epsilon V ⟨j⟩ (P j)
    rw [hP]
  · intro i hi j _ k _ v hiv hjv hkv
    obtain ⟨u, hiu, hru⟩ := (hr i hi).2
    obtain ⟨d, hvd, hud⟩ := hc i v u hiv hiu
    exact ⟨d, memDown_trans hiv hvd, memDown_trans hjv hvd, memDown_trans hkv hvd,
      memDown_trans hru hud⟩

theorem isConfluent_of_at_most_one_import {imp : V → V → Prop}
    (h : ∀ a b c, imp a b → imp a c → b = c) : IsConfluent imp := by
  intro a b c hab hac
  have hU : Relator.RightUnique imp := fun x y z hy hz => h x y z hy hz
  rcases Relation.ReflTransGen.total_of_right_unique hU hab hac with hbc | hcb
  · exact ⟨c, hbc, memDown_self imp c⟩
  · exact ⟨b, memDown_self imp b, hcb⟩

def IsLaminar (imp : V → V → Prop) (M : List V) : Prop :=
  ∀ i ∈ M, ∀ j ∈ M, Overlaps imp i j → MemDown imp i j ∨ MemDown imp j i

theorem exists_maximal_above (imp : V → V → Prop) (i : V) (L : List V) :
    ∃ m, (m = i ∨ m ∈ L) ∧ MemDown imp m i ∧
      ∀ s ∈ L, MemDown imp s m → MemDown imp m s := by
  induction L with
  | nil => exact ⟨i, Or.inl rfl, memDown_self imp i, fun s hs => by simp at hs⟩
  | cons a L ih =>
    obtain ⟨m, hm, hmi, hmax⟩ := ih
    by_cases h : MemDown imp a m ∧ ¬ MemDown imp m a
    · refine ⟨a, Or.inr (by simp), memDown_trans h.1 hmi, ?_⟩
      intro s hs hsa
      rcases List.mem_cons.mp hs with rfl | hs
      · exact hsa
      · exact memDown_trans h.1 (hmax s hs (memDown_trans hsa h.1))
    · refine ⟨m, hm.imp id (List.mem_cons_of_mem a), hmi, ?_⟩
      intro s hs hsm
      rcases List.mem_cons.mp hs with rfl | hs
      · by_contra hn
        exact h ⟨hsm, hn⟩
      · exact hmax s hs hsm

theorem exists_localCentre_of_laminar {imp : V → V → Prop} {M : List V}
    (hl : IsLaminar imp M) : ∃ r, IsLocalCentre imp M r := by
  classical
  let P : V → V → Prop := fun i m =>
    m ∈ M ∧ MemDown imp m i ∧ ∀ s ∈ M, MemDown imp s m → MemDown imp m s
  let r : V → V := fun i => @Classical.epsilon V ⟨i⟩ (P i)
  have hex : ∀ i ∈ M, ∃ m, P i m := by
    intro i hi
    obtain ⟨m, hm, hmi, hmax⟩ := exists_maximal_above imp i M
    refine ⟨m, ?_, hmi, hmax⟩
    rcases hm with rfl | hm
    · exact hi
    · exact hm
  have hr : ∀ i ∈ M, P i (r i) := fun i hi => @Classical.epsilon_spec V (P i) (hex i hi)
  have key : ∀ i ∈ M, ∀ j ∈ M, MemDown imp i j → P i = P j := by
    intro i hi j _ hij
    funext m
    refine propext ⟨fun h => ⟨h.1, memDown_trans h.2.1 hij, h.2.2⟩, fun h => ⟨h.1, ?_, h.2.2⟩⟩
    obtain ⟨n, hn, hni, -⟩ := hex i hi
    rcases hl m h.1 n hn ⟨j, h.2.1, memDown_trans hni hij⟩ with hmn | hnm
    · exact memDown_trans hmn hni
    · exact memDown_trans (h.2.2 n hn hnm) hni
  refine ⟨r, fun i hi => (hr i hi).1, ?_, ?_⟩
  · intro i hi j hj hij
    have hP : P i = P j := by
      rcases hl i hi j hj hij with h | h
      · exact key i hi j hj h
      · exact (key j hj i hi h).symm
    show @Classical.epsilon V ⟨i⟩ (P i) = @Classical.epsilon V ⟨j⟩ (P j)
    rw [hP]
  · intro i hi j _ k _ v hiv hjv hkv
    exact ⟨v, hiv, hjv, hkv, memDown_trans (hr i hi).2.1 hiv⟩

theorem isLaminar_of_at_most_one_importer {imp : V → V → Prop}
    (h : ∀ a b c, imp a c → imp b c → a = b) (M : List V) : IsLaminar imp M := by
  rintro i - j - ⟨v, hiv, hjv⟩
  have hU : Relator.RightUnique (Function.swap imp) := fun x y z hy hz => h y z x hy hz
  rcases Relation.ReflTransGen.total_of_right_unique hU hiv.swap hjv.swap with hij | hji
  · exact Or.inr hij.swap
  · exact Or.inl hji.swap

theorem isLaminar_of_chain {imp : V → V → Prop} {M : List V}
    (h : ∀ i ∈ M, ∀ j ∈ M, MemDown imp i j ∨ MemDown imp j i) : IsLaminar imp M :=
  fun i hi j hj _ => h i hi j hj

theorem h1_trivial_of_top {imp : V → V → Prop} {M : List V} {t : V}
    (ht : t ∈ M) (h : ∀ m ∈ M, MemDown imp t m) (Γ : Type*) [Group Γ] :
    ¬ H1Nontrivial imp M Γ :=
  let ⟨_, hr⟩ := exists_localCentre_of_top ht h
  h1_trivial_of_localCentre hr Γ

theorem h1_trivial_of_common_dependency {imp : V → V → Prop} {M : List V} {b : V}
    (h : ∀ m ∈ M, MemDown imp m b) (Γ : Type*) [Group Γ] : ¬ H1Nontrivial imp M Γ :=
  let ⟨_, hr⟩ := exists_localCentre_of_common_dependency h
  h1_trivial_of_localCentre hr Γ

theorem h1_trivial_of_confluent {imp : V → V → Prop} (hc : IsConfluent imp)
    (M : List V) (Γ : Type*) [Group Γ] : ¬ H1Nontrivial imp M Γ :=
  let ⟨_, hr⟩ := exists_localCentre_of_confluent hc M
  h1_trivial_of_localCentre hr Γ

theorem h1_trivial_of_laminar {imp : V → V → Prop} {M : List V} (hl : IsLaminar imp M)
    (Γ : Type*) [Group Γ] : ¬ H1Nontrivial imp M Γ :=
  let ⟨_, hr⟩ := exists_localCentre_of_laminar hl
  h1_trivial_of_localCentre hr Γ

theorem h1_trivial_of_at_most_one_importer {imp : V → V → Prop}
    (h : ∀ a b c, imp a c → imp b c → a = b) (M : List V) (Γ : Type*) [Group Γ] :
    ¬ H1Nontrivial imp M Γ :=
  h1_trivial_of_laminar (isLaminar_of_at_most_one_importer h M) Γ

theorem h1_trivial_of_at_most_one_import {imp : V → V → Prop}
    (h : ∀ a b c, imp a b → imp a c → b = c) (M : List V) (Γ : Type*) [Group Γ] :
    ¬ H1Nontrivial imp M Γ :=
  h1_trivial_of_confluent (isConfluent_of_at_most_one_import h) M Γ

theorem h2_trivial_of_top_commutative {imp : V → V → Prop} {M : List V} {t : V}
    (ht : t ∈ M) (h : ∀ m ∈ M, MemDown imp t m) (Γ : Type*) [CommGroup Γ] :
    ¬ H2Nontrivial imp M Γ :=
  let ⟨_, hr⟩ := exists_localCentre_of_top ht h
  h2_trivial_of_localCentre_commutative hr Γ

theorem h2_trivial_of_common_dependency_commutative {imp : V → V → Prop} {M : List V} {b : V}
    (h : ∀ m ∈ M, MemDown imp m b) (Γ : Type*) [CommGroup Γ] : ¬ H2Nontrivial imp M Γ :=
  let ⟨_, hr⟩ := exists_localCentre_of_common_dependency h
  h2_trivial_of_localCentre_commutative hr Γ

theorem h2_trivial_of_confluent_commutative {imp : V → V → Prop} (hc : IsConfluent imp)
    (M : List V) (Γ : Type*) [CommGroup Γ] : ¬ H2Nontrivial imp M Γ :=
  let ⟨_, hr⟩ := exists_localCentre_of_confluent hc M
  h2_trivial_of_localCentre_commutative hr Γ

theorem h2_trivial_of_laminar_commutative {imp : V → V → Prop} {M : List V}
    (hl : IsLaminar imp M) (Γ : Type*) [CommGroup Γ] : ¬ H2Nontrivial imp M Γ :=
  let ⟨_, hr⟩ := exists_localCentre_of_laminar hl
  h2_trivial_of_localCentre_commutative hr Γ

theorem tree_with_two_leaves_not_confluent :
    (∀ a b c : ℕ, (a = 0 ∧ (c = 1 ∨ c = 2)) → (b = 0 ∧ (c = 1 ∨ c = 2)) → a = b) ∧
      ¬ IsConfluent (fun x y : ℕ => x = 0 ∧ (y = 1 ∨ y = 2)) := by
  refine ⟨fun a b c h₁ h₂ => h₁.1.trans h₂.1.symm, fun h => ?_⟩
  obtain ⟨v, h₁, h₂⟩ := h 0 1 2 (memDown_of_imports _ ⟨rfl, Or.inl rfl⟩)
    (memDown_of_imports _ ⟨rfl, Or.inr rfl⟩)
  rcases Relation.ReflTransGen.cases_head h₁ with e₁ | ⟨c, ⟨e₁, -⟩, -⟩
  · rcases Relation.ReflTransGen.cases_head h₂ with e₂ | ⟨c, ⟨e₂, -⟩, -⟩
    · exact absurd (e₁.trans e₂.symm) (by decide)
    · exact absurd e₂ (by decide)
  · exact absurd e₁ (by decide)

def HasOverlappingPair (imp : V → V → Prop) (M : List V) : Prop :=
  ∃ x ∈ M, ∃ y ∈ M, x ≠ y ∧ Overlaps imp x y

theorem hasOverlappingPair_of_h1Nontrivial {imp : V → V → Prop} {M : List V}
    {Γ : Type*} [Group Γ] (h : H1Nontrivial imp M Γ) : HasOverlappingPair imp M := by
  by_contra hno
  obtain ⟨g, hg, hnb⟩ := h
  refine hnb ⟨fun _ => 1, ?_⟩
  intro i hi j hj hov
  have hij : i = j := by
    by_contra hne
    exact hno ⟨i, hi, j, hj, hne, hov⟩
  subst hij
  have hself := hg i hi i hi i hi
    ⟨i, memDown_self imp i, memDown_self imp i, memDown_self imp i⟩
  simp [left_eq_mul.mp hself]

theorem hasOverlappingPair_of_h2Nontrivial {imp : V → V → Prop} {M : List V}
    {Γ : Type*} [Group Γ] (h : H2Nontrivial imp M Γ) : HasOverlappingPair imp M := by
  by_contra hno
  have hpair : ∀ i ∈ M, ∀ j ∈ M, Overlaps imp i j → i = j := by
    intro i hi j hj hov
    by_contra hne
    exact hno ⟨i, hi, j, hj, hne, hov⟩
  obtain ⟨w, -, hnb⟩ := h
  refine hnb ⟨fun i _ => w i i i, ?_⟩
  rintro i hi j hj k hk ⟨v, hiv, hjv, hkv⟩
  obtain rfl := hpair i hi j hj ⟨v, hiv, hjv⟩
  obtain rfl := hpair i hi k hk ⟨v, hiv, hkv⟩
  simp

open Classical in
noncomputable def pairCochain {Γ : Type*} (x : V) (a c : Γ) : TwoCochain V Γ :=
  fun i j k => if (i = x ↔ k = x) ∧ ¬ (i = x ↔ j = x) then a else c

theorem pairCochain_isTwoCocycle {Γ : Type*} [Group Γ] (imp : V → V → Prop) (M : List V)
    (x : V) (a c : Γ) : IsTwoCocycle imp M (pairCochain x a c) := by
  intro i _ j _ k _ l _ _
  unfold pairCochain
  by_cases hi : i = x <;> by_cases hj : j = x <;> by_cases hk : k = x <;>
    by_cases hl : l = x <;> simp [hi, hj, hk, hl]

theorem h2Nontrivial_iff_of_noncommutative (imp : V → V → Prop) (M : List V)
    (Γ : Type*) [Group Γ] (hΓ : ∃ a c : Γ, a * c ≠ c * a) :
    H2Nontrivial imp M Γ ↔ HasOverlappingPair imp M := by
  refine ⟨hasOverlappingPair_of_h2Nontrivial, ?_⟩
  rintro ⟨x, hx, y, hy, hxy, v, hxv, hyv⟩
  obtain ⟨a, c, hac⟩ := hΓ
  refine ⟨pairCochain x a c, pairCochain_isTwoCocycle imp M x a c, ?_⟩
  rintro ⟨g, hg⟩
  have hyx : y ≠ x := fun h => hxy h.symm
  have h₁ := hg x hx x hx y hy ⟨v, hxv, hxv, hyv⟩
  have h₂ := hg x hx y hy y hy ⟨v, hxv, hyv, hyv⟩
  have h₃ := hg y hy y hy x hx ⟨v, hyv, hyv, hxv⟩
  have h₄ := hg y hy x hx x hx ⟨v, hyv, hxv, hxv⟩
  have h₅ := hg x hx y hy x hx ⟨v, hxv, hyv, hxv⟩
  simp only [pairCochain, hyx, iff_false, iff_true, not_true_eq_false, not_false_eq_true,
    and_true, and_false, and_self, if_true, if_false, mul_inv_cancel_right] at h₁ h₂ h₃ h₄ h₅
  rw [← h₃] at h₂
  rw [← h₁] at h₄ h₅
  have e₂ : c * g x y = g x y * c := eq_mul_inv_iff_mul_eq.mp h₂
  have e₄ : c * g y x = g y x * c := eq_mul_inv_iff_mul_eq.mp h₄
  have e₅ : a * c = g x y * g y x := eq_mul_inv_iff_mul_eq.mp h₅
  apply hac
  have e₆ : a * c * c = c * (a * c) := by
    rw [e₅, mul_assoc, ← e₄, ← mul_assoc, ← e₂, mul_assoc]
  rw [← mul_assoc] at e₆
  exact mul_right_cancel e₆

theorem h2Nontrivial_of_h1Nontrivial_of_noncommutative {imp : V → V → Prop} {M : List V}
    {Γ : Type*} [Group Γ] (hΓ : ∃ a c : Γ, a * c ≠ c * a) (h : H1Nontrivial imp M Γ) :
    H2Nontrivial imp M Γ :=
  (h2Nontrivial_iff_of_noncommutative imp M Γ hΓ).mpr (hasOverlappingPair_of_h1Nontrivial h)

assert_no_sorry h1_trivial_of_localCentre
assert_no_sorry h2_trivial_of_localCentre_commutative
assert_no_sorry h1_trivial_of_top
assert_no_sorry h1_trivial_of_common_dependency
assert_no_sorry h1_trivial_of_confluent
assert_no_sorry h1_trivial_of_laminar
assert_no_sorry h1_trivial_of_at_most_one_importer
assert_no_sorry h1_trivial_of_at_most_one_import
assert_no_sorry h2_trivial_of_top_commutative
assert_no_sorry h2_trivial_of_common_dependency_commutative
assert_no_sorry h2_trivial_of_confluent_commutative
assert_no_sorry h2_trivial_of_laminar_commutative
assert_no_sorry tree_with_two_leaves_not_confluent
assert_no_sorry h2Nontrivial_iff_of_noncommutative
assert_no_sorry h2Nontrivial_of_h1Nontrivial_of_noncommutative
assert_pure_kernel h1_trivial_of_localCentre
assert_pure_kernel h2_trivial_of_localCentre_commutative
assert_pure_kernel h1_trivial_of_top
assert_pure_kernel h1_trivial_of_common_dependency
assert_pure_kernel h1_trivial_of_confluent
assert_pure_kernel h1_trivial_of_laminar
assert_pure_kernel h1_trivial_of_at_most_one_importer
assert_pure_kernel h1_trivial_of_at_most_one_import
assert_pure_kernel h2_trivial_of_top_commutative
assert_pure_kernel h2_trivial_of_common_dependency_commutative
assert_pure_kernel h2_trivial_of_confluent_commutative
assert_pure_kernel h2_trivial_of_laminar_commutative
assert_pure_kernel tree_with_two_leaves_not_confluent
assert_pure_kernel h2Nontrivial_iff_of_noncommutative
assert_pure_kernel h2Nontrivial_of_h1Nontrivial_of_noncommutative

end PhysProof.CategoryTheory.CechSet
