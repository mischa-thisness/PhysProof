import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.ThreeLayerOrders
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.SetTheory.Cardinal.Finite

/-! Upper bounds for thin partial orders — at most `2 ^ n * 2 ^ (⌊n/2⌋ ⌈n/2⌉)` labelled orders on `n` points have no chain of three points, and at most `n!` are total. -/

namespace PhysProof.Pregeometry.ThreeLayer

open Finset

def HasThreeChain {α : Type*} (P : PartialOrder α) : Prop :=
  ∃ x y z, P.lt x y ∧ P.lt y z

def IsTotalOrder {α : Type*} (P : PartialOrder α) : Prop :=
  ∀ x y, P.le x y ∨ P.le y x

theorem mul_le_half_mul_half (a b : ℕ) : b * a ≤ ((a + b) / 2) * ((a + b + 1) / 2) := by
  have h : 4 * (b * a) ≤ (a + b) * (a + b) := by
    have h' : 4 * ((b : ℤ) * a) ≤ (a + b) * (a + b) := by nlinarith [sq_nonneg ((a : ℤ) - b)]
    exact_mod_cast h'
  generalize b * a = p at h ⊢
  generalize a + b = n at h ⊢
  rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
  · rw [show 2 * q / 2 = q by omega, show (2 * q + 1) / 2 = q by omega]
    nlinarith
  · rw [show (2 * q + 1) / 2 = q by omega, show (2 * q + 1 + 1) / 2 = q + 1 by omega]
    have e : (2 * q + 1) * (2 * q + 1) = 4 * (q * (q + 1)) + 1 := by ring
    rw [e] at h
    omega

open Classical in
noncomputable def twoLayerCode {n : ℕ} (P : PartialOrder (Fin n)) :
    Σ _ : Finset (Fin n), Fin n → Finset (Fin n) :=
  ⟨Finset.univ.filter fun x => ∃ y, P.lt x y, fun x => Finset.univ.filter fun y => P.lt x y⟩

open Classical in
noncomputable def twoLayerCodes (n : ℕ) :
    Finset (Σ _ : Finset (Fin n), Fin n → Finset (Fin n)) :=
  Finset.univ.sigma fun A => Fintype.piFinset fun x => if x ∈ A then Aᶜ.powerset else {∅}

theorem card_twoLayerCodes_le (n : ℕ) :
    (twoLayerCodes n).card ≤ 2 ^ n * 2 ^ ((n / 2) * ((n + 1) / 2)) := by
  classical
  rw [twoLayerCodes, Finset.card_sigma]
  have h : ∀ A ∈ (Finset.univ : Finset (Finset (Fin n))),
      (Fintype.piFinset fun x => if x ∈ A then Aᶜ.powerset else {∅}).card ≤
        2 ^ ((n / 2) * ((n + 1) / 2)) := by
    intro A _
    have hc : ∀ x : Fin n, (if x ∈ A then Aᶜ.powerset else {∅} : Finset (Finset (Fin n))).card =
        if x ∈ A then 2 ^ Aᶜ.card else 1 := by
      intro x
      split_ifs
      · rw [Finset.card_powerset]
      · rfl
    rw [Fintype.card_piFinset, Finset.prod_congr rfl fun x _ => hc x, Finset.prod_ite_mem,
      Finset.univ_inter, Finset.prod_const, ← pow_mul]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have hs : A.card + Aᶜ.card = n := by
      rw [Finset.card_add_card_compl, Fintype.card_fin]
    have := mul_le_half_mul_half A.card Aᶜ.card
    rwa [hs] at this
  refine (Finset.sum_le_card_nsmul _ _ _ h).trans ?_
  rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin, smul_eq_mul]

theorem twoLayer_ncard_le (n : ℕ) :
    {P : PartialOrder (Fin n) | ¬ HasThreeChain P}.ncard ≤
      2 ^ n * 2 ^ ((n / 2) * ((n + 1) / 2)) := by
  classical
  refine le_trans ?_ (card_twoLayerCodes_le n)
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn twoLayerCode ?_ ?_ (Finset.finite_toSet _)
  · intro P hP
    rw [Finset.mem_coe, twoLayerCodes, Finset.mem_sigma]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Fintype.mem_piFinset]
    intro x
    by_cases hx : ∃ y, P.lt x y
    · rw [if_pos (by simpa [twoLayerCode] using hx), Finset.mem_powerset]
      intro y hy
      have hy' : P.lt x y := by simpa [twoLayerCode] using hy
      rw [Finset.mem_compl]
      intro hy2
      have hy3 : ∃ z, P.lt y z := by simpa [twoLayerCode] using hy2
      obtain ⟨z, hz⟩ := hy3
      exact hP ⟨x, y, z, hy', hz⟩
    · rw [if_neg (by simpa [twoLayerCode] using hx), Finset.mem_singleton]
      refine Finset.eq_empty_of_forall_notMem fun y hy => hx ⟨y, ?_⟩
      simpa [twoLayerCode] using hy
  · intro P _ Q _ h
    have h2 : (fun x => Finset.univ.filter fun y => P.lt x y) =
        fun x => Finset.univ.filter fun y => Q.lt x y := eq_of_heq (Sigma.mk.inj h).2
    refine PartialOrder.ext_lt fun x y => ?_
    have h3 : y ∈ Finset.univ.filter (fun y => P.lt x y) ↔
        y ∈ Finset.univ.filter (fun y => Q.lt x y) := by rw [congrFun h2 x]
    rw [Finset.mem_filter, Finset.mem_filter] at h3
    exact ⟨fun hp => (h3.mp ⟨Finset.mem_univ _, hp⟩).2, fun hp => (h3.mpr ⟨Finset.mem_univ _, hp⟩).2⟩

open Classical in
noncomputable def heightRank {n : ℕ} (P : PartialOrder (Fin n)) (x : Fin n) : Fin n :=
  ⟨(Finset.univ.filter fun y => P.lt y x).card, by
    have h : x ∉ Finset.univ.filter fun y => P.lt y x := fun hx =>
      @lt_irrefl _ P.toPreorder x (Finset.mem_filter.mp hx).2
    have h2 := Finset.card_lt_univ_of_notMem h
    rwa [Fintype.card_fin] at h2⟩

theorem heightRank_lt {n : ℕ} (P : PartialOrder (Fin n)) {x y : Fin n} (h : P.lt x y) :
    heightRank P x < heightRank P y := by
  classical
  refine Fin.mk_lt_mk.mpr (Finset.card_lt_card ?_)
  refine Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz => ?_, fun he => ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      @lt_trans _ P.toPreorder _ _ _ (Finset.mem_filter.mp hz).2 h⟩
  · have hx : x ∈ Finset.univ.filter fun z => P.lt z y :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    rw [← he] at hx
    exact @lt_irrefl _ P.toPreorder x (Finset.mem_filter.mp hx).2

theorem totalOrder_trichotomy {α : Type*} {P : PartialOrder α} (hP : IsTotalOrder P) (x y : α) :
    P.lt x y ∨ x = y ∨ P.lt y x := by
  by_cases h : x = y
  · exact Or.inr (Or.inl h)
  · rcases hP x y with h1 | h1
    · exact Or.inl (@lt_of_le_of_ne _ P _ _ h1 h)
    · exact Or.inr (Or.inr (@lt_of_le_of_ne _ P _ _ h1 (Ne.symm h)))

theorem heightRank_lt_iff {n : ℕ} {P : PartialOrder (Fin n)} (hP : IsTotalOrder P)
    (x y : Fin n) : heightRank P x < heightRank P y ↔ P.lt x y := by
  refine ⟨fun h => ?_, heightRank_lt P⟩
  rcases totalOrder_trichotomy hP x y with h1 | h1 | h1
  · exact h1
  · exact (Nat.ne_of_lt (Fin.lt_def.mp h)
      (congrArg (fun z => (heightRank P z).val) h1)).elim
  · exact (Nat.lt_asymm (Fin.lt_def.mp h) (Fin.lt_def.mp (heightRank_lt P h1))).elim

theorem totalOrder_ncard_le (n : ℕ) :
    {P : PartialOrder (Fin n) | IsTotalOrder P}.ncard ≤ n.factorial := by
  have hinj : ∀ P : {P : PartialOrder (Fin n) | IsTotalOrder P},
      Function.Injective (heightRank P.1) := by
    intro P x y h
    rcases totalOrder_trichotomy P.2 x y with h1 | h1 | h1
    · exact absurd h (ne_of_lt (heightRank_lt P.1 h1))
    · exact h1
    · exact absurd h.symm (ne_of_lt (heightRank_lt P.1 h1))
  let f : {P : PartialOrder (Fin n) | IsTotalOrder P} → (Fin n ↪ Fin n) :=
    fun P => ⟨heightRank P.1, hinj P⟩
  have hf : Function.Injective f := by
    intro P Q h
    have h' : heightRank P.1 = heightRank Q.1 := congrArg (fun e : Fin n ↪ Fin n => (e : _ → _)) h
    refine Subtype.ext (PartialOrder.ext_lt fun x y => ?_)
    exact (heightRank_lt_iff P.2 x y).symm.trans (by rw [h']; exact heightRank_lt_iff Q.2 x y)
  have h := Nat.card_le_card_of_injective f hf
  rwa [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin,
    Nat.descFactorial_self] at h

end PhysProof.Pregeometry.ThreeLayer

assert_no_sorry PhysProof.Pregeometry.ThreeLayer.twoLayer_ncard_le
assert_no_sorry PhysProof.Pregeometry.ThreeLayer.totalOrder_ncard_le
assert_pure_kernel PhysProof.Pregeometry.ThreeLayer.twoLayer_ncard_le
assert_pure_kernel PhysProof.Pregeometry.ThreeLayer.totalOrder_ncard_le
