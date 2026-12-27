import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Yes-or-no questions — A rule for "it from bit": states form a convex set, and every chance of yes that respects mixing counts as a question. A definition of admissible theories, not a derivation of physics. -/

namespace PhysProof.ItFromBit

open Finset

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure StateSpace (V : Type*) [AddCommGroup V] [Module ℝ V] where
  states : Set V
  convex : Convex ℝ states
  nonempty : states.Nonempty

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def StateSpace.mix (S : StateSpace V) (ω ω' : S.states) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : S.states :=
  ⟨a • (ω : V) + b • (ω' : V), S.convex ω.2 ω'.2 ha hb hab⟩

set_option genInjectivity false in
set_option genSizeOfSpec false in
@[ext]
structure Question (S : StateSpace V) where
  yes : S.states → ℝ
  nonneg : ∀ ω, 0 ≤ yes ω
  le_one : ∀ ω, yes ω ≤ 1
  yes_mix : ∀ ω ω' a b (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
    yes (S.mix ω ω' a b ha hb hab) = a * yes ω + b * yes ω'

namespace Question

variable {S : StateSpace V}

def always (S : StateSpace V) : Question S where
  yes _ := 1
  nonneg _ := zero_le_one
  le_one _ := le_rfl
  yes_mix _ _ a b _ _ hab := by linarith

def negate (q : Question S) : Question S where
  yes ω := 1 - q.yes ω
  nonneg ω := by linarith [q.le_one ω]
  le_one ω := by linarith [q.nonneg ω]
  yes_mix ω ω' a b ha hb hab := by
    rw [q.yes_mix]
    linear_combination -hab

theorem negate_negate (q : Question S) : q.negate.negate = q := by
  ext ω
  simp [negate]

def Exclusive (q r : Question S) : Prop := ∀ ω, q.yes ω + r.yes ω ≤ 1

def or (q r : Question S) (h : Exclusive q r) : Question S where
  yes ω := q.yes ω + r.yes ω
  nonneg ω := add_nonneg (q.nonneg ω) (r.nonneg ω)
  le_one := h
  yes_mix ω ω' a b ha hb hab := by
    rw [q.yes_mix, r.yes_mix]
    ring

theorem exclusive_iff_le_negate (q r : Question S) :
    Exclusive q r ↔ ∀ ω, r.yes ω ≤ q.negate.yes ω := by
  refine forall_congr' fun ω => ?_
  simp only [negate]
  constructor <;> intro h <;> linarith

theorem or_negate (q : Question S) :
    q.or q.negate (fun ω => by simp [negate]) = always S := by
  ext ω
  simp [or, negate, always]

theorem yes_eq_sum (q : Question S) {ι : Type*} (s : Finset ι) (w : ι → ℝ) (ω : ι → S.states)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1) (τ : S.states)
    (hτ : (τ : V) = ∑ i ∈ s, w i • (ω i : V)) :
    q.yes τ = ∑ i ∈ s, w i * q.yes (ω i) := by
  classical
  induction s using Finset.induction_on generalizing w τ with
  | empty => simp at hs
  | insert j s hj ih =>
    rw [sum_insert hj] at hs hτ ⊢
    have hwj : 0 ≤ w j := hw j (mem_insert_self j s)
    have hws : ∀ i ∈ s, 0 ≤ w i := fun i hi => hw i (mem_insert_of_mem hi)
    have hr : 0 ≤ ∑ i ∈ s, w i := sum_nonneg hws
    rcases hr.eq_or_lt with h0 | hpos
    · have hz : ∀ i ∈ s, w i = 0 := (sum_eq_zero_iff_of_nonneg hws).1 h0.symm
      have h1 : w j = 1 := by linarith
      have e1 : ∑ i ∈ s, w i • (ω i : V) = 0 :=
        sum_eq_zero fun i hi => by rw [hz i hi, zero_smul]
      have e2 : ∑ i ∈ s, w i * q.yes (ω i) = 0 :=
        sum_eq_zero fun i hi => by rw [hz i hi, zero_mul]
      have : τ = ω j := Subtype.ext (by rw [hτ, e1, h1, one_smul, add_zero])
      rw [this, e2, h1, one_mul, add_zero]
    · set r := ∑ i ∈ s, w i with hrdef
      have hne : r ≠ 0 := hpos.ne'
      have hsum : ∑ i ∈ s, w i / r = 1 := by rw [← sum_div, ← hrdef, div_self hne]
      have hnn : ∀ i ∈ s, 0 ≤ w i / r := fun i hi => div_nonneg (hws i hi) hr
      have hmem : ∑ i ∈ s, (w i / r) • (ω i : V) ∈ S.states :=
        S.convex.sum_mem hnn hsum fun i _ => (ω i).2
      have key := ih (fun i => w i / r) hnn hsum ⟨_, hmem⟩ rfl
      have hmix : τ = S.mix (ω j) ⟨_, hmem⟩ (w j) r hwj hr hs := by
        apply Subtype.ext
        simp only [StateSpace.mix, hτ, smul_sum, smul_smul]
        congr 1
        refine sum_congr rfl fun i _ => ?_
        rw [mul_div_cancel₀ _ hne]
      rw [hmix, q.yes_mix, key, mul_sum]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      field_simp

theorem sum_eq_sum_of_balance (q : Question S) {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (ω : ι → S.states) (hu : ∀ i ∈ s, 0 ≤ u i) (hv : ∀ i ∈ s, 0 ≤ v i)
    (huv : ∑ i ∈ s, u i = ∑ i ∈ s, v i)
    (h : ∑ i ∈ s, u i • (ω i : V) = ∑ i ∈ s, v i • (ω i : V)) :
    ∑ i ∈ s, u i * q.yes (ω i) = ∑ i ∈ s, v i * q.yes (ω i) := by
  have hr : 0 ≤ ∑ i ∈ s, u i := sum_nonneg hu
  rcases hr.eq_or_lt with h0 | hpos
  · have hzu : ∀ i ∈ s, u i = 0 := (sum_eq_zero_iff_of_nonneg hu).1 h0.symm
    have hzv : ∀ i ∈ s, v i = 0 := (sum_eq_zero_iff_of_nonneg hv).1 (by rw [← huv, ← h0])
    rw [sum_eq_zero fun i hi => by rw [hzu i hi, zero_mul],
      sum_eq_zero fun i hi => by rw [hzv i hi, zero_mul]]
  · set r := ∑ i ∈ s, u i with hrdef
    have hne : r ≠ 0 := hpos.ne'
    have hsu : ∑ i ∈ s, u i / r = 1 := by rw [← sum_div, ← hrdef, div_self hne]
    have hsv : ∑ i ∈ s, v i / r = 1 := by rw [← sum_div, ← huv, div_self hne]
    have hnu : ∀ i ∈ s, 0 ≤ u i / r := fun i hi => div_nonneg (hu i hi) hr
    have hnv : ∀ i ∈ s, 0 ≤ v i / r := fun i hi => div_nonneg (hv i hi) hr
    have hmem : ∑ i ∈ s, (u i / r) • (ω i : V) ∈ S.states :=
      S.convex.sum_mem hnu hsu fun i _ => (ω i).2
    have e1 : ∀ w : ι → ℝ, ∑ i ∈ s, (w i / r) • (ω i : V) = r⁻¹ • ∑ i ∈ s, w i • (ω i : V) := by
      intro w
      rw [smul_sum]
      exact sum_congr rfl fun i _ => by rw [smul_smul, div_eq_inv_mul]
    have k1 := q.yes_eq_sum s _ ω hnu hsu ⟨_, hmem⟩ rfl
    have k2 := q.yes_eq_sum s _ ω hnv hsv ⟨_, hmem⟩ (by
      change ∑ i ∈ s, (u i / r) • (ω i : V) = _
      rw [e1 u, e1 v, h])
    have k3 := k1.symm.trans k2
    have e2 : ∀ w : ι → ℝ, ∑ i ∈ s, w i / r * q.yes (ω i) = r⁻¹ * ∑ i ∈ s, w i * q.yes (ω i) := by
      intro w
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [e2 u, e2 v] at k3
    exact mul_left_cancel₀ (inv_ne_zero hne) k3

theorem sum_eq_zero_of_balance (q : Question S) {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (ω : ι → S.states) (hw : ∑ i ∈ s, w i = 0) (h : ∑ i ∈ s, w i • (ω i : V) = 0) :
    ∑ i ∈ s, w i * q.yes (ω i) = 0 := by
  have hs : ∀ i, w i = max (w i) 0 - max (-w i) 0 := fun i => by
    rcases le_total 0 (w i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have k := q.sum_eq_sum_of_balance s (fun i => max (w i) 0) (fun i => max (-w i) 0) ω
    (fun i _ => le_max_right _ _) (fun i _ => le_max_right _ _)
    (by
      rw [← sub_eq_zero, ← sum_sub_distrib]; refine Eq.trans ?_ hw
      exact sum_congr rfl fun i _ => (hs i).symm)
    (by
      rw [← sub_eq_zero, ← sum_sub_distrib]; refine Eq.trans ?_ h
      exact sum_congr rfl fun i _ => by rw [← sub_smul, ← hs i])
  rw [← sub_eq_zero, ← sum_sub_distrib] at k
  rw [← k]
  exact sum_congr rfl fun i _ => by rw [← sub_mul, ← hs i]

theorem exists_affineMap (q : Question S) :
    ∃ A : V →ᵃ[ℝ] ℝ, ∀ ω : S.states, q.yes ω = A ω := by
  classical
  obtain ⟨o, ho⟩ := S.nonempty
  have : Nonempty S.states := ⟨⟨o, ho⟩⟩
  let d : S.states → V := fun ω => (ω : V) - o
  obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent ℝ (Set.range d)
  choose! f hf using fun x (hx : x ∈ b) => hbs hx
  have hli' : LinearIndepOn ℝ id b := hli
  let B := Module.Basis.extend hli'
  let g : V → ℝ := fun x => q.yes (f x) - q.yes ⟨o, ho⟩
  let L : V →ₗ[ℝ] ℝ := B.constr ℝ fun x => if (x : V) ∈ b then g x else 0
  have hL : ∀ x ∈ b, L x = g x := by
    intro x hx
    have hx' : x ∈ hli'.extend (Set.subset_univ b) := hli'.subset_extend _ hx
    have := B.constr_basis ℝ (fun x => if (x : V) ∈ b then g x else 0) ⟨x, hx'⟩
    rw [show B ⟨x, hx'⟩ = x from Module.Basis.extend_apply_self hli' ⟨x, hx'⟩] at this
    exact this.trans (ite_eq_left hx)
  refine ⟨L.toAffineMap + AffineMap.const ℝ V (q.yes ⟨o, ho⟩ - L o), fun ω => ?_⟩
  have hmem : d ω ∈ Submodule.span ℝ b := by
    rw [hspan]
    exact Submodule.subset_span ⟨ω, rfl⟩
  obtain ⟨c, hcb, hc⟩ := (Finsupp.mem_span_iff_linearCombination ℝ b (d ω)).1 hmem |>.imp
    fun c hc => (⟨trivial, hc⟩ : True ∧ _)
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hc
  have hLd : L (d ω) = ∑ x ∈ c.support, c x * g x := by
    rw [← hc, map_sum]
    exact sum_congr rfl fun x _ => by rw [map_smul, smul_eq_mul, hL x x.2]
  let W : Option (Option b) → ℝ := fun t => match t with
    | none => 1
    | some none => (∑ x ∈ c.support, c x) - 1
    | some (some x) => -c x
  let Ω : Option (Option b) → S.states := fun t => match t with
    | none => ω
    | some none => ⟨o, ho⟩
    | some (some x) => f x
  have hfx : ∀ x : b, ((f x : S.states) : V) = x + o := fun x =>
    sub_eq_iff_eq_add.1 (hf x x.2)
  have key := q.sum_eq_zero_of_balance (insertNone (insertNone c.support)) W Ω
    (by simp only [sum_insertNone, W, sum_neg_distrib]; ring) (by
      simp only [sum_insertNone, W, Ω, one_smul, hfx, smul_add, sum_add_distrib, neg_smul,
        sum_neg_distrib, sub_smul, sum_smul]
      have : (ω : V) = ∑ x ∈ c.support, c x • (x : V) + o := by
        rw [hc]; simp [d]
      rw [this]
      abel)
  simp only [sum_insertNone, W, Ω, one_mul, neg_mul, sum_neg_distrib] at key
  have hLω : L (ω : V) = L (d ω) + L o := by simp [d]
  change q.yes ω = L (ω : V) + (q.yes ⟨o, ho⟩ - L o)
  rw [hLω, hLd]
  simp only [g, mul_sub, sum_sub_distrib, ← sum_mul]
  linarith

end Question

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure Measurement (S : StateSpace V) (ι : Type*) [Fintype ι] where
  ask : ι → Question S
  total : ∀ ω, ∑ i, (ask i).yes ω = 1

namespace Measurement

variable {S : StateSpace V} {ι : Type*} [Fintype ι]

def ofQuestion (q : Question S) : Measurement S Bool where
  ask b := if b then q else q.negate
  total ω := by simp [Question.negate]

def among (M : Measurement S ι) (A : Finset ι) : Question S where
  yes ω := ∑ i ∈ A, (M.ask i).yes ω
  nonneg ω := sum_nonneg fun i _ => (M.ask i).nonneg ω
  le_one ω := by
    rw [← M.total ω]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ A) fun i _ _ => (M.ask i).nonneg ω
  yes_mix ω ω' a b ha hb hab := by
    simp only [Question.yes_mix, sum_add_distrib, mul_sum]

theorem among_compl [DecidableEq ι] (M : Measurement S ι) (A : Finset ι) :
    M.among Aᶜ = (M.among A).negate := by
  ext ω
  simp only [among, Question.negate]
  linarith [M.total ω, sum_add_sum_compl A fun i => (M.ask i).yes ω]

def Identifies (M : Measurement S ι) (ω : ι → S.states) : Prop :=
  ∀ i, (M.ask i).yes (ω i) = 1

theorem Identifies.yes_eq [DecidableEq ι] {M : Measurement S ι} {ω : ι → S.states}
    (h : M.Identifies ω) (i j : ι) : (M.ask i).yes (ω j) = if i = j then 1 else 0 := by
  split_ifs with hij
  · rw [hij]; exact h j
  · have h1 := M.total (ω j)
    rw [← add_sum_erase univ _ (mem_univ j), h j] at h1
    have h2 : ∑ k ∈ univ.erase j, (M.ask k).yes (ω j) = 0 := by linarith
    exact (sum_eq_zero_iff_of_nonneg fun k _ => (M.ask k).nonneg (ω j)).1 h2 i
      (mem_erase.2 ⟨hij, mem_univ i⟩)

theorem Identifies.affineIndependent {M : Measurement S ι} {ω : ι → S.states}
    (h : M.Identifies ω) : AffineIndependent ℝ fun i => (ω i : V) := by
  classical
  rw [affineIndependent_iff]
  intro s w hw hv i hi
  have k := (M.ask i).sum_eq_zero_of_balance s w ω hw hv
  simpa [h.yes_eq, hi] using k

theorem Identifies.card_le [FiniteDimensional ℝ V] {M : Measurement S ι} {ω : ι → S.states}
    (h : M.Identifies ω) : Fintype.card ι ≤ Module.finrank ℝ V + 1 :=
  h.affineIndependent.card_le_finrank_succ.trans
    (Nat.succ_le_succ (Submodule.finrank_le _))

end Measurement

end PhysProof.ItFromBit
