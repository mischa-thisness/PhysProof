import PhysProof.Foundations.Pregeometry.FullThreeLayerOscillatingSum4D
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Three-Layer 4D BD Independence-Polynomial Bounds — Exact fixed-(a,c) expansion, all-coupling (3,b,3) rates ≥ 2 (≥ 3 full), and window/π-slice rates for 4D BD sums. Fixed layer sizes only; cross-size cancellation stays open. -/

noncomputable section
open Finset Filter Topology
open scoped BigOperators

namespace PhysProof.Pregeometry.ThreeLayerIndepPolyLowerBound4D

open PhysProof.Pregeometry
open PhysProof.Pregeometry.ThreeLayerOscillatingSum4D
open PhysProof.Pregeometry.FullThreeLayerOscillatingSum4D

def bd4IntervalWeight (m : ℕ) : ℤ :=
  match m with
  | 0 => -1
  | 1 => 9
  | 2 => -16
  | 3 => 8
  | _ => 0

def phaseOfAngle (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (θ : ℂ))

def invPhaseOfAngle (θ : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * (θ : ℂ)))

def bd4Delta (θ : ℝ) (k : ℕ) : ℂ :=
  Complex.exp (Complex.I * (θ : ℂ) * (bd4IntervalWeight k : ℂ)) - 1

def IsBipartiteIndepSet {α γ : Type*} (D : Finset (α × γ)) (X : Finset α) (Y : Finset γ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, (x, y) ∉ D

open Classical in
def bipartiteIndepPoly {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (A : Finset α) (C : Finset γ) (D : Finset (α × γ)) (z : ℂ) : ℂ :=
  ∑ p ∈ (A.powerset ×ˢ C.powerset).filter (fun p => IsBipartiteIndepSet D p.1 p.2),
    z ^ (p.1.card + p.2.card)

open Classical in
def fullBipartiteIndepPoly {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (A : Finset α) (C : Finset γ) (D : Finset (α × γ)) (z : ℂ) : ℂ :=
  ∑ p ∈ ((A.powerset.erase ∅) ×ˢ (C.powerset.erase ∅)).filter
      (fun p => IsBipartiteIndepSet D p.1 p.2),
    z ^ (p.1.card + p.2.card)

def maxBipartiteIndepNorm {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (A : Finset α) (C : Finset γ) (z : ℂ) : ℝ :=
  (A ×ˢ C).powerset.sup' ⟨∅, Finset.empty_mem_powerset _⟩ fun D =>
    ‖bipartiteIndepPoly A C D z‖

def maxFullBipartiteIndepNorm {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (A : Finset α) (C : Finset γ) (z : ℂ) : ℝ :=
  (A ×ˢ C).powerset.sup' ⟨∅, Finset.empty_mem_powerset _⟩ fun D =>
    ‖fullBipartiteIndepPoly A C D z‖

open Classical in
def activeTupleWeight {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (A : Finset α) (C : Finset γ) (D : Finset (α × γ))
    (r : ℕ) (κ : α × γ → ℕ) (z : ℂ) : ℂ :=
  let nonInd := (A.powerset ×ˢ C.powerset).filter fun p => ¬ IsBipartiteIndepSet D p.1 p.2
  ∑ u ∈ (Fintype.piFinset fun _ : Fin r => nonInd).filter
      (fun u => ∀ e ∈ D, (Finset.univ.filter fun j : Fin r => e.1 ∈ (u j).1 ∧ e.2 ∈ (u j).2).card = κ e),
    ∏ j : Fin r, z ^ ((u j).1.card + (u j).2.card)

open Classical in
def bd4ExpansionCoeff {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (A : Finset α) (C : Finset γ) (D : Finset (α × γ)) (r : ℕ) (θ : ℝ) : ℂ :=
  ∑ κ ∈ Fintype.piFinset (fun _ : D => Finset.range 4),
    (∏ e : D, bd4Delta θ (κ e)) *
      activeTupleWeight A C D r (fun e => if h : e ∈ D then κ ⟨e, h⟩ else 0) (invPhaseOfAngle θ)

def bd4LayeredExpansion {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (A : Finset α) (C : Finset γ) (b : ℕ) (θ : ℝ) : ℂ :=
  ∑ D ∈ (A ×ˢ C).powerset,
    ∑ r ∈ Finset.range (min b (3 * D.card) + 1),
      (b.choose r : ℂ) * bd4ExpansionCoeff A C D r θ *
        bipartiteIndepPoly A C D (invPhaseOfAngle θ) ^ (b - r)

def bd4FullLayeredExpansion {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (A : Finset α) (C : Finset γ) (b : ℕ) (θ : ℝ) : ℂ :=
  ∑ D ∈ (A ×ˢ C).powerset,
    ∑ r ∈ Finset.range (min b (3 * D.card) + 1),
      (b.choose r : ℂ) * bd4ExpansionCoeff A C D r θ *
        fullBipartiteIndepPoly A C D (invPhaseOfAngle θ) ^ (b - r)

def stdFullLayeredOscillatingSum4D (a b c maxK : ℕ) (β : ℝ) : ℂ :=
  fullLayeredOscillatingSum4D (stdBotLayer a b c) (stdMidLayer a b c) (stdTopLayer a b c)
    (stdLayers_disjoint a b c).1 (stdLayers_disjoint a b c).2.1 (stdLayers_disjoint a b c).2.2
    maxK β

def stdBipartiteIndepMax (a c : ℕ) (θ : ℝ) : ℝ :=
  maxBipartiteIndepNorm (Finset.univ : Finset (Fin a)) (Finset.univ : Finset (Fin c))
    (invPhaseOfAngle θ)

def stdFullBipartiteIndepMax (a c : ℕ) (θ : ℝ) : ℝ :=
  maxFullBipartiteIndepNorm (Finset.univ : Finset (Fin a)) (Finset.univ : Finset (Fin c))
    (invPhaseOfAngle θ)

def crownGraph (n : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ ×ˢ Finset.univ).filter fun p => p.1 ≠ p.2

def blockCrown3Graph (m : ℕ) : Finset (Fin (3 * m) × Fin (3 * m)) :=
  (Finset.univ ×ˢ Finset.univ).filter fun p =>
    p.1.val / 3 = p.2.val / 3 ∧ p.1.val % 3 ≠ p.2.val % 3

def IsBipartiteMatching {α γ : Type*} (D : Finset (α × γ)) : Prop :=
  ∀ e₁ ∈ D, ∀ e₂ ∈ D, (e₁.1 = e₂.1 ∨ e₁.2 = e₂.2) → e₁ = e₂

def stdMatchingGraph (k : ℕ) : Finset (Fin k × Fin k) :=
  (Finset.univ ×ˢ Finset.univ).filter fun p => p.1 = p.2

private theorem sum_powerset_pow_card {β : Type*} (S : Finset β) (z : ℂ) :
    ∑ X ∈ S.powerset, z ^ X.card = (1 + z) ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hdisj : Disjoint S.powerset (S.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro T hT1 hT2
      obtain ⟨U, -, rfl⟩ := Finset.mem_image.mp hT2
      exact ha (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self a U))
    have hinj : Set.InjOn (insert a) (S.powerset : Set (Finset β)) := by
      intro T₁ hT₁ T₂ hT₂ heq
      have h1 : a ∉ T₁ := fun h => ha (Finset.mem_powerset.mp hT₁ h)
      have h2 : a ∉ T₂ := fun h => ha (Finset.mem_powerset.mp hT₂ h)
      ext x
      by_cases hx : x = a
      · subst hx; exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
      · have hm : x ∈ insert a T₁ ↔ x ∈ insert a T₂ := by rw [heq]
        simpa [Finset.mem_insert, hx] using hm
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj,
      Finset.card_insert_of_notMem ha, pow_succ]
    have hterm : ∑ T ∈ S.powerset, z ^ (insert a T).card = z * ∑ T ∈ S.powerset, z ^ T.card := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hnot : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
      rw [Finset.card_insert_of_notMem hnot, pow_succ']
    rw [hterm, ih]
    ring

private theorem norm_phaseOfAngle (θ : ℝ) : ‖phaseOfAngle θ‖ = 1 := by
  unfold phaseOfAngle
  have heq : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := by ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

private theorem norm_invPhaseOfAngle (θ : ℝ) : ‖invPhaseOfAngle θ‖ = 1 := by
  unfold invPhaseOfAngle
  have heq : -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

private theorem invPhaseOfAngle_eq_cos_sub_sin (θ : ℝ) :
    invPhaseOfAngle θ = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
  unfold invPhaseOfAngle
  have heq : -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [heq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private theorem phaseOfAngle_mul_invPhaseOfAngle (θ : ℝ) :
    phaseOfAngle θ * invPhaseOfAngle θ = 1 := by
  unfold phaseOfAngle invPhaseOfAngle
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

theorem fullBipartiteIndepPoly_eq_sub {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (A : Finset α) (C : Finset γ) (D : Finset (α × γ)) (z : ℂ) :
    fullBipartiteIndepPoly A C D z =
      bipartiteIndepPoly A C D z - ((1 + z) ^ A.card + (1 + z) ^ C.card - 1) := by
  classical
  let All := (A.powerset ×ˢ C.powerset).filter fun p => IsBipartiteIndepSet D p.1 p.2
  let Full := ((A.powerset.erase ∅) ×ˢ (C.powerset.erase ∅)).filter fun p =>
    IsBipartiteIndepSet D p.1 p.2
  let E1 : Finset (Finset α × Finset γ) := ({∅} : Finset (Finset α)) ×ˢ C.powerset
  let E2 : Finset (Finset α × Finset γ) := A.powerset ×ˢ ({∅} : Finset (Finset γ))
  have hsplit : All = Full ∪ (E1 ∪ E2) := by
    ext ⟨X, Y⟩
    simp only [All, Full, E1, E2, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hX, hY⟩, hind⟩
      by_cases hXe : X = ∅
      · exact Or.inr (Or.inl ⟨hXe, hY⟩)
      · by_cases hYe : Y = ∅
        · exact Or.inr (Or.inr ⟨hX, hYe⟩)
        · exact Or.inl ⟨⟨⟨hXe, hX⟩, ⟨hYe, hY⟩⟩, hind⟩
    · rintro (⟨⟨⟨_, hX⟩, ⟨_, hY⟩⟩, hind⟩ | (⟨rfl, hY⟩ | ⟨hX, rfl⟩))
      · exact ⟨⟨hX, hY⟩, hind⟩
      · exact ⟨⟨Finset.empty_mem_powerset A, hY⟩, fun x hx => (Finset.notMem_empty x hx).elim⟩
      · exact ⟨⟨hX, Finset.empty_mem_powerset C⟩, fun _ _ y hy => (Finset.notMem_empty y hy).elim⟩
  have hdisj : Disjoint Full (E1 ∪ E2) := by
    rw [Finset.disjoint_left]
    rintro ⟨X, Y⟩ h1 h2
    have h1' := (Finset.mem_filter.mp h1).1
    have hXne : X ≠ ∅ := (Finset.mem_erase.mp (Finset.mem_product.mp h1').1).1
    have hYne : Y ≠ ∅ := (Finset.mem_erase.mp (Finset.mem_product.mp h1').2).1
    rcases Finset.mem_union.mp h2 with h | h
    · exact hXne (Finset.mem_singleton.mp (Finset.mem_product.mp h).1)
    · exact hYne (Finset.mem_singleton.mp (Finset.mem_product.mp h).2)
  have hinter : E1 ∩ E2 = {(∅, ∅)} := by
    ext ⟨X, Y⟩
    simp only [E1, E2, Finset.mem_inter, Finset.mem_product, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl, _⟩, ⟨_, rfl⟩⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨rfl, Finset.empty_mem_powerset C⟩, ⟨Finset.empty_mem_powerset A, rfl⟩⟩
  have hE1 : ∑ p ∈ E1, z ^ (p.1.card + p.2.card) = (1 + z) ^ C.card := by
    dsimp only [E1]
    rw [Finset.sum_product, Finset.sum_singleton]
    simpa [Finset.card_empty, zero_add] using sum_powerset_pow_card C z
  have hE2 : ∑ p ∈ E2, z ^ (p.1.card + p.2.card) = (1 + z) ^ A.card := by
    dsimp only [E2]
    rw [Finset.sum_product, Finset.sum_comm]
    simp only [Finset.sum_singleton, Finset.card_empty, add_zero]
    exact sum_powerset_pow_card A z
  have hE12 : ∑ p ∈ E1 ∪ E2, z ^ (p.1.card + p.2.card) =
      (1 + z) ^ A.card + (1 + z) ^ C.card - 1 := by
    have hu := Finset.sum_union_inter (s₁ := E1) (s₂ := E2)
      (f := fun p : Finset α × Finset γ => z ^ (p.1.card + p.2.card))
    simp only [hinter, Finset.sum_singleton, Finset.card_empty, add_zero, pow_zero, hE1, hE2] at hu
    linear_combination hu
  have hall : bipartiteIndepPoly A C D z =
      fullBipartiteIndepPoly A C D z + ((1 + z) ^ A.card + (1 + z) ^ C.card - 1) := by
    unfold bipartiteIndepPoly fullBipartiteIndepPoly
    change ∑ p ∈ All, z ^ (p.1.card + p.2.card) =
      (∑ p ∈ Full, z ^ (p.1.card + p.2.card)) + _
    rw [hsplit, Finset.sum_union hdisj, hE12]
  linear_combination -hall

theorem bipartiteIndepPoly_empty {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (A : Finset α) (C : Finset γ) (z : ℂ) :
    bipartiteIndepPoly A C ∅ z = (1 + z) ^ (A.card + C.card) := by
  classical
  unfold bipartiteIndepPoly
  have hfil : (A.powerset ×ˢ C.powerset).filter (fun p => IsBipartiteIndepSet (∅ : Finset (α × γ)) p.1 p.2) =
      A.powerset ×ˢ C.powerset := by
    refine Finset.filter_true_of_mem fun p _ x _ y _ => Finset.notMem_empty _
  rw [hfil, Finset.sum_product]
  simp_rw [pow_add, ← Finset.mul_sum, sum_powerset_pow_card, ← Finset.sum_mul]
  rw [sum_powerset_pow_card, ← pow_add]

theorem fullBipartiteIndepPoly_crown (n : ℕ) (z : ℂ) :
    fullBipartiteIndepPoly (Finset.univ : Finset (Fin n)) (Finset.univ : Finset (Fin n))
      (crownGraph n) z = (n : ℂ) * z ^ 2 := by
  classical
  unfold fullBipartiteIndepPoly
  have hfil :
      (((Finset.univ : Finset (Fin n)).powerset.erase ∅) ×ˢ
        ((Finset.univ : Finset (Fin n)).powerset.erase ∅)).filter
        (fun p => IsBipartiteIndepSet (crownGraph n) p.1 p.2) =
      Finset.univ.image (fun i : Fin n => (({i} : Finset (Fin n)), ({i} : Finset (Fin n)))) := by
    ext ⟨X, Y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_erase, Finset.mem_powerset,
      Finset.subset_univ, and_true, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hXne, hYne⟩, hind⟩
      obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp hXne
      obtain ⟨j, hj⟩ := Finset.ne_empty_iff_nonempty.mp hYne
      have hij : i = j := by
        by_contra hne
        exact hind i hi j hj
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hne⟩)
      subst hij
      refine ⟨i, ?_, ?_⟩
      · ext x
        simp only [Finset.mem_singleton]
        refine ⟨fun hx => hx ▸ hi, fun hx => ?_⟩
        by_contra hne
        exact hind x hx i hj
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hne⟩)
      · ext y
        simp only [Finset.mem_singleton]
        refine ⟨fun hy => hy ▸ hj, fun hy => ?_⟩
        by_contra hne
        exact hind i hi y hy
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
            Ne.symm hne⟩)
    · rintro ⟨i, rfl, rfl⟩
      refine ⟨⟨(Finset.singleton_nonempty i).ne_empty, (Finset.singleton_nonempty i).ne_empty⟩,
        fun x hx y hy hmem => ?_⟩
      have hne := (Finset.mem_filter.mp hmem).2
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at hne
      exact hne rfl
  rw [hfil, Finset.sum_image]
  · simp [Fintype.card_fin, pow_two]
  · intro i _ j _ heq
    have h1 : ({i} : Finset (Fin n)) = {j} := congrArg Prod.fst heq
    exact Finset.singleton_injective h1

theorem bipartiteIndepPoly_crown (n : ℕ) (z : ℂ) :
    bipartiteIndepPoly (Finset.univ : Finset (Fin n)) (Finset.univ : Finset (Fin n))
      (crownGraph n) z =
      2 * (1 + z) ^ n - 1 + (n : ℂ) * z ^ 2 := by
  have hsub := fullBipartiteIndepPoly_eq_sub
    (Finset.univ : Finset (Fin n)) (Finset.univ : Finset (Fin n)) (crownGraph n) z
  rw [fullBipartiteIndepPoly_crown, Finset.card_univ, Fintype.card_fin] at hsub
  linear_combination -hsub

theorem norm_fullBipartiteIndepPoly_crown (n : ℕ) (θ : ℝ) :
    ‖fullBipartiteIndepPoly (Finset.univ : Finset (Fin n)) (Finset.univ : Finset (Fin n))
      (crownGraph n) (invPhaseOfAngle θ)‖ = (n : ℝ) ∧
    (n : ℝ) ≤ stdFullBipartiteIndepMax n n θ := by
  have hnorm : ‖fullBipartiteIndepPoly (Finset.univ : Finset (Fin n)) (Finset.univ : Finset (Fin n))
      (crownGraph n) (invPhaseOfAngle θ)‖ = (n : ℝ) := by
    rw [fullBipartiteIndepPoly_crown, norm_mul, Complex.norm_natCast, norm_pow,
      norm_invPhaseOfAngle, one_pow, mul_one]
  refine ⟨hnorm, ?_⟩
  rw [← hnorm]
  unfold stdFullBipartiteIndepMax maxFullBipartiteIndepNorm
  exact Finset.le_sup' (fun D => ‖fullBipartiteIndepPoly Finset.univ Finset.univ D (invPhaseOfAngle θ)‖)
    (Finset.mem_powerset.mpr (Finset.filter_subset _ _))

private def finThreeMulEquiv (m : ℕ) : Fin (3 * m) ≃ Fin m × Fin 3 where
  toFun i := (⟨i.val / 3, Nat.div_lt_of_lt_mul (by omega)⟩, ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩)
  invFun p := ⟨3 * p.1.val + p.2.val, by omega⟩
  left_inv i := by ext; dsimp only; omega
  right_inv p := by ext <;> dsimp only <;> omega

theorem bipartiteIndepPoly_blockCrown3Graph (m : ℕ) (z : ℂ) :
    bipartiteIndepPoly (Finset.univ : Finset (Fin (3 * m)))
      (Finset.univ : Finset (Fin (3 * m))) (blockCrown3Graph m) z =
      (1 + 6 * z + 9 * z ^ 2 + 2 * z ^ 3) ^ m := by
  classical
  let e := finThreeMulEquiv m
  let ind3 : Finset (Finset (Fin 3) × Finset (Fin 3)) :=
    ((Finset.univ : Finset (Fin 3)).powerset ×ˢ (Finset.univ : Finset (Fin 3)).powerset).filter
      fun p => IsBipartiteIndepSet (crownGraph 3) p.1 p.2
  have hbij :
      bipartiteIndepPoly (Finset.univ : Finset (Fin (3 * m)))
        (Finset.univ : Finset (Fin (3 * m))) (blockCrown3Graph m) z =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin m => ind3),
        ∏ k : Fin m, z ^ ((f k).1.card + (f k).2.card) := by
    unfold bipartiteIndepPoly
    symm
    refine Finset.sum_bij
      (fun f _ =>
        (Finset.univ.filter fun i : Fin (3 * m) => (e i).2 ∈ (f (e i).1).1,
         Finset.univ.filter fun j : Fin (3 * m) => (e j).2 ∈ (f (e j).1).2))
      ?_ ?_ ?_ ?_
    · intro f hf
      have hfm : ∀ k : Fin m, f k ∈ ind3 := Fintype.mem_piFinset.mp hf
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
         Finset.mem_powerset.mpr (Finset.subset_univ _)⟩, ?_⟩
      intro x hx y hy hmem
      have hxv : (e x).2 ∈ (f (e x).1).1 := (Finset.mem_filter.mp hx).2
      have hyv : (e y).2 ∈ (f (e y).1).2 := (Finset.mem_filter.mp hy).2
      have hbc := (Finset.mem_filter.mp hmem).2
      have hq : (e x).1 = (e y).1 := Fin.ext hbc.1
      have hr : (e x).2 ≠ (e y).2 := fun h => hbc.2 (congrArg Fin.val h)
      rw [← hq] at hyv
      have hind := (Finset.mem_filter.mp (hfm (e x).1)).2
      exact hind (e x).2 hxv (e y).2 hyv
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hr⟩)
    · intro f₁ _ f₂ _ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp only at h1 h2
      funext k
      refine Prod.ext ?_ ?_
      · ext r
        have hm : e.symm (k, r) ∈ Finset.univ.filter (fun i => (e i).2 ∈ (f₁ (e i).1).1) ↔
            e.symm (k, r) ∈ Finset.univ.filter (fun i => (e i).2 ∈ (f₂ (e i).1).1) := by rw [h1]
        simpa [e.apply_symm_apply] using hm
      · ext r
        have hm : e.symm (k, r) ∈ Finset.univ.filter (fun i => (e i).2 ∈ (f₁ (e i).1).2) ↔
            e.symm (k, r) ∈ Finset.univ.filter (fun i => (e i).2 ∈ (f₂ (e i).1).2) := by rw [h2]
        simpa [e.apply_symm_apply] using hm
    · rintro ⟨X, Y⟩ hXY
      have hind := (Finset.mem_filter.mp hXY).2
      let f : Fin m → Finset (Fin 3) × Finset (Fin 3) := fun k =>
        (Finset.univ.filter fun r : Fin 3 => e.symm (k, r) ∈ X,
         Finset.univ.filter fun r : Fin 3 => e.symm (k, r) ∈ Y)
      refine ⟨f, Fintype.mem_piFinset.mpr fun k => ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
           Finset.mem_powerset.mpr (Finset.subset_univ _)⟩, ?_⟩
        intro r₁ hr₁ r₂ hr₂ hcr
        have hne : r₁ ≠ r₂ := (Finset.mem_filter.mp hcr).2
        have hx : e.symm (k, r₁) ∈ X := (Finset.mem_filter.mp hr₁).2
        have hy : e.symm (k, r₂) ∈ Y := (Finset.mem_filter.mp hr₂).2
        refine hind (e.symm (k, r₁)) hx (e.symm (k, r₂)) hy ?_
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
        have hv1 : (e.symm (k, r₁)).val = 3 * k.val + r₁.val := rfl
        have hv2 : (e.symm (k, r₂)).val = 3 * k.val + r₂.val := rfl
        have h1 : (e.symm (k, r₁)).val / 3 = k.val ∧ (e.symm (k, r₁)).val % 3 = r₁.val := by
          rw [hv1]; omega
        have h2 : (e.symm (k, r₂)).val / 3 = k.val ∧ (e.symm (k, r₂)).val % 3 = r₂.val := by
          rw [hv2]; omega
        exact ⟨h1.1.trans h2.1.symm, fun h => hne (Fin.ext (h1.2.symm.trans (h.trans h2.2)))⟩
      · refine Prod.ext ?_ ?_ <;> ext i <;>
          simp only [f, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.eta, e.symm_apply_apply]
    · intro f _
      have hcardX : (Finset.univ.filter fun i : Fin (3 * m) => (e i).2 ∈ (f (e i).1).1).card =
          ∑ k : Fin m, (f k).1.card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun i _ => ⟨(e i).1, (e i).2⟩) ?_ ?_ ?_
        · intro i hi
          exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
        · intro i₁ _ i₂ _ heq
          apply e.injective
          exact Prod.ext (congrArg Sigma.fst heq) (eq_of_heq (Sigma.mk.inj heq).2)
        · rintro ⟨k, r⟩ hkr
          refine ⟨e.symm (k, r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa [e.apply_symm_apply] using (Finset.mem_sigma.mp hkr).2⟩, ?_⟩
          exact Sigma.ext (by simp [e.apply_symm_apply]) (by simp [e.apply_symm_apply])
      have hcardY : (Finset.univ.filter fun i : Fin (3 * m) => (e i).2 ∈ (f (e i).1).2).card =
          ∑ k : Fin m, (f k).2.card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun i _ => ⟨(e i).1, (e i).2⟩) ?_ ?_ ?_
        · intro i hi
          exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
        · intro i₁ _ i₂ _ heq
          apply e.injective
          exact Prod.ext (congrArg Sigma.fst heq) (eq_of_heq (Sigma.mk.inj heq).2)
        · rintro ⟨k, r⟩ hkr
          refine ⟨e.symm (k, r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa [e.apply_symm_apply] using (Finset.mem_sigma.mp hkr).2⟩, ?_⟩
          exact Sigma.ext (by simp [e.apply_symm_apply]) (by simp [e.apply_symm_apply])
      rw [hcardX, hcardY, ← Finset.sum_add_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hbij,
    ← Finset.prod_univ_sum (t := fun _ : Fin m => ind3)
      (f := fun (_ : Fin m) (p : Finset (Fin 3) × Finset (Fin 3)) => z ^ (p.1.card + p.2.card)),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hc3 : ∑ p ∈ ind3, z ^ (p.1.card + p.2.card) = 1 + 6 * z + 9 * z ^ 2 + 2 * z ^ 3 := by
    have h := bipartiteIndepPoly_crown 3 z
    unfold bipartiteIndepPoly at h
    change ∑ p ∈ ind3, z ^ (p.1.card + p.2.card) = _
    rw [h]
    ring
  rw [hc3]

theorem norm_c6IndepPoly_ge_two (θ : ℝ) :
    (2 : ℝ) ≤ ‖1 + 6 * invPhaseOfAngle θ + 9 * invPhaseOfAngle θ ^ 2 +
      2 * invPhaseOfAngle θ ^ 3‖ := by
  have hsq :
      ‖1 + 6 * invPhaseOfAngle θ + 9 * invPhaseOfAngle θ ^ 2 +
        2 * invPhaseOfAngle θ ^ 3‖ ^ 2 =
      4 + 4 * (1 + Real.cos θ) * (4 * Real.cos θ ^ 2 + 17 * Real.cos θ + 19) := by
    rw [invPhaseOfAngle_eq_cos_sub_sin, Complex.sq_norm, Complex.normSq_apply]
    have hre :
        (1 + 6 * ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) +
          9 * ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) ^ 2 +
          2 * ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) ^ 3).re =
        1 + 6 * Real.cos θ + 9 * (Real.cos θ ^ 2 - Real.sin θ ^ 2) +
          2 * (Real.cos θ ^ 3 - 3 * Real.cos θ * Real.sin θ ^ 2) := by
      simp only [pow_two, pow_three, Complex.add_re, Complex.sub_re, Complex.mul_re,
        Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.one_re, Complex.re_ofNat, Complex.im_ofNat]
      ring
    have him :
        (1 + 6 * ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) +
          9 * ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) ^ 2 +
          2 * ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) ^ 3).im =
        -6 * Real.sin θ - 18 * Real.cos θ * Real.sin θ -
          2 * (3 * Real.cos θ ^ 2 * Real.sin θ - Real.sin θ ^ 3) := by
      simp only [pow_two, pow_three, Complex.sub_re, Complex.mul_re, Complex.add_im,
        Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
    rw [hre, him]
    have hs2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    have hpoly :
        (1 + 6 * Real.cos θ + 9 * (Real.cos θ ^ 2 - Real.sin θ ^ 2) +
            2 * (Real.cos θ ^ 3 - 3 * Real.cos θ * Real.sin θ ^ 2)) *
          (1 + 6 * Real.cos θ + 9 * (Real.cos θ ^ 2 - Real.sin θ ^ 2) +
            2 * (Real.cos θ ^ 3 - 3 * Real.cos θ * Real.sin θ ^ 2)) +
        (-6 * Real.sin θ - 18 * Real.cos θ * Real.sin θ -
            2 * (3 * Real.cos θ ^ 2 * Real.sin θ - Real.sin θ ^ 3)) *
          (-6 * Real.sin θ - 18 * Real.cos θ * Real.sin θ -
            2 * (3 * Real.cos θ ^ 2 * Real.sin θ - Real.sin θ ^ 3)) =
        (1 + 6 * Real.cos θ + 9 * (Real.cos θ ^ 2 - Real.sin θ ^ 2) +
            2 * (Real.cos θ ^ 3 - 3 * Real.cos θ * Real.sin θ ^ 2)) ^ 2 +
          Real.sin θ ^ 2 * (-6 - 18 * Real.cos θ - 6 * Real.cos θ ^ 2 + 2 * Real.sin θ ^ 2) ^ 2 := by
      ring
    rw [hpoly, hs2]
    ring
  have hge4 : (4 : ℝ) ≤ ‖1 + 6 * invPhaseOfAngle θ + 9 * invPhaseOfAngle θ ^ 2 +
      2 * invPhaseOfAngle θ ^ 3‖ ^ 2 := by
    rw [hsq]
    have hc1 : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
    have hquad : 0 ≤ 4 * Real.cos θ ^ 2 + 17 * Real.cos θ + 19 := by
      nlinarith [sq_nonneg (2 * Real.cos θ + 17 / 4)]
    nlinarith
  have hnn : 0 ≤ ‖1 + 6 * invPhaseOfAngle θ + 9 * invPhaseOfAngle θ ^ 2 +
      2 * invPhaseOfAngle θ ^ 3‖ := norm_nonneg _
  nlinarith

theorem two_pow_le_stdBipartiteIndepMax_mul_three (m : ℕ) (θ : ℝ) :
    (2 : ℝ) ^ m ≤ stdBipartiteIndepMax (3 * m) (3 * m) θ := by
  have hle : ‖bipartiteIndepPoly (Finset.univ : Finset (Fin (3 * m)))
      (Finset.univ : Finset (Fin (3 * m))) (blockCrown3Graph m) (invPhaseOfAngle θ)‖ ≤
      stdBipartiteIndepMax (3 * m) (3 * m) θ := by
    unfold stdBipartiteIndepMax maxBipartiteIndepNorm
    exact Finset.le_sup'
      (fun D => ‖bipartiteIndepPoly Finset.univ Finset.univ D (invPhaseOfAngle θ)‖)
      (Finset.mem_powerset.mpr (Finset.filter_subset _ _))
  rw [bipartiteIndepPoly_blockCrown3Graph, norm_pow] at hle
  exact (pow_le_pow_left₀ (by norm_num) (norm_c6IndepPoly_ge_two θ) m).trans hle

private theorem bdCoefficient_four_eq_weight (k : ℕ) :
    bdCoefficient 4 k = (bd4IntervalWeight k : ℝ) * TwoLayerSuppression.bdCoeff4 := by
  have hvals :
      bdCoefficient 4 0 = -TwoLayerSuppression.bdCoeff4 ∧
      bdCoefficient 4 1 = 9 * TwoLayerSuppression.bdCoeff4 ∧
      bdCoefficient 4 2 = -(16 * TwoLayerSuppression.bdCoeff4) ∧
      bdCoefficient 4 3 = 8 * TwoLayerSuppression.bdCoeff4 ∧
      ∀ m, 4 ≤ m → bdCoefficient 4 m = 0 := by
    simpa [TwoLayerSuppression.bdCoeff4] using
      BenincasaDowkerFourDimensional.bdCoefficient_four_values
  obtain ⟨h0, h1, h2, h3, h4⟩ := hvals
  match k with
  | 0 => simp [bd4IntervalWeight, h0]
  | 1 => simp [bd4IntervalWeight, h1]
  | 2 => simp [bd4IntervalWeight, h2]
  | 3 => simp [bd4IntervalWeight, h3]
  | k + 4 =>
    have hk : 4 ≤ k + 4 := by omega
    simp [bd4IntervalWeight, h4 (k + 4) hk]

private theorem bdActionOfOrder_layeredOrder_4d {α : Type*} [Fintype α] [DecidableEq α]
    {A B C : Finset α} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (R S : α → α → Prop) [DecidableRel R] [DecidableRel S] {maxK : ℕ} (hK : 3 ≤ maxK) :
    bdActionOfOrder (ThreeLayer.layeredOrder A B C hAB hAC hBC R S) 4 maxK =
      TwoLayerSuppression.bdCoeff4 *
        ((Fintype.card α : ℝ)
          - (∑ v ∈ B,
              (((A.filter fun x => R x v).card : ℝ) + ((C.filter fun y => S v y).card : ℝ)))
          + ∑ e ∈ A ×ˢ C,
              (bd4IntervalWeight (B.filter fun v => R e.1 v ∧ S v e.2).card : ℝ)) := by
  classical
  let P := ThreeLayer.layeredOrder A B C hAB hAC hBC R S
  have hterm : ∀ x y : α,
      (if P.le x y ∧ x ≠ y then
        ∑ k ∈ Finset.range (maxK + 1),
          bdCoefficient 4 k *
            (@orderIntervalCount α (finCausalSet P) inferInstance inferInstance
              (fun u v => Classical.propDecidable (P.le u v)) x y k : ℝ)
      else 0) =
      (if (x, y) ∈ A ×ˢ B ∧ P.lt x y then -TwoLayerSuppression.bdCoeff4 else 0) +
      (if (x, y) ∈ B ×ˢ C ∧ P.lt x y then -TwoLayerSuppression.bdCoeff4 else 0) +
      (if (x, y) ∈ A ×ˢ C then
        (bd4IntervalWeight (commonIntermediaries P x y).card : ℝ) *
          TwoLayerSuppression.bdCoeff4
      else 0) := by
    intro x y
    have hlt_iff : (P.le x y ∧ x ≠ y) ↔ P.lt x y := (@lt_iff_le_and_ne _ P x y).symm
    by_cases hlt : P.lt x y
    · rw [ite_eq_left (hlt_iff.mpr hlt)]
      have hrel := (ThreeLayer.layeredOrder_lt hAB hAC hBC R S x y).mp hlt
      rcases hrel with ⟨hxA, hyB, _⟩ | ⟨hxB, hyC, _⟩ | ⟨hxA, hyC⟩
      · have h1 : (x, y) ∈ A ×ˢ B ∧ P.lt x y := ⟨Finset.mem_product.mpr ⟨hxA, hyB⟩, hlt⟩
        have h2 : ¬ ((x, y) ∈ B ×ˢ C ∧ P.lt x y) := fun h =>
          Finset.disjoint_left.mp hAB hxA (Finset.mem_product.mp h.1).1
        have h3 : (x, y) ∉ A ×ˢ C := fun h =>
          Finset.disjoint_left.mp hBC hyB (Finset.mem_product.mp h).2
        rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3, add_zero, add_zero]
        have hemp : commonIntermediaries P x y = ∅ :=
          commonIntermediaries_layeredOrder_bot_mid hAB hAC hBC R S x hyB
        rw [Finset.sum_eq_single 0]
        · unfold orderIntervalCount
          change bdCoefficient 4 0 *
            ((if (commonIntermediaries P x y).card = 0 then 1 else 0 : ℕ) : ℝ) = _
          rw [hemp, Finset.card_empty, ite_eq_left rfl, Nat.cast_one, mul_one,
            bdCoefficient_four_eq_weight 0]
          simp [bd4IntervalWeight]
        · intro k _ hk0
          unfold orderIntervalCount
          change bdCoefficient 4 k *
            ((if (commonIntermediaries P x y).card = k then 1 else 0 : ℕ) : ℝ) = 0
          rw [hemp, Finset.card_empty, ite_eq_right (Ne.symm hk0), Nat.cast_zero, mul_zero]
        · intro h0
          exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ maxK)) h0
      · have h1 : ¬ ((x, y) ∈ A ×ˢ B ∧ P.lt x y) := fun h =>
          Finset.disjoint_left.mp hAB (Finset.mem_product.mp h.1).1 hxB
        have h2 : (x, y) ∈ B ×ˢ C ∧ P.lt x y := ⟨Finset.mem_product.mpr ⟨hxB, hyC⟩, hlt⟩
        have h3 : (x, y) ∉ A ×ˢ C := fun h =>
          Finset.disjoint_left.mp hAB (Finset.mem_product.mp h).1 hxB
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3, zero_add, add_zero]
        have hemp : commonIntermediaries P x y = ∅ :=
          commonIntermediaries_layeredOrder_mid_top hAB hAC hBC R S hxB y
        rw [Finset.sum_eq_single 0]
        · unfold orderIntervalCount
          change bdCoefficient 4 0 *
            ((if (commonIntermediaries P x y).card = 0 then 1 else 0 : ℕ) : ℝ) = _
          rw [hemp, Finset.card_empty, ite_eq_left rfl, Nat.cast_one, mul_one,
            bdCoefficient_four_eq_weight 0]
          simp [bd4IntervalWeight]
        · intro k _ hk0
          unfold orderIntervalCount
          change bdCoefficient 4 k *
            ((if (commonIntermediaries P x y).card = k then 1 else 0 : ℕ) : ℝ) = 0
          rw [hemp, Finset.card_empty, ite_eq_right (Ne.symm hk0), Nat.cast_zero, mul_zero]
        · intro h0
          exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ maxK)) h0
      · have h1 : ¬ ((x, y) ∈ A ×ˢ B ∧ P.lt x y) := fun h =>
          Finset.disjoint_left.mp hBC (Finset.mem_product.mp h.1).2 hyC
        have h2 : ¬ ((x, y) ∈ B ×ˢ C ∧ P.lt x y) := fun h =>
          Finset.disjoint_left.mp hAB hxA (Finset.mem_product.mp h.1).1
        have h3 : (x, y) ∈ A ×ˢ C := Finset.mem_product.mpr ⟨hxA, hyC⟩
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, zero_add, zero_add]
        set m := (commonIntermediaries P x y).card
        by_cases hm : m ≤ maxK
        · rw [Finset.sum_eq_single m]
          · unfold orderIntervalCount
            change bdCoefficient 4 m * ((if m = m then 1 else 0 : ℕ) : ℝ) = _
            rw [ite_eq_left rfl, Nat.cast_one, mul_one, bdCoefficient_four_eq_weight m]
          · intro k _ hkm
            unfold orderIntervalCount
            change bdCoefficient 4 k * ((if m = k then 1 else 0 : ℕ) : ℝ) = 0
            rw [ite_eq_right (Ne.symm hkm), Nat.cast_zero, mul_zero]
          · intro hnot
            exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hnot
        · have hm4 : 4 ≤ m := by omega
          have hw0 : bd4IntervalWeight m = 0 := by
            match m, hm4 with
            | _ + 4, _ => rfl
          rw [hw0, Int.cast_zero, zero_mul]
          refine Finset.sum_eq_zero fun k hk => ?_
          have hkm : m ≠ k := by
            have := Finset.mem_range.mp hk
            omega
          unfold orderIntervalCount
          change bdCoefficient 4 k * ((if m = k then 1 else 0 : ℕ) : ℝ) = 0
          rw [ite_eq_right hkm, Nat.cast_zero, mul_zero]
    · have h1 : ¬ ((x, y) ∈ A ×ˢ B ∧ P.lt x y) := fun h => hlt h.2
      have h2 : ¬ ((x, y) ∈ B ×ˢ C ∧ P.lt x y) := fun h => hlt h.2
      have h3 : (x, y) ∉ A ×ˢ C := fun h =>
        hlt (ThreeLayer.layeredOrder_bottom_lt_top hAB hAC hBC R S
          (Finset.mem_product.mp h).1 (Finset.mem_product.mp h).2)
      rw [ite_eq_right (fun h => hlt (hlt_iff.mp h)), ite_eq_right h1, ite_eq_right h2,
        ite_eq_right h3, add_zero, add_zero]
  unfold bdActionOfOrder benincasaDowkerAction
  change bdElementCoefficient 4 * (Fintype.card α : ℝ) +
    (∑ x : α, ∑ y : α,
      if P.le x y ∧ x ≠ y then
        ∑ k ∈ Finset.range (maxK + 1),
          bdCoefficient 4 k *
            (@orderIntervalCount α (finCausalSet P) inferInstance inferInstance
              (fun u v => Classical.propDecidable (P.le u v)) x y k : ℝ)
      else 0) = _
  simp_rw [hterm]
  rw [← Fintype.sum_prod_type (f := fun p : α × α =>
      (if p ∈ A ×ˢ B ∧ P.lt p.1 p.2 then -TwoLayerSuppression.bdCoeff4 else 0) +
      (if p ∈ B ×ˢ C ∧ P.lt p.1 p.2 then -TwoLayerSuppression.bdCoeff4 else 0) +
      (if p ∈ A ×ˢ C then
        (bd4IntervalWeight (commonIntermediaries P p.1 p.2).card : ℝ) *
          TwoLayerSuppression.bdCoeff4
      else 0)),
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hsAB : (∑ p : α × α, if p ∈ A ×ˢ B ∧ P.lt p.1 p.2 then -TwoLayerSuppression.bdCoeff4 else 0) =
      -((∑ v ∈ B, ((A.filter fun x => R x v).card : ℝ)) * TwoLayerSuppression.bdCoeff4) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter fun p : α × α => p ∈ A ×ˢ B ∧ P.lt p.1 p.2).card =
        ∑ v ∈ B, (A.filter fun x => R x v).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hABm, hlt⟩ := (Finset.mem_filter.mp hp).2
        obtain ⟨hxA, hyB⟩ := Finset.mem_product.mp hABm
        have hR : R p.1 p.2 := (ThreeLayer.layeredOrder_lt_bottom_middle hAB hAC hBC R S hxA hyB).mp hlt
        exact Finset.mem_sigma.mpr ⟨hyB, Finset.mem_filter.mpr ⟨hxA, hR⟩⟩
      · intro p₁ _ p₂ _ heq
        exact Prod.ext (eq_of_heq (Sigma.mk.inj heq).2) (congrArg Sigma.fst heq)
      · rintro ⟨v, x⟩ hvx
        obtain ⟨hvB, hx⟩ := Finset.mem_sigma.mp hvx
        obtain ⟨hxA, hR⟩ := Finset.mem_filter.mp hx
        refine ⟨(x, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨hxA, hvB⟩,
          (ThreeLayer.layeredOrder_lt_bottom_middle hAB hAC hBC R S hxA hvB).mpr hR⟩, rfl⟩
    rw [hcard, Nat.cast_sum]
    ring
  have hsBC : (∑ p : α × α, if p ∈ B ×ˢ C ∧ P.lt p.1 p.2 then -TwoLayerSuppression.bdCoeff4 else 0) =
      -((∑ v ∈ B, ((C.filter fun y => S v y).card : ℝ)) * TwoLayerSuppression.bdCoeff4) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter fun p : α × α => p ∈ B ×ˢ C ∧ P.lt p.1 p.2).card =
        ∑ v ∈ B, (C.filter fun y => S v y).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hBCm, hlt⟩ := (Finset.mem_filter.mp hp).2
        obtain ⟨hxB, hyC⟩ := Finset.mem_product.mp hBCm
        have hS : S p.1 p.2 := (ThreeLayer.layeredOrder_lt_middle_top hAB hAC hBC R S hxB hyC).mp hlt
        exact Finset.mem_sigma.mpr ⟨hxB, Finset.mem_filter.mpr ⟨hyC, hS⟩⟩
      · intro p₁ _ p₂ _ heq
        exact Prod.ext (congrArg Sigma.fst heq) (eq_of_heq (Sigma.mk.inj heq).2)
      · rintro ⟨v, y⟩ hvy
        obtain ⟨hvB, hy⟩ := Finset.mem_sigma.mp hvy
        obtain ⟨hyC, hS⟩ := Finset.mem_filter.mp hy
        refine ⟨(v, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨hvB, hyC⟩,
          (ThreeLayer.layeredOrder_lt_middle_top hAB hAC hBC R S hvB hyC).mpr hS⟩, rfl⟩
    rw [hcard, Nat.cast_sum]
    ring
  have hsAC : (∑ p : α × α, if p ∈ A ×ˢ C then
        (bd4IntervalWeight (commonIntermediaries P p.1 p.2).card : ℝ) *
          TwoLayerSuppression.bdCoeff4
      else 0) =
      (∑ e ∈ A ×ˢ C, (bd4IntervalWeight (B.filter fun v => R e.1 v ∧ S v e.2).card : ℝ)) *
        TwoLayerSuppression.bdCoeff4 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨hxA, hyC⟩ := Finset.mem_product.mp he
    have hcomm : commonIntermediaries P e.1 e.2 = B.filter fun v => R e.1 v ∧ S v e.2 := by
      ext v
      simp only [Finset.mem_filter]
      exact mem_commonIntermediaries_layeredOrder_bot_top hAB hAC hBC R S hxA hyC v
    rw [hcomm]
  rw [hsAB, hsBC, hsAC, TwoLayerSuppression.bdElementCoefficient_four, Finset.sum_add_distrib]
  ring

private theorem exp_bd4IntervalWeight_eq_one_add (θ : ℝ) (m : ℕ) :
    Complex.exp (Complex.I * (θ : ℂ) * (bd4IntervalWeight m : ℂ)) =
      1 + ∑ k ∈ Finset.range 4, if m = k then bd4Delta θ k else 0 := by
  have hsum : ∑ k ∈ Finset.range 4, (if m = k then bd4Delta θ k else 0) =
      if m < 4 then bd4Delta θ m else 0 := by
    by_cases hm : m < 4
    · rw [ite_eq_left hm, Finset.sum_eq_single m]
      · simp
      · intro k _ hkm; simp [Ne.symm hkm]
      · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot
    · rw [ite_eq_right hm]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk4 : k < 4 := Finset.mem_range.mp hk
      rw [ite_eq_right (by omega)]
  rw [hsum]
  by_cases hm : m < 4
  · rw [ite_eq_left hm]
    unfold bd4Delta
    ring
  · rw [ite_eq_right hm, add_zero]
    have hw : bd4IntervalWeight m = 0 := by
      have hm4 : 4 ≤ m := Nat.le_of_not_lt hm
      match m, hm4 with
      | _ + 4, _ => rfl
    rw [hw, Int.cast_zero, mul_zero, Complex.exp_zero]

private theorem prod_one_add_eq_sum_powerset {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ∏ i ∈ s, (1 + f i) = ∑ t ∈ s.powerset, ∏ i ∈ t, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp ht2
      exact ha (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self a u))
    have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset ι)) := by
      intro t₁ ht₁ t₂ ht₂ heq
      have h1 : a ∉ t₁ := fun h => ha (Finset.mem_powerset.mp ht₁ h)
      have h2 : a ∉ t₂ := fun h => ha (Finset.mem_powerset.mp ht₂ h)
      ext x
      by_cases hx : x = a
      · subst hx; exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
      · have hm : x ∈ insert a t₁ ↔ x ∈ insert a t₂ := by rw [heq]
        simpa [Finset.mem_insert, hx] using hm
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union hdisj,
      Finset.sum_image hinj, add_mul, one_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    have hnot : a ∉ t := fun h => ha (Finset.mem_powerset.mp ht h)
    rw [Finset.prod_insert hnot]

open Classical in
private def bd4OmegaExpansion {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (A : Finset α) (C : Finset γ) (Ω : Finset (Finset α × Finset γ)) (b : ℕ) (θ : ℝ) : ℂ :=
  ∑ D ∈ (A ×ˢ C).powerset,
    ∑ r ∈ Finset.range (min b (3 * D.card) + 1),
      (b.choose r : ℂ) * bd4ExpansionCoeff A C D r θ *
        (∑ p ∈ Ω.filter (fun p => IsBipartiteIndepSet D p.1 p.2),
          invPhaseOfAngle θ ^ (p.1.card + p.2.card)) ^ (b - r)

open Classical in
private theorem sum_piFinset_bd4_eq_expansion
    {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (A : Finset α) (C : Finset γ) (Ω : Finset (Finset α × Finset γ))
    (hΩsub : Ω ⊆ A.powerset ×ˢ C.powerset)
    (hΩfull : ∀ p ∈ A.powerset ×ˢ C.powerset, p.1.Nonempty → p.2.Nonempty → p ∈ Ω)
    (b : ℕ) (θ : ℝ) :
    (∑ u ∈ Fintype.piFinset (fun _ : Fin b => Ω),
      (∏ j : Fin b, invPhaseOfAngle θ ^ ((u j).1.card + (u j).2.card)) *
        ∏ e ∈ A ×ˢ C, Complex.exp (Complex.I * (θ : ℂ) *
          (bd4IntervalWeight
            (Finset.univ.filter fun j : Fin b => e.1 ∈ (u j).1 ∧ e.2 ∈ (u j).2).card : ℂ))) =
    bd4OmegaExpansion A C Ω b θ := by
  classical
  unfold bd4OmegaExpansion
  let z := invPhaseOfAngle θ
  have hstep1 :
      (∑ u ∈ Fintype.piFinset (fun _ : Fin b => Ω),
        (∏ j : Fin b, z ^ ((u j).1.card + (u j).2.card)) *
          ∏ e ∈ A ×ˢ C, Complex.exp (Complex.I * (θ : ℂ) *
            (bd4IntervalWeight
              (Finset.univ.filter fun j : Fin b => e.1 ∈ (u j).1 ∧ e.2 ∈ (u j).2).card : ℂ))) =
      ∑ D ∈ (A ×ˢ C).powerset,
        ∑ u ∈ Fintype.piFinset (fun _ : Fin b => Ω),
          (∏ j : Fin b, z ^ ((u j).1.card + (u j).2.card)) *
            ∏ e ∈ D, ∑ k ∈ Finset.range 4,
              if (Finset.univ.filter fun j : Fin b => e.1 ∈ (u j).1 ∧ e.2 ∈ (u j).2).card = k
              then bd4Delta θ k else 0 := by
    have hinner : ∀ u : Fin b → Finset α × Finset γ,
        (∏ j : Fin b, z ^ ((u j).1.card + (u j).2.card)) *
          ∏ e ∈ A ×ˢ C, Complex.exp (Complex.I * (θ : ℂ) *
            (bd4IntervalWeight
              (Finset.univ.filter fun j : Fin b => e.1 ∈ (u j).1 ∧ e.2 ∈ (u j).2).card : ℂ)) =
        ∑ D ∈ (A ×ˢ C).powerset,
          (∏ j : Fin b, z ^ ((u j).1.card + (u j).2.card)) *
            ∏ e ∈ D, ∑ k ∈ Finset.range 4,
              if (Finset.univ.filter fun j : Fin b => e.1 ∈ (u j).1 ∧ e.2 ∈ (u j).2).card = k
              then bd4Delta θ k else 0 := by
      intro u
      simp_rw [exp_bd4IntervalWeight_eq_one_add, prod_one_add_eq_sum_powerset, Finset.mul_sum]
    simp_rw [hinner]
    exact Finset.sum_comm
  rw [hstep1]
  refine Finset.sum_congr rfl fun D _ => ?_
  have hnonInd_eq :
      Ω.filter (fun p => ¬ IsBipartiteIndepSet D p.1 p.2) =
        (A.powerset ×ˢ C.powerset).filter (fun p => ¬ IsBipartiteIndepSet D p.1 p.2) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · exact fun ⟨h1, h2⟩ => ⟨hΩsub h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨hΩfull p h1 ?_ ?_, h2⟩
      · by_contra hne
        have hpe : p.1 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        exact h2 fun x hx => (Finset.notMem_empty x (hpe ▸ hx)).elim
      · by_contra hne
        have hpe : p.2 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        exact h2 fun _ _ y hy => (Finset.notMem_empty y (hpe ▸ hy)).elim
  have hstep2 :
      (∑ u ∈ Fintype.piFinset (fun _ : Fin b => Ω),
        (∏ j : Fin b, z ^ ((u j).1.card + (u j).2.card)) *
          ∏ e ∈ D, ∑ k ∈ Finset.range 4,
            if (Finset.univ.filter fun j : Fin b => e.1 ∈ (u j).1 ∧ e.2 ∈ (u j).2).card = k
            then bd4Delta θ k else 0) =
      ∑ κ ∈ Fintype.piFinset (fun _ : D => Finset.range 4),
        (∏ e : D, bd4Delta θ (κ e)) *
          ∑ u ∈ (Fintype.piFinset (fun _ : Fin b => Ω)).filter
              (fun u => ∀ e : D,
                (Finset.univ.filter fun j : Fin b => e.val.1 ∈ (u j).1 ∧ e.val.2 ∈ (u j).2).card = κ e),
            ∏ j : Fin b, z ^ ((u j).1.card + (u j).2.card) := by
    have hprod_expand : ∀ u : Fin b → Finset α × Finset γ,
        (∏ j : Fin b, z ^ ((u j).1.card + (u j).2.card)) *
          (∏ e ∈ D, ∑ k ∈ Finset.range 4,
            if (Finset.univ.filter fun j : Fin b => e.1 ∈ (u j).1 ∧ e.2 ∈ (u j).2).card = k
            then bd4Delta θ k else 0) =
        ∑ κ ∈ Fintype.piFinset (fun _ : D => Finset.range 4),
          (∏ e : D, bd4Delta θ (κ e)) *
            (if ∀ e : D,
              (Finset.univ.filter fun j : Fin b => e.val.1 ∈ (u j).1 ∧ e.val.2 ∈ (u j).2).card = κ e
            then ∏ j : Fin b, z ^ ((u j).1.card + (u j).2.card) else 0) := by
      intro u
      have hattach : (∏ e ∈ D, ∑ k ∈ Finset.range 4,
            if (Finset.univ.filter fun j : Fin b => e.1 ∈ (u j).1 ∧ e.2 ∈ (u j).2).card = k
            then bd4Delta θ k else 0) =
          ∏ e : D, ∑ k ∈ Finset.range 4,
            if (Finset.univ.filter fun j : Fin b => e.val.1 ∈ (u j).1 ∧ e.val.2 ∈ (u j).2).card = k
            then bd4Delta θ k else 0 := by
        rw [← Finset.prod_coe_sort D]
      rw [hattach,
        Finset.prod_univ_sum (f := fun (e : D) k =>
          if (Finset.univ.filter fun j : Fin b => e.val.1 ∈ (u j).1 ∧ e.val.2 ∈ (u j).2).card = k
          then bd4Delta θ k else 0),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun κ _ => ?_
      by_cases hmatch : ∀ e : D,
          (Finset.univ.filter fun j : Fin b => e.val.1 ∈ (u j).1 ∧ e.val.2 ∈ (u j).2).card = κ e
      · rw [ite_eq_left hmatch]
        have hpeq : (∏ e : D,
            if (Finset.univ.filter fun j : Fin b => e.val.1 ∈ (u j).1 ∧ e.val.2 ∈ (u j).2).card = κ e
            then bd4Delta θ (κ e) else 0) = ∏ e : D, bd4Delta θ (κ e) :=
          Finset.prod_congr rfl fun e _ => ite_eq_left (hmatch e)
        rw [hpeq, mul_comm]
      · rw [ite_eq_right hmatch, mul_zero]
        push Not at hmatch
        obtain ⟨e₀, he₀⟩ := hmatch
        have hp0 : (∏ e : D,
            if (Finset.univ.filter fun j : Fin b => e.val.1 ∈ (u j).1 ∧ e.val.2 ∈ (u j).2).card = κ e
            then bd4Delta θ (κ e) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ e₀) (ite_eq_right he₀)
        rw [hp0, mul_zero]
    simp_rw [hprod_expand]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [← Finset.mul_sum, Finset.sum_filter]
  rw [hstep2]
  have hfiber_κ : ∀ κ ∈ Fintype.piFinset (fun _ : D => Finset.range 4),
      (∑ u ∈ (Fintype.piFinset (fun _ : Fin b => Ω)).filter
          (fun u => ∀ e : D,
            (Finset.univ.filter fun j : Fin b => e.val.1 ∈ (u j).1 ∧ e.val.2 ∈ (u j).2).card = κ e),
        ∏ j : Fin b, z ^ ((u j).1.card + (u j).2.card)) =
      ∑ r ∈ Finset.range (min b (3 * D.card) + 1),
        (b.choose r : ℂ) *
          activeTupleWeight A C D r (fun e => if h : e ∈ D then κ ⟨e, h⟩ else 0) z *
          (∑ p ∈ Ω.filter (fun p => IsBipartiteIndepSet D p.1 p.2),
            z ^ (p.1.card + p.2.card)) ^ (b - r) := by
    intro κ hκ
    have hκ3 : ∀ e : D, κ e ≤ 3 := fun e => by
      have hlt : κ e < 4 := Finset.mem_range.mp (Fintype.mem_piFinset.mp hκ e)
      omega
    let Uκ := (Fintype.piFinset (fun _ : Fin b => Ω)).filter
      fun u => ∀ e : D,
        (Finset.univ.filter fun j : Fin b => e.val.1 ∈ (u j).1 ∧ e.val.2 ∈ (u j).2).card = κ e
    let act : (Fin b → Finset α × Finset γ) → Finset (Fin b) :=
      fun u => Finset.univ.filter fun j : Fin b => ¬ IsBipartiteIndepSet D (u j).1 (u j).2
    have hact_le : ∀ u ∈ Uκ, (act u).card ≤ min b (3 * D.card) := by
      intro u hu
      have huκ := (Finset.mem_filter.mp hu).2
      refine le_min ?_ ?_
      · simpa [Fintype.card_fin] using Finset.card_le_univ (act u)
      · have h1 : (act u).card ≤
            ∑ j ∈ act u, (D.filter fun e => e.1 ∈ (u j).1 ∧ e.2 ∈ (u j).2).card := by
          calc
            (act u).card = ∑ _j ∈ act u, 1 := by simp
            _ ≤ ∑ j ∈ act u, (D.filter fun e => e.1 ∈ (u j).1 ∧ e.2 ∈ (u j).2).card := by
                refine Finset.sum_le_sum fun j hj => ?_
                have hni : ¬ IsBipartiteIndepSet D (u j).1 (u j).2 := (Finset.mem_filter.mp hj).2
                unfold IsBipartiteIndepSet at hni
                push Not at hni
                obtain ⟨x, hx, y, hy, hxy⟩ := hni
                exact Finset.card_pos.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨hxy, hx, hy⟩⟩
        have h2 : (∑ j ∈ act u, (D.filter fun e => e.1 ∈ (u j).1 ∧ e.2 ∈ (u j).2).card) =
            ∑ e ∈ D, (Finset.univ.filter fun j : Fin b => e.1 ∈ (u j).1 ∧ e.2 ∈ (u j).2).card := by
          simp_rw [Finset.card_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e he => ?_
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnot => ?_
          have hind : IsBipartiteIndepSet D (u j).1 (u j).2 := by
            by_contra hni
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hni⟩)
          rw [ite_eq_right]
          rintro ⟨h1', h2'⟩
          exact hind e.1 h1' e.2 h2' he
        have h3 : (∑ e ∈ D, (Finset.univ.filter fun j : Fin b => e.1 ∈ (u j).1 ∧ e.2 ∈ (u j).2).card) ≤
            3 * D.card := by
          rw [← Finset.sum_coe_sort D]
          calc
            ∑ e : D, (Finset.univ.filter fun j : Fin b => e.val.1 ∈ (u j).1 ∧ e.val.2 ∈ (u j).2).card
              = ∑ e : D, κ e := Finset.sum_congr rfl fun e _ => huκ e
            _ ≤ ∑ _e : D, 3 := Finset.sum_le_sum fun e _ => hκ3 e
            _ = 3 * D.card := by simp [mul_comm]
        omega
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (min b (3 * D.card) + 1))
      (g := fun u => (act u).card) (fun u hu => Finset.mem_range.mpr (Nat.lt_succ_of_le (hact_le u hu)))]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr_le : r ≤ b := by
      have := Finset.mem_range.mp hr
      omega
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.powersetCard r) (g := act)
      (fun u hu => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hu).2⟩)]
    have hS_const : ∀ S ∈ (Finset.univ : Finset (Fin b)).powersetCard r,
        (∑ u ∈ (Uκ.filter fun u => (act u).card = r).filter (fun u => act u = S),
          ∏ j : Fin b, z ^ ((u j).1.card + (u j).2.card)) =
        activeTupleWeight A C D r (fun e => if h : e ∈ D then κ ⟨e, h⟩ else 0) z *
          (∑ p ∈ Ω.filter (fun p => IsBipartiteIndepSet D p.1 p.2),
            z ^ (p.1.card + p.2.card)) ^ (b - r) := by
      intro S hS
      have hScard : S.card = r := (Finset.mem_powersetCard.mp hS).2
      let eS : Fin r ≃ S := (S.equivFinOfCardEq hScard).symm
      let nonInd := (A.powerset ×ˢ C.powerset).filter fun p => ¬ IsBipartiteIndepSet D p.1 p.2
      let indΩ := Ω.filter fun p => IsBipartiteIndepSet D p.1 p.2
      let ActTup := (Fintype.piFinset fun _ : Fin r => nonInd).filter
        fun v => ∀ e ∈ D, (Finset.univ.filter fun i : Fin r => e.1 ∈ (v i).1 ∧ e.2 ∈ (v i).2).card =
          (if h : e ∈ D then κ ⟨e, h⟩ else 0)
      let IndTup := Fintype.piFinset fun _ : {j : Fin b // j ∉ S} => indΩ
      have hbijS :
          (∑ u ∈ (Uκ.filter fun u => (act u).card = r).filter (fun u => act u = S),
            ∏ j : Fin b, z ^ ((u j).1.card + (u j).2.card)) =
          ∑ q ∈ ActTup ×ˢ IndTup,
            (∏ i : Fin r, z ^ ((q.1 i).1.card + (q.1 i).2.card)) *
            (∏ j : {j : Fin b // j ∉ S}, z ^ ((q.2 j).1.card + (q.2 j).2.card)) := by
        refine Finset.sum_bij
          (fun u _ => (fun i : Fin r => u (eS i).val, fun j : {j : Fin b // j ∉ S} => u j.val))
          ?_ ?_ ?_ ?_
        · intro u hu
          have h1 := Finset.mem_filter.mp hu
          have hactS : act u = S := h1.2
          have h2 := Finset.mem_filter.mp h1.1
          have h3 := Finset.mem_filter.mp h2.1
          have huΩ : ∀ j : Fin b, u j ∈ Ω := Fintype.mem_piFinset.mp h3.1
          have huκ := h3.2
          refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩,
            Fintype.mem_piFinset.mpr fun j => ?_⟩
          · have hmem : (eS i).val ∈ act u := hactS.symm ▸ (eS i).property
            dsimp only [nonInd]
            rw [← hnonInd_eq]
            exact Finset.mem_filter.mpr ⟨huΩ _, (Finset.mem_filter.mp hmem).2⟩
          · intro e he
            rw [dite_eq_left he, ← huκ ⟨e, he⟩]
            refine Finset.card_bij (fun i _ => (eS i).val) ?_ ?_ ?_
            · intro i hi
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
            · intro i₁ _ i₂ _ heq
              exact eS.injective (Subtype.ext heq)
            · intro j hj
              obtain ⟨h1', h2'⟩ := (Finset.mem_filter.mp hj).2
              have hjS : j ∈ S := by
                rw [← hactS]
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hind => hind e.1 h1' e.2 h2' he⟩
              refine ⟨eS.symm ⟨j, hjS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · simpa [eS.apply_symm_apply] using ⟨h1', h2'⟩
              · simp [eS.apply_symm_apply]
          · have hnot : j.val ∉ act u := hactS.symm ▸ j.property
            have hind : IsBipartiteIndepSet D (u j.val).1 (u j.val).2 := by
              by_contra hni
              exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hni⟩)
            exact Finset.mem_filter.mpr ⟨huΩ j.val, hind⟩
        · intro u₁ _ u₂ _ heq
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          funext j
          by_cases hjS : j ∈ S
          · have := congrFun h1 (eS.symm ⟨j, hjS⟩)
            simpa [eS.apply_symm_apply] using this
          · exact congrFun h2 ⟨j, hjS⟩
        · rintro ⟨v, w⟩ hvw
          obtain ⟨hv, hw⟩ := Finset.mem_product.mp hvw
          have hv1 := Finset.mem_filter.mp hv
          have hv_mem : ∀ i : Fin r, v i ∈ nonInd := Fintype.mem_piFinset.mp hv1.1
          have hv_cov := hv1.2
          have hw_mem : ∀ j : {j : Fin b // j ∉ S}, w j ∈ indΩ := Fintype.mem_piFinset.mp hw
          let u : Fin b → Finset α × Finset γ :=
            fun j => if h : j ∈ S then v (eS.symm ⟨j, h⟩) else w ⟨j, h⟩
          have hu_act : act u = S := by
            ext j
            simp only [act, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hj : j ∈ S
            · simp only [u, dite_eq_left hj, hj, iff_true]
              exact (Finset.mem_filter.mp (hv_mem _)).2
            · simp only [u, dite_eq_right hj, hj, iff_false, not_not]
              exact (Finset.mem_filter.mp (hw_mem ⟨j, hj⟩)).2
          refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Fintype.mem_piFinset.mpr fun j => ?_, fun e => ?_⟩,
            by rw [hu_act, hScard]⟩, hu_act⟩, ?_⟩
          · by_cases hj : j ∈ S
            · simp only [u, dite_eq_left hj]
              have hm := hv_mem (eS.symm ⟨j, hj⟩)
              dsimp only [nonInd] at hm
              rw [← hnonInd_eq] at hm
              exact (Finset.mem_filter.mp hm).1
            · simp only [u, dite_eq_right hj]
              exact (Finset.mem_filter.mp (hw_mem ⟨j, hj⟩)).1
          · have hcov := hv_cov e.val e.property
            rw [dite_eq_left e.property] at hcov
            rw [← hcov]
            symm
            refine Finset.card_bij (fun i _ => (eS i).val) ?_ ?_ ?_
            · intro i hi
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              simp only [u, dite_eq_left (eS i).property, Subtype.coe_eta, eS.symm_apply_apply]
              exact (Finset.mem_filter.mp hi).2
            · intro i₁ _ i₂ _ heq
              exact eS.injective (Subtype.ext heq)
            · intro j hj
              obtain ⟨h1', h2'⟩ := (Finset.mem_filter.mp hj).2
              have hjS : j ∈ S := by
                rw [← hu_act]
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  fun hind => hind e.val.1 h1' e.val.2 h2' e.property⟩
              refine ⟨eS.symm ⟨j, hjS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · simp only [u, dite_eq_left hjS] at h1' h2'
                exact ⟨h1', h2'⟩
              · simp [eS.apply_symm_apply]
          · refine Prod.ext ?_ ?_
            · funext i
              simp only [u, dite_eq_left (eS i).property, Subtype.coe_eta, eS.symm_apply_apply]
            · funext j
              simp only [u, dite_eq_right j.property]
        · intro u _
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin b => j ∈ S)]
          have h1 : (∏ j ∈ Finset.univ.filter (fun j : Fin b => j ∈ S),
              z ^ ((u j).1.card + (u j).2.card)) =
              ∏ i : Fin r, z ^ ((u (eS i).val).1.card + (u (eS i).val).2.card) := by
            symm
            refine Finset.prod_bij (fun i _ => (eS i).val) ?_ ?_ ?_ (fun _ _ => rfl)
            · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eS i).property⟩
            · intro i₁ _ i₂ _ heq; exact eS.injective (Subtype.ext heq)
            · intro j hj
              exact ⟨eS.symm ⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _,
                by simp [eS.apply_symm_apply]⟩
          have h2 : (∏ j ∈ Finset.univ.filter (fun j : Fin b => j ∉ S),
              z ^ ((u j).1.card + (u j).2.card)) =
              ∏ j : {j : Fin b // j ∉ S}, z ^ ((u j.val).1.card + (u j.val).2.card) := by
            symm
            refine Finset.prod_bij (fun j _ => j.val) ?_ ?_ ?_ (fun _ _ => rfl)
            · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.property⟩
            · intro j₁ _ j₂ _ heq; exact Subtype.ext heq
            · intro j hj; exact ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩
          rw [h1, h2]
      rw [hbijS, Finset.sum_product]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      have hind_sum : (∑ w ∈ IndTup,
          ∏ j : {j : Fin b // j ∉ S}, z ^ ((w j).1.card + (w j).2.card)) =
          (∑ p ∈ indΩ, z ^ (p.1.card + p.2.card)) ^ (b - r) := by
        dsimp only [IndTup]
        rw [← Finset.prod_univ_sum (t := fun _ : {j : Fin b // j ∉ S} => indΩ)
            (f := fun (_ : {j : Fin b // j ∉ S}) (p : Finset α × Finset γ) => z ^ (p.1.card + p.2.card)),
          Finset.prod_const, Finset.card_univ]
        congr 1
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hScard]
      rw [hind_sum]
      rfl
    rw [Finset.sum_congr rfl hS_const, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun κ hκ => by rw [hfiber_κ κ hκ]]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold bd4ExpansionCoeff
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun κ _ => ?_
  ring

open Classical in
private theorem sum_layered_via_equiv {α β' γ' : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq β'] [DecidableEq γ']
    {A B C : Finset α} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (A' : Finset β') (C' : Finset γ') (b : ℕ)
    (eA : A' ≃ A) (eB : Fin b ≃ B) (eC : C' ≃ C)
    (Ω : Finset (Finset β' × Finset γ'))
    (hΩsub : Ω ⊆ A'.powerset ×ˢ C'.powerset)
    (hΩfull : ∀ p ∈ A'.powerset ×ˢ C'.powerset, p.1.Nonempty → p.2.Nonempty → p ∈ Ω)
    (target : Finset (PartialOrder α))
    (htarget : ∀ u ∈ Fintype.piFinset (fun _ : Fin b => Ω),
      ThreeLayer.layeredOrder A B C hAB hAC hBC
        (fun x v => ∃ hx : x ∈ A, ∃ hv : v ∈ B, (eA.symm ⟨x, hx⟩).val ∈ (u (eB.symm ⟨v, hv⟩)).1)
        (fun v y => ∃ hv : v ∈ B, ∃ hy : y ∈ C, (eC.symm ⟨y, hy⟩).val ∈ (u (eB.symm ⟨v, hv⟩)).2) ∈ target)
    (htarget_surj : ∀ P ∈ target, ∃ u ∈ Fintype.piFinset (fun _ : Fin b => Ω),
      ThreeLayer.layeredOrder A B C hAB hAC hBC
        (fun x v => ∃ hx : x ∈ A, ∃ hv : v ∈ B, (eA.symm ⟨x, hx⟩).val ∈ (u (eB.symm ⟨v, hv⟩)).1)
        (fun v y => ∃ hv : v ∈ B, ∃ hy : y ∈ C, (eC.symm ⟨y, hy⟩).val ∈ (u (eB.symm ⟨v, hv⟩)).2) = P)
    {maxK : ℕ} (hK : 3 ≤ maxK) (β : ℝ) :
    (∑ P ∈ target, Complex.exp (Complex.I * (β : ℂ) * (bdActionOfOrder P 4 maxK : ℂ))) =
      Complex.exp (Complex.I * (bd4CouplingAngle β : ℂ) * (Fintype.card α : ℂ)) *
        bd4OmegaExpansion A' C' Ω b (bd4CouplingAngle β) := by
  classical
  rw [← sum_piFinset_bd4_eq_expansion A' C' Ω hΩsub hΩfull b (bd4CouplingAngle β), Finset.mul_sum]
  symm
  refine Finset.sum_bij
    (fun u _ => ThreeLayer.layeredOrder A B C hAB hAC hBC
      (fun x v => ∃ hx : x ∈ A, ∃ hv : v ∈ B, (eA.symm ⟨x, hx⟩).val ∈ (u (eB.symm ⟨v, hv⟩)).1)
      (fun v y => ∃ hv : v ∈ B, ∃ hy : y ∈ C, (eC.symm ⟨y, hy⟩).val ∈ (u (eB.symm ⟨v, hv⟩)).2))
    htarget ?_ (fun P hP => let ⟨u, hu, heq⟩ := htarget_surj P hP; ⟨u, hu, heq⟩) ?_
  · intro u₁ hu₁ u₂ hu₂ heq
    have h1 := (ThreeLayer.layeredOrder_eq_iff hAB hAC hBC _ _ _ _).mp heq
    funext j
    have hm1 := Finset.mem_product.mp (hΩsub (Fintype.mem_piFinset.mp hu₁ j))
    have hm2 := Finset.mem_product.mp (hΩsub (Fintype.mem_piFinset.mp hu₂ j))
    refine Prod.ext ?_ ?_
    · ext a'
      constructor
      · intro ha'
        have haA' : a' ∈ A' := Finset.mem_powerset.mp hm1.1 ha'
        have hiff := h1.1 (eA ⟨a', haA'⟩).val (eA ⟨a', haA'⟩).property (eB j).val (eB j).property
        have hL : ∃ hx : (eA ⟨a', haA'⟩).val ∈ A, ∃ hv : (eB j).val ∈ B,
            (eA.symm ⟨(eA ⟨a', haA'⟩).val, hx⟩).val ∈ (u₁ (eB.symm ⟨(eB j).val, hv⟩)).1 :=
          ⟨(eA ⟨a', haA'⟩).property, (eB j).property,
            by simpa [eA.symm_apply_apply, eB.symm_apply_apply] using ha'⟩
        obtain ⟨_, _, hR⟩ := hiff.mp hL
        simpa [eA.symm_apply_apply, eB.symm_apply_apply] using hR
      · intro ha'
        have haA' : a' ∈ A' := Finset.mem_powerset.mp hm2.1 ha'
        have hiff := h1.1 (eA ⟨a', haA'⟩).val (eA ⟨a', haA'⟩).property (eB j).val (eB j).property
        have hR : ∃ hx : (eA ⟨a', haA'⟩).val ∈ A, ∃ hv : (eB j).val ∈ B,
            (eA.symm ⟨(eA ⟨a', haA'⟩).val, hx⟩).val ∈ (u₂ (eB.symm ⟨(eB j).val, hv⟩)).1 :=
          ⟨(eA ⟨a', haA'⟩).property, (eB j).property,
            by simpa [eA.symm_apply_apply, eB.symm_apply_apply] using ha'⟩
        obtain ⟨_, _, hL⟩ := hiff.mpr hR
        simpa [eA.symm_apply_apply, eB.symm_apply_apply] using hL
    · ext c'
      constructor
      · intro hc'
        have hcC' : c' ∈ C' := Finset.mem_powerset.mp hm1.2 hc'
        have hiff := h1.2 (eB j).val (eB j).property (eC ⟨c', hcC'⟩).val (eC ⟨c', hcC'⟩).property
        have hL : ∃ hv : (eB j).val ∈ B, ∃ hy : (eC ⟨c', hcC'⟩).val ∈ C,
            (eC.symm ⟨(eC ⟨c', hcC'⟩).val, hy⟩).val ∈ (u₁ (eB.symm ⟨(eB j).val, hv⟩)).2 :=
          ⟨(eB j).property, (eC ⟨c', hcC'⟩).property,
            by simpa [eC.symm_apply_apply, eB.symm_apply_apply] using hc'⟩
        obtain ⟨_, _, hR⟩ := hiff.mp hL
        simpa [eC.symm_apply_apply, eB.symm_apply_apply] using hR
      · intro hc'
        have hcC' : c' ∈ C' := Finset.mem_powerset.mp hm2.2 hc'
        have hiff := h1.2 (eB j).val (eB j).property (eC ⟨c', hcC'⟩).val (eC ⟨c', hcC'⟩).property
        have hR : ∃ hv : (eB j).val ∈ B, ∃ hy : (eC ⟨c', hcC'⟩).val ∈ C,
            (eC.symm ⟨(eC ⟨c', hcC'⟩).val, hy⟩).val ∈ (u₂ (eB.symm ⟨(eB j).val, hv⟩)).2 :=
          ⟨(eB j).property, (eC ⟨c', hcC'⟩).property,
            by simpa [eC.symm_apply_apply, eB.symm_apply_apply] using hc'⟩
        obtain ⟨_, _, hL⟩ := hiff.mpr hR
        simpa [eC.symm_apply_apply, eB.symm_apply_apply] using hL
  · intro u hu
    have huΩ : ∀ j : Fin b, u j ∈ A'.powerset ×ˢ C'.powerset :=
      fun j => hΩsub (Fintype.mem_piFinset.mp hu j)
    rw [bdActionOfOrder_layeredOrder_4d hAB hAC hBC _ _ hK]
    let θ := bd4CouplingAngle β
    have hcard_deg :
        (∑ v ∈ B,
          (((A.filter fun x => ∃ hx : x ∈ A, ∃ hv : v ∈ B,
              (eA.symm ⟨x, hx⟩).val ∈ (u (eB.symm ⟨v, hv⟩)).1).card : ℝ) +
            ((C.filter fun y => ∃ hv : v ∈ B, ∃ hy : y ∈ C,
              (eC.symm ⟨y, hy⟩).val ∈ (u (eB.symm ⟨v, hv⟩)).2).card : ℝ))) =
        ∑ j : Fin b, (((u j).1.card + (u j).2.card : ℕ) : ℝ) := by
      symm
      refine Finset.sum_bij (fun j _ => (eB j).val) (fun j _ => (eB j).property)
        (fun j₁ _ j₂ _ h => eB.injective (Subtype.ext h))
        (fun v hv => ⟨eB.symm ⟨v, hv⟩, Finset.mem_univ _, by simp [eB.apply_symm_apply]⟩)
        (fun j _ => ?_)
      have h1 : (A.filter fun x => ∃ hx : x ∈ A, ∃ hv : (eB j).val ∈ B,
          (eA.symm ⟨x, hx⟩).val ∈ (u (eB.symm ⟨(eB j).val, hv⟩)).1).card =
          (u j).1.card := by
        symm
        refine Finset.card_bij
          (fun a' ha' => (eA ⟨a', Finset.mem_powerset.mp (Finset.mem_product.mp (huΩ j)).1 ha'⟩).val)
          ?_ ?_ ?_
        · intro a' ha'
          have haA' := Finset.mem_powerset.mp (Finset.mem_product.mp (huΩ j)).1 ha'
          refine Finset.mem_filter.mpr ⟨(eA ⟨a', haA'⟩).property, (eA ⟨a', haA'⟩).property, (eB j).property, ?_⟩
          simpa [eA.symm_apply_apply, eB.symm_apply_apply] using ha'
        · intro a₁ ha₁ a₂ ha₂ heq
          have hsub := eA.injective (Subtype.ext heq)
          exact congrArg Subtype.val hsub
        · intro x hx
          obtain ⟨hxA, _, _, hmem⟩ := Finset.mem_filter.mp hx
          have hmem' : (eA.symm ⟨x, hxA⟩).val ∈ (u j).1 := by
            simpa [eB.symm_apply_apply] using hmem
          refine ⟨(eA.symm ⟨x, hxA⟩).val, hmem', ?_⟩
          simp [eA.apply_symm_apply]
      have h2 : (C.filter fun y => ∃ hv : (eB j).val ∈ B, ∃ hy : y ∈ C,
          (eC.symm ⟨y, hy⟩).val ∈ (u (eB.symm ⟨(eB j).val, hv⟩)).2).card =
          (u j).2.card := by
        symm
        refine Finset.card_bij
          (fun c' hc' => (eC ⟨c', Finset.mem_powerset.mp (Finset.mem_product.mp (huΩ j)).2 hc'⟩).val)
          ?_ ?_ ?_
        · intro c' hc'
          have hcC' := Finset.mem_powerset.mp (Finset.mem_product.mp (huΩ j)).2 hc'
          refine Finset.mem_filter.mpr ⟨(eC ⟨c', hcC'⟩).property, (eB j).property, (eC ⟨c', hcC'⟩).property, ?_⟩
          simpa [eC.symm_apply_apply, eB.symm_apply_apply] using hc'
        · intro c₁ hc₁ c₂ hc₂ heq
          have hsub := eC.injective (Subtype.ext heq)
          exact congrArg Subtype.val hsub
        · intro y hy
          obtain ⟨hyC, _, _, hmem⟩ := Finset.mem_filter.mp hy
          have hmem' : (eC.symm ⟨y, hyC⟩).val ∈ (u j).2 := by
            simpa [eB.symm_apply_apply] using hmem
          refine ⟨(eC.symm ⟨y, hyC⟩).val, hmem', ?_⟩
          simp [eC.apply_symm_apply]
      rw [h1, h2, Nat.cast_add]
    have hcard_int :
        (∑ e ∈ A ×ˢ C,
          (bd4IntervalWeight
            (B.filter fun v =>
              (∃ hx : e.1 ∈ A, ∃ hv : v ∈ B, (eA.symm ⟨e.1, hx⟩).val ∈ (u (eB.symm ⟨v, hv⟩)).1) ∧
              (∃ hv : v ∈ B, ∃ hy : e.2 ∈ C, (eC.symm ⟨e.2, hy⟩).val ∈ (u (eB.symm ⟨v, hv⟩)).2)).card : ℝ)) =
        ∑ e ∈ A' ×ˢ C',
          (bd4IntervalWeight
            (Finset.univ.filter fun j : Fin b => e.1 ∈ (u j).1 ∧ e.2 ∈ (u j).2).card : ℝ) := by
      symm
      refine Finset.sum_bij
        (fun e he => ((eA ⟨e.1, (Finset.mem_product.mp he).1⟩).val,
                      (eC ⟨e.2, (Finset.mem_product.mp he).2⟩).val))
        (fun e he => Finset.mem_product.mpr ⟨(eA _).property, (eC _).property⟩)
        (fun e₁ he₁ e₂ he₂ heq => Prod.ext
          (congrArg Subtype.val (eA.injective (Subtype.ext (congrArg Prod.fst heq))))
          (congrArg Subtype.val (eC.injective (Subtype.ext (congrArg Prod.snd heq)))))
        (fun e he =>
          ⟨((eA.symm ⟨e.1, (Finset.mem_product.mp he).1⟩).val,
            (eC.symm ⟨e.2, (Finset.mem_product.mp he).2⟩).val),
           Finset.mem_product.mpr ⟨(eA.symm _).property, (eC.symm _).property⟩,
           Prod.ext (by simp [eA.apply_symm_apply]) (by simp [eC.apply_symm_apply])⟩)
        (fun e he => ?_)
      congr 2
      refine Finset.card_bij (fun j _ => (eB j).val) ?_
        (fun j₁ _ j₂ _ h => eB.injective (Subtype.ext h)) ?_
      · intro j hj
        obtain ⟨h1', h2'⟩ := (Finset.mem_filter.mp hj).2
        refine Finset.mem_filter.mpr ⟨(eB j).property,
          ⟨(eA _).property, (eB j).property, by simpa [eA.symm_apply_apply, eB.symm_apply_apply] using h1'⟩,
          ⟨(eB j).property, (eC _).property, by simpa [eC.symm_apply_apply, eB.symm_apply_apply] using h2'⟩⟩
      · intro v hv
        obtain ⟨hvB, ⟨_, _, h1'⟩, ⟨_, _, h2'⟩⟩ := Finset.mem_filter.mp hv
        refine ⟨eB.symm ⟨v, hvB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
          by simp [eB.apply_symm_apply]⟩
        · simpa [eA.symm_apply_apply] using h1'
        · simpa [eC.symm_apply_apply] using h2'
    rw [hcard_deg, hcard_int]
    have hpow_prod :
        (∏ j : Fin b, invPhaseOfAngle θ ^ ((u j).1.card + (u j).2.card)) =
        Complex.exp (-(Complex.I * (θ : ℂ) *
          (∑ j : Fin b, (((u j).1.card + (u j).2.card : ℕ) : ℂ)))) := by
      unfold invPhaseOfAngle
      simp_rw [← Complex.exp_natCast_mul]
      rw [← Complex.exp_sum]
      congr 1
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hint_prod :
        (∏ e ∈ A' ×ˢ C', Complex.exp (Complex.I * (θ : ℂ) *
          (bd4IntervalWeight
            (Finset.univ.filter fun j : Fin b => e.1 ∈ (u j).1 ∧ e.2 ∈ (u j).2).card : ℂ))) =
        Complex.exp (Complex.I * (θ : ℂ) *
          ∑ e ∈ A' ×ˢ C',
            (bd4IntervalWeight
              (Finset.univ.filter fun j : Fin b => e.1 ∈ (u j).1 ∧ e.2 ∈ (u j).2).card : ℂ)) := by
      rw [← Complex.exp_sum, Finset.mul_sum]
    change Complex.exp (Complex.I * (θ : ℂ) * (Fintype.card α : ℂ)) *
        ((∏ j : Fin b, invPhaseOfAngle θ ^ ((u j).1.card + (u j).2.card)) *
          ∏ e ∈ A' ×ˢ C', Complex.exp (Complex.I * (θ : ℂ) *
            (bd4IntervalWeight
              (Finset.univ.filter fun j : Fin b => e.1 ∈ (u j).1 ∧ e.2 ∈ (u j).2).card : ℂ))) = _
    rw [hpow_prod, hint_prod, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    unfold θ bd4CouplingAngle
    push_cast
    ring

theorem layeredOscillatingSum4D_eq_indepPolyExpansion {α : Type*} [Fintype α] [DecidableEq α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    {maxK : ℕ} (hK : 3 ≤ maxK) (β : ℝ) :
    layeredOscillatingSum4D A B C hAB hAC hBC maxK β =
      Complex.exp (Complex.I * (bd4CouplingAngle β : ℂ) * (Fintype.card α : ℂ)) *
        bd4LayeredExpansion A C B.card (bd4CouplingAngle β) := by
  classical
  let eB : Fin B.card ≃ B := (B.equivFin).symm
  unfold layeredOscillatingSum4D
  rw [sum_layered_via_equiv hAB hAC hBC A C B.card (Equiv.refl _) eB (Equiv.refl _)
    (A.powerset ×ˢ C.powerset) subset_rfl (fun _ hp _ _ => hp)
    (layeredOrdersFinset A B C hAB hAC hBC)
    (fun _ _ => mem_layeredOrdersFinset.mpr ⟨_, _, rfl⟩)
    (fun P hP => by
      obtain ⟨R, S, rfl⟩ := mem_layeredOrdersFinset.mp hP
      let u : Fin B.card → Finset α × Finset α :=
        fun j => (A.filter fun x => R x (eB j).val, C.filter fun y => S (eB j).val y)
      refine ⟨u, Fintype.mem_piFinset.mpr fun j => Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
         Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩, ?_⟩
      refine (ThreeLayer.layeredOrder_eq_iff hAB hAC hBC _ _ _ _).mpr ⟨fun a ha b hb => ?_,
        fun b hb c hc => ?_⟩
      · simp [u, ha, hb, eB.apply_symm_apply]
      · simp [u, hb, hc, eB.apply_symm_apply])
    hK β]
  unfold bd4OmegaExpansion bd4LayeredExpansion bipartiteIndepPoly
  congr 1

theorem fullLayeredOscillatingSum4D_eq_indepPolyExpansion {α : Type*} [Fintype α] [DecidableEq α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hcov : ∀ x : α, x ∈ A ∨ x ∈ B ∨ x ∈ C) (hB : B.Nonempty)
    {maxK : ℕ} (hK : 3 ≤ maxK) (β : ℝ) :
    fullLayeredOscillatingSum4D A B C hAB hAC hBC maxK β =
      Complex.exp (Complex.I * (bd4CouplingAngle β : ℂ) * (Fintype.card α : ℂ)) *
        bd4FullLayeredExpansion A C B.card (bd4CouplingAngle β) := by
  classical
  let eB : Fin B.card ≃ B := (B.equivFin).symm
  unfold fullLayeredOscillatingSum4D
  rw [sum_layered_via_equiv hAB hAC hBC A C B.card (Equiv.refl _) eB (Equiv.refl _)
    ((A.powerset.erase ∅) ×ˢ (C.powerset.erase ∅))
    (Finset.product_subset_product (Finset.erase_subset _ _) (Finset.erase_subset _ _))
    (fun p hp h1 h2 => Finset.mem_product.mpr
      ⟨Finset.mem_erase.mpr ⟨h1.ne_empty, (Finset.mem_product.mp hp).1⟩,
       Finset.mem_erase.mpr ⟨h2.ne_empty, (Finset.mem_product.mp hp).2⟩⟩)
    (fullLayeredOrdersFinset A B C hAB hAC hBC)
    (fun u hu => by
      refine Finset.mem_filter.mpr ⟨mem_layeredOrdersFinset.mpr ⟨_, _, rfl⟩,
        ⟨_, _, ⟨hcov, hB, fun v hv => ?_, fun v hv => ?_⟩, rfl⟩⟩
      · have hm := Finset.mem_product.mp (Fintype.mem_piFinset.mp hu (eB.symm ⟨v, hv⟩))
        obtain ⟨h1ne, h1sub⟩ := Finset.mem_erase.mp hm.1
        obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.mp h1ne
        exact ⟨x, Finset.mem_powerset.mp h1sub hx, Finset.mem_powerset.mp h1sub hx, hv, hx⟩
      · have hm := Finset.mem_product.mp (Fintype.mem_piFinset.mp hu (eB.symm ⟨v, hv⟩))
        obtain ⟨h2ne, h2sub⟩ := Finset.mem_erase.mp hm.2
        obtain ⟨y, hy⟩ := Finset.ne_empty_iff_nonempty.mp h2ne
        exact ⟨y, Finset.mem_powerset.mp h2sub hy, hv, Finset.mem_powerset.mp h2sub hy, hy⟩)
    (fun P hP => by
      obtain ⟨R, S, hfull, rfl⟩ := (Finset.mem_filter.mp hP).2
      let u : Fin B.card → Finset α × Finset α :=
        fun j => (A.filter fun x => R x (eB j).val, C.filter fun y => S (eB j).val y)
      refine ⟨u, Fintype.mem_piFinset.mpr fun j => Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · obtain ⟨a, ha, hRa⟩ := hfull.2.2.1 (eB j).val (eB j).property
        exact Finset.mem_erase.mpr
          ⟨Finset.Nonempty.ne_empty ⟨a, Finset.mem_filter.mpr ⟨ha, hRa⟩⟩,
           Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
      · obtain ⟨c, hc, hSc⟩ := hfull.2.2.2 (eB j).val (eB j).property
        exact Finset.mem_erase.mpr
          ⟨Finset.Nonempty.ne_empty ⟨c, Finset.mem_filter.mpr ⟨hc, hSc⟩⟩,
           Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
      · refine (ThreeLayer.layeredOrder_eq_iff hAB hAC hBC _ _ _ _).mpr ⟨fun a ha b hb => ?_,
          fun b hb c hc => ?_⟩
        · simp [u, ha, hb, eB.apply_symm_apply]
        · simp [u, hb, hc, eB.apply_symm_apply])
    hK β]
  unfold bd4OmegaExpansion bd4FullLayeredExpansion fullBipartiteIndepPoly
  congr 1

private def stdBotEquiv (a b c : ℕ) : (Finset.univ : Finset (Fin a)) ≃ stdBotLayer a b c where
  toFun x := ⟨⟨x.val.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.val.isLt⟩⟩
  invFun x := ⟨⟨x.val.val, (Finset.mem_filter.mp x.property).2⟩, Finset.mem_univ _⟩
  left_inv x := by ext; rfl
  right_inv x := by ext; rfl

private def stdMidEquiv (a b c : ℕ) : Fin b ≃ stdMidLayer a b c where
  toFun j := ⟨⟨a + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩⟩
  invFun x := ⟨x.val.val - a, by have := (Finset.mem_filter.mp x.property).2; omega⟩
  left_inv j := by ext; dsimp only; omega
  right_inv x := by ext; have := (Finset.mem_filter.mp x.property).2; dsimp only; omega

private def stdTopEquiv (a b c : ℕ) : (Finset.univ : Finset (Fin c)) ≃ stdTopLayer a b c where
  toFun y := ⟨⟨a + b + y.val.val, by omega⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩⟩
  invFun x := ⟨⟨x.val.val - (a + b), by have := (Finset.mem_filter.mp x.property).2; omega⟩,
    Finset.mem_univ _⟩
  left_inv y := by ext; dsimp only; omega
  right_inv x := by ext; have := (Finset.mem_filter.mp x.property).2; dsimp only; omega

theorem stdLayeredOscillatingSum4D_eq_indepPolyExpansion (a b c : ℕ)
    {maxK : ℕ} (hK : 3 ≤ maxK) (β : ℝ) :
    stdLayeredOscillatingSum4D a b c maxK β =
      Complex.exp (Complex.I * (bd4CouplingAngle β : ℂ) * ((a + b + c : ℕ) : ℂ)) *
        bd4LayeredExpansion (Finset.univ : Finset (Fin a)) (Finset.univ : Finset (Fin c))
          b (bd4CouplingAngle β) := by
  classical
  let eA := stdBotEquiv a b c
  let eB := stdMidEquiv a b c
  let eC := stdTopEquiv a b c
  unfold stdLayeredOscillatingSum4D layeredOscillatingSum4D
  rw [sum_layered_via_equiv (stdLayers_disjoint a b c).1 (stdLayers_disjoint a b c).2.1
    (stdLayers_disjoint a b c).2.2
    (Finset.univ : Finset (Fin a)) (Finset.univ : Finset (Fin c)) b eA eB eC
    ((Finset.univ : Finset (Fin a)).powerset ×ˢ (Finset.univ : Finset (Fin c)).powerset)
    subset_rfl (fun _ hp _ _ => hp)
    (layeredOrdersFinset (stdBotLayer a b c) (stdMidLayer a b c) (stdTopLayer a b c)
      (stdLayers_disjoint a b c).1 (stdLayers_disjoint a b c).2.1 (stdLayers_disjoint a b c).2.2)
    (fun _ _ => mem_layeredOrdersFinset.mpr ⟨_, _, rfl⟩)
    (fun P hP => by
      obtain ⟨R, S, rfl⟩ := mem_layeredOrdersFinset.mp hP
      let u : Fin b → Finset (Fin a) × Finset (Fin c) :=
        fun j => (Finset.univ.filter fun i => R (eA ⟨i, Finset.mem_univ _⟩).val (eB j).val,
                  Finset.univ.filter fun k => S (eB j).val (eC ⟨k, Finset.mem_univ _⟩).val)
      refine ⟨u, Fintype.mem_piFinset.mpr fun j => Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
         Finset.mem_powerset.mpr (Finset.subset_univ _)⟩, ?_⟩
      refine (ThreeLayer.layeredOrder_eq_iff (stdLayers_disjoint a b c).1
        (stdLayers_disjoint a b c).2.1 (stdLayers_disjoint a b c).2.2 _ _ _ _).mpr
        ⟨fun x hx v hv => ?_, fun v hv y hy => ?_⟩
      · simp [u, hx, hv, eA.apply_symm_apply, eB.apply_symm_apply]
      · simp [u, hv, hy, eB.apply_symm_apply, eC.apply_symm_apply])
    hK β]
  rw [Fintype.card_fin]
  unfold bd4OmegaExpansion bd4LayeredExpansion bipartiteIndepPoly
  congr 1

theorem stdFullLayeredOscillatingSum4D_eq_indepPolyExpansion (a : ℕ) {b : ℕ} (hb : 1 ≤ b)
    (c : ℕ) {maxK : ℕ} (hK : 3 ≤ maxK) (β : ℝ) :
    stdFullLayeredOscillatingSum4D a b c maxK β =
      Complex.exp (Complex.I * (bd4CouplingAngle β : ℂ) * ((a + b + c : ℕ) : ℂ)) *
        bd4FullLayeredExpansion (Finset.univ : Finset (Fin a)) (Finset.univ : Finset (Fin c))
          b (bd4CouplingAngle β) := by
  classical
  let eA := stdBotEquiv a b c
  let eB := stdMidEquiv a b c
  let eC := stdTopEquiv a b c
  have hcov : ∀ x : Fin (a + b + c),
      x ∈ stdBotLayer a b c ∨ x ∈ stdMidLayer a b c ∨ x ∈ stdTopLayer a b c := by
    intro x
    have hx := (stdLayers_card a b c).2.2.2
    have hm : x ∈ stdBotLayer a b c ∪ stdMidLayer a b c ∪ stdTopLayer a b c := by
      rw [hx]; exact Finset.mem_univ x
    rcases Finset.mem_union.mp hm with h1 | h2
    · rcases Finset.mem_union.mp h1 with hA | hB'
      · exact Or.inl hA
      · exact Or.inr (Or.inl hB')
    · exact Or.inr (Or.inr h2)
  have hB : (stdMidLayer a b c).Nonempty :=
    Finset.card_pos.mp (by rw [(stdLayers_card a b c).2.1]; omega)
  unfold stdFullLayeredOscillatingSum4D fullLayeredOscillatingSum4D
  rw [sum_layered_via_equiv (stdLayers_disjoint a b c).1 (stdLayers_disjoint a b c).2.1
    (stdLayers_disjoint a b c).2.2
    (Finset.univ : Finset (Fin a)) (Finset.univ : Finset (Fin c)) b eA eB eC
    (((Finset.univ : Finset (Fin a)).powerset.erase ∅) ×ˢ
      ((Finset.univ : Finset (Fin c)).powerset.erase ∅))
    (Finset.product_subset_product (Finset.erase_subset _ _) (Finset.erase_subset _ _))
    (fun p hp h1 h2 => Finset.mem_product.mpr
      ⟨Finset.mem_erase.mpr ⟨h1.ne_empty, (Finset.mem_product.mp hp).1⟩,
       Finset.mem_erase.mpr ⟨h2.ne_empty, (Finset.mem_product.mp hp).2⟩⟩)
    (fullLayeredOrdersFinset (stdBotLayer a b c) (stdMidLayer a b c) (stdTopLayer a b c)
      (stdLayers_disjoint a b c).1 (stdLayers_disjoint a b c).2.1 (stdLayers_disjoint a b c).2.2)
    (fun u hu => by
      refine Finset.mem_filter.mpr ⟨mem_layeredOrdersFinset.mpr ⟨_, _, rfl⟩,
        ⟨_, _, ⟨hcov, hB, fun v hv => ?_, fun v hv => ?_⟩, rfl⟩⟩
      · have hm := Finset.mem_product.mp (Fintype.mem_piFinset.mp hu (eB.symm ⟨v, hv⟩))
        obtain ⟨h1ne, _⟩ := Finset.mem_erase.mp hm.1
        obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp h1ne
        refine ⟨(eA ⟨i, Finset.mem_univ _⟩).val, (eA _).property, (eA _).property, hv, ?_⟩
        simpa [eA.symm_apply_apply] using hi
      · have hm := Finset.mem_product.mp (Fintype.mem_piFinset.mp hu (eB.symm ⟨v, hv⟩))
        obtain ⟨h2ne, _⟩ := Finset.mem_erase.mp hm.2
        obtain ⟨k, hk⟩ := Finset.ne_empty_iff_nonempty.mp h2ne
        refine ⟨(eC ⟨k, Finset.mem_univ _⟩).val, (eC _).property, hv, (eC _).property, ?_⟩
        simpa [eC.symm_apply_apply] using hk)
    (fun P hP => by
      obtain ⟨R, S, hfull, rfl⟩ := (Finset.mem_filter.mp hP).2
      let u : Fin b → Finset (Fin a) × Finset (Fin c) :=
        fun j => (Finset.univ.filter fun i => R (eA ⟨i, Finset.mem_univ _⟩).val (eB j).val,
                  Finset.univ.filter fun k => S (eB j).val (eC ⟨k, Finset.mem_univ _⟩).val)
      refine ⟨u, Fintype.mem_piFinset.mpr fun j => Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · obtain ⟨x, hx, hRx⟩ := hfull.2.2.1 (eB j).val (eB j).property
        refine Finset.mem_erase.mpr
          ⟨Finset.Nonempty.ne_empty
              ⟨(eA.symm ⟨x, hx⟩).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                simpa [eA.apply_symm_apply] using hRx⟩⟩,
           Finset.mem_powerset.mpr (Finset.subset_univ _)⟩
      · obtain ⟨y, hy, hSy⟩ := hfull.2.2.2 (eB j).val (eB j).property
        refine Finset.mem_erase.mpr
          ⟨Finset.Nonempty.ne_empty
              ⟨(eC.symm ⟨y, hy⟩).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                simpa [eC.apply_symm_apply] using hSy⟩⟩,
           Finset.mem_powerset.mpr (Finset.subset_univ _)⟩
      · refine (ThreeLayer.layeredOrder_eq_iff (stdLayers_disjoint a b c).1
          (stdLayers_disjoint a b c).2.1 (stdLayers_disjoint a b c).2.2 _ _ _ _).mpr
          ⟨fun x hx v hv => ?_, fun v hv y hy => ?_⟩
        · simp [u, hx, hv, eA.apply_symm_apply, eB.apply_symm_apply]
        · simp [u, hv, hy, eB.apply_symm_apply, eC.apply_symm_apply])
    hK β]
  rw [Fintype.card_fin]
  unfold bd4OmegaExpansion bd4FullLayeredExpansion fullBipartiteIndepPoly
  congr 1

private theorem sum_single_edge_cover {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (A : Finset α) (C : Finset γ) (D : Finset (α × γ)) {e : α × γ} (he : e ∈ D) (z : ℂ) :
    (∑ p ∈ (A.powerset ×ˢ C.powerset).filter (fun p =>
        (D.filter fun e' => e'.1 ∈ p.1 ∧ e'.2 ∈ p.2) = {e}),
      z ^ (p.1.card + p.2.card)) =
      bipartiteIndepPoly A C (D.erase e) z - bipartiteIndepPoly A C D z := by
  classical
  let S1 := (A.powerset ×ˢ C.powerset).filter fun p => IsBipartiteIndepSet (D.erase e) p.1 p.2
  let S0 := (A.powerset ×ˢ C.powerset).filter fun p => IsBipartiteIndepSet D p.1 p.2
  let Sdiff := (A.powerset ×ˢ C.powerset).filter fun p =>
    (D.filter fun e' => e'.1 ∈ p.1 ∧ e'.2 ∈ p.2) = {e}
  have hsplit : S1 = S0 ∪ Sdiff := by
    ext ⟨X, Y⟩
    simp only [S1, S0, Sdiff, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hXY, hind⟩
      by_cases hcov : e.1 ∈ X ∧ e.2 ∈ Y
      · right
        refine ⟨hXY, ?_⟩
        ext e'
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨he'D, h1, h2⟩
          by_contra hne
          exact hind e'.1 h1 e'.2 h2 (Finset.mem_erase.mpr ⟨hne, he'D⟩)
        · rintro rfl; exact ⟨he, hcov.1, hcov.2⟩
      · left
        refine ⟨hXY, fun x hx y hy hxy => ?_⟩
        by_cases hxe : (x, y) = e
        · rw [← hxe] at hcov; exact hcov ⟨hx, hy⟩
        · exact hind x hx y hy (Finset.mem_erase.mpr ⟨hxe, hxy⟩)
    · rintro (⟨hXY, hind⟩ | ⟨hXY, hcov⟩)
      · exact ⟨hXY, fun x hx y hy hmem => hind x hx y hy (Finset.mem_of_mem_erase hmem)⟩
      · refine ⟨hXY, fun x hx y hy hmem => ?_⟩
        have hm : (x, y) ∈ D.filter (fun e' => e'.1 ∈ X ∧ e'.2 ∈ Y) :=
          Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hmem, hx, hy⟩
        rw [hcov, Finset.mem_singleton] at hm
        exact (Finset.ne_of_mem_erase hmem) hm
  have hdisj : Disjoint S0 Sdiff := by
    rw [Finset.disjoint_left]
    rintro ⟨X, Y⟩ h0 hd
    have hind := (Finset.mem_filter.mp h0).2
    have hcov := (Finset.mem_filter.mp hd).2
    have hm : e ∈ D.filter (fun e' => e'.1 ∈ X ∧ e'.2 ∈ Y) := by
      rw [hcov]; exact Finset.mem_singleton_self e
    obtain ⟨heD, h1, h2⟩ := Finset.mem_filter.mp hm
    exact hind e.1 h1 e.2 h2 heD
  unfold bipartiteIndepPoly
  change ∑ p ∈ Sdiff, z ^ (p.1.card + p.2.card) =
    (∑ p ∈ S1, z ^ (p.1.card + p.2.card)) - ∑ p ∈ S0, z ^ (p.1.card + p.2.card)
  rw [hsplit, Finset.sum_union hdisj]
  ring

private theorem card_constant_fiber_maps {ι : Type*} [DecidableEq ι] (D : Finset ι) (m : ℕ) :
    (m.factorial) ^ D.card *
      ((Finset.univ : Finset (Fin (m * D.card) → D)).filter
        (fun φ => ∀ e : D, (Finset.univ.filter fun j => φ j = e).card = m)).card =
      (m * D.card).factorial := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    have h1 : (Finset.univ : Finset (Fin (m * 0) → (∅ : Finset ι))).card = 1 := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      simp
    have hfil : (Finset.univ : Finset (Fin (m * 0) → (∅ : Finset ι))).filter
        (fun φ => ∀ e : (∅ : Finset ι), (Finset.univ.filter fun j => φ j = e).card = m) =
        Finset.univ := by
      refine Finset.filter_true_of_mem fun _ _ e => (Finset.notMem_empty e.val e.property).elim
    rw [Finset.card_empty, pow_zero, one_mul, hfil, h1, mul_zero, Nat.factorial_zero]
  | insert a D ha ih =>
    have hcard : (insert a D).card = D.card + 1 := Finset.card_insert_of_notMem ha
    let S' := (Finset.univ : Finset (Fin (m * (insert a D).card) → ↥(insert a D))).filter
      fun φ => ∀ e : ↥(insert a D), (Finset.univ.filter fun j => φ j = e).card = m
    let S0 := (Finset.univ : Finset (Fin (m * D.card) → ↥D)).filter
      fun ψ => ∀ e : ↥D, (Finset.univ.filter fun j => ψ j = e).card = m
    have hfiber : S'.card = (m * (insert a D).card).choose m * S0.card := by
      let a' : ↥(insert a D) := ⟨a, Finset.mem_insert_self a D⟩
      rw [Finset.card_eq_sum_card_fiberwise
        (s := S')
        (t := (Finset.univ : Finset (Fin (m * (insert a D).card))).powersetCard m)
        (f := fun φ : Fin (m * (insert a D).card) → ↥(insert a D) =>
          Finset.univ.filter fun j => φ j = a')
        (fun φ hφ => Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, (Finset.mem_filter.mp hφ).2 a'⟩)]
      have hconst : ∀ T ∈ (Finset.univ : Finset (Fin (m * (insert a D).card))).powersetCard m,
          (S'.filter fun φ => (Finset.univ.filter fun j => φ j = a') = T).card = S0.card := by
        intro T hT
        have hTcard : T.card = m := (Finset.mem_powersetCard.mp hT).2
        have hTc : Tᶜ.card = m * D.card := by
          rw [Finset.card_compl, Fintype.card_fin, hTcard, hcard, Nat.mul_add, Nat.mul_one,
            Nat.add_sub_cancel]
        let eT : Fin (m * D.card) ≃ ↥(Tᶜ) := (Tᶜ.equivFinOfCardEq hTc).symm
        refine Finset.card_bij
          (fun φ hφ j =>
            ⟨(φ (eT j).val).val, by
              have hne : φ (eT j).val ≠ a' := by
                intro heq
                have hT := (Finset.mem_filter.mp hφ).2
                have hmem : (eT j).val ∈ Finset.univ.filter fun j => φ j = a' :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
                rw [hT] at hmem
                exact Finset.mem_compl.mp (eT j).property hmem
              rcases Finset.mem_insert.mp (φ (eT j).val).property with h1 | h2
              · exact absurd (Subtype.ext h1) hne
              · exact h2⟩)
          ?_ ?_ ?_
        · intro φ hφ
          have h1 := Finset.mem_filter.mp hφ
          have h2 := (Finset.mem_filter.mp h1.1).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e => ?_⟩
          have he' := h2 ⟨e.val, Finset.mem_insert_of_mem e.property⟩
          refine Eq.trans ?_ he'
          refine Finset.card_bij (fun j _ => (eT j).val) ?_
            (fun j₁ _ j₂ _ h => eT.injective (Subtype.ext h)) ?_
          · intro j hj
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hval : (φ (eT j).val).val = e.val :=
              congrArg Subtype.val (Finset.mem_filter.mp hj).2
            exact Subtype.ext hval
          · intro k hk
            have hk_eq := (Finset.mem_filter.mp hk).2
            have hkT : k ∉ T := by
              intro hmem
              rw [← h1.2] at hmem
              have hka := (Finset.mem_filter.mp hmem).2
              have hval := congrArg Subtype.val (hka.symm.trans hk_eq)
              dsimp only [a'] at hval
              exact ha (by rw [hval]; exact e.property)
            refine ⟨eT.symm ⟨k, Finset.mem_compl.mpr hkT⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [eT.apply_symm_apply]⟩
            exact Subtype.ext (by simpa [eT.apply_symm_apply] using congrArg Subtype.val hk_eq)
        · intro φ₁ hφ₁ φ₂ hφ₂ heq
          have hT1 := (Finset.mem_filter.mp hφ₁).2
          have hT2 := (Finset.mem_filter.mp hφ₂).2
          funext k
          by_cases hkT : k ∈ T
          · have h1 := (Finset.mem_filter.mp (hT1 ▸ hkT)).2
            have h2 := (Finset.mem_filter.mp (hT2 ▸ hkT)).2
            exact h1.trans h2.symm
          · have hfun := congrFun heq (eT.symm ⟨k, Finset.mem_compl.mpr hkT⟩)
            have hval := congrArg Subtype.val hfun
            exact Subtype.ext (by simpa [eT.apply_symm_apply] using hval)
        · intro ψ hψ
          have hψc := (Finset.mem_filter.mp hψ).2
          let φ : Fin (m * (insert a D).card) → ↥(insert a D) := fun k =>
            if hk : k ∈ T then a'
            else ⟨(ψ (eT.symm ⟨k, Finset.mem_compl.mpr hk⟩)).val,
              Finset.mem_insert_of_mem (ψ _).property⟩
          have hφT : (Finset.univ.filter fun j => φ j = a') = T := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hk : k ∈ T
            · simp [φ, hk]
            · simp only [φ, dite_eq_right hk, hk, iff_false]
              intro heq
              have hval : (ψ (eT.symm ⟨k, Finset.mem_compl.mpr hk⟩)).val = a := congrArg Subtype.val heq
              exact ha (hval ▸ (ψ _).property)
          refine ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e => ?_⟩, hφT⟩, ?_⟩
          · by_cases hea : e = a'
            · rw [hea, hφT, hTcard]
            · have heD : e.val ∈ D := by
                rcases Finset.mem_insert.mp e.property with h1 | h2
                · exact absurd (Subtype.ext h1) hea
                · exact h2
              refine Eq.trans ?_ (hψc ⟨e.val, heD⟩)
              symm
              refine Finset.card_bij (fun j _ => (eT j).val) ?_
                (fun j₁ _ j₂ _ h => eT.injective (Subtype.ext h)) ?_
              · intro j hj
                have hnotT : (eT j).val ∉ T := Finset.mem_compl.mp (eT j).property
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                simp only [φ, dite_eq_right hnotT]
                exact Subtype.ext (by
                  simpa [Subtype.coe_eta, eT.symm_apply_apply] using
                    congrArg Subtype.val (Finset.mem_filter.mp hj).2)
              · intro k hk
                have hke := (Finset.mem_filter.mp hk).2
                have hnotT : k ∉ T := by
                  intro hmem
                  simp only [φ, dite_eq_left hmem] at hke
                  exact hea hke.symm
                refine ⟨eT.symm ⟨k, Finset.mem_compl.mpr hnotT⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [eT.apply_symm_apply]⟩
                simp only [φ, dite_eq_right hnotT] at hke
                exact Subtype.ext (by simpa using congrArg Subtype.val hke)
          · funext j
            have hnotT : (eT j).val ∉ T := Finset.mem_compl.mp (eT j).property
            exact Subtype.ext (by simp [φ, hnotT, Subtype.coe_eta, eT.symm_apply_apply])
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    change m.factorial ^ (insert a D).card * S'.card = _
    rw [hfiber, hcard, pow_succ]
    have hch := Nat.choose_mul_factorial_mul_factorial
      (show m ≤ m * (D.card + 1) by nlinarith)
    have hsub : m * (D.card + 1) - m = m * D.card := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
    rw [hsub] at hch
    calc
      m.factorial ^ D.card * m.factorial * ((m * (D.card + 1)).choose m * S0.card)
        = (m * (D.card + 1)).choose m * m.factorial * (m.factorial ^ D.card * S0.card) := by ring
      _ = (m * (D.card + 1)).choose m * m.factorial * (m * D.card).factorial := by rw [ih]
      _ = (m * (D.card + 1)).factorial := hch

private theorem activeTupleWeight_constant_deg {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (A : Finset α) (C : Finset γ) (D : Finset (α × γ)) (m : ℕ) (z : ℂ) :
    activeTupleWeight A C D (m * D.card) (fun e => if e ∈ D then m else 0) z =
      (((Finset.univ : Finset (Fin (m * D.card) → D)).filter
        (fun φ => ∀ e : D, (Finset.univ.filter fun j => φ j = e).card = m)).card : ℂ) *
      ∏ e ∈ D, (bipartiteIndepPoly A C (D.erase e) z - bipartiteIndepPoly A C D z) ^ m := by
  classical
  let nonInd := (A.powerset ×ˢ C.powerset).filter fun p => ¬ IsBipartiteIndepSet D p.1 p.2
  let U := (Fintype.piFinset fun _ : Fin (m * D.card) => nonInd).filter fun u =>
    ∀ e ∈ D, (Finset.univ.filter fun j : Fin (m * D.card) => e.1 ∈ (u j).1 ∧ e.2 ∈ (u j).2).card =
      if e ∈ D then m else 0
  let Φ := (Finset.univ : Finset (Fin (m * D.card) → D)).filter fun φ =>
    ∀ e : D, (Finset.univ.filter fun j => φ j = e).card = m
  have hsingle : ∀ u ∈ U, ∀ j : Fin (m * D.card),
      (D.filter fun e => e.1 ∈ (u j).1 ∧ e.2 ∈ (u j).2).card = 1 := by
    intro u hu
    have hu1 := Finset.mem_filter.mp hu
    have hge1 : ∀ j : Fin (m * D.card),
        1 ≤ (D.filter fun e => e.1 ∈ (u j).1 ∧ e.2 ∈ (u j).2).card := by
      intro j
      have hni := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hu1.1 j)).2
      unfold IsBipartiteIndepSet at hni
      push Not at hni
      obtain ⟨x, hx, y, hy, hxy⟩ := hni
      exact Finset.card_pos.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨hxy, hx, hy⟩⟩
    have hsum : ∑ j : Fin (m * D.card), (D.filter fun e => e.1 ∈ (u j).1 ∧ e.2 ∈ (u j).2).card =
        ∑ _j : Fin (m * D.card), 1 := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      have hlhs : ∑ e ∈ D, ∑ j : Fin (m * D.card),
          (if e.1 ∈ (u j).1 ∧ e.2 ∈ (u j).2 then 1 else 0) =
          ∑ _e ∈ D, m := by
        refine Finset.sum_congr rfl fun e he => ?_
        have h := hu1.2 e he
        rw [ite_eq_left he, Finset.card_filter] at h
        exact h
      rw [hlhs, Finset.sum_const, smul_eq_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one, mul_comm]
    intro j
    by_contra hne
    have hgt : 1 < (D.filter fun e => e.1 ∈ (u j).1 ∧ e.2 ∈ (u j).2).card :=
      lt_of_le_of_ne (hge1 j) (Ne.symm hne)
    have hlt := Finset.sum_lt_sum (s := (Finset.univ : Finset (Fin (m * D.card))))
      (fun i _ => hge1 i) ⟨j, Finset.mem_univ _, hgt⟩
    omega
  let edgeOf : (Fin (m * D.card) → Finset α × Finset γ) → Fin (m * D.card) → D := fun u j =>
    if h : ∃ e : D, (D.filter fun e' => e'.1 ∈ (u j).1 ∧ e'.2 ∈ (u j).2) = {e.val} then
      Classical.choose h
    else if hD : D.Nonempty then ⟨Classical.choose hD, Classical.choose_spec hD⟩
    else ⟨(Fin.elim0 (by
      have hD0 : D.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hD)
      rw [hD0, mul_zero] at j
      exact j)), False.elim (by
      have hD0 : D.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hD)
      rw [hD0, mul_zero] at j
      exact Fin.elim0 j)⟩
  have hedgeOf_spec : ∀ u ∈ U, ∀ j : Fin (m * D.card),
      (D.filter fun e' => e'.1 ∈ (u j).1 ∧ e'.2 ∈ (u j).2) = {(edgeOf u j).val} := by
    intro u hu j
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp (hsingle u hu j)
    have heD : e ∈ D := by
      have hm : e ∈ D.filter (fun e' => e'.1 ∈ (u j).1 ∧ e'.2 ∈ (u j).2) := by
        rw [he]; exact Finset.mem_singleton_self e
      exact (Finset.mem_filter.mp hm).1
    have hex : ∃ e₀ : D, (D.filter fun e' => e'.1 ∈ (u j).1 ∧ e'.2 ∈ (u j).2) = {e₀.val} :=
      ⟨⟨e, heD⟩, he⟩
    simp only [edgeOf, dite_eq_left hex]
    exact Classical.choose_spec hex
  have hedgeOf_mem : ∀ u ∈ U, edgeOf u ∈ Φ := by
    intro u hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e => ?_⟩
    have hcov := (Finset.mem_filter.mp hu).2 e.val e.property
    rw [ite_eq_left e.property] at hcov
    refine Eq.trans (congrArg Finset.card ?_) hcov
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hsp := hedgeOf_spec u hu j
    constructor
    · intro heq
      have hm : e.val ∈ D.filter (fun e' => e'.1 ∈ (u j).1 ∧ e'.2 ∈ (u j).2) := by
        rw [hsp, heq]; exact Finset.mem_singleton_self _
      exact (Finset.mem_filter.mp hm).2
    · rintro ⟨h1, h2⟩
      have hm : e.val ∈ D.filter (fun e' => e'.1 ∈ (u j).1 ∧ e'.2 ∈ (u j).2) :=
        Finset.mem_filter.mpr ⟨e.property, h1, h2⟩
      rw [hsp, Finset.mem_singleton] at hm
      exact Subtype.ext hm.symm
  unfold activeTupleWeight
  change ∑ u ∈ U, ∏ j : Fin (m * D.card), z ^ ((u j).1.card + (u j).2.card) = _
  rw [← Finset.sum_fiberwise_of_maps_to (t := Φ) (g := edgeOf) hedgeOf_mem]
  have hfib : ∀ φ ∈ Φ,
      (∑ u ∈ U.filter (fun u => edgeOf u = φ),
        ∏ j : Fin (m * D.card), z ^ ((u j).1.card + (u j).2.card)) =
      ∏ e ∈ D, (bipartiteIndepPoly A C (D.erase e) z - bipartiteIndepPoly A C D z) ^ m := by
    intro φ hφ
    let dom : Fin (m * D.card) → Finset (Finset α × Finset γ) := fun j =>
      (A.powerset ×ˢ C.powerset).filter fun p =>
        (D.filter fun e' => e'.1 ∈ p.1 ∧ e'.2 ∈ p.2) = {(φ j).val}
    have hUeq : U.filter (fun u => edgeOf u = φ) = Fintype.piFinset dom := by
      ext u
      simp only [Finset.mem_filter, Fintype.mem_piFinset]
      constructor
      · rintro ⟨huU, rfl⟩ j
        have hm := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp huU).1 j)).1
        exact Finset.mem_filter.mpr ⟨hm, hedgeOf_spec u huU j⟩
      · intro hu
        have huU : u ∈ U := by
          refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_, fun e he => ?_⟩
          · have hmj := Finset.mem_filter.mp (hu j)
            refine Finset.mem_filter.mpr ⟨hmj.1, fun hind => ?_⟩
            have hm : (φ j).val ∈ D.filter (fun e' => e'.1 ∈ (u j).1 ∧ e'.2 ∈ (u j).2) := by
              rw [hmj.2]; exact Finset.mem_singleton_self _
            obtain ⟨hD', h1, h2⟩ := Finset.mem_filter.mp hm
            exact hind _ h1 _ h2 hD'
          · rw [ite_eq_left he]
            refine Eq.trans (congrArg Finset.card ?_) ((Finset.mem_filter.mp hφ).2 ⟨e, he⟩)
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hsp := (Finset.mem_filter.mp (hu j)).2
            constructor
            · rintro ⟨h1, h2⟩
              have hm : e ∈ D.filter (fun e' => e'.1 ∈ (u j).1 ∧ e'.2 ∈ (u j).2) :=
                Finset.mem_filter.mpr ⟨he, h1, h2⟩
              rw [hsp, Finset.mem_singleton] at hm
              exact Subtype.ext hm.symm
            · intro hfe
              have hm : e ∈ D.filter (fun e' => e'.1 ∈ (u j).1 ∧ e'.2 ∈ (u j).2) := by
                rw [hsp, hfe]; exact Finset.mem_singleton_self _
              exact (Finset.mem_filter.mp hm).2
        refine ⟨huU, ?_⟩
        funext j
        have h1 := hedgeOf_spec u huU j
        have h2 := (Finset.mem_filter.mp (hu j)).2
        exact Subtype.ext (Finset.singleton_injective (h1.symm.trans h2))
    rw [hUeq,
      ← Finset.prod_univ_sum (t := dom)
        (f := fun (_ : Fin (m * D.card)) (p : Finset α × Finset γ) => z ^ (p.1.card + p.2.card))]
    have hterm : ∀ j : Fin (m * D.card),
        ∑ p ∈ dom j, z ^ (p.1.card + p.2.card) =
          bipartiteIndepPoly A C (D.erase (φ j).val) z - bipartiteIndepPoly A C D z :=
      fun j => sum_single_edge_cover A C D (φ j).property z
    simp_rw [hterm]
    rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := (Finset.univ : Finset D))
      (g := φ) (fun _ _ => Finset.mem_univ _)]
    rw [← Finset.prod_coe_sort D]
    refine Finset.prod_congr rfl fun e _ => ?_
    have hcon : (∏ j ∈ Finset.univ.filter (fun j => φ j = e),
        (bipartiteIndepPoly A C (D.erase (φ j).val) z - bipartiteIndepPoly A C D z)) =
        ∏ _j ∈ Finset.univ.filter (fun j => φ j = e),
          (bipartiteIndepPoly A C (D.erase e.val) z - bipartiteIndepPoly A C D z) :=
      Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
    rw [hcon, Finset.prod_const, (Finset.mem_filter.mp hφ).2 e]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, nsmul_eq_mul]

private theorem activeTupleWeight_eq_zero_of_sum_lt {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (A : Finset α) (C : Finset γ) (D : Finset (α × γ)) (r : ℕ) (κ : α × γ → ℕ) (z : ℂ)
    (hlt : ∑ e ∈ D, κ e < r) :
    activeTupleWeight A C D r κ z = 0 := by
  classical
  unfold activeTupleWeight
  refine Finset.sum_eq_zero fun u hu => ?_
  exfalso
  have hu1 := Finset.mem_filter.mp hu
  have hge : r ≤ ∑ j : Fin r, (D.filter fun e => e.1 ∈ (u j).1 ∧ e.2 ∈ (u j).2).card := by
    calc
      r = ∑ _j : Fin r, 1 := by simp
      _ ≤ ∑ j : Fin r, (D.filter fun e => e.1 ∈ (u j).1 ∧ e.2 ∈ (u j).2).card := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hni := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hu1.1 j)).2
          unfold IsBipartiteIndepSet at hni
          push Not at hni
          obtain ⟨x, hx, y, hy, hxy⟩ := hni
          exact Finset.card_pos.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨hxy, hx, hy⟩⟩
  have hsum : (∑ j : Fin r, (D.filter fun e => e.1 ∈ (u j).1 ∧ e.2 ∈ (u j).2).card) =
      ∑ e ∈ D, κ e := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he => ?_
    have h := hu1.2 e he
    rwa [Finset.card_filter] at h
  omega

theorem bd4ExpansionCoeff_top_eq {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (A : Finset α) (C : Finset γ) (D : Finset (α × γ)) (θ : ℝ) :
    (6 : ℂ) ^ D.card * bd4ExpansionCoeff A C D (3 * D.card) θ =
      ((3 * D.card).factorial : ℂ) * bd4Delta θ 3 ^ D.card *
        ∏ e ∈ D, (bipartiteIndepPoly A C (D.erase e) (invPhaseOfAngle θ) -
          bipartiteIndepPoly A C D (invPhaseOfAngle θ)) ^ 3 := by
  classical
  unfold bd4ExpansionCoeff
  have hsingle : (∑ κ ∈ Fintype.piFinset (fun _ : D => Finset.range 4),
      (∏ e : D, bd4Delta θ (κ e)) *
        activeTupleWeight A C D (3 * D.card)
          (fun e => if h : e ∈ D then κ ⟨e, h⟩ else 0) (invPhaseOfAngle θ)) =
      (∏ _e : D, bd4Delta θ 3) *
        activeTupleWeight A C D (3 * D.card) (fun e => if e ∈ D then 3 else 0)
          (invPhaseOfAngle θ) := by
    rw [Finset.sum_eq_single (fun _ : D => (3 : ℕ))]
    · congr 2
    · intro κ hκ hne
      have hex : ∃ e : D, κ e < 3 := by
        by_contra hall
        push Not at hall
        apply hne
        funext e
        have hlt4 : κ e < 4 := Finset.mem_range.mp (Fintype.mem_piFinset.mp hκ e)
        have hge3 : 3 ≤ κ e := hall e
        omega
      obtain ⟨e₀, he₀⟩ := hex
      have hlt : ∑ e ∈ D, (if h : e ∈ D then κ ⟨e, h⟩ else 0) < 3 * D.card := by
        rw [← Finset.sum_coe_sort D]
        have hrewrite : (∑ e : D, if h : e.val ∈ D then κ ⟨e.val, h⟩ else 0) = ∑ e : D, κ e :=
          Finset.sum_congr rfl fun e _ => dite_eq_left e.property
        rw [hrewrite]
        have hlt' := Finset.sum_lt_sum (s := (Finset.univ : Finset D))
          (fun e _ => by
            have := Finset.mem_range.mp (Fintype.mem_piFinset.mp hκ e); omega : ∀ e ∈ Finset.univ, κ e ≤ 3)
          ⟨e₀, Finset.mem_univ _, he₀⟩
        simpa [mul_comm] using hlt'
      rw [activeTupleWeight_eq_zero_of_sum_lt A C D (3 * D.card) _ _ hlt, mul_zero]
    · intro hnot
      exact absurd (Fintype.mem_piFinset.mpr fun _ => Finset.mem_range.mpr (by decide)) hnot
  rw [hsingle, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
    activeTupleWeight_constant_deg A C D 3 (invPhaseOfAngle θ)]
  have hcnt : (6 : ℂ) ^ D.card *
      (((Finset.univ : Finset (Fin (3 * D.card) → D)).filter
        (fun φ => ∀ e : D, (Finset.univ.filter fun j => φ j = e).card = 3)).card : ℂ) =
      ((3 * D.card).factorial : ℂ) := by
    have hnat := card_constant_fiber_maps D 3
    have h3f : (3 : ℕ).factorial = 6 := by decide
    rw [h3f] at hnat
    exact_mod_cast hnat
  calc
    (6 : ℂ) ^ D.card * (bd4Delta θ 3 ^ D.card *
        ((((Finset.univ : Finset (Fin (3 * D.card) → D)).filter
          (fun φ => ∀ e : D, (Finset.univ.filter fun j => φ j = e).card = 3)).card : ℂ) *
        ∏ e ∈ D, (bipartiteIndepPoly A C (D.erase e) (invPhaseOfAngle θ) -
          bipartiteIndepPoly A C D (invPhaseOfAngle θ)) ^ 3))
      = ((6 : ℂ) ^ D.card *
          (((Finset.univ : Finset (Fin (3 * D.card) → D)).filter
            (fun φ => ∀ e : D, (Finset.univ.filter fun j => φ j = e).card = 3)).card : ℂ)) *
        bd4Delta θ 3 ^ D.card *
        ∏ e ∈ D, (bipartiteIndepPoly A C (D.erase e) (invPhaseOfAngle θ) -
          bipartiteIndepPoly A C D (invPhaseOfAngle θ)) ^ 3 := by ring
    _ = ((3 * D.card).factorial : ℂ) * bd4Delta θ 3 ^ D.card *
        ∏ e ∈ D, (bipartiteIndepPoly A C (D.erase e) (invPhaseOfAngle θ) -
          bipartiteIndepPoly A C D (invPhaseOfAngle θ)) ^ 3 := by rw [hcnt]

theorem bd4ExpansionCoeff_of_pow_eight_eq_one {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (A : Finset α) (C : Finset γ) (D : Finset (α × γ)) {θ : ℝ}
    (h8 : phaseOfAngle θ ^ 8 = 1) :
    (∀ r : ℕ, D.card < r → bd4ExpansionCoeff A C D r θ = 0) ∧
    bd4ExpansionCoeff A C D D.card θ =
      (D.card.factorial : ℂ) * bd4Delta θ 1 ^ D.card *
        ∏ e ∈ D, (bipartiteIndepPoly A C (D.erase e) (invPhaseOfAngle θ) -
          bipartiteIndepPoly A C D (invPhaseOfAngle θ)) := by
  classical
  have hd3 : bd4Delta θ 3 = 0 := by
    change Complex.exp (Complex.I * (θ : ℂ) * ((8 : ℤ) : ℂ)) - 1 = 0
    have hexp : Complex.exp (Complex.I * (θ : ℂ) * ((8 : ℤ) : ℂ)) = phaseOfAngle θ ^ 8 := by
      unfold phaseOfAngle
      rw [← Complex.exp_natCast_mul]
      congr 1; push_cast; ring
    rw [hexp, h8, sub_self]
  have hd2 : bd4Delta θ 2 = 0 := by
    change Complex.exp (Complex.I * (θ : ℂ) * ((-16 : ℤ) : ℂ)) - 1 = 0
    have hmul : Complex.exp (Complex.I * (θ : ℂ) * ((-16 : ℤ) : ℂ)) * (phaseOfAngle θ ^ 8) ^ 2 = 1 := by
      unfold phaseOfAngle
      rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
      have h0 : Complex.I * (θ : ℂ) * ((-16 : ℤ) : ℂ) + (2 : ℕ) * ((8 : ℕ) * (Complex.I * (θ : ℂ))) = 0 := by
        push_cast; ring
      rw [h0, Complex.exp_zero]
    rw [h8, one_pow, mul_one] at hmul
    rw [hmul, sub_self]
  have hprod_zero_of_ge2 : ∀ κ : D → ℕ, (∃ e : D, κ e = 2 ∨ κ e = 3) →
      (∏ e : D, bd4Delta θ (κ e)) = 0 := by
    rintro κ ⟨e₀, h2 | h3⟩
    · exact Finset.prod_eq_zero (Finset.mem_univ e₀) (by rw [h2, hd2])
    · exact Finset.prod_eq_zero (Finset.mem_univ e₀) (by rw [h3, hd3])
  constructor
  · intro r hr
    unfold bd4ExpansionCoeff
    refine Finset.sum_eq_zero fun κ hκ => ?_
    by_cases hge2 : ∃ e : D, κ e = 2 ∨ κ e = 3
    · rw [hprod_zero_of_ge2 κ hge2, zero_mul]
    · push Not at hge2
      have hle1 : ∀ e : D, κ e ≤ 1 := fun e => by
        have hlt4 : κ e < 4 := Finset.mem_range.mp (Fintype.mem_piFinset.mp hκ e)
        have hne := hge2 e
        omega
      have hlt : ∑ e ∈ D, (if h : e ∈ D then κ ⟨e, h⟩ else 0) < r := by
        rw [← Finset.sum_coe_sort D]
        have hrw : (∑ e : D, if h : e.val ∈ D then κ ⟨e.val, h⟩ else 0) = ∑ e : D, κ e :=
          Finset.sum_congr rfl fun e _ => dite_eq_left e.property
        rw [hrw]
        have hle : ∑ e : D, κ e ≤ D.card := by
          calc ∑ e : D, κ e ≤ ∑ _e : D, 1 := Finset.sum_le_sum fun e _ => hle1 e
          _ = D.card := by simp
        omega
      rw [activeTupleWeight_eq_zero_of_sum_lt A C D r _ _ hlt, mul_zero]
  · unfold bd4ExpansionCoeff
    rw [Finset.sum_eq_single (fun _ : D => (1 : ℕ))]
    · rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      have hfn : (fun e : α × γ => if h : e ∈ D then (1 : ℕ) else 0) =
          fun e : α × γ => if e ∈ D then 1 else 0 := rfl
      rw [hfn]
      have hact := activeTupleWeight_constant_deg A C D 1 (invPhaseOfAngle θ)
      have hcnt : (((Finset.univ : Finset (Fin (1 * D.card) → D)).filter
          (fun φ => ∀ e : D, (Finset.univ.filter fun j => φ j = e).card = 1)).card : ℂ) =
          (D.card.factorial : ℂ) := by
        have hnat := card_constant_fiber_maps D 1
        simp only [Nat.factorial_one, one_pow, one_mul] at hnat
        exact_mod_cast hnat
      rw [hcnt, one_mul] at hact
      rw [hact]
      simp_rw [pow_one]
      ring
    · intro κ hκ hne
      by_cases hge2 : ∃ e : D, κ e = 2 ∨ κ e = 3
      · rw [hprod_zero_of_ge2 κ hge2, zero_mul]
      · push Not at hge2
        have hle1 : ∀ e : D, κ e ≤ 1 := fun e => by
          have hlt4 : κ e < 4 := Finset.mem_range.mp (Fintype.mem_piFinset.mp hκ e)
          have hne' := hge2 e
          omega
        have hex0 : ∃ e : D, κ e < 1 := by
          by_contra hall
          push Not at hall
          apply hne
          funext e
          have := hle1 e
          have := hall e
          omega
        obtain ⟨e₀, he₀⟩ := hex0
        have hlt : ∑ e ∈ D, (if h : e ∈ D then κ ⟨e, h⟩ else 0) < D.card := by
          rw [← Finset.sum_coe_sort D]
          have hrw : (∑ e : D, if h : e.val ∈ D then κ ⟨e.val, h⟩ else 0) = ∑ e : D, κ e :=
            Finset.sum_congr rfl fun e _ => dite_eq_left e.property
          rw [hrw]
          have hlt' := Finset.sum_lt_sum (s := (Finset.univ : Finset D))
            (fun e _ => hle1 e) ⟨e₀, Finset.mem_univ _, he₀⟩
          simpa using hlt'
        rw [activeTupleWeight_eq_zero_of_sum_lt A C D D.card _ _ hlt, mul_zero]
    · intro hnot
      exact absurd (Fintype.mem_piFinset.mpr fun _ => Finset.mem_range.mpr (by decide)) hnot

private theorem half_le_stdBipartiteIndepMax_of_pos {a c : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) (θ : ℝ) :
    (1 : ℝ) / 2 ≤ stdBipartiteIndepMax a c θ := by
  classical
  let A : Finset (Fin a) := Finset.univ
  let C : Finset (Fin c) := Finset.univ
  let K : Finset (Fin a × Fin c) := A ×ˢ C
  let e₀ : Fin a × Fin c := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let K' : Finset (Fin a × Fin c) := K.erase e₀
  have he₀ : e₀ ∈ K := Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  have hdiff : bipartiteIndepPoly A C K' (invPhaseOfAngle θ) -
      bipartiteIndepPoly A C K (invPhaseOfAngle θ) = invPhaseOfAngle θ ^ 2 := by
    rw [← sum_single_edge_cover A C K he₀ (invPhaseOfAngle θ)]
    have hfil : (A.powerset ×ˢ C.powerset).filter (fun p =>
        (K.filter fun e' => e'.1 ∈ p.1 ∧ e'.2 ∈ p.2) = {e₀}) =
        {({e₀.1}, {e₀.2})} := by
      ext ⟨X, Y⟩
      simp only [A, C, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Finset.subset_univ,
        true_and, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · intro hcov
        have hm0 : e₀ ∈ K.filter (fun e' => e'.1 ∈ X ∧ e'.2 ∈ Y) := by
          rw [hcov]; exact Finset.mem_singleton_self e₀
        obtain ⟨_, hx0, hy0⟩ := Finset.mem_filter.mp hm0
        refine ⟨?_, ?_⟩
        · ext x
          simp only [Finset.mem_singleton]
          refine ⟨fun hx => ?_, fun h => h ▸ hx0⟩
          have hm : (x, e₀.2) ∈ K.filter (fun e' => e'.1 ∈ X ∧ e'.2 ∈ Y) :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
              hx, hy0⟩
          rw [hcov, Finset.mem_singleton] at hm
          exact congrArg Prod.fst hm
        · ext y
          simp only [Finset.mem_singleton]
          refine ⟨fun hy => ?_, fun h => h ▸ hy0⟩
          have hm : (e₀.1, y) ∈ K.filter (fun e' => e'.1 ∈ X ∧ e'.2 ∈ Y) :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
              hx0, hy⟩
          rw [hcov, Finset.mem_singleton] at hm
          exact congrArg Prod.snd hm
      · rintro ⟨rfl, rfl⟩
        ext ⟨x, y⟩
        simp [A, C, K, Prod.ext_iff]
    rw [hfil, Finset.sum_singleton, Finset.card_singleton, Finset.card_singleton]
  have htri : (1 : ℝ) ≤ ‖bipartiteIndepPoly A C K' (invPhaseOfAngle θ)‖ +
      ‖bipartiteIndepPoly A C K (invPhaseOfAngle θ)‖ := by
    have h1 : ‖invPhaseOfAngle θ ^ 2‖ = 1 := by
      rw [norm_pow, norm_invPhaseOfAngle, one_pow]
    rw [← h1, ← hdiff]
    exact norm_sub_le _ _
  have hle1 : ‖bipartiteIndepPoly A C K' (invPhaseOfAngle θ)‖ ≤ stdBipartiteIndepMax a c θ := by
    unfold stdBipartiteIndepMax maxBipartiteIndepNorm
    exact Finset.le_sup'
      (fun D => ‖bipartiteIndepPoly A C D (invPhaseOfAngle θ)‖)
      (Finset.mem_powerset.mpr (Finset.erase_subset e₀ K))
  have hle2 : ‖bipartiteIndepPoly A C K (invPhaseOfAngle θ)‖ ≤ stdBipartiteIndepMax a c θ := by
    unfold stdBipartiteIndepMax maxBipartiteIndepNorm
    exact Finset.le_sup'
      (fun D => ‖bipartiteIndepPoly A C D (invPhaseOfAngle θ)‖)
      (Finset.mem_powerset.mpr subset_rfl)
  linarith

private theorem one_le_stdFullBipartiteIndepMax_of_pos {a c : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) (θ : ℝ) :
    (1 : ℝ) ≤ stdFullBipartiteIndepMax a c θ := by
  classical
  let A : Finset (Fin a) := Finset.univ
  let C : Finset (Fin c) := Finset.univ
  let K : Finset (Fin a × Fin c) := A ×ˢ C
  let e₀ : Fin a × Fin c := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let K' : Finset (Fin a × Fin c) := K.erase e₀
  have hfull : fullBipartiteIndepPoly A C K' (invPhaseOfAngle θ) = invPhaseOfAngle θ ^ 2 := by
    unfold fullBipartiteIndepPoly
    have hfil : ((A.powerset.erase ∅) ×ˢ (C.powerset.erase ∅)).filter
        (fun p => IsBipartiteIndepSet K' p.1 p.2) = {({e₀.1}, {e₀.2})} := by
      ext ⟨X, Y⟩
      simp only [A, C, Finset.mem_filter, Finset.mem_product, Finset.mem_erase, Finset.mem_powerset,
        Finset.subset_univ, and_true, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hXne, hYne⟩, hind⟩
        obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.mp hXne
        obtain ⟨y, hy⟩ := Finset.ne_empty_iff_nonempty.mp hYne
        have hxy : (x, y) = e₀ := by
          by_contra hne
          exact hind x hx y hy (Finset.mem_erase.mpr
            ⟨hne, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩)
        refine ⟨?_, ?_⟩
        · ext x'
          simp only [Finset.mem_singleton]
          refine ⟨fun hx' => ?_, fun h => h ▸ (congrArg Prod.fst hxy ▸ hx)⟩
          by_contra hne
          exact hind x' hx' y hy (Finset.mem_erase.mpr
            ⟨fun heq => hne (congrArg Prod.fst heq),
             Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩)
        · ext y'
          simp only [Finset.mem_singleton]
          refine ⟨fun hy' => ?_, fun h => h ▸ (congrArg Prod.snd hxy ▸ hy)⟩
          by_contra hne
          exact hind x hx y' hy' (Finset.mem_erase.mpr
            ⟨fun heq => hne (congrArg Prod.snd heq),
             Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩)
      · rintro ⟨rfl, rfl⟩
        refine ⟨⟨(Finset.singleton_nonempty _).ne_empty, (Finset.singleton_nonempty _).ne_empty⟩,
          fun x hx y hy hmem => ?_⟩
        rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at hmem
        exact (Finset.ne_of_mem_erase hmem) rfl
    rw [hfil, Finset.sum_singleton, Finset.card_singleton, Finset.card_singleton]
  have hle : ‖fullBipartiteIndepPoly A C K' (invPhaseOfAngle θ)‖ ≤ stdFullBipartiteIndepMax a c θ := by
    unfold stdFullBipartiteIndepMax maxFullBipartiteIndepNorm
    exact Finset.le_sup'
      (fun D => ‖fullBipartiteIndepPoly A C D (invPhaseOfAngle θ)‖)
      (Finset.mem_powerset.mpr (Finset.erase_subset e₀ K))
  rw [hfull, norm_pow, norm_invPhaseOfAngle, one_pow] at hle
  exact hle

private theorem choose_le_add_one_pow (b r N : ℕ) (hr : r ≤ N) :
    (b.choose r : ℝ) ≤ ((b : ℝ) + 1) ^ N := by
  have h1R : (b.choose r : ℝ) ≤ (b : ℝ) ^ r := by
    have hdiv : (b.choose r : ℝ) ≤ (b : ℝ) ^ r / (r.factorial : ℝ) :=
      Nat.choose_le_pow_div r b
    have hfac : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
    exact hdiv.trans (div_le_self (by positivity) hfac)
  calc
    (b.choose r : ℝ) ≤ (b : ℝ) ^ r := h1R
    _ ≤ ((b : ℝ) + 1) ^ r := pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) r
    _ ≤ ((b : ℝ) + 1) ^ N := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) b]) hr

theorem norm_stdLayeredOscillatingSum4D_le_maxIndepPoly (a c : ℕ)
    {maxK : ℕ} (hK : 3 ≤ maxK) (β : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ b : ℕ,
      ‖stdLayeredOscillatingSum4D a b c maxK β‖ ≤
        K * ((b : ℝ) + 1) ^ (3 * a * c) *
          stdBipartiteIndepMax a c (bd4CouplingAngle β) ^ b := by
  classical
  let θ := bd4CouplingAngle β
  let A : Finset (Fin a) := Finset.univ
  let C : Finset (Fin c) := Finset.univ
  let M := stdBipartiteIndepMax a c θ
  by_cases hac : a = 0 ∨ c = 0
  · refine ⟨1, by norm_num, fun b => ?_⟩
    rw [stdLayeredOscillatingSum4D_eq_indepPolyExpansion a b c hK β, norm_mul]
    have hunit : ‖Complex.exp (Complex.I * (θ : ℂ) * ((a + b + c : ℕ) : ℂ))‖ = 1 := by
      have heq : Complex.I * (θ : ℂ) * ((a + b + c : ℕ) : ℂ) =
          ((θ * ((a + b + c : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    rw [hunit, one_mul]
    have hemp : A ×ˢ C = ∅ := by
      rcases hac with rfl | rfl
      · simp [A]
      · simp [C]
    have hpow : (A ×ˢ C).powerset = {∅} := by rw [hemp]; simp
    have hM : M = ‖bipartiteIndepPoly A C ∅ (invPhaseOfAngle θ)‖ := by
      unfold M stdBipartiteIndepMax maxBipartiteIndepNorm
      refine le_antisymm ?_
        (Finset.le_sup' (f := fun D => ‖bipartiteIndepPoly A C D (invPhaseOfAngle θ)‖)
          (Finset.empty_mem_powerset _))
      refine Finset.sup'_le _ _ fun D hD => ?_
      have hDe : D = ∅ := Finset.mem_singleton.mp (hpow ▸ hD)
      rw [hDe]
    have hexp : bd4LayeredExpansion A C b θ =
        bipartiteIndepPoly A C ∅ (invPhaseOfAngle θ) ^ b := by
      unfold bd4LayeredExpansion
      rw [hpow, Finset.sum_singleton, Finset.card_empty, mul_zero, Nat.min_zero,
        Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
      have hc0 : bd4ExpansionCoeff A C ∅ 0 θ = 1 := by
        unfold bd4ExpansionCoeff activeTupleWeight
        simp
      rw [hc0, one_mul]
    rw [hexp, norm_pow, ← hM, one_mul]
    have h1 : (1 : ℝ) ≤ ((b : ℝ) + 1) ^ (3 * a * c) :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) b])
    have hMnn : 0 ≤ M ^ b := by
      rw [hM]; exact pow_nonneg (norm_nonneg _) b
    nlinarith
  · push Not at hac
    have hMpos : (1 : ℝ) / 2 ≤ M :=
      half_le_stdBipartiteIndepMax_of_pos (Nat.pos_of_ne_zero hac.1) (Nat.pos_of_ne_zero hac.2) θ
    let K : ℝ := (2 : ℝ) ^ (3 * a * c) *
      ∑ D ∈ (A ×ˢ C).powerset, ∑ r ∈ Finset.range (3 * D.card + 1),
        ‖bd4ExpansionCoeff A C D r θ‖
    refine ⟨K, by positivity, fun b => ?_⟩
    rw [stdLayeredOscillatingSum4D_eq_indepPolyExpansion a b c hK β, norm_mul]
    have hunit : ‖Complex.exp (Complex.I * (θ : ℂ) * ((a + b + c : ℕ) : ℂ))‖ = 1 := by
      have heq : Complex.I * (θ : ℂ) * ((a + b + c : ℕ) : ℂ) =
          ((θ * ((a + b + c : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    rw [hunit, one_mul]
    unfold bd4LayeredExpansion
    calc
      ‖∑ D ∈ (A ×ˢ C).powerset, ∑ r ∈ Finset.range (min b (3 * D.card) + 1),
          (b.choose r : ℂ) * bd4ExpansionCoeff A C D r θ *
            bipartiteIndepPoly A C D (invPhaseOfAngle θ) ^ (b - r)‖
        ≤ ∑ D ∈ (A ×ˢ C).powerset, ‖∑ r ∈ Finset.range (min b (3 * D.card) + 1),
            (b.choose r : ℂ) * bd4ExpansionCoeff A C D r θ *
              bipartiteIndepPoly A C D (invPhaseOfAngle θ) ^ (b - r)‖ := norm_sum_le _ _
      _ ≤ ∑ D ∈ (A ×ˢ C).powerset, ∑ r ∈ Finset.range (min b (3 * D.card) + 1),
            ‖(b.choose r : ℂ) * bd4ExpansionCoeff A C D r θ *
              bipartiteIndepPoly A C D (invPhaseOfAngle θ) ^ (b - r)‖ :=
          Finset.sum_le_sum fun D _ => norm_sum_le _ _
      _ ≤ ∑ D ∈ (A ×ˢ C).powerset, ∑ r ∈ Finset.range (3 * D.card + 1),
            ((2 : ℝ) ^ (3 * a * c) * ‖bd4ExpansionCoeff A C D r θ‖) *
              (((b : ℝ) + 1) ^ (3 * a * c) * M ^ b) := by
          refine Finset.sum_le_sum fun D hD => ?_
          have hDcard : D.card ≤ a * c := by
            have := Finset.card_le_card (Finset.mem_powerset.mp hD)
            simpa [A, C, Finset.card_product, Fintype.card_fin] using this
          have hleM : ‖bipartiteIndepPoly A C D (invPhaseOfAngle θ)‖ ≤ M :=
            Finset.le_sup' (fun D' => ‖bipartiteIndepPoly A C D' (invPhaseOfAngle θ)‖) hD
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.succ_le_succ (min_le_right b (3 * D.card))))
            (fun r _ _ => by positivity) |>.trans' ?_
          refine Finset.sum_le_sum fun r hr => ?_
          have hrb : r ≤ b := by have := Finset.mem_range.mp hr; omega
          have hrD : r ≤ 3 * D.card := by have := Finset.mem_range.mp hr; omega
          have hr3 : r ≤ 3 * a * c := by nlinarith [hrD, hDcard]
          rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
          have hpow1 : ‖bipartiteIndepPoly A C D (invPhaseOfAngle θ)‖ ^ (b - r) ≤ M ^ (b - r) :=
            pow_le_pow_left₀ (norm_nonneg _) hleM (b - r)
          have hpow2 : M ^ (b - r) ≤ (2 : ℝ) ^ (3 * a * c) * M ^ b := by
            have hMr : (1 : ℝ) ≤ (2 : ℝ) ^ r * M ^ r := by
              rw [← mul_pow]
              exact one_le_pow₀ (by linarith)
            have hMbr : M ^ (b - r) * M ^ r = M ^ b := by
              rw [← pow_add, Nat.sub_add_cancel hrb]
            have h2r : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ (3 * a * c) :=
              pow_le_pow_right₀ (by norm_num) hr3
            calc
              M ^ (b - r) = M ^ (b - r) * 1 := (mul_one _).symm
              _ ≤ M ^ (b - r) * ((2 : ℝ) ^ r * M ^ r) :=
                  mul_le_mul_of_nonneg_left hMr (by positivity)
              _ = (2 : ℝ) ^ r * (M ^ (b - r) * M ^ r) := by ring
              _ = (2 : ℝ) ^ r * M ^ b := by rw [hMbr]
              _ ≤ (2 : ℝ) ^ (3 * a * c) * M ^ b :=
                  mul_le_mul_of_nonneg_right h2r (by positivity)
          have hch := choose_le_add_one_pow b r (3 * a * c) hr3
          have h1 : (b.choose r : ℝ) * ‖bd4ExpansionCoeff A C D r θ‖ *
              ‖bipartiteIndepPoly A C D (invPhaseOfAngle θ)‖ ^ (b - r) ≤
              ((b : ℝ) + 1) ^ (3 * a * c) * ‖bd4ExpansionCoeff A C D r θ‖ *
              ((2 : ℝ) ^ (3 * a * c) * M ^ b) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_right hch (norm_nonneg _))
              (hpow1.trans hpow2) (by positivity) (by positivity)
          linarith
      _ = K * ((b : ℝ) + 1) ^ (3 * a * c) * M ^ b := by
          dsimp only [K]
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
          ring

theorem norm_stdFullLayeredOscillatingSum4D_le_maxIndepPoly (a c : ℕ)
    {maxK : ℕ} (hK : 3 ≤ maxK) (β : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ b : ℕ,
      ‖stdFullLayeredOscillatingSum4D a b c maxK β‖ ≤
        K * ((b : ℝ) + 1) ^ (3 * a * c) *
          stdFullBipartiteIndepMax a c (bd4CouplingAngle β) ^ b := by
  classical
  let θ := bd4CouplingAngle β
  let A : Finset (Fin a) := Finset.univ
  let C : Finset (Fin c) := Finset.univ
  let M := stdFullBipartiteIndepMax a c θ
  have hMnn : 0 ≤ M := by
    unfold M stdFullBipartiteIndepMax maxFullBipartiteIndepNorm
    exact le_trans (norm_nonneg _)
      (Finset.le_sup' (fun D => ‖fullBipartiteIndepPoly A C D (invPhaseOfAngle θ)‖)
        (Finset.empty_mem_powerset _))
  by_cases hac : a = 0 ∨ c = 0
  · refine ⟨0, le_rfl, fun b => ?_⟩
    rw [zero_mul, zero_mul]
    have hemp : fullLayeredOrdersFinset (stdBotLayer a b c) (stdMidLayer a b c) (stdTopLayer a b c)
        (stdLayers_disjoint a b c).1 (stdLayers_disjoint a b c).2.1 (stdLayers_disjoint a b c).2.2 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro P hP
      obtain ⟨R, S, hfull, -⟩ := (Finset.mem_filter.mp hP).2
      obtain ⟨v, hv⟩ := hfull.2.1
      rcases hac with rfl | rfl
      · obtain ⟨x, hx, -⟩ := hfull.2.2.1 v hv
        have hcard := (stdLayers_card 0 b c).1
        exact Finset.notMem_empty x (Finset.card_eq_zero.mp hcard ▸ hx)
      · obtain ⟨y, hy, -⟩ := hfull.2.2.2 v hv
        have hcard := (stdLayers_card a b 0).2.2.1
        exact Finset.notMem_empty y (Finset.card_eq_zero.mp hcard ▸ hy)
    unfold stdFullLayeredOscillatingSum4D fullLayeredOscillatingSum4D
    rw [hemp, Finset.sum_empty, norm_zero]
  · push Not at hac
    have hM1 : (1 : ℝ) ≤ M :=
      one_le_stdFullBipartiteIndepMax_of_pos (Nat.pos_of_ne_zero hac.1) (Nat.pos_of_ne_zero hac.2) θ
    let K : ℝ := ∑ D ∈ (A ×ˢ C).powerset, ∑ r ∈ Finset.range (3 * D.card + 1),
      ‖bd4ExpansionCoeff A C D r θ‖
    refine ⟨K, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _, fun b => ?_⟩
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · have hemp : fullLayeredOrdersFinset (stdBotLayer a 0 c) (stdMidLayer a 0 c) (stdTopLayer a 0 c)
          (stdLayers_disjoint a 0 c).1 (stdLayers_disjoint a 0 c).2.1 (stdLayers_disjoint a 0 c).2.2 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro P hP
        obtain ⟨_, _, hfull, -⟩ := (Finset.mem_filter.mp hP).2
        obtain ⟨v, hv⟩ := hfull.2.1
        have hcard := (stdLayers_card a 0 c).2.1
        exact Finset.notMem_empty v (Finset.card_eq_zero.mp hcard ▸ hv)
      unfold stdFullLayeredOscillatingSum4D fullLayeredOscillatingSum4D
      rw [hemp, Finset.sum_empty, norm_zero]
      have hKnn : 0 ≤ K := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
      positivity
    · rw [stdFullLayeredOscillatingSum4D_eq_indepPolyExpansion a hb c hK β, norm_mul]
      have hunit : ‖Complex.exp (Complex.I * (θ : ℂ) * ((a + b + c : ℕ) : ℂ))‖ = 1 := by
        have heq : Complex.I * (θ : ℂ) * ((a + b + c : ℕ) : ℂ) =
            ((θ * ((a + b + c : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [heq, Complex.norm_exp_ofReal_mul_I]
      rw [hunit, one_mul]
      unfold bd4FullLayeredExpansion
      calc
        ‖∑ D ∈ (A ×ˢ C).powerset, ∑ r ∈ Finset.range (min b (3 * D.card) + 1),
            (b.choose r : ℂ) * bd4ExpansionCoeff A C D r θ *
              fullBipartiteIndepPoly A C D (invPhaseOfAngle θ) ^ (b - r)‖
          ≤ ∑ D ∈ (A ×ˢ C).powerset, ∑ r ∈ Finset.range (min b (3 * D.card) + 1),
              ‖(b.choose r : ℂ) * bd4ExpansionCoeff A C D r θ *
                fullBipartiteIndepPoly A C D (invPhaseOfAngle θ) ^ (b - r)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun D _ => norm_sum_le _ _)
        _ ≤ ∑ D ∈ (A ×ˢ C).powerset, ∑ r ∈ Finset.range (3 * D.card + 1),
              ‖bd4ExpansionCoeff A C D r θ‖ * (((b : ℝ) + 1) ^ (3 * a * c) * M ^ b) := by
            refine Finset.sum_le_sum fun D hD => ?_
            have hDcard : D.card ≤ a * c := by
              have := Finset.card_le_card (Finset.mem_powerset.mp hD)
              simpa [A, C, Finset.card_product, Fintype.card_fin] using this
            have hleM : ‖fullBipartiteIndepPoly A C D (invPhaseOfAngle θ)‖ ≤ M :=
              Finset.le_sup' (fun D' => ‖fullBipartiteIndepPoly A C D' (invPhaseOfAngle θ)‖) hD
            refine Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (Nat.succ_le_succ (min_le_right b (3 * D.card))))
              (fun r _ _ => by positivity) |>.trans' ?_
            refine Finset.sum_le_sum fun r hr => ?_
            have hrD : r ≤ 3 * D.card := by have := Finset.mem_range.mp hr; omega
            have hr3 : r ≤ 3 * a * c := by nlinarith [hrD, hDcard]
            rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
            have hpow : ‖fullBipartiteIndepPoly A C D (invPhaseOfAngle θ)‖ ^ (b - r) ≤ M ^ b :=
              (pow_le_pow_left₀ (norm_nonneg _) hleM (b - r)).trans
                (pow_le_pow_right₀ hM1 (Nat.sub_le b r))
            have hch := choose_le_add_one_pow b r (3 * a * c) hr3
            have h1 : (b.choose r : ℝ) * ‖bd4ExpansionCoeff A C D r θ‖ *
                ‖fullBipartiteIndepPoly A C D (invPhaseOfAngle θ)‖ ^ (b - r) ≤
                ((b : ℝ) + 1) ^ (3 * a * c) * ‖bd4ExpansionCoeff A C D r θ‖ * M ^ b :=
              mul_le_mul (mul_le_mul_of_nonneg_right hch (norm_nonneg _)) hpow
                (by positivity) (by positivity)
            linarith
        _ = K * ((b : ℝ) + 1) ^ (3 * a * c) * M ^ b := by
            dsimp only [K]
            simp_rw [← Finset.sum_mul]
            ring

private theorem nat_choose_ge_pow_div (d b : ℕ) (hb : 2 * d ≤ b) (hb1 : 1 ≤ b) :
    ((b : ℝ) + 1) ^ d / ((4 : ℝ) ^ d * (d.factorial : ℝ)) ≤ (b.choose d : ℝ) := by
  have hprod_aux : ∀ k : ℕ, 2 * k ≤ b → (b + 1) ^ k ≤ 4 ^ k * b.descFactorial k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      rw [pow_succ, pow_succ, Nat.descFactorial_succ]
      have hstep : b + 1 ≤ 4 * (b - k) := by omega
      calc (b + 1) ^ k * (b + 1)
          ≤ (4 ^ k * b.descFactorial k) * (4 * (b - k)) := Nat.mul_le_mul ih' hstep
        _ = 4 ^ k * 4 * ((b - k) * b.descFactorial k) := by ring
  have hprod : (b + 1) ^ d ≤ 4 ^ d * b.descFactorial d := hprod_aux d hb
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hprod
  have hR : ((b : ℝ) + 1) ^ d ≤ ((4 : ℝ) ^ d * (d.factorial : ℝ)) * (b.choose d : ℝ) := by
    have hcast : (((b + 1) ^ d : ℕ) : ℝ) ≤ ((4 ^ d * (d.factorial * b.choose d) : ℕ) : ℝ) := by
      exact_mod_cast hprod
    push_cast at hcast
    linarith
  have hpos : (0 : ℝ) < (4 : ℝ) ^ d * (d.factorial : ℝ) := by
    have hf : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
    positivity
  exact (div_le_iff₀' hpos).mpr hR

private theorem tendsto_add_one_pow_mul_pow_zero (D : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (fun b : ℕ => ((b : ℝ) + 1) ^ D * q ^ b) atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hq0 with rfl | hqpos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with b hb
    rw [zero_pow (by omega), mul_zero]
  · let δ : ℝ := (1 - q) / q
    have hδ : 0 < δ := div_pos (by linarith) hqpos
    have hinv : q⁻¹ = 1 + δ := by
      dsimp only [δ]
      field_simp
      ring
    let C : ℝ := (4 : ℝ) ^ (D + 1) * ((D + 1).factorial : ℝ) / δ ^ (D + 1)
    have hCpos : 0 < C := by
      have hf : (0 : ℝ) < ((D + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (D + 1)
      positivity
    have hzero : Tendsto (fun b : ℕ => C / ((b : ℝ) + 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun b : ℕ => ((b : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [div_eq_mul_inv] using h1.const_mul C
    refine squeeze_zero' (Eventually.of_forall fun b => by positivity) ?_ hzero
    filter_upwards [eventually_ge_atTop (max (2 * (D + 1)) 1)] with b hb
    have hbD : 2 * (D + 1) ≤ b := le_trans (le_max_left _ _) hb
    have hb1 : 1 ≤ b := le_trans (le_max_right _ _) hb
    have hDle : D + 1 ≤ b := by omega
    have hbin : (b.choose (D + 1) : ℝ) * δ ^ (D + 1) ≤ (1 + δ) ^ b := by
      have hexp : (δ + 1) ^ b = ∑ k ∈ Finset.range (b + 1), δ ^ k * 1 ^ (b - k) * (b.choose k : ℝ) :=
        add_pow δ 1 b
      rw [add_comm (1 : ℝ) δ, hexp]
      have hmem : D + 1 ∈ Finset.range (b + 1) := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum (f := fun k => δ ^ k * 1 ^ (b - k) * (b.choose k : ℝ))
        (fun k _ => by positivity) hmem
      simpa [one_pow, mul_one, mul_comm] using hle
    have hch := nat_choose_ge_pow_div (D + 1) b hbD hb1
    have hlow : ((b : ℝ) + 1) ^ (D + 1) / C ≤ q⁻¹ ^ b := by
      rw [hinv]
      have h1 : ((b : ℝ) + 1) ^ (D + 1) / C =
          ((b : ℝ) + 1) ^ (D + 1) / ((4 : ℝ) ^ (D + 1) * ((D + 1).factorial : ℝ)) * δ ^ (D + 1) := by
        dsimp only [C]
        field_simp
      rw [h1]
      exact (mul_le_mul_of_nonneg_right hch (by positivity)).trans hbin
    have hqbpos : 0 < q ^ b := pow_pos hqpos b
    have hlow2 : ((b : ℝ) + 1) ^ (D + 1) * q ^ b ≤ C := by
      rw [inv_pow] at hlow
      have hmul := mul_le_mul_of_nonneg_right hlow (le_of_lt hqbpos)
      rw [inv_mul_cancel₀ (ne_of_gt hqbpos), div_mul_eq_mul_div] at hmul
      linarith [(div_le_iff₀ hCpos).mp hmul]
    have hbpos : (0 : ℝ) < (b : ℝ) + 1 := by positivity
    rw [le_div_iff₀ hbpos]
    calc
      ((b : ℝ) + 1) ^ D * q ^ b * ((b : ℝ) + 1) = ((b : ℝ) + 1) ^ (D + 1) * q ^ b := by
        rw [pow_succ]; ring
      _ ≤ C := hlow2

private theorem tendsto_pos_const_rpow_inv {c : ℝ} (hc : 0 < c) :
    Tendsto (fun b : ℕ => c ^ ((1 : ℝ) / ((b + 1 : ℕ) : ℝ))) atTop (𝓝 1) := by
  have hinv : Tendsto (fun b : ℕ => ((1 : ℝ) / ((b + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    refine h.congr fun b => ?_
    simp [one_div]
  have h1 : Tendsto (fun b : ℕ => Real.log c * ((1 : ℝ) / ((b + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    simpa using hinv.const_mul (Real.log c)
  have hexp : Tendsto (fun b : ℕ => Real.exp (Real.log c * ((1 : ℝ) / ((b + 1 : ℕ) : ℝ)))) atTop (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto 0).comp h1
    rw [Real.exp_zero] at h
    exact h
  refine hexp.congr fun b => ?_
  rw [Real.rpow_def_of_pos hc]

private theorem tendsto_add_one_rpow_inv :
    Tendsto (fun b : ℕ => (((b + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / ((b + 1 : ℕ) : ℝ))) atTop (𝓝 1) := by
  have hhi : Tendsto (fun b : ℕ => (1 : ℝ) + Real.sqrt (2 / ((b + 1 : ℕ) : ℝ))) atTop (𝓝 1) := by
    have hinv : Tendsto (fun b : ℕ => (((b + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
      have h := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      refine h.congr fun b => ?_
      simp
    have h0 : Tendsto (fun b : ℕ => (2 : ℝ) / ((b + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hinv.const_mul 2
    have hsq : Tendsto (fun b : ℕ => Real.sqrt (2 / ((b + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp h0
      rw [Real.sqrt_zero] at h
      exact h
    simpa using tendsto_const_nhds.add hsq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
    (Eventually.of_forall fun b => Real.one_le_rpow (by exact_mod_cast Nat.succ_pos b) (by positivity)) ?_
  filter_upwards [eventually_ge_atTop 1] with b hb
  let n : ℕ := b + 1
  have hn2 : 2 ≤ n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  let x : ℝ := Real.sqrt (2 / (n : ℝ))
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hpow : (n : ℝ) ≤ (1 + x) ^ n := by
    have hexp : (x + 1) ^ n = ∑ k ∈ Finset.range (n + 1), x ^ k * 1 ^ (n - k) * (n.choose k : ℝ) :=
      add_pow x 1 n
    have hsub : ({0, 2} : Finset ℕ) ⊆ Finset.range (n + 1) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
    have hle : ∑ k ∈ ({0, 2} : Finset ℕ), x ^ k * 1 ^ (n - k) * (n.choose k : ℝ) ≤ (1 + x) ^ n := by
      rw [add_comm, hexp]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => by positivity
    rw [Finset.sum_pair (by decide)] at hle
    have hch2 : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      have hnat : n.choose 2 * 2 = n * (n - 1) := by
        have h := Nat.choose_two_right n
        have hdiv : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
        rw [h, Nat.div_mul_cancel hdiv]
      have hR : (n.choose 2 : ℝ) * 2 = (n : ℝ) * ((n : ℝ) - 1) := by
        have hcast : ((n.choose 2 * 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
        have h1n : (1 : ℕ) ≤ n := by omega
        push_cast [Nat.cast_sub h1n] at hcast
        exact hcast
      linarith
    have hxsq : x ^ 2 = 2 / (n : ℝ) := Real.sq_sqrt (by positivity)
    have hval : x ^ 0 * 1 ^ (n - 0) * (n.choose 0 : ℝ) + x ^ 2 * 1 ^ (n - 2) * (n.choose 2 : ℝ) = (n : ℝ) := by
      simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
      rw [hxsq, hch2]
      field_simp
      ring
    linarith
  have hrpow := Real.rpow_le_rpow (le_of_lt hnR) hpow (show (0 : ℝ) ≤ (1 : ℝ) / (n : ℝ) by positivity)
  have hrhs : ((1 + x) ^ n) ^ ((1 : ℝ) / (n : ℝ)) = 1 + x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), mul_one_div_cancel (ne_of_gt hnR),
      Real.rpow_one]
  exact hrpow.trans_eq hrhs

private theorem tendsto_rpow_inv_of_dominant_term
    (f : ℕ → ℂ) {M : ℝ} (hM : 0 < M) {lam A : ℂ} (hlam : ‖lam‖ = M) (hA : A ≠ 0)
    (d : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hrM : r < M) (Dmax : ℕ) {C1 C2 : ℝ}
    (hbound : ∀ᶠ b : ℕ in atTop, d ≤ b ∧
      ‖f b - A * (b.choose d : ℂ) * lam ^ (b - d)‖ ≤
        (if d = 0 then 0 else C1 * ((b : ℝ) + 1) ^ (d - 1) * M ^ b) +
          C2 * ((b : ℝ) + 1) ^ Dmax * r ^ b) :
    Tendsto (fun b : ℕ => ‖f (b + 1)‖ ^ ((1 : ℝ) / ((b + 1 : ℕ) : ℝ))) atTop (𝓝 M) ∧
    (1 ≤ d → ∀ᶠ b : ℕ in atTop, M ^ b ≤ ‖f b‖) ∧
    (1 < M → Tendsto (fun b : ℕ => ‖f b‖) atTop atTop) := by
  let cDom : ℝ := ‖A‖ / ((4 : ℝ) ^ d * (d.factorial : ℝ) * M ^ d)
  have hcDom : 0 < cDom := by
    have hApos : 0 < ‖A‖ := norm_pos_iff.mpr hA
    have hf : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
    positivity
  let cHi : ℝ := ‖A‖ / M ^ d + cDom / 2
  have hcHi : 0 < cHi := by positivity
  have h1_ev : ∀ᶠ b : ℕ in atTop,
      (if d = 0 then 0 else C1 * ((b : ℝ) + 1) ^ (d - 1) * M ^ b) ≤
        (cDom / 4) * ((b : ℝ) + 1) ^ d * M ^ b := by
    by_cases hd : d = 0
    · refine Eventually.of_forall fun b => ?_
      rw [ite_eq_left hd]
      positivity
    · have h0 : Tendsto (fun b : ℕ => C1 / ((b : ℝ) + 1)) atTop (𝓝 0) := by
        have hinv : Tendsto (fun b : ℕ => ((b : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [div_eq_mul_inv] using hinv.const_mul C1
      filter_upwards [h0.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < cDom / 4))] with b hb
      rw [ite_eq_right hd]
      have hbpos : (0 : ℝ) < (b : ℝ) + 1 := by positivity
      have hC1le : C1 ≤ (cDom / 4) * ((b : ℝ) + 1) := (div_le_iff₀ hbpos).mp (le_of_lt hb)
      have hpow : ((b : ℝ) + 1) ^ d = ((b : ℝ) + 1) * ((b : ℝ) + 1) ^ (d - 1) := by
        have h1d : 1 ≤ d := Nat.pos_of_ne_zero hd
        conv_lhs => rw [← Nat.sub_add_cancel h1d, pow_succ']
      rw [hpow]
      have hnn : 0 ≤ ((b : ℝ) + 1) ^ (d - 1) * M ^ b := by positivity
      have hmul := mul_le_mul_of_nonneg_right hC1le hnn
      linarith only [hmul]
  have h2_ev : ∀ᶠ b : ℕ in atTop,
      C2 * ((b : ℝ) + 1) ^ Dmax * r ^ b ≤ (cDom / 4) * ((b : ℝ) + 1) ^ d * M ^ b := by
    have hq0 : 0 ≤ r / M := div_nonneg hr0 (le_of_lt hM)
    have hq1 : r / M < 1 := (div_lt_one hM).mpr hrM
    have h0 := (tendsto_add_one_pow_mul_pow_zero Dmax hq0 hq1).const_mul C2
    rw [mul_zero] at h0
    filter_upwards [h0.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < cDom / 4))] with b hb
    have hMb : 0 < M ^ b := pow_pos hM b
    have h1 : C2 * ((b : ℝ) + 1) ^ Dmax * r ^ b =
        (C2 * (((b : ℝ) + 1) ^ Dmax * (r / M) ^ b)) * M ^ b := by
      rw [div_pow]
      field_simp
    rw [h1]
    have hge1 : (1 : ℝ) ≤ ((b : ℝ) + 1) ^ d :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) b])
    have hstep1 : C2 * (((b : ℝ) + 1) ^ Dmax * (r / M) ^ b) ≤ (cDom / 4) * ((b : ℝ) + 1) ^ d := by
      nlinarith
    exact mul_le_mul_of_nonneg_right hstep1 (le_of_lt hMb)
  have hsand : ∀ᶠ b : ℕ in atTop,
      (cDom / 2) * ((b : ℝ) + 1) ^ d * M ^ b ≤ ‖f b‖ ∧
      ‖f b‖ ≤ cHi * ((b : ℝ) + 1) ^ d * M ^ b := by
    filter_upwards [hbound, h1_ev, h2_ev, eventually_ge_atTop (max (2 * d) 1)] with b hb h1 h2 hbl
    have hbd : d ≤ b := hb.1
    have hb2d : 2 * d ≤ b := le_trans (le_max_left _ _) hbl
    have hb1 : 1 ≤ b := le_trans (le_max_right _ _) hbl
    have hdom_norm : ‖A * (b.choose d : ℂ) * lam ^ (b - d)‖ =
        (‖A‖ / M ^ d) * (b.choose d : ℝ) * M ^ b := by
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, hlam]
      have hMpow : M ^ (b - d) * M ^ d = M ^ b := by rw [← pow_add, Nat.sub_add_cancel hbd]
      have hMd : M ^ d ≠ 0 := ne_of_gt (pow_pos hM d)
      field_simp [hMd]
      rw [mul_assoc, hMpow]
    have hdom_lo : cDom * ((b : ℝ) + 1) ^ d * M ^ b ≤ ‖A * (b.choose d : ℂ) * lam ^ (b - d)‖ := by
      rw [hdom_norm]
      have hch := nat_choose_ge_pow_div d b hb2d hb1
      have hEq : cDom * ((b : ℝ) + 1) ^ d * M ^ b =
          (‖A‖ / M ^ d) * (((b : ℝ) + 1) ^ d / ((4 : ℝ) ^ d * (d.factorial : ℝ))) * M ^ b := by
        dsimp only [cDom]; field_simp
      rw [hEq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hch (by positivity)) (by positivity)
    have hdom_hi : ‖A * (b.choose d : ℂ) * lam ^ (b - d)‖ ≤ (‖A‖ / M ^ d) * ((b : ℝ) + 1) ^ d * M ^ b := by
      rw [hdom_norm]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (choose_le_add_one_pow b d d le_rfl) (by positivity))
        (by positivity)
    have herr : ‖f b - A * (b.choose d : ℂ) * lam ^ (b - d)‖ ≤
        (cDom / 2) * ((b : ℝ) + 1) ^ d * M ^ b := by
      linarith [hb.2, h1, h2]
    have hrev := norm_sub_norm_le (A * (b.choose d : ℂ) * lam ^ (b - d)) (f b)
    rw [norm_sub_rev] at hrev
    have htri := norm_add_le (A * (b.choose d : ℂ) * lam ^ (b - d))
      (f b - A * (b.choose d : ℂ) * lam ^ (b - d))
    rw [add_sub_cancel] at htri
    refine ⟨by linarith, ?_⟩
    dsimp only [cHi]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have hlo_t : Tendsto (fun b : ℕ =>
        ((cDom / 2) * (((b + 1 : ℕ) : ℝ) + 1) ^ d * M ^ (b + 1)) ^ ((1 : ℝ) / ((b + 1 : ℕ) : ℝ)))
        atTop (𝓝 M) := by
      have h1 := tendsto_pos_const_rpow_inv (by linarith : 0 < cDom / 2)
      have h2 : Tendsto (fun b : ℕ =>
          ((((b + 1 : ℕ) : ℝ) + 1) ^ ((1 : ℝ) / ((b + 1 : ℕ) : ℝ))) ^ d) atTop (𝓝 1) := by
        have hbase : Tendsto (fun b : ℕ =>
            (((b + 1 : ℕ) : ℝ) + 1) ^ ((1 : ℝ) / ((b + 1 : ℕ) : ℝ))) atTop (𝓝 1) := by
          have hlo' : ∀ b : ℕ, (1 : ℝ) ≤ (((b + 1 : ℕ) : ℝ) + 1) ^ ((1 : ℝ) / ((b + 1 : ℕ) : ℝ)) :=
            fun b => Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) b]) (by positivity)
          have hhi' : ∀ b : ℕ, (((b + 1 : ℕ) : ℝ) + 1) ^ ((1 : ℝ) / ((b + 1 : ℕ) : ℝ)) ≤
              (2 : ℝ) ^ ((1 : ℝ) / ((b + 1 : ℕ) : ℝ)) *
                (((b + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / ((b + 1 : ℕ) : ℝ)) := fun b => by
            rw [← Real.mul_rpow (by norm_num) (by positivity)]
            refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
            push_cast; linarith
          have ht2 : Tendsto (fun b : ℕ =>
              (2 : ℝ) ^ ((1 : ℝ) / ((b + 1 : ℕ) : ℝ)) *
                (((b + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / ((b + 1 : ℕ) : ℝ))) atTop (𝓝 1) := by
            simpa using (tendsto_pos_const_rpow_inv (by norm_num : (0 : ℝ) < 2)).mul
              tendsto_add_one_rpow_inv
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht2
            (Eventually.of_forall hlo') (Eventually.of_forall hhi')
        simpa [one_pow] using hbase.pow d
      have hprod : Tendsto (fun b : ℕ =>
          (cDom / 2) ^ ((1 : ℝ) / ((b + 1 : ℕ) : ℝ)) *
          (((((b + 1 : ℕ) : ℝ) + 1) ^ ((1 : ℝ) / ((b + 1 : ℕ) : ℝ))) ^ d) * M) atTop (𝓝 M) := by
        simpa using (h1.mul h2).mul_const M
      refine hprod.congr fun b => ?_
      have hn : ((b + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (((b + 1 : ℕ) : ℝ) + 1) d,
        ← Real.rpow_mul (by positivity), ← Real.rpow_natCast M (b + 1),
        ← Real.rpow_mul (le_of_lt hM), mul_one_div_cancel hn, Real.rpow_one,
        ← Real.rpow_natCast _ d, ← Real.rpow_mul (by positivity),
        mul_comm ((1 : ℝ) / ((b + 1 : ℕ) : ℝ)) (d : ℝ)]
    have hhi_t : Tendsto (fun b : ℕ =>
        (cHi * (((b + 1 : ℕ) : ℝ) + 1) ^ d * M ^ (b + 1)) ^ ((1 : ℝ) / ((b + 1 : ℕ) : ℝ)))
        atTop (𝓝 M) := by
      have h1 := tendsto_pos_const_rpow_inv hcHi
      have h2 : Tendsto (fun b : ℕ =>
          ((((b + 1 : ℕ) : ℝ) + 1) ^ ((1 : ℝ) / ((b + 1 : ℕ) : ℝ))) ^ d) atTop (𝓝 1) := by
        have hbase : Tendsto (fun b : ℕ =>
            (((b + 1 : ℕ) : ℝ) + 1) ^ ((1 : ℝ) / ((b + 1 : ℕ) : ℝ))) atTop (𝓝 1) := by
          have hlo' : ∀ b : ℕ, (1 : ℝ) ≤ (((b + 1 : ℕ) : ℝ) + 1) ^ ((1 : ℝ) / ((b + 1 : ℕ) : ℝ)) :=
            fun b => Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) b]) (by positivity)
          have hhi' : ∀ b : ℕ, (((b + 1 : ℕ) : ℝ) + 1) ^ ((1 : ℝ) / ((b + 1 : ℕ) : ℝ)) ≤
              (2 : ℝ) ^ ((1 : ℝ) / ((b + 1 : ℕ) : ℝ)) *
                (((b + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / ((b + 1 : ℕ) : ℝ)) := fun b => by
            rw [← Real.mul_rpow (by norm_num) (by positivity)]
            refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
            push_cast; linarith
          have ht2 : Tendsto (fun b : ℕ =>
              (2 : ℝ) ^ ((1 : ℝ) / ((b + 1 : ℕ) : ℝ)) *
                (((b + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / ((b + 1 : ℕ) : ℝ))) atTop (𝓝 1) := by
            simpa using (tendsto_pos_const_rpow_inv (by norm_num : (0 : ℝ) < 2)).mul
              tendsto_add_one_rpow_inv
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht2
            (Eventually.of_forall hlo') (Eventually.of_forall hhi')
        simpa [one_pow] using hbase.pow d
      have hprod : Tendsto (fun b : ℕ =>
          cHi ^ ((1 : ℝ) / ((b + 1 : ℕ) : ℝ)) *
          (((((b + 1 : ℕ) : ℝ) + 1) ^ ((1 : ℝ) / ((b + 1 : ℕ) : ℝ))) ^ d) * M) atTop (𝓝 M) := by
        simpa using (h1.mul h2).mul_const M
      refine hprod.congr fun b => ?_
      have hn : ((b + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (((b + 1 : ℕ) : ℝ) + 1) d,
        ← Real.rpow_mul (by positivity), ← Real.rpow_natCast M (b + 1),
        ← Real.rpow_mul (le_of_lt hM), mul_one_div_cancel hn, Real.rpow_one,
        ← Real.rpow_natCast _ d, ← Real.rpow_mul (by positivity),
        mul_comm ((1 : ℝ) / ((b + 1 : ℕ) : ℝ)) (d : ℝ)]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t ?_ ?_
    · filter_upwards [(tendsto_add_atTop_nat 1).eventually hsand] with b hb
      exact Real.rpow_le_rpow (by positivity) hb.1 (by positivity)
    · filter_upwards [(tendsto_add_atTop_nat 1).eventually hsand] with b hb
      exact Real.rpow_le_rpow (norm_nonneg _) hb.2 (by positivity)
  · intro hd1
    have hgt : ∀ᶠ b : ℕ in atTop, (1 : ℝ) ≤ (cDom / 2) * ((b : ℝ) + 1) ^ d := by
      have ht : Tendsto (fun b : ℕ => (cDom / 2) * ((b : ℝ) + 1)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by linarith)
      filter_upwards [ht.eventually_ge_atTop 1] with b hb
      have hpow : ((b : ℝ) + 1) ≤ ((b : ℝ) + 1) ^ d := by
        simpa [pow_one] using pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) b]) hd1
      nlinarith
    filter_upwards [hsand, hgt] with b hb hg
    have hMb : 0 ≤ M ^ b := by positivity
    nlinarith [hb.1]
  · intro hM1
    have ht : Tendsto (fun b : ℕ => (cDom / 2) * M ^ b) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hM1).const_mul_atTop (by linarith)
    refine tendsto_atTop_mono' atTop ?_ ht
    filter_upwards [hsand] with b hb
    have hge1 : (1 : ℝ) ≤ ((b : ℝ) + 1) ^ d :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) b])
    have hMb : 0 ≤ M ^ b := by positivity
    have hstep : (cDom / 2) * M ^ b ≤ (cDom / 2) * ((b : ℝ) + 1) ^ d * M ^ b :=
      mul_le_mul_of_nonneg_right (by nlinarith) hMb
    exact hstep.trans hb.1

private theorem bd4CouplingAngle_pi :
    bd4CouplingAngle (Real.pi * Real.sqrt 6 / 4) = Real.pi := by
  unfold bd4CouplingAngle TwoLayerSuppression.bdCoeff4
  have hsq : Real.sqrt 6 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [hsq]

private theorem invPhaseOfAngle_pi : invPhaseOfAngle Real.pi = -1 := by
  rw [invPhaseOfAngle_eq_cos_sub_sin, Real.cos_pi, Real.sin_pi]
  simp

private theorem phaseOfAngle_pi : phaseOfAngle Real.pi = -1 := by
  unfold phaseOfAngle
  rw [mul_comm, Complex.exp_pi_mul_I]

private theorem bd4Delta_pi (k : ℕ) : bd4Delta Real.pi k = if k ≤ 1 then -2 else 0 := by
  have hexp_int : ∀ m : ℤ, Complex.exp (Complex.I * (Real.pi : ℂ) * (m : ℂ)) = (-1 : ℂ) ^ m := by
    intro m
    rw [show Complex.I * (Real.pi : ℂ) * (m : ℂ) = (m : ℂ) * ((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_intCast_mul, Complex.exp_pi_mul_I]
  unfold bd4Delta
  rw [hexp_int]
  match k with
  | 0 => change (-1 : ℂ) ^ (-1 : ℤ) - 1 = _; norm_num
  | 1 => change (-1 : ℂ) ^ (9 : ℤ) - 1 = _; norm_num
  | 2 => change (-1 : ℂ) ^ (-16 : ℤ) - 1 = _; norm_num
  | 3 => change (-1 : ℂ) ^ (8 : ℤ) - 1 = _; norm_num
  | k + 4 =>
    have hnot : ¬ k + 4 ≤ 1 := by omega
    rw [ite_eq_right hnot]
    change (-1 : ℂ) ^ (0 : ℤ) - 1 = 0
    norm_num

private theorem exp_bd4IntervalWeight_pi (m : ℕ) :
    Complex.exp (Complex.I * (Real.pi : ℂ) * (bd4IntervalWeight m : ℂ)) =
      if m ≤ 1 then -1 else 1 := by
  have hexp_int : ∀ n : ℤ, Complex.exp (Complex.I * (Real.pi : ℂ) * (n : ℂ)) = (-1 : ℂ) ^ n := by
    intro n
    rw [show Complex.I * (Real.pi : ℂ) * (n : ℂ) = (n : ℂ) * ((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_intCast_mul, Complex.exp_pi_mul_I]
  rw [hexp_int]
  match m with
  | 0 => change (-1 : ℂ) ^ (-1 : ℤ) = _; norm_num
  | 1 => change (-1 : ℂ) ^ (9 : ℤ) = _; norm_num
  | 2 => change (-1 : ℂ) ^ (-16 : ℤ) = _; norm_num
  | 3 => change (-1 : ℂ) ^ (8 : ℤ) = _; norm_num
  | m + 4 =>
    have hnot : ¬ m + 4 ≤ 1 := by omega
    rw [ite_eq_right hnot]
    change (-1 : ℂ) ^ (0 : ℤ) = 1
    norm_num

private theorem phaseOfAngle_pow_eight_ne_one_of_cos_eq_crit {θ : ℝ}
    (hc : Real.cos θ = (Real.sqrt 2 - 1) / 2) :
    phaseOfAngle θ ^ 8 ≠ 1 := by
  intro h8
  have hcos8 : Real.cos (8 * θ) = 1 := by
    have hexp : Complex.exp ((8 * θ : ℝ) * Complex.I) = 1 := by
      unfold phaseOfAngle at h8
      rw [← Complex.exp_natCast_mul] at h8
      convert h8 using 2
      push_cast; ring
    have hre := congrArg Complex.re hexp
    rw [Complex.exp_mul_I, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re] at hre
    linarith
  have hsq : Real.cos θ ^ 2 = (1 - 4 * Real.cos θ) / 4 := by
    have h2 : (2 * Real.cos θ + 1) ^ 2 = 2 := by
      rw [hc]
      have : 2 * ((Real.sqrt 2 - 1) / 2) + 1 = Real.sqrt 2 := by ring
      rw [this, Real.sq_sqrt (by norm_num)]
    linarith
  have hc2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
  have hc4 : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
    rw [show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul]
  have hc8' : Real.cos (8 * θ) = 2 * Real.cos (4 * θ) ^ 2 - 1 := by
    rw [show 8 * θ = 2 * (4 * θ) by ring, Real.cos_two_mul]
  have hlin : Real.cos (8 * θ) = (23 - 112 * Real.cos θ) / 2 := by
    have h2v : Real.cos (2 * θ) = -(4 * Real.cos θ + 1) / 2 := by linarith
    have h4v : Real.cos (4 * θ) = (3 - 8 * Real.cos θ) / 2 := by
      rw [hc4, h2v]
      have : (-(4 * Real.cos θ + 1) / 2) ^ 2 = 4 * Real.cos θ ^ 2 + 2 * Real.cos θ + 1 / 4 := by ring
      linarith
    rw [hc8', h4v]
    have : ((3 - 8 * Real.cos θ) / 2) ^ 2 = 16 * Real.cos θ ^ 2 - 12 * Real.cos θ + 9 / 4 := by ring
    linarith
  have hcval : Real.cos θ = 3 / 16 := by linarith
  rw [hcval] at hsq
  norm_num at hsq

theorem stdLayeredOscillatingSum4D_one_mid_one_eq (b : ℕ)
    {maxK : ℕ} (hK : 3 ≤ maxK) (β : ℝ) :
    stdLayeredOscillatingSum4D 1 b 1 maxK β =
      Complex.exp (Complex.I * (bd4CouplingAngle β : ℂ) * ((b + 2 : ℕ) : ℂ)) *
        ((1 + invPhaseOfAngle (bd4CouplingAngle β)) ^ (2 * b) +
          ∑ k ∈ Finset.range 4,
            if k ≤ b then
              bd4Delta (bd4CouplingAngle β) k * (b.choose k : ℂ) *
                (1 + 2 * invPhaseOfAngle (bd4CouplingAngle β)) ^ (b - k) *
                  invPhaseOfAngle (bd4CouplingAngle β) ^ (2 * k)
            else 0) := by
  classical
  let θ := bd4CouplingAngle β
  let z := invPhaseOfAngle θ
  let e0 : Fin 1 × Fin 1 := (0, 0)
  rw [stdLayeredOscillatingSum4D_eq_indepPolyExpansion 1 b 1 hK β]
  have hcard_eq : (1 + b + 1 : ℕ) = b + 2 := by omega
  rw [hcard_eq]
  congr 1
  unfold bd4LayeredExpansion
  have hprod : ((Finset.univ : Finset (Fin 1)) ×ˢ (Finset.univ : Finset (Fin 1))) = {e0} := by
    ext ⟨i, j⟩
    simp [e0, Fin.eq_zero]
  have hpow : ({e0} : Finset (Fin 1 × Fin 1)).powerset = {∅, {e0}} := by
    ext D
    simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton, Finset.subset_singleton_iff]
  rw [hprod, hpow, Finset.sum_pair (by simp)]
  have hD0 :
      (∑ r ∈ Finset.range (min b (3 * (∅ : Finset (Fin 1 × Fin 1)).card) + 1),
        (b.choose r : ℂ) * bd4ExpansionCoeff (Finset.univ : Finset (Fin 1))
          (Finset.univ : Finset (Fin 1)) ∅ r θ *
          bipartiteIndepPoly (Finset.univ : Finset (Fin 1)) (Finset.univ : Finset (Fin 1)) ∅ z ^ (b - r)) =
      (1 + z) ^ (2 * b) := by
    rw [Finset.card_empty, mul_zero, Nat.min_zero, zero_add, Finset.sum_range_one,
      Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
    have hc0 : bd4ExpansionCoeff (Finset.univ : Finset (Fin 1)) (Finset.univ : Finset (Fin 1)) ∅ 0 θ = 1 := by
      unfold bd4ExpansionCoeff activeTupleWeight
      simp
    rw [hc0, one_mul, bipartiteIndepPoly_empty, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  have hD1_poly : bipartiteIndepPoly (Finset.univ : Finset (Fin 1)) (Finset.univ : Finset (Fin 1))
      {e0} z = 1 + 2 * z := by
    have hdiff := sum_single_edge_cover (Finset.univ : Finset (Fin 1)) (Finset.univ : Finset (Fin 1))
      {e0} (Finset.mem_singleton_self e0) z
    have herase : ({e0} : Finset (Fin 1 × Fin 1)).erase e0 = ∅ := Finset.erase_singleton e0
    rw [herase, bipartiteIndepPoly_empty, Finset.card_univ, Fintype.card_fin] at hdiff
    have hfil : (((Finset.univ : Finset (Fin 1)).powerset ×ˢ (Finset.univ : Finset (Fin 1)).powerset).filter
        fun p => (({e0} : Finset (Fin 1 × Fin 1)).filter fun e' => e'.1 ∈ p.1 ∧ e'.2 ∈ p.2) = {e0}) =
        {({(0 : Fin 1)}, {(0 : Fin 1)})} := by
      ext ⟨X, Y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Finset.subset_univ,
        true_and, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · intro hcov
        have hm : e0 ∈ ({e0} : Finset (Fin 1 × Fin 1)).filter (fun e' => e'.1 ∈ X ∧ e'.2 ∈ Y) := by
          rw [hcov]; exact Finset.mem_singleton_self e0
        obtain ⟨_, h0X, h0Y⟩ := Finset.mem_filter.mp hm
        dsimp only [e0] at h0X h0Y
        constructor
        · ext x; rw [Fin.eq_zero x]; simp [h0X]
        · ext x; rw [Fin.eq_zero x]; simp [h0Y]
      · rintro ⟨rfl, rfl⟩
        ext ⟨x, y⟩
        simp [e0, Prod.mk.injEq]
    rw [hfil, Finset.sum_singleton, Finset.card_singleton] at hdiff
    have h11 : (1 : ℕ) + 1 = 2 := rfl
    rw [h11] at hdiff
    linear_combination hdiff
  have hD1_coeff : ∀ r : ℕ, r < 4 →
      bd4ExpansionCoeff (Finset.univ : Finset (Fin 1)) (Finset.univ : Finset (Fin 1)) {e0} r θ =
        bd4Delta θ r * z ^ (2 * r) := by
    intro r hr4
    unfold bd4ExpansionCoeff
    let e0sub : ({e0} : Finset (Fin 1 × Fin 1)) := ⟨e0, Finset.mem_singleton_self e0⟩
    have hnonInd : (((Finset.univ : Finset (Fin 1)).powerset ×ˢ (Finset.univ : Finset (Fin 1)).powerset).filter
        fun p => ¬ IsBipartiteIndepSet {e0} p.1 p.2) = {({(0 : Fin 1)}, {(0 : Fin 1)})} := by
      ext ⟨X, Y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Finset.subset_univ,
        true_and, Finset.mem_singleton, Prod.mk.injEq, IsBipartiteIndepSet]
      push Not
      constructor
      · rintro ⟨x, hx, y, hy, _⟩
        rw [Fin.eq_zero x] at hx
        rw [Fin.eq_zero y] at hy
        constructor
        · ext t; rw [Fin.eq_zero t]; simp [hx]
        · ext t; rw [Fin.eq_zero t]; simp [hy]
      · rintro ⟨rfl, rfl⟩
        exact ⟨0, Finset.mem_singleton_self _, 0, Finset.mem_singleton_self _, rfl⟩
    rw [Finset.sum_eq_single (fun _ : ({e0} : Finset (Fin 1 × Fin 1)) => r)]
    · have hprod_d : (∏ _e : ({e0} : Finset (Fin 1 × Fin 1)), bd4Delta θ r) = bd4Delta θ r := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, Finset.card_singleton, pow_one]
      rw [hprod_d]
      congr 1
      unfold activeTupleWeight
      dsimp only
      let u0 : Fin r → Finset (Fin 1) × Finset (Fin 1) := fun _ => ({(0 : Fin 1)}, {(0 : Fin 1)})
      refine (Finset.sum_congr (s₂ := {u0}) ?_ fun _ _ => rfl).trans ?_
      · ext u
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
        constructor
        · intro hu
          funext j
          have hm : u j ∈ ({({(0 : Fin 1)}, {(0 : Fin 1)})} : Finset _) :=
            hnonInd ▸ Finset.mem_filter.mpr (hu.1 j)
          exact Finset.mem_singleton.mp hm
        · rintro rfl
          refine ⟨fun _ => Finset.mem_filter.mp (hnonInd.symm ▸ Finset.mem_singleton_self _),
            fun e he => ?_⟩
          simp [u0, e0, he]
      · rw [Finset.sum_singleton]
        simp [u0, z, Finset.prod_const, ← pow_mul, mul_comm]
    · intro κ _ hne
      have hne0 : κ e0sub ≠ r := by
        intro heq
        apply hne
        funext e
        have : e = e0sub := Subtype.ext (Finset.mem_singleton.mp e.property)
        rw [this, heq]
      suffices hact0 : activeTupleWeight (Finset.univ : Finset (Fin 1)) (Finset.univ : Finset (Fin 1))
          {e0} r (fun e => if h : e ∈ ({e0} : Finset (Fin 1 × Fin 1)) then κ ⟨e, h⟩ else 0) z = 0 by
        rw [hact0, mul_zero]
      unfold activeTupleWeight
      refine Finset.sum_eq_zero fun u hu => ?_
      exfalso
      simp only [Finset.mem_filter, Fintype.mem_piFinset] at hu
      have hall : ∀ j : Fin r, u j = ({(0 : Fin 1)}, {(0 : Fin 1)}) := fun j => by
        have hm : u j ∈ ({({(0 : Fin 1)}, {(0 : Fin 1)})} : Finset _) :=
          hnonInd ▸ Finset.mem_filter.mpr (hu.1 j)
        exact Finset.mem_singleton.mp hm
      have hcov := hu.2 e0 (Finset.mem_singleton_self e0)
      rw [dite_eq_left (Finset.mem_singleton_self e0)] at hcov
      have hcardr : (Finset.univ.filter fun j : Fin r => e0.1 ∈ (u j).1 ∧ e0.2 ∈ (u j).2).card = r := by
        have hf : (Finset.univ.filter fun j : Fin r => e0.1 ∈ (u j).1 ∧ e0.2 ∈ (u j).2) = Finset.univ := by
          refine Finset.filter_true_of_mem fun j _ => ?_
          rw [hall j]; simp [e0]
        rw [hf, Finset.card_univ, Fintype.card_fin]
      exact hne0 (hcov.symm.trans hcardr)
    · intro hnot
      exact absurd (Fintype.mem_piFinset.mpr fun _ => Finset.mem_range.mpr hr4) hnot
  rw [hD0]
  congr 1
  rw [Finset.card_singleton, mul_one]
  have hrw : (∑ r ∈ Finset.range (min b 3 + 1),
      (b.choose r : ℂ) * bd4ExpansionCoeff (Finset.univ : Finset (Fin 1))
        (Finset.univ : Finset (Fin 1)) {e0} r θ *
        bipartiteIndepPoly (Finset.univ : Finset (Fin 1)) (Finset.univ : Finset (Fin 1)) {e0} z ^ (b - r)) =
      ∑ k ∈ Finset.range 4, if k ≤ b then
        bd4Delta θ k * (b.choose k : ℂ) * (1 + 2 * z) ^ (b - k) * z ^ (2 * k)
      else 0 := by
    rw [← Finset.sum_filter]
    have hfil : (Finset.range 4).filter (fun k => k ≤ b) = Finset.range (min b 3 + 1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfil]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk4 : k < 4 := by have := Finset.mem_range.mp hk; omega
    rw [hD1_coeff k hk4, hD1_poly]
    ring
  exact hrw

theorem stdLayeredOscillatingSum4D_one_mid_one_pi {b : ℕ} (hb : 1 ≤ b)
    {maxK : ℕ} (hK : 3 ≤ maxK) :
    stdLayeredOscillatingSum4D 1 b 1 maxK (Real.pi * Real.sqrt 6 / 4) =
      2 * ((b : ℂ) - 1) ∧
    ‖stdFullLayeredOscillatingSum4D 1 b 1 maxK (Real.pi * Real.sqrt 6 / 4)‖ = 1 := by
  have hexp_nat : ∀ n : ℕ, Complex.exp (Complex.I * (Real.pi : ℂ) * (n : ℂ)) = (-1 : ℂ) ^ n := by
    intro n
    rw [show Complex.I * (Real.pi : ℂ) * (n : ℂ) = (n : ℂ) * ((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_natCast_mul, Complex.exp_pi_mul_I]
  constructor
  · rw [stdLayeredOscillatingSum4D_one_mid_one_eq b hK, bd4CouplingAngle_pi, invPhaseOfAngle_pi,
      hexp_nat]
    have h0 : (1 + (-1 : ℂ)) ^ (2 * b) = 0 := by
      rw [add_neg_cancel, zero_pow (by omega)]
    rw [h0, zero_add]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [bd4Delta_pi 0, bd4Delta_pi 1, bd4Delta_pi 2, bd4Delta_pi 3]
    simp only [Nat.zero_le, ite_true, hb, show (1 : ℕ) ≤ 1 by decide, show ¬ (2 : ℕ) ≤ 1 by decide,
      show ¬ (3 : ℕ) ≤ 1 by decide, ite_false, zero_mul, ite_self, add_zero,
      Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, Nat.sub_zero,
      mul_zero, pow_zero, mul_one]
    have hneg1 : (-1 : ℂ) ^ (b + 2) * (-1 : ℂ) ^ b = 1 := by
      rw [← pow_add, show b + 2 + b = 2 * (b + 1) by omega, pow_mul]
      norm_num
    have hneg2 : (-1 : ℂ) ^ (b + 2) * (-1 : ℂ) ^ (b - 1) = -1 := by
      rw [← pow_add, show b + 2 + (b - 1) = 2 * b + 1 by omega, pow_succ, pow_mul]
      norm_num
    have h12 : (1 + 2 * (-1 : ℂ)) = -1 := by ring
    rw [h12]
    calc
      (-1 : ℂ) ^ (b + 2) * (-2 * (-1 : ℂ) ^ b + -2 * (b : ℂ) * (-1 : ℂ) ^ (b - 1) * (-1 : ℂ) ^ 2)
        = -2 * ((-1 : ℂ) ^ (b + 2) * (-1 : ℂ) ^ b) -
            2 * (b : ℂ) * ((-1 : ℂ) ^ (b + 2) * (-1 : ℂ) ^ (b - 1)) := by ring
      _ = -2 * 1 - 2 * (b : ℂ) * (-1) := by rw [hneg1, hneg2]
      _ = 2 * ((b : ℂ) - 1) := by ring
  · classical
    rw [stdFullLayeredOscillatingSum4D_eq_indepPolyExpansion 1 hb 1 hK, bd4CouplingAngle_pi,
      norm_mul, hexp_nat, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    unfold bd4FullLayeredExpansion
    rw [invPhaseOfAngle_pi]
    let e0 : Fin 1 × Fin 1 := (0, 0)
    have hprod : ((Finset.univ : Finset (Fin 1)) ×ˢ (Finset.univ : Finset (Fin 1))) = {e0} := by
      ext ⟨i, j⟩; simp [e0, Fin.eq_zero]
    have hpow : ({e0} : Finset (Fin 1 × Fin 1)).powerset = {∅, {e0}} := by
      ext D; simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton, Finset.subset_singleton_iff]
    rw [hprod, hpow, Finset.sum_pair (by simp)]
    have hf0 : fullBipartiteIndepPoly (Finset.univ : Finset (Fin 1)) (Finset.univ : Finset (Fin 1))
        ∅ (-1) = 1 := by
      rw [fullBipartiteIndepPoly_eq_sub, bipartiteIndepPoly_empty, Finset.card_univ, Fintype.card_fin]
      norm_num
    have hf1 : fullBipartiteIndepPoly (Finset.univ : Finset (Fin 1)) (Finset.univ : Finset (Fin 1))
        {e0} (-1) = 0 := by
      unfold fullBipartiteIndepPoly
      refine Finset.sum_eq_zero fun p hp => ?_
      exfalso
      obtain ⟨hpr, hind⟩ := Finset.mem_filter.mp hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpr
      obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp h1).1
      obtain ⟨y, hy⟩ := Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp h2).1
      rw [Fin.eq_zero x] at hx
      rw [Fin.eq_zero y] at hy
      exact hind 0 hx 0 hy (Finset.mem_singleton_self e0)
    have hterm0 : (∑ r ∈ Finset.range (min b (3 * (∅ : Finset (Fin 1 × Fin 1)).card) + 1),
        (b.choose r : ℂ) * bd4ExpansionCoeff (Finset.univ : Finset (Fin 1))
          (Finset.univ : Finset (Fin 1)) ∅ r Real.pi *
          fullBipartiteIndepPoly (Finset.univ : Finset (Fin 1))
            (Finset.univ : Finset (Fin 1)) ∅ (-1) ^ (b - r)) = 1 := by
      simp only [Finset.card_empty, mul_zero, Nat.min_zero, hf0, one_pow, mul_one]
      unfold bd4ExpansionCoeff activeTupleWeight
      simp
    rw [hterm0, hf1]
    have h8 : phaseOfAngle Real.pi ^ 8 = 1 := by rw [phaseOfAngle_pi]; norm_num
    have hcoef := bd4ExpansionCoeff_of_pow_eight_eq_one (Finset.univ : Finset (Fin 1))
      (Finset.univ : Finset (Fin 1)) {e0} h8
    by_cases hb1 : b = 1
    · subst hb1
      simp only [Finset.card_singleton, mul_one, show min 1 3 = 1 by decide]
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.sub_zero, Nat.sub_self, zero_pow (by decide : 1 ≠ 0), pow_zero, mul_zero,
        zero_add, Nat.choose_self, Nat.cast_one, one_mul, mul_one]
      have hcoef1 := hcoef.2
      rw [Finset.card_singleton, Nat.factorial_one, Nat.cast_one, one_mul, pow_one,
        bd4Delta_pi 1, ite_eq_left (le_refl 1), Finset.prod_singleton, Finset.erase_singleton,
        invPhaseOfAngle_pi] at hcoef1
      rw [hcoef1]
      have hpe : bipartiteIndepPoly (Finset.univ : Finset (Fin 1)) (Finset.univ : Finset (Fin 1)) ∅ (-1) = 0 := by
        rw [bipartiteIndepPoly_empty, Finset.card_univ, Fintype.card_fin]; norm_num
      have hp1 : bipartiteIndepPoly (Finset.univ : Finset (Fin 1)) (Finset.univ : Finset (Fin 1)) {e0} (-1) = -1 := by
        have hsub := fullBipartiteIndepPoly_eq_sub (Finset.univ : Finset (Fin 1))
          (Finset.univ : Finset (Fin 1)) {e0} (-1)
        rw [hf1, Finset.card_univ, Fintype.card_fin] at hsub
        linear_combination -hsub
      rw [hpe, hp1]
      norm_num
    · have hb2 : 2 ≤ b := by omega
      have hsum0 : (∑ r ∈ Finset.range (min b (3 * ({e0} : Finset (Fin 1 × Fin 1)).card) + 1),
          (b.choose r : ℂ) * bd4ExpansionCoeff (Finset.univ : Finset (Fin 1))
            (Finset.univ : Finset (Fin 1)) {e0} r Real.pi * (0 : ℂ) ^ (b - r)) = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        by_cases hr1 : r ≤ 1
        · rw [zero_pow (by omega), mul_zero]
        · have hgt : ({e0} : Finset (Fin 1 × Fin 1)).card < r := by
            rw [Finset.card_singleton]; omega
          rw [hcoef.1 r hgt, mul_zero, zero_mul]
      rw [hsum0, add_zero, norm_one]

theorem stdLayeredOscillatingSum4D_one_mid_one_growth_rate
    {maxK : ℕ} (hK : 3 ≤ maxK) (β : ℝ) :
    Tendsto
      (fun b : ℕ =>
        ‖stdLayeredOscillatingSum4D 1 (b + 1) 1 maxK β‖ ^
          ((1 : ℝ) / ((b + 1 : ℕ) : ℝ)))
      atTop
      (𝓝 (max (‖1 + invPhaseOfAngle (bd4CouplingAngle β)‖ ^ 2)
        ‖1 + 2 * invPhaseOfAngle (bd4CouplingAngle β)‖)) := by
  let θ := bd4CouplingAngle β
  let z := invPhaseOfAngle θ
  let a1 : ℝ := ‖1 + z‖ ^ 2
  let a2 : ℝ := ‖1 + 2 * z‖
  let f : ℕ → ℂ := fun b =>
    (1 + z) ^ (2 * b) +
      ∑ k ∈ Finset.range 4,
        if k ≤ b then bd4Delta θ k * (b.choose k : ℂ) * (1 + 2 * z) ^ (b - k) * z ^ (2 * k) else 0
  have hnorm_eq : ∀ b : ℕ, ‖stdLayeredOscillatingSum4D 1 b 1 maxK β‖ = ‖f b‖ := fun b => by
    rw [stdLayeredOscillatingSum4D_one_mid_one_eq b hK β, norm_mul]
    have hunit : ‖Complex.exp (Complex.I * (θ : ℂ) * ((b + 2 : ℕ) : ℂ))‖ = 1 := by
      have heq : Complex.I * (θ : ℂ) * ((b + 2 : ℕ) : ℂ) =
          ((θ * ((b + 2 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    rw [hunit, one_mul]
  simp_rw [hnorm_eq]
  have ha1_eq : a1 = 2 + 2 * Real.cos θ := by
    dsimp only [a1, z]
    rw [invPhaseOfAngle_eq_cos_sub_sin, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im, Complex.mul_im,
      Complex.one_im]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have ha2_sq : a2 ^ 2 = 5 + 4 * Real.cos θ := by
    dsimp only [a2, z]
    rw [invPhaseOfAngle_eq_cos_sub_sin, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im, Complex.mul_im,
      Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have ha2_ge1 : 1 ≤ a2 := by
    have hnn : 0 ≤ a2 := norm_nonneg _
    have hc : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
    nlinarith [ha2_sq]
  have h1z_norm : ‖(1 + z) ^ 2‖ = a1 := by rw [norm_pow]
  have hzn : ‖z‖ = 1 := norm_invPhaseOfAngle θ
  have hterm_le : ∀ (b k : ℕ), k ≤ b → k ≤ 3 →
      ‖bd4Delta θ k * (b.choose k : ℂ) * (1 + 2 * z) ^ (b - k) * z ^ (2 * k)‖ ≤
        ‖bd4Delta θ k‖ * ((b : ℝ) + 1) ^ k * a2 ^ b := by
    intro b k hkb _
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow, hzn, one_pow, mul_one]
    have hpow : a2 ^ (b - k) ≤ a2 ^ b := pow_le_pow_right₀ ha2_ge1 (Nat.sub_le b k)
    have hch := choose_le_add_one_pow b k k le_rfl
    have h1 : ‖bd4Delta θ k‖ * (b.choose k : ℝ) * a2 ^ (b - k) ≤
        ‖bd4Delta θ k‖ * ((b : ℝ) + 1) ^ k * a2 ^ b :=
      mul_le_mul (mul_le_mul_of_nonneg_left hch (norm_nonneg _)) hpow (by positivity) (by positivity)
    exact h1
  change Tendsto (fun b : ℕ => ‖f (b + 1)‖ ^ ((1 : ℝ) / ((b + 1 : ℕ) : ℝ))) atTop (𝓝 (max a1 a2))
  rcases lt_trichotomy a2 a1 with hlt | heq | hgt
  · rw [max_eq_left (le_of_lt hlt)]
    have hMpos : 0 < a1 := by linarith
    let C2 : ℝ := ∑ k ∈ Finset.range 4, ‖bd4Delta θ k‖
    refine (tendsto_rpow_inv_of_dominant_term (C1 := 0) (C2 := C2) f hMpos h1z_norm (one_ne_zero)
      0 (norm_nonneg (1 + 2 * z)) hlt 3 ?_).1
    filter_upwards [eventually_ge_atTop 3] with b hb
    refine ⟨Nat.zero_le b, ?_⟩
    rw [ite_eq_left rfl, zero_add]
    have hdiff : f b - 1 * (b.choose 0 : ℂ) * ((1 + z) ^ 2) ^ (b - 0) =
        ∑ k ∈ Finset.range 4, if k ≤ b then
          bd4Delta θ k * (b.choose k : ℂ) * (1 + 2 * z) ^ (b - k) * z ^ (2 * k)
        else 0 := by
      dsimp only [f]
      rw [Nat.choose_zero_right, Nat.cast_one, one_mul, one_mul, Nat.sub_zero, ← pow_mul]
      ring
    rw [hdiff]
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ k ∈ Finset.range 4, ‖if k ≤ b then
          bd4Delta θ k * (b.choose k : ℂ) * (1 + 2 * z) ^ (b - k) * z ^ (2 * k) else 0‖
        ≤ ∑ k ∈ Finset.range 4, ‖bd4Delta θ k‖ * (((b : ℝ) + 1) ^ 3 * a2 ^ b) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk3 : k ≤ 3 := by have := Finset.mem_range.mp hk; omega
          have hkb : k ≤ b := by omega
          rw [ite_eq_left hkb]
          have h1 := hterm_le b k hkb hk3
          have hpow : ((b : ℝ) + 1) ^ k ≤ ((b : ℝ) + 1) ^ 3 :=
            pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) b]) hk3
          have h2 : ‖bd4Delta θ k‖ * ((b : ℝ) + 1) ^ k * a2 ^ b ≤
              ‖bd4Delta θ k‖ * (((b : ℝ) + 1) ^ 3 * a2 ^ b) := by
            have hnn : 0 ≤ ‖bd4Delta θ k‖ * a2 ^ b := by positivity
            nlinarith
          exact h1.trans h2
      _ = C2 * ((b : ℝ) + 1) ^ 3 * a2 ^ b := by
          dsimp only [C2]; rw [← Finset.sum_mul]; ring
  · rw [heq, max_self, ← heq]
    have hcos_eq : Real.cos θ = (Real.sqrt 2 - 1) / 2 := by
      have hsq : a1 ^ 2 = a2 ^ 2 := by rw [heq]
      rw [ha1_eq, ha2_sq] at hsq
      have hquad : (2 * Real.cos θ + 1) ^ 2 = 2 := by linarith
      have hge0 : 0 ≤ 2 * Real.cos θ + 1 := by
        have : 0 ≤ a1 := by dsimp only [a1]; positivity
        linarith [ha1_eq, ha2_ge1, heq]
      have hrt : 2 * Real.cos θ + 1 = Real.sqrt 2 := by
        rw [← Real.sqrt_sq hge0, hquad]
      linarith
    have h8ne : phaseOfAngle θ ^ 8 ≠ 1 := phaseOfAngle_pow_eight_ne_one_of_cos_eq_crit hcos_eq
    have hd3ne : bd4Delta θ 3 ≠ 0 := by
      intro hd3
      apply h8ne
      have hexp : Complex.exp (Complex.I * (θ : ℂ) * ((8 : ℤ) : ℂ)) = phaseOfAngle θ ^ 8 := by
        unfold phaseOfAngle
        rw [← Complex.exp_natCast_mul]
        congr 1; push_cast; ring
      change Complex.exp (Complex.I * (θ : ℂ) * ((8 : ℤ) : ℂ)) - 1 = 0 at hd3
      rw [hexp] at hd3
      exact sub_eq_zero.mp hd3
    have hAne : bd4Delta θ 3 * z ^ 6 ≠ 0 :=
      mul_ne_zero hd3ne (pow_ne_zero 6 (by rw [← norm_ne_zero_iff, hzn]; norm_num))
    let C1 : ℝ := 1 + ∑ k ∈ Finset.range 3, ‖bd4Delta θ k‖
    refine (tendsto_rpow_inv_of_dominant_term (M := a2) (lam := 1 + 2 * z) (r := 0) (C1 := C1)
      (C2 := 0) f (by linarith) rfl hAne 3 le_rfl (by linarith) 0 ?_).1
    filter_upwards [eventually_ge_atTop 3] with b hb
    refine ⟨hb, ?_⟩
    rw [ite_eq_right (by decide : (3 : ℕ) ≠ 0), zero_mul, zero_mul, add_zero]
    have hdiff : f b - (bd4Delta θ 3 * z ^ 6) * (b.choose 3 : ℂ) * (1 + 2 * z) ^ (b - 3) =
        (1 + z) ^ (2 * b) +
        ∑ k ∈ Finset.range 3, bd4Delta θ k * (b.choose k : ℂ) * (1 + 2 * z) ^ (b - k) * z ^ (2 * k) := by
      dsimp only [f]
      rw [Finset.sum_range_succ, ite_eq_left hb]
      have hcon : (∑ k ∈ Finset.range 3, if k ≤ b then
            bd4Delta θ k * (b.choose k : ℂ) * (1 + 2 * z) ^ (b - k) * z ^ (2 * k) else 0) =
          ∑ k ∈ Finset.range 3, bd4Delta θ k * (b.choose k : ℂ) * (1 + 2 * z) ^ (b - k) * z ^ (2 * k) :=
        Finset.sum_congr rfl fun k hk => ite_eq_left (by have := Finset.mem_range.mp hk; omega)
      rw [hcon]
      ring
    rw [hdiff]
    have h1 : ‖(1 + z) ^ (2 * b)‖ ≤ 1 * ((b : ℝ) + 1) ^ 2 * a2 ^ b := by
      rw [pow_mul, norm_pow, h1z_norm, ← heq]
      have hge1 : (1 : ℝ) ≤ ((b : ℝ) + 1) ^ 2 :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) b])
      nlinarith [pow_nonneg (norm_nonneg (1 + 2 * z)) b]
    have h2 : ‖∑ k ∈ Finset.range 3,
        bd4Delta θ k * (b.choose k : ℂ) * (1 + 2 * z) ^ (b - k) * z ^ (2 * k)‖ ≤
        (∑ k ∈ Finset.range 3, ‖bd4Delta θ k‖) * ((b : ℝ) + 1) ^ 2 * a2 ^ b := by
      refine (norm_sum_le _ _).trans ?_
      calc
        ∑ k ∈ Finset.range 3, ‖bd4Delta θ k * (b.choose k : ℂ) * (1 + 2 * z) ^ (b - k) * z ^ (2 * k)‖
          ≤ ∑ k ∈ Finset.range 3, ‖bd4Delta θ k‖ * (((b : ℝ) + 1) ^ 2 * a2 ^ b) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk2 : k ≤ 2 := by have := Finset.mem_range.mp hk; omega
            have hkb : k ≤ b := by omega
            have ht := hterm_le b k hkb (by omega)
            have hpow : ((b : ℝ) + 1) ^ k ≤ ((b : ℝ) + 1) ^ 2 :=
              pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) b]) hk2
            have hnn : 0 ≤ ‖bd4Delta θ k‖ * a2 ^ b := by positivity
            nlinarith
        _ = (∑ k ∈ Finset.range 3, ‖bd4Delta θ k‖) * ((b : ℝ) + 1) ^ 2 * a2 ^ b := by
            rw [← Finset.sum_mul]; ring
    have hC1_eq : 1 * ((b : ℝ) + 1) ^ 2 * a2 ^ b +
        (∑ k ∈ Finset.range 3, ‖bd4Delta θ k‖) * ((b : ℝ) + 1) ^ 2 * a2 ^ b =
        C1 * ((b : ℝ) + 1) ^ 2 * a2 ^ b := by
      dsimp only [C1]; ring
    exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq hC1_eq
  · rw [max_eq_right (le_of_lt hgt)]
    by_cases hd3 : bd4Delta θ 3 ≠ 0
    · have hAne : bd4Delta θ 3 * z ^ 6 ≠ 0 :=
        mul_ne_zero hd3 (pow_ne_zero 6 (by rw [← norm_ne_zero_iff, hzn]; norm_num))
      let C1 : ℝ := ∑ k ∈ Finset.range 3, ‖bd4Delta θ k‖
      refine (tendsto_rpow_inv_of_dominant_term (C1 := C1) (C2 := 1) f (by linarith) rfl hAne 3
        (by dsimp only [a1]; positivity) hgt 0 ?_).1
      filter_upwards [eventually_ge_atTop 3] with b hb
      refine ⟨hb, ?_⟩
      rw [ite_eq_right (by decide : (3 : ℕ) ≠ 0), pow_zero, mul_one, one_mul]
      have hdiff : f b - (bd4Delta θ 3 * z ^ 6) * (b.choose 3 : ℂ) * (1 + 2 * z) ^ (b - 3) =
          (1 + z) ^ (2 * b) +
          ∑ k ∈ Finset.range 3, bd4Delta θ k * (b.choose k : ℂ) * (1 + 2 * z) ^ (b - k) * z ^ (2 * k) := by
        dsimp only [f]
        rw [Finset.sum_range_succ, ite_eq_left hb]
        have hcon : (∑ k ∈ Finset.range 3, if k ≤ b then
              bd4Delta θ k * (b.choose k : ℂ) * (1 + 2 * z) ^ (b - k) * z ^ (2 * k) else 0) =
            ∑ k ∈ Finset.range 3, bd4Delta θ k * (b.choose k : ℂ) * (1 + 2 * z) ^ (b - k) * z ^ (2 * k) :=
          Finset.sum_congr rfl fun k hk => ite_eq_left (by have := Finset.mem_range.mp hk; omega)
        rw [hcon]
        ring
      rw [hdiff]
      have h1 : ‖(1 + z) ^ (2 * b)‖ = a1 ^ b := by rw [pow_mul, norm_pow, h1z_norm]
      have h2 : ‖∑ k ∈ Finset.range 3,
          bd4Delta θ k * (b.choose k : ℂ) * (1 + 2 * z) ^ (b - k) * z ^ (2 * k)‖ ≤
          C1 * ((b : ℝ) + 1) ^ 2 * a2 ^ b := by
        refine (norm_sum_le _ _).trans ?_
        calc
          ∑ k ∈ Finset.range 3, ‖bd4Delta θ k * (b.choose k : ℂ) * (1 + 2 * z) ^ (b - k) * z ^ (2 * k)‖
            ≤ ∑ k ∈ Finset.range 3, ‖bd4Delta θ k‖ * (((b : ℝ) + 1) ^ 2 * a2 ^ b) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk2 : k ≤ 2 := by have := Finset.mem_range.mp hk; omega
              have hkb : k ≤ b := by omega
              have ht := hterm_le b k hkb (by omega)
              have hpow : ((b : ℝ) + 1) ^ k ≤ ((b : ℝ) + 1) ^ 2 :=
                pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) b]) hk2
              have hnn : 0 ≤ ‖bd4Delta θ k‖ * a2 ^ b := by positivity
              nlinarith
          _ = C1 * ((b : ℝ) + 1) ^ 2 * a2 ^ b := by dsimp only [C1]; rw [← Finset.sum_mul]; ring
      exact (norm_add_le _ _).trans (by rw [add_comm]; exact add_le_add h2 (le_of_eq h1))
    · push Not at hd3
      have h8 : phaseOfAngle θ ^ 8 = 1 := by
        have hexp : Complex.exp (Complex.I * (θ : ℂ) * ((8 : ℤ) : ℂ)) = phaseOfAngle θ ^ 8 := by
          unfold phaseOfAngle
          rw [← Complex.exp_natCast_mul]
          congr 1; push_cast; ring
        change Complex.exp (Complex.I * (θ : ℂ) * ((8 : ℤ) : ℂ)) - 1 = 0 at hd3
        rw [hexp] at hd3
        exact sub_eq_zero.mp hd3
      have hd2 : bd4Delta θ 2 = 0 := by
        change Complex.exp (Complex.I * (θ : ℂ) * ((-16 : ℤ) : ℂ)) - 1 = 0
        have hmul : Complex.exp (Complex.I * (θ : ℂ) * ((-16 : ℤ) : ℂ)) * (phaseOfAngle θ ^ 8) ^ 2 = 1 := by
          unfold phaseOfAngle
          rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
          have h0 : Complex.I * (θ : ℂ) * ((-16 : ℤ) : ℂ) + (2 : ℕ) * ((8 : ℕ) * (Complex.I * (θ : ℂ))) = 0 := by
            push_cast; ring
          rw [h0, Complex.exp_zero]
        rw [h8, one_pow, mul_one] at hmul
        rw [hmul, sub_self]
      have hd1ne : bd4Delta θ 1 ≠ 0 := by
        intro hd1
        change Complex.exp (Complex.I * (θ : ℂ) * ((9 : ℤ) : ℂ)) - 1 = 0 at hd1
        have h9 : Complex.exp (Complex.I * (θ : ℂ) * ((9 : ℤ) : ℂ)) = phaseOfAngle θ ^ 8 * phaseOfAngle θ := by
          unfold phaseOfAngle
          rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
          congr 1; push_cast; ring
        rw [h9, h8, one_mul] at hd1
        have hph1 : phaseOfAngle θ = 1 := sub_eq_zero.mp hd1
        have hcos1 : Real.cos θ = 1 := by
          have hre := congrArg Complex.re hph1
          unfold phaseOfAngle at hre
          rw [mul_comm, Complex.exp_mul_I, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im,
            Complex.one_re] at hre
          linarith
        rw [hcos1] at ha1_eq ha2_sq
        nlinarith [ha2_ge1]
      have hAne : bd4Delta θ 1 * z ^ 2 ≠ 0 :=
        mul_ne_zero hd1ne (pow_ne_zero 2 (by rw [← norm_ne_zero_iff, hzn]; norm_num))
      refine (tendsto_rpow_inv_of_dominant_term (C1 := ‖bd4Delta θ 0‖) (C2 := 1) f (by linarith) rfl
        hAne 1 (by dsimp only [a1]; positivity) hgt 0 ?_).1
      filter_upwards [eventually_ge_atTop 3] with b hb
      refine ⟨by omega, ?_⟩
      rw [ite_eq_right (by decide : (1 : ℕ) ≠ 0), Nat.sub_self, pow_zero, mul_one, mul_one, one_mul]
      have hdiff : f b - (bd4Delta θ 1 * z ^ 2) * (b.choose 1 : ℂ) * (1 + 2 * z) ^ (b - 1) =
          (1 + z) ^ (2 * b) + bd4Delta θ 0 * (1 + 2 * z) ^ b := by
        dsimp only [f]
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        rw [ite_eq_left (Nat.zero_le b), ite_eq_left (by omega : 1 ≤ b),
          ite_eq_left (by omega : 2 ≤ b), ite_eq_left hb, hd2, hd3]
        simp only [zero_mul, add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
          Nat.sub_zero, mul_zero, pow_zero]
        ring
      rw [hdiff]
      have h1 : ‖(1 + z) ^ (2 * b)‖ = a1 ^ b := by rw [pow_mul, norm_pow, h1z_norm]
      have h2 : ‖bd4Delta θ 0 * (1 + 2 * z) ^ b‖ = ‖bd4Delta θ 0‖ * a2 ^ b := by
        rw [norm_mul, norm_pow]
      exact (norm_add_le _ _).trans (by linarith)

private theorem stdLayeredOscillatingSum4D_pi_eq_row_sum (a b c : ℕ)
    {maxK : ℕ} (hK : 3 ≤ maxK) :
    stdLayeredOscillatingSum4D a b c maxK (Real.pi * Real.sqrt 6 / 4) =
      (-1 : ℂ) ^ (a + b + c) *
        ∑ R : Fin a → Finset (Fin b),
          (-1 : ℂ) ^ (∑ i : Fin a, (R i).card) *
            (∑ s : Finset (Fin b), (-1 : ℂ) ^ s.card *
              ∏ i : Fin a, (if (R i ∩ s).card ≤ 1 then (-1 : ℂ) else 1)) ^ c := by
  classical
  rw [stdLayeredOscillatingSum4D_eq_indepPolyExpansion a b c hK, bd4CouplingAngle_pi]
  have hexp_nat : Complex.exp (Complex.I * (Real.pi : ℂ) * ((a + b + c : ℕ) : ℂ)) =
      (-1 : ℂ) ^ (a + b + c) := by
    rw [show Complex.I * (Real.pi : ℂ) * ((a + b + c : ℕ) : ℂ) =
      ((a + b + c : ℕ) : ℂ) * ((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_natCast_mul, Complex.exp_pi_mul_I]
  rw [hexp_nat]
  congr 1
  have hpi := (sum_piFinset_bd4_eq_expansion
    (Finset.univ : Finset (Fin a)) (Finset.univ : Finset (Fin c))
    ((Finset.univ : Finset (Fin a)).powerset ×ˢ (Finset.univ : Finset (Fin c)).powerset)
    subset_rfl (fun _ hp _ _ => hp) b Real.pi).symm
  unfold bd4OmegaExpansion at hpi
  have hbd_eq : bd4LayeredExpansion (Finset.univ : Finset (Fin a)) (Finset.univ : Finset (Fin c))
      b Real.pi =
      ∑ u ∈ Fintype.piFinset (fun _ : Fin b =>
          (Finset.univ : Finset (Fin a)).powerset ×ˢ (Finset.univ : Finset (Fin c)).powerset),
        (∏ j : Fin b, (-1 : ℂ) ^ ((u j).1.card + (u j).2.card)) *
          ∏ e ∈ (Finset.univ : Finset (Fin a)) ×ˢ (Finset.univ : Finset (Fin c)),
            if (Finset.univ.filter fun j : Fin b => e.1 ∈ (u j).1 ∧ e.2 ∈ (u j).2).card ≤ 1
            then (-1 : ℂ) else 1 := by
    unfold bd4LayeredExpansion
    rw [show (∑ D ∈ ((Finset.univ : Finset (Fin a)) ×ˢ (Finset.univ : Finset (Fin c))).powerset,
        ∑ r ∈ Finset.range (min b (3 * D.card) + 1),
          (b.choose r : ℂ) * bd4ExpansionCoeff Finset.univ Finset.univ D r Real.pi *
            bipartiteIndepPoly Finset.univ Finset.univ D (invPhaseOfAngle Real.pi) ^ (b - r)) =
        ∑ u ∈ Fintype.piFinset (fun _ : Fin b =>
          (Finset.univ : Finset (Fin a)).powerset ×ˢ (Finset.univ : Finset (Fin c)).powerset),
          (∏ j : Fin b, invPhaseOfAngle Real.pi ^ ((u j).1.card + (u j).2.card)) *
            ∏ e ∈ (Finset.univ : Finset (Fin a)) ×ˢ (Finset.univ : Finset (Fin c)),
              Complex.exp (Complex.I * (Real.pi : ℂ) *
                (bd4IntervalWeight
                  (Finset.univ.filter fun j : Fin b => e.1 ∈ (u j).1 ∧ e.2 ∈ (u j).2).card : ℂ)) from hpi]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp_rw [invPhaseOfAngle_pi, exp_bd4IntervalWeight_pi]
  rw [hbd_eq]
  have hbij :
      (∑ u ∈ Fintype.piFinset (fun _ : Fin b =>
          (Finset.univ : Finset (Fin a)).powerset ×ˢ (Finset.univ : Finset (Fin c)).powerset),
        (∏ j : Fin b, (-1 : ℂ) ^ ((u j).1.card + (u j).2.card)) *
          ∏ e ∈ (Finset.univ : Finset (Fin a)) ×ˢ (Finset.univ : Finset (Fin c)),
            if (Finset.univ.filter fun j : Fin b => e.1 ∈ (u j).1 ∧ e.2 ∈ (u j).2).card ≤ 1
            then (-1 : ℂ) else 1) =
      ∑ RS : (Fin a → Finset (Fin b)) × (Fin c → Finset (Fin b)),
        ((-1 : ℂ) ^ (∑ i : Fin a, (RS.1 i).card)) *
          ∏ k : Fin c, ((-1 : ℂ) ^ (RS.2 k).card *
            ∏ i : Fin a, if (RS.1 i ∩ RS.2 k).card ≤ 1 then (-1 : ℂ) else 1) := by
    refine Finset.sum_bij
      (fun u _ => (fun i : Fin a => Finset.univ.filter fun j : Fin b => i ∈ (u j).1,
                   fun k : Fin c => Finset.univ.filter fun j : Fin b => k ∈ (u j).2))
      (fun _ _ => Finset.mem_univ _)
      ?_ ?_ ?_
    · intro u₁ _ u₂ _ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      funext j
      refine Prod.ext ?_ ?_
      · ext i
        have hm := congrFun h1 i
        have := congrArg (fun s : Finset (Fin b) => j ∈ s) hm
        simpa using this
      · ext k
        have hm := congrFun h2 k
        have := congrArg (fun s : Finset (Fin b) => j ∈ s) hm
        simpa using this
    · rintro ⟨R, S⟩ _
      let u : Fin b → Finset (Fin a) × Finset (Fin c) :=
        fun j => (Finset.univ.filter fun i : Fin a => j ∈ R i,
                  Finset.univ.filter fun k : Fin c => j ∈ S k)
      refine ⟨u, Fintype.mem_piFinset.mpr fun j => Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
         Finset.mem_powerset.mpr (Finset.subset_univ _)⟩, ?_⟩
      refine Prod.ext ?_ ?_
      · funext i; ext j; simp [u]
      · funext k; ext j; simp [u]
    · intro u _
      have hsum1 : ∑ j : Fin b, (u j).1.card =
          ∑ i : Fin a, (Finset.univ.filter fun j : Fin b => i ∈ (u j).1).card := by
        have h1 : ∀ j : Fin b, (u j).1.card = ∑ i : Fin a, if i ∈ (u j).1 then 1 else 0 :=
          fun j => by rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
        simp_rw [h1, Finset.card_filter]
        exact Finset.sum_comm
      have hsum2 : ∑ j : Fin b, (u j).2.card =
          ∑ k : Fin c, (Finset.univ.filter fun j : Fin b => k ∈ (u j).2).card := by
        have h2 : ∀ j : Fin b, (u j).2.card = ∑ k : Fin c, if k ∈ (u j).2 then 1 else 0 :=
          fun j => by rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
        simp_rw [h2, Finset.card_filter]
        exact Finset.sum_comm
      have hdeg : (∏ j : Fin b, (-1 : ℂ) ^ ((u j).1.card + (u j).2.card)) =
          (-1 : ℂ) ^ (∑ i : Fin a, (Finset.univ.filter fun j : Fin b => i ∈ (u j).1).card) *
          ∏ k : Fin c, (-1 : ℂ) ^ (Finset.univ.filter fun j : Fin b => k ∈ (u j).2).card := by
        rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, hsum1, hsum2, pow_add,
          Finset.prod_pow_eq_pow_sum]
      have hint : (∏ e ∈ (Finset.univ : Finset (Fin a)) ×ˢ (Finset.univ : Finset (Fin c)),
            if (Finset.univ.filter fun j : Fin b => e.1 ∈ (u j).1 ∧ e.2 ∈ (u j).2).card ≤ 1
            then (-1 : ℂ) else 1) =
          ∏ k : Fin c, ∏ i : Fin a,
            if ((Finset.univ.filter fun j : Fin b => i ∈ (u j).1) ∩
                (Finset.univ.filter fun j : Fin b => k ∈ (u j).2)).card ≤ 1
            then (-1 : ℂ) else 1 := by
        rw [Finset.prod_product, Finset.prod_comm]
        refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun i _ => ?_
        have hfeq : (Finset.univ.filter fun j : Fin b => i ∈ (u j).1 ∧ k ∈ (u j).2) =
            (Finset.univ.filter fun j : Fin b => i ∈ (u j).1) ∩
            (Finset.univ.filter fun j : Fin b => k ∈ (u j).2) := by
          ext j; simp
        rw [hfeq]
      rw [hdeg, hint, mul_assoc, ← Finset.prod_mul_distrib]
  rw [hbij, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun R _ => ?_
  dsimp only
  rw [← Finset.mul_sum]
  congr 1
  rw [← Fintype.prod_sum (f := fun (_ : Fin c) (s : Finset (Fin b)) =>
    (-1 : ℂ) ^ s.card * ∏ i : Fin a, if (R i ∩ s).card ≤ 1 then (-1 : ℂ) else 1),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem sum_powerset_neg_one_pow {ι : Type*} (S : Finset ι) (hS : S.Nonempty) :
    ∑ X ∈ S.powerset, (-1 : ℂ) ^ X.card = 0 := by
  rw [sum_powerset_pow_card, add_neg_cancel, zero_pow (Finset.card_pos.mpr hS).ne']

private theorem sum_powerset_card_le_one {ι : Type*} (S : Finset ι) :
    ∑ X ∈ S.powerset.filter (fun X => X.card ≤ 1), (-1 : ℂ) ^ X.card = 1 - (S.card : ℂ) := by
  classical
  have hsplit : S.powerset.filter (fun X => X.card ≤ 1) =
      {∅} ∪ S.image (fun x => ({x} : Finset ι)) := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_image]
    constructor
    · rintro ⟨hXS, hcard⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
      · exact Or.inl (Finset.card_eq_zero.mp h0)
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
        exact Or.inr ⟨x, hXS (Finset.mem_singleton_self x), rfl⟩
    · rintro (rfl | ⟨x, hxS, rfl⟩)
      · exact ⟨Finset.empty_subset S, by simp⟩
      · exact ⟨Finset.singleton_subset_iff.mpr hxS, by simp⟩
  have hdisj : Disjoint ({∅} : Finset (Finset ι)) (S.image fun x => ({x} : Finset ι)) := by
    rw [Finset.disjoint_singleton_left, Finset.mem_image]
    rintro ⟨x, _, hx⟩
    exact (Finset.singleton_nonempty x).ne_empty hx
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton, Finset.card_empty, pow_zero,
    Finset.sum_image (fun x _ y _ h => Finset.singleton_injective h)]
  simp only [Finset.card_singleton, pow_one, Finset.sum_const, nsmul_eq_mul]
  ring

private theorem sum_fin3_desc_weights (b m n : ℕ) :
    ∑ φ : Fin b → Fin 3,
      (∏ j : Fin b, (if φ j = 2 then (-1 : ℂ) else 1)) *
        (((Finset.univ.filter fun j : Fin b => φ j = 0).card.descFactorial m : ℂ) *
         ((Finset.univ.filter fun j : Fin b => φ j = 1).card.descFactorial n : ℂ)) =
      (b.descFactorial (m + n) : ℂ) := by
  classical
  have hdesc_succ : ∀ x k : ℕ, ((x + 1).descFactorial k : ℂ) =
      (x.descFactorial k : ℂ) + (k : ℂ) * (x.descFactorial (k - 1) : ℂ) := by
    intro x k
    cases k with
    | zero => simp
    | succ k =>
      have hnat : (x + 1).descFactorial (k + 1) =
          x.descFactorial (k + 1) + (k + 1) * x.descFactorial k := by
        rw [Nat.succ_descFactorial_succ, Nat.descFactorial_succ]
        by_cases hxk : k ≤ x
        · have : x + 1 = (x - k) + (k + 1) := by omega
          calc
            (x + 1) * x.descFactorial k = ((x - k) + (k + 1)) * x.descFactorial k := by rw [this]
            _ = (x - k) * x.descFactorial k + (k + 1) * x.descFactorial k := Nat.add_mul _ _ _
        · have h0 : x.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
          rw [h0, mul_zero, mul_zero, mul_zero, add_zero]
      exact_mod_cast hnat
  induction b generalizing m n with
  | zero =>
    have huniq : (Finset.univ : Finset (Fin 0 → Fin 3)) = {Fin.elim0} := by
      ext φ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext j; exact Fin.elim0 j
    rw [huniq, Finset.sum_singleton, Fin.prod_univ_zero, one_mul]
    have hc0 : (Finset.univ.filter fun j : Fin 0 => Fin.elim0 j = (0 : Fin 3)).card = 0 := by simp
    have hc1 : (Finset.univ.filter fun j : Fin 0 => Fin.elim0 j = (1 : Fin 3)).card = 0 := by simp
    rw [hc0, hc1]
    cases m <;> cases n
    · simp
    · simp
    · simp
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.succ_pos _),
        Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.succ_pos _),
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
      simp
  | succ b ih =>
    let e : (Fin (b + 1) → Fin 3) ≃ Fin 3 × (Fin b → Fin 3) :=
      { toFun := fun φ => (φ 0, fun j => φ j.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun φ => by funext j; refine Fin.cases rfl (fun _ => rfl) j
        right_inv := fun ⟨x, ψ⟩ => Prod.ext rfl (by funext j; rfl) }
    rw [Fintype.sum_equiv e _ (fun p =>
      (if p.1 = 2 then (-1 : ℂ) else 1) *
        (∏ j : Fin b, if p.2 j = 2 then (-1 : ℂ) else 1) *
        ((((if p.1 = 0 then 1 else 0) + (Finset.univ.filter fun j : Fin b => p.2 j = 0).card).descFactorial m : ℂ) *
         (((if p.1 = 1 then 1 else 0) + (Finset.univ.filter fun j : Fin b => p.2 j = 1).card).descFactorial n : ℂ)))]
    · rw [Fintype.sum_prod_type, Fin.sum_univ_three]
      simp only [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
        show (0 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
        ite_false, ite_true, one_mul, zero_add, add_comm 1]
      have h0 : (∑ ψ : Fin b → Fin 3,
          (∏ j : Fin b, if ψ j = 2 then (-1 : ℂ) else 1) *
            ((((Finset.univ.filter fun j : Fin b => ψ j = 0).card + 1).descFactorial m : ℂ) *
             ((Finset.univ.filter fun j : Fin b => ψ j = 1).card.descFactorial n : ℂ))) =
          (b.descFactorial (m + n) : ℂ) +
            (m : ℂ) * (if m = 0 then 0 else (b.descFactorial ((m - 1) + n) : ℂ)) := by
        simp_rw [hdesc_succ _ m, add_mul, mul_add, Finset.sum_add_distrib]
        rw [ih m n]
        congr 1
        cases m with
        | zero => simp
        | succ m =>
          simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
          have hrw : (∑ ψ : Fin b → Fin 3,
              (∏ j : Fin b, if ψ j = 2 then (-1 : ℂ) else 1) *
                (((m + 1 : ℕ) : ℂ) * ((Finset.univ.filter fun j : Fin b => ψ j = 0).card.descFactorial m : ℂ) *
                  ((Finset.univ.filter fun j : Fin b => ψ j = 1).card.descFactorial n : ℂ))) =
              ((m + 1 : ℕ) : ℂ) * ∑ ψ : Fin b → Fin 3,
                (∏ j : Fin b, if ψ j = 2 then (-1 : ℂ) else 1) *
                  (((Finset.univ.filter fun j : Fin b => ψ j = 0).card.descFactorial m : ℂ) *
                   ((Finset.univ.filter fun j : Fin b => ψ j = 1).card.descFactorial n : ℂ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          rw [hrw, ih m n]
      have h1 : (∑ ψ : Fin b → Fin 3,
          (∏ j : Fin b, if ψ j = 2 then (-1 : ℂ) else 1) *
            (((Finset.univ.filter fun j : Fin b => ψ j = 0).card.descFactorial m : ℂ) *
             (((Finset.univ.filter fun j : Fin b => ψ j = 1).card + 1).descFactorial n : ℂ))) =
          (b.descFactorial (m + n) : ℂ) +
            (n : ℂ) * (if n = 0 then 0 else (b.descFactorial (m + (n - 1)) : ℂ)) := by
        simp_rw [hdesc_succ _ n, mul_add, Finset.sum_add_distrib]
        rw [ih m n]
        congr 1
        cases n with
        | zero => simp
        | succ n =>
          simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
          have hrw : (∑ ψ : Fin b → Fin 3,
              (∏ j : Fin b, if ψ j = 2 then (-1 : ℂ) else 1) *
                (((Finset.univ.filter fun j : Fin b => ψ j = 0).card.descFactorial m : ℂ) *
                  (((n + 1 : ℕ) : ℂ) * ((Finset.univ.filter fun j : Fin b => ψ j = 1).card.descFactorial n : ℂ)))) =
              ((n + 1 : ℕ) : ℂ) * ∑ ψ : Fin b → Fin 3,
                (∏ j : Fin b, if ψ j = 2 then (-1 : ℂ) else 1) *
                  (((Finset.univ.filter fun j : Fin b => ψ j = 0).card.descFactorial m : ℂ) *
                   ((Finset.univ.filter fun j : Fin b => ψ j = 1).card.descFactorial n : ℂ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          rw [hrw, ih m n]
      have h2 : (∑ ψ : Fin b → Fin 3,
          -1 * (∏ j : Fin b, if ψ j = 2 then (-1 : ℂ) else 1) *
            (((Finset.univ.filter fun j : Fin b => ψ j = 0).card.descFactorial m : ℂ) *
             ((Finset.univ.filter fun j : Fin b => ψ j = 1).card.descFactorial n : ℂ))) =
          -(b.descFactorial (m + n) : ℂ) := by
        have hrw : (∑ ψ : Fin b → Fin 3,
            -1 * (∏ j : Fin b, if ψ j = 2 then (-1 : ℂ) else 1) *
              (((Finset.univ.filter fun j : Fin b => ψ j = 0).card.descFactorial m : ℂ) *
               ((Finset.univ.filter fun j : Fin b => ψ j = 1).card.descFactorial n : ℂ))) =
            -∑ ψ : Fin b → Fin 3,
              (∏ j : Fin b, if ψ j = 2 then (-1 : ℂ) else 1) *
                (((Finset.univ.filter fun j : Fin b => ψ j = 0).card.descFactorial m : ℂ) *
                 ((Finset.univ.filter fun j : Fin b => ψ j = 1).card.descFactorial n : ℂ)) := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [hrw, ih m n]
      rw [h0, h1, h2]
      rw [hdesc_succ b (m + n)]
      cases m with
      | zero => cases n <;> simp
      | succ m =>
        cases n with
        | zero => simp
        | succ n =>
          have h1' : m + 1 - 1 + (n + 1) = m + n + 1 := by omega
          have h2' : m + 1 + (n + 1 - 1) = m + n + 1 := by omega
          have h3' : m + 1 + (n + 1) - 1 = m + n + 1 := by omega
          simp only [Nat.succ_ne_zero, ite_false]
          rw [h1', h2', h3']
          push_cast
          ring
    · intro φ
      dsimp only [e]
      rw [Fin.prod_univ_succ]
      have hcard : ∀ c : Fin 3,
          (Finset.univ.filter fun j : Fin (b + 1) => φ j = c).card =
            (if φ 0 = c then 1 else 0) + (Finset.univ.filter fun j : Fin b => φ j.succ = c).card := by
        intro c
        rw [Finset.card_filter, Fin.sum_univ_succ, Finset.card_filter]
      rw [hcard 0, hcard 1]
      rfl

theorem stdLayeredOscillatingSum4D_two_mid_two_pi {b : ℕ} (hb : 1 ≤ b)
    {maxK : ℕ} (hK : 3 ≤ maxK) :
    stdLayeredOscillatingSum4D 2 b 2 maxK (Real.pi * Real.sqrt 6 / 4) =
      16 - 16 * (b : ℂ) + 384 * (b.choose 4 : ℂ) +
        (-1 : ℂ) ^ b * (8 - 8 * (b : ℂ) + 16 * (b.choose 2 : ℂ)) := by
  classical
  rw [stdLayeredOscillatingSum4D_pi_eq_row_sum 2 b 2 hK]
  let F : Finset (Fin b) → Finset (Fin b) → ℂ := fun R0 R1 =>
    ∑ s : Finset (Fin b), (-1 : ℂ) ^ s.card *
      (if (R0 ∩ s).card ≤ 1 then (-1 : ℂ) else 1) *
      (if (R1 ∩ s).card ≤ 1 then (-1 : ℂ) else 1)
  have hF_zero_of_ne_univ : ∀ R0 R1 : Finset (Fin b), R0 ∪ R1 ≠ Finset.univ → F R0 R1 = 0 := by
    intro R0 R1 hne
    have hsub : (R0 ∪ R1)ᶜ.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      apply hne
      ext x
      simp only [Finset.mem_univ, iff_true]
      by_contra hx
      exact Finset.notMem_empty x (h ▸ Finset.mem_compl.mpr hx)
    obtain ⟨j₀, hj₀⟩ := hsub
    have hj0 : j₀ ∉ R0 ∧ j₀ ∉ R1 := by
      have := Finset.mem_compl.mp hj₀
      simpa [Finset.mem_union] using this
    let P0 := (Finset.univ : Finset (Finset (Fin b))).filter fun s => j₀ ∉ s
    let P1 := (Finset.univ : Finset (Finset (Fin b))).filter fun s => j₀ ∈ s
    have hpart : (Finset.univ : Finset (Finset (Fin b))) = P0 ∪ P1 := by
      ext s; simp only [P0, P1, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      tauto
    have hdisj : Disjoint P0 P1 := by
      rw [Finset.disjoint_left]; intro s h0 h1
      exact (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
    dsimp only [F]
    rw [hpart, Finset.sum_union hdisj]
    have hneg : (∑ s ∈ P1, (-1 : ℂ) ^ s.card *
        (if (R0 ∩ s).card ≤ 1 then (-1 : ℂ) else 1) *
        (if (R1 ∩ s).card ≤ 1 then (-1 : ℂ) else 1)) =
        -(∑ s ∈ P0, (-1 : ℂ) ^ s.card *
          (if (R0 ∩ s).card ≤ 1 then (-1 : ℂ) else 1) *
          (if (R1 ∩ s).card ≤ 1 then (-1 : ℂ) else 1)) := by
      rw [← Finset.sum_neg_distrib]
      symm
      refine Finset.sum_bij (fun s _ => insert j₀ s) ?_ ?_ ?_ ?_
      · intro s _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self j₀ s⟩
      · intro s₁ hs₁ s₂ hs₂ heq
        have h1 : j₀ ∉ s₁ := (Finset.mem_filter.mp hs₁).2
        have h2 : j₀ ∉ s₂ := (Finset.mem_filter.mp hs₂).2
        ext x
        by_cases hx : x = j₀
        · subst hx; exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
        · have hm : x ∈ insert j₀ s₁ ↔ x ∈ insert j₀ s₂ := by rw [heq]
          simpa [Finset.mem_insert, hx] using hm
      · intro s hs
        have hmem : j₀ ∈ s := (Finset.mem_filter.mp hs).2
        exact ⟨s.erase j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase j₀ s⟩,
          Finset.insert_erase hmem⟩
      · intro s hs
        have hnot : j₀ ∉ s := (Finset.mem_filter.mp hs).2
        have hi0 : R0 ∩ insert j₀ s = R0 ∩ s := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨hx0, rfl | hxs⟩
            · exact absurd hx0 hj0.1
            · exact ⟨hx0, hxs⟩
          · rintro ⟨hx0, hxs⟩; exact ⟨hx0, Or.inr hxs⟩
        have hi1 : R1 ∩ insert j₀ s = R1 ∩ s := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨hx1, rfl | hxs⟩
            · exact absurd hx1 hj0.2
            · exact ⟨hx1, hxs⟩
          · rintro ⟨hx1, hxs⟩; exact ⟨hx1, Or.inr hxs⟩
        rw [hi0, hi1, Finset.card_insert_of_notMem hnot, pow_succ]
        ring
    rw [hneg, add_neg_cancel]
  have hF_cover : ∀ R0 R1 : Finset (Fin b), R0 ∪ R1 = Finset.univ →
      let p := (R0 \ R1).card
      let q := (R1 \ R0).card
      F R0 R1 =
        if p = 0 ∧ q = 0 then 0
        else if p = 0 ∨ q = 0 then -2 * ((b : ℂ) - 1)
        else 4 * ((p : ℂ) * (q : ℂ) - ((b : ℂ) - 1)) := by
    intro R0 R1 hcov
    let A := R0 \ R1
    let B' := R1 \ R0
    let C' := R0 ∩ R1
    have hdisjAB : Disjoint A B' := Finset.disjoint_left.mpr fun x h1 h2 =>
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    have hdisjAC : Disjoint A C' := Finset.disjoint_left.mpr fun x h1 h2 =>
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
    have hdisjBC : Disjoint B' C' := Finset.disjoint_left.mpr fun x h1 h2 =>
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
    have hR0 : R0 = A ∪ C' := by
      ext x; simp only [A, C', Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hR1 : R1 = B' ∪ C' := by
      ext x; simp only [B', C', Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hcard_sum : A.card + B'.card + C'.card = b := by
      have hu : A ∪ B' ∪ C' = Finset.univ := by
        rw [← hcov]; ext x; simp only [A, B', C', Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
      have h1 : (A ∪ B' ∪ C').card = A.card + B'.card + C'.card := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisjAC, hdisjBC⟩),
          Finset.card_union_of_disjoint hdisjAB]
      rw [← h1, hu, Finset.card_univ, Fintype.card_fin]
    have hexpand : F R0 R1 =
        (∑ s : Finset (Fin b), (-1 : ℂ) ^ s.card) -
        2 * (∑ s ∈ (Finset.univ : Finset (Finset (Fin b))).filter fun s => (R0 ∩ s).card ≤ 1, (-1 : ℂ) ^ s.card) -
        2 * (∑ s ∈ (Finset.univ : Finset (Finset (Fin b))).filter fun s => (R1 ∩ s).card ≤ 1, (-1 : ℂ) ^ s.card) +
        4 * (∑ s ∈ (Finset.univ : Finset (Finset (Fin b))).filter fun s => (R0 ∩ s).card ≤ 1 ∧ (R1 ∩ s).card ≤ 1,
          (-1 : ℂ) ^ s.card) := by
      dsimp only [F]
      have hterm : ∀ s : Finset (Fin b),
          (-1 : ℂ) ^ s.card * (if (R0 ∩ s).card ≤ 1 then (-1 : ℂ) else 1) *
            (if (R1 ∩ s).card ≤ 1 then (-1 : ℂ) else 1) =
          (-1 : ℂ) ^ s.card -
          2 * (if (R0 ∩ s).card ≤ 1 then (-1 : ℂ) ^ s.card else 0) -
          2 * (if (R1 ∩ s).card ≤ 1 then (-1 : ℂ) ^ s.card else 0) +
          4 * (if (R0 ∩ s).card ≤ 1 ∧ (R1 ∩ s).card ≤ 1 then (-1 : ℂ) ^ s.card else 0) := by
        intro s
        by_cases h0 : (R0 ∩ s).card ≤ 1 <;> by_cases h1 : (R1 ∩ s).card ≤ 1 <;>
          simp [h0, h1] <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_filter]
    have hT0 : (∑ s : Finset (Fin b), (-1 : ℂ) ^ s.card) = 0 := by
      have h := sum_powerset_neg_one_pow (Finset.univ : Finset (Fin b))
        (Finset.card_pos.mp (by rw [Finset.card_univ, Fintype.card_fin]; omega))
      simpa [Finset.powerset_univ] using h
    have hT_one : ∀ T : Finset (Fin b),
        (∑ s ∈ (Finset.univ : Finset (Finset (Fin b))).filter fun s => (T ∩ s).card ≤ 1,
          (-1 : ℂ) ^ s.card) =
        if T = Finset.univ then 1 - (b : ℂ) else 0 := by
      intro T
      by_cases hTu : T = Finset.univ
      · subst hTu
        rw [ite_eq_left rfl]
        have h := sum_powerset_card_le_one (Finset.univ : Finset (Fin b))
        simpa [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] using h
      · rw [ite_eq_right hTu]
        have hne : Tᶜ.Nonempty := by
          by_contra h
          rw [Finset.not_nonempty_iff_eq_empty] at h
          apply hTu
          ext x
          simp only [Finset.mem_univ, iff_true]
          by_contra hx
          exact Finset.notMem_empty x (h ▸ Finset.mem_compl.mpr hx)
        have hbij :
            (∑ s ∈ (Finset.univ : Finset (Finset (Fin b))).filter fun s => (T ∩ s).card ≤ 1,
              (-1 : ℂ) ^ s.card) =
            (∑ X ∈ T.powerset.filter fun X => X.card ≤ 1, (-1 : ℂ) ^ X.card) *
            (∑ Y ∈ Tᶜ.powerset, (-1 : ℂ) ^ Y.card) := by
          rw [Finset.sum_mul_sum, ← Finset.sum_product']
          symm
          refine Finset.sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
          · rintro ⟨X, Y⟩ hp
            obtain ⟨hX, hY⟩ := Finset.mem_product.mp hp
            obtain ⟨hXT, hX1⟩ := Finset.mem_filter.mp hX
            have hYT := Finset.mem_powerset.mp hY
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hi : T ∩ (X ∪ Y) = X := by
              ext x; simp only [Finset.mem_inter, Finset.mem_union]
              constructor
              · rintro ⟨hxT, hxX | hxY⟩
                · exact hxX
                · exact absurd hxT (Finset.mem_compl.mp (hYT hxY))
              · intro hxX; exact ⟨Finset.mem_powerset.mp hXT hxX, Or.inl hxX⟩
            rw [hi]; exact hX1
          · rintro ⟨X₁, Y₁⟩ h1 ⟨X₂, Y₂⟩ h2 heq
            have hX1 := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).1
            have hY1 := Finset.mem_powerset.mp (Finset.mem_product.mp h1).2
            have hX2 := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).1
            have hY2 := Finset.mem_powerset.mp (Finset.mem_product.mp h2).2
            refine Prod.ext ?_ ?_
            · ext x
              have := congrArg (fun s : Finset (Fin b) => x ∈ s) heq
              constructor
              · intro hx
                have hm : x ∈ X₂ ∪ Y₂ := (this.mp (Finset.mem_union_left Y₁ hx))
                rcases Finset.mem_union.mp hm with h | h
                · exact h
                · exact absurd (hX1 hx) (Finset.mem_compl.mp (hY2 h))
              · intro hx
                have hm : x ∈ X₁ ∪ Y₁ := (this.mpr (Finset.mem_union_left Y₂ hx))
                rcases Finset.mem_union.mp hm with h | h
                · exact h
                · exact absurd (hX2 hx) (Finset.mem_compl.mp (hY1 h))
            · ext y
              have := congrArg (fun s : Finset (Fin b) => y ∈ s) heq
              constructor
              · intro hy
                have hm : y ∈ X₂ ∪ Y₂ := (this.mp (Finset.mem_union_right X₁ hy))
                rcases Finset.mem_union.mp hm with h | h
                · exact absurd (hX2 h) (Finset.mem_compl.mp (hY1 hy))
                · exact h
              · intro hy
                have hm : y ∈ X₁ ∪ Y₁ := (this.mpr (Finset.mem_union_right X₂ hy))
                rcases Finset.mem_union.mp hm with h | h
                · exact absurd (hX1 h) (Finset.mem_compl.mp (hY2 hy))
                · exact h
          · intro s hs
            refine ⟨(T ∩ s, Tᶜ ∩ s), Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_left,
                (Finset.mem_filter.mp hs).2⟩,
               Finset.mem_powerset.mpr Finset.inter_subset_left⟩, ?_⟩
            ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
          · rintro ⟨X, Y⟩ hp
            have hX := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).1
            have hY := Finset.mem_powerset.mp (Finset.mem_product.mp hp).2
            have hd : Disjoint X Y := Finset.disjoint_left.mpr fun x hx hy =>
              Finset.mem_compl.mp (hY hy) (hX hx)
            rw [Finset.card_union_of_disjoint hd, pow_add]
        rw [hbij, sum_powerset_neg_one_pow Tᶜ hne, mul_zero]
    have hTboth : (∑ s ∈ (Finset.univ : Finset (Finset (Fin b))).filter
          fun s => (R0 ∩ s).card ≤ 1 ∧ (R1 ∩ s).card ≤ 1, (-1 : ℂ) ^ s.card) =
        (1 - (A.card : ℂ)) * (1 - (B'.card : ℂ)) - (C'.card : ℂ) := by
      let S0 := (A.powerset.filter fun X => X.card ≤ 1) ×ˢ (B'.powerset.filter fun Y => Y.card ≤ 1)
      let S1 := C'
      have hbij :
          (∑ s ∈ (Finset.univ : Finset (Finset (Fin b))).filter
            fun s => (R0 ∩ s).card ≤ 1 ∧ (R1 ∩ s).card ≤ 1, (-1 : ℂ) ^ s.card) =
          (∑ p ∈ S0, (-1 : ℂ) ^ (p.1.card + p.2.card)) + ∑ _z ∈ S1, (-1 : ℂ) := by
        let G0 : Finset (Finset (Fin b)) := S0.image fun p => p.1 ∪ p.2
        let G1 : Finset (Finset (Fin b)) := S1.image fun z => {z}
        have hsplit : (Finset.univ : Finset (Finset (Fin b))).filter
            (fun s => (R0 ∩ s).card ≤ 1 ∧ (R1 ∩ s).card ≤ 1) = G0 ∪ G1 := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, G0, G1,
            Finset.mem_image, S0, S1, Finset.mem_product, Finset.mem_powerset]
          constructor
          · rintro ⟨h0, h1⟩
            have hCsub : C' ∩ s ⊆ R0 ∩ s := Finset.inter_subset_inter_right Finset.inter_subset_left
            have hC1 : (C' ∩ s).card ≤ 1 := (Finset.card_le_card hCsub).trans h0
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hC1 with hC0 | hCeq1
            · left
              have hCemp : C' ∩ s = ∅ := Finset.card_eq_zero.mp hC0
              refine ⟨(A ∩ s, B' ∩ s), ⟨⟨Finset.inter_subset_left, ?_⟩, ⟨Finset.inter_subset_left, ?_⟩⟩, ?_⟩
              · exact (Finset.card_le_card (Finset.inter_subset_inter_right (by rw [hR0]; exact Finset.subset_union_left))).trans h0
              · exact (Finset.card_le_card (Finset.inter_subset_inter_right (by rw [hR1]; exact Finset.subset_union_left))).trans h1
              · ext x
                simp only [Finset.mem_union, Finset.mem_inter, A, B', Finset.mem_sdiff]
                constructor
                · rintro (⟨⟨_, _⟩, hxs⟩ | ⟨⟨_, _⟩, hxs⟩) <;> exact hxs
                · intro hxs
                  have hcovx : x ∈ R0 ∪ R1 := hcov.symm ▸ Finset.mem_univ x
                  have hnotC : ¬ (x ∈ R0 ∧ x ∈ R1) := fun h =>
                    Finset.notMem_empty x (hCemp ▸ Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr h, hxs⟩)
                  rcases Finset.mem_union.mp hcovx with h | h
                  · exact Or.inl ⟨⟨h, fun h' => hnotC ⟨h, h'⟩⟩, hxs⟩
                  · exact Or.inr ⟨⟨h, fun h' => hnotC ⟨h', h⟩⟩, hxs⟩
            · right
              obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hCeq1
              have hzmem : z ∈ C' ∩ s := hz ▸ Finset.mem_singleton_self z
              obtain ⟨hzC, hzs⟩ := Finset.mem_inter.mp hzmem
              refine ⟨z, hzC, ?_⟩
              ext x
              simp only [Finset.mem_singleton]
              constructor
              · rintro rfl; exact hzs
              · intro hxs
                have hcovx : x ∈ R0 ∪ R1 := hcov.symm ▸ Finset.mem_univ x
                rcases Finset.mem_union.mp hcovx with hx0 | hx1
                · have hsub1 : ({x, z} : Finset (Fin b)) ⊆ R0 ∩ s := by
                    intro t ht
                    rcases Finset.mem_insert.mp ht with rfl | ht'
                    · exact Finset.mem_inter.mpr ⟨hx0, hxs⟩
                    · rw [Finset.mem_singleton.mp ht']
                      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hzC).1, hzs⟩
                  by_contra hne
                  have hc2 : ({x, z} : Finset (Fin b)).card = 2 := Finset.card_pair hne
                  have := Finset.card_le_card hsub1
                  omega
                · have hsub1 : ({x, z} : Finset (Fin b)) ⊆ R1 ∩ s := by
                    intro t ht
                    rcases Finset.mem_insert.mp ht with rfl | ht'
                    · exact Finset.mem_inter.mpr ⟨hx1, hxs⟩
                    · rw [Finset.mem_singleton.mp ht']
                      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hzC).2, hzs⟩
                  by_contra hne
                  have hc2 : ({x, z} : Finset (Fin b)).card = 2 := Finset.card_pair hne
                  have := Finset.card_le_card hsub1
                  omega
          · rintro (⟨⟨X, Y⟩, ⟨⟨hXA, hX1⟩, ⟨hYB, hY1⟩⟩, rfl⟩ | ⟨z, hzC, rfl⟩)
            · have hi0 : R0 ∩ (X ∪ Y) = X := by
                ext x; simp only [Finset.mem_inter, Finset.mem_union]
                constructor
                · rintro ⟨hx0, hxX | hxY⟩
                  · exact hxX
                  · exact absurd hx0 (Finset.mem_sdiff.mp (hYB hxY)).2
                · intro hxX; exact ⟨(Finset.mem_sdiff.mp (hXA hxX)).1, Or.inl hxX⟩
              have hi1 : R1 ∩ (X ∪ Y) = Y := by
                ext x; simp only [Finset.mem_inter, Finset.mem_union]
                constructor
                · rintro ⟨hx1, hxX | hxY⟩
                  · exact absurd hx1 (Finset.mem_sdiff.mp (hXA hxX)).2
                  · exact hxY
                · intro hxY; exact ⟨(Finset.mem_sdiff.mp (hYB hxY)).1, Or.inr hxY⟩
              rw [hi0, hi1]; exact ⟨hX1, hY1⟩
            · constructor
              · exact (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
              · exact (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
        have hdisjG : Disjoint G0 G1 := by
          rw [Finset.disjoint_left]
          intro s hs0 hs1
          obtain ⟨⟨X, Y⟩, hp, rfl⟩ := Finset.mem_image.mp hs0
          obtain ⟨z, hzC, hzeq⟩ := Finset.mem_image.mp hs1
          have hXA := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).1
          have hYB := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).1
          have hzm : z ∈ X ∪ Y := hzeq ▸ Finset.mem_singleton_self z
          rcases Finset.mem_union.mp hzm with hzX | hzY
          · exact Finset.disjoint_left.mp hdisjAC (hXA hzX) hzC
          · exact Finset.disjoint_left.mp hdisjBC (hYB hzY) hzC
        rw [hsplit, Finset.sum_union hdisjG]
        congr 1
        · dsimp only [G0]
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun p hp => ?_
            have hXA := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).1
            have hYB := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).1
            have hd : Disjoint p.1 p.2 := Disjoint.mono hXA hYB hdisjAB
            rw [Finset.card_union_of_disjoint hd]
          · rintro ⟨X₁, Y₁⟩ h1 ⟨X₂, Y₂⟩ h2 heq
            have hX1 := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).1
            have hY1 := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp h1).2).1
            have hX2 := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).1
            have hY2 := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp h2).2).1
            refine Prod.ext ?_ ?_
            · ext x
              have := congrArg (fun s : Finset (Fin b) => x ∈ s) heq
              constructor
              · intro hx
                rcases Finset.mem_union.mp (this.mp (Finset.mem_union_left Y₁ hx)) with h | h
                · exact h
                · exact absurd (hY2 h) (Finset.disjoint_left.mp hdisjAB (hX1 hx))
              · intro hx
                rcases Finset.mem_union.mp (this.mpr (Finset.mem_union_left Y₂ hx)) with h | h
                · exact h
                · exact absurd (hY1 h) (Finset.disjoint_left.mp hdisjAB (hX2 hx))
            · ext y
              have := congrArg (fun s : Finset (Fin b) => y ∈ s) heq
              constructor
              · intro hy
                rcases Finset.mem_union.mp (this.mp (Finset.mem_union_right X₁ hy)) with h | h
                · exact absurd (hX2 h) (Finset.disjoint_right.mp hdisjAB (hY1 hy))
                · exact h
              · intro hy
                rcases Finset.mem_union.mp (this.mpr (Finset.mem_union_right X₂ hy)) with h | h
                · exact absurd (hX1 h) (Finset.disjoint_right.mp hdisjAB (hY2 hy))
                · exact h
        · dsimp only [G1]
          rw [Finset.sum_image (fun x _ y _ h => Finset.singleton_injective h)]
          simp
      rw [hbij]
      have hS0 : (∑ p ∈ S0, (-1 : ℂ) ^ (p.1.card + p.2.card)) =
          (1 - (A.card : ℂ)) * (1 - (B'.card : ℂ)) := by
        dsimp only [S0]
        rw [Finset.sum_product]
        simp_rw [pow_add, ← Finset.mul_sum, sum_powerset_card_le_one, ← Finset.sum_mul]
        rw [sum_powerset_card_le_one]
      rw [hS0, Finset.sum_const, nsmul_eq_mul]
      ring
    have hR0u : R0 = Finset.univ ↔ B'.card = 0 := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
      constructor
      · intro h; rw [h]; exact Finset.subset_univ _
      · intro h; rw [← hcov, Finset.union_eq_left.mpr h]
    have hR1u : R1 = Finset.univ ↔ A.card = 0 := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
      constructor
      · intro h; rw [h]; exact Finset.subset_univ _
      · intro h; rw [← hcov, Finset.union_eq_right.mpr h]
    rw [hexpand, hT0, hT_one R0, hT_one R1, hTboth]
    have hCcast : (C'.card : ℂ) = (b : ℂ) - (A.card : ℂ) - (B'.card : ℂ) := by
      have h : ((A.card + B'.card + C'.card : ℕ) : ℂ) = (b : ℂ) := by exact_mod_cast hcard_sum
      push_cast at h; linear_combination h
    dsimp only
    change (0 - 2 * (if R0 = Finset.univ then 1 - (b : ℂ) else 0) -
        2 * (if R1 = Finset.univ then 1 - (b : ℂ) else 0)) +
        4 * ((1 - (A.card : ℂ)) * (1 - (B'.card : ℂ)) - (C'.card : ℂ)) =
      if A.card = 0 ∧ B'.card = 0 then 0
      else if A.card = 0 ∨ B'.card = 0 then -2 * ((b : ℂ) - 1)
      else 4 * ((A.card : ℂ) * (B'.card : ℂ) - ((b : ℂ) - 1))
    by_cases hA0 : A.card = 0 <;> by_cases hB0 : B'.card = 0
    · rw [ite_eq_left (hR0u.mpr hB0), ite_eq_left (hR1u.mpr hA0),
        ite_eq_left ⟨hA0, hB0⟩, hCcast, hA0, hB0]
      push_cast; ring
    · rw [ite_eq_right (mt hR0u.mp hB0), ite_eq_left (hR1u.mpr hA0),
        ite_eq_right (by tauto : ¬ (A.card = 0 ∧ B'.card = 0)),
        ite_eq_left (Or.inl hA0), hCcast, hA0]
      push_cast; ring
    · rw [ite_eq_left (hR0u.mpr hB0), ite_eq_right (mt hR1u.mp hA0),
        ite_eq_right (by tauto : ¬ (A.card = 0 ∧ B'.card = 0)),
        ite_eq_left (Or.inr hB0), hCcast, hB0]
      push_cast; ring
    · rw [ite_eq_right (mt hR0u.mp hB0), ite_eq_right (mt hR1u.mp hA0),
        ite_eq_right (by tauto : ¬ (A.card = 0 ∧ B'.card = 0)),
        ite_eq_right (by tauto : ¬ (A.card = 0 ∨ B'.card = 0)), hCcast]
      ring
  have hsum_eq :
      ((-1 : ℂ) ^ (2 + b + 2) *
        ∑ R : Fin 2 → Finset (Fin b),
          (-1 : ℂ) ^ (∑ i : Fin 2, (R i).card) *
            (∑ s : Finset (Fin b), (-1 : ℂ) ^ s.card *
              ∏ i : Fin 2, (if (R i ∩ s).card ≤ 1 then (-1 : ℂ) else 1)) ^ 2) =
      ∑ φ : Fin b → Fin 3,
        (∏ j : Fin b, if φ j = 2 then (-1 : ℂ) else 1) *
          (let p := (Finset.univ.filter fun j : Fin b => φ j = 0).card
           let q := (Finset.univ.filter fun j : Fin b => φ j = 1).card
           (if p = 0 ∧ q = 0 then (0 : ℂ)
            else if p = 0 ∨ q = 0 then -2 * ((b : ℂ) - 1)
            else 4 * ((p : ℂ) * (q : ℂ) - ((b : ℂ) - 1))) ^ 2) := by
    rw [Finset.mul_sum]
    have hsplit : (∑ R : Fin 2 → Finset (Fin b),
        (-1 : ℂ) ^ (2 + b + 2) *
          ((-1 : ℂ) ^ (∑ i : Fin 2, (R i).card) *
            (∑ s : Finset (Fin b), (-1 : ℂ) ^ s.card *
              ∏ i : Fin 2, (if (R i ∩ s).card ≤ 1 then (-1 : ℂ) else 1)) ^ 2)) =
        ∑ R ∈ (Finset.univ : Finset (Fin 2 → Finset (Fin b))).filter (fun R => R 0 ∪ R 1 = Finset.univ),
          (-1 : ℂ) ^ (2 + b + 2) * ((-1 : ℂ) ^ ((R 0).card + (R 1).card) * F (R 0) (R 1) ^ 2) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun R _ => ?_
      have hFi : (∑ s : Finset (Fin b), (-1 : ℂ) ^ s.card *
          ∏ i : Fin 2, (if (R i ∩ s).card ≤ 1 then (-1 : ℂ) else 1)) = F (R 0) (R 1) := by
        dsimp only [F]
        refine Finset.sum_congr rfl fun s _ => by rw [Fin.prod_univ_two]; ring
      rw [Fin.sum_univ_two, hFi]
      by_cases hcov : R 0 ∪ R 1 = Finset.univ
      · rw [ite_eq_left hcov]
      · rw [ite_eq_right hcov, hF_zero_of_ne_univ (R 0) (R 1) hcov, zero_pow (by decide),
          mul_zero, mul_zero]
    rw [hsplit]
    symm
    refine Finset.sum_bij
      (fun φ _ => ![Finset.univ.filter fun j : Fin b => φ j ≠ 1,
                    Finset.univ.filter fun j : Fin b => φ j ≠ 0])
      ?_ ?_ ?_ ?_
    · intro φ _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      ext j
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      generalize φ j = x
      fin_cases x <;> decide
    · intro φ₁ _ φ₂ _ heq
      have h0 := congrFun heq 0
      have h1 := congrFun heq 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      funext j
      have m0 : φ₁ j ≠ 1 ↔ φ₂ j ≠ 1 := by
        have := congrArg (fun s : Finset (Fin b) => j ∈ s) h0
        simpa using this
      have m1 : φ₁ j ≠ 0 ↔ φ₂ j ≠ 0 := by
        have := congrArg (fun s : Finset (Fin b) => j ∈ s) h1
        simpa using this
      generalize φ₁ j = x₁ at m0 m1
      generalize φ₂ j = x₂ at m0 m1
      fin_cases x₁ <;> fin_cases x₂ <;> simp_all
    · intro R hR
      have hcov : R 0 ∪ R 1 = Finset.univ := (Finset.mem_filter.mp hR).2
      let φ : Fin b → Fin 3 := fun j =>
        if j ∈ R 0 ∧ j ∈ R 1 then 2 else if j ∈ R 0 then 0 else 1
      refine ⟨φ, Finset.mem_univ _, ?_⟩
      funext i
      fin_cases i
      · ext j
        by_cases h0 : j ∈ R 0 <;> by_cases h1 : j ∈ R 1 <;> simp [φ, h0, h1]
      · ext j
        have hcovj : j ∈ R 0 ∨ j ∈ R 1 := Finset.mem_union.mp (hcov.symm ▸ Finset.mem_univ j)
        by_cases h0 : j ∈ R 0
        · by_cases h1 : j ∈ R 1 <;> simp [φ, h0, h1]
        · have h1 : j ∈ R 1 := hcovj.resolve_left h0
          simp [φ, h0, h1]
    · intro φ _
      let R0 := Finset.univ.filter fun j : Fin b => φ j ≠ 1
      let R1 := Finset.univ.filter fun j : Fin b => φ j ≠ 0
      have hcov : R0 ∪ R1 = Finset.univ := by
        ext j; simp only [R0, R1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        generalize φ j = x; fin_cases x <;> decide
      have hs0 : R0 \ R1 = Finset.univ.filter fun j : Fin b => φ j = 0 := by
        ext j; simp only [R0, R1, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
        generalize φ j = x; fin_cases x <;> decide
      have hs1 : R1 \ R0 = Finset.univ.filter fun j : Fin b => φ j = 1 := by
        ext j; simp only [R0, R1, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
        generalize φ j = x; fin_cases x <;> decide
      have hs2 : R0 ∩ R1 = Finset.univ.filter fun j : Fin b => φ j = 2 := by
        ext j; simp only [R0, R1, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
        generalize φ j = x; fin_cases x <;> decide
      have hsumc : R0.card + R1.card = b + (Finset.univ.filter fun j : Fin b => φ j = 2).card := by
        have h := Finset.card_union_add_card_inter R0 R1
        rw [hcov, Finset.card_univ, Fintype.card_fin, hs2] at h
        omega
      have hprod_sign : (∏ j : Fin b, if φ j = 2 then (-1 : ℂ) else 1) =
          (-1 : ℂ) ^ (2 + b + 2) * (-1 : ℂ) ^ (R0.card + R1.card) := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hsumc, ← pow_add]
        have hev : (2 + b + 2) + (b + (Finset.univ.filter fun j : Fin b => φ j = 2).card) =
            2 * (b + 2) + (Finset.univ.filter fun j : Fin b => φ j = 2).card := by omega
        rw [hev, pow_add, pow_mul]
        norm_num
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      change (∏ j : Fin b, if φ j = 2 then (-1 : ℂ) else 1) * _ =
        (-1 : ℂ) ^ (2 + b + 2) * ((-1 : ℂ) ^ (R0.card + R1.card) * F R0 R1 ^ 2)
      rw [← mul_assoc, ← hprod_sign, hF_cover R0 R1 hcov, hs0, hs1]
  rw [hsum_eq]
  have hsplit_bb :
      (∑ φ : Fin b → Fin 3,
        (∏ j : Fin b, if φ j = 2 then (-1 : ℂ) else 1) *
          (let p := (Finset.univ.filter fun j : Fin b => φ j = 0).card
           let q := (Finset.univ.filter fun j : Fin b => φ j = 1).card
           (if p = 0 ∧ q = 0 then (0 : ℂ)
            else if p = 0 ∨ q = 0 then -2 * ((b : ℂ) - 1)
            else 4 * ((p : ℂ) * (q : ℂ) - ((b : ℂ) - 1))) ^ 2)) =
      (∑ φ : Fin b → Fin 3,
        (∏ j : Fin b, if φ j = 2 then (-1 : ℂ) else 1) *
          (4 * (((Finset.univ.filter fun j : Fin b => φ j = 0).card : ℂ) *
                ((Finset.univ.filter fun j : Fin b => φ j = 1).card : ℂ) - ((b : ℂ) - 1))) ^ 2) +
      (∑ φ : Fin b → Fin 3,
        (∏ j : Fin b, if φ j = 2 then (-1 : ℂ) else 1) *
          (let p := (Finset.univ.filter fun j : Fin b => φ j = 0).card
           let q := (Finset.univ.filter fun j : Fin b => φ j = 1).card
           (if p = 0 then -12 * ((b : ℂ) - 1) ^ 2 else 0) +
           (if q = 0 then -12 * ((b : ℂ) - 1) ^ 2 else 0) +
           (if p = 0 ∧ q = 0 then 8 * ((b : ℂ) - 1) ^ 2 else 0))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [← mul_add]
    congr 1
    set p := (Finset.univ.filter fun j : Fin b => φ j = 0).card
    set q := (Finset.univ.filter fun j : Fin b => φ j = 1).card
    by_cases hp : p = 0 <;> by_cases hq : q = 0 <;> simp [hp, hq] <;> ring
  rw [hsplit_bb]
  have hbulk :
      (∑ φ : Fin b → Fin 3,
        (∏ j : Fin b, if φ j = 2 then (-1 : ℂ) else 1) *
          (4 * (((Finset.univ.filter fun j : Fin b => φ j = 0).card : ℂ) *
                ((Finset.univ.filter fun j : Fin b => φ j = 1).card : ℂ) - ((b : ℂ) - 1))) ^ 2) =
      16 - 16 * (b : ℂ) + 384 * (b.choose 4 : ℂ) := by
    have hpoly : ∀ p q : ℕ,
        (4 * ((p : ℂ) * (q : ℂ) - ((b : ℂ) - 1))) ^ 2 =
        16 * ((p.descFactorial 2 : ℂ) * (q.descFactorial 2 : ℂ)) +
        16 * ((p.descFactorial 2 : ℂ) * (q.descFactorial 1 : ℂ)) +
        16 * ((p.descFactorial 1 : ℂ) * (q.descFactorial 2 : ℂ)) +
        (16 - 32 * ((b : ℂ) - 1)) * ((p.descFactorial 1 : ℂ) * (q.descFactorial 1 : ℂ)) +
        16 * ((b : ℂ) - 1) ^ 2 * ((p.descFactorial 0 : ℂ) * (q.descFactorial 0 : ℂ)) := by
      intro p q
      have hd2 : ∀ x : ℕ, (x.descFactorial 2 : ℂ) = (x : ℂ) * ((x : ℂ) - 1) := fun x => by
        cases x with
        | zero => simp
        | succ x =>
          simp only [Nat.descFactorial_succ, Nat.descFactorial_zero,
            Nat.sub_zero, Nat.succ_sub_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          ring
      simp only [hd2, Nat.descFactorial_one, Nat.descFactorial_zero, Nat.cast_one]
      ring
    simp_rw [hpoly, mul_add, Finset.sum_add_distrib]
    have hfac : ∀ (c : ℂ) (m n : ℕ),
        (∑ φ : Fin b → Fin 3,
          (∏ j : Fin b, if φ j = 2 then (-1 : ℂ) else 1) *
            (c * (((Finset.univ.filter fun j : Fin b => φ j = 0).card.descFactorial m : ℂ) *
                  ((Finset.univ.filter fun j : Fin b => φ j = 1).card.descFactorial n : ℂ)))) =
        c * (b.descFactorial (m + n) : ℂ) := by
      intro c m n
      rw [← sum_fin3_desc_weights b m n, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hfac 16 2 2, hfac 16 2 1, hfac 16 1 2, hfac (16 - 32 * ((b : ℂ) - 1)) 1 1,
      hfac (16 * ((b : ℂ) - 1) ^ 2) 0 0]
    have hd4 : (b.descFactorial 4 : ℂ) = 24 * (b.choose 4 : ℂ) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      norm_num
    have hd3 : (b.descFactorial 3 : ℂ) = (b : ℂ) * ((b : ℂ) - 1) * ((b : ℂ) - 2) := by
      rcases b with _ | _ | b
      · simp
      · simp
      · simp only [Nat.descFactorial_succ, Nat.descFactorial_zero]
        push_cast; ring
    have hd2 : (b.descFactorial 2 : ℂ) = (b : ℂ) * ((b : ℂ) - 1) := by
      cases b with
      | zero => simp
      | succ b =>
        simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.succ_sub_one]
        push_cast; ring
    rw [hd4, hd3, hd2, Nat.descFactorial_zero, Nat.cast_one]
    ring
  have hbdy :
      (∑ φ : Fin b → Fin 3,
        (∏ j : Fin b, if φ j = 2 then (-1 : ℂ) else 1) *
          (let p := (Finset.univ.filter fun j : Fin b => φ j = 0).card
           let q := (Finset.univ.filter fun j : Fin b => φ j = 1).card
           (if p = 0 then -12 * ((b : ℂ) - 1) ^ 2 else 0) +
           (if q = 0 then -12 * ((b : ℂ) - 1) ^ 2 else 0) +
           (if p = 0 ∧ q = 0 then 8 * ((b : ℂ) - 1) ^ 2 else 0))) =
      (-1 : ℂ) ^ b * (8 - 8 * (b : ℂ) + 16 * (b.choose 2 : ℂ)) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    have hp0 : (∑ φ : Fin b → Fin 3,
        (∏ j : Fin b, if φ j = 2 then (-1 : ℂ) else 1) *
          if (Finset.univ.filter fun j : Fin b => φ j = 0).card = 0 then -12 * ((b : ℂ) - 1) ^ 2 else 0) = 0 := by
      have hfil : (∑ φ : Fin b → Fin 3,
          (∏ j : Fin b, if φ j = 2 then (-1 : ℂ) else 1) *
            if (Finset.univ.filter fun j : Fin b => φ j = 0).card = 0 then -12 * ((b : ℂ) - 1) ^ 2 else 0) =
          (-12 * ((b : ℂ) - 1) ^ 2) *
            ∑ φ ∈ Fintype.piFinset (fun _ : Fin b => ({(1 : Fin 3), (2 : Fin 3)} : Finset (Fin 3))),
              ∏ j : Fin b, if φ j = 2 then (-1 : ℂ) else 1 := by
        rw [Finset.mul_sum]
        symm
        refine (Finset.sum_congr rfl fun φ hφ => ?_).trans
          (Finset.sum_subset (Finset.subset_univ _) fun φ _ hnot => ?_)
        · have hc0 : (Finset.univ.filter fun j : Fin b => φ j = 0).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro j _ h0
            have hm := Fintype.mem_piFinset.mp hφ j
            rw [h0] at hm
            simp at hm
          rw [ite_eq_left hc0, mul_comm]
        · have hne : (Finset.univ.filter fun j : Fin b => φ j = 0).card ≠ 0 := by
            intro hc
            apply hnot
            refine Fintype.mem_piFinset.mpr fun j => ?_
            have h0 : φ j ≠ 0 := fun h =>
              Finset.notMem_empty j ((Finset.card_eq_zero.mp hc) ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            generalize φ j = x at h0
            fin_cases x
            · exact absurd rfl h0
            · decide
            · decide
          rw [ite_eq_right hne, mul_zero]
      rw [hfil, ← Finset.prod_univ_sum (t := fun _ : Fin b => ({(1 : Fin 3), (2 : Fin 3)} : Finset (Fin 3)))
        (f := fun (_ : Fin b) (x : Fin 3) => if x = 2 then (-1 : ℂ) else 1)]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hs : ∑ x ∈ ({(1 : Fin 3), (2 : Fin 3)} : Finset (Fin 3)),
          (if x = 2 then (-1 : ℂ) else 1) = 0 := by
        rw [Finset.sum_pair (by decide)]; norm_num
      rw [hs, zero_pow (by omega), mul_zero]
    have hq0 : (∑ φ : Fin b → Fin 3,
        (∏ j : Fin b, if φ j = 2 then (-1 : ℂ) else 1) *
          if (Finset.univ.filter fun j : Fin b => φ j = 1).card = 0 then -12 * ((b : ℂ) - 1) ^ 2 else 0) = 0 := by
      have hfil : (∑ φ : Fin b → Fin 3,
          (∏ j : Fin b, if φ j = 2 then (-1 : ℂ) else 1) *
            if (Finset.univ.filter fun j : Fin b => φ j = 1).card = 0 then -12 * ((b : ℂ) - 1) ^ 2 else 0) =
          (-12 * ((b : ℂ) - 1) ^ 2) *
            ∑ φ ∈ Fintype.piFinset (fun _ : Fin b => ({(0 : Fin 3), (2 : Fin 3)} : Finset (Fin 3))),
              ∏ j : Fin b, if φ j = 2 then (-1 : ℂ) else 1 := by
        rw [Finset.mul_sum]
        symm
        refine (Finset.sum_congr rfl fun φ hφ => ?_).trans
          (Finset.sum_subset (Finset.subset_univ _) fun φ _ hnot => ?_)
        · have hc0 : (Finset.univ.filter fun j : Fin b => φ j = 1).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro j _ h1
            have hm := Fintype.mem_piFinset.mp hφ j
            rw [h1] at hm
            simp at hm
          rw [ite_eq_left hc0, mul_comm]
        · have hne : (Finset.univ.filter fun j : Fin b => φ j = 1).card ≠ 0 := by
            intro hc
            apply hnot
            refine Fintype.mem_piFinset.mpr fun j => ?_
            have h1 : φ j ≠ 1 := fun h =>
              Finset.notMem_empty j ((Finset.card_eq_zero.mp hc) ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            generalize φ j = x at h1
            fin_cases x
            · decide
            · exact absurd rfl h1
            · decide
          rw [ite_eq_right hne, mul_zero]
      rw [hfil, ← Finset.prod_univ_sum (t := fun _ : Fin b => ({(0 : Fin 3), (2 : Fin 3)} : Finset (Fin 3)))
        (f := fun (_ : Fin b) (x : Fin 3) => if x = 2 then (-1 : ℂ) else 1)]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hs : ∑ x ∈ ({(0 : Fin 3), (2 : Fin 3)} : Finset (Fin 3)),
          (if x = 2 then (-1 : ℂ) else 1) = 0 := by
        rw [Finset.sum_pair (by decide)]; norm_num
      rw [hs, zero_pow (by omega), mul_zero]
    have hpq0 : (∑ φ : Fin b → Fin 3,
        (∏ j : Fin b, if φ j = 2 then (-1 : ℂ) else 1) *
          if (Finset.univ.filter fun j : Fin b => φ j = 0).card = 0 ∧
             (Finset.univ.filter fun j : Fin b => φ j = 1).card = 0
          then 8 * ((b : ℂ) - 1) ^ 2 else 0) =
        (-1 : ℂ) ^ b * (8 * ((b : ℂ) - 1) ^ 2) := by
      rw [Finset.sum_eq_single (fun _ : Fin b => (2 : Fin 3))]
      · have h0 : (Finset.univ.filter fun _ : Fin b => (2 : Fin 3) = 0).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro _ _; decide
        have h1 : (Finset.univ.filter fun _ : Fin b => (2 : Fin 3) = 1).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro _ _; decide
        rw [ite_eq_left ⟨h0, h1⟩, Finset.prod_congr rfl (fun _ _ => ite_eq_left rfl),
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      · intro φ _ hne
        have hnot : ¬ ((Finset.univ.filter fun j : Fin b => φ j = 0).card = 0 ∧
            (Finset.univ.filter fun j : Fin b => φ j = 1).card = 0) := by
          rintro ⟨h0, h1⟩
          apply hne
          funext j
          have hn0 : φ j ≠ 0 := fun h =>
            Finset.notMem_empty j ((Finset.card_eq_zero.mp h0) ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hn1 : φ j ≠ 1 := fun h =>
            Finset.notMem_empty j ((Finset.card_eq_zero.mp h1) ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          generalize φ j = x at hn0 hn1
          fin_cases x
          · exact absurd rfl hn0
          · exact absurd rfl hn1
          · rfl
        rw [ite_eq_right hnot, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hp0, hq0, hpq0, zero_add, zero_add]
    have hch2 : 2 * (b.choose 2 : ℂ) = (b : ℂ) * ((b : ℂ) - 1) := by
      have hnat : 2 * b.choose 2 = b * (b - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self b).two_dvd]
      have hC : ((2 * b.choose 2 : ℕ) : ℂ) = ((b * (b - 1) : ℕ) : ℂ) := by exact_mod_cast hnat
      push_cast [Nat.cast_sub hb] at hC
      exact hC
    linear_combination (-1 : ℂ) ^ b * (-8 * hch2)
  rw [hbulk, hbdy]

theorem witness_k1_k2_exact_pi :
    ‖stdLayeredOscillatingSum4D 1 2 1 3 (Real.pi * Real.sqrt 6 / 4)‖ = 2 ∧
    ‖stdLayeredOscillatingSum4D 2 4 2 3 (Real.pi * Real.sqrt 6 / 4)‖ = 408 ∧
    ‖stdFullLayeredOscillatingSum4D 1 2 1 3 (Real.pi * Real.sqrt 6 / 4)‖ = 1 := by
  have h1 := stdLayeredOscillatingSum4D_one_mid_one_pi (b := 2) (by decide) (maxK := 3) (by decide)
  have h2 := stdLayeredOscillatingSum4D_two_mid_two_pi (b := 4) (by decide) (maxK := 3) (by decide)
  refine ⟨?_, ?_, h1.2⟩
  · rw [h1.1]
    norm_num
  · rw [h2, show Nat.choose 4 4 = 1 by decide, show Nat.choose 4 2 = 6 by decide]
    norm_num

theorem stdLayeredOscillatingSum4D_mid_one_pi (a c : ℕ)
    {maxK : ℕ} (hK : 3 ≤ maxK) :
    stdLayeredOscillatingSum4D (a + 1) 1 (c + 1) maxK (Real.pi * Real.sqrt 6 / 4) = 0 := by
  rw [stdLayeredOscillatingSum4D_pi_eq_row_sum (a + 1) 1 (c + 1) hK]
  have hF0 : ∀ R : Fin (a + 1) → Finset (Fin 1),
      (∑ s : Finset (Fin 1), (-1 : ℂ) ^ s.card *
        ∏ i : Fin (a + 1), if (R i ∩ s).card ≤ 1 then (-1 : ℂ) else 1) = 0 := by
    intro R
    have hconst : ∀ s : Finset (Fin 1),
        (∏ i : Fin (a + 1), if (R i ∩ s).card ≤ 1 then (-1 : ℂ) else 1) = (-1 : ℂ) ^ (a + 1) := by
      intro s
      have hall : ∀ i : Fin (a + 1), (R i ∩ s).card ≤ 1 := fun i =>
        (Finset.card_le_univ _).trans (by simp)
      rw [Finset.prod_congr rfl fun i _ => ite_eq_left (hall i),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp_rw [hconst, ← Finset.sum_mul]
    have hsum : (∑ s : Finset (Fin 1), (-1 : ℂ) ^ s.card) = 0 := by
      have h := sum_powerset_neg_one_pow (Finset.univ : Finset (Fin 1)) ⟨0, Finset.mem_univ _⟩
      simpa only [Finset.powerset_univ] using h
    rw [hsum, zero_mul]
  simp_rw [hF0, zero_pow (Nat.succ_ne_zero c), mul_zero, Finset.sum_const_zero, mul_zero]

theorem stdLayeredOscillatingSum4D_mid_two_pi (a c : ℕ)
    {maxK : ℕ} (hK : 3 ≤ maxK) :
    stdLayeredOscillatingSum4D (a + 1) 2 (c + 1) maxK (Real.pi * Real.sqrt 6 / 4) =
      (-1 : ℂ) ^ ((a + 1) * (c + 1) + 1) * (2 : ℂ) ^ (a + c + 1) ∧
    ‖stdLayeredOscillatingSum4D (a + 1) 2 (c + 1) maxK (Real.pi * Real.sqrt 6 / 4)‖ =
      (2 : ℝ) ^ (a + c + 1) := by
  classical
  have hval : stdLayeredOscillatingSum4D (a + 1) 2 (c + 1) maxK (Real.pi * Real.sqrt 6 / 4) =
      (-1 : ℂ) ^ ((a + 1) * (c + 1) + 1) * (2 : ℂ) ^ (a + c + 1) := by
    rw [stdLayeredOscillatingSum4D_pi_eq_row_sum (a + 1) 2 (c + 1) hK]
    have hF : ∀ R : Fin (a + 1) → Finset (Fin 2),
        (∑ s : Finset (Fin 2), (-1 : ℂ) ^ s.card *
          ∏ i : Fin (a + 1), if (R i ∩ s).card ≤ 1 then (-1 : ℂ) else 1) =
        (-1 : ℂ) ^ (a + 1) *
          ((∏ i : Fin (a + 1), if R i = Finset.univ then (-1 : ℂ) else 1) - 1) := by
      intro R
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Finset.univ : Finset (Fin 2)))]
      have hnotu : ∀ s ∈ (Finset.univ : Finset (Finset (Fin 2))).erase Finset.univ,
          (∏ i : Fin (a + 1), if (R i ∩ s).card ≤ 1 then (-1 : ℂ) else 1) = (-1 : ℂ) ^ (a + 1) := by
        intro s hs
        have hsne : s ≠ Finset.univ := (Finset.mem_erase.mp hs).1
        have hsc : s.card ≤ 1 := by
          have hlt : s.card < 2 := by
            have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hsne)
            simpa [Finset.card_univ, Fintype.card_fin] using this
          omega
        have hall : ∀ i : Fin (a + 1), (R i ∩ s).card ≤ 1 := fun i =>
          (Finset.card_le_card Finset.inter_subset_right).trans hsc
        rw [Finset.prod_congr rfl fun i _ => ite_eq_left (hall i),
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hrest : (∑ s ∈ (Finset.univ : Finset (Finset (Fin 2))).erase Finset.univ,
          (-1 : ℂ) ^ s.card *
            ∏ i : Fin (a + 1), if (R i ∩ s).card ≤ 1 then (-1 : ℂ) else 1) =
          -((-1 : ℂ) ^ (a + 1)) := by
        rw [Finset.sum_congr rfl fun s hs => by rw [hnotu s hs], ← Finset.sum_mul]
        have htot : (∑ s : Finset (Fin 2), (-1 : ℂ) ^ s.card) = 0 := by
          have h := sum_powerset_neg_one_pow (Finset.univ : Finset (Fin 2)) ⟨0, Finset.mem_univ _⟩
          simpa only [Finset.powerset_univ] using h
        have hsum_er : (∑ s ∈ (Finset.univ : Finset (Finset (Fin 2))).erase Finset.univ,
            (-1 : ℂ) ^ s.card) = -1 := by
          have := Finset.add_sum_erase (Finset.univ : Finset (Finset (Fin 2)))
            (fun s => (-1 : ℂ) ^ s.card) (Finset.mem_univ Finset.univ)
          rw [htot, Finset.card_univ, Fintype.card_fin] at this
          linear_combination this
        rw [hsum_er]
        ring
      have hu : (-1 : ℂ) ^ (Finset.univ : Finset (Fin 2)).card *
          (∏ i : Fin (a + 1), if (R i ∩ Finset.univ).card ≤ 1 then (-1 : ℂ) else 1) =
          (-1 : ℂ) ^ (a + 1) * (∏ i : Fin (a + 1), if R i = Finset.univ then (-1 : ℂ) else 1) := by
        rw [Finset.card_univ, Fintype.card_fin, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_mul,
          show (-1 : ℂ) ^ (a + 1) = ∏ _i : Fin (a + 1), (-1 : ℂ) by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin],
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Finset.inter_univ]
        by_cases hiu : R i = Finset.univ
        · rw [hiu, ite_eq_left rfl, Finset.card_univ, Fintype.card_fin, ite_eq_right (by decide)]
          ring
        · have hlt : (R i).card ≤ 1 := by
            have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hiu)
            simpa [Finset.card_univ, Fintype.card_fin] using this
          rw [ite_eq_left hlt, ite_eq_right hiu, mul_one]
      rw [hu, hrest]
      ring
    have hpow_lin : ∀ u : ℂ, u = 1 ∨ u = -1 → (u - 1) ^ (c + 1) = (-2 : ℂ) ^ c * (u - 1) := by
      rintro u (rfl | rfl)
      · simp
      · ring
    have hterm_rw : ∀ R : Fin (a + 1) → Finset (Fin 2),
        (∑ s : Finset (Fin 2), (-1 : ℂ) ^ s.card *
          ∏ i : Fin (a + 1), if (R i ∩ s).card ≤ 1 then (-1 : ℂ) else 1) ^ (c + 1) =
        (-1 : ℂ) ^ ((a + 1) * (c + 1)) * (-2 : ℂ) ^ c *
          ((∏ i : Fin (a + 1), if R i = Finset.univ then (-1 : ℂ) else 1) - 1) := by
      intro R
      rw [hF R, mul_pow, ← pow_mul]
      have hsign : (∏ i : Fin (a + 1), if R i = Finset.univ then (-1 : ℂ) else 1) = 1 ∨
          (∏ i : Fin (a + 1), if R i = Finset.univ then (-1 : ℂ) else 1) = -1 := by
        have h : ∀ S : Finset (Fin (a + 1)),
            (∏ i ∈ S, if R i = Finset.univ then (-1 : ℂ) else 1) = 1 ∨
            (∏ i ∈ S, if R i = Finset.univ then (-1 : ℂ) else 1) = -1 := by
          intro S
          induction S using Finset.induction_on with
          | empty => exact Or.inl (by simp)
          | insert x S hx ih =>
            rw [Finset.prod_insert hx]
            by_cases hxu : R x = Finset.univ <;> rcases ih with h1 | h1 <;> simp [hxu, h1]
        exact h Finset.univ
      rw [hpow_lin _ hsign]
      ring
    simp_rw [hterm_rw]
    have hfactor : (∑ R : Fin (a + 1) → Finset (Fin 2),
        (-1 : ℂ) ^ (∑ i : Fin (a + 1), (R i).card) *
          ((-1 : ℂ) ^ ((a + 1) * (c + 1)) * (-2 : ℂ) ^ c *
            ((∏ i : Fin (a + 1), if R i = Finset.univ then (-1 : ℂ) else 1) - 1))) =
        (-1 : ℂ) ^ ((a + 1) * (c + 1)) * (-2 : ℂ) ^ c *
          ((∑ R : Fin (a + 1) → Finset (Fin 2),
              ∏ i : Fin (a + 1), ((-1 : ℂ) ^ (R i).card * if R i = Finset.univ then (-1 : ℂ) else 1)) -
            ∑ R : Fin (a + 1) → Finset (Fin 2),
              ∏ i : Fin (a + 1), (-1 : ℂ) ^ (R i).card) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun R _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      ring
    rw [hfactor]
    have hs1 : (∑ R : Fin (a + 1) → Finset (Fin 2),
        ∏ i : Fin (a + 1), ((-1 : ℂ) ^ (R i).card * if R i = Finset.univ then (-1 : ℂ) else 1)) =
        (-2 : ℂ) ^ (a + 1) := by
      rw [← Fintype.prod_sum (f := fun (_ : Fin (a + 1)) (r : Finset (Fin 2)) =>
        (-1 : ℂ) ^ r.card * if r = Finset.univ then (-1 : ℂ) else 1),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      have htot : (∑ r : Finset (Fin 2), (-1 : ℂ) ^ r.card) = 0 := by
        have h := sum_powerset_neg_one_pow (Finset.univ : Finset (Fin 2)) ⟨0, Finset.mem_univ _⟩
        simpa [Finset.powerset_univ] using h
      have hsub : (∑ r : Finset (Fin 2),
          (-1 : ℂ) ^ r.card * if r = Finset.univ then (-1 : ℂ) else 1) -
          (∑ r : Finset (Fin 2), (-1 : ℂ) ^ r.card) = -2 := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (Finset.univ : Finset (Fin 2))]
        · simp [Finset.card_univ, Fintype.card_fin]; norm_num
        · intro r _ hr; rw [ite_eq_right hr]; ring
        · intro h; exact absurd (Finset.mem_univ _) h
      linear_combination hsub + htot
    have hs2 : (∑ R : Fin (a + 1) → Finset (Fin 2),
        ∏ i : Fin (a + 1), (-1 : ℂ) ^ (R i).card) = 0 := by
      rw [← Fintype.prod_sum (f := fun (_ : Fin (a + 1)) (r : Finset (Fin 2)) => (-1 : ℂ) ^ r.card),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have htot : (∑ r : Finset (Fin 2), (-1 : ℂ) ^ r.card) = 0 := by
        have h := sum_powerset_neg_one_pow (Finset.univ : Finset (Fin 2)) ⟨0, Finset.mem_univ _⟩
        simpa [Finset.powerset_univ] using h
      rw [htot, zero_pow (Nat.succ_ne_zero a)]
    rw [hs1, hs2, sub_zero]
    have h2pow : (-2 : ℂ) ^ c * (-2 : ℂ) ^ (a + 1) = (-1 : ℂ) ^ (a + c + 1) * (2 : ℂ) ^ (a + c + 1) := by
      rw [← pow_add, show c + (a + 1) = a + c + 1 by omega, ← mul_pow]; ring
    have hsign_tot : (-1 : ℂ) ^ (a + 1 + 2 + (c + 1)) * (-1 : ℂ) ^ ((a + 1) * (c + 1)) *
        (-1 : ℂ) ^ (a + c + 1) = (-1 : ℂ) ^ ((a + 1) * (c + 1) + 1) := by
      rw [← pow_add, ← pow_add]
      have hev : (a + 1 + 2 + (c + 1)) + (a + 1) * (c + 1) + (a + c + 1) =
          2 * (a + c + 2) + ((a + 1) * (c + 1) + 1) := by omega
      rw [hev, pow_add, pow_mul]
      norm_num
    calc
      (-1 : ℂ) ^ (a + 1 + 2 + (c + 1)) *
          ((-1 : ℂ) ^ ((a + 1) * (c + 1)) * (-2 : ℂ) ^ c * (-2 : ℂ) ^ (a + 1))
        = (-1 : ℂ) ^ (a + 1 + 2 + (c + 1)) * (-1 : ℂ) ^ ((a + 1) * (c + 1)) *
            ((-2 : ℂ) ^ c * (-2 : ℂ) ^ (a + 1)) := by ring
      _ = ((-1 : ℂ) ^ (a + 1 + 2 + (c + 1)) * (-1 : ℂ) ^ ((a + 1) * (c + 1)) *
            (-1 : ℂ) ^ (a + c + 1)) * (2 : ℂ) ^ (a + c + 1) := by rw [h2pow]; ring
      _ = (-1 : ℂ) ^ ((a + 1) * (c + 1) + 1) * (2 : ℂ) ^ (a + c + 1) := by rw [hsign_tot]
  refine ⟨hval, ?_⟩
  rw [hval, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
  norm_num

theorem stdLayeredOscillatingSum4D_mid_three_pi (a c : ℕ)
    {maxK : ℕ} (hK : 3 ≤ maxK) :
    stdLayeredOscillatingSum4D (a + 1) 3 (c + 1) maxK (Real.pi * Real.sqrt 6 / 4) =
      (-1 : ℂ) ^ ((a + 1) * (c + 1) + 1) * (2 : ℂ) ^ (2 * a + 2 * c + 2) ∧
    ‖stdLayeredOscillatingSum4D (a + 1) 3 (c + 1) maxK (Real.pi * Real.sqrt 6 / 4)‖ =
      (2 : ℝ) ^ (2 * a + 2 * c + 2) := by
  classical
  have hval : stdLayeredOscillatingSum4D (a + 1) 3 (c + 1) maxK (Real.pi * Real.sqrt 6 / 4) =
      (-1 : ℂ) ^ ((a + 1) * (c + 1) + 1) * (2 : ℂ) ^ (2 * a + 2 * c + 2) := by
    rw [stdLayeredOscillatingSum4D_pi_eq_row_sum (a + 1) 3 (c + 1) hK]
    let s0 : Finset (Fin 3) := {1, 2}
    let s1 : Finset (Fin 3) := {0, 2}
    let s2 : Finset (Fin 3) := {0, 1}
    have hprod_sign : ∀ (P : Fin (a + 1) → Prop) [DecidablePred P],
        (∏ i : Fin (a + 1), if P i then (-1 : ℂ) else 1) = 1 ∨
        (∏ i : Fin (a + 1), if P i then (-1 : ℂ) else 1) = -1 := by
      intro P _
      have h : ∀ S : Finset (Fin (a + 1)),
          (∏ i ∈ S, if P i then (-1 : ℂ) else 1) = 1 ∨
          (∏ i ∈ S, if P i then (-1 : ℂ) else 1) = -1 := by
        intro S
        induction S using Finset.induction_on with
        | empty => exact Or.inl (by simp)
        | insert x S hx ih =>
          rw [Finset.prod_insert hx]
          by_cases hPx : P x <;> rcases ih with h1 | h1 <;> simp [hPx, h1]
      exact h Finset.univ
    have hF : ∀ R : Fin (a + 1) → Finset (Fin 3),
        (∑ s : Finset (Fin 3), (-1 : ℂ) ^ s.card *
          ∏ i : Fin (a + 1), if (R i ∩ s).card ≤ 1 then (-1 : ℂ) else 1) =
        (-1 : ℂ) ^ (a + 1) *
          (-2 +
            (∏ i : Fin (a + 1), if s0 ⊆ R i then (-1 : ℂ) else 1) +
            (∏ i : Fin (a + 1), if s1 ⊆ R i then (-1 : ℂ) else 1) +
            (∏ i : Fin (a + 1), if s2 ⊆ R i then (-1 : ℂ) else 1) -
            (∏ i : Fin (a + 1), if 2 ≤ (R i).card then (-1 : ℂ) else 1)) := by
      intro R
      let L : Finset (Finset (Fin 3)) := {∅, {0}, {1}, {2}}
      let H : Finset (Finset (Fin 3)) := {s0, s1, s2, Finset.univ}
      have huniv : (Finset.univ : Finset (Finset (Fin 3))) = L ∪ H := by
        decide
      have hdisj : Disjoint L H := by decide
      rw [huniv, Finset.sum_union hdisj]
      have hL : (∑ s ∈ L, (-1 : ℂ) ^ s.card *
          ∏ i : Fin (a + 1), if (R i ∩ s).card ≤ 1 then (-1 : ℂ) else 1) =
          -2 * (-1 : ℂ) ^ (a + 1) := by
        have hall : ∀ s ∈ L, (∏ i : Fin (a + 1), if (R i ∩ s).card ≤ 1 then (-1 : ℂ) else 1) =
            (-1 : ℂ) ^ (a + 1) := by
          intro s hs
          have hsc : s.card ≤ 1 := by revert s hs; decide
          have hi : ∀ i : Fin (a + 1), (R i ∩ s).card ≤ 1 := fun i =>
            (Finset.card_le_card Finset.inter_subset_right).trans hsc
          rw [Finset.prod_congr rfl fun i _ => ite_eq_left (hi i),
            Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [Finset.sum_congr rfl fun s hs => by rw [hall s hs], ← Finset.sum_mul]
        have hsumL : ∑ s ∈ L, (-1 : ℂ) ^ s.card = -2 := by
          dsimp only [L]
          rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_insert (by decide), Finset.sum_singleton]
          norm_num
        rw [hsumL]
      have hpair : ∀ t : Finset (Fin 3), t.card = 2 →
          (∏ i : Fin (a + 1), if (R i ∩ t).card ≤ 1 then (-1 : ℂ) else 1) =
          (-1 : ℂ) ^ (a + 1) * (∏ i : Fin (a + 1), if t ⊆ R i then (-1 : ℂ) else 1) := by
        intro t ht
        rw [show (-1 : ℂ) ^ (a + 1) = ∏ _i : Fin (a + 1), (-1 : ℂ) by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin],
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hsub : t ⊆ R i
        · have hi : R i ∩ t = t := Finset.inter_eq_right.mpr hsub
          rw [hi, ht, ite_eq_right (by decide), ite_eq_left hsub]; ring
        · have hlt : (R i ∩ t).card < 2 := by
            rw [← ht]
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.inter_subset_right, fun heq => hsub (heq ▸ Finset.inter_subset_left)⟩)
          rw [ite_eq_left (by omega), ite_eq_right hsub, mul_one]
      have htop : (∏ i : Fin (a + 1), if (R i ∩ Finset.univ).card ≤ 1 then (-1 : ℂ) else 1) =
          (-1 : ℂ) ^ (a + 1) * (∏ i : Fin (a + 1), if 2 ≤ (R i).card then (-1 : ℂ) else 1) := by
        rw [show (-1 : ℂ) ^ (a + 1) = ∏ _i : Fin (a + 1), (-1 : ℂ) by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin],
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Finset.inter_univ]
        by_cases h2 : 2 ≤ (R i).card
        · rw [ite_eq_right (by omega), ite_eq_left h2]; ring
        · rw [ite_eq_left (by omega), ite_eq_right h2, mul_one]
      have hH : (∑ s ∈ H, (-1 : ℂ) ^ s.card *
          ∏ i : Fin (a + 1), if (R i ∩ s).card ≤ 1 then (-1 : ℂ) else 1) =
          (-1 : ℂ) ^ (a + 1) *
            ((∏ i : Fin (a + 1), if s0 ⊆ R i then (-1 : ℂ) else 1) +
             (∏ i : Fin (a + 1), if s1 ⊆ R i then (-1 : ℂ) else 1) +
             (∏ i : Fin (a + 1), if s2 ⊆ R i then (-1 : ℂ) else 1) -
             (∏ i : Fin (a + 1), if 2 ≤ (R i).card then (-1 : ℂ) else 1)) := by
        dsimp only [H]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
        rw [hpair s0 (by decide), hpair s1 (by decide), hpair s2 (by decide), htop]
        have hc0 : s0.card = 2 := by decide
        have hc1 : s1.card = 2 := by decide
        have hc2 : s2.card = 2 := by decide
        have hcu : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
        rw [hc0, hc1, hc2, hcu]
        ring
      rw [hL, hH]
      ring
    have hprod_rel : ∀ R : Fin (a + 1) → Finset (Fin 3),
        (∏ i : Fin (a + 1), if 2 ≤ (R i).card then (-1 : ℂ) else 1) =
        (∏ i : Fin (a + 1), if s0 ⊆ R i then (-1 : ℂ) else 1) *
        (∏ i : Fin (a + 1), if s1 ⊆ R i then (-1 : ℂ) else 1) *
        (∏ i : Fin (a + 1), if s2 ⊆ R i then (-1 : ℂ) else 1) := by
      intro R
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hfin : ∀ r : Finset (Fin 3),
          (if 2 ≤ r.card then (-1 : ℂ) else 1) =
          (if s0 ⊆ r then (-1 : ℂ) else 1) *
          (if s1 ⊆ r then (-1 : ℂ) else 1) *
          (if s2 ⊆ r then (-1 : ℂ) else 1) := by
        intro r
        have hbool : (if 2 ≤ r.card then (-1 : ℤ) else 1) =
            (if s0 ⊆ r then (-1 : ℤ) else 1) *
            (if s1 ⊆ r then (-1 : ℤ) else 1) *
            (if s2 ⊆ r then (-1 : ℤ) else 1) := by revert r; decide
        have hC : (((if 2 ≤ r.card then (-1 : ℤ) else 1) : ℤ) : ℂ) =
            ((((if s0 ⊆ r then (-1 : ℤ) else 1) *
               (if s1 ⊆ r then (-1 : ℤ) else 1) *
               (if s2 ⊆ r then (-1 : ℤ) else 1)) : ℤ) : ℂ) := by exact_mod_cast hbool
        simpa only [Int.cast_mul, apply_ite (Int.cast : ℤ → ℂ), Int.cast_neg, Int.cast_one] using hC
      exact hfin (R i)
    have hpow_lin : ∀ u0 u1 u2 : ℂ,
        (u0 = 1 ∨ u0 = -1) → (u1 = 1 ∨ u1 = -1) → (u2 = 1 ∨ u2 = -1) →
        (-2 + u0 + u1 + u2 - u0 * u1 * u2) ^ (c + 1) =
        (-4 : ℂ) ^ c * (-2 + u0 + u1 + u2 - u0 * u1 * u2) := by
      rintro u0 u1 u2 (rfl | rfl) (rfl | rfl) (rfl | rfl) <;> ring_nf
    have hterm_rw : ∀ R : Fin (a + 1) → Finset (Fin 3),
        (∑ s : Finset (Fin 3), (-1 : ℂ) ^ s.card *
          ∏ i : Fin (a + 1), if (R i ∩ s).card ≤ 1 then (-1 : ℂ) else 1) ^ (c + 1) =
        (-1 : ℂ) ^ ((a + 1) * (c + 1)) * (-4 : ℂ) ^ c *
          (-2 +
            (∏ i : Fin (a + 1), if s0 ⊆ R i then (-1 : ℂ) else 1) +
            (∏ i : Fin (a + 1), if s1 ⊆ R i then (-1 : ℂ) else 1) +
            (∏ i : Fin (a + 1), if s2 ⊆ R i then (-1 : ℂ) else 1) -
            (∏ i : Fin (a + 1), if 2 ≤ (R i).card then (-1 : ℂ) else 1)) := by
      intro R
      rw [hF R, mul_pow, ← pow_mul, hprod_rel R,
        hpow_lin _ _ _ (hprod_sign (fun i => s0 ⊆ R i)) (hprod_sign (fun i => s1 ⊆ R i))
          (hprod_sign (fun i => s2 ⊆ R i))]
      ring
    simp_rw [hterm_rw]
    have hfactor :
        (∑ R : Fin (a + 1) → Finset (Fin 3),
          (-1 : ℂ) ^ (∑ i : Fin (a + 1), (R i).card) *
            ((-1 : ℂ) ^ ((a + 1) * (c + 1)) * (-4 : ℂ) ^ c *
              (-2 +
                (∏ i : Fin (a + 1), if s0 ⊆ R i then (-1 : ℂ) else 1) +
                (∏ i : Fin (a + 1), if s1 ⊆ R i then (-1 : ℂ) else 1) +
                (∏ i : Fin (a + 1), if s2 ⊆ R i then (-1 : ℂ) else 1) -
                (∏ i : Fin (a + 1), if 2 ≤ (R i).card then (-1 : ℂ) else 1)))) =
        (-1 : ℂ) ^ ((a + 1) * (c + 1)) * (-4 : ℂ) ^ c *
          (-2 * (∑ R : Fin (a + 1) → Finset (Fin 3), ∏ i : Fin (a + 1), (-1 : ℂ) ^ (R i).card) +
           (∑ R : Fin (a + 1) → Finset (Fin 3),
             ∏ i : Fin (a + 1), ((-1 : ℂ) ^ (R i).card * if s0 ⊆ R i then (-1 : ℂ) else 1)) +
           (∑ R : Fin (a + 1) → Finset (Fin 3),
             ∏ i : Fin (a + 1), ((-1 : ℂ) ^ (R i).card * if s1 ⊆ R i then (-1 : ℂ) else 1)) +
           (∑ R : Fin (a + 1) → Finset (Fin 3),
             ∏ i : Fin (a + 1), ((-1 : ℂ) ^ (R i).card * if s2 ⊆ R i then (-1 : ℂ) else 1)) -
           (∑ R : Fin (a + 1) → Finset (Fin 3),
             ∏ i : Fin (a + 1), ((-1 : ℂ) ^ (R i).card * if 2 ≤ (R i).card then (-1 : ℂ) else 1))) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun R _ => ?_
      simp_rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      ring
    rw [hfactor]
    have hsum_fn : ∀ (g : Finset (Fin 3) → ℂ),
        (∑ R : Fin (a + 1) → Finset (Fin 3), ∏ i : Fin (a + 1), g (R i)) =
        (∑ r : Finset (Fin 3), g r) ^ (a + 1) := by
      intro g
      rw [← Fintype.prod_sum (f := fun (_ : Fin (a + 1)) (r : Finset (Fin 3)) => g r),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hbase : ∀ (P : Finset (Fin 3) → Prop) [DecidablePred P] (v : ℤ),
        (∑ r : Finset (Fin 3), (-1 : ℤ) ^ r.card * if P r then (-1 : ℤ) else 1) = v →
        (∑ r : Finset (Fin 3), (-1 : ℂ) ^ r.card * if P r then (-1 : ℂ) else 1) = (v : ℂ) := by
      intro P _ v hv
      have hC : ((∑ r : Finset (Fin 3), (-1 : ℤ) ^ r.card * if P r then (-1 : ℤ) else 1 : ℤ) : ℂ) =
          (v : ℂ) := by exact_mod_cast hv
      simpa only [Int.cast_sum, Int.cast_mul, Int.cast_pow, apply_ite (Int.cast : ℤ → ℂ),
        Int.cast_neg, Int.cast_one] using hC
    rw [hsum_fn (fun r => (-1 : ℂ) ^ r.card),
      hsum_fn (fun r => (-1 : ℂ) ^ r.card * if s0 ⊆ r then (-1 : ℂ) else 1),
      hsum_fn (fun r => (-1 : ℂ) ^ r.card * if s1 ⊆ r then (-1 : ℂ) else 1),
      hsum_fn (fun r => (-1 : ℂ) ^ r.card * if s2 ⊆ r then (-1 : ℂ) else 1),
      hsum_fn (fun r => (-1 : ℂ) ^ r.card * if 2 ≤ r.card then (-1 : ℂ) else 1)]
    have hz0 : (∑ r : Finset (Fin 3), (-1 : ℂ) ^ r.card) = 0 := by
      have h := sum_powerset_neg_one_pow (Finset.univ : Finset (Fin 3)) ⟨0, Finset.mem_univ _⟩
      simpa [Finset.powerset_univ] using h
    have hs0_0 : (∑ r : Finset (Fin 3), (-1 : ℂ) ^ r.card * if s0 ⊆ r then (-1 : ℂ) else 1) = 0 := by
      simpa using hbase (fun r => s0 ⊆ r) 0 (by decide)
    have hs1_0 : (∑ r : Finset (Fin 3), (-1 : ℂ) ^ r.card * if s1 ⊆ r then (-1 : ℂ) else 1) = 0 := by
      simpa using hbase (fun r => s1 ⊆ r) 0 (by decide)
    have hs2_0 : (∑ r : Finset (Fin 3), (-1 : ℂ) ^ r.card * if s2 ⊆ r then (-1 : ℂ) else 1) = 0 := by
      simpa using hbase (fun r => s2 ⊆ r) 0 (by decide)
    have hge2 : (∑ r : Finset (Fin 3), (-1 : ℂ) ^ r.card * if 2 ≤ r.card then (-1 : ℂ) else 1) = -4 := by
      simpa using hbase (fun r => 2 ≤ r.card) (-4) (by decide)
    rw [hz0, hs0_0, hs1_0, hs2_0, hge2, zero_pow (Nat.succ_ne_zero a)]
    simp only [mul_zero, add_zero, zero_sub]
    have h4pow : (-4 : ℂ) ^ c * (-(-4 : ℂ) ^ (a + 1)) =
        (-1 : ℂ) ^ (a + c + 2) * (2 : ℂ) ^ (2 * a + 2 * c + 2) := by
      have h4 : (-4 : ℂ) = (-1 : ℂ) * (2 : ℂ) ^ 2 := by ring
      rw [h4, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      have he1 : (-1 : ℂ) ^ c * -((-1 : ℂ) ^ (a + 1)) = (-1 : ℂ) ^ (a + c + 2) := by
        rw [show (-1 : ℂ) ^ c * -((-1 : ℂ) ^ (a + 1)) = (-1 : ℂ) ^ 1 * (-1 : ℂ) ^ c * (-1 : ℂ) ^ (a + 1) by ring,
          ← pow_add, ← pow_add]
        congr 1; omega
      have he2 : (2 : ℂ) ^ (2 * c) * (2 : ℂ) ^ (2 * (a + 1)) = (2 : ℂ) ^ (2 * a + 2 * c + 2) := by
        rw [← pow_add]; congr 1; omega
      calc
        (-1 : ℂ) ^ c * (2 : ℂ) ^ (2 * c) * -((-1 : ℂ) ^ (a + 1) * (2 : ℂ) ^ (2 * (a + 1)))
          = ((-1 : ℂ) ^ c * -((-1 : ℂ) ^ (a + 1))) * ((2 : ℂ) ^ (2 * c) * (2 : ℂ) ^ (2 * (a + 1))) := by ring
        _ = (-1 : ℂ) ^ (a + c + 2) * (2 : ℂ) ^ (2 * a + 2 * c + 2) := by rw [he1, he2]
    have hsign_tot : (-1 : ℂ) ^ (a + 1 + 3 + (c + 1)) * (-1 : ℂ) ^ ((a + 1) * (c + 1)) *
        (-1 : ℂ) ^ (a + c + 2) = (-1 : ℂ) ^ ((a + 1) * (c + 1) + 1) := by
      rw [← pow_add, ← pow_add]
      have hev : (a + 1 + 3 + (c + 1)) + (a + 1) * (c + 1) + (a + c + 2) =
          2 * (a + c + 3) + ((a + 1) * (c + 1) + 1) := by omega
      rw [hev, pow_add, pow_mul]
      norm_num
    calc
      (-1 : ℂ) ^ (a + 1 + 3 + (c + 1)) *
          ((-1 : ℂ) ^ ((a + 1) * (c + 1)) * (-4 : ℂ) ^ c * -((-4 : ℂ) ^ (a + 1)))
        = (-1 : ℂ) ^ (a + 1 + 3 + (c + 1)) * (-1 : ℂ) ^ ((a + 1) * (c + 1)) *
            ((-4 : ℂ) ^ c * -((-4 : ℂ) ^ (a + 1))) := by ring
      _ = ((-1 : ℂ) ^ (a + 1 + 3 + (c + 1)) * (-1 : ℂ) ^ ((a + 1) * (c + 1)) *
            (-1 : ℂ) ^ (a + c + 2)) * (2 : ℂ) ^ (2 * a + 2 * c + 2) := by rw [h4pow]; ring
      _ = (-1 : ℂ) ^ ((a + 1) * (c + 1) + 1) * (2 : ℂ) ^ (2 * a + 2 * c + 2) := by rw [hsign_tot]
  refine ⟨hval, ?_⟩
  rw [hval, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
  norm_num

private theorem bipartiteIndepPoly_restrict {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (A : Finset α) (C : Finset γ) (D : Finset (α × γ)) (z : ℂ) :
    bipartiteIndepPoly A C D z = bipartiteIndepPoly A C (D ∩ (A ×ˢ C)) z := by
  classical
  unfold bipartiteIndepPoly
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext ⟨X, Y⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
  simp only [IsBipartiteIndepSet, Finset.mem_inter]
  constructor
  · rintro ⟨⟨hXA, hYC⟩, hind⟩
    exact ⟨⟨hXA, hYC⟩, fun x hx y hy hmem => hind x hx y hy hmem.1⟩
  · rintro ⟨⟨hXA, hYC⟩, hind⟩
    exact ⟨⟨hXA, hYC⟩, fun x hx y hy hmem =>
      hind x hx y hy ⟨hmem, Finset.mem_product.mpr ⟨hXA hx, hYC hy⟩⟩⟩

private theorem bipartiteIndepPoly_erase_left {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (A : Finset α) (C : Finset γ) (D : Finset (α × γ)) {x : α} (hx : x ∈ A) (z : ℂ) :
    bipartiteIndepPoly A C D z =
      bipartiteIndepPoly (A.erase x) C D z +
        z * bipartiteIndepPoly (A.erase x) (C.filter fun y => (x, y) ∉ D) D z := by
  classical
  unfold bipartiteIndepPoly
  let S := (A.powerset ×ˢ C.powerset).filter fun p => IsBipartiteIndepSet D p.1 p.2
  let S0 := S.filter fun p => x ∉ p.1
  let S1 := S.filter fun p => x ∈ p.1
  have hpart : S = S0 ∪ S1 := by
    ext p; simp only [S0, S1, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]; intro p h0 h1
    exact (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
  change ∑ p ∈ S, z ^ (p.1.card + p.2.card) = _
  rw [hpart, Finset.sum_union hdisj]
  have h0 : S0 = ((A.erase x).powerset ×ˢ C.powerset).filter fun p => IsBipartiteIndepSet D p.1 p.2 := by
    ext ⟨X, Y⟩
    simp only [S0, S, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
      Finset.subset_erase]
    tauto
  have h1 : (∑ p ∈ S1, z ^ (p.1.card + p.2.card)) =
      z * ∑ p ∈ ((A.erase x).powerset ×ˢ (C.filter fun y => (x, y) ∉ D).powerset).filter
        (fun p => IsBipartiteIndepSet D p.1 p.2), z ^ (p.1.card + p.2.card) := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun p _ => (insert x p.1, p.2)) ?_ ?_ ?_ ?_
    · rintro ⟨X, Y⟩ hp
      obtain ⟨hpr, hind⟩ := Finset.mem_filter.mp hp
      obtain ⟨hX, hY⟩ := Finset.mem_product.mp hpr
      have hXA : X ⊆ A.erase x := Finset.mem_powerset.mp hX
      have hYC : Y ⊆ C.filter fun y => (x, y) ∉ D := Finset.mem_powerset.mp hY
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx (hXA.trans (Finset.erase_subset x A))),
         Finset.mem_powerset.mpr (hYC.trans (Finset.filter_subset _ _))⟩, ?_⟩,
        Finset.mem_insert_self x X⟩
      intro u hu y hy
      rcases Finset.mem_insert.mp hu with rfl | huX
      · exact (Finset.mem_filter.mp (hYC hy)).2
      · exact hind u huX y hy
    · rintro ⟨X₁, Y₁⟩ h1' ⟨X₂, Y₂⟩ h2' heq
      have hX1 : x ∉ X₁ := (Finset.subset_erase.mp (Finset.mem_powerset.mp
        (Finset.mem_product.mp (Finset.mem_filter.mp h1').1).1)).2
      have hX2 : x ∉ X₂ := (Finset.subset_erase.mp (Finset.mem_powerset.mp
        (Finset.mem_product.mp (Finset.mem_filter.mp h2').1).1)).2
      have hfst := congrArg Prod.fst heq
      have hsnd := congrArg Prod.snd heq
      dsimp only at hfst hsnd
      refine Prod.ext ?_ hsnd
      ext u
      by_cases hu : u = x
      · subst hu; exact ⟨fun h => absurd h hX1, fun h => absurd h hX2⟩
      · have hm : u ∈ insert x X₁ ↔ u ∈ insert x X₂ := by rw [hfst]
        simpa [Finset.mem_insert, hu] using hm
    · rintro ⟨X, Y⟩ hp
      obtain ⟨hS, hxX⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpr, hind⟩ := Finset.mem_filter.mp hS
      obtain ⟨hXA, hYC⟩ := Finset.mem_product.mp hpr
      refine ⟨(X.erase x, Y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr (Finset.erase_subset_erase x (Finset.mem_powerset.mp hXA)),
         Finset.mem_powerset.mpr fun y hy => Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mp hYC hy, hind x hxX y hy⟩⟩,
        fun u hu y hy => hind u (Finset.mem_of_mem_erase hu) y hy⟩, ?_⟩
      exact Prod.ext (Finset.insert_erase hxX) rfl
    · rintro ⟨X, Y⟩ hp
      have hnot : x ∉ X := (Finset.subset_erase.mp (Finset.mem_powerset.mp
        (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)).2
      rw [Finset.card_insert_of_notMem hnot, Nat.add_right_comm, pow_succ']
  rw [h0, h1]

private theorem bipartiteIndepPoly_erase_right {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (A : Finset α) (C : Finset γ) (D : Finset (α × γ)) {y : γ} (hy : y ∈ C) (z : ℂ) :
    bipartiteIndepPoly A C D z =
      bipartiteIndepPoly A (C.erase y) D z +
        z * bipartiteIndepPoly (A.filter fun x => (x, y) ∉ D) (C.erase y) D z := by
  classical
  unfold bipartiteIndepPoly
  let S := (A.powerset ×ˢ C.powerset).filter fun p => IsBipartiteIndepSet D p.1 p.2
  let S0 := S.filter fun p => y ∉ p.2
  let S1 := S.filter fun p => y ∈ p.2
  have hpart : S = S0 ∪ S1 := by
    ext p; simp only [S0, S1, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]; intro p h0 h1
    exact (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
  change ∑ p ∈ S, z ^ (p.1.card + p.2.card) = _
  rw [hpart, Finset.sum_union hdisj]
  have h0 : S0 = (A.powerset ×ˢ (C.erase y).powerset).filter fun p => IsBipartiteIndepSet D p.1 p.2 := by
    ext ⟨X, Y⟩
    simp only [S0, S, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
      Finset.subset_erase]
    tauto
  have h1 : (∑ p ∈ S1, z ^ (p.1.card + p.2.card)) =
      z * ∑ p ∈ ((A.filter fun x => (x, y) ∉ D).powerset ×ˢ (C.erase y).powerset).filter
        (fun p => IsBipartiteIndepSet D p.1 p.2), z ^ (p.1.card + p.2.card) := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun p _ => (p.1, insert y p.2)) ?_ ?_ ?_ ?_
    · rintro ⟨X, Y⟩ hp
      obtain ⟨hpr, hind⟩ := Finset.mem_filter.mp hp
      obtain ⟨hX, hY⟩ := Finset.mem_product.mp hpr
      have hXA : X ⊆ A.filter fun x => (x, y) ∉ D := Finset.mem_powerset.mp hX
      have hYC : Y ⊆ C.erase y := Finset.mem_powerset.mp hY
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr (hXA.trans (Finset.filter_subset _ _)),
         Finset.mem_powerset.mpr (Finset.insert_subset hy (hYC.trans (Finset.erase_subset y C)))⟩, ?_⟩,
        Finset.mem_insert_self y Y⟩
      intro x hx v hv
      rcases Finset.mem_insert.mp hv with rfl | hvY
      · exact (Finset.mem_filter.mp (hXA hx)).2
      · exact hind x hx v hvY
    · rintro ⟨X₁, Y₁⟩ h1' ⟨X₂, Y₂⟩ h2' heq
      have hY1 : y ∉ Y₁ := (Finset.subset_erase.mp (Finset.mem_powerset.mp
        (Finset.mem_product.mp (Finset.mem_filter.mp h1').1).2)).2
      have hY2 : y ∉ Y₂ := (Finset.subset_erase.mp (Finset.mem_powerset.mp
        (Finset.mem_product.mp (Finset.mem_filter.mp h2').1).2)).2
      have hfst := congrArg Prod.fst heq
      have hsnd := congrArg Prod.snd heq
      dsimp only at hfst hsnd
      refine Prod.ext hfst ?_
      ext v
      by_cases hv : v = y
      · subst hv; exact ⟨fun h => absurd h hY1, fun h => absurd h hY2⟩
      · have hm : v ∈ insert y Y₁ ↔ v ∈ insert y Y₂ := by rw [hsnd]
        simpa [Finset.mem_insert, hv] using hm
    · rintro ⟨X, Y⟩ hp
      obtain ⟨hS, hyY⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpr, hind⟩ := Finset.mem_filter.mp hS
      obtain ⟨hXA, hYC⟩ := Finset.mem_product.mp hpr
      refine ⟨(X, Y.erase y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr fun x hx => Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mp hXA hx, hind x hx y hyY⟩,
         Finset.mem_powerset.mpr (Finset.erase_subset_erase y (Finset.mem_powerset.mp hYC))⟩,
        fun x hx v hv => hind x hx v (Finset.mem_of_mem_erase hv)⟩, ?_⟩
      exact Prod.ext rfl (Finset.insert_erase hyY)
    · rintro ⟨X, Y⟩ hp
      have hnot : y ∉ Y := (Finset.subset_erase.mp (Finset.mem_powerset.mp
        (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)).2
      rw [Finset.card_insert_of_notMem hnot, ← Nat.add_assoc, pow_succ']
  rw [h0, h1]

private theorem bipartiteIndepPoly_isolated_left {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (A : Finset α) (C : Finset γ) (D : Finset (α × γ)) {x : α} (hx : x ∈ A)
    (hiso : ∀ y ∈ C, (x, y) ∉ D) (z : ℂ) :
    bipartiteIndepPoly A C D z = (1 + z) * bipartiteIndepPoly (A.erase x) C D z := by
  rw [bipartiteIndepPoly_erase_left A C D hx z, Finset.filter_true_of_mem hiso]
  ring

private theorem bipartiteIndepPoly_isolated_right {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (A : Finset α) (C : Finset γ) (D : Finset (α × γ)) {y : γ} (hy : y ∈ C)
    (hiso : ∀ x ∈ A, (x, y) ∉ D) (z : ℂ) :
    bipartiteIndepPoly A C D z = (1 + z) * bipartiteIndepPoly A (C.erase y) D z := by
  rw [bipartiteIndepPoly_erase_right A C D hy z, Finset.filter_true_of_mem hiso]
  ring

private theorem bipartiteIndepPoly_isolated_edge {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (A : Finset α) (C : Finset γ) (D : Finset (α × γ)) {x : α} {y : γ}
    (hx : x ∈ A) (hy : y ∈ C) (hxy : (x, y) ∈ D)
    (hx1 : ∀ y' ∈ C, (x, y') ∈ D → y' = y) (hy1 : ∀ x' ∈ A, (x', y) ∈ D → x' = x) (z : ℂ) :
    bipartiteIndepPoly A C D z = (1 + 2 * z) * bipartiteIndepPoly (A.erase x) (C.erase y) D z := by
  have hfil : (C.filter fun y' => (x, y') ∉ D) = C.erase y := by
    ext y'
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hy'C, hnot⟩
      exact ⟨fun h => hnot (h ▸ hxy), hy'C⟩
    · rintro ⟨hne, hy'C⟩
      exact ⟨hy'C, fun hmem => hne (hx1 y' hy'C hmem)⟩
  have hiso : ∀ x' ∈ A.erase x, (x', y) ∉ D := fun x' hx' hmem =>
    (Finset.mem_erase.mp hx').1 (hy1 x' (Finset.mem_of_mem_erase hx') hmem)
  rw [bipartiteIndepPoly_erase_left A C D hx z, hfil,
    bipartiteIndepPoly_isolated_right (A.erase x) C D hy hiso z]
  ring

private theorem norm_bipartiteIndepPoly_le_of_cos_gt_aux {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    {θ : ℝ} (hθ : (Real.sqrt 2 - 1) / 2 < Real.cos θ) :
    ∀ n : ℕ, ∀ (A : Finset α) (C : Finset γ) (D : Finset (α × γ)),
      A.card + C.card = n →
      ‖bipartiteIndepPoly A C D (invPhaseOfAngle θ)‖ ≤ ‖1 + invPhaseOfAngle θ‖ ^ n ∧
      ((D ∩ (A ×ˢ C)).Nonempty →
        ‖bipartiteIndepPoly A C D (invPhaseOfAngle θ)‖ < ‖1 + invPhaseOfAngle θ‖ ^ n) := by
  let z := invPhaseOfAngle θ
  let u : ℝ := ‖1 + z‖
  have hu_sq : u ^ 2 = 2 + 2 * Real.cos θ := by
    dsimp only [u, z]
    rw [invPhaseOfAngle_eq_cos_sub_sin, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im, Complex.mul_im,
      Complex.one_im]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have h12_sq : ‖1 + 2 * z‖ ^ 2 = 5 + 4 * Real.cos θ := by
    dsimp only [z]
    rw [invPhaseOfAngle_eq_cos_sub_sin, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im, Complex.mul_im,
      Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hsq2 : (141 / 100 : ℝ) < Real.sqrt 2 := by
    have h1 : ((141 / 100 : ℝ) ^ 2) < 2 := by norm_num
    have h2 : Real.sqrt ((141 / 100 : ℝ) ^ 2) < Real.sqrt 2 := Real.sqrt_lt_sqrt (by positivity) h1
    rwa [Real.sqrt_sq (by norm_num)] at h2
  have hu_sq_gt : (12 / 5 : ℝ) < u ^ 2 := by linarith [hu_sq, hθ, hsq2]
  have hu_gt1 : 1 < u := by
    have hnn : 0 ≤ u := norm_nonneg _
    nlinarith
  have hu_pos : 0 < u := by linarith
  have h12_lt : ‖1 + 2 * z‖ < u ^ 2 := by
    have h2c : Real.sqrt 2 < 2 * Real.cos θ + 1 := by linarith
    have hsq_lt : (2 : ℝ) < (2 * Real.cos θ + 1) ^ 2 := by
      have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      have h := mul_lt_mul'' h2c h2c h0 h0
      rw [Real.mul_self_sqrt (by norm_num)] at h
      linarith
    have h4 : ‖1 + 2 * z‖ ^ 2 < (u ^ 2) ^ 2 := by
      rw [h12_sq, hu_sq]
      nlinarith
    have hnn1 : 0 ≤ ‖1 + 2 * z‖ := norm_nonneg _
    have hnn2 : 0 ≤ u ^ 2 := by positivity
    nlinarith
  have hdeg2 : u ^ 2 + 1 < u ^ 3 := by
    have h6 : (u ^ 2 + 1) ^ 2 < (u ^ 3) ^ 2 := by
      have ht : (12 / 5 : ℝ) < u ^ 2 := hu_sq_gt
      have hcube : (u ^ 2) ^ 3 - (u ^ 2) ^ 2 - 2 * (u ^ 2) - 1 =
          (u ^ 2 - 12 / 5) * ((u ^ 2) ^ 2 + (7 / 5) * (u ^ 2) + 34 / 25) + 283 / 125 := by ring
      have hpos1 : 0 < (u ^ 2) ^ 2 + (7 / 5) * (u ^ 2) + 34 / 25 := by positivity
      have hpos2 : 0 < (u ^ 2 - 12 / 5) * ((u ^ 2) ^ 2 + (7 / 5) * (u ^ 2) + 34 / 25) :=
        mul_pos (by linarith) hpos1
      nlinarith
    nlinarith
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A C D hcard
    by_cases hemp : (D ∩ (A ×ˢ C)).Nonempty
    · suffices hlt : ‖bipartiteIndepPoly A C D z‖ < u ^ n from ⟨le_of_lt hlt, fun _ => hlt⟩
      by_cases hisoA : ∃ x ∈ A, ∀ y ∈ C, (x, y) ∉ D
      · obtain ⟨x, hxA, hiso⟩ := hisoA
        rw [bipartiteIndepPoly_isolated_left A C D hxA hiso z, norm_mul]
        have hcard' : (A.erase x).card + C.card = n - 1 := by
          rw [Finset.card_erase_of_mem hxA]
          have : 1 ≤ A.card := Finset.card_pos.mpr ⟨x, hxA⟩
          omega
        have hemp' : (D ∩ ((A.erase x) ×ˢ C)).Nonempty := by
          obtain ⟨⟨x', y'⟩, hmem⟩ := hemp
          obtain ⟨hD', hpr'⟩ := Finset.mem_inter.mp hmem
          obtain ⟨hx'A, hy'C⟩ := Finset.mem_product.mp hpr'
          have hne : x' ≠ x := fun h => hiso y' hy'C (h ▸ hD')
          exact ⟨(x', y'), Finset.mem_inter.mpr ⟨hD', Finset.mem_product.mpr
            ⟨Finset.mem_erase.mpr ⟨hne, hx'A⟩, hy'C⟩⟩⟩
        have h1le : 1 ≤ n := by
          have : 1 ≤ A.card := Finset.card_pos.mpr ⟨x, hxA⟩
          omega
        have hsub := (ih (n - 1) (by omega) (A.erase x) C D hcard').2 hemp'
        have hpow : u ^ n = u * u ^ (n - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel h1le, pow_succ']
        rw [hpow]
        exact mul_lt_mul_of_pos_left hsub hu_pos
      · by_cases hisoC : ∃ y ∈ C, ∀ x ∈ A, (x, y) ∉ D
        · obtain ⟨y, hyC, hiso⟩ := hisoC
          rw [bipartiteIndepPoly_isolated_right A C D hyC hiso z, norm_mul]
          have hcard' : A.card + (C.erase y).card = n - 1 := by
            rw [Finset.card_erase_of_mem hyC]
            have : 1 ≤ C.card := Finset.card_pos.mpr ⟨y, hyC⟩
            omega
          have hemp' : (D ∩ (A ×ˢ (C.erase y))).Nonempty := by
            obtain ⟨⟨x', y'⟩, hmem⟩ := hemp
            obtain ⟨hD', hpr'⟩ := Finset.mem_inter.mp hmem
            obtain ⟨hx'A, hy'C⟩ := Finset.mem_product.mp hpr'
            have hne : y' ≠ y := fun h => hiso x' hx'A (h ▸ hD')
            exact ⟨(x', y'), Finset.mem_inter.mpr ⟨hD', Finset.mem_product.mpr
              ⟨hx'A, Finset.mem_erase.mpr ⟨hne, hy'C⟩⟩⟩⟩
          have h1le : 1 ≤ n := by
            have : 1 ≤ C.card := Finset.card_pos.mpr ⟨y, hyC⟩
            omega
          have hsub := (ih (n - 1) (by omega) A (C.erase y) D hcard').2 hemp'
          have hpow : u ^ n = u * u ^ (n - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel h1le, pow_succ']
          rw [hpow]
          exact mul_lt_mul_of_pos_left hsub hu_pos
        · by_cases hdegA : ∃ x ∈ A, 2 ≤ (C.filter fun y => (x, y) ∈ D).card
          · obtain ⟨x, hxA, h2⟩ := hdegA
            rw [bipartiteIndepPoly_erase_left A C D hxA z]
            let C' := C.filter fun y => (x, y) ∉ D
            have hC'card : C'.card + (C.filter fun y => (x, y) ∈ D).card = C.card := by
              rw [add_comm, ← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not _ _ _),
                Finset.filter_union_filter_not_eq]
            have h3le : 3 ≤ n := by
              have : 1 ≤ A.card := Finset.card_pos.mpr ⟨x, hxA⟩
              omega
            have hcard1 : (A.erase x).card + C.card = n - 1 := by
              rw [Finset.card_erase_of_mem hxA]
              have : 1 ≤ A.card := Finset.card_pos.mpr ⟨x, hxA⟩
              omega
            have hcard2 : (A.erase x).card + C'.card ≤ n - 3 := by
              rw [Finset.card_erase_of_mem hxA]
              have : 1 ≤ A.card := Finset.card_pos.mpr ⟨x, hxA⟩
              omega
            have hb1 := (ih (n - 1) (by omega) (A.erase x) C D hcard1).1
            have hb2 := (ih ((A.erase x).card + C'.card) (by omega) (A.erase x) C' D rfl).1
            have hb2' : u ^ ((A.erase x).card + C'.card) ≤ u ^ (n - 3) :=
              pow_le_pow_right₀ (le_of_lt hu_gt1) hcard2
            have htri : ‖bipartiteIndepPoly (A.erase x) C D z + z * bipartiteIndepPoly (A.erase x) C' D z‖ ≤
                u ^ (n - 1) + u ^ (n - 3) := by
              calc
                ‖bipartiteIndepPoly (A.erase x) C D z + z * bipartiteIndepPoly (A.erase x) C' D z‖
                  ≤ ‖bipartiteIndepPoly (A.erase x) C D z‖ + ‖z * bipartiteIndepPoly (A.erase x) C' D z‖ :=
                    norm_add_le _ _
                _ = ‖bipartiteIndepPoly (A.erase x) C D z‖ + ‖bipartiteIndepPoly (A.erase x) C' D z‖ := by
                    rw [norm_mul, norm_invPhaseOfAngle, one_mul]
                _ ≤ u ^ (n - 1) + u ^ (n - 3) := add_le_add hb1 (hb2.trans hb2')
            have hstrict : u ^ (n - 1) + u ^ (n - 3) < u ^ n := by
              have h1 : u ^ (n - 1) = u ^ 2 * u ^ (n - 3) := by
                rw [← pow_add, show 2 + (n - 3) = n - 1 by omega]
              have h2' : u ^ n = u ^ 3 * u ^ (n - 3) := by
                rw [← pow_add, show 3 + (n - 3) = n by omega]
              rw [h1, h2']
              have hp : 0 < u ^ (n - 3) := pow_pos hu_pos (n - 3)
              nlinarith [hdeg2]
            exact htri.trans_lt hstrict
          · by_cases hdegC : ∃ y ∈ C, 2 ≤ (A.filter fun x => (x, y) ∈ D).card
            · obtain ⟨y, hyC, h2⟩ := hdegC
              rw [bipartiteIndepPoly_erase_right A C D hyC z]
              let A' := A.filter fun x => (x, y) ∉ D
              have hA'card : A'.card + (A.filter fun x => (x, y) ∈ D).card = A.card := by
                rw [add_comm, ← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not _ _ _),
                  Finset.filter_union_filter_not_eq]
              have h3le : 3 ≤ n := by
                have : 1 ≤ C.card := Finset.card_pos.mpr ⟨y, hyC⟩
                omega
              have hcard1 : A.card + (C.erase y).card = n - 1 := by
                rw [Finset.card_erase_of_mem hyC]
                have : 1 ≤ C.card := Finset.card_pos.mpr ⟨y, hyC⟩
                omega
              have hcard2 : A'.card + (C.erase y).card ≤ n - 3 := by
                rw [Finset.card_erase_of_mem hyC]
                have : 1 ≤ C.card := Finset.card_pos.mpr ⟨y, hyC⟩
                omega
              have hb1 := (ih (n - 1) (by omega) A (C.erase y) D hcard1).1
              have hb2 := (ih (A'.card + (C.erase y).card) (by omega) A' (C.erase y) D rfl).1
              have hb2' : u ^ (A'.card + (C.erase y).card) ≤ u ^ (n - 3) :=
                pow_le_pow_right₀ (le_of_lt hu_gt1) hcard2
              have htri : ‖bipartiteIndepPoly A (C.erase y) D z + z * bipartiteIndepPoly A' (C.erase y) D z‖ ≤
                  u ^ (n - 1) + u ^ (n - 3) := by
                calc
                  ‖bipartiteIndepPoly A (C.erase y) D z + z * bipartiteIndepPoly A' (C.erase y) D z‖
                    ≤ ‖bipartiteIndepPoly A (C.erase y) D z‖ + ‖z * bipartiteIndepPoly A' (C.erase y) D z‖ :=
                      norm_add_le _ _
                  _ = ‖bipartiteIndepPoly A (C.erase y) D z‖ + ‖bipartiteIndepPoly A' (C.erase y) D z‖ := by
                      rw [norm_mul, norm_invPhaseOfAngle, one_mul]
                  _ ≤ u ^ (n - 1) + u ^ (n - 3) := add_le_add hb1 (hb2.trans hb2')
              have hstrict : u ^ (n - 1) + u ^ (n - 3) < u ^ n := by
                have h1 : u ^ (n - 1) = u ^ 2 * u ^ (n - 3) := by
                  rw [← pow_add, show 2 + (n - 3) = n - 1 by omega]
                have h2' : u ^ n = u ^ 3 * u ^ (n - 3) := by
                  rw [← pow_add, show 3 + (n - 3) = n by omega]
                rw [h1, h2']
                have hp : 0 < u ^ (n - 3) := pow_pos hu_pos (n - 3)
                nlinarith [hdeg2]
              exact htri.trans_lt hstrict
            · obtain ⟨⟨x, y⟩, hmem⟩ := hemp
              obtain ⟨hxyD, hpr⟩ := Finset.mem_inter.mp hmem
              obtain ⟨hxA, hyC⟩ := Finset.mem_product.mp hpr
              push Not at hdegA hdegC
              have hx1 : ∀ y' ∈ C, (x, y') ∈ D → y' = y := by
                intro y' hy'C hxy'D
                by_contra hne
                have hsub : ({y', y} : Finset γ) ⊆ C.filter fun v => (x, v) ∈ D := by
                  intro v hv
                  rcases Finset.mem_insert.mp hv with rfl | hv'
                  · exact Finset.mem_filter.mpr ⟨hy'C, hxy'D⟩
                  · rw [Finset.mem_singleton.mp hv']; exact Finset.mem_filter.mpr ⟨hyC, hxyD⟩
                have hc2 : 2 ≤ (C.filter fun v => (x, v) ∈ D).card := by
                  rw [← Finset.card_pair hne]; exact Finset.card_le_card hsub
                have := hdegA x hxA
                omega
              have hy1 : ∀ x' ∈ A, (x', y) ∈ D → x' = x := by
                intro x' hx'A hx'yD
                by_contra hne
                have hsub : ({x', x} : Finset α) ⊆ A.filter fun u => (u, y) ∈ D := by
                  intro u hu
                  rcases Finset.mem_insert.mp hu with rfl | hu'
                  · exact Finset.mem_filter.mpr ⟨hx'A, hx'yD⟩
                  · rw [Finset.mem_singleton.mp hu']; exact Finset.mem_filter.mpr ⟨hxA, hxyD⟩
                have hc2 : 2 ≤ (A.filter fun u => (u, y) ∈ D).card := by
                  rw [← Finset.card_pair hne]; exact Finset.card_le_card hsub
                have := hdegC y hyC
                omega
              rw [bipartiteIndepPoly_isolated_edge A C D hxA hyC hxyD hx1 hy1 z, norm_mul]
              have h2le : 2 ≤ n := by
                have h1 : 1 ≤ A.card := Finset.card_pos.mpr ⟨x, hxA⟩
                have h2 : 1 ≤ C.card := Finset.card_pos.mpr ⟨y, hyC⟩
                omega
              have hcard' : (A.erase x).card + (C.erase y).card = n - 2 := by
                rw [Finset.card_erase_of_mem hxA, Finset.card_erase_of_mem hyC]
                have h1 : 1 ≤ A.card := Finset.card_pos.mpr ⟨x, hxA⟩
                have h2 : 1 ≤ C.card := Finset.card_pos.mpr ⟨y, hyC⟩
                omega
              have hb := (ih (n - 2) (by omega) (A.erase x) (C.erase y) D hcard').1
              have hpow : u ^ n = u ^ 2 * u ^ (n - 2) := by
                rw [← pow_add, show 2 + (n - 2) = n by omega]
              rw [hpow]
              calc
                ‖1 + 2 * z‖ * ‖bipartiteIndepPoly (A.erase x) (C.erase y) D z‖
                  ≤ ‖1 + 2 * z‖ * u ^ (n - 2) := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
                _ < u ^ 2 * u ^ (n - 2) := mul_lt_mul_of_pos_right h12_lt (pow_pos hu_pos (n - 2))
    · have he : D ∩ (A ×ˢ C) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
      rw [bipartiteIndepPoly_restrict A C D z, he, bipartiteIndepPoly_empty, hcard, norm_pow]
      exact ⟨le_rfl, fun h => (Finset.not_nonempty_empty h).elim⟩

theorem norm_bipartiteIndepPoly_lt_empty_of_cos_gt (a c : ℕ)
    {D : Finset (Fin a × Fin c)} (hD : D.Nonempty) {θ : ℝ}
    (hθ : (Real.sqrt 2 - 1) / 2 < Real.cos θ) :
    ‖bipartiteIndepPoly (Finset.univ : Finset (Fin a)) (Finset.univ : Finset (Fin c))
      D (invPhaseOfAngle θ)‖ < ‖1 + invPhaseOfAngle θ‖ ^ (a + c) := by
  have h := (norm_bipartiteIndepPoly_le_of_cos_gt_aux hθ (a + c)
    (Finset.univ : Finset (Fin a)) (Finset.univ : Finset (Fin c)) D (by simp)).2
  have hne : (D ∩ ((Finset.univ : Finset (Fin a)) ×ˢ (Finset.univ : Finset (Fin c)))).Nonempty := by
    obtain ⟨⟨x, y⟩, hmem⟩ := hD
    exact ⟨(x, y), Finset.mem_inter.mpr ⟨hmem, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩⟩
  exact h hne

private theorem norm_one_add_invPhaseOfAngle (θ : ℝ) :
    ‖1 + invPhaseOfAngle θ‖ = 2 * |Real.cos (θ / 2)| := by
  have h1 : ‖1 + invPhaseOfAngle θ‖ ^ 2 = 2 + 2 * Real.cos θ := by
    rw [invPhaseOfAngle_eq_cos_sub_sin, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im, Complex.mul_im,
      Complex.one_im]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have h2 : (2 * |Real.cos (θ / 2)|) ^ 2 = 2 + 2 * Real.cos θ := by
    rw [mul_pow, sq_abs]
    have hc := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at hc
    linarith
  have hnn1 : 0 ≤ ‖1 + invPhaseOfAngle θ‖ := norm_nonneg _
  have hnn2 : 0 ≤ 2 * |Real.cos (θ / 2)| := by positivity
  nlinarith

theorem stdLayeredOscillatingSum4D_growth_rate_pureLink_window (a c : ℕ)
    {maxK : ℕ} (hK : 3 ≤ maxK) {β : ℝ}
    (hβ : (Real.sqrt 2 - 1) / 2 < Real.cos (bd4CouplingAngle β)) :
    Tendsto
      (fun b : ℕ =>
        ‖stdLayeredOscillatingSum4D a (b + 1) c maxK β‖ ^
          ((1 : ℝ) / ((b + 1 : ℕ) : ℝ)))
      atTop
      (𝓝 ((2 * |Real.cos (bd4CouplingAngle β / 2)|) ^ (a + c))) := by
  classical
  let θ := bd4CouplingAngle β
  let z := invPhaseOfAngle θ
  let A : Finset (Fin a) := Finset.univ
  let C : Finset (Fin c) := Finset.univ
  let M : ℝ := ‖1 + z‖ ^ (a + c)
  have hMeq : (2 * |Real.cos (θ / 2)|) ^ (a + c) = M := by
    dsimp only [M]; rw [norm_one_add_invPhaseOfAngle]
  rw [hMeq]
  have h1z_pos : 0 < ‖1 + z‖ := by
    have hsq : ‖1 + z‖ ^ 2 = 2 + 2 * Real.cos θ := by
      dsimp only [z]
      rw [invPhaseOfAngle_eq_cos_sub_sin, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im, Complex.mul_im,
        Complex.one_im]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    have hrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hnn : 0 ≤ ‖1 + z‖ := norm_nonneg _
    nlinarith
  have hMpos : 0 < M := pow_pos h1z_pos (a + c)
  let f : ℕ → ℂ := fun b => bd4LayeredExpansion A C b θ
  have hnorm_eq : ∀ b : ℕ, ‖stdLayeredOscillatingSum4D a b c maxK β‖ = ‖f b‖ := fun b => by
    rw [stdLayeredOscillatingSum4D_eq_indepPolyExpansion a b c hK β, norm_mul]
    have hunit : ‖Complex.exp (Complex.I * (θ : ℂ) * ((a + b + c : ℕ) : ℂ))‖ = 1 := by
      have heq : Complex.I * (θ : ℂ) * ((a + b + c : ℕ) : ℂ) =
          ((θ * ((a + b + c : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    rw [hunit, one_mul]
  simp_rw [hnorm_eq]
  let nonEmp := ((A ×ˢ C).powerset).erase ∅
  let r : ℝ := if hne : nonEmp.Nonempty then nonEmp.sup' hne fun D => ‖bipartiteIndepPoly A C D z‖ else 0
  have hr0 : 0 ≤ r := by
    dsimp only [r]
    by_cases hne : nonEmp.Nonempty
    · rw [dite_eq_left hne]
      obtain ⟨D₀, hD₀⟩ := hne
      exact (norm_nonneg _).trans (Finset.le_sup' (fun D => ‖bipartiteIndepPoly A C D z‖) hD₀)
    · rw [dite_eq_right hne]
  have hrM : r < M := by
    dsimp only [r]
    by_cases hne : nonEmp.Nonempty
    · rw [dite_eq_left hne]
      refine (Finset.sup'_lt_iff hne).mpr fun D hD => ?_
      have hDne : D.Nonempty := Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp hD).1
      exact norm_bipartiteIndepPoly_lt_empty_of_cos_gt a c hDne hβ
    · rw [dite_eq_right hne]; exact hMpos
  let r' : ℝ := max r (M / 2)
  have hr'pos : 0 < r' := lt_of_lt_of_le (by linarith) (le_max_right r (M / 2))
  have hr'M : r' < M := max_lt hrM (by linarith)
  let C2 : ℝ := (∑ D ∈ nonEmp, ∑ k ∈ Finset.range (3 * D.card + 1),
      ‖bd4ExpansionCoeff A C D k θ‖ * (1 / r') ^ k)
  have hlam : ‖(1 + z) ^ (a + c)‖ = M := by rw [norm_pow]
  refine (tendsto_rpow_inv_of_dominant_term (C1 := 0) (C2 := C2) f hMpos hlam one_ne_zero 0
    (le_of_lt hr'pos) hr'M (3 * a * c) ?_).1
  filter_upwards [eventually_ge_atTop (3 * a * c)] with b hb
  refine ⟨Nat.zero_le b, ?_⟩
  rw [ite_eq_left rfl, zero_add]
  have hsplit : f b = ((1 + z) ^ (a + c)) ^ b +
      ∑ D ∈ nonEmp, ∑ k ∈ Finset.range (min b (3 * D.card) + 1),
        (b.choose k : ℂ) * bd4ExpansionCoeff A C D k θ * bipartiteIndepPoly A C D z ^ (b - k) := by
    dsimp only [f, bd4LayeredExpansion, nonEmp]
    rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset (A ×ˢ C))]
    congr 1
    rw [Finset.card_empty, mul_zero, Nat.min_zero, zero_add, Finset.sum_range_one,
      Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, bipartiteIndepPoly_empty,
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    have hc0 : bd4ExpansionCoeff A C ∅ 0 θ = 1 := by unfold bd4ExpansionCoeff activeTupleWeight; simp
    rw [hc0, one_mul]
  have hdiff : f b - 1 * (b.choose 0 : ℂ) * ((1 + z) ^ (a + c)) ^ (b - 0) =
      ∑ D ∈ nonEmp, ∑ k ∈ Finset.range (min b (3 * D.card) + 1),
        (b.choose k : ℂ) * bd4ExpansionCoeff A C D k θ * bipartiteIndepPoly A C D z ^ (b - k) := by
    rw [hsplit, Nat.choose_zero_right, Nat.cast_one, one_mul, one_mul, Nat.sub_zero]
    ring
  rw [hdiff]
  calc
    ‖∑ D ∈ nonEmp, ∑ k ∈ Finset.range (min b (3 * D.card) + 1),
        (b.choose k : ℂ) * bd4ExpansionCoeff A C D k θ * bipartiteIndepPoly A C D z ^ (b - k)‖
      ≤ ∑ D ∈ nonEmp, ∑ k ∈ Finset.range (min b (3 * D.card) + 1),
          ‖(b.choose k : ℂ) * bd4ExpansionCoeff A C D k θ * bipartiteIndepPoly A C D z ^ (b - k)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ D ∈ nonEmp, ∑ k ∈ Finset.range (3 * D.card + 1),
          (‖bd4ExpansionCoeff A C D k θ‖ * (1 / r') ^ k) * (((b : ℝ) + 1) ^ (3 * a * c) * r' ^ b) := by
        refine Finset.sum_le_sum fun D hD => ?_
        have hDcard : D.card ≤ a * c := by
          have := Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_erase.mp hD).2)
          simpa [A, C, Finset.card_product, Fintype.card_fin] using this
        have hne : nonEmp.Nonempty := ⟨D, hD⟩
        have hIle : ‖bipartiteIndepPoly A C D z‖ ≤ r' := by
          have h1 : ‖bipartiteIndepPoly A C D z‖ ≤ r := by
            dsimp only [r]; rw [dite_eq_left hne]
            exact Finset.le_sup' (fun D' => ‖bipartiteIndepPoly A C D' z‖) hD
          exact h1.trans (le_max_left _ _)
        refine (Finset.sum_le_sum fun k hk => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.succ_le_succ (min_le_right b (3 * D.card))))
            fun _ _ _ => by positivity)
        have hkb : k ≤ b := by have := Finset.mem_range.mp hk; omega
        have hkD : k ≤ 3 * D.card := by have := Finset.mem_range.mp hk; omega
        have hk3 : k ≤ 3 * a * c := by nlinarith
        rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
        have hpow : ‖bipartiteIndepPoly A C D z‖ ^ (b - k) ≤ (1 / r') ^ k * r' ^ b := by
          have h1 : ‖bipartiteIndepPoly A C D z‖ ^ (b - k) ≤ r' ^ (b - k) :=
            pow_le_pow_left₀ (norm_nonneg _) hIle (b - k)
          have h2 : r' ^ (b - k) = (1 / r') ^ k * r' ^ b := by
            have hmul : r' ^ (b - k) * r' ^ k = r' ^ b := by rw [← pow_add, Nat.sub_add_cancel hkb]
            have hne' : r' ^ k ≠ 0 := ne_of_gt (pow_pos hr'pos k)
            rw [one_div, inv_pow]
            field_simp [hne']
            exact hmul
          exact h1.trans_eq h2
        have hch := choose_le_add_one_pow b k (3 * a * c) hk3
        have hstep : (b.choose k : ℝ) * ‖bd4ExpansionCoeff A C D k θ‖ *
            ‖bipartiteIndepPoly A C D z‖ ^ (b - k) ≤
            ((b : ℝ) + 1) ^ (3 * a * c) * ‖bd4ExpansionCoeff A C D k θ‖ * ((1 / r') ^ k * r' ^ b) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hch (norm_nonneg _)) hpow (by positivity) (by positivity)
        linarith
    _ = C2 * ((b : ℝ) + 1) ^ (3 * a * c) * r' ^ b := by
        dsimp only [C2]
        simp_rw [← Finset.sum_mul]
        ring

private theorem norm_bipartiteIndepPoly_le_matching_aux {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    {θ : ℝ} (hlo : -(1 / 12 : ℝ) ≤ Real.cos θ) (hhi : Real.cos θ ≤ (Real.sqrt 2 - 1) / 2) :
    ∀ n : ℕ, ∀ (A : Finset α) (C : Finset γ) (D : Finset (α × γ)),
      A.card + C.card = n →
      ‖bipartiteIndepPoly A C D (invPhaseOfAngle θ)‖ ≤ (Real.sqrt ‖1 + 2 * invPhaseOfAngle θ‖) ^ n ∧
      (¬ IsBipartiteMatching (D ∩ (A ×ˢ C)) →
        ‖bipartiteIndepPoly A C D (invPhaseOfAngle θ)‖ < (Real.sqrt ‖1 + 2 * invPhaseOfAngle θ‖) ^ n) ∧
      (Real.cos θ < (Real.sqrt 2 - 1) / 2 → 2 * (D ∩ (A ×ˢ C)).card < n →
        ‖bipartiteIndepPoly A C D (invPhaseOfAngle θ)‖ < (Real.sqrt ‖1 + 2 * invPhaseOfAngle θ‖) ^ n) := by
  let z := invPhaseOfAngle θ
  let u : ℝ := ‖1 + z‖
  let αr : ℝ := Real.sqrt ‖1 + 2 * z‖
  have hu_sq : u ^ 2 = 2 + 2 * Real.cos θ := by
    dsimp only [u, z]
    rw [invPhaseOfAngle_eq_cos_sub_sin, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im, Complex.mul_im,
      Complex.one_im]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have h12_sq : ‖1 + 2 * z‖ ^ 2 = 5 + 4 * Real.cos θ := by
    dsimp only [z]
    rw [invPhaseOfAngle_eq_cos_sub_sin, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im, Complex.mul_im,
      Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hα_sq : αr ^ 2 = ‖1 + 2 * z‖ := Real.sq_sqrt (norm_nonneg _)
  have h12_gt : (54 / 25 : ℝ) < ‖1 + 2 * z‖ := by
    have hnn : 0 ≤ ‖1 + 2 * z‖ := norm_nonneg _
    have hsq : ((54 / 25 : ℝ) ^ 2) < ‖1 + 2 * z‖ ^ 2 := by rw [h12_sq]; linarith
    nlinarith
  have hα_gt1 : 1 < αr := by
    have hnn : 0 ≤ αr := Real.sqrt_nonneg _
    nlinarith [hα_sq, h12_gt]
  have hα_pos : 0 < αr := by linarith
  have hu_le : u ≤ αr := by
    have h2c : 2 * Real.cos θ + 1 ≤ Real.sqrt 2 := by linarith
    have h2c_nn : 0 ≤ 2 * Real.cos θ + 1 := by linarith
    have hsq : (2 * Real.cos θ + 1) ^ 2 ≤ 2 := by
      have h := mul_le_mul h2c h2c h2c_nn (Real.sqrt_nonneg 2)
      rw [Real.mul_self_sqrt (by norm_num)] at h
      linarith
    have h4 : (u ^ 2) ^ 2 ≤ ‖1 + 2 * z‖ ^ 2 := by rw [hu_sq, h12_sq]; nlinarith
    have h2 : u ^ 2 ≤ αr ^ 2 := by
      rw [hα_sq]
      have hnn1 : 0 ≤ u ^ 2 := by positivity
      have hnn2 : 0 ≤ ‖1 + 2 * z‖ := norm_nonneg _
      nlinarith
    have hnn1 : 0 ≤ u := norm_nonneg _
    nlinarith
  have hu_lt_of_lt : Real.cos θ < (Real.sqrt 2 - 1) / 2 → u < αr := by
    intro hlt
    have h2c : 2 * Real.cos θ + 1 < Real.sqrt 2 := by linarith
    have h2c_nn : 0 ≤ 2 * Real.cos θ + 1 := by linarith
    have hsq : (2 * Real.cos θ + 1) ^ 2 < 2 := by
      have h := mul_lt_mul'' h2c h2c h2c_nn h2c_nn
      rw [Real.mul_self_sqrt (by norm_num)] at h
      linarith
    have h4 : (u ^ 2) ^ 2 < ‖1 + 2 * z‖ ^ 2 := by rw [hu_sq, h12_sq]; nlinarith
    have h2 : u ^ 2 < αr ^ 2 := by
      rw [hα_sq]
      have hnn1 : 0 ≤ u ^ 2 := by positivity
      have hnn2 : 0 ≤ ‖1 + 2 * z‖ := norm_nonneg _
      nlinarith
    have hnn1 : 0 ≤ u := norm_nonneg _
    nlinarith
  have hdeg2 : αr ^ 2 + 1 < αr ^ 3 := by
    have h6 : (αr ^ 2 + 1) ^ 2 < (αr ^ 3) ^ 2 := by
      have ht : (54 / 25 : ℝ) < αr ^ 2 := by rw [hα_sq]; exact h12_gt
      have hcube : (αr ^ 2) ^ 3 - (αr ^ 2) ^ 2 - 2 * (αr ^ 2) - 1 =
          (αr ^ 2 - 54 / 25) * ((αr ^ 2) ^ 2 + (29 / 25) * (αr ^ 2) + 316 / 625) + 1439 / 15625 := by ring
      have hpos1 : 0 < (αr ^ 2) ^ 2 + (29 / 25) * (αr ^ 2) + 316 / 625 := by positivity
      have hpos2 : 0 < (αr ^ 2 - 54 / 25) * ((αr ^ 2) ^ 2 + (29 / 25) * (αr ^ 2) + 316 / 625) :=
        mul_pos (by linarith) hpos1
      nlinarith
    nlinarith
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A C D hcard
    by_cases hisoA : ∃ x ∈ A, ∀ y ∈ C, (x, y) ∉ D
    · obtain ⟨x, hxA, hiso⟩ := hisoA
      rw [bipartiteIndepPoly_isolated_left A C D hxA hiso z, norm_mul]
      have h1le : 1 ≤ n := by have : 1 ≤ A.card := Finset.card_pos.mpr ⟨x, hxA⟩; omega
      have hcard' : (A.erase x).card + C.card = n - 1 := by
        rw [Finset.card_erase_of_mem hxA]; have : 1 ≤ A.card := Finset.card_pos.mpr ⟨x, hxA⟩; omega
      have hDeq : D ∩ ((A.erase x) ×ˢ C) = D ∩ (A ×ˢ C) := by
        ext ⟨x', y'⟩
        simp only [Finset.mem_inter, Finset.mem_product, Finset.mem_erase]
        constructor
        · rintro ⟨hD', ⟨_, hx'A⟩, hy'C⟩; exact ⟨hD', hx'A, hy'C⟩
        · rintro ⟨hD', hx'A, hy'C⟩; exact ⟨hD', ⟨fun h => hiso y' hy'C (h ▸ hD'), hx'A⟩, hy'C⟩
      have hsub := ih (n - 1) (by omega) (A.erase x) C D hcard'
      have hpow : αr ^ n = αr * αr ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel h1le, pow_succ']
      rw [hpow]
      refine ⟨mul_le_mul hu_le hsub.1 (norm_nonneg _) (le_of_lt hα_pos), fun hnm => ?_, fun hlt _ => ?_⟩
      · have hlt' := hsub.2.1 (by rwa [hDeq])
        exact (mul_le_mul_of_nonneg_right hu_le (norm_nonneg _)).trans_lt
          (mul_lt_mul_of_pos_left hlt' hα_pos)
      · have hult := hu_lt_of_lt hlt
        calc
          u * ‖bipartiteIndepPoly (A.erase x) C D z‖
            ≤ u * αr ^ (n - 1) := mul_le_mul_of_nonneg_left hsub.1 (norm_nonneg _)
          _ < αr * αr ^ (n - 1) := mul_lt_mul_of_pos_right hult (pow_pos hα_pos (n - 1))
    · by_cases hisoC : ∃ y ∈ C, ∀ x ∈ A, (x, y) ∉ D
      · obtain ⟨y, hyC, hiso⟩ := hisoC
        rw [bipartiteIndepPoly_isolated_right A C D hyC hiso z, norm_mul]
        have h1le : 1 ≤ n := by have : 1 ≤ C.card := Finset.card_pos.mpr ⟨y, hyC⟩; omega
        have hcard' : A.card + (C.erase y).card = n - 1 := by
          rw [Finset.card_erase_of_mem hyC]; have : 1 ≤ C.card := Finset.card_pos.mpr ⟨y, hyC⟩; omega
        have hDeq : D ∩ (A ×ˢ (C.erase y)) = D ∩ (A ×ˢ C) := by
          ext ⟨x', y'⟩
          simp only [Finset.mem_inter, Finset.mem_product, Finset.mem_erase]
          constructor
          · rintro ⟨hD', hx'A, _, hy'C⟩; exact ⟨hD', hx'A, hy'C⟩
          · rintro ⟨hD', hx'A, hy'C⟩; exact ⟨hD', hx'A, fun h => hiso x' hx'A (h ▸ hD'), hy'C⟩
        have hsub := ih (n - 1) (by omega) A (C.erase y) D hcard'
        have hpow : αr ^ n = αr * αr ^ (n - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel h1le, pow_succ']
        rw [hpow]
        refine ⟨mul_le_mul hu_le hsub.1 (norm_nonneg _) (le_of_lt hα_pos), fun hnm => ?_, fun hlt _ => ?_⟩
        · have hlt' := hsub.2.1 (by rwa [hDeq])
          exact (mul_le_mul_of_nonneg_right hu_le (norm_nonneg _)).trans_lt
            (mul_lt_mul_of_pos_left hlt' hα_pos)
        · have hult := hu_lt_of_lt hlt
          calc
            u * ‖bipartiteIndepPoly A (C.erase y) D z‖
              ≤ u * αr ^ (n - 1) := mul_le_mul_of_nonneg_left hsub.1 (norm_nonneg _)
            _ < αr * αr ^ (n - 1) := mul_lt_mul_of_pos_right hult (pow_pos hα_pos (n - 1))
      · by_cases hdegA : ∃ x ∈ A, 2 ≤ (C.filter fun y => (x, y) ∈ D).card
        · obtain ⟨x, hxA, h2⟩ := hdegA
          suffices hlt : ‖bipartiteIndepPoly A C D z‖ < αr ^ n from ⟨le_of_lt hlt, fun _ => hlt, fun _ _ => hlt⟩
          rw [bipartiteIndepPoly_erase_left A C D hxA z]
          let C' := C.filter fun y => (x, y) ∉ D
          have hC'card : C'.card + (C.filter fun y => (x, y) ∈ D).card = C.card := by
            rw [add_comm, ← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not _ _ _),
              Finset.filter_union_filter_not_eq]
          have h3le : 3 ≤ n := by have : 1 ≤ A.card := Finset.card_pos.mpr ⟨x, hxA⟩; omega
          have hcard1 : (A.erase x).card + C.card = n - 1 := by
            rw [Finset.card_erase_of_mem hxA]; have : 1 ≤ A.card := Finset.card_pos.mpr ⟨x, hxA⟩; omega
          have hcard2 : (A.erase x).card + C'.card ≤ n - 3 := by
            rw [Finset.card_erase_of_mem hxA]; have : 1 ≤ A.card := Finset.card_pos.mpr ⟨x, hxA⟩; omega
          have hb1 := (ih (n - 1) (by omega) (A.erase x) C D hcard1).1
          have hb2 := (ih ((A.erase x).card + C'.card) (by omega) (A.erase x) C' D rfl).1
          have hb2' : αr ^ ((A.erase x).card + C'.card) ≤ αr ^ (n - 3) :=
            pow_le_pow_right₀ (le_of_lt hα_gt1) hcard2
          have htri : ‖bipartiteIndepPoly (A.erase x) C D z + z * bipartiteIndepPoly (A.erase x) C' D z‖ ≤
              αr ^ (n - 1) + αr ^ (n - 3) := by
            calc
              ‖bipartiteIndepPoly (A.erase x) C D z + z * bipartiteIndepPoly (A.erase x) C' D z‖
                ≤ ‖bipartiteIndepPoly (A.erase x) C D z‖ + ‖z * bipartiteIndepPoly (A.erase x) C' D z‖ :=
                  norm_add_le _ _
              _ = ‖bipartiteIndepPoly (A.erase x) C D z‖ + ‖bipartiteIndepPoly (A.erase x) C' D z‖ := by
                  rw [norm_mul, norm_invPhaseOfAngle, one_mul]
              _ ≤ αr ^ (n - 1) + αr ^ (n - 3) := add_le_add hb1 (hb2.trans hb2')
          have hstrict : αr ^ (n - 1) + αr ^ (n - 3) < αr ^ n := by
            have h1 : αr ^ (n - 1) = αr ^ 2 * αr ^ (n - 3) := by
              rw [← pow_add, show 2 + (n - 3) = n - 1 by omega]
            have h2' : αr ^ n = αr ^ 3 * αr ^ (n - 3) := by
              rw [← pow_add, show 3 + (n - 3) = n by omega]
            rw [h1, h2']
            have hp : 0 < αr ^ (n - 3) := pow_pos hα_pos (n - 3)
            nlinarith [hdeg2]
          exact htri.trans_lt hstrict
        · by_cases hdegC : ∃ y ∈ C, 2 ≤ (A.filter fun x => (x, y) ∈ D).card
          · obtain ⟨y, hyC, h2⟩ := hdegC
            suffices hlt : ‖bipartiteIndepPoly A C D z‖ < αr ^ n from ⟨le_of_lt hlt, fun _ => hlt, fun _ _ => hlt⟩
            rw [bipartiteIndepPoly_erase_right A C D hyC z]
            let A' := A.filter fun x => (x, y) ∉ D
            have hA'card : A'.card + (A.filter fun x => (x, y) ∈ D).card = A.card := by
              rw [add_comm, ← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not _ _ _),
                Finset.filter_union_filter_not_eq]
            have h3le : 3 ≤ n := by have : 1 ≤ C.card := Finset.card_pos.mpr ⟨y, hyC⟩; omega
            have hcard1 : A.card + (C.erase y).card = n - 1 := by
              rw [Finset.card_erase_of_mem hyC]; have : 1 ≤ C.card := Finset.card_pos.mpr ⟨y, hyC⟩; omega
            have hcard2 : A'.card + (C.erase y).card ≤ n - 3 := by
              rw [Finset.card_erase_of_mem hyC]; have : 1 ≤ C.card := Finset.card_pos.mpr ⟨y, hyC⟩; omega
            have hb1 := (ih (n - 1) (by omega) A (C.erase y) D hcard1).1
            have hb2 := (ih (A'.card + (C.erase y).card) (by omega) A' (C.erase y) D rfl).1
            have hb2' : αr ^ (A'.card + (C.erase y).card) ≤ αr ^ (n - 3) :=
              pow_le_pow_right₀ (le_of_lt hα_gt1) hcard2
            have htri : ‖bipartiteIndepPoly A (C.erase y) D z + z * bipartiteIndepPoly A' (C.erase y) D z‖ ≤
                αr ^ (n - 1) + αr ^ (n - 3) := by
              calc
                ‖bipartiteIndepPoly A (C.erase y) D z + z * bipartiteIndepPoly A' (C.erase y) D z‖
                  ≤ ‖bipartiteIndepPoly A (C.erase y) D z‖ + ‖z * bipartiteIndepPoly A' (C.erase y) D z‖ :=
                    norm_add_le _ _
                _ = ‖bipartiteIndepPoly A (C.erase y) D z‖ + ‖bipartiteIndepPoly A' (C.erase y) D z‖ := by
                    rw [norm_mul, norm_invPhaseOfAngle, one_mul]
                _ ≤ αr ^ (n - 1) + αr ^ (n - 3) := add_le_add hb1 (hb2.trans hb2')
            have hstrict : αr ^ (n - 1) + αr ^ (n - 3) < αr ^ n := by
              have h1 : αr ^ (n - 1) = αr ^ 2 * αr ^ (n - 3) := by
                rw [← pow_add, show 2 + (n - 3) = n - 1 by omega]
              have h2' : αr ^ n = αr ^ 3 * αr ^ (n - 3) := by
                rw [← pow_add, show 3 + (n - 3) = n by omega]
              rw [h1, h2']
              have hp : 0 < αr ^ (n - 3) := pow_pos hα_pos (n - 3)
              nlinarith [hdeg2]
            exact htri.trans_lt hstrict
          · push Not at hisoA hisoC hdegA hdegC
            by_cases hAemp : A.Nonempty
            · obtain ⟨x, hxA⟩ := hAemp
              obtain ⟨y, hyC, hxyD⟩ := hisoA x hxA
              have hx1 : ∀ y' ∈ C, (x, y') ∈ D → y' = y := by
                intro y' hy'C hxy'D
                by_contra hne
                have hsub : ({y', y} : Finset γ) ⊆ C.filter fun v => (x, v) ∈ D := by
                  intro v hv
                  rcases Finset.mem_insert.mp hv with rfl | hv'
                  · exact Finset.mem_filter.mpr ⟨hy'C, hxy'D⟩
                  · rw [Finset.mem_singleton.mp hv']; exact Finset.mem_filter.mpr ⟨hyC, hxyD⟩
                have hc2 : 2 ≤ (C.filter fun v => (x, v) ∈ D).card := by
                  rw [← Finset.card_pair hne]; exact Finset.card_le_card hsub
                have := hdegA x hxA; omega
              have hy1 : ∀ x' ∈ A, (x', y) ∈ D → x' = x := by
                intro x' hx'A hx'yD
                by_contra hne
                have hsub : ({x', x} : Finset α) ⊆ A.filter fun u => (u, y) ∈ D := by
                  intro u hu
                  rcases Finset.mem_insert.mp hu with rfl | hu'
                  · exact Finset.mem_filter.mpr ⟨hx'A, hx'yD⟩
                  · rw [Finset.mem_singleton.mp hu']; exact Finset.mem_filter.mpr ⟨hxA, hxyD⟩
                have hc2 : 2 ≤ (A.filter fun u => (u, y) ∈ D).card := by
                  rw [← Finset.card_pair hne]; exact Finset.card_le_card hsub
                have := hdegC y hyC; omega
              rw [bipartiteIndepPoly_isolated_edge A C D hxA hyC hxyD hx1 hy1 z, norm_mul]
              have h2le : 2 ≤ n := by
                have h1 : 1 ≤ A.card := Finset.card_pos.mpr ⟨x, hxA⟩
                have h2 : 1 ≤ C.card := Finset.card_pos.mpr ⟨y, hyC⟩
                omega
              have hcard' : (A.erase x).card + (C.erase y).card = n - 2 := by
                rw [Finset.card_erase_of_mem hxA, Finset.card_erase_of_mem hyC]
                have h1 : 1 ≤ A.card := Finset.card_pos.mpr ⟨x, hxA⟩
                have h2 : 1 ≤ C.card := Finset.card_pos.mpr ⟨y, hyC⟩
                omega
              have hsub := ih (n - 2) (by omega) (A.erase x) (C.erase y) D hcard'
              have hpow : αr ^ n = ‖1 + 2 * z‖ * αr ^ (n - 2) := by
                rw [← hα_sq, ← pow_add, show 2 + (n - 2) = n by omega]
              have hDsplit : D ∩ (A ×ˢ C) = insert (x, y) (D ∩ ((A.erase x) ×ˢ (C.erase y))) := by
                ext ⟨x', y'⟩
                simp only [Finset.mem_inter, Finset.mem_product, Finset.mem_insert,
                  Finset.mem_erase, Prod.mk.injEq]
                constructor
                · rintro ⟨hD', hx'A, hy'C⟩
                  by_cases h1 : x' = x
                  · left; exact ⟨h1, hx1 y' hy'C (h1 ▸ hD')⟩
                  · right
                    have h2 : y' ≠ y := fun hy' => h1 (hy1 x' hx'A (hy' ▸ hD'))
                    exact ⟨hD', ⟨h1, hx'A⟩, ⟨h2, hy'C⟩⟩
                · rintro (⟨rfl, rfl⟩ | ⟨hD', ⟨_, hx'A⟩, ⟨_, hy'C⟩⟩)
                  · exact ⟨hxyD, hxA, hyC⟩
                  · exact ⟨hD', hx'A, hy'C⟩
              have hnotm : (x, y) ∉ D ∩ ((A.erase x) ×ˢ (C.erase y)) := by
                intro hm
                exact (Finset.mem_erase.mp (Finset.mem_product.mp (Finset.mem_inter.mp hm).2).1).1 rfl
              rw [hpow]
              refine ⟨mul_le_mul_of_nonneg_left hsub.1 (norm_nonneg _), fun hnm => ?_, fun hlt hltc => ?_⟩
              · have hnm' : ¬ IsBipartiteMatching (D ∩ ((A.erase x) ×ˢ (C.erase y))) := by
                  intro hm'
                  apply hnm
                  rw [hDsplit]
                  intro e₁ he₁ e₂ he₂ hor
                  rcases Finset.mem_insert.mp he₁ with rfl | he₁' <;>
                    rcases Finset.mem_insert.mp he₂ with rfl | he₂'
                  · rfl
                  · exfalso
                    have hp2 := Finset.mem_product.mp (Finset.mem_inter.mp he₂').2
                    rcases hor with h1 | h2
                    · exact (Finset.mem_erase.mp hp2.1).1 h1.symm
                    · exact (Finset.mem_erase.mp hp2.2).1 h2.symm
                  · exfalso
                    have hp1 := Finset.mem_product.mp (Finset.mem_inter.mp he₁').2
                    rcases hor with h1 | h2
                    · exact (Finset.mem_erase.mp hp1.1).1 h1
                    · exact (Finset.mem_erase.mp hp1.2).1 h2
                  · exact hm' e₁ he₁' e₂ he₂' hor
                exact mul_lt_mul_of_pos_left (hsub.2.1 hnm') (by linarith)
              · have hltc' : 2 * (D ∩ ((A.erase x) ×ˢ (C.erase y))).card < n - 2 := by
                  rw [hDsplit, Finset.card_insert_of_notMem hnotm] at hltc
                  omega
                exact mul_lt_mul_of_pos_left (hsub.2.2 hlt hltc') (by linarith)
            · have hAe : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAemp
              have hCe : C = ∅ := by
                by_contra hne
                obtain ⟨y, hyC⟩ := Finset.ne_empty_iff_nonempty.mp hne
                obtain ⟨x, hxA, _⟩ := hisoC y hyC
                exact Finset.notMem_empty x (hAe ▸ hxA)
              subst hAe hCe
              have hn0 : n = 0 := by simpa using hcard.symm
              subst hn0
              rw [bipartiteIndepPoly_restrict ∅ ∅ D z, Finset.empty_product, Finset.inter_empty,
                bipartiteIndepPoly_empty]
              simp only [Finset.card_empty, add_zero, pow_zero, norm_one]
              exact ⟨le_rfl, fun hnm => absurd (fun _ h => (Finset.notMem_empty _ h).elim) hnm,
                fun _ hlt => by simp at hlt⟩

theorem norm_bipartiteIndepPoly_le_matching_of_cos_mem (k : ℕ)
    (D : Finset (Fin k × Fin k)) {θ : ℝ}
    (hlo : -(1 / 12 : ℝ) ≤ Real.cos θ) (hhi : Real.cos θ ≤ (Real.sqrt 2 - 1) / 2) :
    ‖bipartiteIndepPoly (Finset.univ : Finset (Fin k)) (Finset.univ : Finset (Fin k))
      D (invPhaseOfAngle θ)‖ ≤ ‖1 + 2 * invPhaseOfAngle θ‖ ^ k ∧
    (¬ IsBipartiteMatching D →
      ‖bipartiteIndepPoly (Finset.univ : Finset (Fin k)) (Finset.univ : Finset (Fin k))
        D (invPhaseOfAngle θ)‖ < ‖1 + 2 * invPhaseOfAngle θ‖ ^ k) ∧
    (Real.cos θ < (Real.sqrt 2 - 1) / 2 → D.card < k →
      ‖bipartiteIndepPoly (Finset.univ : Finset (Fin k)) (Finset.univ : Finset (Fin k))
        D (invPhaseOfAngle θ)‖ < ‖1 + 2 * invPhaseOfAngle θ‖ ^ k) := by
  have h := norm_bipartiteIndepPoly_le_matching_aux hlo hhi (2 * k)
    (Finset.univ : Finset (Fin k)) (Finset.univ : Finset (Fin k)) D (by simp; omega)
  have hDint : D ∩ ((Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k))) = D := by
    ext ⟨x, y⟩; simp
  have hpow : (Real.sqrt ‖1 + 2 * invPhaseOfAngle θ‖) ^ (2 * k) =
      ‖1 + 2 * invPhaseOfAngle θ‖ ^ k := by
    rw [pow_mul, Real.sq_sqrt (norm_nonneg _)]
  rw [hDint, hpow] at h
  exact ⟨h.1, h.2.1, fun hlt hcard => h.2.2 hlt (by omega)⟩

private theorem bipartiteIndepPoly_of_matching {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (A : Finset α) (C : Finset γ) (D : Finset (α × γ))
    (hsub : D ⊆ A ×ˢ C) (hmat : IsBipartiteMatching D) (z : ℂ) :
    2 * D.card ≤ A.card + C.card ∧
    bipartiteIndepPoly A C D z =
      (1 + 2 * z) ^ D.card * (1 + z) ^ (A.card + C.card - 2 * D.card) := by
  classical
  induction D using Finset.induction_on generalizing A C with
  | empty =>
    simp [bipartiteIndepPoly_empty]
  | insert e D he ih =>
    rcases e with ⟨x, y⟩
    have hxyA : x ∈ A := (Finset.mem_product.mp (hsub (Finset.mem_insert_self _ _))).1
    have hxyC : y ∈ C := (Finset.mem_product.mp (hsub (Finset.mem_insert_self _ _))).2
    have hmatD : IsBipartiteMatching D := fun e₁ h1 e₂ h2 hor =>
      hmat e₁ (Finset.mem_insert_of_mem h1) e₂ (Finset.mem_insert_of_mem h2) hor
    have hsubD : D ⊆ (A.erase x) ×ˢ (C.erase y) := by
      intro ⟨x', y'⟩ hm
      have hpr := Finset.mem_product.mp (hsub (Finset.mem_insert_of_mem hm))
      have hne : (x', y') ≠ (x, y) := fun h => he (h ▸ hm)
      have hx' : x' ≠ x := fun h => hne (hmat (x', y') (Finset.mem_insert_of_mem hm)
        (x, y) (Finset.mem_insert_self _ _) (Or.inl h))
      have hy' : y' ≠ y := fun h => hne (hmat (x', y') (Finset.mem_insert_of_mem hm)
        (x, y) (Finset.mem_insert_self _ _) (Or.inr h))
      exact Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hx', hpr.1⟩, Finset.mem_erase.mpr ⟨hy', hpr.2⟩⟩
    have hx1 : ∀ y' ∈ C, (x, y') ∈ insert (x, y) D → y' = y := fun y' _ hm =>
      congrArg Prod.snd (hmat (x, y') hm (x, y) (Finset.mem_insert_self _ _) (Or.inl rfl))
    have hy1 : ∀ x' ∈ A, (x', y) ∈ insert (x, y) D → x' = x := fun x' _ hm =>
      congrArg Prod.fst (hmat (x', y) hm (x, y) (Finset.mem_insert_self _ _) (Or.inr rfl))
    have hih := ih (A.erase x) (C.erase y) hsubD hmatD
    have hAe : (A.erase x).card = A.card - 1 := Finset.card_erase_of_mem hxyA
    have hCe : (C.erase y).card = C.card - 1 := Finset.card_erase_of_mem hxyC
    have h1A : 1 ≤ A.card := Finset.card_pos.mpr ⟨x, hxyA⟩
    have h1C : 1 ≤ C.card := Finset.card_pos.mpr ⟨y, hxyC⟩
    have hDcard : (insert (x, y) D).card = D.card + 1 := Finset.card_insert_of_notMem he
    have hle : 2 * (insert (x, y) D).card ≤ A.card + C.card := by omega
    refine ⟨hle, ?_⟩
    rw [bipartiteIndepPoly_isolated_edge A C (insert (x, y) D) hxyA hxyC
      (Finset.mem_insert_self _ _) hx1 hy1 z]
    have hres : bipartiteIndepPoly (A.erase x) (C.erase y) (insert (x, y) D) z =
        bipartiteIndepPoly (A.erase x) (C.erase y) D z := by
      rw [bipartiteIndepPoly_restrict (A.erase x) (C.erase y) (insert (x, y) D) z,
        bipartiteIndepPoly_restrict (A.erase x) (C.erase y) D z]
      congr 1
      ext ⟨u, v⟩
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_product, Finset.mem_erase, Prod.mk.injEq]
      constructor
      · rintro ⟨(⟨rfl, rfl⟩ | hD'), ⟨hne, _⟩, _⟩
        · exact absurd rfl hne
        · exact ⟨hD', ⟨hne, by assumption⟩, by assumption⟩
      · rintro ⟨hD', hpr⟩; exact ⟨Or.inr hD', hpr⟩
    rw [hres, hih.2, hDcard, hAe, hCe]
    have hexp : A.card - 1 + (C.card - 1) - 2 * D.card = A.card + C.card - 2 * (D.card + 1) := by omega
    rw [hexp, pow_succ']
    ring

open Classical in
private theorem card_perfect_matchings (k : ℕ) :
    (((Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k))).powerset.filter
      fun D => IsBipartiteMatching D ∧ D.card = k).card = k.factorial := by
  have hcard_perm : (Finset.univ : Finset (Equiv.Perm (Fin k))).card = k.factorial := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← hcard_perm]
  symm
  refine Finset.card_bij (fun (σ : Equiv.Perm (Fin k)) _ => Finset.univ.image fun i : Fin k => (i, σ i))
    ?_ ?_ ?_
  · intro σ _
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun p _ =>
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩), ?_, ?_⟩
    · intro e₁ h1 e₂ h2 hor
      obtain ⟨i₁, -, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨i₂, -, rfl⟩ := Finset.mem_image.mp h2
      rcases hor with heq | heq
      · dsimp only at heq; rw [heq]
      · dsimp only at heq; rw [σ.injective heq]
    · rw [Finset.card_image_of_injective _ (fun i₁ i₂ h => congrArg Prod.fst h),
        Finset.card_univ, Fintype.card_fin]
  · intro σ₁ _ σ₂ _ heq
    ext i
    have hm : (i, σ₁ i) ∈ Finset.univ.image (fun j : Fin k => (j, σ₂ j)) :=
      heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hm
    have hij : j = i := congrArg Prod.fst hj
    have hval : σ₂ j = σ₁ i := congrArg Prod.snd hj
    rw [← hval, hij]
  · intro D hD
    obtain ⟨_, hmat, hcard⟩ := Finset.mem_filter.mp hD
    have hinj1 : Set.InjOn Prod.fst (D : Set (Fin k × Fin k)) := fun e₁ h1 e₂ h2 heq =>
      hmat e₁ h1 e₂ h2 (Or.inl heq)
    have hdom : D.image Prod.fst = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn hinj1, hcard, Fintype.card_fin])
    have hex : ∀ i : Fin k, ∃ j : Fin k, (i, j) ∈ D := fun i => by
      have hi : i ∈ D.image Prod.fst := hdom.symm ▸ Finset.mem_univ i
      obtain ⟨⟨i', j⟩, hmem, heq⟩ := Finset.mem_image.mp hi
      exact ⟨j, by dsimp only at heq; rwa [← heq]⟩
    let f : Fin k → Fin k := fun i => Classical.choose (hex i)
    have hfmem : ∀ i : Fin k, (i, f i) ∈ D := fun i => Classical.choose_spec (hex i)
    have hfinj : Function.Injective f := fun i₁ i₂ heq =>
      congrArg Prod.fst (hmat (i₁, f i₁) (hfmem i₁) (i₂, f i₂) (hfmem i₂) (Or.inr heq))
    let σ : Equiv.Perm (Fin k) := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hfinj)
    refine ⟨σ, Finset.mem_univ _, ?_⟩
    ext ⟨i, j⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨i', rfl, rfl⟩; exact hfmem i'
    · intro hmem
      have hj : j = f i := congrArg Prod.snd (hmat (i, j) hmem (i, f i) (hfmem i) (Or.inl rfl))
      exact ⟨i, rfl, hj.symm⟩

theorem stdLayeredOscillatingSum4D_growth_rate_matching_window {k : ℕ} (hk : 1 ≤ k)
    {maxK : ℕ} (hK : 3 ≤ maxK) {β : ℝ}
    (hlo : -(1 / 12 : ℝ) ≤ Real.cos (bd4CouplingAngle β))
    (hhi : Real.cos (bd4CouplingAngle β) ≤ (Real.sqrt 2 - 1) / 2) :
    Tendsto
      (fun b : ℕ =>
        ‖stdLayeredOscillatingSum4D k (b + 1) k maxK β‖ ^
          ((1 : ℝ) / ((b + 1 : ℕ) : ℝ)))
      atTop
      (𝓝 (‖1 + 2 * invPhaseOfAngle (bd4CouplingAngle β)‖ ^ k)) := by
  classical
  let θ := bd4CouplingAngle β
  let z := invPhaseOfAngle θ
  let A : Finset (Fin k) := Finset.univ
  let M : ℝ := ‖1 + 2 * z‖ ^ k
  have h12_ge1 : 1 ≤ ‖1 + 2 * z‖ := by
    have hsq : ‖1 + 2 * z‖ ^ 2 = 5 + 4 * Real.cos θ := by
      dsimp only [z]
      rw [invPhaseOfAngle_eq_cos_sub_sin, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im, Complex.mul_im,
        Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    have hnn : 0 ≤ ‖1 + 2 * z‖ := norm_nonneg _
    nlinarith
  have h12_ne : 1 + 2 * z ≠ 0 := by rw [← norm_ne_zero_iff]; linarith
  have hMpos : 0 < M := pow_pos (by linarith) k
  have hzn : ‖z‖ = 1 := norm_invPhaseOfAngle θ
  have hzne : z ≠ 0 := by rw [← norm_ne_zero_iff, hzn]; norm_num
  let f : ℕ → ℂ := fun b => bd4LayeredExpansion A A b θ
  have hnorm_eq : ∀ b : ℕ, ‖stdLayeredOscillatingSum4D k b k maxK β‖ = ‖f b‖ := fun b => by
    rw [stdLayeredOscillatingSum4D_eq_indepPolyExpansion k b k hK β, norm_mul]
    have hunit : ‖Complex.exp (Complex.I * (θ : ℂ) * ((k + b + k : ℕ) : ℂ))‖ = 1 := by
      have heq : Complex.I * (θ : ℂ) * ((k + b + k : ℕ) : ℂ) =
          ((θ * ((k + b + k : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    rw [hunit, one_mul]
  simp_rw [hnorm_eq]
  let PM := (A ×ˢ A).powerset.filter fun D => IsBipartiteMatching D ∧ D.card = k
  have hPM_card : PM.card = k.factorial := card_perfect_matchings k
  have hPM_poly : ∀ D ∈ PM, bipartiteIndepPoly A A D z = (1 + 2 * z) ^ k := by
    intro D hD
    obtain ⟨hDsub, hmat, hcard⟩ := Finset.mem_filter.mp hD
    have h := (bipartiteIndepPoly_of_matching A A D (Finset.mem_powerset.mp hDsub) hmat z).2
    rw [hcard, Finset.card_univ, Fintype.card_fin] at h
    simpa [show k + k - 2 * k = 0 by omega] using h
  have hPM_diff : ∀ D ∈ PM, ∀ e ∈ D,
      bipartiteIndepPoly A A (D.erase e) z - bipartiteIndepPoly A A D z =
        z ^ 2 * (1 + 2 * z) ^ (k - 1) := by
    intro D hD e he
    obtain ⟨hDsub, hmat, hcard⟩ := Finset.mem_filter.mp hD
    have hmat' : IsBipartiteMatching (D.erase e) := fun e₁ h1 e₂ h2 hor =>
      hmat e₁ (Finset.mem_of_mem_erase h1) e₂ (Finset.mem_of_mem_erase h2) hor
    have hsub' : D.erase e ⊆ A ×ˢ A := (Finset.erase_subset e D).trans (Finset.mem_powerset.mp hDsub)
    have h1 := (bipartiteIndepPoly_of_matching A A (D.erase e) hsub' hmat' z).2
    rw [Finset.card_erase_of_mem he, hcard, Finset.card_univ, Fintype.card_fin,
      show k + k - 2 * (k - 1) = 2 by omega] at h1
    rw [h1, hPM_poly D hD]
    have hpow : (1 + 2 * z) ^ k = (1 + 2 * z) * (1 + 2 * z) ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
    rw [hpow]
    ring
  have hlam : ‖(1 + 2 * z) ^ k‖ = M := by rw [norm_pow]
  by_cases h8 : phaseOfAngle θ ^ 8 = 1
  · have hcos_lt : Real.cos θ < (Real.sqrt 2 - 1) / 2 :=
      lt_of_le_of_ne hhi fun heq => phaseOfAngle_pow_eight_ne_one_of_cos_eq_crit heq h8
    have hd1_ne : bd4Delta θ 1 ≠ 0 := by
      intro hd1
      change Complex.exp (Complex.I * (θ : ℂ) * ((9 : ℤ) : ℂ)) - 1 = 0 at hd1
      have h9 : Complex.exp (Complex.I * (θ : ℂ) * ((9 : ℤ) : ℂ)) = phaseOfAngle θ ^ 8 * phaseOfAngle θ := by
        unfold phaseOfAngle
        rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [h9, h8, one_mul] at hd1
      have hph1 : phaseOfAngle θ = 1 := sub_eq_zero.mp hd1
      have hcos1 : Real.cos θ = 1 := by
        have hre := congrArg Complex.re hph1
        unfold phaseOfAngle at hre
        rw [mul_comm, Complex.exp_mul_I, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im,
          Complex.one_re] at hre
        linarith
      have hrt2 : Real.sqrt 2 < 2 := by
        have h := Real.sqrt_lt_sqrt (by norm_num) (show (2 : ℝ) < 2 ^ 2 by norm_num)
        rwa [Real.sqrt_sq (by norm_num)] at h
      linarith
    have hcoeff_PM : ∀ D ∈ PM, bd4ExpansionCoeff A A D k θ =
        (k.factorial : ℂ) * bd4Delta θ 1 ^ k * (z ^ 2 * (1 + 2 * z) ^ (k - 1)) ^ k := by
      intro D hD
      have hcard : D.card = k := (Finset.mem_filter.mp hD).2.2
      have h := (bd4ExpansionCoeff_of_pow_eight_eq_one A A D h8).2
      rw [hcard] at h
      rw [h, Finset.prod_congr rfl fun e he => hPM_diff D hD e he, Finset.prod_const, hcard]
    let Aval : ℂ := (k.factorial : ℂ) * ((k.factorial : ℂ) * bd4Delta θ 1 ^ k *
      (z ^ 2 * (1 + 2 * z) ^ (k - 1)) ^ k)
    have hAne : Aval ≠ 0 := by
      have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      exact mul_ne_zero hkf (mul_ne_zero (mul_ne_zero hkf (pow_ne_zero k hd1_ne))
        (pow_ne_zero k (mul_ne_zero (pow_ne_zero 2 hzne) (pow_ne_zero (k - 1) h12_ne))))
    let nonPM := (A ×ˢ A).powerset.filter fun D => ¬ (IsBipartiteMatching D ∧ D.card = k)
    have hlt_nonPM : ∀ D ∈ nonPM, ‖bipartiteIndepPoly A A D z‖ < M := by
      intro D hD
      have h1 := Finset.mem_filter.mp hD
      have hres := norm_bipartiteIndepPoly_le_matching_of_cos_mem k D hlo hhi
      by_cases hm : IsBipartiteMatching D
      · have hle : D.card ≤ k := by
          have := (bipartiteIndepPoly_of_matching A A D (Finset.mem_powerset.mp h1.1) hm z).1
          simp [A] at this; omega
        have hlt : D.card < k := lt_of_le_of_ne hle fun heq => h1.2 ⟨hm, heq⟩
        exact hres.2.2 hcos_lt hlt
      · exact hres.2.1 hm
    let r : ℝ := if hne : nonPM.Nonempty then nonPM.sup' hne fun D => ‖bipartiteIndepPoly A A D z‖ else 0
    have hrM : r < M := by
      dsimp only [r]
      by_cases hne : nonPM.Nonempty
      · rw [dite_eq_left hne]; exact (Finset.sup'_lt_iff hne).mpr hlt_nonPM
      · rw [dite_eq_right hne]; exact hMpos
    let r' : ℝ := max r (M / 2)
    have hr'pos : 0 < r' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hr'M : r' < M := max_lt hrM (by linarith)
    let C1 : ℝ := ∑ D ∈ PM, ∑ j ∈ Finset.range k, ‖bd4ExpansionCoeff A A D j θ‖
    let C2 : ℝ := ∑ D ∈ nonPM, ∑ j ∈ Finset.range (3 * D.card + 1),
      ‖bd4ExpansionCoeff A A D j θ‖ * (1 / r') ^ j
    refine (tendsto_rpow_inv_of_dominant_term (C1 := C1) (C2 := C2) f hMpos hlam hAne k
      (le_of_lt hr'pos) hr'M (3 * k * k) ?_).1
    filter_upwards [eventually_ge_atTop (3 * k * k)] with b hb
    have hkb : k ≤ b := by nlinarith
    refine ⟨hkb, ?_⟩
    rw [ite_eq_right (by omega : k ≠ 0)]
    have hpart : (A ×ˢ A).powerset = PM ∪ nonPM := by
      ext D
      simp only [PM, nonPM, Finset.mem_union, Finset.mem_filter]
      by_cases h : IsBipartiteMatching D ∧ D.card = k
      · exact ⟨fun hD => Or.inl ⟨hD, h⟩, fun h1 => h1.elim And.left And.left⟩
      · exact ⟨fun hD => Or.inr ⟨hD, h⟩, fun h1 => h1.elim And.left And.left⟩
    have hdisj : Disjoint PM nonPM := by
      rw [Finset.disjoint_left]; intro D h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hPM_sum :
        (∑ D ∈ PM, ∑ j ∈ Finset.range (min b (3 * D.card) + 1),
          (b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * bipartiteIndepPoly A A D z ^ (b - j)) -
        Aval * (b.choose k : ℂ) * ((1 + 2 * z) ^ k) ^ (b - k) =
        ∑ D ∈ PM, ∑ j ∈ Finset.range k,
          (b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * ((1 + 2 * z) ^ k) ^ (b - j) := by
      have hterm : ∀ D ∈ PM,
          (∑ j ∈ Finset.range (min b (3 * D.card) + 1),
            (b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * bipartiteIndepPoly A A D z ^ (b - j)) =
          (b.choose k : ℂ) * ((k.factorial : ℂ) * bd4Delta θ 1 ^ k *
            (z ^ 2 * (1 + 2 * z) ^ (k - 1)) ^ k) * ((1 + 2 * z) ^ k) ^ (b - k) +
          ∑ j ∈ Finset.range k,
            (b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * ((1 + 2 * z) ^ k) ^ (b - j) := by
        intro D hD
        have hcard : D.card = k := (Finset.mem_filter.mp hD).2.2
        have hle : k + 1 ≤ min b (3 * D.card) + 1 := by omega
        have hsub_eq :
            (∑ j ∈ Finset.range (k + 1),
              (b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * bipartiteIndepPoly A A D z ^ (b - j)) =
            ∑ j ∈ Finset.range (min b (3 * D.card) + 1),
              (b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * bipartiteIndepPoly A A D z ^ (b - j) := by
          refine Finset.sum_subset (Finset.range_mono hle) fun j hj hnot => ?_
          have hjgt : D.card < j := by
            have := Finset.mem_range.mp hj
            simp only [Finset.mem_range] at hnot
            omega
          rw [(bd4ExpansionCoeff_of_pow_eight_eq_one A A D h8).1 j hjgt, mul_zero, zero_mul]
        rw [← hsub_eq, Finset.sum_range_succ, hPM_poly D hD, hcoeff_PM D hD]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, hPM_card, nsmul_eq_mul]
      dsimp only [Aval]
      ring
    have hdiff : f b - Aval * (b.choose k : ℂ) * ((1 + 2 * z) ^ k) ^ (b - k) =
        (∑ D ∈ PM, ∑ j ∈ Finset.range k,
          (b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * ((1 + 2 * z) ^ k) ^ (b - j)) +
        ∑ D ∈ nonPM, ∑ j ∈ Finset.range (min b (3 * D.card) + 1),
          (b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * bipartiteIndepPoly A A D z ^ (b - j) := by
      dsimp only [f, bd4LayeredExpansion]
      rw [hpart, Finset.sum_union hdisj, ← hPM_sum]
      ring
    rw [hdiff]
    have h1 : ‖∑ D ∈ PM, ∑ j ∈ Finset.range k,
        (b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * ((1 + 2 * z) ^ k) ^ (b - j)‖ ≤
        C1 * ((b : ℝ) + 1) ^ (k - 1) * M ^ b := by
      refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)).trans ?_
      calc
        ∑ D ∈ PM, ∑ j ∈ Finset.range k,
            ‖(b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * ((1 + 2 * z) ^ k) ^ (b - j)‖
          ≤ ∑ D ∈ PM, ∑ j ∈ Finset.range k,
              ‖bd4ExpansionCoeff A A D j θ‖ * (((b : ℝ) + 1) ^ (k - 1) * M ^ b) := by
            refine Finset.sum_le_sum fun D _ => Finset.sum_le_sum fun j hj => ?_
            have hjk1 : j ≤ k - 1 := by have := Finset.mem_range.mp hj; omega
            rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, hlam]
            have hM1 : 1 ≤ M := one_le_pow₀ h12_ge1
            have hpow : M ^ (b - j) ≤ M ^ b := pow_le_pow_right₀ hM1 (Nat.sub_le b j)
            have hch := choose_le_add_one_pow b j (k - 1) hjk1
            have hs := mul_le_mul
              (mul_le_mul_of_nonneg_right hch (norm_nonneg (bd4ExpansionCoeff A A D j θ))) hpow
              (by positivity) (by positivity)
            linarith
        _ = C1 * ((b : ℝ) + 1) ^ (k - 1) * M ^ b := by
            dsimp only [C1]; simp_rw [← Finset.sum_mul]; ring
    have h2 : ‖∑ D ∈ nonPM, ∑ j ∈ Finset.range (min b (3 * D.card) + 1),
        (b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * bipartiteIndepPoly A A D z ^ (b - j)‖ ≤
        C2 * ((b : ℝ) + 1) ^ (3 * k * k) * r' ^ b := by
      refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)).trans ?_
      calc
        ∑ D ∈ nonPM, ∑ j ∈ Finset.range (min b (3 * D.card) + 1),
            ‖(b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * bipartiteIndepPoly A A D z ^ (b - j)‖
          ≤ ∑ D ∈ nonPM, ∑ j ∈ Finset.range (3 * D.card + 1),
              (‖bd4ExpansionCoeff A A D j θ‖ * (1 / r') ^ j) * (((b : ℝ) + 1) ^ (3 * k * k) * r' ^ b) := by
            refine Finset.sum_le_sum fun D hD => ?_
            have hDcard : D.card ≤ k * k := by
              have := Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1)
              simpa [A, Finset.card_product, Fintype.card_fin] using this
            have hIle : ‖bipartiteIndepPoly A A D z‖ ≤ r' := by
              have hne : nonPM.Nonempty := ⟨D, hD⟩
              have hrle : ‖bipartiteIndepPoly A A D z‖ ≤ r := by
                dsimp only [r]; rw [dite_eq_left hne]
                exact Finset.le_sup' (fun D' => ‖bipartiteIndepPoly A A D' z‖) hD
              exact hrle.trans (le_max_left _ _)
            refine (Finset.sum_le_sum fun j hj => ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_mono (Nat.succ_le_succ (min_le_right b (3 * D.card))))
                fun _ _ _ => by positivity)
            have hjb : j ≤ b := by have := Finset.mem_range.mp hj; omega
            have hjD : j ≤ 3 * D.card := by have := Finset.mem_range.mp hj; omega
            have hj3 : j ≤ 3 * k * k := by nlinarith
            rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
            have hpow : ‖bipartiteIndepPoly A A D z‖ ^ (b - j) ≤ (1 / r') ^ j * r' ^ b := by
              have hs1 : ‖bipartiteIndepPoly A A D z‖ ^ (b - j) ≤ r' ^ (b - j) :=
                pow_le_pow_left₀ (norm_nonneg _) hIle (b - j)
              have hs2 : r' ^ (b - j) = (1 / r') ^ j * r' ^ b := by
                have hmul : r' ^ (b - j) * r' ^ j = r' ^ b := by rw [← pow_add, Nat.sub_add_cancel hjb]
                have hne' : r' ^ j ≠ 0 := ne_of_gt (pow_pos hr'pos j)
                rw [one_div, inv_pow]; field_simp [hne']; exact hmul
              exact hs1.trans_eq hs2
            have hch := choose_le_add_one_pow b j (3 * k * k) hj3
            have hs := mul_le_mul
              (mul_le_mul_of_nonneg_right hch (norm_nonneg (bd4ExpansionCoeff A A D j θ))) hpow
              (by positivity) (by positivity)
            linarith
        _ = C2 * ((b : ℝ) + 1) ^ (3 * k * k) * r' ^ b := by
            dsimp only [C2]; simp_rw [← Finset.sum_mul]; ring
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  · have hd3_ne : bd4Delta θ 3 ≠ 0 := by
      intro hd3
      apply h8
      have hexp : Complex.exp (Complex.I * (θ : ℂ) * ((8 : ℤ) : ℂ)) = phaseOfAngle θ ^ 8 := by
        unfold phaseOfAngle
        rw [← Complex.exp_natCast_mul]
        congr 1; push_cast; ring
      change Complex.exp (Complex.I * (θ : ℂ) * ((8 : ℤ) : ℂ)) - 1 = 0 at hd3
      rw [hexp] at hd3
      exact sub_eq_zero.mp hd3
    have hcoeff_PM : ∀ D ∈ PM, bd4ExpansionCoeff A A D (3 * k) θ =
        (((3 * k).factorial : ℂ) * bd4Delta θ 3 ^ k *
          (z ^ 2 * (1 + 2 * z) ^ (k - 1)) ^ (3 * k)) / (6 : ℂ) ^ k := by
      intro D hD
      have hcard : D.card = k := (Finset.mem_filter.mp hD).2.2
      have h := bd4ExpansionCoeff_top_eq A A D θ
      rw [hcard] at h
      have hprod : (∏ e ∈ D, (bipartiteIndepPoly A A (D.erase e) z - bipartiteIndepPoly A A D z) ^ 3) =
          (z ^ 2 * (1 + 2 * z) ^ (k - 1)) ^ (3 * k) := by
        rw [Finset.prod_congr rfl fun e he => by rw [hPM_diff D hD e he], Finset.prod_const, hcard,
          ← pow_mul]
      rw [hprod] at h
      have h6ne : (6 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
      exact eq_div_of_mul_eq h6ne (by rw [mul_comm]; exact h)
    let Aval : ℂ := (k.factorial : ℂ) * ((((3 * k).factorial : ℂ) * bd4Delta θ 3 ^ k *
      (z ^ 2 * (1 + 2 * z) ^ (k - 1)) ^ (3 * k)) / (6 : ℂ) ^ k)
    have hAne : Aval ≠ 0 := by
      have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have h3kf : ((3 * k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (3 * k))
      have h6ne : (6 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
      exact mul_ne_zero hkf (div_ne_zero (mul_ne_zero (mul_ne_zero h3kf (pow_ne_zero k hd3_ne))
        (pow_ne_zero (3 * k) (mul_ne_zero (pow_ne_zero 2 hzne) (pow_ne_zero (k - 1) h12_ne)))) h6ne)
    let SM := (A ×ˢ A).powerset.filter fun D => IsBipartiteMatching D ∧ D.card < k
    let NM := (A ×ˢ A).powerset.filter fun D => ¬ IsBipartiteMatching D
    have hlt_NM : ∀ D ∈ NM, ‖bipartiteIndepPoly A A D z‖ < M := fun D hD =>
      (norm_bipartiteIndepPoly_le_matching_of_cos_mem k D hlo hhi).2.1 (Finset.mem_filter.mp hD).2
    let r : ℝ := if hne : NM.Nonempty then NM.sup' hne fun D => ‖bipartiteIndepPoly A A D z‖ else 0
    have hrM : r < M := by
      dsimp only [r]
      by_cases hne : NM.Nonempty
      · rw [dite_eq_left hne]; exact (Finset.sup'_lt_iff hne).mpr hlt_NM
      · rw [dite_eq_right hne]; exact hMpos
    let r' : ℝ := max r (M / 2)
    have hr'pos : 0 < r' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hr'M : r' < M := max_lt hrM (by linarith)
    let C1 : ℝ := (∑ D ∈ PM, ∑ j ∈ Finset.range (3 * k), ‖bd4ExpansionCoeff A A D j θ‖) +
      ∑ D ∈ SM, ∑ j ∈ Finset.range (3 * D.card + 1), ‖bd4ExpansionCoeff A A D j θ‖
    let C2 : ℝ := ∑ D ∈ NM, ∑ j ∈ Finset.range (3 * D.card + 1),
      ‖bd4ExpansionCoeff A A D j θ‖ * (1 / r') ^ j
    refine (tendsto_rpow_inv_of_dominant_term (C1 := C1) (C2 := C2) f hMpos hlam hAne (3 * k)
      (le_of_lt hr'pos) hr'M (3 * k * k) ?_).1
    filter_upwards [eventually_ge_atTop (3 * k * k)] with b hb
    have h3kb : 3 * k ≤ b := by nlinarith
    refine ⟨h3kb, ?_⟩
    rw [ite_eq_right (by omega : 3 * k ≠ 0)]
    have hpart1 : (A ×ˢ A).powerset = (PM ∪ SM) ∪ NM := by
      ext D
      simp only [PM, SM, NM, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hD
        by_cases hm : IsBipartiteMatching D
        · left
          have hle : D.card ≤ k := by
            have := (bipartiteIndepPoly_of_matching A A D (Finset.mem_powerset.mp hD) hm z).1
            simp [A] at this; omega
          rcases eq_or_lt_of_le hle with heq | hlt
          · exact Or.inl ⟨hD, hm, heq⟩
          · exact Or.inr ⟨hD, hm, hlt⟩
        · exact Or.inr ⟨hD, hm⟩
      · rintro ((⟨hD, _⟩ | ⟨hD, _⟩) | ⟨hD, _⟩) <;> exact hD
    have hdisj1 : Disjoint (PM ∪ SM) NM := by
      rw [Finset.disjoint_left]; intro D h1 h2
      have hnm := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h | h
      · exact hnm (Finset.mem_filter.mp h).2.1
      · exact hnm (Finset.mem_filter.mp h).2.1
    have hdisj2 : Disjoint PM SM := by
      rw [Finset.disjoint_left]; intro D h1 h2
      have hc1 := (Finset.mem_filter.mp h1).2.2
      have hc2 := (Finset.mem_filter.mp h2).2.2
      omega
    have hPM_sum :
        (∑ D ∈ PM, ∑ j ∈ Finset.range (min b (3 * D.card) + 1),
          (b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * bipartiteIndepPoly A A D z ^ (b - j)) -
        Aval * (b.choose (3 * k) : ℂ) * ((1 + 2 * z) ^ k) ^ (b - 3 * k) =
        ∑ D ∈ PM, ∑ j ∈ Finset.range (3 * k),
          (b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * ((1 + 2 * z) ^ k) ^ (b - j) := by
      have hterm : ∀ D ∈ PM,
          (∑ j ∈ Finset.range (min b (3 * D.card) + 1),
            (b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * bipartiteIndepPoly A A D z ^ (b - j)) =
          (b.choose (3 * k) : ℂ) * ((((3 * k).factorial : ℂ) * bd4Delta θ 3 ^ k *
            (z ^ 2 * (1 + 2 * z) ^ (k - 1)) ^ (3 * k)) / (6 : ℂ) ^ k) * ((1 + 2 * z) ^ k) ^ (b - 3 * k) +
          ∑ j ∈ Finset.range (3 * k),
            (b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * ((1 + 2 * z) ^ k) ^ (b - j) := by
        intro D hD
        have hcard : D.card = k := (Finset.mem_filter.mp hD).2.2
        rw [hcard, min_eq_right h3kb, Finset.sum_range_succ, hPM_poly D hD, hcoeff_PM D hD]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, hPM_card, nsmul_eq_mul]
      dsimp only [Aval]
      ring
    have hdiff : f b - Aval * (b.choose (3 * k) : ℂ) * ((1 + 2 * z) ^ k) ^ (b - 3 * k) =
        ((∑ D ∈ PM, ∑ j ∈ Finset.range (3 * k),
          (b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * ((1 + 2 * z) ^ k) ^ (b - j)) +
         ∑ D ∈ SM, ∑ j ∈ Finset.range (min b (3 * D.card) + 1),
          (b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * bipartiteIndepPoly A A D z ^ (b - j)) +
        ∑ D ∈ NM, ∑ j ∈ Finset.range (min b (3 * D.card) + 1),
          (b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * bipartiteIndepPoly A A D z ^ (b - j) := by
      dsimp only [f, bd4LayeredExpansion]
      rw [hpart1, Finset.sum_union hdisj1, Finset.sum_union hdisj2, ← hPM_sum]
      ring
    rw [hdiff]
    have hM1 : 1 ≤ M := one_le_pow₀ h12_ge1
    have h1a : ‖∑ D ∈ PM, ∑ j ∈ Finset.range (3 * k),
        (b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * ((1 + 2 * z) ^ k) ^ (b - j)‖ ≤
        (∑ D ∈ PM, ∑ j ∈ Finset.range (3 * k), ‖bd4ExpansionCoeff A A D j θ‖) *
          ((b : ℝ) + 1) ^ (3 * k - 1) * M ^ b := by
      refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)).trans ?_
      calc
        ∑ D ∈ PM, ∑ j ∈ Finset.range (3 * k),
            ‖(b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * ((1 + 2 * z) ^ k) ^ (b - j)‖
          ≤ ∑ D ∈ PM, ∑ j ∈ Finset.range (3 * k),
              ‖bd4ExpansionCoeff A A D j θ‖ * (((b : ℝ) + 1) ^ (3 * k - 1) * M ^ b) := by
            refine Finset.sum_le_sum fun D _ => Finset.sum_le_sum fun j hj => ?_
            have hjk1 : j ≤ 3 * k - 1 := by have := Finset.mem_range.mp hj; omega
            rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, hlam]
            have hpow : M ^ (b - j) ≤ M ^ b := pow_le_pow_right₀ hM1 (Nat.sub_le b j)
            have hch := choose_le_add_one_pow b j (3 * k - 1) hjk1
            have hs := mul_le_mul
              (mul_le_mul_of_nonneg_right hch (norm_nonneg (bd4ExpansionCoeff A A D j θ))) hpow
              (by positivity) (by positivity)
            linarith
        _ = (∑ D ∈ PM, ∑ j ∈ Finset.range (3 * k), ‖bd4ExpansionCoeff A A D j θ‖) *
              ((b : ℝ) + 1) ^ (3 * k - 1) * M ^ b := by
            simp_rw [← Finset.sum_mul]; ring
    have h1b : ‖∑ D ∈ SM, ∑ j ∈ Finset.range (min b (3 * D.card) + 1),
        (b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * bipartiteIndepPoly A A D z ^ (b - j)‖ ≤
        (∑ D ∈ SM, ∑ j ∈ Finset.range (3 * D.card + 1), ‖bd4ExpansionCoeff A A D j θ‖) *
          ((b : ℝ) + 1) ^ (3 * k - 1) * M ^ b := by
      refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)).trans ?_
      calc
        ∑ D ∈ SM, ∑ j ∈ Finset.range (min b (3 * D.card) + 1),
            ‖(b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * bipartiteIndepPoly A A D z ^ (b - j)‖
          ≤ ∑ D ∈ SM, ∑ j ∈ Finset.range (3 * D.card + 1),
              ‖bd4ExpansionCoeff A A D j θ‖ * (((b : ℝ) + 1) ^ (3 * k - 1) * M ^ b) := by
            refine Finset.sum_le_sum fun D hD => ?_
            have hDlt : D.card < k := (Finset.mem_filter.mp hD).2.2
            have hIle : ‖bipartiteIndepPoly A A D z‖ ≤ M :=
              (norm_bipartiteIndepPoly_le_matching_of_cos_mem k D hlo hhi).1
            refine (Finset.sum_le_sum fun j hj => ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_mono (Nat.succ_le_succ (min_le_right b (3 * D.card))))
                fun _ _ _ => by positivity)
            have hj3 : j ≤ 3 * k - 1 := by have := Finset.mem_range.mp hj; omega
            rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
            have hpow : ‖bipartiteIndepPoly A A D z‖ ^ (b - j) ≤ M ^ b :=
              (pow_le_pow_left₀ (norm_nonneg _) hIle (b - j)).trans (pow_le_pow_right₀ hM1 (Nat.sub_le b j))
            have hch := choose_le_add_one_pow b j (3 * k - 1) hj3
            have hs := mul_le_mul
              (mul_le_mul_of_nonneg_right hch (norm_nonneg (bd4ExpansionCoeff A A D j θ))) hpow
              (by positivity) (by positivity)
            linarith
        _ = (∑ D ∈ SM, ∑ j ∈ Finset.range (3 * D.card + 1), ‖bd4ExpansionCoeff A A D j θ‖) *
              ((b : ℝ) + 1) ^ (3 * k - 1) * M ^ b := by
            simp_rw [← Finset.sum_mul]; ring
    have h2 : ‖∑ D ∈ NM, ∑ j ∈ Finset.range (min b (3 * D.card) + 1),
        (b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * bipartiteIndepPoly A A D z ^ (b - j)‖ ≤
        C2 * ((b : ℝ) + 1) ^ (3 * k * k) * r' ^ b := by
      refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)).trans ?_
      calc
        ∑ D ∈ NM, ∑ j ∈ Finset.range (min b (3 * D.card) + 1),
            ‖(b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * bipartiteIndepPoly A A D z ^ (b - j)‖
          ≤ ∑ D ∈ NM, ∑ j ∈ Finset.range (3 * D.card + 1),
              (‖bd4ExpansionCoeff A A D j θ‖ * (1 / r') ^ j) * (((b : ℝ) + 1) ^ (3 * k * k) * r' ^ b) := by
            refine Finset.sum_le_sum fun D hD => ?_
            have hDcard : D.card ≤ k * k := by
              have := Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1)
              simpa [A, Finset.card_product, Fintype.card_fin] using this
            have hIle : ‖bipartiteIndepPoly A A D z‖ ≤ r' := by
              have hne : NM.Nonempty := ⟨D, hD⟩
              have hrle : ‖bipartiteIndepPoly A A D z‖ ≤ r := by
                dsimp only [r]; rw [dite_eq_left hne]
                exact Finset.le_sup' (fun D' => ‖bipartiteIndepPoly A A D' z‖) hD
              exact hrle.trans (le_max_left _ _)
            refine (Finset.sum_le_sum fun j hj => ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_mono (Nat.succ_le_succ (min_le_right b (3 * D.card))))
                fun _ _ _ => by positivity)
            have hjb : j ≤ b := by have := Finset.mem_range.mp hj; omega
            have hjD : j ≤ 3 * D.card := by have := Finset.mem_range.mp hj; omega
            have hj3 : j ≤ 3 * k * k := by nlinarith
            rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
            have hpow : ‖bipartiteIndepPoly A A D z‖ ^ (b - j) ≤ (1 / r') ^ j * r' ^ b := by
              have hs1 : ‖bipartiteIndepPoly A A D z‖ ^ (b - j) ≤ r' ^ (b - j) :=
                pow_le_pow_left₀ (norm_nonneg _) hIle (b - j)
              have hs2 : r' ^ (b - j) = (1 / r') ^ j * r' ^ b := by
                have hmul : r' ^ (b - j) * r' ^ j = r' ^ b := by rw [← pow_add, Nat.sub_add_cancel hjb]
                have hne' : r' ^ j ≠ 0 := ne_of_gt (pow_pos hr'pos j)
                rw [one_div, inv_pow]; field_simp [hne']; exact hmul
              exact hs1.trans_eq hs2
            have hch := choose_le_add_one_pow b j (3 * k * k) hj3
            have hs := mul_le_mul
              (mul_le_mul_of_nonneg_right hch (norm_nonneg (bd4ExpansionCoeff A A D j θ))) hpow
              (by positivity) (by positivity)
            linarith
        _ = C2 * ((b : ℝ) + 1) ^ (3 * k * k) * r' ^ b := by
            dsimp only [C2]; simp_rw [← Finset.sum_mul]; ring
    have h1 : ‖(∑ D ∈ PM, ∑ j ∈ Finset.range (3 * k),
        (b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * ((1 + 2 * z) ^ k) ^ (b - j)) +
        ∑ D ∈ SM, ∑ j ∈ Finset.range (min b (3 * D.card) + 1),
        (b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * bipartiteIndepPoly A A D z ^ (b - j)‖ ≤
        C1 * ((b : ℝ) + 1) ^ (3 * k - 1) * M ^ b := by
      have hC1_eq :
          (∑ D ∈ PM, ∑ j ∈ Finset.range (3 * k), ‖bd4ExpansionCoeff A A D j θ‖) *
            ((b : ℝ) + 1) ^ (3 * k - 1) * M ^ b +
          (∑ D ∈ SM, ∑ j ∈ Finset.range (3 * D.card + 1), ‖bd4ExpansionCoeff A A D j θ‖) *
            ((b : ℝ) + 1) ^ (3 * k - 1) * M ^ b =
          C1 * ((b : ℝ) + 1) ^ (3 * k - 1) * M ^ b := by
        dsimp only [C1]; ring
      exact ((norm_add_le _ _).trans (add_le_add h1a h1b)).trans_eq hC1_eq
    exact (norm_add_le _ _).trans (add_le_add h1 h2)

private abbrev Poly7 := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ

private def bit3 (m : Fin 8) (j : Fin 3) : Bool :=
  (m.val / 2 ^ j.val) % 2 == 1

private def pop3 (m : Fin 8) : ℕ :=
  (if bit3 m 0 then 1 else 0) + (if bit3 m 1 then 1 else 0) + (if bit3 m 2 then 1 else 0)

private def or3 (a b : Fin 8) : Fin 8 :=
  ⟨(if bit3 a 0 || bit3 b 0 then 1 else 0) +
   (if bit3 a 1 || bit3 b 1 then 2 else 0) +
   (if bit3 a 2 || bit3 b 2 then 4 else 0), by
    cases bit3 a 0 <;> cases bit3 b 0 <;> cases bit3 a 1 <;> cases bit3 b 1 <;>
      cases bit3 a 2 <;> cases bit3 b 2 <;> decide⟩

private def forb3 (r0 r1 r2 sA : Fin 8) : Fin 8 :=
  or3 (if bit3 sA 0 then r0 else 0)
    (or3 (if bit3 sA 1 then r1 else 0) (if bit3 sA 2 then r2 else 0))

private def choose3 (n k : ℕ) : ℕ :=
  match n, k with
  | _, 0 => 1
  | 1, 1 => 1
  | 2, 1 => 2
  | 2, 2 => 1
  | 3, 1 => 3
  | 3, 2 => 3
  | 3, 3 => 1
  | _, _ => 0

private def termCoeff3 (a b k : ℕ) : ℕ :=
  if a ≤ k then choose3 b (k - a) else 0

private def indepCoeffAt3 (r0 r1 r2 : Fin 8) (k : ℕ) : ℤ :=
  ((termCoeff3 0 (3 - pop3 (forb3 r0 r1 r2 0)) k +
    termCoeff3 1 (3 - pop3 (forb3 r0 r1 r2 1)) k +
    termCoeff3 1 (3 - pop3 (forb3 r0 r1 r2 2)) k +
    termCoeff3 2 (3 - pop3 (forb3 r0 r1 r2 3)) k +
    termCoeff3 1 (3 - pop3 (forb3 r0 r1 r2 4)) k +
    termCoeff3 2 (3 - pop3 (forb3 r0 r1 r2 5)) k +
    termCoeff3 2 (3 - pop3 (forb3 r0 r1 r2 6)) k +
    termCoeff3 3 (3 - pop3 (forb3 r0 r1 r2 7)) k : ℕ) : ℤ)

private def indepCoeffs3 (r0 r1 r2 : Fin 8) : Poly7 :=
  (indepCoeffAt3 r0 r1 r2 0, indepCoeffAt3 r0 r1 r2 1, indepCoeffAt3 r0 r1 r2 2,
   indepCoeffAt3 r0 r1 r2 3, indepCoeffAt3 r0 r1 r2 4, indepCoeffAt3 r0 r1 r2 5,
   indepCoeffAt3 r0 r1 r2 6)

private def subPoly7 (p q : Poly7) : Poly7 :=
  (p.1 - q.1, p.2.1 - q.2.1, p.2.2.1 - q.2.2.1, p.2.2.2.1 - q.2.2.2.1,
   p.2.2.2.2.1 - q.2.2.2.2.1, p.2.2.2.2.2.1 - q.2.2.2.2.2.1, p.2.2.2.2.2.2 - q.2.2.2.2.2.2)

private def fullOfPoly7 (p : Poly7) : Poly7 :=
  subPoly7 p (1, 6, 6, 2, 0, 0, 0)

private def evalPolyC7 (p : Poly7) (z : ℂ) : ℂ :=
  (p.1 : ℂ) + (p.2.1 : ℂ) * z + (p.2.2.1 : ℂ) * z ^ 2 + (p.2.2.2.1 : ℂ) * z ^ 3 +
    (p.2.2.2.2.1 : ℂ) * z ^ 4 + (p.2.2.2.2.2.1 : ℂ) * z ^ 5 + (p.2.2.2.2.2.2 : ℂ) * z ^ 6

private def evalPolyR7 (p : Poly7) (x : ℝ) : ℝ :=
  (p.1 : ℝ) + (p.2.1 : ℝ) * x + (p.2.2.1 : ℝ) * x ^ 2 + (p.2.2.2.1 : ℝ) * x ^ 3 +
    (p.2.2.2.2.1 : ℝ) * x ^ 4 + (p.2.2.2.2.2.1 : ℝ) * x ^ 5 + (p.2.2.2.2.2.2 : ℝ) * x ^ 6

private def normSqCosCoeffs7 (p : Poly7) : Poly7 :=
  let c0 := p.1
  let c1 := p.2.1
  let c2 := p.2.2.1
  let c3 := p.2.2.2.1
  let c4 := p.2.2.2.2.1
  let c5 := p.2.2.2.2.2.1
  let c6 := p.2.2.2.2.2.2
  (c0 * c0 + c1 * c1 + c2 * c2 + c3 * c3 + c4 * c4 + c5 * c5 + c6 * c6 -
      2 * c0 * c2 + 2 * c0 * c4 - 2 * c0 * c6 - 2 * c1 * c3 + 2 * c1 * c5 -
      2 * c2 * c4 + 2 * c2 * c6 - 2 * c3 * c5 - 2 * c4 * c6,
   2 * c0 * c1 - 6 * c0 * c3 + 10 * c0 * c5 + 2 * c1 * c2 - 6 * c1 * c4 + 10 * c1 * c6 +
      2 * c2 * c3 - 6 * c2 * c5 + 2 * c3 * c4 - 6 * c3 * c6 + 2 * c4 * c5 + 2 * c5 * c6,
   4 * c0 * c2 - 16 * c0 * c4 + 36 * c0 * c6 + 4 * c1 * c3 - 16 * c1 * c5 +
      4 * c2 * c4 - 16 * c2 * c6 + 4 * c3 * c5 + 4 * c4 * c6,
   8 * c0 * c3 - 40 * c0 * c5 + 8 * c1 * c4 - 40 * c1 * c6 + 8 * c2 * c5 + 8 * c3 * c6,
   16 * c0 * c4 - 96 * c0 * c6 + 16 * c1 * c5 + 16 * c2 * c6,
   32 * c0 * c5 + 32 * c1 * c6,
   64 * c0 * c6)

private def bernstein4Pos (p : Poly7) (a b q : ℤ) : Bool :=
  let p0 := p.1
  let p1 := p.2.1
  let p2 := p.2.2.1
  let p3 := p.2.2.2.1
  let p4 := p.2.2.2.2.1
  let p5 := p.2.2.2.2.2.1
  let p6 := p.2.2.2.2.2.2
  let b0 := p0 * q ^ 4 + p1 * q ^ 3 * a + p2 * q ^ 2 * a ^ 2 + p3 * q * a ^ 3 + p4 * a ^ 4
  let b1 := p0 * q ^ 4 * 4 + p1 * q ^ 3 * (b + 3 * a) + p2 * q ^ 2 * (2 * a * b + 2 * a ^ 2) +
    p3 * q * (3 * a ^ 2 * b + a ^ 3) + p4 * (4 * a ^ 3 * b)
  let b2 := p0 * q ^ 4 * 6 + p1 * q ^ 3 * (3 * b + 3 * a) +
    p2 * q ^ 2 * (b ^ 2 + 4 * a * b + a ^ 2) +
    p3 * q * (3 * a * b ^ 2 + 3 * a ^ 2 * b) + p4 * (6 * a ^ 2 * b ^ 2)
  let b3 := p0 * q ^ 4 * 4 + p1 * q ^ 3 * (3 * b + a) + p2 * q ^ 2 * (2 * b ^ 2 + 2 * a * b) +
    p3 * q * (b ^ 3 + 3 * a * b ^ 2) + p4 * (4 * a * b ^ 3)
  let b4 := p0 * q ^ 4 + p1 * q ^ 3 * b + p2 * q ^ 2 * b ^ 2 + p3 * q * b ^ 3 + p4 * b ^ 4
  decide (p5 = 0 ∧ p6 = 0 ∧ 0 < b0 ∧ 0 < b1 ∧ 0 < b2 ∧ 0 < b3 ∧ 0 < b4)

private def bernstein6Pos (p : Poly7) (a b q : ℤ) : Bool :=
  let p0 := p.1
  let p1 := p.2.1
  let p2 := p.2.2.1
  let p3 := p.2.2.2.1
  let p4 := p.2.2.2.2.1
  let p5 := p.2.2.2.2.2.1
  let p6 := p.2.2.2.2.2.2
  let b0 := p0 * q ^ 6 + p1 * q ^ 5 * a + p2 * q ^ 4 * a ^ 2 + p3 * q ^ 3 * a ^ 3 +
    p4 * q ^ 2 * a ^ 4 + p5 * q * a ^ 5 + p6 * a ^ 6
  let b1 := p0 * q ^ 6 * 6 + p1 * q ^ 5 * (b + 5 * a) + p2 * q ^ 4 * (2 * a * b + 4 * a ^ 2) +
    p3 * q ^ 3 * (3 * a ^ 2 * b + 3 * a ^ 3) + p4 * q ^ 2 * (4 * a ^ 3 * b + 2 * a ^ 4) +
    p5 * q * (5 * a ^ 4 * b + a ^ 5) + p6 * (6 * a ^ 5 * b)
  let b2 := p0 * q ^ 6 * 15 + p1 * q ^ 5 * (5 * b + 10 * a) +
    p2 * q ^ 4 * (b ^ 2 + 8 * a * b + 6 * a ^ 2) +
    p3 * q ^ 3 * (3 * a * b ^ 2 + 9 * a ^ 2 * b + 3 * a ^ 3) +
    p4 * q ^ 2 * (6 * a ^ 2 * b ^ 2 + 8 * a ^ 3 * b + a ^ 4) +
    p5 * q * (10 * a ^ 3 * b ^ 2 + 5 * a ^ 4 * b) + p6 * (15 * a ^ 4 * b ^ 2)
  let b3 := p0 * q ^ 6 * 20 + p1 * q ^ 5 * (10 * b + 10 * a) +
    p2 * q ^ 4 * (4 * b ^ 2 + 12 * a * b + 4 * a ^ 2) +
    p3 * q ^ 3 * (b ^ 3 + 9 * a * b ^ 2 + 9 * a ^ 2 * b + a ^ 3) +
    p4 * q ^ 2 * (4 * a * b ^ 3 + 12 * a ^ 2 * b ^ 2 + 4 * a ^ 3 * b) +
    p5 * q * (10 * a ^ 2 * b ^ 3 + 10 * a ^ 3 * b ^ 2) + p6 * (20 * a ^ 3 * b ^ 3)
  let b4 := p0 * q ^ 6 * 15 + p1 * q ^ 5 * (10 * b + 5 * a) +
    p2 * q ^ 4 * (6 * b ^ 2 + 8 * a * b + a ^ 2) +
    p3 * q ^ 3 * (3 * b ^ 3 + 9 * a * b ^ 2 + 3 * a ^ 2 * b) +
    p4 * q ^ 2 * (b ^ 4 + 8 * a * b ^ 3 + 6 * a ^ 2 * b ^ 2) +
    p5 * q * (5 * a * b ^ 4 + 10 * a ^ 2 * b ^ 3) + p6 * (15 * a ^ 2 * b ^ 4)
  let b5 := p0 * q ^ 6 * 6 + p1 * q ^ 5 * (5 * b + a) + p2 * q ^ 4 * (4 * b ^ 2 + 2 * a * b) +
    p3 * q ^ 3 * (3 * b ^ 3 + 3 * a * b ^ 2) + p4 * q ^ 2 * (2 * b ^ 4 + 4 * a * b ^ 3) +
    p5 * q * (b ^ 5 + 5 * a * b ^ 4) + p6 * (6 * a * b ^ 5)
  let b6 := p0 * q ^ 6 + p1 * q ^ 5 * b + p2 * q ^ 4 * b ^ 2 + p3 * q ^ 3 * b ^ 3 +
    p4 * q ^ 2 * b ^ 4 + p5 * q * b ^ 5 + p6 * b ^ 6
  decide (0 < b0 ∧ 0 < b1 ∧ 0 < b2 ∧ 0 < b3 ∧ 0 < b4 ∧ 0 < b5 ∧ 0 < b6)

private def polyEmpty3 : Poly7 := (1, 6, 15, 20, 15, 6, 1)
private def polyM1_3 : Poly7 := (1, 6, 14, 16, 9, 2, 0)
private def polyM2_3 : Poly7 := (1, 6, 13, 12, 4, 0, 0)
private def polyM3_3 : Poly7 := (1, 6, 12, 8, 0, 0, 0)
private def polyC6_3 : Poly7 := (1, 6, 9, 2, 0, 0, 0)

private def nonFullList18 : List Poly7 :=
  [(1, 6, 6, 2, 0, 0, 0), (1, 6, 7, 2, 0, 0, 0), (1, 6, 8, 2, 0, 0, 0),
   (1, 6, 8, 3, 0, 0, 0), (1, 6, 9, 3, 0, 0, 0), (1, 6, 9, 4, 0, 0, 0),
   (1, 6, 9, 5, 1, 0, 0), (1, 6, 10, 4, 0, 0, 0), (1, 6, 10, 5, 0, 0, 0),
   (1, 6, 10, 6, 1, 0, 0), (1, 6, 11, 6, 0, 0, 0), (1, 6, 11, 6, 1, 0, 0),
   (1, 6, 11, 7, 1, 0, 0), (1, 6, 11, 8, 2, 0, 0), (1, 6, 12, 9, 2, 0, 0),
   (1, 6, 12, 10, 3, 0, 0), (1, 6, 12, 11, 5, 1, 0), (1, 6, 13, 13, 6, 1, 0)]

private def nonLayeredList20 : List Poly7 :=
  polyM1_3 :: polyM2_3 :: nonFullList18

private def finset3ToMask (S : Finset (Fin 3)) : Fin 8 :=
  ⟨(if (0 : Fin 3) ∈ S then 1 else 0) +
   (if (1 : Fin 3) ∈ S then 2 else 0) +
   (if (2 : Fin 3) ∈ S then 4 else 0), by split_ifs <;> omega⟩

private def maskToFinset3 (m : Fin 8) : Finset (Fin 3) :=
  Finset.univ.filter fun j => bit3 m j = true

private def rowAt3 (r0 r1 r2 : Fin 8) (i : Fin 3) : Fin 8 :=
  if i = 0 then r0 else if i = 1 then r1 else r2

private def rowsToGraph3 (r0 r1 r2 : Fin 8) : Finset (Fin 3 × Fin 3) :=
  ((Finset.univ : Finset (Fin 3)) ×ˢ (Finset.univ : Finset (Fin 3))).filter fun p =>
    bit3 (rowAt3 r0 r1 r2 p.1) p.2 = true

private def graphToRows3 (D : Finset (Fin 3 × Fin 3)) : Fin 8 × Fin 8 × Fin 8 :=
  (finset3ToMask (Finset.univ.filter fun j => ((0 : Fin 3), j) ∈ D),
   finset3ToMask (Finset.univ.filter fun j => ((1 : Fin 3), j) ∈ D),
   finset3ToMask (Finset.univ.filter fun j => ((2 : Fin 3), j) ∈ D))

private def clearBit3 (m : Fin 8) (j : Fin 3) : Fin 8 :=
  if bit3 m j then ⟨m.val - 2 ^ j.val, lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩ else m

private def eraseRowEdge3 (r0 r1 r2 : Fin 8) (i j : Fin 3) : Fin 8 × Fin 8 × Fin 8 :=
  if i = 0 then (clearBit3 r0 j, r1, r2)
  else if i = 1 then (r0, clearBit3 r1 j, r2)
  else (r0, r1, clearBit3 r2 j)

private theorem bit3_finset3ToMask (S : Finset (Fin 3)) (j : Fin 3) :
    bit3 (finset3ToMask S) j = true ↔ j ∈ S := by
  fin_cases j <;>
    by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
      by_cases h2 : (2 : Fin 3) ∈ S <;> simp [bit3, finset3ToMask, h0, h1, h2]

private theorem maskToFinset3_finset3ToMask (S : Finset (Fin 3)) :
    maskToFinset3 (finset3ToMask S) = S := by
  ext j
  simp only [maskToFinset3, Finset.mem_filter, Finset.mem_univ, true_and, bit3_finset3ToMask]

private theorem finset3ToMask_maskToFinset3 : ∀ m : Fin 8,
    finset3ToMask (maskToFinset3 m) = m := by
  decide

private theorem card_maskToFinset3 : ∀ m : Fin 8,
    (maskToFinset3 m).card = pop3 m := by
  decide

private theorem card_compl_bit3 : ∀ m : Fin 8,
    (Finset.univ.filter fun y : Fin 3 => bit3 m y = false).card + pop3 m = 3 := by
  decide

private theorem bit3_or3 : ∀ a b : Fin 8, ∀ j : Fin 3,
    bit3 (or3 a b) j = (bit3 a j || bit3 b j) := by
  decide

private theorem bit3_clearBit3 : ∀ m : Fin 8, ∀ j k : Fin 3,
    bit3 (clearBit3 m j) k = (bit3 m k && decide (k ≠ j)) := by
  decide

private theorem rowsToGraph3_graphToRows3 (D : Finset (Fin 3 × Fin 3)) :
    rowsToGraph3 (graphToRows3 D).1 (graphToRows3 D).2.1 (graphToRows3 D).2.2 = D := by
  ext ⟨i, j⟩
  unfold rowsToGraph3 graphToRows3
  rw [Finset.mem_filter, Finset.mem_product]
  simp only [Finset.mem_univ, true_and]
  fin_cases i
  · change bit3 (rowAt3 _ _ _ 0) j = true ↔ ((0 : Fin 3), j) ∈ D
    simp only [rowAt3, ite_true, bit3_finset3ToMask, Finset.mem_filter, Finset.mem_univ, true_and]
  · change bit3 (rowAt3 _ _ _ 1) j = true ↔ ((1 : Fin 3), j) ∈ D
    simp only [rowAt3, show (1 : Fin 3) ≠ 0 by decide, ite_false, ite_true, bit3_finset3ToMask,
      Finset.mem_filter, Finset.mem_univ, true_and]
  · change bit3 (rowAt3 _ _ _ 2) j = true ↔ ((2 : Fin 3), j) ∈ D
    simp only [rowAt3, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ite_false,
      bit3_finset3ToMask, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem card_rowsToGraph3 (r0 r1 r2 : Fin 8) :
    (rowsToGraph3 r0 r1 r2).card = pop3 r0 + pop3 r1 + pop3 r2 := by
  have h1 : rowsToGraph3 r0 r1 r2 =
      ((maskToFinset3 r0).image fun j => ((0 : Fin 3), j)) ∪
      (((maskToFinset3 r1).image fun j => ((1 : Fin 3), j)) ∪
       ((maskToFinset3 r2).image fun j => ((2 : Fin 3), j))) := by
    ext ⟨i, j⟩
    simp only [rowsToGraph3, maskToFinset3, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and, Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
    fin_cases i <;> simp [rowAt3]
  have hd1 : Disjoint ((maskToFinset3 r0).image fun j => ((0 : Fin 3), j))
      (((maskToFinset3 r1).image fun j => ((1 : Fin 3), j)) ∪
       ((maskToFinset3 r2).image fun j => ((2 : Fin 3), j))) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp1
    rcases Finset.mem_union.mp hp2 with h | h <;>
      · obtain ⟨j', -, heq⟩ := Finset.mem_image.mp h
        have hfst := congrArg Prod.fst heq
        dsimp only at hfst
        exact absurd hfst (by decide)
  have hd2 : Disjoint ((maskToFinset3 r1).image fun j => ((1 : Fin 3), j))
      ((maskToFinset3 r2).image fun j => ((2 : Fin 3), j)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨j', -, heq⟩ := Finset.mem_image.mp hp2
    have hfst := congrArg Prod.fst heq
    dsimp only at hfst
    exact absurd hfst (by decide)
  rw [h1, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
    Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
    Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
    Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
    card_maskToFinset3, card_maskToFinset3, card_maskToFinset3, add_assoc]

private theorem rowsToGraph3_eraseRowEdge3 (r0 r1 r2 : Fin 8) (i j : Fin 3) :
    let e := eraseRowEdge3 r0 r1 r2 i j
    rowsToGraph3 e.1 e.2.1 e.2.2 = (rowsToGraph3 r0 r1 r2).erase (i, j) := by
  ext ⟨i', j'⟩
  simp only [rowsToGraph3, Finset.mem_erase, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
    true_and, ne_eq, Prod.mk.injEq]
  fin_cases i <;> fin_cases i' <;>
    simp [eraseRowEdge3, rowAt3, bit3_clearBit3, and_comm]

private theorem bipartiteIndepPoly_eq_sum_left {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (A : Finset α) (C : Finset γ) (D : Finset (α × γ)) (z : ℂ) :
    bipartiteIndepPoly A C D z =
      ∑ X ∈ A.powerset, z ^ X.card *
        (1 + z) ^ (C.filter fun y => ∀ x ∈ X, (x, y) ∉ D).card := by
  classical
  unfold bipartiteIndepPoly
  have h1 : (∑ p ∈ (A.powerset ×ˢ C.powerset).filter fun p => IsBipartiteIndepSet D p.1 p.2,
      z ^ (p.1.card + p.2.card)) =
      ∑ X ∈ A.powerset, ∑ Y ∈ C.powerset,
        if IsBipartiteIndepSet D X Y then z ^ (X.card + Y.card) else 0 := by
    rw [Finset.sum_filter, Finset.sum_product]
  rw [h1]
  refine Finset.sum_congr rfl fun X _ => ?_
  have h2 : (∑ Y ∈ C.powerset, if IsBipartiteIndepSet D X Y then z ^ (X.card + Y.card) else 0) =
      ∑ Y ∈ (C.filter fun y => ∀ x ∈ X, (x, y) ∉ D).powerset, z ^ X.card * z ^ Y.card := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun Y _ => pow_add z X.card Y.card
    ext Y
    simp only [Finset.mem_filter, Finset.mem_powerset]
    simp only [IsBipartiteIndepSet]
    constructor
    · rintro ⟨hYC, hind⟩ y hy
      exact Finset.mem_filter.mpr ⟨hYC hy, fun x hx => hind x hx y hy⟩
    · intro hsub
      refine ⟨fun y hy => (Finset.mem_filter.mp (hsub hy)).1,
        fun x hx y hy => (Finset.mem_filter.mp (hsub hy)).2 x hx⟩
  rw [h2, ← Finset.mul_sum, sum_powerset_pow_card]

private theorem pow_mul_one_add_pow_eq_termCoeff3 (a b : ℕ) (ha : a ≤ 3) (hb : b ≤ 3) (z : ℂ) :
    z ^ a * (1 + z) ^ b =
      ∑ k : Fin 7, (termCoeff3 a b k.val : ℂ) * z ^ k.val := by
  interval_cases a <;> interval_cases b <;>
    simp [Fin.sum_univ_succ, termCoeff3, choose3] <;> ring

private theorem bipartiteIndepPoly_rowsToGraph3_eq (r0 r1 r2 : Fin 8) (z : ℂ) :
    bipartiteIndepPoly (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3))
      (rowsToGraph3 r0 r1 r2) z = evalPolyC7 (indepCoeffs3 r0 r1 r2) z := by
  rw [bipartiteIndepPoly_eq_sum_left]
  have hbij : (∑ X ∈ (Finset.univ : Finset (Fin 3)).powerset,
        z ^ X.card * (1 + z) ^ ((Finset.univ : Finset (Fin 3)).filter
          fun y => ∀ x ∈ X, (x, y) ∉ rowsToGraph3 r0 r1 r2).card) =
      ∑ sA : Fin 8, z ^ pop3 sA * (1 + z) ^ (3 - pop3 (forb3 r0 r1 r2 sA)) := by
    symm
    refine Finset.sum_bij (fun sA _ => maskToFinset3 sA)
      (fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _))
      (fun s₁ _ s₂ _ h => by rw [← finset3ToMask_maskToFinset3 s₁, ← finset3ToMask_maskToFinset3 s₂, h])
      (fun X _ => ⟨finset3ToMask X, Finset.mem_univ _, maskToFinset3_finset3ToMask X⟩)
      fun sA _ => ?_
    rw [card_maskToFinset3]
    congr 2
    have hfil : ((Finset.univ : Finset (Fin 3)).filter
        fun y => ∀ x ∈ maskToFinset3 sA, (x, y) ∉ rowsToGraph3 r0 r1 r2) =
        Finset.univ.filter fun y => bit3 (forb3 r0 r1 r2 sA) y = false := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, maskToFinset3, rowsToGraph3,
        Finset.mem_product, forb3, bit3_or3, Bool.or_eq_false_iff]
      constructor
      · intro hall
        refine ⟨?_, ?_, ?_⟩
        · by_cases h0 : bit3 sA 0 = true
          · rw [ite_eq_left h0]
            have hnot := hall 0 h0
            simp only [rowAt3, ite_true] at hnot
            cases hb : bit3 r0 y
            · rfl
            · exact absurd hb hnot
          · rw [ite_eq_right h0]; fin_cases y <;> decide
        · by_cases h1 : bit3 sA 1 = true
          · rw [ite_eq_left h1]
            have hnot := hall 1 h1
            simp only [rowAt3, show (1 : Fin 3) ≠ 0 by decide, ite_false, ite_true] at hnot
            cases hb : bit3 r1 y
            · rfl
            · exact absurd hb hnot
          · rw [ite_eq_right h1]; fin_cases y <;> decide
        · by_cases h2 : bit3 sA 2 = true
          · rw [ite_eq_left h2]
            have hnot := hall 2 h2
            simp only [rowAt3, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
              ite_false] at hnot
            cases hb : bit3 r2 y
            · rfl
            · exact absurd hb hnot
          · rw [ite_eq_right h2]; fin_cases y <;> decide
      · rintro ⟨hf0, hf1, hf2⟩ x hx
        fin_cases x
        · change bit3 sA 0 = true at hx
          rw [ite_eq_left hx] at hf0
          change ¬ bit3 (rowAt3 r0 r1 r2 0) y = true
          simp only [rowAt3, ite_true, hf0, Bool.false_eq_true, not_false_eq_true]
        · change bit3 sA 1 = true at hx
          rw [ite_eq_left hx] at hf1
          change ¬ bit3 (rowAt3 r0 r1 r2 1) y = true
          simp only [rowAt3, show (1 : Fin 3) ≠ 0 by decide, ite_false, ite_true, hf1,
            Bool.false_eq_true, not_false_eq_true]
        · change bit3 sA 2 = true at hx
          rw [ite_eq_left hx] at hf2
          change ¬ bit3 (rowAt3 r0 r1 r2 2) y = true
          simp only [rowAt3, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
            ite_false, hf2, Bool.false_eq_true, not_false_eq_true]
    rw [hfil]
    have hc := card_compl_bit3 (forb3 r0 r1 r2 sA)
    omega
  have hconv : (∑ X ∈ (Finset.univ : Finset (Fin 3)).powerset,
        z ^ X.card * (1 + z) ^ ((Finset.univ : Finset (Fin 3)).filter
          fun y => ∀ x ∈ X, (x, y) ∉ rowsToGraph3 r0 r1 r2).card) =
      ∑ sA : Fin 8, z ^ pop3 sA * (1 + z) ^ (3 - pop3 (forb3 r0 r1 r2 sA)) := hbij
  refine Eq.trans ?_ (Eq.trans hconv ?_)
  · refine Finset.sum_congr rfl fun X _ => ?_
    congr 2
    refine congrArg Finset.card ?_
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · have hpop_le : ∀ m : Fin 8, pop3 m ≤ 3 := by decide
    have hexp : ∀ sA : Fin 8,
        z ^ pop3 sA * (1 + z) ^ (3 - pop3 (forb3 r0 r1 r2 sA)) =
        ∑ k : Fin 7, (termCoeff3 (pop3 sA) (3 - pop3 (forb3 r0 r1 r2 sA)) k.val : ℂ) * z ^ k.val :=
      fun sA => pow_mul_one_add_pow_eq_termCoeff3 _ _ (hpop_le sA) (Nat.sub_le 3 _) z
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hsum8 : ∀ f : Fin 8 → ℂ, (∑ sA : Fin 8, f sA) =
        f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := fun f => by
      simp only [Fin.sum_univ_eight]
    have hsum7 : ∀ g : Fin 7 → ℂ, (∑ k : Fin 7, g k) =
        g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 := fun g => by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      change g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + g 6))))) = _
      ring
    simp_rw [← Finset.sum_mul, hsum8]
    rw [hsum7]
    simp only [evalPolyC7, indepCoeffs3, indepCoeffAt3, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 7).val = 3 by decide, show (4 : Fin 7).val = 4 by decide,
      show (5 : Fin 7).val = 5 by decide, show (6 : Fin 7).val = 6 by decide,
      show pop3 0 = 0 by decide, show pop3 1 = 1 by decide, show pop3 2 = 1 by decide,
      show pop3 3 = 2 by decide, show pop3 4 = 1 by decide, show pop3 5 = 2 by decide,
      show pop3 6 = 2 by decide, show pop3 7 = 3 by decide]
    push_cast
    ring

private theorem fullBipartiteIndepPoly_rowsToGraph3_eq (r0 r1 r2 : Fin 8) (z : ℂ) :
    fullBipartiteIndepPoly (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3))
      (rowsToGraph3 r0 r1 r2) z = evalPolyC7 (fullOfPoly7 (indepCoeffs3 r0 r1 r2)) z := by
  rw [fullBipartiteIndepPoly_eq_sub, bipartiteIndepPoly_rowsToGraph3_eq,
    Finset.card_univ, Fintype.card_fin]
  unfold evalPolyC7 fullOfPoly7 subPoly7
  push_cast
  ring

private theorem norm_sq_evalPolyC7_eq (p : Poly7) (θ : ℝ) :
    ‖evalPolyC7 p (invPhaseOfAngle θ)‖ ^ 2 = evalPolyR7 (normSqCosCoeffs7 p) (Real.cos θ) := by
  let z := invPhaseOfAngle θ
  let w := phaseOfAngle θ
  have hconj_z : starRingEnd ℂ z = w := by
    dsimp only [z, w]
    rw [invPhaseOfAngle_eq_cos_sub_sin]
    unfold phaseOfAngle
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hzw : z * w = 1 := by
    dsimp only [z, w]; unfold invPhaseOfAngle phaseOfAngle
    rw [← Complex.exp_add]; simp
  have hadd : z + w = 2 * (Real.cos θ : ℂ) := by
    dsimp only [z, w]
    rw [invPhaseOfAngle_eq_cos_sub_sin]
    unfold phaseOfAngle
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have hC : ((‖evalPolyC7 p z‖ ^ 2 : ℝ) : ℂ) = evalPolyC7 p z * evalPolyC7 p w := by
    have hmul := Complex.mul_conj (evalPolyC7 p z)
    rw [Complex.normSq_eq_norm_sq] at hmul
    rw [← hmul]
    exact congrArg (evalPolyC7 p z * ·) (by
      unfold evalPolyC7
      simp only [map_add, map_mul, map_pow, map_intCast, hconj_z])
  have hC2 : ((evalPolyR7 (normSqCosCoeffs7 p) (Real.cos θ) : ℝ) : ℂ) =
      evalPolyC7 p z * evalPolyC7 p w := by
    have halg : ∀ (c0 c1 c2 c3 c4 c5 c6 c : ℂ), z + w = 2 * c →
        (c0 * c0 + c1 * c1 + c2 * c2 + c3 * c3 + c4 * c4 + c5 * c5 + c6 * c6 -
          2 * c0 * c2 + 2 * c0 * c4 - 2 * c0 * c6 - 2 * c1 * c3 + 2 * c1 * c5 -
          2 * c2 * c4 + 2 * c2 * c6 - 2 * c3 * c5 - 2 * c4 * c6) +
        (2 * c0 * c1 - 6 * c0 * c3 + 10 * c0 * c5 + 2 * c1 * c2 - 6 * c1 * c4 + 10 * c1 * c6 +
          2 * c2 * c3 - 6 * c2 * c5 + 2 * c3 * c4 - 6 * c3 * c6 + 2 * c4 * c5 + 2 * c5 * c6) * c +
        (4 * c0 * c2 - 16 * c0 * c4 + 36 * c0 * c6 + 4 * c1 * c3 - 16 * c1 * c5 +
          4 * c2 * c4 - 16 * c2 * c6 + 4 * c3 * c5 + 4 * c4 * c6) * c ^ 2 +
        (8 * c0 * c3 - 40 * c0 * c5 + 8 * c1 * c4 - 40 * c1 * c6 + 8 * c2 * c5 + 8 * c3 * c6) * c ^ 3 +
        (16 * c0 * c4 - 96 * c0 * c6 + 16 * c1 * c5 + 16 * c2 * c6) * c ^ 4 +
        (32 * c0 * c5 + 32 * c1 * c6) * c ^ 5 +
        (64 * c0 * c6) * c ^ 6 =
        (c0 + c1 * z + c2 * z ^ 2 + c3 * z ^ 3 + c4 * z ^ 4 + c5 * z ^ 5 + c6 * z ^ 6) *
        (c0 + c1 * w + c2 * w ^ 2 + c3 * w ^ 3 + c4 * w ^ 4 + c5 * w ^ 5 + c6 * w ^ 6) := by
      intro c0 c1 c2 c3 c4 c5 c6 c h1
      have h2 : z ^ 2 + w ^ 2 = 2 * (2 * c ^ 2 - 1) := by
        linear_combination (z + w + 2 * c) * h1 - 2 * hzw
      have h3 : z ^ 3 + w ^ 3 = 2 * (4 * c ^ 3 - 3 * c) := by
        linear_combination (z ^ 2 + w ^ 2) * h1 + 2 * c * h2 - (z + w) * hzw - h1
      have h4 : z ^ 4 + w ^ 4 = 2 * (8 * c ^ 4 - 8 * c ^ 2 + 1) := by
        linear_combination (z ^ 3 + w ^ 3) * h1 + 2 * c * h3 - (z ^ 2 + w ^ 2) * hzw - h2
      have h5 : z ^ 5 + w ^ 5 = 2 * (16 * c ^ 5 - 20 * c ^ 3 + 5 * c) := by
        linear_combination (z ^ 4 + w ^ 4) * h1 + 2 * c * h4 - (z ^ 3 + w ^ 3) * hzw - h3
      have h6 : z ^ 6 + w ^ 6 = 2 * (32 * c ^ 6 - 48 * c ^ 4 + 18 * c ^ 2 - 1) := by
        linear_combination (z ^ 5 + w ^ 5) * h1 + 2 * c * h5 - (z ^ 4 + w ^ 4) * hzw - h4
      have hexp :
          (c0 + c1 * z + c2 * z ^ 2 + c3 * z ^ 3 + c4 * z ^ 4 + c5 * z ^ 5 + c6 * z ^ 6) *
          (c0 + c1 * w + c2 * w ^ 2 + c3 * w ^ 3 + c4 * w ^ 4 + c5 * w ^ 5 + c6 * w ^ 6) =
          c0 * c0 + c1 * c1 * (z * w) + c2 * c2 * (z * w) ^ 2 + c3 * c3 * (z * w) ^ 3 +
            c4 * c4 * (z * w) ^ 4 + c5 * c5 * (z * w) ^ 5 + c6 * c6 * (z * w) ^ 6 +
          (c0 * c1 + c1 * c2 * (z * w) + c2 * c3 * (z * w) ^ 2 + c3 * c4 * (z * w) ^ 3 +
            c4 * c5 * (z * w) ^ 4 + c5 * c6 * (z * w) ^ 5) * (z + w) +
          (c0 * c2 + c1 * c3 * (z * w) + c2 * c4 * (z * w) ^ 2 + c3 * c5 * (z * w) ^ 3 +
            c4 * c6 * (z * w) ^ 4) * (z ^ 2 + w ^ 2) +
          (c0 * c3 + c1 * c4 * (z * w) + c2 * c5 * (z * w) ^ 2 + c3 * c6 * (z * w) ^ 3) *
            (z ^ 3 + w ^ 3) +
          (c0 * c4 + c1 * c5 * (z * w) + c2 * c6 * (z * w) ^ 2) * (z ^ 4 + w ^ 4) +
          (c0 * c5 + c1 * c6 * (z * w)) * (z ^ 5 + w ^ 5) +
          (c0 * c6) * (z ^ 6 + w ^ 6) := by ring
      rw [hexp, hzw, h1, h2, h3, h4, h5, h6]
      ring
    unfold evalPolyR7 normSqCosCoeffs7 evalPolyC7
    push_cast
    exact halg _ _ _ _ _ _ _ _ (by simpa [Complex.ofReal_cos] using hadd)
  exact Complex.ofReal_injective (hC.trans hC2.symm)

private theorem evalPolyR7_pos_of_bernstein4 {p : Poly7} {a b q : ℤ} {x : ℝ}
    (hab : a < b) (hq : 0 < q) (hlo : (a : ℝ) ≤ (q : ℝ) * x) (hhi : (q : ℝ) * x ≤ (b : ℝ))
    (hcert : bernstein4Pos p a b q = true) :
    0 < evalPolyR7 p x := by
  unfold bernstein4Pos at hcert
  rw [decide_eq_true_eq] at hcert
  obtain ⟨hp5, hp6, hb0, hb1, hb2, hb3, hb4⟩ := hcert
  let u : ℝ := (b : ℝ) - (q : ℝ) * x
  let v : ℝ := (q : ℝ) * x - (a : ℝ)
  have hu0 : 0 ≤ u := by dsimp only [u]; linarith
  have hv0 : 0 ≤ v := by dsimp only [v]; linarith
  have hL : (0 : ℝ) < (b : ℝ) - (a : ℝ) := by
    have : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
    linarith
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hdenom : (0 : ℝ) < ((q : ℝ) * ((b : ℝ) - (a : ℝ))) ^ 4 := pow_pos (mul_pos hqR hL) 4
  have huv : u + v = (b : ℝ) - (a : ℝ) := by dsimp only [u, v]; ring
  have hqx : (q : ℝ) * ((b : ℝ) - (a : ℝ)) * x = (a : ℝ) * u + (b : ℝ) * v := by
    dsimp only [u, v]; ring
  have hx : x = ((a : ℝ) * u + (b : ℝ) * v) / ((q : ℝ) * ((b : ℝ) - (a : ℝ))) := by
    field_simp [ne_of_gt hqR, ne_of_gt hL]
    linarith [hqx]
  let c0 : ℤ := p.1 * q ^ 4 + p.2.1 * q ^ 3 * a + p.2.2.1 * q ^ 2 * a ^ 2 +
    p.2.2.2.1 * q * a ^ 3 + p.2.2.2.2.1 * a ^ 4
  let c1 : ℤ := p.1 * q ^ 4 * 4 + p.2.1 * q ^ 3 * (b + 3 * a) +
    p.2.2.1 * q ^ 2 * (2 * a * b + 2 * a ^ 2) +
    p.2.2.2.1 * q * (3 * a ^ 2 * b + a ^ 3) + p.2.2.2.2.1 * (4 * a ^ 3 * b)
  let c2 : ℤ := p.1 * q ^ 4 * 6 + p.2.1 * q ^ 3 * (3 * b + 3 * a) +
    p.2.2.1 * q ^ 2 * (b ^ 2 + 4 * a * b + a ^ 2) +
    p.2.2.2.1 * q * (3 * a * b ^ 2 + 3 * a ^ 2 * b) + p.2.2.2.2.1 * (6 * a ^ 2 * b ^ 2)
  let c3 : ℤ := p.1 * q ^ 4 * 4 + p.2.1 * q ^ 3 * (3 * b + a) +
    p.2.2.1 * q ^ 2 * (2 * b ^ 2 + 2 * a * b) +
    p.2.2.2.1 * q * (b ^ 3 + 3 * a * b ^ 2) + p.2.2.2.2.1 * (4 * a * b ^ 3)
  let c4 : ℤ := p.1 * q ^ 4 + p.2.1 * q ^ 3 * b + p.2.2.1 * q ^ 2 * b ^ 2 +
    p.2.2.2.1 * q * b ^ 3 + p.2.2.2.2.1 * b ^ 4
  have hid : ((q : ℝ) * ((b : ℝ) - (a : ℝ))) ^ 4 * evalPolyR7 p x =
      (c0 : ℝ) * u ^ 4 + (c1 : ℝ) * u ^ 3 * v + (c2 : ℝ) * u ^ 2 * v ^ 2 +
      (c3 : ℝ) * u * v ^ 3 + (c4 : ℝ) * v ^ 4 := by
    unfold evalPolyR7
    dsimp only [c0, c1, c2, c3, c4]
    rw [hp5, hp6, hx]
    have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqR
    have hLne : (b : ℝ) - (a : ℝ) ≠ 0 := ne_of_gt hL
    have hbsub : (b : ℝ) - (a : ℝ) = u + v := huv.symm
    push_cast
    field_simp [hqne, hLne]
    rw [hbsub]
    ring
  have hpos_rhs : 0 < ((q : ℝ) * ((b : ℝ) - (a : ℝ))) ^ 4 * evalPolyR7 p x := by
    rw [hid]
    have hc0 : (0 : ℝ) < (c0 : ℝ) := by exact_mod_cast hb0
    have hc1 : (0 : ℝ) < (c1 : ℝ) := by exact_mod_cast hb1
    have hc2 : (0 : ℝ) < (c2 : ℝ) := by exact_mod_cast hb2
    have hc3 : (0 : ℝ) < (c3 : ℝ) := by exact_mod_cast hb3
    have hc4 : (0 : ℝ) < (c4 : ℝ) := by exact_mod_cast hb4
    have h1 : 0 ≤ (c1 : ℝ) * u ^ 3 * v := by positivity
    have h2 : 0 ≤ (c2 : ℝ) * u ^ 2 * v ^ 2 := by positivity
    have h3 : 0 ≤ (c3 : ℝ) * u * v ^ 3 := by positivity
    by_cases hupos : 0 < u
    · have h0 : 0 < (c0 : ℝ) * u ^ 4 := by positivity
      have h4 : 0 ≤ (c4 : ℝ) * v ^ 4 := by positivity
      linarith
    · have hvpos : 0 < v := by linarith
      have h0 : 0 ≤ (c0 : ℝ) * u ^ 4 := by positivity
      have h4 : 0 < (c4 : ℝ) * v ^ 4 := by positivity
      linarith
  exact pos_of_mul_pos_right hpos_rhs (le_of_lt hdenom)

private theorem evalPolyR7_pos_of_bernstein6 {p : Poly7} {a b q : ℤ} {x : ℝ}
    (hab : a < b) (hq : 0 < q) (hlo : (a : ℝ) ≤ (q : ℝ) * x) (hhi : (q : ℝ) * x ≤ (b : ℝ))
    (hcert : bernstein6Pos p a b q = true) :
    0 < evalPolyR7 p x := by
  unfold bernstein6Pos at hcert
  rw [decide_eq_true_eq] at hcert
  obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6⟩ := hcert
  let u : ℝ := (b : ℝ) - (q : ℝ) * x
  let v : ℝ := (q : ℝ) * x - (a : ℝ)
  have hu0 : 0 ≤ u := by dsimp only [u]; linarith
  have hv0 : 0 ≤ v := by dsimp only [v]; linarith
  have hL : (0 : ℝ) < (b : ℝ) - (a : ℝ) := by
    have : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
    linarith
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hdenom : (0 : ℝ) < ((q : ℝ) * ((b : ℝ) - (a : ℝ))) ^ 6 := pow_pos (mul_pos hqR hL) 6
  have huv : u + v = (b : ℝ) - (a : ℝ) := by dsimp only [u, v]; ring
  have hqx : (q : ℝ) * ((b : ℝ) - (a : ℝ)) * x = (a : ℝ) * u + (b : ℝ) * v := by
    dsimp only [u, v]; ring
  have hx : x = ((a : ℝ) * u + (b : ℝ) * v) / ((q : ℝ) * ((b : ℝ) - (a : ℝ))) := by
    field_simp [ne_of_gt hqR, ne_of_gt hL]
    linarith [hqx]
  let c0 : ℤ := p.1 * q ^ 6 + p.2.1 * q ^ 5 * a + p.2.2.1 * q ^ 4 * a ^ 2 +
    p.2.2.2.1 * q ^ 3 * a ^ 3 + p.2.2.2.2.1 * q ^ 2 * a ^ 4 + p.2.2.2.2.2.1 * q * a ^ 5 +
    p.2.2.2.2.2.2 * a ^ 6
  let c1 : ℤ := p.1 * q ^ 6 * 6 + p.2.1 * q ^ 5 * (b + 5 * a) +
    p.2.2.1 * q ^ 4 * (2 * a * b + 4 * a ^ 2) +
    p.2.2.2.1 * q ^ 3 * (3 * a ^ 2 * b + 3 * a ^ 3) +
    p.2.2.2.2.1 * q ^ 2 * (4 * a ^ 3 * b + 2 * a ^ 4) +
    p.2.2.2.2.2.1 * q * (5 * a ^ 4 * b + a ^ 5) + p.2.2.2.2.2.2 * (6 * a ^ 5 * b)
  let c2 : ℤ := p.1 * q ^ 6 * 15 + p.2.1 * q ^ 5 * (5 * b + 10 * a) +
    p.2.2.1 * q ^ 4 * (b ^ 2 + 8 * a * b + 6 * a ^ 2) +
    p.2.2.2.1 * q ^ 3 * (3 * a * b ^ 2 + 9 * a ^ 2 * b + 3 * a ^ 3) +
    p.2.2.2.2.1 * q ^ 2 * (6 * a ^ 2 * b ^ 2 + 8 * a ^ 3 * b + a ^ 4) +
    p.2.2.2.2.2.1 * q * (10 * a ^ 3 * b ^ 2 + 5 * a ^ 4 * b) +
    p.2.2.2.2.2.2 * (15 * a ^ 4 * b ^ 2)
  let c3 : ℤ := p.1 * q ^ 6 * 20 + p.2.1 * q ^ 5 * (10 * b + 10 * a) +
    p.2.2.1 * q ^ 4 * (4 * b ^ 2 + 12 * a * b + 4 * a ^ 2) +
    p.2.2.2.1 * q ^ 3 * (b ^ 3 + 9 * a * b ^ 2 + 9 * a ^ 2 * b + a ^ 3) +
    p.2.2.2.2.1 * q ^ 2 * (4 * a * b ^ 3 + 12 * a ^ 2 * b ^ 2 + 4 * a ^ 3 * b) +
    p.2.2.2.2.2.1 * q * (10 * a ^ 2 * b ^ 3 + 10 * a ^ 3 * b ^ 2) +
    p.2.2.2.2.2.2 * (20 * a ^ 3 * b ^ 3)
  let c4 : ℤ := p.1 * q ^ 6 * 15 + p.2.1 * q ^ 5 * (10 * b + 5 * a) +
    p.2.2.1 * q ^ 4 * (6 * b ^ 2 + 8 * a * b + a ^ 2) +
    p.2.2.2.1 * q ^ 3 * (3 * b ^ 3 + 9 * a * b ^ 2 + 3 * a ^ 2 * b) +
    p.2.2.2.2.1 * q ^ 2 * (b ^ 4 + 8 * a * b ^ 3 + 6 * a ^ 2 * b ^ 2) +
    p.2.2.2.2.2.1 * q * (5 * a * b ^ 4 + 10 * a ^ 2 * b ^ 3) +
    p.2.2.2.2.2.2 * (15 * a ^ 2 * b ^ 4)
  let c5 : ℤ := p.1 * q ^ 6 * 6 + p.2.1 * q ^ 5 * (5 * b + a) +
    p.2.2.1 * q ^ 4 * (4 * b ^ 2 + 2 * a * b) +
    p.2.2.2.1 * q ^ 3 * (3 * b ^ 3 + 3 * a * b ^ 2) +
    p.2.2.2.2.1 * q ^ 2 * (2 * b ^ 4 + 4 * a * b ^ 3) +
    p.2.2.2.2.2.1 * q * (b ^ 5 + 5 * a * b ^ 4) + p.2.2.2.2.2.2 * (6 * a * b ^ 5)
  let c6 : ℤ := p.1 * q ^ 6 + p.2.1 * q ^ 5 * b + p.2.2.1 * q ^ 4 * b ^ 2 +
    p.2.2.2.1 * q ^ 3 * b ^ 3 + p.2.2.2.2.1 * q ^ 2 * b ^ 4 + p.2.2.2.2.2.1 * q * b ^ 5 +
    p.2.2.2.2.2.2 * b ^ 6
  have hid : ((q : ℝ) * ((b : ℝ) - (a : ℝ))) ^ 6 * evalPolyR7 p x =
      (c0 : ℝ) * u ^ 6 + (c1 : ℝ) * u ^ 5 * v + (c2 : ℝ) * u ^ 4 * v ^ 2 +
      (c3 : ℝ) * u ^ 3 * v ^ 3 + (c4 : ℝ) * u ^ 2 * v ^ 4 + (c5 : ℝ) * u * v ^ 5 +
      (c6 : ℝ) * v ^ 6 := by
    unfold evalPolyR7
    dsimp only [c0, c1, c2, c3, c4, c5, c6]
    rw [hx]
    have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqR
    have hLne : (b : ℝ) - (a : ℝ) ≠ 0 := ne_of_gt hL
    have hbsub : (b : ℝ) - (a : ℝ) = u + v := huv.symm
    push_cast
    field_simp [hqne, hLne]
    rw [hbsub]
    ring
  have hpos_rhs : 0 < ((q : ℝ) * ((b : ℝ) - (a : ℝ))) ^ 6 * evalPolyR7 p x := by
    rw [hid]
    have hc0 : (0 : ℝ) < (c0 : ℝ) := by exact_mod_cast hb0
    have hc1 : (0 : ℝ) < (c1 : ℝ) := by exact_mod_cast hb1
    have hc2 : (0 : ℝ) < (c2 : ℝ) := by exact_mod_cast hb2
    have hc3 : (0 : ℝ) < (c3 : ℝ) := by exact_mod_cast hb3
    have hc4 : (0 : ℝ) < (c4 : ℝ) := by exact_mod_cast hb4
    have hc5 : (0 : ℝ) < (c5 : ℝ) := by exact_mod_cast hb5
    have hc6 : (0 : ℝ) < (c6 : ℝ) := by exact_mod_cast hb6
    have h1 : 0 ≤ (c1 : ℝ) * u ^ 5 * v := by positivity
    have h2 : 0 ≤ (c2 : ℝ) * u ^ 4 * v ^ 2 := by positivity
    have h3 : 0 ≤ (c3 : ℝ) * u ^ 3 * v ^ 3 := by positivity
    have h4 : 0 ≤ (c4 : ℝ) * u ^ 2 * v ^ 4 := by positivity
    have h5 : 0 ≤ (c5 : ℝ) * u * v ^ 5 := by positivity
    by_cases hupos : 0 < u
    · have h0 : 0 < (c0 : ℝ) * u ^ 6 := by positivity
      have h6 : 0 ≤ (c6 : ℝ) * v ^ 6 := by positivity
      linarith
    · have hvpos : 0 < v := by linarith
      have h0 : 0 ≤ (c0 : ℝ) * u ^ 6 := by positivity
      have h6 : 0 < (c6 : ℝ) * v ^ 6 := by positivity
      linarith
  exact pos_of_mul_pos_right hpos_rhs (le_of_lt hdenom)

private theorem evalPolyR7_sub (p q : Poly7) (x : ℝ) :
    evalPolyR7 (subPoly7 p q) x = evalPolyR7 p x - evalPolyR7 q x := by
  unfold evalPolyR7 subPoly7; push_cast; ring

private theorem indepCoeffs3_mem_all23_aux :
    (List.finRange 8).all (fun r0 => (List.finRange 8).all fun r1 => (List.finRange 8).all fun r2 =>
      (polyEmpty3 :: polyM1_3 :: polyM2_3 :: polyM3_3 :: polyC6_3 :: nonFullList18).contains
        (indepCoeffs3 r0 r1 r2)) = true := by
  decide

private theorem indepCoeffs3_mem_all23 (r0 r1 r2 : Fin 8) :
    indepCoeffs3 r0 r1 r2 ∈
      polyEmpty3 :: polyM1_3 :: polyM2_3 :: polyM3_3 :: polyC6_3 :: nonFullList18 := by
  have h1 := List.all_eq_true.mp indepCoeffs3_mem_all23_aux r0 (List.mem_finRange r0)
  have h2 := List.all_eq_true.mp h1 r1 (List.mem_finRange r1)
  have h3 := List.all_eq_true.mp h2 r2 (List.mem_finRange r2)
  exact List.contains_iff_mem.mp h3

private theorem bernstein6_layered_C6_cert : ∀ p ∈ nonLayeredList20,
    bernstein6Pos (subPoly7 (normSqCosCoeffs7 polyC6_3) (normSqCosCoeffs7 p)) (-2) (-1) 2 = true := by
  decide

private theorem bernstein6_layered_M3_cert : ∀ p ∈ nonLayeredList20,
    bernstein6Pos (subPoly7 (normSqCosCoeffs7 polyM3_3) (normSqCosCoeffs7 p)) (-6) (-1) 12 = true := by
  decide

private theorem bernstein4_full_C6_cert : ∀ p ∈ nonFullList18,
    bernstein4Pos (subPoly7 (normSqCosCoeffs7 (fullOfPoly7 polyC6_3))
      (normSqCosCoeffs7 (fullOfPoly7 p))) (-8) (-7) 8 = true := by
  decide

private theorem bernstein4_full_M3_cert : ∀ p ∈ nonFullList18,
    bernstein4Pos (subPoly7 (normSqCosCoeffs7 (fullOfPoly7 polyM3_3))
      (normSqCosCoeffs7 (fullOfPoly7 p))) (-21) (-8) 24 = true := by
  decide

private theorem bernstein4_full_M2_cert : ∀ p ∈ nonFullList18,
    bernstein4Pos (subPoly7 (normSqCosCoeffs7 (fullOfPoly7 polyM2_3))
      (normSqCosCoeffs7 (fullOfPoly7 p))) (-100) (-87) 300 = true := by
  decide

private theorem bernstein4_full_M1_cert : ∀ p ∈ nonFullList18,
    bernstein4Pos (subPoly7 (normSqCosCoeffs7 (fullOfPoly7 polyM1_3))
      (normSqCosCoeffs7 (fullOfPoly7 p))) (-29) (-17) 100 = true := by
  decide

private theorem bernstein4_full_empty_cert : ∀ p ∈ nonFullList18,
    bernstein4Pos (subPoly7 (normSqCosCoeffs7 (fullOfPoly7 polyEmpty3))
      (normSqCosCoeffs7 (fullOfPoly7 p))) (-17) 100 100 = true := by
  decide

private theorem eval_winners_layered (z : ℂ) :
    evalPolyC7 polyEmpty3 z = (1 + z) ^ 6 ∧
    evalPolyC7 polyM3_3 z = (1 + 2 * z) ^ 3 ∧
    evalPolyC7 polyC6_3 z = 1 + 6 * z + 9 * z ^ 2 + 2 * z ^ 3 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [evalPolyC7, polyEmpty3, polyM3_3, polyC6_3]; push_cast; ring)

private theorem eval_winners_full (z : ℂ) :
    evalPolyC7 (fullOfPoly7 polyEmpty3) z = ((1 + z) ^ 3 - 1) ^ 2 ∧
    evalPolyC7 (fullOfPoly7 polyM1_3) z = 8 * z ^ 2 + 14 * z ^ 3 + 9 * z ^ 4 + 2 * z ^ 5 ∧
    evalPolyC7 (fullOfPoly7 polyM2_3) z = 7 * z ^ 2 + 10 * z ^ 3 + 4 * z ^ 4 ∧
    evalPolyC7 (fullOfPoly7 polyM3_3) z = 6 * z ^ 2 + 6 * z ^ 3 ∧
    evalPolyC7 (fullOfPoly7 polyC6_3) z = 3 * z ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [evalPolyC7, fullOfPoly7, subPoly7, polyEmpty3, polyM1_3, polyM2_3, polyM3_3,
      polyC6_3]; push_cast; ring)

private theorem norm_c6_three_ge_two (θ : ℝ) :
    (2 : ℝ) ≤ ‖evalPolyC7 polyC6_3 (invPhaseOfAngle θ)‖ := by
  have hsq : ‖evalPolyC7 polyC6_3 (invPhaseOfAngle θ)‖ ^ 2 =
      80 + 144 * Real.cos θ + 84 * Real.cos θ ^ 2 + 16 * Real.cos θ ^ 3 := by
    rw [norm_sq_evalPolyC7_eq]
    unfold evalPolyR7 normSqCosCoeffs7 polyC6_3
    push_cast; ring
  have hge4 : (4 : ℝ) ≤ ‖evalPolyC7 polyC6_3 (invPhaseOfAngle θ)‖ ^ 2 := by
    rw [hsq]
    have hc : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
    have hfac : 80 + 144 * Real.cos θ + 84 * Real.cos θ ^ 2 + 16 * Real.cos θ ^ 3 - 4 =
        4 * (Real.cos θ + 1) * ((2 * Real.cos θ + 17 / 4) ^ 2 + 15 / 16) := by ring
    have hp : 0 ≤ (Real.cos θ + 1) * ((2 * Real.cos θ + 17 / 4) ^ 2 + 15 / 16) := by
      exact mul_nonneg (by linarith) (by positivity)
    linarith
  have hnn : 0 ≤ ‖evalPolyC7 polyC6_3 (invPhaseOfAngle θ)‖ := norm_nonneg _
  nlinarith

private theorem norm_full_c6_three_eq_three (θ : ℝ) :
    ‖evalPolyC7 (fullOfPoly7 polyC6_3) (invPhaseOfAngle θ)‖ = 3 := by
  rw [(eval_winners_full _).2.2.2.2, norm_mul, norm_pow, norm_invPhaseOfAngle]
  norm_num

private theorem norm_layered_nonwinner_lt (p : Poly7) (hp : p ∈ nonLayeredList20) (θ : ℝ) :
    (Real.cos θ ≤ -(1 / 2 : ℝ) →
      ‖evalPolyC7 p (invPhaseOfAngle θ)‖ < ‖evalPolyC7 polyC6_3 (invPhaseOfAngle θ)‖) ∧
    (-(1 / 2 : ℝ) ≤ Real.cos θ → Real.cos θ ≤ -(1 / 12 : ℝ) →
      ‖evalPolyC7 p (invPhaseOfAngle θ)‖ < ‖evalPolyC7 polyM3_3 (invPhaseOfAngle θ)‖) := by
  refine ⟨fun hhi => ?_, fun hlo hhi => ?_⟩
  · have hpos := evalPolyR7_pos_of_bernstein6 (a := -2) (b := -1) (q := 2) (x := Real.cos θ)
      (by decide) (by decide) (by push_cast; linarith [Real.neg_one_le_cos θ])
      (by push_cast; linarith) (bernstein6_layered_C6_cert p hp)
    rw [evalPolyR7_sub, ← norm_sq_evalPolyC7_eq, ← norm_sq_evalPolyC7_eq] at hpos
    have hnn1 : 0 ≤ ‖evalPolyC7 p (invPhaseOfAngle θ)‖ := norm_nonneg _
    have hnn2 : 0 ≤ ‖evalPolyC7 polyC6_3 (invPhaseOfAngle θ)‖ := norm_nonneg _
    nlinarith
  · have hpos := evalPolyR7_pos_of_bernstein6 (a := -6) (b := -1) (q := 12) (x := Real.cos θ)
      (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
      (bernstein6_layered_M3_cert p hp)
    rw [evalPolyR7_sub, ← norm_sq_evalPolyC7_eq, ← norm_sq_evalPolyC7_eq] at hpos
    have hnn1 : 0 ≤ ‖evalPolyC7 p (invPhaseOfAngle θ)‖ := norm_nonneg _
    have hnn2 : 0 ≤ ‖evalPolyC7 polyM3_3 (invPhaseOfAngle θ)‖ := norm_nonneg _
    nlinarith

private theorem norm_full_nonwinner_lt (p : Poly7) (hp : p ∈ nonFullList18) (θ : ℝ) :
    ‖evalPolyC7 (fullOfPoly7 p) (invPhaseOfAngle θ)‖ <
      max ‖evalPolyC7 (fullOfPoly7 polyEmpty3) (invPhaseOfAngle θ)‖
        (max ‖evalPolyC7 (fullOfPoly7 polyM1_3) (invPhaseOfAngle θ)‖
          (max ‖evalPolyC7 (fullOfPoly7 polyM2_3) (invPhaseOfAngle θ)‖
            (max ‖evalPolyC7 (fullOfPoly7 polyM3_3) (invPhaseOfAngle θ)‖
              ‖evalPolyC7 (fullOfPoly7 polyC6_3) (invPhaseOfAngle θ)‖))) := by
  have hc_lo : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hc_hi : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hlt_of : ∀ (w : Poly7) (a b q : ℤ), a < b → 0 < q →
      (a : ℝ) ≤ (q : ℝ) * Real.cos θ → (q : ℝ) * Real.cos θ ≤ (b : ℝ) →
      bernstein4Pos (subPoly7 (normSqCosCoeffs7 (fullOfPoly7 w))
        (normSqCosCoeffs7 (fullOfPoly7 p))) a b q = true →
      ‖evalPolyC7 (fullOfPoly7 p) (invPhaseOfAngle θ)‖ <
        ‖evalPolyC7 (fullOfPoly7 w) (invPhaseOfAngle θ)‖ := by
    intro w a b q hab hq hlo hhi hcert
    have hpos := evalPolyR7_pos_of_bernstein4 hab hq hlo hhi hcert
    rw [evalPolyR7_sub, ← norm_sq_evalPolyC7_eq, ← norm_sq_evalPolyC7_eq] at hpos
    have hnn1 : 0 ≤ ‖evalPolyC7 (fullOfPoly7 p) (invPhaseOfAngle θ)‖ := norm_nonneg _
    have hnn2 : 0 ≤ ‖evalPolyC7 (fullOfPoly7 w) (invPhaseOfAngle θ)‖ := norm_nonneg _
    nlinarith
  by_cases h1 : Real.cos θ ≤ -(7 / 8 : ℝ)
  · have hlt := hlt_of polyC6_3 (-8) (-7) 8 (by decide) (by decide)
      (by push_cast; linarith) (by push_cast; linarith) (bernstein4_full_C6_cert p hp)
    exact lt_of_lt_of_le hlt (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  · by_cases h2 : Real.cos θ ≤ -(1 / 3 : ℝ)
    · have hlt := hlt_of polyM3_3 (-21) (-8) 24 (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (bernstein4_full_M3_cert p hp)
      exact lt_of_lt_of_le hlt (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
    · by_cases h3 : Real.cos θ ≤ -(29 / 100 : ℝ)
      · have hlt := hlt_of polyM2_3 (-100) (-87) 300 (by decide) (by decide)
          (by push_cast; linarith) (by push_cast; linarith) (bernstein4_full_M2_cert p hp)
        exact lt_of_lt_of_le hlt (le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _)))
      · by_cases h4 : Real.cos θ ≤ -(17 / 100 : ℝ)
        · have hlt := hlt_of polyM1_3 (-29) (-17) 100 (by decide) (by decide)
            (by push_cast; linarith) (by push_cast; linarith) (bernstein4_full_M1_cert p hp)
          exact lt_of_lt_of_le hlt (le_trans (le_max_left _ _) (le_max_right _ _))
        · have hlt := hlt_of polyEmpty3 (-17) 100 100 (by decide) (by decide)
            (by push_cast; linarith) (by push_cast; linarith) (bernstein4_full_empty_cert p hp)
          exact lt_of_lt_of_le hlt (le_max_left _ _)

theorem stdBipartiteIndepMax_three_three_eq (θ : ℝ) :
    stdBipartiteIndepMax 3 3 θ =
      max (‖1 + invPhaseOfAngle θ‖ ^ 6)
        (max (‖1 + 2 * invPhaseOfAngle θ‖ ^ 3)
          ‖1 + 6 * invPhaseOfAngle θ + 9 * invPhaseOfAngle θ ^ 2 +
            2 * invPhaseOfAngle θ ^ 3‖) ∧
    (2 : ℝ) ≤ stdBipartiteIndepMax 3 3 θ := by
  let z := invPhaseOfAngle θ
  let M := max (‖1 + z‖ ^ 6) (max (‖1 + 2 * z‖ ^ 3) ‖1 + 6 * z + 9 * z ^ 2 + 2 * z ^ 3‖)
  have hev := eval_winners_layered z
  have hw0 : indepCoeffs3 0 0 0 = polyEmpty3 := by decide
  have hwM3 : indepCoeffs3 1 2 4 = polyM3_3 := by decide
  have hwC6 : indepCoeffs3 6 5 3 = polyC6_3 := by decide
  have heq : stdBipartiteIndepMax 3 3 θ = M := by
    unfold stdBipartiteIndepMax maxBipartiteIndepNorm
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun D _ => ?_
      by_cases hgt : (Real.sqrt 2 - 1) / 2 < Real.cos θ
      · have hle := (norm_bipartiteIndepPoly_le_of_cos_gt_aux hgt 6
          (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3)) D (by simp)).1
        exact hle.trans (le_max_left _ _)
      · by_cases hmid : -(1 / 12 : ℝ) ≤ Real.cos θ
        · have hle := (norm_bipartiteIndepPoly_le_matching_of_cos_mem 3 D hmid (le_of_not_gt hgt)).1
          exact hle.trans (le_trans (le_max_left _ _) (le_max_right _ _))
        · let r := graphToRows3 D
          have hDr : D = rowsToGraph3 r.1 r.2.1 r.2.2 := (rowsToGraph3_graphToRows3 D).symm
          rw [hDr, bipartiteIndepPoly_rowsToGraph3_eq]
          have hmem := indepCoeffs3_mem_all23 r.1 r.2.1 r.2.2
          simp only [List.mem_cons] at hmem
          rcases hmem with h | h | h | h | h | h
          · rw [h, hev.1, norm_pow]; exact le_max_left _ _
          · have hnl : indepCoeffs3 r.1 r.2.1 r.2.2 ∈ nonLayeredList20 := by
              rw [h]; exact List.mem_cons_self
            by_cases hhalf : Real.cos θ ≤ -(1 / 2 : ℝ)
            · have hlt := (norm_layered_nonwinner_lt _ hnl θ).1 hhalf
              rw [hev.2.2] at hlt
              exact (le_of_lt hlt).trans (le_trans (le_max_right _ _) (le_max_right _ _))
            · have hlt := (norm_layered_nonwinner_lt _ hnl θ).2 (le_of_not_ge hhalf) (le_of_not_ge hmid)
              rw [hev.2.1, norm_pow] at hlt
              exact (le_of_lt hlt).trans (le_trans (le_max_left _ _) (le_max_right _ _))
          · have hnl : indepCoeffs3 r.1 r.2.1 r.2.2 ∈ nonLayeredList20 := by
              rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self
            by_cases hhalf : Real.cos θ ≤ -(1 / 2 : ℝ)
            · have hlt := (norm_layered_nonwinner_lt _ hnl θ).1 hhalf
              rw [hev.2.2] at hlt
              exact (le_of_lt hlt).trans (le_trans (le_max_right _ _) (le_max_right _ _))
            · have hlt := (norm_layered_nonwinner_lt _ hnl θ).2 (le_of_not_ge hhalf) (le_of_not_ge hmid)
              rw [hev.2.1, norm_pow] at hlt
              exact (le_of_lt hlt).trans (le_trans (le_max_left _ _) (le_max_right _ _))
          · rw [h, hev.2.1, norm_pow]; exact le_trans (le_max_left _ _) (le_max_right _ _)
          · rw [h, hev.2.2]; exact le_trans (le_max_right _ _) (le_max_right _ _)
          · have hnl : indepCoeffs3 r.1 r.2.1 r.2.2 ∈ nonLayeredList20 :=
              List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
            by_cases hhalf : Real.cos θ ≤ -(1 / 2 : ℝ)
            · have hlt := (norm_layered_nonwinner_lt _ hnl θ).1 hhalf
              rw [hev.2.2] at hlt
              exact (le_of_lt hlt).trans (le_trans (le_max_right _ _) (le_max_right _ _))
            · have hlt := (norm_layered_nonwinner_lt _ hnl θ).2 (le_of_not_ge hhalf) (le_of_not_ge hmid)
              rw [hev.2.1, norm_pow] at hlt
              exact (le_of_lt hlt).trans (le_trans (le_max_left _ _) (le_max_right _ _))
    · refine max_le ?_ (max_le ?_ ?_)
      · have hle := Finset.le_sup' (f := fun D =>
          ‖bipartiteIndepPoly (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3)) D z‖)
          (Finset.mem_powerset.mpr (Finset.subset_univ (rowsToGraph3 0 0 0)))
        rwa [bipartiteIndepPoly_rowsToGraph3_eq, hw0, hev.1, norm_pow] at hle
      · have hle := Finset.le_sup' (f := fun D =>
          ‖bipartiteIndepPoly (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3)) D z‖)
          (Finset.mem_powerset.mpr (Finset.subset_univ (rowsToGraph3 1 2 4)))
        rwa [bipartiteIndepPoly_rowsToGraph3_eq, hwM3, hev.2.1, norm_pow] at hle
      · have hle := Finset.le_sup' (f := fun D =>
          ‖bipartiteIndepPoly (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3)) D z‖)
          (Finset.mem_powerset.mpr (Finset.subset_univ (rowsToGraph3 6 5 3)))
        rwa [bipartiteIndepPoly_rowsToGraph3_eq, hwC6, hev.2.2] at hle
  refine ⟨heq, ?_⟩
  rw [heq]
  have hc6 := norm_c6_three_ge_two θ
  rw [hev.2.2] at hc6
  exact hc6.trans (le_trans (le_max_right _ _) (le_max_right _ _))

theorem stdFullBipartiteIndepMax_three_three_eq (θ : ℝ) :
    stdFullBipartiteIndepMax 3 3 θ =
      max ‖((1 + invPhaseOfAngle θ) ^ 3 - 1) ^ 2‖
        (max ‖8 * invPhaseOfAngle θ ^ 2 + 14 * invPhaseOfAngle θ ^ 3 +
            9 * invPhaseOfAngle θ ^ 4 + 2 * invPhaseOfAngle θ ^ 5‖
          (max ‖7 * invPhaseOfAngle θ ^ 2 + 10 * invPhaseOfAngle θ ^ 3 +
              4 * invPhaseOfAngle θ ^ 4‖
            (max ‖6 * invPhaseOfAngle θ ^ 2 + 6 * invPhaseOfAngle θ ^ 3‖ 3))) ∧
    (3 : ℝ) ≤ stdFullBipartiteIndepMax 3 3 θ := by
  let z := invPhaseOfAngle θ
  let M := max ‖((1 + z) ^ 3 - 1) ^ 2‖
    (max ‖8 * z ^ 2 + 14 * z ^ 3 + 9 * z ^ 4 + 2 * z ^ 5‖
      (max ‖7 * z ^ 2 + 10 * z ^ 3 + 4 * z ^ 4‖
        (max ‖6 * z ^ 2 + 6 * z ^ 3‖ 3)))
  have hev := eval_winners_full z
  have hc6n : ‖evalPolyC7 (fullOfPoly7 polyC6_3) z‖ = 3 := norm_full_c6_three_eq_three θ
  have hw0 : indepCoeffs3 0 0 0 = polyEmpty3 := by decide
  have hwM1 : indepCoeffs3 1 0 0 = polyM1_3 := by decide
  have hwM2 : indepCoeffs3 2 1 0 = polyM2_3 := by decide
  have hwM3 : indepCoeffs3 1 2 4 = polyM3_3 := by decide
  have hwC6 : indepCoeffs3 6 5 3 = polyC6_3 := by decide
  have heq : stdFullBipartiteIndepMax 3 3 θ = M := by
    unfold stdFullBipartiteIndepMax maxFullBipartiteIndepNorm
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun D _ => ?_
      let r := graphToRows3 D
      have hDr : D = rowsToGraph3 r.1 r.2.1 r.2.2 := (rowsToGraph3_graphToRows3 D).symm
      rw [hDr, fullBipartiteIndepPoly_rowsToGraph3_eq]
      have hmem := indepCoeffs3_mem_all23 r.1 r.2.1 r.2.2
      simp only [List.mem_cons] at hmem
      rcases hmem with h | h | h | h | h | h
      · rw [h, hev.1]; exact le_max_left _ _
      · rw [h, hev.2.1]; exact le_trans (le_max_left _ _) (le_max_right _ _)
      · rw [h, hev.2.2.1]
        exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      · rw [h, hev.2.2.2.1]
        exact le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      · rw [h, hc6n]
        exact le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      · have hlt := norm_full_nonwinner_lt _ h θ
        rw [hev.1, hev.2.1, hev.2.2.1, hev.2.2.2.1, hc6n] at hlt
        exact le_of_lt hlt
    · refine max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ ?_)))
      · have hle := Finset.le_sup' (f := fun D =>
          ‖fullBipartiteIndepPoly (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3)) D z‖)
          (Finset.mem_powerset.mpr (Finset.subset_univ (rowsToGraph3 0 0 0)))
        rwa [fullBipartiteIndepPoly_rowsToGraph3_eq, hw0, hev.1] at hle
      · have hle := Finset.le_sup' (f := fun D =>
          ‖fullBipartiteIndepPoly (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3)) D z‖)
          (Finset.mem_powerset.mpr (Finset.subset_univ (rowsToGraph3 1 0 0)))
        rwa [fullBipartiteIndepPoly_rowsToGraph3_eq, hwM1, hev.2.1] at hle
      · have hle := Finset.le_sup' (f := fun D =>
          ‖fullBipartiteIndepPoly (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3)) D z‖)
          (Finset.mem_powerset.mpr (Finset.subset_univ (rowsToGraph3 2 1 0)))
        rwa [fullBipartiteIndepPoly_rowsToGraph3_eq, hwM2, hev.2.2.1] at hle
      · have hle := Finset.le_sup' (f := fun D =>
          ‖fullBipartiteIndepPoly (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3)) D z‖)
          (Finset.mem_powerset.mpr (Finset.subset_univ (rowsToGraph3 1 2 4)))
        rwa [fullBipartiteIndepPoly_rowsToGraph3_eq, hwM3, hev.2.2.2.1] at hle
      · have hle := Finset.le_sup' (f := fun D =>
          ‖fullBipartiteIndepPoly (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3)) D z‖)
          (Finset.mem_powerset.mpr (Finset.subset_univ (rowsToGraph3 6 5 3)))
        rwa [fullBipartiteIndepPoly_rowsToGraph3_eq, hwC6, hc6n] at hle
  refine ⟨heq, ?_⟩
  rw [heq]
  exact le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))

private def polyDiffAt3 (r0 r1 r2 : Fin 8) (i j : Fin 3) : Poly7 :=
  let e := eraseRowEdge3 r0 r1 r2 i j
  subPoly7 (indepCoeffs3 e.1 e.2.1 e.2.2) (indepCoeffs3 r0 r1 r2)

private def jM1_3 : Poly7 := (0, 0, 1, 4, 6, 4, 1)
private def jM2_3 : Poly7 := (0, 0, 1, 4, 5, 2, 0)
private def jM3_3 : Poly7 := (0, 0, 1, 4, 4, 0, 0)
private def jC6_3 : Poly7 := (0, 0, 1, 2, 0, 0, 0)

private def checkRowProps3 (r0 r1 r2 : Fin 8) : Bool :=
  let p := indepCoeffs3 r0 r1 r2
  let ec := pop3 r0 + pop3 r1 + pop3 r2
  let checkJ (jTarget : Poly7) : Bool :=
    (List.finRange 3).all fun i => (List.finRange 3).all fun j =>
      !(bit3 (rowAt3 r0 r1 r2 i) j) || decide (polyDiffAt3 r0 r1 r2 i j = jTarget)
  (!(decide (p = polyEmpty3)) || decide (ec = 0)) &&
  (!(decide (p = polyM1_3)) || (decide (ec = 1) && checkJ jM1_3)) &&
  (!(decide (p = polyM2_3)) || (decide (ec = 2) && checkJ jM2_3)) &&
  (!(decide (p = polyM3_3)) || (decide (ec = 3) && checkJ jM3_3)) &&
  (!(decide (p = polyC6_3)) || (decide (ec = 6) && checkJ jC6_3))

private theorem checkRowProps3_all :
    (List.finRange 8).all (fun r0 => (List.finRange 8).all fun r1 =>
      (List.finRange 8).all fun r2 => checkRowProps3 r0 r1 r2) = true := by
  decide

private theorem evalPolyC7_sub (p q : Poly7) (z : ℂ) :
    evalPolyC7 (subPoly7 p q) z = evalPolyC7 p z - evalPolyC7 q z := by
  unfold evalPolyC7 subPoly7; push_cast; ring

private theorem eval_J_winners (z : ℂ) :
    evalPolyC7 jM1_3 z = z ^ 2 * (1 + z) ^ 4 ∧
    evalPolyC7 jM2_3 z = z ^ 2 * (1 + z) ^ 2 * (1 + 2 * z) ∧
    evalPolyC7 jM3_3 z = z ^ 2 * (1 + 2 * z) ^ 2 ∧
    evalPolyC7 jC6_3 z = z ^ 2 * (1 + 2 * z) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [evalPolyC7, jM1_3, jM2_3, jM3_3, jC6_3]; push_cast; ring)

private theorem winner_class_card_and_J (D : Finset (Fin 3 × Fin 3)) (z : ℂ) :
    let r := graphToRows3 D
    let p := indepCoeffs3 r.1 r.2.1 r.2.2
    (p = polyEmpty3 → D.card = 0) ∧
    (p = polyM1_3 → D.card = 1 ∧ ∀ e ∈ D,
      bipartiteIndepPoly (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3))
        (D.erase e) z -
      bipartiteIndepPoly (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3)) D z =
        z ^ 2 * (1 + z) ^ 4) ∧
    (p = polyM2_3 → D.card = 2 ∧ ∀ e ∈ D,
      bipartiteIndepPoly (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3))
        (D.erase e) z -
      bipartiteIndepPoly (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3)) D z =
        z ^ 2 * (1 + z) ^ 2 * (1 + 2 * z)) ∧
    (p = polyM3_3 → D.card = 3 ∧ ∀ e ∈ D,
      bipartiteIndepPoly (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3))
        (D.erase e) z -
      bipartiteIndepPoly (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3)) D z =
        z ^ 2 * (1 + 2 * z) ^ 2) ∧
    (p = polyC6_3 → D.card = 6 ∧ ∀ e ∈ D,
      bipartiteIndepPoly (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3))
        (D.erase e) z -
      bipartiteIndepPoly (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3)) D z =
        z ^ 2 * (1 + 2 * z)) := by
  intro r p
  have hchk := List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp checkRowProps3_all r.1 (List.mem_finRange r.1))
      r.2.1 (List.mem_finRange r.2.1)) r.2.2 (List.mem_finRange r.2.2)
  unfold checkRowProps3 at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq] at hchk
  have hDr : D = rowsToGraph3 r.1 r.2.1 r.2.2 := (rowsToGraph3_graphToRows3 D).symm
  have hcardD : D.card = pop3 r.1 + pop3 r.2.1 + pop3 r.2.2 := by
    rw [hDr, card_rowsToGraph3]
  have hdiff_eq : ∀ e ∈ D,
      bipartiteIndepPoly (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3))
        (D.erase e) z -
      bipartiteIndepPoly (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3)) D z =
        evalPolyC7 (polyDiffAt3 r.1 r.2.1 r.2.2 e.1 e.2) z := by
    rintro ⟨i, j⟩ he
    have her := rowsToGraph3_eraseRowEdge3 r.1 r.2.1 r.2.2 i j
    dsimp only at her
    rw [hDr, ← her, bipartiteIndepPoly_rowsToGraph3_eq, bipartiteIndepPoly_rowsToGraph3_eq,
      ← evalPolyC7_sub]
    rfl
  have hbit_of_mem : ∀ e ∈ D, bit3 (rowAt3 r.1 r.2.1 r.2.2 e.1) e.2 = true := by
    rintro ⟨i, j⟩ he
    rw [hDr, rowsToGraph3, Finset.mem_filter] at he
    exact he.2
  have hJ_of : ∀ (jT : Poly7),
      ((List.finRange 3).all fun i => (List.finRange 3).all fun j =>
        !bit3 (rowAt3 r.1 r.2.1 r.2.2 i) j || decide (polyDiffAt3 r.1 r.2.1 r.2.2 i j = jT)) = true →
      ∀ e ∈ D,
        bipartiteIndepPoly (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3))
          (D.erase e) z -
        bipartiteIndepPoly (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3)) D z =
          evalPolyC7 jT z := by
    intro jT hall e he
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hall e.1 (List.mem_finRange e.1))
      e.2 (List.mem_finRange e.2)
    have hbt := hbit_of_mem e he
    rw [hbt] at h1
    simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at h1
    rw [hdiff_eq e he, h1]
  have hev := eval_J_winners z
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hp
    rcases hchk.1.1.1.1 with hne | hec
    · exact absurd hp hne
    · rw [hcardD]; exact hec
  · intro hp
    rcases hchk.1.1.1.2 with hne | ⟨hec, hj⟩
    · exact absurd hp hne
    · refine ⟨by rw [hcardD]; exact hec, fun e he => (hJ_of jM1_3 hj e he).trans hev.1⟩
  · intro hp
    rcases hchk.1.1.2 with hne | ⟨hec, hj⟩
    · exact absurd hp hne
    · refine ⟨by rw [hcardD]; exact hec, fun e he => (hJ_of jM2_3 hj e he).trans hev.2.1⟩
  · intro hp
    rcases hchk.1.2 with hne | ⟨hec, hj⟩
    · exact absurd hp hne
    · refine ⟨by rw [hcardD]; exact hec, fun e he => (hJ_of jM3_3 hj e he).trans hev.2.2.1⟩
  · intro hp
    rcases hchk.2 with hne | ⟨hec, hj⟩
    · exact absurd hp hne
    · refine ⟨by rw [hcardD]; exact hec, fun e he => (hJ_of jC6_3 hj e he).trans hev.2.2.2⟩

private theorem cos_cases_of_pow_eight_eq_one {θ : ℝ} (h8 : phaseOfAngle θ ^ 8 = 1) :
    Real.cos θ = 1 ∨ Real.cos θ = -1 ∨ Real.cos θ = 0 ∨
      Real.cos θ = Real.sqrt 2 / 2 ∨ Real.cos θ = -(Real.sqrt 2 / 2) := by
  let w := phaseOfAngle θ
  have hw4 : w ^ 4 = 1 ∨ w ^ 4 = -1 := by
    have hfac : (w ^ 4 - 1) * (w ^ 4 + 1) = 0 := by
      have : (w ^ 4 - 1) * (w ^ 4 + 1) = w ^ 8 - 1 := by ring
      rw [this, h8, sub_self]
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; exact sub_eq_zero.mp h1
    · right; linear_combination h2
  have hw_eq : w = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    dsimp only [w]; unfold phaseOfAngle
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hw4_re : (w ^ 4).re = 8 * Real.cos θ ^ 4 - 8 * Real.cos θ ^ 2 + 1 := by
    rw [hw_eq]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * hI2
    have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * hI2
    have hpow_alg : ∀ c s : ℂ, (c + s * Complex.I) ^ 4 =
        (c ^ 4 - 6 * c ^ 2 * s ^ 2 + s ^ 4) + (4 * c ^ 3 * s - 4 * c * s ^ 3) * Complex.I :=
      fun c s => by
        linear_combination 6 * c ^ 2 * s ^ 2 * hI2 + 4 * c * s ^ 3 * hI3 + s ^ 4 * hI4
    have hpow : ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) ^ 4 =
        (((Real.cos θ ^ 4 - 6 * Real.cos θ ^ 2 * Real.sin θ ^ 2 + Real.sin θ ^ 4 : ℝ) : ℂ)) +
        (((4 * Real.cos θ ^ 3 * Real.sin θ - 4 * Real.cos θ * Real.sin θ ^ 3 : ℝ) : ℂ)) *
          Complex.I := by
      rw [hpow_alg]
      simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_ofNat]
    rw [hpow, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rcases hw4 with h1 | h2
  · have hre : (w ^ 4).re = 1 := by rw [h1, Complex.one_re]
    rw [hw4_re] at hre
    have hfac : Real.cos θ * Real.cos θ * (Real.cos θ - 1) * (Real.cos θ + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1' | h2'
      · rcases mul_eq_zero.mp h1' with hc | hc
        · exact Or.inr (Or.inr (Or.inl hc))
        · exact Or.inr (Or.inr (Or.inl hc))
      · exact Or.inl (sub_eq_zero.mp h2')
    · exact Or.inr (Or.inl (by linarith))
  · have hre : (w ^ 4).re = -1 := by rw [h2, Complex.neg_re, Complex.one_re]
    rw [hw4_re] at hre
    have hsq : (2 * Real.cos θ ^ 2 - 1) ^ 2 = 0 := by linarith
    have hc2 : 2 * Real.cos θ ^ 2 = 1 := by nlinarith [sq_eq_zero_iff.mp hsq]
    have hfac : (Real.cos θ - Real.sqrt 2 / 2) * (Real.cos θ + Real.sqrt 2 / 2) = 0 := by
      have hrt : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith
    rcases mul_eq_zero.mp hfac with h1' | h2'
    · exact Or.inr (Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h1'))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))

private theorem bd4Delta_one_ne_zero_of_pow_eight_eq_one_of_cos_ne_one {θ : ℝ}
    (h8 : phaseOfAngle θ ^ 8 = 1) (hcos : Real.cos θ ≠ 1) :
    bd4Delta θ 1 ≠ 0 := by
  intro hd1
  apply hcos
  change Complex.exp (Complex.I * (θ : ℂ) * ((9 : ℤ) : ℂ)) - 1 = 0 at hd1
  have h9 : Complex.exp (Complex.I * (θ : ℂ) * ((9 : ℤ) : ℂ)) =
      phaseOfAngle θ ^ 8 * phaseOfAngle θ := by
    unfold phaseOfAngle
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [h9, h8, one_mul] at hd1
  have hph1 : phaseOfAngle θ = 1 := sub_eq_zero.mp hd1
  have hre := congrArg Complex.re hph1
  unfold phaseOfAngle at hre
  rw [mul_comm, Complex.exp_mul_I, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re] at hre
  linarith

private theorem bd4Delta_three_ne_zero_of_pow_eight_ne_one {θ : ℝ}
    (h8 : phaseOfAngle θ ^ 8 ≠ 1) :
    bd4Delta θ 3 ≠ 0 := by
  intro hd3
  apply h8
  change Complex.exp (Complex.I * (θ : ℂ) * ((8 : ℤ) : ℂ)) - 1 = 0 at hd3
  have hexp : Complex.exp (Complex.I * (θ : ℂ) * ((8 : ℤ) : ℂ)) = phaseOfAngle θ ^ 8 := by
    unfold phaseOfAngle
    rw [← Complex.exp_natCast_mul]
    congr 1; push_cast; ring
  rw [hexp] at hd3
  exact sub_eq_zero.mp hd3

private theorem eventually_ge_pow_of_tendsto_rpow_inv {f : ℕ → ℂ} {K M : ℝ}
    (hK : 0 < K) (hKM : K < M)
    (htend : Tendsto (fun b : ℕ => ‖f (b + 1)‖ ^ ((1 : ℝ) / ((b + 1 : ℕ) : ℝ))) atTop (𝓝 M)) :
    ∀ᶠ b : ℕ in atTop, K ^ b ≤ ‖f b‖ := by
  have hev := htend.eventually (lt_mem_nhds hKM)
  rw [Filter.eventually_atTop] at hev ⊢
  obtain ⟨N, hN⟩ := hev
  refine ⟨N + 1, fun b hb => ?_⟩
  have hb1 : 1 ≤ b := by omega
  have hstep := le_of_lt (hN (b - 1) (by omega))
  have hb_eq : b - 1 + 1 = b := Nat.sub_add_cancel hb1
  rw [hb_eq] at hstep
  have hpow := Real.rpow_le_rpow (le_of_lt hK) hstep (Nat.cast_nonneg b)
  rw [Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one] at hpow
  exact hpow

private theorem tendsto_atTop_of_eventually_ge_pow {f : ℕ → ℂ} {K : ℝ} (hK : 1 < K)
    (hev : ∀ᶠ b : ℕ in atTop, K ^ b ≤ ‖f b‖) :
    Tendsto (fun b : ℕ => ‖f b‖) atTop atTop :=
  tendsto_atTop_mono' atTop hev (tendsto_pow_atTop_atTop_of_one_lt hK)

private theorem exists_strict_max_lt {α : Type*} (s : Finset α) (g : α → ℝ) {M : ℝ}
    (hM : 0 < M) (hnn : ∀ x ∈ s, 0 ≤ g x) (hlt : ∀ x ∈ s, g x < M) :
    ∃ r : ℝ, 0 ≤ r ∧ r < M ∧ ∀ x ∈ s, g x ≤ r := by
  by_cases hne : s.Nonempty
  · exact ⟨s.sup' hne g,
      le_trans (hnn hne.choose hne.choose_spec) (Finset.le_sup' g hne.choose_spec),
      (Finset.sup'_lt_iff hne).mpr hlt,
      fun x hx => Finset.le_sup' g hx⟩
  · exact ⟨0, le_rfl, hM, fun x hx => absurd ⟨x, hx⟩ hne⟩

private def bd4CustomPolyExpansion3 (P : Finset (Fin 3 × Fin 3) → ℂ) (θ : ℝ) (b : ℕ) : ℂ :=
  ∑ D ∈ ((Finset.univ : Finset (Fin 3)) ×ˢ (Finset.univ : Finset (Fin 3))).powerset,
    ∑ r ∈ Finset.range (min b (3 * D.card) + 1),
      (b.choose r : ℂ) * bd4ExpansionCoeff Finset.univ Finset.univ D r θ * P D ^ (b - r)

private theorem dominant_winner_class_asymptotics_three_three
    (P : Finset (Fin 3 × Fin 3) → ℂ) (θ : ℝ)
    (W : Finset (Finset (Fin 3 × Fin 3)))
    (hWsub : W ⊆ ((Finset.univ : Finset (Fin 3)) ×ˢ (Finset.univ : Finset (Fin 3))).powerset)
    (hWne : W.Nonempty) (eW : ℕ) (hWcard : ∀ D ∈ W, D.card = eW)
    (lam : ℂ) (hWpoly : ∀ D ∈ W, P D = lam)
    {M : ℝ} (hM1 : 1 ≤ M) (hlam : ‖lam‖ = M)
    (Jval : ℂ) (hWJ : ∀ D ∈ W, ∀ e ∈ D,
      bipartiteIndepPoly (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3))
        (D.erase e) (invPhaseOfAngle θ) -
      bipartiteIndepPoly (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3))
        D (invPhaseOfAngle θ) = Jval)
    (hJne : 1 ≤ eW → Jval ≠ 0)
    (hrest : ∀ D ∈ ((Finset.univ : Finset (Fin 3)) ×ˢ (Finset.univ : Finset (Fin 3))).powerset,
      D ∉ W → ‖P D‖ < M ∨ (‖P D‖ ≤ M ∧ D.card < eW ∧ phaseOfAngle θ ^ 8 ≠ 1))
    (hres_d1 : phaseOfAngle θ ^ 8 = 1 → 1 ≤ eW → bd4Delta θ 1 ≠ 0) :
    Tendsto
      (fun b : ℕ => ‖bd4CustomPolyExpansion3 P θ (b + 1)‖ ^ ((1 : ℝ) / ((b + 1 : ℕ) : ℝ)))
      atTop (𝓝 M) ∧
    (1 ≤ eW → ∀ᶠ b : ℕ in atTop, M ^ b ≤ ‖bd4CustomPolyExpansion3 P θ b‖) ∧
    (1 < M → Tendsto (fun b : ℕ => ‖bd4CustomPolyExpansion3 P θ b‖) atTop atTop) := by
  classical
  let A : Finset (Fin 3) := Finset.univ
  let f : ℕ → ℂ := bd4CustomPolyExpansion3 P θ
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hWcard_ne : (W.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Finset.card_pos.mpr hWne))
  by_cases he0 : eW = 0
  · subst he0
    have hW_emp : ∀ D ∈ W, D = ∅ := fun D hD => Finset.card_eq_zero.mp (hWcard D hD)
    have hW_eq : W = {∅} := by
      ext D
      simp only [Finset.mem_singleton]
      constructor
      · exact hW_emp D
      · rintro rfl
        obtain ⟨D0, hD0⟩ := hWne
        rwa [hW_emp D0 hD0] at hD0
    let nonW := (A ×ˢ A).powerset.filter (· ∉ W)
    have hnonW_lt : ∀ D ∈ nonW, ‖P D‖ < M := by
      intro D hD
      obtain ⟨hDpow, hDnW⟩ := Finset.mem_filter.mp hD
      rcases hrest D hDpow hDnW with hlt | ⟨_, hlt0, _⟩
      · exact hlt
      · omega
    obtain ⟨r, _, hrM, hle_r⟩ := exists_strict_max_lt nonW (fun D => ‖P D‖) hMpos
      (fun _ _ => norm_nonneg _) hnonW_lt
    let r' : ℝ := max r (M / 2)
    have hr'pos : 0 < r' := lt_of_lt_of_le (half_pos hMpos) (le_max_right _ _)
    have hr'M : r' < M := max_lt hrM (half_lt_self hMpos)
    let C2 : ℝ := ∑ D ∈ nonW, ∑ j ∈ Finset.range (3 * D.card + 1),
      ‖bd4ExpansionCoeff A A D j θ‖ * (1 / r') ^ j
    have hres := tendsto_rpow_inv_of_dominant_term (C1 := 0) (C2 := C2) f hMpos hlam one_ne_zero
      0 (le_of_lt hr'pos) hr'M 27 (by
        filter_upwards [eventually_ge_atTop 27] with b hb
        refine ⟨Nat.zero_le b, ?_⟩
        rw [ite_eq_left rfl, zero_add]
        have hpart : (A ×ˢ A).powerset = W ∪ nonW := by
          ext D
          simp only [nonW, Finset.mem_union, Finset.mem_filter]
          by_cases h : D ∈ W
          · exact ⟨fun _ => Or.inl h, fun _ => hWsub h⟩
          · exact ⟨fun hD => Or.inr ⟨hD, h⟩, fun h1 => h1.elim (fun h' => absurd h' h) And.left⟩
        have hdisj : Disjoint W nonW := by
          rw [Finset.disjoint_left]; intro D h1 h2; exact (Finset.mem_filter.mp h2).2 h1
        have hW_sum : (∑ D ∈ W, ∑ j ∈ Finset.range (min b (3 * D.card) + 1),
            (b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * P D ^ (b - j)) = lam ^ b := by
          rw [hW_eq, Finset.sum_singleton, Finset.card_empty, mul_zero, Nat.min_zero, zero_add,
            Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
          have hc0 : bd4ExpansionCoeff A A ∅ 0 θ = 1 := by
            unfold bd4ExpansionCoeff activeTupleWeight; simp
          have hP0 : P ∅ = lam := hWpoly ∅ (hW_eq.symm ▸ Finset.mem_singleton_self ∅)
          rw [hc0, hP0, one_mul]
        have hdiff : f b - 1 * (b.choose 0 : ℂ) * lam ^ (b - 0) =
            ∑ D ∈ nonW, ∑ j ∈ Finset.range (min b (3 * D.card) + 1),
              (b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * P D ^ (b - j) := by
          dsimp only [f, bd4CustomPolyExpansion3]
          rw [hpart, Finset.sum_union hdisj, hW_sum]
          simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul, Nat.sub_zero,
            add_sub_cancel_left]
          rfl
        rw [hdiff]
        refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)).trans ?_
        calc
          ∑ D ∈ nonW, ∑ j ∈ Finset.range (min b (3 * D.card) + 1),
              ‖(b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * P D ^ (b - j)‖
            ≤ ∑ D ∈ nonW, ∑ j ∈ Finset.range (3 * D.card + 1),
                (‖bd4ExpansionCoeff A A D j θ‖ * (1 / r') ^ j) * (((b : ℝ) + 1) ^ 27 * r' ^ b) := by
              refine Finset.sum_le_sum fun D hD => ?_
              have hDcard : D.card ≤ 9 := by
                have := Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1)
                simpa [A, Finset.card_product, Fintype.card_fin] using this
              have hIle : ‖P D‖ ≤ r' := (hle_r D hD).trans (le_max_left _ _)
              refine (Finset.sum_le_sum fun j hj => ?_).trans
                (Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.range_mono (Nat.succ_le_succ (min_le_right b (3 * D.card))))
                  fun _ _ _ => by positivity)
              have hjb : j ≤ b := by have := Finset.mem_range.mp hj; omega
              have hjD : j ≤ 3 * D.card := by have := Finset.mem_range.mp hj; omega
              have hj27 : j ≤ 27 := by omega
              rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
              have hpow : ‖P D‖ ^ (b - j) ≤ (1 / r') ^ j * r' ^ b := by
                have hs1 : ‖P D‖ ^ (b - j) ≤ r' ^ (b - j) :=
                  pow_le_pow_left₀ (norm_nonneg _) hIle (b - j)
                have hs2 : r' ^ (b - j) = (1 / r') ^ j * r' ^ b := by
                  have hmul : r' ^ (b - j) * r' ^ j = r' ^ b := by
                    rw [← pow_add, Nat.sub_add_cancel hjb]
                  have hne' : r' ^ j ≠ 0 := ne_of_gt (pow_pos hr'pos j)
                  rw [one_div, inv_pow]; field_simp [hne']; exact hmul
                exact hs1.trans_eq hs2
              have hch := choose_le_add_one_pow b j 27 hj27
              have hs := mul_le_mul
                (mul_le_mul_of_nonneg_right hch (norm_nonneg (bd4ExpansionCoeff A A D j θ))) hpow
                (by positivity) (by positivity)
              linarith only [hs]
          _ = C2 * ((b : ℝ) + 1) ^ 27 * r' ^ b := by
              dsimp only [C2]; simp_rw [← Finset.sum_mul]; ring)
    exact ⟨hres.1, fun h1 => by omega, hres.2.2⟩
  · have heW1 : 1 ≤ eW := Nat.pos_of_ne_zero he0
    have hJne' : Jval ≠ 0 := hJne heW1
    have heW_le9 : eW ≤ 9 := by
      obtain ⟨D0, hD0⟩ := hWne
      have h1 := Finset.card_le_card (Finset.mem_powerset.mp (hWsub hD0))
      rw [hWcard D0 hD0] at h1
      simpa [A, Finset.card_product, Fintype.card_fin] using h1
    by_cases h8 : phaseOfAngle θ ^ 8 = 1
    · have hd1_ne : bd4Delta θ 1 ≠ 0 := hres_d1 h8 heW1
      have hcoeff_W : ∀ D ∈ W, bd4ExpansionCoeff A A D eW θ =
          (eW.factorial : ℂ) * bd4Delta θ 1 ^ eW * Jval ^ eW := by
        intro D hD
        have hcard : D.card = eW := hWcard D hD
        have h := (bd4ExpansionCoeff_of_pow_eight_eq_one A A D h8).2
        rw [hcard] at h
        rw [h, Finset.prod_congr rfl fun e he => hWJ D hD e he, Finset.prod_const, hcard]
      let Aval : ℂ := (W.card : ℂ) * ((eW.factorial : ℂ) * bd4Delta θ 1 ^ eW * Jval ^ eW)
      have hAne : Aval ≠ 0 := by
        have hef : (eW.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero eW)
        exact mul_ne_zero hWcard_ne (mul_ne_zero (mul_ne_zero hef (pow_ne_zero eW hd1_ne))
          (pow_ne_zero eW hJne'))
      let nonW := (A ×ˢ A).powerset.filter (· ∉ W)
      have hnonW_lt : ∀ D ∈ nonW, ‖P D‖ < M := by
        intro D hD
        obtain ⟨hDpow, hDnW⟩ := Finset.mem_filter.mp hD
        rcases hrest D hDpow hDnW with hlt | ⟨_, _, h8ne⟩
        · exact hlt
        · exact absurd h8 h8ne
      obtain ⟨r, _, hrM, hle_r⟩ := exists_strict_max_lt nonW (fun D => ‖P D‖) hMpos
        (fun _ _ => norm_nonneg _) hnonW_lt
      let r' : ℝ := max r (M / 2)
      have hr'pos : 0 < r' := lt_of_lt_of_le (half_pos hMpos) (le_max_right _ _)
      have hr'M : r' < M := max_lt hrM (half_lt_self hMpos)
      let C1 : ℝ := ∑ D ∈ W, ∑ j ∈ Finset.range eW, ‖bd4ExpansionCoeff A A D j θ‖
      let C2 : ℝ := ∑ D ∈ nonW, ∑ j ∈ Finset.range (3 * D.card + 1),
        ‖bd4ExpansionCoeff A A D j θ‖ * (1 / r') ^ j
      have hres := tendsto_rpow_inv_of_dominant_term (C1 := C1) (C2 := C2) f hMpos hlam hAne eW
        (le_of_lt hr'pos) hr'M 27 (by
          filter_upwards [eventually_ge_atTop 27] with b hb
          have heWb : eW ≤ b := by omega
          refine ⟨heWb, ?_⟩
          rw [ite_eq_right he0]
          have hpart : (A ×ˢ A).powerset = W ∪ nonW := by
            ext D
            simp only [nonW, Finset.mem_union, Finset.mem_filter]
            by_cases h : D ∈ W
            · exact ⟨fun _ => Or.inl h, fun _ => hWsub h⟩
            · exact ⟨fun hD => Or.inr ⟨hD, h⟩, fun h1 => h1.elim (fun h' => absurd h' h) And.left⟩
          have hdisj : Disjoint W nonW := by
            rw [Finset.disjoint_left]; intro D h1 h2; exact (Finset.mem_filter.mp h2).2 h1
          have hW_sum :
              (∑ D ∈ W, ∑ j ∈ Finset.range (min b (3 * D.card) + 1),
                (b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * P D ^ (b - j)) -
              Aval * (b.choose eW : ℂ) * lam ^ (b - eW) =
              ∑ D ∈ W, ∑ j ∈ Finset.range eW,
                (b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * lam ^ (b - j) := by
            have hterm : ∀ D ∈ W,
                (∑ j ∈ Finset.range (min b (3 * D.card) + 1),
                  (b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * P D ^ (b - j)) =
                (b.choose eW : ℂ) * ((eW.factorial : ℂ) * bd4Delta θ 1 ^ eW * Jval ^ eW) *
                  lam ^ (b - eW) +
                ∑ j ∈ Finset.range eW,
                  (b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * lam ^ (b - j) := by
              intro D hD
              have hcard : D.card = eW := hWcard D hD
              have hle : eW + 1 ≤ min b (3 * D.card) + 1 := by omega
              have hsub_eq :
                  (∑ j ∈ Finset.range (eW + 1),
                    (b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * P D ^ (b - j)) =
                  ∑ j ∈ Finset.range (min b (3 * D.card) + 1),
                    (b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * P D ^ (b - j) := by
                refine Finset.sum_subset (Finset.range_mono hle) fun j hj hnot => ?_
                have hjgt : D.card < j := by
                  have := Finset.mem_range.mp hj
                  simp only [Finset.mem_range] at hnot
                  omega
                rw [(bd4ExpansionCoeff_of_pow_eight_eq_one A A D h8).1 j hjgt, mul_zero, zero_mul]
              rw [← hsub_eq, Finset.sum_range_succ, hWpoly D hD, hcoeff_W D hD]
              ring
            rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
            dsimp only [Aval]
            ring
          have hdiff : f b - Aval * (b.choose eW : ℂ) * lam ^ (b - eW) =
              (∑ D ∈ W, ∑ j ∈ Finset.range eW,
                (b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * lam ^ (b - j)) +
              ∑ D ∈ nonW, ∑ j ∈ Finset.range (min b (3 * D.card) + 1),
                (b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * P D ^ (b - j) := by
            dsimp only [f, bd4CustomPolyExpansion3]
            rw [hpart, Finset.sum_union hdisj, ← hW_sum]
            ring
          rw [hdiff]
          have h1 : ‖∑ D ∈ W, ∑ j ∈ Finset.range eW,
              (b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * lam ^ (b - j)‖ ≤
              C1 * ((b : ℝ) + 1) ^ (eW - 1) * M ^ b := by
            refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)).trans ?_
            calc
              ∑ D ∈ W, ∑ j ∈ Finset.range eW,
                  ‖(b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * lam ^ (b - j)‖
                ≤ ∑ D ∈ W, ∑ j ∈ Finset.range eW,
                    ‖bd4ExpansionCoeff A A D j θ‖ * (((b : ℝ) + 1) ^ (eW - 1) * M ^ b) := by
                  refine Finset.sum_le_sum fun D _ => Finset.sum_le_sum fun j hj => ?_
                  have hjk1 : j ≤ eW - 1 := by have := Finset.mem_range.mp hj; omega
                  rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, hlam]
                  have hpow : M ^ (b - j) ≤ M ^ b := pow_le_pow_right₀ hM1 (Nat.sub_le b j)
                  have hch := choose_le_add_one_pow b j (eW - 1) hjk1
                  have hs := mul_le_mul
                    (mul_le_mul_of_nonneg_right hch (norm_nonneg (bd4ExpansionCoeff A A D j θ))) hpow
                    (by positivity) (by positivity)
                  linarith only [hs]
              _ = C1 * ((b : ℝ) + 1) ^ (eW - 1) * M ^ b := by
                  dsimp only [C1]; simp_rw [← Finset.sum_mul]; ring
          have h2 : ‖∑ D ∈ nonW, ∑ j ∈ Finset.range (min b (3 * D.card) + 1),
              (b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * P D ^ (b - j)‖ ≤
              C2 * ((b : ℝ) + 1) ^ 27 * r' ^ b := by
            refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)).trans ?_
            calc
              ∑ D ∈ nonW, ∑ j ∈ Finset.range (min b (3 * D.card) + 1),
                  ‖(b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * P D ^ (b - j)‖
                ≤ ∑ D ∈ nonW, ∑ j ∈ Finset.range (3 * D.card + 1),
                    (‖bd4ExpansionCoeff A A D j θ‖ * (1 / r') ^ j) *
                      (((b : ℝ) + 1) ^ 27 * r' ^ b) := by
                  refine Finset.sum_le_sum fun D hD => ?_
                  have hDcard : D.card ≤ 9 := by
                    have := Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1)
                    simpa [A, Finset.card_product, Fintype.card_fin] using this
                  have hIle : ‖P D‖ ≤ r' := (hle_r D hD).trans (le_max_left _ _)
                  refine (Finset.sum_le_sum fun j hj => ?_).trans
                    (Finset.sum_le_sum_of_subset_of_nonneg
                      (Finset.range_mono (Nat.succ_le_succ (min_le_right b (3 * D.card))))
                      fun _ _ _ => by positivity)
                  have hjb : j ≤ b := by have := Finset.mem_range.mp hj; omega
                  have hjD : j ≤ 3 * D.card := by have := Finset.mem_range.mp hj; omega
                  have hj27 : j ≤ 27 := by omega
                  rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
                  have hpow : ‖P D‖ ^ (b - j) ≤ (1 / r') ^ j * r' ^ b := by
                    have hs1 : ‖P D‖ ^ (b - j) ≤ r' ^ (b - j) :=
                      pow_le_pow_left₀ (norm_nonneg _) hIle (b - j)
                    have hs2 : r' ^ (b - j) = (1 / r') ^ j * r' ^ b := by
                      have hmul : r' ^ (b - j) * r' ^ j = r' ^ b := by
                        rw [← pow_add, Nat.sub_add_cancel hjb]
                      have hne' : r' ^ j ≠ 0 := ne_of_gt (pow_pos hr'pos j)
                      rw [one_div, inv_pow]; field_simp [hne']; exact hmul
                    exact hs1.trans_eq hs2
                  have hch := choose_le_add_one_pow b j 27 hj27
                  have hs := mul_le_mul
                    (mul_le_mul_of_nonneg_right hch (norm_nonneg (bd4ExpansionCoeff A A D j θ))) hpow
                    (by positivity) (by positivity)
                  linarith only [hs]
              _ = C2 * ((b : ℝ) + 1) ^ 27 * r' ^ b := by
                  dsimp only [C2]; simp_rw [← Finset.sum_mul]; ring
          exact (norm_add_le _ _).trans (add_le_add h1 h2))
      exact ⟨hres.1, fun _ => hres.2.1 heW1, hres.2.2⟩
    · have hd3_ne : bd4Delta θ 3 ≠ 0 := bd4Delta_three_ne_zero_of_pow_eight_ne_one h8
      have hcoeff_W : ∀ D ∈ W, bd4ExpansionCoeff A A D (3 * eW) θ =
          ((3 * eW).factorial : ℂ) * bd4Delta θ 3 ^ eW * Jval ^ (3 * eW) / (6 : ℂ) ^ eW := by
        intro D hD
        have hcard : D.card = eW := hWcard D hD
        have h := bd4ExpansionCoeff_top_eq A A D θ
        rw [hcard, Finset.prod_congr rfl fun e he => by rw [hWJ D hD e he], Finset.prod_const,
          hcard, ← pow_mul] at h
        have h6 : (6 : ℂ) ^ eW ≠ 0 := pow_ne_zero eW (by norm_num)
        rw [eq_div_iff h6, mul_comm]
        exact h
      let Aval : ℂ := (W.card : ℂ) *
        (((3 * eW).factorial : ℂ) * bd4Delta θ 3 ^ eW * Jval ^ (3 * eW) / (6 : ℂ) ^ eW)
      have hAne : Aval ≠ 0 := by
        have h3f : ((3 * eW).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (3 * eW))
        have h6 : (6 : ℂ) ^ eW ≠ 0 := pow_ne_zero eW (by norm_num)
        exact mul_ne_zero hWcard_ne (div_ne_zero
          (mul_ne_zero (mul_ne_zero h3f (pow_ne_zero eW hd3_ne)) (pow_ne_zero (3 * eW) hJne')) h6)
      let SM := (A ×ˢ A).powerset.filter fun D => D ∉ W ∧ M ≤ ‖P D‖
      let NM := (A ×ˢ A).powerset.filter fun D => D ∉ W ∧ ‖P D‖ < M
      have hSM_spec : ∀ D ∈ SM, ‖P D‖ ≤ M ∧ D.card < eW := by
        intro D hD
        obtain ⟨hDpow, hDnW, hge⟩ := Finset.mem_filter.mp hD
        rcases hrest D hDpow hDnW with hlt | ⟨hle, hltc, _⟩
        · exact absurd hlt (not_lt.mpr hge)
        · exact ⟨hle, hltc⟩
      have hNM_lt : ∀ D ∈ NM, ‖P D‖ < M := fun D hD => (Finset.mem_filter.mp hD).2.2
      obtain ⟨r, _, hrM, hle_r⟩ := exists_strict_max_lt NM (fun D => ‖P D‖) hMpos
        (fun _ _ => norm_nonneg _) hNM_lt
      let r' : ℝ := max r (M / 2)
      have hr'pos : 0 < r' := lt_of_lt_of_le (half_pos hMpos) (le_max_right _ _)
      have hr'M : r' < M := max_lt hrM (half_lt_self hMpos)
      let C1 : ℝ := (∑ D ∈ W, ∑ j ∈ Finset.range (3 * eW), ‖bd4ExpansionCoeff A A D j θ‖) +
        ∑ D ∈ SM, ∑ j ∈ Finset.range (3 * D.card + 1), ‖bd4ExpansionCoeff A A D j θ‖
      let C2 : ℝ := ∑ D ∈ NM, ∑ j ∈ Finset.range (3 * D.card + 1),
        ‖bd4ExpansionCoeff A A D j θ‖ * (1 / r') ^ j
      have hres := tendsto_rpow_inv_of_dominant_term (C1 := C1) (C2 := C2) f hMpos hlam hAne
        (3 * eW) (le_of_lt hr'pos) hr'M 27 (by
          filter_upwards [eventually_ge_atTop 27] with b hb
          have h3eb : 3 * eW ≤ b := by omega
          refine ⟨h3eb, ?_⟩
          rw [ite_eq_right (by omega : 3 * eW ≠ 0)]
          have hpart1 : (A ×ˢ A).powerset = (W ∪ SM) ∪ NM := by
            ext D
            simp only [SM, NM, Finset.mem_union, Finset.mem_filter]
            by_cases h1 : D ∈ W
            · exact ⟨fun _ => Or.inl (Or.inl h1), fun _ => hWsub h1⟩
            · by_cases h2 : M ≤ ‖P D‖
              · exact ⟨fun hD => Or.inl (Or.inr ⟨hD, h1, h2⟩),
                  fun h => h.elim (fun h' => h'.elim (fun h'' => absurd h'' h1) And.left) And.left⟩
              · exact ⟨fun hD => Or.inr ⟨hD, h1, lt_of_not_ge h2⟩,
                  fun h => h.elim (fun h' => h'.elim (fun h'' => absurd h'' h1) And.left) And.left⟩
          have hdisj1 : Disjoint (W ∪ SM) NM := by
            rw [Finset.disjoint_left]; intro D h1 h2
            obtain ⟨_, hDnW, hlt⟩ := Finset.mem_filter.mp h2
            rcases Finset.mem_union.mp h1 with hW' | hSM'
            · exact hDnW hW'
            · exact not_lt.mpr (Finset.mem_filter.mp hSM').2.2 hlt
          have hdisj2 : Disjoint W SM := by
            rw [Finset.disjoint_left]; intro D h1 h2; exact (Finset.mem_filter.mp h2).2.1 h1
          have hW_sum :
              (∑ D ∈ W, ∑ j ∈ Finset.range (min b (3 * D.card) + 1),
                (b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * P D ^ (b - j)) -
              Aval * (b.choose (3 * eW) : ℂ) * lam ^ (b - 3 * eW) =
              ∑ D ∈ W, ∑ j ∈ Finset.range (3 * eW),
                (b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * lam ^ (b - j) := by
            have hterm : ∀ D ∈ W,
                (∑ j ∈ Finset.range (min b (3 * D.card) + 1),
                  (b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * P D ^ (b - j)) =
                (b.choose (3 * eW) : ℂ) *
                  (((3 * eW).factorial : ℂ) * bd4Delta θ 3 ^ eW * Jval ^ (3 * eW) / (6 : ℂ) ^ eW) *
                  lam ^ (b - 3 * eW) +
                ∑ j ∈ Finset.range (3 * eW),
                  (b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * lam ^ (b - j) := by
              intro D hD
              have hcard : D.card = eW := hWcard D hD
              rw [hcard, min_eq_right h3eb, Finset.sum_range_succ, hWpoly D hD, hcoeff_W D hD]
              ring
            rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
            dsimp only [Aval]
            ring
          have hdiff : f b - Aval * (b.choose (3 * eW) : ℂ) * lam ^ (b - 3 * eW) =
              ((∑ D ∈ W, ∑ j ∈ Finset.range (3 * eW),
                (b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * lam ^ (b - j)) +
               ∑ D ∈ SM, ∑ j ∈ Finset.range (min b (3 * D.card) + 1),
                (b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * P D ^ (b - j)) +
              ∑ D ∈ NM, ∑ j ∈ Finset.range (min b (3 * D.card) + 1),
                (b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * P D ^ (b - j) := by
            dsimp only [f, bd4CustomPolyExpansion3]
            rw [hpart1, Finset.sum_union hdisj1, Finset.sum_union hdisj2, ← hW_sum]
            ring
          rw [hdiff]
          have h1a : ‖∑ D ∈ W, ∑ j ∈ Finset.range (3 * eW),
              (b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * lam ^ (b - j)‖ ≤
              (∑ D ∈ W, ∑ j ∈ Finset.range (3 * eW), ‖bd4ExpansionCoeff A A D j θ‖) *
                ((b : ℝ) + 1) ^ (3 * eW - 1) * M ^ b := by
            refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)).trans ?_
            calc
              ∑ D ∈ W, ∑ j ∈ Finset.range (3 * eW),
                  ‖(b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * lam ^ (b - j)‖
                ≤ ∑ D ∈ W, ∑ j ∈ Finset.range (3 * eW),
                    ‖bd4ExpansionCoeff A A D j θ‖ * (((b : ℝ) + 1) ^ (3 * eW - 1) * M ^ b) := by
                  refine Finset.sum_le_sum fun D _ => Finset.sum_le_sum fun j hj => ?_
                  have hjk1 : j ≤ 3 * eW - 1 := by have := Finset.mem_range.mp hj; omega
                  rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, hlam]
                  have hpow : M ^ (b - j) ≤ M ^ b := pow_le_pow_right₀ hM1 (Nat.sub_le b j)
                  have hch := choose_le_add_one_pow b j (3 * eW - 1) hjk1
                  have hs := mul_le_mul
                    (mul_le_mul_of_nonneg_right hch (norm_nonneg (bd4ExpansionCoeff A A D j θ))) hpow
                    (by positivity) (by positivity)
                  linarith only [hs]
              _ = (∑ D ∈ W, ∑ j ∈ Finset.range (3 * eW), ‖bd4ExpansionCoeff A A D j θ‖) *
                    ((b : ℝ) + 1) ^ (3 * eW - 1) * M ^ b := by
                  simp_rw [← Finset.sum_mul]; ring
          have h1b : ‖∑ D ∈ SM, ∑ j ∈ Finset.range (min b (3 * D.card) + 1),
              (b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * P D ^ (b - j)‖ ≤
              (∑ D ∈ SM, ∑ j ∈ Finset.range (3 * D.card + 1), ‖bd4ExpansionCoeff A A D j θ‖) *
                ((b : ℝ) + 1) ^ (3 * eW - 1) * M ^ b := by
            refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)).trans ?_
            calc
              ∑ D ∈ SM, ∑ j ∈ Finset.range (min b (3 * D.card) + 1),
                  ‖(b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * P D ^ (b - j)‖
                ≤ ∑ D ∈ SM, ∑ j ∈ Finset.range (3 * D.card + 1),
                    ‖bd4ExpansionCoeff A A D j θ‖ * (((b : ℝ) + 1) ^ (3 * eW - 1) * M ^ b) := by
                  refine Finset.sum_le_sum fun D hD => ?_
                  obtain ⟨hIle, hDlt⟩ := hSM_spec D hD
                  refine (Finset.sum_le_sum fun j hj => ?_).trans
                    (Finset.sum_le_sum_of_subset_of_nonneg
                      (Finset.range_mono (Nat.succ_le_succ (min_le_right b (3 * D.card))))
                      fun _ _ _ => by positivity)
                  have hj3 : j ≤ 3 * eW - 1 := by have := Finset.mem_range.mp hj; omega
                  rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
                  have hpow : ‖P D‖ ^ (b - j) ≤ M ^ b :=
                    (pow_le_pow_left₀ (norm_nonneg _) hIle (b - j)).trans
                      (pow_le_pow_right₀ hM1 (Nat.sub_le b j))
                  have hch := choose_le_add_one_pow b j (3 * eW - 1) hj3
                  have hs := mul_le_mul
                    (mul_le_mul_of_nonneg_right hch (norm_nonneg (bd4ExpansionCoeff A A D j θ))) hpow
                    (by positivity) (by positivity)
                  linarith only [hs]
              _ = (∑ D ∈ SM, ∑ j ∈ Finset.range (3 * D.card + 1), ‖bd4ExpansionCoeff A A D j θ‖) *
                    ((b : ℝ) + 1) ^ (3 * eW - 1) * M ^ b := by
                  simp_rw [← Finset.sum_mul]; ring
          have h2 : ‖∑ D ∈ NM, ∑ j ∈ Finset.range (min b (3 * D.card) + 1),
              (b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * P D ^ (b - j)‖ ≤
              C2 * ((b : ℝ) + 1) ^ 27 * r' ^ b := by
            refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)).trans ?_
            calc
              ∑ D ∈ NM, ∑ j ∈ Finset.range (min b (3 * D.card) + 1),
                  ‖(b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * P D ^ (b - j)‖
                ≤ ∑ D ∈ NM, ∑ j ∈ Finset.range (3 * D.card + 1),
                    (‖bd4ExpansionCoeff A A D j θ‖ * (1 / r') ^ j) *
                      (((b : ℝ) + 1) ^ 27 * r' ^ b) := by
                  refine Finset.sum_le_sum fun D hD => ?_
                  have hDcard : D.card ≤ 9 := by
                    have := Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1)
                    simpa [A, Finset.card_product, Fintype.card_fin] using this
                  have hIle : ‖P D‖ ≤ r' := (hle_r D hD).trans (le_max_left _ _)
                  refine (Finset.sum_le_sum fun j hj => ?_).trans
                    (Finset.sum_le_sum_of_subset_of_nonneg
                      (Finset.range_mono (Nat.succ_le_succ (min_le_right b (3 * D.card))))
                      fun _ _ _ => by positivity)
                  have hjb : j ≤ b := by have := Finset.mem_range.mp hj; omega
                  have hjD : j ≤ 3 * D.card := by have := Finset.mem_range.mp hj; omega
                  have hj27 : j ≤ 27 := by omega
                  rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
                  have hpow : ‖P D‖ ^ (b - j) ≤ (1 / r') ^ j * r' ^ b := by
                    have hs1 : ‖P D‖ ^ (b - j) ≤ r' ^ (b - j) :=
                      pow_le_pow_left₀ (norm_nonneg _) hIle (b - j)
                    have hs2 : r' ^ (b - j) = (1 / r') ^ j * r' ^ b := by
                      have hmul : r' ^ (b - j) * r' ^ j = r' ^ b := by
                        rw [← pow_add, Nat.sub_add_cancel hjb]
                      have hne' : r' ^ j ≠ 0 := ne_of_gt (pow_pos hr'pos j)
                      rw [one_div, inv_pow]; field_simp [hne']; exact hmul
                    exact hs1.trans_eq hs2
                  have hch := choose_le_add_one_pow b j 27 hj27
                  have hs := mul_le_mul
                    (mul_le_mul_of_nonneg_right hch (norm_nonneg (bd4ExpansionCoeff A A D j θ))) hpow
                    (by positivity) (by positivity)
                  linarith only [hs]
              _ = C2 * ((b : ℝ) + 1) ^ 27 * r' ^ b := by
                  dsimp only [C2]; simp_rw [← Finset.sum_mul]; ring
          have h1 : ‖(∑ D ∈ W, ∑ j ∈ Finset.range (3 * eW),
              (b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * lam ^ (b - j)) +
              ∑ D ∈ SM, ∑ j ∈ Finset.range (min b (3 * D.card) + 1),
              (b.choose j : ℂ) * bd4ExpansionCoeff A A D j θ * P D ^ (b - j)‖ ≤
              C1 * ((b : ℝ) + 1) ^ (3 * eW - 1) * M ^ b := by
            have hC1_eq :
                (∑ D ∈ W, ∑ j ∈ Finset.range (3 * eW), ‖bd4ExpansionCoeff A A D j θ‖) *
                  ((b : ℝ) + 1) ^ (3 * eW - 1) * M ^ b +
                (∑ D ∈ SM, ∑ j ∈ Finset.range (3 * D.card + 1), ‖bd4ExpansionCoeff A A D j θ‖) *
                  ((b : ℝ) + 1) ^ (3 * eW - 1) * M ^ b =
                C1 * ((b : ℝ) + 1) ^ (3 * eW - 1) * M ^ b := by
              dsimp only [C1]; ring
            exact ((norm_add_le _ _).trans (add_le_add h1a h1b)).trans_eq hC1_eq
          exact (norm_add_le _ _).trans (add_le_add h1 h2))
      exact ⟨hres.1, fun _ => hres.2.1 (by omega), hres.2.2⟩

private theorem norm_one_add_invPhase_sq (θ : ℝ) :
    ‖1 + invPhaseOfAngle θ‖ ^ 2 = 2 + 2 * Real.cos θ := by
  rw [invPhaseOfAngle_eq_cos_sub_sin, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im,
    Complex.mul_im, Complex.one_im]
  nlinarith [Real.sin_sq_add_cos_sq θ]

private theorem norm_one_add_two_invPhase_sq (θ : ℝ) :
    ‖1 + 2 * invPhaseOfAngle θ‖ ^ 2 = 5 + 4 * Real.cos θ := by
  rw [invPhaseOfAngle_eq_cos_sub_sin, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im,
    Complex.mul_im, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
  nlinarith [Real.sin_sq_add_cos_sq θ]

private theorem norm_one_add_two_invPhase_ge_one (θ : ℝ) :
    (1 : ℝ) ≤ ‖1 + 2 * invPhaseOfAngle θ‖ := by
  have hsq := norm_one_add_two_invPhase_sq θ
  have hnn : 0 ≤ ‖1 + 2 * invPhaseOfAngle θ‖ := norm_nonneg _
  nlinarith [Real.neg_one_le_cos θ]

private theorem bernstein6_layered_C6_vs_empty :
    bernstein6Pos (subPoly7 (normSqCosCoeffs7 polyC6_3) (normSqCosCoeffs7 polyEmpty3)) (-2) (-1) 2 =
      true := by
  decide

private theorem bernstein6_layered_M3_vs_empty :
    bernstein6Pos (subPoly7 (normSqCosCoeffs7 polyM3_3) (normSqCosCoeffs7 polyEmpty3)) (-6) (-1) 12 =
      true := by
  decide

private theorem layered_three_three_core {maxK : ℕ} (hK : 3 ≤ maxK) (β : ℝ) :
    Tendsto
      (fun b : ℕ =>
        ‖stdLayeredOscillatingSum4D 3 (b + 1) 3 maxK β‖ ^
          ((1 : ℝ) / ((b + 1 : ℕ) : ℝ)))
      atTop
      (𝓝 (stdBipartiteIndepMax 3 3 (bd4CouplingAngle β))) ∧
    (∀ᶠ b in atTop, (2 : ℝ) ^ b ≤ ‖stdLayeredOscillatingSum4D 3 b 3 maxK β‖) ∧
    Tendsto (fun b : ℕ => ‖stdLayeredOscillatingSum4D 3 b 3 maxK β‖) atTop atTop := by
  classical
  let θ := bd4CouplingAngle β
  let z := invPhaseOfAngle θ
  have hMspec := stdBipartiteIndepMax_three_three_eq θ
  change Tendsto _ atTop (𝓝 (stdBipartiteIndepMax 3 3 θ)) ∧ _
  generalize stdBipartiteIndepMax 3 3 θ = M at hMspec ⊢
  have hM2 : (2 : ℝ) ≤ M := hMspec.2
  have hM1 : (1 : ℝ) ≤ M := by linarith only [hM2]
  have hev := eval_winners_layered z
  have h12_ge1 : (1 : ℝ) ≤ ‖1 + 2 * z‖ := norm_one_add_two_invPhase_ge_one θ
  have h12_ne : 1 + 2 * z ≠ 0 := by rw [← norm_ne_zero_iff]; linarith only [h12_ge1]
  have hzne : z ≠ 0 := by rw [← norm_ne_zero_iff, norm_invPhaseOfAngle]; norm_num
  have hM3_sub_C6 : ‖evalPolyC7 polyM3_3 z‖ ^ 2 - ‖evalPolyC7 polyC6_3 z‖ ^ 2 =
      3 * (2 * Real.cos θ + 1) * (2 * Real.cos θ + 3) * (4 * Real.cos θ + 5) := by
    rw [norm_sq_evalPolyC7_eq, norm_sq_evalPolyC7_eq]
    simp only [evalPolyR7, normSqCosCoeffs7, polyM3_3, polyC6_3]
    push_cast; ring
  have hnorm_eq : ∀ b : ℕ, ‖stdLayeredOscillatingSum4D 3 b 3 maxK β‖ =
      ‖bd4LayeredExpansion (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3)) b θ‖ :=
    fun b => by
      rw [stdLayeredOscillatingSum4D_eq_indepPolyExpansion 3 b 3 hK β, norm_mul]
      have hunit : ‖Complex.exp (Complex.I * (θ : ℂ) * ((3 + b + 3 : ℕ) : ℂ))‖ = 1 := by
        have heq : Complex.I * (θ : ℂ) * ((3 + b + 3 : ℕ) : ℂ) =
            ((θ * ((3 + b + 3 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [heq, Complex.norm_exp_ofReal_mul_I]
      rw [hunit, one_mul]
  by_cases hgt : (Real.sqrt 2 - 1) / 2 < Real.cos θ
  · have hMeq : M = ‖1 + z‖ ^ 6 := by
      rw [hMspec.1]
      have h1 : ‖1 + 2 * z‖ ^ 3 ≤ ‖1 + z‖ ^ 6 := by
        have h := (norm_bipartiteIndepPoly_le_of_cos_gt_aux hgt 6
          (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3))
          (rowsToGraph3 1 2 4) (by simp)).1
        rw [bipartiteIndepPoly_rowsToGraph3_eq,
          show indepCoeffs3 1 2 4 = polyM3_3 by decide, hev.2.1, norm_pow] at h
        exact h
      have h2 : ‖1 + 6 * z + 9 * z ^ 2 + 2 * z ^ 3‖ ≤ ‖1 + z‖ ^ 6 := by
        have h := (norm_bipartiteIndepPoly_le_of_cos_gt_aux hgt 6
          (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3))
          (rowsToGraph3 6 5 3) (by simp)).1
        rw [bipartiteIndepPoly_rowsToGraph3_eq,
          show indepCoeffs3 6 5 3 = polyC6_3 by decide, hev.2.2] at h
        exact h
      exact max_eq_left (max_le h1 h2)
    have hgt2 : (2 : ℝ) < M := by
      rw [hMeq]
      have hu2 : ‖1 + z‖ ^ 2 = 2 + 2 * Real.cos θ := norm_one_add_invPhase_sq θ
      have hrt : (1 : ℝ) < Real.sqrt 2 := by
        have h := Real.sqrt_lt_sqrt (by norm_num) (show (1 : ℝ) ^ 2 < 2 by norm_num)
        rwa [Real.sqrt_sq (by norm_num)] at h
      have h2lt : (2 : ℝ) < ‖1 + z‖ ^ 2 := by linarith only [hu2, hgt, hrt]
      have h6 : ‖1 + z‖ ^ 6 = (‖1 + z‖ ^ 2) ^ 3 := by ring
      rw [h6]
      have h4lt : (4 : ℝ) < (‖1 + z‖ ^ 2) ^ 2 := by nlinarith only [h2lt]
      nlinarith only [h2lt, h4lt]
    have htend : Tendsto
        (fun b : ℕ => ‖stdLayeredOscillatingSum4D 3 (b + 1) 3 maxK β‖ ^
          ((1 : ℝ) / ((b + 1 : ℕ) : ℝ))) atTop (𝓝 M) := by
      have h := stdLayeredOscillatingSum4D_growth_rate_pureLink_window 3 3 hK hgt
      rwa [show 3 + 3 = 6 by decide, ← norm_one_add_invPhaseOfAngle, ← hMeq] at h
    have hev2 := eventually_ge_pow_of_tendsto_rpow_inv
      (f := fun b => stdLayeredOscillatingSum4D 3 b 3 maxK β) (by norm_num) hgt2 htend
    exact ⟨htend, hev2, tendsto_atTop_of_eventually_ge_pow
      (f := fun b => stdLayeredOscillatingSum4D 3 b 3 maxK β) (by norm_num) hev2⟩
  · by_cases hmid : -(1 / 12 : ℝ) ≤ Real.cos θ
    · have hhi : Real.cos θ ≤ (Real.sqrt 2 - 1) / 2 := le_of_not_gt hgt
      have hMeq : M = ‖1 + 2 * z‖ ^ 3 := by
        rw [hMspec.1]
        have h1 : ‖1 + z‖ ^ 6 ≤ ‖1 + 2 * z‖ ^ 3 := by
          have h := (norm_bipartiteIndepPoly_le_matching_of_cos_mem 3 (rowsToGraph3 0 0 0) hmid hhi).1
          rw [bipartiteIndepPoly_rowsToGraph3_eq,
            show indepCoeffs3 0 0 0 = polyEmpty3 by decide, hev.1, norm_pow] at h
          exact h
        have h2 : ‖1 + 6 * z + 9 * z ^ 2 + 2 * z ^ 3‖ ≤ ‖1 + 2 * z‖ ^ 3 := by
          have h := (norm_bipartiteIndepPoly_le_matching_of_cos_mem 3 (rowsToGraph3 6 5 3) hmid hhi).1
          rw [bipartiteIndepPoly_rowsToGraph3_eq,
            show indepCoeffs3 6 5 3 = polyC6_3 by decide, hev.2.2] at h
          exact h
        rw [max_eq_left h2, max_eq_right h1]
      have hgt2 : (2 : ℝ) < M := by
        rw [hMeq]
        have hsq : ‖1 + 2 * z‖ ^ 2 = 5 + 4 * Real.cos θ := norm_one_add_two_invPhase_sq θ
        have h2lt : (2 : ℝ) < ‖1 + 2 * z‖ := by
          have hnn : 0 ≤ ‖1 + 2 * z‖ := norm_nonneg _
          nlinarith only [hsq, hmid, hnn]
        have h4lt : (4 : ℝ) < ‖1 + 2 * z‖ ^ 2 := by nlinarith only [h2lt]
        nlinarith only [h2lt, h4lt]
      have htend : Tendsto
          (fun b : ℕ => ‖stdLayeredOscillatingSum4D 3 (b + 1) 3 maxK β‖ ^
            ((1 : ℝ) / ((b + 1 : ℕ) : ℝ))) atTop (𝓝 M) := by
        have h := stdLayeredOscillatingSum4D_growth_rate_matching_window (by decide : 1 ≤ 3) hK hmid hhi
        rwa [← hMeq] at h
      have hev2 := eventually_ge_pow_of_tendsto_rpow_inv
        (f := fun b => stdLayeredOscillatingSum4D 3 b 3 maxK β) (by norm_num) hgt2 htend
      exact ⟨htend, hev2, tendsto_atTop_of_eventually_ge_pow
        (f := fun b => stdLayeredOscillatingSum4D 3 b 3 maxK β) (by norm_num) hev2⟩
    · have hlt_m12 : Real.cos θ < -(1 / 12 : ℝ) := lt_of_not_ge hmid
      have hcos_ne1 : Real.cos θ ≠ 1 := by linarith only [hlt_m12]
      let A : Finset (Fin 3) := Finset.univ
      let P : Finset (Fin 3 × Fin 3) → ℂ := fun D => bipartiteIndepPoly A A D z
      by_cases hhalf : Real.cos θ ≤ -(1 / 2 : ℝ)
      · have hC6_gt_emp : ‖evalPolyC7 polyEmpty3 z‖ < ‖evalPolyC7 polyC6_3 z‖ := by
          have hpos := evalPolyR7_pos_of_bernstein6 (a := -2) (b := -1) (q := 2) (x := Real.cos θ)
            (by decide) (by decide) (by push_cast; linarith only [Real.neg_one_le_cos θ])
            (by push_cast; linarith only [hhalf]) bernstein6_layered_C6_vs_empty
          rw [evalPolyR7_sub, ← norm_sq_evalPolyC7_eq, ← norm_sq_evalPolyC7_eq] at hpos
          have hnn1 : 0 ≤ ‖evalPolyC7 polyEmpty3 z‖ := norm_nonneg _
          have hnn2 : 0 ≤ ‖evalPolyC7 polyC6_3 z‖ := norm_nonneg _
          nlinarith only [hpos, hnn1, hnn2]
        have hM3_le_C6 : ‖evalPolyC7 polyM3_3 z‖ ≤ ‖evalPolyC7 polyC6_3 z‖ := by
          have hhc := Real.neg_one_le_cos θ
          have hpos1 : 0 < 2 * Real.cos θ + 3 := by linarith only [hhc]
          have hpos2 : 0 < 4 * Real.cos θ + 5 := by linarith only [hhc]
          have hnonpos : 3 * (2 * Real.cos θ + 1) * (2 * Real.cos θ + 3) * (4 * Real.cos θ + 5) ≤ 0 := by
            have hle0 : 2 * Real.cos θ + 1 ≤ 0 := by linarith only [hhalf]
            have hmul := mul_pos hpos1 hpos2
            nlinarith only [hle0, hmul]
          have hnn1 : 0 ≤ ‖evalPolyC7 polyM3_3 z‖ := norm_nonneg _
          have hnn2 : 0 ≤ ‖evalPolyC7 polyC6_3 z‖ := norm_nonneg _
          nlinarith only [hM3_sub_C6, hnonpos, hnn1, hnn2]
        have hMeq : M = ‖evalPolyC7 polyC6_3 z‖ := by
          rw [hMspec.1]
          have h1 : ‖1 + z‖ ^ 6 ≤ ‖evalPolyC7 polyC6_3 z‖ := by
            rw [← norm_pow, ← hev.1]; exact le_of_lt hC6_gt_emp
          have h2 : ‖1 + 2 * z‖ ^ 3 ≤ ‖evalPolyC7 polyC6_3 z‖ := by
            rw [← norm_pow, ← hev.2.1]; exact hM3_le_C6
          rw [← hev.2.2, max_eq_right h2, max_eq_right h1]
        let W := (A ×ˢ A).powerset.filter fun D =>
          indepCoeffs3 (graphToRows3 D).1 (graphToRows3 D).2.1 (graphToRows3 D).2.2 = polyC6_3
        have hw_mem : rowsToGraph3 6 5 3 ∈ W := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
          have hgr : graphToRows3 (rowsToGraph3 6 5 3) = (6, 5, 3) := by decide
          rw [hgr]; decide
        have hdom := dominant_winner_class_asymptotics_three_three P θ W
          (Finset.filter_subset _ _) ⟨rowsToGraph3 6 5 3, hw_mem⟩ 6
          (fun D hD => (winner_class_card_and_J D z).2.2.2.2 (Finset.mem_filter.mp hD).2 |>.1)
          (evalPolyC7 polyC6_3 z)
          (fun D hD => by
            dsimp only [P]
            have hDr := (rowsToGraph3_graphToRows3 D).symm
            rw [hDr, bipartiteIndepPoly_rowsToGraph3_eq, (Finset.mem_filter.mp hD).2])
          hM1 hMeq.symm (z ^ 2 * (1 + 2 * z))
          (fun D hD e he => (winner_class_card_and_J D z).2.2.2.2
            (Finset.mem_filter.mp hD).2 |>.2 e he)
          (fun _ => mul_ne_zero (pow_ne_zero 2 hzne) h12_ne)
          (fun D hDpow hDnW => by
            let r := graphToRows3 D
            have hDr : D = rowsToGraph3 r.1 r.2.1 r.2.2 := (rowsToGraph3_graphToRows3 D).symm
            have hPD : P D = evalPolyC7 (indepCoeffs3 r.1 r.2.1 r.2.2) z := by
              dsimp only [P]; rw [hDr, bipartiteIndepPoly_rowsToGraph3_eq]
            rw [hPD, hMeq]
            have hneC6 : indepCoeffs3 r.1 r.2.1 r.2.2 ≠ polyC6_3 := fun heq =>
              hDnW (Finset.mem_filter.mpr ⟨hDpow, heq⟩)
            have hmem := indepCoeffs3_mem_all23 r.1 r.2.1 r.2.2
            simp only [List.mem_cons] at hmem
            rcases hmem with h | h | h | h | h | h
            · left; rw [h]; exact hC6_gt_emp
            · left
              exact (norm_layered_nonwinner_lt _ (by rw [h]; exact List.mem_cons_self) θ).1 hhalf
            · left
              exact (norm_layered_nonwinner_lt _
                (by rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self) θ).1 hhalf
            · by_cases hlt_half : Real.cos θ < -(1 / 2 : ℝ)
              · left
                rw [h]
                have hhc := Real.neg_one_le_cos θ
                have hpos1 : 0 < 2 * Real.cos θ + 3 := by linarith only [hhc]
                have hpos2 : 0 < 4 * Real.cos θ + 5 := by linarith only [hhc]
                have hneg : 3 * (2 * Real.cos θ + 1) * (2 * Real.cos θ + 3) * (4 * Real.cos θ + 5) < 0 := by
                  have hlt0 : 2 * Real.cos θ + 1 < 0 := by linarith only [hlt_half]
                  have hmul := mul_pos hpos1 hpos2
                  nlinarith only [hlt0, hmul]
                have hnn1 : 0 ≤ ‖evalPolyC7 polyM3_3 z‖ := norm_nonneg _
                have hnn2 : 0 ≤ ‖evalPolyC7 polyC6_3 z‖ := norm_nonneg _
                nlinarith only [hM3_sub_C6, hneg, hnn1, hnn2]
              · right
                have hceq : Real.cos θ = -(1 / 2 : ℝ) := by linarith only [hhalf, hlt_half]
                refine ⟨by rw [h]; exact hM3_le_C6,
                  by rw [(winner_class_card_and_J D z).2.2.2.1 h |>.1]; omega, fun h8 => ?_⟩
                rcases cos_cases_of_pow_eight_eq_one h8 with hc | hc | hc | hc | hc
                · linarith only [hceq, hc]
                · linarith only [hceq, hc]
                · linarith only [hceq, hc]
                · have hnn : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
                  linarith only [hceq, hc, hnn]
                · have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
                  have heq1 : Real.sqrt 2 = 1 := by linarith only [hceq, hc]
                  nlinarith only [hsq, heq1]
            · exact absurd h hneC6
            · left
              exact (norm_layered_nonwinner_lt _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) θ).1 hhalf)
          (fun h8 _ => bd4Delta_one_ne_zero_of_pow_eight_eq_one_of_cos_ne_one h8 hcos_ne1)
        simp_rw [hnorm_eq]
        refine ⟨hdom.1, ?_, hdom.2.2 (by linarith only [hM2])⟩
        filter_upwards [hdom.2.1 (by omega)] with b hb
        exact (pow_le_pow_left₀ (by norm_num) hM2 b).trans hb
      · have hgt_half : -(1 / 2 : ℝ) < Real.cos θ := lt_of_not_ge hhalf
        have hM3_gt_emp : ‖evalPolyC7 polyEmpty3 z‖ < ‖evalPolyC7 polyM3_3 z‖ := by
          have hpos := evalPolyR7_pos_of_bernstein6 (a := -6) (b := -1) (q := 12) (x := Real.cos θ)
            (by decide) (by decide) (by push_cast; linarith only [hgt_half])
            (by push_cast; linarith only [hlt_m12]) bernstein6_layered_M3_vs_empty
          rw [evalPolyR7_sub, ← norm_sq_evalPolyC7_eq, ← norm_sq_evalPolyC7_eq] at hpos
          have hnn1 : 0 ≤ ‖evalPolyC7 polyEmpty3 z‖ := norm_nonneg _
          have hnn2 : 0 ≤ ‖evalPolyC7 polyM3_3 z‖ := norm_nonneg _
          nlinarith only [hpos, hnn1, hnn2]
        have hC6_lt_M3 : ‖evalPolyC7 polyC6_3 z‖ < ‖evalPolyC7 polyM3_3 z‖ := by
          have hpos0 : 0 < 2 * Real.cos θ + 1 := by linarith only [hgt_half]
          have hpos1 : 0 < 2 * Real.cos θ + 3 := by linarith only [hgt_half]
          have hpos2 : 0 < 4 * Real.cos θ + 5 := by linarith only [hgt_half]
          have hpos : 0 < 3 * (2 * Real.cos θ + 1) * (2 * Real.cos θ + 3) * (4 * Real.cos θ + 5) :=
            mul_pos (mul_pos (by linarith only [hpos0]) hpos1) hpos2
          have hnn1 : 0 ≤ ‖evalPolyC7 polyC6_3 z‖ := norm_nonneg _
          have hnn2 : 0 ≤ ‖evalPolyC7 polyM3_3 z‖ := norm_nonneg _
          nlinarith only [hM3_sub_C6, hpos, hnn1, hnn2]
        have hMeq : M = ‖evalPolyC7 polyM3_3 z‖ := by
          rw [hMspec.1]
          have h1 : ‖1 + z‖ ^ 6 ≤ ‖evalPolyC7 polyM3_3 z‖ := by
            rw [← norm_pow, ← hev.1]; exact le_of_lt hM3_gt_emp
          have h2 : ‖1 + 6 * z + 9 * z ^ 2 + 2 * z ^ 3‖ ≤ ‖evalPolyC7 polyM3_3 z‖ := by
            rw [← hev.2.2]; exact le_of_lt hC6_lt_M3
          have h3 : ‖1 + 2 * z‖ ^ 3 = ‖evalPolyC7 polyM3_3 z‖ := by rw [hev.2.1, norm_pow]
          rw [h3, max_eq_left h2, max_eq_right h1]
        let W := (A ×ˢ A).powerset.filter fun D =>
          indepCoeffs3 (graphToRows3 D).1 (graphToRows3 D).2.1 (graphToRows3 D).2.2 = polyM3_3
        have hw_mem : rowsToGraph3 1 2 4 ∈ W := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
          have hgr : graphToRows3 (rowsToGraph3 1 2 4) = (1, 2, 4) := by decide
          rw [hgr]; decide
        have hdom := dominant_winner_class_asymptotics_three_three P θ W
          (Finset.filter_subset _ _) ⟨rowsToGraph3 1 2 4, hw_mem⟩ 3
          (fun D hD => (winner_class_card_and_J D z).2.2.2.1 (Finset.mem_filter.mp hD).2 |>.1)
          (evalPolyC7 polyM3_3 z)
          (fun D hD => by
            dsimp only [P]
            have hDr := (rowsToGraph3_graphToRows3 D).symm
            rw [hDr, bipartiteIndepPoly_rowsToGraph3_eq, (Finset.mem_filter.mp hD).2])
          hM1 hMeq.symm (z ^ 2 * (1 + 2 * z) ^ 2)
          (fun D hD e he => (winner_class_card_and_J D z).2.2.2.1
            (Finset.mem_filter.mp hD).2 |>.2 e he)
          (fun _ => mul_ne_zero (pow_ne_zero 2 hzne) (pow_ne_zero 2 h12_ne))
          (fun D hDpow hDnW => by
            let r := graphToRows3 D
            have hDr : D = rowsToGraph3 r.1 r.2.1 r.2.2 := (rowsToGraph3_graphToRows3 D).symm
            have hPD : P D = evalPolyC7 (indepCoeffs3 r.1 r.2.1 r.2.2) z := by
              dsimp only [P]; rw [hDr, bipartiteIndepPoly_rowsToGraph3_eq]
            rw [hPD, hMeq]
            have hneM3 : indepCoeffs3 r.1 r.2.1 r.2.2 ≠ polyM3_3 := fun heq =>
              hDnW (Finset.mem_filter.mpr ⟨hDpow, heq⟩)
            have hmem := indepCoeffs3_mem_all23 r.1 r.2.1 r.2.2
            simp only [List.mem_cons] at hmem
            left
            rcases hmem with h | h | h | h | h | h
            · rw [h]; exact hM3_gt_emp
            · exact (norm_layered_nonwinner_lt _ (by rw [h]; exact List.mem_cons_self) θ).2
                (le_of_lt hgt_half) (le_of_lt hlt_m12)
            · exact (norm_layered_nonwinner_lt _
                (by rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self) θ).2
                (le_of_lt hgt_half) (le_of_lt hlt_m12)
            · exact absurd h hneM3
            · rw [h]; exact hC6_lt_M3
            · exact (norm_layered_nonwinner_lt _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) θ).2
                (le_of_lt hgt_half) (le_of_lt hlt_m12))
          (fun h8 _ => bd4Delta_one_ne_zero_of_pow_eight_eq_one_of_cos_ne_one h8 hcos_ne1)
        simp_rw [hnorm_eq]
        refine ⟨hdom.1, ?_, hdom.2.2 (by linarith only [hM2])⟩
        filter_upwards [hdom.2.1 (by omega)] with b hb
        exact (pow_le_pow_left₀ (by norm_num) hM2 b).trans hb

private theorem full_three_three_core {maxK : ℕ} (hK : 3 ≤ maxK) (β : ℝ) :
    Tendsto
      (fun b : ℕ =>
        ‖stdFullLayeredOscillatingSum4D 3 (b + 1) 3 maxK β‖ ^
          ((1 : ℝ) / ((b + 1 : ℕ) : ℝ)))
      atTop
      (𝓝 (stdFullBipartiteIndepMax 3 3 (bd4CouplingAngle β))) ∧
    (∀ᶠ b in atTop, (3 : ℝ) ^ b ≤ ‖stdFullLayeredOscillatingSum4D 3 b 3 maxK β‖) ∧
    Tendsto (fun b : ℕ => ‖stdFullLayeredOscillatingSum4D 3 b 3 maxK β‖) atTop atTop := by
  classical
  let θ := bd4CouplingAngle β
  let z := invPhaseOfAngle θ
  have hMspec := stdFullBipartiteIndepMax_three_three_eq θ
  change Tendsto _ atTop (𝓝 (stdFullBipartiteIndepMax 3 3 θ)) ∧ _
  generalize stdFullBipartiteIndepMax 3 3 θ = M at hMspec ⊢
  have hM3 : (3 : ℝ) ≤ M := hMspec.2
  have hM1 : (1 : ℝ) ≤ M := by linarith only [hM3]
  have hev := eval_winners_full z
  have hc6n : ‖evalPolyC7 (fullOfPoly7 polyC6_3) z‖ = 3 := norm_full_c6_three_eq_three θ
  have h12_ge1 : (1 : ℝ) ≤ ‖1 + 2 * z‖ := norm_one_add_two_invPhase_ge_one θ
  have h12_ne : 1 + 2 * z ≠ 0 := by rw [← norm_ne_zero_iff]; linarith only [h12_ge1]
  have hzne : z ≠ 0 := by rw [← norm_ne_zero_iff, norm_invPhaseOfAngle]; norm_num
  let A : Finset (Fin 3) := Finset.univ
  let P : Finset (Fin 3 × Fin 3) → ℂ := fun D => fullBipartiteIndepPoly A A D z
  have hnorm_eq : ∀ b : ℕ, 1 ≤ b → ‖stdFullLayeredOscillatingSum4D 3 b 3 maxK β‖ =
      ‖bd4FullLayeredExpansion A A b θ‖ := fun b hb => by
    rw [stdFullLayeredOscillatingSum4D_eq_indepPolyExpansion 3 hb 3 hK β, norm_mul]
    have hunit : ‖Complex.exp (Complex.I * (θ : ℂ) * ((3 + b + 3 : ℕ) : ℂ))‖ = 1 := by
      have heq : Complex.I * (θ : ℂ) * ((3 + b + 3 : ℕ) : ℂ) =
          ((θ * ((3 + b + 3 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    rw [hunit, one_mul]
  have hnorm_succ : ∀ b : ℕ, ‖stdFullLayeredOscillatingSum4D 3 (b + 1) 3 maxK β‖ =
      ‖bd4FullLayeredExpansion A A (b + 1) θ‖ := fun b => hnorm_eq (b + 1) (Nat.succ_pos b)
  have hwrap : ∀ (ht : Tendsto (fun b : ℕ =>
        ‖bd4FullLayeredExpansion A A (b + 1) θ‖ ^ ((1 : ℝ) / ((b + 1 : ℕ) : ℝ))) atTop (𝓝 M))
      (hge : ∀ᶠ b : ℕ in atTop, (3 : ℝ) ^ b ≤ ‖bd4FullLayeredExpansion A A b θ‖),
      Tendsto (fun b : ℕ => ‖stdFullLayeredOscillatingSum4D 3 (b + 1) 3 maxK β‖ ^
          ((1 : ℝ) / ((b + 1 : ℕ) : ℝ))) atTop (𝓝 M) ∧
      (∀ᶠ b in atTop, (3 : ℝ) ^ b ≤ ‖stdFullLayeredOscillatingSum4D 3 b 3 maxK β‖) ∧
      Tendsto (fun b : ℕ => ‖stdFullLayeredOscillatingSum4D 3 b 3 maxK β‖) atTop atTop := by
    intro ht hge
    have ht' : Tendsto (fun b : ℕ => ‖stdFullLayeredOscillatingSum4D 3 (b + 1) 3 maxK β‖ ^
        ((1 : ℝ) / ((b + 1 : ℕ) : ℝ))) atTop (𝓝 M) := by
      simpa only [hnorm_succ] using ht
    have hge' : ∀ᶠ b in atTop, (3 : ℝ) ^ b ≤ ‖stdFullLayeredOscillatingSum4D 3 b 3 maxK β‖ := by
      filter_upwards [hge, eventually_ge_atTop 1] with b hb hb1
      rwa [hnorm_eq b hb1]
    exact ⟨ht', hge', tendsto_atTop_of_eventually_ge_pow
      (f := fun b => stdFullLayeredOscillatingSum4D 3 b 3 maxK β) (by norm_num) hge'⟩
  have hns_empty : ‖evalPolyC7 (fullOfPoly7 polyEmpty3) z‖ ^ 2 =
      169 + 624 * Real.cos θ + 888 * Real.cos θ ^ 2 + 576 * Real.cos θ ^ 3 +
        144 * Real.cos θ ^ 4 := by
    rw [norm_sq_evalPolyC7_eq]; simp only [evalPolyR7, normSqCosCoeffs7, fullOfPoly7, subPoly7,
      polyEmpty3]; push_cast; ring
  have hns_M1 : ‖evalPolyC7 (fullOfPoly7 polyM1_3) z‖ ^ 2 =
      145 + 416 * Real.cos θ + 400 * Real.cos θ ^ 2 + 128 * Real.cos θ ^ 3 := by
    rw [norm_sq_evalPolyC7_eq]; simp only [evalPolyR7, normSqCosCoeffs7, fullOfPoly7, subPoly7,
      polyM1_3]; push_cast; ring
  have hns_M2 : ‖evalPolyC7 (fullOfPoly7 polyM2_3) z‖ ^ 2 =
      109 + 220 * Real.cos θ + 112 * Real.cos θ ^ 2 := by
    rw [norm_sq_evalPolyC7_eq]; simp only [evalPolyR7, normSqCosCoeffs7, fullOfPoly7, subPoly7,
      polyM2_3]; push_cast; ring
  have hns_M3 : ‖evalPolyC7 (fullOfPoly7 polyM3_3) z‖ ^ 2 = 72 + 72 * Real.cos θ := by
    rw [norm_sq_evalPolyC7_eq]; simp only [evalPolyR7, normSqCosCoeffs7, fullOfPoly7, subPoly7,
      polyM3_3]; push_cast; ring
  have h1z_ne_of_cos_ne : Real.cos θ ≠ -1 → 1 + z ≠ 0 := by
    intro hc h0
    apply hc
    have hsq : ‖1 + z‖ ^ 2 = 2 + 2 * Real.cos θ := norm_one_add_invPhase_sq θ
    rw [h0, norm_zero, zero_pow (by decide)] at hsq
    linarith only [hsq]
  have hM_max : M = max ‖evalPolyC7 (fullOfPoly7 polyEmpty3) z‖
      (max ‖evalPolyC7 (fullOfPoly7 polyM1_3) z‖
        (max ‖evalPolyC7 (fullOfPoly7 polyM2_3) z‖
          (max ‖evalPolyC7 (fullOfPoly7 polyM3_3) z‖
            ‖evalPolyC7 (fullOfPoly7 polyC6_3) z‖))) := by
    rw [hMspec.1, hev.1, hev.2.1, hev.2.2.1, hev.2.2.2.1, hc6n]
  have hle_M : ∀ p : Poly7,
      p ∈ [polyEmpty3, polyM1_3, polyM2_3, polyM3_3, polyC6_3] →
      ‖evalPolyC7 (fullOfPoly7 p) z‖ ≤ M := by
    intro p hp
    rw [hM_max]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    · exact le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    · exact le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hnon18_lt : ∀ p ∈ nonFullList18, ‖evalPolyC7 (fullOfPoly7 p) z‖ < M := fun p hp => by
    rw [hM_max]; exact norm_full_nonwinner_lt p hp θ
  have hwin_empty :
      (∀ p ∈ [polyM1_3, polyM2_3, polyM3_3, polyC6_3], ‖evalPolyC7 (fullOfPoly7 p) z‖ < M) →
      ‖evalPolyC7 (fullOfPoly7 polyEmpty3) z‖ = M →
      Tendsto (fun b : ℕ => ‖stdFullLayeredOscillatingSum4D 3 (b + 1) 3 maxK β‖ ^
          ((1 : ℝ) / ((b + 1 : ℕ) : ℝ))) atTop (𝓝 M) ∧
      (∀ᶠ b in atTop, (3 : ℝ) ^ b ≤ ‖stdFullLayeredOscillatingSum4D 3 b 3 maxK β‖) ∧
      Tendsto (fun b : ℕ => ‖stdFullLayeredOscillatingSum4D 3 b 3 maxK β‖) atTop atTop := by
    intro hstrict hEq
    let W := (A ×ˢ A).powerset.filter fun D =>
      indepCoeffs3 (graphToRows3 D).1 (graphToRows3 D).2.1 (graphToRows3 D).2.2 = polyEmpty3
    have hw_mem : rowsToGraph3 0 0 0 ∈ W := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      have hgr : graphToRows3 (rowsToGraph3 0 0 0) = (0, 0, 0) := by decide
      rw [hgr]; decide
    have hdom := dominant_winner_class_asymptotics_three_three P θ W
      (Finset.filter_subset _ _) ⟨rowsToGraph3 0 0 0, hw_mem⟩ 0
      (fun D hD => (winner_class_card_and_J D z).1 (Finset.mem_filter.mp hD).2)
      (evalPolyC7 (fullOfPoly7 polyEmpty3) z)
      (fun D hD => by
        dsimp only [P]
        have hDr := (rowsToGraph3_graphToRows3 D).symm
        rw [hDr, fullBipartiteIndepPoly_rowsToGraph3_eq, (Finset.mem_filter.mp hD).2])
      hM1 hEq 1 (fun D hD e he => by
        have h0 := (winner_class_card_and_J D z).1 (Finset.mem_filter.mp hD).2
        rw [Finset.card_eq_zero.mp h0] at he; exact (Finset.notMem_empty e he).elim)
      (fun h => by omega)
      (fun D hDpow hDnW => by
        let r := graphToRows3 D
        have hDr : D = rowsToGraph3 r.1 r.2.1 r.2.2 := (rowsToGraph3_graphToRows3 D).symm
        have hPD : P D = evalPolyC7 (fullOfPoly7 (indepCoeffs3 r.1 r.2.1 r.2.2)) z := by
          dsimp only [P]; rw [hDr, fullBipartiteIndepPoly_rowsToGraph3_eq]
        rw [hPD]
        have hne : indepCoeffs3 r.1 r.2.1 r.2.2 ≠ polyEmpty3 := fun heq =>
          hDnW (Finset.mem_filter.mpr ⟨hDpow, heq⟩)
        have hmem := indepCoeffs3_mem_all23 r.1 r.2.1 r.2.2
        simp only [List.mem_cons] at hmem
        left
        rcases hmem with h | h | h | h | h | h
        · exact absurd h hne
        · rw [h]; exact hstrict polyM1_3 (by simp)
        · rw [h]; exact hstrict polyM2_3 (by simp)
        · rw [h]; exact hstrict polyM3_3 (by simp)
        · rw [h]; exact hstrict polyC6_3 (by simp)
        · exact hnon18_lt _ h)
      (fun _ h => by omega)
    have h3ltM : (3 : ℝ) < M := by
      have hc6lt := hstrict polyC6_3 (by simp)
      linarith only [hc6lt, hc6n]
    exact hwrap hdom.1 (eventually_ge_pow_of_tendsto_rpow_inv
      (f := fun b => bd4FullLayeredExpansion A A b θ) (by norm_num) h3ltM hdom.1)
  by_cases h8 : phaseOfAngle θ ^ 8 = 1
  · have hrt2_lo : (141 / 100 : ℝ) < Real.sqrt 2 := by
      have h := Real.sqrt_lt_sqrt (by norm_num) (show ((141 / 100 : ℝ) ^ 2) < 2 by norm_num)
      rwa [Real.sqrt_sq (by norm_num)] at h
    have hrt2_hi : Real.sqrt 2 < (142 / 100 : ℝ) := by
      have h := Real.sqrt_lt_sqrt (by norm_num) (show (2 : ℝ) < (142 / 100 : ℝ) ^ 2 by norm_num)
      rwa [Real.sqrt_sq (by norm_num)] at h
    have hlt_sq : ∀ p q : Poly7,
        ‖evalPolyC7 (fullOfPoly7 p) z‖ ^ 2 < ‖evalPolyC7 (fullOfPoly7 q) z‖ ^ 2 →
        ‖evalPolyC7 (fullOfPoly7 p) z‖ < ‖evalPolyC7 (fullOfPoly7 q) z‖ := fun p q h => by
      have h1 : 0 ≤ ‖evalPolyC7 (fullOfPoly7 p) z‖ := norm_nonneg _
      have h2 : 0 ≤ ‖evalPolyC7 (fullOfPoly7 q) z‖ := norm_nonneg _
      nlinarith only [h, h1, h2]
    rcases cos_cases_of_pow_eight_eq_one h8 with hcos | hcos | hcos | hcos | hcos
    · rw [hcos] at hns_empty hns_M1 hns_M2 hns_M3
      have hlt1 : ‖evalPolyC7 (fullOfPoly7 polyM1_3) z‖ < ‖evalPolyC7 (fullOfPoly7 polyEmpty3) z‖ :=
        hlt_sq _ _ (by linarith only [hns_empty, hns_M1])
      have hlt2 : ‖evalPolyC7 (fullOfPoly7 polyM2_3) z‖ < ‖evalPolyC7 (fullOfPoly7 polyEmpty3) z‖ :=
        hlt_sq _ _ (by linarith only [hns_empty, hns_M2])
      have hlt3 : ‖evalPolyC7 (fullOfPoly7 polyM3_3) z‖ < ‖evalPolyC7 (fullOfPoly7 polyEmpty3) z‖ :=
        hlt_sq _ _ (by linarith only [hns_empty, hns_M3])
      have hlt6 : ‖evalPolyC7 (fullOfPoly7 polyC6_3) z‖ < ‖evalPolyC7 (fullOfPoly7 polyEmpty3) z‖ :=
        hlt_sq _ _ (by rw [hc6n]; linarith only [hns_empty])
      have hEq : ‖evalPolyC7 (fullOfPoly7 polyEmpty3) z‖ = M := by
        rw [hM_max, max_eq_left (max_le (le_of_lt hlt1)
          (max_le (le_of_lt hlt2) (max_le (le_of_lt hlt3) (le_of_lt hlt6))))]
      exact hwin_empty (fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · linarith only [hlt1, hEq]
        · linarith only [hlt2, hEq]
        · linarith only [hlt3, hEq]
        · linarith only [hlt6, hEq]) hEq
    · rw [hcos] at hns_empty hns_M1 hns_M2 hns_M3
      have hlt0 : ‖evalPolyC7 (fullOfPoly7 polyEmpty3) z‖ < ‖evalPolyC7 (fullOfPoly7 polyC6_3) z‖ :=
        hlt_sq _ _ (by rw [hc6n]; linarith only [hns_empty])
      have hlt1 : ‖evalPolyC7 (fullOfPoly7 polyM1_3) z‖ < ‖evalPolyC7 (fullOfPoly7 polyC6_3) z‖ :=
        hlt_sq _ _ (by rw [hc6n]; linarith only [hns_M1])
      have hlt2 : ‖evalPolyC7 (fullOfPoly7 polyM2_3) z‖ < ‖evalPolyC7 (fullOfPoly7 polyC6_3) z‖ :=
        hlt_sq _ _ (by rw [hc6n]; linarith only [hns_M2])
      have hlt3 : ‖evalPolyC7 (fullOfPoly7 polyM3_3) z‖ < ‖evalPolyC7 (fullOfPoly7 polyC6_3) z‖ :=
        hlt_sq _ _ (by rw [hc6n]; linarith only [hns_M3])
      have hEq : ‖evalPolyC7 (fullOfPoly7 polyC6_3) z‖ = M := by
        rw [hM_max, max_eq_right (le_of_lt hlt3), max_eq_right (le_of_lt hlt2),
          max_eq_right (le_of_lt hlt1), max_eq_right (le_of_lt hlt0)]
      let W := (A ×ˢ A).powerset.filter fun D =>
        indepCoeffs3 (graphToRows3 D).1 (graphToRows3 D).2.1 (graphToRows3 D).2.2 = polyC6_3
      have hw_mem : rowsToGraph3 6 5 3 ∈ W := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
        have hgr : graphToRows3 (rowsToGraph3 6 5 3) = (6, 5, 3) := by decide
        rw [hgr]; decide
      have hdom := dominant_winner_class_asymptotics_three_three P θ W
        (Finset.filter_subset _ _) ⟨rowsToGraph3 6 5 3, hw_mem⟩ 6
        (fun D hD => (winner_class_card_and_J D z).2.2.2.2 (Finset.mem_filter.mp hD).2 |>.1)
        (evalPolyC7 (fullOfPoly7 polyC6_3) z)
        (fun D hD => by
          dsimp only [P]
          have hDr := (rowsToGraph3_graphToRows3 D).symm
          rw [hDr, fullBipartiteIndepPoly_rowsToGraph3_eq, (Finset.mem_filter.mp hD).2])
        hM1 hEq (z ^ 2 * (1 + 2 * z))
        (fun D hD e he => (winner_class_card_and_J D z).2.2.2.2 (Finset.mem_filter.mp hD).2 |>.2 e he)
        (fun _ => mul_ne_zero (pow_ne_zero 2 hzne) h12_ne)
        (fun D hDpow hDnW => by
          let r := graphToRows3 D
          have hDr : D = rowsToGraph3 r.1 r.2.1 r.2.2 := (rowsToGraph3_graphToRows3 D).symm
          have hPD : P D = evalPolyC7 (fullOfPoly7 (indepCoeffs3 r.1 r.2.1 r.2.2)) z := by
            dsimp only [P]; rw [hDr, fullBipartiteIndepPoly_rowsToGraph3_eq]
          rw [hPD]
          have hne : indepCoeffs3 r.1 r.2.1 r.2.2 ≠ polyC6_3 := fun heq =>
            hDnW (Finset.mem_filter.mpr ⟨hDpow, heq⟩)
          have hmem := indepCoeffs3_mem_all23 r.1 r.2.1 r.2.2
          simp only [List.mem_cons] at hmem
          left
          rcases hmem with h | h | h | h | h | h
          · rw [h, ← hEq]; exact hlt0
          · rw [h, ← hEq]; exact hlt1
          · rw [h, ← hEq]; exact hlt2
          · rw [h, ← hEq]; exact hlt3
          · exact absurd h hne
          · exact hnon18_lt _ h)
        (fun h8' _ => bd4Delta_one_ne_zero_of_pow_eight_eq_one_of_cos_ne_one h8' (by linarith only [hcos]))
      exact hwrap hdom.1 (by
        filter_upwards [hdom.2.1 (by omega)] with b hb
        exact (pow_le_pow_left₀ (by norm_num) hM3 b).trans hb)
    · rw [hcos] at hns_empty hns_M1 hns_M2 hns_M3
      have hlt1 : ‖evalPolyC7 (fullOfPoly7 polyM1_3) z‖ < ‖evalPolyC7 (fullOfPoly7 polyEmpty3) z‖ :=
        hlt_sq _ _ (by linarith only [hns_empty, hns_M1])
      have hlt2 : ‖evalPolyC7 (fullOfPoly7 polyM2_3) z‖ < ‖evalPolyC7 (fullOfPoly7 polyEmpty3) z‖ :=
        hlt_sq _ _ (by linarith only [hns_empty, hns_M2])
      have hlt3 : ‖evalPolyC7 (fullOfPoly7 polyM3_3) z‖ < ‖evalPolyC7 (fullOfPoly7 polyEmpty3) z‖ :=
        hlt_sq _ _ (by linarith only [hns_empty, hns_M3])
      have hlt6 : ‖evalPolyC7 (fullOfPoly7 polyC6_3) z‖ < ‖evalPolyC7 (fullOfPoly7 polyEmpty3) z‖ :=
        hlt_sq _ _ (by rw [hc6n]; linarith only [hns_empty])
      have hEq : ‖evalPolyC7 (fullOfPoly7 polyEmpty3) z‖ = M := by
        rw [hM_max, max_eq_left (max_le (le_of_lt hlt1)
          (max_le (le_of_lt hlt2) (max_le (le_of_lt hlt3) (le_of_lt hlt6))))]
      exact hwin_empty (fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · linarith only [hlt1, hEq]
        · linarith only [hlt2, hEq]
        · linarith only [hlt3, hEq]
        · linarith only [hlt6, hEq]) hEq
    · have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hcb2 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
        calc Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
          _ = 2 * Real.sqrt 2 := by rw [hsq2]
      have hqd2 : Real.sqrt 2 ^ 4 = 4 := by
        calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
          _ = 4 := by rw [hsq2]; norm_num
      rw [hcos] at hns_empty hns_M1 hns_M2 hns_M3
      ring_nf at hns_empty hns_M1 hns_M2 hns_M3
      simp only [hsq2, hcb2, hqd2] at hns_empty hns_M1 hns_M2 hns_M3
      have hlt1 : ‖evalPolyC7 (fullOfPoly7 polyM1_3) z‖ < ‖evalPolyC7 (fullOfPoly7 polyEmpty3) z‖ :=
        hlt_sq _ _ (by linarith only [hns_empty, hns_M1, hrt2_lo, hrt2_hi])
      have hlt2 : ‖evalPolyC7 (fullOfPoly7 polyM2_3) z‖ < ‖evalPolyC7 (fullOfPoly7 polyEmpty3) z‖ :=
        hlt_sq _ _ (by linarith only [hns_empty, hns_M2, hrt2_lo, hrt2_hi])
      have hlt3 : ‖evalPolyC7 (fullOfPoly7 polyM3_3) z‖ < ‖evalPolyC7 (fullOfPoly7 polyEmpty3) z‖ :=
        hlt_sq _ _ (by linarith only [hns_empty, hns_M3, hrt2_lo, hrt2_hi])
      have hlt6 : ‖evalPolyC7 (fullOfPoly7 polyC6_3) z‖ < ‖evalPolyC7 (fullOfPoly7 polyEmpty3) z‖ :=
        hlt_sq _ _ (by rw [hc6n]; linarith only [hns_empty, hrt2_lo, hrt2_hi])
      have hEq : ‖evalPolyC7 (fullOfPoly7 polyEmpty3) z‖ = M := by
        rw [hM_max, max_eq_left (max_le (le_of_lt hlt1)
          (max_le (le_of_lt hlt2) (max_le (le_of_lt hlt3) (le_of_lt hlt6))))]
      exact hwin_empty (fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · linarith only [hlt1, hEq]
        · linarith only [hlt2, hEq]
        · linarith only [hlt3, hEq]
        · linarith only [hlt6, hEq]) hEq
    · have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hcb2 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
        calc Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
          _ = 2 * Real.sqrt 2 := by rw [hsq2]
      have hqd2 : Real.sqrt 2 ^ 4 = 4 := by
        calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
          _ = 4 := by rw [hsq2]; norm_num
      rw [hcos] at hns_empty hns_M1 hns_M2 hns_M3
      ring_nf at hns_empty hns_M1 hns_M2 hns_M3
      simp only [hsq2, hcb2, hqd2] at hns_empty hns_M1 hns_M2 hns_M3
      have hlt0 : ‖evalPolyC7 (fullOfPoly7 polyEmpty3) z‖ < ‖evalPolyC7 (fullOfPoly7 polyM3_3) z‖ :=
        hlt_sq _ _ (by linarith only [hns_empty, hns_M3, hrt2_lo, hrt2_hi])
      have hlt1 : ‖evalPolyC7 (fullOfPoly7 polyM1_3) z‖ < ‖evalPolyC7 (fullOfPoly7 polyM3_3) z‖ :=
        hlt_sq _ _ (by linarith only [hns_M1, hns_M3, hrt2_lo, hrt2_hi])
      have hlt2 : ‖evalPolyC7 (fullOfPoly7 polyM2_3) z‖ < ‖evalPolyC7 (fullOfPoly7 polyM3_3) z‖ :=
        hlt_sq _ _ (by linarith only [hns_M2, hns_M3, hrt2_lo, hrt2_hi])
      have hlt6 : ‖evalPolyC7 (fullOfPoly7 polyC6_3) z‖ < ‖evalPolyC7 (fullOfPoly7 polyM3_3) z‖ :=
        hlt_sq _ _ (by rw [hc6n]; linarith only [hns_M3, hrt2_lo, hrt2_hi])
      have hEq : ‖evalPolyC7 (fullOfPoly7 polyM3_3) z‖ = M := by
        rw [hM_max, max_eq_left (le_of_lt hlt6), max_eq_right (le_of_lt hlt2),
          max_eq_right (le_of_lt hlt1), max_eq_right (le_of_lt hlt0)]
      let W := (A ×ˢ A).powerset.filter fun D =>
        indepCoeffs3 (graphToRows3 D).1 (graphToRows3 D).2.1 (graphToRows3 D).2.2 = polyM3_3
      have hw_mem : rowsToGraph3 1 2 4 ∈ W := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
        have hgr : graphToRows3 (rowsToGraph3 1 2 4) = (1, 2, 4) := by decide
        rw [hgr]; decide
      have hdom := dominant_winner_class_asymptotics_three_three P θ W
        (Finset.filter_subset _ _) ⟨rowsToGraph3 1 2 4, hw_mem⟩ 3
        (fun D hD => (winner_class_card_and_J D z).2.2.2.1 (Finset.mem_filter.mp hD).2 |>.1)
        (evalPolyC7 (fullOfPoly7 polyM3_3) z)
        (fun D hD => by
          dsimp only [P]
          have hDr := (rowsToGraph3_graphToRows3 D).symm
          rw [hDr, fullBipartiteIndepPoly_rowsToGraph3_eq, (Finset.mem_filter.mp hD).2])
        hM1 hEq (z ^ 2 * (1 + 2 * z) ^ 2)
        (fun D hD e he => (winner_class_card_and_J D z).2.2.2.1 (Finset.mem_filter.mp hD).2 |>.2 e he)
        (fun _ => mul_ne_zero (pow_ne_zero 2 hzne) (pow_ne_zero 2 h12_ne))
        (fun D hDpow hDnW => by
          let r := graphToRows3 D
          have hDr : D = rowsToGraph3 r.1 r.2.1 r.2.2 := (rowsToGraph3_graphToRows3 D).symm
          have hPD : P D = evalPolyC7 (fullOfPoly7 (indepCoeffs3 r.1 r.2.1 r.2.2)) z := by
            dsimp only [P]; rw [hDr, fullBipartiteIndepPoly_rowsToGraph3_eq]
          rw [hPD]
          have hne : indepCoeffs3 r.1 r.2.1 r.2.2 ≠ polyM3_3 := fun heq =>
            hDnW (Finset.mem_filter.mpr ⟨hDpow, heq⟩)
          have hmem := indepCoeffs3_mem_all23 r.1 r.2.1 r.2.2
          simp only [List.mem_cons] at hmem
          left
          rcases hmem with h | h | h | h | h | h
          · rw [h, ← hEq]; exact hlt0
          · rw [h, ← hEq]; exact hlt1
          · rw [h, ← hEq]; exact hlt2
          · exact absurd h hne
          · rw [h, ← hEq]; exact hlt6
          · exact hnon18_lt _ h)
        (fun h8' _ => bd4Delta_one_ne_zero_of_pow_eight_eq_one_of_cos_ne_one h8'
          (by linarith only [hcos, hrt2_lo]))
      exact hwrap hdom.1 (by
        filter_upwards [hdom.2.1 (by omega)] with b hb
        exact (pow_le_pow_left₀ (by norm_num) hM3 b).trans hb)
  · by_cases hC6 : ‖evalPolyC7 (fullOfPoly7 polyC6_3) z‖ = M
    · let W := (A ×ˢ A).powerset.filter fun D =>
        indepCoeffs3 (graphToRows3 D).1 (graphToRows3 D).2.1 (graphToRows3 D).2.2 = polyC6_3
      have hw_mem : rowsToGraph3 6 5 3 ∈ W := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
        have hgr : graphToRows3 (rowsToGraph3 6 5 3) = (6, 5, 3) := by decide
        rw [hgr]; decide
      have hdom := dominant_winner_class_asymptotics_three_three P θ W
        (Finset.filter_subset _ _) ⟨rowsToGraph3 6 5 3, hw_mem⟩ 6
        (fun D hD => (winner_class_card_and_J D z).2.2.2.2 (Finset.mem_filter.mp hD).2 |>.1)
        (evalPolyC7 (fullOfPoly7 polyC6_3) z)
        (fun D hD => by
          dsimp only [P]
          have hDr := (rowsToGraph3_graphToRows3 D).symm
          rw [hDr, fullBipartiteIndepPoly_rowsToGraph3_eq, (Finset.mem_filter.mp hD).2])
        hM1 hC6 (z ^ 2 * (1 + 2 * z))
        (fun D hD e he => (winner_class_card_and_J D z).2.2.2.2 (Finset.mem_filter.mp hD).2 |>.2 e he)
        (fun _ => mul_ne_zero (pow_ne_zero 2 hzne) h12_ne)
        (fun D hDpow hDnW => by
          let r := graphToRows3 D
          have hDr : D = rowsToGraph3 r.1 r.2.1 r.2.2 := (rowsToGraph3_graphToRows3 D).symm
          have hPD : P D = evalPolyC7 (fullOfPoly7 (indepCoeffs3 r.1 r.2.1 r.2.2)) z := by
            dsimp only [P]; rw [hDr, fullBipartiteIndepPoly_rowsToGraph3_eq]
          rw [hPD]
          have hne : indepCoeffs3 r.1 r.2.1 r.2.2 ≠ polyC6_3 := fun heq =>
            hDnW (Finset.mem_filter.mpr ⟨hDpow, heq⟩)
          have hmem := indepCoeffs3_mem_all23 r.1 r.2.1 r.2.2
          simp only [List.mem_cons] at hmem
          rcases hmem with h | h | h | h | h | h
          · right; refine ⟨by rw [h]; exact hle_M polyEmpty3 (by simp),
              by rw [(winner_class_card_and_J D z).1 h]; omega, h8⟩
          · right; refine ⟨by rw [h]; exact hle_M polyM1_3 (by simp),
              by rw [(winner_class_card_and_J D z).2.1 h |>.1]; omega, h8⟩
          · right; refine ⟨by rw [h]; exact hle_M polyM2_3 (by simp),
              by rw [(winner_class_card_and_J D z).2.2.1 h |>.1]; omega, h8⟩
          · right; refine ⟨by rw [h]; exact hle_M polyM3_3 (by simp),
              by rw [(winner_class_card_and_J D z).2.2.2.1 h |>.1]; omega, h8⟩
          · exact absurd h hne
          · left; exact hnon18_lt _ h)
        (fun h8' _ => absurd h8' h8)
      exact hwrap hdom.1 (by
        filter_upwards [hdom.2.1 (by omega)] with b hb
        exact (pow_le_pow_left₀ (by norm_num) hM3 b).trans hb)
    · have hC6_lt : ‖evalPolyC7 (fullOfPoly7 polyC6_3) z‖ < M :=
        lt_of_le_of_ne (hle_M polyC6_3 (by simp)) hC6
      by_cases hM3_eq : ‖evalPolyC7 (fullOfPoly7 polyM3_3) z‖ = M
      · let W := (A ×ˢ A).powerset.filter fun D =>
          indepCoeffs3 (graphToRows3 D).1 (graphToRows3 D).2.1 (graphToRows3 D).2.2 = polyM3_3
        have hw_mem : rowsToGraph3 1 2 4 ∈ W := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
          have hgr : graphToRows3 (rowsToGraph3 1 2 4) = (1, 2, 4) := by decide
          rw [hgr]; decide
        have hdom := dominant_winner_class_asymptotics_three_three P θ W
          (Finset.filter_subset _ _) ⟨rowsToGraph3 1 2 4, hw_mem⟩ 3
          (fun D hD => (winner_class_card_and_J D z).2.2.2.1 (Finset.mem_filter.mp hD).2 |>.1)
          (evalPolyC7 (fullOfPoly7 polyM3_3) z)
          (fun D hD => by
            dsimp only [P]
            have hDr := (rowsToGraph3_graphToRows3 D).symm
            rw [hDr, fullBipartiteIndepPoly_rowsToGraph3_eq, (Finset.mem_filter.mp hD).2])
          hM1 hM3_eq (z ^ 2 * (1 + 2 * z) ^ 2)
          (fun D hD e he => (winner_class_card_and_J D z).2.2.2.1
            (Finset.mem_filter.mp hD).2 |>.2 e he)
          (fun _ => mul_ne_zero (pow_ne_zero 2 hzne) (pow_ne_zero 2 h12_ne))
          (fun D hDpow hDnW => by
            let r := graphToRows3 D
            have hDr : D = rowsToGraph3 r.1 r.2.1 r.2.2 := (rowsToGraph3_graphToRows3 D).symm
            have hPD : P D = evalPolyC7 (fullOfPoly7 (indepCoeffs3 r.1 r.2.1 r.2.2)) z := by
              dsimp only [P]; rw [hDr, fullBipartiteIndepPoly_rowsToGraph3_eq]
            rw [hPD]
            have hne : indepCoeffs3 r.1 r.2.1 r.2.2 ≠ polyM3_3 := fun heq =>
              hDnW (Finset.mem_filter.mpr ⟨hDpow, heq⟩)
            have hmem := indepCoeffs3_mem_all23 r.1 r.2.1 r.2.2
            simp only [List.mem_cons] at hmem
            rcases hmem with h | h | h | h | h | h
            · right; refine ⟨by rw [h]; exact hle_M polyEmpty3 (by simp),
                by rw [(winner_class_card_and_J D z).1 h]; omega, h8⟩
            · right; refine ⟨by rw [h]; exact hle_M polyM1_3 (by simp),
                by rw [(winner_class_card_and_J D z).2.1 h |>.1]; omega, h8⟩
            · right; refine ⟨by rw [h]; exact hle_M polyM2_3 (by simp),
                by rw [(winner_class_card_and_J D z).2.2.1 h |>.1]; omega, h8⟩
            · exact absurd h hne
            · left; rw [h]; exact hC6_lt
            · left; exact hnon18_lt _ h)
          (fun h8' _ => absurd h8' h8)
        exact hwrap hdom.1 (by
          filter_upwards [hdom.2.1 (by omega)] with b hb
          exact (pow_le_pow_left₀ (by norm_num) hM3 b).trans hb)
      · have hM3_lt : ‖evalPolyC7 (fullOfPoly7 polyM3_3) z‖ < M :=
          lt_of_le_of_ne (hle_M polyM3_3 (by simp)) hM3_eq
        by_cases hM2_eq : ‖evalPolyC7 (fullOfPoly7 polyM2_3) z‖ = M
        · have hcos_ne_m1 : Real.cos θ ≠ -1 := by
            intro hc
            rw [hc] at hns_M2
            have hM2sq : M ^ 2 = 1 := by rw [← hM2_eq]; linarith only [hns_M2]
            nlinarith only [hM2sq, hM3]
          have h1z_ne : 1 + z ≠ 0 := h1z_ne_of_cos_ne hcos_ne_m1
          let W := (A ×ˢ A).powerset.filter fun D =>
            indepCoeffs3 (graphToRows3 D).1 (graphToRows3 D).2.1 (graphToRows3 D).2.2 = polyM2_3
          have hw_mem : rowsToGraph3 2 1 0 ∈ W := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
            have hgr : graphToRows3 (rowsToGraph3 2 1 0) = (2, 1, 0) := by decide
            rw [hgr]; decide
          have hdom := dominant_winner_class_asymptotics_three_three P θ W
            (Finset.filter_subset _ _) ⟨rowsToGraph3 2 1 0, hw_mem⟩ 2
            (fun D hD => (winner_class_card_and_J D z).2.2.1 (Finset.mem_filter.mp hD).2 |>.1)
            (evalPolyC7 (fullOfPoly7 polyM2_3) z)
            (fun D hD => by
              dsimp only [P]
              have hDr := (rowsToGraph3_graphToRows3 D).symm
              rw [hDr, fullBipartiteIndepPoly_rowsToGraph3_eq, (Finset.mem_filter.mp hD).2])
            hM1 hM2_eq (z ^ 2 * (1 + z) ^ 2 * (1 + 2 * z))
            (fun D hD e he => (winner_class_card_and_J D z).2.2.1
              (Finset.mem_filter.mp hD).2 |>.2 e he)
            (fun _ => mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hzne) (pow_ne_zero 2 h1z_ne)) h12_ne)
            (fun D hDpow hDnW => by
              let r := graphToRows3 D
              have hDr : D = rowsToGraph3 r.1 r.2.1 r.2.2 := (rowsToGraph3_graphToRows3 D).symm
              have hPD : P D = evalPolyC7 (fullOfPoly7 (indepCoeffs3 r.1 r.2.1 r.2.2)) z := by
                dsimp only [P]; rw [hDr, fullBipartiteIndepPoly_rowsToGraph3_eq]
              rw [hPD]
              have hne : indepCoeffs3 r.1 r.2.1 r.2.2 ≠ polyM2_3 := fun heq =>
                hDnW (Finset.mem_filter.mpr ⟨hDpow, heq⟩)
              have hmem := indepCoeffs3_mem_all23 r.1 r.2.1 r.2.2
              simp only [List.mem_cons] at hmem
              rcases hmem with h | h | h | h | h | h
              · right; refine ⟨by rw [h]; exact hle_M polyEmpty3 (by simp),
                  by rw [(winner_class_card_and_J D z).1 h]; omega, h8⟩
              · right; refine ⟨by rw [h]; exact hle_M polyM1_3 (by simp),
                  by rw [(winner_class_card_and_J D z).2.1 h |>.1]; omega, h8⟩
              · exact absurd h hne
              · left; rw [h]; exact hM3_lt
              · left; rw [h]; exact hC6_lt
              · left; exact hnon18_lt _ h)
            (fun h8' _ => absurd h8' h8)
          exact hwrap hdom.1 (by
            filter_upwards [hdom.2.1 (by omega)] with b hb
            exact (pow_le_pow_left₀ (by norm_num) hM3 b).trans hb)
        · have hM2_lt : ‖evalPolyC7 (fullOfPoly7 polyM2_3) z‖ < M :=
            lt_of_le_of_ne (hle_M polyM2_3 (by simp)) hM2_eq
          by_cases hM1_eq : ‖evalPolyC7 (fullOfPoly7 polyM1_3) z‖ = M
          · have hcos_ne_m1 : Real.cos θ ≠ -1 := by
              intro hc
              rw [hc] at hns_M1
              have hM1sq : M ^ 2 = 1 := by rw [← hM1_eq]; linarith only [hns_M1]
              nlinarith only [hM1sq, hM3]
            have h1z_ne : 1 + z ≠ 0 := h1z_ne_of_cos_ne hcos_ne_m1
            let W := (A ×ˢ A).powerset.filter fun D =>
              indepCoeffs3 (graphToRows3 D).1 (graphToRows3 D).2.1 (graphToRows3 D).2.2 = polyM1_3
            have hw_mem : rowsToGraph3 1 0 0 ∈ W := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
              have hgr : graphToRows3 (rowsToGraph3 1 0 0) = (1, 0, 0) := by decide
              rw [hgr]; decide
            have hdom := dominant_winner_class_asymptotics_three_three P θ W
              (Finset.filter_subset _ _) ⟨rowsToGraph3 1 0 0, hw_mem⟩ 1
              (fun D hD => (winner_class_card_and_J D z).2.1 (Finset.mem_filter.mp hD).2 |>.1)
              (evalPolyC7 (fullOfPoly7 polyM1_3) z)
              (fun D hD => by
                dsimp only [P]
                have hDr := (rowsToGraph3_graphToRows3 D).symm
                rw [hDr, fullBipartiteIndepPoly_rowsToGraph3_eq, (Finset.mem_filter.mp hD).2])
              hM1 hM1_eq (z ^ 2 * (1 + z) ^ 4)
              (fun D hD e he => (winner_class_card_and_J D z).2.1
                (Finset.mem_filter.mp hD).2 |>.2 e he)
              (fun _ => mul_ne_zero (pow_ne_zero 2 hzne) (pow_ne_zero 4 h1z_ne))
              (fun D hDpow hDnW => by
                let r := graphToRows3 D
                have hDr : D = rowsToGraph3 r.1 r.2.1 r.2.2 := (rowsToGraph3_graphToRows3 D).symm
                have hPD : P D = evalPolyC7 (fullOfPoly7 (indepCoeffs3 r.1 r.2.1 r.2.2)) z := by
                  dsimp only [P]; rw [hDr, fullBipartiteIndepPoly_rowsToGraph3_eq]
                rw [hPD]
                have hne : indepCoeffs3 r.1 r.2.1 r.2.2 ≠ polyM1_3 := fun heq =>
                  hDnW (Finset.mem_filter.mpr ⟨hDpow, heq⟩)
                have hmem := indepCoeffs3_mem_all23 r.1 r.2.1 r.2.2
                simp only [List.mem_cons] at hmem
                rcases hmem with h | h | h | h | h | h
                · right; refine ⟨by rw [h]; exact hle_M polyEmpty3 (by simp),
                    by rw [(winner_class_card_and_J D z).1 h]; omega, h8⟩
                · exact absurd h hne
                · left; rw [h]; exact hM2_lt
                · left; rw [h]; exact hM3_lt
                · left; rw [h]; exact hC6_lt
                · left; exact hnon18_lt _ h)
              (fun h8' _ => absurd h8' h8)
            exact hwrap hdom.1 (by
              filter_upwards [hdom.2.1 (by omega)] with b hb
              exact (pow_le_pow_left₀ (by norm_num) hM3 b).trans hb)
          · have hM1_lt : ‖evalPolyC7 (fullOfPoly7 polyM1_3) z‖ < M :=
              lt_of_le_of_ne (hle_M polyM1_3 (by simp)) hM1_eq
            have hEq : ‖evalPolyC7 (fullOfPoly7 polyEmpty3) z‖ = M := by
              have hlt_rest : max ‖evalPolyC7 (fullOfPoly7 polyM1_3) z‖
                  (max ‖evalPolyC7 (fullOfPoly7 polyM2_3) z‖
                    (max ‖evalPolyC7 (fullOfPoly7 polyM3_3) z‖
                      ‖evalPolyC7 (fullOfPoly7 polyC6_3) z‖)) < M :=
                max_lt hM1_lt (max_lt hM2_lt (max_lt hM3_lt hC6_lt))
              have hge : M ≤ ‖evalPolyC7 (fullOfPoly7 polyEmpty3) z‖ := by
                by_contra hlt'
                have hlt'' : ‖evalPolyC7 (fullOfPoly7 polyEmpty3) z‖ < M := lt_of_not_ge hlt'
                have hmax_lt := max_lt hlt'' hlt_rest
                rw [← hM_max] at hmax_lt
                exact lt_irrefl M hmax_lt
              exact le_antisymm (hle_M polyEmpty3 (by simp)) hge
            exact hwin_empty (fun p hp => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl | rfl | rfl
              · exact hM1_lt
              · exact hM2_lt
              · exact hM3_lt
              · exact hC6_lt) hEq

private theorem norm_stdLayeredOscillatingSum4D_eq_expansion (a b c : ℕ)
    {maxK : ℕ} (hK : 3 ≤ maxK) (β : ℝ) :
    ‖stdLayeredOscillatingSum4D a b c maxK β‖ =
      ‖bd4LayeredExpansion (Finset.univ : Finset (Fin a)) (Finset.univ : Finset (Fin c))
        b (bd4CouplingAngle β)‖ := by
  rw [stdLayeredOscillatingSum4D_eq_indepPolyExpansion a b c hK β, norm_mul]
  have heq : Complex.I * (bd4CouplingAngle β : ℂ) * ((a + b + c : ℕ) : ℂ) =
      ((bd4CouplingAngle β * ((a + b + c : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq, Complex.norm_exp_ofReal_mul_I, one_mul]

private theorem norm_stdFullLayeredOscillatingSum4D_eq_expansion (a : ℕ) {b : ℕ} (hb : 1 ≤ b)
    (c : ℕ) {maxK : ℕ} (hK : 3 ≤ maxK) (β : ℝ) :
    ‖stdFullLayeredOscillatingSum4D a b c maxK β‖ =
      ‖bd4FullLayeredExpansion (Finset.univ : Finset (Fin a)) (Finset.univ : Finset (Fin c))
        b (bd4CouplingAngle β)‖ := by
  rw [stdFullLayeredOscillatingSum4D_eq_indepPolyExpansion a hb c hK β, norm_mul]
  have heq : Complex.I * (bd4CouplingAngle β : ℂ) * ((a + b + c : ℕ) : ℂ) =
      ((bd4CouplingAngle β * ((a + b + c : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq, Complex.norm_exp_ofReal_mul_I, one_mul]

private theorem bd4Expansion_three_three_cores :
    (∀ β : ℝ,
      Tendsto
        (fun b : ℕ =>
          ‖bd4LayeredExpansion (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3))
            (b + 1) (bd4CouplingAngle β)‖ ^ ((1 : ℝ) / ((b + 1 : ℕ) : ℝ)))
        atTop (𝓝 (stdBipartiteIndepMax 3 3 (bd4CouplingAngle β))) ∧
      (∀ᶠ b in atTop,
        (2 : ℝ) ^ b ≤
          ‖bd4LayeredExpansion (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3))
            b (bd4CouplingAngle β)‖) ∧
      Tendsto
        (fun b : ℕ =>
          ‖bd4LayeredExpansion (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3))
            b (bd4CouplingAngle β)‖)
        atTop atTop) ∧
    (∀ β : ℝ,
      Tendsto
        (fun b : ℕ =>
          ‖bd4FullLayeredExpansion (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3))
            (b + 1) (bd4CouplingAngle β)‖ ^ ((1 : ℝ) / ((b + 1 : ℕ) : ℝ)))
        atTop (𝓝 (stdFullBipartiteIndepMax 3 3 (bd4CouplingAngle β))) ∧
      (∀ᶠ b in atTop,
        (3 : ℝ) ^ b ≤
          ‖bd4FullLayeredExpansion (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3))
            b (bd4CouplingAngle β)‖) ∧
      Tendsto
        (fun b : ℕ =>
          ‖bd4FullLayeredExpansion (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3))
            b (bd4CouplingAngle β)‖)
        atTop atTop) := by
  refine ⟨fun β => ?_, fun β => ?_⟩
  · have hc := layered_three_three_core (by decide : 3 ≤ 3) β
    have hnorm : ∀ b, ‖stdLayeredOscillatingSum4D 3 b 3 3 β‖ =
        ‖bd4LayeredExpansion (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3))
          b (bd4CouplingAngle β)‖ :=
      fun b => norm_stdLayeredOscillatingSum4D_eq_expansion 3 b 3 (by decide) β
    exact ⟨by simpa only [hnorm] using hc.1, by simpa only [hnorm] using hc.2.1,
      by simpa only [hnorm] using hc.2.2⟩
  · have hc := full_three_three_core (by decide : 3 ≤ 3) β
    have hnorm : ∀ b, 1 ≤ b → ‖stdFullLayeredOscillatingSum4D 3 b 3 3 β‖ =
        ‖bd4FullLayeredExpansion (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3))
          b (bd4CouplingAngle β)‖ :=
      fun b hb => norm_stdFullLayeredOscillatingSum4D_eq_expansion 3 hb 3 (by decide) β
    have hnorm_succ : ∀ b, ‖stdFullLayeredOscillatingSum4D 3 (b + 1) 3 3 β‖ =
        ‖bd4FullLayeredExpansion (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3))
          (b + 1) (bd4CouplingAngle β)‖ :=
      fun b => hnorm (b + 1) (Nat.succ_pos b)
    refine ⟨by simpa only [hnorm_succ] using hc.1, ?_, ?_⟩
    · filter_upwards [hc.2.1, eventually_ge_atTop 1] with b hb hb1
      rwa [← hnorm b hb1]
    · refine hc.2.2.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with b hb1
      exact hnorm b hb1

theorem stdLayeredOscillatingSum4D_three_three_growth_rate
    {maxK : ℕ} (hK : 3 ≤ maxK) (β : ℝ) :
    Tendsto
      (fun b : ℕ =>
        ‖stdLayeredOscillatingSum4D 3 (b + 1) 3 maxK β‖ ^
          ((1 : ℝ) / ((b + 1 : ℕ) : ℝ)))
      atTop
      (𝓝 (stdBipartiteIndepMax 3 3 (bd4CouplingAngle β))) := by
  have hnorm : ∀ b, ‖stdLayeredOscillatingSum4D 3 b 3 maxK β‖ =
      ‖bd4LayeredExpansion (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3))
        b (bd4CouplingAngle β)‖ :=
    fun b => norm_stdLayeredOscillatingSum4D_eq_expansion 3 b 3 hK β
  simpa only [hnorm] using (bd4Expansion_three_three_cores.1 β).1

theorem stdLayeredOscillatingSum4D_three_three_eventually_ge_two_pow
    {maxK : ℕ} (hK : 3 ≤ maxK) (β : ℝ) :
    ∀ᶠ b in atTop, (2 : ℝ) ^ b ≤ ‖stdLayeredOscillatingSum4D 3 b 3 maxK β‖ := by
  have hnorm : ∀ b, ‖stdLayeredOscillatingSum4D 3 b 3 maxK β‖ =
      ‖bd4LayeredExpansion (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3))
        b (bd4CouplingAngle β)‖ :=
    fun b => norm_stdLayeredOscillatingSum4D_eq_expansion 3 b 3 hK β
  simpa only [hnorm] using (bd4Expansion_three_three_cores.1 β).2.1

theorem stdLayeredOscillatingSum4D_three_three_tendsto_atTop
    {maxK : ℕ} (hK : 3 ≤ maxK) (β : ℝ) :
    Tendsto (fun b : ℕ => ‖stdLayeredOscillatingSum4D 3 b 3 maxK β‖) atTop atTop := by
  have hnorm : ∀ b, ‖stdLayeredOscillatingSum4D 3 b 3 maxK β‖ =
      ‖bd4LayeredExpansion (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3))
        b (bd4CouplingAngle β)‖ :=
    fun b => norm_stdLayeredOscillatingSum4D_eq_expansion 3 b 3 hK β
  simpa only [hnorm] using (bd4Expansion_three_three_cores.1 β).2.2

theorem stdFullLayeredOscillatingSum4D_three_three_growth_rate
    {maxK : ℕ} (hK : 3 ≤ maxK) (β : ℝ) :
    Tendsto
      (fun b : ℕ =>
        ‖stdFullLayeredOscillatingSum4D 3 (b + 1) 3 maxK β‖ ^
          ((1 : ℝ) / ((b + 1 : ℕ) : ℝ)))
      atTop
      (𝓝 (stdFullBipartiteIndepMax 3 3 (bd4CouplingAngle β))) := by
  have hnorm : ∀ b, ‖stdFullLayeredOscillatingSum4D 3 (b + 1) 3 maxK β‖ =
      ‖bd4FullLayeredExpansion (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3))
        (b + 1) (bd4CouplingAngle β)‖ :=
    fun b => norm_stdFullLayeredOscillatingSum4D_eq_expansion 3 (Nat.succ_pos b) 3 hK β
  simpa only [hnorm] using (bd4Expansion_three_three_cores.2 β).1

theorem stdFullLayeredOscillatingSum4D_three_three_eventually_ge_three_pow
    {maxK : ℕ} (hK : 3 ≤ maxK) (β : ℝ) :
    ∀ᶠ b in atTop, (3 : ℝ) ^ b ≤ ‖stdFullLayeredOscillatingSum4D 3 b 3 maxK β‖ := by
  filter_upwards [(bd4Expansion_three_three_cores.2 β).2.1, eventually_ge_atTop 1] with b hb hb1
  rwa [norm_stdFullLayeredOscillatingSum4D_eq_expansion 3 hb1 3 hK β]

theorem stdFullLayeredOscillatingSum4D_three_three_tendsto_atTop
    {maxK : ℕ} (hK : 3 ≤ maxK) (β : ℝ) :
    Tendsto (fun b : ℕ => ‖stdFullLayeredOscillatingSum4D 3 b 3 maxK β‖) atTop atTop := by
  refine (bd4Expansion_three_three_cores.2 β).2.2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with b hb1
  exact (norm_stdFullLayeredOscillatingSum4D_eq_expansion 3 hb1 3 hK β).symm

theorem witness_window_and_pi_separation :
    (Real.sqrt 2 - 1) / 2 < Real.cos (bd4CouplingAngle (Real.pi * Real.sqrt 6 / 12)) ∧
    -(1 / 12 : ℝ) ≤ Real.cos (bd4CouplingAngle (Real.pi * Real.sqrt 6 / 8)) ∧
    Real.cos (bd4CouplingAngle (Real.pi * Real.sqrt 6 / 8)) ≤ (Real.sqrt 2 - 1) / 2 ∧
    ‖1 + 2 * invPhaseOfAngle (bd4CouplingAngle (Real.pi * Real.sqrt 6 / 8))‖ = Real.sqrt 5 ∧
    (∀ b : ℕ, 1 ≤ b →
      layeredPureLinkSum4D (stdBotLayer 3 b 3) (stdMidLayer 3 b 3) (stdTopLayer 3 b 3)
        (stdLayers_disjoint 3 b 3).1 (stdLayers_disjoint 3 b 3).2.1 (stdLayers_disjoint 3 b 3).2.2
        (Real.pi * Real.sqrt 6 / 4) = 0) ∧
    stdLayeredOscillatingSum4D 3 1 3 3 (Real.pi * Real.sqrt 6 / 4) = 0 ∧
    stdBipartiteIndepMax 3 3 (bd4CouplingAngle (Real.pi * Real.sqrt 6 / 4)) = 2 ∧
    stdFullBipartiteIndepMax 3 3 (bd4CouplingAngle (Real.pi * Real.sqrt 6 / 4)) = 3 ∧
    (∀ᶠ b in atTop,
      (2 : ℝ) ^ b ≤ ‖stdLayeredOscillatingSum4D 3 b 3 3 (Real.pi * Real.sqrt 6 / 4)‖) ∧
    (∀ᶠ b in atTop,
      (3 : ℝ) ^ b ≤ ‖stdFullLayeredOscillatingSum4D 3 b 3 3 (Real.pi * Real.sqrt 6 / 4)‖) := by
  have hsq6 : Real.sqrt 6 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hθ1 : bd4CouplingAngle (Real.pi * Real.sqrt 6 / 12) = Real.pi / 3 := by
    unfold bd4CouplingAngle TwoLayerSuppression.bdCoeff4
    field_simp [hsq6]; ring
  have hθ2 : bd4CouplingAngle (Real.pi * Real.sqrt 6 / 8) = Real.pi / 2 := by
    unfold bd4CouplingAngle TwoLayerSuppression.bdCoeff4
    field_simp [hsq6]; ring
  have hθ3 : bd4CouplingAngle (Real.pi * Real.sqrt 6 / 4) = Real.pi := bd4CouplingAngle_pi
  have hrt2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    have h := Real.sqrt_lt_sqrt (by norm_num) (show (1 : ℝ) ^ 2 < 2 by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hrt2_lt2 : Real.sqrt 2 < 2 := by
    have h := Real.sqrt_lt_sqrt (by norm_num) (show (2 : ℝ) < 2 ^ 2 by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    stdLayeredOscillatingSum4D_three_three_eventually_ge_two_pow (by decide) _,
    stdFullLayeredOscillatingSum4D_three_three_eventually_ge_three_pow (by decide) _⟩
  · rw [hθ1, Real.cos_pi_div_three]; linarith
  · rw [hθ2, Real.cos_pi_div_two]; norm_num
  · rw [hθ2, Real.cos_pi_div_two]; linarith
  · rw [hθ2]
    have hsq : ‖1 + 2 * invPhaseOfAngle (Real.pi / 2)‖ ^ 2 = 5 := by
      rw [invPhaseOfAngle_eq_cos_sub_sin, Real.cos_pi_div_two, Real.sin_pi_div_two,
        Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im,
        Complex.mul_im, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
      norm_num
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  · intro b hb
    rw [layeredPureLinkSum4D_eq, hθ3]
    have hexp : Complex.exp (-(Complex.I * (Real.pi : ℂ))) = -1 := by
      have := invPhaseOfAngle_pi
      simpa [invPhaseOfAngle] using this
    have hcard : (stdMidLayer 3 b 3).card * ((stdBotLayer 3 b 3).card + (stdTopLayer 3 b 3).card) ≠ 0 := by
      rw [(stdLayers_card 3 b 3).1, (stdLayers_card 3 b 3).2.1, (stdLayers_card 3 b 3).2.2.1]
      omega
    rw [hexp, add_neg_cancel, zero_pow hcard, mul_zero]
  · exact stdLayeredOscillatingSum4D_mid_one_pi 2 2 (by decide)
  · rw [hθ3, (stdBipartiteIndepMax_three_three_eq Real.pi).1, invPhaseOfAngle_pi]
    norm_num
  · rw [hθ3, (stdFullBipartiteIndepMax_three_three_eq Real.pi).1, invPhaseOfAngle_pi]
    norm_num

assert_no_sorry fullBipartiteIndepPoly_eq_sub
assert_no_sorry bipartiteIndepPoly_empty
assert_no_sorry fullBipartiteIndepPoly_crown
assert_no_sorry bipartiteIndepPoly_crown
assert_no_sorry norm_fullBipartiteIndepPoly_crown
assert_no_sorry bipartiteIndepPoly_blockCrown3Graph
assert_no_sorry norm_c6IndepPoly_ge_two
assert_no_sorry two_pow_le_stdBipartiteIndepMax_mul_three
assert_no_sorry layeredOscillatingSum4D_eq_indepPolyExpansion
assert_no_sorry fullLayeredOscillatingSum4D_eq_indepPolyExpansion
assert_no_sorry stdLayeredOscillatingSum4D_eq_indepPolyExpansion
assert_no_sorry stdFullLayeredOscillatingSum4D_eq_indepPolyExpansion
assert_no_sorry bd4ExpansionCoeff_top_eq
assert_no_sorry bd4ExpansionCoeff_of_pow_eight_eq_one
assert_no_sorry norm_stdLayeredOscillatingSum4D_le_maxIndepPoly
assert_no_sorry norm_stdFullLayeredOscillatingSum4D_le_maxIndepPoly
assert_no_sorry stdLayeredOscillatingSum4D_one_mid_one_eq
assert_no_sorry stdLayeredOscillatingSum4D_one_mid_one_pi
assert_no_sorry stdLayeredOscillatingSum4D_one_mid_one_growth_rate
assert_no_sorry stdLayeredOscillatingSum4D_two_mid_two_pi
assert_no_sorry witness_k1_k2_exact_pi
assert_no_sorry stdLayeredOscillatingSum4D_mid_one_pi
assert_no_sorry stdLayeredOscillatingSum4D_mid_two_pi
assert_no_sorry stdLayeredOscillatingSum4D_mid_three_pi
assert_no_sorry norm_bipartiteIndepPoly_lt_empty_of_cos_gt
assert_no_sorry stdLayeredOscillatingSum4D_growth_rate_pureLink_window
assert_no_sorry norm_bipartiteIndepPoly_le_matching_of_cos_mem
assert_no_sorry stdLayeredOscillatingSum4D_growth_rate_matching_window
assert_no_sorry stdBipartiteIndepMax_three_three_eq
assert_no_sorry stdFullBipartiteIndepMax_three_three_eq
assert_no_sorry stdLayeredOscillatingSum4D_three_three_growth_rate
assert_no_sorry stdLayeredOscillatingSum4D_three_three_eventually_ge_two_pow
assert_no_sorry stdLayeredOscillatingSum4D_three_three_tendsto_atTop
assert_no_sorry stdFullLayeredOscillatingSum4D_three_three_growth_rate
assert_no_sorry stdFullLayeredOscillatingSum4D_three_three_eventually_ge_three_pow
assert_no_sorry stdFullLayeredOscillatingSum4D_three_three_tendsto_atTop
assert_no_sorry witness_window_and_pi_separation

assert_pure_kernel bd4IntervalWeight
assert_pure_kernel phaseOfAngle
assert_pure_kernel invPhaseOfAngle
assert_pure_kernel bd4Delta
assert_pure_kernel IsBipartiteIndepSet
assert_pure_kernel bipartiteIndepPoly
assert_pure_kernel fullBipartiteIndepPoly
assert_pure_kernel maxBipartiteIndepNorm
assert_pure_kernel maxFullBipartiteIndepNorm
assert_pure_kernel activeTupleWeight
assert_pure_kernel bd4ExpansionCoeff
assert_pure_kernel bd4LayeredExpansion
assert_pure_kernel bd4FullLayeredExpansion
assert_pure_kernel stdFullLayeredOscillatingSum4D
assert_pure_kernel stdBipartiteIndepMax
assert_pure_kernel stdFullBipartiteIndepMax
assert_pure_kernel crownGraph
assert_pure_kernel blockCrown3Graph
assert_pure_kernel IsBipartiteMatching
assert_pure_kernel stdMatchingGraph
assert_pure_kernel fullBipartiteIndepPoly_eq_sub
assert_pure_kernel bipartiteIndepPoly_empty
assert_pure_kernel fullBipartiteIndepPoly_crown
assert_pure_kernel bipartiteIndepPoly_crown
assert_pure_kernel norm_fullBipartiteIndepPoly_crown
assert_pure_kernel bipartiteIndepPoly_blockCrown3Graph
assert_pure_kernel norm_c6IndepPoly_ge_two
assert_pure_kernel two_pow_le_stdBipartiteIndepMax_mul_three
assert_pure_kernel layeredOscillatingSum4D_eq_indepPolyExpansion
assert_pure_kernel fullLayeredOscillatingSum4D_eq_indepPolyExpansion
assert_pure_kernel stdLayeredOscillatingSum4D_eq_indepPolyExpansion
assert_pure_kernel stdFullLayeredOscillatingSum4D_eq_indepPolyExpansion
assert_pure_kernel bd4ExpansionCoeff_top_eq
assert_pure_kernel bd4ExpansionCoeff_of_pow_eight_eq_one
assert_pure_kernel norm_stdLayeredOscillatingSum4D_le_maxIndepPoly
assert_pure_kernel norm_stdFullLayeredOscillatingSum4D_le_maxIndepPoly
assert_pure_kernel stdLayeredOscillatingSum4D_one_mid_one_eq
assert_pure_kernel stdLayeredOscillatingSum4D_one_mid_one_pi
assert_pure_kernel stdLayeredOscillatingSum4D_one_mid_one_growth_rate
assert_pure_kernel stdLayeredOscillatingSum4D_two_mid_two_pi
assert_pure_kernel witness_k1_k2_exact_pi
assert_pure_kernel stdLayeredOscillatingSum4D_mid_one_pi
assert_pure_kernel stdLayeredOscillatingSum4D_mid_two_pi
assert_pure_kernel stdLayeredOscillatingSum4D_mid_three_pi
assert_pure_kernel norm_bipartiteIndepPoly_lt_empty_of_cos_gt
assert_pure_kernel stdLayeredOscillatingSum4D_growth_rate_pureLink_window
assert_pure_kernel norm_bipartiteIndepPoly_le_matching_of_cos_mem
assert_pure_kernel stdLayeredOscillatingSum4D_growth_rate_matching_window
assert_pure_kernel stdBipartiteIndepMax_three_three_eq
assert_pure_kernel stdFullBipartiteIndepMax_three_three_eq
assert_pure_kernel stdLayeredOscillatingSum4D_three_three_growth_rate
assert_pure_kernel stdLayeredOscillatingSum4D_three_three_eventually_ge_two_pow
assert_pure_kernel stdLayeredOscillatingSum4D_three_three_tendsto_atTop
assert_pure_kernel stdFullLayeredOscillatingSum4D_three_three_growth_rate
assert_pure_kernel stdFullLayeredOscillatingSum4D_three_three_eventually_ge_three_pow
assert_pure_kernel stdFullLayeredOscillatingSum4D_three_three_tendsto_atTop
assert_pure_kernel witness_window_and_pi_separation

assert_statement_coupled fullBipartiteIndepPoly_eq_sub
  [fullBipartiteIndepPoly, bipartiteIndepPoly]
assert_statement_coupled bipartiteIndepPoly_empty [bipartiteIndepPoly]
assert_statement_coupled fullBipartiteIndepPoly_crown [fullBipartiteIndepPoly, crownGraph]
assert_statement_coupled bipartiteIndepPoly_crown [bipartiteIndepPoly, crownGraph]
assert_statement_coupled norm_fullBipartiteIndepPoly_crown
  [fullBipartiteIndepPoly, crownGraph, invPhaseOfAngle]
assert_statement_coupled bipartiteIndepPoly_blockCrown3Graph
  [bipartiteIndepPoly, blockCrown3Graph]
assert_statement_coupled norm_c6IndepPoly_ge_two [invPhaseOfAngle]
assert_statement_coupled two_pow_le_stdBipartiteIndepMax_mul_three [stdBipartiteIndepMax]
assert_statement_coupled layeredOscillatingSum4D_eq_indepPolyExpansion
  [layeredOscillatingSum4D, bd4LayeredExpansion, bd4CouplingAngle]
assert_statement_coupled fullLayeredOscillatingSum4D_eq_indepPolyExpansion
  [fullLayeredOscillatingSum4D, bd4FullLayeredExpansion, bd4CouplingAngle]
assert_statement_coupled stdLayeredOscillatingSum4D_eq_indepPolyExpansion
  [stdLayeredOscillatingSum4D, bd4LayeredExpansion, bd4CouplingAngle]
assert_statement_coupled stdFullLayeredOscillatingSum4D_eq_indepPolyExpansion
  [stdFullLayeredOscillatingSum4D, bd4FullLayeredExpansion, bd4CouplingAngle]
assert_statement_coupled bd4ExpansionCoeff_top_eq
  [bd4ExpansionCoeff, bd4Delta, bipartiteIndepPoly, invPhaseOfAngle]
assert_statement_coupled bd4ExpansionCoeff_of_pow_eight_eq_one
  [phaseOfAngle, bd4ExpansionCoeff, bd4Delta, bipartiteIndepPoly, invPhaseOfAngle]
assert_statement_coupled norm_stdLayeredOscillatingSum4D_le_maxIndepPoly
  [stdLayeredOscillatingSum4D, stdBipartiteIndepMax, bd4CouplingAngle]
assert_statement_coupled norm_stdFullLayeredOscillatingSum4D_le_maxIndepPoly
  [stdFullLayeredOscillatingSum4D, stdFullBipartiteIndepMax, bd4CouplingAngle]
assert_statement_coupled stdLayeredOscillatingSum4D_one_mid_one_eq
  [stdLayeredOscillatingSum4D, invPhaseOfAngle, bd4Delta, bd4CouplingAngle]
assert_statement_coupled stdLayeredOscillatingSum4D_one_mid_one_pi
  [stdLayeredOscillatingSum4D, stdFullLayeredOscillatingSum4D]
assert_statement_coupled stdLayeredOscillatingSum4D_one_mid_one_growth_rate
  [stdLayeredOscillatingSum4D, invPhaseOfAngle, bd4CouplingAngle]
assert_statement_coupled stdLayeredOscillatingSum4D_two_mid_two_pi [stdLayeredOscillatingSum4D]
assert_statement_coupled witness_k1_k2_exact_pi
  [stdLayeredOscillatingSum4D, stdFullLayeredOscillatingSum4D]
assert_statement_coupled stdLayeredOscillatingSum4D_mid_one_pi [stdLayeredOscillatingSum4D]
assert_statement_coupled stdLayeredOscillatingSum4D_mid_two_pi [stdLayeredOscillatingSum4D]
assert_statement_coupled stdLayeredOscillatingSum4D_mid_three_pi [stdLayeredOscillatingSum4D]
assert_statement_coupled norm_bipartiteIndepPoly_lt_empty_of_cos_gt
  [bipartiteIndepPoly, invPhaseOfAngle]
assert_statement_coupled stdLayeredOscillatingSum4D_growth_rate_pureLink_window
  [stdLayeredOscillatingSum4D, bd4CouplingAngle]
assert_statement_coupled norm_bipartiteIndepPoly_le_matching_of_cos_mem
  [bipartiteIndepPoly, invPhaseOfAngle, IsBipartiteMatching]
assert_statement_coupled stdLayeredOscillatingSum4D_growth_rate_matching_window
  [stdLayeredOscillatingSum4D, invPhaseOfAngle, bd4CouplingAngle]
assert_statement_coupled stdBipartiteIndepMax_three_three_eq
  [stdBipartiteIndepMax, invPhaseOfAngle]
assert_statement_coupled stdFullBipartiteIndepMax_three_three_eq
  [stdFullBipartiteIndepMax, invPhaseOfAngle]
assert_statement_coupled stdLayeredOscillatingSum4D_three_three_growth_rate
  [stdLayeredOscillatingSum4D, stdBipartiteIndepMax, bd4CouplingAngle]
assert_statement_coupled stdLayeredOscillatingSum4D_three_three_eventually_ge_two_pow
  [stdLayeredOscillatingSum4D]
assert_statement_coupled stdLayeredOscillatingSum4D_three_three_tendsto_atTop
  [stdLayeredOscillatingSum4D]
assert_statement_coupled stdFullLayeredOscillatingSum4D_three_three_growth_rate
  [stdFullLayeredOscillatingSum4D, stdFullBipartiteIndepMax, bd4CouplingAngle]
assert_statement_coupled stdFullLayeredOscillatingSum4D_three_three_eventually_ge_three_pow
  [stdFullLayeredOscillatingSum4D]
assert_statement_coupled stdFullLayeredOscillatingSum4D_three_three_tendsto_atTop
  [stdFullLayeredOscillatingSum4D]
assert_statement_coupled witness_window_and_pi_separation
  [bd4CouplingAngle, invPhaseOfAngle, layeredPureLinkSum4D, stdLayeredOscillatingSum4D,
   stdBipartiteIndepMax, stdFullBipartiteIndepMax, stdFullLayeredOscillatingSum4D]

end PhysProof.Pregeometry.ThreeLayerIndepPolyLowerBound4D
