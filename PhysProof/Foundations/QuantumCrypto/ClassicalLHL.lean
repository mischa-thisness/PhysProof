import PhysProof.Foundations.QuantumCrypto.TwoUniversalHash
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Classical Leftover Hash Lemma — Pure-kernel H₂ collision-entropy extractor (arXiv:2610.30645). -/

noncomputable section

namespace PhysProof.Foundations.QuantumCrypto

open Finset BigOperators PhysProof.InformationTheory

def collisionProb {α : Type*} [Fintype α] (p : FinDist α) : ℝ :=
  ∑ x : α, (p.prob x) ^ 2

def tvDist {α : Type*} [Fintype α] (p q : FinDist α) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : α, |p.prob x - q.prob x|

theorem collisionProb_nonneg {α : Type*} [Fintype α] (p : FinDist α) :
    0 ≤ collisionProb p :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem tvDist_nonneg {α : Type*} [Fintype α] (p q : FinDist α) :
    0 ≤ tvDist p q :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem tvDist_symm {α : Type*} [Fintype α] (p q : FinDist α) :
    tvDist p q = tvDist q p := by
  unfold tvDist
  congr 1
  refine Finset.sum_congr rfl fun x _ => abs_sub_comm _ _

theorem tvDist_triangle {α : Type*} [Fintype α] (p q r : FinDist α) :
    tvDist p r ≤ tvDist p q + tvDist q r := by
  unfold tvDist
  have hsum : ∑ x : α, |p.prob x - r.prob x| ≤
      ∑ x : α, |p.prob x - q.prob x| + ∑ x : α, |q.prob x - r.prob x| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => abs_sub_le (p.prob x) (q.prob x) (r.prob x)
  linarith

def hashJoint {K X Y : Type*} [Fintype K] [Nonempty K] [Fintype X] [Fintype Y] [DecidableEq Y]
    (h : K → X → Y) (pX : FinDist X) : FinDist (K × Y) where
  prob ky :=
    (1 / (Fintype.card K : ℝ)) * ∑ x : X, if h ky.1 x = ky.2 then pX.prob x else 0
  nonneg ky := by
    apply mul_nonneg
    · positivity
    · exact Finset.sum_nonneg fun x _ => by split_ifs <;> [exact pX.nonneg x; exact le_rfl]
  sum_one := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ k : K,
        ∑ y : Y, (1 / (Fintype.card K : ℝ)) * ∑ x : X, (if h k x = y then pX.prob x else 0) =
          1 / (Fintype.card K : ℝ) := by
      intro k
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, pX.sum_one, mul_one]
    simp only [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hK : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := K)).ne'
    field_simp [hK]

theorem hashJoint_l2_sq_le {K X Y : Type*} [Fintype K] [Nonempty K] [Fintype X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {h : K → X → Y} (hu : IsTwoUniversal h) (pX : FinDist X) :
    ∑ ky : K × Y, ((hashJoint h pX).prob ky - (uniformDist (K × Y)).prob ky) ^ 2 ≤
      collisionProb pX / (Fintype.card K : ℝ) := by
  have hKpos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  have hYpos : (0 : ℝ) < (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos (α := Y)
  have hexpand :
      ∑ ky : K × Y, ((hashJoint h pX).prob ky - (uniformDist (K × Y)).prob ky) ^ 2 =
        (∑ ky : K × Y, ((hashJoint h pX).prob ky) ^ 2) -
          1 / ((Fintype.card K : ℝ) * (Fintype.card Y : ℝ)) := by
    have hunif : ∀ ky : K × Y,
        (uniformDist (K × Y)).prob ky = 1 / ((Fintype.card K : ℝ) * (Fintype.card Y : ℝ)) := by
      intro ky
      change 1 / (Fintype.card (K × Y) : ℝ) = 1 / ((Fintype.card K : ℝ) * (Fintype.card Y : ℝ))
      rw [Fintype.card_prod, Nat.cast_mul]
    have hterm : ∀ ky : K × Y,
        ((hashJoint h pX).prob ky - (uniformDist (K × Y)).prob ky) ^ 2 =
          ((hashJoint h pX).prob ky) ^ 2 -
            2 * (1 / ((Fintype.card K : ℝ) * (Fintype.card Y : ℝ))) * (hashJoint h pX).prob ky +
            (1 / ((Fintype.card K : ℝ) * (Fintype.card Y : ℝ))) ^ 2 := by
      intro ky
      rw [hunif ky]
      ring
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      (hashJoint h pX).sum_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      nsmul_eq_mul, Nat.cast_mul]
    field_simp [hKpos.ne', hYpos.ne']
    ring
  rw [hexpand]
  have hsq_eq :
      ∑ ky : K × Y, ((hashJoint h pX).prob ky) ^ 2 =
        (1 / (Fintype.card K : ℝ) ^ 2) *
          ∑ x₁ : X, ∑ x₂ : X,
            pX.prob x₁ * pX.prob x₂ *
              ((Finset.univ.filter (fun k : K => h k x₁ = h k x₂)).card : ℝ) := by
    rw [Fintype.sum_prod_type]
    have hstep1 : ∀ k : K,
        ∑ y : Y, ((hashJoint h pX).prob (k, y)) ^ 2 =
          (1 / (Fintype.card K : ℝ) ^ 2) *
            ∑ x₁ : X, ∑ x₂ : X, if h k x₁ = h k x₂ then pX.prob x₁ * pX.prob x₂ else 0 := by
      intro k
      have hsq_in : ∀ y : Y,
          ((hashJoint h pX).prob (k, y)) ^ 2 =
            (1 / (Fintype.card K : ℝ) ^ 2) *
              ∑ x₁ : X, ∑ x₂ : X,
                (if h k x₁ = y ∧ h k x₂ = y then pX.prob x₁ * pX.prob x₂ else 0) := by
        intro y
        change ((1 / (Fintype.card K : ℝ)) * ∑ x : X, if h k x = y then pX.prob x else 0) ^ 2 = _
        rw [mul_pow, one_div, inv_pow, ← one_div]
        congr 1
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₂ _ => ?_
        split_ifs <;> simp_all
      simp only [hsq_in, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      by_cases heq : h k x₁ = h k x₂
      · simp only [heq, ↓reduceIte]
        rw [Finset.sum_eq_single (h k x₂)]
        · simp
        · intro y _ hne
          simp [hne.symm]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      · simp only [heq, ↓reduceIte]
        refine Finset.sum_eq_zero fun y _ => ?_
        have hnot : ¬ (h k x₁ = y ∧ h k x₂ = y) := fun ⟨h1, h2⟩ => heq (h1.trans h2.symm)
        simp [hnot]
    simp only [hstep1, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hsq_eq]
  have hbound_inner :
      ∑ x₁ : X, ∑ x₂ : X,
          pX.prob x₁ * pX.prob x₂ *
            ((Finset.univ.filter (fun k : K => h k x₁ = h k x₂)).card : ℝ) ≤
        (Fintype.card K : ℝ) * collisionProb pX +
          ((Fintype.card K : ℝ) / (Fintype.card Y : ℝ)) := by
    have hterm : ∀ x₁ x₂ : X,
        pX.prob x₁ * pX.prob x₂ *
          ((Finset.univ.filter (fun k : K => h k x₁ = h k x₂)).card : ℝ) ≤
        (if x₁ = x₂ then (Fintype.card K : ℝ) * (pX.prob x₁) ^ 2 else 0) +
          ((Fintype.card K : ℝ) / (Fintype.card Y : ℝ)) * (pX.prob x₁ * pX.prob x₂) := by
      intro x₁ x₂
      by_cases heq : x₁ = x₂
      · subst heq
        simp only [↓reduceIte, Finset.filter_true, Finset.card_univ]
        have hnn : 0 ≤ ((Fintype.card K : ℝ) / (Fintype.card Y : ℝ)) * (pX.prob x₁ * pX.prob x₁) :=
          mul_nonneg (div_nonneg hKpos.le hYpos.le) (mul_nonneg (pX.nonneg x₁) (pX.nonneg x₁))
        nlinarith [sq (pX.prob x₁)]
      · simp only [heq, ↓reduceIte, zero_add]
        have hu_nat := hu x₁ x₂ heq
        have hu_real : ((Finset.univ.filter (fun k : K => h k x₁ = h k x₂)).card : ℝ) ≤
            (Fintype.card K : ℝ) / (Fintype.card Y : ℝ) := by
          rw [le_div_iff₀ hYpos]
          exact_mod_cast hu_nat
        have hp_nn : 0 ≤ pX.prob x₁ * pX.prob x₂ := mul_nonneg (pX.nonneg x₁) (pX.nonneg x₂)
        have := mul_le_mul_of_nonneg_left hu_real hp_nn
        linarith
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun x₁ _ =>
      Finset.sum_le_sum (s := Finset.univ) fun x₂ _ => hterm x₁ x₂
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      ← Finset.mul_sum, pX.sum_one, mul_one] at hsum
    simpa only [collisionProb] using hsum
  have hscaled :
      (1 / (Fintype.card K : ℝ) ^ 2) *
        ∑ x₁ : X, ∑ x₂ : X,
          pX.prob x₁ * pX.prob x₂ *
            ((Finset.univ.filter (fun k : K => h k x₁ = h k x₂)).card : ℝ) ≤
      (1 / (Fintype.card K : ℝ) ^ 2) *
        ((Fintype.card K : ℝ) * collisionProb pX +
          ((Fintype.card K : ℝ) / (Fintype.card Y : ℝ))) :=
    mul_le_mul_of_nonneg_left hbound_inner (by positivity)
  have hsimp :
      (1 / (Fintype.card K : ℝ) ^ 2) *
        ((Fintype.card K : ℝ) * collisionProb pX +
          ((Fintype.card K : ℝ) / (Fintype.card Y : ℝ))) -
      1 / ((Fintype.card K : ℝ) * (Fintype.card Y : ℝ)) =
      collisionProb pX / (Fintype.card K : ℝ) := by
    field_simp [hKpos.ne', hYpos.ne']
    ring
  linarith

theorem classical_leftover_hash_lemma {K X Y : Type*} [Fintype K] [Nonempty K] [Fintype X]
    [DecidableEq X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {h : K → X → Y} (hu : IsTwoUniversal h) (pX : FinDist X) :
    tvDist (hashJoint h pX) (uniformDist (K × Y)) ≤
      (1 / 2 : ℝ) * Real.sqrt ((Fintype.card Y : ℝ) * collisionProb pX) := by
  unfold tvDist
  have hKpos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  have hYpos : (0 : ℝ) < (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos (α := Y)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (K × Y)))
    (fun _ => (1 : ℝ)) (fun ky => |(hashJoint h pX).prob ky - (uniformDist (K × Y)).prob ky|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    nsmul_eq_mul, mul_one, Nat.cast_mul, sq_abs] at hcs
  have hl2 := hashJoint_l2_sq_le hu pX
  have hsq_le :
      (∑ ky : K × Y, |(hashJoint h pX).prob ky - (uniformDist (K × Y)).prob ky|) ^ 2 ≤
        (Fintype.card Y : ℝ) * collisionProb pX := by
    calc (∑ ky : K × Y, |(hashJoint h pX).prob ky - (uniformDist (K × Y)).prob ky|) ^ 2
      _ ≤ (Fintype.card K : ℝ) * (Fintype.card Y : ℝ) *
            ∑ ky : K × Y, ((hashJoint h pX).prob ky - (uniformDist (K × Y)).prob ky) ^ 2 := hcs
      _ ≤ (Fintype.card K : ℝ) * (Fintype.card Y : ℝ) *
            (collisionProb pX / (Fintype.card K : ℝ)) :=
          mul_le_mul_of_nonneg_left hl2 (by positivity)
      _ = (Fintype.card Y : ℝ) * collisionProb pX := by
          field_simp [hKpos.ne']
  have hrhs_nn : 0 ≤ Real.sqrt ((Fintype.card Y : ℝ) * collisionProb pX) := Real.sqrt_nonneg _
  have hprod_nn : 0 ≤ (Fintype.card Y : ℝ) * collisionProb pX :=
    mul_nonneg hYpos.le (collisionProb_nonneg pX)
  have hsq_eq : (Real.sqrt ((Fintype.card Y : ℝ) * collisionProb pX)) ^ 2 =
      (Fintype.card Y : ℝ) * collisionProb pX := Real.sq_sqrt hprod_nn
  have hle : ∑ ky : K × Y, |(hashJoint h pX).prob ky - (uniformDist (K × Y)).prob ky| ≤
      Real.sqrt ((Fintype.card Y : ℝ) * collisionProb pX) := by
    apply le_of_sq_le_sq _ hrhs_nn
    rw [hsq_eq]
    exact hsq_le
  linarith

assert_pure_kernel collisionProb_nonneg
assert_pure_kernel tvDist_nonneg
assert_pure_kernel tvDist_symm
assert_pure_kernel tvDist_triangle
assert_pure_kernel hashJoint_l2_sq_le
assert_pure_kernel classical_leftover_hash_lemma

end PhysProof.Foundations.QuantumCrypto
