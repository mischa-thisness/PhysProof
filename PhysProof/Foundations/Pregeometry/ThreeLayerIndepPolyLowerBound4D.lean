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

theorem fullBipartiteIndepPoly_eq_sub {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (A : Finset α) (C : Finset γ) (D : Finset (α × γ)) (z : ℂ) :
    fullBipartiteIndepPoly A C D z =
      bipartiteIndepPoly A C D z - ((1 + z) ^ A.card + (1 + z) ^ C.card - 1) := by
  sorry

theorem bipartiteIndepPoly_empty {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (A : Finset α) (C : Finset γ) (z : ℂ) :
    bipartiteIndepPoly A C ∅ z = (1 + z) ^ (A.card + C.card) := by
  sorry

theorem bipartiteIndepPoly_crown (n : ℕ) (z : ℂ) :
    bipartiteIndepPoly (Finset.univ : Finset (Fin n)) (Finset.univ : Finset (Fin n))
      (crownGraph n) z =
      2 * (1 + z) ^ n - 1 + (n : ℂ) * z ^ 2 := by
  sorry

theorem fullBipartiteIndepPoly_crown (n : ℕ) (z : ℂ) :
    fullBipartiteIndepPoly (Finset.univ : Finset (Fin n)) (Finset.univ : Finset (Fin n))
      (crownGraph n) z = (n : ℂ) * z ^ 2 := by
  sorry

theorem norm_fullBipartiteIndepPoly_crown (n : ℕ) (θ : ℝ) :
    ‖fullBipartiteIndepPoly (Finset.univ : Finset (Fin n)) (Finset.univ : Finset (Fin n))
      (crownGraph n) (invPhaseOfAngle θ)‖ = (n : ℝ) ∧
    (n : ℝ) ≤ stdFullBipartiteIndepMax n n θ := by
  sorry

theorem bipartiteIndepPoly_blockCrown3Graph (m : ℕ) (z : ℂ) :
    bipartiteIndepPoly (Finset.univ : Finset (Fin (3 * m)))
      (Finset.univ : Finset (Fin (3 * m))) (blockCrown3Graph m) z =
      (1 + 6 * z + 9 * z ^ 2 + 2 * z ^ 3) ^ m := by
  sorry

theorem norm_c6IndepPoly_ge_two (θ : ℝ) :
    (2 : ℝ) ≤ ‖1 + 6 * invPhaseOfAngle θ + 9 * invPhaseOfAngle θ ^ 2 +
      2 * invPhaseOfAngle θ ^ 3‖ := by
  sorry

theorem two_pow_le_stdBipartiteIndepMax_mul_three (m : ℕ) (θ : ℝ) :
    (2 : ℝ) ^ m ≤ stdBipartiteIndepMax (3 * m) (3 * m) θ := by
  sorry

theorem layeredOscillatingSum4D_eq_indepPolyExpansion {α : Type*} [Fintype α] [DecidableEq α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    {maxK : ℕ} (hK : 3 ≤ maxK) (β : ℝ) :
    layeredOscillatingSum4D A B C hAB hAC hBC maxK β =
      Complex.exp (Complex.I * (bd4CouplingAngle β : ℂ) * (Fintype.card α : ℂ)) *
        bd4LayeredExpansion A C B.card (bd4CouplingAngle β) := by
  sorry

theorem fullLayeredOscillatingSum4D_eq_indepPolyExpansion {α : Type*} [Fintype α] [DecidableEq α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hcov : ∀ x : α, x ∈ A ∨ x ∈ B ∨ x ∈ C) (hB : B.Nonempty)
    {maxK : ℕ} (hK : 3 ≤ maxK) (β : ℝ) :
    fullLayeredOscillatingSum4D A B C hAB hAC hBC maxK β =
      Complex.exp (Complex.I * (bd4CouplingAngle β : ℂ) * (Fintype.card α : ℂ)) *
        bd4FullLayeredExpansion A C B.card (bd4CouplingAngle β) := by
  sorry

theorem stdLayeredOscillatingSum4D_eq_indepPolyExpansion (a b c : ℕ)
    {maxK : ℕ} (hK : 3 ≤ maxK) (β : ℝ) :
    stdLayeredOscillatingSum4D a b c maxK β =
      Complex.exp (Complex.I * (bd4CouplingAngle β : ℂ) * ((a + b + c : ℕ) : ℂ)) *
        bd4LayeredExpansion (Finset.univ : Finset (Fin a)) (Finset.univ : Finset (Fin c))
          b (bd4CouplingAngle β) := by
  sorry

theorem stdFullLayeredOscillatingSum4D_eq_indepPolyExpansion (a : ℕ) {b : ℕ} (hb : 1 ≤ b)
    (c : ℕ) {maxK : ℕ} (hK : 3 ≤ maxK) (β : ℝ) :
    stdFullLayeredOscillatingSum4D a b c maxK β =
      Complex.exp (Complex.I * (bd4CouplingAngle β : ℂ) * ((a + b + c : ℕ) : ℂ)) *
        bd4FullLayeredExpansion (Finset.univ : Finset (Fin a)) (Finset.univ : Finset (Fin c))
          b (bd4CouplingAngle β) := by
  sorry

theorem bd4ExpansionCoeff_top_eq {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (A : Finset α) (C : Finset γ) (D : Finset (α × γ)) (θ : ℝ) :
    (6 : ℂ) ^ D.card * bd4ExpansionCoeff A C D (3 * D.card) θ =
      ((3 * D.card).factorial : ℂ) * bd4Delta θ 3 ^ D.card *
        ∏ e ∈ D, (bipartiteIndepPoly A C (D.erase e) (invPhaseOfAngle θ) -
          bipartiteIndepPoly A C D (invPhaseOfAngle θ)) ^ 3 := by
  sorry

theorem bd4ExpansionCoeff_of_pow_eight_eq_one {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (A : Finset α) (C : Finset γ) (D : Finset (α × γ)) {θ : ℝ}
    (h8 : phaseOfAngle θ ^ 8 = 1) :
    (∀ r : ℕ, D.card < r → bd4ExpansionCoeff A C D r θ = 0) ∧
    bd4ExpansionCoeff A C D D.card θ =
      (D.card.factorial : ℂ) * bd4Delta θ 1 ^ D.card *
        ∏ e ∈ D, (bipartiteIndepPoly A C (D.erase e) (invPhaseOfAngle θ) -
          bipartiteIndepPoly A C D (invPhaseOfAngle θ)) := by
  sorry

theorem norm_stdLayeredOscillatingSum4D_le_maxIndepPoly (a c : ℕ)
    {maxK : ℕ} (hK : 3 ≤ maxK) (β : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ b : ℕ,
      ‖stdLayeredOscillatingSum4D a b c maxK β‖ ≤
        K * ((b : ℝ) + 1) ^ (3 * a * c) *
          stdBipartiteIndepMax a c (bd4CouplingAngle β) ^ b := by
  sorry

theorem norm_stdFullLayeredOscillatingSum4D_le_maxIndepPoly (a c : ℕ)
    {maxK : ℕ} (hK : 3 ≤ maxK) (β : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ b : ℕ,
      ‖stdFullLayeredOscillatingSum4D a b c maxK β‖ ≤
        K * ((b : ℝ) + 1) ^ (3 * a * c) *
          stdFullBipartiteIndepMax a c (bd4CouplingAngle β) ^ b := by
  sorry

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
  sorry

theorem stdLayeredOscillatingSum4D_one_mid_one_pi {b : ℕ} (hb : 1 ≤ b)
    {maxK : ℕ} (hK : 3 ≤ maxK) :
    stdLayeredOscillatingSum4D 1 b 1 maxK (Real.pi * Real.sqrt 6 / 4) =
      2 * ((b : ℂ) - 1) ∧
    ‖stdFullLayeredOscillatingSum4D 1 b 1 maxK (Real.pi * Real.sqrt 6 / 4)‖ = 1 := by
  sorry

theorem stdLayeredOscillatingSum4D_one_mid_one_growth_rate
    {maxK : ℕ} (hK : 3 ≤ maxK) (β : ℝ) :
    Tendsto
      (fun b : ℕ =>
        ‖stdLayeredOscillatingSum4D 1 (b + 1) 1 maxK β‖ ^
          ((1 : ℝ) / ((b + 1 : ℕ) : ℝ)))
      atTop
      (𝓝 (max (‖1 + invPhaseOfAngle (bd4CouplingAngle β)‖ ^ 2)
        ‖1 + 2 * invPhaseOfAngle (bd4CouplingAngle β)‖)) := by
  sorry

theorem stdLayeredOscillatingSum4D_two_mid_two_pi {b : ℕ} (hb : 1 ≤ b)
    {maxK : ℕ} (hK : 3 ≤ maxK) :
    stdLayeredOscillatingSum4D 2 b 2 maxK (Real.pi * Real.sqrt 6 / 4) =
      16 - 16 * (b : ℂ) + 384 * (b.choose 4 : ℂ) +
        (-1 : ℂ) ^ b * (8 - 8 * (b : ℂ) + 16 * (b.choose 2 : ℂ)) := by
  sorry

theorem witness_k1_k2_exact_pi :
    ‖stdLayeredOscillatingSum4D 1 2 1 3 (Real.pi * Real.sqrt 6 / 4)‖ = 2 ∧
    ‖stdLayeredOscillatingSum4D 2 4 2 3 (Real.pi * Real.sqrt 6 / 4)‖ = 408 ∧
    ‖stdFullLayeredOscillatingSum4D 1 2 1 3 (Real.pi * Real.sqrt 6 / 4)‖ = 1 := by
  sorry

theorem stdLayeredOscillatingSum4D_mid_one_pi (a c : ℕ)
    {maxK : ℕ} (hK : 3 ≤ maxK) :
    stdLayeredOscillatingSum4D (a + 1) 1 (c + 1) maxK (Real.pi * Real.sqrt 6 / 4) = 0 := by
  sorry

theorem stdLayeredOscillatingSum4D_mid_two_pi (a c : ℕ)
    {maxK : ℕ} (hK : 3 ≤ maxK) :
    stdLayeredOscillatingSum4D (a + 1) 2 (c + 1) maxK (Real.pi * Real.sqrt 6 / 4) =
      (-1 : ℂ) ^ ((a + 1) * (c + 1) + 1) * (2 : ℂ) ^ (a + c + 1) ∧
    ‖stdLayeredOscillatingSum4D (a + 1) 2 (c + 1) maxK (Real.pi * Real.sqrt 6 / 4)‖ =
      (2 : ℝ) ^ (a + c + 1) := by
  sorry

theorem stdLayeredOscillatingSum4D_mid_three_pi (a c : ℕ)
    {maxK : ℕ} (hK : 3 ≤ maxK) :
    stdLayeredOscillatingSum4D (a + 1) 3 (c + 1) maxK (Real.pi * Real.sqrt 6 / 4) =
      (-1 : ℂ) ^ ((a + 1) * (c + 1) + 1) * (2 : ℂ) ^ (2 * a + 2 * c + 2) ∧
    ‖stdLayeredOscillatingSum4D (a + 1) 3 (c + 1) maxK (Real.pi * Real.sqrt 6 / 4)‖ =
      (2 : ℝ) ^ (2 * a + 2 * c + 2) := by
  sorry

theorem norm_bipartiteIndepPoly_lt_empty_of_cos_gt (a c : ℕ)
    {D : Finset (Fin a × Fin c)} (hD : D.Nonempty) {θ : ℝ}
    (hθ : (Real.sqrt 2 - 1) / 2 < Real.cos θ) :
    ‖bipartiteIndepPoly (Finset.univ : Finset (Fin a)) (Finset.univ : Finset (Fin c))
      D (invPhaseOfAngle θ)‖ < ‖1 + invPhaseOfAngle θ‖ ^ (a + c) := by
  sorry

theorem stdLayeredOscillatingSum4D_growth_rate_pureLink_window (a c : ℕ)
    {maxK : ℕ} (hK : 3 ≤ maxK) {β : ℝ}
    (hβ : (Real.sqrt 2 - 1) / 2 < Real.cos (bd4CouplingAngle β)) :
    Tendsto
      (fun b : ℕ =>
        ‖stdLayeredOscillatingSum4D a (b + 1) c maxK β‖ ^
          ((1 : ℝ) / ((b + 1 : ℕ) : ℝ)))
      atTop
      (𝓝 ((2 * |Real.cos (bd4CouplingAngle β / 2)|) ^ (a + c))) := by
  sorry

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
  sorry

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
  sorry

theorem stdBipartiteIndepMax_three_three_eq (θ : ℝ) :
    stdBipartiteIndepMax 3 3 θ =
      max (‖1 + invPhaseOfAngle θ‖ ^ 6)
        (max (‖1 + 2 * invPhaseOfAngle θ‖ ^ 3)
          ‖1 + 6 * invPhaseOfAngle θ + 9 * invPhaseOfAngle θ ^ 2 +
            2 * invPhaseOfAngle θ ^ 3‖) ∧
    (2 : ℝ) ≤ stdBipartiteIndepMax 3 3 θ := by
  sorry

theorem stdFullBipartiteIndepMax_three_three_eq (θ : ℝ) :
    stdFullBipartiteIndepMax 3 3 θ =
      max ‖((1 + invPhaseOfAngle θ) ^ 3 - 1) ^ 2‖
        (max ‖8 * invPhaseOfAngle θ ^ 2 + 14 * invPhaseOfAngle θ ^ 3 +
            9 * invPhaseOfAngle θ ^ 4 + 2 * invPhaseOfAngle θ ^ 5‖
          (max ‖7 * invPhaseOfAngle θ ^ 2 + 10 * invPhaseOfAngle θ ^ 3 +
              4 * invPhaseOfAngle θ ^ 4‖
            (max ‖6 * invPhaseOfAngle θ ^ 2 + 6 * invPhaseOfAngle θ ^ 3‖ 3))) ∧
    (3 : ℝ) ≤ stdFullBipartiteIndepMax 3 3 θ := by
  sorry

theorem stdLayeredOscillatingSum4D_three_three_growth_rate
    {maxK : ℕ} (hK : 3 ≤ maxK) (β : ℝ) :
    Tendsto
      (fun b : ℕ =>
        ‖stdLayeredOscillatingSum4D 3 (b + 1) 3 maxK β‖ ^
          ((1 : ℝ) / ((b + 1 : ℕ) : ℝ)))
      atTop
      (𝓝 (stdBipartiteIndepMax 3 3 (bd4CouplingAngle β))) := by
  sorry

theorem stdLayeredOscillatingSum4D_three_three_eventually_ge_two_pow
    {maxK : ℕ} (hK : 3 ≤ maxK) (β : ℝ) :
    ∀ᶠ b in atTop, (2 : ℝ) ^ b ≤ ‖stdLayeredOscillatingSum4D 3 b 3 maxK β‖ := by
  sorry

theorem stdLayeredOscillatingSum4D_three_three_tendsto_atTop
    {maxK : ℕ} (hK : 3 ≤ maxK) (β : ℝ) :
    Tendsto (fun b : ℕ => ‖stdLayeredOscillatingSum4D 3 b 3 maxK β‖) atTop atTop := by
  sorry

theorem stdFullLayeredOscillatingSum4D_three_three_growth_rate
    {maxK : ℕ} (hK : 3 ≤ maxK) (β : ℝ) :
    Tendsto
      (fun b : ℕ =>
        ‖stdFullLayeredOscillatingSum4D 3 (b + 1) 3 maxK β‖ ^
          ((1 : ℝ) / ((b + 1 : ℕ) : ℝ)))
      atTop
      (𝓝 (stdFullBipartiteIndepMax 3 3 (bd4CouplingAngle β))) := by
  sorry

theorem stdFullLayeredOscillatingSum4D_three_three_eventually_ge_three_pow
    {maxK : ℕ} (hK : 3 ≤ maxK) (β : ℝ) :
    ∀ᶠ b in atTop, (3 : ℝ) ^ b ≤ ‖stdFullLayeredOscillatingSum4D 3 b 3 maxK β‖ := by
  sorry

theorem stdFullLayeredOscillatingSum4D_three_three_tendsto_atTop
    {maxK : ℕ} (hK : 3 ≤ maxK) (β : ℝ) :
    Tendsto (fun b : ℕ => ‖stdFullLayeredOscillatingSum4D 3 b 3 maxK β‖) atTop atTop := by
  sorry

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
  sorry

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

end PhysProof.Pregeometry.ThreeLayerIndepPolyLowerBound4D
