import PhysProof.Algebra.LieGroup.SU2Irreps
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! SU(2) Racah 6j Formula and Symmetries — Explicit factorial definition of the Wigner 6j symbol, its 24 tetrahedral symmetries, boundary evaluations, and spin-1/2 contiguous recurrences. -/

noncomputable section
open scoped BigOperators
namespace PhysProof.SU2Racah6j
open PhysProof.SU2Irreps

def tetAdmissible (a b c d e f : SpinLabel) : Prop :=
  triangleAdmissible a b c ∧ triangleAdmissible a e f ∧
    triangleAdmissible d b f ∧ triangleAdmissible d e c

theorem tetAdmissible_swap12 {a b c d e f : SpinLabel}
    (h : tetAdmissible a b c d e f) : tetAdmissible b a c e d f :=
  ⟨triangleAdmissible_perm12 h.1, triangleAdmissible_perm12 h.2.2.1,
    triangleAdmissible_perm12 h.2.1, triangleAdmissible_perm12 h.2.2.2⟩

theorem tetAdmissible_swap23 {a b c d e f : SpinLabel}
    (h : tetAdmissible a b c d e f) : tetAdmissible a c b d f e :=
  ⟨triangleAdmissible_perm23 h.1, triangleAdmissible_perm23 h.2.1,
    triangleAdmissible_perm23 h.2.2.2, triangleAdmissible_perm23 h.2.2.1⟩

theorem tetAdmissible_flip12 {a b c d e f : SpinLabel}
    (h : tetAdmissible a b c d e f) : tetAdmissible d e c a b f :=
  ⟨h.2.2.2, h.2.2.1, h.2.1, h.1⟩

theorem tetAdmissible_swap12_iff (a b c d e f : SpinLabel) :
    tetAdmissible a b c d e f ↔ tetAdmissible b a c e d f :=
  ⟨tetAdmissible_swap12, tetAdmissible_swap12⟩

theorem tetAdmissible_swap23_iff (a b c d e f : SpinLabel) :
    tetAdmissible a b c d e f ↔ tetAdmissible a c b d f e :=
  ⟨tetAdmissible_swap23, tetAdmissible_swap23⟩

theorem tetAdmissible_flip12_iff (a b c d e f : SpinLabel) :
    tetAdmissible a b c d e f ↔ tetAdmissible d e c a b f :=
  ⟨tetAdmissible_flip12, tetAdmissible_flip12⟩

def triHalf (x y z : SpinLabel) : ℕ := (x + y - z) / 2

def triPeri (x y z : SpinLabel) : ℕ := (x + y + z) / 2

def quadHalf (x y z w : SpinLabel) : ℕ := (x + y + z + w) / 2

def triangleDeltaSq (a b c : SpinLabel) : ℝ :=
  if triangleAdmissible a b c then
    (((triHalf a b c).factorial * (triHalf a c b).factorial *
      (triHalf b c a).factorial : ℕ) : ℝ) /
      (((triPeri a b c + 1).factorial : ℕ) : ℝ)
  else 0

def triangleDelta (a b c : SpinLabel) : ℝ :=
  Real.sqrt (triangleDeltaSq a b c)

theorem triangleDeltaSq_nonneg (a b c : SpinLabel) :
    0 ≤ triangleDeltaSq a b c := by
  unfold triangleDeltaSq
  split_ifs
  · positivity
  · exact le_rfl

theorem triangleDeltaSq_pos {a b c : SpinLabel}
    (h : triangleAdmissible a b c) : 0 < triangleDeltaSq a b c := by
  unfold triangleDeltaSq
  simp only [h, ite_true]
  apply div_pos
  · exact_mod_cast Nat.mul_pos
      (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
      (Nat.factorial_pos _)
  · exact_mod_cast Nat.factorial_pos _

theorem triangleDelta_nonneg (a b c : SpinLabel) :
    0 ≤ triangleDelta a b c :=
  Real.sqrt_nonneg _

theorem triangleDelta_pos {a b c : SpinLabel}
    (h : triangleAdmissible a b c) : 0 < triangleDelta a b c :=
  Real.sqrt_pos.mpr (triangleDeltaSq_pos h)

theorem triangleDeltaSq_perm12 (a b c : SpinLabel) :
    triangleDeltaSq a b c = triangleDeltaSq b a c := by
  unfold triangleDeltaSq
  have hiff : triangleAdmissible a b c ↔ triangleAdmissible b a c :=
    ⟨triangleAdmissible_perm12, triangleAdmissible_perm12⟩
  by_cases h : triangleAdmissible a b c
  · simp only [h, hiff.mp h, ite_true]
    have h1 : triHalf a b c = triHalf b a c := by unfold triHalf; rw [Nat.add_comm a b]
    have h2 : triPeri a b c = triPeri b a c := by unfold triPeri; rw [Nat.add_comm a b]
    rw [h1, h2]
    push_cast
    ring
  · simp only [h, mt hiff.mpr h, ite_false]

theorem triangleDeltaSq_perm23 (a b c : SpinLabel) :
    triangleDeltaSq a b c = triangleDeltaSq a c b := by
  unfold triangleDeltaSq
  have hiff : triangleAdmissible a b c ↔ triangleAdmissible a c b :=
    ⟨triangleAdmissible_perm23, triangleAdmissible_perm23⟩
  by_cases h : triangleAdmissible a b c
  · simp only [h, hiff.mp h, ite_true]
    have h1 : triHalf b c a = triHalf c b a := by unfold triHalf; rw [Nat.add_comm b c]
    have h2 : triPeri a b c = triPeri a c b := by unfold triPeri; rw [Nat.add_right_comm]
    rw [h1, h2]
    push_cast
    ring
  · simp only [h, mt hiff.mpr h, ite_false]

theorem triangleDelta_perm12 (a b c : SpinLabel) :
    triangleDelta a b c = triangleDelta b a c := by
  unfold triangleDelta
  rw [triangleDeltaSq_perm12]

theorem triangleDelta_perm23 (a b c : SpinLabel) :
    triangleDelta a b c = triangleDelta a c b := by
  unfold triangleDelta
  rw [triangleDeltaSq_perm23]

theorem triangleDelta_perm13 (a b c : SpinLabel) :
    triangleDelta a b c = triangleDelta c b a := by
  rw [triangleDelta_perm12, triangleDelta_perm23, triangleDelta_perm12]

def racahDenom (s₁ s₂ s₃ s₄ p₁ p₂ p₃ t : ℕ) : ℕ :=
  (t - s₁).factorial * (t - s₂).factorial * (t - s₃).factorial * (t - s₄).factorial *
    (p₁ - t).factorial * (p₂ - t).factorial * (p₃ - t).factorial

theorem racahDenom_pos (s₁ s₂ s₃ s₄ p₁ p₂ p₃ t : ℕ) :
    0 < racahDenom s₁ s₂ s₃ s₄ p₁ p₂ p₃ t := by
  unfold racahDenom
  repeat apply Nat.mul_pos
  all_goals exact Nat.factorial_pos _

private def racahTermRaw (s₁ s₂ s₃ s₄ p₁ p₂ p₃ t : ℕ) : ℝ :=
  (-1 : ℝ) ^ t * (((t + 1).factorial : ℕ) : ℝ) /
    ((racahDenom s₁ s₂ s₃ s₄ p₁ p₂ p₃ t : ℕ) : ℝ)

def racahTerm (s₁ s₂ s₃ s₄ p₁ p₂ p₃ t : ℕ) : ℝ :=
  if s₁ ≤ t ∧ s₂ ≤ t ∧ s₃ ≤ t ∧ s₄ ≤ t ∧ t ≤ p₁ ∧ t ≤ p₂ ∧ t ≤ p₃ then
    racahTermRaw s₁ s₂ s₃ s₄ p₁ p₂ p₃ t
  else 0

def racahSumParams (s₁ s₂ s₃ s₄ p₁ p₂ p₃ : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc (max (max s₁ s₂) (max s₃ s₄)) (min p₁ (min p₂ p₃)),
    racahTerm s₁ s₂ s₃ s₄ p₁ p₂ p₃ t

private lemma racahTerm_of_bounds {s₁ s₂ s₃ s₄ p₁ p₂ p₃ t : ℕ}
    (h : s₁ ≤ t ∧ s₂ ≤ t ∧ s₃ ≤ t ∧ s₄ ≤ t ∧ t ≤ p₁ ∧ t ≤ p₂ ∧ t ≤ p₃) :
    racahTerm s₁ s₂ s₃ s₄ p₁ p₂ p₃ t = racahTermRaw s₁ s₂ s₃ s₄ p₁ p₂ p₃ t := by
  unfold racahTerm
  simp [h]

private lemma racahTerm_of_not_bounds {s₁ s₂ s₃ s₄ p₁ p₂ p₃ t : ℕ}
    (h : ¬ (s₁ ≤ t ∧ s₂ ≤ t ∧ s₃ ≤ t ∧ s₄ ≤ t ∧ t ≤ p₁ ∧ t ≤ p₂ ∧ t ≤ p₃)) :
    racahTerm s₁ s₂ s₃ s₄ p₁ p₂ p₃ t = 0 := by
  unfold racahTerm
  simp [h]

theorem racahTerm_eq_zero_of_not_mem {s₁ s₂ s₃ s₄ p₁ p₂ p₃ t : ℕ}
    (ht : t ∉ Finset.Icc (max (max s₁ s₂) (max s₃ s₄)) (min p₁ (min p₂ p₃))) :
    racahTerm s₁ s₂ s₃ s₄ p₁ p₂ p₃ t = 0 := by
  apply racahTerm_of_not_bounds
  intro h
  apply ht
  rw [Finset.mem_Icc]
  omega

theorem racahSumParams_eq_sum_range (s₁ s₂ s₃ s₄ p₁ p₂ p₃ N : ℕ)
    (hN : min p₁ (min p₂ p₃) < N) :
    racahSumParams s₁ s₂ s₃ s₄ p₁ p₂ p₃ =
      ∑ t ∈ Finset.range N, racahTerm s₁ s₂ s₃ s₄ p₁ p₂ p₃ t := by
  unfold racahSumParams
  apply Finset.sum_subset
  · intro t ht
    rw [Finset.mem_Icc] at ht
    rw [Finset.mem_range]
    omega
  · intro t _ ht
    exact racahTerm_eq_zero_of_not_mem ht

theorem racahSumParams_eq_zero_of_gt {s₁ s₂ s₃ s₄ p₁ p₂ p₃ : ℕ}
    (h : min p₁ (min p₂ p₃) < max (max s₁ s₂) (max s₃ s₄)) :
    racahSumParams s₁ s₂ s₃ s₄ p₁ p₂ p₃ = 0 := by
  unfold racahSumParams
  rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]

theorem racahSumParams_singleton {s₁ s₂ s₃ s₄ p₁ p₂ p₃ t₀ : ℕ}
    (hlo : max (max s₁ s₂) (max s₃ s₄) = t₀)
    (hhi : min p₁ (min p₂ p₃) = t₀) :
    racahSumParams s₁ s₂ s₃ s₄ p₁ p₂ p₃ = racahTerm s₁ s₂ s₃ s₄ p₁ p₂ p₃ t₀ := by
  unfold racahSumParams
  rw [hlo, hhi, Finset.Icc_self, Finset.sum_singleton]

private lemma racahSumParams_singleton_of_bounds {s₁ s₂ s₃ s₄ p₁ p₂ p₃ t₀ : ℕ}
    (hs1 : s₁ ≤ t₀) (hs2 : s₂ ≤ t₀) (hs3 : s₃ ≤ t₀) (hs4 : s₄ ≤ t₀)
    (hp1 : t₀ ≤ p₁) (hp2 : t₀ ≤ p₂) (hp3 : t₀ ≤ p₃)
    (hlo : s₁ = t₀ ∨ s₂ = t₀ ∨ s₃ = t₀ ∨ s₄ = t₀)
    (hhi : p₁ = t₀ ∨ p₂ = t₀ ∨ p₃ = t₀) :
    racahSumParams s₁ s₂ s₃ s₄ p₁ p₂ p₃ = racahTermRaw s₁ s₂ s₃ s₄ p₁ p₂ p₃ t₀ := by
  have h1 : max (max s₁ s₂) (max s₃ s₄) = t₀ := by
    apply le_antisymm
    · exact max_le (max_le hs1 hs2) (max_le hs3 hs4)
    · rcases hlo with rfl | rfl | rfl | rfl
      · exact le_trans (le_max_left _ _) (le_max_left _ _)
      · exact le_trans (le_max_right _ _) (le_max_left _ _)
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_right _ _) (le_max_right _ _)
  have h2 : min p₁ (min p₂ p₃) = t₀ := by
    apply le_antisymm
    · rcases hhi with rfl | rfl | rfl
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (min_le_left _ _)
      · exact le_trans (min_le_right _ _) (min_le_right _ _)
    · exact le_min hp1 (le_min hp2 hp3)
  rw [racahSumParams_singleton h1 h2, racahTerm_of_bounds ⟨hs1, hs2, hs3, hs4, hp1, hp2, hp3⟩]

def racahSum (a b c d e f : SpinLabel) : ℝ :=
  racahSumParams
    (triPeri a b c) (triPeri a e f) (triPeri d b f) (triPeri d e c)
    (quadHalf a b d e) (quadHalf b c e f) (quadHalf a c d f)

open Classical in
def racah6j (a b c d e f : SpinLabel) : ℝ :=
  if tetAdmissible a b c d e f then
    triangleDelta a b c * triangleDelta a e f * triangleDelta d b f * triangleDelta d e c *
      racahSum a b c d e f
  else 0

theorem racah6j_eq_zero_of_not_tetAdmissible {a b c d e f : SpinLabel}
    (h : ¬ tetAdmissible a b c d e f) : racah6j a b c d e f = 0 := by
  unfold racah6j
  simp only [h, ite_false]

private lemma racahTerm_perm_s_p {s₁ s₂ s₃ s₄ p₁ p₂ p₃ s₁' s₂' s₃' s₄' p₁' p₂' p₃' t : ℕ}
    (hcond : (s₁ ≤ t ∧ s₂ ≤ t ∧ s₃ ≤ t ∧ s₄ ≤ t ∧ t ≤ p₁ ∧ t ≤ p₂ ∧ t ≤ p₃) ↔
      (s₁' ≤ t ∧ s₂' ≤ t ∧ s₃' ≤ t ∧ s₄' ≤ t ∧ t ≤ p₁' ∧ t ≤ p₂' ∧ t ≤ p₃'))
    (hden : racahDenom s₁ s₂ s₃ s₄ p₁ p₂ p₃ t = racahDenom s₁' s₂' s₃' s₄' p₁' p₂' p₃' t) :
    racahTerm s₁ s₂ s₃ s₄ p₁ p₂ p₃ t = racahTerm s₁' s₂' s₃' s₄' p₁' p₂' p₃' t := by
  by_cases h : s₁ ≤ t ∧ s₂ ≤ t ∧ s₃ ≤ t ∧ s₄ ≤ t ∧ t ≤ p₁ ∧ t ≤ p₂ ∧ t ≤ p₃
  · rw [racahTerm_of_bounds h, racahTerm_of_bounds (hcond.mp h)]
    unfold racahTermRaw
    rw [hden]
  · rw [racahTerm_of_not_bounds h, racahTerm_of_not_bounds (mt hcond.mpr h)]

private lemma racahSumParams_perm_eq {s₁ s₂ s₃ s₄ p₁ p₂ p₃ s₁' s₂' s₃' s₄' p₁' p₂' p₃' : ℕ}
    (hterm : ∀ t, racahTerm s₁ s₂ s₃ s₄ p₁ p₂ p₃ t =
      racahTerm s₁' s₂' s₃' s₄' p₁' p₂' p₃' t) :
    racahSumParams s₁ s₂ s₃ s₄ p₁ p₂ p₃ = racahSumParams s₁' s₂' s₃' s₄' p₁' p₂' p₃' := by
  let N := max (min p₁ (min p₂ p₃)) (min p₁' (min p₂' p₃')) + 1
  rw [racahSumParams_eq_sum_range _ _ _ _ _ _ _ N (by omega),
      racahSumParams_eq_sum_range _ _ _ _ _ _ _ N (by omega)]
  exact Finset.sum_congr rfl fun t _ => hterm t

theorem racahSum_swap12 (a b c d e f : SpinLabel) :
    racahSum a b c d e f = racahSum b a c e d f := by
  unfold racahSum
  apply racahSumParams_perm_eq
  intro t
  have hs1 : triPeri a b c = triPeri b a c := by unfold triPeri SpinLabel; congr 1; ring
  have hs2 : triPeri a e f = triPeri e a f := by unfold triPeri SpinLabel; congr 1; ring
  have hs3 : triPeri d b f = triPeri b d f := by unfold triPeri SpinLabel; congr 1; ring
  have hs4 : triPeri d e c = triPeri e d c := by unfold triPeri SpinLabel; congr 1; ring
  have hp1 : quadHalf a b d e = quadHalf b a e d := by unfold quadHalf SpinLabel; congr 1; ring
  apply racahTerm_perm_s_p
  · rw [hs1, hs2, hs3, hs4, hp1]
    tauto
  · unfold racahDenom
    rw [hs1, hs2, hs3, hs4, hp1]
    ring

theorem racahSum_swap23 (a b c d e f : SpinLabel) :
    racahSum a b c d e f = racahSum a c b d f e := by
  unfold racahSum
  apply racahSumParams_perm_eq
  intro t
  have hs1 : triPeri a b c = triPeri a c b := by unfold triPeri SpinLabel; congr 1; ring
  have hs2 : triPeri a e f = triPeri a f e := by unfold triPeri SpinLabel; congr 1; ring
  have hs3 : triPeri d b f = triPeri d f b := by unfold triPeri SpinLabel; congr 1; ring
  have hs4 : triPeri d e c = triPeri d c e := by unfold triPeri SpinLabel; congr 1; ring
  have hp2 : quadHalf b c e f = quadHalf c b f e := by unfold quadHalf SpinLabel; congr 1; ring
  apply racahTerm_perm_s_p
  · rw [hs1, hs2, hs3, hs4, hp2]
    tauto
  · unfold racahDenom
    rw [hs1, hs2, hs3, hs4, hp2]
    ring

theorem racahSum_flip12 (a b c d e f : SpinLabel) :
    racahSum a b c d e f = racahSum d e c a b f := by
  unfold racahSum
  apply racahSumParams_perm_eq
  intro t
  have hp1 : quadHalf a b d e = quadHalf d e a b := by unfold quadHalf SpinLabel; congr 1; ring
  have hp2 : quadHalf b c e f = quadHalf e c b f := by unfold quadHalf SpinLabel; congr 1; ring
  have hp3 : quadHalf a c d f = quadHalf d c a f := by unfold quadHalf SpinLabel; congr 1; ring
  apply racahTerm_perm_s_p
  · rw [hp1, hp2, hp3]
    tauto
  · unfold racahDenom
    rw [hp1, hp2, hp3]
    ring

theorem racah6j_swap12 (a b c d e f : SpinLabel) :
    racah6j a b c d e f = racah6j b a c e d f := by
  unfold racah6j
  by_cases h : tetAdmissible a b c d e f
  · simp only [h, tetAdmissible_swap12 h, ite_true]
    rw [racahSum_swap12,
        triangleDelta_perm12 a b c, triangleDelta_perm12 a e f,
        triangleDelta_perm12 d b f, triangleDelta_perm12 d e c]
    ring
  · simp only [h, mt tetAdmissible_swap12 h, ite_false]

theorem racah6j_swap23 (a b c d e f : SpinLabel) :
    racah6j a b c d e f = racah6j a c b d f e := by
  unfold racah6j
  by_cases h : tetAdmissible a b c d e f
  · simp only [h, tetAdmissible_swap23 h, ite_true]
    rw [racahSum_swap23,
        triangleDelta_perm23 a b c, triangleDelta_perm23 a e f,
        triangleDelta_perm23 d b f, triangleDelta_perm23 d e c]
    ring
  · simp only [h, mt tetAdmissible_swap23 h, ite_false]

theorem racah6j_flip12 (a b c d e f : SpinLabel) :
    racah6j a b c d e f = racah6j d e c a b f := by
  unfold racah6j
  by_cases h : tetAdmissible a b c d e f
  · simp only [h, tetAdmissible_flip12 h, ite_true]
    rw [racahSum_flip12]
    ring
  · simp only [h, mt tetAdmissible_flip12 h, ite_false]

theorem racah6j_swap13 (a b c d e f : SpinLabel) :
    racah6j a b c d e f = racah6j c b a f e d := by
  rw [racah6j_swap12, racah6j_swap23, racah6j_swap12]

theorem racah6j_flip13 (a b c d e f : SpinLabel) :
    racah6j a b c d e f = racah6j d b f a e c := by
  rw [racah6j_swap23, racah6j_flip12, racah6j_swap23]

theorem racah6j_flip23 (a b c d e f : SpinLabel) :
    racah6j a b c d e f = racah6j a e f d b c := by
  rw [racah6j_swap13, racah6j_flip12, racah6j_swap13]

theorem racah6j_cycle_cols (a b c d e f : SpinLabel) :
    racah6j a b c d e f = racah6j b c a e f d := by
  rw [racah6j_swap12, racah6j_swap23]

theorem triangleDeltaSq_zero_left (b : SpinLabel) :
    triangleDeltaSq 0 b b = 1 / ((b : ℝ) + 1) := by
  unfold triangleDeltaSq
  simp only [triangleAdmissible_trivial b, ite_true]
  have h1 : triHalf 0 b b = 0 := by unfold triHalf; omega
  have h2 : triHalf b b 0 = b := by unfold triHalf; omega
  have h3 : triPeri 0 b b = b := by unfold triPeri; omega
  rw [h1, h2, h3, Nat.factorial_zero, Nat.factorial_succ]
  push_cast
  have hpos : (b.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos b).ne'
  have hb1 : (b : ℝ) + 1 ≠ 0 := by positivity
  field_simp

theorem racah6j_zero_left {b c d : SpinLabel}
    (h : triangleAdmissible b c d) :
    racah6j 0 b b d c c =
      (-1 : ℝ) ^ (triPeri b c d) * Real.sqrt (1 / (((b : ℝ) + 1) * ((c : ℝ) + 1))) := by
  have htet : tetAdmissible 0 b b d c c :=
    ⟨triangleAdmissible_trivial b, triangleAdmissible_trivial c,
      triangleAdmissible_perm12 (triangleAdmissible_perm23 h),
      triangleAdmissible_perm12 (triangleAdmissible_perm23 (triangleAdmissible_perm12 h))⟩
  unfold racah6j
  simp only [htet, ite_true]
  have hP_eq1 : triPeri 0 b b = b := by unfold triPeri SpinLabel; omega
  have hP_eq2 : triPeri 0 c c = c := by unfold triPeri SpinLabel; omega
  have hP_eq3 : triPeri d b c = triPeri b c d := by unfold triPeri SpinLabel; congr 1; ring
  have hP_eq4 : triPeri d c b = triPeri b c d := by unfold triPeri SpinLabel; congr 1; ring
  have hQ_eq1 : quadHalf 0 b d c = triPeri b c d := by unfold quadHalf triPeri SpinLabel; congr 1; ring
  have hQ_eq2 : quadHalf b b c c = b + c := by unfold quadHalf SpinLabel; omega
  have hble : b ≤ triPeri b c d := by
    obtain ⟨h1, h2, h3, h4⟩ := h
    unfold triPeri SpinLabel at *; omega
  have hcle : c ≤ triPeri b c d := by
    obtain ⟨h1, h2, h3, h4⟩ := h
    unfold triPeri SpinLabel at *; omega
  have hPle : triPeri b c d ≤ b + c := by
    obtain ⟨h1, h2, h3, h4⟩ := h
    unfold triPeri SpinLabel at *; omega
  have hsum : racahSum 0 b b d c c =
      (-1 : ℝ) ^ (triPeri b c d) * (((triPeri b c d + 1).factorial : ℕ) : ℝ) /
        (((triPeri b c d - b).factorial * (triPeri b c d - c).factorial *
          (b + c - triPeri b c d).factorial : ℕ) : ℝ) := by
    unfold racahSum
    simp only [hP_eq1, hP_eq2, hP_eq3, hP_eq4, hQ_eq1, hQ_eq2]
    rw [racahSumParams_singleton_of_bounds hble hcle le_rfl le_rfl le_rfl hPle le_rfl
      (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl)]
    unfold racahTermRaw racahDenom
    simp only [Nat.sub_self, Nat.factorial_zero, mul_one]
  have hdb : triPeri b c d - b = triHalf c d b := by
    obtain ⟨h1, h2, h3, h4⟩ := h
    unfold triPeri triHalf SpinLabel at *; omega
  have hdc : triPeri b c d - c = triHalf b d c := by
    obtain ⟨h1, h2, h3, h4⟩ := h
    unfold triPeri triHalf SpinLabel at *; omega
  have hbc : b + c - triPeri b c d = triHalf b c d := by
    obtain ⟨h1, h2, h3, h4⟩ := h
    unfold triPeri triHalf SpinLabel at *; omega
  rw [hsum, hdb, hdc, hbc]
  have hd_eq : triangleDelta d b c * triangleDelta d c b = triangleDeltaSq b c d := by
    have h1 : triangleDelta d b c = triangleDelta b c d := by
      rw [triangleDelta_perm12, triangleDelta_perm23]
    have h2 : triangleDelta d c b = triangleDelta b c d := by
      rw [triangleDelta_perm13]
    rw [h1, h2, triangleDelta, Real.mul_self_sqrt (triangleDeltaSq_nonneg b c d)]
  have h0_eq : triangleDelta 0 b b * triangleDelta 0 c c =
      Real.sqrt (1 / (((b : ℝ) + 1) * ((c : ℝ) + 1))) := by
    unfold triangleDelta
    rw [triangleDeltaSq_zero_left, triangleDeltaSq_zero_left,
        ← Real.sqrt_mul (by positivity), one_div_mul_one_div]
  have hdsq : triangleDeltaSq b c d =
      (((triHalf b c d).factorial * (triHalf b d c).factorial *
        (triHalf c d b).factorial : ℕ) : ℝ) /
        (((triPeri b c d + 1).factorial : ℕ) : ℝ) := by
    unfold triangleDeltaSq
    simp only [h, ite_true]
  have hprod : triangleDelta 0 b b * triangleDelta 0 c c *
      triangleDelta d b c * triangleDelta d c b =
      Real.sqrt (1 / (((b : ℝ) + 1) * ((c : ℝ) + 1))) * triangleDeltaSq b c d := by
    rw [mul_assoc (triangleDelta 0 b b * triangleDelta 0 c c), hd_eq, h0_eq]
  rw [hprod, hdsq]
  have hf1 : ((triHalf b c d).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hf2 : ((triHalf b d c).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hf3 : ((triHalf c d b).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hf4 : (((triPeri b c d + 1).factorial : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos _).ne'
  push_cast
  field_simp

theorem triangleDeltaSq_half_succ (x : SpinLabel) :
    triangleDeltaSq 1 x (x + 1) = 1 / (((x : ℝ) + 1) * ((x : ℝ) + 2)) := by
  have hadm : triangleAdmissible 1 x (x + 1) := by
    unfold triangleAdmissible SpinLabel; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  unfold triangleDeltaSq
  simp only [hadm, ite_true]
  have h1 : triHalf 1 x (x + 1) = 0 := by unfold triHalf; omega
  have h2 : triHalf 1 (x + 1) x = 1 := by unfold triHalf; omega
  have h3 : triHalf x (x + 1) 1 = x := by unfold triHalf; omega
  have h4 : triPeri 1 x (x + 1) = x + 1 := by unfold triPeri; omega
  rw [h1, h2, h3, h4, Nat.factorial_zero, Nat.factorial_one,
      Nat.factorial_succ (x + 1), Nat.factorial_succ x]
  push_cast
  have hfx : (x.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos x).ne'
  have hx1 : (x : ℝ) + 1 ≠ 0 := by positivity
  have hx2 : (x : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

theorem racah6j_half_plus_minus {x w z : SpinLabel}
    (h2 : triangleAdmissible w x z) :
    racah6j 1 x (x + 1) w (z + 1) z =
      (-1 : ℝ) ^ (triPeri w (z + 1) (x + 1)) *
        Real.sqrt ((((triHalf (x + 1) (z + 1) w : ℕ) : ℝ) *
          (((triPeri w (z + 1) (x + 1) + 1 : ℕ) : ℝ))) /
          (((x : ℝ) + 1) * ((x : ℝ) + 2) * ((z : ℝ) + 1) * ((z : ℝ) + 2))) := by
  have h1 : triangleAdmissible w (z + 1) (x + 1) := by
    obtain ⟨b1, b2, b3, b4⟩ := h2
    unfold triangleAdmissible SpinLabel at *; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  have hadm1 : triangleAdmissible 1 x (x + 1) := by
    unfold triangleAdmissible SpinLabel; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  have hadm2 : triangleAdmissible 1 (z + 1) z := by
    unfold triangleAdmissible SpinLabel; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  have htet : tetAdmissible 1 x (x + 1) w (z + 1) z := ⟨hadm1, hadm2, h2, h1⟩
  unfold racah6j
  simp only [htet, ite_true]
  set P := triPeri w (z + 1) (x + 1)
  set Q := triHalf (x + 1) (z + 1) w
  set R := triHalf (x + 1) w (z + 1)
  set K := triHalf (z + 1) w (x + 1)
  have hQ_pos : 1 ≤ Q := by
    obtain ⟨a1, a2, a3, a4⟩ := h1
    obtain ⟨b1, b2, b3, b4⟩ := h2
    unfold Q triHalf SpinLabel at *; omega
  have hP_ge1 : x + 1 ≤ P := by
    obtain ⟨a1, a2, a3, a4⟩ := h1; unfold P triPeri SpinLabel at *; omega
  have hP_ge2 : z + 1 ≤ P := by
    obtain ⟨a1, a2, a3, a4⟩ := h1; unfold P triPeri SpinLabel at *; omega
  have hP_le : P ≤ x + z + 1 := by
    obtain ⟨a1, a2, a3, a4⟩ := h1
    obtain ⟨b1, b2, b3, b4⟩ := h2
    unfold P triPeri SpinLabel at *; omega
  have hs1 : triPeri 1 x (x + 1) = x + 1 := by unfold triPeri SpinLabel; omega
  have hs2 : triPeri 1 (z + 1) z = z + 1 := by unfold triPeri SpinLabel; omega
  have hs3 : triPeri w x z = P - 1 := by
    obtain ⟨a1, a2, a3, a4⟩ := h1; unfold P triPeri SpinLabel at *; omega
  have hp1 : quadHalf 1 x w (z + 1) = P := by
    obtain ⟨a1, a2, a3, a4⟩ := h1; unfold P quadHalf triPeri SpinLabel at *; omega
  have hp2 : quadHalf x (x + 1) (z + 1) z = x + z + 1 := by unfold quadHalf SpinLabel; omega
  have hp3 : quadHalf 1 (x + 1) w z = P := by
    obtain ⟨a1, a2, a3, a4⟩ := h1; unfold P quadHalf triPeri SpinLabel at *; omega
  have hsum : racahSum 1 x (x + 1) w (z + 1) z =
      (-1 : ℝ) ^ P * (((P + 1).factorial : ℕ) : ℝ) /
        (((K.factorial * R.factorial * (Q - 1).factorial : ℕ) : ℝ)) := by
    unfold racahSum
    simp only [hs1, hs2, hs3, hp1, hp2, hp3]
    change racahSumParams (x + 1) (z + 1) (P - 1) P P (x + z + 1) P = _
    rw [racahSumParams_singleton_of_bounds hP_ge1 hP_ge2 (Nat.sub_le P 1) le_rfl
      le_rfl hP_le le_rfl (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl)]
    unfold racahTermRaw racahDenom
    have hK : P - (x + 1) = K := by
      obtain ⟨a1, a2, a3, a4⟩ := h1; unfold P K triPeri triHalf SpinLabel at *; omega
    have hR : P - (z + 1) = R := by
      obtain ⟨a1, a2, a3, a4⟩ := h1; unfold P R triPeri triHalf SpinLabel at *; omega
    have hP_pos : 1 ≤ P := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le x)) hP_ge1
    have h1sub : P - (P - 1) = 1 := by omega
    have hQsub : x + z + 1 - P = Q - 1 := by
      obtain ⟨a1, a2, a3, a4⟩ := h1; unfold P Q triPeri triHalf SpinLabel at *; omega
    rw [hK, hR, h1sub, hQsub, Nat.sub_self, Nat.factorial_zero, Nat.factorial_one]
    simp only [mul_one]
  rw [hsum]
  have hd1 : triangleDeltaSq 1 x (x + 1) = 1 / (((x : ℝ) + 1) * ((x : ℝ) + 2)) :=
    triangleDeltaSq_half_succ x
  have hd2 : triangleDeltaSq 1 (z + 1) z = 1 / (((z : ℝ) + 1) * ((z : ℝ) + 2)) := by
    rw [triangleDeltaSq_perm23, triangleDeltaSq_half_succ]
  have hd3 : triangleDeltaSq w x z =
      ((R.factorial * K.factorial * (Q - 1).factorial : ℕ) : ℝ) / ((P.factorial : ℕ) : ℝ) := by
    unfold triangleDeltaSq
    simp only [h2, ite_true]
    have h1' : triHalf w x z = R := by
      obtain ⟨a1, a2, a3, a4⟩ := h1; unfold R triHalf SpinLabel at *; omega
    have h2' : triHalf w z x = K := by
      obtain ⟨a1, a2, a3, a4⟩ := h1; unfold K triHalf SpinLabel at *; omega
    have h3' : triHalf x z w = Q - 1 := by
      obtain ⟨a1, a2, a3, a4⟩ := h1
      obtain ⟨b1, b2, b3, b4⟩ := h2
      unfold Q triHalf SpinLabel at *; omega
    have h4' : triPeri w x z + 1 = P := by
      obtain ⟨a1, a2, a3, a4⟩ := h1; unfold P triPeri SpinLabel at *; omega
    rw [h1', h2', h3', h4']
  have hd4 : triangleDeltaSq w (z + 1) (x + 1) =
      ((K.factorial * R.factorial * Q.factorial : ℕ) : ℝ) / (((P + 1).factorial : ℕ) : ℝ) := by
    unfold triangleDeltaSq
    simp only [h1, ite_true]
    have h1' : triHalf w (z + 1) (x + 1) = K := by
      obtain ⟨a1, a2, a3, a4⟩ := h1; unfold K triHalf SpinLabel at *; omega
    have h2' : triHalf w (x + 1) (z + 1) = R := by
      obtain ⟨a1, a2, a3, a4⟩ := h1; unfold R triHalf SpinLabel at *; omega
    have h3' : triHalf (z + 1) (x + 1) w = Q := by
      obtain ⟨a1, a2, a3, a4⟩ := h1; unfold Q triHalf SpinLabel at *; omega
    rw [h1', h2', h3']
  have hQfac : (Q.factorial : ℝ) = (Q : ℝ) * ((Q - 1).factorial : ℝ) := by
    have hq : Q = (Q - 1) + 1 := by omega
    conv_lhs => rw [hq]
    rw [Nat.factorial_succ]
    push_cast
    rw [show ((Q - 1 : ℕ) : ℝ) + 1 = (Q : ℝ) by exact_mod_cast hq.symm]
  have hPfac : (((P + 1).factorial : ℕ) : ℝ) = ((P + 1 : ℕ) : ℝ) * (P.factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hprod_d : triangleDelta 1 x (x + 1) * triangleDelta 1 (z + 1) z *
      triangleDelta w x z * triangleDelta w (z + 1) (x + 1) =
      ((K.factorial * R.factorial * (Q - 1).factorial : ℕ) : ℝ) /
        (((P + 1).factorial : ℕ) : ℝ) *
      Real.sqrt (((Q : ℝ) * ((P + 1 : ℕ) : ℝ)) /
        (((x : ℝ) + 1) * ((x : ℝ) + 2) * ((z : ℝ) + 1) * ((z : ℝ) + 2))) := by
    unfold triangleDelta
    rw [← Real.sqrt_mul (triangleDeltaSq_nonneg _ _ _),
        ← Real.sqrt_mul (mul_nonneg (triangleDeltaSq_nonneg _ _ _) (triangleDeltaSq_nonneg _ _ _)),
        ← Real.sqrt_mul (mul_nonneg (mul_nonneg (triangleDeltaSq_nonneg _ _ _)
          (triangleDeltaSq_nonneg _ _ _)) (triangleDeltaSq_nonneg _ _ _))]
    rw [hd1, hd2, hd3, hd4]
    have hnonneg_c : (0 : ℝ) ≤
        ((K.factorial * R.factorial * (Q - 1).factorial : ℕ) : ℝ) /
          (((P + 1).factorial : ℕ) : ℝ) := by positivity
    rw [← Real.sqrt_sq hnonneg_c, ← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    have hfK : (K.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos K).ne'
    have hfR : (R.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos R).ne'
    have hfQ : ((Q - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hfP : (P.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos P).ne'
    have hP1 : ((P + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hx1 : (x : ℝ) + 1 ≠ 0 := by positivity
    have hx2 : (x : ℝ) + 2 ≠ 0 := by positivity
    have hz1 : (z : ℝ) + 1 ≠ 0 := by positivity
    have hz2 : (z : ℝ) + 2 ≠ 0 := by positivity
    push_cast
    rw [hQfac, hPfac]
    field_simp
    push_cast
    ring
  rw [hprod_d]
  have hfKRQ : ((K.factorial * R.factorial * (Q - 1).factorial : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
      (Nat.factorial_pos _)).ne'
  have hfP1 : (((P + 1).factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  field_simp

theorem racah6j_half_plus_minus_ne_zero {x w z : SpinLabel}
    (h2 : triangleAdmissible w x z) :
    racah6j 1 x (x + 1) w (z + 1) z ≠ 0 := by
  rw [racah6j_half_plus_minus h2]
  apply mul_ne_zero
  · exact pow_ne_zero _ (by norm_num)
  · apply (Real.sqrt_pos.mpr _).ne'
    have hQ : 1 ≤ triHalf (x + 1) (z + 1) w := by
      obtain ⟨b1, b2, b3, b4⟩ := h2
      unfold triHalf SpinLabel at *; omega
    have hQr : (0 : ℝ) < (triHalf (x + 1) (z + 1) w : ℝ) := by exact_mod_cast (by omega : 0 < triHalf (x + 1) (z + 1) w)
    positivity

theorem racah6j_half_plus_plus {x w z : SpinLabel}
    (h1 : triangleAdmissible w z (x + 1))
    (h2 : triangleAdmissible w x (z + 1)) :
    racah6j 1 x (x + 1) w z (z + 1) =
      (-1 : ℝ) ^ (triPeri w (z + 1) x) *
        Real.sqrt ((((triHalf w (x + 1) z : ℕ) : ℝ) *
          (((triHalf w (z + 1) x : ℕ) : ℝ))) /
          (((x : ℝ) + 1) * ((x : ℝ) + 2) * ((z : ℝ) + 1) * ((z : ℝ) + 2))) := by
  have hadm1 : triangleAdmissible 1 x (x + 1) := by
    unfold triangleAdmissible SpinLabel; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  have hadm2 : triangleAdmissible 1 z (z + 1) := by
    unfold triangleAdmissible SpinLabel; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  have htet : tetAdmissible 1 x (x + 1) w z (z + 1) := ⟨hadm1, hadm2, h2, h1⟩
  unfold racah6j
  simp only [htet, ite_true]
  set P := triPeri w (z + 1) x
  set R := triHalf w (x + 1) z
  set K := triHalf w (z + 1) x
  set Q := triHalf (x + 1) z w
  have hR_pos : 1 ≤ R := by
    obtain ⟨a1, a2, a3, a4⟩ := h1
    obtain ⟨b1, b2, b3, b4⟩ := h2
    unfold R triHalf SpinLabel at *; omega
  have hK_pos : 1 ≤ K := by
    obtain ⟨a1, a2, a3, a4⟩ := h1
    obtain ⟨b1, b2, b3, b4⟩ := h2
    unfold K triHalf SpinLabel at *; omega
  have hP_ge1 : x + 1 ≤ P := by
    obtain ⟨a1, a2, a3, a4⟩ := h1; unfold P triPeri SpinLabel at *; omega
  have hP_ge2 : z + 1 ≤ P := by
    obtain ⟨b1, b2, b3, b4⟩ := h2; unfold P triPeri SpinLabel at *; omega
  have hP_le : P ≤ x + z + 1 := by
    obtain ⟨a1, a2, a3, a4⟩ := h1
    obtain ⟨b1, b2, b3, b4⟩ := h2
    unfold P triPeri SpinLabel at *; omega
  have hs1 : triPeri 1 x (x + 1) = x + 1 := by unfold triPeri SpinLabel; omega
  have hs2 : triPeri 1 z (z + 1) = z + 1 := by unfold triPeri SpinLabel; omega
  have hs3 : triPeri w x (z + 1) = P := by
    obtain ⟨b1, b2, b3, b4⟩ := h2; unfold P triPeri SpinLabel at *; omega
  have hs4 : triPeri w z (x + 1) = P := by
    obtain ⟨a1, a2, a3, a4⟩ := h1; unfold P triPeri SpinLabel at *; omega
  have hp1 : quadHalf 1 x w z = P := by
    obtain ⟨b1, b2, b3, b4⟩ := h2; unfold P quadHalf triPeri SpinLabel at *; omega
  have hp2 : quadHalf x (x + 1) z (z + 1) = x + z + 1 := by unfold quadHalf SpinLabel; omega
  have hp3 : quadHalf 1 (x + 1) w (z + 1) = P + 1 := by
    obtain ⟨b1, b2, b3, b4⟩ := h2; unfold P quadHalf triPeri SpinLabel at *; omega
  have hsum : racahSum 1 x (x + 1) w z (z + 1) =
      (-1 : ℝ) ^ P * (((P + 1).factorial : ℕ) : ℝ) /
        ((((K - 1).factorial * (R - 1).factorial * Q.factorial : ℕ) : ℝ)) := by
    unfold racahSum
    simp only [hs1, hs2, hs3, hs4, hp1, hp2, hp3]
    rw [racahSumParams_singleton_of_bounds hP_ge1 hP_ge2 le_rfl le_rfl
      le_rfl hP_le (Nat.le_succ P) (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl)]
    unfold racahTermRaw racahDenom
    have hKsub : P - (x + 1) = K - 1 := by
      obtain ⟨b1, b2, b3, b4⟩ := h2; unfold P K triPeri triHalf SpinLabel at *; omega
    have hRsub : P - (z + 1) = R - 1 := by
      obtain ⟨a1, a2, a3, a4⟩ := h1
      obtain ⟨b1, b2, b3, b4⟩ := h2
      unfold P R triPeri triHalf SpinLabel at *; omega
    have hQsub : x + z + 1 - P = Q := by
      obtain ⟨a1, a2, a3, a4⟩ := h1
      obtain ⟨b1, b2, b3, b4⟩ := h2
      unfold P Q triPeri triHalf SpinLabel at *; omega
    have hP1sub : P + 1 - P = 1 := by omega
    rw [hKsub, hRsub, hQsub, hP1sub, Nat.sub_self, Nat.factorial_zero, Nat.factorial_one]
    simp only [mul_one]
  rw [hsum]
  have hd1 : triangleDeltaSq 1 x (x + 1) = 1 / (((x : ℝ) + 1) * ((x : ℝ) + 2)) :=
    triangleDeltaSq_half_succ x
  have hd2 : triangleDeltaSq 1 z (z + 1) = 1 / (((z : ℝ) + 1) * ((z : ℝ) + 2)) :=
    triangleDeltaSq_half_succ z
  have hd3 : triangleDeltaSq w x (z + 1) =
      (((R - 1).factorial * K.factorial * Q.factorial : ℕ) : ℝ) / (((P + 1).factorial : ℕ) : ℝ) := by
    unfold triangleDeltaSq
    simp only [h2, ite_true]
    have h1' : triHalf w x (z + 1) = R - 1 := by
      obtain ⟨b1, b2, b3, b4⟩ := h2; unfold R triHalf SpinLabel at *; omega
    have h2' : triHalf w (z + 1) x = K := rfl
    have h3' : triHalf x (z + 1) w = Q := by
      obtain ⟨b1, b2, b3, b4⟩ := h2; unfold Q triHalf SpinLabel at *; omega
    rw [h1', h2', h3', hs3]
  have hd4 : triangleDeltaSq w z (x + 1) =
      (((K - 1).factorial * R.factorial * Q.factorial : ℕ) : ℝ) / (((P + 1).factorial : ℕ) : ℝ) := by
    unfold triangleDeltaSq
    simp only [h1, ite_true]
    have h1' : triHalf w z (x + 1) = K - 1 := by
      obtain ⟨a1, a2, a3, a4⟩ := h1; unfold K triHalf SpinLabel at *; omega
    have h2' : triHalf w (x + 1) z = R := rfl
    have h3' : triHalf z (x + 1) w = Q := by
      obtain ⟨a1, a2, a3, a4⟩ := h1; unfold Q triHalf SpinLabel at *; omega
    rw [h1', h2', h3', hs4]
  have hRfac : (R.factorial : ℝ) = (R : ℝ) * ((R - 1).factorial : ℝ) := by
    have hr : R = (R - 1) + 1 := by omega
    conv_lhs => rw [hr]
    rw [Nat.factorial_succ]
    push_cast
    rw [show ((R - 1 : ℕ) : ℝ) + 1 = (R : ℝ) by exact_mod_cast hr.symm]
  have hKfac : (K.factorial : ℝ) = (K : ℝ) * ((K - 1).factorial : ℝ) := by
    have hk : K = (K - 1) + 1 := by omega
    conv_lhs => rw [hk]
    rw [Nat.factorial_succ]
    push_cast
    rw [show ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) by exact_mod_cast hk.symm]
  have hprod_d : triangleDelta 1 x (x + 1) * triangleDelta 1 z (z + 1) *
      triangleDelta w x (z + 1) * triangleDelta w z (x + 1) =
      (((K - 1).factorial * (R - 1).factorial * Q.factorial : ℕ) : ℝ) /
        (((P + 1).factorial : ℕ) : ℝ) *
      Real.sqrt (((R : ℝ) * (K : ℝ)) /
        (((x : ℝ) + 1) * ((x : ℝ) + 2) * ((z : ℝ) + 1) * ((z : ℝ) + 2))) := by
    unfold triangleDelta
    rw [← Real.sqrt_mul (triangleDeltaSq_nonneg _ _ _),
        ← Real.sqrt_mul (mul_nonneg (triangleDeltaSq_nonneg _ _ _) (triangleDeltaSq_nonneg _ _ _)),
        ← Real.sqrt_mul (mul_nonneg (mul_nonneg (triangleDeltaSq_nonneg _ _ _)
          (triangleDeltaSq_nonneg _ _ _)) (triangleDeltaSq_nonneg _ _ _))]
    rw [hd1, hd2, hd3, hd4]
    have hnonneg_c : (0 : ℝ) ≤
        (((K - 1).factorial * (R - 1).factorial * Q.factorial : ℕ) : ℝ) /
          (((P + 1).factorial : ℕ) : ℝ) := by positivity
    rw [← Real.sqrt_sq hnonneg_c, ← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    have hfK : ((K - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hfR : ((R - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hfQ : (Q.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hfP1 : (((P + 1).factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hx1 : (x : ℝ) + 1 ≠ 0 := by positivity
    have hx2 : (x : ℝ) + 2 ≠ 0 := by positivity
    have hz1 : (z : ℝ) + 1 ≠ 0 := by positivity
    have hz2 : (z : ℝ) + 2 ≠ 0 := by positivity
    push_cast
    rw [hRfac, hKfac]
    field_simp
  rw [hprod_d]
  have hfKRQ : (((K - 1).factorial * (R - 1).factorial * Q.factorial : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
      (Nat.factorial_pos _)).ne'
  have hfP1 : (((P + 1).factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  field_simp

theorem racah6j_half_plus_plus_ne_zero {x w z : SpinLabel}
    (h1 : triangleAdmissible w z (x + 1))
    (h2 : triangleAdmissible w x (z + 1)) :
    racah6j 1 x (x + 1) w z (z + 1) ≠ 0 := by
  rw [racah6j_half_plus_plus h1 h2]
  apply mul_ne_zero
  · exact pow_ne_zero _ (by norm_num)
  · apply (Real.sqrt_pos.mpr _).ne'
    have hR : 1 ≤ triHalf w (x + 1) z := by
      obtain ⟨a1, a2, a3, a4⟩ := h1
      obtain ⟨b1, b2, b3, b4⟩ := h2
      unfold triHalf SpinLabel at *; omega
    have hK : 1 ≤ triHalf w (z + 1) x := by
      obtain ⟨a1, a2, a3, a4⟩ := h1
      obtain ⟨b1, b2, b3, b4⟩ := h2
      unfold triHalf SpinLabel at *; omega
    have hRr : (0 : ℝ) < (triHalf w (x + 1) z : ℝ) := by exact_mod_cast (by omega : 0 < triHalf w (x + 1) z)
    have hKr : (0 : ℝ) < (triHalf w (z + 1) x : ℝ) := by exact_mod_cast (by omega : 0 < triHalf w (z + 1) x)
    positivity

theorem racah6j_half_all_triplet : racah6j 1 1 2 1 1 2 = 1 / 6 := by
  have h : tetAdmissible 1 1 2 1 1 2 := by unfold tetAdmissible; decide
  unfold racah6j
  simp only [h, ite_true]
  unfold triangleDelta triangleDeltaSq racahSum racahSumParams racahTerm racahTermRaw racahDenom
    triHalf triPeri quadHalf
  have h1 : triangleAdmissible 1 1 2 := by decide
  simp only [h1, ite_true]
  norm_num [Nat.factorial]
  rw [mul_assoc ((Real.sqrt 6)⁻¹ * (Real.sqrt 6)⁻¹), ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem racah6j_half_all_singlet : racah6j 1 1 0 1 1 0 = -1 / 2 := by
  have h : tetAdmissible 1 1 0 1 1 0 := by unfold tetAdmissible; decide
  unfold racah6j
  simp only [h, ite_true]
  unfold triangleDelta triangleDeltaSq racahSum racahSumParams racahTerm racahTermRaw racahDenom
    triHalf triPeri quadHalf
  have h1 : triangleAdmissible 1 1 0 := by decide
  simp only [h1, ite_true]
  norm_num [Nat.factorial]
  rw [mul_assoc ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹), ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem racah6j_half_mixed : racah6j 1 1 2 1 1 0 = 1 / 2 := by
  have h : tetAdmissible 1 1 2 1 1 0 := by unfold tetAdmissible; decide
  unfold racah6j
  simp only [h, ite_true]
  unfold triangleDelta triangleDeltaSq racahSum racahSumParams racahTerm racahTermRaw racahDenom
    triHalf triPeri quadHalf
  have h1 : triangleAdmissible 1 1 2 := by decide
  have h2 : triangleAdmissible 1 1 0 := by decide
  simp only [h1, h2, ite_true]
  norm_num [Nat.factorial]
  calc (Real.sqrt 6)⁻¹ * (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * (Real.sqrt 6)⁻¹ * 6
      = ((Real.sqrt 6)⁻¹ * (Real.sqrt 6)⁻¹) * ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * 6 := by ring
    _ = 1 / 2 := by
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num),
            ← mul_inv, Real.mul_self_sqrt (by norm_num)]
        norm_num

theorem racah6j_spin1_all : racah6j 2 2 2 2 2 2 = 1 / 6 := by
  have h : tetAdmissible 2 2 2 2 2 2 := by unfold tetAdmissible; decide
  unfold racah6j
  simp only [h, ite_true]
  unfold triangleDelta triangleDeltaSq racahSum racahSumParams racahTerm racahTermRaw racahDenom
    triHalf triPeri quadHalf
  have h1 : triangleAdmissible 2 2 2 := by decide
  simp only [h1, ite_true]
  have hIcc : Finset.Icc 3 4 = {3, 4} := by decide
  norm_num [hIcc, Nat.factorial]
  rw [mul_assoc ((Real.sqrt 24)⁻¹ * (Real.sqrt 24)⁻¹), ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem racah6j_spin1_singlet : racah6j 2 2 0 2 2 0 = 1 / 3 := by
  have h : tetAdmissible 2 2 0 2 2 0 := by unfold tetAdmissible; decide
  unfold racah6j
  simp only [h, ite_true]
  unfold triangleDelta triangleDeltaSq racahSum racahSumParams racahTerm racahTermRaw racahDenom
    triHalf triPeri quadHalf
  have h1 : triangleAdmissible 2 2 0 := by decide
  simp only [h1, ite_true]
  norm_num [Nat.factorial]
  rw [mul_assoc ((Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹), ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem racah6j_spin1_quintet : racah6j 2 2 4 2 2 4 = 1 / 30 := by
  have h : tetAdmissible 2 2 4 2 2 4 := by unfold tetAdmissible; decide
  unfold racah6j
  simp only [h, ite_true]
  unfold triangleDelta triangleDeltaSq racahSum racahSumParams racahTerm racahTermRaw racahDenom
    triHalf triPeri quadHalf
  have h1 : triangleAdmissible 2 2 4 := by decide
  simp only [h1, ite_true]
  norm_num [Nat.factorial]
  rw [mul_assoc ((Real.sqrt 30)⁻¹ * (Real.sqrt 30)⁻¹), ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem racah6j_spin1_mixed : racah6j 2 2 2 2 2 4 = 1 / 6 := by
  have h : tetAdmissible 2 2 2 2 2 4 := by unfold tetAdmissible; decide
  unfold racah6j
  simp only [h, ite_true]
  unfold triangleDelta triangleDeltaSq racahSum racahSumParams racahTerm racahTermRaw racahDenom
    triHalf triPeri quadHalf
  have h1 : triangleAdmissible 2 2 2 := by decide
  have h2 : triangleAdmissible 2 2 4 := by decide
  simp only [h1, h2, ite_true]
  norm_num [Nat.factorial]
  calc (Real.sqrt 24)⁻¹ * (Real.sqrt 30)⁻¹ * (Real.sqrt 30)⁻¹ * (Real.sqrt 24)⁻¹ * 120
      = ((Real.sqrt 24)⁻¹ * (Real.sqrt 24)⁻¹) * ((Real.sqrt 30)⁻¹ * (Real.sqrt 30)⁻¹) * 120 := by
        ring
    _ = 1 / 6 := by
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num),
            ← mul_inv, Real.mul_self_sqrt (by norm_num)]
        norm_num

private def caseAGRaw (s₁ s₂ s₃ s₄ p₁ p₂ p₃ t : ℕ) : ℝ :=
  (-1 : ℝ) ^ t * (((t + 1).factorial : ℕ) : ℝ) /
    (((t - s₁).factorial * (t + 1 - s₂).factorial * (t - s₃).factorial * (t - s₄).factorial *
      (p₁ - (t + 1)).factorial * (p₂ - (t + 1)).factorial * (p₃ - (t + 1)).factorial : ℕ) : ℝ)

private def caseAG (s₁ s₂ s₃ s₄ p₁ p₂ p₃ t : ℕ) : ℝ :=
  if s₁ ≤ t ∧ s₂ ≤ t + 1 ∧ s₃ ≤ t ∧ s₄ ≤ t ∧ t + 1 ≤ p₁ ∧ t + 1 ≤ p₂ ∧ t + 1 ≤ p₃ then
    caseAGRaw s₁ s₂ s₃ s₄ p₁ p₂ p₃ t
  else 0

private lemma caseAG_of_bounds {s₁ s₂ s₃ s₄ p₁ p₂ p₃ t : ℕ}
    (h : s₁ ≤ t ∧ s₂ ≤ t + 1 ∧ s₃ ≤ t ∧ s₄ ≤ t ∧ t + 1 ≤ p₁ ∧ t + 1 ≤ p₂ ∧ t + 1 ≤ p₃) :
    caseAG s₁ s₂ s₃ s₄ p₁ p₂ p₃ t = caseAGRaw s₁ s₂ s₃ s₄ p₁ p₂ p₃ t := by
  unfold caseAG; simp [h]

private lemma caseAG_of_not_bounds {s₁ s₂ s₃ s₄ p₁ p₂ p₃ t : ℕ}
    (h : ¬ (s₁ ≤ t ∧ s₂ ≤ t + 1 ∧ s₃ ≤ t ∧ s₄ ≤ t ∧ t + 1 ≤ p₁ ∧ t + 1 ≤ p₂ ∧ t + 1 ≤ p₃)) :
    caseAG s₁ s₂ s₃ s₄ p₁ p₂ p₃ t = 0 := by
  unfold caseAG
  rw [ite_eq_right_iff]
  intro hc
  exact (h hc).elim

private def caseABase (s₁ s₂ s₃ s₄ p₁ p₂ p₃ t : ℕ) : ℝ :=
  (-1 : ℝ) ^ t * ((t.factorial : ℕ) : ℝ) /
    (((t - s₁).factorial * (t + 1 - s₂).factorial * (t - s₃).factorial * (t - s₄).factorial *
      (p₁ - t).factorial * (p₂ - t).factorial * (p₃ - t).factorial : ℕ) : ℝ)

private lemma nat_factorial_sub_succ {a b : ℕ} (hle : b ≤ a) (h : b + 1 ≤ a) :
    ((a - b).factorial : ℝ) = ((a : ℝ) - (b : ℝ)) * ((a - (b + 1)).factorial : ℝ) := by
  have heq : a - b = (a - (b + 1)) + 1 := by omega
  conv_lhs => rw [heq]
  rw [Nat.factorial_succ]
  push_cast
  have hcast : ((a - (b + 1) : ℕ) : ℝ) + 1 = (a : ℝ) - (b : ℝ) := by
    have hc : ((a - b : ℕ) : ℝ) = (a : ℝ) - (b : ℝ) := Nat.cast_sub hle
    rw [← hc, heq]
    push_cast
    ring
  rw [hcast]

private lemma nat_factorial_sub_succ_left {a b : ℕ} (h : b ≤ a) :
    (((a - b) + 1).factorial : ℝ) = ((a : ℝ) + 1 - (b : ℝ)) * ((a - b).factorial : ℝ) := by
  rw [Nat.factorial_succ]
  push_cast
  have hc : ((a - b : ℕ) : ℝ) = (a : ℝ) - (b : ℝ) := Nat.cast_sub h
  rw [hc]
  ring

private lemma racahTerm_caseA_pointwise (s₁ s₂ s₃ s₄ p₁ p₂ p₃ t : ℕ)
    (hs1 : 1 ≤ s₁) (hs2 : 1 ≤ s₂) (hs4 : 1 ≤ s₄)
    (hp1 : 1 ≤ p₁) (hp2 : 1 ≤ p₂) (hp3 : 1 ≤ p₃)
    (hbal : s₁ + s₂ + s₃ + s₄ = p₁ + p₂ + p₃) :
    (((s₁ : ℝ) + (s₄ : ℝ) - (p₁ : ℝ) + 1) * ((p₁ : ℝ) - (s₃ : ℝ)) *
      racahTerm s₁ s₂ s₃ s₄ p₁ p₂ p₃ t +
    ((s₁ : ℝ) + 1) * ((s₄ : ℝ) + 1) *
      (if t = 0 then 0 else racahTerm (s₁ - 1) (s₂ - 1) s₃ (s₄ - 1) (p₁ - 1) (p₂ - 1) (p₃ - 1) (t - 1)) -
    ((p₂ : ℝ) - (s₂ : ℝ) + 1) * ((p₃ : ℝ) - (s₂ : ℝ) + 1) *
      racahTerm s₁ (s₂ - 1) s₃ s₄ (p₁ - 1) p₂ p₃ t) =
    (if t = 0 then 0 else caseAG s₁ s₂ s₃ s₄ p₁ p₂ p₃ (t - 1)) -
      caseAG s₁ s₂ s₃ s₄ p₁ p₂ p₃ t := by
  by_cases hdom : s₁ ≤ t ∧ s₂ ≤ t + 1 ∧ s₃ ≤ t ∧ s₄ ≤ t ∧ t ≤ p₁ ∧ t ≤ p₂ ∧ t ≤ p₃
  · have htpos : 1 ≤ t := by omega
    have ht0 : t ≠ 0 := by omega
    simp only [ht0, ite_false]
    set B := caseABase s₁ s₂ s₃ s₄ p₁ p₂ p₃ t
    have hfac_t : (((t + 1).factorial : ℕ) : ℝ) = ((t : ℝ) + 1) * (t.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hden_ne : (((t - s₁).factorial * (t + 1 - s₂).factorial * (t - s₃).factorial *
        (t - s₄).factorial * (p₁ - t).factorial * (p₂ - t).factorial * (p₃ - t).factorial : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (by
        repeat apply Nat.mul_pos
        all_goals exact Nat.factorial_pos _ : 0 < _).ne'
    have hT : racahTerm s₁ s₂ s₃ s₄ p₁ p₂ p₃ t =
        ((t : ℝ) + 1) * ((t : ℝ) + 1 - (s₂ : ℝ)) * B := by
      by_cases h2 : s₂ ≤ t
      · rw [racahTerm_of_bounds (by omega)]
        unfold racahTermRaw B caseABase racahDenom
        rw [show t + 1 - s₂ = (t - s₂) + 1 by omega]
        push_cast
        rw [hfac_t, nat_factorial_sub_succ_left h2]
        have hnz1 : ((t - s₁).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hnz2 : ((t - s₂).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hnz3 : ((t - s₃).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hnz4 : ((t - s₄).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hnz5 : ((p₁ - t).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hnz6 : ((p₂ - t).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hnz7 : ((p₃ - t).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hnz8 : ((t : ℝ) + 1 - (s₂ : ℝ)) ≠ 0 := by
          have : (s₂ : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr h2; linarith
        field_simp
      · rw [racahTerm_of_not_bounds (by omega)]
        have heq : s₂ = t + 1 := by omega
        have heqr : (s₂ : ℝ) = (t : ℝ) + 1 := by exact_mod_cast heq
        rw [heqr]; ring
    have hSm : racahTerm (s₁ - 1) (s₂ - 1) s₃ (s₄ - 1) (p₁ - 1) (p₂ - 1) (p₃ - 1) (t - 1) =
        -((t : ℝ) - (s₃ : ℝ)) * ((t : ℝ) + 1 - (s₂ : ℝ)) * B := by
      by_cases h23 : s₂ ≤ t ∧ s₃ < t
      · rw [racahTerm_of_bounds (by omega)]
        unfold racahTermRaw B caseABase racahDenom
        have he1 : t - 1 - (s₁ - 1) = t - s₁ := by omega
        have he2 : t - 1 - (s₂ - 1) = t - s₂ := by omega
        have he3 : t - 1 - s₃ = t - (s₃ + 1) := by omega
        have he4 : t - 1 - (s₄ - 1) = t - s₄ := by omega
        have he2' : t + 1 - s₂ = (t - s₂) + 1 := by omega
        have hp1e : p₁ - 1 - (t - 1) = p₁ - t := by omega
        have hp2e : p₂ - 1 - (t - 1) = p₂ - t := by omega
        have hp3e : p₃ - 1 - (t - 1) = p₃ - t := by omega
        have hts : t - 1 + 1 = t := by omega
        have hpow : (-1 : ℝ) ^ (t - 1) = -((-1 : ℝ) ^ t) := by
          conv_rhs => rw [show t = (t - 1) + 1 by omega, pow_succ]
          ring
        rw [he1, he2, he3, he4, he2', hp1e, hp2e, hp3e, hts, hpow]
        push_cast
        rw [nat_factorial_sub_succ_left h23.1,
            nat_factorial_sub_succ (by omega : s₃ ≤ t) (by omega : s₃ + 1 ≤ t)]
        have hnz1 : ((t - s₁).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hnz2 : ((t - s₂).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hnz3 : ((t - (s₃ + 1)).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hnz4 : ((t - s₄).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hnz5 : ((p₁ - t).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hnz6 : ((p₂ - t).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hnz7 : ((p₃ - t).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hnz8 : ((t : ℝ) + 1 - (s₂ : ℝ)) ≠ 0 := by
          have : (s₂ : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr h23.1; linarith
        have hnz9 : ((t : ℝ) - (s₃ : ℝ)) ≠ 0 := by
          have : (s₃ : ℝ) < (t : ℝ) := Nat.cast_lt.mpr h23.2; linarith
        field_simp
      · rw [racahTerm_of_not_bounds (by omega)]
        have hor : s₂ = t + 1 ∨ t = s₃ := by omega
        rcases hor with h2 | h3
        · have : (s₂ : ℝ) = (t : ℝ) + 1 := by exact_mod_cast h2
          rw [this]; ring
        · have : (t : ℝ) = (s₃ : ℝ) := by exact_mod_cast h3
          rw [this]; ring
    have hSp : racahTerm s₁ (s₂ - 1) s₃ s₄ (p₁ - 1) p₂ p₃ t =
        ((t : ℝ) + 1) * ((p₁ : ℝ) - (t : ℝ)) * B := by
      by_cases hlt1 : t < p₁
      · rw [racahTerm_of_bounds (by omega)]
        unfold racahTermRaw B caseABase racahDenom
        have he2 : t - (s₂ - 1) = t + 1 - s₂ := by omega
        have hp1s : p₁ - 1 - t = p₁ - (t + 1) := by omega
        rw [he2, hp1s]
        push_cast
        rw [hfac_t, nat_factorial_sub_succ (by omega : t ≤ p₁) (by omega : t + 1 ≤ p₁)]
        have hnz1 : ((t - s₁).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hnz2 : ((t + 1 - s₂).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hnz3 : ((t - s₃).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hnz4 : ((t - s₄).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hnz5 : ((p₁ - (t + 1)).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hnz6 : ((p₂ - t).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hnz7 : ((p₃ - t).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hnz8 : ((p₁ : ℝ) - (t : ℝ)) ≠ 0 := by
          have : (t : ℝ) < (p₁ : ℝ) := Nat.cast_lt.mpr hlt1; linarith
        field_simp
      · rw [racahTerm_of_not_bounds (by omega)]
        have : (t : ℝ) = (p₁ : ℝ) := by exact_mod_cast (by omega : t = p₁)
        rw [this]; ring
    have hGt : caseAG s₁ s₂ s₃ s₄ p₁ p₂ p₃ t =
        ((t : ℝ) + 1) * ((p₁ : ℝ) - (t : ℝ)) * ((p₂ : ℝ) - (t : ℝ)) * ((p₃ : ℝ) - (t : ℝ)) * B := by
      by_cases hlt : t < p₁ ∧ t < p₂ ∧ t < p₃
      · rw [caseAG_of_bounds (by omega)]
        unfold caseAGRaw B caseABase
        push_cast
        rw [hfac_t,
            nat_factorial_sub_succ (by omega : t ≤ p₁) (by omega : t + 1 ≤ p₁),
            nat_factorial_sub_succ (by omega : t ≤ p₂) (by omega : t + 1 ≤ p₂),
            nat_factorial_sub_succ (by omega : t ≤ p₃) (by omega : t + 1 ≤ p₃)]
        have hnz1 : ((t - s₁).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hnz2 : ((t + 1 - s₂).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hnz3 : ((t - s₃).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hnz4 : ((t - s₄).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hnz5 : ((p₁ - (t + 1)).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hnz6 : ((p₂ - (t + 1)).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hnz7 : ((p₃ - (t + 1)).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hp1n : (p₁ : ℝ) - (t : ℝ) ≠ 0 := by
          have : (t : ℝ) < (p₁ : ℝ) := Nat.cast_lt.mpr hlt.1; linarith
        have hp2n : (p₂ : ℝ) - (t : ℝ) ≠ 0 := by
          have : (t : ℝ) < (p₂ : ℝ) := Nat.cast_lt.mpr hlt.2.1; linarith
        have hp3n : (p₃ : ℝ) - (t : ℝ) ≠ 0 := by
          have : (t : ℝ) < (p₃ : ℝ) := Nat.cast_lt.mpr hlt.2.2; linarith
        field_simp
      · rw [caseAG_of_not_bounds (by omega)]
        have hor : t = p₁ ∨ t = p₂ ∨ t = p₃ := by omega
        rcases hor with h | h | h
        · have : (t : ℝ) = (p₁ : ℝ) := by exact_mod_cast h
          rw [this]; ring
        · have : (t : ℝ) = (p₂ : ℝ) := by exact_mod_cast h
          rw [this]; ring
        · have : (t : ℝ) = (p₃ : ℝ) := by exact_mod_cast h
          rw [this]; ring
    have hGm : caseAG s₁ s₂ s₃ s₄ p₁ p₂ p₃ (t - 1) =
        -((t : ℝ) - (s₁ : ℝ)) * ((t : ℝ) + 1 - (s₂ : ℝ)) * ((t : ℝ) - (s₃ : ℝ)) *
          ((t : ℝ) - (s₄ : ℝ)) * B := by
      by_cases hgt : s₁ < t ∧ s₂ ≤ t ∧ s₃ < t ∧ s₄ < t
      · rw [caseAG_of_bounds (by omega)]
        unfold caseAGRaw B caseABase
        have he1 : t - 1 - s₁ = t - (s₁ + 1) := by omega
        have he2 : t - 1 + 1 - s₂ = t - s₂ := by omega
        have he2' : t + 1 - s₂ = (t - s₂) + 1 := by omega
        have he3 : t - 1 - s₃ = t - (s₃ + 1) := by omega
        have he4 : t - 1 - s₄ = t - (s₄ + 1) := by omega
        have hp1e : p₁ - (t - 1 + 1) = p₁ - t := by omega
        have hp2e : p₂ - (t - 1 + 1) = p₂ - t := by omega
        have hp3e : p₃ - (t - 1 + 1) = p₃ - t := by omega
        have hts : t - 1 + 1 = t := by omega
        have hpow : (-1 : ℝ) ^ (t - 1) = -((-1 : ℝ) ^ t) := by
          conv_rhs => rw [show t = (t - 1) + 1 by omega, pow_succ]
          ring
        rw [he1, he2, he2', he3, he4, hp1e, hp2e, hp3e, hts, hpow]
        push_cast
        rw [nat_factorial_sub_succ (by omega : s₁ ≤ t) (by omega : s₁ + 1 ≤ t),
            nat_factorial_sub_succ_left hgt.2.1,
            nat_factorial_sub_succ (by omega : s₃ ≤ t) (by omega : s₃ + 1 ≤ t),
            nat_factorial_sub_succ (by omega : s₄ ≤ t) (by omega : s₄ + 1 ≤ t)]
        have hnz1 : ((t - (s₁ + 1)).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hnz2 : ((t - s₂).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hnz3 : ((t - (s₃ + 1)).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hnz4 : ((t - (s₄ + 1)).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hnz5 : ((p₁ - t).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hnz6 : ((p₂ - t).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hnz7 : ((p₃ - t).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hs1n : (t : ℝ) - (s₁ : ℝ) ≠ 0 := by
          have : (s₁ : ℝ) < (t : ℝ) := Nat.cast_lt.mpr hgt.1; linarith
        have hs2n : (t : ℝ) + 1 - (s₂ : ℝ) ≠ 0 := by
          have : (s₂ : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hgt.2.1; linarith
        have hs3n : (t : ℝ) - (s₃ : ℝ) ≠ 0 := by
          have : (s₃ : ℝ) < (t : ℝ) := Nat.cast_lt.mpr hgt.2.2.1; linarith
        have hs4n : (t : ℝ) - (s₄ : ℝ) ≠ 0 := by
          have : (s₄ : ℝ) < (t : ℝ) := Nat.cast_lt.mpr hgt.2.2.2; linarith
        field_simp
      · rw [caseAG_of_not_bounds (by omega)]
        have hor : t = s₁ ∨ s₂ = t + 1 ∨ t = s₃ ∨ t = s₄ := by omega
        rcases hor with h | h | h | h
        · have : (t : ℝ) = (s₁ : ℝ) := by exact_mod_cast h
          rw [this]; ring
        · have : (s₂ : ℝ) = (t : ℝ) + 1 := by exact_mod_cast h
          rw [this]; ring
        · have : (t : ℝ) = (s₃ : ℝ) := by exact_mod_cast h
          rw [this]; ring
        · have : (t : ℝ) = (s₄ : ℝ) := by exact_mod_cast h
          rw [this]; ring
    rw [hT, hSm, hSp, hGt, hGm]
    have hbalR : (s₁ : ℝ) + (s₂ : ℝ) + (s₃ : ℝ) + (s₄ : ℝ) = (p₁ : ℝ) + (p₂ : ℝ) + (p₃ : ℝ) := by
      exact_mod_cast hbal
    have hp3R : (p₃ : ℝ) = (s₁ : ℝ) + (s₂ : ℝ) + (s₃ : ℝ) + (s₄ : ℝ) - (p₁ : ℝ) - (p₂ : ℝ) := by
      linarith
    rw [hp3R]
    ring
  · have hT0 : racahTerm s₁ s₂ s₃ s₄ p₁ p₂ p₃ t = 0 := by
      unfold racahTerm
      have : ¬ (s₁ ≤ t ∧ s₂ ≤ t ∧ s₃ ≤ t ∧ s₄ ≤ t ∧ t ≤ p₁ ∧ t ≤ p₂ ∧ t ≤ p₃) := by omega
      simp only [this, ite_false]
    have hSm0 : (if t = 0 then 0 else
        racahTerm (s₁ - 1) (s₂ - 1) s₃ (s₄ - 1) (p₁ - 1) (p₂ - 1) (p₃ - 1) (t - 1)) = 0 := by
      split_ifs with ht
      · rfl
      · unfold racahTerm
        have : ¬ (s₁ - 1 ≤ t - 1 ∧ s₂ - 1 ≤ t - 1 ∧ s₃ ≤ t - 1 ∧ s₄ - 1 ≤ t - 1 ∧
            t - 1 ≤ p₁ - 1 ∧ t - 1 ≤ p₂ - 1 ∧ t - 1 ≤ p₃ - 1) := by omega
        simp only [this, ite_false]
    have hSp0 : racahTerm s₁ (s₂ - 1) s₃ s₄ (p₁ - 1) p₂ p₃ t = 0 := by
      unfold racahTerm
      have : ¬ (s₁ ≤ t ∧ s₂ - 1 ≤ t ∧ s₃ ≤ t ∧ s₄ ≤ t ∧ t ≤ p₁ - 1 ∧ t ≤ p₂ ∧ t ≤ p₃) := by omega
      simp only [this, ite_false]
    have hGt0 : caseAG s₁ s₂ s₃ s₄ p₁ p₂ p₃ t = 0 := by
      unfold caseAG
      have : ¬ (s₁ ≤ t ∧ s₂ ≤ t + 1 ∧ s₃ ≤ t ∧ s₄ ≤ t ∧
          t + 1 ≤ p₁ ∧ t + 1 ≤ p₂ ∧ t + 1 ≤ p₃) := by omega
      simp only [this, ite_false]
    have hGm0 : (if t = 0 then 0 else caseAG s₁ s₂ s₃ s₄ p₁ p₂ p₃ (t - 1)) = 0 := by
      split_ifs with ht
      · rfl
      · unfold caseAG
        have : ¬ (s₁ ≤ t - 1 ∧ s₂ ≤ t - 1 + 1 ∧ s₃ ≤ t - 1 ∧ s₄ ≤ t - 1 ∧
            t - 1 + 1 ≤ p₁ ∧ t - 1 + 1 ≤ p₂ ∧ t - 1 + 1 ≤ p₃) := by omega
        simp only [this, ite_false]
    rw [hT0, hSm0, hSp0, hGt0, hGm0]
    ring

theorem racahSumParams_caseA (s₁ s₂ s₃ s₄ p₁ p₂ p₃ : ℕ)
    (hs1 : 1 ≤ s₁) (hs2 : 1 ≤ s₂) (hs4 : 1 ≤ s₄)
    (hp1 : 1 ≤ p₁) (hp2 : 1 ≤ p₂) (hp3 : 1 ≤ p₃)
    (hbal : s₁ + s₂ + s₃ + s₄ = p₁ + p₂ + p₃) :
    ((s₁ : ℝ) + (s₄ : ℝ) - (p₁ : ℝ) + 1) * ((p₁ : ℝ) - (s₃ : ℝ)) *
      racahSumParams s₁ s₂ s₃ s₄ p₁ p₂ p₃ =
    -((s₁ : ℝ) + 1) * ((s₄ : ℝ) + 1) *
      racahSumParams (s₁ - 1) (s₂ - 1) s₃ (s₄ - 1) (p₁ - 1) (p₂ - 1) (p₃ - 1) +
    ((p₂ : ℝ) - (s₂ : ℝ) + 1) * ((p₃ : ℝ) - (s₂ : ℝ) + 1) *
      racahSumParams s₁ (s₂ - 1) s₃ s₄ (p₁ - 1) p₂ p₃ := by
  let N := p₁ + p₂ + p₃ + 2
  have hT_eq : racahSumParams s₁ s₂ s₃ s₄ p₁ p₂ p₃ =
      ∑ t ∈ Finset.range N, racahTerm s₁ s₂ s₃ s₄ p₁ p₂ p₃ t :=
    racahSumParams_eq_sum_range _ _ _ _ _ _ _ N (by omega)
  have hSp_eq : racahSumParams s₁ (s₂ - 1) s₃ s₄ (p₁ - 1) p₂ p₃ =
      ∑ t ∈ Finset.range N, racahTerm s₁ (s₂ - 1) s₃ s₄ (p₁ - 1) p₂ p₃ t :=
    racahSumParams_eq_sum_range _ _ _ _ _ _ _ N (by omega)
  have hSm_eq : racahSumParams (s₁ - 1) (s₂ - 1) s₃ (s₄ - 1) (p₁ - 1) (p₂ - 1) (p₃ - 1) =
      ∑ t ∈ Finset.range N,
        (if t = 0 then 0 else
          racahTerm (s₁ - 1) (s₂ - 1) s₃ (s₄ - 1) (p₁ - 1) (p₂ - 1) (p₃ - 1) (t - 1)) := by
    rw [racahSumParams_eq_sum_range _ _ _ _ _ _ _ (N - 1) (by omega)]
    rw [show N = (N - 1) + 1 by omega, Finset.sum_range_succ']
    simp
  have hsum_zero : ∑ t ∈ Finset.range N,
      ((if t = 0 then 0 else caseAG s₁ s₂ s₃ s₄ p₁ p₂ p₃ (t - 1)) -
        caseAG s₁ s₂ s₃ s₄ p₁ p₂ p₃ t) = 0 := by
    have htele : ∀ M : ℕ, ∑ t ∈ Finset.range M,
        ((if t = 0 then 0 else caseAG s₁ s₂ s₃ s₄ p₁ p₂ p₃ (t - 1)) -
          caseAG s₁ s₂ s₃ s₄ p₁ p₂ p₃ t) =
        if M = 0 then 0 else -caseAG s₁ s₂ s₃ s₄ p₁ p₂ p₃ (M - 1) := by
      intro M
      induction M with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        cases k with
        | zero => simp [caseAG, show ¬ (s₁ ≤ 0) by omega]
        | succ m => simp; ring
    rw [htele N]
    have hN0 : N ≠ 0 := by omega
    simp only [hN0, ite_false]
    unfold caseAG
    have : ¬ (s₁ ≤ N - 1 ∧ s₂ ≤ N - 1 + 1 ∧ s₃ ≤ N - 1 ∧ s₄ ≤ N - 1 ∧
        N - 1 + 1 ≤ p₁ ∧ N - 1 + 1 ≤ p₂ ∧ N - 1 + 1 ≤ p₃) := by omega
    simp only [this, ite_false, neg_zero]
  have hcomb : ∑ t ∈ Finset.range N,
      (((s₁ : ℝ) + (s₄ : ℝ) - (p₁ : ℝ) + 1) * ((p₁ : ℝ) - (s₃ : ℝ)) *
          racahTerm s₁ s₂ s₃ s₄ p₁ p₂ p₃ t +
        ((s₁ : ℝ) + 1) * ((s₄ : ℝ) + 1) *
          (if t = 0 then 0 else
            racahTerm (s₁ - 1) (s₂ - 1) s₃ (s₄ - 1) (p₁ - 1) (p₂ - 1) (p₃ - 1) (t - 1)) -
        ((p₂ : ℝ) - (s₂ : ℝ) + 1) * ((p₃ : ℝ) - (s₂ : ℝ) + 1) *
          racahTerm s₁ (s₂ - 1) s₃ s₄ (p₁ - 1) p₂ p₃ t) = 0 := by
    calc _ = ∑ t ∈ Finset.range N,
          ((if t = 0 then 0 else caseAG s₁ s₂ s₃ s₄ p₁ p₂ p₃ (t - 1)) -
            caseAG s₁ s₂ s₃ s₄ p₁ p₂ p₃ t) :=
          Finset.sum_congr rfl fun t _ =>
            racahTerm_caseA_pointwise s₁ s₂ s₃ s₄ p₁ p₂ p₃ t hs1 hs2 hs4 hp1 hp2 hp3 hbal
      _ = 0 := hsum_zero
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      ← hT_eq, ← hSm_eq, ← hSp_eq] at hcomb
  linarith

theorem racahSumParams_caseB_stretched (s₁ s₂ s₃ s₄ p₁ p₂ p₃ : ℕ)
    (hs1 : s₁ + 1 ≤ p₁) (hs2 : s₂ ≤ p₁) (hs4 : s₄ ≤ p₁)
    (hp1_eq : p₁ = s₃) (hp2 : p₁ ≤ p₂) (hp3 : p₁ ≤ p₃ + 1)
    (hbal : (s₁ + 1) + s₂ + s₃ + s₄ = p₁ + p₂ + (p₃ + 1)) :
    ((((s₁ + 1 : ℕ) : ℝ) + (s₄ : ℝ) - (p₁ : ℝ) + 1) * (((p₃ + 1 : ℕ) : ℝ) - (s₄ : ℝ))) *
      racahSumParams (s₁ + 1) s₂ s₃ s₄ p₁ p₂ (p₃ + 1) =
    ((((s₁ + 1 : ℕ) : ℝ) + 1) * ((p₁ : ℝ) - ((s₁ + 1 : ℕ) : ℝ) + 1)) *
      racahSumParams s₁ s₂ s₃ s₄ p₁ p₂ p₃ +
    (((p₂ : ℝ) - (s₂ : ℝ) + 1) * ((p₂ : ℝ) - (s₃ : ℝ) + 1)) *
      racahSumParams (s₁ + 1) s₂ s₃ (s₄ + 1) p₁ (p₂ + 1) (p₃ + 1) := by
  have hT_val : racahSumParams (s₁ + 1) s₂ s₃ s₄ p₁ p₂ (p₃ + 1) =
      (-1 : ℝ) ^ p₁ * (((p₁ + 1).factorial : ℕ) : ℝ) /
        (((p₁ - (s₁ + 1)).factorial * (p₁ - s₂).factorial * (p₁ - s₄).factorial *
          (p₂ - p₁).factorial * (p₃ + 1 - p₁).factorial : ℕ) : ℝ) := by
    rw [racahSumParams_singleton_of_bounds hs1 hs2 (by omega) hs4 le_rfl hp2 hp3
      (Or.inr (Or.inr (Or.inl hp1_eq.symm))) (Or.inl rfl)]
    unfold racahTermRaw racahDenom
    simp only [hp1_eq, Nat.sub_self, Nat.factorial_zero, mul_one]
  set T := racahSumParams (s₁ + 1) s₂ s₃ s₄ p₁ p₂ (p₃ + 1)
  have hSm : ((p₁ : ℝ) - ((s₁ + 1 : ℕ) : ℝ) + 1) *
      racahSumParams s₁ s₂ s₃ s₄ p₁ p₂ p₃ =
      (((p₃ + 1 : ℕ) : ℝ) - (p₁ : ℝ)) * T := by
    by_cases hlt : p₁ < p₃ + 1
    · rw [racahSumParams_singleton_of_bounds (by omega) hs2 (by omega) hs4 le_rfl hp2 (by omega)
        (Or.inr (Or.inr (Or.inl hp1_eq.symm))) (Or.inl rfl)]
      unfold racahTermRaw racahDenom
      rw [show T = _ from hT_val]
      simp only [hp1_eq, Nat.sub_self, Nat.factorial_zero, mul_one]
      have he1 : s₃ - s₁ = (s₃ - (s₁ + 1)) + 1 := by omega
      have he3 : p₃ - s₃ = p₃ + 1 - (s₃ + 1) := by omega
      rw [he1, he3]
      push_cast
      rw [nat_factorial_sub_succ_left (by omega : s₁ + 1 ≤ s₃),
          nat_factorial_sub_succ (by omega : s₃ ≤ p₃ + 1) (by omega : s₃ + 1 ≤ p₃ + 1)]
      have hnz1 : ((s₃ - (s₁ + 1)).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      have hnz2 : ((s₃ - s₂).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      have hnz4 : ((s₃ - s₄).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      have hnz5 : ((p₂ - s₃).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      have hnz6 : ((p₃ + 1 - (s₃ + 1)).factorial : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.factorial_pos _).ne'
      have hnz7 : (s₃ : ℝ) + 1 - (((s₁ + 1 : ℕ) : ℝ)) ≠ 0 := by
        have : ((s₁ + 1 : ℕ) : ℝ) ≤ (s₃ : ℝ) := Nat.cast_le.mpr (by omega); linarith
      have hnz8 : ((p₃ + 1 : ℕ) : ℝ) - (s₃ : ℝ) ≠ 0 := by
        have : (s₃ : ℝ) < ((p₃ + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega); linarith
      push_cast at hnz7 hnz8 ⊢
      field_simp
      ring
    · have hgt : min p₁ (min p₂ p₃) < max (max s₁ s₂) (max s₃ s₄) := by
        have h1 : min p₁ (min p₂ p₃) ≤ p₃ :=
          le_trans (min_le_right _ _) (min_le_right _ _)
        have h2 : s₃ ≤ max (max s₁ s₂) (max s₃ s₄) :=
          le_trans (le_max_left _ _) (le_max_right _ _)
        omega
      rw [racahSumParams_eq_zero_of_gt hgt]
      have : ((p₃ + 1 : ℕ) : ℝ) = (p₁ : ℝ) := by exact_mod_cast (by omega : p₃ + 1 = p₁)
      rw [this]; ring
  have hSp : ((p₂ : ℝ) - (s₃ : ℝ) + 1) *
      racahSumParams (s₁ + 1) s₂ s₃ (s₄ + 1) p₁ (p₂ + 1) (p₃ + 1) =
      ((p₁ : ℝ) - (s₄ : ℝ)) * T := by
    by_cases hlt : s₄ < p₁
    · rw [racahSumParams_singleton_of_bounds hs1 hs2 (by omega) (by omega) le_rfl (by omega) hp3
        (Or.inr (Or.inr (Or.inl hp1_eq.symm))) (Or.inl rfl)]
      unfold racahTermRaw racahDenom
      rw [show T = _ from hT_val]
      simp only [hp1_eq, Nat.sub_self, Nat.factorial_zero, mul_one]
      have he2 : p₂ + 1 - s₃ = (p₂ - s₃) + 1 := by omega
      rw [he2]
      push_cast
      rw [nat_factorial_sub_succ (by omega : s₄ ≤ s₃) (by omega : s₄ + 1 ≤ s₃),
          nat_factorial_sub_succ_left (by omega : s₃ ≤ p₂)]
      have hnz1 : ((s₃ - (s₁ + 1)).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      have hnz2 : ((s₃ - s₂).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      have hnz4 : ((s₃ - (s₄ + 1)).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      have hnz5 : ((p₂ - s₃).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      have hnz6 : ((p₃ + 1 - s₃).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      have hnz7 : (p₂ : ℝ) + 1 - (s₃ : ℝ) ≠ 0 := by
        have : (s₃ : ℝ) ≤ (p₂ : ℝ) := Nat.cast_le.mpr (by omega); linarith
      have hnz8 : (s₃ : ℝ) - (s₄ : ℝ) ≠ 0 := by
        have : (s₄ : ℝ) < (s₃ : ℝ) := Nat.cast_lt.mpr (by omega); linarith
      field_simp
      ring
    · have hgt : min p₁ (min (p₂ + 1) (p₃ + 1)) < max (max (s₁ + 1) s₂) (max s₃ (s₄ + 1)) := by
        have h1 : min p₁ (min (p₂ + 1) (p₃ + 1)) ≤ p₁ := min_le_left _ _
        have h2 : s₄ + 1 ≤ max (max (s₁ + 1) s₂) (max s₃ (s₄ + 1)) :=
          le_trans (le_max_right _ _) (le_max_right _ _)
        omega
      rw [racahSumParams_eq_zero_of_gt hgt]
      have : (s₄ : ℝ) = (p₁ : ℝ) := by exact_mod_cast (by omega : s₄ = p₁)
      rw [this]; ring
  have h1 : (((s₁ + 1 : ℕ) : ℝ) + 1) * ((p₁ : ℝ) - ((s₁ + 1 : ℕ) : ℝ) + 1) *
      racahSumParams s₁ s₂ s₃ s₄ p₁ p₂ p₃ =
      (((s₁ + 1 : ℕ) : ℝ) + 1) * (((p₃ + 1 : ℕ) : ℝ) - (p₁ : ℝ)) * T := by
    calc _ = (((s₁ + 1 : ℕ) : ℝ) + 1) * (((p₁ : ℝ) - ((s₁ + 1 : ℕ) : ℝ) + 1) *
          racahSumParams s₁ s₂ s₃ s₄ p₁ p₂ p₃) := by ring
      _ = (((s₁ + 1 : ℕ) : ℝ) + 1) * ((((p₃ + 1 : ℕ) : ℝ) - (p₁ : ℝ)) * T) := by rw [hSm]
      _ = _ := by ring
  have h2 : ((p₂ : ℝ) - (s₂ : ℝ) + 1) * ((p₂ : ℝ) - (s₃ : ℝ) + 1) *
      racahSumParams (s₁ + 1) s₂ s₃ (s₄ + 1) p₁ (p₂ + 1) (p₃ + 1) =
      ((p₂ : ℝ) - (s₂ : ℝ) + 1) * ((p₁ : ℝ) - (s₄ : ℝ)) * T := by
    calc _ = ((p₂ : ℝ) - (s₂ : ℝ) + 1) * (((p₂ : ℝ) - (s₃ : ℝ) + 1) *
          racahSumParams (s₁ + 1) s₂ s₃ (s₄ + 1) p₁ (p₂ + 1) (p₃ + 1)) := by ring
      _ = ((p₂ : ℝ) - (s₂ : ℝ) + 1) * (((p₁ : ℝ) - (s₄ : ℝ)) * T) := by rw [hSp]
      _ = _ := by ring
  rw [h1, h2]
  have hbalR : (((s₁ + 1 : ℕ) : ℝ)) + (s₂ : ℝ) + (s₃ : ℝ) + (s₄ : ℝ) =
      (p₁ : ℝ) + (p₂ : ℝ) + (((p₃ + 1 : ℕ) : ℝ)) := by exact_mod_cast hbal
  have hp1R : (p₁ : ℝ) = (s₃ : ℝ) := by exact_mod_cast hp1_eq
  have hp2R : (p₂ : ℝ) = (((s₁ + 1 : ℕ) : ℝ)) + (s₂ : ℝ) + (s₃ : ℝ) + (s₄ : ℝ) -
      (p₁ : ℝ) - (((p₃ + 1 : ℕ) : ℝ)) := by linarith
  rw [hp2R, hp1R]
  ring

assert_pure_kernel tetAdmissible
assert_pure_kernel tetAdmissible_swap12
assert_pure_kernel tetAdmissible_swap23
assert_pure_kernel tetAdmissible_flip12
assert_pure_kernel triangleDeltaSq
assert_pure_kernel triangleDelta
assert_pure_kernel racahTerm
assert_pure_kernel racahSumParams
assert_pure_kernel racahSum
assert_pure_kernel racah6j
assert_pure_kernel racah6j_swap12
assert_pure_kernel racah6j_swap23
assert_pure_kernel racah6j_flip12
assert_pure_kernel racah6j_swap13
assert_pure_kernel racah6j_flip13
assert_pure_kernel racah6j_flip23
assert_pure_kernel racah6j_cycle_cols
assert_pure_kernel racah6j_zero_left
assert_pure_kernel racah6j_half_plus_minus
assert_pure_kernel racah6j_half_plus_minus_ne_zero
assert_pure_kernel racah6j_half_plus_plus
assert_pure_kernel racah6j_half_plus_plus_ne_zero
assert_pure_kernel racah6j_half_all_triplet
assert_pure_kernel racah6j_half_all_singlet
assert_pure_kernel racah6j_half_mixed
assert_pure_kernel racah6j_spin1_all
assert_pure_kernel racah6j_spin1_singlet
assert_pure_kernel racah6j_spin1_quintet
assert_pure_kernel racah6j_spin1_mixed
assert_pure_kernel racahSumParams_caseA
assert_pure_kernel racahSumParams_caseB_stretched

assert_no_sorry racah6j_swap12
assert_no_sorry racah6j_swap23
assert_no_sorry racah6j_flip12
assert_no_sorry racah6j_zero_left
assert_no_sorry racah6j_half_plus_minus
assert_no_sorry racah6j_half_plus_plus
assert_no_sorry racah6j_half_all_triplet
assert_no_sorry racah6j_half_all_singlet
assert_no_sorry racah6j_spin1_all
assert_no_sorry racahSumParams_caseA
assert_no_sorry racahSumParams_caseB_stretched

end PhysProof.SU2Racah6j
