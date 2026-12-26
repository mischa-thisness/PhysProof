import PhysProof.Algebra.LieGroup.SU2RecouplingSpinHalf

/-! SU(2) Wigner 6j Symbols — Recoupling–Racah equivalence, orthogonality, and pentagon. -/

noncomputable section
open scoped BigOperators
namespace PhysProof.SU2Wigner6j
open PhysProof.SU2Irreps PhysProof.SU2Racah6j PhysProof.SU2Recoupling
open PhysProof.SU2RecouplingSpinHalf

private lemma neg_one_pow_eq_of_modEq {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℝ) ^ a = (-1 : ℝ) ^ b := by
  have ha : a = 2 * (a / 2) + a % 2 := (Nat.div_add_mod a 2).symm
  have hb : b = 2 * (b / 2) + b % 2 := (Nat.div_add_mod b 2).symm
  conv_lhs => rw [ha]
  conv_rhs => rw [hb]
  rw [pow_add, pow_add, pow_mul, pow_mul, h]
  norm_num

private lemma sum_cgRange_spinHalf (x y c : SpinLabel) (F : SpinLabel → ℝ)
    (hF1 : ∀ c', ¬ triangleAdmissible 1 c c' → F c' = 0)
    (hF2 : ∀ c', ¬ triangleAdmissible x y c' → F c' = 0) :
    (∑ c' ∈ clebschGordanRange x y, F c') =
      (if 1 ≤ c then F (c - 1) else 0) + F (c + 1) := by
  classical
  by_cases hc : 1 ≤ c
  · simp only [hc, ite_true]
    let S : Finset SpinLabel := clebschGordanRange x y ∪ {c - 1, c + 1}
    have h1 : (∑ c' ∈ clebschGordanRange x y, F c') = ∑ c' ∈ S, F c' := by
      apply Finset.sum_subset Finset.subset_union_left
      intro c' _ hnot
      exact hF2 c' (fun hadm =>
        hnot ((triangleAdmissible_iff_mem_clebschGordanRange x y c').mp hadm))
    have h2 : (∑ c' ∈ ({c - 1, c + 1} : Finset SpinLabel), F c') = ∑ c' ∈ S, F c' := by
      apply Finset.sum_subset Finset.subset_union_right
      intro c' _ hnot
      apply hF1 c'
      intro hadm
      apply hnot
      have hor : c' = c - 1 ∨ c' = c + 1 := by
        obtain ⟨a1, a2, a3, a4⟩ := hadm; unfold SpinLabel at *; omega
      simp [hor]
    rw [h1, ← h2, Finset.sum_pair (by unfold SpinLabel at *; omega)]
  · simp only [hc, ite_false, zero_add]
    have hc0 : c = 0 := by unfold SpinLabel at *; omega
    subst hc0
    let S : Finset SpinLabel := clebschGordanRange x y ∪ {1}
    have h1 : (∑ c' ∈ clebschGordanRange x y, F c') = ∑ c' ∈ S, F c' := by
      apply Finset.sum_subset Finset.subset_union_left
      intro c' _ hnot
      exact hF2 c' (fun hadm =>
        hnot ((triangleAdmissible_iff_mem_clebschGordanRange x y c').mp hadm))
    have h2 : (∑ c' ∈ ({1} : Finset SpinLabel), F c') = ∑ c' ∈ S, F c' := by
      apply Finset.sum_subset Finset.subset_union_right
      intro c' _ hnot
      apply hF1 c'
      intro hadm
      apply hnot
      have heq : c' = 1 := by
        obtain ⟨a1, a2, a3, a4⟩ := hadm; unfold SpinLabel at *; omega
      simp [heq]
    rw [h1, ← h2, Finset.sum_singleton]

private lemma triangleDeltaSq_dec_both {u v w : SpinLabel}
    (h1 : triangleAdmissible (u + 1) v (w + 1)) (h2 : triangleAdmissible u v w) :
    triangleDeltaSq u v w * ((triHalf (u + 1) (w + 1) v : ℕ) : ℝ) =
      (((triPeri (u + 1) v (w + 1) + 1 : ℕ) : ℝ)) *
        triangleDeltaSq (u + 1) v (w + 1) := by
  unfold triangleDeltaSq
  simp only [h1, h2, ite_true]
  have e1 : triHalf (u + 1) v (w + 1) = triHalf u v w := by
    obtain ⟨a1, a2, a3, a4⟩ := h1; unfold triHalf SpinLabel at *; omega
  have e2 : triHalf v (w + 1) (u + 1) = triHalf v w u := by
    obtain ⟨a1, a2, a3, a4⟩ := h1; unfold triHalf SpinLabel at *; omega
  have e3 : triHalf (u + 1) (w + 1) v = triHalf u w v + 1 := by
    obtain ⟨a1, a2, a3, a4⟩ := h1; obtain ⟨b1, b2, b3, b4⟩ := h2
    unfold triHalf SpinLabel at *; omega
  have e4 : triPeri (u + 1) v (w + 1) = triPeri u v w + 1 := by
    obtain ⟨a1, a2, a3, a4⟩ := h1; obtain ⟨b1, b2, b3, b4⟩ := h2
    unfold triPeri SpinLabel at *; omega
  rw [e1, e2, e3, e4, Nat.factorial_succ (triHalf u w v),
      Nat.factorial_succ (triPeri u v w + 1)]
  push_cast
  have hf1 : ((triHalf u v w).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hf2 : ((triHalf u w v).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hf3 : ((triHalf v w u).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hf4 : (((triPeri u v w + 1).factorial : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos _).ne'
  have hp1 : ((triHalf u w v : ℝ) + 1) ≠ 0 := by positivity
  have hp2 : ((triPeri u v w : ℝ) + 1 + 1) ≠ 0 := by positivity
  field_simp

private lemma triangleDeltaSq_swap_step {u v w : SpinLabel}
    (h1 : triangleAdmissible (u + 1) v w) (h2 : triangleAdmissible u v (w + 1)) :
    triangleDeltaSq u v (w + 1) * ((triHalf (u + 1) v w : ℕ) : ℝ) =
      (((triHalf v w (u + 1) + 1 : ℕ) : ℝ)) *
        triangleDeltaSq (u + 1) v w := by
  unfold triangleDeltaSq
  simp only [h1, h2, ite_true]
  have e1 : triHalf (u + 1) v w = triHalf u v (w + 1) + 1 := by
    obtain ⟨a1, a2, a3, a4⟩ := h1; obtain ⟨b1, b2, b3, b4⟩ := h2
    unfold triHalf SpinLabel at *; omega
  have e2 : triHalf u (w + 1) v = triHalf (u + 1) w v := by
    obtain ⟨a1, a2, a3, a4⟩ := h1; unfold triHalf SpinLabel at *; omega
  have e3 : triHalf v (w + 1) u = triHalf v w (u + 1) + 1 := by
    obtain ⟨a1, a2, a3, a4⟩ := h1; obtain ⟨b1, b2, b3, b4⟩ := h2
    unfold triHalf SpinLabel at *; omega
  have e4 : triPeri u v (w + 1) = triPeri (u + 1) v w := by
    obtain ⟨a1, a2, a3, a4⟩ := h1; unfold triPeri SpinLabel at *; omega
  rw [e1, e2, e3, e4, Nat.factorial_succ (triHalf u v (w + 1)),
      Nat.factorial_succ (triHalf v w (u + 1))]
  push_cast
  have hf1 : ((triHalf u v (w + 1)).factorial : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos _).ne'
  have hf2 : ((triHalf (u + 1) w v).factorial : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos _).ne'
  have hf3 : ((triHalf v w (u + 1)).factorial : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos _).ne'
  have hf4 : (((triPeri (u + 1) v w + 1).factorial : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos _).ne'
  have hp1 : ((triHalf u v (w + 1) : ℝ) + 1) ≠ 0 := by positivity
  have hp2 : ((triHalf v w (u + 1) : ℝ) + 1) ≠ 0 := by positivity
  field_simp

private lemma triangleDeltaSq_stretched_step (m e : SpinLabel) :
    triangleDeltaSq (m + 1) (e + 1) ((m + 2) + e) =
      (((e : ℝ) + 1) / ((m : ℝ) + 2)) * triangleDeltaSq (m + 2) e ((m + 2) + e) := by
  have h1 : triangleAdmissible (m + 1) (e + 1) ((m + 2) + e) := by
    unfold triangleAdmissible SpinLabel; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  have h2 : triangleAdmissible (m + 2) e ((m + 2) + e) := by
    unfold triangleAdmissible SpinLabel; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  unfold triangleDeltaSq
  simp only [h1, h2, ite_true]
  have a1 : triHalf (m + 1) (e + 1) ((m + 2) + e) = 0 := by unfold triHalf SpinLabel; omega
  have a2 : triHalf (m + 1) ((m + 2) + e) (e + 1) = m + 1 := by unfold triHalf SpinLabel; omega
  have a3 : triHalf (e + 1) ((m + 2) + e) (m + 1) = e + 1 := by unfold triHalf SpinLabel; omega
  have a4 : triPeri (m + 1) (e + 1) ((m + 2) + e) = m + 2 + e := by unfold triPeri SpinLabel; omega
  have b1 : triHalf (m + 2) e ((m + 2) + e) = 0 := by unfold triHalf SpinLabel; omega
  have b2 : triHalf (m + 2) ((m + 2) + e) e = m + 2 := by unfold triHalf SpinLabel; omega
  have b3 : triHalf e ((m + 2) + e) (m + 2) = e := by unfold triHalf SpinLabel; omega
  have b4 : triPeri (m + 2) e ((m + 2) + e) = m + 2 + e := by unfold triPeri SpinLabel; omega
  rw [a1, a2, a3, a4, b1, b2, b3, b4, Nat.factorial_succ (m + 1), Nat.factorial_succ e]
  push_cast
  have hf1 : (((m + 1).factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hf2 : (e.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hf3 : (((m + 2 + e + 1).factorial : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos _).ne'
  have hm2 : ((m : ℝ) + 2) ≠ 0 := by positivity
  field_simp
  ring

private def caseAKA (m b c d e' f : SpinLabel) : ℝ :=
  let s₂ := triPeri (m + 2) (e' + 1) f
  let s₃ := triPeri d b f
  let p₁ := quadHalf (m + 2) b d (e' + 1)
  let D0 := triangleDelta (m + 2) b c * triangleDelta (m + 2) (e' + 1) f *
    triangleDelta d b f * triangleDelta d (e' + 1) c
  (-1 : ℝ) ^ s₂ * D0 *
    Real.sqrt (((s₂ : ℝ) + 1) / (((m : ℝ) + 2) * ((m : ℝ) + 3) *
      ((e' : ℝ) + 1) * ((e' : ℝ) + 2) * ((p₁ : ℝ) - (s₃ : ℝ)))) / ((c : ℝ) + 1)

private def caseARhsMinus (m b c d e' f : SpinLabel) : ℝ :=
  let s₁ := triPeri (m + 2) b c
  let s₂ := triPeri (m + 2) (e' + 1) f
  let s₃ := triPeri d b f
  let s₄ := triPeri d (e' + 1) c
  let p₁ := quadHalf (m + 2) b d (e' + 1)
  let p₂ := quadHalf b c (e' + 1) f
  let p₃ := quadHalf (m + 2) c d f
  (-((s₁ : ℝ) + 1)) * ((s₄ : ℝ) + 1) *
    racahSumParams (s₁ - 1) (s₂ - 1) s₃ (s₄ - 1) (p₁ - 1) (p₂ - 1) (p₃ - 1)

private def caseARhsPlus (m b c d e' f : SpinLabel) : ℝ :=
  let s₁ := triPeri (m + 2) b c
  let s₂ := triPeri (m + 2) (e' + 1) f
  let s₃ := triPeri d b f
  let s₄ := triPeri d (e' + 1) c
  let p₁ := quadHalf (m + 2) b d (e' + 1)
  let p₂ := quadHalf b c (e' + 1) f
  let p₃ := quadHalf (m + 2) c d f
  ((p₂ : ℝ) - (s₂ : ℝ) + 1) * ((p₃ : ℝ) - (s₂ : ℝ) + 1) *
    racahSumParams s₁ (s₂ - 1) s₃ s₄ (p₁ - 1) p₂ p₃

private lemma caseA_term_minus (m b c d e' f : SpinLabel)
    (htet : tetAdmissible (m + 2) b c d (e' + 1) f)
    (h2 : triangleAdmissible (m + 1) f e') :
    (if 1 ≤ c then
      (-1 : ℝ) ^ ((1 + (m + 1) + b + d + (m + 2) + f + c + e' + (e' + 1) + (c - 1)) / 2) *
        (((c - 1 : ℕ) : ℝ) + 1) *
        racah6j 1 (m + 1) (m + 2) b c (c - 1) *
        racah6j 1 (c - 1) c d (e' + 1) e' *
        racah6j (m + 1) b (c - 1) d e' f
    else 0) =
      caseAKA m b c d e' f * caseARhsMinus m b c d e' f := by
  unfold caseAKA caseARhsMinus
  dsimp only
  set s₁ := triPeri (m + 2) b c
  set s₂ := triPeri (m + 2) (e' + 1) f
  set s₃ := triPeri d b f
  set s₄ := triPeri d (e' + 1) c
  set p₁ := quadHalf (m + 2) b d (e' + 1)
  set p₂ := quadHalf b c (e' + 1) f
  set p₃ := quadHalf (m + 2) c d f
  set D0 := triangleDelta (m + 2) b c * triangleDelta (m + 2) (e' + 1) f *
    triangleDelta d b f * triangleDelta d (e' + 1) c
  set KA := (-1 : ℝ) ^ s₂ * D0 *
    Real.sqrt (((s₂ : ℝ) + 1) / (((m : ℝ) + 2) * ((m : ℝ) + 3) *
      ((e' : ℝ) + 1) * ((e' : ℝ) + 2) * ((p₁ : ℝ) - (s₃ : ℝ)))) / ((c : ℝ) + 1)
  have hp1s3 : p₁ - s₃ = triHalf (m + 2) (e' + 1) f := by
    obtain ⟨a1, a2, a3, a4⟩ := htet.2.1; obtain ⟨b1, b2, b3, b4⟩ := htet.2.2.1
    dsimp only [p₁, s₃]; unfold quadHalf triPeri triHalf SpinLabel at *; omega
  have hp1s3_pos : 1 ≤ triHalf (m + 2) (e' + 1) f := by
    obtain ⟨a1, a2, a3, a4⟩ := htet.2.1; obtain ⟨b1, b2, b3, b4⟩ := h2
    unfold triHalf SpinLabel at *; omega
  have hp1s3_cast : (p₁ : ℝ) - (s₃ : ℝ) = ((triHalf (m + 2) (e' + 1) f : ℕ) : ℝ) := by
    have hle : s₃ ≤ p₁ := by
      obtain ⟨a1, a2, a3, a4⟩ := htet.2.1; obtain ⟨b1, b2, b3, b4⟩ := htet.2.2.1
      dsimp only [p₁, s₃]; unfold quadHalf triPeri SpinLabel at *; omega
    rw [← hp1s3, Nat.cast_sub hle]
  by_cases hvalid : 1 ≤ c ∧ tetAdmissible (m + 1) b (c - 1) d e' f
  · obtain ⟨hc1, htm⟩ := hvalid
    simp only [hc1, ite_true]
    obtain ⟨c₀, rfl⟩ : ∃ c₀ : ℕ, c = c₀ + 1 := ⟨c - 1, by unfold SpinLabel at *; omega⟩
    have hcsub : c₀ + 1 - 1 = c₀ := by omega
    rw [hcsub] at htm ⊢
    have h1a : triangleAdmissible b (c₀ + 1) (m + 2) :=
      triangleAdmissible_rot htet.1
    have h1b : triangleAdmissible b (m + 1) c₀ :=
      triangleAdmissible_perm12 htm.1
    have h2a : triangleAdmissible d (e' + 1) (c₀ + 1) := htet.2.2.2
    have h2b : triangleAdmissible d c₀ e' := triangleAdmissible_perm23 htm.2.2.2
    rw [racah6j_half_plus_minus h1a h1b, racah6j_half_plus_minus h2a h2b]
    unfold racah6j
    simp only [htm, ite_true]
    have hpar_eq : ((1 + (m + 1) + b + d + (m + 2) + f + (c₀ + 1) + e' + (e' + 1) + c₀) / 2 +
        triPeri b (c₀ + 1) (m + 2) + triPeri d (e' + 1) (c₀ + 1)) % 2 = (s₂ + 1) % 2 := by
      obtain ⟨a1, a2, a3, a4⟩ := htet.1; obtain ⟨b1, b2, b3, b4⟩ := htet.2.1
      obtain ⟨c1, c2, c3, c4⟩ := htet.2.2.1; obtain ⟨d1, d2, d3, d4⟩ := htet.2.2.2
      dsimp only [s₂]; unfold triPeri SpinLabel at *; omega
    have hsign : (-1 : ℝ) ^
        ((1 + (m + 1) + b + d + (m + 2) + f + (c₀ + 1) + e' + (e' + 1) + c₀) / 2) *
        (-1 : ℝ) ^ triPeri b (c₀ + 1) (m + 2) *
        (-1 : ℝ) ^ triPeri d (e' + 1) (c₀ + 1) = -((-1 : ℝ) ^ s₂) := by
      rw [← pow_add, ← pow_add, neg_one_pow_eq_of_modEq hpar_eq, pow_succ]; ring
    have hsum_eq : racahSum (m + 1) b c₀ d e' f =
        racahSumParams (s₁ - 1) (s₂ - 1) s₃ (s₄ - 1) (p₁ - 1) (p₂ - 1) (p₃ - 1) := by
      unfold racahSum
      obtain ⟨a1, a2, a3, a4⟩ := htet.1; obtain ⟨b1, b2, b3, b4⟩ := htet.2.1
      obtain ⟨c1, c2, c3, c4⟩ := htet.2.2.1; obtain ⟨d1, d2, d3, d4⟩ := htet.2.2.2
      congr 1
      · dsimp only [s₁]; unfold triPeri SpinLabel at *; omega
      · dsimp only [s₂]; unfold triPeri SpinLabel at *; omega
      · dsimp only [s₄]; unfold triPeri SpinLabel at *; omega
      · dsimp only [p₁]; unfold quadHalf SpinLabel at *; omega
      · dsimp only [p₂]; unfold quadHalf SpinLabel at *; omega
      · dsimp only [p₃]; unfold quadHalf SpinLabel at *; omega
    rw [hsum_eq]
    have hmag : (((c₀ : ℝ) + 1) *
        Real.sqrt ((((triHalf (m + 2) (c₀ + 1) b : ℕ) : ℝ) *
          (((triPeri b (c₀ + 1) (m + 2) + 1 : ℕ) : ℝ))) /
          ((((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 2) *
            ((c₀ : ℝ) + 1) * ((c₀ : ℝ) + 2))) *
        Real.sqrt ((((triHalf (c₀ + 1) (e' + 1) d : ℕ) : ℝ) *
          (((triPeri d (e' + 1) (c₀ + 1) + 1 : ℕ) : ℝ))) /
          (((c₀ : ℝ) + 1) * ((c₀ : ℝ) + 2) * ((e' : ℝ) + 1) * ((e' : ℝ) + 2))) *
        (triangleDelta (m + 1) b c₀ * triangleDelta (m + 1) e' f *
          triangleDelta d b f * triangleDelta d e' c₀)) =
        D0 * Real.sqrt (((s₂ : ℝ) + 1) / (((m : ℝ) + 2) * ((m : ℝ) + 3) *
          ((e' : ℝ) + 1) * ((e' : ℝ) + 2) * ((p₁ : ℝ) - (s₃ : ℝ)))) /
          (((c₀ + 1 : ℕ) : ℝ) + 1) * (((s₁ : ℝ) + 1) * ((s₄ : ℝ) + 1)) := by
      refine (sq_eq_sq₀ ?_ ?_).mp ?_
      · refine mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _)) ?_
        unfold triangleDelta; positivity
      · dsimp only [D0]; unfold triangleDelta; positivity
      have ht1_pos : (0 : ℝ) < ((triHalf (m + 2) (c₀ + 1) b : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < triHalf (m + 2) (c₀ + 1) b by
          obtain ⟨a1, a2, a3, a4⟩ := htet.1; obtain ⟨b1, b2, b3, b4⟩ := htm.1
          unfold triHalf SpinLabel at *; omega)
      have ht2_pos : (0 : ℝ) < ((triHalf (m + 2) (e' + 1) f : ℕ) : ℝ) := by
        exact_mod_cast hp1s3_pos
      have ht4_pos : (0 : ℝ) < ((triHalf (c₀ + 1) (e' + 1) d : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < triHalf (c₀ + 1) (e' + 1) d by
          obtain ⟨a1, a2, a3, a4⟩ := htet.2.2.2; obtain ⟨b1, b2, b3, b4⟩ := htm.2.2.2
          unfold triHalf SpinLabel at *; omega)
      have hne1 : ((triHalf (m + 2) (c₀ + 1) b : ℕ) : ℝ) ≠ 0 := ht1_pos.ne'
      have hne2 : ((triHalf (m + 2) (e' + 1) f : ℕ) : ℝ) ≠ 0 := ht2_pos.ne'
      have hne4 : ((triHalf (c₀ + 1) (e' + 1) d : ℕ) : ℝ) ≠ 0 := ht4_pos.ne'
      have hd1 : triangleDeltaSq (m + 1) b c₀ =
          (((triPeri (m + 2) b (c₀ + 1) + 1 : ℕ) : ℝ) / ((triHalf (m + 2) (c₀ + 1) b : ℕ) : ℝ)) *
            triangleDeltaSq (m + 2) b (c₀ + 1) := by
        have h := triangleDeltaSq_dec_both htet.1 htm.1
        rw [div_mul_eq_mul_div, eq_div_iff hne1]; exact h
      have hd2 : triangleDeltaSq (m + 1) e' f =
          (((s₂ + 1 : ℕ) : ℝ) / ((triHalf (m + 2) (e' + 1) f : ℕ) : ℝ)) *
            triangleDeltaSq (m + 2) (e' + 1) f := by
        have h := triangleDeltaSq_dec_both (triangleAdmissible_perm23 htet.2.1)
          (triangleAdmissible_perm23 htm.2.1)
        rw [triangleDeltaSq_perm23 (m + 1) f e',
            triangleDeltaSq_perm23 (m + 2) f (e' + 1)] at h
        have ep : triPeri (m + 2) f (e' + 1) = s₂ := by
          dsimp only [s₂]; unfold triPeri SpinLabel; omega
        rw [ep] at h
        rw [div_mul_eq_mul_div, eq_div_iff hne2]; exact h
      have hd4 : triangleDeltaSq d e' c₀ =
          (((s₄ + 1 : ℕ) : ℝ) / ((triHalf (c₀ + 1) (e' + 1) d : ℕ) : ℝ)) *
            triangleDeltaSq d (e' + 1) (c₀ + 1) := by
        have h := triangleDeltaSq_dec_both
          (triangleAdmissible_rot (triangleAdmissible_rot htet.2.2.2))
          (triangleAdmissible_rot (triangleAdmissible_rot htm.2.2.2))
        rw [triangleDeltaSq_perm12 c₀ d e', triangleDeltaSq_perm23 d c₀ e',
            triangleDeltaSq_perm12 (c₀ + 1) d (e' + 1),
            triangleDeltaSq_perm23 d (c₀ + 1) (e' + 1)] at h
        have ep : triPeri (c₀ + 1) d (e' + 1) = s₄ := by
          dsimp only [s₄]; unfold triPeri SpinLabel; omega
        rw [ep] at h
        rw [div_mul_eq_mul_div, eq_div_iff hne4]; exact h
      have hs1_eq : triPeri b (c₀ + 1) (m + 2) = s₁ := by
        dsimp only [s₁]; unfold triPeri SpinLabel; omega
      have hs1_eq' : triPeri (m + 2) b (c₀ + 1) = s₁ := rfl
      have hs4_eq : triPeri d (e' + 1) (c₀ + 1) = s₄ := rfl
      dsimp only [D0]; unfold triangleDelta
      rw [hp1s3_cast, hs1_eq, hs4_eq]
      simp only [mul_pow, div_pow]
      simp_rw [Real.sq_sqrt (triangleDeltaSq_nonneg _ _ _)]
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
          Real.sq_sqrt (by positivity)]
      rw [hd1, hd2, hd4, hs1_eq']
      have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
      have hm3 : (m : ℝ) + 3 ≠ 0 := by positivity
      have hc1' : (c₀ : ℝ) + 1 ≠ 0 := by positivity
      have hc2' : (c₀ : ℝ) + 2 ≠ 0 := by positivity
      have he1 : (e' : ℝ) + 1 ≠ 0 := by positivity
      have he2 : (e' : ℝ) + 2 ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    calc _ = (((-1 : ℝ) ^
            ((1 + (m + 1) + b + d + (m + 2) + f + (c₀ + 1) + e' + (e' + 1) + c₀) / 2) *
            (-1 : ℝ) ^ triPeri b (c₀ + 1) (m + 2) *
            (-1 : ℝ) ^ triPeri d (e' + 1) (c₀ + 1)) *
          (((c₀ : ℝ) + 1) *
            Real.sqrt ((((triHalf (m + 2) (c₀ + 1) b : ℕ) : ℝ) *
              (((triPeri b (c₀ + 1) (m + 2) + 1 : ℕ) : ℝ))) /
              ((((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 2) *
                ((c₀ : ℝ) + 1) * ((c₀ : ℝ) + 2))) *
            Real.sqrt ((((triHalf (c₀ + 1) (e' + 1) d : ℕ) : ℝ) *
              (((triPeri d (e' + 1) (c₀ + 1) + 1 : ℕ) : ℝ))) /
              (((c₀ : ℝ) + 1) * ((c₀ : ℝ) + 2) * ((e' : ℝ) + 1) * ((e' : ℝ) + 2))) *
            (triangleDelta (m + 1) b c₀ * triangleDelta (m + 1) e' f *
              triangleDelta d b f * triangleDelta d e' c₀))) *
          racahSumParams (s₁ - 1) (s₂ - 1) s₃ (s₄ - 1) (p₁ - 1) (p₂ - 1) (p₃ - 1) := by ring
      _ = _ := by rw [hsign, hmag]; dsimp only [KA]; ring
  · have hlhs0 : (if 1 ≤ c then
        (-1 : ℝ) ^ ((1 + (m + 1) + b + d + (m + 2) + f + c + e' + (e' + 1) + (c - 1)) / 2) *
          (((c - 1 : ℕ) : ℝ) + 1) *
          racah6j 1 (m + 1) (m + 2) b c (c - 1) *
          racah6j 1 (c - 1) c d (e' + 1) e' *
          racah6j (m + 1) b (c - 1) d e' f
        else 0) = 0 := by
      split_ifs with hc1
      · have hnt : ¬ tetAdmissible (m + 1) b (c - 1) d e' f := fun ht => hvalid ⟨hc1, ht⟩
        rw [racah6j_eq_zero_of_not_tetAdmissible hnt, mul_zero]
      · rfl
    have hgt : min (p₁ - 1) (min (p₂ - 1) (p₃ - 1)) <
        max (max (s₁ - 1) (s₂ - 1)) (max s₃ (s₄ - 1)) := by
      have hs3_le : s₃ ≤ max (max (s₁ - 1) (s₂ - 1)) (max s₃ (s₄ - 1)) :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      have hp2_ge : min (p₁ - 1) (min (p₂ - 1) (p₃ - 1)) ≤ p₂ - 1 :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      have hp3_ge : min (p₁ - 1) (min (p₂ - 1) (p₃ - 1)) ≤ p₃ - 1 :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      obtain ⟨a1, a2, a3, a4⟩ := htet.1; obtain ⟨b1, b2, b3, b4⟩ := htet.2.1
      obtain ⟨c1, c2, c3, c4⟩ := htet.2.2.1; obtain ⟨d1, d2, d3, d4⟩ := htet.2.2.2
      by_cases hc1 : 1 ≤ c
      · have hnt : ¬ tetAdmissible (m + 1) b (c - 1) d e' f := fun ht => hvalid ⟨hc1, ht⟩
        have hfail : ¬ triangleAdmissible (m + 1) b (c - 1) ∨
            ¬ triangleAdmissible d e' (c - 1) := by
          by_contra hboth; push Not at hboth
          exact hnt ⟨hboth.1, triangleAdmissible_perm23 h2, htet.2.2.1, hboth.2⟩
        rcases hfail with hf1 | hf2
        · have heq : m + 2 + c = b := by
            by_contra hne; apply hf1
            unfold triangleAdmissible SpinLabel at *; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
          have hp3s3 : p₃ = s₃ := by
            dsimp only [p₃, s₃]; unfold quadHalf triPeri SpinLabel at *; omega
          have hs3p : 1 ≤ s₃ := by dsimp only [s₃]; unfold triPeri SpinLabel at *; omega
          omega
        · have heq : e' + 1 + c = d := by
            by_contra hne; apply hf2
            unfold triangleAdmissible SpinLabel at *; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
          have hp2s3 : p₂ = s₃ := by
            dsimp only [p₂, s₃]; unfold quadHalf triPeri SpinLabel at *; omega
          have hs3p : 1 ≤ s₃ := by dsimp only [s₃]; unfold triPeri SpinLabel at *; omega
          omega
      · have hc0 : c = 0 := by unfold SpinLabel at *; omega
        have hp3s3 : p₃ = s₃ := by
          dsimp only [p₃, s₃]; unfold quadHalf triPeri SpinLabel at *; omega
        have hs3p : 1 ≤ s₃ := by dsimp only [s₃]; unfold triPeri SpinLabel at *; omega
        omega
    rw [hlhs0, racahSumParams_eq_zero_of_gt hgt, mul_zero, mul_zero]

private lemma caseA_term_plus (m b c d e' f : SpinLabel)
    (htet : tetAdmissible (m + 2) b c d (e' + 1) f)
    (h2 : triangleAdmissible (m + 1) f e') :
    (-1 : ℝ) ^ ((1 + (m + 1) + b + d + (m + 2) + f + c + e' + (e' + 1) + (c + 1)) / 2) *
      (((c + 1 : ℕ) : ℝ) + 1) *
      racah6j 1 (m + 1) (m + 2) b c (c + 1) *
      racah6j 1 (c + 1) c d (e' + 1) e' *
      racah6j (m + 1) b (c + 1) d e' f =
      caseAKA m b c d e' f * caseARhsPlus m b c d e' f := by
  unfold caseAKA caseARhsPlus
  dsimp only
  set s₁ := triPeri (m + 2) b c
  set s₂ := triPeri (m + 2) (e' + 1) f
  set s₃ := triPeri d b f
  set s₄ := triPeri d (e' + 1) c
  set p₁ := quadHalf (m + 2) b d (e' + 1)
  set p₂ := quadHalf b c (e' + 1) f
  set p₃ := quadHalf (m + 2) c d f
  set D0 := triangleDelta (m + 2) b c * triangleDelta (m + 2) (e' + 1) f *
    triangleDelta d b f * triangleDelta d (e' + 1) c
  set KA := (-1 : ℝ) ^ s₂ * D0 *
    Real.sqrt (((s₂ : ℝ) + 1) / (((m : ℝ) + 2) * ((m : ℝ) + 3) *
      ((e' : ℝ) + 1) * ((e' : ℝ) + 2) * ((p₁ : ℝ) - (s₃ : ℝ)))) / ((c : ℝ) + 1)
  have hp1s3 : p₁ - s₃ = triHalf (m + 2) (e' + 1) f := by
    obtain ⟨a1, a2, a3, a4⟩ := htet.2.1; obtain ⟨b1, b2, b3, b4⟩ := htet.2.2.1
    dsimp only [p₁, s₃]; unfold quadHalf triPeri triHalf SpinLabel at *; omega
  have hp1s3_pos : 1 ≤ triHalf (m + 2) (e' + 1) f := by
    obtain ⟨a1, a2, a3, a4⟩ := htet.2.1; obtain ⟨b1, b2, b3, b4⟩ := h2
    unfold triHalf SpinLabel at *; omega
  have hp1s3_cast : (p₁ : ℝ) - (s₃ : ℝ) = ((triHalf (m + 2) (e' + 1) f : ℕ) : ℝ) := by
    have hle : s₃ ≤ p₁ := by
      obtain ⟨a1, a2, a3, a4⟩ := htet.2.1; obtain ⟨b1, b2, b3, b4⟩ := htet.2.2.1
      dsimp only [p₁, s₃]; unfold quadHalf triPeri SpinLabel at *; omega
    rw [← hp1s3, Nat.cast_sub hle]
  by_cases htp : tetAdmissible (m + 1) b (c + 1) d e' f
  · have h1a : triangleAdmissible b c (m + 2) := triangleAdmissible_rot htet.1
    have h1b : triangleAdmissible b (m + 1) (c + 1) := triangleAdmissible_perm12 htp.1
    have h2a : triangleAdmissible d e' (c + 1) := htp.2.2.2
    have h2b : triangleAdmissible d c (e' + 1) := triangleAdmissible_perm23 htet.2.2.2
    rw [racah6j_swap23 1 (c + 1) c d (e' + 1) e',
        racah6j_half_plus_plus h1a h1b, racah6j_half_plus_plus h2a h2b]
    unfold racah6j
    simp only [htp, ite_true]
    have hpar_eq : ((1 + (m + 1) + b + d + (m + 2) + f + c + e' + (e' + 1) + (c + 1)) / 2 +
        triPeri b (c + 1) (m + 1) + triPeri d (e' + 1) c) % 2 = s₂ % 2 := by
      obtain ⟨a1, a2, a3, a4⟩ := htet.1; obtain ⟨b1, b2, b3, b4⟩ := htet.2.1
      obtain ⟨c1, c2, c3, c4⟩ := htet.2.2.1; obtain ⟨d1, d2, d3, d4⟩ := htet.2.2.2
      dsimp only [s₂]; unfold triPeri SpinLabel at *; omega
    have hsign : (-1 : ℝ) ^
        ((1 + (m + 1) + b + d + (m + 2) + f + c + e' + (e' + 1) + (c + 1)) / 2) *
        (-1 : ℝ) ^ triPeri b (c + 1) (m + 1) *
        (-1 : ℝ) ^ triPeri d (e' + 1) c = (-1 : ℝ) ^ s₂ := by
      rw [← pow_add, ← pow_add, neg_one_pow_eq_of_modEq hpar_eq]
    have hsum_eq : racahSum (m + 1) b (c + 1) d e' f =
        racahSumParams s₁ (s₂ - 1) s₃ s₄ (p₁ - 1) p₂ p₃ := by
      unfold racahSum
      obtain ⟨a1, a2, a3, a4⟩ := htet.1; obtain ⟨b1, b2, b3, b4⟩ := htet.2.1
      obtain ⟨c1, c2, c3, c4⟩ := htet.2.2.1; obtain ⟨d1, d2, d3, d4⟩ := htet.2.2.2
      congr 1
      · dsimp only [s₁]; unfold triPeri SpinLabel at *; omega
      · dsimp only [s₂]; unfold triPeri SpinLabel at *; omega
      · dsimp only [s₄]; unfold triPeri SpinLabel at *; omega
      · dsimp only [p₁]; unfold quadHalf SpinLabel at *; omega
      · dsimp only [p₂]; unfold quadHalf SpinLabel at *; omega
      · dsimp only [p₃]; unfold quadHalf SpinLabel at *; omega
    rw [hsum_eq]
    have hp2s2 : p₂ - s₂ = triHalf b c (m + 2) := by
      obtain ⟨a1, a2, a3, a4⟩ := htet.1; obtain ⟨b1, b2, b3, b4⟩ := htet.2.1
      dsimp only [p₂, s₂]; unfold quadHalf triPeri triHalf SpinLabel at *; omega
    have hp3s2 : p₃ - s₂ = triHalf d c (e' + 1) := by
      obtain ⟨a1, a2, a3, a4⟩ := htet.2.1; obtain ⟨b1, b2, b3, b4⟩ := htet.2.2.2
      dsimp only [p₃, s₂]; unfold quadHalf triPeri triHalf SpinLabel at *; omega
    have hp2_cast : (p₂ : ℝ) - (s₂ : ℝ) + 1 = ((triHalf b c (m + 2) + 1 : ℕ) : ℝ) := by
      have hle : s₂ ≤ p₂ := by
        obtain ⟨a1, a2, a3, a4⟩ := htet.1; obtain ⟨b1, b2, b3, b4⟩ := htet.2.1
        dsimp only [p₂, s₂]; unfold quadHalf triPeri SpinLabel at *; omega
      rw [← Nat.cast_sub hle, hp2s2]; push_cast; ring
    have hp3_cast : (p₃ : ℝ) - (s₂ : ℝ) + 1 = ((triHalf d c (e' + 1) + 1 : ℕ) : ℝ) := by
      have hle : s₂ ≤ p₃ := by
        obtain ⟨a1, a2, a3, a4⟩ := htet.2.1; obtain ⟨b1, b2, b3, b4⟩ := htet.2.2.2
        dsimp only [p₃, s₂]; unfold quadHalf triPeri SpinLabel at *; omega
      rw [← Nat.cast_sub hle, hp3s2]; push_cast; ring
    have hmag : ((((c + 1 : ℕ) : ℝ) + 1) *
        Real.sqrt ((((triHalf b (m + 2) c : ℕ) : ℝ) *
          (((triHalf b (c + 1) (m + 1) : ℕ) : ℝ))) /
          ((((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 2) *
            ((c : ℝ) + 1) * ((c : ℝ) + 2))) *
        Real.sqrt ((((triHalf d (c + 1) e' : ℕ) : ℝ) *
          (((triHalf d (e' + 1) c : ℕ) : ℝ))) /
          (((c : ℝ) + 1) * ((c : ℝ) + 2) * ((e' : ℝ) + 1) * ((e' : ℝ) + 2))) *
        (triangleDelta (m + 1) b (c + 1) * triangleDelta (m + 1) e' f *
          triangleDelta d b f * triangleDelta d e' (c + 1))) =
        D0 * Real.sqrt (((s₂ : ℝ) + 1) / (((m : ℝ) + 2) * ((m : ℝ) + 3) *
          ((e' : ℝ) + 1) * ((e' : ℝ) + 2) * ((p₁ : ℝ) - (s₃ : ℝ)))) /
          ((c : ℝ) + 1) * (((p₂ : ℝ) - (s₂ : ℝ) + 1) * ((p₃ : ℝ) - (s₂ : ℝ) + 1)) := by
      refine (sq_eq_sq₀ ?_ ?_).mp ?_
      · refine mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _)) ?_
        unfold triangleDelta; positivity
      · rw [hp2_cast, hp3_cast]; dsimp only [D0]; unfold triangleDelta; positivity
      have ht1_pos : (0 : ℝ) < ((triHalf (m + 2) b c : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < triHalf (m + 2) b c by
          obtain ⟨a1, a2, a3, a4⟩ := htet.1; obtain ⟨b1, b2, b3, b4⟩ := htp.1
          unfold triHalf SpinLabel at *; omega)
      have ht2_pos : (0 : ℝ) < ((triHalf (m + 2) (e' + 1) f : ℕ) : ℝ) := by
        exact_mod_cast hp1s3_pos
      have ht4_pos : (0 : ℝ) < ((triHalf d (e' + 1) c : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < triHalf d (e' + 1) c by
          obtain ⟨a1, a2, a3, a4⟩ := htet.2.2.2; obtain ⟨b1, b2, b3, b4⟩ := htp.2.2.2
          unfold triHalf SpinLabel at *; omega)
      have hne1 : ((triHalf (m + 2) b c : ℕ) : ℝ) ≠ 0 := ht1_pos.ne'
      have hne2 : ((triHalf (m + 2) (e' + 1) f : ℕ) : ℝ) ≠ 0 := ht2_pos.ne'
      have hne4 : ((triHalf d (e' + 1) c : ℕ) : ℝ) ≠ 0 := ht4_pos.ne'
      have hd1 : triangleDeltaSq (m + 1) b (c + 1) =
          (((triHalf b c (m + 2) + 1 : ℕ) : ℝ) / ((triHalf (m + 2) b c : ℕ) : ℝ)) *
            triangleDeltaSq (m + 2) b c := by
        have h := triangleDeltaSq_swap_step htet.1 htp.1
        rw [div_mul_eq_mul_div, eq_div_iff hne1]; exact h
      have hd2 : triangleDeltaSq (m + 1) e' f =
          (((s₂ + 1 : ℕ) : ℝ) / ((triHalf (m + 2) (e' + 1) f : ℕ) : ℝ)) *
            triangleDeltaSq (m + 2) (e' + 1) f := by
        have h := triangleDeltaSq_dec_both (triangleAdmissible_perm23 htet.2.1)
          (triangleAdmissible_perm23 htp.2.1)
        rw [triangleDeltaSq_perm23 (m + 1) f e',
            triangleDeltaSq_perm23 (m + 2) f (e' + 1)] at h
        have ep : triPeri (m + 2) f (e' + 1) = s₂ := by
          dsimp only [s₂]; unfold triPeri SpinLabel; omega
        rw [ep] at h
        rw [div_mul_eq_mul_div, eq_div_iff hne2]; exact h
      have hd4 : triangleDeltaSq d e' (c + 1) =
          (((triHalf d c (e' + 1) + 1 : ℕ) : ℝ) / ((triHalf d (e' + 1) c : ℕ) : ℝ)) *
            triangleDeltaSq d (e' + 1) c := by
        have h := triangleDeltaSq_swap_step (triangleAdmissible_perm12 htet.2.2.2)
          (triangleAdmissible_perm12 htp.2.2.2)
        rw [triangleDeltaSq_perm12 e' d (c + 1),
            triangleDeltaSq_perm12 (e' + 1) d c] at h
        have eA : triHalf (e' + 1) d c = triHalf d (e' + 1) c := by
          unfold triHalf SpinLabel; omega
        rw [eA] at h
        rw [div_mul_eq_mul_div, eq_div_iff hne4]; exact h
      have he1 : triHalf b (m + 2) c = triHalf (m + 2) b c := by unfold triHalf SpinLabel; omega
      have he2 : triHalf b (c + 1) (m + 1) = triHalf b c (m + 2) + 1 := by
        obtain ⟨a1, a2, a3, a4⟩ := htet.1; obtain ⟨b1, b2, b3, b4⟩ := htp.1
        unfold triHalf SpinLabel at *; omega
      have he3 : triHalf d (c + 1) e' = triHalf d c (e' + 1) + 1 := by
        obtain ⟨a1, a2, a3, a4⟩ := htet.2.2.2; obtain ⟨b1, b2, b3, b4⟩ := htp.2.2.2
        unfold triHalf SpinLabel at *; omega
      dsimp only [D0]; unfold triangleDelta
      rw [hp1s3_cast, hp2_cast, hp3_cast, he1, he2, he3]
      simp only [mul_pow, div_pow]
      simp_rw [Real.sq_sqrt (triangleDeltaSq_nonneg _ _ _)]
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
          Real.sq_sqrt (by positivity)]
      rw [hd1, hd2, hd4]
      have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
      have hm3 : (m : ℝ) + 3 ≠ 0 := by positivity
      have hc1' : (c : ℝ) + 1 ≠ 0 := by positivity
      have hc2' : (c : ℝ) + 2 ≠ 0 := by positivity
      have he1' : (e' : ℝ) + 1 ≠ 0 := by positivity
      have he2' : (e' : ℝ) + 2 ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    calc _ = (((-1 : ℝ) ^
            ((1 + (m + 1) + b + d + (m + 2) + f + c + e' + (e' + 1) + (c + 1)) / 2) *
            (-1 : ℝ) ^ triPeri b (c + 1) (m + 1) *
            (-1 : ℝ) ^ triPeri d (e' + 1) c) *
          ((((c + 1 : ℕ) : ℝ) + 1) *
            Real.sqrt ((((triHalf b (m + 2) c : ℕ) : ℝ) *
              (((triHalf b (c + 1) (m + 1) : ℕ) : ℝ))) /
              ((((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 2) *
                ((c : ℝ) + 1) * ((c : ℝ) + 2))) *
            Real.sqrt ((((triHalf d (c + 1) e' : ℕ) : ℝ) *
              (((triHalf d (e' + 1) c : ℕ) : ℝ))) /
              (((c : ℝ) + 1) * ((c : ℝ) + 2) * ((e' : ℝ) + 1) * ((e' : ℝ) + 2))) *
            (triangleDelta (m + 1) b (c + 1) * triangleDelta (m + 1) e' f *
              triangleDelta d b f * triangleDelta d e' (c + 1)))) *
          racahSumParams s₁ (s₂ - 1) s₃ s₄ (p₁ - 1) p₂ p₃ := by ring
      _ = _ := by rw [hsign, hmag]; dsimp only [KA]; ring
  · rw [racah6j_eq_zero_of_not_tetAdmissible htp, mul_zero]
    have hgt : min (p₁ - 1) (min p₂ p₃) < max (max s₁ (s₂ - 1)) (max s₃ s₄) := by
      have hp1_ge : min (p₁ - 1) (min p₂ p₃) ≤ p₁ - 1 := min_le_left _ _
      have hs1_le : s₁ ≤ max (max s₁ (s₂ - 1)) (max s₃ s₄) :=
        le_trans (le_max_left _ _) (le_max_left _ _)
      have hs4_le : s₄ ≤ max (max s₁ (s₂ - 1)) (max s₃ s₄) :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      obtain ⟨a1, a2, a3, a4⟩ := htet.1; obtain ⟨b1, b2, b3, b4⟩ := htet.2.1
      obtain ⟨c1, c2, c3, c4⟩ := htet.2.2.1; obtain ⟨d1, d2, d3, d4⟩ := htet.2.2.2
      have hfail : ¬ triangleAdmissible (m + 1) b (c + 1) ∨
          ¬ triangleAdmissible d e' (c + 1) := by
        by_contra hboth; push Not at hboth
        exact htp ⟨hboth.1, triangleAdmissible_perm23 h2, htet.2.2.1, hboth.2⟩
      rcases hfail with hf1 | hf2
      · have heq : m + 2 + b = c := by
          by_contra hne; apply hf1
          unfold triangleAdmissible SpinLabel at *; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
        have hp1s4 : p₁ = s₄ := by
          dsimp only [p₁, s₄]; unfold quadHalf triPeri SpinLabel at *; omega
        have hs4p : 1 ≤ s₄ := by dsimp only [s₄]; unfold triPeri SpinLabel at *; omega
        omega
      · have heq : d + (e' + 1) = c := by
          by_contra hne; apply hf2
          unfold triangleAdmissible SpinLabel at *; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
        have hp1s1 : p₁ = s₁ := by
          dsimp only [p₁, s₁]; unfold quadHalf triPeri SpinLabel at *; omega
        have hs1p : 1 ≤ s₁ := by dsimp only [s₁]; unfold triPeri SpinLabel at *; omega
        omega
    rw [racahSumParams_eq_zero_of_gt hgt, mul_zero, mul_zero]

private lemma racah6j_step_caseA (m b c d e' f : SpinLabel)
    (htet : tetAdmissible (m + 2) b c d (e' + 1) f)
    (h2 : triangleAdmissible (m + 1) f e') :
    racah6j (m + 2) b c d (e' + 1) f * racah6j 1 (m + 1) (m + 2) f (e' + 1) e' =
      ∑ c' ∈ clebschGordanRange (m + 1) b,
        (-1 : ℝ) ^ ((1 + (m + 1) + b + d + (m + 2) + f + c + e' + (e' + 1) + c') / 2) *
          ((c' : ℝ) + 1) *
          racah6j 1 (m + 1) (m + 2) b c c' *
          racah6j 1 c' c d (e' + 1) e' *
          racah6j (m + 1) b c' d e' f := by
  rw [sum_cgRange_spinHalf (m + 1) b c _
      (fun c' h => by
        have hnt : ¬ tetAdmissible 1 (m + 1) (m + 2) b c c' := fun ht => h ht.2.1
        rw [racah6j_eq_zero_of_not_tetAdmissible hnt]; ring)
      (fun c' h => by
        have hnt : ¬ tetAdmissible (m + 1) b c' d e' f := fun ht => h ht.1
        rw [racah6j_eq_zero_of_not_tetAdmissible hnt]; ring)]
  rw [caseA_term_minus m b c d e' f htet h2, caseA_term_plus m b c d e' f htet h2, ← mul_add]
  unfold caseAKA caseARhsMinus caseARhsPlus
  dsimp only
  set s₁ := triPeri (m + 2) b c
  set s₂ := triPeri (m + 2) (e' + 1) f
  set s₃ := triPeri d b f
  set s₄ := triPeri d (e' + 1) c
  set p₁ := quadHalf (m + 2) b d (e' + 1)
  set p₂ := quadHalf b c (e' + 1) f
  set p₃ := quadHalf (m + 2) c d f
  have hbal : s₁ + s₂ + s₃ + s₄ = p₁ + p₂ + p₃ := by
    obtain ⟨a1, a2, a3, a4⟩ := htet.1; obtain ⟨b1, b2, b3, b4⟩ := htet.2.1
    obtain ⟨c1, c2, c3, c4⟩ := htet.2.2.1; obtain ⟨d1, d2, d3, d4⟩ := htet.2.2.2
    dsimp only [s₁, s₂, s₃, s₄, p₁, p₂, p₃]; unfold triPeri quadHalf SpinLabel at *; omega
  have hs1 : 1 ≤ s₁ := by dsimp only [s₁]; unfold triPeri SpinLabel; omega
  have hs2 : 1 ≤ s₂ := by dsimp only [s₂]; unfold triPeri SpinLabel; omega
  have hs4 : 1 ≤ s₄ := by
    obtain ⟨d1, d2, d3, d4⟩ := htet.2.2.2
    dsimp only [s₄]; unfold triPeri SpinLabel at *; omega
  have hp1 : 1 ≤ p₁ := by dsimp only [p₁]; unfold quadHalf SpinLabel; omega
  have hp2 : 1 ≤ p₂ := by
    obtain ⟨b1, b2, b3, b4⟩ := htet.2.1
    dsimp only [p₂]; unfold quadHalf SpinLabel at *; omega
  have hp3 : 1 ≤ p₃ := by dsimp only [p₃]; unfold quadHalf SpinLabel; omega
  rw [← racahSumParams_caseA s₁ s₂ s₃ s₄ p₁ p₂ p₃ hs1 hs2 hs4 hp1 hp2 hp3 hbal]
  have hf1 : triangleAdmissible f (e' + 1) (m + 2) :=
    triangleAdmissible_rot (triangleAdmissible_perm23 htet.2.1)
  have hf2 : triangleAdmissible f (m + 1) e' := triangleAdmissible_perm12 h2
  rw [racah6j_half_plus_minus hf1 hf2]
  unfold racah6j
  simp only [htet, ite_true]
  unfold racahSum
  have hp1s3 : p₁ - s₃ = triHalf (m + 2) (e' + 1) f := by
    obtain ⟨a1, a2, a3, a4⟩ := htet.2.1; obtain ⟨b1, b2, b3, b4⟩ := htet.2.2.1
    dsimp only [p₁, s₃]; unfold quadHalf triPeri triHalf SpinLabel at *; omega
  have hp1s3_pos : (0 : ℝ) < (p₁ : ℝ) - (s₃ : ℝ) := by
    have hlt : s₃ < p₁ := by
      obtain ⟨a1, a2, a3, a4⟩ := htet.2.1; obtain ⟨b1, b2, b3, b4⟩ := htet.2.2.1
      obtain ⟨e1, e2, e3, e4⟩ := h2
      dsimp only [p₁, s₃]; unfold quadHalf triPeri SpinLabel at *; omega
    have : (s₃ : ℝ) < (p₁ : ℝ) := Nat.cast_lt.mpr hlt; linarith
  have hc1 : (s₁ : ℝ) + (s₄ : ℝ) - (p₁ : ℝ) + 1 = (c : ℝ) + 1 := by
    have hnat : s₁ + s₄ = p₁ + c := by
      obtain ⟨a1, a2, a3, a4⟩ := htet.1; obtain ⟨d1, d2, d3, d4⟩ := htet.2.2.2
      dsimp only [s₁, s₄, p₁]; unfold triPeri quadHalf SpinLabel at *; omega
    have hR : (s₁ : ℝ) + (s₄ : ℝ) = (p₁ : ℝ) + (c : ℝ) := by exact_mod_cast hnat
    linarith
  have hp1s3_eq : ((triHalf (m + 2) (e' + 1) f : ℕ) : ℝ) = (p₁ : ℝ) - (s₃ : ℝ) := by
    have hle : s₃ ≤ p₁ := by
      obtain ⟨a1, a2, a3, a4⟩ := htet.2.1; obtain ⟨b1, b2, b3, b4⟩ := htet.2.2.1
      dsimp only [p₁, s₃]; unfold quadHalf triPeri SpinLabel at *; omega
    rw [← hp1s3, Nat.cast_sub hle]
  have hs2_eq : triPeri f (e' + 1) (m + 2) = s₂ := by
    dsimp only [s₂]; unfold triPeri SpinLabel; omega
  rw [hc1, hs2_eq, hp1s3_eq]
  have hsq : Real.sqrt (((p₁ : ℝ) - (s₃ : ℝ)) * (((s₂ + 1 : ℕ) : ℝ)) /
        ((((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 2) *
          ((e' : ℝ) + 1) * ((e' : ℝ) + 2))) =
      Real.sqrt (((s₂ : ℝ) + 1) / (((m : ℝ) + 2) * ((m : ℝ) + 3) *
        ((e' : ℝ) + 1) * ((e' : ℝ) + 2) * ((p₁ : ℝ) - (s₃ : ℝ)))) *
        ((p₁ : ℝ) - (s₃ : ℝ)) := by
    have hrhs_nn : (0 : ℝ) ≤ Real.sqrt (((s₂ : ℝ) + 1) / (((m : ℝ) + 2) * ((m : ℝ) + 3) *
        ((e' : ℝ) + 1) * ((e' : ℝ) + 2) * ((p₁ : ℝ) - (s₃ : ℝ)))) * ((p₁ : ℝ) - (s₃ : ℝ)) :=
      mul_nonneg (Real.sqrt_nonneg _) hp1s3_pos.le
    rw [← Real.sqrt_sq hrhs_nn]
    congr 1
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hne : (p₁ : ℝ) - (s₃ : ℝ) ≠ 0 := hp1s3_pos.ne'
    have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
    have hm3 : (m : ℝ) + 3 ≠ 0 := by positivity
    have he1 : (e' : ℝ) + 1 ≠ 0 := by positivity
    have he2 : (e' : ℝ) + 2 ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  rw [hsq]
  have hcn : (c : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  rfl

private def caseBKB (m b c d e : SpinLabel) : ℝ :=
  let f := (m + 2) + e
  let s₂ := triPeri (m + 2) e f
  let D0 := triangleDelta (m + 2) b c * triangleDelta (m + 2) e f *
    triangleDelta d b f * triangleDelta d e c
  (-1 : ℝ) ^ s₂ * D0 *
    Real.sqrt (1 / (((m : ℝ) + 3) * ((e : ℝ) + 2))) /
      (((m : ℝ) + 2) * ((c : ℝ) + 1))

private def caseBRhsMinus (m b c d e : SpinLabel) : ℝ :=
  let f := (m + 2) + e
  let s₁ := triPeri (m + 2) b c
  let s₂ := triPeri (m + 2) e f
  let s₃ := triPeri d b f
  let s₄ := triPeri d e c
  let p₁ := quadHalf (m + 2) b d e
  let p₂ := quadHalf b c e f
  let p₃ := quadHalf (m + 2) c d f
  ((s₁ : ℝ) + 1) * ((p₁ : ℝ) - (s₁ : ℝ) + 1) *
    racahSumParams (s₁ - 1) s₂ s₃ s₄ p₁ p₂ (p₃ - 1)

private lemma caseB_term_minus (m b c d e : SpinLabel)
    (htet : tetAdmissible (m + 2) b c d e ((m + 2) + e)) :
    let f := (m + 2) + e
    (if 1 ≤ c then
      (-1 : ℝ) ^ ((1 + (m + 1) + b + d + (m + 2) + f + c + (e + 1) + e + (c - 1)) / 2) *
        (((c - 1 : ℕ) : ℝ) + 1) *
        racah6j 1 (m + 1) (m + 2) b c (c - 1) *
        racah6j 1 (c - 1) c d e (e + 1) *
        racah6j (m + 1) b (c - 1) d (e + 1) f
    else 0) =
      caseBKB m b c d e * caseBRhsMinus m b c d e := by
  intro f
  unfold caseBKB caseBRhsMinus
  dsimp only
  set s₁ := triPeri (m + 2) b c
  set s₂ := triPeri (m + 2) e f
  set s₃ := triPeri d b f
  set s₄ := triPeri d e c
  set p₁ := quadHalf (m + 2) b d e
  set p₂ := quadHalf b c e f
  set p₃ := quadHalf (m + 2) c d f
  set D0 := triangleDelta (m + 2) b c * triangleDelta (m + 2) e f *
    triangleDelta d b f * triangleDelta d e c
  set KB := (-1 : ℝ) ^ s₂ * D0 *
    Real.sqrt (1 / (((m : ℝ) + 3) * ((e : ℝ) + 2))) /
      (((m : ℝ) + 2) * ((c : ℝ) + 1))
  have hf_adm : triangleAdmissible (m + 1) (e + 1) f := by
    dsimp only [f]; unfold triangleAdmissible SpinLabel; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  by_cases hvalid : 1 ≤ c ∧ tetAdmissible (m + 1) b (c - 1) d (e + 1) f
  · obtain ⟨hc1, htm⟩ := hvalid
    simp only [hc1, ite_true]
    obtain ⟨c₀, rfl⟩ : ∃ c₀ : ℕ, c = c₀ + 1 := ⟨c - 1, by unfold SpinLabel at *; omega⟩
    have hcsub : c₀ + 1 - 1 = c₀ := by omega
    rw [hcsub] at htm ⊢
    have h1a : triangleAdmissible b (c₀ + 1) (m + 2) := triangleAdmissible_rot htet.1
    have h1b : triangleAdmissible b (m + 1) c₀ := triangleAdmissible_perm12 htm.1
    have h2a : triangleAdmissible d e (c₀ + 1) := htet.2.2.2
    have h2b : triangleAdmissible d c₀ (e + 1) := triangleAdmissible_perm23 htm.2.2.2
    rw [racah6j_half_plus_minus h1a h1b, racah6j_half_plus_plus h2a h2b]
    unfold racah6j
    simp only [htm, ite_true]
    have hpar_eq : ((1 + (m + 1) + b + d + (m + 2) + f + (c₀ + 1) + (e + 1) + e + c₀) / 2 +
        triPeri b (c₀ + 1) (m + 2) + triPeri d (e + 1) c₀) % 2 = s₂ % 2 := by
      obtain ⟨a1, a2, a3, a4⟩ := htet.1; obtain ⟨b1, b2, b3, b4⟩ := htet.2.1
      obtain ⟨c1, c2, c3, c4⟩ := htet.2.2.1; obtain ⟨d1, d2, d3, d4⟩ := htet.2.2.2
      dsimp only [s₂, f]; unfold triPeri SpinLabel at *; omega
    have hsign : (-1 : ℝ) ^
        ((1 + (m + 1) + b + d + (m + 2) + f + (c₀ + 1) + (e + 1) + e + c₀) / 2) *
        (-1 : ℝ) ^ triPeri b (c₀ + 1) (m + 2) *
        (-1 : ℝ) ^ triPeri d (e + 1) c₀ = (-1 : ℝ) ^ s₂ := by
      rw [← pow_add, ← pow_add, neg_one_pow_eq_of_modEq hpar_eq]
    have hsum_eq : racahSum (m + 1) b c₀ d (e + 1) f =
        racahSumParams (s₁ - 1) s₂ s₃ s₄ p₁ p₂ (p₃ - 1) := by
      unfold racahSum
      obtain ⟨a1, a2, a3, a4⟩ := htet.1; obtain ⟨b1, b2, b3, b4⟩ := htet.2.1
      obtain ⟨c1, c2, c3, c4⟩ := htet.2.2.1; obtain ⟨d1, d2, d3, d4⟩ := htet.2.2.2
      congr 1
      · dsimp only [s₁]; unfold triPeri SpinLabel at *; omega
      · dsimp only [s₂, f]; unfold triPeri SpinLabel at *; omega
      · dsimp only [s₄]; unfold triPeri SpinLabel at *; omega
      · dsimp only [p₁]; unfold quadHalf SpinLabel at *; omega
      · dsimp only [p₂, f]; unfold quadHalf SpinLabel at *; omega
      · dsimp only [p₃, f]; unfold quadHalf SpinLabel at *; omega
    rw [hsum_eq]
    have hp1s1 : p₁ - s₁ = triHalf d e (c₀ + 1) := by
      obtain ⟨a1, a2, a3, a4⟩ := htet.1; obtain ⟨d1, d2, d3, d4⟩ := htet.2.2.2
      dsimp only [p₁, s₁]; unfold quadHalf triPeri triHalf SpinLabel at *; omega
    have hp1s1_cast : (p₁ : ℝ) - (s₁ : ℝ) + 1 = ((triHalf d e (c₀ + 1) + 1 : ℕ) : ℝ) := by
      have hle : s₁ ≤ p₁ := by
        obtain ⟨a1, a2, a3, a4⟩ := htet.1; obtain ⟨d1, d2, d3, d4⟩ := htet.2.2.2
        dsimp only [p₁, s₁]; unfold quadHalf triPeri SpinLabel at *; omega
      rw [← Nat.cast_sub hle, hp1s1]; push_cast; ring
    have hmag : (((c₀ : ℝ) + 1) *
        Real.sqrt ((((triHalf (m + 2) (c₀ + 1) b : ℕ) : ℝ) *
          (((triPeri b (c₀ + 1) (m + 2) + 1 : ℕ) : ℝ))) /
          ((((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 2) *
            ((c₀ : ℝ) + 1) * ((c₀ : ℝ) + 2))) *
        Real.sqrt ((((triHalf d (c₀ + 1) e : ℕ) : ℝ) *
          (((triHalf d (e + 1) c₀ : ℕ) : ℝ))) /
          (((c₀ : ℝ) + 1) * ((c₀ : ℝ) + 2) * ((e : ℝ) + 1) * ((e : ℝ) + 2))) *
        (triangleDelta (m + 1) b c₀ * triangleDelta (m + 1) (e + 1) f *
          triangleDelta d b f * triangleDelta d (e + 1) c₀)) =
        D0 * Real.sqrt (1 / (((m : ℝ) + 3) * ((e : ℝ) + 2))) /
          (((m : ℝ) + 2) * (((c₀ + 1 : ℕ) : ℝ) + 1)) *
          (((s₁ : ℝ) + 1) * ((p₁ : ℝ) - (s₁ : ℝ) + 1)) := by
      refine (sq_eq_sq₀ ?_ ?_).mp ?_
      · refine mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _)) ?_
        unfold triangleDelta; positivity
      · rw [hp1s1_cast]; dsimp only [D0]; unfold triangleDelta; positivity
      have ht1_pos : (0 : ℝ) < ((triHalf (m + 2) (c₀ + 1) b : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < triHalf (m + 2) (c₀ + 1) b by
          obtain ⟨a1, a2, a3, a4⟩ := htet.1; obtain ⟨b1, b2, b3, b4⟩ := htm.1
          unfold triHalf SpinLabel at *; omega)
      have ht4_pos : (0 : ℝ) < ((triHalf d (c₀ + 1) e : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < triHalf d (c₀ + 1) e by
          obtain ⟨a1, a2, a3, a4⟩ := htet.2.2.2; obtain ⟨b1, b2, b3, b4⟩ := htm.2.2.2
          unfold triHalf SpinLabel at *; omega)
      have hne1 : ((triHalf (m + 2) (c₀ + 1) b : ℕ) : ℝ) ≠ 0 := ht1_pos.ne'
      have hne4 : ((triHalf d (c₀ + 1) e : ℕ) : ℝ) ≠ 0 := ht4_pos.ne'
      have hd1 : triangleDeltaSq (m + 1) b c₀ =
          (((triPeri (m + 2) b (c₀ + 1) + 1 : ℕ) : ℝ) / ((triHalf (m + 2) (c₀ + 1) b : ℕ) : ℝ)) *
            triangleDeltaSq (m + 2) b (c₀ + 1) := by
        have h := triangleDeltaSq_dec_both htet.1 htm.1
        rw [div_mul_eq_mul_div, eq_div_iff hne1]; exact h
      have hd2 := triangleDeltaSq_stretched_step m e
      have hd4 : triangleDeltaSq d (e + 1) c₀ =
          (((triHalf d e (c₀ + 1) + 1 : ℕ) : ℝ) / ((triHalf d (c₀ + 1) e : ℕ) : ℝ)) *
            triangleDeltaSq d e (c₀ + 1) := by
        have h := triangleDeltaSq_swap_step
          (triangleAdmissible_rot (triangleAdmissible_rot htet.2.2.2))
          (triangleAdmissible_rot (triangleAdmissible_rot htm.2.2.2))
        rw [triangleDeltaSq_perm12 c₀ d (e + 1), triangleDeltaSq_perm23 d c₀ (e + 1),
            triangleDeltaSq_perm12 (c₀ + 1) d e, triangleDeltaSq_perm23 d (c₀ + 1) e] at h
        have eA : triHalf (c₀ + 1) d e = triHalf d (c₀ + 1) e := by unfold triHalf SpinLabel; omega
        rw [eA] at h
        rw [div_mul_eq_mul_div, eq_div_iff hne4]; exact h
      have hs1_eq : triPeri b (c₀ + 1) (m + 2) = s₁ := by
        dsimp only [s₁]; unfold triPeri SpinLabel; omega
      have hs1_eq' : triPeri (m + 2) b (c₀ + 1) = s₁ := rfl
      have he3 : triHalf d (e + 1) c₀ = triHalf d e (c₀ + 1) + 1 := by
        obtain ⟨a1, a2, a3, a4⟩ := htet.2.2.2; obtain ⟨b1, b2, b3, b4⟩ := htm.2.2.2
        unfold triHalf SpinLabel at *; omega
      dsimp only [D0, f]; unfold triangleDelta
      rw [hp1s1_cast, hs1_eq, he3]
      simp only [mul_pow, div_pow]
      simp_rw [Real.sq_sqrt (triangleDeltaSq_nonneg _ _ _)]
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
          Real.sq_sqrt (by positivity)]
      rw [hd1, hd2, hd4, hs1_eq']
      have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
      have hm3 : (m : ℝ) + 3 ≠ 0 := by positivity
      have hc1' : (c₀ : ℝ) + 1 ≠ 0 := by positivity
      have hc2' : (c₀ : ℝ) + 2 ≠ 0 := by positivity
      have he1 : (e : ℝ) + 1 ≠ 0 := by positivity
      have he2 : (e : ℝ) + 2 ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    calc _ = (((-1 : ℝ) ^
            ((1 + (m + 1) + b + d + (m + 2) + f + (c₀ + 1) + (e + 1) + e + c₀) / 2) *
            (-1 : ℝ) ^ triPeri b (c₀ + 1) (m + 2) *
            (-1 : ℝ) ^ triPeri d (e + 1) c₀) *
          (((c₀ : ℝ) + 1) *
            Real.sqrt ((((triHalf (m + 2) (c₀ + 1) b : ℕ) : ℝ) *
              (((triPeri b (c₀ + 1) (m + 2) + 1 : ℕ) : ℝ))) /
              ((((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 2) *
                ((c₀ : ℝ) + 1) * ((c₀ : ℝ) + 2))) *
            Real.sqrt ((((triHalf d (c₀ + 1) e : ℕ) : ℝ) *
              (((triHalf d (e + 1) c₀ : ℕ) : ℝ))) /
              (((c₀ : ℝ) + 1) * ((c₀ : ℝ) + 2) * ((e : ℝ) + 1) * ((e : ℝ) + 2))) *
            (triangleDelta (m + 1) b c₀ * triangleDelta (m + 1) (e + 1) f *
              triangleDelta d b f * triangleDelta d (e + 1) c₀))) *
          racahSumParams (s₁ - 1) s₂ s₃ s₄ p₁ p₂ (p₃ - 1) := by ring
      _ = _ := by rw [hsign, hmag]; dsimp only [KB]; ring
  · have hlhs0 : (if 1 ≤ c then
        (-1 : ℝ) ^ ((1 + (m + 1) + b + d + (m + 2) + f + c + (e + 1) + e + (c - 1)) / 2) *
          (((c - 1 : ℕ) : ℝ) + 1) *
          racah6j 1 (m + 1) (m + 2) b c (c - 1) *
          racah6j 1 (c - 1) c d e (e + 1) *
          racah6j (m + 1) b (c - 1) d (e + 1) f
        else 0) = 0 := by
      split_ifs with hc1
      · have hnt : ¬ tetAdmissible (m + 1) b (c - 1) d (e + 1) f := fun ht => hvalid ⟨hc1, ht⟩
        rw [racah6j_eq_zero_of_not_tetAdmissible hnt, mul_zero]
      · rfl
    have hgt : min p₁ (min p₂ (p₃ - 1)) < max (max (s₁ - 1) s₂) (max s₃ s₄) := by
      have hp3_ge : min p₁ (min p₂ (p₃ - 1)) ≤ p₃ - 1 :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      have hs2_le : s₂ ≤ max (max (s₁ - 1) s₂) (max s₃ s₄) :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      have hs3_le : s₃ ≤ max (max (s₁ - 1) s₂) (max s₃ s₄) :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      obtain ⟨a1, a2, a3, a4⟩ := htet.1; obtain ⟨b1, b2, b3, b4⟩ := htet.2.1
      obtain ⟨c1, c2, c3, c4⟩ := htet.2.2.1; obtain ⟨d1, d2, d3, d4⟩ := htet.2.2.2
      by_cases hc1 : 1 ≤ c
      · have hnt : ¬ tetAdmissible (m + 1) b (c - 1) d (e + 1) f := fun ht => hvalid ⟨hc1, ht⟩
        have hfail : ¬ triangleAdmissible (m + 1) b (c - 1) ∨
            ¬ triangleAdmissible d (e + 1) (c - 1) := by
          by_contra hboth; push Not at hboth
          exact hnt ⟨hboth.1, hf_adm, htet.2.2.1, hboth.2⟩
        rcases hfail with hf1 | hf2
        · have heq : m + 2 + c = b := by
            by_contra hne; apply hf1
            unfold triangleAdmissible SpinLabel at *; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
          have hp3s3 : p₃ = s₃ := by
            dsimp only [p₃, s₃, f]; unfold quadHalf triPeri SpinLabel at *; omega
          have hs3p : 1 ≤ s₃ := by dsimp only [s₃, f]; unfold triPeri SpinLabel at *; omega
          omega
        · have heq : d + c = e := by
            by_contra hne; apply hf2
            unfold triangleAdmissible SpinLabel at *; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
          have hp3s2 : p₃ = s₂ := by
            dsimp only [p₃, s₂, f]; unfold quadHalf triPeri SpinLabel at *; omega
          have hs2p : 1 ≤ s₂ := by dsimp only [s₂, f]; unfold triPeri SpinLabel at *; omega
          omega
      · have hc0 : c = 0 := by unfold SpinLabel at *; omega
        have hp3s2 : p₃ = s₂ := by
          dsimp only [p₃, s₂, f]; unfold quadHalf triPeri SpinLabel at *; omega
        have hs2p : 1 ≤ s₂ := by dsimp only [s₂, f]; unfold triPeri SpinLabel at *; omega
        omega
    rw [hlhs0, racahSumParams_eq_zero_of_gt hgt, mul_zero, mul_zero]

private lemma caseB_term_plus (m b c d e : SpinLabel)
    (htet : tetAdmissible (m + 2) b c d e ((m + 2) + e)) :
    let f := (m + 2) + e
    let s₁ := triPeri (m + 2) b c
    let s₂ := triPeri (m + 2) e f
    let s₃ := triPeri d b f
    let s₄ := triPeri d e c
    let p₁ := quadHalf (m + 2) b d e
    let p₂ := quadHalf b c e f
    let p₃ := quadHalf (m + 2) c d f
    let D0 := triangleDelta (m + 2) b c * triangleDelta (m + 2) e f *
      triangleDelta d b f * triangleDelta d e c
    let KB := (-1 : ℝ) ^ s₂ * D0 *
      Real.sqrt (1 / (((m : ℝ) + 3) * ((e : ℝ) + 2))) /
        (((m : ℝ) + 2) * ((c : ℝ) + 1))
    (-1 : ℝ) ^ ((1 + (m + 1) + b + d + (m + 2) + f + c + (e + 1) + e + (c + 1)) / 2) *
      (((c + 1 : ℕ) : ℝ) + 1) *
      racah6j 1 (m + 1) (m + 2) b c (c + 1) *
      racah6j 1 (c + 1) c d e (e + 1) *
      racah6j (m + 1) b (c + 1) d (e + 1) f =
      KB * (((p₂ : ℝ) - (s₂ : ℝ) + 1) * ((p₂ : ℝ) - (s₃ : ℝ) + 1) *
        racahSumParams s₁ s₂ s₃ (s₄ + 1) p₁ (p₂ + 1) p₃) := by
  intro f s₁ s₂ s₃ s₄ p₁ p₂ p₃ D0 KB
  have hf_adm : triangleAdmissible (m + 1) (e + 1) f := by
    dsimp only [f]; unfold triangleAdmissible SpinLabel; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  have hdec1 : triangleAdmissible d (e + 1) (c + 1) := by
    obtain ⟨d1, d2, d3, d4⟩ := htet.2.2.2
    unfold triangleAdmissible SpinLabel at *; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  by_cases htp : tetAdmissible (m + 1) b (c + 1) d (e + 1) f
  · have h1a : triangleAdmissible b c (m + 2) := triangleAdmissible_rot htet.1
    have h1b : triangleAdmissible b (m + 1) (c + 1) := triangleAdmissible_perm12 htp.1
    have h2a : triangleAdmissible d (e + 1) (c + 1) := hdec1
    have h2b : triangleAdmissible d c e := triangleAdmissible_perm23 htet.2.2.2
    rw [racah6j_swap23 1 (c + 1) c d e (e + 1),
        racah6j_half_plus_plus h1a h1b, racah6j_half_plus_minus h2a h2b]
    unfold racah6j
    simp only [htp, ite_true]
    have hpar_eq : ((1 + (m + 1) + b + d + (m + 2) + f + c + (e + 1) + e + (c + 1)) / 2 +
        triPeri b (c + 1) (m + 1) + triPeri d (e + 1) (c + 1)) % 2 = s₂ % 2 := by
      obtain ⟨a1, a2, a3, a4⟩ := htet.1; obtain ⟨b1, b2, b3, b4⟩ := htet.2.1
      obtain ⟨c1, c2, c3, c4⟩ := htet.2.2.1; obtain ⟨d1, d2, d3, d4⟩ := htet.2.2.2
      dsimp only [s₂, f]; unfold triPeri SpinLabel at *; omega
    have hsign : (-1 : ℝ) ^
        ((1 + (m + 1) + b + d + (m + 2) + f + c + (e + 1) + e + (c + 1)) / 2) *
        (-1 : ℝ) ^ triPeri b (c + 1) (m + 1) *
        (-1 : ℝ) ^ triPeri d (e + 1) (c + 1) = (-1 : ℝ) ^ s₂ := by
      rw [← pow_add, ← pow_add, neg_one_pow_eq_of_modEq hpar_eq]
    have hsum_eq : racahSum (m + 1) b (c + 1) d (e + 1) f =
        racahSumParams s₁ s₂ s₃ (s₄ + 1) p₁ (p₂ + 1) p₃ := by
      unfold racahSum
      obtain ⟨a1, a2, a3, a4⟩ := htet.1; obtain ⟨b1, b2, b3, b4⟩ := htet.2.1
      obtain ⟨c1, c2, c3, c4⟩ := htet.2.2.1; obtain ⟨d1, d2, d3, d4⟩ := htet.2.2.2
      congr 1
      · dsimp only [s₁]; unfold triPeri SpinLabel at *; omega
      · dsimp only [s₂, f]; unfold triPeri SpinLabel at *; omega
      · dsimp only [s₄]; unfold triPeri SpinLabel at *; omega
      · dsimp only [p₁]; unfold quadHalf SpinLabel at *; omega
      · dsimp only [p₂, f]; unfold quadHalf SpinLabel at *; omega
      · dsimp only [p₃, f]; unfold quadHalf SpinLabel at *; omega
    rw [hsum_eq]
    have hp2s2 : p₂ - s₂ = triHalf b c (m + 2) := by
      obtain ⟨a1, a2, a3, a4⟩ := htet.1; obtain ⟨b1, b2, b3, b4⟩ := htet.2.1
      dsimp only [p₂, s₂]; unfold quadHalf triPeri triHalf SpinLabel at *; omega
    have hp2s3 : p₂ - s₃ = triHalf e c d := by
      obtain ⟨c1, c2, c3, c4⟩ := htet.2.2.1; obtain ⟨d1, d2, d3, d4⟩ := htet.2.2.2
      dsimp only [p₂, s₃]; unfold quadHalf triPeri triHalf SpinLabel at *; omega
    have hp22_cast : (p₂ : ℝ) - (s₂ : ℝ) + 1 = ((triHalf b c (m + 2) + 1 : ℕ) : ℝ) := by
      have hle : s₂ ≤ p₂ := by
        obtain ⟨a1, a2, a3, a4⟩ := htet.1; obtain ⟨b1, b2, b3, b4⟩ := htet.2.1
        dsimp only [p₂, s₂]; unfold quadHalf triPeri SpinLabel at *; omega
      rw [← Nat.cast_sub hle, hp2s2]; push_cast; ring
    have hp23_cast : (p₂ : ℝ) - (s₃ : ℝ) + 1 = ((triHalf e c d + 1 : ℕ) : ℝ) := by
      have hle : s₃ ≤ p₂ := by
        obtain ⟨c1, c2, c3, c4⟩ := htet.2.2.1; obtain ⟨d1, d2, d3, d4⟩ := htet.2.2.2
        dsimp only [p₂, s₃]; unfold quadHalf triPeri SpinLabel at *; omega
      rw [← Nat.cast_sub hle, hp2s3]; push_cast; ring
    have hmag : ((((c + 1 : ℕ) : ℝ) + 1) *
        Real.sqrt ((((triHalf b (m + 2) c : ℕ) : ℝ) *
          (((triHalf b (c + 1) (m + 1) : ℕ) : ℝ))) /
          ((((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 2) *
            ((c : ℝ) + 1) * ((c : ℝ) + 2))) *
        Real.sqrt ((((triHalf (c + 1) (e + 1) d : ℕ) : ℝ) *
          (((triPeri d (e + 1) (c + 1) + 1 : ℕ) : ℝ))) /
          (((c : ℝ) + 1) * ((c : ℝ) + 2) * ((e : ℝ) + 1) * ((e : ℝ) + 2))) *
        (triangleDelta (m + 1) b (c + 1) * triangleDelta (m + 1) (e + 1) f *
          triangleDelta d b f * triangleDelta d (e + 1) (c + 1))) =
        D0 * Real.sqrt (1 / (((m : ℝ) + 3) * ((e : ℝ) + 2))) /
          (((m : ℝ) + 2) * ((c : ℝ) + 1)) *
          (((p₂ : ℝ) - (s₂ : ℝ) + 1) * ((p₂ : ℝ) - (s₃ : ℝ) + 1)) := by
      refine (sq_eq_sq₀ ?_ ?_).mp ?_
      · refine mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _)) ?_
        unfold triangleDelta; positivity
      · rw [hp22_cast, hp23_cast]; dsimp only [D0]; unfold triangleDelta; positivity
      have ht1_pos : (0 : ℝ) < ((triHalf (m + 2) b c : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < triHalf (m + 2) b c by
          obtain ⟨a1, a2, a3, a4⟩ := htet.1; obtain ⟨b1, b2, b3, b4⟩ := htp.1
          unfold triHalf SpinLabel at *; omega)
      have hne1 : ((triHalf (m + 2) b c : ℕ) : ℝ) ≠ 0 := ht1_pos.ne'
      have hd1 : triangleDeltaSq (m + 1) b (c + 1) =
          (((triHalf b c (m + 2) + 1 : ℕ) : ℝ) / ((triHalf (m + 2) b c : ℕ) : ℝ)) *
            triangleDeltaSq (m + 2) b c := by
        have h := triangleDeltaSq_swap_step htet.1 htp.1
        rw [div_mul_eq_mul_div, eq_div_iff hne1]; exact h
      have hd2 := triangleDeltaSq_stretched_step m e
      have hd4 : triangleDeltaSq d (e + 1) (c + 1) =
          (((triHalf (c + 1) (e + 1) d : ℕ) : ℝ) / (((triPeri d (e + 1) (c + 1) + 1 : ℕ) : ℝ))) *
            triangleDeltaSq d e c := by
        have h := triangleDeltaSq_dec_both
          (triangleAdmissible_rot (triangleAdmissible_rot hdec1))
          (triangleAdmissible_rot (triangleAdmissible_rot htet.2.2.2))
        rw [triangleDeltaSq_perm12 c d e, triangleDeltaSq_perm23 d c e,
            triangleDeltaSq_perm12 (c + 1) d (e + 1),
            triangleDeltaSq_perm23 d (c + 1) (e + 1)] at h
        have ep : triPeri (c + 1) d (e + 1) = triPeri d (e + 1) (c + 1) := by
          unfold triPeri SpinLabel; omega
        rw [ep] at h
        have hpos2 : (((triPeri d (e + 1) (c + 1) + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
        rw [div_mul_eq_mul_div, eq_div_iff hpos2]; linarith
      have he1 : triHalf b (m + 2) c = triHalf (m + 2) b c := by unfold triHalf SpinLabel; omega
      have he2 : triHalf b (c + 1) (m + 1) = triHalf b c (m + 2) + 1 := by
        obtain ⟨a1, a2, a3, a4⟩ := htet.1; obtain ⟨b1, b2, b3, b4⟩ := htp.1
        unfold triHalf SpinLabel at *; omega
      have he3 : triHalf (c + 1) (e + 1) d = triHalf e c d + 1 := by
        obtain ⟨d1, d2, d3, d4⟩ := htet.2.2.2; unfold triHalf SpinLabel at *; omega
      dsimp only [D0, f]; unfold triangleDelta
      rw [hp22_cast, hp23_cast, he1, he2]
      simp only [mul_pow, div_pow]
      simp_rw [Real.sq_sqrt (triangleDeltaSq_nonneg _ _ _)]
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
          Real.sq_sqrt (by positivity)]
      rw [hd1, hd2, hd4, he3]
      have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
      have hm3 : (m : ℝ) + 3 ≠ 0 := by positivity
      have hc1' : (c : ℝ) + 1 ≠ 0 := by positivity
      have hc2' : (c : ℝ) + 2 ≠ 0 := by positivity
      have he1' : (e : ℝ) + 1 ≠ 0 := by positivity
      have he2' : (e : ℝ) + 2 ≠ 0 := by positivity
      have hp4 : (((triPeri d (e + 1) (c + 1) + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    calc _ = (((-1 : ℝ) ^
            ((1 + (m + 1) + b + d + (m + 2) + f + c + (e + 1) + e + (c + 1)) / 2) *
            (-1 : ℝ) ^ triPeri b (c + 1) (m + 1) *
            (-1 : ℝ) ^ triPeri d (e + 1) (c + 1)) *
          ((((c + 1 : ℕ) : ℝ) + 1) *
            Real.sqrt ((((triHalf b (m + 2) c : ℕ) : ℝ) *
              (((triHalf b (c + 1) (m + 1) : ℕ) : ℝ))) /
              ((((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 2) *
                ((c : ℝ) + 1) * ((c : ℝ) + 2))) *
            Real.sqrt ((((triHalf (c + 1) (e + 1) d : ℕ) : ℝ) *
              (((triPeri d (e + 1) (c + 1) + 1 : ℕ) : ℝ))) /
              (((c : ℝ) + 1) * ((c : ℝ) + 2) * ((e : ℝ) + 1) * ((e : ℝ) + 2))) *
            (triangleDelta (m + 1) b (c + 1) * triangleDelta (m + 1) (e + 1) f *
              triangleDelta d b f * triangleDelta d (e + 1) (c + 1)))) *
          racahSumParams s₁ s₂ s₃ (s₄ + 1) p₁ (p₂ + 1) p₃ := by ring
      _ = _ := by rw [hsign, hmag]; dsimp only [KB]; ring
  · rw [racah6j_eq_zero_of_not_tetAdmissible htp, mul_zero]
    have hgt : min p₁ (min (p₂ + 1) p₃) < max (max s₁ s₂) (max s₃ (s₄ + 1)) := by
      have hp1_ge : min p₁ (min (p₂ + 1) p₃) ≤ p₁ := min_le_left _ _
      have hs4_le : s₄ + 1 ≤ max (max s₁ s₂) (max s₃ (s₄ + 1)) :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      obtain ⟨a1, a2, a3, a4⟩ := htet.1; obtain ⟨d1, d2, d3, d4⟩ := htet.2.2.2
      have hfail : ¬ triangleAdmissible (m + 1) b (c + 1) := fun h1 =>
        htp ⟨h1, hf_adm, htet.2.2.1, hdec1⟩
      have heq : m + 2 + b = c := by
        by_contra hne; apply hfail
        unfold triangleAdmissible SpinLabel at *; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
      have hp1s4 : p₁ = s₄ := by
        dsimp only [p₁, s₄]; unfold quadHalf triPeri SpinLabel at *; omega
      omega
    rw [racahSumParams_eq_zero_of_gt hgt, mul_zero, mul_zero]

private lemma racah6j_step_caseB (m b c d e : SpinLabel)
    (htet : tetAdmissible (m + 2) b c d e ((m + 2) + e)) :
    let f := (m + 2) + e
    racah6j (m + 2) b c d e f * racah6j 1 (m + 1) (m + 2) f e (e + 1) =
      ∑ c' ∈ clebschGordanRange (m + 1) b,
        (-1 : ℝ) ^ ((1 + (m + 1) + b + d + (m + 2) + f + c + (e + 1) + e + c') / 2) *
          ((c' : ℝ) + 1) *
          racah6j 1 (m + 1) (m + 2) b c c' *
          racah6j 1 c' c d e (e + 1) *
          racah6j (m + 1) b c' d (e + 1) f := by
  intro f
  rw [sum_cgRange_spinHalf (m + 1) b c _
      (fun c' h => by
        have hnt : ¬ tetAdmissible 1 (m + 1) (m + 2) b c c' := fun ht => h ht.2.1
        rw [racah6j_eq_zero_of_not_tetAdmissible hnt]; ring)
      (fun c' h => by
        have hnt : ¬ tetAdmissible (m + 1) b c' d (e + 1) f := fun ht => h ht.1
        rw [racah6j_eq_zero_of_not_tetAdmissible hnt]; ring)]
  rw [caseB_term_minus m b c d e htet, caseB_term_plus m b c d e htet]
  unfold caseBKB caseBRhsMinus
  dsimp only
  rw [← mul_add]
  set s₁ := triPeri (m + 2) b c
  set s₂ := triPeri (m + 2) e f
  set s₃ := triPeri d b f
  set s₄ := triPeri d e c
  set p₁ := quadHalf (m + 2) b d e
  set p₂ := quadHalf b c e f
  set p₃ := quadHalf (m + 2) c d f
  have hbal : s₁ + s₂ + s₃ + s₄ = p₁ + p₂ + p₃ := by
    obtain ⟨a1, a2, a3, a4⟩ := htet.1; obtain ⟨b1, b2, b3, b4⟩ := htet.2.1
    obtain ⟨c1, c2, c3, c4⟩ := htet.2.2.1; obtain ⟨d1, d2, d3, d4⟩ := htet.2.2.2
    dsimp only [s₁, s₂, s₃, s₄, p₁, p₂, p₃]; unfold triPeri quadHalf SpinLabel at *; omega
  have hs1_pos : 1 ≤ s₁ := by dsimp only [s₁]; unfold triPeri SpinLabel; omega
  have hs1 : s₁ ≤ p₁ := by
    obtain ⟨a1, a2, a3, a4⟩ := htet.1; obtain ⟨d1, d2, d3, d4⟩ := htet.2.2.2
    dsimp only [s₁, p₁]; unfold triPeri quadHalf SpinLabel at *; omega
  have hs2 : s₂ ≤ p₁ := by
    obtain ⟨c1, c2, c3, c4⟩ := htet.2.2.1
    dsimp only [s₂, p₁, f]; unfold triPeri quadHalf SpinLabel at *; omega
  have hs4 : s₄ ≤ p₁ := by
    obtain ⟨a1, a2, a3, a4⟩ := htet.1; obtain ⟨d1, d2, d3, d4⟩ := htet.2.2.2
    dsimp only [s₄, p₁]; unfold triPeri quadHalf SpinLabel at *; omega
  have hp1_eq : p₁ = s₃ := by
    obtain ⟨c1, c2, c3, c4⟩ := htet.2.2.1
    dsimp only [p₁, s₃, f]; unfold triPeri quadHalf SpinLabel at *; omega
  have hp2 : p₁ ≤ p₂ := by
    obtain ⟨c1, c2, c3, c4⟩ := htet.2.2.1; obtain ⟨d1, d2, d3, d4⟩ := htet.2.2.2
    dsimp only [p₁, p₂, f]; unfold quadHalf SpinLabel at *; omega
  have hp3 : p₁ ≤ p₃ := by
    obtain ⟨a1, a2, a3, a4⟩ := htet.1; obtain ⟨c1, c2, c3, c4⟩ := htet.2.2.1
    dsimp only [p₁, p₃, f]; unfold quadHalf SpinLabel at *; omega
  have hp3_pos : 1 ≤ p₃ := by omega
  have hs1_add : (s₁ - 1) + 1 = s₁ := by omega
  have hp3_add : (p₃ - 1) + 1 = p₃ := by omega
  have hcaseB := racahSumParams_caseB_stretched (s₁ - 1) s₂ s₃ s₄ p₁ p₂ (p₃ - 1)
    (by omega) hs2 hs4 hp1_eq hp2 (by omega) (by omega)
  rw [hs1_add, hp3_add] at hcaseB
  rw [← hcaseB]
  have hf1 : triangleAdmissible f e (m + 2) :=
    triangleAdmissible_rot (triangleAdmissible_perm23 htet.2.1)
  have hf2 : triangleAdmissible f (m + 1) (e + 1) := by
    dsimp only [f]; unfold triangleAdmissible SpinLabel; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  rw [racah6j_half_plus_plus hf1 hf2]
  unfold racah6j
  have htet' : tetAdmissible (m + 2) b c d e f := htet
  simp only [htet', ite_true]
  unfold racahSum
  have hc1 : (s₁ : ℝ) + (s₄ : ℝ) - (p₁ : ℝ) + 1 = (c : ℝ) + 1 := by
    have hnat : s₁ + s₄ = p₁ + c := by
      obtain ⟨a1, a2, a3, a4⟩ := htet.1; obtain ⟨d1, d2, d3, d4⟩ := htet.2.2.2
      dsimp only [s₁, s₄, p₁]; unfold triPeri quadHalf SpinLabel at *; omega
    have hR : (s₁ : ℝ) + (s₄ : ℝ) = (p₁ : ℝ) + (c : ℝ) := by exact_mod_cast hnat
    linarith
  have hp3s4 : (p₃ : ℝ) - (s₄ : ℝ) = (m : ℝ) + 2 := by
    have hnat : p₃ = s₄ + (m + 2) := by
      obtain ⟨d1, d2, d3, d4⟩ := htet.2.2.2
      dsimp only [p₃, s₄, f]; unfold quadHalf triPeri SpinLabel at *; omega
    have hR : (p₃ : ℝ) = (s₄ : ℝ) + ((m : ℝ) + 2) := by exact_mod_cast hnat
    linarith
  have ht1 : triHalf f (m + 2) e = m + 2 := by dsimp only [f]; unfold triHalf SpinLabel; omega
  have ht2 : triHalf f (e + 1) (m + 1) = e + 1 := by
    dsimp only [f]; unfold triHalf SpinLabel; omega
  have hs2_eq : triPeri f (e + 1) (m + 1) = s₂ := by
    dsimp only [s₂, f]; unfold triPeri SpinLabel; omega
  rw [hc1, hp3s4, ht1, ht2, hs2_eq]
  have hsq : Real.sqrt ((((m + 2 : ℕ) : ℝ) * (((e + 1 : ℕ) : ℝ))) /
        ((((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 2) *
          ((e : ℝ) + 1) * ((e : ℝ) + 2))) =
      Real.sqrt (1 / (((m : ℝ) + 3) * ((e : ℝ) + 2))) := by
    congr 1
    have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
    have hm3 : (m : ℝ) + 3 ≠ 0 := by positivity
    have he1 : (e : ℝ) + 1 ≠ 0 := by positivity
    have he2 : (e : ℝ) + 2 ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  rw [hsq]
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have hcn : (c : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem recoupling6j_eq_racah6j (a b c d e f : SpinLabel) :
    recoupling6j a b c d e f = racah6j a b c d e f := by
  induction a generalizing b c d e f with
  | zero => exact recoupling6j_zero_eq_racah6j b c d e f
  | succ k ih =>
    cases k with
    | zero => exact recoupling6j_one_eq_racah6j b c d e f
    | succ m =>
      by_cases htet : tetAdmissible (m + 2) b c d e f
      · have hbdf : triangleAdmissible b d f := triangleAdmissible_perm12 htet.2.2.1
        by_cases hlt : f < (m + 2) + e
        · have he_pos : 1 ≤ e := by
            obtain ⟨b1, b2, b3, b4⟩ := htet.2.1; unfold SpinLabel at *; omega
          obtain ⟨e', rfl⟩ : ∃ e' : ℕ, e = e' + 1 := ⟨e - 1, by unfold SpinLabel at *; omega⟩
          have h2 : triangleAdmissible (m + 1) f e' := by
            obtain ⟨b1, b2, b3, b4⟩ := htet.2.1
            unfold triangleAdmissible SpinLabel at *; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
          have h3 : triangleAdmissible 1 e' (e' + 1) := by
            unfold triangleAdmissible SpinLabel; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
          have hbe := recoupling6j_biedenharn_elliott 1 (m + 1) b d (m + 2) f c e' (e' + 1)
            hbdf h2 h3
          rw [recoupling6j_one_eq_racah6j] at hbe
          simp_rw [recoupling6j_one_eq_racah6j, ih] at hbe
          rw [← racah6j_step_caseA m b c d e' f htet h2] at hbe
          have hnz : racah6j 1 (m + 1) (m + 2) f (e' + 1) e' ≠ 0 :=
            racah6j_half_plus_minus_ne_zero
              (triangleAdmissible_rot (triangleAdmissible_perm23 htet.2.1))
              (triangleAdmissible_perm12 h2)
          exact mul_right_cancel₀ hnz hbe
        · have hfeq : f = (m + 2) + e := by
            obtain ⟨b1, b2, b3, b4⟩ := htet.2.1; unfold SpinLabel at *; omega
          subst hfeq
          have h2 : triangleAdmissible (m + 1) ((m + 2) + e) (e + 1) := by
            unfold triangleAdmissible SpinLabel; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
          have h3 : triangleAdmissible 1 (e + 1) e := by
            unfold triangleAdmissible SpinLabel; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
          have hbe := recoupling6j_biedenharn_elliott 1 (m + 1) b d (m + 2) ((m + 2) + e)
            c (e + 1) e hbdf h2 h3
          rw [recoupling6j_one_eq_racah6j] at hbe
          simp_rw [recoupling6j_one_eq_racah6j, ih] at hbe
          rw [← racah6j_step_caseB m b c d e htet] at hbe
          have hnz : racah6j 1 (m + 1) (m + 2) ((m + 2) + e) e (e + 1) ≠ 0 :=
            racah6j_half_plus_plus_ne_zero
              (triangleAdmissible_rot (triangleAdmissible_perm23 htet.2.1))
              (triangleAdmissible_perm12 h2)
          exact mul_right_cancel₀ hnz hbe
      · rw [recoupling6j_eq_zero_of_not_tetAdmissible htet,
            racah6j_eq_zero_of_not_tetAdmissible htet]

def wigner6j (a b c d e f : SpinLabel) : ℝ := racah6j a b c d e f

theorem wigner6j_eq_racah6j (a b c d e f : SpinLabel) :
    wigner6j a b c d e f = racah6j a b c d e f := rfl

theorem wigner6j_eq_recoupling6j (a b c d e f : SpinLabel) :
    wigner6j a b c d e f = recoupling6j a b c d e f :=
  (recoupling6j_eq_racah6j a b c d e f).symm

theorem recouplingCoeff_eq_wigner6j (n₁ n₂ n₃ n n₁₂ n₂₃ : SpinLabel) :
    recouplingCoeff n₁ n₂ n₃ n n₁₂ n₂₃ =
      (-1 : ℝ) ^ ((n₁ + n₂ + n₃ + n) / 2) *
        Real.sqrt (((n₁₂ : ℝ) + 1) * ((n₂₃ : ℝ) + 1)) *
        wigner6j n₁ n₂ n₁₂ n₃ n n₂₃ := by
  rw [wigner6j_eq_recoupling6j]
  exact recouplingCoeff_eq_recoupling6j n₁ n₂ n₃ n n₁₂ n₂₃

theorem wigner6j_eq_zero_of_not_tetAdmissible {a b c d e f : SpinLabel}
    (h : ¬ tetAdmissible a b c d e f) : wigner6j a b c d e f = 0 :=
  racah6j_eq_zero_of_not_tetAdmissible h

theorem wigner6j_swap12 (a b c d e f : SpinLabel) :
    wigner6j b a c e d f = wigner6j a b c d e f := (racah6j_swap12 a b c d e f).symm

theorem wigner6j_swap23 (a b c d e f : SpinLabel) :
    wigner6j a c b d f e = wigner6j a b c d e f := (racah6j_swap23 a b c d e f).symm

theorem wigner6j_swap13 (a b c d e f : SpinLabel) :
    wigner6j c b a f e d = wigner6j a b c d e f := (racah6j_swap13 a b c d e f).symm

theorem wigner6j_flip12 (a b c d e f : SpinLabel) :
    wigner6j d e c a b f = wigner6j a b c d e f := (racah6j_flip12 a b c d e f).symm

theorem wigner6j_flip13 (a b c d e f : SpinLabel) :
    wigner6j d b f a e c = wigner6j a b c d e f := (racah6j_flip13 a b c d e f).symm

theorem wigner6j_flip23 (a b c d e f : SpinLabel) :
    wigner6j a e f d b c = wigner6j a b c d e f := (racah6j_flip23 a b c d e f).symm

theorem wigner6j_cycle_cols (a b c d e f : SpinLabel) :
    wigner6j b c a e f d = wigner6j a b c d e f := (racah6j_cycle_cols a b c d e f).symm

theorem wigner6j_orthogonality_left (a b d e f f' : SpinLabel)
    (h1 : triangleAdmissible b d f) (h2 : triangleAdmissible a f e) :
    (∑ c ∈ clebschGordanRange a b,
      ((c : ℝ) + 1) * ((f : ℝ) + 1) * wigner6j a b c d e f * wigner6j a b c d e f') =
      if f = f' then 1 else 0 := by
  simp_rw [wigner6j_eq_recoupling6j]
  exact recoupling6j_orthogonality_left a b d e f f' h1 h2

theorem wigner6j_orthogonality_right (a b d e c c' : SpinLabel)
    (h1 : triangleAdmissible a b c) (h2 : triangleAdmissible c d e) :
    (∑ f ∈ clebschGordanRange b d,
      ((c : ℝ) + 1) * ((f : ℝ) + 1) * wigner6j a b c d e f * wigner6j a b c' d e f) =
      if c = c' then 1 else 0 := by
  simp_rw [wigner6j_eq_recoupling6j]
  exact recoupling6j_orthogonality_right a b d e c c' h1 h2

theorem wigner6j_sq_le_inv_dim (a b c d e f : SpinLabel) :
    ((c : ℝ) + 1) * ((f : ℝ) + 1) * (wigner6j a b c d e f) ^ 2 ≤ 1 := by
  by_cases htet : tetAdmissible a b c d e f
  · have h1 : triangleAdmissible b d f := triangleAdmissible_perm12 htet.2.2.1
    have h2 : triangleAdmissible a f e := triangleAdmissible_perm23 htet.2.1
    have horth := wigner6j_orthogonality_left a b d e f f h1 h2
    simp only [ite_true] at horth
    have hmem : c ∈ clebschGordanRange a b :=
      (triangleAdmissible_iff_mem_clebschGordanRange a b c).mp htet.1
    calc ((c : ℝ) + 1) * ((f : ℝ) + 1) * (wigner6j a b c d e f) ^ 2
        = ((c : ℝ) + 1) * ((f : ℝ) + 1) * wigner6j a b c d e f * wigner6j a b c d e f := by ring
      _ ≤ ∑ x ∈ clebschGordanRange a b,
            ((x : ℝ) + 1) * ((f : ℝ) + 1) * wigner6j a b x d e f * wigner6j a b x d e f :=
          Finset.single_le_sum
            (f := fun (x : SpinLabel) =>
              ((x : ℝ) + 1) * ((f : ℝ) + 1) * wigner6j a b x d e f * wigner6j a b x d e f)
            (fun x _ => by
              have : ((x : ℝ) + 1) * ((f : ℝ) + 1) * wigner6j a b x d e f * wigner6j a b x d e f =
                  ((x : ℝ) + 1) * ((f : ℝ) + 1) * (wigner6j a b x d e f) ^ 2 := by ring
              rw [this]; positivity) hmem
      _ = 1 := horth
  · rw [wigner6j_eq_zero_of_not_tetAdmissible htet]; norm_num

theorem wigner6j_biedenharn_elliott (n₁ n₂ n₃ n₄ n₁₂ n₃₄ n₁₂₃ n₂₃₄ N : SpinLabel) :
    wigner6j n₁₂ n₃ n₁₂₃ n₄ N n₃₄ * wigner6j n₁ n₂ n₁₂ n₃₄ N n₂₃₄ =
      ∑ n₂₃ ∈ clebschGordanRange n₂ n₃,
        (-1 : ℝ) ^ ((n₁ + n₂ + n₃ + n₄ + n₁₂ + n₃₄ + n₁₂₃ + n₂₃₄ + N + n₂₃) / 2) *
          ((n₂₃ : ℝ) + 1) *
          wigner6j n₁ n₂ n₁₂ n₃ n₁₂₃ n₂₃ *
          wigner6j n₁ n₂₃ n₁₂₃ n₄ N n₂₃₄ *
          wigner6j n₂ n₃ n₂₃ n₄ n₂₃₄ n₃₄ := by
  by_cases h1 : triangleAdmissible n₃ n₄ n₃₄
  · by_cases h2 : triangleAdmissible n₂ n₃₄ n₂₃₄
    · by_cases h3 : triangleAdmissible n₁ n₂₃₄ N
      · simp_rw [wigner6j_eq_recoupling6j]
        exact recoupling6j_biedenharn_elliott n₁ n₂ n₃ n₄ n₁₂ n₃₄ n₁₂₃ n₂₃₄ N h1 h2 h3
      · have hl : ¬ tetAdmissible n₁ n₂ n₁₂ n₃₄ N n₂₃₄ :=
          fun ht => h3 (triangleAdmissible_perm23 ht.2.1)
        rw [wigner6j_eq_zero_of_not_tetAdmissible hl, mul_zero]
        symm; apply Finset.sum_eq_zero; intro n₂₃ _
        have hr : ¬ tetAdmissible n₁ n₂₃ n₁₂₃ n₄ N n₂₃₄ :=
          fun ht => h3 (triangleAdmissible_perm23 ht.2.1)
        rw [wigner6j_eq_zero_of_not_tetAdmissible hr]; ring
    · have hl : ¬ tetAdmissible n₁ n₂ n₁₂ n₃₄ N n₂₃₄ :=
        fun ht => h2 (triangleAdmissible_perm12 ht.2.2.1)
      rw [wigner6j_eq_zero_of_not_tetAdmissible hl, mul_zero]
      symm; apply Finset.sum_eq_zero; intro n₂₃ _
      have hr : ¬ tetAdmissible n₂ n₃ n₂₃ n₄ n₂₃₄ n₃₄ :=
        fun ht => h2 (triangleAdmissible_perm23 ht.2.1)
      rw [wigner6j_eq_zero_of_not_tetAdmissible hr]; ring
  · have hl : ¬ tetAdmissible n₁₂ n₃ n₁₂₃ n₄ N n₃₄ :=
      fun ht => h1 (triangleAdmissible_perm12 ht.2.2.1)
    rw [wigner6j_eq_zero_of_not_tetAdmissible hl, zero_mul]
    symm; apply Finset.sum_eq_zero; intro n₂₃ _
    have hr : ¬ tetAdmissible n₂ n₃ n₂₃ n₄ n₂₃₄ n₃₄ :=
      fun ht => h1 (triangleAdmissible_perm12 ht.2.2.1)
    rw [wigner6j_eq_zero_of_not_tetAdmissible hr]; ring

theorem wigner6j_biedenharn_elliott_dlmf (a b c d e f p q r : SpinLabel) :
    wigner6j p q r e a d * wigner6j p q r f b c =
      ∑ x ∈ clebschGordanRange a b,
        (-1 : ℝ) ^ ((a + b + c + d + e + f + p + q + r + x) / 2) *
          ((x : ℝ) + 1) *
          wigner6j a b x c d p *
          wigner6j c d x e f q *
          wigner6j e f x b a r := by
  have hbe := wigner6j_biedenharn_elliott e a b c r p f d q
  have hl1 : wigner6j p q r f b c = wigner6j r b f c q p := by
    rw [← wigner6j_swap13 p q r f b c, ← wigner6j_flip23 r q p c b f]
  have hl2 : wigner6j p q r e a d = wigner6j e a r p q d :=
    (wigner6j_flip12 p q r e a d).symm
  rw [hl1, hl2, mul_comm, hbe]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hr1 : wigner6j e f x b a r = wigner6j e a r b f x := by
    rw [← wigner6j_swap23 e f x b a r, ← wigner6j_flip23 e x f b r a,
        ← wigner6j_swap23 e r a b x f]
  have hr2 : wigner6j c d x e f q = wigner6j e x f c q d := by
    rw [← wigner6j_flip12 c d x e f q, ← wigner6j_swap23 e f x c d q]
  have hsum : e + a + b + c + r + p + f + d + q + x =
      a + b + c + d + e + f + p + q + r + x := by unfold SpinLabel; omega
  rw [hr1, hr2, hsum]
  ring

theorem wigner6j_zero_left {b c d : SpinLabel} (h : triangleAdmissible b c d) :
    wigner6j 0 b b d c c =
      (-1 : ℝ) ^ (triPeri b c d) * Real.sqrt (1 / (((b : ℝ) + 1) * ((c : ℝ) + 1))) :=
  racah6j_zero_left h

theorem wigner6j_half_plus_minus {x w z : SpinLabel}
    (h1 : triangleAdmissible w (z + 1) (x + 1)) (h2 : triangleAdmissible w x z) :
    wigner6j 1 x (x + 1) w (z + 1) z =
      (-1 : ℝ) ^ (triPeri w (z + 1) (x + 1)) *
        Real.sqrt ((((triHalf (x + 1) (z + 1) w : ℕ) : ℝ) *
          (((triPeri w (z + 1) (x + 1) + 1 : ℕ) : ℝ))) /
          (((x : ℝ) + 1) * ((x : ℝ) + 2) * ((z : ℝ) + 1) * ((z : ℝ) + 2))) :=
  racah6j_half_plus_minus h1 h2

theorem wigner6j_half_plus_plus {x w z : SpinLabel}
    (h1 : triangleAdmissible w z (x + 1)) (h2 : triangleAdmissible w x (z + 1)) :
    wigner6j 1 x (x + 1) w z (z + 1) =
      (-1 : ℝ) ^ (triPeri w (z + 1) x) *
        Real.sqrt ((((triHalf w (x + 1) z : ℕ) : ℝ) *
          (((triHalf w (z + 1) x : ℕ) : ℝ))) /
          (((x : ℝ) + 1) * ((x : ℝ) + 2) * ((z : ℝ) + 1) * ((z : ℝ) + 2))) :=
  racah6j_half_plus_plus h1 h2

theorem wigner6j_half_all_triplet : wigner6j 1 1 2 1 1 2 = 1 / 6 :=
  racah6j_half_all_triplet

theorem wigner6j_half_all_singlet : wigner6j 1 1 0 1 1 0 = -1 / 2 :=
  racah6j_half_all_singlet

theorem wigner6j_half_mixed : wigner6j 1 1 2 1 1 0 = 1 / 2 :=
  racah6j_half_mixed

theorem wigner6j_spin1_all : wigner6j 2 2 2 2 2 2 = 1 / 6 :=
  racah6j_spin1_all

theorem wigner6j_spin1_singlet : wigner6j 2 2 0 2 2 0 = 1 / 3 :=
  racah6j_spin1_singlet

theorem wigner6j_spin1_quadruplet : wigner6j 2 2 4 2 2 4 = 1 / 30 :=
  racah6j_spin1_quadruplet

theorem wigner6j_spin1_mixed : wigner6j 2 2 2 2 2 4 = 1 / 6 :=
  racah6j_spin1_mixed

assert_pure_kernel recoupling6j_eq_racah6j
assert_pure_kernel wigner6j
assert_pure_kernel wigner6j_eq_racah6j
assert_pure_kernel wigner6j_eq_recoupling6j
assert_pure_kernel recouplingCoeff_eq_wigner6j
assert_pure_kernel wigner6j_eq_zero_of_not_tetAdmissible
assert_pure_kernel wigner6j_swap12
assert_pure_kernel wigner6j_swap23
assert_pure_kernel wigner6j_swap13
assert_pure_kernel wigner6j_flip12
assert_pure_kernel wigner6j_flip13
assert_pure_kernel wigner6j_flip23
assert_pure_kernel wigner6j_cycle_cols
assert_pure_kernel wigner6j_orthogonality_left
assert_pure_kernel wigner6j_orthogonality_right
assert_pure_kernel wigner6j_sq_le_inv_dim
assert_pure_kernel wigner6j_biedenharn_elliott
assert_pure_kernel wigner6j_biedenharn_elliott_dlmf
assert_pure_kernel wigner6j_zero_left
assert_pure_kernel wigner6j_half_plus_minus
assert_pure_kernel wigner6j_half_plus_plus
assert_pure_kernel wigner6j_half_all_triplet
assert_pure_kernel wigner6j_half_all_singlet
assert_pure_kernel wigner6j_half_mixed
assert_pure_kernel wigner6j_spin1_all
assert_pure_kernel wigner6j_spin1_singlet
assert_pure_kernel wigner6j_spin1_quadruplet
assert_pure_kernel wigner6j_spin1_mixed

assert_no_sorry recoupling6j_eq_racah6j
assert_no_sorry wigner6j_eq_recoupling6j
assert_no_sorry recouplingCoeff_eq_wigner6j
assert_no_sorry wigner6j_orthogonality_left
assert_no_sorry wigner6j_orthogonality_right
assert_no_sorry wigner6j_sq_le_inv_dim
assert_no_sorry wigner6j_biedenharn_elliott
assert_no_sorry wigner6j_biedenharn_elliott_dlmf
assert_no_sorry wigner6j_zero_left
assert_no_sorry wigner6j_half_plus_minus
assert_no_sorry wigner6j_half_plus_plus
assert_no_sorry wigner6j_half_all_triplet
assert_no_sorry wigner6j_half_all_singlet
assert_no_sorry wigner6j_half_mixed
assert_no_sorry wigner6j_spin1_all
assert_no_sorry wigner6j_spin1_singlet
assert_no_sorry wigner6j_spin1_quadruplet
assert_no_sorry wigner6j_spin1_mixed

end PhysProof.SU2Wigner6j
