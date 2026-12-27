import PhysProof.Foundations.ItFromBit.AnswerLimit

/-! The one-bit rule — Assumed: the squares (2p-1)² of k questions sum to at most 1. For one fixed use of a shared pair this is the quadratic Bell inequality of Uffink (2002) and gives CHSH ≤ 2√2; pure states with ±1 observables obey it. -/

namespace PhysProof.ItFromBit

open Finset Real

noncomputable section

def bias (p : ℝ) : ℝ := 2 * p - 1

def OneBit {k : ℕ} (p : Fin k → ℝ) : Prop := ∑ i, bias (p i) ^ 2 ≤ 1

theorem OneBit.others_random {k : ℕ} {p : Fin k → ℝ} (h : OneBit p) {i j : Fin k} (hij : i ≠ j)
    (hi : p i = 0 ∨ p i = 1) : p j = 1 / 2 := by
  have h1 : bias (p i) ^ 2 = 1 := by rcases hi with hi | hi <;> rw [hi] <;> norm_num [bias]
  have h2 : bias (p i) ^ 2 + bias (p j) ^ 2 ≤ ∑ l, bias (p l) ^ 2 := by
    rw [← sum_pair (f := fun l => bias (p l) ^ 2) hij]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have h3 : bias (p j) ^ 2 = 0 :=
    le_antisymm (by unfold OneBit at h; linarith) (sq_nonneg _)
  have h4 : bias (p j) = 0 := by simpa using h3
  unfold bias at h4
  linarith

theorem oneBit_iff_ball {k : ℕ} (p : Fin k → ℝ) :
    OneBit p ↔ WithLp.toLp 2 (fun i => bias (p i)) ∈ (ball k).states := by
  rw [ball, mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.norm_sq_eq]
  simp [OneBit]

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure Box where
  chance : Bool → Bool → Bool → Bool → ℝ
  nonneg : ∀ x y a b, 0 ≤ chance x y a b
  total : ∀ x y, ∑ a, ∑ b, chance x y a b = 1
  alice_blind : ∀ x a, ∑ b, chance x false a b = ∑ b, chance x true a b
  bob_blind : ∀ y b, ∑ a, chance false y a b = ∑ a, chance true y a b

namespace Box

def corr (P : Box) (x y : Bool) : ℝ :=
  P.chance x y true true + P.chance x y false false
    - P.chance x y true false - P.chance x y false true

def chsh (P : Box) : ℝ :=
  P.corr false false + P.corr false true + P.corr true false - P.corr true true

theorem abs_corr_le (P : Box) (x y : Bool) : |P.corr x y| ≤ 1 := by
  have h := P.total x y
  simp only [Fintype.sum_bool] at h
  have h1 := P.nonneg x y true true
  have h2 := P.nonneg x y true false
  have h3 := P.nonneg x y false true
  have h4 := P.nonneg x y false false
  unfold corr
  rw [abs_le]
  constructor <;> linarith

theorem chsh_le_four (P : Box) : P.chsh ≤ 4 := by
  have h1 := abs_le.1 (P.abs_corr_le false false)
  have h2 := abs_le.1 (P.abs_corr_le false true)
  have h3 := abs_le.1 (P.abs_corr_le true false)
  have h4 := abs_le.1 (P.abs_corr_le true true)
  unfold chsh
  linarith [h1.2, h2.2, h3.2, h4.1]

def noisy (E : ℝ) (h0 : 0 ≤ E) (h1 : E ≤ 1) : Box where
  chance x y a b := if (a ^^ b) = (x && y) then (1 + E) / 4 else (1 - E) / 4
  nonneg x y a b := by split_ifs <;> linarith
  total x y := by cases x <;> cases y <;> simp <;> ring
  alice_blind x a := by cases x <;> cases a <;> simp <;> ring
  bob_blind y b := by cases y <;> cases b <;> simp <;> ring

theorem noisy_corr (E : ℝ) (h0 : 0 ≤ E) (h1 : E ≤ 1) (x y : Bool) :
    (noisy E h0 h1).corr x y = if x && y then -E else E := by
  cases x <;> cases y <;> simp [corr, noisy] <;> ring

theorem noisy_chsh (E : ℝ) (h0 : 0 ≤ E) (h1 : E ≤ 1) : (noisy E h0 h1).chsh = 4 * E := by
  simp only [chsh, noisy_corr]
  simp
  ring

theorem exists_chsh_eq_four : ∃ P : Box, P.chsh = 4 :=
  ⟨noisy 1 zero_le_one le_rfl, by rw [noisy_chsh, mul_one]⟩

def recover (P : Box) (y : Bool) : ℝ :=
  (∑ d₀, ∑ d₁, ∑ a, ∑ b,
    if ((d₀ ^^ a) ^^ b) = (if y then d₁ else d₀) then P.chance (d₀ ^^ d₁) y a b else 0) / 4

theorem bias_recover_false (P : Box) :
    bias (P.recover false) = (P.corr false false + P.corr true false) / 2 := by
  have h1 := P.total false false
  have h2 := P.total true false
  simp only [Fintype.sum_bool] at h1 h2
  simp [bias, recover, corr]
  linarith

theorem bias_recover_true (P : Box) :
    bias (P.recover true) = (P.corr false true - P.corr true true) / 2 := by
  have h1 := P.total false true
  have h2 := P.total true true
  simp only [Fintype.sum_bool] at h1 h2
  simp [bias, recover, corr]
  linarith

theorem chsh_eq_bias (P : Box) :
    P.chsh = 2 * (bias (P.recover false) + bias (P.recover true)) := by
  rw [bias_recover_false, bias_recover_true, chsh]
  ring

def OneBitRecovery (P : Box) : Prop :=
  OneBit ![P.recover false, P.recover true]

theorem oneBitRecovery_iff (P : Box) :
    P.OneBitRecovery ↔ bias (P.recover false) ^ 2 + bias (P.recover true) ^ 2 ≤ 1 := by
  simp [OneBitRecovery, OneBit, Fin.sum_univ_two]

theorem OneBitRecovery.chsh_le {P : Box} (h : P.OneBitRecovery) : P.chsh ≤ 2 * √2 := by
  rw [chsh_eq_bias]
  have h2 : (bias (P.recover false) + bias (P.recover true)) ^ 2 ≤ 2 := by
    rw [oneBitRecovery_iff] at h
    nlinarith [sq_nonneg (bias (P.recover false) - bias (P.recover true))]
  have := Real.le_sqrt_of_sq_le h2
  linarith

def QuantumCorrelated (P : Box) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (ψ : H)
    (A B : Bool → H →ₗ[ℂ] H), ‖ψ‖ = 1 ∧
    (∀ x, (A x).IsSymmetric ∧ ∀ v, A x (A x v) = v) ∧
    (∀ y, (B y).IsSymmetric ∧ ∀ v, B y (B y v) = v) ∧
    (∀ x y v, A x (B y v) = B y (A x v)) ∧
    ∀ x y, P.corr x y = (inner ℂ ψ (A x (B y ψ))).re

theorem QuantumCorrelated.oneBitRecovery {P : Box} (h : P.QuantumCorrelated) :
    P.OneBitRecovery := by
  obtain ⟨H, _, _, ψ, A, B, hψ, hA, hB, -, hP⟩ := h
  have nA : ∀ x, ‖A x ψ‖ = 1 := fun x => by
    have : inner ℂ (A x ψ) (A x ψ) = inner ℂ ψ ψ := by rw [(hA x).1, (hA x).2]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hψ] at this
    have h2 : ‖A x ψ‖ ^ 2 = 1 := by exact_mod_cast this
    nlinarith [norm_nonneg (A x ψ)]
  have nB : ∀ y, ‖B y ψ‖ = 1 := fun y => by
    have : inner ℂ (B y ψ) (B y ψ) = inner ℂ ψ ψ := by rw [(hB y).1, (hB y).2]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hψ] at this
    have h2 : ‖B y ψ‖ ^ 2 = 1 := by exact_mod_cast this
    nlinarith [norm_nonneg (B y ψ)]
  have hc : ∀ x y, P.corr x y = (inner ℂ (A x ψ) (B y ψ)).re := fun x y => by
    rw [hP, (hA x).1]
  have b1 : |P.corr false false + P.corr true false| ≤ ‖A false ψ + A true ψ‖ := by
    rw [hc, hc, ← Complex.add_re, ← inner_add_left]
    calc _ ≤ ‖inner ℂ (A false ψ + A true ψ) (B false ψ)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖A false ψ + A true ψ‖ * ‖B false ψ‖ := norm_inner_le_norm _ _
      _ = _ := by rw [nB, mul_one]
  have b2 : |P.corr false true - P.corr true true| ≤ ‖A false ψ - A true ψ‖ := by
    rw [hc, hc, ← Complex.sub_re, ← inner_sub_left]
    calc _ ≤ ‖inner ℂ (A false ψ - A true ψ) (B true ψ)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖A false ψ - A true ψ‖ * ‖B true ψ‖ := norm_inner_le_norm _ _
      _ = _ := by rw [nB, mul_one]
  have hp := parallelogram_law_with_norm ℂ (A false ψ) (A true ψ)
  rw [nA, nA] at hp
  have s1 := pow_le_pow_left₀ (abs_nonneg _) b1 2
  have s2 := pow_le_pow_left₀ (abs_nonneg _) b2 2
  rw [sq_abs] at s1 s2
  rw [oneBitRecovery_iff, bias_recover_false, bias_recover_true]
  nlinarith

theorem noisy_oneBitRecovery_iff (E : ℝ) (h0 : 0 ≤ E) (h1 : E ≤ 1) :
    (noisy E h0 h1).OneBitRecovery ↔ (noisy E h0 h1).chsh ≤ 2 * √2 := by
  refine ⟨OneBitRecovery.chsh_le, fun h => ?_⟩
  rw [oneBitRecovery_iff, bias_recover_false, bias_recover_true]
  rw [noisy_chsh] at h
  simp only [noisy_corr]
  have h2 : (2 * E) ^ 2 ≤ √2 ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  rw [Real.sq_sqrt zero_le_two] at h2
  simp
  linarith

theorem QuantumCorrelated.chsh_le {P : Box} (h : P.QuantumCorrelated) : P.chsh ≤ 2 * √2 :=
  h.oneBitRecovery.chsh_le

end Box

end

end PhysProof.ItFromBit
