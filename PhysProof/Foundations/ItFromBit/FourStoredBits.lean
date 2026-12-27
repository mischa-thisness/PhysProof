import PhysProof.Foundations.ItFromBit.Qubit

/-! Four bits in one qubit — Reading back one of four bits succeeds with average chance at most 0.743; a cited code has 0.7414…. Balls of dimension 4 or more, also one bit each, reach 0.75. The exact maximum is open. -/

namespace PhysProof.ItFromBit

open Finset Matrix

theorem le_cubic {u : ℝ} (h0 : 0 ≤ u) :
    u ≤ 4013 / 2000 + 251 / 500 * ((u ^ 2 - 4) / 2) - 7 / 96 * ((u ^ 2 - 4) / 2) ^ 2 +
      1 / 64 * ((u ^ 2 - 4) / 2) ^ 3 := by
  have h1 : 0 ≤ (u ^ 2 - 81 / 20 * u + 3823 / 1000) ^ 2 *
      (u ^ 2 + 81 / 10 * u + (81 / 20) ^ 2 + 3823 / 1000) := by positivity
  nlinarith [sq_nonneg (u - 2), sq_nonneg (u ^ 2)]

theorem trace_powers {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.IsHermitian) :
    S.trace = ∑ i, hS.eigenvalues i ∧ (S * S).trace = ∑ i, hS.eigenvalues i ^ 2 ∧
      (S * S * S).trace = ∑ i, hS.eigenvalues i ^ 3 := by
  set U : Matrix (Fin 3) (Fin 3) ℝ := (hS.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ) with hU
  set D : Matrix (Fin 3) (Fin 3) ℝ := diagonal hS.eigenvalues with hD
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hS.eigenvectorUnitary
  have h : S = U * D * star U := by
    have := hS.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have h2 : S * S = U * (D * D) * star U := by
    calc S * S = U * D * (star U * U) * D * star U := by rw [h]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have h3 : S * S * S = U * (D * D * D) * star U := by
    calc S * S * S = U * (D * D) * (star U * U) * D * star U := by
          rw [h2]; nth_rw 1 [h]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have ht : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, (U * M * star U).trace = M.trace := fun M => by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [h, ht, hD, trace_diagonal]
  · rw [h2, ht, hD, diagonal_mul_diagonal, trace_diagonal]
    exact sum_congr rfl fun i _ => by ring
  · rw [h3, ht, hD, diagonal_mul_diagonal, diagonal_mul_diagonal, trace_diagonal]
    exact sum_congr rfl fun i _ => by ring

theorem three_dim_gram (v : Fin 4 → E 3) (hv : ∀ i, ‖v i‖ = 1) (a b c d e f : ℝ)
    (ha : inner ℝ (v 0) (v 1) = a) (hb : inner ℝ (v 0) (v 2) = b) (hc : inner ℝ (v 0) (v 3) = c)
    (hd : inner ℝ (v 1) (v 2) = d) (he : inner ℝ (v 1) (v 3) = e) (hf : inner ℝ (v 2) (v 3) = f) :
    9 * (a * b * d + a * c * e + b * c * f + d * e * f) ≤
      7 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2) - 6 := by
  let V : Matrix (Fin 4) (Fin 3) ℝ := of fun i a => v i a
  have hG : V * Vᵀ = !![1, a, b, c; a, 1, d, e; b, d, 1, f; c, e, f, 1] := by
    have h : ∀ i j, (V * Vᵀ) i j = inner ℝ (v i) (v j) := fun i j => by
      rw [Matrix.mul_apply, PiLp.inner_apply]
      exact sum_congr rfl fun a _ => mul_comm _ _
    have h1 : ∀ i, inner ℝ (v i) (v i) = (1 : ℝ) := fun i => by
      rw [real_inner_self_eq_norm_sq, hv, one_pow]
    ext i j
    rw [h]
    fin_cases i <;> fin_cases j <;>
      first | exact h1 _ | assumption | exact (real_inner_comm _ _).trans ‹_›
  have hS : (Vᵀ * V).PosSemidef := by
    simpa using posSemidef_conjTranspose_mul_self V
  have hl := hS.eigenvalues_nonneg
  obtain ⟨t1, t2, t3⟩ := trace_powers hS.1
  have e1 : (Vᵀ * V).trace = (V * Vᵀ).trace := trace_mul_comm _ _
  have e2 : (Vᵀ * V * (Vᵀ * V)).trace = (V * Vᵀ * (V * Vᵀ)).trace := by
    rw [Matrix.mul_assoc, trace_mul_comm]; simp only [Matrix.mul_assoc]
  have e3 : (Vᵀ * V * (Vᵀ * V) * (Vᵀ * V)).trace = (V * Vᵀ * (V * Vᵀ) * (V * Vᵀ)).trace := by
    simp only [Matrix.mul_assoc]; rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [e1, hG] at t1
  rw [e2, hG] at t2
  rw [e3, hG] at t3
  simp only [Fin.sum_univ_three] at t1 t2 t3
  have l0 := hl 0
  have l1 := hl 1
  have l2 := hl 2
  generalize hS.1.eigenvalues 0 = x at *
  generalize hS.1.eigenvalues 1 = y at *
  generalize hS.1.eigenvalues 2 = z at *
  simp [trace, Fin.sum_univ_four] at t1 t2 t3
  have k1 : x + y + z = 4 := by linarith
  have k2 : x ^ 2 + y ^ 2 + z ^ 2 = 4 + 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2) := by
    rw [← t2]; ring
  have k3 : x ^ 3 + y ^ 3 + z ^ 3 = 4 + 6 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2) +
      6 * (a * b * d + a * c * e + b * c * f + d * e * f) := by
    rw [← t3]; ring
  have k4 : 0 ≤ x * (y - z) ^ 2 + y * (x - z) ^ 2 + z * (x - y) ^ 2 := by positivity
  have k5 : z = 4 - x - y := by linarith
  subst k5
  nlinarith

theorem sum_norm_four_le (v : Fin 4 → E 3) (hv : ∀ i, ‖v i‖ = 1) :
    ∑ x, ‖signed v x‖ ≤ 16 * (243 / 125) := by
  obtain ⟨a, ha⟩ : ∃ a, inner ℝ (v 0) (v 1) = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ a, inner ℝ (v 0) (v 2) = a := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ a, inner ℝ (v 0) (v 3) = a := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ a, inner ℝ (v 1) (v 2) = a := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ a, inner ℝ (v 1) (v 3) = a := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ a, inner ℝ (v 2) (v 3) = a := ⟨_, rfl⟩
  have hgram := three_dim_gram v hv a b c d e f ha hb hc hd he hf
  let Y : (Fin 4 → Bool) → ℝ := fun x =>
    sgn (x 0) * sgn (x 1) * a + sgn (x 0) * sgn (x 2) * b + sgn (x 0) * sgn (x 3) * c +
      sgn (x 1) * sgn (x 2) * d + sgn (x 1) * sgn (x 3) * e + sgn (x 2) * sgn (x 3) * f
  have hY : ∀ x, (‖signed v x‖ ^ 2 - 4) / 2 = Y x := by
    intro x
    have h1 : ∀ i, inner ℝ (v i) (v i) = (1 : ℝ) := fun i => by
      rw [real_inner_self_eq_norm_sq, hv, one_pow]
    have hb' := hb; have hc' := hc; have hd' := hd; have he' := he; have hf' := hf; have ha' := ha
    rw [real_inner_comm] at ha' hb' hc' hd' he' hf'
    rw [← real_inner_self_eq_norm_sq, signed]
    simp only [Fin.sum_univ_four, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, h1, ha, hb, hc, hd, he, hf, ha', hb', hc', hd', he', hf', Y]
    linear_combination (sgn_mul_self (x 0) + sgn_mul_self (x 1) + sgn_mul_self (x 2) +
      sgn_mul_self (x 3)) / 2
  have h1 : ∀ x, ‖signed v x‖ ≤ 4013 / 2000 + 251 / 500 * Y x - 7 / 96 * Y x ^ 2 +
      1 / 64 * Y x ^ 3 := fun x => by
    rw [← hY]; exact le_cubic (norm_nonneg _)
  refine (sum_le_sum fun x _ => h1 x).trans ?_
  have h2 : ∑ x, (4013 / 2000 + 251 / 500 * Y x - 7 / 96 * Y x ^ 2 + 1 / 64 * Y x ^ 3) =
      16 * (4013 / 2000 - 7 / 96 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2) +
        6 / 64 * (a * b * d + a * c * e + b * c * f + d * e * f)) := by
    let q : Bool → Bool → Bool → Bool → (Fin 0 → Bool) → Fin 4 → Bool := fun s t u w z =>
      Fin.cons s (Fin.cons t (Fin.cons u (Fin.cons w z)))
    have h3 : ∀ s t u w z, Y (q s t u w z) = sgn s * sgn t * a + sgn s * sgn u * b +
        sgn s * sgn w * c + sgn t * sgn u * d + sgn t * sgn w * e + sgn u * sgn w * f :=
      fun _ _ _ _ _ => rfl
    simp only [sum_cons, Fintype.sum_unique]
    simp only [q] at h3
    simp only [h3, sgn, ite_true, Bool.false_eq_true, ite_false]
    ring
  rw [h2]
  linarith

theorem qubit_four_bits_le (P : Storage (quantum (Fin 2)) 4) : P.success ≤ 743 / 1000 := by
  rw [← ballIsQubit.symm.storage_success P]
  obtain ⟨v, hv, h1⟩ := ball_success_le_norms (by norm_num) (ballIsQubit.symm.storage P)
  obtain ⟨u, hu, h2⟩ := exists_unit_vectors (by norm_num) v hv
  have h3 := sum_norm_four_le u hu
  norm_num at h1
  linarith

theorem four_questions_beat_qubit :
    (∀ k, 4 ≤ k → IsGreatest {K | (ball k).HoldsBits K} 1 ∧
      ∃ P : Storage (ball k) 4, P.success = 3 / 4) ∧
    IsGreatest {K | (quantum (Fin 2)).HoldsBits K} 1 ∧
      ∀ P : Storage (quantum (Fin 2)) 4, P.success ≤ 743 / 1000 := by
  refine ⟨fun k hk => ⟨ball_isGreatest (by omega), ?_⟩, qubit_isGreatest, qubit_four_bits_le⟩
  obtain ⟨P, hP⟩ := exists_ball_success_eq (k := k) (n := 4) (by norm_num) hk
  refine ⟨P, ?_⟩
  rw [hP, show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

end PhysProof.ItFromBit
