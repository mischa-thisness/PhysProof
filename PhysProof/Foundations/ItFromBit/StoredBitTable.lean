import PhysProof.Foundations.ItFromBit.Qubit

/-! One bit, three theories — A bit, a qubit and a square all hold one bit, yet reading either of two stored bits later succeeds with at most 3/4, 1/2 + 1/(2√2) or 1, each reached. Which one nature uses is for experiments to say. -/

namespace PhysProof.ItFromBit

open Finset

theorem line_abs_le (r : E 1) (hr : ‖r‖ ≤ 1) : |r 0| ≤ 1 := (PiLp.norm_apply_le r 0).trans hr

theorem norm_line (r : E 1) : ‖r‖ = |r 0| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

noncomputable def ballIsBit : SameStates (ball 1) (classical (Fin 2)) where
  toFun r := ⟨![(1 + (r : E 1) 0) / 2, (1 - (r : E 1) 0) / 2], by
    have h := abs_le.1 (line_abs_le r (by simpa [ball] using r.2))
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp <;> linarith [h.1, h.2]
    · simp [Fin.sum_univ_two]; ring⟩
  invFun p := ⟨!₂[(p : Fin 2 → ℝ) 0 - (p : Fin 2 → ℝ) 1], by
    have h0 := p.2.1 0
    have h1 := p.2.1 1
    have h2 := p.2.2
    rw [Fin.sum_univ_two] at h2
    simp only [ball, mem_closedBall_zero_iff, norm_line]
    simp only [Matrix.cons_val_zero]
    rw [abs_le]
    constructor <;> linarith⟩
  left_inv r := by
    apply Subtype.ext
    ext i
    fin_cases i
    simp
    ring
  right_inv p := by
    have h2 := p.2.2
    rw [Fin.sum_univ_two] at h2
    apply Subtype.ext
    funext i
    fin_cases i <;> simp <;> linarith
  map_mix r s a b ha hb hab := by
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [StateSpace.mix] <;> linear_combination -hab / 2

theorem line_two_bits_le (P : Storage (ball 1) 2) : P.success ≤ 3 / 4 := by
  obtain ⟨v, hv, h1⟩ := ball_success_le_norms (by norm_num) P
  obtain ⟨u, hu, h2⟩ := exists_unit_vectors (by norm_num) v hv
  have h3 : ∑ x, ‖signed u x‖ = 4 := by
    have a0 := hu 0
    have a1 := hu 1
    rw [norm_line] at a0 a1
    simp only [sum_cons, Fintype.sum_unique, norm_line, signed, Fin.sum_univ_two, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Fin.cons_zero, Fin.cons_one, sgn]
    rcases (abs_eq zero_le_one).1 a0 with h | h <;>
      rcases (abs_eq zero_le_one).1 a1 with h' | h' <;>
      norm_num [h, h']
  norm_num at h1
  linarith

theorem bit_two_bits_le (P : Storage (classical (Fin 2)) 2) : P.success ≤ 3 / 4 := by
  rw [← ballIsBit.symm.storage_success P]
  exact line_two_bits_le _

theorem exists_bit_two_bits_eq : ∃ P : Storage (classical (Fin 2)) 2, P.success = 3 / 4 := by
  let P : Storage (ball 1) 2 :=
    { store := fun x => ⟨!₂[sgn (x 0)], by
        simp only [ball, mem_closedBall_zero_iff, norm_line]
        cases h : x 0 <;> simp [sgn]⟩
      ask := fun _ => axisQuestion 0 }
  refine ⟨ballIsBit.storage P, ?_⟩
  rw [ballIsBit.storage_success, P.success_eq (by norm_num)]
  have e : ∀ x, ∑ i, sgn (x i) * ((P.ask i).yes (P.store x) - 1 / 2) =
      1 / 2 + sgn (x 0) * sgn (x 1) / 2 := by
    intro x
    simp only [P, axisQuestion, Fin.sum_univ_two]
    simp
    linear_combination sgn_mul_self (x 0) / 2
  simp only [e, sum_add_distrib, ← sum_div, sum_sgn_mul_sgn]
  norm_num

theorem one_bit_does_not_fix_theory :
    ((classical (Fin 2)).HoldsBits 1 ∧ (classical (Fin 2)).ReflectsWithBits 1) ∧
    ((quantum (Fin 2)).HoldsBits 1 ∧ (quantum (Fin 2)).ReflectsWithBits 1) ∧
    ((cube 2).HoldsBits 1 ∧ (cube 2).ReflectsWithBits 1) ∧
    ((∃ P : Storage (classical (Fin 2)) 2, P.success = 3 / 4) ∧
      ∀ P : Storage (classical (Fin 2)) 2, P.success ≤ 3 / 4) ∧
    ((∃ P : Storage (quantum (Fin 2)) 2, P.success = 1 / 2 + 1 / (2 * √2)) ∧
      ∀ P : Storage (quantum (Fin 2)) 2, P.success ≤ 1 / 2 + 1 / (2 * √2)) ∧
    (∃ P : Storage (cube 2) 2, P.success = 1) ∧
    3 / 4 < 1 / 2 + 1 / (2 * √2) ∧ 1 / 2 + 1 / (2 * √2) < 1 := by
  have hs : 0 < √2 := by positivity
  have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h1 : √2 < 2 := by nlinarith
  have h2 : 1 < √2 := by nlinarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨cube_holdsBits two_pos, cube_reflectsWithBits 2⟩,
    ⟨exists_bit_two_bits_eq, bit_two_bits_le⟩, ⟨?_, fun P => ?_⟩,
    exists_cube_success_eq_one (by norm_num), ?_, ?_⟩
  · obtain ⟨store, hs⟩ := classical_identifies (ι := Fin 2)
    exact StateSpace.holdsBits_one _ (store 0) (store 1) (hs 0) (by simp [hs.yes_eq])
  · obtain ⟨c, hc⟩ := classical_reflects (ι := Fin 2)
    exact ⟨c, by simpa using hc⟩
  · obtain ⟨store, hs⟩ := quantum_identifies (n := Fin 2)
    exact StateSpace.holdsBits_one _ (store 0) (store 1) (hs 0) (by simp [hs.yes_eq])
  · obtain ⟨c, hc⟩ := quantum_reflects (n := Fin 2)
    exact ⟨c, by simpa using hc⟩
  · simpa using (qubit_reaches_iff (n := 2) (by norm_num)).2 (by norm_num)
  · simpa using qubit_success_le (n := 2) (by norm_num) P
  · have : 1 / 4 < 1 / (2 * √2) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
    linarith
  · have : 1 / (2 * √2) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith

end PhysProof.ItFromBit
