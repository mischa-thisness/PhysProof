import PhysProof.Foundations.Metatheory.GapAudit.MetatheoryGapsRestated
import PhysProof.Foundations.InformationTheory.SourceCoding

/-! Non-dyadic coding — for p = (1/3, 2/3) every Kraft-admissible integer code has expected length strictly above the entropy, since log₂ 3 is irrational. -/

namespace PhysProof.GapAudit.Restated

open PhysProof.InformationTheory

noncomputable def nonDyadicDist : PhysProof.InformationTheory.FinDist (Fin 2) where
  prob := ![(1 / 3 : ℝ), 2 / 3]
  nonneg := Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩
  sum_one := by
    rw [Fin.sum_univ_two]
    norm_num

theorem nonDyadicDist_prob_zero : nonDyadicDist.prob 0 = 1 / 3 := by
  first
  | rfl
  | simp [nonDyadicDist]

theorem nonDyadicDist_prob_one : nonDyadicDist.prob 1 = 2 / 3 := by
  first
  | rfl
  | simp [nonDyadicDist]

theorem nonDyadicDist_Hb :
    PhysProof.InformationTheory.Hb nonDyadicDist = Real.logb 2 3 - 2 / 3 := by
  have e1 : Real.logb 2 (1 / 3) = - Real.logb 2 3 := by
    rw [Real.logb_div one_ne_zero (by norm_num), Real.logb_one]
    ring
  have e22 : Real.logb 2 2 = 1 := by
    unfold Real.logb
    exact div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have e2 : Real.logb 2 (2 / 3) = 1 - Real.logb 2 3 := by
    rw [Real.logb_div (by norm_num) (by norm_num), e22]
  rw [Hb_eq_sum, Fin.sum_univ_two, nonDyadicDist_prob_zero, nonDyadicDist_prob_one, e1, e2]
  ring

theorem nonDyadicDist_L (ℓ : Fin 2 → ℕ) :
    PhysProof.InformationTheory.L nonDyadicDist ℓ = 1 / 3 * (ℓ 0 : ℝ) + 2 / 3 * (ℓ 1 : ℝ) := by
  unfold PhysProof.InformationTheory.L
  rw [Fin.sum_univ_two, nonDyadicDist_prob_zero, nonDyadicDist_prob_one]

theorem two_pow_ne_twentyseven (n : ℕ) : (2 : ℕ) ^ n ≠ 27 := by
  intro h7
  cases n with
  | zero => norm_num at h7
  | succ k =>
    have hd : 2 ∣ 27 := ⟨2 ^ k, by rw [← h7]; ring⟩
    clear h7
    omega

theorem three_logb_two_three_ne_nat (n : ℕ) : 3 * Real.logb 2 3 ≠ (n : ℝ) := by
  intro hn
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hne : Real.log 2 ≠ 0 := hl2.ne'
  have hlog : Real.log 3 = Real.logb 2 3 * Real.log 2 := by
    unfold Real.logb
    field_simp
  have h4 : 3 * Real.log 3 = (n : ℝ) * Real.log 2 := by
    calc 3 * Real.log 3 = (3 * Real.logb 2 3) * Real.log 2 := by rw [hlog]; ring
      _ = (n : ℝ) * Real.log 2 := by rw [hn]
  have h5 : Real.log ((3 : ℝ) ^ 3) = Real.log ((2 : ℝ) ^ n) := by
    rw [Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have h6 : (3 : ℝ) ^ 3 = (2 : ℝ) ^ n :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) h5
  have h8 : (2 : ℝ) ^ n = 27 := by
    rw [← h6]
    norm_num
  have h7 : (2 : ℕ) ^ n = 27 := by
    exact_mod_cast h8
  exact two_pow_ne_twentyseven n h7

theorem optimal_compressor_unrealizable_restated_holds :
    optimal_compressor_unrealizable_restated := by
  refine ⟨nonDyadicDist, fun ℓ hadm => ?_⟩
  have hle := entropy_le_expected_length nonDyadicDist ℓ hadm
  refine lt_of_le_of_ne hle ?_
  intro heq
  rw [nonDyadicDist_Hb, nonDyadicDist_L] at heq
  refine three_logb_two_three_ne_nat (ℓ 0 + 2 * ℓ 1 + 2) ?_
  push_cast
  linarith

end PhysProof.GapAudit.Restated
