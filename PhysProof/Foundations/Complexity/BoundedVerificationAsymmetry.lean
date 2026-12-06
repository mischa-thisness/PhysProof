import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.Interpretability.VerificationAsymmetry

/-! Bounded Verification Asymmetry (the polynomial haystack) — The polynomial haystack:'s verification asymmetry (`PhysProof.Foundations.Interpretability.VerificationAsymmetry`). -/

set_option linter.style.longLine false

namespace PhysProof.Complexity

open Filter Topology

theorem certificate_space_card (k : ℕ) : Fintype.card (List.Vector Bool k) = 2 ^ k := by
  simp [card_vector]

theorem np_witness_iff_vector (V : List Bool → Bool) (k : ℕ) (x : List Bool) :
    (∃ u : List Bool, u.length = k ∧ V (x ++ u) = true) ↔
      ∃ u : List.Vector Bool k, V (x ++ u.1) = true := by
  constructor
  · rintro ⟨u, hu, hV⟩
    exact ⟨⟨u, hu⟩, hV⟩
  · rintro ⟨⟨u, hu⟩, hV⟩
    exact ⟨u, hu, hV⟩

instance decidableBoundedWitness (V : List Bool → Bool) (k : ℕ) (x : List Bool) :
    Decidable (∃ u : List.Vector Bool k, V (x ++ u.1) = true) :=
  Fintype.decidableExistsFintype

theorem bounded_search_is_finite (V : List Bool → Bool) (k : ℕ) (x : List Bool) :
    ((∃ u : List Bool, u.length = k ∧ V (x ++ u) = true) ↔
      ∃ u : List.Vector Bool k, V (x ++ u.1) = true) ∧
    Fintype.card (List.Vector Bool k) = 2 ^ k :=
  ⟨np_witness_iff_vector V k x, certificate_space_card k⟩

theorem Polynomial.eval_le_mul_pow (p : Polynomial ℕ) :
    ∃ C d : ℕ, ∀ n, p.eval n ≤ C * (n + 1) ^ d := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨C₁, d₁, h₁⟩ := hp
    obtain ⟨C₂, d₂, h₂⟩ := hq
    refine ⟨C₁ + C₂, max d₁ d₂, fun n => ?_⟩
    rw [Polynomial.eval_add, add_mul]
    have e1 : (n + 1) ^ d₁ ≤ (n + 1) ^ max d₁ d₂ :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)
    have e2 : (n + 1) ^ d₂ ≤ (n + 1) ^ max d₁ d₂ :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _)
    calc p.eval n + q.eval n ≤ C₁ * (n + 1) ^ d₁ + C₂ * (n + 1) ^ d₂ :=
          Nat.add_le_add (h₁ n) (h₂ n)
      _ ≤ C₁ * (n + 1) ^ max d₁ d₂ + C₂ * (n + 1) ^ max d₁ d₂ :=
          Nat.add_le_add (Nat.mul_le_mul_left _ e1) (Nat.mul_le_mul_left _ e2)
  | monomial d c =>
    refine ⟨c, d, fun n => ?_⟩
    rw [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) d)

theorem Polynomial.exists_lt_two_pow (p : Polynomial ℕ) (M : ℕ) :
    ∃ n, M < n ∧ p.eval n < 2 ^ n := by
  obtain ⟨C, d, hCd⟩ := Polynomial.eval_le_mul_pow p
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt d (one_lt_two : (1 : ℝ) < 2)
  have hε : (0 : ℝ) < 1 / ((C : ℝ) * 2 ^ d + 1) := by positivity
  have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ d / 2 ^ n < 1 / ((C : ℝ) * 2 ^ d + 1) :=
    hlim.eventually (gt_mem_nhds hε)
  obtain ⟨n, ⟨hn1, hn2⟩, hn3⟩ :=
    ((hev.and (Filter.eventually_gt_atTop M)).and (Filter.eventually_ge_atTop 1)).exists
  refine ⟨n, hn2, lt_of_le_of_lt (hCd n) ?_⟩
  have h2 : (n + 1) ^ d ≤ 2 ^ d * n ^ d := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by omega) d
  have h3 : (C * 2 ^ d + 1) * n ^ d < 2 ^ n := by
    have hpos : (0 : ℝ) < 2 ^ n := by positivity
    rw [div_lt_div_iff₀ hpos (by positivity), one_mul] at hn1
    have : (((C * 2 ^ d + 1) * n ^ d : ℕ) : ℝ) < ((2 ^ n : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  calc C * (n + 1) ^ d ≤ C * (2 ^ d * n ^ d) := Nat.mul_le_mul_left _ h2
    _ = C * 2 ^ d * n ^ d := by ring
    _ ≤ (C * 2 ^ d + 1) * n ^ d := Nat.mul_le_mul_right _ (Nat.le_succ _)
    _ < 2 ^ n := h3

theorem agree_below_not_determine_growth (N : ℕ) :
    ∃ f g : ℕ → ℕ, (∀ n ≤ N, f n = g n) ∧
      (∃ p : Polynomial ℕ, ∀ n, f n ≤ p.eval n) ∧
      ∀ p : Polynomial ℕ, ∃ n, p.eval n < g n := by
  refine ⟨fun n => n ^ 2, fun n => if n ≤ N then n ^ 2 else 2 ^ n, ?_, ⟨Polynomial.X ^ 2, ?_⟩, ?_⟩
  · intro n hn
    simp [hn]
  · intro n
    simp
  · intro p
    obtain ⟨n, hn, hlt⟩ := Polynomial.exists_lt_two_pow p N
    refine ⟨n, ?_⟩
    simp only [not_le.mpr hn, if_false]
    exact hlt

theorem unbounded_verification_asymmetry :
    Computable (fun p : (ℕ × Nat.Partrec.Code) × ℕ => Nat.Partrec.Code.evaln p.1.1 p.1.2 p.2) ∧
    ∀ n, ¬ ComputablePred (fun c : Nat.Partrec.Code => (Nat.Partrec.Code.eval c n).Dom) :=
  PhysProof.Interpretability.verification_asymmetry

example : Fintype.card (List.Vector Bool 3) = 8 := certificate_space_card 3

example : (2 : ℕ) ^ 10 = 1024 := by norm_num

example : ∃ u : List.Vector Bool 2,
    (fun l : List Bool => l == [true, false, true]) ([true] ++ u.1) = true :=
  @of_decide_eq_true _
    (decidableBoundedWitness (fun l : List Bool => l == [true, false, true]) 2 [true])
    (by decide)

example : ∃ u : List.Vector Bool 2,
    (fun l : List Bool => l == [true, false, true]) ([true] ++ u.1) = true :=
  ⟨⟨[false, true], rfl⟩, rfl⟩

example : ¬ ∃ u : List.Vector Bool 2,
    (fun l : List Bool => l == [true, false, true]) ([false] ++ u.1) = true :=
  @of_decide_eq_false _
    (decidableBoundedWitness (fun l : List Bool => l == [true, false, true]) 2 [false])
    (by decide)

example : ¬ ((3 : ℕ) ^ 2 < 2 ^ 3) := by decide

example : (5 : ℕ) ^ 2 < 2 ^ 5 := by norm_num

example : (Polynomial.X ^ 2 : Polynomial ℕ).eval 5 < 2 ^ 5 := by simp

example : ∃ n, 10 < n ∧ (Polynomial.X ^ 2 : Polynomial ℕ).eval n < 2 ^ n :=
  Polynomial.exists_lt_two_pow _ 10

example : (fun n : ℕ => if n ≤ 3 then n ^ 2 else 2 ^ n) 3 = 9 := by decide

example : (fun n : ℕ => if n ≤ 3 then n ^ 2 else 2 ^ n) 5 = 32 := by decide

example : (Nat.Partrec.Code.eval Nat.Partrec.Code.zero 0).Dom :=
  (PhysProof.Interpretability.certificate_iff_halts _ _).mpr
    ⟨1, 0, by simp [Nat.Partrec.Code.evaln]⟩

end PhysProof.Complexity

namespace PhysProof.Complexity
assert_no_sorry certificate_space_card
assert_no_sorry np_witness_iff_vector
assert_no_sorry decidableBoundedWitness
assert_no_sorry bounded_search_is_finite
assert_no_sorry Polynomial.eval_le_mul_pow
assert_no_sorry Polynomial.exists_lt_two_pow
assert_no_sorry agree_below_not_determine_growth
assert_no_sorry unbounded_verification_asymmetry
assert_pure_kernel certificate_space_card
assert_pure_kernel np_witness_iff_vector
assert_pure_kernel decidableBoundedWitness
assert_pure_kernel bounded_search_is_finite
assert_pure_kernel Polynomial.eval_le_mul_pow
assert_pure_kernel Polynomial.exists_lt_two_pow
assert_pure_kernel agree_below_not_determine_growth
assert_pure_kernel unbounded_verification_asymmetry
end PhysProof.Complexity
