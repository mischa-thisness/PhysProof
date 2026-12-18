import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Util.AssertNoSorry

/-! Tsirelson Bound (operator core) — The operator-theoretic core of Tsirelson's bound — a genuine C*-algebra norm bound. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace PhysProof.Tsirelson

variable {E : Type*} [NormedRing E] [StarRing E] [CStarRing E]

theorem sqrt_eight_eq : Real.sqrt 8 = 2 * Real.sqrt 2 := by
  rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity) 2,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

theorem norm_le_two_sqrt_two_of_normSq_le_eight
    (C : E) (hC : IsSelfAdjoint C) (h : ‖C * C‖ ≤ 8) :
    ‖C‖ ≤ 2 * Real.sqrt 2 := by
  have hsq : ‖C‖ ^ 2 ≤ 8 := by
    rw [hC.norm_mul_self] at h; exact h
  have hnn : (0 : ℝ) ≤ ‖C‖ := norm_nonneg C
  calc ‖C‖ = Real.sqrt (‖C‖ ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt 8 := Real.sqrt_le_sqrt hsq
    _ = 2 * Real.sqrt 2 := sqrt_eight_eq

section ChshAlgebraic
variable {R : Type*} [Ring R]

theorem chsh_operator_sq (a₀ a₁ b₀ b₁ : R)
    (ha₀ : a₀ * a₀ = 1) (ha₁ : a₁ * a₁ = 1)
    (hb₀ : b₀ * b₀ = 1) (hb₁ : b₁ * b₁ = 1)
    (h₀₀ : Commute a₀ b₀) (h₀₁ : Commute a₀ b₁)
    (h₁₀ : Commute a₁ b₀) (h₁₁ : Commute a₁ b₁) :
    (a₀ * b₀ + a₀ * b₁ + a₁ * b₀ - a₁ * b₁) *
        (a₀ * b₀ + a₀ * b₁ + a₁ * b₀ - a₁ * b₁)
      = 4 - (a₀ * a₁ - a₁ * a₀) * (b₀ * b₁ - b₁ * b₀) := by
  have hb0P : Commute b₀ (a₀ + a₁) := h₀₀.symm.add_right h₁₀.symm
  have hb1P : Commute b₁ (a₀ + a₁) := h₀₁.symm.add_right h₁₁.symm
  have hb0Q : Commute b₀ (a₀ - a₁) := h₀₀.symm.sub_right h₁₀.symm
  have hb1Q : Commute b₁ (a₀ - a₁) := h₀₁.symm.sub_right h₁₁.symm
  have t1 : (a₀ + a₁) * b₀ * ((a₀ + a₁) * b₀)
      = (a₀ + a₁) * (a₀ + a₁) * (b₀ * b₀) := hb0P.mul_mul_mul_comm (a₀ + a₁) b₀
  have t2 : (a₀ + a₁) * b₀ * ((a₀ - a₁) * b₁)
      = (a₀ + a₁) * (a₀ - a₁) * (b₀ * b₁) := hb0Q.mul_mul_mul_comm (a₀ + a₁) b₁
  have t3 : (a₀ - a₁) * b₁ * ((a₀ + a₁) * b₀)
      = (a₀ - a₁) * (a₀ + a₁) * (b₁ * b₀) := hb1P.mul_mul_mul_comm (a₀ - a₁) b₀
  have t4 : (a₀ - a₁) * b₁ * ((a₀ - a₁) * b₁)
      = (a₀ - a₁) * (a₀ - a₁) * (b₁ * b₁) := hb1Q.mul_mul_mul_comm (a₀ - a₁) b₁
  have hP2 : (a₀ + a₁) * (a₀ + a₁) = (1 + 1) + (a₀ * a₁ + a₁ * a₀) := by
    have e : (a₀ + a₁) * (a₀ + a₁)
        = a₀ * a₀ + (a₀ * a₁ + a₁ * a₀) + a₁ * a₁ := by noncomm_ring
    rw [e, ha₀, ha₁]; abel
  have hQ2 : (a₀ - a₁) * (a₀ - a₁) = (1 + 1) - (a₀ * a₁ + a₁ * a₀) := by
    have e : (a₀ - a₁) * (a₀ - a₁)
        = a₀ * a₀ - (a₀ * a₁ + a₁ * a₀) + a₁ * a₁ := by noncomm_ring
    rw [e, ha₀, ha₁]; abel
  have hPQ : (a₀ + a₁) * (a₀ - a₁) = a₁ * a₀ - a₀ * a₁ := by
    have e : (a₀ + a₁) * (a₀ - a₁)
        = a₀ * a₀ + (a₁ * a₀ - a₀ * a₁) - a₁ * a₁ := by noncomm_ring
    rw [e, ha₀, ha₁]; abel
  have hQP : (a₀ - a₁) * (a₀ + a₁) = a₀ * a₁ - a₁ * a₀ := by
    have e : (a₀ - a₁) * (a₀ + a₁)
        = a₀ * a₀ + (a₀ * a₁ - a₁ * a₀) - a₁ * a₁ := by noncomm_ring
    rw [e, ha₀, ha₁]; abel
  have hCfact : a₀ * b₀ + a₀ * b₁ + a₁ * b₀ - a₁ * b₁
      = (a₀ + a₁) * b₀ + (a₀ - a₁) * b₁ := by noncomm_ring
  calc (a₀ * b₀ + a₀ * b₁ + a₁ * b₀ - a₁ * b₁) *
          (a₀ * b₀ + a₀ * b₁ + a₁ * b₀ - a₁ * b₁)
      = ((a₀ + a₁) * b₀ + (a₀ - a₁) * b₁) *
          ((a₀ + a₁) * b₀ + (a₀ - a₁) * b₁) := by rw [hCfact]
    _ = (a₀ + a₁) * b₀ * ((a₀ + a₁) * b₀) + (a₀ + a₁) * b₀ * ((a₀ - a₁) * b₁)
          + (a₀ - a₁) * b₁ * ((a₀ + a₁) * b₀)
          + (a₀ - a₁) * b₁ * ((a₀ - a₁) * b₁) := by noncomm_ring
    _ = (a₀ + a₁) * (a₀ + a₁) * (b₀ * b₀) + (a₀ + a₁) * (a₀ - a₁) * (b₀ * b₁)
          + (a₀ - a₁) * (a₀ + a₁) * (b₁ * b₀)
          + (a₀ - a₁) * (a₀ - a₁) * (b₁ * b₁) := by rw [t1, t2, t3, t4]
    _ = (a₀ + a₁) * (a₀ + a₁) + (a₀ + a₁) * (a₀ - a₁) * (b₀ * b₁)
          + (a₀ - a₁) * (a₀ + a₁) * (b₁ * b₀)
          + (a₀ - a₁) * (a₀ - a₁) := by simp only [hb₀, hb₁, mul_one]
    _ = ((1 + 1) + (a₀ * a₁ + a₁ * a₀)) + (a₁ * a₀ - a₀ * a₁) * (b₀ * b₁)
          + (a₀ * a₁ - a₁ * a₀) * (b₁ * b₀)
          + ((1 + 1) - (a₀ * a₁ + a₁ * a₀)) := by rw [hP2, hQ2, hPQ, hQP]
    _ = 4 - (a₀ * a₁ - a₁ * a₀) * (b₀ * b₁ - b₁ * b₀) := by
          rw [show (4 : R) = 1 + 1 + 1 + 1 by norm_num]; noncomm_ring

end ChshAlgebraic

theorem norm_commutator_le_two (x y : E) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖x * y - y * x‖ ≤ 2 := by
  have hxn : (0 : ℝ) ≤ ‖x‖ := norm_nonneg x
  have hyn : (0 : ℝ) ≤ ‖y‖ := norm_nonneg y
  calc ‖x * y - y * x‖ ≤ ‖x * y‖ + ‖y * x‖ := norm_sub_le _ _
    _ ≤ ‖x‖ * ‖y‖ + ‖y‖ * ‖x‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ 1 * 1 + 1 * 1 := by gcongr
    _ = 2 := by norm_num

theorem norm_selfAdjoint_involution_le_one [Nontrivial E]
    (a : E) (ha : IsSelfAdjoint a) (hinv : a * a = 1) : ‖a‖ ≤ 1 := by
  have hsq : ‖a‖ ^ 2 = 1 := by rw [← ha.norm_mul_self, hinv, CStarRing.norm_one]
  nlinarith [norm_nonneg a, hsq]

theorem chsh_tsirelson_ceiling [Nontrivial E] (a₀ a₁ b₀ b₁ : E)
    (sa₀ : IsSelfAdjoint a₀) (sa₁ : IsSelfAdjoint a₁)
    (sb₀ : IsSelfAdjoint b₀) (sb₁ : IsSelfAdjoint b₁)
    (ha₀ : a₀ * a₀ = 1) (ha₁ : a₁ * a₁ = 1)
    (hb₀ : b₀ * b₀ = 1) (hb₁ : b₁ * b₁ = 1)
    (h₀₀ : Commute a₀ b₀) (h₀₁ : Commute a₀ b₁)
    (h₁₀ : Commute a₁ b₀) (h₁₁ : Commute a₁ b₁) :
    ‖a₀ * b₀ + a₀ * b₁ + a₁ * b₀ - a₁ * b₁‖ ≤ 2 * Real.sqrt 2 := by
  have na₀ := norm_selfAdjoint_involution_le_one a₀ sa₀ ha₀
  have na₁ := norm_selfAdjoint_involution_le_one a₁ sa₁ ha₁
  have nb₀ := norm_selfAdjoint_involution_le_one b₀ sb₀ hb₀
  have nb₁ := norm_selfAdjoint_involution_le_one b₁ sb₁ hb₁
  have hCsa : IsSelfAdjoint (a₀ * b₀ + a₀ * b₁ + a₁ * b₀ - a₁ * b₁) := by
    have hstar : star (a₀ * b₀ + a₀ * b₁ + a₁ * b₀ - a₁ * b₁)
        = a₀ * b₀ + a₀ * b₁ + a₁ * b₀ - a₁ * b₁ := by
      simp only [star_sub, star_add, star_mul, sa₀.star_eq, sa₁.star_eq,
        sb₀.star_eq, sb₁.star_eq]
      rw [h₀₀.symm.eq, h₀₁.symm.eq, h₁₀.symm.eq, h₁₁.symm.eq]
    exact hstar
  have h4 : ‖(4 : E)‖ ≤ 4 := by
    have h := Nat.norm_cast_le (α := E) 4
    rw [CStarRing.norm_one, mul_one, Nat.cast_ofNat] at h
    exact h
  have hca : ‖a₀ * a₁ - a₁ * a₀‖ ≤ 2 := norm_commutator_le_two a₀ a₁ na₀ na₁
  have hcb : ‖b₀ * b₁ - b₁ * b₀‖ ≤ 2 := norm_commutator_le_two b₀ b₁ nb₀ nb₁
  have hsq : ‖(a₀ * b₀ + a₀ * b₁ + a₁ * b₀ - a₁ * b₁) *
      (a₀ * b₀ + a₀ * b₁ + a₁ * b₀ - a₁ * b₁)‖ ≤ 8 := by
    rw [chsh_operator_sq a₀ a₁ b₀ b₁ ha₀ ha₁ hb₀ hb₁ h₀₀ h₀₁ h₁₀ h₁₁]
    calc ‖(4 : E) - (a₀ * a₁ - a₁ * a₀) * (b₀ * b₁ - b₁ * b₀)‖
        ≤ ‖(4 : E)‖ + ‖(a₀ * a₁ - a₁ * a₀) * (b₀ * b₁ - b₁ * b₀)‖ := norm_sub_le _ _
      _ ≤ 4 + ‖a₀ * a₁ - a₁ * a₀‖ * ‖b₀ * b₁ - b₁ * b₀‖ :=
          add_le_add h4 (norm_mul_le _ _)
      _ ≤ 4 + 2 * 2 := by gcongr
      _ = 8 := by norm_num
  exact norm_le_two_sqrt_two_of_normSq_le_eight _ hCsa hsq

end PhysProof.Tsirelson

assert_no_sorry PhysProof.Tsirelson.chsh_operator_sq
assert_no_sorry PhysProof.Tsirelson.norm_commutator_le_two
assert_no_sorry PhysProof.Tsirelson.norm_selfAdjoint_involution_le_one
assert_no_sorry PhysProof.Tsirelson.chsh_tsirelson_ceiling
