import PhysProof.Geometry.FiberBundle.UnitaryBundleLiftStatementAudit
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! The exact non-commutative second-order product expansion — road-002 U3 — the exact algebraic expansion of (1+X₀)(1+X₁)(1+X₂)(1+X₃) with the commutator sum EXPLICIT. -/

namespace PhysProof
namespace UnitaryBundleLift
namespace SecondOrder

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

def secondOrderRemainder (X₀ X₁ X₂ X₃ : 𝔸) : 𝔸 :=
  X₀ * X₁ * X₂ + X₀ * X₁ * X₃ + X₀ * X₂ * X₃ + X₁ * X₂ * X₃
    + X₀ * X₁ * X₂ * X₃

theorem mul4_one_add_expand (X₀ X₁ X₂ X₃ : 𝔸) :
    (1 + X₀) * (1 + X₁) * (1 + X₂) * (1 + X₃)
      = 1 + (X₀ + X₁ + X₂ + X₃)
        + (X₀ * X₁ + X₀ * X₂ + X₀ * X₃ + X₁ * X₂ + X₁ * X₃ + X₂ * X₃)
        + secondOrderRemainder X₀ X₁ X₂ X₃ := by
  unfold secondOrderRemainder
  noncomm_ring

theorem two_nsmul_orderedPairs_eq (X₀ X₁ X₂ X₃ : 𝔸) :
    2 • (X₀ * X₁ + X₀ * X₂ + X₀ * X₃ + X₁ * X₂ + X₁ * X₃ + X₂ * X₃)
      = (X₀ + X₁ + X₂ + X₃) * (X₀ + X₁ + X₂ + X₃)
        - (X₀ * X₀ + X₁ * X₁ + X₂ * X₂ + X₃ * X₃)
        + (⁅X₀, X₁⁆ + ⁅X₀, X₂⁆ + ⁅X₀, X₃⁆ + ⁅X₁, X₂⁆ + ⁅X₁, X₃⁆
            + ⁅X₂, X₃⁆) := by
  simp only [Ring.lie_def, two_smul]
  noncomm_ring

theorem orderedPairs_eq_half (X₀ X₁ X₂ X₃ : 𝔸) :
    X₀ * X₁ + X₀ * X₂ + X₀ * X₃ + X₁ * X₂ + X₁ * X₃ + X₂ * X₃
      = (2⁻¹ : ℝ) • ((X₀ + X₁ + X₂ + X₃) * (X₀ + X₁ + X₂ + X₃)
          - (X₀ * X₀ + X₁ * X₁ + X₂ * X₂ + X₃ * X₃)
          + (⁅X₀, X₁⁆ + ⁅X₀, X₂⁆ + ⁅X₀, X₃⁆ + ⁅X₁, X₂⁆ + ⁅X₁, X₃⁆
              + ⁅X₂, X₃⁆)) := by
  rw [← two_nsmul_orderedPairs_eq, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num

theorem mul4_second_order_exact (X₀ X₁ X₂ X₃ : 𝔸) :
    (1 + X₀) * (1 + X₁) * (1 + X₂) * (1 + X₃)
      = 1 + (X₀ + X₁ + X₂ + X₃)
        + (2⁻¹ : ℝ) • ((X₀ + X₁ + X₂ + X₃) * (X₀ + X₁ + X₂ + X₃)
            - (X₀ * X₀ + X₁ * X₁ + X₂ * X₂ + X₃ * X₃)
            + (⁅X₀, X₁⁆ + ⁅X₀, X₂⁆ + ⁅X₀, X₃⁆ + ⁅X₁, X₂⁆ + ⁅X₁, X₃⁆
                + ⁅X₂, X₃⁆))
        + secondOrderRemainder X₀ X₁ X₂ X₃ := by
  rw [← orderedPairs_eq_half]
  exact mul4_one_add_expand X₀ X₁ X₂ X₃

theorem norm_secondOrderRemainder_le {X₀ X₁ X₂ X₃ : 𝔸} {M : ℝ}
    (h₀ : ‖X₀‖ ≤ M) (h₁ : ‖X₁‖ ≤ M) (h₂ : ‖X₂‖ ≤ M) (h₃ : ‖X₃‖ ≤ M) :
    ‖secondOrderRemainder X₀ X₁ X₂ X₃‖ ≤ 4 * M ^ 3 + M ^ 4 := by
  have hM : 0 ≤ M := (norm_nonneg X₀).trans h₀
  have hmul : ∀ (a b : 𝔸) (mb : ℝ), ‖a‖ ≤ mb → ‖b‖ ≤ M →
      ‖a * b‖ ≤ mb * M := fun a b mb ha hb =>
    (norm_mul_le a b).trans
      (mul_le_mul ha hb (norm_nonneg b) ((norm_nonneg a).trans ha))
  have t3 : ∀ (a b c : 𝔸), ‖a‖ ≤ M → ‖b‖ ≤ M → ‖c‖ ≤ M →
      ‖a * b * c‖ ≤ M ^ 3 := by
    intro a b c ha hb hc
    have hab : ‖a * b‖ ≤ M * M := hmul a b M ha hb
    have := hmul (a * b) c (M * M) hab hc
    calc ‖a * b * c‖ ≤ M * M * M := this
      _ = M ^ 3 := by ring
  have t012 := t3 X₀ X₁ X₂ h₀ h₁ h₂
  have t013 := t3 X₀ X₁ X₃ h₀ h₁ h₃
  have t023 := t3 X₀ X₂ X₃ h₀ h₂ h₃
  have t123 := t3 X₁ X₂ X₃ h₁ h₂ h₃
  have t0123 : ‖X₀ * X₁ * X₂ * X₃‖ ≤ M ^ 4 := by
    have := hmul (X₀ * X₁ * X₂) X₃ (M ^ 3) t012 h₃
    calc ‖X₀ * X₁ * X₂ * X₃‖ ≤ M ^ 3 * M := this
      _ = M ^ 4 := by ring
  unfold secondOrderRemainder
  calc ‖X₀ * X₁ * X₂ + X₀ * X₁ * X₃ + X₀ * X₂ * X₃ + X₁ * X₂ * X₃
        + X₀ * X₁ * X₂ * X₃‖
      ≤ ‖X₀ * X₁ * X₂ + X₀ * X₁ * X₃ + X₀ * X₂ * X₃ + X₁ * X₂ * X₃‖
        + ‖X₀ * X₁ * X₂ * X₃‖ := norm_add_le _ _
    _ ≤ (‖X₀ * X₁ * X₂ + X₀ * X₁ * X₃ + X₀ * X₂ * X₃‖ + ‖X₁ * X₂ * X₃‖)
        + ‖X₀ * X₁ * X₂ * X₃‖ := by
          gcongr
          exact norm_add_le _ _
    _ ≤ ((‖X₀ * X₁ * X₂ + X₀ * X₁ * X₃‖ + ‖X₀ * X₂ * X₃‖) + ‖X₁ * X₂ * X₃‖)
        + ‖X₀ * X₁ * X₂ * X₃‖ := by
          gcongr
          exact norm_add_le _ _
    _ ≤ (((‖X₀ * X₁ * X₂‖ + ‖X₀ * X₁ * X₃‖) + ‖X₀ * X₂ * X₃‖)
          + ‖X₁ * X₂ * X₃‖) + ‖X₀ * X₁ * X₂ * X₃‖ := by
          gcongr
          exact norm_add_le _ _
    _ ≤ (((M ^ 3 + M ^ 3) + M ^ 3) + M ^ 3) + M ^ 4 := by
          gcongr
    _ = 4 * M ^ 3 + M ^ 4 := by ring

theorem bracket_quatI_quatJ_ne_zero : ⁅quatI, quatJ⁆ ≠ 0 := by
  have h : ⁅quatI, quatJ⁆ = StatementAudit.constF quatI quatJ := by
    rw [Ring.lie_def, StatementAudit.constF]
  rw [h]
  exact quat_curvature_ne_zero

theorem expansion_bracket_witness :
    ⁅quatI, quatJ⁆ + ⁅quatI, (0 : Quaternion ℝ)⁆ + ⁅quatI, (0 : Quaternion ℝ)⁆
      + ⁅quatJ, (0 : Quaternion ℝ)⁆ + ⁅quatJ, (0 : Quaternion ℝ)⁆
      + ⁅(0 : Quaternion ℝ), (0 : Quaternion ℝ)⁆ ≠ 0 := by
  simp only [Ring.lie_def, mul_zero, zero_mul, sub_zero, sub_self, add_zero]
  intro h
  exact bracket_quatI_quatJ_ne_zero (by rw [Ring.lie_def]; simpa using h)

end SecondOrder
end UnitaryBundleLift
end PhysProof

namespace PhysProof.UnitaryBundleLift.SecondOrder
assert_no_sorry mul4_one_add_expand
assert_no_sorry two_nsmul_orderedPairs_eq
assert_no_sorry mul4_second_order_exact
assert_no_sorry norm_secondOrderRemainder_le
assert_no_sorry bracket_quatI_quatJ_ne_zero
end PhysProof.UnitaryBundleLift.SecondOrder

namespace PhysProof.UnitaryBundleLift.SecondOrder
assert_pure_kernel mul4_one_add_expand
assert_pure_kernel two_nsmul_orderedPairs_eq
assert_pure_kernel mul4_second_order_exact
assert_pure_kernel norm_secondOrderRemainder_le
assert_pure_kernel bracket_quatI_quatJ_ne_zero
end PhysProof.UnitaryBundleLift.SecondOrder
