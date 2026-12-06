import PhysProof.Geometry.FiberBundle.SecondOrderExpansion
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! The prodErr tower, one order deeper — road-002 U6b-ii — the product-step error budget carried one order deeper. -/

namespace PhysProof
namespace UnitaryBundleLift
namespace SecondOrder

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

def prodErr2 (rA mA qA rB mB qB : ℝ) : ℝ :=
  rB + rA + mA * qB + qA * mB
    + mA * rB + qA * rB + rA * mB + rA * qB + qA * qB + rA * rB

theorem norm_mul_sub_second_order_le {x y X Y Q R : 𝔸}
    {rx ry mx my qx qy : ℝ}
    (hx : ‖x - (1 + X + Q)‖ ≤ rx) (hy : ‖y - (1 + Y + R)‖ ≤ ry)
    (hX : ‖X‖ ≤ mx) (hY : ‖Y‖ ≤ my) (hQ : ‖Q‖ ≤ qx) (hR : ‖R‖ ≤ qy) :
    ‖x * y - (1 + (X + Y) + (Q + R + X * Y))‖
      ≤ prodErr2 rx mx qx ry my qy := by
  set u : 𝔸 := x - (1 + X + Q) with hu
  set v : 𝔸 := y - (1 + Y + R) with hv
  have hxe : x = 1 + X + Q + u := by rw [hu]; abel
  have hye : y = 1 + Y + R + v := by rw [hv]; abel
  have hexp : x * y - (1 + (X + Y) + (Q + R + X * Y))
      = v + u + X * R + Q * Y + X * v + Q * v + u * Y + u * R
        + Q * R + u * v := by
    rw [hxe, hye]; noncomm_ring
  have hmul : ∀ (p q' : 𝔸) (mp mq : ℝ), ‖p‖ ≤ mp → ‖q'‖ ≤ mq → 0 ≤ mq →
      ‖p * q'‖ ≤ mp * mq := by
    intro p q' mp mq hp hq hmq
    exact (norm_mul_le p q').trans
      (mul_le_mul hp hq (norm_nonneg q') ((norm_nonneg p).trans hp))
  have hrxnn : 0 ≤ rx := (norm_nonneg u).trans hx
  have hrynn : 0 ≤ ry := (norm_nonneg v).trans hy
  have hmynn : 0 ≤ my := (norm_nonneg Y).trans hY
  have hqynn : 0 ≤ qy := (norm_nonneg R).trans hR
  rw [hexp, prodErr2]
  calc ‖v + u + X * R + Q * Y + X * v + Q * v + u * Y + u * R + Q * R + u * v‖
      ≤ ‖v‖ + ‖u‖ + ‖X * R‖ + ‖Q * Y‖ + ‖X * v‖ + ‖Q * v‖ + ‖u * Y‖
          + ‖u * R‖ + ‖Q * R‖ + ‖u * v‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        exact norm_add_le _ _
    _ ≤ ry + rx + mx * qy + qx * my + mx * ry + qx * ry + rx * my
          + rx * qy + qx * qy + rx * ry := by
        gcongr <;>
          first
            | exact hx
            | exact hy
            | exact hmul X R mx qy hX hR hqynn
            | exact hmul Q Y qx my hQ hY hmynn
            | exact hmul X v mx ry hX hy hrynn
            | exact hmul Q v qx ry hQ hy hrynn
            | exact hmul u Y rx my hx hY hmynn
            | exact hmul u R rx qy hx hR hqynn
            | exact hmul Q R qx qy hQ hR hqynn
            | exact hmul u v rx ry hx hy hrynn

theorem norm_mul4_sub_second_order_le
    {x₀ x₁ x₂ x₃ X₀ X₁ X₂ X₃ Q₀ Q₁ Q₂ Q₃ : 𝔸}
    {r₀ r₁ r₂ r₃ m₀ m₁ m₂ m₃ q₀ q₁ q₂ q₃ : ℝ}
    (h₀ : ‖x₀ - (1 + X₀ + Q₀)‖ ≤ r₀) (h₁ : ‖x₁ - (1 + X₁ + Q₁)‖ ≤ r₁)
    (h₂ : ‖x₂ - (1 + X₂ + Q₂)‖ ≤ r₂) (h₃ : ‖x₃ - (1 + X₃ + Q₃)‖ ≤ r₃)
    (hX₀ : ‖X₀‖ ≤ m₀) (hX₁ : ‖X₁‖ ≤ m₁)
    (hX₂ : ‖X₂‖ ≤ m₂) (hX₃ : ‖X₃‖ ≤ m₃)
    (hQ₀ : ‖Q₀‖ ≤ q₀) (hQ₁ : ‖Q₁‖ ≤ q₁)
    (hQ₂ : ‖Q₂‖ ≤ q₂) (hQ₃ : ‖Q₃‖ ≤ q₃) :
    ‖x₀ * x₁ * x₂ * x₃
        - (1 + (X₀ + X₁ + X₂ + X₃)
            + ((Q₀ + Q₁ + Q₂ + Q₃)
              + (X₀ * X₁ + X₀ * X₂ + X₀ * X₃ + X₁ * X₂ + X₁ * X₃
                  + X₂ * X₃)))‖
      ≤ prodErr2
          (prodErr2 (prodErr2 r₀ m₀ q₀ r₁ m₁ q₁)
            (m₀ + m₁) (q₀ + q₁ + m₀ * m₁) r₂ m₂ q₂)
          (m₀ + m₁ + m₂)
          (q₀ + q₁ + m₀ * m₁ + q₂ + (m₀ + m₁) * m₂)
          r₃ m₃ q₃ := by
  have h01 := norm_mul_sub_second_order_le h₀ h₁ hX₀ hX₁ hQ₀ hQ₁
  have hS1 : ‖X₀ + X₁‖ ≤ m₀ + m₁ := (norm_add_le _ _).trans (add_le_add hX₀ hX₁)
  have hT1 : ‖Q₀ + Q₁ + X₀ * X₁‖ ≤ q₀ + q₁ + m₀ * m₁ := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add hQ₀ hQ₁)) ?_)
    exact (norm_mul_le _ _).trans
      (mul_le_mul hX₀ hX₁ (norm_nonneg _) ((norm_nonneg _).trans hX₀))
  have h012 := norm_mul_sub_second_order_le h01 h₂ hS1 hX₂ hT1 hQ₂
  have hS2 : ‖X₀ + X₁ + X₂‖ ≤ m₀ + m₁ + m₂ :=
    (norm_add_le _ _).trans (add_le_add hS1 hX₂)
  have hT2 : ‖Q₀ + Q₁ + X₀ * X₁ + Q₂ + (X₀ + X₁) * X₂‖
      ≤ q₀ + q₁ + m₀ * m₁ + q₂ + (m₀ + m₁) * m₂ := by
    refine (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add hT1 hQ₂)) ?_)
    exact (norm_mul_le _ _).trans
      (mul_le_mul hS1 hX₂ (norm_nonneg _) ((norm_nonneg _).trans hS1))
  have h0123 := norm_mul_sub_second_order_le h012 h₃ hS2 hX₃ hT2 hQ₃
  have hmodel :
      (1 : 𝔸) + (X₀ + X₁ + X₂ + X₃)
          + ((Q₀ + Q₁ + Q₂ + Q₃)
            + (X₀ * X₁ + X₀ * X₂ + X₀ * X₃ + X₁ * X₂ + X₁ * X₃ + X₂ * X₃))
        = 1 + (X₀ + X₁ + X₂ + X₃)
          + (Q₀ + Q₁ + X₀ * X₁ + Q₂ + (X₀ + X₁) * X₂ + Q₃
              + (X₀ + X₁ + X₂) * X₃) := by
    noncomm_ring
  rw [hmodel]
  exact h0123

theorem model_agrees_with_expansion (X₀ X₁ X₂ X₃ : 𝔸) :
    (1 + X₀) * (1 + X₁) * (1 + X₂) * (1 + X₃)
      = (1 + (X₀ + X₁ + X₂ + X₃)
          + (((0 : 𝔸) + 0 + 0 + 0)
            + (X₀ * X₁ + X₀ * X₂ + X₀ * X₃ + X₁ * X₂ + X₁ * X₃
                + X₂ * X₃)))
        + secondOrderRemainder X₀ X₁ X₂ X₃ := by
  rw [mul4_one_add_expand]
  abel

theorem prodErr2_cubic_floor (ε : ℝ) :
    prodErr2 (ε ^ 3) ε (ε ^ 2) (ε ^ 3) ε (ε ^ 2)
      = 2 * ε ^ 3 + 2 * ε ^ 3 + 2 * ε ^ 4 + 2 * ε ^ 5 + ε ^ 4 + ε ^ 6 := by
  rw [prodErr2]; ring

theorem prodErr_quadratic_floor (ε : ℝ) :
    prodErr (ε ^ 3) ε (ε ^ 3) ε = 2 * ε ^ 3 + ε ^ 2 + 2 * ε ^ 4 + ε ^ 6 := by
  rw [prodErr]; ring

example (X Y : 𝔸) :
    ‖(1 + X + 0) * (1 + Y + 0) - (1 + (X + Y) + (0 + 0 + X * Y))‖
      ≤ prodErr2 0 ‖X‖ 0 0 ‖Y‖ 0 :=
  norm_mul_sub_second_order_le (by simp) (by simp) le_rfl le_rfl
    (by simp) (by simp)

end SecondOrder
end UnitaryBundleLift
end PhysProof

namespace PhysProof.UnitaryBundleLift.SecondOrder
assert_no_sorry norm_mul_sub_second_order_le
assert_no_sorry norm_mul4_sub_second_order_le
assert_no_sorry model_agrees_with_expansion
assert_no_sorry prodErr2_cubic_floor
assert_no_sorry prodErr_quadratic_floor
end PhysProof.UnitaryBundleLift.SecondOrder

namespace PhysProof.UnitaryBundleLift.SecondOrder
assert_pure_kernel norm_mul_sub_second_order_le
assert_pure_kernel norm_mul4_sub_second_order_le
assert_pure_kernel model_agrees_with_expansion
assert_pure_kernel prodErr2_cubic_floor
assert_pure_kernel prodErr_quadratic_floor
end PhysProof.UnitaryBundleLift.SecondOrder
