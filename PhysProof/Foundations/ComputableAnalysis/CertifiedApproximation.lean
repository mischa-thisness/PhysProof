import PhysProof.Foundations.ComputableAnalysis.ComputableReal
import Mathlib.Util.AssertNoSorry

/-! Certified Approximation — Rational value + error radius + proof certificate — the currency of computable physics predictions. -/

namespace PhysProof

structure CertifiedApprox (true_value : ℝ) where
  value : ℚ
  radius : ℚ
  radius_nonneg : 0 ≤ radius
  bound : |true_value - (value : ℝ)| ≤ (radius : ℝ)

def CertifiedApprox.add {a b : ℝ}
    (x : CertifiedApprox a) (y : CertifiedApprox b) :
    CertifiedApprox (a + b) where
  value := x.value + y.value
  radius := x.radius + y.radius
  radius_nonneg := add_nonneg x.radius_nonneg y.radius_nonneg
  bound := by
    push_cast
    calc |a + b - (↑x.value + ↑y.value)|
        = |(a - ↑x.value) + (b - ↑y.value)| := by ring_nf
      _ ≤ |a - ↑x.value| + |b - ↑y.value| := abs_add_le _ _
      _ ≤ ↑x.radius + ↑y.radius := add_le_add x.bound y.bound

def CertifiedApprox.neg {a : ℝ}
    (x : CertifiedApprox a) : CertifiedApprox (-a) where
  value := -x.value
  radius := x.radius
  radius_nonneg := x.radius_nonneg
  bound := by
    show |-a - ↑(-x.value)| ≤ ↑x.radius
    have : -a - ↑(-x.value) = -(a - ↑x.value) := by push_cast; ring
    rw [this, abs_neg]
    exact x.bound

def CertifiedApprox.sub {a b : ℝ}
    (x : CertifiedApprox a) (y : CertifiedApprox b) :
    CertifiedApprox (a - b) :=
  have h : a - b = a + (-b) := sub_eq_add_neg a b
  h ▸ x.add y.neg

def CertifiedApprox.mulRat {a : ℝ}
    (x : CertifiedApprox a) (q : ℚ) :
    CertifiedApprox (a * (q : ℝ)) where
  value := x.value * q
  radius := |q| * x.radius
  radius_nonneg := mul_nonneg (abs_nonneg q) x.radius_nonneg
  bound := by
    push_cast
    have : a * (↑q : ℝ) - ↑x.value * (↑q : ℝ) = (a - ↑x.value) * (↑q : ℝ) := by ring
    rw [this, abs_mul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left x.bound (abs_nonneg (↑q : ℝ))

def CertifiedApprox.mul {a b : ℝ}
    (x : CertifiedApprox a) (y : CertifiedApprox b)
    (bound_a : ℚ) (bound_b : ℚ)
    (_ha : |a| ≤ bound_a) (_hb : |b| ≤ bound_b) :
    CertifiedApprox (a * b) where
  value := x.value * y.value
  radius := bound_a * y.radius + bound_b * x.radius + x.radius * y.radius
  radius_nonneg := by
    have ha0 : (0 : ℚ) ≤ bound_a := by
      have : (0 : ℝ) ≤ (↑bound_a : ℝ) := le_trans (abs_nonneg a) _ha
      exact_mod_cast this
    have hb0 : (0 : ℚ) ≤ bound_b := by
      have : (0 : ℝ) ≤ (↑bound_b : ℝ) := le_trans (abs_nonneg b) _hb
      exact_mod_cast this
    apply add_nonneg (add_nonneg _ _)
        (mul_nonneg x.radius_nonneg y.radius_nonneg)
    · exact mul_nonneg ha0 y.radius_nonneg
    · exact mul_nonneg hb0 x.radius_nonneg
  bound := by
    push_cast
    have hxb := x.bound
    have hyb := y.bound
    have hyval : |(↑y.value : ℝ)| ≤ ↑bound_b + ↑y.radius := by
      have h1 : |(↑y.value : ℝ)| ≤ |b| + |b - (↑y.value : ℝ)| := by
        calc |(↑y.value : ℝ)|
            = |(↑y.value - b) + b| := by ring_nf
          _ ≤ |↑y.value - b| + |b| := abs_add_le _ _
          _ = |b - ↑y.value| + |b| := by rw [abs_sub_comm]
          _ = |b| + |b - ↑y.value| := by ring
      linarith
    have decomp : a * b - ↑x.value * ↑y.value =
        a * (b - ↑y.value) + ↑y.value * (a - ↑x.value) := by ring
    calc |a * b - ↑x.value * ↑y.value|
        = |a * (b - ↑y.value) + ↑y.value * (a - ↑x.value)| := by rw [decomp]
      _ ≤ |a * (b - ↑y.value)| + |↑y.value * (a - ↑x.value)| := abs_add_le _ _
      _ = |a| * |b - ↑y.value| + |(↑y.value : ℝ)| * |a - ↑x.value| := by
          rw [abs_mul, abs_mul]
      _ ≤ ↑bound_a * ↑y.radius +
            (↑bound_b + ↑y.radius) * ↑x.radius := by
          have hr1 : (0 : ℝ) ≤ ↑x.radius := by
            exact_mod_cast x.radius_nonneg
          have hr2 : (0 : ℝ) ≤ ↑y.radius := by
            exact_mod_cast y.radius_nonneg
          have hba : (0 : ℝ) ≤ ↑bound_a :=
            le_trans (abs_nonneg a) _ha
          have hbb : (0 : ℝ) ≤ ↑bound_b :=
            le_trans (abs_nonneg b) _hb
          apply add_le_add
          · exact mul_le_mul _ha hyb (abs_nonneg _) hba
          · exact mul_le_mul hyval hxb (abs_nonneg _)
                (by linarith)
      _ = ↑bound_a * ↑y.radius + ↑bound_b * ↑x.radius + ↑x.radius * ↑y.radius := by ring

def CertifiedApprox.certifiesPositive {v : ℝ}
    (approx : CertifiedApprox v) : Prop :=
  (approx.radius : ℝ) < (approx.value : ℝ)

theorem CertifiedApprox.positive_of_certifiesPositive {v : ℝ}
    (approx : CertifiedApprox v) (h : approx.certifiesPositive) :
    0 < v := by
  have hbound := approx.bound
  have hlo : v ≥ (↑approx.value : ℝ) - (↑approx.radius : ℝ) := by
    linarith [neg_abs_le (v - (↑approx.value : ℝ))]
  unfold certifiesPositive at h
  linarith

theorem CertifiedApprox.precision_witness {v : ℝ}
    (approx : CertifiedApprox v) (ε : ℝ) (hε : (approx.radius : ℝ) < ε) :
    |v - (approx.value : ℝ)| < ε :=
  lt_of_le_of_lt approx.bound hε

noncomputable def ComputableReal.certify (x : ComputableReal) (n : ℕ) :
    CertifiedApprox x.toReal where
  value := x.approx n
  radius := 1 / (↑n + 1)
  radius_nonneg := by positivity
  bound := by
    have h := x.error_bound n
    convert h using 1
    push_cast
    ring

def CertifiedApprox.zero : CertifiedApprox (0 : ℝ) where
  value := 0
  radius := 0
  radius_nonneg := le_refl 0
  bound := by simp

def CertifiedApprox.ofRat (q : ℚ) : CertifiedApprox (q : ℝ) where
  value := q
  radius := 0
  radius_nonneg := le_refl 0
  bound := by simp

end PhysProof

namespace PhysProof
assert_no_sorry CertifiedApprox.positive_of_certifiesPositive
end PhysProof
