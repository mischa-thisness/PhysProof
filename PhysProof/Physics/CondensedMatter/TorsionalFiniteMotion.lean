import Mathlib.Analysis.Calculus.Taylor
import PhysProof.Physics.CondensedMatter.TorsionalResonance

/-! Force curvature over a finite excursion — Signed force is positive along increasing separation. -/

noncomputable section
namespace PhysProof.TorsionalFiniteMotion
open Set TorsionalResonance

def forceRemainder (F : ℝ → ℝ) (z h : ℝ) : ℝ :=
  F (z+h)-F z-deriv F z*h

def CurvatureBound (F : ℝ → ℝ) (z h C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ y ∈ uIcc z (z+h), |deriv (deriv F) y| ≤ C

theorem force_remainder_bound (F : ℝ → ℝ) (z h C : ℝ)
    (hF : ContDiff ℝ 2 F) (hC : CurvatureBound F z h C) :
    |forceRemainder F z h| ≤ C*h^2/2 := by
  by_cases hh : h = 0
  · simp [hh, forceRemainder]
  have hne : z ≠ z+h := by intro he; apply hh; linarith
  have hu : UniqueDiffOn ℝ (uIcc z (z+h)) := uniqueDiffOn_Icc (by grind)
  have hd : iteratedDerivWithin 1 F (uIcc z (z+h)) z = deriv F z := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu
      ((hF.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt) (by simp),
      iteratedDeriv_one]
  have ht : taylorWithinEval F 1 (uIcc z (z+h)) z (z+h) = F z+deriv F z*h := by
    rw [show (1 : ℕ) = 0+1 by rfl, taylorWithinEval_succ]
    simp [hd, smul_eq_mul]
    ring
  obtain ⟨y, hy, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := 1) hne hF.contDiffOn
  rw [ht] at he
  have hr : forceRemainder F z h = deriv (deriv F) y*h^2/2 := by
    simpa [forceRemainder, iteratedDeriv_succ, iteratedDeriv_one,
      Nat.factorial, sub_add_eq_sub_sub, mul_comm] using he
  rw [hr, abs_div, abs_mul, abs_pow, sq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hC.2 y ⟨hy.1.le, hy.2.le⟩) (sq_nonneg h)) (by norm_num)

theorem torque_remainder_identity (F : ℝ → ℝ) (k b z x : ℝ) :
    torque k b z F x+stiffness k b (deriv F z)*x =
      -b*forceRemainder F z (-b * x) := by
  unfold torque stiffness forceRemainder
  ring

theorem torque_remainder_bound (F : ℝ → ℝ) (k b z x C : ℝ)
    (hF : ContDiff ℝ 2 F) (hC : CurvatureBound F z (-b * x) C) :
    |torque k b z F x+stiffness k b (deriv F z)*x| ≤ C*|b|^3*x^2/2 := by
  rw [torque_remainder_identity, abs_mul, abs_neg]
  calc
    _ ≤ |b| *(C*(-b * x)^2/2) := mul_le_mul_of_nonneg_left
      (force_remainder_bound F z (-b * x) C hF hC) (abs_nonneg b)
    _ = _ := by rw [mul_pow, neg_sq, ← sq_abs b]; ring

def secantGradient (F : ℝ → ℝ) (k b z x : ℝ) : ℝ :=
  (torque k b z F x+k*x)/(b^2*x)

theorem secant_gradient_identity (F : ℝ → ℝ) (k b z x : ℝ)
    (hb : b ≠ 0) (hx : x ≠ 0) :
    secantGradient F k b z x = (F (z-b*x)-F z)/(-b * x) := by
  unfold secantGradient torque
  field_simp
  ring

theorem secant_gradient_error_identity (F : ℝ → ℝ) (k b z x : ℝ)
    (hb : b ≠ 0) (hx : x ≠ 0) :
    secantGradient F k b z x-deriv F z = forceRemainder F z (-b * x)/(-b * x) := by
  rw [secant_gradient_identity F k b z x hb hx]
  unfold forceRemainder
  field_simp
  ring

theorem secant_gradient_error_bound (F : ℝ → ℝ) (k b z x C : ℝ)
    (hF : ContDiff ℝ 2 F) (hC : CurvatureBound F z (-b * x) C)
    (hb : b ≠ 0) (hx : x ≠ 0) :
    |secantGradient F k b z x-deriv F z| ≤ C*|b*x|/2 := by
  have hd : 0 < |-b*x| := abs_pos.mpr (mul_ne_zero (neg_ne_zero.mpr hb) hx)
  rw [secant_gradient_error_identity F k b z x hb hx, abs_div]
  apply (div_le_iff₀ hd).mpr
  calc
    _ ≤ C*(-b * x)^2/2 := force_remainder_bound F z (-b * x) C hF hC
    _ = _ := by rw [neg_mul, abs_neg, neg_sq, ← sq_abs (b*x)]; ring

def symmetricGradient (F : ℝ → ℝ) (z h : ℝ) : ℝ := (F (z+h)-F (z-h))/(2*h)

def quadraticForce (F0 g q z : ℝ) (s : ℝ) : ℝ := F0+g*(s-z)+q*(s-z)^2/2

theorem quadratic_force_derivative (F0 g q z s : ℝ) :
    HasDerivAt (quadraticForce F0 g q z) (g+q*(s-z)) s := by
  have h := (((hasDerivAt_id s).sub_const z).const_mul g).const_add F0
  have hq := ((((hasDerivAt_id s).sub_const z).pow 2).const_mul q).div_const 2
  convert h.add hq using 1
  · rfl
  · simp
    ring

theorem quadratic_curvature (F0 g q z s : ℝ) :
    deriv (deriv (quadraticForce F0 g q z)) s = q := by
  have he : deriv (quadraticForce F0 g q z) = fun t => g+q*(t-z) :=
    funext (fun t => (quadratic_force_derivative F0 g q z t).deriv)
  rw [he]
  convert ((((hasDerivAt_id s).sub_const z).const_mul q).const_add g).deriv using 1 <;>
    first | rfl | simp

theorem quadratic_regularity (F0 g q z : ℝ) : ContDiff ℝ 2 (quadraticForce F0 g q z) := by
  unfold quadraticForce
  fun_prop

theorem quadratic_curvature_bound (F0 g q z h : ℝ) :
    CurvatureBound (quadraticForce F0 g q z) z h |q| := by
  exact ⟨abs_nonneg q, fun _ _ => by rw [quadratic_curvature]⟩

theorem quadratic_remainder (F0 g q z h : ℝ) :
    forceRemainder (quadraticForce F0 g q z) z h = q*h^2/2 := by
  rw [forceRemainder, (quadratic_force_derivative F0 g q z z).deriv]
  unfold quadraticForce
  ring

theorem quadratic_sharpness (F0 g q z h : ℝ) :
    |forceRemainder (quadraticForce F0 g q z) z h| = |q| *h^2/2 := by
  rw [quadratic_remainder, abs_div, abs_mul, abs_pow, sq_abs]
  norm_num

theorem quadratic_secant (F0 g q z k b x : ℝ) (hb : b ≠ 0) (hx : x ≠ 0) :
    secantGradient (quadraticForce F0 g q z) k b z x = g-q*b*x/2 := by
  rw [secant_gradient_identity _ _ _ _ _ hb hx]
  unfold quadraticForce
  field_simp
  ring

theorem quadratic_symmetric (F0 g q z h : ℝ) (hh : h ≠ 0) :
    symmetricGradient (quadraticForce F0 g q z) z h = g := by
  unfold symmetricGradient quadraticForce
  field_simp
  ring

theorem point_derivative_insufficient (M : ℝ) (hM : 0 ≤ M) :
    quadraticForce 0 1 (2*(M+1)) 0 0 = 0 ∧
    deriv (quadraticForce 0 1 (2*(M+1)) 0) 0 = 1 ∧
    M < |forceRemainder (quadraticForce 0 1 (2*(M+1)) 0) 0 1| := by
  refine ⟨by norm_num [quadraticForce], ?_, ?_⟩
  · simpa using (quadratic_force_derivative 0 1 (2*(M+1)) 0 0).deriv
  · rw [quadratic_sharpness, abs_of_nonneg (by positivity)]
    nlinarith

example : forceRemainder (quadraticForce 0 1 2 0) 0 (1/10) = 1/100 := by
  norm_num [quadratic_remainder]
assert_pure_kernel force_remainder_bound
assert_pure_kernel torque_remainder_identity
assert_pure_kernel torque_remainder_bound
assert_pure_kernel secant_gradient_error_bound
assert_pure_kernel quadratic_curvature
assert_pure_kernel quadratic_sharpness
assert_pure_kernel quadratic_secant
assert_pure_kernel quadratic_symmetric
assert_pure_kernel point_derivative_insufficient

end PhysProof.TorsionalFiniteMotion
