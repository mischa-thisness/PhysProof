import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Dirac Coulomb polynomial quantization — Derives the relativistic energy condition from the two polynomial radial Dirac equations and a nonzero leading coefficient. -/

set_option linter.style.longLine false

namespace PhysProof.CoulombDirac
open Polynomial

def RadialPolynomialSystem (a E gamma kappa lambda : ℝ) (p q : ℝ[X]) : Prop :=
  X * p.derivative + C (gamma + kappa) * p - C lambda * X * p -
    C (E + 1) * X * q - C a * q = 0 ∧
  X * q.derivative + C (gamma - kappa) * q - C lambda * X * q +
    C (E - 1) * X * p + C a * p = 0

private theorem coeff_X_derivative (p : ℝ[X]) (n : ℕ) :
    (X * p.derivative).coeff n = (n : ℝ) * p.coeff n := by
  cases n with
  | zero => simp
  | succ n => simp [coeff_derivative, mul_comm]

theorem polynomial_quantization {a E gamma kappa lambda : ℝ} {p q : ℝ[X]} {N : ℕ}
    (hs : RadialPolynomialSystem a E gamma kappa lambda p q)
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N) (hlead : p.coeff N ≠ 0) :
    E ^ 2 + lambda ^ 2 = 1 ∧ a * E = lambda * ((N : ℝ) + gamma) := by
  have hpz : p.coeff (N + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hqz : q.coeff (N + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have ft := congrArg (fun f : ℝ[X] => f.coeff (N + 1)) hs.1
  have gt := congrArg (fun f : ℝ[X] => f.coeff (N + 1)) hs.2
  simp only [coeff_add, coeff_sub, coeff_C_mul, mul_assoc, coeff_X_mul,
    coeff_derivative, hpz, hqz, mul_zero, add_zero, zero_add, coeff_zero] at ft gt
  have t1 : lambda * p.coeff N + (E + 1) * q.coeff N = 0 := by linarith
  have t2 : lambda * q.coeff N + (1 - E) * p.coeff N = 0 := by linarith
  have shell : E ^ 2 + lambda ^ 2 - 1 = 0 := by
    have h : (E ^ 2 + lambda ^ 2 - 1) * p.coeff N = 0 := by
      linear_combination lambda * t1 - (E + 1) * t2
    exact (mul_eq_zero.mp h).resolve_right hlead
  have fn := congrArg (fun f : ℝ[X] => f.coeff N) hs.1
  have gn := congrArg (fun f : ℝ[X] => f.coeff N) hs.2
  simp only [coeff_add, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_derivative,
    coeff_zero] at fn gn
  have quant : lambda * ((N : ℝ) + gamma) - a * E = 0 := by
    have h : (lambda * ((N : ℝ) + gamma) - a * E) * p.coeff N = 0 := by
      linear_combination (lambda * fn - (E + 1) * gn +
        ((N : ℝ) + gamma - kappa) * t1 + a * t2 + (X * p).coeff N * shell) / 2
    exact (mul_eq_zero.mp h).resolve_right hlead
  constructor <;> linarith

theorem polynomial_origin_condition {a E gamma kappa lambda : ℝ} {p q : ℝ[X]}
    (hs : RadialPolynomialSystem a E gamma kappa lambda p q) (hp : p.coeff 0 ≠ 0) :
    gamma ^ 2 = kappa ^ 2 - a ^ 2 := by
  have f := congrArg (fun r : ℝ[X] => r.coeff 0) hs.1
  have g := congrArg (fun r : ℝ[X] => r.coeff 0) hs.2
  simp only [coeff_add, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_mul_zero,
    mul_zero, add_zero, zero_add, sub_zero, coeff_zero] at f g
  have h : (gamma ^ 2 - kappa ^ 2 + a ^ 2) * p.coeff 0 = 0 := by
    linear_combination (gamma - kappa) * f + a * g
  have := (mul_eq_zero.mp h).resolve_right hp
  linarith

theorem energy_from_quantization {a E lambda d : ℝ} (hE : 0 ≤ E) (hd : 0 < d)
    (hshell : E ^ 2 + lambda ^ 2 = 1) (hq : a * E = lambda * d) :
    E = d / Real.sqrt (d ^ 2 + a ^ 2) := by
  have hx : 0 < d ^ 2 + a ^ 2 := by positivity
  have hr := Real.sq_sqrt (le_of_lt hx)
  have hrp := Real.sqrt_pos.2 hx
  have heq : (E * Real.sqrt (d ^ 2 + a ^ 2)) ^ 2 = d ^ 2 := by
    nlinarith [sq_nonneg (a * E - lambda * d),
      show (a * E) ^ 2 = (lambda * d) ^ 2 from congrArg (fun x : ℝ => x ^ 2) hq]
  have hp : E * Real.sqrt (d ^ 2 + a ^ 2) = d := by
    nlinarith [mul_nonneg hE (le_of_lt hrp)]
  exact (eq_div_iff (ne_of_gt hrp)).2 hp

noncomputable def energy (a : ℝ) (N : ℕ) (k : ℝ) : ℝ :=
  let d := (N : ℝ) + Real.sqrt (k ^ 2 - a ^ 2)
  d / Real.sqrt (d ^ 2 + a ^ 2)

theorem polynomial_energy {a E gamma kappa lambda : ℝ} {p q : ℝ[X]} {N : ℕ}
    (hs : RadialPolynomialSystem a E gamma kappa lambda p q)
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N)
    (hlead : p.coeff N ≠ 0) (hzero : p.coeff 0 ≠ 0)
    (hgamma : 0 < gamma) (hE : 0 ≤ E) : E = energy a N kappa := by
  have horigin := polynomial_origin_condition hs hzero
  have hg : Real.sqrt (kappa ^ 2 - a ^ 2) = gamma := by
    rw [← horigin, Real.sqrt_sq hgamma.le]
  have h := polynomial_quantization hs hp hq hlead
  simpa [energy, hg] using energy_from_quantization hE
    (show 0 < (N : ℝ) + gamma by positivity) h.1 h.2

structure RegularPolynomialLevel (a : ℝ) (N : ℕ) (kappa : ℝ) where
  E : ℝ
  gamma : ℝ
  lambda : ℝ
  p : ℝ[X]
  q : ℝ[X]
  equations : RadialPolynomialSystem a E gamma kappa lambda p q
  p_degree : p.natDegree ≤ N
  q_degree : q.natDegree ≤ N
  leading_nonzero : p.coeff N ≠ 0
  constant_nonzero : p.coeff 0 ≠ 0
  gamma_pos : 0 < gamma
  energy_nonneg : 0 ≤ E
  decay_pos : 0 < lambda

theorem RegularPolynomialLevel.energy_eq {a kappa : ℝ} {N : ℕ}
    (s : RegularPolynomialLevel a N kappa) : s.E = energy a N kappa :=
  polynomial_energy s.equations s.p_degree s.q_degree s.leading_nonzero
    s.constant_nonzero s.gamma_pos s.energy_nonneg

theorem energy_neg_k (a : ℝ) (N : ℕ) (k : ℝ) : energy a N (-k) = energy a N k := by
  simp [energy]

noncomputable def scaledBinding (x : ℝ) (N : ℕ) (k : ℝ) : ℝ :=
  let d := (N : ℝ) + Real.sqrt (k ^ 2 - x)
  let s := Real.sqrt (d ^ 2 + x)
  1 / (s * (s + d))

theorem energy_eq_scaledBinding (a : ℝ) (N : ℕ) (k : ℝ) (ha : 0 < a) :
    energy a N k = 1 - a ^ 2 * scaledBinding (a ^ 2) N k := by
  let d := (N : ℝ) + Real.sqrt (k ^ 2 - a ^ 2)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hx : 0 < d ^ 2 + a ^ 2 := by positivity
  have hs := Real.sq_sqrt hx.le
  have hsp := Real.sqrt_pos.2 hx
  change d / Real.sqrt (d ^ 2 + a ^ 2) =
    1 - a ^ 2 * (1 / (Real.sqrt (d ^ 2 + a ^ 2) * (Real.sqrt (d ^ 2 + a ^ 2) + d)))
  field_simp
  nlinarith

theorem ground_polynomial_witness {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    RadialPolynomialSystem a (Real.sqrt (1 - a ^ 2)) (Real.sqrt (1 - a ^ 2)) (-1) a
      (C (1 + Real.sqrt (1 - a ^ 2))) (C (-a)) := by
  have hs := Real.sq_sqrt (show 0 ≤ 1 - a ^ 2 by nlinarith)
  have hc : (C (Real.sqrt (1 - a ^ 2)) : ℝ[X]) ^ 2 = 1 - (C a) ^ 2 := by
    simpa using congrArg (C : ℝ →+* ℝ[X]) hs
  constructor
  · simp only [derivative_C, derivative_one, mul_zero, zero_add, map_add, map_sub, map_neg, map_one]
    linear_combination hc
  · simp only [derivative_C, derivative_one, mul_zero, zero_add, map_add, map_sub, map_neg, map_one]
    linear_combination X * hc

example : RadialPolynomialSystem (3 / 5) (4 / 5) (4 / 5) (-1) (3 / 5)
    (C (9 / 5)) (C (-3 / 5)) := by
  have h := ground_polynomial_witness (a := (3 / 5 : ℝ)) (by norm_num) (by norm_num)
  have hr : Real.sqrt (1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  rw [hr] at h
  convert h using 1 <;> norm_num

assert_no_sorry polynomial_quantization
assert_pure_kernel polynomial_quantization
assert_pure_kernel polynomial_origin_condition
assert_pure_kernel energy_from_quantization
assert_pure_kernel ground_polynomial_witness
assert_pure_kernel polynomial_energy
assert_pure_kernel RegularPolynomialLevel.energy_eq
assert_pure_kernel energy_eq_scaledBinding
end PhysProof.CoulombDirac
