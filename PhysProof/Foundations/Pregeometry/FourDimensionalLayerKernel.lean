import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma

/-! Layer kernel of the flat 3+1D Benincasa–Dowker operator (coefficients 1, -9, 16, -8), its explicit primitives in null coordinates, and the two Gaussian moments that fix the limit. -/

noncomputable section

open MeasureTheory Set Filter Topology

namespace PhysProof.Pregeometry.FourDimensionalLayer

def layerK4 (ξ : ℝ) : ℝ := Real.exp (-ξ) * (1 - 9 * ξ + 8 * ξ ^ 2 - 4 / 3 * ξ ^ 3)

def bdCoefficient4 : Fin 4 → ℝ := ![1, -9, 16, -8]

theorem layerK4_eq_layers (ξ : ℝ) :
    layerK4 ξ = ∑ i : Fin 4, bdCoefficient4 i *
      (ξ ^ (i : ℕ) / ((i : ℕ).factorial : ℝ) * Real.exp (-ξ)) := by
  simp only [Fin.sum_univ_four, bdCoefficient4, layerK4]
  norm_num [Nat.factorial]
  ring

def nullK (z : ℝ) : ℝ := layerK4 (z ^ 2)

theorem nullK_eq (z : ℝ) :
    nullK z = Real.exp (-z ^ 2) * (1 - 9 * z ^ 2 + 8 * z ^ 4 - 4 / 3 * z ^ 6) := by
  simp only [nullK, layerK4]
  ring

theorem continuous_nullK : Continuous nullK := by
  unfold nullK layerK4
  fun_prop

theorem hasDerivAt_gaussPoly (a b c d e f m x : ℝ) :
    HasDerivAt (fun y => (a + b * y + c * y ^ 2 + d * y ^ 3 + e * y ^ 4 + f * y ^ 5) *
        Real.exp (-(m * y) ^ 2))
      ((b + 2 * c * x + 3 * d * x ^ 2 + 4 * e * x ^ 3 + 5 * f * x ^ 4 -
        2 * m ^ 2 * x * (a + b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4 + f * x ^ 5)) *
        Real.exp (-(m * x) ^ 2)) x := by
  have hid := hasDerivAt_id' x
  have hp := (((((hasDerivAt_const x a).fun_add (hid.const_mul b)).fun_add
    ((hid.fun_pow 2).const_mul c)).fun_add ((hid.fun_pow 3).const_mul d)).fun_add
    ((hid.fun_pow 4).const_mul e)).fun_add ((hid.fun_pow 5).const_mul f)
  have he := (((hid.const_mul m).fun_pow 2).fun_neg).exp
  refine (hp.fun_mul he).congr_deriv ?_
  push_cast
  ring

def primOne (N p q : ℝ) : ℝ :=
  p ^ 2 * q * (6 - 14 * (N * p * q) ^ 2 + 4 * (N * p * q) ^ 4) / 6 * Real.exp (-(N * p * q) ^ 2)

def primTwo (N p q : ℝ) : ℝ :=
  p ^ 2 * q ^ 2 * (3 - 2 * (N * p * q) ^ 2) / 6 * Real.exp (-(N * p * q) ^ 2)

def primThree (N p q : ℝ) : ℝ := p ^ 2 * q ^ 3 / 6 * Real.exp (-(N * p * q) ^ 2)

def crossOne (N p q : ℝ) : ℝ :=
  N ^ 2 * p * q ^ 2 * (3 - 12 * (N * p * q) ^ 2 + 4 * (N * p * q) ^ 4) / 6 *
    Real.exp (-(N * p * q) ^ 2)

def crossTwo (N p q : ℝ) : ℝ :=
  (1 / 12 + (N * p * q) ^ 2 / 3 - (N * p * q) ^ 4 / 3) * Real.exp (-(N * p * q) ^ 2)

def crossThree (N p q : ℝ) : ℝ :=
  q * (1 / 12 + (N * p * q) ^ 2 / 6) * Real.exp (-(N * p * q) ^ 2)

theorem hasDerivAt_primOne (N p q : ℝ) :
    HasDerivAt (primOne N p) (p ^ 2 * nullK (N * p * q)) q := by
  have h := hasDerivAt_gaussPoly 0 (p ^ 2) 0 (-(7 / 3) * p ^ 2 * (N * p) ^ 2) 0
    (2 / 3 * p ^ 2 * (N * p) ^ 4) (N * p) q
  have hf : primOne N p = fun y => (0 + p ^ 2 * y + 0 * y ^ 2 +
      (-(7 / 3) * p ^ 2 * (N * p) ^ 2) * y ^ 3 + 0 * y ^ 4 +
      (2 / 3 * p ^ 2 * (N * p) ^ 4) * y ^ 5) * Real.exp (-(N * p * y) ^ 2) := by
    funext y
    simp only [primOne]
    ring
  rw [hf]
  refine h.congr_deriv ?_
  rw [nullK_eq]
  ring

theorem hasDerivAt_primTwo (N p q : ℝ) : HasDerivAt (primTwo N p) (primOne N p q) q := by
  have h := hasDerivAt_gaussPoly 0 0 (p ^ 2 / 2) 0 (-(1 / 3) * p ^ 2 * (N * p) ^ 2) 0 (N * p) q
  have hf : primTwo N p = fun y => (0 + 0 * y + (p ^ 2 / 2) * y ^ 2 + 0 * y ^ 3 +
      (-(1 / 3) * p ^ 2 * (N * p) ^ 2) * y ^ 4 + 0 * y ^ 5) * Real.exp (-(N * p * y) ^ 2) := by
    funext y
    simp only [primTwo]
    ring
  rw [hf]
  refine h.congr_deriv ?_
  simp only [primOne]
  ring

theorem hasDerivAt_primThree (N p q : ℝ) : HasDerivAt (primThree N p) (primTwo N p q) q := by
  have h := hasDerivAt_gaussPoly 0 0 0 (p ^ 2 / 6) 0 0 (N * p) q
  have hf : primThree N p = fun y => (0 + 0 * y + 0 * y ^ 2 + (p ^ 2 / 6) * y ^ 3 +
      0 * y ^ 4 + 0 * y ^ 5) * Real.exp (-(N * p * y) ^ 2) := by
    funext y
    simp only [primThree]
    ring
  rw [hf]
  refine h.congr_deriv ?_
  simp only [primTwo]
  ring

theorem hasDerivAt_crossOne (N p q : ℝ) :
    HasDerivAt (crossOne N p) (N ^ 2 * (p * q) * nullK (N * p * q)) q := by
  have hs := (hasDerivAt_id' q).fun_mul
    (hasDerivAt_gaussPoly 0 (N ^ 2 * p / 2) 0 (-2 * N ^ 2 * p * (N * p) ^ 2) 0
      (2 / 3 * N ^ 2 * p * (N * p) ^ 4) (N * p) q)
  have hf : crossOne N p = fun y => y * ((0 + (N ^ 2 * p / 2) * y + 0 * y ^ 2 +
      (-2 * N ^ 2 * p * (N * p) ^ 2) * y ^ 3 + 0 * y ^ 4 +
      (2 / 3 * N ^ 2 * p * (N * p) ^ 4) * y ^ 5) * Real.exp (-(N * p * y) ^ 2)) := by
    funext y
    simp only [crossOne]
    ring
  rw [hf]
  refine hs.congr_deriv ?_
  rw [nullK_eq]
  ring

theorem hasDerivAt_crossTwo_left (N p q : ℝ) :
    HasDerivAt (fun p' => crossTwo N p' q) (crossOne N p q) p := by
  have h := hasDerivAt_gaussPoly (1 / 12) 0 ((N * q) ^ 2 / 3) 0 (-(N * q) ^ 4 / 3) 0 (N * q) p
  have hf : (fun p' => crossTwo N p' q) = fun y => (1 / 12 + 0 * y + ((N * q) ^ 2 / 3) * y ^ 2 +
      0 * y ^ 3 + (-(N * q) ^ 4 / 3) * y ^ 4 + 0 * y ^ 5) * Real.exp (-(N * q * y) ^ 2) := by
    funext y
    simp only [crossTwo]
    rw [show N * y * q = N * q * y by ring]
    ring
  rw [hf]
  refine h.congr_deriv ?_
  simp only [crossOne]
  rw [show N * p * q = N * q * p by ring]
  ring

theorem hasDerivAt_crossThree (N p q : ℝ) : HasDerivAt (crossThree N p) (crossTwo N p q) q := by
  have h := hasDerivAt_gaussPoly 0 (1 / 12) 0 ((N * p) ^ 2 / 6) 0 0 (N * p) q
  have hf : crossThree N p = fun y => (0 + (1 / 12) * y + 0 * y ^ 2 + ((N * p) ^ 2 / 6) * y ^ 3 +
      0 * y ^ 4 + 0 * y ^ 5) * Real.exp (-(N * p * y) ^ 2) := by
    funext y
    simp only [crossThree]
    ring
  rw [hf]
  refine h.congr_deriv ?_
  simp only [crossTwo]
  ring

def squareWeight (x : ℝ) : ℝ := x ^ 2 * Real.exp (-x ^ 2)

def crossWeight (x : ℝ) : ℝ := (1 / 12 + x ^ 2 / 6) * Real.exp (-x ^ 2)

theorem continuous_squareWeight : Continuous squareWeight := by
  unfold squareWeight
  fun_prop

theorem continuous_crossWeight : Continuous crossWeight := by
  unfold crossWeight
  fun_prop

theorem squareWeight_nonneg (x : ℝ) : 0 ≤ squareWeight x := by
  unfold squareWeight
  positivity

theorem crossWeight_nonneg (x : ℝ) : 0 ≤ crossWeight x := by
  unfold crossWeight
  positivity

theorem integrable_gauss : Integrable (fun x : ℝ => Real.exp (-x ^ 2)) := by
  simpa using integrable_exp_neg_mul_sq (b := 1) one_pos

theorem integrable_squareWeight : Integrable squareWeight := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := 2) (by norm_num)
  change Integrable fun x : ℝ => x ^ 2 * Real.exp (-x ^ 2)
  simpa [Real.rpow_two] using h

theorem crossWeight_eq :
    crossWeight = fun x => 1 / 12 * Real.exp (-x ^ 2) + 1 / 6 * squareWeight x := by
  funext x
  simp only [crossWeight, squareWeight]
  ring

theorem integrable_crossWeight : Integrable crossWeight := by
  rw [crossWeight_eq]
  exact (integrable_gauss.const_mul _).add (integrable_squareWeight.const_mul _)

theorem integral_gauss_Ioi : ∫ x in Ioi (0 : ℝ), Real.exp (-x ^ 2) = √Real.pi / 2 := by
  simpa using integral_gaussian_Ioi 1

theorem integral_squareWeight : ∫ x in Ioi (0 : ℝ), squareWeight x = √Real.pi / 4 := by
  have h := integral_rpow_mul_exp_neg_rpow (p := 2) (q := 2) two_pos (by norm_num)
  have hG : Real.Gamma ((2 + 1) / 2) = √Real.pi / 2 := by
    rw [show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  rw [hG] at h
  simp only [Real.rpow_two] at h
  simp only [squareWeight]
  rw [h]
  ring

theorem integral_crossWeight : ∫ x in Ioi (0 : ℝ), crossWeight x = √Real.pi / 12 := by
  rw [crossWeight_eq, integral_add (integrable_gauss.integrableOn.const_mul _)
    (integrable_squareWeight.integrableOn.const_mul _), integral_const_mul, integral_const_mul,
    integral_gauss_Ioi, integral_squareWeight]
  ring

end PhysProof.Pregeometry.FourDimensionalLayer
