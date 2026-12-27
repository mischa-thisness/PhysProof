import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import PhysProof.Util.AssertPureKernel

/-! Photon Sphere — For M > 0 the Schwarzschild null potential V(r) = (1 - 2M/r)/r², taken as given, has its strict maximum over r > 0 at r = 3M, with V(3M) = 1/(27 M²). -/

set_option linter.style.longLine false

namespace PhysProof.Physics.Gravity.PhotonSphere

noncomputable section

def schwarzschildLapse (M r : ℝ) : ℝ :=
  1 - 2 * M / r

def schwarzschildHorizonRadius (M : ℝ) : ℝ :=
  2 * M

theorem schwarzschildLapse_at_horizon (M : ℝ) (hM : M ≠ 0) :
    schwarzschildLapse M (schwarzschildHorizonRadius M) = 0 := by
  unfold schwarzschildLapse schwarzschildHorizonRadius
  field_simp [hM]
  ring

def schwarzschildNullPotential (M r : ℝ) : ℝ :=
  (1 - 2 * M / r) / r ^ 2

theorem schwarzschildNullPotential_eq_inv_sub (M r : ℝ) (hr : r ≠ 0) :
    schwarzschildNullPotential M r = (r ^ 2)⁻¹ - 2 * M * (r ^ 3)⁻¹ := by
  unfold schwarzschildNullPotential
  field_simp [hr]

def schwarzschildNullPotentialDeriv (M r : ℝ) : ℝ :=
  2 * (3 * M - r) / r ^ 4

theorem hasDerivAt_schwarzschildNullPotential (M r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (schwarzschildNullPotential M) (schwarzschildNullPotentialDeriv M r) r := by
  have hpow2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r ^ 1) r := by
    simpa using (hasDerivAt_pow 2 r)
  have hpow3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * r ^ 2) r := by
    simpa using (hasDerivAt_pow 3 r)
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have hr3 : r ^ 3 ≠ 0 := pow_ne_zero 3 hr
  have hinv2 : HasDerivAt (fun x : ℝ => (x ^ 2)⁻¹) (-(2 * r ^ 1) / (r ^ 2) ^ 2) r :=
    hpow2.inv hr2
  have hinv3 : HasDerivAt (fun x : ℝ => (x ^ 3)⁻¹) (-(3 * r ^ 2) / (r ^ 3) ^ 2) r :=
    hpow3.inv hr3
  have hterm2 : HasDerivAt (fun x : ℝ => 2 * M * (x ^ 3)⁻¹)
      (2 * M * (-(3 * r ^ 2) / (r ^ 3) ^ 2)) r :=
    hinv3.const_mul (2 * M)
  have hfun : schwarzschildNullPotential M =
      fun x : ℝ => (1 - 2 * M * x⁻¹) * (x ^ 2)⁻¹ := by
    ext x
    unfold schwarzschildNullPotential
    ring
  rw [hfun]
  have hinv1 : HasDerivAt (fun x : ℝ => x⁻¹) (-(r ^ 2)⁻¹) r :=
    hasDerivAt_inv hr
  have hapse : HasDerivAt (fun x : ℝ => 1 - 2 * M * x⁻¹)
      (0 - 2 * M * (-(r ^ 2)⁻¹)) r :=
    (hasDerivAt_const r (1 : ℝ)).sub (hinv1.const_mul (2 * M))
  have hprod := hapse.mul hinv2
  convert hprod using 1
  unfold schwarzschildNullPotentialDeriv
  field_simp [hr]
  ring

def photonSphereRadius (M : ℝ) : ℝ :=
  3 * M

theorem schwarzschildNullPotentialDeriv_at_photonSphere (M : ℝ) :
    schwarzschildNullPotentialDeriv M (photonSphereRadius M) = 0 := by
  unfold schwarzschildNullPotentialDeriv photonSphereRadius
  ring

theorem schwarzschildNullPotentialDeriv_eq_zero_iff (M r : ℝ) (hr : r ≠ 0) :
    schwarzschildNullPotentialDeriv M r = 0 ↔ r = photonSphereRadius M := by
  unfold schwarzschildNullPotentialDeriv photonSphereRadius
  have hr4 : r ^ 4 ≠ 0 := pow_ne_zero 4 hr
  rw [div_eq_zero_iff]
  constructor
  · rintro (hnum | hden)
    · linarith
    · exact False.elim (hr4 hden)
  · intro heq
    left
    linarith

theorem schwarzschildNullPotential_at_photonSphere (M : ℝ) (hM : M ≠ 0) :
    schwarzschildNullPotential M (photonSphereRadius M) = 1 / (27 * M ^ 2) := by
  unfold schwarzschildNullPotential photonSphereRadius
  field_simp [hM]
  ring

theorem schwarzschildNullPotential_peak_sub_eq (M r : ℝ) (hM : M ≠ 0) (hr : r ≠ 0) :
    schwarzschildNullPotential M (photonSphereRadius M) - schwarzschildNullPotential M r =
      (r - 3 * M) ^ 2 * (r + 6 * M) / (27 * M ^ 2 * r ^ 3) := by
  rw [schwarzschildNullPotential_at_photonSphere M hM]
  unfold schwarzschildNullPotential
  field_simp [hM, hr]
  ring

theorem schwarzschildNullPotential_le_peak (M r : ℝ) (hM : 0 < M) (hr : 0 < r) :
    schwarzschildNullPotential M r ≤ schwarzschildNullPotential M (photonSphereRadius M) := by
  rw [← sub_nonneg, schwarzschildNullPotential_peak_sub_eq M r (ne_of_gt hM) (ne_of_gt hr)]
  apply div_nonneg
  · apply mul_nonneg (sq_nonneg (r - 3 * M))
    linarith
  · positivity

theorem schwarzschildNullPotential_lt_peak_of_ne (M r : ℝ) (hM : 0 < M) (hr : 0 < r)
    (hne : r ≠ photonSphereRadius M) :
    schwarzschildNullPotential M r < schwarzschildNullPotential M (photonSphereRadius M) := by
  rw [← sub_pos, schwarzschildNullPotential_peak_sub_eq M r (ne_of_gt hM) (ne_of_gt hr)]
  have hsub : r - 3 * M ≠ 0 := by
    intro h0
    apply hne
    unfold photonSphereRadius
    linarith
  have hsq : 0 < (r - 3 * M) ^ 2 := sq_pos_of_ne_zero hsub
  have hlin : 0 < r + 6 * M := by linarith
  have hden : 0 < 27 * M ^ 2 * r ^ 3 := by positivity
  exact div_pos (mul_pos hsq hlin) hden

def criticalImpactParameterSq (M : ℝ) : ℝ :=
  1 / schwarzschildNullPotential M (photonSphereRadius M)

theorem criticalImpactParameterSq_eq (M : ℝ) (hM : M ≠ 0) :
    criticalImpactParameterSq M = 27 * M ^ 2 := by
  unfold criticalImpactParameterSq
  rw [schwarzschildNullPotential_at_photonSphere M hM]
  field_simp [hM]

def criticalImpactParameter (M : ℝ) : ℝ :=
  Real.sqrt 27 * M

theorem criticalImpactParameter_sq_eq (M : ℝ) (hM : M ≠ 0) :
    (criticalImpactParameter M) ^ 2 = criticalImpactParameterSq M := by
  rw [criticalImpactParameterSq_eq M hM]
  unfold criticalImpactParameter
  calc
    (Real.sqrt 27 * M) ^ 2 = (Real.sqrt 27) ^ 2 * M ^ 2 := by ring
    _ = 27 * M ^ 2 := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 27)]

theorem criticalImpactParameter_eq_three_sqrt_three (M : ℝ) :
    criticalImpactParameter M = 3 * Real.sqrt 3 * M := by
  unfold criticalImpactParameter
  have h27 : Real.sqrt 27 = 3 * Real.sqrt 3 := by
    have h1 : (27 : ℝ) = 3 ^ 2 * 3 := by norm_num
    rw [h1, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 ^ 2), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  rw [h27]

def shadowAngularDiameter (M D : ℝ) : ℝ :=
  2 * criticalImpactParameter M / D

theorem shadowAngularDiameter_universal_scaling (M D α β : ℝ) (hβ : β ≠ 0) :
    shadowAngularDiameter (α * M) (β * D) = (α / β) * shadowAngularDiameter M D ∧
    shadowAngularDiameter (β * M) (β * D) = shadowAngularDiameter M D := by
  unfold shadowAngularDiameter criticalImpactParameter
  refine ⟨?_, ?_⟩
  · field_simp [hβ]
  · field_simp [hβ]

example : criticalImpactParameter 1 = 3 * Real.sqrt 3 * 1 :=
  criticalImpactParameter_eq_three_sqrt_three 1

assert_pure_kernel hasDerivAt_schwarzschildNullPotential
assert_pure_kernel schwarzschildNullPotentialDeriv_eq_zero_iff
assert_pure_kernel schwarzschildNullPotential_le_peak
assert_pure_kernel schwarzschildNullPotential_lt_peak_of_ne
assert_pure_kernel criticalImpactParameter_sq_eq
assert_pure_kernel shadowAngularDiameter_universal_scaling

end

end PhysProof.Physics.Gravity.PhotonSphere
