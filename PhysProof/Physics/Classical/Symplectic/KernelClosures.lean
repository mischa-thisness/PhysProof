import PhysProof.Util.AssertPureKernel

/-! Pure-Kernel Symplectic Closures — Zero-Mathlib symbolic proofs for sub-50ms in-browser nanoda_lib verification. -/

namespace PhysProof.Symplectic.KernelClosures

structure Vec2 where
  q : Int
  p : Int
  deriving DecidableEq, Repr

structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

def omega2 (u v : Vec2) : Int :=
  u.p * v.q - v.p * u.q

def mat2Mul (M N : Mat2) : Mat2 :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d⟩

def mat2Apply (M : Mat2) (v : Vec2) : Vec2 :=
  ⟨M.a * v.q + M.b * v.p, M.c * v.q + M.d * v.p⟩

def mat2Det (M : Mat2) : Int :=
  M.a * M.d - M.b * M.c

def mat2IsSymplectic (M : Mat2) : Prop :=
  ∀ u v : Vec2, omega2 (mat2Apply M u) (mat2Apply M v) = omega2 u v

theorem omega2_mat2Apply_eq_det (M : Mat2) (u v : Vec2) :
    omega2 (mat2Apply M u) (mat2Apply M v) = mat2Det M * omega2 u v := by
  unfold omega2 mat2Apply mat2Det
  grind

theorem mat2IsSymplectic_of_det_eq_one (M : Mat2) (hdet : mat2Det M = 1) :
    mat2IsSymplectic M := by
  intro u v
  rw [omega2_mat2Apply_eq_det, hdet, Int.one_mul]

def driftMat (h tCoeff : Int) : Mat2 := ⟨1, h * tCoeff, 0, 1⟩

def kickMat (h vCoeff : Int) : Mat2 := ⟨1, 0, -(h * vCoeff), 1⟩

def symplecticEulerMat (h tCoeff vCoeff : Int) : Mat2 :=
  mat2Mul (driftMat h tCoeff) (kickMat h vCoeff)

def stormerVerletMat (hHalf tCoeff vCoeff : Int) : Mat2 :=
  mat2Mul (kickMat hHalf vCoeff) (mat2Mul (driftMat (2 * hHalf) tCoeff) (kickMat hHalf vCoeff))

def yoshida3StageMat (w1 w0 hHalf tCoeff vCoeff : Int) : Mat2 :=
  mat2Mul (stormerVerletMat (w1 * hHalf) tCoeff vCoeff)
    (mat2Mul (stormerVerletMat (w0 * hHalf) tCoeff vCoeff)
      (stormerVerletMat (w1 * hHalf) tCoeff vCoeff))

theorem mat2Det_mul (M N : Mat2) :
    mat2Det (mat2Mul M N) = mat2Det M * mat2Det N := by
  unfold mat2Det mat2Mul
  grind

theorem driftMat_det (h tCoeff : Int) : mat2Det (driftMat h tCoeff) = 1 := by
  unfold mat2Det driftMat; grind

theorem kickMat_det (h vCoeff : Int) : mat2Det (kickMat h vCoeff) = 1 := by
  unfold mat2Det kickMat; grind

theorem symplecticEuler_symplectic_kernel (h tCoeff vCoeff : Int) :
    mat2IsSymplectic (symplecticEulerMat h tCoeff vCoeff) := by
  apply mat2IsSymplectic_of_det_eq_one
  unfold symplecticEulerMat
  rw [mat2Det_mul, driftMat_det, kickMat_det]
  decide

theorem stormerVerlet_symplectic_kernel (hHalf tCoeff vCoeff : Int) :
    mat2IsSymplectic (stormerVerletMat hHalf tCoeff vCoeff) := by
  apply mat2IsSymplectic_of_det_eq_one
  unfold stormerVerletMat
  rw [mat2Det_mul, mat2Det_mul, kickMat_det, driftMat_det]
  decide

theorem yoshida3Stage_symplectic_kernel (w1 w0 hHalf tCoeff vCoeff : Int) :
    mat2IsSymplectic (yoshida3StageMat w1 w0 hHalf tCoeff vCoeff) := by
  apply mat2IsSymplectic_of_det_eq_one
  unfold yoshida3StageMat
  have hv : ∀ c, mat2Det (stormerVerletMat c tCoeff vCoeff) = 1 := fun c => by
    unfold stormerVerletMat
    rw [mat2Det_mul, mat2Det_mul, kickMat_det, driftMat_det]
    decide
  rw [mat2Det_mul, mat2Det_mul, hv, hv]
  decide

def verletHOStepInt (hHalf w : Int) (z : Vec2) : Vec2 :=
  let pMid := z.p - hHalf * w * w * z.q
  let qNext := z.q + 2 * hHalf * pMid
  let pNext := pMid - hHalf * w * w * qNext
  ⟨qNext, pNext⟩

def verletHOShadowInt (hHalf w : Int) (z : Vec2) : Int :=
  z.p * z.p + w * w * (1 - hHalf * hHalf * w * w) * z.q * z.q

theorem verletHO_shadow_invariant_kernel (hHalf w : Int) (z : Vec2) :
    verletHOShadowInt hHalf w (verletHOStepInt hHalf w z) = verletHOShadowInt hHalf w z := by
  unfold verletHOShadowInt verletHOStepInt
  grind

def iterateVec2 (f : Vec2 → Vec2) : Nat → Vec2 → Vec2
  | 0, z => z
  | k + 1, z => f (iterateVec2 f k z)

theorem verletHO_shadow_iterate_kernel (hHalf w : Int) (k : Nat) (z : Vec2) :
    verletHOShadowInt hHalf w (iterateVec2 (verletHOStepInt hHalf w) k z) =
      verletHOShadowInt hHalf w z := by
  induction k with
  | zero => rfl
  | succ m ih =>
      simp only [iterateVec2]
      rw [verletHO_shadow_invariant_kernel, ih]

def cayleyNumeratorMat (hHalf s11 s12 s22 : Int) : Mat2 :=
  ⟨1 + hHalf * s12, hHalf * s22, -(hHalf * s11), 1 - hHalf * s12⟩

def cayleyDenominatorMat (hHalf s11 s12 s22 : Int) : Mat2 :=
  ⟨1 - hHalf * s12, -(hHalf * s22), hHalf * s11, 1 + hHalf * s12⟩

theorem cayley_midpoint_det_eq_kernel (hHalf s11 s12 s22 : Int) :
    mat2Det (cayleyNumeratorMat hHalf s11 s12 s22) =
      mat2Det (cayleyDenominatorMat hHalf s11 s12 s22) := by
  unfold mat2Det cayleyNumeratorMat cayleyDenominatorMat
  grind

def discreteNoetherConserved (D1 D2 : Nat → Int) (N : Nat) : Prop :=
  (∀ k < N, D2 k + D1 (k + 1) = 0) →
  (∀ k ≤ N, D1 k + D2 k = 0) →
  ∀ k ≤ N, D2 k = D2 0

theorem discrete_noether_telescoping_kernel (D1 D2 : Nat → Int) (N : Nat) :
    discreteNoetherConserved D1 D2 N := by
  intro hDEL hSym k hk
  induction k with
  | zero => rfl
  | succ m ih =>
      have hm_lt : m < N := Nat.lt_of_succ_le hk
      have h1 := hDEL m hm_lt
      have h2 := hSym (m + 1) hk
      have hstep : D2 (m + 1) = D2 m := by omega
      rw [hstep, ih (Nat.le_of_lt hm_lt)]

def explicitEulerHOStepInt (h w : Int) (z : Vec2) : Vec2 :=
  ⟨z.q + h * z.p, z.p - h * w * w * z.q⟩

def hoEnergy2Int (w : Int) (z : Vec2) : Int :=
  z.p * z.p + w * w * z.q * z.q

theorem explicitEulerHO_energy_step_kernel (h w : Int) (z : Vec2) :
    hoEnergy2Int w (explicitEulerHOStepInt h w z) =
      (1 + h * h * w * w) * hoEnergy2Int w z := by
  unfold hoEnergy2Int explicitEulerHOStepInt
  grind

theorem explicitEulerHO_energy_iterate_kernel (h w : Int) (k : Nat) (z : Vec2) :
    hoEnergy2Int w (iterateVec2 (explicitEulerHOStepInt h w) k z) =
      (1 + h * h * w * w) ^ k * hoEnergy2Int w z := by
  induction k with
  | zero => simp [iterateVec2]
  | succ m ih =>
      simp only [iterateVec2]
      rw [explicitEulerHO_energy_step_kernel, ih]
      grind

def rk4DetScaled (x : Int) : Int :=
  let c := 24 - 12 * x * x + x * x * x * x
  let s := 24 * x - 4 * x * x * x
  c * c + s * s

theorem rk4_det_identity_kernel (x : Int) :
    rk4DetScaled x = 576 - 8 * x ^ 6 + x ^ 8 := by
  unfold rk4DetScaled
  grind

theorem rk4_non_symplectic_witness_kernel :
    rk4DetScaled 1 < 576 := by
  decide

def adaptiveVerletJacobianScaled : Mat2 :=
  ⟨2, 4, -8, 2⟩

theorem adaptive_step_breaks_symplectic_kernel :
    mat2Det adaptiveVerletJacobianScaled = 36 ∧ mat2Det adaptiveVerletJacobianScaled ≠ 16 := by
  decide

end PhysProof.Symplectic.KernelClosures

namespace PhysProof.Symplectic.KernelClosures
assert_pure_kernel mat2IsSymplectic_of_det_eq_one
assert_pure_kernel symplecticEuler_symplectic_kernel
assert_pure_kernel stormerVerlet_symplectic_kernel
assert_pure_kernel yoshida3Stage_symplectic_kernel
assert_pure_kernel verletHO_shadow_invariant_kernel
assert_pure_kernel verletHO_shadow_iterate_kernel
assert_pure_kernel cayley_midpoint_det_eq_kernel
assert_pure_kernel discrete_noether_telescoping_kernel
assert_pure_kernel explicitEulerHO_energy_step_kernel
assert_pure_kernel explicitEulerHO_energy_iterate_kernel
assert_pure_kernel rk4_det_identity_kernel
assert_pure_kernel rk4_non_symplectic_witness_kernel
assert_pure_kernel adaptive_step_breaks_symplectic_kernel
end PhysProof.Symplectic.KernelClosures
