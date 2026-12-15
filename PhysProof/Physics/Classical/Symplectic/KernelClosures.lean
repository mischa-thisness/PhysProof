import PhysProof.Util.AssertPureKernel
import PhysProof.Util.ZeroAxiomKit

/-! Pure-Kernel Symplectic Closures — Zero-Mathlib symbolic proofs for sub-50ms in-browser nanoda_lib verification. -/

namespace PhysProof.Symplectic.KernelClosures

open PhysProof.ZeroAxiomKit

private theorem int_add4 (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [int_add_assoc, ← int_add_assoc b c d, int_add_comm b c, int_add_assoc c b d, ← int_add_assoc]

private theorem int_mul4 (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [int_mul_assoc, ← int_mul_assoc b c d, int_mul_comm b c, int_mul_assoc c b d, ← int_mul_assoc]

private theorem int_mul_sub (a b c : Int) : a * (b - c) = a * b - a * c := by
  rw [int_sub_eq_add_neg, int_mul_add, int_mul_neg, ← int_sub_eq_add_neg]

private theorem int_sub_mul (a b c : Int) : (a - b) * c = a * c - b * c := by
  rw [int_sub_eq_add_neg, int_add_mul, int_neg_mul, ← int_sub_eq_add_neg]

private theorem int_neg_sub (a b : Int) : -(a - b) = b - a := by
  rw [int_sub_eq_add_neg, int_neg_add, int_neg_neg, int_add_comm, ← int_sub_eq_add_neg]

private theorem int_neg_mul_neg (a b : Int) : -a * -b = a * b := by
  rw [int_neg_mul, int_mul_neg, int_neg_neg]

private theorem int_add_sub_add_cancel (p q r : Int) : (p + q) - (p + r) = q - r := by
  rw [int_sub_eq_add_neg, int_neg_add, int_add4, int_add_neg_cancel, int_zero_add,
      ← int_sub_eq_add_neg]

private theorem int_two_mul (a : Int) : 2 * a = a + a := by
  change (1 + 1) * a = a + a
  rw [int_add_mul, int_one_mul]

private theorem int_sq_eq_ofNat (x : Int) : x * x = Int.ofNat (x.natAbs * x.natAbs) := by
  cases x <;> rfl

private theorem int_sq_sub (x y : Int) : (x - y) * (x - y) = x * x + y * y - 2 * x * y := by
  rw [int_sub_mul, int_mul_sub, int_mul_sub, int_sub_eq_add_neg, int_sub_eq_add_neg,
      int_sub_eq_add_neg, int_neg_add, int_neg_neg, int_add_comm (-(y * x)) (y * y),
      int_add4, int_mul_comm y x, ← int_neg_add, ← int_two_mul (x * y), ← int_mul_assoc,
      ← int_sub_eq_add_neg]

private theorem int_sq_add (x y : Int) : (x + y) * (x + y) = x * x + y * y + 2 * x * y := by
  rw [int_add_mul, int_mul_add, int_mul_add, int_add_comm (y * x) (y * y),
      int_add4, int_mul_comm y x, ← int_two_mul (x * y), ← int_mul_assoc]

private theorem det2_cross (a b c d x y z w : Int) :
    (a * x + b * z) * (c * y + d * w) - (a * y + b * w) * (c * x + d * z) =
      (a * d - b * c) * (x * w - y * z) := by
  have h1 : (a * x + b * z) * (c * y + d * w) =
      (a * c * (x * y) + b * d * (z * w)) + (a * d * (x * w) + b * c * (y * z)) := by
    rw [int_add_mul, int_mul_add, int_mul_add, int_add_comm (b * z * (c * y)),
        int_add4, int_mul4 a x c y, int_mul4 b z d w, int_mul4 a x d w,
        int_mul4 b z c y, int_mul_comm z y]
  have h2 : (a * y + b * w) * (c * x + d * z) =
      (a * c * (x * y) + b * d * (z * w)) + (a * d * (y * z) + b * c * (x * w)) := by
    rw [int_add_mul, int_mul_add, int_mul_add, int_add_comm (b * w * (c * x)),
        int_add4, int_mul4 a y c x, int_mul4 b w d z, int_mul4 a y d z,
        int_mul4 b w c x, int_mul_comm y x, int_mul_comm w z, int_mul_comm w x]
  rw [h1, h2, int_add_sub_add_cancel]
  rw [int_sub_mul, int_mul_sub, int_mul_sub, int_sub_eq_add_neg, int_sub_eq_add_neg,
      int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add (b * c * (x * w)), int_neg_neg,
      int_add_comm (-(b * c * (x * w))), int_add4, ← int_neg_add]

private theorem verlet_quad_sub (p q a W : Int) :
    (p - a * q) * (p - a * q) + (W - a * a) * q * q =
      p * p + (W * q * q - 2 * a * p * q) := by
  rw [int_sq_sub, int_sub_mul, int_sub_mul, int_mul4 a q a q, ← int_mul_assoc (a * a) q q,
      int_sub_eq_add_neg, int_sub_eq_add_neg, int_add_assoc (p * p),
      int_add_assoc (p * p), int_add_comm (W * q * q) (-(a * a * q * q)),
      int_add4 (a * a * q * q) (-(2 * p * (a * q))) (-(a * a * q * q)) (W * q * q),
      int_add_neg_cancel, int_zero_add, int_add_comm (-(2 * p * (a * q))),
      ← int_sub_eq_add_neg, int_mul_assoc 2 p (a * q), ← int_mul_assoc p a q,
      int_mul_comm p a, ← int_mul_assoc 2 (a * p) q, ← int_mul_assoc 2 a p]

private theorem verlet_quad_add (p q a W : Int) :
    (p + a * q) * (p + a * q) + (W - a * a) * q * q =
      p * p + (W * q * q + 2 * a * p * q) := by
  have h := verlet_quad_sub p q (-a) W
  rw [int_neg_mul, int_sub_eq_add_neg, int_neg_neg, int_neg_mul_neg,
      int_mul_neg 2 a, int_neg_mul, int_neg_mul, int_sub_eq_add_neg (W * q * q),
      int_neg_neg] at h
  exact h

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
  rw [det2_cross M.c M.d M.a M.b u.q v.q u.p v.p,
      int_mul_comm M.c M.b, int_mul_comm M.d M.a, ← int_neg_sub (M.a * M.d),
      int_mul_comm u.q v.p, int_mul_comm v.q u.p, ← int_neg_sub (u.p * v.q),
      int_neg_mul_neg]

theorem mat2IsSymplectic_of_det_eq_one (M : Mat2) (hdet : mat2Det M = 1) :
    mat2IsSymplectic M := by
  intro u v
  rw [omega2_mat2Apply_eq_det, hdet, int_one_mul]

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
    mat2Det (mat2Mul M N) = mat2Det M * mat2Det N :=
  det2_cross M.a M.b M.c M.d N.a N.b N.c N.d

theorem driftMat_det (h tCoeff : Int) : mat2Det (driftMat h tCoeff) = 1 := by
  unfold mat2Det driftMat
  rw [int_mul_zero]
  rfl

theorem kickMat_det (h vCoeff : Int) : mat2Det (kickMat h vCoeff) = 1 := by
  unfold mat2Det kickMat
  rw [int_zero_mul]
  rfl

theorem symplecticEuler_symplectic_kernel (h tCoeff vCoeff : Int) :
    mat2IsSymplectic (symplecticEulerMat h tCoeff vCoeff) := by
  apply mat2IsSymplectic_of_det_eq_one
  unfold symplecticEulerMat
  rw [mat2Det_mul, driftMat_det, kickMat_det]
  rfl

theorem stormerVerlet_symplectic_kernel (hHalf tCoeff vCoeff : Int) :
    mat2IsSymplectic (stormerVerletMat hHalf tCoeff vCoeff) := by
  apply mat2IsSymplectic_of_det_eq_one
  unfold stormerVerletMat
  rw [mat2Det_mul, mat2Det_mul, kickMat_det, driftMat_det]
  rfl

theorem yoshida3Stage_symplectic_kernel (w1 w0 hHalf tCoeff vCoeff : Int) :
    mat2IsSymplectic (yoshida3StageMat w1 w0 hHalf tCoeff vCoeff) := by
  apply mat2IsSymplectic_of_det_eq_one
  unfold yoshida3StageMat
  have hv : ∀ c, mat2Det (stormerVerletMat c tCoeff vCoeff) = 1 := fun c => by
    unfold stormerVerletMat
    rw [mat2Det_mul, mat2Det_mul, kickMat_det, driftMat_det]
    rfl
  rw [mat2Det_mul, mat2Det_mul, hv, hv]
  rfl

def verletHOStepInt (hHalf w : Int) (z : Vec2) : Vec2 :=
  let pMid := z.p - hHalf * w * w * z.q
  let qNext := z.q + 2 * hHalf * pMid
  let pNext := pMid - hHalf * w * w * qNext
  ⟨qNext, pNext⟩

def verletHOShadowInt (hHalf w : Int) (z : Vec2) : Int :=
  z.p * z.p + w * w * (1 - hHalf * hHalf * w * w) * z.q * z.q

theorem verletHO_shadow_invariant_kernel (hHalf w : Int) (z : Vec2) :
    verletHOShadowInt hHalf w (verletHOStepInt hHalf w z) = verletHOShadowInt hHalf w z := by
  let a : Int := hHalf * w * w
  let W : Int := w * w
  let pMid : Int := z.p - a * z.q
  let qNext : Int := z.q + 2 * hHalf * pMid
  have hW : W * (1 - hHalf * hHalf * w * w) = W - a * a := by
    rw [int_mul_sub, int_mul_one, int_mul_assoc (hHalf * hHalf) w w]
    change W - W * (hHalf * hHalf * W) = W - (hHalf * w * w) * (hHalf * w * w)
    rw [int_mul_assoc hHalf w w, int_mul4 hHalf W hHalf W,
        int_mul_comm W (hHalf * hHalf * W), int_mul_assoc (hHalf * hHalf) W W]
  have hcross : ∀ r : Int, 2 * a * pMid * r = W * r * (2 * hHalf * pMid) := by
    intro r
    change 2 * (hHalf * w * w) * pMid * r = W * r * (2 * hHalf * pMid)
    rw [int_mul_assoc hHalf w w, ← int_mul_assoc 2 hHalf W, int_mul_comm (2 * hHalf) W,
        int_mul_assoc W (2 * hHalf) pMid, int_mul_assoc W (2 * hHalf * pMid) r,
        int_mul_comm (2 * hHalf * pMid) r, ← int_mul_assoc W r (2 * hHalf * pMid)]
  have hlhs :
      (pMid - a * qNext) * (pMid - a * qNext) + W * (1 - hHalf * hHalf * w * w) * qNext * qNext =
        pMid * pMid + W * z.q * qNext := by
    rw [hW, verlet_quad_sub pMid qNext a W, hcross qNext, ← int_mul_sub (W * qNext) qNext,
        show qNext - 2 * hHalf * pMid = z.q from by
          show z.q + 2 * hHalf * pMid - 2 * hHalf * pMid = z.q
          rw [int_sub_eq_add_neg, int_add_assoc, int_add_neg_cancel, int_add_zero],
        int_mul_assoc W qNext z.q, int_mul_comm qNext z.q, ← int_mul_assoc W z.q qNext]
  have hrhs :
      z.p * z.p + W * (1 - hHalf * hHalf * w * w) * z.q * z.q =
        pMid * pMid + W * z.q * qNext := by
    have hzp : z.p = pMid + a * z.q := (int_sub_add_cancel z.p (a * z.q)).symm
    rw [hzp, hW, verlet_quad_add pMid z.q a W, hcross z.q, ← int_mul_add (W * z.q) z.q]
  exact hlhs.trans hrhs.symm

def iterateVec2 (f : Vec2 → Vec2) : Nat → Vec2 → Vec2
  | 0, z => z
  | k + 1, z => f (iterateVec2 f k z)

theorem verletHO_shadow_iterate_kernel (hHalf w : Int) (k : Nat) (z : Vec2) :
    verletHOShadowInt hHalf w (iterateVec2 (verletHOStepInt hHalf w) k z) =
      verletHOShadowInt hHalf w z := by
  induction k with
  | zero => rfl
  | succ m ih =>
      change verletHOShadowInt hHalf w
        (verletHOStepInt hHalf w (iterateVec2 (verletHOStepInt hHalf w) m z)) = _
      rw [verletHO_shadow_invariant_kernel, ih]

def cayleyNumeratorMat (hHalf s11 s12 s22 : Int) : Mat2 :=
  ⟨1 + hHalf * s12, hHalf * s22, -(hHalf * s11), 1 - hHalf * s12⟩

def cayleyDenominatorMat (hHalf s11 s12 s22 : Int) : Mat2 :=
  ⟨1 - hHalf * s12, -(hHalf * s22), hHalf * s11, 1 + hHalf * s12⟩

theorem cayley_midpoint_det_eq_kernel (hHalf s11 s12 s22 : Int) :
    mat2Det (cayleyNumeratorMat hHalf s11 s12 s22) =
      mat2Det (cayleyDenominatorMat hHalf s11 s12 s22) := by
  unfold mat2Det cayleyNumeratorMat cayleyDenominatorMat
  dsimp only
  rw [int_mul_comm (1 + hHalf * s12), int_mul_neg, ← int_neg_mul]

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
      have hstep : D2 (m + 1) = D2 m :=
        (int_eq_of_add_eq_zero (by rw [int_add_comm]; exact h2)).trans
          (int_eq_of_add_eq_zero h1).symm
      rw [hstep, ih (Nat.le_of_lt hm_lt)]

def explicitEulerHOStepInt (h w : Int) (z : Vec2) : Vec2 :=
  ⟨z.q + h * z.p, z.p - h * w * w * z.q⟩

def hoEnergy2Int (w : Int) (z : Vec2) : Int :=
  z.p * z.p + w * w * z.q * z.q

theorem explicitEulerHO_energy_step_kernel (h w : Int) (z : Vec2) :
    hoEnergy2Int w (explicitEulerHOStepInt h w z) =
      (1 + h * h * w * w) * hoEnergy2Int w z := by
  let W : Int := w * w
  let p : Int := z.p
  let q : Int := z.q
  change (p - h * w * w * q) * (p - h * w * w * q) + W * (q + h * p) * (q + h * p) =
    (1 + h * h * w * w) * (p * p + W * q * q)
  have ha : h * w * w * q = h * W * q := by rw [int_mul_assoc h w w]
  have h1 : (p - h * W * q) * (p - h * W * q) =
      (p * p + (h * h * W) * (W * q * q)) - 2 * h * W * p * q := by
    rw [int_sq_sub, int_mul4 (h * W) q (h * W) q, int_mul4 h W h W,
        ← int_mul_assoc (h * h) W W, int_mul_assoc (h * h * W) W (q * q),
        ← int_mul_assoc W q q, int_mul_assoc 2 p (h * W * q),
        ← int_mul_assoc p (h * W) q, int_mul_comm p (h * W),
        ← int_mul_assoc 2 (h * W * p) q, ← int_mul_assoc 2 (h * W) p,
        ← int_mul_assoc 2 h W]
  have h2 : W * (q + h * p) * (q + h * p) =
      (W * q * q + (h * h * W) * (p * p)) + 2 * h * W * p * q := by
    rw [int_mul_assoc W (q + h * p) (q + h * p), int_sq_add, int_mul_add, int_mul_add,
        ← int_mul_assoc W q q, int_mul4 h p h p, ← int_mul_assoc W (h * h) (p * p),
        int_mul_comm W (h * h), ← int_mul_assoc W (2 * q) (h * p),
        int_mul_comm W (2 * q), int_mul_assoc 2 q W, int_mul_comm q W,
        ← int_mul_assoc 2 W q, int_mul_assoc (2 * W) q (h * p),
        int_mul_comm q (h * p), ← int_mul_assoc (2 * W) (h * p) q,
        int_mul_assoc 2 W (h * p), ← int_mul_assoc W h p, int_mul_comm W h,
        ← int_mul_assoc 2 (h * W) p, ← int_mul_assoc 2 h W]
  have hcancel : ∀ A B C : Int, (A - C) + (B + C) = A + B := by
    intro A B C
    rw [int_sub_eq_add_neg, int_add4, int_neg_add_cancel, int_add_zero]
  rw [ha, h1, h2, hcancel, int_add4, int_add_comm (p * p) (W * q * q),
      int_add_comm ((h * h * W) * (W * q * q)) ((h * h * W) * (p * p)),
      int_add_comm (W * q * q) (p * p),
      ← int_mul_add (h * h * W) (p * p) (W * q * q),
      int_mul_assoc (h * h) w w,
      int_add_mul 1 (h * h * W) (p * p + W * q * q), int_one_mul]

theorem explicitEulerHO_energy_iterate_kernel (h w : Int) (k : Nat) (z : Vec2) :
    hoEnergy2Int w (iterateVec2 (explicitEulerHOStepInt h w) k z) =
      (1 + h * h * w * w) ^ k * hoEnergy2Int w z := by
  have hr : 1 + h * h * w * w = Int.ofNat (1 + h.natAbs * h.natAbs * (w.natAbs * w.natAbs)) := by
    rw [int_mul_assoc (h * h) w w, int_sq_eq_ofNat h, int_sq_eq_ofNat w]
    rfl
  induction k with
  | zero =>
      change hoEnergy2Int w z = (1 + h * h * w * w) ^ 0 * hoEnergy2Int w z
      rw [hr]
      exact (int_one_mul _).symm
  | succ m ih =>
      change hoEnergy2Int w
        (explicitEulerHOStepInt h w (iterateVec2 (explicitEulerHOStepInt h w) m z)) = _
      rw [explicitEulerHO_energy_step_kernel, ih, ← int_mul_assoc,
          int_mul_comm (1 + h * h * w * w), hr]
      rfl

def rk4DetScaled (x : Int) : Int :=
  let c := 24 - 12 * x * x + x * x * x * x
  let s := 24 * x - 4 * x * x * x
  c * c + s * s

private theorem rk4_poly_u (u : Int) :
    ((24 - 12 * u) + u * u) * ((24 - 12 * u) + u * u) +
      u * ((24 - 4 * u) * (24 - 4 * u)) =
    576 - 8 * (u * u * u) + u * u * u * u := by
  let u2 : Int := u * u
  let u3 : Int := u * u * u
  let u4 : Int := u * u * u * u
  have hu2_sq : u2 * u2 = u4 := by
    change (u * u) * (u * u) = u * u * u * u
    rw [← int_mul_assoc (u * u) u u]
  have hu_u2 : u * u2 = u3 := by
    change u * (u * u) = u * u * u
    rw [← int_mul_assoc]
  have hc1 : (24 - 12 * u) * (24 - 12 * u) = 576 + 144 * u2 - 576 * u := by
    rw [int_sq_sub, int_mul4 12 u 12 u, int_mul_assoc 2 24, ← int_mul_assoc 24 12 u,
        ← int_mul_assoc 2 (24 * 12) u]
    rfl
  have hc2 : 2 * (24 - 12 * u) * u2 = 48 * u2 - 24 * u3 := by
    rw [int_mul_sub, int_sub_mul, ← int_mul_assoc 2 12 u, int_mul_assoc (2 * 12) u u2, hu_u2]
    rfl
  have hs : u * ((24 - 4 * u) * (24 - 4 * u)) = 576 * u + 16 * u3 - 192 * u2 := by
    rw [int_sq_sub, int_mul4 4 u 4 u, int_mul_assoc 2 24, ← int_mul_assoc 24 4 u,
        ← int_mul_assoc 2 (24 * 4) u, int_mul_sub, int_mul_add, int_mul_comm u (24 * 24),
        ← int_mul_assoc u (4 * 4) u2, int_mul_comm u (4 * 4), int_mul_assoc (4 * 4) u u2, hu_u2,
        ← int_mul_assoc u (2 * (24 * 4)) u, int_mul_comm u (2 * (24 * 4)),
        int_mul_assoc (2 * (24 * 4)) u u]
    rfl
  have hcomb :
      (576 + 144 * u2 - 576 * u) + u4 + (48 * u2 - 24 * u3) + (576 * u + 16 * u3 - 192 * u2) =
        576 - 8 * u3 + u4 := by
    have hstep1 : (576 + 144 * u2 - 576 * u) + u4 + (48 * u2 - 24 * u3) =
        (576 + u4) + (192 * u2 + -(576 * u) + -(24 * u3)) := by
      rw [int_sub_eq_add_neg, int_sub_eq_add_neg,
          int_add_comm (576 + 144 * u2 + -(576 * u)) u4,
          ← int_add_assoc u4 (576 + 144 * u2) (-(576 * u)),
          ← int_add_assoc u4 576 (144 * u2), int_add_comm u4 576,
          int_add_assoc (576 + u4) (144 * u2) (-(576 * u)),
          int_add_assoc (576 + u4) (144 * u2 + -(576 * u)) (48 * u2 + -(24 * u3)),
          int_add4 (144 * u2) (-(576 * u)) (48 * u2) (-(24 * u3)),
          ← int_add_mul 144 48 u2, ← int_add_assoc ((144 + 48) * u2)]
      rfl
    rw [hstep1, int_sub_eq_add_neg (576 * u + 16 * u3),
        int_add_assoc (576 + u4),
        int_add_assoc (192 * u2) (-(576 * u)) (-(24 * u3)),
        int_add_assoc (576 * u) (16 * u3) (-(192 * u2)),
        int_add_comm (576 * u) (16 * u3 + -(192 * u2)),
        int_add_comm (16 * u3) (-(192 * u2)),
        int_add_assoc (-(192 * u2)) (16 * u3) (576 * u),
        int_add4 (192 * u2) (-(576 * u) + -(24 * u3)) (-(192 * u2)) (16 * u3 + 576 * u),
        int_add_neg_cancel, int_zero_add,
        int_add_comm (16 * u3) (576 * u),
        int_add4 (-(576 * u)) (-(24 * u3)) (576 * u) (16 * u3),
        int_neg_add_cancel, int_zero_add,
        ← int_neg_mul 24 u3, ← int_add_mul (-24) 16 u3,
        show (-24 + 16 : Int) * u3 = -(8 * u3) from by
          rw [show (-24 + 16 : Int) = -8 from rfl, int_neg_mul],
        int_add_assoc 576 u4 (-(8 * u3)), int_add_comm u4 (-(8 * u3)),
        ← int_add_assoc 576 (-(8 * u3)) u4, ← int_sub_eq_add_neg]
  change ((24 - 12 * u) + u2) * ((24 - 12 * u) + u2) + u * ((24 - 4 * u) * (24 - 4 * u)) =
    576 - 8 * u3 + u4
  rw [int_sq_add (24 - 12 * u) u2, hc1, hu2_sq, hc2, hs]
  exact hcomb

theorem rk4_det_identity_kernel (x : Int) :
    rk4DetScaled x = 576 - 8 * x ^ 6 + x ^ 8 := by
  let u : Int := x * x
  change (24 - 12 * x * x + x * x * x * x) * (24 - 12 * x * x + x * x * x * x) +
      (24 * x - 4 * x * x * x) * (24 * x - 4 * x * x * x) =
    576 - 8 * x ^ 6 + x ^ 8
  have hx4 : x * x * x * x = u * u := by rw [int_mul_assoc (x * x) x x]
  have hc : 24 - 12 * x * x + x * x * x * x = (24 - 12 * u) + u * u := by
    rw [int_mul_assoc 12 x x, hx4]
  have hs : 24 * x - 4 * x * x * x = x * (24 - 4 * u) := by
    rw [int_mul_assoc 4 x x, int_mul_sub, int_mul_comm x 24, int_mul_comm x (4 * u)]
  have hs2 : (24 * x - 4 * x * x * x) * (24 * x - 4 * x * x * x) =
      u * ((24 - 4 * u) * (24 - 4 * u)) := by
    rw [hs, int_mul4 x (24 - 4 * u) x (24 - 4 * u)]
  have hp6 : x ^ 6 = u * u * u := by
    have hnat : ∀ m : Nat, m ^ 6 = m * m * (m * m) * (m * m) := fun m => by
      change 1 * m * m * m * m * m * m = m * m * (m * m) * (m * m)
      rw [Nat.one_mul, nat_mul_assoc (m * m) m m, nat_mul_assoc (m * m * (m * m)) m m]
    cases x with
    | ofNat m => exact congrArg Int.ofNat (hnat m)
    | negSucc k => exact congrArg Int.ofNat (hnat (k + 1))
  have hp8 : x ^ 8 = u * u * u * u := by
    have hnat : ∀ m : Nat, m ^ 8 = m * m * (m * m) * (m * m) * (m * m) := fun m => by
      change 1 * m * m * m * m * m * m * m * m = m * m * (m * m) * (m * m) * (m * m)
      rw [Nat.one_mul, nat_mul_assoc (m * m) m m, nat_mul_assoc (m * m * (m * m)) m m,
          nat_mul_assoc (m * m * (m * m) * (m * m)) m m]
    cases x with
    | ofNat m => exact congrArg Int.ofNat (hnat m)
    | negSucc k => exact congrArg Int.ofNat (hnat (k + 1))
  rw [hc, hs2, hp6, hp8]
  exact rk4_poly_u u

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
assert_zero_axioms mat2IsSymplectic_of_det_eq_one
assert_zero_axioms symplecticEuler_symplectic_kernel
assert_zero_axioms stormerVerlet_symplectic_kernel
assert_zero_axioms yoshida3Stage_symplectic_kernel
assert_zero_axioms verletHO_shadow_invariant_kernel
assert_zero_axioms verletHO_shadow_iterate_kernel
assert_zero_axioms cayley_midpoint_det_eq_kernel
assert_zero_axioms discrete_noether_telescoping_kernel
assert_zero_axioms explicitEulerHO_energy_step_kernel
assert_zero_axioms explicitEulerHO_energy_iterate_kernel
assert_zero_axioms rk4_det_identity_kernel
assert_zero_axioms rk4_non_symplectic_witness_kernel
assert_zero_axioms adaptive_step_breaks_symplectic_kernel
end PhysProof.Symplectic.KernelClosures
