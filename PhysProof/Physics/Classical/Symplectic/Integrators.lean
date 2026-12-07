import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PhysProof.Physics.Classical.Symplectic.Basic
import PhysProof.Util.AssertPureKernel

/-! Symplectic Integrators — Canonical symplecticity for Euler, Verlet, Yoshida, and Midpoint. -/

namespace PhysProof.Symplectic

open scoped Matrix

def symplecticEulerA {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    (h : ℝ) (Tgrad Vgrad : Q → Q) : Q × Q → Q × Q :=
  driftMap h Tgrad ∘ kickMap h Vgrad

def symplecticEulerB {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    (h : ℝ) (Tgrad Vgrad : Q → Q) : Q × Q → Q × Q :=
  kickMap h Vgrad ∘ driftMap h Tgrad

noncomputable def stormerVerlet {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    (h : ℝ) (Tgrad Vgrad : Q → Q) : Q × Q → Q × Q :=
  kickMap (h / 2) Vgrad ∘ driftMap h Tgrad ∘ kickMap (h / 2) Vgrad

noncomputable def stormerVerletPosition {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    (h : ℝ) (Tgrad Vgrad : Q → Q) : Q × Q → Q × Q :=
  driftMap (h / 2) Tgrad ∘ kickMap h Vgrad ∘ driftMap (h / 2) Tgrad

noncomputable def yoshidaW1 : ℝ :=
  1 / (2 - (2 : ℝ) ^ ((1 : ℝ) / 3))

noncomputable def yoshidaW0 : ℝ :=
  -((2 : ℝ) ^ ((1 : ℝ) / 3)) / (2 - (2 : ℝ) ^ ((1 : ℝ) / 3))

noncomputable def yoshida4 {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    (h : ℝ) (Tgrad Vgrad : Q → Q) : Q × Q → Q × Q :=
  stormerVerlet (yoshidaW1 * h) Tgrad Vgrad ∘
    stormerVerlet (yoshidaW0 * h) Tgrad Vgrad ∘
    stormerVerlet (yoshidaW1 * h) Tgrad Vgrad

def momentumFlip {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] :
    Q × Q → Q × Q :=
  fun z => (z.1, -z.2)

theorem cbrt_two_cube : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem two_sub_cbrt_two_ne_zero : (2 : ℝ) - (2 : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := by
  intro h
  have h1 : (2 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by linarith
  have h2 : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 2 ^ 3 := congrArg (· ^ 3) h1
  rw [cbrt_two_cube] at h2
  norm_num at h2

theorem yoshida_order1 : 2 * yoshidaW1 + yoshidaW0 = 1 := by
  unfold yoshidaW1 yoshidaW0
  have hd : (2 : ℝ) - (2 : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := two_sub_cbrt_two_ne_zero
  field_simp [hd]
  ring

theorem yoshida_order3 : 2 * yoshidaW1 ^ 3 + yoshidaW0 ^ 3 = 0 := by
  unfold yoshidaW1 yoshidaW0
  have hd : (2 : ℝ) - (2 : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := two_sub_cbrt_two_ne_zero
  have hc : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 2 := cbrt_two_cube
  field_simp [hd]
  nlinarith [hc]

theorem symplecticEulerA_isSymplectic {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (h : ℝ) {Tgrad Vgrad : Q → Q}
    (hT : HasSymmetricJacobian Tgrad) (hV : HasSymmetricJacobian Vgrad) :
    IsSymplecticMap (symplecticEulerA h Tgrad Vgrad) :=
  isSymplecticMap_comp (driftMap_isSymplectic h hT) (kickMap_isSymplectic h hV)

theorem symplecticEulerB_isSymplectic {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (h : ℝ) {Tgrad Vgrad : Q → Q}
    (hT : HasSymmetricJacobian Tgrad) (hV : HasSymmetricJacobian Vgrad) :
    IsSymplecticMap (symplecticEulerB h Tgrad Vgrad) :=
  isSymplecticMap_comp (kickMap_isSymplectic h hV) (driftMap_isSymplectic h hT)

theorem stormerVerlet_isSymplectic {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (h : ℝ) {Tgrad Vgrad : Q → Q}
    (hT : HasSymmetricJacobian Tgrad) (hV : HasSymmetricJacobian Vgrad) :
    IsSymplecticMap (stormerVerlet h Tgrad Vgrad) :=
  isSymplecticMap_comp (kickMap_isSymplectic (h / 2) hV)
    (isSymplecticMap_comp (driftMap_isSymplectic h hT)
      (kickMap_isSymplectic (h / 2) hV))

theorem stormerVerletPosition_isSymplectic {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (h : ℝ) {Tgrad Vgrad : Q → Q}
    (hT : HasSymmetricJacobian Tgrad) (hV : HasSymmetricJacobian Vgrad) :
    IsSymplecticMap (stormerVerletPosition h Tgrad Vgrad) :=
  isSymplecticMap_comp (driftMap_isSymplectic (h / 2) hT)
    (isSymplecticMap_comp (kickMap_isSymplectic h hV)
      (driftMap_isSymplectic (h / 2) hT))

theorem stormerVerlet_contDiff_isSymplectic {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] [CompleteSpace Q] (h : ℝ) (T V : Q → ℝ)
    (hT : ContDiff ℝ 2 T) (hV : ContDiff ℝ 2 V) :
    IsSymplecticMap (stormerVerlet h (rieszGrad T) (rieszGrad V)) :=
  stormerVerlet_isSymplectic h (hasSymmetricJacobian_rieszGrad T hT)
    (hasSymmetricJacobian_rieszGrad V hV)

theorem yoshida4_isSymplectic {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (h : ℝ) {Tgrad Vgrad : Q → Q}
    (hT : HasSymmetricJacobian Tgrad) (hV : HasSymmetricJacobian Vgrad) :
    IsSymplecticMap (yoshida4 h Tgrad Vgrad) :=
  isSymplecticMap_comp (stormerVerlet_isSymplectic (yoshidaW1 * h) hT hV)
    (isSymplecticMap_comp (stormerVerlet_isSymplectic (yoshidaW0 * h) hT hV)
      (stormerVerlet_isSymplectic (yoshidaW1 * h) hT hV))

theorem yoshida4_contDiff_isSymplectic {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] [CompleteSpace Q] (h : ℝ) (T V : Q → ℝ)
    (hT : ContDiff ℝ 2 T) (hV : ContDiff ℝ 2 V) :
    IsSymplecticMap (yoshida4 h (rieszGrad T) (rieszGrad V)) :=
  yoshida4_isSymplectic h (hasSymmetricJacobian_rieszGrad T hT)
    (hasSymmetricJacobian_rieszGrad V hV)

theorem stormerVerlet_symm_inv {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (h : ℝ) (Tgrad Vgrad : Q → Q) (z : Q × Q) :
    stormerVerlet (-h) Tgrad Vgrad (stormerVerlet h Tgrad Vgrad z) = z := by
  rcases z with ⟨q, p⟩
  simp only [stormerVerlet, Function.comp_apply, kickMap, driftMap]
  ext
  · simp [neg_div, neg_smul, sub_neg_eq_add]
  · simp [neg_div, neg_smul, sub_neg_eq_add]

theorem stormerVerlet_timeReversible {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (h : ℝ) (Tgrad Vgrad : Q → Q)
    (hodd : ∀ p : Q, Tgrad (-p) = -Tgrad p) (z : Q × Q) :
    momentumFlip (stormerVerlet h Tgrad Vgrad
      (momentumFlip (stormerVerlet h Tgrad Vgrad z))) = z := by
  rcases z with ⟨q, p⟩
  simp only [stormerVerlet, momentumFlip, Function.comp_apply, kickMap, driftMap]
  have h2 : -(p - (h / 2) • Vgrad q - (h / 2) • Vgrad (q + h • Tgrad (p - (h / 2) • Vgrad q)))
      - (h / 2) • Vgrad (q + h • Tgrad (p - (h / 2) • Vgrad q)) =
      -(p - (h / 2) • Vgrad q) := by abel
  rw [h2, hodd]
  have hq : q + h • Tgrad (p - (h / 2) • Vgrad q) + h • -Tgrad (p - (h / 2) • Vgrad q) = q := by
    rw [smul_neg]; abel
  rw [hq]
  ext
  · rfl
  · simp only [neg_sub]
    abel

def IsInfinitesimalSymplecticCLM {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (A : (Q × Q) →L[ℝ] (Q × Q)) : Prop :=
  ∀ u v : Q × Q,
    canonicalSymplecticForm (A u) v + canonicalSymplecticForm u (A v) = 0

def IsHamiltonianVectorFieldAt {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (X : Q × Q → Q × Q) (z : Q × Q) : Prop :=
  DifferentiableAt ℝ X z ∧ IsInfinitesimalSymplecticCLM (fderiv ℝ X z)

def IsImplicitMidpointStep {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (h : ℝ) (X Φ : Q × Q → Q × Q) : Prop :=
  ∀ z : Q × Q, Φ z - z = h • X ((1 / 2 : ℝ) • (z + Φ z))

theorem implicitMidpoint_isSymplecticAt {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (h : ℝ) {X Φ : Q × Q → Q × Q} (z : Q × Q)
    (hstep : IsImplicitMidpointStep h X Φ)
    (hΦ : DifferentiableAt ℝ Φ z)
    (hX : IsHamiltonianVectorFieldAt X ((1 / 2 : ℝ) • (z + Φ z))) :
    IsSymplecticAt Φ z := by
  refine ⟨hΦ, ?_⟩
  set DΦ : (Q × Q) →L[ℝ] (Q × Q) := fderiv ℝ Φ z
  set DX : (Q × Q) →L[ℝ] (Q × Q) := fderiv ℝ X ((1 / 2 : ℝ) • (z + Φ z))
  have hlhs : HasFDerivAt (fun w => Φ w - w)
      (DΦ - ContinuousLinearMap.id ℝ (Q × Q)) z :=
    hΦ.hasFDerivAt.sub (hasFDerivAt_id z)
  have hmid : HasFDerivAt (fun w => (1 / 2 : ℝ) • (w + Φ w))
      ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (Q × Q) + DΦ)) z :=
    ((hasFDerivAt_id z).add hΦ.hasFDerivAt).const_smul (1 / 2 : ℝ)
  have hrhs : HasFDerivAt (fun w => h • X ((1 / 2 : ℝ) • (w + Φ w)))
      (h • (DX.comp ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (Q × Q) + DΦ)))) z :=
    (hX.1.hasFDerivAt.comp z hmid).const_smul h
  have heq_fn : (fun w => Φ w - w) = (fun w => h • X ((1 / 2 : ℝ) • (w + Φ w))) :=
    funext hstep
  have hDeq : DΦ - ContinuousLinearMap.id ℝ (Q × Q) =
      h • (DX.comp ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (Q × Q) + DΦ))) := by
    rw [heq_fn] at hlhs
    exact hlhs.unique hrhs
  have hrel : ∀ w : Q × Q, DΦ w - w = (h / 2) • DX (DΦ w + w) := by
    intro w
    have hw := congrArg (fun L : (Q × Q) →L[ℝ] (Q × Q) => L w) hDeq
    simp only [sub_apply, ContinuousLinearMap.id_apply,
      smul_apply, ContinuousLinearMap.comp_apply,
      add_apply, map_smul, smul_smul] at hw
    rw [hw, add_comm (DΦ w) w]
    congr 1
    ring
  intro u v
  have hpol := canonicalSymplecticForm_polarization (DΦ u) u (DΦ v) v
  rw [hrel u, hrel v, canonicalSymplecticForm_smul_left, canonicalSymplecticForm_smul_right] at hpol
  have hinf := hX.2 (DΦ u + u) (DΦ v + v)
  have hzero : 2 * (canonicalSymplecticForm (DΦ u) (DΦ v) - canonicalSymplecticForm u v) = 0 := by
    rw [hpol]
    have : (h / 2) * canonicalSymplecticForm (DX (DΦ u + u)) (DΦ v + v) +
        (h / 2) * canonicalSymplecticForm (DΦ u + u) (DX (DΦ v + v)) =
        (h / 2) * (canonicalSymplecticForm (DX (DΦ u + u)) (DΦ v + v) +
          canonicalSymplecticForm (DΦ u + u) (DX (DΦ v + v))) := by ring
    rw [this, hinf, mul_zero]
  linarith

def IsInfinitesimalSymplecticMatrix {n : ℕ}
    (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) : Prop :=
  Aᵀ * canonicalJ n + canonicalJ n * A = 0

theorem hamiltonianMatrix_isInfinitesimalSymplectic {n : ℕ}
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (hS : Sᵀ = S) :
    IsInfinitesimalSymplecticMatrix (canonicalJ n * S) := by
  unfold IsInfinitesimalSymplecticMatrix
  rw [Matrix.transpose_mul, hS, canonicalJ_transpose, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_assoc, canonicalJ_sq, Matrix.mul_neg, Matrix.mul_one, neg_neg,
    ← Matrix.mul_assoc (canonicalJ n), canonicalJ_sq, Matrix.neg_mul, Matrix.one_mul]
  exact add_neg_cancel S

private theorem cayley_matrix_symplectic_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (J A Pinv : Matrix ι ι ℝ)
    (hA : Aᵀ * J + J * A = 0)
    (hP_left : Pinv * (1 - c • A) = 1)
    (hP_right : (1 - c • A) * Pinv = 1) :
    (Pinv * (1 + c • A))ᵀ * J * (Pinv * (1 + c • A)) = J := by
  have hPQ : (1 - c • A) * (1 + c • A) = (1 + c • A) * (1 - c • A) := by
    rw [sub_mul, mul_add, mul_add, add_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul]
    abel
  have hcomm : Pinv * (1 + c • A) = (1 + c • A) * Pinv := by
    calc Pinv * (1 + c • A)
        = Pinv * (1 + c • A) * 1 := (mul_one _).symm
      _ = Pinv * (1 + c • A) * ((1 - c • A) * Pinv) := by rw [hP_right]
      _ = Pinv * ((1 + c • A) * (1 - c • A)) * Pinv := by simp only [mul_assoc]
      _ = Pinv * ((1 - c • A) * (1 + c • A)) * Pinv := by rw [hPQ]
      _ = (Pinv * (1 - c • A)) * (1 + c • A) * Pinv := by simp only [mul_assoc]
      _ = 1 * (1 + c • A) * Pinv := by rw [hP_left]
      _ = (1 + c • A) * Pinv := by rw [one_mul]
  have hAtJ : Aᵀ * J = -(J * A) := eq_neg_of_add_eq_zero_left hA
  have hP_exp : (1 - c • A)ᵀ * J * (1 - c • A) = J + (c * c) • (Aᵀ * J * A) := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
      sub_mul, one_mul, Matrix.smul_mul, sub_mul, mul_sub, mul_sub, mul_one, mul_one,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hAtJ, smul_neg]
    abel
  have hQ_exp : (1 + c • A)ᵀ * J * (1 + c • A) = J + (c * c) • (Aᵀ * J * A) := by
    rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
      add_mul, one_mul, Matrix.smul_mul, add_mul, mul_add, mul_add, mul_one, mul_one,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hAtJ, smul_neg]
    abel
  have hQP : (1 + c • A)ᵀ * J * (1 + c • A) = (1 - c • A)ᵀ * J * (1 - c • A) := by
    rw [hQ_exp, hP_exp]
  rw [hcomm, Matrix.transpose_mul]
  calc Pinvᵀ * (1 + c • A)ᵀ * J * ((1 + c • A) * Pinv)
      = Pinvᵀ * ((1 + c • A)ᵀ * J * (1 + c • A)) * Pinv := by simp only [mul_assoc]
    _ = Pinvᵀ * ((1 - c • A)ᵀ * J * (1 - c • A)) * Pinv := by rw [hQP]
    _ = (Pinvᵀ * (1 - c • A)ᵀ) * J * ((1 - c • A) * Pinv) := by simp only [mul_assoc]
    _ = ((1 - c • A) * Pinv)ᵀ * J * ((1 - c • A) * Pinv) := by rw [Matrix.transpose_mul]
    _ = (1 : Matrix ι ι ℝ)ᵀ * J * 1 := by rw [hP_right]
    _ = J := by simp

theorem cayley_transform_isSymplectic {n : ℕ} (h : ℝ)
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hA : IsInfinitesimalSymplecticMatrix A)
    {Pinv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hP_left : Pinv * (1 - (h / 2) • A) = 1)
    (hP_right : (1 - (h / 2) • A) * Pinv = 1) :
    IsSymplecticMatrix (Pinv * (1 + (h / 2) • A)) :=
  cayley_matrix_symplectic_aux (h / 2) (canonicalJ n) A Pinv hA hP_left hP_right

end PhysProof.Symplectic

namespace PhysProof.Symplectic
assert_pure_kernel cbrt_two_cube
assert_pure_kernel two_sub_cbrt_two_ne_zero
assert_pure_kernel yoshida_order1
assert_pure_kernel yoshida_order3
assert_pure_kernel symplecticEulerA_isSymplectic
assert_pure_kernel symplecticEulerB_isSymplectic
assert_pure_kernel stormerVerlet_isSymplectic
assert_pure_kernel stormerVerletPosition_isSymplectic
assert_pure_kernel stormerVerlet_contDiff_isSymplectic
assert_pure_kernel yoshida4_isSymplectic
assert_pure_kernel yoshida4_contDiff_isSymplectic
assert_pure_kernel stormerVerlet_symm_inv
assert_pure_kernel stormerVerlet_timeReversible
assert_pure_kernel implicitMidpoint_isSymplecticAt
assert_pure_kernel hamiltonianMatrix_isInfinitesimalSymplectic
assert_pure_kernel cayley_transform_isSymplectic
end PhysProof.Symplectic
