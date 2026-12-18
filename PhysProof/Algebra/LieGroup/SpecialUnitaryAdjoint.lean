import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RepresentationTheory.Basic
import PhysProof.Algebra.LieGroup.MatrixLieGroup
import PhysProof.Util.AssertPureKernel

/-! The adjoint representation of SU(n) on su(n) — Establishes that for `g` in the in-house special unitary group `SpecialUnitaryGroup n` and `X` in the in-house Lie algebra. -/

noncomputable section

namespace PhysProof.SpecialUnitaryAdjoint

open Matrix
open PhysProof.SpecialUnitaryGroup (LieAlg expMap killingForm)

variable {n : ℕ}

@[simp] theorem one_val : (1 : SpecialUnitaryGroup n).val = 1 := rfl

@[simp] theorem mul_val (g h : SpecialUnitaryGroup n) : (g * h).val = g.val * h.val := rfl

@[simp] theorem inv_val (g : SpecialUnitaryGroup n) : (g⁻¹).val = g.valᴴ := rfl

theorem val_mul_conjTranspose (g : SpecialUnitaryGroup n) : g.val * g.valᴴ = 1 := g.prop.1

theorem conjTranspose_mul_val (g : SpecialUnitaryGroup n) : g.valᴴ * g.val = 1 :=
  mul_eq_one_comm.mp g.prop.1

theorem lieAlg_ext {X Y : LieAlg n} (h : X.val = Y.val) : X = Y := Subtype.ext h

theorem Ad_mem (g : SpecialUnitaryGroup n) {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : Mᴴ = -M ∧ M.trace = 0) :
    (g.val * M * g.valᴴ)ᴴ = -(g.val * M * g.valᴴ) ∧ (g.val * M * g.valᴴ).trace = 0 := by
  refine ⟨?_, ?_⟩
  · rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hM.1]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, conjTranspose_mul_val, Matrix.one_mul, hM.2]

def Ad (g : SpecialUnitaryGroup n) (X : LieAlg n) : LieAlg n :=
  ⟨g.val * X.val * g.valᴴ, Ad_mem g X.prop⟩

@[simp] theorem Ad_val (g : SpecialUnitaryGroup n) (X : LieAlg n) :
    (Ad g X).val = g.val * X.val * g.valᴴ := rfl

theorem Ad_one (X : LieAlg n) : Ad 1 X = X := by
  apply lieAlg_ext; simp

theorem Ad_mul (g h : SpecialUnitaryGroup n) (X : LieAlg n) :
    Ad (g * h) X = Ad g (Ad h X) := by
  apply lieAlg_ext; simp [conjTranspose_mul, Matrix.mul_assoc]

theorem Ad_inv_val (g : SpecialUnitaryGroup n) (X : LieAlg n) :
    (Ad g⁻¹ X).val = g.valᴴ * X.val * g.val := by
  simp

theorem Ad_inv_Ad (g : SpecialUnitaryGroup n) (X : LieAlg n) : Ad g⁻¹ (Ad g X) = X := by
  rw [← Ad_mul, inv_mul_cancel, Ad_one]

theorem Ad_Ad_inv (g : SpecialUnitaryGroup n) (X : LieAlg n) : Ad g (Ad g⁻¹ X) = X := by
  rw [← Ad_mul, mul_inv_cancel, Ad_one]

theorem Ad_bijective (g : SpecialUnitaryGroup n) : Function.Bijective (Ad g) :=
  ⟨Function.LeftInverse.injective (Ad_inv_Ad g), Function.RightInverse.surjective (Ad_Ad_inv g)⟩

def AdPerm (n : ℕ) : SpecialUnitaryGroup n →* Equiv.Perm (LieAlg n) where
  toFun g := ⟨Ad g, Ad g⁻¹, Ad_inv_Ad g, Ad_Ad_inv g⟩
  map_one' := Equiv.ext Ad_one
  map_mul' g h := Equiv.ext (Ad_mul g h)

@[simp] theorem AdPerm_apply (g : SpecialUnitaryGroup n) (X : LieAlg n) :
    AdPerm n g X = Ad g X := rfl

theorem Ad_inv (g : SpecialUnitaryGroup n) :
    (AdPerm n g⁻¹ : LieAlg n → LieAlg n) = (AdPerm n g).symm := by
  rw [map_inv]; rfl

def suSubmodule (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {X | Xᴴ = -X ∧ X.trace = 0}
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' := fun ha hb =>
    ⟨by rw [conjTranspose_add, ha.1, hb.1, neg_add], by rw [trace_add, ha.2, hb.2, add_zero]⟩
  smul_mem' := fun r X hX =>
    ⟨by simp [conjTranspose_smul, hX.1, smul_neg], by rw [trace_smul, hX.2, smul_zero]⟩

theorem mem_suSubmodule {M : Matrix (Fin n) (Fin n) ℂ} :
    M ∈ suSubmodule n ↔ Mᴴ = -M ∧ M.trace = 0 := Iff.rfl

def lieAlgEquiv (n : ℕ) : LieAlg n ≃ suSubmodule n where
  toFun X := ⟨X.val, X.prop⟩
  invFun Y := ⟨Y.val, Y.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl

def conjLinear (g : SpecialUnitaryGroup n) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ where
  toFun M := g.val * M * g.valᴴ
  map_add' M N := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' r M := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

def adRep (n : ℕ) : Representation ℝ (SpecialUnitaryGroup n) (suSubmodule n) where
  toFun g := (conjLinear g).restrict (fun _ hM => Ad_mem g hM)
  map_one' := LinearMap.ext fun M => Subtype.ext (by simp [conjLinear, LinearMap.restrict_apply])
  map_mul' g h := LinearMap.ext fun M => Subtype.ext (by
    simp [conjLinear, LinearMap.restrict_apply, conjTranspose_mul, Matrix.mul_assoc])

@[simp] theorem adRep_apply_val (g : SpecialUnitaryGroup n) (M : suSubmodule n) :
    (adRep n g M).val = g.val * M.val * g.valᴴ := rfl

theorem adRep_lieAlgEquiv (g : SpecialUnitaryGroup n) (X : LieAlg n) :
    adRep n g (lieAlgEquiv n X) = lieAlgEquiv n (Ad g X) := rfl

theorem bracket_mem (X Y : LieAlg n) :
    (X.val * Y.val - Y.val * X.val)ᴴ = -(X.val * Y.val - Y.val * X.val) ∧
      (X.val * Y.val - Y.val * X.val).trace = 0 := by
  refine ⟨?_, ?_⟩
  · rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, X.prop.1, Y.prop.1]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_sub]
  · rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

def bracket (X Y : LieAlg n) : LieAlg n := ⟨X.val * Y.val - Y.val * X.val, bracket_mem X Y⟩

@[simp] theorem bracket_val (X Y : LieAlg n) :
    (bracket X Y).val = X.val * Y.val - Y.val * X.val := rfl

def ad (X : LieAlg n) (Y : LieAlg n) : LieAlg n := bracket X Y

@[simp] theorem ad_val (X Y : LieAlg n) : (ad X Y).val = X.val * Y.val - Y.val * X.val := rfl

theorem conj_mul_conj (g : SpecialUnitaryGroup n) (A B : Matrix (Fin n) (Fin n) ℂ) :
    g.val * A * g.valᴴ * (g.val * B * g.valᴴ) = g.val * (A * B) * g.valᴴ := by
  calc g.val * A * g.valᴴ * (g.val * B * g.valᴴ)
      = g.val * A * (g.valᴴ * g.val) * B * g.valᴴ := by simp only [Matrix.mul_assoc]
    _ = g.val * (A * B) * g.valᴴ := by
        rw [conjTranspose_mul_val, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem Ad_bracket (g : SpecialUnitaryGroup n) (X Y : LieAlg n) :
    Ad g (bracket X Y) = bracket (Ad g X) (Ad g Y) := by
  apply lieAlg_ext
  simp only [Ad_val, bracket_val, conj_mul_conj, Matrix.mul_sub, Matrix.sub_mul]

theorem ad_Ad (g : SpecialUnitaryGroup n) (X Y : LieAlg n) :
    ad (Ad g X) Y = Ad g (ad X (Ad g⁻¹ Y)) := by
  rw [ad, ad, Ad_bracket, Ad_Ad_inv]

theorem ad_bracket_val (X Y Z : LieAlg n) :
    (ad X (bracket Y Z)).val = (bracket (ad X Y) Z).val + (bracket Y (ad X Z)).val := by
  simp only [ad_val, bracket_val]
  noncomm_ring

theorem trace_conj (g : SpecialUnitaryGroup n) (B : Matrix (Fin n) (Fin n) ℂ) :
    (g.val * B * g.valᴴ).trace = B.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, conjTranspose_mul_val, Matrix.one_mul]

theorem killingForm_Ad (g : SpecialUnitaryGroup n) (X Y : LieAlg n) :
    killingForm n (Ad g X) (Ad g Y) = killingForm n X Y := by
  unfold killingForm
  rw [Ad_val, Ad_val, conj_mul_conj, trace_conj]

theorem killingForm_ad (X Y Z : LieAlg n) :
    killingForm n (ad X Y) Z + killingForm n Y (ad X Z) = 0 := by
  unfold killingForm
  simp only [ad_val]
  have h : ((X.val * Y.val - Y.val * X.val) * Z.val).trace +
      (Y.val * (X.val * Z.val - Z.val * X.val)).trace = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub]
    have h1 : (X.val * Y.val * Z.val).trace = (Y.val * (Z.val * X.val)).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    rw [h1]; simp only [Matrix.mul_assoc]; ring
  have h2 := congrArg Complex.re h
  rw [Complex.add_re, Complex.zero_re] at h2
  linear_combination 2 * (n : ℝ) * h2

theorem Ad_eq_self_iff (g : SpecialUnitaryGroup n) (X : LieAlg n) :
    Ad g X = X ↔ Commute g.val X.val := by
  constructor
  · intro h
    have hv : g.val * X.val * g.valᴴ = X.val := congrArg Subtype.val h
    change g.val * X.val = X.val * g.val
    calc g.val * X.val = g.val * X.val * (g.valᴴ * g.val) := by
          rw [conjTranspose_mul_val, Matrix.mul_one]
      _ = (g.val * X.val * g.valᴴ) * g.val := by simp only [Matrix.mul_assoc]
      _ = X.val * g.val := by rw [hv]
  · intro h
    apply lieAlg_ext
    rw [Ad_val, h.eq, Matrix.mul_assoc, val_mul_conjTranspose, Matrix.mul_one]

theorem expMap_val (X : LieAlg n) : (expMap n X).val = NormedSpace.exp X.val := rfl

theorem Ad_expMap_self (X : LieAlg n) : Ad (expMap n X) X = X :=
  (Ad_eq_self_iff _ _).mpr ((Commute.refl X.val).exp_left)

def toMatrixUnits (g : SpecialUnitaryGroup n) : (Matrix (Fin n) (Fin n) ℂ)ˣ :=
  ⟨g.val, g.valᴴ, val_mul_conjTranspose g, conjTranspose_mul_val g⟩

theorem expMap_Ad (g : SpecialUnitaryGroup n) (X : LieAlg n) :
    expMap n (Ad g X) = g * expMap n X * g⁻¹ := by
  apply Subtype.ext
  rw [expMap_val, Ad_val, mul_val, mul_val, inv_val, expMap_val]
  exact Matrix.exp_units_conj (toMatrixUnits g) X.val

theorem rsmul_mem (t : ℝ) (X : LieAlg n) :
    ((t : ℂ) • X.val)ᴴ = -((t : ℂ) • X.val) ∧ ((t : ℂ) • X.val).trace = 0 := by
  refine ⟨?_, ?_⟩
  · rw [conjTranspose_smul, X.prop.1, Complex.star_def, Complex.conj_ofReal, smul_neg]
  · rw [Matrix.trace_smul, X.prop.2, smul_zero]

def rsmul (t : ℝ) (X : LieAlg n) : LieAlg n := ⟨(t : ℂ) • X.val, rsmul_mem t X⟩

@[simp] theorem rsmul_val (t : ℝ) (X : LieAlg n) : (rsmul t X).val = (t : ℂ) • X.val := rfl

theorem expMap_rsmul_zero (X : LieAlg n) : expMap n (rsmul 0 X) = 1 := by
  apply Subtype.ext
  rw [expMap_val, rsmul_val, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero]
  rfl

theorem Ad_expMap_rsmul_val (X Y : LieAlg n) (s : ℝ) :
    (Ad (expMap n (rsmul s X)) Y).val =
      NormedSpace.exp (s • X.val) * Y.val * NormedSpace.exp (s • (-X.val)) := by
  rw [Ad_val, expMap_val, rsmul_val, ← Matrix.exp_conjTranspose, (rsmul_mem s X).1,
    Complex.coe_smul, ← smul_neg]

set_option maxSynthPendingDepth 8 in
theorem hasDerivAt_Ad_expMap_apply (X Y : LieAlg n) (t : ℝ) (i j : Fin n) :
    HasDerivAt (fun s : ℝ => (Ad (expMap n (rsmul s X)) Y).val i j)
      ((Ad (expMap n (rsmul t X)) (ad X Y)).val i j) t := by
  have hf : (fun s : ℝ => (Ad (expMap n (rsmul s X)) Y).val i j) =
      fun s : ℝ => (NormedSpace.exp (s • X.val) * Y.val * NormedSpace.exp (s • (-X.val))) i j := by
    funext s; rw [Ad_expMap_rsmul_val]
  have hv : (Ad (expMap n (rsmul t X)) (ad X Y)).val i j =
      (NormedSpace.exp (t • X.val) * X.val * Y.val * NormedSpace.exp (t • (-X.val)) +
        NormedSpace.exp (t • X.val) * Y.val * ((-X.val) * NormedSpace.exp (t • (-X.val)))) i j := by
    have hm : NormedSpace.exp (t • X.val) * (X.val * Y.val - Y.val * X.val) *
          NormedSpace.exp (t • (-X.val)) =
        NormedSpace.exp (t • X.val) * X.val * Y.val * NormedSpace.exp (t • (-X.val)) +
          NormedSpace.exp (t • X.val) * Y.val * ((-X.val) * NormedSpace.exp (t • (-X.val))) := by
      noncomm_ring
    rw [Ad_expMap_rsmul_val, ad_val, hm]
  rw [hf, hv]
  let _ := Matrix.linftyOpNormedAddCommGroup (α := ℂ) (m := Fin n) (n := Fin n)
  let _ := Matrix.linftyOpNormedRing (α := ℂ) (n := Fin n)
  let _ := Matrix.linftyOpNormedAlgebra (α := ℂ) (n := Fin n) (R := ℝ)
  have h1 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • X.val))
      (NormedSpace.exp (t • X.val) * X.val) t := hasDerivAt_exp_smul_const X.val t
  have h2 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • (-X.val)))
      ((-X.val) * NormedSpace.exp (t • (-X.val))) t := hasDerivAt_exp_smul_const' (-X.val) t
  have h3 := (h1.mul_const Y.val).fun_mul h2
  let L : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
    { toLinearMap := Matrix.entryLinearMap ℝ ℂ i j
      cont := (continuous_apply j).comp (continuous_apply i) }
  exact L.hasFDerivAt.comp_hasDerivAt t h3

theorem hasDerivAt_Ad_expMap_apply_zero (X Y : LieAlg n) (i j : Fin n) :
    HasDerivAt (fun s : ℝ => (Ad (expMap n (rsmul s X)) Y).val i j)
      ((X.val * Y.val - Y.val * X.val) i j) 0 := by
  have h := hasDerivAt_Ad_expMap_apply X Y 0 i j
  rwa [expMap_rsmul_zero, Ad_one, ad_val] at h

theorem deriv_Ad_expMap_apply_zero (X Y : LieAlg n) (i j : Fin n) :
    deriv (fun s : ℝ => (Ad (expMap n (rsmul s X)) Y).val i j) 0 =
      (X.val * Y.val - Y.val * X.val) i j :=
  (hasDerivAt_Ad_expMap_apply_zero X Y i j).deriv

theorem hasDerivAt_Ad_expMap_at (X Y : LieAlg n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Matrix.of.symm (Ad (expMap n (rsmul s X)) Y).val)
      (Matrix.of.symm (Ad (expMap n (rsmul t X)) (ad X Y)).val) t := by
  rw [hasDerivAt_pi]; intro i
  rw [hasDerivAt_pi]; intro j
  exact hasDerivAt_Ad_expMap_apply X Y t i j

theorem hasDerivAt_Ad_expMap (X Y : LieAlg n) :
    HasDerivAt (fun s : ℝ => Matrix.of.symm (Ad (expMap n (rsmul s X)) Y).val)
      (Matrix.of.symm (X.val * Y.val - Y.val * X.val)) 0 := by
  rw [hasDerivAt_pi]; intro i
  rw [hasDerivAt_pi]; intro j
  exact hasDerivAt_Ad_expMap_apply_zero X Y i j

theorem su_one_val_eq_zero (X : LieAlg 1) : X.val = 0 := by
  ext i j
  have hi : i = 0 := Subsingleton.elim i 0
  have hj : j = 0 := Subsingleton.elim j 0
  subst hi; subst hj
  have h := X.prop.2
  rw [Matrix.trace_fin_one] at h
  exact h

theorem Ad_su_one (g : SpecialUnitaryGroup 1) (X : LieAlg 1) : Ad g X = X := by
  apply lieAlg_ext
  rw [Ad_val, su_one_val_eq_zero X, Matrix.mul_zero, Matrix.zero_mul]

namespace SU2Control

open PhysProof.SpecialUnitaryGroup.SU2 (T₁ T₂ T₃ pauli_comm_T3_T1)

theorem diagI_mem :
    !![-Complex.I, 0; 0, Complex.I] * (!![-Complex.I, 0; 0, Complex.I])ᴴ = 1 ∧
      (!![-Complex.I, 0; 0, Complex.I] : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.conj_I]
  · simp [Matrix.det_fin_two]

def diagI : SpecialUnitaryGroup 2 := ⟨!![-Complex.I, 0; 0, Complex.I], diagI_mem⟩

theorem diagI_val : diagI.val = !![-Complex.I, 0; 0, Complex.I] := rfl

theorem T₁_val : T₁.val = !![0, -(Complex.I / 2); -(Complex.I / 2), 0] := rfl

theorem T₂_val : T₂.val = !![(0 : ℂ), -1 / 2; 1 / 2, 0] := rfl

theorem T₃_val : T₃.val = !![-(Complex.I / 2 : ℂ), 0; 0, Complex.I / 2] := rfl

theorem expMap_pi_T₃ : expMap 2 (rsmul Real.pi T₃) = diagI := by
  apply Subtype.ext
  rw [expMap_val, rsmul_val, diagI_val]
  have hd : ((Real.pi : ℂ) • T₃.val) =
      Matrix.diagonal ![-(Real.pi : ℂ) / 2 * Complex.I, (Real.pi : ℂ) / 2 * Complex.I] := by
    rw [T₃_val]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [hd, Matrix.exp_diagonal, Pi.exp_def]
  simp_rw [← Complex.exp_eq_exp_ℂ]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Complex.exp_neg_pi_div_two_mul_I, Complex.exp_pi_div_two_mul_I]

theorem Ad_diagI_T₁_val : (Ad diagI T₁).val = -T₁.val := by
  rw [Ad_val, diagI_val, T₁_val]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.conj_I] <;>
    ring_nf <;> simp <;> ring

theorem Ad_diagI_T₃ : Ad diagI T₃ = T₃ := by
  apply lieAlg_ext
  rw [Ad_val, diagI_val, T₃_val]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.conj_I] <;>
    ring_nf <;> simp <;> ring

theorem T₁_val_ne_zero : T₁.val ≠ 0 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  rw [T₁_val] at h01
  simp at h01

theorem Ad_diagI_T₁_ne : Ad diagI T₁ ≠ T₁ := by
  intro h
  have hv := congrArg Subtype.val h
  rw [Ad_diagI_T₁_val] at hv
  have h2 : (2 : ℂ) • T₁.val = 0 := by
    rw [two_smul]; nth_rewrite 1 [← hv]; simp
  exact T₁_val_ne_zero ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

theorem Ad_ne_id : Ad diagI ≠ id := fun h => Ad_diagI_T₁_ne (congrFun h T₁)

theorem not_forall_Ad_eq_self : ¬ ∀ (g : SpecialUnitaryGroup 2) (X : LieAlg 2), Ad g X = X :=
  fun h => Ad_diagI_T₁_ne (h diagI T₁)

theorem AdPerm_ne_one : AdPerm 2 diagI ≠ 1 := fun h =>
  Ad_diagI_T₁_ne (by simpa using congrArg (fun e : Equiv.Perm (LieAlg 2) => e T₁) h)

theorem ad_T₃_T₁ : (ad T₃ T₁).val = T₂.val := by
  rw [ad_val, pauli_comm_T3_T1]

theorem hasDerivAt_Ad_expMap_T₃_T₁ :
    HasDerivAt (fun s : ℝ => (Ad (expMap 2 (rsmul s T₃)) T₁).val 0 1) (-1 / 2) 0 := by
  have h := hasDerivAt_Ad_expMap_apply_zero T₃ T₁ 0 1
  rw [pauli_comm_T3_T1] at h
  convert h using 1
  rw [T₂_val]; simp

theorem not_hasDerivAt_Ad_expMap_T₃_T₁_flipped :
    ¬ HasDerivAt (fun s : ℝ => (Ad (expMap 2 (rsmul s T₃)) T₁).val 0 1)
      ((T₁.val * T₃.val - T₃.val * T₁.val) 0 1) 0 := by
  intro h
  have hu := h.unique hasDerivAt_Ad_expMap_T₃_T₁
  have hflip : (T₁.val * T₃.val - T₃.val * T₁.val) 0 1 = 1 / 2 := by
    rw [← neg_sub, pauli_comm_T3_T1, T₂_val]; simp; norm_num
  rw [hflip] at hu
  norm_num at hu

def squeeze : Matrix (Fin 2) (Fin 2) ℂ := !![2, 0; 0, 1 / 2]

def squeezeInv : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 2, 0; 0, 2]

theorem squeeze_control :
    squeeze * squeezeInv = 1 ∧ squeeze.det = 1 ∧ squeeze * squeezeᴴ ≠ 1 ∧
      (squeeze * T₁.val * squeezeInv)ᴴ ≠ -(squeeze * T₁.val * squeezeInv) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [squeeze, squeezeInv, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [squeeze, Matrix.det_fin_two]
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp only [squeeze, one_div, Fin.isValue, Matrix.mul_apply, of_apply, cons_val',
      cons_val_fin_one, cons_val_zero, conjTranspose_apply, RCLike.star_def, Fin.sum_univ_two,
      cons_val_one, map_zero, mul_zero, add_zero, one_apply_eq] at h00
    rw [map_ofNat] at h00
    norm_num at h00
  · intro h
    have h10 := congrFun (congrFun h 1) 0
    rw [T₁_val] at h10
    simp only [squeeze, one_div, cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd, vecMul_cons,
      head_cons, smul_cons, smul_eq_mul, mul_zero, mul_neg, smul_empty, tail_cons, zero_smul,
      empty_vecMul, add_zero, zero_add, empty_mul, Equiv.symm_apply_apply, squeezeInv, neg_smul,
      neg_cons, neg_zero, neg_empty, Fin.isValue, conjTranspose_apply, of_apply, cons_val',
      cons_val_one, cons_val_fin_one, cons_val_zero, star_neg, star_mul', star_ofNat, star_div₀,
      RCLike.star_def, Complex.conj_I, Matrix.neg_apply, neg_neg] at h10
    have him := congrArg Complex.im h10
    simp at him
    norm_num at him

theorem squeeze_conj_T₃ :
    squeeze * T₃.val * squeezeᴴ = !![-(2 * Complex.I), 0; 0, Complex.I / 8] := by
  rw [T₃_val]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [squeeze, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      map_ofNat] <;> ring

theorem squeeze_conj_T₃_trace_ne_zero : (squeeze * T₃.val * squeezeᴴ).trace ≠ 0 := by
  rw [squeeze_conj_T₃]
  intro h
  simp only [trace_fin_two, Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
    cons_val_one] at h
  have him := congrArg Complex.im h
  simp at him
  norm_num at him

theorem squeeze_changes_trace_form :
    ((squeeze * T₃.val * squeezeᴴ) * (squeeze * T₃.val * squeezeᴴ)).trace ≠
      (T₃.val * T₃.val).trace := by
  rw [squeeze_conj_T₃, T₃_val]
  intro h
  simp only [cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd, vecMul_cons, head_cons, neg_smul,
    smul_cons, smul_eq_mul, mul_neg, mul_zero, smul_empty, neg_cons, neg_neg, neg_zero, neg_empty,
    tail_cons, zero_smul, empty_vecMul, add_zero, zero_add, empty_mul, Equiv.symm_apply_apply,
    trace_fin_two, Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
    cons_val_one] at h
  have hre := congrArg Complex.re h
  simp at hre
  norm_num at hre

theorem negOne_mem :
    (-1 : Matrix (Fin 2) (Fin 2) ℂ) * (-1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = 1 ∧
      (-1 : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
  refine ⟨by simp, ?_⟩
  rw [Matrix.det_neg]; simp

def negOne : SpecialUnitaryGroup 2 := ⟨-1, negOne_mem⟩

theorem negOne_val : negOne.val = -1 := rfl

theorem negOne_ne_one : negOne ≠ 1 := by
  intro h
  have h00 := congrFun (congrFun (congrArg Subtype.val h) 0) 0
  rw [negOne_val, one_val] at h00
  norm_num at h00

theorem Ad_negOne (X : LieAlg 2) : Ad negOne X = X :=
  (Ad_eq_self_iff _ _).mpr (by rw [negOne_val]; exact (Commute.one_left X.val).neg_left)

theorem expMap_two_pi_T₃ : expMap 2 (rsmul (2 * Real.pi) T₃) = negOne := by
  apply Subtype.ext
  rw [expMap_val, rsmul_val, negOne_val]
  have hd : (((2 * Real.pi : ℝ) : ℂ) • T₃.val) =
      Matrix.diagonal ![-((Real.pi : ℂ) * Complex.I), (Real.pi : ℂ) * Complex.I] := by
    rw [T₃_val]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [hd, Matrix.exp_diagonal, Pi.exp_def]
  simp_rw [← Complex.exp_eq_exp_ℂ]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Complex.exp_neg_pi_mul_I, Complex.exp_pi_mul_I]

theorem AdPerm_not_injective : ¬ Function.Injective (AdPerm 2) := by
  intro h
  apply negOne_ne_one
  apply h
  rw [map_one]
  exact Equiv.ext Ad_negOne

end SU2Control

open SU2Control in
example : Ad diagI SpecialUnitaryGroup.SU2.T₁ ≠ SpecialUnitaryGroup.SU2.T₁ := Ad_diagI_T₁_ne

open SU2Control in
example : Ad (expMap 2 (rsmul Real.pi SpecialUnitaryGroup.SU2.T₃)) SpecialUnitaryGroup.SU2.T₃ =
    SpecialUnitaryGroup.SU2.T₃ := by
  rw [expMap_pi_T₃]; exact Ad_diagI_T₃

open SU2Control in
example : (Ad (expMap 2 (rsmul Real.pi SpecialUnitaryGroup.SU2.T₃))
    SpecialUnitaryGroup.SU2.T₁).val = -SpecialUnitaryGroup.SU2.T₁.val := by
  rw [expMap_pi_T₃]; exact Ad_diagI_T₁_val

example (X : LieAlg 2) : Ad (expMap 2 (rsmul Real.pi X)) (rsmul Real.pi X) = rsmul Real.pi X :=
  Ad_expMap_self _

example (g : SpecialUnitaryGroup 3) (X Y : LieAlg 3) :
    killingForm 3 (Ad g X) (Ad g Y) = killingForm 3 X Y := killingForm_Ad g X Y

example (g h : SpecialUnitaryGroup 3) (M : suSubmodule 3) :
    adRep 3 (g * h) M = adRep 3 g (adRep 3 h M) := by
  rw [map_mul]; rfl

assert_pure_kernel Ad_mem
assert_pure_kernel Ad
assert_pure_kernel Ad_one
assert_pure_kernel Ad_mul
assert_pure_kernel Ad_inv_val
assert_pure_kernel Ad_inv_Ad
assert_pure_kernel Ad_Ad_inv
assert_pure_kernel Ad_bijective
assert_pure_kernel AdPerm
assert_pure_kernel Ad_inv
assert_pure_kernel suSubmodule
assert_pure_kernel lieAlgEquiv
assert_pure_kernel conjLinear
assert_pure_kernel adRep
assert_pure_kernel adRep_lieAlgEquiv
assert_pure_kernel bracket_mem
assert_pure_kernel bracket
assert_pure_kernel ad
assert_pure_kernel conj_mul_conj
assert_pure_kernel Ad_bracket
assert_pure_kernel ad_Ad
assert_pure_kernel ad_bracket_val
assert_pure_kernel trace_conj
assert_pure_kernel killingForm_Ad
assert_pure_kernel killingForm_ad
assert_pure_kernel Ad_eq_self_iff
assert_pure_kernel expMap_val
assert_pure_kernel Ad_expMap_self
assert_pure_kernel toMatrixUnits
assert_pure_kernel expMap_Ad
assert_pure_kernel rsmul_mem
assert_pure_kernel rsmul
assert_pure_kernel expMap_rsmul_zero
assert_pure_kernel Ad_expMap_rsmul_val
assert_pure_kernel hasDerivAt_Ad_expMap_apply
assert_pure_kernel hasDerivAt_Ad_expMap_apply_zero
assert_pure_kernel deriv_Ad_expMap_apply_zero
assert_pure_kernel hasDerivAt_Ad_expMap_at
assert_pure_kernel hasDerivAt_Ad_expMap
assert_pure_kernel su_one_val_eq_zero
assert_pure_kernel Ad_su_one
assert_pure_kernel SU2Control.diagI
assert_pure_kernel SU2Control.expMap_pi_T₃
assert_pure_kernel SU2Control.Ad_diagI_T₁_val
assert_pure_kernel SU2Control.Ad_diagI_T₃
assert_pure_kernel SU2Control.Ad_diagI_T₁_ne
assert_pure_kernel SU2Control.Ad_ne_id
assert_pure_kernel SU2Control.not_forall_Ad_eq_self
assert_pure_kernel SU2Control.AdPerm_ne_one
assert_pure_kernel SU2Control.ad_T₃_T₁
assert_pure_kernel SU2Control.hasDerivAt_Ad_expMap_T₃_T₁
assert_pure_kernel SU2Control.not_hasDerivAt_Ad_expMap_T₃_T₁_flipped
assert_pure_kernel SU2Control.squeeze_control
assert_pure_kernel SU2Control.squeeze_conj_T₃
assert_pure_kernel SU2Control.squeeze_conj_T₃_trace_ne_zero
assert_pure_kernel SU2Control.squeeze_changes_trace_form
assert_pure_kernel SU2Control.negOne
assert_pure_kernel SU2Control.Ad_negOne
assert_pure_kernel SU2Control.expMap_two_pi_T₃
assert_pure_kernel SU2Control.AdPerm_not_injective
assert_pure_kernel one_val
assert_pure_kernel mul_val
assert_pure_kernel inv_val
assert_pure_kernel val_mul_conjTranspose
assert_pure_kernel conjTranspose_mul_val
assert_pure_kernel lieAlg_ext
assert_pure_kernel Ad_val
assert_pure_kernel AdPerm_apply
assert_pure_kernel mem_suSubmodule
assert_pure_kernel adRep_apply_val
assert_pure_kernel bracket_val
assert_pure_kernel ad_val
assert_pure_kernel rsmul_val
assert_pure_kernel SU2Control.diagI_mem
assert_pure_kernel SU2Control.diagI_val
assert_pure_kernel SU2Control.T₁_val
assert_pure_kernel SU2Control.T₂_val
assert_pure_kernel SU2Control.T₃_val
assert_pure_kernel SU2Control.T₁_val_ne_zero
assert_pure_kernel SU2Control.squeeze
assert_pure_kernel SU2Control.squeezeInv
assert_pure_kernel SU2Control.negOne_mem
assert_pure_kernel SU2Control.negOne_val
assert_pure_kernel SU2Control.negOne_ne_one

end PhysProof.SpecialUnitaryAdjoint
