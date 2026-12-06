import PhysProof.Foundations.Convention
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Util.AssertNoSorry

/-! Poincare Group — Semidirect product R4 x| SO+(1,3) with unitary representations on Hilbert space. -/

noncomputable section

namespace PhysProof

open Matrix

instance : Fact (Even (Fintype.card (Fin 2))) := ⟨⟨1, by simp [Fintype.card_fin]⟩⟩

abbrev MinkowskiSpace := Fin 4 → ℝ

def RestrictedLorentzGroup : Type :=
  { Λ : Matrix (Fin 4) (Fin 4) ℝ //
    Λ.transpose * minkowskiMetric * Λ = minkowskiMetric ∧
    Λ.det = 1 ∧
    0 < Λ 0 0 }

def lorentzAction (Λ : RestrictedLorentzGroup) (x : MinkowskiSpace) : MinkowskiSpace :=
  Λ.val.mulVec x

private lemma lorentz_col0_sq (Λ : Matrix (Fin 4) (Fin 4) ℝ)
    (hm : Λ.transpose * minkowskiMetric * Λ = minkowskiMetric) :
    Λ 0 0 ^ 2 = 1 + Λ 1 0 ^ 2 + Λ 2 0 ^ 2 + Λ 3 0 ^ 2 := by
  have h := congr_fun (congr_fun hm 0) 0
  simp only [Matrix.mul_apply, transpose_apply, minkowskiMetric, diagonal_apply,
    Fin.sum_univ_four] at h
  simp (config := { decide := true }) only [Fin.isValue, if_true, if_false] at h
  nlinarith

private lemma lorentz_row0_sq (Λ : Matrix (Fin 4) (Fin 4) ℝ)
    (hm : Λ.transpose * minkowskiMetric * Λ = minkowskiMetric)
    (hd : Λ.det = 1) :
    Λ 0 0 ^ 2 = 1 + Λ 0 1 ^ 2 + Λ 0 2 ^ 2 + Λ 0 3 ^ 2 := by
  have hunit : IsUnit Λ.det := by rw [hd]; exact isUnit_one
  have hsq := minkowskiMetric_sq_eq_one
  have step1 : Λ.transpose * minkowskiMetric = minkowskiMetric * Λ⁻¹ := by
    calc Λ.transpose * minkowskiMetric
        = Λ.transpose * minkowskiMetric * Λ * Λ⁻¹ := by
          rw [mul_assoc (Λ.transpose * minkowskiMetric), mul_nonsing_inv _ hunit, mul_one]
      _ = minkowskiMetric * Λ⁻¹ := by rw [hm]
  have step2 : Λ.transpose = minkowskiMetric * Λ⁻¹ * minkowskiMetric := by
    calc Λ.transpose
        = Λ.transpose * minkowskiMetric * minkowskiMetric := by
          rw [mul_assoc, hsq, mul_one]
      _ = minkowskiMetric * Λ⁻¹ * minkowskiMetric := by rw [step1]
  have hm' : Λ * minkowskiMetric * Λ.transpose = minkowskiMetric := by
    calc Λ * minkowskiMetric * Λ.transpose
        = Λ * minkowskiMetric * (minkowskiMetric * Λ⁻¹ * minkowskiMetric) := by rw [step2]
      _ = Λ * (minkowskiMetric * (minkowskiMetric * (Λ⁻¹ * minkowskiMetric))) := by
          simp only [mul_assoc]
      _ = Λ * (minkowskiMetric * minkowskiMetric * (Λ⁻¹ * minkowskiMetric)) := by
          rw [← mul_assoc minkowskiMetric minkowskiMetric]
      _ = Λ * (Λ⁻¹ * minkowskiMetric) := by rw [hsq, one_mul]
      _ = Λ * Λ⁻¹ * minkowskiMetric := by rw [← mul_assoc]
      _ = minkowskiMetric := by rw [mul_nonsing_inv _ hunit, one_mul]
  have h := congr_fun (congr_fun hm' 0) 0
  simp only [Matrix.mul_apply, transpose_apply, minkowskiMetric, diagonal_apply,
    Fin.sum_univ_four] at h
  simp (config := { decide := true }) only [Fin.isValue, if_true, if_false] at h
  nlinarith

private lemma cauchy_schwarz_3 (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ) :
    (x₁ * y₁ + x₂ * y₂ + x₃ * y₃) ^ 2 ≤
    (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) * (y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2) := by
  nlinarith [sq_nonneg (x₁ * y₂ - x₂ * y₁),
             sq_nonneg (x₁ * y₃ - x₃ * y₁),
             sq_nonneg (x₂ * y₃ - x₃ * y₂)]

private lemma orthochronous_mul
    (Λ₁ Λ₂ : Matrix (Fin 4) (Fin 4) ℝ)
    (h₁m : Λ₁.transpose * minkowskiMetric * Λ₁ = minkowskiMetric)
    (h₁d : Λ₁.det = 1) (h₁o : 0 < Λ₁ 0 0)
    (h₂m : Λ₂.transpose * minkowskiMetric * Λ₂ = minkowskiMetric)
    (_h₂d : Λ₂.det = 1) (h₂o : 0 < Λ₂ 0 0) :
    0 < (Λ₁ * Λ₂) 0 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_four]
  set a := Λ₁ 0 0
  set b := Λ₂ 0 0
  set s := Λ₁ 0 1 * Λ₂ 1 0 + Λ₁ 0 2 * Λ₂ 2 0 + Λ₁ 0 3 * Λ₂ 3 0
  have hrow := lorentz_row0_sq Λ₁ h₁m h₁d
  have hcol := lorentz_col0_sq Λ₂ h₂m
  have hcs := cauchy_schwarz_3 (Λ₁ 0 1) (Λ₁ 0 2) (Λ₁ 0 3) (Λ₂ 1 0) (Λ₂ 2 0) (Λ₂ 3 0)
  have hs_bound : s ^ 2 ≤ (a ^ 2 - 1) * (b ^ 2 - 1) := by
    calc s ^ 2
        ≤ (Λ₁ 0 1 ^ 2 + Λ₁ 0 2 ^ 2 + Λ₁ 0 3 ^ 2) *
          (Λ₂ 1 0 ^ 2 + Λ₂ 2 0 ^ 2 + Λ₂ 3 0 ^ 2) := hcs
      _ = (a ^ 2 - 1) * (b ^ 2 - 1) := by nlinarith
  have ha_sq : 1 ≤ a ^ 2 := by
    nlinarith [sq_nonneg (Λ₁ 1 0), sq_nonneg (Λ₁ 2 0), sq_nonneg (Λ₁ 3 0)]
  have hb_sq : 1 ≤ b ^ 2 := by
    nlinarith [sq_nonneg (Λ₂ 1 0), sq_nonneg (Λ₂ 2 0), sq_nonneg (Λ₂ 3 0)]
  have hab_pos : 0 < a * b := mul_pos h₁o h₂o
  have hs_strict : s ^ 2 < (a * b) ^ 2 := by
    calc s ^ 2 ≤ (a ^ 2 - 1) * (b ^ 2 - 1) := hs_bound
      _ = a ^ 2 * b ^ 2 - a ^ 2 - b ^ 2 + 1 := by ring
      _ < a ^ 2 * b ^ 2 := by nlinarith
      _ = (a * b) ^ 2 := by ring
  have : -(a * b) < s := by
    by_contra h
    push_neg at h
    have : (a * b) ^ 2 ≤ s ^ 2 := by nlinarith
    linarith
  linarith

private lemma lorentz_inv_eq (Λ : Matrix (Fin 4) (Fin 4) ℝ)
    (hm : Λ.transpose * minkowskiMetric * Λ = minkowskiMetric)
    (hd : Λ.det = 1) :
    Λ⁻¹ = minkowskiMetric * Λ.transpose * minkowskiMetric := by
  have hunit : IsUnit Λ.det := by rw [hd]; exact isUnit_one
  have hsq := minkowskiMetric_sq_eq_one
  have step1 : Λ.transpose * minkowskiMetric = minkowskiMetric * Λ⁻¹ := by
    calc Λ.transpose * minkowskiMetric
        = Λ.transpose * minkowskiMetric * Λ * Λ⁻¹ := by
          rw [mul_assoc (Λ.transpose * minkowskiMetric), mul_nonsing_inv _ hunit, mul_one]
      _ = minkowskiMetric * Λ⁻¹ := by rw [hm]
  calc Λ⁻¹
      = minkowskiMetric * minkowskiMetric * Λ⁻¹ := by rw [hsq, one_mul]
    _ = minkowskiMetric * (minkowskiMetric * Λ⁻¹) := by rw [mul_assoc]
    _ = minkowskiMetric * (Λ.transpose * minkowskiMetric) := by rw [← step1]
    _ = minkowskiMetric * Λ.transpose * minkowskiMetric := by rw [← mul_assoc]

private lemma lorentz_inv_00 (Λ : Matrix (Fin 4) (Fin 4) ℝ)
    (hm : Λ.transpose * minkowskiMetric * Λ = minkowskiMetric)
    (hd : Λ.det = 1) :
    Λ⁻¹ 0 0 = Λ 0 0 := by
  rw [lorentz_inv_eq Λ hm hd]
  simp only [Matrix.mul_apply, transpose_apply, minkowskiMetric, diagonal_apply,
    Fin.sum_univ_four]
  simp (config := { decide := true }) only [Fin.isValue, if_true, if_false]
  ring

instance : Group RestrictedLorentzGroup where
  mul := fun Λ₁ Λ₂ => ⟨Λ₁.val * Λ₂.val, by
    obtain ⟨h₁m, h₁d, h₁o⟩ := Λ₁.prop
    obtain ⟨h₂m, h₂d, h₂o⟩ := Λ₂.prop
    refine ⟨?_, ?_, ?_⟩
    ·
      rw [transpose_mul]
      have : Λ₂.val.transpose * Λ₁.val.transpose * minkowskiMetric * (Λ₁.val * Λ₂.val) =
             Λ₂.val.transpose * (Λ₁.val.transpose * minkowskiMetric * Λ₁.val) * Λ₂.val := by
        simp only [mul_assoc]
      rw [this, h₁m, h₂m]
    · rw [det_mul, h₁d, h₂d, one_mul]
    · exact orthochronous_mul Λ₁.val Λ₂.val h₁m h₁d h₁o h₂m h₂d h₂o⟩
  mul_assoc := fun a b c => Subtype.ext (mul_assoc a.val b.val c.val)
  one := ⟨1, by exact ⟨by simp, det_one, by simp [one_apply_eq]⟩⟩
  one_mul := fun a => Subtype.ext (one_mul a.val)
  mul_one := fun a => Subtype.ext (mul_one a.val)
  inv := fun Λ => ⟨Λ.val⁻¹, by
    obtain ⟨hm, hd, ho⟩ := Λ.prop
    have hunit : IsUnit Λ.val.det := by rw [hd]; exact isUnit_one
    have htunit : IsUnit Λ.val.transpose.det := by rw [det_transpose, hd]; exact isUnit_one
    refine ⟨?_, ?_, ?_⟩
    ·
      rw [transpose_nonsing_inv]
      have step : Λ.val.transpose⁻¹ * minkowskiMetric * Λ.val⁻¹ =
                  Λ.val.transpose⁻¹ * (Λ.val.transpose * minkowskiMetric * Λ.val) * Λ.val⁻¹ := by
        rw [hm]
      rw [step]
      have assoc : Λ.val.transpose⁻¹ * (Λ.val.transpose * minkowskiMetric * Λ.val) * Λ.val⁻¹ =
                   (Λ.val.transpose⁻¹ * Λ.val.transpose) * minkowskiMetric *
                   (Λ.val * Λ.val⁻¹) := by simp only [mul_assoc]
      rw [assoc, nonsing_inv_mul _ htunit, mul_nonsing_inv _ hunit, one_mul, mul_one]
    · rw [det_nonsing_inv, hd, Ring.inverse_one]
    ·
      rw [lorentz_inv_00 Λ.val hm hd]; exact ho⟩
  inv_mul_cancel := fun a => Subtype.ext
    (nonsing_inv_mul a.val (by rw [a.prop.2.1]; exact isUnit_one))

@[simp] theorem RestrictedLorentzGroup.mul_val (a b : RestrictedLorentzGroup) :
    (a * b).val = a.val * b.val := rfl
@[simp] theorem RestrictedLorentzGroup.one_val :
    (1 : RestrictedLorentzGroup).val = 1 := rfl
@[simp] theorem RestrictedLorentzGroup.inv_val (a : RestrictedLorentzGroup) :
    (a⁻¹).val = a.val⁻¹ := rfl

instance : MulAction RestrictedLorentzGroup MinkowskiSpace where
  smul := lorentzAction
  one_smul := fun x => by
    show lorentzAction 1 x = x
    exact one_mulVec x
  mul_smul := fun a b x => by
    show lorentzAction (a * b) x = lorentzAction a (lorentzAction b x)
    exact (mulVec_mulVec x a.val b.val).symm

def PoincareGroup : Type := MinkowskiSpace × RestrictedLorentzGroup

instance : Group PoincareGroup where
  mul := fun ⟨a, Λ₁⟩ ⟨b, Λ₂⟩ => ⟨a + lorentzAction Λ₁ b, Λ₁ * Λ₂⟩
  mul_assoc := fun ⟨a, Λ₁⟩ ⟨b, Λ₂⟩ ⟨c, Λ₃⟩ => by
    show (⟨a + lorentzAction Λ₁ b + lorentzAction (Λ₁ * Λ₂) c, Λ₁ * Λ₂ * Λ₃⟩ : PoincareGroup) =
         ⟨a + lorentzAction Λ₁ (b + lorentzAction Λ₂ c), Λ₁ * (Λ₂ * Λ₃)⟩
    congr 1
    · simp only [lorentzAction, RestrictedLorentzGroup.mul_val, mulVec_add,
                  ← mulVec_mulVec, add_assoc]
    · exact mul_assoc Λ₁ Λ₂ Λ₃
  one := ⟨0, 1⟩
  one_mul := fun ⟨a, Λ⟩ => by
    show (⟨0 + lorentzAction 1 a, 1 * Λ⟩ : PoincareGroup) = ⟨a, Λ⟩
    congr 1
    · simp [lorentzAction, RestrictedLorentzGroup.one_val, one_mulVec]
    · exact one_mul Λ
  mul_one := fun ⟨a, Λ⟩ => by
    show (⟨a + lorentzAction Λ 0, Λ * 1⟩ : PoincareGroup) = ⟨a, Λ⟩
    congr 1
    · simp [lorentzAction, mulVec_zero]
    · exact mul_one Λ
  inv := fun ⟨a, Λ⟩ => ⟨-lorentzAction Λ⁻¹ a, Λ⁻¹⟩
  inv_mul_cancel := fun ⟨a, Λ⟩ => by
    show (⟨-lorentzAction Λ⁻¹ a + lorentzAction Λ⁻¹ a, Λ⁻¹ * Λ⟩ : PoincareGroup) = ⟨0, 1⟩
    congr 1
    · simp
    · exact inv_mul_cancel Λ

abbrev SL2C : Type := Matrix.SpecialLinearGroup (Fin 2) ℂ

def pauliMatrix : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -Complex.I; Complex.I, 0]
  | 3 => !![1, 0; 0, -1]

def toHermitian2 (x : MinkowskiSpace) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![↑(x 0) + ↑(x 3), ↑(x 1) - ↑(x 2) * Complex.I;
     ↑(x 1) + ↑(x 2) * Complex.I, ↑(x 0) - ↑(x 3)]

def fromHermitian2 (X : Matrix (Fin 2) (Fin 2) ℂ) : MinkowskiSpace :=
  fun i => match i with
  | 0 => (X 0 0).re / 2 + (X 1 1).re / 2
  | 1 => (X 0 1).re / 2 + (X 1 0).re / 2
  | 2 => (X 1 0).im
  | 3 => (X 0 0).re / 2 - (X 1 1).re / 2

private lemma fromH_toH_0 (x : MinkowskiSpace) :
    fromHermitian2 (toHermitian2 x) 0 = x 0 := by
  simp only [fromHermitian2, toHermitian2,
    of_apply, cons_val_zero, cons_val_one,
    Complex.add_re, Complex.sub_re, Complex.ofReal_re]; ring

private lemma fromH_toH_1 (x : MinkowskiSpace) :
    fromHermitian2 (toHermitian2 x) 1 = x 1 := by
  simp only [fromHermitian2, toHermitian2,
    of_apply, cons_val_zero, cons_val_one,
    Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

private lemma fromH_toH_2 (x : MinkowskiSpace) :
    fromHermitian2 (toHermitian2 x) 2 = x 2 := by
  simp only [fromHermitian2, toHermitian2,
    of_apply, cons_val_zero, cons_val_one,
    Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

private lemma fromH_toH_3 (x : MinkowskiSpace) :
    fromHermitian2 (toHermitian2 x) 3 = x 3 := by
  simp only [fromHermitian2, toHermitian2,
    of_apply, cons_val_zero, cons_val_one,
    Complex.add_re, Complex.sub_re,
    Complex.ofReal_re]; ring

theorem fromHermitian2_toHermitian2 (x : MinkowskiSpace) :
    fromHermitian2 (toHermitian2 x) = x := by
  ext μ; fin_cases μ
  · exact fromH_toH_0 x
  · exact fromH_toH_1 x
  · exact fromH_toH_2 x
  · exact fromH_toH_3 x

def sl2cAct (A : SL2C) (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  A.val * X * A.valᴴ

theorem sl2cAct_one (X : Matrix (Fin 2) (Fin 2) ℂ) : sl2cAct 1 X = X := by
  simp [sl2cAct, one_mul, mul_one, conjTranspose_one]

theorem sl2cAct_mul (A B : SL2C) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    sl2cAct (A * B) X = sl2cAct A (sl2cAct B X) := by
  simp only [sl2cAct, show (A * B).val = A.val * B.val from rfl,
    conjTranspose_mul, mul_assoc]

def sl2cToLorentzMatrix (A : SL2C) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν =>
    let eν : MinkowskiSpace := fun j => if j = ν then 1 else 0
    (fromHermitian2 (sl2cAct A (toHermitian2 eν))) μ

private theorem sl2cToLorentzMatrix_one : sl2cToLorentzMatrix 1 = 1 := by
  ext μ ν
  simp only [sl2cToLorentzMatrix, of_apply, sl2cAct_one]
  conv_lhs => rw [fromHermitian2_toHermitian2]
  simp [Matrix.one_apply]

private lemma toHermitian2_add (x y : MinkowskiSpace) :
    toHermitian2 (x + y) = toHermitian2 x + toHermitian2 y := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [toHermitian2, of_apply, Complex.ofReal_add, add_mul, mul_add] <;> ring

private lemma toHermitian2_smul (c : ℝ) (x : MinkowskiSpace) :
    toHermitian2 (c • x) = (c : ℂ) • toHermitian2 x := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [toHermitian2, of_apply, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_mul, Complex.real_smul] <;> ring

private lemma fromHermitian2_add (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    fromHermitian2 (X + Y) = fromHermitian2 X + fromHermitian2 Y := by
  ext i; fin_cases i <;>
    simp [fromHermitian2, Pi.add_apply, Complex.add_re, Complex.add_im] <;> ring

private lemma fromHermitian2_smul (c : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    fromHermitian2 ((c : ℂ) • X) = c • fromHermitian2 X := by
  ext i; fin_cases i <;>
    simp [fromHermitian2, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply,
      Complex.smul_re, Complex.smul_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring

private lemma sl2cAct_add (A : SL2C) (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    sl2cAct A (X + Y) = sl2cAct A X + sl2cAct A Y := by
  simp [sl2cAct, mul_add, add_mul]

private lemma sl2cAct_smul (A : SL2C) (c : ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    sl2cAct A (c • X) = c • sl2cAct A X := by
  simp only [sl2cAct, Matrix.mul_smul, smul_mul_assoc]

private def basisVec4 (ν : Fin 4) : MinkowskiSpace :=
  fun j => if j = ν then 1 else 0

private lemma toHermitian2_fromHermitian2 (X : Matrix (Fin 2) (Fin 2) ℂ)
    (hH : Xᴴ = X) : toHermitian2 (fromHermitian2 X) = X := by
  have h00 : (X 0 0).im = 0 := by
    have := congr_fun (congr_fun hH 0) 0
    simp [conjTranspose_apply, Complex.ext_iff] at this
    linarith
  have h11 : (X 1 1).im = 0 := by
    have := congr_fun (congr_fun hH 1) 1
    simp [conjTranspose_apply, Complex.ext_iff] at this
    linarith
  have h10_re : (X 1 0).re = (X 0 1).re := by
    have := congr_fun (congr_fun hH 0) 1
    simp [conjTranspose_apply, Complex.ext_iff] at this
    linarith [this.1]
  have h10_im : (X 1 0).im = -(X 0 1).im := by
    have := congr_fun (congr_fun hH 0) 1
    simp [conjTranspose_apply, Complex.ext_iff] at this
    linarith
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [toHermitian2, fromHermitian2, of_apply, cons_val_zero, cons_val_one, head_cons,
      head_fin_const, Fin.isValue] <;>
    apply Complex.ext <;>
    simp [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im, Complex.mul_im,
      h00, h11, h10_re, h10_im] <;>
    ring

private lemma sl2cAct_hermitian (A : SL2C) (X : Matrix (Fin 2) (Fin 2) ℂ)
    (hH : Xᴴ = X) : (sl2cAct A X)ᴴ = sl2cAct A X := by
  simp only [sl2cAct, conjTranspose_mul, conjTranspose_conjTranspose,
    ← mul_assoc, hH]

private lemma toHermitian2_hermitian (x : MinkowskiSpace) :
    (toHermitian2 x)ᴴ = toHermitian2 x := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [toHermitian2, conjTranspose_apply, of_apply, cons_val_one, head_cons,
      head_fin_const, Fin.isValue, starRingEnd_apply] <;>
    (try rfl) <;>
    apply Complex.ext <;>
    simp [Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.sub_re,
      Complex.add_im, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;>
    ring

private lemma sl2cToLorentzMatrix_mulVec (A : SL2C) (x : MinkowskiSpace) :
    (sl2cToLorentzMatrix A).mulVec x = fromHermitian2 (sl2cAct A (toHermitian2 x)) := by
  ext μ
  simp only [mulVec, dotProduct, sl2cToLorentzMatrix, of_apply, Fin.sum_univ_four]
  have hx : x = fun j => x 0 • basisVec4 0 j + x 1 • basisVec4 1 j +
    x 2 • basisVec4 2 j + x 3 • basisVec4 3 j := by
    ext j; simp only [basisVec4, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    fin_cases j <;> simp (config := { decide := true }) <;> ring
  conv_rhs => rw [hx]
  change _ = (fromHermitian2 (sl2cAct A (toHermitian2
    (x 0 • basisVec4 0 + x 1 • basisVec4 1 +
     x 2 • basisVec4 2 + x 3 • basisVec4 3)))) μ
  rw [toHermitian2_add, toHermitian2_add, toHermitian2_add,
      toHermitian2_smul, toHermitian2_smul, toHermitian2_smul, toHermitian2_smul,
      sl2cAct_add, sl2cAct_add, sl2cAct_add,
      sl2cAct_smul, sl2cAct_smul, sl2cAct_smul, sl2cAct_smul,
      fromHermitian2_add, fromHermitian2_add, fromHermitian2_add,
      fromHermitian2_smul, fromHermitian2_smul, fromHermitian2_smul, fromHermitian2_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  unfold basisVec4
  ring

private theorem sl2cToLorentzMatrix_mul (A B : SL2C) :
    sl2cToLorentzMatrix (A * B) = sl2cToLorentzMatrix A * sl2cToLorentzMatrix B := by
  have hmv : ∀ x, (sl2cToLorentzMatrix (A * B)).mulVec x =
      ((sl2cToLorentzMatrix A) * (sl2cToLorentzMatrix B)).mulVec x := by
    intro x
    rw [sl2cToLorentzMatrix_mulVec, ← mulVec_mulVec,
        sl2cToLorentzMatrix_mulVec B x, sl2cToLorentzMatrix_mulVec A, sl2cAct_mul]
    rw [toHermitian2_fromHermitian2 _ (sl2cAct_hermitian B _ (toHermitian2_hermitian x))]
  ext μ ν
  have hlhs := congr_fun (hmv (basisVec4 ν)) μ
  simp only [mulVec, dotProduct, Fin.sum_univ_four, Matrix.mul_apply] at hlhs
  simp only [basisVec4] at hlhs
  simp only [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases ν <;>
    simp (config := { decide := true }) only [ite_true, ite_false, mul_one, mul_zero,
      add_zero, zero_add, Fin.isValue, basisVec4] at hlhs <;>
    exact hlhs

private lemma det_toHermitian2 (x : MinkowskiSpace) :
    (toHermitian2 x).det = ↑(x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2) := by
  simp only [toHermitian2, det_fin_two, of_apply, cons_val_zero, cons_val_one, Fin.isValue]
  push_cast; ring_nf; simp only [Complex.I_sq]; ring

private lemma det_sl2cAct (A : SL2C) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (sl2cAct A X).det = X.det := by
  simp only [sl2cAct]
  rw [det_mul, det_mul, det_conjTranspose]
  have hdet : A.val.det = 1 := A.prop
  simp [hdet]

private lemma minkowski_quadratic (x : MinkowskiSpace) :
    dotProduct x (minkowskiMetric.mulVec x) = -(x 0 ^ 2) + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  simp only [dotProduct, mulVec, dotProduct, minkowskiMetric, diagonal_apply,
    Fin.sum_univ_four]
  simp (config := { decide := true }) only [Fin.isValue, if_true, if_false]
  ring

private lemma sl2c_preserves_quadratic (A : SL2C) (x : MinkowskiSpace) :
    dotProduct ((sl2cToLorentzMatrix A).mulVec x)
      (minkowskiMetric.mulVec ((sl2cToLorentzMatrix A).mulVec x)) =
    dotProduct x (minkowskiMetric.mulVec x) := by
  set Λ := sl2cToLorentzMatrix A
  have hmv : Λ.mulVec x = fromHermitian2 (sl2cAct A (toHermitian2 x)) :=
    sl2cToLorentzMatrix_mulVec A x
  have hH : (sl2cAct A (toHermitian2 x))ᴴ = sl2cAct A (toHermitian2 x) :=
    sl2cAct_hermitian A _ (toHermitian2_hermitian x)
  have hrt : toHermitian2 (fromHermitian2 (sl2cAct A (toHermitian2 x))) =
    sl2cAct A (toHermitian2 x) := toHermitian2_fromHermitian2 _ hH
  rw [minkowski_quadratic, minkowski_quadratic]
  have h1 := det_toHermitian2 (Λ.mulVec x)
  have h2 := det_toHermitian2 x
  have h3 : (toHermitian2 (Λ.mulVec x)).det = (toHermitian2 x).det := by
    rw [hmv, hrt]; exact det_sl2cAct A _
  rw [h1, h2] at h3
  have h4 := Complex.ofReal_injective h3
  linarith

private lemma symmetric_quadratic_zero_imp_zero (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hS : M.transpose = M)
    (hQ : ∀ x : Fin 4 → ℝ, dotProduct x (M.mulVec x) = 0) : M = 0 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    have := hQ (fun k => if k = i then 1 else 0)
    simp only [mulVec, dotProduct, Fin.sum_univ_four, Matrix.mul_apply] at this
    fin_cases i <;> simp_all (config := { decide := true })
  · have hii := hQ (fun k => if k = i then 1 else 0)
    have hjj := hQ (fun k => if k = j then 1 else 0)
    have hij_sum := hQ (fun k => if k = i then 1 else if k = j then 1 else 0)
    have hMsym : M i j = M j i := by
      have := congr_fun (congr_fun hS i) j
      simp [transpose_apply] at this; exact this.symm
    simp only [mulVec, dotProduct, Fin.sum_univ_four, Matrix.mul_apply] at hii hjj hij_sum
    fin_cases i <;> fin_cases j <;> simp_all (config := { decide := true }) <;> nlinarith

private theorem sl2cToLorentzMatrix_preserves_metric (A : SL2C) :
    (sl2cToLorentzMatrix A).transpose * minkowskiMetric * (sl2cToLorentzMatrix A) =
    minkowskiMetric := by
  set Λ := sl2cToLorentzMatrix A
  set M := Λ.transpose * minkowskiMetric * Λ - minkowskiMetric with hM_def
  suffices hM : M = 0 by exact sub_eq_zero.mp hM
  apply symmetric_quadratic_zero_imp_zero
  ·
    ext i j
    have hη := minkowskiMetric_symm
    simp only [hM_def, transpose_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp_all (config := { decide := true }) <;> ring
  ·
    intro x
    simp only [hM_def, sub_mulVec, dotProduct_sub]
    have step1 : (Λ.transpose * minkowskiMetric * Λ).mulVec x =
        Λ.transpose.mulVec (minkowskiMetric.mulVec (Λ.mulVec x)) := by
      simp only [mulVec_mulVec, mul_assoc]
    rw [step1]
    set y := minkowskiMetric.mulVec (Λ.mulVec x)
    have step2 : dotProduct x (Λ.transpose.mulVec y) =
        dotProduct (Λ.mulVec x) y := by
      rw [dotProduct_mulVec x Λ.transpose y, vecMul_transpose]
    rw [step2]
    linarith [sl2c_preserves_quadratic A x]

private lemma sl2cToLorentzMatrix_det_sq (A : SL2C) :
    (sl2cToLorentzMatrix A).det ^ 2 = 1 := by
  have h1 := congr_arg Matrix.det (sl2cToLorentzMatrix_preserves_metric A)
  simp only [det_mul, det_transpose] at h1
  have heta : minkowskiMetric.det = -1 := by
    simp only [minkowskiMetric, det_diagonal, Fin.prod_univ_four]
    simp (config := { decide := true }) only [Fin.isValue, if_true, if_false]
    norm_num
  rw [heta] at h1; nlinarith

private lemma sl2cToLorentzMatrix_neg (A : SL2C) :
    sl2cToLorentzMatrix (-A) = sl2cToLorentzMatrix A := by
  ext μ ν
  simp only [sl2cToLorentzMatrix, of_apply]
  congr 1
  simp only [sl2cAct]
  show (-A).val * _ * (-A).valᴴ = A.val * _ * A.valᴴ
  simp only [SpecialLinearGroup.coe_neg,
    Matrix.neg_mul, Matrix.mul_neg, conjTranspose_neg]
  exact neg_neg _

private lemma sl2c_cayley_hamilton (A : SL2C) :
    A.val * A.val = (A.val 0 0 + A.val 1 1) • A.val - 1 := by
  have hdet : A.val 0 0 * A.val 1 1 - A.val 0 1 * A.val 1 0 = 1 := by
    have := A.prop; rw [det_fin_two] at this; exact this
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
    Matrix.sub_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp (config := { decide := true })
  · linear_combination -hdet
  · ring
  · ring
  · linear_combination -hdet

private lemma sl2c_has_sqrt_of_trace (A : SL2C)
    (htr : A.val 0 0 + A.val 1 1 + 2 ≠ 0) :
    ∃ B : SL2C, B * B = A := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (A.val 0 0 + A.val 1 1 + 2)
  have hs_ne : s ≠ 0 := by
    intro h; rw [h, zero_mul] at hs; exact htr hs
  have hBdet : (s⁻¹ • (A.val + 1)).det = 1 := by
    rw [det_smul, Fintype.card_fin, inv_pow, show s ^ 2 = s * s from sq s, ← hs]
    have hdet : A.val 0 0 * A.val 1 1 - A.val 0 1 * A.val 1 0 = 1 := by
      have := A.prop; rw [det_fin_two] at this; exact this
    have hdetAI : (A.val + 1).det = A.val 0 0 + A.val 1 1 + 2 := by
      rw [show A.val + (1 : Matrix (Fin 2) (Fin 2) ℂ) =
          !![A.val 0 0 + 1, A.val 0 1; A.val 1 0, A.val 1 1 + 1] from by
        ext i j; fin_cases i <;> fin_cases j <;> simp [of_apply]]
      simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one]
      linear_combination hdet
    rw [hdetAI, inv_mul_cancel₀ htr]
  refine ⟨⟨s⁻¹ • (A.val + 1), hBdet⟩, ?_⟩
  apply Subtype.ext
  change s⁻¹ • (A.val + 1) * (s⁻¹ • (A.val + 1)) = A.val
  rw [smul_mul_assoc, Matrix.mul_smul, smul_smul]
  rw [show s⁻¹ * s⁻¹ = (s * s)⁻¹ from by field_simp, ← hs]
  have hCH := sl2c_cayley_hamilton A
  have hAI_sq : (A.val + 1) * (A.val + 1) = (A.val 0 0 + A.val 1 1 + 2) • A.val := by
    have expand : (A.val + 1) * (A.val + 1) = A.val * A.val + A.val + A.val + 1 := by
      simp [Matrix.add_mul, Matrix.mul_add]; abel
    rw [expand, hCH, add_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    ring
  rw [hAI_sq, smul_smul, inv_mul_cancel₀ htr, one_smul]

private lemma sl2cToLorentzMatrix_det_of_sq (B : SL2C) :
    (sl2cToLorentzMatrix (B * B)).det = 1 := by
  rw [sl2cToLorentzMatrix_mul, det_mul]
  have hb := sl2cToLorentzMatrix_det_sq B
  nlinarith [sq_abs (sl2cToLorentzMatrix B).det]

private theorem sl2cToLorentzMatrix_det (A : SL2C) :
    (sl2cToLorentzMatrix A).det = 1 := by
  by_cases htr : A.val 0 0 + A.val 1 1 + 2 ≠ 0
  · obtain ⟨B, hB⟩ := sl2c_has_sqrt_of_trace A htr
    rw [← hB]; exact sl2cToLorentzMatrix_det_of_sq B
  · push_neg at htr
    have htr_neg : (-A).val 0 0 + (-A).val 1 1 + 2 ≠ 0 := by
      rw [SpecialLinearGroup.coe_neg]; simp only [Matrix.neg_apply]
      intro h
      have : (4 : ℂ) = 0 := by linear_combination h + htr
      norm_num at this
    rw [← sl2cToLorentzMatrix_neg]
    obtain ⟨B, hB⟩ := sl2c_has_sqrt_of_trace (-A) htr_neg
    rw [← hB]; exact sl2cToLorentzMatrix_det_of_sq B

private lemma sl2cToLorentzMatrix_00_eq (A : SL2C) :
    (sl2cToLorentzMatrix A) 0 0 =
    (Complex.normSq (A.val 0 0) + Complex.normSq (A.val 0 1) +
     Complex.normSq (A.val 1 0) + Complex.normSq (A.val 1 1)) / 2 := by
  simp only [sl2cToLorentzMatrix, of_apply, fromHermitian2, toHermitian2, sl2cAct]
  simp (config := { decide := true }) only [ite_true, ite_false, Fin.isValue]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, add_zero, sub_zero,
    zero_mul]
  simp only [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two,
    of_apply, cons_val_zero, cons_val_one]
  simp only [mul_one, mul_zero, add_zero, zero_add]
  simp only [show (Star.star : ℂ → ℂ) = starRingEnd ℂ from Complex.star_def,
    Complex.mul_conj, Complex.add_re, Complex.ofReal_re]
  ring

private theorem sl2cToLorentzMatrix_orthochronous (A : SL2C) :
    0 < (sl2cToLorentzMatrix A) 0 0 := by
  rw [sl2cToLorentzMatrix_00_eq]
  have hdet : A.val.det = 1 := A.prop
  have hne : A.val ≠ 0 := by
    intro h
    rw [h] at hdet
    simp [det_fin_two] at hdet
  have h1 := Complex.normSq_nonneg (A.val 0 0)
  have h2 := Complex.normSq_nonneg (A.val 0 1)
  have h3 := Complex.normSq_nonneg (A.val 1 0)
  have h4 := Complex.normSq_nonneg (A.val 1 1)
  suffices hpos : 0 < Complex.normSq (A.val 0 0) + Complex.normSq (A.val 0 1) +
      Complex.normSq (A.val 1 0) + Complex.normSq (A.val 1 1) by linarith
  by_contra h_le
  push_neg at h_le
  have hsum : Complex.normSq (A.val 0 0) + Complex.normSq (A.val 0 1) +
      Complex.normSq (A.val 1 0) + Complex.normSq (A.val 1 1) = 0 := by linarith
  have hz00 := Complex.normSq_eq_zero.mp (by linarith : Complex.normSq (A.val 0 0) = 0)
  have hz01 := Complex.normSq_eq_zero.mp (by linarith : Complex.normSq (A.val 0 1) = 0)
  have hz10 := Complex.normSq_eq_zero.mp (by linarith : Complex.normSq (A.val 1 0) = 0)
  have hz11 := Complex.normSq_eq_zero.mp (by linarith : Complex.normSq (A.val 1 1) = 0)
  apply hne
  ext i j; fin_cases i <;> fin_cases j <;> assumption

def sl2c_to_lorentz : SL2C →* RestrictedLorentzGroup where
  toFun A := ⟨sl2cToLorentzMatrix A,
    sl2cToLorentzMatrix_preserves_metric A,
    sl2cToLorentzMatrix_det A,
    sl2cToLorentzMatrix_orthochronous A⟩
  map_one' := by
    apply Subtype.ext
    exact sl2cToLorentzMatrix_one
  map_mul' A B := by
    apply Subtype.ext
    exact sl2cToLorentzMatrix_mul A B

def PoincareCover : Type :=
  MinkowskiSpace × SL2C

instance : Group PoincareCover where
  mul := fun ⟨a, A⟩ ⟨b, B⟩ =>
    ⟨a + lorentzAction (sl2c_to_lorentz A) b, A * B⟩
  mul_assoc := fun ⟨a, A⟩ ⟨b, B⟩ ⟨c, C⟩ => by
    change (⟨a + lorentzAction (sl2c_to_lorentz A) b +
           lorentzAction (sl2c_to_lorentz (A * B)) c, A * B * C⟩ : PoincareCover) =
         ⟨a + lorentzAction (sl2c_to_lorentz A) (b + lorentzAction (sl2c_to_lorentz B) c),
          A * (B * C)⟩
    congr 1
    · simp only [lorentzAction, map_mul, RestrictedLorentzGroup.mul_val,
                  mulVec_add, ← mulVec_mulVec, add_assoc]
    · exact mul_assoc A B C
  one := ⟨0, 1⟩
  one_mul := fun ⟨a, A⟩ => by
    change (⟨0 + lorentzAction (sl2c_to_lorentz 1) a, 1 * A⟩ : PoincareCover) = ⟨a, A⟩
    congr 1
    · simp [lorentzAction, map_one, RestrictedLorentzGroup.one_val, one_mulVec]
    · exact one_mul A
  mul_one := fun ⟨a, A⟩ => by
    change (⟨a + lorentzAction (sl2c_to_lorentz A) 0, A * 1⟩ : PoincareCover) = ⟨a, A⟩
    congr 1
    · simp [lorentzAction, mulVec_zero]
    · exact mul_one A
  inv := fun ⟨a, A⟩ =>
    ⟨-lorentzAction (sl2c_to_lorentz A⁻¹) a, A⁻¹⟩
  inv_mul_cancel := fun ⟨a, A⟩ => by
    change (⟨-lorentzAction (sl2c_to_lorentz A⁻¹) a +
           lorentzAction (sl2c_to_lorentz A⁻¹) a, A⁻¹ * A⟩ : PoincareCover) = ⟨0, 1⟩
    congr 1
    · simp
    · exact inv_mul_cancel A

structure PoincareRep (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  rep : PoincareCover → (H →L[ℂ] H)
  map_mul : ∀ g₁ g₂, rep (g₁ * g₂) = (rep g₁).comp (rep g₂)
  map_one : rep 1 = ContinuousLinearMap.id ℂ H
  isUnitary : ∀ (g : PoincareCover) (x y : H),
    @inner ℂ H _ (rep g x) (rep g y) = @inner ℂ H _ x y

def minkowskiMetricC : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal (fun i => if i = 0 then (-1 : ℂ) else 1)

theorem minkowskiMetricC_sq_eq_one :
    minkowskiMetricC * minkowskiMetricC = (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  unfold minkowskiMetricC
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    by_cases h0 : i = 0
    · subst h0; simp
    · simp [h0]
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

def LorentzGroupC : Type :=
  { Λ : Matrix (Fin 4) (Fin 4) ℂ //
    Λ.transpose * minkowskiMetricC * Λ = minkowskiMetricC ∧ Λ.det = 1 }

theorem LorentzGroupC.one_mem :
    (1 : Matrix (Fin 4) (Fin 4) ℂ).transpose * minkowskiMetricC * 1 = minkowskiMetricC ∧
    (1 : Matrix (Fin 4) (Fin 4) ℂ).det = 1 := by
  refine ⟨?_, ?_⟩
  · simp
  · exact Matrix.det_one

theorem LorentzGroupC.negOne_mem :
    (-1 : Matrix (Fin 4) (Fin 4) ℂ).transpose * minkowskiMetricC * (-1) = minkowskiMetricC ∧
    (-1 : Matrix (Fin 4) (Fin 4) ℂ).det = 1 := by
  refine ⟨?_, ?_⟩
  ·
    rw [Matrix.transpose_neg, Matrix.transpose_one, Matrix.neg_mul, Matrix.mul_neg,
        one_mul, mul_one]
    exact neg_neg minkowskiMetricC
  ·
    rw [Matrix.det_neg, Matrix.det_one, mul_one, Fintype.card_fin]
    norm_num

def LorentzGroupC.one : LorentzGroupC :=
  ⟨1, LorentzGroupC.one_mem⟩

def LorentzGroupC.negOne : LorentzGroupC :=
  ⟨-1, LorentzGroupC.negOne_mem⟩

def jostGenerator : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, Complex.I;
     0, 0, -1, 0;
     0, 1, 0, 0;
     Complex.I, 0, 0, 0]

theorem jostGenerator_sq :
    jostGenerator * jostGenerator = (-1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  unfold jostGenerator
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val_fin_one,
          Matrix.head_cons, Matrix.head_fin_const, Complex.I_sq] <;>
    ring

theorem jostGenerator_eta_antisymm :
    jostGenerator.transpose * minkowskiMetricC + minkowskiMetricC * jostGenerator =
      (0 : Matrix (Fin 4) (Fin 4) ℂ) := by
  unfold jostGenerator minkowskiMetricC
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal_apply,
          Matrix.transpose_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_succ, Matrix.cons_val_fin_one,
          Matrix.head_cons, Matrix.head_fin_const] <;>
    ring

noncomputable def jostPath (t : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (Real.cos (t * Real.pi) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
    (Real.sin (t * Real.pi) : ℂ) • jostGenerator

theorem jostPath_zero :
    jostPath 0 = (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  unfold jostPath
  simp

theorem jostPath_one :
    jostPath 1 = (-1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  unfold jostPath
  rw [one_mul, Real.cos_pi, Real.sin_pi]
  simp

theorem jostPath_continuous : Continuous jostPath := by
  have hc : Continuous (fun t : ℝ => (Real.cos (t * Real.pi) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_cos.comp
      (continuous_id.mul continuous_const))
  have hs : Continuous (fun t : ℝ => (Real.sin (t * Real.pi) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sin.comp
      (continuous_id.mul continuous_const))
  exact (hc.smul continuous_const).add (hs.smul continuous_const)

private lemma jost_aux_AtηA (A η : Matrix (Fin 4) (Fin 4) ℂ)
    (hanti : A.transpose * η + η * A = 0)
    (hsq : A * A = (-1 : Matrix (Fin 4) (Fin 4) ℂ)) :
    A.transpose * η * A = η := by
  have hAtη : A.transpose * η = -(η * A) := by
    have h := hanti
    have := congrArg (· - η * A) h
    simp at this
    exact this
  have h2 : A.transpose * η * A = -(η * A * A) := by
    rw [hAtη]; rw [Matrix.neg_mul]
  rw [h2, Matrix.mul_assoc, hsq, Matrix.mul_neg, Matrix.mul_one]
  exact neg_neg η

private lemma jost_aux_bilinear
    (A η : Matrix (Fin 4) (Fin 4) ℂ) (c s : ℂ)
    (htrig : c * c + s * s = 1)
    (hanti : A.transpose * η + η * A = 0)
    (hAtηA : A.transpose * η * A = η) :
    (c • (1 : Matrix (Fin 4) (Fin 4) ℂ) + s • A.transpose) * η *
      (c • (1 : Matrix (Fin 4) (Fin 4) ℂ) + s • A) = η := by
  have h1 : (c • (1 : Matrix (Fin 4) (Fin 4) ℂ)) * η * (c • (1 : Matrix (Fin 4) (Fin 4) ℂ))
            = (c * c) • η := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
               smul_smul]
  have h2 : (c • (1 : Matrix (Fin 4) (Fin 4) ℂ)) * η * (s • A) = (c * s) • (η * A) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
               smul_smul]
    rw [mul_comm s c]
  have h3 : (s • A.transpose) * η * (c • (1 : Matrix (Fin 4) (Fin 4) ℂ)) =
            (s * c) • (A.transpose * η) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
               smul_smul]
    rw [mul_comm c s]
  have h4 : (s • A.transpose) * η * (s • A) = (s * s) • η := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hAtηA]
  have hexpand :
      (c • (1 : Matrix (Fin 4) (Fin 4) ℂ) + s • A.transpose) * η *
        (c • (1 : Matrix (Fin 4) (Fin 4) ℂ) + s • A) =
      (c • (1 : Matrix (Fin 4) (Fin 4) ℂ)) * η * (c • (1 : Matrix (Fin 4) (Fin 4) ℂ)) +
      (c • (1 : Matrix (Fin 4) (Fin 4) ℂ)) * η * (s • A) +
      (s • A.transpose) * η * (c • (1 : Matrix (Fin 4) (Fin 4) ℂ)) +
      (s • A.transpose) * η * (s • A) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
    abel
  rw [hexpand, h1, h2, h3, h4]
  rw [show s * c = c * s from mul_comm _ _]
  have hanti' : η * A + A.transpose * η = (0 : Matrix (Fin 4) (Fin 4) ℂ) := by
    rw [add_comm]; exact hanti
  have hregroup :
      (c * c) • η + (c * s) • (η * A) + (c * s) • (A.transpose * η) + (s * s) • η =
      ((c * c) • η + (s * s) • η) + ((c * s) • (η * A) + (c * s) • (A.transpose * η)) := by
    abel
  rw [hregroup]
  rw [show (c * s) • (η * A) + (c * s) • (A.transpose * η) =
         (0 : Matrix (Fin 4) (Fin 4) ℂ) from by rw [← smul_add, hanti', smul_zero]]
  rw [add_zero]
  rw [← add_smul, htrig, one_smul]

theorem jostPath_metric_preserve (t : ℝ) :
    (jostPath t).transpose * minkowskiMetricC * jostPath t = minkowskiMetricC := by
  set c : ℂ := (Real.cos (t * Real.pi) : ℂ) with hc_def
  set s : ℂ := (Real.sin (t * Real.pi) : ℂ) with hs_def
  set A : Matrix (Fin 4) (Fin 4) ℂ := jostGenerator with hA_def
  set η : Matrix (Fin 4) (Fin 4) ℂ := minkowskiMetricC with hη_def
  have hanti : A.transpose * η + η * A = (0 : Matrix (Fin 4) (Fin 4) ℂ) :=
    jostGenerator_eta_antisymm
  have hsq : A * A = (-1 : Matrix (Fin 4) (Fin 4) ℂ) := jostGenerator_sq
  have hAtηA : A.transpose * η * A = η := jost_aux_AtηA A η hanti hsq
  have hAtη : A.transpose * η = -(η * A) := by
    have := congrArg (· - η * A) hanti
    simp at this
    exact this
  have htrig : c * c + s * s = (1 : ℂ) := by
    have hreal : Real.cos (t * Real.pi) ^ 2 + Real.sin (t * Real.pi) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    have h : ((Real.cos (t * Real.pi) : ℂ)) ^ 2 + ((Real.sin (t * Real.pi) : ℂ)) ^ 2 = 1 := by
      exact_mod_cast hreal
    show (Real.cos (t * Real.pi) : ℂ) * (Real.cos (t * Real.pi) : ℂ) +
         (Real.sin (t * Real.pi) : ℂ) * (Real.sin (t * Real.pi) : ℂ) = 1
    have h' : (Real.cos (t * Real.pi) : ℂ) * (Real.cos (t * Real.pi) : ℂ) +
              (Real.sin (t * Real.pi) : ℂ) * (Real.sin (t * Real.pi) : ℂ) =
              ((Real.cos (t * Real.pi) : ℂ)) ^ 2 + ((Real.sin (t * Real.pi) : ℂ)) ^ 2 := by ring
    rw [h']; exact h
  show (jostPath t).transpose * η * jostPath t = η
  have hpath : jostPath t = c • (1 : Matrix (Fin 4) (Fin 4) ℂ) + s • A := rfl
  rw [hpath, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.transpose_one]
  exact jost_aux_bilinear A η c s htrig hanti hAtηA

private theorem jostPath_eq_explicit (t : ℝ) :
    jostPath t = !![(Real.cos (t * Real.pi) : ℂ), 0, 0,
                       (Real.sin (t * Real.pi) : ℂ) * Complex.I;
                    0, (Real.cos (t * Real.pi) : ℂ),
                       -(Real.sin (t * Real.pi) : ℂ), 0;
                    0, (Real.sin (t * Real.pi) : ℂ),
                       (Real.cos (t * Real.pi) : ℂ), 0;
                    (Real.sin (t * Real.pi) : ℂ) * Complex.I, 0, 0,
                       (Real.cos (t * Real.pi) : ℂ)] := by
  unfold jostPath jostGenerator
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ,
          Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]

theorem jostPath_det_eq_one (t : ℝ) : (jostPath t).det = 1 := by
  rw [jostPath_eq_explicit]
  set c : ℂ := (Real.cos (t * Real.pi) : ℂ) with hc_def
  set s : ℂ := (Real.sin (t * Real.pi) : ℂ) with hs_def
  have htrig : c * c + s * s = (1 : ℂ) := by
    have hreal : Real.cos (t * Real.pi) ^ 2 + Real.sin (t * Real.pi) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    have hC : ((Real.cos (t * Real.pi) : ℂ)) ^ 2 +
              ((Real.sin (t * Real.pi) : ℂ)) ^ 2 = 1 := by exact_mod_cast hreal
    have h' : (Real.cos (t * Real.pi) : ℂ) * (Real.cos (t * Real.pi) : ℂ) +
              (Real.sin (t * Real.pi) : ℂ) * (Real.sin (t * Real.pi) : ℂ) =
              ((Real.cos (t * Real.pi) : ℂ)) ^ 2 +
              ((Real.sin (t * Real.pi) : ℂ)) ^ 2 := by ring
    show (Real.cos (t * Real.pi) : ℂ) * (Real.cos (t * Real.pi) : ℂ) +
         (Real.sin (t * Real.pi) : ℂ) * (Real.sin (t * Real.pi) : ℂ) = 1
    rw [h']; exact hC
  have hI2 : Complex.I ^ 2 = -1 := by rw [sq]; exact Complex.I_mul_I
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply,
        Fin.succAbove, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_succ, Matrix.cons_val_fin_one, Matrix.head_cons,
        Matrix.head_fin_const]
  linear_combination (c * c + s * s + 1) * htrig - (s * s * (c * c + s * s)) * hI2

theorem negI_in_identityComponent :
    ∃ (γ : ℝ → LorentzGroupC),
      (γ 0 = LorentzGroupC.one) ∧ (γ 1 = LorentzGroupC.negOne) ∧
      Continuous (fun t => (γ t).val) := by
  refine ⟨fun t => ⟨jostPath t,
                    jostPath_metric_preserve t,
                    jostPath_det_eq_one t⟩, ?_, ?_, ?_⟩
  ·
    apply Subtype.ext
    show jostPath 0 = (1 : Matrix (Fin 4) (Fin 4) ℂ)
    exact jostPath_zero
  ·
    apply Subtype.ext
    show jostPath 1 = (-1 : Matrix (Fin 4) (Fin 4) ℂ)
    exact jostPath_one
  ·
    exact jostPath_continuous

namespace PhysProof
assert_no_sorry PoincareCover
assert_no_sorry PoincareGroup
assert_no_sorry SL2C
assert_no_sorry lorentzAction
assert_no_sorry sl2cToLorentzMatrix_det
assert_no_sorry sl2cToLorentzMatrix_mul
assert_no_sorry sl2cToLorentzMatrix_orthochronous
assert_no_sorry sl2cToLorentzMatrix_preserves_metric
assert_no_sorry jostPath_metric_preserve
assert_no_sorry negI_in_identityComponent
end PhysProof
