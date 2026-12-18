import PhysProof.Physics.QFT.FreeField.PoincareActionLaw
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Poincare Fourier Action — The inverse affine pullback in `poincareActTestFn` becomes a positive translation phase and the transpose Lorentz action on Fourier variables. -/

noncomputable section

open MeasureTheory FourierTransform Real
open scoped RealInnerProductSpace
open Matrix

namespace PhysProof.PoincareFourierAction

section General

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem fourierInv_comp_inverse_affine (A : V ≃L[ℝ] V)
    (hA : MeasurePreserving A volume volume) (a p : V) (f : V → ℂ) :
    𝓕⁻ (fun x => f (A.symm (x - a))) p =
      Complex.exp ((2 * π * ⟪a, p⟫ : ℝ) * Complex.I) *
        𝓕⁻ f (A.toContinuousLinearMap.adjoint p) := by
  simp only [Real.fourierInv_eq', smul_eq_mul]
  calc
    (∫ x, Complex.exp ((2 * π * ⟪x, p⟫ : ℝ) * Complex.I) * f (A.symm (x - a))) =
        ∫ x, Complex.exp ((2 * π * ⟪x + a, p⟫ : ℝ) * Complex.I) * f (A.symm x) := by
      rw [← integral_add_right_eq_self
        (fun x => Complex.exp ((2 * π * ⟪x, p⟫ : ℝ) * Complex.I) *
          f (A.symm (x - a))) a]
      simp only [add_sub_cancel_right]
    _ = ∫ x, Complex.exp ((2 * π * ⟪A x + a, p⟫ : ℝ) * Complex.I) * f x := by
      rw [← hA.integral_comp A.toHomeomorph.measurableEmbedding]
      simp only [A.symm_apply_apply]
    _ = Complex.exp ((2 * π * ⟪a, p⟫ : ℝ) * Complex.I) *
        ∫ x, Complex.exp ((2 * π * ⟪x, A.toContinuousLinearMap.adjoint p⟫ : ℝ) *
          Complex.I) * f x := by
      have hpoint : ∀ x : V,
          Complex.exp ((2 * π * ⟪A x + a, p⟫ : ℝ) * Complex.I) * f x =
          Complex.exp ((2 * π * ⟪a, p⟫ : ℝ) * Complex.I) *
            (Complex.exp ((2 * π * ⟪x, A.toContinuousLinearMap.adjoint p⟫ : ℝ) *
              Complex.I) * f x) := by
        intro x
        have hi : ⟪A x, p⟫ = ⟪x, A.toContinuousLinearMap.adjoint p⟫ :=
          (A.toContinuousLinearMap.adjoint_inner_right x p).symm
        rw [inner_add_left, hi]
        rw [show ((2 * π * (⟪x, A.toContinuousLinearMap.adjoint p⟫ + ⟪a, p⟫) : ℝ) : ℂ) *
            Complex.I = ((2 * π * ⟪a, p⟫ : ℝ) : ℂ) * Complex.I +
              ((2 * π * ⟪x, A.toContinuousLinearMap.adjoint p⟫ : ℝ) : ℂ) * Complex.I by
          push_cast; ring]
        rw [Complex.exp_add, mul_assoc]
      simp_rw [hpoint]
      exact MeasureTheory.integral_const_mul _ _

end General

def lorentzLinearEquiv (Λ : RestrictedLorentzGroup) :
    MinkowskiSpace ≃ₗ[ℝ] MinkowskiSpace where
  toFun := Λ.val.mulVec
  invFun := (Λ⁻¹).val.mulVec
  left_inv x := by
    rw [Matrix.mulVec_mulVec, ← RestrictedLorentzGroup.mul_val, inv_mul_cancel]
    simp
  right_inv x := by
    rw [Matrix.mulVec_mulVec, ← RestrictedLorentzGroup.mul_val, mul_inv_cancel]
    simp
  map_add' := Matrix.mulVec_add _
  map_smul' := by intro c x; exact Matrix.mulVec_smul _ _ _

def lorentzEuclidean (Λ : RestrictedLorentzGroup) :
    EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).trans
    ((lorentzLinearEquiv Λ).toContinuousLinearEquiv.trans
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm)

@[simp] theorem lorentzEuclidean_apply (Λ : RestrictedLorentzGroup)
    (x : EuclideanSpace ℝ (Fin 4)) :
    lorentzEuclidean Λ x = WithLp.toLp 2 (Λ.val *ᵥ WithLp.ofLp x) := rfl

@[simp] theorem lorentzEuclidean_symm_apply (Λ : RestrictedLorentzGroup)
    (x : EuclideanSpace ℝ (Fin 4)) :
    (lorentzEuclidean Λ).symm x = WithLp.toLp 2 ((Λ⁻¹).val *ᵥ WithLp.ofLp x) := rfl

theorem lorentzEuclidean_measurePreserving (Λ : RestrictedLorentzGroup) :
    MeasurePreserving (lorentzEuclidean Λ) volume volume := by
  have hmat : MeasurePreserving (fun x : Fin 4 → ℝ => Λ.val *ᵥ x) volume volume := by
    refine ⟨(Λ.val.mulVecLin.toContinuousLinearMap.continuous).measurable, ?_⟩
    have h := Real.map_matrix_volume_pi_eq_smul_volume_pi
      (show Λ.val.det ≠ 0 by rw [Λ.prop.2.1]; norm_num)
    change Measure.map (fun x : Fin 4 → ℝ => Λ.val *ᵥ x) volume = _ at h
    simpa [Λ.prop.2.1] using h
  exact (PiLp.volume_preserving_toLp (Fin 4)).comp
    (hmat.comp (PiLp.volume_preserving_ofLp (Fin 4)))

theorem lorentzEuclidean_adjoint_apply (Λ : RestrictedLorentzGroup)
    (p : EuclideanSpace ℝ (Fin 4)) :
    (lorentzEuclidean Λ).toContinuousLinearMap.adjoint p =
      WithLp.toLp 2 (Λ.val.transpose *ᵥ WithLp.ofLp p) := by
  apply ext_inner_left ℝ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪lorentzEuclidean Λ x, p⟫ =
    ⟪x, WithLp.toLp 2 (Λ.val.transpose *ᵥ WithLp.ofLp p)⟫
  rw [lorentzEuclidean_apply]
  change (∑ i, p i * (Λ.val *ᵥ WithLp.ofLp x) i) =
    ∑ i, (Λ.val.transpose *ᵥ WithLp.ofLp p) i * x i
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  funext i
  congr 1
  funext j
  simp only [Matrix.transpose_apply]
  ring

theorem fourierInv_poincareActTestFn (g : PoincareCover) (f : SchwartzSpace4)
    (p : EuclideanSpace ℝ (Fin 4)) :
    𝓕⁻ (fun x => (poincareActTestFn g f x : ℂ)) p =
      Complex.exp ((2 * π * ⟪WithLp.toLp 2 g.1, p⟫ : ℝ) * Complex.I) *
        𝓕⁻ (fun x => (f x : ℂ))
          (WithLp.toLp 2 ((sl2c_to_lorentz g.2).val.transpose *ᵥ WithLp.ofLp p)) := by
  have hfun : (fun x => (poincareActTestFn g f x : ℂ)) =
      (fun x => (f ((lorentzEuclidean (sl2c_to_lorentz g.2)).symm
        (x - WithLp.toLp 2 g.1)) : ℂ)) := by
    funext x
    rfl
  rw [hfun]
  simpa only [lorentzEuclidean_adjoint_apply] using
    fourierInv_comp_inverse_affine (lorentzEuclidean (sl2c_to_lorentz g.2))
      (lorentzEuclidean_measurePreserving _) (WithLp.toLp 2 g.1) p
      (fun x => (f x : ℂ))

theorem fourierInv_translation (a : MinkowskiSpace) (f : SchwartzSpace4)
    (p : EuclideanSpace ℝ (Fin 4)) :
    𝓕⁻ (fun x => (poincareActTestFn (a, (1 : SL2C)) f x : ℂ)) p =
      Complex.exp ((2 * π * ⟪WithLp.toLp 2 a, p⟫ : ℝ) * Complex.I) *
        𝓕⁻ (fun x => (f x : ℂ)) p := by
  simpa using fourierInv_poincareActTestFn (a, (1 : SL2C)) f p

example (f : SchwartzSpace4) (p : EuclideanSpace ℝ (Fin 4)) :
    𝓕⁻ (fun x => (poincareActTestFn 1 f x : ℂ)) p =
      𝓕⁻ (fun x => (f x : ℂ)) p := by
  simp

theorem quarter_period_phase :
    Complex.exp ((2 * π * (1 / 4 : ℝ) : ℝ) * Complex.I) = Complex.I := by
  have hphase : ((2 * π * (1 / 4 : ℝ) : ℝ) : ℂ) * Complex.I =
      (π : ℂ) / 2 * Complex.I := by
    push_cast
    ring
  rw [hphase]
  exact Complex.exp_pi_div_two_mul_I

def rationalBoost : RestrictedLorentzGroup :=
  sl2c_to_lorentz (⟨!![(2 : ℂ), 0; 0, 1 / 2], by
    norm_num [Matrix.det_fin_two]⟩ : SL2C)

theorem rationalBoost_matrix : rationalBoost.val =
    !![(17 / 8 : ℝ), 0, 0, 15 / 8;
       0, 1, 0, 0;
       0, 0, 1, 0;
       15 / 8, 0, 0, 17 / 8] := by
  change sl2cToLorentzMatrix (⟨!![(2 : ℂ), 0; 0, 1 / 2], by
    norm_num [Matrix.det_fin_two]⟩ : SL2C) = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sl2cToLorentzMatrix,
      fromHermitian2, sl2cAct, toHermitian2, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Fin.ext_iff]

theorem rationalBoost_transpose_ne_inverse :
    rationalBoost.val.transpose ≠ (rationalBoost⁻¹).val := by
  intro h
  have hmul : rationalBoost.val.transpose * rationalBoost.val = 1 := by
    rw [h, ← RestrictedLorentzGroup.mul_val, inv_mul_cancel]
    rfl
  have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 0) hmul
  norm_num [rationalBoost_matrix, Matrix.mul_apply, Fin.sum_univ_succ] at h00

assert_pure_kernel fourierInv_comp_inverse_affine
assert_pure_kernel lorentzEuclidean_measurePreserving
assert_pure_kernel lorentzEuclidean_adjoint_apply
assert_pure_kernel fourierInv_poincareActTestFn
assert_pure_kernel fourierInv_translation
assert_pure_kernel quarter_period_phase
assert_pure_kernel rationalBoost_matrix
assert_pure_kernel rationalBoost_transpose_ne_inverse

end PhysProof.PoincareFourierAction
