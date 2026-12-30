import PhysProof.Physics.QFT.Axioms.PoincareGroup
import PhysProof.Physics.Gravity.ClausiusHorizon
import PhysProof.Analysis.ComplexAnalysis.RealAxisGluing
import PhysProof.Analysis.ComplexAnalysis.Residues.ResidueCalcOnRectangles
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! Unruh-DeWitt Detector — Rindler KMS detailed balance, 4D Planck spectrum, and equilibration for the given massless correlation function and rate equation (hode, not derived from a field). -/

noncomputable section

open Filter Topology MeasureTheory Set Complex
open scoped Interval

namespace PhysProof.Physics.QFT.Axioms.UnruhDeWittDetector

section RindlerWorldlineAndKMS

def rindlerWorldline (a τ : ℝ) : MinkowskiSpace :=
  ![Real.sinh (a * τ) / a, Real.cosh (a * τ) / a, 0, 0]

def xBoostMatrix (s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.cosh s, Real.sinh s, 0, 0;
     Real.sinh s, Real.cosh s, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1]

theorem xBoostMatrix_mulVec_rindler {a : ℝ} (ha : 0 < a) (τ : ℝ) :
    0 < a⁻¹ ∧ Matrix.mulVec (xBoostMatrix (a * τ)) ![0, a⁻¹, 0, 0] = rindlerWorldline a τ := by
  refine ⟨inv_pos.mpr ha, ?_⟩
  ext i
  fin_cases i <;>
    simp [xBoostMatrix, rindlerWorldline, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      div_eq_mul_inv]

theorem rindlerWorldline_mem_rightWedge {a : ℝ} (ha : 0 < a) (τ : ℝ) :
    |rindlerWorldline a τ 0| < rindlerWorldline a τ 1 := by
  change |Real.sinh (a * τ) / a| < Real.cosh (a * τ) / a
  rw [abs_div, abs_of_pos ha]
  refine div_lt_div_of_pos_right ?_ ha
  have hsq : Real.cosh (a * τ) ^ 2 - Real.sinh (a * τ) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq (a * τ)
  have hpos : 0 < Real.cosh (a * τ) := Real.cosh_pos (a * τ)
  rw [abs_lt]
  constructor <;> nlinarith

theorem rindlerWorldline_fourVelocity {a : ℝ} (ha : 0 < a) (τ : ℝ) :
    HasDerivAt (rindlerWorldline a) ![Real.cosh (a * τ), Real.sinh (a * τ), 0, 0] τ ∧
    lorentzInner ![Real.cosh (a * τ), Real.sinh (a * τ), 0, 0]
      ![Real.cosh (a * τ), Real.sinh (a * τ), 0, 0] = -1 := by
  constructor
  · rw [hasDerivAt_pi]
    intro i
    have hlin : HasDerivAt (fun s => a * s) a τ := by
      simpa only [mul_one] using (hasDerivAt_id' τ).const_mul a
    fin_cases i
    · have hd := ((Real.hasDerivAt_sinh (a * τ)).comp τ hlin).div_const a
      exact hd.congr_deriv (mul_div_cancel_right₀ _ ha.ne')
    · have hd := ((Real.hasDerivAt_cosh (a * τ)).comp τ hlin).div_const a
      exact hd.congr_deriv (mul_div_cancel_right₀ _ ha.ne')
    · exact hasDerivAt_const τ (0 : ℝ)
    · exact hasDerivAt_const τ (0 : ℝ)
  · simp only [lorentzInner, dotProduct, minkowskiMetric, Matrix.mulVec_diagonal,
      Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue, ite_true,
      Fin.reduceEq, ite_false]
    nlinarith [Real.cosh_sq_sub_sinh_sq (a * τ)]

theorem rindlerWorldline_fourAcceleration (a τ : ℝ) :
    HasDerivAt (fun s => (![Real.cosh (a * s), Real.sinh (a * s), 0, 0] : MinkowskiSpace))
      ![a * Real.sinh (a * τ), a * Real.cosh (a * τ), 0, 0] τ ∧
    lorentzInner ![a * Real.sinh (a * τ), a * Real.cosh (a * τ), 0, 0]
      ![a * Real.sinh (a * τ), a * Real.cosh (a * τ), 0, 0] = a ^ 2 := by
  constructor
  · rw [hasDerivAt_pi]
    intro i
    have hlin : HasDerivAt (fun s => a * s) a τ := by
      simpa only [mul_one] using (hasDerivAt_id' τ).const_mul a
    fin_cases i
    · exact ((Real.hasDerivAt_cosh (a * τ)).comp τ hlin).congr_deriv (mul_comm _ _)
    · exact ((Real.hasDerivAt_sinh (a * τ)).comp τ hlin).congr_deriv (mul_comm _ _)
    · exact hasDerivAt_const τ (0 : ℝ)
    · exact hasDerivAt_const τ (0 : ℝ)
  · simp only [lorentzInner, dotProduct, minkowskiMetric, Matrix.mulVec_diagonal,
      Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue, ite_true,
      Fin.reduceEq, ite_false]
    nlinarith [Real.cosh_sq_sub_sinh_sq (a * τ)]

theorem rindlerWorldline_properAccel_magnitude {a : ℝ} (ha : 0 < a) (τ : ℝ) :
    0 ≤ lorentzInner ![a * Real.sinh (a * τ), a * Real.cosh (a * τ), 0, 0]
      ![a * Real.sinh (a * τ), a * Real.cosh (a * τ), 0, 0] ∧
    Real.sqrt (lorentzInner ![a * Real.sinh (a * τ), a * Real.cosh (a * τ), 0, 0]
      ![a * Real.sinh (a * τ), a * Real.cosh (a * τ), 0, 0]) = a := by
  rw [(rindlerWorldline_fourAcceleration a τ).2]
  exact ⟨sq_nonneg a, Real.sqrt_sq ha.le⟩

theorem rindlerWorldline_invariant_interval {a : ℝ} (ha : 0 < a) (τ₁ τ₂ : ℝ) :
    lorentzInner (rindlerWorldline a τ₁ - rindlerWorldline a τ₂)
      (rindlerWorldline a τ₁ - rindlerWorldline a τ₂) =
      -(4 / a ^ 2) * Real.sinh (a * (τ₁ - τ₂) / 2) ^ 2 := by
  simp only [lorentzInner, dotProduct, minkowskiMetric, Matrix.mulVec_diagonal,
    rindlerWorldline, Pi.sub_apply, Fin.sum_univ_four, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, Fin.isValue, ite_true, Fin.reduceEq, ite_false, sub_self,
    mul_zero, add_zero, neg_one_mul, one_mul]
  have h1 := Real.cosh_sq_sub_sinh_sq (a * τ₁)
  have h2 := Real.cosh_sq_sub_sinh_sq (a * τ₂)
  have hsub : Real.cosh (a * (τ₁ - τ₂)) =
      Real.cosh (a * τ₁) * Real.cosh (a * τ₂) - Real.sinh (a * τ₁) * Real.sinh (a * τ₂) := by
    rw [mul_sub, Real.cosh_sub]
  have hhalf : Real.cosh (a * (τ₁ - τ₂)) = 1 + 2 * Real.sinh (a * (τ₁ - τ₂) / 2) ^ 2 := by
    have h2m := Real.cosh_two_mul (a * (τ₁ - τ₂) / 2)
    have h2x : 2 * (a * (τ₁ - τ₂) / 2) = a * (τ₁ - τ₂) := by ring
    rw [h2x] at h2m
    nlinarith [h2m, Real.cosh_sq_sub_sinh_sq (a * (τ₁ - τ₂) / 2)]
  rw [hhalf] at hsub
  have hnum : -((Real.sinh (a * τ₁) - Real.sinh (a * τ₂)) *
        (Real.sinh (a * τ₁) - Real.sinh (a * τ₂))) +
      (Real.cosh (a * τ₁) - Real.cosh (a * τ₂)) *
        (Real.cosh (a * τ₁) - Real.cosh (a * τ₂)) =
      -4 * Real.sinh (a * (τ₁ - τ₂) / 2) ^ 2 := by
    linear_combination h1 + h2 + 2 * hsub
  calc -(Real.sinh (a * τ₁) / a - Real.sinh (a * τ₂) / a) *
          (Real.sinh (a * τ₁) / a - Real.sinh (a * τ₂) / a) +
        (Real.cosh (a * τ₁) / a - Real.cosh (a * τ₂) / a) *
          (Real.cosh (a * τ₁) / a - Real.cosh (a * τ₂) / a)
      = (-((Real.sinh (a * τ₁) - Real.sinh (a * τ₂)) *
            (Real.sinh (a * τ₁) - Real.sinh (a * τ₂))) +
          (Real.cosh (a * τ₁) - Real.cosh (a * τ₂)) *
            (Real.cosh (a * τ₁) - Real.cosh (a * τ₂))) / a ^ 2 := by
        field_simp [ha.ne']
    _ = (-4 * Real.sinh (a * (τ₁ - τ₂) / 2) ^ 2) / a ^ 2 := by rw [hnum]
    _ = -(4 / a ^ 2) * Real.sinh (a * (τ₁ - τ₂) / 2) ^ 2 := by ring

theorem boost_kms_to_properTime_kms {a : ℝ} (ha : 0 < a) {F : ℂ → ℂ}
    (hcont : ContinuousOn F {s : ℂ | 0 ≤ s.im ∧ s.im ≤ 2 * Real.pi})
    (hdiff : ∀ s : ℂ, 0 < s.im → s.im < 2 * Real.pi → DifferentiableAt ℂ F s)
    (hbdd : ∃ C : ℝ, ∀ s : ℂ, 0 ≤ s.im → s.im ≤ 2 * Real.pi → ‖F s‖ ≤ C)
    (hkms : ∀ s : ℝ, F ((s : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * I) = F ((-s : ℝ) : ℂ)) :
    let βU : ℝ := 2 * Real.pi / a
    let W : ℂ → ℂ := fun z => F ((-(a : ℂ)) * z)
    βU * PhysProof.ClausiusHorizon.unruhTemperature 1 a = 1 ∧
    ContinuousOn W {z : ℂ | -βU ≤ z.im ∧ z.im ≤ 0} ∧
    (∀ z : ℂ, -βU < z.im → z.im < 0 → DifferentiableAt ℂ W z) ∧
    (∃ C : ℝ, ∀ z : ℂ, -βU ≤ z.im → z.im ≤ 0 → ‖W z‖ ≤ C) ∧
    (∀ τ : ℝ, W ((τ : ℂ) - (βU : ℂ) * I) = W ((-τ : ℝ) : ℂ)) := by
  intro βU W
  have hβa : βU * a = 2 * Real.pi := div_mul_cancel₀ _ ha.ne'
  have him : ∀ z : ℂ, ((-(a : ℂ)) * z).im = -a * z.im := fun z => by
    simp [Complex.mul_im]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [βU, PhysProof.ClausiusHorizon.unruhTemperature]
    field_simp [ha.ne', Real.pi_pos.ne']
  · refine hcont.comp (continuous_const.mul continuous_id).continuousOn fun z hz => ?_
    change 0 ≤ ((-(a : ℂ)) * z).im ∧ ((-(a : ℂ)) * z).im ≤ 2 * Real.pi
    rw [him]
    exact ⟨by nlinarith [hz.2], by nlinarith [hz.1, hβa]⟩
  · intro z hlo hhi
    have h1 : 0 < ((-(a : ℂ)) * z).im := by rw [him]; nlinarith
    have h2 : ((-(a : ℂ)) * z).im < 2 * Real.pi := by rw [him]; nlinarith [hβa]
    exact (hdiff _ h1 h2).comp z ((differentiableAt_id).const_mul (-(a : ℂ)))
  · obtain ⟨C, hC⟩ := hbdd
    refine ⟨C, fun z hlo hhi => ?_⟩
    apply hC
    · rw [him]; nlinarith
    · rw [him]; nlinarith [hβa]
  · intro τ
    change F ((-(a : ℂ)) * ((τ : ℂ) - (βU : ℂ) * I)) = F ((-(a : ℂ)) * ((-τ : ℝ) : ℂ))
    have harg1 : (-(a : ℂ)) * ((τ : ℂ) - (βU : ℂ) * I) =
        ((-(a * τ) : ℝ) : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
      nlinarith [hβa]
    have harg2 : (-(a : ℂ)) * ((-τ : ℝ) : ℂ) = (((-(-(a * τ))) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [harg1, harg2]
    exact hkms (-(a * τ))

end RindlerWorldlineAndKMS

section GeneralKMSDetailedBalance

def detectorResponse (W : ℂ → ℂ) (Ω : ℝ) : ℂ :=
  ∫ τ : ℝ, Complex.exp (-I * (Ω : ℂ) * (τ : ℂ)) * W (τ : ℂ)

def stripResponse (W : ℂ → ℂ) (Ω ε : ℝ) : ℂ :=
  ∫ τ : ℝ,
    Complex.exp (-I * (Ω : ℂ) * ((τ : ℂ) - (ε : ℂ) * I)) * W ((τ : ℂ) - (ε : ℂ) * I)

def regResponse (W : ℂ → ℂ) (Ω ε : ℝ) : ℂ :=
  ∫ τ : ℝ, Complex.exp (-I * (Ω : ℂ) * (τ : ℂ)) * W ((τ : ℂ) - (ε : ℂ) * I)

theorem stripResponse_eq_exp_mul_regResponse (W : ℂ → ℂ) (Ω ε : ℝ) :
    stripResponse W Ω ε = ((Real.exp (-(Ω * ε)) : ℝ) : ℂ) * regResponse W Ω ε := by
  unfold stripResponse regResponse
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
  dsimp only
  have hexp : Complex.exp (-I * (Ω : ℂ) * ((τ : ℂ) - (ε : ℂ) * I)) =
      ((Real.exp (-(Ω * ε)) : ℝ) : ℂ) * Complex.exp (-I * (Ω : ℂ) * (τ : ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp
  rw [hexp, mul_assoc]

theorem regResponse_eq_exp_mul_stripResponse (W : ℂ → ℂ) (Ω ε : ℝ) :
    regResponse W Ω ε = ((Real.exp (Ω * ε) : ℝ) : ℂ) * stripResponse W Ω ε := by
  rw [stripResponse_eq_exp_mul_regResponse, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]

theorem horizontal_integral_sub_eq_of_boundary_tendsto {g : ℂ → ℂ} {y₁ y₂ : ℝ} {L : ℂ}
    (hint₁ : Integrable (fun x : ℝ => g ((x : ℂ) + (y₁ : ℂ) * I)))
    (hint₂ : Integrable (fun x : ℝ => g ((x : ℂ) + (y₂ : ℂ) * I)))
    (hbdy : Tendsto (fun R : ℝ => PhysProof.RealAxisGluing.boundary g (-R) R y₁ y₂)
      atTop (𝓝 L))
    (hright : Tendsto (fun R : ℝ => ∫ y in y₁..y₂, g ((R : ℂ) + (y : ℂ) * I)) atTop (𝓝 0))
    (hleft : Tendsto (fun R : ℝ => ∫ y in y₁..y₂, g (((-R : ℝ) : ℂ) + (y : ℂ) * I))
      atTop (𝓝 0)) :
    (∫ x : ℝ, g ((x : ℂ) + (y₁ : ℂ) * I)) - (∫ x : ℝ, g ((x : ℂ) + (y₂ : ℂ) * I)) = L := by
  have h1 : Tendsto (fun R : ℝ => ∫ x in (-R)..R, g ((x : ℂ) + (y₁ : ℂ) * I))
      atTop (𝓝 (∫ x : ℝ, g ((x : ℂ) + (y₁ : ℂ) * I))) :=
    intervalIntegral_tendsto_integral hint₁ tendsto_neg_atTop_atBot tendsto_id
  have h2 : Tendsto (fun R : ℝ => ∫ x in (-R)..R, g ((x : ℂ) + (y₂ : ℂ) * I))
      atTop (𝓝 (∫ x : ℝ, g ((x : ℂ) + (y₂ : ℂ) * I))) :=
    intervalIntegral_tendsto_integral hint₂ tendsto_neg_atTop_atBot tendsto_id
  have hvert : Tendsto (fun R : ℝ =>
      I * (∫ y in y₁..y₂, g ((R : ℂ) + (y : ℂ) * I)) -
        I * (∫ y in y₁..y₂, g (((-R : ℝ) : ℂ) + (y : ℂ) * I))) atTop (𝓝 0) := by
    simpa only [mul_zero, sub_self] using (hright.const_mul I).sub (hleft.const_mul I)
  have hdiff : Tendsto (fun R : ℝ =>
      PhysProof.RealAxisGluing.boundary g (-R) R y₁ y₂) atTop
      (𝓝 ((∫ x : ℝ, g ((x : ℂ) + (y₁ : ℂ) * I)) -
        (∫ x : ℝ, g ((x : ℂ) + (y₂ : ℂ) * I)))) := by
    have hcomb := (h1.sub h2).add hvert
    rw [add_zero] at hcomb
    refine hcomb.congr fun R => ?_
    unfold PhysProof.RealAxisGluing.boundary
    ring
  exact tendsto_nhds_unique hdiff hbdy

theorem horizontal_integral_eq_of_strip_holomorphic {g : ℂ → ℂ} {y₁ y₂ : ℝ} (hy : y₁ < y₂)
    (hcont : ContinuousOn g {z : ℂ | y₁ ≤ z.im ∧ z.im ≤ y₂})
    (hdiff : ∀ z : ℂ, y₁ < z.im → z.im < y₂ → DifferentiableAt ℂ g z)
    (hint₁ : Integrable (fun x : ℝ => g ((x : ℂ) + (y₁ : ℂ) * I)))
    (hint₂ : Integrable (fun x : ℝ => g ((x : ℂ) + (y₂ : ℂ) * I)))
    (hright : Tendsto (fun R : ℝ => ∫ y in y₁..y₂, g ((R : ℂ) + (y : ℂ) * I)) atTop (𝓝 0))
    (hleft : Tendsto (fun R : ℝ => ∫ y in y₁..y₂, g (((-R : ℝ) : ℂ) + (y : ℂ) * I))
      atTop (𝓝 0)) :
    (∫ x : ℝ, g ((x : ℂ) + (y₁ : ℂ) * I)) = ∫ x : ℝ, g ((x : ℂ) + (y₂ : ℂ) * I) := by
  have hbdy : Tendsto (fun R : ℝ => PhysProof.RealAxisGluing.boundary g (-R) R y₁ y₂)
      atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    symm
    have hrect_c : ContinuousOn g ([[-R, R]] ×ℂ [[y₁, y₂]]) := by
      refine hcont.mono fun z hz => ?_
      rw [mem_reProdIm, uIcc_of_le hy.le] at hz
      exact hz.2
    have hrect_d : DifferentiableOn ℂ g (Ioo (-R) R ×ℂ Ioo y₁ y₂) := by
      intro z hz
      exact (hdiff z hz.2.1 hz.2.2).differentiableWithinAt
    let z₁ : ℂ := ((-R : ℝ) : ℂ) + (y₁ : ℂ) * I
    let z₂ : ℂ := (R : ℂ) + (y₂ : ℂ) * I
    have hz₁re : z₁.re = -R := by simp [z₁]
    have hz₁im : z₁.im = y₁ := by simp [z₁]
    have hz₂re : z₂.re = R := by simp [z₂]
    have hz₂im : z₂.im = y₂ := by simp [z₂]
    have h0 := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn g z₁ z₂
      (by rwa [hz₁re, hz₁im, hz₂re, hz₂im])
      (by
        rw [hz₁re, hz₁im, hz₂re, hz₂im, min_eq_left (by linarith : -R ≤ R),
          max_eq_right (by linarith : -R ≤ R), min_eq_left hy.le, max_eq_right hy.le]
        exact hrect_d)
    rw [hz₁re, hz₁im, hz₂re, hz₂im] at h0
    simpa only [PhysProof.RealAxisGluing.boundary, smul_eq_mul] using h0
  exact sub_eq_zero.mp
    (horizontal_integral_sub_eq_of_boundary_tendsto hint₁ hint₂ hbdy hright hleft)

theorem kms_detailed_balance_closed_strip {β : ℝ} (hβ : 0 < β) (Ω : ℝ) {W : ℂ → ℂ}
    (hcont : ContinuousOn W {z : ℂ | -β ≤ z.im ∧ z.im ≤ 0})
    (hdiff : ∀ z : ℂ, -β < z.im → z.im < 0 → DifferentiableAt ℂ W z)
    (hint₀ : Integrable (fun τ : ℝ => Complex.exp (-I * (Ω : ℂ) * (τ : ℂ)) * W (τ : ℂ)))
    (hintβ : Integrable (fun τ : ℝ =>
      Complex.exp (-I * (Ω : ℂ) * ((τ : ℂ) - (β : ℂ) * I)) * W ((τ : ℂ) - (β : ℂ) * I)))
    (hright : Tendsto (fun R : ℝ => ∫ y in (-β)..0,
      Complex.exp (-I * (Ω : ℂ) * ((R : ℂ) + (y : ℂ) * I)) * W ((R : ℂ) + (y : ℂ) * I))
      atTop (𝓝 0))
    (hleft : Tendsto (fun R : ℝ => ∫ y in (-β)..0,
      Complex.exp (-I * (Ω : ℂ) * (((-R : ℝ) : ℂ) + (y : ℂ) * I)) *
        W (((-R : ℝ) : ℂ) + (y : ℂ) * I)) atTop (𝓝 0))
    (hkms : ∀ τ : ℝ, W ((τ : ℂ) - (β : ℂ) * I) = W ((-τ : ℝ) : ℂ)) :
    detectorResponse W Ω = ((Real.exp (-(β * Ω)) : ℝ) : ℂ) * detectorResponse W (-Ω) := by
  let g : ℂ → ℂ := fun z => Complex.exp (-I * (Ω : ℂ) * z) * W z
  have hg_cont : ContinuousOn g {z : ℂ | -β ≤ z.im ∧ z.im ≤ 0} :=
    ((Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hcont
  have hg_diff : ∀ z : ℂ, -β < z.im → z.im < 0 → DifferentiableAt ℂ g z := fun z hlo hhi =>
    (((differentiableAt_id).const_mul (-I * (Ω : ℂ))).cexp).mul (hdiff z hlo hhi)
  have hint_top : Integrable (fun x : ℝ => g ((x : ℂ) + ((0 : ℝ) : ℂ) * I)) := by
    simpa [g] using hint₀
  have hint_bot : Integrable (fun x : ℝ => g ((x : ℂ) + ((-β : ℝ) : ℂ) * I)) := by
    refine hintβ.congr (Eventually.of_forall fun x => ?_)
    dsimp [g]
    congr 2 <;> simp [sub_eq_add_neg]
  have heq := horizontal_integral_eq_of_strip_holomorphic (neg_lt_zero.mpr hβ)
    hg_cont hg_diff hint_bot hint_top hright hleft
  have htop_eq : (∫ x : ℝ, g ((x : ℂ) + ((0 : ℝ) : ℂ) * I)) = detectorResponse W Ω := by
    simp [g, detectorResponse]
  have hbot_eq : (∫ x : ℝ, g ((x : ℂ) + ((-β : ℝ) : ℂ) * I)) =
      ((Real.exp (-(β * Ω)) : ℝ) : ℂ) * detectorResponse W (-Ω) := by
    have hshift : (fun x : ℝ => g ((x : ℂ) + ((-β : ℝ) : ℂ) * I)) =
        fun x : ℝ => ((Real.exp (-(β * Ω)) : ℝ) : ℂ) *
          (Complex.exp (-I * ((-Ω : ℝ) : ℂ) * ((-x : ℝ) : ℂ)) * W ((-x : ℝ) : ℂ)) := by
      funext x
      have hz : (x : ℂ) + ((-β : ℝ) : ℂ) * I = (x : ℂ) - (β : ℂ) * I := by
        push_cast; ring
      dsimp [g]
      rw [hz, hkms x, ← mul_assoc]
      congr 1
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      apply Complex.ext <;> simp
      ring
    rw [hshift, integral_const_mul, integral_neg_eq_self (fun t : ℝ =>
      Complex.exp (-I * ((-Ω : ℝ) : ℂ) * (t : ℂ)) * W (t : ℂ)) volume]
    rfl
  rw [← htop_eq, ← heq, hbot_eq]

theorem boost_kms_detailed_balance {a : ℝ} (ha : 0 < a) (Ω : ℝ) {F : ℂ → ℂ}
    (hcont : ContinuousOn F {s : ℂ | 0 ≤ s.im ∧ s.im ≤ 2 * Real.pi})
    (hdiff : ∀ s : ℂ, 0 < s.im → s.im < 2 * Real.pi → DifferentiableAt ℂ F s)
    (hkms : ∀ s : ℝ, F ((s : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * I) = F ((-s : ℝ) : ℂ))
    (hint₀ : Integrable (fun τ : ℝ =>
      Complex.exp (-I * (Ω : ℂ) * (τ : ℂ)) * F ((-(a : ℂ)) * (τ : ℂ))))
    (hintβ : Integrable (fun τ : ℝ =>
      Complex.exp (-I * (Ω : ℂ) * ((τ : ℂ) - ((2 * Real.pi / a : ℝ) : ℂ) * I)) *
        F ((-(a : ℂ)) * ((τ : ℂ) - ((2 * Real.pi / a : ℝ) : ℂ) * I))))
    (hright : Tendsto (fun R : ℝ => ∫ y in (-(2 * Real.pi / a))..0,
      Complex.exp (-I * (Ω : ℂ) * ((R : ℂ) + (y : ℂ) * I)) *
        F ((-(a : ℂ)) * ((R : ℂ) + (y : ℂ) * I))) atTop (𝓝 0))
    (hleft : Tendsto (fun R : ℝ => ∫ y in (-(2 * Real.pi / a))..0,
      Complex.exp (-I * (Ω : ℂ) * (((-R : ℝ) : ℂ) + (y : ℂ) * I)) *
        F ((-(a : ℂ)) * (((-R : ℝ) : ℂ) + (y : ℂ) * I))) atTop (𝓝 0)) :
    0 < PhysProof.ClausiusHorizon.unruhTemperature 1 a ∧
    detectorResponse (fun z => F ((-(a : ℂ)) * z)) Ω =
      ((Real.exp (-(Ω / PhysProof.ClausiusHorizon.unruhTemperature 1 a)) : ℝ) : ℂ) *
        detectorResponse (fun z => F ((-(a : ℂ)) * z)) (-Ω) := by
  let βU : ℝ := 2 * Real.pi / a
  have hβa : βU * a = 2 * Real.pi := div_mul_cancel₀ _ ha.ne'
  have hTU_pos : 0 < PhysProof.ClausiusHorizon.unruhTemperature 1 a := by
    dsimp only [PhysProof.ClausiusHorizon.unruhTemperature]
    positivity
  have him : ∀ z : ℂ, ((-(a : ℂ)) * z).im = -a * z.im := fun z => by
    simp [Complex.mul_im]
  have hWc : ContinuousOn (fun z => F ((-(a : ℂ)) * z)) {z : ℂ | -βU ≤ z.im ∧ z.im ≤ 0} := by
    refine hcont.comp (continuous_const.mul continuous_id).continuousOn fun z hz => ?_
    change 0 ≤ ((-(a : ℂ)) * z).im ∧ ((-(a : ℂ)) * z).im ≤ 2 * Real.pi
    rw [him]
    exact ⟨by nlinarith [hz.2], by nlinarith [hz.1, hβa]⟩
  have hWd : ∀ z : ℂ, -βU < z.im → z.im < 0 →
      DifferentiableAt ℂ (fun w => F ((-(a : ℂ)) * w)) z := fun z hlo hhi =>
    (hdiff _ (by rw [him]; nlinarith) (by rw [him]; nlinarith [hβa])).comp z
      (differentiableAt_id.const_mul (-(a : ℂ)))
  have hWkms : ∀ τ : ℝ, F ((-(a : ℂ)) * ((τ : ℂ) - (βU : ℂ) * I)) =
      F ((-(a : ℂ)) * ((-τ : ℝ) : ℂ)) := by
    intro τ
    have harg1 : (-(a : ℂ)) * ((τ : ℂ) - (βU : ℂ) * I) =
        ((-(a * τ) : ℝ) : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
      nlinarith [hβa]
    have harg2 : (-(a : ℂ)) * ((-τ : ℝ) : ℂ) = (((-(-(a * τ))) : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg1, harg2]
    exact hkms (-(a * τ))
  have hβpos : 0 < βU := div_pos (by positivity) ha
  have hdb := kms_detailed_balance_closed_strip hβpos Ω hWc hWd hint₀ hintβ hright hleft hWkms
  have hTU : βU * Ω = Ω / PhysProof.ClausiusHorizon.unruhTemperature 1 a := by
    dsimp only [βU, PhysProof.ClausiusHorizon.unruhTemperature]
    field_simp [ha.ne', Real.pi_pos.ne']
  rw [hTU] at hdb
  exact ⟨hTU_pos, hdb⟩

theorem kms_detailed_balance_open_strip {β ε : ℝ} (hε0 : 0 < ε) (hεβ : 2 * ε < β) (Ω : ℝ)
    {W : ℂ → ℂ}
    (hdiff : ∀ z : ℂ, -β < z.im → z.im < 0 → DifferentiableAt ℂ W z)
    (hint₁ : Integrable (fun τ : ℝ =>
      Complex.exp (-I * (Ω : ℂ) * ((τ : ℂ) - (ε : ℂ) * I)) * W ((τ : ℂ) - (ε : ℂ) * I)))
    (hint₂ : Integrable (fun τ : ℝ =>
      Complex.exp (-I * (Ω : ℂ) * ((τ : ℂ) - ((β - ε : ℝ) : ℂ) * I)) *
        W ((τ : ℂ) - ((β - ε : ℝ) : ℂ) * I)))
    (hright : Tendsto (fun R : ℝ => ∫ y in (-(β - ε))..(-ε),
      Complex.exp (-I * (Ω : ℂ) * ((R : ℂ) + (y : ℂ) * I)) * W ((R : ℂ) + (y : ℂ) * I))
      atTop (𝓝 0))
    (hleft : Tendsto (fun R : ℝ => ∫ y in (-(β - ε))..(-ε),
      Complex.exp (-I * (Ω : ℂ) * (((-R : ℝ) : ℂ) + (y : ℂ) * I)) *
        W (((-R : ℝ) : ℂ) + (y : ℂ) * I)) atTop (𝓝 0))
    (hkms : ∀ z : ℂ, -β < z.im → z.im < 0 → W (-z - (β : ℂ) * I) = W z) :
    stripResponse W Ω ε = ((Real.exp (-(β * Ω)) : ℝ) : ℂ) * stripResponse W (-Ω) ε := by
  let g : ℂ → ℂ := fun z => Complex.exp (-I * (Ω : ℂ) * z) * W z
  have hy : -(β - ε) < -ε := by linarith
  have hstrip : ∀ z : ℂ, -(β - ε) ≤ z.im → z.im ≤ -ε → DifferentiableAt ℂ g z := by
    intro z hlo hhi
    exact (((differentiableAt_id).const_mul (-I * (Ω : ℂ))).cexp).mul
      (hdiff z (by linarith) (by linarith))
  have hg_cont : ContinuousOn g {z : ℂ | -(β - ε) ≤ z.im ∧ z.im ≤ -ε} := fun z hz =>
    (hstrip z hz.1 hz.2).continuousAt.continuousWithinAt
  have hg_diff : ∀ z : ℂ, -(β - ε) < z.im → z.im < -ε → DifferentiableAt ℂ g z :=
    fun z hlo hhi => hstrip z hlo.le hhi.le
  have hint_top : Integrable (fun x : ℝ => g ((x : ℂ) + ((-ε : ℝ) : ℂ) * I)) := by
    refine hint₁.congr (Eventually.of_forall fun x => ?_)
    dsimp [g]
    congr 2 <;> (push_cast; ring)
  have hint_bot : Integrable (fun x : ℝ => g ((x : ℂ) + ((-(β - ε) : ℝ) : ℂ) * I)) := by
    refine hint₂.congr (Eventually.of_forall fun x => ?_)
    dsimp [g]
    congr 2 <;> (push_cast; ring)
  have heq := horizontal_integral_eq_of_strip_holomorphic hy hg_cont hg_diff hint_bot hint_top
    hright hleft
  have htop_eq : (∫ x : ℝ, g ((x : ℂ) + ((-ε : ℝ) : ℂ) * I)) = stripResponse W Ω ε := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp [g]
    congr 2 <;> (push_cast; ring)
  have hbot_eq : (∫ x : ℝ, g ((x : ℂ) + ((-(β - ε) : ℝ) : ℂ) * I)) =
      ((Real.exp (-(β * Ω)) : ℝ) : ℂ) * stripResponse W (-Ω) ε := by
    have hshift : (fun x : ℝ => g ((x : ℂ) + ((-(β - ε) : ℝ) : ℂ) * I)) =
        fun x : ℝ => ((Real.exp (-(β * Ω)) : ℝ) : ℂ) *
          (Complex.exp (-I * ((-Ω : ℝ) : ℂ) * (((-x : ℝ) : ℂ) - (ε : ℂ) * I)) *
            W (((-x : ℝ) : ℂ) - (ε : ℂ) * I)) := by
      funext x
      let z : ℂ := ((-x : ℝ) : ℂ) - (ε : ℂ) * I
      have hz_im : z.im = -ε := by simp [z]
      have harg : (x : ℂ) + ((-(β - ε) : ℝ) : ℂ) * I = -z - (β : ℂ) * I := by
        dsimp [z]
        apply Complex.ext <;> simp
      dsimp [g]
      rw [harg, hkms z (by linarith) (by linarith), ← mul_assoc]
      congr 1
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      dsimp [z]
      apply Complex.ext <;> simp
      ring
    rw [hshift, integral_const_mul, integral_neg_eq_self (fun t : ℝ =>
      Complex.exp (-I * ((-Ω : ℝ) : ℂ) * ((t : ℂ) - (ε : ℂ) * I)) *
        W ((t : ℂ) - (ε : ℂ) * I)) volume]
    rfl
  rw [← htop_eq, ← heq, hbot_eq]

end GeneralKMSDetailedBalance

section Massless4DPlanckAndInertialContrast

def rindlerWightman (a : ℝ) (z : ℂ) : ℂ :=
  -((a : ℂ) ^ 2) / (16 * (Real.pi : ℂ) ^ 2 * Complex.sinh ((a : ℂ) * z / 2) ^ 2)

def inertialWightman (z : ℂ) : ℂ :=
  -1 / (4 * (Real.pi : ℂ) ^ 2 * z ^ 2)

def planckRate (a Ω : ℝ) : ℝ :=
  Ω / (2 * Real.pi * (Real.exp (2 * Real.pi * Ω / a) - 1))

theorem planckRate_pos {a Ω : ℝ} (ha : 0 < a) (hΩ : 0 < Ω) :
    0 < planckRate a Ω := by
  unfold planckRate
  have hexp : 1 < Real.exp (2 * Real.pi * Ω / a) :=
    Real.one_lt_exp_iff.mpr (div_pos (by positivity) ha)
  exact div_pos hΩ (mul_pos (by positivity) (sub_pos.mpr hexp))

theorem planckRate_detailed_balance {a Ω : ℝ} (ha : 0 < a) (hΩ : Ω ≠ 0) :
    planckRate a Ω = Real.exp (-(2 * Real.pi * Ω / a)) * planckRate a (-Ω) := by
  unfold planckRate
  have h1 : Real.exp (2 * Real.pi * Ω / a) - 1 ≠ 0 := by
    intro h
    have h0 : 2 * Real.pi * Ω / a = 0 :=
      Real.exp_injective (by rw [Real.exp_zero]; linarith)
    have hnum : 2 * Real.pi * Ω = 0 := (div_eq_zero_iff.mp h0).resolve_right ha.ne'
    exact hΩ ((mul_eq_zero.mp hnum).resolve_left (by positivity))
  have h2 : Real.exp (2 * Real.pi * -Ω / a) - 1 ≠ 0 := by
    intro h
    have h0 : 2 * Real.pi * -Ω / a = 0 :=
      Real.exp_injective (by rw [Real.exp_zero]; linarith)
    have hnum : 2 * Real.pi * -Ω = 0 := (div_eq_zero_iff.mp h0).resolve_right ha.ne'
    exact hΩ (neg_eq_zero.mp ((mul_eq_zero.mp hnum).resolve_left (by positivity)))
  have hneg : 2 * Real.pi * -Ω / a = -(2 * Real.pi * Ω / a) := by ring
  rw [hneg] at h2 ⊢
  have hexp_mul : Real.exp (-(2 * Real.pi * Ω / a)) * Real.exp (2 * Real.pi * Ω / a) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [mul_div_assoc', div_eq_div_iff (mul_ne_zero (by positivity) h1)
    (mul_ne_zero (by positivity) h2)]
  linear_combination 2 * Real.pi * Ω * hexp_mul

theorem rindlerWightman_even (a : ℝ) (z : ℂ) :
    rindlerWightman a (-z) = rindlerWightman a z := by
  unfold rindlerWightman
  have harg : (a : ℂ) * -z / 2 = -((a : ℂ) * z / 2) := by ring
  rw [harg, Complex.sinh_neg, neg_sq]

theorem rindlerWightman_periodic {a : ℝ} (ha : 0 < a) (z : ℂ) :
    rindlerWightman a (z + ((2 * Real.pi / a : ℝ) : ℂ) * I) = rindlerWightman a z := by
  unfold rindlerWightman
  have harg : (a : ℂ) * (z + ((2 * Real.pi / a : ℝ) : ℂ) * I) / 2 =
      (a : ℂ) * z / 2 + (Real.pi : ℂ) * I := by
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    push_cast
    field_simp [haC]
  rw [harg, Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I,
    Complex.sin_pi, Complex.cos_pi]
  simp

theorem rindlerWightman_kms_reflection {a : ℝ} (ha : 0 < a) (z : ℂ) :
    rindlerWightman a (-z - ((2 * Real.pi / a : ℝ) : ℂ) * I) = rindlerWightman a z := by
  have hneg : -z - ((2 * Real.pi / a : ℝ) : ℂ) * I =
      -(z + ((2 * Real.pi / a : ℝ) : ℂ) * I) := by ring
  rw [hneg, rindlerWightman_even, rindlerWightman_periodic ha]

private theorem norm_sq_sinh (z : ℂ) :
    ‖Complex.sinh z‖ ^ 2 = Real.sinh z.re ^ 2 + Real.sin z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : (Complex.sinh z).re = Real.sinh z.re * Real.cos z.im := by
    change ((Complex.exp z - Complex.exp (-z)) / 2).re = Real.sinh z.re * Real.cos z.im
    simp [Complex.exp_re, Real.sinh_eq]
    ring
  have him : (Complex.sinh z).im = Real.cosh z.re * Real.sin z.im := by
    change ((Complex.exp z - Complex.exp (-z)) / 2).im = Real.cosh z.re * Real.sin z.im
    simp [Complex.exp_im, Real.cosh_eq]
    ring
  rw [hre, him]
  have hc1 := Real.cos_sq_add_sin_sq z.im
  have hc2 := Real.cosh_sq_sub_sinh_sq z.re
  nlinarith

private theorem sinh_ne_zero_of_im_mem_Ioo {u : ℂ} (hlo : -Real.pi < u.im) (hhi : u.im < Real.pi)
    (hne : u ≠ 0) : Complex.sinh u ≠ 0 := by
  intro h0
  have hsq : Real.sinh u.re ^ 2 + Real.sin u.im ^ 2 = 0 := by
    rw [← norm_sq_sinh, h0, norm_zero, zero_pow two_ne_zero]
  have hre0 : Real.sinh u.re = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (Real.sinh u.re), sq_nonneg (Real.sin u.im)])
  have him0 : Real.sin u.im = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (Real.sinh u.re), sq_nonneg (Real.sin u.im)])
  have hure : u.re = 0 := Real.sinh_eq_zero.mp hre0
  have huim : u.im = 0 := by
    by_contra him_ne
    rcases lt_or_gt_of_ne him_ne with hlt | hgt
    · have hneg : Real.sin (-u.im) > 0 := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      rw [Real.sin_neg] at hneg
      linarith
    · have hpos : Real.sin u.im > 0 := Real.sin_pos_of_pos_of_lt_pi hgt hhi
      linarith
  exact hne (Complex.ext hure huim)

private theorem rindlerWightman_differentiableAt {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hlo : -(2 * Real.pi / a) < z.im) (hhi : z.im < 2 * Real.pi / a) (hne : z ≠ 0) :
    DifferentiableAt ℂ (rindlerWightman a) z := by
  unfold rindlerWightman
  have harg_ne : Complex.sinh ((a : ℂ) * z / 2) ≠ 0 := by
    refine sinh_ne_zero_of_im_mem_Ioo ?_ ?_ ?_
    · have him : ((a : ℂ) * z / 2).im = a * z.im / 2 := by simp [Complex.mul_im]
      rw [him]
      have h1 : -(2 * Real.pi) < a * z.im := by
        have := mul_lt_mul_of_pos_left hlo ha
        rwa [mul_neg, mul_div_cancel₀ _ ha.ne'] at this
      linarith
    · have him : ((a : ℂ) * z / 2).im = a * z.im / 2 := by simp [Complex.mul_im]
      rw [him]
      have h1 : a * z.im < 2 * Real.pi := by
        have := mul_lt_mul_of_pos_left hhi ha
        rwa [mul_div_cancel₀ _ ha.ne'] at this
      linarith
    · exact div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') hne) two_ne_zero
  have hden_ne : (16 * (Real.pi : ℂ) ^ 2 * Complex.sinh ((a : ℂ) * z / 2) ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr
      Real.pi_pos.ne'))) (pow_ne_zero 2 harg_ne)
  have hu : HasDerivAt (fun w : ℂ => (a : ℂ) * w / 2) ((a : ℂ) / 2) z :=
    (((hasDerivAt_id' z).const_mul (a : ℂ)).div_const 2).congr_deriv (by ring)
  have hsinh : HasDerivAt (fun w : ℂ => Complex.sinh ((a : ℂ) * w / 2))
      (Complex.cosh ((a : ℂ) * z / 2) * ((a : ℂ) / 2)) z :=
    (Complex.hasDerivAt_sinh _).comp z hu
  have hden : HasDerivAt (fun w : ℂ =>
      16 * (Real.pi : ℂ) ^ 2 * Complex.sinh ((a : ℂ) * w / 2) ^ 2)
      (16 * (Real.pi : ℂ) ^ 2 * (2 * Complex.sinh ((a : ℂ) * z / 2) ^ 1 *
        (Complex.cosh ((a : ℂ) * z / 2) * ((a : ℂ) / 2)))) z :=
    (hsinh.pow 2).const_mul (16 * (Real.pi : ℂ) ^ 2)
  exact ((hasDerivAt_const z (-((a : ℂ) ^ 2))).div hden hden_ne).differentiableAt

private def expRem2 (w : ℂ) : ℂ :=
  ∑' k : ℕ, w ^ k / ((k + 2).factorial : ℂ)

private def expRem3 (w : ℂ) : ℂ :=
  ∑' k : ℕ, w ^ k / ((k + 3).factorial : ℂ)

private theorem expRem2_continuousOn_ball (R : ℝ) (hR : 0 ≤ R) :
    ContinuousOn expRem2 (Metric.closedBall 0 R) := by
  have hsum : Summable (fun k : ℕ => R ^ k / ((k + 2).factorial : ℝ)) := by
    have hexp : Summable (fun k : ℕ => R ^ k / (k.factorial : ℝ)) :=
      (NormedSpace.expSeries_div_hasSum_exp R).summable
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hexp
    refine div_le_div_of_nonneg_left (pow_nonneg hR k) (by positivity) ?_
    exact_mod_cast Nat.factorial_le (by omega : k ≤ k + 2)
  have hcont_sub : Continuous (fun z : Metric.closedBall (0 : ℂ) R => expRem2 z.val) := by
    refine continuous_tsum (fun k => ((continuous_subtypeVal.pow k).div_const _)) hsum
      fun k z => ?_
    rw [norm_div, norm_pow, Complex.norm_natCast]
    have hz : ‖z.val‖ ≤ R := mem_closedBall_zero_iff.mp z.property
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz k) (by positivity)
  exact continuousOn_iff_continuous_domRestrict.mpr hcont_sub

private theorem expRem3_continuousOn_ball (R : ℝ) (hR : 0 ≤ R) :
    ContinuousOn expRem3 (Metric.closedBall 0 R) := by
  have hsum : Summable (fun k : ℕ => R ^ k / ((k + 3).factorial : ℝ)) := by
    have hexp : Summable (fun k : ℕ => R ^ k / (k.factorial : ℝ)) :=
      (NormedSpace.expSeries_div_hasSum_exp R).summable
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hexp
    refine div_le_div_of_nonneg_left (pow_nonneg hR k) (by positivity) ?_
    exact_mod_cast Nat.factorial_le (by omega : k ≤ k + 3)
  have hcont_sub : Continuous (fun z : Metric.closedBall (0 : ℂ) R => expRem3 z.val) := by
    refine continuous_tsum (fun k => ((continuous_subtypeVal.pow k).div_const _)) hsum
      fun k z => ?_
    rw [norm_div, norm_pow, Complex.norm_natCast]
    have hz : ‖z.val‖ ≤ R := mem_closedBall_zero_iff.mp z.property
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz k) (by positivity)
  exact continuousOn_iff_continuous_domRestrict.mpr hcont_sub

private theorem expRem2_continuousAt_zero : ContinuousAt expRem2 0 :=
  (expRem2_continuousOn_ball 1 zero_le_one).continuousAt
    (Metric.closedBall_mem_nhds 0 zero_lt_one)

private theorem expRem3_continuousAt_zero : ContinuousAt expRem3 0 :=
  (expRem3_continuousOn_ball 1 zero_le_one).continuousAt
    (Metric.closedBall_mem_nhds 0 zero_lt_one)

private theorem expRem2_zero : expRem2 0 = 1 / 2 := by
  unfold expRem2
  rw [tsum_eq_single 0]
  · norm_num [Nat.factorial]
  · intro k hk
    rw [zero_pow hk, zero_div]

private theorem expRem3_zero : expRem3 0 = 1 / 6 := by
  unfold expRem3
  rw [tsum_eq_single 0]
  · norm_num [Nat.factorial]
  · intro k hk
    rw [zero_pow hk, zero_div]

private theorem exp_eq_one_add_add_sq_mul_expRem2 (w : ℂ) :
    Complex.exp w = 1 + w + w ^ 2 * expRem2 w := by
  have hs : HasSum (fun n : ℕ => w ^ n / (n.factorial : ℂ)) (Complex.exp w) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp w
  have h1 := hs.tsum_eq
  rw [← h1]
  have hsum : Summable (fun n : ℕ => w ^ n / (n.factorial : ℂ)) := hs.summable
  have hsplit1 := hsum.sum_add_tsum_nat_add 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hsplit1
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
    Nat.factorial_one] at hsplit1
  rw [← hsplit1]
  congr 1
  unfold expRem2
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [pow_add]
  ring

private theorem exp_eq_poly_add_cube_mul_expRem3 (w : ℂ) :
    Complex.exp w = 1 + w + w ^ 2 / 2 + w ^ 3 * expRem3 w := by
  have hs : HasSum (fun n : ℕ => w ^ n / (n.factorial : ℂ)) (Complex.exp w) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp w
  have h1 := hs.tsum_eq
  rw [← h1]
  have hsum : Summable (fun n : ℕ => w ^ n / (n.factorial : ℂ)) := hs.summable
  have hsplit := hsum.sum_add_tsum_nat_add 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsplit
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
    Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hsplit
  rw [← hsplit]
  congr 1
  unfold expRem3
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [pow_add]
  ring

private def sinhRem (u : ℂ) : ℂ :=
  (expRem3 u + expRem3 (-u)) / 2

private theorem sinh_eq_add_cube_mul_sinhRem (u : ℂ) :
    Complex.sinh u = u + u ^ 3 * sinhRem u := by
  change (Complex.exp u - Complex.exp (-u)) / 2 = u + u ^ 3 * sinhRem u
  rw [exp_eq_poly_add_cube_mul_expRem3 u, exp_eq_poly_add_cube_mul_expRem3 (-u)]
  unfold sinhRem
  ring

private theorem sinhRem_continuousAt_zero : ContinuousAt sinhRem 0 := by
  unfold sinhRem
  have hneg : ContinuousAt (fun u : ℂ => expRem3 (-u)) 0 := by
    have h0 : (-0 : ℂ) = 0 := neg_zero
    exact (h0 ▸ expRem3_continuousAt_zero).comp continuous_neg.continuousAt
  exact (expRem3_continuousAt_zero.add hneg).div_const 2

private theorem sinhRem_zero : sinhRem 0 = 1 / 6 := by
  unfold sinhRem
  rw [neg_zero, expRem3_zero]
  norm_num

private def expQuot2 (c z : ℂ) : ℂ :=
  (Complex.exp (c * z) - 1 - c * z) / z ^ 2

private theorem tendsto_exp_sub_one_sub_div_sq (c : ℂ) :
    Tendsto (expQuot2 c) (𝓝[≠] 0) (𝓝 (c ^ 2 / 2)) := by
  have hcont : ContinuousAt (fun z : ℂ => c ^ 2 * expRem2 (c * z)) 0 := by
    have hc0 : c * (0 : ℂ) = 0 := mul_zero c
    exact continuousAt_const.mul
      ((hc0 ▸ expRem2_continuousAt_zero).comp (continuous_const.mul continuous_id).continuousAt)
  have hval : c ^ 2 * expRem2 (c * 0) = c ^ 2 / 2 := by
    rw [mul_zero, expRem2_zero]
    ring
  rw [← hval]
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hne : z ≠ 0 := hz
  dsimp only [expQuot2]
  rw [exp_eq_one_add_add_sq_mul_expRem2 (c * z)]
  have h1 : 1 + c * z + (c * z) ^ 2 * expRem2 (c * z) - 1 - c * z =
      z ^ 2 * (c ^ 2 * expRem2 (c * z)) := by ring
  rw [h1, mul_div_cancel_left₀ _ (pow_ne_zero 2 hne)]

private def rindlerSubInertial (a : ℝ) (z : ℂ) : ℂ :=
  rindlerWightman a z + 1 / (4 * (Real.pi : ℂ) ^ 2 * z ^ 2)

private theorem tendsto_rindler_sub_inertial {a : ℝ} (ha : 0 < a) :
    Tendsto (rindlerSubInertial a)
      (𝓝[≠] 0) (𝓝 (((a : ℂ) ^ 2) / (48 * (Real.pi : ℂ) ^ 2))) := by
  let g : ℂ → ℂ := fun z =>
    let u : ℂ := (a : ℂ) * z / 2
    ((a : ℂ) ^ 2 / (16 * (Real.pi : ℂ) ^ 2)) *
      ((2 * sinhRem u + u ^ 2 * sinhRem u ^ 2) / (1 + u ^ 2 * sinhRem u) ^ 2)
  have hg_cont : ContinuousAt g 0 := by
    have hu : ContinuousAt (fun z : ℂ => (a : ℂ) * z / 2) 0 :=
      ((continuous_const.mul continuous_id).div_const 2).continuousAt
    have hu0 : (a : ℂ) * (0 : ℂ) / 2 = 0 := by simp
    have hs : ContinuousAt (fun z : ℂ => sinhRem ((a : ℂ) * z / 2)) 0 :=
      ContinuousAt.comp (g := sinhRem) (f := fun z : ℂ => (a : ℂ) * z / 2)
        (by simpa [hu0] using sinhRem_continuousAt_zero) hu
    have hden0 : (1 + ((a : ℂ) * 0 / 2) ^ 2 * sinhRem ((a : ℂ) * 0 / 2)) ^ 2 ≠ 0 := by
      simp
    exact continuousAt_const.mul
      (((continuousAt_const.mul hs).add ((hu.pow 2).mul (hs.pow 2))).div
        ((continuousAt_const.add ((hu.pow 2).mul hs)).pow 2) hden0)
  have hg0 : g 0 = ((a : ℂ) ^ 2) / (48 * (Real.pi : ℂ) ^ 2) := by
    dsimp [g]
    simp only [mul_zero, zero_div, sinhRem_zero, zero_pow two_ne_zero, zero_mul, add_zero,
      one_pow, div_one]
    ring
  rw [← hg0]
  have hnbhd : ∀ᶠ z : ℂ in 𝓝[≠] 0, z ∈ Metric.ball (0 : ℂ) (2 * Real.pi / a) :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ)
      (div_pos (by positivity : (0 : ℝ) < 2 * Real.pi) ha))
  refine (hg_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hnbhd] with z hz hball
  have hne : z ≠ 0 := hz
  have hz_im : |z.im| < 2 * Real.pi / a := by
    have hnorm : ‖z‖ < 2 * Real.pi / a := mem_ball_zero_iff.mp hball
    exact lt_of_le_of_lt (Complex.abs_im_le_norm z) hnorm
  have hlo : -(2 * Real.pi / a) < z.im := (abs_lt.mp hz_im).1
  have hhi : z.im < 2 * Real.pi / a := (abs_lt.mp hz_im).2
  let u : ℂ := (a : ℂ) * z / 2
  have hu_ne : u ≠ 0 :=
    div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') hne) two_ne_zero
  have hsinh_ne : Complex.sinh u ≠ 0 := by
    refine sinh_ne_zero_of_im_mem_Ioo ?_ ?_ hu_ne
    · have him : u.im = a * z.im / 2 := by simp [u, Complex.mul_im]
      rw [him]
      have h1 : -(2 * Real.pi) < a * z.im := by
        have := mul_lt_mul_of_pos_left hlo ha
        rwa [mul_neg, mul_div_cancel₀ _ ha.ne'] at this
      linarith
    · have him : u.im = a * z.im / 2 := by simp [u, Complex.mul_im]
      rw [him]
      have h1 : a * z.im < 2 * Real.pi := by
        have := mul_lt_mul_of_pos_left hhi ha
        rwa [mul_div_cancel₀ _ ha.ne'] at this
      linarith
  have hfac : Complex.sinh u = u * (1 + u ^ 2 * sinhRem u) := by
    rw [sinh_eq_add_cube_mul_sinhRem u]; ring
  have h1u_ne : 1 + u ^ 2 * sinhRem u ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hfac
    exact hsinh_ne hfac
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  dsimp only [g, rindlerSubInertial, rindlerWightman]
  change ((a : ℂ) ^ 2 / (16 * (Real.pi : ℂ) ^ 2)) *
      ((2 * sinhRem u + u ^ 2 * sinhRem u ^ 2) / (1 + u ^ 2 * sinhRem u) ^ 2) =
    -((a : ℂ) ^ 2) / (16 * (Real.pi : ℂ) ^ 2 * Complex.sinh u ^ 2) +
      1 / (4 * (Real.pi : ℂ) ^ 2 * z ^ 2)
  rw [hfac, mul_pow]
  have hz_eq : z = 2 * u / (a : ℂ) := by dsimp [u]; field_simp [haC]
  rw [hz_eq]
  have hu2_ne : u ^ 2 ≠ 0 := pow_ne_zero 2 hu_ne
  have h1u2_ne : (1 + u ^ 2 * sinhRem u) ^ 2 ≠ 0 := pow_ne_zero 2 h1u_ne
  have hpol : (2 * sinhRem u + u ^ 2 * sinhRem u ^ 2) / (1 + u ^ 2 * sinhRem u) ^ 2 =
      1 / u ^ 2 - 1 / (u ^ 2 * (1 + u ^ 2 * sinhRem u) ^ 2) := by
    rw [div_sub_div _ _ hu2_ne (mul_ne_zero hu2_ne h1u2_ne),
      div_eq_div_iff h1u2_ne (mul_ne_zero hu2_ne (mul_ne_zero hu2_ne h1u2_ne))]
    ring
  rw [hpol]
  have hrhs1 : -((a : ℂ) ^ 2) / (16 * (Real.pi : ℂ) ^ 2 * (u ^ 2 * (1 + u ^ 2 * sinhRem u) ^ 2)) =
      -((a : ℂ) ^ 2 / (16 * (Real.pi : ℂ) ^ 2)) * (1 / (u ^ 2 * (1 + u ^ 2 * sinhRem u) ^ 2)) := by
    rw [neg_div, mul_one_div, neg_div, div_div]
  have hrhs2 : (1 : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (2 * u / (a : ℂ)) ^ 2) =
      ((a : ℂ) ^ 2 / (16 * (Real.pi : ℂ) ^ 2)) * (1 / u ^ 2) := by
    field_simp [haC, hpiC, hu_ne]
    ring
  rw [hrhs1, hrhs2]
  ring

private def invSq (z : ℂ) : ℂ :=
  1 / z ^ 2

private theorem boundary_inv_sq_eq_zero {a b c d : ℝ}
    (ha : a < 0) (hb : 0 < b) (hc : c < 0) (hd : 0 < d) :
    PhysProof.RealAxisGluing.boundary invSq a b c d = 0 := by
  have hhoriz : ∀ (y : ℝ), y ≠ 0 →
      (∫ x in a..b, (1 : ℂ) / ((x : ℂ) + (y : ℂ) * I) ^ 2) =
        (-1 / ((b : ℂ) + (y : ℂ) * I)) - (-1 / ((a : ℂ) + (y : ℂ) * I)) := by
    intro y hy
    have hne : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := fun x h0 =>
      hy (by have := congrArg Complex.im h0; simpa using this)
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => (-1 : ℂ) / ((t : ℂ) + (y : ℂ) * I)) (fun x _ => ?_) ?_
    · have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * I) 1 x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)
      have h2 := (hasDerivAt_const x (-1 : ℂ)).div h1 (hne x)
      refine h2.congr_deriv ?_
      ring
    · exact (continuous_const.div ((Complex.continuous_ofReal.add continuous_const).pow 2)
        (fun x => pow_ne_zero 2 (hne x))).intervalIntegrable a b
  have hvert : ∀ (x : ℝ), x ≠ 0 →
      I * (∫ y in c..d, (1 : ℂ) / ((x : ℂ) + (y : ℂ) * I) ^ 2) =
        (-1 / ((x : ℂ) + (d : ℂ) * I)) - (-1 / ((x : ℂ) + (c : ℂ) * I)) := by
    intro x hx
    have hne : ∀ y : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := fun y h0 =>
      hx (by have := congrArg Complex.re h0; simpa using this)
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => (-1 : ℂ) / ((x : ℂ) + (t : ℂ) * I)) (fun y _ => ?_) ?_
    · have h1 : HasDerivAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * I) I y := by
        have := ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)
        simpa using this
      have h2 := (hasDerivAt_const y (-1 : ℂ)).div h1 (hne y)
      refine h2.congr_deriv ?_
      ring
    · exact (continuous_const.mul (continuous_const.div
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).pow 2)
        (fun y => pow_ne_zero 2 (hne y)))).intervalIntegrable c d
  unfold PhysProof.RealAxisGluing.boundary invSq
  rw [hhoriz c hc.ne, hhoriz d hd.ne', hvert b hb.ne', hvert a ha.ne]
  ring

private def constDivId (κ z : ℂ) : ℂ :=
  κ / z

private theorem boundary_div_eq_two_pi_I {a b c d : ℝ}
    (ha : a < 0) (hb : 0 < b) (hc : c < 0) (hd : 0 < d) (κ : ℂ) :
    PhysProof.RealAxisGluing.boundary (constDivId κ) a b c d =
      2 * I * (Real.pi : ℂ) * κ := by
  let z : ℂ := (a : ℂ) + (c : ℂ) * I
  let w : ℂ := (b : ℂ) + (d : ℂ) * I
  have hzre : z.re = a := by simp [z]
  have hzim : z.im = c := by simp [z]
  have hwre : w.re = b := by simp [w]
  have hwim : w.im = d := by simp [w]
  have h := PhysProof.ComplexAnalysis.RectangleResidues.ResidueTheoremAtOrigin'
    (z := z) (w := w) (c := κ) (by rwa [hzre]) (by rwa [hzim]) (by rwa [hwre]) (by rwa [hwim])
  rw [PhysProof.ComplexAnalysis.RectangleResidues.RectangleIntegral,
    PhysProof.ComplexAnalysis.RectangleResidues.HIntegral,
    PhysProof.ComplexAnalysis.RectangleResidues.HIntegral,
    PhysProof.ComplexAnalysis.RectangleResidues.VIntegral,
    PhysProof.ComplexAnalysis.RectangleResidues.VIntegral,
    hzre, hzim, hwre, hwim] at h
  simpa only [PhysProof.RealAxisGluing.boundary, constDivId, smul_eq_mul] using h

private theorem integrable_inv_sq_add (c : ℝ) (hc : 0 < c) :
    Integrable (fun x : ℝ => (x ^ 2 + c ^ 2)⁻¹) := by
  let M : ℝ := max 1 (c⁻¹ ^ 2)
  have hM : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
  have hdom : Integrable (fun x : ℝ => M * (1 + x ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul M
  refine hdom.mono' (Continuous.aestronglyMeasurable
    ((by fun_prop : Continuous fun x : ℝ => x ^ 2 + c ^ 2).inv₀ (fun x => by positivity)))
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : (x ^ 2 + c ^ 2)⁻¹ ≤ M * (1 + x ^ 2)⁻¹ := by
    rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    have hM1 : 1 ≤ M := le_max_left _ _
    have hMc : c⁻¹ ^ 2 ≤ M := le_max_right _ _
    have hMcc : 1 ≤ M * c ^ 2 := by
      calc (1 : ℝ) = c⁻¹ ^ 2 * c ^ 2 := by field_simp [hc.ne']
        _ ≤ M * c ^ 2 := mul_le_mul_of_nonneg_right hMc (sq_nonneg c)
    nlinarith [sq_nonneg x]
  exact h1

private theorem exp_neg_abs_le_inv_one_add_sq {a : ℝ} (ha : 0 < a) (τ : ℝ) :
    Real.exp (-(a * |τ|)) ≤ 2 * max 1 (a⁻¹ ^ 2) * (1 + τ ^ 2)⁻¹ := by
  have hu : 0 ≤ a * |τ| := mul_nonneg ha.le (abs_nonneg τ)
  have hexp : 1 + (a * |τ|) ^ 2 / 2 ≤ Real.exp (a * |τ|) := by
    have h := Real.sum_le_exp_of_nonneg hu 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
      Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at h
    linarith
  have hsq : (a * |τ|) ^ 2 = a ^ 2 * τ ^ 2 := by rw [mul_pow, sq_abs]
  rw [hsq] at hexp
  rw [Real.exp_neg, inv_eq_one_div, ← div_eq_mul_inv,
    div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  have hM1 : 1 ≤ max 1 (a⁻¹ ^ 2) := le_max_left _ _
  have hMa : 1 ≤ max 1 (a⁻¹ ^ 2) * a ^ 2 := by
    calc (1 : ℝ) = a⁻¹ ^ 2 * a ^ 2 := by field_simp [ha.ne']
      _ ≤ max 1 (a⁻¹ ^ 2) * a ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg a)
  nlinarith [sq_nonneg τ]

private theorem rindlerWightman_norm_bound {a ε : ℝ} (ha : 0 < a) (hε0 : 0 < ε)
    (hε1 : ε < 2 * Real.pi / a) (τ : ℝ) :
    0 < min 1 (Real.sin (a * ε / 2) ^ 2) ∧
    ‖rindlerWightman a ((τ : ℂ) - (ε : ℂ) * I)‖ ≤
      (a ^ 2 / (4 * Real.pi ^ 2 * min 1 (Real.sin (a * ε / 2) ^ 2))) *
        Real.exp (-(a * |τ|)) := by
  have hθ0 : 0 < a * ε / 2 := by positivity
  have hθpi : a * ε / 2 < Real.pi := by
    have h1 := mul_lt_mul_of_pos_left hε1 ha
    rw [mul_div_cancel₀ _ ha.ne'] at h1
    linarith
  have hsin : 0 < Real.sin (a * ε / 2) := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  let δ : ℝ := min 1 (Real.sin (a * ε / 2) ^ 2)
  have hδpos : 0 < δ := lt_min zero_lt_one (sq_pos_of_pos hsin)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ Real.sin (a * ε / 2) ^ 2 := min_le_right _ _
  have harg_re : ((a : ℂ) * ((τ : ℂ) - (ε : ℂ) * I) / 2).re = a * τ / 2 := by
    simp [Complex.mul_re]
  have harg_im : ((a : ℂ) * ((τ : ℂ) - (ε : ℂ) * I) / 2).im = -(a * ε / 2) := by
    simp [Complex.mul_im]; ring
  have hsinh_sq : (δ / 4) * Real.exp (a * |τ|) ≤
      ‖Complex.sinh ((a : ℂ) * ((τ : ℂ) - (ε : ℂ) * I) / 2)‖ ^ 2 := by
    rw [norm_sq_sinh, harg_re, harg_im, Real.sin_neg, neg_sq]
    have hcosh_eq : Real.sinh (a * τ / 2) ^ 2 + 1 = Real.cosh (a * τ / 2) ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq (a * τ / 2)]
    have hcosh_ge : Real.exp (a * |τ| / 2) / 2 ≤ Real.cosh (a * τ / 2) := by
      rw [Real.cosh_eq]
      rcases le_total 0 τ with hτ | hτ
      · rw [abs_of_nonneg hτ]
        linarith [Real.exp_pos (-(a * τ / 2))]
      · rw [abs_of_nonpos hτ]
        have hneg : a * (-τ) / 2 = -(a * τ / 2) := by ring
        rw [hneg]
        linarith [Real.exp_pos (a * τ / 2)]
    have hcosh_sq : Real.exp (a * |τ|) / 4 ≤ Real.cosh (a * τ / 2) ^ 2 := by
      have hsq1 : (Real.exp (a * |τ| / 2) / 2) ^ 2 ≤ Real.cosh (a * τ / 2) ^ 2 := by
        nlinarith [Real.exp_pos (a * |τ| / 2), Real.cosh_pos (a * τ / 2)]
      have hexp2 : (Real.exp (a * |τ| / 2) / 2) ^ 2 = Real.exp (a * |τ|) / 4 := by
        rw [div_pow, ← Real.exp_natCast_mul]
        norm_num
        ring_nf
      linarith
    calc (δ / 4) * Real.exp (a * |τ|) = δ * (Real.exp (a * |τ|) / 4) := by ring
      _ ≤ δ * Real.cosh (a * τ / 2) ^ 2 := mul_le_mul_of_nonneg_left hcosh_sq hδpos.le
      _ = δ * Real.sinh (a * τ / 2) ^ 2 + δ := by rw [← hcosh_eq]; ring
      _ ≤ 1 * Real.sinh (a * τ / 2) ^ 2 + Real.sin (a * ε / 2) ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right hδ1 (sq_nonneg _)) hδ2
      _ = Real.sinh (a * τ / 2) ^ 2 + Real.sin (a * ε / 2) ^ 2 := by ring
  unfold rindlerWightman
  rw [norm_div, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha.le,
    norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, norm_pow]
  have hden_pos : 0 < 16 * Real.pi ^ 2 *
      ‖Complex.sinh ((a : ℂ) * ((τ : ℂ) - (ε : ℂ) * I) / 2)‖ ^ 2 := by
    have : 0 < (δ / 4) * Real.exp (a * |τ|) := by positivity
    have hpos_s : 0 < ‖Complex.sinh ((a : ℂ) * ((τ : ℂ) - (ε : ℂ) * I) / 2)‖ ^ 2 :=
      lt_of_lt_of_le this hsinh_sq
    positivity
  have h1 : a ^ 2 / (16 * Real.pi ^ 2 *
      ‖Complex.sinh ((a : ℂ) * ((τ : ℂ) - (ε : ℂ) * I) / 2)‖ ^ 2) ≤
      a ^ 2 / (16 * Real.pi ^ 2 * ((δ / 4) * Real.exp (a * |τ|))) := by
    refine div_le_div_of_nonneg_left (sq_nonneg a) (by positivity) ?_
    exact mul_le_mul_of_nonneg_left hsinh_sq (by positivity)
  refine ⟨hδpos, h1.trans_eq ?_⟩
  rw [Real.exp_neg]
  field_simp [Real.pi_pos.ne', hδpos.ne', (Real.exp_pos (a * |τ|)).ne']
  ring

private theorem rindler_integrable_horiz {a ε : ℝ} (ha : 0 < a) (hε0 : 0 < ε)
    (hε1 : ε < 2 * Real.pi / a) (Ω : ℝ) :
    Integrable (fun τ : ℝ =>
      Complex.exp (-I * (Ω : ℂ) * ((τ : ℂ) - (ε : ℂ) * I)) *
        rindlerWightman a ((τ : ℂ) - (ε : ℂ) * I)) := by
  let C : ℝ := Real.exp (-(Ω * ε)) *
    (a ^ 2 / (4 * Real.pi ^ 2 * min 1 (Real.sin (a * ε / 2) ^ 2))) *
    (2 * max 1 (a⁻¹ ^ 2))
  have hcont : Continuous (fun τ : ℝ =>
      Complex.exp (-I * (Ω : ℂ) * ((τ : ℂ) - (ε : ℂ) * I)) *
        rindlerWightman a ((τ : ℂ) - (ε : ℂ) * I)) := by
    refine Continuous.mul (by fun_prop) ?_
    rw [continuous_iff_continuousAt]
    intro τ
    have hz_im : ((τ : ℂ) - (ε : ℂ) * I).im = -ε := by simp
    have hz_ne : (τ : ℂ) - (ε : ℂ) * I ≠ 0 := fun h0 => by
      have := congrArg Complex.im h0
      simp at this
      linarith
    exact ContinuousAt.comp (g := rindlerWightman a) (f := fun t : ℝ => (t : ℂ) - (ε : ℂ) * I)
      (rindlerWightman_differentiableAt ha (by rw [hz_im]; linarith)
        (by rw [hz_im]; linarith [div_pos (by positivity : (0 : ℝ) < 2 * Real.pi) ha])
        hz_ne).continuousAt
      (Complex.continuous_ofReal.sub continuous_const).continuousAt
  refine (integrable_inv_one_add_sq.const_mul C).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun τ => ?_)
  rw [norm_mul]
  have hexp : ‖Complex.exp (-I * (Ω : ℂ) * ((τ : ℂ) - (ε : ℂ) * I))‖ =
      Real.exp (-(Ω * ε)) := by
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.mul_im]
  rw [hexp]
  have hW := (rindlerWightman_norm_bound ha hε0 hε1 τ).2
  have hE := exp_neg_abs_le_inv_one_add_sq ha τ
  calc Real.exp (-(Ω * ε)) * ‖rindlerWightman a ((τ : ℂ) - (ε : ℂ) * I)‖
      ≤ Real.exp (-(Ω * ε)) *
          ((a ^ 2 / (4 * Real.pi ^ 2 * min 1 (Real.sin (a * ε / 2) ^ 2))) *
            Real.exp (-(a * |τ|))) :=
        mul_le_mul_of_nonneg_left hW (Real.exp_pos _).le
    _ ≤ Real.exp (-(Ω * ε)) *
          ((a ^ 2 / (4 * Real.pi ^ 2 * min 1 (Real.sin (a * ε / 2) ^ 2))) *
            (2 * max 1 (a⁻¹ ^ 2) * (1 + τ ^ 2)⁻¹)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have hθ0 : 0 < a * ε / 2 := by positivity
        have hθpi : a * ε / 2 < Real.pi := by
          have h1 := mul_lt_mul_of_pos_left hε1 ha
          rw [mul_div_cancel₀ _ ha.ne'] at h1
          linarith
        have hδ : 0 < min 1 (Real.sin (a * ε / 2) ^ 2) :=
          lt_min zero_lt_one (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi))
        exact mul_le_mul_of_nonneg_left hE (by positivity)
    _ = C * (1 + τ ^ 2)⁻¹ := by dsimp [C]; ring

private theorem rindler_vertical_tendsto_zero {a : ℝ} (ha : 0 < a) (Ω y₁ y₂ : ℝ) (s : ℝ)
    (hs : s = 1 ∨ s = -1) :
    Tendsto (fun R : ℝ => ∫ y in y₁..y₂,
      Complex.exp (-I * (Ω : ℂ) * (((s * R : ℝ) : ℂ) + (y : ℂ) * I)) *
        rindlerWightman a (((s * R : ℝ) : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
  let M : ℝ := max (Real.exp (Ω * y₁)) (Real.exp (Ω * y₂))
  have hM : 0 ≤ M := le_trans (Real.exp_pos _).le (le_max_left _ _)
  have hbound : ∀ᶠ R : ℝ in atTop,
      ‖∫ y in y₁..y₂,
        Complex.exp (-I * (Ω : ℂ) * (((s * R : ℝ) : ℂ) + (y : ℂ) * I)) *
          rindlerWightman a (((s * R : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
        M * (a ^ 2 / (16 * Real.pi ^ 2 * Real.sinh (a * R / 2) ^ 2)) * |y₂ - y₁| := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
    rw [norm_mul]
    have hexp_le : ‖Complex.exp (-I * (Ω : ℂ) * (((s * R : ℝ) : ℂ) + (y : ℂ) * I))‖ ≤ M := by
      rw [Complex.norm_exp]
      have hre : (-I * (Ω : ℂ) * (((s * R : ℝ) : ℂ) + (y : ℂ) * I)).re = Ω * y := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [hre]
      rw [Set.mem_uIoc] at hy
      rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · by_cases hΩ : 0 ≤ Ω
        · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h2 hΩ)).trans (le_max_right _ _)
        · push Not at hΩ
          exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h1.le hΩ.le)).trans
            (le_max_left _ _)
      · by_cases hΩ : 0 ≤ Ω
        · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h2 hΩ)).trans (le_max_left _ _)
        · push Not at hΩ
          exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h1.le hΩ.le)).trans
            (le_max_right _ _)
    have hW_le : ‖rindlerWightman a (((s * R : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
        a ^ 2 / (16 * Real.pi ^ 2 * Real.sinh (a * R / 2) ^ 2) := by
      unfold rindlerWightman
      rw [norm_div, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha.le,
        norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, norm_pow]
      have hsinh_le : Real.sinh (a * R / 2) ^ 2 ≤
          ‖Complex.sinh ((a : ℂ) * (((s * R : ℝ) : ℂ) + (y : ℂ) * I) / 2)‖ ^ 2 := by
        rw [norm_sq_sinh]
        have hre : ((a : ℂ) * (((s * R : ℝ) : ℂ) + (y : ℂ) * I) / 2).re = s * (a * R / 2) := by
          simp [Complex.mul_re]; ring
        rw [hre]
        have hsq : Real.sinh (s * (a * R / 2)) ^ 2 = Real.sinh (a * R / 2) ^ 2 := by
          rcases hs with rfl | rfl
          · simp
          · simp [Real.sinh_neg]
        rw [hsq]
        linarith [sq_nonneg (Real.sin ((a : ℂ) * (((s * R : ℝ) : ℂ) + (y : ℂ) * I) / 2).im)]
      have hsinh_pos : 0 < Real.sinh (a * R / 2) :=
        Real.sinh_pos_iff.mpr (by positivity)
      refine div_le_div_of_nonneg_left (sq_nonneg a) (by positivity) ?_
      exact mul_le_mul_of_nonneg_left hsinh_le (by positivity)
    exact mul_le_mul hexp_le hW_le (norm_nonneg _) hM
  have htail : Tendsto (fun R : ℝ =>
      M * (a ^ 2 / (16 * Real.pi ^ 2 * Real.sinh (a * R / 2) ^ 2)) * |y₂ - y₁|)
      atTop (𝓝 0) := by
    have hsinh_inf : Tendsto (fun R : ℝ => Real.sinh (a * R / 2)) atTop atTop := by
      have hlin : Tendsto (fun R : ℝ => a * R / 2) atTop atTop :=
        (tendsto_id.const_mul_atTop ha).atTop_div_const two_pos
      have hge : ∀ᶠ x : ℝ in atTop, Real.exp x / 2 - 1 ≤ Real.sinh x := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
        rw [Real.sinh_eq]
        have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        linarith
      have hsub : Tendsto (fun x : ℝ => Real.exp x / 2 - 1) atTop atTop :=
        ((Real.tendsto_exp_atTop.atTop_div_const two_pos).atTop_add tendsto_const_nhds)
      exact (tendsto_atTop_mono' atTop hge hsub).comp hlin
    have hsq_inf : Tendsto (fun R : ℝ => Real.sinh (a * R / 2) ^ 2) atTop atTop := by
      simpa only [sq] using hsinh_inf.atTop_mul_atTop₀ hsinh_inf
    have hden_inf : Tendsto (fun R : ℝ => 16 * Real.pi ^ 2 * Real.sinh (a * R / 2) ^ 2)
        atTop atTop :=
      hsq_inf.const_mul_atTop (by positivity)
    have hdiv : Tendsto (fun R : ℝ => a ^ 2 / (16 * Real.pi ^ 2 * Real.sinh (a * R / 2) ^ 2))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden_inf
    simpa only [mul_zero, zero_mul] using (hdiv.const_mul M).mul_const |y₂ - y₁|
  exact squeeze_zero_norm' hbound htail

private theorem boundary_eq_two_pi_I_mul_of_laurent {g : ℂ → ℂ} {a b c d : ℝ}
    (ha : a < 0) (hb : 0 < b) (hc : c < 0) (hd : 0 < d) {c₂ c₁ h0 : ℂ}
    (hdiff : ∀ z ∈ ([[a, b]] ×ℂ [[c, d]]), z ≠ 0 → DifferentiableAt ℂ g z)
    (hlim : Tendsto (fun w : ℂ => g w - (c₂ * (1 / w ^ 2) + c₁ / w)) (𝓝[≠] 0) (𝓝 h0)) :
    PhysProof.RealAxisGluing.boundary g a b c d = 2 * I * (Real.pi : ℂ) * c₁ := by
  let H : ℂ → ℂ := fun z =>
    if z = 0 then h0 else g z - (c₂ * (1 / z ^ 2) + c₁ / z)
  have hsing_diff : ∀ z : ℂ, z ≠ 0 →
      DifferentiableAt ℂ (fun w : ℂ => c₂ * (1 / w ^ 2) + c₁ / w) z := fun z hz =>
    (((differentiableAt_const (1 : ℂ)).div ((differentiableAt_id (x := z)).pow 2)
      (pow_ne_zero 2 hz)).const_mul c₂).add
      ((differentiableAt_const c₁).div (differentiableAt_id (x := z)) hz)
  have hH_cont : ContinuousOn H ([[a, b]] ×ℂ [[c, d]]) := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      have hH0 : H 0 = h0 := by simp [H]
      have hcontAt : ContinuousAt H 0 := by
        rw [ContinuousAt, hH0, tendsto_def]
        intro s hs
        have h1 : (fun w : ℂ => g w - (c₂ * (1 / w ^ 2) + c₁ / w)) ⁻¹' s ∈ 𝓝[≠] (0 : ℂ) :=
          hlim hs
        rw [mem_nhdsWithin] at h1
        obtain ⟨u, hu_open, h0u, hsub⟩ := h1
        refine Filter.mem_of_superset (hu_open.mem_nhds h0u) fun w hw => ?_
        by_cases hw0 : w = 0
        · subst hw0
          simpa [H] using mem_of_mem_nhds hs
        · have hmem : w ∈ u ∩ ({(0 : ℂ)}ᶜ) := ⟨hw, hw0⟩
          have hw_s := hsub hmem
          simpa [H, hw0] using hw_s
      exact hcontAt.continuousWithinAt
    · have hcontAt : ContinuousAt H z := by
        refine ((hdiff z hz hz0).sub (hsing_diff z hz0)).continuousAt.congr ?_
        filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
        simp [H, hw]
      exact hcontAt.continuousWithinAt
  have hH_bdy : PhysProof.RealAxisGluing.boundary H a b c d = 0 := by
    refine PhysProof.RealAxisGluing.boundary_zero hH_cont (fun z hz hzim => ?_) a b c d Subset.rfl
    have hz0 : z ≠ 0 := fun h => hzim (by simp [h])
    refine ((hdiff z hz hz0).sub (hsing_diff z hz0)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
    simp [H, hw]
  have hcongr_h : ∀ y ∈ [[c, d]], y ≠ 0 →
      (∫ x in a..b, H ((x : ℂ) + (y : ℂ) * I)) =
        (∫ x in a..b, g ((x : ℂ) + (y : ℂ) * I)) -
          (c₂ * (∫ x in a..b, (1 : ℂ) / ((x : ℂ) + (y : ℂ) * I) ^ 2) +
            ∫ x in a..b, c₁ / ((x : ℂ) + (y : ℂ) * I)) := by
    intro y hy hy0
    have hneq : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := fun x h0 =>
      hy0 (by have := congrArg Complex.im h0; simpa using this)
    have hfun : (fun x : ℝ => H ((x : ℂ) + (y : ℂ) * I)) =
        fun x : ℝ => g ((x : ℂ) + (y : ℂ) * I) -
          (c₂ * (1 / ((x : ℂ) + (y : ℂ) * I) ^ 2) + c₁ / ((x : ℂ) + (y : ℂ) * I)) :=
      funext fun x => by simp [H, hneq x]
    rw [hfun]
    have hgi : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (y : ℂ) * I)) volume a b := by
      refine ContinuousOn.intervalIntegrable fun x hx => ?_
      have hmem : (x : ℂ) + (y : ℂ) * I ∈ ([[a, b]] ×ℂ [[c, d]]) := by
        simpa [mem_reProdIm] using And.intro hx hy
      exact (ContinuousAt.comp (g := g) (f := fun t : ℝ => (t : ℂ) + (y : ℂ) * I)
        (hdiff _ hmem (hneq x)).continuousAt
        (Complex.continuous_ofReal.add continuous_const).continuousAt).continuousWithinAt
    have h1i : IntervalIntegrable (fun x : ℝ => (1 : ℂ) / ((x : ℂ) + (y : ℂ) * I) ^ 2)
        volume a b :=
      (continuous_const.div ((Complex.continuous_ofReal.add continuous_const).pow 2)
        (fun x => pow_ne_zero 2 (hneq x))).intervalIntegrable a b
    have h2i : IntervalIntegrable (fun x : ℝ => c₁ / ((x : ℂ) + (y : ℂ) * I)) volume a b :=
      (continuous_const.div (Complex.continuous_ofReal.add continuous_const)
        hneq).intervalIntegrable a b
    rw [intervalIntegral.integral_sub hgi ((h1i.const_mul c₂).add h2i),
      intervalIntegral.integral_add (h1i.const_mul c₂) h2i,
      intervalIntegral.integral_const_mul]
  have hcongr_v : ∀ x ∈ [[a, b]], x ≠ 0 →
      (∫ y in c..d, H ((x : ℂ) + (y : ℂ) * I)) =
        (∫ y in c..d, g ((x : ℂ) + (y : ℂ) * I)) -
          (c₂ * (∫ y in c..d, (1 : ℂ) / ((x : ℂ) + (y : ℂ) * I) ^ 2) +
            ∫ y in c..d, c₁ / ((x : ℂ) + (y : ℂ) * I)) := by
    intro x hx hx0
    have hneq : ∀ y : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := fun y h0 =>
      hx0 (by have := congrArg Complex.re h0; simpa using this)
    have hfun : (fun y : ℝ => H ((x : ℂ) + (y : ℂ) * I)) =
        fun y : ℝ => g ((x : ℂ) + (y : ℂ) * I) -
          (c₂ * (1 / ((x : ℂ) + (y : ℂ) * I) ^ 2) + c₁ / ((x : ℂ) + (y : ℂ) * I)) :=
      funext fun y => by simp [H, hneq y]
    rw [hfun]
    have hgi : IntervalIntegrable (fun y : ℝ => g ((x : ℂ) + (y : ℂ) * I)) volume c d := by
      refine ContinuousOn.intervalIntegrable fun y hy => ?_
      have hmem : (x : ℂ) + (y : ℂ) * I ∈ ([[a, b]] ×ℂ [[c, d]]) := by
        simpa [mem_reProdIm] using And.intro hx hy
      exact (ContinuousAt.comp (g := g) (f := fun t : ℝ => (x : ℂ) + (t : ℂ) * I)
        (hdiff _ hmem (hneq y)).continuousAt
        (continuous_const.add
          (Complex.continuous_ofReal.mul continuous_const)).continuousAt).continuousWithinAt
    have h1i : IntervalIntegrable (fun y : ℝ => (1 : ℂ) / ((x : ℂ) + (y : ℂ) * I) ^ 2)
        volume c d :=
      (continuous_const.div
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).pow 2)
        (fun y => pow_ne_zero 2 (hneq y))).intervalIntegrable c d
    have h2i : IntervalIntegrable (fun y : ℝ => c₁ / ((x : ℂ) + (y : ℂ) * I)) volume c d :=
      (continuous_const.div
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
        hneq).intervalIntegrable c d
    rw [intervalIntegral.integral_sub hgi ((h1i.const_mul c₂).add h2i),
      intervalIntegral.integral_add (h1i.const_mul c₂) h2i,
      intervalIntegral.integral_const_mul]
  have hsplit : PhysProof.RealAxisGluing.boundary H a b c d =
      PhysProof.RealAxisGluing.boundary g a b c d -
        (c₂ * PhysProof.RealAxisGluing.boundary invSq a b c d +
          PhysProof.RealAxisGluing.boundary (constDivId c₁) a b c d) := by
    unfold PhysProof.RealAxisGluing.boundary invSq constDivId
    rw [hcongr_h c left_mem_uIcc hc.ne, hcongr_h d right_mem_uIcc hd.ne',
      hcongr_v b right_mem_uIcc hb.ne', hcongr_v a left_mem_uIcc ha.ne]
    ring
  rw [hH_bdy, boundary_inv_sq_eq_zero ha hb hc hd, boundary_div_eq_two_pi_I ha hb hc hd c₁,
    mul_zero, zero_add] at hsplit
  exact (sub_eq_zero.mp hsplit.symm)

theorem rindler_planck_spectrum {a ε : ℝ} (ha : 0 < a) (hε0 : 0 < ε)
    (hε1 : ε < 2 * Real.pi / a) {Ω : ℝ} (hΩ : Ω ≠ 0) :
    stripResponse (rindlerWightman a) Ω ε = ((planckRate a Ω : ℝ) : ℂ) := by
  let β : ℝ := 2 * Real.pi / a
  let y₁ : ℝ := -ε
  let y₂ : ℝ := β - ε
  have hy₁ : y₁ < 0 := neg_lt_zero.mpr hε0
  have hy₂ : 0 < y₂ := sub_pos.mpr hε1
  let g : ℂ → ℂ := fun z => Complex.exp (-I * (Ω : ℂ) * z) * rindlerWightman a z
  let c₂ : ℂ := -1 / (4 * (Real.pi : ℂ) ^ 2)
  let c₁ : ℂ := I * (Ω : ℂ) / (4 * (Real.pi : ℂ) ^ 2)
  let h0val : ℂ := ((a : ℂ) ^ 2) / (48 * (Real.pi : ℂ) ^ 2) +
    ((Ω : ℂ) ^ 2) / (8 * (Real.pi : ℂ) ^ 2)
  have hlim : Tendsto (fun w : ℂ => g w - (c₂ * (1 / w ^ 2) + c₁ / w)) (𝓝[≠] 0) (𝓝 h0val) := by
    have ht1 := tendsto_rindler_sub_inertial ha
    have ht2 := tendsto_exp_sub_one_sub_div_sq (-I * (Ω : ℂ))
    have hexp0 : Tendsto (fun w : ℂ => Complex.exp (-I * (Ω : ℂ) * w)) (𝓝[≠] 0) (𝓝 1) := by
      have hc : ContinuousAt (fun w : ℂ => Complex.exp (-I * (Ω : ℂ) * w)) 0 :=
        (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt
      have h0 : Complex.exp (-I * (Ω : ℂ) * 0) = 1 := by simp
      rw [← h0]
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    have hsum := (hexp0.mul ht1).add (ht2.const_mul (-1 / (4 * (Real.pi : ℂ) ^ 2)))
    have hval : 1 * (((a : ℂ) ^ 2) / (48 * (Real.pi : ℂ) ^ 2)) +
        (-1 / (4 * (Real.pi : ℂ) ^ 2)) * ((-I * (Ω : ℂ)) ^ 2 / 2) = h0val := by
      dsimp [h0val]
      have hI : (-I * (Ω : ℂ)) ^ 2 = -((Ω : ℂ) ^ 2) := by rw [mul_pow, neg_sq, I_sq]; ring
      rw [hI]; ring
    rw [hval] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hne : w ≠ 0 := hw
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    dsimp [g, c₂, c₁, rindlerSubInertial, expQuot2]
    field_simp [hne, hpiC]
    ring
  have hg_bdy : ∀ R : ℝ, 0 < R →
      PhysProof.RealAxisGluing.boundary g (-R) R y₁ y₂ = -((Ω / (2 * Real.pi) : ℝ) : ℂ) := by
    intro R hR
    have hdiff : ∀ z ∈ ([[-R, R]] ×ℂ [[y₁, y₂]]), z ≠ 0 → DifferentiableAt ℂ g z := by
      intro z hz hz0
      rw [mem_reProdIm, uIcc_of_le (by linarith : y₁ ≤ y₂)] at hz
      exact (((differentiableAt_id.const_mul (-I * (Ω : ℂ))).cexp).mul
        (rindlerWightman_differentiableAt ha (by linarith [hz.2.1]) (by linarith [hz.2.2]) hz0))
    rw [boundary_eq_two_pi_I_mul_of_laurent (neg_lt_zero.mpr hR) hR hy₁ hy₂ hdiff hlim]
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    dsimp [c₁]
    push_cast
    have hcalc : (2 : ℂ) * I * (Real.pi : ℂ) * (I * (Ω : ℂ) / (4 * (Real.pi : ℂ) ^ 2)) =
        (I * I) * ((Ω : ℂ) / (2 * (Real.pi : ℂ))) := by
      field_simp [hpiC]; ring
    rw [hcalc, I_mul_I]
    ring
  have hbot_eq : (fun x : ℝ => g ((x : ℂ) + (y₁ : ℂ) * I)) =
      fun τ : ℝ => Complex.exp (-I * (Ω : ℂ) * ((τ : ℂ) - (ε : ℂ) * I)) *
        rindlerWightman a ((τ : ℂ) - (ε : ℂ) * I) := by
    funext x
    dsimp [g, y₁]
    congr 2 <;> (push_cast; ring)
  have htop_eq : (fun x : ℝ => g ((x : ℂ) + (y₂ : ℂ) * I)) =
      fun τ : ℝ => ((Real.exp (β * Ω) : ℝ) : ℂ) *
        (Complex.exp (-I * (Ω : ℂ) * ((τ : ℂ) - (ε : ℂ) * I)) *
          rindlerWightman a ((τ : ℂ) - (ε : ℂ) * I)) := by
    funext τ
    dsimp [g, y₂]
    have hz : (τ : ℂ) + ((β - ε : ℝ) : ℂ) * I =
        ((τ : ℂ) - (ε : ℂ) * I) + (β : ℂ) * I := by
      push_cast; ring
    rw [hz, rindlerWightman_periodic ha, ← mul_assoc]
    congr 1
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp
    ring
  have hint₁ : Integrable (fun x : ℝ => g ((x : ℂ) + (y₁ : ℂ) * I)) := by
    rw [hbot_eq]
    exact rindler_integrable_horiz ha hε0 hε1 Ω
  have hint₂ : Integrable (fun x : ℝ => g ((x : ℂ) + (y₂ : ℂ) * I)) := by
    rw [htop_eq]
    exact (rindler_integrable_horiz ha hε0 hε1 Ω).const_mul _
  have hright : Tendsto (fun R : ℝ => ∫ y in y₁..y₂, g ((R : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
    simpa [g] using rindler_vertical_tendsto_zero ha Ω y₁ y₂ 1 (Or.inl rfl)
  have hleft : Tendsto (fun R : ℝ => ∫ y in y₁..y₂, g (((-R : ℝ) : ℂ) + (y : ℂ) * I))
      atTop (𝓝 0) := by
    simpa [g] using rindler_vertical_tendsto_zero ha Ω y₁ y₂ (-1) (Or.inr rfl)
  have hbdy_lim : Tendsto (fun R : ℝ => PhysProof.RealAxisGluing.boundary g (-R) R y₁ y₂)
      atTop (𝓝 (-((Ω / (2 * Real.pi) : ℝ) : ℂ))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact (hg_bdy R hR).symm
  have hsub := horizontal_integral_sub_eq_of_boundary_tendsto hint₁ hint₂ hbdy_lim hright hleft
  rw [hbot_eq, htop_eq, integral_const_mul] at hsub
  change stripResponse (rindlerWightman a) Ω ε -
      ((Real.exp (β * Ω) : ℝ) : ℂ) * stripResponse (rindlerWightman a) Ω ε =
    -((Ω / (2 * Real.pi) : ℝ) : ℂ) at hsub
  have hfac : ((Real.exp (β * Ω) - 1 : ℝ) : ℂ) * stripResponse (rindlerWightman a) Ω ε =
      ((Ω / (2 * Real.pi) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one]
    linear_combination -hsub
  have hexp_ne : Real.exp (β * Ω) - 1 ≠ 0 := by
    intro h0
    have hprod : β * Ω = 0 := Real.exp_injective (by rw [Real.exp_zero]; linarith)
    have hβpos : 0 < β := div_pos (by positivity) ha
    exact hΩ ((mul_eq_zero.mp hprod).resolve_left hβpos.ne')
  have hfacC : ((Real.exp (β * Ω) - 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hexp_ne
  have hsol : stripResponse (rindlerWightman a) Ω ε =
      ((Ω / (2 * Real.pi) : ℝ) : ℂ) / ((Real.exp (β * Ω) - 1 : ℝ) : ℂ) :=
    eq_div_of_mul_eq hfacC (by rw [mul_comm]; exact hfac)
  rw [hsol, ← Complex.ofReal_div]
  congr 1
  unfold planckRate
  have hβΩ : β * Ω = 2 * Real.pi * Ω / a := by dsimp [β]; ring
  rw [hβΩ, div_div]

theorem rindler_regResponse_formula {a ε : ℝ} (ha : 0 < a) (hε0 : 0 < ε)
    (hε1 : ε < 2 * Real.pi / a) {Ω : ℝ} (hΩ : Ω ≠ 0) :
    regResponse (rindlerWightman a) Ω ε =
      ((Real.exp (Ω * ε) * planckRate a Ω : ℝ) : ℂ) := by
  rw [regResponse_eq_exp_mul_stripResponse, rindler_planck_spectrum ha hε0 hε1 hΩ,
    Complex.ofReal_mul]

theorem rindler_regResponse_tendsto_planckRate {a : ℝ} (ha : 0 < a) {Ω : ℝ} (hΩ : Ω ≠ 0) :
    Tendsto (fun ε : ℝ => regResponse (rindlerWightman a) Ω ε)
      (𝓝[>] 0) (𝓝 ((planckRate a Ω : ℝ) : ℂ)) := by
  have hcont : ContinuousAt (fun ε : ℝ => ((Real.exp (Ω * ε) * planckRate a Ω : ℝ) : ℂ)) 0 :=
    (Complex.continuous_ofReal.comp
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        continuous_const)).continuousAt
  have hval : ((Real.exp (Ω * 0) * planckRate a Ω : ℝ) : ℂ) = ((planckRate a Ω : ℝ) : ℂ) := by
    simp
  rw [← hval]
  have hmem : Ioo (0 : ℝ) (2 * Real.pi / a) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (div_pos (by positivity) ha)
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [hmem] with ε hε
  exact (rindler_regResponse_formula ha hε.1 hε.2 hΩ).symm

private theorem ccosh_def (u : ℂ) :
    Complex.cosh u = (Complex.exp u + Complex.exp (-u)) / 2 := rfl

private theorem csinh_def (u : ℂ) :
    Complex.sinh u = (Complex.exp u - Complex.exp (-u)) / 2 := rfl

theorem rindler_planck_spectrum_zero {a ε : ℝ} (ha : 0 < a) (hε0 : 0 < ε)
    (hε1 : ε < 2 * Real.pi / a) :
    stripResponse (rindlerWightman a) 0 ε = ((a / (4 * Real.pi ^ 2) : ℝ) : ℂ) := by
  let F : ℝ → ℂ := fun τ =>
    ((a : ℂ) / (8 * (Real.pi : ℂ) ^ 2)) *
      (Complex.cosh ((a : ℂ) * ((τ : ℂ) - (ε : ℂ) * I) / 2) /
        Complex.sinh ((a : ℂ) * ((τ : ℂ) - (ε : ℂ) * I) / 2))
  have hsinh_ne : ∀ τ : ℝ, Complex.sinh ((a : ℂ) * ((τ : ℂ) - (ε : ℂ) * I) / 2) ≠ 0 := by
    intro τ
    have him : ((a : ℂ) * ((τ : ℂ) - (ε : ℂ) * I) / 2).im = -(a * ε / 2) := by
      simp [Complex.mul_im]; ring
    have hθ : a * ε / 2 < Real.pi := by
      have h1 := mul_lt_mul_of_pos_left hε1 ha
      rw [mul_div_cancel₀ _ ha.ne'] at h1
      linarith
    have hne : (a : ℂ) * ((τ : ℂ) - (ε : ℂ) * I) / 2 ≠ 0 := fun h0 => by
      have him0 : -(a * ε / 2) = 0 := by
        have := congrArg Complex.im h0
        rwa [him, Complex.zero_im] at this
      nlinarith [mul_pos ha hε0]
    exact sinh_ne_zero_of_im_mem_Ioo (by rw [him]; linarith)
      (by rw [him]; linarith [mul_pos ha hε0]) hne
  have hderiv : ∀ τ : ℝ, HasDerivAt F (rindlerWightman a ((τ : ℂ) - (ε : ℂ) * I)) τ := by
    intro τ
    have hu : HasDerivAt (fun t : ℝ => (a : ℂ) * ((t : ℂ) - (ε : ℂ) * I) / 2) ((a : ℂ) / 2) τ := by
      have h1 := ((Complex.ofRealCLM.hasDerivAt (x := τ)).sub_const ((ε : ℂ) * I)).const_mul (a : ℂ)
      simpa [mul_one] using h1.div_const 2
    have hc : HasDerivAt (fun t : ℝ => Complex.cosh ((a : ℂ) * ((t : ℂ) - (ε : ℂ) * I) / 2))
        (Complex.sinh ((a : ℂ) * ((τ : ℂ) - (ε : ℂ) * I) / 2) * ((a : ℂ) / 2)) τ :=
      (Complex.hasDerivAt_cosh _).comp τ hu
    have hs : HasDerivAt (fun t : ℝ => Complex.sinh ((a : ℂ) * ((t : ℂ) - (ε : ℂ) * I) / 2))
        (Complex.cosh ((a : ℂ) * ((τ : ℂ) - (ε : ℂ) * I) / 2) * ((a : ℂ) / 2)) τ :=
      (Complex.hasDerivAt_sinh _).comp τ hu
    have hq := (hc.div hs (hsinh_ne τ)).const_mul ((a : ℂ) / (8 * (Real.pi : ℂ) ^ 2))
    refine hq.congr_deriv ?_
    unfold rindlerWightman
    let u : ℂ := (a : ℂ) * ((τ : ℂ) - (ε : ℂ) * I) / 2
    have hcs : Complex.cosh u ^ 2 - Complex.sinh u ^ 2 = 1 := Complex.cosh_sq_sub_sinh_sq u
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hsn : Complex.sinh u ≠ 0 := hsinh_ne τ
    have hnum : Complex.sinh u * ((a : ℂ) / 2) * Complex.sinh u -
        Complex.cosh u * (Complex.cosh u * ((a : ℂ) / 2)) =
        -((a : ℂ) / 2) := by
      linear_combination -(((a : ℂ) / 2) * hcs)
    change ((a : ℂ) / (8 * (Real.pi : ℂ) ^ 2)) *
        ((Complex.sinh u * ((a : ℂ) / 2) * Complex.sinh u -
          Complex.cosh u * (Complex.cosh u * ((a : ℂ) / 2))) / Complex.sinh u ^ 2) =
      -((a : ℂ) ^ 2) / (16 * (Real.pi : ℂ) ^ 2 * Complex.sinh u ^ 2)
    rw [hnum]
    field_simp [hpiC, hsn]
    ring
  have hlim_pos : Tendsto F atTop (𝓝 ((a : ℂ) / (8 * (Real.pi : ℂ) ^ 2))) := by
    have hneg_exp : Tendsto (fun τ : ℝ =>
        Complex.exp (-((a : ℂ) * ((τ : ℂ) - (ε : ℂ) * I)))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : (fun τ : ℝ => ‖Complex.exp (-((a : ℂ) * ((τ : ℂ) - (ε : ℂ) * I)))‖) =
          fun τ : ℝ => Real.exp (-(a * τ)) := by
        funext τ
        rw [Complex.norm_exp]
        congr 1
        simp [Complex.mul_re]
      rw [hnorm]
      exact Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop ha))
    have hfrac : Tendsto (fun τ : ℝ =>
        (1 + Complex.exp (-((a : ℂ) * ((τ : ℂ) - (ε : ℂ) * I)))) /
          (1 - Complex.exp (-((a : ℂ) * ((τ : ℂ) - (ε : ℂ) * I))))) atTop (𝓝 1) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℂ))).add hneg_exp
      have h2 := (tendsto_const_nhds (x := (1 : ℂ))).sub hneg_exp
      have hd := h1.div h2 (by norm_num)
      simp only [add_zero, sub_zero, div_one] at hd
      exact hd
    have hmul : Tendsto (fun τ : ℝ =>
        ((a : ℂ) / (8 * (Real.pi : ℂ) ^ 2)) *
          ((1 + Complex.exp (-((a : ℂ) * ((τ : ℂ) - (ε : ℂ) * I)))) /
            (1 - Complex.exp (-((a : ℂ) * ((τ : ℂ) - (ε : ℂ) * I))))))
        atTop (𝓝 ((a : ℂ) / (8 * (Real.pi : ℂ) ^ 2))) := by
      simpa using hfrac.const_mul ((a : ℂ) / (8 * (Real.pi : ℂ) ^ 2))
    refine hmul.congr fun τ => ?_
    dsimp [F]
    congr 1
    set u : ℂ := (a : ℂ) * ((τ : ℂ) - (ε : ℂ) * I) / 2
    have h2u : -((a : ℂ) * ((τ : ℂ) - (ε : ℂ) * I)) = -(2 * u) := by dsimp [u]; ring
    rw [h2u, ccosh_def, csinh_def]
    have hmul_exp : Complex.exp u * Complex.exp (-(2 * u)) = Complex.exp (-u) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hden_ne : Complex.exp u - Complex.exp (-u) ≠ 0 := by
      intro h0
      apply hsinh_ne τ
      change Complex.sinh u = 0
      rw [csinh_def, h0, zero_div]
    have hden2_ne : 1 - Complex.exp (-(2 * u)) ≠ 0 := by
      intro h0
      apply hden_ne
      calc Complex.exp u - Complex.exp (-u)
          = Complex.exp u * (1 - Complex.exp (-(2 * u))) := by rw [mul_sub, mul_one, hmul_exp]
        _ = 0 := by rw [h0, mul_zero]
    rw [div_div_div_cancel_right₀ (two_ne_zero : (2 : ℂ) ≠ 0),
      div_eq_div_iff hden2_ne hden_ne]
    rw [← hmul_exp]
    ring
  have hlim_neg : Tendsto (fun R : ℝ => F (-R)) atTop
      (𝓝 (-((a : ℂ) / (8 * (Real.pi : ℂ) ^ 2)))) := by
    have hpos_exp : Tendsto (fun R : ℝ =>
        Complex.exp ((a : ℂ) * (((-R : ℝ) : ℂ) - (ε : ℂ) * I))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : (fun R : ℝ => ‖Complex.exp ((a : ℂ) * (((-R : ℝ) : ℂ) - (ε : ℂ) * I))‖) =
          fun R : ℝ => Real.exp (-(a * R)) := by
        funext R
        rw [Complex.norm_exp]
        congr 1
        simp [Complex.mul_re]
      rw [hnorm]
      exact Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop ha))
    have hfrac : Tendsto (fun R : ℝ =>
        (Complex.exp ((a : ℂ) * (((-R : ℝ) : ℂ) - (ε : ℂ) * I)) + 1) /
          (Complex.exp ((a : ℂ) * (((-R : ℝ) : ℂ) - (ε : ℂ) * I)) - 1)) atTop (𝓝 (-1)) := by
      have h1 := hpos_exp.add (tendsto_const_nhds (x := (1 : ℂ)))
      have h2 := hpos_exp.sub (tendsto_const_nhds (x := (1 : ℂ)))
      have hd := h1.div h2 (by norm_num)
      simp only [zero_add, zero_sub, div_neg, div_one] at hd
      exact hd
    have hmul : Tendsto (fun R : ℝ =>
        ((a : ℂ) / (8 * (Real.pi : ℂ) ^ 2)) *
          ((Complex.exp ((a : ℂ) * (((-R : ℝ) : ℂ) - (ε : ℂ) * I)) + 1) /
            (Complex.exp ((a : ℂ) * (((-R : ℝ) : ℂ) - (ε : ℂ) * I)) - 1)))
        atTop (𝓝 (-((a : ℂ) / (8 * (Real.pi : ℂ) ^ 2)))) := by
      simpa using hfrac.const_mul ((a : ℂ) / (8 * (Real.pi : ℂ) ^ 2))
    refine hmul.congr fun R => ?_
    dsimp [F]
    congr 1
    set u : ℂ := (a : ℂ) * (((-R : ℝ) : ℂ) - (ε : ℂ) * I) / 2
    have h2u : (a : ℂ) * (((-R : ℝ) : ℂ) - (ε : ℂ) * I) = 2 * u := by dsimp [u]; ring
    rw [h2u, ccosh_def, csinh_def]
    have hmul_exp : Complex.exp (-u) * Complex.exp (2 * u) = Complex.exp u := by
      rw [← Complex.exp_add]; congr 1; ring
    have hden_ne : Complex.exp u - Complex.exp (-u) ≠ 0 := by
      intro h0
      apply hsinh_ne (-R)
      change Complex.sinh u = 0
      rw [csinh_def, h0, zero_div]
    have hden2_ne : Complex.exp (2 * u) - 1 ≠ 0 := by
      intro h0
      apply hden_ne
      calc Complex.exp u - Complex.exp (-u)
          = Complex.exp (-u) * (Complex.exp (2 * u) - 1) := by rw [mul_sub, mul_one, hmul_exp]
        _ = 0 := by rw [h0, mul_zero]
    rw [div_div_div_cancel_right₀ (two_ne_zero : (2 : ℂ) ≠ 0),
      div_eq_div_iff hden2_ne hden_ne]
    rw [← hmul_exp]
    ring
  have hint : Integrable (fun τ : ℝ => rindlerWightman a ((τ : ℂ) - (ε : ℂ) * I)) := by
    simpa using rindler_integrable_horiz ha hε0 hε1 0
  have hI_lim : Tendsto (fun R : ℝ =>
      ∫ τ in (-R)..R, rindlerWightman a ((τ : ℂ) - (ε : ℂ) * I))
      atTop (𝓝 (∫ τ : ℝ, rindlerWightman a ((τ : ℂ) - (ε : ℂ) * I))) :=
    intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  have hF_lim : Tendsto (fun R : ℝ =>
      ∫ τ in (-R)..R, rindlerWightman a ((τ : ℂ) - (ε : ℂ) * I))
      atTop (𝓝 (((a : ℂ) / (8 * (Real.pi : ℂ) ^ 2)) - (-((a : ℂ) / (8 * (Real.pi : ℂ) ^ 2))))) := by
    refine (hlim_pos.sub hlim_neg).congr fun R => ?_
    symm
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hderiv τ) ?_
    exact hint.intervalIntegrable
  have heq := tendsto_nhds_unique hI_lim hF_lim
  unfold stripResponse
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
  rw [heq]
  push_cast
  ring

theorem rindler_planck_limit_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (planckRate a) (𝓝[≠] 0) (𝓝 (a / (4 * Real.pi ^ 2))) := by
  have hderiv : HasDerivAt (fun x : ℝ => Real.exp (2 * Real.pi * x / a)) (2 * Real.pi / a) 0 := by
    have hlin : HasDerivAt (fun x : ℝ => 2 * Real.pi * x / a) (2 * Real.pi / a) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi)).div_const a
    have hcomp := (Real.hasDerivAt_exp (2 * Real.pi * 0 / a)).comp 0 hlin
    exact hcomp.congr_deriv (by simp)
  have hsl : Tendsto (fun Ω : ℝ => (Real.exp (2 * Real.pi * Ω / a) - 1) / Ω)
      (𝓝[≠] 0) (𝓝 (2 * Real.pi / a)) := by
    have h := hderiv.tendsto_slope_zero
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with Ω _
    simp [div_eq_inv_mul, mul_zero, Real.exp_zero]
  have hinv := hsl.inv₀ (div_pos (by positivity) ha).ne'
  have hdiv := hinv.div_const (2 * Real.pi)
  have hval : (2 * Real.pi / a)⁻¹ / (2 * Real.pi) = a / (4 * Real.pi ^ 2) := by
    field_simp [ha.ne', Real.pi_pos.ne']
    ring
  rw [hval] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Ω hΩ
  unfold planckRate
  field_simp [hΩ, Real.pi_pos.ne']

theorem planckRate_zero_accel_limit {Ω : ℝ} (hΩ : 0 < Ω) :
    Tendsto (fun a : ℝ => planckRate a Ω) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun a : ℝ => planckRate a (-Ω)) (𝓝[>] 0) (𝓝 (Ω / (2 * Real.pi))) := by
  have hinv_top : Tendsto (fun a : ℝ => 2 * Real.pi * Ω / a) (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun a : ℝ => a⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
    simpa only [div_eq_mul_inv] using h1.const_mul_atTop (by positivity : (0 : ℝ) < 2 * Real.pi * Ω)
  constructor
  · have hexp_top : Tendsto (fun a : ℝ => Real.exp (2 * Real.pi * Ω / a)) (𝓝[>] 0) atTop :=
      Real.tendsto_exp_atTop.comp hinv_top
    have hsub_top : Tendsto (fun a : ℝ => Real.exp (2 * Real.pi * Ω / a) - 1) (𝓝[>] 0) atTop :=
      hexp_top.atTop_add tendsto_const_nhds
    have hden_top : Tendsto (fun a : ℝ => 2 * Real.pi * (Real.exp (2 * Real.pi * Ω / a) - 1))
        (𝓝[>] 0) atTop :=
      hsub_top.const_mul_atTop (by positivity)
    exact tendsto_const_nhds.div_atTop hden_top
  · have hneg_zero : Tendsto (fun a : ℝ => Real.exp (-(2 * Real.pi * Ω / a)))
        (𝓝[>] 0) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hinv_top)
    have hden : Tendsto (fun a : ℝ => 2 * Real.pi * (1 - Real.exp (-(2 * Real.pi * Ω / a))))
        (𝓝[>] 0) (𝓝 (2 * Real.pi)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hneg_zero).const_mul (2 * Real.pi)
    have hlim : Tendsto (fun a : ℝ =>
        Ω / (2 * Real.pi * (1 - Real.exp (-(2 * Real.pi * Ω / a)))))
        (𝓝[>] 0) (𝓝 (Ω / (2 * Real.pi))) :=
      tendsto_const_nhds.div hden (by positivity)
    refine hlim.congr fun a => ?_
    unfold planckRate
    have hneg : 2 * Real.pi * -Ω / a = -(2 * Real.pi * Ω / a) := by ring
    have hden_neg : 2 * Real.pi * (Real.exp (-(2 * Real.pi * Ω / a)) - 1) =
        -(2 * Real.pi * (1 - Real.exp (-(2 * Real.pi * Ω / a)))) := by ring
    rw [hneg, hden_neg, div_neg, neg_div, neg_neg]

private theorem inertial_integrable_horiz {y : ℝ} (hy : y ≠ 0) (Ω : ℝ) :
    Integrable (fun τ : ℝ =>
      Complex.exp (-I * (Ω : ℂ) * ((τ : ℂ) + (y : ℂ) * I)) *
        inertialWightman ((τ : ℂ) + (y : ℂ) * I)) := by
  have hne : ∀ τ : ℝ, (τ : ℂ) + (y : ℂ) * I ≠ 0 := fun τ h0 =>
    hy (by have := congrArg Complex.im h0; simpa using this)
  have hcont : Continuous (fun τ : ℝ =>
      Complex.exp (-I * (Ω : ℂ) * ((τ : ℂ) + (y : ℂ) * I)) *
        inertialWightman ((τ : ℂ) + (y : ℂ) * I)) := by
    refine Continuous.mul (by fun_prop) ?_
    unfold inertialWightman
    refine continuous_const.div (continuous_const.mul
      ((Complex.continuous_ofReal.add continuous_const).pow 2)) fun τ =>
        mul_ne_zero (mul_ne_zero (by norm_num)
          (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')))
          (pow_ne_zero 2 (hne τ))
  let C : ℝ := Real.exp (Ω * y) / (4 * Real.pi ^ 2)
  refine ((integrable_inv_sq_add |y| (abs_pos.mpr hy)).const_mul C).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun τ => ?_)
  rw [norm_mul]
  have hexp : ‖Complex.exp (-I * (Ω : ℂ) * ((τ : ℂ) + (y : ℂ) * I))‖ = Real.exp (Ω * y) := by
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.mul_im]
  have hW : ‖inertialWightman ((τ : ℂ) + (y : ℂ) * I)‖ =
      (4 * Real.pi ^ 2)⁻¹ * (τ ^ 2 + |y| ^ 2)⁻¹ := by
    unfold inertialWightman
    rw [norm_div, norm_neg, norm_one, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, norm_pow,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_zero, add_zero, add_im, mul_im, zero_add, sq_abs, one_div, mul_inv]
    congr 1
    ring
  rw [hexp, hW]
  dsimp [C]
  rw [div_eq_mul_inv, mul_assoc]

theorem inertial_excitation_zero {ε Ω : ℝ} (hε : 0 < ε) (hΩ : 0 < Ω) :
    stripResponse inertialWightman Ω ε = 0 ∧ regResponse inertialWightman Ω ε = 0 := by
  let g : ℂ → ℂ := fun z => Complex.exp (-I * (Ω : ℂ) * z) * inertialWightman z
  have hg_diff : ∀ z : ℂ, z.im < 0 → DifferentiableAt ℂ g z := by
    intro z hz
    have hne : z ≠ 0 := fun h0 => by rw [h0] at hz; simp at hz
    refine (((differentiableAt_id.const_mul (-I * (Ω : ℂ))).cexp).mul ?_)
    unfold inertialWightman
    exact (differentiableAt_const _).div ((differentiableAt_id.pow 2).const_mul _)
      (mul_ne_zero (mul_ne_zero (by norm_num)
        (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))) (pow_ne_zero 2 hne))
  have htop_eq : ∀ R : ℝ, 0 < R →
      (∫ x in (-R)..R, g ((x : ℂ) + ((-ε : ℝ) : ℂ) * I)) =
        (∫ x in (-R)..R, g ((x : ℂ) + ((-(R + ε) : ℝ) : ℂ) * I)) +
          I * (∫ y in (-(R + ε))..(-ε), g ((R : ℂ) + (y : ℂ) * I)) -
          I * (∫ y in (-(R + ε))..(-ε), g (((-R : ℝ) : ℂ) + (y : ℂ) * I)) := by
    intro R hR
    have hrect_d : ∀ z ∈ ([[-R, R]] ×ℂ [[-(R + ε), -ε]]), DifferentiableAt ℂ g z := by
      intro z hz
      rw [mem_reProdIm, uIcc_of_le (by linarith : -R ≤ R),
        uIcc_of_le (by linarith : -(R + ε) ≤ -ε)] at hz
      exact hg_diff z (by linarith [hz.2.2])
    have h0 := PhysProof.RealAxisGluing.boundary_zero
      (fun z hz => (hrect_d z hz).continuousAt.continuousWithinAt)
      (fun z hz _ => hrect_d z hz) (-R) R (-(R + ε)) (-ε) Subset.rfl
    unfold PhysProof.RealAxisGluing.boundary at h0
    linear_combination -h0
  have hnorm_le : ∀ z : ℂ, z.im ≤ -ε → ∀ R : ℝ, 0 < R → R ^ 2 ≤ z.re ^ 2 + z.im ^ 2 →
      ‖g z‖ ≤ 1 / (4 * Real.pi ^ 2 * R ^ 2) := by
    intro z hzim R hR hzR
    dsimp [g, inertialWightman]
    rw [norm_mul, Complex.norm_exp, norm_div, norm_neg, norm_one, norm_mul, norm_mul,
      norm_pow, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : (-I * (Ω : ℂ) * z).re = Ω * z.im := by simp [Complex.mul_re, Complex.mul_im]
    rw [hre]
    have hexp1 : Real.exp (Ω * z.im) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have hpos_sq : 0 < z.re * z.re + z.im * z.im := by nlinarith
    have hden : 4 * Real.pi ^ 2 * R ^ 2 ≤ 4 * Real.pi ^ 2 * (z.re * z.re + z.im * z.im) := by
      have hsq : R ^ 2 ≤ z.re * z.re + z.im * z.im := by nlinarith
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    calc Real.exp (Ω * z.im) * (1 / (4 * Real.pi ^ 2 * (z.re * z.re + z.im * z.im)))
        ≤ 1 * (1 / (4 * Real.pi ^ 2 * (z.re * z.re + z.im * z.im))) :=
          mul_le_mul_of_nonneg_right hexp1 (by positivity)
      _ ≤ 1 / (4 * Real.pi ^ 2 * R ^ 2) := by
          rw [one_mul]
          exact div_le_div_of_nonneg_left zero_le_one (by positivity) hden
  have hbot_lim : Tendsto (fun R : ℝ =>
      ∫ x in (-R)..R, g ((x : ℂ) + ((-(R + ε) : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
    have hbd : ∀ᶠ R : ℝ in atTop,
        ‖∫ x in (-R)..R, g ((x : ℂ) + ((-(R + ε) : ℝ) : ℂ) * I)‖ ≤
          1 / (2 * Real.pi ^ 2 * R) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun x : ℝ =>
        g ((x : ℂ) + ((-(R + ε) : ℝ) : ℂ) * I)) (a := -R) (b := R)
        (C := 1 / (4 * Real.pi ^ 2 * R ^ 2)) fun x _ => by
          refine hnorm_le _ (by simp [Complex.mul_im]; linarith) R hR ?_
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_zero, add_zero, add_im, mul_im, zero_add]
          nlinarith [sq_nonneg x]
      refine hle.trans_eq ?_
      have habs : |R - -R| = 2 * R := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
      rw [habs]
      field_simp [Real.pi_pos.ne', hR.ne']
      ring
    have htail : Tendsto (fun R : ℝ => 1 / (2 * Real.pi ^ 2 * R)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by positivity))
    exact squeeze_zero_norm' hbd htail
  have hvert_lim : ∀ s : ℝ, s = 1 ∨ s = -1 →
      Tendsto (fun R : ℝ => ∫ y in (-(R + ε))..(-ε), g (((s * R : ℝ) : ℂ) + (y : ℂ) * I))
        atTop (𝓝 0) := by
    intro s hs
    have hbd : ∀ᶠ R : ℝ in atTop,
        ‖∫ y in (-(R + ε))..(-ε), g (((s * R : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
          1 / (4 * Real.pi ^ 2 * R) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun y : ℝ =>
        g (((s * R : ℝ) : ℂ) + (y : ℂ) * I)) (a := -(R + ε)) (b := -ε)
        (C := 1 / (4 * Real.pi ^ 2 * R ^ 2)) fun y hy => by
          rw [Set.uIoc_of_le (by linarith : -(R + ε) ≤ -ε)] at hy
          refine hnorm_le _ (by simp [hy.2]) R hR ?_
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_zero, add_zero, add_im, zero_add]
          have hs2 : (s * R) ^ 2 = R ^ 2 := by rcases hs with rfl | rfl <;> ring
          rw [hs2]
          nlinarith [sq_nonneg y]
      refine hle.trans_eq ?_
      have habs : |-ε - -(R + ε)| = R := by
        have hsub : -ε - -(R + ε) = R := by ring
        rw [hsub, abs_of_pos hR]
      rw [habs]
      field_simp [Real.pi_pos.ne', hR.ne']
    have htail : Tendsto (fun R : ℝ => 1 / (4 * Real.pi ^ 2 * R)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by positivity))
    exact squeeze_zero_norm' hbd htail
  have hzero : Tendsto (fun R : ℝ => ∫ x in (-R)..R, g ((x : ℂ) + ((-ε : ℝ) : ℂ) * I))
      atTop (𝓝 0) := by
    have hr : Tendsto (fun R : ℝ => ∫ y in (-(R + ε))..(-ε), g ((R : ℂ) + (y : ℂ) * I))
        atTop (𝓝 0) := by simpa using hvert_lim 1 (Or.inl rfl)
    have hl : Tendsto (fun R : ℝ =>
        ∫ y in (-(R + ε))..(-ε), g (((-R : ℝ) : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
      simpa using hvert_lim (-1) (Or.inr rfl)
    have hcomb : Tendsto (fun R : ℝ =>
        (∫ x in (-R)..R, g ((x : ℂ) + ((-(R + ε) : ℝ) : ℂ) * I)) +
          I * (∫ y in (-(R + ε))..(-ε), g ((R : ℂ) + (y : ℂ) * I)) -
          I * (∫ y in (-(R + ε))..(-ε), g (((-R : ℝ) : ℂ) + (y : ℂ) * I))) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero, sub_zero] using
        (hbot_lim.add (hr.const_mul I)).sub (hl.const_mul I)
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact (htop_eq R hR).symm
  have hint := inertial_integrable_horiz (neg_ne_zero.mpr hε.ne') Ω
  have hI_lim : Tendsto (fun R : ℝ => ∫ x in (-R)..R, g ((x : ℂ) + ((-ε : ℝ) : ℂ) * I))
      atTop (𝓝 (∫ x : ℝ, g ((x : ℂ) + ((-ε : ℝ) : ℂ) * I))) :=
    intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  have hstrip : stripResponse inertialWightman Ω ε = 0 := by
    have heq := tendsto_nhds_unique hI_lim hzero
    unfold stripResponse
    refine (integral_congr_ae (Eventually.of_forall fun τ => ?_)).trans heq
    dsimp [g]
    congr 2 <;> (push_cast; ring)
  refine ⟨hstrip, ?_⟩
  rw [regResponse_eq_exp_mul_stripResponse, hstrip, mul_zero]

theorem inertial_zero_gap {ε : ℝ} (hε : 0 < ε) :
    stripResponse inertialWightman 0 ε = 0 := by
  let F : ℝ → ℂ := fun τ => 1 / (4 * (Real.pi : ℂ) ^ 2 * ((τ : ℂ) - (ε : ℂ) * I))
  have hne : ∀ τ : ℝ, (τ : ℂ) - (ε : ℂ) * I ≠ 0 := fun τ h0 => by
    have := congrArg Complex.im h0
    simp at this
    linarith
  have hderiv : ∀ τ : ℝ, HasDerivAt F (inertialWightman ((τ : ℂ) - (ε : ℂ) * I)) τ := by
    intro τ
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) - (ε : ℂ) * I) 1 τ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := τ)).sub_const ((ε : ℂ) * I)
    have hden_ne : 4 * (Real.pi : ℂ) ^ 2 * ((τ : ℂ) - (ε : ℂ) * I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num)
        (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))) (hne τ)
    have hq := (hasDerivAt_const τ (1 : ℂ)).div (h1.const_mul (4 * (Real.pi : ℂ) ^ 2)) hden_ne
    refine hq.congr_deriv ?_
    unfold inertialWightman
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    field_simp [hpiC, hne τ]
    ring
  have hlim_zero : ∀ s : ℝ, s = 1 ∨ s = -1 → Tendsto (fun R : ℝ => F (s * R)) atTop (𝓝 0) := by
    intro s hs
    have hbd : ∀ᶠ R : ℝ in atTop, ‖F (s * R)‖ ≤ 1 / (4 * Real.pi ^ 2 * R) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      dsimp [F]
      rw [norm_div, norm_one, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      have hre : R ≤ ‖((s * R : ℝ) : ℂ) - (ε : ℂ) * I‖ := by
        have h1 := Complex.abs_re_le_norm (((s * R : ℝ) : ℂ) - (ε : ℂ) * I)
        have h2 : (((s * R : ℝ) : ℂ) - (ε : ℂ) * I).re = s * R := by simp
        rw [h2] at h1
        have hs1 : |s * R| = R := by
          rcases hs with rfl | rfl
          · simpa using abs_of_pos hR
          · simp [abs_of_pos hR]
        linarith
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul_of_nonneg_left hre (by positivity))
    exact squeeze_zero_norm' hbd
      (tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by positivity)))
  have hint : Integrable (fun τ : ℝ => inertialWightman ((τ : ℂ) - (ε : ℂ) * I)) := by
    have h := inertial_integrable_horiz (neg_ne_zero.mpr hε.ne') 0
    refine h.congr (Eventually.of_forall fun τ => ?_)
    simp [sub_eq_add_neg]
  have hI_lim := intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  have hF_lim : Tendsto (fun R : ℝ => ∫ τ in (-R)..R, inertialWightman ((τ : ℂ) - (ε : ℂ) * I))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ => F R) atTop (𝓝 0) := by simpa using hlim_zero 1 (Or.inl rfl)
    have h2 : Tendsto (fun R : ℝ => F (-R)) atTop (𝓝 0) := by
      simpa using hlim_zero (-1) (Or.inr rfl)
    have hsub : Tendsto (fun R : ℝ => F R - F (-R)) atTop (𝓝 0) := by
      simpa using h1.sub h2
    refine hsub.congr fun R => ?_
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hderiv τ)
      hint.intervalIntegrable).symm
  unfold stripResponse
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
  exact tendsto_nhds_unique hI_lim hF_lim

theorem inertial_spontaneous_emission {ε Ω : ℝ} (hε : 0 < ε) (hΩ : 0 < Ω) :
    stripResponse inertialWightman (-Ω) ε = ((Ω / (2 * Real.pi) : ℝ) : ℂ) ∧
    regResponse inertialWightman (-Ω) ε =
      ((Real.exp (-(Ω * ε)) * (Ω / (2 * Real.pi)) : ℝ) : ℂ) := by
  let g : ℂ → ℂ := fun z => Complex.exp (-I * ((-Ω : ℝ) : ℂ) * z) * inertialWightman z
  let c₂ : ℂ := -1 / (4 * (Real.pi : ℂ) ^ 2)
  let c₁ : ℂ := -I * (Ω : ℂ) / (4 * (Real.pi : ℂ) ^ 2)
  let h0val : ℂ := ((Ω : ℂ) ^ 2) / (8 * (Real.pi : ℂ) ^ 2)
  have hlim : Tendsto (fun w : ℂ => g w - (c₂ * (1 / w ^ 2) + c₁ / w)) (𝓝[≠] 0) (𝓝 h0val) := by
    have ht := (tendsto_exp_sub_one_sub_div_sq (I * (Ω : ℂ))).const_mul
      (-1 / (4 * (Real.pi : ℂ) ^ 2))
    have hval : (-1 / (4 * (Real.pi : ℂ) ^ 2)) * ((I * (Ω : ℂ)) ^ 2 / 2) = h0val := by
      dsimp [h0val]
      have hI : (I * (Ω : ℂ)) ^ 2 = -((Ω : ℂ) ^ 2) := by rw [mul_pow, I_sq]; ring
      rw [hI]; ring
    rw [hval] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hne : w ≠ 0 := hw
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    dsimp [g, inertialWightman, c₂, c₁, expQuot2]
    have harg : -I * ((-Ω : ℝ) : ℂ) * w = I * (Ω : ℂ) * w := by push_cast; ring
    rw [harg]
    field_simp [hne, hpiC]
    ring
  have hg_bdy : ∀ R : ℝ, 0 < R →
      PhysProof.RealAxisGluing.boundary g (-R) R (-ε) R = ((Ω / (2 * Real.pi) : ℝ) : ℂ) := by
    intro R hR
    have hdiff : ∀ z ∈ ([[-R, R]] ×ℂ [[-ε, R]]), z ≠ 0 → DifferentiableAt ℂ g z := by
      intro z _ hz0
      refine (((differentiableAt_id.const_mul (-I * ((-Ω : ℝ) : ℂ))).cexp).mul ?_)
      unfold inertialWightman
      exact (differentiableAt_const _).div ((differentiableAt_id.pow 2).const_mul _)
        (mul_ne_zero (mul_ne_zero (by norm_num)
          (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))) (pow_ne_zero 2 hz0))
    rw [boundary_eq_two_pi_I_mul_of_laurent (neg_lt_zero.mpr hR) hR (neg_lt_zero.mpr hε) hR
      hdiff hlim]
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    dsimp [c₁]
    push_cast
    have hcalc : (2 : ℂ) * I * (Real.pi : ℂ) * (-I * (Ω : ℂ) / (4 * (Real.pi : ℂ) ^ 2)) =
        -(I * I) * ((Ω : ℂ) / (2 * (Real.pi : ℂ))) := by
      field_simp [hpiC]; ring
    rw [hcalc, I_mul_I]
    ring
  have hnorm_le : ∀ z : ℂ, -ε ≤ z.im → ∀ R : ℝ, 0 < R → R ^ 2 ≤ z.re ^ 2 + z.im ^ 2 →
      ‖g z‖ ≤ Real.exp (Ω * ε) / (4 * Real.pi ^ 2 * R ^ 2) := by
    intro z hzim R hR hzR
    dsimp [g, inertialWightman]
    rw [norm_mul, Complex.norm_exp, norm_div, norm_neg, norm_one, norm_mul, norm_mul,
      norm_pow, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : (-I * ((-Ω : ℝ) : ℂ) * z).re = -(Ω * z.im) := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre]
    have hexp_le : Real.exp (-(Ω * z.im)) ≤ Real.exp (Ω * ε) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hpos_sq : 0 < z.re * z.re + z.im * z.im := by nlinarith
    have hden : 4 * Real.pi ^ 2 * R ^ 2 ≤ 4 * Real.pi ^ 2 * (z.re * z.re + z.im * z.im) := by
      have hsq : R ^ 2 ≤ z.re * z.re + z.im * z.im := by nlinarith
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    calc Real.exp (-(Ω * z.im)) * (1 / (4 * Real.pi ^ 2 * (z.re * z.re + z.im * z.im)))
        ≤ Real.exp (Ω * ε) * (1 / (4 * Real.pi ^ 2 * R ^ 2)) :=
          mul_le_mul hexp_le
            (div_le_div_of_nonneg_left zero_le_one (by positivity) hden)
            (by positivity) (Real.exp_pos _).le
      _ = Real.exp (Ω * ε) / (4 * Real.pi ^ 2 * R ^ 2) := by ring
  have htop_lim : Tendsto (fun R : ℝ => ∫ x in (-R)..R, g ((x : ℂ) + (R : ℂ) * I))
      atTop (𝓝 0) := by
    have hbd : ∀ᶠ R : ℝ in atTop,
        ‖∫ x in (-R)..R, g ((x : ℂ) + (R : ℂ) * I)‖ ≤
          Real.exp (Ω * ε) / (2 * Real.pi ^ 2 * R) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun x : ℝ =>
        g ((x : ℂ) + (R : ℂ) * I)) (a := -R) (b := R)
        (C := Real.exp (Ω * ε) / (4 * Real.pi ^ 2 * R ^ 2)) fun x _ => by
          refine hnorm_le _ (by simp [Complex.mul_im]; linarith) R hR ?_
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_zero, add_zero, add_im, mul_im, zero_add]
          nlinarith [sq_nonneg x]
      refine hle.trans_eq ?_
      have habs : |R - -R| = 2 * R := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
      rw [habs]
      field_simp [Real.pi_pos.ne', hR.ne']
      ring
    exact squeeze_zero_norm' hbd
      (tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by positivity)))
  have hvert_lim : ∀ s : ℝ, s = 1 ∨ s = -1 →
      Tendsto (fun R : ℝ => ∫ y in (-ε)..R, g (((s * R : ℝ) : ℂ) + (y : ℂ) * I))
        atTop (𝓝 0) := by
    intro s hs
    have hbd : ∀ᶠ R : ℝ in atTop,
        ‖∫ y in (-ε)..R, g (((s * R : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
          Real.exp (Ω * ε) * (R + ε) / (4 * Real.pi ^ 2 * R ^ 2) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun y : ℝ =>
        g (((s * R : ℝ) : ℂ) + (y : ℂ) * I)) (a := -ε) (b := R)
        (C := Real.exp (Ω * ε) / (4 * Real.pi ^ 2 * R ^ 2)) fun y hy => by
          rw [Set.uIoc_of_le (by linarith : -ε ≤ R)] at hy
          refine hnorm_le _ (by simp; linarith [hy.1]) R hR ?_
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_zero, add_zero, add_im, zero_add]
          have hs2 : (s * R) ^ 2 = R ^ 2 := by rcases hs with rfl | rfl <;> ring
          rw [hs2]
          nlinarith [sq_nonneg y]
      refine hle.trans_eq ?_
      have habs : |R - -ε| = R + ε := by rw [sub_neg_eq_add, abs_of_pos (by positivity)]
      rw [habs]
      ring
    have htail : Tendsto (fun R : ℝ =>
        Real.exp (Ω * ε) * (R + ε) / (4 * Real.pi ^ 2 * R ^ 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ => Real.exp (Ω * ε) / (4 * Real.pi ^ 2 * R)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by positivity))
      have h2 : Tendsto (fun R : ℝ => Real.exp (Ω * ε) * ε / (4 * Real.pi ^ 2 * R ^ 2))
          atTop (𝓝 0) := by
        have hsq : Tendsto (fun R : ℝ => R ^ 2) atTop atTop := by
          simpa only [sq, id_eq] using tendsto_id.atTop_mul_atTop₀ tendsto_id
        exact tendsto_const_nhds.div_atTop (hsq.const_mul_atTop (by positivity))
      have hsum : Tendsto (fun R : ℝ =>
          Real.exp (Ω * ε) / (4 * Real.pi ^ 2 * R) +
            Real.exp (Ω * ε) * ε / (4 * Real.pi ^ 2 * R ^ 2)) atTop (𝓝 0) := by
        simpa using h1.add h2
      refine hsum.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      field_simp [Real.pi_pos.ne', hR.ne']
    exact squeeze_zero_norm' hbd htail
  have hbot_eq : ∀ R : ℝ, 0 < R →
      (∫ x in (-R)..R, g ((x : ℂ) + ((-ε : ℝ) : ℂ) * I)) =
        ((Ω / (2 * Real.pi) : ℝ) : ℂ) +
          (∫ x in (-R)..R, g ((x : ℂ) + (R : ℂ) * I)) -
          I * (∫ y in (-ε)..R, g ((R : ℂ) + (y : ℂ) * I)) +
          I * (∫ y in (-ε)..R, g (((-R : ℝ) : ℂ) + (y : ℂ) * I)) := by
    intro R hR
    have hb := hg_bdy R hR
    unfold PhysProof.RealAxisGluing.boundary at hb
    linear_combination hb
  have hlim_rhs : Tendsto (fun R : ℝ => ∫ x in (-R)..R, g ((x : ℂ) + ((-ε : ℝ) : ℂ) * I))
      atTop (𝓝 ((Ω / (2 * Real.pi) : ℝ) : ℂ)) := by
    have hr : Tendsto (fun R : ℝ => ∫ y in (-ε)..R, g ((R : ℂ) + (y : ℂ) * I))
        atTop (𝓝 0) := by simpa using hvert_lim 1 (Or.inl rfl)
    have hl : Tendsto (fun R : ℝ => ∫ y in (-ε)..R, g (((-R : ℝ) : ℂ) + (y : ℂ) * I))
        atTop (𝓝 0) := by simpa using hvert_lim (-1) (Or.inr rfl)
    have hcomb : Tendsto (fun R : ℝ =>
        ((Ω / (2 * Real.pi) : ℝ) : ℂ) +
          (∫ x in (-R)..R, g ((x : ℂ) + (R : ℂ) * I)) -
          I * (∫ y in (-ε)..R, g ((R : ℂ) + (y : ℂ) * I)) +
          I * (∫ y in (-ε)..R, g (((-R : ℝ) : ℂ) + (y : ℂ) * I)))
        atTop (𝓝 ((Ω / (2 * Real.pi) : ℝ) : ℂ)) := by
      simpa only [mul_zero, add_zero, sub_zero] using
        ((tendsto_const_nhds.add htop_lim).sub (hr.const_mul I)).add (hl.const_mul I)
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact (hbot_eq R hR).symm
  have hint := inertial_integrable_horiz (neg_ne_zero.mpr hε.ne') (-Ω)
  have hI_lim : Tendsto (fun R : ℝ => ∫ x in (-R)..R, g ((x : ℂ) + ((-ε : ℝ) : ℂ) * I))
      atTop (𝓝 (∫ x : ℝ, g ((x : ℂ) + ((-ε : ℝ) : ℂ) * I))) :=
    intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  have hstrip : stripResponse inertialWightman (-Ω) ε = ((Ω / (2 * Real.pi) : ℝ) : ℂ) := by
    have heq := tendsto_nhds_unique hI_lim hlim_rhs
    unfold stripResponse
    refine (integral_congr_ae (Eventually.of_forall fun τ => ?_)).trans heq
    dsimp [g]
    congr 2 <;> (push_cast; ring)
  refine ⟨hstrip, ?_⟩
  rw [regResponse_eq_exp_mul_stripResponse, hstrip, ← Complex.ofReal_mul]
  congr 1
  ring_nf

end Massless4DPlanckAndInertialContrast

section TwoLevelDetectorEquilibration

def gibbsExcitedProb (β Ω : ℝ) : ℝ :=
  1 / (Real.exp (β * Ω) + 1)

def gibbsGroundProb (β Ω : ℝ) : ℝ :=
  Real.exp (β * Ω) / (Real.exp (β * Ω) + 1)

theorem gibbs_probabilities_properties (β Ω : ℝ) :
    0 < gibbsExcitedProb β Ω ∧
    gibbsExcitedProb β Ω < 1 ∧
    0 < gibbsGroundProb β Ω ∧
    gibbsGroundProb β Ω < 1 ∧
    gibbsExcitedProb β Ω + gibbsGroundProb β Ω = 1 ∧
    gibbsExcitedProb β Ω / gibbsGroundProb β Ω = Real.exp (-(β * Ω)) := by
  have hexp : 0 < Real.exp (β * Ω) := Real.exp_pos (β * Ω)
  have hden : 0 < Real.exp (β * Ω) + 1 := by linarith
  unfold gibbsExcitedProb gibbsGroundProb
  refine ⟨div_pos zero_lt_one hden, (div_lt_one hden).mpr (by linarith),
    div_pos hexp hden, (div_lt_one hden).mpr (by linarith), ?_, ?_⟩
  · field_simp [hden.ne']
    ring
  · rw [Real.exp_neg]
    field_simp [hden.ne', hexp.ne']

theorem unruh_gibbs_boltzmann_ratio {a : ℝ} (ha : 0 < a) (Ω : ℝ) :
    0 < gibbsGroundProb (2 * Real.pi / a) Ω ∧
    0 < PhysProof.ClausiusHorizon.unruhTemperature 1 a ∧
    gibbsExcitedProb (2 * Real.pi / a) Ω / gibbsGroundProb (2 * Real.pi / a) Ω =
      Real.exp (-(Ω / PhysProof.ClausiusHorizon.unruhTemperature 1 a)) := by
  refine ⟨(gibbs_probabilities_properties (2 * Real.pi / a) Ω).2.2.1, ?_, ?_⟩
  · dsimp only [PhysProof.ClausiusHorizon.unruhTemperature]
    positivity
  · rw [(gibbs_probabilities_properties (2 * Real.pi / a) Ω).2.2.2.2.2]
    congr 2
    dsimp only [PhysProof.ClausiusHorizon.unruhTemperature]
    field_simp [ha.ne', Real.pi_pos.ne']

theorem two_level_detector_unique_steady_state {β Ω Γup Γdown : ℝ} (hup : 0 < Γup)
    (hdb : Γup = Real.exp (-(β * Ω)) * Γdown) (p : ℝ) :
    Γup * (1 - p) - Γdown * p = 0 ↔ p = gibbsExcitedProb β Ω := by
  have hdown_eq : Γdown = Real.exp (β * Ω) * Γup := by
    have hmul := congrArg (fun x => Real.exp (β * Ω) * x) hdb
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
    exact hmul.symm
  have hden : 0 < Real.exp (β * Ω) + 1 := by linarith [Real.exp_pos (β * Ω)]
  have hsum : Γup + Γdown = (Real.exp (β * Ω) + 1) * Γup := by rw [hdown_eq]; ring
  unfold gibbsExcitedProb
  constructor
  · intro h0
    have h1 : (Real.exp (β * Ω) + 1) * Γup * p = Γup := by
      linear_combination -h0 - p * hsum
    have h2 : (Real.exp (β * Ω) + 1) * p = 1 := mul_right_cancel₀ hup.ne' (by linarith)
    exact eq_div_of_mul_eq hden.ne' (by linarith)
  · intro hp
    rw [hp, hdown_eq]
    field_simp [hden.ne']
    ring

theorem two_level_detector_equilibration {β Ω Γup Γdown : ℝ} (hup : 0 < Γup)
    (hdb : Γup = Real.exp (-(β * Ω)) * Γdown) {p₁ : ℝ → ℝ}
    (hode : ∀ τ : ℝ, HasDerivAt p₁ (Γup * (1 - p₁ τ) - Γdown * p₁ τ) τ) :
    0 < Γup + Γdown ∧
    (∀ τ : ℝ, p₁ τ - gibbsExcitedProb β Ω =
      (p₁ 0 - gibbsExcitedProb β Ω) * Real.exp (-((Γup + Γdown) * τ))) ∧
    (∀ τ : ℝ, |p₁ τ - gibbsExcitedProb β Ω| =
      |p₁ 0 - gibbsExcitedProb β Ω| * Real.exp (-((Γup + Γdown) * τ))) ∧
    Tendsto p₁ atTop (𝓝 (gibbsExcitedProb β Ω)) ∧
    Tendsto (fun τ => 1 - p₁ τ) atTop (𝓝 (gibbsGroundProb β Ω)) := by
  have hdown_eq : Γdown = Real.exp (β * Ω) * Γup := by
    have hmul := congrArg (fun x => Real.exp (β * Ω) * x) hdb
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
    exact hmul.symm
  have hdown_pos : 0 < Γdown := by rw [hdown_eq]; exact mul_pos (Real.exp_pos _) hup
  have hγ : 0 < Γup + Γdown := add_pos hup hdown_pos
  let pStar : ℝ := gibbsExcitedProb β Ω
  have hsteady : Γup * (1 - pStar) - Γdown * pStar = 0 :=
    (two_level_detector_unique_steady_state hup hdb pStar).mpr rfl
  let q : ℝ → ℝ := fun τ => Real.exp ((Γup + Γdown) * τ) * (p₁ τ - pStar)
  have hq_deriv : ∀ τ : ℝ, HasDerivAt q 0 τ := by
    intro τ
    have hexp : HasDerivAt (fun t => Real.exp ((Γup + Γdown) * t))
        (Real.exp ((Γup + Γdown) * τ) * (Γup + Γdown)) τ := by
      have hlin : HasDerivAt (fun t => (Γup + Γdown) * t) (Γup + Γdown) τ := by
        simpa using (hasDerivAt_id τ).const_mul (Γup + Γdown)
      exact (Real.hasDerivAt_exp _).comp τ hlin
    have hp : HasDerivAt (fun t => p₁ t - pStar) (Γup * (1 - p₁ τ) - Γdown * p₁ τ) τ :=
      (hode τ).sub_const pStar
    refine (hexp.mul hp).congr_deriv ?_
    linear_combination Real.exp ((Γup + Γdown) * τ) * hsteady
  have hq_const : ∀ τ : ℝ, q τ = q 0 := fun τ =>
    is_const_of_deriv_eq_zero (fun t => (hq_deriv t).differentiableAt)
      (fun t => (hq_deriv t).deriv) τ 0
  have hsol : ∀ τ : ℝ, p₁ τ - pStar = (p₁ 0 - pStar) * Real.exp (-((Γup + Γdown) * τ)) := by
    intro τ
    have h := hq_const τ
    dsimp [q] at h
    rw [mul_zero, Real.exp_zero, one_mul] at h
    have hmul := congrArg (fun x => Real.exp (-((Γup + Γdown) * τ)) * x) h
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
    rw [hmul, mul_comm]
  have hdecay : Tendsto (fun τ : ℝ => Real.exp (-((Γup + Γdown) * τ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hγ))
  have hp_lim : Tendsto p₁ atTop (𝓝 pStar) := by
    have h := (tendsto_const_nhds (x := pStar)).add (hdecay.const_mul (p₁ 0 - pStar))
    rw [mul_zero, add_zero] at h
    refine h.congr fun τ => ?_
    linarith [hsol τ]
  have hground : 1 - pStar = gibbsGroundProb β Ω := by
    linarith [(gibbs_probabilities_properties β Ω).2.2.2.2.1]
  refine ⟨hγ, hsol, fun τ => ?_, hp_lim, ?_⟩
  · rw [hsol τ, abs_mul, abs_of_pos (Real.exp_pos _)]
  · rw [← hground]
    exact tendsto_const_nhds.sub hp_lim

theorem unruh_detector_4d_massless_equilibration {a ε Ω gC : ℝ} (ha : 0 < a) (hε0 : 0 < ε)
    (hε1 : ε < 2 * Real.pi / a) (hΩ : 0 < Ω) (hg : 0 < gC) {p₁ : ℝ → ℝ}
    (hode : ∀ τ : ℝ, HasDerivAt p₁
      ((gC ^ 2 * (stripResponse (rindlerWightman a) Ω ε).re) * (1 - p₁ τ) -
        (gC ^ 2 * (stripResponse (rindlerWightman a) (-Ω) ε).re) * p₁ τ) τ) :
    let βU : ℝ := 2 * Real.pi / a
    let γ : ℝ := gC ^ 2 * (planckRate a Ω + planckRate a (-Ω))
    0 < γ ∧
    0 < PhysProof.ClausiusHorizon.unruhTemperature 1 a ∧
    (∀ τ : ℝ, p₁ τ - gibbsExcitedProb βU Ω =
      (p₁ 0 - gibbsExcitedProb βU Ω) * Real.exp (-(γ * τ))) ∧
    Tendsto p₁ atTop (𝓝 (gibbsExcitedProb βU Ω)) ∧
    (∀ δ : ℝ, 0 < δ → ∃ T : ℝ, ∀ τ : ℝ, T ≤ τ →
      0 < 1 - p₁ τ ∧
      |p₁ τ / (1 - p₁ τ) -
        Real.exp (-(Ω / PhysProof.ClausiusHorizon.unruhTemperature 1 a))| < δ) := by
  intro βU γ
  have hup_eq : (stripResponse (rindlerWightman a) Ω ε).re = planckRate a Ω := by
    rw [rindler_planck_spectrum ha hε0 hε1 hΩ.ne', Complex.ofReal_re]
  have hdown_eq : (stripResponse (rindlerWightman a) (-Ω) ε).re = planckRate a (-Ω) := by
    rw [rindler_planck_spectrum ha hε0 hε1 (neg_ne_zero.mpr hΩ.ne'), Complex.ofReal_re]
  have hode' : ∀ τ : ℝ, HasDerivAt p₁
      ((gC ^ 2 * planckRate a Ω) * (1 - p₁ τ) -
        (gC ^ 2 * planckRate a (-Ω)) * p₁ τ) τ := fun τ => by
    simpa only [hup_eq, hdown_eq] using hode τ
  have hup_pos : 0 < gC ^ 2 * planckRate a Ω := mul_pos (sq_pos_of_pos hg) (planckRate_pos ha hΩ)
  have hdb : gC ^ 2 * planckRate a Ω =
      Real.exp (-(βU * Ω)) * (gC ^ 2 * planckRate a (-Ω)) := by
    have h1 := planckRate_detailed_balance ha hΩ.ne'
    have hβΩ : βU * Ω = 2 * Real.pi * Ω / a := by dsimp [βU]; ring
    rw [hβΩ, h1]
    ring
  obtain ⟨hγ_pos, hsol, -, hp_lim, hg_lim⟩ := two_level_detector_equilibration hup_pos hdb hode'
  have hγ_eq : gC ^ 2 * planckRate a Ω + gC ^ 2 * planckRate a (-Ω) = γ := by dsimp [γ]; ring
  rw [hγ_eq] at hγ_pos hsol
  obtain ⟨hground_pos, hTU_pos, hboltz⟩ := unruh_gibbs_boltzmann_ratio ha Ω
  have hratio : Tendsto (fun τ => p₁ τ / (1 - p₁ τ)) atTop
      (𝓝 (Real.exp (-(Ω / PhysProof.ClausiusHorizon.unruhTemperature 1 a)))) := by
    have h := hp_lim.div hg_lim hground_pos.ne'
    rwa [hboltz] at h
  refine ⟨hγ_pos, hTU_pos, hsol, hp_lim, fun δ hδ => ?_⟩
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp (hg_lim.eventually (Ioi_mem_nhds hground_pos))
  obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hratio δ hδ
  refine ⟨max T₁ T₂, fun τ hτ => ⟨hT₁ τ (le_trans (le_max_left _ _) hτ), ?_⟩⟩
  simpa [Real.dist_eq] using hT₂ τ (le_trans (le_max_right _ _) hτ)

theorem inertial_detector_4d_massless_ground_state {ε Ω gC : ℝ} (hε : 0 < ε) (hΩ : 0 < Ω)
    (hg : 0 < gC) {p₁ : ℝ → ℝ}
    (hode : ∀ τ : ℝ, HasDerivAt p₁
      ((gC ^ 2 * (stripResponse inertialWightman Ω ε).re) * (1 - p₁ τ) -
        (gC ^ 2 * (stripResponse inertialWightman (-Ω) ε).re) * p₁ τ) τ) :
    let γ₀ : ℝ := gC ^ 2 * (Ω / (2 * Real.pi))
    0 < γ₀ ∧
    (∀ τ : ℝ, p₁ τ = p₁ 0 * Real.exp (-(γ₀ * τ))) ∧
    Tendsto p₁ atTop (𝓝 0) := by
  intro γ₀
  have hup0 : (stripResponse inertialWightman Ω ε).re = 0 := by
    rw [(inertial_excitation_zero hε hΩ).1, Complex.zero_re]
  have hdown0 : (stripResponse inertialWightman (-Ω) ε).re = Ω / (2 * Real.pi) := by
    rw [(inertial_spontaneous_emission hε hΩ).1, Complex.ofReal_re]
  have hγ0 : 0 < γ₀ := mul_pos (sq_pos_of_pos hg) (div_pos hΩ (by positivity))
  let q : ℝ → ℝ := fun τ => Real.exp (γ₀ * τ) * p₁ τ
  have hq_deriv : ∀ τ : ℝ, HasDerivAt q 0 τ := by
    intro τ
    have hexp : HasDerivAt (fun t => Real.exp (γ₀ * t)) (Real.exp (γ₀ * τ) * γ₀) τ := by
      have hlin : HasDerivAt (fun t => γ₀ * t) γ₀ τ := by
        simpa using (hasDerivAt_id τ).const_mul γ₀
      exact (Real.hasDerivAt_exp _).comp τ hlin
    have hp : HasDerivAt p₁ (-(γ₀ * p₁ τ)) τ := by
      have h := hode τ
      rw [hup0, hdown0, mul_zero, zero_mul, zero_sub] at h
      exact h
    refine (hexp.mul hp).congr_deriv ?_
    ring
  have hq_const : ∀ τ : ℝ, q τ = q 0 := fun τ =>
    is_const_of_deriv_eq_zero (fun t => (hq_deriv t).differentiableAt)
      (fun t => (hq_deriv t).deriv) τ 0
  have hsol : ∀ τ : ℝ, p₁ τ = p₁ 0 * Real.exp (-(γ₀ * τ)) := by
    intro τ
    have h := hq_const τ
    dsimp [q] at h
    rw [mul_zero, Real.exp_zero, one_mul] at h
    have hmul := congrArg (fun x => Real.exp (-(γ₀ * τ)) * x) h
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
    rw [hmul, mul_comm]
  have hdecay : Tendsto (fun τ : ℝ => Real.exp (-(γ₀ * τ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hγ0))
  refine ⟨hγ0, hsol, ?_⟩
  have h := hdecay.const_mul (p₁ 0)
  rw [mul_zero] at h
  exact h.congr fun τ => (hsol τ).symm

end TwoLevelDetectorEquilibration

section NonVacuityWitnesses

theorem rindler_detailed_balance_from_kms {a ε : ℝ} (ha : 0 < a) (hε0 : 0 < ε)
    (hε2 : 2 * ε < 2 * Real.pi / a) (Ω : ℝ) :
    stripResponse (rindlerWightman a) Ω ε =
      ((Real.exp (-(2 * Real.pi / a * Ω)) : ℝ) : ℂ) *
        stripResponse (rindlerWightman a) (-Ω) ε := by
  have hε1 : ε < 2 * Real.pi / a := by linarith
  have hβ_sub : 0 < 2 * Real.pi / a - ε := by linarith
  have hβ_lt : 2 * Real.pi / a - ε < 2 * Real.pi / a := by linarith
  refine kms_detailed_balance_open_strip hε0 hε2 Ω ?_ ?_ ?_ ?_ ?_ ?_
  · intro z hlo hhi
    have hne : z ≠ 0 := fun h0 => by rw [h0, Complex.zero_im] at hhi; linarith
    exact rindlerWightman_differentiableAt ha hlo
      (lt_trans hhi (div_pos (by positivity) ha)) hne
  · exact rindler_integrable_horiz ha hε0 hε1 Ω
  · exact rindler_integrable_horiz ha hβ_sub hβ_lt Ω
  · simpa using rindler_vertical_tendsto_zero ha Ω (-(2 * Real.pi / a - ε)) (-ε) 1 (Or.inl rfl)
  · simpa using
      rindler_vertical_tendsto_zero ha Ω (-(2 * Real.pi / a - ε)) (-ε) (-1) (Or.inr rfl)
  · intro z _ _
    exact rindlerWightman_kms_reflection ha z

theorem gaussian_boost_kms_witness {a : ℝ} (ha : 0 < a) (Ω : ℝ) :
    let F : ℂ → ℂ := fun s => Complex.exp (-((s - (Real.pi : ℂ) * I) ^ 2))
    F ((Real.pi : ℂ) * I) = 1 ∧
    0 < PhysProof.ClausiusHorizon.unruhTemperature 1 a ∧
    detectorResponse (fun z => F ((-(a : ℂ)) * z)) Ω =
      ((Real.exp (-(Ω / PhysProof.ClausiusHorizon.unruhTemperature 1 a)) : ℝ) : ℂ) *
        detectorResponse (fun z => F ((-(a : ℂ)) * z)) (-Ω) := by
  intro F
  let βU : ℝ := 2 * Real.pi / a
  have hF_diff : ∀ s : ℂ, DifferentiableAt ℂ F s := fun s =>
    (((differentiableAt_id.sub (differentiableAt_const _)).pow 2).neg).cexp
  have hF_norm : ∀ s : ℂ, ‖F s‖ = Real.exp (-(s.re ^ 2) + (s.im - Real.pi) ^ 2) := by
    intro s
    dsimp [F]
    rw [Complex.norm_exp]
    congr 1
    simp [sq, Complex.mul_re, Complex.mul_im]
    ring
  have hF_kms : ∀ s : ℝ, F ((s : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * I) = F ((-s : ℝ) : ℂ) := by
    intro s
    dsimp [F]
    congr 1
    push_cast
    ring
  have hstrip_bound : ∀ x y : ℝ, -βU ≤ y → y ≤ 0 →
      ‖F ((-(a : ℂ)) * ((x : ℂ) + (y : ℂ) * I))‖ ≤
        Real.exp (Real.pi ^ 2) * Real.exp (-(a ^ 2 * x ^ 2)) := by
    intro x y hylo hyhi
    rw [hF_norm]
    have hre : ((-(a : ℂ)) * ((x : ℂ) + (y : ℂ) * I)).re = -(a * x) := by
      simp [Complex.mul_re]
    have him : ((-(a : ℂ)) * ((x : ℂ) + (y : ℂ) * I)).im = -(a * y) := by
      simp [Complex.mul_im]
    rw [hre, him, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hβa : a * βU = 2 * Real.pi := mul_div_cancel₀ _ ha.ne'
    have h1 : 0 ≤ -(a * y) := by nlinarith
    have h2 : -(a * y) ≤ 2 * Real.pi := by nlinarith
    have hsq : (-(a * y) - Real.pi) ^ 2 ≤ Real.pi ^ 2 := by nlinarith
    nlinarith
  have hgauss_int : Integrable (fun τ : ℝ => Real.exp (-(a ^ 2 * τ ^ 2))) := by
    have hdom : Integrable (fun τ : ℝ => (a ^ 2)⁻¹ * (τ ^ 2 + (a⁻¹) ^ 2)⁻¹) :=
      (integrable_inv_sq_add a⁻¹ (inv_pos.mpr ha)).const_mul (a ^ 2)⁻¹
    refine hdom.mono' (by fun_prop : Continuous fun τ : ℝ =>
      Real.exp (-(a ^ 2 * τ ^ 2))).aestronglyMeasurable (Eventually.of_forall fun τ => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg, inv_eq_one_div]
    have hle : 1 + a ^ 2 * τ ^ 2 ≤ Real.exp (a ^ 2 * τ ^ 2) := by
      linarith [Real.add_one_le_exp (a ^ 2 * τ ^ 2)]
    have hpos1 : 0 < 1 + a ^ 2 * τ ^ 2 := by positivity
    have h1 : 1 / Real.exp (a ^ 2 * τ ^ 2) ≤ 1 / (1 + a ^ 2 * τ ^ 2) :=
      div_le_div_of_nonneg_left zero_le_one hpos1 hle
    refine h1.trans_eq ?_
    field_simp [ha.ne']
    ring
  have hint_line : ∀ y : ℝ, -βU ≤ y → y ≤ 0 →
      Integrable (fun τ : ℝ =>
        Complex.exp (-I * (Ω : ℂ) * ((τ : ℂ) + (y : ℂ) * I)) *
          F ((-(a : ℂ)) * ((τ : ℂ) + (y : ℂ) * I))) := by
    intro y hylo hyhi
    have hcont : Continuous (fun τ : ℝ =>
        Complex.exp (-I * (Ω : ℂ) * ((τ : ℂ) + (y : ℂ) * I)) *
          F ((-(a : ℂ)) * ((τ : ℂ) + (y : ℂ) * I))) := by
      refine Continuous.mul (by fun_prop) ?_
      fun_prop
    refine (hgauss_int.const_mul (Real.exp (Ω * y) * Real.exp (Real.pi ^ 2))).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun τ => ?_)
    rw [norm_mul, Complex.norm_exp]
    have hre : (-I * (Ω : ℂ) * ((τ : ℂ) + (y : ℂ) * I)).re = Ω * y := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hstrip_bound τ y hylo hyhi) (Real.exp_pos _).le
  have hvert : ∀ s : ℝ, s = 1 ∨ s = -1 →
      Tendsto (fun R : ℝ => ∫ y in (-βU)..0,
        Complex.exp (-I * (Ω : ℂ) * (((s * R : ℝ) : ℂ) + (y : ℂ) * I)) *
          F ((-(a : ℂ)) * (((s * R : ℝ) : ℂ) + (y : ℂ) * I))) atTop (𝓝 0) := by
    intro s hs
    let M : ℝ := max (Real.exp (Ω * (-βU))) 1 * Real.exp (Real.pi ^ 2)
    have hbd : ∀ᶠ R : ℝ in atTop,
        ‖∫ y in (-βU)..0,
          Complex.exp (-I * (Ω : ℂ) * (((s * R : ℝ) : ℂ) + (y : ℂ) * I)) *
            F ((-(a : ℂ)) * (((s * R : ℝ) : ℂ) + (y : ℂ) * I))‖ ≤
          M * Real.exp (-(a ^ 2 * R ^ 2)) * βU := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R _
      have hβpos : 0 < βU := div_pos (by positivity) ha
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun y : ℝ =>
        Complex.exp (-I * (Ω : ℂ) * (((s * R : ℝ) : ℂ) + (y : ℂ) * I)) *
          F ((-(a : ℂ)) * (((s * R : ℝ) : ℂ) + (y : ℂ) * I))) (a := -βU) (b := 0)
        (C := M * Real.exp (-(a ^ 2 * R ^ 2))) fun y hy => by
          rw [Set.uIoc_of_le (by linarith : -βU ≤ 0)] at hy
          rw [norm_mul, Complex.norm_exp]
          have hre : (-I * (Ω : ℂ) * (((s * R : ℝ) : ℂ) + (y : ℂ) * I)).re = Ω * y := by
            simp [Complex.mul_re, Complex.mul_im]
          rw [hre]
          have hexp_le : Real.exp (Ω * y) ≤ max (Real.exp (Ω * (-βU))) 1 := by
            by_cases hΩ : 0 ≤ Ω
            · have : Ω * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hΩ hy.2
              exact (Real.exp_le_one_iff.mpr this).trans (le_max_right _ _)
            · push Not at hΩ
              have : Ω * y ≤ Ω * (-βU) := mul_le_mul_of_nonpos_left hy.1.le hΩ.le
              exact (Real.exp_le_exp.mpr this).trans (le_max_left _ _)
          have hF_le := hstrip_bound (s * R) y hy.1.le hy.2
          have hs2 : (s * R) ^ 2 = R ^ 2 := by rcases hs with rfl | rfl <;> ring
          rw [hs2] at hF_le
          calc Real.exp (Ω * y) * ‖F ((-(a : ℂ)) * (((s * R : ℝ) : ℂ) + (y : ℂ) * I))‖
              ≤ max (Real.exp (Ω * (-βU))) 1 *
                  (Real.exp (Real.pi ^ 2) * Real.exp (-(a ^ 2 * R ^ 2))) :=
                mul_le_mul hexp_le hF_le (norm_nonneg _)
                  (le_trans zero_le_one (le_max_right _ _))
            _ = M * Real.exp (-(a ^ 2 * R ^ 2)) := by dsimp [M]; ring
      refine hle.trans_eq ?_
      have habs : |(0 : ℝ) - -βU| = βU := by rw [zero_sub, neg_neg, abs_of_pos hβpos]
      rw [habs]
    have hsq : Tendsto (fun R : ℝ => R ^ 2) atTop atTop := by
      simpa only [sq, id_eq] using tendsto_id.atTop_mul_atTop₀ tendsto_id
    have htail : Tendsto (fun R : ℝ => M * Real.exp (-(a ^ 2 * R ^ 2)) * βU) atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun R : ℝ => Real.exp (-(a ^ 2 * R ^ 2))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp (hsq.const_mul_atTop (sq_pos_of_pos ha)))
      simpa only [mul_zero, zero_mul] using (hexp0.const_mul M).mul_const βU
    exact squeeze_zero_norm' hbd htail
  refine ⟨by simp [F], ?_⟩
  have hβpos : 0 < βU := div_pos (by positivity) ha
  refine boost_kms_detailed_balance ha Ω (fun s _ => (hF_diff s).continuousAt.continuousWithinAt)
    (fun s _ _ => hF_diff s) hF_kms ?_ ?_ ?_ ?_
  · simpa using hint_line 0 (by linarith) le_rfl
  · have h := hint_line (-βU) le_rfl (by linarith)
    refine h.congr (Eventually.of_forall fun τ => ?_)
    dsimp only [βU]
    congr 2 <;> (push_cast; ring)
  · simpa using hvert 1 (Or.inl rfl)
  · simpa using hvert (-1) (Or.inr rfl)

theorem unruh_thermometer_ground_start_witness {a ε Ω gC : ℝ} (ha : 0 < a) (hε0 : 0 < ε)
    (hε1 : ε < 2 * Real.pi / a) (hΩ : 0 < Ω) (hg : 0 < gC) :
    0 < PhysProof.ClausiusHorizon.unruhTemperature 1 a ∧
    ∃ p₁ : ℝ → ℝ,
      p₁ 0 = 0 ∧
      (∀ τ : ℝ, HasDerivAt p₁
        ((gC ^ 2 * (stripResponse (rindlerWightman a) Ω ε).re) * (1 - p₁ τ) -
          (gC ^ 2 * (stripResponse (rindlerWightman a) (-Ω) ε).re) * p₁ τ) τ) ∧
      (∀ τ : ℝ, 0 ≤ τ → 0 ≤ p₁ τ ∧ p₁ τ < gibbsExcitedProb (2 * Real.pi / a) Ω) ∧
      0 < gibbsExcitedProb (2 * Real.pi / a) Ω ∧
      Tendsto p₁ atTop (𝓝 (gibbsExcitedProb (2 * Real.pi / a) Ω)) ∧
      (∀ δ : ℝ, 0 < δ → ∃ T : ℝ, ∀ τ : ℝ, T ≤ τ →
        0 < 1 - p₁ τ ∧
        |p₁ τ / (1 - p₁ τ) -
          Real.exp (-(Ω / PhysProof.ClausiusHorizon.unruhTemperature 1 a))| < δ) := by
  let βU : ℝ := 2 * Real.pi / a
  let pStar : ℝ := gibbsExcitedProb βU Ω
  let γ : ℝ := gC ^ 2 * (planckRate a Ω + planckRate a (-Ω))
  let p₁ : ℝ → ℝ := fun τ => pStar * (1 - Real.exp (-(γ * τ)))
  have hup_eq : (stripResponse (rindlerWightman a) Ω ε).re = planckRate a Ω := by
    rw [rindler_planck_spectrum ha hε0 hε1 hΩ.ne', Complex.ofReal_re]
  have hdown_eq : (stripResponse (rindlerWightman a) (-Ω) ε).re = planckRate a (-Ω) := by
    rw [rindler_planck_spectrum ha hε0 hε1 (neg_ne_zero.mpr hΩ.ne'), Complex.ofReal_re]
  have hup_pos : 0 < gC ^ 2 * planckRate a Ω := mul_pos (sq_pos_of_pos hg) (planckRate_pos ha hΩ)
  have hdb : gC ^ 2 * planckRate a Ω =
      Real.exp (-(βU * Ω)) * (gC ^ 2 * planckRate a (-Ω)) := by
    have h1 := planckRate_detailed_balance ha hΩ.ne'
    have hβΩ : βU * Ω = 2 * Real.pi * Ω / a := by dsimp [βU]; ring
    rw [hβΩ, h1]
    ring
  have hsteady : (gC ^ 2 * planckRate a Ω) * (1 - pStar) -
      (gC ^ 2 * planckRate a (-Ω)) * pStar = 0 :=
    (two_level_detector_unique_steady_state hup_pos hdb pStar).mpr rfl
  have hode : ∀ τ : ℝ, HasDerivAt p₁
      ((gC ^ 2 * (stripResponse (rindlerWightman a) Ω ε).re) * (1 - p₁ τ) -
        (gC ^ 2 * (stripResponse (rindlerWightman a) (-Ω) ε).re) * p₁ τ) τ := by
    intro τ
    have hlin : HasDerivAt (fun t => -(γ * t)) (-γ) τ := by
      have := ((hasDerivAt_id' τ).const_mul γ).neg
      exact this.congr_deriv (by ring)
    have hexp : HasDerivAt (fun t => Real.exp (-(γ * t))) (Real.exp (-(γ * τ)) * (-γ)) τ :=
      (Real.hasDerivAt_exp _).comp τ hlin
    have hp := ((hasDerivAt_const τ (1 : ℝ)).sub hexp).const_mul pStar
    refine hp.congr_deriv ?_
    rw [hup_eq, hdown_eq]
    dsimp [p₁, γ]
    linear_combination -hsteady
  obtain ⟨hγ_pos, hTU_pos, -, hp_lim, hratio_lim⟩ :=
    unruh_detector_4d_massless_equilibration ha hε0 hε1 hΩ hg hode
  have hpStar_pos : 0 < pStar := (gibbs_probabilities_properties βU Ω).1
  refine ⟨hTU_pos, p₁, by simp [p₁], hode, fun τ hτ => ?_, hpStar_pos, hp_lim, hratio_lim⟩
  have hexp_pos : 0 < Real.exp (-(γ * τ)) := Real.exp_pos _
  have hexp_le : Real.exp (-(γ * τ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  exact ⟨mul_nonneg hpStar_pos.le (by linarith), by dsimp [p₁]; nlinarith⟩

theorem inertial_detector_excited_start_witness {ε Ω gC : ℝ} (hε : 0 < ε) (hΩ : 0 < Ω)
    (hg : 0 < gC) :
    ∃ p₁ : ℝ → ℝ,
      p₁ 0 = 1 ∧
      (∀ τ : ℝ, HasDerivAt p₁
        ((gC ^ 2 * (stripResponse inertialWightman Ω ε).re) * (1 - p₁ τ) -
          (gC ^ 2 * (stripResponse inertialWightman (-Ω) ε).re) * p₁ τ) τ) ∧
      (∀ τ : ℝ, 0 ≤ τ → 0 < p₁ τ ∧ p₁ τ ≤ 1) ∧
      Tendsto p₁ atTop (𝓝 0) := by
  let γ₀ : ℝ := gC ^ 2 * (Ω / (2 * Real.pi))
  let p₁ : ℝ → ℝ := fun τ => Real.exp (-(γ₀ * τ))
  have hup0 : (stripResponse inertialWightman Ω ε).re = 0 := by
    rw [(inertial_excitation_zero hε hΩ).1, Complex.zero_re]
  have hdown0 : (stripResponse inertialWightman (-Ω) ε).re = Ω / (2 * Real.pi) := by
    rw [(inertial_spontaneous_emission hε hΩ).1, Complex.ofReal_re]
  have hode : ∀ τ : ℝ, HasDerivAt p₁
      ((gC ^ 2 * (stripResponse inertialWightman Ω ε).re) * (1 - p₁ τ) -
        (gC ^ 2 * (stripResponse inertialWightman (-Ω) ε).re) * p₁ τ) τ := by
    intro τ
    have hlin : HasDerivAt (fun t => -(γ₀ * t)) (-γ₀) τ :=
      (((hasDerivAt_id' τ).const_mul γ₀).neg).congr_deriv (by ring)
    have hexp := (Real.hasDerivAt_exp (-(γ₀ * τ))).comp τ hlin
    refine hexp.congr_deriv ?_
    rw [hup0, hdown0]
    dsimp [p₁, γ₀]
    ring
  obtain ⟨hγ0, -, hp_lim⟩ := inertial_detector_4d_massless_ground_state hε hΩ hg hode
  refine ⟨p₁, by simp [p₁], hode, fun τ hτ => ?_, hp_lim⟩
  exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by nlinarith)⟩

end NonVacuityWitnesses

assert_pure_kernel xBoostMatrix_mulVec_rindler
assert_pure_kernel rindlerWorldline_mem_rightWedge
assert_pure_kernel rindlerWorldline_fourVelocity
assert_pure_kernel rindlerWorldline_fourAcceleration
assert_pure_kernel rindlerWorldline_properAccel_magnitude
assert_pure_kernel rindlerWorldline_invariant_interval
assert_pure_kernel boost_kms_to_properTime_kms
assert_pure_kernel stripResponse_eq_exp_mul_regResponse
assert_pure_kernel regResponse_eq_exp_mul_stripResponse
assert_pure_kernel horizontal_integral_sub_eq_of_boundary_tendsto
assert_pure_kernel horizontal_integral_eq_of_strip_holomorphic
assert_pure_kernel kms_detailed_balance_closed_strip
assert_pure_kernel boost_kms_detailed_balance
assert_pure_kernel kms_detailed_balance_open_strip
assert_pure_kernel planckRate_pos
assert_pure_kernel planckRate_detailed_balance
assert_pure_kernel rindlerWightman_even
assert_pure_kernel rindlerWightman_periodic
assert_pure_kernel rindlerWightman_kms_reflection
assert_pure_kernel rindler_planck_spectrum
assert_pure_kernel rindler_regResponse_formula
assert_pure_kernel rindler_regResponse_tendsto_planckRate
assert_pure_kernel rindler_planck_spectrum_zero
assert_pure_kernel rindler_planck_limit_zero
assert_pure_kernel planckRate_zero_accel_limit
assert_pure_kernel inertial_excitation_zero
assert_pure_kernel inertial_zero_gap
assert_pure_kernel inertial_spontaneous_emission
assert_pure_kernel gibbs_probabilities_properties
assert_pure_kernel unruh_gibbs_boltzmann_ratio
assert_pure_kernel two_level_detector_unique_steady_state
assert_pure_kernel two_level_detector_equilibration
assert_pure_kernel unruh_detector_4d_massless_equilibration
assert_pure_kernel inertial_detector_4d_massless_ground_state
assert_pure_kernel rindler_detailed_balance_from_kms
assert_pure_kernel gaussian_boost_kms_witness
assert_pure_kernel unruh_thermometer_ground_start_witness
assert_pure_kernel inertial_detector_excited_start_witness

end PhysProof.Physics.QFT.Axioms.UnruhDeWittDetector
