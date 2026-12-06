import PhysProof.Analysis.Distribution.SchwartzSpace
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Util.AssertNoSorry

/-! Tempered Distributions — Continuous linear functionals on Schwartz space; includes Dirac delta. -/

namespace PhysProof

abbrev TemperedDistribution (n : ℕ) : Type :=
  SchwartzSpace n →L[ℝ] ℝ

abbrev TemperedDistributionC (n : ℕ) : Type :=
  SchwartzSpace n →L[ℝ] ℂ

namespace TemperedDistribution

variable {n : ℕ}

noncomputable def delta (x₀ : EuclideanSpace ℝ (Fin n)) : TemperedDistribution n :=
  (BoundedContinuousFunction.evalCLM ℝ x₀).comp
    (SchwartzMap.toBoundedContinuousFunctionCLM ℝ _ _)

private lemma ofFunction_integrable
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hcont : Continuous f)
    {C : ℝ} {N : ℕ} (hC : 0 ≤ C) (hf : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ N)
    (φ : SchwartzSpace n) :
    MeasureTheory.Integrable (fun x => f x * φ x) := by
  set μ := (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))
  apply MeasureTheory.Integrable.mono'
    (g := fun x => C * 2 ^ N * ‖φ x‖ + C * 2 ^ N * (‖x‖ ^ N * ‖φ x‖))
  · exact ((φ.integrable.norm.const_mul _).add
      ((φ.integrable_pow_mul μ N).const_mul _))
  · exact (hcont.mul φ.continuous).aestronglyMeasurable
  · filter_upwards with x
    rw [norm_mul]
    calc ‖f x‖ * ‖(φ : SchwartzSpace n) x‖
        ≤ C * (1 + ‖x‖) ^ N * ‖φ x‖ :=
          mul_le_mul_of_nonneg_right (hf x) (norm_nonneg _)
      _ ≤ C * 2 ^ N * ‖φ x‖ + C * 2 ^ N * (‖x‖ ^ N * ‖φ x‖) := by
          have h_add_pow := add_pow_le (zero_le_one : (0:ℝ) ≤ 1) (norm_nonneg x) N
          simp only [one_pow] at h_add_pow
          have h2 : (2 : ℝ) ^ (N - 1) ≤ 2 ^ N :=
            pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.sub_le N 1)
          have hφ := norm_nonneg (φ x)
          have hxN := pow_nonneg (norm_nonneg x) N
          have h3 : (1 + ‖x‖) ^ N ≤ 2 ^ N * (1 + ‖x‖ ^ N) :=
            h_add_pow.trans (mul_le_mul_of_nonneg_right h2 (by linarith))
          nlinarith [mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h3 hC) hφ]

noncomputable def ofFunction (f : EuclideanSpace ℝ (Fin n) → ℝ) (hcont : Continuous f)
    (hgrowth : ∃ (C : ℝ) (N : ℕ), ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ N) :
    TemperedDistribution n :=
  let C := hgrowth.choose
  let N := hgrowth.choose_spec.choose
  let hf := hgrowth.choose_spec.choose_spec
  have hC : 0 ≤ C := by
    have h0 := (norm_nonneg (f 0)).trans (hf 0)
    have hpow : (0 : ℝ) < (1 + ‖(0 : EuclideanSpace ℝ (Fin n))‖) ^ N := by positivity
    exact nonneg_of_mul_nonneg_left h0 hpow
  SchwartzMap.mkCLMtoNormedSpace
    (fun φ => ∫ x, f x * φ x)
    (fun φ ψ => by
      simp only [SchwartzMap.add_apply, mul_add]
      exact MeasureTheory.integral_add
        (ofFunction_integrable hcont hC hf φ) (ofFunction_integrable hcont hC hf ψ))
    (fun a φ => by
      simp only [SchwartzMap.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [show (fun x => f x * (a * φ x)) = (fun x => a * (f x * φ x)) from by
        ext x; ring]
      exact MeasureTheory.integral_const_mul a _)
    (by
      set μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)) := MeasureTheory.volume
      set l := μ.integrablePower
      set m : ℕ × ℕ := (N + l, 0)
      use Finset.Iic m
      use C * 2 ^ (N + l) *
        ∫ x : EuclideanSpace ℝ (Fin n), (1 + ‖x‖) ^ (-(l : ℝ)) ∂μ
      refine ⟨by positivity, fun φ => ?_⟩
      have h' : ∀ x : EuclideanSpace ℝ (Fin n),
          ‖f x * φ x‖ ≤ (1 + ‖x‖) ^ (-(l : ℝ)) *
            (C * 2 ^ (N + l) *
              ((Finset.Iic m).sup (fun p => SchwartzMap.seminorm ℝ p.1 p.2) φ)) := by
        intro x
        have hx_pos : (0 : ℝ) < 1 + ‖x‖ := by positivity
        rw [norm_mul]
        have hfx : ‖f x‖ * ‖φ x‖ ≤ C * (1 + ‖x‖) ^ N * ‖φ x‖ :=
          mul_le_mul_of_nonneg_right (hf x) (norm_nonneg _)
        have h_sem := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
          (m := m) (k := N + l) (n := 0) le_rfl le_rfl φ x
        rw [norm_iteratedFDeriv_zero] at h_sem
        have h_factor : (1 + ‖x‖) ^ N =
            (1 + ‖x‖) ^ (N + l) * (1 + ‖x‖) ^ (-(l : ℝ)) := by
          rw [← Real.rpow_natCast (1 + ‖x‖) (N + l), ← Real.rpow_natCast (1 + ‖x‖) N,
            ← Real.rpow_add hx_pos]
          congr 1; push_cast; ring
        calc ‖f x‖ * ‖φ x‖ ≤ C * (1 + ‖x‖) ^ N * ‖φ x‖ := hfx
          _ = C * ((1 + ‖x‖) ^ (N + l) * (1 + ‖x‖) ^ (-(l : ℝ))) * ‖φ x‖ := by
              rw [h_factor]
          _ = (1 + ‖x‖) ^ (-(l : ℝ)) * (C * ((1 + ‖x‖) ^ (N + l) * ‖φ x‖)) := by
              ring
          _ ≤ (1 + ‖x‖) ^ (-(l : ℝ)) *
                (C * (2 ^ (N + l) *
                  (Finset.Iic m).sup (fun p => SchwartzMap.seminorm ℝ p.1 p.2) φ)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact mul_le_mul_of_nonneg_left h_sem hC
          _ = (1 + ‖x‖) ^ (-(l : ℝ)) *
                (C * 2 ^ (N + l) *
                  (Finset.Iic m).sup (fun p => SchwartzMap.seminorm ℝ p.1 p.2) φ) := by
              ring
      calc ‖∫ x, f x * φ x‖
          ≤ ∫ x, ‖f x * φ x‖ := MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ x, (1 + ‖x‖) ^ (-(l : ℝ)) *
              (C * 2 ^ (N + l) *
                (Finset.Iic m).sup (fun p => SchwartzMap.seminorm ℝ p.1 p.2) φ) := by
            apply MeasureTheory.integral_mono
            · exact (ofFunction_integrable hcont hC hf φ).norm
            · exact (μ.integrable_pow_neg_integrablePower).mul_const _
            · exact h'
        _ = C * 2 ^ (N + l) *
              (∫ x : EuclideanSpace ℝ (Fin n), (1 + ‖x‖) ^ (-(l : ℝ)) ∂μ) *
              (Finset.Iic m).sup (fun p => SchwartzMap.seminorm ℝ p.1 p.2) φ := by
            rw [MeasureTheory.integral_mul_const]
            ring
        _ = _ := by
            change _ = C * 2 ^ (N + l) *
              (∫ x : EuclideanSpace ℝ (Fin n), (1 + ‖x‖) ^ (-(l : ℝ)) ∂μ) *
              (Finset.Iic m).sup (fun p => SchwartzMap.seminorm ℝ p.1 p.2) φ
            ring)

noncomputable def deriv (T : TemperedDistribution n) (i : Fin n) : TemperedDistribution n :=
  T.comp (-(LineDeriv.lineDerivOpCLM ℝ (SchwartzSpace n)
    (EuclideanSpace.single i (1 : ℝ))))

end TemperedDistribution

open scoped SchwartzMap

abbrev MathTemperedDistributionC (n : ℕ) : Type :=
  _root_.TemperedDistribution (EuclideanSpace ℝ (Fin n)) ℂ

noncomputable def MathTemperedDistributionC.fourier {n : ℕ}
    (T : MathTemperedDistributionC n) : MathTemperedDistributionC n :=
  FourierTransform.fourier T

noncomputable def MathTemperedDistributionC.fourierInv {n : ℕ}
    (T : MathTemperedDistributionC n) : MathTemperedDistributionC n :=
  FourierTransform.fourierInv T

theorem MathTemperedDistributionC.fourierInv_fourier {n : ℕ}
    (T : MathTemperedDistributionC n) :
    FourierTransform.fourierInv (FourierTransform.fourier T) = T :=
  FourierTransform.fourierInv_fourier_eq T

theorem MathTemperedDistributionC.fourier_fourierInv {n : ℕ}
    (T : MathTemperedDistributionC n) :
    FourierTransform.fourier (FourierTransform.fourierInv T) = T :=
  FourierTransform.fourier_fourierInv_eq T

end PhysProof

namespace PhysProof
assert_no_sorry TemperedDistribution.delta
assert_no_sorry TemperedDistribution.deriv
assert_no_sorry TemperedDistribution.ofFunction
assert_no_sorry TemperedDistribution.ofFunction_integrable
assert_no_sorry MathTemperedDistributionC.fourier
assert_no_sorry MathTemperedDistributionC.fourierInv
assert_no_sorry MathTemperedDistributionC.fourierInv_fourier
assert_no_sorry MathTemperedDistributionC.fourier_fourierInv
end PhysProof
