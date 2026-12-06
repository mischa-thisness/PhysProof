import PhysProof.Geometry.FiberBundle.PlanarConnectionC1
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! The derivative extraction from the first-order term — road-002 U4 — firstOrderTerm(S,T) = S·T·(∂₂A₁ − ∂₁A₂)(0,0) + o(S·T), in the honest ε-δ box form. -/

namespace PhysProof
namespace UnitaryBundleLift

open MeasureTheory intervalIntegral Set

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
  [StarRing 𝔸] [StarModule ℝ 𝔸] [ContinuousStar 𝔸]

namespace PlanarConnectionC1

variable (P : PlanarConnectionC1 𝔸)

theorem slice_A₁ (σ T : ℝ) :
    P.toPlanarConnection.A₁ σ T - P.toPlanarConnection.A₁ σ 0
      = ∫ t in (0 : ℝ)..T, P.d₂A₁ σ t := by
  have hcont : Continuous fun t => P.d₂A₁ σ t :=
    P.contd₂A₁.comp (continuous_const.prodMk continuous_id)
  exact (integral_eq_sub_of_hasDerivAt (fun t _ => P.hd₂A₁ σ t)
    (hcont.intervalIntegrable 0 T)).symm

theorem slice_A₂ (τ S : ℝ) :
    P.toPlanarConnection.A₂ S τ - P.toPlanarConnection.A₂ 0 τ
      = ∫ s in (0 : ℝ)..S, P.d₁A₂ s τ := by
  have hcont : Continuous fun s => P.d₁A₂ s τ :=
    P.contd₁A₂.comp (continuous_id.prodMk continuous_const)
  exact (integral_eq_sub_of_hasDerivAt (fun s _ => P.hd₁A₂ s τ)
    (hcont.intervalIntegrable 0 S)).symm

private theorem modulus {g : ℝ → ℝ → 𝔸} (hg : Continuous (Function.uncurry g))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x t : ℝ, |x| ≤ δ → |t| ≤ δ → ‖g x t - g 0 0‖ ≤ ε := by
  obtain ⟨δ₀, hδ₀, h⟩ :=
    Metric.continuousAt_iff.mp (hg.continuousAt (x := ((0 : ℝ), (0 : ℝ)))) ε hε
  refine ⟨δ₀ / 2, by positivity, fun x t hx ht => ?_⟩
  have hdist : dist ((x, t) : ℝ × ℝ) ((0 : ℝ), (0 : ℝ)) < δ₀ := by
    rw [Prod.dist_eq]
    apply max_lt
    · rw [Real.dist_eq, sub_zero]
      exact lt_of_le_of_lt hx (by linarith)
    · rw [Real.dist_eq, sub_zero]
      exact lt_of_le_of_lt ht (by linarith)
  have hlt := h hdist
  rw [dist_eq_norm] at hlt
  exact hlt.le

theorem firstOrderTerm_extraction {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ S T : ℝ, 0 ≤ S → S ≤ δ → 0 ≤ T → T ≤ δ →
      ‖P.toPlanarConnection.firstOrderTerm S T
          - (S * T) • (P.d₂A₁ 0 0 - P.d₁A₂ 0 0)‖ ≤ ε * (S * T) := by
  obtain ⟨δ₁, hδ₁, hmod₁⟩ := modulus P.contd₂A₁ (half_pos hε)
  obtain ⟨δ₂, hδ₂, hmod₂⟩ := modulus P.contd₁A₂ (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun S T hS hSδ hT hTδ => ?_⟩
  have hSδ₁ : S ≤ δ₁ := hSδ.trans (min_le_left _ _)
  have hSδ₂ : S ≤ δ₂ := hSδ.trans (min_le_right _ _)
  have hTδ₁ : T ≤ δ₁ := hTδ.trans (min_le_left _ _)
  have hTδ₂ : T ≤ δ₂ := hTδ.trans (min_le_right _ _)
  have half1 : ‖(∫ σ in (0 : ℝ)..S,
        (P.toPlanarConnection.A₁ σ T - P.toPlanarConnection.A₁ σ 0))
      - (S * T) • P.d₂A₁ 0 0‖ ≤ ε / 2 * (S * T) := by
    have hpt : ∀ σ : ℝ, 0 ≤ σ → σ ≤ δ₁ →
        ‖(P.toPlanarConnection.A₁ σ T - P.toPlanarConnection.A₁ σ 0)
            - T • P.d₂A₁ 0 0‖ ≤ ε / 2 * T := by
      intro σ hσ0 hσδ
      rw [P.slice_A₁ σ T]
      have hconst : T • P.d₂A₁ 0 0 = ∫ _t in (0 : ℝ)..T, P.d₂A₁ 0 0 := by
        rw [intervalIntegral.integral_const, sub_zero]
      have hint : IntervalIntegrable (fun t => P.d₂A₁ σ t) volume 0 T :=
        (P.contd₂A₁.comp (continuous_const.prodMk continuous_id)
          : Continuous fun t => P.d₂A₁ σ t).intervalIntegrable 0 T
      rw [hconst, ← integral_sub hint (intervalIntegrable_const)]
      have hb := norm_integral_le_of_norm_le_const (C := ε / 2)
        (f := fun t => P.d₂A₁ σ t - P.d₂A₁ 0 0) (a := (0 : ℝ)) (b := T)
        (fun t htI => by
          rw [uIoc_of_le hT] at htI
          exact hmod₁ σ t (by rw [abs_of_nonneg hσ0]; exact hσδ)
            (by rw [abs_of_nonneg htI.1.le]; exact htI.2.trans hTδ₁))
      rw [sub_zero, abs_of_nonneg hT] at hb
      exact hb
    have hint_out : IntervalIntegrable
        (fun σ => P.toPlanarConnection.A₁ σ T - P.toPlanarConnection.A₁ σ 0)
        volume 0 S :=
      ((P.toPlanarConnection.cont₁.comp (continuous_id.prodMk continuous_const)
          : Continuous fun σ => P.toPlanarConnection.A₁ σ T).sub
        (P.toPlanarConnection.cont₁.comp (continuous_id.prodMk continuous_const)
          : Continuous fun σ => P.toPlanarConnection.A₁ σ 0)).intervalIntegrable
        0 S
    have hconst2 : (S * T) • P.d₂A₁ 0 0
        = ∫ _σ in (0 : ℝ)..S, T • P.d₂A₁ 0 0 := by
      rw [intervalIntegral.integral_const, sub_zero, smul_smul]
    rw [hconst2, ← integral_sub hint_out (intervalIntegrable_const)]
    have hb := norm_integral_le_of_norm_le_const (C := ε / 2 * T)
      (f := fun σ => (P.toPlanarConnection.A₁ σ T
        - P.toPlanarConnection.A₁ σ 0) - T • P.d₂A₁ 0 0)
      (a := (0 : ℝ)) (b := S)
      (fun σ hσI => by
        rw [uIoc_of_le hS] at hσI
        exact hpt σ hσI.1.le (hσI.2.trans hSδ₁))
    rw [sub_zero, abs_of_nonneg hS] at hb
    calc ‖∫ σ in (0 : ℝ)..S, ((P.toPlanarConnection.A₁ σ T
            - P.toPlanarConnection.A₁ σ 0) - T • P.d₂A₁ 0 0)‖
        ≤ ε / 2 * T * S := hb
      _ = ε / 2 * (S * T) := by ring
  have half2 : ‖(∫ τ in (0 : ℝ)..T,
        (P.toPlanarConnection.A₂ S τ - P.toPlanarConnection.A₂ 0 τ))
      - (S * T) • P.d₁A₂ 0 0‖ ≤ ε / 2 * (S * T) := by
    have hpt : ∀ τ : ℝ, 0 ≤ τ → τ ≤ δ₂ →
        ‖(P.toPlanarConnection.A₂ S τ - P.toPlanarConnection.A₂ 0 τ)
            - S • P.d₁A₂ 0 0‖ ≤ ε / 2 * S := by
      intro τ hτ0 hτδ
      rw [P.slice_A₂ τ S]
      have hconst : S • P.d₁A₂ 0 0 = ∫ _s in (0 : ℝ)..S, P.d₁A₂ 0 0 := by
        rw [intervalIntegral.integral_const, sub_zero]
      have hint : IntervalIntegrable (fun s => P.d₁A₂ s τ) volume 0 S :=
        (P.contd₁A₂.comp (continuous_id.prodMk continuous_const)
          : Continuous fun s => P.d₁A₂ s τ).intervalIntegrable 0 S
      rw [hconst, ← integral_sub hint (intervalIntegrable_const)]
      have hb := norm_integral_le_of_norm_le_const (C := ε / 2)
        (f := fun s => P.d₁A₂ s τ - P.d₁A₂ 0 0) (a := (0 : ℝ)) (b := S)
        (fun s hsI => by
          rw [uIoc_of_le hS] at hsI
          exact hmod₂ s τ (by rw [abs_of_nonneg hsI.1.le]; exact hsI.2.trans hSδ₂)
            (by rw [abs_of_nonneg hτ0]; exact hτδ))
      rw [sub_zero, abs_of_nonneg hS] at hb
      exact hb
    have hint_out : IntervalIntegrable
        (fun τ => P.toPlanarConnection.A₂ S τ - P.toPlanarConnection.A₂ 0 τ)
        volume 0 T :=
      ((P.toPlanarConnection.cont₂.comp (continuous_const.prodMk continuous_id)
          : Continuous fun τ => P.toPlanarConnection.A₂ S τ).sub
        (P.toPlanarConnection.cont₂.comp (continuous_const.prodMk continuous_id)
          : Continuous fun τ => P.toPlanarConnection.A₂ 0 τ)).intervalIntegrable
        0 T
    have hconst2 : (S * T) • P.d₁A₂ 0 0
        = ∫ _τ in (0 : ℝ)..T, S • P.d₁A₂ 0 0 := by
      rw [intervalIntegral.integral_const, sub_zero, smul_smul, mul_comm]
    rw [hconst2, ← integral_sub hint_out (intervalIntegrable_const)]
    have hb := norm_integral_le_of_norm_le_const (C := ε / 2 * S)
      (f := fun τ => (P.toPlanarConnection.A₂ S τ
        - P.toPlanarConnection.A₂ 0 τ) - S • P.d₁A₂ 0 0)
      (a := (0 : ℝ)) (b := T)
      (fun τ hτI => by
        rw [uIoc_of_le hT] at hτI
        exact hpt τ hτI.1.le (hτI.2.trans hTδ₂))
    rw [sub_zero, abs_of_nonneg hT] at hb
    calc ‖∫ τ in (0 : ℝ)..T, ((P.toPlanarConnection.A₂ S τ
            - P.toPlanarConnection.A₂ 0 τ) - S • P.d₁A₂ 0 0)‖
        ≤ ε / 2 * S * T := hb
      _ = ε / 2 * (S * T) := by ring
  have hexpand : P.toPlanarConnection.firstOrderTerm S T
        - (S * T) • (P.d₂A₁ 0 0 - P.d₁A₂ 0 0)
      = ((∫ σ in (0 : ℝ)..S, (P.toPlanarConnection.A₁ σ T
            - P.toPlanarConnection.A₁ σ 0)) - (S * T) • P.d₂A₁ 0 0)
        - ((∫ τ in (0 : ℝ)..T, (P.toPlanarConnection.A₂ S τ
            - P.toPlanarConnection.A₂ 0 τ)) - (S * T) • P.d₁A₂ 0 0) := by
    simp only [PlanarConnection.firstOrderTerm, smul_sub]
    abel
  rw [hexpand]
  calc ‖_ - _‖ ≤ _ + _ := norm_sub_le _ _
    _ ≤ ε / 2 * (S * T) + ε / 2 * (S * T) := add_le_add half1 half2
    _ = ε * (S * T) := by ring

end PlanarConnectionC1

theorem constPlanarC1_extraction_exact (a b : 𝔸) (ha : star a = -a)
    (hb : star b = -b) (S T : ℝ) :
    (constPlanarC1 a b ha hb).toPlanarConnection.firstOrderTerm S T
      - (S * T) • ((constPlanarC1 a b ha hb).d₂A₁ 0 0
          - (constPlanarC1 a b ha hb).d₁A₂ 0 0) = 0 := by
  rw [show (constPlanarC1 a b ha hb).toPlanarConnection
      = PlanarConnection.constPlanar a b ha hb from rfl,
    PlanarConnection.constPlanar_firstOrderTerm]
  simp [constPlanarC1]

theorem sinShear_extraction_coeff (c : 𝔸) (hc : star c = -c) :
    (sinShear c hc).d₂A₁ 0 0 - (sinShear c hc).d₁A₂ 0 0 = c := by
  simp [sinShear]

theorem sinShear_quat_extraction_ne_zero :
    (sinShear quatI star_quatI).d₂A₁ 0 0
      - (sinShear quatI star_quatI).d₁A₂ 0 0 ≠ 0 := by
  rw [sinShear_extraction_coeff]
  intro h
  have hnorm := norm_quatI
  rw [h, norm_zero] at hnorm
  norm_num at hnorm

end UnitaryBundleLift
end PhysProof

namespace PhysProof.UnitaryBundleLift
assert_no_sorry PlanarConnectionC1.slice_A₁
assert_no_sorry PlanarConnectionC1.slice_A₂
assert_no_sorry PlanarConnectionC1.firstOrderTerm_extraction
assert_no_sorry constPlanarC1_extraction_exact
assert_no_sorry sinShear_quat_extraction_ne_zero
end PhysProof.UnitaryBundleLift

namespace PhysProof.UnitaryBundleLift
assert_pure_kernel PlanarConnectionC1.slice_A₁
assert_pure_kernel PlanarConnectionC1.slice_A₂
assert_pure_kernel PlanarConnectionC1.firstOrderTerm_extraction
assert_pure_kernel constPlanarC1_extraction_exact
assert_pure_kernel sinShear_quat_extraction_ne_zero
end PhysProof.UnitaryBundleLift
