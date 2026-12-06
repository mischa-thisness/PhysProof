import PhysProof.Physics.QFT.Constructive.WilsonTransferL2Real
import PhysProof.Physics.QFT.Constructive.WilsonTransferL2Compact
import PhysProof.Analysis.JentzschSimplicity
import PhysProof.Util.AssertPureKernel

/-! One positive ground state for the Wilson link-reflection Gram operator — Formalizes `realTransfer_eq_realKernelOperator`, `realTransfer_isCompactOperator`. -/

noncomputable section

namespace PhysProof.WilsonGramPerronFrobenius

open MeasureTheory WilsonLinkHaar PhysProof.Analysis
open scoped InnerProductSpace

variable {N : ℕ} (ν : Fin 4)

theorem realTransfer_eq_realKernelOperator {β : ℝ} (hβ : 0 ≤ β) :
    WilsonTransferL2Real.realTransfer (N := N) ν hβ = WilsonTransferL2.realKernelOperator ν β := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [WilsonTransferL2Real.realTransfer_coeFn ν hβ f,
    WilsonTransferL2.realKernelOperator_coeFn ν β f] with X h1 h2
  rw [h1, h2, WilsonTransferL2Real.realApply_eq_integral]

theorem realTransfer_isCompactOperator {β : ℝ} (hβ : 0 ≤ β) :
    IsCompactOperator (WilsonTransferL2Real.realTransfer (N := N) ν hβ) := by
  rw [realTransfer_eq_realKernelOperator]
  exact WilsonTransferL2.realKernelOperator_isCompactOperator ν β

theorem wilsonGram_groundState {β : ℝ} (hβ : 0 ≤ β) :
    ∃ v₀ : Lp ℝ 2 (halfMeasure N ν), ‖v₀‖ = 1 ∧
      WilsonTransferL2Real.realTransfer ν hβ v₀ =
        ‖WilsonTransferL2Real.realTransfer (N := N) ν hβ‖ • v₀ ∧
      (∀ᵐ X ∂halfMeasure N ν, 0 < v₀ X) ∧
      (∀ w : Lp ℝ 2 (halfMeasure N ν),
        WilsonTransferL2Real.realTransfer ν hβ w =
          ‖WilsonTransferL2Real.realTransfer (N := N) ν hβ‖ • w → ∃ c : ℝ, w = c • v₀) ∧
      ∀ v₁ : Lp ℝ 2 (halfMeasure N ν), ‖v₁‖ = 1 → ⟪v₀, v₁⟫_ℝ = 0 →
        ∀ ev₁ : ℝ, WilsonTransferL2Real.realTransfer ν hβ v₁ = ev₁ • v₁ →
          ev₁ < ‖WilsonTransferL2Real.realTransfer (N := N) ν hβ‖ :=
  perronFrobenius_gap_of_positivityImproving _ (realTransfer_isCompactOperator ν hβ)
    (fun f g => WilsonTransferL2Real.realTransfer_isSymmetric ν hβ f g)
    (WilsonTransferL2Real.realTransfer_ne_zero ν hβ)
    (fun x => by
      rw [real_inner_comm]
      exact WilsonTransferL2Real.inner_realTransfer_self_nonneg ν hβ x)
    (WilsonTransferL2Real.realTransfer_isPositivityImproving ν hβ)

example : ∃ v₀ : Lp ℝ 2 (halfMeasure 2 (0 : Fin 4)), ‖v₀‖ = 1 ∧
    (∀ᵐ X ∂halfMeasure 2 (0 : Fin 4), 0 < v₀ X) := by
  obtain ⟨v₀, h1, -, hpos, -⟩ := wilsonGram_groundState (N := 2) (0 : Fin 4) zero_le_one
  exact ⟨v₀, h1, hpos⟩

end PhysProof.WilsonGramPerronFrobenius

namespace PhysProof.WilsonGramPerronFrobenius
assert_pure_kernel realTransfer_eq_realKernelOperator
assert_pure_kernel realTransfer_isCompactOperator
assert_pure_kernel wilsonGram_groundState
end PhysProof.WilsonGramPerronFrobenius
