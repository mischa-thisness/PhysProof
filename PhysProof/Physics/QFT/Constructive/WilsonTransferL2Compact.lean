import PhysProof.Physics.QFT.Constructive.WilsonTransferL2
import PhysProof.Analysis.ContinuousKernelCompact
import PhysProof.Analysis.PerronFrobenius
import PhysProof.Util.AssertPureKernel

/-! The glued Wilson kernel operator is compact — STAGED FILE. Intended path: `PhysProof/Physics/QFT/Constructive/WilsonTransferL2Compact.lean`. -/

noncomputable section

namespace PhysProof.WilsonTransferL2

open MeasureTheory WilsonLinkHaar

variable {N : ℕ} (ν : Fin 4)

def kernelCM (β : ℝ) : C(HalfConfig N ν × HalfConfig N ν, ℝ) :=
  ⟨fun p => kernel ν β p.1 p.2, continuous_kernel ν β⟩

def kernelCMComplex (β : ℝ) : C(HalfConfig N ν × HalfConfig N ν, ℂ) :=
  ⟨fun p => (kernel ν β p.1 p.2 : ℂ), Complex.continuous_ofReal.comp (continuous_kernel ν β)⟩

theorem norm_kernelCM_le_one {β : ℝ} (hβ : 0 ≤ β) : ‖kernelCM (N := N) ν β‖ ≤ 1 :=
  (ContinuousMap.norm_le _ zero_le_one).2 fun p => by
    change ‖kernel ν β p.1 p.2‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_pos (kernel_pos ν β p.1 p.2)]
    exact kernel_le_one ν hβ p.1 p.2

theorem norm_kernelCMComplex_le_one {β : ℝ} (hβ : 0 ≤ β) :
    ‖kernelCMComplex (N := N) ν β‖ ≤ 1 :=
  (ContinuousMap.norm_le _ zero_le_one).2 fun p => norm_kernel_le_one ν hβ p.1 p.2

theorem transfer_eq_kernelOperator {β : ℝ} (hβ : 0 ≤ β) :
    transfer ν hβ =
      ContinuousKernelCompact.kernelOperator (halfMeasure N ν) (kernelCMComplex ν β) :=
  ContinuousKernelCompact.eq_kernelOperator_of_coeFn _ _ _ fun f =>
    (transfer_coeFn ν hβ f).trans
      (Filter.Eventually.of_forall fun X => applyFn_eq_integral ν hβ f X)

theorem transfer_isCompactOperator {β : ℝ} (hβ : 0 ≤ β) :
    IsCompactOperator (transfer (N := N) ν hβ) := by
  rw [transfer_eq_kernelOperator]
  exact ContinuousKernelCompact.kernelOperator_isCompactOperator _ _

theorem norm_transfer_zero_eq_bound :
    ‖transfer (N := N) ν (le_refl (0 : ℝ))‖ =
      (halfMeasure N ν).real Set.univ * ‖kernelCMComplex (N := N) ν 0‖ := by
  have hK : ‖kernelCMComplex (N := N) ν 0‖ = 1 := by
    refine le_antisymm (norm_kernelCMComplex_le_one ν le_rfl) ?_
    have := (kernelCMComplex (N := N) ν 0).norm_coe_le_norm (1, 1)
    simpa [kernelCMComplex, kernel] using this
  rw [norm_transfer_zero, hK]
  simp

def realKernelOperator (β : ℝ) :
    Lp ℝ 2 (halfMeasure N ν) →L[ℝ] Lp ℝ 2 (halfMeasure N ν) :=
  ContinuousKernelCompact.kernelOperator (halfMeasure N ν) (kernelCM ν β)

theorem realKernelOperator_coeFn (β : ℝ) (f : Lp ℝ 2 (halfMeasure N ν)) :
    realKernelOperator ν β f =ᵐ[halfMeasure N ν]
      fun X => ∫ Y, kernel ν β X Y * f Y ∂halfMeasure N ν :=
  ContinuousKernelCompact.kernelOperator_coeFn _ _ f

theorem realKernelOperator_isCompactOperator (β : ℝ) :
    IsCompactOperator (realKernelOperator (N := N) ν β) :=
  ContinuousKernelCompact.kernelOperator_isCompactOperator _ _

theorem realKernelOperator_isSymmetric (β : ℝ) :
    (realKernelOperator (N := N) ν β).toLinearMap.IsSymmetric :=
  ContinuousKernelCompact.kernelOperator_isSymmetric _ _ fun X Y => by
    change kernel ν β Y X = starRingEnd ℝ (kernel ν β X Y)
    rw [kernel_symm ν β Y X]
    rfl

theorem norm_realKernelOperator_le_one {β : ℝ} (hβ : 0 ≤ β) :
    ‖realKernelOperator (N := N) ν β‖ ≤ 1 := by
  refine (ContinuousKernelCompact.norm_kernelOperator_le _ _).trans ?_
  simpa using norm_kernelCM_le_one (N := N) ν hβ

end PhysProof.WilsonTransferL2

namespace PhysProof.WilsonTransferL2

open MeasureTheory

example : IsCompactOperator (transfer (N := 2) (0 : Fin 4) (show (0 : ℝ) ≤ 1 by norm_num)) :=
  transfer_isCompactOperator (0 : Fin 4) (by norm_num)

example : IsCompactOperator (realKernelOperator (N := 2) (0 : Fin 4) 1) :=
  realKernelOperator_isCompactOperator (0 : Fin 4) 1

example : ¬ ‖transfer (N := 2) (0 : Fin 4) (le_refl (0 : ℝ))‖ ≤
    (1 / 2) * ((WilsonLinkHaar.halfMeasure 2 (0 : Fin 4)).real Set.univ *
      ‖kernelCMComplex (N := 2) (0 : Fin 4) 0‖) := by
  rw [← norm_transfer_zero_eq_bound, norm_transfer_zero]
  norm_num

example (β : ℝ)
    (hpos : ∀ f, 0 ≤ @inner ℝ _ _ (realKernelOperator (N := 2) (0 : Fin 4) β f) f)
    (hne : realKernelOperator (N := 2) (0 : Fin 4) β ≠ 0) :
    ∃ v, ‖v‖ = 1 ∧ realKernelOperator (N := 2) (0 : Fin 4) β v =
      ‖realKernelOperator (N := 2) (0 : Fin 4) β‖ • v :=
  PhysProof.Analysis.perronFrobenius_simpleLargestEigenvalue _
    (realKernelOperator_isCompactOperator (0 : Fin 4) β)
    (realKernelOperator_isSymmetric (0 : Fin 4) β) hne hpos

assert_pure_kernel transfer_eq_kernelOperator
assert_pure_kernel transfer_isCompactOperator
assert_pure_kernel norm_transfer_zero_eq_bound
assert_pure_kernel realKernelOperator_coeFn
assert_pure_kernel realKernelOperator_isCompactOperator
assert_pure_kernel realKernelOperator_isSymmetric
assert_pure_kernel norm_realKernelOperator_le_one

end PhysProof.WilsonTransferL2
