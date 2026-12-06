import PhysProof.Analysis.UnboundedOperator.PVMIntegration
import PhysProof.Analysis.UnboundedOperator.OffDiagOperator
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! Identification of two spectral calculi — Two bounded measurable operator constructions for the same all-sets PVM agree through their common inner-product characterisation. -/

namespace PhysProof

namespace ProjectionValuedMeasure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem pvmBorelOp_eq_offDiagOp (E : ProjectionValuedMeasure H) (f : ℝ → ℂ)
    {C : ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ t, ‖f t‖ ≤ C) :
    pvmBorelOp E f hf_meas hf_bdd = offDiagOp E f ⟨C, hf_bdd⟩ hf_meas :=
  eq_offDiagOp_of_inner E f ⟨C, hf_bdd⟩ hf_meas _ (inner_pvmBorelOp E f hf_meas hf_bdd)

theorem offDiagOp_mul (E : ProjectionValuedMeasure H) (f g : ℝ → ℂ)
    (hbf : ∃ C, ∀ t, ‖f t‖ ≤ C) (hmf : Measurable f)
    (hbg : ∃ C, ∀ t, ‖g t‖ ≤ C) (hmg : Measurable g)
    (hbp : ∃ C, ∀ t, ‖g t * f t‖ ≤ C) (hmp : Measurable (fun t => g t * f t)) :
    (offDiagOp E f hbf hmf).comp (offDiagOp E g hbg hmg)
      = offDiagOp E (fun t => g t * f t) hbp hmp := by
  obtain ⟨Cf, hCf⟩ := id hbf
  obtain ⟨Cg, hCg⟩ := id hbg
  obtain ⟨Cp, hCp⟩ := id hbp
  rw [← pvmBorelOp_eq_offDiagOp E f hmf hCf,
      ← pvmBorelOp_eq_offDiagOp E g hmg hCg,
      ← pvmBorelOp_eq_offDiagOp E (fun t => g t * f t) hmp hCp]
  exact pvmBorelOp_mul E f g hmf hCf hmg hCg hmp hCp

theorem offDiagOp_eq_integralBoundedContinuous (E : ProjectionValuedMeasure H)
    (f : ℝ → ℂ) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ t, ‖f t‖ ≤ C)
    (hfc : Continuous f) (hf_bdd : ∃ C : ℝ, ∀ t, ‖f t‖ ≤ C) :
    offDiagOp E f hf_bdd hfc.measurable = integralBoundedContinuous E f hf_bdd hfc :=
  (pvmBorelOp_eq_offDiagOp E f hfc.measurable hb).symm.trans
    (pvmBorelOp_eq_integralBoundedContinuous E f hC hb hfc hf_bdd)

theorem pvmBorelOp_adjoint (E : ProjectionValuedMeasure H) (f : ℝ → ℂ)
    {C : ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ t, ‖f t‖ ≤ C) :
    ContinuousLinearMap.adjoint (pvmBorelOp E f hf_meas hf_bdd) =
      offDiagOp E (fun t => (starRingEnd ℂ) (f t)) (bdd_conj ⟨C, hf_bdd⟩)
        (measurable_conj_comp hf_meas) := by
  rw [pvmBorelOp_eq_offDiagOp E f hf_meas hf_bdd]
  exact offDiagOp_adjoint E f ⟨C, hf_bdd⟩ hf_meas

end ProjectionValuedMeasure

end PhysProof

assert_no_sorry PhysProof.ProjectionValuedMeasure.pvmBorelOp_eq_offDiagOp
assert_no_sorry PhysProof.ProjectionValuedMeasure.offDiagOp_mul
assert_no_sorry PhysProof.ProjectionValuedMeasure.offDiagOp_eq_integralBoundedContinuous
assert_no_sorry PhysProof.ProjectionValuedMeasure.pvmBorelOp_adjoint

assert_pure_kernel PhysProof.ProjectionValuedMeasure.pvmBorelOp_eq_offDiagOp
assert_pure_kernel PhysProof.ProjectionValuedMeasure.offDiagOp_mul
assert_pure_kernel PhysProof.ProjectionValuedMeasure.offDiagOp_eq_integralBoundedContinuous
assert_pure_kernel PhysProof.ProjectionValuedMeasure.pvmBorelOp_adjoint
