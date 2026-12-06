import PhysProof.Analysis.ComplexAnalysis.ForwardConeLaplace
import PhysProof.Physics.QFT.Axioms.WightmanAxioms
import PhysProof.Physics.QFT.Axioms.MinkowskiCausal
import PhysProof.Util.AssertPureKernel

/-! The forward-cone Laplace transform under the W3 spectral condition (proposed bridge) — Formalizes `lorentzInner_self_eq_minkowskiSq`, `lorentzInner_eq_minkowskiPair`. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace PhysProof.ForwardConeLaplaceW3

theorem lorentzInner_self_eq_minkowskiSq (y : Fin 4 → ℝ) :
    lorentzInner y y = ForwardConeLaplace.minkowskiSq y := by
  rw [lorentzInner_apply, ForwardConeLaplace.minkowskiSq]
  ring

theorem lorentzInner_eq_minkowskiPair (q x : Fin 4 → ℝ) :
    lorentzInner q x = ForwardConeLaplace.minkowskiPair q x := by
  rw [lorentzInner_apply, ForwardConeLaplace.minkowskiPair]

theorem forwardLightCone_eq_closedForwardCone :
    forwardLightCone = ForwardConeLaplace.closedForwardCone := by
  ext q
  simp only [forwardLightCone, ForwardConeLaplace.closedForwardCone, mem_ofPred_eq,
    lorentzInner_self_eq_minkowskiSq]

theorem forwardTube_eq_lorentz : ForwardConeLaplace.forwardTube =
    {ζ : Fin 4 → ℂ | 0 < (ζ 0).im ∧
      lorentzInner (fun i => (ζ i).im) (fun i => (ζ i).im) < 0} := by
  ext z
  simp only [ForwardConeLaplace.forwardTube, mem_ofPred_eq, lorentzInner_self_eq_minkowskiSq]
  rfl

theorem closedForwardTube_eq_lorentz : ForwardConeLaplace.closedForwardTube =
    {ζ : Fin 4 → ℂ | (fun i => (ζ i).im) ∈ forwardLightCone} := by
  rw [forwardLightCone_eq_closedForwardCone]
  rfl

theorem phase_spatialReflect_realPoint_lorentz (q x : Fin 4 → ℝ) :
    ForwardConeLaplace.phase (ForwardConeLaplace.spatialReflect q)
        (ForwardConeLaplace.realPoint x) =
      Complex.exp (-(Complex.I * (lorentzInner q x : ℂ))) := by
  rw [lorentzInner_eq_minkowskiPair]
  exact ForwardConeLaplace.phase_spatialReflect_realPoint q x

theorem ae_closedForwardCone_of_W3 (μ : Measure (Fin 4 → ℝ))
    (hμ : ∀ᵐ q ∂μ, q ∈ forwardLightCone) :
    ∀ᵐ q ∂μ, q ∈ ForwardConeLaplace.closedForwardCone := by
  rwa [← forwardLightCone_eq_closedForwardCone]

section W3

variable (μ : Measure (Fin 4 → ℝ)) [IsFiniteMeasure μ]

theorem coneLaplace_hasFDerivAt_W3 (hμ : ∀ᵐ q ∂μ, q ∈ forwardLightCone) {z : Fin 4 → ℂ}
    (hz : 0 < (z 0).im ∧ lorentzInner (fun i => (z i).im) (fun i => (z i).im) < 0) :
    HasFDerivAt (ForwardConeLaplace.coneLaplace μ) (ForwardConeLaplace.coneLaplaceDeriv μ z) z :=
  ForwardConeLaplace.coneLaplace_hasFDerivAt μ (ae_closedForwardCone_of_W3 μ hμ)
    (by rw [forwardTube_eq_lorentz]; exact hz)

theorem analyticOn_coneLaplace_W3 (hμ : ∀ᵐ q ∂μ, q ∈ forwardLightCone) :
    AnalyticOn ℂ (ForwardConeLaplace.coneLaplace μ)
      {ζ : Fin 4 → ℂ | 0 < (ζ 0).im ∧
        lorentzInner (fun i => (ζ i).im) (fun i => (ζ i).im) < 0} := by
  rw [← forwardTube_eq_lorentz]
  exact ForwardConeLaplace.analyticOn_coneLaplace μ (ae_closedForwardCone_of_W3 μ hμ)

theorem continuousOn_coneLaplace_W3 (hμ : ∀ᵐ q ∂μ, q ∈ forwardLightCone) :
    ContinuousOn (ForwardConeLaplace.coneLaplace μ)
      {ζ : Fin 4 → ℂ | (fun i => (ζ i).im) ∈ forwardLightCone} := by
  rw [← closedForwardTube_eq_lorentz]
  exact ForwardConeLaplace.continuousOn_coneLaplace_closedTube μ (ae_closedForwardCone_of_W3 μ hμ)

theorem norm_coneLaplace_le_W3 (hμ : ∀ᵐ q ∂μ, q ∈ forwardLightCone) {z : Fin 4 → ℂ}
    (hz : (fun i => (z i).im) ∈ forwardLightCone) :
    ‖ForwardConeLaplace.coneLaplace μ z‖ ≤ μ.real univ :=
  ForwardConeLaplace.norm_coneLaplace_le μ (ae_closedForwardCone_of_W3 μ hμ)
    (by rw [closedForwardTube_eq_lorentz]; exact hz)

theorem tendsto_coneLaplace_smeared_W3 (hμ : ∀ᵐ q ∂μ, q ∈ forwardLightCone)
    {η : Fin 4 → ℝ} (hη : η ∈ forwardLightCone) {ν : Measure (Fin 4 → ℝ)}
    {g : (Fin 4 → ℝ) → ℂ} (hg : Integrable g ν) :
    Tendsto (fun ε => ∫ x, ForwardConeLaplace.coneLaplace μ
        (ForwardConeLaplace.approach η ε x) * g x ∂ν) (𝓝[>] 0)
      (𝓝 (∫ x, ForwardConeLaplace.coneLaplace μ (ForwardConeLaplace.realPoint x) * g x ∂ν)) :=
  ForwardConeLaplace.tendsto_coneLaplace_smeared μ (ae_closedForwardCone_of_W3 μ hμ)
    (by rw [← forwardLightCone_eq_closedForwardCone]; exact hη) hg

end W3

example : AnalyticOn ℂ (ForwardConeLaplace.coneLaplace
      (Measure.dirac ForwardConeLaplace.nullMomentum))
    {ζ : Fin 4 → ℂ | 0 < (ζ 0).im ∧
      lorentzInner (fun μ => (ζ μ).im) (fun μ => (ζ μ).im) < 0} :=
  analyticOn_coneLaplace_W3 _ (by
    rw [ae_dirac_eq, forwardLightCone_eq_closedForwardCone]
    exact Filter.eventually_pure.2 ForwardConeLaplace.nullMomentum_mem.1)

assert_pure_kernel lorentzInner_self_eq_minkowskiSq
assert_pure_kernel lorentzInner_eq_minkowskiPair
assert_pure_kernel forwardLightCone_eq_closedForwardCone
assert_pure_kernel forwardTube_eq_lorentz
assert_pure_kernel closedForwardTube_eq_lorentz
assert_pure_kernel phase_spatialReflect_realPoint_lorentz
assert_pure_kernel ae_closedForwardCone_of_W3
assert_pure_kernel coneLaplace_hasFDerivAt_W3
assert_pure_kernel analyticOn_coneLaplace_W3
assert_pure_kernel continuousOn_coneLaplace_W3
assert_pure_kernel norm_coneLaplace_le_W3
assert_pure_kernel tendsto_coneLaplace_smeared_W3

end PhysProof.ForwardConeLaplaceW3
