import PhysProof.Analysis.UnboundedOperator.SpectralMeasure

/-! Spectral–QuantumInfo Interface Scaffold — Projection-valued measure (`PVMFiniteOutcome`) and `InformationMassGap` exponential correlation-decay bounds. -/

namespace PhysProof.Bridge

structure PVMFiniteOutcome (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (n : ℕ) where
  proj : Fin n → (H →L[ℂ] H)
  isProjection : ∀ i, (proj i).comp (proj i) = proj i
  orthogonal : ∀ i j, i ≠ j → (proj i).comp (proj j) = 0
  complete : ∑ i, proj i = ContinuousLinearMap.id ℂ H

structure InformationMassGap where
  gap : ℝ
  gap_pos : 0 < gap
  decayRate : ℝ := gap
  prefactor : ℝ
  prefactor_nn : 0 ≤ prefactor

noncomputable def InformationMassGap.correlationBound
    (img : InformationMassGap) (r : ℝ) : ℝ :=
  img.prefactor * Real.exp (-img.gap * r)

theorem InformationMassGap.correlationBound_pos
    (img : InformationMassGap) (r : ℝ) :
    0 ≤ img.correlationBound r := by
  unfold correlationBound
  apply mul_nonneg img.prefactor_nn
  exact le_of_lt (Real.exp_pos _)

theorem InformationMassGap.correlationBound_decreasing
    (img : InformationMassGap) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    img.correlationBound r₂ ≤ img.correlationBound r₁ := by
  unfold correlationBound
  apply mul_le_mul_of_nonneg_left _ img.prefactor_nn
  apply Real.exp_le_exp_of_le
  nlinarith [img.gap_pos]

def InformationMassGap.ofGap (Δ : ℝ) (hΔ : 0 < Δ) : InformationMassGap where
  gap := Δ
  gap_pos := hΔ
  prefactor := 1
  prefactor_nn := zero_le_one

theorem informationMassGap_nonempty : Nonempty InformationMassGap :=
  ⟨InformationMassGap.ofGap 1 one_pos⟩

theorem InformationMassGap.ofGap_correlationBound (Δ : ℝ) (hΔ : 0 < Δ) (r : ℝ) :
    (InformationMassGap.ofGap Δ hΔ).correlationBound r = Real.exp (-Δ * r) := by
  simp [InformationMassGap.ofGap, InformationMassGap.correlationBound]

def uniqueExports : List String :=
  [ "ProjectionValuedMeasure — PVM on Hilbert spaces",
    "SpectralMeasure — spectral decomposition of self-adjoint operators",
    "pvmBorelOp — bounded Borel functional calculus against a PVM",
    "HasMassGap — spectral gap condition E((0,Δ))=0",
    "WightmanTheory — axiomatic quantum field theory (7 Wightman axioms)",
    "constructiveProofChain — 10-step Yang-Mills proof DAG" ]

assert_no_sorry informationMassGap_nonempty
assert_no_sorry InformationMassGap.ofGap_correlationBound

end PhysProof.Bridge
