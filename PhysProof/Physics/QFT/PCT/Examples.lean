import PhysProof.Physics.QFT.Axioms.CPTTheorem
import PhysProof.Physics.QFT.Axioms.PCTOperatorCriteria
import PhysProof.Physics.QFT.FreeField.PCTScalarVectorControl
import PhysProof.Physics.QFT.Reconstruction.PseudoscalarExample
import PhysProof.Physics.QFT.Reconstruction.Theorem

/-! PCT Theorem Examples — The free scalar field, a scalar–vector multiplet with a nontrivial spin representation, and every theory reconstructed from Euclidean correlations satisfy the theorem. -/

noncomputable section

namespace PhysProof.PCTExamples

open PCTStatementControls PCTScalarVectorControl

variable (m : ℝ) (hm : 0 < m)

theorem freeScalar_exists_unique :
    ∃ Θ, IsPCTOperator (freeScalarFields m hm) Θ ∧
      Θ.toFun = (FreeScalarCPT.operator m hm).toFun := by
  obtain ⟨Θ, hΘ⟩ := cpt_theorem_unconditional _ (freeScalarFields m hm)
  exact ⟨Θ, hΘ, hΘ.toFun_eq (freeScalar_isPCTOperator m hm)⟩

theorem scalarVector_exists_unique :
    ∃ Θ, IsPCTOperator (scalarVectorFields m hm) Θ ∧
      Θ.toFun = (FreeScalarCPT.operator m hm).toFun := by
  obtain ⟨Θ, hΘ⟩ := cpt_theorem_unconditional _ (scalarVectorFields m hm)
  exact ⟨Θ, hΘ, hΘ.toFun_eq (scalarVector_isPCTOperator m hm)⟩

theorem scalarVector_spin_nontrivial :
    Matrix.of ((scalarVectorTheory m hm).spinRep (zRotation Real.pi)) ≠ 1 := by
  intro h
  have h1 := congrFun (congrFun h (some 1)) (some 1)
  have h2 : blockEntry (lorentzC (zRotation Real.pi)) (some 1) (some 1) = 1 :=
    h1.trans (Matrix.one_apply_eq _)
  simp only [blockEntry, lorentzC, rotation_matrix] at h2
  norm_num at h2

theorem scalarVector_continuation :
    WightmanForwardTubeProperty (scalarVectorTheory m hm) :=
  wightman_forward_tube_analyticity (scalarVectorFields m hm)

theorem reconstructed_exists_pct {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : OSSchwartz.TensorType ι} {S : OSSchwartz.Family ι} {Δ : ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {qft : WightmanTheory ι H}
    (h : Bridge.IsReconstruction T S Δ qft) :
    ∃ (hF : HermitianCyclicFields qft) (Θ : CPTOperator H),
      hF.starIndex = id ∧ IsPCTOperator hF Θ := by
  obtain ⟨hF, hs⟩ := h.hermitian
  obtain ⟨Θ, hΘ⟩ := cpt_theorem_unconditional qft hF
  exact ⟨hF, Θ, hs, hΘ⟩

end PhysProof.PCTExamples

end
