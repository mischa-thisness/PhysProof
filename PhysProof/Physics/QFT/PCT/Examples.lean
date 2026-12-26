import PhysProof.Physics.QFT.Axioms.CPTTheorem
import PhysProof.Physics.QFT.Axioms.PCTOperatorCriteria
import PhysProof.Physics.QFT.Axioms.SpinRepComposition
import PhysProof.Physics.QFT.FreeField.ChargedScalarField
import PhysProof.Physics.QFT.FreeField.PCTScalarVectorControl
import PhysProof.Physics.QFT.Reconstruction.PseudoscalarExample
import PhysProof.Physics.QFT.Reconstruction.Theorem

/-! PCT Theorem Examples — The free field, the free field with its gradient, the charged free field and every reconstructed theory satisfy the theorem; continuous spin matrices of independent fields meet its boost condition. -/

noncomputable section

namespace PhysProof.PCTExamples

open PCTStatementControls PCTScalarVectorControl

variable (m : ℝ) (hm : 0 < m)

theorem freeScalar_operator :
    ∃ Θ, IsPCTOperator (freeScalarFields m hm) Θ ∧
      Θ.toFun = (FreeScalarCPT.operator m hm).toFun := by
  obtain ⟨Θ, hΘ⟩ := cpt_theorem_unconditional _ (freeScalarFields m hm)
  exact ⟨Θ, hΘ, hΘ.toFun_eq (freeScalar_isPCTOperator m hm)⟩

theorem scalarVector_operator :
    ∃ Θ, IsPCTOperator (scalarVectorFields m hm) Θ ∧
      Θ.toFun = (FreeScalarCPT.operator m hm).toFun := by
  obtain ⟨Θ, hΘ⟩ := cpt_theorem_unconditional _ (scalarVectorFields m hm)
  exact ⟨Θ, hΘ, hΘ.toFun_eq (scalarVector_isPCTOperator m hm)⟩

theorem chargedScalar_operator :
    ∃ Θ, IsPCTOperator (ChargedScalarField.fields m hm) Θ ∧
      Θ.toFun = (ChargedScalarField.cptOperator m hm).toFun := by
  obtain ⟨Θ, hΘ⟩ := cpt_theorem_unconditional _ (ChargedScalarField.fields m hm)
  exact ⟨Θ, hΘ, hΘ.toFun_eq (ChargedScalarField.isPCTOperator m hm)⟩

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

theorem exists_complexBoost_of_linearIndependent {FI : Type*} [Fintype FI] [DecidableEq FI]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (qft : WightmanTheory FI H) (hind : LinearIndependent ℂ qft.fieldMap)
    (hc : ∀ α β, Continuous fun t : ℝ => qft.spinRep (zBoost t) α β) :
    ∃ B : ℂ → Matrix FI FI ℂ, (∀ α β, Differentiable ℂ fun z => B z α β) ∧
      ∀ t : ℝ, B t = Matrix.of (qft.spinRep (zBoost t)) := by
  refine PCT.exists_complexBoost _ hc ?_ fun s t => ?_
  · ext a b
    rw [PCT.zBoost_zero]
    exact (WightmanTheory.spinRep_one_of_linearIndependent hind a b).trans Matrix.one_apply.symm
  · ext a b
    rw [add_comm, PCT.zBoost_add]
    exact WightmanTheory.spinRep_mul_of_linearIndependent hind _ _ a b

def spinorBoost (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (z / 2), 0; 0, Complex.exp (-(z / 2))]

theorem spinorBoost_transpose (t : ℝ) : spinorBoost t = (zBoost t).val.transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spinorBoost, zBoost]

theorem spinorBoost_conjTranspose (t : ℝ) : spinorBoost t = (zBoost t).val.conjTranspose := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spinorBoost, zBoost, ← Complex.exp_conj, map_ofNat]

theorem spinorBoost_pi :
    spinorBoost (Real.pi * Complex.I) = !![Complex.I, 0; 0, -Complex.I] := by
  have h : Complex.exp (Real.pi * Complex.I / 2) = Complex.I := by
    rw [show (Real.pi : ℂ) * Complex.I / 2 = Real.pi / 2 * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I]
  simp [spinorBoost, Complex.exp_neg, h]

theorem undotted_sign :
    (zRotation Real.pi).val.transpose * spinorBoost (Real.pi * Complex.I) = 1 := by
  rw [spinorBoost_pi, PCT.zRot_pi]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

theorem dotted_sign :
    (zRotation Real.pi).val.conjTranspose * spinorBoost (Real.pi * Complex.I) = -1 := by
  rw [spinorBoost_pi, PCT.zRot_pi]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

end PhysProof.PCTExamples

end
