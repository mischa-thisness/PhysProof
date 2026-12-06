import PhysProof.Physics.Quantum.PauliCHSH
import PhysProof.Util.AssertPureKernel

/-! From a CHSH operator bound to state predictions — All matrices use the L2 operator norm. -/

namespace PhysProof.Quantum.CHSH

open scoped Matrix Matrix.Norms.L2Operator ComplexInnerProductSpace

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

structure Observables (n : Type*) [Fintype n] [DecidableEq n] where
  alice : Fin 2 → Matrix n n ℂ
  bob : Fin 2 → Matrix n n ℂ
  alice_selfAdjoint : ∀ i, IsSelfAdjoint (alice i)
  bob_selfAdjoint : ∀ i, IsSelfAdjoint (bob i)
  alice_sq : ∀ i, alice i * alice i = 1
  bob_sq : ∀ i, bob i * bob i = 1
  cross_commute : ∀ i j, Commute (alice i) (bob j)

noncomputable def Observables.operator (q : Observables n) : Matrix n n ℂ :=
  q.alice 0 * q.bob 0 + q.alice 0 * q.bob 1 +
  q.alice 1 * q.bob 0 - q.alice 1 * q.bob 1

noncomputable def Observables.score (q : Observables n)
    (ψ : EuclideanSpace ℂ n) : ℝ :=
  (inner ℂ ψ ((EuclideanSpace.equiv n ℂ).symm (q.operator *ᵥ ψ))).re

theorem Observables.operator_norm_le (q : Observables n) :
    ‖q.operator‖ ≤ 2 * Real.sqrt 2 :=
  Tsirelson.chsh_tsirelson_ceiling _ _ _ _
    (q.alice_selfAdjoint 0) (q.alice_selfAdjoint 1)
    (q.bob_selfAdjoint 0) (q.bob_selfAdjoint 1)
    (q.alice_sq 0) (q.alice_sq 1) (q.bob_sq 0) (q.bob_sq 1)
    (q.cross_commute 0 0) (q.cross_commute 0 1)
    (q.cross_commute 1 0) (q.cross_commute 1 1)

theorem Observables.abs_score_le_norm (q : Observables n)
    (ψ : EuclideanSpace ℂ n) (hψ : ‖ψ‖ = 1) :
    |q.score ψ| ≤ ‖q.operator‖ := by
  unfold Observables.score
  calc
    |(inner ℂ ψ ((EuclideanSpace.equiv n ℂ).symm (q.operator *ᵥ ψ))).re|
        ≤ ‖inner ℂ ψ ((EuclideanSpace.equiv n ℂ).symm (q.operator *ᵥ ψ))‖ :=
      Complex.abs_re_le_norm _
    _ ≤ ‖ψ‖ * ‖(EuclideanSpace.equiv n ℂ).symm (q.operator *ᵥ ψ)‖ :=
      norm_inner_le_norm _ _
    _ ≤ ‖ψ‖ * (‖q.operator‖ * ‖ψ‖) :=
      mul_le_mul_of_nonneg_left (q.operator.l2_opNorm_mulVec ψ) (norm_nonneg ψ)
    _ = ‖q.operator‖ := by rw [hψ]; ring

theorem Observables.score_mem_quantum (q : Observables n)
    (ψ : EuclideanSpace ℂ n) (hψ : ‖ψ‖ = 1) :
    q.score ψ ∈ Set.Icc (-(2 * Real.sqrt 2)) (2 * Real.sqrt 2) :=
  abs_le.mp ((q.abs_score_le_norm ψ hψ).trans q.operator_norm_le)

noncomputable def pauliObservables : Observables (Fin 2 × Fin 2) where
  alice := ![PauliCHSH.A0, PauliCHSH.A1]
  bob := ![PauliCHSH.B0, PauliCHSH.B1]
  alice_selfAdjoint := by intro i; fin_cases i <;>
    simp [PauliCHSH.A0_isSelfAdjoint, PauliCHSH.A1_isSelfAdjoint]
  bob_selfAdjoint := by intro i; fin_cases i <;>
    simp [PauliCHSH.B0_isSelfAdjoint, PauliCHSH.B1_isSelfAdjoint]
  alice_sq := by intro i; fin_cases i <;> simp [PauliCHSH.A0_sq, PauliCHSH.A1_sq]
  bob_sq := by intro i; fin_cases i <;> simp [PauliCHSH.B0_sq, PauliCHSH.B1_sq]
  cross_commute := by intro i j; fin_cases i <;> fin_cases j <;>
    simp [PauliCHSH.A0_B0_commute, PauliCHSH.A0_B1_commute,
      PauliCHSH.A1_B0_commute, PauliCHSH.A1_B1_commute]

theorem pauliObservables_operator : pauliObservables.operator = PauliCHSH.chshOp := rfl

example : pauliObservables.score (EuclideanSpace.single (0, 0) (1 : ℂ)) ∈
    Set.Icc (-(2 * Real.sqrt 2)) (2 * Real.sqrt 2) := by
  apply Observables.score_mem_quantum
  simp

assert_no_sorry Observables.score_mem_quantum
assert_pure_kernel Observables.score_mem_quantum
assert_pure_kernel pauliObservables

end PhysProof.Quantum.CHSH
