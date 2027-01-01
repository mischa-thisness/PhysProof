import PhysProof.Foundations.Complexity.QMAReversible
import PhysProof.Foundations.Complexity.PolyTimeClosure
import PhysProof.Foundations.Complexity.FiniteAlphabet

/-! NP Not Subset of BQP (Open Conjecture) — Uniform Clifford+T BQP over QMA verifiers with zero witness qubits, P ⊆ BQP ⊆ QMA, countability, and the open complexity conjecture NP ⊄ BQP (no physical postulate in the statement). -/

set_option linter.style.longLine false

namespace PhysProof.Complexity

open PhysProof.Complexity.Quantum

noncomputable def bqpAcceptance (c : QMACircuit) (hc : c.WellFormed) : ℝ :=
  qmaAcceptance c hc (qmaBasisWitness c.witness (fun _ => 0))

def InBQP (L : DecisionProblem) : Prop :=
  ∃ V : QuantumVerifier,
    (∀ x, (V.generate x).witness = 0) ∧
    (∀ x, L x = true → (2 / 3 : ℝ) ≤ bqpAcceptance (V.generate x) (V.wellFormed x)) ∧
    (∀ x, L x = false → bqpAcceptance (V.generate x) (V.wellFormed x) ≤ (1 / 3 : ℝ))

def parityDecision : DecisionProblem :=
  fun x => x.foldl xor false

def rejectZeroWitnessCircuit : QMACircuit := ⟨0, 0, []⟩

def acceptZeroWitnessCircuit : QMACircuit := ⟨0, 0, qmaNotGates 0⟩

def hadamardCircuit : QMACircuit := ⟨0, 0, [.hadamard 0]⟩

theorem bqpAcceptance_circuit_witnesses :
    bqpAcceptance rejectZeroWitnessCircuit
      (by simp [rejectZeroWitnessCircuit, QMACircuit.WellFormed]) = 0 ∧
    bqpAcceptance acceptZeroWitnessCircuit
      (not_wellFormed 0 0 (le_refl 0) 0) = 1 ∧
    bqpAcceptance hadamardCircuit
      (by simp [hadamardCircuit, QMACircuit.WellFormed, QMAGate.WellFormed]) = 1 / 2 := by
  sorry

theorem p_subset_bqp : ∀ L : DecisionProblem, InP L → InBQP L := by
  sorry

theorem bqp_subset_qma : ∀ L : DecisionProblem, InBQP L → InQMA L := by
  sorry

theorem parity_in_p_bqp_np :
    InP parityDecision ∧
    InBQP parityDecision ∧
    InNP parityDecision ∧
    InBQP (fun _ : List Bool => false) ∧
    InBQP (fun _ : List Bool => true) := by
  sorry

theorem inBQP_countable_and_proper :
    Set.Countable {L : DecisionProblem | InBQP L} ∧
    ∃ L : DecisionProblem, ¬ InBQP L := by
  sorry

theorem np_not_subset_bqp_implies_p_ne_np
    (h : ∃ L : DecisionProblem, InNP L ∧ ¬ InBQP L) : PNeNP := by
  sorry

theorem np_not_subset_bqp_open :
    ∃ L : DecisionProblem, InNP L ∧ ¬ InBQP L := by
  sorry

end PhysProof.Complexity
