import PhysProof.Physics.Quantum.BellTheorem
import PhysProof.Foundations.QuantumDarwinism.Einselection
import PhysProof.Foundations.QuantumDarwinism.Envariance
import PhysProof.Foundations.QuantumDarwinism.Redundancy

/-! Nonlocal Realism: Bell + Quantum Darwinism — This file connects Bell's theorem to the Quantum Darwinism framework. -/

open MeasureTheory Real

namespace PhysProof

structure QuantumBitSource where
  dim : ℕ
  born_rule : EuclideanSpace ℂ (Fin dim) →
    EuclideanSpace ℂ (Fin dim) → ℝ
  born_nonneg : ∀ φ ψ, 0 ≤ born_rule φ ψ

theorem wheeler_bit_not_hidden_variable
    (h : ∃ (model : LocalHiddenVariableModel),
        model.correlation 0 0 = quantumCorrelation_singlet 0 (π / 4) ∧
        model.correlation 0 1 = quantumCorrelation_singlet 0 (-(π / 4)) ∧
        model.correlation 1 0 =
          quantumCorrelation_singlet (π / 2) (π / 4) ∧
        model.correlation 1 1 =
          quantumCorrelation_singlet (π / 2) (-(π / 4))) :
    False :=
  bells_theorem h

structure QuantumToClassicalChain (d : ℕ) (H_S H_E : Type*)
    [NormedAddCommGroup H_S] [InnerProductSpace ℂ H_S] [FiniteDimensional ℂ H_S]
    [NormedAddCommGroup H_E] [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E] where
  decoherence_model : QuantumDarwinism.PureDecoherenceModel d H_S H_E
  has_decoherence : decoherence_model.HasDecoherence
  schmidt : QuantumDarwinism.SchmidtDecomposition d H_S H_E
  probabilities : Fin d → ℝ
  born_rule_axiom : QuantumDarwinism.EnvarianceAxiom d probabilities schmidt
  no_hidden_variables :
    ¬ ∃ (model : LocalHiddenVariableModel),
      model.correlation 0 0 = quantumCorrelation_singlet 0 (π / 4) ∧
      model.correlation 0 1 = quantumCorrelation_singlet 0 (-(π / 4)) ∧
      model.correlation 1 0 = quantumCorrelation_singlet (π / 2) (π / 4) ∧
      model.correlation 1 1 = quantumCorrelation_singlet (π / 2) (-(π / 4))

theorem quantum_classical_without_LHV
    {d : ℕ} {H_S H_E : Type*}
    [NormedAddCommGroup H_S] [InnerProductSpace ℂ H_S] [FiniteDimensional ℂ H_S]
    [NormedAddCommGroup H_E] [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E]
    (chain : QuantumToClassicalChain d H_S H_E) :
    chain.decoherence_model.HasDecoherence ∧
    ¬ ∃ (model : LocalHiddenVariableModel),
      model.correlation 0 0 = quantumCorrelation_singlet 0 (π / 4) ∧
      model.correlation 0 1 = quantumCorrelation_singlet 0 (-(π / 4)) ∧
      model.correlation 1 0 = quantumCorrelation_singlet (π / 2) (π / 4) ∧
      model.correlation 1 1 = quantumCorrelation_singlet (π / 2) (-(π / 4)) :=
  ⟨chain.has_decoherence, chain.no_hidden_variables⟩

structure ObjectiveQuantumToClassicalChain (d : ℕ) (H_S H_E : Type*)
    [NormedAddCommGroup H_S] [InnerProductSpace ℂ H_S] [FiniteDimensional ℂ H_S]
    [NormedAddCommGroup H_E] [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E]
    (N : ℕ) extends QuantumToClassicalChain d H_S H_E where
  darwinism : QuantumDarwinism.QDarwinismSetup.{0, 0} N
  δ : ℝ
  δ_nonneg : 0 ≤ δ
  δ_lt_one : δ < 1
  R₀ : ℝ
  two_le_R₀ : 2 ≤ R₀
  objectivity : QuantumDarwinism.HasQuantumDarwinism darwinism δ R₀

theorem ObjectiveQuantumToClassicalChain.redundancy_ge_two
    {d : ℕ} {H_S H_E : Type*}
    [NormedAddCommGroup H_S] [InnerProductSpace ℂ H_S] [FiniteDimensional ℂ H_S]
    [NormedAddCommGroup H_E] [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E]
    {N : ℕ} (c : ObjectiveQuantumToClassicalChain d H_S H_E N) :
    2 ≤ QuantumDarwinism.redundancy c.darwinism c.δ :=
  le_trans c.two_le_R₀ c.objectivity

theorem wheeler_survives_bell :
    ¬ ∃ (model : LocalHiddenVariableModel),
        model.correlation 0 0 = quantumCorrelation_singlet 0 (π / 4) ∧
        model.correlation 0 1 =
          quantumCorrelation_singlet 0 (-(π / 4)) ∧
        model.correlation 1 0 =
          quantumCorrelation_singlet (π / 2) (π / 4) ∧
        model.correlation 1 1 =
          quantumCorrelation_singlet (π / 2) (-(π / 4)) :=
  bells_theorem

assert_no_sorry wheeler_bit_not_hidden_variable
assert_no_sorry quantum_classical_without_LHV
assert_no_sorry wheeler_survives_bell
assert_no_sorry ObjectiveQuantumToClassicalChain.redundancy_ge_two

end PhysProof
