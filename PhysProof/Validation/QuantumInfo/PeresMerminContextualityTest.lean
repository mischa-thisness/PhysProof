import PhysProof.Validation.TestablePrediction
import PhysProof.Physics.Quantum.Contextuality.PeresMerminMagicSquare
import PhysProof.Util.AssertPureKernel

/-! Peres-Mermin Validation — Primary trapped-ion Kirchmair 2009 data coupled to 6-vs-4 proof. -/

set_option linter.style.longLine false

open scoped BigOperators Matrix

namespace PhysProof

def kirchmair2009_pm_singlet : Measurement where
  experimentName := "Kirchmair 2009 trapped-ion Peres-Mermin singlet witness"
  source := "Kirchmair et al., Nature 460, 494 (2009), Fig. 2 (6,600 singlet copies)"
  doi := "10.1038/nature08172"
  year := 2009
  value := 546 / 100
  uncertainty := 4 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def kirchmair2009_pm_min10 : Measurement where
  experimentName := "Kirchmair 2009 trapped-ion Peres-Mermin 10-state minimum witness"
  source := "Kirchmair et al., Nature 460, 494 (2009), Fig. 3 (lowest of 10 states, 6,600 copies/state)"
  doi := "10.1038/nature08172"
  year := 2009
  value := 523 / 100
  uncertainty := 5 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

inductive Kirchmair2009PMSingletTest : Type
inductive Kirchmair2009PMMin10Test : Type

noncomputable instance : TestablePrediction Kirchmair2009PMSingletTest where
  theoreticalBound :=
    Set.Ioc 4
      (Matrix.trace
        (Quantum.Contextuality.PeresMermin.maximallyMixed2 *
          Quantum.Contextuality.PeresMermin.pmWitnessOp)).re
  measurement := kirchmair2009_pm_singlet

noncomputable instance : TestablePrediction Kirchmair2009PMMin10Test where
  theoreticalBound :=
    Set.Ioc 4
      (Matrix.trace
        (Quantum.Contextuality.PeresMermin.maximallyMixed2 *
          Quantum.Contextuality.PeresMermin.pmWitnessOp)).re
  measurement := kirchmair2009_pm_min10

theorem kirchmair2009PMSingletTest_consistent :
    TestablePrediction.isConsistent (alpha := Kirchmair2009PMSingletTest) := by
  change kirchmair2009_pm_singlet.interval ⊆
    Set.Ioc 4
      (Matrix.trace
        (Quantum.Contextuality.PeresMermin.maximallyMixed2 *
          Quantum.Contextuality.PeresMermin.pmWitnessOp)).re
  rw [Quantum.Contextuality.PeresMermin.maximallyMixed2_witness_eq_six]
  intro v hv
  norm_num [Measurement.interval, kirchmair2009_pm_singlet] at hv ⊢
  constructor <;> linarith [hv.1, hv.2]

theorem kirchmair2009PMMin10Test_consistent :
    TestablePrediction.isConsistent (alpha := Kirchmair2009PMMin10Test) := by
  change kirchmair2009_pm_min10.interval ⊆
    Set.Ioc 4
      (Matrix.trace
        (Quantum.Contextuality.PeresMermin.maximallyMixed2 *
          Quantum.Contextuality.PeresMermin.pmWitnessOp)).re
  rw [Quantum.Contextuality.PeresMermin.maximallyMixed2_witness_eq_six]
  intro v hv
  norm_num [Measurement.interval, kirchmair2009_pm_min10] at hv ⊢
  constructor <;> linarith [hv.1, hv.2]

theorem kirchmair2009_pm_singlet_refutes_nchv :
    ¬ kirchmair2009_pm_singlet.consistentWith (Set.Iic 4) := by
  intro h
  have hmem : (kirchmair2009_pm_singlet.value : ℝ) ∈ Set.Iic (4 : ℝ) :=
    h kirchmair2009_pm_singlet.value_mem_interval
  norm_num [kirchmair2009_pm_singlet] at hmem

theorem kirchmair2009_pm_min10_refutes_nchv :
    ¬ kirchmair2009_pm_min10.consistentWith (Set.Iic 4) := by
  intro h
  have hmem : (kirchmair2009_pm_min10.value : ℝ) ∈ Set.Iic (4 : ℝ) :=
    h kirchmair2009_pm_min10.value_mem_interval
  norm_num [kirchmair2009_pm_min10] at hmem

theorem kirchmair2009_singlet_exceeds_probabilistic_nchv_and_within_quantum_ceiling
    {Λ : Type*} [Fintype Λ]
    (p : Λ → ℝ) (hp_nonneg : ∀ l, 0 ≤ p l) (hp_sum : ∑ l, p l = 1)
    (v : Λ → Fin 3 → Fin 3 → ℤ) (hv : ∀ l, Quantum.Contextuality.PeresMermin.IsDichotomic (v l))
    (ρ : Quantum.Contextuality.PeresMermin.Op2) (htr : Matrix.trace ρ = 1) :
    (∑ l, p l * (Quantum.Contextuality.PeresMermin.nchvScore (v l) : ℝ)) +
        (35 : ℝ) * kirchmair2009_pm_singlet.uncertainty <
      (kirchmair2009_pm_singlet.value : ℝ) ∧
    (kirchmair2009_pm_singlet.value : ℝ) + kirchmair2009_pm_singlet.uncertainty <
      (Matrix.trace (ρ * Quantum.Contextuality.PeresMermin.pmWitnessOp)).re := by
  have hcl := Quantum.Contextuality.PeresMermin.probabilistic_nchv_score_le_four p hp_nonneg hp_sum v hv
  have hqm := Quantum.Contextuality.PeresMermin.pmWitness_state_independent_trace ρ htr
  rw [hqm]
  constructor
  · have hmeas : (4 : ℝ) + (35 : ℝ) * kirchmair2009_pm_singlet.uncertainty <
        (kirchmair2009_pm_singlet.value : ℝ) := by
      norm_num [kirchmair2009_pm_singlet]
    linarith
  · norm_num [kirchmair2009_pm_singlet]

theorem kirchmair2009_min10_exceeds_probabilistic_nchv_and_within_quantum_ceiling
    {Λ : Type*} [Fintype Λ]
    (p : Λ → ℝ) (hp_nonneg : ∀ l, 0 ≤ p l) (hp_sum : ∑ l, p l = 1)
    (v : Λ → Fin 3 → Fin 3 → ℤ) (hv : ∀ l, Quantum.Contextuality.PeresMermin.IsDichotomic (v l))
    (ψ : Fin 2 × Fin 2 → ℂ) (hnorm : star ψ ⬝ᵥ ψ = 1) :
    (∑ l, p l * (Quantum.Contextuality.PeresMermin.nchvScore (v l) : ℝ)) +
        (24 : ℝ) * kirchmair2009_pm_min10.uncertainty <
      (kirchmair2009_pm_min10.value : ℝ) ∧
    (kirchmair2009_pm_min10.value : ℝ) + kirchmair2009_pm_min10.uncertainty <
      (star ψ ⬝ᵥ (Quantum.Contextuality.PeresMermin.pmWitnessOp *ᵥ ψ)).re := by
  have hcl := Quantum.Contextuality.PeresMermin.probabilistic_nchv_score_le_four p hp_nonneg hp_sum v hv
  have hqm := Quantum.Contextuality.PeresMermin.pmWitness_state_independent_ket ψ hnorm
  rw [hqm]
  constructor
  · have hmeas : (4 : ℝ) + (24 : ℝ) * kirchmair2009_pm_min10.uncertainty <
        (kirchmair2009_pm_min10.value : ℝ) := by
      norm_num [kirchmair2009_pm_min10]
    linarith
  · norm_num [kirchmair2009_pm_min10]

theorem kirchmair2009_contextuality_visibility_corridor_matches_derived :
    (∀ r c₁ c₂ : Fin 3,
      Commute (Quantum.Contextuality.PeresMermin.pmOp r c₁)
        (Quantum.Contextuality.PeresMermin.pmOp r c₂)) ∧
    (∀ c r₁ r₂ : Fin 3,
      Commute (Quantum.Contextuality.PeresMermin.pmOp r₁ c)
        (Quantum.Contextuality.PeresMermin.pmOp r₂ c)) ∧
    (Quantum.Contextuality.PeresMermin.pmWitnessOp = (6 : ℂ) • (1 : Quantum.Contextuality.PeresMermin.Op2)) ∧
    ((2 / 3 : ℝ) * (Matrix.trace
      (Quantum.Contextuality.PeresMermin.maximallyMixed2 *
        Quantum.Contextuality.PeresMermin.pmWitnessOp)).re = 4) ∧
    ((kirchmair2009_pm_singlet.value : ℝ) - 4 = (73 / 2 : ℝ) * kirchmair2009_pm_singlet.uncertainty) ∧
    ((kirchmair2009_pm_min10.value : ℝ) - 4 = (123 / 5 : ℝ) * kirchmair2009_pm_min10.uncertainty) ∧
    TestablePrediction.isConsistent (alpha := Kirchmair2009PMSingletTest) ∧
    TestablePrediction.isConsistent (alpha := Kirchmair2009PMMin10Test) := by
  refine ⟨Quantum.Contextuality.PeresMermin.pmOp_row_commute,
    Quantum.Contextuality.PeresMermin.pmOp_col_commute,
    Quantum.Contextuality.PeresMermin.pmWitnessOp_eq_six,
    ?_,
    by norm_num [kirchmair2009_pm_singlet],
    by norm_num [kirchmair2009_pm_min10],
    kirchmair2009PMSingletTest_consistent,
    kirchmair2009PMMin10Test_consistent⟩
  rw [Quantum.Contextuality.PeresMermin.maximallyMixed2_witness_eq_six]
  norm_num

assert_no_sorry kirchmair2009PMSingletTest_consistent
assert_no_sorry kirchmair2009PMMin10Test_consistent
assert_no_sorry kirchmair2009_pm_singlet_refutes_nchv
assert_no_sorry kirchmair2009_pm_min10_refutes_nchv
assert_no_sorry kirchmair2009_singlet_exceeds_probabilistic_nchv_and_within_quantum_ceiling
assert_no_sorry kirchmair2009_min10_exceeds_probabilistic_nchv_and_within_quantum_ceiling
assert_no_sorry kirchmair2009_contextuality_visibility_corridor_matches_derived
assert_pure_kernel kirchmair2009PMSingletTest_consistent
assert_pure_kernel kirchmair2009PMMin10Test_consistent
assert_pure_kernel kirchmair2009_pm_singlet_refutes_nchv
assert_pure_kernel kirchmair2009_pm_min10_refutes_nchv
assert_pure_kernel kirchmair2009_singlet_exceeds_probabilistic_nchv_and_within_quantum_ceiling
assert_pure_kernel kirchmair2009_min10_exceeds_probabilistic_nchv_and_within_quantum_ceiling
assert_pure_kernel kirchmair2009_contextuality_visibility_corridor_matches_derived

end PhysProof
