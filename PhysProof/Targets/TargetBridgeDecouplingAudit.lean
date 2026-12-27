import PhysProof.Physics.QFT.Constructive.ContinuumLimit
import PhysProof.Targets.MassGapFromLattice
import PhysProof.Foundations.QuantumDarwinism.Envariance
import PhysProof.Foundations.Metatheory.StatementCoupling
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Target Bridge Decoupling Audit — Non-mutating companion theorems exposing ContinuumMassGap RG-independence, zero operatorLogTransferMatrix, and FineGrainingAxiom Born-rule circularity. -/

set_option linter.style.longLine false

namespace PhysProof.Targets.TargetBridgeDecouplingAudit

def flatZeroBetaRGFlow : PhysProof.Constructive.RGFlow where
  coupling := fun _ => 1
  coupling_pos := fun _ _ => one_pos
  betaFunction := fun _ => 0

theorem flatZeroBetaRGFlow_not_asymptotically_free :
    ¬ PhysProof.Constructive.AsymptoticFreedom flatZeroBetaRGFlow := by
  intro haf
  have h1 : Filter.Tendsto flatZeroBetaRGFlow.coupling (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
    tendsto_const_nhds
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by
      rw [closure_Ioi]
      exact (le_rfl : (0 : ℝ) ≤ 0))
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique h1 haf
  norm_num at h10

theorem continuumMassGap_coexists_with_non_af_rgFlow (Delta : ℝ) (hDelta : 0 < Delta) :
    PhysProof.Constructive.ContinuumMassGap Delta ∧
    ¬ PhysProof.Constructive.AsymptoticFreedom flatZeroBetaRGFlow ∧
    (PhysProof.Constructive.oneLoopRGFlow 1 one_pos).betaFunction 1 ≠
      flatZeroBetaRGFlow.betaFunction 1 := by
  refine ⟨PhysProof.Constructive.continuumMassGap_of_pos hDelta,
    flatZeroBetaRGFlow_not_asymptotically_free, ?_⟩
  simp [PhysProof.Constructive.oneLoopRGFlow, flatZeroBetaRGFlow]

theorem operatorLogTransferMatrix_identically_zero {G : Type*}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [PhysProof.CompactSimpleLieGroup G]
    {N : ℕ} (β a : ℝ) (trace : G → ℝ) (n : ℕ) (ψ : PhysProof.TimesliceHilbert G N) :
    PhysProof.operatorLogTransferMatrix (N := N) β trace n ψ = 0 ∧
    PhysProof.latticeHamiltonian (N := N) β a trace n ψ = 0 := by
  constructor
  · rfl
  · simp [PhysProof.latticeHamiltonian, PhysProof.operatorLogTransferMatrix]

theorem fineGrainingAxiom_projects_squared_amplitude_up_to_scale
    {H_S : Type*} [NormedAddCommGroup H_S] [InnerProductSpace ℂ H_S] [FiniteDimensional ℂ H_S]
    {H_E : Type*} [NormedAddCommGroup H_E] [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E]
    {d : ℕ} (sd : PhysProof.QuantumDarwinism.SchmidtDecomposition d H_S H_E)
    (prob : Fin d → ℝ)
    (hprob_sum : ∑ i, prob i = 1)
    (hfine : PhysProof.QuantumDarwinism.FineGrainingAxiom d prob sd) :
    (∃ c : ℝ, ∀ i, prob i = c * sd.coefficients i ^ 2) ∧
    (∀ i, prob i = sd.coefficients i ^ 2) := by
  obtain ⟨_, ⟨c, hc⟩⟩ := hfine
  have hc1 : c = 1 := by
    have h1 : ∑ i, prob i = ∑ i, c * sd.coefficients i ^ 2 :=
      Finset.sum_congr rfl (fun i _ => hc i)
    rw [hprob_sum, ← Finset.mul_sum, sd.hcoeff_norm, mul_one] at h1
    linarith
  refine ⟨⟨c, hc⟩, fun i => ?_⟩
  rw [hc i, hc1, one_mul]

theorem fineGrainingAxiom_already_implies_envarianceAxiom
    {H_S : Type*} [NormedAddCommGroup H_S] [InnerProductSpace ℂ H_S] [FiniteDimensional ℂ H_S]
    {H_E : Type*} [NormedAddCommGroup H_E] [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E]
    {d : ℕ} (sd : PhysProof.QuantumDarwinism.SchmidtDecomposition d H_S H_E)
    (prob : Fin d → ℝ)
    (hfine : PhysProof.QuantumDarwinism.FineGrainingAxiom d prob sd) :
    PhysProof.QuantumDarwinism.EnvarianceAxiom d prob sd := by
  obtain ⟨_, ⟨c, hc⟩⟩ := hfine
  intro σ hσ i
  rw [hc (σ i), hc i, hσ i]

assert_no_sorry flatZeroBetaRGFlow_not_asymptotically_free
assert_no_sorry continuumMassGap_coexists_with_non_af_rgFlow
assert_no_sorry operatorLogTransferMatrix_identically_zero
assert_no_sorry fineGrainingAxiom_projects_squared_amplitude_up_to_scale
assert_no_sorry fineGrainingAxiom_already_implies_envarianceAxiom

assert_pure_kernel flatZeroBetaRGFlow_not_asymptotically_free
assert_pure_kernel continuumMassGap_coexists_with_non_af_rgFlow
assert_pure_kernel operatorLogTransferMatrix_identically_zero
assert_pure_kernel fineGrainingAxiom_projects_squared_amplitude_up_to_scale
assert_pure_kernel fineGrainingAxiom_already_implies_envarianceAxiom

assert_statement_coupled flatZeroBetaRGFlow_not_asymptotically_free [PhysProof.Constructive.AsymptoticFreedom, flatZeroBetaRGFlow]
assert_statement_coupled continuumMassGap_coexists_with_non_af_rgFlow [PhysProof.Constructive.ContinuumMassGap, PhysProof.Constructive.AsymptoticFreedom, PhysProof.Constructive.oneLoopRGFlow, flatZeroBetaRGFlow]
assert_statement_coupled operatorLogTransferMatrix_identically_zero [PhysProof.operatorLogTransferMatrix, PhysProof.latticeHamiltonian]
assert_statement_coupled fineGrainingAxiom_projects_squared_amplitude_up_to_scale [PhysProof.QuantumDarwinism.FineGrainingAxiom]
assert_statement_coupled fineGrainingAxiom_already_implies_envarianceAxiom [PhysProof.QuantumDarwinism.FineGrainingAxiom, PhysProof.QuantumDarwinism.EnvarianceAxiom]

end PhysProof.Targets.TargetBridgeDecouplingAudit
