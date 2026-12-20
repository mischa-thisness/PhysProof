module

public meta import Mathlib.Util.AssertNoSorry
public import OAI.Analysis.Quantum.DimensionTen.Channel
public meta import PhysProof.Util.AssertPureKernel
meta import PhysProof.Linter
meta import PhysProof.Axioms.LiveAxiomInventory

/-! Dimension-21 PPT² Counterexample Bridge — Existence of a trace-preserving PPT quantum channel on M_21(C) whose square is not entanglement-breaking. -/

public section


namespace PhysProof.Quantum.DimensionTenChannel

noncomputable section

theorem exists_ppt_channel_non_eb_square :
    ∃ Θ : OAI.ChannelCompletion.Map (Fin 21) (Fin 21),
      OAI.ChannelCompletion.PPT Θ ∧
      OAI.ChannelCompletion.TracePreserving Θ ∧
      ¬ OAI.ChannelCompletion.EntanglementBreaking (Θ.comp Θ) :=
  OAI.DimensionTen.exists_channel_fin21

assert_no_sorry exists_ppt_channel_non_eb_square
assert_pure_kernel exists_ppt_channel_non_eb_square
assert_shard_nolint_and_underscore_hyps_confined
#lint only unusedPhysicsHyp sorryInDef in PhysProof

end

end PhysProof.Quantum.DimensionTenChannel

end
