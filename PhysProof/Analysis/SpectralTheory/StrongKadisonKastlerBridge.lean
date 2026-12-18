module

public meta import Mathlib.Util.AssertNoSorry
public import OAI.Analysis.KadisonKastler.UnconditionalStability
public meta import PhysProof.Util.AssertPureKernel
meta import PhysProof.Linter
meta import PhysProof.Axioms.LiveAxiomInventory

/-! Strong Kadison-Kastler Bridge — Universal uniform stability with unitary near-conjugacy. -/

public section

namespace PhysProof.Analysis.SpectralTheory.StrongKadisonKastler

noncomputable section

universe u

theorem universal_strong_kadison_kastler_stability :
    OAI.KadisonKastler.UniversalStrongStability.{u} :=
  OAI.KadisonKastler.universal_strong_stability.{u}

assert_no_sorry universal_strong_kadison_kastler_stability
assert_pure_kernel universal_strong_kadison_kastler_stability
assert_shard_nolint_and_underscore_hyps_confined
#lint only unusedPhysicsHyp sorryInDef in PhysProof

end

end PhysProof.Analysis.SpectralTheory.StrongKadisonKastler

end
