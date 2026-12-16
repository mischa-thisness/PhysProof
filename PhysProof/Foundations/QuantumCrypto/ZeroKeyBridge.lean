import Mathlib.Util.AssertNoSorry
import OAI.InformationTheory.SecretKey.Main
import PhysProof.Util.AssertPureKernel

/-! Zero Distillable Secret Key Bound-Entanglement Bridge — Explicit entangled bipartite density state with zero distillable secret key and uniform protocol gap. -/

namespace PhysProof.Foundations.QuantumCrypto.ZeroKey

noncomputable section

universe u

theorem explicit_zero_distillable_secret_key : OAI.ZeroKey.Explicit.MainClaim.{u} :=
  OAI.ZeroKey.Explicit.main.{u}

theorem explicit_zero_key_clauses :
    OAI.ZeroKey.Density OAI.ZeroKey.Explicit.rhoFin ∧
    ¬ OAI.ZeroKey.Separable OAI.ZeroKey.Explicit.rhoFin ∧
    OAI.ZeroKey.distillableSecretKey.{u}
      OAI.ZeroKey.Explicit.rhoFin OAI.ZeroKey.Explicit.rhoFin_density = 0 ∧
    OAI.ZeroKey.UniformProtocolGap.{u}
      OAI.ZeroKey.Explicit.rhoFin OAI.ZeroKey.Explicit.rhoFin_density ∧
    OAI.ZeroKey.UniformCompletedGap.{u}
      OAI.ZeroKey.Explicit.rhoFin OAI.ZeroKey.Explicit.rhoFin_density :=
  OAI.ZeroKey.Explicit.mainClaim_iff_original.{u}.mp OAI.ZeroKey.Explicit.main.{u}

assert_no_sorry explicit_zero_distillable_secret_key
assert_pure_kernel explicit_zero_distillable_secret_key
assert_no_sorry explicit_zero_key_clauses
assert_pure_kernel explicit_zero_key_clauses

end

end PhysProof.Foundations.QuantumCrypto.ZeroKey
