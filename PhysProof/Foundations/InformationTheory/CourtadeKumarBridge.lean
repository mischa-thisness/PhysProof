import Mathlib.Util.AssertNoSorry
import OAI.InformationTheory.BooleanNoise.Main
import PhysProof.Util.AssertPureKernel

/-! Courtade-Kumar Most Informative Boolean Function Bridge — Unconditional mutual information ceiling `1 - h(ε)` and dictator attainment over binary symmetric channels. -/

namespace PhysProof.InformationTheory.CourtadeKumar

noncomputable section

theorem courtade_kumar_bound {n : ℕ} (ε : ℝ) (hε0 : 0 ≤ ε) (hεhalf : ε ≤ (1 : ℝ) / 2)
    (f : OAI.LeanBlast.CourtadeKumar.Cube n → Bool) :
    OAI.LeanBlast.CourtadeKumar.mutualInformation ε f ≤
      1 - OAI.LeanBlast.CourtadeKumar.binaryEntropy ε :=
  OAI.LeanBlast.CourtadeKumar.courtadeKumar_bound ε hε0 hεhalf f

theorem courtade_kumar_and_attainment : OAI.LeanBlast.CourtadeKumar.FullStatement :=
  OAI.LeanBlast.CourtadeKumar.courtadeKumarAndAttainment

assert_no_sorry courtade_kumar_bound
assert_pure_kernel courtade_kumar_bound
assert_no_sorry courtade_kumar_and_attainment
assert_pure_kernel courtade_kumar_and_attainment

end

end PhysProof.InformationTheory.CourtadeKumar
