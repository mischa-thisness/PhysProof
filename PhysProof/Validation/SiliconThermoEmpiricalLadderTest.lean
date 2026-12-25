import PhysProof.Foundations.InformationThermodynamics.LandauerSiliconBridge
import PhysProof.Validation.LandauerLadderTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import PhysProof.Util.AssertPureKernel

/-! Silicon & Thermodynamics E3 Test — Entropy erased by one silicon bit compared with the erasure work measured by Jun (2014), with a refuted sub-floor control. -/

set_option linter.style.longLine false

namespace PhysProof

theorem landauer_silicon_subspace_entropy_below_jun2014_work :
    InformationTheory.H (LandauerSiliconBridge.erasedSubspaceDist (1#64) (0#64)) <
      ((landauer_jun2014_asymptotic.value : ℝ) + landauer_jun2014_asymptotic.uncertainty) * Real.log 2 := by
  rw [LandauerSiliconBridge.H_erasedSubspaceDist]
  have hbits : PhysProofSoC.LandauerTile.bitErasures (1#64) (0#64) = 1 := by decide
  rw [hbits, Nat.cast_one, one_mul]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmeas : (1 : ℝ) < (landauer_jun2014_asymptotic.value : ℝ) + landauer_jun2014_asymptotic.uncertainty := by
    simp only [landauer_jun2014_asymptotic]
    norm_num
  nlinarith

theorem silicon_thermo_ladder_negative_control_subfloor_refuted :
    ¬ (((landauer_jun2014_asymptotic.value : ℝ) - 1) * Real.log 2 ≥
        InformationTheory.H (LandauerSiliconBridge.erasedSubspaceDist (1#64) (0#64))) := by
  rw [LandauerSiliconBridge.H_erasedSubspaceDist]
  have hbits : PhysProofSoC.LandauerTile.bitErasures (1#64) (0#64) = 1 := by decide
  rw [hbits, Nat.cast_one, one_mul]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsub : (landauer_jun2014_asymptotic.value : ℝ) - 1 < 1 := by
    simp only [landauer_jun2014_asymptotic]
    norm_num
  intro hbad
  nlinarith

assert_pure_kernel landauer_silicon_subspace_entropy_below_jun2014_work
assert_pure_kernel silicon_thermo_ladder_negative_control_subfloor_refuted

end PhysProof
