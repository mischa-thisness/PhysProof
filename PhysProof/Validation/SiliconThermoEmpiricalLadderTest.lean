import PhysProof.Foundations.InformationThermodynamics.LandauerSiliconBridge
import PhysProof.Foundations.InformationTheory.SourceCodingItsCryptoBridge
import PhysProof.Foundations.InformationThermodynamics.UltimateLaptop
import PhysProof.Foundations.InformationThermodynamics.MargolusLevitin
import PhysProof.Foundations.InformationThermodynamics.SpaceBoundedCellProbeThermo
import PhysProof.Foundations.ProofEconomy.Pipeline
import PhysProof.Validation.LandauerLadderTest
import PhysProof.Validation.InformationTheoryBenchmarksTest
import PhysProof.Validation.UltimateLaptopTest
import PhysProof.Validation.QuantumSpeedLimitTest
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import PhysProof.Util.AssertPureKernel

/-! Silicon & Thermodynamics E3 Ladder — Atomic pure-kernel bridges coupling five B3 silicon modules and ProofEconomy pipelines to Omnibus lab metrology. -/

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

theorem its_crypto_otp128_key_entropy_clears_rans_overhead :
    (duda_2013_rans_overhead.value : ℝ) + duda_2013_rans_overhead.uncertainty <
      InformationTheory.Hb (InformationTheory.uniformDist (BitVec 128)) := by
  rw [InformationTheory.ItsCryptoBridge.Hb_uniform_bitVec 128]
  simp only [duda_2013_rans_overhead]
  norm_num

theorem ultimate_laptop_lloyd_ops_within_benchmark_band :
    |(InformationThermodynamics.liter_laptop.ops_per_second_ceiling : ℝ) -
        (lloyd_2000_ultimate_ceiling_ops_per_second.value : ℝ)| <
      lloyd_2000_ultimate_ceiling_ops_per_second.uncertainty := by
  have hops : (InformationThermodynamics.liter_laptop.ops_per_second_ceiling : ℝ) =
      (54258 * 10 ^ 46 : ℝ) := by
    exact_mod_cast InformationThermodynamics.liter_laptop_lloyd_ceiling
  rw [hops]
  simp only [lloyd_2000_ultimate_ceiling_ops_per_second]
  norm_num

theorem margolus_levitin_action_clears_empirical_saturation_lower_bound
    (e : Axioms.OrthogonalizingEvolution) :
    (margolus_levitin_saturation_coefficient.value : ℝ) -
        margolus_levitin_saturation_coefficient.uncertainty <
      (e.meanEnergyJoules * e.durationSeconds) /
        Axioms.reducedPlanckJouleSeconds := by
  have hml := InformationThermodynamics.margolus_levitin_dimensionless_form e
  have hpi := Real.pi_gt_d6
  have hmeas : (margolus_levitin_saturation_coefficient.value : ℝ) -
      margolus_levitin_saturation_coefficient.uncertainty < (3.141592 : ℝ) / 2 := by
    simp only [margolus_levitin_saturation_coefficient]
    norm_num
  linarith

theorem cell_probe_p61_extraction_leakage_below_micius_qkd_floor :
    (1 / 2 : ℝ) * Real.sqrt (1 / (PhysProofISA.ItsCrypto.P61 : ℝ)) <
      (micius_qkd_rate_ratio.value : ℝ) - micius_qkd_rate_ratio.uncertainty := by
  have hp61 := InformationThermodynamics.SpaceBoundedCellProbeThermo.p61_sqrt_extraction_bound
  have hmic : (1 : ℝ) / (2 : ℝ) ^ 31 <
      (micius_qkd_rate_ratio.value : ℝ) - micius_qkd_rate_ratio.uncertainty := by
    simp only [micius_qkd_rate_ratio]
    norm_num
  exact lt_trans hp61 hmic

theorem proof_economy_tao_chain_saturates_at_shannon_hartley_bottleneck (gen' : ℝ) :
    (ProofEconomy.taoChain gen' (shannon_hartley_v92.value : ℝ) 2 3 4).capacity <
      (shannon_hartley_v92.value : ℝ) + shannon_hartley_v92.uncertainty := by
  have hsat := ProofEconomy.taoChain_generation_saturates (shannon_hartley_v92.value : ℝ) 2 3 4 gen'
  have hmin : min (shannon_hartley_v92.value : ℝ) (min 2 (min 3 4)) <
      (shannon_hartley_v92.value : ℝ) + shannon_hartley_v92.uncertainty := by
    have hle : min (shannon_hartley_v92.value : ℝ) (min 2 (min 3 4)) ≤
        (shannon_hartley_v92.value : ℝ) := min_le_left _ _
    have hunc : (0 : ℝ) < shannon_hartley_v92.uncertainty := by
      simp only [shannon_hartley_v92]
      norm_num
    linarith
  exact lt_of_le_of_lt hsat hmin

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
assert_pure_kernel its_crypto_otp128_key_entropy_clears_rans_overhead
assert_pure_kernel ultimate_laptop_lloyd_ops_within_benchmark_band
assert_pure_kernel margolus_levitin_action_clears_empirical_saturation_lower_bound
assert_pure_kernel cell_probe_p61_extraction_leakage_below_micius_qkd_floor
assert_pure_kernel proof_economy_tao_chain_saturates_at_shannon_hartley_bottleneck
assert_pure_kernel silicon_thermo_ladder_negative_control_subfloor_refuted

end PhysProof
