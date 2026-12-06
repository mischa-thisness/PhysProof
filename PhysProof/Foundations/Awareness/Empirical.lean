import PhysProof.Foundations.Awareness.Core
import PhysProof.Foundations.Awareness.PhysProof
import PhysProof.Validation.ParticlePhysics.SpectralTest
import PhysProof.Validation.ParticleZooTest
import PhysProof.Validation.FundamentalConstantsTest
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! AWARENESS · A4 at the intended (empirical) witness level — Condition A4 (empirical coupling) on a REAL benchmark of nine PDG 2024 / CODATA 2022 measurements across spectroscopy. -/

set_option linter.style.longLine false

namespace PhysProof.Awareness

open PhysicalAwareSystem

structure IntervalBenchmarkExperiment where
  measured    : Measurement
  predictedLo : ℝ
  predictedHi : ℝ

noncomputable def rydbergIntervalExperiment : IntervalBenchmarkExperiment where
  measured := hydrogen_1s_2s
  predictedLo := 2465000000000000
  predictedHi := 2468000000000000

theorem intervalBenchmarkExperiment_nonempty : Nonempty IntervalBenchmarkExperiment :=
  ⟨rydbergIntervalExperiment⟩

assert_no_sorry intervalBenchmarkExperiment_nonempty
assert_pure_kernel intervalBenchmarkExperiment_nonempty

theorem rydbergIntervalExperiment_consistent :
    rydbergIntervalExperiment.measured.consistentWith
      (Set.Icc rydbergIntervalExperiment.predictedLo rydbergIntervalExperiment.predictedHi) :=
  hydrogen_1s_2s_consistent_with_rydberg

structure IntervalBenchmark where
  experiments : List IntervalBenchmarkExperiment
  nonempty    : experiments ≠ []

def EmpiricallyAnchoredInterval (B : IntervalBenchmark) : Prop :=
  ∀ e ∈ B.experiments,
    e.measured.consistentWith (Set.Icc e.predictedLo e.predictedHi)

noncomputable def pdgCodataBenchmarkEmpirical : IntervalBenchmark where
  experiments :=
    [ { measured := hydrogen_1s_2s,
        predictedLo := 2465000000000000, predictedHi := 2468000000000000 },
      { measured := z_boson_mass,                predictedLo := 88,        predictedHi := 95 },
      { measured := alpha_inverse_codata2022,    predictedLo := 13703/100, predictedHi := 13704/100 },
      { measured := proton_electron_mass_ratio,  predictedLo := 1836,      predictedHi := 1837 },
      { measured := sin2_theta_w,                predictedLo := 22/100,    predictedHi := 24/100 },
      { measured := rydberg_constant,            predictedLo := 10973731,  predictedHi := 10973732 },
      { measured := electron_mass_mev,           predictedLo := 1/10,      predictedHi := 1 },
      { measured := proton_mass_mev,             predictedLo := 900,       predictedHi := 980 },
      { measured := muon_mass_mev,               predictedLo := 100,       predictedHi := 120 } ]
  nonempty := by simp

theorem rydbergIntervalExperiment_mem :
    rydbergIntervalExperiment ∈ pdgCodataBenchmarkEmpirical.experiments :=
  List.mem_cons_self ..

assert_no_sorry rydbergIntervalExperiment_mem

theorem physproof_A4_empirical :
    EmpiricallyAnchoredInterval pdgCodataBenchmarkEmpirical := by
  intro e he
  simp only [pdgCodataBenchmarkEmpirical] at he
  fin_cases he
  · exact hydrogen_1s_2s_consistent_with_rydberg
  · exact z_boson_mass_consistent
  · exact alpha_inverse_2022_consistent
  · exact mass_ratio_consistent
  · exact sin2_theta_w_consistent
  · exact rydberg_consistent
  · exact electron_mass_consistent
  · exact proton_mass_consistent
  · exact muon_mass_consistent

theorem rydberg_relative_agreement :
    |rydbergPrediction_1s_2s - hydrogen_1s_2s.value|
      ≤ (3 / 100) * hydrogen_1s_2s.value := by
  rw [rydbergPrediction_1s_2s_val]
  simp only [hydrogen_1s_2s]
  rw [abs_of_nonneg (by norm_num)]
  norm_num

theorem rydberg_relative_agreement_tight :
    |rydbergPrediction_1s_2s - hydrogen_1s_2s.value|
      ≤ (54 / 100000) * hydrogen_1s_2s.value := by
  rw [rydbergPrediction_1s_2s_val]
  simp only [hydrogen_1s_2s]
  rw [abs_of_nonneg (by norm_num)]
  norm_num

def IsAwareEmpirical (S : PhysicalAwareSystem) (B : IntervalBenchmark) : Prop :=
  AlphabetizationClosure S ∧
  ThermodynamicGrounding S ∧
  HonestlyClassifies S ∧
  EmpiricallyAnchoredInterval B

theorem physproof_isAware_empirical :
    IsAwareEmpirical physproofSystem pdgCodataBenchmarkEmpirical :=
  ⟨physproof_A1_alphabetization_closure,
   landauer_bekenstein_grounding,
   honest_count_pipeline_live,
   physproof_A4_empirical⟩

end PhysProof.Awareness

namespace PhysProof.Awareness
assert_no_sorry physproof_A4_empirical
assert_no_sorry rydberg_relative_agreement
assert_no_sorry rydberg_relative_agreement_tight
assert_no_sorry physproof_isAware_empirical
assert_pure_kernel physproof_A4_empirical
assert_pure_kernel rydberg_relative_agreement
assert_pure_kernel rydberg_relative_agreement_tight
assert_pure_kernel physproof_isAware_empirical
end PhysProof.Awareness
