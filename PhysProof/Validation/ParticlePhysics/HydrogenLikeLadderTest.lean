import PhysProof.Validation.TestablePrediction
import PhysProof.Validation.Falsifiability
import PhysProof.Validation.ParticlePhysics.SpectralTest
import PhysProof.Validation.ParticlePhysics.HydrogenSpectrumTest
import PhysProof.Validation.ParticleZooTest
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Hydrogen Like Ladder Test — Four hydrogen-like data meet the repo's own Rydberg ladder. -/

set_option linter.style.longLine false
namespace PhysProof

def hydrogen_1s_3s_grinin2020 : Measurement where
  experimentName := "Hydrogen 1S-3S two-photon transition frequency (Grinin 2020)"
  source := "Grinin et al., Science 370, 1061-1066 (2020)"
  doi := "10.1126/science.abc7776"
  year := 2020
  value := 2922743278665790
  uncertainty := 720
  uncertainty_nonneg := by norm_num
  dimension := Dimension.frequency

def hydrogen_ladder_ratio_1s3s_1s2s : Measurement where
  experimentName := "Hydrogen 1S-3S / 1S-2S frequency ratio (Grinin 2020 / Matveev 2013)"
  source := "Grinin et al., Science 370, 1061 (2020) divided by Matveev et al., Phys. Rev. Lett. 110, 230801 (2013)"
  doi := "10.1126/science.abc7776"
  year := 2020
  value := 2922743278665790 / 2466061413187018
  uncertainty := 1 / 10 ^ 12
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def hydrogen_lamb_1s_berkeland1995 : Measurement where
  experimentName := "Hydrogen 1S Lamb shift, optical (Berkeland, Hinds & Boshier 1995)"
  source := "Berkeland, Hinds & Boshier, Phys. Rev. Lett. 75, 2470 (1995)"
  doi := "10.1103/PhysRevLett.75.2470"
  year := 1995
  value := 8172827 / 1000
  uncertainty := 51 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.frequency

def muonium_1s_2s_meyer2000 : Measurement where
  experimentName := "Muonium 1S-2S interval, Doppler-free two-photon (Meyer 2000)"
  source := "Meyer et al., Phys. Rev. Lett. 84, 1136 (2000)"
  doi := "10.1103/PhysRevLett.84.1136"
  year := 2000
  value := 2455528941000000
  uncertainty := 9800000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.frequency

def positronium_1s_2s_fee1993 : Measurement where
  experimentName := "Positronium 1³S₁-2³S₁ interval, cw two-photon (Fee 1993)"
  source := "Fee et al., Phys. Rev. Lett. 70, 1397 (1993)"
  doi := "10.1103/PhysRevLett.70.1397"
  year := 1993
  value := 1233607216400000
  uncertainty := 3200000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.frequency

theorem hydrogen_like_ladder_dimensions :
    hydrogen_1s_3s_grinin2020.dimension = Dimension.frequency ∧
    hydrogen_lamb_1s_berkeland1995.dimension = Dimension.frequency ∧
    muonium_1s_2s_meyer2000.dimension = Dimension.frequency ∧
    positronium_1s_2s_fee1993.dimension = Dimension.frequency ∧
    hydrogen_ladder_ratio_1s3s_1s2s.dimension = Dimension.dimensionless :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem hydrogen_ladder_ratio_is_quotient :
    hydrogen_ladder_ratio_1s3s_1s2s.value =
      hydrogen_1s_3s_grinin2020.value / hydrogen_1s_2s.value := by
  simp only [hydrogen_ladder_ratio_1s3s_1s2s, hydrogen_1s_3s_grinin2020, hydrogen_1s_2s]

theorem hydrogen_ladder_ratio_uncertainty_conservative :
    (hydrogen_1s_3s_grinin2020.value + hydrogen_1s_3s_grinin2020.uncertainty) /
        (hydrogen_1s_2s.value - hydrogen_1s_2s.uncertainty)
      ≤ hydrogen_ladder_ratio_1s3s_1s2s.value + hydrogen_ladder_ratio_1s3s_1s2s.uncertainty ∧
    hydrogen_ladder_ratio_1s3s_1s2s.value - hydrogen_ladder_ratio_1s3s_1s2s.uncertainty
      ≤ (hydrogen_1s_3s_grinin2020.value - hydrogen_1s_3s_grinin2020.uncertainty) /
        (hydrogen_1s_2s.value + hydrogen_1s_2s.uncertainty) := by
  simp only [hydrogen_ladder_ratio_1s3s_1s2s, hydrogen_1s_3s_grinin2020, hydrogen_1s_2s]
  constructor <;> norm_num

theorem ladder_ratio_1s3s_over_1s2s_matches_derived (R : ℚ) (hR : R ≠ 0) :
    rydbergTransition R 1 3 (by norm_num) (by norm_num) /
      rydbergTransition R 1 2 (by norm_num) (by norm_num) = 32 / 27 := by
  simp only [rydbergTransition]
  push_cast
  field_simp
  ring

theorem ladder_ratio_arithmetic : ((1 : ℚ) - 1 / 9) / (1 - 1 / 4) = 32 / 27 := by norm_num

theorem ladder_ratio_reduced_mass_cancels (R μ : ℚ) (hR : R ≠ 0) (hμ : μ ≠ 0) :
    rydbergTransition (R * μ) 1 3 (by norm_num) (by norm_num) /
      rydbergTransition (R * μ) 1 2 (by norm_num) (by norm_num) =
    rydbergTransition R 1 3 (by norm_num) (by norm_num) /
      rydbergTransition R 1 2 (by norm_num) (by norm_num) := by
  rw [ladder_ratio_1s3s_over_1s2s_matches_derived (R * μ) (mul_ne_zero hR hμ),
    ladder_ratio_1s3s_over_1s2s_matches_derived R hR]

theorem ladder_band_lock :
    32 / 27 * (1 - 3 / 10 ^ 6) < (11851817 : ℚ) / 10000000 ∧
    (11851887 : ℚ) / 10000000 < 32 / 27 * (1 + 3 / 10 ^ 6) ∧
    (11851817 : ℚ) / 10000000 < 32 / 27 ∧
    (32 : ℚ) / 27 < 11851887 / 10000000 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem ladder_rival_band_edges_matches_derived :
    (37037 : ℚ) / 31250 = 32 / 27 * (1 - 1 / 10 ^ 6) ∧
    (1000001 : ℚ) / 843750 = 32 / 27 * (1 + 1 / 10 ^ 6) := by
  constructor <;> norm_num

inductive HydrogenLadderRatioTest : Type

noncomputable instance : TestablePrediction HydrogenLadderRatioTest where
  theoreticalBound := Set.Icc (11851817 / 10000000 : ℝ) (11851887 / 10000000)
  measurement := hydrogen_ladder_ratio_1s3s_1s2s

theorem hydrogenLadderRatioTest_consistent :
    TestablePrediction.isConsistent (alpha := HydrogenLadderRatioTest) := by
  change hydrogen_ladder_ratio_1s3s_1s2s.consistentWith
    (Set.Icc (11851817 / 10000000 : ℝ) (11851887 / 10000000))
  rw [Measurement.consistentWith_Icc_iff]
  constructor <;> norm_num [hydrogen_ladder_ratio_1s3s_1s2s]

theorem ladder_ratio_not_consistent_at_1e6 :
    ¬ hydrogen_ladder_ratio_1s3s_1s2s.consistentWith
      (Set.Icc (37037 / 31250 : ℝ) (1000001 / 843750)) := by
  intro hc
  have h := (Measurement.consistentWith_Icc_iff _ _ _).mp hc
  simp only [hydrogen_ladder_ratio_1s3s_1s2s] at h
  norm_num at h

theorem pure_n2_ladder_at_1e6_refuted (T : Prop)
    (hT : T → hydrogen_ladder_ratio_1s3s_1s2s.consistentWith
      (Set.Icc (37037 / 31250 : ℝ) (1000001 / 843750))) : ¬ T :=
  Measurement.falsifies hT ladder_ratio_not_consistent_at_1e6

theorem ladder_ratio_fine_structure_resolved :
    (130 : ℚ) / 10 ^ 8 < hydrogen_ladder_ratio_1s3s_1s2s.value / (32 / 27) - 1 ∧
    hydrogen_ladder_ratio_1s3s_1s2s.value / (32 / 27) - 1 < 132 / 10 ^ 8 ∧
    (110 : ℚ) / 10 ^ 8 < 1 / (48 * alpha_inverse_codata2022.value ^ 2) ∧
    1 / (48 * alpha_inverse_codata2022.value ^ 2) < 112 / 10 ^ 8 ∧
    (18 : ℚ) / 10 ^ 8 < hydrogen_ladder_ratio_1s3s_1s2s.value / (32 / 27) - 1 -
      1 / (48 * alpha_inverse_codata2022.value ^ 2) ∧
    hydrogen_ladder_ratio_1s3s_1s2s.value / (32 / 27) - 1 -
      1 / (48 * alpha_inverse_codata2022.value ^ 2) < 22 / 10 ^ 8 := by
  simp only [hydrogen_ladder_ratio_1s3s_1s2s, alpha_inverse_codata2022]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

def hydrogen_1s_3s_reducedMass_Hz : ℚ :=
  rydbergTransition (rydbergFrequency.value * reducedMassFactor) 1 3 (by norm_num) (by norm_num)

def hydrogen_1s_3s_bohr_Hz : ℚ :=
  rydbergTransition rydbergFrequency.value 1 3 (by norm_num) (by norm_num)

theorem hydrogen_1s_3s_reducedMass_matches_derived :
    hydrogen_1s_3s_reducedMass_Hz = 8 / 9 * rydbergFrequency.value * reducedMassFactor ∧
    (2922712205851 : ℚ) * 10 ^ 3 < hydrogen_1s_3s_reducedMass_Hz ∧
    hydrogen_1s_3s_reducedMass_Hz < 2922712205852 * 10 ^ 3 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [hydrogen_1s_3s_reducedMass_Hz, rydbergTransition]
    push_cast
    ring
  · unfold hydrogen_1s_3s_reducedMass_Hz rydbergTransition reducedMassFactor
    simp only [rydbergFrequency, proton_mass_mev, electron_mass_mev]
    norm_num
  · unfold hydrogen_1s_3s_reducedMass_Hz rydbergTransition reducedMassFactor
    simp only [rydbergFrequency, proton_mass_mev, electron_mass_mev]
    norm_num

theorem hydrogen_1s_3s_band_lock :
    hydrogen_1s_3s_reducedMass_Hz * (1 - bohrTolerance) < 2922624600000000 ∧
    (2922799800000000 : ℚ) < hydrogen_1s_3s_reducedMass_Hz * (1 + bohrTolerance) ∧
    (2922624600000000 : ℚ) < hydrogen_1s_3s_reducedMass_Hz ∧
    hydrogen_1s_3s_reducedMass_Hz < 2922799800000000 := by
  unfold hydrogen_1s_3s_reducedMass_Hz rydbergTransition reducedMassFactor bohrTolerance
  simp only [rydbergFrequency, proton_mass_mev, electron_mass_mev]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem hydrogen_1s_3s_bohr_band_matches_derived :
    (3289743264991992476 : ℚ) / 1125 = hydrogen_1s_3s_bohr_Hz * (1 - bohrTolerance) ∧
    (3289940655509607524 : ℚ) / 1125 = hydrogen_1s_3s_bohr_Hz * (1 + bohrTolerance) := by
  unfold hydrogen_1s_3s_bohr_Hz rydbergTransition bohrTolerance
  simp only [rydbergFrequency]
  constructor <;> norm_num

inductive Hydrogen1S3SReducedMassTest : Type

noncomputable instance : TestablePrediction Hydrogen1S3SReducedMassTest where
  theoreticalBound := Set.Icc (2922624600000000 : ℝ) 2922799800000000
  measurement := hydrogen_1s_3s_grinin2020

theorem hydrogen1S3SReducedMassTest_consistent :
    TestablePrediction.isConsistent (alpha := Hydrogen1S3SReducedMassTest) := by
  change hydrogen_1s_3s_grinin2020.consistentWith
    (Set.Icc (2922624600000000 : ℝ) 2922799800000000)
  rw [Measurement.consistentWith_Icc_iff]
  constructor <;> norm_num [hydrogen_1s_3s_grinin2020]

theorem hydrogen_1s_3s_infiniteMass_bohr_falsified :
    ¬ hydrogen_1s_3s_grinin2020.consistentWith
      (Set.Icc (3289743264991992476 / 1125 : ℝ) (3289940655509607524 / 1125)) := by
  intro hc
  have h := (Measurement.consistentWith_Icc_iff _ _ _).mp hc
  simp only [hydrogen_1s_3s_grinin2020] at h
  norm_num at h

theorem infiniteMass_bohr_theory_refuted_by_1s_3s (T : Prop)
    (hT : T → hydrogen_1s_3s_grinin2020.consistentWith
      (Set.Icc (3289743264991992476 / 1125 : ℝ) (3289940655509607524 / 1125))) : ¬ T :=
  Measurement.falsifies hT hydrogen_1s_3s_infiniteMass_bohr_falsified

def lamb1S_sandwich_lo_MHz : ℚ := 3 / 10 ^ 5 * eOverH_HzPerEV / 10 ^ 6

def lamb1S_sandwich_hi_MHz : ℚ := 35 / 10 ^ 6 * eOverH_HzPerEV / 10 ^ 6

theorem lamb_1s_band_matches_derived :
    (725396 : ℚ) / 100 < lamb1S_sandwich_lo_MHz ∧ lamb1S_sandwich_lo_MHz < 725397 / 100 ∧
    (846296 : ℚ) / 100 < lamb1S_sandwich_hi_MHz ∧ lamb1S_sandwich_hi_MHz < 846297 / 100 := by
  unfold lamb1S_sandwich_lo_MHz lamb1S_sandwich_hi_MHz eOverH_HzPerEV
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem lamb_residual_MHz_in_sandwich_band :
    lamb1S_sandwich_lo_MHz <
      (ionization_dirac_codata_eV - hydrogen_ionization_nist.value) * eOverH_HzPerEV / 10 ^ 6 ∧
    (ionization_dirac_codata_eV - hydrogen_ionization_nist.value) * eOverH_HzPerEV / 10 ^ 6 <
      lamb1S_sandwich_hi_MHz := by
  obtain ⟨-, -, -, -, h5, h6⟩ := hydrogen_ionization_dirac_sandwich
  have hE : (0 : ℚ) < eOverH_HzPerEV := by unfold eOverH_HzPerEV; norm_num
  constructor
  · unfold lamb1S_sandwich_lo_MHz
    have := mul_lt_mul_of_pos_right h5 hE
    linarith
  · unfold lamb1S_sandwich_hi_MHz
    have := mul_lt_mul_of_pos_right h6 hE
    linarith

theorem lamb_1s_residual_brackets :
    (8147 : ℚ) <
      (ionization_dirac_codata_eV - hydrogen_ionization_nist.value) * eOverH_HzPerEV / 10 ^ 6 ∧
    (ionization_dirac_codata_eV - hydrogen_ionization_nist.value) * eOverH_HzPerEV / 10 ^ 6 <
      8148 ∧
    (25 : ℚ) < hydrogen_lamb_1s_berkeland1995.value -
      (ionization_dirac_codata_eV - hydrogen_ionization_nist.value) * eOverH_HzPerEV / 10 ^ 6 ∧
    hydrogen_lamb_1s_berkeland1995.value -
      (ionization_dirac_codata_eV - hydrogen_ionization_nist.value) * eOverH_HzPerEV / 10 ^ 6 <
      251 / 10 := by
  unfold ionization_dirac_codata_eV ionization_reducedMass_codata_eV rydbergEnergy_codata_eV
    reducedMassFactor eOverH_HzPerEV
  simp only [hydrogen_ionization_nist, hydrogen_lamb_1s_berkeland1995, rydbergFrequency,
    alpha_inverse_codata2022, proton_mass_mev, electron_mass_mev]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

inductive HydrogenLamb1STest : Type

noncomputable instance : TestablePrediction HydrogenLamb1STest where
  theoreticalBound := Set.Icc (725396 / 100 : ℝ) (846297 / 100)
  measurement := hydrogen_lamb_1s_berkeland1995

theorem hydrogenLamb1STest_consistent :
    TestablePrediction.isConsistent (alpha := HydrogenLamb1STest) := by
  change hydrogen_lamb_1s_berkeland1995.consistentWith (Set.Icc (725396 / 100 : ℝ) (846297 / 100))
  rw [Measurement.consistentWith_Icc_iff]
  constructor <;> norm_num [hydrogen_lamb_1s_berkeland1995]

theorem lamb_1s_falsifies_dirac :
    ¬ hydrogen_lamb_1s_berkeland1995.consistentWith (Set.Icc (0 : ℝ) 1) := by
  intro hc
  have h := (Measurement.consistentWith_Icc_iff _ _ _).mp hc
  simp only [hydrogen_lamb_1s_berkeland1995] at h
  norm_num at h

theorem dirac_1s_degeneracy_refuted (T : Prop)
    (hT : T → hydrogen_lamb_1s_berkeland1995.consistentWith (Set.Icc (0 : ℝ) 1)) : ¬ T :=
  Measurement.falsifies hT lamb_1s_falsifies_dirac

def muoniumReducedMassFactor : ℚ :=
  muon_mass_mev.value / (muon_mass_mev.value + electron_mass_mev.value)

def muoniumPrediction_1s_2s : ℚ := rydbergPrediction_1s_2s * muoniumReducedMassFactor

theorem muonium_mass_ratio_bracket :
    (206768282 : ℚ) / 10 ^ 6 < muon_mass_mev.value / electron_mass_mev.value ∧
    muon_mass_mev.value / electron_mass_mev.value < 206768283 / 10 ^ 6 := by
  simp only [muon_mass_mev, electron_mass_mev]
  constructor <;> norm_num

theorem muoniumPrediction_1s_2s_matches_derived :
    muoniumPrediction_1s_2s = 3 / 4 * rydbergFrequency.value * muoniumReducedMassFactor ∧
    (2455505829507 : ℚ) * 10 ^ 3 < muoniumPrediction_1s_2s ∧
    muoniumPrediction_1s_2s < 2455505829508 * 10 ^ 3 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold muoniumPrediction_1s_2s rydbergPrediction_1s_2s
    ring
  · unfold muoniumPrediction_1s_2s rydbergPrediction_1s_2s muoniumReducedMassFactor
    simp only [rydbergFrequency, muon_mass_mev, electron_mass_mev]
    norm_num
  · unfold muoniumPrediction_1s_2s rydbergPrediction_1s_2s muoniumReducedMassFactor
    simp only [rydbergFrequency, muon_mass_mev, electron_mass_mev]
    norm_num

theorem muonium_band_lock :
    muoniumPrediction_1s_2s * (1 - 2 / 10 ^ 5) < 2455456800000000 ∧
    (2455554900000000 : ℚ) < muoniumPrediction_1s_2s * (1 + 2 / 10 ^ 5) ∧
    (2455456800000000 : ℚ) < muoniumPrediction_1s_2s ∧
    muoniumPrediction_1s_2s < 2455554900000000 := by
  unfold muoniumPrediction_1s_2s rydbergPrediction_1s_2s muoniumReducedMassFactor
  simp only [rydbergFrequency, muon_mass_mev, electron_mass_mev]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem muonium_bohr_band_matches_derived :
    (1233666061279348119 : ℚ) / 500 = rydbergPrediction_1s_2s * (1 - 2 / 10 ^ 5) ∧
    (1233715408908751881 : ℚ) / 500 = rydbergPrediction_1s_2s * (1 + 2 / 10 ^ 5) := by
  unfold rydbergPrediction_1s_2s
  simp only [rydbergFrequency]
  constructor <;> norm_num

inductive MuoniumReducedMassTest : Type

noncomputable instance : TestablePrediction MuoniumReducedMassTest where
  theoreticalBound := Set.Icc (2455456800000000 : ℝ) 2455554900000000
  measurement := muonium_1s_2s_meyer2000

instance : PriorRegimeOf MuoniumReducedMassTest where
  priorRegime := .DirectPriorFree
  priorNote := "Meyer et al., PRL 84, 1136 (2000) (4 ppb) remains the most precise experimental Muonium 1S-2S measurement; PSI Mu-MASS 2022 (PRL 128, 011802, arXiv:2108.12891) measured the 2S-2P Lamb shift (1047.2(2.5) MHz), while 10 kHz CW 1S-2S spectroscopy is ongoing."

theorem muoniumReducedMassTest_consistent :
    TestablePrediction.isConsistent (alpha := MuoniumReducedMassTest) := by
  change muonium_1s_2s_meyer2000.consistentWith
    (Set.Icc (2455456800000000 : ℝ) 2455554900000000)
  rw [Measurement.consistentWith_Icc_iff]
  constructor <;> norm_num [muonium_1s_2s_meyer2000]

theorem muonium_residual_bracket :
    (9 : ℚ) / 10 ^ 6 < muonium_1s_2s_meyer2000.value / muoniumPrediction_1s_2s - 1 ∧
    muonium_1s_2s_meyer2000.value / muoniumPrediction_1s_2s - 1 < 10 / 10 ^ 6 ∧
    (9 : ℚ) / 10 ^ 6 < hydrogen_1s_2s.value / reducedMassPrediction_1s_2s - 1 ∧
    hydrogen_1s_2s.value / reducedMassPrediction_1s_2s - 1 < 10 / 10 ^ 6 := by
  unfold muoniumPrediction_1s_2s muoniumReducedMassFactor reducedMassPrediction_1s_2s
    rydbergPrediction_1s_2s
  simp only [muonium_1s_2s_meyer2000, hydrogen_1s_2s, rydbergFrequency, muon_mass_mev,
    electron_mass_mev, proton_electron_mass_ratio]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem muonium_infiniteMass_bohr_falsified :
    ¬ muonium_1s_2s_meyer2000.consistentWith
      (Set.Icc (1233666061279348119 / 500 : ℝ) (1233715408908751881 / 500)) := by
  intro hc
  have h := (Measurement.consistentWith_Icc_iff _ _ _).mp hc
  simp only [muonium_1s_2s_meyer2000] at h
  norm_num at h

theorem infiniteMass_bohr_theory_refuted_by_muonium (T : Prop)
    (hT : T → muonium_1s_2s_meyer2000.consistentWith
      (Set.Icc (1233666061279348119 / 500 : ℝ) (1233715408908751881 / 500))) : ¬ T :=
  Measurement.falsifies hT muonium_infiniteMass_bohr_falsified

def positroniumPrediction_1s_2s : ℚ :=
  rydbergTransition (rydbergFrequency.value / 2) 1 2 (by norm_num) (by norm_num)

theorem positroniumPrediction_1s_2s_matches_derived :
    positroniumPrediction_1s_2s = 3 / 8 * rydbergFrequency.value ∧
    positroniumPrediction_1s_2s = rydbergPrediction_1s_2s / 2 ∧
    positroniumPrediction_1s_2s = 1233690735094050 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [positroniumPrediction_1s_2s, rydbergTransition]
    push_cast
    ring
  · simp only [positroniumPrediction_1s_2s, rydbergTransition, rydbergPrediction_1s_2s]
    push_cast
    ring
  · simp only [positroniumPrediction_1s_2s, rydbergTransition, rydbergFrequency]
    norm_num

theorem positronium_band_edges_matches_derived :
    (1233567366020540595 : ℚ) / 1000 = positroniumPrediction_1s_2s * (1 - 1 / 10 ^ 4) ∧
    (1233814104167559405 : ℚ) / 1000 = positroniumPrediction_1s_2s * (1 + 1 / 10 ^ 4) ∧
    (12336537243719971785 : ℚ) / 10000 = positroniumPrediction_1s_2s * (1 - bohrTolerance) ∧
    (12337277458161028215 : ℚ) / 10000 = positroniumPrediction_1s_2s * (1 + bohrTolerance) := by
  simp only [positroniumPrediction_1s_2s, rydbergTransition, rydbergFrequency, bohrTolerance]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

inductive PositroniumBohrTest : Type

noncomputable instance : TestablePrediction PositroniumBohrTest where
  theoreticalBound := Set.Icc (1233567366020540595 / 1000 : ℝ) (1233814104167559405 / 1000)
  measurement := positronium_1s_2s_fee1993

theorem positroniumBohrTest_consistent :
    TestablePrediction.isConsistent (alpha := PositroniumBohrTest) := by
  change positronium_1s_2s_fee1993.consistentWith
    (Set.Icc (1233567366020540595 / 1000 : ℝ) (1233814104167559405 / 1000))
  rw [Measurement.consistentWith_Icc_iff]
  constructor <;> norm_num [positronium_1s_2s_fee1993]

theorem positronium_naive_not_consistent_at_3e5 :
    ¬ positronium_1s_2s_fee1993.consistentWith
      (Set.Icc (12336537243719971785 / 10000 : ℝ) (12337277458161028215 / 10000)) := by
  intro hc
  have h := (Measurement.consistentWith_Icc_iff _ _ _).mp hc
  simp only [positronium_1s_2s_fee1993] at h
  norm_num at h

theorem bohr_positronium_at_hydrogen_tolerance_refuted (T : Prop)
    (hT : T → positronium_1s_2s_fee1993.consistentWith
      (Set.Icc (12336537243719971785 / 10000 : ℝ) (12337277458161028215 / 10000))) : ¬ T :=
  Measurement.falsifies hT positronium_naive_not_consistent_at_3e5

theorem positronium_residual_bracket :
    -(7 : ℚ) / 10 ^ 5 < positronium_1s_2s_fee1993.value / positroniumPrediction_1s_2s - 1 ∧
    positronium_1s_2s_fee1993.value / positroniumPrediction_1s_2s - 1 < -(6 : ℚ) / 10 ^ 5 := by
  simp only [positroniumPrediction_1s_2s, rydbergTransition, rydbergFrequency,
    positronium_1s_2s_fee1993]
  constructor <;> norm_num

theorem ladder_s998_positronium_to_hydrogen_bohr_ratios_and_muonium_recoil_matches_derived :
    positroniumPrediction_1s_2s / hydrogen_1s_3s_bohr_Hz = 27 / 64 ∧
    1 - muoniumReducedMassFactor =
      electron_mass_mev.value / (muon_mass_mev.value + electron_mass_mev.value) ∧
    rydbergPrediction_1s_2s - muoniumPrediction_1s_2s =
      rydbergPrediction_1s_2s * (1 - muoniumReducedMassFactor) ∧
    (11875 * 10 ^ 9 : ℚ) < rydbergPrediction_1s_2s - muoniumPrediction_1s_2s ∧
    rydbergPrediction_1s_2s - muoniumPrediction_1s_2s < 11876 * 10 ^ 9 ∧
    TestablePrediction.isConsistent (alpha := MuoniumReducedMassTest) ∧
    TestablePrediction.isConsistent (alpha := PositroniumBohrTest) := by
  refine ⟨?_, ?_,
          by unfold muoniumPrediction_1s_2s; ring,
          ?_, ?_,
          muoniumReducedMassTest_consistent,
          positroniumBohrTest_consistent⟩
  · unfold positroniumPrediction_1s_2s hydrogen_1s_3s_bohr_Hz rydbergTransition
    norm_num [rydbergFrequency]
  · unfold muoniumReducedMassFactor
    norm_num [muon_mass_mev, electron_mass_mev]
  · unfold muoniumPrediction_1s_2s rydbergPrediction_1s_2s muoniumReducedMassFactor
    norm_num [rydbergFrequency, muon_mass_mev, electron_mass_mev]
  · unfold muoniumPrediction_1s_2s rydbergPrediction_1s_2s muoniumReducedMassFactor
    norm_num [rydbergFrequency, muon_mass_mev, electron_mass_mev]

theorem ladder_s998_lamb_sandwich_width_and_four_species_consistency_matches_derived :
    lamb1S_sandwich_hi_MHz - lamb1S_sandwich_lo_MHz =
      (5 / 10 ^ 6) * eOverH_HzPerEV / 10 ^ 6 ∧
    lamb1S_sandwich_hi_MHz / lamb1S_sandwich_lo_MHz = 7 / 6 ∧
    (hydrogen_lamb_1s_berkeland1995.value - hydrogen_lamb_1s_berkeland1995.uncertainty) -
      725396 / 100 = 918816 / 1000 ∧
    846297 / 100 -
      (hydrogen_lamb_1s_berkeland1995.value + hydrogen_lamb_1s_berkeland1995.uncertainty) =
      290092 / 1000 ∧
    TestablePrediction.isConsistent (alpha := HydrogenLadderRatioTest) ∧
    TestablePrediction.isConsistent (alpha := Hydrogen1S3SReducedMassTest) ∧
    TestablePrediction.isConsistent (alpha := HydrogenLamb1STest) := by
  refine ⟨by unfold lamb1S_sandwich_hi_MHz lamb1S_sandwich_lo_MHz; ring,
          by unfold lamb1S_sandwich_hi_MHz lamb1S_sandwich_lo_MHz eOverH_HzPerEV; norm_num,
          by norm_num [hydrogen_lamb_1s_berkeland1995],
          by norm_num [hydrogen_lamb_1s_berkeland1995],
          hydrogenLadderRatioTest_consistent,
          hydrogen1S3SReducedMassTest_consistent,
          hydrogenLamb1STest_consistent⟩

theorem ladder_s1002_1s3s_to_1s2s_recoil_ratio_and_positronium_bohr_sum_matches_derived :
    hydrogen_1s_3s_bohr_Hz - hydrogen_1s_3s_reducedMass_Hz =
      (32 / 27 : ℚ) * (rydbergPrediction_1s_2s - rydbergPrediction_1s_2s * reducedMassFactor) ∧
    (1591 * 10 ^ 9 : ℚ) < hydrogen_1s_3s_bohr_Hz - hydrogen_1s_3s_reducedMass_Hz ∧
    hydrogen_1s_3s_bohr_Hz - hydrogen_1s_3s_reducedMass_Hz < 1592 * 10 ^ 9 ∧
    positroniumPrediction_1s_2s + rydbergPrediction_1s_2s = 3 * positroniumPrediction_1s_2s ∧
    positroniumPrediction_1s_2s + rydbergPrediction_1s_2s =
      (9 / 8 : ℚ) * rydbergFrequency.value ∧
    TestablePrediction.isConsistent (alpha := Hydrogen1S3SReducedMassTest) ∧
    TestablePrediction.isConsistent (alpha := PositroniumBohrTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_,
          hydrogen1S3SReducedMassTest_consistent,
          positroniumBohrTest_consistent⟩
  · unfold hydrogen_1s_3s_bohr_Hz hydrogen_1s_3s_reducedMass_Hz rydbergPrediction_1s_2s
      rydbergTransition
    norm_num
    ring
  · unfold hydrogen_1s_3s_bohr_Hz hydrogen_1s_3s_reducedMass_Hz reducedMassFactor rydbergTransition
    norm_num [rydbergFrequency, proton_mass_mev, electron_mass_mev]
  · unfold hydrogen_1s_3s_bohr_Hz hydrogen_1s_3s_reducedMass_Hz reducedMassFactor rydbergTransition
    norm_num [rydbergFrequency, proton_mass_mev, electron_mass_mev]
  · unfold positroniumPrediction_1s_2s rydbergPrediction_1s_2s rydbergTransition
    norm_num
    ring
  · unfold positroniumPrediction_1s_2s rydbergPrediction_1s_2s rydbergTransition
    norm_num
    ring

theorem ladder_s1002_muonium_vs_hydrogen_recoil_ratio_and_lamb_sandwich_midpoint_matches_derived :
    (995186 / 10 ^ 6 : ℚ) < muoniumPrediction_1s_2s / rydbergPrediction_1s_2s ∧
    muoniumPrediction_1s_2s / rydbergPrediction_1s_2s < 995187 / 10 ^ 6 ∧
    8 * (rydbergPrediction_1s_2s - reducedMassPrediction_1s_2s) <
      rydbergPrediction_1s_2s - muoniumPrediction_1s_2s ∧
    rydbergPrediction_1s_2s - muoniumPrediction_1s_2s <
      9 * (rydbergPrediction_1s_2s - reducedMassPrediction_1s_2s) ∧
    (lamb1S_sandwich_lo_MHz + lamb1S_sandwich_hi_MHz) / 2 =
      (13 / 12 : ℚ) * lamb1S_sandwich_lo_MHz ∧
    TestablePrediction.isConsistent (alpha := MuoniumReducedMassTest) ∧
    TestablePrediction.isConsistent (alpha := HydrogenLamb1STest) ∧
    TestablePrediction.isConsistent (alpha := HydrogenLadderRatioTest) := by
  refine ⟨?_, ?_, ?_, ?_,
          by unfold lamb1S_sandwich_lo_MHz lamb1S_sandwich_hi_MHz; ring,
          muoniumReducedMassTest_consistent,
          hydrogenLamb1STest_consistent,
          hydrogenLadderRatioTest_consistent⟩
  · unfold muoniumPrediction_1s_2s rydbergPrediction_1s_2s muoniumReducedMassFactor
    norm_num [rydbergFrequency, muon_mass_mev, electron_mass_mev]
  · unfold muoniumPrediction_1s_2s rydbergPrediction_1s_2s muoniumReducedMassFactor
    norm_num [rydbergFrequency, muon_mass_mev, electron_mass_mev]
  · unfold muoniumPrediction_1s_2s reducedMassPrediction_1s_2s rydbergPrediction_1s_2s
      muoniumReducedMassFactor
    norm_num [rydbergFrequency, muon_mass_mev, electron_mass_mev, proton_electron_mass_ratio]
  · unfold muoniumPrediction_1s_2s reducedMassPrediction_1s_2s rydbergPrediction_1s_2s
      muoniumReducedMassFactor
    norm_num [rydbergFrequency, muon_mass_mev, electron_mass_mev, proton_electron_mass_ratio]

theorem ladder_s1006_1s3s_bohr_excess_and_positronium_1s3s_scaling_matches_derived :
    hydrogen_1s_3s_bohr_Hz - rydbergPrediction_1s_2s =
      (5 / 36 : ℚ) * rydbergFrequency.value ∧
    hydrogen_1s_3s_bohr_Hz - rydbergPrediction_1s_2s =
      (10 / 27 : ℚ) * positroniumPrediction_1s_2s ∧
    hydrogen_1s_3s_bohr_Hz / positroniumPrediction_1s_2s = 64 / 27 ∧
    hydrogen_1s_3s_bohr_Hz - rydbergPrediction_1s_2s = 4112302450313500 / 9 ∧
    TestablePrediction.isConsistent (alpha := Hydrogen1S3SReducedMassTest) ∧
    TestablePrediction.isConsistent (alpha := PositroniumBohrTest) := by
  refine ⟨?_, ?_, ?_, ?_,
          hydrogen1S3SReducedMassTest_consistent,
          positroniumBohrTest_consistent⟩
  · unfold hydrogen_1s_3s_bohr_Hz rydbergPrediction_1s_2s rydbergTransition
    norm_num
    ring
  · unfold hydrogen_1s_3s_bohr_Hz rydbergPrediction_1s_2s positroniumPrediction_1s_2s
      rydbergTransition
    norm_num
    ring
  · unfold hydrogen_1s_3s_bohr_Hz positroniumPrediction_1s_2s rydbergTransition
    norm_num [rydbergFrequency]
  · unfold hydrogen_1s_3s_bohr_Hz rydbergPrediction_1s_2s rydbergTransition
    norm_num [rydbergFrequency]

theorem ladder_s1006_lamb_sandwich_corner_ratio_and_muonium_positronium_gap_matches_derived :
    (lamb1S_sandwich_hi_MHz - lamb1S_sandwich_lo_MHz) /
      (lamb1S_sandwich_hi_MHz + lamb1S_sandwich_lo_MHz) = 1 / 13 ∧
    ((hydrogen_lamb_1s_berkeland1995.value - hydrogen_lamb_1s_berkeland1995.uncertainty) -
      725396 / 100) +
      (846297 / 100 -
        (hydrogen_lamb_1s_berkeland1995.value + hydrogen_lamb_1s_berkeland1995.uncertainty)) =
      1208908 / 1000 ∧
    muonium_1s_2s_meyer2000.value - positronium_1s_2s_fee1993.value = 1221921724600000 ∧
    TestablePrediction.isConsistent (alpha := MuoniumReducedMassTest) ∧
    TestablePrediction.isConsistent (alpha := HydrogenLamb1STest) ∧
    TestablePrediction.isConsistent (alpha := HydrogenLadderRatioTest) := by
  refine ⟨by unfold lamb1S_sandwich_hi_MHz lamb1S_sandwich_lo_MHz eOverH_HzPerEV; norm_num,
          by norm_num [hydrogen_lamb_1s_berkeland1995],
          by norm_num [muonium_1s_2s_meyer2000, positronium_1s_2s_fee1993],
          muoniumReducedMassTest_consistent,
          hydrogenLamb1STest_consistent,
          hydrogenLadderRatioTest_consistent⟩

theorem ladder_s1010_bohr_ps_sum_matches_derived :
    hydrogen_1s_3s_bohr_Hz + positroniumPrediction_1s_2s =
      (91 / 72 : ℚ) * rydbergFrequency.value ∧
    hydrogen_1s_3s_bohr_Hz - positroniumPrediction_1s_2s =
      (37 / 72 : ℚ) * rydbergFrequency.value ∧
    (hydrogen_1s_3s_bohr_Hz - positroniumPrediction_1s_2s) /
      (hydrogen_1s_3s_bohr_Hz + positroniumPrediction_1s_2s) = 37 / 91 ∧
    TestablePrediction.isConsistent (alpha := Hydrogen1S3SReducedMassTest) ∧
    TestablePrediction.isConsistent (alpha := PositroniumBohrTest) := by
  refine ⟨?_, ?_, ?_,
          hydrogen1S3SReducedMassTest_consistent,
          positroniumBohrTest_consistent⟩
  · unfold hydrogen_1s_3s_bohr_Hz positroniumPrediction_1s_2s rydbergTransition
    norm_num
    ring
  · unfold hydrogen_1s_3s_bohr_Hz positroniumPrediction_1s_2s rydbergTransition
    norm_num
    ring
  · unfold hydrogen_1s_3s_bohr_Hz positroniumPrediction_1s_2s rydbergTransition
    norm_num [rydbergFrequency]

theorem ladder_s1010_lamb_margins_matches_derived :
    (lamb1S_sandwich_hi_MHz + lamb1S_sandwich_lo_MHz) /
      (lamb1S_sandwich_hi_MHz - lamb1S_sandwich_lo_MHz) = 13 ∧
    ((hydrogen_lamb_1s_berkeland1995.value - hydrogen_lamb_1s_berkeland1995.uncertainty) -
      725396 / 100) -
      (846297 / 100 -
        (hydrogen_lamb_1s_berkeland1995.value + hydrogen_lamb_1s_berkeland1995.uncertainty)) =
      157181 / 250 ∧
    muonium_1s_2s_meyer2000.value + positronium_1s_2s_fee1993.value = 3689136157400000 ∧
    muonium_1s_2s_meyer2000.uncertainty / positronium_1s_2s_fee1993.uncertainty = 49 / 16 ∧
    TestablePrediction.isConsistent (alpha := MuoniumReducedMassTest) ∧
    TestablePrediction.isConsistent (alpha := HydrogenLamb1STest) ∧
    TestablePrediction.isConsistent (alpha := HydrogenLadderRatioTest) := by
  refine ⟨by unfold lamb1S_sandwich_hi_MHz lamb1S_sandwich_lo_MHz eOverH_HzPerEV; norm_num,
          by norm_num [hydrogen_lamb_1s_berkeland1995],
          by norm_num [muonium_1s_2s_meyer2000, positronium_1s_2s_fee1993],
          by norm_num [muonium_1s_2s_meyer2000, positronium_1s_2s_fee1993],
          muoniumReducedMassTest_consistent,
          hydrogenLamb1STest_consistent,
          hydrogenLadderRatioTest_consistent⟩

example :
    rydbergTransition rydbergFrequency.value 1 3 (by norm_num) (by norm_num) /
      rydbergTransition rydbergFrequency.value 1 2 (by norm_num) (by norm_num) = 32 / 27 :=
   ladder_ratio_1s3s_over_1s2s_matches_derived _ (by simp [rydbergFrequency])

assert_no_sorry hydrogen_like_ladder_dimensions
assert_no_sorry hydrogen_ladder_ratio_is_quotient
assert_no_sorry hydrogen_ladder_ratio_uncertainty_conservative
assert_no_sorry ladder_ratio_1s3s_over_1s2s_matches_derived
assert_no_sorry ladder_ratio_arithmetic
assert_no_sorry ladder_ratio_reduced_mass_cancels
assert_no_sorry ladder_band_lock
assert_no_sorry ladder_rival_band_edges_matches_derived
assert_no_sorry hydrogenLadderRatioTest_consistent
assert_no_sorry ladder_ratio_not_consistent_at_1e6
assert_no_sorry pure_n2_ladder_at_1e6_refuted
assert_no_sorry ladder_ratio_fine_structure_resolved
assert_no_sorry hydrogen_1s_3s_reducedMass_matches_derived
assert_no_sorry hydrogen_1s_3s_band_lock
assert_no_sorry hydrogen_1s_3s_bohr_band_matches_derived
assert_no_sorry hydrogen1S3SReducedMassTest_consistent
assert_no_sorry hydrogen_1s_3s_infiniteMass_bohr_falsified
assert_no_sorry infiniteMass_bohr_theory_refuted_by_1s_3s
assert_no_sorry lamb_1s_band_matches_derived
assert_no_sorry lamb_residual_MHz_in_sandwich_band
assert_no_sorry lamb_1s_residual_brackets
assert_no_sorry hydrogenLamb1STest_consistent
assert_no_sorry lamb_1s_falsifies_dirac
assert_no_sorry dirac_1s_degeneracy_refuted
assert_no_sorry muonium_mass_ratio_bracket
assert_no_sorry muoniumPrediction_1s_2s_matches_derived
assert_no_sorry muonium_band_lock
assert_no_sorry muonium_bohr_band_matches_derived
assert_no_sorry muoniumReducedMassTest_consistent
assert_no_sorry muonium_residual_bracket
assert_no_sorry muonium_infiniteMass_bohr_falsified
assert_no_sorry infiniteMass_bohr_theory_refuted_by_muonium
assert_no_sorry positroniumPrediction_1s_2s_matches_derived
assert_no_sorry positronium_band_edges_matches_derived
assert_no_sorry positroniumBohrTest_consistent
assert_no_sorry positronium_naive_not_consistent_at_3e5
assert_no_sorry bohr_positronium_at_hydrogen_tolerance_refuted
assert_no_sorry positronium_residual_bracket
assert_no_sorry ladder_s998_positronium_to_hydrogen_bohr_ratios_and_muonium_recoil_matches_derived
assert_no_sorry ladder_s998_lamb_sandwich_width_and_four_species_consistency_matches_derived
assert_no_sorry ladder_s1002_1s3s_to_1s2s_recoil_ratio_and_positronium_bohr_sum_matches_derived
assert_no_sorry ladder_s1002_muonium_vs_hydrogen_recoil_ratio_and_lamb_sandwich_midpoint_matches_derived
assert_no_sorry ladder_s1006_1s3s_bohr_excess_and_positronium_1s3s_scaling_matches_derived
assert_no_sorry ladder_s1006_lamb_sandwich_corner_ratio_and_muonium_positronium_gap_matches_derived
assert_no_sorry ladder_s1010_bohr_ps_sum_matches_derived
assert_no_sorry ladder_s1010_lamb_margins_matches_derived

assert_pure_kernel hydrogen_like_ladder_dimensions
assert_pure_kernel hydrogen_ladder_ratio_is_quotient
assert_pure_kernel hydrogen_ladder_ratio_uncertainty_conservative
assert_pure_kernel ladder_ratio_1s3s_over_1s2s_matches_derived
assert_pure_kernel ladder_ratio_arithmetic
assert_pure_kernel ladder_ratio_reduced_mass_cancels
assert_pure_kernel ladder_band_lock
assert_pure_kernel ladder_rival_band_edges_matches_derived
assert_pure_kernel hydrogenLadderRatioTest_consistent
assert_pure_kernel ladder_ratio_not_consistent_at_1e6
assert_pure_kernel pure_n2_ladder_at_1e6_refuted
assert_pure_kernel ladder_ratio_fine_structure_resolved
assert_pure_kernel hydrogen_1s_3s_reducedMass_matches_derived
assert_pure_kernel hydrogen_1s_3s_band_lock
assert_pure_kernel hydrogen_1s_3s_bohr_band_matches_derived
assert_pure_kernel hydrogen1S3SReducedMassTest_consistent
assert_pure_kernel hydrogen_1s_3s_infiniteMass_bohr_falsified
assert_pure_kernel infiniteMass_bohr_theory_refuted_by_1s_3s
assert_pure_kernel lamb_1s_band_matches_derived
assert_pure_kernel lamb_residual_MHz_in_sandwich_band
assert_pure_kernel lamb_1s_residual_brackets
assert_pure_kernel hydrogenLamb1STest_consistent
assert_pure_kernel lamb_1s_falsifies_dirac
assert_pure_kernel dirac_1s_degeneracy_refuted
assert_pure_kernel muonium_mass_ratio_bracket
assert_pure_kernel muoniumPrediction_1s_2s_matches_derived
assert_pure_kernel muonium_band_lock
assert_pure_kernel muonium_bohr_band_matches_derived
assert_pure_kernel muoniumReducedMassTest_consistent
assert_pure_kernel muonium_residual_bracket
assert_pure_kernel muonium_infiniteMass_bohr_falsified
assert_pure_kernel infiniteMass_bohr_theory_refuted_by_muonium
assert_pure_kernel positroniumPrediction_1s_2s_matches_derived
assert_pure_kernel positronium_band_edges_matches_derived
assert_pure_kernel positroniumBohrTest_consistent
assert_pure_kernel positronium_naive_not_consistent_at_3e5
assert_pure_kernel bohr_positronium_at_hydrogen_tolerance_refuted
assert_pure_kernel positronium_residual_bracket
assert_pure_kernel ladder_s998_positronium_to_hydrogen_bohr_ratios_and_muonium_recoil_matches_derived
assert_pure_kernel ladder_s998_lamb_sandwich_width_and_four_species_consistency_matches_derived
assert_pure_kernel ladder_s1002_1s3s_to_1s2s_recoil_ratio_and_positronium_bohr_sum_matches_derived
assert_pure_kernel ladder_s1002_muonium_vs_hydrogen_recoil_ratio_and_lamb_sandwich_midpoint_matches_derived
assert_pure_kernel ladder_s1006_1s3s_bohr_excess_and_positronium_1s3s_scaling_matches_derived
assert_pure_kernel ladder_s1006_lamb_sandwich_corner_ratio_and_muonium_positronium_gap_matches_derived
assert_pure_kernel ladder_s1010_bohr_ps_sum_matches_derived
assert_pure_kernel ladder_s1010_lamb_margins_matches_derived

end PhysProof
