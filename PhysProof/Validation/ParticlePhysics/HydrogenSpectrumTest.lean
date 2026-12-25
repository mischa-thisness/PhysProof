import PhysProof.Validation.TestablePrediction
import PhysProof.Validation.ParticlePhysics.SpectralTest
import PhysProof.Validation.ParticleZooTest
import PhysProof.Computable.HydrogenSpectrum
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Hydrogen Spectrum — Computable Bohr Ladder vs NIST Lines — The computable Bohr ladder of PhysProof/Computable/HydrogenSpectrum.lean meets three real NIST data. -/

set_option linter.style.longLine false
namespace PhysProof

open PhysProof.Computable (rydbergEnergy_eV hydrogenEnergy hydrogenTransition)

def hcOverE_eVnm : ℚ := 662607015 * 299792458 / (1602176634 * 10 ^ 5)

theorem hcOverE_eVnm_bracket :
    (1239841984 : ℚ) / 10 ^ 6 < hcOverE_eVnm ∧ hcOverE_eVnm < (1239841985 : ℚ) / 10 ^ 6 := by
  unfold hcOverE_eVnm
  constructor <;> norm_num

theorem hcOverE_mul_eOverH_eq_c :
    hcOverE_eVnm * eOverH_HzPerEV = 299792458 * 10 ^ 9 := by
  unfold hcOverE_eVnm eOverH_HzPerEV
  norm_num

def rydbergEnergy_codata_eV : ℚ := rydbergFrequency.value / eOverH_HzPerEV

theorem rydbergEnergy_eV_matches_derived :
    (136056931 : ℚ) / 10 ^ 7 < rydbergEnergy_codata_eV ∧
    rydbergEnergy_codata_eV < (136056932 : ℚ) / 10 ^ 7 ∧
    0 < rydbergEnergy_eV - rydbergEnergy_codata_eV ∧
    rydbergEnergy_eV - rydbergEnergy_codata_eV < 1 / 10 ^ 5 := by
  unfold rydbergEnergy_codata_eV eOverH_HzPerEV rydbergEnergy_eV
  simp only [rydbergFrequency]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

def hydrogen_ground_state_energy : TheoryValue where
  quantityName := "Hydrogen ground state energy — Bohr model, derived (not a datum)"
  source := "derived"
  doi := ""
  year := 2026
  value := - 136057 / 10000
  uncertainty := 1 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

def hydrogen_lyman_alpha : TheoryValue where
  quantityName := "Hydrogen Lyman-alpha energy — Bohr model, derived (not a datum)"
  source := "derived"
  doi := ""
  year := 2026
  value := 408171 / 40000
  uncertainty := 1 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

def hydrogen_balmer_alpha : TheoryValue where
  quantityName := "Hydrogen Balmer-alpha energy — Bohr model, derived (not a datum)"
  source := "derived"
  doi := ""
  year := 2026
  value := 136057 / 72000
  uncertainty := 1 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

theorem hydrogen_ground_state_matches_derived :
    hydrogen_ground_state_energy.value = hydrogenEnergy 1 ∧
    hydrogenEnergy 1 = - rydbergEnergy_eV := by
  constructor <;> norm_num [hydrogen_ground_state_energy, hydrogenEnergy, rydbergEnergy_eV]

theorem hydrogen_lyman_alpha_matches_derived :
    hydrogen_lyman_alpha.value = hydrogenTransition 2 1 ∧
    hydrogenTransition 2 1 = 3 / 4 * rydbergEnergy_eV := by
  constructor <;> norm_num [hydrogen_lyman_alpha, hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]

theorem hydrogen_balmer_alpha_matches_derived :
    hydrogen_balmer_alpha.value = hydrogenTransition 3 2 ∧
    hydrogenTransition 3 2 = 5 / 36 * rydbergEnergy_eV := by
  constructor <;> norm_num [hydrogen_balmer_alpha, hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]

def hydrogen_lyman_alpha_nist : Measurement where
  experimentName := "Hydrogen Lyman-alpha (H I n = 2 -> 1, fine structure unresolved) vacuum wavelength"
  source := "Kramida, At. Data Nucl. Data Tables 96, 586-644 (2010); NIST Atomic Spectra Database (SRD 78) H I compilation"
  doi := "10.1016/j.adt.2010.05.001"
  year := 2010
  value := 12156701 / 100000
  uncertainty := 21 / 100000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.length_

def hydrogen_balmer_alpha_nist : Measurement where
  experimentName := "Hydrogen Balmer-alpha (H I n = 3 -> 2, fine structure unresolved) vacuum wavelength"
  source := "Kramida, At. Data Nucl. Data Tables 96, 586-644 (2010); NIST Atomic Spectra Database (SRD 78) H I compilation"
  doi := "10.1016/j.adt.2010.05.001"
  year := 2010
  value := 656460 / 1000
  uncertainty := 3 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.length_

def hydrogen_ionization_nist : Measurement where
  experimentName := "Hydrogen ionization energy (H I 1s ground state)"
  source := "Kramida, At. Data Nucl. Data Tables 96, 586-644 (2010); NIST Atomic Spectra Database (SRD 78) H I compilation"
  doi := "10.1016/j.adt.2010.05.001"
  year := 2010
  value := 13598434599702 / 10 ^ 12
  uncertainty := 12 / 10 ^ 12
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

theorem hydrogen_ground_state_consistent :
    hydrogen_ground_state_energy.interval ⊆ Set.Icc (-1362 / 100) (-1359 / 100) :=
  (TheoryValue.interval_subset_Icc_iff _ _ _).mpr
    ⟨by simp only [hydrogen_ground_state_energy]; push_cast; norm_num,
     by simp only [hydrogen_ground_state_energy]; push_cast; norm_num⟩

theorem hydrogen_lyman_alpha_consistent :
    hydrogen_lyman_alpha.interval ⊆ Set.Icc (1019 / 100) (1022 / 100) :=
  (TheoryValue.interval_subset_Icc_iff _ _ _).mpr
    ⟨by simp only [hydrogen_lyman_alpha]; push_cast; norm_num,
     by simp only [hydrogen_lyman_alpha]; push_cast; norm_num⟩

theorem hydrogen_balmer_alpha_consistent :
    hydrogen_balmer_alpha.interval ⊆ Set.Icc (187 / 100) (190 / 100) :=
  (TheoryValue.interval_subset_Icc_iff _ _ _).mpr
    ⟨by simp only [hydrogen_balmer_alpha]; push_cast; norm_num,
     by simp only [hydrogen_balmer_alpha]; push_cast; norm_num⟩

theorem hydrogen_ground_state_band_contains_nist :
    - hydrogen_ionization_nist.value ∈ Set.Icc (-1362 / 100 : ℚ) (-1359 / 100) := by
  simp only [hydrogen_ionization_nist, Set.mem_Icc]
  constructor <;> norm_num

theorem hydrogen_lyman_alpha_band_contains_nist :
    hcOverE_eVnm / hydrogen_lyman_alpha_nist.value ∈ Set.Icc (1019 / 100 : ℚ) (1022 / 100) := by
  simp only [hydrogen_lyman_alpha_nist, hcOverE_eVnm, Set.mem_Icc]
  constructor <;> norm_num

theorem hydrogen_balmer_alpha_band_contains_nist :
    hcOverE_eVnm / hydrogen_balmer_alpha_nist.value ∈ Set.Icc (187 / 100 : ℚ) (190 / 100) := by
  simp only [hydrogen_balmer_alpha_nist, hcOverE_eVnm, Set.mem_Icc]
  constructor <;> norm_num

def reducedMassFactor : ℚ :=
  proton_mass_mev.value / (proton_mass_mev.value + electron_mass_mev.value)

theorem reducedMassFactor_bracket :
    (99945 : ℚ) / 100000 < reducedMassFactor ∧ reducedMassFactor < (99946 : ℚ) / 100000 := by
  unfold reducedMassFactor
  simp only [proton_mass_mev, electron_mass_mev]
  constructor <;> norm_num

def bohrTolerance : ℚ := 3 / 10 ^ 5

def lymanAlpha_bohr_nm : ℚ := hcOverE_eVnm / hydrogenTransition 2 1
def lymanAlpha_reducedMass_nm : ℚ := hcOverE_eVnm / (hydrogenTransition 2 1 * reducedMassFactor)
def balmerAlpha_bohr_nm : ℚ := hcOverE_eVnm / hydrogenTransition 3 2
def balmerAlpha_reducedMass_nm : ℚ := hcOverE_eVnm / (hydrogenTransition 3 2 * reducedMassFactor)
def ionization_reducedMass_eV : ℚ := rydbergEnergy_eV * reducedMassFactor

theorem lymanAlpha_reducedMass_band_lock :
    lymanAlpha_reducedMass_nm * (1 - bohrTolerance) < 12156474 / 100000 ∧
    (12157203 : ℚ) / 100000 < lymanAlpha_reducedMass_nm * (1 + bohrTolerance) ∧
    (12156474 : ℚ) / 100000 < lymanAlpha_reducedMass_nm ∧
    lymanAlpha_reducedMass_nm < 12157203 / 100000 := by
  unfold lymanAlpha_reducedMass_nm hcOverE_eVnm reducedMassFactor bohrTolerance
  simp only [proton_mass_mev, electron_mass_mev]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]

theorem lymanAlpha_bohr_band_lock :
    lymanAlpha_bohr_nm * (1 - bohrTolerance) < 12149857 / 100000 ∧
    (12150585 : ℚ) / 100000 < lymanAlpha_bohr_nm * (1 + bohrTolerance) ∧
    (12149857 : ℚ) / 100000 < lymanAlpha_bohr_nm ∧
    lymanAlpha_bohr_nm < 12150585 / 100000 := by
  unfold lymanAlpha_bohr_nm hcOverE_eVnm bohrTolerance
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]

theorem balmerAlpha_reducedMass_band_lock :
    balmerAlpha_reducedMass_nm * (1 - bohrTolerance) < 6564496 / 10000 ∧
    (6564889 : ℚ) / 10000 < balmerAlpha_reducedMass_nm * (1 + bohrTolerance) ∧
    (6564496 : ℚ) / 10000 < balmerAlpha_reducedMass_nm ∧
    balmerAlpha_reducedMass_nm < 6564889 / 10000 := by
  unfold balmerAlpha_reducedMass_nm hcOverE_eVnm reducedMassFactor bohrTolerance
  simp only [proton_mass_mev, electron_mass_mev]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]

theorem balmerAlpha_bohr_band_lock :
    balmerAlpha_bohr_nm * (1 - bohrTolerance) < 6560923 / 10000 ∧
    (6561316 : ℚ) / 10000 < balmerAlpha_bohr_nm * (1 + bohrTolerance) ∧
    (6560923 : ℚ) / 10000 < balmerAlpha_bohr_nm ∧
    balmerAlpha_bohr_nm < 6561316 / 10000 := by
  unfold balmerAlpha_bohr_nm hcOverE_eVnm bohrTolerance
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]

theorem ionization_reducedMass_band_lock :
    ionization_reducedMass_eV * (1 - bohrTolerance) < 13597887 / 10 ^ 6 ∧
    (13598702 : ℚ) / 10 ^ 6 < ionization_reducedMass_eV * (1 + bohrTolerance) ∧
    (13597887 : ℚ) / 10 ^ 6 < ionization_reducedMass_eV ∧
    ionization_reducedMass_eV < 13598702 / 10 ^ 6 := by
  unfold ionization_reducedMass_eV reducedMassFactor bohrTolerance rydbergEnergy_eV
  simp only [proton_mass_mev, electron_mass_mev]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem ionization_bohr_band_lock :
    rydbergEnergy_eV * (1 - bohrTolerance) < 13605292 / 10 ^ 6 ∧
    (13606108 : ℚ) / 10 ^ 6 < rydbergEnergy_eV * (1 + bohrTolerance) ∧
    (13605292 : ℚ) / 10 ^ 6 < rydbergEnergy_eV ∧
    rydbergEnergy_eV < 13606108 / 10 ^ 6 := by
  unfold bohrTolerance rydbergEnergy_eV
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

inductive LymanAlphaReducedMassTest : Type
inductive BalmerAlphaReducedMassTest : Type
inductive HydrogenIonizationReducedMassTest : Type

noncomputable instance : TestablePrediction LymanAlphaReducedMassTest where
  theoreticalBound := Set.Icc (12156474 / 100000) (12157203 / 100000)
  measurement := hydrogen_lyman_alpha_nist

noncomputable instance : TestablePrediction BalmerAlphaReducedMassTest where
  theoreticalBound := Set.Icc (6564496 / 10000) (6564889 / 10000)
  measurement := hydrogen_balmer_alpha_nist

noncomputable instance : TestablePrediction HydrogenIonizationReducedMassTest where
  theoreticalBound := Set.Icc (13597887 / 10 ^ 6) (13598702 / 10 ^ 6)
  measurement := hydrogen_ionization_nist

theorem lymanAlphaReducedMassTest_consistent :
    TestablePrediction.isConsistent (alpha := LymanAlphaReducedMassTest) := by
  change hydrogen_lyman_alpha_nist.consistentWith (Set.Icc (12156474 / 100000) (12157203 / 100000))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [hydrogen_lyman_alpha_nist] <;> norm_num

theorem balmerAlphaReducedMassTest_consistent :
    TestablePrediction.isConsistent (alpha := BalmerAlphaReducedMassTest) := by
  change hydrogen_balmer_alpha_nist.consistentWith (Set.Icc (6564496 / 10000) (6564889 / 10000))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [hydrogen_balmer_alpha_nist] <;> norm_num

theorem hydrogenIonizationReducedMassTest_consistent :
    TestablePrediction.isConsistent (alpha := HydrogenIonizationReducedMassTest) := by
  change hydrogen_ionization_nist.consistentWith (Set.Icc (13597887 / 10 ^ 6) (13598702 / 10 ^ 6))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [hydrogen_ionization_nist] <;> norm_num

theorem lymanAlpha_infiniteMass_bohr_falsified :
    ¬ hydrogen_lyman_alpha_nist.consistentWith (Set.Icc (12149857 / 100000) (12150585 / 100000)) := by
  intro hc
  have h := (Measurement.consistentWith_Icc_iff _ _ _).mp hc
  simp only [hydrogen_lyman_alpha_nist] at h
  norm_num at h

theorem balmerAlpha_infiniteMass_bohr_falsified :
    ¬ hydrogen_balmer_alpha_nist.consistentWith (Set.Icc (6560923 / 10000) (6561316 / 10000)) := by
  intro hc
  have h := (Measurement.consistentWith_Icc_iff _ _ _).mp hc
  simp only [hydrogen_balmer_alpha_nist] at h
  norm_num at h

theorem ionization_infiniteMass_bohr_falsified :
    ¬ hydrogen_ionization_nist.consistentWith (Set.Icc (13605292 / 10 ^ 6) (13606108 / 10 ^ 6)) := by
  intro hc
  have h := (Measurement.consistentWith_Icc_iff _ _ _).mp hc
  simp only [hydrogen_ionization_nist] at h
  norm_num at h

theorem infiniteMass_bohr_theory_refuted_by_lymanAlpha (T : Prop)
    (hT : T → hydrogen_lyman_alpha_nist.consistentWith
      (Set.Icc (12149857 / 100000) (12150585 / 100000))) : ¬ T :=
  Measurement.falsifies hT lymanAlpha_infiniteMass_bohr_falsified

def ionization_reducedMass_codata_eV : ℚ := rydbergEnergy_codata_eV * reducedMassFactor

def ionization_dirac_codata_eV : ℚ :=
  ionization_reducedMass_codata_eV * (1 + 1 / (4 * alpha_inverse_codata2022.value ^ 2))

theorem hydrogen_ionization_dirac_sandwich :
    ionization_reducedMass_codata_eV < hydrogen_ionization_nist.value ∧
    hydrogen_ionization_nist.value < ionization_dirac_codata_eV ∧
    (1 : ℚ) / 10 ^ 4 < hydrogen_ionization_nist.value - ionization_reducedMass_codata_eV ∧
    hydrogen_ionization_nist.value - ionization_reducedMass_codata_eV < 2 / 10 ^ 4 ∧
    (3 : ℚ) / 10 ^ 5 < ionization_dirac_codata_eV - hydrogen_ionization_nist.value ∧
    ionization_dirac_codata_eV - hydrogen_ionization_nist.value < 35 / 10 ^ 6 := by
  unfold ionization_dirac_codata_eV ionization_reducedMass_codata_eV rydbergEnergy_codata_eV
    reducedMassFactor eOverH_HzPerEV
  simp only [hydrogen_ionization_nist, rydbergFrequency, alpha_inverse_codata2022,
    proton_mass_mev, electron_mass_mev]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

theorem hspec_w9_reduced_mass_wavelength_ratio_and_ritz_matches_derived :
    hydrogenTransition 3 1 = hydrogenTransition 3 2 + hydrogenTransition 2 1 ∧
    hydrogenTransition 3 1 = 8 / 9 * rydbergEnergy_eV ∧
    balmerAlpha_reducedMass_nm / lymanAlpha_reducedMass_nm = 27 / 5 ∧
    balmerAlpha_bohr_nm / lymanAlpha_bohr_nm = 27 / 5 ∧
    0 < (27 / 5 : ℚ) - hydrogen_balmer_alpha_nist.value / hydrogen_lyman_alpha_nist.value ∧
    (27 / 5 : ℚ) - hydrogen_balmer_alpha_nist.value / hydrogen_lyman_alpha_nist.value <
      2 / 10 ^ 5 ∧
    TestablePrediction.isConsistent (alpha := LymanAlphaReducedMassTest) ∧
    TestablePrediction.isConsistent (alpha := BalmerAlphaReducedMassTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    lymanAlphaReducedMassTest_consistent, balmerAlphaReducedMassTest_consistent⟩
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · unfold balmerAlpha_reducedMass_nm lymanAlpha_reducedMass_nm hcOverE_eVnm reducedMassFactor
    simp only [proton_mass_mev, electron_mass_mev]
    norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · unfold balmerAlpha_bohr_nm lymanAlpha_bohr_nm hcOverE_eVnm
    norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · simp only [hydrogen_balmer_alpha_nist, hydrogen_lyman_alpha_nist]
    norm_num
  · simp only [hydrogen_balmer_alpha_nist, hydrogen_lyman_alpha_nist]
    norm_num

theorem hspec_w9_ionization_dirac_ladder_and_reduced_mass_matches_derived :
    lymanAlpha_bohr_nm = lymanAlpha_reducedMass_nm * reducedMassFactor ∧
    balmerAlpha_bohr_nm = balmerAlpha_reducedMass_nm * reducedMassFactor ∧
    ionization_reducedMass_codata_eV < hydrogen_ionization_nist.value ∧
    hydrogen_ionization_nist.value < ionization_dirac_codata_eV ∧
    ionization_dirac_codata_eV < rydbergEnergy_codata_eV ∧
    rydbergEnergy_codata_eV < rydbergEnergy_eV ∧
    TestablePrediction.isConsistent (alpha := HydrogenIonizationReducedMassTest) ∧
    ¬ hydrogen_ionization_nist.consistentWith (Set.Icc (13605292 / 10 ^ 6) (13606108 / 10 ^ 6)) := by
  refine ⟨?_, ?_, hydrogen_ionization_dirac_sandwich.1,
    hydrogen_ionization_dirac_sandwich.2.1, ?_, ?_,
    hydrogenIonizationReducedMassTest_consistent,
    ionization_infiniteMass_bohr_falsified⟩
  · unfold lymanAlpha_bohr_nm lymanAlpha_reducedMass_nm hcOverE_eVnm reducedMassFactor
    simp only [proton_mass_mev, electron_mass_mev]
    norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · unfold balmerAlpha_bohr_nm balmerAlpha_reducedMass_nm hcOverE_eVnm reducedMassFactor
    simp only [proton_mass_mev, electron_mass_mev]
    norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · unfold ionization_dirac_codata_eV ionization_reducedMass_codata_eV rydbergEnergy_codata_eV
      reducedMassFactor eOverH_HzPerEV
    simp only [rydbergFrequency, alpha_inverse_codata2022, proton_mass_mev, electron_mass_mev]
    norm_num
  · unfold rydbergEnergy_codata_eV eOverH_HzPerEV rydbergEnergy_eV
    simp only [rydbergFrequency]
    norm_num

theorem hspec_w14_reduced_mass_wavelength_shifts_matches_derived :
    1 - reducedMassFactor =
      electron_mass_mev.value / (proton_mass_mev.value + electron_mass_mev.value) ∧
    (66 / 1000 : ℚ) < lymanAlpha_reducedMass_nm - lymanAlpha_bohr_nm ∧
    lymanAlpha_reducedMass_nm - lymanAlpha_bohr_nm < 67 / 1000 ∧
    (357 / 1000 : ℚ) < balmerAlpha_reducedMass_nm - balmerAlpha_bohr_nm ∧
    balmerAlpha_reducedMass_nm - balmerAlpha_bohr_nm < 358 / 1000 ∧
    (balmerAlpha_reducedMass_nm - balmerAlpha_bohr_nm) /
      (lymanAlpha_reducedMass_nm - lymanAlpha_bohr_nm) = 27 / 5 ∧
    TestablePrediction.isConsistent (alpha := LymanAlphaReducedMassTest) ∧
    TestablePrediction.isConsistent (alpha := BalmerAlphaReducedMassTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    lymanAlphaReducedMassTest_consistent, balmerAlphaReducedMassTest_consistent⟩
  · unfold reducedMassFactor
    simp only [proton_mass_mev, electron_mass_mev]
    norm_num
  · unfold lymanAlpha_reducedMass_nm lymanAlpha_bohr_nm hcOverE_eVnm reducedMassFactor
    simp only [proton_mass_mev, electron_mass_mev]
    norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · unfold lymanAlpha_reducedMass_nm lymanAlpha_bohr_nm hcOverE_eVnm reducedMassFactor
    simp only [proton_mass_mev, electron_mass_mev]
    norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · unfold balmerAlpha_reducedMass_nm balmerAlpha_bohr_nm hcOverE_eVnm reducedMassFactor
    simp only [proton_mass_mev, electron_mass_mev]
    norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · unfold balmerAlpha_reducedMass_nm balmerAlpha_bohr_nm hcOverE_eVnm reducedMassFactor
    simp only [proton_mass_mev, electron_mass_mev]
    norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · unfold balmerAlpha_reducedMass_nm balmerAlpha_bohr_nm lymanAlpha_reducedMass_nm
      lymanAlpha_bohr_nm hcOverE_eVnm reducedMassFactor
    simp only [proton_mass_mev, electron_mass_mev]
    norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]

theorem hspec_w14_bohr_level_ratios_and_dirac_shift_matches_derived :
    hydrogenEnergy 1 / hydrogenEnergy 2 = 4 ∧
    hydrogenEnergy 1 / hydrogenEnergy 3 = 9 ∧
    hydrogenTransition 2 1 / hydrogenTransition 3 2 = 27 / 5 ∧
    (ionization_dirac_codata_eV - ionization_reducedMass_codata_eV) /
      ionization_reducedMass_codata_eV =
      1 / (4 * alpha_inverse_codata2022.value ^ 2) ∧
    (18 : ℚ) / 10 ^ 5 < ionization_dirac_codata_eV - ionization_reducedMass_codata_eV ∧
    ionization_dirac_codata_eV - ionization_reducedMass_codata_eV < 19 / 10 ^ 5 ∧
    TestablePrediction.isConsistent (alpha := HydrogenIonizationReducedMassTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hydrogenIonizationReducedMassTest_consistent⟩
  · norm_num [hydrogenEnergy, rydbergEnergy_eV]
  · norm_num [hydrogenEnergy, rydbergEnergy_eV]
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · unfold ionization_dirac_codata_eV ionization_reducedMass_codata_eV rydbergEnergy_codata_eV
      reducedMassFactor eOverH_HzPerEV
    simp only [rydbergFrequency, alpha_inverse_codata2022, proton_mass_mev, electron_mass_mev]
    norm_num
  · unfold ionization_dirac_codata_eV ionization_reducedMass_codata_eV rydbergEnergy_codata_eV
      reducedMassFactor eOverH_HzPerEV
    simp only [rydbergFrequency, alpha_inverse_codata2022, proton_mass_mev, electron_mass_mev]
    norm_num
  · unfold ionization_dirac_codata_eV ionization_reducedMass_codata_eV rydbergEnergy_codata_eV
      reducedMassFactor eOverH_HzPerEV
    simp only [rydbergFrequency, alpha_inverse_codata2022, proton_mass_mev, electron_mass_mev]
    norm_num

theorem hspec_w18_paschen_cascade_and_lyman_gamma_ratios_matches_derived :
    hydrogenEnergy 1 / hydrogenEnergy 4 = 16 ∧
    hydrogenTransition 2 1 + hydrogenTransition 3 2 + hydrogenTransition 4 3 =
      hydrogenTransition 4 1 ∧
    hydrogenTransition 4 1 / hydrogenTransition 2 1 = 5 / 4 ∧
    hydrogenTransition 3 1 / hydrogenTransition 2 1 = 32 / 27 ∧
    (127 / 10 : ℚ) < hydrogenTransition 4 1 ∧
    hydrogenTransition 4 1 < 128 / 10 ∧
    TestablePrediction.isConsistent (alpha := LymanAlphaReducedMassTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, lymanAlphaReducedMassTest_consistent⟩
  · norm_num [hydrogenEnergy, rydbergEnergy_eV]
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]

theorem hspec_w18_ionization_recoil_shift_and_codata_agreement_matches_derived :
    rydbergEnergy_eV - ionization_reducedMass_eV =
      rydbergEnergy_eV * (1 - reducedMassFactor) ∧
    (74 / 10000 : ℚ) < rydbergEnergy_eV - ionization_reducedMass_eV ∧
    rydbergEnergy_eV - ionization_reducedMass_eV < 75 / 10000 ∧
    (6 / 10 ^ 6 : ℚ) < ionization_reducedMass_eV - ionization_reducedMass_codata_eV ∧
    ionization_reducedMass_eV - ionization_reducedMass_codata_eV < 7 / 10 ^ 6 ∧
    TestablePrediction.isConsistent (alpha := HydrogenIonizationReducedMassTest) := by
  refine ⟨by unfold ionization_reducedMass_eV; ring, ?_, ?_, ?_, ?_,
    hydrogenIonizationReducedMassTest_consistent⟩
  · unfold ionization_reducedMass_eV rydbergEnergy_eV reducedMassFactor
    simp only [proton_mass_mev, electron_mass_mev]
    norm_num
  · unfold ionization_reducedMass_eV rydbergEnergy_eV reducedMassFactor
    simp only [proton_mass_mev, electron_mass_mev]
    norm_num
  · unfold ionization_reducedMass_codata_eV ionization_reducedMass_eV
      rydbergEnergy_codata_eV rydbergEnergy_eV reducedMassFactor eOverH_HzPerEV
    simp only [rydbergFrequency, proton_mass_mev, electron_mass_mev]
    norm_num
  · unfold ionization_reducedMass_codata_eV ionization_reducedMass_eV
      rydbergEnergy_codata_eV rydbergEnergy_eV reducedMassFactor eOverH_HzPerEV
    simp only [rydbergFrequency, proton_mass_mev, electron_mass_mev]
    norm_num

theorem hspec_w22_balmer_beta_and_paschen_alpha_cascade_ratios_matches_derived :
    hydrogenTransition 3 2 + hydrogenTransition 4 3 = hydrogenTransition 4 2 ∧
    hydrogenTransition 4 2 / hydrogenTransition 3 2 = 27 / 20 ∧
    hydrogenTransition 3 2 / hydrogenTransition 4 3 = 20 / 7 ∧
    (255 / 100 : ℚ) < hydrogenTransition 4 2 ∧
    hydrogenTransition 4 2 < 256 / 100 ∧
    (66 / 100 : ℚ) < hydrogenTransition 4 3 ∧
    hydrogenTransition 4 3 < 67 / 100 ∧
    TestablePrediction.isConsistent (alpha := BalmerAlphaReducedMassTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, balmerAlphaReducedMassTest_consistent⟩
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]

theorem hspec_w22_nist_lyman_balmer_residuals_and_recoil_ratio_matches_derived :
    (balmerAlpha_reducedMass_nm - balmerAlpha_bohr_nm) /
      (lymanAlpha_reducedMass_nm - lymanAlpha_bohr_nm) = 27 / 5 ∧
    (13 / 10000 : ℚ) < lymanAlpha_reducedMass_nm - hydrogen_lyman_alpha_nist.value ∧
    lymanAlpha_reducedMass_nm - hydrogen_lyman_alpha_nist.value < 14 / 10000 ∧
    (9 / 1000 : ℚ) < balmerAlpha_reducedMass_nm - hydrogen_balmer_alpha_nist.value ∧
    balmerAlpha_reducedMass_nm - hydrogen_balmer_alpha_nist.value < 10 / 1000 ∧
    TestablePrediction.isConsistent (alpha := LymanAlphaReducedMassTest) ∧
    TestablePrediction.isConsistent (alpha := BalmerAlphaReducedMassTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_,
    lymanAlphaReducedMassTest_consistent,
    balmerAlphaReducedMassTest_consistent⟩
  · unfold balmerAlpha_reducedMass_nm balmerAlpha_bohr_nm
      lymanAlpha_reducedMass_nm lymanAlpha_bohr_nm hcOverE_eVnm reducedMassFactor
    simp only [proton_mass_mev, electron_mass_mev]
    norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · unfold lymanAlpha_reducedMass_nm hcOverE_eVnm reducedMassFactor
    simp only [hydrogen_lyman_alpha_nist, proton_mass_mev, electron_mass_mev]
    norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · unfold lymanAlpha_reducedMass_nm hcOverE_eVnm reducedMassFactor
    simp only [hydrogen_lyman_alpha_nist, proton_mass_mev, electron_mass_mev]
    norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · unfold balmerAlpha_reducedMass_nm hcOverE_eVnm reducedMassFactor
    simp only [hydrogen_balmer_alpha_nist, proton_mass_mev, electron_mass_mev]
    norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · unfold balmerAlpha_reducedMass_nm hcOverE_eVnm reducedMassFactor
    simp only [hydrogen_balmer_alpha_nist, proton_mass_mev, electron_mass_mev]
    norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]

theorem hspec_w26_brackett_cascade_and_balmer_gamma_ratios_matches_derived :
    hydrogenEnergy 1 / hydrogenEnergy 5 = 25 ∧
    hydrogenTransition 2 1 + hydrogenTransition 3 2 +
      hydrogenTransition 4 3 + hydrogenTransition 5 4 =
      hydrogenTransition 5 1 ∧
    hydrogenTransition 5 1 / hydrogenTransition 2 1 = 32 / 25 ∧
    hydrogenTransition 5 2 / hydrogenTransition 3 2 = 189 / 125 ∧
    (1306 / 100 : ℚ) < hydrogenTransition 5 1 ∧
    hydrogenTransition 5 1 < 1307 / 100 ∧
    (285 / 100 : ℚ) < hydrogenTransition 5 2 ∧
    hydrogenTransition 5 2 < 286 / 100 ∧
    TestablePrediction.isConsistent (alpha := LymanAlphaReducedMassTest) ∧
    TestablePrediction.isConsistent (alpha := BalmerAlphaReducedMassTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    lymanAlphaReducedMassTest_consistent,
    balmerAlphaReducedMassTest_consistent⟩
  · norm_num [hydrogenEnergy, rydbergEnergy_eV]
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]

theorem hspec_w26_ionization_sandwich_split_and_dirac_recoil_cancel_matches_derived :
    ionization_dirac_codata_eV - ionization_reducedMass_codata_eV =
      (ionization_dirac_codata_eV - hydrogen_ionization_nist.value) +
        (hydrogen_ionization_nist.value - ionization_reducedMass_codata_eV) ∧
    rydbergEnergy_codata_eV - ionization_dirac_codata_eV =
      (rydbergEnergy_codata_eV - ionization_reducedMass_codata_eV) -
        (ionization_dirac_codata_eV - ionization_reducedMass_codata_eV) ∧
    (72 / 10000 : ℚ) < rydbergEnergy_codata_eV - ionization_dirac_codata_eV ∧
    rydbergEnergy_codata_eV - ionization_dirac_codata_eV < 73 / 10000 ∧
    (725 / 100000 : ℚ) < rydbergEnergy_codata_eV - hydrogen_ionization_nist.value ∧
    rydbergEnergy_codata_eV - hydrogen_ionization_nist.value < 726 / 100000 ∧
    TestablePrediction.isConsistent (alpha := HydrogenIonizationReducedMassTest) := by
  refine ⟨by ring, by ring, ?_, ?_, ?_, ?_, hydrogenIonizationReducedMassTest_consistent⟩
  · unfold ionization_dirac_codata_eV ionization_reducedMass_codata_eV rydbergEnergy_codata_eV
      reducedMassFactor eOverH_HzPerEV
    simp only [rydbergFrequency, alpha_inverse_codata2022, proton_mass_mev, electron_mass_mev]
    norm_num
  · unfold ionization_dirac_codata_eV ionization_reducedMass_codata_eV rydbergEnergy_codata_eV
      reducedMassFactor eOverH_HzPerEV
    simp only [rydbergFrequency, alpha_inverse_codata2022, proton_mass_mev, electron_mass_mev]
    norm_num
  · unfold rydbergEnergy_codata_eV eOverH_HzPerEV
    simp only [rydbergFrequency, hydrogen_ionization_nist]
    norm_num
  · unfold rydbergEnergy_codata_eV eOverH_HzPerEV
    simp only [rydbergFrequency, hydrogen_ionization_nist]
    norm_num

theorem hspec_w30_pfund_cascade_and_balmer_delta_ratios_matches_derived :
    hydrogenEnergy 1 / hydrogenEnergy 6 = 36 ∧
    hydrogenTransition 2 1 + hydrogenTransition 3 2 + hydrogenTransition 4 3 +
      hydrogenTransition 5 4 + hydrogenTransition 6 5 =
      hydrogenTransition 6 1 ∧
    hydrogenTransition 6 1 / hydrogenTransition 2 1 = 35 / 27 ∧
    hydrogenTransition 6 2 / hydrogenTransition 3 2 = 8 / 5 ∧
    hydrogenTransition 6 3 / hydrogenTransition 4 3 = 12 / 7 ∧
    (1322 / 100 : ℚ) < hydrogenTransition 6 1 ∧
    hydrogenTransition 6 1 < 1323 / 100 ∧
    (302 / 100 : ℚ) < hydrogenTransition 6 2 ∧
    hydrogenTransition 6 2 < 303 / 100 ∧
    TestablePrediction.isConsistent (alpha := LymanAlphaReducedMassTest) ∧
    TestablePrediction.isConsistent (alpha := BalmerAlphaReducedMassTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    lymanAlphaReducedMassTest_consistent,
    balmerAlphaReducedMassTest_consistent⟩
  · norm_num [hydrogenEnergy, rydbergEnergy_eV]
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]

theorem hspec_w30_balmer_paschen_brackett_ratios_and_nist_ionization_gaps_matches_derived :
    hydrogenTransition 4 3 + hydrogenTransition 5 4 = hydrogenTransition 5 3 ∧
    hydrogenTransition 5 3 / hydrogenTransition 4 3 = 256 / 175 ∧
    hydrogenTransition 5 4 / hydrogenTransition 4 3 = 81 / 175 ∧
    (30 / 100 : ℚ) < hydrogenTransition 5 4 ∧
    hydrogenTransition 5 4 < 31 / 100 ∧
    (3 : ℚ) / 10 ^ 5 < ionization_dirac_codata_eV - hydrogen_ionization_nist.value ∧
    ionization_dirac_codata_eV - hydrogen_ionization_nist.value < 35 / 10 ^ 6 ∧
    TestablePrediction.isConsistent (alpha := HydrogenIonizationReducedMassTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_,
    hydrogen_ionization_dirac_sandwich.2.2.2.2.1,
    hydrogen_ionization_dirac_sandwich.2.2.2.2.2,
    hydrogenIonizationReducedMassTest_consistent⟩
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]

theorem hspec_w34_humphreys_matches_derived :
    hydrogenEnergy 1 / hydrogenEnergy 7 = 49 ∧
    hydrogenTransition 2 1 + hydrogenTransition 3 2 + hydrogenTransition 4 3 +
      hydrogenTransition 5 4 + hydrogenTransition 6 5 + hydrogenTransition 7 6 =
      hydrogenTransition 7 1 ∧
    hydrogenTransition 7 1 / hydrogenTransition 2 1 = 64 / 49 ∧
    hydrogenTransition 7 2 / hydrogenTransition 3 2 = 81 / 49 ∧
    (1332 / 100 : ℚ) < hydrogenTransition 7 1 ∧
    hydrogenTransition 7 1 < 1333 / 100 ∧
    (312 / 100 : ℚ) < hydrogenTransition 7 2 ∧
    hydrogenTransition 7 2 < 313 / 100 ∧
    TestablePrediction.isConsistent (alpha := LymanAlphaReducedMassTest) ∧
    TestablePrediction.isConsistent (alpha := BalmerAlphaReducedMassTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    lymanAlphaReducedMassTest_consistent,
    balmerAlphaReducedMassTest_consistent⟩
  · norm_num [hydrogenEnergy, rydbergEnergy_eV]
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]

theorem hspec_w34_pfund_alpha_matches_derived :
    hydrogenTransition 5 4 + hydrogenTransition 6 5 = hydrogenTransition 6 4 ∧
    hydrogenTransition 6 4 / hydrogenTransition 5 4 = 125 / 81 ∧
    hydrogenTransition 6 5 / hydrogenTransition 5 4 = 44 / 81 ∧
    (166 / 1000 : ℚ) < hydrogenTransition 6 5 ∧
    hydrogenTransition 6 5 < 167 / 1000 ∧
    (472 / 1000 : ℚ) < hydrogenTransition 6 4 ∧
    hydrogenTransition 6 4 < 473 / 1000 ∧
    TestablePrediction.isConsistent (alpha := HydrogenIonizationReducedMassTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hydrogenIonizationReducedMassTest_consistent⟩
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]
  · norm_num [hydrogenTransition, hydrogenEnergy, rydbergEnergy_eV]

assert_no_sorry rydbergEnergy_eV_matches_derived
assert_no_sorry hydrogen_lyman_alpha_matches_derived
assert_no_sorry lymanAlphaReducedMassTest_consistent
assert_no_sorry balmerAlphaReducedMassTest_consistent
assert_no_sorry hydrogenIonizationReducedMassTest_consistent
assert_no_sorry lymanAlpha_infiniteMass_bohr_falsified
assert_no_sorry hydrogen_ionization_dirac_sandwich
assert_pure_kernel rydbergEnergy_eV_matches_derived
assert_pure_kernel hydrogen_ground_state_matches_derived
assert_pure_kernel hydrogen_lyman_alpha_matches_derived
assert_pure_kernel hydrogen_balmer_alpha_matches_derived
assert_pure_kernel lymanAlpha_reducedMass_band_lock
assert_pure_kernel lymanAlphaReducedMassTest_consistent
assert_pure_kernel balmerAlphaReducedMassTest_consistent
assert_pure_kernel hydrogenIonizationReducedMassTest_consistent
assert_pure_kernel lymanAlpha_infiniteMass_bohr_falsified
assert_pure_kernel balmerAlpha_infiniteMass_bohr_falsified
assert_pure_kernel ionization_infiniteMass_bohr_falsified
assert_pure_kernel hydrogen_ionization_dirac_sandwich
assert_pure_kernel hspec_w9_reduced_mass_wavelength_ratio_and_ritz_matches_derived
assert_pure_kernel hspec_w9_ionization_dirac_ladder_and_reduced_mass_matches_derived
assert_pure_kernel hspec_w14_reduced_mass_wavelength_shifts_matches_derived
assert_pure_kernel hspec_w14_bohr_level_ratios_and_dirac_shift_matches_derived
assert_pure_kernel hspec_w18_paschen_cascade_and_lyman_gamma_ratios_matches_derived
assert_pure_kernel hspec_w18_ionization_recoil_shift_and_codata_agreement_matches_derived
assert_pure_kernel hspec_w22_balmer_beta_and_paschen_alpha_cascade_ratios_matches_derived
assert_pure_kernel hspec_w22_nist_lyman_balmer_residuals_and_recoil_ratio_matches_derived
assert_pure_kernel hspec_w26_brackett_cascade_and_balmer_gamma_ratios_matches_derived
assert_pure_kernel hspec_w26_ionization_sandwich_split_and_dirac_recoil_cancel_matches_derived
assert_pure_kernel hspec_w30_pfund_cascade_and_balmer_delta_ratios_matches_derived
assert_pure_kernel hspec_w30_balmer_paschen_brackett_ratios_and_nist_ionization_gaps_matches_derived
assert_pure_kernel hspec_w34_humphreys_matches_derived
assert_pure_kernel hspec_w34_pfund_alpha_matches_derived

end PhysProof
