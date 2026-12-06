import PhysProof.Validation.TestablePrediction
import PhysProof.Physics.CondensedMatter.PartitionNoise

/-! Fractional Quantum Hall — Quasiparticle Fractional Charge — Three fractional-quantum-Hall-effect quasiparticle-charge benchmarks confronting Laughlin' prediction that elementary. -/

set_option linter.style.longLine false

namespace PhysProof

def depicciotto_1997_fqhe_quasiparticle_charge_third : Measurement where
  experimentName := "de Picciotto 1997 FQHE quasiparticle charge at ν = 1/3 (e*/e)"
  source := "de Picciotto et al., Nature 389, 162 (1997)"
  doi := "10.1038/38241"
  year := 1997
  value := 33 / 100
  uncertainty := 2 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def dolev_2008_fqhe_quasiparticle_charge_quarter : Measurement where
  experimentName := "Dolev 2008 FQHE quasiparticle charge at ν = 5/2 (e*/e)"
  source := "Dolev et al., Nature 452, 829 (2008)"
  doi := "10.1038/nature06855"
  year := 2008
  value := 25 / 100
  uncertainty := 2 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def laughlin_1983_fqhe_fractional_charge_third : Measurement where
  experimentName := "Laughlin 1983 FQHE fractional charge 1/3 (theoretical)"
  source := "Laughlin, Phys. Rev. Lett. 50, 1395 (1983)"
  doi := "10.1103/PhysRevLett.50.1395"
  year := 1983
  value := 333 / 1000
  uncertainty := 1 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem depicciotto_1997_fqhe_quasiparticle_charge_third_value :
    (depicciotto_1997_fqhe_quasiparticle_charge_third.value : ℝ) = 33 / 100 := by
  simp [depicciotto_1997_fqhe_quasiparticle_charge_third]

theorem fqhe_outside_laughlin_band_falsified :
    ¬ (depicciotto_1997_fqhe_quasiparticle_charge_third.consistentWith
        ((Set.Icc (25/100 : ℝ) (40/100))ᶜ)) := by
  intro h
  have hval := depicciotto_1997_fqhe_quasiparticle_charge_third.value_mem_interval
  have hin := h hval
  simp [depicciotto_1997_fqhe_quasiparticle_charge_third, Set.mem_compl_iff,
    Set.mem_Icc] at hin
  norm_num at hin

theorem dolev_2008_fqhe_quasiparticle_charge_quarter_value :
    (dolev_2008_fqhe_quasiparticle_charge_quarter.value : ℝ) = 25 / 100 := by
  simp [dolev_2008_fqhe_quasiparticle_charge_quarter]

theorem laughlin_1983_fqhe_fractional_charge_third_value :
    (laughlin_1983_fqhe_fractional_charge_third.value : ℝ) = 333 / 1000 := by
  simp [laughlin_1983_fqhe_fractional_charge_third]

theorem dolev_smaller_than_depicciotto_charge :
    (dolev_2008_fqhe_quasiparticle_charge_quarter.value : ℝ) <
      (depicciotto_1997_fqhe_quasiparticle_charge_third.value : ℝ) := by
  simp [dolev_2008_fqhe_quasiparticle_charge_quarter,
        depicciotto_1997_fqhe_quasiparticle_charge_third]
  norm_num

theorem all_fqhe_charges_sub_electron :
    (depicciotto_1997_fqhe_quasiparticle_charge_third.value : ℝ) < 1 ∧
    (dolev_2008_fqhe_quasiparticle_charge_quarter.value : ℝ) < 1 ∧
    (laughlin_1983_fqhe_fractional_charge_third.value : ℝ) < 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [depicciotto_1997_fqhe_quasiparticle_charge_third]; norm_num
  · simp [dolev_2008_fqhe_quasiparticle_charge_quarter]; norm_num
  · simp [laughlin_1983_fqhe_fractional_charge_third]; norm_num

inductive DePicciotto1997FQHETest : Type
inductive Dolev2008FQHETest : Type
inductive Laughlin1983FQHETest : Type

noncomputable instance : TestablePrediction DePicciotto1997FQHETest where
  theoreticalBound := Set.Icc (25/100) (40/100)
  measurement := depicciotto_1997_fqhe_quasiparticle_charge_third

noncomputable instance : TestablePrediction Dolev2008FQHETest where
  theoreticalBound := Set.Icc (15/100) (35/100)
  measurement := dolev_2008_fqhe_quasiparticle_charge_quarter

noncomputable instance : TestablePrediction Laughlin1983FQHETest where
  theoreticalBound := Set.Icc (332/1000) (334/1000)
  measurement := laughlin_1983_fqhe_fractional_charge_third

theorem dePicciotto1997FQHETest_consistent :
    TestablePrediction.isConsistent (alpha := DePicciotto1997FQHETest) := by
  change depicciotto_1997_fqhe_quasiparticle_charge_third.consistentWith
         (Set.Icc (25/100) (40/100))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [depicciotto_1997_fqhe_quasiparticle_charge_third] <;> norm_num

theorem dolev2008FQHETest_consistent :
    TestablePrediction.isConsistent (alpha := Dolev2008FQHETest) := by
  change dolev_2008_fqhe_quasiparticle_charge_quarter.consistentWith
         (Set.Icc (15/100) (35/100))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [dolev_2008_fqhe_quasiparticle_charge_quarter] <;> norm_num

theorem laughlin1983FQHETest_consistent :
    TestablePrediction.isConsistent (alpha := Laughlin1983FQHETest) := by
  change laughlin_1983_fqhe_fractional_charge_third.consistentWith
         (Set.Icc (332/1000) (334/1000))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [laughlin_1983_fqhe_fractional_charge_third] <;> norm_num

theorem fqhe_half_charge_falsified :
    ¬ (depicciotto_1997_fqhe_quasiparticle_charge_third.consistentWith
         (Set.Ici (1/2 : ℝ))) := by
  intro h
  have hval : (depicciotto_1997_fqhe_quasiparticle_charge_third.value : ℝ) ∈
      depicciotto_1997_fqhe_quasiparticle_charge_third.interval :=
    depicciotto_1997_fqhe_quasiparticle_charge_third.value_mem_interval
  have hin : (depicciotto_1997_fqhe_quasiparticle_charge_third.value : ℝ) ∈
      Set.Ici (1/2 : ℝ) :=
    h hval
  simp [Set.mem_Ici, depicciotto_1997_fqhe_quasiparticle_charge_third] at hin
  norm_num at hin

theorem depicciotto_agrees_with_laughlin_at_one_third :
    depicciotto_1997_fqhe_quasiparticle_charge_third.value ∈
      Set.Icc ((31 : ℚ)/100) (35/100) ∧
    laughlin_1983_fqhe_fractional_charge_third.value ∈
      Set.Icc ((31 : ℚ)/100) (35/100) := by
  refine ⟨?_, ?_⟩
  · simp only [Set.mem_Icc, depicciotto_1997_fqhe_quasiparticle_charge_third]
    refine ⟨?_, ?_⟩ <;> norm_num
  · simp only [Set.mem_Icc, laughlin_1983_fqhe_fractional_charge_third]
    refine ⟨?_, ?_⟩ <;> norm_num

theorem depicciotto_long_chain_contains_laughlin_band :
    ((depicciotto_1997_fqhe_quasiparticle_charge_third.value : ℝ) -
       (depicciotto_1997_fqhe_quasiparticle_charge_third.uncertainty : ℝ)) ≤
    ((laughlin_1983_fqhe_fractional_charge_third.value : ℝ) -
       (laughlin_1983_fqhe_fractional_charge_third.uncertainty : ℝ)) ∧
    ((laughlin_1983_fqhe_fractional_charge_third.value : ℝ) +
       (laughlin_1983_fqhe_fractional_charge_third.uncertainty : ℝ)) ≤
    ((depicciotto_1997_fqhe_quasiparticle_charge_third.value : ℝ) +
       (depicciotto_1997_fqhe_quasiparticle_charge_third.uncertainty : ℝ)) := by
  have h_laugh_val := laughlin_1983_fqhe_fractional_charge_third_value
  have h_dep_val := depicciotto_1997_fqhe_quasiparticle_charge_third_value
  have h_dep_unc :
      (depicciotto_1997_fqhe_quasiparticle_charge_third.uncertainty : ℝ) = 2 / 100 := by
    simp [depicciotto_1997_fqhe_quasiparticle_charge_third]
  have h_laugh_unc :
      (laughlin_1983_fqhe_fractional_charge_third.uncertainty : ℝ) = 1 / 1000 := by
    simp [laughlin_1983_fqhe_fractional_charge_third]
  rw [h_laugh_val, h_dep_val, h_laugh_unc, h_dep_unc]
  refine ⟨?_, ?_⟩
  · norm_num
  · norm_num

noncomputable def hallConductanceNatural (ν e h : ℝ) : ℝ := ν * e ^ 2 / h

noncomputable def pumpedCharge (ν e h : ℝ) : ℝ := hallConductanceNatural ν e h * (h / e)

theorem laughlin_pumped_charge (ν e h : ℝ) (he : e ≠ 0) (hh : h ≠ 0) :
    pumpedCharge ν e h = ν * e := by
  unfold pumpedCharge hallConductanceNatural
  field_simp

theorem laughlin_third_quasiparticle_charge (e h : ℝ) (he : e ≠ 0) (hh : h ≠ 0) :
    pumpedCharge (1 / 3) e h / e = 1 / 3 := by
  rw [laughlin_pumped_charge (1 / 3) e h he hh]
  field_simp

theorem laughlin_fraction_matches_derived :
    (laughlin_1983_fqhe_fractional_charge_third.value : ℝ) =
      (Int.floor (1000 * ((1 : ℝ) / 3)) : ℝ) / 1000 := by
  have hfloor : Int.floor (1000 * ((1 : ℝ) / 3)) = 333 := by
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> norm_num
  rw [hfloor]
  simp only [laughlin_1983_fqhe_fractional_charge_third]
  norm_num

noncomputable def pumpedChargeHalfFlux (ν e h : ℝ) : ℝ :=
  hallConductanceNatural ν e h * (h / (2 * e))

theorem mooreRead_half_flux_pumped_charge (ν e h : ℝ) (he : e ≠ 0) (hh : h ≠ 0) :
    pumpedChargeHalfFlux ν e h = ν * e / 2 := by
  unfold pumpedChargeHalfFlux hallConductanceNatural
  field_simp <;> ring

theorem mooreRead_quarter_charge (e h : ℝ) (he : e ≠ 0) (hh : h ≠ 0) :
    pumpedChargeHalfFlux (1 / 2) e h / e = 1 / 4 := by
  rw [mooreRead_half_flux_pumped_charge (1 / 2) e h he hh]
  field_simp <;> ring

theorem dolev_fraction_matches_derived (e h : ℝ) (he : e ≠ 0) (hh : h ≠ 0) :
    (dolev_2008_fqhe_quasiparticle_charge_quarter.value : ℝ) =
      pumpedChargeHalfFlux (1 / 2) e h / e := by
  rw [mooreRead_quarter_charge e h he hh,
      dolev_2008_fqhe_quasiparticle_charge_quarter_value]
  norm_num

section FQHEPartitionNoiseBridge
open Physics.CondensedMatter.PartitionNoise
variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

theorem fqhe_partition_third_in_stored_interval (M : Trials Ω ι)
    (hn : 0 < Fintype.card ι) {T : ℝ} (hT : 0 < T)
    (hp : 0 < M.p) (hp1 : M.p < 1) :
    inferredCharge (M.windowNoise (1/3) T) (M.current (1/3) T) M.p ∈
      depicciotto_1997_fqhe_quasiparticle_charge_third.interval := by
  rw [M.inferred_charge_eq hn (by norm_num) hT hp hp1]
  norm_num [Measurement.interval, depicciotto_1997_fqhe_quasiparticle_charge_third]

theorem fqhe_partition_quarter_in_stored_interval (M : Trials Ω ι)
    (hn : 0 < Fintype.card ι) {T : ℝ} (hT : 0 < T)
    (hp : 0 < M.p) (hp1 : M.p < 1) :
    inferredCharge (M.windowNoise (1/4) T) (M.current (1/4) T) M.p ∈
      dolev_2008_fqhe_quasiparticle_charge_quarter.interval := by
  rw [M.inferred_charge_eq hn (by norm_num) hT hp hp1]
  norm_num [Measurement.interval, dolev_2008_fqhe_quasiparticle_charge_quarter]

theorem fqhe_partition_full_charge_outside_stored_interval (M : Trials Ω ι)
    (hn : 0 < Fintype.card ι) {T : ℝ} (hT : 0 < T)
    (hp : 0 < M.p) (hp1 : M.p < 1) :
    inferredCharge (M.windowNoise 1 T) (M.current 1 T) M.p ∉
      depicciotto_1997_fqhe_quasiparticle_charge_third.interval := by
  rw [M.inferred_charge_eq hn (by norm_num) hT hp hp1]
  norm_num [Measurement.interval, depicciotto_1997_fqhe_quasiparticle_charge_third]

example :
    let M := independentPair (1/2) (by norm_num) (by norm_num)
    inferredCharge (M.windowNoise (1/3) 1) (M.current (1/3) 1) M.p ∈
      depicciotto_1997_fqhe_quasiparticle_charge_third.interval := by
  dsimp
  apply fqhe_partition_third_in_stored_interval <;> norm_num [independentPair]

assert_pure_kernel fqhe_partition_third_in_stored_interval
assert_pure_kernel fqhe_partition_quarter_in_stored_interval
assert_pure_kernel fqhe_partition_full_charge_outside_stored_interval

theorem fqhe_val_flux_pumping_bands_matches_derived (e h : ℝ) (he : e ≠ 0) (hh : h ≠ 0) :
    pumpedCharge (1 / 3) e h / e ∈ laughlin_1983_fqhe_fractional_charge_third.interval ∧
    pumpedCharge (1 / 3) e h / e ∈ depicciotto_1997_fqhe_quasiparticle_charge_third.interval ∧
    pumpedChargeHalfFlux (1 / 2) e h / e ∈
      dolev_2008_fqhe_quasiparticle_charge_quarter.interval ∧
    TestablePrediction.isConsistent (alpha := Laughlin1983FQHETest) ∧
    TestablePrediction.isConsistent (alpha := DePicciotto1997FQHETest) ∧
    TestablePrediction.isConsistent (alpha := Dolev2008FQHETest) := by
  rw [laughlin_third_quasiparticle_charge e h he hh,
      mooreRead_quarter_charge e h he hh]
  refine ⟨?_, ?_, ?_, laughlin1983FQHETest_consistent,
    dePicciotto1997FQHETest_consistent, dolev2008FQHETest_consistent⟩
  · norm_num [Measurement.interval, laughlin_1983_fqhe_fractional_charge_third]
  · norm_num [Measurement.interval, depicciotto_1997_fqhe_quasiparticle_charge_third]
  · norm_num [Measurement.interval, dolev_2008_fqhe_quasiparticle_charge_quarter]

theorem fqhe_val_partition_noise_inference_matches_derived (M : Trials Ω ι)
    (hn : 0 < Fintype.card ι) {T : ℝ} (hT : 0 < T)
    (hp : 0 < M.p) (hp1 : M.p < 1) :
    inferredCharge (M.windowNoise (1/3) T) (M.current (1/3) T) M.p ∈
      laughlin_1983_fqhe_fractional_charge_third.interval ∧
    inferredCharge (M.windowNoise (1/3) T) (M.current (1/3) T) M.p ∈
      depicciotto_1997_fqhe_quasiparticle_charge_third.interval ∧
    inferredCharge (M.windowNoise (1/4) T) (M.current (1/4) T) M.p ∈
      dolev_2008_fqhe_quasiparticle_charge_quarter.interval ∧
    inferredCharge (M.windowNoise 1 T) (M.current 1 T) M.p ∉
      depicciotto_1997_fqhe_quasiparticle_charge_third.interval := by
  refine ⟨?_,
    fqhe_partition_third_in_stored_interval M hn hT hp hp1,
    fqhe_partition_quarter_in_stored_interval M hn hT hp hp1,
    fqhe_partition_full_charge_outside_stored_interval M hn hT hp hp1⟩
  rw [M.inferred_charge_eq hn (by norm_num) hT hp hp1]
  norm_num [Measurement.interval, laughlin_1983_fqhe_fractional_charge_third]

theorem fqhe_val_w1_flux_pumping_charge_difference_matches_derived
    (e h : ℝ) (he : e ≠ 0) (hh : h ≠ 0) :
    pumpedCharge (1 / 3) e h / e - pumpedChargeHalfFlux (1 / 2) e h / e = 1 / 12 ∧
    (pumpedCharge (1 / 3) e h / e) / (pumpedChargeHalfFlux (1 / 2) e h / e) = 4 / 3 ∧
    pumpedChargeHalfFlux (1 / 2) e h / e ∉
      depicciotto_1997_fqhe_quasiparticle_charge_third.interval ∧
    pumpedCharge (1 / 3) e h / e ∉
      dolev_2008_fqhe_quasiparticle_charge_quarter.interval ∧
    ((depicciotto_1997_fqhe_quasiparticle_charge_third.value : ℝ) -
      depicciotto_1997_fqhe_quasiparticle_charge_third.uncertainty) -
    ((dolev_2008_fqhe_quasiparticle_charge_quarter.value : ℝ) +
      dolev_2008_fqhe_quasiparticle_charge_quarter.uncertainty) = 1 / 25 := by
  rw [laughlin_third_quasiparticle_charge e h he hh,
      mooreRead_quarter_charge e h he hh]
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · norm_num [Measurement.interval, depicciotto_1997_fqhe_quasiparticle_charge_third]
  · norm_num [Measurement.interval, dolev_2008_fqhe_quasiparticle_charge_quarter]
  · norm_num [depicciotto_1997_fqhe_quasiparticle_charge_third,
      dolev_2008_fqhe_quasiparticle_charge_quarter]

theorem fqhe_val_w1_independent_pair_fano_ratio_matches_derived :
    let M := independentPair (1 / 2) (by norm_num) (by norm_num)
    M.current (1 / 3) 1 = 1 / 3 ∧
    M.windowNoise (1 / 3) 1 = 1 / 9 ∧
    inferredCharge (M.windowNoise (1 / 3) 1) (M.current (1 / 3) 1) M.p = 1 / 3 ∧
    inferredCharge (M.windowNoise (1 / 4) 1) (M.current (1 / 4) 1) M.p =
      (dolev_2008_fqhe_quasiparticle_charge_quarter.value : ℝ) ∧
    (2 / 3 : ℝ) ∉ depicciotto_1997_fqhe_quasiparticle_charge_third.interval := by
  dsimp
  have hcur : (independentPair (1 / 2) (by norm_num) (by norm_num)).current (1 / 3) 1 = 1 / 3 := by
    rw [Trials.current, Trials.mean_charge]
    norm_num [independentPair]
  have hnoise : (independentPair (1 / 2) (by norm_num) (by norm_num)).windowNoise (1 / 3) 1 = 1 / 9 := by
    rw [Trials.partition_noise, hcur]
    norm_num [independentPair]
  refine ⟨hcur, hnoise, independent_fractional_controls.1, ?_, ?_⟩
  · rw [independent_fractional_controls.2, dolev_2008_fqhe_quasiparticle_charge_quarter_value]
    norm_num
  · norm_num [Measurement.interval, depicciotto_1997_fqhe_quasiparticle_charge_third]

example : pumpedCharge (1 / 3) 1 1 / 1 ∈ laughlin_1983_fqhe_fractional_charge_third.interval :=
  (fqhe_val_flux_pumping_bands_matches_derived 1 1 one_ne_zero one_ne_zero).1

theorem fqhe_val_s991_naive_filling_and_full_flux_exclusion_matches_derived
    (e h : ℝ) (he : e ≠ 0) (hh : h ≠ 0) :
    pumpedCharge (1 / 2) e h / e = 2 * (pumpedChargeHalfFlux (1 / 2) e h / e) ∧
    pumpedCharge (1 / 2) e h / e = 1 / 2 ∧
    pumpedChargeHalfFlux (5 / 2) e h / e = 5 / 4 ∧
    pumpedCharge (5 / 2) e h / e = 5 / 2 ∧
    pumpedCharge (1 / 2) e h / e ∉
      dolev_2008_fqhe_quasiparticle_charge_quarter.interval ∧
    pumpedCharge (1 / 2) e h / e ∉
      depicciotto_1997_fqhe_quasiparticle_charge_third.interval ∧
    pumpedChargeHalfFlux (5 / 2) e h / e ∉
      dolev_2008_fqhe_quasiparticle_charge_quarter.interval ∧
    pumpedCharge (5 / 2) e h / e ∉
      dolev_2008_fqhe_quasiparticle_charge_quarter.interval ∧
    pumpedChargeHalfFlux (1 / 2) e h / e =
      (dolev_2008_fqhe_quasiparticle_charge_quarter.value : ℝ) ∧
    TestablePrediction.isConsistent (alpha := Dolev2008FQHETest) := by
  have hp12 : pumpedCharge (1 / 2) e h / e = 1 / 2 := by
    rw [laughlin_pumped_charge (1 / 2) e h he hh]
    field_simp
  have hph52 : pumpedChargeHalfFlux (5 / 2) e h / e = 5 / 4 := by
    rw [mooreRead_half_flux_pumped_charge (5 / 2) e h he hh]
    field_simp
    ring
  have hp52 : pumpedCharge (5 / 2) e h / e = 5 / 2 := by
    rw [laughlin_pumped_charge (5 / 2) e h he hh]
    field_simp
  rw [hp12, hph52, hp52, mooreRead_quarter_charge e h he hh]
  refine ⟨by norm_num, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, dolev2008FQHETest_consistent⟩
  · norm_num [Measurement.interval, dolev_2008_fqhe_quasiparticle_charge_quarter]
  · norm_num [Measurement.interval, depicciotto_1997_fqhe_quasiparticle_charge_third]
  · norm_num [Measurement.interval, dolev_2008_fqhe_quasiparticle_charge_quarter]
  · norm_num [Measurement.interval, dolev_2008_fqhe_quasiparticle_charge_quarter]
  · norm_num [dolev_2008_fqhe_quasiparticle_charge_quarter]

theorem fqhe_val_s991_partition_noise_quadratic_charge_scaling_matches_derived :
    let M := independentPair (1 / 2) (by norm_num) (by norm_num)
    M.current (1 / 4) 1 = 1 / 4 ∧
    M.windowNoise (1 / 4) 1 = 1 / 16 ∧
    M.windowNoise 1 1 = 1 ∧
    M.current (1 / 3) 1 / M.current (1 / 4) 1 = 4 / 3 ∧
    M.windowNoise (1 / 3) 1 / M.windowNoise (1 / 4) 1 = 16 / 9 ∧
    M.windowNoise (1 / 3) 1 = M.windowNoise 1 1 / 9 ∧
    M.windowNoise (1 / 4) 1 = M.windowNoise 1 1 / 16 ∧
    |(depicciotto_1997_fqhe_quasiparticle_charge_third.value : ℝ) -
      inferredCharge (M.windowNoise (1 / 3) 1) (M.current (1 / 3) 1) M.p| = 1 / 300 ∧
    TestablePrediction.isConsistent (alpha := DePicciotto1997FQHETest) := by
  dsimp
  have hcur3 : (independentPair (1 / 2) (by norm_num) (by norm_num)).current (1 / 3) 1 = 1 / 3 :=
    fqhe_val_w1_independent_pair_fano_ratio_matches_derived.1
  have hnoise3 : (independentPair (1 / 2) (by norm_num) (by norm_num)).windowNoise (1 / 3) 1 = 1 / 9 :=
    fqhe_val_w1_independent_pair_fano_ratio_matches_derived.2.1
  have hcur4 : (independentPair (1 / 2) (by norm_num) (by norm_num)).current (1 / 4) 1 = 1 / 4 := by
    rw [Trials.current, Trials.mean_charge]
    norm_num [independentPair]
  have hnoise4 : (independentPair (1 / 2) (by norm_num) (by norm_num)).windowNoise (1 / 4) 1 = 1 / 16 := by
    rw [Trials.partition_noise, hcur4]
    norm_num [independentPair]
  have hcur1 : (independentPair (1 / 2) (by norm_num) (by norm_num)).current 1 1 = 1 := by
    rw [Trials.current, Trials.mean_charge]
    norm_num [independentPair]
  have hnoise1 : (independentPair (1 / 2) (by norm_num) (by norm_num)).windowNoise 1 1 = 1 := by
    rw [Trials.partition_noise, hcur1]
    norm_num [independentPair]
  refine ⟨hcur4, hnoise4, hnoise1, ?_, ?_, ?_, ?_, ?_, dePicciotto1997FQHETest_consistent⟩
  · rw [hcur3, hcur4]; norm_num
  · rw [hnoise3, hnoise4]; norm_num
  · rw [hnoise3, hnoise1]
  · rw [hnoise4, hnoise1]
  · rw [independent_fractional_controls.1]
    simp only [depicciotto_1997_fqhe_quasiparticle_charge_third]
    norm_num

theorem fqhe_val_s995_laughlin_odd_denominator_hierarchy_and_sum_rule_matches_derived
    (e h : ℝ) (he : e ≠ 0) (hh : h ≠ 0) :
    (pumpedCharge (1 / 3) e h / e) + (pumpedCharge (2 / 3) e h / e) = 1 ∧
    (pumpedCharge (1 / 3) e h / e) - (pumpedCharge (1 / 5) e h / e) = 2 / 15 ∧
    (pumpedCharge (1 / 3) e h / e) / (pumpedChargeHalfFlux (1 / 2) e h / e) = 4 / 3 ∧
    1 / (pumpedCharge (1 / 3) e h / e) + 1 / (pumpedChargeHalfFlux (1 / 2) e h / e) = 7 ∧
    pumpedCharge (1 / 5) e h / e ∉
      laughlin_1983_fqhe_fractional_charge_third.interval ∧
    pumpedCharge (1 / 5) e h / e ∉
      depicciotto_1997_fqhe_quasiparticle_charge_third.interval ∧
    pumpedCharge (1 / 5) e h / e ∉
      dolev_2008_fqhe_quasiparticle_charge_quarter.interval ∧
    TestablePrediction.isConsistent (alpha := Laughlin1983FQHETest) := by
  have hp23 : pumpedCharge (2 / 3) e h / e = 2 / 3 := by
    rw [laughlin_pumped_charge (2 / 3) e h he hh]
    field_simp
  have hp15 : pumpedCharge (1 / 5) e h / e = 1 / 5 := by
    rw [laughlin_pumped_charge (1 / 5) e h he hh]
    field_simp
  rw [laughlin_third_quasiparticle_charge e h he hh,
      mooreRead_quarter_charge e h he hh, hp23, hp15]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_, laughlin1983FQHETest_consistent⟩
  · norm_num [Measurement.interval, laughlin_1983_fqhe_fractional_charge_third]
  · norm_num [Measurement.interval, depicciotto_1997_fqhe_quasiparticle_charge_third]
  · norm_num [Measurement.interval, dolev_2008_fqhe_quasiparticle_charge_quarter]

theorem fqhe_val_s995_asymmetric_transmission_invariance_and_excess_noise_matches_derived :
    let M14 := independentPair (1 / 4) (by norm_num) (by norm_num)
    let M34 := independentPair (3 / 4) (by norm_num) (by norm_num)
    M14.current (1 / 3) 1 = 1 / 6 ∧
    M34.current (1 / 3) 1 = 1 / 2 ∧
    M14.current (1 / 3) 1 + M34.current (1 / 3) 1 = 2 / 3 ∧
    M14.windowNoise (1 / 3) 1 = 1 / 12 ∧
    M34.windowNoise (1 / 3) 1 = M14.windowNoise (1 / 3) 1 ∧
    inferredCharge (M14.windowNoise (1 / 3) 1) (M14.current (1 / 3) 1) M14.p = 1 / 3 ∧
    inferredCharge (M34.windowNoise (1 / 3) 1) (M34.current (1 / 3) 1) M34.p = 1 / 3 ∧
    inferredCharge (M14.windowNoise (1 / 3) 1) (M14.current (1 / 3) 1) M14.p ∈
      depicciotto_1997_fqhe_quasiparticle_charge_third.interval ∧
    inferredCharge (M14.windowNoise (1 / 4) 1) (M14.current (1 / 4) 1) M14.p =
      (dolev_2008_fqhe_quasiparticle_charge_quarter.value : ℝ) ∧
    TestablePrediction.isConsistent (alpha := DePicciotto1997FQHETest) ∧
    TestablePrediction.isConsistent (alpha := Dolev2008FQHETest) := by
  dsimp
  have hcur14 : (independentPair (1 / 4) (by norm_num) (by norm_num)).current (1 / 3) 1 = 1 / 6 := by
    rw [Trials.current, Trials.mean_charge]
    norm_num [independentPair]
  have hcur34 : (independentPair (3 / 4) (by norm_num) (by norm_num)).current (1 / 3) 1 = 1 / 2 := by
    rw [Trials.current, Trials.mean_charge]
    norm_num [independentPair]
  have hnoise14 : (independentPair (1 / 4) (by norm_num) (by norm_num)).windowNoise (1 / 3) 1 = 1 / 12 := by
    rw [Trials.partition_noise, hcur14]
    norm_num [independentPair]
  have hnoise34 : (independentPair (3 / 4) (by norm_num) (by norm_num)).windowNoise (1 / 3) 1 = 1 / 12 := by
    rw [Trials.partition_noise, hcur34]
    norm_num [independentPair]
  have hcur14_q4 : (independentPair (1 / 4) (by norm_num) (by norm_num)).current (1 / 4) 1 = 1 / 8 := by
    rw [Trials.current, Trials.mean_charge]
    norm_num [independentPair]
  have hnoise14_q4 : (independentPair (1 / 4) (by norm_num) (by norm_num)).windowNoise (1 / 4) 1 = 3 / 64 := by
    rw [Trials.partition_noise, hcur14_q4]
    norm_num [independentPair]
  have hest14 : inferredCharge
      ((independentPair (1 / 4) (by norm_num) (by norm_num)).windowNoise (1 / 3) 1)
      ((independentPair (1 / 4) (by norm_num) (by norm_num)).current (1 / 3) 1)
      (independentPair (1 / 4) (by norm_num) (by norm_num)).p = 1 / 3 := by
    rw [hnoise14, hcur14]
    norm_num [inferredCharge, independentPair]
  have hest34 : inferredCharge
      ((independentPair (3 / 4) (by norm_num) (by norm_num)).windowNoise (1 / 3) 1)
      ((independentPair (3 / 4) (by norm_num) (by norm_num)).current (1 / 3) 1)
      (independentPair (3 / 4) (by norm_num) (by norm_num)).p = 1 / 3 := by
    rw [hnoise34, hcur34]
    norm_num [inferredCharge, independentPair]
  refine ⟨hcur14, hcur34, by rw [hcur14, hcur34]; norm_num, hnoise14,
    by rw [hnoise34, hnoise14], hest14, hest34, ?_, ?_,
    dePicciotto1997FQHETest_consistent, dolev2008FQHETest_consistent⟩
  · rw [hest14]
    norm_num [Measurement.interval, depicciotto_1997_fqhe_quasiparticle_charge_third]
  · rw [hnoise14_q4, hcur14_q4, dolev_2008_fqhe_quasiparticle_charge_quarter_value]
    norm_num [inferredCharge, independentPair]

theorem fqhe_val_s999_jain_hierarchy_flux_pumping_and_exclusion_matches_derived
    (e h : ℝ) (he : e ≠ 0) (hh : h ≠ 0) :
    (pumpedCharge (1 / 3) e h / e) - (pumpedChargeHalfFlux (1 / 2) e h / e) =
      (pumpedCharge (1 / 3) e h / e) * (pumpedChargeHalfFlux (1 / 2) e h / e) ∧
    (pumpedCharge (2 / 5) e h / e) - (pumpedCharge (1 / 3) e h / e) = 1 / 15 ∧
    (pumpedCharge (1 / 3) e h / e) + (pumpedCharge (1 / 5) e h / e) +
      (pumpedCharge (1 / 7) e h / e) = 71 / 105 ∧
    pumpedCharge (2 / 5) e h / e ∉
      laughlin_1983_fqhe_fractional_charge_third.interval ∧
    pumpedCharge (2 / 5) e h / e ∉
      depicciotto_1997_fqhe_quasiparticle_charge_third.interval ∧
    pumpedCharge (1 / 7) e h / e ∉
      dolev_2008_fqhe_quasiparticle_charge_quarter.interval ∧
    TestablePrediction.isConsistent (alpha := Laughlin1983FQHETest) ∧
    TestablePrediction.isConsistent (alpha := DePicciotto1997FQHETest) := by
  have hp25 : pumpedCharge (2 / 5) e h / e = 2 / 5 := by
    rw [laughlin_pumped_charge (2 / 5) e h he hh]
    field_simp
  have hp15 : pumpedCharge (1 / 5) e h / e = 1 / 5 := by
    rw [laughlin_pumped_charge (1 / 5) e h he hh]
    field_simp
  have hp17 : pumpedCharge (1 / 7) e h / e = 1 / 7 := by
    rw [laughlin_pumped_charge (1 / 7) e h he hh]
    field_simp
  rw [laughlin_third_quasiparticle_charge e h he hh,
      mooreRead_quarter_charge e h he hh, hp25, hp15, hp17]
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_,
    laughlin1983FQHETest_consistent, dePicciotto1997FQHETest_consistent⟩
  · norm_num [Measurement.interval, laughlin_1983_fqhe_fractional_charge_third]
  · norm_num [Measurement.interval, depicciotto_1997_fqhe_quasiparticle_charge_third]
  · norm_num [Measurement.interval, dolev_2008_fqhe_quasiparticle_charge_quarter]

theorem fqhe_val_s999_window_duration_invariance_and_third_transmission_matches_derived :
    let M13 := independentPair (1 / 3) (by norm_num) (by norm_num)
    let M23 := independentPair (2 / 3) (by norm_num) (by norm_num)
    M13.current (1 / 3) 1 = 2 / 9 ∧
    M23.current (1 / 3) 1 = 4 / 9 ∧
    M23.current (1 / 3) 1 = 2 * M13.current (1 / 3) 1 ∧
    M13.windowNoise (1 / 3) 1 = 8 / 81 ∧
    M23.windowNoise (1 / 3) 1 = M13.windowNoise (1 / 3) 1 ∧
    inferredCharge (M13.windowNoise (1 / 3) 1) (M13.current (1 / 3) 1) M13.p = 1 / 3 ∧
    inferredCharge (M23.windowNoise (1 / 3) 1) (M23.current (1 / 3) 1) M23.p = 1 / 3 ∧
    inferredCharge (M13.windowNoise (1 / 3) 1) (M13.current (1 / 3) 1) M13.p ∈
      laughlin_1983_fqhe_fractional_charge_third.interval ∧
    inferredCharge (M13.windowNoise (1 / 4) 1) (M13.current (1 / 4) 1) M13.p ∈
      dolev_2008_fqhe_quasiparticle_charge_quarter.interval ∧
    TestablePrediction.isConsistent (alpha := Dolev2008FQHETest) := by
  dsimp
  have hcur13 : (independentPair (1 / 3) (by norm_num) (by norm_num)).current (1 / 3) 1 = 2 / 9 := by
    rw [Trials.current, Trials.mean_charge]
    norm_num [independentPair]
  have hcur23 : (independentPair (2 / 3) (by norm_num) (by norm_num)).current (1 / 3) 1 = 4 / 9 := by
    rw [Trials.current, Trials.mean_charge]
    norm_num [independentPair]
  have hnoise13 : (independentPair (1 / 3) (by norm_num) (by norm_num)).windowNoise (1 / 3) 1 = 8 / 81 := by
    rw [Trials.partition_noise, hcur13]
    norm_num [independentPair]
  have hnoise23 : (independentPair (2 / 3) (by norm_num) (by norm_num)).windowNoise (1 / 3) 1 = 8 / 81 := by
    rw [Trials.partition_noise, hcur23]
    norm_num [independentPair]
  have hcur13_q4 : (independentPair (1 / 3) (by norm_num) (by norm_num)).current (1 / 4) 1 = 1 / 6 := by
    rw [Trials.current, Trials.mean_charge]
    norm_num [independentPair]
  have hnoise13_q4 : (independentPair (1 / 3) (by norm_num) (by norm_num)).windowNoise (1 / 4) 1 = 1 / 18 := by
    rw [Trials.partition_noise, hcur13_q4]
    norm_num [independentPair]
  have hest13 : inferredCharge
      ((independentPair (1 / 3) (by norm_num) (by norm_num)).windowNoise (1 / 3) 1)
      ((independentPair (1 / 3) (by norm_num) (by norm_num)).current (1 / 3) 1)
      (independentPair (1 / 3) (by norm_num) (by norm_num)).p = 1 / 3 := by
    rw [hnoise13, hcur13]
    norm_num [inferredCharge, independentPair]
  have hest23 : inferredCharge
      ((independentPair (2 / 3) (by norm_num) (by norm_num)).windowNoise (1 / 3) 1)
      ((independentPair (2 / 3) (by norm_num) (by norm_num)).current (1 / 3) 1)
      (independentPair (2 / 3) (by norm_num) (by norm_num)).p = 1 / 3 := by
    rw [hnoise23, hcur23]
    norm_num [inferredCharge, independentPair]
  have hest13_q4 : inferredCharge
      ((independentPair (1 / 3) (by norm_num) (by norm_num)).windowNoise (1 / 4) 1)
      ((independentPair (1 / 3) (by norm_num) (by norm_num)).current (1 / 4) 1)
      (independentPair (1 / 3) (by norm_num) (by norm_num)).p = 1 / 4 := by
    rw [hnoise13_q4, hcur13_q4]
    norm_num [inferredCharge, independentPair]
  refine ⟨hcur13, hcur23, by rw [hcur23, hcur13]; norm_num, hnoise13,
    by rw [hnoise23, hnoise13], hest13, hest23, ?_, ?_, dolev2008FQHETest_consistent⟩
  · rw [hest13]
    norm_num [Measurement.interval, laughlin_1983_fqhe_fractional_charge_third]
  · rw [hest13_q4]
    norm_num [Measurement.interval, dolev_2008_fqhe_quasiparticle_charge_quarter]

theorem fqhe_val_s1003_jain_conjugate_hierarchy_and_nine_fifths_exclusion_matches_derived
    (e h : ℝ) (he : e ≠ 0) (hh : h ≠ 0) :
    (pumpedCharge (2 / 5) e h / e) + (pumpedCharge (3 / 5) e h / e) = 1 ∧
    (pumpedCharge (1 / 5) e h / e) + (pumpedCharge (4 / 5) e h / e) = 1 ∧
    (pumpedChargeHalfFlux (1 / 2) e h / e) - (pumpedCharge (1 / 5) e h / e) =
      (pumpedChargeHalfFlux (1 / 2) e h / e) * (pumpedCharge (1 / 5) e h / e) ∧
    (pumpedChargeHalfFlux (1 / 2) e h / e) - (pumpedCharge (1 / 5) e h / e) = 1 / 20 ∧
    pumpedCharge (3 / 5) e h / e ∉
      laughlin_1983_fqhe_fractional_charge_third.interval ∧
    pumpedCharge (3 / 5) e h / e ∉
      depicciotto_1997_fqhe_quasiparticle_charge_third.interval ∧
    pumpedCharge (4 / 5) e h / e ∉
      dolev_2008_fqhe_quasiparticle_charge_quarter.interval ∧
    TestablePrediction.isConsistent (alpha := Laughlin1983FQHETest) ∧
    TestablePrediction.isConsistent (alpha := Dolev2008FQHETest) := by
  have hp15 : pumpedCharge (1 / 5) e h / e = 1 / 5 := by
    rw [laughlin_pumped_charge (1 / 5) e h he hh]
    field_simp
  have hp25 : pumpedCharge (2 / 5) e h / e = 2 / 5 := by
    rw [laughlin_pumped_charge (2 / 5) e h he hh]
    field_simp
  have hp35 : pumpedCharge (3 / 5) e h / e = 3 / 5 := by
    rw [laughlin_pumped_charge (3 / 5) e h he hh]
    field_simp
  have hp45 : pumpedCharge (4 / 5) e h / e = 4 / 5 := by
    rw [laughlin_pumped_charge (4 / 5) e h he hh]
    field_simp
  rw [mooreRead_quarter_charge e h he hh, hp15, hp25, hp35, hp45]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_,
    laughlin1983FQHETest_consistent, dolev2008FQHETest_consistent⟩
  · norm_num [Measurement.interval, laughlin_1983_fqhe_fractional_charge_third]
  · norm_num [Measurement.interval, depicciotto_1997_fqhe_quasiparticle_charge_third]
  · norm_num [Measurement.interval, dolev_2008_fqhe_quasiparticle_charge_quarter]

theorem fqhe_val_s1003_fifth_transmission_conjugate_noise_and_charge_recovery_matches_derived :
    let M15 := independentPair (1 / 5) (by norm_num) (by norm_num)
    let M45 := independentPair (4 / 5) (by norm_num) (by norm_num)
    M15.current (1 / 3) 1 = 2 / 15 ∧
    M45.current (1 / 3) 1 = 8 / 15 ∧
    M45.current (1 / 3) 1 = 4 * M15.current (1 / 3) 1 ∧
    M15.windowNoise (1 / 3) 1 = 16 / 225 ∧
    M45.windowNoise (1 / 3) 1 = M15.windowNoise (1 / 3) 1 ∧
    inferredCharge (M15.windowNoise (1 / 3) 1) (M15.current (1 / 3) 1) M15.p = 1 / 3 ∧
    inferredCharge (M45.windowNoise (1 / 3) 1) (M45.current (1 / 3) 1) M45.p = 1 / 3 ∧
    inferredCharge (M15.windowNoise (1 / 3) 1) (M15.current (1 / 3) 1) M15.p ∈
      depicciotto_1997_fqhe_quasiparticle_charge_third.interval ∧
    inferredCharge (M15.windowNoise (1 / 4) 1) (M15.current (1 / 4) 1) M15.p ∈
      dolev_2008_fqhe_quasiparticle_charge_quarter.interval ∧
    TestablePrediction.isConsistent (alpha := DePicciotto1997FQHETest) ∧
    TestablePrediction.isConsistent (alpha := Dolev2008FQHETest) := by
  dsimp
  have hcur15 : (independentPair (1 / 5) (by norm_num) (by norm_num)).current (1 / 3) 1 = 2 / 15 := by
    rw [Trials.current, Trials.mean_charge]
    norm_num [independentPair]
  have hcur45 : (independentPair (4 / 5) (by norm_num) (by norm_num)).current (1 / 3) 1 = 8 / 15 := by
    rw [Trials.current, Trials.mean_charge]
    norm_num [independentPair]
  have hnoise15 : (independentPair (1 / 5) (by norm_num) (by norm_num)).windowNoise (1 / 3) 1 = 16 / 225 := by
    rw [Trials.partition_noise, hcur15]
    norm_num [independentPair]
  have hnoise45 : (independentPair (4 / 5) (by norm_num) (by norm_num)).windowNoise (1 / 3) 1 = 16 / 225 := by
    rw [Trials.partition_noise, hcur45]
    norm_num [independentPair]
  have hcur15_q4 : (independentPair (1 / 5) (by norm_num) (by norm_num)).current (1 / 4) 1 = 1 / 10 := by
    rw [Trials.current, Trials.mean_charge]
    norm_num [independentPair]
  have hnoise15_q4 : (independentPair (1 / 5) (by norm_num) (by norm_num)).windowNoise (1 / 4) 1 = 1 / 25 := by
    rw [Trials.partition_noise, hcur15_q4]
    norm_num [independentPair]
  have hest15 : inferredCharge
      ((independentPair (1 / 5) (by norm_num) (by norm_num)).windowNoise (1 / 3) 1)
      ((independentPair (1 / 5) (by norm_num) (by norm_num)).current (1 / 3) 1)
      (independentPair (1 / 5) (by norm_num) (by norm_num)).p = 1 / 3 := by
    rw [hnoise15, hcur15]
    norm_num [inferredCharge, independentPair]
  have hest45 : inferredCharge
      ((independentPair (4 / 5) (by norm_num) (by norm_num)).windowNoise (1 / 3) 1)
      ((independentPair (4 / 5) (by norm_num) (by norm_num)).current (1 / 3) 1)
      (independentPair (4 / 5) (by norm_num) (by norm_num)).p = 1 / 3 := by
    rw [hnoise45, hcur45]
    norm_num [inferredCharge, independentPair]
  have hest15_q4 : inferredCharge
      ((independentPair (1 / 5) (by norm_num) (by norm_num)).windowNoise (1 / 4) 1)
      ((independentPair (1 / 5) (by norm_num) (by norm_num)).current (1 / 4) 1)
      (independentPair (1 / 5) (by norm_num) (by norm_num)).p = 1 / 4 := by
    rw [hnoise15_q4, hcur15_q4]
    norm_num [inferredCharge, independentPair]
  refine ⟨hcur15, hcur45, by rw [hcur45, hcur15]; norm_num, hnoise15,
    by rw [hnoise45, hnoise15], hest15, hest45, ?_, ?_,
    dePicciotto1997FQHETest_consistent, dolev2008FQHETest_consistent⟩
  · rw [hest15]
    norm_num [Measurement.interval, depicciotto_1997_fqhe_quasiparticle_charge_third]
  · rw [hest15_q4]
    norm_num [Measurement.interval, dolev_2008_fqhe_quasiparticle_charge_quarter]

theorem fqhe_val_s1007_jain_three_sevenths_conjugate_hierarchy_and_exclusion_matches_derived
    (e h : ℝ) (he : e ≠ 0) (hh : h ≠ 0) :
    (pumpedCharge (3 / 7) e h / e) + (pumpedCharge (4 / 7) e h / e) = 1 ∧
    (pumpedCharge (2 / 7) e h / e) + (pumpedCharge (5 / 7) e h / e) = 1 ∧
    (pumpedCharge (3 / 7) e h / e) - (pumpedCharge (2 / 5) e h / e) = 1 / 35 ∧
    (pumpedCharge (3 / 7) e h / e) - (pumpedCharge (1 / 3) e h / e) = 2 / 21 ∧
    pumpedCharge (1 / 3) e h / e ∈
      laughlin_1983_fqhe_fractional_charge_third.interval ∧
    pumpedCharge (3 / 7) e h / e ∉
      laughlin_1983_fqhe_fractional_charge_third.interval ∧
    pumpedCharge (3 / 7) e h / e ∉
      depicciotto_1997_fqhe_quasiparticle_charge_third.interval ∧
    pumpedCharge (4 / 7) e h / e ∉
      dolev_2008_fqhe_quasiparticle_charge_quarter.interval ∧
    TestablePrediction.isConsistent (alpha := Laughlin1983FQHETest) ∧
    TestablePrediction.isConsistent (alpha := DePicciotto1997FQHETest) := by
  have hp25 : pumpedCharge (2 / 5) e h / e = 2 / 5 := by
    rw [laughlin_pumped_charge (2 / 5) e h he hh]; field_simp
  have hp27 : pumpedCharge (2 / 7) e h / e = 2 / 7 := by
    rw [laughlin_pumped_charge (2 / 7) e h he hh]; field_simp
  have hp37 : pumpedCharge (3 / 7) e h / e = 3 / 7 := by
    rw [laughlin_pumped_charge (3 / 7) e h he hh]; field_simp
  have hp47 : pumpedCharge (4 / 7) e h / e = 4 / 7 := by
    rw [laughlin_pumped_charge (4 / 7) e h he hh]; field_simp
  have hp57 : pumpedCharge (5 / 7) e h / e = 5 / 7 := by
    rw [laughlin_pumped_charge (5 / 7) e h he hh]; field_simp
  rw [laughlin_third_quasiparticle_charge e h he hh, hp25, hp27, hp37, hp47, hp57]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_,
    laughlin1983FQHETest_consistent, dePicciotto1997FQHETest_consistent⟩
  · norm_num [Measurement.interval, laughlin_1983_fqhe_fractional_charge_third]
  · norm_num [Measurement.interval, laughlin_1983_fqhe_fractional_charge_third]
  · norm_num [Measurement.interval, depicciotto_1997_fqhe_quasiparticle_charge_third]
  · norm_num [Measurement.interval, dolev_2008_fqhe_quasiparticle_charge_quarter]

theorem fqhe_val_s1007_two_fifths_transmission_conjugate_noise_and_charge_recovery_matches_derived :
    let M25 := independentPair (2 / 5) (by norm_num) (by norm_num)
    let M35 := independentPair (3 / 5) (by norm_num) (by norm_num)
    M25.current (1 / 3) 1 = 4 / 15 ∧
    M35.current (1 / 3) 1 = 2 / 5 ∧
    3 * M25.current (1 / 3) 1 = 2 * M35.current (1 / 3) 1 ∧
    M25.windowNoise (1 / 3) 1 = 8 / 75 ∧
    M35.windowNoise (1 / 3) 1 = M25.windowNoise (1 / 3) 1 ∧
    inferredCharge (M25.windowNoise (1 / 3) 1) (M25.current (1 / 3) 1) M25.p = 1 / 3 ∧
    inferredCharge (M35.windowNoise (1 / 3) 1) (M35.current (1 / 3) 1) M35.p = 1 / 3 ∧
    inferredCharge (M25.windowNoise (1 / 3) 1) (M25.current (1 / 3) 1) M25.p ∈
      depicciotto_1997_fqhe_quasiparticle_charge_third.interval ∧
    inferredCharge (M25.windowNoise (1 / 4) 1) (M25.current (1 / 4) 1) M25.p ∈
      dolev_2008_fqhe_quasiparticle_charge_quarter.interval ∧
    TestablePrediction.isConsistent (alpha := DePicciotto1997FQHETest) ∧
    TestablePrediction.isConsistent (alpha := Dolev2008FQHETest) := by
  dsimp
  have hcur25 : (independentPair (2 / 5) (by norm_num) (by norm_num)).current (1 / 3) 1 = 4 / 15 := by
    rw [Trials.current, Trials.mean_charge]
    norm_num [independentPair]
  have hcur35 : (independentPair (3 / 5) (by norm_num) (by norm_num)).current (1 / 3) 1 = 2 / 5 := by
    rw [Trials.current, Trials.mean_charge]
    norm_num [independentPair]
  have hnoise25 : (independentPair (2 / 5) (by norm_num) (by norm_num)).windowNoise (1 / 3) 1 = 8 / 75 := by
    rw [Trials.partition_noise, hcur25]
    norm_num [independentPair]
  have hnoise35 : (independentPair (3 / 5) (by norm_num) (by norm_num)).windowNoise (1 / 3) 1 = 8 / 75 := by
    rw [Trials.partition_noise, hcur35]
    norm_num [independentPair]
  have hcur25_q4 : (independentPair (2 / 5) (by norm_num) (by norm_num)).current (1 / 4) 1 = 1 / 5 := by
    rw [Trials.current, Trials.mean_charge]
    norm_num [independentPair]
  have hnoise25_q4 : (independentPair (2 / 5) (by norm_num) (by norm_num)).windowNoise (1 / 4) 1 = 3 / 50 := by
    rw [Trials.partition_noise, hcur25_q4]
    norm_num [independentPair]
  have hest25 : inferredCharge
      ((independentPair (2 / 5) (by norm_num) (by norm_num)).windowNoise (1 / 3) 1)
      ((independentPair (2 / 5) (by norm_num) (by norm_num)).current (1 / 3) 1)
      (independentPair (2 / 5) (by norm_num) (by norm_num)).p = 1 / 3 := by
    rw [hnoise25, hcur25]
    norm_num [inferredCharge, independentPair]
  have hest35 : inferredCharge
      ((independentPair (3 / 5) (by norm_num) (by norm_num)).windowNoise (1 / 3) 1)
      ((independentPair (3 / 5) (by norm_num) (by norm_num)).current (1 / 3) 1)
      (independentPair (3 / 5) (by norm_num) (by norm_num)).p = 1 / 3 := by
    rw [hnoise35, hcur35]
    norm_num [inferredCharge, independentPair]
  have hest25_q4 : inferredCharge
      ((independentPair (2 / 5) (by norm_num) (by norm_num)).windowNoise (1 / 4) 1)
      ((independentPair (2 / 5) (by norm_num) (by norm_num)).current (1 / 4) 1)
      (independentPair (2 / 5) (by norm_num) (by norm_num)).p = 1 / 4 := by
    rw [hnoise25_q4, hcur25_q4]
    norm_num [inferredCharge, independentPair]
  refine ⟨hcur25, hcur35, by rw [hcur25, hcur35]; norm_num, hnoise25,
    by rw [hnoise35, hnoise25], hest25, hest35, ?_, ?_,
    dePicciotto1997FQHETest_consistent, dolev2008FQHETest_consistent⟩
  · rw [hest25]
    norm_num [Measurement.interval, depicciotto_1997_fqhe_quasiparticle_charge_third]
  · rw [hest25_q4]
    norm_num [Measurement.interval, dolev_2008_fqhe_quasiparticle_charge_quarter]

theorem fqhe_val_s1011_ninths_matches_derived
    (e h : ℝ) (he : e ≠ 0) (hh : h ≠ 0) :
    (pumpedCharge (2 / 9) e h / e) + (pumpedCharge (7 / 9) e h / e) = 1 ∧
    (pumpedCharge (1 / 9) e h / e) + (pumpedCharge (8 / 9) e h / e) = 1 ∧
    (pumpedCharge (1 / 3) e h / e) - (pumpedCharge (2 / 9) e h / e) = 1 / 9 ∧
    (pumpedCharge (7 / 9) e h / e) - (pumpedCharge (2 / 9) e h / e) = 5 / 9 ∧
    pumpedCharge (1 / 3) e h / e ∈
      laughlin_1983_fqhe_fractional_charge_third.interval ∧
    pumpedCharge (2 / 9) e h / e ∉
      laughlin_1983_fqhe_fractional_charge_third.interval ∧
    pumpedCharge (2 / 9) e h / e ∉
      depicciotto_1997_fqhe_quasiparticle_charge_third.interval ∧
    pumpedCharge (2 / 9) e h / e ∉
      dolev_2008_fqhe_quasiparticle_charge_quarter.interval ∧
    TestablePrediction.isConsistent (alpha := Laughlin1983FQHETest) ∧
    TestablePrediction.isConsistent (alpha := DePicciotto1997FQHETest) ∧
    TestablePrediction.isConsistent (alpha := Dolev2008FQHETest) := by
  have hp19 : pumpedCharge (1 / 9) e h / e = 1 / 9 := by
    rw [laughlin_pumped_charge (1 / 9) e h he hh]; field_simp
  have hp29 : pumpedCharge (2 / 9) e h / e = 2 / 9 := by
    rw [laughlin_pumped_charge (2 / 9) e h he hh]; field_simp
  have hp79 : pumpedCharge (7 / 9) e h / e = 7 / 9 := by
    rw [laughlin_pumped_charge (7 / 9) e h he hh]; field_simp
  have hp89 : pumpedCharge (8 / 9) e h / e = 8 / 9 := by
    rw [laughlin_pumped_charge (8 / 9) e h he hh]; field_simp
  rw [laughlin_third_quasiparticle_charge e h he hh, hp19, hp29, hp79, hp89]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_,
    laughlin1983FQHETest_consistent,
    dePicciotto1997FQHETest_consistent,
    dolev2008FQHETest_consistent⟩
  · norm_num [Measurement.interval, laughlin_1983_fqhe_fractional_charge_third]
  · norm_num [Measurement.interval, laughlin_1983_fqhe_fractional_charge_third]
  · norm_num [Measurement.interval, depicciotto_1997_fqhe_quasiparticle_charge_third]
  · norm_num [Measurement.interval, dolev_2008_fqhe_quasiparticle_charge_quarter]

theorem fqhe_val_s1011_sixth_pair_matches_derived :
    let M16 := independentPair (1 / 6) (by norm_num) (by norm_num)
    let M56 := independentPair (5 / 6) (by norm_num) (by norm_num)
    M16.current (1 / 3) 1 = 1 / 9 ∧
    M56.current (1 / 3) 1 = 5 / 9 ∧
    5 * M16.current (1 / 3) 1 = M56.current (1 / 3) 1 ∧
    M16.windowNoise (1 / 3) 1 = 5 / 81 ∧
    M56.windowNoise (1 / 3) 1 = M16.windowNoise (1 / 3) 1 ∧
    inferredCharge (M16.windowNoise (1 / 3) 1) (M16.current (1 / 3) 1) M16.p = 1 / 3 ∧
    inferredCharge (M56.windowNoise (1 / 3) 1) (M56.current (1 / 3) 1) M56.p = 1 / 3 ∧
    inferredCharge (M16.windowNoise (1 / 3) 1) (M16.current (1 / 3) 1) M16.p ∈
      depicciotto_1997_fqhe_quasiparticle_charge_third.interval ∧
    inferredCharge (M16.windowNoise (1 / 4) 1) (M16.current (1 / 4) 1) M16.p ∈
      dolev_2008_fqhe_quasiparticle_charge_quarter.interval ∧
    TestablePrediction.isConsistent (alpha := DePicciotto1997FQHETest) ∧
    TestablePrediction.isConsistent (alpha := Dolev2008FQHETest) := by
  dsimp
  have hcur16 : (independentPair (1 / 6) (by norm_num) (by norm_num)).current (1 / 3) 1 = 1 / 9 := by
    rw [Trials.current, Trials.mean_charge]
    norm_num [independentPair]
  have hcur56 : (independentPair (5 / 6) (by norm_num) (by norm_num)).current (1 / 3) 1 = 5 / 9 := by
    rw [Trials.current, Trials.mean_charge]
    norm_num [independentPair]
  have hnoise16 : (independentPair (1 / 6) (by norm_num) (by norm_num)).windowNoise (1 / 3) 1 = 5 / 81 := by
    rw [Trials.partition_noise, hcur16]
    norm_num [independentPair]
  have hnoise56 : (independentPair (5 / 6) (by norm_num) (by norm_num)).windowNoise (1 / 3) 1 = 5 / 81 := by
    rw [Trials.partition_noise, hcur56]
    norm_num [independentPair]
  have hcur16_q4 : (independentPair (1 / 6) (by norm_num) (by norm_num)).current (1 / 4) 1 = 1 / 12 := by
    rw [Trials.current, Trials.mean_charge]
    norm_num [independentPair]
  have hnoise16_q4 : (independentPair (1 / 6) (by norm_num) (by norm_num)).windowNoise (1 / 4) 1 = 5 / 144 := by
    rw [Trials.partition_noise, hcur16_q4]
    norm_num [independentPair]
  have hest16 : inferredCharge
      ((independentPair (1 / 6) (by norm_num) (by norm_num)).windowNoise (1 / 3) 1)
      ((independentPair (1 / 6) (by norm_num) (by norm_num)).current (1 / 3) 1)
      (independentPair (1 / 6) (by norm_num) (by norm_num)).p = 1 / 3 := by
    rw [hnoise16, hcur16]
    norm_num [inferredCharge, independentPair]
  have hest56 : inferredCharge
      ((independentPair (5 / 6) (by norm_num) (by norm_num)).windowNoise (1 / 3) 1)
      ((independentPair (5 / 6) (by norm_num) (by norm_num)).current (1 / 3) 1)
      (independentPair (5 / 6) (by norm_num) (by norm_num)).p = 1 / 3 := by
    rw [hnoise56, hcur56]
    norm_num [inferredCharge, independentPair]
  have hest16_q4 : inferredCharge
      ((independentPair (1 / 6) (by norm_num) (by norm_num)).windowNoise (1 / 4) 1)
      ((independentPair (1 / 6) (by norm_num) (by norm_num)).current (1 / 4) 1)
      (independentPair (1 / 6) (by norm_num) (by norm_num)).p = 1 / 4 := by
    rw [hnoise16_q4, hcur16_q4]
    norm_num [inferredCharge, independentPair]
  refine ⟨hcur16, hcur56, by rw [hcur16, hcur56]; norm_num, hnoise16,
    by rw [hnoise56, hnoise16], hest16, hest56, ?_, ?_,
    dePicciotto1997FQHETest_consistent, dolev2008FQHETest_consistent⟩
  · rw [hest16]
    norm_num [Measurement.interval, depicciotto_1997_fqhe_quasiparticle_charge_third]
  · rw [hest16_q4]
    norm_num [Measurement.interval, dolev_2008_fqhe_quasiparticle_charge_quarter]

assert_pure_kernel laughlin_fraction_matches_derived
assert_pure_kernel dolev_fraction_matches_derived
assert_pure_kernel fqhe_val_flux_pumping_bands_matches_derived
assert_pure_kernel fqhe_val_partition_noise_inference_matches_derived
assert_pure_kernel fqhe_val_w1_flux_pumping_charge_difference_matches_derived
assert_pure_kernel fqhe_val_w1_independent_pair_fano_ratio_matches_derived
assert_pure_kernel fqhe_val_s991_naive_filling_and_full_flux_exclusion_matches_derived
assert_pure_kernel fqhe_val_s991_partition_noise_quadratic_charge_scaling_matches_derived
assert_pure_kernel fqhe_val_s995_laughlin_odd_denominator_hierarchy_and_sum_rule_matches_derived
assert_pure_kernel fqhe_val_s995_asymmetric_transmission_invariance_and_excess_noise_matches_derived
assert_pure_kernel fqhe_val_s999_jain_hierarchy_flux_pumping_and_exclusion_matches_derived
assert_pure_kernel fqhe_val_s999_window_duration_invariance_and_third_transmission_matches_derived
assert_pure_kernel fqhe_val_s1003_jain_conjugate_hierarchy_and_nine_fifths_exclusion_matches_derived
assert_pure_kernel fqhe_val_s1003_fifth_transmission_conjugate_noise_and_charge_recovery_matches_derived
assert_pure_kernel fqhe_val_s1007_jain_three_sevenths_conjugate_hierarchy_and_exclusion_matches_derived
assert_pure_kernel fqhe_val_s1007_two_fifths_transmission_conjugate_noise_and_charge_recovery_matches_derived
assert_pure_kernel fqhe_val_s1011_ninths_matches_derived
assert_pure_kernel fqhe_val_s1011_sixth_pair_matches_derived
end FQHEPartitionNoiseBridge

end PhysProof
