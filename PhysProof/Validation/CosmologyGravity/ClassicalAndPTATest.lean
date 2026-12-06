import PhysProof.Validation.TestablePrediction
import PhysProof.Util.AssertPureKernel

/-! Classical GR + Pulsar Timing Array Tests — Three independent tests of GR in different regimes — Mercury perihelion precession. -/

set_option linter.style.longLine false
namespace PhysProof

def mercury_perihelion_residual : Measurement where
  experimentName := "Mercury perihelion gravitoelectric (1PN) term, PPN-fitted (Park 2017 Table 3)"
  source := "Park, Folkner, Konopliv et al., AJ 153, 121 (2017)"
  doi := "10.3847/1538-3881/aa5be2"
  year := 2017
  value := 429799 / 10000
  uncertainty := 9 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def nanograv_15yr_amplitude : Measurement where
  experimentName := "NANOGrav 15-yr stochastic GWB amplitude"
  source := "Agazie et al. (NANOGrav), ApJ Lett 951, L8 (2023)"
  doi := "10.3847/2041-8213/acdac6"
  year := 2023
  value := 24 / 10000000000000000
  uncertainty := 7 / 10000000000000000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def gw170817_chirp_mass : Measurement where
  experimentName := "GW170817 binary neutron star chirp mass"
  source := "Abbott et al. (LIGO-Virgo), PRL 119, 161101 (2017)"
  doi := "10.1103/PhysRevLett.119.161101"
  year := 2017
  value := 1188 / 1000
  uncertainty := 4 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem mercury_perihelion_residual_value :
    (mercury_perihelion_residual.value : ℝ) = 429799 / 10000 := by
  simp [mercury_perihelion_residual]

theorem nanograv_15yr_amplitude_value :
    (nanograv_15yr_amplitude.value : ℝ) = 24 / 10000000000000000 := by
  simp [nanograv_15yr_amplitude]

theorem gw170817_chirp_mass_value :
    (gw170817_chirp_mass.value : ℝ) = 1188 / 1000 := by
  simp [gw170817_chirp_mass]

inductive MercuryPerihelionTest : Type
inductive NANOGravGWBTest : Type
inductive GW170817ChirpMassTest : Type

noncomputable instance : TestablePrediction MercuryPerihelionTest where
  theoreticalBound := Set.Icc (425 / 10) (435 / 10)
  measurement := mercury_perihelion_residual

noncomputable instance : TestablePrediction NANOGravGWBTest where
  theoreticalBound :=
    Set.Icc (1 / 1000000000000000) (5 / 1000000000000000)
  measurement := nanograv_15yr_amplitude

noncomputable instance : TestablePrediction GW170817ChirpMassTest where
  theoreticalBound := Set.Icc (1 : ℚ) 2
  measurement := gw170817_chirp_mass

theorem mercuryPerihelionTest_consistent :
    TestablePrediction.isConsistent (alpha := MercuryPerihelionTest) := by
  change mercury_perihelion_residual.consistentWith
    (Set.Icc (425 / 10) (435 / 10))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [mercury_perihelion_residual] <;> norm_num

theorem nanoGravGWBTest_consistent :
    TestablePrediction.isConsistent (alpha := NANOGravGWBTest) := by
  change nanograv_15yr_amplitude.consistentWith
    (Set.Icc (1 / 1000000000000000) (5 / 1000000000000000))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [nanograv_15yr_amplitude] <;> norm_num

theorem gw170817ChirpMassTest_consistent :
    TestablePrediction.isConsistent (alpha := GW170817ChirpMassTest) := by
  change gw170817_chirp_mass.consistentWith (Set.Icc (1 : ℚ) 2)
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [gw170817_chirp_mass] <;> norm_num

theorem newtonian_mercury_falsified :
    ¬ (mercury_perihelion_residual.consistentWith
        (Set.Icc 0 (30 : ℚ))) := by
  intro hc
  have := (Measurement.consistentWith_Icc_iff _ _ _).mp hc
  simp [mercury_perihelion_residual] at this
  linarith

def sunGravParam_m3_s2 : ℚ := 132712440018 * 10 ^ 9

def mercurySemiMajorAxis_m : ℚ := 5790905 * 10 ^ 4

def mercuryEccentricity : ℚ := 2056306 / 10 ^ 7

def mercuryPeriod_days : ℚ := 879691 / 10 ^ 4

def speedOfLight_m_s : ℚ := 299792458

def julianCentury_days : ℚ := 36525

noncomputable def mercuryGRPrecession_arcsec_per_century : ℚ :=
  3888000 * sunGravParam_m3_s2 /
      (speedOfLight_m_s ^ 2 * mercurySemiMajorAxis_m *
        (1 - mercuryEccentricity ^ 2)) *
    (julianCentury_days / mercuryPeriod_days)

theorem mercuryGRPrecession_enclosure :
    (4298 / 100 : ℚ) < mercuryGRPrecession_arcsec_per_century ∧
    mercuryGRPrecession_arcsec_per_century < 42981 / 1000 := by
  constructor <;>
    · unfold mercuryGRPrecession_arcsec_per_century sunGravParam_m3_s2
        mercurySemiMajorAxis_m mercuryEccentricity mercuryPeriod_days
        speedOfLight_m_s julianCentury_days
      norm_num

theorem mercuryGRPrecession_in_asserted_band :
    (mercuryGRPrecession_arcsec_per_century : ℝ) ∈
      Set.Icc (425 / 10 : ℝ) (435 / 10) := by
  rw [Set.mem_Icc]
  obtain ⟨hlo, hhi⟩ := mercuryGRPrecession_enclosure
  constructor
  · have : (425 / 10 : ℝ) < mercuryGRPrecession_arcsec_per_century := by
      have := (Rat.cast_lt (K := ℝ)).mpr hlo
      push_cast at this ⊢; linarith
    linarith
  · have : (mercuryGRPrecession_arcsec_per_century : ℝ) < 435 / 10 := by
      have := (Rat.cast_lt (K := ℝ)).mpr hhi
      push_cast at this ⊢; linarith
    linarith

theorem mercuryGRPrecession_matches_measured :
    |(mercuryGRPrecession_arcsec_per_century : ℝ) -
        (mercury_perihelion_residual.value : ℝ)| <
      (mercury_perihelion_residual.uncertainty : ℝ) := by
  have hval : (mercury_perihelion_residual.value : ℝ) = 429799 / 10000 :=
    mercury_perihelion_residual_value
  have hunc : (mercury_perihelion_residual.uncertainty : ℝ) = 9 / 10000 := by
    simp [mercury_perihelion_residual]
  rw [hval, hunc, abs_lt]
  refine ⟨?_, ?_⟩ <;>
    · unfold mercuryGRPrecession_arcsec_per_century sunGravParam_m3_s2
        mercurySemiMajorAxis_m mercuryEccentricity mercuryPeriod_days
        speedOfLight_m_s julianCentury_days
      push_cast
      norm_num

theorem classical_and_pta_long_chain_cross_era_bundle :
    TestablePrediction.isConsistent (alpha := MercuryPerihelionTest) ∧
    TestablePrediction.isConsistent (alpha := NANOGravGWBTest) ∧
    TestablePrediction.isConsistent (alpha := GW170817ChirpMassTest) ∧
    ¬ mercury_perihelion_residual.consistentWith (Set.Icc 0 (30 : ℚ)) :=
  ⟨mercuryPerihelionTest_consistent,
   nanoGravGWBTest_consistent,
   gw170817ChirpMassTest_consistent,
   newtonian_mercury_falsified⟩

theorem gw170817_chirp_mass_envelope_derived
    (m1 m2 : ℝ)
    (h1lo : 117 / 100 ≤ m1) (h1hi : m1 ≤ 216 / 100)
    (h2lo : 117 / 100 ≤ m2) (h2hi : m2 ≤ 216 / 100) :
    1 ≤ (m1 * m2) ^ 3 / (m1 + m2) ∧ (m1 * m2) ^ 3 / (m1 + m2) ≤ 32 := by
  have hm1 : (0 : ℝ) < m1 := by linarith
  have hm2 : (0 : ℝ) < m2 := by linarith
  have hsum : (0 : ℝ) < m1 + m2 := by linarith
  have hlow : m1 + m2 ≤ (m1 * m2) ^ 3 := by
    have hp_lo : (117 / 200 : ℝ) * (m1 + m2) ≤ m1 * m2 := by
      nlinarith [mul_nonneg hm1.le (by linarith : (0 : ℝ) ≤ m2 - 117 / 100),
                 mul_nonneg hm2.le (by linarith : (0 : ℝ) ≤ m1 - 117 / 100)]
    have hb_lo : (0 : ℝ) ≤ (117 / 200 : ℝ) * (m1 + m2) :=
      mul_nonneg (by norm_num) (by linarith)
    have hcube_lo : ((117 / 200 : ℝ) * (m1 + m2)) ^ 3 ≤ (m1 * m2) ^ 3 :=
      pow_le_pow_left₀ hb_lo hp_lo 3
    have hs2 : (234 / 100 : ℝ) ^ 2 ≤ (m1 + m2) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    nlinarith [hcube_lo, hs2, hsum,
               mul_nonneg hsum.le
                 (by linarith [hs2] : (0 : ℝ) ≤ (m1 + m2) ^ 2 - (234 / 100) ^ 2)]
  have hup : (m1 * m2) ^ 3 ≤ 32 * (m1 + m2) := by
    have hp_hi : m1 * m2 ≤ (108 / 100 : ℝ) * (m1 + m2) := by
      nlinarith [mul_nonneg hm2.le (by linarith : (0 : ℝ) ≤ 216 / 100 - m1),
                 mul_nonneg hm1.le (by linarith : (0 : ℝ) ≤ 216 / 100 - m2)]
    have hprod_nn : (0 : ℝ) ≤ m1 * m2 := (mul_pos hm1 hm2).le
    have hcube_hi : (m1 * m2) ^ 3 ≤ ((108 / 100 : ℝ) * (m1 + m2)) ^ 3 :=
      pow_le_pow_left₀ hprod_nn hp_hi 3
    have hs2u : (m1 + m2) ^ 2 ≤ (432 / 100 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith [hcube_hi, hs2u, hsum,
               mul_nonneg hsum.le
                 (by linarith [hs2u] : (0 : ℝ) ≤ (432 / 100) ^ 2 - (m1 + m2) ^ 2)]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hsum]; linarith [hlow]
  · rw [div_le_iff₀ hsum]; linarith [hup]

theorem gw170817_chirp_lower_edge :
    (gw170817_chirp_mass.value : ℝ) - (gw170817_chirp_mass.uncertainty : ℝ)
      = 1184 / 1000 := by
  simp [gw170817_chirp_mass]; norm_num

theorem gw170817_total_mass_floor_derived
    (m1 m2 : ℝ) (hm1 : 0 < m1) (hm2 : 0 < m2)
    (hMc : ((1184 : ℝ) / 1000) ^ 5 ≤ (m1 * m2) ^ 3 / (m1 + m2)) :
    271 / 100 < m1 + m2 := by
  have hsum : (0 : ℝ) < m1 + m2 := by linarith
  have hamgm : 4 * (m1 * m2) ≤ (m1 + m2) ^ 2 := by
    nlinarith [sq_nonneg (m1 - m2)]
  have hprod_nn : (0 : ℝ) ≤ 4 * (m1 * m2) := by positivity
  have hcube : (4 * (m1 * m2)) ^ 3 ≤ ((m1 + m2) ^ 2) ^ 3 :=
    pow_le_pow_left₀ hprod_nn hamgm 3
  have h64 : 64 * (m1 * m2) ^ 3 ≤ (m1 + m2) ^ 6 := by
    calc 64 * (m1 * m2) ^ 3 = (4 * (m1 * m2)) ^ 3 := by ring
      _ ≤ ((m1 + m2) ^ 2) ^ 3 := hcube
      _ = (m1 + m2) ^ 6 := by ring
  have hMc' : ((1184 : ℝ) / 1000) ^ 5 * (m1 + m2) ≤ (m1 * m2) ^ 3 :=
    (le_div_iff₀ hsum).mp hMc
  have hfifth : 64 * ((1184 : ℝ) / 1000) ^ 5 ≤ (m1 + m2) ^ 5 := by
    have h6 : 64 * ((1184 : ℝ) / 1000) ^ 5 * (m1 + m2)
        ≤ (m1 + m2) ^ 5 * (m1 + m2) := by
      calc 64 * ((1184 : ℝ) / 1000) ^ 5 * (m1 + m2)
          ≤ 64 * (m1 * m2) ^ 3 := by linarith [hMc']
        _ ≤ (m1 + m2) ^ 6 := h64
        _ = (m1 + m2) ^ 5 * (m1 + m2) := by ring
    exact le_of_mul_le_mul_right h6 hsum
  by_contra hle
  push Not at hle
  have h5 : (m1 + m2) ^ 5 ≤ ((271 : ℝ) / 100) ^ 5 :=
    pow_le_pow_left₀ hsum.le hle 5
  have hcontra : (64 : ℝ) * (1184 / 1000) ^ 5 ≤ (271 / 100) ^ 5 :=
    le_trans hfifth h5
  norm_num at hcontra

theorem mercury_gr_precession_matches_derived :
    (mercuryGRPrecession_arcsec_per_century : ℝ) ∈ mercury_perihelion_residual.interval ∧
    (mercuryGRPrecession_arcsec_per_century : ℝ) ∈ Set.Icc (425 / 10 : ℝ) (435 / 10) ∧
    TestablePrediction.isConsistent (alpha := MercuryPerihelionTest) := by
  refine ⟨?_, mercuryGRPrecession_in_asserted_band, mercuryPerihelionTest_consistent⟩
  rw [Measurement.interval, Set.mem_Icc]
  have h := abs_lt.mp mercuryGRPrecession_matches_measured
  constructor <;> linarith [h.1, h.2]

theorem gw170817_chirp_and_total_mass_matches_derived :
    (∀ m1 m2 Mc : ℝ, 0 < m1 → 0 < m2 →
      Mc ∈ gw170817_chirp_mass.interval →
      (m1 * m2) ^ 3 / (m1 + m2) = Mc ^ 5 →
      271 / 100 < m1 + m2 ∧ Mc ∈ Set.Icc (1 : ℝ) 2) ∧
    TestablePrediction.isConsistent (alpha := GW170817ChirpMassTest) := by
  refine ⟨?_, gw170817ChirpMassTest_consistent⟩
  intro m1 m2 Mc hm1 hm2 hMc hEq
  have hMc_bounds : (1184 / 1000 : ℝ) ≤ Mc ∧ Mc ≤ 1192 / 1000 := by
    rw [Measurement.interval, Set.mem_Icc] at hMc
    simp only [gw170817_chirp_mass] at hMc
    constructor <;> linarith [hMc.1, hMc.2]
  have hpow5 : ((1184 : ℝ) / 1000) ^ 5 ≤ (m1 * m2) ^ 3 / (m1 + m2) := by
    rw [hEq]
    exact pow_le_pow_left₀ (by norm_num) hMc_bounds.1 5
  refine ⟨gw170817_total_mass_floor_derived m1 m2 hm1 hm2 hpow5, ?_⟩
  rw [Set.mem_Icc]
  constructor <;> linarith [hMc_bounds.1, hMc_bounds.2]

noncomputable def pta_w6_ppnFactor (beta gamma : ℝ) : ℝ :=
  (2 - beta + 2 * gamma) / 3

theorem pta_w6_mercury_ppn_factor_matches_derived :
    pta_w6_ppnFactor 1 1 = 1 ∧
    (∀ beta gamma : ℝ,
      -66 / 10 ^ 6 ≤ beta - 1 → beta - 1 ≤ 12 / 10 ^ 6 →
      -2 / 10 ^ 6 ≤ gamma - 1 → gamma - 1 ≤ 44 / 10 ^ 6 →
      |pta_w6_ppnFactor beta gamma - 1| ≤ 52 / 10 ^ 6 ∧
      pta_w6_ppnFactor beta gamma * (mercuryGRPrecession_arcsec_per_century : ℝ) ∈
        TestablePrediction.theoreticalBound (alpha := MercuryPerihelionTest) ∧
      |pta_w6_ppnFactor beta gamma * (mercuryGRPrecession_arcsec_per_century : ℝ) -
        (mercury_perihelion_residual.value : ℝ)| <
        4 * (mercury_perihelion_residual.uncertainty : ℝ)) := by
  refine ⟨by unfold pta_w6_ppnFactor; norm_num, ?_⟩
  intro beta gamma hb_lo hb_hi hg_lo hg_hi
  have hppn_lo : -16 / 10 ^ 6 ≤ pta_w6_ppnFactor beta gamma - 1 := by
    unfold pta_w6_ppnFactor
    linarith
  have hppn_hi : pta_w6_ppnFactor beta gamma - 1 ≤ 52 / 10 ^ 6 := by
    unfold pta_w6_ppnFactor
    linarith
  obtain ⟨hgr_lo_q, hgr_hi_q⟩ := mercuryGRPrecession_enclosure
  have hgr_lo : (4298 / 100 : ℝ) < (mercuryGRPrecession_arcsec_per_century : ℝ) := by
    have := (Rat.cast_lt (K := ℝ)).mpr hgr_lo_q
    push_cast at this ⊢
    linarith
  have hgr_hi : (mercuryGRPrecession_arcsec_per_century : ℝ) < 42981 / 1000 := by
    have := (Rat.cast_lt (K := ℝ)).mpr hgr_hi_q
    push_cast at this ⊢
    linarith
  have hval : (mercury_perihelion_residual.value : ℝ) = 429799 / 10000 :=
    mercury_perihelion_residual_value
  have hunc : (mercury_perihelion_residual.uncertainty : ℝ) = 9 / 10000 := by
    simp [mercury_perihelion_residual]
  refine ⟨abs_le.mpr ⟨by linarith, hppn_hi⟩, ?_, ?_⟩
  · change _ ∈ Set.Icc (425 / 10 : ℝ) (435 / 10)
    rw [Set.mem_Icc]
    constructor <;> nlinarith
  · rw [hval, hunc, abs_lt]
    constructor <;> nlinarith

theorem pta_w6_equal_mass_bns_and_gwb_matches_derived :
    (∀ m : ℝ, 1361 / 1000 ≤ m → m ≤ 1368 / 1000 →
      (m * m) ^ 3 / (m + m) = m ^ 5 / 2 ∧
      ((1184 : ℝ) / 1000) ^ 5 ≤ (m * m) ^ 3 / (m + m) ∧
      (m * m) ^ 3 / (m + m) ≤ ((1192 : ℝ) / 1000) ^ 5 ∧
      271 / 100 < m + m) ∧
    (∀ A : ℝ, A ∈ nanograv_15yr_amplitude.interval →
      A ∈ TestablePrediction.theoreticalBound (alpha := NANOGravGWBTest) ∧
      (1 / 1000000000000000 : ℝ) ^ 3 ≤ 4 * A ^ 3 ∧
      4 * A ^ 3 ≤ (5 / 1000000000000000 : ℝ) ^ 3) := by
  refine ⟨?_, ?_⟩
  · intro m hmlo hmhi
    have hm_pos : (0 : ℝ) < m := by linarith
    have heq : (m * m) ^ 3 / (m + m) = m ^ 5 / 2 := by
      have h2m : m + m ≠ 0 := by linarith
      field_simp
      ring
    have hm5_lo : ((1361 : ℝ) / 1000) ^ 5 ≤ m ^ 5 :=
      pow_le_pow_left₀ (by norm_num) hmlo 5
    have hm5_hi : m ^ 5 ≤ ((1368 : ℝ) / 1000) ^ 5 :=
      pow_le_pow_left₀ hm_pos.le hmhi 5
    have hlo : ((1184 : ℝ) / 1000) ^ 5 ≤ (m * m) ^ 3 / (m + m) := by
      rw [heq]; linarith [hm5_lo]
    have hhi : (m * m) ^ 3 / (m + m) ≤ ((1192 : ℝ) / 1000) ^ 5 := by
      rw [heq]; linarith [hm5_hi]
    exact ⟨heq, hlo, hhi, gw170817_total_mass_floor_derived m m hm_pos hm_pos hlo⟩
  · intro A hA
    have hmem : A ∈ TestablePrediction.theoreticalBound (alpha := NANOGravGWBTest) :=
      nanoGravGWBTest_consistent hA
    rw [Measurement.interval, Set.mem_Icc] at hA
    simp only [nanograv_15yr_amplitude] at hA
    have hA_lo : (17 / 10000000000000000 : ℝ) ≤ A := by linarith [hA.1]
    have hA_hi : A ≤ 31 / 10000000000000000 := by linarith [hA.2]
    have hA3_lo : (17 / 10000000000000000 : ℝ) ^ 3 ≤ A ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hA_lo 3
    have hA3_hi : A ^ 3 ≤ (31 / 10000000000000000 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by linarith) hA_hi 3
    exact ⟨hmem, by linarith [hA3_lo], by linarith [hA3_hi]⟩

noncomputable def pta_s987_mercuryGRPerOrbit_arcsec : ℚ :=
  3888000 * sunGravParam_m3_s2 /
    (speedOfLight_m_s ^ 2 * mercurySemiMajorAxis_m * (1 - mercuryEccentricity ^ 2))

noncomputable def pta_s987_mercuryOrbitsPerCentury : ℚ :=
  julianCentury_days / mercuryPeriod_days

noncomputable def pta_s987_symmetricMassRatio (m1 m2 : ℝ) : ℝ :=
  m1 * m2 / (m1 + m2) ^ 2

theorem pta_s987_mercury_per_orbit_decomposition_matches_derived :
    mercuryGRPrecession_arcsec_per_century =
      pta_s987_mercuryGRPerOrbit_arcsec * pta_s987_mercuryOrbitsPerCentury ∧
    (1035 / 10000 : ℚ) < pta_s987_mercuryGRPerOrbit_arcsec ∧
    pta_s987_mercuryGRPerOrbit_arcsec < 1036 / 10000 ∧
    (4152 / 10 : ℚ) < pta_s987_mercuryOrbitsPerCentury ∧
    pta_s987_mercuryOrbitsPerCentury < 4153 / 10 ∧
    ((pta_s987_mercuryGRPerOrbit_arcsec * pta_s987_mercuryOrbitsPerCentury : ℚ) : ℝ) ∈
      mercury_perihelion_residual.interval := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, mercury_gr_precession_matches_derived.1⟩
  · unfold pta_s987_mercuryGRPerOrbit_arcsec sunGravParam_m3_s2
      mercurySemiMajorAxis_m mercuryEccentricity speedOfLight_m_s
    norm_num
  · unfold pta_s987_mercuryGRPerOrbit_arcsec sunGravParam_m3_s2
      mercurySemiMajorAxis_m mercuryEccentricity speedOfLight_m_s
    norm_num
  · unfold pta_s987_mercuryOrbitsPerCentury julianCentury_days mercuryPeriod_days
    norm_num
  · unfold pta_s987_mercuryOrbitsPerCentury julianCentury_days mercuryPeriod_days
    norm_num

theorem pta_s987_symmetric_mass_ratio_chirp_matches_derived :
    (∀ m : ℝ, m ≠ 0 → pta_s987_symmetricMassRatio m m = 1 / 4) ∧
    (∀ m1 m2 : ℝ, 0 < m1 → 0 < m2 →
      0 < pta_s987_symmetricMassRatio m1 m2 ∧
      pta_s987_symmetricMassRatio m1 m2 ≤ 1 / 4 ∧
      (m1 * m2) ^ 3 / (m1 + m2) =
        (pta_s987_symmetricMassRatio m1 m2) ^ 3 * (m1 + m2) ^ 5) ∧
    (∀ m1 m2 Mc : ℝ, 0 < m1 → 0 < m2 →
      Mc ∈ gw170817_chirp_mass.interval →
      (pta_s987_symmetricMassRatio m1 m2) ^ 3 * (m1 + m2) ^ 5 = Mc ^ 5 →
      271 / 100 < m1 + m2) ∧
    TestablePrediction.isConsistent (alpha := GW170817ChirpMassTest) := by
  have hsym_id : ∀ m1 m2 : ℝ, 0 < m1 → 0 < m2 →
      (m1 * m2) ^ 3 / (m1 + m2) =
        (pta_s987_symmetricMassRatio m1 m2) ^ 3 * (m1 + m2) ^ 5 := by
    intro m1 m2 hm1 hm2
    have hsum : m1 + m2 ≠ 0 := by linarith
    unfold pta_s987_symmetricMassRatio
    field_simp
  refine ⟨?_, ?_, ?_, gw170817ChirpMassTest_consistent⟩
  · intro m hm
    unfold pta_s987_symmetricMassRatio
    have h2m : m + m ≠ 0 := by
      intro h0
      apply hm
      linarith
    field_simp
    ring
  · intro m1 m2 hm1 hm2
    have hsq : 0 < (m1 + m2) ^ 2 := by positivity
    refine ⟨by unfold pta_s987_symmetricMassRatio; positivity, ?_, hsym_id m1 m2 hm1 hm2⟩
    unfold pta_s987_symmetricMassRatio
    rw [div_le_iff₀ hsq]
    nlinarith [sq_nonneg (m1 - m2)]
  · intro m1 m2 Mc hm1 hm2 hMc hEq
    have hEq' : (m1 * m2) ^ 3 / (m1 + m2) = Mc ^ 5 := by
      rw [hsym_id m1 m2 hm1 hm2, hEq]
    exact (gw170817_chirp_and_total_mass_matches_derived.1 m1 m2 Mc hm1 hm2 hMc hEq').1

noncomputable def pta_s991_mercurySemiLatusRectum_m : ℚ :=
  mercurySemiMajorAxis_m * (1 - mercuryEccentricity ^ 2)

noncomputable def pta_s991_solarGravitationalRadius_m : ℚ :=
  sunGravParam_m3_s2 / speedOfLight_m_s ^ 2

noncomputable def pta_s991_reducedMass (m1 m2 : ℝ) : ℝ :=
  m1 * m2 / (m1 + m2)

theorem pta_s991_mercury_semi_latus_rectum_and_schwarzschild_ratio_matches_derived :
    pta_s987_mercuryGRPerOrbit_arcsec =
      3888000 * (pta_s991_solarGravitationalRadius_m / pta_s991_mercurySemiLatusRectum_m) ∧
    (147662 / 100 : ℚ) < pta_s991_solarGravitationalRadius_m ∧
    pta_s991_solarGravitationalRadius_m < 147663 / 100 ∧
    (55460 * 10 ^ 6 : ℚ) < pta_s991_mercurySemiLatusRectum_m ∧
    pta_s991_mercurySemiLatusRectum_m < 55461 * 10 ^ 6 ∧
    TestablePrediction.isConsistent (alpha := MercuryPerihelionTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, mercuryPerihelionTest_consistent⟩
  · unfold pta_s987_mercuryGRPerOrbit_arcsec pta_s991_solarGravitationalRadius_m
      pta_s991_mercurySemiLatusRectum_m sunGravParam_m3_s2 speedOfLight_m_s
      mercurySemiMajorAxis_m mercuryEccentricity
    norm_num
  · unfold pta_s991_solarGravitationalRadius_m sunGravParam_m3_s2 speedOfLight_m_s
    norm_num
  · unfold pta_s991_solarGravitationalRadius_m sunGravParam_m3_s2 speedOfLight_m_s
    norm_num
  · unfold pta_s991_mercurySemiLatusRectum_m mercurySemiMajorAxis_m mercuryEccentricity
    norm_num
  · unfold pta_s991_mercurySemiLatusRectum_m mercurySemiMajorAxis_m mercuryEccentricity
    norm_num

theorem pta_s991_chirp_mass_reduced_mass_decomposition_and_nanograv_strain_matches_derived :
    (∀ m1 m2 : ℝ, 0 < m1 → 0 < m2 →
      pta_s991_reducedMass m1 m2 = pta_s987_symmetricMassRatio m1 m2 * (m1 + m2) ∧
      (m1 * m2) ^ 3 / (m1 + m2) =
        (pta_s991_reducedMass m1 m2) ^ 3 * (m1 + m2) ^ 2) ∧
    (∀ m : ℝ, 1361 / 1000 ≤ m → m ≤ 1368 / 1000 →
      pta_s991_reducedMass m m = m / 2 ∧
      pta_s991_reducedMass m m ∈ Set.Icc (1361 / 2000 : ℝ) (1368 / 2000)) ∧
    (∀ A ∈ nanograv_15yr_amplitude.interval,
      A ^ 2 ∈ Set.Icc ((17 / 10 ^ 16 : ℝ) ^ 2) ((31 / 10 ^ 16 : ℝ) ^ 2)) ∧
    TestablePrediction.isConsistent (alpha := GW170817ChirpMassTest) ∧
    TestablePrediction.isConsistent (alpha := NANOGravGWBTest) := by
  refine ⟨?_, ?_, ?_, gw170817ChirpMassTest_consistent, nanoGravGWBTest_consistent⟩
  · intro m1 m2 hm1 hm2
    have hsum : m1 + m2 ≠ 0 := by linarith
    unfold pta_s991_reducedMass pta_s987_symmetricMassRatio
    constructor <;> field_simp
  · intro m hmlo hmhi
    have h2m : m + m ≠ 0 := by linarith
    have hred : pta_s991_reducedMass m m = m / 2 := by
      unfold pta_s991_reducedMass
      field_simp [h2m]
      ring
    refine ⟨hred, ?_⟩
    rw [hred, Set.mem_Icc]
    constructor <;> linarith
  · intro A hA
    rw [Measurement.interval, Set.mem_Icc] at hA
    simp only [nanograv_15yr_amplitude] at hA
    have hA_lo : (17 / 10 ^ 16 : ℝ) ≤ A := by linarith [hA.1]
    have hA_hi : A ≤ 31 / 10 ^ 16 := by linarith [hA.2]
    rw [Set.mem_Icc]
    exact ⟨pow_le_pow_left₀ (by norm_num) hA_lo 2,
      pow_le_pow_left₀ (by linarith [hA_lo]) hA_hi 2⟩

noncomputable def pta_s995_mercuryPerihelion_m : ℚ :=
  mercurySemiMajorAxis_m * (1 - mercuryEccentricity)

noncomputable def pta_s995_mercuryAphelion_m : ℚ :=
  mercurySemiMajorAxis_m * (1 + mercuryEccentricity)

noncomputable def pta_s995_massAsymmetry (m1 m2 : ℝ) : ℝ :=
  (m1 - m2) / (m1 + m2)

theorem pta_s995_mercury_apsidal_geometry_and_semi_latus_matches_derived :
    pta_s995_mercuryPerihelion_m * pta_s995_mercuryAphelion_m =
      mercurySemiMajorAxis_m * pta_s991_mercurySemiLatusRectum_m ∧
    (pta_s995_mercuryPerihelion_m + pta_s995_mercuryAphelion_m) / 2 =
      mercurySemiMajorAxis_m ∧
    pta_s995_mercuryPerihelion_m ∈ Set.Icc (46001 * 10 ^ 6 : ℚ) (46002 * 10 ^ 6) ∧
    pta_s995_mercuryAphelion_m ∈ Set.Icc (69816 * 10 ^ 6 : ℚ) (69817 * 10 ^ 6) ∧
    TestablePrediction.isConsistent (alpha := MercuryPerihelionTest) := by
  refine ⟨?_, ?_, ?_, ?_, mercuryPerihelionTest_consistent⟩
  · unfold pta_s995_mercuryPerihelion_m pta_s995_mercuryAphelion_m
      pta_s991_mercurySemiLatusRectum_m
    ring
  · unfold pta_s995_mercuryPerihelion_m pta_s995_mercuryAphelion_m
    ring
  · rw [Set.mem_Icc]
    unfold pta_s995_mercuryPerihelion_m mercurySemiMajorAxis_m mercuryEccentricity
    norm_num
  · rw [Set.mem_Icc]
    unfold pta_s995_mercuryAphelion_m mercurySemiMajorAxis_m mercuryEccentricity
    norm_num

theorem pta_s995_pn_mass_asymmetry_identity_and_pta_snr_matches_derived :
    (∀ m1 m2 : ℝ, m1 + m2 ≠ 0 →
      1 - 4 * pta_s987_symmetricMassRatio m1 m2 = (pta_s995_massAsymmetry m1 m2) ^ 2) ∧
    (∀ m : ℝ, pta_s995_massAsymmetry m m = 0) ∧
    nanograv_15yr_amplitude.uncertainty / nanograv_15yr_amplitude.value = 7 / 24 ∧
    (7 / 24 : ℚ) ∈ Set.Icc (29 / 100 : ℚ) (30 / 100) ∧
    gw170817_chirp_mass.uncertainty / gw170817_chirp_mass.value = 1 / 297 ∧
    (1 / 297 : ℚ) ∈ Set.Icc (33 / 10000 : ℚ) (34 / 10000) ∧
    TestablePrediction.isConsistent (alpha := GW170817ChirpMassTest) ∧
    TestablePrediction.isConsistent (alpha := NANOGravGWBTest) := by
  refine ⟨?_, ?_,
          by norm_num [nanograv_15yr_amplitude],
          by rw [Set.mem_Icc]; norm_num,
          by norm_num [gw170817_chirp_mass],
          by rw [Set.mem_Icc]; norm_num,
          gw170817ChirpMassTest_consistent,
          nanoGravGWBTest_consistent⟩
  · intro m1 m2 hsum
    unfold pta_s987_symmetricMassRatio pta_s995_massAsymmetry
    field_simp [hsum]
    ring
  · intro m
    unfold pta_s995_massAsymmetry
    ring

def pta_s999_mercuryLinearEccentricity_m : ℚ :=
  mercurySemiMajorAxis_m * mercuryEccentricity

noncomputable def pta_s999_mercuryApsidalRatio : ℚ :=
  pta_s995_mercuryAphelion_m / pta_s995_mercuryPerihelion_m

theorem pta_s999_mercury_linear_eccentricity_and_apsidal_ratio_matches_derived :
    (pta_s995_mercuryAphelion_m - pta_s995_mercuryPerihelion_m) / 2 =
      pta_s999_mercuryLinearEccentricity_m ∧
    mercurySemiMajorAxis_m * pta_s991_mercurySemiLatusRectum_m =
      mercurySemiMajorAxis_m ^ 2 - pta_s999_mercuryLinearEccentricity_m ^ 2 ∧
    pta_s999_mercuryApsidalRatio =
      (1 + mercuryEccentricity) / (1 - mercuryEccentricity) ∧
    pta_s999_mercuryApsidalRatio ∈ Set.Icc (1517 / 1000 : ℚ) (1518 / 1000) ∧
    pta_s999_mercuryLinearEccentricity_m ∈
      Set.Icc (1190 * 10 ^ 7 : ℚ) (1191 * 10 ^ 7) ∧
    TestablePrediction.isConsistent (alpha := MercuryPerihelionTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, mercuryPerihelionTest_consistent⟩
  · unfold pta_s995_mercuryAphelion_m pta_s995_mercuryPerihelion_m
      pta_s999_mercuryLinearEccentricity_m
    ring
  · unfold pta_s991_mercurySemiLatusRectum_m pta_s999_mercuryLinearEccentricity_m
    ring
  · unfold pta_s999_mercuryApsidalRatio pta_s995_mercuryAphelion_m
      pta_s995_mercuryPerihelion_m mercurySemiMajorAxis_m mercuryEccentricity
    norm_num
  · rw [Set.mem_Icc]
    unfold pta_s999_mercuryApsidalRatio pta_s995_mercuryAphelion_m
      pta_s995_mercuryPerihelion_m mercurySemiMajorAxis_m mercuryEccentricity
    norm_num
  · rw [Set.mem_Icc]
    unfold pta_s999_mercuryLinearEccentricity_m mercurySemiMajorAxis_m mercuryEccentricity
    norm_num

theorem pta_s999_pn_mass_ratio_identities_and_bns_uncertainty_matches_derived :
    (∀ m1 m2 : ℝ, m1 + m2 ≠ 0 →
      (m1 + m2) * (1 + pta_s995_massAsymmetry m1 m2) / 2 = m1 ∧
      (m1 + m2) * (1 - pta_s995_massAsymmetry m1 m2) / 2 = m2) ∧
    (∀ m1 m2 : ℝ, m1 + m2 ≠ 0 →
      4 * pta_s991_reducedMass m1 m2 =
        (m1 + m2) * (1 - (pta_s995_massAsymmetry m1 m2) ^ 2)) ∧
    (∀ m1 m2 : ℝ, pta_s995_massAsymmetry m2 m1 = -pta_s995_massAsymmetry m1 m2) ∧
    gw170817_chirp_mass.value / gw170817_chirp_mass.uncertainty = 297 ∧
    nanograv_15yr_amplitude.value / nanograv_15yr_amplitude.uncertainty = 24 / 7 ∧
    TestablePrediction.isConsistent (alpha := GW170817ChirpMassTest) ∧
    TestablePrediction.isConsistent (alpha := NANOGravGWBTest) := by
  refine ⟨?_, ?_, ?_,
          by norm_num [gw170817_chirp_mass],
          by norm_num [nanograv_15yr_amplitude],
          gw170817ChirpMassTest_consistent,
          nanoGravGWBTest_consistent⟩
  · intro m1 m2 hsum
    unfold pta_s995_massAsymmetry
    constructor <;> (field_simp [hsum]; ring)
  · intro m1 m2 hsum
    unfold pta_s991_reducedMass pta_s995_massAsymmetry
    field_simp [hsum]
    ring
  · intro m1 m2
    unfold pta_s995_massAsymmetry
    ring

noncomputable def pta_s1003_mercuryHarmonicMeanRadius_m : ℚ :=
  2 * pta_s995_mercuryPerihelion_m * pta_s995_mercuryAphelion_m /
    (pta_s995_mercuryPerihelion_m + pta_s995_mercuryAphelion_m)

def pta_s1003_componentMassSumSq (m1 m2 : ℝ) : ℝ :=
  m1 ^ 2 + m2 ^ 2

theorem pta_s1003_mercury_harmonic_mean_and_apsidal_inversion_matches_derived :
    (∀ a e : ℝ, a ≠ 0 →
      2 * (a * (1 - e)) * (a * (1 + e)) / (a * (1 - e) + a * (1 + e)) =
        a * (1 - e ^ 2)) ∧
    pta_s1003_mercuryHarmonicMeanRadius_m = pta_s991_mercurySemiLatusRectum_m ∧
    (pta_s999_mercuryApsidalRatio - 1) / (pta_s999_mercuryApsidalRatio + 1) =
      mercuryEccentricity ∧
    (pta_s999_mercuryApsidalRatio - 1 =
       2 * mercuryEccentricity / (1 - mercuryEccentricity) ∧
     pta_s999_mercuryApsidalRatio - 1 ∈ Set.Icc (517 / 1000 : ℚ) (518 / 1000)) ∧
    (mercury_perihelion_residual.value / mercury_perihelion_residual.uncertainty = 429799 / 9 ∧
     (429799 / 9 : ℚ) ∈ Set.Icc (47755 : ℚ) 47756) ∧
    TestablePrediction.isConsistent (alpha := MercuryPerihelionTest) := by
  refine ⟨?_,
          by unfold pta_s1003_mercuryHarmonicMeanRadius_m pta_s995_mercuryPerihelion_m
               pta_s995_mercuryAphelion_m pta_s991_mercurySemiLatusRectum_m
               mercurySemiMajorAxis_m mercuryEccentricity; norm_num,
          by unfold pta_s999_mercuryApsidalRatio pta_s995_mercuryAphelion_m
               pta_s995_mercuryPerihelion_m mercurySemiMajorAxis_m mercuryEccentricity; norm_num,
          ⟨by unfold pta_s999_mercuryApsidalRatio pta_s995_mercuryAphelion_m
                pta_s995_mercuryPerihelion_m mercurySemiMajorAxis_m mercuryEccentricity; norm_num,
           by rw [Set.mem_Icc]; unfold pta_s999_mercuryApsidalRatio pta_s995_mercuryAphelion_m
                pta_s995_mercuryPerihelion_m mercurySemiMajorAxis_m mercuryEccentricity; norm_num⟩,
          ⟨by norm_num [mercury_perihelion_residual],
           by rw [Set.mem_Icc]; norm_num⟩,
          mercuryPerihelionTest_consistent⟩
  intro a e ha
  have hden : a * (1 - e) + a * (1 + e) = 2 * a := by ring
  rw [hden]
  field_simp [ha]
  try ring

theorem pta_s1003_component_mass_sum_sq_and_nanograv_dynamic_range_matches_derived :
    (∀ m1 m2 : ℝ, m1 + m2 ≠ 0 →
      pta_s1003_componentMassSumSq m1 m2 / (m1 + m2) ^ 2 =
        1 - 2 * pta_s987_symmetricMassRatio m1 m2 ∧
      pta_s1003_componentMassSumSq m1 m2 / (m1 + m2) ^ 2 =
        (1 + (pta_s995_massAsymmetry m1 m2) ^ 2) / 2) ∧
    (∀ m ∈ gw170817_chirp_mass.interval,
      pta_s1003_componentMassSumSq m m ∈
        Set.Icc (2803712 / 1000000 : ℝ) (2841728 / 1000000)) ∧
    ((nanograv_15yr_amplitude.value + nanograv_15yr_amplitude.uncertainty) /
       (nanograv_15yr_amplitude.value - nanograv_15yr_amplitude.uncertainty) = 31 / 17 ∧
     (31 / 17 : ℝ) ∈ Set.Icc (182 / 100 : ℝ) (183 / 100)) ∧
    TestablePrediction.isConsistent (alpha := GW170817ChirpMassTest) ∧
    TestablePrediction.isConsistent (alpha := NANOGravGWBTest) := by
  refine ⟨?_, ?_,
          ⟨by norm_num [nanograv_15yr_amplitude],
           by rw [Set.mem_Icc]; norm_num⟩,
          gw170817ChirpMassTest_consistent,
          nanoGravGWBTest_consistent⟩
  · intro m1 m2 hsum
    unfold pta_s1003_componentMassSumSq pta_s987_symmetricMassRatio pta_s995_massAsymmetry
    constructor <;> (field_simp [hsum]; try ring)
  · intro m hm
    rw [Measurement.interval, Set.mem_Icc] at hm
    simp only [gw170817_chirp_mass] at hm
    norm_num at hm
    rw [Set.mem_Icc]
    unfold pta_s1003_componentMassSumSq
    constructor <;> nlinarith [hm.1, hm.2]

def pta_s1007_mercurySemiMinorAxisSq_m2 : ℚ :=
  mercurySemiMajorAxis_m ^ 2 * (1 - mercuryEccentricity ^ 2)

def pta_s1007_componentMassCubeSum (m1 m2 : ℝ) : ℝ :=
  m1 ^ 3 + m2 ^ 3

theorem pta_s1007_mercury_semi_minor_axis_sq_and_reciprocal_apsides_matches_derived :
    (∀ a e : ℝ, a ≠ 0 → 1 - e ≠ 0 → 1 + e ≠ 0 →
      1 / (a * (1 - e)) + 1 / (a * (1 + e)) = 2 / (a * (1 - e ^ 2))) ∧
    pta_s1007_mercurySemiMinorAxisSq_m2 =
      pta_s995_mercuryPerihelion_m * pta_s995_mercuryAphelion_m ∧
    pta_s1007_mercurySemiMinorAxisSq_m2 =
      mercurySemiMajorAxis_m * pta_s991_mercurySemiLatusRectum_m ∧
    1 / pta_s995_mercuryPerihelion_m + 1 / pta_s995_mercuryAphelion_m =
      2 / pta_s991_mercurySemiLatusRectum_m ∧
    pta_s1007_mercurySemiMinorAxisSq_m2 ∈
      Set.Icc (3211 * 10 ^ 18 : ℚ) (3212 * 10 ^ 18) ∧
    ((mercury_perihelion_residual.value + mercury_perihelion_residual.uncertainty) /
       (mercury_perihelion_residual.value - mercury_perihelion_residual.uncertainty) =
       214904 / 214895 ∧
     (214904 / 214895 : ℚ) ∈ Set.Icc (1 : ℚ) (10001 / 10000)) ∧
    TestablePrediction.isConsistent (alpha := MercuryPerihelionTest) := by
  refine ⟨?_,
          by unfold pta_s1007_mercurySemiMinorAxisSq_m2 pta_s995_mercuryPerihelion_m
               pta_s995_mercuryAphelion_m; ring,
          by unfold pta_s1007_mercurySemiMinorAxisSq_m2 pta_s991_mercurySemiLatusRectum_m; ring,
          by unfold pta_s995_mercuryPerihelion_m pta_s995_mercuryAphelion_m
               pta_s991_mercurySemiLatusRectum_m mercurySemiMajorAxis_m mercuryEccentricity; norm_num,
          by rw [Set.mem_Icc]; unfold pta_s1007_mercurySemiMinorAxisSq_m2
               mercurySemiMajorAxis_m mercuryEccentricity; norm_num,
          ⟨by norm_num [mercury_perihelion_residual],
           by rw [Set.mem_Icc]; norm_num⟩,
          mercuryPerihelionTest_consistent⟩
  intro a e ha h1me h1pe
  have h1e2 : 1 - e ^ 2 = (1 - e) * (1 + e) := by ring
  rw [h1e2]
  have ha1 : a * (1 - e) ≠ 0 := mul_ne_zero ha h1me
  have ha2 : a * (1 + e) ≠ 0 := mul_ne_zero ha h1pe
  have ha12 : a * ((1 - e) * (1 + e)) ≠ 0 := mul_ne_zero ha (mul_ne_zero h1me h1pe)
  field_simp [ha, h1me, h1pe, ha1, ha2, ha12]
  ring

theorem pta_s1007_component_mass_cube_sum_and_bns_dynamic_range_matches_derived :
    (∀ m1 m2 : ℝ, m1 + m2 ≠ 0 →
      pta_s1007_componentMassCubeSum m1 m2 / (m1 + m2) ^ 3 =
        1 - 3 * pta_s987_symmetricMassRatio m1 m2 ∧
      pta_s1007_componentMassCubeSum m1 m2 / (m1 + m2) ^ 3 =
        (1 + 3 * (pta_s995_massAsymmetry m1 m2) ^ 2) / 4) ∧
    ((gw170817_chirp_mass.value + gw170817_chirp_mass.uncertainty) /
       (gw170817_chirp_mass.value - gw170817_chirp_mass.uncertainty) = 149 / 148 ∧
     (149 / 148 : ℚ) ∈ Set.Icc (1006 / 1000 : ℚ) (1007 / 1000)) ∧
    ((nanograv_15yr_amplitude.value / nanograv_15yr_amplitude.uncertainty) ^ 2 = 576 / 49 ∧
     (576 / 49 : ℚ) ∈ Set.Icc (1175 / 100 : ℚ) (1176 / 100)) ∧
    TestablePrediction.isConsistent (alpha := GW170817ChirpMassTest) ∧
    TestablePrediction.isConsistent (alpha := NANOGravGWBTest) := by
  refine ⟨?_,
          ⟨by norm_num [gw170817_chirp_mass],
           by rw [Set.mem_Icc]; norm_num⟩,
          ⟨by norm_num [nanograv_15yr_amplitude],
           by rw [Set.mem_Icc]; norm_num⟩,
          gw170817ChirpMassTest_consistent,
          nanoGravGWBTest_consistent⟩
  intro m1 m2 hsum
  unfold pta_s1007_componentMassCubeSum pta_s987_symmetricMassRatio pta_s995_massAsymmetry
  constructor <;> (field_simp [hsum]; ring)

theorem pta_s1011_apsidal_diff_matches_derived :
    (∀ a e : ℝ, (a * (1 + e)) ^ 2 - (a * (1 - e)) ^ 2 = 4 * a ^ 2 * e) ∧
    pta_s995_mercuryAphelion_m ^ 2 - pta_s995_mercuryPerihelion_m ^ 2 =
      4 * mercurySemiMajorAxis_m * pta_s999_mercuryLinearEccentricity_m ∧
    pta_s999_mercuryApsidalRatio - 1 / pta_s999_mercuryApsidalRatio =
      4 * mercuryEccentricity / (1 - mercuryEccentricity ^ 2) ∧
    pta_s999_mercuryApsidalRatio - 1 / pta_s999_mercuryApsidalRatio ∈
      Set.Icc (858 / 1000 : ℚ) (859 / 1000) ∧
    TestablePrediction.isConsistent (alpha := MercuryPerihelionTest) := by
  refine ⟨fun a e => by ring,
          by unfold pta_s995_mercuryAphelion_m pta_s995_mercuryPerihelion_m
               pta_s999_mercuryLinearEccentricity_m; ring,
          by unfold pta_s999_mercuryApsidalRatio pta_s995_mercuryAphelion_m
               pta_s995_mercuryPerihelion_m mercurySemiMajorAxis_m mercuryEccentricity; norm_num,
          by rw [Set.mem_Icc]; unfold pta_s999_mercuryApsidalRatio pta_s995_mercuryAphelion_m
               pta_s995_mercuryPerihelion_m mercurySemiMajorAxis_m mercuryEccentricity; norm_num,
          mercuryPerihelionTest_consistent⟩

theorem pta_s1011_mass_quartic_matches_derived :
    (∀ m1 m2 : ℝ, m1 + m2 ≠ 0 →
      (m1 ^ 4 + m2 ^ 4) / (m1 + m2) ^ 4 =
        1 - 4 * pta_s987_symmetricMassRatio m1 m2 +
          2 * (pta_s987_symmetricMassRatio m1 m2) ^ 2 ∧
      (m1 ^ 4 + m2 ^ 4) / (m1 + m2) ^ 4 =
        (1 + 6 * (pta_s995_massAsymmetry m1 m2) ^ 2 +
          (pta_s995_massAsymmetry m1 m2) ^ 4) / 8 ∧
      (pta_s1003_componentMassSumSq m1 m2) ^ 2 - 2 * (m1 * m2) ^ 2 =
        m1 ^ 4 + m2 ^ 4) ∧
    (gw170817_chirp_mass.value / gw170817_chirp_mass.uncertainty) ^ 2 = 88209 ∧
    ((nanograv_15yr_amplitude.uncertainty / nanograv_15yr_amplitude.value) ^ 2 = 49 / 576 ∧
     (49 / 576 : ℚ) ∈ Set.Icc (85 / 1000 : ℚ) (86 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := GW170817ChirpMassTest) ∧
    TestablePrediction.isConsistent (alpha := NANOGravGWBTest) := by
  refine ⟨?_,
          by norm_num [gw170817_chirp_mass],
          ⟨by norm_num [nanograv_15yr_amplitude],
           by rw [Set.mem_Icc]; norm_num⟩,
          gw170817ChirpMassTest_consistent,
          nanoGravGWBTest_consistent⟩
  intro m1 m2 hsum
  unfold pta_s987_symmetricMassRatio pta_s995_massAsymmetry pta_s1003_componentMassSumSq
  refine ⟨by field_simp [hsum]; ring,
          by field_simp [hsum]; ring,
          by ring⟩

assert_pure_kernel mercury_gr_precession_matches_derived
assert_pure_kernel gw170817_chirp_and_total_mass_matches_derived
assert_pure_kernel pta_w6_mercury_ppn_factor_matches_derived
assert_pure_kernel pta_w6_equal_mass_bns_and_gwb_matches_derived
assert_pure_kernel pta_s987_mercury_per_orbit_decomposition_matches_derived
assert_pure_kernel pta_s987_symmetric_mass_ratio_chirp_matches_derived
assert_pure_kernel pta_s991_mercury_semi_latus_rectum_and_schwarzschild_ratio_matches_derived
assert_pure_kernel pta_s991_chirp_mass_reduced_mass_decomposition_and_nanograv_strain_matches_derived
assert_pure_kernel pta_s995_mercury_apsidal_geometry_and_semi_latus_matches_derived
assert_pure_kernel pta_s995_pn_mass_asymmetry_identity_and_pta_snr_matches_derived
assert_pure_kernel pta_s999_mercury_linear_eccentricity_and_apsidal_ratio_matches_derived
assert_pure_kernel pta_s999_pn_mass_ratio_identities_and_bns_uncertainty_matches_derived
assert_pure_kernel pta_s1003_mercury_harmonic_mean_and_apsidal_inversion_matches_derived
assert_pure_kernel pta_s1003_component_mass_sum_sq_and_nanograv_dynamic_range_matches_derived
assert_pure_kernel pta_s1007_mercury_semi_minor_axis_sq_and_reciprocal_apsides_matches_derived
assert_pure_kernel pta_s1007_component_mass_cube_sum_and_bns_dynamic_range_matches_derived
assert_pure_kernel pta_s1011_apsidal_diff_matches_derived
assert_pure_kernel pta_s1011_mass_quartic_matches_derived

end PhysProof
