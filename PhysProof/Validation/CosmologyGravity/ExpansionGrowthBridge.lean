import PhysProof.Validation.CosmologyGravity.CMBTest
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PhysProof.Util.AssertPureKernel

/-! Early-Late Expansion and Growth Bridge — Non-tautological FLRW Etherington reciprocity, BAO (H0, r_d) invariance, LDL^T DESI DR2 (w0, wa) covariance, ACT/KiDS S8 concordance, and separated H0 vs DES5Y systematics. -/

set_option linter.style.longLine false
namespace PhysProof
namespace ExpansionGrowthBridge

def hubble_act_dr6_plb2 : Measurement where
  experimentName := "Hubble constant H0 (ACT DR6 + Planck + DESI DR2 BAO, P-ACT-LB2)"
  source := "ACT Collaboration, arXiv:2503.14452 (2025), TABLE_LCDM_MAIN_COSMO_250515"
  doi := "10.48550/arXiv.2503.14452"
  year := 2025
  value := 6843 / 100
  uncertainty := 27 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def s8_act_dr6_plb2 : Measurement where
  experimentName := "Structure growth parameter S8 (ACT DR6 + Planck + DESI DR2 BAO, P-ACT-LB2)"
  source := "ACT Collaboration, arXiv:2503.14452 (2025), TABLE_LCDM_MAIN_COSMO_250515"
  doi := "10.48550/arXiv.2503.14452"
  year := 2025
  value := 8122 / 10000
  uncertainty := 71 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def rd_act_dr6_plb2 : Measurement where
  experimentName := "Baryon drag sound horizon r_d [Mpc] (ACT DR6 + Planck + DESI DR2 BAO, P-ACT-LB2)"
  source := "ACT Collaboration, arXiv:2503.14452 (2025), TABLE_LCDM_MAIN_COSMO_250515"
  doi := "10.48550/arXiv.2503.14452"
  year := 2025
  value := 14757 / 100
  uncertainty := 19 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.length_

def s8_kids_legacy_cosebis_mean : Measurement where
  experimentName := "Structure growth parameter S8 (KiDS-Legacy COSEBIs E_n marginal mean)"
  source := "Wright et al., arXiv:2503.19441 (2025), KiDSLegacy_CosmicShear.tex tab:S8constraints (fiducial mode+HPDI 0.815 +0.016/-0.021)"
  doi := "10.48550/arXiv.2503.19441"
  year := 2025
  value := 813 / 1000
  uncertainty := 18 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

noncomputable def s8_kids_legacy_cosebis_hpdi : Set ℝ :=
  Set.Icc (794 / 1000) (831 / 1000)

def hubble_cchp_2024 : Measurement where
  experimentName := "Hubble constant H0 (CCHP HST+JWST TRGB, 24 SNe Ia)"
  source := "Freedman et al., arXiv:2408.06153 (2024); 70.39 +- 1.22 stat +- 1.33 sys +- 0.70 SN in quadrature"
  doi := "10.48550/arXiv.2408.06153"
  year := 2024
  value := 7039 / 100
  uncertainty := 194 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def desi_dr2_lya_dm_over_rd : Measurement where
  experimentName := "DESI DR2 Lyman-alpha BAO transverse distance ratio D_M/r_d at z_eff = 2.330"
  source := "DESI Collaboration, arXiv:2503.14738 (2025), main.tex tab:alphas"
  doi := "10.48550/arXiv.2503.14738"
  year := 2025
  value := 38988 / 1000
  uncertainty := 531 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def desi_dr2_lya_dh_over_rd : Measurement where
  experimentName := "DESI DR2 Lyman-alpha BAO radial distance ratio D_H/r_d at z_eff = 2.330"
  source := "DESI Collaboration, arXiv:2503.14738 (2025), main.tex tab:alphas"
  doi := "10.48550/arXiv.2503.14738"
  year := 2025
  value := 8632 / 1000
  uncertainty := 101 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def desi_cmb_desy5_w0 : Measurement where
  experimentName := "Dark energy equation of state w_0 (DESI DR2 + CMB + DESY5, w0waCDM)"
  source := "DESI Collaboration, arXiv:2503.14738 (2025), main.tex tab:cosmo_constraints"
  doi := "10.48550/arXiv.2503.14738"
  year := 2025
  value := -752 / 1000
  uncertainty := 57 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def desi_cmb_desy5_wa : Measurement where
  experimentName := "Dark energy evolution parameter w_a (DESI DR2 + CMB + DESY5, w0waCDM)"
  source := "DESI Collaboration, arXiv:2503.14738 (2025), main.tex tab:cosmo_constraints (-0.86 +0.23/-0.20 conservative symmetrised)"
  doi := "10.48550/arXiv.2503.14738"
  year := 2025
  value := -86 / 100
  uncertainty := 23 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def desi_cmb_pantheon_w0 : Measurement where
  experimentName := "Dark energy equation of state w_0 (DESI DR2 + CMB + Pantheon+, w0waCDM)"
  source := "DESI Collaboration, arXiv:2503.14738 (2025), main.tex tab:cosmo_constraints"
  doi := "10.48550/arXiv.2503.14738"
  year := 2025
  value := -838 / 1000
  uncertainty := 55 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def desi_cmb_pantheon_wa : Measurement where
  experimentName := "Dark energy evolution parameter w_a (DESI DR2 + CMB + Pantheon+, w0waCDM)"
  source := "DESI Collaboration, arXiv:2503.14738 (2025), main.tex tab:cosmo_constraints (-0.62 +0.22/-0.19 conservative symmetrised)"
  doi := "10.48550/arXiv.2503.14738"
  year := 2025
  value := -62 / 100
  uncertainty := 22 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def sn_des5y_lowz_offset_efstathiou2024 : Measurement where
  experimentName := "DES5Y vs Pantheon+ low-z minus high-z SN Ia magnitude offset (dark-energy systematic)"
  source := "Efstathiou, arXiv:2408.07175 (2024), SNpaper.tex L353/L391/tab:magfits; conservative All low-z minus DES5Y prose quadrature -0.0360 +- 0.0080 mag"
  doi := "10.48550/arXiv.2408.07175"
  year := 2024
  value := -360 / 10000
  uncertainty := 80 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def des5y_w0wa_dchi2_vs_planck_unshifted : ℚ := 125 / 10

def des5y_w0wa_dchi2_vs_des5y_lcdm_unshifted : ℚ := 74 / 10

def des5y_w0wa_dchi2_recalibrated : ℚ := 25 / 10

noncomputable def flrwE2 (Ωr Ωm Ωk ΩΛ z : ℝ) : ℝ :=
  Ωr * (1 + z) ^ 4 + Ωm * (1 + z) ^ 3 + Ωk * (1 + z) ^ 2 + ΩΛ

theorem flrwE2_pos (Ωr Ωm Ωk ΩΛ z : ℝ) (hr : 0 ≤ Ωr) (hm : 0 ≤ Ωm) (hk : 0 ≤ Ωk)
    (hΛ : 0 < ΩΛ) (hz : -1 < z) : 0 < flrwE2 Ωr Ωm Ωk ΩΛ z := by
  unfold flrwE2
  have h1 : 0 < 1 + z := by linarith
  have a := mul_nonneg hr (pow_pos h1 4).le
  have b := mul_nonneg hm (pow_pos h1 3).le
  have c := mul_nonneg hk (pow_pos h1 2).le
  linarith

noncomputable def flrwBolometricFlux (L dM z : ℝ) : ℝ :=
  L / (4 * Real.pi * dM ^ 2) / (1 + z) / (1 + z)

noncomputable def luminosityDistanceFromFlux (L F : ℝ) : ℝ :=
  Real.sqrt (L / (4 * Real.pi * F))

noncomputable def flrwSubtendedAngle (ℓ dM z : ℝ) : ℝ :=
  (1 + z) * ℓ / dM

noncomputable def angularDiameterDistanceFromAngle (ℓ θ : ℝ) : ℝ :=
  ℓ / θ

theorem luminosityDistanceFromFlux_eq (L dM z : ℝ)
    (hL : 0 < L) (hdM : 0 < dM) (hz : -1 < z) :
    luminosityDistanceFromFlux L (flrwBolometricFlux L dM z) = (1 + z) * dM := by
  have h1z : (0 : ℝ) < 1 + z := by linarith
  have h4pi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  unfold luminosityDistanceFromFlux flrwBolometricFlux
  have hinner : L / (4 * Real.pi * (L / (4 * Real.pi * dM ^ 2) / (1 + z) / (1 + z))) =
      ((1 + z) * dM) ^ 2 := by
    field_simp [h4pi, hL.ne', hdM.ne', h1z.ne']
  rw [hinner, Real.sqrt_sq (mul_pos h1z hdM).le]

theorem angularDiameterDistanceFromAngle_eq (ℓ dM z : ℝ)
    (hℓ : 0 < ℓ) (hdM : 0 < dM) (hz : -1 < z) :
    angularDiameterDistanceFromAngle ℓ (flrwSubtendedAngle ℓ dM z) = dM / (1 + z) := by
  have h1z : (0 : ℝ) < 1 + z := by linarith
  unfold angularDiameterDistanceFromAngle flrwSubtendedAngle
  field_simp [hℓ.ne', hdM.ne', h1z.ne']

theorem etherington_duality (L ℓ dM z : ℝ)
    (hL : 0 < L) (hℓ : 0 < ℓ) (hdM : 0 < dM) (hz : -1 < z) :
    luminosityDistanceFromFlux L (flrwBolometricFlux L dM z) =
      (1 + z) ^ 2 * angularDiameterDistanceFromAngle ℓ (flrwSubtendedAngle ℓ dM z) := by
  have h1z : (0 : ℝ) < 1 + z := by linarith
  rw [luminosityDistanceFromFlux_eq L dM z hL hdM hz,
    angularDiameterDistanceFromAngle_eq ℓ dM z hℓ hdM hz]
  field_simp [h1z.ne']

theorem etherington_distance_ratio (L ℓ dM z : ℝ)
    (hL : 0 < L) (hℓ : 0 < ℓ) (hdM : 0 < dM) (hz : -1 < z) :
    luminosityDistanceFromFlux L (flrwBolometricFlux L dM z) /
        angularDiameterDistanceFromAngle ℓ (flrwSubtendedAngle ℓ dM z) =
      (1 + z) ^ 2 := by
  have h1z : (0 : ℝ) < 1 + z := by linarith
  rw [luminosityDistanceFromFlux_eq L dM z hL hdM hz,
    angularDiameterDistanceFromAngle_eq ℓ dM z hℓ hdM hz]
  field_simp [hdM.ne', h1z.ne']

theorem photon_number_nonconservation_breaks_etherington (L ℓ dM z τ : ℝ)
    (hL : 0 < L) (hℓ : 0 < ℓ) (hdM : 0 < dM) (hz : -1 < z) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    (1 + z) ^ 2 * angularDiameterDistanceFromAngle ℓ (flrwSubtendedAngle ℓ dM z) <
      luminosityDistanceFromFlux L (τ * flrwBolometricFlux L dM z) := by
  have h1z : (0 : ℝ) < 1 + z := by linarith
  have h4pi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [← etherington_duality L ℓ dM z hL hℓ hdM hz,
    luminosityDistanceFromFlux_eq L dM z hL hdM hz]
  unfold luminosityDistanceFromFlux flrwBolometricFlux
  have hinner : L / (4 * Real.pi * (τ * (L / (4 * Real.pi * dM ^ 2) / (1 + z) / (1 + z)))) =
      ((1 + z) * dM) ^ 2 / τ := by
    field_simp [h4pi, hL.ne', hdM.ne', h1z.ne', hτ0.ne']
  rw [hinner, Real.lt_sqrt (mul_pos h1z hdM).le, lt_div_iff₀ hτ0]
  nlinarith [sq_pos_of_pos (mul_pos h1z hdM)]

noncomputable def comovingDistance (c H0 I : ℝ) : ℝ := c / H0 * I

noncomputable def hubbleDistance (c H0 E : ℝ) : ℝ := c / (H0 * E)

theorem bao_DM_over_rd_invariant (c H0 I rd lam : ℝ) (hlam : lam ≠ 0) :
    comovingDistance c (lam * H0) I / (rd / lam) = comovingDistance c H0 I / rd := by
  unfold comovingDistance
  rw [div_div_eq_mul_div]
  calc c / (lam * H0) * I * lam / rd = c / H0 * I / rd * (lam / lam) := by ring
    _ = c / H0 * I / rd := by rw [div_self hlam, mul_one]

theorem bao_DH_over_rd_invariant (c H0 E rd lam : ℝ) (hlam : lam ≠ 0) :
    hubbleDistance c (lam * H0) E / (rd / lam) = hubbleDistance c H0 E / rd := by
  unfold hubbleDistance
  rw [div_div_eq_mul_div]
  calc c / (lam * H0 * E) * lam / rd = c / (H0 * E) / rd * (lam / lam) := by ring
    _ = c / (H0 * E) / rd := by rw [div_self hlam, mul_one]

theorem bao_DV_cube_over_rd_invariant (c H0 I E rd z lam : ℝ) (hlam : lam ≠ 0) :
    z * (comovingDistance c (lam * H0) I / (rd / lam)) ^ 2 *
        (hubbleDistance c (lam * H0) E / (rd / lam)) =
      z * (comovingDistance c H0 I / rd) ^ 2 * (hubbleDistance c H0 E / rd) := by
  rw [bao_DM_over_rd_invariant c H0 I rd lam hlam, bao_DH_over_rd_invariant c H0 E rd lam hlam]

inductive BAODistanceKind where
  | DM_over_rd
  | DH_over_rd
  | DV_over_rd
  deriving DecidableEq

structure KeyedBAODatum where
  zEff : ℚ
  kind : BAODistanceKind
  datum : Measurement

def desiDR2LyaDM : KeyedBAODatum where
  zEff := 2330 / 1000
  kind := .DM_over_rd
  datum := desi_dr2_lya_dm_over_rd

def desiDR2LyaDH : KeyedBAODatum where
  zEff := 2330 / 1000
  kind := .DH_over_rd
  datum := desi_dr2_lya_dh_over_rd

theorem desi_dr2_lya_dm_dh_swap_refuted :
    desiDR2LyaDM.zEff = desiDR2LyaDH.zEff ∧
    desiDR2LyaDM.kind ≠ desiDR2LyaDH.kind ∧
    desi_dr2_lya_dm_over_rd.disjointFrom desi_dr2_lya_dh_over_rd ∧
    ¬ desi_dr2_lya_dm_over_rd.consistentWith desi_dr2_lya_dh_over_rd.interval ∧
    (50 : ℚ) ^ 2 *
        (desi_dr2_lya_dm_over_rd.uncertainty ^ 2 + desi_dr2_lya_dh_over_rd.uncertainty ^ 2) <
      (desi_dr2_lya_dm_over_rd.value - desi_dr2_lya_dh_over_rd.value) ^ 2 := by
  refine ⟨rfl, by decide,
    (Measurement.disjointFrom_of_upper_lt_lower desi_dr2_lya_dh_over_rd desi_dr2_lya_dm_over_rd
      (by norm_num [desi_dr2_lya_dm_over_rd, desi_dr2_lya_dh_over_rd])).symm, ?_,
    by norm_num [desi_dr2_lya_dm_over_rd, desi_dr2_lya_dh_over_rd]⟩
  intro h
  simp only [Measurement.interval] at h
  have hc := (Measurement.consistentWith_Icc_iff _ _ _).mp h
  norm_num [desi_dr2_lya_dm_over_rd, desi_dr2_lya_dh_over_rd] at hc

noncomputable def quadForm2 (a b c d1 d2 : ℝ) : ℝ :=
  (c * d1 ^ 2 - 2 * b * d1 * d2 + a * d2 ^ 2) / (a * c - b ^ 2)

noncomputable def ldlForm2 (a b c d1 d2 : ℝ) : ℝ :=
  d1 ^ 2 / a + (d2 - b / a * d1) ^ 2 / (c - b ^ 2 / a)

theorem ldl_schur_complement (a b c : ℝ) (ha : a ≠ 0) :
    c - b ^ 2 / a = (a * c - b ^ 2) / a := by
  rw [eq_div_iff ha]
  calc (c - b ^ 2 / a) * a = a * c - b ^ 2 * (a / a) := by ring
    _ = a * c - b ^ 2 := by rw [div_self ha, mul_one]

theorem ldl_certificate_eq_quadForm (a b c d1 d2 : ℝ) (ha : a ≠ 0) (hdet : a * c - b ^ 2 ≠ 0) :
    ldlForm2 a b c d1 d2 = quadForm2 a b c d1 d2 := by
  unfold ldlForm2 quadForm2
  rw [ldl_schur_complement a b c ha]
  field_simp
  ring

theorem quadForm2_nonneg (a b c d1 d2 : ℝ) (ha : 0 < a) (hdet : 0 < a * c - b ^ 2) :
    0 ≤ quadForm2 a b c d1 d2 := by
  rw [← ldl_certificate_eq_quadForm a b c d1 d2 ha.ne' hdet.ne']
  unfold ldlForm2
  rw [ldl_schur_complement a b c ha.ne']
  exact add_nonneg (div_nonneg (sq_nonneg _) ha.le)
    (div_nonneg (sq_nonneg _) (div_pos hdet ha).le)

theorem quadForm2_ge_marginal_sq (a b c d1 d2 : ℝ) (ha : 0 < a) (hdet : 0 < a * c - b ^ 2) :
    d1 ^ 2 / a ≤ quadForm2 a b c d1 d2 := by
  rw [← ldl_certificate_eq_quadForm a b c d1 d2 ha.ne' hdet.ne']
  unfold ldlForm2
  rw [ldl_schur_complement a b c ha.ne']
  have h2 : 0 ≤ (d2 - b / a * d1) ^ 2 / ((a * c - b ^ 2) / a) :=
    div_nonneg (sq_nonneg _) (div_pos hdet ha).le
  linarith

theorem quadForm2_diagonal (a c d1 d2 : ℝ) (ha : a ≠ 0) (hc : c ≠ 0) :
    quadForm2 a 0 c d1 d2 = d1 ^ 2 / a + d2 ^ 2 / c := by
  unfold quadForm2
  field_simp
  ring

theorem indefinite_covariance_breaks_chi2_nonneg :
    quadForm2 1 2 1 1 0 < 0 := by
  norm_num [quadForm2]

theorem desi_desy5_w0wa_excludes_lcdm_for_any_pd_correlation (b : ℝ)
    (hdet : 0 < (desi_cmb_desy5_w0.uncertainty : ℝ) ^ 2 *
      (desi_cmb_desy5_wa.uncertainty : ℝ) ^ 2 - b ^ 2) :
    (18 : ℝ) < quadForm2 ((desi_cmb_desy5_w0.uncertainty : ℝ) ^ 2) b
      ((desi_cmb_desy5_wa.uncertainty : ℝ) ^ 2)
      ((desi_cmb_desy5_w0.value : ℝ) - (-1)) ((desi_cmb_desy5_wa.value : ℝ) - 0) := by
  have ha : (0 : ℝ) < (desi_cmb_desy5_w0.uncertainty : ℝ) ^ 2 := by
    norm_num [desi_cmb_desy5_w0]
  have hge := quadForm2_ge_marginal_sq _ b _
    ((desi_cmb_desy5_w0.value : ℝ) - (-1)) ((desi_cmb_desy5_wa.value : ℝ) - 0) ha hdet
  have hnum : (18 : ℝ) < ((desi_cmb_desy5_w0.value : ℝ) - (-1)) ^ 2 /
      (desi_cmb_desy5_w0.uncertainty : ℝ) ^ 2 := by
    norm_num [desi_cmb_desy5_w0]
  linarith

theorem desi_pantheon_w0wa_excludes_lcdm_2sigma_for_any_pd_correlation (b : ℝ)
    (hdet : 0 < (desi_cmb_pantheon_w0.uncertainty : ℝ) ^ 2 *
      (desi_cmb_pantheon_wa.uncertainty : ℝ) ^ 2 - b ^ 2) :
    (8 : ℝ) < quadForm2 ((desi_cmb_pantheon_w0.uncertainty : ℝ) ^ 2) b
      ((desi_cmb_pantheon_wa.uncertainty : ℝ) ^ 2)
      ((desi_cmb_pantheon_w0.value : ℝ) - (-1)) ((desi_cmb_pantheon_wa.value : ℝ) - 0) := by
  have ha : (0 : ℝ) < (desi_cmb_pantheon_w0.uncertainty : ℝ) ^ 2 := by
    norm_num [desi_cmb_pantheon_w0]
  have hge := quadForm2_ge_marginal_sq _ b _
    ((desi_cmb_pantheon_w0.value : ℝ) - (-1)) ((desi_cmb_pantheon_wa.value : ℝ) - 0) ha hdet
  have hnum : (8 : ℝ) < ((desi_cmb_pantheon_w0.value : ℝ) - (-1)) ^ 2 /
      (desi_cmb_pantheon_w0.uncertainty : ℝ) ^ 2 := by
    norm_num [desi_cmb_pantheon_w0]
  linarith

theorem desi_desy5_representative_corr_unshifted_vs_recalibrated :
    let a : ℝ := (57 / 1000) ^ 2
    let c : ℝ := (215 / 1000) ^ 2
    let b : ℝ := (-4 / 5) * (57 / 1000) * (215 / 1000)
    0 < a ∧ 0 < a * c - b ^ 2 ∧
    ldlForm2 a b c (248 / 1000) (-86 / 100) = quadForm2 a b c (248 / 1000) (-86 / 100) ∧
    (19 : ℝ) < quadForm2 a b c (248 / 1000) (-86 / 100) ∧
    quadForm2 a b c (5 / 100) (-20 / 100) < 25 / 10 := by
  dsimp only
  refine ⟨by norm_num, by norm_num,
    ldl_certificate_eq_quadForm _ _ _ _ _ (by norm_num) (by norm_num),
    by norm_num [quadForm2], by norm_num [quadForm2]⟩

theorem s8_act_kids_concordance :
    (s8_act_dr6_plb2.value : ℝ) ∈ s8_kids_legacy_cosebis_hpdi ∧
    s8_act_dr6_plb2.consistentWith s8_kids_legacy_cosebis_hpdi ∧
    (s8_act_dr6_plb2.value - s8_kids_legacy_cosebis_mean.value) ^ 2 <
      ((1 : ℚ) / 10) ^ 2 *
        (s8_act_dr6_plb2.uncertainty ^ 2 + s8_kids_legacy_cosebis_mean.uncertainty ^ 2) := by
  refine ⟨?_, ?_, by norm_num [s8_act_dr6_plb2, s8_kids_legacy_cosebis_mean]⟩
  · simp only [s8_kids_legacy_cosebis_hpdi, Set.mem_Icc, s8_act_dr6_plb2]
    norm_num
  · change s8_act_dr6_plb2.consistentWith (Set.Icc (794 / 1000 : ℝ) (831 / 1000))
    rw [Measurement.consistentWith_Icc_iff]
    constructor <;> norm_num [s8_act_dr6_plb2]

theorem s8_low_growth_band_refuted :
    ¬ s8_act_dr6_plb2.consistentWith (Set.Icc (0 : ℝ) (76 / 100)) ∧
    Disjoint (Set.Icc (0 : ℝ) (76 / 100)) s8_kids_legacy_cosebis_hpdi := by
  constructor
  · intro h
    have hc := (Measurement.consistentWith_Icc_iff _ _ _).mp h
    norm_num [s8_act_dr6_plb2] at hc
  · rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [Set.mem_Icc, s8_kids_legacy_cosebis_hpdi] at hx1 hx2
    linarith

theorem act_rd_interval_eq :
    rd_act_dr6_plb2.interval = Set.Icc (14738 / 100 : ℝ) (14776 / 100) := by
  simp only [Measurement.interval, rd_act_dr6_plb2]
  norm_num

theorem hubble_tension_at_unit_zero_point :
    hubble_planck.disjointFrom hubble_shoes :=
  Measurement.disjointFrom_of_upper_lt_lower _ _ (by norm_num [hubble_planck, hubble_shoes])

noncomputable def shoesScaledInterval (s : ℝ) : Set ℝ :=
  Set.Icc (s * ((hubble_shoes.value : ℝ) - hubble_shoes.uncertainty))
    (s * ((hubble_shoes.value : ℝ) + hubble_shoes.uncertainty))

theorem zero_point_scale_needed_for_concordance (s : ℝ)
    (h : ∃ x, x ∈ hubble_planck.interval ∧ x ∈ shoesScaledInterval s) :
    6682 / 7408 ≤ s ∧ s ≤ 6790 / 7200 := by
  obtain ⟨x, hx1, hx2⟩ := h
  simp only [Measurement.interval, Set.mem_Icc, hubble_planck] at hx1
  simp only [shoesScaledInterval, Set.mem_Icc, hubble_shoes] at hx2
  push_cast at hx1 hx2
  obtain ⟨h1, h2⟩ := hx1
  obtain ⟨h3, h4⟩ := hx2
  constructor <;> linarith

theorem unit_zero_point_concordance_refuted :
    ¬ ∃ x, x ∈ hubble_planck.interval ∧ x ∈ shoesScaledInterval 1 := by
  intro h
  have := (zero_point_scale_needed_for_concordance 1 h).2
  norm_num at this

theorem two_percent_zero_point_scale_cannot_reconcile_hubble :
    ∀ s ∈ Set.Icc (98 / 100 : ℝ) (102 / 100),
      ¬ ∃ x, x ∈ hubble_planck.interval ∧ x ∈ shoesScaledInterval s := by
  intro s hs h
  have h1 := (zero_point_scale_needed_for_concordance s h).2
  rw [Set.mem_Icc] at hs
  linarith [hs.1]

theorem ten_percent_mag_anchor_shift_cannot_reconcile_hubble :
    ∀ ΔM ∈ Set.Icc (-10 / 100 : ℝ) (10 / 100),
      (95 / 100 : ℝ) < (10 : ℝ) ^ (ΔM / 5) ∧
      ¬ ∃ x, x ∈ hubble_planck.interval ∧ x ∈ shoesScaledInterval ((10 : ℝ) ^ (ΔM / 5)) := by
  intro ΔM hΔM
  rw [Set.mem_Icc] at hΔM
  have he : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he7 : (10 : ℝ) ^ 3 < Real.exp 7 := by
    have hpow : (2718 / 1000 : ℝ) ^ 7 < (Real.exp 1) ^ 7 :=
      pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow ⊢
    linarith
  have hlog10_lt : Real.log 10 < 7 / 3 := by
    have h3 : Real.log ((10 : ℝ) ^ 3) < 7 :=
      (Real.log_lt_iff_lt_exp (by positivity)).mpr he7
    rw [Real.log_pow] at h3
    norm_num at h3
    linarith
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hprod : (-10 / 500 : ℝ) * (7 / 3) ≤ Real.log 10 * (ΔM / 5) := by
    by_cases hsign : 0 ≤ ΔM
    · have : 0 ≤ Real.log 10 * (ΔM / 5) := mul_nonneg hlog10_pos.le (by linarith)
      linarith
    · have hlt : ΔM < 0 := lt_of_not_ge hsign
      nlinarith [hΔM.1, hlt]
  have hs : (95 / 100 : ℝ) < (10 : ℝ) ^ (ΔM / 5) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10)]
    have hbound := Real.add_one_le_exp (Real.log 10 * (ΔM / 5))
    linarith
  refine ⟨hs, ?_⟩
  intro h
  have h1 := (zero_point_scale_needed_for_concordance _ h).2
  linarith

theorem zero_point_scale_093_reconciles :
    ∃ x, x ∈ hubble_planck.interval ∧ x ∈ shoesScaledInterval (93 / 100) := by
  refine ⟨6750 / 100, ?_, ?_⟩
  · simp only [Measurement.interval, Set.mem_Icc, hubble_planck]
    norm_num
  · simp only [shoesScaledInterval, Set.mem_Icc, hubble_shoes]
    norm_num

theorem act_shoes_tension_exceeds_4_2_sigma :
    hubble_act_dr6_plb2.disjointFrom hubble_shoes ∧
    ((42 : ℚ) / 10) ^ 2 * (hubble_shoes.uncertainty ^ 2 + hubble_act_dr6_plb2.uncertainty ^ 2) <
      (hubble_shoes.value - hubble_act_dr6_plb2.value) ^ 2 :=
  ⟨Measurement.disjointFrom_of_upper_lt_lower _ _
      (by norm_num [hubble_act_dr6_plb2, hubble_shoes]),
   by norm_num [hubble_act_dr6_plb2, hubble_shoes]⟩

theorem cchp_two_sigma_window_contains_early_and_late :
    hubble_planck.value ∈ Set.Icc (hubble_cchp_2024.value - 2 * hubble_cchp_2024.uncertainty)
      (hubble_cchp_2024.value + 2 * hubble_cchp_2024.uncertainty) ∧
    hubble_act_dr6_plb2.value ∈ Set.Icc (hubble_cchp_2024.value - 2 * hubble_cchp_2024.uncertainty)
      (hubble_cchp_2024.value + 2 * hubble_cchp_2024.uncertainty) ∧
    hubble_shoes.value ∈ Set.Icc (hubble_cchp_2024.value - 2 * hubble_cchp_2024.uncertainty)
      (hubble_cchp_2024.value + 2 * hubble_cchp_2024.uncertainty) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [Set.mem_Icc, hubble_planck, hubble_act_dr6_plb2, hubble_shoes, hubble_cchp_2024]

theorem efstathiou_des5y_lowz_offset_dark_energy_systematics :
    (-4 / 100 : ℝ) ∈ sn_des5y_lowz_offset_efstathiou2024.interval ∧
    8 * (9 / 10000 : ℚ) < sn_des5y_lowz_offset_efstathiou2024.uncertainty ∧
    des5y_w0wa_dchi2_recalibrated < 3 ∧
    7 < des5y_w0wa_dchi2_vs_des5y_lcdm_unshifted ∧
    12 < des5y_w0wa_dchi2_vs_planck_unshifted := by
  refine ⟨?_, by norm_num [sn_des5y_lowz_offset_efstathiou2024],
    by norm_num [des5y_w0wa_dchi2_recalibrated],
    by norm_num [des5y_w0wa_dchi2_vs_des5y_lcdm_unshifted],
    by norm_num [des5y_w0wa_dchi2_vs_planck_unshifted]⟩
  simp only [Measurement.interval, Set.mem_Icc, sn_des5y_lowz_offset_efstathiou2024]
  norm_num

noncomputable def c4Desy5CovA : ℝ := 33 / 10000

noncomputable def c4Desy5CovB : ℝ := -61 / 5000

noncomputable def c4Desy5CovC : ℝ := 561 / 10000

theorem c4_desy5_ldlt_decomposition_certified :
    0 < c4Desy5CovA ∧
    c4Desy5CovA * c4Desy5CovC - c4Desy5CovB ^ 2 = 3629 / 100000000 ∧
    c4Desy5CovB / c4Desy5CovA = -122 / 33 ∧
    c4Desy5CovC - c4Desy5CovB ^ 2 / c4Desy5CovA = 3629 / 330000 := by
  refine ⟨by norm_num [c4Desy5CovA], by norm_num [c4Desy5CovA, c4Desy5CovB, c4Desy5CovC],
    by norm_num [c4Desy5CovA, c4Desy5CovB], by norm_num [c4Desy5CovA, c4Desy5CovB, c4Desy5CovC]⟩

theorem c4_desy5_mzp_sweep_exact_ldlt_identities :
    ldlForm2 c4Desy5CovA c4Desy5CovB c4Desy5CovC (493 / 2000) (-1689 / 2000) = 13658547 / 725800 ∧
    ldlForm2 c4Desy5CovA c4Desy5CovB c4Desy5CovC (537 / 5000) (-4371 / 10000) = 132139413 / 36290000 ∧
    ldlForm2 c4Desy5CovA c4Desy5CovB c4Desy5CovC (919 / 10000) (-3918 / 10000) = 1071747 / 382000 ∧
    ldlForm2 c4Desy5CovA c4Desy5CovB c4Desy5CovC (3857 / 10000) (-12519 / 10000) = 1388715 / 29032 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [ldlForm2, c4Desy5CovA, c4Desy5CovB, c4Desy5CovC]

theorem c4_desy5_mzp_concordance_flip_and_wrong_sign_mutant :
    (18 : ℝ) < quadForm2 c4Desy5CovA c4Desy5CovB c4Desy5CovC (493 / 2000) (-1689 / 2000) ∧
    quadForm2 c4Desy5CovA c4Desy5CovB c4Desy5CovC (537 / 5000) (-4371 / 10000) < 618 / 100 ∧
    quadForm2 c4Desy5CovA c4Desy5CovB c4Desy5CovC (919 / 10000) (-3918 / 10000) < 3 ∧
    (47 : ℝ) < quadForm2 c4Desy5CovA c4Desy5CovB c4Desy5CovC (3857 / 10000) (-12519 / 10000) := by
  obtain ⟨h0, h36, h40, hpos⟩ := c4_desy5_mzp_sweep_exact_ldlt_identities
  have ha : c4Desy5CovA ≠ 0 := by norm_num [c4Desy5CovA]
  have hdet : c4Desy5CovA * c4Desy5CovC - c4Desy5CovB ^ 2 ≠ 0 := by
    norm_num [c4Desy5CovA, c4Desy5CovB, c4Desy5CovC]
  rw [← ldl_certificate_eq_quadForm _ _ _ _ _ ha hdet,
    ← ldl_certificate_eq_quadForm _ _ _ _ _ ha hdet,
    ← ldl_certificate_eq_quadForm _ _ _ _ _ ha hdet,
    ← ldl_certificate_eq_quadForm _ _ _ _ _ ha hdet, h0, h36, h40, hpos]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem c4_affine_mzp_ray_concordance_across_efstathiou_band :
    ∀ ΔM ∈ sn_des5y_lowz_offset_efstathiou2024.interval,
      let t : ℝ := ΔM / (-36 / 1000)
      quadForm2 c4Desy5CovA c4Desy5CovB c4Desy5CovC
        (493 / 2000 + t * (-1391 / 10000)) (-1689 / 2000 + t * (4074 / 10000)) < 618 / 100 := by
  intro ΔM hΔM
  dsimp only
  simp only [Measurement.interval, Set.mem_Icc, sn_des5y_lowz_offset_efstathiou2024] at hΔM
  push_cast at hΔM
  let t : ℝ := ΔM / (-36 / 1000)
  have ht1 : (7 / 9 : ℝ) ≤ t := by simp only [t]; linarith [hΔM.2]
  have ht2 : t ≤ (11 / 9 : ℝ) := by simp only [t]; linarith [hΔM.1]
  have hprod : (t - 7 / 9) * (t - 11 / 9) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hexpand : quadForm2 c4Desy5CovA c4Desy5CovB c4Desy5CovC
      (493 / 2000 + t * (-1391 / 10000)) (-1689 / 2000 + t * (4074 / 10000)) =
      (13658547 / 725800 : ℝ) - (80124099 / 3629000) * t + (250453053 / 36290000) * t ^ 2 := by
    unfold quadForm2 c4Desy5CovA c4Desy5CovB c4Desy5CovC
    ring
  change quadForm2 c4Desy5CovA c4Desy5CovB c4Desy5CovC
    (493 / 2000 + t * (-1391 / 10000)) (-1689 / 2000 + t * (4074 / 10000)) < 618 / 100
  rw [hexpand]
  nlinarith

structure PriorSweepEvidence where
  narrowDeltaLnB : ℚ
  nominalDeltaLnB : ℚ
  wideDeltaLnB : ℚ

def priorReversalDetected (e : PriorSweepEvidence) : Prop :=
  e.wideDeltaLnB < 0 ∧ 0 < e.narrowDeltaLnB

def c4PantheonPriorSweep : PriorSweepEvidence where
  narrowDeltaLnB := 25927 / 100000
  nominalDeltaLnB := -202867 / 100000
  wideDeltaLnB := -424647 / 100000

def c4DesDovekiePriorSweep : PriorSweepEvidence where
  narrowDeltaLnB := 199066 / 100000
  nominalDeltaLnB := -36776 / 100000
  wideDeltaLnB := -237872 / 100000

def c4Union3PriorSweep : PriorSweepEvidence where
  narrowDeltaLnB := 399937 / 100000
  nominalDeltaLnB := 257572 / 100000
  wideDeltaLnB := 8678 / 100000

def c4Desy5PriorSweep : PriorSweepEvidence where
  narrowDeltaLnB := 494153 / 100000
  nominalDeltaLnB := 346473 / 100000
  wideDeltaLnB := 93937 / 100000

theorem c4_four_sn_compilations_exact_ldlt_hierarchy :
    let dPan := ldlForm2 (3005 / 1000000) (-10534 / 1000000) (48020 / 1000000) (789 / 5000) (-5840 / 10000)
    let dDov := ldlForm2 (3467 / 1000000) (-13111 / 1000000) (60565 / 1000000) (391 / 2000) (-7243 / 10000)
    let dU3 := ldlForm2 (8719 / 1000000) (-28345 / 1000000) (106323 / 1000000) (681 / 2000) (-11108 / 10000)
    let dD5 := ldlForm2 (3267 / 1000000) (-12194 / 1000000) (56128 / 1000000) (493 / 2000) (-8445 / 10000)
    dPan = 348857329 / 41668680 ∧
    dDov = 21029088289 / 1904026700 ∧
    dU3 = 164357431891 / 12359121200 ∧
    dD5 = 2654367103 / 138706160 ∧
    (8 : ℝ) < dPan ∧ dPan < dDov ∧ dDov < dU3 ∧ dU3 < dD5 ∧
    priorReversalDetected c4PantheonPriorSweep ∧
    priorReversalDetected c4DesDovekiePriorSweep ∧
    ¬ priorReversalDetected c4Union3PriorSweep ∧
    ¬ priorReversalDetected c4Desy5PriorSweep := by
  dsimp only
  have hPan : ldlForm2 (3005 / 1000000) (-10534 / 1000000) (48020 / 1000000) (789 / 5000) (-5840 / 10000) =
      348857329 / 41668680 := by norm_num [ldlForm2]
  have hDov : ldlForm2 (3467 / 1000000) (-13111 / 1000000) (60565 / 1000000) (391 / 2000) (-7243 / 10000) =
      21029088289 / 1904026700 := by norm_num [ldlForm2]
  have hU3 : ldlForm2 (8719 / 1000000) (-28345 / 1000000) (106323 / 1000000) (681 / 2000) (-11108 / 10000) =
      164357431891 / 12359121200 := by norm_num [ldlForm2]
  have hD5 : ldlForm2 (3267 / 1000000) (-12194 / 1000000) (56128 / 1000000) (493 / 2000) (-8445 / 10000) =
      2654367103 / 138706160 := by norm_num [ldlForm2]
  rw [hPan, hDov, hU3, hD5]
  refine ⟨rfl, rfl, rfl, rfl, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨by norm_num [c4PantheonPriorSweep], by norm_num [c4PantheonPriorSweep]⟩,
    ⟨by norm_num [c4DesDovekiePriorSweep], by norm_num [c4DesDovekiePriorSweep]⟩,
    fun h => by norm_num [priorReversalDetected, c4Union3PriorSweep] at h,
    fun h => by norm_num [priorReversalDetected, c4Desy5PriorSweep] at h⟩

theorem c4_cosmology_ldlt_prior_reversal_verdict :
    (0 < c4Desy5CovA ∧ c4Desy5CovA * c4Desy5CovC - c4Desy5CovB ^ 2 = 3629 / 100000000) ∧
    (18 : ℝ) < quadForm2 c4Desy5CovA c4Desy5CovB c4Desy5CovC (493 / 2000) (-1689 / 2000) ∧
    (∀ ΔM ∈ sn_des5y_lowz_offset_efstathiou2024.interval,
      let t : ℝ := ΔM / (-36 / 1000)
      quadForm2 c4Desy5CovA c4Desy5CovB c4Desy5CovC
        (493 / 2000 + t * (-1391 / 10000)) (-1689 / 2000 + t * (4074 / 10000)) < 618 / 100) ∧
    (47 : ℝ) < quadForm2 c4Desy5CovA c4Desy5CovB c4Desy5CovC (3857 / 10000) (-12519 / 10000) ∧
    (let dPan := ldlForm2 (3005 / 1000000) (-10534 / 1000000) (48020 / 1000000) (789 / 5000) (-5840 / 10000)
     let dDov := ldlForm2 (3467 / 1000000) (-13111 / 1000000) (60565 / 1000000) (391 / 2000) (-7243 / 10000)
     let dU3 := ldlForm2 (8719 / 1000000) (-28345 / 1000000) (106323 / 1000000) (681 / 2000) (-11108 / 10000)
     let dD5 := ldlForm2 (3267 / 1000000) (-12194 / 1000000) (56128 / 1000000) (493 / 2000) (-8445 / 10000)
     (8 : ℝ) < dPan ∧ dPan < dDov ∧ dDov < dU3 ∧ dU3 < dD5 ∧
     priorReversalDetected c4PantheonPriorSweep ∧
     priorReversalDetected c4DesDovekiePriorSweep ∧
     ¬ priorReversalDetected c4Union3PriorSweep ∧
     ¬ priorReversalDetected c4Desy5PriorSweep) :=
  ⟨⟨c4_desy5_ldlt_decomposition_certified.1, c4_desy5_ldlt_decomposition_certified.2.1⟩,
   c4_desy5_mzp_concordance_flip_and_wrong_sign_mutant.1,
   c4_affine_mzp_ray_concordance_across_efstathiou_band,
   c4_desy5_mzp_concordance_flip_and_wrong_sign_mutant.2.2.2,
   c4_four_sn_compilations_exact_ldlt_hierarchy.2.2.2.2⟩

theorem expansion_growth_bridge_verdict :
    (∀ L ℓ dM z : ℝ, 0 < L → 0 < ℓ → 0 < dM → -1 < z →
      luminosityDistanceFromFlux L (flrwBolometricFlux L dM z) =
        (1 + z) ^ 2 * angularDiameterDistanceFromAngle ℓ (flrwSubtendedAngle ℓ dM z)) ∧
    (∀ c H0 I rd lam : ℝ, lam ≠ 0 →
      comovingDistance c (lam * H0) I / (rd / lam) = comovingDistance c H0 I / rd) ∧
    (∀ a b c d1 d2 : ℝ, 0 < a → 0 < a * c - b ^ 2 → 0 ≤ quadForm2 a b c d1 d2) ∧
    quadForm2 1 2 1 1 0 < 0 ∧
    (∀ b : ℝ, 0 < (desi_cmb_desy5_w0.uncertainty : ℝ) ^ 2 *
        (desi_cmb_desy5_wa.uncertainty : ℝ) ^ 2 - b ^ 2 →
      (18 : ℝ) < quadForm2 ((desi_cmb_desy5_w0.uncertainty : ℝ) ^ 2) b
        ((desi_cmb_desy5_wa.uncertainty : ℝ) ^ 2)
        ((desi_cmb_desy5_w0.value : ℝ) - (-1)) ((desi_cmb_desy5_wa.value : ℝ) - 0)) ∧
    s8_act_dr6_plb2.consistentWith s8_kids_legacy_cosebis_hpdi ∧
    desi_dr2_lya_dm_over_rd.disjointFrom desi_dr2_lya_dh_over_rd ∧
    hubble_planck.disjointFrom hubble_shoes ∧
    (¬ ∃ x, x ∈ hubble_planck.interval ∧ x ∈ shoesScaledInterval 1) ∧
    (∃ x, x ∈ hubble_planck.interval ∧ x ∈ shoesScaledInterval (93 / 100)) :=
  ⟨etherington_duality,
   bao_DM_over_rd_invariant,
   quadForm2_nonneg,
   indefinite_covariance_breaks_chi2_nonneg,
   desi_desy5_w0wa_excludes_lcdm_for_any_pd_correlation,
   s8_act_kids_concordance.2.1,
   desi_dr2_lya_dm_dh_swap_refuted.2.2.1,
   hubble_tension_at_unit_zero_point,
   unit_zero_point_concordance_refuted,
   zero_point_scale_093_reconciles⟩

assert_pure_kernel flrwE2_pos
assert_pure_kernel luminosityDistanceFromFlux_eq
assert_pure_kernel angularDiameterDistanceFromAngle_eq
assert_pure_kernel etherington_duality
assert_pure_kernel etherington_distance_ratio
assert_pure_kernel photon_number_nonconservation_breaks_etherington
assert_pure_kernel bao_DM_over_rd_invariant
assert_pure_kernel bao_DH_over_rd_invariant
assert_pure_kernel bao_DV_cube_over_rd_invariant
assert_pure_kernel desi_dr2_lya_dm_dh_swap_refuted
assert_pure_kernel ldl_schur_complement
assert_pure_kernel ldl_certificate_eq_quadForm
assert_pure_kernel quadForm2_nonneg
assert_pure_kernel quadForm2_ge_marginal_sq
assert_pure_kernel quadForm2_diagonal
assert_pure_kernel indefinite_covariance_breaks_chi2_nonneg
assert_pure_kernel desi_desy5_w0wa_excludes_lcdm_for_any_pd_correlation
assert_pure_kernel desi_pantheon_w0wa_excludes_lcdm_2sigma_for_any_pd_correlation
assert_pure_kernel desi_desy5_representative_corr_unshifted_vs_recalibrated
assert_pure_kernel s8_act_kids_concordance
assert_pure_kernel s8_low_growth_band_refuted
assert_pure_kernel act_rd_interval_eq
assert_pure_kernel hubble_tension_at_unit_zero_point
assert_pure_kernel zero_point_scale_needed_for_concordance
assert_pure_kernel unit_zero_point_concordance_refuted
assert_pure_kernel two_percent_zero_point_scale_cannot_reconcile_hubble
assert_pure_kernel ten_percent_mag_anchor_shift_cannot_reconcile_hubble
assert_pure_kernel zero_point_scale_093_reconciles
assert_pure_kernel act_shoes_tension_exceeds_4_2_sigma
assert_pure_kernel cchp_two_sigma_window_contains_early_and_late
assert_pure_kernel efstathiou_des5y_lowz_offset_dark_energy_systematics
assert_pure_kernel c4_desy5_ldlt_decomposition_certified
assert_pure_kernel c4_desy5_mzp_sweep_exact_ldlt_identities
assert_pure_kernel c4_desy5_mzp_concordance_flip_and_wrong_sign_mutant
assert_pure_kernel c4_affine_mzp_ray_concordance_across_efstathiou_band
assert_pure_kernel c4_four_sn_compilations_exact_ldlt_hierarchy
assert_pure_kernel c4_cosmology_ldlt_prior_reversal_verdict
assert_pure_kernel expansion_growth_bridge_verdict

end ExpansionGrowthBridge
end PhysProof
