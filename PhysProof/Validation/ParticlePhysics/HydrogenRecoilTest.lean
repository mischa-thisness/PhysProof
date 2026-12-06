import PhysProof.Validation.ParticlePhysics.Hydrogen2026Test

/-! Hydrogen — finite-mass terms widen the missing correction — The displayed CODATA finite-mass terms lower the hydrogen transition ratio for every positive mass ratio. -/

set_option linter.style.longLine false

namespace PhysProof

theorem hydrogen_mass_input {rho : ℝ} (hr : rho ∈ proton_electron_mass_ratio.interval) :
    CoulombFiniteMass.massRatioBox rho := by
  rcases hr with ⟨hl, hu⟩
  norm_num [Measurement.interval, proton_electron_mass_ratio] at hl hu
  constructor <;> linarith

theorem hydrogen_finite_mass_prediction_in_band {x rho nu12 : ℝ}
    (hx : CoulombDirac.couplingBox x) (hr : CoulombFiniteMass.massRatioBox rho)
    (h12 : nu12 ∈ hydrogen_1s_2s.interval) :
    CoulombFiniteMass.transitionRatio x rho * nu12 ∈ hydrogenFiniteMassBand := by
  have hb := CoulombFiniteMass.transitionRatio_bounds hx hr
  have hn : 0 ≤ nu12 := by
    have h := h12.1
    norm_num [Measurement.interval, hydrogen_1s_2s] at h
    linarith
  constructor
  · exact mul_le_mul hb.1 h12.1 (by norm_num [hydrogen_1s_2s]) (by linarith [hb.1])
  · exact mul_le_mul hb.2 h12.2 hn (by norm_num)

theorem hydrogen_quadratic_mass_shift {x rho nu12 : ℝ}
    (hx : CoulombDirac.couplingBox x) (hr : CoulombFiniteMass.massRatioBox rho)
    (h12 : nu12 ∈ hydrogen_1s_2s.interval) :
    (-5148000 : ℝ) ≤
      (CoulombFiniteMass.transitionRatio x rho - CoulombDirac.transitionRatio x) * nu12 ∧
    (CoulombFiniteMass.transitionRatio x rho - CoulombDirac.transitionRatio x) * nu12 ≤ -5142000 := by
  have hm := hydrogen_finite_mass_prediction_in_band hx hr h12
  have hd := hydrogen_dirac_prediction_in_band hx h12
  rcases hm with ⟨ml, mu⟩
  rcases hd with ⟨dl, du⟩
  norm_num [hydrogenFiniteMassBand, hydrogenDiracBand, hydrogen_1s_2s] at ml mu dl du
  constructor <;> nlinarith

theorem hydrogen_finite_mass_remainder_required {x rho nu12 nu26 : ℝ}
    (hx : CoulombDirac.couplingBox x) (hr : CoulombFiniteMass.massRatioBox rho)
    (h12 : nu12 ∈ hydrogen_1s_2s.interval) (h26 : nu26 ∈ hydrogen_2s_6p_2026.interval) :
    (1067167000 : ℝ) ≤ nu26 - CoulombFiniteMass.transitionRatio x rho * nu12 ∧
    nu26 - CoulombFiniteMass.transitionRatio x rho * nu12 ≤ 1067171000 := by
  rcases hydrogen_finite_mass_prediction_in_band hx hr h12 with ⟨ml, mu⟩
  rcases h26 with ⟨hl, hu⟩
  norm_num [hydrogenFiniteMassBand, Measurement.interval, hydrogen_1s_2s,
    hydrogen_2s_6p_2026] at ml mu hl hu
  constructor <;> linarith

theorem hydrogen_omitted_terms_must_meet_budget (x rho scale delta12 delta26 : ℝ)
    (hx : CoulombDirac.couplingBox x) (hr : CoulombFiniteMass.massRatioBox rho)
    (h12 : scale * CoulombFiniteMass.transition12 x rho + delta12 ∈ hydrogen_1s_2s.interval)
    (h26 : scale * CoulombFiniteMass.transition26 x rho + delta26 ∈ hydrogen_2s_6p_2026.interval) :
    (1067167000 : ℝ) ≤ delta26 - CoulombFiniteMass.transitionRatio x rho * delta12 ∧
    delta26 - CoulombFiniteMass.transitionRatio x rho * delta12 ≤ 1067171000 := by
  have h := hydrogen_finite_mass_remainder_required hx hr h12 h26
  have hs := CoulombFiniteMass.scale_cancels x rho scale hx (show 0 < rho by linarith [hr.1])
  rw [hs] at h
  constructor <;> nlinarith [h.1, h.2]

theorem hydrogen_excludes_quadratic_mass_scale (x rho scale : ℝ)
    (hx : CoulombDirac.couplingBox x) (hr : 0 < rho)
    (h12 : scale * CoulombFiniteMass.transition12 x rho ∈ hydrogen_1s_2s.interval) :
    scale * CoulombFiniteMass.transition26 x rho ∉ hydrogen_2s_6p_2026.interval := by
  rw [CoulombFiniteMass.scale_cancels x rho scale hx hr]
  intro h26
  have h := hydrogen_additional_correction_required hx h12 h26
  have hs := CoulombFiniteMass.transitionRatio_lt_dirac hx hr
  have hn : 0 < scale * CoulombFiniteMass.transition12 x rho := by
    have hl := h12.1
    norm_num [Measurement.interval, hydrogen_1s_2s] at hl
    linarith
  have hm := mul_lt_mul_of_pos_right hs hn
  linarith [h.1]

theorem hydrogen_finite_mass_first_line_fittable (x rho : ℝ)
    (hx : CoulombDirac.couplingBox x) (hr : 0 < rho) :
    ∃ scale : ℝ, 0 < scale ∧ scale * CoulombFiniteMass.transition12 x rho =
      (hydrogen_1s_2s.value : ℝ) := by
  have hp := CoulombFiniteMass.transition12_pos hx hr
  refine ⟨hydrogen_1s_2s.value / CoulombFiniteMass.transition12 x rho, ?_, ?_⟩
  · exact div_pos (by norm_num [hydrogen_1s_2s]) hp
  · exact div_mul_cancel₀ _ (ne_of_gt hp)

theorem hydrogen_excludes_displayed_mass_model (a rho scale : ℝ)
    (ha : 0 < a) (hx : CoulombDirac.couplingBox (a ^ 2)) (hr : 0 < rho)
    (s1 : CoulombDirac.RegularPolynomialLevel a 0 (-1))
    (s2 : CoulombDirac.RegularPolynomialLevel a 1 (-1))
    (p1 : CoulombDirac.RegularPolynomialLevel a 5 1)
    (p3 : CoulombDirac.RegularPolynomialLevel a 4 (-2))
    (h12 : scale * (CoulombFiniteMass.displayedEnergy (a ^ 2) rho s2.E 2 0 (-1) -
      CoulombFiniteMass.displayedEnergy (a ^ 2) rho s1.E 1 0 (-1)) ∈ hydrogen_1s_2s.interval) :
    scale * ((CoulombFiniteMass.displayedEnergy (a ^ 2) rho p1.E 6 1 1 +
      2 * CoulombFiniteMass.displayedEnergy (a ^ 2) rho p3.E 6 1 (-2)) / 3 -
      CoulombFiniteMass.displayedEnergy (a ^ 2) rho s2.E 2 0 (-1)) ∉
      hydrogen_2s_6p_2026.interval := by
  rw [s2.energy_eq, s1.energy_eq, CoulombDirac.energy_neg_k,
    CoulombDirac.energy_neg_k] at h12
  rw [p1.energy_eq, p3.energy_eq, s2.energy_eq, CoulombDirac.energy_neg_k,
    CoulombDirac.energy_neg_k]
  rw [CoulombFiniteMass.transition12_matches_energy a rho ha hr] at h12
  rw [CoulombFiniteMass.transition26_matches_energy a rho ha hr]
  have he : ∀ t : ℝ, scale * (CoulombFiniteMass.reducedMass rho * a ^ 2 * t) =
      (scale * CoulombFiniteMass.reducedMass rho * a ^ 2) * t := fun _ => by ring
  rw [he] at h12 ⊢
  exact hydrogen_excludes_quadratic_mass_scale (a ^ 2) rho
    (scale * CoulombFiniteMass.reducedMass rho * a ^ 2) hx hr h12

def HydrogenFiniteMassCertificate : Prop :=
  (∀ rho : ℝ, rho ∈ proton_electron_mass_ratio.interval → CoulombFiniteMass.massRatioBox rho) ∧
  (∀ (a rho scale : ℝ), 0 < a → CoulombDirac.couplingBox (a ^ 2) → 0 < rho →
    ∀ (s1 : CoulombDirac.RegularPolynomialLevel a 0 (-1))
      (s2 : CoulombDirac.RegularPolynomialLevel a 1 (-1))
      (p1 : CoulombDirac.RegularPolynomialLevel a 5 1)
      (p3 : CoulombDirac.RegularPolynomialLevel a 4 (-2)),
    scale * (CoulombFiniteMass.displayedEnergy (a ^ 2) rho s2.E 2 0 (-1) -
      CoulombFiniteMass.displayedEnergy (a ^ 2) rho s1.E 1 0 (-1)) ∈ hydrogen_1s_2s.interval →
    scale * ((CoulombFiniteMass.displayedEnergy (a ^ 2) rho p1.E 6 1 1 +
      2 * CoulombFiniteMass.displayedEnergy (a ^ 2) rho p3.E 6 1 (-2)) / 3 -
      CoulombFiniteMass.displayedEnergy (a ^ 2) rho s2.E 2 0 (-1)) ∉ hydrogen_2s_6p_2026.interval) ∧
  (∀ x rho : ℝ, CoulombDirac.couplingBox x → 0 < rho →
    CoulombFiniteMass.transitionRatio x rho < CoulombDirac.transitionRatio x) ∧
  (∀ x rho : ℝ, (CoulombFiniteMass.angularShift x rho 6 1 1 +
    2 * CoulombFiniteMass.angularShift x rho 6 1 (-2)) / 3 = 0) ∧
  (∀ x rho nu12 : ℝ, CoulombDirac.couplingBox x → CoulombFiniteMass.massRatioBox rho →
    nu12 ∈ hydrogen_1s_2s.interval →
    (-5148000 : ℝ) ≤ (CoulombFiniteMass.transitionRatio x rho - CoulombDirac.transitionRatio x) * nu12 ∧
    (CoulombFiniteMass.transitionRatio x rho - CoulombDirac.transitionRatio x) * nu12 ≤ -5142000) ∧
  (∀ x rho scale delta12 delta26 : ℝ, CoulombDirac.couplingBox x → CoulombFiniteMass.massRatioBox rho →
    scale * CoulombFiniteMass.transition12 x rho + delta12 ∈ hydrogen_1s_2s.interval →
    scale * CoulombFiniteMass.transition26 x rho + delta26 ∈ hydrogen_2s_6p_2026.interval →
    (1067167000 : ℝ) ≤ delta26 - CoulombFiniteMass.transitionRatio x rho * delta12 ∧
    delta26 - CoulombFiniteMass.transitionRatio x rho * delta12 ≤ 1067171000) ∧
  (∀ x rho scale : ℝ, CoulombDirac.couplingBox x → 0 < rho →
    scale * CoulombFiniteMass.transition12 x rho ∈ hydrogen_1s_2s.interval →
    scale * CoulombFiniteMass.transition26 x rho ∉ hydrogen_2s_6p_2026.interval) ∧
  (∀ x rho : ℝ, CoulombDirac.couplingBox x → 0 < rho →
    ∃ scale : ℝ, 0 < scale ∧ scale * CoulombFiniteMass.transition12 x rho =
      (hydrogen_1s_2s.value : ℝ)) ∧
  ¬ hydrogen_2s_6p_2026.consistentWith hydrogenFiniteMassBand

theorem hydrogen_finite_mass_certificate : HydrogenFiniteMassCertificate :=
  ⟨fun _ => hydrogen_mass_input, hydrogen_excludes_displayed_mass_model,
    fun _ _ => CoulombFiniteMass.transitionRatio_lt_dirac,
    CoulombFiniteMass.angular_centroid_cancels, fun _ _ _ => hydrogen_quadratic_mass_shift,
    hydrogen_omitted_terms_must_meet_budget, hydrogen_excludes_quadratic_mass_scale,
    hydrogen_finite_mass_first_line_fittable, hydrogen_refutes_finite_mass_band⟩

theorem hydrogen_codata_finite_mass_band_matches_derived {aInverse rho nu12 : ℝ}
    (ha : aInverse ∈ alpha_inverse_codata2022.interval)
    (hr : rho ∈ proton_electron_mass_ratio.interval)
    (h12 : nu12 ∈ hydrogen_1s_2s.interval) :
    CoulombFiniteMass.transitionRatio ((1 / aInverse) ^ 2) rho * nu12 ∈
      hydrogenFiniteMassBand ∧
    ¬ hydrogen_2s_6p_2026.consistentWith hydrogenFiniteMassBand :=
  ⟨hydrogen_finite_mass_prediction_in_band (hydrogen_codata_coupling_input ha)
    (hydrogen_mass_input hr) h12, hydrogen_refutes_finite_mass_band⟩

theorem hydrogen_codata_recoil_shift_matches_derived {aInverse rho nu12 : ℝ}
    (ha : aInverse ∈ alpha_inverse_codata2022.interval)
    (hr : rho ∈ proton_electron_mass_ratio.interval)
    (h12 : nu12 ∈ hydrogen_1s_2s.interval) :
    (-5148000 : ℝ) ≤
      (CoulombFiniteMass.transitionRatio ((1 / aInverse) ^ 2) rho -
        CoulombDirac.transitionRatio ((1 / aInverse) ^ 2)) * nu12 ∧
    (CoulombFiniteMass.transitionRatio ((1 / aInverse) ^ 2) rho -
      CoulombDirac.transitionRatio ((1 / aInverse) ^ 2)) * nu12 ≤ -5142000 :=
  hydrogen_quadratic_mass_shift (hydrogen_codata_coupling_input ha)
    (hydrogen_mass_input hr) h12

theorem hrecoil_w6_omitted_budget_and_widening_matches_derived
    {aInverse rho scale delta12 delta26 nu12 nu26 : ℝ}
    (ha : aInverse ∈ alpha_inverse_codata2022.interval)
    (hr : rho ∈ proton_electron_mass_ratio.interval)
    (h12_fit : scale * CoulombFiniteMass.transition12 ((1 / aInverse) ^ 2) rho + delta12 ∈
      hydrogen_1s_2s.interval)
    (h26_fit : scale * CoulombFiniteMass.transition26 ((1 / aInverse) ^ 2) rho + delta26 ∈
      hydrogen_2s_6p_2026.interval)
    (h12 : nu12 ∈ hydrogen_1s_2s.interval)
    (h26 : nu26 ∈ hydrogen_2s_6p_2026.interval) :
    delta26 - CoulombFiniteMass.transitionRatio ((1 / aInverse) ^ 2) rho * delta12 ∈
      Set.Icc (1067167000 : ℝ) 1067171000 ∧
    (5142000 : ℝ) ≤
      (nu26 - CoulombFiniteMass.transitionRatio ((1 / aInverse) ^ 2) rho * nu12) -
        (nu26 - CoulombDirac.transitionRatio ((1 / aInverse) ^ 2) * nu12) ∧
    (nu26 - CoulombFiniteMass.transitionRatio ((1 / aInverse) ^ 2) rho * nu12) -
      (nu26 - CoulombDirac.transitionRatio ((1 / aInverse) ^ 2) * nu12) ≤ 5148000 := by
  have hx := hydrogen_codata_coupling_input ha
  have hm := hydrogen_mass_input hr
  have hbud := hydrogen_omitted_terms_must_meet_budget ((1 / aInverse) ^ 2) rho scale
    delta12 delta26 hx hm h12_fit h26_fit
  have hshift := hydrogen_codata_recoil_shift_matches_derived ha hr h12
  have _ := h26
  refine ⟨⟨hbud.1, hbud.2⟩, by linarith [hshift.2], by linarith [hshift.1]⟩

theorem hrecoil_w6_radial_exclusion_and_fittability_matches_derived
    {aInverse rho : ℝ}
    (ha : aInverse ∈ alpha_inverse_codata2022.interval)
    (hr : rho ∈ proton_electron_mass_ratio.interval) :
    let a : ℝ := 1 / aInverse
    have ha_pos : 0 < a := by
      have hl := ha.1
      norm_num [Measurement.interval, alpha_inverse_codata2022] at hl
      exact one_div_pos.mpr (by linarith)
    have ha_lt1 : a < 1 := by
      have hl := ha.1
      norm_num [Measurement.interval, alpha_inverse_codata2022] at hl
      rw [div_lt_iff₀ (by linarith)]
      linarith
    (∃ scale : ℝ, 0 < scale ∧
      scale * CoulombFiniteMass.transition12 (a ^ 2) rho = (hydrogen_1s_2s.value : ℝ)) ∧
    (∀ scale : ℝ,
      scale * (CoulombFiniteMass.displayedEnergy (a ^ 2) rho
        (CoulombDirac.hydrogen2SLevel ha_pos ha_lt1).E 2 0 (-1) -
        CoulombFiniteMass.displayedEnergy (a ^ 2) rho
        (CoulombDirac.hydrogen1SLevel ha_pos ha_lt1).E 1 0 (-1)) ∈ hydrogen_1s_2s.interval →
      scale * ((CoulombFiniteMass.displayedEnergy (a ^ 2) rho
        (CoulombDirac.hydrogen6PHalfLevel ha_pos ha_lt1).E 6 1 1 +
        2 * CoulombFiniteMass.displayedEnergy (a ^ 2) rho
        (CoulombDirac.hydrogen6PThreeHalvesLevel ha_pos ha_lt1).E 6 1 (-2)) / 3 -
        CoulombFiniteMass.displayedEnergy (a ^ 2) rho
        (CoulombDirac.hydrogen2SLevel ha_pos ha_lt1).E 2 0 (-1)) ∉
        hydrogen_2s_6p_2026.interval) ∧
    HydrogenFiniteMassCertificate := by
  intro a ha_pos ha_lt1
  have hx := hydrogen_codata_coupling_input ha
  have hm := hydrogen_mass_input hr
  have hr_pos : 0 < rho := by linarith [hm.1]
  refine ⟨hydrogen_finite_mass_first_line_fittable (a ^ 2) rho hx hr_pos, ?_,
    hydrogen_finite_mass_certificate⟩
  intro scale h12
  exact hydrogen_excludes_displayed_mass_model a rho scale ha_pos hx hr_pos
    (CoulombDirac.hydrogen1SLevel ha_pos ha_lt1)
    (CoulombDirac.hydrogen2SLevel ha_pos ha_lt1)
    (CoulombDirac.hydrogen6PHalfLevel ha_pos ha_lt1)
    (CoulombDirac.hydrogen6PThreeHalvesLevel ha_pos ha_lt1) h12

theorem hrecoil_w9_three_model_remainder_hierarchy_matches_derived
    {aInverse rho nu12 nu26 : ℝ}
    (ha : aInverse ∈ alpha_inverse_codata2022.interval)
    (hr : rho ∈ proton_electron_mass_ratio.interval)
    (h12 : nu12 ∈ hydrogen_1s_2s.interval)
    (h26 : nu26 ∈ hydrogen_2s_6p_2026.interval) :
    let x : ℝ := (1 / aInverse) ^ 2
    (8 / 27 : ℝ) < CoulombFiniteMass.transitionRatio x rho ∧
    CoulombFiniteMass.transitionRatio x rho < CoulombDirac.transitionRatio x ∧
    nu26 - CoulombDirac.transitionRatio x * nu12 <
      nu26 - CoulombFiniteMass.transitionRatio x rho * nu12 ∧
    nu26 - CoulombFiniteMass.transitionRatio x rho * nu12 <
      nu26 - (8 / 27 : ℝ) * nu12 ∧
    nu26 - CoulombDirac.transitionRatio x * nu12 ∈
      Set.Icc (1062022000 : ℝ) 1062026000 ∧
    nu26 - CoulombFiniteMass.transitionRatio x rho * nu12 ∈
      Set.Icc (1067167000 : ℝ) 1067171000 := by
  intro x
  have hx : CoulombDirac.couplingBox x := hydrogen_codata_coupling_input ha
  have hm : CoulombFiniteMass.massRatioBox rho := hydrogen_mass_input hr
  have hr_pos : 0 < rho := by linarith [hm.1]
  have hrb := CoulombFiniteMass.transitionRatio_bounds hx hm
  have hlt_dirac := CoulombFiniteMass.transitionRatio_lt_dirac hx hr_pos
  have hgt_bohr : (8 / 27 : ℝ) < CoulombFiniteMass.transitionRatio x rho := by
    linarith [hrb.1]
  have hdirac_rem := hydrogen_additional_correction_required hx h12 h26
  have hfm_rem := hydrogen_finite_mass_remainder_required hx hm h12 h26
  have hnu12_pos : 0 < nu12 := by
    have hl := h12.1
    norm_num [Measurement.interval, hydrogen_1s_2s] at hl
    linarith
  have hm1 := mul_lt_mul_of_pos_right hlt_dirac hnu12_pos
  have hm2 := mul_lt_mul_of_pos_right hgt_bohr hnu12_pos
  exact ⟨hgt_bohr, hlt_dirac, by linarith, by linarith,
    ⟨hdirac_rem.1, hdirac_rem.2⟩, ⟨hfm_rem.1, hfm_rem.2⟩⟩

theorem hrecoil_w9_central_calibrated_prediction_and_exclusion_matches_derived
    {aInverse rho : ℝ}
    (ha : aInverse ∈ alpha_inverse_codata2022.interval)
    (hr : rho ∈ proton_electron_mass_ratio.interval) :
    let x : ℝ := (1 / aInverse) ^ 2
    let scale : ℝ := (hydrogen_1s_2s.value : ℝ) / CoulombFiniteMass.transition12 x rho
    0 < scale ∧
    scale * CoulombFiniteMass.transition12 x rho = (hydrogen_1s_2s.value : ℝ) ∧
    scale * CoulombFiniteMass.transition26 x rho =
      CoulombFiniteMass.transitionRatio x rho * (hydrogen_1s_2s.value : ℝ) ∧
    scale * CoulombFiniteMass.transition26 x rho ∈ hydrogenFiniteMassBand ∧
    scale * CoulombFiniteMass.transition26 x rho ∉ hydrogen_2s_6p_2026.interval := by
  intro x scale
  have hx : CoulombDirac.couplingBox x := hydrogen_codata_coupling_input ha
  have hm : CoulombFiniteMass.massRatioBox rho := hydrogen_mass_input hr
  have hr_pos : 0 < rho := by linarith [hm.1]
  have hp := CoulombFiniteMass.transition12_pos hx hr_pos
  have hscale_pos : 0 < scale := div_pos (by norm_num [hydrogen_1s_2s]) hp
  have hfit : scale * CoulombFiniteMass.transition12 x rho = (hydrogen_1s_2s.value : ℝ) :=
    div_mul_cancel₀ _ (ne_of_gt hp)
  have hfit_mem : scale * CoulombFiniteMass.transition12 x rho ∈ hydrogen_1s_2s.interval := by
    rw [hfit]
    exact hydrogen_1s_2s.value_mem_interval
  have h26_eq : scale * CoulombFiniteMass.transition26 x rho =
      CoulombFiniteMass.transitionRatio x rho * (hydrogen_1s_2s.value : ℝ) := by
    rw [CoulombFiniteMass.scale_cancels x rho scale hx hr_pos, hfit]
  have hband : scale * CoulombFiniteMass.transition26 x rho ∈ hydrogenFiniteMassBand := by
    rw [h26_eq]
    exact hydrogen_finite_mass_prediction_in_band hx hm hydrogen_1s_2s.value_mem_interval
  have hexcl : scale * CoulombFiniteMass.transition26 x rho ∉ hydrogen_2s_6p_2026.interval :=
    hydrogen_excludes_quadratic_mass_scale x rho scale hx hr_pos hfit_mem
  exact ⟨hscale_pos, hfit, h26_eq, hband, hexcl⟩

theorem hrecoil_w14_net_dirac_recoil_shift_over_bohr_matches_derived
    {aInverse rho nu12 : ℝ}
    (ha : aInverse ∈ alpha_inverse_codata2022.interval)
    (hr : rho ∈ proton_electron_mass_ratio.interval)
    (h12 : nu12 ∈ hydrogen_1s_2s.interval) :
    let x : ℝ := (1 / aInverse) ^ 2
    (CoulombFiniteMass.transitionRatio x rho - 8 / 27) * nu12 =
      (CoulombDirac.transitionRatio x - 8 / 27) * nu12 +
        (CoulombFiniteMass.transitionRatio x rho - CoulombDirac.transitionRatio x) * nu12 ∧
    (4318271000 : ℝ) ≤ (CoulombFiniteMass.transitionRatio x rho - 8 / 27) * nu12 ∧
    (CoulombFiniteMass.transitionRatio x rho - 8 / 27) * nu12 ≤ 4318280000 ∧
    ¬ hydrogen_2s_6p_2026.consistentWith hydrogenFiniteMassBand := by
  intro x
  have hx : CoulombDirac.couplingBox x := hydrogen_codata_coupling_input ha
  have hm : CoulombFiniteMass.massRatioBox rho := hydrogen_mass_input hr
  have hdirac := hydrogen_dirac_correction_bounds hx h12
  have hrecoil := hydrogen_quadratic_mass_shift hx hm h12
  refine ⟨by ring, by linarith [hdirac.1, hrecoil.1], by linarith [hdirac.2, hrecoil.2],
    hydrogen_refutes_finite_mass_band⟩

theorem hrecoil_w14_zero_1s2s_remainder_special_case_matches_derived
    {aInverse rho scale delta26 : ℝ}
    (ha : aInverse ∈ alpha_inverse_codata2022.interval)
    (hr : rho ∈ proton_electron_mass_ratio.interval)
    (h12_fit : scale * CoulombFiniteMass.transition12 ((1 / aInverse) ^ 2) rho ∈
      hydrogen_1s_2s.interval)
    (h26_fit : scale * CoulombFiniteMass.transition26 ((1 / aInverse) ^ 2) rho + delta26 ∈
      hydrogen_2s_6p_2026.interval) :
    let x : ℝ := (1 / aInverse) ^ 2
    delta26 - CoulombFiniteMass.transitionRatio x rho * 0 = delta26 ∧
    delta26 ∈ Set.Icc (1067167000 : ℝ) 1067171000 ∧
    HydrogenFiniteMassCertificate := by
  intro x
  have hx : CoulombDirac.couplingBox x := hydrogen_codata_coupling_input ha
  have hm : CoulombFiniteMass.massRatioBox rho := hydrogen_mass_input hr
  have h12_zero : scale * CoulombFiniteMass.transition12 x rho + 0 ∈ hydrogen_1s_2s.interval := by
    rw [add_zero]
    exact h12_fit
  have hbud := hydrogen_omitted_terms_must_meet_budget x rho scale 0 delta26 hx hm h12_zero h26_fit
  exact ⟨by ring, ⟨by linarith [hbud.1], by linarith [hbud.2]⟩, hydrogen_finite_mass_certificate⟩

theorem hrecoil_w18_three_stage_frequency_reconstruction_matches_derived
    {aInverse rho nu12 : ℝ}
    (ha : aInverse ∈ alpha_inverse_codata2022.interval)
    (hr : rho ∈ proton_electron_mass_ratio.interval)
    (h12 : nu12 ∈ hydrogen_1s_2s.interval) :
    let x : ℝ := (1 / aInverse) ^ 2
    CoulombFiniteMass.transitionRatio x rho * nu12 =
      (8 / 27) * nu12 +
        (CoulombDirac.transitionRatio x - 8 / 27) * nu12 +
        (CoulombFiniteMass.transitionRatio x rho - CoulombDirac.transitionRatio x) * nu12 ∧
    CoulombFiniteMass.transitionRatio x rho * nu12 ∈ hydrogenFiniteMassBand ∧
    CoulombFiniteMass.transitionRatio x rho * nu12 - (8 / 27) * nu12 ∈
      Set.Icc (4318271000 : ℝ) 4318280000 ∧
    ¬ hydrogen_2s_6p_2026.consistentWith hydrogenFiniteMassBand := by
  intro x
  have hx : CoulombDirac.couplingBox x := hydrogen_codata_coupling_input ha
  have hm : CoulombFiniteMass.massRatioBox rho := hydrogen_mass_input hr
  have h14 := hrecoil_w14_net_dirac_recoil_shift_over_bohr_matches_derived ha hr h12
  refine ⟨by ring,
    hydrogen_finite_mass_prediction_in_band hx hm h12,
    ⟨by linarith [h14.2.1], by linarith [h14.2.2.1]⟩,
    hydrogen_refutes_finite_mass_band⟩

theorem hrecoil_w18_cascade_omitted_budget_equivalence_matches_derived
    {aInverse rho scale delta12 delta26 : ℝ}
    (ha : aInverse ∈ alpha_inverse_codata2022.interval)
    (hr : rho ∈ proton_electron_mass_ratio.interval)
    (h12_fit : scale * CoulombFiniteMass.transition12 ((1 / aInverse) ^ 2) rho + delta12 ∈
      hydrogen_1s_2s.interval)
    (h26_fit : scale * CoulombFiniteMass.transition26 ((1 / aInverse) ^ 2) rho + delta26 ∈
      hydrogen_2s_6p_2026.interval) :
    let x : ℝ := (1 / aInverse) ^ 2
    (delta12 + delta26) - (1 + CoulombFiniteMass.transitionRatio x rho) * delta12 =
      delta26 - CoulombFiniteMass.transitionRatio x rho * delta12 ∧
    (delta12 + delta26) - (1 + CoulombFiniteMass.transitionRatio x rho) * delta12 ∈
      Set.Icc (1067167000 : ℝ) 1067171000 ∧
    HydrogenFiniteMassCertificate := by
  intro x
  have hx : CoulombDirac.couplingBox x := hydrogen_codata_coupling_input ha
  have hm : CoulombFiniteMass.massRatioBox rho := hydrogen_mass_input hr
  have hbud := hydrogen_omitted_terms_must_meet_budget x rho scale delta12 delta26 hx hm h12_fit h26_fit
  exact ⟨by ring, ⟨by linarith [hbud.1], by linarith [hbud.2]⟩, hydrogen_finite_mass_certificate⟩

theorem hrecoil_w22_cascade_frequency_sum_and_difference_matches_derived
    {aInverse rho nu12 : ℝ}
    (ha : aInverse ∈ alpha_inverse_codata2022.interval)
    (hr : rho ∈ proton_electron_mass_ratio.interval)
    (h12 : nu12 ∈ hydrogen_1s_2s.interval) :
    let x : ℝ := (1 / aInverse) ^ 2
    nu12 + CoulombFiniteMass.transitionRatio x rho * nu12 =
      (1 + CoulombFiniteMass.transitionRatio x rho) * nu12 ∧
    nu12 - CoulombFiniteMass.transitionRatio x rho * nu12 =
      (1 - CoulombFiniteMass.transitionRatio x rho) * nu12 ∧
    nu12 + CoulombFiniteMass.transitionRatio x rho * nu12 ∈
      Set.Icc (3196750594627586 : ℝ) 3196750594629860 ∧
    nu12 - CoulombFiniteMass.transitionRatio x rho * nu12 ∈
      Set.Icc (1735372231744176 : ℝ) 1735372231746450 ∧
    ¬ hydrogen_2s_6p_2026.consistentWith hydrogenFiniteMassBand := by
  intro x
  have hx : CoulombDirac.couplingBox x := hydrogen_codata_coupling_input ha
  have hm : CoulombFiniteMass.massRatioBox rho := hydrogen_mass_input hr
  rcases hydrogen_finite_mass_prediction_in_band hx hm h12 with ⟨ml, mu⟩
  rcases h12 with ⟨hl, hu⟩
  norm_num [hydrogenFiniteMassBand, Measurement.interval, hydrogen_1s_2s] at ml mu hl hu
  refine ⟨by ring, by ring,
    ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩,
    hydrogen_refutes_finite_mass_band⟩

theorem hrecoil_w22_experimental_gap_decomposition_and_bohr_miss_matches_derived
    {aInverse rho nu12 nu26 : ℝ}
    (ha : aInverse ∈ alpha_inverse_codata2022.interval)
    (hr : rho ∈ proton_electron_mass_ratio.interval)
    (h12 : nu12 ∈ hydrogen_1s_2s.interval)
    (h26 : nu26 ∈ hydrogen_2s_6p_2026.interval) :
    let x : ℝ := (1 / aInverse) ^ 2
    nu26 - (8 / 27) * nu12 =
      (nu26 - CoulombFiniteMass.transitionRatio x rho * nu12) +
        (CoulombFiniteMass.transitionRatio x rho - 8 / 27) * nu12 ∧
    nu26 - CoulombFiniteMass.transitionRatio x rho * nu12 ∈
      Set.Icc (1067167000 : ℝ) 1067171000 ∧
    nu26 - (8 / 27) * nu12 ∈
      Set.Icc (5385438000 : ℝ) 5385451000 ∧
    HydrogenFiniteMassCertificate := by
  intro x
  have hx : CoulombDirac.couplingBox x := hydrogen_codata_coupling_input ha
  have hm : CoulombFiniteMass.massRatioBox rho := hydrogen_mass_input hr
  have hrem := hydrogen_finite_mass_remainder_required hx hm h12 h26
  have h14 := hrecoil_w14_net_dirac_recoil_shift_over_bohr_matches_derived ha hr h12
  refine ⟨by ring,
    ⟨hrem.1, hrem.2⟩,
    ⟨by linarith [hrem.1, h14.2.1], by linarith [hrem.2, h14.2.2.1]⟩,
    hydrogen_finite_mass_certificate⟩

theorem hrecoil_w26_finite_mass_vs_dirac_remainder_shift_and_enclosure_matches_derived
    {aInverse rho nu12 nu26 : ℝ}
    (ha : aInverse ∈ alpha_inverse_codata2022.interval)
    (hr : rho ∈ proton_electron_mass_ratio.interval)
    (h12 : nu12 ∈ hydrogen_1s_2s.interval)
    (h26 : nu26 ∈ hydrogen_2s_6p_2026.interval) :
    let x : ℝ := (1 / aInverse) ^ 2
    (nu26 - CoulombFiniteMass.transitionRatio x rho * nu12) -
      (nu26 - CoulombDirac.transitionRatio x * nu12) =
      (CoulombDirac.transitionRatio x - CoulombFiniteMass.transitionRatio x rho) * nu12 ∧
    nu26 - CoulombDirac.transitionRatio x * nu12 =
      (nu26 - CoulombFiniteMass.transitionRatio x rho * nu12) +
        (CoulombFiniteMass.transitionRatio x rho - CoulombDirac.transitionRatio x) * nu12 ∧
    (nu26 - CoulombFiniteMass.transitionRatio x rho * nu12) -
      (nu26 - CoulombDirac.transitionRatio x * nu12) ∈
      Set.Icc (5142000 : ℝ) 5148000 ∧
    nu26 - CoulombDirac.transitionRatio x * nu12 ∈
      Set.Icc (1062022000 : ℝ) 1062026000 ∧
    HydrogenFiniteMassCertificate := by
  intro x
  have hx : CoulombDirac.couplingBox x := hydrogen_codata_coupling_input ha
  have hm : CoulombFiniteMass.massRatioBox rho := hydrogen_mass_input hr
  have hrecoil := hydrogen_quadratic_mass_shift hx hm h12
  have hdirac_rem := hydrogen_additional_correction_required hx h12 h26
  refine ⟨by ring, by ring,
    ⟨by linarith [hrecoil.2], by linarith [hrecoil.1]⟩,
    ⟨hdirac_rem.1, hdirac_rem.2⟩,
    hydrogen_finite_mass_certificate⟩

theorem hrecoil_w26_transition_difference_omitted_budget_and_central_remainder_matches_derived
    {aInverse rho scale delta12 delta26 : ℝ}
    (ha : aInverse ∈ alpha_inverse_codata2022.interval)
    (hr : rho ∈ proton_electron_mass_ratio.interval)
    (h12_fit : scale * CoulombFiniteMass.transition12 ((1 / aInverse) ^ 2) rho + delta12 ∈
      hydrogen_1s_2s.interval)
    (h26_fit : scale * CoulombFiniteMass.transition26 ((1 / aInverse) ^ 2) rho + delta26 ∈
      hydrogen_2s_6p_2026.interval) :
    let x : ℝ := (1 / aInverse) ^ 2
    (1 - CoulombFiniteMass.transitionRatio x rho) * delta12 - (delta12 - delta26) =
      delta26 - CoulombFiniteMass.transitionRatio x rho * delta12 ∧
    (1 - CoulombFiniteMass.transitionRatio x rho) * delta12 - (delta12 - delta26) ∈
      Set.Icc (1067167000 : ℝ) 1067171000 ∧
    (hydrogen_2s_6p_2026.value : ℝ) -
      CoulombFiniteMass.transitionRatio x rho * (hydrogen_1s_2s.value : ℝ) ∈
      Set.Icc (1067167000 : ℝ) 1067171000 ∧
    ¬ hydrogen_2s_6p_2026.consistentWith hydrogenFiniteMassBand := by
  intro x
  have hx : CoulombDirac.couplingBox x := hydrogen_codata_coupling_input ha
  have hm : CoulombFiniteMass.massRatioBox rho := hydrogen_mass_input hr
  have hbud := hydrogen_omitted_terms_must_meet_budget x rho scale delta12 delta26 hx hm h12_fit h26_fit
  have hcent := hydrogen_finite_mass_remainder_required hx hm
    hydrogen_1s_2s.value_mem_interval hydrogen_2s_6p_2026.value_mem_interval
  exact ⟨by ring,
    ⟨by linarith [hbud.1], by linarith [hbud.2]⟩,
    ⟨hcent.1, hcent.2⟩,
    hydrogen_refutes_finite_mass_band⟩

theorem hrecoil_w30_three_stage_experimental_bohr_miss_and_dirac_shift_matches_derived
    {aInverse rho nu12 nu26 : ℝ}
    (ha : aInverse ∈ alpha_inverse_codata2022.interval)
    (hr : rho ∈ proton_electron_mass_ratio.interval)
    (h12 : nu12 ∈ hydrogen_1s_2s.interval)
    (h26 : nu26 ∈ hydrogen_2s_6p_2026.interval) :
    let x : ℝ := (1 / aInverse) ^ 2
    nu26 - (8 / 27) * nu12 =
      (CoulombDirac.transitionRatio x - 8 / 27) * nu12 +
        (CoulombFiniteMass.transitionRatio x rho - CoulombDirac.transitionRatio x) * nu12 +
        (nu26 - CoulombFiniteMass.transitionRatio x rho * nu12) ∧
    nu26 - (8 / 27) * nu12 =
      (CoulombDirac.transitionRatio x - 8 / 27) * nu12 +
        (nu26 - CoulombDirac.transitionRatio x * nu12) ∧
    (CoulombDirac.transitionRatio x - 8 / 27) * nu12 ∈
      Set.Icc (4323413000 : ℝ) 4323428000 ∧
    (CoulombFiniteMass.transitionRatio x rho - CoulombDirac.transitionRatio x) * nu12 ∈
      Set.Icc (-5148000 : ℝ) (-5142000) ∧
    HydrogenFiniteMassCertificate := by
  intro x
  have hx : CoulombDirac.couplingBox x := hydrogen_codata_coupling_input ha
  have hm : CoulombFiniteMass.massRatioBox rho := hydrogen_mass_input hr
  have h14 := hrecoil_w14_net_dirac_recoil_shift_over_bohr_matches_derived ha hr h12
  have hrecoil := hydrogen_quadratic_mass_shift hx hm h12
  have _ := h26
  refine ⟨by ring, by ring,
    ⟨by linarith [h14.2.1, hrecoil.2], by linarith [h14.2.2.1, hrecoil.1]⟩,
    ⟨hrecoil.1, hrecoil.2⟩,
    hydrogen_finite_mass_certificate⟩

theorem hrecoil_w30_experimental_cascade_sum_and_difference_remainders_matches_derived
    {aInverse rho nu12 nu26 : ℝ}
    (ha : aInverse ∈ alpha_inverse_codata2022.interval)
    (hr : rho ∈ proton_electron_mass_ratio.interval)
    (h12 : nu12 ∈ hydrogen_1s_2s.interval)
    (h26 : nu26 ∈ hydrogen_2s_6p_2026.interval) :
    let x : ℝ := (1 / aInverse) ^ 2
    (nu12 + nu26) - (1 + CoulombFiniteMass.transitionRatio x rho) * nu12 =
      nu26 - CoulombFiniteMass.transitionRatio x rho * nu12 ∧
    (1 - CoulombFiniteMass.transitionRatio x rho) * nu12 - (nu12 - nu26) =
      nu26 - CoulombFiniteMass.transitionRatio x rho * nu12 ∧
    (nu12 + nu26) - (1 + CoulombFiniteMass.transitionRatio x rho) * nu12 ∈
      Set.Icc (1067167000 : ℝ) 1067171000 ∧
    (1 - CoulombFiniteMass.transitionRatio x rho) * nu12 - (nu12 - nu26) ∈
      Set.Icc (1067167000 : ℝ) 1067171000 ∧
    ¬ hydrogen_2s_6p_2026.consistentWith hydrogenFiniteMassBand := by
  intro x
  have hx : CoulombDirac.couplingBox x := hydrogen_codata_coupling_input ha
  have hm : CoulombFiniteMass.massRatioBox rho := hydrogen_mass_input hr
  have hrem := hydrogen_finite_mass_remainder_required hx hm h12 h26
  refine ⟨by ring, by ring,
    ⟨by linarith [hrem.1], by linarith [hrem.2]⟩,
    ⟨by linarith [hrem.1], by linarith [hrem.2]⟩,
    hydrogen_refutes_finite_mass_band⟩

theorem hrecoil_w34_dirac_casc_matches_derived
    {aInverse rho nu12 nu26 : ℝ}
    (ha : aInverse ∈ alpha_inverse_codata2022.interval)
    (hr : rho ∈ proton_electron_mass_ratio.interval)
    (h12 : nu12 ∈ hydrogen_1s_2s.interval)
    (h26 : nu26 ∈ hydrogen_2s_6p_2026.interval) :
    let x : ℝ := (1 / aInverse) ^ 2
    (nu12 + nu26) - (1 + CoulombDirac.transitionRatio x) * nu12 =
      nu26 - CoulombDirac.transitionRatio x * nu12 ∧
    (1 - CoulombDirac.transitionRatio x) * nu12 - (nu12 - nu26) =
      nu26 - CoulombDirac.transitionRatio x * nu12 ∧
    (nu12 + nu26) - (1 + CoulombDirac.transitionRatio x) * nu12 ∈
      Set.Icc (1062019000 : ℝ) 1062029000 ∧
    (1 - CoulombDirac.transitionRatio x) * nu12 - (nu12 - nu26) ∈
      Set.Icc (1062019000 : ℝ) 1062029000 ∧
    HydrogenFiniteMassCertificate := by
  intro x
  have hx : CoulombDirac.couplingBox x := hydrogen_codata_coupling_input ha
  have _ := hr
  have h26d := hydrogen_additional_correction_required hx h12 h26
  refine ⟨by ring, by ring,
    ⟨by linarith [h26d.1], by linarith [h26d.2]⟩,
    ⟨by linarith [h26d.1], by linarith [h26d.2]⟩,
    hydrogen_finite_mass_certificate⟩

theorem hrecoil_w34_bohr_casc_matches_derived
    {aInverse rho nu12 nu26 : ℝ}
    (ha : aInverse ∈ alpha_inverse_codata2022.interval)
    (hr : rho ∈ proton_electron_mass_ratio.interval)
    (h12 : nu12 ∈ hydrogen_1s_2s.interval)
    (h26 : nu26 ∈ hydrogen_2s_6p_2026.interval) :
    let x : ℝ := (1 / aInverse) ^ 2
    (nu12 + nu26) - (35 / 27) * nu12 = nu26 - (8 / 27) * nu12 ∧
    (19 / 27) * nu12 - (nu12 - nu26) = nu26 - (8 / 27) * nu12 ∧
    ((nu12 + nu26) - (1 + CoulombFiniteMass.transitionRatio x rho) * nu12) -
      ((nu12 + nu26) - (1 + CoulombDirac.transitionRatio x) * nu12) =
      -(CoulombFiniteMass.transitionRatio x rho - CoulombDirac.transitionRatio x) * nu12 ∧
    (nu12 + nu26) - (35 / 27) * nu12 ∈
      Set.Icc (5385438000 : ℝ) 5385451000 ∧
    -(CoulombFiniteMass.transitionRatio x rho - CoulombDirac.transitionRatio x) * nu12 ∈
      Set.Icc (5142000 : ℝ) 5148000 ∧
    ¬ hydrogen_2s_6p_2026.consistentWith hydrogenFiniteMassBand := by
  intro x
  have hx : CoulombDirac.couplingBox x := hydrogen_codata_coupling_input ha
  have hm : CoulombFiniteMass.massRatioBox rho := hydrogen_mass_input hr
  have hbohr := Set.mem_Icc.mp
    (hrecoil_w22_experimental_gap_decomposition_and_bohr_miss_matches_derived ha hr h12 h26).2.2.1
  have hrecoil := hydrogen_quadratic_mass_shift hx hm h12
  refine ⟨by ring, by ring, by ring,
    ⟨by linarith [hbohr.1], by linarith [hbohr.2]⟩,
    ⟨by linarith [hrecoil.2], by linarith [hrecoil.1]⟩,
    hydrogen_refutes_finite_mass_band⟩

example : CoulombFiniteMass.massRatioBox (proton_electron_mass_ratio.value : ℝ) :=
  hydrogen_mass_input proton_electron_mass_ratio.value_mem_interval
assert_no_sorry hydrogen_finite_mass_certificate
assert_pure_kernel hydrogen_finite_mass_certificate
assert_pure_kernel hydrogen_codata_finite_mass_band_matches_derived
assert_pure_kernel hydrogen_codata_recoil_shift_matches_derived
assert_pure_kernel hrecoil_w6_omitted_budget_and_widening_matches_derived
assert_pure_kernel hrecoil_w6_radial_exclusion_and_fittability_matches_derived
assert_pure_kernel hrecoil_w9_three_model_remainder_hierarchy_matches_derived
assert_pure_kernel hrecoil_w9_central_calibrated_prediction_and_exclusion_matches_derived
assert_pure_kernel hrecoil_w14_net_dirac_recoil_shift_over_bohr_matches_derived
assert_pure_kernel hrecoil_w14_zero_1s2s_remainder_special_case_matches_derived
assert_pure_kernel hrecoil_w18_three_stage_frequency_reconstruction_matches_derived
assert_pure_kernel hrecoil_w18_cascade_omitted_budget_equivalence_matches_derived
assert_pure_kernel hrecoil_w22_cascade_frequency_sum_and_difference_matches_derived
assert_pure_kernel hrecoil_w22_experimental_gap_decomposition_and_bohr_miss_matches_derived
assert_pure_kernel hrecoil_w26_finite_mass_vs_dirac_remainder_shift_and_enclosure_matches_derived
assert_pure_kernel hrecoil_w26_transition_difference_omitted_budget_and_central_remainder_matches_derived
assert_pure_kernel hrecoil_w30_three_stage_experimental_bohr_miss_and_dirac_shift_matches_derived
assert_pure_kernel hrecoil_w30_experimental_cascade_sum_and_difference_remainders_matches_derived
assert_pure_kernel hrecoil_w34_dirac_casc_matches_derived
assert_pure_kernel hrecoil_w34_bohr_casc_matches_derived
end PhysProof
