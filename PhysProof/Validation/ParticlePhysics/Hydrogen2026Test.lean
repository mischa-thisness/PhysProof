import PhysProof.Validation.ParticlePhysics.SpectralTest
import PhysProof.Validation.ParticlePhysics.HydrogenRecoilEnclosure
import PhysProof.Util.AssertPureKernel

/-! Hydrogen 2026 — experiment resolves the Rydberg approximation — The 2026 hydrogen 2S–6P centroid and the stored 1S–2S interval cannot both fit any common pure inverse-square. -/

set_option linter.style.longLine false

namespace PhysProof

def hydrogen_2s_6p_2026 : Measurement where
  experimentName := "Maisenbacher 2026 hydrogen 2S–6P fine-structure centroid"
  source := "Maisenbacher et al., Nature (2026), Table 1; arXiv:2602.14980v1"
  doi := "10.1038/s41586-026-10124-3"
  year := 2026
  value := 730690248610790
  uncertainty := 480
  uncertainty_nonneg := by norm_num
  dimension := Dimension.frequency

theorem rydbergTransition_2s_6p (R : ℚ) :
    rydbergTransition R 2 6 (by norm_num) (by norm_num) = R * 2 / 9 := by
  norm_num [rydbergTransition]
  ring

theorem rydberg_two_transition_ratio (R : ℚ) :
    rydbergTransition R 2 6 (by norm_num) (by norm_num) =
      (8 / 27 : ℚ) * rydbergTransition R 1 2 (by norm_num) (by norm_num) := by
  rw [rydbergTransition_2s_6p, rydbergTransition_1s_2s]
  ring

noncomputable def hydrogenLeadingBand : Set ℝ :=
  Set.Icc ((8 / 27 : ℝ) * ((hydrogen_1s_2s.value : ℝ) - hydrogen_1s_2s.uncertainty))
    ((8 / 27 : ℝ) * ((hydrogen_1s_2s.value : ℝ) + hydrogen_1s_2s.uncertainty))

theorem rydberg_scaled_prediction_in_band (R : ℚ)
    (h : (rydbergTransition R 1 2 (by norm_num) (by norm_num) : ℝ) ∈
      hydrogen_1s_2s.interval) :
    (rydbergTransition R 2 6 (by norm_num) (by norm_num) : ℝ) ∈ hydrogenLeadingBand := by
  rw [rydberg_two_transition_ratio]
  push_cast
  exact ⟨mul_le_mul_of_nonneg_left h.1 (by norm_num),
    mul_le_mul_of_nonneg_left h.2 (by norm_num)⟩

theorem hydrogen2026_intervals_separated :
    (8 / 27 : ℝ) * ((hydrogen_1s_2s.value : ℝ) + hydrogen_1s_2s.uncertainty) <
    (hydrogen_2s_6p_2026.value : ℝ) - hydrogen_2s_6p_2026.uncertainty := by
  norm_num [hydrogen_1s_2s, hydrogen_2s_6p_2026]

theorem hydrogen2026_excludes_common_rydberg_scale :
    ∀ R : ℚ,
      (rydbergTransition R 1 2 (by norm_num) (by norm_num) : ℝ) ∈ hydrogen_1s_2s.interval →
      (rydbergTransition R 2 6 (by norm_num) (by norm_num) : ℝ) ∉ hydrogen_2s_6p_2026.interval := by
  intro R hfirst hsecond
  have hband := rydberg_scaled_prediction_in_band R hfirst
  exact (not_le_of_gt hydrogen2026_intervals_separated) (hsecond.1.trans hband.2)

theorem hydrogen2026_excludes_real_scale :
    ∀ R : ℝ, R * 3 / 4 ∈ hydrogen_1s_2s.interval →
      R * 2 / 9 ∉ hydrogen_2s_6p_2026.interval := by
  intro R hfirst hsecond
  have hs := hydrogen2026_intervals_separated
  have hupper := hfirst.2
  have hlower := hsecond.1
  change R * 3 / 4 ≤ _ at hupper
  change _ ≤ R * 2 / 9 at hlower
  linarith

theorem hydrogen2026_refutes_leading_band :
    ¬ hydrogen_2s_6p_2026.consistentWith hydrogenLeadingBand := by
  intro h
  have hb := h hydrogen_2s_6p_2026.value_mem_interval
  norm_num [hydrogenLeadingBand, hydrogen_1s_2s, hydrogen_2s_6p_2026] at hb

def Hydrogen2026Certificate : Prop :=
  (∀ R : ℚ, rydbergTransition R 2 6 (by norm_num) (by norm_num) =
    (8 / 27 : ℚ) * rydbergTransition R 1 2 (by norm_num) (by norm_num)) ∧
  (∀ R : ℚ,
    (rydbergTransition R 1 2 (by norm_num) (by norm_num) : ℝ) ∈ hydrogen_1s_2s.interval →
    (rydbergTransition R 2 6 (by norm_num) (by norm_num) : ℝ) ∉ hydrogen_2s_6p_2026.interval) ∧
  ∀ R : ℝ, R * 3 / 4 ∈ hydrogen_1s_2s.interval →
    R * 2 / 9 ∉ hydrogen_2s_6p_2026.interval

theorem hydrogen2026_certificate : Hydrogen2026Certificate :=
  ⟨rydberg_two_transition_ratio, hydrogen2026_excludes_common_rydberg_scale,
    hydrogen2026_excludes_real_scale⟩

example : rydbergTransition (hydrogen_1s_2s.value * 4 / 3) 1 2
    (by norm_num) (by norm_num) = hydrogen_1s_2s.value := by
  rw [rydbergTransition_1s_2s]
  ring

assert_no_sorry hydrogen2026_certificate
assert_pure_kernel hydrogen2026_certificate
assert_pure_kernel hydrogen2026_refutes_leading_band

theorem hydrogen_correction_residual_matches_derived (R delta12 delta26 : ℝ) :
    (R * 2 / 9 + delta26) - (8 / 27 : ℝ) * (R * 3 / 4 + delta12) =
      delta26 - (8 / 27 : ℝ) * delta12 := by ring

noncomputable def hydrogenCorrectionResidualBand : Set ℝ :=
  Set.Icc (((hydrogen_2s_6p_2026.value : ℝ) - hydrogen_2s_6p_2026.uncertainty) -
    (8 / 27 : ℝ) * ((hydrogen_1s_2s.value : ℝ) + hydrogen_1s_2s.uncertainty))
    (((hydrogen_2s_6p_2026.value : ℝ) + hydrogen_2s_6p_2026.uncertainty) -
    (8 / 27 : ℝ) * ((hydrogen_1s_2s.value : ℝ) - hydrogen_1s_2s.uncertainty))

theorem hydrogen_observed_residual_bound {nu12 nu26 : ℝ}
    (h12 : nu12 ∈ hydrogen_1s_2s.interval) (h26 : nu26 ∈ hydrogen_2s_6p_2026.interval) :
    nu26 - (8 / 27 : ℝ) * nu12 ∈ hydrogenCorrectionResidualBand := by
  change _ ≤ _ ∧ _ ≤ _
  constructor <;> linarith [h12.1, h12.2, h26.1, h26.2]

theorem hydrogen_corrections_must_meet_budget (R delta12 delta26 : ℝ)
    (h12 : R * 3 / 4 + delta12 ∈ hydrogen_1s_2s.interval)
    (h26 : R * 2 / 9 + delta26 ∈ hydrogen_2s_6p_2026.interval) :
    delta26 - (8 / 27 : ℝ) * delta12 ∈ hydrogenCorrectionResidualBand := by
  simpa [hydrogen_correction_residual_matches_derived] using
    hydrogen_observed_residual_bound h12 h26

theorem hydrogen_residual_interval_exact :
    hydrogenCorrectionResidualBand =
      Set.Icc (145406982138 / 27 : ℝ) (145407008234 / 27 : ℝ) := by
  norm_num [hydrogenCorrectionResidualBand, hydrogen_1s_2s, hydrogen_2s_6p_2026]

theorem hydrogen_residual_endpoints_attained :
    (((hydrogen_2s_6p_2026.value : ℝ) - hydrogen_2s_6p_2026.uncertainty) -
      (8 / 27 : ℝ) * ((hydrogen_1s_2s.value : ℝ) + hydrogen_1s_2s.uncertainty) =
      (145406982138 / 27 : ℝ)) ∧
    (((hydrogen_2s_6p_2026.value : ℝ) + hydrogen_2s_6p_2026.uncertainty) -
      (8 / 27 : ℝ) * ((hydrogen_1s_2s.value : ℝ) - hydrogen_1s_2s.uncertainty) =
      (145407008234 / 27 : ℝ)) := by
  norm_num [hydrogen_1s_2s, hydrogen_2s_6p_2026]

theorem hydrogen_codata_coupling_input {aInverse : ℝ}
    (h : aInverse ∈ alpha_inverse_codata2022.interval) :
    CoulombDirac.couplingBox ((1 / aInverse) ^ 2) := by
  have hl := h.1
  have hu := h.2
  norm_num [Measurement.interval, alpha_inverse_codata2022] at hl hu
  have hp : 0 < aInverse := by linarith
  apply CoulombDirac.alpha_envelope_in_couplingBox
  · apply (le_div_iff₀ hp).2
    linarith
  · apply (div_le_iff₀ hp).2
    linarith

noncomputable def hydrogenDiracBand : Set ℝ :=
  Set.Icc ((29629804946397 / 100000000000000 : ℝ) *
      ((hydrogen_1s_2s.value : ℝ) - hydrogen_1s_2s.uncertainty))
    ((29629804946488 / 100000000000000 : ℝ) *
      ((hydrogen_1s_2s.value : ℝ) + hydrogen_1s_2s.uncertainty))

theorem hydrogen_dirac_prediction_in_band {x nu12 : ℝ}
    (hx : CoulombDirac.couplingBox x) (h12 : nu12 ∈ hydrogen_1s_2s.interval) :
    CoulombDirac.transitionRatio x * nu12 ∈ hydrogenDiracBand := by
  have hr := CoulombDirac.transitionRatio_bounds hx
  have hn : 0 ≤ nu12 := by
    have h := h12.1
    norm_num [Measurement.interval, hydrogen_1s_2s] at h
    linarith
  change _ ≤ _ ∧ _ ≤ _
  constructor
  · exact mul_le_mul hr.1 h12.1 (by norm_num [hydrogen_1s_2s]) (by linarith [hr.1])
  · exact mul_le_mul hr.2 h12.2 hn (by norm_num)

theorem hydrogen_dirac_correction_bounds {x nu12 : ℝ}
    (hx : CoulombDirac.couplingBox x) (h12 : nu12 ∈ hydrogen_1s_2s.interval) :
    (4323419000 : ℝ) ≤ (CoulombDirac.transitionRatio x - 8 / 27) * nu12 ∧
      (CoulombDirac.transitionRatio x - 8 / 27) * nu12 ≤ 4323422000 := by
  have h := hydrogen_dirac_prediction_in_band hx h12
  rcases h12 with ⟨hl, hu⟩
  rcases h with ⟨hlo, hhi⟩
  norm_num [hydrogenDiracBand, Measurement.interval, hydrogen_1s_2s] at hl hu hlo hhi
  constructor <;> nlinarith

theorem hydrogen_additional_correction_required {x nu12 nu26 : ℝ}
    (hx : CoulombDirac.couplingBox x) (h12 : nu12 ∈ hydrogen_1s_2s.interval)
    (h26 : nu26 ∈ hydrogen_2s_6p_2026.interval) :
    (1062022000 : ℝ) ≤ nu26 - CoulombDirac.transitionRatio x * nu12 ∧
      nu26 - CoulombDirac.transitionRatio x * nu12 ≤ 1062026000 := by
  have h := hydrogen_dirac_prediction_in_band hx h12
  rcases h with ⟨hl, hu⟩
  rcases h26 with ⟨hlo, hhi⟩
  norm_num [hydrogenDiracBand, Measurement.interval, hydrogen_1s_2s,
    hydrogen_2s_6p_2026] at hl hu hlo hhi
  constructor <;> linarith

theorem hydrogen2026_excludes_dirac_scale (a scale : ℝ) (ha : 0 < a)
    (hx : CoulombDirac.couplingBox (a ^ 2))
    (h12 : scale * (CoulombDirac.energy a 1 1 - CoulombDirac.energy a 0 1) ∈
      hydrogen_1s_2s.interval) :
    scale * ((CoulombDirac.energy a 5 1 + 2 * CoulombDirac.energy a 4 2) / 3 -
      CoulombDirac.energy a 1 1) ∉ hydrogen_2s_6p_2026.interval := by
  rw [CoulombDirac.centroid_scale_cancels a scale ha hx]
  intro h26
  have h := hydrogen_additional_correction_required hx h12 h26
  linarith [h.1]

theorem hydrogen2026_excludes_radial_model (a scale : ℝ) (ha : 0 < a)
    (hx : CoulombDirac.couplingBox (a ^ 2))
    (s1 : CoulombDirac.RegularPolynomialLevel a 0 (-1))
    (s2 : CoulombDirac.RegularPolynomialLevel a 1 (-1))
    (p1 : CoulombDirac.RegularPolynomialLevel a 5 1)
    (p3 : CoulombDirac.RegularPolynomialLevel a 4 (-2))
    (h12 : scale * (s2.E - s1.E) ∈ hydrogen_1s_2s.interval) :
    scale * ((p1.E + 2 * p3.E) / 3 - s2.E) ∉ hydrogen_2s_6p_2026.interval := by
  rw [s2.energy_eq, s1.energy_eq, CoulombDirac.energy_neg_k,
    CoulombDirac.energy_neg_k] at h12
  rw [p1.energy_eq, p3.energy_eq, s2.energy_eq, CoulombDirac.energy_neg_k,
    CoulombDirac.energy_neg_k]
  exact hydrogen2026_excludes_dirac_scale a scale ha hx h12

theorem hydrogen2026_refutes_dirac_band :
    ¬ hydrogen_2s_6p_2026.consistentWith hydrogenDiracBand := by
  intro h
  have hb := h hydrogen_2s_6p_2026.value_mem_interval
  norm_num [hydrogenDiracBand, hydrogen_1s_2s, hydrogen_2s_6p_2026] at hb

theorem hydrogen_dirac_first_transition_fittable (a : ℝ) (ha : 0 < a)
    (hx : CoulombDirac.couplingBox (a ^ 2)) :
    ∃ scale : ℝ, 0 < scale ∧
      scale * (CoulombDirac.energy a 1 1 - CoulombDirac.energy a 0 1) =
        (hydrogen_1s_2s.value : ℝ) := by
  have hp : 0 < CoulombDirac.energy a 1 1 - CoulombDirac.energy a 0 1 := by
    rw [CoulombDirac.transition12_matches_energy a ha]
    exact mul_pos (sq_pos_of_pos ha) (CoulombDirac.transition12_pos hx)
  refine ⟨(hydrogen_1s_2s.value : ℝ) /
    (CoulombDirac.energy a 1 1 - CoulombDirac.energy a 0 1), ?_, ?_⟩
  · exact div_pos (by norm_num [hydrogen_1s_2s]) hp
  · exact div_mul_cancel₀ _ (ne_of_gt hp)

theorem hydrogen_dirac_model_inhabited (a : ℝ) (ha : 0 < a)
    (hx : CoulombDirac.couplingBox (a ^ 2)) :
    Nonempty (CoulombDirac.RegularPolynomialLevel a 0 (-1)) ∧
    Nonempty (CoulombDirac.RegularPolynomialLevel a 1 (-1)) ∧
    Nonempty (CoulombDirac.RegularPolynomialLevel a 5 1) ∧
    Nonempty (CoulombDirac.RegularPolynomialLevel a 4 (-2)) := by
  apply CoulombDirac.hydrogen_four_levels_exist ha
  have h := hx.2
  nlinarith

def HydrogenCorrectionCertificate : Prop :=
  (∀ R delta12 delta26 : ℝ,
    (R * 2 / 9 + delta26) - (8 / 27 : ℝ) * (R * 3 / 4 + delta12) =
      delta26 - (8 / 27 : ℝ) * delta12) ∧
  (hydrogenCorrectionResidualBand =
    Set.Icc (145406982138 / 27 : ℝ) (145407008234 / 27 : ℝ)) ∧
  (∀ x : ℝ, CoulombDirac.couplingBox x →
    (29629804946397 / 100000000000000 : ℝ) ≤ CoulombDirac.transitionRatio x ∧
      CoulombDirac.transitionRatio x ≤ (29629804946488 / 100000000000000 : ℝ)) ∧
  (∀ x nu12 : ℝ, CoulombDirac.couplingBox x → nu12 ∈ hydrogen_1s_2s.interval →
    (4323419000 : ℝ) ≤ (CoulombDirac.transitionRatio x - 8 / 27) * nu12 ∧
      (CoulombDirac.transitionRatio x - 8 / 27) * nu12 ≤ 4323422000) ∧
  (∀ x nu12 nu26 : ℝ, CoulombDirac.couplingBox x →
    nu12 ∈ hydrogen_1s_2s.interval → nu26 ∈ hydrogen_2s_6p_2026.interval →
    (1062022000 : ℝ) ≤ nu26 - CoulombDirac.transitionRatio x * nu12 ∧
      nu26 - CoulombDirac.transitionRatio x * nu12 ≤ 1062026000) ∧
  (∀ (a scale : ℝ), 0 < a → CoulombDirac.couplingBox (a ^ 2) →
    ∀ (s1 : CoulombDirac.RegularPolynomialLevel a 0 (-1))
      (s2 : CoulombDirac.RegularPolynomialLevel a 1 (-1))
      (p1 : CoulombDirac.RegularPolynomialLevel a 5 1)
      (p3 : CoulombDirac.RegularPolynomialLevel a 4 (-2)),
    scale * (s2.E - s1.E) ∈ hydrogen_1s_2s.interval →
      scale * ((p1.E + 2 * p3.E) / 3 - s2.E) ∉ hydrogen_2s_6p_2026.interval) ∧
  (¬ hydrogen_2s_6p_2026.consistentWith hydrogenDiracBand) ∧
  (∀ a : ℝ, 0 < a → CoulombDirac.couplingBox (a ^ 2) →
    Nonempty (CoulombDirac.RegularPolynomialLevel a 0 (-1)) ∧
    Nonempty (CoulombDirac.RegularPolynomialLevel a 1 (-1)) ∧
    Nonempty (CoulombDirac.RegularPolynomialLevel a 5 1) ∧
    Nonempty (CoulombDirac.RegularPolynomialLevel a 4 (-2))) ∧
  (∀ a : ℝ, 0 < a → CoulombDirac.couplingBox (a ^ 2) →
    ∃ scale : ℝ, 0 < scale ∧
      scale * (CoulombDirac.energy a 1 1 - CoulombDirac.energy a 0 1) =
        (hydrogen_1s_2s.value : ℝ))

theorem hydrogen_correction_certificate : HydrogenCorrectionCertificate :=
  ⟨hydrogen_correction_residual_matches_derived, hydrogen_residual_interval_exact,
    fun _ => CoulombDirac.transitionRatio_bounds,
    fun _ _ => hydrogen_dirac_correction_bounds,
    fun _ _ _ => hydrogen_additional_correction_required,
    hydrogen2026_excludes_radial_model, hydrogen2026_refutes_dirac_band,
    hydrogen_dirac_model_inhabited, hydrogen_dirac_first_transition_fittable⟩

example : hydrogenCorrectionResidualBand.Nonempty := by
  rw [hydrogen_residual_interval_exact]
  exact Set.nonempty_Icc.mpr (by norm_num)

assert_no_sorry hydrogen_correction_certificate
assert_pure_kernel hydrogen_correction_certificate
assert_pure_kernel hydrogen_dirac_correction_bounds
assert_pure_kernel hydrogen_residual_interval_exact
assert_pure_kernel hydrogen_residual_endpoints_attained
noncomputable def hydrogenFiniteMassBand : Set ℝ :=
  Set.Icc ((29629804737761 / 100000000000000 : ℝ) *
      ((hydrogen_1s_2s.value : ℝ) - hydrogen_1s_2s.uncertainty))
    ((29629804737852 / 100000000000000 : ℝ) *
      ((hydrogen_1s_2s.value : ℝ) + hydrogen_1s_2s.uncertainty))

theorem hydrogen_refutes_finite_mass_band :
    ¬ hydrogen_2s_6p_2026.consistentWith hydrogenFiniteMassBand := by
  intro h
  have hb := h hydrogen_2s_6p_2026.value_mem_interval
  norm_num [hydrogenFiniteMassBand, hydrogen_1s_2s, hydrogen_2s_6p_2026] at hb

assert_pure_kernel hydrogen_refutes_finite_mass_band

theorem h2026_dirac_shift_and_residual_matches_derived :
    (∀ x nu12 : ℝ, CoulombDirac.couplingBox x → nu12 ∈ hydrogen_1s_2s.interval →
      (4323419000 : ℝ) ≤ (CoulombDirac.transitionRatio x - 8 / 27) * nu12 ∧
        (CoulombDirac.transitionRatio x - 8 / 27) * nu12 ≤ 4323422000) ∧
    (∀ x nu12 nu26 : ℝ, CoulombDirac.couplingBox x →
      nu12 ∈ hydrogen_1s_2s.interval → nu26 ∈ hydrogen_2s_6p_2026.interval →
      (1062022000 : ℝ) ≤ nu26 - CoulombDirac.transitionRatio x * nu12 ∧
        nu26 - CoulombDirac.transitionRatio x * nu12 ≤ 1062026000) ∧
    ¬ hydrogen_2s_6p_2026.consistentWith hydrogenDiracBand ∧
    ¬ hydrogen_2s_6p_2026.consistentWith hydrogenFiniteMassBand :=
  ⟨fun _ _ => hydrogen_dirac_correction_bounds,
   fun _ _ _ => hydrogen_additional_correction_required,
   hydrogen2026_refutes_dirac_band,
   hydrogen_refutes_finite_mass_band⟩

assert_pure_kernel h2026_dirac_shift_and_residual_matches_derived

theorem h2026_rydberg_ratio_and_budget_matches_derived :
    (∀ R : ℚ,
      rydbergTransition R 2 6 (by norm_num) (by norm_num) =
        (8 / 27 : ℚ) * rydbergTransition R 1 2 (by norm_num) (by norm_num)) ∧
    hydrogenCorrectionResidualBand =
      Set.Icc (145406982138 / 27 : ℝ) (145407008234 / 27 : ℝ) ∧
    ¬ hydrogen_2s_6p_2026.consistentWith hydrogenLeadingBand :=
  ⟨rydberg_two_transition_ratio,
   hydrogen_residual_interval_exact,
   hydrogen2026_refutes_leading_band⟩

assert_pure_kernel h2026_rydberg_ratio_and_budget_matches_derived

example :
    hydrogenCorrectionResidualBand =
      Set.Icc (145406982138 / 27 : ℝ) (145407008234 / 27 : ℝ) :=
  h2026_rydberg_ratio_and_budget_matches_derived.2.1

theorem h2026_w7_finite_mass_recoil_enclosure_matches_derived :
    (∀ rho ∈ proton_electron_mass_ratio.interval, CoulombFiniteMass.massRatioBox rho) ∧
    (∀ x rho nu12 : ℝ, CoulombDirac.couplingBox x → CoulombFiniteMass.massRatioBox rho →
      nu12 ∈ hydrogen_1s_2s.interval →
      CoulombFiniteMass.transitionRatio x rho * nu12 ∈ hydrogenFiniteMassBand) ∧
    (∀ x rho : ℝ, CoulombDirac.couplingBox x → CoulombFiniteMass.massRatioBox rho →
      CoulombFiniteMass.transitionRatio x rho < CoulombDirac.transitionRatio x) ∧
    ¬ hydrogen_2s_6p_2026.consistentWith hydrogenFiniteMassBand := by
  refine ⟨?_, ?_,
          fun _ _ hx hrho =>
            CoulombFiniteMass.transitionRatio_lt_dirac hx (by linarith [hrho.1]),
          hydrogen_refutes_finite_mass_band⟩
  · intro rho hrho
    rcases hrho with ⟨hl, hu⟩
    norm_num [Measurement.interval, proton_electron_mass_ratio] at hl hu
    exact ⟨by linarith, by linarith⟩
  · intro x rho nu12 hx hrho h12
    have hr := CoulombFiniteMass.transitionRatio_bounds hx hrho
    have hn : 0 ≤ nu12 := by
      have h := h12.1
      norm_num [Measurement.interval, hydrogen_1s_2s] at h
      linarith
    change _ ≤ _ ∧ _ ≤ _
    exact ⟨mul_le_mul hr.1 h12.1 (by norm_num [hydrogen_1s_2s]) (by linarith [hr.1]),
           mul_le_mul hr.2 h12.2 hn (by norm_num)⟩

assert_pure_kernel h2026_w7_finite_mass_recoil_enclosure_matches_derived

theorem h2026_w7_radial_levels_and_codata_alpha_matches_derived :
    (∀ aInverse ∈ alpha_inverse_codata2022.interval,
      CoulombDirac.couplingBox ((1 / aInverse) ^ 2)) ∧
    (∀ (a scale : ℝ), 0 < a → CoulombDirac.couplingBox (a ^ 2) →
      ∀ (s1 : CoulombDirac.RegularPolynomialLevel a 0 (-1))
        (s2 : CoulombDirac.RegularPolynomialLevel a 1 (-1))
        (p1 : CoulombDirac.RegularPolynomialLevel a 5 1)
        (p3 : CoulombDirac.RegularPolynomialLevel a 4 (-2)),
      scale * (s2.E - s1.E) ∈ hydrogen_1s_2s.interval →
        scale * ((p1.E + 2 * p3.E) / 3 - s2.E) ∉ hydrogen_2s_6p_2026.interval) ∧
    (∀ a : ℝ, 0 < a → CoulombDirac.couplingBox (a ^ 2) →
      Nonempty (CoulombDirac.RegularPolynomialLevel a 0 (-1)) ∧
      Nonempty (CoulombDirac.RegularPolynomialLevel a 1 (-1)) ∧
      Nonempty (CoulombDirac.RegularPolynomialLevel a 5 1) ∧
      Nonempty (CoulombDirac.RegularPolynomialLevel a 4 (-2))) ∧
    (∀ a : ℝ, 0 < a → CoulombDirac.couplingBox (a ^ 2) →
      ∃ scale : ℝ, 0 < scale ∧
        scale * (CoulombDirac.energy a 1 1 - CoulombDirac.energy a 0 1) =
          (hydrogen_1s_2s.value : ℝ)) ∧
    HydrogenCorrectionCertificate :=
  ⟨fun _ => hydrogen_codata_coupling_input,
   hydrogen2026_excludes_radial_model,
   hydrogen_dirac_model_inhabited,
   hydrogen_dirac_first_transition_fittable,
   hydrogen_correction_certificate⟩

assert_pure_kernel h2026_w7_radial_levels_and_codata_alpha_matches_derived

example :
    ∀ rho ∈ proton_electron_mass_ratio.interval, CoulombFiniteMass.massRatioBox rho :=
  h2026_w7_finite_mass_recoil_enclosure_matches_derived.1

theorem h2026_s990_residual_band_width_and_midpoint_matches_derived :
    (145407008234 / 27 : ℝ) - 145406982138 / 27 =
      2 * (hydrogen_2s_6p_2026.uncertainty : ℝ) +
        (16 / 27 : ℝ) * (hydrogen_1s_2s.uncertainty : ℝ) ∧
    (145407008234 / 27 : ℝ) - 145406982138 / 27 = 26096 / 27 ∧
    (((145406982138 / 27 : ℝ) + 145407008234 / 27) / 2) ∈
      Set.Icc (5385444266 : ℝ) 5385444267 ∧
    ¬ hydrogen_2s_6p_2026.consistentWith hydrogenLeadingBand ∧
    HydrogenCorrectionCertificate := by
  refine ⟨?_, by norm_num, ?_,
          hydrogen2026_refutes_leading_band, hydrogen_correction_certificate⟩
  · simp only [hydrogen_2s_6p_2026, hydrogen_1s_2s]
    norm_num
  · simp only [Set.mem_Icc]
    norm_num

assert_pure_kernel h2026_s990_residual_band_width_and_midpoint_matches_derived

theorem h2026_s990_dirac_decomposition_and_band_gaps_matches_derived :
    (∀ x nu12 nu26 : ℝ,
      ((CoulombDirac.transitionRatio x - 8 / 27) * nu12) +
        (nu26 - CoulombDirac.transitionRatio x * nu12) =
      nu26 - (8 / 27) * nu12) ∧
    hydrogenDiracBand ⊆ Set.Icc (730689186585671 : ℝ) 730689186587923 ∧
    (8 / 27 : ℝ) * ((hydrogen_1s_2s.value : ℝ) + hydrogen_1s_2s.uncertainty) =
      19728491305496232 / 27 ∧
    (19728491305496232 / 27 : ℝ) < 730689186585671 ∧
    (730689186587923 : ℝ) <
      (hydrogen_2s_6p_2026.value : ℝ) - hydrogen_2s_6p_2026.uncertainty ∧
    ¬ hydrogen_2s_6p_2026.consistentWith hydrogenFiniteMassBand ∧
    ¬ hydrogen_2s_6p_2026.consistentWith hydrogenDiracBand := by
  refine ⟨fun _ _ _ => by ring, ?_, by norm_num [hydrogen_1s_2s], by norm_num,
          by norm_num [hydrogen_2s_6p_2026],
          hydrogen_refutes_finite_mass_band, hydrogen2026_refutes_dirac_band⟩
  unfold hydrogenDiracBand
  exact Set.Icc_subset_Icc (by norm_num [hydrogen_1s_2s]) (by norm_num [hydrogen_1s_2s])

assert_pure_kernel h2026_s990_dirac_decomposition_and_band_gaps_matches_derived

theorem h2026_s994_post_dirac_residual_and_dirac_shift_ratio_matches_derived :
    (hydrogen_2s_6p_2026.value : ℝ) - 730689186587923 = 1062022867 ∧
    (730689186585671 : ℝ) - 19728491305496232 / 27 = 116732316885 / 27 ∧
    (4323419143 : ℝ) < (730689186585671 : ℝ) - 19728491305496232 / 27 ∧
    (730689186585671 : ℝ) - 19728491305496232 / 27 < 4323419144 ∧
    (802 / 1000 : ℝ) < (116732316885 / 27 : ℝ) / (145406995186 / 27) ∧
    ¬ hydrogen_2s_6p_2026.consistentWith hydrogenDiracBand ∧
    HydrogenCorrectionCertificate := by
  refine ⟨by norm_num [hydrogen_2s_6p_2026],
          by norm_num,
          by norm_num,
          by norm_num,
          by norm_num,
          hydrogen2026_refutes_dirac_band,
          hydrogen_correction_certificate⟩

assert_pure_kernel h2026_s994_post_dirac_residual_and_dirac_shift_ratio_matches_derived

theorem h2026_s994_balmer_2s_6p_to_1s_2s_exact_deviation_and_width_ratio_matches_derived :
    (∀ R : ℚ,
      rydbergTransition R 2 6 (by norm_num) (by norm_num) -
        (8 / 27 : ℚ) * rydbergTransition R 1 2 (by norm_num) (by norm_num) = 0) ∧
    (hydrogen_2s_6p_2026.value : ℝ) - (8 / 27) * (hydrogen_1s_2s.value : ℝ) =
      145406995186 / 27 ∧
    ((730689186587923 : ℝ) - 730689186585671) /
      ((19728491305496232 / 27 : ℝ) - 19728491305496056 / 27) = 15201 / 44 ∧
    147 * (hydrogen_1s_2s.uncertainty / hydrogen_1s_2s.value) <
      hydrogen_2s_6p_2026.uncertainty / hydrogen_2s_6p_2026.value ∧
    HydrogenCorrectionCertificate := by
  refine ⟨?_,
          by norm_num [hydrogen_2s_6p_2026, hydrogen_1s_2s],
          by norm_num,
          by norm_num [hydrogen_2s_6p_2026, hydrogen_1s_2s],
          hydrogen_correction_certificate⟩
  intro R
  unfold rydbergTransition
  norm_num
  ring

assert_pure_kernel h2026_s994_balmer_2s_6p_to_1s_2s_exact_deviation_and_width_ratio_matches_derived

theorem h2026_s998_finite_mass_to_dirac_recoil_shift_and_band_ordering_matches_derived :
    (29629804946397 / 100000000000000 : ℝ) - 29629804737761 / 100000000000000 =
      208636 / 100000000000000 ∧
    (5145091 : ℝ) <
      (208636 / 100000000000000 : ℝ) * (hydrogen_1s_2s.value : ℝ) ∧
    (208636 / 100000000000000 : ℝ) * (hydrogen_1s_2s.value : ℝ) < 5145092 ∧
    (8 / 27 : ℝ) * ((hydrogen_1s_2s.value : ℝ) + hydrogen_1s_2s.uncertainty) <
      (29629804737761 / 100000000000000 : ℝ) *
        ((hydrogen_1s_2s.value : ℝ) - hydrogen_1s_2s.uncertainty) ∧
    (29629804737852 / 100000000000000 : ℝ) *
        ((hydrogen_1s_2s.value : ℝ) + hydrogen_1s_2s.uncertainty) <
      (29629804946488 / 100000000000000 : ℝ) *
        ((hydrogen_1s_2s.value : ℝ) + hydrogen_1s_2s.uncertainty) ∧
    ¬ hydrogen_2s_6p_2026.consistentWith hydrogenFiniteMassBand ∧
    ¬ hydrogen_2s_6p_2026.consistentWith hydrogenDiracBand ∧
    Hydrogen2026Certificate := by
  refine ⟨by norm_num,
          by norm_num [hydrogen_1s_2s],
          by norm_num [hydrogen_1s_2s],
          by norm_num [hydrogen_1s_2s],
          by norm_num [hydrogen_1s_2s],
          hydrogen_refutes_finite_mass_band,
          hydrogen2026_refutes_dirac_band,
          hydrogen2026_certificate⟩

assert_pure_kernel h2026_s998_finite_mass_to_dirac_recoil_shift_and_band_ordering_matches_derived

theorem h2026_s998_three_step_residual_partition_and_sigma_multiples_matches_derived :
    (88 / 27 : ℝ) + 116732316885 / 27 + 2252 + 1062022867 = 145406995186 / 27 ∧
    2212547 * (hydrogen_2s_6p_2026.uncertainty : ℝ) < 1062022867 ∧
    (1062022867 : ℝ) < 2212548 * (hydrogen_2s_6p_2026.uncertainty : ℝ) ∧
    11219675 * (hydrogen_2s_6p_2026.uncertainty : ℝ) < 145406995186 / 27 ∧
    (145406995186 / 27 : ℝ) < 11219676 * (hydrogen_2s_6p_2026.uncertainty : ℝ) ∧
    ¬ hydrogen_2s_6p_2026.consistentWith hydrogenLeadingBand ∧
    HydrogenCorrectionCertificate := by
  refine ⟨by norm_num,
          by norm_num [hydrogen_2s_6p_2026],
          by norm_num [hydrogen_2s_6p_2026],
          by norm_num [hydrogen_2s_6p_2026],
          by norm_num [hydrogen_2s_6p_2026],
          hydrogen2026_refutes_leading_band,
          hydrogen_correction_certificate⟩

assert_pure_kernel h2026_s998_three_step_residual_partition_and_sigma_multiples_matches_derived

theorem h2026_s1002_balmer_gamma_to_delta_cascade_and_1s_6s_sum_matches_derived :
    (∀ R : ℚ,
      rydbergTransition R 1 2 (by norm_num) (by norm_num) +
        rydbergTransition R 2 6 (by norm_num) (by norm_num) =
      rydbergTransition R 1 6 (by norm_num) (by norm_num)) ∧
    (∀ R : ℚ,
      rydbergTransition R 2 6 (by norm_num) (by norm_num) -
        rydbergTransition R 2 4 (by norm_num) (by norm_num) =
      rydbergTransition R 4 6 (by norm_num) (by norm_num)) ∧
    (∀ R : ℚ,
      rydbergTransition R 4 6 (by norm_num) (by norm_num) =
        (5 / 32 : ℚ) * rydbergTransition R 2 6 (by norm_num) (by norm_num)) ∧
    (hydrogen_1s_2s.value : ℝ) + (8 / 27 : ℝ) * (hydrogen_1s_2s.value : ℝ) =
      (35 / 27 : ℝ) * (hydrogen_1s_2s.value : ℝ) ∧
    hydrogen_2s_6p_2026.uncertainty * hydrogen_1s_2s.uncertainty = 5280 ∧
    HydrogenCorrectionCertificate := by
  refine ⟨?_, ?_, ?_, by ring, by norm_num [hydrogen_2s_6p_2026, hydrogen_1s_2s],
          hydrogen_correction_certificate⟩
  · intro R
    unfold rydbergTransition
    norm_num
    ring
  · intro R
    unfold rydbergTransition
    norm_num
    ring
  · intro R
    unfold rydbergTransition
    norm_num
    ring

assert_pure_kernel h2026_s1002_balmer_gamma_to_delta_cascade_and_1s_6s_sum_matches_derived

theorem h2026_s1002_residual_band_midpoint_and_dirac_to_additional_ratio_matches_derived :
    ((145406982138 / 27 : ℝ) + 145407008234 / 27) / 2 = 145406995186 / 27 ∧
    ((145407008234 / 27 : ℝ) - 145406982138 / 27) / 2 = 13048 / 27 ∧
    (hydrogen_2s_6p_2026.uncertainty : ℝ) + (8 / 27 : ℝ) * (hydrogen_1s_2s.uncertainty : ℝ) =
      13048 / 27 ∧
    (∀ x nu12 nu26 : ℝ, CoulombDirac.couplingBox x →
      nu12 ∈ hydrogen_1s_2s.interval → nu26 ∈ hydrogen_2s_6p_2026.interval →
      4 * (nu26 - CoulombDirac.transitionRatio x * nu12) <
        (CoulombDirac.transitionRatio x - 8 / 27) * nu12) ∧
    ¬ hydrogen_2s_6p_2026.consistentWith hydrogenDiracBand ∧
    Hydrogen2026Certificate := by
  refine ⟨by norm_num,
          by norm_num,
          by norm_num [hydrogen_2s_6p_2026, hydrogen_1s_2s],
          ?_,
          hydrogen2026_refutes_dirac_band,
          hydrogen2026_certificate⟩
  intro x nu12 nu26 hx h12 h26
  have hdir := hydrogen_dirac_correction_bounds hx h12
  have hadd := hydrogen_additional_correction_required hx h12 h26
  linarith [hdir.1, hadd.2]

assert_pure_kernel h2026_s1002_residual_band_midpoint_and_dirac_to_additional_ratio_matches_derived

theorem h2026_s1006_paschen_gamma_cascade_and_2s6p_to_1s2s_frequency_difference_matches_derived :
    (∀ R : ℚ,
      rydbergTransition R 2 3 (by norm_num) (by norm_num) +
        rydbergTransition R 3 6 (by norm_num) (by norm_num) =
      rydbergTransition R 2 6 (by norm_num) (by norm_num)) ∧
    (∀ R : ℚ,
      rydbergTransition R 2 3 (by norm_num) (by norm_num) =
        (5 / 8 : ℚ) * rydbergTransition R 2 6 (by norm_num) (by norm_num)) ∧
    (∀ R : ℚ,
      rydbergTransition R 3 6 (by norm_num) (by norm_num) =
        (3 / 8 : ℚ) * rydbergTransition R 2 6 (by norm_num) (by norm_num)) ∧
    (hydrogen_1s_2s.value : ℝ) - (8 / 27 : ℝ) * (hydrogen_1s_2s.value : ℝ) =
      (19 / 27 : ℝ) * (hydrogen_1s_2s.value : ℝ) ∧
    hydrogen_1s_2s.value - hydrogen_2s_6p_2026.value = 1735371164576228 ∧
    HydrogenCorrectionCertificate := by
  refine ⟨?_, ?_, ?_, by ring, by norm_num [hydrogen_1s_2s, hydrogen_2s_6p_2026],
          hydrogen_correction_certificate⟩
  · intro R
    unfold rydbergTransition
    norm_num
    ring
  · intro R
    unfold rydbergTransition
    norm_num
    ring
  · intro R
    unfold rydbergTransition
    norm_num
    ring

assert_pure_kernel h2026_s1006_paschen_gamma_cascade_and_2s6p_to_1s2s_frequency_difference_matches_derived

theorem h2026_s1006_residual_band_span_ratio_and_dirac_share_complement_matches_derived :
    (hydrogen_2s_6p_2026.uncertainty : ℝ) /
      ((8 / 27 : ℝ) * (hydrogen_1s_2s.uncertainty : ℝ)) = 1620 / 11 ∧
    (1062022867 : ℝ) / (145406995186 / 27) < 198 / 1000 ∧
    4 * (1062022867 : ℝ) < 116732316885 / 27 ∧
    (116732316885 / 27 : ℝ) < 5 * (1062022867 : ℝ) ∧
    ¬ hydrogen_2s_6p_2026.consistentWith hydrogenDiracBand ∧
    Hydrogen2026Certificate := by
  refine ⟨by norm_num [hydrogen_2s_6p_2026, hydrogen_1s_2s],
          by norm_num,
          by norm_num,
          by norm_num,
          hydrogen2026_refutes_dirac_band,
          hydrogen2026_certificate⟩

assert_pure_kernel h2026_s1006_residual_band_span_ratio_and_dirac_share_complement_matches_derived

theorem h2026_s1010_2s5s6p_cascade_matches_derived :
    (∀ R : ℚ,
      rydbergTransition R 2 5 (by norm_num) (by norm_num) +
        rydbergTransition R 5 6 (by norm_num) (by norm_num) =
      rydbergTransition R 2 6 (by norm_num) (by norm_num)) ∧
    (∀ R : ℚ,
      rydbergTransition R 2 5 (by norm_num) (by norm_num) =
        (189 / 200 : ℚ) * rydbergTransition R 2 6 (by norm_num) (by norm_num)) ∧
    (∀ R : ℚ,
      rydbergTransition R 5 6 (by norm_num) (by norm_num) =
        (11 / 200 : ℚ) * rydbergTransition R 2 6 (by norm_num) (by norm_num)) ∧
    hydrogen_1s_2s.value + hydrogen_2s_6p_2026.value = 3196751661797808 ∧
    hydrogen_2s_6p_2026.uncertainty - hydrogen_1s_2s.uncertainty = 469 ∧
    HydrogenCorrectionCertificate := by
  refine ⟨?_, ?_, ?_,
          by norm_num [hydrogen_1s_2s, hydrogen_2s_6p_2026],
          by norm_num [hydrogen_2s_6p_2026, hydrogen_1s_2s],
          hydrogen_correction_certificate⟩
  · intro R
    unfold rydbergTransition
    norm_num
    ring
  · intro R
    unfold rydbergTransition
    norm_num
    ring
  · intro R
    unfold rydbergTransition
    norm_num
    ring

assert_pure_kernel h2026_s1010_2s5s6p_cascade_matches_derived

theorem h2026_s1010_dirac_share_matches_derived :
    (802 / 1000 : ℝ) < (116732316885 / 27 : ℝ) / (145406995186 / 27) ∧
    (116732316885 / 27 : ℝ) / (145406995186 / 27) < 803 / 1000 ∧
    (145406995186 / 27 : ℝ) - 116732316885 / 27 = 28674678301 / 27 ∧
    hydrogen_2s_6p_2026.uncertainty + hydrogen_1s_2s.uncertainty = 491 ∧
    ¬ hydrogen_2s_6p_2026.consistentWith hydrogenDiracBand ∧
    Hydrogen2026Certificate := by
  refine ⟨by norm_num,
          by norm_num,
          by norm_num,
          by norm_num [hydrogen_2s_6p_2026, hydrogen_1s_2s],
          hydrogen2026_refutes_dirac_band,
          hydrogen2026_certificate⟩

assert_pure_kernel h2026_s1010_dirac_share_matches_derived

end PhysProof
