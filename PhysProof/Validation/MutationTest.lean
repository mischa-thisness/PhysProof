import PhysProof.Validation.FundamentalConstantsTest

/-! Mutation Testing — Specification strength validation -- deliberately mutate experimental values and verify our framework catches the errors. -/

set_option linter.style.longLine false
namespace PhysProof

def z_mass_mutant : Measurement where
  experimentName := "Z mass MUTANT (deliberately wrong)"
  source := "Mutation test"
  doi := ""
  year := 2026
  value := 100
  uncertainty := 20 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

theorem z_mass_mutant_rejected :
    ¬ (z_mass_mutant.consistentWith (Set.Icc 88 95)) := by
  intro h
  have := (Measurement.consistentWith_Icc_iff z_mass_mutant 88 95).mp h
  simp [z_mass_mutant] at this
  linarith [this.2]

def alpha_inverse_mutant : Measurement where
  experimentName := "alpha^{-1} MUTANT (transposed digits)"
  source := "Mutation test"
  doi := ""
  year := 2026
  value := 137035999717 / 1000000000
  uncertainty := 21 / 1000000000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem alpha_mutant_rejected :
    ¬ (alpha_inverse_mutant.consistentWith
        (Set.Icc ((137035999156 : ℝ) / 1000000000)
                 ((137035999198 : ℝ) / 1000000000))) := by
  intro h
  have := (Measurement.consistentWith_Icc_iff
    alpha_inverse_mutant
    ((137035999156 : ℝ) / 1000000000)
    ((137035999198 : ℝ) / 1000000000)).mp h
  simp [alpha_inverse_mutant] at this
  push_cast at this
  linarith [this.2]

theorem alpha_transposed_passes_canonical_band :
    alpha_inverse_mutant.consistentWith (Set.Icc ((13703 : ℝ)/100) (13704/100)) :=
  Measurement.consistentWith_Icc _ _ _
    (by simp [alpha_inverse_mutant]; push_cast; norm_num)
    (by simp [alpha_inverse_mutant]; push_cast; norm_num)

theorem alpha_mutant_transposition_delta_lock :
    alpha_inverse_mutant.value - alpha_inverse_codata2022.value = 54 / 100000000 ∧
      alpha_inverse_mutant.uncertainty = alpha_inverse_codata2022.uncertainty := by
  constructor <;> simp [alpha_inverse_mutant, alpha_inverse_codata2022] <;> norm_num

def proton_mass_gev_mutant : Measurement where
  experimentName := "Proton mass MUTANT (MeV in GeV field)"
  source := "Mutation test"
  doi := ""
  year := 2026
  value := 93827 / 100
  uncertainty := 1 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

theorem proton_unit_mutant_rejected :
    ¬ (proton_mass_gev_mutant.consistentWith (Set.Icc (8/10) (12/10))) := by
  intro h
  have := (Measurement.consistentWith_Icc_iff proton_mass_gev_mutant (8/10) (12/10)).mp h
  simp [proton_mass_gev_mutant] at this
  linarith [this.2]

def electron_mass_negative : Measurement where
  experimentName := "Electron mass MUTANT (negative)"
  source := "Mutation test"
  doi := ""
  year := 2026
  value := -51099895 / 100000000
  uncertainty := 1 / 100000000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

theorem negative_electron_rejected :
    ¬ (electron_mass_negative.consistentWith (Set.Icc (1/10) 1)) := by
  intro h
  have := (Measurement.consistentWith_Icc_iff electron_mass_negative (1/10) 1).mp h
  simp [electron_mass_negative] at this
  linarith [this.1]

def alpha_s_5sigma_high : Measurement where
  experimentName := "alpha_s MUTANT (5 sigma high)"
  source := "Mutation test"
  doi := ""
  year := 2026
  value := 1225 / 10000
  uncertainty := 9 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem alpha_s_5sigma_still_passes :
    alpha_s_5sigma_high.consistentWith (Set.Icc (10/100) (13/100)) :=
  Measurement.consistentWith_Icc _ _ _
    (by simp [alpha_s_5sigma_high]; norm_num)
    (by simp [alpha_s_5sigma_high]; norm_num)

theorem alpha_s_tighter_band_repair_certificate :
    alpha_s_mz.consistentWith (Set.Icc (115/1000) (121/1000)) ∧
    ¬ alpha_s_5sigma_high.consistentWith (Set.Icc (115/1000) (121/1000)) := by
  constructor
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [alpha_s_mz]; norm_num)
      (by simp [alpha_s_mz]; norm_num)
  · intro h
    have := (Measurement.consistentWith_Icc_iff alpha_s_5sigma_high
      (115/1000) (121/1000)).mp h
    simp [alpha_s_5sigma_high] at this
    linarith [this.2]

theorem mutation_z_and_alpha_rejection_matches_derived :
    z_mass_mutant.value - z_mass_mutant.uncertainty = 49999 / 500 ∧
    (95 : ℚ) < z_mass_mutant.value - z_mass_mutant.uncertainty ∧
    alpha_inverse_mutant.value - alpha_inverse_codata2022.value = 54 / 100000000 ∧
    alpha_inverse_mutant.value - alpha_inverse_mutant.uncertainty = 137035999696 / 10 ^ 9 ∧
    (137035999198 / 10 ^ 9 : ℚ) <
      alpha_inverse_mutant.value - alpha_inverse_mutant.uncertainty :=
  ⟨by unfold z_mass_mutant; norm_num,
   by unfold z_mass_mutant; norm_num,
   alpha_mutant_transposition_delta_lock.1,
   by unfold alpha_inverse_mutant; norm_num,
   by unfold alpha_inverse_mutant; norm_num⟩

theorem mutation_unit_and_sign_rejection_matches_derived :
    proton_mass_gev_mutant.value - proton_mass_gev_mutant.uncertainty = 93826 / 100 ∧
    (12 / 10 : ℚ) < proton_mass_gev_mutant.value - proton_mass_gev_mutant.uncertainty ∧
    electron_mass_negative.value + electron_mass_negative.uncertainty =
      -51099894 / 10 ^ 8 ∧
    electron_mass_negative.value + electron_mass_negative.uncertainty < 1 / 10 :=
  ⟨by unfold proton_mass_gev_mutant; norm_num,
   by unfold proton_mass_gev_mutant; norm_num,
   by unfold electron_mass_negative; norm_num,
   by unfold electron_mass_negative; norm_num⟩

theorem mutation_alpha_s_5sigma_shift_matches_derived :
    alpha_s_5sigma_high.value = alpha_s_mz.value + 5 * alpha_s_mz.uncertainty ∧
    alpha_s_5sigma_high.uncertainty = alpha_s_mz.uncertainty ∧
    (121 / 1000 : ℚ) < alpha_s_5sigma_high.value - alpha_s_5sigma_high.uncertainty ∧
    alpha_s_5sigma_high.consistentWith (Set.Icc (10 / 100) (13 / 100)) ∧
    alpha_s_mz.consistentWith (Set.Icc (115 / 1000) (121 / 1000)) :=
  ⟨by unfold alpha_s_5sigma_high alpha_s_mz; norm_num,
   by unfold alpha_s_5sigma_high alpha_s_mz; norm_num,
   by unfold alpha_s_5sigma_high; norm_num,
   alpha_s_5sigma_still_passes,
   alpha_s_tighter_band_repair_certificate.1⟩

def mutation_w4_sigma_offset (mutant_val real_val sigma : ℚ) : ℚ :=
  (mutant_val - real_val) / sigma

theorem mutation_w4_z_and_alpha_sigma_perturbation_matches_derived :
    mutation_w4_sigma_offset z_mass_mutant.value z_boson_mass.value z_boson_mass.uncertainty =
      4406 ∧
    z_mass_mutant.uncertainty = z_boson_mass.uncertainty ∧
    z_boson_mass.consistentWith (Set.Icc 88 95) ∧
    (95 : ℚ) < z_mass_mutant.value - z_mass_mutant.uncertainty ∧
    mutation_w4_sigma_offset alpha_inverse_mutant.value alpha_inverse_codata2022.value
        alpha_inverse_codata2022.uncertainty = 180 / 7 ∧
    alpha_inverse_mutant.consistentWith (Set.Icc ((13703 : ℝ) / 100) (13704 / 100)) ∧
    (137035999198 / 10 ^ 9 : ℚ) <
      alpha_inverse_mutant.value - alpha_inverse_mutant.uncertainty :=
  ⟨by unfold mutation_w4_sigma_offset z_mass_mutant z_boson_mass; norm_num,
   by unfold z_mass_mutant z_boson_mass; norm_num,
   z_boson_mass_consistent,
   by unfold z_mass_mutant; norm_num,
   by unfold mutation_w4_sigma_offset alpha_inverse_mutant alpha_inverse_codata2022; norm_num,
   alpha_transposed_passes_canonical_band,
   by unfold alpha_inverse_mutant; norm_num⟩

theorem mutation_w4_unit_and_sign_control_contrast_matches_derived :
    ((8 / 10 : ℚ) < proton_mass_mev.value / 1000 ∧
     proton_mass_mev.value / 1000 < 12 / 10) ∧
    |proton_mass_gev_mutant.value - proton_mass_mev.value| < 3 / 1000 ∧
    (12 / 10 : ℚ) < proton_mass_gev_mutant.value - proton_mass_gev_mutant.uncertainty ∧
    electron_mass_negative.value + electron_mass_mev.value = 69 / 100000000000 ∧
    electron_mass_mev.consistentWith (Set.Icc (1 / 10) 1) ∧
    electron_mass_negative.value + electron_mass_negative.uncertainty < 1 / 10 ∧
    mutation_w4_sigma_offset alpha_s_5sigma_high.value alpha_s_mz.value alpha_s_mz.uncertainty = 5 ∧
    (alpha_s_mz.consistentWith (Set.Icc (115 / 1000) (121 / 1000)) ∧
     (121 / 1000 : ℚ) < alpha_s_5sigma_high.value - alpha_s_5sigma_high.uncertainty) :=
  ⟨⟨by unfold proton_mass_mev; norm_num,
    by unfold proton_mass_mev; norm_num⟩,
   by unfold proton_mass_gev_mutant proton_mass_mev; norm_num,
   by unfold proton_mass_gev_mutant; norm_num,
   by unfold electron_mass_negative electron_mass_mev; norm_num,
   electron_mass_consistent,
   by unfold electron_mass_negative; norm_num,
   by unfold mutation_w4_sigma_offset alpha_s_5sigma_high alpha_s_mz; norm_num,
   ⟨alpha_s_tighter_band_repair_certificate.1, by unfold alpha_s_5sigma_high; norm_num⟩⟩

def mutation_w12_band_upper_margin (upper_bound val sigma : ℚ) : ℚ :=
  upper_bound - (val + sigma)

def mutation_w12_band_lower_margin (lower_bound val sigma : ℚ) : ℚ :=
  (val - sigma) - lower_bound

theorem mutation_w12_pull_hierarchy_and_band_margin_reversal_matches_derived :
    (mutation_w4_sigma_offset alpha_s_5sigma_high.value alpha_s_mz.value alpha_s_mz.uncertainty <
       mutation_w4_sigma_offset alpha_inverse_mutant.value alpha_inverse_codata2022.value
         alpha_inverse_codata2022.uncertainty ∧
     mutation_w4_sigma_offset alpha_inverse_mutant.value alpha_inverse_codata2022.value
         alpha_inverse_codata2022.uncertainty <
       mutation_w4_sigma_offset z_mass_mutant.value z_boson_mass.value z_boson_mass.uncertainty) ∧
    (∀ v σ k : ℚ, σ ≠ 0 → mutation_w4_sigma_offset (v + k * σ) v σ = k) ∧
    (mutation_w12_band_upper_margin 95 z_boson_mass.value z_boson_mass.uncertainty = 381 / 100 ∧
     mutation_w12_band_lower_margin 95 z_mass_mutant.value z_mass_mutant.uncertainty = 4998 / 1000) ∧
    (mutation_w12_band_upper_margin (121 / 1000) alpha_s_mz.value alpha_s_mz.uncertainty = 21 / 10000 ∧
     mutation_w12_band_lower_margin (121 / 1000) alpha_s_5sigma_high.value
       alpha_s_5sigma_high.uncertainty = 6 / 10000) ∧
    z_boson_mass.consistentWith (Set.Icc 88 95) ∧
    alpha_s_mz.consistentWith (Set.Icc (115 / 1000) (121 / 1000)) := by
  refine ⟨⟨by unfold mutation_w4_sigma_offset alpha_s_5sigma_high alpha_s_mz
                alpha_inverse_mutant alpha_inverse_codata2022; norm_num,
           by unfold mutation_w4_sigma_offset alpha_inverse_mutant alpha_inverse_codata2022
                z_mass_mutant z_boson_mass; norm_num⟩,
          fun v σ k hσ => by unfold mutation_w4_sigma_offset; field_simp [hσ]; ring,
          ⟨by unfold mutation_w12_band_upper_margin z_boson_mass; norm_num,
           by unfold mutation_w12_band_lower_margin z_mass_mutant; norm_num⟩,
          ⟨by unfold mutation_w12_band_upper_margin alpha_s_mz; norm_num,
           by unfold mutation_w12_band_lower_margin alpha_s_5sigma_high; norm_num⟩,
          z_boson_mass_consistent,
          alpha_s_tighter_band_repair_certificate.1⟩

theorem mutation_w12_unit_scale_and_sign_reflection_invariants_matches_derived :
    (proton_mass_mev.value / (proton_mass_mev.value / 1000) = 1000 ∧
     (38 : ℚ) < mutation_w12_band_lower_margin 900 proton_mass_mev.value proton_mass_mev.uncertainty ∧
     (41 : ℚ) < mutation_w12_band_upper_margin 980 proton_mass_mev.value proton_mass_mev.uncertainty) ∧
    ((∀ v σ : ℚ, mutation_w4_sigma_offset (-v) v σ = -2 * v / σ) ∧
     (41 / 100 : ℚ) <
       mutation_w12_band_lower_margin (1 / 10) electron_mass_mev.value
         electron_mass_mev.uncertainty) ∧
    ((5 / 1000 : ℚ) <
       mutation_w12_band_lower_margin (13703 / 100) alpha_inverse_codata2022.value
         alpha_inverse_codata2022.uncertainty ∧
     (4 / 1000 : ℚ) <
       mutation_w12_band_upper_margin (13704 / 100) alpha_inverse_codata2022.value
         alpha_inverse_codata2022.uncertainty) ∧
    proton_mass_mev.consistentWith (Set.Icc 900 980) ∧
    electron_mass_mev.consistentWith (Set.Icc (1 / 10) 1) ∧
    alpha_inverse_codata2022.consistentWith (Set.Icc ((13703 : ℝ) / 100) (13704 / 100)) := by
  refine ⟨⟨by unfold proton_mass_mev; norm_num,
           by unfold mutation_w12_band_lower_margin proton_mass_mev; norm_num,
           by unfold mutation_w12_band_upper_margin proton_mass_mev; norm_num⟩,
          ⟨fun v σ => by unfold mutation_w4_sigma_offset; ring,
           by unfold mutation_w12_band_lower_margin electron_mass_mev; norm_num⟩,
          ⟨by unfold mutation_w12_band_lower_margin alpha_inverse_codata2022; norm_num,
           by unfold mutation_w12_band_upper_margin alpha_inverse_codata2022; norm_num⟩,
          proton_mass_consistent,
          electron_mass_consistent,
          by rw [Measurement.consistentWith_Icc_iff]
             refine ⟨?_, ?_⟩ <;> simp [alpha_inverse_codata2022] <;> norm_num⟩

theorem mutation_w15_band_width_decomposition_and_pull_skew_matches_derived :
    (∀ lo hi v σ : ℚ,
      mutation_w12_band_lower_margin lo v σ + mutation_w12_band_upper_margin hi v σ =
        (hi - lo) - 2 * σ) ∧
    (∀ a b σ : ℚ,
      mutation_w4_sigma_offset a b σ + mutation_w4_sigma_offset b a σ = 0) ∧
    ((3 : ℚ) < mutation_w12_band_lower_margin 88 z_boson_mass.value z_boson_mass.uncertainty ∧
     (2 / 1000 : ℚ) <
       mutation_w12_band_lower_margin (115 / 1000) alpha_s_mz.value alpha_s_mz.uncertainty) ∧
    z_boson_mass.consistentWith (Set.Icc 88 95) ∧
    alpha_s_mz.consistentWith (Set.Icc (115 / 1000) (121 / 1000)) := by
  refine ⟨fun lo hi v σ => by
            unfold mutation_w12_band_lower_margin mutation_w12_band_upper_margin; ring,
          fun a b σ => by unfold mutation_w4_sigma_offset; ring,
          ⟨by unfold mutation_w12_band_lower_margin z_boson_mass; norm_num,
           by unfold mutation_w12_band_lower_margin alpha_s_mz; norm_num⟩,
          z_boson_mass_consistent,
          alpha_s_tighter_band_repair_certificate.1⟩

theorem mutation_w15_relative_uncertainty_and_additive_pull_matches_derived :
    (∀ v1 v2 v3 σ : ℚ,
      mutation_w4_sigma_offset v3 v2 σ + mutation_w4_sigma_offset v2 v1 σ =
        mutation_w4_sigma_offset v3 v1 σ) ∧
    (∀ c m v σ : ℚ, c ≠ 0 → σ ≠ 0 →
      mutation_w4_sigma_offset (c * m) (c * v) (c * σ) = mutation_w4_sigma_offset m v σ) ∧
    (alpha_inverse_codata2022.uncertainty / alpha_inverse_codata2022.value <
       z_boson_mass.uncertainty / z_boson_mass.value ∧
     z_boson_mass.uncertainty / z_boson_mass.value <
       alpha_s_mz.uncertainty / alpha_s_mz.value) ∧
    proton_mass_mev.consistentWith (Set.Icc 900 980) ∧
    electron_mass_mev.consistentWith (Set.Icc (1 / 10) 1) ∧
    alpha_inverse_codata2022.consistentWith (Set.Icc ((13703 : ℝ) / 100) (13704 / 100)) := by
  refine ⟨fun v1 v2 v3 σ => by unfold mutation_w4_sigma_offset; ring,
          fun c m v σ hc hσ => by unfold mutation_w4_sigma_offset; field_simp [hc, hσ],
          ⟨by norm_num [alpha_inverse_codata2022, z_boson_mass],
           by norm_num [z_boson_mass, alpha_s_mz]⟩,
          proton_mass_consistent,
          electron_mass_consistent,
          by rw [Measurement.consistentWith_Icc_iff]
             refine ⟨?_, ?_⟩ <;> simp [alpha_inverse_codata2022] <;> norm_num⟩

theorem mutation_s998_margin_difference_symmetry_and_canonical_z_alpha_s_slacks_matches_derived :
    (∀ lo hi v σ : ℚ,
      mutation_w12_band_upper_margin hi v σ - mutation_w12_band_lower_margin lo v σ =
        (lo + hi) - 2 * v) ∧
    (∀ lo hi σ : ℚ,
      mutation_w12_band_upper_margin hi ((lo + hi) / 2) σ =
        mutation_w12_band_lower_margin lo ((lo + hi) / 2) σ) ∧
    mutation_w12_band_lower_margin 88 z_boson_mass.value z_boson_mass.uncertainty = 1593 / 500 ∧
    mutation_w12_band_upper_margin 95 z_boson_mass.value z_boson_mass.uncertainty = 381 / 100 ∧
    mutation_w12_band_lower_margin (115 / 1000) alpha_s_mz.value alpha_s_mz.uncertainty = 21 / 10000 ∧
    mutation_w12_band_upper_margin (121 / 1000) alpha_s_mz.value alpha_s_mz.uncertainty = 21 / 10000 ∧
    z_boson_mass.consistentWith (Set.Icc 88 95) ∧
    alpha_s_mz.consistentWith (Set.Icc (115 / 1000) (121 / 1000)) := by
  refine ⟨fun lo hi v σ => by unfold mutation_w12_band_upper_margin mutation_w12_band_lower_margin; ring,
          fun lo hi σ => by unfold mutation_w12_band_upper_margin mutation_w12_band_lower_margin; ring,
          by unfold mutation_w12_band_lower_margin; norm_num [z_boson_mass],
          by unfold mutation_w12_band_upper_margin; norm_num [z_boson_mass],
          by unfold mutation_w12_band_lower_margin; norm_num [alpha_s_mz],
          by unfold mutation_w12_band_upper_margin; norm_num [alpha_s_mz],
          z_boson_mass_consistent,
          alpha_s_tighter_band_repair_certificate.1⟩

theorem mutation_s998_pull_midpoint_interpolation_and_baryon_lepton_margins_matches_derived :
    (∀ m1 m2 v σ : ℚ,
      mutation_w4_sigma_offset ((m1 + m2) / 2) v σ =
        (mutation_w4_sigma_offset m1 v σ + mutation_w4_sigma_offset m2 v σ) / 2) ∧
    (∀ v k σ : ℚ, σ ≠ 0 →
      mutation_w4_sigma_offset (v + k * σ) v σ = k ∧
      mutation_w4_sigma_offset (v - k * σ) v σ = -k) ∧
    mutation_w12_band_lower_margin 900 proton_mass_mev.value proton_mass_mev.uncertainty +
      mutation_w12_band_upper_margin 980 proton_mass_mev.value proton_mass_mev.uncertainty =
      80 - 2 * proton_mass_mev.uncertainty ∧
    mutation_w12_band_lower_margin (1 / 10) electron_mass_mev.value electron_mass_mev.uncertainty +
      mutation_w12_band_upper_margin 1 electron_mass_mev.value electron_mass_mev.uncertainty =
      9 / 10 - 2 * electron_mass_mev.uncertainty ∧
    proton_mass_mev.consistentWith (Set.Icc 900 980) ∧
    electron_mass_mev.consistentWith (Set.Icc (1 / 10) 1) ∧
    alpha_inverse_codata2022.consistentWith (Set.Icc ((13703 : ℝ) / 100) (13704 / 100)) := by
  refine ⟨fun m1 m2 v σ => by unfold mutation_w4_sigma_offset; ring,
          ?_,
          by unfold mutation_w12_band_lower_margin mutation_w12_band_upper_margin; ring,
          by unfold mutation_w12_band_lower_margin mutation_w12_band_upper_margin; ring,
          proton_mass_consistent,
          electron_mass_consistent,
          by rw [Measurement.consistentWith_Icc_iff]
             refine ⟨?_, ?_⟩ <;> simp [alpha_inverse_codata2022] <;> norm_num⟩
  intro v k σ hσ
  constructor
  · unfold mutation_w4_sigma_offset
    field_simp [hσ]
    ring
  · unfold mutation_w4_sigma_offset
    field_simp [hσ]
    ring

theorem mutation_s1002_pull_weighted_convex_combination_and_z_alpha_s_margin_ratios_matches_derived :
    (∀ t m1 m2 v σ : ℚ,
      mutation_w4_sigma_offset (t * m1 + (1 - t) * m2) v σ =
        t * mutation_w4_sigma_offset m1 v σ + (1 - t) * mutation_w4_sigma_offset m2 v σ) ∧
    (∀ lo hi v σ δ : ℚ,
      mutation_w12_band_lower_margin (lo - δ) v σ =
        mutation_w12_band_lower_margin lo v σ + δ ∧
      mutation_w12_band_upper_margin (hi + δ) v σ =
        mutation_w12_band_upper_margin hi v σ + δ) ∧
    mutation_w12_band_upper_margin 95 z_boson_mass.value z_boson_mass.uncertainty /
      mutation_w12_band_lower_margin 88 z_boson_mass.value z_boson_mass.uncertainty = 635 / 531 ∧
    mutation_w12_band_upper_margin (121 / 1000) alpha_s_mz.value alpha_s_mz.uncertainty /
      mutation_w12_band_lower_margin (115 / 1000) alpha_s_mz.value alpha_s_mz.uncertainty = 1 ∧
    z_boson_mass.consistentWith (Set.Icc 88 95) ∧
    alpha_s_mz.consistentWith (Set.Icc (115 / 1000) (121 / 1000)) := by
  refine ⟨fun t m1 m2 v σ => by unfold mutation_w4_sigma_offset; ring,
          fun lo hi v σ δ => ⟨by unfold mutation_w12_band_lower_margin; ring,
                             by unfold mutation_w12_band_upper_margin; ring⟩,
          by unfold mutation_w12_band_upper_margin mutation_w12_band_lower_margin; norm_num [z_boson_mass],
          by unfold mutation_w12_band_upper_margin mutation_w12_band_lower_margin; norm_num [alpha_s_mz],
          z_boson_mass_consistent,
          alpha_s_tighter_band_repair_certificate.1⟩

theorem mutation_s1002_uncertainty_rescaling_law_and_codata_alpha_inv_margins_matches_derived :
    (∀ c m v σ : ℚ, c ≠ 0 →
      mutation_w4_sigma_offset m v (c * σ) = c⁻¹ * mutation_w4_sigma_offset m v σ) ∧
    (∀ lo hi v σ₁ σ₂ : ℚ,
      (mutation_w12_band_lower_margin lo v σ₁ + mutation_w12_band_upper_margin hi v σ₁) -
        (mutation_w12_band_lower_margin lo v σ₂ + mutation_w12_band_upper_margin hi v σ₂) =
        2 * (σ₂ - σ₁)) ∧
    mutation_w12_band_lower_margin (13703 / 100) alpha_inverse_codata2022.value
        alpha_inverse_codata2022.uncertainty +
      mutation_w12_band_upper_margin (13704 / 100) alpha_inverse_codata2022.value
        alpha_inverse_codata2022.uncertainty =
      1 / 100 - 2 * alpha_inverse_codata2022.uncertainty ∧
    proton_mass_mev.consistentWith (Set.Icc 900 980) ∧
    electron_mass_mev.consistentWith (Set.Icc (1 / 10) 1) ∧
    alpha_inverse_codata2022.consistentWith (Set.Icc ((13703 : ℝ) / 100) (13704 / 100)) := by
  refine ⟨?_,
          fun lo hi v σ₁ σ₂ => by unfold mutation_w12_band_lower_margin mutation_w12_band_upper_margin; ring,
          by unfold mutation_w12_band_lower_margin mutation_w12_band_upper_margin; ring,
          proton_mass_consistent,
          electron_mass_consistent,
          by rw [Measurement.consistentWith_Icc_iff]
             refine ⟨?_, ?_⟩ <;> simp [alpha_inverse_codata2022] <;> norm_num⟩
  intro c m v σ _
  unfold mutation_w4_sigma_offset
  ring

theorem mutation_s1006_pull_difference_cancellation_and_proton_electron_margin_sums_matches_derived :
    (∀ m₁ m₂ v σ : ℚ,
      mutation_w4_sigma_offset m₁ v σ - mutation_w4_sigma_offset m₂ v σ = (m₁ - m₂) / σ) ∧
    (∀ lo hi v σ : ℚ,
      (mutation_w12_band_lower_margin lo v σ + mutation_w12_band_upper_margin hi v σ) / 2 =
        (hi - lo) / 2 - σ) ∧
    mutation_w12_band_lower_margin 900 proton_mass_mev.value proton_mass_mev.uncertainty +
      mutation_w12_band_upper_margin 980 proton_mass_mev.value proton_mass_mev.uncertainty =
      80 - 2 * proton_mass_mev.uncertainty ∧
    mutation_w12_band_lower_margin (1 / 10) electron_mass_mev.value electron_mass_mev.uncertainty +
      mutation_w12_band_upper_margin 1 electron_mass_mev.value electron_mass_mev.uncertainty =
      9 / 10 - 2 * electron_mass_mev.uncertainty ∧
    proton_mass_mev.consistentWith (Set.Icc 900 980) ∧
    electron_mass_mev.consistentWith (Set.Icc (1 / 10) 1) := by
  refine ⟨fun m₁ m₂ v σ => by unfold mutation_w4_sigma_offset; ring,
          fun lo hi v σ => by unfold mutation_w12_band_lower_margin mutation_w12_band_upper_margin; ring,
          by unfold mutation_w12_band_lower_margin mutation_w12_band_upper_margin; ring,
          by unfold mutation_w12_band_lower_margin mutation_w12_band_upper_margin; ring,
          proton_mass_consistent,
          electron_mass_consistent⟩

theorem mutation_s1006_asymmetric_band_shift_and_z_alpha_s_margin_products_matches_derived :
    (∀ lo hi v σ δ₁ δ₂ : ℚ,
      (mutation_w12_band_upper_margin (hi + δ₂) v σ -
        mutation_w12_band_lower_margin (lo + δ₁) v σ) -
      (mutation_w12_band_upper_margin hi v σ -
        mutation_w12_band_lower_margin lo v σ) = δ₁ + δ₂) ∧
    mutation_w12_band_lower_margin 88 z_boson_mass.value z_boson_mass.uncertainty *
      mutation_w12_band_upper_margin 95 z_boson_mass.value z_boson_mass.uncertainty =
      606933 / 50000 ∧
    mutation_w12_band_lower_margin (115 / 1000) alpha_s_mz.value alpha_s_mz.uncertainty *
      mutation_w12_band_upper_margin (121 / 1000) alpha_s_mz.value alpha_s_mz.uncertainty =
      441 / 10 ^ 8 ∧
    z_boson_mass.consistentWith (Set.Icc 88 95) ∧
    alpha_s_mz.consistentWith (Set.Icc (115 / 1000) (121 / 1000)) := by
  refine ⟨fun lo hi v σ δ₁ δ₂ => by unfold mutation_w12_band_upper_margin mutation_w12_band_lower_margin; ring,
          by unfold mutation_w12_band_lower_margin mutation_w12_band_upper_margin; norm_num [z_boson_mass],
          by unfold mutation_w12_band_lower_margin mutation_w12_band_upper_margin; norm_num [alpha_s_mz],
          z_boson_mass_consistent,
          alpha_s_tighter_band_repair_certificate.1⟩

theorem mut_s1010_pull_shift_law_matches_derived :
    (∀ m v δ σ : ℚ,
      mutation_w4_sigma_offset (m + δ) (v + δ) σ = mutation_w4_sigma_offset m v σ) ∧
    (∀ lo hi v δ σ : ℚ,
      mutation_w12_band_lower_margin (lo + δ) (v + δ) σ =
        mutation_w12_band_lower_margin lo v σ ∧
      mutation_w12_band_upper_margin (hi + δ) (v + δ) σ =
        mutation_w12_band_upper_margin hi v σ) ∧
    mutation_w12_band_upper_margin 95 z_boson_mass.value z_boson_mass.uncertainty -
      mutation_w12_band_lower_margin 88 z_boson_mass.value z_boson_mass.uncertainty =
      78 / 125 ∧
    mutation_w12_band_upper_margin (121 / 1000) alpha_s_mz.value alpha_s_mz.uncertainty -
      mutation_w12_band_lower_margin (115 / 1000) alpha_s_mz.value alpha_s_mz.uncertainty = 0 ∧
    z_boson_mass.consistentWith (Set.Icc 88 95) ∧
    alpha_s_mz.consistentWith (Set.Icc (115 / 1000) (121 / 1000)) := by
  refine ⟨fun m v δ σ => by unfold mutation_w4_sigma_offset; ring,
          fun lo hi v δ σ => ⟨by unfold mutation_w12_band_lower_margin; ring,
                              by unfold mutation_w12_band_upper_margin; ring⟩,
          by unfold mutation_w12_band_upper_margin mutation_w12_band_lower_margin;
             norm_num [z_boson_mass],
          by unfold mutation_w12_band_upper_margin mutation_w12_band_lower_margin;
             norm_num [alpha_s_mz],
          z_boson_mass_consistent,
          alpha_s_tighter_band_repair_certificate.1⟩

theorem mut_s1010_margin_scaling_matches_derived :
    (∀ c lo v σ : ℚ,
      mutation_w12_band_lower_margin (c * lo) (c * v) (c * σ) =
        c * mutation_w12_band_lower_margin lo v σ) ∧
    (∀ c hi v σ : ℚ,
      mutation_w12_band_upper_margin (c * hi) (c * v) (c * σ) =
        c * mutation_w12_band_upper_margin hi v σ) ∧
    mutation_w12_band_upper_margin 980 proton_mass_mev.value proton_mass_mev.uncertainty -
      mutation_w12_band_lower_margin 900 proton_mass_mev.value proton_mass_mev.uncertainty =
      1880 - 2 * proton_mass_mev.value ∧
    mutation_w12_band_upper_margin (13704 / 100) alpha_inverse_codata2022.value
        alpha_inverse_codata2022.uncertainty -
      mutation_w12_band_lower_margin (13703 / 100) alpha_inverse_codata2022.value
        alpha_inverse_codata2022.uncertainty =
      27407 / 100 - 2 * alpha_inverse_codata2022.value ∧
    proton_mass_mev.consistentWith (Set.Icc 900 980) ∧
    electron_mass_mev.consistentWith (Set.Icc (1 / 10) 1) ∧
    alpha_inverse_codata2022.consistentWith (Set.Icc ((13703 : ℝ) / 100) (13704 / 100)) := by
  refine ⟨fun c lo v σ => by unfold mutation_w12_band_lower_margin; ring,
          fun c hi v σ => by unfold mutation_w12_band_upper_margin; ring,
          by unfold mutation_w12_band_upper_margin mutation_w12_band_lower_margin; ring,
          by unfold mutation_w12_band_upper_margin mutation_w12_band_lower_margin; ring,
          proton_mass_consistent,
          electron_mass_consistent,
          by rw [Measurement.consistentWith_Icc_iff]
             refine ⟨?_, ?_⟩ <;> simp [alpha_inverse_codata2022] <;> norm_num⟩

def alphaInversePointPred : PointPrediction where
  measurement := alpha_inverse_codata2022
  predictedValue := 137035999177 / 1000000000
  predictedUncertainty := 0
  predictedUncertainty_nonneg := le_refl 0
  predictedDimension := Dimension.dimensionless
  dimMatch := rfl
  combinedVarPos := by simp [alpha_inverse_codata2022]

def alphaInverseMutantPointPred : PointPrediction where
  measurement := alpha_inverse_mutant
  predictedValue := 137035999177 / 1000000000
  predictedUncertainty := 0
  predictedUncertainty_nonneg := le_refl 0
  predictedDimension := Dimension.dimensionless
  dimMatch := rfl
  combinedVarPos := by simp [alpha_inverse_mutant]

def alphaSPointPred : PointPrediction where
  measurement := alpha_s_mz
  predictedValue := 1180 / 10000
  predictedUncertainty := 0
  predictedUncertainty_nonneg := le_refl 0
  predictedDimension := Dimension.dimensionless
  dimMatch := rfl
  combinedVarPos := by simp [alpha_s_mz]

def alphaS5SigmaMutantPointPred : PointPrediction where
  measurement := alpha_s_5sigma_high
  predictedValue := 1180 / 10000
  predictedUncertainty := 0
  predictedUncertainty_nonneg := le_refl 0
  predictedDimension := Dimension.dimensionless
  dimMatch := rfl
  combinedVarPos := by simp [alpha_s_5sigma_high]

theorem alpha_mutant_killed_by_point_prediction :
    alphaInversePointPred.pullSq = 0 ∧
    alphaInversePointPred.consistentWithinSigma 1 ∧
    alphaInverseMutantPointPred.pullSq = 32400 / 49 ∧
    ¬ alphaInverseMutantPointPred.consistentWithinSigma 5 ∧
    ¬ alphaInverseMutantPointPred.consistentWithinSigma 25 ∧
    alphaSPointPred.consistentWithinSigma 1 ∧
    alphaS5SigmaMutantPointPred.pullSq = 25 ∧
    ¬ alphaS5SigmaMutantPointPred.consistentWithinSigma 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold PointPrediction.pullSq alphaInversePointPred alpha_inverse_codata2022; norm_num
  · unfold PointPrediction.consistentWithinSigma PointPrediction.pullSq alphaInversePointPred alpha_inverse_codata2022
    constructor <;> norm_num
  · unfold PointPrediction.pullSq alphaInverseMutantPointPred alpha_inverse_mutant; norm_num
  · apply PointPrediction.rejected_of_gt_sigma
    unfold PointPrediction.pullSq alphaInverseMutantPointPred alpha_inverse_mutant; norm_num
  · apply PointPrediction.rejected_of_gt_sigma
    unfold PointPrediction.pullSq alphaInverseMutantPointPred alpha_inverse_mutant; norm_num
  · unfold PointPrediction.consistentWithinSigma PointPrediction.pullSq alphaSPointPred alpha_s_mz
    constructor <;> norm_num
  · unfold PointPrediction.pullSq alphaS5SigmaMutantPointPred alpha_s_5sigma_high; norm_num
  · apply PointPrediction.rejected_of_gt_sigma
    unfold PointPrediction.pullSq alphaS5SigmaMutantPointPred alpha_s_5sigma_high; norm_num

assert_pure_kernel mutation_z_and_alpha_rejection_matches_derived
assert_pure_kernel mutation_unit_and_sign_rejection_matches_derived
assert_pure_kernel mutation_alpha_s_5sigma_shift_matches_derived
assert_pure_kernel mutation_w4_z_and_alpha_sigma_perturbation_matches_derived
assert_pure_kernel mutation_w4_unit_and_sign_control_contrast_matches_derived
assert_pure_kernel mutation_w12_pull_hierarchy_and_band_margin_reversal_matches_derived
assert_pure_kernel mutation_w12_unit_scale_and_sign_reflection_invariants_matches_derived
assert_pure_kernel mutation_w15_band_width_decomposition_and_pull_skew_matches_derived
assert_pure_kernel mutation_w15_relative_uncertainty_and_additive_pull_matches_derived
assert_pure_kernel mutation_s998_margin_difference_symmetry_and_canonical_z_alpha_s_slacks_matches_derived
assert_pure_kernel mutation_s998_pull_midpoint_interpolation_and_baryon_lepton_margins_matches_derived
assert_pure_kernel mutation_s1002_pull_weighted_convex_combination_and_z_alpha_s_margin_ratios_matches_derived
assert_pure_kernel mutation_s1002_uncertainty_rescaling_law_and_codata_alpha_inv_margins_matches_derived
assert_pure_kernel mutation_s1006_pull_difference_cancellation_and_proton_electron_margin_sums_matches_derived
assert_pure_kernel mutation_s1006_asymmetric_band_shift_and_z_alpha_s_margin_products_matches_derived
assert_pure_kernel mut_s1010_pull_shift_law_matches_derived
assert_pure_kernel mut_s1010_margin_scaling_matches_derived
assert_pure_kernel alpha_mutant_killed_by_point_prediction

end PhysProof
