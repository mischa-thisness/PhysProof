import PhysProof.Foundations.Holography.AreaTheorem
import PhysProof.Util.AssertPureKernel

/-! Hawking radiated-energy bound, with a GW150914 witness — In mass-equivalent units, the nonspinning mass–area premise `m₁² + m₂² ≤ mf²` and energy conservation imply. -/

noncomputable section
namespace PhysProof.Holography

def radiatedEnergyBound (m₁ m₂ : ℝ) : ℝ :=
  m₁ + m₂ - Real.sqrt (m₁ ^ 2 + m₂ ^ 2)

theorem radiatedEnergy_le_of_mass_area {m₁ m₂ mf E : ℝ}
    (hf : 0 ≤ mf) (harea : m₁ ^ 2 + m₂ ^ 2 ≤ mf ^ 2)
    (henergy : E = m₁ + m₂ - mf) : E ≤ radiatedEnergyBound m₁ m₂ := by
  have hs : Real.sqrt (m₁ ^ 2 + m₂ ^ 2) ≤ mf :=
    (Real.sqrt_le_iff).2 ⟨hf, harea⟩
  unfold radiatedEnergyBound
  linarith

theorem gw150914_energy_endpoint_le_bound {m₁ m₂ : ℝ}
    (h₁ : 31 ≤ m₁) (h₂ : 25 ≤ m₂) :
    (7 / 2 : ℝ) ≤ radiatedEnergyBound m₁ m₂ := by
  have hp := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)
  have hs : Real.sqrt (m₁ ^ 2 + m₂ ^ 2) ≤ m₁ + m₂ - 7 / 2 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · linarith
    · nlinarith
  unfold radiatedEnergyBound
  linarith

inductive HawkingRadiatedEnergyTest : Type

noncomputable instance : TestablePrediction HawkingRadiatedEnergyTest where
  theoreticalBound := Set.Icc 0 (radiatedEnergyBound
    (gw150914_primary_initial_mass.value : ℝ)
    (gw150914_secondary_initial_mass.value : ℝ))
  measurement := gw150914_energy_radiated

theorem hawkingRadiatedEnergyTest_consistent :
    TestablePrediction.isConsistent (alpha := HawkingRadiatedEnergyTest) := by
  change gw150914_energy_radiated.consistentWith (Set.Icc 0 _)
  rw [Measurement.consistentWith_Icc_iff]
  constructor
  · norm_num [gw150914_energy_radiated]
  · have h := gw150914_energy_endpoint_le_bound
      (m₁ := 36) (m₂ := 29) (by norm_num) (by norm_num)
    norm_num [gw150914_energy_radiated, gw150914_primary_initial_mass,
      gw150914_secondary_initial_mass] at *
    exact h

theorem radiatedEnergy_falsifier {m₁ m₂ E : ℝ}
    (h : radiatedEnergyBound m₁ m₂ < E) : ¬ E ≤ radiatedEnergyBound m₁ m₂ :=
  not_le_of_gt h

theorem radiatedEnergyBound_equal_mass (m : ℝ) (hm : 0 ≤ m) :
    radiatedEnergyBound m m = (2 - Real.sqrt 2) * m := by
  unfold radiatedEnergyBound
  have hsq : m ^ 2 + m ^ 2 = 2 * m ^ 2 := by ring
  rw [hsq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hm]
  ring

theorem hawking_equal_mass_efficiency_matches_derived (m : ℝ) (hm : 0 < m) :
    radiatedEnergyBound m m / (m + m) = 1 - Real.sqrt 2 / 2 ∧
    (1 - Real.sqrt 2 / 2 ∈ Set.Icc (29 / 100 : ℝ) (30 / 100)) := by
  have hm0 : m ≠ 0 := ne_of_gt hm
  have heq : radiatedEnergyBound m m / (m + m) = 1 - Real.sqrt 2 / 2 := by
    rw [radiatedEnergyBound_equal_mass m (le_of_lt hm)]
    field_simp
    ring
  have hlo : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hhi : Real.sqrt 2 ≤ (71 / 50 : ℝ) := by
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num
  refine ⟨heq, ?_⟩
  rw [Set.mem_Icc]
  constructor <;> linarith

theorem hawking_gw150914_energy_bound_matches_derived :
    0 < radiatedEnergyBound 36 29 ∧ (3 : ℝ) ≤ radiatedEnergyBound 36 29 := by
  have h := gw150914_energy_endpoint_le_bound (m₁ := 36) (m₂ := 29)
    (by norm_num) (by norm_num)
  constructor <;> linarith

theorem hawk_rad_w6_gw150914_interval_robustness_matches_derived :
    (∀ m₁ ∈ gw150914_primary_initial_mass.interval,
      ∀ m₂ ∈ gw150914_secondary_initial_mass.interval,
        ∀ E ∈ gw150914_energy_radiated.interval,
          E ∈ Set.Icc (0 : ℝ) (radiatedEnergyBound m₁ m₂)) ∧
    TestablePrediction.isConsistent (alpha := HawkingRadiatedEnergyTest) := by
  refine ⟨?_, hawkingRadiatedEnergyTest_consistent⟩
  intro m₁ hm₁ m₂ hm₂ E hE
  rw [Measurement.interval, Set.mem_Icc] at hm₁ hm₂ hE
  norm_num [gw150914_primary_initial_mass] at hm₁
  norm_num [gw150914_secondary_initial_mass] at hm₂
  norm_num [gw150914_energy_radiated] at hE
  have hbound := gw150914_energy_endpoint_le_bound (m₁ := m₁) (m₂ := m₂)
    hm₁.1 hm₂.1
  rw [Set.mem_Icc]
  exact ⟨by linarith [hE.1], by linarith [hE.2, hbound]⟩

theorem hawk_rad_w6_gw150914_central_bracket_matches_derived :
    radiatedEnergyBound (gw150914_primary_initial_mass.value : ℝ)
      (gw150914_secondary_initial_mass.value : ℝ) ∈ Set.Icc (93 / 5 : ℝ) (94 / 5) ∧
    ((gw150914_primary_initial_mass.value : ℝ) +
      (gw150914_secondary_initial_mass.value : ℝ) -
      (gw150914_final_mass.value : ℝ)) ∈ gw150914_energy_radiated.interval ∧
    ((gw150914_primary_initial_mass.value : ℝ) +
      (gw150914_secondary_initial_mass.value : ℝ) -
      (gw150914_final_mass.value : ℝ)) <
      radiatedEnergyBound (gw150914_primary_initial_mass.value : ℝ)
        (gw150914_secondary_initial_mass.value : ℝ) := by
  simp only [gw150914_primary_initial_mass, gw150914_secondary_initial_mass,
    gw150914_final_mass]
  push_cast
  have hsq_sum : (36 : ℝ) ^ 2 + 29 ^ 2 = 2137 := by norm_num
  have hlo_sqrt : (231 / 5 : ℝ) ≤ Real.sqrt ((36 : ℝ) ^ 2 + 29 ^ 2) := by
    rw [hsq_sum, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 231 / 5)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hhi_sqrt : Real.sqrt ((36 : ℝ) ^ 2 + 29 ^ 2) ≤ (232 / 5 : ℝ) := by
    rw [hsq_sum, Real.sqrt_le_iff]
    constructor <;> norm_num
  have hrad_lo : (93 / 5 : ℝ) ≤ radiatedEnergyBound 36 29 := by
    unfold radiatedEnergyBound; linarith
  have hrad_hi : radiatedEnergyBound 36 29 ≤ (94 / 5 : ℝ) := by
    unfold radiatedEnergyBound; linarith
  refine ⟨⟨hrad_lo, hrad_hi⟩, ?_, by linarith⟩
  rw [Measurement.interval, Set.mem_Icc]
  simp only [gw150914_energy_radiated]
  constructor <;> norm_num

def hawk_rad_s987_minRemnantMass (m₁ m₂ : ℝ) : ℝ :=
  Real.sqrt (m₁ ^ 2 + m₂ ^ 2)

theorem hawk_rad_s987_conjugate_identity_and_efficiency_matches_derived :
    (∀ m₁ m₂ : ℝ,
      radiatedEnergyBound m₁ m₂ * (m₁ + m₂ + Real.sqrt (m₁ ^ 2 + m₂ ^ 2)) =
        2 * m₁ * m₂) ∧
    radiatedEnergyBound 36 29 * (36 + 29 + Real.sqrt ((36 : ℝ) ^ 2 + 29 ^ 2)) = 2088 ∧
    radiatedEnergyBound 36 29 / (36 + 29) ∈ Set.Icc (93 / 325 : ℝ) (94 / 325) ∧
    (∀ E ∈ gw150914_energy_radiated.interval,
      E / (36 + 29) ∈ Set.Icc (1 / 26 : ℝ) (7 / 130) ∧
      E / (36 + 29) < radiatedEnergyBound 36 29 / (36 + 29)) := by
  have hconj : ∀ m₁ m₂ : ℝ,
      radiatedEnergyBound m₁ m₂ * (m₁ + m₂ + Real.sqrt (m₁ ^ 2 + m₂ ^ 2)) =
        2 * m₁ * m₂ := by
    intro m₁ m₂
    calc radiatedEnergyBound m₁ m₂ * (m₁ + m₂ + Real.sqrt (m₁ ^ 2 + m₂ ^ 2))
        = (m₁ + m₂) ^ 2 - Real.sqrt (m₁ ^ 2 + m₂ ^ 2) ^ 2 := by
          unfold radiatedEnergyBound; ring
      _ = (m₁ + m₂) ^ 2 - (m₁ ^ 2 + m₂ ^ 2) := by
          rw [Real.sq_sqrt (by positivity)]
      _ = 2 * m₁ * m₂ := by ring
  have hbr := hawk_rad_w6_gw150914_central_bracket_matches_derived.1
  simp only [gw150914_primary_initial_mass, gw150914_secondary_initial_mass] at hbr
  push_cast at hbr
  rw [Set.mem_Icc] at hbr
  refine ⟨hconj, by linear_combination hconj 36 29, ?_, ?_⟩
  · rw [Set.mem_Icc]
    constructor <;> linarith [hbr.1, hbr.2]
  · intro E hE
    rw [Measurement.interval, Set.mem_Icc] at hE
    simp only [gw150914_energy_radiated] at hE
    refine ⟨?_, by linarith [hE.2, hbr.1]⟩
    rw [Set.mem_Icc]
    constructor <;> linarith [hE.1, hE.2]

theorem hawk_rad_s987_min_remnant_mass_and_horizon_area_matches_derived :
    (∀ m₁ m₂ : ℝ,
      hawk_rad_s987_minRemnantMass m₁ m₂ + radiatedEnergyBound m₁ m₂ = m₁ + m₂ ∧
      schwarzschildHorizonArea (hawk_rad_s987_minRemnantMass m₁ m₂) =
        schwarzschildHorizonArea m₁ + schwarzschildHorizonArea m₂) ∧
    hawk_rad_s987_minRemnantMass
      (gw150914_primary_initial_mass.value : ℝ)
      (gw150914_secondary_initial_mass.value : ℝ) ∈ Set.Icc (231 / 5 : ℝ) (232 / 5) ∧
    (∀ mf ∈ gw150914_final_mass.interval,
      121 / 10 ≤ mf - hawk_rad_s987_minRemnantMass
        (gw150914_primary_initial_mass.value : ℝ)
        (gw150914_secondary_initial_mass.value : ℝ)) := by
  have hbr := hawk_rad_w6_gw150914_central_bracket_matches_derived.1
  simp only [gw150914_primary_initial_mass, gw150914_secondary_initial_mass] at hbr ⊢
  push_cast at hbr ⊢
  rw [Set.mem_Icc] at hbr
  have hsum_id : hawk_rad_s987_minRemnantMass 36 29 = 65 - radiatedEnergyBound 36 29 := by
    unfold hawk_rad_s987_minRemnantMass radiatedEnergyBound
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro m₁ m₂
    refine ⟨by unfold hawk_rad_s987_minRemnantMass radiatedEnergyBound; ring, ?_⟩
    unfold hawk_rad_s987_minRemnantMass schwarzschildHorizonArea schwarzschildRadius
    calc 4 * Real.pi * (2 * Real.sqrt (m₁ ^ 2 + m₂ ^ 2)) ^ 2
        = 16 * Real.pi * Real.sqrt (m₁ ^ 2 + m₂ ^ 2) ^ 2 := by ring
      _ = 16 * Real.pi * (m₁ ^ 2 + m₂ ^ 2) := by rw [Real.sq_sqrt (by positivity)]
      _ = 4 * Real.pi * (2 * m₁) ^ 2 + 4 * Real.pi * (2 * m₂) ^ 2 := by ring
  · rw [hsum_id, Set.mem_Icc]
    constructor <;> linarith [hbr.1, hbr.2]
  · intro mf hmf
    rw [Measurement.interval, Set.mem_Icc] at hmf
    simp only [gw150914_final_mass] at hmf
    rw [hsum_id]
    linarith [hmf.1, hbr.1]

theorem hawk_rad_s991_symmetry_and_chirp_product_matches_derived :
    (∀ m₁ m₂ : ℝ, radiatedEnergyBound m₁ m₂ = radiatedEnergyBound m₂ m₁) ∧
    (∀ m₁ m₂ : ℝ, hawk_rad_s987_minRemnantMass m₁ m₂ = hawk_rad_s987_minRemnantMass m₂ m₁) ∧
    (∀ c m₁ m₂ : ℝ, 0 ≤ c →
      radiatedEnergyBound (c * m₁) (c * m₂) = c * radiatedEnergyBound m₁ m₂) ∧
    ((gw150914_primary_initial_mass.value : ℝ) * gw150914_secondary_initial_mass.value) /
      ((gw150914_primary_initial_mass.value : ℝ) + gw150914_secondary_initial_mass.value) ^ 2 =
      1044 / 4225 ∧
    (1044 / 4225 : ℝ) ∈ Set.Icc (24 / 100 : ℝ) (25 / 100) ∧
    TestablePrediction.isConsistent (alpha := HawkingRadiatedEnergyTest) := by
  refine ⟨?_, ?_, ?_,
          by norm_num [gw150914_primary_initial_mass, gw150914_secondary_initial_mass],
          by rw [Set.mem_Icc]; norm_num,
          hawkingRadiatedEnergyTest_consistent⟩
  · intro m₁ m₂
    unfold radiatedEnergyBound
    rw [add_comm (m₁ ^ 2) (m₂ ^ 2)]
    ring
  · intro m₁ m₂
    unfold hawk_rad_s987_minRemnantMass
    rw [add_comm (m₁ ^ 2) (m₂ ^ 2)]
  · intro c m₁ m₂ hc
    unfold radiatedEnergyBound
    have hsq : (c * m₁) ^ 2 + (c * m₂) ^ 2 = c ^ 2 * (m₁ ^ 2 + m₂ ^ 2) := by ring
    rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
    ring

theorem hawk_rad_s991_area_surplus_and_slack_margin_matches_derived :
    (∀ m₁ m₂ mf : ℝ,
      schwarzschildHorizonArea mf -
        (schwarzschildHorizonArea m₁ + schwarzschildHorizonArea m₂) =
      16 * Real.pi * (mf ^ 2 - (m₁ ^ 2 + m₂ ^ 2))) ∧
    ((gw150914_final_mass.value : ℝ) ^ 2 -
      ((gw150914_primary_initial_mass.value : ℝ) ^ 2 +
       (gw150914_secondary_initial_mass.value : ℝ) ^ 2)) = 43296 / 25 ∧
    (43296 / 25 : ℝ) ∈ Set.Icc (1731 : ℝ) 1732 ∧
    (∀ E ∈ gw150914_energy_radiated.interval,
      radiatedEnergyBound 36 29 - E ∈ Set.Icc (151 / 10 : ℝ) (163 / 10)) ∧
    TestablePrediction.isConsistent (alpha := HawkingRadiatedEnergyTest) := by
  have hbr := hawk_rad_w6_gw150914_central_bracket_matches_derived.1
  rw [Set.mem_Icc] at hbr
  simp only [gw150914_primary_initial_mass, gw150914_secondary_initial_mass] at hbr
  norm_num at hbr
  refine ⟨?_,
          by norm_num [gw150914_final_mass, gw150914_primary_initial_mass,
                       gw150914_secondary_initial_mass],
          by rw [Set.mem_Icc]; norm_num,
          ?_,
          hawkingRadiatedEnergyTest_consistent⟩
  · intro m₁ m₂ mf
    unfold schwarzschildHorizonArea schwarzschildRadius
    ring
  · intro E hE
    rw [Measurement.interval, Set.mem_Icc] at hE
    simp only [gw150914_energy_radiated] at hE
    norm_num at hE
    rw [Set.mem_Icc]
    constructor <;> linarith [hbr.1, hbr.2, hE.1, hE.2]

theorem hawk_rad_s995_mass_conservation_and_remnant_fraction_matches_derived :
    (∀ m₁ m₂ : ℝ,
      radiatedEnergyBound m₁ m₂ + hawk_rad_s987_minRemnantMass m₁ m₂ = m₁ + m₂ ∧
      (m₁ + m₂ - radiatedEnergyBound m₁ m₂) ^ 2 = m₁ ^ 2 + m₂ ^ 2) ∧
    (gw150914_final_mass.value : ℝ) /
      ((gw150914_primary_initial_mass.value : ℝ) + gw150914_secondary_initial_mass.value) =
        311 / 325 ∧
    (311 / 325 : ℝ) ∈ Set.Icc (956 / 1000 : ℝ) (957 / 1000) ∧
    (gw150914_energy_radiated.value : ℝ) /
      ((gw150914_primary_initial_mass.value : ℝ) + gw150914_secondary_initial_mass.value) =
        3 / 65 ∧
    (3 / 65 : ℝ) ∈ Set.Icc (46 / 1000 : ℝ) (47 / 1000) ∧
    TestablePrediction.isConsistent (alpha := HawkingRadiatedEnergyTest) := by
  refine ⟨?_,
          by norm_num [gw150914_final_mass, gw150914_primary_initial_mass,
                       gw150914_secondary_initial_mass],
          by rw [Set.mem_Icc]; norm_num,
          by norm_num [gw150914_energy_radiated, gw150914_primary_initial_mass,
                       gw150914_secondary_initial_mass],
          by rw [Set.mem_Icc]; norm_num,
          hawkingRadiatedEnergyTest_consistent⟩
  intro m₁ m₂
  unfold radiatedEnergyBound hawk_rad_s987_minRemnantMass
  refine ⟨by ring, ?_⟩
  have hsub : m₁ + m₂ - (m₁ + m₂ - Real.sqrt (m₁ ^ 2 + m₂ ^ 2)) =
      Real.sqrt (m₁ ^ 2 + m₂ ^ 2) := by ring
  rw [hsub, Real.sq_sqrt (by positivity)]

theorem hawk_rad_s995_horizon_area_scaling_and_irreducible_ratio_matches_derived :
    (∀ k m : ℝ, schwarzschildHorizonArea (k * m) = k ^ 2 * schwarzschildHorizonArea m) ∧
    (∀ m₁ m₂ : ℝ,
      schwarzschildHorizonArea (hawk_rad_s987_minRemnantMass m₁ m₂) =
        schwarzschildHorizonArea m₁ + schwarzschildHorizonArea m₂) ∧
    (gw150914_final_mass.value : ℝ) ^ 2 /
      ((gw150914_primary_initial_mass.value : ℝ) ^ 2 +
       (gw150914_secondary_initial_mass.value : ℝ) ^ 2) = 96721 / 53425 ∧
    (96721 / 53425 : ℝ) ∈ Set.Icc (181 / 100 : ℝ) (182 / 100) ∧
    (∀ mf ∈ gw150914_final_mass.interval,
      mf ^ 2 ∈ Set.Icc (342225 / 100 : ℝ) (434281 / 100)) ∧
    TestablePrediction.isConsistent (alpha := HawkingRadiatedEnergyTest) := by
  refine ⟨?_, ?_,
          by norm_num [gw150914_final_mass, gw150914_primary_initial_mass,
                       gw150914_secondary_initial_mass],
          by rw [Set.mem_Icc]; norm_num,
          ?_,
          hawkingRadiatedEnergyTest_consistent⟩
  · intro k m
    unfold schwarzschildHorizonArea schwarzschildRadius
    ring
  · intro m₁ m₂
    unfold schwarzschildHorizonArea schwarzschildRadius hawk_rad_s987_minRemnantMass
    have hsq : (2 * Real.sqrt (m₁ ^ 2 + m₂ ^ 2)) ^ 2 =
        4 * (Real.sqrt (m₁ ^ 2 + m₂ ^ 2)) ^ 2 := by ring
    rw [hsq, Real.sq_sqrt (by positivity)]
    ring
  · intro mf hmf
    rw [Measurement.interval, Set.mem_Icc] at hmf
    simp only [gw150914_final_mass] at hmf
    norm_num at hmf
    rw [Set.mem_Icc]
    constructor <;> nlinarith [hmf.1, hmf.2]

noncomputable def hawk_rad_s999_efficiencyUtilization (E_rad m₁ m₂ : ℝ) : ℝ :=
  E_rad / radiatedEnergyBound m₁ m₂

theorem hawk_rad_s999_homogeneous_scaling_and_efficiency_utilization_matches_derived :
    (∀ c m₁ m₂ : ℝ, 0 ≤ c →
      hawk_rad_s987_minRemnantMass (c * m₁) (c * m₂) =
        c * hawk_rad_s987_minRemnantMass m₁ m₂ ∧
      radiatedEnergyBound (c * m₁) (c * m₂) =
        c * radiatedEnergyBound m₁ m₂) ∧
    hawk_rad_s999_efficiencyUtilization
      (gw150914_energy_radiated.value : ℝ)
      (gw150914_primary_initial_mass.value : ℝ)
      (gw150914_secondary_initial_mass.value : ℝ) ∈
      Set.Icc (15 / 94 : ℝ) (5 / 31) ∧
    (15 / 94 : ℝ) > 159 / 1000 ∧
    (5 / 31 : ℝ) < 162 / 1000 ∧
    TestablePrediction.isConsistent (alpha := HawkingRadiatedEnergyTest) := by
  have hbr := hawk_rad_w6_gw150914_central_bracket_matches_derived.1
  rw [Set.mem_Icc] at hbr
  simp only [gw150914_primary_initial_mass, gw150914_secondary_initial_mass] at hbr
  norm_num at hbr
  refine ⟨?_, ?_, by norm_num, by norm_num, hawkingRadiatedEnergyTest_consistent⟩
  · intro c m₁ m₂ hc
    unfold hawk_rad_s987_minRemnantMass radiatedEnergyBound
    have hfac : (c * m₁) ^ 2 + (c * m₂) ^ 2 = c ^ 2 * (m₁ ^ 2 + m₂ ^ 2) := by ring
    rw [hfac, Real.sqrt_mul (by positivity), Real.sqrt_sq hc]
    constructor <;> ring
  · rw [Set.mem_Icc]
    unfold hawk_rad_s999_efficiencyUtilization
    simp only [gw150914_energy_radiated, gw150914_primary_initial_mass,
               gw150914_secondary_initial_mass]
    norm_num
    have hpos : 0 < radiatedEnergyBound 36 29 := by linarith [hbr.1]
    exact ⟨(le_div_iff₀ hpos).mpr (by linarith [hbr.2]),
           (div_le_iff₀ hpos).mpr (by linarith [hbr.1])⟩

theorem hawk_rad_s999_horizon_radius_additivity_excess_and_gw150914_radii_matches_derived :
    (∀ m₁ m₂ mf : ℝ,
      schwarzschildRadius m₁ + schwarzschildRadius m₂ - schwarzschildRadius mf =
        2 * (m₁ + m₂ - mf)) ∧
    (∀ m₁ m₂ : ℝ,
      (schwarzschildRadius (hawk_rad_s987_minRemnantMass m₁ m₂)) ^ 2 =
        (schwarzschildRadius m₁) ^ 2 + (schwarzschildRadius m₂) ^ 2) ∧
    (schwarzschildRadius (gw150914_primary_initial_mass.value : ℝ) = 72 ∧
     schwarzschildRadius (gw150914_secondary_initial_mass.value : ℝ) = 58 ∧
     schwarzschildRadius (gw150914_final_mass.value : ℝ) = 622 / 5) ∧
    (schwarzschildRadius (gw150914_primary_initial_mass.value : ℝ) +
       schwarzschildRadius (gw150914_secondary_initial_mass.value : ℝ) -
       schwarzschildRadius (gw150914_final_mass.value : ℝ) = 28 / 5 ∧
     (schwarzschildRadius (gw150914_final_mass.value : ℝ)) ^ 2 -
       ((schwarzschildRadius (gw150914_primary_initial_mass.value : ℝ)) ^ 2 +
        (schwarzschildRadius (gw150914_secondary_initial_mass.value : ℝ)) ^ 2) =
       173184 / 25) ∧
    TestablePrediction.isConsistent (alpha := HawkingRadiatedEnergyTest) := by
  refine ⟨?_, ?_,
          ⟨by norm_num [schwarzschildRadius, gw150914_primary_initial_mass],
           by norm_num [schwarzschildRadius, gw150914_secondary_initial_mass],
           by norm_num [schwarzschildRadius, gw150914_final_mass]⟩,
          ⟨by norm_num [schwarzschildRadius, gw150914_primary_initial_mass,
                        gw150914_secondary_initial_mass, gw150914_final_mass],
           by norm_num [schwarzschildRadius, gw150914_primary_initial_mass,
                        gw150914_secondary_initial_mass, gw150914_final_mass]⟩,
          hawkingRadiatedEnergyTest_consistent⟩
  · intro m₁ m₂ mf
    unfold schwarzschildRadius
    ring
  · intro m₁ m₂
    unfold schwarzschildRadius hawk_rad_s987_minRemnantMass
    have hsq : (2 * Real.sqrt (m₁ ^ 2 + m₂ ^ 2)) ^ 2 =
        4 * (Real.sqrt (m₁ ^ 2 + m₂ ^ 2)) ^ 2 := by ring
    rw [hsq, Real.sq_sqrt (by positivity)]
    ring

noncomputable def hawk_rad_s1003_remnantMassExcess (m₁ m₂ M_f : ℝ) : ℝ :=
  M_f - hawk_rad_s987_minRemnantMass m₁ m₂

noncomputable def hawk_rad_s1003_fractionalHeadroom (E_rad m₁ m₂ : ℝ) : ℝ :=
  1 - hawk_rad_s999_efficiencyUtilization E_rad m₁ m₂

theorem hawk_rad_s1003_remnant_mass_excess_and_conjugate_area_matches_derived :
    (∀ m₁ m₂ M_f : ℝ,
      hawk_rad_s1003_remnantMassExcess m₁ m₂ M_f =
        radiatedEnergyBound m₁ m₂ - (m₁ + m₂ - M_f)) ∧
    (∀ m₁ m₂ M_f : ℝ,
      (M_f + hawk_rad_s987_minRemnantMass m₁ m₂) *
        hawk_rad_s1003_remnantMassExcess m₁ m₂ M_f =
        M_f ^ 2 - (m₁ ^ 2 + m₂ ^ 2)) ∧
    hawk_rad_s1003_remnantMassExcess
      (gw150914_primary_initial_mass.value : ℝ)
      (gw150914_secondary_initial_mass.value : ℝ)
      (gw150914_final_mass.value : ℝ) ∈
      Set.Icc (79 / 5 : ℝ) 16 ∧
    TestablePrediction.isConsistent (alpha := HawkingRadiatedEnergyTest) := by
  have hbr := hawk_rad_w6_gw150914_central_bracket_matches_derived.1
  rw [Set.mem_Icc] at hbr
  simp only [gw150914_primary_initial_mass, gw150914_secondary_initial_mass] at hbr
  norm_num at hbr
  refine ⟨?_, ?_, ?_, hawkingRadiatedEnergyTest_consistent⟩
  · intro m₁ m₂ M_f
    unfold hawk_rad_s1003_remnantMassExcess hawk_rad_s987_minRemnantMass radiatedEnergyBound
    ring
  · intro m₁ m₂ M_f
    unfold hawk_rad_s1003_remnantMassExcess hawk_rad_s987_minRemnantMass
    have hprod :
        (M_f + Real.sqrt (m₁ ^ 2 + m₂ ^ 2)) * (M_f - Real.sqrt (m₁ ^ 2 + m₂ ^ 2)) =
          M_f ^ 2 - (Real.sqrt (m₁ ^ 2 + m₂ ^ 2)) ^ 2 := by ring
    rw [hprod, Real.sq_sqrt (by positivity)]
  · rw [Set.mem_Icc]
    unfold hawk_rad_s1003_remnantMassExcess hawk_rad_s987_minRemnantMass
    simp only [gw150914_primary_initial_mass, gw150914_secondary_initial_mass,
               gw150914_final_mass]
    norm_num
    unfold radiatedEnergyBound at hbr
    norm_num at hbr
    constructor <;> linarith [hbr.1, hbr.2]

theorem hawk_rad_s1003_fractional_headroom_partition_and_gw150914_bracket_matches_derived :
    (∀ E_rad m₁ m₂ : ℝ,
      hawk_rad_s999_efficiencyUtilization E_rad m₁ m₂ +
        hawk_rad_s1003_fractionalHeadroom E_rad m₁ m₂ = 1) ∧
    (∀ E_rad m₁ m₂ : ℝ, radiatedEnergyBound m₁ m₂ ≠ 0 →
      hawk_rad_s1003_fractionalHeadroom E_rad m₁ m₂ =
        (radiatedEnergyBound m₁ m₂ - E_rad) / radiatedEnergyBound m₁ m₂) ∧
    hawk_rad_s1003_fractionalHeadroom
      (gw150914_energy_radiated.value : ℝ)
      (gw150914_primary_initial_mass.value : ℝ)
      (gw150914_secondary_initial_mass.value : ℝ) ∈
      Set.Icc (26 / 31 : ℝ) (79 / 94) ∧
    (26 / 31 : ℝ) > 838 / 1000 ∧
    (79 / 94 : ℝ) < 841 / 1000 ∧
    TestablePrediction.isConsistent (alpha := HawkingRadiatedEnergyTest) := by
  have hutil := hawk_rad_s999_homogeneous_scaling_and_efficiency_utilization_matches_derived.2.1
  rw [Set.mem_Icc] at hutil
  refine ⟨?_, ?_, ?_, by norm_num, by norm_num, hawkingRadiatedEnergyTest_consistent⟩
  · intro E_rad m₁ m₂
    unfold hawk_rad_s1003_fractionalHeadroom
    ring
  · intro E_rad m₁ m₂ hb
    unfold hawk_rad_s1003_fractionalHeadroom hawk_rad_s999_efficiencyUtilization
    field_simp [hb]
  · rw [Set.mem_Icc]
    unfold hawk_rad_s1003_fractionalHeadroom
    constructor <;> linarith [hutil.1, hutil.2]

noncomputable def hawk_rad_s1007_headroomToUtilizationRatio (E_rad m₁ m₂ : ℝ) : ℝ :=
  (radiatedEnergyBound m₁ m₂ - E_rad) / E_rad

noncomputable def hawk_rad_s1007_radiativeMassFraction (m₁ m₂ m_f : ℝ) : ℝ :=
  (m₁ + m₂ - m_f) / (m₁ + m₂)

theorem hawk_rad_s1007_headroom_to_utilization_ratio_and_safety_multiple_matches_derived :
    (∀ E_rad m₁ m₂ : ℝ, E_rad ≠ 0 →
      (hawk_rad_s1007_headroomToUtilizationRatio E_rad m₁ m₂ + 1) * E_rad =
        radiatedEnergyBound m₁ m₂) ∧
    (∀ E_rad m₁ m₂ : ℝ, E_rad ≠ 0 → radiatedEnergyBound m₁ m₂ ≠ 0 →
      hawk_rad_s1007_headroomToUtilizationRatio E_rad m₁ m₂ *
        hawk_rad_s999_efficiencyUtilization E_rad m₁ m₂ =
        hawk_rad_s1003_fractionalHeadroom E_rad m₁ m₂) ∧
    hawk_rad_s1007_headroomToUtilizationRatio
      (gw150914_energy_radiated.value : ℝ)
      (gw150914_primary_initial_mass.value : ℝ)
      (gw150914_secondary_initial_mass.value : ℝ) ∈
      Set.Icc (26 / 5 : ℝ) (79 / 15) ∧
    (26 / 5 : ℝ) > 519 / 100 ∧
    (79 / 15 : ℝ) < 527 / 100 ∧
    TestablePrediction.isConsistent (alpha := HawkingRadiatedEnergyTest) := by
  have hbr := hawk_rad_w6_gw150914_central_bracket_matches_derived.1
  simp only [gw150914_primary_initial_mass, gw150914_secondary_initial_mass] at hbr
  push_cast at hbr
  rw [Set.mem_Icc] at hbr
  refine ⟨?_, ?_, ?_, by norm_num, by norm_num, hawkingRadiatedEnergyTest_consistent⟩
  · intro E_rad m₁ m₂ hE
    unfold hawk_rad_s1007_headroomToUtilizationRatio
    field_simp [hE]
    ring
  · intro E_rad m₁ m₂ hE hb0
    unfold hawk_rad_s1007_headroomToUtilizationRatio hawk_rad_s1003_fractionalHeadroom
      hawk_rad_s999_efficiencyUtilization
    field_simp [hE, hb0]
  · rw [Set.mem_Icc]
    unfold hawk_rad_s1007_headroomToUtilizationRatio
    simp only [gw150914_energy_radiated, gw150914_primary_initial_mass,
      gw150914_secondary_initial_mass]
    push_cast
    constructor <;> linarith [hbr.1, hbr.2]

theorem hawk_rad_s1007_radiative_mass_fraction_and_budget_closure_matches_derived :
    (∀ m₁ m₂ m_f : ℝ, m₁ + m₂ ≠ 0 →
      hawk_rad_s1007_radiativeMassFraction m₁ m₂ m_f + m_f / (m₁ + m₂) = 1 ∧
      (m₁ + m₂) *
        hawk_rad_s1007_radiativeMassFraction m₁ m₂ (hawk_rad_s987_minRemnantMass m₁ m₂) =
        radiatedEnergyBound m₁ m₂) ∧
    (hawk_rad_s1007_radiativeMassFraction
       (gw150914_primary_initial_mass.value : ℝ)
       (gw150914_secondary_initial_mass.value : ℝ)
       (gw150914_final_mass.value : ℝ) = 14 / 325 ∧
     (14 / 325 : ℝ) ∈ Set.Icc (43 / 1000 : ℝ) (44 / 1000)) ∧
    ((gw150914_energy_radiated.value : ℝ) /
       ((gw150914_primary_initial_mass.value : ℝ) + gw150914_secondary_initial_mass.value) =
       3 / 65 ∧
     (3 / 65 : ℝ) ∈ Set.Icc (46 / 1000 : ℝ) (47 / 1000) ∧
     (3 / 65 : ℝ) - 14 / 325 <
       (gw150914_energy_radiated.uncertainty : ℝ) /
         ((gw150914_primary_initial_mass.value : ℝ) + gw150914_secondary_initial_mass.value)) ∧
    TestablePrediction.isConsistent (alpha := HawkingRadiatedEnergyTest) := by
  refine ⟨?_,
          ⟨by norm_num [hawk_rad_s1007_radiativeMassFraction, gw150914_primary_initial_mass,
                        gw150914_secondary_initial_mass, gw150914_final_mass],
           by rw [Set.mem_Icc]; norm_num⟩,
          ⟨by norm_num [gw150914_energy_radiated, gw150914_primary_initial_mass,
                        gw150914_secondary_initial_mass],
           by rw [Set.mem_Icc]; norm_num,
           by norm_num [gw150914_energy_radiated, gw150914_primary_initial_mass,
                        gw150914_secondary_initial_mass]⟩,
          hawkingRadiatedEnergyTest_consistent⟩
  intro m₁ m₂ m_f hsum
  unfold hawk_rad_s1007_radiativeMassFraction hawk_rad_s987_minRemnantMass radiatedEnergyBound
  constructor <;> (field_simp [hsum]; try ring)

theorem hawk_s1011_mass_retention_matches_derived :
    (∀ m₁ m₂ m_f : ℝ, m₁ + m₂ ≠ 0 →
      hawk_rad_s1007_radiativeMassFraction m₁ m₂ m_f + m_f / (m₁ + m₂) = 1 ∧
      (m₁ + m₂) * (1 - hawk_rad_s1007_radiativeMassFraction m₁ m₂ m_f) = m_f ∧
      hawk_rad_s1003_remnantMassExcess m₁ m₂ m_f + (m₁ + m₂ - m_f) =
        radiatedEnergyBound m₁ m₂) ∧
    (1 - hawk_rad_s1007_radiativeMassFraction
           (gw150914_primary_initial_mass.value : ℝ)
           (gw150914_secondary_initial_mass.value : ℝ)
           (gw150914_final_mass.value : ℝ) = 311 / 325 ∧
     (311 / 325 : ℝ) ∈ Set.Icc (956 / 1000 : ℝ) (957 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := HawkingRadiatedEnergyTest) := by
  refine ⟨?_,
          ⟨by norm_num [hawk_rad_s1007_radiativeMassFraction,
                        gw150914_primary_initial_mass, gw150914_secondary_initial_mass,
                        gw150914_final_mass],
           by rw [Set.mem_Icc]; norm_num⟩,
          hawkingRadiatedEnergyTest_consistent⟩
  intro m₁ m₂ m_f hsum
  unfold hawk_rad_s1007_radiativeMassFraction hawk_rad_s1003_remnantMassExcess
    hawk_rad_s987_minRemnantMass radiatedEnergyBound
  refine ⟨by field_simp [hsum]; ring,
          by field_simp [hsum]; ring,
          by ring⟩

theorem hawk_s1011_area_ratio_matches_derived :
    (∀ m₁ m₂ m_f : ℝ, m₁ ^ 2 + m₂ ^ 2 ≠ 0 →
      schwarzschildHorizonArea m_f /
        (schwarzschildHorizonArea m₁ + schwarzschildHorizonArea m₂) =
        m_f ^ 2 / (m₁ ^ 2 + m₂ ^ 2) ∧
      (schwarzschildHorizonArea (m₁ + m₂) -
         (schwarzschildHorizonArea m₁ + schwarzschildHorizonArea m₂)) /
        (schwarzschildHorizonArea m₁ + schwarzschildHorizonArea m₂) =
        2 * m₁ * m₂ / (m₁ ^ 2 + m₂ ^ 2)) ∧
    ((gw150914_final_mass.value : ℝ) ^ 2 /
       ((gw150914_primary_initial_mass.value : ℝ) ^ 2 +
        (gw150914_secondary_initial_mass.value : ℝ) ^ 2) = 96721 / 53425 ∧
     (96721 / 53425 : ℝ) ∈ Set.Icc (1810 / 1000 : ℝ) (1811 / 1000)) ∧
    (2 * (gw150914_primary_initial_mass.value : ℝ) *
       (gw150914_secondary_initial_mass.value : ℝ) /
       ((gw150914_primary_initial_mass.value : ℝ) ^ 2 +
        (gw150914_secondary_initial_mass.value : ℝ) ^ 2) = 2088 / 2137 ∧
     (2088 / 2137 : ℝ) ∈ Set.Icc (977 / 1000 : ℝ) (978 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := HawkingRadiatedEnergyTest) := by
  refine ⟨?_,
          ⟨by norm_num [gw150914_final_mass, gw150914_primary_initial_mass,
                        gw150914_secondary_initial_mass],
           by rw [Set.mem_Icc]; norm_num⟩,
          ⟨by norm_num [gw150914_primary_initial_mass, gw150914_secondary_initial_mass],
           by rw [Set.mem_Icc]; norm_num⟩,
          hawkingRadiatedEnergyTest_consistent⟩
  intro m₁ m₂ m_f hm
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hden : 4 * Real.pi * (2 * m₁) ^ 2 + 4 * Real.pi * (2 * m₂) ^ 2 =
      16 * Real.pi * (m₁ ^ 2 + m₂ ^ 2) := by ring
  unfold schwarzschildHorizonArea schwarzschildRadius
  rw [hden]
  have h16pi : 16 * Real.pi * (m₁ ^ 2 + m₂ ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hpi) hm
  constructor <;> (field_simp [hpi, hm, h16pi]; ring)

example : (3 : ℝ) ≤ radiatedEnergyBound 36 29 := by
  have h := gw150914_energy_endpoint_le_bound (m₁ := 36) (m₂ := 29)
    (by norm_num) (by norm_num)
  linarith

assert_pure_kernel radiatedEnergy_le_of_mass_area
assert_pure_kernel gw150914_energy_endpoint_le_bound
assert_pure_kernel hawkingRadiatedEnergyTest_consistent
assert_pure_kernel radiatedEnergyBound_equal_mass
assert_pure_kernel hawking_equal_mass_efficiency_matches_derived
assert_pure_kernel hawking_gw150914_energy_bound_matches_derived
assert_pure_kernel hawk_rad_w6_gw150914_interval_robustness_matches_derived
assert_pure_kernel hawk_rad_w6_gw150914_central_bracket_matches_derived
assert_pure_kernel hawk_rad_s987_conjugate_identity_and_efficiency_matches_derived
assert_pure_kernel hawk_rad_s987_min_remnant_mass_and_horizon_area_matches_derived
assert_pure_kernel hawk_rad_s991_symmetry_and_chirp_product_matches_derived
assert_pure_kernel hawk_rad_s991_area_surplus_and_slack_margin_matches_derived
assert_pure_kernel hawk_rad_s995_mass_conservation_and_remnant_fraction_matches_derived
assert_pure_kernel hawk_rad_s995_horizon_area_scaling_and_irreducible_ratio_matches_derived
assert_pure_kernel hawk_rad_s999_homogeneous_scaling_and_efficiency_utilization_matches_derived
assert_pure_kernel hawk_rad_s999_horizon_radius_additivity_excess_and_gw150914_radii_matches_derived
assert_pure_kernel hawk_rad_s1003_remnant_mass_excess_and_conjugate_area_matches_derived
assert_pure_kernel hawk_rad_s1003_fractional_headroom_partition_and_gw150914_bracket_matches_derived
assert_pure_kernel hawk_rad_s1007_headroom_to_utilization_ratio_and_safety_multiple_matches_derived
assert_pure_kernel hawk_rad_s1007_radiative_mass_fraction_and_budget_closure_matches_derived
assert_pure_kernel hawk_s1011_mass_retention_matches_derived
assert_pure_kernel hawk_s1011_area_ratio_matches_derived
end PhysProof.Holography
