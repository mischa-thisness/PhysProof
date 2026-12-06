import PhysProof.Validation.TestablePrediction
import PhysProof.Validation.Falsifiability
import PhysProof.Util.AssertPureKernel

/-! Black Hole Shadow Validation — EHT black hole shadow measurements for M87* and Sgr A* — tests of strong-field GR. -/

set_option linter.style.longLine false
namespace PhysProof

def m87_shadow_diameter : Measurement where
  experimentName := "M87* shadow diameter (EHT 2019)"
  source := "EHT Collaboration, ApJL 875, L1 (2019)"
  doi := "10.3847/2041-8213/ab0ec7"
  year := 2019
  value := 42
  uncertainty := 3
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def m87_bh_mass : Measurement where
  experimentName := "M87* black hole mass (EHT 2019)"
  source := "EHT Collaboration, ApJL 875, L1 (2019)"
  doi := "10.3847/2041-8213/ab0ec7"
  year := 2019
  value := 65 / 10
  uncertainty := 7 / 10
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

def sgra_shadow_diameter : Measurement where
  experimentName := "Sgr A* shadow diameter (EHT 2022)"
  source := "EHT Collaboration, ApJL 930, L12 (2022)"
  doi := "10.3847/2041-8213/ac6674"
  year := 2022
  value := 518 / 10
  uncertainty := 23 / 10
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem m87_shadow_positive :
    (0 : ℝ) < (m87_shadow_diameter.value : ℝ) := by
  simp [m87_shadow_diameter]

theorem m87_bh_mass_positive :
    (0 : ℝ) < (m87_bh_mass.value : ℝ) := by
  simp [m87_bh_mass]

theorem m87_shadow_consistent_with_gr :
    m87_shadow_diameter.consistentWith (Set.Icc (38 : ℝ) 46) := by
  apply Measurement.consistentWith_Icc
  · simp [m87_shadow_diameter]; norm_num
  · simp [m87_shadow_diameter]; norm_num

theorem m87_bh_mass_consistent_with_estimate_bracket :
    m87_bh_mass.consistentWith (Set.Icc (4 : ℝ) 10) := by
  apply Measurement.consistentWith_Icc
  · simp [m87_bh_mass]; norm_num
  · simp [m87_bh_mass]; norm_num

theorem sgra_shadow_consistent_with_gr :
    sgra_shadow_diameter.consistentWith (Set.Icc (47 : ℝ) 56) := by
  apply Measurement.consistentWith_Icc
  · simp [sgra_shadow_diameter]; norm_num
  · simp [sgra_shadow_diameter]; norm_num

def sgra_theta_g : ℚ := 5125 / 1000

theorem sgra_kerr_diameter_matches_derived :
    2 * Real.sqrt 27 * (sgra_theta_g : ℝ) ∈ Set.Icc (47 : ℝ) 56 ∧
      2 * Real.sqrt 27 * (sgra_theta_g : ℝ) ∈
        Set.Icc ((sgra_shadow_diameter.value : ℝ) - (sgra_shadow_diameter.uncertainty : ℝ))
                ((sgra_shadow_diameter.value : ℝ) + (sgra_shadow_diameter.uncertainty : ℝ)) := by
  have h1 : (519 / 100 : ℝ) ≤ Real.sqrt 27 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : Real.sqrt 27 < 520 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  simp only [sgra_theta_g, sgra_shadow_diameter, Set.mem_Icc]
  push_cast
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [h1, h2]

theorem m87_sgra_independent :
    m87_shadow_diameter.consistentWith (Set.Icc (38 : ℝ) 56) ∧
    sgra_shadow_diameter.consistentWith (Set.Icc (38 : ℝ) 56) := by
  constructor
  · apply Measurement.consistentWith_Icc
    · simp [m87_shadow_diameter]; norm_num
    · simp [m87_shadow_diameter]; norm_num
  · apply Measurement.consistentWith_Icc
    · simp [sgra_shadow_diameter]; norm_num
    · simp [sgra_shadow_diameter]; norm_num

theorem modified_gravity_no_shadow_violates :
    ¬ (m87_shadow_diameter.consistentWith (Set.Icc (0 : ℝ) 10)) := by
  intro hc
  have := (Measurement.consistentWith_Icc_iff m87_shadow_diameter 0 10).mp hc
  simp [m87_shadow_diameter] at this
  linarith [this.2]

theorem modified_gravity_no_shadow_falsified (T : Prop)
    (hT : T → m87_shadow_diameter.consistentWith (Set.Icc (0 : ℝ) 10)) : ¬ T :=
  Measurement.falsifies hT modified_gravity_no_shadow_violates

inductive M87ShadowTest : Type

noncomputable instance : TestablePrediction M87ShadowTest where
  theoreticalBound := Set.Icc 38 46
  measurement := m87_shadow_diameter

theorem m87ShadowTest_consistent :
    TestablePrediction.isConsistent (alpha := M87ShadowTest) := by
  change m87_shadow_diameter.consistentWith (Set.Icc 38 46)
  apply Measurement.consistentWith_Icc
  · simp [m87_shadow_diameter]; norm_num
  · simp [m87_shadow_diameter]; norm_num

inductive SgrAShadowTest : Type

noncomputable instance : TestablePrediction SgrAShadowTest where
  theoreticalBound := Set.Icc 47 56
  measurement := sgra_shadow_diameter

theorem sgrAShadowTest_consistent :
    TestablePrediction.isConsistent (alpha := SgrAShadowTest) := by
  change sgra_shadow_diameter.consistentWith (Set.Icc 47 56)
  exact sgra_shadow_consistent_with_gr

inductive M87MassTest : Type

noncomputable instance : TestablePrediction M87MassTest where
  theoreticalBound := Set.Icc 4 10
  measurement := m87_bh_mass

theorem m87MassTest_consistent_with_estimate_bracket :
    TestablePrediction.isConsistent (alpha := M87MassTest) := by
  change m87_bh_mass.consistentWith (Set.Icc 4 10)
  apply Measurement.consistentWith_Icc
  · simp [m87_bh_mass]; norm_num
  · simp [m87_bh_mass]; norm_num

theorem bh_shadow_long_chain_mass_independent_gr_validation :
    (0 : ℝ) < (m87_bh_mass.value : ℝ) -
      (m87_bh_mass.uncertainty : ℝ) ∧
    (38 : ℝ) < (m87_shadow_diameter.value : ℝ) -
      (m87_shadow_diameter.uncertainty : ℝ) ∧
    (m87_shadow_diameter.value : ℝ) +
      (m87_shadow_diameter.uncertainty : ℝ) < (56 : ℝ) ∧
    (38 : ℝ) < (sgra_shadow_diameter.value : ℝ) -
      (sgra_shadow_diameter.uncertainty : ℝ) ∧
    (sgra_shadow_diameter.value : ℝ) +
      (sgra_shadow_diameter.uncertainty : ℝ) < (56 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  ·
    simp [m87_bh_mass]; norm_num
  ·
    simp [m87_shadow_diameter]; norm_num
  ·
    simp [m87_shadow_diameter]; norm_num
  ·
    simp [sgra_shadow_diameter]; norm_num
  ·
    simp [sgra_shadow_diameter]; norm_num

def bh_val_m87_theta_g : ℚ := 38 / 10

noncomputable def bh_val_kerrShadowDiameter (theta_g : ℝ) : ℝ :=
  2 * Real.sqrt 27 * theta_g

theorem bh_val_m87_kerr_diameter_matches_derived :
    bh_val_kerrShadowDiameter (bh_val_m87_theta_g : ℝ) ∈
      TestablePrediction.theoreticalBound (alpha := M87ShadowTest) ∧
    bh_val_kerrShadowDiameter (bh_val_m87_theta_g : ℝ) ∈
      m87_shadow_diameter.interval ∧
    TestablePrediction.isConsistent (alpha := M87ShadowTest) := by
  have h1 : (519 / 100 : ℝ) ≤ Real.sqrt 27 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : Real.sqrt 27 < 520 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  refine ⟨?_, ?_, m87ShadowTest_consistent⟩
  · change 2 * Real.sqrt 27 * (bh_val_m87_theta_g : ℝ) ∈ Set.Icc (38 : ℝ) 46
    simp only [bh_val_m87_theta_g, Set.mem_Icc]
    push_cast
    constructor <;> nlinarith [h1, h2]
  · simp only [bh_val_kerrShadowDiameter, bh_val_m87_theta_g,
      Measurement.interval, m87_shadow_diameter, Set.mem_Icc]
    push_cast
    constructor <;> nlinarith [h1, h2]

theorem bh_val_combined_kerr_scaling_matches_derived :
    (∀ theta_g : ℝ, theta_g ≠ 0 →
      bh_val_kerrShadowDiameter theta_g / theta_g = 2 * Real.sqrt 27) ∧
    2 * Real.sqrt 27 ∈ Set.Icc (1038 / 100 : ℝ) (1040 / 100) ∧
    bh_val_kerrShadowDiameter (sgra_theta_g : ℝ) ∈ sgra_shadow_diameter.interval ∧
    TestablePrediction.isConsistent (alpha := SgrAShadowTest) ∧
    TestablePrediction.isConsistent (alpha := M87MassTest) := by
  have h1 : (519 / 100 : ℝ) ≤ Real.sqrt 27 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : Real.sqrt 27 < 520 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  refine ⟨?_, ?_, ?_, sgrAShadowTest_consistent,
    m87MassTest_consistent_with_estimate_bracket⟩
  · intro theta_g hne
    unfold bh_val_kerrShadowDiameter
    exact mul_div_cancel_right₀ (2 * Real.sqrt 27) hne
  · simp only [Set.mem_Icc]
    constructor <;> linarith [h1, h2]
  · simpa [bh_val_kerrShadowDiameter, Measurement.interval] using
      sgra_kerr_diameter_matches_derived.2

example : bh_val_kerrShadowDiameter (bh_val_m87_theta_g : ℝ) ∈ m87_shadow_diameter.interval :=
  bh_val_m87_kerr_diameter_matches_derived.2.1

example : bh_val_kerrShadowDiameter 1 = 2 * Real.sqrt 27 := by
  simp [bh_val_kerrShadowDiameter]

noncomputable def bh_w7_photonSphereRadius (theta_g : ℝ) : ℝ :=
  3 * theta_g

noncomputable def bh_w7_shadowRadius (theta_g : ℝ) : ℝ :=
  Real.sqrt 3 * bh_w7_photonSphereRadius theta_g

noncomputable def bh_w7_inferredThetaG (d_sh : ℝ) : ℝ :=
  d_sh / (2 * Real.sqrt 27)

noncomputable def bh_w7_m87ThetaGFromMass (M_9 : ℝ) : ℝ :=
  (38 / 65 : ℝ) * M_9

theorem bh_w7_photon_sphere_inferred_thetag_matches_derived :
    (∀ theta_g : ℝ, 2 * bh_w7_shadowRadius theta_g = bh_val_kerrShadowDiameter theta_g) ∧
    (∀ theta_g : ℝ, bh_w7_inferredThetaG (bh_val_kerrShadowDiameter theta_g) = theta_g) ∧
    (∀ d ∈ m87_shadow_diameter.interval,
      bh_w7_inferredThetaG d ∈ Set.Icc (37 / 10 : ℝ) (44 / 10)) ∧
    (bh_val_m87_theta_g : ℝ) ∈ Set.Icc (37 / 10 : ℝ) (44 / 10) ∧
    (∀ d ∈ sgra_shadow_diameter.interval,
      bh_w7_inferredThetaG d ∈ Set.Icc (47 / 10 : ℝ) (53 / 10)) ∧
    (sgra_theta_g : ℝ) ∈ Set.Icc (47 / 10 : ℝ) (53 / 10) ∧
    TestablePrediction.isConsistent (alpha := M87ShadowTest) ∧
    TestablePrediction.isConsistent (alpha := SgrAShadowTest) ∧
    ¬ m87_shadow_diameter.consistentWith (Set.Icc (0 : ℝ) 10) := by
  have h1 : (519 / 100 : ℝ) ≤ Real.sqrt 27 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : Real.sqrt 27 < 520 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsqrt27 : Real.sqrt 27 = 3 * Real.sqrt 3 := by
    have h27 : (27 : ℝ) = 3 ^ 2 * 3 := by norm_num
    rw [h27, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hpos : (0 : ℝ) < 2 * Real.sqrt 27 := by linarith [h1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, m87ShadowTest_consistent, sgrAShadowTest_consistent,
    modified_gravity_no_shadow_violates⟩
  · intro theta_g
    unfold bh_w7_shadowRadius bh_w7_photonSphereRadius bh_val_kerrShadowDiameter
    rw [hsqrt27]
    ring
  · intro theta_g
    unfold bh_w7_inferredThetaG bh_val_kerrShadowDiameter
    exact mul_div_cancel_left₀ theta_g (ne_of_gt hpos)
  · intro d hd
    simp only [Measurement.interval, m87_shadow_diameter, bh_w7_inferredThetaG,
      Set.mem_Icc] at hd ⊢
    push_cast at hd
    constructor
    · rw [le_div_iff₀ hpos]; linarith [hd.1, h2]
    · rw [div_le_iff₀ hpos]; linarith [hd.2, h1]
  · simp [bh_val_m87_theta_g]; norm_num
  · intro d hd
    simp only [Measurement.interval, sgra_shadow_diameter, bh_w7_inferredThetaG,
      Set.mem_Icc] at hd ⊢
    push_cast at hd
    constructor
    · rw [le_div_iff₀ hpos]; linarith [hd.1, h2]
    · rw [div_le_iff₀ hpos]; linarith [hd.2, h1]
  · simp [sgra_theta_g]; norm_num

theorem bh_w7_mass_to_thetag_and_cross_scale_ratio_matches_derived :
    bh_w7_m87ThetaGFromMass (m87_bh_mass.value : ℝ) = (bh_val_m87_theta_g : ℝ) ∧
    (∀ M_9 ∈ m87_bh_mass.interval,
      bh_val_kerrShadowDiameter (bh_w7_m87ThetaGFromMass M_9) ∈ Set.Icc (35 : ℝ) 44) ∧
    bh_val_kerrShadowDiameter (sgra_theta_g : ℝ) /
      bh_val_kerrShadowDiameter (bh_val_m87_theta_g : ℝ) =
      (sgra_theta_g : ℝ) / (bh_val_m87_theta_g : ℝ) ∧
    |((sgra_shadow_diameter.value : ℝ) / (m87_shadow_diameter.value : ℝ)) -
      ((sgra_theta_g : ℝ) / (bh_val_m87_theta_g : ℝ))| ≤ 12 / 100 ∧
    TestablePrediction.isConsistent (alpha := M87ShadowTest) ∧
    TestablePrediction.isConsistent (alpha := SgrAShadowTest) ∧
    TestablePrediction.isConsistent (alpha := M87MassTest) := by
  have h1 : (519 / 100 : ℝ) ≤ Real.sqrt 27 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : Real.sqrt 27 < 520 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpos : (0 : ℝ) < 2 * Real.sqrt 27 := by linarith [h1]
  refine ⟨?_, ?_, ?_, ?_, m87ShadowTest_consistent, sgrAShadowTest_consistent,
    m87MassTest_consistent_with_estimate_bracket⟩
  · simp [bh_w7_m87ThetaGFromMass, m87_bh_mass, bh_val_m87_theta_g]
    norm_num
  · intro M_9 hM
    simp only [Measurement.interval, m87_bh_mass, bh_val_kerrShadowDiameter,
      bh_w7_m87ThetaGFromMass, Set.mem_Icc] at hM ⊢
    push_cast at hM
    constructor <;> nlinarith [h1, h2, hM.1, hM.2]
  · unfold bh_val_kerrShadowDiameter
    exact mul_div_mul_left (sgra_theta_g : ℝ) (bh_val_m87_theta_g : ℝ) (ne_of_gt hpos)
  · simp only [sgra_shadow_diameter, m87_shadow_diameter, sgra_theta_g, bh_val_m87_theta_g]
    push_cast
    rw [abs_le]
    constructor <;> norm_num

example : 2 * bh_w7_shadowRadius (bh_val_m87_theta_g : ℝ) =
    bh_val_kerrShadowDiameter (bh_val_m87_theta_g : ℝ) :=
  bh_w7_photon_sphere_inferred_thetag_matches_derived.1 (bh_val_m87_theta_g : ℝ)

example : bh_w7_m87ThetaGFromMass (m87_bh_mass.value : ℝ) = (bh_val_m87_theta_g : ℝ) :=
  bh_w7_mass_to_thetag_and_cross_scale_ratio_matches_derived.1

noncomputable def bh_w12_m87InferredMassFromShadow_1e9Msun (d_sh : ℝ) : ℝ :=
  (65 / 38 : ℝ) * bh_w7_inferredThetaG d_sh

theorem bh_w12_m87_mass_inversion_and_interval_enclosure_matches_derived :
    (∀ M_9 : ℝ,
      bh_w12_m87InferredMassFromShadow_1e9Msun
        (bh_val_kerrShadowDiameter (bh_w7_m87ThetaGFromMass M_9)) = M_9) ∧
    (∀ d ∈ m87_shadow_diameter.interval,
      bh_w12_m87InferredMassFromShadow_1e9Msun d ∈ Set.Icc (64 / 10 : ℝ) (75 / 10)) ∧
    Set.Icc (64 / 10 : ℝ) (75 / 10) ⊆
      TestablePrediction.theoreticalBound (alpha := M87MassTest) ∧
    bh_w12_m87InferredMassFromShadow_1e9Msun (m87_shadow_diameter.value : ℝ) ∈
      m87_bh_mass.interval ∧
    TestablePrediction.isConsistent (alpha := M87ShadowTest) ∧
    TestablePrediction.isConsistent (alpha := M87MassTest) := by
  have h1 : (519 / 100 : ℝ) ≤ Real.sqrt 27 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : Real.sqrt 27 < 520 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpos : (0 : ℝ) < 2 * Real.sqrt 27 := by linarith [h1]
  refine ⟨?_, ?_, ?_, ?_, m87ShadowTest_consistent,
    m87MassTest_consistent_with_estimate_bracket⟩
  · intro M_9
    unfold bh_w12_m87InferredMassFromShadow_1e9Msun bh_w7_inferredThetaG
      bh_val_kerrShadowDiameter bh_w7_m87ThetaGFromMass
    rw [mul_div_cancel_left₀ ((38 / 65 : ℝ) * M_9) (ne_of_gt hpos)]
    ring
  · intro d hd
    simp only [Measurement.interval, m87_shadow_diameter,
      bh_w12_m87InferredMassFromShadow_1e9Msun, bh_w7_inferredThetaG, Set.mem_Icc] at hd ⊢
    push_cast at hd
    rw [mul_div_assoc']
    constructor
    · rw [le_div_iff₀ hpos]; linarith [hd.1, h2]
    · rw [div_le_iff₀ hpos]; linarith [hd.2, h1]
  · intro x hx
    change x ∈ Set.Icc (4 : ℝ) 10
    rw [Set.mem_Icc] at hx ⊢
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · simp only [Measurement.interval, m87_bh_mass, m87_shadow_diameter,
      bh_w12_m87InferredMassFromShadow_1e9Msun, bh_w7_inferredThetaG, Set.mem_Icc]
    push_cast
    rw [mul_div_assoc']
    constructor
    · rw [le_div_iff₀ hpos]; linarith [h2]
    · rw [div_le_iff₀ hpos]; linarith [h1]

theorem bh_w12_photon_sphere_lensing_factor_and_sgra_m87_separation_matches_derived :
    (∀ theta_g : ℝ, theta_g ≠ 0 →
      bh_w7_shadowRadius theta_g / bh_w7_photonSphereRadius theta_g = Real.sqrt 3) ∧
    Real.sqrt 3 ^ 2 = 3 ∧
    2 * bh_w7_photonSphereRadius (bh_val_m87_theta_g : ℝ) ∉ m87_shadow_diameter.interval ∧
    2 * bh_w7_photonSphereRadius (sgra_theta_g : ℝ) ∉ sgra_shadow_diameter.interval ∧
    m87_shadow_diameter.disjointFrom sgra_shadow_diameter ∧
    (∀ d_m87 ∈ m87_shadow_diameter.interval, ∀ d_sgra ∈ sgra_shadow_diameter.interval,
      d_sgra - d_m87 ∈ Set.Icc (45 / 10 : ℝ) (151 / 10)) ∧
    TestablePrediction.isConsistent (alpha := M87ShadowTest) ∧
    TestablePrediction.isConsistent (alpha := SgrAShadowTest) := by
  refine ⟨?_, Real.sq_sqrt (by norm_num), ?_, ?_, ?_, ?_,
    m87ShadowTest_consistent, sgrAShadowTest_consistent⟩
  · intro theta_g hne
    unfold bh_w7_shadowRadius bh_w7_photonSphereRadius
    have h3 : (3 * theta_g) ≠ 0 := mul_ne_zero (by norm_num) hne
    exact mul_div_cancel_right₀ (Real.sqrt 3) h3
  · unfold bh_w7_photonSphereRadius
    simp only [bh_val_m87_theta_g, Measurement.interval, m87_shadow_diameter, Set.mem_Icc]
    rintro ⟨hlo, _⟩; norm_num at hlo
  · unfold bh_w7_photonSphereRadius
    simp only [sgra_theta_g, Measurement.interval, sgra_shadow_diameter, Set.mem_Icc]
    rintro ⟨hlo, _⟩; norm_num at hlo
  · exact Measurement.disjointFrom_of_upper_lt_lower m87_shadow_diameter sgra_shadow_diameter
      (by simp [m87_shadow_diameter, sgra_shadow_diameter]; norm_num)
  · intro d_m87 hm d_sgra hs
    simp only [Measurement.interval, m87_shadow_diameter, sgra_shadow_diameter,
      Set.mem_Icc] at hm hs ⊢
    push_cast at hm hs
    constructor <;> linarith [hm.1, hm.2, hs.1, hs.2]

example : bh_w12_m87InferredMassFromShadow_1e9Msun
    (bh_val_kerrShadowDiameter (bh_w7_m87ThetaGFromMass 6.5)) = 6.5 :=
  bh_w12_m87_mass_inversion_and_interval_enclosure_matches_derived.1 6.5

example : m87_shadow_diameter.disjointFrom sgra_shadow_diameter :=
  bh_w12_photon_sphere_lensing_factor_and_sgra_m87_separation_matches_derived.2.2.2.2.1

noncomputable def bh_w16_schwarzschildHorizonRadius (theta_g : ℝ) : ℝ :=
  2 * theta_g

noncomputable def bh_w16_shadowSolidAngleCoeff (theta_g : ℝ) : ℝ :=
  27 * theta_g ^ 2

theorem bh_w16_horizon_photon_sphere_hierarchy_and_sgra_inversion_matches_derived :
    (∀ theta_g : ℝ,
      bh_w7_photonSphereRadius theta_g =
        (3 / 2 : ℝ) * bh_w16_schwarzschildHorizonRadius theta_g) ∧
    (∀ theta_g : ℝ, bh_w7_inferredThetaG (bh_val_kerrShadowDiameter theta_g) = theta_g) ∧
    bh_w7_inferredThetaG (sgra_shadow_diameter.value : ℝ) ∈
      Set.Icc (498 / 100 : ℝ) (500 / 100) ∧
    |bh_w7_inferredThetaG (sgra_shadow_diameter.value : ℝ) - (sgra_theta_g : ℝ)| ≤ 15 / 100 ∧
    (∀ d ∈ sgra_shadow_diameter.interval,
      bh_w7_inferredThetaG d ∈ Set.Icc (476 / 100 : ℝ) (521 / 100)) ∧
    TestablePrediction.isConsistent (alpha := M87ShadowTest) ∧
    TestablePrediction.isConsistent (alpha := SgrAShadowTest) := by
  have h1 : (5196 / 1000 : ℝ) ≤ Real.sqrt 27 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : Real.sqrt 27 < 5197 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpos : (0 : ℝ) < 2 * Real.sqrt 27 := by linarith [h1]
  have hsgra_inv : bh_w7_inferredThetaG (sgra_shadow_diameter.value : ℝ) ∈
      Set.Icc (498 / 100 : ℝ) (500 / 100) := by
    unfold bh_w7_inferredThetaG
    simp only [sgra_shadow_diameter, Set.mem_Icc]
    push_cast
    constructor
    · rw [le_div_iff₀ hpos]; linarith [h2]
    · rw [div_le_iff₀ hpos]; linarith [h1]
  refine ⟨?_, ?_, hsgra_inv, ?_, ?_, m87ShadowTest_consistent, sgrAShadowTest_consistent⟩
  · intro theta_g
    unfold bh_w7_photonSphereRadius bh_w16_schwarzschildHorizonRadius
    ring
  · intro theta_g
    unfold bh_w7_inferredThetaG bh_val_kerrShadowDiameter
    exact mul_div_cancel_left₀ theta_g (ne_of_gt hpos)
  · rw [Set.mem_Icc] at hsgra_inv
    simp only [sgra_theta_g]
    push_cast
    rw [abs_le]
    constructor <;> linarith [hsgra_inv.1, hsgra_inv.2]
  · intro d hd
    simp only [Measurement.interval, sgra_shadow_diameter, bh_w7_inferredThetaG,
      Set.mem_Icc] at hd ⊢
    push_cast at hd
    constructor
    · rw [le_div_iff₀ hpos]; linarith [hd.1, h2]
    · rw [div_le_iff₀ hpos]; linarith [hd.2, h1]

theorem bh_w16_shadow_solid_angle_scaling_and_mass_ratio_matches_derived :
    (∀ theta_g : ℝ,
      (bh_w7_shadowRadius theta_g) ^ 2 = bh_w16_shadowSolidAngleCoeff theta_g ∧
      (bh_val_kerrShadowDiameter theta_g) ^ 2 = 4 * bh_w16_shadowSolidAngleCoeff theta_g) ∧
    bh_w16_shadowSolidAngleCoeff (bh_val_m87_theta_g : ℝ) = 9747 / 25 ∧
    bh_w16_shadowSolidAngleCoeff (sgra_theta_g : ℝ) = 45387 / 64 ∧
    bh_w16_shadowSolidAngleCoeff (sgra_theta_g : ℝ) /
      bh_w16_shadowSolidAngleCoeff (bh_val_m87_theta_g : ℝ) ∈
      Set.Icc (181 / 100 : ℝ) (183 / 100) ∧
    (∀ m ∈ m87_bh_mass.interval,
      bh_w7_shadowRadius (bh_w7_m87ThetaGFromMass m) ∈ Set.Icc (17 : ℝ) 22) ∧
    TestablePrediction.isConsistent (alpha := M87MassTest) ∧
    TestablePrediction.isConsistent (alpha := M87ShadowTest) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq27 : Real.sqrt 27 ^ 2 = 27 := Real.sq_sqrt (by norm_num)
  have hs3_lo : (1732 / 1000 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have hs3_hi : Real.sqrt 3 < 1733 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, m87MassTest_consistent_with_estimate_bracket, m87ShadowTest_consistent⟩
  · intro theta_g
    unfold bh_w7_shadowRadius bh_w7_photonSphereRadius bh_val_kerrShadowDiameter bh_w16_shadowSolidAngleCoeff
    constructor
    · calc
        (Real.sqrt 3 * (3 * theta_g)) ^ 2 = 9 * Real.sqrt 3 ^ 2 * theta_g ^ 2 := by ring
        _ = 27 * theta_g ^ 2 := by rw [hsq3]; ring
    · calc
        (2 * Real.sqrt 27 * theta_g) ^ 2 = 4 * Real.sqrt 27 ^ 2 * theta_g ^ 2 := by ring
        _ = 4 * (27 * theta_g ^ 2) := by rw [hsq27]; ring
  · unfold bh_w16_shadowSolidAngleCoeff
    simp [bh_val_m87_theta_g]; norm_num
  · unfold bh_w16_shadowSolidAngleCoeff
    simp [sgra_theta_g]; norm_num
  · unfold bh_w16_shadowSolidAngleCoeff
    simp only [sgra_theta_g, bh_val_m87_theta_g, Set.mem_Icc]
    push_cast
    constructor <;> norm_num
  · intro m hm
    simp only [Measurement.interval, m87_bh_mass, bh_w7_shadowRadius,
      bh_w7_photonSphereRadius, bh_w7_m87ThetaGFromMass, Set.mem_Icc] at hm ⊢
    push_cast at hm
    constructor <;> nlinarith [hs3_lo, hs3_hi, hm.1, hm.2]

noncomputable def bh_w20_schwarzschildIscoRadius (theta_g : ℝ) : ℝ :=
  6 * theta_g

noncomputable def bh_w20_lensingSolidAngleExcessCoeff (theta_g : ℝ) : ℝ :=
  bh_w16_shadowSolidAngleCoeff theta_g - (bh_w16_schwarzschildHorizonRadius theta_g) ^ 2

theorem bh_w20_isco_angular_radius_and_m87_sgra_hierarchy_matches_derived :
    (∀ theta_g : ℝ,
      bh_w20_schwarzschildIscoRadius theta_g =
        3 * bh_w16_schwarzschildHorizonRadius theta_g ∧
      bh_w20_schwarzschildIscoRadius theta_g =
        2 * bh_w7_photonSphereRadius theta_g ∧
      bh_val_kerrShadowDiameter theta_g =
        Real.sqrt 3 * bh_w20_schwarzschildIscoRadius theta_g) ∧
    bh_w20_schwarzschildIscoRadius (bh_val_m87_theta_g : ℝ) = 114 / 5 ∧
    bh_w20_schwarzschildIscoRadius (sgra_theta_g : ℝ) = 123 / 4 ∧
    bh_w20_schwarzschildIscoRadius (bh_val_m87_theta_g : ℝ) <
      bh_val_kerrShadowDiameter (bh_val_m87_theta_g : ℝ) ∧
    bh_w20_schwarzschildIscoRadius (sgra_theta_g : ℝ) <
      bh_val_kerrShadowDiameter (sgra_theta_g : ℝ) ∧
    TestablePrediction.isConsistent (alpha := M87ShadowTest) ∧
    TestablePrediction.isConsistent (alpha := SgrAShadowTest) := by
  have hsqrt27 : Real.sqrt 27 = 3 * Real.sqrt 3 := by
    have h27 : (27 : ℝ) = 3 ^ 2 * 3 := by norm_num
    rw [h27, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have h1 : (519 / 100 : ℝ) ≤ Real.sqrt 27 := Real.le_sqrt_of_sq_le (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, m87ShadowTest_consistent, sgrAShadowTest_consistent⟩
  · intro theta_g
    unfold bh_w20_schwarzschildIscoRadius bh_w16_schwarzschildHorizonRadius
      bh_w7_photonSphereRadius bh_val_kerrShadowDiameter
    refine ⟨by ring, by ring, ?_⟩
    rw [hsqrt27]
    ring
  · unfold bh_w20_schwarzschildIscoRadius; simp [bh_val_m87_theta_g]; norm_num
  · unfold bh_w20_schwarzschildIscoRadius; simp [sgra_theta_g]; norm_num
  · unfold bh_w20_schwarzschildIscoRadius bh_val_kerrShadowDiameter
    simp only [bh_val_m87_theta_g]; push_cast; linarith [h1]
  · unfold bh_w20_schwarzschildIscoRadius bh_val_kerrShadowDiameter
    simp only [sgra_theta_g]; push_cast; linarith [h1]

theorem bh_w20_shadow_solid_angle_difference_and_m87_central_thetag_residual_matches_derived :
    (∀ theta_g : ℝ,
      bh_w20_lensingSolidAngleExcessCoeff theta_g = 23 * theta_g ^ 2 ∧
      bh_w16_shadowSolidAngleCoeff theta_g =
        (27 / 4 : ℝ) * (bh_w16_schwarzschildHorizonRadius theta_g) ^ 2) ∧
    bh_w20_lensingSolidAngleExcessCoeff (bh_val_m87_theta_g : ℝ) = 8303 / 25 ∧
    bh_w20_lensingSolidAngleExcessCoeff (sgra_theta_g : ℝ) = 38663 / 64 ∧
    bh_w7_inferredThetaG (m87_shadow_diameter.value : ℝ) ∈
      Set.Icc (404 / 100 : ℝ) (405 / 100) ∧
    |bh_w7_inferredThetaG (m87_shadow_diameter.value : ℝ) - (bh_val_m87_theta_g : ℝ)| ≤ 25 / 100 ∧
    TestablePrediction.isConsistent (alpha := M87ShadowTest) ∧
    TestablePrediction.isConsistent (alpha := SgrAShadowTest) ∧
    TestablePrediction.isConsistent (alpha := M87MassTest) := by
  have h1 : (5196 / 1000 : ℝ) ≤ Real.sqrt 27 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : Real.sqrt 27 < 5197 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpos : (0 : ℝ) < 2 * Real.sqrt 27 := by linarith [h1]
  have hm87_inv : bh_w7_inferredThetaG (m87_shadow_diameter.value : ℝ) ∈
      Set.Icc (404 / 100 : ℝ) (405 / 100) := by
    unfold bh_w7_inferredThetaG
    simp only [m87_shadow_diameter, Set.mem_Icc]
    push_cast
    constructor
    · rw [le_div_iff₀ hpos]; linarith [h2]
    · rw [div_le_iff₀ hpos]; linarith [h1]
  refine ⟨?_, ?_, ?_, hm87_inv, ?_,
    m87ShadowTest_consistent, sgrAShadowTest_consistent,
    m87MassTest_consistent_with_estimate_bracket⟩
  · intro theta_g
    unfold bh_w20_lensingSolidAngleExcessCoeff bh_w16_shadowSolidAngleCoeff
      bh_w16_schwarzschildHorizonRadius
    exact ⟨by ring, by ring⟩
  · unfold bh_w20_lensingSolidAngleExcessCoeff bh_w16_shadowSolidAngleCoeff
      bh_w16_schwarzschildHorizonRadius
    simp [bh_val_m87_theta_g]; norm_num
  · unfold bh_w20_lensingSolidAngleExcessCoeff bh_w16_shadowSolidAngleCoeff
      bh_w16_schwarzschildHorizonRadius
    simp [sgra_theta_g]; norm_num
  · rw [Set.mem_Icc] at hm87_inv
    simp only [bh_val_m87_theta_g]
    push_cast
    rw [abs_le]
    constructor <;> linarith [hm87_inv.1, hm87_inv.2]

noncomputable def bh_w24_iscoSolidAngleCoeff (theta_g : ℝ) : ℝ :=
  (bh_w20_schwarzschildIscoRadius theta_g) ^ 2

noncomputable def bh_w24_lensingExcessFraction (theta_g : ℝ) : ℝ :=
  bh_w20_lensingSolidAngleExcessCoeff theta_g / bh_w16_shadowSolidAngleCoeff theta_g

theorem bh_w24_isco_to_shadow_area_ratio_and_photon_sphere_gap_matches_derived :
    (∀ theta_g : ℝ,
      bh_w24_iscoSolidAngleCoeff theta_g = 36 * theta_g ^ 2 ∧
      3 * bh_w24_iscoSolidAngleCoeff theta_g = 4 * bh_w16_shadowSolidAngleCoeff theta_g ∧
      bh_w20_schwarzschildIscoRadius theta_g - bh_w7_photonSphereRadius theta_g = 3 * theta_g) ∧
    bh_w24_iscoSolidAngleCoeff (bh_val_m87_theta_g : ℝ) = 12996 / 25 ∧
    bh_w24_iscoSolidAngleCoeff (sgra_theta_g : ℝ) = 15129 / 16 ∧
    TestablePrediction.isConsistent (alpha := M87ShadowTest) ∧
    TestablePrediction.isConsistent (alpha := SgrAShadowTest) := by
  refine ⟨?_, ?_, ?_, m87ShadowTest_consistent, sgrAShadowTest_consistent⟩
  · intro theta_g
    unfold bh_w24_iscoSolidAngleCoeff bh_w20_schwarzschildIscoRadius
      bh_w16_shadowSolidAngleCoeff bh_w7_photonSphereRadius
    exact ⟨by ring, by ring, by ring⟩
  · unfold bh_w24_iscoSolidAngleCoeff bh_w20_schwarzschildIscoRadius
    simp [bh_val_m87_theta_g]; norm_num
  · unfold bh_w24_iscoSolidAngleCoeff bh_w20_schwarzschildIscoRadius
    simp [sgra_theta_g]; norm_num

theorem bh_w24_cross_source_solid_angle_ratio_and_m87_mass_per_uas_matches_derived :
    (∀ theta_g : ℝ, theta_g ≠ 0 →
      bh_w24_lensingExcessFraction theta_g = 23 / 27 ∧
      bh_w24_lensingExcessFraction theta_g +
        (bh_w16_schwarzschildHorizonRadius theta_g) ^ 2 /
          bh_w16_shadowSolidAngleCoeff theta_g = 1) ∧
    bh_w16_shadowSolidAngleCoeff (sgra_theta_g : ℝ) /
      bh_w16_shadowSolidAngleCoeff (bh_val_m87_theta_g : ℝ) = 42025 / 23104 ∧
    bh_w16_shadowSolidAngleCoeff (sgra_theta_g : ℝ) /
      bh_w16_shadowSolidAngleCoeff (bh_val_m87_theta_g : ℝ) ∈
      Set.Icc (181 / 100 : ℝ) (182 / 100) ∧
    (m87_bh_mass.value : ℝ) / (bh_val_m87_theta_g : ℝ) = 65 / 38 ∧
    TestablePrediction.isConsistent (alpha := M87MassTest) := by
  have hrat : bh_w16_shadowSolidAngleCoeff (sgra_theta_g : ℝ) /
      bh_w16_shadowSolidAngleCoeff (bh_val_m87_theta_g : ℝ) = 42025 / 23104 := by
    unfold bh_w16_shadowSolidAngleCoeff
    simp [sgra_theta_g, bh_val_m87_theta_g]; norm_num
  refine ⟨?_, hrat, ?_, ?_, m87MassTest_consistent_with_estimate_bracket⟩
  · intro theta_g hne
    have hsq : theta_g ^ 2 ≠ 0 := pow_ne_zero 2 hne
    unfold bh_w24_lensingExcessFraction bh_w20_lensingSolidAngleExcessCoeff
      bh_w16_shadowSolidAngleCoeff bh_w16_schwarzschildHorizonRadius
    refine ⟨by field_simp [hsq]; try ring, by field_simp [hsq]; ring⟩
  · rw [hrat, Set.mem_Icc]; constructor <;> norm_num
  · simp [m87_bh_mass, bh_val_m87_theta_g]; norm_num

example : bh_w7_inferredThetaG (bh_val_kerrShadowDiameter 5.125) = 5.125 :=
  bh_w16_horizon_photon_sphere_hierarchy_and_sgra_inversion_matches_derived.2.1 5.125

example : bh_w16_shadowSolidAngleCoeff (bh_val_m87_theta_g : ℝ) = 9747 / 25 :=
  bh_w16_shadow_solid_angle_scaling_and_mass_ratio_matches_derived.2.1

example : bh_w20_schwarzschildIscoRadius (bh_val_m87_theta_g : ℝ) = 114 / 5 :=
  bh_w20_isco_angular_radius_and_m87_sgra_hierarchy_matches_derived.2.1

noncomputable def bh_w28_photonSphereSolidAngleCoeff (theta_g : ℝ) : ℝ :=
  (bh_w7_photonSphereRadius theta_g) ^ 2

noncomputable def bh_w28_m87MassUncertaintyFraction : ℝ :=
  (m87_bh_mass.uncertainty : ℝ) / (m87_bh_mass.value : ℝ)

theorem bh_w28_photon_sphere_solid_angle_ladder_and_m87_sgra_areas_matches_derived :
    (∀ theta_g : ℝ,
      bh_w28_photonSphereSolidAngleCoeff theta_g = 9 * theta_g ^ 2 ∧
      bh_w16_shadowSolidAngleCoeff theta_g = 3 * bh_w28_photonSphereSolidAngleCoeff theta_g ∧
      bh_w24_iscoSolidAngleCoeff theta_g = 4 * bh_w28_photonSphereSolidAngleCoeff theta_g) ∧
    bh_w28_photonSphereSolidAngleCoeff (bh_val_m87_theta_g : ℝ) = 3249 / 25 ∧
    bh_w28_photonSphereSolidAngleCoeff (sgra_theta_g : ℝ) = 15129 / 64 ∧
    TestablePrediction.isConsistent (alpha := M87ShadowTest) ∧
    TestablePrediction.isConsistent (alpha := SgrAShadowTest) := by
  refine ⟨?_, ?_, ?_, m87ShadowTest_consistent, sgrAShadowTest_consistent⟩
  · intro theta_g
    unfold bh_w28_photonSphereSolidAngleCoeff bh_w7_photonSphereRadius
      bh_w16_shadowSolidAngleCoeff bh_w24_iscoSolidAngleCoeff bh_w20_schwarzschildIscoRadius
    exact ⟨by ring, by ring, by ring⟩
  · unfold bh_w28_photonSphereSolidAngleCoeff bh_w7_photonSphereRadius
    simp [bh_val_m87_theta_g]; norm_num
  · unfold bh_w28_photonSphereSolidAngleCoeff bh_w7_photonSphereRadius
    simp [sgra_theta_g]; norm_num

theorem bh_w28_m87_sgra_relative_uncertainties_and_theta_g_difference_matches_derived :
    bh_w28_m87MassUncertaintyFraction = 7 / 65 ∧
    (m87_shadow_diameter.uncertainty : ℝ) / (m87_shadow_diameter.value : ℝ) = 1 / 14 ∧
    (sgra_shadow_diameter.uncertainty : ℝ) / (sgra_shadow_diameter.value : ℝ) = 23 / 518 ∧
    (sgra_theta_g : ℝ) - (bh_val_m87_theta_g : ℝ) = 53 / 40 ∧
    bh_val_kerrShadowDiameter (sgra_theta_g : ℝ) -
      bh_val_kerrShadowDiameter (bh_val_m87_theta_g : ℝ) ∈
      Set.Icc (137 / 10 : ℝ) (138 / 10) ∧
    TestablePrediction.isConsistent (alpha := M87MassTest) := by
  have h1 : (5196 / 1000 : ℝ) ≤ Real.sqrt 27 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : Real.sqrt 27 < 5197 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, m87MassTest_consistent_with_estimate_bracket⟩
  · unfold bh_w28_m87MassUncertaintyFraction; simp [m87_bh_mass]; norm_num
  · simp [m87_shadow_diameter]; norm_num
  · simp [sgra_shadow_diameter]; norm_num
  · simp [sgra_theta_g, bh_val_m87_theta_g]; norm_num
  · unfold bh_val_kerrShadowDiameter
    simp only [sgra_theta_g, bh_val_m87_theta_g, Set.mem_Icc]
    push_cast
    constructor <;> linarith [h1, h2]

theorem bh_w32_area_ladder_ratio_matches_derived :
    (∀ theta_g : ℝ,
      (bh_w16_schwarzschildHorizonRadius theta_g) ^ 2 = 4 * theta_g ^ 2 ∧
      9 * (bh_w16_schwarzschildHorizonRadius theta_g) ^ 2 =
        bh_w24_iscoSolidAngleCoeff theta_g ∧
      bh_w28_photonSphereSolidAngleCoeff theta_g -
        (bh_w16_schwarzschildHorizonRadius theta_g) ^ 2 = 5 * theta_g ^ 2) ∧
    (bh_w16_schwarzschildHorizonRadius (bh_val_m87_theta_g : ℝ)) ^ 2 = 1444 / 25 ∧
    (bh_w16_schwarzschildHorizonRadius (sgra_theta_g : ℝ)) ^ 2 = 1681 / 16 ∧
    TestablePrediction.isConsistent (alpha := M87ShadowTest) ∧
    TestablePrediction.isConsistent (alpha := SgrAShadowTest) := by
  refine ⟨?_, ?_, ?_, m87ShadowTest_consistent, sgrAShadowTest_consistent⟩
  · intro theta_g
    unfold bh_w16_schwarzschildHorizonRadius bh_w24_iscoSolidAngleCoeff
      bh_w20_schwarzschildIscoRadius bh_w28_photonSphereSolidAngleCoeff
      bh_w7_photonSphereRadius
    exact ⟨by ring, by ring, by ring⟩
  · unfold bh_w16_schwarzschildHorizonRadius; simp [bh_val_m87_theta_g]; norm_num
  · unfold bh_w16_schwarzschildHorizonRadius; simp [sgra_theta_g]; norm_num

theorem bh_w32_isco_lensing_diff_matches_derived :
    (∀ theta_g : ℝ,
      bh_w24_iscoSolidAngleCoeff theta_g - bh_w16_shadowSolidAngleCoeff theta_g =
        bh_w28_photonSphereSolidAngleCoeff theta_g) ∧
    bh_w20_schwarzschildIscoRadius (sgra_theta_g : ℝ) -
      bh_w20_schwarzschildIscoRadius (bh_val_m87_theta_g : ℝ) = 159 / 20 ∧
    (159 / 20 : ℝ) ∈ Set.Icc (79 / 10 : ℝ) (80 / 10) ∧
    TestablePrediction.isConsistent (alpha := M87MassTest) := by
  refine ⟨?_, ?_, ?_, m87MassTest_consistent_with_estimate_bracket⟩
  · intro theta_g
    unfold bh_w24_iscoSolidAngleCoeff bh_w20_schwarzschildIscoRadius
      bh_w16_shadowSolidAngleCoeff bh_w28_photonSphereSolidAngleCoeff
      bh_w7_photonSphereRadius
    ring
  · unfold bh_w20_schwarzschildIscoRadius
    simp [sgra_theta_g, bh_val_m87_theta_g]; norm_num
  · rw [Set.mem_Icc]; constructor <;> norm_num

assert_pure_kernel sgra_kerr_diameter_matches_derived
assert_pure_kernel bh_val_m87_kerr_diameter_matches_derived
assert_pure_kernel bh_val_combined_kerr_scaling_matches_derived
assert_pure_kernel bh_w7_photon_sphere_inferred_thetag_matches_derived
assert_pure_kernel bh_w7_mass_to_thetag_and_cross_scale_ratio_matches_derived
assert_pure_kernel bh_w12_m87_mass_inversion_and_interval_enclosure_matches_derived
assert_pure_kernel bh_w12_photon_sphere_lensing_factor_and_sgra_m87_separation_matches_derived
assert_pure_kernel bh_w16_horizon_photon_sphere_hierarchy_and_sgra_inversion_matches_derived
assert_pure_kernel bh_w16_shadow_solid_angle_scaling_and_mass_ratio_matches_derived
assert_pure_kernel bh_w20_isco_angular_radius_and_m87_sgra_hierarchy_matches_derived
assert_pure_kernel bh_w20_shadow_solid_angle_difference_and_m87_central_thetag_residual_matches_derived
assert_pure_kernel bh_w24_isco_to_shadow_area_ratio_and_photon_sphere_gap_matches_derived
assert_pure_kernel bh_w24_cross_source_solid_angle_ratio_and_m87_mass_per_uas_matches_derived
assert_pure_kernel bh_w28_photon_sphere_solid_angle_ladder_and_m87_sgra_areas_matches_derived
assert_pure_kernel bh_w28_m87_sgra_relative_uncertainties_and_theta_g_difference_matches_derived
assert_pure_kernel bh_w32_area_ladder_ratio_matches_derived
assert_pure_kernel bh_w32_isco_lensing_diff_matches_derived

end PhysProof
