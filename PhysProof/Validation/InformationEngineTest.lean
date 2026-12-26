import PhysProof.Validation.TestablePrediction
import PhysProof.Foundations.InformationThermodynamics.CanonicalFeedback

/-! Information Engines — Maxwell's Demon & Szilard's Bound — The Szilard 1929 / Sagawa-Ueda 2010 work ceiling of ln 2 per bit, in units of kT, applied to a finite binary feedback engine; no engine measurement is recorded. -/

set_option linter.style.longLine false

namespace PhysProof

def szilard_theoretical_ceiling : TheoryValue where
  quantityName := "Szilard 1929 engine ceiling ln 2 ≈ 0.693 (W/kT max per bit)"
  source := "Szilard, Z. Phys. 53, 840 (1929); Sagawa-Ueda PRL 104, 090602 (2010)"
  doi := "10.1007/BF01341281"
  year := 1929
  value := 693 / 1000
  uncertainty := 1 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem szilard_theoretical_ceiling_value :
    (szilard_theoretical_ceiling.value : ℝ) = 693 / 1000 := by
  simp [szilard_theoretical_ceiling]

theorem szilard_theoretical_ceiling_positive :
    (0 : ℝ) < (szilard_theoretical_ceiling.value : ℝ) := by
  simp [szilard_theoretical_ceiling]

theorem szilard_theoretical_ceiling_band :
    szilard_theoretical_ceiling.interval ⊆ Set.Icc (692 / 1000 : ℝ) (694 / 1000) := by
  rw [TheoryValue.interval_subset_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [szilard_theoretical_ceiling] <;> norm_num

theorem szilard_ceiling_in_ln2_band :
    Real.log 2 ∈ Set.Icc (692 / 1000 : ℝ) (694 / 1000) := by
  rw [Set.mem_Icc]
  exact ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩

theorem szilard_ceiling_matches_derived :
    Real.log 2 ∈ Set.Icc (692 / 1000 : ℝ) (694 / 1000) ∧
      szilard_theoretical_ceiling.interval ⊆ Set.Icc (692 / 1000 : ℝ) (694 / 1000) :=
  ⟨szilard_ceiling_in_ln2_band, szilard_theoretical_ceiling_band⟩

end PhysProof

namespace PhysProof

open CanonicalFeedback InformationTheory

theorem canonical_binary_work_below_recorded_szilard_upper
    {X : Type*} [Fintype X] [Nonempty X] (β : ℝ) (hβ : 0 < β)
    (E₀ : X → ℝ) (K : X → FinDist Bool) (f : Bool → X ≃ X) :
    β * -meanWork (joint β E₀ K) E₀ (fun _ => E₀) f ≤
      (szilard_theoretical_ceiling.value : ℝ) +
        (szilard_theoretical_ceiling.uncertainty : ℝ) := by
  have hw := (le_div_iff₀ hβ).mp (cyclic_binary_work_bound β hβ E₀ K f)
  have hl := szilard_ceiling_in_ln2_band.2
  simp only [szilard_theoretical_ceiling]
  norm_num at *
  nlinarith

theorem canonical_binary_extraction_in_information_engine_band
    {X : Type*} [Fintype X] [Nonempty X] (β : ℝ) (hβ : 0 < β)
    (E₀ : X → ℝ) (K : X → FinDist Bool) (f : Bool → X ≃ X)
    (hextract : 0 ≤ -meanWork (joint β E₀ K) E₀ (fun _ => E₀) f) :
    β * -meanWork (joint β E₀ K) E₀ (fun _ => E₀) f ∈ Set.Icc (0 : ℝ) (7 / 10) := by
  refine ⟨mul_nonneg hβ.le hextract, ?_⟩
  have h := canonical_binary_work_below_recorded_szilard_upper β hβ E₀ K f
  norm_num [szilard_theoretical_ceiling] at h
  linarith

theorem canonical_binary_engine_witness_matches_derived :
    -meanWork (joint 1 binaryEnergy revealChannel) binaryEnergy
      (fun _ => binaryEnergy) binaryFeedback = Real.log 3 / 4 ∧
    0 < -meanWork (joint 1 binaryEnergy revealChannel) binaryEnergy
      (fun _ => binaryEnergy) binaryFeedback ∧
    -meanWork (joint 1 binaryEnergy revealChannel) binaryEnergy
      (fun _ => binaryEnergy) binaryFeedback ≤ Real.log 2 ∧
    -meanWork (joint 1 binaryEnergy revealChannel) binaryEnergy
      (fun _ => binaryEnergy) binaryFeedback ∈ Set.Icc (0 : ℝ) (7 / 10) := by
  have hpos := binary_engine_positive.1
  have hbound := cyclic_binary_work_bound 1 (by norm_num) binaryEnergy revealChannel binaryFeedback
  have hband := canonical_binary_extraction_in_information_engine_band
    1 (by norm_num) binaryEnergy revealChannel binaryFeedback (le_of_lt hpos)
  rw [one_mul] at hband
  refine ⟨?_, hpos, by simpa using hbound, hband⟩
  rw [binary_meanWork]
  ring

theorem szilard_ceiling_interval_contains_log_two_matches_derived :
    Real.log 2 ∈ szilard_theoretical_ceiling.interval := by
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  simp only [TheoryValue.interval, szilard_theoretical_ceiling, Set.mem_Icc]
  constructor <;> linarith

noncomputable def szilardHeadroom (w : ℝ) : ℝ :=
  Real.log 2 - w

theorem info_engine_dissipated_work_headroom_matches_derived :
    (∀ w : ℝ, w + szilardHeadroom w = Real.log 2) ∧
    szilard_theoretical_ceiling.interval ⊆ Set.Icc (692 / 1000 : ℝ) (694 / 1000) := by
  refine ⟨?_, szilard_theoretical_ceiling_band⟩
  intro w; unfold szilardHeadroom; ring

theorem canonical_binary_engine_numerical_bracket_matches_derived :
    -meanWork (joint 1 binaryEnergy revealChannel) binaryEnergy
      (fun _ => binaryEnergy) binaryFeedback ∈
      Set.Icc (273 / 1000 : ℝ) (276 / 1000) := by
  have hw := canonical_binary_engine_witness_matches_derived.1
  have h98 : Real.log (9 / 8) = 2 * Real.log 3 - 3 * Real.log 2 := by
    rw [show (9 : ℝ) / 8 = 3 ^ 2 / 2 ^ 3 by norm_num,
        Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  have h98_hi : Real.log (9 / 8) ≤ 1 / 8 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 9 / 8 by norm_num)
    linarith
  have h98_lo : (1 / 9 : ℝ) ≤ Real.log (9 / 8) := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 / 9 by norm_num)
    have hinv : Real.log (8 / 9) = -Real.log (9 / 8) := by
      rw [show (8 : ℝ) / 9 = ((9 : ℝ) / 8)⁻¹ by norm_num, Real.log_inv]
    linarith
  have h2_lo := Real.log_two_gt_d9
  have h2_hi := Real.log_two_lt_d9
  have hbracket : Real.log 3 / 4 ∈ Set.Icc (273 / 1000 : ℝ) (276 / 1000) := by
    simp only [Set.mem_Icc]
    constructor <;> linarith
  rw [hw]
  exact hbracket

noncomputable def info_w16_szilardUtilizationFraction (w : ℝ) : ℝ :=
  w / Real.log 2

noncomputable def info_w16_dissipatedHeadroomFraction (w : ℝ) : ℝ :=
  szilardHeadroom w / Real.log 2

theorem info_w16_szilard_utilization_partition_and_canonical_headroom_matches_derived :
    (∀ w : ℝ,
      info_w16_szilardUtilizationFraction w + info_w16_dissipatedHeadroomFraction w = 1) ∧
    szilardHeadroom
      (-meanWork (joint 1 binaryEnergy revealChannel) binaryEnergy
        (fun _ => binaryEnergy) binaryFeedback) =
      Real.log 2 - Real.log 3 / 4 ∧
    szilardHeadroom
      (-meanWork (joint 1 binaryEnergy revealChannel) binaryEnergy
        (fun _ => binaryEnergy) binaryFeedback) ∈
      Set.Icc (417 / 1000 : ℝ) (421 / 1000) ∧
    info_w16_szilardUtilizationFraction
      (-meanWork (joint 1 binaryEnergy revealChannel) binaryEnergy
        (fun _ => binaryEnergy) binaryFeedback) ∈
      Set.Icc (393 / 1000 : ℝ) (399 / 1000) ∧
    szilard_theoretical_ceiling.interval ⊆ Set.Icc (692 / 1000 : ℝ) (694 / 1000) := by
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  have hln2_pos : (0 : ℝ) < Real.log 2 := by linarith
  have hln2_ne : Real.log 2 ≠ 0 := ne_of_gt hln2_pos
  have hw_eq := canonical_binary_engine_witness_matches_derived.1
  have hw_br := canonical_binary_engine_numerical_bracket_matches_derived
  rw [Set.mem_Icc] at hw_br
  refine ⟨?_, ?_, ?_, ?_, szilard_theoretical_ceiling_band⟩
  · intro w
    unfold info_w16_szilardUtilizationFraction info_w16_dissipatedHeadroomFraction szilardHeadroom
    rw [← add_div, add_sub_cancel, div_self hln2_ne]
  · unfold szilardHeadroom
    rw [hw_eq]
  · unfold szilardHeadroom
    rw [Set.mem_Icc]
    constructor <;> linarith [hl, hu, hw_br.1, hw_br.2]
  · unfold info_w16_szilardUtilizationFraction
    rw [Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hln2_pos]; linarith [hu, hw_br.1]
    · rw [div_le_iff₀ hln2_pos]; linarith [hl, hw_br.2]

theorem info_w20_utilization_linearity_matches_derived :
    ∀ w₁ w₂ : ℝ,
      info_w16_szilardUtilizationFraction w₁ - info_w16_szilardUtilizationFraction w₂ =
        (w₁ - w₂) / Real.log 2 ∧
      info_w16_dissipatedHeadroomFraction w₁ - info_w16_dissipatedHeadroomFraction w₂ =
        (w₂ - w₁) / Real.log 2 := by
  intro w₁ w₂
  unfold info_w16_szilardUtilizationFraction info_w16_dissipatedHeadroomFraction szilardHeadroom
  constructor <;> ring

theorem info_w20_canonical_dissipated_fraction_and_multi_cycle_headroom_matches_derived :
    (∀ n w : ℝ, n * Real.log 2 - n * w = n * szilardHeadroom w) ∧
    info_w16_szilardUtilizationFraction (Real.log 2) = 1 ∧
    info_w16_dissipatedHeadroomFraction (Real.log 2) = 0 ∧
    info_w16_dissipatedHeadroomFraction
      (-meanWork (joint 1 binaryEnergy revealChannel) binaryEnergy
        (fun _ => binaryEnergy) binaryFeedback) ∈
      Set.Icc (601 / 1000 : ℝ) (607 / 1000) ∧
    (∀ c ∈ szilard_theoretical_ceiling.interval,
      info_w16_szilardUtilizationFraction c ∈ Set.Icc (998 / 1000 : ℝ) (1002 / 1000)) ∧
    szilard_theoretical_ceiling.interval ⊆ Set.Icc (692 / 1000 : ℝ) (694 / 1000) := by
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  have hln2_pos : (0 : ℝ) < Real.log 2 := by linarith
  have hln2_ne : Real.log 2 ≠ 0 := ne_of_gt hln2_pos
  have hpart := info_w16_szilard_utilization_partition_and_canonical_headroom_matches_derived
  have hutil_part := hpart.1
    (-meanWork (joint 1 binaryEnergy revealChannel) binaryEnergy
      (fun _ => binaryEnergy) binaryFeedback)
  have hutil_br := hpart.2.2.2.1
  rw [Set.mem_Icc] at hutil_br
  refine ⟨?_, ?_, ?_, ?_, ?_, szilard_theoretical_ceiling_band⟩
  · intro n w; unfold szilardHeadroom; ring
  · unfold info_w16_szilardUtilizationFraction; exact div_self hln2_ne
  · unfold info_w16_dissipatedHeadroomFraction szilardHeadroom; simp
  · rw [Set.mem_Icc]
    constructor <;> linarith [hutil_part, hutil_br.1, hutil_br.2]
  · intro c hc
    simp only [TheoryValue.interval, szilard_theoretical_ceiling,
      info_w16_szilardUtilizationFraction, Set.mem_Icc] at hc ⊢
    push_cast at hc
    constructor
    · rw [le_div_iff₀ hln2_pos]; linarith [hu, hc.1]
    · rw [div_le_iff₀ hln2_pos]; linarith [hl, hc.2]

theorem info_w24_dissipated_fraction_complement_matches_derived :
    ∀ w : ℝ,
      info_w16_dissipatedHeadroomFraction w = 1 - info_w16_szilardUtilizationFraction w ∧
      info_w16_dissipatedHeadroomFraction w - info_w16_szilardUtilizationFraction w =
        1 - (2 * w) / Real.log 2 := by
  have hpart := info_w16_szilard_utilization_partition_and_canonical_headroom_matches_derived.1
  intro w
  have hp := hpart w
  refine ⟨by linarith, ?_⟩
  have hd : info_w16_dissipatedHeadroomFraction w - info_w16_szilardUtilizationFraction w =
      1 - 2 * info_w16_szilardUtilizationFraction w := by linarith
  rw [hd]
  unfold info_w16_szilardUtilizationFraction
  ring

theorem info_w24_ceiling_gap_matches_derived :
    (∀ w c : ℝ, (c - w) - szilardHeadroom w = c - Real.log 2) ∧
    (∀ c ∈ szilard_theoretical_ceiling.interval,
      szilardHeadroom c ∈ Set.Icc (-9 / 10000 : ℝ) (12 / 10000)) ∧
    szilard_theoretical_ceiling.interval ⊆ Set.Icc (692 / 1000 : ℝ) (694 / 1000) := by
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  refine ⟨?_, ?_, szilard_theoretical_ceiling_band⟩
  · intro w c; unfold szilardHeadroom; ring
  · intro c hc
    simp only [TheoryValue.interval, szilard_theoretical_ceiling, szilardHeadroom,
      Set.mem_Icc] at hc ⊢
    push_cast at hc
    constructor <;> linarith [hl, hu, hc.1, hc.2]

theorem info_w28_dissipated_work_difference_matches_derived :
    ∀ w₁ w₂ : ℝ,
      szilardHeadroom w₁ - szilardHeadroom w₂ = w₂ - w₁ ∧
      info_w16_dissipatedHeadroomFraction w₁ - info_w16_dissipatedHeadroomFraction w₂ =
        info_w16_szilardUtilizationFraction w₂ - info_w16_szilardUtilizationFraction w₁ := by
  intro w₁ w₂
  unfold info_w16_dissipatedHeadroomFraction info_w16_szilardUtilizationFraction szilardHeadroom
  exact ⟨by ring, by ring⟩

theorem info_w28_canonical_utilization_bracket_and_weighted_headroom_matches_derived :
    (∀ a b w₁ w₂ : ℝ, a + b = 1 →
      szilardHeadroom (a * w₁ + b * w₂) = a * szilardHeadroom w₁ + b * szilardHeadroom w₂) ∧
    info_w16_szilardUtilizationFraction
      (-meanWork (joint 1 binaryEnergy revealChannel) binaryEnergy
        (fun _ => binaryEnergy) binaryFeedback) ∈
      Set.Icc (393 / 1000 : ℝ) (399 / 1000) ∧
    szilard_theoretical_ceiling.interval ⊆ Set.Icc (692 / 1000 : ℝ) (694 / 1000) := by
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  have hpos : (0 : ℝ) < Real.log 2 := by linarith
  have hw_br := canonical_binary_engine_numerical_bracket_matches_derived
  rw [Set.mem_Icc] at hw_br
  refine ⟨?_, ?_, szilard_theoretical_ceiling_band⟩
  · intro a b w₁ w₂ hab
    unfold szilardHeadroom
    linear_combination -Real.log 2 * hab
  · unfold info_w16_szilardUtilizationFraction
    rw [Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hpos]; linarith [hu, hw_br.1]
    · rw [div_le_iff₀ hpos]; linarith [hl, hw_br.2]

theorem info_w32_dissipated_excess_matches_derived :
    (∀ w : ℝ,
      info_w16_dissipatedHeadroomFraction w - info_w16_szilardUtilizationFraction w =
        1 - 2 * info_w16_szilardUtilizationFraction w) ∧
    (info_w16_dissipatedHeadroomFraction
        (-meanWork (joint 1 binaryEnergy revealChannel) binaryEnergy
          (fun _ => binaryEnergy) binaryFeedback) -
      info_w16_szilardUtilizationFraction
        (-meanWork (joint 1 binaryEnergy revealChannel) binaryEnergy
          (fun _ => binaryEnergy) binaryFeedback)) ∈
      Set.Icc (202 / 1000 : ℝ) (214 / 1000) ∧
    szilard_theoretical_ceiling.interval ⊆ Set.Icc (692 / 1000 : ℝ) (694 / 1000) := by
  have hl := Real.log_two_gt_d9
  have hpos : (0 : ℝ) < Real.log 2 := by linarith
  have hne : (Real.log 2 : ℝ) ≠ 0 := ne_of_gt hpos
  have hId : ∀ w : ℝ,
      info_w16_dissipatedHeadroomFraction w - info_w16_szilardUtilizationFraction w =
        1 - 2 * info_w16_szilardUtilizationFraction w := by
    intro w
    unfold info_w16_dissipatedHeadroomFraction info_w16_szilardUtilizationFraction szilardHeadroom
    field_simp [hne]
    ring
  have hutil := info_w28_canonical_utilization_bracket_and_weighted_headroom_matches_derived.2.1
  rw [Set.mem_Icc] at hutil
  refine ⟨hId, ?_, szilard_theoretical_ceiling_band⟩
  rw [hId, Set.mem_Icc]
  constructor <;> linarith [hutil.1, hutil.2]

theorem info_w32_headroom_reflect_matches_derived :
    (∀ w : ℝ, szilardHeadroom (szilardHeadroom w) = w) ∧
    (∀ w₁ w₂ : ℝ,
      (szilardHeadroom w₁ + szilardHeadroom w₂) / 2 = szilardHeadroom ((w₁ + w₂) / 2)) ∧
    szilard_theoretical_ceiling.interval ⊆ Set.Icc (692 / 1000 : ℝ) (694 / 1000) := by
  exact ⟨fun w => by unfold szilardHeadroom; ring,
    fun w₁ w₂ => by unfold szilardHeadroom; ring, szilard_theoretical_ceiling_band⟩

assert_pure_kernel szilard_ceiling_matches_derived
assert_pure_kernel canonical_binary_work_below_recorded_szilard_upper
assert_pure_kernel canonical_binary_extraction_in_information_engine_band
assert_pure_kernel canonical_binary_engine_witness_matches_derived
assert_pure_kernel szilard_ceiling_interval_contains_log_two_matches_derived
assert_pure_kernel info_engine_dissipated_work_headroom_matches_derived
assert_pure_kernel canonical_binary_engine_numerical_bracket_matches_derived
assert_pure_kernel info_w16_szilard_utilization_partition_and_canonical_headroom_matches_derived
assert_pure_kernel info_w20_utilization_linearity_matches_derived
assert_pure_kernel info_w20_canonical_dissipated_fraction_and_multi_cycle_headroom_matches_derived
assert_pure_kernel info_w24_dissipated_fraction_complement_matches_derived
assert_pure_kernel info_w24_ceiling_gap_matches_derived
assert_pure_kernel info_w28_dissipated_work_difference_matches_derived
assert_pure_kernel info_w28_canonical_utilization_bracket_and_weighted_headroom_matches_derived
assert_pure_kernel info_w32_dissipated_excess_matches_derived
assert_pure_kernel info_w32_headroom_reflect_matches_derived

end PhysProof
