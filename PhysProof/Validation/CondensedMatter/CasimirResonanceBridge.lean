import PhysProof.Physics.CondensedMatter.TorsionalResonance
import PhysProof.Validation.CondensedMatter.CasimirQHETest

/-! Casimir gradient readout and approximation bounds — The Decca 2003 primary source Eq.2 is a small-amplitude, high-Q force-gradient readout. -/

set_option linter.style.longLine false
noncomputable section
namespace PhysProof.CasimirResonanceBridge
open TorsionalResonance

theorem frequency_error_to_gradient (I k b g wm δ : ℝ)
    (hI : 0 < I) (hb : b ≠ 0) (hK : 0 ≤ stiffness k b g) (hδ : 0 ≤ δ)
    (herr : |wm-frequency I (stiffness k b g)| ≤ δ) :
    |inferredGradient I k b wm-g| ≤
      (I/b^2)*δ*(2*frequency I (stiffness k b g)+δ) := by
  let w := frequency I (stiffness k b g)
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  have hc : 0 ≤ I/b^2 := div_nonneg (le_of_lt hI) (sq_nonneg b)
  have he : inferredGradient I k b wm-g = -(I/b^2)*(wm-w)*(wm+w) := by
    have hg := gradient_recovered I k b g hI hb hK
    calc
      inferredGradient I k b wm-g = inferredGradient I k b wm-inferredGradient I k b w := by rw [hg]
      _ = -(I/b^2)*(wm-w)*(wm+w) := by unfold inferredGradient; ring
  have hs : |wm+w| ≤ δ+2*w := by
    calc
      |wm+w| = |(wm-w)+2*w| := by ring_nf
      _ ≤ |wm-w|+|2*w| := abs_add_le _ _
      _ ≤ δ+2*w := by rw [abs_of_nonneg (by positivity : 0 ≤ 2*w)]; linarith
  rw [he, abs_mul, abs_mul, abs_neg, abs_of_nonneg hc]
  calc
    I/b^2 * |wm-w| * |wm+w| ≤ I/b^2*δ*(δ+2*w) :=
      mul_le_mul (mul_le_mul_of_nonneg_left herr hc) hs (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem first_order_readout_error (I k b g : ℝ) (hI : 0 < I) (hk : 0 < k)
    (hK : 0 ≤ stiffness k b g) (hε : 0 ≤ perturbation k b g)
    (hε1 : perturbation k b g ≤ 1) :
    frequency I k*(perturbation k b g)^2/8 ≤
        frequency I k*(1-perturbation k b g/2)-frequency I (stiffness k b g) ∧
      frequency I k*(1-perturbation k b g/2)-frequency I (stiffness k b g) ≤
        frequency I k*(perturbation k b g)^2/2 := by
  have hw : 0 < frequency I k := Real.sqrt_pos.mpr (div_pos hk hI)
  have he := frequency_ratio I k b g hI hk hK
  have he' := (div_eq_iff (ne_of_gt hw)).mp he
  have h := sqrt_remainder_bounds (perturbation k b g) hε hε1
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h.1 (le_of_lt hw),
    mul_le_mul_of_nonneg_left h.2 (le_of_lt hw)]

theorem force_interval_unidentifiable :
    (∀ x : ℝ, torque 4 1 0 (affineForce (-1) 3) x =
      torque 4 1 0 (affineForce (-2) 3) x) ∧
    frequency 1 (stiffness 4 1 3) = 1 ∧
    affineForce (-1) 3 0 / (-1) ∈ Set.Icc (99/100 : ℝ) (101/100) ∧
    affineForce (-2) 3 0 / (-1) ∉ Set.Icc (99/100 : ℝ) (101/100) := by
  refine ⟨?_, populated_stable_control.2.1, ?_, ?_⟩
  · intro x; rw [affine_torque, affine_torque]
  · norm_num [affineForce, Set.mem_Icc]
  · norm_num [affineForce, Set.mem_Icc]

theorem frequency_error_example :
    |inferredGradient 1 4 1 (11/10)-3| = (21/100 : ℝ) ∧
    (1 : ℝ)/(1 : ℝ)^2*(1/10)*(2*frequency 1 (stiffness 4 1 3)+1/10) = 21/100 := by
  norm_num [inferredGradient, frequency, stiffness]

example : ∀ t, OscillatorAt 1 (stiffness 4 1 3) (mode 1 1) (modeVelocity 1 1) t :=
  populated_stable_control.2.2

theorem casimir_resonance_gradient_matches_derived (I k b g wm δ : ℝ)
    (hI : 0 < I) (hb : b ≠ 0) (hK : 0 ≤ stiffness k b g) (hδ : 0 ≤ δ)
    (herr : |wm - frequency I (stiffness k b g)| ≤ δ) :
    |inferredGradient I k b wm - g| ≤
      (I / b ^ 2) * δ * (2 * frequency I (stiffness k b g) + δ) :=
  frequency_error_to_gradient I k b g wm δ hI hb hK hδ herr

theorem casimir_first_order_shift_matches_derived (I k b g : ℝ)
    (hI : 0 < I) (hk : 0 < k) (hK : 0 ≤ stiffness k b g)
    (hε : 0 ≤ perturbation k b g) (hε1 : perturbation k b g ≤ 1) :
    frequency I (stiffness k b g) ∈
      Set.Icc (frequency I k * (1 - perturbation k b g / 2 - (perturbation k b g) ^ 2 / 2))
        (frequency I k * (1 - perturbation k b g / 2 - (perturbation k b g) ^ 2 / 8)) := by
  have h := first_order_readout_error I k b g hI hk hK hε hε1
  constructor <;> linarith [h.1, h.2]

theorem cas_res_w6_gradient_enclosure_interval_matches_derived (I k b g wm δ : ℝ)
    (hI : 0 < I) (hb : b ≠ 0) (hK : 0 ≤ stiffness k b g) (hδ : 0 ≤ δ)
    (herr : |wm - frequency I (stiffness k b g)| ≤ δ) :
    g ∈ Set.Icc
      (inferredGradient I k b wm - (I / b ^ 2) * δ * (2 * frequency I (stiffness k b g) + δ))
      (inferredGradient I k b wm + (I / b ^ 2) * δ * (2 * frequency I (stiffness k b g) + δ)) ∧
    inferredGradient 1 4 1 (11 / 10) = 279 / 100 ∧
    |inferredGradient 1 4 1 (11 / 10) - 3| =
      (1 : ℝ) / (1 : ℝ) ^ 2 * (1 / 10) * (2 * frequency 1 (stiffness 4 1 3) + 1 / 10) := by
  have hbound := abs_le.mp (frequency_error_to_gradient I k b g wm δ hI hb hK hδ herr)
  refine ⟨⟨by linarith [hbound.2], by linarith [hbound.1]⟩,
    by norm_num [inferredGradient], ?_⟩
  rw [frequency_error_example.1, frequency_error_example.2]

theorem cas_res_w6_perturbation_recovery_matches_derived :
    inferredGradient 1 4 1 (frequency 1 (stiffness 4 1 3)) = 3 ∧
    frequency 1 4 * (1 - perturbation 4 1 3 / 2) - frequency 1 (stiffness 4 1 3) = 1 / 4 ∧
    (frequency 1 4 * (1 - perturbation 4 1 3 / 2) - frequency 1 (stiffness 4 1 3)) ∈
      Set.Icc (frequency 1 4 * (perturbation 4 1 3) ^ 2 / 8)
        (frequency 1 4 * (perturbation 4 1 3) ^ 2 / 2) := by
  have hrec := gradient_recovered 1 4 1 3 (by norm_num) (by norm_num)
    (by norm_num [stiffness])
  have herr := first_order_readout_error 1 4 1 3 (by norm_num) (by norm_num)
    (by norm_num [stiffness]) (by norm_num [perturbation]) (by norm_num [perturbation])
  refine ⟨hrec, ?_, ⟨herr.1, herr.2⟩⟩
  norm_num [frequency, stiffness, perturbation]

theorem cas_res_w1_exact_remainder_and_large_shift_matches_derived :
    frequency 1 (stiffness 4 1 3) / frequency 1 4 = 1 / 2 ∧
    1 - perturbation 4 1 3 / 2 -
      frequency 1 (stiffness 4 1 3) / frequency 1 4 = 1 / 8 ∧
    (perturbation 4 1 3) ^ 2 /
      (2 * (1 + Real.sqrt (1 - perturbation 4 1 3)) ^ 2) = 1 / 8 ∧
    (1 / 8 : ℝ) ∈ Set.Icc ((perturbation 4 1 3) ^ 2 / 8) ((perturbation 4 1 3) ^ 2 / 2) := by
  norm_num [frequency, stiffness, perturbation, Set.mem_Icc]

theorem cas_res_w1_affine_offset_invariance_matches_derived (x : ℝ) :
    torque 4 1 0 (affineForce (-1) 3) x = -stiffness 4 1 3 * x ∧
    torque 4 1 0 (affineForce (-2) 3) x = torque 4 1 0 (affineForce (-1) 3) x ∧
    inferredGradient 1 4 1 (frequency 1 (stiffness 4 1 3)) = 3 ∧
    affineForce (-1) 3 0 / (-1) ∈ casimir_force_decca.interval ∧
    affineForce (-2) 3 0 / (-1) ∉ casimir_force_decca.interval := by
  refine ⟨affine_torque 4 1 0 (-1) 3 x,
    (force_interval_unidentifiable.1 x).symm,
    cas_res_w6_perturbation_recovery_matches_derived.1, ?_, ?_⟩
  · norm_num [affineForce, Measurement.interval, casimir_force_decca]
  · norm_num [affineForce, Measurement.interval, casimir_force_decca]

theorem cas_res_s991_opposite_frequency_error_asymmetry_matches_derived :
    (∀ I k b g δ : ℝ, 0 < I → b ≠ 0 → 0 ≤ stiffness k b g →
      let w := frequency I (stiffness k b g)
      (inferredGradient I k b (w + δ) + inferredGradient I k b (w - δ)) / 2 =
        g - (I / b ^ 2) * δ ^ 2 ∧
      inferredGradient I k b (w - δ) - inferredGradient I k b (w + δ) =
        4 * (I / b ^ 2) * w * δ) ∧
    inferredGradient 1 4 1 (frequency 1 (stiffness 4 1 3) + (-1 / 10)) = (319 / 100 : ℝ) ∧
    inferredGradient 1 4 1 (frequency 1 (stiffness 4 1 3) - (-1 / 10)) = (279 / 100 : ℝ) ∧
    inferredGradient 1 4 1 (frequency 1 (stiffness 4 1 3) + (-1 / 10)) ∈
      Set.Icc (279 / 100 : ℝ) (321 / 100) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro I k b g δ hI hb hK
    dsimp only
    have hg := gradient_recovered I k b g hI hb hK
    constructor
    · calc
        (inferredGradient I k b (frequency I (stiffness k b g) + δ) +
          inferredGradient I k b (frequency I (stiffness k b g) - δ)) / 2
            = inferredGradient I k b (frequency I (stiffness k b g)) -
              (I / b ^ 2) * δ ^ 2 := by
          unfold inferredGradient
          ring
        _ = g - (I / b ^ 2) * δ ^ 2 := by rw [hg]
    · unfold inferredGradient
      ring
  · have h1 : frequency 1 (stiffness 4 1 3) = 1 := by
      norm_num [frequency, stiffness]
    rw [h1, inferredGradient]
    norm_num
  · have h1 : frequency 1 (stiffness 4 1 3) = 1 := by
      norm_num [frequency, stiffness]
    rw [h1, inferredGradient]
    norm_num
  · have h1 : frequency 1 (stiffness 4 1 3) = 1 := by
      norm_num [frequency, stiffness]
    rw [h1, inferredGradient]
    constructor <;> norm_num

theorem cas_res_s991_small_perturbation_tight_enclosure_matches_derived :
    perturbation 100 1 19 = (19 / 100 : ℝ) ∧
    frequency 1 (stiffness 100 1 19) = 9 ∧
    inferredGradient 1 100 1 (frequency 1 (stiffness 100 1 19)) = 19 ∧
    frequency 1 (stiffness 100 1 19) ∈ Set.Icc (17739 / 2000 : ℝ) (72039 / 8000) ∧
    frequency 1 (stiffness 100 1 19) / 9 ∈ casimir_force_decca.interval := by
  have hp : perturbation 100 1 19 = (19 / 100 : ℝ) := by norm_num [perturbation]
  have hf : frequency 1 (stiffness 100 1 19) = 9 := by norm_num [frequency, stiffness]
  refine ⟨hp, hf, ?_, ?_, ?_⟩
  · rw [hf]
    norm_num [inferredGradient]
  · have herr := casimir_first_order_shift_matches_derived 1 100 1 19
      (by norm_num) (by norm_num) (by norm_num [stiffness])
      (by norm_num [perturbation]) (by norm_num [perturbation])
    have hf0 : frequency 1 100 = 10 := by norm_num [frequency]
    rw [hf0, hp] at herr
    exact ⟨by linarith [herr.1], by linarith [herr.2]⟩
  · rw [hf]
    exact ⟨by norm_num [Measurement.interval, casimir_force_decca],
           by norm_num [Measurement.interval, casimir_force_decca]⟩

theorem cas_res_s995_inferred_gradient_stiffness_reconstruction_matches_derived :
    (∀ I k b wm : ℝ, b ≠ 0 →
      stiffness k b (inferredGradient I k b wm) = I * wm ^ 2 ∧
      k - stiffness k b (inferredGradient I k b wm) =
        b ^ 2 * inferredGradient I k b wm) ∧
    stiffness 4 1 (inferredGradient 1 4 1 (11 / 10)) = 121 / 100 ∧
    stiffness 4 1 (inferredGradient 1 4 1 (11 / 10)) / stiffness 4 1 3 ∈
      Set.Icc (6 / 5 : ℝ) (5 / 4) ∧
    casimir_force_decca.consistentWith (Set.Icc (99 / 100 : ℝ) (101 / 100)) := by
  refine ⟨?_, by norm_num [stiffness, inferredGradient],
    by norm_num [stiffness, inferredGradient, Set.mem_Icc], casimir_matches_qft⟩
  intro I k b wm hb
  unfold stiffness inferredGradient
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  constructor <;> field_simp [hb2] <;> ring

theorem cas_res_s995_two_point_gradient_secant_in_frequency_matches_derived :
    (∀ I k b w₁ w₂ : ℝ, w₁ ≠ w₂ →
      (inferredGradient I k b w₁ - inferredGradient I k b w₂) / (w₁ - w₂) =
        -(I / b ^ 2) * (w₁ + w₂) ∧
      inferredGradient I k b w₁ - inferredGradient I k b w₂ =
        -(I / b ^ 2) * (w₁ ^ 2 - w₂ ^ 2)) ∧
    (inferredGradient 1 4 1 (11 / 10) - inferredGradient 1 4 1 1) / (11 / 10 - 1) =
      -21 / 10 ∧
    (inferredGradient 1 4 1 (11 / 10) - inferredGradient 1 4 1 1) / (11 / 10 - 1) ∈
      Set.Icc (-11 / 5 : ℝ) (-2) ∧
    inferredGradient 1 4 1 1 / 3 ∈ casimir_force_decca.interval := by
  refine ⟨?_, by norm_num [inferredGradient],
    by norm_num [inferredGradient, Set.mem_Icc],
    by norm_num [inferredGradient, Measurement.interval, casimir_force_decca, Set.mem_Icc]⟩
  intro I k b w₁ w₂ hw
  have hsub : w₁ - w₂ ≠ 0 := sub_ne_zero.mpr hw
  unfold inferredGradient
  refine ⟨?_, by ring⟩
  field_simp [hsub]
  ring

theorem cas_res_s999_perturbation_stiffness_partition_and_pull_in_matches_derived :
    (∀ k b g : ℝ, k ≠ 0 →
      stiffness k b g / k + perturbation k b g = 1 ∧
      stiffness k b g = k * (1 - perturbation k b g)) ∧
    (∀ k b : ℝ, b ≠ 0 → stiffness k b (k / b ^ 2) = 0) ∧
    perturbation 4 1 3 = 3 / 4 ∧
    perturbation 4 1 3 ∈ Set.Icc (7 / 10 : ℝ) (4 / 5) ∧
    casimir_force_decca.consistentWith (Set.Icc (99 / 100 : ℝ) (101 / 100)) := by
  refine ⟨?_, ?_, by norm_num [perturbation],
    by norm_num [perturbation, Set.mem_Icc], casimir_matches_qft⟩
  · intro k b g hk
    unfold stiffness perturbation
    refine ⟨by field_simp [hk]; ring, by field_simp [hk]⟩
  · intro k b hb
    unfold stiffness
    have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
    field_simp [hb2]
    ring

theorem cas_res_s999_symmetric_frequency_bracket_average_and_defect_matches_derived :
    (∀ I k b w δ : ℝ,
      (inferredGradient I k b (w + δ) + inferredGradient I k b (w - δ)) / 2 -
        inferredGradient I k b w = -(I / b ^ 2) * δ ^ 2 ∧
      inferredGradient I k b (w + δ) - inferredGradient I k b (w - δ) =
        -4 * (I / b ^ 2) * w * δ) ∧
    (inferredGradient 1 4 1 (1 + 1 / 10) + inferredGradient 1 4 1 (1 - 1 / 10)) / 2 =
      299 / 100 ∧
    ((inferredGradient 1 4 1 (1 + 1 / 10) + inferredGradient 1 4 1 (1 - 1 / 10)) / 2) / 3 ∈
      Set.Icc (99 / 100 : ℝ) (101 / 100) ∧
    casimir_force_decca.consistentWith (Set.Icc (99 / 100 : ℝ) (101 / 100)) := by
  refine ⟨?_, by norm_num [inferredGradient],
    by norm_num [inferredGradient, Set.mem_Icc], casimir_matches_qft⟩
  intro I k b w δ
  unfold inferredGradient
  exact ⟨by ring, by ring⟩

theorem cas_res_s1003_dyadic_frequency_gradient_shift_and_zero_mode_matches_derived :
    (∀ I k b w : ℝ,
      inferredGradient I k b w - inferredGradient I k b (2 * w) =
        3 * (I / b ^ 2) * w ^ 2 ∧
      inferredGradient I k b 0 = k / b ^ 2) ∧
    inferredGradient 1 4 1 (1 / 2) = 15 / 4 ∧
    inferredGradient 1 4 1 (1 / 2) ∈ Set.Icc (7 / 2 : ℝ) 4 ∧
    casimir_force_decca.consistentWith (Set.Icc (99 / 100 : ℝ) (101 / 100)) := by
  refine ⟨?_, by norm_num [inferredGradient],
    by norm_num [inferredGradient, Set.mem_Icc], casimir_matches_qft⟩
  intro I k b w
  unfold inferredGradient
  exact ⟨by ring, by ring⟩

theorem cas_res_s1003_perturbation_additivity_and_stiffness_average_matches_derived :
    (∀ k b g₁ g₂ : ℝ,
      perturbation k b (g₁ + g₂) = perturbation k b g₁ + perturbation k b g₂ ∧
      (stiffness k b g₁ + stiffness k b g₂) / 2 = stiffness k b ((g₁ + g₂) / 2)) ∧
    stiffness 4 1 2 / stiffness 4 1 3 = 2 ∧
    (perturbation 4 1 2 + perturbation 4 1 3) / 2 = 5 / 8 ∧
    (perturbation 4 1 2 + perturbation 4 1 3) / 2 ∈ Set.Icc (3 / 5 : ℝ) (2 / 3) := by
  refine ⟨?_, by norm_num [stiffness],
    by norm_num [perturbation], by norm_num [perturbation, Set.mem_Icc]⟩
  intro k b g₁ g₂
  unfold perturbation stiffness
  exact ⟨by ring, by ring⟩

theorem cas_res_s1007_triadic_frequency_gradient_shift_and_second_difference_matches_derived :
    (∀ I k b w : ℝ,
      inferredGradient I k b w - inferredGradient I k b (3 * w) =
        8 * (I / b ^ 2) * w ^ 2 ∧
      inferredGradient I k b (2 * w) - 2 * inferredGradient I k b w +
        inferredGradient I k b 0 = -2 * (I / b ^ 2) * w ^ 2) ∧
    inferredGradient 1 4 1 (1 / 3) = 35 / 9 ∧
    inferredGradient 1 4 1 (1 / 3) ∈ Set.Icc (19 / 5 : ℝ) 4 ∧
    casimir_force_decca.consistentWith (Set.Icc (99 / 100 : ℝ) (101 / 100)) := by
  refine ⟨?_, by norm_num [inferredGradient],
    by norm_num [inferredGradient, Set.mem_Icc], casimir_matches_qft⟩
  intro I k b w
  unfold inferredGradient
  exact ⟨by ring, by ring⟩

theorem cas_res_s1007_lever_dilation_perturbation_and_stiffness_cancellation_matches_derived :
    (∀ k b g : ℝ,
      perturbation k (2 * b) g = 4 * perturbation k b g ∧
      4 * stiffness k b g - stiffness k (2 * b) g = 3 * k) ∧
    stiffness 4 (1 / 2) 3 = 13 / 4 ∧
    perturbation 4 (1 / 2) 3 = 3 / 16 ∧
    stiffness 4 (1 / 2) 3 ∈ Set.Icc (16 / 5 : ℝ) (33 / 10) := by
  refine ⟨?_, by norm_num [stiffness],
    by norm_num [perturbation], by norm_num [stiffness, Set.mem_Icc]⟩
  intro k b g
  unfold perturbation stiffness
  exact ⟨by ring, by ring⟩

theorem cas_res_s1011_quartic_freq_matches_derived :
    (∀ I k b w : ℝ,
      inferredGradient I k b w - inferredGradient I k b (4 * w) =
        15 * (I / b ^ 2) * w ^ 2 ∧
      inferredGradient I k b (3 * w) - 3 * inferredGradient I k b (2 * w) +
        3 * inferredGradient I k b w - inferredGradient I k b 0 = 0) ∧
    inferredGradient 1 4 1 (1 / 4) = 63 / 16 ∧
    inferredGradient 1 4 1 (1 / 4) ∈ Set.Icc (39 / 10 : ℝ) 4 ∧
    casimir_force_decca.consistentWith (Set.Icc (99 / 100 : ℝ) (101 / 100)) := by
  refine ⟨?_, by norm_num [inferredGradient],
    by norm_num [inferredGradient, Set.mem_Icc], casimir_matches_qft⟩
  intro I k b w
  unfold inferredGradient
  exact ⟨by ring, by ring⟩

theorem cas_res_s1011_triad_lever_matches_derived :
    (∀ k b g : ℝ,
      perturbation k (3 * b) g = 9 * perturbation k b g ∧
      9 * stiffness k b g - stiffness k (3 * b) g = 8 * k) ∧
    stiffness 4 (1 / 3) 3 = 11 / 3 ∧
    perturbation 4 (1 / 3) 3 = 1 / 12 ∧
    stiffness 4 (1 / 3) 3 ∈ Set.Icc (7 / 2 : ℝ) (15 / 4) := by
  refine ⟨?_, by norm_num [stiffness],
    by norm_num [perturbation], by norm_num [stiffness, Set.mem_Icc]⟩
  intro k b g
  unfold perturbation stiffness
  exact ⟨by ring, by ring⟩

assert_pure_kernel frequency_error_to_gradient
assert_pure_kernel first_order_readout_error
assert_pure_kernel force_interval_unidentifiable
assert_pure_kernel frequency_error_example
assert_pure_kernel casimir_resonance_gradient_matches_derived
assert_pure_kernel casimir_first_order_shift_matches_derived
assert_pure_kernel cas_res_w6_gradient_enclosure_interval_matches_derived
assert_pure_kernel cas_res_w6_perturbation_recovery_matches_derived
assert_pure_kernel cas_res_w1_exact_remainder_and_large_shift_matches_derived
assert_pure_kernel cas_res_w1_affine_offset_invariance_matches_derived
assert_pure_kernel cas_res_s991_opposite_frequency_error_asymmetry_matches_derived
assert_pure_kernel cas_res_s991_small_perturbation_tight_enclosure_matches_derived
assert_pure_kernel cas_res_s995_inferred_gradient_stiffness_reconstruction_matches_derived
assert_pure_kernel cas_res_s995_two_point_gradient_secant_in_frequency_matches_derived
assert_pure_kernel cas_res_s999_perturbation_stiffness_partition_and_pull_in_matches_derived
assert_pure_kernel cas_res_s999_symmetric_frequency_bracket_average_and_defect_matches_derived
assert_pure_kernel cas_res_s1003_dyadic_frequency_gradient_shift_and_zero_mode_matches_derived
assert_pure_kernel cas_res_s1003_perturbation_additivity_and_stiffness_average_matches_derived
assert_pure_kernel cas_res_s1007_triadic_frequency_gradient_shift_and_second_difference_matches_derived
assert_pure_kernel cas_res_s1007_lever_dilation_perturbation_and_stiffness_cancellation_matches_derived
assert_pure_kernel cas_res_s1011_quartic_freq_matches_derived
assert_pure_kernel cas_res_s1011_triad_lever_matches_derived

end PhysProof.CasimirResonanceBridge
