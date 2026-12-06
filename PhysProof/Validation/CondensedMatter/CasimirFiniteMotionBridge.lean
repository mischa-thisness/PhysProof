import PhysProof.Physics.CondensedMatter.TorsionalFiniteMotion

/-! Finite-motion gradient enclosure — This bridge adds a deterministic finite-displacement observable. -/

noncomputable section
namespace PhysProof.CasimirFiniteMotionBridge
open TorsionalFiniteMotion TorsionalResonance

theorem amplitude_gradient_bound (F : ℝ → ℝ) (k b z x A C : ℝ)
    (hF : ContDiff ℝ 2 F) (hC : CurvatureBound F z (-b * x) C)
    (hb : 0 < b) (hx : x ≠ 0) (hA : |x| ≤ A) :
    |secantGradient F k b z x-deriv F z| ≤ C * b * A / 2 := by
  calc
    _ ≤ C*|b*x|/2 := secant_gradient_error_bound F k b z x C hF hC (ne_of_gt hb) hx
    _ = C*b*|x|/2 := by rw [abs_mul, abs_of_pos hb]; ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hA (mul_nonneg hC.1 hb.le)) (by norm_num)

theorem tangent_gradient_interval (F : ℝ → ℝ) (k b z x A C : ℝ)
    (hF : ContDiff ℝ 2 F) (hC : CurvatureBound F z (-b * x) C)
    (hb : 0 < b) (hx : x ≠ 0) (hA : |x| ≤ A) :
    deriv F z ∈ Set.Icc (secantGradient F k b z x-C * b * A / 2)
      (secantGradient F k b z x+C * b * A / 2) := by
  have he := abs_le.mp (amplitude_gradient_bound F k b z x A C hF hC hb hx hA)
  constructor <;> linarith

theorem positive_gradient_of_margin (F : ℝ → ℝ) (k b z x A C : ℝ)
    (hF : ContDiff ℝ 2 F) (hC : CurvatureBound F z (-b * x) C)
    (hb : 0 < b) (hx : x ≠ 0) (hA : |x| ≤ A)
    (hm : C * b * A / 2 < secantGradient F k b z x) : 0 < deriv F z := by
  have he := (tangent_gradient_interval F k b z x A C hF hC hb hx hA).1
  linarith

theorem finite_motion_populated :
    ContDiff ℝ 2 (quadraticForce 0 1 2 0) ∧
    CurvatureBound (quadraticForce 0 1 2 0) 0 (-1/10) 2 ∧
    stiffness 4 1 1 = 3 ∧
    torque 4 1 0 (quadraticForce 0 1 2 0) (1/10) = -31/100 ∧
    secantGradient (quadraticForce 0 1 2 0) 4 1 0 (1/10) = 9/10 ∧
    |secantGradient (quadraticForce 0 1 2 0) 4 1 0 (1/10)-1| = 1/10 := by
  refine ⟨quadratic_regularity _ _ _ _, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using quadratic_curvature_bound 0 1 2 0 (-1/10)
  · norm_num [stiffness]
  · norm_num [torque, quadraticForce]
  · norm_num [secantGradient, torque, quadraticForce]
  · norm_num [secantGradient, torque, quadraticForce]

theorem opposite_excursion_control :
    secantGradient (quadraticForce 0 1 2 0) 4 1 0 (1/10) = 9/10 ∧
    secantGradient (quadraticForce 0 1 2 0) 4 1 0 (-1/10) = 11/10 ∧
    symmetricGradient (quadraticForce 0 1 2 0) 0 (1/10) = 1 := by
  norm_num [secantGradient, torque, symmetricGradient, quadraticForce]

theorem zero_amplitude_control :
    torque 4 1 0 (quadraticForce 0 1 2 0) 0 = 0 ∧
    secantGradient (quadraticForce 0 1 2 0) 4 1 0 0 = 0 ∧
    deriv (quadraticForce 0 1 2 0) 0 = 1 := by
  refine ⟨by norm_num [torque], by norm_num [secantGradient, torque], ?_⟩
  simpa using (quadratic_force_derivative 0 1 2 0 0).deriv

theorem zero_lever_control :
    torque 4 0 0 (quadraticForce 0 1 2 0) 1 = -4 ∧
    secantGradient (quadraticForce 0 1 2 0) 4 0 0 1 = 0 := by
  norm_num [torque, secantGradient]

theorem casimir_secant_enclosure_matches_derived (F : ℝ → ℝ) (k b z x A C : ℝ)
    (hF : ContDiff ℝ 2 F) (hC : CurvatureBound F z (-b * x) C)
    (hb : 0 < b) (hx : x ≠ 0) (hA : |x| ≤ A) :
    deriv F z ∈ Set.Icc (secantGradient F k b z x - C * b * A / 2)
      (secantGradient F k b z x + C * b * A / 2) :=
  tangent_gradient_interval F k b z x A C hF hC hb hx hA

theorem casimir_symmetric_gradient_matches_derived :
    symmetricGradient (quadraticForce 0 1 2 0) 0 (1/10) = deriv (quadraticForce 0 1 2 0) 0 ∧
    |secantGradient (quadraticForce 0 1 2 0) 4 1 0 (1/10) -
      deriv (quadraticForce 0 1 2 0) 0| = 1 / 10 := by
  rw [zero_amplitude_control.2.2]
  exact ⟨opposite_excursion_control.2.2, finite_motion_populated.2.2.2.2.2⟩

theorem cas_fin_w6_quadratic_secant_midpoint_matches_derived
    (F0 g q z k b x : ℝ) (hb : b ≠ 0) (hx : x ≠ 0) :
    (secantGradient (quadraticForce F0 g q z) k b z x +
      secantGradient (quadraticForce F0 g q z) k b z (-x)) / 2 =
      deriv (quadraticForce F0 g q z) z ∧
    symmetricGradient (quadraticForce F0 g q z) z (b * x) =
      deriv (quadraticForce F0 g q z) z ∧
    secantGradient (quadraticForce F0 g q z) k b z x -
      deriv (quadraticForce F0 g q z) z = -q * b * x / 2 := by
  have hd : deriv (quadraticForce F0 g q z) z = g := by
    simpa using (quadratic_force_derivative F0 g q z z).deriv
  have hs1 := quadratic_secant F0 g q z k b x hb hx
  have hs2 := quadratic_secant F0 g q z k b (-x) hb (neg_ne_zero.mpr hx)
  have hsym := quadratic_symmetric F0 g q z (b * x) (mul_ne_zero hb hx)
  rw [hd, hs1, hs2, hsym]
  refine ⟨by ring, rfl, by ring⟩

theorem cas_fin_w6_populated_margin_enclosure_matches_derived :
    deriv (quadraticForce 0 1 2 0) 0 ∈
      Set.Icc (secantGradient (quadraticForce 0 1 2 0) 4 1 0 (1 / 10) - 2 * 1 * (1 / 10) / 2)
        (secantGradient (quadraticForce 0 1 2 0) 4 1 0 (1 / 10) + 2 * 1 * (1 / 10) / 2) ∧
    (2 : ℝ) * 1 * (1 / 10) / 2 < secantGradient (quadraticForce 0 1 2 0) 4 1 0 (1 / 10) ∧
    0 < deriv (quadraticForce 0 1 2 0) 0 := by
  have hcurv : CurvatureBound (quadraticForce 0 1 2 0) 0 (-1 * (1 / 10)) 2 := by
    simpa using quadratic_curvature_bound 0 1 2 0 (-1 * (1 / 10))
  have hint := tangent_gradient_interval (quadraticForce 0 1 2 0) 4 1 0 (1 / 10) (1 / 10) 2
    finite_motion_populated.1 hcurv
    (by norm_num) (by norm_num) (by norm_num)
  have hmarg : (2 : ℝ) * 1 * (1 / 10) / 2 <
      secantGradient (quadraticForce 0 1 2 0) 4 1 0 (1 / 10) := by
    rw [finite_motion_populated.2.2.2.2.1]; norm_num
  have hpos := positive_gradient_of_margin (quadraticForce 0 1 2 0) 4 1 0 (1 / 10) (1 / 10) 2
    finite_motion_populated.1 hcurv
    (by norm_num) (by norm_num) (by norm_num) hmarg
  exact ⟨hint, hmarg, hpos⟩

theorem cas_fin_w1_torque_and_force_remainder_sharpness_matches_derived (x : ℝ) :
    forceRemainder (quadraticForce 0 1 2 0) 0 (-x) = x ^ 2 ∧
    torque 4 1 0 (quadraticForce 0 1 2 0) x +
      stiffness 4 1 (deriv (quadraticForce 0 1 2 0) 0) * x = -x ^ 2 ∧
    |torque 4 1 0 (quadraticForce 0 1 2 0) (1 / 10) +
      stiffness 4 1 (deriv (quadraticForce 0 1 2 0) 0) * (1 / 10)| = 1 / 100 ∧
    secantGradient (quadraticForce 0 1 2 0) 4 1 0 (-1 / 10) -
      secantGradient (quadraticForce 0 1 2 0) 4 1 0 (1 / 10) = 1 / 5 := by
  rw [zero_amplitude_control.2.2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [quadratic_remainder]; ring
  · unfold torque stiffness quadraticForce; ring
  · norm_num [torque, stiffness, quadraticForce]
  · norm_num [secantGradient, torque, quadraticForce]

theorem cas_fin_w1_negative_excursion_enclosure_matches_derived :
    deriv (quadraticForce 0 1 2 0) 0 ∈
      Set.Icc (secantGradient (quadraticForce 0 1 2 0) 4 1 0 (-1 / 10) - 2 * 1 * (1 / 10) / 2)
        (secantGradient (quadraticForce 0 1 2 0) 4 1 0 (-1 / 10) + 2 * 1 * (1 / 10) / 2) ∧
    secantGradient (quadraticForce 0 1 2 0) 4 1 0 (-1 / 10) - 2 * 1 * (1 / 10) / 2 =
      deriv (quadraticForce 0 1 2 0) 0 ∧
    secantGradient (quadraticForce 0 1 2 0) 4 1 0 (1 / 10) + 2 * 1 * (1 / 10) / 2 =
      deriv (quadraticForce 0 1 2 0) 0 := by
  rw [zero_amplitude_control.2.2, opposite_excursion_control.1, opposite_excursion_control.2.1]
  norm_num [Set.mem_Icc]

theorem cas_fin_s991_secant_difference_recovers_curvature_matches_derived
    (F0 g q z k b x : ℝ) (hb : b ≠ 0) (hx : x ≠ 0) :
    (secantGradient (quadraticForce F0 g q z) k b z (-x) -
      secantGradient (quadraticForce F0 g q z) k b z x) / (b * x) =
      deriv (deriv (quadraticForce F0 g q z)) z ∧
    deriv (deriv (quadraticForce 0 1 2 0)) 0 = 2 ∧
    secantGradient (quadraticForce 0 1 2 0) 4 1 0 (1 / 10) ∈
      Set.Icc (4 / 5 : ℝ) 1 := by
  have hs1 := quadratic_secant F0 g q z k b x hb hx
  have hs2 := quadratic_secant F0 g q z k b (-x) hb (neg_ne_zero.mpr hx)
  have hcurv := quadratic_curvature F0 g q z z
  have hbx : b * x ≠ 0 := mul_ne_zero hb hx
  refine ⟨?_, quadratic_curvature 0 1 2 0 0, ?_⟩
  · rw [hs1, hs2, hcurv]
    field_simp [hbx]
    ring
  · rw [finite_motion_populated.2.2.2.2.1]
    norm_num [Set.mem_Icc]

theorem cas_fin_s991_lever_scaling_and_symmetric_torque_cancellation_matches_derived
    (F0 g q z k b x : ℝ) :
    torque k b z (quadraticForce F0 g q z) x +
      torque k b z (quadraticForce F0 g q z) (-x) = -q * b ^ 3 * x ^ 2 ∧
    (torque k b z (quadraticForce F0 g q z) (-x) -
      torque k b z (quadraticForce F0 g q z) x) / 2 =
      stiffness k b g * x ∧
    torque 4 1 0 (quadraticForce 0 1 2 0) (1 / 10) +
      torque 4 1 0 (quadraticForce 0 1 2 0) (-1 / 10) = -1 / 50 ∧
    torque 4 1 0 (quadraticForce 0 1 2 0) (1 / 10) ∈
      Set.Icc (-1 / 3 : ℝ) (-3 / 10) := by
  refine ⟨?_, ?_,
    by norm_num [torque, quadraticForce],
    by norm_num [torque, quadraticForce, Set.mem_Icc]⟩
  · unfold torque quadraticForce
    ring
  · unfold torque stiffness quadraticForce
    ring

theorem cas_fin_s995_richardson_secant_extrapolation_matches_derived
    (F0 g q z k b x : ℝ) (hb : b ≠ 0) (hx : x ≠ 0) :
    2 * secantGradient (quadraticForce F0 g q z) k b z x -
      secantGradient (quadraticForce F0 g q z) k b z (2 * x) =
      deriv (quadraticForce F0 g q z) z ∧
    secantGradient (quadraticForce 0 1 2 0) 4 1 0 (1 / 5) = 4 / 5 ∧
    2 * secantGradient (quadraticForce 0 1 2 0) 4 1 0 (1 / 10) -
      secantGradient (quadraticForce 0 1 2 0) 4 1 0 (1 / 5) = 1 ∧
    secantGradient (quadraticForce 0 1 2 0) 4 1 0 (1 / 5) ∈
      Set.Icc (3 / 4 : ℝ) (9 / 10) := by
  have hd : deriv (quadraticForce F0 g q z) z = g := by
    simpa using (quadratic_force_derivative F0 g q z z).deriv
  have hs1 := quadratic_secant F0 g q z k b x hb hx
  have hs2 := quadratic_secant F0 g q z k b (2 * x) hb (mul_ne_zero two_ne_zero hx)
  refine ⟨?_, by norm_num [secantGradient, torque, quadraticForce],
    by norm_num [secantGradient, torque, quadraticForce],
    by norm_num [secantGradient, torque, quadraticForce, Set.mem_Icc]⟩
  rw [hd, hs1, hs2]
  ring

theorem cas_fin_s995_quadratic_force_remainder_and_stiffness_shift_matches_derived
    (F0 g q z k b x h : ℝ) (hb : b ≠ 0) (hx : x ≠ 0) :
    forceRemainder (quadraticForce F0 g q z) z (2 * h) =
      4 * forceRemainder (quadraticForce F0 g q z) z h ∧
    stiffness k b (secantGradient (quadraticForce F0 g q z) k b z x) -
      stiffness k b g = q * b ^ 3 * x / 2 ∧
    stiffness 4 1 (secantGradient (quadraticForce 0 1 2 0) 4 1 0 (1 / 10)) = 31 / 10 ∧
    stiffness 4 1 (secantGradient (quadraticForce 0 1 2 0) 4 1 0 (1 / 10)) ∈
      Set.Icc (3 : ℝ) (16 / 5) := by
  have hs := quadratic_secant F0 g q z k b x hb hx
  refine ⟨?_, ?_,
    by norm_num [stiffness, secantGradient, torque, quadraticForce],
    by norm_num [stiffness, secantGradient, torque, quadraticForce, Set.mem_Icc]⟩
  · rw [quadratic_remainder, quadratic_remainder]; ring
  · rw [hs]; unfold stiffness; ring

theorem cas_fin_s999_secant_stiffness_average_and_asymmetry_matches_derived
    (F0 g q z k b x : ℝ) (hb : b ≠ 0) (hx : x ≠ 0) :
    (stiffness k b (secantGradient (quadraticForce F0 g q z) k b z x) +
      stiffness k b (secantGradient (quadraticForce F0 g q z) k b z (-x))) / 2 =
      stiffness k b g ∧
    stiffness k b (secantGradient (quadraticForce F0 g q z) k b z x) -
      stiffness k b (secantGradient (quadraticForce F0 g q z) k b z (-x)) =
      q * b ^ 3 * x ∧
    stiffness 4 1 (secantGradient (quadraticForce 0 1 2 0) 4 1 0 (-1 / 10)) = 29 / 10 ∧
    stiffness 4 1 (secantGradient (quadraticForce 0 1 2 0) 4 1 0 (1 / 10)) /
      stiffness 4 1 (secantGradient (quadraticForce 0 1 2 0) 4 1 0 (-1 / 10)) ∈
      Set.Icc (1 : ℝ) (11 / 10) := by
  have hs_pos := quadratic_secant F0 g q z k b x hb hx
  have hs_neg := quadratic_secant F0 g q z k b (-x) hb (neg_ne_zero.mpr hx)
  refine ⟨?_, ?_,
    by norm_num [stiffness, secantGradient, torque, quadraticForce],
    by norm_num [stiffness, secantGradient, torque, quadraticForce, Set.mem_Icc]⟩
  · rw [hs_pos, hs_neg]; unfold stiffness; ring
  · rw [hs_pos, hs_neg]; unfold stiffness; ring

theorem cas_fin_s999_triadic_secant_interpolation_and_torque_ratio_matches_derived
    (F0 g q z k b x : ℝ) (hb : b ≠ 0) (hx : x ≠ 0) :
    (3 * secantGradient (quadraticForce F0 g q z) k b z x -
      secantGradient (quadraticForce F0 g q z) k b z (3 * x)) / 2 = g ∧
    (secantGradient (quadraticForce F0 g q z) k b z x +
      secantGradient (quadraticForce F0 g q z) k b z (3 * x)) / 2 =
      secantGradient (quadraticForce F0 g q z) k b z (2 * x) ∧
    secantGradient (quadraticForce 0 1 2 0) 4 1 0 (3 / 10) = 7 / 10 ∧
    secantGradient (quadraticForce 0 1 2 0) 4 1 0 (3 / 10) ∈
      Set.Icc (3 / 5 : ℝ) (4 / 5) := by
  have hs1 := quadratic_secant F0 g q z k b x hb hx
  have hs2 := quadratic_secant F0 g q z k b (2 * x) hb (mul_ne_zero two_ne_zero hx)
  have hs3 := quadratic_secant F0 g q z k b (3 * x) hb (mul_ne_zero (by norm_num) hx)
  refine ⟨?_, ?_,
    by norm_num [secantGradient, torque, quadraticForce],
    by norm_num [secantGradient, torque, quadraticForce, Set.mem_Icc]⟩
  · rw [hs1, hs3]; ring
  · rw [hs1, hs2, hs3]; ring

theorem cas_fin_s1003_quartic_secant_extrapolation_and_remainder_matches_derived
    (F0 g q z k b x h : ℝ) (hb : b ≠ 0) (hx : x ≠ 0) :
    (4 * secantGradient (quadraticForce F0 g q z) k b z x -
      secantGradient (quadraticForce F0 g q z) k b z (4 * x)) / 3 = g ∧
    forceRemainder (quadraticForce F0 g q z) z (3 * h) =
      9 * forceRemainder (quadraticForce F0 g q z) z h ∧
    secantGradient (quadraticForce 0 1 2 0) 4 1 0 (2 / 5) = 3 / 5 ∧
    secantGradient (quadraticForce 0 1 2 0) 4 1 0 (2 / 5) ∈
      Set.Icc (1 / 2 : ℝ) (7 / 10) := by
  have hs1 := quadratic_secant F0 g q z k b x hb hx
  have hs4 := quadratic_secant F0 g q z k b (4 * x) hb (mul_ne_zero (by norm_num) hx)
  refine ⟨?_, ?_,
    by norm_num [secantGradient, torque, quadraticForce],
    by norm_num [secantGradient, torque, quadraticForce, Set.mem_Icc]⟩
  · rw [hs1, hs4]; ring
  · rw [quadratic_remainder F0 g q z (3 * h), quadratic_remainder F0 g q z h]; ring

theorem cas_fin_s1003_dyadic_torque_combination_and_secant_ratio_matches_derived
    (g q z k b x : ℝ) :
    4 * torque k b z (quadraticForce 0 g q z) x -
      torque k b z (quadraticForce 0 g q z) (2 * x) =
      -2 * stiffness k b g * x ∧
    torque 4 1 0 (quadraticForce 0 1 2 0) (1 / 5) = -16 / 25 ∧
    secantGradient (quadraticForce 0 1 2 0) 4 1 0 (-1 / 10) /
      secantGradient (quadraticForce 0 1 2 0) 4 1 0 (1 / 10) = 11 / 9 ∧
    secantGradient (quadraticForce 0 1 2 0) 4 1 0 (-1 / 10) /
      secantGradient (quadraticForce 0 1 2 0) 4 1 0 (1 / 10) ∈
      Set.Icc (6 / 5 : ℝ) (5 / 4) := by
  refine ⟨?_,
    by norm_num [torque, quadraticForce],
    by norm_num [secantGradient, torque, quadraticForce],
    by norm_num [secantGradient, torque, quadraticForce, Set.mem_Icc]⟩
  unfold torque quadraticForce stiffness
  ring

theorem cas_fin_s1007_quintic_secant_extrapolation_and_quartic_remainder_matches_derived
    (F0 g q z k b x h : ℝ) (hb : b ≠ 0) (hx : x ≠ 0) :
    (5 * secantGradient (quadraticForce F0 g q z) k b z x -
      secantGradient (quadraticForce F0 g q z) k b z (5 * x)) / 4 = g ∧
    forceRemainder (quadraticForce F0 g q z) z (4 * h) =
      16 * forceRemainder (quadraticForce F0 g q z) z h ∧
    secantGradient (quadraticForce 0 1 2 0) 4 1 0 (1 / 2) = 1 / 2 ∧
    secantGradient (quadraticForce 0 1 2 0) 4 1 0 (1 / 2) ∈
      Set.Icc (2 / 5 : ℝ) (3 / 5) := by
  have hs1 := quadratic_secant F0 g q z k b x hb hx
  have hs5 := quadratic_secant F0 g q z k b (5 * x) hb (mul_ne_zero (by norm_num) hx)
  refine ⟨?_, ?_,
    by norm_num [secantGradient, torque, quadraticForce],
    by norm_num [secantGradient, torque, quadraticForce, Set.mem_Icc]⟩
  · rw [hs1, hs5]; ring
  · rw [quadratic_remainder F0 g q z (4 * h), quadratic_remainder F0 g q z h]; ring

theorem cas_fin_s1007_triadic_torque_combination_and_symmetric_sum_matches_derived
    (g q z k b x : ℝ) :
    9 * torque k b z (quadraticForce 0 g q z) x -
      torque k b z (quadraticForce 0 g q z) (3 * x) =
      -6 * stiffness k b g * x ∧
    torque k b z (quadraticForce 0 g q z) x +
      torque k b z (quadraticForce 0 g q z) (-x) = -q * b ^ 3 * x ^ 2 ∧
    torque 4 1 0 (quadraticForce 0 1 2 0) (3 / 10) = -99 / 100 ∧
    torque 4 1 0 (quadraticForce 0 1 2 0) (3 / 10) ∈
      Set.Icc (-1 : ℝ) (-24 / 25) := by
  refine ⟨?_, ?_,
    by norm_num [torque, quadraticForce],
    by norm_num [torque, quadraticForce, Set.mem_Icc]⟩
  · unfold torque quadraticForce stiffness; ring
  · unfold torque quadraticForce; ring

theorem cas_fin_s1011_sextic_sec_matches_derived
    (F0 g q z k b x h : ℝ) (hb : b ≠ 0) (hx : x ≠ 0) :
    (6 * secantGradient (quadraticForce F0 g q z) k b z x -
      secantGradient (quadraticForce F0 g q z) k b z (6 * x)) / 5 = g ∧
    forceRemainder (quadraticForce F0 g q z) z (5 * h) =
      25 * forceRemainder (quadraticForce F0 g q z) z h ∧
    secantGradient (quadraticForce 0 1 2 0) 4 1 0 (3 / 5) = 2 / 5 ∧
    secantGradient (quadraticForce 0 1 2 0) 4 1 0 (3 / 5) ∈
      Set.Icc (1 / 3 : ℝ) (1 / 2) := by
  have hs1 := quadratic_secant F0 g q z k b x hb hx
  have hs6 := quadratic_secant F0 g q z k b (6 * x) hb (mul_ne_zero (by norm_num) hx)
  refine ⟨?_, ?_,
    by norm_num [secantGradient, torque, quadraticForce],
    by norm_num [secantGradient, torque, quadraticForce, Set.mem_Icc]⟩
  · rw [hs1, hs6]; ring
  · rw [quadratic_remainder F0 g q z (5 * h), quadratic_remainder F0 g q z h]; ring

theorem cas_fin_s1011_quartic_tor_matches_derived
    (g q z k b x : ℝ) :
    16 * torque k b z (quadraticForce 0 g q z) x -
      torque k b z (quadraticForce 0 g q z) (4 * x) =
      -12 * stiffness k b g * x ∧
    torque k b z (quadraticForce 0 g q z) x -
      torque k b z (quadraticForce 0 g q z) (-x) =
      -2 * stiffness k b g * x ∧
    torque 4 1 0 (quadraticForce 0 1 2 0) (2 / 5) = -34 / 25 ∧
    torque 4 1 0 (quadraticForce 0 1 2 0) (2 / 5) ∈
      Set.Icc (-7 / 5 : ℝ) (-13 / 10) := by
  refine ⟨?_, ?_,
    by norm_num [torque, quadraticForce],
    by norm_num [torque, quadraticForce, Set.mem_Icc]⟩
  · unfold torque quadraticForce stiffness; ring
  · unfold torque quadraticForce stiffness; ring

example : (0 : ℝ) < 1/10 := by norm_num
assert_pure_kernel amplitude_gradient_bound
assert_pure_kernel tangent_gradient_interval
assert_pure_kernel positive_gradient_of_margin
assert_pure_kernel finite_motion_populated
assert_pure_kernel opposite_excursion_control
assert_pure_kernel zero_amplitude_control
assert_pure_kernel zero_lever_control
assert_pure_kernel casimir_secant_enclosure_matches_derived
assert_pure_kernel casimir_symmetric_gradient_matches_derived
assert_pure_kernel cas_fin_w6_quadratic_secant_midpoint_matches_derived
assert_pure_kernel cas_fin_w6_populated_margin_enclosure_matches_derived
assert_pure_kernel cas_fin_w1_torque_and_force_remainder_sharpness_matches_derived
assert_pure_kernel cas_fin_w1_negative_excursion_enclosure_matches_derived
assert_pure_kernel cas_fin_s991_secant_difference_recovers_curvature_matches_derived
assert_pure_kernel cas_fin_s991_lever_scaling_and_symmetric_torque_cancellation_matches_derived
assert_pure_kernel cas_fin_s995_richardson_secant_extrapolation_matches_derived
assert_pure_kernel cas_fin_s995_quadratic_force_remainder_and_stiffness_shift_matches_derived
assert_pure_kernel cas_fin_s999_secant_stiffness_average_and_asymmetry_matches_derived
assert_pure_kernel cas_fin_s999_triadic_secant_interpolation_and_torque_ratio_matches_derived
assert_pure_kernel cas_fin_s1003_quartic_secant_extrapolation_and_remainder_matches_derived
assert_pure_kernel cas_fin_s1003_dyadic_torque_combination_and_secant_ratio_matches_derived
assert_pure_kernel cas_fin_s1007_quintic_secant_extrapolation_and_quartic_remainder_matches_derived
assert_pure_kernel cas_fin_s1007_triadic_torque_combination_and_symmetric_sum_matches_derived
assert_pure_kernel cas_fin_s1011_sextic_sec_matches_derived
assert_pure_kernel cas_fin_s1011_quartic_tor_matches_derived

end PhysProof.CasimirFiniteMotionBridge
