import PhysProof.Physics.CondensedMatter.TorsionalLocalPotential

/-! Inverse-cube nonlinear confinement control — These constants are synthetic rational units. -/

noncomputable section
namespace PhysProof.CasimirLocalGapBridge
open Set TorsionalResonance TorsionalFiniteMotion TorsionalEnergy TorsionalPotentialError
open TorsionalLocalPotential

lemma local_uniform : UniformCurvature (inverseCube 1) 1 2 (1/5) 1 := by
  have h := inverseCube_uniform 1 1 2 (1/5) (by norm_num)
  refine ⟨by norm_num,fun d hd => (h.2 d hd).trans ?_⟩
  norm_num [inverseCubeCurvature]

lemma local_stiffness : stiffness (51/16) 1 (deriv (inverseCube 1) 2) = 3 := by
  rw [(inverseCube_derivative 1 2 (by norm_num)).deriv]
  norm_num [stiffness]

theorem populated_local_criterion :
    (0 : ℝ) < 2-|1| *(1/5) ∧
    BarrierCriterion 1 3 1 1 (1/5) (1/10) (1/10) ∧
    (1 : ℝ)*(1/10)^2/2 + 3*(1/10)^2/2 + budget 1 1 (1/10) = 121/6000 ∧
    3*(1/5 : ℝ)^2/2 - budget 1 1 (1/5) = 22/375 := by
  norm_num [BarrierCriterion,budget]

theorem certified_inverse_cube_solution :
    ∃ ε > 0, ∃ q v : ℝ → ℝ, q 0 = 1/10 ∧ v 0 = 1/10 ∧
      ∀ t ∈ Ioo (-ε) ε, q t ∈ GapDomain 1 2 ∧
        Dynamics 1 (51/16) 1 2 (inverseCube 1) q v t ∧
        energy 1 (51/16) 1 2 (inverseCube 1) (q t) (v t) =
          energy 1 (51/16) 1 2 (inverseCube 1) (1/10) (1/10) ∧ |q t| < 1/5 := by
  exact TorsionalLocalPotential.exists_confined_trajectory (inverseCube 1)
    1 (51/16) 1 2 (1/5) 1 (1/10) (1/10) (by norm_num)
    (inverseCube_regular 1) local_uniform populated_local_criterion.1
    (by rw [local_stiffness]; exact populated_local_criterion.2.1)

theorem center_curvature_fails :
    (0 : ℝ) < 1+(-1/2) ∧
    |deriv (deriv (inverseCube 1)) 1| = 12 ∧
    |forceRemainder (inverseCube 1) 1 (-1/2)| = 11/2 ∧
    ¬ |forceRemainder (inverseCube 1) 1 (-1/2)| ≤ 12*(-1/2 : ℝ)^2/2 := by
  have hd := (inverseCube_derivative 1 1 (by norm_num)).deriv
  have hdd := inverseCube_second 1 1 (by norm_num)
  norm_num [forceRemainder,hd,hdd,inverseCube]

theorem contact_excluded : inverseCube 1 0 = 0 ∧ ¬ (2 : ℝ) ∈ GapDomain 1 2 := by
  norm_num [inverseCube,GapDomain]

theorem casimir_inverse_cube_barrier_matches_derived :
    BarrierCriterion 1 3 1 1 (1/5) (1/10) (1/10) ∧
    stiffness (51/16) 1 (deriv (inverseCube 1) 2) = 3 :=
  ⟨populated_local_criterion.2.1, local_stiffness⟩

theorem casimir_inverse_cube_confinement_matches_derived :
    ∃ ε > 0, ∃ q v : ℝ → ℝ, q 0 = 1/10 ∧ v 0 = 1/10 ∧
      ∀ t ∈ Ioo (-ε) ε, q t ∈ GapDomain 1 2 ∧
        Dynamics 1 (51/16) 1 2 (inverseCube 1) q v t ∧ |q t| < 1/5 := by
  obtain ⟨ε, hε, q, v, hq, hv, hd⟩ := certified_inverse_cube_solution
  exact ⟨ε, hε, q, v, hq, hv, fun t ht => ⟨(hd t ht).1, (hd t ht).2.1, (hd t ht).2.2.2⟩⟩

theorem cas_loc_w7_energy_below_potential_barriers_matches_derived :
    energy 1 (51/16) 1 2 (inverseCube 1) (1/10) (1/10) <
      potential (51/16) 1 2 (inverseCube 1) (-(1/5)) ∧
    energy 1 (51/16) 1 2 (inverseCube 1) (1/10) (1/10) <
      potential (51/16) 1 2 (inverseCube 1) (1/5) ∧
    (1 : ℝ)*(1/10)^2/2 + 3*(1/10)^2/2 + budget 1 1 (1/10) = 121/6000 ∧
    3*(1/5 : ℝ)^2/2 - budget 1 1 (1/5) = 22/375 := by
  have hb := actual_barriers (inverseCube 1) 1 (51/16) 1 2 (1/5) 1 (1/10) (1/10)
    (inverseCube_regular 1) local_uniform populated_local_criterion.1
    (by rw [local_stiffness]; exact populated_local_criterion.2.1)
  exact ⟨hb.1, hb.2, populated_local_criterion.2.2.1, populated_local_criterion.2.2.2⟩

theorem cas_loc_w7_potential_error_and_center_curvature_matches_derived :
    |potential (51/16) 1 2 (inverseCube 1) (1/10) - (3 / 200 : ℝ)| ≤ 1 / 6000 ∧
    |forceRemainder (inverseCube 1) 1 (-1/2)| = 11 / 2 ∧
    ¬ |forceRemainder (inverseCube 1) 1 (-1/2)| ≤ 12 * (-1/2 : ℝ)^2 / 2 := by
  have hp := potential_error_bound (inverseCube 1) (51/16) 1 2 (1/5) 1 (1/10)
    (inverseCube_regular 1) local_uniform populated_local_criterion.1 (by norm_num)
  rw [local_stiffness] at hp
  have h1 : (3 : ℝ) * (1 / 10) ^ 2 / 2 = 3 / 200 := by norm_num
  have h2 : budget 1 1 (1 / 10) = 1 / 6000 := by norm_num [budget]
  rw [h1, h2] at hp
  exact ⟨hp, center_curvature_fails.2.2.1, center_curvature_fails.2.2.2⟩

theorem cas_loc_w1_inverse_cube_derivatives_and_curvature_matches_derived :
    inverseCube 1 2 = -1 / 8 ∧
    deriv (inverseCube 1) 2 = 3 / 16 ∧
    deriv (deriv (inverseCube 1)) 2 = -3 / 8 ∧
    inverseCubeCurvature 1 (2 - |1| * (1 / 5)) = 12500 / 19683 ∧
    |potential (51 / 16) 1 2 (inverseCube 1) (1 / 10) -
      stiffness (51 / 16) 1 (3 * 1 / 2 ^ 4) * (1 / 10) ^ 2 / 2| ≤
      2 * |1| * |1| ^ 3 * |1 / 10| ^ 3 / (2 - |1| * (1 / 5)) ^ 5 := by
  have hd := (inverseCube_derivative 1 2 (by norm_num)).deriv
  have hdd := inverseCube_second 1 2 (by norm_num)
  have hpe := inverseCube_potential_error 1 (51 / 16) 1 2 (1 / 5) (1 / 10)
    (by norm_num) (by norm_num)
  exact ⟨by norm_num [inverseCube], by linarith, by linarith,
    by norm_num [inverseCubeCurvature], hpe⟩

theorem cas_loc_w1_barrier_endpoint_enclosure_matches_derived :
    potential (51 / 16) 1 2 (inverseCube 1) (1 / 5) ∈
      Set.Icc (22 / 375 : ℝ) (46 / 750) ∧
    potential (51 / 16) 1 2 (inverseCube 1) (-(1 / 5)) ∈
      Set.Icc (22 / 375 : ℝ) (46 / 750) ∧
    energy 1 (51 / 16) 1 2 (inverseCube 1) (1 / 10) (1 / 10) ≤ 121 / 6000 ∧
    (22 / 375 : ℝ) - 121 / 6000 = 77 / 2000 := by
  have hp_pos := abs_le.mp (potential_error_bound (inverseCube 1) (51 / 16) 1 2 (1 / 5) 1 (1 / 5)
    (inverseCube_regular 1) local_uniform populated_local_criterion.1 (by norm_num))
  have hp_neg := abs_le.mp (potential_error_bound (inverseCube 1) (51 / 16) 1 2 (1 / 5) 1 (-(1 / 5))
    (inverseCube_regular 1) local_uniform populated_local_criterion.1 (by norm_num))
  have hp_init := (abs_le.mp (potential_error_bound (inverseCube 1) (51 / 16) 1 2 (1 / 5) 1 (1 / 10)
    (inverseCube_regular 1) local_uniform populated_local_criterion.1 (by norm_num))).2
  rw [local_stiffness] at hp_pos hp_neg hp_init
  have hb1 : budget 1 1 (1 / 5) = 1 / 750 := by norm_num [budget]
  have hb2 : budget 1 1 (-(1 / 5)) = 1 / 750 := by norm_num [budget]
  have hb3 : budget 1 1 (1 / 10) = 1 / 6000 := by norm_num [budget]
  rw [hb1] at hp_pos
  rw [hb2] at hp_neg
  rw [hb3] at hp_init
  refine ⟨⟨by linarith [hp_pos.1], by linarith [hp_pos.2]⟩,
    ⟨by linarith [hp_neg.1], by linarith [hp_neg.2]⟩, ?_, by norm_num⟩
  unfold energy
  linarith

theorem cas_loc_s991_inverse_cube_euler_homogeneity_and_slab_ratio_matches_derived :
    (∀ γ d : ℝ, 0 < d →
      d * deriv (inverseCube γ) d = -3 * inverseCube γ d ∧
      d ^ 2 * deriv (deriv (inverseCube γ)) d = 12 * inverseCube γ d) ∧
    inverseCubeCurvature 1 (9 / 5) / |deriv (deriv (inverseCube 1)) 2| = (10 / 9 : ℝ) ^ 5 ∧
    inverseCubeCurvature 1 (9 / 5) ∈ Set.Icc (3 / 5 : ℝ) (2 / 3) := by
  refine ⟨?_, ?_, ?_⟩
  · intro γ d hd
    have hne : d ≠ 0 := ne_of_gt hd
    have hd1 : deriv (inverseCube γ) d = 3 * γ / d ^ 4 := (inverseCube_derivative γ d hne).deriv
    have hd2 : deriv (deriv (inverseCube γ)) d = -12 * γ / d ^ 5 := inverseCube_second γ d hd
    rw [hd1, hd2, inverseCube]
    constructor
    · field_simp [hne]
    · field_simp [hne]
  · have hc2 : deriv (deriv (inverseCube 1)) 2 = (-3 / 8 : ℝ) := by
      have h2 := inverseCube_second 1 2 (by norm_num)
      linarith
    rw [hc2, inverseCubeCurvature]
    norm_num
  · rw [inverseCubeCurvature]
    constructor <;> norm_num

theorem cas_loc_s991_sharp_slab_budget_and_potential_enclosure_matches_derived :
    budget (inverseCubeCurvature 1 (2 - 1 / 5)) 1 (1 / 10) = (25 / 236196 : ℝ) ∧
    |potential (51 / 16) 1 2 (inverseCube 1) (1 / 10) - 3 / 200| ≤ 25 / 236196 ∧
    potential (51 / 16) 1 2 (inverseCube 1) (1 / 10) ∈
      Set.Icc (3 / 200 - 25 / 236196 : ℝ) (3 / 200 + 25 / 236196) ∧
    (25 / 236196 : ℝ) < budget 1 1 (1 / 10) := by
  have hbud : budget (inverseCubeCurvature 1 (2 - 1 / 5)) 1 (1 / 10) = (25 / 236196 : ℝ) := by
    norm_num [budget, inverseCubeCurvature]
  have herr := inverseCube_potential_error 1 (51 / 16) 1 2 (1 / 5) (1 / 10)
    (by norm_num) (by norm_num)
  have hlin : stiffness (51 / 16) 1 (3 * 1 / 2 ^ 4) * (1 / 10) ^ 2 / 2 = (3 / 200 : ℝ) := by
    norm_num [stiffness]
  have hrhs : 2 * |(1 : ℝ)| * |(1 : ℝ)| ^ 3 * |1 / 10| ^ 3 / (2 - |1| * (1 / 5)) ^ 5 =
      (25 / 236196 : ℝ) := by
    norm_num
  rw [hlin, hrhs] at herr
  have hbounds := abs_le.mp herr
  refine ⟨hbud, herr, ⟨by linarith [hbounds.1], by linarith [hbounds.2]⟩, ?_⟩
  norm_num [budget]

theorem cas_loc_s995_inverse_cube_scale_laws_and_force_remainder_matches_derived :
    (∀ γ d : ℝ, 0 < d →
      inverseCube γ (2 * d) = inverseCube γ d / 8 ∧
      deriv (inverseCube γ) (2 * d) = deriv (inverseCube γ) d / 16 ∧
      deriv (deriv (inverseCube γ)) (2 * d) = deriv (deriv (inverseCube γ)) d / 32 ∧
      inverseCubeCurvature γ (2 * d) = inverseCubeCurvature γ d / 32) ∧
    |forceRemainder (inverseCube 1) 2 (-1 / 5)| = 523 / 58320 ∧
    |forceRemainder (inverseCube 1) 2 (-1 / 5)| ∈ Set.Icc (8 / 1000 : ℝ) (9 / 1000) := by
  have hd2 := (inverseCube_derivative 1 2 (by norm_num)).deriv
  refine ⟨?_, by norm_num [forceRemainder, hd2, inverseCube],
    by norm_num [forceRemainder, hd2, inverseCube, Set.mem_Icc]⟩
  intro γ d hd
  have hne : d ≠ 0 := ne_of_gt hd
  have h2pos : 0 < 2 * d := by positivity
  have h2ne : 2 * d ≠ 0 := ne_of_gt h2pos
  rw [(inverseCube_derivative γ d hne).deriv,
      (inverseCube_derivative γ (2 * d) h2ne).deriv,
      inverseCube_second γ d hd,
      inverseCube_second γ (2 * d) h2pos]
  unfold inverseCube inverseCubeCurvature
  exact ⟨by ring, by ring, by ring, by ring⟩

theorem cas_loc_s995_sharp_slab_barrier_criterion_and_margin_matches_derived :
    BarrierCriterion 1 3 (inverseCubeCurvature 1 (2 - 1 / 5)) 1 (1 / 5) (1 / 10) (1 / 10) ∧
    budget (inverseCubeCurvature 1 (2 - 1 / 5)) 1 (1 / 5) = 50 / 59049 ∧
    (3 * (1 / 5 : ℝ) ^ 2 / 2 - budget (inverseCubeCurvature 1 (2 - 1 / 5)) 1 (1 / 5)) -
      ((1 : ℝ) * (1 / 10) ^ 2 / 2 + 3 * (1 / 10) ^ 2 / 2 +
        budget (inverseCubeCurvature 1 (2 - 1 / 5)) 1 (1 / 10)) = 25619 / 656100 ∧
    ((3 * (1 / 5 : ℝ) ^ 2 / 2 - budget (inverseCubeCurvature 1 (2 - 1 / 5)) 1 (1 / 5)) -
      ((1 : ℝ) * (1 / 10) ^ 2 / 2 + 3 * (1 / 10) ^ 2 / 2 +
        budget (inverseCubeCurvature 1 (2 - 1 / 5)) 1 (1 / 10))) ∈
      Set.Icc (39 / 1000 : ℝ) (40 / 1000) := by
  norm_num [BarrierCriterion, budget, inverseCubeCurvature, Set.mem_Icc]

theorem cas_loc_s999_opposite_slab_endpoint_force_remainders_and_ratio_matches_derived :
    |forceRemainder (inverseCube 1) 2 (1 / 5)| = 683 / 106480 ∧
    |forceRemainder (inverseCube 1) 2 (1 / 5)| <
      |deriv (deriv (inverseCube 1)) 2| * (1 / 5) ^ 2 / 2 ∧
    |deriv (deriv (inverseCube 1)) 2| * (-1 / 5) ^ 2 / 2 <
      |forceRemainder (inverseCube 1) 2 (-1 / 5)| ∧
    |forceRemainder (inverseCube 1) 2 (-1 / 5)| / |forceRemainder (inverseCube 1) 2 (1 / 5)| =
      696113 / 497907 ∧
    |forceRemainder (inverseCube 1) 2 (1 / 5)| ∈ Set.Icc (6 / 1000 : ℝ) (7 / 1000) := by
  have hd2 := (inverseCube_derivative 1 2 (by norm_num)).deriv
  have hdd2 := inverseCube_second 1 2 (by norm_num)
  norm_num [forceRemainder, hd2, hdd2, inverseCube, Set.mem_Icc]

theorem cas_loc_s999_triadic_gap_dilation_and_far_wall_curvature_matches_derived :
    (∀ γ d : ℝ, 0 < d →
      inverseCube γ (3 * d) = inverseCube γ d / 27 ∧
      deriv (inverseCube γ) (3 * d) = deriv (inverseCube γ) d / 81 ∧
      deriv (deriv (inverseCube γ)) (3 * d) = deriv (deriv (inverseCube γ)) d / 243 ∧
      inverseCubeCurvature γ (3 * d) = inverseCubeCurvature γ d / 243) ∧
    inverseCubeCurvature 1 (11 / 5) = 37500 / 161051 ∧
    inverseCubeCurvature 1 (9 / 5) / inverseCubeCurvature 1 (11 / 5) = (11 / 9 : ℝ) ^ 5 ∧
    inverseCubeCurvature 1 (11 / 5) ∈ Set.Icc (23 / 100 : ℝ) (24 / 100) := by
  refine ⟨?_, by norm_num [inverseCubeCurvature],
    by norm_num [inverseCubeCurvature],
    by norm_num [inverseCubeCurvature, Set.mem_Icc]⟩
  intro γ d hd
  have hne : d ≠ 0 := ne_of_gt hd
  have h3pos : 0 < 3 * d := by positivity
  have h3ne : 3 * d ≠ 0 := ne_of_gt h3pos
  rw [(inverseCube_derivative γ d hne).deriv,
      (inverseCube_derivative γ (3 * d) h3ne).deriv,
      inverseCube_second γ d hd,
      inverseCube_second γ (3 * d) h3pos]
  unfold inverseCube inverseCubeCurvature
  exact ⟨by ring, by ring, by ring, by ring⟩

theorem cas_loc_s1003_quartic_gap_dilation_and_coupling_linearity_matches_derived :
    (∀ γ d : ℝ, 0 < d →
      inverseCube γ (4 * d) = inverseCube γ d / 64 ∧
      deriv (inverseCube γ) (4 * d) = deriv (inverseCube γ) d / 256 ∧
      deriv (deriv (inverseCube γ)) (4 * d) = deriv (deriv (inverseCube γ)) d / 1024 ∧
      inverseCubeCurvature γ (4 * d) = inverseCubeCurvature γ d / 1024) ∧
    inverseCube 1 (9 / 5) = -125 / 729 ∧
    inverseCube 1 (9 / 5) ∈ Set.Icc (-9 / 50 : ℝ) (-17 / 100) := by
  refine ⟨?_, by norm_num [inverseCube], by norm_num [inverseCube, Set.mem_Icc]⟩
  intro γ d hd
  have hne : d ≠ 0 := ne_of_gt hd
  have h4pos : 0 < 4 * d := by positivity
  have h4ne : 4 * d ≠ 0 := ne_of_gt h4pos
  rw [(inverseCube_derivative γ d hne).deriv,
      (inverseCube_derivative γ (4 * d) h4ne).deriv,
      inverseCube_second γ d hd,
      inverseCube_second γ (4 * d) h4pos]
  unfold inverseCube inverseCubeCurvature
  exact ⟨by ring, by ring, by ring, by ring⟩

theorem cas_loc_s1003_far_wall_budget_and_endpoint_budget_ratio_matches_derived :
    (∀ C b q : ℝ, budget (4 * C) b q = 4 * budget C b q) ∧
    budget (inverseCubeCurvature 1 (2 + 1 / 5)) 1 (1 / 10) = 25 / 644204 ∧
    budget (inverseCubeCurvature 1 (2 - 1 / 5)) 1 (1 / 10) /
      budget (inverseCubeCurvature 1 (2 + 1 / 5)) 1 (1 / 10) = 161051 / 59049 ∧
    budget (inverseCubeCurvature 1 (2 - 1 / 5)) 1 (1 / 10) /
      budget (inverseCubeCurvature 1 (2 + 1 / 5)) 1 (1 / 10) ∈
      Set.Icc (272 / 100 : ℝ) (273 / 100) := by
  refine ⟨?_,
    by norm_num [budget, inverseCubeCurvature],
    by norm_num [budget, inverseCubeCurvature],
    by norm_num [budget, inverseCubeCurvature, Set.mem_Icc]⟩
  intro C b q
  unfold budget
  ring

theorem cas_loc_s1007_quintic_gap_dilation_and_far_wall_force_matches_derived :
    (∀ γ d : ℝ, 0 < d →
      inverseCube γ (5 * d) = inverseCube γ d / 125 ∧
      deriv (inverseCube γ) (5 * d) = deriv (inverseCube γ) d / 625 ∧
      deriv (deriv (inverseCube γ)) (5 * d) = deriv (deriv (inverseCube γ)) d / 3125 ∧
      inverseCubeCurvature γ (5 * d) = inverseCubeCurvature γ d / 3125) ∧
    inverseCube 1 (11 / 5) = -125 / 1331 ∧
    inverseCube 1 (11 / 5) ∈ Set.Icc (-1 / 10 : ℝ) (-9 / 100) := by
  refine ⟨?_, by norm_num [inverseCube], by norm_num [inverseCube, Set.mem_Icc]⟩
  intro γ d hd
  have hne : d ≠ 0 := ne_of_gt hd
  have h5pos : 0 < 5 * d := by positivity
  have h5ne : 5 * d ≠ 0 := ne_of_gt h5pos
  rw [(inverseCube_derivative γ d hne).deriv,
      (inverseCube_derivative γ (5 * d) h5ne).deriv,
      inverseCube_second γ d hd,
      inverseCube_second γ (5 * d) h5pos]
  unfold inverseCube inverseCubeCurvature
  exact ⟨by ring, by ring, by ring, by ring⟩

theorem cas_loc_s1007_center_slab_budget_and_near_to_center_ratio_matches_derived :
    (∀ C b q : ℝ, budget (5 * C) b q = 5 * budget C b q) ∧
    budget (inverseCubeCurvature 1 2) 1 (1 / 10) = 1 / 16000 ∧
    budget (inverseCubeCurvature 1 (2 - 1 / 5)) 1 (1 / 10) /
      budget (inverseCubeCurvature 1 2) 1 (1 / 10) = 100000 / 59049 ∧
    budget (inverseCubeCurvature 1 (2 - 1 / 5)) 1 (1 / 10) /
      budget (inverseCubeCurvature 1 2) 1 (1 / 10) ∈
      Set.Icc (169 / 100 : ℝ) (170 / 100) := by
  refine ⟨?_,
    by norm_num [budget, inverseCubeCurvature],
    by norm_num [budget, inverseCubeCurvature],
    by norm_num [budget, inverseCubeCurvature, Set.mem_Icc]⟩
  intro C b q
  unfold budget
  ring

theorem cas_loc_s1011_sextic_gap_matches_derived :
    (∀ γ d : ℝ, 0 < d →
      inverseCube γ (6 * d) = inverseCube γ d / 216 ∧
      deriv (inverseCube γ) (6 * d) = deriv (inverseCube γ) d / 1296 ∧
      deriv (deriv (inverseCube γ)) (6 * d) = deriv (deriv (inverseCube γ)) d / 7776 ∧
      inverseCubeCurvature γ (6 * d) = inverseCubeCurvature γ d / 7776) ∧
    inverseCube 1 (9 / 5) / inverseCube 1 (11 / 5) = 1331 / 729 ∧
    inverseCube 1 (9 / 5) / inverseCube 1 (11 / 5) ∈ Set.Icc (9 / 5 : ℝ) (19 / 10) := by
  refine ⟨?_, by norm_num [inverseCube], by norm_num [inverseCube, Set.mem_Icc]⟩
  intro γ d hd
  have hne : d ≠ 0 := ne_of_gt hd
  have h6pos : 0 < 6 * d := by positivity
  have h6ne : 6 * d ≠ 0 := ne_of_gt h6pos
  rw [(inverseCube_derivative γ d hne).deriv,
      (inverseCube_derivative γ (6 * d) h6ne).deriv,
      inverseCube_second γ d hd,
      inverseCube_second γ (6 * d) h6pos]
  unfold inverseCube inverseCubeCurvature
  exact ⟨by ring, by ring, by ring, by ring⟩

theorem cas_loc_s1011_far_center_matches_derived :
    (∀ C b q : ℝ, budget (6 * C) b q = 6 * budget C b q) ∧
    budget (inverseCubeCurvature 1 2) 1 (1 / 5) = 1 / 2000 ∧
    budget (inverseCubeCurvature 1 2) 1 (1 / 10) /
      budget (inverseCubeCurvature 1 (2 + 1 / 5)) 1 (1 / 10) = 161051 / 100000 ∧
    budget (inverseCubeCurvature 1 2) 1 (1 / 10) /
      budget (inverseCubeCurvature 1 (2 + 1 / 5)) 1 (1 / 10) ∈
      Set.Icc (8 / 5 : ℝ) (33 / 20) := by
  refine ⟨?_,
    by norm_num [budget, inverseCubeCurvature],
    by norm_num [budget, inverseCubeCurvature],
    by norm_num [budget, inverseCubeCurvature, Set.mem_Icc]⟩
  intro C b q
  unfold budget
  ring

assert_pure_kernel populated_local_criterion
assert_pure_kernel certified_inverse_cube_solution
assert_pure_kernel center_curvature_fails
assert_pure_kernel contact_excluded
assert_pure_kernel casimir_inverse_cube_barrier_matches_derived
assert_pure_kernel casimir_inverse_cube_confinement_matches_derived
assert_pure_kernel cas_loc_w7_energy_below_potential_barriers_matches_derived
assert_pure_kernel cas_loc_w7_potential_error_and_center_curvature_matches_derived
assert_pure_kernel cas_loc_w1_inverse_cube_derivatives_and_curvature_matches_derived
assert_pure_kernel cas_loc_w1_barrier_endpoint_enclosure_matches_derived
assert_pure_kernel cas_loc_s991_inverse_cube_euler_homogeneity_and_slab_ratio_matches_derived
assert_pure_kernel cas_loc_s991_sharp_slab_budget_and_potential_enclosure_matches_derived
assert_pure_kernel cas_loc_s995_inverse_cube_scale_laws_and_force_remainder_matches_derived
assert_pure_kernel cas_loc_s995_sharp_slab_barrier_criterion_and_margin_matches_derived
assert_pure_kernel cas_loc_s999_opposite_slab_endpoint_force_remainders_and_ratio_matches_derived
assert_pure_kernel cas_loc_s999_triadic_gap_dilation_and_far_wall_curvature_matches_derived
assert_pure_kernel cas_loc_s1003_quartic_gap_dilation_and_coupling_linearity_matches_derived
assert_pure_kernel cas_loc_s1003_far_wall_budget_and_endpoint_budget_ratio_matches_derived
assert_pure_kernel cas_loc_s1007_quintic_gap_dilation_and_far_wall_force_matches_derived
assert_pure_kernel cas_loc_s1007_center_slab_budget_and_near_to_center_ratio_matches_derived
assert_pure_kernel cas_loc_s1011_sextic_gap_matches_derived
assert_pure_kernel cas_loc_s1011_far_center_matches_derived

end PhysProof.CasimirLocalGapBridge
