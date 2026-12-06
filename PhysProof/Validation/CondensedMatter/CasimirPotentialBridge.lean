import PhysProof.Physics.CondensedMatter.TorsionalPotentialError
import PhysProof.Validation.CondensedMatter.CasimirEnergyBridge

/-! Sharp potential error and populated barrier certificate — All constants below are synthetic rational units. -/

noncomputable section
namespace PhysProof.CasimirPotentialBridge
open Set TorsionalResonance TorsionalFiniteMotion TorsionalEnergy TorsionalPotentialError
open CasimirEnergyBridge

lemma synthetic_uniform (A : ℝ) : UniformCurvature syntheticForce 1 1 A 2 := by
  refine ⟨by norm_num,fun y _ => ?_⟩
  norm_num [syntheticForce,quadratic_curvature]

lemma synthetic_stiffness : stiffness 4 1 (deriv syntheticForce 1) = 3 := by
  rw [show syntheticForce = quadraticForce 0 1 2 1 from rfl,
    (quadratic_force_derivative 0 1 2 1 1).deriv]
  norm_num [stiffness]

theorem cubic_sharpness (x : ℝ) :
    |potential 4 1 1 syntheticForce x - 3*x^2/2| = budget 2 1 x := by
  rw [synthetic_potential]
  have he : 3*x^2/2+x^3/3-3*x^2/2 = x^3/3 := by ring
  rw [he,abs_div,abs_pow]
  norm_num [budget]
  ring

theorem populated_criterion :
    BarrierCriterion 1 3 2 1 (1/5) (1/10) (1/10) ∧
    (1 : ℝ)*(1/10)^2/2 + 3*(1/10)^2/2 + budget 2 1 (1/10) = 61/3000 ∧
    3*(1/5 : ℝ)^2/2 - budget 2 1 (1/5) = 43/750 := by
  norm_num [BarrierCriterion,budget]

theorem certified_moving_solution :
    ∃ ε > 0, ∃ q v : ℝ → ℝ, q 0 = 1/10 ∧ v 0 = 1/10 ∧
      ∀ t ∈ Ioo (-ε) ε, q t ∈ GapDomain 1 1 ∧ Dynamics 1 4 1 1 syntheticForce q v t ∧
        energy 1 4 1 1 syntheticForce (q t) (v t) = 61/3000 ∧ |q t| < 1/5 := by
  obtain ⟨ε,hε,q,v,hq,hv,hd⟩ := exists_confined_trajectory syntheticForce
    1 4 1 1 (1/5) 2 (1/10) (1/10) (by norm_num)
    (quadratic_regularity 0 1 2 1) (synthetic_uniform _) (by norm_num)
    (by rw [synthetic_stiffness]; exact populated_criterion.1)
  refine ⟨ε,hε,q,v,hq,hv,fun t ht => ⟨(hd t ht).1,(hd t ht).2.1,?_,(hd t ht).2.2.2⟩⟩
  exact (hd t ht).2.2.1.trans (by norm_num [energy,synthetic_potential])

def strongForce : ℝ → ℝ := quadraticForce 0 1 60 1

theorem strong_potential (x : ℝ) :
    potential 4 1 1 strongForce x = 3*x^2/2+10*x^3 := by
  have ht (s : ℝ) : torque 4 1 1 strongForce s = -3*s-30*s^2 := by
    unfold torque strongForce quadraticForce
    ring
  have hp (s : ℝ) : HasDerivAt (fun y : ℝ => -3*y^2/2-10*y^3)
      (torque 4 1 1 strongForce s) s := by
    convert ((((hasDerivAt_id s).pow 2).const_mul (-3)).div_const 2).sub
      (((hasDerivAt_id s).pow 3).const_mul 10) using 1 <;> try rfl
    rw [ht]
    simp only [id_eq]
    ring
  have hc : Continuous (torque 4 1 1 strongForce) := by
    unfold torque strongForce quadraticForce
    fun_prop
  rw [potential,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hp s) (hc.intervalIntegrable 0 x)]
  norm_num
  ring

theorem tangent_only_certificate_fails :
    stiffness 4 1 (deriv strongForce 1) = 3 ∧
    (0 : ℝ) < 1-|1| *(1/5) ∧
    (1 : ℝ)*(1/10)^2/2 < 3*(1/5)^2/2 ∧
    potential 4 1 1 strongForce (-1/5) = -1/50 ∧
    energy 1 4 1 1 strongForce 0 (1/10) = 1/200 ∧
    ¬ energy 1 4 1 1 strongForce 0 (1/10) < potential 4 1 1 strongForce (-1/5) ∧
    ¬ BarrierCriterion 1 3 60 1 (1/5) 0 (1/10) := by
  have hk : stiffness 4 1 (deriv strongForce 1) = 3 := by
    rw [show strongForce = quadraticForce 0 1 60 1 from rfl,
      (quadratic_force_derivative 0 1 60 1 1).deriv]
    norm_num [stiffness]
  exact ⟨hk,by norm_num [energy,strong_potential,BarrierCriterion,budget]⟩

theorem strong_moving_solution :
    ∃ ε > 0, ∃ q v : ℝ → ℝ, q 0 = 0 ∧ v 0 = 1/10 ∧
      ∀ t ∈ Ioo (-ε) ε, q t ∈ GapDomain 1 1 ∧ Dynamics 1 4 1 1 strongForce q v t := by
  exact exists_local_trajectory 1 4 1 1 0 (1/10) strongForce
    ((quadratic_regularity 0 1 60 1).of_le (by norm_num)).contDiffOn (by norm_num)

theorem casimir_cubic_budget_matches_derived (x : ℝ) :
    |potential 4 1 1 syntheticForce x - 3 * x ^ 2 / 2| = budget 2 1 x ∧
    stiffness 4 1 (deriv syntheticForce 1) = 3 :=
  ⟨cubic_sharpness x, synthetic_stiffness⟩

theorem casimir_nonlinear_energy_matches_derived :
    ∃ ε > 0, ∃ q v : ℝ → ℝ, q 0 = 1/10 ∧ v 0 = 1/10 ∧
      ∀ t ∈ Ioo (-ε) ε, energy 1 4 1 1 syntheticForce (q t) (v t) = 61 / 3000 ∧ |q t| < 1 / 5 := by
  obtain ⟨ε, hε, q, v, hq, hv, hd⟩ := certified_moving_solution
  exact ⟨ε, hε, q, v, hq, hv, fun t ht => ⟨(hd t ht).2.2.1, (hd t ht).2.2.2⟩⟩

theorem cas_pot_w6_certified_barrier_enclosure_matches_derived (x : ℝ) :
    potential 4 1 1 syntheticForce x ∈
      Set.Icc (3 * x ^ 2 / 2 - budget 2 1 x) (3 * x ^ 2 / 2 + budget 2 1 x) ∧
    (1 : ℝ) * (1 / 10) ^ 2 / 2 + 3 * (1 / 10) ^ 2 / 2 + budget 2 1 (1 / 10) = 61 / 3000 ∧
    3 * (1 / 5 : ℝ) ^ 2 / 2 - budget 2 1 (1 / 5) = 43 / 750 ∧
    energy 1 4 1 1 syntheticForce (1 / 10) (1 / 10) <
      potential 4 1 1 syntheticForce (-1 / 5) ∧
    energy 1 4 1 1 syntheticForce (1 / 10) (1 / 10) <
      potential 4 1 1 syntheticForce (1 / 5) := by
  have hsharp := abs_le.mp (le_of_eq (cubic_sharpness x))
  have hbar := actual_barriers syntheticForce 1 4 1 1 (1 / 5) 2 (1 / 10) (1 / 10)
    (quadratic_regularity 0 1 2 1) (synthetic_uniform _)
    (by rw [synthetic_stiffness]; exact populated_criterion.1)
  refine ⟨⟨by linarith [hsharp.1], by linarith [hsharp.2]⟩,
    populated_criterion.2.1, populated_criterion.2.2,
    by simpa [neg_div] using hbar.1, hbar.2⟩

theorem cas_pot_w6_strong_curvature_breakdown_matches_derived :
    stiffness 4 1 (deriv strongForce 1) = stiffness 4 1 (deriv syntheticForce 1) ∧
    budget 60 1 (-1 / 5) = 2 / 25 ∧
    potential 4 1 1 strongForce (-1 / 5) =
      3 * (-1 / 5 : ℝ) ^ 2 / 2 - budget 60 1 (-1 / 5) ∧
    potential 4 1 1 strongForce (-1 / 5) < energy 1 4 1 1 strongForce 0 (1 / 10) ∧
    ¬ BarrierCriterion 1 3 60 1 (1 / 5) 0 (1 / 10) := by
  refine ⟨?_, by norm_num [budget], ?_, ?_, tangent_only_certificate_fails.2.2.2.2.2.2⟩
  · rw [tangent_only_certificate_fails.1, synthetic_stiffness]
  · norm_num [strong_potential, budget]
  · norm_num [strong_potential, energy]

theorem cas_pot_w1_strong_force_cubic_sharpness_matches_derived (x : ℝ) :
    |potential 4 1 1 strongForce x - 3 * x ^ 2 / 2| = budget 60 1 x ∧
    UniformCurvature strongForce 1 1 (1 / 5) 60 ∧
    potential 4 1 1 strongForce (1 / 5) =
      3 * (1 / 5 : ℝ) ^ 2 / 2 + budget 60 1 (1 / 5) ∧
    potential 4 1 1 strongForce (1 / 5) = 7 / 50 := by
  refine ⟨?_, ?_, ?_, by norm_num [strong_potential]⟩
  · rw [strong_potential]
    have he : 3 * x ^ 2 / 2 + 10 * x ^ 3 - 3 * x ^ 2 / 2 = 10 * x ^ 3 := by ring
    rw [he, abs_mul, abs_pow]
    norm_num [budget]
    ring
  · refine ⟨by norm_num, fun y _ => ?_⟩
    norm_num [strongForce, quadratic_curvature]
  · norm_num [strong_potential, budget]

theorem cas_pot_w1_budget_scaling_and_margin_matches_derived (C b q : ℝ) :
    budget C b (-q) = budget C b q ∧
    budget C b (2 * q) = 8 * budget C b q ∧
    budget 60 1 q = 30 * budget 2 1 q ∧
    (3 * (1 / 5 : ℝ) ^ 2 / 2 - budget 2 1 (1 / 5)) -
      ((1 : ℝ) * (1 / 10) ^ 2 / 2 + 3 * (1 / 10) ^ 2 / 2 + budget 2 1 (1 / 10)) =
      37 / 1000 := by
  refine ⟨by simp [budget], ?_, ?_, by norm_num [budget]⟩
  · simp only [budget, abs_mul]
    norm_num
    ring
  · simp only [budget]
    norm_num
    ring

theorem cas_pot_s991_barrier_asymmetry_and_harmonic_recovery_matches_derived :
    (∀ x : ℝ,
      (potential 4 1 1 strongForce x + potential 4 1 1 strongForce (-x)) / 2 =
        (3 / 2 : ℝ) * x ^ 2 ∧
      potential 4 1 1 strongForce x - potential 4 1 1 strongForce (-x) = 20 * x ^ 3 ∧
      potential 4 1 1 strongForce x - potential 4 1 1 strongForce (-x) =
        30 * (potential 4 1 1 syntheticForce x - potential 4 1 1 syntheticForce (-x))) ∧
    potential 4 1 1 strongForce (1 / 10) - potential 4 1 1 strongForce (-1 / 10) = (1 / 50 : ℝ) ∧
    potential 4 1 1 strongForce (1 / 10) - potential 4 1 1 strongForce (-1 / 10) ∈
      Set.Icc (1 / 100 : ℝ) (3 / 100) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [strong_potential x, strong_potential (-x), synthetic_potential x, synthetic_potential (-x)]
    refine ⟨by ring, by ring, by ring⟩
  · rw [strong_potential (1 / 10), strong_potential (-1 / 10)]
    norm_num
  · rw [strong_potential (1 / 10), strong_potential (-1 / 10)]
    constructor <;> norm_num

theorem cas_pot_s991_critical_curvature_threshold_and_strong_energy_matches_derived :
    (∀ C : ℝ, BarrierCriterion 1 3 C 1 (1 / 5) 0 (1 / 10) ↔ C < 165 / 4) ∧
    (2 : ℝ) ∈ Set.Icc (0 : ℝ) (165 / 4) ∧
    BarrierCriterion 1 3 2 1 (1 / 5) 0 (1 / 10) ∧
    (60 : ℝ) ∉ Set.Icc (0 : ℝ) (165 / 4) := by
  refine ⟨?_, ?_, by norm_num [BarrierCriterion, budget], ?_⟩
  · intro C
    simp only [BarrierCriterion, budget]
    constructor
    · intro h
      have h2 := h.2
      norm_num at h2
      linarith
    · intro hC
      refine ⟨by norm_num, ?_⟩
      norm_num
      linarith
  · constructor <;> norm_num
  · intro h
    linarith [h.2]

theorem cas_pot_s995_strong_vs_synthetic_potential_interpolation_matches_derived :
    (∀ x : ℝ,
      30 * potential 4 1 1 syntheticForce x - potential 4 1 1 strongForce x =
        29 * (3 * x ^ 2 / 2) ∧
      potential 4 1 1 strongForce x - potential 4 1 1 syntheticForce x =
        (29 / 3 : ℝ) * x ^ 3) ∧
    potential 4 1 1 strongForce (1 / 10) = 1 / 40 ∧
    potential 4 1 1 strongForce (1 / 10) - potential 4 1 1 syntheticForce (1 / 10) =
      29 / 3000 ∧
    potential 4 1 1 strongForce (1 / 10) - potential 4 1 1 syntheticForce (1 / 10) ∈
      Set.Icc (9 / 1000 : ℝ) (1 / 100) := by
  refine ⟨?_, by norm_num [strong_potential],
    by norm_num [strong_potential, synthetic_potential],
    by norm_num [strong_potential, synthetic_potential, Set.mem_Icc]⟩
  intro x
  rw [synthetic_potential x, strong_potential x]
  exact ⟨by ring, by ring⟩

theorem cas_pot_s995_displaced_critical_curvature_threshold_matches_derived :
    (∀ C : ℝ, BarrierCriterion 1 3 C 1 (1 / 5) (1 / 10) (1 / 10) ↔ C < 80 / 3) ∧
    (3 * (1 / 5 : ℝ) ^ 2 / 2 - budget 2 1 (1 / 5)) /
      ((1 : ℝ) * (1 / 10) ^ 2 / 2 + 3 * (1 / 10) ^ 2 / 2 + budget 2 1 (1 / 10)) =
      172 / 61 ∧
    (3 * (1 / 5 : ℝ) ^ 2 / 2 - budget 2 1 (1 / 5)) /
      ((1 : ℝ) * (1 / 10) ^ 2 / 2 + 3 * (1 / 10) ^ 2 / 2 + budget 2 1 (1 / 10)) ∈
      Set.Icc (14 / 5 : ℝ) 3 ∧
    (2 : ℝ) ∈ Set.Icc (0 : ℝ) (80 / 3) ∧
    (60 : ℝ) ∉ Set.Icc (0 : ℝ) (80 / 3) := by
  refine ⟨?_, by norm_num [budget], by norm_num [budget, Set.mem_Icc],
    by norm_num [Set.mem_Icc], by norm_num [Set.mem_Icc]⟩
  intro C
  simp only [BarrierCriterion, budget]
  constructor
  · intro h
    have h2 := h.2
    norm_num at h2
    linarith
  · intro hC
    refine ⟨by norm_num, ?_⟩
    norm_num
    linarith

theorem cas_pot_s999_strong_saddle_escape_and_budget_linearity_matches_derived :
    potential 4 1 1 strongForce (-1 / 10) = 1 / 200 ∧
    (∀ u : ℝ,
      potential 4 1 1 strongForce (-1 / 10) - potential 4 1 1 strongForce (-1 / 10 + u) =
        3 * u ^ 2 / 2 - 10 * u ^ 3) ∧
    (∀ C₁ C₂ b q : ℝ, budget (C₁ + C₂) b q = budget C₁ b q + budget C₂ b q) ∧
    potential 4 1 1 syntheticForce (-3) / potential 4 1 1 strongForce (-1 / 10) = 900 ∧
    potential 4 1 1 strongForce (-1 / 10) ∈ Set.Icc (4 / 1000 : ℝ) (6 / 1000) := by
  refine ⟨by norm_num [strong_potential], ?_, ?_,
    by norm_num [synthetic_potential, strong_potential],
    by norm_num [strong_potential, Set.mem_Icc]⟩
  · intro u
    rw [strong_potential (-1 / 10), strong_potential (-1 / 10 + u)]
    ring
  · intro C₁ C₂ b q
    unfold budget
    ring

theorem cas_pot_s999_initial_velocity_threshold_and_budget_ratio_matches_derived :
    (∀ v0 : ℝ, BarrierCriterion 1 3 2 1 (1 / 5) (1 / 10) v0 ↔ v0 ^ 2 < 21 / 250) ∧
    ((3 * (1 / 5 : ℝ) ^ 2 / 2 - budget 2 1 (1 / 5)) -
      (3 * (1 / 10 : ℝ) ^ 2 / 2 + budget 2 1 (1 / 10))) = 21 / 500 ∧
    ((1 : ℝ) * (1 / 10) ^ 2 / 2) / (21 / 500) = 5 / 42 ∧
    (((1 : ℝ) * (1 / 10) ^ 2 / 2) / (21 / 500)) ∈ Set.Icc (11 / 100 : ℝ) (12 / 100) := by
  refine ⟨?_, by norm_num [budget], by norm_num, by norm_num [Set.mem_Icc]⟩
  intro v0
  simp only [BarrierCriterion, budget]
  constructor
  · intro h
    have h2 := h.2
    norm_num at h2
    linarith
  · intro hv
    refine ⟨by norm_num, ?_⟩
    norm_num
    linarith

theorem cas_pot_s1003_dyadic_strong_potential_and_barrier_sum_matches_derived :
    (∀ x : ℝ,
      8 * potential 4 1 1 strongForce x - potential 4 1 1 strongForce (2 * x) =
        6 * x ^ 2 ∧
      potential 4 1 1 strongForce x + potential 4 1 1 strongForce (-x) =
        3 * x ^ 2) ∧
    potential 4 1 1 strongForce (1 / 5) + potential 4 1 1 strongForce (-1 / 5) = 3 / 25 ∧
    potential 4 1 1 strongForce (1 / 5) + potential 4 1 1 strongForce (-1 / 5) ∈
      Set.Icc (11 / 100 : ℝ) (13 / 100) := by
  refine ⟨?_, by norm_num [strong_potential], by norm_num [strong_potential, Set.mem_Icc]⟩
  intro x
  rw [strong_potential x, strong_potential (2 * x), strong_potential (-x)]
  exact ⟨by ring, by ring⟩

theorem cas_pot_s1003_zero_velocity_curvature_threshold_and_ratio_matches_derived :
    (∀ C : ℝ, BarrierCriterion 1 3 C 1 (1 / 5) (1 / 10) 0 ↔ C < 30) ∧
    ((30 : ℝ) - 80 / 3) = 10 / 3 ∧
    (30 : ℝ) / (80 / 3) = 9 / 8 ∧
    ((30 : ℝ) / (80 / 3)) ∈ Set.Icc (11 / 10 : ℝ) (6 / 5) := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num [Set.mem_Icc]⟩
  intro C
  simp only [BarrierCriterion, budget]
  constructor
  · intro h
    have h2 := h.2
    norm_num at h2
    linarith
  · intro hC
    refine ⟨by norm_num, ?_⟩
    norm_num
    linarith

theorem cas_pot_s1007_triadic_strong_potential_and_asymmetry_ratio_matches_derived :
    (∀ x : ℝ,
      27 * potential 4 1 1 strongForce x - potential 4 1 1 strongForce (3 * x) =
        27 * x ^ 2 ∧
      potential 4 1 1 strongForce x - potential 4 1 1 strongForce (-x) =
        20 * x ^ 3) ∧
    potential 4 1 1 strongForce (1 / 10) - potential 4 1 1 strongForce (-1 / 10) = 1 / 50 ∧
    potential 4 1 1 strongForce (1 / 10) / potential 4 1 1 strongForce (-1 / 10) = 5 ∧
    potential 4 1 1 strongForce (1 / 10) / potential 4 1 1 strongForce (-1 / 10) ∈
      Set.Icc (9 / 2 : ℝ) (11 / 2) := by
  refine ⟨?_, by norm_num [strong_potential],
    by norm_num [strong_potential],
    by norm_num [strong_potential, Set.mem_Icc]⟩
  intro x
  rw [strong_potential x, strong_potential (3 * x), strong_potential (-x)]
  exact ⟨by ring, by ring⟩

theorem cas_pot_s1007_centered_velocity_threshold_and_headroom_ratio_matches_derived :
    (∀ v0 : ℝ, BarrierCriterion 1 3 2 1 (1 / 5) 0 v0 ↔ v0 ^ 2 < 43 / 375) ∧
    ((43 : ℝ) / 375) - (21 / 250) = 23 / 750 ∧
    ((43 : ℝ) / 375) / (21 / 250) = 86 / 63 ∧
    (((43 : ℝ) / 375) / (21 / 250)) ∈ Set.Icc (13 / 10 : ℝ) (7 / 5) := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num [Set.mem_Icc]⟩
  intro v0
  simp only [BarrierCriterion, budget]
  constructor
  · intro h
    have h2 := h.2
    norm_num at h2
    linarith
  · intro hv
    refine ⟨by norm_num, ?_⟩
    norm_num
    linarith

theorem cas_pot_s1011_quartic_str_matches_derived :
    (∀ C x : ℝ,
      64 * potential 4 1 1 strongForce x - potential 4 1 1 strongForce (4 * x) =
        72 * x ^ 2 ∧
      budget (3 * C) 1 x = 3 * budget C 1 x) ∧
    potential 4 1 1 strongForce (1 / 5) / potential 4 1 1 strongForce (1 / 10) = 28 / 5 ∧
    potential 4 1 1 strongForce (1 / 5) / potential 4 1 1 strongForce (1 / 10) ∈
      Set.Icc (11 / 2 : ℝ) (6 : ℝ) := by
  refine ⟨?_,
    by norm_num [strong_potential],
    by norm_num [strong_potential, Set.mem_Icc]⟩
  intro C x
  rw [strong_potential x, strong_potential (4 * x)]
  unfold budget
  exact ⟨by ring, by ring⟩

theorem cas_pot_s1011_neg_init_matches_derived :
    (∀ C : ℝ, BarrierCriterion 1 3 C 1 (1 / 5) (-1 / 10) (1 / 10) ↔ C < 80 / 3) ∧
    BarrierCriterion 1 3 2 1 (1 / 5) (-1 / 10) (1 / 10) ∧
    (80 / 3 : ℝ) ∈ Set.Icc (26 : ℝ) 27 := by
  refine ⟨?_, ⟨by norm_num, by norm_num [budget]⟩, by norm_num [Set.mem_Icc]⟩
  intro C
  simp only [BarrierCriterion, budget]
  constructor
  · intro h
    have h2 := h.2
    norm_num at h2
    linarith
  · intro hC
    refine ⟨by norm_num, ?_⟩
    norm_num
    linarith

example : budget 2 1 (-1/5) = (1/375 : ℝ) := by norm_num [budget]
assert_pure_kernel cubic_sharpness
assert_pure_kernel populated_criterion
assert_pure_kernel certified_moving_solution
assert_pure_kernel strong_potential
assert_pure_kernel tangent_only_certificate_fails
assert_pure_kernel strong_moving_solution
assert_pure_kernel casimir_cubic_budget_matches_derived
assert_pure_kernel casimir_nonlinear_energy_matches_derived
assert_pure_kernel cas_pot_w6_certified_barrier_enclosure_matches_derived
assert_pure_kernel cas_pot_w6_strong_curvature_breakdown_matches_derived
assert_pure_kernel cas_pot_w1_strong_force_cubic_sharpness_matches_derived
assert_pure_kernel cas_pot_w1_budget_scaling_and_margin_matches_derived
assert_pure_kernel cas_pot_s991_barrier_asymmetry_and_harmonic_recovery_matches_derived
assert_pure_kernel cas_pot_s991_critical_curvature_threshold_and_strong_energy_matches_derived
assert_pure_kernel cas_pot_s995_strong_vs_synthetic_potential_interpolation_matches_derived
assert_pure_kernel cas_pot_s995_displaced_critical_curvature_threshold_matches_derived
assert_pure_kernel cas_pot_s999_strong_saddle_escape_and_budget_linearity_matches_derived
assert_pure_kernel cas_pot_s999_initial_velocity_threshold_and_budget_ratio_matches_derived
assert_pure_kernel cas_pot_s1003_dyadic_strong_potential_and_barrier_sum_matches_derived
assert_pure_kernel cas_pot_s1003_zero_velocity_curvature_threshold_and_ratio_matches_derived
assert_pure_kernel cas_pot_s1007_triadic_strong_potential_and_asymmetry_ratio_matches_derived
assert_pure_kernel cas_pot_s1007_centered_velocity_threshold_and_headroom_ratio_matches_derived
assert_pure_kernel cas_pot_s1011_quartic_str_matches_derived
assert_pure_kernel cas_pot_s1011_neg_init_matches_derived

end PhysProof.CasimirPotentialBridge
