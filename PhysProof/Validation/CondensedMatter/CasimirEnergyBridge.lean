import PhysProof.Physics.CondensedMatter.TorsionalEnergy

/-! Synthetic inhabitation, with old observations preserved — The ideal force law used in this control is polynomial. -/

noncomputable section
namespace PhysProof.CasimirEnergyBridge
open Set TorsionalResonance TorsionalFiniteMotion TorsionalEnergy

def syntheticForce : ℝ → ℝ := quadraticForce 0 1 2 1

lemma synthetic_regular : ContDiffOn ℝ 1 syntheticForce (Ioi 0) :=
  ((quadratic_regularity 0 1 2 1).of_le (by norm_num)).contDiffOn

lemma synthetic_torque (x : ℝ) : torque 4 1 1 syntheticForce x = -3*x-x^2 := by
  unfold torque syntheticForce quadraticForce
  ring

theorem synthetic_potential (x : ℝ) :
    potential 4 1 1 syntheticForce x = 3*x^2/2+x^3/3 := by
  have hp (s : ℝ) : HasDerivAt (fun y : ℝ => -3*y^2/2-y^3/3)
      (torque 4 1 1 syntheticForce s) s := by
    convert ((((hasDerivAt_id s).pow 2).const_mul (-3)).div_const 2).sub
      (((hasDerivAt_id s).pow 3).div_const 3) using 1 <;> try rfl
    rw [synthetic_torque]
    simp only [id_eq]
    ring
  have hc : Continuous (torque 4 1 1 syntheticForce) := by
    unfold torque syntheticForce quadraticForce
    fun_prop
  rw [potential, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hp s) (hc.intervalIntegrable 0 x)]
  norm_num
  ring

theorem populated_barriers :
    energy 1 4 1 1 syntheticForce (1/10) (1/10) = 61/3000 ∧
    potential 4 1 1 syntheticForce (-1/5) = 43/750 ∧
    potential 4 1 1 syntheticForce (1/5) = 47/750 ∧
    (61/3000 : ℝ) < min (43/750) (47/750) := by
  norm_num [energy, synthetic_potential]

theorem nonlinear_confined_solution :
    ∃ ε > 0, ∃ q v : ℝ → ℝ, q 0 = 1/10 ∧ v 0 = 1/10 ∧
      ∀ t ∈ Ioo (-ε) ε,
        q t ∈ GapDomain 1 1 ∧ Dynamics 1 4 1 1 syntheticForce q v t ∧
        energy 1 4 1 1 syntheticForce (q t) (v t) = 61/3000 ∧ |q t| < 1/5 := by
  obtain ⟨ε,hε,q,v,hq,hv,hd⟩ := exists_local_trajectory 1 4 1 1 (1/10) (1/10)
    syntheticForce synthetic_regular (by norm_num)
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := by constructor <;> linarith
  have he := energy_conserved 1 4 1 1 (-ε) ε syntheticForce q v
    (by norm_num) (by norm_num) synthetic_regular.continuousOn h0 hd
  have hb := barrier_confinement 1 4 1 1 (-ε) ε (1/5) syntheticForce q v
    (by norm_num) (by norm_num) synthetic_regular.continuousOn h0 hd
    (by norm_num [hq])
    (by norm_num [hq,hv,energy,synthetic_potential])
    (by norm_num [hq,hv,energy,synthetic_potential])
  refine ⟨ε,hε,q,v,hq,hv,fun t ht => ⟨(hd t ht).1,(hd t ht).2,?_,hb t ht⟩⟩
  exact (he t ht).trans (by norm_num [hq,hv,energy,synthetic_potential])

theorem tangent_model_fails (q v : ℝ → ℝ) (hq : q 0 = 1 / 10)
    (hd : Dynamics 1 4 1 1 syntheticForce q v 0) :
    ¬ OscillatorAt 1 3 q v 0 := by
  intro hlin
  have he := hd.2.unique hlin.2
  norm_num [synthetic_torque,hq] at he

theorem kinematics_not_conservation :
    HasDerivAt (fun t : ℝ => t) 1 (1/10) ∧
    energy 1 4 1 1 syntheticForce (1/10) 1 - energy 1 4 1 1 syntheticForce 0 1 =
      23/1500 := by
  exact ⟨hasDerivAt_id _, by norm_num [energy,synthetic_potential]⟩

theorem casimir_energy_conservation_matches_derived (x : ℝ) :
    potential 4 1 1 syntheticForce x = 3 * x ^ 2 / 2 + x ^ 3 / 3 ∧
    energy 1 4 1 1 syntheticForce (1/10) (1/10) = 61 / 3000 :=
  ⟨synthetic_potential x, populated_barriers.1⟩

theorem casimir_harmonic_confinement_matches_derived :
    ∃ ε > 0, ∃ q v : ℝ → ℝ, q 0 = 1/10 ∧ v 0 = 1/10 ∧
      ∀ t ∈ Ioo (-ε) ε,
        q t ∈ GapDomain 1 1 ∧ Dynamics 1 4 1 1 syntheticForce q v t ∧
        energy 1 4 1 1 syntheticForce (q t) (v t) <
          min (potential 4 1 1 syntheticForce (-1/5)) (potential 4 1 1 syntheticForce (1/5)) ∧
        |q t| < 1/5 := by
  obtain ⟨ε, hε, q, v, hq, hv, hd⟩ := nonlinear_confined_solution
  refine ⟨ε, hε, q, v, hq, hv, fun t ht => ⟨(hd t ht).1, (hd t ht).2.1, ?_, (hd t ht).2.2.2⟩⟩
  rw [(hd t ht).2.2.1, populated_barriers.2.1, populated_barriers.2.2.1]
  exact populated_barriers.2.2.2

theorem cas_eng_w6_barrier_asymmetry_matches_derived :
    potential 4 1 1 syntheticForce (1/5) -
      potential 4 1 1 syntheticForce (-1/5) = 2 / 375 ∧
    potential 4 1 1 syntheticForce (-1/5) -
      energy 1 4 1 1 syntheticForce (1/10) (1/10) = 37 / 1000 ∧
    potential 4 1 1 syntheticForce (1/5) -
      energy 1 4 1 1 syntheticForce (1/10) (1/10) = 127 / 3000 ∧
    energy 1 4 1 1 syntheticForce (1/10) (1/10) ∈
      Set.Icc (0 : ℝ) (potential 4 1 1 syntheticForce (-1/5)) := by
  norm_num [energy, synthetic_potential, Set.mem_Icc]

theorem cas_eng_w6_initial_acceleration_defect_matches_derived
    (q v : ℝ → ℝ) (hq : q 0 = 1 / 10)
    (hd : Dynamics 1 4 1 1 syntheticForce q v 0) :
    deriv v 0 = -31 / 100 ∧
    deriv v 0 - (-stiffness 4 1 1 * q 0) = -1 / 100 ∧
    ¬ OscillatorAt 1 3 q v 0 := by
  have hinert := dynamics_inertial 1 4 1 1 syntheticForce q v 0 (by norm_num) hd
  rw [one_mul, synthetic_torque, hq] at hinert
  have hdv : deriv v 0 = -31 / 100 := by linarith
  refine ⟨hdv, ?_, tangent_model_fails q v hq hd⟩
  rw [hdv, hq]
  norm_num [stiffness]

theorem cas_eng_w1_torque_potential_antiderivative_matches_derived (x : ℝ) :
    potential 4 1 1 syntheticForce x - potential 4 1 1 syntheticForce (-x) = 2 * x ^ 3 / 3 ∧
    (potential 4 1 1 syntheticForce x + potential 4 1 1 syntheticForce (-x)) / 2 =
      stiffness 4 1 1 * x ^ 2 / 2 ∧
    torque 4 1 1 syntheticForce x + torque 4 1 1 syntheticForce (-x) = -2 * x ^ 2 ∧
    HasDerivAt (potential 4 1 1 syntheticForce) (-torque 4 1 1 syntheticForce (1 / 10)) (1 / 10) := by
  refine ⟨?_, ?_, ?_,
    potential_derivative 4 1 1 (1 / 10) syntheticForce synthetic_regular.continuousOn
      (by norm_num) (by norm_num [GapDomain])⟩
  · rw [synthetic_potential x, synthetic_potential (-x)]; ring
  · rw [synthetic_potential x, synthetic_potential (-x)]; norm_num [stiffness]; ring
  · rw [synthetic_torque x, synthetic_torque (-x)]; ring

theorem cas_eng_w1_kinematic_power_defect_matches_derived :
    energy 1 4 1 1 syntheticForce (1 / 10) 0 = 46 / 3000 ∧
    energy 1 4 1 1 syntheticForce 0 (1 / 10) = 1 / 200 ∧
    energy 1 4 1 1 syntheticForce (1 / 10) (1 / 10) =
      energy 1 4 1 1 syntheticForce 0 (1 / 10) +
        energy 1 4 1 1 syntheticForce (1 / 10) 0 ∧
    energy 1 4 1 1 syntheticForce (1 / 10) 1 -
      energy 1 4 1 1 syntheticForce 0 1 = 23 / 1500 ∧
    ∀ (q v : ℝ → ℝ) (t : ℝ), q t ∈ GapDomain 1 1 →
      Dynamics 1 4 1 1 syntheticForce q v t →
      HasDerivAt (fun s => energy 1 4 1 1 syntheticForce (q s) (v s)) 0 t := by
  refine ⟨by norm_num [energy, synthetic_potential],
    by norm_num [energy, synthetic_potential],
    by norm_num [energy, synthetic_potential],
    kinematics_not_conservation.2,
    fun q v t hg hd => energy_derivative 1 4 1 1 syntheticForce q v t
      (by norm_num) (by norm_num) synthetic_regular.continuousOn hg hd⟩

theorem cas_eng_s991_energy_decomposition_and_velocity_bound_matches_derived :
    (∀ q v : ℝ,
      energy 1 4 1 1 syntheticForce q v - (v ^ 2 / 2 + 3 * q ^ 2 / 2) = q ^ 3 / 3) ∧
    (∀ v : ℝ,
      energy 1 4 1 1 syntheticForce 0 v = 61 / 3000 →
      v ^ 2 = 61 / 1500 ∧ v ^ 2 ∈ Set.Icc (4 / 100 : ℝ) (41 / 1000)) ∧
    potential 4 1 1 syntheticForce (1 / 10) = 23 / 1500 ∧
    potential 4 1 1 syntheticForce (1 / 10) ∈ Set.Icc (15 / 1000 : ℝ) (16 / 1000) := by
  refine ⟨?_, ?_, by norm_num [synthetic_potential],
    by norm_num [synthetic_potential, Set.mem_Icc]⟩
  · intro q v
    rw [energy, synthetic_potential]
    ring
  · intro v hv
    rw [energy, synthetic_potential] at hv
    have hv2 : v ^ 2 = 61 / 1500 := by linarith
    refine ⟨hv2, ?_⟩
    rw [hv2]
    norm_num [Set.mem_Icc]

theorem cas_eng_s991_turning_point_torque_and_barrier_ratio_matches_derived (x : ℝ) :
    3 * potential 4 1 1 syntheticForce x +
      x * torque 4 1 1 syntheticForce x = 3 * x ^ 2 / 2 ∧
    torque 4 1 1 syntheticForce (1 / 5) = -16 / 25 ∧
    torque 4 1 1 syntheticForce (-1 / 5) = 14 / 25 ∧
    potential 4 1 1 syntheticForce (1 / 5) /
      potential 4 1 1 syntheticForce (-1 / 5) = 47 / 43 ∧
    potential 4 1 1 syntheticForce (1 / 5) /
      potential 4 1 1 syntheticForce (-1 / 5) ∈ Set.Icc (1 : ℝ) (11 / 10) := by
  refine ⟨?_, by norm_num [synthetic_torque], by norm_num [synthetic_torque],
    by norm_num [synthetic_potential], by norm_num [synthetic_potential, Set.mem_Icc]⟩
  rw [synthetic_potential x, synthetic_torque x]
  ring

theorem cas_eng_s995_opposite_initial_state_energy_split_matches_derived :
    (∀ q v : ℝ,
      energy 1 4 1 1 syntheticForce q v - energy 1 4 1 1 syntheticForce (-q) v =
        2 * q ^ 3 / 3 ∧
      (energy 1 4 1 1 syntheticForce q v + energy 1 4 1 1 syntheticForce (-q) v) / 2 =
        v ^ 2 / 2 + 3 * q ^ 2 / 2) ∧
    energy 1 4 1 1 syntheticForce (-1 / 10) (1 / 10) = 59 / 3000 ∧
    energy 1 4 1 1 syntheticForce (1 / 10) (1 / 10) -
      energy 1 4 1 1 syntheticForce (-1 / 10) (1 / 10) = 1 / 1500 ∧
    energy 1 4 1 1 syntheticForce (-1 / 10) (1 / 10) ∈
      Set.Icc (19 / 1000 : ℝ) (20 / 1000) := by
  refine ⟨?_, by norm_num [energy, synthetic_potential],
    by norm_num [energy, synthetic_potential],
    by norm_num [energy, synthetic_potential, Set.mem_Icc]⟩
  intro q v
  rw [energy, energy, synthetic_potential q, synthetic_potential (-q)]
  exact ⟨by ring, by ring⟩

theorem cas_eng_s995_barrier_torque_work_identity_matches_derived (x : ℝ) :
    6 * potential 4 1 1 syntheticForce x +
      (2 * x + 3) * torque 4 1 1 syntheticForce x = -9 * x ∧
    (potential 4 1 1 syntheticForce (-1 / 5) +
      potential 4 1 1 syntheticForce (1 / 5)) / 2 = 3 / 50 ∧
    energy 1 4 1 1 syntheticForce (1 / 10) (1 / 10) /
      ((potential 4 1 1 syntheticForce (-1 / 5) +
        potential 4 1 1 syntheticForce (1 / 5)) / 2) = 61 / 180 ∧
    energy 1 4 1 1 syntheticForce (1 / 10) (1 / 10) /
      ((potential 4 1 1 syntheticForce (-1 / 5) +
        potential 4 1 1 syntheticForce (1 / 5)) / 2) ∈
      Set.Icc (1 / 3 : ℝ) (7 / 20) := by
  refine ⟨?_, by norm_num [synthetic_potential],
    by norm_num [energy, synthetic_potential],
    by norm_num [energy, synthetic_potential, Set.mem_Icc]⟩
  rw [synthetic_potential x, synthetic_torque x]
  ring

theorem cas_eng_s999_dyadic_displacement_potential_and_torque_matches_derived :
    (∀ x : ℝ,
      8 * potential 4 1 1 syntheticForce x - potential 4 1 1 syntheticForce (2 * x) =
        6 * x ^ 2 ∧
      torque 4 1 1 syntheticForce (2 * x) - 4 * torque 4 1 1 syntheticForce x =
        6 * x) ∧
    8 * potential 4 1 1 syntheticForce (1 / 10) - potential 4 1 1 syntheticForce (1 / 5) =
      3 / 50 ∧
    potential 4 1 1 syntheticForce (1 / 5) / potential 4 1 1 syntheticForce (1 / 10) =
      94 / 23 ∧
    potential 4 1 1 syntheticForce (1 / 5) / potential 4 1 1 syntheticForce (1 / 10) ∈
      Set.Icc (4 : ℝ) (21 / 5) := by
  refine ⟨?_, by norm_num [synthetic_potential],
    by norm_num [synthetic_potential],
    by norm_num [synthetic_potential, Set.mem_Icc]⟩
  intro x
  rw [synthetic_potential x, synthetic_potential (2 * x),
      synthetic_torque x, synthetic_torque (2 * x)]
  exact ⟨by ring, by ring⟩

theorem cas_eng_s999_saddle_escape_energy_and_barrier_gap_matches_derived :
    torque 4 1 1 syntheticForce (-3) = 0 ∧
    potential 4 1 1 syntheticForce (-3) = 9 / 2 ∧
    (∀ u : ℝ,
      potential 4 1 1 syntheticForce (-3) - potential 4 1 1 syntheticForce (-3 + u) =
        3 * u ^ 2 / 2 - u ^ 3 / 3) ∧
    energy 1 4 1 1 syntheticForce (1 / 10) (1 / 10) /
      potential 4 1 1 syntheticForce (-3) = 61 / 13500 ∧
    energy 1 4 1 1 syntheticForce (1 / 10) (1 / 10) /
      potential 4 1 1 syntheticForce (-3) ∈
      Set.Icc (4 / 1000 : ℝ) (5 / 1000) := by
  refine ⟨by norm_num [synthetic_torque], by norm_num [synthetic_potential], ?_,
    by norm_num [energy, synthetic_potential],
    by norm_num [energy, synthetic_potential, Set.mem_Icc]⟩
  intro u
  rw [synthetic_potential (-3), synthetic_potential (-3 + u)]
  ring

theorem cas_eng_s1003_triadic_displacement_potential_and_torque_matches_derived :
    (∀ x : ℝ,
      27 * potential 4 1 1 syntheticForce x - potential 4 1 1 syntheticForce (3 * x) =
        27 * x ^ 2 ∧
      torque 4 1 1 syntheticForce (3 * x) - 9 * torque 4 1 1 syntheticForce x =
        18 * x) ∧
    potential 4 1 1 syntheticForce (-1 / 10) = 11 / 750 ∧
    potential 4 1 1 syntheticForce (1 / 10) /
      potential 4 1 1 syntheticForce (-1 / 10) = 23 / 22 ∧
    potential 4 1 1 syntheticForce (1 / 10) /
      potential 4 1 1 syntheticForce (-1 / 10) ∈
      Set.Icc (1 : ℝ) (11 / 10) := by
  refine ⟨?_, by norm_num [synthetic_potential],
    by norm_num [synthetic_potential],
    by norm_num [synthetic_potential, Set.mem_Icc]⟩
  intro x
  rw [synthetic_potential x, synthetic_potential (3 * x),
      synthetic_torque x, synthetic_torque (3 * x)]
  exact ⟨by ring, by ring⟩

theorem cas_eng_s1003_kinetic_scaling_and_barrier_margin_ratio_matches_derived :
    (∀ q v : ℝ,
      energy 1 4 1 1 syntheticForce q (2 * v) - energy 1 4 1 1 syntheticForce q v =
        3 * v ^ 2 / 2 ∧
      energy 1 4 1 1 syntheticForce q (-v) = energy 1 4 1 1 syntheticForce q v) ∧
    (potential 4 1 1 syntheticForce (1 / 5) -
      energy 1 4 1 1 syntheticForce (1 / 10) (1 / 10)) /
    (potential 4 1 1 syntheticForce (-1 / 5) -
      energy 1 4 1 1 syntheticForce (1 / 10) (1 / 10)) = 127 / 111 ∧
    (potential 4 1 1 syntheticForce (1 / 5) -
      energy 1 4 1 1 syntheticForce (1 / 10) (1 / 10)) /
    (potential 4 1 1 syntheticForce (-1 / 5) -
      energy 1 4 1 1 syntheticForce (1 / 10) (1 / 10)) ∈
      Set.Icc (11 / 10 : ℝ) (6 / 5) := by
  refine ⟨?_, by norm_num [energy, synthetic_potential],
    by norm_num [energy, synthetic_potential, Set.mem_Icc]⟩
  intro q v
  unfold energy
  exact ⟨by ring, by ring⟩

theorem cas_eng_s1007_quartic_displacement_potential_and_torque_matches_derived :
    (∀ x : ℝ,
      64 * potential 4 1 1 syntheticForce x - potential 4 1 1 syntheticForce (4 * x) =
        72 * x ^ 2 ∧
      16 * torque 4 1 1 syntheticForce x - torque 4 1 1 syntheticForce (4 * x) =
        -36 * x) ∧
    potential 4 1 1 syntheticForce (1 / 5) - potential 4 1 1 syntheticForce (-1 / 5) =
      2 / 375 ∧
    potential 4 1 1 syntheticForce (1 / 5) /
      potential 4 1 1 syntheticForce (-1 / 5) = 47 / 43 ∧
    potential 4 1 1 syntheticForce (1 / 5) /
      potential 4 1 1 syntheticForce (-1 / 5) ∈
      Set.Icc (1 : ℝ) (11 / 10) := by
  refine ⟨?_, by norm_num [synthetic_potential],
    by norm_num [synthetic_potential],
    by norm_num [synthetic_potential, Set.mem_Icc]⟩
  intro x
  rw [synthetic_potential x, synthetic_potential (4 * x),
      synthetic_torque x, synthetic_torque (4 * x)]
  exact ⟨by ring, by ring⟩

theorem cas_eng_s1007_triadic_velocity_energy_shift_and_rest_ratio_matches_derived :
    (∀ q v : ℝ,
      energy 1 4 1 1 syntheticForce q (3 * v) - energy 1 4 1 1 syntheticForce q v =
        4 * v ^ 2 ∧
      energy 1 4 1 1 syntheticForce q (2 * v) -
        2 * energy 1 4 1 1 syntheticForce q v +
        energy 1 4 1 1 syntheticForce q 0 = v ^ 2) ∧
    energy 1 4 1 1 syntheticForce (1 / 10) (1 / 10) /
      energy 1 4 1 1 syntheticForce (1 / 10) 0 = 61 / 46 ∧
    energy 1 4 1 1 syntheticForce (1 / 10) (1 / 10) /
      energy 1 4 1 1 syntheticForce (1 / 10) 0 ∈
      Set.Icc (13 / 10 : ℝ) (7 / 5) := by
  refine ⟨?_, by norm_num [energy, synthetic_potential],
    by norm_num [energy, synthetic_potential, Set.mem_Icc]⟩
  intro q v
  unfold energy
  exact ⟨by ring, by ring⟩

theorem cas_eng_s1011_quintic_pot_matches_derived :
    (∀ x : ℝ,
      125 * potential 4 1 1 syntheticForce x - potential 4 1 1 syntheticForce (5 * x) =
        150 * x ^ 2 ∧
      25 * torque 4 1 1 syntheticForce x - torque 4 1 1 syntheticForce (5 * x) =
        -60 * x) ∧
    potential 4 1 1 syntheticForce (1 / 5) + potential 4 1 1 syntheticForce (-1 / 5) =
      3 / 25 ∧
    potential 4 1 1 syntheticForce (1 / 5) + potential 4 1 1 syntheticForce (-1 / 5) ∈
      Set.Icc (11 / 100 : ℝ) (13 / 100) := by
  refine ⟨?_, by norm_num [synthetic_potential],
    by norm_num [synthetic_potential, Set.mem_Icc]⟩
  intro x
  rw [synthetic_potential x, synthetic_potential (5 * x),
      synthetic_torque x, synthetic_torque (5 * x)]
  exact ⟨by ring, by ring⟩

theorem cas_eng_s1011_quartic_vel_matches_derived :
    (∀ q v : ℝ,
      energy 1 4 1 1 syntheticForce q (4 * v) - energy 1 4 1 1 syntheticForce q v =
        15 * v ^ 2 / 2 ∧
      energy 1 4 1 1 syntheticForce q (3 * v) -
        3 * energy 1 4 1 1 syntheticForce q (2 * v) +
        3 * energy 1 4 1 1 syntheticForce q v -
        energy 1 4 1 1 syntheticForce q 0 = 0) ∧
    energy 1 4 1 1 syntheticForce (1 / 10) (1 / 5) = 53 / 1500 ∧
    energy 1 4 1 1 syntheticForce (1 / 10) (1 / 5) ∈
      Set.Icc (35 / 1000 : ℝ) (36 / 1000) := by
  refine ⟨?_, by norm_num [energy, synthetic_potential],
    by norm_num [energy, synthetic_potential, Set.mem_Icc]⟩
  intro q v
  unfold energy
  exact ⟨by ring, by ring⟩

example : (0 : ℝ) < 1-1*(1/10) := by norm_num
assert_pure_kernel synthetic_potential
assert_pure_kernel populated_barriers
assert_pure_kernel nonlinear_confined_solution
assert_pure_kernel tangent_model_fails
assert_pure_kernel kinematics_not_conservation
assert_pure_kernel casimir_energy_conservation_matches_derived
assert_pure_kernel casimir_harmonic_confinement_matches_derived
assert_pure_kernel cas_eng_w6_barrier_asymmetry_matches_derived
assert_pure_kernel cas_eng_w6_initial_acceleration_defect_matches_derived
assert_pure_kernel cas_eng_w1_torque_potential_antiderivative_matches_derived
assert_pure_kernel cas_eng_w1_kinematic_power_defect_matches_derived
assert_pure_kernel cas_eng_s991_energy_decomposition_and_velocity_bound_matches_derived
assert_pure_kernel cas_eng_s991_turning_point_torque_and_barrier_ratio_matches_derived
assert_pure_kernel cas_eng_s995_opposite_initial_state_energy_split_matches_derived
assert_pure_kernel cas_eng_s995_barrier_torque_work_identity_matches_derived
assert_pure_kernel cas_eng_s999_dyadic_displacement_potential_and_torque_matches_derived
assert_pure_kernel cas_eng_s999_saddle_escape_energy_and_barrier_gap_matches_derived
assert_pure_kernel cas_eng_s1003_triadic_displacement_potential_and_torque_matches_derived
assert_pure_kernel cas_eng_s1003_kinetic_scaling_and_barrier_margin_ratio_matches_derived
assert_pure_kernel cas_eng_s1007_quartic_displacement_potential_and_torque_matches_derived
assert_pure_kernel cas_eng_s1007_triadic_velocity_energy_shift_and_rest_ratio_matches_derived
assert_pure_kernel cas_eng_s1011_quintic_pot_matches_derived
assert_pure_kernel cas_eng_s1011_quartic_vel_matches_derived

end PhysProof.CasimirEnergyBridge
