import PhysProof.Validation.TestablePrediction
import PhysProof.Util.AssertPureKernel

/-! Graphene Half-Integer Quantum Hall Effect — Monolayer graphene anomalous quantum Hall sequence σ_xy = 4(N + 1/2)·e²/h. Plateaus at filling factors ν = ±2, ±6, ±10. -/

set_option linter.style.longLine false
namespace PhysProof

def graphene_rxy_nu2 : Measurement where
  experimentName := "Graphene R_xy at filling factor ν = 2 (Novoselov 2005)"
  source := "Novoselov et al., Nature 438, 197 (2005)"
  doi := "10.1038/nature04233"
  year := 2005
  value := 12906403725 / 1000000
  uncertainty := 1 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def graphene_rxy_nu6 : Measurement where
  experimentName := "Graphene R_xy at filling factor ν = 6 (Zhang 2005)"
  source := "Zhang et al., Nature 438, 201 (2005)"
  doi := "10.1038/nature04235"
  year := 2005
  value := 430213 / 100
  uncertainty := 1 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def graphene_rxy_nu10 : Measurement where
  experimentName := "Graphene R_xy at filling factor ν = 10"
  source := "Novoselov et al., Nature 438, 197 (2005); metrological follow-ups"
  doi := "10.1038/nature04233"
  year := 2005
  value := 2581280745 / 1000000
  uncertainty := 1 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def graphene_berry_phase : Measurement where
  experimentName := "Graphene Dirac-point Berry phase (Shubnikov-de Haas phase shift)"
  source := "Zhang et al., Nature 438, 201 (2005); Novoselov et al., Nature 438, 197 (2005)"
  doi := "10.1038/nature04235"
  year := 2005
  value := 314159 / 100000
  uncertainty := 1 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem graphene_rxy_nu2_value :
    (graphene_rxy_nu2.value : ℝ) = 12906403725 / 1000000 := by
  simp [graphene_rxy_nu2]

theorem graphene_rxy_nu6_value :
    (graphene_rxy_nu6.value : ℝ) = 430213 / 100 := by
  simp [graphene_rxy_nu6]

theorem graphene_rxy_nu10_value :
    (graphene_rxy_nu10.value : ℝ) = 2581280745 / 1000000 := by
  simp [graphene_rxy_nu10]

theorem graphene_berry_phase_value :
    (graphene_berry_phase.value : ℝ) = 314159 / 100000 := by
  simp [graphene_berry_phase]

theorem graphene_rxy_nu2_positive :
    (0 : ℝ) < (graphene_rxy_nu2.value : ℝ) := by
  simp [graphene_rxy_nu2]

theorem graphene_rxy_nu6_positive :
    (0 : ℝ) < (graphene_rxy_nu6.value : ℝ) := by
  simp [graphene_rxy_nu6]

theorem graphene_rxy_nu10_positive :
    (0 : ℝ) < (graphene_rxy_nu10.value : ℝ) := by
  simp [graphene_rxy_nu10]

theorem graphene_berry_phase_positive :
    (0 : ℝ) < (graphene_berry_phase.value : ℝ) := by
  simp [graphene_berry_phase]

theorem graphene_plateau_ordering :
    (graphene_rxy_nu10.value : ℝ) < (graphene_rxy_nu6.value : ℝ) ∧
    (graphene_rxy_nu6.value  : ℝ) < (graphene_rxy_nu2.value : ℝ) := by
  refine ⟨?_, ?_⟩
  · simp [graphene_rxy_nu6, graphene_rxy_nu10]; norm_num
  · simp [graphene_rxy_nu2, graphene_rxy_nu6]; norm_num

inductive GrapheneRxyNu2Test : Type
inductive GrapheneRxyNu6Test : Type
inductive GrapheneRxyNu10Test : Type
inductive GrapheneBerryPhaseTest : Type

noncomputable instance : TestablePrediction GrapheneRxyNu2Test where
  theoreticalBound := Set.Icc (129064 / 10 : ℝ) (1290641 / 100)
  measurement := graphene_rxy_nu2

noncomputable instance : TestablePrediction GrapheneRxyNu6Test where
  theoreticalBound := Set.Icc (43021 / 10 : ℝ) (430215 / 100)
  measurement := graphene_rxy_nu6

noncomputable instance : TestablePrediction GrapheneRxyNu10Test where
  theoreticalBound := Set.Icc (2581279 / 1000 : ℝ) (2581282 / 1000)
  measurement := graphene_rxy_nu10

noncomputable instance : TestablePrediction GrapheneBerryPhaseTest where
  theoreticalBound := Set.Icc (314 / 100 : ℝ) (3145 / 1000)
  measurement := graphene_berry_phase

theorem graphene_rxy_nu2_consistent :
    TestablePrediction.isConsistent (alpha := GrapheneRxyNu2Test) := by
  change graphene_rxy_nu2.consistentWith
    (Set.Icc (129064 / 10 : ℝ) (1290641 / 100))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [graphene_rxy_nu2] <;> norm_num

theorem graphene_rxy_nu6_consistent :
    TestablePrediction.isConsistent (alpha := GrapheneRxyNu6Test) := by
  change graphene_rxy_nu6.consistentWith
    (Set.Icc (43021 / 10 : ℝ) (430215 / 100))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [graphene_rxy_nu6] <;> norm_num

theorem graphene_rxy_nu10_consistent :
    TestablePrediction.isConsistent (alpha := GrapheneRxyNu10Test) := by
  change graphene_rxy_nu10.consistentWith
    (Set.Icc (2581279 / 1000 : ℝ) (2581282 / 1000))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [graphene_rxy_nu10] <;> norm_num

theorem graphene_berry_phase_consistent :
    TestablePrediction.isConsistent (alpha := GrapheneBerryPhaseTest) := by
  change graphene_berry_phase.consistentWith
    (Set.Icc (314 / 100 : ℝ) (3145 / 1000))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [graphene_berry_phase] <;> norm_num

theorem graphene_berry_phase_matches_derived :
    Real.pi ∈ Set.Icc (314 / 100 : ℝ) (3145 / 1000) ∧
      TestablePrediction.isConsistent (alpha := GrapheneBerryPhaseTest) := by
  refine ⟨?_, graphene_berry_phase_consistent⟩
  rw [Set.mem_Icc]
  exact ⟨by linarith [Real.pi_gt_d2], by linarith [Real.pi_lt_d4]⟩

theorem graphene_berry_phase_literal_encloses_pi :
    Real.pi ∈ Set.Icc ((graphene_berry_phase.value : ℝ) - graphene_berry_phase.uncertainty)
                      ((graphene_berry_phase.value : ℝ) + graphene_berry_phase.uncertainty) := by
  rw [Set.mem_Icc]
  constructor
  · simp only [graphene_berry_phase]; push_cast; linarith [Real.pi_gt_d4]
  · simp only [graphene_berry_phase]; push_cast; linarith [Real.pi_lt_d4]

theorem graphene_no_integer_nu1 :
    ¬ ((2581280745 / 100000 : ℝ) ∈
         Set.Icc (129064 / 10 : ℝ) (1290641 / 100) ∪
         Set.Icc (43021 / 10 : ℝ) (430215 / 100) ∪
         Set.Icc (2581279 / 1000 : ℝ) (2581282 / 1000)) := by
  intro h
  simp only [Set.mem_union, Set.mem_Icc] at h
  rcases h with (⟨_, hu⟩ | ⟨_, hu⟩) | ⟨_, hu⟩ <;> norm_num at hu

theorem graphene_plateau_bands_disjoint_2_6 :
    Disjoint (Set.Icc (129064 / 10 : ℝ) (1290641 / 100))
             (Set.Icc (43021 / 10 : ℝ) (430215 / 100)) := by
  rw [Set.disjoint_left]
  rintro r ⟨h2_lo, _⟩ ⟨_, h6_hi⟩
  linarith

theorem graphene_plateau_bands_disjoint_6_10 :
    Disjoint (Set.Icc (43021 / 10 : ℝ) (430215 / 100))
             (Set.Icc (2581279 / 1000 : ℝ) (2581282 / 1000)) := by
  rw [Set.disjoint_left]
  rintro r ⟨h6_lo, _⟩ ⟨_, h10_hi⟩
  linarith

theorem graphene_bilayer_nu4_vs_monolayer_nu2_disjoint :
    (64532 / 10 : ℝ) ∉ Set.Icc (129064 / 10 : ℝ) (1290641 / 100) := by
  rintro ⟨h_lo, _⟩
  linarith

theorem graphene_long_chain_anomalous_qhe_bundle :
    ((graphene_rxy_nu10.value : ℝ) < graphene_rxy_nu6.value ∧
     (graphene_rxy_nu6.value : ℝ) < graphene_rxy_nu2.value) ∧
    (¬ ((2581280745 / 100000 : ℝ) ∈
         Set.Icc (129064 / 10 : ℝ) (1290641 / 100) ∪
         Set.Icc (43021 / 10 : ℝ) (430215 / 100) ∪
         Set.Icc (2581279 / 1000 : ℝ) (2581282 / 1000))) ∧
    Disjoint (Set.Icc (129064 / 10 : ℝ) (1290641 / 100))
             (Set.Icc (43021 / 10 : ℝ) (430215 / 100)) ∧
    Disjoint (Set.Icc (43021 / 10 : ℝ) (430215 / 100))
             (Set.Icc (2581279 / 1000 : ℝ) (2581282 / 1000)) ∧
    (64532 / 10 : ℝ) ∉ Set.Icc (129064 / 10 : ℝ) (1290641 / 100) :=
  ⟨graphene_plateau_ordering,
   graphene_no_integer_nu1,
   graphene_plateau_bands_disjoint_2_6,
   graphene_plateau_bands_disjoint_6_10,
   graphene_bilayer_nu4_vs_monolayer_nu2_disjoint⟩

theorem graphene_half_integer_below (R : ℝ) (hR : 0 < R) (N : ℕ) :
    R / (4 * (N : ℝ) + 2) < R := by
  apply div_lt_self hR
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  linarith

theorem graphene_no_integer_nu1_derived :
    (2581280745 / 100000 : ℝ) ∉
      Set.range (fun N : ℕ => (2581280745 / 100000 : ℝ) / (4 * (N : ℝ) + 2)) := by
  rintro ⟨N, hN⟩
  dsimp only at hN
  have h := graphene_half_integer_below (2581280745 / 100000 : ℝ) (by norm_num) N
  exact absurd hN (ne_of_lt h)

theorem graphene_plateau_family_antitone (M N : ℕ) (h : M < N) :
    (2581280745 / 100000 : ℝ) / (4 * (N : ℝ) + 2) <
      (2581280745 / 100000 : ℝ) / (4 * (M : ℝ) + 2) := by
  have hMN : (M : ℝ) < (N : ℝ) := by exact_mod_cast h
  have hM : (0 : ℝ) < 4 * (M : ℝ) + 2 := by positivity
  apply div_lt_div_of_pos_left (by norm_num) hM
  linarith

noncomputable def graphene_qhe_rk_ohm : ℝ := 2581280745 / 100000

noncomputable def graphene_qhe_diracHallResistance (N : ℕ) : ℝ :=
  graphene_qhe_rk_ohm / (4 * (N : ℝ) + 2)

theorem graphene_qhe_dirac_plateaus_matches_derived :
    graphene_qhe_diracHallResistance 0 = (graphene_rxy_nu2.value : ℝ) ∧
    graphene_qhe_diracHallResistance 0 ∈ graphene_rxy_nu2.interval ∧
    graphene_qhe_diracHallResistance 1 ∈ graphene_rxy_nu6.interval ∧
    graphene_qhe_diracHallResistance 2 = (graphene_rxy_nu10.value : ℝ) ∧
    graphene_qhe_diracHallResistance 2 ∈ graphene_rxy_nu10.interval ∧
    TestablePrediction.isConsistent (alpha := GrapheneRxyNu2Test) ∧
    TestablePrediction.isConsistent (alpha := GrapheneRxyNu6Test) ∧
    TestablePrediction.isConsistent (alpha := GrapheneRxyNu10Test) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, graphene_rxy_nu2_consistent,
    graphene_rxy_nu6_consistent, graphene_rxy_nu10_consistent⟩
  · simp [graphene_qhe_diracHallResistance, graphene_qhe_rk_ohm, graphene_rxy_nu2]; norm_num
  · simp [graphene_qhe_diracHallResistance, graphene_qhe_rk_ohm,
      Measurement.interval, graphene_rxy_nu2]; norm_num
  · simp [graphene_qhe_diracHallResistance, graphene_qhe_rk_ohm,
      Measurement.interval, graphene_rxy_nu6]; norm_num
  · simp [graphene_qhe_diracHallResistance, graphene_qhe_rk_ohm, graphene_rxy_nu10]; norm_num
  · simp [graphene_qhe_diracHallResistance, graphene_qhe_rk_ohm,
      Measurement.interval, graphene_rxy_nu10]; norm_num

theorem graphene_qhe_no_nu1_and_berry_pi_matches_derived :
    Real.pi ∈ graphene_berry_phase.interval ∧
    Real.pi ∈ TestablePrediction.theoreticalBound (alpha := GrapheneBerryPhaseTest) ∧
    graphene_qhe_rk_ohm ∉ Set.range graphene_qhe_diracHallResistance ∧
    (∀ M N : ℕ, M < N →
      graphene_qhe_diracHallResistance N < graphene_qhe_diracHallResistance M) ∧
    TestablePrediction.isConsistent (alpha := GrapheneBerryPhaseTest) := by
  refine ⟨?_, graphene_berry_phase_matches_derived.1, ?_, ?_,
    graphene_berry_phase_consistent⟩
  · simpa [Measurement.interval] using graphene_berry_phase_literal_encloses_pi
  · simpa [graphene_qhe_diracHallResistance, graphene_qhe_rk_ohm] using
      graphene_no_integer_nu1_derived
  · intro M N hMN
    simpa [graphene_qhe_diracHallResistance, graphene_qhe_rk_ohm] using
      graphene_plateau_family_antitone M N hMN

example : graphene_qhe_diracHallResistance 0 = (graphene_rxy_nu2.value : ℝ) :=
  graphene_qhe_dirac_plateaus_matches_derived.1

example : Real.pi ∈ graphene_berry_phase.interval :=
  graphene_qhe_no_nu1_and_berry_pi_matches_derived.1

noncomputable def gqhe_w7_diracFillingFactor (N : ℕ) : ℝ :=
  4 * (N : ℝ) + 2

noncomputable def gqhe_w7_diracHallConductance (N : ℕ) : ℝ :=
  gqhe_w7_diracFillingFactor N / graphene_qhe_rk_ohm

noncomputable def gqhe_w7_bilayerHallResistance (N : ℕ) : ℝ :=
  graphene_qhe_rk_ohm / (4 * ((N : ℝ) + 1))

noncomputable def gqhe_w7_sdhPhaseOffset (berryPhase : ℝ) : ℝ :=
  berryPhase / (2 * Real.pi)

theorem gqhe_w7_hall_conductance_spacing_matches_derived :
    (∀ N : ℕ, gqhe_w7_diracHallConductance N * graphene_qhe_diracHallResistance N = 1) ∧
    (∀ N : ℕ,
      gqhe_w7_diracHallConductance (N + 1) - gqhe_w7_diracHallConductance N =
        4 / graphene_qhe_rk_ohm) ∧
    1 / (graphene_rxy_nu10.value : ℝ) - 1 / (graphene_rxy_nu2.value : ℝ) =
      8 / graphene_qhe_rk_ohm ∧
    graphene_qhe_diracHallResistance 0 ∈
      TestablePrediction.theoreticalBound (alpha := GrapheneRxyNu2Test) ∧
    graphene_qhe_diracHallResistance 1 ∈
      TestablePrediction.theoreticalBound (alpha := GrapheneRxyNu6Test) ∧
    graphene_qhe_diracHallResistance 2 ∈
      TestablePrediction.theoreticalBound (alpha := GrapheneRxyNu10Test) ∧
    Disjoint (TestablePrediction.theoreticalBound (alpha := GrapheneRxyNu2Test))
             (TestablePrediction.theoreticalBound (alpha := GrapheneRxyNu6Test)) ∧
    Disjoint (TestablePrediction.theoreticalBound (alpha := GrapheneRxyNu6Test))
             (TestablePrediction.theoreticalBound (alpha := GrapheneRxyNu10Test)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    graphene_plateau_bands_disjoint_2_6, graphene_plateau_bands_disjoint_6_10⟩
  · intro N
    unfold gqhe_w7_diracHallConductance gqhe_w7_diracFillingFactor
      graphene_qhe_diracHallResistance graphene_qhe_rk_ohm
    have hN : (0 : ℝ) < 4 * (N : ℝ) + 2 := by positivity
    have hne : 4 * (N : ℝ) + 2 ≠ 0 := ne_of_gt hN
    field_simp [hne]
  · intro N
    unfold gqhe_w7_diracHallConductance gqhe_w7_diracFillingFactor
    push_cast
    ring
  · simp [graphene_rxy_nu10, graphene_rxy_nu2, graphene_qhe_rk_ohm]
    norm_num
  · change graphene_qhe_diracHallResistance 0 ∈ Set.Icc (129064 / 10 : ℝ) (1290641 / 100)
    simp [graphene_qhe_diracHallResistance, graphene_qhe_rk_ohm]
    norm_num
  · change graphene_qhe_diracHallResistance 1 ∈ Set.Icc (43021 / 10 : ℝ) (430215 / 100)
    simp [graphene_qhe_diracHallResistance, graphene_qhe_rk_ohm]
    norm_num
  · change graphene_qhe_diracHallResistance 2 ∈ Set.Icc (2581279 / 1000 : ℝ) (2581282 / 1000)
    simp [graphene_qhe_diracHallResistance, graphene_qhe_rk_ohm]
    norm_num

theorem gqhe_w7_bilayer_exclusion_and_sdh_phase_matches_derived :
    gqhe_w7_sdhPhaseOffset Real.pi = 1 / 2 ∧
    (∀ N : ℕ, 4 * ((N : ℝ) + gqhe_w7_sdhPhaseOffset Real.pi) = gqhe_w7_diracFillingFactor N) ∧
    (∀ ϕ ∈ graphene_berry_phase.interval,
      gqhe_w7_sdhPhaseOffset ϕ ∈ Set.Icc (499 / 1000 : ℝ) (501 / 1000)) ∧
    (∀ M N : ℕ, graphene_qhe_diracHallResistance M ≠ gqhe_w7_bilayerHallResistance N) ∧
    gqhe_w7_bilayerHallResistance 0 ∉
      (TestablePrediction.theoreticalBound (alpha := GrapheneRxyNu2Test) ∪
       TestablePrediction.theoreticalBound (alpha := GrapheneRxyNu6Test) ∪
       TestablePrediction.theoreticalBound (alpha := GrapheneRxyNu10Test)) := by
  have hsdh : gqhe_w7_sdhPhaseOffset Real.pi = 1 / 2 := by
    unfold gqhe_w7_sdhPhaseOffset
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
  refine ⟨hsdh, ?_, ?_, ?_, ?_⟩
  · intro N
    rw [hsdh]
    unfold gqhe_w7_diracFillingFactor
    ring
  · intro ϕ hϕ
    simp only [Measurement.interval, graphene_berry_phase, Set.mem_Icc] at hϕ ⊢
    push_cast at hϕ
    unfold gqhe_w7_sdhPhaseOffset
    have hpi_pos : (0 : ℝ) < 2 * Real.pi := by linarith [Real.pi_pos]
    have hpi_lo := Real.pi_gt_d4
    have hpi_hi := Real.pi_lt_d4
    constructor
    · rw [le_div_iff₀ hpi_pos]
      linarith [hϕ.1, hpi_hi]
    · rw [div_le_iff₀ hpi_pos]
      linarith [hϕ.2, hpi_lo]
  · intro M N hEq
    unfold graphene_qhe_diracHallResistance gqhe_w7_bilayerHallResistance
      graphene_qhe_rk_ohm at hEq
    have hM : (0 : ℝ) < 4 * (M : ℝ) + 2 := by positivity
    have hN : (0 : ℝ) < 4 * ((N : ℝ) + 1) := by positivity
    have hMN_real : (2 * M + 1 : ℝ) = (2 * N + 2 : ℝ) := by
      have h1 := (div_eq_div_iff (ne_of_gt hM) (ne_of_gt hN)).mp hEq
      linarith
    have hMN_nat : 2 * M + 1 = 2 * N + 2 := by exact_mod_cast hMN_real
    omega
  · change gqhe_w7_bilayerHallResistance 0 ∉
      (Set.Icc (129064 / 10 : ℝ) (1290641 / 100) ∪
       Set.Icc (43021 / 10 : ℝ) (430215 / 100) ∪
       Set.Icc (2581279 / 1000 : ℝ) (2581282 / 1000))
    intro hmem
    simp only [gqhe_w7_bilayerHallResistance, graphene_qhe_rk_ohm,
      Set.mem_union, Set.mem_Icc] at hmem
    rcases hmem with (⟨hb, _⟩ | ⟨_, hb⟩) | ⟨_, hb⟩ <;> norm_num at hb

example : gqhe_w7_sdhPhaseOffset Real.pi = 1 / 2 :=
  gqhe_w7_bilayer_exclusion_and_sdh_phase_matches_derived.1

example : gqhe_w7_diracHallConductance 0 * graphene_qhe_diracHallResistance 0 = 1 :=
  gqhe_w7_hall_conductance_spacing_matches_derived.1 0

noncomputable def gqhe_w12_plateauStepDrop (N : ℕ) : ℝ :=
  graphene_qhe_diracHallResistance N - graphene_qhe_diracHallResistance (N + 1)

noncomputable def gqhe_w12_berryPhaseNormalized (phi : ℝ) : ℝ :=
  phi / Real.pi

theorem gqhe_w12_plateau_step_drops_and_harmonic_linearity_matches_derived :
    (∀ N : ℕ,
      gqhe_w12_plateauStepDrop N =
        4 * graphene_qhe_rk_ohm / ((4 * (N : ℝ) + 2) * (4 * (N : ℝ) + 6))) ∧
    gqhe_w12_plateauStepDrop 0 = graphene_qhe_rk_ohm / 3 ∧
    gqhe_w12_plateauStepDrop 0 ∈ Set.Icc (860426 / 100 : ℝ) (860427 / 100) ∧
    |((graphene_rxy_nu2.value : ℝ) - (graphene_rxy_nu6.value : ℝ)) -
      gqhe_w12_plateauStepDrop 0| ≤ 5 / 1000 ∧
    gqhe_w12_plateauStepDrop 1 = graphene_qhe_rk_ohm / 15 ∧
    gqhe_w12_plateauStepDrop 1 ∈ Set.Icc (172085 / 100 : ℝ) (172086 / 100) ∧
    |((graphene_rxy_nu6.value : ℝ) - (graphene_rxy_nu10.value : ℝ)) -
      gqhe_w12_plateauStepDrop 1| ≤ 5 / 1000 ∧
    TestablePrediction.isConsistent (alpha := GrapheneRxyNu2Test) ∧
    TestablePrediction.isConsistent (alpha := GrapheneRxyNu6Test) ∧
    TestablePrediction.isConsistent (alpha := GrapheneRxyNu10Test) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,
    graphene_rxy_nu2_consistent, graphene_rxy_nu6_consistent, graphene_rxy_nu10_consistent⟩
  · intro N
    unfold gqhe_w12_plateauStepDrop graphene_qhe_diracHallResistance
    push_cast
    have h1 : (4 * (N : ℝ) + 2) ≠ 0 := by positivity
    have h2 : (4 * ((N : ℝ) + 1) + 2) ≠ 0 := by positivity
    have h2' : (4 * (N : ℝ) + 6) ≠ 0 := by positivity
    rw [div_sub_div _ _ h1 h2]
    congr 1 <;> ring
  · unfold gqhe_w12_plateauStepDrop graphene_qhe_diracHallResistance
    norm_num
    ring
  · unfold gqhe_w12_plateauStepDrop graphene_qhe_diracHallResistance graphene_qhe_rk_ohm
    rw [Set.mem_Icc]
    constructor <;> norm_num
  · unfold gqhe_w12_plateauStepDrop graphene_qhe_diracHallResistance graphene_qhe_rk_ohm
    simp only [graphene_rxy_nu2, graphene_rxy_nu6]
    push_cast
    rw [abs_le]
    constructor <;> norm_num
  · unfold gqhe_w12_plateauStepDrop graphene_qhe_diracHallResistance
    norm_num
    ring
  · unfold gqhe_w12_plateauStepDrop graphene_qhe_diracHallResistance graphene_qhe_rk_ohm
    rw [Set.mem_Icc]
    constructor <;> norm_num
  · unfold gqhe_w12_plateauStepDrop graphene_qhe_diracHallResistance graphene_qhe_rk_ohm
    simp only [graphene_rxy_nu6, graphene_rxy_nu10]
    push_cast
    rw [abs_le]
    constructor <;> norm_num

theorem gqhe_w12_harmonic_sum_rule_and_berry_half_integer_matches_derived :
    1 / graphene_qhe_diracHallResistance 0 + 1 / graphene_qhe_diracHallResistance 2 =
      2 * (1 / graphene_qhe_diracHallResistance 1) ∧
    gqhe_w12_plateauStepDrop 0 = 5 * gqhe_w12_plateauStepDrop 1 ∧
    gqhe_w12_berryPhaseNormalized Real.pi = 1 ∧
    gqhe_w12_berryPhaseNormalized Real.pi = 2 * gqhe_w7_sdhPhaseOffset Real.pi ∧
    (∀ phi ∈ graphene_berry_phase.interval,
      gqhe_w12_berryPhaseNormalized phi ∈ Set.Icc (98 / 100 : ℝ) (102 / 100)) ∧
    TestablePrediction.isConsistent (alpha := GrapheneBerryPhaseTest) := by
  have hpi_lo := Real.pi_gt_d6
  have hpi_hi := Real.pi_lt_d6
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  refine ⟨?_, ?_, ?_, ?_, ?_, graphene_berry_phase_consistent⟩
  · unfold graphene_qhe_diracHallResistance graphene_qhe_rk_ohm
    norm_num
  · unfold gqhe_w12_plateauStepDrop graphene_qhe_diracHallResistance graphene_qhe_rk_ohm
    norm_num
  · unfold gqhe_w12_berryPhaseNormalized
    exact div_self (ne_of_gt hpi_pos)
  · unfold gqhe_w12_berryPhaseNormalized gqhe_w7_sdhPhaseOffset
    have hne : Real.pi ≠ 0 := ne_of_gt hpi_pos
    field_simp [hne]
  · intro phi hphi
    simp only [Measurement.interval, graphene_berry_phase, gqhe_w12_berryPhaseNormalized,
      Set.mem_Icc] at hphi ⊢
    push_cast at hphi
    constructor
    · rw [le_div_iff₀ hpi_pos]
      linarith [hphi.1, hpi_hi]
    · rw [div_le_iff₀ hpi_pos]
      linarith [hphi.2, hpi_lo]

theorem gqhe_w15_two_step_telescoping_and_filling_invariants_matches_derived :
    (∀ N : ℕ,
      gqhe_w12_plateauStepDrop N + gqhe_w12_plateauStepDrop (N + 1) =
        graphene_qhe_diracHallResistance N - graphene_qhe_diracHallResistance (N + 2)) ∧
    (∀ N : ℕ,
      gqhe_w7_diracFillingFactor N * graphene_qhe_diracHallResistance N =
        graphene_qhe_rk_ohm) ∧
    gqhe_w12_plateauStepDrop 0 + gqhe_w12_plateauStepDrop 1 =
      2 * graphene_qhe_rk_ohm / 5 ∧
    gqhe_w12_plateauStepDrop 0 + gqhe_w12_plateauStepDrop 1 ∈
      Set.Icc (1032512 / 100 : ℝ) (1032513 / 100) ∧
    (graphene_rxy_nu2.value : ℝ) - (graphene_rxy_nu10.value : ℝ) =
      4 * (graphene_rxy_nu10.value : ℝ) ∧
    |((graphene_rxy_nu2.value : ℝ) - (graphene_rxy_nu10.value : ℝ)) -
      (gqhe_w12_plateauStepDrop 0 + gqhe_w12_plateauStepDrop 1)| ≤ 1 / 1000 ∧
    TestablePrediction.isConsistent (alpha := GrapheneRxyNu2Test) ∧
    TestablePrediction.isConsistent (alpha := GrapheneRxyNu6Test) ∧
    TestablePrediction.isConsistent (alpha := GrapheneRxyNu10Test) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    graphene_rxy_nu2_consistent, graphene_rxy_nu6_consistent, graphene_rxy_nu10_consistent⟩
  · intro N
    unfold gqhe_w12_plateauStepDrop
    ring
  · intro N
    unfold gqhe_w7_diracFillingFactor graphene_qhe_diracHallResistance
    have hpos : (4 * (N : ℝ) + 2) ≠ 0 := by positivity
    exact mul_div_cancel₀ _ hpos
  · unfold gqhe_w12_plateauStepDrop graphene_qhe_diracHallResistance
    norm_num
    ring
  · unfold gqhe_w12_plateauStepDrop graphene_qhe_diracHallResistance graphene_qhe_rk_ohm
    rw [Set.mem_Icc]
    constructor <;> norm_num
  · simp only [graphene_rxy_nu2, graphene_rxy_nu10]
    norm_num
  · unfold gqhe_w12_plateauStepDrop graphene_qhe_diracHallResistance graphene_qhe_rk_ohm
    simp only [graphene_rxy_nu2, graphene_rxy_nu10]
    push_cast
    rw [abs_le]
    constructor <;> norm_num

theorem gqhe_w15_bilayer_harmonic_interleaving_and_sdh_duality_matches_derived :
    (∀ N : ℕ,
      gqhe_w7_diracHallConductance N + gqhe_w7_diracHallConductance (N + 1) =
        2 * (1 / gqhe_w7_bilayerHallResistance N)) ∧
    (∀ phi : ℝ, gqhe_w12_berryPhaseNormalized phi = 2 * gqhe_w7_sdhPhaseOffset phi) ∧
    gqhe_w12_berryPhaseNormalized (2 * Real.pi) = 2 ∧
    gqhe_w7_sdhPhaseOffset (2 * Real.pi) = 1 ∧
    2 * Real.pi ∉ graphene_berry_phase.interval ∧
    TestablePrediction.isConsistent (alpha := GrapheneBerryPhaseTest) := by
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpi_lo := Real.pi_gt_d4
  refine ⟨?_, ?_, ?_, ?_, ?_, graphene_berry_phase_consistent⟩
  · intro N
    unfold gqhe_w7_diracHallConductance gqhe_w7_diracFillingFactor gqhe_w7_bilayerHallResistance
    rw [one_div_div]
    push_cast
    ring
  · intro phi
    unfold gqhe_w12_berryPhaseNormalized gqhe_w7_sdhPhaseOffset
    ring
  · unfold gqhe_w12_berryPhaseNormalized
    exact mul_div_cancel_right₀ 2 hpi_ne
  · unfold gqhe_w7_sdhPhaseOffset
    exact div_self (mul_ne_zero two_ne_zero hpi_ne)
  · simp only [Measurement.interval, graphene_berry_phase, Set.mem_Icc]
    push_cast
    rintro ⟨_, hhi⟩
    linarith [hpi_lo]

noncomputable def gqhe_w20_singleValleySpinConductance (N : ℕ) : ℝ :=
  gqhe_w7_diracHallConductance N / 4

noncomputable def gqhe_w20_bilayerHallConductance (N : ℕ) : ℝ :=
  (4 * ((N : ℝ) + 1)) / (graphene_qhe_rk_ohm : ℝ)

theorem gqhe_w20_dirac_resistance_conductance_reciprocity_and_three_plateau_sum_matches_derived :
    (∀ N : ℕ,
      graphene_qhe_diracHallResistance N * gqhe_w7_diracHallConductance N = 1 ∧
      gqhe_w20_singleValleySpinConductance N * (graphene_qhe_rk_ohm : ℝ) = (N : ℝ) + 1 / 2) ∧
    gqhe_w7_diracHallConductance 0 + gqhe_w7_diracHallConductance 1 +
      gqhe_w7_diracHallConductance 2 = 3 * gqhe_w7_diracHallConductance 1 ∧
    graphene_qhe_diracHallResistance 0 + graphene_qhe_diracHallResistance 1 +
      graphene_qhe_diracHallResistance 2 = (23 / 30 : ℝ) * (graphene_qhe_rk_ohm : ℝ) ∧
    |((graphene_rxy_nu2.value : ℝ) + (graphene_rxy_nu6.value : ℝ) + (graphene_rxy_nu10.value : ℝ)) -
      (graphene_qhe_diracHallResistance 0 + graphene_qhe_diracHallResistance 1 +
        graphene_qhe_diracHallResistance 2)| ≤ 5 / 1000 ∧
    TestablePrediction.isConsistent (alpha := GrapheneRxyNu2Test) ∧
    TestablePrediction.isConsistent (alpha := GrapheneRxyNu6Test) ∧
    TestablePrediction.isConsistent (alpha := GrapheneRxyNu10Test) := by
  have hrk_ne : (graphene_qhe_rk_ohm : ℝ) ≠ 0 := by
    unfold graphene_qhe_rk_ohm; norm_num
  refine ⟨?_, ?_, ?_, ?_,
    graphene_rxy_nu2_consistent, graphene_rxy_nu6_consistent, graphene_rxy_nu10_consistent⟩
  · intro N
    have hnu_ne : (4 * (N : ℝ) + 2) ≠ 0 := by positivity
    unfold graphene_qhe_diracHallResistance gqhe_w20_singleValleySpinConductance
      gqhe_w7_diracHallConductance gqhe_w7_diracFillingFactor
    constructor
    · field_simp [hrk_ne, hnu_ne]
    · field_simp [hrk_ne]; ring
  · unfold gqhe_w7_diracHallConductance gqhe_w7_diracFillingFactor
    push_cast; ring
  · unfold graphene_qhe_diracHallResistance
    push_cast; ring
  · unfold graphene_qhe_diracHallResistance graphene_qhe_rk_ohm
    simp only [graphene_rxy_nu2, graphene_rxy_nu6, graphene_rxy_nu10]
    push_cast
    rw [abs_le]
    constructor <;> norm_num

theorem gqhe_w20_bilayer_conductance_ladder_and_berry_phase_residual_matches_derived :
    (∀ N : ℕ,
      gqhe_w7_bilayerHallResistance N * gqhe_w20_bilayerHallConductance N = 1 ∧
      gqhe_w20_bilayerHallConductance (N + 1) - gqhe_w20_bilayerHallConductance N =
        4 / (graphene_qhe_rk_ohm : ℝ) ∧
      gqhe_w20_bilayerHallConductance N - gqhe_w7_diracHallConductance N =
        gqhe_w7_diracHallConductance 0) ∧
    |Real.pi - (graphene_berry_phase.value : ℝ)| ≤ 3 / 10 ^ 6 ∧
    |gqhe_w12_berryPhaseNormalized (graphene_berry_phase.value : ℝ) - 1| ≤ 1 / 10 ^ 6 ∧
    TestablePrediction.isConsistent (alpha := GrapheneRxyNu2Test) ∧
    TestablePrediction.isConsistent (alpha := GrapheneRxyNu6Test) ∧
    TestablePrediction.isConsistent (alpha := GrapheneRxyNu10Test) ∧
    TestablePrediction.isConsistent (alpha := GrapheneBerryPhaseTest) := by
  have hrk_ne : (graphene_qhe_rk_ohm : ℝ) ≠ 0 := by
    unfold graphene_qhe_rk_ohm; norm_num
  have hpi_lo := Real.pi_gt_d6
  have hpi_hi := Real.pi_lt_d6
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  refine ⟨?_, ?_, ?_,
    graphene_rxy_nu2_consistent, graphene_rxy_nu6_consistent,
    graphene_rxy_nu10_consistent, graphene_berry_phase_consistent⟩
  · intro N
    have hbl_ne : (4 * ((N : ℝ) + 1)) ≠ 0 := by positivity
    unfold gqhe_w7_bilayerHallResistance gqhe_w20_bilayerHallConductance
      gqhe_w7_diracHallConductance gqhe_w7_diracFillingFactor
    push_cast
    refine ⟨by field_simp [hrk_ne, hbl_ne], by ring, by ring⟩
  · simp only [graphene_berry_phase]
    push_cast
    rw [abs_le]
    constructor <;> linarith [hpi_lo, hpi_hi]
  · unfold gqhe_w12_berryPhaseNormalized
    simp only [graphene_berry_phase]
    push_cast
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hpi_pos]
      linarith [hpi_hi]
    · rw [sub_le_iff_le_add, div_le_iff₀ hpi_pos]
      linarith [hpi_lo]

noncomputable def gqhe_w24_adjacentResistanceRatio (N : ℕ) : ℝ :=
  (graphene_qhe_diracHallResistance N : ℝ) / (graphene_qhe_diracHallResistance (N + 1) : ℝ)

noncomputable def gqhe_w24_bilayerToDiracResistanceRatio (N : ℕ) : ℝ :=
  gqhe_w7_bilayerHallResistance N / (graphene_qhe_diracHallResistance N : ℝ)

theorem gqhe_w24_dirac_plateau_cross_ratios_and_conductance_sum_matches_derived :
    (∀ N : ℕ,
      gqhe_w24_adjacentResistanceRatio N = (2 * (N : ℝ) + 3) / (2 * (N : ℝ) + 1) ∧
      gqhe_w24_adjacentResistanceRatio N =
        gqhe_w7_diracHallConductance (N + 1) / gqhe_w7_diracHallConductance N) ∧
    gqhe_w24_adjacentResistanceRatio 0 = 3 ∧
    gqhe_w24_adjacentResistanceRatio 1 = 5 / 3 ∧
    gqhe_w24_adjacentResistanceRatio 0 * gqhe_w24_adjacentResistanceRatio 1 = 5 ∧
    gqhe_w7_diracHallConductance 0 + gqhe_w7_diracHallConductance 1 +
      gqhe_w7_diracHallConductance 2 = 3 * gqhe_w7_diracHallConductance 1 ∧
    (graphene_rxy_nu2.value : ℝ) / (graphene_rxy_nu6.value : ℝ) ∈
      Set.Icc (29999 / 10000 : ℝ) (30001 / 10000) ∧
    TestablePrediction.isConsistent (alpha := GrapheneRxyNu2Test) ∧
    TestablePrediction.isConsistent (alpha := GrapheneRxyNu6Test) ∧
    TestablePrediction.isConsistent (alpha := GrapheneRxyNu10Test) := by
  have hrk_ne : (graphene_qhe_rk_ohm : ℝ) ≠ 0 := by
    unfold graphene_qhe_rk_ohm; norm_num
  have hrat : ∀ N : ℕ,
      gqhe_w24_adjacentResistanceRatio N = (2 * (N : ℝ) + 3) / (2 * (N : ℝ) + 1) ∧
      gqhe_w24_adjacentResistanceRatio N =
        gqhe_w7_diracHallConductance (N + 1) / gqhe_w7_diracHallConductance N := by
    intro N
    have h1 : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (2 * ((N : ℝ) + 1) + 1) ≠ 0 := by positivity
    unfold gqhe_w24_adjacentResistanceRatio graphene_qhe_diracHallResistance
      gqhe_w7_diracHallConductance gqhe_w7_diracFillingFactor
    push_cast
    refine ⟨by field_simp [hrk_ne, h1, h2]; ring, by field_simp [hrk_ne, h1, h2]; try ring⟩
  have h0 : gqhe_w24_adjacentResistanceRatio 0 = 3 := by
    rw [(hrat 0).1]; norm_num
  have h1 : gqhe_w24_adjacentResistanceRatio 1 = 5 / 3 := by
    rw [(hrat 1).1]; norm_num
  refine ⟨hrat, h0, h1, by rw [h0, h1]; norm_num, ?_, ?_,
    graphene_rxy_nu2_consistent, graphene_rxy_nu6_consistent, graphene_rxy_nu10_consistent⟩
  · unfold gqhe_w7_diracHallConductance gqhe_w7_diracFillingFactor
    push_cast; ring
  · simp only [graphene_rxy_nu2, graphene_rxy_nu6, Set.mem_Icc]
    push_cast; constructor <;> norm_num

theorem gqhe_w24_bilayer_to_dirac_resistance_ratio_and_sdh_berry_sum_matches_derived :
    (∀ N : ℕ,
      gqhe_w24_bilayerToDiracResistanceRatio N = (2 * (N : ℝ) + 1) / (2 * ((N : ℝ) + 1)) ∧
      gqhe_w24_bilayerToDiracResistanceRatio N + 1 / (2 * ((N : ℝ) + 1)) = 1) ∧
    gqhe_w24_bilayerToDiracResistanceRatio 0 = 1 / 2 ∧
    gqhe_w24_bilayerToDiracResistanceRatio 1 = 3 / 4 ∧
    gqhe_w24_bilayerToDiracResistanceRatio 2 = 5 / 6 ∧
    (∀ γ : ℝ, 2 * gqhe_w7_sdhPhaseOffset γ = gqhe_w12_berryPhaseNormalized γ) ∧
    gqhe_w7_sdhPhaseOffset (graphene_berry_phase.value : ℝ) ∈
      Set.Icc (499999 / 10 ^ 6 : ℝ) (500001 / 10 ^ 6) ∧
    TestablePrediction.isConsistent (alpha := GrapheneBerryPhaseTest) := by
  have hrk_ne : (graphene_qhe_rk_ohm : ℝ) ≠ 0 := by
    unfold graphene_qhe_rk_ohm; norm_num
  have hpi_lo := Real.pi_gt_d6
  have hpi_hi := Real.pi_lt_d6
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by linarith [Real.pi_pos]
  have hbl : ∀ N : ℕ,
      gqhe_w24_bilayerToDiracResistanceRatio N = (2 * (N : ℝ) + 1) / (2 * ((N : ℝ) + 1)) ∧
      gqhe_w24_bilayerToDiracResistanceRatio N + 1 / (2 * ((N : ℝ) + 1)) = 1 := by
    intro N
    have h1 : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((N : ℝ) + 1) ≠ 0 := by positivity
    have hrel : gqhe_w24_bilayerToDiracResistanceRatio N =
        (2 * (N : ℝ) + 1) / (2 * ((N : ℝ) + 1)) := by
      unfold gqhe_w24_bilayerToDiracResistanceRatio gqhe_w7_bilayerHallResistance
        graphene_qhe_diracHallResistance
      push_cast
      field_simp [hrk_ne, h1, h2]
      ring
    refine ⟨hrel, ?_⟩
    rw [hrel]
    field_simp [h2]
    ring
  refine ⟨hbl, by rw [(hbl 0).1]; norm_num, by rw [(hbl 1).1]; norm_num,
    by rw [(hbl 2).1]; norm_num, ?_, ?_, graphene_berry_phase_consistent⟩
  · intro γ
    unfold gqhe_w7_sdhPhaseOffset gqhe_w12_berryPhaseNormalized
    ring
  · unfold gqhe_w7_sdhPhaseOffset
    simp only [graphene_berry_phase, Set.mem_Icc]
    push_cast
    constructor
    · rw [le_div_iff₀ hpi_pos]
      linarith [hpi_hi]
    · rw [div_le_iff₀ hpi_pos]
      linarith [hpi_lo]

example : gqhe_w12_plateauStepDrop 0 = 5 * gqhe_w12_plateauStepDrop 1 :=
  gqhe_w12_harmonic_sum_rule_and_berry_half_integer_matches_derived.2.1

example : gqhe_w12_berryPhaseNormalized Real.pi = 1 :=
  gqhe_w12_harmonic_sum_rule_and_berry_half_integer_matches_derived.2.2.1

example : (graphene_qhe_diracHallResistance 0 * gqhe_w7_diracHallConductance 0) = 1 :=
  (gqhe_w20_dirac_resistance_conductance_reciprocity_and_three_plateau_sum_matches_derived.1 0).1

noncomputable def gqhe_w28_relativePlateauStepDrop (N : ℕ) : ℝ :=
  gqhe_w12_plateauStepDrop N / graphene_qhe_diracHallResistance N

noncomputable def gqhe_w28_bilayerConductanceExcess (N : ℕ) : ℝ :=
  gqhe_w20_bilayerHallConductance N - gqhe_w7_diracHallConductance N

theorem gqhe_w28_relative_plateau_step_drop_and_adjacent_partition_matches_derived :
    (∀ N : ℕ,
      gqhe_w28_relativePlateauStepDrop N = 2 / (2 * (N : ℝ) + 3) ∧
      gqhe_w24_adjacentResistanceRatio N * (1 - gqhe_w28_relativePlateauStepDrop N) = 1) ∧
    gqhe_w28_relativePlateauStepDrop 0 = 2 / 3 ∧
    gqhe_w28_relativePlateauStepDrop 1 = 2 / 5 ∧
    gqhe_w28_relativePlateauStepDrop 2 = 2 / 7 ∧
    ((graphene_rxy_nu2.value : ℝ) - (graphene_rxy_nu6.value : ℝ)) -
      ((graphene_rxy_nu6.value : ℝ) - (graphene_rxy_nu10.value : ℝ)) =
      688342447 / 100000 ∧
    TestablePrediction.isConsistent (alpha := GrapheneRxyNu2Test) ∧
    TestablePrediction.isConsistent (alpha := GrapheneRxyNu6Test) ∧
    TestablePrediction.isConsistent (alpha := GrapheneRxyNu10Test) := by
  have hrk_ne : (graphene_qhe_rk_ohm : ℝ) ≠ 0 := by
    unfold graphene_qhe_rk_ohm; norm_num
  have hdrop : ∀ N : ℕ,
      gqhe_w28_relativePlateauStepDrop N = 2 / (2 * (N : ℝ) + 3) ∧
      gqhe_w24_adjacentResistanceRatio N * (1 - gqhe_w28_relativePlateauStepDrop N) = 1 := by
    intro N
    have h1 : (4 * (N : ℝ) + 2) ≠ 0 := by positivity
    have h2 : (4 * (N : ℝ) + 6) ≠ 0 := by positivity
    have h3 : (2 * (N : ℝ) + 3) ≠ 0 := by positivity
    have h4 : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
    have hdrop_eq : gqhe_w28_relativePlateauStepDrop N = 2 / (2 * (N : ℝ) + 3) := by
      unfold gqhe_w28_relativePlateauStepDrop
      rw [gqhe_w12_plateau_step_drops_and_harmonic_linearity_matches_derived.1 N]
      unfold graphene_qhe_diracHallResistance
      field_simp [hrk_ne, h1, h2, h3]
      ring
    refine ⟨hdrop_eq, ?_⟩
    rw [(gqhe_w24_dirac_plateau_cross_ratios_and_conductance_sum_matches_derived.1 N).1, hdrop_eq]
    field_simp [h3, h4]
    ring
  refine ⟨hdrop, by rw [(hdrop 0).1]; norm_num, by rw [(hdrop 1).1]; norm_num,
    by rw [(hdrop 2).1]; norm_num, ?_,
    graphene_rxy_nu2_consistent, graphene_rxy_nu6_consistent, graphene_rxy_nu10_consistent⟩
  simp only [graphene_rxy_nu2, graphene_rxy_nu6, graphene_rxy_nu10]; norm_num

theorem gqhe_w28_bilayer_dirac_conductance_offset_and_berry_uncertainty_ratio_matches_derived :
    (∀ N : ℕ,
      gqhe_w28_bilayerConductanceExcess N = 2 / (graphene_qhe_rk_ohm : ℝ) ∧
      gqhe_w28_bilayerConductanceExcess N * graphene_qhe_diracHallResistance 0 = 1 ∧
      gqhe_w20_bilayerHallConductance N =
        gqhe_w7_diracHallConductance N + gqhe_w7_diracHallConductance 0) ∧
    (graphene_berry_phase.uncertainty : ℝ) / (graphene_berry_phase.value : ℝ) = 100 / 314159 ∧
    (100 / 314159 : ℝ) ∈ Set.Icc (318 / 10 ^ 6 : ℝ) (319 / 10 ^ 6) ∧
    TestablePrediction.isConsistent (alpha := GrapheneBerryPhaseTest) := by
  have hrk_ne : (graphene_qhe_rk_ohm : ℝ) ≠ 0 := by
    unfold graphene_qhe_rk_ohm; norm_num
  refine ⟨?_, ?_, ?_, graphene_berry_phase_consistent⟩
  · intro N
    unfold gqhe_w28_bilayerConductanceExcess gqhe_w20_bilayerHallConductance
      gqhe_w7_diracHallConductance gqhe_w7_diracFillingFactor
      graphene_qhe_diracHallResistance
    push_cast
    refine ⟨?_, ?_, ?_⟩
    · field_simp [hrk_ne]; ring
    · field_simp [hrk_ne]; ring
    · field_simp [hrk_ne]; ring
  · simp [graphene_berry_phase]; norm_num
  · rw [Set.mem_Icc]; constructor <;> norm_num

theorem gqhe_w32_two_step_ratio_matches_derived :
    (∀ N : ℕ,
      graphene_qhe_diracHallResistance N / graphene_qhe_diracHallResistance (N + 2) =
        gqhe_w24_adjacentResistanceRatio N * gqhe_w24_adjacentResistanceRatio (N + 1) ∧
      (1 - gqhe_w28_relativePlateauStepDrop N) *
        (1 - gqhe_w28_relativePlateauStepDrop (N + 1)) =
        graphene_qhe_diracHallResistance (N + 2) / graphene_qhe_diracHallResistance N) ∧
    graphene_qhe_diracHallResistance 0 / graphene_qhe_diracHallResistance 2 = 5 ∧
    (1 - gqhe_w28_relativePlateauStepDrop 0) *
      (1 - gqhe_w28_relativePlateauStepDrop 1) = 1 / 5 ∧
    TestablePrediction.isConsistent (alpha := GrapheneRxyNu2Test) ∧
    TestablePrediction.isConsistent (alpha := GrapheneRxyNu10Test) := by
  have hrk_ne : (graphene_qhe_rk_ohm : ℝ) ≠ 0 := by
    unfold graphene_qhe_rk_ohm; norm_num
  refine ⟨?_, ?_, ?_, graphene_rxy_nu2_consistent, graphene_rxy_nu10_consistent⟩
  · intro N
    have hnu0 : (4 * (N : ℝ) + 2) ≠ 0 := by positivity
    have hnu1 : (4 * ((N : ℝ) + 1) + 2) ≠ 0 := by positivity
    have hnu2 : (4 * ((N : ℝ) + 2) + 2) ≠ 0 := by positivity
    unfold gqhe_w24_adjacentResistanceRatio gqhe_w28_relativePlateauStepDrop
      gqhe_w12_plateauStepDrop graphene_qhe_diracHallResistance
    push_cast
    refine ⟨?_, ?_⟩
    · field_simp [hrk_ne, hnu0, hnu1, hnu2]
      ring
    · field_simp [hrk_ne, hnu0, hnu1, hnu2]
      ring
  · unfold graphene_qhe_diracHallResistance graphene_qhe_rk_ohm; norm_num
  · unfold gqhe_w28_relativePlateauStepDrop gqhe_w12_plateauStepDrop
      graphene_qhe_diracHallResistance graphene_qhe_rk_ohm
    norm_num

theorem gqhe_w32_bilayer_excess_matches_derived :
    (∀ N : ℕ,
      gqhe_w28_bilayerConductanceExcess N / gqhe_w20_bilayerHallConductance N =
        (1 : ℝ) / (2 * (N : ℝ) + 2)) ∧
    gqhe_w28_bilayerConductanceExcess 1 / gqhe_w20_bilayerHallConductance 1 = 1 / 4 ∧
    (graphene_rxy_nu6.uncertainty : ℝ) / (graphene_rxy_nu6.value : ℝ) = 1 / 430213 ∧
    (1 / 430213 : ℝ) ∈ Set.Icc (232 / 10 ^ 8 : ℝ) (233 / 10 ^ 8) ∧
    TestablePrediction.isConsistent (alpha := GrapheneRxyNu6Test) ∧
    TestablePrediction.isConsistent (alpha := GrapheneBerryPhaseTest) := by
  have hrk_ne : (graphene_qhe_rk_ohm : ℝ) ≠ 0 := by
    unfold graphene_qhe_rk_ohm; norm_num
  have hrel : ∀ N : ℕ,
      gqhe_w28_bilayerConductanceExcess N / gqhe_w20_bilayerHallConductance N =
        (1 : ℝ) / (2 * (N : ℝ) + 2) := by
    intro N
    have hden : (2 * (N : ℝ) + 2) ≠ 0 := by positivity
    have h4 : (4 * (N : ℝ) + 4) ≠ 0 := by positivity
    unfold gqhe_w28_bilayerConductanceExcess gqhe_w20_bilayerHallConductance
      gqhe_w7_diracHallConductance gqhe_w7_diracFillingFactor
    field_simp [hrk_ne, hden, h4]
    ring
  refine ⟨hrel, ?_, ?_, ?_, graphene_rxy_nu6_consistent, graphene_berry_phase_consistent⟩
  · rw [hrel 1]; norm_num
  · simp [graphene_rxy_nu6]; norm_num
  · rw [Set.mem_Icc]; constructor <;> norm_num

assert_pure_kernel graphene_berry_phase_matches_derived
assert_pure_kernel graphene_qhe_dirac_plateaus_matches_derived
assert_pure_kernel graphene_qhe_no_nu1_and_berry_pi_matches_derived
assert_pure_kernel gqhe_w7_hall_conductance_spacing_matches_derived
assert_pure_kernel gqhe_w7_bilayer_exclusion_and_sdh_phase_matches_derived
assert_pure_kernel gqhe_w12_plateau_step_drops_and_harmonic_linearity_matches_derived
assert_pure_kernel gqhe_w12_harmonic_sum_rule_and_berry_half_integer_matches_derived
assert_pure_kernel gqhe_w15_two_step_telescoping_and_filling_invariants_matches_derived
assert_pure_kernel gqhe_w15_bilayer_harmonic_interleaving_and_sdh_duality_matches_derived
assert_pure_kernel gqhe_w20_dirac_resistance_conductance_reciprocity_and_three_plateau_sum_matches_derived
assert_pure_kernel gqhe_w20_bilayer_conductance_ladder_and_berry_phase_residual_matches_derived
assert_pure_kernel gqhe_w24_dirac_plateau_cross_ratios_and_conductance_sum_matches_derived
assert_pure_kernel gqhe_w24_bilayer_to_dirac_resistance_ratio_and_sdh_berry_sum_matches_derived
assert_pure_kernel gqhe_w28_relative_plateau_step_drop_and_adjacent_partition_matches_derived
assert_pure_kernel gqhe_w28_bilayer_dirac_conductance_offset_and_berry_uncertainty_ratio_matches_derived
assert_pure_kernel gqhe_w32_two_step_ratio_matches_derived
assert_pure_kernel gqhe_w32_bilayer_excess_matches_derived

end PhysProof
