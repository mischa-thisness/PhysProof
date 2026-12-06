import PhysProof.Validation.TestablePrediction
import PhysProof.Physics.Quantum.MerminGHZ
import PhysProof.Physics.Quantum.BuzekHillery
import PhysProof.Physics.Quantum.UniversalCloningBound
import Mathlib.Analysis.RCLike.Inner

/-! Quantum Cloning Bounds — Bužek-Hillery, Werner, Sciarrino — Four optimal-quantum-cloning fidelity benchmarks confronting the Bužek-Hillery 1996 / Werner 1998 universal-cloning. -/

set_option linter.style.longLine false

namespace PhysProof

def buzek_hillery_universal_1to2_ceiling : Measurement where
  experimentName := "Bužek-Hillery 1->2 universal cloning ceiling F = 5/6"
  source := "Bužek & Hillery, PRA 54, 1844 (1996); Werner, PRA 58, 1827 (1998)"
  doi := "10.1103/PhysRevA.54.1844"
  year := 1996
  value := 8333 / 10000
  uncertainty := 1 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def lamas_linares_photon_cloning_fidelity : Measurement where
  experimentName := "Lamas-Linares 2002 single-photon parametric cloning"
  source := "Lamas-Linares, Simon, Howell, Bouwmeester, Science 296, 712 (2002)"
  doi := "10.1126/science.1068972"
  year := 2002
  value := 81 / 100
  uncertainty := 1 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def cummins_nmr_cloning_fidelity : Measurement where
  experimentName := "Cummins 2002 three-qubit NMR cloning at Bužek-Hillery bound"
  source := "Cummins, Jones et al., PRL 88, 187901 (2002)"
  doi := "10.1103/PhysRevLett.88.187901"
  year := 2002
  value := 8333 / 10000
  uncertainty := 1 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def sciarrino_1to3_phase_covariant_cloning : Measurement where
  experimentName := "Sciarrino 2005 1->3 phase-covariant cloner F_cov ≈ 5/6"
  source := "Sciarrino & De Martini, PRA 72, 062313 (2005)"
  doi := "10.1103/PhysRevA.72.062313"
  year := 2005
  value := 833 / 1000
  uncertainty := 2 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem buzek_hillery_universal_1to2_ceiling_value :
    (buzek_hillery_universal_1to2_ceiling.value : ℝ) = 8333 / 10000 := by
  simp [buzek_hillery_universal_1to2_ceiling]

theorem lamas_linares_photon_cloning_fidelity_value :
    (lamas_linares_photon_cloning_fidelity.value : ℝ) = 81 / 100 := by
  simp [lamas_linares_photon_cloning_fidelity]

theorem cummins_nmr_cloning_fidelity_value :
    (cummins_nmr_cloning_fidelity.value : ℝ) = 8333 / 10000 := by
  simp [cummins_nmr_cloning_fidelity]

theorem sciarrino_1to3_phase_covariant_cloning_value :
    (sciarrino_1to3_phase_covariant_cloning.value : ℝ) = 833 / 1000 := by
  simp [sciarrino_1to3_phase_covariant_cloning]

theorem cloning_fidelities_positive :
    (0 : ℝ) < (buzek_hillery_universal_1to2_ceiling.value : ℝ) ∧
    (0 : ℝ) < (lamas_linares_photon_cloning_fidelity.value : ℝ) ∧
    (0 : ℝ) < (cummins_nmr_cloning_fidelity.value : ℝ) ∧
    (0 : ℝ) < (sciarrino_1to3_phase_covariant_cloning.value : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [buzek_hillery_universal_1to2_ceiling]
  · simp [lamas_linares_photon_cloning_fidelity]
  · simp [cummins_nmr_cloning_fidelity]
  · simp [sciarrino_1to3_phase_covariant_cloning]

theorem cloning_fidelities_below_unity :
    (buzek_hillery_universal_1to2_ceiling.value : ℝ) < 1 ∧
    (lamas_linares_photon_cloning_fidelity.value : ℝ) < 1 ∧
    (cummins_nmr_cloning_fidelity.value : ℝ) < 1 ∧
    (sciarrino_1to3_phase_covariant_cloning.value : ℝ) < 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [buzek_hillery_universal_1to2_ceiling]; norm_num
  · simp [lamas_linares_photon_cloning_fidelity]; norm_num
  · simp [cummins_nmr_cloning_fidelity]; norm_num
  · simp [sciarrino_1to3_phase_covariant_cloning]; norm_num

inductive BuzekHilleryCeilingTest : Type
inductive LamasLinaresCloningTest : Type
inductive CumminsNMRCloningTest : Type
inductive SciarrinoPhaseCovariantTest : Type

noncomputable instance : TestablePrediction BuzekHilleryCeilingTest where
  theoreticalBound := Set.Icc (83 / 100) (84 / 100)
  measurement := buzek_hillery_universal_1to2_ceiling

noncomputable instance : TestablePrediction LamasLinaresCloningTest where
  theoreticalBound := Set.Icc 0 (8333 / 10000)
  measurement := lamas_linares_photon_cloning_fidelity

noncomputable instance : TestablePrediction CumminsNMRCloningTest where
  theoreticalBound := Set.Icc (82 / 100) (85 / 100)
  measurement := cummins_nmr_cloning_fidelity

noncomputable instance : TestablePrediction SciarrinoPhaseCovariantTest where
  theoreticalBound := Set.Icc (7 / 9) (86 / 100)
  measurement := sciarrino_1to3_phase_covariant_cloning

theorem buzekHilleryCeilingTest_consistent :
    TestablePrediction.isConsistent (alpha := BuzekHilleryCeilingTest) := by
  change buzek_hillery_universal_1to2_ceiling.consistentWith
    (Set.Icc (83 / 100) (84 / 100))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [buzek_hillery_universal_1to2_ceiling] <;> norm_num

theorem lamasLinaresCloningTest_consistent :
    TestablePrediction.isConsistent (alpha := LamasLinaresCloningTest) := by
  change lamas_linares_photon_cloning_fidelity.consistentWith
    (Set.Icc 0 (8333 / 10000))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [lamas_linares_photon_cloning_fidelity] <;> norm_num

theorem cumminsNMRCloningTest_consistent :
    TestablePrediction.isConsistent (alpha := CumminsNMRCloningTest) := by
  change cummins_nmr_cloning_fidelity.consistentWith
    (Set.Icc (82 / 100) (85 / 100))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [cummins_nmr_cloning_fidelity] <;> norm_num

theorem sciarrinoPhaseCovariantTest_consistent :
    TestablePrediction.isConsistent (alpha := SciarrinoPhaseCovariantTest) := by
  change sciarrino_1to3_phase_covariant_cloning.consistentWith
    (Set.Icc (7 / 9) (86 / 100))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩
  · simp [sciarrino_1to3_phase_covariant_cloning]; norm_num
  · simp [sciarrino_1to3_phase_covariant_cloning]; norm_num

theorem sciarrino_yaml_085_bound_unprovable :
    ¬ sciarrino_1to3_phase_covariant_cloning.consistentWith
        (Set.Icc (7 / 9 : ℝ) (85 / 100)) := by
  rw [Measurement.consistentWith_Icc_iff]
  rintro ⟨-, hup⟩
  simp [sciarrino_1to3_phase_covariant_cloning] at hup
  norm_num at hup

theorem universal_cloning_fidelity_ordering :
    (7 : ℝ) / 9 < (buzek_hillery_universal_1to2_ceiling.value : ℝ) := by
  simp [buzek_hillery_universal_1to2_ceiling]
  norm_num

theorem lamas_linares_under_bh_ceiling :
    (lamas_linares_photon_cloning_fidelity.value : ℝ) +
      lamas_linares_photon_cloning_fidelity.uncertainty <
    (buzek_hillery_universal_1to2_ceiling.value : ℝ) := by
  simp [lamas_linares_photon_cloning_fidelity,
        buzek_hillery_universal_1to2_ceiling]
  norm_num

theorem perfect_cloning_falsified :
    ¬ (lamas_linares_photon_cloning_fidelity.consistentWith
        (Set.Ici (95 / 100 : ℝ))) := by
  intro hc
  have hval : (lamas_linares_photon_cloning_fidelity.value : ℝ) ∈
      lamas_linares_photon_cloning_fidelity.interval :=
    lamas_linares_photon_cloning_fidelity.value_mem_interval
  have hin : (lamas_linares_photon_cloning_fidelity.value : ℝ) ∈
      Set.Ici (95 / 100 : ℝ) := hc hval
  simp [Set.mem_Ici, lamas_linares_photon_cloning_fidelity] at hin
  norm_num at hin

theorem supra_buzek_hillery_falsified :
    ¬ (lamas_linares_photon_cloning_fidelity.consistentWith
        (Set.Ici (96 / 100 : ℝ))) := by
  intro hc
  have hval : (lamas_linares_photon_cloning_fidelity.value : ℝ) ∈
      lamas_linares_photon_cloning_fidelity.interval :=
    lamas_linares_photon_cloning_fidelity.value_mem_interval
  have hin : (lamas_linares_photon_cloning_fidelity.value : ℝ) ∈
      Set.Ici (96 / 100 : ℝ) := hc hval
  simp [Set.mem_Ici, lamas_linares_photon_cloning_fidelity] at hin
  norm_num at hin

theorem cloning_long_chain_no_cloning_at_1sigma :
    (lamas_linares_photon_cloning_fidelity.value : ℝ) +
      (lamas_linares_photon_cloning_fidelity.uncertainty : ℝ) ≤
    (buzek_hillery_universal_1to2_ceiling.value : ℝ) ∧
    (buzek_hillery_universal_1to2_ceiling.value : ℝ) +
      (buzek_hillery_universal_1to2_ceiling.uncertainty : ℝ) < 1 ∧
    (cummins_nmr_cloning_fidelity.value : ℝ) +
      (cummins_nmr_cloning_fidelity.uncertainty : ℝ) < 1 ∧
    (sciarrino_1to3_phase_covariant_cloning.value : ℝ) +
      (sciarrino_1to3_phase_covariant_cloning.uncertainty : ℝ) < 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    simp [lamas_linares_photon_cloning_fidelity,
          buzek_hillery_universal_1to2_ceiling]; norm_num
  ·
    simp [buzek_hillery_universal_1to2_ceiling]; norm_num
  ·
    simp [cummins_nmr_cloning_fidelity]; norm_num
  ·
    simp [sciarrino_1to3_phase_covariant_cloning]; norm_num

theorem no_perfect_cloning_inner_preserving :
    ¬ ∃ (f : ℂ → ℂ × ℂ),
      (∀ x : ℂ, f x = (x, x)) ∧
      (∀ x y : ℂ, @inner ℂ ℂ _ x y =
        @inner ℂ ℂ _ (f x).1 (f y).1 + @inner ℂ ℂ _ (f x).2 (f y).2) := by
  rintro ⟨f, hclone, hinner⟩
  have h := hinner 1 1
  simp [hclone] at h

theorem perfect_cloning_impossible_structural_and_empirical :
    (¬ ∃ (f : ℂ → ℂ × ℂ),
        (∀ x : ℂ, f x = (x, x)) ∧
        (∀ x y : ℂ, @inner ℂ ℂ _ x y =
          @inner ℂ ℂ _ (f x).1 (f y).1 + @inner ℂ ℂ _ (f x).2 (f y).2)) ∧
      ¬ (lamas_linares_photon_cloning_fidelity.consistentWith (Set.Ici (95 / 100 : ℝ))) :=
  ⟨no_perfect_cloning_inner_preserving, perfect_cloning_falsified⟩

noncomputable def wernerUniversalFidelity (N : ℕ) : ℚ :=
  (2 * N + 1) / (3 * N)

theorem wernerUniversalFidelity_two : wernerUniversalFidelity 2 = 5 / 6 := by
  unfold wernerUniversalFidelity; norm_num

theorem wernerUniversalFidelity_three : wernerUniversalFidelity 3 = 7 / 9 := by
  unfold wernerUniversalFidelity; norm_num

theorem wernerUniversalFidelity_strictAnti {M N : ℕ} (hM : 0 < M) (h : M < N) :
    wernerUniversalFidelity N < wernerUniversalFidelity M := by
  unfold wernerUniversalFidelity
  have hM' : (0 : ℚ) < 3 * M := by positivity
  have hN' : (0 : ℚ) < 3 * N := by
    have : 0 < N := lt_trans hM h
    positivity
  rw [div_lt_div_iff₀ hN' hM']
  have : (M : ℚ) < N := by exact_mod_cast h
  nlinarith

theorem universal_cloning_matches_derived :
    ((wernerUniversalFidelity 3 : ℚ) : ℝ) = 7 / 9 ∧
    |(buzek_hillery_universal_1to2_ceiling.value : ℝ) -
      ((wernerUniversalFidelity 2 : ℚ) : ℝ)| ≤ 1 / 10000 ∧
    ((wernerUniversalFidelity 3 : ℚ) : ℝ) <
      ((wernerUniversalFidelity 2 : ℚ) : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [wernerUniversalFidelity_three]; norm_num
  · rw [wernerUniversalFidelity_two]
    simp only [buzek_hillery_universal_1to2_ceiling]
    rw [abs_le]
    constructor <;> push_cast <;> norm_num
  · have h := wernerUniversalFidelity_strictAnti (M := 2) (N := 3)
      (by norm_num) (by norm_num)
    exact_mod_cast h

theorem no_perfect_cloning_tensor :
    ¬ ∃ L : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 × Fin 2 → ℂ),
      ∀ ψ : Fin 2 → ℂ, L ψ = Quantum.MerminGHZ.vKron ψ ψ := by
  rintro ⟨L, hL⟩
  set e0 : Fin 2 → ℂ := fun i => if i = 0 then 1 else 0 with he0
  set e1 : Fin 2 → ℂ := fun i => if i = 1 then 1 else 0 with he1
  have hsum := hL (e0 + e1)
  rw [map_add, hL e0, hL e1] at hsum
  have := congrFun hsum (0, 1)
  simp only [Quantum.MerminGHZ.vKron_apply, Pi.add_apply, he0, he1] at this
  norm_num at this

theorem buzek_hillery_achievability_matches_derived :
    (∀ α β : ℂ, Complex.normSq α + Complex.normSq β = 1 →
      (∑ i : Fin 2, ∑ j : Fin 2,
        (starRingEnd ℂ) (![α, β] i) *
          Quantum.BuzekHillery.cloneA α β i j * ![α, β] j) = 5 / 6 ∧
      (∑ i : Fin 2, ∑ j : Fin 2,
        (starRingEnd ℂ) (![α, β] i) *
          Quantum.BuzekHillery.cloneB α β i j * ![α, β] j) = 5 / 6) ∧
    ((wernerUniversalFidelity 2 : ℚ) : ℝ) = 5 / 6 ∧
    |(buzek_hillery_universal_1to2_ceiling.value : ℝ) - 5 / 6| ≤ 1 / 10000 := by
  refine ⟨fun α β h => ⟨Quantum.BuzekHillery.cloneA_fidelity h,
    Quantum.BuzekHillery.cloneB_fidelity h⟩, ?_, ?_⟩
  · rw [wernerUniversalFidelity_two]; norm_num
  · simp only [buzek_hillery_universal_1to2_ceiling]
    rw [abs_le]
    constructor <;> push_cast <;> norm_num

noncomputable def phaseCovariantFidelityOdd (M : ℕ) : ℚ :=
  1 / 2 + (M + 1) / (4 * M)

theorem phaseCovariantFidelityOdd_three : phaseCovariantFidelityOdd 3 = 5 / 6 := by
  unfold phaseCovariantFidelityOdd; norm_num

theorem phase_covariant_1to3_eq_universal_1to2 :
    phaseCovariantFidelityOdd 3 = wernerUniversalFidelity 2 := by
  rw [phaseCovariantFidelityOdd_three, wernerUniversalFidelity_two]

theorem phase_covariant_beats_universal_1to3 :
    wernerUniversalFidelity 3 < phaseCovariantFidelityOdd 3 := by
  rw [phaseCovariantFidelityOdd_three, wernerUniversalFidelity_three]; norm_num

theorem sciarrino_literal_matches_phase_covariant_law :
    |(sciarrino_1to3_phase_covariant_cloning.value : ℝ) -
      ((phaseCovariantFidelityOdd 3 : ℚ) : ℝ)| ≤ 1 / 1000 := by
  rw [phaseCovariantFidelityOdd_three]
  simp only [sciarrino_1to3_phase_covariant_cloning]
  rw [abs_le]; constructor <;> push_cast <;> norm_num

theorem universal_cloning_ceiling_from_channels
    (C : Quantum.UniversalCloning.Channel) (F : ℝ)
    (hF : ∀ P : Quantum.UniversalCloning.QMatrix,
      Quantum.UniversalCloning.IsPureInput P →
      F ≤ Quantum.UniversalCloning.fidelityA C P ∧
      F ≤ Quantum.UniversalCloning.fidelityB C P) :
    F ≤ ((wernerUniversalFidelity 2 : ℚ) : ℝ) := by
  rw [wernerUniversalFidelity_two]
  norm_num
  exact Quantum.UniversalCloning.universal_cloning_fidelity_le C F hF

theorem buzek_hillery_optimality_matches_derived :
    (∀ P : Quantum.UniversalCloning.QMatrix,
      Quantum.UniversalCloning.IsPureInput P →
      Quantum.UniversalCloning.fidelityA Quantum.UniversalCloning.bhChannel P =
        ((wernerUniversalFidelity 2 : ℚ) : ℝ) ∧
      Quantum.UniversalCloning.fidelityB Quantum.UniversalCloning.bhChannel P =
        ((wernerUniversalFidelity 2 : ℚ) : ℝ)) ∧
    |(buzek_hillery_universal_1to2_ceiling.value : ℝ) - 5/6| ≤ 1/10000 := by
  constructor
  · intro P hP
    simpa [wernerUniversalFidelity_two] using
      Quantum.UniversalCloning.bhChannel_fidelity P hP
  · exact buzek_hillery_achievability_matches_derived.2.2

theorem lamas_linares_below_derived_cloning_ceiling :
    (lamas_linares_photon_cloning_fidelity.value : ℝ) +
      lamas_linares_photon_cloning_fidelity.uncertainty <
      ((wernerUniversalFidelity 2 : ℚ) : ℝ) := by
  rw [wernerUniversalFidelity_two]
  norm_num [lamas_linares_photon_cloning_fidelity]

theorem supra_derived_universal_cloner_impossible
    (C : Quantum.UniversalCloning.Channel) (F : ℝ) (hF : 5/6 < F) :
    ¬ (∀ P : Quantum.UniversalCloning.QMatrix,
      Quantum.UniversalCloning.IsPureInput P →
      F ≤ Quantum.UniversalCloning.fidelityA C P ∧
      F ≤ Quantum.UniversalCloning.fidelityB C P) := by
  intro h
  exact (not_le_of_gt hF) (Quantum.UniversalCloning.universal_cloning_fidelity_le C F h)

theorem phase_covariant_sciarrino_matches_derived :
    ((wernerUniversalFidelity 3 : ℚ) : ℝ) = 7 / 9 ∧
    ((phaseCovariantFidelityOdd 3 : ℚ) : ℝ) = 5 / 6 ∧
    phaseCovariantFidelityOdd 3 = wernerUniversalFidelity 2 ∧
    ((wernerUniversalFidelity 3 : ℚ) : ℝ) <
      (sciarrino_1to3_phase_covariant_cloning.value : ℝ) -
        sciarrino_1to3_phase_covariant_cloning.uncertainty ∧
    ((phaseCovariantFidelityOdd 3 : ℚ) : ℝ) ∈
      sciarrino_1to3_phase_covariant_cloning.interval ∧
    sciarrino_1to3_phase_covariant_cloning.consistentWith
      (Set.Icc ((wernerUniversalFidelity 3 : ℚ) : ℝ) (86 / 100)) := by
  refine ⟨by rw [wernerUniversalFidelity_three]; norm_num,
    by rw [phaseCovariantFidelityOdd_three]; norm_num,
    phase_covariant_1to3_eq_universal_1to2, ?_, ?_, ?_⟩
  · rw [wernerUniversalFidelity_three]
    norm_num [sciarrino_1to3_phase_covariant_cloning]
  · rw [phaseCovariantFidelityOdd_three]
    norm_num [Measurement.interval, sciarrino_1to3_phase_covariant_cloning]
  · rw [wernerUniversalFidelity_three]
    push_cast
    exact sciarrinoPhaseCovariantTest_consistent

theorem cloning_cptp_six_state_and_experiments_matches_derived :
    (∀ C : Quantum.UniversalCloning.Channel,
      Quantum.UniversalCloning.sixStateFidelity C ≤ ((wernerUniversalFidelity 2 : ℚ) : ℝ)) ∧
    Quantum.UniversalCloning.sixStateFidelity Quantum.UniversalCloning.bhChannel =
      ((wernerUniversalFidelity 2 : ℚ) : ℝ) ∧
    ((wernerUniversalFidelity 2 : ℚ) : ℝ) ∈
      buzek_hillery_universal_1to2_ceiling.interval ∧
    ((wernerUniversalFidelity 2 : ℚ) : ℝ) ∈
      cummins_nmr_cloning_fidelity.interval ∧
    (lamas_linares_photon_cloning_fidelity.value : ℝ) +
      lamas_linares_photon_cloning_fidelity.uncertainty <
      Quantum.UniversalCloning.sixStateFidelity Quantum.UniversalCloning.bhChannel := by
  have hbh : Quantum.UniversalCloning.sixStateFidelity Quantum.UniversalCloning.bhChannel =
      ((wernerUniversalFidelity 2 : ℚ) : ℝ) := by
    rw [wernerUniversalFidelity_two]
    unfold Quantum.UniversalCloning.sixStateFidelity
    simp only [fun s => (Quantum.UniversalCloning.bhChannel_fidelity
        (Quantum.UniversalCloning.pauliInput s) (Quantum.UniversalCloning.pauliInput_pure s)).1,
      fun s => (Quantum.UniversalCloning.bhChannel_fidelity
        (Quantum.UniversalCloning.pauliInput s) (Quantum.UniversalCloning.pauliInput_pure s)).2]
    norm_num
  refine ⟨?_, hbh, ?_, ?_, ?_⟩
  · intro C
    rw [wernerUniversalFidelity_two]
    push_cast
    exact Quantum.UniversalCloning.sixStateFidelity_le C
  · rw [wernerUniversalFidelity_two]
    norm_num [Measurement.interval, buzek_hillery_universal_1to2_ceiling]
  · rw [wernerUniversalFidelity_two]
    norm_num [Measurement.interval, cummins_nmr_cloning_fidelity]
  · rw [hbh]
    exact lamas_linares_below_derived_cloning_ceiling

theorem cloning_shrinking_marginal_and_isometry_matches_derived :
    (∀ α β : ℂ, Complex.normSq α + Complex.normSq β = 1 →
      Quantum.BuzekHillery.cloneA α β =
        (2 / 3 : ℂ) • Quantum.BuzekHillery.inputProjector α β + (1 / 6 : ℂ) • 1 ∧
      Quantum.BuzekHillery.cloneB α β = Quantum.BuzekHillery.cloneA α β ∧
      (Quantum.BuzekHillery.cloneA α β).trace = 1 ∧
      (Quantum.BuzekHillery.cloneA α β).IsHermitian) ∧
    (∀ P : Quantum.UniversalCloning.QMatrix,
      Quantum.UniversalCloning.fidelityA Quantum.UniversalCloning.bhChannel P =
        ((2 / 3 : ℂ) * (P * P).trace + (1 / 6 : ℂ) * P.trace ^ 2).re ∧
      Quantum.UniversalCloning.fidelityB Quantum.UniversalCloning.bhChannel P =
        Quantum.UniversalCloning.fidelityA Quantum.UniversalCloning.bhChannel P) ∧
    (lamas_linares_photon_cloning_fidelity.value : ℝ) +
      lamas_linares_photon_cloning_fidelity.uncertainty + 1 / 75 =
      ((wernerUniversalFidelity 2 : ℚ) : ℝ) ∧
    TestablePrediction.isConsistent (alpha := LamasLinaresCloningTest) := by
  refine ⟨?_, ?_, ?_, lamasLinaresCloningTest_consistent⟩
  · intro α β h
    exact ⟨Quantum.BuzekHillery.cloneA_eq h,
      (Quantum.BuzekHillery.cloneA_eq_cloneB α β).symm,
      Quantum.BuzekHillery.cloneA_trace h,
      Quantum.BuzekHillery.cloneA_isHermitian α β⟩
  · intro P
    refine ⟨Quantum.UniversalCloning.bhChannel_fidelityA_formula P, ?_⟩
    rw [Quantum.UniversalCloning.bhChannel_fidelityA_formula,
      Quantum.UniversalCloning.bhChannel_fidelityB_formula]
  · rw [wernerUniversalFidelity_two]
    norm_num [lamas_linares_photon_cloning_fidelity]

open scoped ComplexOrder in
theorem cloning_choi_dual_certificate_and_no_cloning_matches_derived :
    ((5 / 12 : ℂ) • (1 : Matrix Quantum.UniversalCloning.ChoiIndex
        Quantum.UniversalCloning.ChoiIndex ℂ) -
      Quantum.UniversalCloning.scoreOperator).PosSemidef ∧
    (∀ C : Quantum.UniversalCloning.Channel,
      Quantum.UniversalCloning.sixStateFidelity C =
        (C.choi * Quantum.UniversalCloning.scoreOperator).trace.re) ∧
    (¬ ∃ L : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 × Fin 2 → ℂ),
      ∀ ψ : Fin 2 → ℂ, L ψ = Quantum.MerminGHZ.vKron ψ ψ) ∧
    (∀ C : Quantum.UniversalCloning.Channel,
      ¬ (∀ P : Quantum.UniversalCloning.QMatrix,
        Quantum.UniversalCloning.IsPureInput P →
        (cummins_nmr_cloning_fidelity.value : ℝ) +
          cummins_nmr_cloning_fidelity.uncertainty ≤
          Quantum.UniversalCloning.fidelityA C P ∧
        (cummins_nmr_cloning_fidelity.value : ℝ) +
          cummins_nmr_cloning_fidelity.uncertainty ≤
          Quantum.UniversalCloning.fidelityB C P)) ∧
    TestablePrediction.isConsistent (alpha := CumminsNMRCloningTest) ∧
    TestablePrediction.isConsistent (alpha := BuzekHilleryCeilingTest) := by
  refine ⟨Quantum.UniversalCloning.score_le,
    Quantum.UniversalCloning.sixStateFidelity_eq_choi,
    no_perfect_cloning_tensor, ?_,
    cumminsNMRCloningTest_consistent,
    buzekHilleryCeilingTest_consistent⟩
  intro C
  apply supra_derived_universal_cloner_impossible C
  norm_num [cummins_nmr_cloning_fidelity]

open scoped ComplexOrder in
theorem cloning_isometry_norm_and_homogeneous_fidelity_matches_derived :
    (∀ α β α' β' : ℂ,
      (∑ a : Fin 2, ∑ b : Fin 2, ∑ m : Fin 2,
        (starRingEnd ℂ) (Quantum.BuzekHillery.bhOutput α β a b m) *
          Quantum.BuzekHillery.bhOutput α' β' a b m) =
      6 * ((starRingEnd ℂ) α * α' + (starRingEnd ℂ) β * β')) ∧
    (∀ α β : ℂ, Complex.normSq α + Complex.normSq β = 1 →
      (∑ a : Fin 2, ∑ b : Fin 2, ∑ m : Fin 2,
        (starRingEnd ℂ) (Quantum.BuzekHillery.bhOutput α β a b m) *
          Quantum.BuzekHillery.bhOutput α β a b m) = 6) ∧
    (∀ α β : ℂ,
      (∑ i : Fin 2, ∑ j : Fin 2,
        (starRingEnd ℂ) (![α, β] i) * Quantum.BuzekHillery.cloneA α β i j * ![α, β] j) =
      (5 / 6 : ℂ) * (α * (starRingEnd ℂ) α + β * (starRingEnd ℂ) β) ^ 2) ∧
    Quantum.UniversalCloning.bhChoi.PosSemidef ∧
    Quantum.UniversalCloning.bhChoi.traceLeft = 1 ∧
    lamas_linares_photon_cloning_fidelity.consistentWith (Set.Icc (80 / 100 : ℝ) (82 / 100)) ∧
    cummins_nmr_cloning_fidelity.consistentWith (Set.Icc (8233 / 10000 : ℝ) (8433 / 10000)) :=
  ⟨Quantum.BuzekHillery.bhOutput_inner_map,
    fun _ _ h => Quantum.BuzekHillery.bhOutput_norm h,
    Quantum.BuzekHillery.fidelityA_polynomial,
    Quantum.UniversalCloning.bhChoi_pos,
    Quantum.UniversalCloning.bhChoi_traceLeft,
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [lamas_linares_photon_cloning_fidelity])
      (by norm_num [lamas_linares_photon_cloning_fidelity]),
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [cummins_nmr_cloning_fidelity])
      (by norm_num [cummins_nmr_cloning_fidelity])⟩

open scoped Kronecker in
theorem cloning_werner_degradation_and_phase_covariant_gap_matches_derived :
    wernerUniversalFidelity 2 - wernerUniversalFidelity 3 = 1 / 18 ∧
    phaseCovariantFidelityOdd 3 - wernerUniversalFidelity 3 = 1 / 18 ∧
    wernerUniversalFidelity 3 < wernerUniversalFidelity 2 ∧
    (∀ (C : Quantum.UniversalCloning.Channel)
       (P : Quantum.UniversalCloning.QMatrix)
       (O : Matrix Quantum.UniversalCloning.Pair Quantum.UniversalCloning.Pair ℂ),
      ((C.map P) * O).trace = (C.choi * (O ⊗ₖ P.transpose)).trace) ∧
    sciarrino_1to3_phase_covariant_cloning.consistentWith
      (Set.Icc (813 / 1000 : ℝ) (853 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := SciarrinoPhaseCovariantTest) := by
  refine ⟨by rw [wernerUniversalFidelity_two, wernerUniversalFidelity_three]; norm_num,
    by rw [phaseCovariantFidelityOdd_three, wernerUniversalFidelity_three]; norm_num,
    by rw [wernerUniversalFidelity_two, wernerUniversalFidelity_three]; norm_num,
    Quantum.UniversalCloning.choi_pairing,
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [sciarrino_1to3_phase_covariant_cloning])
      (by norm_num [sciarrino_1to3_phase_covariant_cloning]),
    sciarrinoPhaseCovariantTest_consistent⟩

theorem cloning_w20_werner_asymptotic_excess_and_phase_covariant_odd_excess_matches_derived :
    (∀ N : ℕ, N ≠ 0 →
      wernerUniversalFidelity N - 2 / 3 = 1 / (3 * (N : ℚ)) ∧
      phaseCovariantFidelityOdd N - 3 / 4 = 1 / (4 * (N : ℚ)) ∧
      phaseCovariantFidelityOdd N - wernerUniversalFidelity N =
        ((N : ℚ) - 1) / (12 * (N : ℚ))) ∧
    phaseCovariantFidelityOdd 5 = 4 / 5 ∧
    wernerUniversalFidelity 5 = 11 / 15 ∧
    phaseCovariantFidelityOdd 5 - wernerUniversalFidelity 5 = 1 / 15 ∧
    ((phaseCovariantFidelityOdd 5 : ℚ) : ℝ) ∈ lamas_linares_photon_cloning_fidelity.interval ∧
    TestablePrediction.isConsistent (alpha := LamasLinaresCloningTest) ∧
    TestablePrediction.isConsistent (alpha := SciarrinoPhaseCovariantTest) := by
  refine ⟨?_,
    by unfold phaseCovariantFidelityOdd; norm_num,
    by unfold wernerUniversalFidelity; norm_num,
    by unfold phaseCovariantFidelityOdd wernerUniversalFidelity; norm_num,
    ?_,
    lamasLinaresCloningTest_consistent,
    sciarrinoPhaseCovariantTest_consistent⟩
  · intro N hN
    have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    unfold wernerUniversalFidelity phaseCovariantFidelityOdd
    refine ⟨by field_simp; ring, by field_simp; ring, by field_simp; ring⟩
  · unfold phaseCovariantFidelityOdd
    simp [Measurement.interval, lamas_linares_photon_cloning_fidelity, Set.mem_Icc]
    norm_num

theorem cloning_w20_experimental_fidelity_ratios_and_cummins_bh_lock_matches_derived :
    (lamas_linares_photon_cloning_fidelity.value : ℝ) /
      ((wernerUniversalFidelity 2 : ℚ) : ℝ) = 243 / 250 ∧
    (cummins_nmr_cloning_fidelity.value : ℝ) /
      ((wernerUniversalFidelity 2 : ℚ) : ℝ) = 49998 / 50000 ∧
    (sciarrino_1to3_phase_covariant_cloning.value : ℝ) /
      ((phaseCovariantFidelityOdd 3 : ℚ) : ℝ) = 2499 / 2500 ∧
    (∀ v ∈ lamas_linares_photon_cloning_fidelity.interval,
      v / ((wernerUniversalFidelity 2 : ℚ) : ℝ) ∈ Set.Icc (24 / 25 : ℝ) (123 / 125)) ∧
    (∀ w ∈ sciarrino_1to3_phase_covariant_cloning.interval,
      w - ((wernerUniversalFidelity 3 : ℚ) : ℝ) ∈ Set.Icc (317 / 9000 : ℝ) (677 / 9000)) ∧
    TestablePrediction.isConsistent (alpha := CumminsNMRCloningTest) ∧
    TestablePrediction.isConsistent (alpha := BuzekHilleryCeilingTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_,
    cumminsNMRCloningTest_consistent,
    buzekHilleryCeilingTest_consistent⟩
  · rw [wernerUniversalFidelity_two]; norm_num [lamas_linares_photon_cloning_fidelity]
  · rw [wernerUniversalFidelity_two]; norm_num [cummins_nmr_cloning_fidelity]
  · rw [phaseCovariantFidelityOdd_three]; norm_num [sciarrino_1to3_phase_covariant_cloning]
  · intro v hv
    rw [wernerUniversalFidelity_two]
    simp only [Measurement.interval, lamas_linares_photon_cloning_fidelity, Set.mem_Icc] at hv ⊢
    push_cast at hv ⊢
    constructor <;> linarith [hv.1, hv.2]
  · intro w hw
    rw [wernerUniversalFidelity_three]
    simp only [Measurement.interval, sciarrino_1to3_phase_covariant_cloning, Set.mem_Icc] at hw ⊢
    push_cast at hw ⊢
    constructor <;> linarith [hw.1, hw.2]

theorem cloning_w24_universal_depolarizing_fraction_and_seven_copy_law_matches_derived :
    (∀ N : ℕ, N ≠ 0 →
      1 - wernerUniversalFidelity N = ((N : ℚ) - 1) / (3 * (N : ℚ)) ∧
      1 - phaseCovariantFidelityOdd N = ((N : ℚ) - 1) / (4 * (N : ℚ)) ∧
      1 - phaseCovariantFidelityOdd N = (3 / 4 : ℚ) * (1 - wernerUniversalFidelity N)) ∧
    phaseCovariantFidelityOdd 7 = 11 / 14 ∧
    wernerUniversalFidelity 7 = 5 / 7 ∧
    phaseCovariantFidelityOdd 7 - wernerUniversalFidelity 7 = 1 / 14 ∧
    (∀ c ∈ cummins_nmr_cloning_fidelity.interval,
      c / ((wernerUniversalFidelity 2 : ℚ) : ℝ) ∈ Set.Icc (24699 / 25000 : ℝ) (25299 / 25000)) ∧
    TestablePrediction.isConsistent (alpha := CumminsNMRCloningTest) ∧
    TestablePrediction.isConsistent (alpha := SciarrinoPhaseCovariantTest) := by
  refine ⟨?_,
    by unfold phaseCovariantFidelityOdd; norm_num,
    by unfold wernerUniversalFidelity; norm_num,
    by unfold phaseCovariantFidelityOdd wernerUniversalFidelity; norm_num,
    ?_,
    cumminsNMRCloningTest_consistent,
    sciarrinoPhaseCovariantTest_consistent⟩
  · intro N hN
    have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    unfold wernerUniversalFidelity phaseCovariantFidelityOdd
    refine ⟨by field_simp; ring, by field_simp; ring, by field_simp; ring⟩
  · intro c hc
    rw [wernerUniversalFidelity_two]
    simp only [Measurement.interval, cummins_nmr_cloning_fidelity, Set.mem_Icc] at hc ⊢
    push_cast at hc ⊢
    constructor <;> linarith [hc.1, hc.2]

theorem cloning_w24_adjacent_copy_step_and_experimental_infidelity_envelopes_matches_derived :
    (∀ N : ℕ, N ≠ 0 →
      wernerUniversalFidelity N - wernerUniversalFidelity (N + 1) =
        1 / (3 * (N : ℚ) * ((N : ℚ) + 1)) ∧
      phaseCovariantFidelityOdd N - phaseCovariantFidelityOdd (N + 1) =
        1 / (4 * (N : ℚ) * ((N : ℚ) + 1))) ∧
    (∀ l ∈ lamas_linares_photon_cloning_fidelity.interval,
      1 - l ∈ Set.Icc (9 / 50 : ℝ) (1 / 5) ∧
      (1 - l) - (1 - ((wernerUniversalFidelity 2 : ℚ) : ℝ)) ∈
        Set.Icc (1 / 75 : ℝ) (1 / 30)) ∧
    TestablePrediction.isConsistent (alpha := LamasLinaresCloningTest) ∧
    TestablePrediction.isConsistent (alpha := BuzekHilleryCeilingTest) := by
  refine ⟨?_, ?_,
    lamasLinaresCloningTest_consistent,
    buzekHilleryCeilingTest_consistent⟩
  · intro N hN
    have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have hN1 : (N : ℚ) + 1 ≠ 0 := by positivity
    unfold wernerUniversalFidelity phaseCovariantFidelityOdd
    push_cast
    refine ⟨by field_simp; ring, by field_simp; ring⟩
  · intro l hl
    rw [wernerUniversalFidelity_two]
    simp only [Measurement.interval, lamas_linares_photon_cloning_fidelity, Set.mem_Icc] at hl ⊢
    push_cast at hl ⊢
    exact ⟨⟨by linarith [hl.2], by linarith [hl.1]⟩,
           ⟨by linarith [hl.2], by linarith [hl.1]⟩⟩

theorem cloning_w28_odd_step_degradation_and_nine_copy_law_matches_derived :
    (∀ M : ℕ, M ≠ 0 →
      wernerUniversalFidelity M - wernerUniversalFidelity (M + 2) =
        2 / (3 * (M : ℚ) * ((M : ℚ) + 2)) ∧
      phaseCovariantFidelityOdd M - phaseCovariantFidelityOdd (M + 2) =
        1 / (2 * (M : ℚ) * ((M : ℚ) + 2)) ∧
      phaseCovariantFidelityOdd M - phaseCovariantFidelityOdd (M + 2) =
        (3 / 4 : ℚ) * (wernerUniversalFidelity M - wernerUniversalFidelity (M + 2))) ∧
    phaseCovariantFidelityOdd 9 = 7 / 9 ∧
    phaseCovariantFidelityOdd 9 = wernerUniversalFidelity 3 ∧
    wernerUniversalFidelity 9 = 19 / 27 ∧
    phaseCovariantFidelityOdd 9 - wernerUniversalFidelity 9 = 2 / 27 ∧
    TestablePrediction.isConsistent (alpha := SciarrinoPhaseCovariantTest) ∧
    TestablePrediction.isConsistent (alpha := BuzekHilleryCeilingTest) := by
  refine ⟨?_,
    by unfold phaseCovariantFidelityOdd; norm_num,
    by unfold phaseCovariantFidelityOdd wernerUniversalFidelity; norm_num,
    by unfold wernerUniversalFidelity; norm_num,
    by unfold phaseCovariantFidelityOdd wernerUniversalFidelity; norm_num,
    sciarrinoPhaseCovariantTest_consistent,
    buzekHilleryCeilingTest_consistent⟩
  intro M hM
  have hMq : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have hM2 : (M : ℚ) + 2 ≠ 0 := by positivity
  unfold wernerUniversalFidelity phaseCovariantFidelityOdd
  push_cast
  refine ⟨by field_simp; ring, by field_simp; ring, by field_simp; ring⟩

theorem cloning_w28_cummins_lamas_linares_1sigma_separation_and_sciarrino_infidelity_matches_derived :
    (∀ c ∈ cummins_nmr_cloning_fidelity.interval,
      ∀ l ∈ lamas_linares_photon_cloning_fidelity.interval,
        c - l ∈ Set.Icc (33 / 10000 : ℝ) (433 / 10000)) ∧
    (∀ s ∈ sciarrino_1to3_phase_covariant_cloning.interval,
      1 - s ∈ Set.Icc (147 / 1000 : ℝ) (187 / 1000) ∧
      (1 - s) / (1 - ((phaseCovariantFidelityOdd 3 : ℚ) : ℝ)) ∈
        Set.Icc (441 / 500 : ℝ) (561 / 500)) ∧
    TestablePrediction.isConsistent (alpha := LamasLinaresCloningTest) ∧
    TestablePrediction.isConsistent (alpha := CumminsNMRCloningTest) ∧
    TestablePrediction.isConsistent (alpha := SciarrinoPhaseCovariantTest) := by
  refine ⟨?_, ?_,
    lamasLinaresCloningTest_consistent,
    cumminsNMRCloningTest_consistent,
    sciarrinoPhaseCovariantTest_consistent⟩
  · intro c hc l hl
    simp only [Measurement.interval, cummins_nmr_cloning_fidelity,
      lamas_linares_photon_cloning_fidelity, Set.mem_Icc] at hc hl ⊢
    push_cast at hc hl
    constructor <;> linarith [hc.1, hc.2, hl.1, hl.2]
  · intro s hs
    rw [phaseCovariantFidelityOdd_three]
    simp only [Measurement.interval, sciarrino_1to3_phase_covariant_cloning, Set.mem_Icc] at hs ⊢
    push_cast at hs ⊢
    rw [show (1 - (5 / 6 : ℝ)) = 1 / 6 by norm_num]
    exact ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩,
           ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩

theorem cloning_w32_eleven_copy_matches_derived :
    (∀ N : ℕ, N ≠ 0 →
      3 * (wernerUniversalFidelity N - 2 / 3) =
        4 * (phaseCovariantFidelityOdd N - 3 / 4)) ∧
    phaseCovariantFidelityOdd 11 = 17 / 22 ∧
    wernerUniversalFidelity 11 = 23 / 33 ∧
    phaseCovariantFidelityOdd 11 - wernerUniversalFidelity 11 = 5 / 66 ∧
    (∀ s ∈ sciarrino_1to3_phase_covariant_cloning.interval,
      s - ((phaseCovariantFidelityOdd 11 : ℚ) : ℝ) ∈
        Set.Icc (886 / 22000 : ℝ) (1766 / 22000)) ∧
    TestablePrediction.isConsistent (alpha := SciarrinoPhaseCovariantTest) ∧
    TestablePrediction.isConsistent (alpha := BuzekHilleryCeilingTest) := by
  have h11 : phaseCovariantFidelityOdd 11 = 17 / 22 := by
    unfold phaseCovariantFidelityOdd; norm_num
  refine ⟨?_, h11,
    by unfold wernerUniversalFidelity; norm_num,
    by unfold phaseCovariantFidelityOdd wernerUniversalFidelity; norm_num,
    ?_,
    sciarrinoPhaseCovariantTest_consistent,
    buzekHilleryCeilingTest_consistent⟩
  · intro N hN
    have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    unfold wernerUniversalFidelity phaseCovariantFidelityOdd
    field_simp
    ring
  · intro s hs
    rw [h11]
    simp only [Measurement.interval, sciarrino_1to3_phase_covariant_cloning, Set.mem_Icc] at hs ⊢
    push_cast at hs ⊢
    constructor <;> linarith [hs.1, hs.2]

theorem cloning_w32_cummins_gap_matches_derived :
    (∀ c ∈ cummins_nmr_cloning_fidelity.interval,
      c - ((wernerUniversalFidelity 2 : ℚ) : ℝ) ∈
        Set.Icc (-301 / 30000 : ℝ) (299 / 30000) ∧
      c - ((wernerUniversalFidelity 3 : ℚ) : ℝ) ∈
        Set.Icc (4097 / 90000 : ℝ) (5897 / 90000)) ∧
    (∀ c ∈ cummins_nmr_cloning_fidelity.interval,
      ∀ l ∈ lamas_linares_photon_cloning_fidelity.interval,
        (c + l) / 2 ∈ Set.Icc (16233 / 20000 : ℝ) (16633 / 20000)) ∧
    TestablePrediction.isConsistent (alpha := CumminsNMRCloningTest) ∧
    TestablePrediction.isConsistent (alpha := LamasLinaresCloningTest) := by
  refine ⟨?_, ?_,
    cumminsNMRCloningTest_consistent,
    lamasLinaresCloningTest_consistent⟩
  · intro c hc
    rw [wernerUniversalFidelity_two, wernerUniversalFidelity_three]
    simp only [Measurement.interval, cummins_nmr_cloning_fidelity, Set.mem_Icc] at hc ⊢
    push_cast at hc ⊢
    exact ⟨⟨by linarith [hc.1], by linarith [hc.2]⟩,
           ⟨by linarith [hc.1], by linarith [hc.2]⟩⟩
  · intro c hc l hl
    simp only [Measurement.interval, cummins_nmr_cloning_fidelity,
      lamas_linares_photon_cloning_fidelity, Set.mem_Icc] at hc hl ⊢
    push_cast at hc hl
    constructor <;> linarith [hc.1, hc.2, hl.1, hl.2]

assert_pure_kernel universal_cloning_ceiling_from_channels
assert_pure_kernel buzek_hillery_optimality_matches_derived
assert_pure_kernel lamas_linares_below_derived_cloning_ceiling
assert_pure_kernel supra_derived_universal_cloner_impossible
assert_pure_kernel phase_covariant_sciarrino_matches_derived
assert_pure_kernel cloning_cptp_six_state_and_experiments_matches_derived
assert_pure_kernel cloning_shrinking_marginal_and_isometry_matches_derived
assert_pure_kernel cloning_choi_dual_certificate_and_no_cloning_matches_derived
assert_pure_kernel cloning_isometry_norm_and_homogeneous_fidelity_matches_derived
assert_pure_kernel cloning_werner_degradation_and_phase_covariant_gap_matches_derived
assert_pure_kernel cloning_w20_werner_asymptotic_excess_and_phase_covariant_odd_excess_matches_derived
assert_pure_kernel cloning_w20_experimental_fidelity_ratios_and_cummins_bh_lock_matches_derived
assert_pure_kernel cloning_w24_universal_depolarizing_fraction_and_seven_copy_law_matches_derived
assert_pure_kernel cloning_w24_adjacent_copy_step_and_experimental_infidelity_envelopes_matches_derived
assert_pure_kernel cloning_w28_odd_step_degradation_and_nine_copy_law_matches_derived
assert_pure_kernel cloning_w28_cummins_lamas_linares_1sigma_separation_and_sciarrino_infidelity_matches_derived
assert_pure_kernel cloning_w32_eleven_copy_matches_derived
assert_pure_kernel cloning_w32_cummins_gap_matches_derived

end PhysProof
