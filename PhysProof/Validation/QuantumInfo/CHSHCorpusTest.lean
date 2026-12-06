import PhysProof.Validation.TestablePrediction
import PhysProof.Validation.Falsifiability
import PhysProof.Physics.Quantum.BellTheorem
import PhysProof.Physics.Quantum.PauliCHSH
import PhysProof.Validation.ParticlePhysics.BellTest
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Eight published CHSH S-values (1998–2022) on six physical platforms — photons, NV spins, trapped ions, neutral atoms, superconducting qubits, Josephson phase qubits. -/

set_option linter.style.longLine false
namespace PhysProof

theorem chshCorpus_in_window (m : Measurement)
    (hlo : 2 < (m.value : ℝ) - m.uncertainty)
    (hhi : ((m.value : ℝ) + m.uncertainty) ^ 2 ≤ 8) :
    m.consistentWith (Set.Ioc 2 (2 * Real.sqrt 2)) := by
  unfold Measurement.consistentWith Measurement.interval
  refine (Set.Icc_subset_Ioc_iff m.interval_nonempty).mpr ⟨hlo, ?_⟩
  rw [two_sqrt_two_eq_sqrt_eight.1]
  exact Real.le_sqrt_of_sq_le hhi

example : (2 : ℝ) ∉ Set.Ioc (2 : ℝ) (2 * Real.sqrt 2) := fun h => lt_irrefl _ h.1
example : 2 * Real.sqrt 2 ∈ Set.Ioc (2 : ℝ) (2 * Real.sqrt 2) :=
  ⟨two_sqrt_two_eq_sqrt_eight.2, le_rfl⟩

def rosenfeld2017_chsh : Measurement where
  experimentName := "Rosenfeld 2017 CHSH (event-ready, entangled atoms, 398 m)"
  source := "Rosenfeld et al., Phys. Rev. Lett. 119, 010402 (2017)"
  doi := "10.1103/PhysRevLett.119.010402"
  year := 2017
  value := 2221 / 1000
  uncertainty := 33 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def weihs1998_chsh : Measurement where
  experimentName := "Weihs 1998 CHSH (strict Einstein locality, 400 m)"
  source := "Weihs, Jennewein, Simon, Weinfurter & Zeilinger, Phys. Rev. Lett. 81, 5039 (1998)"
  doi := "10.1103/PhysRevLett.81.5039"
  year := 1998
  value := 273 / 100
  uncertainty := 2 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def nadlinger2022_chsh : Measurement where
  experimentName := "Nadlinger 2022 CHSH (DIQKD link, two trapped-ion nodes)"
  source := "Nadlinger et al., Nature 607, 682-686 (2022)"
  doi := "10.1038/s41586-022-04941-5"
  year := 2022
  value := 2677 / 1000
  uncertainty := 6 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def hensen2016_chsh : Measurement where
  experimentName := "Hensen 2016 CHSH (loophole-free, NV spins, second run)"
  source := "Hensen et al., Sci. Rep. 6, 30289 (2016)"
  doi := "10.1038/srep30289"
  year := 2016
  value := 235 / 100
  uncertainty := 18 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def zhang2022_chsh : Measurement where
  experimentName := "Zhang 2022 CHSH (DIQKD, heralded Rb-atom entanglement, 400 m)"
  source := "Zhang et al., Nature 607, 687-691 (2022)"
  doi := "10.1038/s41586-022-04891-y"
  year := 2022
  value := 2578 / 1000
  uncertainty := 75 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def bbt2018_eth_chsh : Measurement where
  experimentName := "BIG Bell Test 2018 CHSH (human-chosen settings, superconducting qubits, ETH)"
  source := "The BIG Bell Test Collaboration, Nature 557, 212-216 (2018)"
  doi := "10.1038/s41586-018-0085-3"
  year := 2018
  value := 23066 / 10000
  uncertainty := 12 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def matsukevich2008_chsh : Measurement where
  experimentName := "Matsukevich 2008 CHSH (two remote Yb ions, detection loophole closed)"
  source := "Matsukevich et al., Phys. Rev. Lett. 100, 150404 (2008)"
  doi := "10.1103/PhysRevLett.100.150404"
  year := 2008
  value := 222 / 100
  uncertainty := 7 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def ansmann2009_chsh : Measurement where
  experimentName := "Ansmann 2009 CHSH (Josephson phase qubits, detection loophole closed)"
  source := "Ansmann et al., Nature 461, 504-506 (2009)"
  doi := "10.1038/nature08363"
  year := 2009
  value := 20732 / 10000
  uncertainty := 3 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

example : (ansmann2009_chsh.value : ℝ) - ansmann2009_chsh.uncertainty = 20729 / 10000 := by
  norm_num [ansmann2009_chsh]

inductive Rosenfeld2017CHSHTest : Type
inductive Weihs1998CHSHTest : Type
inductive Nadlinger2022CHSHTest : Type
inductive Hensen2016CHSHTest : Type
inductive Zhang2022CHSHTest : Type
inductive BBT2018ETHCHSHTest : Type
inductive Matsukevich2008CHSHTest : Type
inductive Ansmann2009CHSHTest : Type

noncomputable instance : TestablePrediction Rosenfeld2017CHSHTest where
  theoreticalBound := Set.Ioc 2 (2 * Real.sqrt 2)
  measurement := rosenfeld2017_chsh

noncomputable instance : TestablePrediction Weihs1998CHSHTest where
  theoreticalBound := Set.Ioc 2 (2 * Real.sqrt 2)
  measurement := weihs1998_chsh

noncomputable instance : TestablePrediction Nadlinger2022CHSHTest where
  theoreticalBound := Set.Ioc 2 (2 * Real.sqrt 2)
  measurement := nadlinger2022_chsh

noncomputable instance : TestablePrediction Hensen2016CHSHTest where
  theoreticalBound := Set.Ioc 2 (2 * Real.sqrt 2)
  measurement := hensen2016_chsh

noncomputable instance : TestablePrediction Zhang2022CHSHTest where
  theoreticalBound := Set.Ioc 2 (2 * Real.sqrt 2)
  measurement := zhang2022_chsh

noncomputable instance : TestablePrediction BBT2018ETHCHSHTest where
  theoreticalBound := Set.Ioc 2 (2 * Real.sqrt 2)
  measurement := bbt2018_eth_chsh

noncomputable instance : TestablePrediction Matsukevich2008CHSHTest where
  theoreticalBound := Set.Ioc 2 (2 * Real.sqrt 2)
  measurement := matsukevich2008_chsh

noncomputable instance : TestablePrediction Ansmann2009CHSHTest where
  theoreticalBound := Set.Ioc 2 (2 * Real.sqrt 2)
  measurement := ansmann2009_chsh

theorem rosenfeld2017CHSHTest_consistent :
    TestablePrediction.isConsistent (alpha := Rosenfeld2017CHSHTest) := by
  change rosenfeld2017_chsh.consistentWith (Set.Ioc 2 (2 * Real.sqrt 2))
  exact chshCorpus_in_window rosenfeld2017_chsh
    (by norm_num [rosenfeld2017_chsh]) (by norm_num [rosenfeld2017_chsh])

theorem weihs1998CHSHTest_consistent :
    TestablePrediction.isConsistent (alpha := Weihs1998CHSHTest) := by
  change weihs1998_chsh.consistentWith (Set.Ioc 2 (2 * Real.sqrt 2))
  exact chshCorpus_in_window weihs1998_chsh
    (by norm_num [weihs1998_chsh]) (by norm_num [weihs1998_chsh])

theorem nadlinger2022CHSHTest_consistent :
    TestablePrediction.isConsistent (alpha := Nadlinger2022CHSHTest) := by
  change nadlinger2022_chsh.consistentWith (Set.Ioc 2 (2 * Real.sqrt 2))
  exact chshCorpus_in_window nadlinger2022_chsh
    (by norm_num [nadlinger2022_chsh]) (by norm_num [nadlinger2022_chsh])

theorem hensen2016CHSHTest_consistent :
    TestablePrediction.isConsistent (alpha := Hensen2016CHSHTest) := by
  change hensen2016_chsh.consistentWith (Set.Ioc 2 (2 * Real.sqrt 2))
  exact chshCorpus_in_window hensen2016_chsh
    (by norm_num [hensen2016_chsh]) (by norm_num [hensen2016_chsh])

theorem zhang2022CHSHTest_consistent :
    TestablePrediction.isConsistent (alpha := Zhang2022CHSHTest) := by
  change zhang2022_chsh.consistentWith (Set.Ioc 2 (2 * Real.sqrt 2))
  exact chshCorpus_in_window zhang2022_chsh
    (by norm_num [zhang2022_chsh]) (by norm_num [zhang2022_chsh])

theorem bbt2018ETHCHSHTest_consistent :
    TestablePrediction.isConsistent (alpha := BBT2018ETHCHSHTest) := by
  change bbt2018_eth_chsh.consistentWith (Set.Ioc 2 (2 * Real.sqrt 2))
  exact chshCorpus_in_window bbt2018_eth_chsh
    (by norm_num [bbt2018_eth_chsh]) (by norm_num [bbt2018_eth_chsh])

theorem matsukevich2008CHSHTest_consistent :
    TestablePrediction.isConsistent (alpha := Matsukevich2008CHSHTest) := by
  change matsukevich2008_chsh.consistentWith (Set.Ioc 2 (2 * Real.sqrt 2))
  exact chshCorpus_in_window matsukevich2008_chsh
    (by norm_num [matsukevich2008_chsh]) (by norm_num [matsukevich2008_chsh])

theorem ansmann2009CHSHTest_consistent :
    TestablePrediction.isConsistent (alpha := Ansmann2009CHSHTest) := by
  change ansmann2009_chsh.consistentWith (Set.Ioc 2 (2 * Real.sqrt 2))
  exact chshCorpus_in_window ansmann2009_chsh
    (by norm_num [ansmann2009_chsh]) (by norm_num [ansmann2009_chsh])

theorem rosenfeld2017_violates_lhv : ¬ rosenfeld2017_chsh.consistentWith (Set.Icc 0 2) :=
  violates_lhv_of_lower_gt_two rosenfeld2017_chsh (by norm_num [rosenfeld2017_chsh])

theorem weihs1998_violates_lhv : ¬ weihs1998_chsh.consistentWith (Set.Icc 0 2) :=
  violates_lhv_of_lower_gt_two weihs1998_chsh (by norm_num [weihs1998_chsh])

theorem nadlinger2022_violates_lhv : ¬ nadlinger2022_chsh.consistentWith (Set.Icc 0 2) :=
  violates_lhv_of_lower_gt_two nadlinger2022_chsh (by norm_num [nadlinger2022_chsh])

theorem hensen2016_violates_lhv : ¬ hensen2016_chsh.consistentWith (Set.Icc 0 2) :=
  violates_lhv_of_lower_gt_two hensen2016_chsh (by norm_num [hensen2016_chsh])

theorem zhang2022_violates_lhv : ¬ zhang2022_chsh.consistentWith (Set.Icc 0 2) :=
  violates_lhv_of_lower_gt_two zhang2022_chsh (by norm_num [zhang2022_chsh])

theorem bbt2018_eth_violates_lhv : ¬ bbt2018_eth_chsh.consistentWith (Set.Icc 0 2) :=
  violates_lhv_of_lower_gt_two bbt2018_eth_chsh (by norm_num [bbt2018_eth_chsh])

theorem matsukevich2008_violates_lhv : ¬ matsukevich2008_chsh.consistentWith (Set.Icc 0 2) :=
  violates_lhv_of_lower_gt_two matsukevich2008_chsh (by norm_num [matsukevich2008_chsh])

theorem ansmann2009_violates_lhv : ¬ ansmann2009_chsh.consistentWith (Set.Icc 0 2) :=
  violates_lhv_of_lower_gt_two ansmann2009_chsh (by norm_num [ansmann2009_chsh])

def chshCorpus : List Measurement :=
  [rosenfeld2017_chsh, weihs1998_chsh, nadlinger2022_chsh, hensen2016_chsh,
   zhang2022_chsh, bbt2018_eth_chsh, matsukevich2008_chsh, ansmann2009_chsh]

theorem chshCorpus_length : chshCorpus.length = 8 := rfl

theorem chshCorpus_all_lower_edges_exceed_two :
    ∀ m ∈ chshCorpus, (2 : ℝ) < (m.value : ℝ) - m.uncertainty := by
  intro m hm
  simp only [chshCorpus, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [rosenfeld2017_chsh, weihs1998_chsh, nadlinger2022_chsh, hensen2016_chsh,
      zhang2022_chsh, bbt2018_eth_chsh, matsukevich2008_chsh, ansmann2009_chsh]

theorem chshCorpus_all_in_window :
    ∀ m ∈ chshCorpus, m.consistentWith (Set.Ioc 2 (2 * Real.sqrt 2)) := by
  intro m hm
  simp only [chshCorpus, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [rosenfeld2017CHSHTest_consistent, weihs1998CHSHTest_consistent,
    nadlinger2022CHSHTest_consistent, hensen2016CHSHTest_consistent,
    zhang2022CHSHTest_consistent, bbt2018ETHCHSHTest_consistent,
    matsukevich2008CHSHTest_consistent, ansmann2009CHSHTest_consistent]

theorem chshCorpus_lhv_separation :
    ∀ (model : LocalHiddenVariableModel), ∀ m ∈ chshCorpus,
      model.correlation 0 0 + model.correlation 0 1 +
      model.correlation 1 0 - model.correlation 1 1 <
      (m.value : ℝ) - m.uncertainty := by
  intro model m hm
  have hS := (abs_le.mp (chsh_inequality model)).2
  have hlo := chshCorpus_all_lower_edges_exceed_two m hm
  linarith

open scoped Matrix.Norms.L2Operator in
theorem chshCorpus_window_matches_derived :
    (∀ model : LocalHiddenVariableModel,
        model.correlation 0 0 + model.correlation 0 1 +
        model.correlation 1 0 - model.correlation 1 1 ≤ 2) ∧
    ‖PhysProof.Quantum.PauliCHSH.chshOp‖ = 2 * Real.sqrt 2 ∧
    ∀ m ∈ chshCorpus,
      m.consistentWith (Set.Ioc 2 ‖PhysProof.Quantum.PauliCHSH.chshOp‖) := by
  refine ⟨fun model => (abs_le.mp (chsh_inequality model)).2,
    PhysProof.Quantum.PauliCHSH.chsh_pauli_norm, ?_⟩
  rw [PhysProof.Quantum.PauliCHSH.chsh_pauli_norm]
  exact chshCorpus_all_in_window

open scoped Matrix.Norms.L2Operator in
theorem chsh_corpus_pauli_sq_window_matches_derived :
    Matrix.mulVec (PhysProof.Quantum.PauliCHSH.chshOp * PhysProof.Quantum.PauliCHSH.chshOp)
      PhysProof.Quantum.PauliCHSH.chshMaxVec =
      (8 : ℂ) • PhysProof.Quantum.PauliCHSH.chshMaxVec ∧
    ‖PhysProof.Quantum.PauliCHSH.chshOp‖ ^ 2 = 8 ∧
    (∀ m ∈ chshCorpus,
      ((m.value : ℝ) + m.uncertainty) ^ 2 ≤ ‖PhysProof.Quantum.PauliCHSH.chshOp‖ ^ 2 ∧
      m.consistentWith (Set.Ioc 2 ‖PhysProof.Quantum.PauliCHSH.chshOp‖)) := by
  have hnorm_sq : ‖PhysProof.Quantum.PauliCHSH.chshOp‖ ^ 2 = 8 := by
    rw [PhysProof.Quantum.PauliCHSH.chsh_pauli_norm]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [h2]
  refine ⟨PhysProof.Quantum.PauliCHSH.chshSq_mulVec_chshMaxVec, hnorm_sq, ?_⟩
  intro m hm
  refine ⟨?_, chshCorpus_window_matches_derived.2.2 m hm⟩
  rw [hnorm_sq]
  simp only [chshCorpus, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [rosenfeld2017_chsh, weihs1998_chsh, nadlinger2022_chsh, hensen2016_chsh,
      zhang2022_chsh, bbt2018_eth_chsh, matsukevich2008_chsh, ansmann2009_chsh]

open scoped Matrix.Norms.L2Operator in
theorem chsh_corpus_lhv_gap_matches_derived :
    (∀ model : LocalHiddenVariableModel,
      |model.correlation 0 0 + model.correlation 0 1 +
        model.correlation 1 0 - model.correlation 1 1| ≤ 2) ∧
    (ansmann2009_chsh.value : ℝ) - ansmann2009_chsh.uncertainty = 20729 / 10000 ∧
    (∀ (model : LocalHiddenVariableModel), ∀ m ∈ chshCorpus,
      model.correlation 0 0 + model.correlation 0 1 +
        model.correlation 1 0 - model.correlation 1 1 + 729 / 10000 ≤
        (m.value : ℝ) - m.uncertainty) ∧
    weihs1998_chsh.consistentWith (Set.Ioc 2 ‖PhysProof.Quantum.PauliCHSH.chshOp‖) ∧
    ansmann2009_chsh.consistentWith (Set.Ioc 2 ‖PhysProof.Quantum.PauliCHSH.chshOp‖) := by
  refine ⟨chsh_inequality, by norm_num [ansmann2009_chsh], ?_,
    chshCorpus_window_matches_derived.2.2 weihs1998_chsh (by simp [chshCorpus]),
    chshCorpus_window_matches_derived.2.2 ansmann2009_chsh (by simp [chshCorpus])⟩
  intro model m hm
  have hlhv : model.correlation 0 0 + model.correlation 0 1 +
      model.correlation 1 0 - model.correlation 1 1 ≤ 2 :=
    (abs_le.mp (chsh_inequality model)).2
  have hsep : (20729 / 10000 : ℝ) ≤ (m.value : ℝ) - m.uncertainty := by
    simp only [chshCorpus, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [rosenfeld2017_chsh, weihs1998_chsh, nadlinger2022_chsh, hensen2016_chsh,
        zhang2022_chsh, bbt2018_eth_chsh, matsukevich2008_chsh, ansmann2009_chsh]
  linarith

open scoped Matrix.Norms.L2Operator in
example : ((weihs1998_chsh.value : ℝ) + weihs1998_chsh.uncertainty) ^ 2 ≤
    ‖PhysProof.Quantum.PauliCHSH.chshOp‖ ^ 2 :=
  (chsh_corpus_pauli_sq_window_matches_derived.2.2 weihs1998_chsh (by simp [chshCorpus])).1

open scoped Kronecker Matrix Matrix.Norms.L2Operator in
theorem chsh_corpus_commutator_obstruction_matches_derived :
    (PhysProof.Quantum.PauliCHSH.A0 * PhysProof.Quantum.PauliCHSH.A1 -
      PhysProof.Quantum.PauliCHSH.A1 * PhysProof.Quantum.PauliCHSH.A0) *
    (PhysProof.Quantum.PauliCHSH.B0 * PhysProof.Quantum.PauliCHSH.B1 -
      PhysProof.Quantum.PauliCHSH.B1 * PhysProof.Quantum.PauliCHSH.B0) =
      (-4 : ℂ) • (PhysProof.Quantum.Pauli.σY ⊗ₖ PhysProof.Quantum.Pauli.σY) ∧
    (PhysProof.Quantum.Pauli.σY ⊗ₖ PhysProof.Quantum.Pauli.σY) *ᵥ
      PhysProof.Quantum.PauliCHSH.chshMaxVec =
      PhysProof.Quantum.PauliCHSH.chshMaxVec ∧
    ((weihs1998_chsh.value : ℝ) + weihs1998_chsh.uncertainty) ^ 2 = 121 / 16 ∧
    ((weihs1998_chsh.value : ℝ) + weihs1998_chsh.uncertainty) ^ 2 + 7 / 16 =
      ‖PhysProof.Quantum.PauliCHSH.chshOp‖ ^ 2 ∧
    ∀ m ∈ chshCorpus,
      m.consistentWith (Set.Ioc 2 ‖PhysProof.Quantum.PauliCHSH.chshOp‖) := by
  refine ⟨PhysProof.Quantum.PauliCHSH.chsh_obstruction,
    PhysProof.Quantum.PauliCHSH.σYσY_mulVec_chshMaxVec,
    by norm_num [weihs1998_chsh], ?_, chshCorpus_window_matches_derived.2.2⟩
  rw [chsh_corpus_pauli_sq_window_matches_derived.2.1]
  norm_num [weihs1998_chsh]

open scoped Matrix.Norms.L2Operator in
theorem chsh_corpus_diqkd_nodes_matches_derived :
    ‖PhysProof.Quantum.PauliCHSH.chshOp‖ ≤ 2 * Real.sqrt 2 ∧
    2 * Real.sqrt 2 ≤ ‖PhysProof.Quantum.PauliCHSH.chshOp‖ ∧
    (nadlinger2022_chsh.value : ℝ) - nadlinger2022_chsh.uncertainty - 2 = 671 / 1000 ∧
    (zhang2022_chsh.value : ℝ) - zhang2022_chsh.uncertainty - 2 = 503 / 1000 ∧
    nadlinger2022_chsh.consistentWith (Set.Ioc 2 ‖PhysProof.Quantum.PauliCHSH.chshOp‖) ∧
    zhang2022_chsh.consistentWith (Set.Ioc 2 ‖PhysProof.Quantum.PauliCHSH.chshOp‖) := by
  refine ⟨PhysProof.Quantum.PauliCHSH.chsh_pauli_ceiling,
    PhysProof.Quantum.PauliCHSH.chsh_pauli_saturation,
    by norm_num [nadlinger2022_chsh],
    by norm_num [zhang2022_chsh],
    chshCorpus_window_matches_derived.2.2 nadlinger2022_chsh (by simp [chshCorpus]),
    chshCorpus_window_matches_derived.2.2 zhang2022_chsh (by simp [chshCorpus])⟩

open scoped Kronecker Matrix Matrix.Norms.L2Operator in
theorem chsh_corpus_su2_commutators_and_matter_nodes_matches_derived :
    PhysProof.Quantum.PauliCHSH.A0 * PhysProof.Quantum.PauliCHSH.A1 -
      PhysProof.Quantum.PauliCHSH.A1 * PhysProof.Quantum.PauliCHSH.A0 =
      (2 * Complex.I) • (PhysProof.Quantum.Pauli.σY ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
    PhysProof.Quantum.PauliCHSH.B0 * PhysProof.Quantum.PauliCHSH.B1 -
      PhysProof.Quantum.PauliCHSH.B1 * PhysProof.Quantum.PauliCHSH.B0 =
      (2 * Complex.I) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ PhysProof.Quantum.Pauli.σY) ∧
    PhysProof.Quantum.PauliCHSH.chshOp * PhysProof.Quantum.PauliCHSH.chshOp =
      4 + (4 : ℂ) • (PhysProof.Quantum.Pauli.σY ⊗ₖ PhysProof.Quantum.Pauli.σY) ∧
    (rosenfeld2017_chsh.value : ℝ) - rosenfeld2017_chsh.uncertainty - 2 = 47 / 250 ∧
    (hensen2016_chsh.value : ℝ) - hensen2016_chsh.uncertainty - 2 = 17 / 100 ∧
    rosenfeld2017_chsh.consistentWith (Set.Ioc 2 ‖PhysProof.Quantum.PauliCHSH.chshOp‖) ∧
    hensen2016_chsh.consistentWith (Set.Ioc 2 ‖PhysProof.Quantum.PauliCHSH.chshOp‖) := by
  refine ⟨PhysProof.Quantum.PauliCHSH.A0A1_commutator,
    PhysProof.Quantum.PauliCHSH.B0B1_commutator,
    PhysProof.Quantum.PauliCHSH.pauli_chsh_sq_explicit,
    by norm_num [rosenfeld2017_chsh],
    by norm_num [hensen2016_chsh],
    chshCorpus_window_matches_derived.2.2 rosenfeld2017_chsh (by simp [chshCorpus]),
    chshCorpus_window_matches_derived.2.2 hensen2016_chsh (by simp [chshCorpus])⟩

open scoped Matrix.Norms.L2Operator in
theorem chsh_corpus_involution_squares_and_solid_state_ion_matches_derived :
    PhysProof.Quantum.PauliCHSH.A0 * PhysProof.Quantum.PauliCHSH.A0 = 1 ∧
    PhysProof.Quantum.PauliCHSH.A1 * PhysProof.Quantum.PauliCHSH.A1 = 1 ∧
    PhysProof.Quantum.PauliCHSH.B0 * PhysProof.Quantum.PauliCHSH.B0 = 1 ∧
    PhysProof.Quantum.PauliCHSH.B1 * PhysProof.Quantum.PauliCHSH.B1 = 1 ∧
    (bbt2018_eth_chsh.value : ℝ) - bbt2018_eth_chsh.uncertainty - 2 = 1527 / 5000 ∧
    (matsukevich2008_chsh.value : ℝ) - matsukevich2008_chsh.uncertainty - 2 = 3 / 20 ∧
    bbt2018_eth_chsh.consistentWith (Set.Ioc 2 ‖PhysProof.Quantum.PauliCHSH.chshOp‖) ∧
    matsukevich2008_chsh.consistentWith (Set.Ioc 2 ‖PhysProof.Quantum.PauliCHSH.chshOp‖) := by
  refine ⟨PhysProof.Quantum.PauliCHSH.A0_sq,
    PhysProof.Quantum.PauliCHSH.A1_sq,
    PhysProof.Quantum.PauliCHSH.B0_sq,
    PhysProof.Quantum.PauliCHSH.B1_sq,
    by norm_num [bbt2018_eth_chsh],
    by norm_num [matsukevich2008_chsh],
    chshCorpus_window_matches_derived.2.2 bbt2018_eth_chsh (by simp [chshCorpus]),
    chshCorpus_window_matches_derived.2.2 matsukevich2008_chsh (by simp [chshCorpus])⟩

open scoped Matrix.Norms.L2Operator in
theorem chsh_corpus_extremal_span_and_disjointness_matches_derived :
    ‖PhysProof.Quantum.PauliCHSH.chshOp‖ = 2 * Real.sqrt 2 ∧
    (weihs1998_chsh.value : ℝ) - (ansmann2009_chsh.value : ℝ) = 821 / 1250 ∧
    ansmann2009_chsh.disjointFrom weihs1998_chsh ∧
    (∀ m ∈ chshCorpus,
      (ansmann2009_chsh.value : ℝ) ≤ (m.value : ℝ) ∧
      (m.value : ℝ) ≤ (weihs1998_chsh.value : ℝ) ∧
      m.consistentWith (Set.Ioc 2 ‖PhysProof.Quantum.PauliCHSH.chshOp‖)) := by
  refine ⟨PhysProof.Quantum.PauliCHSH.chsh_pauli_norm,
    by norm_num [weihs1998_chsh, ansmann2009_chsh], ?_, ?_⟩
  · unfold Measurement.disjointFrom Measurement.interval
    rw [Set.disjoint_left]
    rintro x ⟨_, hhi⟩ ⟨hlo, _⟩
    norm_num [ansmann2009_chsh, weihs1998_chsh] at hhi hlo
    linarith
  · intro m hm
    refine ⟨?_, ?_, chshCorpus_window_matches_derived.2.2 m hm⟩
    · simp only [chshCorpus, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [rosenfeld2017_chsh, weihs1998_chsh, nadlinger2022_chsh, hensen2016_chsh,
          zhang2022_chsh, bbt2018_eth_chsh, matsukevich2008_chsh, ansmann2009_chsh]
    · simp only [chshCorpus, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [rosenfeld2017_chsh, weihs1998_chsh, nadlinger2022_chsh, hensen2016_chsh,
          zhang2022_chsh, bbt2018_eth_chsh, matsukevich2008_chsh, ansmann2009_chsh]

open scoped Matrix.Norms.L2Operator in
theorem chsh_corpus_normalized_sq_and_diqkd_separation_matches_derived :
    (‖PhysProof.Quantum.PauliCHSH.chshOp‖ / 2) ^ 2 = 2 ∧
    (∀ m ∈ chshCorpus,
      1 < (((m.value : ℝ) - m.uncertainty) / 2) ^ 2 ∧
      (((m.value : ℝ) + m.uncertainty) / 2) ^ 2 ≤
        (‖PhysProof.Quantum.PauliCHSH.chshOp‖ / 2) ^ 2) ∧
    (nadlinger2022_chsh.value : ℝ) - (zhang2022_chsh.value : ℝ) = 99 / 1000 ∧
    zhang2022_chsh.disjointFrom nadlinger2022_chsh := by
  have hsq8 := chsh_corpus_pauli_sq_window_matches_derived.2.1
  have hnorm2 : (‖PhysProof.Quantum.PauliCHSH.chshOp‖ / 2) ^ 2 = 2 := by
    calc (‖PhysProof.Quantum.PauliCHSH.chshOp‖ / 2) ^ 2
        = ‖PhysProof.Quantum.PauliCHSH.chshOp‖ ^ 2 / 4 := by ring
      _ = 2 := by rw [hsq8]; norm_num
  refine ⟨hnorm2, ?_,
    by norm_num [nadlinger2022_chsh, zhang2022_chsh], ?_⟩
  · intro m hm
    have hwin := chsh_corpus_pauli_sq_window_matches_derived.2.2 m hm
    have hhi : ((m.value : ℝ) + m.uncertainty) ^ 2 ≤ 8 := by
      linarith [hwin.1, hsq8]
    have hlo : 4 < ((m.value : ℝ) - m.uncertainty) ^ 2 := by
      simp only [chshCorpus, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [rosenfeld2017_chsh, weihs1998_chsh, nadlinger2022_chsh, hensen2016_chsh,
          zhang2022_chsh, bbt2018_eth_chsh, matsukevich2008_chsh, ansmann2009_chsh]
    rw [hnorm2,
        show (((m.value : ℝ) - m.uncertainty) / 2) ^ 2 =
          ((m.value : ℝ) - m.uncertainty) ^ 2 / 4 by ring,
        show (((m.value : ℝ) + m.uncertainty) / 2) ^ 2 =
          ((m.value : ℝ) + m.uncertainty) ^ 2 / 4 by ring]
    constructor <;> linarith
  · unfold Measurement.disjointFrom Measurement.interval
    rw [Set.disjoint_left]
    rintro x ⟨_, hhi⟩ ⟨hlo, _⟩
    norm_num [zhang2022_chsh, nadlinger2022_chsh] at hhi hlo
    linarith

open scoped Matrix.Norms.L2Operator in
theorem chsh_corpus_squared_lhv_gap_and_solid_state_disjointness_matches_derived :
    ‖PhysProof.Quantum.PauliCHSH.chshOp‖ ^ 2 - (2 : ℝ) ^ 2 = 4 ∧
    (∀ m ∈ chshCorpus,
      (29691441 / 100000000 : ℝ) ≤ ((m.value : ℝ) - m.uncertainty) ^ 2 - (2 : ℝ) ^ 2 ∧
      ((m.value : ℝ) + m.uncertainty) ^ 2 ≤ ‖PhysProof.Quantum.PauliCHSH.chshOp‖ ^ 2) ∧
    (bbt2018_eth_chsh.value : ℝ) - (ansmann2009_chsh.value : ℝ) = 1167 / 5000 ∧
    ansmann2009_chsh.disjointFrom bbt2018_eth_chsh ∧
    ansmann2009_chsh.consistentWith (Set.Icc (20729 / 10000 : ℝ) (20735 / 10000)) ∧
    bbt2018_eth_chsh.consistentWith (Set.Icc (23054 / 10000 : ℝ) (23078 / 10000)) := by
  have hsq8 := chsh_corpus_pauli_sq_window_matches_derived.2.1
  refine ⟨by linarith [hsq8], ?_,
    by norm_num [bbt2018_eth_chsh, ansmann2009_chsh],
    Measurement.disjointFrom_of_upper_lt_lower _ _
      (by norm_num [ansmann2009_chsh, bbt2018_eth_chsh]),
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [ansmann2009_chsh]) (by norm_num [ansmann2009_chsh]),
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [bbt2018_eth_chsh]) (by norm_num [bbt2018_eth_chsh])⟩
  intro m hm
  refine ⟨?_, (chsh_corpus_pauli_sq_window_matches_derived.2.2 m hm).1⟩
  simp only [chshCorpus, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [rosenfeld2017_chsh, weihs1998_chsh, nadlinger2022_chsh, hensen2016_chsh,
      zhang2022_chsh, bbt2018_eth_chsh, matsukevich2008_chsh, ansmann2009_chsh]

open scoped Matrix.Norms.L2Operator in
theorem chsh_corpus_bell_eigenvalue_and_matter_ion_disjointness_matches_derived :
    (‖PhysProof.Quantum.PauliCHSH.chshOp‖ - 2) *
      (‖PhysProof.Quantum.PauliCHSH.chshOp‖ + 2) = 4 ∧
    Matrix.mulVec (PhysProof.Quantum.PauliCHSH.chshOp * PhysProof.Quantum.PauliCHSH.chshOp)
      PhysProof.Quantum.PauliCHSH.chshMaxVec =
      (8 : ℂ) • PhysProof.Quantum.PauliCHSH.chshMaxVec ∧
    rosenfeld2017_chsh.disjointFrom zhang2022_chsh ∧
    matsukevich2008_chsh.disjointFrom zhang2022_chsh ∧
    nadlinger2022_chsh.disjointFrom weihs1998_chsh ∧
    rosenfeld2017_chsh.consistentWith (Set.Icc (2188 / 1000 : ℝ) (2254 / 1000)) ∧
    weihs1998_chsh.consistentWith (Set.Icc (271 / 100 : ℝ) (275 / 100)) := by
  have hsq8 := chsh_corpus_pauli_sq_window_matches_derived.2.1
  have hconj : (‖PhysProof.Quantum.PauliCHSH.chshOp‖ - 2) *
      (‖PhysProof.Quantum.PauliCHSH.chshOp‖ + 2) = 4 := by
    calc (‖PhysProof.Quantum.PauliCHSH.chshOp‖ - 2) *
        (‖PhysProof.Quantum.PauliCHSH.chshOp‖ + 2)
        = ‖PhysProof.Quantum.PauliCHSH.chshOp‖ ^ 2 - 4 := by ring
      _ = 4 := by linarith [hsq8]
  exact ⟨hconj,
    PhysProof.Quantum.PauliCHSH.chshSq_mulVec_chshMaxVec,
    Measurement.disjointFrom_of_upper_lt_lower _ _
      (by norm_num [rosenfeld2017_chsh, zhang2022_chsh]),
    Measurement.disjointFrom_of_upper_lt_lower _ _
      (by norm_num [matsukevich2008_chsh, zhang2022_chsh]),
    Measurement.disjointFrom_of_upper_lt_lower _ _
      (by norm_num [nadlinger2022_chsh, weihs1998_chsh]),
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [rosenfeld2017_chsh]) (by norm_num [rosenfeld2017_chsh]),
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [weihs1998_chsh]) (by norm_num [weihs1998_chsh])⟩

open scoped Matrix.Norms.L2Operator in
theorem chsh_corpus_fourth_power_ceiling_and_sigma_significance_matches_derived :
    (‖PhysProof.Quantum.PauliCHSH.chshOp‖ ^ 2 - 4) ^ 2 = 16 ∧
    ‖PhysProof.Quantum.PauliCHSH.chshOp‖ ^ 4 = 64 ∧
    (∀ m ∈ chshCorpus,
      16 < ((m.value : ℝ) - m.uncertainty) ^ 4 ∧
      ((m.value : ℝ) + m.uncertainty) ^ 4 ≤ ‖PhysProof.Quantum.PauliCHSH.chshOp‖ ^ 4) ∧
    ((ansmann2009_chsh.value : ℝ) - 2) / ansmann2009_chsh.uncertainty = 244 ∧
    ((bbt2018_eth_chsh.value : ℝ) - 2) / bbt2018_eth_chsh.uncertainty = 511 / 2 ∧
    ((nadlinger2022_chsh.value : ℝ) - 2) / nadlinger2022_chsh.uncertainty = 677 / 6 ∧
    ((weihs1998_chsh.value : ℝ) - 2) / weihs1998_chsh.uncertainty = 73 / 2 ∧
    nadlinger2022_chsh.consistentWith (Set.Icc (2671 / 1000 : ℝ) (2683 / 1000)) ∧
    zhang2022_chsh.consistentWith (Set.Icc (2503 / 1000 : ℝ) (2653 / 1000)) := by
  have hsq8 := chsh_corpus_pauli_sq_window_matches_derived.2.1
  have hpow4 : ‖PhysProof.Quantum.PauliCHSH.chshOp‖ ^ 4 = 64 := by
    calc ‖PhysProof.Quantum.PauliCHSH.chshOp‖ ^ 4
        = (‖PhysProof.Quantum.PauliCHSH.chshOp‖ ^ 2) ^ 2 := by ring
      _ = 64 := by rw [hsq8]; norm_num
  refine ⟨by rw [hsq8]; norm_num, hpow4, ?_,
    by norm_num [ansmann2009_chsh],
    by norm_num [bbt2018_eth_chsh],
    by norm_num [nadlinger2022_chsh],
    by norm_num [weihs1998_chsh],
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [nadlinger2022_chsh]) (by norm_num [nadlinger2022_chsh]),
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [zhang2022_chsh]) (by norm_num [zhang2022_chsh])⟩
  intro m hm
  rw [hpow4]
  simp only [chshCorpus, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    constructor <;>
    norm_num [rosenfeld2017_chsh, weihs1998_chsh, nadlinger2022_chsh, hensen2016_chsh,
      zhang2022_chsh, bbt2018_eth_chsh, matsukevich2008_chsh, ansmann2009_chsh]

open scoped Matrix.Norms.L2Operator in
theorem chsh_corpus_tsirelson_squared_headroom_and_ion_chain_matches_derived :
    (∀ m ∈ chshCorpus,
      (7 / 16 : ℝ) ≤
        ‖PhysProof.Quantum.PauliCHSH.chshOp‖ ^ 2 -
          ((m.value : ℝ) + m.uncertainty) ^ 2) ∧
    ansmann2009_chsh.disjointFrom matsukevich2008_chsh ∧
    matsukevich2008_chsh.disjointFrom bbt2018_eth_chsh ∧
    bbt2018_eth_chsh.disjointFrom nadlinger2022_chsh ∧
    (nadlinger2022_chsh.value : ℝ) - (matsukevich2008_chsh.value : ℝ) = 457 / 1000 ∧
    matsukevich2008_chsh.consistentWith (Set.Icc (215 / 100 : ℝ) (229 / 100)) ∧
    hensen2016_chsh.consistentWith (Set.Icc (217 / 100 : ℝ) (253 / 100)) := by
  have hsq8 := chsh_corpus_pauli_sq_window_matches_derived.2.1
  refine ⟨?_,
    Measurement.disjointFrom_of_upper_lt_lower _ _
      (by norm_num [ansmann2009_chsh, matsukevich2008_chsh]),
    Measurement.disjointFrom_of_upper_lt_lower _ _
      (by norm_num [matsukevich2008_chsh, bbt2018_eth_chsh]),
    Measurement.disjointFrom_of_upper_lt_lower _ _
      (by norm_num [bbt2018_eth_chsh, nadlinger2022_chsh]),
    by norm_num [nadlinger2022_chsh, matsukevich2008_chsh],
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [matsukevich2008_chsh]) (by norm_num [matsukevich2008_chsh]),
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [hensen2016_chsh]) (by norm_num [hensen2016_chsh])⟩
  intro m hm
  rw [hsq8]
  simp only [chshCorpus, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [rosenfeld2017_chsh, weihs1998_chsh, nadlinger2022_chsh, hensen2016_chsh,
      zhang2022_chsh, bbt2018_eth_chsh, matsukevich2008_chsh, ansmann2009_chsh]

open scoped Matrix.Norms.L2Operator in
theorem chsh_corpus_normalized_excess_corridor_and_photonic_hierarchy_matches_derived :
    (‖Quantum.PauliCHSH.chshOp‖ ^ 2 - 2 ^ 2) / 2 ^ 2 = 1 ∧
    (∀ m ∈ chshCorpus,
      ((m.value : ℝ) ^ 2 - 4) / (‖Quantum.PauliCHSH.chshOp‖ ^ 2 - 4) ∈ Set.Ioo (0 : ℝ) 1) ∧
    ((weihs1998_chsh.value : ℝ) ^ 2 - 4) / (‖Quantum.PauliCHSH.chshOp‖ ^ 2 - 4) = 34529 / 40000 ∧
    ((nadlinger2022_chsh.value : ℝ) ^ 2 - 4) / (‖Quantum.PauliCHSH.chshOp‖ ^ 2 - 4) =
      3166329 / 4000000 ∧
    nadlinger2022_chsh.disjointFrom weihs1998_chsh ∧
    weihs1998_chsh.consistentWith (Set.Icc (271 / 100 : ℝ) (275 / 100)) ∧
    nadlinger2022_chsh.consistentWith (Set.Icc (2671 / 1000 : ℝ) (2683 / 1000)) := by
  have hsq8 := chsh_corpus_pauli_sq_window_matches_derived.2.1
  refine ⟨by rw [hsq8]; norm_num, ?_,
    by rw [hsq8]; norm_num [weihs1998_chsh],
    by rw [hsq8]; norm_num [nadlinger2022_chsh],
    Measurement.disjointFrom_of_upper_lt_lower _ _
      (by norm_num [nadlinger2022_chsh, weihs1998_chsh]),
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [weihs1998_chsh]) (by norm_num [weihs1998_chsh]),
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [nadlinger2022_chsh]) (by norm_num [nadlinger2022_chsh])⟩
  intro m hm
  rw [hsq8, Set.mem_Ioo]
  simp only [chshCorpus, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (constructor <;> norm_num [rosenfeld2017_chsh, weihs1998_chsh, nadlinger2022_chsh,
      hensen2016_chsh, zhang2022_chsh, bbt2018_eth_chsh, matsukevich2008_chsh, ansmann2009_chsh])

theorem chsh_corpus_uncertainty_span_and_superconducting_loophole_free_chain_matches_derived :
    (∀ m : Measurement,
      ((m.value : ℝ) + m.uncertainty) - ((m.value : ℝ) - m.uncertainty) = 2 * m.uncertainty ∧
      (((m.value : ℝ) - m.uncertainty) + ((m.value : ℝ) + m.uncertainty)) / 2 = m.value) ∧
    (hensen2016_chsh.uncertainty : ℝ) / ansmann2009_chsh.uncertainty = 600 ∧
    (zhang2022_chsh.uncertainty : ℝ) / bbt2018_eth_chsh.uncertainty = 125 / 2 ∧
    ansmann2009_chsh.disjointFrom rosenfeld2017_chsh ∧
    rosenfeld2017_chsh.disjointFrom bbt2018_eth_chsh ∧
    bbt2018_eth_chsh.disjointFrom zhang2022_chsh ∧
    zhang2022_chsh.disjointFrom weihs1998_chsh ∧
    ansmann2009_chsh.consistentWith (Set.Icc (20729 / 10000 : ℝ) (20735 / 10000)) ∧
    rosenfeld2017_chsh.consistentWith (Set.Icc (2188 / 1000 : ℝ) (2254 / 1000)) :=
  ⟨fun m => ⟨by ring, by ring⟩,
   by norm_num [hensen2016_chsh, ansmann2009_chsh],
   by norm_num [zhang2022_chsh, bbt2018_eth_chsh],
   Measurement.disjointFrom_of_upper_lt_lower _ _
     (by norm_num [ansmann2009_chsh, rosenfeld2017_chsh]),
   Measurement.disjointFrom_of_upper_lt_lower _ _
     (by norm_num [rosenfeld2017_chsh, bbt2018_eth_chsh]),
   Measurement.disjointFrom_of_upper_lt_lower _ _
     (by norm_num [bbt2018_eth_chsh, zhang2022_chsh]),
   Measurement.disjointFrom_of_upper_lt_lower _ _
     (by norm_num [zhang2022_chsh, weihs1998_chsh]),
   Measurement.consistentWith_Icc _ _ _
     (by norm_num [ansmann2009_chsh]) (by norm_num [ansmann2009_chsh]),
   Measurement.consistentWith_Icc _ _ _
     (by norm_num [rosenfeld2017_chsh]) (by norm_num [rosenfeld2017_chsh])⟩

open scoped Matrix.Norms.L2Operator in
theorem chsh_corpus_sixth_power_matches_derived :
    ‖Quantum.PauliCHSH.chshOp‖ ^ 6 = 512 ∧
    ‖Quantum.PauliCHSH.chshOp‖ ^ 6 - (2 : ℝ) ^ 6 = 448 ∧
    (∀ m ∈ chshCorpus,
      (m.value : ℝ) ^ 6 ∈ Set.Ioo ((2 : ℝ) ^ 6) (‖Quantum.PauliCHSH.chshOp‖ ^ 6)) ∧
    ((weihs1998_chsh.value : ℝ) - weihs1998_chsh.uncertainty) *
      ((weihs1998_chsh.value : ℝ) + weihs1998_chsh.uncertainty) = 2981 / 400 ∧
    ((nadlinger2022_chsh.value : ℝ) - nadlinger2022_chsh.uncertainty) *
      ((nadlinger2022_chsh.value : ℝ) + nadlinger2022_chsh.uncertainty) = 7166293 / 1000000 ∧
    weihs1998_chsh.consistentWith (Set.Icc (271 / 100 : ℝ) (275 / 100)) ∧
    nadlinger2022_chsh.consistentWith (Set.Icc (2671 / 1000 : ℝ) (2683 / 1000)) := by
  have hsq8 := chsh_corpus_pauli_sq_window_matches_derived.2.1
  have h6 : ‖Quantum.PauliCHSH.chshOp‖ ^ 6 = 512 := by
    linear_combination (‖Quantum.PauliCHSH.chshOp‖ ^ 4 + 8 * ‖Quantum.PauliCHSH.chshOp‖ ^ 2 + 64) * hsq8
  refine ⟨h6, by rw [h6]; norm_num, ?_,
    by norm_num [weihs1998_chsh],
    by norm_num [nadlinger2022_chsh],
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [weihs1998_chsh]) (by norm_num [weihs1998_chsh]),
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [nadlinger2022_chsh]) (by norm_num [nadlinger2022_chsh])⟩
  intro m hm
  rw [h6, Set.mem_Ioo]
  simp only [chshCorpus, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (constructor <;> norm_num [rosenfeld2017_chsh, weihs1998_chsh, nadlinger2022_chsh,
      hensen2016_chsh, zhang2022_chsh, bbt2018_eth_chsh, matsukevich2008_chsh, ansmann2009_chsh])

theorem chsh_corpus_corner_sq_gap_matches_derived :
    (∀ m : Measurement,
      ((m.value : ℝ) + m.uncertainty) ^ 2 - ((m.value : ℝ) - m.uncertainty) ^ 2 =
        4 * m.value * m.uncertainty ∧
      (((m.value : ℝ) + m.uncertainty) ^ 2 + ((m.value : ℝ) - m.uncertainty) ^ 2) / 2 =
        (m.value : ℝ) ^ 2 + (m.uncertainty : ℝ) ^ 2) ∧
    ((weihs1998_chsh.value : ℝ) + weihs1998_chsh.uncertainty) ^ 2 -
      ((weihs1998_chsh.value : ℝ) - weihs1998_chsh.uncertainty) ^ 2 = 273 / 1250 ∧
    ((ansmann2009_chsh.value : ℝ) + ansmann2009_chsh.uncertainty) ^ 2 -
      ((ansmann2009_chsh.value : ℝ) - ansmann2009_chsh.uncertainty) ^ 2 = 15549 / 6250000 ∧
    ((bbt2018_eth_chsh.value : ℝ) - 2) / 4 = 1533 / 20000 ∧
    bbt2018_eth_chsh.consistentWith (Set.Icc (23054 / 10000 : ℝ) (23078 / 10000)) ∧
    matsukevich2008_chsh.consistentWith (Set.Icc (215 / 100 : ℝ) (229 / 100)) :=
  ⟨fun m => ⟨by ring, by ring⟩,
   by norm_num [weihs1998_chsh],
   by norm_num [ansmann2009_chsh],
   by norm_num [bbt2018_eth_chsh],
   Measurement.consistentWith_Icc _ _ _
     (by norm_num [bbt2018_eth_chsh]) (by norm_num [bbt2018_eth_chsh]),
   Measurement.consistentWith_Icc _ _ _
     (by norm_num [matsukevich2008_chsh]) (by norm_num [matsukevich2008_chsh])⟩

theorem lhv_falsified_by_chsh_corpus (T : Prop)
    (hT : T → ∀ m ∈ chshCorpus, m.consistentWith (Set.Icc 0 2)) : ¬ T :=
  fun t => ansmann2009_violates_lhv (hT t ansmann2009_chsh (by simp [chshCorpus]))

assert_no_sorry chshCorpus_in_window
assert_no_sorry rosenfeld2017CHSHTest_consistent
assert_no_sorry weihs1998CHSHTest_consistent
assert_no_sorry nadlinger2022CHSHTest_consistent
assert_no_sorry hensen2016CHSHTest_consistent
assert_no_sorry zhang2022CHSHTest_consistent
assert_no_sorry bbt2018ETHCHSHTest_consistent
assert_no_sorry matsukevich2008CHSHTest_consistent
assert_no_sorry ansmann2009CHSHTest_consistent
assert_no_sorry rosenfeld2017_violates_lhv
assert_no_sorry weihs1998_violates_lhv
assert_no_sorry nadlinger2022_violates_lhv
assert_no_sorry hensen2016_violates_lhv
assert_no_sorry zhang2022_violates_lhv
assert_no_sorry bbt2018_eth_violates_lhv
assert_no_sorry matsukevich2008_violates_lhv
assert_no_sorry ansmann2009_violates_lhv
assert_no_sorry chshCorpus_length
assert_no_sorry chshCorpus_all_lower_edges_exceed_two
assert_no_sorry chshCorpus_all_in_window
assert_no_sorry chshCorpus_lhv_separation
assert_no_sorry chshCorpus_window_matches_derived
assert_no_sorry chsh_corpus_pauli_sq_window_matches_derived
assert_no_sorry chsh_corpus_lhv_gap_matches_derived
assert_no_sorry chsh_corpus_commutator_obstruction_matches_derived
assert_no_sorry chsh_corpus_diqkd_nodes_matches_derived
assert_no_sorry chsh_corpus_su2_commutators_and_matter_nodes_matches_derived
assert_no_sorry chsh_corpus_involution_squares_and_solid_state_ion_matches_derived
assert_no_sorry chsh_corpus_extremal_span_and_disjointness_matches_derived
assert_no_sorry chsh_corpus_normalized_sq_and_diqkd_separation_matches_derived
assert_no_sorry chsh_corpus_squared_lhv_gap_and_solid_state_disjointness_matches_derived
assert_no_sorry chsh_corpus_bell_eigenvalue_and_matter_ion_disjointness_matches_derived
assert_no_sorry chsh_corpus_fourth_power_ceiling_and_sigma_significance_matches_derived
assert_no_sorry chsh_corpus_tsirelson_squared_headroom_and_ion_chain_matches_derived
assert_no_sorry chsh_corpus_normalized_excess_corridor_and_photonic_hierarchy_matches_derived
assert_no_sorry chsh_corpus_uncertainty_span_and_superconducting_loophole_free_chain_matches_derived
assert_no_sorry chsh_corpus_sixth_power_matches_derived
assert_no_sorry chsh_corpus_corner_sq_gap_matches_derived
assert_no_sorry lhv_falsified_by_chsh_corpus

assert_pure_kernel chshCorpus_in_window
assert_pure_kernel rosenfeld2017CHSHTest_consistent
assert_pure_kernel weihs1998CHSHTest_consistent
assert_pure_kernel nadlinger2022CHSHTest_consistent
assert_pure_kernel hensen2016CHSHTest_consistent
assert_pure_kernel zhang2022CHSHTest_consistent
assert_pure_kernel bbt2018ETHCHSHTest_consistent
assert_pure_kernel matsukevich2008CHSHTest_consistent
assert_pure_kernel ansmann2009CHSHTest_consistent
assert_pure_kernel rosenfeld2017_violates_lhv
assert_pure_kernel weihs1998_violates_lhv
assert_pure_kernel nadlinger2022_violates_lhv
assert_pure_kernel hensen2016_violates_lhv
assert_pure_kernel zhang2022_violates_lhv
assert_pure_kernel bbt2018_eth_violates_lhv
assert_pure_kernel matsukevich2008_violates_lhv
assert_pure_kernel ansmann2009_violates_lhv
assert_pure_kernel chshCorpus_length
assert_pure_kernel chshCorpus_all_lower_edges_exceed_two
assert_pure_kernel chshCorpus_all_in_window
assert_pure_kernel chshCorpus_lhv_separation
assert_pure_kernel chshCorpus_window_matches_derived
assert_pure_kernel chsh_corpus_pauli_sq_window_matches_derived
assert_pure_kernel chsh_corpus_lhv_gap_matches_derived
assert_pure_kernel chsh_corpus_commutator_obstruction_matches_derived
assert_pure_kernel chsh_corpus_diqkd_nodes_matches_derived
assert_pure_kernel chsh_corpus_su2_commutators_and_matter_nodes_matches_derived
assert_pure_kernel chsh_corpus_involution_squares_and_solid_state_ion_matches_derived
assert_pure_kernel chsh_corpus_extremal_span_and_disjointness_matches_derived
assert_pure_kernel chsh_corpus_normalized_sq_and_diqkd_separation_matches_derived
assert_pure_kernel chsh_corpus_squared_lhv_gap_and_solid_state_disjointness_matches_derived
assert_pure_kernel chsh_corpus_bell_eigenvalue_and_matter_ion_disjointness_matches_derived
assert_pure_kernel chsh_corpus_fourth_power_ceiling_and_sigma_significance_matches_derived
assert_pure_kernel chsh_corpus_tsirelson_squared_headroom_and_ion_chain_matches_derived
assert_pure_kernel chsh_corpus_normalized_excess_corridor_and_photonic_hierarchy_matches_derived
assert_pure_kernel chsh_corpus_uncertainty_span_and_superconducting_loophole_free_chain_matches_derived
assert_pure_kernel chsh_corpus_sixth_power_matches_derived
assert_pure_kernel chsh_corpus_corner_sq_gap_matches_derived
assert_pure_kernel lhv_falsified_by_chsh_corpus

end PhysProof
