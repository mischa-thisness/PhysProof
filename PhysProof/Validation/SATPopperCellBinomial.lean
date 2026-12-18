import PhysProof.Validation.SATHardnessTest
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! SAT Popper Cell Binomial — The sampling step of the random-3-SAT Popper cell, in the kernel. -/

set_option linter.style.longLine false

namespace PhysProof.SatPopperCell

open Finset PhysProof.RandomSAT

section IID

variable {α : Type*} [Fintype α] [DecidableEq α]

def hitCount {N : ℕ} (S : Finset α) (t : Fin N → α) : ℕ :=
  (univ.filter (fun i => t i ∈ S)).card

def hitTuples (S : Finset α) (N : ℕ) : Finset (Fin N → α) :=
  univ.filter (fun t => ∃ i, t i ∈ S)

def missTuples (S : Finset α) (N : ℕ) : Finset (Fin N → α) :=
  univ.filter (fun t => ∀ i, t i ∉ S)

theorem missTuples_card (S : Finset α) (N : ℕ) :
    (missTuples S N).card = (Fintype.card α - S.card) ^ N := by
  have h : missTuples S N = Fintype.piFinset (fun _ : Fin N => Sᶜ) := by
    ext t
    simp [missTuples, Fintype.mem_piFinset]
  rw [h, Fintype.card_piFinset_const, card_compl]

theorem hitTuples_eq_compl (S : Finset α) (N : ℕ) :
    hitTuples S N = (missTuples S N)ᶜ := by
  ext t
  simp [hitTuples, missTuples]

theorem hitTuples_card (S : Finset α) (N : ℕ) :
    (hitTuples S N).card = Fintype.card α ^ N - (Fintype.card α - S.card) ^ N := by
  rw [hitTuples_eq_compl, card_compl, missTuples_card, Fintype.card_fun, Fintype.card_fin]

def hitFraction (S : Finset α) (N : ℕ) : ℚ :=
  (hitTuples S N).card / Fintype.card (Fin N → α)

theorem hitFraction_eq (S : Finset α) (N : ℕ) :
    hitFraction S N = 1 - (1 - (S.card : ℚ) / Fintype.card α) ^ N := by
  unfold hitFraction
  rw [hitTuples_card, Fintype.card_fun, Fintype.card_fin]
  have hs : S.card ≤ Fintype.card α := card_le_univ S
  have hpow : (Fintype.card α - S.card) ^ N ≤ Fintype.card α ^ N :=
    Nat.pow_le_pow_left (Nat.sub_le _ _) N
  rw [Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hs]
  rcases Nat.eq_zero_or_pos (Fintype.card α) with hc | hc
  · have hs0 : S.card = 0 := by omega
    rw [hc, hs0]
    simp
  · have hc' : (Fintype.card α : ℚ) ≠ 0 := by positivity
    rw [one_sub_div hc', div_pow, sub_div, div_self (pow_ne_zero _ hc')]

theorem one_sub_one_sub_pow_le {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {p : R} (hp : p ≤ 2) (N : ℕ) : 1 - (1 - p) ^ N ≤ N * p := by
  have h := one_add_mul_le_pow (a := -p) (by linarith) N
  have he : (1 : R) + -p = 1 - p := by ring
  rw [he] at h
  linarith

theorem hitFraction_le (S : Finset α) (N : ℕ) :
    hitFraction S N ≤ N * ((S.card : ℚ) / Fintype.card α) := by
  rw [hitFraction_eq]
  apply one_sub_one_sub_pow_le
  have : (S.card : ℚ) / Fintype.card α ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast card_le_univ S) (by positivity)
  linarith

def tailTuples (S : Finset α) (N k : ℕ) : Finset (Fin N → α) :=
  univ.filter (fun t => k ≤ hitCount S t)

omit [DecidableEq α] in
theorem card_piFinset_ite (S : Finset α) {N : ℕ} (I : Finset (Fin N)) :
    (Fintype.piFinset (fun i : Fin N => if i ∈ I then S else univ)).card =
      S.card ^ I.card * Fintype.card α ^ (N - I.card) := by
  rw [Fintype.card_piFinset]
  simp only [apply_ite Finset.card, card_univ]
  rw [prod_ite, prod_const, prod_const]
  have h1 : (univ.filter (fun i : Fin N => i ∈ I)) = I := by ext i; simp
  have h2 : (univ.filter (fun i : Fin N => ¬ i ∈ I)) = Iᶜ := by ext i; simp
  rw [h1, h2, card_compl, Fintype.card_fin]

theorem tailTuples_card_le (S : Finset α) (N k : ℕ) :
    (tailTuples S N k).card ≤ N.choose k * (S.card ^ k * Fintype.card α ^ (N - k)) := by
  have hsub : tailTuples S N k ⊆ (univ.powersetCard k).biUnion
      (fun I : Finset (Fin N) => Fintype.piFinset (fun i => if i ∈ I then S else univ)) := by
    intro t ht
    have ht' : k ≤ (univ.filter (fun i => t i ∈ S)).card := (mem_filter.mp ht).2
    obtain ⟨I, hI, hIcard⟩ := exists_subset_card_eq ht'
    simp only [mem_biUnion, mem_powersetCard, subset_univ, true_and, Fintype.mem_piFinset]
    refine ⟨I, hIcard, fun i => ?_⟩
    split_ifs with hi
    · exact (mem_filter.mp (hI hi)).2
    · exact mem_univ _
  calc (tailTuples S N k).card ≤ _ := card_le_card hsub
    _ ≤ ∑ I ∈ univ.powersetCard k,
          (Fintype.piFinset (fun i => if i ∈ I then S else univ)).card := card_biUnion_le
    _ = ∑ _I ∈ (univ : Finset (Fin N)).powersetCard k, S.card ^ k * Fintype.card α ^ (N - k) := by
        apply sum_congr rfl
        intro I hI
        rw [mem_powersetCard] at hI
        rw [card_piFinset_ite, hI.2]
    _ = N.choose k * (S.card ^ k * Fintype.card α ^ (N - k)) := by
        rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]

def tailFraction (S : Finset α) (N k : ℕ) : ℚ :=
  (tailTuples S N k).card / Fintype.card (Fin N → α)

theorem tailFraction_le (S : Finset α) (N k : ℕ) :
    tailFraction S N k ≤ N.choose k * ((S.card : ℚ) / Fintype.card α) ^ k := by
  unfold tailFraction
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have hcard : ((tailTuples S N k).card : ℚ) ≤
      N.choose k * ((S.card : ℚ) ^ k * (Fintype.card α : ℚ) ^ (N - k)) := by
    exact_mod_cast tailTuples_card_le S N k
  rcases lt_or_ge N k with hk | hk
  · have h0 : ((tailTuples S N k).card : ℚ) = 0 := by
      rw [Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, zero_mul] at hcard
      exact le_antisymm hcard (Nat.cast_nonneg _)
    rw [h0, zero_div, Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, zero_mul]
  · rcases Nat.eq_zero_or_pos (Fintype.card α) with hc | hc
    · have hs0 : S.card = 0 := by have := card_le_univ S; omega
      rcases Nat.eq_zero_or_pos N with hN | hN
      · subst hN
        have hk0 : k = 0 := by omega
        subst hk0
        simpa using hcard
      · rw [hc, Nat.cast_zero, zero_pow (Nat.pos_iff_ne_zero.mp hN), div_zero]
        positivity
    · have hc' : (0 : ℚ) < Fintype.card α := by exact_mod_cast hc
      rw [div_le_iff₀ (by positivity)]
      have hN : (Fintype.card α : ℚ) ^ N =
          (Fintype.card α : ℚ) ^ k * (Fintype.card α : ℚ) ^ (N - k) := by
        rw [← pow_add, Nat.add_sub_cancel' hk]
      calc ((tailTuples S N k).card : ℚ) ≤ _ := hcard
        _ = N.choose k * ((S.card : ℚ) / Fintype.card α) ^ k * (Fintype.card α : ℚ) ^ N := by
          rw [hN, div_pow]
          field_simp

theorem tailTuples_one (S : Finset α) (N : ℕ) : tailTuples S N 1 = hitTuples S N := by
  ext t
  simp [tailTuples, hitTuples, hitCount, Nat.one_le_iff_ne_zero, card_eq_zero,
    filter_eq_empty_iff]

omit [Fintype α] in
theorem hitCount_eq_zero_iff (S : Finset α) {N : ℕ} (t : Fin N → α) :
    hitCount S t = 0 ↔ ∀ i, t i ∉ S := by
  simp [hitCount, card_eq_zero, filter_eq_empty_iff]

theorem count_mem_popper_band_iff (c : ℕ) :
    (c : ℝ) ∈ Set.Icc (0 : ℝ) (999 / 1000) ↔ c = 0 := by
  constructor
  · rintro ⟨_, h⟩
    by_contra hc
    have : (1 : ℝ) ≤ c := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hc
    linarith
  · rintro rfl
    norm_num

theorem popper_band_exit_iff (S : Finset α) {N : ℕ} (t : Fin N → α) :
    (hitCount S t : ℝ) ∉ Set.Icc (0 : ℝ) (999 / 1000) ↔ t ∈ hitTuples S N := by
  rw [count_mem_popper_band_iff, hitCount_eq_zero_iff]
  simp [hitTuples]

theorem tail_band_exit_iff (S : Finset α) {N : ℕ} (t : Fin N → α) (K : ℕ) :
    (hitCount S t : ℝ) ∉ Set.Icc (0 : ℝ) K ↔ t ∈ tailTuples S N (K + 1) := by
  have key : (hitCount S t : ℝ) ∈ Set.Icc (0 : ℝ) K ↔ hitCount S t ≤ K := by
    constructor
    · rintro ⟨_, h⟩
      exact_mod_cast h
    · intro h
      exact ⟨by positivity, by exact_mod_cast h⟩
  rw [key]
  simp [tailTuples]

end IID

theorem satProb_eq_ratio (n m : ℕ) :
    satProb n m = ((satisfiable n m).card : ℚ) / Fintype.card (Formula n m) := rfl

theorem satProb_nonneg (n m : ℕ) : 0 ≤ satProb n m := by
  unfold satProb
  positivity

theorem hitFraction_satisfiable_eq (n m N : ℕ) :
    hitFraction (satisfiable n m) N = 1 - (1 - satProb n m) ^ N := by
  rw [hitFraction_eq, satProb_eq_ratio]

theorem hitFraction_satisfiable_le (n m N : ℕ) :
    hitFraction (satisfiable n m) N ≤ N * satProb n m := by
  rw [satProb_eq_ratio]
  exact hitFraction_le (satisfiable n m) N

theorem tailFraction_satisfiable_le (n m N k : ℕ) :
    tailFraction (satisfiable n m) N k ≤ N.choose k * satProb n m ^ k := by
  rw [satProb_eq_ratio]
  exact tailFraction_le (satisfiable n m) N k

theorem popper_hitFraction_eq :
    hitFraction (satisfiable 60 420) 200 = 1 - (1 - satProb 60 420) ^ 200 :=
  hitFraction_satisfiable_eq 60 420 200

theorem popper_hitFraction_le_first_moment :
    hitFraction (satisfiable 60 420) 200 ≤ 200 * satProb 60 420 := by
  have h := hitFraction_satisfiable_le 60 420 200
  simpa only [Nat.cast_ofNat] using h

theorem popper_hitFraction_lt : hitFraction (satisfiable 60 420) 200 < 1 / 1000 :=
  calc hitFraction (satisfiable 60 420) 200 ≤ 200 * satProb 60 420 :=
        popper_hitFraction_le_first_moment
    _ ≤ 200 * ((2 : ℚ) ^ 60 * (7 / 8 : ℚ) ^ 420) :=
        mul_le_mul_of_nonneg_left (satProb_le 60 420 (by norm_num)) (by norm_num)
    _ < 1 / 1000 := first_moment_n60_alpha7

theorem sat3_expected_sat_count_n60_a70_nonneg : 0 ≤ sat3_expected_sat_count_n60_a70 := by
  unfold sat3_expected_sat_count_n60_a70
  positivity

theorem popper_tail_le_pow (k : ℕ) :
    tailFraction (satisfiable 60 420) 200 k ≤ sat3_expected_sat_count_n60_a70 ^ k := by
  have hp := satProb_nonneg 60 420
  calc tailFraction (satisfiable 60 420) 200 k
        ≤ (Nat.choose 200 k : ℚ) * satProb 60 420 ^ k := tailFraction_satisfiable_le 60 420 200 k
    _ ≤ (200 : ℚ) ^ k * satProb 60 420 ^ k := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hp _)
        exact_mod_cast Nat.choose_le_pow 200 k
    _ = (200 * satProb 60 420) ^ k := (mul_pow _ _ _).symm
    _ ≤ sat3_expected_sat_count_n60_a70 ^ k := by
        apply pow_le_pow_left₀ (by positivity)
        unfold sat3_expected_sat_count_n60_a70
        exact mul_le_mul_of_nonneg_left (satProb_le 60 420 (by norm_num)) (by norm_num)

theorem popper_tail_lt_pow (k : ℕ) (hk : 1 ≤ k) :
    tailFraction (satisfiable 60 420) 200 k < (1 / 1000) ^ k :=
  lt_of_le_of_lt (popper_tail_le_pow k)
    (pow_lt_pow_left₀ sat3_expected_count_tiny sat3_expected_sat_count_n60_a70_nonneg
      (by omega))

theorem popper_tail_le_markov_form (k : ℕ) (hk : 1 ≤ k) :
    tailFraction (satisfiable 60 420) 200 k ≤ sat3_expected_sat_count_n60_a70 / k := by
  have hE0 := sat3_expected_sat_count_n60_a70_nonneg
  have hE1 : sat3_expected_sat_count_n60_a70 ≤ 1 / 1000 := le_of_lt sat3_expected_count_tiny
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hkj : ((j + 1 : ℕ) : ℚ) ≤ 1000 ^ j := by
    have h2 : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
    have h3 : 2 ^ j ≤ 1000 ^ j := Nat.pow_le_pow_left (by norm_num) j
    exact_mod_cast h2.trans h3
  have hsmall : (1 / 1000 : ℚ) ^ j * ((j + 1 : ℕ) : ℚ) ≤ 1 := by
    rw [one_div_pow, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    exact hkj
  calc tailFraction (satisfiable 60 420) 200 (j + 1)
        ≤ sat3_expected_sat_count_n60_a70 ^ (j + 1) := popper_tail_le_pow (j + 1)
    _ = sat3_expected_sat_count_n60_a70 * sat3_expected_sat_count_n60_a70 ^ j := by ring
    _ ≤ sat3_expected_sat_count_n60_a70 * (1 / 1000) ^ j :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hE0 hE1 j) hE0
    _ ≤ sat3_expected_sat_count_n60_a70 / ((j + 1 : ℕ) : ℚ) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith

inductive Sat3PopperCellTest : Type

noncomputable instance : TestablePrediction Sat3PopperCellTest where
  theoreticalBound := Set.Icc (0 : ℝ) (999 / 1000)
  measurement := sat3_sat_count_n60_a70

theorem sat3PopperCellTest_consistent :
    TestablePrediction.isConsistent (alpha := Sat3PopperCellTest) := by
  change sat3_sat_count_n60_a70.consistentWith (Set.Icc (0 : ℝ) (999 / 1000))
  apply Measurement.consistentWith_Icc
  · norm_num [sat3_sat_count_n60_a70]
  · norm_num [sat3_sat_count_n60_a70]

theorem popper_band_exit_fraction_lt :
    (∀ t : Fin 200 → Formula 60 420,
      (hitCount (satisfiable 60 420) t : ℝ) ∉
          TestablePrediction.theoreticalBound (alpha := Sat3PopperCellTest) ↔
        t ∈ hitTuples (satisfiable 60 420) 200) ∧
    hitFraction (satisfiable 60 420) 200 < 1 / 1000 :=
  ⟨fun t => popper_band_exit_iff (satisfiable 60 420) t, popper_hitFraction_lt⟩

theorem popper_band_excludes_any_sat (c : ℕ) (hc : 1 ≤ c) :
    (c : ℝ) ∉ TestablePrediction.theoreticalBound (alpha := Sat3PopperCellTest) := by
  change (c : ℝ) ∉ Set.Icc (0 : ℝ) (999 / 1000)
  rintro ⟨_, h⟩
  have : (1 : ℝ) ≤ c := by exact_mod_cast hc
  linarith

theorem choose_200_45_bound : (Nat.choose 200 45 : ℚ) * (85 / 1000) ^ 45 < 1 / 1000 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  norm_num

theorem a55_tailFraction_lt : tailFraction (satisfiable 60 330) 200 45 < 1 / 1000 :=
  calc tailFraction (satisfiable 60 330) 200 45
        ≤ (Nat.choose 200 45 : ℚ) * satProb 60 330 ^ 45 :=
          tailFraction_satisfiable_le 60 330 200 45
    _ ≤ (Nat.choose 200 45 : ℚ) * (85 / 1000) ^ 45 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (satProb_nonneg 60 330) sat3_bound_edge_is_theorem_backed 45)
          (Nat.cast_nonneg _)
    _ < 1 / 1000 := choose_200_45_bound

inductive Sat3TailBandN60A55Test : Type

noncomputable instance : TestablePrediction Sat3TailBandN60A55Test where
  theoreticalBound := Set.Icc (0 : ℝ) 44
  measurement := sat3_sat_count_n60_a55

theorem sat3TailBandN60A55Test_consistent :
    TestablePrediction.isConsistent (alpha := Sat3TailBandN60A55Test) := by
  change sat3_sat_count_n60_a55.consistentWith (Set.Icc (0 : ℝ) 44)
  apply Measurement.consistentWith_Icc
  · norm_num [sat3_sat_count_n60_a55]
  · norm_num [sat3_sat_count_n60_a55]

theorem a55_tail_band_exit_fraction_lt :
    (∀ t : Fin 200 → Formula 60 330,
      (hitCount (satisfiable 60 330) t : ℝ) ∉
          TestablePrediction.theoreticalBound (alpha := Sat3TailBandN60A55Test) ↔
        t ∈ tailTuples (satisfiable 60 330) 200 45) ∧
    tailFraction (satisfiable 60 330) 200 45 < 1 / 1000 := by
  refine ⟨fun t => ?_, a55_tailFraction_lt⟩
  change (hitCount (satisfiable 60 330) t : ℝ) ∉ Set.Icc (0 : ℝ) ((44 : ℕ) : ℝ) ↔
    t ∈ tailTuples (satisfiable 60 330) 200 (44 + 1)
  exact tail_band_exit_iff (satisfiable 60 330) t 44

theorem a55_tail_band_excludes (c : ℕ) (hc : 45 ≤ c) :
    (c : ℝ) ∉ TestablePrediction.theoreticalBound (alpha := Sat3TailBandN60A55Test) := by
  change (c : ℝ) ∉ Set.Icc (0 : ℝ) 44
  rintro ⟨_, h⟩
  have : (45 : ℝ) ≤ c := by exact_mod_cast hc
  linarith

theorem bernoulli_needs_hypothesis :
    ¬ ∀ (p : ℚ) (N : ℕ), 1 - (1 - p) ^ N ≤ N * p := by
  intro h
  have := h 4 3
  norm_num at this

theorem union_bound_strict_example :
    hitFraction ({true} : Finset Bool) 2 = 3 / 4 ∧
    hitFraction ({true} : Finset Bool) 2 <
      (2 : ℕ) * (({true} : Finset Bool).card / Fintype.card Bool : ℚ) := by
  have h : hitFraction ({true} : Finset Bool) 2 = 3 / 4 := by
    rw [hitFraction_eq]
    norm_num
  refine ⟨h, ?_⟩
  rw [h]
  norm_num

set_option exponentiation.threshold 1000 in
theorem popper_level_1e4_not_certified :
    ¬ (200 * ((2 : ℚ) ^ 60 * (7 / 8 : ℚ) ^ 420) < 1 / 10000) := by
  norm_num

theorem tail_band_43_not_certified :
    ¬ ((Nat.choose 200 44 : ℚ) * (85 / 1000) ^ 44 < 1 / 1000) := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  norm_num

theorem tail_bands_le_43_not_certified (K : ℕ) (hK : K ≤ 43) :
    ¬ ((Nat.choose 200 (K + 1) : ℚ) * (85 / 1000) ^ (K + 1) < 1 / 1000) := by
  interval_cases K <;> rw [Nat.choose_eq_descFactorial_div_factorial] <;> norm_num

theorem a55_first_moment_k1_vacuous : (1 : ℚ) < 200 * (85 / 1000) := by norm_num

theorem sat_popper_cell_binomial_verdict :
    hitFraction (satisfiable 60 420) 200 = 1 - (1 - satProb 60 420) ^ 200 ∧
    hitFraction (satisfiable 60 420) 200 < 1 / 1000 ∧
    (∀ k : ℕ, 1 ≤ k →
      tailFraction (satisfiable 60 420) 200 k ≤ sat3_expected_sat_count_n60_a70 / k) ∧
    TestablePrediction.isConsistent (alpha := Sat3PopperCellTest) ∧
    tailFraction (satisfiable 60 330) 200 45 < 1 / 1000 ∧
    TestablePrediction.isConsistent (alpha := Sat3TailBandN60A55Test) :=
  ⟨popper_hitFraction_eq, popper_hitFraction_lt, popper_tail_le_markov_form,
   sat3PopperCellTest_consistent, a55_tailFraction_lt, sat3TailBandN60A55Test_consistent⟩

example : ((1 : ℕ) : ℝ) ∉ Set.Icc (0 : ℝ) (999 / 1000) ∧
    ((0 : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) (999 / 1000) :=
  ⟨fun h => one_ne_zero ((count_mem_popper_band_iff 1).mp h),
   (count_mem_popper_band_iff 0).mpr rfl⟩

example : ¬ ((Nat.choose 200 16 : ℚ) * (85 / 1000) ^ 16 < 1 / 1000) ∧
    ¬ ((Nat.choose 200 44 : ℚ) * (85 / 1000) ^ 44 < 1 / 1000) :=
  ⟨tail_bands_le_43_not_certified 15 (by norm_num),
   tail_bands_le_43_not_certified 43 le_rfl⟩

example : (hitTuples (({0, 1, 2} : Finset (Fin 6))) 2).card = 27 := by
  rw [hitTuples_card]
  simp

example : hitFraction (({0, 1, 2} : Finset (Fin 6))) 2 = 3 / 4 := by
  rw [hitFraction_eq]
  norm_num

example : (tailTuples (({0} : Finset (Fin 4))) 3 2).card ≤ 12 := by
  have h := tailTuples_card_le (({0} : Finset (Fin 4))) 3 2
  simpa using h

example (S : Finset Bool) : hitFraction S 0 = 0 := by
  rw [hitFraction_eq]
  simp

example : tailFraction (satisfiable 60 420) 200 1 = hitFraction (satisfiable 60 420) 200 := by
  unfold tailFraction hitFraction
  rw [tailTuples_one]

example : tailFraction (satisfiable 60 420) 200 1 ≤ sat3_expected_sat_count_n60_a70 / 1 := by
  simpa using popper_tail_le_markov_form 1 le_rfl
example : tailFraction (satisfiable 60 420) 200 2 ≤ sat3_expected_sat_count_n60_a70 / 2 := by
  simpa using popper_tail_le_markov_form 2 (by norm_num)
example : tailFraction (satisfiable 60 420) 200 5 < (1 / 1000) ^ 5 :=
  popper_tail_lt_pow 5 (by norm_num)

example : (1 : ℝ) ∉ TestablePrediction.theoreticalBound (alpha := Sat3PopperCellTest) := by
  simpa using popper_band_excludes_any_sat 1 le_rfl

example : (45 : ℝ) ∉ TestablePrediction.theoreticalBound (alpha := Sat3TailBandN60A55Test) := by
  simpa using a55_tail_band_excludes 45 le_rfl
example : (44 : ℝ) ∈ TestablePrediction.theoreticalBound (alpha := Sat3TailBandN60A55Test) := by
  change (44 : ℝ) ∈ Set.Icc (0 : ℝ) 44
  norm_num

example : sat3_sat_count_n60_a70.value = 0 ∧ sat3_sat_count_n60_a70.uncertainty = 0 ∧
    sat3_sat_count_n60_a55.value = 0 ∧ sat3_sat_count_n60_a55.uncertainty = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

end PhysProof.SatPopperCell

namespace PhysProof.SatPopperCell
assert_no_sorry hitCount
assert_no_sorry hitTuples
assert_no_sorry missTuples
assert_no_sorry missTuples_card
assert_no_sorry hitTuples_eq_compl
assert_no_sorry hitTuples_card
assert_no_sorry hitFraction
assert_no_sorry hitFraction_eq
assert_no_sorry one_sub_one_sub_pow_le
assert_no_sorry hitFraction_le
assert_no_sorry tailTuples
assert_no_sorry card_piFinset_ite
assert_no_sorry tailTuples_card_le
assert_no_sorry tailFraction
assert_no_sorry tailFraction_le
assert_no_sorry tailTuples_one
assert_no_sorry hitCount_eq_zero_iff
assert_no_sorry count_mem_popper_band_iff
assert_no_sorry popper_band_exit_iff
assert_no_sorry tail_band_exit_iff
assert_no_sorry satProb_eq_ratio
assert_no_sorry satProb_nonneg
assert_no_sorry hitFraction_satisfiable_eq
assert_no_sorry hitFraction_satisfiable_le
assert_no_sorry tailFraction_satisfiable_le
assert_no_sorry popper_hitFraction_eq
assert_no_sorry popper_hitFraction_le_first_moment
assert_no_sorry popper_hitFraction_lt
assert_no_sorry sat3_expected_sat_count_n60_a70_nonneg
assert_no_sorry popper_tail_le_pow
assert_no_sorry popper_tail_lt_pow
assert_no_sorry popper_tail_le_markov_form
assert_no_sorry sat3PopperCellTest_consistent
assert_no_sorry popper_band_exit_fraction_lt
assert_no_sorry popper_band_excludes_any_sat
assert_no_sorry choose_200_45_bound
assert_no_sorry a55_tailFraction_lt
assert_no_sorry sat3TailBandN60A55Test_consistent
assert_no_sorry a55_tail_band_exit_fraction_lt
assert_no_sorry a55_tail_band_excludes
assert_no_sorry bernoulli_needs_hypothesis
assert_no_sorry union_bound_strict_example
assert_no_sorry popper_level_1e4_not_certified
assert_no_sorry tail_band_43_not_certified
assert_no_sorry tail_bands_le_43_not_certified
assert_no_sorry a55_first_moment_k1_vacuous
assert_no_sorry sat_popper_cell_binomial_verdict
assert_pure_kernel hitCount
assert_pure_kernel hitTuples
assert_pure_kernel missTuples
assert_pure_kernel missTuples_card
assert_pure_kernel hitTuples_eq_compl
assert_pure_kernel hitTuples_card
assert_pure_kernel hitFraction
assert_pure_kernel hitFraction_eq
assert_pure_kernel one_sub_one_sub_pow_le
assert_pure_kernel hitFraction_le
assert_pure_kernel tailTuples
assert_pure_kernel card_piFinset_ite
assert_pure_kernel tailTuples_card_le
assert_pure_kernel tailFraction
assert_pure_kernel tailFraction_le
assert_pure_kernel tailTuples_one
assert_pure_kernel hitCount_eq_zero_iff
assert_pure_kernel count_mem_popper_band_iff
assert_pure_kernel popper_band_exit_iff
assert_pure_kernel tail_band_exit_iff
assert_pure_kernel satProb_eq_ratio
assert_pure_kernel satProb_nonneg
assert_pure_kernel hitFraction_satisfiable_eq
assert_pure_kernel hitFraction_satisfiable_le
assert_pure_kernel tailFraction_satisfiable_le
assert_pure_kernel popper_hitFraction_eq
assert_pure_kernel popper_hitFraction_le_first_moment
assert_pure_kernel popper_hitFraction_lt
assert_pure_kernel sat3_expected_sat_count_n60_a70_nonneg
assert_pure_kernel popper_tail_le_pow
assert_pure_kernel popper_tail_lt_pow
assert_pure_kernel popper_tail_le_markov_form
assert_pure_kernel sat3PopperCellTest_consistent
assert_pure_kernel popper_band_exit_fraction_lt
assert_pure_kernel popper_band_excludes_any_sat
assert_pure_kernel choose_200_45_bound
assert_pure_kernel a55_tailFraction_lt
assert_pure_kernel sat3TailBandN60A55Test_consistent
assert_pure_kernel a55_tail_band_exit_fraction_lt
assert_pure_kernel a55_tail_band_excludes
assert_pure_kernel bernoulli_needs_hypothesis
assert_pure_kernel union_bound_strict_example
assert_pure_kernel popper_level_1e4_not_certified
assert_pure_kernel tail_band_43_not_certified
assert_pure_kernel tail_bands_le_43_not_certified
assert_pure_kernel a55_first_moment_k1_vacuous
assert_pure_kernel sat_popper_cell_binomial_verdict
end PhysProof.SatPopperCell
