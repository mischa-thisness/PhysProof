import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Random 3-SAT, First Moment (the 7/8 clause and its threshold) — Random 3-SAT with replacement, and the Franco–Paull (1983) first-moment bound on its satisfiable fraction. -/

set_option linter.style.longLine false

namespace PhysProof.RandomSAT

open Finset Filter Topology

abbrev Literal (n : ℕ) := Fin n × Bool

abbrev Clause3 (n : ℕ) := Literal n × Literal n × Literal n

abbrev Formula (n m : ℕ) := Fin m → Clause3 n

def litTrue {n : ℕ} (σ : Fin n → Bool) (l : Literal n) : Bool := σ l.1 == l.2

def satisfies {n : ℕ} (σ : Fin n → Bool) (c : Clause3 n) : Bool :=
  litTrue σ c.1 || litTrue σ c.2.1 || litTrue σ c.2.2

def Formula.Sat {n m : ℕ} (F : Formula n m) (σ : Fin n → Bool) : Prop :=
  ∀ i, satisfies σ (F i) = true

instance instDecidableFormulaSat {n m : ℕ} (F : Formula n m) (σ : Fin n → Bool) :
    Decidable (F.Sat σ) := by
  unfold Formula.Sat
  infer_instance

def satisfiable (n m : ℕ) : Finset (Formula n m) :=
  Finset.univ.filter (fun F => ∃ σ : Fin n → Bool, F.Sat σ)

def satProb (n m : ℕ) : ℚ := (satisfiable n m).card / Fintype.card (Formula n m)

theorem card_Clause3 (n : ℕ) : Fintype.card (Clause3 n) = (2 * n) ^ 3 := by
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

theorem litFalse_card {n : ℕ} (σ : Fin n → Bool) :
    (Finset.univ.filter (fun l : Literal n => litTrue σ l = false)).card = n := by
  have h : Finset.univ.filter (fun l : Literal n => litTrue σ l = false) =
      Finset.univ.map ⟨fun i : Fin n => ((i, !σ i) : Literal n),
        fun i j hij => (Prod.mk.inj hij).1⟩ := by
    apply Finset.ext
    rintro ⟨i, b⟩
    constructor
    · intro hl
      have hb := (Finset.mem_filter.mp hl).2
      refine Finset.mem_map.mpr ⟨i, Finset.mem_univ _, ?_⟩
      change (i, !σ i) = (i, b)
      cases b <;> cases hσ : σ i <;> simp_all [litTrue]
    · intro hl
      obtain ⟨j, _, he⟩ := Finset.mem_map.mp hl
      change (j, !σ j) = (i, b) at he
      rcases Prod.mk.inj he with ⟨rfl, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [litTrue]⟩
  rw [h, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem card_filter_and3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (p : α → Prop) (q : β → Prop) (r : γ → Prop)
    [DecidablePred p] [DecidablePred q] [DecidablePred r] :
    (Finset.univ.filter (fun x : α × β × γ => p x.1 ∧ q x.2.1 ∧ r x.2.2)).card =
      (Finset.univ.filter p).card * ((Finset.univ.filter q).card * (Finset.univ.filter r).card) := by
  rw [← Finset.card_product, ← Finset.card_product, ← Finset.filter_product,
    ← Finset.filter_product, Finset.univ_product_univ, Finset.univ_product_univ]

theorem falsified_card {n : ℕ} (σ : Fin n → Bool) :
    (Finset.univ.filter (fun c : Clause3 n => satisfies σ c = false)).card = n ^ 3 := by
  have hpred : ∀ c : Clause3 n, satisfies σ c = false ↔
      (litTrue σ c.1 = false ∧ litTrue σ c.2.1 = false ∧ litTrue σ c.2.2 = false) := by
    intro c
    simp [satisfies, Bool.or_eq_false_iff, and_assoc]
  rw [Finset.filter_congr (fun c _ => hpred c),
    card_filter_and3 (fun l : Literal n => litTrue σ l = false)
      (fun l : Literal n => litTrue σ l = false) (fun l : Literal n => litTrue σ l = false),
    litFalse_card]
  ring

theorem satisfied_card {n : ℕ} (σ : Fin n → Bool) :
    (Finset.univ.filter (fun c : Clause3 n => satisfies σ c = true)).card = 7 * n ^ 3 := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Clause3 n))) (p := fun c => satisfies σ c = true)
  simp only [Bool.not_eq_true] at h
  rw [falsified_card, Finset.card_univ, card_Clause3] at h
  have h8 : (2 * n) ^ 3 = 8 * n ^ 3 := by ring
  omega

theorem card_formula (n m : ℕ) : Fintype.card (Formula n m) = ((2 * n) ^ 3) ^ m := by
  rw [Fintype.card_fun, card_Clause3, Fintype.card_fin]

theorem sat_by_card {n m : ℕ} (σ : Fin n → Bool) :
    (Finset.univ.filter (fun F : Formula n m => F.Sat σ)).card = (7 * n ^ 3) ^ m := by
  have h : Finset.univ.filter (fun F : Formula n m => F.Sat σ) =
      Fintype.piFinset (fun _ : Fin m =>
        Finset.univ.filter (fun c : Clause3 n => satisfies σ c = true)) := by
    apply Finset.ext
    intro F
    constructor
    · intro h
      exact Fintype.mem_piFinset.mpr fun i =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2 i⟩
    · intro h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i =>
        (Finset.mem_filter.mp (Fintype.mem_piFinset.mp h i)).2⟩
  rw [h, Fintype.card_piFinset_const, satisfied_card]

theorem satisfiable_card_le (n m : ℕ) :
    (satisfiable n m).card ≤ 2 ^ n * (7 * n ^ 3) ^ m := by
  have hsub : satisfiable n m ⊆
      Finset.univ.biUnion (fun σ : Fin n → Bool =>
        Finset.univ.filter (fun F : Formula n m => F.Sat σ)) := by
    intro F hF
    simp only [satisfiable, Finset.mem_filter, Finset.mem_univ, true_and] at hF
    obtain ⟨σ, hσ⟩ := hF
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨σ, hσ⟩
  calc (satisfiable n m).card ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ σ : Fin n → Bool, (Finset.univ.filter (fun F : Formula n m => F.Sat σ)).card :=
        Finset.card_biUnion_le
    _ = ∑ _σ : Fin n → Bool, (7 * n ^ 3) ^ m := by simp only [sat_by_card]
    _ = 2 ^ n * (7 * n ^ 3) ^ m := by
        simp [Finset.sum_const, Finset.card_univ]

theorem satProb_le (n m : ℕ) (hn : 0 < n) : satProb n m ≤ 2 ^ n * (7 / 8 : ℚ) ^ m := by
  unfold satProb
  rw [card_formula, div_le_iff₀ (by positivity)]
  have hcast : ((satisfiable n m).card : ℚ) ≤ 2 ^ n * (7 * (n : ℚ) ^ 3) ^ m := by
    exact_mod_cast satisfiable_card_le n m
  calc ((satisfiable n m).card : ℚ) ≤ 2 ^ n * (7 * (n : ℚ) ^ 3) ^ m := hcast
    _ = 2 ^ n * ((7 / 8 : ℚ) * (2 * (n : ℚ)) ^ 3) ^ m := by
        rw [show (7 * (n : ℚ) ^ 3) = (7 / 8) * (2 * (n : ℚ)) ^ 3 by ring]
    _ = 2 ^ n * (7 / 8 : ℚ) ^ m * ((((2 * n) ^ 3) ^ m : ℕ) : ℚ) := by
        push_cast
        rw [mul_pow, mul_assoc]

set_option exponentiation.threshold 1000 in
theorem first_moment_n60_alpha55 : (2 : ℚ) ^ 60 * (7 / 8 : ℚ) ^ 330 < 85 / 1000 := by norm_num

set_option exponentiation.threshold 1000 in
theorem first_moment_n60_alpha6 : (2 : ℚ) ^ 60 * (7 / 8 : ℚ) ^ 360 < 2 / 1000 := by norm_num

set_option exponentiation.threshold 1000 in
theorem first_moment_n60_alpha7 : 200 * ((2 : ℚ) ^ 60 * (7 / 8 : ℚ) ^ 420) < 1 / 1000 := by
  norm_num

def kkl_lower : ℚ := 352 / 100

def dkmp_upper : ℚ := 44898 / 10000

def mmz_cavity : ℚ := 42667 / 10000

def first_moment_alpha : ℚ := 5191 / 1000

theorem bracket_consistent :
    kkl_lower < mmz_cavity ∧ mmz_cavity < dkmp_upper ∧ dkmp_upper < first_moment_alpha := by
  unfold kkl_lower mmz_cavity dkmp_upper first_moment_alpha; norm_num

theorem first_moment_tendsto_zero (α : ℝ) (hα : Real.log 2 / Real.log (8 / 7) < α) :
    Tendsto (fun n : ℕ => (2 : ℝ) ^ n * (7 / 8 : ℝ) ^ (α * n)) atTop (𝓝 0) := by
  have hlog : 0 < Real.log (8 / 7 : ℝ) := Real.log_pos (by norm_num)
  have hc : Real.log 2 - α * Real.log (8 / 7) < 0 := by
    rw [div_lt_iff₀ hlog] at hα
    linarith
  have hlog78 : Real.log (7 / 8 : ℝ) = - Real.log (8 / 7) := by
    rw [show (7 / 8 : ℝ) = (8 / 7)⁻¹ by norm_num, Real.log_inv]
  have key : ∀ n : ℕ, (2 : ℝ) ^ n * (7 / 8 : ℝ) ^ (α * n) =
      Real.exp ((n : ℝ) * (Real.log 2 - α * Real.log (8 / 7))) := by
    intro n
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 7 / 8),
      ← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ n), Real.log_pow, ← Real.exp_add, hlog78]
    congr 1
    ring
  simp_rw [key]
  exact Real.tendsto_exp_atBot.comp
    (Filter.Tendsto.atTop_mul_const_of_neg hc tendsto_natCast_atTop_atTop)

theorem first_moment_constant_bracket :
    (519 / 100 : ℝ) < Real.log 2 / Real.log (8 / 7) ∧ Real.log 2 / Real.log (8 / 7) < 52 / 10 := by
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  have hx : |(1 / 8 : ℝ)| < 1 := by
    rw [abs_of_pos (by norm_num)]
    norm_num
  have hs := Real.abs_log_sub_add_sum_range_le hx 6
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)] at hs
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hs
  norm_num at hs
  have hlog78 : Real.log (7 / 8 : ℝ) = - Real.log (8 / 7) := by
    rw [show (7 / 8 : ℝ) = (8 / 7)⁻¹ by norm_num, Real.log_inv]
  rw [hlog78, abs_le] at hs
  obtain ⟨hs1, hs2⟩ := hs
  have hpos : 0 < Real.log (8 / 7 : ℝ) := Real.log_pos (by norm_num)
  constructor
  · rw [lt_div_iff₀ hpos]
    linarith
  · rw [div_lt_iff₀ hpos]
    linarith

example : Fintype.card (Clause3 3) = 216 := by rw [card_Clause3]; norm_num

example : Fintype.card (Formula 2 3) = 262144 := by rw [card_formula]; norm_num

example : satProb 1 0 = 1 := by
  simp [satProb, satisfiable, Formula.Sat]

example : satProb 2 0 = 1 := by
  norm_num [satProb, satisfiable, Formula.Sat]

example (σ : Fin 3 → Bool) :
    (Finset.univ.filter (fun c : Clause3 3 => satisfies σ c = false)).card = 27 := by
  rw [falsified_card]; norm_num

example (σ : Fin 3 → Bool) :
    (Finset.univ.filter (fun c : Clause3 3 => satisfies σ c = true)).card = 189 := by
  rw [satisfied_card]; norm_num

example : Formula.Sat (fun _ : Fin 1 => ((0, true), (0, true), (0, true)) : Formula 1 1)
    (fun _ => true) := by decide

example : ¬ Formula.Sat (fun _ : Fin 1 => ((0, false), (0, false), (0, false)) : Formula 1 1)
    (fun _ => true) := by decide

example (σ : Fin 1 → Bool) :
    Formula.Sat (fun _ : Fin 1 => ((0, true), (0, false), (0, true)) : Formula 1 1) σ := by
  intro i
  cases h : σ 0 <;> simp [satisfies, litTrue, h]

example : (fun _ : Fin 1 => ((0, true), (0, true), (0, true)) : Formula 1 1) ∈
    satisfiable 1 1 :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun _ => true, by decide⟩⟩

example : satProb 3 2 ≤ 2 ^ 3 * (7 / 8 : ℚ) ^ 2 := satProb_le 3 2 (by norm_num)

example : (1 : ℚ) < 2 ^ 3 * (7 / 8 : ℚ) ^ 2 := by norm_num

set_option exponentiation.threshold 1000 in
example : (1 : ℚ) < (2 : ℚ) ^ 60 * (7 / 8 : ℚ) ^ 300 := by norm_num

example : (519 / 100 : ℝ) < Real.log 2 / Real.log (8 / 7) := first_moment_constant_bracket.1
example : Real.log 2 / Real.log (8 / 7) < 52 / 10 := first_moment_constant_bracket.2

example : (519 / 100 : ℚ) < first_moment_alpha ∧ first_moment_alpha < 52 / 10 := by
  unfold first_moment_alpha; norm_num

example : Tendsto (fun n : ℕ => (2 : ℝ) ^ n * (7 / 8 : ℝ) ^ ((52 / 10 : ℝ) * n)) atTop (𝓝 0) :=
  first_moment_tendsto_zero _ first_moment_constant_bracket.2

end PhysProof.RandomSAT

namespace PhysProof.RandomSAT
assert_no_sorry Literal
assert_no_sorry Clause3
assert_no_sorry Formula
assert_no_sorry litTrue
assert_no_sorry satisfies
assert_no_sorry Formula.Sat
assert_no_sorry instDecidableFormulaSat
assert_no_sorry satisfiable
assert_no_sorry satProb
assert_no_sorry card_Clause3
assert_no_sorry litFalse_card
assert_no_sorry card_filter_and3
assert_no_sorry falsified_card
assert_no_sorry satisfied_card
assert_no_sorry card_formula
assert_no_sorry sat_by_card
assert_no_sorry satisfiable_card_le
assert_no_sorry satProb_le
assert_no_sorry first_moment_n60_alpha55
assert_no_sorry first_moment_n60_alpha6
assert_no_sorry first_moment_n60_alpha7
assert_no_sorry kkl_lower
assert_no_sorry dkmp_upper
assert_no_sorry mmz_cavity
assert_no_sorry first_moment_alpha
assert_no_sorry bracket_consistent
assert_no_sorry first_moment_tendsto_zero
assert_no_sorry first_moment_constant_bracket
assert_pure_kernel Literal
assert_pure_kernel Clause3
assert_pure_kernel Formula
assert_pure_kernel litTrue
assert_pure_kernel satisfies
assert_pure_kernel Formula.Sat
assert_pure_kernel instDecidableFormulaSat
assert_pure_kernel satisfiable
assert_pure_kernel satProb
assert_pure_kernel card_Clause3
assert_pure_kernel litFalse_card
assert_pure_kernel card_filter_and3
assert_pure_kernel falsified_card
assert_pure_kernel satisfied_card
assert_pure_kernel card_formula
assert_pure_kernel sat_by_card
assert_pure_kernel satisfiable_card_le
assert_pure_kernel satProb_le
assert_pure_kernel first_moment_n60_alpha55
assert_pure_kernel first_moment_n60_alpha6
assert_pure_kernel first_moment_n60_alpha7
assert_pure_kernel kkl_lower
assert_pure_kernel dkmp_upper
assert_pure_kernel mmz_cavity
assert_pure_kernel first_moment_alpha
assert_pure_kernel bracket_consistent
assert_pure_kernel first_moment_tendsto_zero
assert_pure_kernel first_moment_constant_bracket
end PhysProof.RandomSAT
