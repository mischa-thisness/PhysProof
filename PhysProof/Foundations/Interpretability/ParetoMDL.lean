import Mathlib.Order.Minimal
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Pareto MDL (simplicity is a scalarization) — Pareto-optimal symbolic regression as order theory: minimum description length is a monotone scalarization. -/

set_option linter.style.longLine false

namespace PhysProof.Interpretability

def mdl (q : ℝ × ℝ) : ℝ := q.1 + q.2

theorem mdl_strictMono : StrictMono mdl := by
  intro x y h
  dsimp only [mdl]
  rcases Prod.lt_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact add_lt_add_of_lt_of_le h1 h2
  · exact add_lt_add_of_le_of_lt h1 h2

theorem minimalFor_mdl_minimal (P : ℝ × ℝ → Prop) (x : ℝ × ℝ) (h : MinimalFor P mdl x) :
    Minimal P x :=
  MinimalFor.minimal_of_strictMonoOn (mdl_strictMono.strictMonoOn _) h

theorem mdl_minimizer_pareto (S : Set (ℝ × ℝ)) (x : ℝ × ℝ) (h : MinimalFor (· ∈ S) mdl x) :
    Minimal (· ∈ S) x :=
  minimalFor_mdl_minimal _ x h

theorem mdl_minimizer_exists (s : Finset (ℝ × ℝ)) (hs : s.Nonempty) :
    ∃ x, MinimalFor (· ∈ s) mdl x :=
  Finset.exists_minimalFor mdl s hs

theorem pareto_point_exists (s : Finset (ℝ × ℝ)) (hs : s.Nonempty) :
    ∃ x, Minimal (· ∈ s) x := by
  obtain ⟨x, hx⟩ := mdl_minimizer_exists s hs
  exact ⟨x, minimalFor_mdl_minimal _ x hx⟩

theorem weighted_mdl_minimizer_pareto (lam : ℝ) (hl : 0 < lam) (S : Set (ℝ × ℝ)) (x : ℝ × ℝ)
    (h : MinimalFor (· ∈ S) (fun q => lam * q.1 + q.2) x) : Minimal (· ∈ S) x := by
  have hsm : StrictMono (fun q : ℝ × ℝ => lam * q.1 + q.2) := by
    intro a b hab
    dsimp only
    rcases Prod.lt_iff.mp hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 hl) h2
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h1 hl.le) h2
  exact MinimalFor.minimal_of_strictMonoOn (hsm.strictMonoOn _) h

def IsScalarizationMinimizer (S : Set (ℝ × ℝ)) (x : ℝ × ℝ) : Prop :=
  ∃ lam : ℝ, 0 < lam ∧ MinimalFor (· ∈ S) (fun q => lam * q.1 + q.2) x

theorem scalarization_minimizer_pareto (S : Set (ℝ × ℝ)) (x : ℝ × ℝ)
    (h : IsScalarizationMinimizer S x) : Minimal (· ∈ S) x := by
  obtain ⟨lam, hl, hmin⟩ := h
  exact weighted_mdl_minimizer_pareto lam hl S x hmin

theorem mdl_minimizer_isScalarizationMinimizer (S : Set (ℝ × ℝ)) (x : ℝ × ℝ)
    (h : MinimalFor (· ∈ S) mdl x) : IsScalarizationMinimizer S x :=
  ⟨1, one_pos, by
    rw [show (fun q : ℝ × ℝ => (1 : ℝ) * q.1 + q.2) = mdl from funext fun q => by simp [mdl]]
    exact h⟩

theorem pareto_of_minimal (S : Set (ℝ × ℝ)) (x : ℝ × ℝ) (h : Minimal (· ∈ S) x) (y : ℝ × ℝ)
    (hy : y ∈ S) (h1 : y.1 ≤ x.1) (h2 : y.2 ≤ x.2) : x.1 ≤ y.1 ∧ x.2 ≤ y.2 :=
  Prod.le_def.mp (h.2 hy (Prod.le_def.mpr ⟨h1, h2⟩))

theorem no_strict_dominator (S : Set (ℝ × ℝ)) (x y : ℝ × ℝ) (h : Minimal (· ∈ S) x)
    (hy : y ∈ S) : ¬ (y.1 < x.1 ∧ y.2 ≤ x.2 ∨ y.1 ≤ x.1 ∧ y.2 < x.2) :=
  fun hdom => h.not_lt hy (Prod.lt_iff.mpr hdom)

noncomputable def dlNat (n : ℕ) : ℝ := Real.logb 2 n

noncomputable def dlInt (m : ℤ) : ℝ := Real.logb 2 (1 + |(m : ℝ)|)

noncomputable def logPlus (x : ℝ) : ℝ := (1 / 2) * Real.logb 2 (1 + x ^ 2)

noncomputable def mdlEpsilon : ℝ := (2 : ℝ) ^ (-30 : ℤ)

noncomputable def dlReal (ε r : ℝ) : ℝ := logPlus (r / ε)

noncomputable def fitDescriptionLength (complexity ε : ℝ) (residuals : List ℝ) : ℝ :=
  complexity + (residuals.map (dlReal ε)).sum

theorem fitDescriptionLength_eq_mdl (complexity ε : ℝ) (residuals : List ℝ) :
    fitDescriptionLength complexity ε residuals =
      mdl (complexity, (residuals.map (dlReal ε)).sum) := rfl

theorem logPlus_nonneg (x : ℝ) : 0 ≤ logPlus x := by
  unfold logPlus
  exact mul_nonneg (by norm_num) (Real.logb_nonneg one_lt_two (by nlinarith [sq_nonneg x]))

theorem logPlus_zero : logPlus 0 = 0 := by simp [logPlus]

theorem logPlus_neg (x : ℝ) : logPlus (-x) = logPlus x := by
  unfold logPlus
  rw [neg_sq]

theorem logPlus_one : logPlus 1 = 1 / 2 := by
  unfold logPlus
  rw [one_pow, show (1 : ℝ) + 1 = 2 by norm_num, Real.logb_self_eq_one one_lt_two, mul_one]

theorem logPlus_monotoneOn : MonotoneOn logPlus (Set.Ici 0) := by
  intro a ha b _ hab
  have ha' : (0 : ℝ) ≤ a := ha
  unfold logPlus
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [Real.logb_le_logb one_lt_two (by positivity) (by positivity)]
  have := pow_le_pow_left₀ ha' hab 2
  linarith

theorem dlReal_nonneg (ε r : ℝ) : 0 ≤ dlReal ε r := logPlus_nonneg _

theorem dlReal_neg (ε r : ℝ) : dlReal ε (-r) = dlReal ε r := by
  unfold dlReal
  rw [neg_div, logPlus_neg]

theorem inaccuracy_nonneg (ε : ℝ) : ∀ residuals : List ℝ, 0 ≤ (residuals.map (dlReal ε)).sum
  | [] => by simp
  | r :: rs => by
      rw [List.map_cons, List.sum_cons]
      exact add_nonneg (dlReal_nonneg ε r) (inaccuracy_nonneg ε rs)

theorem dlInt_zero : dlInt 0 = 0 := by simp [dlInt]

theorem dlInt_nonneg (m : ℤ) : 0 ≤ dlInt m := by
  unfold dlInt
  exact Real.logb_nonneg one_lt_two (by linarith [abs_nonneg (m : ℝ)])

theorem dlInt_neg (m : ℤ) : dlInt (-m) = dlInt m := by simp [dlInt]

theorem dlNat_one : dlNat 1 = 0 := by simp [dlNat]

theorem dlNat_two : dlNat 2 = 1 := by
  unfold dlNat
  rw [Nat.cast_ofNat]
  exact Real.logb_self_eq_one one_lt_two

theorem mdlEpsilon_pos : 0 < mdlEpsilon := by
  unfold mdlEpsilon
  positivity

noncomputable def kineticEnergyFrontier : Finset (ℝ × ℝ) :=
  {(0, 30), (15, 22), (27, 43 / 2), (27, 0)}

theorem kineticEnergyFrontier_mdl_minimizer :
    MinimalFor (· ∈ kineticEnergyFrontier) mdl (27, 0) := by
  refine ⟨by simp [kineticEnergyFrontier], ?_⟩
  intro y hy
  simp only [kineticEnergyFrontier, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl <;> norm_num [mdl]

theorem kineticEnergyFrontier_classical_pareto :
    Minimal (· ∈ kineticEnergyFrontier) (15, 22) := by
  refine ⟨by simp [kineticEnergyFrontier], ?_⟩
  intro y hy
  simp only [kineticEnergyFrontier, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl <;> norm_num [Prod.le_def]

example : mdl (0, 30) = 30 ∧ mdl (15, 22) = 37 ∧ mdl (27, 43 / 2) = 97 / 2 ∧ mdl (27, 0) = 27 := by
  norm_num [mdl]

example : Minimal (· ∈ kineticEnergyFrontier) (27, 0) :=
  minimalFor_mdl_minimal _ _ kineticEnergyFrontier_mdl_minimizer

example : Minimal (· ∈ kineticEnergyFrontier) (0, 30) := by
  refine ⟨by simp [kineticEnergyFrontier], ?_⟩
  intro y hy
  simp only [kineticEnergyFrontier, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl <;> norm_num [Prod.le_def]

example : ∃ x, Minimal (· ∈ kineticEnergyFrontier) x :=
  pareto_point_exists _ ⟨(27, 0), by simp [kineticEnergyFrontier]⟩

example : ¬ ((0 : ℝ) < 15 ∧ (30 : ℝ) ≤ 22 ∨ (0 : ℝ) ≤ 15 ∧ (30 : ℝ) < 22) :=
  no_strict_dominator (kineticEnergyFrontier : Set (ℝ × ℝ)) (15, 22) (0, 30)
    kineticEnergyFrontier_classical_pareto (by simp [kineticEnergyFrontier])

example (S : Set (ℝ × ℝ)) (x : ℝ × ℝ) (h : MinimalFor (· ∈ S) (fun q => 3 * q.1 + q.2) x) :
    Minimal (· ∈ S) x :=
  weighted_mdl_minimizer_pareto 3 (by norm_num) S x h

example : dlNat 2 = 1 ∧ logPlus 1 = 1 / 2 ∧ dlReal 1 (-3) = dlReal 1 3 :=
  ⟨dlNat_two, logPlus_one, dlReal_neg 1 3⟩

end PhysProof.Interpretability

namespace PhysProof.Interpretability
assert_no_sorry mdl_strictMono
assert_no_sorry minimalFor_mdl_minimal
assert_no_sorry mdl_minimizer_pareto
assert_no_sorry mdl_minimizer_exists
assert_no_sorry pareto_point_exists
assert_no_sorry weighted_mdl_minimizer_pareto
assert_no_sorry scalarization_minimizer_pareto
assert_no_sorry mdl_minimizer_isScalarizationMinimizer
assert_no_sorry pareto_of_minimal
assert_no_sorry no_strict_dominator
assert_no_sorry fitDescriptionLength_eq_mdl
assert_no_sorry logPlus_nonneg
assert_no_sorry logPlus_neg
assert_no_sorry logPlus_monotoneOn
assert_no_sorry inaccuracy_nonneg
assert_no_sorry dlInt_nonneg
assert_no_sorry kineticEnergyFrontier_mdl_minimizer
assert_no_sorry kineticEnergyFrontier_classical_pareto
assert_pure_kernel mdl_strictMono
assert_pure_kernel minimalFor_mdl_minimal
assert_pure_kernel mdl_minimizer_pareto
assert_pure_kernel mdl_minimizer_exists
assert_pure_kernel pareto_point_exists
assert_pure_kernel weighted_mdl_minimizer_pareto
assert_pure_kernel scalarization_minimizer_pareto
assert_pure_kernel mdl_minimizer_isScalarizationMinimizer
assert_pure_kernel pareto_of_minimal
assert_pure_kernel no_strict_dominator
assert_pure_kernel fitDescriptionLength_eq_mdl
assert_pure_kernel logPlus_nonneg
assert_pure_kernel logPlus_neg
assert_pure_kernel logPlus_monotoneOn
assert_pure_kernel inaccuracy_nonneg
assert_pure_kernel dlInt_nonneg
assert_pure_kernel kineticEnergyFrontier_mdl_minimizer
assert_pure_kernel kineticEnergyFrontier_classical_pareto
end PhysProof.Interpretability
