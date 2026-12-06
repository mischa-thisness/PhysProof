import PhysProof.Foundations.InformationThermodynamics.UltimateLaptop
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Physical Search Budget (2^n against the universe) — Brute force against the universe: a haystack of `n` bits has `2^n` straws. -/

set_option linter.style.longLine false

namespace PhysProof.Complexity

open PhysProof.InformationThermodynamics

def universeOps_lloyd2002 : ℚ := 10 ^ 120

def universeAge_s : ℚ := 4351 * 10 ^ 14

def laptopLifetimeOps : ℚ := liter_laptop.ops_per_second_ceiling * universeAge_s

set_option exponentiation.threshold 1000 in
theorem two_pow_crossover_universe : (2 : ℚ) ^ 398 < 10 ^ 120 ∧ (10 : ℚ) ^ 120 < 2 ^ 399 := by
  norm_num

set_option exponentiation.threshold 1000 in
theorem brute_force_exceeds_universe (n : ℕ) (hn : 399 ≤ n) :
    universeOps_lloyd2002 < 2 ^ n := by
  unfold universeOps_lloyd2002
  calc (10 : ℚ) ^ 120 < 2 ^ 399 := by norm_num
    _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn

theorem laptopLifetimeOps_eq : laptopLifetimeOps = 236076558 * 10 ^ 60 := by
  unfold laptopLifetimeOps universeAge_s
  simp only [liter_laptop]
  norm_num

theorem two_pow_crossover_laptop :
    (2 : ℚ) ^ 227 < laptopLifetimeOps ∧ laptopLifetimeOps < 2 ^ 228 := by
  rw [laptopLifetimeOps_eq]
  norm_num

theorem brute_force_exceeds_laptop_lifetime (n : ℕ) (hn : 228 ≤ n) :
    laptopLifetimeOps < 2 ^ n := by
  rw [laptopLifetimeOps_eq]
  calc (236076558 * 10 ^ 60 : ℚ) < 2 ^ 228 := by norm_num
    _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn

theorem sqrt_search_exceeds_universe (n : ℕ) (hn : 798 ≤ n) :
    universeOps_lloyd2002 < 2 ^ (n / 2) :=
  brute_force_exceeds_universe (n / 2) (by omega)

example : (2 : ℚ) ^ 10 = 1024 := by norm_num

example : universeOps_lloyd2002 = 10 ^ 120 := rfl

example : universeAge_s = 4351 * 10 ^ 14 := rfl

example : universeOps_lloyd2002 < 2 ^ 400 := brute_force_exceeds_universe 400 (by norm_num)

example : laptopLifetimeOps < 2 ^ 300 := brute_force_exceeds_laptop_lifetime 300 (by norm_num)

example : universeOps_lloyd2002 < 2 ^ (1600 / 2) :=
  sqrt_search_exceeds_universe 1600 (by norm_num)

set_option exponentiation.threshold 1000 in
example : ¬ universeOps_lloyd2002 < 2 ^ 398 := by
  unfold universeOps_lloyd2002
  exact not_lt.mpr two_pow_crossover_universe.1.le

example : ¬ laptopLifetimeOps < 2 ^ 227 :=
  not_lt.mpr two_pow_crossover_laptop.1.le

example : laptopLifetimeOps < universeOps_lloyd2002 := by
  rw [laptopLifetimeOps_eq]
  unfold universeOps_lloyd2002
  norm_num

end PhysProof.Complexity

namespace PhysProof.Complexity
assert_no_sorry universeOps_lloyd2002
assert_no_sorry universeAge_s
assert_no_sorry laptopLifetimeOps
assert_no_sorry two_pow_crossover_universe
assert_no_sorry brute_force_exceeds_universe
assert_no_sorry laptopLifetimeOps_eq
assert_no_sorry two_pow_crossover_laptop
assert_no_sorry brute_force_exceeds_laptop_lifetime
assert_no_sorry sqrt_search_exceeds_universe
assert_pure_kernel universeOps_lloyd2002
assert_pure_kernel universeAge_s
assert_pure_kernel laptopLifetimeOps
assert_pure_kernel two_pow_crossover_universe
assert_pure_kernel brute_force_exceeds_universe
assert_pure_kernel laptopLifetimeOps_eq
assert_pure_kernel two_pow_crossover_laptop
assert_pure_kernel brute_force_exceeds_laptop_lifetime
assert_pure_kernel sqrt_search_exceeds_universe
end PhysProof.Complexity
