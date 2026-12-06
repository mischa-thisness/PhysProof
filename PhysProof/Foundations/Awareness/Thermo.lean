import PhysProof.Foundations.Awareness.Core
import PhysProof.Foundations.Awareness.RichWitness
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! AWARENESS · rich A2 — real Landauer accounting (CODATA k_B) — A2 at the rich witness grade — not `0 < T` but a genuine Landauer inequality over real constants: declared. -/

set_option linter.style.longLine false

namespace PhysProof.Awareness

def kB_J_per_K : ℚ := 1380649 / 10 ^ 29

def ln2_lb : ℚ := 6931471803 / 10 ^ 10

def ln2_ub : ℚ := 6931471808 / 10 ^ 10

theorem ln2_lb_lt_log_two : ((ln2_lb : ℚ) : ℝ) < Real.log 2 := by
  have h := Real.log_two_gt_d9
  have he : ((ln2_lb : ℚ) : ℝ) = 0.6931471803 := by norm_num [ln2_lb]
  rw [he]; exact h

theorem log_two_lt_ln2_ub : Real.log 2 < ((ln2_ub : ℚ) : ℝ) := by
  have h := Real.log_two_lt_d9
  have he : ((ln2_ub : ℚ) : ℝ) = 0.6931471808 := by norm_num [ln2_ub]
  rw [he]; exact h

def bekensteinCoef_lb_bits_per_kg_m : ℚ := 25 * 10 ^ 42

structure ThermoAccounting (P : PhysicalSystem) where
  temperature_K : ℚ
  energyPerErasure_J : ℚ
  erasuresPerStep : ℕ
  storedBits : ℚ
  radius_m : ℚ
  mass_kg : ℚ
  temp_matches : (temperature_K : ℝ) = P.temperature

def LandauerAccounted {P : PhysicalSystem} (T : ThermoAccounting P) : Prop :=
  0 < T.temperature_K ∧ 0 < T.erasuresPerStep ∧
  kB_J_per_K * T.temperature_K * ln2_ub ≤ T.energyPerErasure_J

def WithinBekenstein {P : PhysicalSystem} (T : ThermoAccounting P) : Prop :=
  0 < T.radius_m ∧ 0 < T.mass_kg ∧
  T.storedBits ≤ bekensteinCoef_lb_bits_per_kg_m * T.mass_kg * T.radius_m

def A2Rich {P : PhysicalSystem} (T : ThermoAccounting P) : Prop :=
  LandauerAccounted T ∧ WithinBekenstein T

theorem LandauerAccounted.toGrounding {P : PhysicalSystem}
    {T : ThermoAccounting P} (h : LandauerAccounted T) : 0 < P.temperature := by
  rw [← T.temp_matches]
  exact_mod_cast h.1

theorem LandauerAccounted.real_bound {P : PhysicalSystem}
    {T : ThermoAccounting P} (h : LandauerAccounted T) :
    (kB_J_per_K : ℝ) * (T.temperature_K : ℝ) * Real.log 2
      ≤ (T.energyPerErasure_J : ℝ) := by
  have hq : ((kB_J_per_K : ℚ) : ℝ) * ((T.temperature_K : ℚ) : ℝ)
      * ((ln2_ub : ℚ) : ℝ) ≤ ((T.energyPerErasure_J : ℚ) : ℝ) := by
    exact_mod_cast h.2.2
  have hkT : (0 : ℝ) ≤ ((kB_J_per_K : ℚ) : ℝ) * ((T.temperature_K : ℚ) : ℝ) := by
    have h1 : (0 : ℝ) < ((kB_J_per_K : ℚ) : ℝ) := by norm_num [kB_J_per_K]
    have h2 : (0 : ℝ) < ((T.temperature_K : ℚ) : ℝ) := by exact_mod_cast h.1
    exact (mul_pos h1 h2).le
  calc (kB_J_per_K : ℝ) * (T.temperature_K : ℝ) * Real.log 2
      ≤ (kB_J_per_K : ℝ) * (T.temperature_K : ℝ) * ((ln2_ub : ℚ) : ℝ) :=
        mul_le_mul_of_nonneg_left log_two_lt_ln2_ub.le hkT
    _ ≤ (T.energyPerErasure_J : ℝ) := hq

def bfThermo : ThermoAccounting bfSubstrate where
  temperature_K := 295
  energyPerErasure_J := 1 / 10 ^ 15
  erasuresPerStep := 1
  storedBits := 10 ^ 12
  radius_m := 1 / 10
  mass_kg := 1
  temp_matches := by norm_num [bfSubstrate]

theorem bfThermo_landauer : LandauerAccounted bfThermo := by
  refine ⟨by norm_num [bfThermo], by norm_num [bfThermo], ?_⟩
  show kB_J_per_K * (295 : ℚ) * ln2_ub ≤ 1 / 10 ^ 15
  norm_num [kB_J_per_K, ln2_ub]

theorem bfThermo_bekenstein : WithinBekenstein bfThermo := by
  refine ⟨by norm_num [bfThermo], by norm_num [bfThermo], ?_⟩
  show (10 ^ 12 : ℚ) ≤ bekensteinCoef_lb_bits_per_kg_m * 1 * (1 / 10)
  norm_num [bekensteinCoef_lb_bits_per_kg_m]

theorem bfThermo_A2Rich : A2Rich bfThermo :=
  ⟨bfThermo_landauer, bfThermo_bekenstein⟩

def subLandauerAccounting : ThermoAccounting bfSubstrate where
  temperature_K := 295
  energyPerErasure_J := 1 / 10 ^ 22
  erasuresPerStep := 1
  storedBits := 10 ^ 12
  radius_m := 1 / 10
  mass_kg := 1
  temp_matches := by norm_num [bfSubstrate]

theorem subLandauer_fails : ¬ LandauerAccounted subLandauerAccounting := by
  rintro ⟨-, -, h⟩
  rw [show subLandauerAccounting.energyPerErasure_J = 1 / 10 ^ 22 from rfl,
    show subLandauerAccounting.temperature_K = 295 from rfl] at h
  norm_num [kB_J_per_K, ln2_ub] at h

example : (0 : ℝ) < bfSubstrate.temperature := bfThermo_landauer.toGrounding
example : kB_J_per_K * 295 * ln2_lb ≤ kB_J_per_K * 295 * ln2_ub := by
  norm_num [kB_J_per_K, ln2_lb, ln2_ub]

end PhysProof.Awareness

namespace PhysProof.Awareness
assert_no_sorry ln2_lb_lt_log_two
assert_no_sorry log_two_lt_ln2_ub
assert_no_sorry LandauerAccounted.toGrounding
assert_no_sorry LandauerAccounted.real_bound
assert_no_sorry bfThermo_landauer
assert_no_sorry bfThermo_bekenstein
assert_no_sorry bfThermo_A2Rich
assert_no_sorry subLandauer_fails
assert_pure_kernel ln2_lb_lt_log_two
assert_pure_kernel log_two_lt_ln2_ub
assert_pure_kernel LandauerAccounted.toGrounding
assert_pure_kernel LandauerAccounted.real_bound
assert_pure_kernel bfThermo_landauer
assert_pure_kernel bfThermo_bekenstein
assert_pure_kernel bfThermo_A2Rich
assert_pure_kernel subLandauer_fails
end PhysProof.Awareness
