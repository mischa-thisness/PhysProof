import PhysProof.Foundations.Units
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import PhysProof.Util.AssertPureKernel

/-! Exact 2019 SI Defining Constants — CODATA 2022 / BIPM 2019 exact rational values for c, h, e, k_B, N_A, Delta_nu_Cs, and K_cd alongside derived quantum metrology constants. -/

namespace PhysProof.PhysConstSI

open Dimension

def c_m_per_s : ℚ := 299792458

def h_J_s : ℚ := 662607015 / 10 ^ 42

def e_C : ℚ := 1602176634 / 10 ^ 28

def kB_J_per_K : ℚ := 1380649 / 10 ^ 29

def NA_per_mol : ℚ := 602214076 * 10 ^ 15

def deltaNuCs_Hz : ℚ := 9192631770

def Kcd_lm_per_W : ℚ := 683

def molarGasR_J_per_mol_K : ℚ := kB_J_per_K * NA_per_mol

def faraday_C_per_mol : ℚ := NA_per_mol * e_C

def josephsonKJ_Hz_per_V : ℚ := 2 * e_C / h_J_s

def vonKlitzingRK_Ohm : ℚ := h_J_s / (e_C * e_C)

def eV_in_Joules : ℚ := e_C

def thermalVoltPerKelvin_V_per_K : ℚ := kB_J_per_K / e_C

def gevMass_kg : ℚ := 10 ^ 9 * e_C / (c_m_per_s ^ 2)

noncomputable def c_SI : Quantity velocity := Quantity.ofReal velocity (c_m_per_s : ℝ)

noncomputable def h_SI : Quantity action := Quantity.ofReal action (h_J_s : ℝ)

noncomputable def e_SI : Quantity charge := Quantity.ofReal charge (e_C : ℝ)

def kB_dim_SI : Dimension := ⟨2, 1, -2, 0, -1, 0, 0⟩

noncomputable def kB_SI : Quantity kB_dim_SI := Quantity.ofReal kB_dim_SI (kB_J_per_K : ℝ)

theorem si_defining_constants_pos :
    0 < c_m_per_s ∧
    0 < h_J_s ∧
    0 < e_C ∧
    0 < kB_J_per_K ∧
    0 < NA_per_mol ∧
    0 < deltaNuCs_Hz ∧
    0 < Kcd_lm_per_W := by
  unfold c_m_per_s h_J_s e_C kB_J_per_K NA_per_mol deltaNuCs_Hz Kcd_lm_per_W
  norm_num

theorem josephson_von_klitzing_exact_quantum_triangle :
    josephsonKJ_Hz_per_V * vonKlitzingRK_Ohm * e_C = 2 ∧
    (josephsonKJ_Hz_per_V ^ 2) * vonKlitzingRK_Ohm = 4 / h_J_s := by
  unfold josephsonKJ_Hz_per_V vonKlitzingRK_Ohm e_C h_J_s
  norm_num

theorem molar_gas_and_faraday_exact_codata2022 :
    molarGasR_J_per_mol_K = 831446261815324 / 10 ^ 14 ∧
    (8314462 / 10 ^ 6 : ℚ) < molarGasR_J_per_mol_K ∧
    molarGasR_J_per_mol_K < 8314463 / 10 ^ 6 ∧
    (96485332 / 10 ^ 3 : ℚ) < faraday_C_per_mol ∧
    faraday_C_per_mol < 96485333 / 10 ^ 3 := by
  unfold molarGasR_J_per_mol_K faraday_C_per_mol kB_J_per_K NA_per_mol e_C
  norm_num

theorem room_temp_300K_electron_volt_scale :
    (2585199 / 10 ^ 8 : ℚ) < 300 * thermalVoltPerKelvin_V_per_K ∧
    300 * thermalVoltPerKelvin_V_per_K < 2585200 / 10 ^ 8 ∧
    300 * kB_J_per_K ≠ eV_in_Joules := by
  unfold thermalVoltPerKelvin_V_per_K kB_J_per_K eV_in_Joules e_C
  norm_num

theorem gevMass_kg_pos : 0 < gevMass_kg := by
  unfold gevMass_kg e_C c_m_per_s
  norm_num

assert_pure_kernel si_defining_constants_pos
assert_pure_kernel gevMass_kg_pos
assert_pure_kernel josephson_von_klitzing_exact_quantum_triangle
assert_pure_kernel molar_gas_and_faraday_exact_codata2022
assert_pure_kernel room_temp_300K_electron_volt_scale

end PhysProof.PhysConstSI
