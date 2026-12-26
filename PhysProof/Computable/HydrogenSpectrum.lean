import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Computable Hydrogen Spectrum — Computable hydrogen energy levels, harmonic oscillator spectrum, and particle-in-a-box. -/

namespace PhysProof.Computable

def rydbergEnergy_eV : ℚ := 136057 / 10000

def hydrogenEnergy (n : ℕ) : ℚ :=
  if n = 0 then 0
  else - rydbergEnergy_eV / (n * n : ℚ)

def hydrogenTransition (n_upper n_lower : ℕ) : ℚ :=
  hydrogenEnergy n_upper - hydrogenEnergy n_lower

def harmonicOscillatorEnergy (n : ℕ) : ℚ := n + 1 / 2

theorem ho_energy_nonneg (n : ℕ) : 0 ≤ harmonicOscillatorEnergy n := by
  unfold harmonicOscillatorEnergy
  positivity

theorem ho_energy_strict_mono (n m : ℕ) (h : n < m) :
    harmonicOscillatorEnergy n < harmonicOscillatorEnergy m := by
  unfold harmonicOscillatorEnergy
  push_cast
  have : (n : ℚ) < (m : ℚ) := Nat.cast_lt.mpr h
  linarith

theorem ho_equal_spacing (n : ℕ) :
    harmonicOscillatorEnergy (n + 1) - harmonicOscillatorEnergy n = 1 := by
  unfold harmonicOscillatorEnergy
  push_cast
  ring

theorem ho_zero_point : harmonicOscillatorEnergy 0 = 1 / 2 := by
  unfold harmonicOscillatorEnergy
  simp

def boxEnergy (n : ℕ) : ℚ := (n * n : ℚ)

theorem box_energy_nonneg (n : ℕ) : 0 ≤ boxEnergy n := by
  unfold boxEnergy; positivity

theorem box_has_mass_gap : 0 < boxEnergy 2 - boxEnergy 1 := by
  unfold boxEnergy; norm_num

end PhysProof.Computable
