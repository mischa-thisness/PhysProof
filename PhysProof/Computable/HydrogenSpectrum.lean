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

#eval hydrogenEnergy 1

#eval hydrogenEnergy 2

#eval - hydrogenEnergy 1

#eval hydrogenTransition 2 1

#eval hydrogenTransition 3 2

#eval - hydrogenEnergy 2

#eval hydrogenTransition 4 3

#eval (List.range 6).map (fun n => hydrogenEnergy (n + 1))

#eval (List.range 5).map (fun n => hydrogenTransition (n + 2) 1)

def harmonicOscillatorEnergy (n : ℕ) : ℚ := n + 1 / 2

#eval harmonicOscillatorEnergy 0

#eval harmonicOscillatorEnergy 1

#eval harmonicOscillatorEnergy 5 - harmonicOscillatorEnergy 4

#eval (List.range 8).map harmonicOscillatorEnergy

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

#eval (List.range 5).map (fun n => boxEnergy (n + 1))

#eval boxEnergy 2 - boxEnergy 1

theorem box_energy_nonneg (n : ℕ) : 0 ≤ boxEnergy n := by
  unfold boxEnergy; positivity

theorem box_has_mass_gap : 0 < boxEnergy 2 - boxEnergy 1 := by
  unfold boxEnergy; norm_num

end PhysProof.Computable
