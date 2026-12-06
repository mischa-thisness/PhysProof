import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Flux Quantum Phi_0 = h/(2e) (derived) — First-principles derivation of superconducting flux quantization Phi = n*h/(2e) from condensate-phase single-valuedness. -/

set_option linter.style.longLine false

namespace PhysProof

open Complex

theorem condensate_singlevalued_iff (qOverHbar Φ : ℝ) :
    Complex.exp (Complex.I * ((qOverHbar * Φ : ℝ) : ℂ)) = 1
      ↔ ∃ n : ℤ, qOverHbar * Φ = 2 * Real.pi * (n : ℝ) := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hn' : Complex.I * ((qOverHbar * Φ : ℝ) : ℂ)
        = Complex.I * (2 * (Real.pi : ℂ) * (n : ℂ)) := by
      rw [hn]; ring
    have hc : ((qOverHbar * Φ : ℝ) : ℂ) = 2 * (Real.pi : ℂ) * (n : ℂ) :=
      mul_left_cancel₀ Complex.I_ne_zero hn'
    exact_mod_cast hc
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hc : ((qOverHbar * Φ : ℝ) : ℂ) = 2 * (Real.pi : ℂ) * (n : ℂ) := by
      exact_mod_cast hn
    rw [hc]; ring

example : Complex.exp (Complex.I * (((1 : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) = 1 := by
  rw [condensate_singlevalued_iff]; exact ⟨1, by ring⟩

noncomputable def fluxQuantumNatural (q ℏ : ℝ) : ℝ := 2 * Real.pi * ℏ / q

theorem flux_quantized (qOverHbar Φ : ℝ) (hq : qOverHbar ≠ 0)
    (h : Complex.exp (Complex.I * ((qOverHbar * Φ : ℝ) : ℂ)) = 1) :
    ∃ n : ℤ, Φ = (n : ℝ) * (2 * Real.pi / qOverHbar) := by
  rw [condensate_singlevalued_iff] at h
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  field_simp
  linear_combination hn

theorem flux_quantum_cooper_pair (e ℏ : ℝ) (he : e ≠ 0) (hℏ : ℏ ≠ 0) :
    2 * Real.pi / (2 * e / ℏ) = fluxQuantumNatural (2 * e) ℏ := by
  rw [fluxQuantumNatural]
  field_simp

noncomputable def josephsonPhase (φ₀ twoEoverHbar V t : ℝ) : ℝ :=
  φ₀ + (twoEoverHbar * V) * t

theorem josephsonPhase_hasDerivAt (φ₀ twoEoverHbar V t : ℝ) :
    HasDerivAt (josephsonPhase φ₀ twoEoverHbar V) (twoEoverHbar * V) t := by
  unfold josephsonPhase
  have h : HasDerivAt (fun t : ℝ => (twoEoverHbar * V) * t) (twoEoverHbar * V) t := by
    simpa using (hasDerivAt_id t).const_mul (twoEoverHbar * V)
  simpa using h.const_add φ₀

theorem josephson_ac_voltage (φ₀ twoEoverHbar V t : ℝ) (hk : twoEoverHbar ≠ 0) :
    V = deriv (josephsonPhase φ₀ twoEoverHbar V) t / twoEoverHbar := by
  rw [(josephsonPhase_hasDerivAt φ₀ twoEoverHbar V t).deriv,
    mul_comm twoEoverHbar V, mul_div_assoc, div_self hk, mul_one]

noncomputable def fluxQuantumFemtoWeber : ℝ :=
  (662607015 / 10 ^ 8) / (2 * (1602176634 / 10 ^ 9))

theorem fluxQuantumFemtoWeber_mem_band :
    fluxQuantumFemtoWeber ∈ Set.Icc ((206 : ℝ) / 100) ((208 : ℝ) / 100) := by
  unfold fluxQuantumFemtoWeber
  constructor <;> norm_num

noncomputable def shapiroStepMicroVolt : ℝ :=
  10 * fluxQuantumFemtoWeber

theorem shapiroStepMicroVolt_mem_band :
    shapiroStepMicroVolt ∈ Set.Icc ((206 : ℝ) / 10) ((208 : ℝ) / 10) := by
  unfold shapiroStepMicroVolt fluxQuantumFemtoWeber
  constructor <;> norm_num

noncomputable def josephsonConstantGHzPerVolt : ℝ :=
  2 * 1602176634 * 10 ^ 5 / 662607015

theorem josephsonConstantGHzPerVolt_mem_band :
    josephsonConstantGHzPerVolt ∈
      Set.Icc ((483597847 : ℝ) / 1000) ((483597849 : ℝ) / 1000) := by
  unfold josephsonConstantGHzPerVolt
  constructor <;> norm_num

theorem josephsonConstant_mul_fluxQuantum :
    josephsonConstantGHzPerVolt * fluxQuantumFemtoWeber = 10 ^ 6 := by
  unfold josephsonConstantGHzPerVolt fluxQuantumFemtoWeber
  norm_num

noncomputable def vonKlitzingConstantOhm : ℝ :=
  662607015 * 10 ^ 14 / 1602176634 ^ 2

theorem josephsonConstant_sq_mul_vonKlitzing :
    josephsonConstantGHzPerVolt ^ 2 * vonKlitzingConstantOhm
      = 4 * 10 ^ 24 / 662607015 := by
  unfold josephsonConstantGHzPerVolt vonKlitzingConstantOhm
  norm_num

theorem vonKlitzing_determined_by_josephson :
    vonKlitzingConstantOhm
      = (4 * 10 ^ 24 / 662607015) / josephsonConstantGHzPerVolt ^ 2 := by
  have hne : josephsonConstantGHzPerVolt ^ 2 ≠ 0 := by
    unfold josephsonConstantGHzPerVolt
    positivity
  rw [← josephsonConstant_sq_mul_vonKlitzing, mul_comm, mul_div_assoc,
    div_self hne, mul_one]

end PhysProof
