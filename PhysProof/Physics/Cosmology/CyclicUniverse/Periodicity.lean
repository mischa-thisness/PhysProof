import PhysProof.Physics.Cosmology.CyclicUniverse.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.NumberTheory.Real.Irrational

/-! Quantum Cyclic Universe — Exact Periodicity — The mathematical heart of Carroll-Diachenko-Dulani (2026) — a commensurable spectrum makes unitary evolution exactly periodic. -/

set_option linter.style.longLine false

namespace PhysProof
namespace CyclicUniverse

open Complex Real

variable {D : ℕ}

theorem phase_one_iff {θ : ℝ} :
    Complex.exp ((↑θ : ℂ) * Complex.I) = 1 ↔ ∃ n : ℤ, θ = (n : ℝ) * (2 * Real.pi) := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hI : (↑θ : ℂ) * Complex.I = (↑((n : ℝ) * (2 * Real.pi)) : ℂ) * Complex.I := by
      rw [hn]; push_cast; ring
    have := mul_right_cancel₀ Complex.I_ne_zero hI
    exact_mod_cast this
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [hn]; push_cast; ring⟩

theorem psi_periodic (α : Fin D → ℂ) {E : Fin D → ℝ} {ω : ℝ}
    (h : Commensurable E ω) (t : ℝ) :
    psi α E (t + period ω) = psi α E t := by
  obtain ⟨hω, hp⟩ := h
  funext k
  obtain ⟨p, hpk⟩ := hp k
  unfold psi
  congr 1
  have key : Complex.exp ((↑(-(E k) * period ω) : ℂ) * Complex.I) = 1 := by
    have hθ : -(E k) * period ω = ((-p : ℤ) : ℝ) * (2 * Real.pi) := by
      have hωne : ω ≠ 0 := hω.ne'
      rw [hpk]; unfold period; push_cast; field_simp
    rw [phase_one_iff]; exact ⟨-p, hθ⟩
  have hsplit : (↑(-(E k) * (t + period ω)) : ℂ) * Complex.I
      = (↑(-(E k) * t) : ℂ) * Complex.I + (↑(-(E k) * period ω) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hsplit, Complex.exp_add, key, mul_one]

theorem psi_periodic' (α : Fin D → ℂ) {E : Fin D → ℝ} {ω : ℝ}
    (h : Commensurable E ω) :
    Function.Periodic (psi α E) (period ω) :=
  fun t => psi_periodic α h t

theorem psi_period_eq_initial (α : Fin D → ℂ) {E : Fin D → ℝ} {ω : ℝ}
    (h : Commensurable E ω) :
    psi α E (period ω) = α := by
  have := psi_periodic α h 0
  rwa [zero_add, psi_zero] at this

theorem phase_one_of_period (α : Fin D → ℂ) (E : Fin D → ℝ) (i : Fin D)
    (hi : α i ≠ 0) {T : ℝ} (hper : psi α E T = psi α E 0) :
    Complex.exp ((↑(-(E i) * T) : ℂ) * Complex.I) = 1 := by
  have h := congrFun hper i
  rw [psi_zero] at h
  unfold psi at h
  have h2 : α i * Complex.exp ((↑(-(E i) * T) : ℂ) * Complex.I) = α i * 1 := by
    rw [mul_one]; exact h
  exact mul_left_cancel₀ hi h2

theorem period_forces_rational_ratio (α : Fin D → ℂ) (E : Fin D → ℝ) (j k : Fin D)
    (hj : α j ≠ 0) (hk : α k ≠ 0) (hEj : E j ≠ 0) {T : ℝ} (hT : T ≠ 0)
    (hper : psi α E T = psi α E 0) :
    ∃ q : ℚ, E k / E j = (q : ℝ) := by
  have hjp := phase_one_of_period α E j hj hper
  have hkp := phase_one_of_period α E k hk hper
  rw [phase_one_iff] at hjp hkp
  obtain ⟨m, hm⟩ := hjp
  obtain ⟨n, hn⟩ := hkp
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hcross : E k * (m : ℝ) = E j * (n : ℝ) := by
    have e : E k * (m : ℝ) * (2 * Real.pi) = E j * (n : ℝ) * (2 * Real.pi) := by
      calc E k * (m : ℝ) * (2 * Real.pi)
          = E k * ((m : ℝ) * (2 * Real.pi)) := by ring
        _ = E k * (-(E j) * T) := by rw [← hm]
        _ = E j * (-(E k) * T) := by ring
        _ = E j * ((n : ℝ) * (2 * Real.pi)) := by rw [← hn]
        _ = E j * (n : ℝ) * (2 * Real.pi) := by ring
    exact mul_right_cancel₀ h2pi.ne' e
  have hm0 : (m : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hm
    exact (mul_ne_zero (neg_ne_zero.mpr hEj) hT) hm
  refine ⟨(n : ℚ) / (m : ℚ), ?_⟩
  push_cast
  rw [div_eq_div_iff hEj hm0, hcross]; ring

theorem no_period_of_irrational (α : Fin D → ℂ) (E : Fin D → ℝ) (j k : Fin D)
    (hj : α j ≠ 0) (hk : α k ≠ 0) (hEj : E j ≠ 0)
    (hirr : Irrational (E k / E j)) {T : ℝ} (hT : T ≠ 0)
    (hper : psi α E T = psi α E 0) : False := by
  obtain ⟨q, hq⟩ := period_forces_rational_ratio α E j k hj hk hEj hT hper
  exact hirr ⟨q, hq.symm⟩

end CyclicUniverse
end PhysProof

namespace PhysProof
assert_no_sorry CyclicUniverse.phase_one_iff
assert_no_sorry CyclicUniverse.psi_periodic
assert_no_sorry CyclicUniverse.psi_periodic'
assert_no_sorry CyclicUniverse.psi_period_eq_initial
assert_no_sorry CyclicUniverse.phase_one_of_period
assert_no_sorry CyclicUniverse.period_forces_rational_ratio
assert_no_sorry CyclicUniverse.no_period_of_irrational
end PhysProof
