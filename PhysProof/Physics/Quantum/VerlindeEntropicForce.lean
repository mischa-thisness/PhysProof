import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic
import PhysProof.Util.AssertPureKernel

/-! Verlinde's Entropic Force — Derives Newton's law of gravitation from the four postulates of Verlinde (2010). The postulates are hypotheses here, not established physics. -/

namespace PhysProof.EntropicGravity

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure Constants where
  G : ℝ
  hbar : ℝ
  c : ℝ
  kB : ℝ
  G_pos : 0 < G
  hbar_pos : 0 < hbar
  c_pos : 0 < c
  kB_pos : 0 < kB

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure Screen (k : Constants) (M m R : ℝ) where
  bits : ℝ
  temperature : ℝ
  force : ℝ
  entropyChange : ℝ → ℝ
  bits_eq_area : bits = 4 * Real.pi * R ^ 2 * k.c ^ 3 / (k.G * k.hbar)
  equipartition : M * k.c ^ 2 = bits * k.kB * temperature / 2
  entropy_eq : ∀ dx, entropyChange dx = 2 * Real.pi * k.kB * (m * k.c / k.hbar) * dx
  work_eq_heat : ∀ dx, force * dx = temperature * entropyChange dx

theorem Screen.temperature_eq {k : Constants} {M m R : ℝ} (s : Screen k M m R) (hR : R ≠ 0) :
    s.temperature = k.G * k.hbar * M / (2 * Real.pi * k.kB * k.c * R ^ 2) := by
  have hG := k.G_pos.ne'
  have hh := k.hbar_pos.ne'
  have hc := k.c_pos.ne'
  have hk := k.kB_pos.ne'
  have hpi := Real.pi_ne_zero
  have h := s.equipartition
  rw [s.bits_eq_area] at h
  field_simp at h ⊢
  linarith

theorem Screen.newton_force {k : Constants} {M m R : ℝ} (s : Screen k M m R) (hR : R ≠ 0) :
    s.force = k.G * M * m / R ^ 2 := by
  have hG := k.G_pos.ne'
  have hh := k.hbar_pos.ne'
  have hc := k.c_pos.ne'
  have hk := k.kB_pos.ne'
  have hpi := Real.pi_ne_zero
  have h := s.work_eq_heat 1
  rw [s.entropy_eq, s.temperature_eq hR] at h
  rw [mul_one] at h
  rw [h]
  field_simp

theorem Screen.nonempty (k : Constants) (M m : ℝ) {R : ℝ} (hR : R ≠ 0) :
    Nonempty (Screen k M m R) := by
  have hG := k.G_pos.ne'
  have hh := k.hbar_pos.ne'
  have hc := k.c_pos.ne'
  have hk := k.kB_pos.ne'
  have hpi := Real.pi_ne_zero
  refine ⟨{
    bits := 4 * Real.pi * R ^ 2 * k.c ^ 3 / (k.G * k.hbar)
    temperature := k.G * k.hbar * M / (2 * Real.pi * k.kB * k.c * R ^ 2)
    force := k.G * M * m / R ^ 2
    entropyChange := fun dx => 2 * Real.pi * k.kB * (m * k.c / k.hbar) * dx
    bits_eq_area := rfl
    equipartition := ?_
    entropy_eq := fun _ => rfl
    work_eq_heat := fun dx => ?_ }⟩
  · field_simp
    ring
  · field_simp

end PhysProof.EntropicGravity

assert_pure_kernel PhysProof.EntropicGravity.Screen.temperature_eq
assert_pure_kernel PhysProof.EntropicGravity.Screen.newton_force
assert_pure_kernel PhysProof.EntropicGravity.Screen.nonempty
