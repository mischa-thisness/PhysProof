import Mathlib.Data.Complex.Basic
import Mathlib.Tactic
import PhysProof.Util.AssertPureKernel

/-! Operational three-path contrast — The eight values are fluxes, powers or rates in common units, not separately renormalized probabilities. -/

set_option linter.style.longLine false

namespace PhysProof.Quantum.SorkinDetectorResponse

structure Readings where
  closed : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  ab : ℝ
  ac : ℝ
  bc : ℝ
  abc : ℝ

def Readings.residual (r : Readings) : ℝ :=
  r.abc - r.ab - r.ac - r.bc + r.a + r.b + r.c - r.closed

def Readings.pairAB (r : Readings) : ℝ := r.ab - r.a - r.b + r.closed
def Readings.pairAC (r : Readings) : ℝ := r.ac - r.a - r.c + r.closed
def Readings.pairBC (r : Readings) : ℝ := r.bc - r.b - r.c + r.closed

def Readings.pairScale (r : Readings) : ℝ :=
  |r.pairAB| + |r.pairAC| + |r.pairBC|

noncomputable def Readings.kappa (r : Readings) : ℝ := r.residual / r.pairScale

def Readings.map (r : Readings) (f : ℝ → ℝ) : Readings :=
  ⟨f r.closed, f r.a, f r.b, f r.c, f r.ab, f r.ac, f r.bc, f r.abc⟩

def Readings.affine (r : Readings) (gain background : ℝ) : Readings :=
  r.map (fun x => gain * x + background)

def ideal (a b c : ℂ) : Readings :=
  ⟨0, Complex.normSq a, Complex.normSq b, Complex.normSq c,
    Complex.normSq (a+b), Complex.normSq (a+c), Complex.normSq (b+c),
    Complex.normSq (a+b+c)⟩

theorem ideal_residual (a b c : ℂ) : (ideal a b c).residual = 0 := by
  simp [ideal, Readings.residual, Complex.normSq_apply]
  ring

theorem Readings.residual_affine (r : Readings) (g d : ℝ) :
    (r.affine g d).residual = g * r.residual := by
  dsimp [affine, map, residual]
  ring

theorem Readings.pairScale_affine (r : Readings) (g d : ℝ) (hg : 0 ≤ g) :
    (r.affine g d).pairScale = g * r.pairScale := by
  have hab : (r.affine g d).pairAB = g * r.pairAB := by
    dsimp [affine, map, pairAB]; ring
  have hac : (r.affine g d).pairAC = g * r.pairAC := by
    dsimp [affine, map, pairAC]; ring
  have hbc : (r.affine g d).pairBC = g * r.pairBC := by
    dsimp [affine, map, pairBC]; ring
  simp only [pairScale, hab, hac, hbc, abs_mul, abs_of_nonneg hg]
  ring

theorem Readings.kappa_affine (r : Readings) (g d : ℝ)
    (hg : 0 < g) (hδ : 0 < r.pairScale) :
    0 < (r.affine g d).pairScale ∧ (r.affine g d).kappa = r.kappa := by
  have hs := r.pairScale_affine g d hg.le
  constructor
  · rw [hs]; exact mul_pos hg hδ
  · unfold kappa
    rw [r.residual_affine, hs]
    exact mul_div_mul_left _ _ (ne_of_gt hg)

theorem affine_ideal_zero (a b c : ℂ) (g d : ℝ)
    (hg : 0 < g) (hδ : 0 < (ideal a b c).pairScale) :
    0 < ((ideal a b c).affine g d).pairScale ∧
      ((ideal a b c).affine g d).kappa = 0 := by
  have h := (ideal a b c).kappa_affine g d hg hδ
  refine ⟨h.1, ?_⟩
  rw [h.2, Readings.kappa, ideal_residual, zero_div]

structure ErrorBounds (reference measured : Readings) (η : ℝ) : Prop where
  closed : |measured.closed - reference.closed| ≤ η
  a : |measured.a - reference.a| ≤ η
  b : |measured.b - reference.b| ≤ η
  c : |measured.c - reference.c| ≤ η
  ab : |measured.ab - reference.ab| ≤ η
  ac : |measured.ac - reference.ac| ≤ η
  bc : |measured.bc - reference.bc| ≤ η
  abc : |measured.abc - reference.abc| ≤ η

theorem residual_error_bound (r m : Readings) (η : ℝ) (h : ErrorBounds r m η) :
    |m.residual - r.residual| ≤ 8 * η := by
  have h0 := abs_le.mp h.closed
  have ha := abs_le.mp h.a
  have hb := abs_le.mp h.b
  have hc := abs_le.mp h.c
  have hab := abs_le.mp h.ab
  have hac := abs_le.mp h.ac
  have hbc := abs_le.mp h.bc
  have habc := abs_le.mp h.abc
  apply abs_le.mpr
  dsimp [Readings.residual]
  constructor <;> linarith [h0.1, h0.2, ha.1, ha.2, hb.1, hb.2, hc.1, hc.2,
    hab.1, hab.2, hac.1, hac.2, hbc.1, hbc.2, habc.1, habc.2]

theorem calibrated_kappa_bound (a b c : ℂ) (g d η : ℝ) (m : Readings)
    (h : ErrorBounds ((ideal a b c).affine g d) m η) (hδ : 0 < m.pairScale) :
    |m.kappa| ≤ 8 * η / m.pairScale := by
  have hr := residual_error_bound _ _ η h
  rw [Readings.residual_affine, ideal_residual, mul_zero, sub_zero] at hr
  rw [Readings.kappa, abs_div, abs_of_pos hδ]
  exact (div_le_div_iff_of_pos_right hδ).mpr hr

def Readings.quadratic (r : Readings) (g β : ℝ) : Readings :=
  r.map (fun x => g * x + β * x^2)

theorem quadratic_false_positive (g β : ℝ) :
    (ideal 1 1 1).residual = 0 ∧
      ((ideal 1 1 1).quadratic g β).residual = 36 * β := by
  constructor
  · exact ideal_residual _ _ _
  · norm_num [ideal, Readings.quadratic, Readings.map, Readings.residual]
    ring

theorem quadratic_counterexample :
    ((ideal 1 1 1).quadratic 1 (1/1000)).pairScale = 3021/500 ∧
      ((ideal 1 1 1).quadratic 1 (1/1000)).kappa = 6/1007 := by
  norm_num [ideal, Readings.quadratic, Readings.map, Readings.kappa,
    Readings.residual, Readings.pairScale, Readings.pairAB, Readings.pairAC,
    Readings.pairBC]

theorem omitted_background_counterexample :
    let r := (ideal 1 1 1).affine 1 2
    r.residual = 0 ∧ r.abc-r.ab-r.ac-r.bc+r.a+r.b+r.c = 2 := by
  norm_num [ideal, Readings.affine, Readings.map, Readings.residual]

theorem shutter_context_counterexample :
    let r := { ideal 1 1 1 with abc := Complex.normSq ((2 : ℂ) + 1 + 1) }
    r.residual = 7 ∧ r.kappa = 7/6 := by
  norm_num [ideal, Readings.residual, Readings.kappa, Readings.pairScale,
    Readings.pairAB, Readings.pairAC, Readings.pairBC]

theorem error_bound_attained :
    let r := (ideal 1 1 1).affine 1 2
    let m : Readings := ⟨19/10, 31/10, 31/10, 31/10, 59/10, 59/10, 59/10, 111/10⟩
    ErrorBounds r m (1/10) ∧ m.residual = 8*(1/10) ∧ m.pairScale = 24/5 := by
  refine ⟨?_, ?_, ?_⟩
  · constructor <;> norm_num [ideal, Readings.affine, Readings.map]
  · norm_num [Readings.residual]
  · norm_num [Readings.pairScale, Readings.pairAB, Readings.pairAC, Readings.pairBC]

example : ((ideal 1 1 1).affine 2 7).pairScale = 12 ∧
    ((ideal 1 1 1).affine 2 7).kappa = 0 := by
  norm_num [ideal, Readings.affine, Readings.map, Readings.kappa, Readings.residual,
    Readings.pairScale, Readings.pairAB, Readings.pairAC, Readings.pairBC]

example : (ideal 0 0 0).pairScale = 0 := by
  norm_num [ideal, Readings.pairScale, Readings.pairAB, Readings.pairAC, Readings.pairBC]

end PhysProof.Quantum.SorkinDetectorResponse

assert_pure_kernel PhysProof.Quantum.SorkinDetectorResponse.ideal_residual
assert_pure_kernel PhysProof.Quantum.SorkinDetectorResponse.Readings.residual_affine
assert_pure_kernel PhysProof.Quantum.SorkinDetectorResponse.Readings.kappa_affine
assert_pure_kernel PhysProof.Quantum.SorkinDetectorResponse.affine_ideal_zero
assert_pure_kernel PhysProof.Quantum.SorkinDetectorResponse.residual_error_bound
assert_pure_kernel PhysProof.Quantum.SorkinDetectorResponse.calibrated_kappa_bound
assert_pure_kernel PhysProof.Quantum.SorkinDetectorResponse.quadratic_false_positive
assert_pure_kernel PhysProof.Quantum.SorkinDetectorResponse.quadratic_counterexample
assert_pure_kernel PhysProof.Quantum.SorkinDetectorResponse.omitted_background_counterexample
assert_pure_kernel PhysProof.Quantum.SorkinDetectorResponse.shutter_context_counterexample
assert_pure_kernel PhysProof.Quantum.SorkinDetectorResponse.error_bound_attained
