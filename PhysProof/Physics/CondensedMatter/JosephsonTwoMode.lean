import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic
import PhysProof.Util.AssertPureKernel

/-! Coupled amplitudes, population current and phase dynamics — The model is `i ℏ a' = E_L a - K b`, `i ℏ b' = E_R b - K a`, with real energies/coupling and positive physical ℏ. -/

namespace PhysProof.CondensedMatter.JosephsonTwoMode

open Complex

noncomputable def velocity (ω κ : ℝ) (a b : ℂ) : ℂ :=
  -(ω : ℂ) * I * a + (κ : ℂ) * I * b

def CoupledAt (h EL ER K : ℝ) (a b : ℝ → ℂ) (t : ℝ) : Prop :=
  HasDerivAt a (velocity (EL / h) (K / h) (a t) (b t)) t ∧
  HasDerivAt b (velocity (ER / h) (K / h) (b t) (a t)) t

noncomputable def population (a : ℂ) : ℝ := normSq a
noncomputable def coherence (a b : ℂ) : ℂ := star a * b
noncomputable def transferCurrent (h K : ℝ) (a b : ℂ) : ℝ :=
  2 * (K / h) * (coherence a b).im

theorem schrodinger_form (h E K : ℝ) (hh : h ≠ 0) (a b : ℂ) :
    I * (h : ℂ) * velocity (E / h) (K / h) a b = (E : ℂ) * a - (K : ℂ) * b := by
  have hc : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  simp only [velocity, ofReal_div]
  field_simp
  simp [I_sq]
  ring

private theorem hasDerivAt_re {a : ℝ → ℂ} {da : ℂ} {t : ℝ}
    (ha : HasDerivAt a da t) : HasDerivAt (fun s => (a s).re) da.re t :=
  reCLM.hasFDerivAt.comp_hasDerivAt t ha

private theorem hasDerivAt_im {a : ℝ → ℂ} {da : ℂ} {t : ℝ}
    (ha : HasDerivAt a da t) : HasDerivAt (fun s => (a s).im) da.im t :=
  imCLM.hasFDerivAt.comp_hasDerivAt t ha

theorem population_hasDerivAt {a : ℝ → ℂ} {da : ℂ} {t : ℝ}
    (ha : HasDerivAt a da t) :
    HasDerivAt (fun s => population (a s)) (2 * (star (a t) * da).re) t := by
  have hr := (hasDerivAt_re ha).mul (hasDerivAt_re ha)
  have hi := (hasDerivAt_im ha).mul (hasDerivAt_im ha)
  convert hr.add hi using 1 <;> try rfl
  simp [mul_re]
  ring

private theorem velocity_population (ω κ : ℝ) (a b : ℂ) :
    2 * (star a * velocity ω κ a b).re = -2 * κ * (coherence a b).im := by
  simp [velocity, coherence, mul_re, mul_im]
  ring

theorem population_transfer {h EL ER K t : ℝ} {a b : ℝ → ℂ}
    (hab : CoupledAt h EL ER K a b t) :
    HasDerivAt (fun s => population (a s)) (-transferCurrent h K (a t) (b t)) t ∧
    HasDerivAt (fun s => population (b s)) (transferCurrent h K (a t) (b t)) t := by
  constructor
  · convert population_hasDerivAt hab.1 using 1
    rw [velocity_population]
    simp [transferCurrent]
  · convert population_hasDerivAt hab.2 using 1
    rw [velocity_population]
    simp [transferCurrent, coherence, mul_im]; ring

theorem total_population_hasDerivAt {h EL ER K t : ℝ} {a b : ℝ → ℂ}
    (hab : CoupledAt h EL ER K a b t) :
    HasDerivAt (fun s => population (a s) + population (b s)) 0 t := by
  convert (population_transfer hab).1.add (population_transfer hab).2 using 1 <;>
    first | rfl | simp

theorem total_population_conserved {h EL ER K : ℝ} {a b : ℝ → ℂ}
    (hab : ∀ t, CoupledAt h EL ER K a b t) (s t : ℝ) :
    population (a s) + population (b s) = population (a t) + population (b t) :=
  is_const_of_deriv_eq_zero
    (fun u => (total_population_hasDerivAt (hab u)).differentiableAt)
    (fun u => (total_population_hasDerivAt (hab u)).deriv) s t

private theorem velocity_phase (ω κ : ℝ) (a b : ℂ) (ha : a ≠ 0) :
    (velocity ω κ a b / a).im = -ω + κ * (coherence a b).re / population a := by
  have hn : normSq a ≠ 0 := ne_of_gt (normSq_pos.mpr ha)
  simp [velocity, coherence, population, div_im, mul_re, mul_im]
  field_simp
  simp only [normSq_apply]
  ring

theorem arg_hasDerivAt {a : ℝ → ℂ} {da : ℂ} {t : ℝ}
    (ha : HasDerivAt a da t) (hc : a t ∈ slitPlane) :
    HasDerivAt (fun s => (a s).arg) (da / a t).im t := by
  simpa only [log_im] using hasDerivAt_im (ha.clog_real hc)

theorem relative_phase_hasDerivAt {h EL ER K t : ℝ} {a b : ℝ → ℂ}
    (hab : CoupledAt h EL ER K a b t)
    (ha : a t ∈ slitPlane) (hb : b t ∈ slitPlane) :
    HasDerivAt (fun s => (b s).arg - (a s).arg)
      ((EL - ER) / h + (K / h) * (coherence (a t) (b t)).re *
        (1 / population (b t) - 1 / population (a t))) t := by
  convert (arg_hasDerivAt hab.2 hb).sub (arg_hasDerivAt hab.1 ha) using 1
  rw [velocity_phase _ _ _ _ (slitPlane_ne_zero hb),
    velocity_phase _ _ _ _ (slitPlane_ne_zero ha)]
  simp [coherence, mul_re]
  ring

theorem balanced_relative_phase {h EL ER K t : ℝ} {a b : ℝ → ℂ}
    (hab : CoupledAt h EL ER K a b t) (ha : a t ∈ slitPlane) (hb : b t ∈ slitPlane)
    (heq : population (a t) = population (b t)) :
    HasDerivAt (fun s => (b s).arg - (a s).arg) ((EL - ER) / h) t := by
  simpa only [heq, sub_self, mul_zero, add_zero] using relative_phase_hasDerivAt hab ha hb

noncomputable def polar (r θ : ℝ) : ℂ := (r * Real.cos θ : ℝ) + (r * Real.sin θ : ℝ) * I

@[simp] theorem polar_re (r θ : ℝ) : (polar r θ).re = r * Real.cos θ := by
  simp only [polar, add_re, ofReal_re, ofReal_im, mul_re, I_re, I_im]
  ring

@[simp] theorem polar_im (r θ : ℝ) : (polar r θ).im = r * Real.sin θ := by
  simp only [polar, add_im, ofReal_re, ofReal_im, mul_im, I_re, I_im]
  ring

@[simp] theorem population_polar (r θ : ℝ) : population (polar r θ) = r ^ 2 := by
  simp only [population, normSq_apply, polar_re, polar_im]
  calc
    _ = r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = r ^ 2 := by rw [Real.sin_sq_add_cos_sq]; ring

theorem coherence_polar (r s θ φ : ℝ) :
    (coherence (polar r θ) (polar s φ)).re = r * s * Real.cos (φ - θ) ∧
    (coherence (polar r θ) (polar s φ)).im = r * s * Real.sin (φ - θ) := by
  simp only [coherence, mul_re, mul_im, star_def, conj_re, conj_im, polar_re, polar_im,
    Real.cos_sub, Real.sin_sub]
  constructor <;> ring

theorem sinusoidal_current (h K r s θ φ : ℝ) :
    transferCurrent h K (polar r θ) (polar s φ) =
      2 * (K / h) * r * s * Real.sin (φ - θ) := by
  rw [transferCurrent, (coherence_polar r s θ φ).2]
  ring

theorem polar_phase_correction (h K r s θ φ : ℝ) (hr : r ≠ 0) (hs : s ≠ 0) :
    (K / h) * (coherence (polar r θ) (polar s φ)).re *
        (1 / population (polar s φ) - 1 / population (polar r θ)) =
      (K / h) * (r ^ 2 - s ^ 2) / (r * s) * Real.cos (φ - θ) := by
  rw [(coherence_polar r s θ φ).1, population_polar, population_polar]
  field_simp

noncomputable def resonant (a₀ b₀ : ℂ) (t : ℝ) : ℂ :=
  (Real.cos t : ℂ) * a₀ + I * (Real.sin t : ℂ) * b₀

@[simp] theorem resonant_zero (a₀ b₀ : ℂ) : resonant a₀ b₀ 0 = a₀ := by
  simp [resonant]

theorem resonant_hasDerivAt (a₀ b₀ : ℂ) (t : ℝ) :
    HasDerivAt (resonant a₀ b₀) (I * resonant b₀ a₀ t) t := by
  convert ((Real.hasDerivAt_cos t).ofReal_comp.mul_const a₀).add
    (((Real.hasDerivAt_sin t).ofReal_comp.const_mul I).mul_const b₀) using 1 <;> try rfl
  simp [resonant]
  ring_nf
  simp [I_sq, sub_eq_add_neg]

theorem resonant_solution (a₀ b₀ : ℂ) (t : ℝ) :
    CoupledAt 1 0 0 1 (resonant a₀ b₀) (resonant b₀ a₀) t := by
  constructor <;> simpa [velocity] using resonant_hasDerivAt _ _ t

theorem populated_transfer_example :
    CoupledAt 1 0 0 1 (resonant 1 I) (resonant I 1) 0 ∧
    population (resonant 1 I 0) = 1 ∧ population (resonant I 1 0) = 1 ∧
    transferCurrent 1 1 (resonant 1 I 0) (resonant I 1 0) = 2 := by
  refine ⟨resonant_solution _ _ _, ?_⟩
  norm_num [population, transferCurrent, coherence, normSq_apply]

theorem zero_transfer_controls (h K : ℝ) (a b : ℂ) :
    transferCurrent h 0 a b = 0 ∧
    ((coherence a b).im = 0 → transferCurrent h K a b = 0) := by
  constructor
  · simp [transferCurrent]
  · intro hc
    simp [transferCurrent, hc]

theorem imbalance_counterexample :
    CoupledAt 1 0 0 1 (resonant 1 2) (resonant 2 1) 0 ∧
    population (resonant 1 2 0) = 1 ∧ population (resonant 2 1 0) = 4 ∧
    HasDerivAt (fun t => (resonant 2 1 t).arg - (resonant 1 2 t).arg) (-3 / 2) 0 := by
  refine ⟨resonant_solution _ _ _, ?_, ?_, ?_⟩
  · norm_num [population, normSq_apply]
  · norm_num [population, normSq_apply]
  · have ha : resonant 1 2 0 ∈ slitPlane := by simp [slitPlane]
    have hb : resonant 2 1 0 ∈ slitPlane := by simp [slitPlane]
    convert relative_phase_hasDerivAt (resonant_solution 1 2 0) ha hb using 1
    norm_num [population, coherence, normSq_apply]

theorem unconditional_affine_phase_fails :
    ¬ HasDerivAt (fun t => (resonant 2 1 t).arg - (resonant 1 2 t).arg) 0 0 := by
  intro hz
  have heq := imbalance_counterexample.2.2.2.unique hz
  norm_num at heq

theorem empty_mode_control (h K : ℝ) (a : ℂ) :
    transferCurrent h K a 0 = 0 ∧ (0 : ℂ) ∉ slitPlane := by
  simp [transferCurrent, coherence, slitPlane]

example (t : ℝ) : CoupledAt 1 0 0 0 (fun _ => 1) (fun _ => I) t := by
  constructor <;> simpa [velocity] using hasDerivAt_const t (_ : ℂ)

example : transferCurrent 1 1 (resonant 1 2 0) (resonant 2 1 0) = 0 := by
  norm_num [transferCurrent, coherence]

end PhysProof.CondensedMatter.JosephsonTwoMode

assert_pure_kernel PhysProof.CondensedMatter.JosephsonTwoMode.schrodinger_form
assert_pure_kernel PhysProof.CondensedMatter.JosephsonTwoMode.population_transfer
assert_pure_kernel PhysProof.CondensedMatter.JosephsonTwoMode.total_population_conserved
assert_pure_kernel PhysProof.CondensedMatter.JosephsonTwoMode.relative_phase_hasDerivAt
assert_pure_kernel PhysProof.CondensedMatter.JosephsonTwoMode.balanced_relative_phase
assert_pure_kernel PhysProof.CondensedMatter.JosephsonTwoMode.sinusoidal_current
assert_pure_kernel PhysProof.CondensedMatter.JosephsonTwoMode.polar_phase_correction
assert_pure_kernel PhysProof.CondensedMatter.JosephsonTwoMode.resonant_solution
assert_pure_kernel PhysProof.CondensedMatter.JosephsonTwoMode.populated_transfer_example
assert_pure_kernel PhysProof.CondensedMatter.JosephsonTwoMode.zero_transfer_controls
assert_pure_kernel PhysProof.CondensedMatter.JosephsonTwoMode.imbalance_counterexample
assert_pure_kernel PhysProof.CondensedMatter.JosephsonTwoMode.unconditional_affine_phase_fails

assert_pure_kernel PhysProof.CondensedMatter.JosephsonTwoMode.empty_mode_control
