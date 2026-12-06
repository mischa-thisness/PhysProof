import PhysProof.Analysis.UnboundedOperator.PhaseMultiplicationOnL2
import PhysProof.Analysis.MargolusLevitinBound
import PhysProof.Axioms.MathLibDebt
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import PhysProof.Util.AssertPureKernel

/-! Orthogonalizing evolution from a positive energy distribution — An arbitrary probability measure on the nonnegative energy axis, with finite first moment. -/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

namespace PhysProof.OrthogonalizingSpectralEvolution

def phase (hbar t ε : ℝ) : ℂ :=
  Complex.exp (-Complex.I * ((t * ε / hbar : ℝ) : ℂ))

theorem phase_eq_phaseSymbol (hbar t ε : ℝ) :
    phase hbar t ε = UnboundedOperator.phaseSymbol (fun x : ℝ => -x / hbar) t ε := by
  unfold phase UnboundedOperator.phaseSymbol
  congr 1
  push_cast
  ring

@[simp] theorem phase_norm (hbar t ε : ℝ) : ‖phase hbar t ε‖ = 1 := by
  rw [phase_eq_phaseSymbol]
  exact UnboundedOperator.phaseSymbol_norm _ _ _

theorem measurable_phase (hbar t : ℝ) : Measurable (phase hbar t) := by
  unfold phase
  fun_prop

theorem integrable_phase (μ : Measure ℝ) [IsFiniteMeasure μ] (hbar t : ℝ) :
    Integrable (phase hbar t) μ := by
  apply (integrable_const (1 : ℝ)).mono' (measurable_phase hbar t).aestronglyMeasurable
  exact ae_of_all _ fun ε => (phase_norm hbar t ε).le

def amplitude (μ : Measure ℝ) (hbar t : ℝ) : ℂ := ∫ ε, phase hbar t ε ∂μ

def Witness (hbar E τ : ℝ) : Prop :=
  ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ ε ∂μ, 0 ≤ ε) ∧
    Integrable (fun ε : ℝ => ε) μ ∧ (∫ ε, ε ∂μ) = E ∧ amplitude μ hbar τ = 0

section HilbertModel
variable (μ : Measure ℝ)

def state [IsProbabilityMeasure μ] : Lp ℂ 2 μ := Lp.const 2 μ 1

@[simp] theorem state_norm [IsProbabilityMeasure μ] : ‖state μ‖ = 1 := by
  simp [state, Lp.norm_const, measureReal_def]

def evolution (hbar t : ℝ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  UnboundedOperator.phaseL2 (fun ε : ℝ => -ε / hbar) (by fun_prop) t

theorem evolution_coeFn (hbar t : ℝ) (f : Lp ℂ 2 μ) :
    evolution μ hbar t f =ᵐ[μ] fun ε => phase hbar t ε * f ε := by
  simpa only [evolution, phase_eq_phaseSymbol] using
    UnboundedOperator.phaseL2_coeFn (μ := μ) (fun ε : ℝ => -ε / hbar)
      (by fun_prop) t f

theorem evolution_isometry (hbar t : ℝ) : Isometry (evolution μ hbar t) :=
  UnboundedOperator.isometry_phaseL2 _ _ _

@[simp] theorem evolution_zero (hbar : ℝ) (f : Lp ℂ 2 μ) :
    evolution μ hbar 0 f = f := UnboundedOperator.phaseL2_zero _ _ _

theorem evolution_add (hbar s t : ℝ) (f : Lp ℂ 2 μ) :
    evolution μ hbar (s + t) f = evolution μ hbar s (evolution μ hbar t f) :=
  UnboundedOperator.phaseL2_add _ _ _ _ _

@[simp] theorem evolution_neg_apply (hbar t : ℝ) (f : Lp ℂ 2 μ) :
    evolution μ hbar (-t) (evolution μ hbar t f) = f :=
  UnboundedOperator.phaseL2_neg_apply _ _ _ _

theorem evolution_surjective (hbar t : ℝ) : Function.Surjective (evolution μ hbar t) := by
  intro f
  refine ⟨evolution μ hbar (-t) f, ?_⟩
  rw [← evolution_add, add_neg_cancel, evolution_zero]

def unitaryEvolution (hbar t : ℝ) : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (evolution μ hbar t).toLinearMap
      norm_map' := UnboundedOperator.phaseL2_norm _ _ _ }
    (evolution_surjective μ hbar t)

@[simp] theorem unitaryEvolution_apply (hbar t : ℝ) (f : Lp ℂ 2 μ) :
    unitaryEvolution μ hbar t f = evolution μ hbar t f := rfl

theorem evolution_stronglyContinuous (hbar : ℝ) (f : Lp ℂ 2 μ) :
    Continuous (fun t => evolution μ hbar t f) :=
  UnboundedOperator.continuous_phaseL2_apply _ _ _

theorem state_overlap [IsProbabilityMeasure μ] (hbar t : ℝ) :
    inner ℂ (state μ) (evolution μ hbar t (state μ)) = amplitude μ hbar t := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const 2 μ (1 : ℂ), evolution_coeFn μ hbar t (state μ)]
    with ε hc he
  change state μ ε = 1 at hc
  simp [he, hc]

theorem state_meanEnergy [IsProbabilityMeasure μ] :
    (∫ ε, ε * ‖state μ ε‖ ^ 2 ∂μ) = ∫ ε, ε ∂μ := by
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const 2 μ (1 : ℂ)] with ε hc
  change state μ ε = 1 at hc
  simp [hc]

end HilbertModel

@[simp] theorem amplitude_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] (hbar : ℝ) :
    amplitude μ hbar 0 = 1 := by simp [amplitude, phase]

theorem not_witness_zero_time (hbar E : ℝ) : ¬ Witness hbar E 0 := by
  rintro ⟨μ, hμ, _, _, _, horth⟩
  letI : IsProbabilityMeasure μ := hμ
  simp at horth

theorem amplitude_re (μ : Measure ℝ) [IsFiniteMeasure μ] (hbar t : ℝ) :
    (amplitude μ hbar t).re = ∫ ε, Real.cos (t * ε / hbar) ∂μ := by
  calc
    _ = ∫ ε, (phase hbar t ε).re ∂μ :=
      (Complex.reCLM.integral_comp_comm (integrable_phase μ hbar t)).symm
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun ε => by
        simp [phase, Complex.exp_re, Complex.mul_re, Complex.mul_im]

theorem amplitude_im (μ : Measure ℝ) [IsFiniteMeasure μ] (hbar t : ℝ) :
    (amplitude μ hbar t).im = -(∫ ε, Real.sin (t * ε / hbar) ∂μ) := by
  calc
    _ = ∫ ε, (phase hbar t ε).im ∂μ :=
      (Complex.imCLM.integral_comp_comm (integrable_phase μ hbar t)).symm
    _ = _ := by
      rw [← integral_neg]
      apply integral_congr_ae
      exact ae_of_all _ fun ε => by
        simp [phase, Complex.exp_im, Complex.mul_re, Complex.mul_im]

theorem cosine_integral_eq_zero (μ : Measure ℝ) [IsFiniteMeasure μ] (hbar t : ℝ)
    (h : amplitude μ hbar t = 0) : (∫ ε, Real.cos (t * ε / hbar) ∂μ) = 0 := by
  rw [← amplitude_re, h]
  rfl

theorem sine_integral_eq_zero (μ : Measure ℝ) [IsFiniteMeasure μ] (hbar t : ℝ)
    (h : amplitude μ hbar t = 0) : (∫ ε, Real.sin (t * ε / hbar) ∂μ) = 0 := by
  have := amplitude_im μ hbar t
  rw [h] at this
  simpa using this.symm

def twoLevelMeasure (E : ℝ) : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac (2 * E)

instance twoLevel_probability (E : ℝ) : IsProbabilityMeasure (twoLevelMeasure E) where
  measure_univ := by simpa [twoLevelMeasure] using ENNReal.inv_two_add_inv_two

theorem integrable_twoLevel {V : Type*} [NormedAddCommGroup V] (E : ℝ) (f : ℝ → V) :
    Integrable f (twoLevelMeasure E) := by
  unfold twoLevelMeasure
  apply Integrable.add_measure
  all_goals exact (integrable_dirac (by simp)).smul_measure (by norm_num)

theorem integral_twoLevel {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V]
    (E : ℝ) (f : ℝ → V) :
    (∫ ε, f ε ∂twoLevelMeasure E) = (1 / 2 : ℝ) • f 0 + (1 / 2 : ℝ) • f (2 * E) := by
  rw [twoLevelMeasure, integral_add_measure]
  · simp [integral_smul_measure]
  all_goals exact (integrable_dirac (by simp)).smul_measure (by norm_num)

theorem twoLevel_nonnegative (E : ℝ) (hE : 0 ≤ E) :
    ∀ᵐ ε ∂twoLevelMeasure E, 0 ≤ ε := by
  rw [twoLevelMeasure, ae_add_measure_iff]
  constructor
  all_goals apply Measure.ae_smul_measure; simp [show 0 ≤ 2 * E from mul_nonneg (by norm_num) hE]

@[simp] theorem twoLevel_mean (E : ℝ) : (∫ ε, ε ∂twoLevelMeasure E) = E := by
  rw [integral_twoLevel]
  simp only [smul_eq_mul]
  ring

theorem twoLevel_amplitude_zero (hbar E : ℝ) (hhbar : hbar ≠ 0) (hE : E ≠ 0) :
    amplitude (twoLevelMeasure E) hbar (Real.pi * hbar / (2 * E)) = 0 := by
  rw [amplitude, integral_twoLevel]
  have he : Real.pi * hbar / (2 * E) * (2 * E) / hbar = Real.pi := by
    field_simp [hhbar, hE]
  simp [phase, he, Complex.exp_neg, Complex.exp_pi_mul_I, mul_comm Complex.I]

theorem twoLevel_witness (hbar E : ℝ) (hhbar : 0 < hbar) (hE : 0 < E) :
    Witness hbar E (Real.pi * hbar / (2 * E)) := by
  refine ⟨twoLevelMeasure E, inferInstance, twoLevel_nonnegative E hE.le,
    integrable_twoLevel E _, twoLevel_mean E, ?_⟩
  exact twoLevel_amplitude_zero hbar E (ne_of_gt hhbar) (ne_of_gt hE)

theorem twoLevel_action (hbar E : ℝ) (hE : E ≠ 0) :
    E * (Real.pi * hbar / (2 * E)) = Real.pi * hbar / 2 := by
  field_simp [hE]

theorem twoLevel_duration_pos (hbar E : ℝ) (hhbar : 0 < hbar) (hE : 0 < E) :
    0 < Real.pi * hbar / (2 * E) := by positivity

theorem twoLevel_states_orthogonal (hbar E : ℝ) (hhbar : hbar ≠ 0) (hE : E ≠ 0) :
    inner ℂ (state (twoLevelMeasure E))
      (evolution (twoLevelMeasure E) hbar (Real.pi * hbar / (2 * E))
        (state (twoLevelMeasure E))) = 0 := by
  rw [state_overlap]
  exact twoLevel_amplitude_zero hbar E hhbar hE

theorem twoLevel_state_moves (hbar E : ℝ) (hhbar : hbar ≠ 0) (hE : E ≠ 0) :
    evolution (twoLevelMeasure E) hbar (Real.pi * hbar / (2 * E))
      (state (twoLevelMeasure E)) ≠ state (twoLevelMeasure E) := by
  intro heq
  have horth := twoLevel_states_orthogonal hbar E hhbar hE
  rw [heq, inner_self_eq_zero] at horth
  have hn := state_norm (twoLevelMeasure E)
  rw [horth, norm_zero] at hn
  norm_num at hn

example : Witness 1 1 (Real.pi / 2) := by
  simpa using twoLevel_witness 1 1 (by norm_num) (by norm_num)

example : (1 : ℝ) * (Real.pi / 2) = Real.pi * 1 / 2 := by ring

example : ¬ Witness 1 1 0 := not_witness_zero_time 1 1

assert_pure_kernel unitaryEvolution
assert_pure_kernel evolution_stronglyContinuous
assert_pure_kernel state_overlap
assert_pure_kernel state_meanEnergy
assert_pure_kernel cosine_integral_eq_zero
assert_pure_kernel sine_integral_eq_zero
assert_pure_kernel twoLevel_witness
assert_pure_kernel twoLevel_action
assert_pure_kernel not_witness_zero_time
assert_pure_kernel twoLevel_duration_pos
assert_pure_kernel twoLevel_states_orthogonal
assert_pure_kernel twoLevel_state_moves

end PhysProof.OrthogonalizingSpectralEvolution

namespace PhysProof.Axioms

def ArisesFromOrthogonalizingEvolution (E τ : ℝ) : Prop :=
  OrthogonalizingSpectralEvolution.Witness reducedPlanckJouleSeconds E τ

structure OrthogonalizingEvolution where
  meanEnergyJoules : ℝ
  durationSeconds : ℝ
  meanEnergyJoules_pos : 0 < meanEnergyJoules
  durationSeconds_pos : 0 < durationSeconds
  arises : ArisesFromOrthogonalizingEvolution meanEnergyJoules durationSeconds

theorem margolus_levitin_action_lower_bound_axiom (e : OrthogonalizingEvolution) :
    e.meanEnergyJoules * e.durationSeconds ≥ piHbarHalfJouleSeconds := by
  rcases e.arises with ⟨μ, hμ, hpos, hint, hmean, horth⟩
  letI : MeasureTheory.IsProbabilityMeasure μ := hμ
  have hbound := Analysis.margolus_levitin_spectral_action_bound μ
    reducedPlanckJouleSeconds e.meanEnergyJoules e.durationSeconds
    reducedPlanckJouleSeconds_pos e.durationSeconds_pos.le hpos hint hmean
    (OrthogonalizingSpectralEvolution.cosine_integral_eq_zero μ _ _ horth)
    (OrthogonalizingSpectralEvolution.sine_integral_eq_zero μ _ _ horth)
  simpa only [pi_mul_reducedPlanck_div_two] using hbound

noncomputable def OrthogonalizingEvolution.twoLevel (E : ℝ) (hE : 0 < E) :
    OrthogonalizingEvolution where
  meanEnergyJoules := E
  durationSeconds := Real.pi * reducedPlanckJouleSeconds / (2 * E)
  meanEnergyJoules_pos := hE
  durationSeconds_pos := OrthogonalizingSpectralEvolution.twoLevel_duration_pos _ _
    reducedPlanckJouleSeconds_pos hE
  arises := OrthogonalizingSpectralEvolution.twoLevel_witness _ _
    reducedPlanckJouleSeconds_pos hE

theorem OrthogonalizingEvolution.twoLevel_action (E : ℝ) (hE : 0 < E) :
    (twoLevel E hE).meanEnergyJoules * (twoLevel E hE).durationSeconds =
      piHbarHalfJouleSeconds := by
  change E * (Real.pi * reducedPlanckJouleSeconds / (2 * E)) = _
  rw [OrthogonalizingSpectralEvolution.twoLevel_action _ _ hE.ne',
    pi_mul_reducedPlanck_div_two]

theorem orthogonalizingEvolution_nonempty : Nonempty OrthogonalizingEvolution :=
  ⟨OrthogonalizingEvolution.twoLevel 1 (by norm_num)⟩

example : (OrthogonalizingEvolution.twoLevel 1 (by norm_num)).meanEnergyJoules = 1 := rfl
example : ¬ ArisesFromOrthogonalizingEvolution 1 0 :=
  OrthogonalizingSpectralEvolution.not_witness_zero_time _ _

assert_no_sorry ArisesFromOrthogonalizingEvolution
assert_no_sorry margolus_levitin_action_lower_bound_axiom
assert_no_sorry OrthogonalizingEvolution.twoLevel
assert_no_sorry OrthogonalizingEvolution.twoLevel_action
assert_no_sorry orthogonalizingEvolution_nonempty
assert_pure_kernel ArisesFromOrthogonalizingEvolution
assert_pure_kernel margolus_levitin_action_lower_bound_axiom
assert_pure_kernel OrthogonalizingEvolution.twoLevel
assert_pure_kernel OrthogonalizingEvolution.twoLevel_action
assert_pure_kernel orthogonalizingEvolution_nonempty

end PhysProof.Axioms
end
