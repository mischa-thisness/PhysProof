import PhysProof.Physics.Quantum.HOMMeasurementBridge

/-! An explicit finite detector response for HOM — The quantum state and lossless splitter are unchanged. -/

namespace PhysProof.Quantum.HOMDetectionResponse

noncomputable section
open scoped BigOperators RealInnerProductSpace
open HongOuMandel HOMMeasurementBridge
set_option linter.style.longLine false

variable {d : Type*} [Fintype d] [DecidableEq d]

def inefficientMeasurement (Λ : POVM Bool d) (k : ℝ) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) :
    POVM Bool d where
  mats outcome := if outcome then k • Λ.mats true
    else Λ.mats false + (1 - k) • Λ.mats true
  nonneg outcome := by
    cases outcome
    · exact add_nonneg (Λ.nonneg false) (smul_nonneg (sub_nonneg.mpr hk1) (Λ.nonneg true))
    · exact smul_nonneg hk0 (Λ.nonneg true)
  normalized := by
    have hΛ := Λ.normalized
    simp only [Fintype.sum_bool] at hΛ ⊢
    dsimp
    calc
      _ = Λ.mats false + Λ.mats true := by module
      _ = 1 := by simpa [add_comm] using hΛ

theorem inefficient_true_effect (Λ : POVM Bool d) (k : ℝ)
    (hk0 : 0 ≤ k) (hk1 : k ≤ 1) :
    (inefficientMeasurement Λ k hk0 hk1).mats true = k • Λ.mats true := rfl

theorem inefficient_probability (Λ : POVM Bool d) (k : ℝ)
    (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (ρ : MState d) :
    ((inefficientMeasurement Λ k hk0 hk1).measure ρ true : ℝ) =
      k * (Λ.measure ρ true : ℝ) := by
  change ⟪k • Λ.mats true, ρ.M⟫ = k * ⟪Λ.mats true, ρ.M⟫
  exact HermitianMat.inner_smul_left _ _ _

theorem inefficient_false_probability (Λ : POVM Bool d) (k : ℝ)
    (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (ρ : MState d) :
    ((inefficientMeasurement Λ k hk0 hk1).measure ρ false : ℝ) =
      (Λ.measure ρ false : ℝ) + (1-k) * (Λ.measure ρ true : ℝ) := by
  change ⟪Λ.mats false + (1-k) • Λ.mats true, ρ.M⟫ = _
  rw [HermitianMat.inner_add_left, HermitianMat.inner_smul_left]
  rfl

theorem visibility_same_efficiency (k C D : ℝ) (hk : 0 < k) (hD : 0 < D) :
    1 - (k * C) / (k * D) = 1 - C / D := by
  field_simp

theorem measured_visibility_same_efficiency (Λ : POVM Bool d)
    (k : ℝ) (hk : 0 < k) (hk1 : k ≤ 1) (ρ σ : MState d)
    (hσ : 0 < (Λ.measure σ true : ℝ)) :
    1 - ((inefficientMeasurement Λ k hk.le hk1).measure ρ true : ℝ) /
      ((inefficientMeasurement Λ k hk.le hk1).measure σ true : ℝ) =
      1 - (Λ.measure ρ true : ℝ) / (Λ.measure σ true : ℝ) := by
  rw [inefficient_probability, inefficient_probability]
  exact visibility_same_efficiency k _ _ hk hσ

def coincidenceDetector (k : ℝ) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) :
    POVM Bool (Mode × Mode) := inefficientMeasurement coincidenceMeasurement k hk0 hk1

theorem detected_coincidence_after_channel (k : ℝ) (hk0 : 0 ≤ k) (hk1 : k ≤ 1)
    (t r : ℝ) (h : t ^ 2 + r ^ 2 = 1) (ψ : State) (hψ : totalProbability ψ = 1) :
    ((coincidenceDetector k hk0 hk1).measure
      (splitterChannel t r h (density ψ hψ)) true : ℝ) =
      k * coincidence (evolve t r ψ) := by
  rw [coincidenceDetector, inefficient_probability, coincidence_after_channel]

theorem balanced_detector_response (k : ℝ) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) :
    ((coincidenceDetector k hk0 hk1).measure balancedBosonOutput true : ℝ) = 0 ∧
    ((coincidenceDetector k hk0 hk1).measure balancedDistinguishableOutput true : ℝ) = k/2 := by
  simp only [coincidenceDetector, inefficient_probability, balanced_detector_outputs.1,
    balanced_detector_outputs.2.1]
  constructor <;> ring

def clickWeight (η : ℝ) (click : Bool) : ℝ := if click then η else 1 - η

def independentClicks (η₁ η₂ : ℝ) (h₁ : 0 ≤ η₁ ∧ η₁ ≤ 1) (h₂ : 0 ≤ η₂ ∧ η₂ ≤ 1) :
    ProbDistribution (Bool × Bool) :=
  ProbDistribution.mk' (fun c => clickWeight η₁ c.1 * clickWeight η₂ c.2)
    (by
      intro c
      apply mul_nonneg
      · cases c.1 <;> simp only [clickWeight, Bool.false_eq_true, ↓reduceIte]
        · exact sub_nonneg.mpr h₁.2
        · exact h₁.1
      · cases c.2 <;> simp only [clickWeight, Bool.false_eq_true, ↓reduceIte]
        · exact sub_nonneg.mpr h₂.2
        · exact h₂.1)
    (by simp only [Fintype.sum_prod_type, Fintype.sum_bool, clickWeight,
      Bool.false_eq_true, ↓reduceIte]; ring)

theorem independent_both_click (η₁ η₂ : ℝ)
    (h₁ : 0 ≤ η₁ ∧ η₁ ≤ 1) (h₂ : 0 ≤ η₂ ∧ η₂ ≤ 1) :
    (independentClicks η₁ η₂ h₁ h₂ (true, true) : ℝ) = η₁ * η₂ := rfl

theorem product_efficiency_bounds (η₁ η₂ : ℝ)
    (h₁ : 0 ≤ η₁ ∧ η₁ ≤ 1) (h₂ : 0 ≤ η₂ ∧ η₂ ≤ 1) :
    0 ≤ η₁ * η₂ ∧ η₁ * η₂ ≤ 1 := by
  constructor
  · exact mul_nonneg h₁.1 h₂.1
  · nlinarith [mul_nonneg (sub_nonneg.mpr h₁.2) h₂.1]

theorem independent_detected_probability (η₁ η₂ : ℝ)
    (h₁ : 0 ≤ η₁ ∧ η₁ ≤ 1) (h₂ : 0 ≤ η₂ ∧ η₂ ≤ 1)
    (ρ : MState (Mode × Mode)) :
    ((coincidenceDetector (η₁ * η₂) (product_efficiency_bounds η₁ η₂ h₁ h₂).1
      (product_efficiency_bounds η₁ η₂ h₁ h₂).2).measure ρ true : ℝ) =
      (independentClicks η₁ η₂ h₁ h₂ (true, true) : ℝ) *
        (coincidenceMeasurement.measure ρ true : ℝ) := by
  rw [coincidenceDetector, inefficient_probability, independent_both_click]

theorem detected_polarization_visibility (k : ℝ) (hk : 0 < k) (hk1 : k ≤ 1)
    (t r s : ℝ) (a b : ℂ) (ht : t ^ 2 = 1 / 2) (hr : r ^ 2 = 1 / 2)
    (hs : 2 * s ^ 2 = 1) (hab : Complex.normSq a + Complex.normSq b = 1) :
    1 - ((coincidenceDetector k hk.le hk1).measure
      (polarizedChannel t r (by linarith) (polarizedJointDensity (polarizedInput s a b)
        (polarizedInput_normalized s a b hs hab))).traceLeft true : ℝ) /
      ((coincidenceDetector k hk.le hk1).measure (splitterChannel t r (by linarith)
        (density distinguishableInput distinguishableInput_normalized)) true : ℝ) =
      Complex.normSq a := by
  have hD : 0 < (coincidenceMeasurement.measure (splitterChannel t r (by linarith)
      (density distinguishableInput distinguishableInput_normalized)) true : ℝ) := by
    rw [distinguishable_probability]
    have ht4 : t ^ 4 = (t ^ 2) ^ 2 := by ring
    have hr4 : r ^ 4 = (r ^ 2) ^ 2 := by ring
    rw [ht4, hr4, ht, hr]
    norm_num
  rw [coincidenceDetector, measured_visibility_same_efficiency _ _ hk hk1 _ _ hD]
  exact operational_visibility t r s a b ht hr hs hab

def observedRate (gain background signal : ℝ) : ℝ := gain * signal + background

def observedVisibility (gain background C D : ℝ) : ℝ :=
  1 - observedRate gain background C / observedRate gain background D

theorem observed_reference_pos (gain background D : ℝ)
    (hg : 0 < gain) (hb : 0 ≤ background) (hD : 0 < D) :
    0 < observedRate gain background D := by
  exact add_pos_of_pos_of_nonneg (mul_pos hg hD) hb

theorem background_visibility_formula (gain background C D : ℝ)
    (hg : 0 < gain) (hb : 0 ≤ background) (hD : 0 < D) :
    observedVisibility gain background C D =
      (gain * D / (gain * D + background)) * (1 - C / D) := by
  have hden : gain * D + background ≠ 0 := ne_of_gt (observed_reference_pos _ _ _ hg hb hD)
  unfold observedVisibility observedRate
  field_simp
  ring

theorem background_suppresses_visibility (gain background C D : ℝ)
    (hg : 0 < gain) (hb : 0 ≤ background) (hD : 0 < D) (hCD : C ≤ D) :
    0 ≤ observedVisibility gain background C D ∧
      observedVisibility gain background C D ≤ 1 - C / D := by
  rw [background_visibility_formula _ _ _ _ hg hb hD]
  have hden : 0 < gain * D + background := observed_reference_pos _ _ _ hg hb hD
  have hf0 : 0 ≤ gain * D / (gain * D + background) :=
    div_nonneg (mul_nonneg hg.le hD.le) hden.le
  have hf1 : gain * D / (gain * D + background) ≤ 1 :=
    (div_le_one hden).mpr (le_add_of_nonneg_right hb)
  have hv : 0 ≤ 1 - C / D := sub_nonneg.mpr ((div_le_one hD).mpr hCD)
  constructor
  · exact mul_nonneg hf0 hv
  · exact mul_le_of_le_one_left hv hf1

theorem background_strictly_suppresses_visibility (gain background C D : ℝ)
    (hg : 0 < gain) (hb : 0 < background) (hD : 0 < D) (hCD : C < D) :
    observedVisibility gain background C D < 1 - C / D := by
  rw [background_visibility_formula _ _ _ _ hg hb.le hD]
  have hden : 0 < gain * D + background := observed_reference_pos _ _ _ hg hb.le hD
  have hf : gain * D / (gain * D + background) < 1 :=
    (div_lt_one hden).mpr (lt_add_of_pos_right _ hb)
  have hv : 0 < 1 - C / D := sub_pos.mpr ((div_lt_one hD).mpr hCD)
  nlinarith

theorem zero_background_visibility (gain C D : ℝ) (hg : 0 < gain) (hD : 0 < D) :
    observedVisibility gain 0 C D = 1 - C / D := by
  simpa [observedVisibility, observedRate] using visibility_same_efficiency gain C D hg hD

example : observedVisibility (1/2) (1/4) 0 (1/2) = 1/2 := by
  norm_num [observedVisibility, observedRate]

theorem setting_dependent_response_counterexample :
    (1 - ((coincidenceDetector (1/4) (by norm_num) (by norm_num)).measure
        balancedDistinguishableOutput true : ℝ) /
      ((coincidenceDetector 1 (by norm_num) (by norm_num)).measure
        balancedDistinguishableOutput true : ℝ) = 3/4) ∧
    (1 - (coincidenceMeasurement.measure balancedDistinguishableOutput true : ℝ) /
      (coincidenceMeasurement.measure balancedDistinguishableOutput true : ℝ) = 0) := by
  rw [(balanced_detector_response (1/4) (by norm_num) (by norm_num)).2,
    (balanced_detector_response 1 (by norm_num) (by norm_num)).2,
    balanced_detector_outputs.2.1]
  norm_num

example : ((coincidenceDetector (1/2) (by norm_num) (by norm_num)).measure
    balancedDistinguishableOutput true : ℝ) = 1/4 := by
  rw [(balanced_detector_response (1/2) (by norm_num) (by norm_num)).2]
  norm_num

example : ((coincidenceDetector 0 (by norm_num) (by norm_num)).measure
    balancedDistinguishableOutput true : ℝ) = 0 := by
  rw [(balanced_detector_response 0 (by norm_num) (by norm_num)).2]
  norm_num

end
end PhysProof.Quantum.HOMDetectionResponse

assert_pure_kernel PhysProof.Quantum.HOMDetectionResponse.inefficientMeasurement
assert_pure_kernel PhysProof.Quantum.HOMDetectionResponse.inefficient_probability
assert_pure_kernel PhysProof.Quantum.HOMDetectionResponse.measured_visibility_same_efficiency
assert_pure_kernel PhysProof.Quantum.HOMDetectionResponse.detected_coincidence_after_channel
assert_pure_kernel PhysProof.Quantum.HOMDetectionResponse.balanced_detector_response
assert_pure_kernel PhysProof.Quantum.HOMDetectionResponse.independentClicks
assert_pure_kernel PhysProof.Quantum.HOMDetectionResponse.independent_detected_probability
assert_pure_kernel PhysProof.Quantum.HOMDetectionResponse.detected_polarization_visibility
assert_pure_kernel PhysProof.Quantum.HOMDetectionResponse.background_visibility_formula
assert_pure_kernel PhysProof.Quantum.HOMDetectionResponse.background_suppresses_visibility
assert_pure_kernel PhysProof.Quantum.HOMDetectionResponse.background_strictly_suppresses_visibility
assert_pure_kernel PhysProof.Quantum.HOMDetectionResponse.setting_dependent_response_counterexample
