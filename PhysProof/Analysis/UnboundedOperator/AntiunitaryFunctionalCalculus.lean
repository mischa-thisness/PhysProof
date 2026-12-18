import PhysProof.Analysis.UnboundedOperator.AntiunitaryConjugation
import PhysProof.Analysis.UnboundedOperator.PVMIntegration
import PhysProof.Util.AssertPureKernel

/-! Antiunitary Functional Calculus — Proves Θ (∫ f dE) Θ = ∫ f̄ d(ΘEΘ) for the in-house bounded functional calculus at the CONTINUOUS grade. -/

noncomputable section

namespace PhysProof

open Filter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace ProjectionValuedMeasure

theorem stepApprox_congr_proj {E₁ E₂ : ProjectionValuedMeasure H}
    (h : ∀ S : Set ℝ, E₁.proj S = E₂.proj S) (f : ℝ → ℂ) (n : ℕ) :
    stepApprox E₁ f n = stepApprox E₂ f n := by
  unfold stepApprox
  exact Finset.sum_congr rfl fun k _ => by simp only [h]

theorem stepApprox_congr_fun (E : ProjectionValuedMeasure H) {f g : ℝ → ℂ}
    (h : ∀ t, f t = g t) (n : ℕ) :
    stepApprox E f n = stepApprox E g n := by
  unfold stepApprox
  exact Finset.sum_congr rfl fun k _ => by simp only [h]

theorem integralBoundedContinuous_congr_proj {E₁ E₂ : ProjectionValuedMeasure H}
    (h : ∀ S : Set ℝ, E₁.proj S = E₂.proj S) (f : ℝ → ℂ)
    (hb : ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C) (hfc : Continuous f) :
    integralBoundedContinuous E₁ f hb hfc = integralBoundedContinuous E₂ f hb hfc := by
  ext x
  have h₁ := integralBoundedContinuous_tendsto_stepApprox E₁ f hb hfc x
  have h₂ := integralBoundedContinuous_tendsto_stepApprox E₂ f hb hfc x
  have hstep : (fun n => (stepApprox E₁ f n) x) = fun n => (stepApprox E₂ f n) x := by
    funext n; rw [stepApprox_congr_proj h]
  rw [hstep] at h₁
  exact tendsto_nhds_unique h₁ h₂

theorem integralBoundedContinuous_congr_fun (E : ProjectionValuedMeasure H)
    {f g : ℝ → ℂ} (h : ∀ t, f t = g t)
    (hbf : ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C) (hfc : Continuous f)
    (hbg : ∃ C : ℝ, ∀ t : ℝ, ‖g t‖ ≤ C) (hgc : Continuous g) :
    integralBoundedContinuous E f hbf hfc = integralBoundedContinuous E g hbg hgc := by
  ext x
  have h₁ := integralBoundedContinuous_tendsto_stepApprox E f hbf hfc x
  have h₂ := integralBoundedContinuous_tendsto_stepApprox E g hbg hgc x
  have hstep : (fun n => (stepApprox E f n) x) = fun n => (stepApprox E g n) x := by
    funext n; rw [stepApprox_congr_fun E h]
  rw [hstep] at h₁
  exact tendsto_nhds_unique h₁ h₂

end ProjectionValuedMeasure

namespace AntiunitaryInvolution

open ProjectionValuedMeasure

variable (Θ : AntiunitaryInvolution H)

theorem stepApprox_conj (E : ProjectionValuedMeasure H) (f : ℝ → ℂ) (n : ℕ) (x : H) :
    Θ.toFun ((stepApprox E f n) (Θ.toFun x)) =
    (stepApprox (Θ.conjPVM E) (fun t => starRingEnd ℂ (f t)) n) x := by
  unfold ProjectionValuedMeasure.stepApprox
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  rw [Θ.map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Θ.map_smulc]
  rfl

theorem conjCLM_integralBoundedContinuous (E : ProjectionValuedMeasure H) (f : ℝ → ℂ)
    (hb : ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C) (hfc : Continuous f) :
    Θ.conjCLM (integralBoundedContinuous E f hb hfc) =
    integralBoundedContinuous (Θ.conjPVM E) (fun t => starRingEnd ℂ (f t))
      (conj_bdd hb) (continuous_star.comp hfc) := by
  ext x
  have h₁ := integralBoundedContinuous_tendsto_stepApprox E f hb hfc (Θ.toFun x)
  have h₂ := integralBoundedContinuous_tendsto_stepApprox (Θ.conjPVM E)
    (fun t => starRingEnd ℂ (f t)) (conj_bdd hb) (continuous_star.comp hfc) x
  have h₁' := (Θ.continuous.tendsto _).comp h₁
  simp only [Function.comp_def] at h₁'
  have hEq : (fun n => Θ.toFun ((stepApprox E f n) (Θ.toFun x))) =
      fun n => (stepApprox (Θ.conjPVM E) (fun t => starRingEnd ℂ (f t)) n) x :=
    funext fun n => Θ.stepApprox_conj E f n x
  rw [hEq] at h₁'
  exact tendsto_nhds_unique h₁' h₂

theorem conjCLM_integralBoundedContinuous_of_fixed (E : ProjectionValuedMeasure H)
    (hfix : ∀ S : Set ℝ, Θ.conjProj (E.proj S) = E.proj S)
    (f : ℝ → ℂ) (hb : ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C) (hfc : Continuous f) :
    Θ.conjCLM (integralBoundedContinuous E f hb hfc) =
    integralBoundedContinuous E (fun t => starRingEnd ℂ (f t))
      (conj_bdd hb) (continuous_star.comp hfc) := by
  rw [Θ.conjCLM_integralBoundedContinuous E f hb hfc]
  exact integralBoundedContinuous_congr_proj (fun S => hfix S) _ _ _

theorem commutes_integralBoundedContinuous_of_fixed (E : ProjectionValuedMeasure H)
    (hfix : ∀ S : Set ℝ, Θ.conjProj (E.proj S) = E.proj S)
    (f : ℝ → ℂ) (hb : ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C) (hfc : Continuous f)
    (hreal : ∀ t, starRingEnd ℂ (f t) = f t) (x : H) :
    Θ.toFun ((integralBoundedContinuous E f hb hfc) x) =
    (integralBoundedContinuous E f hb hfc) (Θ.toFun x) := by
  have h := Θ.conjCLM_integralBoundedContinuous_of_fixed E hfix f hb hfc
  have hfun : integralBoundedContinuous E (fun t => starRingEnd ℂ (f t))
      (conj_bdd hb) (continuous_star.comp hfc) =
      integralBoundedContinuous E f hb hfc :=
    integralBoundedContinuous_congr_fun E hreal _ _ _ _
  rw [hfun] at h
  have hx := congrArg (fun (A : H →L[ℂ] H) => A (Θ.toFun x)) h
  simpa only [conjCLM_apply, Θ.involution] using hx

end AntiunitaryInvolution

assert_pure_kernel ProjectionValuedMeasure.integralBoundedContinuous_congr_proj
assert_pure_kernel ProjectionValuedMeasure.integralBoundedContinuous_congr_fun
assert_pure_kernel AntiunitaryInvolution.conjCLM_integralBoundedContinuous
assert_pure_kernel AntiunitaryInvolution.conjCLM_integralBoundedContinuous_of_fixed
assert_pure_kernel AntiunitaryInvolution.commutes_integralBoundedContinuous_of_fixed

assert_pure_kernel ProjectionValuedMeasure.stepApprox_congr_proj
assert_pure_kernel ProjectionValuedMeasure.stepApprox_congr_fun
assert_pure_kernel AntiunitaryInvolution.stepApprox_conj

example : ∀ t : ℝ, starRingEnd ℂ ((fun _ => (1 : ℂ)) t) = (fun _ => (1 : ℂ)) t :=
  fun _ => by simp

example (Θ : AntiunitaryInvolution H) (E : ProjectionValuedMeasure H)
    (hfix : ∀ S : Set ℝ, Θ.conjProj (E.proj S) = E.proj S) (x : H) :
    Θ.toFun ((ProjectionValuedMeasure.integralBoundedContinuous E (fun _ => (1 : ℂ))
      ⟨1, fun _ => by simp⟩ continuous_const) x) =
    (ProjectionValuedMeasure.integralBoundedContinuous E (fun _ => (1 : ℂ))
      ⟨1, fun _ => by simp⟩ continuous_const) (Θ.toFun x) :=
  Θ.commutes_integralBoundedContinuous_of_fixed E hfix _ _ _ (fun _ => by simp) x

end PhysProof
