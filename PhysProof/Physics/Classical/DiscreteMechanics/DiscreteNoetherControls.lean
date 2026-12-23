import Mathlib.Analysis.Calculus.Deriv.Abs
import PhysProof.Physics.Classical.DiscreteMechanics.DiscreteNoether

/-! Discrete Noether Controls — Momentum is lost without the discrete Euler-Lagrange equation and after the last solved step. At a kink its formula jumps, because `fderiv` is 0 where no derivative exists. -/

namespace PhysProof.DiscreteMechanics

open Filter Topology

private noncomputable def springLagrangian : DiscreteLagrangian ℝ := fun x y => (y - x) ^ 2

private noncomputable def springTranslation : DiscreteSymmetry springLagrangian where
  flow s q := q + s
  flow_zero q := add_zero q
  flow_diff q := by fun_prop
  invariant s q₀ q₁ := by simp only [springLagrangian]; ring

private theorem hasDerivAt_spring_right (x y : ℝ) :
    HasDerivAt (fun t => springLagrangian x t) (2 * (y - x)) y := by
  simpa [springLagrangian] using ((hasDerivAt_id y).sub_const x).fun_pow 2

private theorem hasDerivAt_spring_left (x y : ℝ) :
    HasDerivAt (fun t => springLagrangian t y) (-(2 * (y - x))) x := by
  simpa [springLagrangian] using ((hasDerivAt_id x).const_sub y).fun_pow 2

private theorem spring_momentum (x y : ℝ) :
    discreteNoetherMomentum springLagrangian springTranslation.generator x y = 2 * (y - x) := by
  have hgen : springTranslation.generator y = 1 := ((hasDerivAt_id (0 : ℝ)).const_add y).deriv
  unfold discreteNoetherMomentum D2
  rw [hgen, fderiv_apply_one_eq_deriv]
  exact (hasDerivAt_spring_right x y).deriv

private theorem spring_differentiable (p : ℝ × ℝ) :
    DifferentiableAt ℝ (Function.uncurry springLagrangian) p := by
  unfold springLagrangian
  fun_prop

theorem discrete_noether_telescoping_needs_eulerLagrange : ¬ ∀ {Q : Type} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] {Ld : DiscreteLagrangian Q} (sym : DiscreteSymmetry Ld) (N : ℕ)
    (q : ℕ → Q),
    (∀ k ≤ N, DifferentiableAt ℝ (Function.uncurry Ld) (q k, q (k + 1))) →
    ∀ k ≤ N, discreteNoetherMomentum Ld sym.generator (q k) (q (k + 1)) =
      discreteNoetherMomentum Ld sym.generator (q 0) (q 1) := by
  intro h
  have h1 := h springTranslation 1 (fun n => (n : ℝ) ^ 2)
    (fun _ _ => spring_differentiable _) 1 le_rfl
  rw [spring_momentum, spring_momentum] at h1
  norm_num at h1

theorem discrete_noether_telescoping_needs_range : ¬ ∀ {Q : Type} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] {Ld : DiscreteLagrangian Q} (sym : DiscreteSymmetry Ld) (N : ℕ)
    (q : ℕ → Q), IsDiscreteEulerLagrange Ld N q →
    (∀ k ≤ N, DifferentiableAt ℝ (Function.uncurry Ld) (q k, q (k + 1))) →
    ∀ k : ℕ, discreteNoetherMomentum Ld sym.generator (q k) (q (k + 1)) =
      discreteNoetherMomentum Ld sym.generator (q 0) (q 1) := by
  intro h
  have hEL : IsDiscreteEulerLagrange springLagrangian 1
      (fun n => if n ≤ 2 then (n : ℝ) else 4) := by
    intro k hk
    obtain rfl : k = 0 := by omega
    ext
    change fderiv ℝ (fun t => springLagrangian _ t) _ 1 +
      fderiv ℝ (fun t => springLagrangian t _) _ 1 = 0
    rw [fderiv_apply_one_eq_deriv, fderiv_apply_one_eq_deriv,
      (hasDerivAt_spring_right _ _).deriv, (hasDerivAt_spring_left _ _).deriv]
    norm_num
  have h1 := h springTranslation 1 _ hEL (fun _ _ => spring_differentiable _) 2
  rw [spring_momentum, spring_momentum] at h1
  norm_num at h1

noncomputable def kinkedLagrangian : DiscreteLagrangian ℂ := fun x y => (y - x).re + |x.im| + |y.im|

private theorem not_differentiable_kink (f : ℂ → ℝ) (hf : DifferentiableAt ℝ f 0) :
    ¬ DifferentiableAt ℝ (fun y : ℂ => f y + |y.im|) 0 := by
  intro h
  let L : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I
  have h0 : L 0 = 0 := map_zero L
  have h1 : DifferentiableAt ℝ (fun y : ℂ => |y.im|) 0 :=
    (h.sub hf).congr_of_eventuallyEq (Eventually.of_forall fun y => by simp)
  have h2 : DifferentiableAt ℝ ((fun y : ℂ => |y.im|) ∘ L) 0 :=
    DifferentiableAt.comp (0 : ℝ) (by rw [h0]; exact h1) L.differentiableAt
  have h3 : ((fun y : ℂ => |y.im|) ∘ L) = fun t : ℝ => |t| := by
    funext t
    simp [L]
  rw [h3] at h2
  exact not_differentiableAt_abs_zero h2

theorem discrete_noether_telescoping_needs_differentiability : ¬ ∀ {Q : Type}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] {Ld : DiscreteLagrangian Q}
    (sym : DiscreteSymmetry Ld) (N : ℕ) (q : ℕ → Q), IsDiscreteEulerLagrange Ld N q →
    ∀ k ≤ N, discreteNoetherMomentum Ld sym.generator (q k) (q (k + 1)) =
      discreteNoetherMomentum Ld sym.generator (q 0) (q 1) := by
  intro h
  let sym : DiscreteSymmetry kinkedLagrangian :=
    { flow := fun s q => q + (s : ℂ)
      flow_zero := fun q => by simp
      flow_diff := fun q => (Complex.ofRealCLM.differentiableAt).const_add q
      invariant := fun s q₀ q₁ => by simp [kinkedLagrangian] }
  have hgen : ∀ q, sym.generator q = 1 := fun q => by
    have h1 : HasDerivAt (fun s : ℝ => q + (s : ℂ)) 1 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add q
    exact h1.deriv
  have hD2 : ∀ x, D2 kinkedLagrangian x 0 = 0 := fun x => by
    unfold D2
    refine fderiv_zero_of_not_differentiableAt fun hd => ?_
    exact not_differentiable_kink (fun y => (y - x).re + |x.im|)
      ((Complex.reCLM.differentiableAt.comp (0 : ℂ)
        (differentiableAt_id.sub_const x)).add_const _) hd
  have hD1 : ∀ y, D1 kinkedLagrangian 0 y = 0 := fun y => by
    unfold D1
    refine fderiv_zero_of_not_differentiableAt fun hd => ?_
    refine not_differentiable_kink (fun x => (y - x).re + |y.im|)
      ((Complex.reCLM.differentiableAt.comp (0 : ℂ)
        (differentiableAt_id.const_sub y)).add_const _)
      (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_))
    simp only [kinkedLagrangian]
    ring
  have hlast : D2 kinkedLagrangian 0 Complex.I 1 = 1 := by
    have hd : HasFDerivAt (fun y : ℂ => kinkedLagrangian 0 y) (Complex.reCLM + Complex.imCLM)
        Complex.I := by
      have h1 : HasFDerivAt (fun y : ℂ => y.re + y.im) (Complex.reCLM + Complex.imCLM)
          Complex.I := Complex.reCLM.hasFDerivAt.add Complex.imCLM.hasFDerivAt
      refine h1.congr_of_eventuallyEq ?_
      have h2 : ∀ᶠ y : ℂ in 𝓝 Complex.I, 0 < y.im :=
        (Complex.continuous_im.tendsto _).eventually (lt_mem_nhds (by simp))
      filter_upwards [h2] with y hy
      simp [kinkedLagrangian, abs_of_pos hy]
    unfold D2
    rw [hd.fderiv]
    simp
  let q : ℕ → ℂ := fun n => if n ≤ 1 then 0 else Complex.I
  have hq0 : q 0 = 0 := by simp [q]
  have hq1 : q 1 = 0 := by simp [q]
  have hq2 : q 2 = Complex.I := by simp [q]
  have hEL : IsDiscreteEulerLagrange kinkedLagrangian 1 q := by
    intro k hk
    obtain rfl : k = 0 := by omega
    change D2 kinkedLagrangian (q 0) (q 1) + D1 kinkedLagrangian (q 1) (q 2) = 0
    rw [hq1, hD2, hD1, add_zero]
  have h1 := h sym 1 q hEL 1 le_rfl
  change discreteNoetherMomentum kinkedLagrangian sym.generator (q 1) (q 2) = _ at h1
  unfold discreteNoetherMomentum at h1
  rw [hgen, hgen, hq0, hq1, hq2, hlast, hD2] at h1
  simp at h1

assert_pure_kernel discrete_noether_telescoping_needs_eulerLagrange
assert_pure_kernel discrete_noether_telescoping_needs_range
assert_pure_kernel discrete_noether_telescoping_needs_differentiability

end PhysProof.DiscreteMechanics
