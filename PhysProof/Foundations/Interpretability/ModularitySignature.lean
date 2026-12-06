import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Modularity Signature (the smoking gun is a chain rule) — The gradient signatures of graph modularity — AI Feynman 2.0, Table 1 — as theorems of real calculus. -/

set_option linter.style.longLine false

namespace PhysProof.Interpretability

theorem separable_necessary (F : ℝ → ℝ) (hF : Differentiable ℝ F) (p : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => F (q.1 + q.2)) p (1, -1) = 0 := by
  have hsum : HasFDerivAt (fun q : ℝ × ℝ => q.1 + q.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_fst.add hasFDerivAt_snd
  have hcomp : HasFDerivAt (fun q : ℝ × ℝ => F (q.1 + q.2))
      ((fderiv ℝ F (p.1 + p.2)).comp
        (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    (hF (p.1 + p.2)).hasFDerivAt.comp p hsum
  rw [hcomp.fderiv]
  simp

theorem separable_slice (f : ℝ × ℝ → ℝ) (hf : Differentiable ℝ f)
    (h : ∀ p, fderiv ℝ f p (1, -1) = 0) (x y : ℝ) : f (x, y) = f (x + y, 0) := by
  have hg : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f (x + y - t, t)) 0 t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => (x + y - t, t)) ((-1 : ℝ), (1 : ℝ)) t :=
      ((hasDerivAt_id' (x := t)).const_sub (x + y)).prodMk (hasDerivAt_id' (x := t))
    have h2 := (hf (x + y - t, t)).hasFDerivAt.comp_hasDerivAt_of_eq t h1 rfl
    have h3 : fderiv ℝ f (x + y - t, t) ((-1 : ℝ), (1 : ℝ)) = 0 := by
      have hneg : ((-1 : ℝ), (1 : ℝ)) = -((1 : ℝ), (-1 : ℝ)) := by simp
      rw [hneg, map_neg, h, neg_zero]
    exact h2.congr_deriv h3
  have hconst := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt)
    (fun t => (hg t).deriv) y 0
  simpa using hconst

theorem separable_sufficient (f : ℝ × ℝ → ℝ) (hf : Differentiable ℝ f)
    (h : ∀ p, fderiv ℝ f p (1, -1) = 0) :
    ∃ F : ℝ → ℝ, ∀ x y, f (x, y) = F (x + y) :=
  ⟨fun s => f (s, 0), fun x y => separable_slice f hf h x y⟩

theorem separable_iff (f : ℝ × ℝ → ℝ) (hf : Differentiable ℝ f) :
    (∀ p, fderiv ℝ f p (1, -1) = 0) ↔
      ∃ F : ℝ → ℝ, Differentiable ℝ F ∧ ∀ x y, f (x, y) = F (x + y) := by
  constructor
  · intro h
    exact ⟨fun s => f (s, 0), hf.comp (differentiable_id.prodMk (differentiable_const 0)),
      fun x y => separable_slice f hf h x y⟩
  · rintro ⟨F, hF, hfF⟩ p
    have hfun : f = fun q : ℝ × ℝ => F (q.1 + q.2) := funext fun q => hfF q.1 q.2
    rw [hfun]
    exact separable_necessary F hF p

theorem difference_symmetry_necessary (F : ℝ → ℝ) (hF : Differentiable ℝ F) (p : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => F (q.1 - q.2)) p (1, 1) = 0 := by
  have hsub : HasFDerivAt (fun q : ℝ × ℝ => q.1 - q.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_fst.sub hasFDerivAt_snd
  have hcomp : HasFDerivAt (fun q : ℝ × ℝ => F (q.1 - q.2))
      ((fderiv ℝ F (p.1 - p.2)).comp
        (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    (hF (p.1 - p.2)).hasFDerivAt.comp p hsub
  rw [hcomp.fderiv]
  simp

theorem compositional_gradient_parallel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → ℝ) (h : E → ℝ) (hg : Differentiable ℝ g) (hh : Differentiable ℝ h) (p v : E) :
    fderiv ℝ (fun x => g (h x)) p v = deriv g (h p) * fderiv ℝ h p v := by
  have hcomp : HasFDerivAt (fun x => g (h x))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv g (h p))).comp (fderiv ℝ h p)) p :=
    (hg (h p)).hasDerivAt.hasFDerivAt.comp p (hh p).hasFDerivAt
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.one_apply, smul_eq_mul]
  ring

theorem compositional_fderiv_eq_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → ℝ) (h : E → ℝ) (hg : Differentiable ℝ g) (hh : Differentiable ℝ h) (p : E) :
    fderiv ℝ (fun x => g (h x)) p = deriv g (h p) • fderiv ℝ h p :=
  ContinuousLinearMap.ext fun v => by
    rw [ContinuousLinearMap.smul_apply, smul_eq_mul]
    exact compositional_gradient_parallel g h hg hh p v

theorem generalized_symmetry_gradient_parallel {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℝ × ℝ → ℝ) (h : E → ℝ) (hg : Differentiable ℝ g)
    (hh : Differentiable ℝ h) (z : ℝ) (p v : E) :
    fderiv ℝ (fun x => g (h x, z)) p v = deriv (fun s => g (s, z)) (h p) * fderiv ℝ h p v :=
  compositional_gradient_parallel (fun s => g (s, z)) h
    (hg.comp (differentiable_id.prodMk (differentiable_const z))) hh p v

theorem multiplicative_separable_necessary (F : ℝ → ℝ) (hF : Differentiable ℝ F) (p : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => F (q.1 * q.2)) p (p.1, -p.2) = 0 := by
  have hmul : HasFDerivAt (fun q : ℝ × ℝ => q.1 * q.2)
      (p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ + p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst.mul hasFDerivAt_snd
  have hcomp : HasFDerivAt (fun q : ℝ × ℝ => F (q.1 * q.2))
      ((fderiv ℝ F (p.1 * p.2)).comp
        (p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ + p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
    (hF (p.1 * p.2)).hasFDerivAt.comp p hmul
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hv : (p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ + p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ)
      (p.1, -p.2) = 0 := by
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', smul_eq_mul]
    ring
  rw [hv, map_zero]

theorem multiplicative_separable_sufficient (f : ℝ × ℝ → ℝ) (hf : Differentiable ℝ f)
    (h : ∀ p : ℝ × ℝ, fderiv ℝ f p (p.1, -p.2) = 0) :
    ∃ F : ℝ → ℝ, ∀ x y : ℝ, 0 < x → 0 < y → f (x, y) = F (x * y) := by
  refine ⟨fun s => f (s, 1), fun x y hx hy => ?_⟩
  have hg : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f (x * Real.exp t, y * Real.exp (-t))) 0 t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => (x * Real.exp t, y * Real.exp (-t)))
        (x * Real.exp t, y * (Real.exp (-t) * -1)) t :=
      ((Real.hasDerivAt_exp t).const_mul x).prodMk ((hasDerivAt_neg' (x := t)).exp.const_mul y)
    have h2 := (hf (x * Real.exp t, y * Real.exp (-t))).hasFDerivAt.comp_hasDerivAt_of_eq t h1 rfl
    have h3 : fderiv ℝ f (x * Real.exp t, y * Real.exp (-t))
        (x * Real.exp t, y * (Real.exp (-t) * -1)) = 0 := by
      have hv : (x * Real.exp t, y * (Real.exp (-t) * -1)) =
          (x * Real.exp t, -(y * Real.exp (-t))) := Prod.ext rfl (by ring)
      rw [hv]
      exact h (x * Real.exp t, y * Real.exp (-t))
    exact h2.congr_deriv h3
  have hconst := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt)
    (fun t => (hg t).deriv) (Real.log y) 0
  simp only [Real.exp_log hy, Real.exp_neg, Real.exp_zero, neg_zero, mul_one,
    mul_inv_cancel₀ hy.ne'] at hconst
  exact hconst.symm

example : fderiv ℝ (fun q : ℝ × ℝ => Real.exp (q.1 + q.2)) (0, 0) (1, -1) = 0 :=
  separable_necessary Real.exp Real.differentiable_exp _

example (p : ℝ × ℝ) : fderiv ℝ (fun q : ℝ × ℝ => Real.exp (q.1 - q.2)) p (1, 1) = 0 :=
  difference_symmetry_necessary Real.exp Real.differentiable_exp p

example : fderiv ℝ (fun q : ℝ × ℝ => Real.exp (q.1 * q.2)) (2, 3) (2, -3) = 0 :=
  multiplicative_separable_necessary Real.exp Real.differentiable_exp (2, 3)

example : ∃ F : ℝ → ℝ, ∀ x y : ℝ, (fun q : ℝ × ℝ => q.1 + q.2) (x, y) = F (x + y) :=
  separable_sufficient (fun q : ℝ × ℝ => q.1 + q.2) (by fun_prop)
    (fun p => separable_necessary (fun s => s) differentiable_id p)

example : fderiv ℝ (fun q : ℝ × ℝ => q.1 * q.2) (1, 0) (1, -1) = -1 := by
  have hmul : HasFDerivAt (fun q : ℝ × ℝ => q.1 * q.2)
      ((1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ + (0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (1, 0) :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((1 : ℝ), (0 : ℝ)))).mul hasFDerivAt_snd
  rw [hmul.fderiv]
  simp

example (p v : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => Real.exp (q.1 + q.2)) p v =
      deriv Real.exp (p.1 + p.2) * fderiv ℝ (fun q : ℝ × ℝ => q.1 + q.2) p v :=
  compositional_gradient_parallel Real.exp (fun q : ℝ × ℝ => q.1 + q.2) Real.differentiable_exp
    (by fun_prop) p v

end PhysProof.Interpretability

namespace PhysProof.Interpretability
assert_no_sorry separable_necessary
assert_no_sorry separable_slice
assert_no_sorry separable_sufficient
assert_no_sorry separable_iff
assert_no_sorry difference_symmetry_necessary
assert_no_sorry compositional_gradient_parallel
assert_no_sorry compositional_fderiv_eq_smul
assert_no_sorry generalized_symmetry_gradient_parallel
assert_no_sorry multiplicative_separable_necessary
assert_no_sorry multiplicative_separable_sufficient
assert_pure_kernel separable_necessary
assert_pure_kernel separable_slice
assert_pure_kernel separable_sufficient
assert_pure_kernel separable_iff
assert_pure_kernel difference_symmetry_necessary
assert_pure_kernel compositional_gradient_parallel
assert_pure_kernel compositional_fderiv_eq_smul
assert_pure_kernel generalized_symmetry_gradient_parallel
assert_pure_kernel multiplicative_separable_necessary
assert_pure_kernel multiplicative_separable_sufficient
end PhysProof.Interpretability
