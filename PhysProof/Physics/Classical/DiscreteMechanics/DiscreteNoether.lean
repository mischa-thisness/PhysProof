import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import PhysProof.Physics.Classical.DiscreteMechanics.Variational
import PhysProof.Util.AssertPureKernel

/-! Multi-DOF Discrete Noether — Exact discrete momentum conservation for translation and SO(2). -/

namespace PhysProof.DiscreteMechanics

open PhysProof.Symplectic

structure DiscreteSymmetry {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (Ld : DiscreteLagrangian Q) where
  flow : ℝ → Q → Q
  flow_zero : ∀ q : Q, flow 0 q = q
  flow_diff : ∀ q : Q, DifferentiableAt ℝ (fun s => flow s q) 0
  invariant : ∀ (s : ℝ) (q₀ q₁ : Q), Ld (flow s q₀) (flow s q₁) = Ld q₀ q₁

noncomputable def DiscreteSymmetry.generator {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] {Ld : DiscreteLagrangian Q}
    (sym : DiscreteSymmetry Ld) (q : Q) : Q :=
  deriv (fun s => sym.flow s q) 0

noncomputable def discreteNoetherMomentum {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (Ld : DiscreteLagrangian Q) (ξ : Q → Q) (q₀ q₁ : Q) : ℝ :=
  D2 Ld q₀ q₁ (ξ q₁)

noncomputable def discreteNoetherMomentumMinus {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (Ld : DiscreteLagrangian Q) (ξ : Q → Q) (q₀ q₁ : Q) : ℝ :=
  -(D1 Ld q₀ q₁ (ξ q₀))

theorem discreteSymmetry_infinitesimal_invariance {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] {Ld : DiscreteLagrangian Q}
    (sym : DiscreteSymmetry Ld) (q₀ q₁ : Q)
    (hLd : DifferentiableAt ℝ (Function.uncurry Ld) (q₀, q₁)) :
    D1 Ld q₀ q₁ (sym.generator q₀) + D2 Ld q₀ q₁ (sym.generator q₁) = 0 := by
  have hpair : HasDerivAt (fun s : ℝ => (sym.flow s q₀, sym.flow s q₁))
      (sym.generator q₀, sym.generator q₁) 0 :=
    (sym.flow_diff q₀).hasDerivAt.prodMk (sym.flow_diff q₁).hasDerivAt
  have h0 : (sym.flow 0 q₀, sym.flow 0 q₁) = (q₀, q₁) :=
    Prod.ext (sym.flow_zero q₀) (sym.flow_zero q₁)
  have hf : HasFDerivAt (Function.uncurry Ld)
      (fderiv ℝ (Function.uncurry Ld) (q₀, q₁)) (sym.flow 0 q₀, sym.flow 0 q₁) := by
    rw [h0]; exact hLd.hasFDerivAt
  have hcomp : HasDerivAt (fun s : ℝ => Ld (sym.flow s q₀) (sym.flow s q₁))
      (fderiv ℝ (Function.uncurry Ld) (q₀, q₁) (sym.generator q₀, sym.generator q₁)) 0 := by
    simpa only [Function.comp_def, Function.uncurry] using hf.comp_hasDerivAt 0 hpair
  have hconst : (fun s : ℝ => Ld (sym.flow s q₀) (sym.flow s q₁)) = fun _ => Ld q₀ q₁ :=
    funext fun s => sym.invariant s q₀ q₁
  rw [hconst] at hcomp
  have hzero : fderiv ℝ (Function.uncurry Ld) (q₀, q₁) (sym.generator q₀, sym.generator q₁) = 0 :=
    hcomp.unique (hasDerivAt_const (0 : ℝ) (Ld q₀ q₁))
  rwa [fderiv_uncurry_discreteLagrangian Ld q₀ q₁ _ _ hLd] at hzero

theorem discreteNoetherMomentum_eq_minus {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] {Ld : DiscreteLagrangian Q} {ξ : Q → Q} {q₀ q₁ : Q}
    (hinv : D1 Ld q₀ q₁ (ξ q₀) + D2 Ld q₀ q₁ (ξ q₁) = 0) :
    discreteNoetherMomentum Ld ξ q₀ q₁ = discreteNoetherMomentumMinus Ld ξ q₀ q₁ := by
  unfold discreteNoetherMomentum discreteNoetherMomentumMinus
  linarith

theorem discrete_noether_step_conservation {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] {Ld : DiscreteLagrangian Q} {ξ : Q → Q}
    {q₀ q₁ q₂ : Q}
    (hDEL : D2 Ld q₀ q₁ + D1 Ld q₁ q₂ = 0)
    (hinv₁ : D1 Ld q₁ q₂ (ξ q₁) + D2 Ld q₁ q₂ (ξ q₂) = 0) :
    discreteNoetherMomentum Ld ξ q₁ q₂ = discreteNoetherMomentum Ld ξ q₀ q₁ := by
  have hdel_apply : D2 Ld q₀ q₁ (ξ q₁) + D1 Ld q₁ q₂ (ξ q₁) = 0 := by
    have h := congrArg (fun L : Q →L[ℝ] ℝ => L (ξ q₁)) hDEL
    simpa only [add_apply, zero_apply] using h
  unfold discreteNoetherMomentum
  linarith

theorem discrete_noether_telescoping {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] {Ld : DiscreteLagrangian Q}
    (sym : DiscreteSymmetry Ld) (N : ℕ) (q : ℕ → Q)
    (hDEL : IsDiscreteEulerLagrange Ld N q)
    (hLd : ∀ k ≤ N, DifferentiableAt ℝ (Function.uncurry Ld) (q k, q (k + 1))) :
    ∀ k ≤ N,
      discreteNoetherMomentum Ld sym.generator (q k) (q (k + 1)) =
        discreteNoetherMomentum Ld sym.generator (q 0) (q 1) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ m ih =>
      intro hm
      have hm_lt : m < N := Nat.lt_of_succ_le hm
      have hstep := discrete_noether_step_conservation (hDEL m hm_lt)
        (discreteSymmetry_infinitesimal_invariance sym (q (m + 1)) (q (m + 2)) (hLd (m + 1) hm))
      rw [hstep, ih (Nat.le_of_lt hm_lt)]

def translationSymmetry {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    (h : ℝ) (V : Q → ℝ) (a : Q)
    (hV_invar : ∀ (s : ℝ) (q : Q), V (q + s • a) = V q) :
    DiscreteSymmetry (trapezoidalDiscreteLagrangian h V) where
  flow s q := q + s • a
  flow_zero q := by simp
  flow_diff q := ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add q |>.differentiableAt
  invariant s q₀ q₁ := by
    simp only [trapezoidalDiscreteLagrangian]
    have hsub : (q₁ + s • a) - (q₀ + s • a) = q₁ - q₀ := by abel
    rw [hsub, hV_invar s q₀, hV_invar s q₁]

theorem translationSymmetry_generator {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (h : ℝ) (V : Q → ℝ) (a : Q)
    (hV_invar : ∀ (s : ℝ) (q : Q), V (q + s • a) = V q) (q : Q) :
    (translationSymmetry h V a hV_invar).generator q = a := by
  unfold DiscreteSymmetry.generator translationSymmetry
  have hd : HasDerivAt (fun s : ℝ => q + s • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add q
  exact hd.deriv

theorem discrete_translation_momentum_conservation {n : ℕ}
    (h : ℝ) (hh : h ≠ 0) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (hV : Differentiable ℝ V) (a : EuclideanSpace ℝ (Fin n))
    (hV_invar : ∀ (s : ℝ) (q : EuclideanSpace ℝ (Fin n)), V (q + s • a) = V q)
    (N : ℕ) (q : ℕ → EuclideanSpace ℝ (Fin n))
    (hDEL : IsDiscreteEulerLagrange (trapezoidalDiscreteLagrangian h V) N q) :
    ∀ k ≤ N,
      (1 / h) * inner (𝕜 := ℝ) (q (k + 1) - q k) a =
        (1 / h) * inner (𝕜 := ℝ) (q 1 - q 0) a := by
  set sym := translationSymmetry h V a hV_invar
  have hVa_zero : ∀ x : EuclideanSpace ℝ (Fin n), fderiv ℝ V x a = 0 := by
    intro x
    have hpath : HasDerivAt (fun s : ℝ => x + s • a) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add x
    have hcomp : HasDerivAt (fun s : ℝ => V (x + s • a)) (fderiv ℝ V x a) 0 := by
      have h0 : x + (0 : ℝ) • a = x := by simp
      have hf : HasFDerivAt V (fderiv ℝ V x) (x + (0 : ℝ) • a) := by
        rw [h0]; exact (hV x).hasFDerivAt
      simpa only [Function.comp_def] using hf.comp_hasDerivAt 0 hpath
    have hconst : (fun s : ℝ => V (x + s • a)) = fun _ => V x :=
      funext fun s => hV_invar s x
    rw [hconst] at hcomp
    exact hcomp.unique (hasDerivAt_const (0 : ℝ) (V x))
  have hcons := discrete_noether_telescoping sym N q hDEL
    (fun j _ => trapezoidal_differentiableAt h (q j) (q (j + 1)) (hV (q j)) (hV (q (j + 1))))
  intro k hk
  have hmom := hcons k hk
  unfold discreteNoetherMomentum at hmom
  rw [translationSymmetry_generator, translationSymmetry_generator,
    trapezoidal_D2 h hh (q k) (q (k + 1)) (hV (q (k + 1))) a,
    trapezoidal_D2 h hh (q 0) (q 1) (hV (q 1)) a,
    hVa_zero (q (k + 1)), hVa_zero (q 1)] at hmom
  linarith

noncomputable def rot2D (s : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos s * q.ofLp 0 - Real.sin s * q.ofLp 1,
                  Real.sin s * q.ofLp 0 + Real.cos s * q.ofLp 1]

def rot2DGenerator (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-q.ofLp 1, q.ofLp 0]

theorem rot2D_zero (q : EuclideanSpace ℝ (Fin 2)) : rot2D 0 q = q := by
  ext i
  fin_cases i <;> simp [rot2D]

theorem rot2D_sub (s : ℝ) (q₀ q₁ : EuclideanSpace ℝ (Fin 2)) :
    rot2D s q₁ - rot2D s q₀ = rot2D s (q₁ - q₀) := by
  ext i
  fin_cases i <;> simp [rot2D] <;> ring

theorem rot2D_inner_self (s : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    inner (𝕜 := ℝ) (rot2D s v) (rot2D s v) = inner (𝕜 := ℝ) v v := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_two, rot2D, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsc := Real.sin_sq_add_cos_sq s
  nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)]

theorem rot2D_hasDerivAt_zero (q : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun s : ℝ => rot2D s q) (rot2DGenerator q) 0 := by
  have h0 : HasDerivAt
      (fun s : ℝ => Real.cos s * q.ofLp 0 - Real.sin s * q.ofLp 1)
      (-q.ofLp 1) 0 := by
    have hd := ((Real.hasDerivAt_cos 0).mul_const (q.ofLp 0)).sub
      ((Real.hasDerivAt_sin 0).mul_const (q.ofLp 1))
    refine hd.congr_deriv ?_
    simp
  have h1 : HasDerivAt
      (fun s : ℝ => Real.sin s * q.ofLp 0 + Real.cos s * q.ofLp 1)
      (q.ofLp 0) 0 := by
    have hd := ((Real.hasDerivAt_sin 0).mul_const (q.ofLp 0)).add
      ((Real.hasDerivAt_cos 0).mul_const (q.ofLp 1))
    refine hd.congr_deriv ?_
    simp
  have hpi : HasDerivAt
      (fun s : ℝ => (![Real.cos s * q.ofLp 0 - Real.sin s * q.ofLp 1,
                       Real.sin s * q.ofLp 0 + Real.cos s * q.ofLp 1] : Fin 2 → ℝ))
      (![-q.ofLp 1, q.ofLp 0] : Fin 2 → ℝ) 0 := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using h0
    · simpa using h1
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt
    0 hpi

noncomputable def rotation2DSymmetry (h : ℝ) (V : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hV_radial : ∀ (s : ℝ) (q : EuclideanSpace ℝ (Fin 2)), V (rot2D s q) = V q) :
    DiscreteSymmetry (trapezoidalDiscreteLagrangian h V) where
  flow := rot2D
  flow_zero := rot2D_zero
  flow_diff q := (rot2D_hasDerivAt_zero q).differentiableAt
  invariant s q₀ q₁ := by
    simp only [trapezoidalDiscreteLagrangian, rot2D_sub, rot2D_inner_self,
      hV_radial s q₀, hV_radial s q₁]

noncomputable def discreteAngularMomentum2D (h : ℝ) (q₀ q₁ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / h) * (q₀.ofLp 0 * q₁.ofLp 1 - q₀.ofLp 1 * q₁.ofLp 0)

theorem discrete_rotation_angular_momentum_conservation
    (h : ℝ) (hh : h ≠ 0) (V : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hV : Differentiable ℝ V)
    (hV_radial : ∀ (s : ℝ) (q : EuclideanSpace ℝ (Fin 2)), V (rot2D s q) = V q)
    (N : ℕ) (q : ℕ → EuclideanSpace ℝ (Fin 2))
    (hDEL : IsDiscreteEulerLagrange (trapezoidalDiscreteLagrangian h V) N q) :
    ∀ k ≤ N,
      discreteAngularMomentum2D h (q k) (q (k + 1)) =
        discreteAngularMomentum2D h (q 0) (q 1) := by
  set sym := rotation2DSymmetry h V hV_radial
  have hgen : ∀ x : EuclideanSpace ℝ (Fin 2), sym.generator x = rot2DGenerator x := fun x =>
    (rot2D_hasDerivAt_zero x).deriv
  have hVrot_zero : ∀ x : EuclideanSpace ℝ (Fin 2), fderiv ℝ V x (rot2DGenerator x) = 0 := by
    intro x
    have hcomp : HasDerivAt (fun s : ℝ => V (rot2D s x)) (fderiv ℝ V x (rot2DGenerator x)) 0 := by
      have hf : HasFDerivAt V (fderiv ℝ V x) (rot2D 0 x) := by
        rw [rot2D_zero]; exact (hV x).hasFDerivAt
      simpa only [Function.comp_def] using
        hf.comp_hasDerivAt 0 (rot2D_hasDerivAt_zero x)
    have hconst : (fun s : ℝ => V (rot2D s x)) = fun _ => V x :=
      funext fun s => hV_radial s x
    rw [hconst] at hcomp
    exact hcomp.unique (hasDerivAt_const (0 : ℝ) (V x))
  have hmom_eq : ∀ q₀ q₁ : EuclideanSpace ℝ (Fin 2),
      discreteNoetherMomentum (trapezoidalDiscreteLagrangian h V) sym.generator q₀ q₁ =
        discreteAngularMomentum2D h q₀ q₁ := by
    intro q₀ q₁
    unfold discreteNoetherMomentum discreteAngularMomentum2D
    rw [hgen q₁, trapezoidal_D2 h hh q₀ q₁ (hV q₁) (rot2DGenerator q₁), hVrot_zero q₁]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two, rot2DGenerator, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.sub_apply]
    ring
  have hcons := discrete_noether_telescoping sym N q hDEL
    (fun j _ => trapezoidal_differentiableAt h (q j) (q (j + 1)) (hV (q j)) (hV (q (j + 1))))
  intro k hk
  rw [← hmom_eq (q k) (q (k + 1)), ← hmom_eq (q 0) (q 1)]
  exact hcons k hk

end PhysProof.DiscreteMechanics

namespace PhysProof.DiscreteMechanics
assert_pure_kernel discreteSymmetry_infinitesimal_invariance
assert_pure_kernel discreteNoetherMomentum_eq_minus
assert_pure_kernel discrete_noether_step_conservation
assert_pure_kernel discrete_noether_telescoping
assert_pure_kernel translationSymmetry_generator
assert_pure_kernel discrete_translation_momentum_conservation
assert_pure_kernel rot2D_zero
assert_pure_kernel rot2D_sub
assert_pure_kernel rot2D_inner_self
assert_pure_kernel rot2D_hasDerivAt_zero
assert_pure_kernel discrete_rotation_angular_momentum_conservation
end PhysProof.DiscreteMechanics
