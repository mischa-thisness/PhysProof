import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.InnerProductSpace.Calculus
import PhysProof.Physics.Classical.Symplectic.Integrators
import PhysProof.Util.AssertPureKernel

/-! Discrete Variational Mechanics — Multi-DOF discrete action, DEL equations, and Verlet bridge. -/

namespace PhysProof.DiscreteMechanics

open PhysProof.Symplectic

abbrev DiscreteLagrangian (Q : Type*) := Q → Q → ℝ

def discreteAction {Q : Type*} (Ld : DiscreteLagrangian Q) (N : ℕ) (q : ℕ → Q) : ℝ :=
  ∑ k ∈ Finset.range N, Ld (q k) (q (k + 1))

noncomputable def D1 {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    (Ld : DiscreteLagrangian Q) (q₀ q₁ : Q) : Q →L[ℝ] ℝ :=
  fderiv ℝ (fun x => Ld x q₁) q₀

noncomputable def D2 {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    (Ld : DiscreteLagrangian Q) (q₀ q₁ : Q) : Q →L[ℝ] ℝ :=
  fderiv ℝ (fun y => Ld q₀ y) q₁

noncomputable def discreteMomentumMinus {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (Ld : DiscreteLagrangian Q) (q₀ q₁ : Q) : Q →L[ℝ] ℝ :=
  -(D1 Ld q₀ q₁)

noncomputable def discreteMomentumPlus {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (Ld : DiscreteLagrangian Q) (q₀ q₁ : Q) : Q →L[ℝ] ℝ :=
  D2 Ld q₀ q₁

def IsDiscreteEulerLagrange {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (Ld : DiscreteLagrangian Q) (N : ℕ) (q : ℕ → Q) : Prop :=
  ∀ k < N, D2 Ld (q k) (q (k + 1)) + D1 Ld (q (k + 1)) (q (k + 2)) = 0

theorem isDiscreteEulerLagrange_iff_momentum_match {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (Ld : DiscreteLagrangian Q) (N : ℕ) (q : ℕ → Q) :
    IsDiscreteEulerLagrange Ld N q ↔
      ∀ k < N, discreteMomentumPlus Ld (q k) (q (k + 1)) =
        discreteMomentumMinus Ld (q (k + 1)) (q (k + 2)) := by
  constructor <;> intro h k hk
  · exact eq_neg_of_add_eq_zero_left (h k hk)
  · have hm := h k hk
    unfold discreteMomentumPlus discreteMomentumMinus at hm
    rw [hm, neg_add_cancel]

theorem fderiv_uncurry_discreteLagrangian {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (Ld : DiscreteLagrangian Q) (q₀ q₁ η₀ η₁ : Q)
    (hLd : DifferentiableAt ℝ (Function.uncurry Ld) (q₀, q₁)) :
    fderiv ℝ (Function.uncurry Ld) (q₀, q₁) (η₀, η₁) =
      D1 Ld q₀ q₁ η₀ + D2 Ld q₀ q₁ η₁ := by
  set Φ := Function.uncurry Ld
  have hsplit : (η₀, η₁) = (η₀, (0 : Q)) + ((0 : Q), η₁) := by ext <;> simp
  rw [hsplit, map_add]
  congr 1
  · have h1 : HasFDerivAt (fun x => Ld x q₁)
        ((fderiv ℝ Φ (q₀, q₁)).comp (ContinuousLinearMap.inl ℝ Q Q)) q₀ := by
      have hc := hLd.hasFDerivAt.comp q₀ (hasFDerivAt_prodMk_left (𝕜 := ℝ) q₀ q₁)
      simpa only [Function.comp_def, Φ, Function.uncurry] using hc
    rw [show D1 Ld q₀ q₁ = (fderiv ℝ Φ (q₀, q₁)).comp (ContinuousLinearMap.inl ℝ Q Q)
      from h1.fderiv]
    rfl
  · have h2 : HasFDerivAt (fun y => Ld q₀ y)
        ((fderiv ℝ Φ (q₀, q₁)).comp (ContinuousLinearMap.inr ℝ Q Q)) q₁ := by
      have hc := hLd.hasFDerivAt.comp q₁ (hasFDerivAt_prodMk_right (𝕜 := ℝ) q₀ q₁)
      simpa only [Function.comp_def, Φ, Function.uncurry] using hc
    rw [show D2 Ld q₀ q₁ = (fderiv ℝ Φ (q₀, q₁)).comp (ContinuousLinearMap.inr ℝ Q Q)
      from h2.fderiv]
    rfl

theorem discrete_term_variation {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (Ld : DiscreteLagrangian Q) (q₀ q₁ η₀ η₁ : Q)
    (hLd : DifferentiableAt ℝ (Function.uncurry Ld) (q₀, q₁)) :
    HasDerivAt (fun ε : ℝ => Ld (q₀ + ε • η₀) (q₁ + ε • η₁))
      (D1 Ld q₀ q₁ η₀ + D2 Ld q₀ q₁ η₁) 0 := by
  have hg₀ : HasDerivAt (fun ε : ℝ => q₀ + ε • η₀) η₀ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const η₀).const_add q₀
  have hg₁ : HasDerivAt (fun ε : ℝ => q₁ + ε • η₁) η₁ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const η₁).const_add q₁
  have hcomp : HasDerivAt
      (fun ε : ℝ => Function.uncurry Ld (q₀ + ε • η₀, q₁ + ε • η₁))
      (fderiv ℝ (Function.uncurry Ld) (q₀, q₁) (η₀, η₁)) 0 := by
    have hpair : HasDerivAt (fun ε : ℝ => (q₀ + ε • η₀, q₁ + ε • η₁)) (η₀, η₁) 0 :=
      hg₀.prodMk hg₁
    have h0 : (q₀ + (0 : ℝ) • η₀, q₁ + (0 : ℝ) • η₁) = (q₀, q₁) := by simp
    have hf : HasFDerivAt (Function.uncurry Ld)
        (fderiv ℝ (Function.uncurry Ld) (q₀, q₁)) (q₀ + (0 : ℝ) • η₀, q₁ + (0 : ℝ) • η₁) := by
      rw [h0]; exact hLd.hasFDerivAt
    simpa only [Function.comp_def] using hf.comp_hasDerivAt 0 hpair
  rw [fderiv_uncurry_discreteLagrangian Ld q₀ q₁ η₀ η₁ hLd] at hcomp
  exact hcomp

private lemma sum_shift_split (a b : ℕ → ℝ) :
    ∀ N : ℕ,
      (∑ k ∈ Finset.range (N + 1), (a k + b k)) =
        a 0 + b N + ∑ k ∈ Finset.range N, (b k + a (k + 1))
  | 0 => by simp
  | N + 1 => by
      rw [Finset.sum_range_succ, sum_shift_split a b N, Finset.sum_range_succ]
      ring

theorem discrete_first_variation {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (Ld : DiscreteLagrangian Q) (N : ℕ) (q η : ℕ → Q)
    (hLd : ∀ k < N + 1, DifferentiableAt ℝ (Function.uncurry Ld) (q k, q (k + 1))) :
    HasDerivAt (fun ε : ℝ => discreteAction Ld (N + 1) (fun k => q k + ε • η k))
      (D1 Ld (q 0) (q 1) (η 0) + D2 Ld (q N) (q (N + 1)) (η (N + 1)) +
        ∑ k ∈ Finset.range N,
          (D2 Ld (q k) (q (k + 1)) + D1 Ld (q (k + 1)) (q (k + 2))) (η (k + 1))) 0 := by
  have hsum : HasDerivAt
      (fun ε : ℝ => ∑ k ∈ Finset.range (N + 1),
        Ld (q k + ε • η k) (q (k + 1) + ε • η (k + 1)))
      (∑ k ∈ Finset.range (N + 1),
        (D1 Ld (q k) (q (k + 1)) (η k) + D2 Ld (q k) (q (k + 1)) (η (k + 1)))) 0 :=
    HasDerivAt.fun_sum fun k hk =>
      discrete_term_variation Ld (q k) (q (k + 1)) (η k) (η (k + 1))
        (hLd k (Finset.mem_range.mp hk))
  refine hsum.congr_deriv ?_
  have hsplit := sum_shift_split
    (fun k => D1 Ld (q k) (q (k + 1)) (η k))
    (fun k => D2 Ld (q k) (q (k + 1)) (η (k + 1))) N
  exact hsplit

theorem discreteAction_stationary_iff_DEL {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (Ld : DiscreteLagrangian Q) (N : ℕ) (q : ℕ → Q)
    (hLd : ∀ k < N + 1, DifferentiableAt ℝ (Function.uncurry Ld) (q k, q (k + 1))) :
    (∀ η : ℕ → Q, η 0 = 0 → η (N + 1) = 0 →
      deriv (fun ε : ℝ => discreteAction Ld (N + 1) (fun k => q k + ε • η k)) 0 = 0) ↔
    IsDiscreteEulerLagrange Ld N q := by
  constructor
  · intro hstat k hk
    ext v
    let η : ℕ → Q := fun j => if j = k + 1 then v else 0
    have hη0 : η 0 = 0 := by simp [η]
    have hηN : η (N + 1) = 0 := by
      have hne : N ≠ k := by omega
      simp [η, hne]
    have h0 := hstat η hη0 hηN
    rw [(discrete_first_variation Ld N q η hLd).deriv] at h0
    rw [hη0, hηN, map_zero, map_zero, add_zero, zero_add] at h0
    have hsum_single :
        (∑ j ∈ Finset.range N,
          (D2 Ld (q j) (q (j + 1)) + D1 Ld (q (j + 1)) (q (j + 2))) (η (j + 1))) =
        (D2 Ld (q k) (q (k + 1)) + D1 Ld (q (k + 1)) (q (k + 2))) v := by
      rw [Finset.sum_eq_single k]
      · simp [η]
      · intro j _ hjk
        simp [η, hjk]
      · intro hnot
        exact absurd (Finset.mem_range.mpr hk) hnot
    rw [hsum_single] at h0
    exact h0
  · intro hDEL η hη0 hηN
    rw [(discrete_first_variation Ld N q η hLd).deriv, hη0, hηN,
      map_zero, map_zero, add_zero, zero_add]
    apply Finset.sum_eq_zero
    intro k hk
    rw [hDEL k (Finset.mem_range.mp hk)]
    rfl

noncomputable def trapezoidalDiscreteLagrangian {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (h : ℝ) (V : Q → ℝ) : DiscreteLagrangian Q :=
  fun q₀ q₁ => (1 / (2 * h)) * inner (𝕜 := ℝ) (q₁ - q₀) (q₁ - q₀) - (h / 2) * (V q₀ + V q₁)

theorem trapezoidal_differentiableAt {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (h : ℝ) {V : Q → ℝ} (q₀ q₁ : Q)
    (hV₀ : DifferentiableAt ℝ V q₀) (hV₁ : DifferentiableAt ℝ V q₁) :
    DifferentiableAt ℝ (Function.uncurry (trapezoidalDiscreteLagrangian h V)) (q₀, q₁) := by
  have hdiff : DifferentiableAt ℝ (fun z : Q × Q => z.2 - z.1) (q₀, q₁) :=
    differentiableAt_snd.sub differentiableAt_fst
  have hkin : DifferentiableAt ℝ
      (fun z : Q × Q => (1 / (2 * h)) * inner (𝕜 := ℝ) (z.2 - z.1) (z.2 - z.1)) (q₀, q₁) :=
    (hdiff.inner ℝ hdiff).const_mul (1 / (2 * h))
  have hpot : DifferentiableAt ℝ
      (fun z : Q × Q => (h / 2) * (V z.1 + V z.2)) (q₀, q₁) :=
    ((hV₀.comp (q₀, q₁) differentiableAt_fst).add
      (hV₁.comp (q₀, q₁) differentiableAt_snd)).const_mul (h / 2)
  exact hkin.sub hpot

theorem trapezoidal_D1 {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    (h : ℝ) (hh : h ≠ 0) {V : Q → ℝ} (q₀ q₁ : Q)
    (hV₀ : DifferentiableAt ℝ V q₀) (v : Q) :
    D1 (trapezoidalDiscreteLagrangian h V) q₀ q₁ v =
      -(1 / h) * inner (𝕜 := ℝ) (q₁ - q₀) v - (h / 2) * fderiv ℝ V q₀ v := by
  have hsub : HasFDerivAt (fun x : Q => q₁ - x) (-ContinuousLinearMap.id ℝ Q) q₀ := by
    simpa only [zero_sub, id_eq] using (hasFDerivAt_const q₁ q₀).fun_sub (hasFDerivAt_id q₀)
  have hinner := hsub.inner ℝ hsub
  have hkin := hinner.const_mul (1 / (2 * h))
  have hpot := (hV₀.hasFDerivAt.fun_add (hasFDerivAt_const (V q₁) q₀)).const_mul (h / 2)
  have htot := hkin.fun_sub hpot
  unfold D1 trapezoidalDiscreteLagrangian
  rw [htot.fderiv]
  simp only [sub_apply, smul_apply, neg_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, smul_eq_mul,
    add_zero, fderivInnerCLM_apply, inner_neg_left, inner_neg_right, real_inner_comm v (q₁ - q₀)]
  field_simp [hh]
  ring

theorem trapezoidal_D2 {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    (h : ℝ) (hh : h ≠ 0) {V : Q → ℝ} (q₀ q₁ : Q)
    (hV₁ : DifferentiableAt ℝ V q₁) (v : Q) :
    D2 (trapezoidalDiscreteLagrangian h V) q₀ q₁ v =
      (1 / h) * inner (𝕜 := ℝ) (q₁ - q₀) v - (h / 2) * fderiv ℝ V q₁ v := by
  have hsub : HasFDerivAt (fun y : Q => y - q₀) (ContinuousLinearMap.id ℝ Q) q₁ := by
    simpa only [sub_zero, id_eq] using (hasFDerivAt_id q₁).fun_sub (hasFDerivAt_const q₀ q₁)
  have hinner := hsub.inner ℝ hsub
  have hkin := hinner.const_mul (1 / (2 * h))
  have hpot := ((hasFDerivAt_const (V q₀) q₁).fun_add hV₁.hasFDerivAt).const_mul (h / 2)
  have htot := hkin.fun_sub hpot
  unfold D2 trapezoidalDiscreteLagrangian
  rw [htot.fderiv]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, smul_eq_mul,
    zero_add, fderivInnerCLM_apply, real_inner_comm v (q₁ - q₀)]
  field_simp [hh]
  ring

noncomputable def trapezoidalMomentum {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] [CompleteSpace Q] (h : ℝ) (V : Q → ℝ) (q₀ q₁ : Q) : Q :=
  (1 / h) • (q₁ - q₀) + (h / 2) • rieszGrad V q₀

theorem trapezoidal_DEL_eq_stormerVerlet {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] [CompleteSpace Q] (h : ℝ) (hh : h ≠ 0)
    (V : Q → ℝ) (hV : Differentiable ℝ V) (N : ℕ) (q : ℕ → Q)
    (hDEL : IsDiscreteEulerLagrange (trapezoidalDiscreteLagrangian h V) N q) :
    ∀ k < N,
      (q (k + 1), trapezoidalMomentum h V (q (k + 1)) (q (k + 2))) =
        stormerVerlet h id (rieszGrad V) (q k, trapezoidalMomentum h V (q k) (q (k + 1))) := by
  intro k hk
  have hdel_k := hDEL k hk
  have hinner_eq : ∀ v : Q,
      inner (𝕜 := ℝ)
        ((1 / h) • (q (k + 1) - q k) - (h / 2) • rieszGrad V (q (k + 1))) v =
      inner (𝕜 := ℝ)
        ((1 / h) • (q (k + 2) - q (k + 1)) + (h / 2) • rieszGrad V (q (k + 1))) v := by
    intro v
    have h0 := congrArg (fun L : Q →L[ℝ] ℝ => L v) hdel_k
    simp only [add_apply, zero_apply] at h0
    rw [trapezoidal_D2 h hh (q k) (q (k + 1)) (hV (q (k + 1))) v,
      trapezoidal_D1 h hh (q (k + 1)) (q (k + 2)) (hV (q (k + 1))) v] at h0
    rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, rieszGrad_inner]
    linarith
  have hp_eq :
      (1 / h) • (q (k + 2) - q (k + 1)) + (h / 2) • rieszGrad V (q (k + 1)) =
      (1 / h) • (q (k + 1) - q k) - (h / 2) • rieszGrad V (q (k + 1)) := by
    apply ext_inner_right ℝ
    intro v
    exact (hinner_eq v).symm
  simp only [stormerVerlet, Function.comp_apply, kickMap, driftMap, id_eq, trapezoidalMomentum]
  have hmid : (1 / h) • (q (k + 1) - q k) + (h / 2) • rieszGrad V (q k) -
      (h / 2) • rieszGrad V (q k) = (1 / h) • (q (k + 1) - q k) := by abel
  rw [hmid]
  have hq_step : q k + h • ((1 / h) • (q (k + 1) - q k)) = q (k + 1) := by
    rw [smul_smul, mul_one_div_cancel hh, one_smul]
    abel
  rw [hq_step]
  exact Prod.ext rfl hp_eq

end PhysProof.DiscreteMechanics

namespace PhysProof.DiscreteMechanics
assert_pure_kernel isDiscreteEulerLagrange_iff_momentum_match
assert_pure_kernel fderiv_uncurry_discreteLagrangian
assert_pure_kernel discrete_term_variation
assert_pure_kernel discrete_first_variation
assert_pure_kernel discreteAction_stationary_iff_DEL
assert_pure_kernel trapezoidal_differentiableAt
assert_pure_kernel trapezoidal_D1
assert_pure_kernel trapezoidal_D2
assert_pure_kernel trapezoidal_DEL_eq_stormerVerlet
end PhysProof.DiscreteMechanics
