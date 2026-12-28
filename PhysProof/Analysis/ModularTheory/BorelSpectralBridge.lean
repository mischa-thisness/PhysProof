import PhysProof.Analysis.ModularTheory.FiniteGNSBridge
import PhysProof.Analysis.UnboundedOperator.AntiunitaryBorelConjugation
import PhysProof.Analysis.ComplexAnalysis.RealAxisGluing
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Borel Spectral Bridge — Spectral calculus, Longo-Borchers standard subspace, and KMS strip. -/

namespace PhysProof.Analysis.ModularTheory.BorelSpectralBridge

open Filter MeasureTheory Set Topology ProbabilityTheory
open PhysProof.ModularTheory.BoundedRecovery PhysProof.Analysis.ModularTheory.FiniteGNSBridge
open scoped BigOperators Matrix ComplexConjugate NNReal

noncomputable section

def antiunitaryEquiv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Θ : AntiunitaryInvolution H) : H ≃ₗᵢ⋆[ℂ] H where
  toFun := Θ.toFun
  invFun := Θ.toFun
  left_inv := Θ.involution
  right_inv := Θ.involution
  map_add' x y := by simpa using Θ.antilinear 1 1 x y
  map_smul' c x := by
    have h := Θ.antilinear c 0 x 0
    simpa using h
  norm_map' := Θ.norm_map

def antiunitaryConj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Θ : AntiunitaryInvolution H) (A : H →L[ℂ] H) : H →L[ℂ] H where
  toFun x := Θ.toFun (A (Θ.toFun x))
  map_add' x y := by
    change (antiunitaryEquiv Θ) (A ((antiunitaryEquiv Θ) (x + y))) =
      (antiunitaryEquiv Θ) (A ((antiunitaryEquiv Θ) x)) +
      (antiunitaryEquiv Θ) (A ((antiunitaryEquiv Θ) y))
    rw [map_add, map_add, map_add]
  map_smul' c x := by
    change (antiunitaryEquiv Θ) (A ((antiunitaryEquiv Θ) (c • x))) =
      c • (antiunitaryEquiv Θ) (A ((antiunitaryEquiv Θ) x))
    rw [map_smulₛₗ, map_smul, map_smulₛₗ, starRingEnd_self_apply]
  cont := Θ.continuous.comp (A.continuous.comp Θ.continuous)

theorem antiunitaryConj_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Θ : AntiunitaryInvolution H) (A : H →L[ℂ] H) (x : H) :
    antiunitaryConj Θ A x = Θ.toFun (A (Θ.toFun x)) := rfl

theorem antiunitaryConj_involutive {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Θ : AntiunitaryInvolution H) (A : H →L[ℂ] H) :
    antiunitaryConj Θ (antiunitaryConj Θ A) = A := by
  ext x
  simp only [antiunitaryConj_apply, Θ.involution]

theorem antiunitaryConj_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Θ : AntiunitaryInvolution H) (A B : H →L[ℂ] H) :
    antiunitaryConj Θ (A * B) = antiunitaryConj Θ A * antiunitaryConj Θ B := by
  ext x
  change Θ.toFun (A (B (Θ.toFun x))) = Θ.toFun (A (Θ.toFun (Θ.toFun (B (Θ.toFun x)))))
  rw [Θ.involution]

theorem antiunitaryConj_star {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Θ : AntiunitaryInvolution H) (A : H →L[ℂ] H) :
    antiunitaryConj Θ (star A) = star (antiunitaryConj Θ A) := by
  ext x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint (antiunitaryConj Θ A),
    ContinuousLinearMap.adjoint_inner_right]
  change inner ℂ y (Θ.toFun ((star A) (Θ.toFun x))) = inner ℂ (Θ.toFun (A (Θ.toFun y))) x
  have hL : inner ℂ y (Θ.toFun ((star A) (Θ.toFun x))) =
      inner ℂ ((star A) (Θ.toFun x)) (Θ.toFun y) := by
    have h := Θ.antiunitary (Θ.toFun y) ((star A) (Θ.toFun x))
    rwa [Θ.involution] at h
  have hR : inner ℂ (Θ.toFun (A (Θ.toFun y))) x =
      inner ℂ (Θ.toFun x) (A (Θ.toFun y)) := by
    have h := Θ.antiunitary (A (Θ.toFun y)) (Θ.toFun x)
    rwa [Θ.involution] at h
  rw [hL, hR, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

theorem antiunitaryConj_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Θ : AntiunitaryInvolution H) (A : H →L[ℂ] H) :
    ‖antiunitaryConj Θ A‖ = ‖A‖ := by
  have hle (T : H →L[ℂ] H) : ‖antiunitaryConj Θ T‖ ≤ ‖T‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
    intro x
    rw [antiunitaryConj_apply, Θ.norm_map]
    simpa only [Θ.norm_map] using T.le_opNorm (Θ.toFun x)
  exact le_antisymm (hle A)
    (by simpa only [antiunitaryConj_involutive] using hle (antiunitaryConj Θ A))

theorem antiunitaryConj_continuous {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Θ : AntiunitaryInvolution H) : Continuous (antiunitaryConj Θ) := by
  have hdist : ∀ A B : H →L[ℂ] H, dist (antiunitaryConj Θ A) (antiunitaryConj Θ B) = dist A B := by
    intro A B
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : antiunitaryConj Θ A - antiunitaryConj Θ B = antiunitaryConj Θ (A - B) := by
      ext x
      change (antiunitaryEquiv Θ) (A (Θ.toFun x)) - (antiunitaryEquiv Θ) (B (Θ.toFun x)) =
        (antiunitaryEquiv Θ) (A (Θ.toFun x) - B (Θ.toFun x))
      rw [(antiunitaryEquiv Θ).map_sub]
    rw [hsub, antiunitaryConj_norm]
  exact (Isometry.of_dist_eq hdist).continuous

def bicommutantVN {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : StarSubalgebra ℂ (H →L[ℂ] H)) : VonNeumannAlgebra H where
  carrier := Set.centralizer (Set.centralizer (A : Set (H →L[ℂ] H)))
  mul_mem' {a b} ha hb x hx := by
    rw [← mul_assoc, ha x hx, mul_assoc, hb x hx, ← mul_assoc]
  one_mem' x _ := by simp
  add_mem' {a b} ha hb x hx := by
    rw [mul_add, add_mul, ha x hx, hb x hx]
  zero_mem' x _ := by simp
  algebraMap_mem' c x _ := by
    ext v
    simp [Algebra.algebraMap_eq_smul_one]
  star_mem' {a} ha x hx := by
    have hxstar : star x ∈ Set.centralizer (A : Set (H →L[ℂ] H)) := by
      intro y hy
      have hc := hx (star y) (star_mem hy)
      have hconj := congrArg star hc
      simpa only [star_mul, star_star] using hconj.symm
    have h1 := ha (star x) hxstar
    have h2 := congrArg star h1
    simpa only [star_mul, star_star] using h2.symm
  centralizer_centralizer' := by
    apply Set.Subset.antisymm
    · intro a ha b hb
      exact ha b (Set.subset_centralizer_centralizer hb)
    · exact Set.subset_centralizer_centralizer

theorem le_bicommutantVN {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : StarSubalgebra ℂ (H →L[ℂ] H)) :
    (A : Set (H →L[ℂ] H)) ⊆ (bicommutantVN A : Set (H →L[ℂ] H)) :=
  Set.subset_centralizer_centralizer

theorem bicommutantVN_commutant {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : StarSubalgebra ℂ (H →L[ℂ] H)) :
    ((bicommutantVN A).commutant : Set (H →L[ℂ] H)) =
      Set.centralizer (A : Set (H →L[ℂ] H)) := by
  ext x
  simp only [SetLike.mem_coe, VonNeumannAlgebra.mem_commutant_iff]
  change (∀ y ∈ Set.centralizer (Set.centralizer (A : Set (H →L[ℂ] H))), y * x = x * y) ↔
    ∀ y ∈ (A : Set (H →L[ℂ] H)), y * x = x * y
  constructor
  · intro hx y hy
    exact hx y (Set.subset_centralizer_centralizer hy)
  · intro hx y hy
    exact (hy x hx).symm

theorem antiunitaryConj_centralizer {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Θ : AntiunitaryInvolution H) (S : Set (H →L[ℂ] H)) :
    antiunitaryConj Θ '' Set.centralizer S = Set.centralizer (antiunitaryConj Θ '' S) := by
  ext T
  constructor
  · rintro ⟨A, hA, rfl⟩ B ⟨C, hC, rfl⟩
    rw [← antiunitaryConj_mul, ← antiunitaryConj_mul, hA C hC]
  · intro hT
    refine ⟨antiunitaryConj Θ T, ?_, antiunitaryConj_involutive Θ T⟩
    intro C hC
    have h1 := hT (antiunitaryConj Θ C) ⟨C, hC, rfl⟩
    have h2 := congrArg (antiunitaryConj Θ) h1
    simpa only [antiunitaryConj_mul, antiunitaryConj_involutive] using h2


section BorelSpectralBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def compactBump (n : ℕ) : BoundedContinuousFunction ℝ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun u : ℝ => ((max 0 (min 1 ((n : ℝ) + 1 - |u|)) : ℝ) : ℂ))
    (by fun_prop) 1 (fun u => by
      rw [Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (min_le_left _ _))

private theorem compactBump_hasCompactSupport (n : ℕ) :
    HasCompactSupport (compactBump n : ℝ → ℂ) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -((n : ℝ) + 1)) (b := (n : ℝ) + 1)) ?_
  intro u hu
  rw [Function.mem_support] at hu
  by_contra hnot
  apply hu
  have hgt : (n : ℝ) + 1 < |u| := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with h1 | h2
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  change ((max 0 (min 1 ((n : ℝ) + 1 - |u|)) : ℝ) : ℂ) = 0
  rw [min_eq_right (by linarith), max_eq_left (by linarith), Complex.ofReal_zero]

private theorem compactBump_tendsto (u : ℝ) :
    Tendsto (fun n : ℕ => compactBump n u) atTop (𝓝 1) := by
  obtain ⟨N, hN⟩ := exists_nat_ge |u|
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  have hle : |u| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
  symm
  change ((max 0 (min 1 ((n : ℝ) + 1 - |u|)) : ℝ) : ℂ) = 1
  rw [min_eq_left (by linarith), max_eq_right zero_le_one, Complex.ofReal_one]

def borelCalculusHom (E : BorelPVM H) :
    BoundedContinuousFunction ℝ ℂ →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun f := BorelPVM.offDiagOpB E f f.continuous.measurable (C := ‖f‖) f.norm_coe_le_norm
  map_one' := by
    have h1 : (⇑(1 : BoundedContinuousFunction ℝ ℂ) : ℝ → ℂ) = fun _ => 1 := rfl
    rw [BorelPVM.offDiagOpB_congr E h1 _ _ measurable_const (C₂ := 1) (fun _ => by simp),
      BorelPVM.offDiagOpB_one]
  map_zero' := by
    have h0 : (⇑(0 : BoundedContinuousFunction ℝ ℂ) : ℝ → ℂ) = fun _ => 0 := rfl
    rw [BorelPVM.offDiagOpB_congr E h0 _ _ measurable_const (C₂ := 0) (fun _ => by simp),
      BorelPVM.offDiagOpB_zero]
  map_add' f g :=
    BorelPVM.offDiagOpB_add E f g f.continuous.measurable f.norm_coe_le_norm
      g.continuous.measurable g.norm_coe_le_norm (f + g).continuous.measurable
      (f + g).norm_coe_le_norm
  map_mul' f g := by
    change BorelPVM.offDiagOpB E (fun t => f t * g t) _ _ =
      (BorelPVM.offDiagOpB E f _ _).comp (BorelPVM.offDiagOpB E g _ _)
    rw [BorelPVM.offDiagOpB_mul E f g f.continuous.measurable f.norm_coe_le_norm
      g.continuous.measurable g.norm_coe_le_norm
      (g.continuous.measurable.mul f.continuous.measurable)
      (Cp := ‖g‖ * ‖f‖) (fun t => by
        rw [norm_mul]
        exact mul_le_mul (g.norm_coe_le_norm t) (f.norm_coe_le_norm t) (norm_nonneg _)
          (norm_nonneg _))]
    exact BorelPVM.offDiagOpB_congr E (funext fun t => mul_comm (f t) (g t)) _ _ _ _
  commutes' c := by
    have hsm : (⇑(algebraMap ℂ (BoundedContinuousFunction ℝ ℂ) c) : ℝ → ℂ) =
        fun _ => c • (1 : ℂ) := by
      funext _; simp [Algebra.algebraMap_eq_smul_one]
    rw [BorelPVM.offDiagOpB_congr E hsm _ _ measurable_const (C₂ := ‖c‖)
      (fun _ => by simp),
      BorelPVM.offDiagOpB_const_smul E c (fun _ => (1 : ℂ)) measurable_const
        (C := 1) (fun _ => by simp) measurable_const (Cs := ‖c‖) (fun _ => by simp),
      BorelPVM.offDiagOpB_one, Algebra.algebraMap_eq_smul_one]
  map_star' f := by
    rw [ContinuousLinearMap.star_eq_adjoint, BorelPVM.offDiagOpB_adjoint]
    exact BorelPVM.offDiagOpB_congr E rfl _ _ _ _

def borelRealSpectralCalculus (E : BorelPVM H) : RealSpectralCalculus H where
  calculus := borelCalculusHom E
  nondegenerate := by
    rw [dense_iff_closure_eq]
    ext x
    simp only [Set.mem_univ, iff_true]
    have ht : Tendsto (fun n : ℕ => borelCalculusHom E (compactBump n) x) atTop (𝓝 x) := by
      have h := BorelPVM.offDiagOpB_tendsto_strong E
        (g := fun n => (compactBump n : ℝ → ℂ)) (G := fun _ => (1 : ℂ)) (C := 1)
        (fun n => (compactBump n).continuous.measurable)
        (fun n u => by
          change ‖((max 0 (min 1 ((n : ℝ) + 1 - |u|)) : ℝ) : ℂ)‖ ≤ 1
          rw [Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _)]
          exact max_le zero_le_one (min_le_left _ _))
        measurable_const (fun _ => by simp) compactBump_tendsto x
      rw [BorelPVM.offDiagOpB_one, _root_.one_apply_eq_self] at h
      refine h.congr fun n => ?_
      exact congrArg (fun T : H →L[ℂ] H => T x) (BorelPVM.offDiagOpB_congr E rfl _ _ _ _)
    exact mem_closure_of_tendsto ht (Eventually.of_forall fun n =>
      ⟨compactBump n, compactBump_hasCompactSupport n, x, rfl⟩)

theorem borelRealSpectralCalculus_unitary_eq (E : BorelPVM H) (t : ℝ) :
    (borelRealSpectralCalculus E).unitary t = ((BorelPVM.stoneGroupB E).U t).toClm := by
  rw [BorelPVM.stoneGroupB_U_toClm_eq_offDiagOpB]
  change BorelPVM.offDiagOpB E (spectralCharacter t) _ _ =
    BorelPVM.offDiagOpB E (expFun t) _ _
  refine BorelPVM.offDiagOpB_congr E (funext fun u => ?_) _ _ _ _
  change Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) =
    Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))
  congr 1
  push_cast
  ring

theorem strip_eq_zero_of_real_eq_zero {b : ℝ} (hb : 0 < b) {f : ℂ → ℂ}
    (hcont : ContinuousOn f {z : ℂ | 0 ≤ z.im ∧ z.im ≤ b})
    (hdiff : ∀ z : ℂ, 0 < z.im → z.im < b → DifferentiableAt ℂ f z)
    (hreal : ∀ t : ℝ, f (t : ℂ) = 0) :
    ∀ z : ℂ, 0 ≤ z.im → z.im ≤ b → f z = 0 := by
  let U : Set ℂ := {z : ℂ | -b < z.im ∧ z.im < b}
  have hUopen : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have hUconn : IsPreconnected U := by
    have hconv : Convex ℝ U := by
      intro x hx y hy a b' ha hb' hab
      refine ⟨?_, ?_⟩
      · change -b < (a • x + b' • y).im
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
        by_cases ha0 : a = 0
        · subst ha0; simp only [zero_add] at hab; subst hab; linarith [hy.1]
        · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          have h1 : a * (-b) < a * x.im := mul_lt_mul_of_pos_left hx.1 hap
          have h2 : b' * (-b) ≤ b' * y.im := mul_le_mul_of_nonneg_left hy.1.le hb'
          nlinarith
      · change (a • x + b' • y).im < b
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
        by_cases ha0 : a = 0
        · subst ha0; simp only [zero_add] at hab; subst hab; linarith [hy.2]
        · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          have h1 : a * x.im < a * b := mul_lt_mul_of_pos_left hx.2 hap
          have h2 : b' * y.im ≤ b' * b := mul_le_mul_of_nonneg_left hy.2.le hb'
          nlinarith
    exact hconv.isPreconnected
  let g : ℂ → ℂ := fun z => if 0 ≤ z.im then f z else 0
  have hgcont : ContinuousOn g U := by
    have hp : closure {z : ℂ | 0 ≤ z.im} ⊆ {z | 0 ≤ z.im} :=
      closure_minimal subset_rfl (isClosed_le continuous_const Complex.continuous_im)
    have hm : closure {z : ℂ | ¬0 ≤ z.im} ⊆ {z | z.im ≤ 0} :=
      closure_minimal (fun _ hz => le_of_not_ge hz)
        (isClosed_le Complex.continuous_im continuous_const)
    apply ContinuousOn.if
    · intro z hz
      have hfront := hz.2
      rw [frontier_eq_closure_inter_closure] at hfront
      have him : z.im = 0 := le_antisymm (hm hfront.2) (hp hfront.1)
      have he : (z.re : ℂ) = z := Complex.ext rfl (by simpa using him.symm)
      simpa only [he] using hreal z.re
    · exact hcont.mono (fun z hz => ⟨hp hz.2, hz.1.2.le⟩)
    · exact continuousOn_const
  have hgdiff : DifferentiableOn ℂ g U := by
    apply RealAxisGluing.differentiableOn_of_off_axis hUopen hgcont
    intro z hz hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · apply (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq
      filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds hneg] with w hw
      have hw' : ¬(0 ≤ w.im) := not_le.mpr hw
      simp only [g, hw', ↓reduceIte]
    · apply (hdiff z hpos hz.2).congr_of_eventuallyEq
      have hop : IsOpen {w : ℂ | (0 : ℝ) < w.im} := isOpen_lt continuous_const Complex.continuous_im
      filter_upwards [hop.mem_nhds hpos] with w hw
      simp only [g, le_of_lt hw, ↓reduceIte]
  have hgan : AnalyticOnNhd ℂ g U := hgdiff.analyticOnNhd hUopen
  let z₀ : ℂ := -(b / 2) * Complex.I
  have hz₀U : z₀ ∈ U := by
    refine ⟨?_, ?_⟩ <;> simp [z₀] <;> linarith
  have hgev : g =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds
      (show z₀.im < 0 by simp [z₀]; linarith)] with w hw
    have hw' : ¬(0 ≤ w.im) := not_le.mpr hw
    simp only [g, hw', ↓reduceIte]
    rfl
  have hzeroU : EqOn g 0 U :=
    hgan.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUconn hz₀U hgev
  intro z hz0 hzb
  by_cases hlt : z.im < b
  · have hgz := hzeroU ⟨by linarith, hlt⟩
    simpa only [g, hz0, ↓reduceIte, Pi.zero_apply] using hgz
  · have heq : z.im = b := le_antisymm hzb (le_of_not_gt hlt)
    let seq : ℕ → ℂ := fun n => (z.re : ℂ) + (((b - b / (n + 2 : ℝ)) : ℝ) : ℂ) * Complex.I
    have hlim : Tendsto seq atTop (𝓝 z) := by
      have hre : Tendsto (fun _ : ℕ => z.re) atTop (𝓝 z.re) := tendsto_const_nhds
      have him : Tendsto (fun n : ℕ => b - b / (n + 2 : ℝ)) atTop (𝓝 z.im) := by
        rw [heq]
        have hdiv : Tendsto (fun n : ℕ => b / (n + 2 : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa only [sub_zero] using tendsto_const_nhds.sub hdiv
      have hc := (Complex.continuous_ofReal.tendsto z.re).comp hre
      have hi := ((Complex.continuous_ofReal.tendsto z.im).comp him).mul
        (tendsto_const_nhds (x := Complex.I))
      have hadd := hc.add hi
      rw [Complex.re_add_im z] at hadd
      exact hadd
    have hmem : ∀ n : ℕ, seq n ∈ {w : ℂ | 0 ≤ w.im ∧ w.im ≤ b} := by
      intro n
      have hp : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hle : b / ((n : ℝ) + 2) ≤ b :=
        div_le_self hb.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      refine ⟨?_, ?_⟩
      · simp only [seq, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, zero_add]
        linarith
      · simp only [seq, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, zero_add]
        have : 0 < b / ((n : ℝ) + 2) := div_pos hb hp
        linarith
    have hseq0 : ∀ n : ℕ, f (seq n) = 0 := by
      intro n
      have hp : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hdiv_pos : 0 < b / ((n : ℝ) + 2) := div_pos hb hp
      have h1 := hmem n
      have h2 : (seq n).im < b := by
        simp only [seq, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, zero_add]
        linarith
      have hgz := hzeroU ⟨by linarith [h1.1], h2⟩
      simpa only [g, h1.1, ↓reduceIte, Pi.zero_apply] using hgz
    have hft : Tendsto (fun n => f (seq n)) atTop (𝓝 (f z)) :=
      (hcont z ⟨hz0, hzb⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
          (Eventually.of_forall hmem))
    exact tendsto_nhds_unique hft (by simpa only [hseq0] using tendsto_const_nhds)

private theorem proj_Icc_tendsto_self (E : BorelPVM H) (x : H) :
    Tendsto (fun n : ℕ => (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm x)
      atTop (𝓝 x) := by
  have h := BorelPVM.offDiagOpB_tendsto_strong E
    (g := fun n u => (Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) u)
    (G := fun _ => (1 : ℂ)) (C := 1)
    (fun n => measurable_const.indicator measurableSet_Icc)
    (fun n u => by
      by_cases hu : u ∈ Icc (-(n : ℝ)) n <;>
        simp [indicator_of_mem, indicator_of_notMem, hu])
    measurable_const (fun _ => by simp)
    (fun u => by
      obtain ⟨N, hN⟩ := exists_nat_ge |u|
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      rw [indicator_of_mem (abs_le.mp (hN.trans (Nat.cast_le.mpr hn)))]) x
  rw [BorelPVM.offDiagOpB_one, _root_.one_apply_eq_self] at h
  refine h.congr fun n => ?_
  rw [BorelPVM.offDiagOpB_indicator]

private theorem integrable_exp_of_Icc_bound (μ : Measure ℝ) [IsFiniteMeasure μ] (B : ℝ)
    (hB : ∀ n : ℕ, ∫ u, (Icc (-(n : ℝ)) n).indicator (fun u => Real.exp u) u ∂μ ≤ B) :
    Integrable (fun u : ℝ => Real.exp u) μ := by
  refine ⟨Real.continuous_exp.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hmono : ∀ u : ℝ, ENNReal.ofReal (Real.exp u) =
      ⨆ n : ℕ, ENNReal.ofReal ((Icc (-(n : ℝ)) n).indicator (fun u => Real.exp u) u) := by
    intro u
    apply le_antisymm
    · obtain ⟨N, hN⟩ := exists_nat_ge |u|
      refine le_iSup_of_le N ?_
      rw [indicator_of_mem (abs_le.mp hN)]
    · refine iSup_le fun n => ENNReal.ofReal_le_ofReal ?_
      by_cases hu : u ∈ Icc (-(n : ℝ)) n
      · rw [indicator_of_mem hu]
      · rw [indicator_of_notMem hu]; exact (Real.exp_pos u).le
  have hmeas (n : ℕ) : Measurable (fun u : ℝ =>
      ENNReal.ofReal ((Icc (-(n : ℝ)) n).indicator (fun u => Real.exp u) u)) :=
    (Real.continuous_exp.measurable.indicator measurableSet_Icc).ennreal_ofReal
  have hmon : Monotone (fun n : ℕ => fun u : ℝ =>
      ENNReal.ofReal ((Icc (-(n : ℝ)) n).indicator (fun u => Real.exp u) u)) := by
    intro m n hmn u
    apply ENNReal.ofReal_le_ofReal
    by_cases hm : u ∈ Icc (-(m : ℝ)) m
    · have hn : u ∈ Icc (-(n : ℝ)) n :=
        ⟨by linarith [Nat.cast_le (α := ℝ).mpr hmn, hm.1],
         hm.2.trans (Nat.cast_le.mpr hmn)⟩
      rw [indicator_of_mem hm, indicator_of_mem hn]
    · rw [indicator_of_notMem hm]
      by_cases hn : u ∈ Icc (-(n : ℝ)) n
      · rw [indicator_of_mem hn]; exact (Real.exp_pos u).le
      · rw [indicator_of_notMem hn]
  have hnorm : (fun u : ℝ => (‖Real.exp u‖ₑ : ENNReal)) =
      fun u => ENNReal.ofReal (Real.exp u) :=
    funext fun u => Real.eNorm_eq_ofReal (Real.exp_pos u).le
  rw [hnorm]
  simp_rw [hmono]
  rw [lintegral_iSup hmeas hmon]
  refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top (r := B))
  have hi_n : Integrable (fun u : ℝ =>
      (Icc (-(n : ℝ)) n).indicator (fun u => Real.exp u) u) μ := by
    refine (integrable_const (Real.exp n)).mono'
      (Real.continuous_exp.measurable.indicator measurableSet_Icc).aestronglyMeasurable
      (ae_of_all _ fun u => ?_)
    by_cases hu : u ∈ Icc (-(n : ℝ)) n
    · rw [indicator_of_mem hu, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr hu.2
    · rw [indicator_of_notMem hu, norm_zero]
      exact (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hi_n (ae_of_all _ fun u => by
    change 0 ≤ (Icc (-(n : ℝ)) n).indicator (fun u => Real.exp u) u
    by_cases hu : u ∈ Icc (-(n : ℝ)) n
    · rw [indicator_of_mem hu]; exact (Real.exp_pos _).le
    · rw [indicator_of_notMem hu])]
  exact ENNReal.ofReal_le_ofReal (hB n)

private theorem borelPVM_proj_compl_apply (E : BorelPVM H) {S : Set ℝ}
    (hS : MeasurableSet S) (x : H) :
    (E.proj Sᶜ hS.compl).toClm x = x - (E.proj S hS).toClm x := by
  have hpair := E.proj_pair_add hS hS.compl disjoint_compl_right x
  have hu : E.proj (S ∪ Sᶜ) (hS.union hS.compl) = E.proj Set.univ MeasurableSet.univ := by
    congr 1; exact Set.union_compl_self S
  rw [hu, E.proj_univ] at hpair
  have h1 : (OrthogonalProjection.id : OrthogonalProjection H).toClm x = x := rfl
  rw [h1] at hpair
  exact eq_sub_of_add_eq' hpair.symm

theorem halfGraph_of_proj_Icc_eq (E : BorelPVM H) {x y : H}
    (hproj : ∀ n : ℕ,
      (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm y =
        (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm
          ((borelRealSpectralCalculus E).calculus (halfExponentialCutoff n) x)) :
    (x, y) ∈ (borelRealSpectralCalculus E).halfGraph := by
  let μ := BorelPVM.scalarPVMMeasureB E x
  let D := borelRealSpectralCalculus E
  have hnorm_trunc (n : ℕ) :
      ∫ u, (Icc (-(n : ℝ)) n).indicator (fun u => Real.exp u) u ∂μ ≤ ‖y‖ ^ 2 := by
    let g : ℝ → ℂ := fun u =>
      (Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) u * (halfExponentialCutoff n u)
    have hmg : Measurable g :=
      (measurable_const.indicator measurableSet_Icc).mul
        (halfExponentialCutoff n).continuous.measurable
    have hbg : ∀ u, ‖g u‖ ≤ ‖halfExponentialCutoff n‖ := fun u => by
      by_cases hu : u ∈ Icc (-(n : ℝ)) n
      · simp only [g, indicator_of_mem hu, one_mul]
        exact (halfExponentialCutoff n).norm_coe_le_norm u
      · simp only [g, indicator_of_notMem hu, zero_mul, norm_zero]
        exact norm_nonneg _
    have hop : (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm
          (D.calculus (halfExponentialCutoff n) x) =
        BorelPVM.offDiagOpB E g hmg hbg x :=
      congrArg (fun T : H →L[ℂ] H => T x) (BorelPVM.offDiagOpB_proj_left_of E
        (halfExponentialCutoff n) (halfExponentialCutoff n).continuous.measurable
        (halfExponentialCutoff n).norm_coe_le_norm measurableSet_Icc hmg hbg)
    have hsq := BorelPVM.norm_offDiagOpB_apply_sq E g hmg hbg x
    rw [← hop, ← hproj n] at hsq
    have hle : ‖(E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm y‖ ^ 2 ≤ ‖y‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        ((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).norm_apply_le y) 2
    have hfun : (fun u => ‖g u‖ ^ 2) =
        fun u => (Icc (-(n : ℝ)) n).indicator (fun u => Real.exp u) u := by
      funext u
      by_cases hu : u ∈ Icc (-(n : ℝ)) n
      · simp only [g, indicator_of_mem hu, one_mul]
        change ‖(Real.exp (min (n : ℝ) u / 2) : ℂ)‖ ^ 2 = Real.exp u
        rw [min_eq_right hu.2, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          sq, ← Real.exp_add, add_halves]
      · simp [g, indicator_of_notMem hu]
    rw [hfun] at hsq
    linarith
  have hint_exp : Integrable (fun u : ℝ => Real.exp u) μ :=
    integrable_exp_of_Icc_bound μ (‖y‖ ^ 2) hnorm_trunc
  have h1 : Tendsto (fun n : ℕ =>
      (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm y) atTop (𝓝 y) :=
    proj_Icc_tendsto_self E y
  have h2 : Tendsto (fun n : ℕ =>
      D.calculus (halfExponentialCutoff n) x -
        (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm
          (D.calculus (halfExponentialCutoff n) x)) atTop (𝓝 0) := by
    have htail (n : ℕ) :
        ‖D.calculus (halfExponentialCutoff n) x -
          (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm
            (D.calculus (halfExponentialCutoff n) x)‖ ^ 2 ≤
          ∫ u, (Icc (-(n : ℝ)) n)ᶜ.indicator (fun u => Real.exp u) u ∂μ := by
      let S := Icc (-(n : ℝ)) n
      let f : ℝ → ℂ := fun u => Sᶜ.indicator (fun _ => (1 : ℂ)) u * halfExponentialCutoff n u
      have hmf : Measurable f :=
        (measurable_const.indicator measurableSet_Icc.compl).mul
          (halfExponentialCutoff n).continuous.measurable
      have hbf : ∀ u, ‖f u‖ ≤ ‖halfExponentialCutoff n‖ := fun u => by
        by_cases hu : u ∈ Sᶜ
        · simp only [f, indicator_of_mem hu, one_mul]
          exact (halfExponentialCutoff n).norm_coe_le_norm u
        · simp only [f, indicator_of_notMem hu, zero_mul, norm_zero]
          exact norm_nonneg _
      have hdiff : D.calculus (halfExponentialCutoff n) x -
          (E.proj S measurableSet_Icc).toClm (D.calculus (halfExponentialCutoff n) x) =
          BorelPVM.offDiagOpB E f hmf hbf x := by
        rw [← borelPVM_proj_compl_apply E measurableSet_Icc]
        exact congrArg (fun T : H →L[ℂ] H => T x) (BorelPVM.offDiagOpB_proj_left_of E
          (halfExponentialCutoff n) (halfExponentialCutoff n).continuous.measurable
          (halfExponentialCutoff n).norm_coe_le_norm measurableSet_Icc.compl hmf hbf)
      rw [hdiff, BorelPVM.norm_offDiagOpB_apply_sq]
      apply integral_mono_of_nonneg (ae_of_all _ fun u => sq_nonneg _)
        (hint_exp.indicator measurableSet_Icc.compl)
      refine ae_of_all _ fun u => ?_
      by_cases hu : u ∈ Sᶜ
      · simp only [f, indicator_of_mem hu, one_mul]
        rw [indicator_of_mem hu]
        change ‖(Real.exp (min (n : ℝ) u / 2) : ℂ)‖ ^ 2 ≤ Real.exp u
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          sq, ← Real.exp_add, add_halves]
        exact Real.exp_le_exp.mpr (min_le_right _ _)
      · simp only [f, indicator_of_notMem hu, zero_mul, norm_zero, zero_pow (by decide : 2 ≠ 0)]
        rw [indicator_of_notMem hu]
    have hdom : Tendsto (fun n : ℕ =>
        ∫ u, (Icc (-(n : ℝ)) n)ᶜ.indicator (fun u => Real.exp u) u ∂μ) atTop (𝓝 0) := by
      have ht := tendsto_integral_of_dominated_convergence (fun u => Real.exp u)
        (fun n =>
          (Real.continuous_exp.measurable.indicator measurableSet_Icc.compl).aestronglyMeasurable)
        hint_exp
        (fun n => ae_of_all _ fun u => by
          by_cases hu : u ∈ (Icc (-(n : ℝ)) n)ᶜ
          · rw [indicator_of_mem hu, Real.norm_of_nonneg (Real.exp_pos _).le]
          · rw [indicator_of_notMem hu, norm_zero]; exact (Real.exp_pos _).le)
        (ae_of_all _ fun u => by
          obtain ⟨N, hN⟩ := exists_nat_ge |u|
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop N] with n hn
          have hu : u ∉ (Icc (-(n : ℝ)) n)ᶜ :=
            not_not.mpr (abs_le.mp (hN.trans (Nat.cast_le.mpr hn)))
          exact (indicator_of_notMem hu _).symm)
      simpa only [integral_zero] using ht
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq0 : Tendsto (fun n : ℕ =>
        ‖D.calculus (halfExponentialCutoff n) x -
          (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm
            (D.calculus (halfExponentialCutoff n) x)‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun n => sq_nonneg _) htail hdom
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  have hsum := h2.add h1
  rw [zero_add] at hsum
  refine hsum.congr fun n => ?_
  rw [hproj n, sub_add_cancel]

private def stripPhase (n : ℕ) (z : ℂ) (u : ℝ) : ℂ :=
  (Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) u *
    Complex.exp (-Complex.I * z * (u : ℂ) / (2 * (Real.pi : ℂ)))

private def stripPhaseDeriv (n : ℕ) (z : ℂ) (u : ℝ) : ℂ :=
  (-Complex.I * (u : ℂ) / (2 * (Real.pi : ℂ))) * stripPhase n z u

private theorem stripPhase_measurable (n : ℕ) (z : ℂ) : Measurable (stripPhase n z) := by
  unfold stripPhase
  exact (measurable_const.indicator measurableSet_Icc).mul (by fun_prop)

private theorem stripPhase_bound (n : ℕ) (z : ℂ) (u : ℝ) :
    ‖stripPhase n z u‖ ≤ Real.exp (|z.im| * (n : ℝ) / (2 * Real.pi)) := by
  by_cases hu : u ∈ Icc (-(n : ℝ)) n
  · rw [stripPhase, indicator_of_mem hu, one_mul, Complex.norm_exp]
    have hre : (-Complex.I * z * (u : ℂ) / (2 * (Real.pi : ℂ))).re =
        z.im * u / (2 * Real.pi) := by
      have hnum : -Complex.I * z * (u : ℂ) / (2 * (Real.pi : ℂ)) =
          (-Complex.I * z * (u : ℂ)) * (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by
        push_cast; ring
      rw [hnum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.mul_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hre]
    apply Real.exp_le_exp.mpr
    have hu_le : |u| ≤ (n : ℝ) := abs_le.mpr hu
    have hmul : z.im * u ≤ |z.im| * (n : ℝ) :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hu_le (abs_nonneg _))
    exact div_le_div_of_nonneg_right hmul (by positivity)
  · rw [stripPhase, indicator_of_notMem hu, zero_mul, norm_zero]
    exact (Real.exp_pos _).le

private theorem stripPhase_hasDerivAt (n : ℕ) (u : ℝ) (z : ℂ) :
    HasDerivAt (fun w => stripPhase n w u) (stripPhaseDeriv n z u) z := by
  have h1 : HasDerivAt (fun w : ℂ => -Complex.I * w * (u : ℂ) / (2 * (Real.pi : ℂ)))
      (-Complex.I * (u : ℂ) / (2 * (Real.pi : ℂ))) z := by
    have h := ((((hasDerivAt_id z).const_mul (-Complex.I)).mul_const (u : ℂ)).div_const
      (2 * (Real.pi : ℂ)))
    refine h.congr_deriv ?_
    ring
  have h2 := (h1.cexp).const_mul ((Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) u)
  refine h2.congr_deriv ?_
  unfold stripPhaseDeriv stripPhase
  ring

private theorem differentiable_integral_stripPhase (n : ℕ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Differentiable ℂ (fun z : ℂ => ∫ u, stripPhase n z u ∂μ) := by
  intro z₀
  let R : ℝ := |z₀.im| + 1
  have hball : Metric.ball z₀ 1 ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ zero_lt_one
  have hi : Integrable (stripPhase n z₀) μ :=
    (integrable_const _).mono' (stripPhase_measurable n z₀).aestronglyMeasurable
      (ae_of_all _ (stripPhase_bound n z₀))
  have hdm : AEStronglyMeasurable (stripPhaseDeriv n z₀) μ :=
    ((measurable_const.mul Complex.measurable_ofReal).div_const _ |>.mul
      (stripPhase_measurable n z₀)).aestronglyMeasurable
  let B : ℝ := ((n : ℝ) / (2 * Real.pi)) * Real.exp (R * (n : ℝ) / (2 * Real.pi))
  have hd_bound : ∀ᵐ u ∂μ, ∀ w ∈ Metric.ball z₀ 1, ‖stripPhaseDeriv n w u‖ ≤ B := by
    refine ae_of_all _ fun u w hw => ?_
    by_cases hu : u ∈ Icc (-(n : ℝ)) n
    · have hwim : |w.im| ≤ R := by
        have hd : ‖w - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        have him : |w.im - z₀.im| ≤ ‖w - z₀‖ := by
          simpa only [Complex.sub_im] using Complex.abs_im_le_norm (w - z₀)
        have htri : |w.im| ≤ |w.im - z₀.im| + |z₀.im| := by
          simpa [sub_add_cancel] using abs_add_le (w.im - z₀.im) z₀.im
        dsimp [R]
        linarith
      rw [stripPhaseDeriv, norm_mul, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      refine mul_le_mul (div_le_div_of_nonneg_right (abs_le.mpr hu) (by positivity))
        ((stripPhase_bound n w u).trans (Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hwim (Nat.cast_nonneg n)) (by positivity))))
        (norm_nonneg _) (by positivity)
    · simp only [stripPhaseDeriv, stripPhase, indicator_of_notMem hu, zero_mul, mul_zero,
        norm_zero]
      dsimp [B]
      positivity
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball
    (Eventually.of_forall fun w => (stripPhase_measurable n w).aestronglyMeasurable) hi hdm
    hd_bound (integrable_const B)
    (ae_of_all _ fun u w _ => stripPhase_hasDerivAt n u w)).2.differentiableAt

private theorem differentiable_offDiagIntegralB_stripPhase (E : BorelPVM H) (n : ℕ) (w x : H) :
    Differentiable ℂ (fun z : ℂ => BorelPVM.offDiagIntegralB E (stripPhase n z) w x) := by
  unfold BorelPVM.offDiagIntegralB
  exact ((((differentiable_integral_stripPhase n _).sub
    (differentiable_integral_stripPhase n _)).add
      (((differentiable_integral_stripPhase n _).sub
        (differentiable_integral_stripPhase n _)).mul_const Complex.I)).div_const 4)

theorem halfGraph_of_weak_strip (E : BorelPVM H) {x y : H} {F : ℂ → H}
    (hcont : ∀ v : H, ContinuousOn (fun z => inner ℂ v (F z))
      {z : ℂ | 0 ≤ z.im ∧ z.im ≤ Real.pi})
    (hdiff : ∀ v : H, ∀ z : ℂ, 0 < z.im → z.im < Real.pi →
      DifferentiableAt ℂ (fun w => inner ℂ v (F w)) z)
    (hreal : ∀ σ : ℝ, F (σ : ℂ) =
      (borelRealSpectralCalculus E).unitary (-σ / (2 * Real.pi)) x)
    (htop : F ((Real.pi : ℂ) * Complex.I) = y) :
    (x, y) ∈ (borelRealSpectralCalculus E).halfGraph := by
  apply halfGraph_of_proj_Icc_eq E
  intro n
  let S := Icc (-(n : ℝ)) n
  let P := (E.proj S measurableSet_Icc).toClm
  apply ext_inner_left ℂ
  intro v
  let w : H := P v
  have hPsa : ∀ a b : H, inner ℂ a (P b) = inner ℂ (P a) b := fun a b =>
    ((E.proj S measurableSet_Icc).self_adjoint a b).symm
  have hPid : P w = w := by
    have hsq := (E.proj S measurableSet_Icc).idempotent
    exact congrArg (fun T : H →L[ℂ] H => T v) hsq
  let g : ℂ → ℂ := fun z => BorelPVM.offDiagIntegralB E (stripPhase n z) w x
  have hg_diff : Differentiable ℂ g := differentiable_offDiagIntegralB_stripPhase E n w x
  have hmatch_real : ∀ σ : ℝ, inner ℂ w (F (σ : ℂ)) - g (σ : ℂ) = 0 := by
    intro σ
    rw [hreal σ, sub_eq_zero]
    have h1 : g (σ : ℂ) = inner ℂ w
        (BorelPVM.offDiagOpB E (stripPhase n (σ : ℂ)) (stripPhase_measurable n _)
          (stripPhase_bound n _) x) :=
      (BorelPVM.offDiagOpB_inner E _ _ _ w x).symm
    have hfun : stripPhase n (σ : ℂ) =
        fun u => S.indicator (fun _ => (1 : ℂ)) u *
          spectralCharacter (-σ / (2 * Real.pi)) u := by
      funext u
      unfold stripPhase
      congr 1
      change Complex.exp (-Complex.I * (σ : ℂ) * (u : ℂ) / (2 * (Real.pi : ℂ))) =
        Complex.exp (((-σ / (2 * Real.pi) * u : ℝ) : ℂ) * Complex.I)
      congr 1
      push_cast
      ring
    have hbd1 : ∀ u, ‖S.indicator (fun _ => (1 : ℂ)) u *
        spectralCharacter (-σ / (2 * Real.pi)) u‖ ≤ ‖spectralCharacter (-σ / (2 * Real.pi))‖ := by
      intro u
      by_cases hu : u ∈ S
      · simp only [indicator_of_mem hu, one_mul]
        exact (spectralCharacter (-σ / (2 * Real.pi))).norm_coe_le_norm u
      · simp only [indicator_of_notMem hu, zero_mul, norm_zero]
        exact norm_nonneg _
    have hm1 : Measurable (fun u => S.indicator (fun _ => (1 : ℂ)) u *
        spectralCharacter (-σ / (2 * Real.pi)) u) :=
      (measurable_const.indicator measurableSet_Icc).mul
        (spectralCharacter _).continuous.measurable
    rw [h1, BorelPVM.offDiagOpB_congr E hfun _ _ hm1 hbd1]
    have hpl := BorelPVM.offDiagOpB_proj_left_of E (spectralCharacter (-σ / (2 * Real.pi)))
      (spectralCharacter _).continuous.measurable
      (spectralCharacter _).norm_coe_le_norm measurableSet_Icc hm1 hbd1
    have hplx := congrArg (fun T : H →L[ℂ] H => T x) hpl
    rw [← hplx]
    change inner ℂ w ((borelRealSpectralCalculus E).unitary (-σ / (2 * Real.pi)) x) =
      inner ℂ w (P ((borelRealSpectralCalculus E).unitary (-σ / (2 * Real.pi)) x))
    rw [hPsa, hPid]
  have hzero := strip_eq_zero_of_real_eq_zero Real.pi_pos
    ((hcont w).sub hg_diff.continuous.continuousOn)
    (fun z hz0 hzpi => (hdiff w z hz0 hzpi).sub (hg_diff z))
    hmatch_real ((Real.pi : ℂ) * Complex.I) (by simp [Real.pi_pos.le]) (by simp)
  dsimp only [Pi.sub_apply] at hzero
  rw [htop, sub_eq_zero] at hzero
  have htop_eq : g ((Real.pi : ℂ) * Complex.I) =
      inner ℂ v (P ((borelRealSpectralCalculus E).calculus (halfExponentialCutoff n) x)) := by
    have h1 : g ((Real.pi : ℂ) * Complex.I) = inner ℂ w
        (BorelPVM.offDiagOpB E (stripPhase n ((Real.pi : ℂ) * Complex.I))
          (stripPhase_measurable n _) (stripPhase_bound n _) x) :=
      (BorelPVM.offDiagOpB_inner E _ _ _ w x).symm
    have hfun : stripPhase n ((Real.pi : ℂ) * Complex.I) =
        fun u => S.indicator (fun _ => (1 : ℂ)) u * halfExponentialCutoff n u := by
      funext u
      by_cases hu : u ∈ S
      · rw [stripPhase, indicator_of_mem hu, one_mul, one_mul]
        change Complex.exp (-Complex.I * ((Real.pi : ℂ) * Complex.I) * (u : ℂ) /
          (2 * (Real.pi : ℂ))) = (Real.exp (min (n : ℝ) u / 2) : ℂ)
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
        have hexp : -Complex.I * ((Real.pi : ℂ) * Complex.I) * (u : ℂ) /
            (2 * (Real.pi : ℂ)) = ((u / 2 : ℝ) : ℂ) := by
          have hi : -Complex.I * ((Real.pi : ℂ) * Complex.I) = (Real.pi : ℂ) := by
            linear_combination -(Real.pi : ℂ) * Complex.I_sq
          rw [hi, Complex.ofReal_div, Complex.ofReal_ofNat]
          field_simp [hpi]
        rw [hexp, Complex.ofReal_exp, min_eq_right hu.2]
      · have hu' : u ∉ Icc (-(n : ℝ)) n := hu
        rw [stripPhase, indicator_of_notMem hu', zero_mul, zero_mul]
    have hm1 : Measurable (fun u => S.indicator (fun _ => (1 : ℂ)) u *
        halfExponentialCutoff n u) :=
      (measurable_const.indicator measurableSet_Icc).mul
        (halfExponentialCutoff n).continuous.measurable
    have hb1 : ∀ u, ‖S.indicator (fun _ => (1 : ℂ)) u * halfExponentialCutoff n u‖ ≤
        ‖halfExponentialCutoff n‖ := fun u => by
      by_cases hu : u ∈ S
      · simp only [indicator_of_mem hu, one_mul]
        exact (halfExponentialCutoff n).norm_coe_le_norm u
      · simp only [indicator_of_notMem hu, zero_mul, norm_zero]
        exact norm_nonneg _
    rw [h1, BorelPVM.offDiagOpB_congr E hfun _ _ hm1 hb1]
    have hpl := BorelPVM.offDiagOpB_proj_left_of E (halfExponentialCutoff n)
      (halfExponentialCutoff n).continuous.measurable
      (halfExponentialCutoff n).norm_coe_le_norm measurableSet_Icc hm1 hb1
    have hplx := congrArg (fun T : H →L[ℂ] H => T x) hpl
    rw [← hplx]
    change inner ℂ (P v)
      (P ((borelRealSpectralCalculus E).calculus (halfExponentialCutoff n) x)) = _
    rw [← hPsa, ← ContinuousLinearMap.comp_apply, (E.proj S measurableSet_Icc).idempotent]
  rw [hPsa, hzero, htop_eq]

def flipBorelPVM (E : BorelPVM H) : BorelPVM H where
  proj S hS := E.proj (Neg.neg ⁻¹' S) (measurable_neg hS)
  proj_empty := by simpa only [Set.preimage_empty] using E.proj_empty
  proj_univ := by simpa only [Set.preimage_univ] using E.proj_univ
  proj_inter S T hS hT := by
    have h : Neg.neg ⁻¹' (S ∩ T) = (Neg.neg ⁻¹' S) ∩ (Neg.neg ⁻¹' T) := rfl
    simpa only [h] using E.proj_inter (Neg.neg ⁻¹' S) (Neg.neg ⁻¹' T)
      (measurable_neg hS) (measurable_neg hT)
  proj_iUnion_disjoint f hf hdisj x := by
    have hneg_disj : Pairwise (Function.onFun Disjoint fun n => Neg.neg ⁻¹' (f n)) := by
      intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      intro a hai haj
      exact Set.disjoint_left.mp (hdisj hij) hai haj
    have hU : Neg.neg ⁻¹' (⋃ n, f n) = ⋃ n, Neg.neg ⁻¹' (f n) := Set.preimage_iUnion
    simpa only [hU] using E.proj_iUnion_disjoint (fun n => Neg.neg ⁻¹' (f n))
      (fun n => measurable_neg (hf n)) hneg_disj x

theorem scalarPVMMeasureB_flipBorelPVM (E : BorelPVM H) (x : H) :
    BorelPVM.scalarPVMMeasureB (flipBorelPVM E) x =
      (BorelPVM.scalarPVMMeasureB E x).map Neg.neg := by
  refine Measure.ext fun S hS => ?_
  rw [Measure.map_apply measurable_neg hS, BorelPVM.scalarPVMMeasureB_apply _ x S hS,
    BorelPVM.scalarPVMMeasureB_apply _ x (Neg.neg ⁻¹' S) (measurable_neg hS)]
  rfl

private theorem offDiagIntegralB_conjBorelPVM (Θ : AntiunitaryInvolution H)
    (E : BorelPVM H) {f : ℝ → ℂ} (x y : H) :
    BorelPVM.offDiagIntegralB (Θ.conjBorelPVM E) f x y =
      starRingEnd ℂ (BorelPVM.offDiagIntegralB E (fun u => starRingEnd ℂ (f u))
        (Θ.toFun x) (Θ.toFun y)) := by
  have hs3 : Θ.toFun (x - Complex.I • y) = Θ.toFun x + Complex.I • Θ.toFun y := by
    rw [Θ.map_sub, Θ.map_smulc]
    simp [Complex.conj_I, sub_neg_eq_add]
  have hs4 : Θ.toFun (x + Complex.I • y) = Θ.toFun x - Complex.I • Θ.toFun y := by
    rw [Θ.map_add, Θ.map_smulc]
    simp [Complex.conj_I, sub_eq_add_neg]
  simp only [BorelPVM.offDiagIntegralB, Θ.scalarPVMMeasureB_conjBorelPVM,
    Θ.map_add x y, Θ.map_sub x y, hs3, hs4]
  simp only [map_div₀, map_add, map_sub, map_mul, Complex.conj_I, map_ofNat]
  rw [integral_conj, integral_conj, integral_conj, integral_conj]
  simp only [starRingEnd_self_apply]
  ring

private theorem offDiagIntegralB_flipBorelPVM (E : BorelPVM H) {f : ℝ → ℂ}
    (hf : Measurable f) (x y : H) :
    BorelPVM.offDiagIntegralB (flipBorelPVM E) f x y =
      BorelPVM.offDiagIntegralB E (fun u => f (-u)) x y := by
  simp only [BorelPVM.offDiagIntegralB, scalarPVMMeasureB_flipBorelPVM]
  rw [integral_map measurable_neg.aemeasurable hf.aestronglyMeasurable,
    integral_map measurable_neg.aemeasurable hf.aestronglyMeasurable,
    integral_map measurable_neg.aemeasurable hf.aestronglyMeasurable,
    integral_map measurable_neg.aemeasurable hf.aestronglyMeasurable]

private theorem expFun_norm_le_one (t u : ℝ) : ‖expFun t u‖ ≤ 1 := by
  unfold expFun
  have h : Complex.I * (t : ℂ) * (u : ℂ) = ((t * u : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

theorem borel_antiunitary_flip [Nontrivial H] (E : BorelPVM H) (Θ : AntiunitaryInvolution H)
    (hcomm : ∀ (t : ℝ) (x : H),
      Θ.toFun (((BorelPVM.stoneGroupB E).U t).toClm x) =
        ((BorelPVM.stoneGroupB E).U t).toClm (Θ.toFun x)) :
    Θ.conjBorelPVM (flipBorelPVM E) = E := by
  let F := Θ.conjBorelPVM (flipBorelPVM E)
  have hUeq : (BorelPVM.stoneGroupB F).U = (BorelPVM.stoneGroupB E).U := by
    funext t
    apply UnitaryOp.ext'
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    rw [BorelPVM.stoneGroupB_U_toClm_eq_offDiagOpB, BorelPVM.stoneGroupB_U_toClm_eq_offDiagOpB,
      BorelPVM.offDiagOpB_inner, offDiagIntegralB_conjBorelPVM Θ (flipBorelPVM E),
      offDiagIntegralB_flipBorelPVM E (f := fun u => (starRingEnd ℂ) (expFun t u))
        (Complex.continuous_conj.measurable.comp (expFun_measurable t))]
    have hfun : (fun u => (starRingEnd ℂ) (expFun t (-u))) = expFun t := by
      funext u
      simp only [expFun, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
        Complex.conj_ofReal, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg]
    rw [hfun, ← BorelPVM.offDiagOpB_inner E (expFun t) (expFun_measurable t) (expFun_norm_le_one t),
      ← BorelPVM.stoneGroupB_U_toClm_eq_offDiagOpB, inner_conj_symm]
    have hΘ := Θ.antiunitary (Θ.toFun x) (((BorelPVM.stoneGroupB E).U t).toClm (Θ.toFun y))
    rw [Θ.involution, hcomm t (Θ.toFun y), Θ.involution] at hΘ
    exact hΘ.symm
  have hG : BorelPVM.stoneGroupB F = BorelPVM.stoneGroupB E := by
    cases h1 : BorelPVM.stoneGroupB F
    cases h2 : BorelPVM.stoneGroupB E
    rw [h1, h2] at hUeq
    cases hUeq
    rfl
  have hgen : (BorelPVM.stoneGroupB F).generator = (BorelPVM.stoneGroupB E).generator :=
    congrArg StronglyContUnitaryGroup.generator hG
  let sE : SpectralMeasureB (BorelPVM.stoneGroupB E).generator (stones_theorem_reverse _) :=
    ⟨E, BorelPVM.representsBW_of_eq_unbOperatorB _ _ E (BorelPVM.generator_stoneGroupB E)⟩
  let sF : SpectralMeasureB (BorelPVM.stoneGroupB E).generator (stones_theorem_reverse _) :=
    ⟨F, BorelPVM.representsBW_of_eq_unbOperatorB _ _ F
      (hgen.symm.trans (BorelPVM.generator_stoneGroupB F))⟩
  exact congrArg SpectralMeasureB.pvm (spectralMeasureB_subsingleton sF sE)

theorem borel_antiunitary_calculus [Nontrivial H] (E : BorelPVM H) (Θ : AntiunitaryInvolution H)
    (hcomm : ∀ (t : ℝ) (x : H),
      Θ.toFun (((BorelPVM.stoneGroupB E).U t).toClm x) =
        ((BorelPVM.stoneGroupB E).U t).toClm (Θ.toFun x))
    (f : BoundedContinuousFunction ℝ ℂ) (x : H) :
    Θ.toFun ((borelRealSpectralCalculus E).calculus f x) =
      BorelPVM.offDiagOpB E (fun u => starRingEnd ℂ (f (-u)))
        (Complex.continuous_conj.measurable.comp (f.continuous.comp continuous_neg).measurable)
        (C := ‖f‖) (fun u => by
          rw [Complex.norm_conj]
          exact f.norm_coe_le_norm (-u)) (Θ.toFun x) := by
  have hflip := borel_antiunitary_flip E Θ hcomm
  apply ext_inner_left ℂ
  intro w
  have hL : inner ℂ w (Θ.toFun ((borelRealSpectralCalculus E).calculus f x)) =
      (starRingEnd ℂ) (inner ℂ (Θ.toFun w) ((borelRealSpectralCalculus E).calculus f x)) := by
    have h := Θ.antiunitary (Θ.toFun w) ((borelRealSpectralCalculus E).calculus f x)
    rw [Θ.involution] at h
    rw [h, inner_conj_symm]
  rw [hL]
  change (starRingEnd ℂ) (inner ℂ (Θ.toFun w) (BorelPVM.offDiagOpB E f _ _ x)) =
    inner ℂ w (BorelPVM.offDiagOpB E (fun u => (starRingEnd ℂ) (f (-u))) _ _ (Θ.toFun x))
  rw [BorelPVM.offDiagOpB_inner, BorelPVM.offDiagOpB_inner]
  have h1 : BorelPVM.offDiagIntegralB E f (Θ.toFun w) x =
      BorelPVM.offDiagIntegralB (Θ.conjBorelPVM (flipBorelPVM E)) f (Θ.toFun w) x := by
    rw [hflip]
  rw [h1, offDiagIntegralB_conjBorelPVM Θ (flipBorelPVM E), Θ.involution,
    offDiagIntegralB_flipBorelPVM E (f := fun u => (starRingEnd ℂ) (f u))
      (Complex.continuous_conj.measurable.comp f.continuous.measurable),
    starRingEnd_self_apply]

theorem borel_antiunitary_proj_Icc [Nontrivial H] (E : BorelPVM H) (Θ : AntiunitaryInvolution H)
    (hcomm : ∀ (t : ℝ) (x : H),
      Θ.toFun (((BorelPVM.stoneGroupB E).U t).toClm x) =
        ((BorelPVM.stoneGroupB E).U t).toClm (Θ.toFun x)) (n : ℕ) (x : H) :
    Θ.toFun ((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm x) =
      (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm (Θ.toFun x) := by
  have hflip := borel_antiunitary_flip E Θ hcomm
  have hS : Neg.neg ⁻¹' (Icc (-(n : ℝ)) n) = Icc (-(n : ℝ)) n := by
    ext u
    simp only [Set.mem_preimage, mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hp := congrArg (fun F : BorelPVM H =>
    (F.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm (Θ.toFun x)) hflip
  change Θ.toFun ((E.proj (Neg.neg ⁻¹' (Icc (-(n : ℝ)) n)) (measurable_neg measurableSet_Icc)).toClm
      (Θ.toFun (Θ.toFun x))) =
    (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm (Θ.toFun x) at hp
  rw [Θ.involution] at hp
  have heq : E.proj (Neg.neg ⁻¹' (Icc (-(n : ℝ)) n)) (measurable_neg measurableSet_Icc) =
      E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc := by
    congr 1
  rwa [heq] at hp

private def gaussBCF (ε : ℝ) (hε : 0 < ε) : BoundedContinuousFunction ℝ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun u : ℝ => ((Real.exp (-ε * u ^ 2) : ℝ) : ℂ))
    (by fun_prop) 1 (fun u => by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u]))

private def shiftedGaussBCF (ε : ℝ) (hε : 0 < ε) : BoundedContinuousFunction ℝ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun u : ℝ => ((Real.exp (u / 2 - ε * u ^ 2) : ℝ) : ℂ))
    (by fun_prop) (Real.exp (1 / (16 * ε))) (fun u => by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.mpr
      have hsq : 0 ≤ ε * (u - 1 / (4 * ε)) ^ 2 := mul_nonneg hε.le (sq_nonneg _)
      have hid : 1 / (16 * ε) - (u / 2 - ε * u ^ 2) = ε * (u - 1 / (4 * ε)) ^ 2 := by
        field_simp [hε.ne']
        ring
      linarith)

private theorem borel_gaussian_smear_eq_aux (E : BorelPVM H) (v : ℝ≥0)
    (g : BoundedContinuousFunction ℝ ℂ)
    (hg : ∀ u : ℝ, g u = ((Real.exp (-(v : ℝ) / 2 * u ^ 2) : ℝ) : ℂ)) (x : H) :
    (borelRealSpectralCalculus E).calculus g x =
      ∫ t : ℝ, (borelRealSpectralCalculus E).unitary t x ∂(gaussianReal 0 v) := by
  have hcont : Continuous (fun t : ℝ => (borelRealSpectralCalculus E).unitary t x) :=
    (borelRealSpectralCalculus E).continuous_unitary_apply x
  have hint : Integrable (fun t : ℝ => (borelRealSpectralCalculus E).unitary t x)
      (gaussianReal 0 v) :=
    (integrable_const ‖x‖).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun t => by
        rw [(borelRealSpectralCalculus E).norm_unitary_apply])
  apply ext_inner_left ℂ
  intro w
  rw [← integral_inner hint]
  have hfub (y : H) :
      ∫ t : ℝ, (∫ u : ℝ, expFun t u ∂(BorelPVM.scalarPVMMeasureB E y)) ∂(gaussianReal 0 v) =
        ∫ u : ℝ, g u ∂(BorelPVM.scalarPVMMeasureB E y) := by
    let μ := BorelPVM.scalarPVMMeasureB E y
    have hprod : Integrable (Function.uncurry fun t u => expFun t u)
        ((gaussianReal 0 v).prod μ) := by
      refine (integrable_const (1 : ℝ)).mono' ?_
        (ae_of_all _ fun p => expFun_norm_le_one p.1 p.2)
      have hmc : Continuous (fun p : ℝ × ℝ => Complex.exp (Complex.I * (p.1 : ℂ) * (p.2 : ℂ))) := by
        fun_prop
      exact hmc.aestronglyMeasurable
    rw [integral_integral_swap hprod]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    have hcf : ∫ t : ℝ, expFun t u ∂(gaussianReal 0 v) = charFun (gaussianReal 0 v) u := by
      rw [MeasureTheory.charFun_apply_real]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp only [expFun]
      congr 1
      ring
    rw [hcf, ProbabilityTheory.charFun_gaussianReal, hg u, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hstep : ∀ t : ℝ, inner ℂ w ((borelRealSpectralCalculus E).unitary t x) =
      BorelPVM.offDiagIntegralB E (expFun t) w x := fun t => by
    rw [borelRealSpectralCalculus_unitary_eq, BorelPVM.stoneGroupB_U_toClm_eq_offDiagOpB,
      BorelPVM.offDiagOpB_inner]
  simp_rw [hstep]
  change inner ℂ w (BorelPVM.offDiagOpB E g _ _ x) =
    ∫ t : ℝ, BorelPVM.offDiagIntegralB E (expFun t) w x ∂(gaussianReal 0 v)
  rw [BorelPVM.offDiagOpB_inner]
  have hint_sc (y : H) : Integrable (fun t : ℝ =>
      ∫ u : ℝ, expFun t u ∂(BorelPVM.scalarPVMMeasureB E y)) (gaussianReal 0 v) := by
    refine (integrable_const (1 * ‖y‖ ^ 2)).mono' ?_
      (ae_of_all _ fun t => BorelPVM.norm_integral_scalarPVMMeasureB_le E y (expFun_norm_le_one t))
    have hmc : Continuous (fun t : ℝ =>
        ∫ u : ℝ, expFun t u ∂(BorelPVM.scalarPVMMeasureB E y)) := by
      have hc (t : ℝ) : ∫ u : ℝ, expFun t u ∂(BorelPVM.scalarPVMMeasureB E y) =
          inner ℂ y (((BorelPVM.stoneGroupB E).U t).toClm y) := by
        rw [BorelPVM.stoneGroupB_U_toClm_eq_offDiagOpB, BorelPVM.inner_offDiagOpB_self]
      simp_rw [hc]
      exact continuous_const.inner ((BorelPVM.stoneGroupB E).strong_continuity y)
    exact hmc.aestronglyMeasurable
  unfold BorelPVM.offDiagIntegralB
  rw [integral_div]
  congr 1
  have h1 : Integrable (fun a : ℝ =>
      ∫ u : ℝ, expFun a u ∂(BorelPVM.scalarPVMMeasureB E (w + x)) -
      ∫ u : ℝ, expFun a u ∂(BorelPVM.scalarPVMMeasureB E (w - x))) (gaussianReal 0 v) :=
    (hint_sc (w + x)).sub (hint_sc (w - x))
  have h2 : Integrable (fun a : ℝ =>
      (∫ u : ℝ, expFun a u ∂(BorelPVM.scalarPVMMeasureB E (w - Complex.I • x)) -
      ∫ u : ℝ, expFun a u ∂(BorelPVM.scalarPVMMeasureB E (w + Complex.I • x))) * Complex.I)
      (gaussianReal 0 v) :=
    ((hint_sc (w - Complex.I • x)).sub (hint_sc (w + Complex.I • x))).mul_const Complex.I
  rw [integral_add h1 h2, integral_sub (hint_sc _) (hint_sc _), integral_mul_const,
    integral_sub (hint_sc _) (hint_sc _), hfub, hfub, hfub, hfub]

theorem borel_gaussian_smear_eq (E : BorelPVM H) {ε : ℝ} (hε : 0 < ε) (x : H) :
    (borelRealSpectralCalculus E).calculus (gaussBCF ε hε) x =
      ∫ t : ℝ, (borelRealSpectralCalculus E).unitary t x
        ∂(gaussianReal 0 ⟨2 * ε, by positivity⟩) :=
  borel_gaussian_smear_eq_aux E ⟨2 * ε, by positivity⟩ (gaussBCF ε hε)
    (fun u => by
      change ((Real.exp (-ε * u ^ 2) : ℝ) : ℂ) = ((Real.exp (-(2 * ε) / 2 * u ^ 2) : ℝ) : ℂ)
      congr 2
      ring) x

theorem borel_halfGraph_symmetric [Nontrivial H] (E : BorelPVM H) (Θ : AntiunitaryInvolution H)
    (hcomm : ∀ (t : ℝ) (x : H),
      Θ.toFun (((BorelPVM.stoneGroupB E).U t).toClm x) =
        ((BorelPVM.stoneGroupB E).U t).toClm (Θ.toFun x))
    {u v : H} (huv : (u, Θ.toFun v) ∈ (borelRealSpectralCalculus E).halfGraph) :
    (v, Θ.toFun u) ∈ (borelRealSpectralCalculus E).halfGraph := by
  let D := borelRealSpectralCalculus E
  apply halfGraph_of_proj_Icc_eq E
  intro n
  let S := Icc (-(n : ℝ)) n
  let P := (E.proj S measurableSet_Icc).toClm
  have hPn_uv : P (Θ.toFun v) = P (D.calculus (halfExponentialCutoff n) u) := by
    have ht1 : Tendsto (fun k : ℕ => P (D.calculus (halfExponentialCutoff k) u)) atTop
        (𝓝 (P (Θ.toFun v))) := (P.continuous.tendsto _).comp huv
    have ht2 : Tendsto (fun k : ℕ => P (D.calculus (halfExponentialCutoff k) u)) atTop
        (𝓝 (P (D.calculus (halfExponentialCutoff n) u))) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop n] with k hk
      have h1 := BorelPVM.offDiagOpB_proj_left_of E (halfExponentialCutoff n)
        (halfExponentialCutoff n).continuous.measurable
        (halfExponentialCutoff n).norm_coe_le_norm measurableSet_Icc
        ((measurable_const.indicator measurableSet_Icc).mul
          (halfExponentialCutoff n).continuous.measurable)
        (fun r => by
          change ‖(Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) r *
            halfExponentialCutoff n r‖ ≤ ‖halfExponentialCutoff n‖
          by_cases hr : r ∈ Icc (-(n : ℝ)) n
          · rw [indicator_of_mem hr, one_mul]
            exact (halfExponentialCutoff n).norm_coe_le_norm r
          · rw [indicator_of_notMem hr, zero_mul, norm_zero]
            exact norm_nonneg _)
      have h2 := BorelPVM.offDiagOpB_proj_left_of E (halfExponentialCutoff k)
        (halfExponentialCutoff k).continuous.measurable
        (halfExponentialCutoff k).norm_coe_le_norm measurableSet_Icc
        ((measurable_const.indicator measurableSet_Icc).mul
          (halfExponentialCutoff k).continuous.measurable)
        (fun r => by
          change ‖(Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) r *
            halfExponentialCutoff k r‖ ≤ ‖halfExponentialCutoff k‖
          by_cases hr : r ∈ Icc (-(n : ℝ)) n
          · rw [indicator_of_mem hr, one_mul]
            exact (halfExponentialCutoff k).norm_coe_le_norm r
          · rw [indicator_of_notMem hr, zero_mul, norm_zero]
            exact norm_nonneg _)
      change ((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm.comp
          (BorelPVM.offDiagOpB E (halfExponentialCutoff n)
            (halfExponentialCutoff n).continuous.measurable
            (halfExponentialCutoff n).norm_coe_le_norm)) u =
        ((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm.comp
          (BorelPVM.offDiagOpB E (halfExponentialCutoff k)
            (halfExponentialCutoff k).continuous.measurable
            (halfExponentialCutoff k).norm_coe_le_norm)) u
      rw [h1, h2]
      refine congrArg (fun T : H →L[ℂ] H => T u) (BorelPVM.offDiagOpB_congr E (funext fun r => ?_)
        _ _ _ _)
      by_cases hr : r ∈ Icc (-(n : ℝ)) n
      · simp only [indicator_of_mem hr, one_mul]
        change (Real.exp (min (n : ℝ) r / 2) : ℂ) = (Real.exp (min (k : ℝ) r / 2) : ℂ)
        rw [min_eq_right hr.2, min_eq_right (hr.2.trans (Nat.cast_le.mpr hk))]
      · simp only [indicator_of_notMem hr, zero_mul]
    exact tendsto_nhds_unique ht1 ht2
  have hΘ := congrArg Θ.toFun hPn_uv
  rw [borel_antiunitary_proj_Icc E Θ hcomm n, Θ.involution,
    borel_antiunitary_proj_Icc E Θ hcomm n, borel_antiunitary_calculus E Θ hcomm] at hΘ
  let g_plus : ℝ → ℂ := fun r => S.indicator (fun _ => (1 : ℂ)) r * halfExponentialCutoff n r
  let g_minus : ℝ → ℂ := fun r =>
    S.indicator (fun _ => (1 : ℂ)) r * (starRingEnd ℂ) (halfExponentialCutoff n (-r))
  have hmp : Measurable g_plus :=
    (measurable_const.indicator measurableSet_Icc).mul
      (halfExponentialCutoff n).continuous.measurable
  have hbp : ∀ r, ‖g_plus r‖ ≤ ‖halfExponentialCutoff n‖ := fun r => by
    by_cases hr : r ∈ S
    · simp only [g_plus, indicator_of_mem hr, one_mul]
      exact (halfExponentialCutoff n).norm_coe_le_norm r
    · simp only [g_plus, indicator_of_notMem hr, zero_mul, norm_zero]
      exact norm_nonneg _
  have hmm : Measurable g_minus :=
    (measurable_const.indicator measurableSet_Icc).mul
      (Complex.continuous_conj.measurable.comp
        ((halfExponentialCutoff n).continuous.comp continuous_neg).measurable)
  have hbm : ∀ r, ‖g_minus r‖ ≤ ‖halfExponentialCutoff n‖ := fun r => by
    by_cases hr : r ∈ S
    · simp only [g_minus, indicator_of_mem hr, one_mul, Complex.norm_conj]
      exact (halfExponentialCutoff n).norm_coe_le_norm (-r)
    · simp only [g_minus, indicator_of_notMem hr, zero_mul, norm_zero]
      exact norm_nonneg _
  have hpm : (BorelPVM.offDiagOpB E g_plus hmp hbp).comp (BorelPVM.offDiagOpB E g_minus hmm hbm) =
      P := by
    rw [BorelPVM.offDiagOpB_mul E g_plus g_minus hmp hbp hmm hbm (hmm.mul hmp)
      (Cp := ‖halfExponentialCutoff n‖ * ‖halfExponentialCutoff n‖)
      (fun r => by
        rw [norm_mul]
        exact mul_le_mul (hbm r) (hbp r) (norm_nonneg _) (norm_nonneg _))]
    have hprod : (fun r => g_minus r * g_plus r) =
        fun r => S.indicator (fun _ => (1 : ℂ)) r := by
      funext r
      by_cases hr : r ∈ S
      · simp only [g_minus, g_plus, indicator_of_mem hr, one_mul]
        change (starRingEnd ℂ) (Real.exp (min (n : ℝ) (-r) / 2) : ℂ) *
          (Real.exp (min (n : ℝ) r / 2) : ℂ) = 1
        rw [Complex.conj_ofReal, min_eq_right (by linarith [hr.1]), min_eq_right hr.2,
          ← Complex.ofReal_mul, ← Real.exp_add]
        have hz : -r / 2 + r / 2 = 0 := by ring
        rw [hz, Real.exp_zero, Complex.ofReal_one]
      · simp only [g_minus, g_plus, indicator_of_notMem hr, zero_mul]
    rw [BorelPVM.offDiagOpB_congr E hprod _ _ (measurable_const.indicator measurableSet_Icc)
      (C₂ := 1) (fun r => by
        by_cases hr : r ∈ S <;> simp [indicator_of_mem, indicator_of_notMem, hr]),
      BorelPVM.offDiagOpB_indicator]
  have h1 : P (D.calculus (halfExponentialCutoff n) v) =
      BorelPVM.offDiagOpB E g_plus hmp hbp (P v) := by
    have hpl := BorelPVM.offDiagOpB_proj_left_of E (halfExponentialCutoff n)
      (halfExponentialCutoff n).continuous.measurable
      (halfExponentialCutoff n).norm_coe_le_norm measurableSet_Icc hmp hbp
    have hpr := BorelPVM.offDiagOpB_proj_right_of E g_plus hmp hbp measurableSet_Icc
      ((measurable_const.indicator measurableSet_Icc).mul hmp)
      (fun r => by
        change ‖(Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) r * g_plus r‖ ≤
          ‖halfExponentialCutoff n‖
        by_cases hr : r ∈ Icc (-(n : ℝ)) n
        · rw [indicator_of_mem hr, one_mul]; exact hbp r
        · rw [indicator_of_notMem hr, zero_mul, norm_zero]; exact norm_nonneg _)
    have hpr' : (BorelPVM.offDiagOpB E g_plus hmp hbp).comp P =
        BorelPVM.offDiagOpB E g_plus hmp hbp := by
      rw [hpr]
      refine BorelPVM.offDiagOpB_congr E (funext fun r => ?_) _ _ _ _
      by_cases hr : r ∈ Icc (-(n : ℝ)) n
      · simp only [g_plus, S, indicator_of_mem hr, one_mul]
      · simp only [g_plus, S, indicator_of_notMem hr, zero_mul]
    change ((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm.comp
        (BorelPVM.offDiagOpB E (halfExponentialCutoff n)
          (halfExponentialCutoff n).continuous.measurable
          (halfExponentialCutoff n).norm_coe_le_norm)) v =
      ((BorelPVM.offDiagOpB E g_plus hmp hbp).comp P) v
    rw [hpl, hpr']
  have h2 : P (BorelPVM.offDiagOpB E (fun r => (starRingEnd ℂ) (halfExponentialCutoff n (-r)))
        (Complex.continuous_conj.measurable.comp
          ((halfExponentialCutoff n).continuous.comp continuous_neg).measurable)
        (C := ‖halfExponentialCutoff n‖)
        (fun r => by rw [Complex.norm_conj]; exact (halfExponentialCutoff n).norm_coe_le_norm (-r))
        (Θ.toFun u)) = BorelPVM.offDiagOpB E g_minus hmm hbm (Θ.toFun u) := by
    have hpl := BorelPVM.offDiagOpB_proj_left_of E
      (fun r => (starRingEnd ℂ) (halfExponentialCutoff n (-r)))
      (Complex.continuous_conj.measurable.comp
        ((halfExponentialCutoff n).continuous.comp continuous_neg).measurable)
      (C := ‖halfExponentialCutoff n‖)
      (fun r => by rw [Complex.norm_conj]; exact (halfExponentialCutoff n).norm_coe_le_norm (-r))
      measurableSet_Icc hmm hbm
    exact congrArg (fun T : H →L[ℂ] H => T (Θ.toFun u)) hpl
  rw [h1, hΘ, h2]
  change P (Θ.toFun u) =
    ((BorelPVM.offDiagOpB E g_plus hmp hbp).comp (BorelPVM.offDiagOpB E g_minus hmm hbm))
      (Θ.toFun u)
  rw [hpm]

set_option backward.isDefEq.respectTransparency false in
theorem longo_borchers_standard_subspace_eq [Nontrivial H] (E : BorelPVM H)
    (Θ : AntiunitaryInvolution H)
    (hcomm : ∀ (t : ℝ) (x : H),
      Θ.toFun (((BorelPVM.stoneGroupB E).U t).toClm x) =
        ((BorelPVM.stoneGroupB E).U t).toClm (Θ.toFun x))
    (K : Submodule ℝ H) (hKclosed : IsClosed (K : Set H))
    (hKsub : ∀ x ∈ K, (x, Θ.toFun x) ∈ (borelRealSpectralCalculus E).halfGraph)
    (hKinv : ∀ (t : ℝ) (x : H), x ∈ K → (borelRealSpectralCalculus E).unitary t x ∈ K)
    (hKdense : Dense {z : H | ∃ a ∈ K, ∃ b ∈ K, z = a + Complex.I • b}) :
    ∀ x : H, (x, Θ.toFun x) ∈ (borelRealSpectralCalculus E).halfGraph → x ∈ K := by
  let D := borelRealSpectralCalculus E
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  have _ : CompleteSpace K := hKclosed.completeSpace_coe
  have _ : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  have hsmear_mem : ∀ {ε : ℝ} (hε : 0 < ε) (x : H), x ∈ K → D.calculus (gaussBCF ε hε) x ∈ K := by
    intro ε hε x hx
    rw [borel_gaussian_smear_eq E hε x]
    have horth : ∀ w ∈ Kᗮ,
        inner ℝ w (∫ t : ℝ, D.unitary t x ∂(gaussianReal 0 ⟨2 * ε, by positivity⟩)) = 0 := by
      intro w hw
      have hint : Integrable (fun t : ℝ => D.unitary t x)
          (gaussianReal 0 ⟨2 * ε, by positivity⟩) :=
        (integrable_const ‖x‖).mono' (D.continuous_unitary_apply x).aestronglyMeasurable
          (ae_of_all _ fun t => by rw [D.norm_unitary_apply])
      rw [← integral_inner hint]
      have h0 : ∀ t : ℝ, inner ℝ w (D.unitary t x) = 0 := fun t =>
        real_inner_comm (D.unitary t x) w ▸ (Submodule.mem_orthogonal K w).mp hw _ (hKinv t x hx)
      simp_rw [h0]
      exact integral_zero _ _
    have hmem : (∫ t : ℝ, D.unitary t x ∂(gaussianReal 0 ⟨2 * ε, by positivity⟩)) ∈ Kᗮᗮ :=
      (Submodule.mem_orthogonal Kᗮ _).mpr fun w hw => horth w hw
    rw [Submodule.orthogonal_orthogonal_eq_closure] at hmem
    change (∫ t : ℝ, D.unitary t x ∂(gaussianReal 0 ⟨2 * ε, by positivity⟩)) ∈ (K : Set H)
    rw [← hKclosed.closure_eq]
    exact hmem
  have hS_eq : ∀ {ε : ℝ} (hε : 0 < ε) (y : H),
      (y, Θ.toFun y) ∈ D.halfGraph →
        Θ.toFun (D.calculus (shiftedGaussBCF ε hε) y) = D.calculus (gaussBCF ε hε) y := by
    intro ε hε y hy
    have ht1 : Tendsto (fun n : ℕ =>
        D.calculus (gaussBCF ε hε) (D.calculus (halfExponentialCutoff n) y)) atTop
        (𝓝 (D.calculus (gaussBCF ε hε) (Θ.toFun y))) :=
      ((D.calculus (gaussBCF ε hε)).continuous.tendsto _).comp hy
    have ht2 : Tendsto (fun n : ℕ =>
        D.calculus (gaussBCF ε hε) (D.calculus (halfExponentialCutoff n) y)) atTop
        (𝓝 (D.calculus (shiftedGaussBCF ε hε) y)) := by
      have h := BorelPVM.offDiagOpB_tendsto_strong E
        (g := fun n u => (gaussBCF ε hε * halfExponentialCutoff n) u)
        (G := (shiftedGaussBCF ε hε : ℝ → ℂ))
        (C := Real.exp (1 / (16 * ε)))
        (fun n => (gaussBCF ε hε * halfExponentialCutoff n).continuous.measurable)
        (fun n u => by
          change ‖((Real.exp (-ε * u ^ 2) : ℝ) : ℂ) * (Real.exp (min (n : ℝ) u / 2) : ℂ)‖ ≤ _
          rw [← Complex.ofReal_mul, ← Real.exp_add, Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_pos _).le]
          apply Real.exp_le_exp.mpr
          have h1 : min (n : ℝ) u / 2 ≤ u / 2 :=
            div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
          have h2 : u / 2 - ε * u ^ 2 ≤ 1 / (16 * ε) := by
            have hsq : 0 ≤ ε * (u - 1 / (4 * ε)) ^ 2 := mul_nonneg hε.le (sq_nonneg _)
            have hid : 1 / (16 * ε) - (u / 2 - ε * u ^ 2) = ε * (u - 1 / (4 * ε)) ^ 2 := by
              field_simp [hε.ne']; ring
            linarith
          linarith)
        (shiftedGaussBCF ε hε).continuous.measurable
        (fun u => by
          change ‖((Real.exp (u / 2 - ε * u ^ 2) : ℝ) : ℂ)‖ ≤ Real.exp (1 / (16 * ε))
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          apply Real.exp_le_exp.mpr
          have hsq : 0 ≤ ε * (u - 1 / (4 * ε)) ^ 2 := mul_nonneg hε.le (sq_nonneg _)
          have hid : 1 / (16 * ε) - (u / 2 - ε * u ^ 2) = ε * (u - 1 / (4 * ε)) ^ 2 := by
            field_simp [hε.ne']; ring
          linarith)
        (fun u => by
          obtain ⟨N, hN⟩ := exists_nat_ge u
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop N] with n hn
          symm
          change ((Real.exp (-ε * u ^ 2) : ℝ) : ℂ) * (Real.exp (min (n : ℝ) u / 2) : ℂ) =
            ((Real.exp (u / 2 - ε * u ^ 2) : ℝ) : ℂ)
          rw [min_eq_right (hN.trans (Nat.cast_le.mpr hn)), ← Complex.ofReal_mul, ← Real.exp_add]
          congr 2
          ring) y
      refine h.congr fun n => ?_
      change BorelPVM.offDiagOpB E _ _ _ y =
        (D.calculus (gaussBCF ε hε) * D.calculus (halfExponentialCutoff n)) y
      rw [← map_mul]
      exact congrArg (fun T : H →L[ℂ] H => T y) (BorelPVM.offDiagOpB_congr E rfl _ _ _ _)
    have heq := tendsto_nhds_unique ht1 ht2
    have hΘ := congrArg Θ.toFun heq.symm
    rw [borel_antiunitary_calculus E Θ hcomm (gaussBCF ε hε)] at hΘ
    have heven : (fun u : ℝ => (starRingEnd ℂ) (gaussBCF ε hε (-u))) = (gaussBCF ε hε : ℝ → ℂ) := by
      funext u
      change (starRingEnd ℂ) ((Real.exp (-ε * (-u) ^ 2) : ℝ) : ℂ) =
        ((Real.exp (-ε * u ^ 2) : ℝ) : ℂ)
      rw [Complex.conj_ofReal, neg_sq]
    rw [BorelPVM.offDiagOpB_congr E heven _ _ (gaussBCF ε hε).continuous.measurable
      (gaussBCF ε hε).norm_coe_le_norm, Θ.involution] at hΘ
    exact hΘ
  intro x hx
  have hsmear_x : ∀ ε : ℝ, (hε : 0 < ε) → D.calculus (gaussBCF ε hε) x ∈ K := by
    intro ε hε
    let T := D.calculus (gaussBCF ε hε)
    let S : H → H := fun v => Θ.toFun (D.calculus (shiftedGaussBCF ε hε) v)
    have hScont : Continuous S := Θ.continuous.comp (D.calculus (shiftedGaussBCF ε hε)).continuous
    have h2mem : (2 : ℝ) • T x ∈ K := by
      let F : H → H := fun v => T v + S v
      have hFcont : Continuous F := T.continuous.add hScont
      have hFx : F x = (2 : ℝ) • T x := by
        dsimp [F, S]
        rw [hS_eq hε x hx, two_smul]
      rw [← hFx]
      have hmem_pre : x ∈ F ⁻¹' (K : Set H) := by
        refine (hKdense.induction ?_ (hKclosed.preimage hFcont) x)
        rintro _ ⟨a, ha, b, hb, rfl⟩
        change T (a + Complex.I • b) + S (a + Complex.I • b) ∈ K
        have hSa : S a = T a := hS_eq hε a (hKsub a ha)
        have hSb : S (Complex.I • b) = -(Complex.I • T b) := by
          dsimp [S]
          rw [map_smul, Θ.map_smulc, Complex.conj_I, neg_smul, hS_eq hε b (hKsub b hb)]
        have hSadd : S (a + Complex.I • b) = S a + S (Complex.I • b) := by
          dsimp [S]
          rw [map_add, Θ.map_add]
        rw [map_add, map_smul, hSadd, hSa, hSb]
        have hcancel : T a + Complex.I • T b + (T a + -(Complex.I • T b)) = (2 : ℝ) • T a := by
          rw [two_smul]
          abel
        rw [hcancel]
        exact K.smul_mem (2 : ℝ) (hsmear_mem hε a ha)
      exact hmem_pre
    have hhalf := K.smul_mem (1 / 2 : ℝ) h2mem
    simpa [smul_smul] using hhalf
  have hlim : Tendsto (fun n : ℕ => D.calculus (gaussBCF (1 / ((n : ℝ) + 1)) (by positivity)) x)
      atTop (𝓝 x) := by
    have h := BorelPVM.offDiagOpB_tendsto_strong E
      (g := fun n => (gaussBCF (1 / ((n : ℝ) + 1)) (by positivity) : ℝ → ℂ))
      (G := fun _ => (1 : ℂ)) (C := 1)
      (fun n => (gaussBCF _ _).continuous.measurable)
      (fun n u => by
        change ‖((Real.exp (-(1 / ((n : ℝ) + 1)) * u ^ 2) : ℝ) : ℂ)‖ ≤ 1
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (by
          have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          nlinarith [div_nonneg zero_le_one hp.le, sq_nonneg u]))
      measurable_const (fun _ => by simp)
      (fun u => by
        have ht : Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1)) * u ^ 2) atTop (𝓝 0) := by
          have hd : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using (hd.neg).mul_const (u ^ 2)
        have he := (Complex.continuous_ofReal.comp Real.continuous_exp).tendsto 0 |>.comp ht
        change Tendsto (fun n : ℕ => ((Real.exp (-(1 / ((n : ℝ) + 1)) * u ^ 2) : ℝ) : ℂ))
          atTop (𝓝 1)
        simpa only [Function.comp_def, Real.exp_zero, Complex.ofReal_one] using he) x
    rw [BorelPVM.offDiagOpB_one, _root_.one_apply_eq_self] at h
    refine h.congr fun n => ?_
    exact congrArg (fun T : H →L[ℂ] H => T x) (BorelPVM.offDiagOpB_congr E rfl _ _ _ _)
  exact hKclosed.mem_of_tendsto hlim (Eventually.of_forall fun n => hsmear_x _ (by positivity))

private theorem halfGraph_integrable_exp (E : BorelPVM H) {x y : H}
    (hxy : (x, y) ∈ (borelRealSpectralCalculus E).halfGraph) :
    Integrable (fun u : ℝ => Real.exp u) (BorelPVM.scalarPVMMeasureB E x) := by
  let μ := BorelPVM.scalarPVMMeasureB E x
  let D := borelRealSpectralCalculus E
  have hbound : ∀ n : ℕ,
      ∫ u, (Icc (-(n : ℝ)) n).indicator (fun u => Real.exp u) u ∂μ ≤ ‖y‖ ^ 2 := by
    intro n
    have ht1 : Tendsto (fun k : ℕ =>
        (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm
          (D.calculus (halfExponentialCutoff k) x))
        atTop (𝓝 ((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm y)) :=
      ((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm.continuous.tendsto _).comp hxy
    have hconst : ∀ k : ℕ, n ≤ k →
        (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm
          (D.calculus (halfExponentialCutoff k) x) =
        (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm
          (D.calculus (halfExponentialCutoff n) x) := by
      intro k hk
      let S := Icc (-(n : ℝ)) n
      have h1 := BorelPVM.offDiagOpB_proj_left_of E (halfExponentialCutoff n)
        (halfExponentialCutoff n).continuous.measurable
        (halfExponentialCutoff n).norm_coe_le_norm measurableSet_Icc
        ((measurable_const.indicator measurableSet_Icc).mul
          (halfExponentialCutoff n).continuous.measurable)
        (fun r => by
          change ‖(Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) r *
            halfExponentialCutoff n r‖ ≤ ‖halfExponentialCutoff n‖
          by_cases hr : r ∈ Icc (-(n : ℝ)) n
          · rw [indicator_of_mem hr, one_mul]
            exact (halfExponentialCutoff n).norm_coe_le_norm r
          · rw [indicator_of_notMem hr, zero_mul, norm_zero]
            exact norm_nonneg _)
      have h2 := BorelPVM.offDiagOpB_proj_left_of E (halfExponentialCutoff k)
        (halfExponentialCutoff k).continuous.measurable
        (halfExponentialCutoff k).norm_coe_le_norm measurableSet_Icc
        ((measurable_const.indicator measurableSet_Icc).mul
          (halfExponentialCutoff k).continuous.measurable)
        (fun r => by
          change ‖(Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) r *
            halfExponentialCutoff k r‖ ≤ ‖halfExponentialCutoff k‖
          by_cases hr : r ∈ Icc (-(n : ℝ)) n
          · rw [indicator_of_mem hr, one_mul]
            exact (halfExponentialCutoff k).norm_coe_le_norm r
          · rw [indicator_of_notMem hr, zero_mul, norm_zero]
            exact norm_nonneg _)
      change ((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm.comp
          (BorelPVM.offDiagOpB E (halfExponentialCutoff k)
            (halfExponentialCutoff k).continuous.measurable
            (halfExponentialCutoff k).norm_coe_le_norm)) x =
        ((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm.comp
          (BorelPVM.offDiagOpB E (halfExponentialCutoff n)
            (halfExponentialCutoff n).continuous.measurable
            (halfExponentialCutoff n).norm_coe_le_norm)) x
      rw [h1, h2]
      refine congrArg (fun T : H →L[ℂ] H => T x) (BorelPVM.offDiagOpB_congr E (funext fun r => ?_)
        _ _ _ _)
      by_cases hr : r ∈ Icc (-(n : ℝ)) n
      · simp only [indicator_of_mem hr, one_mul]
        change (Real.exp (min (k : ℝ) r / 2) : ℂ) = (Real.exp (min (n : ℝ) r / 2) : ℂ)
        rw [min_eq_right hr.2, min_eq_right (hr.2.trans (Nat.cast_le.mpr hk))]
      · simp only [indicator_of_notMem hr, zero_mul]
    have hpeq : (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm y =
        (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm
          (D.calculus (halfExponentialCutoff n) x) :=
      tendsto_nhds_unique ht1 (tendsto_const_nhds.congr'
        (by filter_upwards [eventually_ge_atTop n] with k hk; exact (hconst k hk).symm))
    let g : ℝ → ℂ := fun u =>
      (Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) u * halfExponentialCutoff n u
    have hmg : Measurable g :=
      (measurable_const.indicator measurableSet_Icc).mul
        (halfExponentialCutoff n).continuous.measurable
    have hbg : ∀ u, ‖g u‖ ≤ ‖halfExponentialCutoff n‖ := fun u => by
      by_cases hu : u ∈ Icc (-(n : ℝ)) n
      · simp only [g, indicator_of_mem hu, one_mul]
        exact (halfExponentialCutoff n).norm_coe_le_norm u
      · simp only [g, indicator_of_notMem hu, zero_mul, norm_zero]
        exact norm_nonneg _
    have hop : (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm
          (D.calculus (halfExponentialCutoff n) x) = BorelPVM.offDiagOpB E g hmg hbg x :=
      congrArg (fun T : H →L[ℂ] H => T x) (BorelPVM.offDiagOpB_proj_left_of E
        (halfExponentialCutoff n) (halfExponentialCutoff n).continuous.measurable
        (halfExponentialCutoff n).norm_coe_le_norm measurableSet_Icc hmg hbg)
    have hsq := BorelPVM.norm_offDiagOpB_apply_sq E g hmg hbg x
    rw [← hop, ← hpeq] at hsq
    have hfun : (fun u => ‖g u‖ ^ 2) =
        fun u => (Icc (-(n : ℝ)) n).indicator (fun u => Real.exp u) u := by
      funext u
      by_cases hu : u ∈ Icc (-(n : ℝ)) n
      · simp only [g, indicator_of_mem hu, one_mul]
        change ‖(Real.exp (min (n : ℝ) u / 2) : ℂ)‖ ^ 2 = Real.exp u
        rw [min_eq_right hu.2, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          sq, ← Real.exp_add, add_halves]
      · simp [g, indicator_of_notMem hu]
    rw [hfun] at hsq
    have hle : ‖(E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm y‖ ^ 2 ≤ ‖y‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        ((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).norm_apply_le y) 2
    linarith
  exact integrable_exp_of_Icc_bound μ (‖y‖ ^ 2) hbound

private theorem kms_strip_tail_bound (E : BorelPVM H) (x y : H) (n m : ℕ) (hnm : n ≤ m)
    {z : ℂ} (hz0 : 0 ≤ z.im) (hz2 : z.im ≤ 2 * Real.pi)
    (hx : Integrable (fun u : ℝ => Real.exp u) (BorelPVM.scalarPVMMeasureB E x))
    (hy : Integrable (fun u : ℝ => Real.exp u) (BorelPVM.scalarPVMMeasureB E y)) :
    ‖BorelPVM.offDiagIntegralB E (stripPhase m z) x y -
      BorelPVM.offDiagIntegralB E (stripPhase n z) x y‖ ^ 2 ≤
      (∫ u, (Icc (-(n : ℝ)) n)ᶜ.indicator (fun u => 1 + Real.exp u) u
        ∂(BorelPVM.scalarPVMMeasureB E x)) *
      (∫ u, (Icc (-(n : ℝ)) n)ᶜ.indicator (fun u => 1 + Real.exp u) u
        ∂(BorelPVM.scalarPVMMeasureB E y)) := by
  let S : Set ℝ := Icc (-(m : ℝ)) m \ Icc (-(n : ℝ)) n
  have hSm : MeasurableSet S := measurableSet_Icc.diff measurableSet_Icc
  let α : ℝ → ℂ := fun u =>
    S.indicator (fun _ => (1 : ℂ)) u *
      Complex.exp (Complex.I * ((starRingEnd ℂ) z / 2) * (u : ℂ) / (2 * (Real.pi : ℂ)))
  let β : ℝ → ℂ := fun u =>
    S.indicator (fun _ => (1 : ℂ)) u *
      Complex.exp (-Complex.I * (z / 2) * (u : ℂ) / (2 * (Real.pi : ℂ)))
  have hmα : Measurable α := (measurable_const.indicator hSm).mul (by fun_prop)
  have hmβ : Measurable β := (measurable_const.indicator hSm).mul (by fun_prop)
  have hreα (u : ℝ) :
      (Complex.I * ((starRingEnd ℂ) z / 2) * (u : ℂ) / (2 * (Real.pi : ℂ))).re =
        z.im * u / (4 * Real.pi) := by
    have hnum : Complex.I * ((starRingEnd ℂ) z / 2) * (u : ℂ) / (2 * (Real.pi : ℂ)) =
        (Complex.I * (starRingEnd ℂ) z * (u : ℂ)) * (((4 * Real.pi)⁻¹ : ℝ) : ℂ) := by
      push_cast; ring
    rw [hnum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.mul_re, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hreβ (u : ℝ) :
      (-Complex.I * (z / 2) * (u : ℂ) / (2 * (Real.pi : ℂ))).re =
        z.im * u / (4 * Real.pi) := by
    have hnum : -Complex.I * (z / 2) * (u : ℂ) / (2 * (Real.pi : ℂ)) =
        (-Complex.I * z * (u : ℂ)) * (((4 * Real.pi)⁻¹ : ℝ) : ℂ) := by
      push_cast; ring
    rw [hnum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.mul_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hbα : ∀ u, ‖α u‖ ≤ Real.exp ((m : ℝ) / 2) := fun u => by
    by_cases hu : u ∈ S
    · rw [show α u = Complex.exp (Complex.I * ((starRingEnd ℂ) z / 2) * (u : ℂ) /
          (2 * (Real.pi : ℂ))) by simp [α, indicator_of_mem hu], Complex.norm_exp, hreα]
      apply Real.exp_le_exp.mpr
      have h1 : z.im * u ≤ 2 * Real.pi * (m : ℝ) := by
        have hum : u ≤ (m : ℝ) := hu.1.2
        rcases le_or_gt 0 u with h0 | h0
        · exact mul_le_mul hz2 hum h0 (by positivity)
        · exact (mul_nonpos_of_nonneg_of_nonpos hz0 h0.le).trans (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    · simp [α, indicator_of_notMem hu, (Real.exp_pos _).le]
  have hbβ : ∀ u, ‖β u‖ ≤ Real.exp ((m : ℝ) / 2) := fun u => by
    by_cases hu : u ∈ S
    · rw [show β u = Complex.exp (-Complex.I * (z / 2) * (u : ℂ) / (2 * (Real.pi : ℂ))) by
          simp [β, indicator_of_mem hu], Complex.norm_exp, hreβ]
      apply Real.exp_le_exp.mpr
      have h1 : z.im * u ≤ 2 * Real.pi * (m : ℝ) := by
        have hum : u ≤ (m : ℝ) := hu.1.2
        rcases le_or_gt 0 u with h0 | h0
        · exact mul_le_mul hz2 hum h0 (by positivity)
        · exact (mul_nonpos_of_nonneg_of_nonpos hz0 h0.le).trans (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    · simp [β, indicator_of_notMem hu, (Real.exp_pos _).le]
  have hprod : (fun u => (starRingEnd ℂ) (α u) * β u) =
      fun u => stripPhase m z u - stripPhase n z u := by
    funext u
    have hsub_ind : (Icc (-(m : ℝ)) m).indicator (fun _ => (1 : ℂ)) u -
        (Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) u = S.indicator (fun _ => (1 : ℂ)) u := by
      by_cases hm : u ∈ Icc (-(m : ℝ)) m <;> by_cases hn : u ∈ Icc (-(n : ℝ)) n
      · simp [S, indicator_of_mem, indicator_of_notMem, hm, hn]
      · simp [S, indicator_of_mem, indicator_of_notMem, hm, hn]
      · exfalso
        exact hm ⟨by linarith [Nat.cast_le (α := ℝ).mpr hnm, hn.1],
          hn.2.trans (Nat.cast_le.mpr hnm)⟩
      · simp [S, indicator_of_notMem, hm, hn]
    by_cases hu : u ∈ S
    · have h1 : (Icc (-(m : ℝ)) m).indicator (fun _ => (1 : ℂ)) u -
          (Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) u = 1 := by
        rw [hsub_ind, indicator_of_mem hu]
      simp only [stripPhase]
      rw [← sub_mul, h1, one_mul]
      simp only [α, β, indicator_of_mem hu, one_mul, ← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp only [map_div₀, map_mul, Complex.conj_I, starRingEnd_self_apply, Complex.conj_ofReal,
        map_ofNat]
      ring
    · have h0 : (Icc (-(m : ℝ)) m).indicator (fun _ => (1 : ℂ)) u -
          (Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) u = 0 := by
        rw [hsub_ind, indicator_of_notMem hu]
      simp only [α, β, indicator_of_notMem hu, zero_mul, map_zero, stripPhase]
      rw [← sub_mul, h0, zero_mul]
  have hdiff_eq : BorelPVM.offDiagIntegralB E (stripPhase m z) x y -
      BorelPVM.offDiagIntegralB E (stripPhase n z) x y =
      inner ℂ (BorelPVM.offDiagOpB E α hmα hbα x) (BorelPVM.offDiagOpB E β hmβ hbβ y) := by
    rw [← ContinuousLinearMap.adjoint_inner_right, BorelPVM.offDiagOpB_adjoint,
      ← ContinuousLinearMap.comp_apply,
      BorelPVM.offDiagOpB_mul E (fun u => (starRingEnd ℂ) (α u)) β
        (Complex.continuous_conj.measurable.comp hmα)
        (fun u => by rw [Complex.norm_conj]; exact hbα u) hmβ hbβ
        (hmβ.mul (Complex.continuous_conj.measurable.comp hmα))
        (Cp := Real.exp ((m : ℝ) / 2) * Real.exp ((m : ℝ) / 2))
        (fun u => by
          rw [norm_mul, Complex.norm_conj]
          exact mul_le_mul (hbβ u) (hbα u) (norm_nonneg _) (Real.exp_pos _).le)]
    have hcomm : (fun u => β u * (starRingEnd ℂ) (α u)) =
        fun u => stripPhase m z u - stripPhase n z u := by
      funext u; rw [mul_comm]; exact congrFun hprod u
    rw [BorelPVM.offDiagOpB_congr E hcomm _ _
      ((stripPhase_measurable m z).sub (stripPhase_measurable n z))
      (C₂ := Real.exp (|z.im| * (m : ℝ) / (2 * Real.pi)) +
        Real.exp (|z.im| * (n : ℝ) / (2 * Real.pi)))
      (fun u => (norm_sub_le _ _).trans
        (add_le_add (stripPhase_bound m z u) (stripPhase_bound n z u))),
      BorelPVM.offDiagOpB_inner,
      BorelPVM.offDiagIntegralB_sub_of_bounded E (stripPhase m z) (stripPhase n z) x y
        (stripPhase_measurable m z) (stripPhase_measurable n z)
        (stripPhase_bound m z) (stripPhase_bound n z)]
  rw [hdiff_eq]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (BorelPVM.offDiagOpB E α hmα hbα x)
    (BorelPVM.offDiagOpB E β hmβ hbβ y)
  have hle_exp : ∀ u : ℝ, Real.exp (z.im * u / (2 * Real.pi)) ≤ 1 + Real.exp u := fun u => by
    rcases le_or_gt u 0 with hu | hu
    · have h1 : z.im * u / (2 * Real.pi) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hz0 hu) (by positivity)
      linarith [Real.exp_le_one_iff.mpr h1, Real.exp_pos u]
    · have h1 : z.im * u / (2 * Real.pi) ≤ u := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [hz2, hu]
      linarith [Real.exp_le_exp.mpr h1]
  have hnorm_α : ‖BorelPVM.offDiagOpB E α hmα hbα x‖ ^ 2 ≤
      ∫ u, (Icc (-(n : ℝ)) n)ᶜ.indicator (fun u => 1 + Real.exp u) u
        ∂(BorelPVM.scalarPVMMeasureB E x) := by
    rw [BorelPVM.norm_offDiagOpB_apply_sq]
    apply integral_mono_of_nonneg (ae_of_all _ fun u => sq_nonneg _)
      (((integrable_const (1 : ℝ)).add hx).indicator measurableSet_Icc.compl)
    refine ae_of_all _ fun u => ?_
    change ‖α u‖ ^ 2 ≤ (Icc (-(n : ℝ)) n)ᶜ.indicator (fun u => 1 + Real.exp u) u
    by_cases hu : u ∈ S
    · rw [indicator_of_mem hu.2]
      rw [show α u = Complex.exp (Complex.I * ((starRingEnd ℂ) z / 2) * (u : ℂ) /
          (2 * (Real.pi : ℂ))) by simp [α, indicator_of_mem hu], Complex.norm_exp, hreα,
        sq, ← Real.exp_add]
      have ha : z.im * u / (4 * Real.pi) + z.im * u / (4 * Real.pi) =
          z.im * u / (2 * Real.pi) := by ring
      rw [ha]
      exact hle_exp u
    · simp only [α, indicator_of_notMem hu, zero_mul, norm_zero, sq, mul_zero]
      by_cases hn : u ∈ (Icc (-(n : ℝ)) n)ᶜ
      · rw [indicator_of_mem hn]; linarith [Real.exp_pos u]
      · rw [indicator_of_notMem hn]
  have hnorm_β : ‖BorelPVM.offDiagOpB E β hmβ hbβ y‖ ^ 2 ≤
      ∫ u, (Icc (-(n : ℝ)) n)ᶜ.indicator (fun u => 1 + Real.exp u) u
        ∂(BorelPVM.scalarPVMMeasureB E y) := by
    rw [BorelPVM.norm_offDiagOpB_apply_sq]
    apply integral_mono_of_nonneg (ae_of_all _ fun u => sq_nonneg _)
      (((integrable_const (1 : ℝ)).add hy).indicator measurableSet_Icc.compl)
    refine ae_of_all _ fun u => ?_
    change ‖β u‖ ^ 2 ≤ (Icc (-(n : ℝ)) n)ᶜ.indicator (fun u => 1 + Real.exp u) u
    by_cases hu : u ∈ S
    · rw [indicator_of_mem hu.2]
      rw [show β u = Complex.exp (-Complex.I * (z / 2) * (u : ℂ) / (2 * (Real.pi : ℂ))) by
          simp [β, indicator_of_mem hu], Complex.norm_exp, hreβ, sq, ← Real.exp_add]
      have ha : z.im * u / (4 * Real.pi) + z.im * u / (4 * Real.pi) =
          z.im * u / (2 * Real.pi) := by ring
      rw [ha]
      exact hle_exp u
    · simp only [β, indicator_of_notMem hu, zero_mul, norm_zero, sq, mul_zero]
      by_cases hn : u ∈ (Icc (-(n : ℝ)) n)ᶜ
      · rw [indicator_of_mem hn]; linarith [Real.exp_pos u]
      · rw [indicator_of_notMem hn]
  have hcs2 := pow_le_pow_left₀ (norm_nonneg _) hcs 2
  rw [mul_pow] at hcs2
  exact hcs2.trans (mul_le_mul hnorm_α hnorm_β (sq_nonneg _)
    ((sq_nonneg _).trans hnorm_α))

private theorem kms_strip_approx_real (E : BorelPVM H) (xa xb : H) (s : ℝ) :
    Tendsto (fun n : ℕ => BorelPVM.offDiagIntegralB E (stripPhase n (s : ℂ)) xa xb)
      atTop (𝓝 (inner ℂ xa ((borelRealSpectralCalculus E).unitary (-s / (2 * Real.pi)) xb))) := by
  let D := borelRealSpectralCalculus E
  have hproj := proj_Icc_tendsto_self E (D.unitary (-s / (2 * Real.pi)) xb)
  refine ((continuous_const.inner continuous_id).tendsto _).comp hproj |>.congr fun n => ?_
  change inner ℂ xa ((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm
    (D.unitary (-s / (2 * Real.pi)) xb)) =
    BorelPVM.offDiagIntegralB E (stripPhase n (s : ℂ)) xa xb
  have hfun : stripPhase n (s : ℂ) =
      fun u => (Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) u *
        spectralCharacter (-s / (2 * Real.pi)) u := by
    funext u
    unfold stripPhase
    congr 1
    change Complex.exp (-Complex.I * (s : ℂ) * (u : ℂ) / (2 * (Real.pi : ℂ))) =
      Complex.exp (((-s / (2 * Real.pi) * u : ℝ) : ℂ) * Complex.I)
    congr 1
    push_cast
    ring
  have hm1 : Measurable (fun u => (Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) u *
      spectralCharacter (-s / (2 * Real.pi)) u) :=
    (measurable_const.indicator measurableSet_Icc).mul
      (spectralCharacter _).continuous.measurable
  have hb1 : ∀ u, ‖(Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) u *
      spectralCharacter (-s / (2 * Real.pi)) u‖ ≤ ‖spectralCharacter (-s / (2 * Real.pi))‖ :=
    fun u => by
      by_cases hu : u ∈ Icc (-(n : ℝ)) n
      · simp only [indicator_of_mem hu, one_mul]
        exact (spectralCharacter (-s / (2 * Real.pi))).norm_coe_le_norm u
      · simp only [indicator_of_notMem hu, zero_mul, norm_zero]
        exact norm_nonneg _
  have hpl := congrArg (fun T : H →L[ℂ] H => T xb) (BorelPVM.offDiagOpB_proj_left_of E
    (spectralCharacter (-s / (2 * Real.pi))) (spectralCharacter _).continuous.measurable
    (spectralCharacter _).norm_coe_le_norm measurableSet_Icc hm1 hb1)
  change inner ℂ xa (((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm.comp
    (BorelPVM.offDiagOpB E (spectralCharacter (-s / (2 * Real.pi))) _ _)) xb) = _
  rw [hpl, BorelPVM.offDiagOpB_congr E hfun.symm _ _ (stripPhase_measurable n _)
    (stripPhase_bound n _), BorelPVM.offDiagOpB_inner]

private theorem kms_strip_approx_top (E : BorelPVM H) {xa ya xb yb : H}
    (hxa : (xa, ya) ∈ (borelRealSpectralCalculus E).halfGraph)
    (hxb : (xb, yb) ∈ (borelRealSpectralCalculus E).halfGraph) (s : ℝ) :
    Tendsto (fun n : ℕ =>
      BorelPVM.offDiagIntegralB E
        (stripPhase n ((s : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I)) xa xb)
      atTop (𝓝 (inner ℂ ya ((borelRealSpectralCalculus E).unitary (-s / (2 * Real.pi)) yb))) := by
  let D := borelRealSpectralCalculus E
  let z : ℂ := (s : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I
  have hFn (n : ℕ) : BorelPVM.offDiagIntegralB E (stripPhase n z) xa xb =
      inner ℂ ((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm
          (D.calculus (halfExponentialCutoff n) xa))
        (D.unitary (-s / (2 * Real.pi))
          ((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm
            (D.calculus (halfExponentialCutoff n) xb))) := by
    let Sn := Icc (-(n : ℝ)) n
    let g₁ : ℝ → ℂ := fun u => Sn.indicator (fun _ => (1 : ℂ)) u * halfExponentialCutoff n u
    let g₂ : ℝ → ℂ := fun u =>
      Sn.indicator (fun _ => (1 : ℂ)) u *
        (spectralCharacter (-s / (2 * Real.pi)) u * halfExponentialCutoff n u)
    have hmg₁ : Measurable g₁ :=
      (measurable_const.indicator measurableSet_Icc).mul
        (halfExponentialCutoff n).continuous.measurable
    have hbg₁ : ∀ u, ‖g₁ u‖ ≤ ‖halfExponentialCutoff n‖ := fun u => by
      by_cases hu : u ∈ Sn
      · simp only [g₁, indicator_of_mem hu, one_mul]
        exact (halfExponentialCutoff n).norm_coe_le_norm u
      · simp only [g₁, indicator_of_notMem hu, zero_mul, norm_zero]
        exact norm_nonneg _
    have hmg₂ : Measurable g₂ :=
      (measurable_const.indicator measurableSet_Icc).mul
        ((spectralCharacter _).continuous.measurable.mul
          (halfExponentialCutoff n).continuous.measurable)
    have hbg₂ : ∀ u, ‖g₂ u‖ ≤ ‖halfExponentialCutoff n‖ := fun u => by
      by_cases hu : u ∈ Sn
      · simp only [g₂, indicator_of_mem hu, one_mul, norm_mul, spectralCharacter_norm, one_mul]
        exact (halfExponentialCutoff n).norm_coe_le_norm u
      · simp only [g₂, indicator_of_notMem hu, zero_mul, norm_zero]
        exact norm_nonneg _
    have hL : (E.proj Sn measurableSet_Icc).toClm (D.calculus (halfExponentialCutoff n) xa) =
        BorelPVM.offDiagOpB E g₁ hmg₁ hbg₁ xa :=
      congrArg (fun T : H →L[ℂ] H => T xa) (BorelPVM.offDiagOpB_proj_left_of E
        (halfExponentialCutoff n) (halfExponentialCutoff n).continuous.measurable
        (halfExponentialCutoff n).norm_coe_le_norm measurableSet_Icc hmg₁ hbg₁)
    have hR : D.unitary (-s / (2 * Real.pi))
          ((E.proj Sn measurableSet_Icc).toClm (D.calculus (halfExponentialCutoff n) xb)) =
        BorelPVM.offDiagOpB E g₂ hmg₂ hbg₂ xb := by
      have h1 : (E.proj Sn measurableSet_Icc).toClm (D.calculus (halfExponentialCutoff n) xb) =
          BorelPVM.offDiagOpB E g₁ hmg₁ hbg₁ xb :=
        congrArg (fun T : H →L[ℂ] H => T xb) (BorelPVM.offDiagOpB_proj_left_of E
          (halfExponentialCutoff n) (halfExponentialCutoff n).continuous.measurable
          (halfExponentialCutoff n).norm_coe_le_norm measurableSet_Icc hmg₁ hbg₁)
      rw [h1]
      change ((BorelPVM.offDiagOpB E (spectralCharacter (-s / (2 * Real.pi))) _ _).comp
        (BorelPVM.offDiagOpB E g₁ hmg₁ hbg₁)) xb = _
      rw [BorelPVM.offDiagOpB_mul E _ g₁ _ _ hmg₁ hbg₁
        (hmg₁.mul (spectralCharacter _).continuous.measurable)
        (Cp := ‖halfExponentialCutoff n‖) (fun u => by
          rw [norm_mul, spectralCharacter_norm, mul_one]; exact hbg₁ u)]
      refine congrArg (fun T : H →L[ℂ] H => T xb) (BorelPVM.offDiagOpB_congr E
        (funext fun u => by
          by_cases hu : u ∈ Sn <;>
            simp [g₁, g₂, indicator_of_mem, indicator_of_notMem, hu, mul_comm]) _ _ _ _)
    rw [hL, hR, ← ContinuousLinearMap.adjoint_inner_right, BorelPVM.offDiagOpB_adjoint,
      ← ContinuousLinearMap.comp_apply,
      BorelPVM.offDiagOpB_mul E (fun t => (starRingEnd ℂ) (g₁ t)) g₂
        (Complex.continuous_conj.measurable.comp hmg₁)
        (fun t => by rw [Complex.norm_conj]; exact hbg₁ t) hmg₂ hbg₂
        (hmg₂.mul (Complex.continuous_conj.measurable.comp hmg₁))
        (Cp := ‖halfExponentialCutoff n‖ * ‖halfExponentialCutoff n‖)
        (fun u => by
          rw [norm_mul, Complex.norm_conj]
          exact mul_le_mul (hbg₂ u) (hbg₁ u) (norm_nonneg _) (norm_nonneg _))]
    have hmatch : (fun u => g₂ u * (starRingEnd ℂ) (g₁ u)) = stripPhase n z := by
      funext u
      by_cases hu : u ∈ Icc (-(n : ℝ)) n
      · simp only [g₁, g₂, Sn, stripPhase, indicator_of_mem hu, one_mul,
          spectralCharacter, halfExponentialCutoff]
        change Complex.exp (((-s / (2 * Real.pi) * u : ℝ) : ℂ) * Complex.I) *
            (Real.exp (min (n : ℝ) u / 2) : ℂ) *
            (starRingEnd ℂ) (Real.exp (min (n : ℝ) u / 2) : ℂ) =
          Complex.exp (-Complex.I * z * (u : ℂ) / (2 * (Real.pi : ℂ)))
        rw [Complex.conj_ofReal, min_eq_right hu.2, mul_assoc, ← Complex.ofReal_mul,
          ← Real.exp_add, add_halves, Complex.ofReal_exp, ← Complex.exp_add]
        congr 1
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
        dsimp [z]
        push_cast
        field_simp [hpi]
        linear_combination (2 * (Real.pi : ℂ) * (u : ℂ)) * Complex.I_sq
      · simp only [g₁, g₂, Sn, stripPhase, indicator_of_notMem hu, zero_mul, map_zero, mul_zero]
    rw [BorelPVM.offDiagOpB_congr E hmatch _ _ (stripPhase_measurable n z)
      (stripPhase_bound n z), BorelPVM.offDiagOpB_inner]
  change Tendsto (fun n : ℕ => BorelPVM.offDiagIntegralB E (stripPhase n z) xa xb) atTop _
  simp_rw [hFn]
  have hproj_conv (v w : H) (hvw : (v, w) ∈ D.halfGraph) :
      Tendsto (fun n : ℕ =>
        (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm
          (D.calculus (halfExponentialCutoff n) v)) atTop (𝓝 w) := by
    have h1 := proj_Icc_tendsto_self E w
    have hdiff : Tendsto (fun n : ℕ =>
        (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm
          (D.calculus (halfExponentialCutoff n) v - w)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n =>
        (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).norm_apply_le _) ?_
      have hsub := hvw.sub_const w
      rw [sub_self] at hsub
      exact tendsto_zero_iff_norm_tendsto_zero.mp hsub
    have hsum := hdiff.add h1
    rw [zero_add] at hsum
    refine hsum.congr fun n => ?_
    rw [map_sub, sub_add_cancel]
  exact (hproj_conv xa ya hxa).inner
    (((D.unitary (-s / (2 * Real.pi))).continuous.tendsto _).comp (hproj_conv xb yb hxb))

private theorem kms_strip_tail_zero (E : BorelPVM H) (v : H)
    (hv : Integrable (fun u : ℝ => Real.exp u) (BorelPVM.scalarPVMMeasureB E v)) :
    Tendsto (fun n : ℕ => ∫ u, (Icc (-(n : ℝ)) n)ᶜ.indicator
      (fun u => 1 + Real.exp u) u ∂(BorelPVM.scalarPVMMeasureB E v)) atTop (𝓝 0) := by
  have ht := tendsto_integral_of_dominated_convergence (fun u => 1 + Real.exp u)
    (fun n => ((continuous_const.add Real.continuous_exp).measurable.indicator
      measurableSet_Icc.compl).aestronglyMeasurable)
    ((integrable_const (1 : ℝ)).add hv)
    (fun n => ae_of_all _ fun u => by
      change ‖(Icc (-(n : ℝ)) n)ᶜ.indicator (fun u => 1 + Real.exp u) u‖ ≤ 1 + Real.exp u
      by_cases hu : u ∈ (Icc (-(n : ℝ)) n)ᶜ
      · rw [indicator_of_mem hu, Real.norm_of_nonneg (by positivity)]
      · rw [indicator_of_notMem hu, norm_zero]; positivity)
    (ae_of_all _ fun u => by
      obtain ⟨N, hN⟩ := exists_nat_ge |u|
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hu : u ∉ (Icc (-(n : ℝ)) n)ᶜ :=
        not_not.mpr (abs_le.mp (hN.trans (Nat.cast_le.mpr hn)))
      exact (indicator_of_notMem hu _).symm)
  rwa [integral_zero] at ht

private theorem kms_strip_tail_zero_le (E : BorelPVM H) (v : H)
    (hv : Integrable (fun u : ℝ => Real.exp u) (BorelPVM.scalarPVMMeasureB E v)) :
    ∫ u, (Icc (-(0 : ℝ)) 0)ᶜ.indicator (fun u => 1 + Real.exp u) u
      ∂(BorelPVM.scalarPVMMeasureB E v) ≤
      ∫ u, (1 + Real.exp u) ∂(BorelPVM.scalarPVMMeasureB E v) := by
  apply integral_mono_of_nonneg
    (ae_of_all _ fun u => by
      change 0 ≤ (Icc (-(0 : ℝ)) 0)ᶜ.indicator (fun u => 1 + Real.exp u) u
      by_cases hu : u ∈ (Icc (-(0 : ℝ)) 0)ᶜ
      · rw [indicator_of_mem hu]; positivity
      · rw [indicator_of_notMem hu])
    ((integrable_const (1 : ℝ)).add hv)
  refine ae_of_all _ fun u => ?_
  change (Icc (-(0 : ℝ)) 0)ᶜ.indicator (fun u => 1 + Real.exp u) u ≤ 1 + Real.exp u
  by_cases hu : u ∈ (Icc (-(0 : ℝ)) 0)ᶜ
  · rw [indicator_of_mem hu]
  · rw [indicator_of_notMem hu]; positivity

theorem borel_kms_strip_of_standardModularData [Nontrivial H] (E : BorelPVM H)
    (Θ : AntiunitaryInvolution H) (S : StandardModularData H)
    (hSD : S.D = borelRealSpectralCalculus E)
    (hSJ : S.J = antiunitaryEquiv Θ)
    (hcomm : ∀ (t : ℝ) (x : H),
      Θ.toFun (((BorelPVM.stoneGroupB E).U t).toClm x) =
        ((BorelPVM.stoneGroupB E).U t).toClm (Θ.toFun x))
    (hfix : ∀ t : ℝ, (borelRealSpectralCalculus E).unitary t S.xi = S.xi)
    {a b : H →L[ℂ] H} (ha : a ∈ S.M) (hb : b ∈ S.M) :
    ∃ F : ℂ → ℂ,
      ContinuousOn F {z : ℂ | 0 ≤ z.im ∧ z.im ≤ 2 * Real.pi} ∧
      (∀ z : ℂ, 0 < z.im → z.im < 2 * Real.pi → DifferentiableAt ℂ F z) ∧
      (∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ 2 * Real.pi → ‖F z‖ ≤ C) ∧
      (∀ s : ℝ, F (s : ℂ) =
        inner ℂ S.xi ((a * (S.D.unitary (-s / (2 * Real.pi)) * b *
          S.D.unitary (s / (2 * Real.pi)))) S.xi)) ∧
      (∀ s : ℝ, F ((s : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        inner ℂ S.xi (((S.D.unitary (-s / (2 * Real.pi)) * b *
          S.D.unitary (s / (2 * Real.pi))) * a) S.xi)) := by
  let D := borelRealSpectralCalculus E
  let xa : H := (star a) S.xi
  let ya : H := Θ.toFun (a S.xi)
  let xb : H := b S.xi
  let yb : H := Θ.toFun ((star b) S.xi)
  have hmem_hg (c : H →L[ℂ] H) (hc : c ∈ S.M) :
      (c S.xi, Θ.toFun ((star c) S.xi)) ∈ D.halfGraph := by
    have hmem : (c S.xi, (star c) S.xi) ∈ closure {p : H × H | ∃ d : H →L[ℂ] H,
        d ∈ S.M ∧ p = (d S.xi, (star d) S.xi)} :=
      subset_closure ⟨c, hc, rfl⟩
    rw [S.tomita_graph] at hmem
    rcases hmem with ⟨q, hq, hcq⟩
    have hqeq : q = Θ.toFun ((star c) S.xi) := by
      have h1 := congrArg Θ.toFun hcq
      rw [hSJ] at h1
      change Θ.toFun ((star c) S.xi) = Θ.toFun (Θ.toFun q) at h1
      rw [Θ.involution] at h1
      exact h1.symm
    dsimp only [D]
    rw [← hqeq, ← hSD]
    exact hq
  have hxa_hg : (xa, ya) ∈ D.halfGraph := by
    simpa only [xa, ya, star_star] using hmem_hg (star a) (star_mem ha)
  have hxb_hg : (xb, yb) ∈ D.halfGraph := hmem_hg b hb
  have hxa_int := halfGraph_integrable_exp E hxa_hg
  have hxb_int := halfGraph_integrable_exp E hxb_hg
  let K : Set ℂ := {z : ℂ | 0 ≤ z.im ∧ z.im ≤ 2 * Real.pi}
  let Fn : ℕ → ℂ → ℂ := fun n z => BorelPVM.offDiagIntegralB E (stripPhase n z) xa xb
  have hprod_zero : Tendsto (fun n : ℕ =>
      Real.sqrt (∫ u, (Icc (-(n : ℝ)) n)ᶜ.indicator (fun u => 1 + Real.exp u) u
        ∂(BorelPVM.scalarPVMMeasureB E xa)) *
      Real.sqrt (∫ u, (Icc (-(n : ℝ)) n)ᶜ.indicator (fun u => 1 + Real.exp u) u
        ∂(BorelPVM.scalarPVMMeasureB E xb))) atTop (𝓝 0) := by
    have ha0 := (Real.continuous_sqrt.tendsto 0).comp (kms_strip_tail_zero E xa hxa_int)
    have hb0 := (Real.continuous_sqrt.tendsto 0).comp (kms_strip_tail_zero E xb hxb_int)
    rw [Real.sqrt_zero] at ha0 hb0
    simpa only [Function.comp_def, mul_zero] using ha0.mul hb0
  have htail_bound (n m : ℕ) (hnm : n ≤ m) {z : ℂ} (hz0 : 0 ≤ z.im) (hz2 : z.im ≤ 2 * Real.pi) :
      ‖Fn m z - Fn n z‖ ≤
        Real.sqrt (∫ u, (Icc (-(n : ℝ)) n)ᶜ.indicator (fun u => 1 + Real.exp u) u
          ∂(BorelPVM.scalarPVMMeasureB E xa)) *
        Real.sqrt (∫ u, (Icc (-(n : ℝ)) n)ᶜ.indicator (fun u => 1 + Real.exp u) u
          ∂(BorelPVM.scalarPVMMeasureB E xb)) := by
    have hnn : 0 ≤ ∫ u, (Icc (-(n : ℝ)) n)ᶜ.indicator (fun u => 1 + Real.exp u) u
        ∂(BorelPVM.scalarPVMMeasureB E xa) :=
      integral_nonneg fun u => by
        by_cases hu : u ∈ (Icc (-(n : ℝ)) n)ᶜ
        · rw [indicator_of_mem hu]; positivity
        · rw [indicator_of_notMem hu]; exact le_refl 0
    rw [← Real.sqrt_mul hnn, ← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (kms_strip_tail_bound E xa xb n m hnm hz0 hz2 hxa_int hxb_int)
  have hcauchy : UniformCauchySeqOn Fn atTop K := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hprod_zero) ε hε
    refine ⟨N, fun m hm k hk z hz => ?_⟩
    rcases le_total m k with hmk | hkm
    · rw [dist_comm, dist_eq_norm]
      refine (htail_bound m k hmk hz.1 hz.2).trans_lt ?_
      have hlt := hN m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _))] at hlt
      exact hlt
    · rw [dist_eq_norm]
      refine (htail_bound k m hkm hz.1 hz.2).trans_lt ?_
      have hlt := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _))] at hlt
      exact hlt
  let F : ℂ → ℂ := fun z => limUnder atTop (fun n => Fn n z)
  have hFu : TendstoUniformlyOn Fn F atTop K := by
    refine hcauchy.tendstoUniformlyOn_of_tendsto fun z hz => ?_
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (hcauchy.cauchySeq hz)
    dsimp only [F]
    rwa [hl.limUnder_eq]
  refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
  · exact hFu.continuousOn (Eventually.of_forall (p := fun n => ContinuousOn (Fn n) K) fun n =>
      (differentiable_offDiagIntegralB_stripPhase E n xa xb).continuous.continuousOn).frequently
  · intro z hz0 hz2
    let U : Set ℂ := {w : ℂ | 0 < w.im} ∩ {w : ℂ | w.im < 2 * Real.pi}
    have hUopen : IsOpen U :=
      (isOpen_lt (continuous_const : Continuous fun _ : ℂ => (0 : ℝ)) Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im
          (continuous_const : Continuous fun _ : ℂ => 2 * Real.pi))
    have hUsub : U ⊆ K := fun w hw => ⟨hw.1.le, hw.2.le⟩
    have hdiffU : DifferentiableOn ℂ F U :=
      (hFu.mono hUsub).tendstoLocallyUniformlyOn.differentiableOn
        (Eventually.of_forall fun n =>
          (differentiable_offDiagIntegralB_stripPhase E n xa xb).differentiableOn) hUopen
    exact hdiffU.differentiableAt (hUopen.mem_nhds ⟨hz0, hz2⟩)
  · refine ⟨‖Fn 0 ((0 : ℂ))‖ +
        Real.sqrt (∫ u, (1 + Real.exp u) ∂(BorelPVM.scalarPVMMeasureB E xa)) *
        Real.sqrt (∫ u, (1 + Real.exp u) ∂(BorelPVM.scalarPVMMeasureB E xb)) +
        ‖xa‖ * ‖xb‖, fun z hz0 hz2 => ?_⟩
    have h0z : ‖Fn 0 z‖ ≤ ‖xa‖ * ‖xb‖ := by
      have h1 : Fn 0 z = inner ℂ xa (BorelPVM.offDiagOpB E (stripPhase 0 z)
          (stripPhase_measurable 0 z) (stripPhase_bound 0 z) xb) :=
        (BorelPVM.offDiagOpB_inner E _ _ _ xa xb).symm
      rw [h1]
      have hbd1 : ∀ u, ‖stripPhase 0 z u‖ ≤ 1 := fun u => by simpa using stripPhase_bound 0 z u
      have hnorm : ‖BorelPVM.offDiagOpB E (stripPhase 0 z) (stripPhase_measurable 0 z)
          (stripPhase_bound 0 z) xb‖ ≤ ‖xb‖ := by
        rw [BorelPVM.offDiagOpB_congr E rfl _ _ (stripPhase_measurable 0 z) hbd1]
        simpa using BorelPVM.norm_offDiagOpB_apply_le_sharp E (stripPhase 0 z)
          (stripPhase_measurable 0 z) (C := 1) hbd1 xb
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))
    apply le_of_tendsto (hFu.tendsto_at ⟨hz0, hz2⟩).norm
    refine Eventually.of_forall fun n => ?_
    have htri : ‖Fn n z‖ ≤ ‖Fn 0 z‖ + ‖Fn n z - Fn 0 z‖ := by
      simpa [add_sub_cancel] using norm_add_le (Fn 0 z) (Fn n z - Fn 0 z)
    have hdiff := htail_bound 0 n (Nat.zero_le n) hz0 hz2
    simp only [Nat.cast_zero] at hdiff
    have hsq := mul_le_mul (Real.sqrt_le_sqrt (kms_strip_tail_zero_le E xa hxa_int))
      (Real.sqrt_le_sqrt (kms_strip_tail_zero_le E xb hxb_int))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    linarith [htri, h0z, hdiff, hsq, norm_nonneg (Fn 0 (0 : ℂ))]
  · intro s
    have hsK : (s : ℂ) ∈ K := by
      refine ⟨?_, ?_⟩
      · simp
      · simp only [Complex.ofReal_im]; positivity
    rw [tendsto_nhds_unique (hFu.tendsto_at hsK)
      (kms_strip_approx_real E xa xb s), hSD]
    change inner ℂ ((star a) S.xi) (D.unitary (-s / (2 * Real.pi)) (b S.xi)) =
      inner ℂ S.xi (a (D.unitary (-s / (2 * Real.pi)) (b (D.unitary (s / (2 * Real.pi)) S.xi))))
    rw [hfix, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  · intro s
    have hzK : (s : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I ∈ K := by
      refine ⟨?_, ?_⟩
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, zero_add]
        positivity
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, zero_add, le_refl]
    rw [tendsto_nhds_unique (hFu.tendsto_at hzK)
      (kms_strip_approx_top E hxa_hg hxb_hg s), hSD]
    have hUcomm : D.unitary (-s / (2 * Real.pi)) (Θ.toFun ((star b) S.xi)) =
        Θ.toFun (D.unitary (-s / (2 * Real.pi)) ((star b) S.xi)) := by
      rw [borelRealSpectralCalculus_unitary_eq]
      exact (hcomm (-s / (2 * Real.pi)) ((star b) S.xi)).symm
    change inner ℂ (Θ.toFun (a S.xi))
      (D.unitary (-s / (2 * Real.pi)) (Θ.toFun ((star b) S.xi))) = _
    rw [hUcomm, Θ.antiunitary]
    change inner ℂ (D.unitary (-s / (2 * Real.pi)) ((star b) S.xi)) (a S.xi) =
      inner ℂ S.xi (D.unitary (-s / (2 * Real.pi))
        (b (D.unitary (s / (2 * Real.pi)) (a S.xi))))
    have hstar : star (D.unitary (-s / (2 * Real.pi)) * b * D.unitary (s / (2 * Real.pi))) =
        D.unitary (-s / (2 * Real.pi)) * star b * D.unitary (s / (2 * Real.pi)) := by
      simp only [star_mul, D.unitary_star, neg_div, neg_neg, mul_assoc]
    have hlhs : D.unitary (-s / (2 * Real.pi)) ((star b) S.xi) =
        (star (D.unitary (-s / (2 * Real.pi)) * b * D.unitary (s / (2 * Real.pi)))) S.xi := by
      rw [hstar]
      change D.unitary (-s / (2 * Real.pi)) ((star b) S.xi) =
        D.unitary (-s / (2 * Real.pi)) ((star b) (D.unitary (s / (2 * Real.pi)) S.xi))
      rw [hfix]
    rw [hlhs, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    rfl

end BorelSpectralBridge

theorem halfGraph_proj_Icc_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (E : BorelPVM H) {x y : H}
    (hxy : (x, y) ∈ (borelRealSpectralCalculus E).halfGraph) (n : ℕ) :
    (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm y =
      (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm
        ((borelRealSpectralCalculus E).calculus (halfExponentialCutoff n) x) := by
  let D := borelRealSpectralCalculus E
  let P := (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm
  have ht1 : Tendsto (fun k : ℕ => P (D.calculus (halfExponentialCutoff k) x)) atTop (𝓝 (P y)) :=
    (P.continuous.tendsto y).comp hxy
  have ht2 : Tendsto (fun k : ℕ => P (D.calculus (halfExponentialCutoff k) x)) atTop
      (𝓝 (P (D.calculus (halfExponentialCutoff n) x))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with k hk
    have h1 := BorelPVM.offDiagOpB_proj_left_of E (halfExponentialCutoff n)
      (halfExponentialCutoff n).continuous.measurable
      (halfExponentialCutoff n).norm_coe_le_norm measurableSet_Icc
      ((measurable_const.indicator measurableSet_Icc).mul
        (halfExponentialCutoff n).continuous.measurable)
      (fun r => by
        change ‖(Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) r *
          halfExponentialCutoff n r‖ ≤ ‖halfExponentialCutoff n‖
        by_cases hr : r ∈ Icc (-(n : ℝ)) n
        · rw [indicator_of_mem hr, one_mul]; exact (halfExponentialCutoff n).norm_coe_le_norm r
        · rw [indicator_of_notMem hr, zero_mul, norm_zero]; exact norm_nonneg _)
    have h2 := BorelPVM.offDiagOpB_proj_left_of E (halfExponentialCutoff k)
      (halfExponentialCutoff k).continuous.measurable
      (halfExponentialCutoff k).norm_coe_le_norm measurableSet_Icc
      ((measurable_const.indicator measurableSet_Icc).mul
        (halfExponentialCutoff k).continuous.measurable)
      (fun r => by
        change ‖(Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) r *
          halfExponentialCutoff k r‖ ≤ ‖halfExponentialCutoff k‖
        by_cases hr : r ∈ Icc (-(n : ℝ)) n
        · rw [indicator_of_mem hr, one_mul]; exact (halfExponentialCutoff k).norm_coe_le_norm r
        · rw [indicator_of_notMem hr, zero_mul, norm_zero]; exact norm_nonneg _)
    change ((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm.comp
        (BorelPVM.offDiagOpB E (halfExponentialCutoff n)
          (halfExponentialCutoff n).continuous.measurable
          (halfExponentialCutoff n).norm_coe_le_norm)) x =
      ((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm.comp
        (BorelPVM.offDiagOpB E (halfExponentialCutoff k)
          (halfExponentialCutoff k).continuous.measurable
          (halfExponentialCutoff k).norm_coe_le_norm)) x
    rw [h1, h2]
    refine congrArg (fun T : H →L[ℂ] H => T x) (BorelPVM.offDiagOpB_congr E (funext fun r => ?_)
      _ _ _ _)
    by_cases hr : r ∈ Icc (-(n : ℝ)) n
    · simp only [indicator_of_mem hr, one_mul]
      change (Real.exp (min (n : ℝ) r / 2) : ℂ) = (Real.exp (min (k : ℝ) r / 2) : ℂ)
      rw [min_eq_right hr.2, min_eq_right (hr.2.trans (Nat.cast_le.mpr hk))]
    · simp only [indicator_of_notMem hr, zero_mul]
  exact tendsto_nhds_unique ht1 ht2

theorem proj_Icc_mem_halfGraph {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (E : BorelPVM H) (n : ℕ) (v : H) :
    ((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm v,
      (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm
        ((borelRealSpectralCalculus E).calculus (halfExponentialCutoff n) v)) ∈
      (borelRealSpectralCalculus E).halfGraph := by
  let S := Icc (-(n : ℝ)) n
  let P := (E.proj S measurableSet_Icc).toClm
  change Tendsto (fun k : ℕ =>
      (borelRealSpectralCalculus E).calculus (halfExponentialCutoff k) (P v))
    atTop (𝓝 (P ((borelRealSpectralCalculus E).calculus (halfExponentialCutoff n) v)))
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop n] with k hk
  have h1 := BorelPVM.offDiagOpB_proj_left_of E (halfExponentialCutoff n)
    (halfExponentialCutoff n).continuous.measurable
    (halfExponentialCutoff n).norm_coe_le_norm measurableSet_Icc
    ((measurable_const.indicator measurableSet_Icc).mul
      (halfExponentialCutoff n).continuous.measurable)
    (fun r => by
      change ‖(Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) r *
        halfExponentialCutoff n r‖ ≤ ‖halfExponentialCutoff n‖
      by_cases hr : r ∈ Icc (-(n : ℝ)) n
      · rw [indicator_of_mem hr, one_mul]; exact (halfExponentialCutoff n).norm_coe_le_norm r
      · rw [indicator_of_notMem hr, zero_mul, norm_zero]; exact norm_nonneg _)
  have h2 := BorelPVM.offDiagOpB_proj_right_of E (halfExponentialCutoff k)
    (halfExponentialCutoff k).continuous.measurable
    (halfExponentialCutoff k).norm_coe_le_norm measurableSet_Icc
    ((measurable_const.indicator measurableSet_Icc).mul
      (halfExponentialCutoff k).continuous.measurable)
    (fun r => by
      change ‖(Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) r *
        halfExponentialCutoff k r‖ ≤ ‖halfExponentialCutoff k‖
      by_cases hr : r ∈ Icc (-(n : ℝ)) n
      · rw [indicator_of_mem hr, one_mul]; exact (halfExponentialCutoff k).norm_coe_le_norm r
      · rw [indicator_of_notMem hr, zero_mul, norm_zero]; exact norm_nonneg _)
  change ((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm.comp
      (BorelPVM.offDiagOpB E (halfExponentialCutoff n)
        (halfExponentialCutoff n).continuous.measurable
        (halfExponentialCutoff n).norm_coe_le_norm)) v =
    ((BorelPVM.offDiagOpB E (halfExponentialCutoff k)
        (halfExponentialCutoff k).continuous.measurable
        (halfExponentialCutoff k).norm_coe_le_norm).comp
      (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm) v
  rw [h1, h2]
  refine congrArg (fun T : H →L[ℂ] H => T v) (BorelPVM.offDiagOpB_congr E (funext fun r => ?_)
    _ _ _ _)
  by_cases hr : r ∈ Icc (-(n : ℝ)) n
  · simp only [indicator_of_mem hr, one_mul]
    change (Real.exp (min (n : ℝ) r / 2) : ℂ) = (Real.exp (min (k : ℝ) r / 2) : ℂ)
    rw [min_eq_right hr.2, min_eq_right (hr.2.trans (Nat.cast_le.mpr hk))]
  · simp only [indicator_of_notMem hr, zero_mul]


assert_pure_kernel antiunitaryEquiv
assert_pure_kernel bicommutantVN
assert_pure_kernel borelRealSpectralCalculus
assert_pure_kernel halfGraph_of_proj_Icc_eq
assert_pure_kernel halfGraph_of_weak_strip
assert_pure_kernel borel_halfGraph_symmetric
assert_pure_kernel longo_borchers_standard_subspace_eq
assert_pure_kernel borel_kms_strip_of_standardModularData
assert_pure_kernel halfGraph_proj_Icc_eq
assert_pure_kernel proj_Icc_mem_halfGraph

end

end PhysProof.Analysis.ModularTheory.BorelSpectralBridge
