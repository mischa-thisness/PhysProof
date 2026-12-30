import PhysProof.Analysis.ModularTheory.ArakiRelativeEntropy
import PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order

/-! Monotonicity of Araki Relative Entropy — Araki's monotonicity for subalgebras N ≤ M and nested wedges, restricted to unit vectors cyclic and separating for both algebras; general normal states are not treated. -/

namespace PhysProof.Physics.QFT.FreeField.RelativeEntropyMonotonicity

open Filter MeasureTheory Set Topology
open PhysProof.BoseFockSpace PhysProof.FockAntiunitary PhysProof.FreeScalarLocalAlgebras
open PhysProof.FreeScalarVacuumAlgebraNet
open PhysProof.ModularTheory.BoundedRecovery
open PhysProof.Analysis.ModularTheory.ArakiRelativeEntropy
open PhysProof.Analysis.ModularTheory.BorelSpectralBridge
open PhysProof.Physics.QFT.FreeField.CoherentStatesWeyl
open PhysProof.Physics.QFT.FreeField.BisognanoWichmannFreeScalar
open PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy
open PhysProof.Physics.QFT.Axioms.ModularRelativeEntropy
open scoped BigOperators ComplexConjugate ComplexOrder NNReal

noncomputable section

universe u

section TruncatedResolvent

def arakiResolventKernel {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) :
    BoundedContinuousFunction ℝ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun u : ℝ =>
      ((Real.log ((R + Real.exp u) / (ε + Real.exp u)) -
        Real.log ((R + 1) / (ε + 1)) : ℝ) : ℂ))
    (by
      have hR : 0 < R := lt_of_lt_of_le hε hεR
      apply Complex.continuous_ofReal.comp
      refine Continuous.sub ?_ continuous_const
      refine Continuous.log ?_ (fun u => ?_)
      · exact (continuous_const.add Real.continuous_exp).div
          (continuous_const.add Real.continuous_exp)
          (fun u => (add_pos hε (Real.exp_pos u)).ne')
      · exact (div_pos (add_pos hR (Real.exp_pos u)) (add_pos hε (Real.exp_pos u))).ne')
    (Real.log (R / ε))
    (fun u => by
      have hR : 0 < R := lt_of_lt_of_le hε hεR
      have hlog1_nn : 0 ≤ Real.log ((R + Real.exp u) / (ε + Real.exp u)) :=
        Real.log_nonneg ((one_le_div (add_pos hε (Real.exp_pos u))).mpr (by linarith))
      have hlog1_le : Real.log ((R + Real.exp u) / (ε + Real.exp u)) ≤ Real.log (R / ε) := by
        apply Real.log_le_log (div_pos (add_pos hR (Real.exp_pos u)) (add_pos hε (Real.exp_pos u)))
        rw [div_le_div_iff₀ (add_pos hε (Real.exp_pos u)) hε]
        nlinarith [Real.exp_pos u]
      have hlog2_nn : 0 ≤ Real.log ((R + 1) / (ε + 1)) :=
        Real.log_nonneg ((one_le_div (add_pos hε zero_lt_one)).mpr (by linarith))
      have hlog2_le : Real.log ((R + 1) / (ε + 1)) ≤ Real.log (R / ε) := by
        apply Real.log_le_log (div_pos (add_pos hR zero_lt_one) (add_pos hε zero_lt_one))
        rw [div_le_div_iff₀ (add_pos hε zero_lt_one) hε]
        nlinarith
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith)

theorem arakiResolventKernel_eq_integral {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) (u : ℝ) :
    arakiResolventKernel hε hεR u =
      ((∫ s in ε..R, (if 0 < s then (s + Real.exp u)⁻¹ - (s + 1)⁻¹ else 0) : ℝ) : ℂ) := by
  have hR : 0 < R := lt_of_lt_of_le hε hεR
  have hcongr :
      (∫ s in ε..R, (if 0 < s then (s + Real.exp u)⁻¹ - (s + 1)⁻¹ else 0)) =
        ∫ s in ε..R, ((s + Real.exp u)⁻¹ - (s + 1)⁻¹) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hεR] at hs
    simp only [lt_of_lt_of_le hε hs.1, ↓reduceIte]
  have hderiv : ∀ s ∈ Set.uIcc ε R,
      HasDerivAt (fun t : ℝ => Real.log (t + Real.exp u) - Real.log (t + 1))
        ((s + Real.exp u)⁻¹ - (s + 1)⁻¹) s := by
    intro s hs
    rw [Set.uIcc_of_le hεR] at hs
    have hs_pos : 0 < s := lt_of_lt_of_le hε hs.1
    have h1 : HasDerivAt (fun t : ℝ => Real.log (t + Real.exp u)) ((s + Real.exp u)⁻¹) s := by
      simpa only [one_div] using
        ((hasDerivAt_id' s).add_const (Real.exp u)).log (add_pos hs_pos (Real.exp_pos u)).ne'
    have h2 : HasDerivAt (fun t : ℝ => Real.log (t + 1)) ((s + 1)⁻¹) s := by
      simpa only [one_div] using
        ((hasDerivAt_id' s).add_const (1 : ℝ)).log (add_pos hs_pos zero_lt_one).ne'
    exact h1.sub h2
  have hint : IntervalIntegrable (fun s : ℝ => (s + Real.exp u)⁻¹ - (s + 1)⁻¹) volume ε R := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hεR]
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le hε hs.1
    exact (((continuousAt_id.add continuousAt_const).inv₀
        (add_pos hs_pos (Real.exp_pos u)).ne').sub
      ((continuousAt_id.add continuousAt_const).inv₀
        (add_pos hs_pos zero_lt_one).ne')).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hcongr, hftc]
  change ((Real.log ((R + Real.exp u) / (ε + Real.exp u)) -
      Real.log ((R + 1) / (ε + 1)) : ℝ) : ℂ) = _
  congr 1
  rw [Real.log_div (add_pos hR (Real.exp_pos u)).ne' (add_pos hε (Real.exp_pos u)).ne',
    Real.log_div (add_pos hR zero_lt_one).ne' (add_pos hε zero_lt_one).ne']
  ring

def arakiResolventApprox {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : RelativeCyclicSeparatingData H)
    {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) : ℝ :=
  (inner ℂ S.psi (S.D.calculus (arakiResolventKernel hε hεR) S.psi)).re

end TruncatedResolvent

section SubalgebraMonotonicity

set_option backward.isDefEq.respectTransparency false

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem relativeData_graph_le_of_le
    (S_N S_M : RelativeCyclicSeparatingData H)
    (hNM : S_N.M ≤ S_M.M) (hphi : S_N.phi = S_M.phi) (hpsi : S_N.psi = S_M.psi) :
    S_N.graph ≤ S_M.graph := by
  have hcore : S_N.coreMap.range ≤ S_M.coreMap.range := by
    rintro p ⟨a, rfl⟩
    refine ⟨⟨(a : H →L[ℂ] H), hNM a.property⟩, ?_⟩
    change HilbertPair.pair ((a : H →L[ℂ] H) S_M.psi) ((star (a : H →L[ℂ] H)) S_M.phi) =
      HilbertPair.pair ((a : H →L[ℂ] H) S_N.psi) ((star (a : H →L[ℂ] H)) S_N.phi)
    rw [hpsi, hphi]
  exact Submodule.topologicalClosure_mono hcore

private theorem spectral_nonneg_iff_isPositive {T : H →L[ℂ] H} :
    0 ≤ T ↔ T.IsPositive := by
  rw [StarOrderedRing.le_iff]
  have hloew :
      (∃ p, p ∈ AddSubmonoid.closure (Set.range fun s : H →L[ℂ] H => star s * s) ∧ T = 0 + p) ↔
        @LE.le (H →L[ℂ] H) ContinuousLinearMap.instLoewnerPartialOrder.toLE 0 T :=
    (@StarOrderedRing.le_iff (H →L[ℂ] H) _ ContinuousLinearMap.instLoewnerPartialOrder _
      ContinuousLinearMap.instStarOrderedRing 0 T).symm
  exact hloew.trans ContinuousLinearMap.nonneg_iff_isPositive

theorem relativeData_A_le_of_le
    (S_N S_M : RelativeCyclicSeparatingData H)
    (hNM : S_N.M ≤ S_M.M) (hphi : S_N.phi = S_M.phi) (hpsi : S_N.psi = S_M.psi) :
    S_N.A ≤ S_M.A := by
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  let : CompleteSpace S_N.graph := S_N.graph_isClosed.completeSpace_coe
  let : CompleteSpace S_M.graph := S_M.graph_isClosed.completeSpace_coe
  let : S_N.graph.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace S_N.graph
  let : S_M.graph.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace S_M.graph
  have hG : S_N.graph ≤ S_M.graph := relativeData_graph_le_of_le S_N S_M hNM hphi hpsi
  rw [← sub_nonneg, spectral_nonneg_iff_isPositive,
    ContinuousLinearMap.isPositive_def']
  refine ⟨S_M.A_selfAdjoint.sub S_N.A_selfAdjoint, fun x => ?_⟩
  let v : HilbertPair H := HilbertPair.pair x 0
  have hnorm_proj (S : RelativeCyclicSeparatingData H)
      [S.graph.HasOrthogonalProjection] :
      inner ℝ (S.A x) x = ‖S.graph.starProjection v‖ ^ 2 := by
    have h1 : inner ℝ (S.graph.starProjection v) v = inner ℝ (S.A x) x := by
      rw [S.projection_inl]
      change inner ℝ (S.blockA x) x + inner ℝ (S.blockC x) 0 = inner ℝ (S.blockA x) x
      rw [inner_zero_right, add_zero]
    have h2 : inner ℝ (S.graph.starProjection v) (S.graph.starProjection v) =
        inner ℝ (S.graph.starProjection v) v := by
      have hid := S.graph.inner_starProjection_left_eq_right (S.graph.starProjection v) v
      have hfix : S.graph.starProjection (S.graph.starProjection v) = S.graph.starProjection v :=
        S.graph.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem S.graph v)
      rw [hfix] at hid
      exact hid.symm
    rw [← real_inner_self_eq_norm_sq, h2, h1]
  have hPM_PN : S_M.graph.starProjection (S_N.graph.starProjection v) =
      S_N.graph.starProjection v :=
    S_M.graph.starProjection_eq_self_iff.mpr
      (hG (Submodule.starProjection_apply_mem S_N.graph v))
  have horth : inner ℝ (S_N.graph.starProjection v)
      (S_M.graph.starProjection v - S_N.graph.starProjection v) = 0 := by
    rw [inner_sub_right]
    have h1 := S_M.graph.inner_starProjection_left_eq_right (S_N.graph.starProjection v) v
    rw [hPM_PN] at h1
    have h2 := S_N.graph.inner_starProjection_left_eq_right (S_N.graph.starProjection v) v
    have hfix : S_N.graph.starProjection (S_N.graph.starProjection v) =
        S_N.graph.starProjection v :=
      S_N.graph.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem S_N.graph v)
    rw [hfix] at h2
    rw [← h1, h2, sub_self]
  have hpyth : ‖S_M.graph.starProjection v‖ ^ 2 =
      ‖S_N.graph.starProjection v‖ ^ 2 +
        ‖S_M.graph.starProjection v - S_N.graph.starProjection v‖ ^ 2 := by
    have hadd : S_M.graph.starProjection v =
        S_N.graph.starProjection v +
          (S_M.graph.starProjection v - S_N.graph.starProjection v) := by abel
    conv_lhs => rw [hadd]
    rw [norm_add_sq_real, horth]
    ring
  change 0 ≤ inner ℝ (S_M.A x - S_N.A x) x
  rw [inner_sub_left, hnorm_proj S_M, hnorm_proj S_N, hpyth]
  linarith [sq_nonneg ‖S_M.graph.starProjection v - S_N.graph.starProjection v‖]

private theorem clm_smul_le_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) {a b : H →L[ℂ] H}
    (hab : a ≤ b) : c • a ≤ c • b := by
  have hsub : 0 ≤ b - a := sub_nonneg.mpr hab
  have hpos := spectral_nonneg_iff_isPositive.mp hsub
  have hsa : IsSelfAdjoint (c • b - c • a) := by
    rw [← smul_sub]
    change star (c • (b - a)) = c • (b - a)
    rw [star_smul, star_trivial, hpos.isSelfAdjoint.star_eq]
  rw [← sub_nonneg, spectral_nonneg_iff_isPositive,
    ContinuousLinearMap.isPositive_def']
  refine ⟨hsa, fun x => ?_⟩
  rw [← smul_sub]
  change 0 ≤ (inner ℂ ((c • (b - a)) x) x).re
  rw [_root_.smul_apply, ← algebraMap_smul ℂ c ((b - a) x), inner_smul_left]
  have hre : 0 ≤ (inner ℂ ((b - a) x) x).re := hpos.re_inner_nonneg_left x
  change 0 ≤ (starRingEnd ℂ (c : ℂ) * inner ℂ ((b - a) x) x).re
  simp only [Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  exact mul_nonneg hc hre

private def realToComplexCM : C(UnitInterval, ℝ) →ₐ[ℝ] C(UnitInterval, ℂ) where
  toFun f := ⟨fun r => (f r : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  map_one' := by ext r; simp
  map_mul' f g := by ext r; simp
  map_zero' := by ext r; simp
  map_add' f g := by ext r; simp
  commutes' r := by ext t; simp

private theorem realToComplexCM_continuous : Continuous realToComplexCM :=
  ContinuousMap.continuous_postcomp ⟨Complex.ofReal, Complex.continuous_ofReal⟩

private theorem spectrum_A_mem_unitInterval (S : RelativeCyclicSeparatingData H)
    {r : ℝ} (hr : r ∈ spectrum ℝ S.A) : r ∈ UnitInterval := by
  have hrC : (r : ℂ) ∈ spectrum ℂ S.A := by
    rwa [← spectrum.algebraMap_mem_iff ℂ (a := S.A)] at hr
  simpa using S.spectrum_A_interval hrC

private theorem intervalCalculus_real_eq_cfc (S : RelativeCyclicSeparatingData H)
    (g : C(UnitInterval, ℝ)) (f : ℝ → ℝ)
    (hgf : ∀ r : UnitInterval, g r = f r.val) :
    S.intervalCalculus (realToComplexCM g) = cfc f S.A := by
  let φ : C(spectrum ℝ S.A, UnitInterval) :=
    ⟨fun r => ⟨r.val, spectrum_A_mem_unitInterval S r.property⟩, by fun_prop⟩
  let F₁ : C(UnitInterval, ℝ) →ₐ[ℝ] (H →L[ℂ] H) :=
    (S.intervalCalculus.toAlgHom.restrictScalars ℝ).comp realToComplexCM
  let F₂ : C(UnitInterval, ℝ) →ₐ[ℝ] (H →L[ℂ] H) :=
    (cfcHom S.A_selfAdjoint).toAlgHom.comp (ContinuousMap.compStarAlgHom' ℝ ℝ φ).toAlgHom
  have hF₁ : Continuous F₁ := S.intervalCalculus_continuous.comp realToComplexCM_continuous
  have hF₂ : Continuous F₂ :=
    (cfcHom_continuous S.A_selfAdjoint).comp (ContinuousMap.continuous_precomp φ)
  have hall : ∀ h : C(UnitInterval, ℝ), F₁ h = F₂ h := by
    intro h
    induction h using ContinuousMap.induction_on_of_compact with
    | const r =>
      change F₁ (algebraMap ℝ _ r) = F₂ (algebraMap ℝ _ r)
      rw [F₁.commutes, F₂.commutes]
    | id =>
      have hid₁ : F₁ ⟨fun r : UnitInterval => r.val, by fun_prop⟩ = S.A :=
        S.intervalCalculus_coordinate
      have hid₂ : F₂ ⟨fun r : UnitInterval => r.val, by fun_prop⟩ = S.A := by
        change cfcHom S.A_selfAdjoint _ = S.A
        convert cfcHom_id (R := ℝ) S.A_selfAdjoint using 1
        ext r
        rfl
      exact hid₁.trans hid₂.symm
    | star_id =>
      simp only [star_trivial]
      have hid₁ : F₁ ⟨fun r : UnitInterval => r.val, by fun_prop⟩ = S.A :=
        S.intervalCalculus_coordinate
      have hid₂ : F₂ ⟨fun r : UnitInterval => r.val, by fun_prop⟩ = S.A := by
        change cfcHom S.A_selfAdjoint _ = S.A
        convert cfcHom_id (R := ℝ) S.A_selfAdjoint using 1
        ext r
        rfl
      exact hid₁.trans hid₂.symm
    | add h₁ h₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
    | mul h₁ h₂ ih₁ ih₂ => rw [map_mul, map_mul, ih₁, ih₂]
    | frequently h hf =>
      have hcl : IsClosed {k : C(UnitInterval, ℝ) | F₁ k = F₂ k} := isClosed_eq hF₁ hF₂
      have hmem : h ∈ closure {k : C(UnitInterval, ℝ) | F₁ k = F₂ k} :=
        mem_closure_of_frequently_of_tendsto hf tendsto_id
      rwa [hcl.closure_eq] at hmem
  have hcont : ContinuousOn f (spectrum ℝ S.A) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (spectrum ℝ S.A).domRestrict f = fun r => g (φ r) := by
      funext r; exact (hgf (φ r)).symm
    rw [heq]
    exact g.continuous.comp φ.continuous
  calc S.intervalCalculus (realToComplexCM g) = F₁ g := rfl
    _ = F₂ g := hall g
    _ = cfc f S.A := by
      rw [cfc_apply f S.A S.A_selfAdjoint hcont]
      exact congrArg (cfcHom S.A_selfAdjoint) (ContinuousMap.ext fun r => hgf (φ r))

private theorem linearShift_pos {s r : ℝ} (hs : 0 < s) (hr : r ∈ UnitInterval) :
    0 < (s - 1) * r + 1 := by
  have heq : (s - 1) * r + 1 = s * r + (1 - r) := by ring
  rw [heq]
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · linarith
  · linarith [mul_pos hs hr0, hr.2]

private def intervalResolventRealCM {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) :
    C(UnitInterval, ℝ) :=
  ⟨fun r =>
    Real.log (((R - 1) * r.val + 1) / ((ε - 1) * r.val + 1)) - Real.log ((R + 1) / (ε + 1)),
    by
      have hR : 0 < R := lt_of_lt_of_le hε hεR
      refine Continuous.sub ?_ continuous_const
      refine Continuous.log ?_ (fun r => ?_)
      · exact ((continuous_const.mul continuous_subtypeVal).add continuous_const).div
          ((continuous_const.mul continuous_subtypeVal).add continuous_const)
          (fun r => (linearShift_pos hε r.property).ne')
      · exact (div_pos (linearShift_pos hR r.property) (linearShift_pos hε r.property)).ne'⟩

private theorem weightedPullback_arakiResolventKernel {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) :
    weightedPullback (arakiResolventKernel hε hεR) =
      intervalWeight * realToComplexCM (intervalResolventRealCM hε hεR) := by
  ext r
  by_cases h0 : r.val = 0
  · simp [weightedPullback_apply, intervalWeight, intervalCoordinate, h0]
  by_cases h1 : r.val = 1
  · simp [weightedPullback_apply, intervalWeight, intervalCoordinate, h1]
  have hr0 : 0 < r.val := lt_of_le_of_ne r.property.1 (Ne.symm h0)
  have hr1 : r.val < 1 := lt_of_le_of_ne r.property.2 h1
  have hq : 0 < (1 - r.val) / r.val := div_pos (by linarith) hr0
  change intervalWeight r *
      ((Real.log ((R + Real.exp (Real.log ((1 - r.val) / r.val))) /
          (ε + Real.exp (Real.log ((1 - r.val) / r.val)))) -
        Real.log ((R + 1) / (ε + 1)) : ℝ) : ℂ) =
    intervalWeight r *
      ((Real.log (((R - 1) * r.val + 1) / ((ε - 1) * r.val + 1)) -
        Real.log ((R + 1) / (ε + 1)) : ℝ) : ℂ)
  rw [Real.exp_log hq]
  refine congrArg (fun t : ℝ =>
    intervalWeight r * ((Real.log t - Real.log ((R + 1) / (ε + 1)) : ℝ) : ℂ)) ?_
  have hden : (ε - 1) * r.val + 1 ≠ 0 := (linearShift_pos hε r.property).ne'
  have hden' : ε + (1 - r.val) / r.val ≠ 0 := (add_pos hε hq).ne'
  rw [div_eq_div_iff hden' hden]
  field_simp [hr0.ne']
  ring

private noncomputable def intervalResolventLogFn (ε R r : ℝ) : ℝ :=
  Real.log (((R - 1) * r + 1) / ((ε - 1) * r + 1))

private noncomputable def intervalResolventShiftedLogFn (ε R r : ℝ) : ℝ :=
  intervalResolventLogFn ε R r - Real.log ((R + 1) / (ε + 1))

private theorem arakiResolvent_calculus_eq_cfc (S : RelativeCyclicSeparatingData H)
    {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) :
    S.D.calculus (arakiResolventKernel hε hεR) =
      cfc (intervalResolventShiftedLogFn ε R) S.A := by
  have h1 : S.D.calculus (arakiResolventKernel hε hεR) =
      S.intervalCalculus (realToComplexCM (intervalResolventRealCM hε hεR)) :=
    S.logCalculus_eq_interval _ _ (weightedPullback_arakiResolventKernel hε hεR)
  rw [h1]
  exact intervalCalculus_real_eq_cfc S (intervalResolventRealCM hε hεR) _ (fun _ => rfl)

private theorem cfc_linearShift_eq (S : RelativeCyclicSeparatingData H) (s : ℝ) :
    cfc (fun r : ℝ => (s - 1) * r + 1) S.A = (s - 1) • S.A + 1 := by
  rw [cfc_add (a := S.A) (f := fun r : ℝ => (s - 1) * r) (g := fun _ : ℝ => (1 : ℝ))
      (by fun_prop) continuousOn_const,
    cfc_const_mul_id (s - 1) S.A S.A_selfAdjoint, cfc_const_one ℝ S.A S.A_selfAdjoint]

private theorem linearShift_isStrictlyPositive (S : RelativeCyclicSeparatingData H)
    {s : ℝ} (hs : 0 < s) :
    IsStrictlyPositive ((s - 1) • S.A + (1 : H →L[ℂ] H)) := by
  rw [← cfc_linearShift_eq S s,
    cfc_isStrictlyPositive_iff _ S.A (by fun_prop) S.A_selfAdjoint]
  intro r hr
  exact linearShift_pos hs (spectrum_A_mem_unitInterval S hr)

private theorem arakiResolvent_op_mono_lt_one
    (S_N S_M : RelativeCyclicSeparatingData H)
    (hA : S_N.A ≤ S_M.A) {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) (hR1 : R < 1) :
    cfc (intervalResolventLogFn ε R) S_N.A ≤
      cfc (intervalResolventLogFn ε R) S_M.A := by
  have hR : 0 < R := lt_of_lt_of_le hε hεR
  have hεlt : ε < 1 := lt_of_le_of_lt hεR hR1
  have hc1 : 0 < 1 - ε := sub_pos.mpr hεlt
  have hce : 0 ≤ (R - ε) / (1 - ε) := div_nonneg (sub_nonneg.mpr hεR) hc1.le
  let Y (S : RelativeCyclicSeparatingData H) : H →L[ℂ] H :=
    algebraMap ℝ (H →L[ℂ] H) ((1 - R) / (1 - ε)) +
      ((R - ε) / (1 - ε)) • Ring.inverse ((ε - 1) • S.A + 1)
  have hY_cfc (S : RelativeCyclicSeparatingData H) :
      Y S = cfc (fun r : ℝ => ((R - 1) * r + 1) / ((ε - 1) * r + 1)) S.A := by
    have hinv : Ring.inverse ((ε - 1) • S.A + 1) =
        cfc (fun r : ℝ => ((ε - 1) * r + 1)⁻¹) S.A := by
      rw [← cfc_linearShift_eq S ε,
        ← cfc_inv (f := fun r : ℝ => (ε - 1) * r + 1) (a := S.A)
          (fun r hr => (linearShift_pos hε (spectrum_A_mem_unitInterval S hr)).ne')
          (by fun_prop) S.A_selfAdjoint]
    have hcont_inv : ContinuousOn (fun r : ℝ => ((ε - 1) * r + 1)⁻¹) (spectrum ℝ S.A) := by
      intro r hr
      exact ((continuousAt_const.mul continuousAt_id).add continuousAt_const).inv₀
        (linearShift_pos hε (spectrum_A_mem_unitInterval S hr)).ne' |>.continuousWithinAt
    dsimp only [Y]
    rw [hinv, ← cfc_const ((1 - R) / (1 - ε)) S.A S.A_selfAdjoint,
      ← cfc_const_mul ((R - ε) / (1 - ε)) (fun r : ℝ => ((ε - 1) * r + 1)⁻¹) S.A hcont_inv,
      ← cfc_add (f := fun _ : ℝ => (1 - R) / (1 - ε))
        (g := fun r : ℝ => (R - ε) / (1 - ε) * ((ε - 1) * r + 1)⁻¹) (a := S.A)
        continuousOn_const (continuousOn_const.mul hcont_inv)]
    refine cfc_congr fun r hr => ?_
    have hden := (linearShift_pos hε (spectrum_A_mem_unitInterval S hr)).ne'
    field_simp [hc1.ne', hden]
    ring
  have hlogY (S : RelativeCyclicSeparatingData H) :
      cfc (fun r : ℝ => Real.log (((R - 1) * r + 1) / ((ε - 1) * r + 1))) S.A =
        CFC.log (Y S) := by
    change _ = cfc Real.log (Y S)
    rw [hY_cfc S, ← cfc_comp' Real.log
      (fun r : ℝ => ((R - 1) * r + 1) / ((ε - 1) * r + 1)) S.A
      (by
        rintro y ⟨r, hr, rfl⟩
        have hrU := spectrum_A_mem_unitInterval S hr
        exact (Real.continuousAt_log
          (div_pos (linearShift_pos hR hrU) (linearShift_pos hε hrU)).ne').continuousWithinAt)
      (by
        intro r hr
        exact (((continuousAt_const.mul continuousAt_id).add continuousAt_const).div
          ((continuousAt_const.mul continuousAt_id).add continuousAt_const)
          (linearShift_pos hε (spectrum_A_mem_unitInterval S hr)).ne').continuousWithinAt)
      S.A_selfAdjoint]
  have hY_pos : IsStrictlyPositive (Y S_N) := by
    rw [hY_cfc S_N, cfc_isStrictlyPositive_iff _ S_N.A
      (by
        intro r hr
        exact (((continuousAt_const.mul continuousAt_id).add continuousAt_const).div
          ((continuousAt_const.mul continuousAt_id).add continuousAt_const)
          (linearShift_pos hε (spectrum_A_mem_unitInterval S_N hr)).ne').continuousWithinAt)
      S_N.A_selfAdjoint]
    intro r hr
    have hrU := spectrum_A_mem_unitInterval S_N hr
    exact div_pos (linearShift_pos hR hrU) (linearShift_pos hε hrU)
  have hL_le : (ε - 1) • S_M.A + 1 ≤ (ε - 1) • S_N.A + 1 := by
    have h2 := clm_smul_le_smul_of_nonneg hc1.le hA
    have hneg : (ε - 1) • S_M.A ≤ (ε - 1) • S_N.A := by
      have hrew (T : H →L[ℂ] H) : (ε - 1) • T = -((1 - ε) • T) := by
        rw [← neg_smul, neg_sub]
      rw [hrew, hrew]
      exact neg_le_neg h2
    exact add_le_add hneg le_rfl
  have hinv_le : Ring.inverse ((ε - 1) • S_N.A + 1) ≤ Ring.inverse ((ε - 1) • S_M.A + 1) :=
    CStarAlgebra.ringInverse_le_ringInverse hL_le (linearShift_isStrictlyPositive S_M hε)
  have hY_le : Y S_N ≤ Y S_M :=
    add_le_add le_rfl (clm_smul_le_smul_of_nonneg hce hinv_le)
  unfold intervalResolventLogFn
  rw [hlogY S_N, hlogY S_M]
  exact CFC.log_le_log hY_le hY_pos

private theorem arakiResolvent_op_mono
    (S_N S_M : RelativeCyclicSeparatingData H)
    (hA : S_N.A ≤ S_M.A) {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) :
    S_N.D.calculus (arakiResolventKernel hε hεR) ≤
      S_M.D.calculus (arakiResolventKernel hε hεR) := by
  have hR : 0 < R := lt_of_lt_of_le hε hεR
  rw [arakiResolvent_calculus_eq_cfc S_N hε hεR, arakiResolvent_calculus_eq_cfc S_M hε hεR]
  change cfc (fun r : ℝ =>
      Real.log (((R - 1) * r + 1) / ((ε - 1) * r + 1)) - Real.log ((R + 1) / (ε + 1))) S_N.A ≤
    cfc (fun r : ℝ =>
      Real.log (((R - 1) * r + 1) / ((ε - 1) * r + 1)) - Real.log ((R + 1) / (ε + 1))) S_M.A
  have hsplit (S : RelativeCyclicSeparatingData H) :
      cfc (fun r : ℝ =>
        Real.log (((R - 1) * r + 1) / ((ε - 1) * r + 1)) - Real.log ((R + 1) / (ε + 1))) S.A =
      cfc (fun r : ℝ => Real.log (((R - 1) * r + 1) / ((ε - 1) * r + 1))) S.A -
        algebraMap ℝ (H →L[ℂ] H) (Real.log ((R + 1) / (ε + 1))) := by
    have hcont : ContinuousOn (fun r : ℝ => Real.log (((R - 1) * r + 1) / ((ε - 1) * r + 1)))
        (spectrum ℝ S.A) := by
      intro r hr
      have hrU := spectrum_A_mem_unitInterval S hr
      exact (((((continuousAt_const.mul continuousAt_id).add continuousAt_const).div
        ((continuousAt_const.mul continuousAt_id).add continuousAt_const)
        (linearShift_pos hε hrU).ne').log
        (div_pos (linearShift_pos hR hrU) (linearShift_pos hε hrU)).ne')).continuousWithinAt
    rw [cfc_sub (a := S.A) (hf := hcont) (hg := continuousOn_const),
      cfc_const (Real.log ((R + 1) / (ε + 1))) S.A S.A_selfAdjoint]
  rw [hsplit S_N, hsplit S_M]
  suffices hmain :
      cfc (fun r : ℝ => Real.log (((R - 1) * r + 1) / ((ε - 1) * r + 1))) S_N.A ≤
        cfc (fun r : ℝ => Real.log (((R - 1) * r + 1) / ((ε - 1) * r + 1))) S_M.A by
    exact sub_le_sub hmain le_rfl
  by_cases h1 : ε ≤ 1 ∧ 1 ≤ R
  · have hlog_diff (S : RelativeCyclicSeparatingData H) :
        cfc (fun r : ℝ => Real.log (((R - 1) * r + 1) / ((ε - 1) * r + 1))) S.A =
          CFC.log ((R - 1) • S.A + 1) - CFC.log ((ε - 1) • S.A + 1) := by
      have hcongr : (spectrum ℝ S.A).EqOn
          (fun r : ℝ => Real.log (((R - 1) * r + 1) / ((ε - 1) * r + 1)))
          (fun r : ℝ => Real.log ((R - 1) * r + 1) - Real.log ((ε - 1) * r + 1)) := by
        intro r hr
        have hrU := spectrum_A_mem_unitInterval S hr
        exact Real.log_div (linearShift_pos hR hrU).ne' (linearShift_pos hε hrU).ne'
      have hcontR : ContinuousOn (fun r : ℝ => Real.log ((R - 1) * r + 1)) (spectrum ℝ S.A) := by
        intro r hr
        exact (((continuousAt_const.mul continuousAt_id).add continuousAt_const).log
          (linearShift_pos hR (spectrum_A_mem_unitInterval S hr)).ne').continuousWithinAt
      have hcontE : ContinuousOn (fun r : ℝ => Real.log ((ε - 1) * r + 1)) (spectrum ℝ S.A) := by
        intro r hr
        exact (((continuousAt_const.mul continuousAt_id).add continuousAt_const).log
          (linearShift_pos hε (spectrum_A_mem_unitInterval S hr)).ne').continuousWithinAt
      have hcompR : CFC.log ((R - 1) • S.A + 1) =
          cfc (fun r : ℝ => Real.log ((R - 1) * r + 1)) S.A := by
        change cfc Real.log ((R - 1) • S.A + 1) = _
        rw [← cfc_linearShift_eq S R, ← cfc_comp' Real.log (fun r : ℝ => (R - 1) * r + 1)
          S.A (by
            rintro y ⟨r, hr, rfl⟩
            exact (Real.continuousAt_log
              (linearShift_pos hR (spectrum_A_mem_unitInterval S hr)).ne').continuousWithinAt)
          (by fun_prop) S.A_selfAdjoint]
      have hcompE : CFC.log ((ε - 1) • S.A + 1) =
          cfc (fun r : ℝ => Real.log ((ε - 1) * r + 1)) S.A := by
        change cfc Real.log ((ε - 1) • S.A + 1) = _
        rw [← cfc_linearShift_eq S ε, ← cfc_comp' Real.log (fun r : ℝ => (ε - 1) * r + 1)
          S.A (by
            rintro y ⟨r, hr, rfl⟩
            exact (Real.continuousAt_log
              (linearShift_pos hε (spectrum_A_mem_unitInterval S hr)).ne').continuousWithinAt)
          (by fun_prop) S.A_selfAdjoint]
      rw [cfc_congr hcongr, cfc_sub (a := S.A) (hf := hcontR) (hg := hcontE), hcompR, hcompE]
    rw [hlog_diff S_N, hlog_diff S_M]
    have hRle : (R - 1) • S_N.A + 1 ≤ (R - 1) • S_M.A + 1 :=
      add_le_add (clm_smul_le_smul_of_nonneg (sub_nonneg.mpr h1.2) hA) le_rfl
    have hEle : (ε - 1) • S_M.A + 1 ≤ (ε - 1) • S_N.A + 1 := by
      have h2 := clm_smul_le_smul_of_nonneg (sub_nonneg.mpr h1.1) hA
      have hneg : (ε - 1) • S_M.A ≤ (ε - 1) • S_N.A := by
        have hrew (T : H →L[ℂ] H) : (ε - 1) • T = -((1 - ε) • T) := by
          rw [← neg_smul, neg_sub]
        rw [hrew, hrew]
        exact neg_le_neg h2
      exact add_le_add hneg le_rfl
    exact sub_le_sub
      (CFC.log_le_log hRle (linearShift_isStrictlyPositive S_N hR))
      (CFC.log_le_log hEle (linearShift_isStrictlyPositive S_M hε))
  · rcases lt_or_ge 1 ε with hε1 | hε1
    · have hc1 : 0 < ε - 1 := sub_pos.mpr hε1
      have hce : 0 ≤ (R - ε) / (ε - 1) := div_nonneg (sub_nonneg.mpr hεR) hc1.le
      let X (S : RelativeCyclicSeparatingData H) : H →L[ℂ] H :=
        algebraMap ℝ (H →L[ℂ] H) ((R - 1) / (ε - 1)) -
          ((R - ε) / (ε - 1)) • Ring.inverse ((ε - 1) • S.A + 1)
      have hX_cfc (S : RelativeCyclicSeparatingData H) :
          X S = cfc (fun r : ℝ => ((R - 1) * r + 1) / ((ε - 1) * r + 1)) S.A := by
        have hinv : Ring.inverse ((ε - 1) • S.A + 1) =
            cfc (fun r : ℝ => ((ε - 1) * r + 1)⁻¹) S.A := by
          rw [← cfc_linearShift_eq S ε,
            ← cfc_inv (f := fun r : ℝ => (ε - 1) * r + 1) (a := S.A)
              (fun r hr => (linearShift_pos hε (spectrum_A_mem_unitInterval S hr)).ne')
              (by fun_prop) S.A_selfAdjoint]
        have hcont_inv : ContinuousOn (fun r : ℝ => ((ε - 1) * r + 1)⁻¹) (spectrum ℝ S.A) := by
          intro r hr
          exact ((continuousAt_const.mul continuousAt_id).add continuousAt_const).inv₀
            (linearShift_pos hε (spectrum_A_mem_unitInterval S hr)).ne' |>.continuousWithinAt
        dsimp only [X]
        rw [hinv, ← cfc_const ((R - 1) / (ε - 1)) S.A S.A_selfAdjoint,
          ← cfc_const_mul ((R - ε) / (ε - 1)) (fun r : ℝ => ((ε - 1) * r + 1)⁻¹) S.A hcont_inv,
          ← cfc_sub (f := fun _ : ℝ => (R - 1) / (ε - 1))
            (g := fun r : ℝ => (R - ε) / (ε - 1) * ((ε - 1) * r + 1)⁻¹) (a := S.A)
            continuousOn_const (continuousOn_const.mul hcont_inv)]
        refine cfc_congr fun r hr => ?_
        have hden := (linearShift_pos hε (spectrum_A_mem_unitInterval S hr)).ne'
        field_simp [hc1.ne', hden]
        ring
      have hlogX (S : RelativeCyclicSeparatingData H) :
          cfc (fun r : ℝ => Real.log (((R - 1) * r + 1) / ((ε - 1) * r + 1))) S.A =
            CFC.log (X S) := by
        change _ = cfc Real.log (X S)
        rw [hX_cfc S, ← cfc_comp' Real.log
          (fun r : ℝ => ((R - 1) * r + 1) / ((ε - 1) * r + 1)) S.A
          (by
            rintro y ⟨r, hr, rfl⟩
            have hrU := spectrum_A_mem_unitInterval S hr
            exact (Real.continuousAt_log
              (div_pos (linearShift_pos hR hrU) (linearShift_pos hε hrU)).ne').continuousWithinAt)
          (by
            intro r hr
            exact (((continuousAt_const.mul continuousAt_id).add continuousAt_const).div
              ((continuousAt_const.mul continuousAt_id).add continuousAt_const)
              (linearShift_pos hε (spectrum_A_mem_unitInterval S hr)).ne').continuousWithinAt)
          S.A_selfAdjoint]
      have hX_pos : IsStrictlyPositive (X S_N) := by
        rw [hX_cfc S_N, cfc_isStrictlyPositive_iff _ S_N.A
          (by
            intro r hr
            exact (((continuousAt_const.mul continuousAt_id).add continuousAt_const).div
              ((continuousAt_const.mul continuousAt_id).add continuousAt_const)
              (linearShift_pos hε (spectrum_A_mem_unitInterval S_N hr)).ne').continuousWithinAt)
          S_N.A_selfAdjoint]
        intro r hr
        have hrU := spectrum_A_mem_unitInterval S_N hr
        exact div_pos (linearShift_pos hR hrU) (linearShift_pos hε hrU)
      have hL_le : (ε - 1) • S_N.A + 1 ≤ (ε - 1) • S_M.A + 1 :=
        add_le_add (clm_smul_le_smul_of_nonneg hc1.le hA) le_rfl
      have hinv_le : Ring.inverse ((ε - 1) • S_M.A + 1) ≤ Ring.inverse ((ε - 1) • S_N.A + 1) :=
        CStarAlgebra.ringInverse_le_ringInverse hL_le (linearShift_isStrictlyPositive S_N hε)
      have hX_le : X S_N ≤ X S_M :=
        sub_le_sub le_rfl (clm_smul_le_smul_of_nonneg hce hinv_le)
      rw [hlogX S_N, hlogX S_M]
      exact CFC.log_le_log hX_le hX_pos
    · have hR1 : R < 1 := by
        by_contra hge
        push Not at hge
        exact h1 ⟨hε1, hge⟩
      exact arakiResolvent_op_mono_lt_one S_N S_M hA hε hεR hR1

theorem arakiResolventApprox_mono_of_le
    (S_N S_M : RelativeCyclicSeparatingData H)
    (hNM : S_N.M ≤ S_M.M) (hphi : S_N.phi = S_M.phi) (hpsi : S_N.psi = S_M.psi)
    {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) :
    arakiResolventApprox S_N hε hεR ≤ arakiResolventApprox S_M hε hεR := by
  have hA : S_N.A ≤ S_M.A := relativeData_A_le_of_le S_N S_M hNM hphi hpsi
  have hop := arakiResolvent_op_mono S_N S_M hA hε hεR
  have hpos := (spectral_nonneg_iff_isPositive.mp
    (sub_nonneg.mpr hop)).re_inner_nonneg_right S_N.psi
  unfold arakiResolventApprox
  rw [← hpsi]
  change 0 ≤ (inner ℂ S_N.psi
    (S_M.D.calculus (arakiResolventKernel hε hεR) S_N.psi -
      S_N.D.calculus (arakiResolventKernel hε hεR) S_N.psi)).re at hpos
  rw [inner_sub_right, Complex.sub_re] at hpos
  linarith

private theorem calculus_inner_re_mono (S : RelativeCyclicSeparatingData H)
    {f g : BoundedContinuousFunction ℝ ℂ}
    (hf : ∀ u, (f u).im = 0) (hg : ∀ u, (g u).im = 0)
    (hfg : ∀ u, (f u).re ≤ (g u).re) :
    (inner ℂ S.psi (S.D.calculus f S.psi)).re ≤ (inner ℂ S.psi (S.D.calculus g S.psi)).re := by
  let h : BoundedContinuousFunction ℝ ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun u : ℝ => ((Real.sqrt ((g u).re - (f u).re) : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp
        (Real.continuous_sqrt.comp
          ((Complex.continuous_re.comp g.continuous).sub
            (Complex.continuous_re.comp f.continuous))))
      (Real.sqrt (‖g‖ + ‖f‖))
      (fun u => by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        apply Real.sqrt_le_sqrt
        have h1 : (g u).re ≤ ‖g‖ := (Complex.re_le_norm (g u)).trans (g.norm_coe_le_norm u)
        have h2 : -(f u).re ≤ ‖f‖ := by
          have := Complex.abs_re_le_norm (f u)
          have hn := f.norm_coe_le_norm u
          linarith [neg_le_abs (f u).re]
        linarith)
  have hdiff : g - f = star h * h := by
    ext u
    have hnn : 0 ≤ (g u).re - (f u).re := sub_nonneg.mpr (hfg u)
    change g u - f u =
      star ((Real.sqrt ((g u).re - (f u).re) : ℝ) : ℂ) *
        ((Real.sqrt ((g u).re - (f u).re) : ℝ) : ℂ)
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
    apply Complex.ext
    · simp
    · simp [hf u, hg u]
  have heq : (inner ℂ S.psi (S.D.calculus g S.psi)).re -
      (inner ℂ S.psi (S.D.calculus f S.psi)).re = ‖S.D.calculus h S.psi‖ ^ 2 := by
    rw [← Complex.sub_re, ← inner_sub_right, ← _root_.sub_apply, ← map_sub, hdiff, map_mul,
      map_star]
    change (inner ℂ S.psi
      ((ContinuousLinearMap.adjoint (S.D.calculus h)) (S.D.calculus h S.psi))).re = _
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  linarith [sq_nonneg ‖S.D.calculus h S.psi‖]

private theorem expCut_inner_eq_norm_sq (S : RelativeCyclicSeparatingData H) (n : ℕ) :
    (inner ℂ S.psi
      (S.D.calculus (halfExponentialCutoff n * halfExponentialCutoff n) S.psi)).re =
      ‖S.D.calculus (halfExponentialCutoff n) S.psi‖ ^ 2 := by
  have hsa : star (halfExponentialCutoff n) = halfExponentialCutoff n := by
    ext u
    change star ((Real.exp (min (n : ℝ) u / 2) : ℝ) : ℂ) = _
    exact Complex.conj_ofReal _
  nth_rw 1 [← hsa]
  rw [map_mul, map_star]
  change (inner ℂ S.psi
    ((ContinuousLinearMap.adjoint (S.D.calculus (halfExponentialCutoff n)))
      (S.D.calculus (halfExponentialCutoff n) S.psi))).re = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

private theorem expCut_inner_tendsto_one (S : RelativeCyclicSeparatingData H) :
    Tendsto
      (fun n : ℕ =>
        (inner ℂ S.psi
          (S.D.calculus (halfExponentialCutoff n * halfExponentialCutoff n) S.psi)).re)
      atTop (𝓝 1) := by
  have hsq : Tendsto (fun n : ℕ => ‖S.D.calculus (halfExponentialCutoff n) S.psi‖ ^ 2)
      atTop (𝓝 (‖S.J.symm S.phi‖ ^ 2)) :=
    (S.psi_mem_halfGraph.norm).pow 2
  rw [S.J.symm.norm_map, S.norm_phi, one_pow] at hsq
  exact hsq.congr fun n => (expCut_inner_eq_norm_sq S n).symm

private theorem resolventKernel_re_eq {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) (u : ℝ) :
    (arakiResolventKernel hε hεR u).re =
      Real.log ((R + Real.exp u) / (R + 1)) + Real.log (1 + ε) - Real.log (ε + Real.exp u) := by
  have hR : 0 < R := lt_of_lt_of_le hε hεR
  change Real.log ((R + Real.exp u) / (ε + Real.exp u)) - Real.log ((R + 1) / (ε + 1)) = _
  rw [Real.log_div (add_pos hR (Real.exp_pos u)).ne' (add_pos hε (Real.exp_pos u)).ne',
    Real.log_div (add_pos hR zero_lt_one).ne' (add_pos hε zero_lt_one).ne',
    Real.log_div (add_pos hR (Real.exp_pos u)).ne' (add_pos hR zero_lt_one).ne']
  rw [add_comm (1 : ℝ) ε]
  ring

private theorem arakiResolventApprox_upper_bound (S : RelativeCyclicSeparatingData H)
    {ε R : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (h1R : 1 ≤ R) :
    ENNReal.ofReal (arakiResolventApprox S hε (hε1.trans h1R)) ≤
      arakiRelativeEntropy S + ENNReal.ofReal (1 / (R + 1) + ε) := by
  have hεR : ε ≤ R := hε1.trans h1R
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one h1R
  have hstep (n : ℕ) :
      ENNReal.ofReal
          ((inner ℂ S.psi
              (S.D.calculus (halfExponentialCutoff n * halfExponentialCutoff n) S.psi)).re - 1 +
            arakiResolventApprox S hε hεR) ≤
        arakiRelativeEntropy S +
          ENNReal.ofReal
            ((inner ℂ S.psi
                (S.D.calculus (halfExponentialCutoff n * halfExponentialCutoff n) S.psi)).re /
              (R + 1) + ε) := by
    obtain ⟨M, hM⟩ := exists_nat_ge (max (Real.log (R / ε)) (Real.exp (n : ℝ)))
    have hM_log : Real.log (R / ε) ≤ (M : ℝ) := (le_max_left _ _).trans hM
    have hM_exp : Real.exp (n : ℝ) ≤ (M : ℝ) := (le_max_right _ _).trans hM
    let expCut : BoundedContinuousFunction ℝ ℂ :=
      halfExponentialCutoff n * halfExponentialCutoff n
    let lhsF : BoundedContinuousFunction ℝ ℂ :=
      expCut - 1 + arakiResolventKernel hε hεR
    let rhsF : BoundedContinuousFunction ℝ ℂ :=
      arakiCutoff M + (((1 / (R + 1) : ℝ) : ℂ) • expCut) + ((ε : ℂ) • 1)
    have hexp_val (u : ℝ) : expCut u = ((Real.exp (min (n : ℝ) u) : ℝ) : ℂ) := by
      change ((Real.exp (min (n : ℝ) u / 2) : ℝ) : ℂ) *
          ((Real.exp (min (n : ℝ) u / 2) : ℝ) : ℂ) = _
      rw [← Complex.ofReal_mul, ← Real.exp_add, add_halves]
    have hpt (u : ℝ) : (lhsF u).re ≤ (rhsF u).re := by
      have hl : (lhsF u).re =
          Real.exp (min (n : ℝ) u) - 1 + (arakiResolventKernel hε hεR u).re := by
        change (expCut u - 1 + arakiResolventKernel hε hεR u).re = _
        rw [hexp_val u]
        simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re]
      have hr : (rhsF u).re =
          min (M : ℝ) (kleinFn u) + Real.exp (min (n : ℝ) u) / (R + 1) + ε := by
        change (arakiCutoff M u + (((1 / (R + 1) : ℝ) : ℂ) • expCut u) + ((ε : ℂ) • (1 : ℂ))).re = _
        rw [arakiCutoff_apply, hexp_val u]
        simp only [smul_eq_mul, mul_one, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, one_div]
        ring
      rw [hl, hr]
      have hlog1e : Real.log (1 + ε) ≤ ε := by
        have := Real.log_le_sub_one_of_pos (add_pos zero_lt_one hε)
        linarith
      have hlog_eu (x : ℝ) : x ≤ Real.log (ε + Real.exp x) := by
        nth_rw 1 [← Real.log_exp x]
        exact Real.log_le_log (Real.exp_pos x) (by linarith)
      have hlogR_le (x : ℝ) :
          Real.log ((R + Real.exp x) / (R + 1)) ≤ Real.exp x / (R + 1) := by
        have hpos : 0 < (R + Real.exp x) / (R + 1) :=
          div_pos (add_pos hR (Real.exp_pos x)) (add_pos hR zero_lt_one)
        have h1 := Real.log_le_sub_one_of_pos hpos
        have hsub : (R + Real.exp x) / (R + 1) - 1 = (Real.exp x - 1) / (R + 1) := by
          field_simp [(add_pos hR zero_lt_one).ne']
          ring
        have hle : (Real.exp x - 1) / (R + 1) ≤ Real.exp x / (R + 1) :=
          div_le_div_of_nonneg_right (by linarith) (add_pos hR zero_lt_one).le
        linarith
      rcases le_or_gt u 0 with hu0 | hu0
      · have hmin : min (n : ℝ) u = u := min_eq_right (hu0.trans (Nat.cast_nonneg n))
        rw [hmin]
        have hke_le_M : Real.exp u - 1 + (arakiResolventKernel hε hεR u).re ≤ (M : ℝ) := by
          have hk_le : (arakiResolventKernel hε hεR u).re ≤ Real.log (R / ε) := by
            change Real.log ((R + Real.exp u) / (ε + Real.exp u)) - Real.log ((R + 1) / (ε + 1)) ≤ _
            have h1 : Real.log ((R + Real.exp u) / (ε + Real.exp u)) ≤ Real.log (R / ε) := by
              apply Real.log_le_log (div_pos (add_pos hR (Real.exp_pos u))
                (add_pos hε (Real.exp_pos u)))
              rw [div_le_div_iff₀ (add_pos hε (Real.exp_pos u)) hε]
              nlinarith [Real.exp_pos u]
            have h2 : 0 ≤ Real.log ((R + 1) / (ε + 1)) :=
              Real.log_nonneg ((one_le_div (add_pos hε zero_lt_one)).mpr (by linarith))
            linarith
          have hexp1 : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr hu0
          linarith
        have hke_le_kl : Real.exp u - 1 + (arakiResolventKernel hε hεR u).re ≤
            kleinFn u + Real.exp u / (R + 1) + ε := by
          rw [resolventKernel_re_eq hε hεR u]
          unfold kleinFn
          linarith [hlogR_le u, hlog1e, hlog_eu u]
        have hpos_t : 0 ≤ Real.exp u / (R + 1) + ε := by positivity
        rcases min_cases (M : ℝ) (kleinFn u) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] <;> linarith
      · rcases le_or_gt u (n : ℝ) with hun | hun
        · have hmin : min (n : ℝ) u = u := min_eq_right hun
          rw [hmin, resolventKernel_re_eq hε hεR u]
          have hklM : kleinFn u ≤ (M : ℝ) := by
            unfold kleinFn
            have hexp_le : Real.exp u ≤ Real.exp (n : ℝ) := Real.exp_le_exp.mpr hun
            linarith
          rw [min_eq_right hklM]
          unfold kleinFn
          linarith [hlogR_le u, hlog1e, hlog_eu u]
        · have hmin : min (n : ℝ) u = (n : ℝ) := min_eq_left hun.le
          rw [hmin]
          have hk_anti : (arakiResolventKernel hε hεR u).re ≤
              (arakiResolventKernel hε hεR (n : ℝ)).re := by
            change Real.log ((R + Real.exp u) / (ε + Real.exp u)) - Real.log ((R + 1) / (ε + 1)) ≤
              Real.log ((R + Real.exp (n : ℝ)) / (ε + Real.exp (n : ℝ))) -
                Real.log ((R + 1) / (ε + 1))
            apply sub_le_sub_right
            apply Real.log_le_log
              (div_pos (add_pos hR (Real.exp_pos u)) (add_pos hε (Real.exp_pos u)))
            rw [div_le_div_iff₀ (add_pos hε (Real.exp_pos u))
              (add_pos hε (Real.exp_pos (n : ℝ)))]
            have hexp_lt : Real.exp (n : ℝ) ≤ Real.exp u := Real.exp_le_exp.mpr hun.le
            nlinarith
          have hkn : (arakiResolventKernel hε hεR (n : ℝ)).re ≤
              Real.exp (n : ℝ) / (R + 1) + ε - (n : ℝ) := by
            rw [resolventKernel_re_eq hε hεR (n : ℝ)]
            linarith [hlogR_le (n : ℝ), hlog1e, hlog_eu (n : ℝ)]
          have hkln_le_u : kleinFn (n : ℝ) ≤ kleinFn u := by
            unfold kleinFn
            have hdiff : Real.exp u - Real.exp (n : ℝ) =
                Real.exp (n : ℝ) * (Real.exp (u - (n : ℝ)) - 1) := by
              rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
            have h1 : u - (n : ℝ) ≤ Real.exp (u - (n : ℝ)) - 1 := by
              linarith [Real.add_one_le_exp (u - (n : ℝ))]
            have h2 : 1 ≤ Real.exp (n : ℝ) := Real.one_le_exp (Nat.cast_nonneg n)
            nlinarith [hun.le]
          have hkln_le_M : kleinFn (n : ℝ) ≤ (M : ℝ) := by
            unfold kleinFn
            linarith [Nat.cast_nonneg (α := ℝ) n]
          have hle_min : Real.exp (n : ℝ) - 1 - (n : ℝ) ≤ min (M : ℝ) (kleinFn u) :=
            le_min hkln_le_M hkln_le_u
          linarith
    have hmono := calculus_inner_re_mono S (f := lhsF) (g := rhsF)
      (fun u => by
        change (expCut u - 1 + arakiResolventKernel hε hεR u).im = 0
        rw [hexp_val u]; simp [arakiResolventKernel])
      (fun u => by
        change (arakiCutoff M u + (((1 / (R + 1) : ℝ) : ℂ) • expCut u) +
          ((ε : ℂ) • (1 : ℂ))).im = 0
        rw [arakiCutoff_apply, hexp_val u]; simp)
      hpt
    have h1_inner : (inner ℂ S.psi S.psi).re = 1 := by
      have h := inner_self_eq_norm_sq (𝕜 := ℂ) S.psi
      rw [S.norm_psi, one_pow] at h
      exact h
    have hlhs_eq : (inner ℂ S.psi (S.D.calculus lhsF S.psi)).re =
        (inner ℂ S.psi (S.D.calculus expCut S.psi)).re - 1 + arakiResolventApprox S hε hεR := by
      change (inner ℂ S.psi (S.D.calculus (expCut - 1 + arakiResolventKernel hε hεR) S.psi)).re = _
      rw [map_add, map_sub, map_one, _root_.add_apply, _root_.sub_apply, _root_.one_apply_eq_self,
        inner_add_right, inner_sub_right, Complex.add_re, Complex.sub_re, h1_inner]
      rfl
    have hrhs_eq : (inner ℂ S.psi (S.D.calculus rhsF S.psi)).re =
        arakiApprox S M + (inner ℂ S.psi (S.D.calculus expCut S.psi)).re / (R + 1) + ε := by
      change (inner ℂ S.psi
        (S.D.calculus (arakiCutoff M + (((1 / (R + 1) : ℝ) : ℂ) • expCut) +
          ((ε : ℂ) • 1)) S.psi)).re = _
      rw [map_add, map_add, map_smul, map_smul, map_one, _root_.add_apply, _root_.add_apply,
        _root_.smul_apply, _root_.smul_apply, _root_.one_apply_eq_self,
        inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, h1_inner, mul_one]
      unfold arakiApprox
      ring
    rw [hlhs_eq, hrhs_eq] at hmono
    have hnn1 : 0 ≤ arakiApprox S M := arakiApprox_nonneg S M
    have hnn2 : 0 ≤ (inner ℂ S.psi (S.D.calculus expCut S.psi)).re / (R + 1) + ε := by
      have hexp_nn : 0 ≤ (inner ℂ S.psi (S.D.calculus expCut S.psi)).re := by
        rw [expCut_inner_eq_norm_sq]; exact sq_nonneg _
      positivity
    calc ENNReal.ofReal ((inner ℂ S.psi (S.D.calculus expCut S.psi)).re - 1 +
            arakiResolventApprox S hε hεR)
        ≤ ENNReal.ofReal (arakiApprox S M +
            ((inner ℂ S.psi (S.D.calculus expCut S.psi)).re / (R + 1) + ε)) := by
          apply ENNReal.ofReal_le_ofReal
          linarith
      _ = ENNReal.ofReal (arakiApprox S M) +
            ENNReal.ofReal ((inner ℂ S.psi (S.D.calculus expCut S.psi)).re / (R + 1) + ε) :=
          ENNReal.ofReal_add hnn1 hnn2
      _ ≤ arakiRelativeEntropy S +
            ENNReal.ofReal ((inner ℂ S.psi (S.D.calculus expCut S.psi)).re / (R + 1) + ε) :=
          add_le_add (le_iSup (fun m : ℕ => ENNReal.ofReal (arakiApprox S m)) M) le_rfl
  have hL : Tendsto
      (fun n : ℕ =>
        ENNReal.ofReal
          ((inner ℂ S.psi
              (S.D.calculus (halfExponentialCutoff n * halfExponentialCutoff n) S.psi)).re - 1 +
            arakiResolventApprox S hε hεR))
      atTop (𝓝 (ENNReal.ofReal (arakiResolventApprox S hε hεR))) := by
    have h1 := ((expCut_inner_tendsto_one S).sub_const 1).add_const (arakiResolventApprox S hε hεR)
    simpa only [Function.comp_def, sub_self, zero_add] using
      (ENNReal.continuous_ofReal.tendsto _).comp h1
  have hRlim : Tendsto
      (fun n : ℕ =>
        arakiRelativeEntropy S +
          ENNReal.ofReal
            ((inner ℂ S.psi
                (S.D.calculus (halfExponentialCutoff n * halfExponentialCutoff n) S.psi)).re /
              (R + 1) + ε))
      atTop (𝓝 (arakiRelativeEntropy S + ENNReal.ofReal (1 / (R + 1) + ε))) := by
    have h1 := ((expCut_inner_tendsto_one S).div_const (R + 1)).add_const ε
    exact tendsto_const_nhds.add ((ENNReal.continuous_ofReal.tendsto _).comp h1)
  exact le_of_tendsto_of_tendsto hL hRlim (Eventually.of_forall hstep)

private theorem arakiResolventApprox_lower_bound (S : RelativeCyclicSeparatingData H)
    (M : ℕ) {δ ε R : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε ≤ 1) (h1R : 1 ≤ R)
    (hε_exp : ε ≤ Real.exp (-((M : ℝ) + 3)))
    (hε_δ : ε * Real.exp ((M : ℝ) + 3) ≤ δ / 2)
    (hR_δ : 1 / R ≤ δ / 2) :
    arakiApprox S M - δ ≤ arakiResolventApprox S hε (hε1.trans h1R) := by
  have hεR : ε ≤ R := hε1.trans h1R
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one h1R
  let L : ℝ := (M : ℝ) + 3
  obtain ⟨N₀, hN₀⟩ :=
    exists_nat_ge (max 0 (Real.log ((M : ℝ) + 1 + Real.log ((R + 1) / (ε + 1)))))
  have hstep : ∀ n : ℕ, N₀ ≤ n →
      arakiApprox S M - δ ≤
        (inner ℂ S.psi
            (S.D.calculus (halfExponentialCutoff n * halfExponentialCutoff n) S.psi)).re - 1 +
          arakiResolventApprox S hε hεR := by
    intro n hn
    have hn_exp : (M : ℝ) + 1 + Real.log ((R + 1) / (ε + 1)) ≤ Real.exp (n : ℝ) := by
      have hpos_arg : 0 < (M : ℝ) + 1 + Real.log ((R + 1) / (ε + 1)) := by
        have hlog_nn : 0 ≤ Real.log ((R + 1) / (ε + 1)) :=
          Real.log_nonneg ((one_le_div (add_pos hε zero_lt_one)).mpr (by linarith))
        linarith [Nat.cast_nonneg (α := ℝ) M]
      have hle : Real.log ((M : ℝ) + 1 + Real.log ((R + 1) / (ε + 1))) ≤ (n : ℝ) :=
        ((le_max_right _ _).trans hN₀).trans (Nat.cast_le.mpr hn)
      simpa only [Real.exp_log hpos_arg] using Real.exp_le_exp.mpr hle
    let expCut : BoundedContinuousFunction ℝ ℂ :=
      halfExponentialCutoff n * halfExponentialCutoff n
    let lhsF : BoundedContinuousFunction ℝ ℂ :=
      arakiCutoff M - ((δ : ℂ) • 1)
    let rhsF : BoundedContinuousFunction ℝ ℂ :=
      expCut - 1 + arakiResolventKernel hε hεR
    have hexp_val (u : ℝ) : expCut u = ((Real.exp (min (n : ℝ) u) : ℝ) : ℂ) := by
      change ((Real.exp (min (n : ℝ) u / 2) : ℝ) : ℂ) *
          ((Real.exp (min (n : ℝ) u / 2) : ℝ) : ℂ) = _
      rw [← Complex.ofReal_mul, ← Real.exp_add, add_halves]
    have hpt (u : ℝ) : (lhsF u).re ≤ (rhsF u).re := by
      have hl : (lhsF u).re = min (M : ℝ) (kleinFn u) - δ := by
        change (arakiCutoff M u - ((δ : ℂ) • (1 : ℂ))).re = _
        rw [arakiCutoff_apply]; simp
      have hr : (rhsF u).re =
          Real.exp (min (n : ℝ) u) - 1 + (arakiResolventKernel hε hεR u).re := by
        change (expCut u - 1 + arakiResolventKernel hε hεR u).re = _
        rw [hexp_val u]
        simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re]
      rw [hl, hr]
      have hlogR_ge (x : ℝ) : -(1 / R) ≤ Real.log ((R + Real.exp x) / (R + 1)) := by
        have h1 : R / (R + 1) ≤ (R + Real.exp x) / (R + 1) :=
          div_le_div_of_nonneg_right (by linarith [Real.exp_pos x]) (add_pos hR zero_lt_one).le
        have h2 : Real.log (R / (R + 1)) ≤ Real.log ((R + Real.exp x) / (R + 1)) :=
          Real.log_le_log (div_pos hR (add_pos hR zero_lt_one)) h1
        have h3 : Real.log (R / (R + 1)) = -Real.log ((R + 1) / R) := by
          rw [← Real.log_inv, inv_div]
        have h4 : Real.log ((R + 1) / R) ≤ 1 / R := by
          have hsub : (R + 1) / R - 1 = 1 / R := by field_simp [hR.ne']; ring
          linarith [Real.log_le_sub_one_of_pos (div_pos (add_pos hR zero_lt_one) hR)]
        linarith
      have hlog1e_nn : 0 ≤ Real.log (1 + ε) := Real.log_nonneg (by linarith)
      rcases lt_or_ge u (-L) with huL | huL
      · have hmin : min (n : ℝ) u = u := by
          apply min_eq_right
          have hLpos : 0 < L := by dsimp [L]; linarith [Nat.cast_nonneg (α := ℝ) M]
          linarith [Nat.cast_nonneg (α := ℝ) n]
        rw [hmin, resolventKernel_re_eq hε hεR u]
        have h1R_le1 : 1 / R ≤ 1 := (div_le_one hR).mpr h1R
        have hsum_le : ε + Real.exp u ≤ Real.exp (1 - L) := by
          have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have heu : Real.exp u ≤ Real.exp (-L) := Real.exp_le_exp.mpr huL.le
          calc ε + Real.exp u ≤ Real.exp (-L) + Real.exp (-L) := add_le_add hε_exp heu
            _ = 2 * Real.exp (-L) := by ring
            _ ≤ Real.exp 1 * Real.exp (-L) :=
                mul_le_mul_of_nonneg_right h2e (Real.exp_pos (-L)).le
            _ = Real.exp (1 - L) := by rw [← Real.exp_add]; ring_nf
        have hlog_eu : Real.log (ε + Real.exp u) ≤ 1 - L := by
          have h := Real.log_le_log (add_pos hε (Real.exp_pos u)) hsum_le
          rwa [Real.log_exp] at h
        have hM_ge : min (M : ℝ) (kleinFn u) ≤ (M : ℝ) := min_le_left _ _
        dsimp [L] at hlog_eu
        linarith [Real.exp_pos u, hlogR_ge u]
      · rcases le_or_gt u (n : ℝ) with hun | hun
        · have hmin : min (n : ℝ) u = u := min_eq_right hun
          rw [hmin, resolventKernel_re_eq hε hεR u]
          have hlog_eu : Real.log (ε + Real.exp u) ≤ u + δ / 2 := by
            have hfac : ε + Real.exp u = Real.exp u * (1 + ε * Real.exp (-u)) := by
              rw [mul_add, mul_one, mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
                mul_one, add_comm]
            rw [hfac, Real.log_mul (Real.exp_pos u).ne'
                (add_pos zero_lt_one (mul_pos hε (Real.exp_pos (-u)))).ne',
              Real.log_exp]
            have h1 : Real.log (1 + ε * Real.exp (-u)) ≤ ε * Real.exp (-u) := by
              linarith [Real.log_le_sub_one_of_pos
                (add_pos zero_lt_one (mul_pos hε (Real.exp_pos (-u))))]
            have h2 : ε * Real.exp (-u) ≤ ε * Real.exp L :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hε.le
            linarith
          have hmin_le : min (M : ℝ) (kleinFn u) ≤ Real.exp u - 1 - u :=
            min_le_right (M : ℝ) (kleinFn u)
          linarith [hlogR_ge u]
        · have hmin : min (n : ℝ) u = (n : ℝ) := min_eq_left hun.le
          rw [hmin]
          have hk_ge : -Real.log ((R + 1) / (ε + 1)) ≤ (arakiResolventKernel hε hεR u).re := by
            change -Real.log ((R + 1) / (ε + 1)) ≤
              Real.log ((R + Real.exp u) / (ε + Real.exp u)) - Real.log ((R + 1) / (ε + 1))
            have hlog_nn : 0 ≤ Real.log ((R + Real.exp u) / (ε + Real.exp u)) :=
              Real.log_nonneg ((one_le_div (add_pos hε (Real.exp_pos u))).mpr (by linarith))
            linarith
          have hM_ge : min (M : ℝ) (kleinFn u) ≤ (M : ℝ) := min_le_left _ _
          linarith
    have hmono := calculus_inner_re_mono S (f := lhsF) (g := rhsF)
      (fun u => by
        change (arakiCutoff M u - ((δ : ℂ) • (1 : ℂ))).im = 0
        rw [arakiCutoff_apply]; simp)
      (fun u => by
        change (expCut u - 1 + arakiResolventKernel hε hεR u).im = 0
        rw [hexp_val u]; simp [arakiResolventKernel])
      hpt
    have h1_inner : (inner ℂ S.psi S.psi).re = 1 := by
      have h := inner_self_eq_norm_sq (𝕜 := ℂ) S.psi
      rw [S.norm_psi, one_pow] at h
      exact h
    have hlhs_eq : (inner ℂ S.psi (S.D.calculus lhsF S.psi)).re = arakiApprox S M - δ := by
      change (inner ℂ S.psi (S.D.calculus (arakiCutoff M - ((δ : ℂ) • 1)) S.psi)).re = _
      rw [map_sub, map_smul, map_one, _root_.sub_apply, _root_.smul_apply,
        _root_.one_apply_eq_self, inner_sub_right, inner_smul_right]
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, h1_inner, mul_one]
      rfl
    have hrhs_eq : (inner ℂ S.psi (S.D.calculus rhsF S.psi)).re =
        (inner ℂ S.psi (S.D.calculus expCut S.psi)).re - 1 + arakiResolventApprox S hε hεR := by
      change (inner ℂ S.psi (S.D.calculus (expCut - 1 + arakiResolventKernel hε hεR) S.psi)).re = _
      rw [map_add, map_sub, map_one, _root_.add_apply, _root_.sub_apply, _root_.one_apply_eq_self,
        inner_add_right, inner_sub_right, Complex.add_re, Complex.sub_re, h1_inner]
      rfl
    rw [hlhs_eq, hrhs_eq] at hmono
    exact hmono
  have hRlim : Tendsto
      (fun n : ℕ =>
        (inner ℂ S.psi
            (S.D.calculus (halfExponentialCutoff n * halfExponentialCutoff n) S.psi)).re - 1 +
          arakiResolventApprox S hε hεR)
      atTop (𝓝 (arakiResolventApprox S hε hεR)) := by
    have h1 := ((expCut_inner_tendsto_one S).sub_const 1).add_const (arakiResolventApprox S hε hεR)
    simpa only [sub_self, zero_add] using h1
  exact ge_of_tendsto hRlim (eventually_atTop.mpr ⟨N₀, hstep⟩)

theorem tendsto_arakiResolventApprox (S : RelativeCyclicSeparatingData H) :
    Tendsto
      (fun n : ℕ =>
        ENNReal.ofReal
          (arakiResolventApprox S
            (inv_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one))
            ((inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))).trans
              (le_add_of_nonneg_left (Nat.cast_nonneg n)))))
      atTop (𝓝 (arakiRelativeEntropy S)) := by
  let f : ℕ → ENNReal := fun n =>
    ENNReal.ofReal
      (arakiResolventApprox S
        (inv_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one))
        ((inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))).trans
          (le_add_of_nonneg_left (Nat.cast_nonneg n))))
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · rw [arakiRelativeEntropy, lt_iSup_iff] at ha
    obtain ⟨M, hM⟩ := ha
    have hMpos : 0 < arakiApprox S M := by
      by_contra hle
      push Not at hle
      have h0 : ENNReal.ofReal (arakiApprox S M) = 0 := ENNReal.ofReal_eq_zero.mpr hle
      rw [h0] at hM
      exact not_lt_bot hM
    have ha_fin : a ≠ ⊤ := ne_top_of_lt (hM.trans ENNReal.ofReal_lt_top)
    have ha_lt : a.toReal < arakiApprox S M := by
      have h1 := (ENNReal.toReal_lt_toReal ha_fin ENNReal.ofReal_ne_top).mpr hM
      rwa [ENNReal.toReal_ofReal hMpos.le] at h1
    let δ : ℝ := (arakiApprox S M - a.toReal) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    obtain ⟨N, hN⟩ := exists_nat_ge
      (max (Real.exp ((M : ℝ) + 3)) (max (2 * Real.exp ((M : ℝ) + 3) / δ) (2 / δ)))
    refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    have hn_ge : max (Real.exp ((M : ℝ) + 3)) (max (2 * Real.exp ((M : ℝ) + 3) / δ) (2 / δ)) ≤
        (n : ℝ) + 1 :=
      (hN.trans (Nat.cast_le.mpr hn)).trans (by linarith)
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 :=
      add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one
    have hn1_ge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    have hε_exp : ((n : ℝ) + 1)⁻¹ ≤ Real.exp (-((M : ℝ) + 3)) := by
      rw [Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) ((le_max_left _ _).trans hn_ge)
    have hε_δ : ((n : ℝ) + 1)⁻¹ * Real.exp ((M : ℝ) + 3) ≤ δ / 2 := by
      have h1 : 2 * Real.exp ((M : ℝ) + 3) / δ ≤ (n : ℝ) + 1 :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hn_ge
      rw [div_le_iff₀ hδ] at h1
      rw [inv_mul_eq_div, div_le_div_iff₀ hn1_pos zero_lt_two]
      linarith
    have hR_δ : 1 / ((n : ℝ) + 1) ≤ δ / 2 := by
      have h1 : 2 / δ ≤ (n : ℝ) + 1 :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hn_ge
      rw [div_le_iff₀ hδ] at h1
      rw [div_le_div_iff₀ hn1_pos zero_lt_two]
      linarith
    have hlb := arakiResolventApprox_lower_bound S M hδ
      (inv_pos.mpr hn1_pos) (inv_le_one_of_one_le₀ hn1_ge1) hn1_ge1 hε_exp hε_δ hR_δ
    have ha_eq : a = ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal ha_fin).symm
    have hlt_real : a.toReal < arakiApprox S M - δ := by dsimp [δ]; linarith
    have hpos_rhs : 0 < arakiApprox S M - δ := lt_of_le_of_lt ENNReal.toReal_nonneg hlt_real
    rw [ha_eq]
    exact ((ENNReal.ofReal_lt_ofReal_iff hpos_rhs).mpr hlt_real).trans_le
      (ENNReal.ofReal_le_ofReal hlb)
  · have hup : ∀ n : ℕ, f n ≤
        arakiRelativeEntropy S + ENNReal.ofReal (1 / (((n : ℝ) + 1) + 1) + ((n : ℝ) + 1)⁻¹) := by
      intro n
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 :=
        add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one
      have hn1_ge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
      exact arakiResolventApprox_upper_bound S (inv_pos.mpr hn1_pos)
        (inv_le_one_of_one_le₀ hn1_ge1) hn1_ge1
    have ht_err : Tendsto
        (fun n : ℕ => ENNReal.ofReal (1 / (((n : ℝ) + 1) + 1) + ((n : ℝ) + 1)⁻¹))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => 1 / (((n : ℝ) + 1) + 1) + ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h2 : Tendsto (fun n : ℕ => 1 / (((n : ℝ) + 1) + 1)) atTop (𝓝 0) := by
          have htop : Tendsto (fun n : ℕ => ((n : ℝ) + 1) + 1) atTop atTop :=
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
          simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp htop
        simpa only [add_zero] using h2.add h1
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp h0
    have ht_rhs : Tendsto
        (fun n : ℕ =>
          arakiRelativeEntropy S + ENNReal.ofReal (1 / (((n : ℝ) + 1) + 1) + ((n : ℝ) + 1)⁻¹))
        atTop (𝓝 (arakiRelativeEntropy S)) := by
      simpa only [add_zero] using tendsto_const_nhds.add ht_err
    have hev : ∀ᶠ n : ℕ in atTop,
        arakiRelativeEntropy S + ENNReal.ofReal (1 / (((n : ℝ) + 1) + 1) + ((n : ℝ) + 1)⁻¹) < b :=
      (tendsto_order.mp ht_rhs).2 b hb
    exact hev.mono fun n hn => (hup n).trans_lt hn

theorem arakiRelativeEntropy_mono_of_le
    (S_N S_M : RelativeCyclicSeparatingData H)
    (hNM : S_N.M ≤ S_M.M) (hphi : S_N.phi = S_M.phi) (hpsi : S_N.psi = S_M.psi) :
    arakiRelativeEntropy S_N ≤ arakiRelativeEntropy S_M := by
  refine le_of_tendsto_of_tendsto (tendsto_arakiResolventApprox S_N)
    (tendsto_arakiResolventApprox S_M) (Eventually.of_forall fun n => ?_)
  exact ENNReal.ofReal_le_ofReal
    (arakiResolventApprox_mono_of_le S_N S_M hNM hphi hpsi
      (inv_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one))
      ((inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))).trans
        (le_add_of_nonneg_left (Nat.cast_nonneg n))))

end SubalgebraMonotonicity

section NestedWedges

theorem bicommutantVN_regionAlgebra_mono (m : ℝ) (hm : 0 < m)
    {O₁ O₂ : Set MinkowskiSpace} (hO : O₁ ⊆ O₂) :
    bicommutantVN (regionAlgebra m hm O₁) ≤ bicommutantVN (regionAlgebra m hm O₂) := by
  have hsub : (regionAlgebra m hm O₁ : Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) ⊆
      (regionAlgebra m hm O₂ : Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) :=
    fun _ ha => FreeScalarLocalAlgebras.isotony m hm (Set.preimage_mono hO) ha
  exact Set.centralizer_subset (Set.centralizer_subset hsub)

theorem shiftedWedgeVN_le_of_subset (m : ℝ) (hm : 0 < m)
    {v w : MinkowskiSpace} (hvw : |v 0 - w 0| ≤ v 1 - w 1) :
    shiftedWedgeVN m hm v ≤ shiftedWedgeVN m hm w :=
  bicommutantVN_regionAlgebra_mono m hm (shiftedRindlerWedge_subset hvw)

theorem nested_shifted_wedge_arakiRelativeEntropy_mono (m : ℝ) (hm : 0 < m)
    {v w : MinkowskiSpace} (hvw : |v 0 - w 0| ≤ v 1 - w 1)
    (S_v S_w : RelativeCyclicSeparatingData (ScalarFockSpace m hm))
    (hMv : S_v.M = shiftedWedgeVN m hm v) (hMw : S_w.M = shiftedWedgeVN m hm w)
    (hphi : S_v.phi = S_w.phi) (hpsi : S_v.psi = S_w.psi) :
    arakiRelativeEntropy S_v ≤ arakiRelativeEntropy S_w :=
  arakiRelativeEntropy_mono_of_le S_v S_w
    (by rw [hMv, hMw]; exact shiftedWedgeVN_le_of_subset m hm hvw) hphi hpsi

theorem nested_poincare_wedge_arakiRelativeEntropy_mono (m : ℝ) (hm : 0 < m)
    {g₁ g₂ : PoincareCover}
    (hW : poincareActOnRegion g₁ rightRindlerWedge ⊆ poincareActOnRegion g₂ rightRindlerWedge)
    (S₁ S₂ : RelativeCyclicSeparatingData (ScalarFockSpace m hm))
    (hM₁ : S₁.M = bicommutantVN (regionAlgebra m hm (poincareActOnRegion g₁ rightRindlerWedge)))
    (hM₂ : S₂.M = bicommutantVN (regionAlgebra m hm (poincareActOnRegion g₂ rightRindlerWedge)))
    (hphi : S₁.phi = S₂.phi) (hpsi : S₁.psi = S₂.psi) :
    arakiRelativeEntropy S₁ ≤ arakiRelativeEntropy S₂ :=
  arakiRelativeEntropy_mono_of_le S₁ S₂
    (by rw [hM₁, hM₂]; exact bicommutantVN_regionAlgebra_mono m hm hW) hphi hpsi

end NestedWedges

section ConcreteWitnesses

private theorem arakiRelativeEntropy_eq_of_A_eq
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S₁ S₂ : RelativeCyclicSeparatingData H)
    (hA : S₁.A = S₂.A) (hpsi : S₁.psi = S₂.psi) :
    arakiRelativeEntropy S₁ = arakiRelativeEntropy S₂ := by
  have hK : S₁.K = S₂.K := by
    change S₁.A - S₁.A * S₁.A = S₂.A - S₂.A * S₂.A
    rw [hA]
  have hint_real (g : C(UnitInterval, ℝ)) :
      S₁.intervalCalculus (realToComplexCM g) = S₂.intervalCalculus (realToComplexCM g) := by
    let f : ℝ → ℝ := fun r => g ⟨max 0 (min 1 r), le_max_left _ _,
      max_le zero_le_one (min_le_left _ _)⟩
    have hgf (r : UnitInterval) : g r = f r.val := by
      dsimp only [f]
      congr 1
      ext
      simp [min_eq_right r.property.2, max_eq_right r.property.1]
    rw [intervalCalculus_real_eq_cfc S₁ g f hgf, intervalCalculus_real_eq_cfc S₂ g f hgf, hA]
  have hint (g : C(UnitInterval, ℂ)) : S₁.intervalCalculus g = S₂.intervalCalculus g := by
    let gre : C(UnitInterval, ℝ) := ⟨fun r => (g r).re, Complex.continuous_re.comp g.continuous⟩
    let gim : C(UnitInterval, ℝ) := ⟨fun r => (g r).im, Complex.continuous_im.comp g.continuous⟩
    have hsplit : g = realToComplexCM gre + Complex.I • realToComplexCM gim := by
      ext r
      change g r = ((g r).re : ℂ) + Complex.I * ((g r).im : ℂ)
      rw [mul_comm, Complex.re_add_im]
    rw [hsplit, map_add, map_smul, map_add, map_smul, hint_real gre, hint_real gim]
  have hcalc (f : BoundedContinuousFunction ℝ ℂ) : S₁.D.calculus f = S₂.D.calculus f := by
    apply S₁.ext_of_mul_K
    change S₁.logCalculusOp f * S₁.K = S₂.logCalculusOp f * S₁.K
    rw [S₁.logCalculusOp_mul_K, hK, S₂.logCalculusOp_mul_K]
    exact hint (weightedPullback f)
  unfold arakiRelativeEntropy
  refine iSup_congr fun M => congrArg ENNReal.ofReal ?_
  unfold arakiApprox
  rw [hcalc (arakiCutoff M), hpsi]

private theorem shiftedWedgeWeylRelativeData_M (m : ℝ) (hm : 0 < m) (v : MinkowskiSpace)
    (f : SchwartzSpace4)
    (hfWv : Function.support (f : PauliJordan.Position → ℝ) ⊆
      WithLp.ofLp ⁻¹' shiftedRindlerWedge v) :
    (shiftedWedgeWeylRelativeData m hm v f hfWv).M = shiftedWedgeVN m hm v := rfl

private theorem shiftedWedgeWeylRelativeData_phi (m : ℝ) (hm : 0 < m) (v : MinkowskiSpace)
    (f : SchwartzSpace4)
    (hfWv : Function.support (f : PauliJordan.Position → ℝ) ⊆
      WithLp.ofLp ⁻¹' shiftedRindlerWedge v) :
    (shiftedWedgeWeylRelativeData m hm v f hfWv).phi = vacuum (OneParticleSpace m hm) := rfl

private theorem shiftedWedgeWeylRelativeData_psi (m : ℝ) (hm : 0 < m) (v : MinkowskiSpace)
    (f : SchwartzSpace4)
    (hfWv : Function.support (f : PauliJordan.Position → ℝ) ⊆
      WithLp.ofLp ⁻¹' shiftedRindlerWedge v) :
    (shiftedWedgeWeylRelativeData m hm v f hfWv).psi = wedgeWeylState m hm f := rfl

private theorem wedgeWeylRelativeData_M (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (hfW : Function.support (f : PauliJordan.Position → ℝ) ⊆ WithLp.ofLp ⁻¹' rightRindlerWedge) :
    (wedgeWeylRelativeData m hm f hfW).M = wedgeVN m hm := rfl

private theorem wedgeWeylRelativeData_phi (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (hfW : Function.support (f : PauliJordan.Position → ℝ) ⊆ WithLp.ofLp ⁻¹' rightRindlerWedge) :
    (wedgeWeylRelativeData m hm f hfW).phi = vacuum (OneParticleSpace m hm) := rfl

private theorem wedgeWeylRelativeData_psi (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (hfW : Function.support (f : PauliJordan.Position → ℝ) ⊆ WithLp.ofLp ⁻¹' rightRindlerWedge) :
    (wedgeWeylRelativeData m hm f hfW).psi = wedgeWeylState m hm f := rfl

theorem nested_wedge_proper_inclusion_strict_mono_witness :
    ∃ (S_v S_w : RelativeCyclicSeparatingData (ScalarFockSpace 1 one_pos)),
      S_v.M = shiftedWedgeVN 1 one_pos ![0, 1, 0, 0] ∧
      S_w.M = shiftedWedgeVN 1 one_pos 0 ∧
      S_v.M ≤ S_w.M ∧
      S_v.M ≠ S_w.M ∧
      S_v.phi = S_w.phi ∧
      S_v.psi = S_w.psi ∧
      S_v.A ≤ S_w.A ∧
      S_v.A ≠ S_w.A ∧
      0 < arakiRelativeEntropy S_v ∧
      arakiRelativeEntropy S_v < arakiRelativeEntropy S_w ∧
      arakiRelativeEntropy S_w < ⊤ := by
  obtain ⟨f, hfW1, hfW0, hfne, _, hfin0, hstrict, _⟩ :=
    wedge_coherent_araki_nonzero_finite_witness
  let S_v := shiftedWedgeWeylRelativeData 1 one_pos ![0, 1, 0, 0] f hfW1
  let S_w := wedgeWeylRelativeData 1 one_pos f hfW0
  have hSv_M : S_v.M = shiftedWedgeVN 1 one_pos ![0, 1, 0, 0] :=
    shiftedWedgeWeylRelativeData_M 1 one_pos ![0, 1, 0, 0] f hfW1
  have hSw_M : S_w.M = shiftedWedgeVN 1 one_pos 0 := by
    rw [wedgeWeylRelativeData_M, shiftedWedgeVN, shiftedRindlerWedge_zero, wedgeVN]
  have hphi_eq : S_v.phi = S_w.phi :=
    (shiftedWedgeWeylRelativeData_phi 1 one_pos ![0, 1, 0, 0] f hfW1).trans
      (wedgeWeylRelativeData_phi 1 one_pos f hfW0).symm
  have hpsi_eq : S_v.psi = S_w.psi :=
    (shiftedWedgeWeylRelativeData_psi 1 one_pos ![0, 1, 0, 0] f hfW1).trans
      (wedgeWeylRelativeData_psi 1 one_pos f hfW0).symm
  have hvw : |(![0, 1, 0, 0] : MinkowskiSpace) 0 - (0 : MinkowskiSpace) 0| ≤
      (![0, 1, 0, 0] : MinkowskiSpace) 1 - (0 : MinkowskiSpace) 1 := by
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hMle : S_v.M ≤ S_w.M := by
    rw [hSv_M, hSw_M]
    exact shiftedWedgeVN_le_of_subset 1 one_pos hvw
  have hAle : S_v.A ≤ S_w.A := relativeData_A_le_of_le S_v S_w hMle hphi_eq hpsi_eq
  have hpos_v : 0 < arakiRelativeEntropy S_v := by
    have hpull := arakiRelativeEntropy_shiftedWedge_eq_pullback 1 one_pos ![0, 1, 0, 0] f hfW1
    rw [pos_iff_ne_zero, hpull]
    intro hz
    have hzero := (wedge_coherent_arakiRelativeEntropy 1 one_pos _ _).2.2.2.2.1.mp hz
    rw [← poincareOneParticle_restriction] at hzero
    apply hfne
    exact (poincareOneParticle 1 one_pos _).injective (hzero.trans (map_zero _).symm)
  have hMne : S_v.M ≠ S_w.M := by
    intro hMeq
    exact hstrict.ne (arakiRelativeEntropy_eq_of_same_data hMeq hphi_eq hpsi_eq)
  have hAne : S_v.A ≠ S_w.A := by
    intro hAeq
    exact hstrict.ne (arakiRelativeEntropy_eq_of_A_eq S_v S_w hAeq hpsi_eq)
  exact ⟨S_v, S_w, hSv_M, hSw_M, hMle, hMne, hphi_eq, hpsi_eq, hAle, hAne, hpos_v, hstrict, hfin0⟩

private def transCover (v : MinkowskiSpace) : PoincareCover := (v, 1)

private theorem trans_testFn_apply (v : MinkowskiSpace) (f : SchwartzSpace4)
    (x : PauliJordan.Position) :
    poincareActTestFn (transCover v) f x = f (x - WithLp.toLp 2 v) := by
  rw [poincareActTestFn_eq_inverse]
  congr 1
  apply WithLp.ofLp_injective 2
  change ((sl2c_to_lorentz (1 : SL2C))⁻¹).val.mulVec (WithLp.ofLp x - v) = WithLp.ofLp x - v
  rw [map_one, inv_one, RestrictedLorentzGroup.one_val, Matrix.one_mulVec]

private def commutantWeylRelativeData (v : MinkowskiSpace) (f' : SchwartzSpace4)
    (hu_comm : wedgeWeylUnitary 1 one_pos f' ∈ (shiftedWedgeVN 1 one_pos v).commutant) :
    RelativeCyclicSeparatingData (ScalarFockSpace 1 one_pos) :=
  let u : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos := wedgeWeylUnitary 1 one_pos f'
  let uStar : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos := star u
  let huL : uStar * u = 1 := wedgeWeylUnitary_star_mul 1 one_pos f'
  let huR : u * uStar = 1 := wedgeWeylUnitary_mul_star 1 one_pos f'
  let vac : ScalarFockSpace 1 one_pos := vacuum (OneParticleSpace 1 one_pos)
  let S_vac0 : RelativeCyclicSeparatingData (ScalarFockSpace 1 one_pos) :=
    conjRelativeData (poincareFockEquiv 1 one_pos (transCover v))
      (RelativeCyclicSeparatingData.ofCyclicSeparating
        { M := wedgeVN 1 one_pos
          xi := vac
          norm_xi := vacuum_norm _
          cyclic := wedge_vacuum_cyclic 1 one_pos
          separating := wedge_vacuum_separating 1 one_pos })
  have hSvac_M : S_vac0.M = shiftedWedgeVN 1 one_pos v := (shiftedWedgeVN_eq_conj 1 one_pos v).symm
  have hSvac_phi : S_vac0.phi = vac := secondQuantization_vacuum _ _
  have hvac_cyc : Dense {h : ScalarFockSpace 1 one_pos |
      ∃ b : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos,
        b ∈ shiftedWedgeVN 1 one_pos v ∧ b vac = h} := by
    rw [← hSvac_M, ← hSvac_phi]
    exact S_vac0.cyclic_phi
  have hvac_sep : ∀ b : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos,
      b ∈ shiftedWedgeVN 1 one_pos v → b vac = 0 → b = 0 := by
    rw [← hSvac_M, ← hSvac_phi]
    exact S_vac0.separating_phi
  { M := shiftedWedgeVN 1 one_pos v
    phi := vac
    psi := wedgeWeylState 1 one_pos f'
    norm_phi := vacuum_norm _
    norm_psi := wedgeWeylState_norm 1 one_pos f'
    cyclic_phi := hvac_cyc
    separating_phi := hvac_sep
    cyclic_psi := by
      let U_equiv : ScalarFockSpace 1 one_pos ≃ₗᵢ[ℂ] ScalarFockSpace 1 one_pos :=
        { toFun := u
          invFun := uStar
          map_add' := map_add u
          map_smul' := map_smul u
          left_inv := fun x => by change (uStar * u) x = x; rw [huL]; rfl
          right_inv := fun x => by change (u * uStar) x = x; rw [huR]; rfl
          norm_map' := fun x =>
            segalUnitaryGroup_norm (massShellRestriction 1 one_pos f') 1 x }
      have hset : {h : ScalarFockSpace 1 one_pos |
          ∃ b : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos,
            b ∈ shiftedWedgeVN 1 one_pos v ∧ b (wedgeWeylState 1 one_pos f') = h} =
          U_equiv '' {h : ScalarFockSpace 1 one_pos |
            ∃ b : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos,
              b ∈ shiftedWedgeVN 1 one_pos v ∧ b vac = h} := by
        ext h
        constructor
        · rintro ⟨b, hb, rfl⟩
          refine ⟨b vac, ⟨b, hb, rfl⟩, ?_⟩
          have hcomm := (VonNeumannAlgebra.mem_commutant_iff.mp hu_comm) b hb
          exact (congrArg (fun T : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos =>
            T vac) hcomm).symm
        · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
          refine ⟨b, hb, ?_⟩
          have hcomm := (VonNeumannAlgebra.mem_commutant_iff.mp hu_comm) b hb
          exact congrArg (fun T : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos =>
            T vac) hcomm
      rw [hset]
      exact U_equiv.surjective.denseRange.dense_image U_equiv.continuous hvac_cyc
    separating_psi := by
      intro b hb h0
      have hcomm := (VonNeumannAlgebra.mem_commutant_iff.mp hu_comm) b hb
      have h1 : u (b vac) = 0 := by
        have := (congrArg (fun T : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos =>
          T vac) hcomm).symm
        exact this.trans h0
      have h2 : b vac = 0 := by
        have := congrArg uStar h1
        rw [map_zero] at this
        change (uStar * u) (b vac) = 0 at this
        rwa [huL] at this
      exact hvac_sep b hb h2 }

private theorem commutantWeylRelativeData_M (v : MinkowskiSpace) (f' : SchwartzSpace4)
    (hu_comm : wedgeWeylUnitary 1 one_pos f' ∈ (shiftedWedgeVN 1 one_pos v).commutant) :
    (commutantWeylRelativeData v f' hu_comm).M = shiftedWedgeVN 1 one_pos v := rfl

private theorem commutantWeylRelativeData_phi (v : MinkowskiSpace) (f' : SchwartzSpace4)
    (hu_comm : wedgeWeylUnitary 1 one_pos f' ∈ (shiftedWedgeVN 1 one_pos v).commutant) :
    (commutantWeylRelativeData v f' hu_comm).phi = vacuum (OneParticleSpace 1 one_pos) := rfl

private theorem commutantWeylRelativeData_psi (v : MinkowskiSpace) (f' : SchwartzSpace4)
    (hu_comm : wedgeWeylUnitary 1 one_pos f' ∈ (shiftedWedgeVN 1 one_pos v).commutant) :
    (commutantWeylRelativeData v f' hu_comm).psi = wedgeWeylState 1 one_pos f' := rfl

theorem collar_excitation_nested_wedge_witness :
    ∃ (a : ℝ) (f : SchwartzSpace4)
      (S_v S_w : RelativeCyclicSeparatingData (ScalarFockSpace 1 one_pos)),
      0 < a ∧
      Function.support (f : PauliJordan.Position → ℝ) ⊆ WithLp.ofLp ⁻¹' rightRindlerWedge ∧
      Disjoint (Function.support (f : PauliJordan.Position → ℝ))
        (WithLp.ofLp ⁻¹' shiftedRindlerWedge ![0, a, 0, 0]) ∧
      S_v.M = shiftedWedgeVN 1 one_pos ![0, a, 0, 0] ∧
      S_w.M = wedgeVN 1 one_pos ∧
      S_v.M ≤ S_w.M ∧
      S_v.M ≠ S_w.M ∧
      S_v.A ≤ S_w.A ∧
      S_v.A ≠ S_w.A ∧
      S_v.phi = vacuum (OneParticleSpace 1 one_pos) ∧
      S_w.phi = vacuum (OneParticleSpace 1 one_pos) ∧
      S_v.psi = wedgeWeylState 1 one_pos f ∧
      S_w.psi = wedgeWeylState 1 one_pos f ∧
      arakiRelativeEntropy S_v = 0 ∧
      0 < arakiRelativeEntropy S_w ∧
      arakiRelativeEntropy S_w < ⊤ := by
  obtain ⟨f, _, hsf, -, -, -, -, him, -⟩ :=
    PhysProof.FreeScalarTimelikeNoncommutation.exists_disjoint_timelike_noncommuting 1 one_pos
  obtain ⟨Rf, hRf⟩ := hsf.isCompact.isBounded.subset_closedBall (0 : PauliJordan.Position)
  let R : ℝ := max Rf 0 + 2
  have hRpos : 0 < R := by dsimp [R]; positivity
  let a : ℝ := 6 * R
  have ha_pos : 0 < a := by dsimp [a]; linarith
  let shift : MinkowskiSpace := ![0, 3 * R, 0, 0]
  let v : MinkowskiSpace := ![0, a, 0, 0]
  let f' : SchwartzSpace4 := poincareActTestFn (transCover shift) f
  have hcoord_supp : ∀ x ∈ Function.support (f' : PauliJordan.Position → ℝ),
      |x 0| ≤ R ∧ |x 1 - 3 * R| ≤ R := by
    intro x hx
    rw [Function.mem_support, trans_testFn_apply] at hx
    have hball := hRf (subset_tsupport _ hx)
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    have hc (j : Fin 4) : |(x - WithLp.toLp 2 shift) j| ≤ R := by
      have h1 := (PiLp.norm_apply_le (p := (2 : ENNReal)) (x - WithLp.toLp 2 shift) j).trans hball
      simpa only [Real.norm_eq_abs] using h1.trans (by dsimp [R]; linarith [le_max_left Rf 0])
    refine ⟨?_, ?_⟩
    · have h0 := hc 0
      change |x 0 - shift 0| ≤ R at h0
      simpa [shift] using h0
    · have h1 := hc 1
      change |x 1 - shift 1| ≤ R at h1
      simpa [shift] using h1
  have hfW0 : Function.support (f' : PauliJordan.Position → ℝ) ⊆
      WithLp.ofLp ⁻¹' rightRindlerWedge := by
    intro x hx
    obtain ⟨h0, h1⟩ := hcoord_supp x hx
    change |x 0| < x 1
    linarith [(abs_le.mp h1).1]
  have hdisj : Disjoint (Function.support (f' : PauliJordan.Position → ℝ))
      (WithLp.ofLp ⁻¹' shiftedRindlerWedge v) := by
    rw [Set.disjoint_left]
    intro x hxf hxv
    obtain ⟨_, h1⟩ := hcoord_supp x hxf
    have hxv' : |x 0 - 0| < x 1 - a := hxv
    have hle := (abs_le.mp h1).2
    dsimp [a] at hxv'
    linarith [abs_nonneg (x 0 - 0)]
  let shiftedLeft : Set MinkowskiSpace := {x | |x 0| < a - x 1}
  have hfLeft : Function.support (f' : PauliJordan.Position → ℝ) ⊆
      WithLp.ofLp ⁻¹' shiftedLeft := by
    intro x hx
    obtain ⟨h0, h1⟩ := hcoord_supp x hx
    change |x 0| < a - x 1
    have hle := (abs_le.mp h1).2
    dsimp [a]
    linarith
  have hleft_causal : shiftedLeft ⊆ causalComplement (shiftedRindlerWedge v) := by
    intro y hy x hx
    have hy' : |y 0| < a - y 1 := hy
    have hx' : |x 0 - 0| < x 1 - a := hx
    rw [sub_zero] at hx'
    have h1 : |y 0 - x 0| < x 1 - y 1 := by
      have htri : |y 0 - x 0| ≤ |y 0| + |x 0| := abs_sub (y 0) (x 0)
      linarith
    have hsq : (y 0 - x 0) ^ 2 < (y 1 - x 1) ^ 2 := by
      have hneg : -(y 1 - x 1) = x 1 - y 1 := by ring
      have hlt : |y 0 - x 0| ^ 2 < (x 1 - y 1) ^ 2 :=
        sq_lt_sq' (by linarith [abs_nonneg (y 0 - x 0)]) h1
      rw [sq_abs] at hlt
      nlinarith [hneg]
    change 0 < lorentzInner (y - x) (y - x)
    rw [lorentzInner_apply]
    simp only [Pi.sub_apply]
    nlinarith [sq_nonneg (y 2 - x 2), sq_nonneg (y 3 - x 3)]
  let u : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos := wedgeWeylUnitary 1 one_pos f'
  let uStar : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos := star u
  have huL : uStar * u = 1 := wedgeWeylUnitary_star_mul 1 one_pos f'
  have hu_comm : u ∈ (shiftedWedgeVN 1 one_pos v).commutant := by
    change u ∈ ((bicommutantVN (regionAlgebra 1 one_pos (shiftedRindlerWedge v))).commutant : Set _)
    rw [bicommutantVN_commutant]
    intro b hb
    have hu_mem : u ∈ regionAlgebra 1 one_pos shiftedLeft :=
      FreeScalarLocalAlgebras.generator_mem 1 one_pos (WithLp.ofLp ⁻¹' shiftedLeft) f' hfLeft 1
    have hloc := FreeScalarVacuumAlgebraNet.locality 1 one_pos (shiftedRindlerWedge v) shiftedLeft
      hleft_causal ⟨b, hb⟩ ⟨u, hu_mem⟩
    exact congrArg Subtype.val hloc.eq
  let vac : ScalarFockSpace 1 one_pos := vacuum (OneParticleSpace 1 one_pos)
  let S_v : RelativeCyclicSeparatingData (ScalarFockSpace 1 one_pos) :=
    commutantWeylRelativeData v f' hu_comm
  let S_w : RelativeCyclicSeparatingData (ScalarFockSpace 1 one_pos) :=
    wedgeWeylRelativeData 1 one_pos f' hfW0
  have hSv0 : arakiRelativeEntropy S_v = 0 := by
    rw [arakiRelativeEntropy_eq_zero_iff]
    intro b hb
    have hcomm := (VonNeumannAlgebra.mem_commutant_iff.mp hu_comm) b hb
    change inner ℂ (u vac) (b (u vac)) = inner ℂ vac (b vac)
    have hbu : b (u vac) = u (b vac) :=
      congrArg (fun T : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos =>
        T vac) hcomm
    rw [hbu, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
    change inner ℂ vac ((uStar * u) (b vac)) = _
    rw [huL]
    rfl
  have hfne : massShellRestriction 1 one_pos f' ≠ 0 := by
    dsimp only [f']
    rw [← poincareOneParticle_restriction]
    intro h0
    have hf0 : massShellRestriction 1 one_pos f = 0 := by
      apply (poincareOneParticle 1 one_pos (transCover shift)).injective
      simpa only [map_zero] using h0
    rw [hf0, inner_zero_left, Complex.zero_im] at him
    exact lt_irrefl 0 him
  obtain ⟨_, _, _, hfin_w, hzero_w, _⟩ := wedge_coherent_arakiRelativeEntropy 1 one_pos f' hfW0
  have hpos_w : 0 < arakiRelativeEntropy S_w := by
    rw [pos_iff_ne_zero]
    intro hz
    exact hfne (hzero_w.mp hz)
  have hSv_M : S_v.M = shiftedWedgeVN 1 one_pos v := commutantWeylRelativeData_M v f' hu_comm
  have hSv_phi : S_v.phi = vacuum (OneParticleSpace 1 one_pos) :=
    commutantWeylRelativeData_phi v f' hu_comm
  have hSv_psi : S_v.psi = wedgeWeylState 1 one_pos f' :=
    commutantWeylRelativeData_psi v f' hu_comm
  have hSw_M : S_w.M = wedgeVN 1 one_pos := wedgeWeylRelativeData_M 1 one_pos f' hfW0
  have hSw_phi : S_w.phi = vacuum (OneParticleSpace 1 one_pos) :=
    wedgeWeylRelativeData_phi 1 one_pos f' hfW0
  have hSw_psi : S_w.psi = wedgeWeylState 1 one_pos f' :=
    wedgeWeylRelativeData_psi 1 one_pos f' hfW0
  have hphi_eq : S_v.phi = S_w.phi := hSv_phi.trans hSw_phi.symm
  have hpsi_eq : S_v.psi = S_w.psi := hSv_psi.trans hSw_psi.symm
  have hMle : S_v.M ≤ S_w.M := by
    have h0 : wedgeVN 1 one_pos = shiftedWedgeVN 1 one_pos 0 := by
      rw [shiftedWedgeVN, shiftedRindlerWedge_zero, wedgeVN]
    rw [hSv_M, hSw_M, h0]
    exact shiftedWedgeVN_le_of_subset 1 one_pos (v := v) (w := 0) (by simp [v, ha_pos.le])
  have hAle : S_v.A ≤ S_w.A := relativeData_A_le_of_le S_v S_w hMle hphi_eq hpsi_eq
  have hlt : arakiRelativeEntropy S_v < arakiRelativeEntropy S_w := by
    rwa [hSv0]
  have hMne : S_v.M ≠ S_w.M := by
    intro hMeq
    exact hlt.ne (arakiRelativeEntropy_eq_of_same_data hMeq hphi_eq hpsi_eq)
  have hAne : S_v.A ≠ S_w.A := by
    intro hAeq
    exact hlt.ne (arakiRelativeEntropy_eq_of_A_eq S_v S_w hAeq hpsi_eq)
  exact ⟨a, f', S_v, S_w, ha_pos, hfW0, hdisj, hSv_M, hSw_M, hMle, hMne, hAle, hAne,
    hSv_phi, hSw_phi, hSv_psi, hSw_psi, hSv0, hpos_w, hfin_w⟩

end ConcreteWitnesses

assert_pure_kernel arakiResolventKernel
assert_pure_kernel arakiResolventKernel_eq_integral
assert_pure_kernel arakiResolventApprox
assert_pure_kernel relativeData_graph_le_of_le
assert_pure_kernel relativeData_A_le_of_le
assert_pure_kernel arakiResolventApprox_mono_of_le
assert_pure_kernel tendsto_arakiResolventApprox
assert_pure_kernel arakiRelativeEntropy_mono_of_le
assert_pure_kernel bicommutantVN_regionAlgebra_mono
assert_pure_kernel shiftedWedgeVN_le_of_subset
assert_pure_kernel nested_shifted_wedge_arakiRelativeEntropy_mono
assert_pure_kernel nested_poincare_wedge_arakiRelativeEntropy_mono
assert_pure_kernel nested_wedge_proper_inclusion_strict_mono_witness
assert_pure_kernel collar_excitation_nested_wedge_witness

assert_statement_coupled arakiResolventKernel_eq_integral
  [arakiResolventKernel]
assert_statement_coupled relativeData_graph_le_of_le
  [RelativeCyclicSeparatingData, RelativeCyclicSeparatingData.graph]
assert_statement_coupled relativeData_A_le_of_le
  [RelativeCyclicSeparatingData, RelativeCyclicSeparatingData.A]
assert_statement_coupled arakiResolventApprox_mono_of_le
  [arakiResolventApprox, RelativeCyclicSeparatingData]
assert_statement_coupled tendsto_arakiResolventApprox
  [arakiResolventApprox, arakiRelativeEntropy]
assert_statement_coupled arakiRelativeEntropy_mono_of_le
  [arakiRelativeEntropy, RelativeCyclicSeparatingData]
assert_statement_coupled bicommutantVN_regionAlgebra_mono
  [bicommutantVN, regionAlgebra]
assert_statement_coupled shiftedWedgeVN_le_of_subset
  [shiftedWedgeVN]
assert_statement_coupled nested_shifted_wedge_arakiRelativeEntropy_mono
  [arakiRelativeEntropy, shiftedWedgeVN]
assert_statement_coupled nested_poincare_wedge_arakiRelativeEntropy_mono
  [arakiRelativeEntropy, bicommutantVN, regionAlgebra, poincareActOnRegion, rightRindlerWedge]
assert_statement_coupled nested_wedge_proper_inclusion_strict_mono_witness
  [arakiRelativeEntropy, shiftedWedgeVN, RelativeCyclicSeparatingData.A]
assert_statement_coupled collar_excitation_nested_wedge_witness
  [arakiRelativeEntropy, shiftedWedgeVN, wedgeVN, wedgeWeylState, shiftedRindlerWedge,
    rightRindlerWedge]

end

end PhysProof.Physics.QFT.FreeField.RelativeEntropyMonotonicity
