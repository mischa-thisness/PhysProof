import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Util.AssertNoSorry
import PhysProof.Analysis.ModularTheory.StoneBridge
import PhysProof.Physics.QFT.FreeField.BisognanoWichmannFreeScalar

/-! KMS Modular Flow Uniqueness — Uniqueness of β > 0 KMS unitary groups for StandardModularData and the 4D m > 0 free-scalar wedge boost; requires vector invariance, group law, and (without bounded spectrum/strip) algebra invariance. -/

namespace PhysProof.Analysis.ModularTheory.KMSModularFlowUniqueness

open Filter MeasureTheory Set Topology
open PhysProof.BoseFockSpace PhysProof.FockAntiunitary PhysProof.FreeScalarLocalAlgebras
open PhysProof.FreeScalarVacuumAlgebraNet
open PhysProof.ModularTheory.BoundedRecovery
open PhysProof.Analysis.ModularTheory.FiniteGNSBridge
open PhysProof.Analysis.ModularTheory.BorelSpectralBridge
open PhysProof.Physics.QFT.FreeField.BisognanoWichmannFreeScalar
open scoped BigOperators Matrix ComplexConjugate NNReal

noncomputable section

section Definitions

def SatisfiesKMSStrip {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (xi : H)
    (U : ℝ → UnitaryOp H) (β : ℝ) : Prop :=
  ∀ {a b : H →L[ℂ] H}, a ∈ M → b ∈ M →
    ∃ F : ℂ → ℂ,
      ContinuousOn F {z : ℂ | 0 ≤ z.im ∧ z.im ≤ β} ∧
      (∀ z : ℂ, 0 < z.im → z.im < β → DifferentiableAt ℂ F z) ∧
      (∀ s : ℝ, F (s : ℂ) =
        inner ℂ xi ((a * ((U s).toClm * b * (U (-s)).toClm)) xi)) ∧
      (∀ s : ℝ, F ((s : ℂ) + (β : ℂ) * Complex.I) =
        inner ℂ xi ((((U s).toClm * b * (U (-s)).toClm) * a) xi))

def SatisfiesBoundedKMSStrip {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (xi : H)
    (U : ℝ → UnitaryOp H) (β : ℝ) : Prop :=
  ∀ {a b : H →L[ℂ] H}, a ∈ M → b ∈ M →
    ∃ F : ℂ → ℂ,
      ContinuousOn F {z : ℂ | 0 ≤ z.im ∧ z.im ≤ β} ∧
      (∀ z : ℂ, 0 < z.im → z.im < β → DifferentiableAt ℂ F z) ∧
      (∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ β → ‖F z‖ ≤ C) ∧
      (∀ s : ℝ, F (s : ℂ) =
        inner ℂ xi ((a * ((U s).toClm * b * (U (-s)).toClm)) xi)) ∧
      (∀ s : ℝ, F ((s : ℂ) + (β : ℂ) * Complex.I) =
        inner ℂ xi ((((U s).toClm * b * (U (-s)).toClm) * a) xi))

theorem SatisfiesBoundedKMSStrip.toKMSStrip {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H} {xi : H}
    {U : ℝ → UnitaryOp H} {β : ℝ} (h : SatisfiesBoundedKMSStrip M xi U β) :
    SatisfiesKMSStrip M xi U β := by
  intro a b ha hb
  obtain ⟨F, hcont, hdiff, _, hbot, htop⟩ := h ha hb
  exact ⟨F, hcont, hdiff, hbot, htop⟩

def scaledModularGroup {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : StandardModularData H) (β : ℝ) :
    StronglyContUnitaryGroup H where
  U s := S.D.unitaryOp (-s / β)
  map_zero := by
    apply UnitaryOp.ext'
    change S.D.unitary (-(0 : ℝ) / β) = 1
    simp
  map_add s t := by
    change S.D.unitary (-(s + t) / β) = S.D.unitary (-s / β) * S.D.unitary (-t / β)
    rw [show -(s + t) / β = -s / β + -t / β by ring, S.D.unitary_add]
  strong_continuity x :=
    (S.D.continuous_unitary_apply x).comp (continuous_neg.div_const β)

def tracialTwoLevelModularData : StandardModularData (HS (Fin 2)) :=
  finiteModularData (n := Fin 2) ![1 / 2, 1 / 2] (by intro i; fin_cases i <;> norm_num)
    (by rw [Fin.sum_univ_two]; norm_num)

end Definitions

section PrivateHelpers

private def unitIntervalComplex : Set ℂ :=
  Complex.ofReal '' Icc (0 : ℝ) 1

private theorem isCompact_unitIntervalComplex : IsCompact unitIntervalComplex :=
  isCompact_Icc.image Complex.continuous_ofReal

private theorem modularResolvent_zero_apply (u : ℝ) :
    modularResolvent 0 u = (((1 + Real.exp u)⁻¹ : ℝ) : ℂ) := by
  change (((Real.exp 0 + Real.exp u)⁻¹ : ℝ) : ℂ) = _
  rw [Real.exp_zero]

private theorem modularResolvent_zero_mem (u : ℝ) :
    modularResolvent 0 u ∈ unitIntervalComplex := by
  refine ⟨(1 + Real.exp u)⁻¹, ⟨by positivity, ?_⟩, (modularResolvent_zero_apply u).symm⟩
  exact inv_le_one_of_one_le₀ (by linarith [Real.exp_pos u])

private theorem halfResolvent_mem (u : ℝ) :
    halfResolvent u ∈ unitIntervalComplex := by
  refine ⟨(Real.exp (u / 2) + 1)⁻¹, ⟨by positivity, ?_⟩, rfl⟩
  exact inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (u / 2)])

private def pullbackBCF {K : Set ℂ} [CompactSpace K] (ψ : BoundedContinuousFunction ℝ ℂ)
    (hψ : ∀ u : ℝ, ψ u ∈ K) :
    C(K, ℂ) →⋆ₐ[ℂ] BoundedContinuousFunction ℝ ℂ where
  toFun φ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun u => φ ⟨ψ u, hψ u⟩)
    (φ.continuous.comp (ψ.continuous.subtype_mk hψ))
    ‖φ‖ (fun u => ContinuousMap.norm_coe_le_norm φ ⟨ψ u, hψ u⟩)
  map_one' := by ext u; rfl
  map_mul' φ₁ φ₂ := by ext u; rfl
  map_zero' := by ext u; rfl
  map_add' φ₁ φ₂ := by ext u; rfl
  commutes' c := by ext u; rfl
  map_star' φ := by ext u; rfl

private theorem norm_pullbackBCF_le {K : Set ℂ} [CompactSpace K]
    (ψ : BoundedContinuousFunction ℝ ℂ) (hψ : ∀ u : ℝ, ψ u ∈ K) (φ : C(K, ℂ)) :
    ‖pullbackBCF ψ hψ φ‖ ≤ ‖φ‖ := by
  refine (BoundedContinuousFunction.norm_le (norm_nonneg φ)).mpr fun u => ?_
  exact ContinuousMap.norm_coe_le_norm φ ⟨ψ u, hψ u⟩

private theorem continuous_pullbackBCF {K : Set ℂ} [CompactSpace K]
    (ψ : BoundedContinuousFunction ℝ ℂ) (hψ : ∀ u : ℝ, ψ u ∈ K) :
    Continuous (pullbackBCF ψ hψ) := by
  have hlip : LipschitzWith 1 (pullbackBCF ψ hψ) := by
    refine LipschitzWith.of_dist_le_mul fun φ₁ φ₂ => ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
    exact norm_pullbackBCF_le ψ hψ (φ₁ - φ₂)
  exact hlip.continuous

private theorem pullbackBCF_X {K : Set ℂ} [CompactSpace K] (ψ : BoundedContinuousFunction ℝ ℂ)
    (hψ : ∀ u : ℝ, ψ u ∈ K) :
    pullbackBCF ψ hψ (Polynomial.toContinuousMapOnAlgHom K Polynomial.X) = ψ := by
  ext u
  simp [pullbackBCF]

private def compactPullbackOnUnitInterval (c : ℝ) (hc : 0 < c)
    (g : BoundedContinuousFunction ℝ ℂ) (hg : HasCompactSupport (g : ℝ → ℂ)) :
    C(unitIntervalComplex, ℂ) := by
  refine ⟨fun z => if 0 < z.1.re ∧ z.1.re < 1 then
      g (c * Real.log ((1 - z.1.re) / z.1.re)) else 0, ?_⟩
  obtain ⟨R, hRpos, hRg⟩ := hg.isCompact.isBounded.exists_pos_norm_le
  have hzero_of_gt : ∀ u : ℝ, R < |u| → g u = 0 := by
    intro u hu
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hle : |u| ≤ R := by simpa only [Real.norm_eq_abs] using hRg u hmem
    linarith
  rw [continuous_iff_continuousAt]
  intro z
  rcases z.2 with ⟨r, hr, hzr⟩
  have hre_z : z.1.re = r := by rw [← hzr]; exact Complex.ofReal_re r
  by_cases h0 : r = 0
  · let δ : ℝ := (1 + Real.exp (R / c))⁻¹
    have hδpos : 0 < δ := by positivity
    have hopen : IsOpen {w : unitIntervalComplex | w.1.re < δ} :=
      isOpen_lt (Complex.continuous_re.comp continuous_subtype_val) continuous_const
    have hzmem : z ∈ {w : unitIntervalComplex | w.1.re < δ} := by
      change z.1.re < δ; rw [hre_z, h0]; exact hδpos
    have hev : (fun w : unitIntervalComplex =>
        if 0 < w.1.re ∧ w.1.re < 1 then g (c * Real.log ((1 - w.1.re) / w.1.re)) else 0) =ᶠ[𝓝 z]
        0 := by
      filter_upwards [hopen.mem_nhds hzmem] with w hw
      change (if 0 < w.1.re ∧ w.1.re < 1 then
        g (c * Real.log ((1 - w.1.re) / w.1.re)) else 0) = 0
      split_ifs with hwr
      · apply hzero_of_gt
        have hwlt : w.1.re < (1 + Real.exp (R / c))⁻¹ := hw
        have h1 : 1 + Real.exp (R / c) < (w.1.re)⁻¹ := by
          have h := (inv_lt_inv₀ (by positivity : 0 < (1 + Real.exp (R / c))⁻¹) hwr.1).mpr hwlt
          rwa [inv_inv] at h
        have h2 : Real.exp (R / c) < (1 - w.1.re) / w.1.re := by
          have : (1 - w.1.re) / w.1.re = (w.1.re)⁻¹ - 1 := by field_simp [hwr.1.ne']
          linarith
        have hlog : R / c < Real.log ((1 - w.1.re) / w.1.re) := by
          have := Real.log_lt_log (Real.exp_pos _) h2
          rwa [Real.log_exp] at this
        have hmul : R < c * Real.log ((1 - w.1.re) / w.1.re) := by
          have := mul_lt_mul_of_pos_left hlog hc
          rwa [mul_div_cancel₀ _ hc.ne'] at this
        exact hmul.trans_le (le_abs_self _)
      · rfl
    exact continuousAt_const.congr hev.symm
  · by_cases h1 : r = 1
    · let δ : ℝ := (1 + Real.exp (-(R / c)))⁻¹
      have hδlt : δ < 1 := by
        dsimp [δ]
        have hexp : 0 < Real.exp (-(R / c)) := Real.exp_pos _
        rw [inv_lt_one_iff₀]
        exact Or.inr (by linarith)
      have hopen : IsOpen {w : unitIntervalComplex | δ < w.1.re} :=
        isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)
      have hzmem : z ∈ {w : unitIntervalComplex | δ < w.1.re} := by
        change δ < z.1.re; rw [hre_z, h1]; exact hδlt
      have hev : (fun w : unitIntervalComplex =>
          if 0 < w.1.re ∧ w.1.re < 1 then g (c * Real.log ((1 - w.1.re) / w.1.re)) else 0) =ᶠ[𝓝 z]
          0 := by
        filter_upwards [hopen.mem_nhds hzmem] with w hw
        change (if 0 < w.1.re ∧ w.1.re < 1 then
          g (c * Real.log ((1 - w.1.re) / w.1.re)) else 0) = 0
        split_ifs with hwr
        · apply hzero_of_gt
          have hwgt : (1 + Real.exp (-(R / c)))⁻¹ < w.1.re := hw
          have hinv : (w.1.re)⁻¹ < 1 + Real.exp (-(R / c)) := by
            have := (inv_lt_inv₀ hwr.1 (by positivity)).mpr hwgt
            simpa [inv_inv] using this
          have h2 : (1 - w.1.re) / w.1.re < Real.exp (-(R / c)) := by
            have : (1 - w.1.re) / w.1.re = (w.1.re)⁻¹ - 1 := by field_simp [hwr.1.ne']
            linarith
          have hlog : Real.log ((1 - w.1.re) / w.1.re) < -(R / c) := by
            have := Real.log_lt_log (div_pos (sub_pos.mpr hwr.2) hwr.1) h2
            rwa [Real.log_exp] at this
          have hmul : c * Real.log ((1 - w.1.re) / w.1.re) < -R := by
            have := mul_lt_mul_of_pos_left hlog hc
            have hneg : c * -(R / c) = -R := by field_simp [hc.ne']
            linarith
          exact (by linarith : R < -(c * Real.log ((1 - w.1.re) / w.1.re))).trans_le
            (neg_le_abs _)
        · rfl
      exact continuousAt_const.congr hev.symm
    · have hr0 : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm h0)
      have hr1 : r < 1 := lt_of_le_of_ne hr.2 h1
      have hopen : IsOpen {w : unitIntervalComplex | 0 < w.1.re ∧ w.1.re < 1} := by
        change IsOpen ({w : unitIntervalComplex | 0 < w.1.re} ∩ {w : unitIntervalComplex | w.1.re < 1})
        exact (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)).inter
          (isOpen_lt (Complex.continuous_re.comp continuous_subtype_val) continuous_const)
      have hzmem : z ∈ {w : unitIntervalComplex | 0 < w.1.re ∧ w.1.re < 1} := by
        change 0 < z.1.re ∧ z.1.re < 1; rw [hre_z]; exact ⟨hr0, hr1⟩
      have hev : (fun w : unitIntervalComplex =>
          if 0 < w.1.re ∧ w.1.re < 1 then g (c * Real.log ((1 - w.1.re) / w.1.re)) else 0) =ᶠ[𝓝 z]
          (fun w : unitIntervalComplex => g (c * Real.log ((1 - w.1.re) / w.1.re))) := by
        filter_upwards [hopen.mem_nhds hzmem] with w hw
        exact if_pos hw
      have hca : ContinuousAt
          (fun w : unitIntervalComplex => g (c * Real.log ((1 - w.1.re) / w.1.re))) z := by
        have hre_cont : ContinuousAt (fun w : unitIntervalComplex => w.1.re) z :=
          (Complex.continuous_re.comp continuous_subtype_val).continuousAt
        have hdiv : ContinuousAt (fun w : unitIntervalComplex => (1 - w.1.re) / w.1.re) z :=
          (continuousAt_const.sub hre_cont).div hre_cont (by rw [hre_z]; exact hr0.ne')
        have hlog : ContinuousAt
            (fun w : unitIntervalComplex => Real.log ((1 - w.1.re) / w.1.re)) z :=
          hdiv.log (div_ne_zero (sub_ne_zero.mpr (by rw [hre_z]; exact hr1.ne'))
            (by rw [hre_z]; exact hr0.ne'))
        exact g.continuous.continuousAt.comp (continuousAt_const.mul hlog)
      exact hca.congr hev.symm

private theorem realSpectralCalculus_eq_of_eq_on_resolvent
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (D₁ D₂ : RealSpectralCalculus H)
    (heq : D₁.calculus (modularResolvent 0) = D₂.calculus (modularResolvent 0)) :
    ∀ f : BoundedContinuousFunction ℝ ℂ, D₁.calculus f = D₂.calculus f := by
  haveI : CompactSpace unitIntervalComplex := isCompact_iff_compactSpace.mp
    isCompact_unitIntervalComplex
  let Φ₁ : C(unitIntervalComplex, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) :=
    D₁.calculus.comp (pullbackBCF (modularResolvent 0) modularResolvent_zero_mem)
  let Φ₂ : C(unitIntervalComplex, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) :=
    D₂.calculus.comp (pullbackBCF (modularResolvent 0) modularResolvent_zero_mem)
  have hΦ : Φ₁ = Φ₂ := by
    apply ContinuousMap.starAlgHom_ext_map_X
    · exact D₁.calculusCLM.continuous.comp
        (continuous_pullbackBCF (modularResolvent 0) modularResolvent_zero_mem)
    · exact D₂.calculusCLM.continuous.comp
        (continuous_pullbackBCF (modularResolvent 0) modularResolvent_zero_mem)
    · change D₁.calculus (pullbackBCF (modularResolvent 0) modularResolvent_zero_mem _) =
        D₂.calculus (pullbackBCF (modularResolvent 0) modularResolvent_zero_mem _)
      rw [pullbackBCF_X, heq]
  have hcompact : ∀ g : BoundedContinuousFunction ℝ ℂ, HasCompactSupport (g : ℝ → ℂ) →
      D₁.calculus g = D₂.calculus g := by
    intro g hg
    let φ := compactPullbackOnUnitInterval 1 one_pos g hg
    have hpb : pullbackBCF (modularResolvent 0) modularResolvent_zero_mem φ = g := by
      ext u
      change (if 0 < (modularResolvent 0 u).re ∧ (modularResolvent 0 u).re < 1 then
        g (1 * Real.log ((1 - (modularResolvent 0 u).re) / (modularResolvent 0 u).re)) else 0) = g u
      have hre : (modularResolvent 0 u).re = (1 + Real.exp u)⁻¹ := by
        rw [modularResolvent_zero_apply, Complex.ofReal_re]
      have hpos : 0 < (1 + Real.exp u)⁻¹ := by positivity
      have hlt : (1 + Real.exp u)⁻¹ < 1 := by
        rw [inv_lt_one_iff₀]; exact Or.inr (by linarith [Real.exp_pos u])
      rw [hre, if_pos ⟨hpos, hlt⟩, one_mul]
      have hrat : (1 - (1 + Real.exp u)⁻¹) / (1 + Real.exp u)⁻¹ = Real.exp u := by
        have hne : 1 + Real.exp u ≠ 0 := by positivity
        field_simp [hne]
        ring
      rw [hrat, Real.log_exp]
    have h1 := congrArg (fun F : C(unitIntervalComplex, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) => F φ) hΦ
    change D₁.calculus (pullbackBCF (modularResolvent 0) modularResolvent_zero_mem φ) =
      D₂.calculus (pullbackBCF (modularResolvent 0) modularResolvent_zero_mem φ) at h1
    rwa [hpb] at h1
  intro f
  apply ContinuousLinearMap.ext
  intro x
  refine D₁.nondegenerate.induction ?_ (isClosed_eq (D₁.calculus f).continuous
    (D₂.calculus f).continuous) x
  rintro _ ⟨g, hg, k, rfl⟩
  have hfg : HasCompactSupport ((f * g : BoundedContinuousFunction ℝ ℂ) : ℝ → ℂ) :=
    hg.mul_left
  calc
    D₁.calculus f (D₁.calculus g k) = D₁.calculus (f * g) k := by
      change (D₁.calculus f * D₁.calculus g) k = _; rw [← map_mul]
    _ = D₂.calculus (f * g) k := by rw [hcompact (f * g) hfg]
    _ = D₂.calculus f (D₂.calculus g k) := by
      rw [map_mul]; rfl
    _ = D₂.calculus f (D₁.calculus g k) := by rw [hcompact g hg]

private theorem jConjugate_one
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : StandardModularData H) :
    S.jConjugate 1 = 1 := by
  ext x
  change S.J (S.J x) = x
  exact S.conjugation x

private theorem jConjugate_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : StandardModularData H) :
    S.jConjugate 0 = 0 := by
  ext x; simp [S.jConjugate_apply]

private theorem jConjugate_add
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : StandardModularData H) (a b : H →L[ℂ] H) :
    S.jConjugate (a + b) = S.jConjugate a + S.jConjugate b := by
  ext x; simp [S.jConjugate_apply, map_add]

private theorem jConjugate_mul
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : StandardModularData H) (a b : H →L[ℂ] H) :
    S.jConjugate (a * b) = S.jConjugate a * S.jConjugate b := by
  ext x
  change S.J (a (b (S.J x))) = S.J (a (S.J (S.J (b (S.J x)))))
  rw [S.conjugation]

private theorem jConjugate_smul
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : StandardModularData H) (c : ℂ) (a : H →L[ℂ] H) :
    S.jConjugate (c • a) = (starRingEnd ℂ c) • S.jConjugate a := by
  ext x
  change S.J (c • a (S.J x)) = (starRingEnd ℂ c) • S.J (a (S.J x))
  exact map_smulₛₗ S.J c (a (S.J x))

private theorem jConjugate_star
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : StandardModularData H) (a : H →L[ℂ] H) :
    S.jConjugate (star a) = star (S.jConjugate a) := by
  ext x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint (S.jConjugate a),
    ContinuousLinearMap.adjoint_inner_right]
  change inner ℂ y (S.J ((star a) (S.J x))) = inner ℂ (S.J (a (S.J y))) x
  have h1 : inner ℂ y (S.J ((star a) (S.J x))) = inner ℂ ((star a) (S.J x)) (S.J y) := by
    have h := antiunitary_inner S.J (S.J y) ((star a) (S.J x))
    rw [S.conjugation, Complex.star_def, inner_conj_symm] at h
    exact h
  have h2 : inner ℂ (S.J (a (S.J y))) x = inner ℂ (S.J x) (a (S.J y)) := by
    have h := antiunitary_inner S.J (a (S.J y)) (S.J x)
    rw [S.conjugation, Complex.star_def, inner_conj_symm] at h
    exact h
  rw [h1, h2, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

private theorem jConjugate_norm
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : StandardModularData H) (a : H →L[ℂ] H) :
    ‖S.jConjugate a‖ = ‖a‖ := by
  have hle (T : H →L[ℂ] H) : ‖S.jConjugate T‖ ≤ ‖T‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x => ?_
    rw [S.jConjugate_apply, S.J.norm_map]
    simpa only [S.J.norm_map] using T.le_opNorm (S.J x)
  exact le_antisymm (hle a) (by simpa only [S.jConjugate_involutive] using hle (S.jConjugate a))

private theorem jConjugate_continuous
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : StandardModularData H) :
    Continuous S.jConjugate := by
  have hdist : ∀ a b : H →L[ℂ] H, dist (S.jConjugate a) (S.jConjugate b) = dist a b := by
    intro a b
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : S.jConjugate a - S.jConjugate b = S.jConjugate (a - b) := by
      ext x; simp [S.jConjugate_apply, map_sub]
    rw [hsub, jConjugate_norm]
  exact (Isometry.of_dist_eq hdist).continuous

private def negateBCF (f : BoundedContinuousFunction ℝ ℂ) : BoundedContinuousFunction ℝ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun u => f (-u)) (f.continuous.comp continuous_neg)
    ‖f‖ (fun u => f.norm_coe_le_norm (-u))

private theorem standardModularData_J_comm_unitary
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : StandardModularData H)
    (t : ℝ) (x : H) :
    S.J (S.D.unitary t x) = S.D.unitary t (S.J x) := by
  haveI : CompactSpace unitIntervalComplex := isCompact_iff_compactSpace.mp
    isCompact_unitIntervalComplex
  let hNeg : BoundedContinuousFunction ℝ ℂ := negateBCF halfResolvent
  have hhNeg_mem : ∀ u : ℝ, hNeg u ∈ unitIntervalComplex := fun u => halfResolvent_mem (-u)
  let Φ₁ : C(unitIntervalComplex, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) :=
    { toFun := fun φ => S.jConjugate (S.D.calculus (pullbackBCF halfResolvent halfResolvent_mem (star φ)))
      map_one' := by simp [map_one, jConjugate_one]
      map_mul' := fun φ₁ φ₂ => by
        have hcomm : star (φ₁ * φ₂) = star φ₁ * star φ₂ := by
          ext z; simp [mul_comm]
        rw [hcomm, map_mul, map_mul, jConjugate_mul]
      map_zero' := by simp [map_zero, jConjugate_zero]
      map_add' := fun φ₁ φ₂ => by rw [star_add, map_add, map_add, jConjugate_add]
      commutes' := fun c => by
        have hsc : star (algebraMap ℂ C(unitIntervalComplex, ℂ) c) =
            algebraMap ℂ C(unitIntervalComplex, ℂ) (starRingEnd ℂ c) := by
          ext z; simp
        rw [hsc, AlgHomClass.commutes, AlgHomClass.commutes,
          Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          jConjugate_smul, jConjugate_one, starRingEnd_self_apply]
      map_star' := fun φ => by
        rw [star_star, ← jConjugate_star, ← map_star, ← map_star, star_star] }
  let Φ₂ : C(unitIntervalComplex, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) :=
    S.D.calculus.comp (pullbackBCF hNeg hhNeg_mem)
  have hΦ : Φ₁ = Φ₂ := by
    apply ContinuousMap.starAlgHom_ext_map_X
    · exact (jConjugate_continuous S).comp
        (S.D.calculusCLM.continuous.comp
          ((continuous_pullbackBCF halfResolvent halfResolvent_mem).comp continuous_star))
    · exact S.D.calculusCLM.continuous.comp (continuous_pullbackBCF hNeg hhNeg_mem)
    · change S.jConjugate (S.D.calculus (pullbackBCF halfResolvent halfResolvent_mem
          (star (Polynomial.toContinuousMapOnAlgHom unitIntervalComplex Polynomial.X)))) =
        S.D.calculus (pullbackBCF hNeg hhNeg_mem
          (Polynomial.toContinuousMapOnAlgHom unitIntervalComplex Polynomial.X))
      rw [map_star, pullbackBCF_X, pullbackBCF_X, halfResolvent_selfAdjoint.star_eq]
      have h1sub : hNeg = 1 - halfResolvent := by
        ext u
        change (((Real.exp (-u / 2) + 1)⁻¹ : ℝ) : ℂ) =
          1 - (((Real.exp (u / 2) + 1)⁻¹ : ℝ) : ℂ)
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
        apply congrArg Complex.ofReal
        have hpos1 : 0 < Real.exp (u / 2) := Real.exp_pos _
        have hneg : Real.exp (-u / 2) = (Real.exp (u / 2))⁻¹ := by
          rw [neg_div, Real.exp_neg]
        rw [hneg]
        have hne1 : Real.exp (u / 2) ≠ 0 := hpos1.ne'
        have hne2 : Real.exp (u / 2) + 1 ≠ 0 := by positivity
        field_simp [hne1, hne2]
        ring
      rw [h1sub, map_sub, map_one]
      ext v
      change S.J (S.D.calculus halfResolvent (S.J v)) = v - S.D.calculus halfResolvent v
      rw [S.halfResolvent_J, S.conjugation]
  have hcompact : ∀ g : BoundedContinuousFunction ℝ ℂ, HasCompactSupport (g : ℝ → ℂ) →
      S.jConjugate (S.D.calculus g) = S.D.calculus (star (negateBCF g)) := by
    intro g hg
    let g' : BoundedContinuousFunction ℝ ℂ := star g
    have hg' : HasCompactSupport (g' : ℝ → ℂ) := by
      refine hg.mono (Function.support_subset_iff.mpr fun u hu => ?_)
      intro h0
      exact hu (by change star (g u) = 0; rw [h0, star_zero])
    let φ := compactPullbackOnUnitInterval 2 two_pos g' hg'
    have hpb1 : pullbackBCF halfResolvent halfResolvent_mem (star φ) = g := by
      ext u
      change star (if 0 < (halfResolvent u).re ∧ (halfResolvent u).re < 1 then
        star (g (2 * Real.log ((1 - (halfResolvent u).re) / (halfResolvent u).re))) else 0) = g u
      have hre : (halfResolvent u).re = (Real.exp (u / 2) + 1)⁻¹ := rfl
      have hpos : 0 < (Real.exp (u / 2) + 1)⁻¹ := by positivity
      have hlt : (Real.exp (u / 2) + 1)⁻¹ < 1 := by
        rw [inv_lt_one_iff₀]; exact Or.inr (by linarith [Real.exp_pos (u / 2)])
      rw [hre, if_pos ⟨hpos, hlt⟩, star_star]
      have hrat : (1 - (Real.exp (u / 2) + 1)⁻¹) / (Real.exp (u / 2) + 1)⁻¹ = Real.exp (u / 2) := by
        have hne : Real.exp (u / 2) + 1 ≠ 0 := by positivity
        field_simp [hne]
        ring
      rw [hrat, Real.log_exp]
      congr 1; ring
    have hpb2 : pullbackBCF hNeg hhNeg_mem φ = star (negateBCF g) := by
      ext u
      change (if 0 < (halfResolvent (-u)).re ∧ (halfResolvent (-u)).re < 1 then
        star (g (2 * Real.log ((1 - (halfResolvent (-u)).re) / (halfResolvent (-u)).re)))
        else 0) = star (g (-u))
      have hre : (halfResolvent (-u)).re = (Real.exp (-u / 2) + 1)⁻¹ := rfl
      have hpos : 0 < (Real.exp (-u / 2) + 1)⁻¹ := by positivity
      have hlt : (Real.exp (-u / 2) + 1)⁻¹ < 1 := by
        rw [inv_lt_one_iff₀]; exact Or.inr (by linarith [Real.exp_pos (-u / 2)])
      rw [hre, if_pos ⟨hpos, hlt⟩]
      have hrat : (1 - (Real.exp (-u / 2) + 1)⁻¹) / (Real.exp (-u / 2) + 1)⁻¹ =
          Real.exp (-u / 2) := by
        have hne : Real.exp (-u / 2) + 1 ≠ 0 := by positivity
        field_simp [hne]
        ring
      rw [hrat, Real.log_exp]
      congr 2; ring
    have h1 := congrArg (fun F : C(unitIntervalComplex, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) => F φ) hΦ
    change S.jConjugate (S.D.calculus (pullbackBCF halfResolvent halfResolvent_mem (star φ))) =
      S.D.calculus (pullbackBCF hNeg hhNeg_mem φ) at h1
    rwa [hpb1, hpb2] at h1
  have hconj_eq : S.jConjugate (S.D.unitary t) = S.D.unitary t := by
    apply ContinuousLinearMap.ext
    intro y
    refine S.D.nondegenerate.induction ?_
      (isClosed_eq (S.jConjugate (S.D.unitary t)).continuous (S.D.unitary t).continuous) y
    rintro _ ⟨g, hg, k, rfl⟩
    have hchar : star (negateBCF (spectralCharacter t)) = spectralCharacter t := by
      ext u
      change star (Complex.exp (((t * (-u) : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (((t * u : ℝ) : ℂ) * Complex.I)
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    have hfg : HasCompactSupport ((spectralCharacter t * g : BoundedContinuousFunction ℝ ℂ) : ℝ → ℂ) :=
      hg.mul_left
    have hsn : star (negateBCF (spectralCharacter t * g)) =
        spectralCharacter t * star (negateBCF g) := by
      ext u
      change star (spectralCharacter t (-u) * g (-u)) =
        spectralCharacter t u * star (g (-u))
      rw [star_mul, mul_comm]
      congr 1
      exact congrArg (fun q : BoundedContinuousFunction ℝ ℂ => q u) hchar
    have hsg : HasCompactSupport ((star (negateBCF g) : BoundedContinuousFunction ℝ ℂ) : ℝ → ℂ) := by
      refine HasCompactSupport.intro (hg.isCompact.image continuous_neg) fun u hu => ?_
      have hnu : -u ∉ tsupport (g : ℝ → ℂ) := by
        intro hmem
        exact hu ⟨-u, hmem, neg_neg u⟩
      change star (g (-u)) = 0
      rw [image_eq_zero_of_notMem_tsupport hnu, star_zero]
    have h4 : ∀ g₀ : BoundedContinuousFunction ℝ ℂ, HasCompactSupport (g₀ : ℝ → ℂ) → ∀ k₀ : H,
        S.jConjugate (S.D.unitary t) (S.D.calculus g₀ k₀) =
          S.D.unitary t (S.D.calculus g₀ k₀) := by
      intro g₀ hg₀ k₀
      have hinv : star (negateBCF (star (negateBCF g₀))) = g₀ := by
        ext u; simp [negateBCF]
      have hsg₀ : HasCompactSupport ((star (negateBCF g₀) : BoundedContinuousFunction ℝ ℂ) : ℝ → ℂ) := by
        refine HasCompactSupport.intro (hg₀.isCompact.image continuous_neg) fun u hu => ?_
        have hnu : -u ∉ tsupport (g₀ : ℝ → ℂ) := fun hmem => hu ⟨-u, hmem, neg_neg u⟩
        change star (g₀ (-u)) = 0
        rw [image_eq_zero_of_notMem_tsupport hnu, star_zero]
      have h1' := hcompact (spectralCharacter t * star (negateBCF g₀)) (hsg₀.mul_left)
      have h2' := hcompact (star (negateBCF g₀)) hsg₀
      rw [hinv] at h2'
      have hsn' : star (negateBCF (spectralCharacter t * star (negateBCF g₀))) =
          spectralCharacter t * g₀ := by
        ext u
        change star (spectralCharacter t (-u) * star (g₀ (-(-u)))) =
          spectralCharacter t u * g₀ u
        rw [neg_neg, star_mul, star_star, mul_comm]
        congr 1
        exact congrArg (fun q : BoundedContinuousFunction ℝ ℂ => q u) hchar
      have hL : S.D.calculus g₀ k₀ = S.J (S.D.calculus (star (negateBCF g₀)) (S.J k₀)) := by
        have := congrArg (fun T : H →L[ℂ] H => T k₀) h2'
        simpa [S.jConjugate_apply] using this.symm
      rw [hL, S.jConjugate_apply, S.conjugation]
      have hR : S.D.unitary t (S.D.calculus (star (negateBCF g₀)) (S.J k₀)) =
          S.D.calculus (spectralCharacter t * star (negateBCF g₀)) (S.J k₀) := by
        rw [map_mul]; rfl
      rw [hR]
      have h1a := congrArg (fun T : H →L[ℂ] H => T k₀) h1'
      rw [S.jConjugate_apply, hsn'] at h1a
      rw [h1a, map_mul]
      change S.D.unitary t (S.D.calculus g₀ k₀) = _
      rw [← hL]
    exact h4 g hg k
  have h5 := congrArg (fun T : H →L[ℂ] H => T (S.J x)) hconj_eq
  rw [S.jConjugate_apply, S.conjugation] at h5
  exact h5

private def laplaceCircle : Set ℂ :=
  {z : ℂ | ‖z - (1 / 2 : ℂ)‖ = 1 / 2}

private theorem isCompact_laplaceCircle : IsCompact laplaceCircle := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_eq (continuous_id.sub continuous_const).norm continuous_const) ?_
  rw [Metric.isBounded_iff_subset_closedBall (1 / 2 : ℂ)]
  exact ⟨1 / 2, fun z hz => by simpa [Metric.mem_closedBall, dist_eq_norm] using le_of_eq hz⟩

private def laplaceBCF : BoundedContinuousFunction ℝ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun u : ℝ => (1 - Complex.I * (u : ℂ))⁻¹)
    (by
      have hc : Continuous (fun u : ℝ => (1 : ℂ) - Complex.I * (u : ℂ)) := by fun_prop
      refine hc.inv₀ fun u h => ?_
      have hre := congrArg Complex.re h
      simp at hre)
    1
    (fun u => by
      rw [norm_inv]
      refine inv_le_one_of_one_le₀ ?_
      have hre : ((1 : ℂ) - Complex.I * (u : ℂ)).re = 1 := by simp
      calc
        (1 : ℝ) = ((1 : ℂ) - Complex.I * (u : ℂ)).re := hre.symm
        _ ≤ ‖(1 : ℂ) - Complex.I * (u : ℂ)‖ := Complex.re_le_norm _)

private theorem laplaceBCF_mem (u : ℝ) : laplaceBCF u ∈ laplaceCircle := by
  change ‖(1 - Complex.I * (u : ℂ))⁻¹ - 1 / 2‖ = 1 / 2
  have hne : (1 : ℂ) - Complex.I * (u : ℂ) ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp at hre
  have heq : (1 - Complex.I * (u : ℂ))⁻¹ - 1 / 2 =
      (1 + Complex.I * (u : ℂ)) / (2 * (1 - Complex.I * (u : ℂ))) := by
    field_simp [hne]; ring
  rw [heq, norm_div, norm_mul, Complex.norm_ofNat]
  have hconj : (1 : ℂ) + Complex.I * (u : ℂ) = starRingEnd ℂ ((1 : ℂ) - Complex.I * (u : ℂ)) := by
    simp [sub_eq_add_neg]
  rw [hconj, Complex.norm_conj]
  have hnpos : ‖(1 : ℂ) - Complex.I * (u : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  field_simp [hnpos]

private theorem calculus_laplaceBCF_eq_integral
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (D : RealSpectralCalculus H) (x : H) :
    D.calculus laplaceBCF x =
      ∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) • D.unitary t x := by
  have hint_x (v : H) : IntegrableOn (fun t : ℝ => (Real.exp (-t) : ℂ) • D.unitary t v)
      (Ioi (0 : ℝ)) := by
    have h1 : IntegrableOn (fun t : ℝ => Real.exp (-t) * ‖v‖) (Ioi (0 : ℝ)) :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).congr_fun
        (fun t _ => by ring_nf) measurableSet_Ioi |>.mul_const ‖v‖
    refine h1.mono' (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).smul
      (D.continuous_unitary_apply v)).aestronglyMeasurable) ?_
    filter_upwards [] with t
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, D.norm_unitary_apply]
  have hcont_rhs : Continuous (fun v : H =>
      ∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) • D.unitary t v) := by
    have hlip : LipschitzWith 1 (fun v : H =>
        ∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) • D.unitary t v) := by
      refine LipschitzWith.of_dist_le_mul fun v₁ v₂ => ?_
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
        ← integral_sub (hint_x v₁) (hint_x v₂)]
      have hsub : (fun t : ℝ => (Real.exp (-t) : ℂ) • D.unitary t v₁ -
          (Real.exp (-t) : ℂ) • D.unitary t v₂) =
          fun t : ℝ => (Real.exp (-t) : ℂ) • D.unitary t (v₁ - v₂) := by
        funext t; rw [map_sub, smul_sub]
      rw [hsub]
      have hnorm := norm_integral_le_integral_norm
        (f := fun t : ℝ => (Real.exp (-t) : ℂ) • D.unitary t (v₁ - v₂))
        (μ := volume.restrict (Ioi (0 : ℝ)))
      refine hnorm.trans ?_
      have heq_n : (fun t : ℝ => ‖(Real.exp (-t) : ℂ) • D.unitary t (v₁ - v₂)‖) =
          fun t : ℝ => Real.exp ((-1 : ℝ) * t) * ‖v₁ - v₂‖ := by
        funext t
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          D.norm_unitary_apply, neg_one_mul]
      rw [heq_n, integral_mul_const, integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0]
      simp
    exact hlip.continuous
  refine D.nondegenerate.induction ?_
    (isClosed_eq (D.calculus laplaceBCF).continuous hcont_rhs) x
  rintro _ ⟨g, hg, k, rfl⟩
  let F : ℝ → BoundedContinuousFunction ℝ ℂ := fun t =>
    (Real.exp (-t) : ℂ) • (spectralCharacter t * g)
  have hF_int : IntegrableOn F (Ioi (0 : ℝ)) := by
    have h1 : IntegrableOn (fun t : ℝ => Real.exp (-t) * ‖g‖) (Ioi (0 : ℝ)) :=
      ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).congr_fun
        (fun t _ => by ring_nf) measurableSet_Ioi).mul_const ‖g‖
    have hF_cont : Continuous F :=
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).smul
        (RealSpectralCalculus.continuous_character_mul g hg)
    refine h1.mono' hF_cont.aestronglyMeasurable ?_
    filter_upwards [] with t
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    refine (BoundedContinuousFunction.norm_le (norm_nonneg g)).mpr fun u => ?_
    change ‖spectralCharacter t u * g u‖ ≤ ‖g‖
    rw [norm_mul, spectralCharacter_norm, one_mul]
    exact g.norm_coe_le_norm u
  have hF_eq : ∫ t in Ioi (0 : ℝ), F t = laplaceBCF * g := by
    ext u
    have hev := (BoundedContinuousFunction.evalCLM ℂ u).integral_comp_comm hF_int
    change (BoundedContinuousFunction.evalCLM ℂ u) (∫ t in Ioi (0 : ℝ), F t) =
      laplaceBCF u * g u
    rw [← hev]
    have hfun : (fun t : ℝ => (BoundedContinuousFunction.evalCLM ℂ u) (F t)) =
        fun t : ℝ => Complex.exp (((-1 : ℂ) + Complex.I * (u : ℂ)) * (t : ℂ)) * g u := by
      funext t
      change (Real.exp (-t) : ℂ) * (Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) * g u) = _
      rw [← mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [hfun, integral_mul_const]
    have hre : ((-1 : ℂ) + Complex.I * (u : ℂ)).re < 0 := by simp
    rw [integral_exp_mul_complex_Ioi hre 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    change (-1 : ℂ) / (-1 + Complex.I * (u : ℂ)) * g u = (1 - Complex.I * (u : ℂ))⁻¹ * g u
    congr 1
    have hne : (1 : ℂ) - Complex.I * (u : ℂ) ≠ 0 := by
      intro h; have h1 := congrArg Complex.re h; simp at h1
    have hne' : (-1 : ℂ) + Complex.I * (u : ℂ) ≠ 0 := by
      intro h; have h1 := congrArg Complex.re h; simp at h1
    field_simp [hne, hne']
    ring
  let evalK : BoundedContinuousFunction ℝ ℂ →L[ℂ] H :=
    (ContinuousLinearMap.apply ℂ H k).comp D.calculusCLM
  have hcomm := evalK.integral_comp_comm hF_int
  change D.calculus laplaceBCF (D.calculus g k) = _
  have hlhs : D.calculus laplaceBCF (D.calculus g k) = evalK (laplaceBCF * g) := by
    change (D.calculus laplaceBCF * D.calculus g) k = D.calculus (laplaceBCF * g) k
    rw [map_mul]
  rw [hlhs, ← hF_eq, ← hcomm]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  change D.calculus ((Real.exp (-t) : ℂ) • (spectralCharacter t * g)) k =
    (Real.exp (-t) : ℂ) • D.unitary t (D.calculus g k)
  rw [map_smul, map_mul]
  rfl

private theorem realSpectralCalculus_eq_of_unitary_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (D₁ D₂ : RealSpectralCalculus H)
    (hU : ∀ t : ℝ, D₁.unitary t = D₂.unitary t) :
    ∀ f : BoundedContinuousFunction ℝ ℂ, D₁.calculus f = D₂.calculus f := by
  have hlap : D₁.calculus laplaceBCF = D₂.calculus laplaceBCF := by
    ext x
    rw [calculus_laplaceBCF_eq_integral D₁ x, calculus_laplaceBCF_eq_integral D₂ x]
    simp_rw [hU]
  haveI : CompactSpace laplaceCircle := isCompact_iff_compactSpace.mp isCompact_laplaceCircle
  let Φ₁ : C(laplaceCircle, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) :=
    D₁.calculus.comp (pullbackBCF laplaceBCF laplaceBCF_mem)
  let Φ₂ : C(laplaceCircle, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) :=
    D₂.calculus.comp (pullbackBCF laplaceBCF laplaceBCF_mem)
  have hΦ : Φ₁ = Φ₂ := by
    apply ContinuousMap.starAlgHom_ext_map_X
    · exact D₁.calculusCLM.continuous.comp (continuous_pullbackBCF laplaceBCF laplaceBCF_mem)
    · exact D₂.calculusCLM.continuous.comp (continuous_pullbackBCF laplaceBCF laplaceBCF_mem)
    · change D₁.calculus (pullbackBCF laplaceBCF laplaceBCF_mem _) =
        D₂.calculus (pullbackBCF laplaceBCF laplaceBCF_mem _)
      rw [pullbackBCF_X, hlap]
  have hcompact : ∀ g : BoundedContinuousFunction ℝ ℂ, HasCompactSupport (g : ℝ → ℂ) →
      D₁.calculus g = D₂.calculus g := by
    intro g hg
    obtain ⟨R, hRpos, hRg⟩ := hg.isCompact.isBounded.exists_pos_norm_le
    have hzero_of_gt : ∀ u : ℝ, R < |u| → g u = 0 := by
      intro u hu
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      have hle : |u| ≤ R := by simpa only [Real.norm_eq_abs] using hRg u hmem
      linarith
    let φ : C(laplaceCircle, ℂ) := ⟨fun z => if z.1 = 0 then 0 else g (-(z.1⁻¹).im), by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hz0 : z.1 = 0
      · let δ : ℝ := (Real.sqrt (1 + R ^ 2))⁻¹
        have hδpos : 0 < δ := by positivity
        have hopen : IsOpen {w : laplaceCircle | ‖w.1‖ < δ} :=
          isOpen_lt (continuous_subtype_val.norm) continuous_const
        have hzmem : z ∈ {w : laplaceCircle | ‖w.1‖ < δ} := by
          change ‖z.1‖ < δ; rw [hz0, norm_zero]; exact hδpos
        have hev : (fun w : laplaceCircle => if w.1 = 0 then 0 else g (-(w.1⁻¹).im)) =ᶠ[𝓝 z] 0 := by
          filter_upwards [hopen.mem_nhds hzmem] with w hw
          change (if w.1 = 0 then 0 else g (-(w.1⁻¹).im)) = 0
          split_ifs with hw0
          · rfl
          · apply hzero_of_gt
            have hcirc : ‖w.1 - (1 / 2 : ℂ)‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
              rw [show ‖w.1 - (1 / 2 : ℂ)‖ = 1 / 2 from w.2]
            have hre_eq : w.1.re = Complex.normSq w.1 := by
              have h1 : ‖w.1 - (1 / 2 : ℂ)‖ ^ 2 = Complex.normSq (w.1 - (1 / 2 : ℂ)) :=
                (Complex.normSq_eq_norm_sq _).symm
              rw [h1, Complex.normSq_apply] at hcirc
              simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
                Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im, Complex.one_im,
                sub_zero] at hcirc
              rw [Complex.normSq_apply]
              nlinarith
            have hinv_re : (w.1⁻¹).re = 1 := by
              rw [Complex.inv_re, hre_eq, div_self (Complex.normSq_pos.mpr hw0).ne']
            have hnorm_sq : 1 + (w.1⁻¹).im ^ 2 = ‖w.1‖⁻¹ ^ 2 := by
              have h1 := Complex.normSq_eq_norm_sq (w.1⁻¹)
              rw [Complex.normSq_apply, hinv_re, norm_inv] at h1
              linarith
            have hlt_sq : ‖w.1‖ ^ 2 < (1 + R ^ 2)⁻¹ := by
              have h1 : ‖w.1‖ < δ := hw
              have h2 : ‖w.1‖ ^ 2 < δ ^ 2 :=
                sq_lt_sq' (by linarith [norm_nonneg w.1, hδpos]) h1
              have h3 : δ ^ 2 = (1 + R ^ 2)⁻¹ := by
                dsimp [δ]; rw [inv_pow, Real.sq_sqrt (by positivity)]
              rwa [h3] at h2
            have hgt_sq : 1 + R ^ 2 < ‖w.1‖⁻¹ ^ 2 := by
              rw [inv_pow]
              have h := (inv_lt_inv₀ (by positivity : 0 < (1 + R ^ 2)⁻¹)
                (sq_pos_of_pos (norm_pos_iff.mpr hw0))).mpr hlt_sq
              rwa [inv_inv] at h
            have him_sq : R ^ 2 < (-(w.1⁻¹).im) ^ 2 := by rw [neg_sq]; linarith
            have habs : R < |-(w.1⁻¹).im| := by
              nlinarith [sq_abs (-(w.1⁻¹).im), abs_nonneg (-(w.1⁻¹).im), hRpos]
            exact habs
        exact continuousAt_const.congr hev.symm
      · have hopen : IsOpen {w : laplaceCircle | w.1 ≠ 0} :=
          isOpen_ne.preimage continuous_subtype_val
        have hev : (fun w : laplaceCircle => if w.1 = 0 then 0 else g (-(w.1⁻¹).im)) =ᶠ[𝓝 z]
            (fun w : laplaceCircle => g (-(w.1⁻¹).im)) := by
          filter_upwards [hopen.mem_nhds hz0] with w hw
          exact if_neg hw
        have hca : ContinuousAt (fun w : laplaceCircle => g (-(w.1⁻¹).im)) z :=
          g.continuous.continuousAt.comp
            (continuousAt_id.neg.comp
              (Complex.continuous_im.continuousAt.comp
                ((continuousAt_inv₀ hz0).comp continuous_subtype_val.continuousAt)))
        exact hca.congr hev.symm⟩
    have hpb : pullbackBCF laplaceBCF laplaceBCF_mem φ = g := by
      ext u
      change (if laplaceBCF u = 0 then 0 else g (-((laplaceBCF u)⁻¹).im)) = g u
      have hne : laplaceBCF u ≠ 0 := by
        change (1 - Complex.I * (u : ℂ))⁻¹ ≠ 0
        refine inv_ne_zero fun h => ?_
        have hre := congrArg Complex.re h; simp at hre
      rw [if_neg hne]
      have hinv : (laplaceBCF u)⁻¹ = 1 - Complex.I * (u : ℂ) := inv_inv _
      rw [hinv]
      simp
    have h1 := congrArg (fun F : C(laplaceCircle, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) => F φ) hΦ
    change D₁.calculus (pullbackBCF laplaceBCF laplaceBCF_mem φ) =
      D₂.calculus (pullbackBCF laplaceBCF laplaceBCF_mem φ) at h1
    rwa [hpb] at h1
  intro f
  apply ContinuousLinearMap.ext
  intro x
  refine D₁.nondegenerate.induction ?_
    (isClosed_eq (D₁.calculus f).continuous (D₂.calculus f).continuous) x
  rintro _ ⟨g, hg, k, rfl⟩
  have hfg : HasCompactSupport ((f * g : BoundedContinuousFunction ℝ ℂ) : ℝ → ℂ) := hg.mul_left
  calc
    D₁.calculus f (D₁.calculus g k) = D₁.calculus (f * g) k := by
      change (D₁.calculus f * D₁.calculus g) k = _; rw [← map_mul]
    _ = D₂.calculus (f * g) k := by rw [hcompact (f * g) hfg]
    _ = D₂.calculus f (D₂.calculus g k) := by rw [map_mul]; rfl
    _ = D₂.calculus f (D₁.calculus g k) := by rw [hcompact g hg]

private theorem modularResolvent_zero_of_two_halfGraph
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (D : RealSpectralCalculus H)
    {u q w : H} (huq : (u, q) ∈ D.halfGraph) (hqw : (q, w) ∈ D.halfGraph) :
    D.calculus (modularResolvent 0) (u + w) = u := by
  have h1 : D.calculus halfResolvent (u + q) = u := (D.halfGraph_iff_resolvent u q).mp huq
  have h2 : D.calculus halfResolvent (q + w) = q := (D.halfGraph_iff_resolvent q w).mp hqw
  have ha : D.calculus (1 - halfResolvent) u = D.calculus halfResolvent q := by
    rw [map_sub, map_one]
    change u - D.calculus halfResolvent u = D.calculus halfResolvent q
    rw [map_add] at h1
    exact sub_eq_of_eq_add' h1.symm
  have hb : D.calculus (1 - halfResolvent) q = D.calculus halfResolvent w := by
    rw [map_sub, map_one]
    change q - D.calculus halfResolvent q = D.calculus halfResolvent w
    rw [map_add] at h2
    exact sub_eq_of_eq_add' h2.symm
  have hsq : D.calculus ((1 - halfResolvent) * (1 - halfResolvent)) u =
      D.calculus (halfResolvent * halfResolvent) w := by
    calc
      D.calculus ((1 - halfResolvent) * (1 - halfResolvent)) u =
          D.calculus (1 - halfResolvent) (D.calculus (1 - halfResolvent) u) := by
        rw [map_mul]; rfl
      _ = D.calculus (1 - halfResolvent) (D.calculus halfResolvent q) := by rw [ha]
      _ = D.calculus halfResolvent (D.calculus (1 - halfResolvent) q) := by
        change (D.calculus (1 - halfResolvent) * D.calculus halfResolvent) q =
          (D.calculus halfResolvent * D.calculus (1 - halfResolvent)) q
        rw [← map_mul, ← map_mul, mul_comm]
      _ = D.calculus halfResolvent (D.calculus halfResolvent w) := by rw [hb]
      _ = D.calculus (halfResolvent * halfResolvent) w := by rw [map_mul]; rfl
  let g : BoundedContinuousFunction ℝ ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun r : ℝ => (((Real.exp (r / 2) + 1) ^ 2 / (1 + Real.exp r) : ℝ) : ℂ))
      (by fun_prop (disch := intros; positivity))
      2
      (fun r => by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        rw [div_le_iff₀ (by positivity)]
        rw [exp_eq_sq_exp_half r]
        nlinarith [sq_nonneg (Real.exp (r / 2) - 1)])
  have hg1 : g * (halfResolvent * halfResolvent + (1 - halfResolvent) * (1 - halfResolvent)) = 1 := by
    ext r
    change (((Real.exp (r / 2) + 1) ^ 2 / (1 + Real.exp r) : ℝ) : ℂ) *
      ((((Real.exp (r / 2) + 1)⁻¹ : ℝ) : ℂ) * (((Real.exp (r / 2) + 1)⁻¹ : ℝ) : ℂ) +
        (1 - (((Real.exp (r / 2) + 1)⁻¹ : ℝ) : ℂ)) *
        (1 - (((Real.exp (r / 2) + 1)⁻¹ : ℝ) : ℂ))) = 1
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_add, ← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    have hne1 : Real.exp (r / 2) + 1 ≠ 0 := by positivity
    have hne2 : 1 + Real.exp r ≠ 0 := by positivity
    rw [exp_eq_sq_exp_half r] at hne2 ⊢
    field_simp [hne1, hne2]
    ring
  have hg2 : g * (halfResolvent * halfResolvent) = modularResolvent 0 := by
    ext r
    rw [modularResolvent_zero_apply]
    change (((Real.exp (r / 2) + 1) ^ 2 / (1 + Real.exp r) : ℝ) : ℂ) *
      ((((Real.exp (r / 2) + 1)⁻¹ : ℝ) : ℂ) * (((Real.exp (r / 2) + 1)⁻¹ : ℝ) : ℂ)) = _
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    have hne1 : Real.exp (r / 2) + 1 ≠ 0 := by positivity
    have hne2 : 1 + Real.exp r ≠ 0 := by positivity
    field_simp [hne1, hne2]
  have hsum : D.calculus (halfResolvent * halfResolvent +
        (1 - halfResolvent) * (1 - halfResolvent)) u =
      D.calculus (halfResolvent * halfResolvent) (u + w) := by
    rw [map_add, map_add]
    change D.calculus (halfResolvent * halfResolvent) u +
        D.calculus ((1 - halfResolvent) * (1 - halfResolvent)) u = _
    rw [hsq]
  have hmul := congrArg (D.calculus g) hsum
  have hL : D.calculus g (D.calculus (halfResolvent * halfResolvent +
      (1 - halfResolvent) * (1 - halfResolvent)) u) = u := by
    change (D.calculus g * D.calculus _) u = u
    rw [← map_mul, hg1, map_one]; rfl
  have hR : D.calculus g (D.calculus (halfResolvent * halfResolvent) (u + w)) =
      D.calculus (modularResolvent 0) (u + w) := by
    change (D.calculus g * D.calculus _) (u + w) = _
    rw [← map_mul, hg2]
  rw [hL, hR] at hmul
  exact hmul.symm

private def rescaledUnitaryGroup
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : StronglyContUnitaryGroup H) (c : ℝ) :
    StronglyContUnitaryGroup H where
  U t := G.U (c * t)
  map_zero := by simp [G.map_zero]
  map_add s t := by
    have h : c * (s + t) = c * s + c * t := by ring
    rw [h, G.map_add]
  strong_continuity x := (G.strong_continuity x).comp (continuous_const.mul continuous_id)

private theorem unitaryGroup_neg_comp
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : StronglyContUnitaryGroup H) (s : ℝ) :
    (G.U s).toClm * (G.U (-s)).toClm = 1 := by
  change (G.U s).toClm.comp (G.U (-s)).toClm = ContinuousLinearMap.id ℂ H
  rw [← G.map_add, add_neg_cancel, G.map_zero]; rfl

private theorem unitaryGroup_comp_neg
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : StronglyContUnitaryGroup H) (s : ℝ) :
    (G.U (-s)).toClm * (G.U s).toClm = 1 := by
  change (G.U (-s)).toClm.comp (G.U s).toClm = ContinuousLinearMap.id ℂ H
  rw [← G.map_add, neg_add_cancel, G.map_zero]; rfl

private theorem unitaryGroup_star
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : StronglyContUnitaryGroup H) (s : ℝ) :
    star (G.U s).toClm = (G.U (-s)).toClm := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y => ?_).symm
  have h := (G.U s).inner_preserving ((G.U (-s)).toClm x) y
  have h1 : (G.U s).toClm ((G.U (-s)).toClm x) = x := by
    change ((G.U s).toClm * (G.U (-s)).toClm) x = x
    rw [unitaryGroup_neg_comp]; rfl
  rw [h1] at h
  exact h.symm

private theorem continuous_unitaryGroup_apply_varying
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : StronglyContUnitaryGroup H)
    {F : ℝ → H} (hF : Continuous F) : Continuous (fun s => (G.U s).toClm (F s)) := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuousAt_iff.mp hF.continuousAt (ε / 2) (by positivity)
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuousAt_iff.mp (G.strong_continuity (F t)).continuousAt
    (ε / 2) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {r} hr => ?_⟩
  have hd : dist ((G.U r).toClm (F r)) ((G.U r).toClm (F t)) = dist (F r) (F t) := by
    simp only [dist_eq_norm, ← map_sub, (G.U r).norm_apply]
  have ht := dist_triangle ((G.U r).toClm (F r)) ((G.U r).toClm (F t)) ((G.U t).toClm (F t))
  rw [hd] at ht
  linarith [h₁ (lt_of_lt_of_le hr (min_le_left _ _)), h₂ (lt_of_lt_of_le hr (min_le_right _ _))]

private theorem continuous_conj_apply
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : StronglyContUnitaryGroup H) (b : H →L[ℂ] H) (x : H) :
    Continuous (fun s : ℝ => (G.U s).toClm (b ((G.U (-s)).toClm x))) :=
  continuous_unitaryGroup_apply_varying G
    (b.continuous.comp ((G.strong_continuity x).comp continuous_neg))

private theorem norm_cexp_neg_sub_sq (s : ℝ) (z : ℂ) :
    ‖Complex.exp (-((s : ℂ) - z) ^ 2)‖ = Real.exp (z.im ^ 2 - (s - z.re) ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  have hre : (-((s : ℂ) - z) ^ 2).re = z.im ^ 2 - (s - z.re) ^ 2 := by
    simp only [sq, Complex.neg_re, Complex.mul_re, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_sub]
    ring
  exact hre

private theorem integrable_norm_cexp_neg_sub_sq (z : ℂ) :
    Integrable (fun s : ℝ => Real.exp (z.im ^ 2 - (s - z.re) ^ 2)) := by
  have h1 : Integrable (fun s : ℝ => Real.exp (z.im ^ 2) * Real.exp (-(s - z.re) ^ 2)) := by
    have h0 : Integrable (fun s : ℝ => Real.exp (-(1 : ℝ) * s ^ 2)) :=
      integrable_exp_neg_mul_sq zero_lt_one
    have h0' : Integrable (fun s : ℝ => Real.exp (-s ^ 2)) := by
      simpa using h0
    exact (h0'.comp_sub_right z.re).const_mul (Real.exp (z.im ^ 2))
  refine h1.congr (ae_of_all _ fun s => ?_)
  dsimp only
  rw [← Real.exp_add]
  congr 1

private theorem integrable_smear_integrand
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : StronglyContUnitaryGroup H)
    (b : H →L[ℂ] H) (z : ℂ) (x : H) :
    Integrable (fun s : ℝ =>
      Complex.exp (-((s : ℂ) - z) ^ 2) • ((G.U s).toClm (b ((G.U (-s)).toClm x)))) := by
  have hcont : Continuous (fun s : ℝ =>
      Complex.exp (-((s : ℂ) - z) ^ 2) • ((G.U s).toClm (b ((G.U (-s)).toClm x)))) :=
    (by fun_prop : Continuous fun s : ℝ => Complex.exp (-((s : ℂ) - z) ^ 2)).smul
      (continuous_conj_apply G b x)
  refine ((integrable_norm_cexp_neg_sub_sq z).mul_const (‖b‖ * ‖x‖)).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun s => ?_)
  rw [norm_smul, norm_cexp_neg_sub_sq, (G.U s).norm_apply]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  simpa only [(G.U (-s)).norm_apply] using b.le_opNorm ((G.U (-s)).toClm x)

private def smearOp
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : StronglyContUnitaryGroup H) (b : H →L[ℂ] H) (z : ℂ) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x =>
        ∫ s : ℝ, Complex.exp (-((s : ℂ) - z) ^ 2) • ((G.U s).toClm (b ((G.U (-s)).toClm x)))
      map_add' := fun x y => by
        have h : (fun s : ℝ =>
            Complex.exp (-((s : ℂ) - z) ^ 2) • ((G.U s).toClm (b ((G.U (-s)).toClm (x + y))))) =
            (fun s : ℝ =>
              Complex.exp (-((s : ℂ) - z) ^ 2) • ((G.U s).toClm (b ((G.U (-s)).toClm x))) +
              Complex.exp (-((s : ℂ) - z) ^ 2) • ((G.U s).toClm (b ((G.U (-s)).toClm y)))) := by
          funext s; simp only [map_add, smul_add]
        rw [h, integral_add (integrable_smear_integrand G b z x)
          (integrable_smear_integrand G b z y)]
      map_smul' := fun c x => by
        have h : (fun s : ℝ =>
            Complex.exp (-((s : ℂ) - z) ^ 2) • ((G.U s).toClm (b ((G.U (-s)).toClm (c • x))))) =
            (fun s : ℝ =>
              c • (Complex.exp (-((s : ℂ) - z) ^ 2) • ((G.U s).toClm (b ((G.U (-s)).toClm x))))) := by
          funext s
          rw [map_smul, map_smul, map_smul, smul_comm]
        rw [h, integral_smul]
        rfl }
    ((∫ s : ℝ, Real.exp (z.im ^ 2 - (s - z.re) ^ 2)) * ‖b‖)
    (fun x => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have h1 := norm_integral_le_integral_norm (μ := volume)
        (f := fun s : ℝ =>
          Complex.exp (-((s : ℂ) - z) ^ 2) • ((G.U s).toClm (b ((G.U (-s)).toClm x))))
      refine h1.trans ?_
      have hle : ∀ s : ℝ, ‖Complex.exp (-((s : ℂ) - z) ^ 2) •
            ((G.U s).toClm (b ((G.U (-s)).toClm x)))‖ ≤
          Real.exp (z.im ^ 2 - (s - z.re) ^ 2) * (‖b‖ * ‖x‖) := fun s => by
        rw [norm_smul, norm_cexp_neg_sub_sq, (G.U s).norm_apply]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        simpa only [(G.U (-s)).norm_apply] using b.le_opNorm ((G.U (-s)).toClm x)
      have h2 := integral_mono_of_nonneg (ae_of_all _ fun s => norm_nonneg _)
        ((integrable_norm_cexp_neg_sub_sq z).mul_const (‖b‖ * ‖x‖)) (ae_of_all _ hle)
      rw [integral_mul_const, ← mul_assoc] at h2
      exact h2)

private theorem smearOp_mem
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (G : StronglyContUnitaryGroup H)
    (hpres : ∀ (s : ℝ) (a : H →L[ℂ] H), a ∈ M → (G.U s).toClm * a * (G.U (-s)).toClm ∈ M)
    {b : H →L[ℂ] H} (hb : b ∈ M) (z : ℂ) :
    smearOp G b z ∈ M := by
  rw [← M.commutant_commutant]
  refine VonNeumannAlgebra.mem_commutant_iff.mpr fun c hc => ?_
  ext x
  change c (smearOp G b z x) = smearOp G b z (c x)
  change c (∫ s : ℝ, Complex.exp (-((s : ℂ) - z) ^ 2) •
      ((G.U s).toClm (b ((G.U (-s)).toClm x)))) =
    ∫ s : ℝ, Complex.exp (-((s : ℂ) - z) ^ 2) •
      ((G.U s).toClm (b ((G.U (-s)).toClm (c x))))
  rw [← c.integral_comp_comm (integrable_smear_integrand G b z x)]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only
  rw [map_smul]
  congr 1
  have hcomm := (VonNeumannAlgebra.mem_commutant_iff.mp hc)
    ((G.U s).toClm * b * (G.U (-s)).toClm) (hpres s b hb)
  exact (congrArg (fun T : H →L[ℂ] H => T x) hcomm).symm

private theorem smearOp_real_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : StronglyContUnitaryGroup H) (b : H →L[ℂ] H) (r : ℝ) :
    smearOp G b (r : ℂ) = (G.U r).toClm * smearOp G b 0 * (G.U (-r)).toClm := by
  ext x
  change ∫ s : ℝ, Complex.exp (-((s : ℂ) - (r : ℂ)) ^ 2) •
      ((G.U s).toClm (b ((G.U (-s)).toClm x))) =
    (G.U r).toClm (∫ t : ℝ, Complex.exp (-((t : ℂ) - 0) ^ 2) •
      ((G.U t).toClm (b ((G.U (-t)).toClm ((G.U (-r)).toClm x)))))
  rw [← integral_add_right_eq_self _ r,
    ← (G.U r).toClm.integral_comp_comm (integrable_smear_integrand G b 0 ((G.U (-r)).toClm x))]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [map_smul]
  have hexp : ((t + r : ℝ) : ℂ) - (r : ℂ) = (t : ℂ) - 0 := by push_cast; ring
  rw [hexp]
  congr 1
  have h1 : (G.U (t + r)).toClm = (G.U r).toClm.comp (G.U t).toClm := by
    rw [add_comm, G.map_add]
  have h2 : (G.U (-(t + r))).toClm = (G.U (-t)).toClm.comp (G.U (-r)).toClm := by
    rw [neg_add, G.map_add]
  rw [h1, h2]
  rfl

private theorem smearOp_inner_differentiable
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : StronglyContUnitaryGroup H)
    (b : H →L[ℂ] H) (v x : H) :
    Differentiable ℂ (fun z : ℂ => inner ℂ v (smearOp G b z x)) := by
  have heq : (fun z : ℂ => inner ℂ v (smearOp G b z x)) =
      fun z : ℂ => ∫ s : ℝ, Complex.exp (-((s : ℂ) - z) ^ 2) *
        inner ℂ v ((G.U s).toClm (b ((G.U (-s)).toClm x))) := by
    funext z
    change inner ℂ v (∫ s : ℝ, Complex.exp (-((s : ℂ) - z) ^ 2) •
        ((G.U s).toClm (b ((G.U (-s)).toClm x)))) = _
    rw [← integral_inner (integrable_smear_integrand G b z x)]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    dsimp only
    rw [inner_smul_right]
  rw [heq]
  intro z₀
  let φ : ℝ → ℂ := fun s => inner ℂ v ((G.U s).toClm (b ((G.U (-s)).toClm x)))
  have hφ_cont : Continuous φ := continuous_const.inner (continuous_conj_apply G b x)
  have hφ_bd : ∀ s : ℝ, ‖φ s‖ ≤ ‖v‖ * (‖b‖ * ‖x‖) := fun s => by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg v))
    rw [(G.U s).norm_apply]
    simpa only [(G.U (-s)).norm_apply] using b.le_opNorm ((G.U (-s)).toClm x)
  let F : ℂ → ℝ → ℂ := fun z s => Complex.exp (-((s : ℂ) - z) ^ 2) * φ s
  let F' : ℂ → ℝ → ℂ := fun z s => (2 * ((s : ℂ) - z) * Complex.exp (-((s : ℂ) - z) ^ 2)) * φ s
  have hderiv : ∀ s : ℝ, ∀ w ∈ Metric.ball z₀ 1, HasDerivAt (fun z => F z s) (F' w s) w := by
    intro s w _
    have h1 : HasDerivAt (fun z : ℂ => -((s : ℂ) - z) ^ 2) (2 * ((s : ℂ) - w)) w := by
      have hsub : HasDerivAt (fun z : ℂ => (s : ℂ) - z) (-1) w :=
        (hasDerivAt_id w).const_sub (s : ℂ)
      have hsq := (hsub.pow 2).neg
      refine hsq.congr_deriv ?_
      ring
    exact (h1.cexp.mul_const (φ s)).congr_deriv (by dsimp [F']; ring)
  let R : ℝ := |z₀.re| + |z₀.im| + 2
  let bound : ℝ → ℝ := fun s =>
    (2 * (|s| + R) * Real.exp (R ^ 2 + (R + 1) ^ 2 - (1 / 2 : ℝ) * s ^ 2)) * (‖v‖ * (‖b‖ * ‖x‖))
  have hbound_int : Integrable bound := by
    have h0 : Integrable (fun s : ℝ => Real.exp (-(1 / 4 : ℝ) * s ^ 2)) :=
      integrable_exp_neg_mul_sq (by norm_num)
    have h1 : Integrable (fun s : ℝ =>
        (2 * (R + 4) * Real.exp (R ^ 2 + (R + 1) ^ 2) * (‖v‖ * (‖b‖ * ‖x‖))) *
          Real.exp (-(1 / 4 : ℝ) * s ^ 2)) := h0.const_mul _
    refine h1.mono' (by fun_prop : Continuous bound).aestronglyMeasurable (ae_of_all _ fun s => ?_)
    have hnn : 0 ≤ bound s := by dsimp [bound]; positivity
    rw [Real.norm_of_nonneg hnn]
    dsimp [bound]
    have hexp_split : Real.exp (R ^ 2 + (R + 1) ^ 2 - (1 / 2 : ℝ) * s ^ 2) =
        Real.exp (R ^ 2 + (R + 1) ^ 2) * Real.exp (-(1 / 4 : ℝ) * s ^ 2) *
          Real.exp (-(1 / 4 : ℝ) * s ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hs_le : |s| ≤ 4 * Real.exp ((1 / 4 : ℝ) * s ^ 2) := by
      have hlin : (1 / 4 : ℝ) * s ^ 2 + 1 ≤ Real.exp ((1 / 4 : ℝ) * s ^ 2) := by
        linarith [Real.add_one_le_exp ((1 / 4 : ℝ) * s ^ 2)]
      nlinarith [sq_abs s, sq_nonneg (|s| - 2)]
    have hprod_le : (|s| + R) * Real.exp (-(1 / 4 : ℝ) * s ^ 2) ≤ R + 4 := by
      have h1' : |s| * Real.exp (-(1 / 4 : ℝ) * s ^ 2) ≤ 4 := by
        have := mul_le_mul_of_nonneg_right hs_le (Real.exp_pos (-(1 / 4 : ℝ) * s ^ 2)).le
        have hcancel : (1 / 4 : ℝ) * s ^ 2 + -(1 / 4 : ℝ) * s ^ 2 = 0 := by ring
        rw [mul_assoc, ← Real.exp_add, hcancel, Real.exp_zero, mul_one] at this
        exact this
      have h2' : R * Real.exp (-(1 / 4 : ℝ) * s ^ 2) ≤ R := by
        have hle1 : Real.exp (-(1 / 4 : ℝ) * s ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg s])
        have hRnn : 0 ≤ R := by dsimp [R]; positivity
        nlinarith
      linarith
    rw [hexp_split]
    have hCnn : 0 ≤ Real.exp (R ^ 2 + (R + 1) ^ 2) * (‖v‖ * (‖b‖ * ‖x‖)) *
        Real.exp (-(1 / 4 : ℝ) * s ^ 2) := by positivity
    have hkey := mul_le_mul_of_nonneg_left hprod_le (show 0 ≤ 2 * (Real.exp (R ^ 2 + (R + 1) ^ 2) *
        (‖v‖ * (‖b‖ * ‖x‖)) * Real.exp (-(1 / 4 : ℝ) * s ^ 2)) by positivity)
    linarith
  have hF_int : Integrable (F z₀) := by
    refine ((integrable_norm_cexp_neg_sub_sq z₀).mul_const (‖v‖ * (‖b‖ * ‖x‖))).mono'
      ((by fun_prop : Continuous fun s : ℝ => Complex.exp (-((s : ℂ) - z₀) ^ 2)).mul hφ_cont).aestronglyMeasurable
      (ae_of_all _ fun s => by
        dsimp [F]
        rw [norm_mul, norm_cexp_neg_sub_sq]
        exact mul_le_mul_of_nonneg_left (hφ_bd s) (Real.exp_pos _).le)
  have hF'_meas : AEStronglyMeasurable (F' z₀) volume :=
    (((by fun_prop : Continuous fun s : ℝ =>
      2 * ((s : ℂ) - z₀) * Complex.exp (-((s : ℂ) - z₀) ^ 2)).mul hφ_cont)).aestronglyMeasurable
  have hF'_bd : ∀ᵐ s ∂volume, ∀ w ∈ Metric.ball z₀ 1, ‖F' w s‖ ≤ bound s := by
    refine ae_of_all _ fun s w hw => ?_
    have hdw : ‖w - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hwre : |w.re| ≤ R := by
      have h1 : |w.re - z₀.re| ≤ 1 :=
        (show |w.re - z₀.re| ≤ ‖w - z₀‖ by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z₀)).trans hdw.le
      have h2 : |w.re| ≤ |w.re - z₀.re| + |z₀.re| := by
        simpa [sub_add_cancel] using abs_add_le (w.re - z₀.re) z₀.re
      dsimp [R]; linarith [abs_nonneg z₀.im]
    have hwim : |w.im| ≤ R := by
      have h1 : |w.im - z₀.im| ≤ 1 :=
        (show |w.im - z₀.im| ≤ ‖w - z₀‖ by
          simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - z₀)).trans hdw.le
      have h2 : |w.im| ≤ |w.im - z₀.im| + |z₀.im| := by
        simpa [sub_add_cancel] using abs_add_le (w.im - z₀.im) z₀.im
      dsimp [R]; linarith [abs_nonneg z₀.re]
    have hwnorm : ‖w‖ ≤ R := by
      have h1 : ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
      have h2 : |w.re - z₀.re| ≤ 1 :=
        (show |w.re - z₀.re| ≤ ‖w - z₀‖ by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z₀)).trans hdw.le
      have h3 : |w.im - z₀.im| ≤ 1 :=
        (show |w.im - z₀.im| ≤ ‖w - z₀‖ by
          simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - z₀)).trans hdw.le
      have h4 : |w.re| ≤ |w.re - z₀.re| + |z₀.re| := by
        simpa [sub_add_cancel] using abs_add_le (w.re - z₀.re) z₀.re
      have h5 : |w.im| ≤ |w.im - z₀.im| + |z₀.im| := by
        simpa [sub_add_cancel] using abs_add_le (w.im - z₀.im) z₀.im
      dsimp [R]; linarith
    dsimp [F', bound]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, norm_cexp_neg_sub_sq]
    have hsub_le : ‖(s : ℂ) - w‖ ≤ |s| + R := by
      refine (norm_sub_le (s : ℂ) w).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith
    have hexp_le : Real.exp (w.im ^ 2 - (s - w.re) ^ 2) ≤
        Real.exp (R ^ 2 + (R + 1) ^ 2 - (1 / 2 : ℝ) * s ^ 2) := by
      apply Real.exp_le_exp.mpr
      have h1 : w.im ^ 2 ≤ R ^ 2 := by nlinarith [sq_abs w.im, abs_nonneg w.im, hwim]
      have h2 : w.re ^ 2 ≤ R ^ 2 := by nlinarith [sq_abs w.re, abs_nonneg w.re, hwre]
      have h3 : (1 / 2 : ℝ) * s ^ 2 - w.re ^ 2 ≤ (s - w.re) ^ 2 := by
        nlinarith [sq_nonneg (s / 2 - w.re)]
      have hRnn : 0 ≤ R := by dsimp [R]; positivity
      nlinarith
    refine mul_le_mul ?_ (hφ_bd s) (norm_nonneg _) (by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hsub_le zero_le_two) hexp_le
      (Real.exp_pos _).le (by positivity)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Eventually.of_forall fun w =>
      ((by fun_prop : Continuous fun s : ℝ => Complex.exp (-((s : ℂ) - w) ^ 2)).mul hφ_cont).aestronglyMeasurable)
    hF_int hF'_meas hF'_bd hbound_int (ae_of_all _ hderiv)).2.differentiableAt

private def gaussShiftBCF (β : ℝ) (hβ : 0 < β) (z : ℂ) : BoundedContinuousFunction ℝ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun u : ℝ => ((Real.sqrt Real.pi : ℝ) : ℂ) *
      Complex.exp (-Complex.I * z * (u : ℂ) / (β : ℂ) -
        ((u : ℂ) / (2 * (β : ℂ))) ^ 2))
    (by fun_prop)
    (Real.sqrt Real.pi * Real.exp (z.im ^ 2))
    (fun u => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
      have hre : (-Complex.I * z * (u : ℂ) / (β : ℂ) -
          ((u : ℂ) / (2 * (β : ℂ))) ^ 2).re = z.im * u / β - (u / (2 * β)) ^ 2 := by
        have h1 : -Complex.I * z * (u : ℂ) / (β : ℂ) =
            (-Complex.I * z) * (((u / β : ℝ) : ℂ)) := by push_cast; ring
        have h2 : ((u : ℂ) / (2 * (β : ℂ))) ^ 2 = ((((u / (2 * β)) ^ 2 : ℝ) : ℂ)) := by
          push_cast; ring
        rw [Complex.sub_re, h1, h2, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, Complex.mul_re, Complex.neg_re, Complex.neg_im,
          Complex.I_re, Complex.I_im]
        ring
      rw [hre]
      have hdiv : z.im * u / β = 2 * z.im * (u / (2 * β)) := by
        field_simp [hβ.ne']
      nlinarith [sq_nonneg (z.im - u / (2 * β)), hdiv])

private theorem integral_cexp_shift_fourier (β : ℝ) (hβ : 0 < β) (z : ℂ) (u : ℝ) :
    ∫ s : ℝ, Complex.exp (-((s : ℂ) - z) ^ 2) *
        Complex.exp (-Complex.I * (s : ℂ) * (u : ℂ) / (β : ℂ)) =
      gaussShiftBCF β hβ z u := by
  have hfun : (fun s : ℝ => Complex.exp (-((s : ℂ) - z) ^ 2) *
        Complex.exp (-Complex.I * (s : ℂ) * (u : ℂ) / (β : ℂ))) =
      fun s : ℝ => Complex.exp ((-1 : ℂ) * (s : ℂ) ^ 2 +
        (2 * z - Complex.I * (u : ℂ) / (β : ℂ)) * (s : ℂ) + (-z ^ 2)) := by
    funext s
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hfun, integral_cexp_quadratic (by simp : (-1 : ℂ).re < 0)]
  change ((Real.pi : ℂ) / -(-1 : ℂ)) ^ (1 / 2 : ℂ) * _ =
    ((Real.sqrt Real.pi : ℝ) : ℂ) * _
  have hpi : ((Real.pi : ℂ) / -(-1 : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt Real.pi : ℝ) : ℂ) := by
    rw [neg_neg, div_one, Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    push_cast
    rfl
  rw [hpi]
  congr 2
  have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  field_simp [hβC]
  linear_combination 4 * (u : ℂ) ^ 2 * Complex.I_sq

private theorem norm_expFun (t u : ℝ) : ‖expFun t u‖ = 1 := by
  simp only [expFun, Complex.norm_exp]
  have hre : (Complex.I * (t : ℂ) * (u : ℂ)).re = 0 := by
    simp [Complex.mul_re]
  rw [hre, Real.exp_zero]

private theorem integral_offDiag_mul
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : BorelPVM H) (φ : ℝ → ℂ) (ψ : ℝ → ℝ → ℂ)
    (x y : H) (c : ℂ) (g : ℝ → ℂ)
    (hint : ∀ v : H, Integrable (fun s : ℝ => φ s * ∫ u : ℝ, ψ s u ∂(BorelPVM.scalarPVMMeasureB E v)))
    (hfub : ∀ v : H, ∫ s : ℝ, φ s * (∫ u : ℝ, ψ s u ∂(BorelPVM.scalarPVMMeasureB E v)) =
      c * ∫ u : ℝ, g u ∂(BorelPVM.scalarPVMMeasureB E v)) :
    ∫ s : ℝ, φ s * BorelPVM.offDiagIntegralB E (ψ s) x y =
      c * BorelPVM.offDiagIntegralB E g x y := by
  let F (v : H) : ℝ → ℂ := fun s => φ s * ∫ u : ℝ, ψ s u ∂(BorelPVM.scalarPVMMeasureB E v)
  have hreorg : (fun s : ℝ => φ s * BorelPVM.offDiagIntegralB E (ψ s) x y) =
      fun s : ℝ => ((F (x + y) s - F (x - y) s) +
        (F (x - Complex.I • y) s - F (x + Complex.I • y) s) * Complex.I) / 4 := by
    funext s; dsimp [F, BorelPVM.offDiagIntegralB]; ring
  rw [hreorg, integral_div]
  have h12 : Integrable (fun s => F (x + y) s - F (x - y) s) := (hint _).sub (hint _)
  have h34 : Integrable (fun s => F (x - Complex.I • y) s - F (x + Complex.I • y) s) :=
    (hint _).sub (hint _)
  rw [integral_add h12 (h34.mul_const Complex.I),
    integral_sub (hint _) (hint _), integral_mul_const,
    integral_sub (hint _) (hint _)]
  dsimp [F, BorelPVM.offDiagIntegralB]
  rw [hfub, hfub, hfub, hfub]
  ring

private theorem smearOp_xi_eq_calculus
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (G : StronglyContUnitaryGroup H)
    {β : ℝ} (hβ : 0 < β) {xi : H} (hfix : ∀ s : ℝ, (G.U s).toClm xi = xi)
    (b : H →L[ℂ] H) (z : ℂ) :
    let E := stoneSpectralPVMB (stonesEquivB.symm (rescaledUnitaryGroup G (-β)))
    smearOp G b z xi = (borelRealSpectralCalculus E).calculus (gaussShiftBCF β hβ z) (b xi) := by
  intro E
  let V := rescaledUnitaryGroup G (-β)
  have hstone : BorelPVM.stoneGroupB E = V := stonesEquivB.apply_symm_apply V
  have hGU (s : ℝ) : (G.U s).toClm = ((BorelPVM.stoneGroupB E).U (-s / β)).toClm := by
    rw [hstone]
    change (G.U s).toClm = (G.U (-β * (-s / β))).toClm
    have hs : -β * (-s / β) = s := by field_simp [hβ.ne']
    rw [hs]
  apply ext_inner_left ℂ
  intro w
  change inner ℂ w (∫ s : ℝ, Complex.exp (-((s : ℂ) - z) ^ 2) •
      ((G.U s).toClm (b ((G.U (-s)).toClm xi)))) =
    inner ℂ w (BorelPVM.offDiagOpB E (gaussShiftBCF β hβ z) _ _ (b xi))
  rw [← integral_inner (integrable_smear_integrand G b z xi), BorelPVM.offDiagOpB_inner]
  have hstep (s : ℝ) :
      inner ℂ w (Complex.exp (-((s : ℂ) - z) ^ 2) • ((G.U s).toClm (b ((G.U (-s)).toClm xi)))) =
        Complex.exp (-((s : ℂ) - z) ^ 2) *
          BorelPVM.offDiagIntegralB E (expFun (-s / β)) w (b xi) := by
    rw [inner_smul_right, hfix (-s), hGU s, BorelPVM.stoneGroupB_U_toClm_eq_offDiagOpB,
      BorelPVM.offDiagOpB_inner]
  simp_rw [hstep]
  have hfub (y : H) :
      ∫ s : ℝ, Complex.exp (-((s : ℂ) - z) ^ 2) *
          (∫ u : ℝ, expFun (-s / β) u ∂(BorelPVM.scalarPVMMeasureB E y)) =
        (1 : ℂ) * ∫ u : ℝ, gaussShiftBCF β hβ z u ∂(BorelPVM.scalarPVMMeasureB E y) := by
    rw [one_mul]
    let μ := BorelPVM.scalarPVMMeasureB E y
    have hpull : (fun s : ℝ => Complex.exp (-((s : ℂ) - z) ^ 2) *
        (∫ u : ℝ, expFun (-s / β) u ∂μ)) =
        fun s : ℝ => ∫ u : ℝ, Complex.exp (-((s : ℂ) - z) ^ 2) * expFun (-s / β) u ∂μ := by
      funext s; rw [integral_const_mul]
    rw [hpull]
    have hprod : Integrable (Function.uncurry fun s u : ℝ =>
        Complex.exp (-((s : ℂ) - z) ^ 2) * expFun (-s / β) u) (volume.prod μ) := by
      have hdom : Integrable (Function.uncurry fun s _ : ℝ =>
          Real.exp (z.im ^ 2 - (s - z.re) ^ 2)) (volume.prod μ) :=
        ((integrable_norm_cexp_neg_sub_sq z).mul_prod (integrable_const (1 : ℝ))).congr
          (ae_of_all _ fun p => mul_one _)
      refine hdom.mono' ?_ (ae_of_all _ fun p => ?_)
      · have hc : Continuous (fun p : ℝ × ℝ =>
            Complex.exp (-((p.1 : ℂ) - z) ^ 2) *
              Complex.exp (Complex.I * ((-p.1 / β : ℝ) : ℂ) * (p.2 : ℂ))) := by fun_prop
        exact hc.aestronglyMeasurable
      · dsimp [Function.uncurry]
        rw [norm_mul, norm_cexp_neg_sub_sq, norm_expFun, mul_one]
    rw [integral_integral_swap hprod]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    have hexp_eq : (fun s : ℝ => Complex.exp (-((s : ℂ) - z) ^ 2) * expFun (-s / β) u) =
        fun s : ℝ => Complex.exp (-((s : ℂ) - z) ^ 2) *
          Complex.exp (-Complex.I * (s : ℂ) * (u : ℂ) / (β : ℂ)) := by
      funext s
      have h1 : expFun (-s / β) u = Complex.exp (-Complex.I * (s : ℂ) * (u : ℂ) / (β : ℂ)) := by
        change Complex.exp (Complex.I * ((-s / β : ℝ) : ℂ) * (u : ℂ)) = _
        congr 1; push_cast; ring
      rw [h1]
    rw [hexp_eq, integral_cexp_shift_fourier β hβ z u]
  have hint_sc (y : H) : Integrable (fun s : ℝ =>
      Complex.exp (-((s : ℂ) - z) ^ 2) *
        (∫ u : ℝ, expFun (-s / β) u ∂(BorelPVM.scalarPVMMeasureB E y))) := by
    have hcont_in : Continuous (fun s : ℝ =>
        ∫ u : ℝ, expFun (-s / β) u ∂(BorelPVM.scalarPVMMeasureB E y)) := by
      have hc (s : ℝ) : ∫ u : ℝ, expFun (-s / β) u ∂(BorelPVM.scalarPVMMeasureB E y) =
          inner ℂ y (((BorelPVM.stoneGroupB E).U (-s / β)).toClm y) := by
        rw [BorelPVM.stoneGroupB_U_toClm_eq_offDiagOpB, BorelPVM.inner_offDiagOpB_self]
      simp_rw [hc]
      exact continuous_const.inner
        (((BorelPVM.stoneGroupB E).strong_continuity y).comp (continuous_neg.div_const β))
    refine ((integrable_norm_cexp_neg_sub_sq z).mul_const (1 * ‖y‖ ^ 2)).mono'
      ((by fun_prop : Continuous fun s : ℝ => Complex.exp (-((s : ℂ) - z) ^ 2)).mul
        hcont_in).aestronglyMeasurable
      (ae_of_all _ fun s => by
        rw [norm_mul, norm_cexp_neg_sub_sq]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact BorelPVM.norm_integral_scalarPVMMeasureB_le E y
          (fun u => le_of_eq (norm_expFun (-s / β) u)))
  simpa only [one_mul] using
    integral_offDiag_mul E (fun s => Complex.exp (-((s : ℂ) - z) ^ 2))
      (fun s => expFun (-s / β)) w (b xi) 1 (gaussShiftBCF β hβ z) hint_sc hfub

private theorem proj_Icc_tendsto_self_aux
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : BorelPVM H) (x : H) :
    Tendsto (fun n : ℕ => (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm x)
      atTop (𝓝 x) := by
  have h := BorelPVM.offDiagOpB_tendsto_strong E
    (g := fun n u => (Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) u)
    (G := fun _ => (1 : ℂ)) (C := 1)
    (fun n => measurable_const.indicator measurableSet_Icc)
    (fun n u => by
      by_cases hu : u ∈ Icc (-(n : ℝ)) n <;> simp [indicator_of_mem, indicator_of_notMem, hu])
    measurable_const (fun _ => by simp)
    (fun u => by
      obtain ⟨N, hN⟩ := exists_nat_ge |u|
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      rw [indicator_of_mem (abs_le.mp (hN.trans (Nat.cast_le.mpr hn)))]) x
  rw [BorelPVM.offDiagOpB_one, _root_.one_apply_eq_self] at h
  refine h.congr fun n => ?_
  rw [BorelPVM.offDiagOpB_indicator]

private theorem cauchy_gaussian_strip_eq {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε)
    {F : ℂ → ℂ}
    (hcont : ContinuousOn F {z : ℂ | 0 ≤ z.im ∧ z.im ≤ β})
    (hdiff : ∀ z : ℂ, 0 < z.im → z.im < β → DifferentiableAt ℂ F z)
    (hbdd : ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ β → ‖F z‖ ≤ C) :
    ∫ s : ℝ, F (s : ℂ) * Complex.exp (-(ε : ℂ) * (s : ℂ) ^ 2) =
      ∫ s : ℝ, F ((s : ℂ) + (β : ℂ) * Complex.I) *
        Complex.exp (-(ε : ℂ) * ((s : ℂ) + (β : ℂ) * Complex.I) ^ 2) := by
  obtain ⟨C, hC⟩ := hbdd
  have hCnn : 0 ≤ C := (norm_nonneg (F 0)).trans (hC 0 (by simp) (by simpa using hβ.le))
  let g : ℂ → ℂ := fun z => F z * Complex.exp (-(ε : ℂ) * z ^ 2)
  have hg_norm (z : ℂ) (hz0 : 0 ≤ z.im) (hzβ : z.im ≤ β) :
      ‖g z‖ ≤ C * Real.exp (ε * β ^ 2) * Real.exp (-ε * z.re ^ 2) := by
    dsimp [g]
    rw [norm_mul, Complex.norm_exp]
    have hre : (-(ε : ℂ) * z ^ 2).re = ε * z.im ^ 2 - ε * z.re ^ 2 := by
      simp only [sq, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, neg_zero, sub_zero, zero_sub]
      ring
    rw [hre, mul_assoc, ← Real.exp_add]
    refine mul_le_mul (hC z hz0 hzβ) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hCnn
    have hsq : z.im ^ 2 ≤ β ^ 2 := by nlinarith
    nlinarith
  have hg_cont : ContinuousOn g {z : ℂ | 0 ≤ z.im ∧ z.im ≤ β} :=
    hcont.mul (by fun_prop : Continuous fun z : ℂ => Complex.exp (-(ε : ℂ) * z ^ 2)).continuousOn
  have hg_diff : ∀ z : ℂ, 0 < z.im → z.im < β → DifferentiableAt ℂ g z := fun z h1 h2 =>
    (hdiff z h1 h2).mul (by fun_prop)
  have hbot_int : Integrable (fun s : ℝ => g (s : ℂ)) := by
    have hdom : Integrable (fun s : ℝ => C * Real.exp (ε * β ^ 2) * Real.exp (-ε * s ^ 2)) :=
      (integrable_exp_neg_mul_sq hε).const_mul _
    refine hdom.mono' (hg_cont.comp_continuous Complex.continuous_ofReal
      (fun s => ⟨by simp, by simpa using hβ.le⟩)).aestronglyMeasurable
      (ae_of_all _ fun s => by simpa using hg_norm (s : ℂ) (by simp) (by simpa using hβ.le))
  have htop_int : Integrable (fun s : ℝ => g ((s : ℂ) + (β : ℂ) * Complex.I)) := by
    have hdom : Integrable (fun s : ℝ => C * Real.exp (ε * β ^ 2) * Real.exp (-ε * s ^ 2)) :=
      (integrable_exp_neg_mul_sq hε).const_mul _
    refine hdom.mono' (hg_cont.comp_continuous
      (Complex.continuous_ofReal.add continuous_const)
      (fun s => ⟨by simp [hβ.le], by simp⟩)).aestronglyMeasurable
      (ae_of_all _ fun s => by
        simpa using hg_norm ((s : ℂ) + (β : ℂ) * Complex.I) (by simp [hβ.le]) (by simp))
  have hrect (R : ℝ) (hR : 0 < R) :
      (∫ x in (-R)..R, g (x : ℂ)) - (∫ x in (-R)..R, g ((x : ℂ) + (β : ℂ) * Complex.I)) =
        Complex.I * (∫ y in (0 : ℝ)..β, g ((-R : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (0 : ℝ)..β, g ((R : ℂ) + (y : ℂ) * Complex.I)) := by
    have hsub : Set.uIcc (-R) R ×ℂ Set.uIcc (0 : ℝ) β ⊆ {z : ℂ | 0 ≤ z.im ∧ z.im ≤ β} := by
      intro z hz
      rw [Set.uIcc_of_le hβ.le] at hz
      exact hz.2
    have hI := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn g
      (-R : ℂ) ((R : ℂ) + (β : ℂ) * Complex.I)
      (hg_cont.mono (by
        intro z hz
        simp only [Complex.mem_reProdIm, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im,
          Complex.ofReal_im, Complex.mul_im, mul_one, zero_add, Complex.neg_re,
          Complex.neg_im, neg_zero] at hz
        rw [Set.uIcc_of_le hβ.le] at hz
        exact hz.2))
      (fun z hz => by
        simp only [Complex.mem_reProdIm, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im,
          Complex.ofReal_im, Complex.mul_im, mul_one, zero_add, Complex.neg_re,
          Complex.neg_im, neg_zero, min_eq_left hβ.le, max_eq_right hβ.le] at hz
        exact (hg_diff z hz.2.1 hz.2.2).differentiableWithinAt)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      mul_zero, sub_zero, add_zero, Complex.add_im, Complex.ofReal_im, Complex.mul_im, mul_one,
      zero_add, Complex.neg_re, Complex.neg_im, neg_zero, Complex.ofReal_zero, zero_mul,
      Complex.ofReal_neg, smul_eq_mul] at hI
    linear_combination hI
  have hvert (sgn : ℝ) (hsgn : |sgn| = 1) :
      Tendsto (fun R : ℝ => ∫ y in (0 : ℝ)..β, g (((sgn * R : ℝ) : ℂ) + (y : ℂ) * Complex.I))
        atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd (R : ℝ) :
        ‖∫ y in (0 : ℝ)..β, g (((sgn * R : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          (C * Real.exp (ε * β ^ 2) * β) * Real.exp (-ε * R ^ 2) := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := β)
        (f := fun y : ℝ => g (((sgn * R : ℝ) : ℂ) + (y : ℂ) * Complex.I))
        (C := C * Real.exp (ε * β ^ 2) * Real.exp (-ε * R ^ 2))
        (fun y hy => by
          rw [Set.uIoc_of_le hβ.le] at hy
          have h := hg_norm (((sgn * R : ℝ) : ℂ) + (y : ℂ) * Complex.I)
            (by simp [hy.1.le]) (by simp [hy.2])
          have hre : (((sgn * R : ℝ) : ℂ) + (y : ℂ) * Complex.I).re ^ 2 = R ^ 2 := by
            simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
              Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
            have hsq : sgn ^ 2 = 1 := by rw [← sq_abs, hsgn, one_pow]
            calc (sgn * R) ^ 2 = sgn ^ 2 * R ^ 2 := by ring
              _ = R ^ 2 := by rw [hsq, one_mul]
          rwa [hre] at h)
      rw [sub_zero, abs_of_pos hβ] at h1
      linarith
    have hlim : Tendsto (fun R : ℝ => (C * Real.exp (ε * β ^ 2) * β) * Real.exp (-ε * R ^ 2))
        atTop (𝓝 0) := by
      have hquad : Tendsto (fun R : ℝ => -ε * R ^ 2) atTop atBot := by
        have hsq : Tendsto (fun R : ℝ => R ^ 2) atTop atTop :=
          (tendsto_pow_atTop (by decide : 2 ≠ 0))
        exact Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hε) hsq
      have hexp := Real.tendsto_exp_atBot.comp hquad
      simpa using hexp.const_mul (C * Real.exp (ε * β ^ 2) * β)
    exact squeeze_zero (fun _ => norm_nonneg _) hbd hlim
  have hlhs_t : Tendsto (fun R : ℝ =>
      (∫ x in (-R)..R, g (x : ℂ)) - (∫ x in (-R)..R, g ((x : ℂ) + (β : ℂ) * Complex.I)))
      atTop (𝓝 ((∫ s : ℝ, g (s : ℂ)) - (∫ s : ℝ, g ((s : ℂ) + (β : ℂ) * Complex.I)))) :=
    (intervalIntegral_tendsto_integral hbot_int tendsto_neg_atTop_atBot tendsto_id).sub
      (intervalIntegral_tendsto_integral htop_int tendsto_neg_atTop_atBot tendsto_id)
  have hrhs_t : Tendsto (fun R : ℝ =>
      Complex.I * (∫ y in (0 : ℝ)..β, g ((-R : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y in (0 : ℝ)..β, g ((R : ℂ) + (y : ℂ) * Complex.I))) atTop (𝓝 0) := by
    have hneg := ((hvert (-1) (by norm_num)).congr fun R =>
      intervalIntegral.integral_congr fun y _ => by
        have h : ((-1 * R : ℝ) : ℂ) = (-R : ℂ) := by push_cast; ring
        rw [h]).const_mul Complex.I
    have hpos := ((hvert 1 (by norm_num)).congr fun R =>
      intervalIntegral.integral_congr fun y _ => by
        have h : ((1 * R : ℝ) : ℂ) = (R : ℂ) := by push_cast; ring
        rw [h]).const_mul Complex.I
    simpa using hneg.sub hpos
  have heq_ev : (fun R : ℝ =>
      (∫ x in (-R)..R, g (x : ℂ)) - (∫ x in (-R)..R, g ((x : ℂ) + (β : ℂ) * Complex.I))) =ᶠ[atTop]
      (fun R : ℝ =>
        Complex.I * (∫ y in (0 : ℝ)..β, g ((-R : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (0 : ℝ)..β, g ((R : ℂ) + (y : ℂ) * Complex.I))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact hrect R hR
  exact sub_eq_zero.mp (tendsto_nhds_unique (hlhs_t.congr' heq_ev) hrhs_t)

private def boundedSpecPhi (β ε : ℝ) (hβ : 0 < β) (hε : 0 < ε) : BoundedContinuousFunction ℝ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun u : ℝ => ((Real.exp (-(u ^ 2) / (4 * ε * β ^ 2)) : ℝ) : ℂ))
    (by fun_prop) 1
    (fun u => by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg u))
        (by positivity)))

private theorem boundedSpecPsi_exp_le (β ε : ℝ) (hβ : 0 < β) (hε : 0 < ε) (u : ℝ) :
    Real.exp (u - u ^ 2 / (4 * ε * β ^ 2)) ≤ Real.exp (ε * β ^ 2) := by
  apply Real.exp_le_exp.mpr
  have hsq : 0 ≤ (u / (2 * β * Real.sqrt ε) - Real.sqrt ε * β) ^ 2 := sq_nonneg _
  have hne : 2 * β * Real.sqrt ε ≠ 0 := by positivity
  have hsqε : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
  have hid : ε * β ^ 2 - (u - u ^ 2 / (4 * ε * β ^ 2)) =
      (u / (2 * β * Real.sqrt ε) - Real.sqrt ε * β) ^ 2 := by
    have h1 : (u / (2 * β * Real.sqrt ε) - Real.sqrt ε * β) ^ 2 =
        u ^ 2 / (4 * β ^ 2 * Real.sqrt ε ^ 2) - u + Real.sqrt ε ^ 2 * β ^ 2 := by
      field_simp [hne]; ring
    rw [h1, hsqε]
    field_simp [hε.ne', hβ.ne']
    ring
  linarith

private def boundedSpecPsi (β ε : ℝ) (hβ : 0 < β) (hε : 0 < ε) : BoundedContinuousFunction ℝ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun u : ℝ => ((Real.exp (u - u ^ 2 / (4 * ε * β ^ 2)) : ℝ) : ℂ))
    (by fun_prop) (Real.exp (ε * β ^ 2))
    (fun u => by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact boundedSpecPsi_exp_le β ε hβ hε u)

private theorem boundedSpec_bot_integral
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H]
    (G : StronglyContUnitaryGroup H) {β : ℝ} (hβ : 0 < β) {xi : H}
    (hfix : ∀ s : ℝ, (G.U s).toClm xi = xi) (ε : ℝ) (hε : 0 < ε)
    (a b : H →L[ℂ] H) :
    let E := stoneSpectralPVMB (stonesEquivB.symm (rescaledUnitaryGroup G (-β)))
    let D_V := borelRealSpectralCalculus E
    ∫ s : ℝ, inner ℂ xi ((a * ((G.U s).toClm * b * (G.U (-s)).toClm)) xi) *
        Complex.exp (-(ε : ℂ) * (s : ℂ) ^ 2) =
      ((Real.sqrt (Real.pi / ε) : ℝ) : ℂ) *
        inner ℂ ((star a) xi) (D_V.calculus (boundedSpecPhi β ε hβ hε) (b xi)) := by
  intro E D_V
  let V := rescaledUnitaryGroup G (-β)
  have hstone : BorelPVM.stoneGroupB E = V := stonesEquivB.apply_symm_apply V
  have hGU (s : ℝ) : (G.U s).toClm = ((BorelPVM.stoneGroupB E).U (-s / β)).toClm := by
    rw [hstone]
    change (G.U s).toClm = (G.U (-β * (-s / β))).toClm
    have hs : -β * (-s / β) = s := by field_simp [hβ.ne']
    rw [hs]
  have h1 : ∀ s : ℝ,
      inner ℂ xi ((a * ((G.U s).toClm * b * (G.U (-s)).toClm)) xi) *
          Complex.exp (-(ε : ℂ) * (s : ℂ) ^ 2) =
        Complex.exp (-(ε : ℂ) * (s : ℂ) ^ 2) *
          BorelPVM.offDiagIntegralB E (expFun (-s / β)) ((star a) xi) (b xi) := by
    intro s
    rw [mul_comm]
    congr 1
    change inner ℂ xi (a ((G.U s).toClm (b ((G.U (-s)).toClm xi)))) = _
    rw [hfix (-s), ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, hGU s,
      BorelPVM.stoneGroupB_U_toClm_eq_offDiagOpB, BorelPVM.offDiagOpB_inner]
  simp_rw [h1]
  change _ = ((Real.sqrt (Real.pi / ε) : ℝ) : ℂ) *
    inner ℂ ((star a) xi) (BorelPVM.offDiagOpB E (boundedSpecPhi β ε hβ hε) _ _ (b xi))
  rw [BorelPVM.offDiagOpB_inner]
  have hfub (y : H) :
      ∫ s : ℝ, Complex.exp (-(ε : ℂ) * (s : ℂ) ^ 2) *
          (∫ u : ℝ, expFun (-s / β) u ∂(BorelPVM.scalarPVMMeasureB E y)) =
        ((Real.sqrt (Real.pi / ε) : ℝ) : ℂ) *
          ∫ u : ℝ, boundedSpecPhi β ε hβ hε u ∂(BorelPVM.scalarPVMMeasureB E y) := by
    let μ := BorelPVM.scalarPVMMeasureB E y
    have hpull : (fun s : ℝ => Complex.exp (-(ε : ℂ) * (s : ℂ) ^ 2) *
        (∫ u : ℝ, expFun (-s / β) u ∂μ)) =
        fun s : ℝ => ∫ u : ℝ, Complex.exp (-(ε : ℂ) * (s : ℂ) ^ 2) * expFun (-s / β) u ∂μ := by
      funext s; rw [integral_const_mul]
    rw [hpull, ← integral_const_mul]
    have hprod : Integrable (Function.uncurry fun s u : ℝ =>
        Complex.exp (-(ε : ℂ) * (s : ℂ) ^ 2) * expFun (-s / β) u) (volume.prod μ) := by
      have hdom : Integrable (Function.uncurry fun s _ : ℝ =>
          Real.exp (-ε * s ^ 2)) (volume.prod μ) :=
        ((integrable_exp_neg_mul_sq hε).mul_prod (integrable_const (1 : ℝ))).congr
          (ae_of_all _ fun p => mul_one _)
      refine hdom.mono' ?_ (ae_of_all _ fun p => ?_)
      · exact (by fun_prop : Continuous fun p : ℝ × ℝ =>
          Complex.exp (-(ε : ℂ) * (p.1 : ℂ) ^ 2) *
            Complex.exp (Complex.I * ((-p.1 / β : ℝ) : ℂ) * (p.2 : ℂ))).aestronglyMeasurable
      · dsimp [Function.uncurry]
        rw [norm_mul, norm_expFun, mul_one, Complex.norm_exp]
        have hre : (-(ε : ℂ) * (p.1 : ℂ) ^ 2).re = -ε * p.1 ^ 2 := by
          rw [← Complex.ofReal_neg, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
        rw [hre]
    rw [integral_integral_swap hprod]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    have hfn : (fun s : ℝ => Complex.exp (-(ε : ℂ) * (s : ℂ) ^ 2) * expFun (-s / β) u) =
        fun s : ℝ => Complex.exp ((-(ε : ℂ)) * (s : ℂ) ^ 2 +
          (-Complex.I * (u : ℂ) / (β : ℂ)) * (s : ℂ) + 0) := by
      funext s
      dsimp only [expFun]
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hfn, integral_cexp_quadratic (by simpa using neg_lt_zero.mpr hε)]
    have hpre : ((Real.pi : ℂ) / -(-(ε : ℂ))) ^ (1 / 2 : ℂ) =
        ((Real.sqrt (Real.pi / ε) : ℝ) : ℂ) := by
      rw [neg_neg, ← Complex.ofReal_div, Real.sqrt_eq_rpow,
        Complex.ofReal_cpow (by positivity)]
      push_cast; rfl
    have hexp_eq : Complex.exp (0 - (-Complex.I * (u : ℂ) / (β : ℂ)) ^ 2 / (4 * (-(ε : ℂ)))) =
        ((Real.exp (-(u ^ 2) / (4 * ε * β ^ 2)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
      have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
      push_cast
      have hI2 : (-Complex.I * (u : ℂ) / (β : ℂ)) ^ 2 = -((u : ℂ) ^ 2 / (β : ℂ) ^ 2) := by
        have : (-Complex.I) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
        calc (-Complex.I * (u : ℂ) / (β : ℂ)) ^ 2 = (-Complex.I) ^ 2 * ((u : ℂ) ^ 2 / (β : ℂ) ^ 2) := by ring
          _ = -((u : ℂ) ^ 2 / (β : ℂ) ^ 2) := by rw [this]; ring
      rw [hI2]
      field_simp [hβC, hεC]
      ring
    change ((Real.pi : ℂ) / -(-(ε : ℂ))) ^ (1 / 2 : ℂ) *
        Complex.exp (0 - (-Complex.I * (u : ℂ) / (β : ℂ)) ^ 2 / (4 * (-(ε : ℂ)))) =
      ((Real.sqrt (Real.pi / ε) : ℝ) : ℂ) * ((Real.exp (-(u ^ 2) / (4 * ε * β ^ 2)) : ℝ) : ℂ)
    rw [hpre, hexp_eq]
  have hint_sc (y : H) : Integrable (fun s : ℝ =>
      Complex.exp (-(ε : ℂ) * (s : ℂ) ^ 2) *
        (∫ u : ℝ, expFun (-s / β) u ∂(BorelPVM.scalarPVMMeasureB E y))) := by
    have hcont_in : Continuous (fun s : ℝ =>
        ∫ u : ℝ, expFun (-s / β) u ∂(BorelPVM.scalarPVMMeasureB E y)) := by
      have hc (s : ℝ) : ∫ u : ℝ, expFun (-s / β) u ∂(BorelPVM.scalarPVMMeasureB E y) =
          inner ℂ y (((BorelPVM.stoneGroupB E).U (-s / β)).toClm y) := by
        rw [BorelPVM.stoneGroupB_U_toClm_eq_offDiagOpB, BorelPVM.inner_offDiagOpB_self]
      simp_rw [hc]
      exact continuous_const.inner
        (((BorelPVM.stoneGroupB E).strong_continuity y).comp (continuous_neg.div_const β))
    refine ((integrable_exp_neg_mul_sq hε).mul_const (1 * ‖y‖ ^ 2)).mono'
      ((by fun_prop : Continuous fun s : ℝ => Complex.exp (-(ε : ℂ) * (s : ℂ) ^ 2)).mul
        hcont_in).aestronglyMeasurable
      (ae_of_all _ fun s => by
        rw [norm_mul, Complex.norm_exp]
        have hre : (-(ε : ℂ) * (s : ℂ) ^ 2).re = -ε * s ^ 2 := by
          rw [← Complex.ofReal_neg, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
        rw [hre]
        exact mul_le_mul_of_nonneg_left
          (BorelPVM.norm_integral_scalarPVMMeasureB_le E y
            (fun u => le_of_eq (norm_expFun (-s / β) u))) (Real.exp_pos _).le)
  exact integral_offDiag_mul E (fun s => Complex.exp (-(ε : ℂ) * (s : ℂ) ^ 2))
    (fun s => expFun (-s / β)) ((star a) xi) (b xi)
    ((Real.sqrt (Real.pi / ε) : ℝ) : ℂ) (boundedSpecPhi β ε hβ hε) hint_sc hfub

private theorem boundedSpec_top_integral
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H]
    (G : StronglyContUnitaryGroup H) {β : ℝ} (hβ : 0 < β) {xi : H}
    (hfix : ∀ s : ℝ, (G.U s).toClm xi = xi) (ε : ℝ) (hε : 0 < ε)
    (a b : H →L[ℂ] H) :
    let E := stoneSpectralPVMB (stonesEquivB.symm (rescaledUnitaryGroup G (-β)))
    let D_V := borelRealSpectralCalculus E
    ∫ s : ℝ, inner ℂ xi ((((G.U s).toClm * b * (G.U (-s)).toClm) * a) xi) *
        Complex.exp (-(ε : ℂ) * ((s : ℂ) + (β : ℂ) * Complex.I) ^ 2) =
      ((Real.sqrt (Real.pi / ε) : ℝ) : ℂ) *
        inner ℂ ((star b) xi) (D_V.calculus (boundedSpecPsi β ε hβ hε) (a xi)) := by
  intro E D_V
  let V := rescaledUnitaryGroup G (-β)
  have hstone : BorelPVM.stoneGroupB E = V := stonesEquivB.apply_symm_apply V
  have hGU (s : ℝ) : (G.U s).toClm = ((BorelPVM.stoneGroupB E).U (-s / β)).toClm := by
    rw [hstone]
    change (G.U s).toClm = (G.U (-β * (-s / β))).toClm
    have hs : -β * (-s / β) = s := by field_simp [hβ.ne']
    rw [hs]
  have h1 : ∀ s : ℝ,
      inner ℂ xi ((((G.U s).toClm * b * (G.U (-s)).toClm) * a) xi) *
          Complex.exp (-(ε : ℂ) * ((s : ℂ) + (β : ℂ) * Complex.I) ^ 2) =
        Complex.exp (-(ε : ℂ) * ((s : ℂ) + (β : ℂ) * Complex.I) ^ 2) *
          BorelPVM.offDiagIntegralB E (expFun (s / β)) ((star b) xi) (a xi) := by
    intro s
    rw [mul_comm]
    congr 1
    change inner ℂ xi ((G.U s).toClm (b ((G.U (-s)).toClm (a xi)))) = _
    have hstep : inner ℂ xi ((G.U s).toClm (b ((G.U (-s)).toClm (a xi)))) =
        inner ℂ ((star b) xi) ((G.U (-s)).toClm (a xi)) := by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        unitaryGroup_star G s, hfix (-s), ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint]
    rw [hstep, hGU (-s), neg_neg, BorelPVM.stoneGroupB_U_toClm_eq_offDiagOpB,
      BorelPVM.offDiagOpB_inner]
  simp_rw [h1]
  change _ = ((Real.sqrt (Real.pi / ε) : ℝ) : ℂ) *
    inner ℂ ((star b) xi) (BorelPVM.offDiagOpB E (boundedSpecPsi β ε hβ hε) _ _ (a xi))
  rw [BorelPVM.offDiagOpB_inner]
  have hnorm_top (s : ℝ) :
      ‖Complex.exp (-(ε : ℂ) * ((s : ℂ) + (β : ℂ) * Complex.I) ^ 2)‖ =
        Real.exp (ε * β ^ 2) * Real.exp (-ε * s ^ 2) := by
    rw [Complex.norm_exp, ← Real.exp_add]
    congr 1
    have hre : (-(ε : ℂ) * ((s : ℂ) + (β : ℂ) * Complex.I) ^ 2).re =
        ε * β ^ 2 + -ε * s ^ 2 := by
      simp only [sq, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.I_re,
        Complex.I_im, zero_mul, neg_zero, sub_zero, mul_zero, mul_one, add_zero, zero_add]
      ring
    exact hre
  have hfub (y : H) :
      ∫ s : ℝ, Complex.exp (-(ε : ℂ) * ((s : ℂ) + (β : ℂ) * Complex.I) ^ 2) *
          (∫ u : ℝ, expFun (s / β) u ∂(BorelPVM.scalarPVMMeasureB E y)) =
        ((Real.sqrt (Real.pi / ε) : ℝ) : ℂ) *
          ∫ u : ℝ, boundedSpecPsi β ε hβ hε u ∂(BorelPVM.scalarPVMMeasureB E y) := by
    let μ := BorelPVM.scalarPVMMeasureB E y
    have hpull : (fun s : ℝ => Complex.exp (-(ε : ℂ) * ((s : ℂ) + (β : ℂ) * Complex.I) ^ 2) *
        (∫ u : ℝ, expFun (s / β) u ∂μ)) =
        fun s : ℝ => ∫ u : ℝ, Complex.exp (-(ε : ℂ) * ((s : ℂ) + (β : ℂ) * Complex.I) ^ 2) *
          expFun (s / β) u ∂μ := by
      funext s; rw [integral_const_mul]
    rw [hpull, ← integral_const_mul]
    have hprod : Integrable (Function.uncurry fun s u : ℝ =>
        Complex.exp (-(ε : ℂ) * ((s : ℂ) + (β : ℂ) * Complex.I) ^ 2) * expFun (s / β) u)
        (volume.prod μ) := by
      have hdom : Integrable (Function.uncurry fun s _ : ℝ =>
          Real.exp (ε * β ^ 2) * Real.exp (-ε * s ^ 2)) (volume.prod μ) :=
        (((integrable_exp_neg_mul_sq hε).const_mul _).mul_prod (integrable_const (1 : ℝ))).congr
          (ae_of_all _ fun p => mul_one _)
      refine hdom.mono' ?_ (ae_of_all _ fun p => ?_)
      · exact (by fun_prop : Continuous fun p : ℝ × ℝ =>
          Complex.exp (-(ε : ℂ) * ((p.1 : ℂ) + (β : ℂ) * Complex.I) ^ 2) *
            Complex.exp (Complex.I * ((p.1 / β : ℝ) : ℂ) * (p.2 : ℂ))).aestronglyMeasurable
      · dsimp [Function.uncurry]
        rw [norm_mul, norm_expFun, mul_one, hnorm_top]
    rw [integral_integral_swap hprod]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    have hfn : (fun s : ℝ => Complex.exp (-(ε : ℂ) * ((s : ℂ) + (β : ℂ) * Complex.I) ^ 2) *
          expFun (s / β) u) =
        fun s : ℝ => Complex.exp ((-(ε : ℂ)) * (s : ℂ) ^ 2 +
          (Complex.I * ((u : ℂ) / (β : ℂ) - 2 * (ε : ℂ) * (β : ℂ))) * (s : ℂ) +
          (ε : ℂ) * (β : ℂ) ^ 2) := by
      funext s
      dsimp only [expFun]
      rw [← Complex.exp_add]
      congr 1; push_cast
      linear_combination -(ε : ℂ) * (β : ℂ) ^ 2 * Complex.I_sq
    rw [hfn, integral_cexp_quadratic (by simpa using neg_lt_zero.mpr hε)]
    have hpre : ((Real.pi : ℂ) / -(-(ε : ℂ))) ^ (1 / 2 : ℂ) =
        ((Real.sqrt (Real.pi / ε) : ℝ) : ℂ) := by
      rw [neg_neg, ← Complex.ofReal_div, Real.sqrt_eq_rpow,
        Complex.ofReal_cpow (by positivity)]
      push_cast; rfl
    have hexp_eq : Complex.exp ((ε : ℂ) * (β : ℂ) ^ 2 -
          (Complex.I * ((u : ℂ) / (β : ℂ) - 2 * (ε : ℂ) * (β : ℂ))) ^ 2 / (4 * (-(ε : ℂ)))) =
        ((Real.exp (u - u ^ 2 / (4 * ε * β ^ 2)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
      have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
      push_cast
      have hI2 : (Complex.I * ((u : ℂ) / (β : ℂ) - 2 * (ε : ℂ) * (β : ℂ))) ^ 2 =
          -((u : ℂ) / (β : ℂ) - 2 * (ε : ℂ) * (β : ℂ)) ^ 2 := by
        rw [mul_pow, Complex.I_sq]; ring
      rw [hI2]
      field_simp [hβC, hεC]
      ring
    change ((Real.pi : ℂ) / -(-(ε : ℂ))) ^ (1 / 2 : ℂ) *
        Complex.exp ((ε : ℂ) * (β : ℂ) ^ 2 -
          (Complex.I * ((u : ℂ) / (β : ℂ) - 2 * (ε : ℂ) * (β : ℂ))) ^ 2 / (4 * (-(ε : ℂ)))) =
      ((Real.sqrt (Real.pi / ε) : ℝ) : ℂ) * ((Real.exp (u - u ^ 2 / (4 * ε * β ^ 2)) : ℝ) : ℂ)
    rw [hpre, hexp_eq]
  have hint_sc (y : H) : Integrable (fun s : ℝ =>
      Complex.exp (-(ε : ℂ) * ((s : ℂ) + (β : ℂ) * Complex.I) ^ 2) *
        (∫ u : ℝ, expFun (s / β) u ∂(BorelPVM.scalarPVMMeasureB E y))) := by
    have hcont_in : Continuous (fun s : ℝ =>
        ∫ u : ℝ, expFun (s / β) u ∂(BorelPVM.scalarPVMMeasureB E y)) := by
      have hc (s : ℝ) : ∫ u : ℝ, expFun (s / β) u ∂(BorelPVM.scalarPVMMeasureB E y) =
          inner ℂ y (((BorelPVM.stoneGroupB E).U (s / β)).toClm y) := by
        rw [BorelPVM.stoneGroupB_U_toClm_eq_offDiagOpB, BorelPVM.inner_offDiagOpB_self]
      simp_rw [hc]
      exact continuous_const.inner
        (((BorelPVM.stoneGroupB E).strong_continuity y).comp (continuous_id.div_const β))
    refine (((integrable_exp_neg_mul_sq hε).const_mul (Real.exp (ε * β ^ 2))).mul_const
        (1 * ‖y‖ ^ 2)).mono'
      ((by fun_prop : Continuous fun s : ℝ =>
          Complex.exp (-(ε : ℂ) * ((s : ℂ) + (β : ℂ) * Complex.I) ^ 2)).mul
        hcont_in).aestronglyMeasurable
      (ae_of_all _ fun s => by
        rw [norm_mul, hnorm_top]
        exact mul_le_mul_of_nonneg_left
          (BorelPVM.norm_integral_scalarPVMMeasureB_le E y
            (fun u => le_of_eq (norm_expFun (s / β) u))) (by positivity))
  exact integral_offDiag_mul E
    (fun s => Complex.exp (-(ε : ℂ) * ((s : ℂ) + (β : ℂ) * Complex.I) ^ 2))
    (fun s => expFun (s / β)) ((star b) xi) (a xi)
    ((Real.sqrt (Real.pi / ε) : ℝ) : ℂ) (boundedSpecPsi β ε hβ hε) hint_sc hfub

private theorem boundedSpec_gaussian_id
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H]
    (M : VonNeumannAlgebra H) (xi : H) (G : StronglyContUnitaryGroup H)
    {β : ℝ} (hβ : 0 < β) (hfix : ∀ s : ℝ, (G.U s).toClm xi = xi)
    (hkms : SatisfiesBoundedKMSStrip M xi G.U β)
    (ε : ℝ) (hε : 0 < ε) {a b : H →L[ℂ] H} (ha : a ∈ M) (hb : b ∈ M) :
    let E := stoneSpectralPVMB (stonesEquivB.symm (rescaledUnitaryGroup G (-β)))
    let D_V := borelRealSpectralCalculus E
    inner ℂ ((star a) xi) (D_V.calculus (boundedSpecPhi β ε hβ hε) (b xi)) =
      inner ℂ ((star b) xi) (D_V.calculus (boundedSpecPsi β ε hβ hε) (a xi)) := by
  obtain ⟨F, hcont, hdiff, hbdd, hbot, htop⟩ := hkms ha hb
  have hcauchy := cauchy_gaussian_strip_eq hβ hε hcont hdiff hbdd
  simp_rw [hbot, htop] at hcauchy
  rw [boundedSpec_bot_integral G hβ hfix ε hε a b,
    boundedSpec_top_integral G hβ hfix ε hε a b] at hcauchy
  have hpre_ne : ((Real.sqrt (Real.pi / ε) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  exact mul_left_cancel₀ hpre_ne hcauchy

end PrivateHelpers

section AutomaticProperties

theorem separating_of_cyclic_kms {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (xi : H)
    (hcyc : Dense {h : H | ∃ a : H →L[ℂ] H, a ∈ M ∧ a xi = h})
    (U : ℝ → UnitaryOp H) (hU0 : U 0 = UnitaryOp.one)
    {β : ℝ} (hβ : 0 < β) (hkms : SatisfiesKMSStrip M xi U β) :
    ∀ b : H →L[ℂ] H, b ∈ M → b xi = 0 → b = 0 := by
  intro b hb hb0
  apply ContinuousLinearMap.ext
  intro x
  refine hcyc.induction ?_ (isClosed_eq b.continuous continuous_const) x
  rintro _ ⟨d, hd, rfl⟩
  let a : H →L[ℂ] H := star d * star b * b
  have ha : a ∈ M := mul_mem (mul_mem (star_mem hd) (star_mem hb)) hb
  obtain ⟨F, hcont, hdiff, hbot, htop⟩ := hkms ha hd
  let g : ℂ → ℂ := fun z => F (-z + (β : ℂ) * Complex.I)
  have hmap : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ β →
      0 ≤ (-z + (β : ℂ) * Complex.I).im ∧ (-z + (β : ℂ) * Complex.I).im ≤ β := by
    intro z h1 h2
    simp only [Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    exact ⟨by linarith, by linarith⟩
  have hg_cont : ContinuousOn g {z : ℂ | 0 ≤ z.im ∧ z.im ≤ β} :=
    hcont.comp (continuous_neg.add continuous_const).continuousOn
      (fun z hz => hmap z hz.1 hz.2)
  have hg_diff : ∀ z : ℂ, 0 < z.im → z.im < β → DifferentiableAt ℂ g z := by
    intro z h1 h2
    have him1 : 0 < (-z + (β : ℂ) * Complex.I).im := by
      simp only [Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
      linarith
    have him2 : (-z + (β : ℂ) * Complex.I).im < β := by
      simp only [Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
      linarith
    exact (hdiff _ him1 him2).comp z ((differentiableAt_id.neg).add (differentiableAt_const _))
  have hg_real : ∀ s : ℝ, g (s : ℂ) = 0 := by
    intro s
    have hs : -(s : ℂ) + (β : ℂ) * Complex.I = ((-s : ℝ) : ℂ) + (β : ℂ) * Complex.I := by
      push_cast; rfl
    dsimp [g]
    rw [hs, htop (-s)]
    have ha0 : a xi = 0 := by
      change (star d) ((star b) (b xi)) = 0
      rw [hb0, map_zero, map_zero]
    change inner ℂ xi (((U (-s)).toClm * d * (U (- -s)).toClm) (a xi)) = 0
    rw [ha0, map_zero, inner_zero_right]
  have hzero := strip_eq_zero_of_real_eq_zero hβ hg_cont hg_diff hg_real
    ((β : ℂ) * Complex.I) (by simp [hβ.le]) (by simp)
  dsimp [g] at hzero
  rw [neg_add_cancel] at hzero
  have hF0 := hbot 0
  rw [Complex.ofReal_zero] at hF0
  rw [hF0, neg_zero, hU0] at hzero
  have hnorm : inner ℂ (b (d xi)) (b (d xi)) = (0 : ℂ) := by
    change inner ℂ xi ((star d) ((star b) (b (d xi)))) = 0 at hzero
    rw [ContinuousLinearMap.star_eq_adjoint d, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.star_eq_adjoint b, ContinuousLinearMap.adjoint_inner_right] at hzero
    exact hzero
  exact inner_self_eq_zero.mp hnorm

theorem stronglyContinuous_of_unitaryGroup_kms {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) (xi : H)
    (hcyc : Dense {h : H | ∃ a : H →L[ℂ] H, a ∈ M ∧ a xi = h})
    (U : ℝ → UnitaryOp H)
    (hU0 : U 0 = UnitaryOp.one)
    (hUadd : ∀ s t : ℝ, (U (s + t)).toClm = (U s).toClm.comp (U t).toClm)
    (hfix : ∀ s : ℝ, (U s).toClm xi = xi)
    {β : ℝ} (hβ : 0 ≤ β) (hkms : SatisfiesKMSStrip M xi U β) :
    ∀ x : H, Continuous (fun s : ℝ => (U s).toClm x) := by
  have h0_mem : ∀ s : ℝ, (s : ℂ) ∈ {z : ℂ | 0 ≤ z.im ∧ z.im ≤ β} := fun s =>
    ⟨by simp, by simpa using hβ⟩
  have hdiag_cont : ∀ b ∈ M, Continuous (fun s : ℝ => inner ℂ (b xi) ((U s).toClm (b xi))) := by
    intro b hb
    obtain ⟨F, hcont, _, hbot, _⟩ := hkms (star_mem hb) hb
    have hFc : Continuous (fun s : ℝ => F (s : ℂ)) :=
      hcont.comp_continuous Complex.continuous_ofReal h0_mem
    refine hFc.congr fun s => ?_
    rw [hbot s]
    change inner ℂ xi ((star b) ((U s).toClm (b ((U (-s)).toClm xi)))) = _
    rw [hfix (-s), ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  have htend0_orbit : ∀ b ∈ M, Tendsto (fun s : ℝ => (U s).toClm (b xi)) (𝓝 0) (𝓝 (b xi)) := by
    intro b hb
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_eq (s : ℝ) : ‖(U s).toClm (b xi) - b xi‖ ^ 2 =
        2 * ‖b xi‖ ^ 2 - 2 * (inner ℂ (b xi) ((U s).toClm (b xi))).re := by
      rw [norm_sub_sq (𝕜 := ℂ), (U s).norm_apply, inner_re_symm (𝕜 := ℂ), RCLike.re_to_complex]
      ring
    have hcont_re : Continuous (fun s : ℝ => (inner ℂ (b xi) ((U s).toClm (b xi))).re) :=
      Complex.continuous_re.comp (hdiag_cont b hb)
    have hlim_re : Tendsto (fun s : ℝ => (inner ℂ (b xi) ((U s).toClm (b xi))).re)
        (𝓝 0) (𝓝 (‖b xi‖ ^ 2)) := by
      have h0 : (inner ℂ (b xi) ((U 0).toClm (b xi))).re = ‖b xi‖ ^ 2 := by
        rw [hU0]
        exact inner_self_eq_norm_sq (𝕜 := ℂ) (b xi)
      rw [← h0]
      exact hcont_re.continuousAt.tendsto
    have hsq_zero : Tendsto (fun s : ℝ => ‖(U s).toClm (b xi) - b xi‖ ^ 2) (𝓝 0) (𝓝 0) := by
      simp_rw [hsq_eq]
      have h := (tendsto_const_nhds (x := 2 * ‖b xi‖ ^ 2)).sub (hlim_re.const_mul 2)
      simpa only [sub_self] using h
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  have htend0 : ∀ x : H, Tendsto (fun s : ℝ => (U s).toClm x) (𝓝 0) (𝓝 x) := by
    intro x
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨v, ⟨b, hb, rfl⟩, hv⟩ := hcyc.exists_dist_lt x (show 0 < ε / 3 by positivity)
    have hbv := (Metric.tendsto_nhds.mp (htend0_orbit b hb)) (ε / 3) (by positivity)
    filter_upwards [hbv] with s hs
    have h1 : dist ((U s).toClm x) ((U s).toClm (b xi)) < ε / 3 := by
      rw [dist_eq_norm, ← map_sub, (U s).norm_apply, ← dist_eq_norm]
      exact hv
    have h2 : dist (b xi) x < ε / 3 := by rwa [dist_comm]
    have htri := dist_triangle4 ((U s).toClm x) ((U s).toClm (b xi)) (b xi) x
    linarith
  intro x
  rw [continuous_iff_continuousAt]
  intro t
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.mp (htend0 x) ε hε
  refine ⟨δ, hδ, fun {s} hs => ?_⟩
  have hdiff : (U s).toClm x - (U t).toClm x = (U t).toClm ((U (s - t)).toClm x - x) := by
    have hst : s = t + (s - t) := by ring
    rw [map_sub]
    conv_lhs => rw [hst]
    rw [hUadd t (s - t)]
    rfl
  rw [dist_eq_norm, hdiff, (U t).norm_apply, ← dist_eq_norm]
  exact hball (by simpa [Real.dist_eq] using hs)

end AutomaticProperties

section MainUniqueness

theorem kms_flow_eq_modular {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : StandardModularData H)
    (G : StronglyContUnitaryGroup H) {β : ℝ} (hβ : 0 < β)
    (hfix : ∀ s : ℝ, (G.U s).toClm S.xi = S.xi)
    (hpres : ∀ (s : ℝ) (a : H →L[ℂ] H), a ∈ S.M →
      (G.U s).toClm * a * (G.U (-s)).toClm ∈ S.M)
    (hkms : SatisfiesKMSStrip S.M S.xi G.U β) :
    ∀ s : ℝ, (G.U s).toClm = S.D.unitary (-s / β) := by
  haveI : Nontrivial H := ⟨⟨S.xi, 0, fun h => by simpa [h] using S.norm_xi⟩⟩
  let V := rescaledUnitaryGroup G (-β)
  let E := stoneSpectralPVMB (stonesEquivB.symm V)
  let D_V := borelRealSpectralCalculus E
  have hstone : BorelPVM.stoneGroupB E = V := stonesEquivB.apply_symm_apply V
  have hDV_unit (t : ℝ) : D_V.unitary t = (G.U (-β * t)).toClm := by
    dsimp [D_V]
    rw [borelRealSpectralCalculus_unitary_eq, hstone]
    rfl
  have hres_eq : S.D.calculus (modularResolvent 0) = D_V.calculus (modularResolvent 0) := by
    let h0 := gaussShiftBCF β hβ 0
    let h1 := gaussShiftBCF β hβ ((β : ℂ) * Complex.I)
    let hsum := h0 + h1
    have hmul_res : modularResolvent 0 * hsum = h0 := by
      ext u
      change modularResolvent 0 u * (h0 u + h1 u) = h0 u
      rw [modularResolvent_zero_apply]
      have hh0 : h0 u = ((Real.sqrt Real.pi : ℝ) : ℂ) *
          Complex.exp (-((u : ℂ) / (2 * (β : ℂ))) ^ 2) := by
        dsimp [h0, gaussShiftBCF]; simp
      have hh1 : h1 u = (Real.exp u : ℂ) * h0 u := by
        rw [hh0]
        dsimp [h1, gaussShiftBCF]
        rw [Complex.ofReal_exp, mul_left_comm (Complex.exp (u : ℂ)), ← Complex.exp_add]
        congr 2
        have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
        have hI : -Complex.I * ((β : ℂ) * Complex.I) * (u : ℂ) / (β : ℂ) = (u : ℂ) := by
          have : -Complex.I * ((β : ℂ) * Complex.I) = (β : ℂ) := by
            linear_combination -(β : ℂ) * Complex.I_sq
          rw [this]
          field_simp [hβC]
        rw [hI]
        ring
      rw [hh1]
      have hne : (1 : ℂ) + (Real.exp u : ℂ) ≠ 0 := by
        exact_mod_cast (by positivity : 1 + Real.exp u ≠ 0)
      rw [Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one]
      field_simp [hne]
    have hagree_on_b : ∀ b ∈ S.M,
        S.D.calculus (modularResolvent 0) (D_V.calculus hsum (b S.xi)) =
          D_V.calculus (modularResolvent 0) (D_V.calculus hsum (b S.xi)) := by
      intro b hb
      let b₀ : H →L[ℂ] H := smearOp G b 0
      let b₁ : H →L[ℂ] H := smearOp G b ((β : ℂ) * Complex.I)
      have hb₀_mem : b₀ ∈ S.M := smearOp_mem S.M G hpres hb 0
      have hb₀_xi : b₀ S.xi = D_V.calculus h0 (b S.xi) := smearOp_xi_eq_calculus G hβ hfix b 0
      have hb₁_xi : b₁ S.xi = D_V.calculus h1 (b S.xi) :=
        smearOp_xi_eq_calculus G hβ hfix b ((β : ℂ) * Complex.I)
      have hsum_xi : D_V.calculus hsum (b S.xi) = b₀ S.xi + b₁ S.xi := by
        dsimp [hsum]
        rw [map_add]
        change D_V.calculus h0 (b S.xi) + D_V.calculus h1 (b S.xi) = _
        rw [← hb₀_xi, ← hb₁_xi]
      have hDV_val : D_V.calculus (modularResolvent 0) (b₀ S.xi + b₁ S.xi) = b₀ S.xi := by
        rw [← hsum_xi]
        change (D_V.calculus (modularResolvent 0) * D_V.calculus hsum) (b S.xi) = _
        rw [← map_mul, hmul_res, hb₀_xi]
      have hinner_top : ∀ a ∈ S.M,
          inner ℂ (a S.xi) (b₁ S.xi) = inner ℂ (S.J ((star a) S.xi)) (S.J ((star b₀) S.xi)) := by
        intro a ha
        obtain ⟨F, hcont, hdiff, hbot, htop⟩ := hkms (star_mem ha) hb₀_mem
        let Gfn : ℂ → ℂ := fun z => inner ℂ (a S.xi) (smearOp G b z S.xi)
        have hGdiff : Differentiable ℂ Gfn := smearOp_inner_differentiable G b (a S.xi) S.xi
        have hmatch : ∀ s : ℝ, F (s : ℂ) - Gfn (s : ℂ) = 0 := by
          intro s
          rw [sub_eq_zero, hbot s]
          dsimp [Gfn]
          rw [smearOp_real_eq G b s]
          change inner ℂ S.xi ((star a) (((G.U s).toClm * b₀ * (G.U (-s)).toClm) S.xi)) = _
          rw [ContinuousLinearMap.star_eq_adjoint a, ContinuousLinearMap.adjoint_inner_right]
        have h0 := strip_eq_zero_of_real_eq_zero hβ
          (hcont.sub hGdiff.continuous.continuousOn)
          (fun z hz1 hz2 => (hdiff z hz1 hz2).sub (hGdiff z))
          hmatch ((β : ℂ) * Complex.I) (by simp [hβ.le]) (by simp)
        dsimp only [Pi.sub_apply] at h0
        rw [sub_eq_zero] at h0
        have htop0 := htop 0
        rw [Complex.ofReal_zero, zero_add, neg_zero, G.map_zero] at htop0
        dsimp [Gfn] at h0
        rw [← h0, htop0]
        change inner ℂ S.xi (b₀ ((star a) S.xi)) = _
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
        have hJ := antiunitary_inner S.J ((star a) S.xi) ((star b₀) S.xi)
        rw [Complex.star_def, inner_conj_symm] at hJ
        exact hJ.symm
      have hhg1 : (b₀ S.xi, S.J ((star b₀) S.xi)) ∈ S.D.halfGraph :=
        S.core_halfGraph b₀ hb₀_mem
      have hhg2 : (S.J ((star b₀) S.xi), b₁ S.xi) ∈ S.D.halfGraph := by
        rw [S.D.halfGraph_adjoint_iff]
        intro x q hxq
        have hcl : (x, S.J q) ∈ closure {p : H × H | ∃ a : H →L[ℂ] H,
            a ∈ S.M ∧ p = (a S.xi, (star a) S.xi)} := by
          rw [S.tomita_graph]; exact ⟨q, hxq, rfl⟩
        have hclosed : IsClosed {p : H × H |
            inner ℂ p.1 (b₁ S.xi) = inner ℂ (S.J p.2) (S.J ((star b₀) S.xi))} :=
          isClosed_eq (continuous_fst.inner continuous_const)
            ((S.J.continuous.comp continuous_snd).inner continuous_const)
        have heq := (closure_minimal (s := {p : H × H | ∃ a : H →L[ℂ] H,
            a ∈ S.M ∧ p = (a S.xi, (star a) S.xi)}) (by
          rintro p ⟨a, ha, rfl⟩
          exact hinner_top a ha) hclosed) hcl
        change inner ℂ x (b₁ S.xi) = inner ℂ (S.J (S.J q)) (S.J ((star b₀) S.xi)) at heq
        rw [S.conjugation] at heq
        have hconj := congrArg (starRingEnd ℂ) heq
        simpa only [inner_conj_symm] using hconj
      have hSD_val : S.D.calculus (modularResolvent 0) (b₀ S.xi + b₁ S.xi) = b₀ S.xi :=
        modularResolvent_zero_of_two_halfGraph S.D hhg1 hhg2
      rw [hsum_xi, hSD_val, hDV_val]
    have hdense_range : Dense {v : H | ∃ b : H →L[ℂ] H, b ∈ S.M ∧ D_V.calculus hsum (b S.xi) = v} := by
      let K : Submodule ℂ H :=
        { carrier := {v : H | ∃ b : H →L[ℂ] H, b ∈ S.M ∧ D_V.calculus hsum (b S.xi) = v}
          zero_mem' := ⟨0, zero_mem _, by simp⟩
          add_mem' := by
            rintro _ _ ⟨b₁, hb₁, rfl⟩ ⟨b₂, hb₂, rfl⟩
            exact ⟨b₁ + b₂, add_mem hb₁ hb₂, by simp [map_add]⟩
          smul_mem' := by
            rintro c _ ⟨b, hb, rfl⟩
            exact ⟨c • b, S.M.toStarSubalgebra.smul_mem hb c, by simp [map_smul]⟩ }
      have hKorth : Kᗮ = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro y hy
        have hhsum_real : ∀ u : ℝ, hsum u =
            (((Real.sqrt Real.pi * (1 + Real.exp u) *
              Real.exp (-(u / (2 * β)) ^ 2)) : ℝ) : ℂ) := by
          intro u
          change h0 u + h1 u = _
          dsimp [h0, h1, gaussShiftBCF]
          have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
          have hI : -Complex.I * ((β : ℂ) * Complex.I) * (u : ℂ) / (β : ℂ) = (u : ℂ) := by
            have : -Complex.I * ((β : ℂ) * Complex.I) = (β : ℂ) := by
              linear_combination -(β : ℂ) * Complex.I_sq
            rw [this]; field_simp [hβC]
          rw [mul_zero, zero_mul, zero_div, zero_sub, hI]
          have hsq : ((u : ℂ) / (2 * (β : ℂ))) ^ 2 = ((((u / (2 * β)) ^ 2 : ℝ) : ℂ)) := by
            push_cast; ring
          rw [hsq, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_sub,
            ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
          apply congrArg Complex.ofReal
          rw [Real.exp_sub, Real.exp_neg, div_eq_mul_inv]
          ring
        have hhsum_sa : star (D_V.calculus hsum) = D_V.calculus hsum := by
          rw [← map_star]
          congr 1
          ext u
          change star (hsum u) = hsum u
          rw [hhsum_real u]
          exact Complex.conj_ofReal _
        have hzero_op : D_V.calculus hsum y = 0 := by
          apply ext_inner_right ℂ
          intro z
          refine S.cyclic.induction ?_
            (isClosed_eq (continuous_const.inner continuous_id)
              (continuous_const.inner continuous_id)) z
          rintro _ ⟨b, hb, rfl⟩
          have horth := (Submodule.mem_orthogonal K y).mp hy (D_V.calculus hsum (b S.xi))
            ⟨b, hb, rfl⟩
          rw [← hhsum_sa, ContinuousLinearMap.star_eq_adjoint,
            ContinuousLinearMap.adjoint_inner_left] at horth
          have hconj := congrArg (starRingEnd ℂ) horth
          simpa only [inner_conj_symm, map_zero, inner_zero_left] using hconj
        have hPn_zero : ∀ n : ℕ, (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm y = 0 := by
          intro n
          let S_n := Icc (-(n : ℝ)) n
          let g : ℝ → ℂ := fun u => S_n.indicator (fun _ => (1 : ℂ)) u * hsum u
          have hmg : Measurable g :=
            (measurable_const.indicator measurableSet_Icc).mul hsum.continuous.measurable
          have hbg : ∀ u, ‖g u‖ ≤ ‖hsum‖ := fun u => by
            by_cases hu : u ∈ S_n
            · simp only [g, indicator_of_mem hu, one_mul]; exact hsum.norm_coe_le_norm u
            · simp only [g, indicator_of_notMem hu, zero_mul, norm_zero]; exact norm_nonneg _
          have hop : (E.proj S_n measurableSet_Icc).toClm (D_V.calculus hsum y) =
              BorelPVM.offDiagOpB E g hmg hbg y :=
            congrArg (fun T : H →L[ℂ] H => T y)
              (BorelPVM.offDiagOpB_proj_left_of E hsum hsum.continuous.measurable
                hsum.norm_coe_le_norm measurableSet_Icc hmg hbg)
          have hsq0 : ∫ u, ‖g u‖ ^ 2 ∂(BorelPVM.scalarPVMMeasureB E y) = 0 := by
            rw [← BorelPVM.norm_offDiagOpB_apply_sq E g hmg hbg y, ← hop, hzero_op,
              map_zero, norm_zero, zero_pow two_ne_zero]
          let c_n : ℝ := Real.sqrt Real.pi * (1 + Real.exp (-(n : ℝ))) *
            Real.exp (-((n : ℝ) / (2 * β)) ^ 2)
          have hc_pos : 0 < c_n := by dsimp [c_n]; positivity
          have hlower : ∫ u, S_n.indicator (fun _ => c_n ^ 2) u ∂(BorelPVM.scalarPVMMeasureB E y) ≤
              ∫ u, ‖g u‖ ^ 2 ∂(BorelPVM.scalarPVMMeasureB E y) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun u => ?_)
              ((integrable_const (‖hsum‖ ^ 2)).mono'
                (hmg.norm.pow_const 2).aestronglyMeasurable
                (ae_of_all _ fun u => by
                  rw [Real.norm_of_nonneg (sq_nonneg _)]
                  exact pow_le_pow_left₀ (norm_nonneg _) (hbg u) 2))
              (ae_of_all _ fun u => ?_)
            · by_cases hu : u ∈ S_n
              · rw [indicator_of_mem hu]; positivity
              · rw [indicator_of_notMem hu]; exact le_rfl
            · by_cases hu : u ∈ S_n
              · rw [indicator_of_mem hu]
                simp only [g, indicator_of_mem hu, one_mul, hhsum_real u, Complex.norm_real]
                rw [Real.norm_of_nonneg (by positivity :
                  0 ≤ Real.sqrt Real.pi * (1 + Real.exp u) * Real.exp (-(u / (2 * β)) ^ 2))]
                refine pow_le_pow_left₀ hc_pos.le ?_ 2
                dsimp [c_n]
                have h1 : Real.exp (-(n : ℝ)) ≤ Real.exp u := Real.exp_le_exp.mpr hu.1
                have h2 : (u / (2 * β)) ^ 2 ≤ ((n : ℝ) / (2 * β)) ^ 2 := by
                  have habs : |u| ≤ (n : ℝ) := abs_le.mpr hu
                  have hdiv : |u / (2 * β)| ≤ (n : ℝ) / (2 * β) := by
                    rw [abs_div, abs_of_pos (show 0 < 2 * β by positivity)]
                    exact div_le_div_of_nonneg_right habs (by positivity)
                  nlinarith [sq_abs (u / (2 * β)), abs_nonneg (u / (2 * β))]
                have h3 : Real.exp (-((n : ℝ) / (2 * β)) ^ 2) ≤ Real.exp (-(u / (2 * β)) ^ 2) :=
                  Real.exp_le_exp.mpr (by linarith)
                have h1' : Real.sqrt Real.pi * (1 + Real.exp (-(n : ℝ))) ≤
                    Real.sqrt Real.pi * (1 + Real.exp u) :=
                  mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
                exact mul_le_mul h1' h3 (Real.exp_pos _).le (by positivity)
              · rw [indicator_of_notMem hu]; exact sq_nonneg _
          have hPnorm : ‖(E.proj S_n measurableSet_Icc).toClm y‖ ^ 2 =
              ((BorelPVM.scalarPVMMeasureB E y) S_n).toReal := by
            rw [BorelPVM.scalarPVMMeasureB_apply E y S_n measurableSet_Icc, ← sq,
              ENNReal.toReal_ofReal (sq_nonneg _)]
          have hind : ∫ u, S_n.indicator (fun _ => c_n ^ 2) u ∂(BorelPVM.scalarPVMMeasureB E y) =
              c_n ^ 2 * ‖(E.proj S_n measurableSet_Icc).toClm y‖ ^ 2 := by
            rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_comm,
              Measure.real, hPnorm]
          rw [hind, hsq0] at hlower
          have hnorm0 : ‖(E.proj S_n measurableSet_Icc).toClm y‖ ^ 2 = 0 :=
            le_antisymm (nonpos_of_mul_nonpos_right hlower (sq_pos_of_pos hc_pos)) (sq_nonneg _)
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
        have ht := proj_Icc_tendsto_self_aux E y
        simp_rw [hPn_zero] at ht
        exact tendsto_nhds_unique ht tendsto_const_nhds
      have htop : K.topologicalClosure = ⊤ := by
        rw [← Submodule.orthogonal_orthogonal_eq_closure, hKorth]
        ext v
        simp [Submodule.mem_orthogonal]
      exact dense_iff_closure_eq.mpr
        (congrArg (fun S' : Submodule ℂ H => (S' : Set H)) htop)
    ext x
    refine hdense_range.induction ?_
      (isClosed_eq (S.D.calculus (modularResolvent 0)).continuous
        (D_V.calculus (modularResolvent 0)).continuous) x
    rintro _ ⟨b, hb, rfl⟩
    exact hagree_on_b b hb
  have hcalc := realSpectralCalculus_eq_of_eq_on_resolvent S.D D_V hres_eq
  intro s
  have hu := hcalc (spectralCharacter (-s / β))
  change S.D.unitary (-s / β) = D_V.unitary (-s / β) at hu
  rw [hDV_unit (-s / β)] at hu
  have hs : -β * (-s / β) = s := by field_simp [hβ.ne']
  rw [hs] at hu
  exact hu.symm

theorem standardModularData_satisfiesBoundedKMSStrip {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : StandardModularData H)
    {β : ℝ} (hβ : 0 < β) :
    SatisfiesBoundedKMSStrip S.M S.xi (scaledModularGroup S β).U β := by
  haveI : Nontrivial H := ⟨⟨S.xi, 0, fun h => by simpa [h] using S.norm_xi⟩⟩
  let E : BorelPVM H := stoneSpectralPVMB (stonesEquivB.symm S.D.toUnitaryGroup)
  have hstone : BorelPVM.stoneGroupB E = S.D.toUnitaryGroup :=
    stonesEquivB.apply_symm_apply S.D.toUnitaryGroup
  have hUeq (t : ℝ) : (borelRealSpectralCalculus E).unitary t = S.D.unitary t := by
    rw [borelRealSpectralCalculus_unitary_eq, hstone]; rfl
  have hSD : S.D = borelRealSpectralCalculus E := by
    cases hD1 : S.D
    cases hD2 : borelRealSpectralCalculus E
    congr 1
    apply StarAlgHom.ext
    intro f
    have h := realSpectralCalculus_eq_of_unitary_eq S.D (borelRealSpectralCalculus E)
      (fun t => (hUeq t).symm) f
    rw [hD1, hD2] at h
    exact h
  let Θ : AntiunitaryInvolution H :=
    { toFun := S.J
      antilinear := fun α β' x y => by simp [map_add, map_smulₛₗ]
      antiunitary := fun x y => by
        rw [antiunitary_inner S.J, Complex.star_def, inner_conj_symm]
      involution := S.conjugation }
  have hSJ : S.J = antiunitaryEquiv Θ := by
    ext x; rfl
  have hcomm : ∀ (t : ℝ) (x : H),
      Θ.toFun (((BorelPVM.stoneGroupB E).U t).toClm x) =
        ((BorelPVM.stoneGroupB E).U t).toClm (Θ.toFun x) := by
    intro t x
    rw [hstone]
    exact standardModularData_J_comm_unitary S t x
  have hfix : ∀ t : ℝ, (borelRealSpectralCalculus E).unitary t S.xi = S.xi := by
    intro t; rw [hUeq t]; exact S.fixes_xi t
  intro a b ha hb
  obtain ⟨F, hcont, hdiff, hbdd, hbot, htop⟩ :=
    borel_kms_strip_of_standardModularData E Θ S hSD hSJ hcomm hfix ha hb
  let c : ℝ := 2 * Real.pi / β
  have hc : 0 < c := by dsimp [c]; positivity
  have hcβ : c * β = 2 * Real.pi := div_mul_cancel₀ _ hβ.ne'
  let Gfn : ℂ → ℂ := fun z => F ((c : ℂ) * z)
  have him (z : ℂ) : ((c : ℂ) * z).im = c * z.im := by simp [Complex.mul_im]
  refine ⟨Gfn, ?_, ?_, ?_, ?_, ?_⟩
  · refine hcont.comp (continuous_const.mul continuous_id).continuousOn ?_
    intro z hz
    change 0 ≤ ((c : ℂ) * z).im ∧ ((c : ℂ) * z).im ≤ 2 * Real.pi
    rw [him]
    refine ⟨mul_nonneg hc.le hz.1, ?_⟩
    have h1 := mul_le_mul_of_nonneg_left hz.2 hc.le
    linarith [hcβ]
  · intro z hz0 hzβ
    have h1 : 0 < ((c : ℂ) * z).im := by rw [him]; exact mul_pos hc hz0
    have h2 : ((c : ℂ) * z).im < 2 * Real.pi := by
      rw [him]
      have hlt := mul_lt_mul_of_pos_left hzβ hc
      linarith [hcβ]
    exact (hdiff ((c : ℂ) * z) h1 h2).comp z ((differentiableAt_id (x := z)).const_mul (c : ℂ))
  · obtain ⟨C, hC⟩ := hbdd
    refine ⟨C, fun z hz0 hzβ => ?_⟩
    have h1 : 0 ≤ ((c : ℂ) * z).im := by rw [him]; exact mul_nonneg hc.le hz0
    have h2 : ((c : ℂ) * z).im ≤ 2 * Real.pi := by
      rw [him]
      have hle := mul_le_mul_of_nonneg_left hzβ hc.le
      linarith [hcβ]
    exact hC ((c : ℂ) * z) h1 h2
  · intro s
    dsimp [Gfn]
    rw [← Complex.ofReal_mul, hbot (c * s)]
    have h1 : -(c * s) / (2 * Real.pi) = -s / β := by
      dsimp [c]; have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp [hpi, hβ.ne']
    have h2 : c * s / (2 * Real.pi) = -(-s) / β := by
      dsimp [c]; have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp [hpi, hβ.ne']
    rw [h1, h2]
    rfl
  · intro s
    dsimp [Gfn]
    have heq : (c : ℂ) * ((s : ℂ) + (β : ℂ) * Complex.I) =
        ((c * s : ℝ) : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
      have hcβC : (c : ℂ) * (β : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by exact_mod_cast hcβ
      push_cast at hcβC ⊢
      linear_combination Complex.I * hcβC
    rw [heq, htop (c * s)]
    have h1 : -(c * s) / (2 * Real.pi) = -s / β := by
      dsimp [c]; have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp [hpi, hβ.ne']
    have h2 : c * s / (2 * Real.pi) = -(-s) / β := by
      dsimp [c]; have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp [hpi, hβ.ne']
    rw [h1, h2]
    rfl

theorem kms_flow_iff_modular {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : StandardModularData H)
    (G : StronglyContUnitaryGroup H) {β : ℝ} (hβ : 0 < β)
    (hfix : ∀ s : ℝ, (G.U s).toClm S.xi = S.xi)
    (hpres : ∀ (s : ℝ) (a : H →L[ℂ] H), a ∈ S.M →
      (G.U s).toClm * a * (G.U (-s)).toClm ∈ S.M) :
    SatisfiesBoundedKMSStrip S.M S.xi G.U β ↔
      ∀ s : ℝ, (G.U s).toClm = S.D.unitary (-s / β) := by
  constructor
  · intro hkms
    exact kms_flow_eq_modular S G hβ hfix hpres hkms.toKMSStrip
  · intro heq
    have hstd : SatisfiesBoundedKMSStrip S.M S.xi (scaledModularGroup S β).U β :=
      standardModularData_satisfiesBoundedKMSStrip S hβ
    intro a b ha hb
    obtain ⟨F, hcont, hdiff, hbdd, hbot, htop⟩ := hstd ha hb
    refine ⟨F, hcont, hdiff, hbdd, fun s => ?_, fun s => ?_⟩
    · rw [hbot s, heq s, heq (-s)]; rfl
    · rw [htop s, heq s, heq (-s)]; rfl

theorem kms_2pi_flow_iff_modular {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : StandardModularData H)
    (G : StronglyContUnitaryGroup H)
    (hfix : ∀ s : ℝ, (G.U s).toClm S.xi = S.xi)
    (hpres : ∀ (s : ℝ) (a : H →L[ℂ] H), a ∈ S.M →
      (G.U s).toClm * a * (G.U (-s)).toClm ∈ S.M) :
    SatisfiesBoundedKMSStrip S.M S.xi G.U (2 * Real.pi) ↔
      ∀ s : ℝ, (G.U s).toClm = S.D.unitary (-s / (2 * Real.pi)) :=
  kms_flow_iff_modular S G (by positivity) hfix hpres

theorem bounded_kms_strip_of_kms_strip {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : StandardModularData H)
    (G : StronglyContUnitaryGroup H) {β : ℝ} (hβ : 0 < β)
    (hfix : ∀ s : ℝ, (G.U s).toClm S.xi = S.xi)
    (hpres : ∀ (s : ℝ) (a : H →L[ℂ] H), a ∈ S.M →
      (G.U s).toClm * a * (G.U (-s)).toClm ∈ S.M)
    (hkms : SatisfiesKMSStrip S.M S.xi G.U β) :
    SatisfiesBoundedKMSStrip S.M S.xi G.U β :=
  (kms_flow_iff_modular S G hβ hfix hpres).mpr
    (kms_flow_eq_modular S G hβ hfix hpres hkms)

theorem kms_flow_eq_modular_of_cyclic {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (xi : H) (hnorm : ‖xi‖ = 1)
    (hcyc : Dense {h : H | ∃ a : H →L[ℂ] H, a ∈ M ∧ a xi = h})
    (U : ℝ → UnitaryOp H)
    (hU0 : U 0 = UnitaryOp.one)
    (hUadd : ∀ s t : ℝ, (U (s + t)).toClm = (U s).toClm.comp (U t).toClm)
    {β : ℝ} (hβ : 0 < β)
    (hfix : ∀ s : ℝ, (U s).toClm xi = xi)
    (hpres : ∀ (s : ℝ) (a : H →L[ℂ] H), a ∈ M →
      (U s).toClm * a * (U (-s)).toClm ∈ M)
    (hkms : SatisfiesKMSStrip M xi U β) :
    ∃ hsep : ∀ a : H →L[ℂ] H, a ∈ M → a xi = 0 → a = 0,
      let C : CyclicSeparatingData H := ⟨M, xi, hnorm, hcyc, hsep⟩
      ∀ s : ℝ, (U s).toClm = C.toStandardModularData.D.unitary (-s / β) := by
  have hsep := separating_of_cyclic_kms M xi hcyc U hU0 hβ hkms
  have hcont := stronglyContinuous_of_unitaryGroup_kms M xi hcyc U hU0 hUadd hfix hβ.le hkms
  let G : StronglyContUnitaryGroup H := ⟨U, hU0, hUadd, hcont⟩
  let C : CyclicSeparatingData H := ⟨M, xi, hnorm, hcyc, hsep⟩
  exact ⟨hsep, kms_flow_eq_modular C.toStandardModularData G hβ hfix hpres hkms⟩

theorem standardModularData_unitary_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (S₁ S₂ : StandardModularData H)
    (hM : S₁.M = S₂.M) (hxi : S₁.xi = S₂.xi) :
    ∀ t : ℝ, S₁.D.unitary t = S₂.D.unitary t := by
  let G₂ : StronglyContUnitaryGroup H := scaledModularGroup S₂ 1
  have hfix : ∀ s : ℝ, (G₂.U s).toClm S₁.xi = S₁.xi := fun s => by
    rw [hxi]; exact S₂.fixes_xi (-s / 1)
  have hpres : ∀ (s : ℝ) (a : H →L[ℂ] H), a ∈ S₁.M →
      (G₂.U s).toClm * a * (G₂.U (-s)).toClm ∈ S₁.M := fun s a ha => by
    rw [hM] at ha ⊢
    change S₂.D.unitary (-s / 1) * a * S₂.D.unitary (-(-s) / 1) ∈ S₂.M
    rw [show -(-s) / 1 = -(-s / 1) by ring]
    exact S₂.modular_covariance (-s / 1) a ha
  have hkms : SatisfiesKMSStrip S₁.M S₁.xi G₂.U 1 := by
    rw [hM, hxi]
    exact SatisfiesBoundedKMSStrip.toKMSStrip (standardModularData_satisfiesBoundedKMSStrip S₂ one_pos)
  have h := kms_flow_eq_modular S₁ G₂ one_pos hfix hpres hkms
  intro t
  have ht := h (-t)
  change S₂.D.unitary (-(-t) / 1) = S₁.D.unitary (-(-t) / 1) at ht
  simpa using ht.symm

theorem kms_flow_eq_modular_of_bounded_spectrum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : StandardModularData H)
    (R : ℝ) (hR : ∀ x : H, S.D.HasSpectralSupport (Icc (-R) R) x)
    (G : StronglyContUnitaryGroup H) {β : ℝ} (hβ : 0 < β)
    (hfix : ∀ s : ℝ, (G.U s).toClm S.xi = S.xi)
    (hkms : SatisfiesBoundedKMSStrip S.M S.xi G.U β) :
    (∀ s : ℝ, (G.U s).toClm = S.D.unitary (-s / β)) ∧
    (∀ (s : ℝ) (a : H →L[ℂ] H), a ∈ S.M →
      (G.U s).toClm * a * (G.U (-s)).toClm ∈ S.M) := by
  haveI : Nontrivial H := ⟨⟨S.xi, 0, fun h => by simpa [h] using S.norm_xi⟩⟩
  let V := rescaledUnitaryGroup G (-β)
  let E := stoneSpectralPVMB (stonesEquivB.symm V)
  let D_V := borelRealSpectralCalculus E
  have hstone : BorelPVM.stoneGroupB E = V := stonesEquivB.apply_symm_apply V
  have hGU (s : ℝ) : (G.U s).toClm = ((BorelPVM.stoneGroupB E).U (-s / β)).toClm := by
    rw [hstone]
    change (G.U s).toClm = (G.U (-β * (-s / β))).toClm
    have hs : -β * (-s / β) = s := by field_simp [hβ.ne']
    rw [hs]
  have hDV_unit (t : ℝ) : D_V.unitary t = (G.U (-β * t)).toClm := by
    dsimp [D_V]; rw [borelRealSpectralCalculus_unitary_eq, hstone]; rfl
  have hgauss_id : ∀ (ε : ℝ) (hε : 0 < ε) {a b : H →L[ℂ] H}, a ∈ S.M → b ∈ S.M →
      inner ℂ ((star a) S.xi) (D_V.calculus (boundedSpecPhi β ε hβ hε) (b S.xi)) =
        inner ℂ ((star b) S.xi) (D_V.calculus (boundedSpecPsi β ε hβ hε) (a S.xi)) :=
    fun ε hε _ _ ha hb => boundedSpec_gaussian_id S.M S.xi G hβ hfix hkms ε hε ha hb
  have hstar_le : ∀ b ∈ S.M, ‖(star b) S.xi‖ ≤ Real.exp (R / 2) * ‖b S.xi‖ := by
    intro b hb
    have hhg := S.core_halfGraph b hb
    have hnorm := S.D.norm_halfGraph_le (hR (b S.xi)) (fun _ hu => hu.2) hhg
    rwa [S.J.norm_map] at hnorm
  have htrunc_le_orbit : ∀ (N : ℕ) (b : H →L[ℂ] H), b ∈ S.M →
      ∫ u, (Icc (-(N : ℝ)) N).indicator (fun u => Real.exp u) u
        ∂(BorelPVM.scalarPVMMeasureB E (b S.xi)) ≤ Real.exp R * ‖b S.xi‖ ^ 2 := by
    intro N b hb
    have hstep (k : ℕ) :
        ∫ u, (Icc (-(N : ℝ)) N).indicator
          (fun u => Real.exp (u - u ^ 2 / (4 * ((k : ℝ) + 1) * β ^ 2))) u
          ∂(BorelPVM.scalarPVMMeasureB E (b S.xi)) ≤ Real.exp R * ‖b S.xi‖ ^ 2 := by
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hid := hgauss_id ((k : ℝ) + 1) hk hb (star_mem hb)
      rw [star_star] at hid
      have hre := congrArg Complex.re hid
      have hL : (inner ℂ ((star b) S.xi)
          (D_V.calculus (boundedSpecPhi β ((k : ℝ) + 1) hβ hk) ((star b) S.xi))).re ≤
          ‖(star b) S.xi‖ ^ 2 := by
        change (inner ℂ ((star b) S.xi)
          (BorelPVM.offDiagOpB E (boundedSpecPhi β ((k : ℝ) + 1) hβ hk) _ _ ((star b) S.xi))).re ≤ _
        rw [BorelPVM.inner_offDiagOpB_self]
        have h1 : (∫ u, boundedSpecPhi β ((k : ℝ) + 1) hβ hk u
            ∂(BorelPVM.scalarPVMMeasureB E ((star b) S.xi))).re =
            ∫ u, Real.exp (-(u ^ 2) / (4 * ((k : ℝ) + 1) * β ^ 2))
              ∂(BorelPVM.scalarPVMMeasureB E ((star b) S.xi)) := by
          dsimp [boundedSpecPhi]; rw [integral_complex_ofReal, Complex.ofReal_re]
        rw [h1]
        have hle1 : ∫ u, Real.exp (-(u ^ 2) / (4 * ((k : ℝ) + 1) * β ^ 2))
            ∂(BorelPVM.scalarPVMMeasureB E ((star b) S.xi)) ≤
            ∫ _u, (1 : ℝ) ∂(BorelPVM.scalarPVMMeasureB E ((star b) S.xi)) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun u => (Real.exp_pos _).le)
            (integrable_const 1) (ae_of_all _ fun u => ?_)
          exact Real.exp_le_one_iff.mpr
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg u)) (by positivity))
        refine hle1.trans_eq ?_
        rw [integral_const, smul_eq_mul, mul_one, Measure.real,
          BorelPVM.scalarPVMMeasureB_apply E ((star b) S.xi) Set.univ MeasurableSet.univ,
          E.proj_univ]
        simp only [OrthogonalProjection.id, ContinuousLinearMap.id_apply, ← sq,
          ENNReal.toReal_ofReal (sq_nonneg _)]
      have hR_eq : (inner ℂ (b S.xi)
          (D_V.calculus (boundedSpecPsi β ((k : ℝ) + 1) hβ hk) (b S.xi))).re =
          ∫ u, Real.exp (u - u ^ 2 / (4 * ((k : ℝ) + 1) * β ^ 2))
            ∂(BorelPVM.scalarPVMMeasureB E (b S.xi)) := by
        change (inner ℂ (b S.xi)
          (BorelPVM.offDiagOpB E (boundedSpecPsi β ((k : ℝ) + 1) hβ hk) _ _ (b S.xi))).re = _
        rw [BorelPVM.inner_offDiagOpB_self]
        dsimp [boundedSpecPsi]; rw [integral_complex_ofReal, Complex.ofReal_re]
      have hind_le : ∫ u, (Icc (-(N : ℝ)) N).indicator
            (fun u => Real.exp (u - u ^ 2 / (4 * ((k : ℝ) + 1) * β ^ 2))) u
            ∂(BorelPVM.scalarPVMMeasureB E (b S.xi)) ≤
          ∫ u, Real.exp (u - u ^ 2 / (4 * ((k : ℝ) + 1) * β ^ 2))
            ∂(BorelPVM.scalarPVMMeasureB E (b S.xi)) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun u => by
          by_cases hu : u ∈ Icc (-(N : ℝ)) N
          · rw [indicator_of_mem hu]; exact (Real.exp_pos _).le
          · rw [indicator_of_notMem hu]; exact le_rfl)
          ((integrable_const (Real.exp (((k : ℝ) + 1) * β ^ 2))).mono'
            (by fun_prop : Continuous fun u : ℝ =>
              Real.exp (u - u ^ 2 / (4 * ((k : ℝ) + 1) * β ^ 2))).aestronglyMeasurable
            (ae_of_all _ fun u => by
              rw [Real.norm_of_nonneg (Real.exp_pos _).le]
              exact boundedSpecPsi_exp_le β ((k : ℝ) + 1) hβ hk u))
          (ae_of_all _ fun u => by
            by_cases hu : u ∈ Icc (-(N : ℝ)) N
            · rw [indicator_of_mem hu]
            · rw [indicator_of_notMem hu]; exact (Real.exp_pos _).le)
      have hsqR : ‖(star b) S.xi‖ ^ 2 ≤ Real.exp R * ‖b S.xi‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (hstar_le b hb) 2
        rw [mul_pow, ← exp_eq_sq_exp_half R] at h1
        exact h1
      linarith
    have htend : Tendsto (fun k : ℕ =>
        ∫ u, (Icc (-(N : ℝ)) N).indicator
          (fun u => Real.exp (u - u ^ 2 / (4 * ((k : ℝ) + 1) * β ^ 2))) u
          ∂(BorelPVM.scalarPVMMeasureB E (b S.xi))) atTop
        (𝓝 (∫ u, (Icc (-(N : ℝ)) N).indicator (fun u => Real.exp u) u
          ∂(BorelPVM.scalarPVMMeasureB E (b S.xi)))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => Real.exp (N : ℝ))
        (fun k => ((by fun_prop : Continuous fun u : ℝ =>
          Real.exp (u - u ^ 2 / (4 * ((k : ℝ) + 1) * β ^ 2))).measurable.indicator
            measurableSet_Icc).aestronglyMeasurable)
        (integrable_const _)
        (fun k => ae_of_all _ fun u => by
          by_cases hu : u ∈ Icc (-(N : ℝ)) N
          · rw [indicator_of_mem hu, Real.norm_of_nonneg (Real.exp_pos _).le]
            exact Real.exp_le_exp.mpr (by
              have hnn : 0 ≤ u ^ 2 / (4 * ((k : ℝ) + 1) * β ^ 2) := by positivity
              linarith [hu.2])
          · rw [indicator_of_notMem hu, norm_zero]; exact (Real.exp_pos _).le)
        (ae_of_all _ fun u => by
          by_cases hu : u ∈ Icc (-(N : ℝ)) N
          · simp_rw [indicator_of_mem hu]
            have h0 : Tendsto (fun k : ℕ => u ^ 2 / (4 * ((k : ℝ) + 1) * β ^ 2)) atTop (𝓝 0) := by
              have hd : Tendsto (fun k : ℕ => 4 * ((k : ℝ) + 1) * β ^ 2) atTop atTop :=
                ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
                  (by norm_num : (0 : ℝ) < 4)).atTop_mul_const (sq_pos_of_pos hβ)
              exact tendsto_const_nhds.div_atTop hd
            have hsub := tendsto_const_nhds (x := u) |>.sub h0
            rw [sub_zero] at hsub
            exact (Real.continuous_exp.tendsto u).comp hsub
          · simp_rw [indicator_of_notMem hu]; exact tendsto_const_nhds)
    exact le_of_tendsto htend (Eventually.of_forall hstep)
  have htrunc_le_all : ∀ (N : ℕ) (v : H),
      ∫ u, (Icc (-(N : ℝ)) N).indicator (fun u => Real.exp u) u
        ∂(BorelPVM.scalarPVMMeasureB E v) ≤ Real.exp R * ‖v‖ ^ 2 := by
    intro N v
    let gN : ℝ → ℂ := fun u => (Icc (-(N : ℝ)) N).indicator (fun u => (Real.exp u : ℂ)) u
    have hmN : Measurable gN :=
      (Complex.continuous_ofReal.comp Real.continuous_exp).measurable.indicator measurableSet_Icc
    have hbN : ∀ u, ‖gN u‖ ≤ Real.exp (N : ℝ) := fun u => by
      by_cases hu : u ∈ Icc (-(N : ℝ)) N
      · simp only [gN, indicator_of_mem hu, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr hu.2
      · simp only [gN, indicator_of_notMem hu, norm_zero]; exact (Real.exp_pos _).le
    have heq_op (w : H) : ∫ u, (Icc (-(N : ℝ)) N).indicator (fun u => Real.exp u) u
        ∂(BorelPVM.scalarPVMMeasureB E w) =
        (inner ℂ w (BorelPVM.offDiagOpB E gN hmN hbN w)).re := by
      rw [BorelPVM.inner_offDiagOpB_self]
      have hcast : gN = fun u => (((Icc (-(N : ℝ)) N).indicator (fun u => Real.exp u) u : ℝ) : ℂ) := by
        funext u
        by_cases hu : u ∈ Icc (-(N : ℝ)) N <;> simp [gN, indicator_of_mem, indicator_of_notMem, hu]
      rw [hcast, integral_complex_ofReal, Complex.ofReal_re]
    rw [heq_op]
    refine S.cyclic.induction ?_
      (isClosed_le (Complex.continuous_re.comp
        (continuous_id.inner (BorelPVM.offDiagOpB E gN hmN hbN).continuous))
        (continuous_const.mul (continuous_norm.pow 2))) v
    rintro _ ⟨b, hb, rfl⟩
    rw [← heq_op]
    exact htrunc_le_orbit N b hb
  have hproj_gt_zero : ∀ v : H,
      (E.proj (Ioi (R + 1)) measurableSet_Ioi).toClm v = 0 := by
    intro v
    have hIcc_sub : ∀ N : ℕ, (E.proj (Ioc (R + 1) (N : ℝ)) measurableSet_Ioc).toClm v = 0 := by
      intro N
      let S_N := Ioc (R + 1) (N : ℝ)
      let w := (E.proj S_N measurableSet_Ioc).toClm v
      have hle_N : ∫ u, (Icc (-(N : ℝ)) N).indicator (fun u => Real.exp u) u
          ∂(BorelPVM.scalarPVMMeasureB E w) ≤ Real.exp R * ‖w‖ ^ 2 := htrunc_le_all N w
      by_cases hRN : R + 1 < (N : ℝ)
      · have hS_sub : S_N ⊆ Icc (-(N : ℝ)) N := fun u hu => by
          have hRnn : 0 ≤ R := by
            by_contra hlt
            push Not at hlt
            have hempty : Icc (-R) R = ∅ := Set.Icc_eq_empty (by linarith)
            have h0 : S.D.calculus 1 S.xi = 0 := hR S.xi 1 (by simp [hempty])
            rw [map_one] at h0
            change S.xi = 0 at h0
            have := S.norm_xi; rw [h0, norm_zero] at this; norm_num at this
          exact ⟨by linarith [hu.1], hu.2⟩
        have hmu_w : (BorelPVM.scalarPVMMeasureB E w) S_N = ENNReal.ofReal (‖w‖ ^ 2) := by
          rw [BorelPVM.scalarPVMMeasureB_apply E w S_N measurableSet_Ioc]
          have hidem : (E.proj S_N measurableSet_Ioc).toClm w = w := by
            dsimp [w]
            exact congrArg (fun T : H →L[ℂ] H => T v) (E.proj S_N measurableSet_Ioc).idempotent
          rw [hidem, ← sq]
        have hlow : Real.exp (R + 1) * ‖w‖ ^ 2 ≤
            ∫ u, (Icc (-(N : ℝ)) N).indicator (fun u => Real.exp u) u
              ∂(BorelPVM.scalarPVMMeasureB E w) := by
          have h1 : Real.exp (R + 1) * ‖w‖ ^ 2 =
              ∫ u, S_N.indicator (fun _ => Real.exp (R + 1)) u
                ∂(BorelPVM.scalarPVMMeasureB E w) := by
            rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_comm,
              Measure.real, hmu_w, ENNReal.toReal_ofReal (sq_nonneg _)]
          rw [h1]
          refine integral_mono_of_nonneg (ae_of_all _ fun u => by
            by_cases hu : u ∈ S_N
            · rw [indicator_of_mem hu]; exact (Real.exp_pos _).le
            · rw [indicator_of_notMem hu]; exact le_rfl)
            ((integrable_const (Real.exp (N : ℝ))).mono'
              (Real.continuous_exp.measurable.indicator measurableSet_Icc).aestronglyMeasurable
              (ae_of_all _ fun u => by
                by_cases hu : u ∈ Icc (-(N : ℝ)) N
                · rw [indicator_of_mem hu, Real.norm_of_nonneg (Real.exp_pos _).le]
                  exact Real.exp_le_exp.mpr hu.2
                · rw [indicator_of_notMem hu, norm_zero]; exact (Real.exp_pos _).le))
            (ae_of_all _ fun u => by
              by_cases hu : u ∈ S_N
              · rw [indicator_of_mem hu, indicator_of_mem (hS_sub hu)]
                exact Real.exp_le_exp.mpr hu.1.le
              · rw [indicator_of_notMem hu]
                by_cases hu' : u ∈ Icc (-(N : ℝ)) N
                · rw [indicator_of_mem hu']; exact (Real.exp_pos _).le
                · rw [indicator_of_notMem hu'])
        have hlt_exp : Real.exp R < Real.exp (R + 1) := Real.exp_lt_exp.mpr (by linarith)
        have hsq0 : ‖w‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖w‖]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      · have hempty : S_N = ∅ := Set.Ioc_eq_empty (by linarith)
        have hp : E.proj S_N measurableSet_Ioc = E.proj ∅ MeasurableSet.empty := by congr 1
        change (E.proj S_N measurableSet_Ioc).toClm v = 0
        rw [hp, E.proj_empty]; rfl
    have htend : Tendsto (fun N : ℕ => (E.proj (Ioc (R + 1) (N : ℝ)) measurableSet_Ioc).toClm v)
        atTop (𝓝 ((E.proj (Ioi (R + 1)) measurableSet_Ioi).toClm v)) := by
      have h := BorelPVM.offDiagOpB_tendsto_strong E
        (g := fun N u => (Ioc (R + 1) (N : ℝ)).indicator (fun _ => (1 : ℂ)) u)
        (G := (Ioi (R + 1)).indicator (fun _ => (1 : ℂ))) (C := 1)
        (fun N => measurable_const.indicator measurableSet_Ioc)
        (fun N u => by
          by_cases hu : u ∈ Ioc (R + 1) (N : ℝ) <;> simp [indicator_of_mem, indicator_of_notMem, hu])
        (measurable_const.indicator measurableSet_Ioi)
        (fun u => by
          by_cases hu : u ∈ Ioi (R + 1) <;> simp [indicator_of_mem, indicator_of_notMem, hu])
        (fun u => by
          by_cases hu : u ∈ Ioi (R + 1)
          · rw [indicator_of_mem hu]
            obtain ⟨N, hN⟩ := exists_nat_ge u
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [eventually_ge_atTop N] with n hn
            rw [Set.indicator_of_mem (show u ∈ Ioc (R + 1) (n : ℝ) from
              ⟨hu, hN.trans (Nat.cast_le.mpr hn)⟩)]
          · rw [indicator_of_notMem hu]
            refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
            dsimp only
            rw [Set.indicator_of_notMem (show u ∉ Ioc (R + 1) (n : ℝ) from fun h => hu h.1)]) v
      rw [BorelPVM.offDiagOpB_indicator E measurableSet_Ioi] at h
      refine h.congr fun N => ?_
      rw [BorelPVM.offDiagOpB_indicator E measurableSet_Ioc]
    simp_rw [hIcc_sub] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  let expCap : ℝ → ℂ := fun u => (Iic (R + 1)).indicator (fun u => (Real.exp u : ℂ)) u
  have hm_cap : Measurable expCap :=
    (Complex.continuous_ofReal.comp Real.continuous_exp).measurable.indicator measurableSet_Iic
  have hb_cap : ∀ u, ‖expCap u‖ ≤ Real.exp (R + 1) := fun u => by
    by_cases hu : u ∈ Iic (R + 1)
    · simp only [expCap, indicator_of_mem hu, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr hu
    · simp only [expCap, indicator_of_notMem hu, norm_zero]; exact (Real.exp_pos _).le
  let Δ_V : H →L[ℂ] H := BorelPVM.offDiagOpB E expCap hm_cap hb_cap
  have hP_Iic_eq : ∀ v : H, (E.proj (Iic (R + 1)) measurableSet_Iic).toClm v = v := by
    intro v
    have hdisj : Disjoint (Iic (R + 1)) (Ioi (R + 1)) :=
      Set.disjoint_left.mpr fun u hu1 hu2 => not_lt_of_ge (Set.mem_Iic.mp hu1) (Set.mem_Ioi.mp hu2)
    have hpair := E.proj_pair_add measurableSet_Iic measurableSet_Ioi hdisj v
    have hu : Iic (R + 1) ∪ Ioi (R + 1) = Set.univ := Set.Iic_union_Ioi
    have hpu : E.proj (Iic (R + 1) ∪ Ioi (R + 1)) (measurableSet_Iic.union measurableSet_Ioi) =
        E.proj Set.univ MeasurableSet.univ := by congr 1
    rw [hpu, E.proj_univ, hproj_gt_zero v, add_zero] at hpair
    exact hpair.symm
  have htend_phi (v : H) : Tendsto (fun k : ℕ =>
      D_V.calculus (boundedSpecPhi β ((k : ℝ) + 1) hβ (by positivity)) v) atTop (𝓝 v) := by
    have h := BorelPVM.offDiagOpB_tendsto_strong E
      (g := fun k u => (boundedSpecPhi β ((k : ℝ) + 1) hβ (by positivity) : ℝ → ℂ) u)
      (G := fun _ => (1 : ℂ)) (C := 1)
      (fun k => (boundedSpecPhi β ((k : ℝ) + 1) hβ (by positivity)).continuous.measurable)
      (fun k u => by
        dsimp [boundedSpecPhi]
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg u)) (by positivity)))
      measurable_const (fun _ => by simp)
      (fun u => by
        have h0 : Tendsto (fun k : ℕ => -(u ^ 2) / (4 * ((k : ℝ) + 1) * β ^ 2)) atTop (𝓝 0) := by
          have hd : Tendsto (fun k : ℕ => 4 * ((k : ℝ) + 1) * β ^ 2) atTop atTop :=
            ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
              (by norm_num : (0 : ℝ) < 4)).atTop_mul_const (sq_pos_of_pos hβ)
          exact tendsto_const_nhds.div_atTop hd
        have he := ((Complex.continuous_ofReal.comp Real.continuous_exp).tendsto 0).comp h0
        rw [Function.comp_apply, Real.exp_zero, Complex.ofReal_one] at he
        exact he) v
    rw [BorelPVM.offDiagOpB_one, _root_.one_apply_eq_self] at h
    refine h.congr fun k => ?_
    exact congrArg (fun T : H →L[ℂ] H => T v) (BorelPVM.offDiagOpB_congr E rfl _ _ _ _)
  have htend_psi (v : H) : Tendsto (fun k : ℕ =>
      D_V.calculus (boundedSpecPsi β ((k : ℝ) + 1) hβ (by positivity)) v) atTop (𝓝 (Δ_V v)) := by
    let ψ (k : ℕ) : BoundedContinuousFunction ℝ ℂ :=
      boundedSpecPsi β ((k : ℝ) + 1) hβ (by positivity)
    have hproj_eq (k : ℕ) :
        D_V.calculus (ψ k) v =
          BorelPVM.offDiagOpB E
            (fun u => (Iic (R + 1)).indicator (fun _ => (1 : ℂ)) u * ψ k u)
            ((measurable_const.indicator measurableSet_Iic).mul (ψ k).continuous.measurable)
            (C := Real.exp (R + 1))
            (fun u => by
              by_cases hu : u ∈ Iic (R + 1)
              · rw [indicator_of_mem hu, one_mul]
                dsimp [ψ, boundedSpecPsi]
                rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
                exact Real.exp_le_exp.mpr (by
                  have hnn : 0 ≤ u ^ 2 / (4 * ((k : ℝ) + 1) * β ^ 2) := by positivity
                  linarith [Set.mem_Iic.mp hu])
              · rw [indicator_of_notMem hu, zero_mul, norm_zero]; exact (Real.exp_pos _).le) v := by
      have hpr := BorelPVM.offDiagOpB_proj_right_of E
        (ψ k) (ψ k).continuous.measurable (ψ k).norm_coe_le_norm measurableSet_Iic
        ((measurable_const.indicator measurableSet_Iic).mul (ψ k).continuous.measurable)
        (C := ‖ψ k‖)
        (fun u => by
          by_cases hu : u ∈ Iic (R + 1)
          · rw [indicator_of_mem hu, one_mul]; exact (ψ k).norm_coe_le_norm u
          · rw [indicator_of_notMem hu, zero_mul, norm_zero]; exact norm_nonneg _)
      have hv := congrArg (fun T : H →L[ℂ] H => T v) hpr
      change D_V.calculus (ψ k) ((E.proj (Iic (R + 1)) measurableSet_Iic).toClm v) = _ at hv
      rw [hP_Iic_eq v] at hv
      rw [hv]
      exact congrArg (fun T : H →L[ℂ] H => T v) (BorelPVM.offDiagOpB_congr E rfl _ _ _ _)
    have h := BorelPVM.offDiagOpB_tendsto_strong E
      (g := fun k u => (Iic (R + 1)).indicator (fun _ => (1 : ℂ)) u * ψ k u)
      (G := expCap) (C := Real.exp (R + 1))
      (fun k => (measurable_const.indicator measurableSet_Iic).mul (ψ k).continuous.measurable)
      (fun k u => by
        by_cases hu : u ∈ Iic (R + 1)
        · rw [indicator_of_mem hu, one_mul]
          dsimp [ψ, boundedSpecPsi]
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.mpr (by
            have hnn : 0 ≤ u ^ 2 / (4 * ((k : ℝ) + 1) * β ^ 2) := by positivity
            linarith [Set.mem_Iic.mp hu])
        · rw [indicator_of_notMem hu, zero_mul, norm_zero]; exact (Real.exp_pos _).le)
      hm_cap hb_cap
      (fun u => by
        by_cases hu : u ∈ Iic (R + 1)
        · simp_rw [expCap, indicator_of_mem hu, one_mul]
          have h0 : Tendsto (fun k : ℕ => u ^ 2 / (4 * ((k : ℝ) + 1) * β ^ 2)) atTop (𝓝 0) := by
            have hd : Tendsto (fun k : ℕ => 4 * ((k : ℝ) + 1) * β ^ 2) atTop atTop :=
              ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
                (by norm_num : (0 : ℝ) < 4)).atTop_mul_const (sq_pos_of_pos hβ)
            exact tendsto_const_nhds.div_atTop hd
          have hsub := tendsto_const_nhds (x := u) |>.sub h0
          rw [sub_zero] at hsub
          exact (Complex.continuous_ofReal.comp Real.continuous_exp).tendsto u |>.comp hsub
        · simp_rw [expCap, indicator_of_notMem hu, zero_mul]; exact tendsto_const_nhds) v
    refine h.congr fun k => (hproj_eq k).symm
  let Δ_S : H →L[ℂ] H := S.D.calculus
    (RealSpectralCalculus.upperHalfExponential R * RealSpectralCalculus.upperHalfExponential R)
  have hΔ_eq : Δ_V = Δ_S := by
    ext x
    apply ext_inner_left ℂ
    intro y
    have hboth : ∀ a ∈ S.M, ∀ b ∈ S.M,
        inner ℂ (b S.xi) (Δ_V (a S.xi)) = inner ℂ (b S.xi) (Δ_S (a S.xi)) := by
      intro a ha b hb
      have hseq : ∀ k : ℕ,
          inner ℂ ((star a) S.xi) (D_V.calculus (boundedSpecPhi β ((k : ℝ) + 1) hβ (by positivity))
            ((star b) S.xi)) =
          inner ℂ (b S.xi) (D_V.calculus (boundedSpecPsi β ((k : ℝ) + 1) hβ (by positivity))
            (a S.xi)) := fun k => by
        have h := hgauss_id ((k : ℝ) + 1) (by positivity) ha (star_mem hb)
        rwa [star_star] at h
      have ht1 : Tendsto (fun k : ℕ =>
          inner ℂ ((star a) S.xi)
            (D_V.calculus (boundedSpecPhi β ((k : ℝ) + 1) hβ (by positivity)) ((star b) S.xi)))
          atTop (𝓝 (inner ℂ ((star a) S.xi) ((star b) S.xi))) :=
        (continuous_const.inner continuous_id).tendsto _ |>.comp (htend_phi ((star b) S.xi))
      have ht2 : Tendsto (fun k : ℕ =>
          inner ℂ (b S.xi)
            (D_V.calculus (boundedSpecPsi β ((k : ℝ) + 1) hβ (by positivity)) (a S.xi)))
          atTop (𝓝 (inner ℂ (b S.xi) (Δ_V (a S.xi)))) :=
        (continuous_const.inner continuous_id).tendsto _ |>.comp (htend_psi (a S.xi))
      have hlim : inner ℂ (b S.xi) (Δ_V (a S.xi)) = inner ℂ ((star a) S.xi) ((star b) S.xi) :=
        tendsto_nhds_unique ht2 (ht1.congr hseq)
      rw [hlim]
      have hJ := antiunitary_inner S.J ((star b) S.xi) ((star a) S.xi)
      rw [Complex.star_def, inner_conj_symm] at hJ
      rw [← hJ]
      have ha_hg : S.J ((star a) S.xi) =
          S.D.calculus (RealSpectralCalculus.upperHalfExponential R) (a S.xi) :=
        S.D.halfGraph_unique (S.core_halfGraph a ha)
          ((hR (a S.xi)).halfGraph (fun _ hu => hu.2))
      have hb_hg : S.J ((star b) S.xi) =
          S.D.calculus (RealSpectralCalculus.upperHalfExponential R) (b S.xi) :=
        S.D.halfGraph_unique (S.core_halfGraph b hb)
          ((hR (b S.xi)).halfGraph (fun _ hu => hu.2))
      rw [ha_hg, hb_hg]
      have hU_sa : star (S.D.calculus (RealSpectralCalculus.upperHalfExponential R)) =
          S.D.calculus (RealSpectralCalculus.upperHalfExponential R) := by
        have hstar : star (RealSpectralCalculus.upperHalfExponential R) =
            RealSpectralCalculus.upperHalfExponential R := by
          ext u
          change star ((Real.exp (min R u / 2) : ℝ) : ℂ) = ((Real.exp (min R u / 2) : ℝ) : ℂ)
          exact Complex.conj_ofReal _
        rw [← map_star, hstar]
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, hU_sa]
      change inner ℂ (b S.xi) ((S.D.calculus (RealSpectralCalculus.upperHalfExponential R) *
        S.D.calculus (RealSpectralCalculus.upperHalfExponential R)) (a S.xi)) = _
      rw [← map_mul]
    refine S.cyclic.induction ?_
      (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)) y
    rintro _ ⟨b, hb, rfl⟩
    refine S.cyclic.induction ?_
      (isClosed_eq (continuous_const.inner Δ_V.continuous)
        (continuous_const.inner Δ_S.continuous)) x
    rintro _ ⟨a, ha, rfl⟩
    exact hboth a ha b hb
  have hres_eq : S.D.calculus (modularResolvent 0) = D_V.calculus (modularResolvent 0) := by
    have hmul_S : (1 + Δ_S) * S.D.calculus (modularResolvent 0) = 1 := by
      ext v
      have h1 : (1 + Δ_S) (S.D.calculus (modularResolvent 0) v) =
          S.D.calculus ((1 + RealSpectralCalculus.upperHalfExponential R *
            RealSpectralCalculus.upperHalfExponential R) * modularResolvent 0) v := by
        symm
        rw [map_mul, map_add, map_one]
        rfl
      change (1 + Δ_S) (S.D.calculus (modularResolvent 0) v) = v
      rw [h1]
      exact (hR v).fixed fun u hu => by
        change (1 + (Real.exp (min R u / 2) : ℂ) * (Real.exp (min R u / 2) : ℂ)) *
          modularResolvent 0 u = 1
        rw [modularResolvent_zero_apply, min_eq_right hu.2, ← Complex.ofReal_mul, ← Real.exp_add,
          add_halves, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_mul]
        exact_mod_cast mul_inv_cancel₀ (by positivity : 1 + Real.exp u ≠ 0)
    have hmul_V : D_V.calculus (modularResolvent 0) * (1 + Δ_V) = 1 := by
      ext v
      change D_V.calculus (modularResolvent 0) (v + Δ_V v) = v
      let indIic : ℝ → ℂ := (Iic (R + 1)).indicator (fun _ => (1 : ℂ))
      have hm_ind : Measurable indIic := measurable_const.indicator measurableSet_Iic
      have hb_ind : ∀ u, ‖indIic u‖ ≤ 1 := fun u => by
        by_cases hu : u ∈ Iic (R + 1)
        · simp [indIic, indicator_of_mem hu]
        · simp [indIic, indicator_of_notMem hu]
      let fSum : ℝ → ℂ := fun u => indIic u + expCap u
      have hm_sum : Measurable fSum := hm_ind.add hm_cap
      have hb_sum : ∀ u, ‖fSum u‖ ≤ 1 + Real.exp (R + 1) := fun u =>
        (norm_add_le _ _).trans (add_le_add (hb_ind u) (hb_cap u))
      have h1 : v + Δ_V v = BorelPVM.offDiagOpB E fSum hm_sum hb_sum v := by
        have hadd := BorelPVM.offDiagOpB_add E indIic expCap hm_ind hb_ind hm_cap hb_cap hm_sum hb_sum
        have hv := congrArg (fun T : H →L[ℂ] H => T v) hadd
        change BorelPVM.offDiagOpB E fSum hm_sum hb_sum v =
          BorelPVM.offDiagOpB E indIic hm_ind hb_ind v + Δ_V v at hv
        rw [BorelPVM.offDiagOpB_indicator E measurableSet_Iic, hP_Iic_eq v] at hv
        exact hv.symm
      rw [h1]
      change ((BorelPVM.offDiagOpB E (modularResolvent 0) _ _).comp
        (BorelPVM.offDiagOpB E fSum hm_sum hb_sum)) v = v
      have hmul := BorelPVM.offDiagOpB_mul E (modularResolvent 0) fSum
        (modularResolvent 0).continuous.measurable (modularResolvent 0).norm_coe_le_norm
        hm_sum hb_sum (hm_sum.mul (modularResolvent 0).continuous.measurable)
        (Cp := (1 + Real.exp (R + 1)) * ‖modularResolvent 0‖)
        (fun u => by
          rw [norm_mul]
          exact mul_le_mul (hb_sum u) ((modularResolvent 0).norm_coe_le_norm u)
            (norm_nonneg _) (by positivity))
      rw [hmul]
      have hfun : (fun u => fSum u * modularResolvent 0 u) = indIic := by
        funext u
        by_cases hu : u ∈ Iic (R + 1)
        · have h1' : indIic u = 1 := indicator_of_mem hu _
          have h2' : expCap u = (Real.exp u : ℂ) := indicator_of_mem hu _
          dsimp only [fSum]
          rw [h1', h2', modularResolvent_zero_apply, ← Complex.ofReal_one, ← Complex.ofReal_add,
            ← Complex.ofReal_mul]
          exact_mod_cast mul_inv_cancel₀ (by positivity : 1 + Real.exp u ≠ 0)
        · have h1' : indIic u = 0 := indicator_of_notMem hu _
          have h2' : expCap u = 0 := indicator_of_notMem hu _
          dsimp only [fSum]
          rw [h1', h2', add_zero, zero_mul]
      rw [BorelPVM.offDiagOpB_congr E hfun _ _ hm_ind hb_ind,
        BorelPVM.offDiagOpB_indicator E measurableSet_Iic, hP_Iic_eq v]
    calc
      S.D.calculus (modularResolvent 0) = 1 * S.D.calculus (modularResolvent 0) := (one_mul _).symm
      _ = (D_V.calculus (modularResolvent 0) * (1 + Δ_V)) * S.D.calculus (modularResolvent 0) := by
        rw [hmul_V]
      _ = D_V.calculus (modularResolvent 0) * ((1 + Δ_S) * S.D.calculus (modularResolvent 0)) := by
        rw [hΔ_eq, mul_assoc]
      _ = D_V.calculus (modularResolvent 0) := by rw [hmul_S, mul_one]
  have hcalc := realSpectralCalculus_eq_of_eq_on_resolvent S.D D_V hres_eq
  have heq : ∀ s : ℝ, (G.U s).toClm = S.D.unitary (-s / β) := by
    intro s
    have hu := hcalc (spectralCharacter (-s / β))
    change S.D.unitary (-s / β) = D_V.unitary (-s / β) at hu
    rw [hDV_unit (-s / β)] at hu
    have hs : -β * (-s / β) = s := by field_simp [hβ.ne']
    rw [hs] at hu
    exact hu.symm
  refine ⟨heq, fun s a ha => ?_⟩
  rw [heq s, heq (-s), show -(-s) / β = -(-s / β) by ring]
  exact S.modular_covariance (-s / β) a ha

end MainUniqueness

section WedgeCorollaries

theorem wedge_kms_2pi_flow_eq_boost (m : ℝ) (hm : 0 < m)
    (G : StronglyContUnitaryGroup (ScalarFockSpace m hm))
    (hfix : ∀ s : ℝ, (G.U s).toClm (vacuum (OneParticleSpace m hm)) =
      vacuum (OneParticleSpace m hm))
    (hpres : ∀ (s : ℝ) (a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm),
      a ∈ wedgeVN m hm → (G.U s).toClm * a * (G.U (-s)).toClm ∈ wedgeVN m hm)
    (hkms : SatisfiesKMSStrip (wedgeVN m hm) (vacuum (OneParticleSpace m hm))
      G.U (2 * Real.pi)) :
    ∀ (s : ℝ) (x : ScalarFockSpace m hm),
      (G.U s).toClm x = poincare m hm (0, xBoost s) x := by
  have h := kms_flow_eq_modular (wedgeStandardModularData m hm) G (by positivity) hfix hpres hkms
  intro s x
  rw [h s, bisognano_wichmann_modular_flow]
  have hs : -2 * Real.pi * (-s / (2 * Real.pi)) = s := by
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]
  rw [hs]

theorem wedge_kms_2pi_flow_iff_boost (m : ℝ) (hm : 0 < m)
    (G : StronglyContUnitaryGroup (ScalarFockSpace m hm))
    (hfix : ∀ s : ℝ, (G.U s).toClm (vacuum (OneParticleSpace m hm)) =
      vacuum (OneParticleSpace m hm))
    (hpres : ∀ (s : ℝ) (a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm),
      a ∈ wedgeVN m hm → (G.U s).toClm * a * (G.U (-s)).toClm ∈ wedgeVN m hm) :
    SatisfiesBoundedKMSStrip (wedgeVN m hm) (vacuum (OneParticleSpace m hm))
        G.U (2 * Real.pi) ↔
      ∀ (s : ℝ) (x : ScalarFockSpace m hm),
        (G.U s).toClm x = poincare m hm (0, xBoost s) x := by
  constructor
  · intro hkms
    exact wedge_kms_2pi_flow_eq_boost m hm G hfix hpres hkms.toKMSStrip
  · intro hboost a b ha hb
    obtain ⟨F, hcont, hdiff, hbdd, hbot, htop⟩ := rindler_vacuum_kms_2pi m hm ha hb
    refine ⟨F, hcont, hdiff, hbdd, fun s => ?_, fun s => ?_⟩
    · rw [hbot s]
      let Ω : ScalarFockSpace m hm := vacuum (OneParticleSpace m hm)
      have h1 : ((G.U s).toClm * b * (G.U (-s)).toClm) Ω =
          poincare m hm (0, xBoost s) (b (poincare m hm (0, xBoost (-s)) Ω)) := by
        change (G.U s).toClm (b ((G.U (-s)).toClm Ω)) = _
        rw [hboost (-s) Ω, hboost s (b (poincare m hm (0, xBoost (-s)) Ω))]
      exact congrArg (fun v => inner ℂ Ω (a v)) h1.symm
    · rw [htop s]
      let Ω : ScalarFockSpace m hm := vacuum (OneParticleSpace m hm)
      have h1 : ((G.U s).toClm * b * (G.U (-s)).toClm) (a Ω) =
          poincare m hm (0, xBoost s) (b (poincare m hm (0, xBoost (-s)) (a Ω))) := by
        change (G.U s).toClm (b ((G.U (-s)).toClm (a Ω))) = _
        rw [hboost (-s) (a Ω), hboost s (b (poincare m hm (0, xBoost (-s)) (a Ω)))]
      exact congrArg (inner ℂ Ω) h1.symm

theorem wedge_kms_unruh_flow_iff_boost (m : ℝ) (hm : 0 < m)
    {κ : ℝ} (hκ : 0 < κ)
    (G : StronglyContUnitaryGroup (ScalarFockSpace m hm))
    (hfix : ∀ τ : ℝ, (G.U τ).toClm (vacuum (OneParticleSpace m hm)) =
      vacuum (OneParticleSpace m hm))
    (hpres : ∀ (τ : ℝ) (a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm),
      a ∈ wedgeVN m hm → (G.U τ).toClm * a * (G.U (-τ)).toClm ∈ wedgeVN m hm) :
    SatisfiesBoundedKMSStrip (wedgeVN m hm) (vacuum (OneParticleSpace m hm))
        G.U (2 * Real.pi / κ) ↔
      ∀ (τ : ℝ) (x : ScalarFockSpace m hm),
        (G.U τ).toClm x = poincare m hm (0, xBoost (κ * τ)) x := by
  constructor
  · intro hkms
    have h := kms_flow_eq_modular (wedgeStandardModularData m hm) G
      (by positivity : 0 < 2 * Real.pi / κ) hfix hpres hkms.toKMSStrip
    intro τ x
    rw [h τ, bisognano_wichmann_modular_flow]
    have hτ : -2 * Real.pi * (-τ / (2 * Real.pi / κ)) = κ * τ := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi, hκ.ne']
    rw [hτ]
  · intro hboost a b ha hb
    obtain ⟨_, F, hcont, hdiff, hbdd, hbot, htop⟩ :=
      rindler_unruh_kms_temperature m hm one_pos hκ ha hb
    refine ⟨F, hcont, hdiff, hbdd, fun τ => ?_, fun τ => ?_⟩
    · rw [hbot τ]
      let Ω : ScalarFockSpace m hm := vacuum (OneParticleSpace m hm)
      have h1 : ((G.U τ).toClm * b * (G.U (-τ)).toClm) Ω =
          poincare m hm (0, xBoost (κ * τ)) (b (poincare m hm (0, xBoost (-(κ * τ))) Ω)) := by
        change (G.U τ).toClm (b ((G.U (-τ)).toClm Ω)) = _
        rw [hboost (-τ) Ω, mul_neg, hboost τ (b (poincare m hm (0, xBoost (-(κ * τ))) Ω))]
      exact congrArg (fun v => inner ℂ Ω (a v)) h1.symm
    · rw [htop τ]
      let Ω : ScalarFockSpace m hm := vacuum (OneParticleSpace m hm)
      have h1 : ((G.U τ).toClm * b * (G.U (-τ)).toClm) (a Ω) =
          poincare m hm (0, xBoost (κ * τ)) (b (poincare m hm (0, xBoost (-(κ * τ))) (a Ω))) := by
        change (G.U τ).toClm (b ((G.U (-τ)).toClm (a Ω))) = _
        rw [hboost (-τ) (a Ω), mul_neg, hboost τ (b (poincare m hm (0, xBoost (-(κ * τ))) (a Ω)))]
      exact congrArg (inner ℂ Ω) h1.symm

end WedgeCorollaries

section WitnessHelpers

private def trivialUnitaryGroup (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : StronglyContUnitaryGroup H where
  U _ := UnitaryOp.one
  map_zero := rfl
  map_add _ _ := by ext x; rfl
  strong_continuity _ := continuous_const

private def phaseTwistOp
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (s : ℝ) (U : UnitaryOp H) : UnitaryOp H where
  toClm := Complex.exp ((s : ℂ) * Complex.I) • U.toClm
  inner_preserving x y := by
    change inner ℂ (Complex.exp ((s : ℂ) * Complex.I) • U.toClm x)
        (Complex.exp ((s : ℂ) * Complex.I) • U.toClm y) = inner ℂ x y
    rw [inner_smul_left, inner_smul_right, U.inner_preserving, ← mul_assoc]
    have hconj : starRingEnd ℂ (Complex.exp ((s : ℂ) * Complex.I)) =
        Complex.exp (-((s : ℂ) * Complex.I)) := by
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    rw [hconj, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  surjective y := by
    obtain ⟨x, hx⟩ := U.surjective (Complex.exp (-((s : ℂ) * Complex.I)) • y)
    refine ⟨x, ?_⟩
    change Complex.exp ((s : ℂ) * Complex.I) • U.toClm x = y
    rw [hx, smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]

private def phaseTwistGroup
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : StronglyContUnitaryGroup H) : StronglyContUnitaryGroup H where
  U s := phaseTwistOp s (G.U s)
  map_zero := by
    apply UnitaryOp.ext'
    ext x
    change Complex.exp (((0 : ℝ) : ℂ) * Complex.I) • (G.U 0).toClm x = x
    rw [G.map_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
    rfl
  map_add s t := by
    ext x
    change Complex.exp (((s + t : ℝ) : ℂ) * Complex.I) • (G.U (s + t)).toClm x =
      Complex.exp ((s : ℂ) * Complex.I) •
        (G.U s).toClm (Complex.exp ((t : ℂ) * Complex.I) • (G.U t).toClm x)
    rw [G.map_add, ContinuousLinearMap.comp_apply, map_smul, smul_smul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  strong_continuity x :=
    (by fun_prop : Continuous fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I)).smul
      (G.strong_continuity x)

private theorem phaseTwistGroup_conj
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : StronglyContUnitaryGroup H) (s : ℝ) (a : H →L[ℂ] H) :
    ((phaseTwistGroup G).U s).toClm * a * ((phaseTwistGroup G).U (-s)).toClm =
      (G.U s).toClm * a * (G.U (-s)).toClm := by
  ext x
  change Complex.exp ((s : ℂ) * Complex.I) •
      (G.U s).toClm (a (Complex.exp (((-s : ℝ) : ℂ) * Complex.I) • (G.U (-s)).toClm x)) =
    (G.U s).toClm (a ((G.U (-s)).toClm x))
  rw [map_smul, map_smul, smul_smul, ← Complex.exp_add]
  have h0 : (s : ℂ) * Complex.I + ((-s : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
  rw [h0, Complex.exp_zero, one_smul]

private theorem neg_self_ne_of_norm_one
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {x : H} (hx : ‖x‖ = 1) : -x ≠ x := by
  intro h
  have h2 : (2 : ℂ) • x = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp h.symm
  have hx0 : x = 0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
  rw [hx0, norm_zero] at hx
  norm_num at hx

private theorem twoLevel_logRatio_01 :
    logRatio (![1 / 4, 3 / 4] : Fin 2 → ℝ) (0, 1) = -Real.log 3 := by
  change Real.log (1 / 4 : ℝ) - Real.log (3 / 4 : ℝ) = -Real.log 3
  rw [← Real.log_div (by norm_num) (by norm_num)]
  have h : (1 / 4 : ℝ) / (3 / 4 : ℝ) = (3 : ℝ)⁻¹ := by norm_num
  rw [h, Real.log_inv]

private theorem twoLevel_logRatio_10 :
    logRatio (![1 / 4, 3 / 4] : Fin 2 → ℝ) (1, 0) = Real.log 3 := by
  change Real.log (3 / 4 : ℝ) - Real.log (1 / 4 : ℝ) = Real.log 3
  rw [← Real.log_div (by norm_num) (by norm_num)]
  have h : (3 / 4 : ℝ) / (1 / 4 : ℝ) = 3 := by norm_num
  rw [h]

private theorem one_mul_a_mul_one
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (a : H →L[ℂ] H) :
    UnitaryOp.one.toClm * a * UnitaryOp.one.toClm = a := by
  ext x; rfl

private theorem eSingle_apply (i j : Fin 2) (c : ℂ) :
    (EuclideanSpace.single i c : EuclideanSpace ℂ (Fin 2)) j = if j = i then c else 0 := by
  simp [EuclideanSpace.single, Pi.single_apply]

private theorem eSingle_norm (i : Fin 2) :
    ‖(EuclideanSpace.single i (1 : ℂ) : EuclideanSpace ℂ (Fin 2))‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  fin_cases i <;> simp [eSingle_apply]

private theorem leftMulOp_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    leftMulOp A * leftMulOp B = leftMulOp (A * B) := by
  ext v ⟨i, j⟩
  change (A * (B * toMat v)) i j = ((A * B) * toMat v) i j
  rw [Matrix.mul_assoc]

private theorem twoLevel_logRatio_mem (p : Fin 2 × Fin 2) :
    logRatio (![1 / 4, 3 / 4] : Fin 2 → ℝ) p ∈ Icc (-Real.log 3) (Real.log 3) := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> dsimp only
  · have h0 : logRatio (![1 / 4, 3 / 4] : Fin 2 → ℝ) (0, 0) = 0 := sub_self _
    change logRatio (![1 / 4, 3 / 4] : Fin 2 → ℝ) (0, 0) ∈ _
    rw [h0]; exact ⟨by linarith, hlog3.le⟩
  · change logRatio (![1 / 4, 3 / 4] : Fin 2 → ℝ) (0, 1) ∈ _
    rw [twoLevel_logRatio_01]; exact ⟨le_rfl, by linarith⟩
  · change logRatio (![1 / 4, 3 / 4] : Fin 2 → ℝ) (1, 0) ∈ _
    rw [twoLevel_logRatio_10]; exact ⟨by linarith, le_rfl⟩
  · have h0 : logRatio (![1 / 4, 3 / 4] : Fin 2 → ℝ) (1, 1) = 0 := sub_self _
    change logRatio (![1 / 4, 3 / 4] : Fin 2 → ℝ) (1, 1) ∈ _
    rw [h0]; exact ⟨by linarith, hlog3.le⟩

private theorem twoLevel_unitary_E01 (t : ℝ) :
    (twoLevelModularData.D.unitary t (ofMat (Matrix.single (0 : Fin 2) 1 (1 : ℂ)))) (0, 1) =
      Complex.exp (((t * (-Real.log 3) : ℝ) : ℂ) * Complex.I) := by
  change spectralCharacter t (logRatio (![1 / 4, 3 / 4] : Fin 2 → ℝ) (0, 1)) *
      (Matrix.single (0 : Fin 2) 1 (1 : ℂ) 0 1) = _
  rw [twoLevel_logRatio_01, Matrix.single_apply_same, mul_one]
  rfl

private def fin2Elem (i j : Fin 2) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  ({ toFun := fun v => v j • EuclideanSpace.single i (1 : ℂ)
     map_add' := fun u v => by simp [add_smul]
     map_smul' := fun c v => by simp [mul_smul] } :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).toContinuousLinearMap

private theorem mem_fullCommutant_iff_scalar
    (a : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
    a ∈ (fullOperatorAlgebra : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))).commutant ↔
      ∃ c : ℂ, a = c • 1 := by
  rw [VonNeumannAlgebra.mem_commutant_iff]
  constructor
  · intro ha
    let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
    let e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (1 : ℂ)
    let c : ℂ := (a e0) 0
    refine ⟨c, ContinuousLinearMap.ext fun v => ?_⟩
    have h00 := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) =>
      T e0) (ha (fin2Elem 0 0) trivial)
    have hae0 : a e0 = c • e0 := by
      have h1 : fin2Elem 0 0 e0 = e0 := by
        change (e0 0) • e0 = e0
        simp [e0, eSingle_apply]
      have h2 : fin2Elem 0 0 (a e0) = c • e0 := rfl
      change fin2Elem 0 0 (a e0) = a (fin2Elem 0 0 e0) at h00
      rw [h1, h2] at h00
      exact h00.symm
    have h10 := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) =>
      T e0) (ha (fin2Elem 1 0) trivial)
    have hae1 : a e1 = c • e1 := by
      have h1 : fin2Elem 1 0 e0 = e1 := by
        change (e0 0) • e1 = e1
        simp [e0, eSingle_apply]
      have h2 : fin2Elem 1 0 (a e0) = c • e1 := rfl
      change fin2Elem 1 0 (a e0) = a (fin2Elem 1 0 e0) at h10
      rw [h1, h2] at h10
      exact h10.symm
    have hv : v = v 0 • e0 + v 1 • e1 := by
      ext i
      fin_cases i <;> simp [e0, e1, eSingle_apply]
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, hae0, hae1, smul_comm (v 0) c, smul_comm (v 1) c,
      ← smul_add, ← hv]
    rfl
  · rintro ⟨c, rfl⟩ b _
    refine ContinuousLinearMap.ext fun v => ?_
    change b (c • v) = c • b v
    exact map_smul b c v

private def fin2PhaseGroup : StronglyContUnitaryGroup (EuclideanSpace ℂ (Fin 2)) where
  U s :=
    { toClm :=
        ({ toFun := fun v =>
             (WithLp.equiv 2 (Fin 2 → ℂ)).symm
               (fun i => if i = 0 then v 0 else Complex.exp ((s : ℂ) * Complex.I) * v 1)
           map_add' := fun u v => by
             ext i; fin_cases i <;> simp [mul_add]
           map_smul' := fun c v => by
             ext i; fin_cases i <;> simp [mul_left_comm] } :
          EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).toContinuousLinearMap
      inner_preserving := fun x y => by
        change inner ℂ
            ((WithLp.equiv 2 (Fin 2 → ℂ)).symm
              (fun i => if i = 0 then x 0 else Complex.exp ((s : ℂ) * Complex.I) * x 1))
            ((WithLp.equiv 2 (Fin 2 → ℂ)).symm
              (fun i => if i = 0 then y 0 else Complex.exp ((s : ℂ) * Complex.I) * y 1)) =
          inner ℂ x y
        simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply]
        change y 0 * starRingEnd ℂ (x 0) +
            (Complex.exp ((s : ℂ) * Complex.I) * y 1) *
              starRingEnd ℂ (Complex.exp ((s : ℂ) * Complex.I) * x 1) =
          y 0 * starRingEnd ℂ (x 0) + y 1 * starRingEnd ℂ (x 1)
        congr 1
        rw [map_mul]
        have hconj : starRingEnd ℂ (Complex.exp ((s : ℂ) * Complex.I)) =
            Complex.exp (-((s : ℂ) * Complex.I)) := by
          rw [← Complex.exp_conj]; congr 1
          simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
        have h1 : Complex.exp ((s : ℂ) * Complex.I) *
            starRingEnd ℂ (Complex.exp ((s : ℂ) * Complex.I)) = 1 := by
          rw [hconj, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
        calc
          (Complex.exp ((s : ℂ) * Complex.I) * y 1) *
              (starRingEnd ℂ (Complex.exp ((s : ℂ) * Complex.I)) * starRingEnd ℂ (x 1)) =
            (Complex.exp ((s : ℂ) * Complex.I) *
              starRingEnd ℂ (Complex.exp ((s : ℂ) * Complex.I))) *
              (y 1 * starRingEnd ℂ (x 1)) := by ring
          _ = y 1 * starRingEnd ℂ (x 1) := by rw [h1, one_mul]
      surjective := fun y => by
        refine ⟨(WithLp.equiv 2 (Fin 2 → ℂ)).symm
          (fun i => if i = 0 then y 0 else Complex.exp (-((s : ℂ) * Complex.I)) * y 1), ?_⟩
        ext i
        fin_cases i
        · rfl
        · change Complex.exp ((s : ℂ) * Complex.I) *
              (Complex.exp (-((s : ℂ) * Complex.I)) * y 1) = y 1
          rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul] }
  map_zero := by
    apply UnitaryOp.ext'
    ext v i
    fin_cases i
    · rfl
    · change Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * v 1 = v 1
      simp
  map_add s t := by
    ext v i
    fin_cases i
    · rfl
    · change Complex.exp (((s + t : ℝ) : ℂ) * Complex.I) * v 1 =
        Complex.exp ((s : ℂ) * Complex.I) * (Complex.exp ((t : ℂ) * Complex.I) * v 1)
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
  strong_continuity x := by
    rw [continuous_iff_continuousAt]
    intro t
    have hcoord : ∀ i : Fin 2, Continuous (fun s : ℝ =>
        (if i = 0 then x 0 else Complex.exp ((s : ℂ) * Complex.I) * x 1)) := fun i => by
      fin_cases i
      · exact continuous_const
      · change Continuous (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I) * x 1)
        fun_prop
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp (continuous_pi hcoord)).continuousAt

private def diagPhaseMat (θ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal (![(1 : ℂ), Complex.exp (θ * Complex.I)])

private theorem diagPhaseMat_mul (θ₁ θ₂ : ℂ) :
    diagPhaseMat θ₁ * diagPhaseMat θ₂ = diagPhaseMat (θ₁ + θ₂) := by
  unfold diagPhaseMat
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i
  · simp
  · simp [← Complex.exp_add, add_mul]

private theorem diagPhaseMat_zero : diagPhaseMat 0 = 1 := by
  unfold diagPhaseMat
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply]

private theorem diagPhaseMat_conjTranspose_real (θ : ℝ) :
    (diagPhaseMat (θ : ℂ))ᴴ = diagPhaseMat (-(θ : ℂ)) := by
  unfold diagPhaseMat
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  fin_cases i
  · simp
  · change starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) = Complex.exp (-(θ : ℂ) * Complex.I)
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_mul]

private def hsPhaseUnitary (θ : ℝ) : UnitaryOp (HS (Fin 2)) where
  toClm :=
    ({ toFun := fun v => ofMat (diagPhaseMat (θ : ℂ) * toMat v * diagPhaseMat (-(θ : ℂ)))
       map_add' := fun u v => by
         ext ⟨i, j⟩
         change (diagPhaseMat (θ : ℂ) * (toMat u + toMat v) * diagPhaseMat (-(θ : ℂ))) i j =
           (diagPhaseMat (θ : ℂ) * toMat u * diagPhaseMat (-(θ : ℂ))) i j +
           (diagPhaseMat (θ : ℂ) * toMat v * diagPhaseMat (-(θ : ℂ))) i j
         rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
       map_smul' := fun c v => by
         ext ⟨i, j⟩
         change (diagPhaseMat (θ : ℂ) * (c • toMat v) * diagPhaseMat (-(θ : ℂ))) i j =
           c * (diagPhaseMat (θ : ℂ) * toMat v * diagPhaseMat (-(θ : ℂ))) i j
         rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] } :
      HS (Fin 2) →ₗ[ℂ] HS (Fin 2)).toContinuousLinearMap
  inner_preserving x y := by
    change inner ℂ (ofMat (diagPhaseMat (θ : ℂ) * toMat x * diagPhaseMat (-(θ : ℂ))))
        (ofMat (diagPhaseMat (θ : ℂ) * toMat y * diagPhaseMat (-(θ : ℂ)))) =
      inner ℂ (ofMat (toMat x)) (ofMat (toMat y))
    have hct_neg : (diagPhaseMat (-(θ : ℂ)))ᴴ = diagPhaseMat (θ : ℂ) := by
      have h1 : -(θ : ℂ) = ((-θ : ℝ) : ℂ) := by push_cast; rfl
      rw [h1, diagPhaseMat_conjTranspose_real (-θ), ← h1, neg_neg]
    rw [inner_ofMat, inner_ofMat, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      diagPhaseMat_conjTranspose_real θ, hct_neg]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (diagPhaseMat (-(θ : ℂ))) (diagPhaseMat (θ : ℂ)),
      diagPhaseMat_mul, neg_add_cancel, diagPhaseMat_zero, Matrix.one_mul,
      Matrix.trace_mul_comm (diagPhaseMat (θ : ℂ))]
    simp only [Matrix.mul_assoc]
    rw [diagPhaseMat_mul, neg_add_cancel, diagPhaseMat_zero, Matrix.mul_one]
  surjective y := by
    refine ⟨ofMat (diagPhaseMat (-(θ : ℂ)) * toMat y * diagPhaseMat (θ : ℂ)), ?_⟩
    change ofMat (diagPhaseMat (θ : ℂ) *
        (diagPhaseMat (-(θ : ℂ)) * toMat y * diagPhaseMat (θ : ℂ)) * diagPhaseMat (-(θ : ℂ))) = y
    rw [← Matrix.mul_assoc (diagPhaseMat (θ : ℂ)), ← Matrix.mul_assoc (diagPhaseMat (θ : ℂ)),
      diagPhaseMat_mul, add_neg_cancel, diagPhaseMat_zero, Matrix.one_mul,
      Matrix.mul_assoc, diagPhaseMat_mul, add_neg_cancel, diagPhaseMat_zero, Matrix.mul_one,
      ofMat_toMat]

private theorem hsPhaseUnitary_zero : hsPhaseUnitary 0 = UnitaryOp.one := by
  apply UnitaryOp.ext'
  ext v ⟨i, j⟩
  change (diagPhaseMat 0 * toMat v * diagPhaseMat (-0)) i j = toMat v i j
  rw [neg_zero, diagPhaseMat_zero, Matrix.one_mul, Matrix.mul_one]

private theorem hsPhaseUnitary_comp (θ₁ θ₂ : ℝ) :
    (hsPhaseUnitary (θ₁ + θ₂)).toClm =
      (hsPhaseUnitary θ₁).toClm.comp (hsPhaseUnitary θ₂).toClm := by
  ext v ⟨i, j⟩
  change (diagPhaseMat (((θ₁ + θ₂ : ℝ) : ℂ)) * toMat v *
      diagPhaseMat (-((θ₁ + θ₂ : ℝ) : ℂ))) i j =
    (diagPhaseMat (θ₁ : ℂ) * (diagPhaseMat (θ₂ : ℂ) * toMat v * diagPhaseMat (-(θ₂ : ℂ))) *
      diagPhaseMat (-(θ₁ : ℂ))) i j
  have hL : diagPhaseMat (θ₁ : ℂ) * diagPhaseMat (θ₂ : ℂ) = diagPhaseMat (((θ₁ + θ₂ : ℝ) : ℂ)) := by
    rw [diagPhaseMat_mul]; push_cast; rfl
  have hR : diagPhaseMat (-(θ₂ : ℂ)) * diagPhaseMat (-(θ₁ : ℂ)) =
      diagPhaseMat (-((θ₁ + θ₂ : ℝ) : ℂ)) := by
    rw [diagPhaseMat_mul]; congr 1; push_cast; ring
  rw [← Matrix.mul_assoc (diagPhaseMat (θ₁ : ℂ)), ← Matrix.mul_assoc (diagPhaseMat (θ₁ : ℂ)),
    hL, Matrix.mul_assoc _ (diagPhaseMat (-(θ₂ : ℂ))), hR]

private theorem hsPhaseUnitary_star (θ : ℝ) :
    star (hsPhaseUnitary θ).toClm = (hsPhaseUnitary (-θ)).toClm := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y => ?_).symm
  have h := (hsPhaseUnitary θ).inner_preserving ((hsPhaseUnitary (-θ)).toClm x) y
  have h1 : (hsPhaseUnitary θ).toClm ((hsPhaseUnitary (-θ)).toClm x) = x := by
    have hc := congrArg (fun T : HS (Fin 2) →L[ℂ] HS (Fin 2) => T x) (hsPhaseUnitary_comp θ (-θ))
    rw [add_neg_cancel, hsPhaseUnitary_zero] at hc
    exact hc.symm
  rw [h1] at h
  exact h.symm

private theorem hsPhaseUnitary_continuous (x : HS (Fin 2)) :
    Continuous (fun θ : ℝ => (hsPhaseUnitary θ).toClm x) := by
  have hcoord : ∀ p : Fin 2 × Fin 2, Continuous (fun θ : ℝ =>
      (diagPhaseMat (θ : ℂ) * toMat x * diagPhaseMat (-(θ : ℂ))) p.1 p.2) := fun ⟨i, j⟩ => by
    simp only [diagPhaseMat, Matrix.mul_diagonal, Matrix.diagonal_mul]
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 × Fin 2 => ℂ)).comp (continuous_pi hcoord)

private theorem hsPhaseUnitary_fixes_tracial_xi (θ : ℝ) :
    (hsPhaseUnitary θ).toClm tracialTwoLevelModularData.xi = tracialTwoLevelModularData.xi := by
  ext ⟨i, j⟩
  change (diagPhaseMat (θ : ℂ) * diagRpow (![1 / 2, 1 / 2] : Fin 2 → ℝ) (1 / 2) *
      diagPhaseMat (-(θ : ℂ))) i j =
    diagRpow (![1 / 2, 1 / 2] : Fin 2 → ℝ) (1 / 2) i j
  simp only [diagPhaseMat, diagRpow, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;> simp
  rw [mul_right_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

private theorem hsPhaseUnitary_conj_leftMulOp (θ : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (hsPhaseUnitary θ).toClm * leftMulOp A * (hsPhaseUnitary (-θ)).toClm =
      leftMulOp (diagPhaseMat (θ : ℂ) * A * diagPhaseMat (-(θ : ℂ))) := by
  ext v ⟨i, j⟩
  change (diagPhaseMat (θ : ℂ) *
      (A * (diagPhaseMat ((-θ : ℝ) : ℂ) * toMat v * diagPhaseMat (-((-θ : ℝ) : ℂ)))) *
      diagPhaseMat (-(θ : ℂ))) i j =
    ((diagPhaseMat (θ : ℂ) * A * diagPhaseMat (-(θ : ℂ))) * toMat v) i j
  have h1 : ((-θ : ℝ) : ℂ) = -(θ : ℂ) := by push_cast; rfl
  rw [h1, neg_neg]
  simp only [Matrix.mul_assoc]
  rw [diagPhaseMat_mul, add_neg_cancel, diagPhaseMat_zero, Matrix.mul_one]

private theorem hsPhaseUnitary_E01 (θ : ℝ) :
    ((hsPhaseUnitary θ).toClm (ofMat (Matrix.single (0 : Fin 2) 1 (1 : ℂ)))) (0, 1) =
      Complex.exp (-(θ : ℂ) * Complex.I) := by
  change (diagPhaseMat (θ : ℂ) * (Matrix.single (0 : Fin 2) 1 (1 : ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
      diagPhaseMat (-(θ : ℂ))) 0 1 = _
  simp [diagPhaseMat, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.single_apply, neg_mul]

private theorem tracialTwoLevel_state_eq (A : Matrix (Fin 2) (Fin 2) ℂ) :
    inner ℂ tracialTwoLevelModularData.xi (leftMulOp A tracialTwoLevelModularData.xi) =
      ((1 / 2 : ℝ) : ℂ) * A.trace := by
  have h := finiteModularData_state (n := Fin 2) ![1 / 2, 1 / 2]
    (by intro i; fin_cases i <;> norm_num) (by rw [Fin.sum_univ_two]; norm_num) A
  change inner ℂ tracialTwoLevelModularData.xi (leftMulOp A tracialTwoLevelModularData.xi) =
    (A * Matrix.diagonal (fun i => ((![1 / 2, 1 / 2] : Fin 2 → ℝ) i : ℂ))).trace at h
  rw [h, Matrix.trace, Matrix.trace, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [Matrix.mul_diagonal]
  ring

private theorem tracialTwoLevel_unitary_eq_one (t : ℝ) :
    tracialTwoLevelModularData.D.unitary t = 1 := by
  ext v ⟨i, j⟩
  change spectralCharacter t (logRatio (![1 / 2, 1 / 2] : Fin 2 → ℝ) (i, j)) * v (i, j) = v (i, j)
  have h0 : logRatio (![1 / 2, 1 / 2] : Fin 2 → ℝ) (i, j) = 0 := by
    fin_cases i <;> fin_cases j <;> simp [logRatio]
  rw [h0]
  simp [spectralCharacter]

private theorem cexp_mul_I_ne_one_of_pos_lt_two_pi {x : ℝ} (hpos : 0 < x)
    (hlt : x < 2 * Real.pi) :
    Complex.exp ((x : ℂ) * Complex.I) ≠ 1 := by
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have h2piI : (2 * Real.pi : ℂ) * Complex.I ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  have hnx : (x : ℂ) = (n : ℂ) * (2 * Real.pi : ℂ) := by
    have hmul : ((x : ℂ) - (n : ℂ) * (2 * Real.pi : ℂ)) * Complex.I = 0 := by
      linear_combination hn
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right Complex.I_ne_zero)
  have hxr : x = (n : ℝ) * (2 * Real.pi) := by
    have hre := congrArg Complex.re hnx
    simpa [Complex.mul_re] using hre
  have h0 : (0 : ℝ) < (n : ℝ) := by nlinarith [Real.pi_pos]
  have h1 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos]
  have hn1 : (1 : ℤ) ≤ n := Int.add_one_le_iff.mpr (by exact_mod_cast h0)
  have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  linarith

private theorem exp_one_bounds : (2 : ℝ) ≤ Real.exp 1 ∧ Real.exp 1 < 3 := by
  constructor
  · linarith [Real.add_one_le_exp (1 : ℝ)]
  · have h1 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
    have h2 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
      rw [show (1 / 6 : ℝ) = -(-(1 / 6 : ℝ)) by ring, Real.exp_neg]
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 5 / 6) h1
      linarith
    have h3 : Real.exp (1 / 6 : ℝ) ^ 6 = Real.exp 1 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    have h4 : Real.exp (1 / 6 : ℝ) ^ 6 ≤ (6 / 5 : ℝ) ^ 6 :=
      pow_le_pow_left₀ (Real.exp_pos _).le h2 6
    rw [h3] at h4
    norm_num at h4
    linarith

private theorem sinh_one_bounds : 0 < Real.sinh 1 ∧ Real.sinh 1 < 2 * Real.pi := by
  obtain ⟨he2, he3⟩ := exp_one_bounds
  have hinv : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  have hinv_pos : 0 < Real.exp (-1) := Real.exp_pos _
  have hinv_lt : Real.exp (-1) < 1 := by
    rw [hinv, inv_lt_one_iff₀]; exact Or.inr (by linarith)
  rw [Real.sinh_eq]
  exact ⟨by linarith, by linarith [Real.two_le_pi]⟩

private theorem sinh_two_sub_two_sinh_one_bounds :
    0 < Real.sinh 2 - 2 * Real.sinh 1 ∧ Real.sinh 2 - 2 * Real.sinh 1 < 2 * Real.pi := by
  obtain ⟨he2, he3⟩ := exp_one_bounds
  have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [← Real.exp_natCast_mul]; norm_num
  have hinv : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  have hinv2 : Real.exp (-2) = (Real.exp 1)⁻¹ ^ 2 := by
    rw [show (-2 : ℝ) = -(2 : ℝ) by ring, Real.exp_neg, h2, inv_pow]
  have hprod : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hinv_pos : 0 < Real.exp (-1) := Real.exp_pos _
  have hinv_le : Real.exp (-1) ≤ 1 / 2 := by
    rw [hinv]; exact (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
  have hinv2_pos : 0 < Real.exp (-2) := Real.exp_pos _
  rw [Real.sinh_eq, Real.sinh_eq, h2]
  constructor
  · have hfact : (Real.exp 1 ^ 2 - Real.exp (-2)) / 2 - 2 * ((Real.exp 1 - Real.exp (-1)) / 2) =
        (Real.exp 1 - Real.exp (-1)) * (Real.exp 1 + Real.exp (-1) - 2) / 2 := by
      have hsq : Real.exp (-2) = Real.exp (-1) ^ 2 := by rw [hinv2, hinv]
      rw [hsq]; ring
    rw [hfact]
    have h1 : 0 < Real.exp 1 - Real.exp (-1) := by linarith
    have h2' : 0 < Real.exp 1 + Real.exp (-1) - 2 := by linarith
    positivity
  · have hpi := Real.two_le_pi
    nlinarith

private theorem csinh_add_two_pi_I (z : ℂ) :
    Complex.sinh (z + ((2 * Real.pi : ℝ) : ℂ) * Complex.I) = Complex.sinh z := by
  rw [Complex.sinh, Complex.sinh, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.exp_two_pi_mul_I, mul_one, neg_add, Complex.exp_add]
  have hneg : Complex.exp (-((2 * (Real.pi : ℂ)) * Complex.I)) = 1 := by
    rw [Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  rw [hneg, mul_one]

private theorem csinh_add_pi_div_two_I (r : ℝ) :
    Complex.sinh ((r : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
      Complex.I * (Real.cosh r : ℂ) := by
  rw [Complex.sinh, Complex.exp_add, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.exp_pi_div_two_mul_I, neg_add, Complex.exp_add]
  have hneg : Complex.exp (-(((Real.pi : ℂ) / 2) * Complex.I)) = -Complex.I := by
    rw [Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  rw [hneg, Real.cosh_eq, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_exp,
    Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_ofNat]
  ring

end WitnessHelpers

section PositiveWitnesses

theorem twoLevel_modular_flow_positive_witness :
    let S := twoLevelModularData
    let G := scaledModularGroup S (2 * Real.pi)
    (∀ s : ℝ, (G.U s).toClm S.xi = S.xi) ∧
    (∀ (s : ℝ) (a : HS (Fin 2) →L[ℂ] HS (Fin 2)), a ∈ S.M →
      (G.U s).toClm * a * (G.U (-s)).toClm ∈ S.M) ∧
    SatisfiesBoundedKMSStrip S.M S.xi G.U (2 * Real.pi) ∧
    (∀ x : HS (Fin 2), S.D.HasSpectralSupport (Icc (-Real.log 3) (Real.log 3)) x) ∧
    (∃ s : ℝ, (G.U s).toClm ≠ 1) := by
  intro S G
  refine ⟨fun s => S.fixes_xi (-s / (2 * Real.pi)), fun s a ha => ?_,
    standardModularData_satisfiesBoundedKMSStrip S (by positivity), fun x f hf => ?_, ?_⟩
  · change S.D.unitary (-s / (2 * Real.pi)) * a * S.D.unitary (-(-s) / (2 * Real.pi)) ∈ S.M
    rw [show -(-s) / (2 * Real.pi) = -(-s / (2 * Real.pi)) by ring]
    exact S.modular_covariance (-s / (2 * Real.pi)) a ha
  · ext p
    change f (logRatio (![1 / 4, 3 / 4] : Fin 2 → ℝ) p) * x p = 0
    rw [hf _ (twoLevel_logRatio_mem p), zero_mul]
  · refine ⟨2 * Real.pi * Real.pi / Real.log 3, fun heq => ?_⟩
    have happ := congrArg (fun T : HS (Fin 2) →L[ℂ] HS (Fin 2) =>
      T (ofMat (Matrix.single (0 : Fin 2) 1 (1 : ℂ))) (0, 1)) heq
    change (S.D.unitary (-(2 * Real.pi * Real.pi / Real.log 3) / (2 * Real.pi))
        (ofMat (Matrix.single (0 : Fin 2) 1 (1 : ℂ)))) (0, 1) =
      (Matrix.single (0 : Fin 2) 1 (1 : ℂ) 0 1) at happ
    rw [twoLevel_unitary_E01, Matrix.single_apply_same] at happ
    have hlog3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have harg : -(2 * Real.pi * Real.pi / Real.log 3) / (2 * Real.pi) * -Real.log 3 = Real.pi := by
      field_simp [hlog3, hpi]
    rw [harg, Complex.exp_pi_mul_I] at happ
    norm_num at happ

theorem wedge_boost_positive_witness :
    let S := wedgeStandardModularData 1 one_pos
    let G := scaledModularGroup S (2 * Real.pi)
    (∀ s : ℝ, (G.U s).toClm (vacuum (OneParticleSpace 1 one_pos)) =
      vacuum (OneParticleSpace 1 one_pos)) ∧
    (∀ (s : ℝ) (a : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos),
      a ∈ wedgeVN 1 one_pos → (G.U s).toClm * a * (G.U (-s)).toClm ∈ wedgeVN 1 one_pos) ∧
    SatisfiesBoundedKMSStrip (wedgeVN 1 one_pos) (vacuum (OneParticleSpace 1 one_pos))
      G.U (2 * Real.pi) ∧
    (∀ (s : ℝ) (x : ScalarFockSpace 1 one_pos),
      (G.U s).toClm x = poincare 1 one_pos (0, xBoost s) x) ∧
    (∃ s : ℝ, (G.U s).toClm ≠ 1) := by
  intro S G
  have hfix : ∀ s : ℝ, (G.U s).toClm (vacuum (OneParticleSpace 1 one_pos)) =
      vacuum (OneParticleSpace 1 one_pos) := fun s => S.fixes_xi (-s / (2 * Real.pi))
  have hpres : ∀ (s : ℝ) (a : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos),
      a ∈ wedgeVN 1 one_pos → (G.U s).toClm * a * (G.U (-s)).toClm ∈ wedgeVN 1 one_pos :=
    fun s a ha => by
      change S.D.unitary (-s / (2 * Real.pi)) * a * S.D.unitary (-(-s) / (2 * Real.pi)) ∈ S.M
      rw [show -(-s) / (2 * Real.pi) = -(-s / (2 * Real.pi)) by ring]
      exact S.modular_covariance (-s / (2 * Real.pi)) a ha
  have hkms : SatisfiesBoundedKMSStrip (wedgeVN 1 one_pos) (vacuum (OneParticleSpace 1 one_pos))
      G.U (2 * Real.pi) :=
    standardModularData_satisfiesBoundedKMSStrip S (by positivity)
  have hboost : ∀ (s : ℝ) (x : ScalarFockSpace 1 one_pos),
      (G.U s).toClm x = poincare 1 one_pos (0, xBoost s) x := fun s x => by
    change S.D.unitary (-s / (2 * Real.pi)) x = _
    rw [bisognano_wichmann_modular_flow]
    have hs : -2 * Real.pi * (-s / (2 * Real.pi)) = s := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi]
    rw [hs]
  refine ⟨hfix, hpres, hkms, hboost, ?_⟩
  by_contra hall
  push Not at hall
  obtain ⟨a, b, ha, hb, hne⟩ := wedge_kms_nonconstant_witness
  obtain ⟨F, hcont, hdiff, _, hbot, htop⟩ := hkms ha hb
  let c : ℂ := inner ℂ (vacuum (OneParticleSpace 1 one_pos))
    ((a * b) (vacuum (OneParticleSpace 1 one_pos)))
  have hmatch : ∀ s : ℝ, F (s : ℂ) - c = 0 := fun s => by
    rw [sub_eq_zero, hbot s, hall s, hall (-s), one_mul, mul_one]
    rfl
  have h0 := strip_eq_zero_of_real_eq_zero (by positivity : (0 : ℝ) < 2 * Real.pi)
    (hcont.sub continuousOn_const)
    (fun z hz1 hz2 => (hdiff z hz1 hz2).sub (differentiableAt_const c))
    hmatch (((2 * Real.pi : ℝ) : ℂ) * Complex.I) (by simp [Real.pi_pos.le]) (by simp)
  dsimp only [Pi.sub_apply] at h0
  rw [sub_eq_zero] at h0
  have htop0 := htop 0
  rw [Complex.ofReal_zero, zero_add, hall 0, hall (-0), one_mul, mul_one] at htop0
  rw [htop0] at h0
  exact hne h0.symm

end PositiveWitnesses

section HypothesisCounterexamples

theorem drop_vector_invariance_counterexample :
    let S := twoLevelModularData
    ∃ G : StronglyContUnitaryGroup (HS (Fin 2)),
      (∀ (s : ℝ) (a : HS (Fin 2) →L[ℂ] HS (Fin 2)), a ∈ S.M →
        (G.U s).toClm * a * (G.U (-s)).toClm = S.sigma (-s / (2 * Real.pi)) a) ∧
      (∀ (s : ℝ) (a : HS (Fin 2) →L[ℂ] HS (Fin 2)), a ∈ S.M →
        (G.U s).toClm * a * (G.U (-s)).toClm ∈ S.M) ∧
      SatisfiesBoundedKMSStrip S.M S.xi G.U (2 * Real.pi) ∧
      (∃ s : ℝ, (G.U s).toClm S.xi ≠ S.xi) ∧
      (∃ s : ℝ, (G.U s).toClm ≠ S.D.unitary (-s / (2 * Real.pi))) := by
  intro S
  let G₀ := scaledModularGroup S (2 * Real.pi)
  let G := phaseTwistGroup G₀
  have hconj (s : ℝ) (a : HS (Fin 2) →L[ℂ] HS (Fin 2)) :
      (G.U s).toClm * a * (G.U (-s)).toClm = S.sigma (-s / (2 * Real.pi)) a := by
    rw [phaseTwistGroup_conj G₀ s a]
    change S.D.unitary (-s / (2 * Real.pi)) * a * S.D.unitary (-(-s) / (2 * Real.pi)) =
      S.D.unitary (-s / (2 * Real.pi)) * a * S.D.unitary (-(-s / (2 * Real.pi)))
    rw [show -(-s) / (2 * Real.pi) = -(-s / (2 * Real.pi)) by ring]
  have hne_xi : (G.U Real.pi).toClm S.xi ≠ S.xi := by
    change Complex.exp ((Real.pi : ℂ) * Complex.I) • S.D.unitary (-Real.pi / (2 * Real.pi)) S.xi ≠ S.xi
    rw [Complex.exp_pi_mul_I, S.fixes_xi (-Real.pi / (2 * Real.pi)), neg_smul, one_smul]
    exact neg_self_ne_of_norm_one S.norm_xi
  refine ⟨G, fun s a _ => hconj s a, fun s a ha => ?_, fun {a b} ha hb => ?_,
    ⟨Real.pi, hne_xi⟩, ⟨Real.pi, fun h => ?_⟩⟩
  · rw [hconj s a]
    exact S.modular_covariance (-s / (2 * Real.pi)) a ha
  · have hstd : SatisfiesBoundedKMSStrip S.M S.xi G₀.U (2 * Real.pi) :=
      standardModularData_satisfiesBoundedKMSStrip S (by positivity)
    obtain ⟨F, hcont, hdiff, hbdd, hbot, htop⟩ := hstd ha hb
    refine ⟨F, hcont, hdiff, hbdd, fun s => ?_, fun s => ?_⟩
    · rw [hbot s, phaseTwistGroup_conj G₀ s b]
    · rw [htop s, phaseTwistGroup_conj G₀ s b]
  · have happ := congrArg (fun T : HS (Fin 2) →L[ℂ] HS (Fin 2) => T S.xi) h
    rw [S.fixes_xi] at happ
    exact hne_xi happ

theorem wedge_drop_vector_invariance_counterexample :
    ∃ G : StronglyContUnitaryGroup (ScalarFockSpace 1 one_pos),
      (∀ (s : ℝ) (a : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos),
        a ∈ wedgeVN 1 one_pos →
          (G.U s).toClm * a * (G.U (-s)).toClm =
            poincare 1 one_pos (0, xBoost s) * a * poincare 1 one_pos (0, xBoost (-s))) ∧
      (∀ (s : ℝ) (a : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos),
        a ∈ wedgeVN 1 one_pos → (G.U s).toClm * a * (G.U (-s)).toClm ∈ wedgeVN 1 one_pos) ∧
      SatisfiesBoundedKMSStrip (wedgeVN 1 one_pos) (vacuum (OneParticleSpace 1 one_pos))
        G.U (2 * Real.pi) ∧
      (∃ s : ℝ, (G.U s).toClm (vacuum (OneParticleSpace 1 one_pos)) ≠
        vacuum (OneParticleSpace 1 one_pos)) ∧
      (∃ (s : ℝ) (x : ScalarFockSpace 1 one_pos),
        (G.U s).toClm x ≠ poincare 1 one_pos (0, xBoost s) x) := by
  let S := wedgeStandardModularData 1 one_pos
  let G₀ := scaledModularGroup S (2 * Real.pi)
  let G := phaseTwistGroup G₀
  obtain ⟨hfix₀, hpres₀, hkms₀, hboost₀, _⟩ := wedge_boost_positive_witness
  let Ω : ScalarFockSpace 1 one_pos := vacuum (OneParticleSpace 1 one_pos)
  have hne_vac : (G.U Real.pi).toClm Ω ≠ Ω := by
    have hneg1 : (-1 : ℂ) • Ω = -Ω := neg_one_smul ℂ Ω
    change Complex.exp ((Real.pi : ℂ) * Complex.I) • (G₀.U Real.pi).toClm Ω ≠ Ω
    rw [Complex.exp_pi_mul_I, hfix₀ Real.pi]
    change (-1 : ℂ) • Ω ≠ Ω
    rw [hneg1]
    exact neg_self_ne_of_norm_one S.norm_xi
  refine ⟨G, fun s a _ => ?_, fun s a ha => ?_, fun {a b} ha hb => ?_,
    ⟨Real.pi, hne_vac⟩, ⟨Real.pi, vacuum (OneParticleSpace 1 one_pos), fun h => ?_⟩⟩
  · rw [phaseTwistGroup_conj G₀ s a]
    ext x
    change (G₀.U s).toClm (a ((G₀.U (-s)).toClm x)) =
      poincare 1 one_pos (0, xBoost s) (a (poincare 1 one_pos (0, xBoost (-s)) x))
    rw [hboost₀ (-s) x, hboost₀ s (a (poincare 1 one_pos (0, xBoost (-s)) x))]
  · rw [phaseTwistGroup_conj G₀ s a]
    exact hpres₀ s a ha
  · obtain ⟨F, hcont, hdiff, hbdd, hbot, htop⟩ := hkms₀ ha hb
    refine ⟨F, hcont, hdiff, hbdd, fun s => ?_, fun s => ?_⟩
    · rw [hbot s, phaseTwistGroup_conj G₀ s b]
    · rw [htop s, phaseTwistGroup_conj G₀ s b]
  · rw [← hboost₀ Real.pi (vacuum (OneParticleSpace 1 one_pos)), hfix₀ Real.pi] at h
    exact hne_vac h

theorem drop_kms_trivial_flow_counterexample :
    let S := twoLevelModularData
    ∃ G : StronglyContUnitaryGroup (HS (Fin 2)),
      (∀ s : ℝ, (G.U s).toClm = 1) ∧
      (∀ s : ℝ, (G.U s).toClm S.xi = S.xi) ∧
      (∀ (s : ℝ) (a : HS (Fin 2) →L[ℂ] HS (Fin 2)), a ∈ S.M →
        (G.U s).toClm * a * (G.U (-s)).toClm ∈ S.M) ∧
      ¬ SatisfiesKMSStrip S.M S.xi G.U (2 * Real.pi) ∧
      (∃ s : ℝ, (G.U s).toClm ≠ S.D.unitary (-s / (2 * Real.pi))) := by
  intro S
  let G := trivialUnitaryGroup (HS (Fin 2))
  obtain ⟨_, _, _, _, s₀, hs₀⟩ := twoLevel_modular_flow_positive_witness
  have hne : (G.U s₀).toClm ≠ S.D.unitary (-s₀ / (2 * Real.pi)) := fun h => hs₀ h.symm
  have hpres : ∀ (s : ℝ) (a : HS (Fin 2) →L[ℂ] HS (Fin 2)), a ∈ S.M →
      (G.U s).toClm * a * (G.U (-s)).toClm ∈ S.M := fun _ a ha => by
    change UnitaryOp.one.toClm * a * UnitaryOp.one.toClm ∈ S.M
    rwa [one_mul_a_mul_one]
  refine ⟨G, fun _ => rfl, fun _ => rfl, hpres, fun hkms => ?_, ⟨s₀, hne⟩⟩
  exact hne (kms_flow_eq_modular S G (by positivity) (fun _ => rfl) hpres hkms s₀)

theorem drop_kms_wrong_temperature_counterexample :
    let S := twoLevelModularData
    ∃ G : StronglyContUnitaryGroup (HS (Fin 2)),
      (∀ s : ℝ, (G.U s).toClm S.xi = S.xi) ∧
      (∀ (s : ℝ) (a : HS (Fin 2) →L[ℂ] HS (Fin 2)), a ∈ S.M →
        (G.U s).toClm * a * (G.U (-s)).toClm ∈ S.M) ∧
      SatisfiesBoundedKMSStrip S.M S.xi G.U Real.pi ∧
      ¬ SatisfiesKMSStrip S.M S.xi G.U (2 * Real.pi) ∧
      (∃ s : ℝ, (G.U s).toClm ≠ S.D.unitary (-s / (2 * Real.pi))) := by
  intro S
  let G := scaledModularGroup S Real.pi
  have hfix : ∀ s : ℝ, (G.U s).toClm S.xi = S.xi := fun s => S.fixes_xi (-s / Real.pi)
  have hpres : ∀ (s : ℝ) (a : HS (Fin 2) →L[ℂ] HS (Fin 2)), a ∈ S.M →
      (G.U s).toClm * a * (G.U (-s)).toClm ∈ S.M := fun s a ha => by
    change S.D.unitary (-s / Real.pi) * a * S.D.unitary (-(-s) / Real.pi) ∈ S.M
    rw [show -(-s) / Real.pi = -(-s / Real.pi) by ring]
    exact S.modular_covariance (-s / Real.pi) a ha
  let s₀ : ℝ := 2 * Real.pi * Real.pi / Real.log 3
  have hne : (G.U s₀).toClm ≠ S.D.unitary (-s₀ / (2 * Real.pi)) := by
    intro h
    have happ := congrArg (fun T : HS (Fin 2) →L[ℂ] HS (Fin 2) =>
      T (ofMat (Matrix.single (0 : Fin 2) 1 (1 : ℂ))) (0, 1)) h
    change (S.D.unitary (-s₀ / Real.pi) (ofMat (Matrix.single (0 : Fin 2) 1 (1 : ℂ)))) (0, 1) =
      (S.D.unitary (-s₀ / (2 * Real.pi)) (ofMat (Matrix.single (0 : Fin 2) 1 (1 : ℂ)))) (0, 1)
      at happ
    rw [twoLevel_unitary_E01, twoLevel_unitary_E01] at happ
    have hlog3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have h1 : -s₀ / Real.pi * -Real.log 3 = 2 * Real.pi := by dsimp [s₀]; field_simp [hlog3, hpi]
    have h2 : -s₀ / (2 * Real.pi) * -Real.log 3 = Real.pi := by dsimp [s₀]; field_simp [hlog3, hpi]
    rw [h1, h2, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I,
      Complex.exp_pi_mul_I] at happ
    norm_num at happ
  refine ⟨G, hfix, hpres, standardModularData_satisfiesBoundedKMSStrip S Real.pi_pos,
    fun hkms => hne (kms_flow_eq_modular S G (by positivity) hfix hpres hkms s₀), ⟨s₀, hne⟩⟩

theorem drop_kms_reversed_time_counterexample :
    let S := twoLevelModularData
    ∃ G : StronglyContUnitaryGroup (HS (Fin 2)),
      (∀ s : ℝ, (G.U s).toClm = S.D.unitary (s / (2 * Real.pi))) ∧
      (∀ s : ℝ, (G.U s).toClm S.xi = S.xi) ∧
      (∀ (s : ℝ) (a : HS (Fin 2) →L[ℂ] HS (Fin 2)), a ∈ S.M →
        (G.U s).toClm * a * (G.U (-s)).toClm ∈ S.M) ∧
      SatisfiesBoundedKMSStrip S.M S.xi (fun s => G.U (-s)) (2 * Real.pi) ∧
      ¬ SatisfiesKMSStrip S.M S.xi G.U (2 * Real.pi) ∧
      (∃ s : ℝ, (G.U s).toClm ≠ S.D.unitary (-s / (2 * Real.pi))) := by
  intro S
  let G := rescaledUnitaryGroup (scaledModularGroup S (2 * Real.pi)) (-1)
  have heq_U (s : ℝ) : (G.U s).toClm = S.D.unitary (s / (2 * Real.pi)) := by
    change S.D.unitary (-((-1) * s) / (2 * Real.pi)) = S.D.unitary (s / (2 * Real.pi))
    congr 1; ring
  have hfix : ∀ s : ℝ, (G.U s).toClm S.xi = S.xi := fun s => by
    rw [heq_U s]; exact S.fixes_xi (s / (2 * Real.pi))
  have hpres : ∀ (s : ℝ) (a : HS (Fin 2) →L[ℂ] HS (Fin 2)), a ∈ S.M →
      (G.U s).toClm * a * (G.U (-s)).toClm ∈ S.M := fun s a ha => by
    rw [heq_U s, heq_U (-s), show (-s) / (2 * Real.pi) = -(s / (2 * Real.pi)) by ring]
    exact S.modular_covariance (s / (2 * Real.pi)) a ha
  have hrev : SatisfiesBoundedKMSStrip S.M S.xi (fun s => G.U (-s)) (2 * Real.pi) := by
    have hfun : (fun s => G.U (-s)) = (scaledModularGroup S (2 * Real.pi)).U := by
      funext s
      apply UnitaryOp.ext'
      change S.D.unitary (-((-1) * -s) / (2 * Real.pi)) = S.D.unitary (-s / (2 * Real.pi))
      congr 1; ring
    rw [hfun]
    intro a b ha hb
    exact standardModularData_satisfiesBoundedKMSStrip S (mul_pos two_pos Real.pi_pos) ha hb
  let s₀ : ℝ := Real.pi * Real.pi / Real.log 3
  have hne : (G.U s₀).toClm ≠ S.D.unitary (-s₀ / (2 * Real.pi)) := by
    intro h
    rw [heq_U s₀] at h
    have happ := congrArg (fun T : HS (Fin 2) →L[ℂ] HS (Fin 2) =>
      T (ofMat (Matrix.single (0 : Fin 2) 1 (1 : ℂ))) (0, 1)) h
    rw [twoLevel_unitary_E01, twoLevel_unitary_E01] at happ
    have hlog3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have h1 : s₀ / (2 * Real.pi) * -Real.log 3 = -(Real.pi / 2) := by
      dsimp [s₀]; field_simp [hlog3, hpi]
    have h2 : -s₀ / (2 * Real.pi) * -Real.log 3 = Real.pi / 2 := by
      dsimp [s₀]; field_simp [hlog3, hpi]
    rw [h1, h2, Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I, Complex.inv_I] at happ
    have him := congrArg Complex.im happ
    norm_num at him
  refine ⟨G, heq_U, hfix, hpres, hrev,
    fun hkms => hne (kms_flow_eq_modular S G (by positivity) hfix hpres hkms s₀), ⟨s₀, hne⟩⟩

theorem wedge_drop_kms_trivial_flow_counterexample :
    ∃ G : StronglyContUnitaryGroup (ScalarFockSpace 1 one_pos),
      (∀ s : ℝ, (G.U s).toClm = 1) ∧
      (∀ s : ℝ, (G.U s).toClm (vacuum (OneParticleSpace 1 one_pos)) =
        vacuum (OneParticleSpace 1 one_pos)) ∧
      (∀ (s : ℝ) (a : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos),
        a ∈ wedgeVN 1 one_pos → (G.U s).toClm * a * (G.U (-s)).toClm ∈ wedgeVN 1 one_pos) ∧
      ¬ SatisfiesKMSStrip (wedgeVN 1 one_pos) (vacuum (OneParticleSpace 1 one_pos))
        G.U (2 * Real.pi) ∧
      (∃ (s : ℝ) (x : ScalarFockSpace 1 one_pos),
        (G.U s).toClm x ≠ poincare 1 one_pos (0, xBoost s) x) := by
  let G := trivialUnitaryGroup (ScalarFockSpace 1 one_pos)
  obtain ⟨_, _, _, hboost₀, s₀, hs₀⟩ := wedge_boost_positive_witness
  have hex : ∃ x : ScalarFockSpace 1 one_pos,
      (G.U s₀).toClm x ≠ poincare 1 one_pos (0, xBoost s₀) x := by
    by_contra hall
    push Not at hall
    apply hs₀
    ext x
    rw [hboost₀ s₀ x]
    exact (hall x).symm
  obtain ⟨x₀, hx₀⟩ := hex
  have hpres : ∀ (s : ℝ) (a : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos),
      a ∈ wedgeVN 1 one_pos → (G.U s).toClm * a * (G.U (-s)).toClm ∈ wedgeVN 1 one_pos :=
    fun _ a ha => by
      change UnitaryOp.one.toClm * a * UnitaryOp.one.toClm ∈ wedgeVN 1 one_pos
      rwa [one_mul_a_mul_one]
  refine ⟨G, fun _ => rfl, fun _ => rfl, hpres, fun hkms => ?_, ⟨s₀, x₀, hx₀⟩⟩
  exact hx₀ (wedge_kms_2pi_flow_eq_boost 1 one_pos G (fun _ => rfl) hpres hkms s₀ x₀)

theorem drop_cyclic_counterexample :
    ∃ (M : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) (xi : EuclideanSpace ℂ (Fin 2))
      (G₁ G₂ : StronglyContUnitaryGroup (EuclideanSpace ℂ (Fin 2))),
      ‖xi‖ = 1 ∧
      (∀ a : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2), a ∈ M → a xi = 0 → a = 0) ∧
      ¬ Dense {h : EuclideanSpace ℂ (Fin 2) |
        ∃ a : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2), a ∈ M ∧ a xi = h} ∧
      (∀ s : ℝ, (G₁.U s).toClm xi = xi) ∧
      (∀ s : ℝ, (G₂.U s).toClm xi = xi) ∧
      (∀ (s : ℝ) (a : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)), a ∈ M →
        (G₁.U s).toClm * a * (G₁.U (-s)).toClm ∈ M) ∧
      (∀ (s : ℝ) (a : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)), a ∈ M →
        (G₂.U s).toClm * a * (G₂.U (-s)).toClm ∈ M) ∧
      SatisfiesBoundedKMSStrip M xi G₁.U (2 * Real.pi) ∧
      SatisfiesBoundedKMSStrip M xi G₂.U (2 * Real.pi) ∧
      (∃ s : ℝ, (G₁.U s).toClm ≠ (G₂.U s).toClm) := by
  let M : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)) :=
    (fullOperatorAlgebra : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))).commutant
  let xi : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
  let G₁ := trivialUnitaryGroup (EuclideanSpace ℂ (Fin 2))
  let G₂ := fin2PhaseGroup
  have hnorm : ‖xi‖ = 1 := eSingle_norm 0
  have hsep : ∀ a : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      a ∈ M → a xi = 0 → a = 0 := by
    intro a ha ha0
    obtain ⟨c, rfl⟩ := (mem_fullCommutant_iff_scalar a).mp ha
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) ha0
    change c * xi 0 = 0 at h0
    simp only [xi, eSingle_apply, ite_true, mul_one] at h0
    rw [h0, zero_smul]
  have hnot_cyc : ¬ Dense {h : EuclideanSpace ℂ (Fin 2) |
      ∃ a : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2), a ∈ M ∧ a xi = h} := by
    intro hdense
    let e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (1 : ℂ)
    have h1 : e1 1 = 0 := by
      refine hdense.induction ?_ (isClosed_eq (PiLp.continuous_apply 2 _ 1) continuous_const) e1
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨c, rfl⟩ := (mem_fullCommutant_iff_scalar a).mp ha
      change c * xi 1 = 0
      simp [xi, eSingle_apply]
    simp [e1, eSingle_apply] at h1
  have hfix₂ (s : ℝ) : (G₂.U s).toClm xi = xi := by
    ext i
    fin_cases i
    · rfl
    · change Complex.exp ((s : ℂ) * Complex.I) * xi 1 = xi 1
      simp [xi, eSingle_apply]
  have hpres_any (G : StronglyContUnitaryGroup (EuclideanSpace ℂ (Fin 2))) (s : ℝ)
      (a : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (ha : a ∈ M) :
      (G.U s).toClm * a * (G.U (-s)).toClm ∈ M := by
    obtain ⟨c, rfl⟩ := (mem_fullCommutant_iff_scalar a).mp ha
    rw [mem_fullCommutant_iff_scalar]
    refine ⟨c, ContinuousLinearMap.ext fun v => ?_⟩
    change (G.U s).toClm (c • (G.U (-s)).toClm v) = c • v
    rw [map_smul]
    have hinv : (G.U s).toClm ((G.U (-s)).toClm v) = v := by
      change ((G.U s).toClm * (G.U (-s)).toClm) v = v
      rw [unitaryGroup_neg_comp]; rfl
    rw [hinv]
  have hkms_any (G : StronglyContUnitaryGroup (EuclideanSpace ℂ (Fin 2)))
      (hfix : ∀ s : ℝ, (G.U s).toClm xi = xi) :
      SatisfiesBoundedKMSStrip M xi G.U (2 * Real.pi) := by
    intro a b ha hb
    obtain ⟨c₁, rfl⟩ := (mem_fullCommutant_iff_scalar a).mp ha
    obtain ⟨c₂, rfl⟩ := (mem_fullCommutant_iff_scalar b).mp hb
    refine ⟨fun _ => c₁ * c₂, continuousOn_const, fun _ _ _ => differentiableAt_const _,
      ⟨‖c₁ * c₂‖, fun _ _ _ => le_rfl⟩, fun s => ?_, fun s => ?_⟩
    · change c₁ * c₂ = inner ℂ xi (c₁ • (G.U s).toClm (c₂ • (G.U (-s)).toClm xi))
      rw [hfix (-s), map_smul, hfix s, smul_smul, inner_smul_right, inner_self_eq_norm_sq_to_K,
        hnorm]
      simp
    · change c₁ * c₂ = inner ℂ xi ((G.U s).toClm (c₂ • (G.U (-s)).toClm (c₁ • xi)))
      rw [map_smul (G.U (-s)).toClm c₁ xi, hfix (-s), smul_smul, map_smul, hfix s, inner_smul_right,
        inner_self_eq_norm_sq_to_K, hnorm]
      simp [mul_comm]
  have hne : (G₁.U Real.pi).toClm ≠ (G₂.U Real.pi).toClm := by
    intro h
    let e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (1 : ℂ)
    have h1 := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) =>
      T e1 1) h
    change e1 1 = Complex.exp ((Real.pi : ℂ) * Complex.I) * e1 1 at h1
    simp only [e1, eSingle_apply, ite_true, Complex.exp_pi_mul_I, mul_one] at h1
    norm_num at h1
  refine ⟨M, xi, G₁, G₂, hnorm, hsep, hnot_cyc, fun _ => rfl, hfix₂,
    hpres_any G₁, hpres_any G₂, hkms_any G₁ (fun _ => rfl), hkms_any G₂ hfix₂,
    ⟨Real.pi, hne⟩⟩

theorem nonseparating_cyclic_no_kms_control :
    ∃ (M : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) (xi : EuclideanSpace ℂ (Fin 2)),
      ‖xi‖ = 1 ∧
      Dense {h : EuclideanSpace ℂ (Fin 2) |
        ∃ a : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2), a ∈ M ∧ a xi = h} ∧
      (∃ b : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
        b ∈ M ∧ b xi = 0 ∧ b ≠ 0) ∧
      (∀ (G : StronglyContUnitaryGroup (EuclideanSpace ℂ (Fin 2))) (β : ℝ),
        0 < β → ¬ SatisfiesKMSStrip M xi G.U β) := by
  let M : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)) := fullOperatorAlgebra
  let xi : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
  have hnorm : ‖xi‖ = 1 := eSingle_norm 0
  have hcyc : Dense {h : EuclideanSpace ℂ (Fin 2) |
      ∃ a : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2), a ∈ M ∧ a xi = h} := by
    refine dense_univ.mono fun h _ => ?_
    let a : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      ({ toFun := fun v => v 0 • h
         map_add' := fun u v => by simp [add_smul]
         map_smul' := fun c v => by simp [mul_smul] } :
        EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).toContinuousLinearMap
    refine ⟨a, trivial, ?_⟩
    change xi 0 • h = h
    simp [xi, eSingle_apply]
  let b : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := fin2Elem 1 1
  have hb_xi : b xi = 0 := by
    change xi 1 • EuclideanSpace.single 1 (1 : ℂ) = 0
    simp [xi, eSingle_apply]
  have hb_ne : b ≠ 0 := by
    intro h0
    let e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (1 : ℂ)
    have h1 := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) =>
      T e1 1) h0
    change (e1 1 • e1) 1 = 0 at h1
    simp [e1, eSingle_apply] at h1
  refine ⟨M, xi, hnorm, hcyc, ⟨b, trivial, hb_xi, hb_ne⟩, fun G β hβ hkms => ?_⟩
  exact hb_ne (separating_of_cyclic_kms M xi hcyc G.U G.map_zero hβ hkms b trivial hb_xi)

theorem drop_beta_pos_counterexample :
    let S := tracialTwoLevelModularData
    ∃ G : StronglyContUnitaryGroup (HS (Fin 2)),
      (∀ s : ℝ, (G.U s).toClm S.xi = S.xi) ∧
      (∀ (s : ℝ) (a : HS (Fin 2) →L[ℂ] HS (Fin 2)), a ∈ S.M →
        (G.U s).toClm * a * (G.U (-s)).toClm ∈ S.M) ∧
      SatisfiesBoundedKMSStrip S.M S.xi G.U 0 ∧
      (∀ t : ℝ, S.D.unitary t = 1) ∧
      (∃ s : ℝ, (G.U s).toClm ≠ 1) := by
  intro S
  let G : StronglyContUnitaryGroup (HS (Fin 2)) :=
    { U := hsPhaseUnitary
      map_zero := hsPhaseUnitary_zero
      map_add := hsPhaseUnitary_comp
      strong_continuity := hsPhaseUnitary_continuous }
  refine ⟨G, hsPhaseUnitary_fixes_tracial_xi, fun s a ha => ?_, fun {a b} ha hb => ?_,
    tracialTwoLevel_unitary_eq_one, ⟨Real.pi, fun h => ?_⟩⟩
  · obtain ⟨A, rfl⟩ := (mem_leftMulVN_iff a).mp ha
    rw [hsPhaseUnitary_conj_leftMulOp]
    exact (mem_leftMulVN_iff _).mpr ⟨_, rfl⟩
  · obtain ⟨A, rfl⟩ := (mem_leftMulVN_iff a).mp ha
    obtain ⟨B, rfl⟩ := (mem_leftMulVN_iff b).mp hb
    let F : ℂ → ℂ := fun z =>
      inner ℂ S.xi (leftMulOp A ((G.U z.re).toClm (leftMulOp B ((G.U (-z.re)).toClm S.xi))))
    have hcont : Continuous F := by
      have h1 : Continuous (fun z : ℂ =>
          (G.U z.re).toClm (leftMulOp B ((G.U (-z.re)).toClm S.xi))) :=
        (continuous_conj_apply G (leftMulOp B) S.xi).comp Complex.continuous_re
      exact continuous_const.inner ((leftMulOp A).continuous.comp h1)
    refine ⟨F, hcont.continuousOn, fun z h1 h2 => absurd h1 (not_lt_of_ge h2.le),
      ⟨‖leftMulOp A‖ * ‖leftMulOp B‖, fun z _ _ => ?_⟩, fun s => ?_, fun s => ?_⟩
    · dsimp only [F]
      refine (norm_inner_le_norm _ _).trans ?_
      rw [S.norm_xi, one_mul]
      refine ((leftMulOp A).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [(G.U z.re).norm_apply]
      simpa only [(G.U (-z.re)).norm_apply, S.norm_xi, mul_one] using
        (leftMulOp B).le_opNorm ((G.U (-z.re)).toClm S.xi)
    · dsimp only [F]
      rw [Complex.ofReal_re]
      rfl
    · dsimp only [F]
      have hre : ((s : ℂ) + ((0 : ℝ) : ℂ) * Complex.I).re = s := by simp
      rw [hre]
      change inner ℂ S.xi ((leftMulOp A *
          ((hsPhaseUnitary s).toClm * leftMulOp B * (hsPhaseUnitary (-s)).toClm)) S.xi) =
        inner ℂ S.xi (((hsPhaseUnitary s).toClm * leftMulOp B * (hsPhaseUnitary (-s)).toClm *
          leftMulOp A) S.xi)
      rw [hsPhaseUnitary_conj_leftMulOp, leftMulOp_mul, leftMulOp_mul,
        tracialTwoLevel_state_eq, tracialTwoLevel_state_eq, Matrix.trace_mul_comm]
  · have h1 := congrArg (fun T : HS (Fin 2) →L[ℂ] HS (Fin 2) =>
      T (ofMat (Matrix.single (0 : Fin 2) 1 (1 : ℂ))) (0, 1)) h
    change ((hsPhaseUnitary Real.pi).toClm
        (ofMat (Matrix.single (0 : Fin 2) 1 (1 : ℂ)))) (0, 1) =
      Matrix.single (0 : Fin 2) 1 (1 : ℂ) 0 1 at h1
    rw [hsPhaseUnitary_E01, Matrix.single_apply_same, neg_mul, Complex.exp_neg,
      Complex.exp_pi_mul_I, inv_neg, inv_one] at h1
    norm_num at h1

theorem drop_group_law_counterexample :
    let S := tracialTwoLevelModularData
    ∃ U : ℝ → UnitaryOp (HS (Fin 2)),
      U 0 = UnitaryOp.one ∧
      (∀ s : ℝ, star (U s).toClm = (U (-s)).toClm) ∧
      (∀ x : HS (Fin 2), Continuous (fun s : ℝ => (U s).toClm x)) ∧
      (∀ s : ℝ, (U s).toClm S.xi = S.xi) ∧
      (∀ (s : ℝ) (a : HS (Fin 2) →L[ℂ] HS (Fin 2)), a ∈ S.M →
        (U s).toClm * a * (U (-s)).toClm ∈ S.M) ∧
      SatisfiesKMSStrip S.M S.xi U (2 * Real.pi) ∧
      ¬ (∀ s t : ℝ, (U (s + t)).toClm = (U s).toClm.comp (U t).toClm) ∧
      (∃ s : ℝ, (U s).toClm ≠ S.D.unitary (-s / (2 * Real.pi))) ∧
      ¬ SatisfiesBoundedKMSStrip S.M S.xi U (2 * Real.pi) := by
  intro S
  let U : ℝ → UnitaryOp (HS (Fin 2)) := fun s => hsPhaseUnitary (Real.sinh s)
  have hU0 : U 0 = UnitaryOp.one := by dsimp [U]; rw [Real.sinh_zero, hsPhaseUnitary_zero]
  have hUstar (s : ℝ) : star (U s).toClm = (U (-s)).toClm := by
    dsimp [U]; rw [Real.sinh_neg, hsPhaseUnitary_star]
  have hUcont (x : HS (Fin 2)) : Continuous (fun s : ℝ => (U s).toClm x) :=
    (hsPhaseUnitary_continuous x).comp Real.continuous_sinh
  have hUfix (s : ℝ) : (U s).toClm S.xi = S.xi := hsPhaseUnitary_fixes_tracial_xi (Real.sinh s)
  have hUpres (s : ℝ) (a : HS (Fin 2) →L[ℂ] HS (Fin 2)) (ha : a ∈ S.M) :
      (U s).toClm * a * (U (-s)).toClm ∈ S.M := by
    obtain ⟨A, rfl⟩ := (mem_leftMulVN_iff a).mp ha
    dsimp [U]
    rw [Real.sinh_neg, hsPhaseUnitary_conj_leftMulOp]
    exact (mem_leftMulVN_iff _).mpr ⟨_, rfl⟩
  have hkms : SatisfiesKMSStrip S.M S.xi U (2 * Real.pi) := by
    intro a b ha hb
    obtain ⟨A, rfl⟩ := (mem_leftMulVN_iff a).mp ha
    obtain ⟨B, rfl⟩ := (mem_leftMulVN_iff b).mp hb
    let F : ℂ → ℂ := fun z => ((1 / 2 : ℝ) : ℂ) *
      (A * (diagPhaseMat (Complex.sinh z) * B * diagPhaseMat (-Complex.sinh z))).trace
    have hF_eq (z : ℂ) : F z = ((1 / 2 : ℝ) : ℂ) *
        (A 0 0 * B 0 0 + A 0 1 * (Complex.exp (Complex.sinh z * Complex.I) * B 1 0) +
          (A 1 0 * (B 0 1 * Complex.exp (-Complex.sinh z * Complex.I)) + A 1 1 * B 1 1)) := by
      dsimp only [F]
      congr 1
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, diagPhaseMat,
        Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.reduceEq, ite_true, ite_false, one_mul, mul_one, zero_mul,
        mul_zero, add_zero, zero_add]
      have h0 : Complex.exp (Complex.sinh z * Complex.I) *
          Complex.exp (-Complex.sinh z * Complex.I) = 1 := by
        rw [← Complex.exp_add]
        have : Complex.sinh z * Complex.I + -Complex.sinh z * Complex.I = 0 := by ring
        rw [this, Complex.exp_zero]
      linear_combination A 1 1 * B 1 1 * h0
    have hF_diff : Differentiable ℂ F := by
      have hfn : F = fun z => ((1 / 2 : ℝ) : ℂ) *
          (A 0 0 * B 0 0 + A 0 1 * (Complex.exp (Complex.sinh z * Complex.I) * B 1 0) +
            (A 1 0 * (B 0 1 * Complex.exp (-Complex.sinh z * Complex.I)) + A 1 1 * B 1 1)) :=
        funext hF_eq
      rw [hfn]
      fun_prop
    have hbot_aux (s : ℝ) : F (s : ℂ) =
        inner ℂ S.xi ((leftMulOp A * ((U s).toClm * leftMulOp B * (U (-s)).toClm)) S.xi) := by
      dsimp only [U]
      rw [Real.sinh_neg, hsPhaseUnitary_conj_leftMulOp, leftMulOp_mul, tracialTwoLevel_state_eq]
      dsimp only [F]
      rw [Complex.ofReal_sinh]
    refine ⟨F, hF_diff.continuous.continuousOn, fun z _ _ => hF_diff z, hbot_aux, fun s => ?_⟩
    have hper : F ((s : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I) = F (s : ℂ) := by
      dsimp only [F]
      rw [csinh_add_two_pi_I]
    rw [hper]
    dsimp only [U]
    rw [Real.sinh_neg, hsPhaseUnitary_conj_leftMulOp, leftMulOp_mul, tracialTwoLevel_state_eq,
      Matrix.trace_mul_comm]
    dsimp only [F]
    rw [Complex.ofReal_sinh]
  have hnot_grp : ¬ (∀ s t : ℝ, (U (s + t)).toClm = (U s).toClm.comp (U t).toClm) := by
    intro hgrp
    have h11 := hgrp 1 1
    dsimp only [U] at h11
    rw [← hsPhaseUnitary_comp] at h11
    have happ := congrArg (fun T : HS (Fin 2) →L[ℂ] HS (Fin 2) =>
      T (ofMat (Matrix.single (0 : Fin 2) 1 (1 : ℂ))) (0, 1)) h11
    rw [hsPhaseUnitary_E01, hsPhaseUnitary_E01] at happ
    have hmul : Complex.exp (((Real.sinh 2 - 2 * Real.sinh 1 : ℝ) : ℂ) * Complex.I) = 1 := by
      have h1 := congrArg (fun z : ℂ => z * Complex.exp (((Real.sinh (1 + 1) : ℝ) : ℂ) * Complex.I))
        happ
      rw [← Complex.exp_add, ← Complex.exp_add] at h1
      have hL : -(Real.sinh (1 + 1) : ℂ) * Complex.I + (Real.sinh (1 + 1) : ℂ) * Complex.I = 0 := by
        ring
      have hR : -((Real.sinh 1 + Real.sinh 1 : ℝ) : ℂ) * Complex.I +
          ((Real.sinh (1 + 1) : ℝ) : ℂ) * Complex.I =
          ((Real.sinh 2 - 2 * Real.sinh 1 : ℝ) : ℂ) * Complex.I := by
        rw [show (1 : ℝ) + 1 = 2 by norm_num]; push_cast; ring
      rw [hL, Complex.exp_zero, hR] at h1
      exact h1.symm
    obtain ⟨hpos, hlt⟩ := sinh_two_sub_two_sinh_one_bounds
    exact cexp_mul_I_ne_one_of_pos_lt_two_pi hpos hlt hmul
  have hne_mod : (U 1).toClm ≠ S.D.unitary (-(1 : ℝ) / (2 * Real.pi)) := by
    intro h
    rw [tracialTwoLevel_unitary_eq_one] at h
    have happ := congrArg (fun T : HS (Fin 2) →L[ℂ] HS (Fin 2) =>
      T (ofMat (Matrix.single (0 : Fin 2) 1 (1 : ℂ))) (0, 1)) h
    change ((hsPhaseUnitary (Real.sinh 1)).toClm
        (ofMat (Matrix.single (0 : Fin 2) 1 (1 : ℂ)))) (0, 1) =
      Matrix.single (0 : Fin 2) 1 (1 : ℂ) 0 1 at happ
    rw [hsPhaseUnitary_E01, Matrix.single_apply_same, neg_mul, Complex.exp_neg,
      inv_eq_one] at happ
    obtain ⟨hpos, hlt⟩ := sinh_one_bounds
    exact cexp_mul_I_ne_one_of_pos_lt_two_pi hpos hlt happ
  have hnot_bdd : ¬ SatisfiesBoundedKMSStrip S.M S.xi U (2 * Real.pi) := by
    intro hbdd_kms
    let a : HS (Fin 2) →L[ℂ] HS (Fin 2) := leftMulOp (Matrix.single (1 : Fin 2) 0 (1 : ℂ))
    let b : HS (Fin 2) →L[ℂ] HS (Fin 2) := leftMulOp (Matrix.single (0 : Fin 2) 1 (1 : ℂ))
    have ha : a ∈ S.M := (mem_leftMulVN_iff _).mpr ⟨_, rfl⟩
    have hb : b ∈ S.M := (mem_leftMulVN_iff _).mpr ⟨_, rfl⟩
    obtain ⟨F, hcont, hdiff, ⟨C, hC⟩, hbot, _⟩ := hbdd_kms ha hb
    let G_ent : ℂ → ℂ := fun z => ((1 / 2 : ℝ) : ℂ) * Complex.exp (-Complex.sinh z * Complex.I)
    have hG_diff : Differentiable ℂ G_ent := by fun_prop
    have hmatch : ∀ s : ℝ, F (s : ℂ) - G_ent (s : ℂ) = 0 := fun s => by
      rw [sub_eq_zero, hbot s]
      dsimp only [U, a, b, G_ent]
      rw [Real.sinh_neg, hsPhaseUnitary_conj_leftMulOp, leftMulOp_mul, tracialTwoLevel_state_eq]
      congr 1
      rw [Matrix.trace, Fin.sum_univ_two, Complex.ofReal_sinh]
      simp [Matrix.mul_apply, Fin.sum_univ_two, diagPhaseMat, Matrix.single_apply, neg_mul]
    let r : ℝ := 4 * |C| + 4
    let z₀ : ℂ := (r : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I
    have hz0 : 0 ≤ z₀.im := by
      dsimp [z₀]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
      exact div_nonneg Real.pi_pos.le zero_le_two
    have hz2 : z₀.im ≤ 2 * Real.pi := by
      dsimp [z₀]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
      linarith [Real.pi_pos]
    have heq0 := strip_eq_zero_of_real_eq_zero (by positivity : (0 : ℝ) < 2 * Real.pi)
      (hcont.sub hG_diff.continuous.continuousOn)
      (fun z hz1 hz2 => (hdiff z hz1 hz2).sub (hG_diff z))
      hmatch z₀ hz0 hz2
    dsimp only [Pi.sub_apply] at heq0
    have hFz : F z₀ = G_ent z₀ := sub_eq_zero.mp heq0
    have hleC : ‖G_ent z₀‖ ≤ C := by rw [← hFz]; exact hC z₀ hz0 hz2
    have hval : G_ent z₀ = ((1 / 2 * Real.exp (Real.cosh r) : ℝ) : ℂ) := by
      dsimp only [G_ent, z₀]
      rw [csinh_add_pi_div_two_I]
      have harg : -(Complex.I * (Real.cosh r : ℂ)) * Complex.I = (Real.cosh r : ℂ) := by
        linear_combination -(Real.cosh r : ℂ) * Complex.I_sq
      rw [harg, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    rw [hval, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hleC
    have her : r + 1 ≤ Real.exp r := Real.add_one_le_exp r
    have hcosh : (r + 1) / 2 ≤ Real.cosh r := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-r)]
    have hexp_cosh : Real.cosh r + 1 ≤ Real.exp (Real.cosh r) := Real.add_one_le_exp (Real.cosh r)
    have hCabs : C ≤ |C| := le_abs_self C
    dsimp [r] at hcosh
    linarith
  exact ⟨U, hU0, hUstar, hUcont, hUfix, hUpres, hkms, hnot_grp, ⟨1, hne_mod⟩, hnot_bdd⟩

end HypothesisCounterexamples

assert_no_sorry separating_of_cyclic_kms
assert_no_sorry stronglyContinuous_of_unitaryGroup_kms
assert_no_sorry kms_flow_eq_modular
assert_no_sorry standardModularData_satisfiesBoundedKMSStrip
assert_no_sorry kms_flow_iff_modular
assert_no_sorry kms_2pi_flow_iff_modular
assert_no_sorry bounded_kms_strip_of_kms_strip
assert_no_sorry kms_flow_eq_modular_of_cyclic
assert_no_sorry standardModularData_unitary_eq
assert_no_sorry kms_flow_eq_modular_of_bounded_spectrum
assert_no_sorry wedge_kms_2pi_flow_eq_boost
assert_no_sorry wedge_kms_2pi_flow_iff_boost
assert_no_sorry wedge_kms_unruh_flow_iff_boost
assert_no_sorry twoLevel_modular_flow_positive_witness
assert_no_sorry wedge_boost_positive_witness
assert_no_sorry drop_vector_invariance_counterexample
assert_no_sorry wedge_drop_vector_invariance_counterexample
assert_no_sorry drop_kms_trivial_flow_counterexample
assert_no_sorry drop_kms_wrong_temperature_counterexample
assert_no_sorry drop_kms_reversed_time_counterexample
assert_no_sorry wedge_drop_kms_trivial_flow_counterexample
assert_no_sorry drop_cyclic_counterexample
assert_no_sorry nonseparating_cyclic_no_kms_control
assert_no_sorry drop_beta_pos_counterexample
assert_no_sorry drop_group_law_counterexample

assert_pure_kernel SatisfiesKMSStrip
assert_pure_kernel SatisfiesBoundedKMSStrip
assert_pure_kernel SatisfiesBoundedKMSStrip.toKMSStrip
assert_pure_kernel scaledModularGroup
assert_pure_kernel tracialTwoLevelModularData
assert_pure_kernel separating_of_cyclic_kms
assert_pure_kernel stronglyContinuous_of_unitaryGroup_kms
assert_pure_kernel kms_flow_eq_modular
assert_pure_kernel standardModularData_satisfiesBoundedKMSStrip
assert_pure_kernel kms_flow_iff_modular
assert_pure_kernel kms_2pi_flow_iff_modular
assert_pure_kernel bounded_kms_strip_of_kms_strip
assert_pure_kernel kms_flow_eq_modular_of_cyclic
assert_pure_kernel standardModularData_unitary_eq
assert_pure_kernel kms_flow_eq_modular_of_bounded_spectrum
assert_pure_kernel wedge_kms_2pi_flow_eq_boost
assert_pure_kernel wedge_kms_2pi_flow_iff_boost
assert_pure_kernel wedge_kms_unruh_flow_iff_boost
assert_pure_kernel twoLevel_modular_flow_positive_witness
assert_pure_kernel wedge_boost_positive_witness
assert_pure_kernel drop_vector_invariance_counterexample
assert_pure_kernel wedge_drop_vector_invariance_counterexample
assert_pure_kernel drop_kms_trivial_flow_counterexample
assert_pure_kernel drop_kms_wrong_temperature_counterexample
assert_pure_kernel drop_kms_reversed_time_counterexample
assert_pure_kernel wedge_drop_kms_trivial_flow_counterexample
assert_pure_kernel drop_cyclic_counterexample
assert_pure_kernel nonseparating_cyclic_no_kms_control
assert_pure_kernel drop_beta_pos_counterexample
assert_pure_kernel drop_group_law_counterexample

assert_statement_coupled separating_of_cyclic_kms
  [SatisfiesKMSStrip, VonNeumannAlgebra, UnitaryOp]
assert_statement_coupled stronglyContinuous_of_unitaryGroup_kms
  [SatisfiesKMSStrip, VonNeumannAlgebra, UnitaryOp]
assert_statement_coupled kms_flow_eq_modular
  [SatisfiesKMSStrip, StandardModularData, StronglyContUnitaryGroup]
assert_statement_coupled kms_flow_eq_modular_of_bounded_spectrum
  [SatisfiesBoundedKMSStrip, StandardModularData, StronglyContUnitaryGroup]
assert_statement_coupled wedge_kms_2pi_flow_eq_boost
  [SatisfiesKMSStrip, wedgeVN, poincare, xBoost, StronglyContUnitaryGroup]
assert_statement_coupled wedge_kms_2pi_flow_iff_boost
  [SatisfiesBoundedKMSStrip, wedgeVN, poincare, xBoost, StronglyContUnitaryGroup]
assert_statement_coupled wedge_kms_unruh_flow_iff_boost
  [SatisfiesBoundedKMSStrip, wedgeVN, poincare, xBoost, StronglyContUnitaryGroup]
assert_statement_coupled twoLevel_modular_flow_positive_witness
  [twoLevelModularData, scaledModularGroup, SatisfiesBoundedKMSStrip]
assert_statement_coupled wedge_boost_positive_witness
  [wedgeStandardModularData, scaledModularGroup, wedgeVN, poincare, xBoost, SatisfiesBoundedKMSStrip]
assert_statement_coupled drop_vector_invariance_counterexample
  [twoLevelModularData, SatisfiesBoundedKMSStrip]
assert_statement_coupled wedge_drop_vector_invariance_counterexample
  [wedgeVN, poincare, xBoost, SatisfiesBoundedKMSStrip]
assert_statement_coupled drop_kms_trivial_flow_counterexample
  [twoLevelModularData, SatisfiesKMSStrip]
assert_statement_coupled drop_kms_wrong_temperature_counterexample
  [twoLevelModularData, SatisfiesBoundedKMSStrip, SatisfiesKMSStrip]
assert_statement_coupled drop_kms_reversed_time_counterexample
  [twoLevelModularData, SatisfiesBoundedKMSStrip, SatisfiesKMSStrip]
assert_statement_coupled wedge_drop_kms_trivial_flow_counterexample
  [wedgeVN, poincare, xBoost, SatisfiesKMSStrip]
assert_statement_coupled drop_cyclic_counterexample
  [SatisfiesBoundedKMSStrip, StronglyContUnitaryGroup]
assert_statement_coupled nonseparating_cyclic_no_kms_control
  [SatisfiesKMSStrip, StronglyContUnitaryGroup]
assert_statement_coupled drop_beta_pos_counterexample
  [tracialTwoLevelModularData, SatisfiesBoundedKMSStrip]
assert_statement_coupled drop_group_law_counterexample
  [tracialTwoLevelModularData, SatisfiesKMSStrip, SatisfiesBoundedKMSStrip]

end

end PhysProof.Analysis.ModularTheory.KMSModularFlowUniqueness
