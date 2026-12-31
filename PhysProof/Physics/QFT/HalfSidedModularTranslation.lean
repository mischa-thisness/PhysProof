import PhysProof.Analysis.ModularTheory.StoneBridge
import PhysProof.Analysis.ModularTheory.KMSModularFlowUniqueness
import PhysProof.Analysis.ModularTheory.StrongIntegrals
import PhysProof.Analysis.UnboundedOperator.BorelPVMBridge
import PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy
import PhysProof.Physics.QFT.FreeField.RelativeEntropyMonotonicity
import PhysProof.Physics.QFT.FreeField.FreeScalarWedgeNoDensityMatrix
import PhysProof.Physics.QFT.FreeField.FockJointSpectralMeasure
import PhysProof.Physics.QFT.FreeField.FockPoincareStrongContinuity
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! Half-Sided Modular Translation — Half-sided modular inclusions for a common cyclic-separating vector, null-shifted 4D m>0 free-scalar wedges, finite-dim/tracial no-go, and Araki-Zsido translation; weights not covered. -/

namespace PhysProof.Physics.QFT.HalfSidedModularTranslation

open Filter MeasureTheory Set Topology
open PhysProof.BoseFockSpace PhysProof.FockAntiunitary PhysProof.FreeScalarLocalAlgebras
open PhysProof.FreeScalarVacuumAlgebraNet
open PhysProof.ModularTheory.BoundedRecovery
open PhysProof.Analysis.ModularTheory.FiniteGNSBridge
open PhysProof.Analysis.ModularTheory.BorelSpectralBridge
open PhysProof.Analysis.ModularTheory.KMSModularFlowUniqueness
open PhysProof.Physics.QFT.Axioms.ModularRelativeEntropy
open PhysProof.Physics.QFT.FreeField.BisognanoWichmannFreeScalar
open PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy
open PhysProof.Physics.QFT.FreeField.RelativeEntropyMonotonicity
open PhysProof.Physics.QFT.FreeField.FreeScalarWedgeNoDensityMatrix
open scoped BigOperators Matrix ComplexConjugate NNReal

noncomputable section

universe u v

section CoreDefinitions

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure HalfSidedModularInclusion (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  M : VonNeumannAlgebra H
  N : VonNeumannAlgebra H
  subalgebra : N ≤ M
  xi : H
  norm_xi : ‖xi‖ = 1
  cyclic_N : Dense {h : H | ∃ a : H →L[ℂ] H, a ∈ N ∧ a xi = h}
  separating_M : ∀ a : H →L[ℂ] H, a ∈ M → a xi = 0 → a = 0
  half_sided_neg : ∀ t : ℝ, t ≤ 0 → ∀ a : H →L[ℂ] H, a ∈ N →
    ({ M := M
       xi := xi
       norm_xi := norm_xi
       cyclic := cyclic_N.mono (by rintro _ ⟨b, hb, rfl⟩; exact ⟨b, subalgebra hb, rfl⟩)
       separating := separating_M } :
      CyclicSeparatingData H).toStandardModularData.sigma t a ∈ N

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def HalfSidedModularInclusion.dataM (I : HalfSidedModularInclusion H) :
    CyclicSeparatingData H where
  M := I.M
  xi := I.xi
  norm_xi := I.norm_xi
  cyclic := I.cyclic_N.mono (by rintro _ ⟨b, hb, rfl⟩; exact ⟨b, I.subalgebra hb, rfl⟩)
  separating := I.separating_M

def HalfSidedModularInclusion.dataN (I : HalfSidedModularInclusion H) :
    CyclicSeparatingData H where
  M := I.N
  xi := I.xi
  norm_xi := I.norm_xi
  cyclic := I.cyclic_N
  separating a ha h0 := I.separating_M a (I.subalgebra ha) h0

def HalfSidedModularInclusion.modM (I : HalfSidedModularInclusion H) :
    StandardModularData H :=
  I.dataM.toStandardModularData

def HalfSidedModularInclusion.modN (I : HalfSidedModularInclusion H) :
    StandardModularData H :=
  I.dataN.toStandardModularData

def HalfSidedModularInclusion.IsProper (I : HalfSidedModularInclusion H) : Prop :=
  I.N ≠ I.M

def HasPositiveGenerator (G : StronglyContUnitaryGroup H) : Prop :=
  ∃ E : BorelPVM H, BorelPVM.SupportedOnNonneg E ∧ BorelPVM.stoneGroupB E = G

def IsBorchersTranslation (I : HalfSidedModularInclusion H)
    (U : StronglyContUnitaryGroup H) : Prop :=
  HasPositiveGenerator U ∧
  (∀ s : ℝ, (U.U s).toClm I.xi = I.xi) ∧
  (∀ t s : ℝ,
    I.modM.D.unitary t * (U.U s).toClm * I.modM.D.unitary (-t) =
      (U.U (Real.exp (-2 * Real.pi * t) * s)).toClm) ∧
  (∀ t s : ℝ,
    I.modN.D.unitary t * (U.U s).toClm * I.modN.D.unitary (-t) =
      (U.U (Real.exp (-2 * Real.pi * t) * s)).toClm) ∧
  (∀ (s : ℝ) (x : H), I.modM.J ((U.U s).toClm (I.modM.J x)) = (U.U (-s)).toClm x) ∧
  (∀ (s : ℝ) (x : H), I.modN.J ((U.U s).toClm (I.modN.J x)) = (U.U (-s)).toClm x) ∧
  (∀ t : ℝ,
    (U.U (1 - Real.exp (2 * Real.pi * t))).toClm =
      I.modN.D.unitary (-t) * I.modM.D.unitary t) ∧
  (∀ t : ℝ,
    I.modN.D.unitary t = (U.U 1).toClm * I.modM.D.unitary t * (U.U (-1)).toClm) ∧
  (∀ x : H, (U.U 2).toClm x = I.modN.J (I.modM.J x)) ∧
  (∀ a : H →L[ℂ] H, a ∈ I.N ↔ (U.U (-1)).toClm * a * (U.U 1).toClm ∈ I.M) ∧
  (∀ s : ℝ, 0 ≤ s → ∀ a : H →L[ℂ] H, a ∈ I.M →
    (U.U s).toClm * a * (U.U (-s)).toClm ∈ I.M)

def unitaryOpEquiv (u : UnitaryOp H) : H ≃ₗᵢ[ℂ] H :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := u.toClm.toLinearMap
      norm_map' := u.norm_apply }
    u.surjective

end CoreDefinitions

section ModularUniquenessAndCollapse

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def pullbackBCF' {K : Set ℂ} [CompactSpace K] (ψ : BoundedContinuousFunction ℝ ℂ)
    (hψ : ∀ u : ℝ, ψ u ∈ K) :
    C(K, ℂ) →⋆ₐ[ℂ] BoundedContinuousFunction ℝ ℂ where
  toFun φ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun u => φ ⟨ψ u, hψ u⟩)
    (φ.continuous.comp (ψ.continuous.subtype_mk hψ))
    ‖φ‖ (fun u => ContinuousMap.norm_coe_le_norm φ ⟨ψ u, hψ u⟩)
  map_one' := by ext u; rfl
  map_mul' _ _ := by ext u; rfl
  map_zero' := by ext u; rfl
  map_add' _ _ := by ext u; rfl
  commutes' _ := by ext u; rfl
  map_star' _ := by ext u; rfl

private theorem continuous_pullbackBCF' {K : Set ℂ} [CompactSpace K]
    (ψ : BoundedContinuousFunction ℝ ℂ) (hψ : ∀ u : ℝ, ψ u ∈ K) :
    Continuous (pullbackBCF' ψ hψ) := by
  have hlip : LipschitzWith 1 (pullbackBCF' ψ hψ) := by
    refine LipschitzWith.of_dist_le_mul fun φ₁ φ₂ => ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun u =>
      ContinuousMap.norm_coe_le_norm (φ₁ - φ₂) ⟨ψ u, hψ u⟩
  exact hlip.continuous

private theorem pullbackBCF'_X {K : Set ℂ} [CompactSpace K]
    (ψ : BoundedContinuousFunction ℝ ℂ) (hψ : ∀ u : ℝ, ψ u ∈ K) :
    pullbackBCF' ψ hψ (Polynomial.toContinuousMapOnAlgHom K Polynomial.X) = ψ := by
  ext u
  simp [pullbackBCF']

private def laplaceCircle' : Set ℂ :=
  {z : ℂ | ‖z - (1 / 2 : ℂ)‖ = 1 / 2}

private theorem isCompact_laplaceCircle' : IsCompact laplaceCircle' := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_eq (continuous_id.sub continuous_const).norm continuous_const) ?_
  rw [Metric.isBounded_iff_subset_closedBall (1 / 2 : ℂ)]
  exact ⟨1 / 2, fun z hz => by simpa [Metric.mem_closedBall, dist_eq_norm] using le_of_eq hz⟩

private def laplaceBCF' : BoundedContinuousFunction ℝ ℂ :=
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

private theorem laplaceBCF'_mem (u : ℝ) : laplaceBCF' u ∈ laplaceCircle' := by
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

private theorem calculus_laplaceBCF'_eq_integral
    (D : RealSpectralCalculus H) (x : H) :
    D.calculus laplaceBCF' x =
      ∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) • D.unitary t x := by
  have hint_x (v : H) : IntegrableOn (fun t : ℝ => (Real.exp (-t) : ℂ) • D.unitary t v)
      (Ioi (0 : ℝ)) := by
    have h1 : IntegrableOn (fun t : ℝ => Real.exp (-t) * ‖v‖) (Ioi (0 : ℝ)) :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).congr_fun
        (fun t _ => by ring_nf) measurableSet_Ioi |>.mul_const ‖v‖
    refine h1.mono' (((Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp continuous_neg)).smul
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
    (isClosed_eq (D.calculus laplaceBCF').continuous hcont_rhs) x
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
  have hF_eq : ∫ t in Ioi (0 : ℝ), F t = laplaceBCF' * g := by
    ext u
    have hev := (BoundedContinuousFunction.evalCLM ℂ u).integral_comp_comm hF_int
    change (BoundedContinuousFunction.evalCLM ℂ u) (∫ t in Ioi (0 : ℝ), F t) =
      laplaceBCF' u * g u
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
  change D.calculus laplaceBCF' (D.calculus g k) = _
  have hlhs : D.calculus laplaceBCF' (D.calculus g k) = evalK (laplaceBCF' * g) := by
    change (D.calculus laplaceBCF' * D.calculus g) k = D.calculus (laplaceBCF' * g) k
    rw [map_mul]
  rw [hlhs, ← hF_eq, ← hcomm]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  change D.calculus ((Real.exp (-t) : ℂ) • (spectralCharacter t * g)) k =
    (Real.exp (-t) : ℂ) • D.unitary t (D.calculus g k)
  rw [map_smul, map_mul]
  rfl

private theorem realSpectralCalculus_eq_of_unitary_eq'
    (D₁ D₂ : RealSpectralCalculus H)
    (hU : ∀ t : ℝ, D₁.unitary t = D₂.unitary t) :
    ∀ f : BoundedContinuousFunction ℝ ℂ, D₁.calculus f = D₂.calculus f := by
  have hlap : D₁.calculus laplaceBCF' = D₂.calculus laplaceBCF' := by
    ext x
    rw [calculus_laplaceBCF'_eq_integral D₁ x, calculus_laplaceBCF'_eq_integral D₂ x]
    simp_rw [hU]
  have : CompactSpace laplaceCircle' := isCompact_iff_compactSpace.mp isCompact_laplaceCircle'
  let Φ₁ : C(laplaceCircle', ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) :=
    D₁.calculus.comp (pullbackBCF' laplaceBCF' laplaceBCF'_mem)
  let Φ₂ : C(laplaceCircle', ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) :=
    D₂.calculus.comp (pullbackBCF' laplaceBCF' laplaceBCF'_mem)
  have hΦ : Φ₁ = Φ₂ := by
    apply ContinuousMap.starAlgHom_ext_map_X
    · exact D₁.calculusCLM.continuous.comp (continuous_pullbackBCF' laplaceBCF' laplaceBCF'_mem)
    · exact D₂.calculusCLM.continuous.comp (continuous_pullbackBCF' laplaceBCF' laplaceBCF'_mem)
    · change D₁.calculus (pullbackBCF' laplaceBCF' laplaceBCF'_mem _) =
        D₂.calculus (pullbackBCF' laplaceBCF' laplaceBCF'_mem _)
      rw [pullbackBCF'_X, hlap]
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
    let φ : C(laplaceCircle', ℂ) := ⟨fun z => if z.val = 0 then 0 else g (-(z.val⁻¹).im), by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hz0 : z.val = 0
      · let δ : ℝ := (Real.sqrt (1 + R ^ 2))⁻¹
        have hδpos : 0 < δ := by positivity
        have hopen : IsOpen {w : laplaceCircle' | ‖w.val‖ < δ} :=
          isOpen_lt continuous_subtypeVal.norm continuous_const
        have hzmem : z ∈ {w : laplaceCircle' | ‖w.val‖ < δ} := by
          change ‖z.val‖ < δ; rw [hz0, norm_zero]; exact hδpos
        have hev : (fun w : laplaceCircle' =>
            if w.val = 0 then 0 else g (-(w.val⁻¹).im)) =ᶠ[𝓝 z] 0 := by
          filter_upwards [hopen.mem_nhds hzmem] with w hw
          change (if w.val = 0 then 0 else g (-(w.val⁻¹).im)) = 0
          split_ifs with hw0
          · rfl
          · apply hzero_of_gt
            have hcirc : ‖w.val - (1 / 2 : ℂ)‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
              rw [show ‖w.val - (1 / 2 : ℂ)‖ = 1 / 2 from w.property]
            have hre_eq : w.val.re = Complex.normSq w.val := by
              have h1 : ‖w.val - (1 / 2 : ℂ)‖ ^ 2 = Complex.normSq (w.val - (1 / 2 : ℂ)) :=
                (Complex.normSq_eq_norm_sq _).symm
              rw [h1, Complex.normSq_apply] at hcirc
              simp only [Complex.sub_re, Complex.sub_im, Complex.div_ofNat_re, Complex.one_re,
                Complex.div_ofNat_im, Complex.one_im] at hcirc
              rw [Complex.normSq_apply]
              nlinarith
            have hinv_re : (w.val⁻¹).re = 1 := by
              rw [Complex.inv_re, hre_eq, div_self (Complex.normSq_pos.mpr hw0).ne']
            have hnorm_sq : 1 + (w.val⁻¹).im ^ 2 = ‖w.val‖⁻¹ ^ 2 := by
              have h1 := Complex.normSq_eq_norm_sq w.val⁻¹
              rw [Complex.normSq_apply, hinv_re, norm_inv] at h1
              linarith
            have hlt_sq : ‖w.val‖ ^ 2 < (1 + R ^ 2)⁻¹ := by
              have h1 : ‖w.val‖ < δ := hw
              have h2 : ‖w.val‖ ^ 2 < δ ^ 2 :=
                sq_lt_sq' (by linarith [norm_nonneg w.val, hδpos]) h1
              have h3 : δ ^ 2 = (1 + R ^ 2)⁻¹ := by
                dsimp [δ]; rw [inv_pow, Real.sq_sqrt (by positivity)]
              rwa [h3] at h2
            have hgt_sq : 1 + R ^ 2 < ‖w.val‖⁻¹ ^ 2 := by
              rw [inv_pow]
              have h := (inv_lt_inv₀ (by positivity : 0 < (1 + R ^ 2)⁻¹)
                (sq_pos_of_pos (norm_pos_iff.mpr hw0))).mpr hlt_sq
              rwa [inv_inv] at h
            have him_sq : R ^ 2 < (-(w.val⁻¹).im) ^ 2 := by rw [neg_sq]; linarith
            nlinarith [sq_abs (-(w.val⁻¹).im), abs_nonneg (-(w.val⁻¹).im), hRpos]
        exact continuousAt_const.congr hev.symm
      · have hopen : IsOpen {w : laplaceCircle' | w.val ≠ 0} :=
          isOpen_ne.preimage continuous_subtypeVal
        have hev : (fun w : laplaceCircle' => if w.val = 0 then 0 else g (-(w.val⁻¹).im)) =ᶠ[𝓝 z]
            (fun w : laplaceCircle' => g (-(w.val⁻¹).im)) := by
          filter_upwards [hopen.mem_nhds hz0] with w hw
          exact ite_eq_right_iff.mpr (fun h => absurd h hw)
        have hca : ContinuousAt (fun w : laplaceCircle' => g (-(w.val⁻¹).im)) z :=
          g.continuous.continuousAt.comp
            (continuousAt_id.neg.comp
              (Complex.continuous_im.continuousAt.comp
                ((continuousAt_inv₀ hz0).comp continuous_subtypeVal.continuousAt)))
        exact hca.congr hev.symm⟩
    have hpb : pullbackBCF' laplaceBCF' laplaceBCF'_mem φ = g := by
      ext u
      change (if laplaceBCF' u = 0 then 0 else g (-((laplaceBCF' u)⁻¹).im)) = g u
      have hne : laplaceBCF' u ≠ 0 := by
        change (1 - Complex.I * (u : ℂ))⁻¹ ≠ 0
        refine inv_ne_zero fun h => ?_
        have hre := congrArg Complex.re h; simp at hre
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
      have hinv : (laplaceBCF' u)⁻¹ = 1 - Complex.I * (u : ℂ) := inv_inv _
      rw [hinv]
      simp
    have h1 := congrArg (fun F : C(laplaceCircle', ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) => F φ) hΦ
    change D₁.calculus (pullbackBCF' laplaceBCF' laplaceBCF'_mem φ) =
      D₂.calculus (pullbackBCF' laplaceBCF' laplaceBCF'_mem φ) at h1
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

private theorem halfGraph_eq_of_unitary_eq
    (D₁ D₂ : RealSpectralCalculus H)
    (hU : ∀ t : ℝ, D₁.unitary t = D₂.unitary t) :
    D₁.halfGraph = D₂.halfGraph := by
  have hcalc := realSpectralCalculus_eq_of_unitary_eq' D₁ D₂ hU
  ext ⟨u, v⟩
  simp only [RealSpectralCalculus.halfGraph, Set.mem_ofPred_eq, hcalc]

theorem standardModularData_J_eq (S₁ S₂ : StandardModularData H)
    (hM : S₁.M = S₂.M) (hxi : S₁.xi = S₂.xi) (x : H) :
    S₁.J x = S₂.J x := by
  have hU : ∀ t : ℝ, S₁.D.unitary t = S₂.D.unitary t :=
    standardModularData_unitary_eq S₁ S₂ hM hxi
  have hhg : S₁.D.halfGraph = S₂.D.halfGraph :=
    halfGraph_eq_of_unitary_eq S₁.D S₂.D hU
  refine S₁.cyclic.induction ?_ (isClosed_eq S₁.J.continuous S₂.J.continuous) x
  rintro _ ⟨a, ha, rfl⟩
  have ha_star : star a ∈ S₁.M := star_mem ha
  have h1 : ((star a) S₁.xi, S₁.J (a S₁.xi)) ∈ S₁.D.halfGraph := by
    simpa only [star_star] using S₁.core_halfGraph (star a) ha_star
  have ha2 : star a ∈ S₂.M := by rwa [← hM]
  have h2 : ((star a) S₁.xi, S₂.J (a S₁.xi)) ∈ S₁.D.halfGraph := by
    rw [hhg, hxi]
    simpa only [star_star] using S₂.core_halfGraph (star a) ha2
  exact tendsto_nhds_unique h1 h2

theorem eq_of_modular_invariant_of_cyclic (S : StandardModularData H)
    (N : VonNeumannAlgebra H) (hNM : N ≤ S.M)
    (hcyc : Dense {h : H | ∃ a : H →L[ℂ] H, a ∈ N ∧ a S.xi = h})
    (hinv : ∀ t : ℝ, ∀ a : H →L[ℂ] H, a ∈ N → S.sigma t a ∈ N) :
    N = S.M := by
  let dataN : CyclicSeparatingData H :=
    { M := N
      xi := S.xi
      norm_xi := S.norm_xi
      cyclic := hcyc
      separating := fun a ha h0 => S.separating a (hNM ha) h0 }
  let SN : StandardModularData H := dataN.toStandardModularData
  let G : StronglyContUnitaryGroup H := scaledModularGroup S 1
  have hfix : ∀ s : ℝ, (G.U s).toClm SN.xi = SN.xi := fun s => S.fixes_xi (-s / 1)
  have hpres : ∀ (s : ℝ) (a : H →L[ℂ] H), a ∈ SN.M →
      (G.U s).toClm * a * (G.U (-s)).toClm ∈ SN.M := fun s a ha => by
    change S.D.unitary (-s / 1) * a * S.D.unitary (-(-s) / 1) ∈ N
    rw [show -(-s) / 1 = -(-s / 1) by ring]
    exact hinv (-s / 1) a ha
  have hkms : SatisfiesKMSStrip SN.M SN.xi G.U 1 := by
    intro a b ha hb
    exact SatisfiesBoundedKMSStrip.toKMSStrip
      (standardModularData_satisfiesBoundedKMSStrip S one_pos) (hNM ha) (hNM hb)
  have hGeq := kms_flow_eq_modular SN G one_pos hfix hpres hkms
  have hUeq : ∀ t : ℝ, SN.D.unitary t = S.D.unitary t := fun t => by
    have ht := hGeq (-t)
    change S.D.unitary (-(-t) / 1) = SN.D.unitary (-(-t) / 1) at ht
    simpa using ht.symm
  have hhg : SN.D.halfGraph = S.D.halfGraph :=
    halfGraph_eq_of_unitary_eq SN.D S.D hUeq
  have hJeq : ∀ x : H, SN.J x = S.J x := by
    intro x
    refine hcyc.induction ?_ (isClosed_eq SN.J.continuous S.J.continuous) x
    rintro _ ⟨a, ha, rfl⟩
    have ha_star : star a ∈ N := star_mem ha
    have hSN_xi : SN.xi = S.xi := rfl
    have h1 : ((star a) S.xi, SN.J (a S.xi)) ∈ SN.D.halfGraph := by
      rw [← hSN_xi]
      simpa only [star_star] using SN.core_halfGraph (star a) ha_star
    have h2 : ((star a) S.xi, S.J (a S.xi)) ∈ SN.D.halfGraph := by
      rw [hhg]
      simpa only [star_star] using S.core_halfGraph (star a) (hNM ha_star)
    exact tendsto_nhds_unique h1 h2
  have hjConj : ∀ a : H →L[ℂ] H, SN.jConjugate a = S.jConjugate a := fun a => by
    ext x
    rw [SN.jConjugate_apply, S.jConjugate_apply, hJeq, hJeq]
  have hcomm_eq : (N.commutant : Set (H →L[ℂ] H)) = (S.M.commutant : Set (H →L[ℂ] H)) := by
    apply Set.Subset.antisymm
    · change (SN.M.commutant : Set (H →L[ℂ] H)) ⊆ (S.M.commutant : Set (H →L[ℂ] H))
      rw [← jConjugate_image_eq_commutant SN, ← jConjugate_image_eq_commutant S]
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨a, hNM ha, (hjConj a).symm⟩
    · intro T hT
      change T ∈ N.commutant
      rw [VonNeumannAlgebra.mem_commutant_iff]
      intro a ha
      exact (VonNeumannAlgebra.mem_commutant_iff.mp hT) a (hNM ha)
  have hset_eq : (N : Set (H →L[ℂ] H)) = (S.M : Set (H →L[ℂ] H)) := by
    have hcent_N : Set.centralizer (N.commutant : Set (H →L[ℂ] H)) = (N : Set (H →L[ℂ] H)) := by
      have hcomm_coe : (N.commutant : Set (H →L[ℂ] H)) = Set.centralizer (N : Set (H →L[ℂ] H)) := by
        ext T
        simp only [SetLike.mem_coe, VonNeumannAlgebra.mem_commutant_iff, Set.mem_centralizer_iff]
      rw [hcomm_coe]
      exact N.centralizer_centralizer
    have hcent_M : Set.centralizer (S.M.commutant : Set (H →L[ℂ] H)) =
        (S.M : Set (H →L[ℂ] H)) := by
      have hcomm_coe : (S.M.commutant : Set (H →L[ℂ] H)) =
          Set.centralizer (S.M : Set (H →L[ℂ] H)) := by
        ext T
        simp only [SetLike.mem_coe, VonNeumannAlgebra.mem_commutant_iff, Set.mem_centralizer_iff]
      rw [hcomm_coe]
      exact S.M.centralizer_centralizer
    rw [← hcent_N, hcomm_eq, hcent_M]
  exact SetLike.ext' hset_eq

theorem HalfSidedModularInclusion.not_pos_half_sided_of_isProper
    (I : HalfSidedModularInclusion H) (hprop : I.IsProper) :
    ¬ ∀ t : ℝ, 0 ≤ t → ∀ a : H →L[ℂ] H, a ∈ I.N → I.modM.sigma t a ∈ I.N := by
  intro hpos
  have hinv : ∀ t : ℝ, ∀ a : H →L[ℂ] H, a ∈ I.N → I.modM.sigma t a ∈ I.N := fun t a ha => by
    rcases le_total t 0 with ht | ht
    · exact I.half_sided_neg t ht a ha
    · exact hpos t ht a ha
  exact hprop (eq_of_modular_invariant_of_cyclic I.modM I.N I.subalgebra I.cyclic_N hinv)

theorem HalfSidedModularInclusion.eq_of_tracial (I : HalfSidedModularInclusion H)
    (htr : ∀ a b : H →L[ℂ] H, a ∈ I.M → b ∈ I.M →
      I.modM.state (a * b) = I.modM.state (b * a)) :
    I.N = I.M := by
  refine eq_of_modular_invariant_of_cyclic I.modM I.N I.subalgebra I.cyclic_N ?_
  intro t a ha
  have hcent : InStateCentralizer I.modM.M I.modM.xi a :=
    ⟨I.subalgebra ha, fun b hb => htr a b (I.subalgebra ha) hb⟩
  rw [modularFlow_fixes_op_of_inStateCentralizer I.modM hcent t]
  exact ha

end ModularUniquenessAndCollapse

section PositiveGeneratorAndConverse

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem unitaryGroup_toClm_mul_neg (G : StronglyContUnitaryGroup H) (s : ℝ) :
    (G.U s).toClm * (G.U (-s)).toClm = 1 := by
  change (G.U s).toClm.comp (G.U (-s)).toClm = ContinuousLinearMap.id ℂ H
  rw [← G.map_add, add_neg_cancel, G.map_zero]
  rfl

private theorem unitaryGroup_neg_mul_toClm (G : StronglyContUnitaryGroup H) (s : ℝ) :
    (G.U (-s)).toClm * (G.U s).toClm = 1 := by
  simpa only [neg_neg] using unitaryGroup_toClm_mul_neg G (-s)

private theorem unitaryGroup_toClm_star (G : StronglyContUnitaryGroup H) (s : ℝ) :
    star (G.U s).toClm = (G.U (-s)).toClm := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y => ?_).symm
  have h1 := (G.U s).inner_preserving ((G.U (-s)).toClm x) y
  have h2 : (G.U s).toClm ((G.U (-s)).toClm x) = x := by
    have := congrArg (fun T : H →L[ℂ] H => T x) (unitaryGroup_toClm_mul_neg G s)
    exact this
  rw [h2] at h1
  exact h1.symm

private theorem unitaryOpEquiv_apply (u : UnitaryOp H) (x : H) :
    unitaryOpEquiv u x = u.toClm x := rfl

private theorem unitaryOpEquiv_symm_group (G : StronglyContUnitaryGroup H) (s : ℝ) (x : H) :
    (unitaryOpEquiv (G.U s)).symm x = (G.U (-s)).toClm x := by
  apply (unitaryOpEquiv (G.U s)).injective
  rw [LinearIsometryEquiv.apply_symm_apply, unitaryOpEquiv_apply]
  exact (congrArg (fun T : H →L[ℂ] H => T x) (unitaryGroup_toClm_mul_neg G s)).symm

private theorem unitaryOpEquiv_conjStarAlgEquiv_group (G : StronglyContUnitaryGroup H)
    (s : ℝ) (a : H →L[ℂ] H) :
    (unitaryOpEquiv (G.U s)).conjStarAlgEquiv a =
      (G.U s).toClm * a * (G.U (-s)).toClm := by
  ext x
  change (unitaryOpEquiv (G.U s)) (a ((unitaryOpEquiv (G.U s)).symm x)) =
    (G.U s).toClm (a ((G.U (-s)).toClm x))
  rw [unitaryOpEquiv_apply, unitaryOpEquiv_symm_group]

private theorem unitaryOpEquiv_conjStarAlgEquiv_symm_group (G : StronglyContUnitaryGroup H)
    (s : ℝ) (a : H →L[ℂ] H) :
    (unitaryOpEquiv (G.U s)).conjStarAlgEquiv.symm a =
      (G.U (-s)).toClm * a * (G.U s).toClm := by
  ext x
  change (unitaryOpEquiv (G.U s)).symm (a ((unitaryOpEquiv (G.U s)) x)) =
    (G.U (-s)).toClm (a ((G.U s).toClm x))
  rw [unitaryOpEquiv_apply, unitaryOpEquiv_symm_group]

theorem generator_inner_nonneg_of_hasPositiveGenerator
    {G : StronglyContUnitaryGroup H} (hpos : HasPositiveGenerator G)
    (x : G.generator.domain) :
    0 ≤ (inner ℂ (x : H) (G.generator.toFun x)).re := by
  rcases hpos with ⟨E, hsupp, rfl⟩
  have hx_unb : (x : H) ∈ BorelPVM.unbDomainB E PhysProof.idℂ := by
    have hdom := (BorelPVM.generator_stoneGroupB_domain E (x : H)).mp x.property
    rw [BorelPVM.mem_unbDomainB]
    have hfun : (fun t : ℝ => ‖PhysProof.idℂ t‖ ^ 2) = fun t : ℝ => t ^ 2 := by
      funext t
      change ‖(t : ℂ)‖ ^ 2 = t ^ 2
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rwa [hfun]
  have hgen : (BorelPVM.stoneGroupB E).generator.toFun x =
      BorelPVM.unbOpB E PhysProof.idℂ PhysProof.idℂ_measurable (x : H) :=
    BorelPVM.generator_stoneGroupB_apply E x.property hx_unb
  rw [hgen, BorelPVM.inner_unbOpB_self E PhysProof.idℂ PhysProof.idℂ_measurable hx_unb]
  have hreal : (∫ t : ℝ, PhysProof.idℂ t ∂(BorelPVM.scalarPVMMeasureB E (x : H))).re =
      ∫ t : ℝ, t ∂(BorelPVM.scalarPVMMeasureB E (x : H)) := by
    change (∫ t : ℝ, (t : ℂ) ∂(BorelPVM.scalarPVMMeasureB E (x : H))).re = _
    rw [integral_complex_ofReal, Complex.ofReal_re]
  rw [hreal]
  exact integral_nonneg_of_ae (BorelPVM.ae_le_of_supportedOnIci hsupp (x : H))

theorem borchersTranslation_unique (I : HalfSidedModularInclusion H)
    {U₁ U₂ : StronglyContUnitaryGroup H}
    (h₁ : IsBorchersTranslation I U₁) (h₂ : IsBorchersTranslation I U₂) :
    U₁ = U₂ := by
  have hlt1 : ∀ s : ℝ, s < 1 → (U₁.U s).toClm = (U₂.U s).toClm := by
    intro s hs
    have hpos : 0 < 1 - s := by linarith
    let t : ℝ := Real.log (1 - s) / (2 * Real.pi)
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have harg : 1 - Real.exp (2 * Real.pi * t) = s := by
      dsimp only [t]
      rw [mul_div_cancel₀ _ h2pi, Real.exp_log hpos]
      ring
    have he1 := h₁.2.2.2.2.2.2.1 t
    have he2 := h₂.2.2.2.2.2.2.1 t
    rw [harg] at he1 he2
    exact he1.trans he2.symm
  have hall : ∀ s : ℝ, (U₁.U s).toClm = (U₂.U s).toClm := by
    intro s
    by_cases hs : s < 1
    · exact hlt1 s hs
    · have hneg : -s < 1 := by linarith
      have hns := hlt1 (-s) hneg
      calc (U₁.U s).toClm
          = star (U₁.U (-s)).toClm := by
            rw [unitaryGroup_toClm_star, neg_neg]
        _ = star (U₂.U (-s)).toClm := by rw [hns]
        _ = (U₂.U s).toClm := by
            rw [unitaryGroup_toClm_star, neg_neg]
  cases U₁ with | mk f₁ z₁ a₁ c₁ =>
  cases U₂ with | mk f₂ z₂ a₂ c₂ =>
  congr
  funext s
  exact UnitaryOp.ext' (hall s)

theorem borchersTranslation_nontrivial_of_isProper (I : HalfSidedModularInclusion H)
    (hprop : I.IsProper) {U : StronglyContUnitaryGroup H}
    (hU : IsBorchersTranslation I U) {s : ℝ} (hs : s ≠ 0) :
    (U.U s).toClm ≠ 1 := by
  intro h1
  have habs : (U.U |s|).toClm = 1 := by
    rcases lt_or_gt_of_ne hs with hlt | hgt
    · rw [abs_of_neg hlt]
      calc (U.U (-s)).toClm = (U.U (-s)).toClm * 1 := (mul_one _).symm
        _ = (U.U (-s)).toClm * (U.U s).toClm := by rw [h1]
        _ = 1 := unitaryGroup_neg_mul_toClm U s
    · rwa [abs_of_pos hgt]
  have habs_pos : 0 < |s| := abs_pos.mpr hs
  let t : ℝ := Real.log |s| / (2 * Real.pi)
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have harg : Real.exp (-2 * Real.pi * t) * |s| = 1 := by
    dsimp only [t]
    have hmul : -2 * Real.pi * (Real.log |s| / (2 * Real.pi)) = -Real.log |s| := by
      field_simp [h2pi]
    rw [hmul, Real.exp_neg, Real.exp_log habs_pos, inv_mul_cancel₀ habs_pos.ne']
  have hU1 : (U.U 1).toClm = 1 := by
    have hd := hU.2.2.1 t |s|
    rw [harg, habs, mul_one, I.modM.D.unitary_mul_neg] at hd
    exact hd.symm
  have hUm1 : (U.U (-1)).toClm = 1 := by
    calc (U.U (-1)).toClm = (U.U (-1)).toClm * 1 := (mul_one _).symm
      _ = (U.U (-1)).toClm * (U.U 1).toClm := by rw [hU1]
      _ = 1 := unitaryGroup_neg_mul_toClm U 1
  apply hprop
  ext a
  rw [hU.2.2.2.2.2.2.2.2.2.1 a, hU1, hUm1, one_mul, mul_one]

theorem halfSidedModularInclusion_of_borchersTranslation
    (S : CyclicSeparatingData H) (U : StronglyContUnitaryGroup H)
    (hfix : ∀ s : ℝ, (U.U s).toClm S.xi = S.xi)
    (hdil : ∀ t s : ℝ,
      S.toStandardModularData.D.unitary t * (U.U s).toClm *
          S.toStandardModularData.D.unitary (-t) =
        (U.U (Real.exp (-2 * Real.pi * t) * s)).toClm)
    (hcomp : ∀ s : ℝ, 0 ≤ s → ∀ a : H →L[ℂ] H, a ∈ S.M →
      (U.U s).toClm * a * (U.U (-s)).toClm ∈ S.M) :
    ∃ I : HalfSidedModularInclusion H,
      I.M = S.M ∧
      I.N = conjVonNeumannAlgebra (unitaryOpEquiv (U.U 1)) S.M ∧
      I.xi = S.xi := by
  let V : H ≃ₗᵢ[ℂ] H := unitaryOpEquiv (U.U 1)
  let N : VonNeumannAlgebra H := conjVonNeumannAlgebra V S.M
  have hsub : N ≤ S.M := by
    rintro a ⟨b, hb, rfl⟩
    rw [unitaryOpEquiv_conjStarAlgEquiv_group]
    exact hcomp 1 zero_le_one b hb
  have hcyc : Dense {h : H | ∃ a : H →L[ℂ] H, a ∈ N ∧ a S.xi = h} := by
    have hset : {h : H | ∃ a : H →L[ℂ] H, a ∈ N ∧ a S.xi = h} =
        V '' {h : H | ∃ b : H →L[ℂ] H, b ∈ S.M ∧ b S.xi = h} := by
      ext h
      constructor
      · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩
        refine ⟨b S.xi, ⟨b, hb, rfl⟩, ?_⟩
        change V (b S.xi) = V (b (V.symm S.xi))
        rw [unitaryOpEquiv_symm_group, hfix (-1)]
      · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
        refine ⟨V.conjStarAlgEquiv b, ⟨b, hb, rfl⟩, ?_⟩
        change V (b (V.symm S.xi)) = V (b S.xi)
        rw [unitaryOpEquiv_symm_group, hfix (-1)]
    rw [hset]
    exact V.surjective.denseRange.dense_image V.continuous S.cyclic
  refine ⟨{
    M := S.M
    N := N
    subalgebra := hsub
    xi := S.xi
    norm_xi := S.norm_xi
    cyclic_N := hcyc
    separating_M := S.separating
    half_sided_neg := ?_ }, rfl, rfl, rfl⟩
  intro t ht a ha
  let S_can : StandardModularData H :=
    ({ M := S.M
       xi := S.xi
       norm_xi := S.norm_xi
       cyclic := hcyc.mono (by rintro _ ⟨b, hb, rfl⟩; exact ⟨b, hsub hb, rfl⟩)
       separating := S.separating } : CyclicSeparatingData H).toStandardModularData
  have hUeq : ∀ r : ℝ, S_can.D.unitary r = S.toStandardModularData.D.unitary r :=
    standardModularData_unitary_eq S_can S.toStandardModularData rfl rfl
  have hsig : S_can.sigma t a = S.toStandardModularData.sigma t a := by
    change S_can.D.unitary t * a * S_can.D.unitary (-t) =
      S.toStandardModularData.D.unitary t * a * S.toStandardModularData.D.unitary (-t)
    rw [hUeq t, hUeq (-t)]
  change S_can.sigma t a ∈ N
  rw [hsig]
  rcases ha with ⟨b, hb, rfl⟩
  rw [unitaryOpEquiv_conjStarAlgEquiv_group]
  let D := S.toStandardModularData.D
  have h1 : S.toStandardModularData.sigma t ((U.U 1).toClm * b * (U.U (-1)).toClm) =
      (D.unitary t * (U.U 1).toClm * D.unitary (-t)) *
        (S.toStandardModularData.sigma t b) *
        (D.unitary t * (U.U (-1)).toClm * D.unitary (-t)) := by
    change D.unitary t * ((U.U 1).toClm * b * (U.U (-1)).toClm) * D.unitary (-t) =
      (D.unitary t * (U.U 1).toClm * D.unitary (-t)) *
        (D.unitary t * b * D.unitary (-t)) *
        (D.unitary t * (U.U (-1)).toClm * D.unitary (-t))
    simp only [mul_assoc]
    rw [← mul_assoc (D.unitary (-t)) (D.unitary t), D.unitary_neg_mul, one_mul,
      ← mul_assoc (D.unitary (-t)) (D.unitary t), D.unitary_neg_mul, one_mul]
  rw [h1, hdil t 1, hdil t (-1), mul_one, mul_neg_one]
  let r : ℝ := Real.exp (-2 * Real.pi * t) - 1
  have hr : 0 ≤ r := by
    have hnn : 0 ≤ -2 * Real.pi * t := by nlinarith [Real.pi_pos]
    dsimp only [r]
    linarith [Real.one_le_exp hnn]
  have hadd_pos : (U.U (Real.exp (-2 * Real.pi * t))).toClm =
      (U.U 1).toClm * (U.U r).toClm := by
    have hsum : Real.exp (-2 * Real.pi * t) = 1 + r := by dsimp only [r]; ring
    rw [hsum]
    exact U.map_add 1 r
  have hadd_neg : (U.U (-Real.exp (-2 * Real.pi * t))).toClm =
      (U.U (-r)).toClm * (U.U (-1)).toClm := by
    have hsum : -Real.exp (-2 * Real.pi * t) = -r + (-1) := by dsimp only [r]; ring
    rw [hsum]
    exact U.map_add (-r) (-1)
  rw [hadd_pos, hadd_neg]
  have hmid : (U.U r).toClm * S.toStandardModularData.sigma t b * (U.U (-r)).toClm ∈ S.M :=
    hcomp r hr _ (S.toStandardModularData.modular_covariance t b hb)
  refine ⟨(U.U r).toClm * S.toStandardModularData.sigma t b * (U.U (-r)).toClm, hmid, ?_⟩
  rw [unitaryOpEquiv_conjStarAlgEquiv_group]
  simp only [mul_assoc]

end PositiveGeneratorAndConverse

section FiniteDimAndDilationNoGo

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem modular_subalgebra_invariant_of_finiteDimensional
    (S : StandardModularData H) [FiniteDimensional ℂ S.M.toStarSubalgebra]
    (N : VonNeumannAlgebra H) (hNM : N ≤ S.M)
    (hneg : ∀ t : ℝ, t ≤ 0 → ∀ a : H →L[ℂ] H, a ∈ N → S.sigma t a ∈ N) :
    ∀ (t : ℝ) (a : H →L[ℂ] H), a ∈ N ↔ S.sigma t a ∈ N := by
  let incl : N.toStarSubalgebra →ₗ[ℂ] S.M.toStarSubalgebra :=
    { toFun := fun x => ⟨x.val, hNM x.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj_incl : Function.Injective incl := fun x y hxy =>
    Subtype.ext (congrArg (fun z : S.M.toStarSubalgebra => z.val) hxy)
  have : FiniteDimensional ℂ N.toStarSubalgebra :=
    FiniteDimensional.of_injective incl hinj_incl
  have hboth : ∀ (t : ℝ) (a : H →L[ℂ] H), a ∈ N → S.sigma t a ∈ N := by
    intro t a ha
    rcases le_total t 0 with ht | ht
    · exact hneg t ht a ha
    · have hnt : -t ≤ 0 := by linarith
      let Φ : N.toStarSubalgebra →ₗ[ℂ] N.toStarSubalgebra :=
        { toFun := fun x => ⟨S.sigma (-t) x.val, hneg (-t) hnt x.val x.property⟩
          map_add' := fun x y => Subtype.ext (by
            change S.D.unitary (-t) * (x.val + y.val) * S.D.unitary (-(-t)) =
              S.D.unitary (-t) * x.val * S.D.unitary (-(-t)) +
                S.D.unitary (-t) * y.val * S.D.unitary (-(-t))
            rw [mul_add, add_mul])
          map_smul' := fun c x => Subtype.ext (by
            change S.D.unitary (-t) * (c • x.val) * S.D.unitary (-(-t)) =
              c • (S.D.unitary (-t) * x.val * S.D.unitary (-(-t)))
            rw [mul_smul_comm, smul_mul_assoc]) }
      have hΦ_inj : Function.Injective Φ := by
        intro x y hxy
        have hval : S.sigma (-t) x.val = S.sigma (-t) y.val :=
          congrArg (fun z : N.toStarSubalgebra => z.val) hxy
        have hback := congrArg (S.sigma t) hval
        rw [← S.sigma_add_time, ← S.sigma_add_time, add_neg_cancel] at hback
        change S.D.unitary 0 * x.val * S.D.unitary (-0) =
          S.D.unitary 0 * y.val * S.D.unitary (-0) at hback
        rw [neg_zero, S.D.unitary_zero, one_mul, mul_one] at hback
        exact Subtype.ext hback
      have hΦ_surj : Function.Surjective Φ := LinearMap.surjective_of_injective hΦ_inj
      obtain ⟨b, hb⟩ := hΦ_surj ⟨a, ha⟩
      have hba : S.sigma (-t) b.val = a := congrArg (fun z : N.toStarSubalgebra => z.val) hb
      have hres : S.sigma t a = b.val := by
        rw [← hba, ← S.sigma_add_time, add_neg_cancel]
        change S.D.unitary 0 * b.val * S.D.unitary (-0) = b.val
        rw [neg_zero, S.D.unitary_zero, one_mul, mul_one]
      rw [hres]
      exact b.property
  intro t a
  refine ⟨hboth t a, fun hta => ?_⟩
  have hback := hboth (-t) (S.sigma t a) hta
  rw [← S.sigma_add_time, neg_add_cancel] at hback
  change S.D.unitary 0 * a * S.D.unitary (-0) ∈ N at hback
  rwa [neg_zero, S.D.unitary_zero, one_mul, mul_one] at hback

theorem HalfSidedModularInclusion.eq_of_finiteDimensional_algebra
    (I : HalfSidedModularInclusion H) [FiniteDimensional ℂ I.M.toStarSubalgebra] :
    FiniteDimensional ℂ H ∧ I.N = I.M := by
  have : FiniteDimensional ℂ I.modM.M.toStarSubalgebra :=
    ‹FiniteDimensional ℂ I.M.toStarSubalgebra›
  have hinv : ∀ t : ℝ, ∀ a : H →L[ℂ] H, a ∈ I.N → I.modM.sigma t a ∈ I.N := fun t a ha =>
    (modular_subalgebra_invariant_of_finiteDimensional I.modM I.N I.subalgebra
      I.half_sided_neg t a).mp ha
  have heq : I.N = I.M :=
    eq_of_modular_invariant_of_cyclic I.modM I.N I.subalgebra I.cyclic_N hinv
  let ev : I.M.toStarSubalgebra →ₗ[ℂ] H :=
    { toFun := fun a => a.val I.xi
      map_add' := fun a b => by change (a.val + b.val) I.xi = a.val I.xi + b.val I.xi; rfl
      map_smul' := fun c a => by change (c • a.val) I.xi = c • a.val I.xi; rfl }
  have hrange_eq : (LinearMap.range ev : Set H) =
      {h : H | ∃ a : H →L[ℂ] H, a ∈ I.M ∧ a I.xi = h} := by
    ext h
    simp [ev]
  have hclosed : IsClosed (LinearMap.range ev : Set H) :=
    Submodule.isClosed_of_finiteDimensional (LinearMap.range ev)
  have hdense : Dense (LinearMap.range ev : Set H) := by
    rw [hrange_eq]
    exact I.dataM.cyclic
  have hsurj : Function.Surjective ev := by
    intro h
    have hmem : h ∈ (LinearMap.range ev : Set H) := by
      rw [← hclosed.closure_eq]
      exact hdense h
    exact hmem
  exact ⟨FiniteDimensional.of_surjective ev hsurj, heq⟩

theorem HalfSidedModularInclusion.eq_of_finiteDimensional_hilbert
    [FiniteDimensional ℂ H] (I : HalfSidedModularInclusion H) :
    I.N = I.M := by
  let coeMap : I.M.toStarSubalgebra →ₗ[ℂ] (H →ₗ[ℂ] H) :=
    { toFun := fun a => a.val.toLinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective coeMap := fun a b hab =>
    Subtype.ext (ContinuousLinearMap.ext fun x => LinearMap.congr_fun hab x)
  have : FiniteDimensional ℂ I.M.toStarSubalgebra :=
    FiniteDimensional.of_injective coeMap hinj
  exact I.eq_of_finiteDimensional_algebra.2

theorem no_proper_halfSidedModularInclusion_of_matrix_starAlgEquiv
    {n : Type v} [Fintype n]
    (I : HalfSidedModularInclusion H)
    (π : I.M.toStarSubalgebra ≃⋆ₐ[ℂ] Matrix n n ℂ) :
    I.N = I.M := by
  have : FiniteDimensional ℂ I.M.toStarSubalgebra :=
    π.toLinearEquiv.symm.finiteDimensional
  exact I.eq_of_finiteDimensional_algebra.2

private theorem leftMulOp_mul_gen {n : Type u} [Fintype n]
    (A B : Matrix n n ℂ) :
    leftMulOp (A * B) = leftMulOp A * leftMulOp B := by
  ext v ⟨i, j⟩
  change ((A * B) * toMat v) i j = (A * (B * toMat v)) i j
  rw [Matrix.mul_assoc]

private theorem leftMulOp_add_gen {n : Type u} [Fintype n]
    (A B : Matrix n n ℂ) :
    leftMulOp (A + B) = leftMulOp A + leftMulOp B := by
  ext v ⟨i, j⟩
  change ((A + B) * toMat v) i j = (A * toMat v) i j + (B * toMat v) i j
  rw [Matrix.add_mul, Matrix.add_apply]

theorem no_proper_halfSidedModularInclusion_leftMulVN
    {n : Type u} [Fintype n] [DecidableEq n]
    (I : HalfSidedModularInclusion (HS n)) (hM : I.M = leftMulVN n) :
    I.N = I.M := by
  let π : I.M.toStarSubalgebra ≃⋆ₐ[ℂ] Matrix n n ℂ :=
    { toFun := fun T => toMat (T.val (ofMat 1))
      invFun := fun A => ⟨leftMulOp A, by rw [hM]; exact (mem_leftMulVN_iff _).mpr ⟨A, rfl⟩⟩
      left_inv := fun T => Subtype.ext (by
        change leftMulOp (toMat (T.val (ofMat 1))) = T.val
        have hT : T.val ∈ leftMulVN n := by rw [← hM]; exact T.property
        obtain ⟨A, hA⟩ := (mem_leftMulVN_iff T.val).mp hT
        rw [hA, leftMulOp_apply, toMat_ofMat, toMat_ofMat, Matrix.mul_one])
      right_inv := fun A => by
        change toMat (leftMulOp A (ofMat 1)) = A
        rw [leftMulOp_apply, toMat_ofMat, toMat_ofMat, Matrix.mul_one]
      map_mul' := fun T₁ T₂ => by
        have h1 : T₁.val ∈ leftMulVN n := by rw [← hM]; exact T₁.property
        have h2 : T₂.val ∈ leftMulVN n := by rw [← hM]; exact T₂.property
        obtain ⟨A₁, hA₁⟩ := (mem_leftMulVN_iff T₁.val).mp h1
        obtain ⟨A₂, hA₂⟩ := (mem_leftMulVN_iff T₂.val).mp h2
        change toMat ((T₁.val * T₂.val) (ofMat 1)) =
          toMat (T₁.val (ofMat 1)) * toMat (T₂.val (ofMat 1))
        rw [hA₁, hA₂, ← leftMulOp_mul_gen, leftMulOp_apply, leftMulOp_apply, leftMulOp_apply,
          toMat_ofMat, toMat_ofMat, toMat_ofMat, toMat_ofMat,
          Matrix.mul_one, Matrix.mul_one, Matrix.mul_one]
      map_add' := fun T₁ T₂ => by
        ext i j
        rfl
      map_smul' := fun c T => by
        ext i j
        rfl
      map_star' := fun T => by
        have hT : T.val ∈ leftMulVN n := by rw [← hM]; exact T.property
        obtain ⟨A, hA⟩ := (mem_leftMulVN_iff T.val).mp hT
        change toMat ((star T.val) (ofMat 1)) = (toMat (T.val (ofMat 1)))ᴴ
        rw [hA, leftMulOp_star, leftMulOp_apply, leftMulOp_apply,
          toMat_ofMat, toMat_ofMat, toMat_ofMat, Matrix.mul_one, Matrix.mul_one] }
  exact no_proper_halfSidedModularInclusion_of_matrix_starAlgEquiv I π

private theorem tendsto_exp_neg_two_pi_mul (s : ℝ) :
    Tendsto (fun t : ℝ => Real.exp (-2 * Real.pi * t) * s) atTop (𝓝 0) := by
  have hlin : Tendsto (fun t : ℝ => -2 * Real.pi * t) atTop atBot :=
    (tendsto_id.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos] : -2 * Real.pi < 0))
  have hexp : Tendsto (fun t : ℝ => Real.exp (-2 * Real.pi * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlin
  simpa only [zero_mul] using hexp.mul_const s

theorem borchers_dilation_fixes_eigenvector
    (V U : StronglyContUnitaryGroup H)
    (hdil : ∀ t s : ℝ,
      (V.U t).toClm * (U.U s).toClm * (V.U (-t)).toClm =
        (U.U (Real.exp (-2 * Real.pi * t) * s)).toClm)
    {v : H} {α : ℝ}
    (heig : ∀ t : ℝ, (V.U t).toClm v = Complex.exp (Complex.I * (t : ℂ) * (α : ℂ)) • v) :
    ∀ s : ℝ, (U.U s).toClm v = v := by
  intro s
  have hconst : ∀ t : ℝ,
      inner ℂ v ((U.U (Real.exp (-2 * Real.pi * t) * s)).toClm v) =
        inner ℂ v ((U.U s).toClm v) := by
    intro t
    rw [← hdil t s]
    change inner ℂ v ((V.U t).toClm ((U.U s).toClm ((V.U (-t)).toClm v))) = _
    have hVstar : inner ℂ v ((V.U t).toClm ((U.U s).toClm ((V.U (-t)).toClm v))) =
        inner ℂ ((V.U (-t)).toClm v) ((U.U s).toClm ((V.U (-t)).toClm v)) := by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        unitaryGroup_toClm_star]
    rw [hVstar, heig (-t), map_smul, inner_smul_left, inner_smul_right, ← mul_assoc]
    have hunit : starRingEnd ℂ (Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * (α : ℂ))) *
        Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * (α : ℂ)) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      have harg : starRingEnd ℂ (Complex.I * ((-t : ℝ) : ℂ) * (α : ℂ)) +
          Complex.I * ((-t : ℝ) : ℂ) * (α : ℂ) = 0 := by
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
        ring
      rw [harg, Complex.exp_zero]
    rw [hunit, one_mul]
  have hlim : Tendsto (fun t : ℝ =>
      inner ℂ v ((U.U (Real.exp (-2 * Real.pi * t) * s)).toClm v)) atTop (𝓝 (inner ℂ v v)) := by
    have hU0 : (U.U 0).toClm v = v := by rw [U.map_zero]; rfl
    have hcomp := (U.strong_continuity v).continuousAt.tendsto.comp
      (tendsto_exp_neg_two_pi_mul s)
    rw [hU0] at hcomp
    exact tendsto_const_nhds.inner hcomp
  have hinner : inner ℂ v ((U.U s).toClm v) = inner ℂ v v := by
    have hlim' : Tendsto (fun _ : ℝ => inner ℂ v ((U.U s).toClm v)) atTop (𝓝 (inner ℂ v v)) := by
      simpa only [hconst] using hlim
    exact tendsto_nhds_unique tendsto_const_nhds hlim'
  have hdiff_sq : ‖(U.U s).toClm v - v‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ), (U.U s).norm_apply, inner_re_symm, hinner]
    change ‖v‖ ^ 2 - 2 * RCLike.re (inner ℂ v v) + ‖v‖ ^ 2 = 0
    rw [← norm_sq_eq_re_inner]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))

theorem borchers_dilation_trivial_of_dense_eigenvectors
    (V U : StronglyContUnitaryGroup H)
    (hdil : ∀ t s : ℝ,
      (V.U t).toClm * (U.U s).toClm * (V.U (-t)).toClm =
        (U.U (Real.exp (-2 * Real.pi * t) * s)).toClm)
    (hdense : Dense ((Submodule.span ℂ
      {v : H | ∃ α : ℝ, ∀ t : ℝ,
        (V.U t).toClm v = Complex.exp (Complex.I * (t : ℂ) * (α : ℂ)) • v} :
      Submodule ℂ H) : Set H)) :
    ∀ s : ℝ, U.U s = UnitaryOp.one := by
  intro s
  apply UnitaryOp.ext'
  ext x
  change (U.U s).toClm x = x
  have hclosed : IsClosed {v : H | (U.U s).toClm v = v} :=
    isClosed_eq (U.U s).toClm.continuous continuous_id
  refine hdense.induction ?_ hclosed x
  intro y hy
  let K : Submodule ℂ H := LinearMap.ker ((U.U s).toClm - ContinuousLinearMap.id ℂ H).toLinearMap
  have hsub : Submodule.span ℂ
      {v : H | ∃ α : ℝ, ∀ t : ℝ,
        (V.U t).toClm v = Complex.exp (Complex.I * (t : ℂ) * (α : ℂ)) • v} ≤ K := by
    rw [Submodule.span_le]
    rintro v ⟨α, hv⟩
    change (U.U s).toClm v - v = 0
    exact sub_eq_zero.mpr (borchers_dilation_fixes_eigenvector V U hdil hv s)
  exact sub_eq_zero.mp (hsub hy)

private theorem opNorm_unitary_conj (V : StronglyContUnitaryGroup H) (t : ℝ) (T : H →L[ℂ] H) :
    ‖(V.U t).toClm * T * (V.U (-t)).toClm‖ = ‖T‖ := by
  have hle : ∀ (r : ℝ) (A : H →L[ℂ] H), ‖(V.U r).toClm * A * (V.U (-r)).toClm‖ ≤ ‖A‖ := by
    intro r A
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x => ?_
    change ‖(V.U r).toClm (A ((V.U (-r)).toClm x))‖ ≤ ‖A‖ * ‖x‖
    rw [(V.U r).norm_apply]
    simpa only [(V.U (-r)).norm_apply] using A.le_opNorm ((V.U (-r)).toClm x)
  apply le_antisymm (hle t T)
  have hback : (V.U (-t)).toClm * ((V.U t).toClm * T * (V.U (-t)).toClm) *
      (V.U (-(-t))).toClm = T := by
    rw [neg_neg]
    simp only [mul_assoc]
    rw [← mul_assoc (V.U (-t)).toClm (V.U t).toClm, unitaryGroup_neg_mul_toClm, one_mul,
      mul_one]
  simpa only [hback] using hle (-t) ((V.U t).toClm * T * (V.U (-t)).toClm)

theorem borchers_dilation_trivial_of_normContinuous
    (V U : StronglyContUnitaryGroup H)
    (hdil : ∀ t s : ℝ,
      (V.U t).toClm * (U.U s).toClm * (V.U (-t)).toClm =
        (U.U (Real.exp (-2 * Real.pi * t) * s)).toClm)
    (hnorm : Continuous (fun s : ℝ => (U.U s).toClm)) :
    ∀ s : ℝ, U.U s = UnitaryOp.one := by
  intro s
  have hconst : ∀ t : ℝ, ‖(U.U (Real.exp (-2 * Real.pi * t) * s)).toClm - 1‖ =
      ‖(U.U s).toClm - 1‖ := by
    intro t
    have hconj : (V.U t).toClm * ((U.U s).toClm - 1) * (V.U (-t)).toClm =
        (U.U (Real.exp (-2 * Real.pi * t) * s)).toClm - 1 := by
      rw [mul_sub, mul_one, sub_mul, unitaryGroup_toClm_mul_neg, hdil t s]
    rw [← hconj, opNorm_unitary_conj]
  have hlim : Tendsto (fun t : ℝ => ‖(U.U (Real.exp (-2 * Real.pi * t) * s)).toClm - 1‖)
      atTop (𝓝 0) := by
    have hU0 : (U.U 0).toClm - 1 = 0 := by rw [U.map_zero]; exact sub_self 1
    have hsub_cont : Continuous (fun r : ℝ => (U.U r).toClm - 1) :=
      hnorm.sub (continuous_const (y := (1 : H →L[ℂ] H)))
    have hc : Tendsto (fun t : ℝ => (U.U (Real.exp (-2 * Real.pi * t) * s)).toClm - 1)
        atTop (𝓝 0) := by
      have h := hsub_cont.continuousAt.tendsto.comp (tendsto_exp_neg_two_pi_mul s)
      rw [hU0] at h
      exact h
    simpa only [norm_zero] using hc.norm
  have hzero : ‖(U.U s).toClm - 1‖ = 0 := by
    have hlim' : Tendsto (fun _ : ℝ => ‖(U.U s).toClm - 1‖) atTop (𝓝 0) := by
      simpa only [hconst] using hlim
    exact tendsto_nhds_unique tendsto_const_nhds hlim'
  exact UnitaryOp.ext' (sub_eq_zero.mp (norm_eq_zero.mp hzero))

private theorem continuous_finset_sum_real {ι : Type*}
    (s : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : ℝ => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  | insert a t ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a t)
    have hft : Continuous (fun x : ℝ => ∑ i ∈ t, f i x) :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x : ℝ => ∑ i ∈ insert a t, f i x) =
        fun x : ℝ => f a x + ∑ i ∈ t, f i x := by
      funext x
      exact Finset.sum_insert ha
    rw [heq]
    exact hfa.add hft

theorem borchers_dilation_trivial_of_finiteDimensional
    [FiniteDimensional ℂ H]
    (V U : StronglyContUnitaryGroup H)
    (hdil : ∀ t s : ℝ,
      (V.U t).toClm * (U.U s).toClm * (V.U (-t)).toClm =
        (U.U (Real.exp (-2 * Real.pi * t) * s)).toClm) :
    ∀ s : ℝ, U.U s = UnitaryOp.one := by
  apply borchers_dilation_trivial_of_normContinuous V U hdil
  let b := stdOrthonormalBasis ℂ H
  rw [continuous_iff_continuousAt]
  intro s₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hsum_cont : Continuous (fun s : ℝ =>
      ∑ i : Fin (Module.finrank ℂ H), ‖(U.U s).toClm (b i) - (U.U s₀).toClm (b i)‖) :=
    continuous_finset_sum_real Finset.univ _ fun i _ =>
      ((U.strong_continuity (b i)).sub continuous_const).norm
  have hsum_tend : Tendsto (fun s : ℝ =>
      ∑ i : Fin (Module.finrank ℂ H), ‖(U.U s).toClm (b i) - (U.U s₀).toClm (b i)‖)
      (𝓝 s₀) (𝓝 0) := by
    have h := (hsum_cont.continuousAt (x := s₀)).tendsto
    simpa only [sub_self, norm_zero, Finset.sum_const_zero] using h
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.mp hsum_tend ε hε
  refine ⟨δ, hδ, fun s hs => ?_⟩
  rw [dist_eq_norm]
  have hbound : ‖(U.U s).toClm - (U.U s₀).toClm‖ ≤
      ∑ i : Fin (Module.finrank ℂ H), ‖(U.U s).toClm (b i) - (U.U s₀).toClm (b i)‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _
      (Finset.sum_nonneg fun i _ => norm_nonneg _) fun x => ?_
    have hrepr : x = ∑ i : Fin (Module.finrank ℂ H), inner ℂ (b i) x • b i :=
      (b.sum_repr' x).symm
    conv_lhs => rw [hrepr]
    rw [map_sum]
    calc ‖∑ i : Fin (Module.finrank ℂ H),
            ((U.U s).toClm - (U.U s₀).toClm) (inner ℂ (b i) x • b i)‖
        ≤ ∑ i : Fin (Module.finrank ℂ H),
            ‖((U.U s).toClm - (U.U s₀).toClm) (inner ℂ (b i) x • b i)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i : Fin (Module.finrank ℂ H),
            ‖(U.U s).toClm (b i) - (U.U s₀).toClm (b i)‖ * ‖x‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [map_smul, norm_smul]
          have hin : ‖inner ℂ (b i) x‖ ≤ ‖x‖ := by
            have h1 := norm_inner_le_norm (𝕜 := ℂ) (b i) x
            rwa [b.orthonormal.1 i, one_mul] at h1
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hin (norm_nonneg _)
      _ = (∑ i : Fin (Module.finrank ℂ H),
            ‖(U.U s).toClm (b i) - (U.U s₀).toClm (b i)‖) * ‖x‖ :=
          (Finset.sum_mul _ _ _).symm
  have hlt : ∑ i : Fin (Module.finrank ℂ H), ‖(U.U s).toClm (b i) - (U.U s₀).toClm (b i)‖ < ε := by
    have h := hball hs
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)] at h
    exact h
  exact hbound.trans_lt hlt

theorem borchers_dilation_trivial_of_tracial
    (S : StandardModularData H)
    (htr : ∀ a b : H →L[ℂ] H, a ∈ S.M → b ∈ S.M → S.state (a * b) = S.state (b * a))
    (U : StronglyContUnitaryGroup H)
    (hdil : ∀ t s : ℝ,
      S.D.unitary t * (U.U s).toClm * S.D.unitary (-t) =
        (U.U (Real.exp (-2 * Real.pi * t) * s)).toClm) :
    ∀ s : ℝ, U.U s = UnitaryOp.one := by
  have htriv_mod : ∀ t : ℝ, S.D.unitary t = 1 := by
    intro t
    ext x
    refine S.cyclic.induction ?_ (isClosed_eq (S.D.unitary t).continuous continuous_id) x
    rintro _ ⟨a, ha, rfl⟩
    exact modularFlow_fixes_vector_of_inStateCentralizer S ⟨ha, fun b hb => htr a b ha hb⟩ t
  intro s
  apply UnitaryOp.ext'
  ext x
  change (U.U s).toClm x = x
  have hconst : ∀ t : ℝ, (U.U (Real.exp (-2 * Real.pi * t) * s)).toClm x = (U.U s).toClm x := by
    intro t
    have h := congrArg (fun T : H →L[ℂ] H => T x) (hdil t s)
    rw [htriv_mod t, htriv_mod (-t), one_mul, mul_one] at h
    exact h.symm
  have hlim : Tendsto (fun t : ℝ => (U.U (Real.exp (-2 * Real.pi * t) * s)).toClm x)
      atTop (𝓝 x) := by
    have hU0 : (U.U 0).toClm x = x := by rw [U.map_zero]; rfl
    have hc := (U.strong_continuity x).continuousAt.tendsto.comp
      (tendsto_exp_neg_two_pi_mul s)
    rwa [hU0] at hc
  have hlim' : Tendsto (fun _ : ℝ => (U.U s).toClm x) atTop (𝓝 x) := by
    simpa only [hconst] using hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim'

private theorem leftMulOp_mul_eq' (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    leftMulOp (A * B) = leftMulOp A * leftMulOp B :=
  leftMulOp_mul_gen A B

private theorem leftMulOp_add_eq' (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    leftMulOp (A + B) = leftMulOp A + leftMulOp B :=
  leftMulOp_add_gen A B

def diagLeftMulVN : VonNeumannAlgebra (HS (Fin 2)) where
  carrier := {T | ∃ d : Fin 2 → ℂ, T = leftMulOp (Matrix.diagonal d)}
  mul_mem' := by
    rintro _ _ ⟨d₁, rfl⟩ ⟨d₂, rfl⟩
    refine ⟨fun i => d₁ i * d₂ i, ?_⟩
    rw [← leftMulOp_mul_eq', Matrix.diagonal_mul_diagonal]
  one_mem' := by
    refine ⟨fun _ => 1, ?_⟩
    ext v ⟨i, j⟩
    change v (i, j) = (Matrix.diagonal (fun _ : Fin 2 => (1 : ℂ)) * toMat v) i j
    rw [Matrix.diagonal_one, Matrix.one_mul]
    rfl
  add_mem' := by
    rintro _ _ ⟨d₁, rfl⟩ ⟨d₂, rfl⟩
    refine ⟨fun i => d₁ i + d₂ i, ?_⟩
    rw [← leftMulOp_add_eq', Matrix.diagonal_add]
  zero_mem' := by
    refine ⟨fun _ => 0, ?_⟩
    ext v ⟨i, j⟩
    change (0 : ℂ) = (Matrix.diagonal (fun _ : Fin 2 => (0 : ℂ)) * toMat v) i j
    rw [Matrix.diagonal_zero, Matrix.zero_mul]
    rfl
  algebraMap_mem' c := by
    refine ⟨fun _ => c, ?_⟩
    ext v ⟨i, j⟩
    change c * v (i, j) = (Matrix.diagonal (fun _ : Fin 2 => c) * toMat v) i j
    rw [Matrix.diagonal_mul]
    rfl
  star_mem' := by
    rintro _ ⟨d, rfl⟩
    refine ⟨fun i => star (d i), ?_⟩
    rw [leftMulOp_star, Matrix.diagonal_conjTranspose]
    rfl
  centralizer_centralizer' := by
    apply Set.Subset.antisymm
    · intro T hT
      have hcommR : ∀ B : Matrix (Fin 2) (Fin 2) ℂ, rightMulOp B * T = T * rightMulOp B := by
        intro B
        have hB : rightMulOp B ∈
            Set.centralizer {S : HS (Fin 2) →L[ℂ] HS (Fin 2) |
              ∃ d : Fin 2 → ℂ, S = leftMulOp (Matrix.diagonal d)} := by
          rintro _ ⟨d, rfl⟩
          exact leftMulOp_comm_rightMulOp (Matrix.diagonal d) B
        exact hT (rightMulOp B) hB
      have hmemL : T ∈ leftMulVN (Fin 2) := by
        rintro _ ⟨B, rfl⟩
        exact hcommR B
      obtain ⟨A, rfl⟩ := (mem_leftMulVN_iff T).mp hmemL
      let E0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
      have hE0 : leftMulOp E0 ∈
          Set.centralizer {S : HS (Fin 2) →L[ℂ] HS (Fin 2) |
            ∃ d : Fin 2 → ℂ, S = leftMulOp (Matrix.diagonal d)} := by
        rintro _ ⟨d, rfl⟩
        rw [← leftMulOp_mul_eq', ← leftMulOp_mul_eq',
          Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        congr 2
        funext i
        exact mul_comm _ _
      have hcommE0 : leftMulOp A * leftMulOp E0 = leftMulOp E0 * leftMulOp A :=
        (hT (leftMulOp E0) hE0).symm
      have hAE0 : A * E0 = E0 * A := by
        have h1 := congrArg (fun L : HS (Fin 2) →L[ℂ] HS (Fin 2) => toMat (L (ofMat 1))) hcommE0
        rw [← leftMulOp_mul_eq', ← leftMulOp_mul_eq', leftMulOp_apply, leftMulOp_apply,
          toMat_ofMat, toMat_ofMat, toMat_ofMat, Matrix.mul_one, Matrix.mul_one] at h1
        exact h1
      refine ⟨fun i => A i i, ?_⟩
      congr 1
      ext i j
      have h01 : A 0 1 = 0 := by
        have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hAE0
        simpa [E0, Matrix.mul_diagonal, Matrix.diagonal_mul] using h.symm
      have h10 : A 1 0 = 0 := by
        have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hAE0
        simpa [E0, Matrix.mul_diagonal, Matrix.diagonal_mul] using h
      fin_cases i <;> fin_cases j <;> simp [h01, h10]
    · exact Set.subset_centralizer_centralizer

theorem twoLevel_proper_subalgebra_modular_invariant_witness :
    diagLeftMulVN ≤ twoLevelModularData.M ∧
    diagLeftMulVN ≠ twoLevelModularData.M ∧
    (∀ (t : ℝ) (a : HS (Fin 2) →L[ℂ] HS (Fin 2)),
      a ∈ diagLeftMulVN ↔ twoLevelModularData.sigma t a ∈ diagLeftMulVN) ∧
    ¬ Dense {h : HS (Fin 2) |
      ∃ a : HS (Fin 2) →L[ℂ] HS (Fin 2), a ∈ diagLeftMulVN ∧ a twoLevelModularData.xi = h} := by
  have hle : diagLeftMulVN ≤ twoLevelModularData.M := by
    rintro _ ⟨d, rfl⟩
    exact (mem_leftMulVN_iff _).mpr ⟨Matrix.diagonal d, rfl⟩
  have hne : diagLeftMulVN ≠ twoLevelModularData.M := by
    intro heq
    have hmem : leftMulOp (Matrix.single (0 : Fin 2) 1 (1 : ℂ)) ∈ diagLeftMulVN := by
      rw [heq]
      exact (mem_leftMulVN_iff _).mpr ⟨_, rfl⟩
    rcases hmem with ⟨d, hd⟩
    have h1 := congrArg (fun T : HS (Fin 2) →L[ℂ] HS (Fin 2) => T (ofMat 1) (0, 1)) hd
    change ((Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)) *
        (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 1 =
      (Matrix.diagonal d * (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 1 at h1
    rw [Matrix.mul_one, Matrix.mul_one] at h1
    simp at h1
  have hsig_diag : ∀ (t : ℝ) (d : Fin 2 → ℂ),
      twoLevelModularData.sigma t (leftMulOp (Matrix.diagonal d)) =
        leftMulOp (Matrix.diagonal d) := by
    intro t d
    change (finiteModularData (n := Fin 2) ![1 / 4, 3 / 4] _ _).sigma t
        (leftMulOp (Matrix.diagonal d)) = _
    rw [finiteModularData_sigma]
    congr 1
    ext i j
    change Complex.exp (((t * (Real.log ((![1 / 4, 3 / 4] : Fin 2 → ℝ) i) -
        Real.log ((![1 / 4, 3 / 4] : Fin 2 → ℝ) j)) : ℝ) : ℂ) * Complex.I) *
        Matrix.diagonal d i j = Matrix.diagonal d i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hinv : ∀ (t : ℝ) (a : HS (Fin 2) →L[ℂ] HS (Fin 2)),
      a ∈ diagLeftMulVN ↔ twoLevelModularData.sigma t a ∈ diagLeftMulVN := by
    intro t a
    constructor
    · rintro ⟨d, rfl⟩
      rw [hsig_diag t d]
      exact ⟨d, rfl⟩
    · rintro ⟨d, hd⟩
      have hback := congrArg (twoLevelModularData.sigma (-t)) hd
      rw [← twoLevelModularData.sigma_add_time, neg_add_cancel, hsig_diag (-t) d] at hback
      change twoLevelModularData.D.unitary 0 * a * twoLevelModularData.D.unitary (-0) =
        leftMulOp (Matrix.diagonal d) at hback
      rw [neg_zero, twoLevelModularData.D.unitary_zero, one_mul, mul_one] at hback
      exact ⟨d, hback⟩
  have hnotdense : ¬ Dense {h : HS (Fin 2) |
      ∃ a : HS (Fin 2) →L[ℂ] HS (Fin 2), a ∈ diagLeftMulVN ∧ a twoLevelModularData.xi = h} := by
    intro hdense
    let K : Set (HS (Fin 2)) := {h : HS (Fin 2) | h (0, 1) = 0}
    have hKclosed : IsClosed K :=
      isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 2 × Fin 2 => ℂ) (0, 1)) continuous_const
    have hsub : {h : HS (Fin 2) |
        ∃ a : HS (Fin 2) →L[ℂ] HS (Fin 2), a ∈ diagLeftMulVN ∧ a twoLevelModularData.xi = h} ⊆
        K := by
      rintro _ ⟨_, ⟨d, rfl⟩, rfl⟩
      change (Matrix.diagonal d * diagRpow ![1 / 4, 3 / 4] (1 / 2)) 0 1 = 0
      simp [diagRpow]
    have hmem : ofMat (Matrix.single (0 : Fin 2) 1 (1 : ℂ)) ∈ K :=
      closure_minimal hsub hKclosed (hdense _)
    change (Matrix.single (0 : Fin 2) 1 (1 : ℂ)) 0 1 = 0 at hmem
    simp at hmem
  exact ⟨hle, hne, hinv, hnotdense⟩

end FiniteDimAndDilationNoGo

section FreeScalarWedgeExample

def nullRightShift (a : ℝ) : MinkowskiSpace := ![a, a, 0, 0]

def wedgeNullShiftVN (m : ℝ) (hm : 0 < m) (a : ℝ) :
    VonNeumannAlgebra (ScalarFockSpace m hm) :=
  shiftedWedgeVN m hm (nullRightShift a)

private def poincTrans (v : MinkowskiSpace) : PoincareCover := (v, 1)

private def poincBoost (s : ℝ) : PoincareCover := (0, xBoost s)

private theorem poincare_nullShift_mul (a s t : ℝ) :
    poincTrans (nullRightShift (a * s)) * poincTrans (nullRightShift (a * t)) =
      poincTrans (nullRightShift (a * (s + t))) := by
  apply Prod.ext
  · change nullRightShift (a * s) +
      lorentzAction (sl2c_to_lorentz (1 : SL2C)) (nullRightShift (a * t)) =
      nullRightShift (a * (s + t))
    rw [map_one]
    change nullRightShift (a * s) + (1 : Matrix (Fin 4) (Fin 4) ℝ).mulVec
      (nullRightShift (a * t)) = nullRightShift (a * (s + t))
    rw [Matrix.one_mulVec]
    ext i
    fin_cases i <;> simp [nullRightShift] <;> ring
  · exact mul_one (1 : SL2C)

private theorem poincare_nullShift_zero (a : ℝ) :
    poincTrans (nullRightShift (a * 0)) = 1 := by
  apply Prod.ext
  · change nullRightShift (a * 0) = 0
    ext i
    fin_cases i <;> simp [nullRightShift]
  · rfl

private def poincare_nullShift_unitaryOp (m : ℝ) (hm : 0 < m) (a s : ℝ) :
    UnitaryOp (ScalarFockSpace m hm) where
  toClm := poincare m hm (poincTrans (nullRightShift (a * s)))
  inner_preserving x y :=
    (poincareFockEquiv m hm (poincTrans (nullRightShift (a * s)))).inner_map_map x y
  surjective :=
    (poincareFockEquiv m hm (poincTrans (nullRightShift (a * s)))).surjective

def wedgeNullTranslationGroup (m : ℝ) (hm : 0 < m) (a : ℝ) :
    StronglyContUnitaryGroup (ScalarFockSpace m hm) where
  U s := poincare_nullShift_unitaryOp m hm a s
  map_zero := by
    apply UnitaryOp.ext'
    change poincare m hm (poincTrans (nullRightShift (a * 0))) =
      ContinuousLinearMap.id ℂ (ScalarFockSpace m hm)
    rw [poincare_nullShift_zero, poincare_one]
  map_add s t := by
    change poincare m hm (poincTrans (nullRightShift (a * (s + t)))) =
      (poincare m hm (poincTrans (nullRightShift (a * s)))).comp
        (poincare m hm (poincTrans (nullRightShift (a * t))))
    rw [← poincare_nullShift_mul, poincare_mul]
  strong_continuity x := by
    change Continuous (fun s : ℝ => poincare m hm (poincTrans (nullRightShift (a * s))) x)
    have hvec : Continuous (fun s : ℝ => nullRightShift (a * s)) := by
      apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_const.mul continuous_id
      · exact continuous_const.mul continuous_id
      · exact continuous_const
      · exact continuous_const
    exact (continuous_poincare m hm x).comp (hvec.prodMk continuous_const)

private theorem boostX_nullRightShift (s a : ℝ) :
    boostX s (nullRightShift a) = nullRightShift (Real.exp s * a) := by
  ext i
  fin_cases i <;> simp [boostX, nullRightShift, Real.cosh_eq, Real.sinh_eq] <;> ring

private theorem poincare_xBoost_conj_nullShift (s a : ℝ) :
    poincBoost s * poincTrans (nullRightShift a) =
      poincTrans (nullRightShift (Real.exp s * a)) * poincBoost s := by
  apply Prod.ext
  · change (0 : MinkowskiSpace) +
        lorentzAction (sl2c_to_lorentz (xBoost s)) (nullRightShift a) =
      nullRightShift (Real.exp s * a) +
        lorentzAction (sl2c_to_lorentz (1 : SL2C)) 0
    rw [zero_add, lorentzAction_xBoost, boostX_nullRightShift]
    change nullRightShift (Real.exp s * a) =
      nullRightShift (Real.exp s * a) + (sl2c_to_lorentz (1 : SL2C)).val.mulVec 0
    rw [Matrix.mulVec_zero, add_zero]
  · change xBoost s * 1 = 1 * xBoost s
    simp

private theorem shiftedWedgeVN_vacuum_cyclic' (m : ℝ) (hm : 0 < m) (v : MinkowskiSpace) :
    Dense {h : ScalarFockSpace m hm |
      ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ shiftedWedgeVN m hm v ∧ a (vacuum (OneParticleSpace m hm)) = h} := by
  let V := poincareFockEquiv m hm (poincTrans v)
  let vac : ScalarFockSpace m hm := vacuum (OneParticleSpace m hm)
  have hvac : V vac = vac := secondQuantization_vacuum _ _
  have hvac_symm : V.symm vac = vac := by
    apply V.injective
    rw [V.apply_symm_apply, hvac]
  have hset : {h : ScalarFockSpace m hm |
      ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ shiftedWedgeVN m hm v ∧ a vac = h} =
      V '' {h : ScalarFockSpace m hm |
        ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
          a ∈ wedgeVN m hm ∧ a vac = h} := by
    ext h
    rw [shiftedWedgeVN_eq_conj]
    constructor
    · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩
      refine ⟨b vac, ⟨b, hb, rfl⟩, ?_⟩
      change V (b vac) = V (b (V.symm vac))
      rw [hvac_symm]
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      refine ⟨V.conjStarAlgEquiv b, ⟨b, hb, rfl⟩, ?_⟩
      change V (b (V.symm vac)) = V (b vac)
      rw [hvac_symm]
  rw [hset]
  exact V.surjective.denseRange.dense_image V.continuous (wedge_vacuum_cyclic m hm)

private theorem wedgeNullShift_subalgebra (m : ℝ) (hm : 0 < m) {a : ℝ} (ha : 0 ≤ a) :
    wedgeNullShiftVN m hm a ≤ wedgeVN m hm := by
  have h0 : wedgeVN m hm = shiftedWedgeVN m hm 0 := by
    rw [shiftedWedgeVN, shiftedRindlerWedge_zero, wedgeVN]
  rw [wedgeNullShiftVN, h0]
  refine shiftedWedgeVN_le_of_subset m hm ?_
  change |a - 0| ≤ a - 0
  rw [sub_zero, abs_of_nonneg ha]

def wedgeNullShiftInclusion (m : ℝ) (hm : 0 < m) (a : ℝ) (ha : 0 ≤ a) :
    HalfSidedModularInclusion (ScalarFockSpace m hm) where
  M := wedgeVN m hm
  N := wedgeNullShiftVN m hm a
  subalgebra := wedgeNullShift_subalgebra m hm ha
  xi := vacuum (OneParticleSpace m hm)
  norm_xi := vacuum_norm _
  cyclic_N := shiftedWedgeVN_vacuum_cyclic' m hm (nullRightShift a)
  separating_M := wedge_vacuum_separating m hm
  half_sided_neg := by
    intro t ht x hx
    let S_can : StandardModularData (ScalarFockSpace m hm) :=
      ({ M := wedgeVN m hm
         xi := vacuum (OneParticleSpace m hm)
         norm_xi := vacuum_norm _
         cyclic := (shiftedWedgeVN_vacuum_cyclic' m hm (nullRightShift a)).mono
           (by rintro _ ⟨b, hb, rfl⟩; exact ⟨b, wedgeNullShift_subalgebra m hm ha hb, rfl⟩)
         separating := wedge_vacuum_separating m hm } :
        CyclicSeparatingData (ScalarFockSpace m hm)).toStandardModularData
    have hUeq : ∀ r : ℝ, S_can.D.unitary r = (wedgeStandardModularData m hm).D.unitary r :=
      standardModularData_unitary_eq S_can (wedgeStandardModularData m hm) rfl rfl
    have hsig : S_can.sigma t x = (wedgeStandardModularData m hm).sigma t x := by
      change S_can.D.unitary t * x * S_can.D.unitary (-t) =
        (wedgeStandardModularData m hm).D.unitary t * x *
          (wedgeStandardModularData m hm).D.unitary (-t)
      rw [hUeq t, hUeq (-t)]
    change S_can.sigma t x ∈ wedgeNullShiftVN m hm a
    rw [hsig]
    have hx' : x ∈ conjVonNeumannAlgebra (poincareFockEquiv m hm (poincTrans (nullRightShift a)))
        (wedgeVN m hm) := by
      rwa [wedgeNullShiftVN, shiftedWedgeVN_eq_conj] at hx
    rcases hx' with ⟨b, hb, rfl⟩
    let s : ℝ := -2 * Real.pi * t
    have hneg_s : -2 * Real.pi * (-t) = -s := by dsimp only [s]; ring
    have hbw_pos : (wedgeStandardModularData m hm).D.unitary t =
        poincare m hm (poincBoost s) :=
      ContinuousLinearMap.ext (bisognano_wichmann_modular_flow m hm t)
    have hbw_neg : (wedgeStandardModularData m hm).D.unitary (-t) =
        poincare m hm (poincBoost (-s)) := by
      ext ψ
      rw [bisognano_wichmann_modular_flow m hm (-t), hneg_s]
      rfl
    have hconj_eq : (wedgeStandardModularData m hm).sigma t
        ((poincareFockEquiv m hm (poincTrans (nullRightShift a))).conjStarAlgEquiv b) =
        (poincareFockEquiv m hm (poincTrans (nullRightShift (Real.exp s * a)))).conjStarAlgEquiv
          ((wedgeStandardModularData m hm).sigma t b) := by
      ext ψ
      change (wedgeStandardModularData m hm).D.unitary t
          (poincare m hm (poincTrans (nullRightShift a))
            (b (poincare m hm (poincTrans (nullRightShift a))⁻¹
              ((wedgeStandardModularData m hm).D.unitary (-t) ψ)))) =
        poincare m hm (poincTrans (nullRightShift (Real.exp s * a)))
          ((wedgeStandardModularData m hm).D.unitary t
            (b ((wedgeStandardModularData m hm).D.unitary (-t)
              (poincare m hm (poincTrans (nullRightShift (Real.exp s * a)))⁻¹ ψ))))
      rw [hbw_pos, hbw_neg]
      have hL : poincare m hm (poincBoost s) (poincare m hm (poincTrans (nullRightShift a))
            (b (poincare m hm (poincTrans (nullRightShift a))⁻¹
              (poincare m hm (poincBoost (-s)) ψ)))) =
          poincare m hm (poincBoost s * poincTrans (nullRightShift a))
            (b (poincare m hm ((poincTrans (nullRightShift a))⁻¹ * poincBoost (-s)) ψ)) := by
        rw [poincare_mul, poincare_mul]
        rfl
      have hR : poincare m hm (poincTrans (nullRightShift (Real.exp s * a)))
            (poincare m hm (poincBoost s)
              (b (poincare m hm (poincBoost (-s))
                (poincare m hm (poincTrans (nullRightShift (Real.exp s * a)))⁻¹ ψ)))) =
          poincare m hm (poincTrans (nullRightShift (Real.exp s * a)) * poincBoost s)
            (b (poincare m hm (poincBoost (-s) *
              (poincTrans (nullRightShift (Real.exp s * a)))⁻¹) ψ)) := by
        rw [poincare_mul, poincare_mul]
        rfl
      rw [hL, hR, poincare_xBoost_conj_nullShift s a]
      have hinv_b : (poincBoost s)⁻¹ = poincBoost (-s) := by
        apply inv_eq_of_mul_eq_one_right
        apply Prod.ext
        · change (0 : MinkowskiSpace) + lorentzAction (sl2c_to_lorentz (xBoost s)) 0 = 0
          simp [lorentzAction]
        · change xBoost s * xBoost (-s) = 1
          rw [← xBoost_add, add_neg_cancel, xBoost_zero]
      have hinv_eq : (poincTrans (nullRightShift a))⁻¹ * poincBoost (-s) =
          poincBoost (-s) * (poincTrans (nullRightShift (Real.exp s * a)))⁻¹ := by
        rw [← hinv_b, ← mul_inv_rev, ← mul_inv_rev, poincare_xBoost_conj_nullShift s a]
      rw [hinv_eq]
    rw [hconj_eq]
    have hmem_exp :
        (poincareFockEquiv m hm (poincTrans (nullRightShift (Real.exp s * a)))).conjStarAlgEquiv
          ((wedgeStandardModularData m hm).sigma t b) ∈
        shiftedWedgeVN m hm (nullRightShift (Real.exp s * a)) := by
      rw [shiftedWedgeVN_eq_conj]
      exact ⟨(wedgeStandardModularData m hm).sigma t b,
        (wedgeStandardModularData m hm).modular_covariance t b hb, rfl⟩
    have hs_nn : 0 ≤ s := by
      dsimp only [s]
      nlinarith [Real.pi_pos]
    have hexp_ge : 1 ≤ Real.exp s := Real.one_le_exp hs_nn
    have hle : shiftedWedgeVN m hm (nullRightShift (Real.exp s * a)) ≤
        shiftedWedgeVN m hm (nullRightShift a) := by
      refine shiftedWedgeVN_le_of_subset m hm ?_
      change |Real.exp s * a - a| ≤ Real.exp s * a - a
      rw [abs_of_nonneg (by nlinarith)]
    exact hle hmem_exp

def unitNullWedgeInclusion :
    HalfSidedModularInclusion (ScalarFockSpace 1 one_pos) :=
  wedgeNullShiftInclusion 1 one_pos 1 zero_le_one

private def conjRealSpectralCalculus {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (V : K ≃ₗᵢ[ℂ] K) (D : RealSpectralCalculus K) : RealSpectralCalculus K where
  calculus := V.conjStarAlgEquiv.toStarAlgHom.comp D.calculus
  nondegenerate := by
    have hset : {h : K | ∃ f : BoundedContinuousFunction ℝ ℂ,
        HasCompactSupport (f : ℝ → ℂ) ∧ ∃ k : K,
          (V.conjStarAlgEquiv.toStarAlgHom.comp D.calculus) f k = h} =
        V '' {h : K | ∃ f : BoundedContinuousFunction ℝ ℂ,
          HasCompactSupport (f : ℝ → ℂ) ∧ ∃ k : K, D.calculus f k = h} := by
      ext h
      constructor
      · rintro ⟨f, hf, k, rfl⟩
        exact ⟨D.calculus f (V.symm k), ⟨f, hf, V.symm k, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨f, hf, k, rfl⟩, rfl⟩
        refine ⟨f, hf, V k, ?_⟩
        change V (D.calculus f (V.symm (V k))) = V (D.calculus f k)
        rw [V.symm_apply_apply]
    rw [hset]
    exact V.surjective.denseRange.dense_image V.continuous D.nondegenerate

private def conjAntiunitary {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (V : K ≃ₗᵢ[ℂ] K) (J : K ≃ₗᵢ⋆[ℂ] K) : K ≃ₗᵢ⋆[ℂ] K where
  toFun x := V (J (V.symm x))
  invFun x := V (J.symm (V.symm x))
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by simp [map_add]
  map_smul' c x := by simp [map_smulₛₗ]
  norm_map' x := by
    change ‖V (J (V.symm x))‖ = ‖x‖
    rw [V.norm_map, J.norm_map, V.symm.norm_map]

private def conjStandardModularData {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (V : K ≃ₗᵢ[ℂ] K) (S : StandardModularData K) : StandardModularData K where
  M := conjVonNeumannAlgebra V S.M
  xi := V S.xi
  norm_xi := by rw [V.norm_map, S.norm_xi]
  cyclic := by
    have hset : {h : K | ∃ a : K →L[ℂ] K, a ∈ conjVonNeumannAlgebra V S.M ∧ a (V S.xi) = h} =
        V '' {h : K | ∃ b : K →L[ℂ] K, b ∈ S.M ∧ b S.xi = h} := by
      ext h
      constructor
      · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩
        refine ⟨b S.xi, ⟨b, hb, rfl⟩, ?_⟩
        change V (b S.xi) = V (b (V.symm (V S.xi)))
        rw [V.symm_apply_apply]
      · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
        refine ⟨V.conjStarAlgEquiv b, ⟨b, hb, rfl⟩, ?_⟩
        change V (b (V.symm (V S.xi))) = V (b S.xi)
        rw [V.symm_apply_apply]
    rw [hset]
    exact V.surjective.denseRange.dense_image V.continuous S.cyclic
  separating := by
    rintro a ⟨b, hb, rfl⟩ h0
    have hb0 : b S.xi = 0 := by
      apply V.injective
      rw [map_zero]
      have h1 : V (b (V.symm (V S.xi))) = 0 := h0
      rwa [V.symm_apply_apply] at h1
    rw [S.separating b hb hb0, map_zero]
  D := conjRealSpectralCalculus V S.D
  J := conjAntiunitary V S.J
  conjugation x := by
    change V (S.J (V.symm (V (S.J (V.symm x))))) = x
    rw [V.symm_apply_apply, S.conjugation, V.apply_symm_apply]
  tomita_graph := by
    let Φ : K × K ≃ₜ K × K := V.toHomeomorph.prodCongr V.toHomeomorph
    have hcore : {p : K × K | ∃ a : K →L[ℂ] K, a ∈ conjVonNeumannAlgebra V S.M ∧
          p = (a (V S.xi), (star a) (V S.xi))} =
        Φ '' {p : K × K | ∃ b : K →L[ℂ] K, b ∈ S.M ∧ p = (b S.xi, (star b) S.xi)} := by
      ext ⟨u, v⟩
      constructor
      · rintro ⟨a, ⟨b, hb, rfl⟩, hp⟩
        refine ⟨(b S.xi, (star b) S.xi), ⟨b, hb, rfl⟩, ?_⟩
        rw [hp]
        apply Prod.ext
        · change V (b S.xi) = V (b (V.symm (V S.xi)))
          rw [V.symm_apply_apply]
        · change V ((star b) S.xi) = (star (V.conjStarAlgEquiv b)) (V S.xi)
          rw [← map_star]
          change V ((star b) S.xi) = V ((star b) (V.symm (V S.xi)))
          rw [V.symm_apply_apply]
      · rintro ⟨_, ⟨b, hb, rfl⟩, hp⟩
        refine ⟨V.conjStarAlgEquiv b, ⟨b, hb, rfl⟩, ?_⟩
        rw [← hp]
        apply Prod.ext
        · change V (b S.xi) = V (b (V.symm (V S.xi)))
          rw [V.symm_apply_apply]
        · change V ((star b) S.xi) = (star (V.conjStarAlgEquiv b)) (V S.xi)
          rw [← map_star]
          change V ((star b) S.xi) = V ((star b) (V.symm (V S.xi)))
          rw [V.symm_apply_apply]
    have hhg_iff : ∀ u q : K, (u, q) ∈ (conjRealSpectralCalculus V S.D).halfGraph ↔
        (V.symm u, V.symm q) ∈ S.D.halfGraph := by
      intro u q
      constructor
      · intro h
        have hc := V.symm.continuous.continuousAt.tendsto.comp h
        refine hc.congr fun n => ?_
        change V.symm (V (S.D.calculus (halfExponentialCutoff n) (V.symm u))) = _
        rw [V.symm_apply_apply]
      · intro h
        have hc := V.continuous.continuousAt.tendsto.comp h
        rw [V.apply_symm_apply] at hc
        exact hc
    rw [hcore, ← Φ.image_closure, S.tomita_graph]
    ext ⟨u, v⟩
    constructor
    · rintro ⟨⟨u₀, v₀⟩, ⟨q₀, hq₀, rfl⟩, hp⟩
      obtain ⟨hu, hv⟩ := Prod.mk.inj hp
      change V u₀ = u at hu
      change V (S.J q₀) = v at hv
      refine ⟨V q₀, ?_, ?_⟩
      · rw [hhg_iff, ← hu, V.symm_apply_apply, V.symm_apply_apply]
        exact hq₀
      · change v = V (S.J (V.symm (V q₀)))
        rw [V.symm_apply_apply, hv]
    · rintro ⟨q, hq, rfl⟩
      refine ⟨(V.symm u, S.J (V.symm q)), ⟨V.symm q, (hhg_iff u q).mp hq, rfl⟩, ?_⟩
      apply Prod.ext
      · exact V.apply_symm_apply u
      · rfl

private theorem translationFrequency_expand (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (p : PauliJordan.Momentum) :
    translationFrequency m hm v p =
      2 * Real.pi * (v 0 * onShellEnergy m hm p + v 1 * p 0 + v 2 * p 1 + v 3 * p 2) := by
  unfold translationFrequency
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
  simp only [star_trivial]
  change onShellEnergy m hm p * v 0 + p 0 * v 1 + p 1 * v 2 + p 2 * v 3 =
    v 0 * onShellEnergy m hm p + v 1 * p 0 + v 2 * p 1 + v 3 * p 2
  ring

private theorem exists_phaseSymbol_ne_one (m : ℝ) (hm : 0 < m)
    {v : MinkowskiSpace} (hv : v ≠ 0) :
    ∃ p : PauliJordan.Momentum,
      UnboundedOperator.phaseSymbol (translationFrequency m hm v) 1 p ≠ 1 := by
  have hnonconst : ∃ p₁ p₂ : PauliJordan.Momentum,
      translationFrequency m hm v p₁ ≠ translationFrequency m hm v p₂ := by
    by_cases h1 : v 1 ≠ 0
    · refine ⟨EuclideanSpace.single 0 1, -EuclideanSpace.single 0 1, ?_⟩
      rw [translationFrequency_expand, translationFrequency_expand]
      have hω : onShellEnergy m hm (-EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
          onShellEnergy m hm (EuclideanSpace.single 0 1) := by
        unfold onShellEnergy; rw [norm_neg]
      rw [hω]
      intro heq
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hcancel := mul_left_cancel₀ hpi heq
      simp only [PiLp.neg_apply, EuclideanSpace.single] at hcancel
      simp at hcancel
      exact h1 (by linarith)
    · push Not at h1
      by_cases h2 : v 2 ≠ 0
      · refine ⟨EuclideanSpace.single 1 1, -EuclideanSpace.single 1 1, ?_⟩
        rw [translationFrequency_expand, translationFrequency_expand]
        have hω : onShellEnergy m hm (-EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) =
            onShellEnergy m hm (EuclideanSpace.single 1 1) := by
          unfold onShellEnergy; rw [norm_neg]
        rw [hω]
        intro heq
        have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        have hcancel := mul_left_cancel₀ hpi heq
        simp only [PiLp.neg_apply, EuclideanSpace.single] at hcancel
        simp at hcancel
        exact h2 (by linarith)
      · push Not at h2
        by_cases h3 : v 3 ≠ 0
        · refine ⟨EuclideanSpace.single 2 1, -EuclideanSpace.single 2 1, ?_⟩
          rw [translationFrequency_expand, translationFrequency_expand]
          have hω : onShellEnergy m hm (-EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) =
              onShellEnergy m hm (EuclideanSpace.single 2 1) := by
            unfold onShellEnergy; rw [norm_neg]
          rw [hω]
          intro heq
          have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
          have hcancel := mul_left_cancel₀ hpi heq
          simp only [PiLp.neg_apply, EuclideanSpace.single] at hcancel
          simp at hcancel
          exact h3 (by linarith)
        · push Not at h3
          have h0 : v 0 ≠ 0 := by
            intro h0
            apply hv
            ext i
            fin_cases i <;> assumption
          refine ⟨0, EuclideanSpace.single 0 1, ?_⟩
          rw [translationFrequency_expand, translationFrequency_expand, h1, h2, h3]
          simp only [zero_mul, add_zero, onShellEnergy_zero]
          intro heq
          have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
          have hcancel := mul_left_cancel₀ hpi heq
          have hω_eq : m = onShellEnergy m hm (EuclideanSpace.single 0 1) :=
            mul_left_cancel₀ h0 hcancel
          have hzero := (onShellEnergy_eq_mass_iff m hm (EuclideanSpace.single 0 1)).mp hω_eq.symm
          have h10 := congrArg (fun p : PauliJordan.Momentum => p 0) hzero
          simp at h10
  obtain ⟨p₁, p₂, hne⟩ := hnonconst
  have hlt_ex : ∃ q₁ q₂ : PauliJordan.Momentum,
      translationFrequency m hm v q₁ < translationFrequency m hm v q₂ := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨p₁, p₂, h⟩
    · exact ⟨p₂, p₁, h⟩
  obtain ⟨q₁, q₂, hq⟩ := hlt_ex
  let g : ℝ → ℝ := fun t => translationFrequency m hm v ((1 - t) • q₁ + t • q₂)
  have hg_cont : Continuous g := by
    dsimp only [g, translationFrequency]
    have hpath : Continuous (fun t : ℝ => (1 - t) • q₁ + t • q₂) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    exact continuous_const.mul
      (continuous_const.inner ((massShellEmbed_continuous m hm).comp hpath))
  let d : ℝ := min (g 1 - g 0) Real.pi
  have hg0 : g 0 = translationFrequency m hm v q₁ := by simp [g]
  have hg1 : g 1 = translationFrequency m hm v q₂ := by simp [g]
  have hd_pos : 0 < d := lt_min (by linarith) Real.pi_pos
  have hd_le1 : d ≤ g 1 - g 0 := min_le_left _ _
  have hd_lepi : d ≤ Real.pi := min_le_right _ _
  have hx1_mem : g 0 + d / 3 ∈ Icc (g 0) (g 1) := ⟨by linarith, by linarith⟩
  have hx2_mem : g 0 + 2 * d / 3 ∈ Icc (g 0) (g 1) := ⟨by linarith, by linarith⟩
  obtain ⟨t₁, _, ht₁⟩ := intermediate_value_Icc zero_le_one hg_cont.continuousOn hx1_mem
  obtain ⟨t₂, _, ht₂⟩ := intermediate_value_Icc zero_le_one hg_cont.continuousOn hx2_mem
  by_contra hall
  push Not at hall
  have he1 : Complex.exp (Complex.I * ((g t₁ : ℝ) : ℂ)) = 1 := by
    simpa [UnboundedOperator.phaseSymbol, g] using hall ((1 - t₁) • q₁ + t₁ • q₂)
  have he2 : Complex.exp (Complex.I * ((g t₂ : ℝ) : ℂ)) = 1 := by
    simpa [UnboundedOperator.phaseSymbol, g] using hall ((1 - t₂) • q₁ + t₂ • q₂)
  have hdiff_exp : Complex.exp (Complex.I * (((g t₂ - g t₁ : ℝ) : ℂ))) = 1 := by
    have harg : Complex.I * (((g t₂ - g t₁ : ℝ) : ℂ)) =
        Complex.I * ((g t₂ : ℝ) : ℂ) - Complex.I * ((g t₁ : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, Complex.exp_sub, he2, he1, div_one]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hdiff_exp
  have him : g t₂ - g t₁ = (k : ℝ) * (2 * Real.pi) := by
    have h := congrArg Complex.im hk
    simpa [Complex.mul_im] using h
  have hval : g t₂ - g t₁ = d / 3 := by rw [ht₁, ht₂]; ring
  rw [hval] at him
  have hk_pos : (0 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos, hd_pos, hd_lepi]
  have hk_lt1 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos, hd_pos, hd_lepi]
  have hk1 : (0 : ℤ) < k := by exact_mod_cast hk_pos
  have hk2 : k < (1 : ℤ) := by exact_mod_cast hk_lt1
  omega

private theorem poincare_translation_ne_one (m : ℝ) (hm : 0 < m)
    {v : MinkowskiSpace} (hv : v ≠ 0) :
    poincare m hm (poincTrans v) ≠ 1 := by
  intro h1
  obtain ⟨p₀, hp₀⟩ := exists_phaseSymbol_ne_one m hm hv
  let ω := translationFrequency m hm v
  have hω_cont : Continuous ω :=
    continuous_const.mul (continuous_const.inner (massShellEmbed_continuous m hm))
  have hphase_cont : Continuous (UnboundedOperator.phaseSymbol ω 1) := by
    unfold UnboundedOperator.phaseSymbol
    fun_prop
  have hopen : IsOpen {p : PauliJordan.Momentum | UnboundedOperator.phaseSymbol ω 1 p ≠ 1} :=
    isOpen_ne.preimage hphase_cont
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen p₀ hp₀
  have hvol_lt : volume (Metric.ball p₀ r) < ⊤ := MeasureTheory.measure_ball_lt_top
  have hmeas_lt : massShellMeasure m hm (Metric.ball p₀ r) < ⊤ := by
    calc massShellMeasure m hm (Metric.ball p₀ r)
        ≤ ENNReal.ofReal (1 / (2 * m)) * volume (Metric.ball p₀ r) :=
          massShellMeasure_le_smul_volume m hm (Metric.ball p₀ r)
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol_lt
  let u : Lp ℂ 2 (massShellMeasure m hm) :=
    indicatorConstLp 2 Metric.isOpen_ball.measurableSet hmeas_lt.ne (1 : ℂ)
  have hu_eq : oneParticleTranslation m hm v u = u := by
    have hfock := congrArg (fun T : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm =>
      T (oneParticleEmbedding (OneParticleSpace m hm) u)) h1
    have hact : poincare m hm (poincTrans v) (oneParticleEmbedding (OneParticleSpace m hm) u) =
        oneParticleEmbedding (OneParticleSpace m hm) (oneParticleTranslation m hm v u) := by
      have hsec := secondQuantization_pureFock (OneParticleSpace m hm)
        (poincareOneParticle m hm (poincTrans v)) 1 (fun _ => u)
      have h1p : poincareOneParticle m hm (poincTrans v) u = oneParticleTranslation m hm v u := by
        change oneParticleTranslation m hm v (lorentzPullback m hm (sl2c_to_lorentz 1) u) =
          oneParticleTranslation m hm v u
        have hl1 : lorentzPullback m hm (sl2c_to_lorentz 1) u = u := by
          have hpo := DFunLike.congr_fun (poincareOneParticle_one m hm) u
          change oneParticleTranslation m hm 0 (lorentzPullback m hm (sl2c_to_lorentz 1) u) = u
            at hpo
          rwa [oneParticleTranslation_zero] at hpo
        rw [hl1]
      change secondQuantization (OneParticleSpace m hm) (poincareOneParticle m hm (poincTrans v))
          (pureFock (OneParticleSpace m hm) 1 (fun _ => u)) =
        pureFock (OneParticleSpace m hm) 1 (fun _ => oneParticleTranslation m hm v u)
      rw [hsec]
      simp_rw [h1p]
    rw [hact] at hfock
    exact (oneParticleEmbedding (OneParticleSpace m hm)).injective hfock
  have hae : ∀ᵐ p ∂(massShellMeasure m hm),
      UnboundedOperator.phaseSymbol ω 1 p * u p = u p := by
    have hphase_ae := UnboundedOperator.phaseL2_coeFn ω hω_cont.measurable 1 u
    have hEq : (UnboundedOperator.phaseL2 ω hω_cont.measurable 1 u :
        Lp ℂ 2 (massShellMeasure m hm)) = u := hu_eq
    filter_upwards [hphase_ae] with p hp
    rw [← hp, hEq]
  have hfalse : ∀ᵐ p ∂(massShellMeasure m hm), p ∉ Metric.ball p₀ r := by
    have hind_ae := indicatorConstLp_coeFn (p := 2) (μ := massShellMeasure m hm)
      (s := Metric.ball p₀ r) (hs := Metric.isOpen_ball.measurableSet) (hμs := hmeas_lt.ne)
      (c := (1 : ℂ))
    filter_upwards [hae, hind_ae] with p hp hind
    intro hmem
    have hu1 : u p = 1 := by
      rw [hind, Set.indicator_of_mem hmem]
    rw [hu1, mul_one] at hp
    exact hr_sub hmem hp
  have hmeas0 : massShellMeasure m hm (Metric.ball p₀ r) = 0 := by
    rw [ae_iff] at hfalse
    have hset : {a : PauliJordan.Momentum | ¬ a ∉ Metric.ball p₀ r} = Metric.ball p₀ r := by
      ext p; simp
    rwa [hset] at hfalse
  have hpos : 0 < massShellMeasure m hm (Metric.ball p₀ r) :=
    (Metric.isOpen_ball (x := p₀) (ε := r)).measure_pos (massShellMeasure m hm)
      (Metric.nonempty_ball.mpr hr_pos)
  exact hpos.ne' hmeas0

private theorem shiftedWedgeVN_ne_wedgeVN_of_boost_ne (m : ℝ) (hm : 0 < m)
    {v : MinkowskiSpace} {s : ℝ} (hne : v - boostX s v ≠ 0) :
    shiftedWedgeVN m hm v ≠ wedgeVN m hm := by
  intro heq
  let V := poincareFockEquiv m hm (poincTrans v)
  let S₀ := wedgeStandardModularData m hm
  let S₁ := conjStandardModularData V S₀
  have hM : S₁.M = S₀.M := by
    change conjVonNeumannAlgebra (poincareFockEquiv m hm (v, 1)) (wedgeVN m hm) = wedgeVN m hm
    rw [← shiftedWedgeVN_eq_conj, heq]
  have hxi : S₁.xi = S₀.xi := secondQuantization_vacuum _ _
  have hUeq := standardModularData_unitary_eq S₁ S₀ hM hxi
  let t : ℝ := -s / (2 * Real.pi)
  have harg : -2 * Real.pi * t = s := by
    dsimp only [t]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]
  have hbw : S₀.D.unitary t = poincare m hm (poincBoost s) := by
    ext x
    rw [bisognano_wichmann_modular_flow m hm t x, harg]
    rfl
  have hconj_eq : V.conjStarAlgEquiv (S₀.D.unitary t) = S₀.D.unitary t := hUeq t
  have hcomm : poincare m hm (poincTrans v) * poincare m hm (poincBoost s) *
      poincare m hm (poincTrans (-v)) = poincare m hm (poincBoost s) := by
    have hinv_v : (poincTrans v)⁻¹ = poincTrans (-v) := by
      apply inv_eq_of_mul_eq_one_right
      apply Prod.ext
      · change v + lorentzAction (sl2c_to_lorentz 1) (-v) = 0
        rw [map_one]
        change v + (1 : Matrix (Fin 4) (Fin 4) ℝ).mulVec (-v) = 0
        rw [Matrix.one_mulVec, add_neg_cancel]
      · exact mul_one (1 : SL2C)
    ext x
    have hx := congrArg (fun T : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm => T x) hconj_eq
    change poincare m hm (poincTrans v)
        (S₀.D.unitary t (poincare m hm (poincTrans v)⁻¹ x)) = S₀.D.unitary t x at hx
    rwa [hbw, hinv_v] at hx
  have hmul : poincare m hm (poincTrans v * poincBoost s * poincTrans (-v) * poincBoost (-s)) =
      1 := by
    have hLHS : poincare m hm (poincTrans v * poincBoost s * poincTrans (-v) * poincBoost (-s)) =
        (poincare m hm (poincTrans v) * poincare m hm (poincBoost s) *
          poincare m hm (poincTrans (-v))) * poincare m hm (poincBoost (-s)) := by
      rw [poincare_mul, poincare_mul, poincare_mul]
      rfl
    rw [hLHS, hcomm]
    change (poincare m hm (poincBoost s)).comp (poincare m hm (poincBoost (-s))) = 1
    rw [← poincare_mul]
    have hb0 : poincBoost s * poincBoost (-s) = 1 := by
      apply Prod.ext
      · change (0 : MinkowskiSpace) + lorentzAction (sl2c_to_lorentz (xBoost s)) 0 = 0
        simp [lorentzAction]
      · change xBoost s * xBoost (-s) = 1
        rw [← xBoost_add, add_neg_cancel, xBoost_zero]
    rw [hb0, poincare_one]
    rfl
  have hprod : poincTrans v * poincBoost s * poincTrans (-v) * poincBoost (-s) =
      poincTrans (v - boostX s v) := by
    apply Prod.ext
    · change ((v + lorentzAction (sl2c_to_lorentz 1) 0) +
          lorentzAction (sl2c_to_lorentz (1 * xBoost s)) (-v)) +
          lorentzAction (sl2c_to_lorentz (1 * xBoost s * 1)) 0 = v - boostX s v
      simp only [one_mul, mul_one, lorentzAction_xBoost]
      have hz1 : lorentzAction (sl2c_to_lorentz (1 : SL2C)) 0 = 0 := by
        simp [lorentzAction]
      have hbn : boostX s (-v) = -boostX s v := by
        ext i; fin_cases i <;> simp [boostX] <;> ring
      have hb0' : boostX s 0 = 0 := by
        ext i; fin_cases i <;> simp [boostX]
      rw [hz1, hbn, hb0', add_zero, add_zero, sub_eq_add_neg]
    · change 1 * xBoost s * 1 * xBoost (-s) = 1
      rw [one_mul, mul_one, ← xBoost_add, add_neg_cancel, xBoost_zero]
  rw [hprod] at hmul
  exact poincare_translation_ne_one m hm hne hmul

theorem wedgeNullShiftInclusion_isProper (m : ℝ) (hm : 0 < m) (a : ℝ) (ha : 0 < a) :
    (wedgeNullShiftInclusion m hm a ha.le).IsProper := by
  refine shiftedWedgeVN_ne_wedgeVN_of_boost_ne m hm (s := 1) ?_
  intro h0
  have hc := congrArg (fun x : MinkowskiSpace => x 0) h0
  rw [Pi.sub_apply, boostX_nullRightShift] at hc
  change a - Real.exp 1 * a = 0 at hc
  have hexp : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  nlinarith

theorem unitNullWedgeInclusion_nontrivial :
    unitNullWedgeInclusion.IsProper :=
  wedgeNullShiftInclusion_isProper 1 one_pos 1 one_pos

theorem wedgeNullTranslationGroup_hasPositiveGenerator
    (m : ℝ) (hm : 0 < m) (a : ℝ) (ha : 0 ≤ a) :
    HasPositiveGenerator (wedgeNullTranslationGroup m hm a) := by
  let k : Fin 4 → PauliJordan.Momentum → ℝ :=
    fun _ p => translationFrequency m hm (nullRightShift a) p
  have hk : ∀ i : Fin 4, Measurable (k i) := fun _ =>
    (continuous_const.mul (continuous_const.inner (massShellEmbed_continuous m hm))).measurable
  let E : BorelPVM (ScalarFockSpace m hm) :=
    (FockJointSpectralMeasure.pvm (massShellMeasure m hm) k hk).marginalPVMB 0
  refine ⟨E, ?_, ?_⟩
  · refine FockJointSpectralMeasure.pvm_eq_zero (massShellMeasure m hm) k hk
      ((fun p : Fin 4 → ℝ => p 0) ⁻¹' Iio (0 : ℝ))
      (measurableSet_Iio.preimage (measurable_pi_apply 0)) fun n p => ?_
    change ¬ FockJointSpectralMeasure.total k n p 0 < 0
    rw [not_lt]
    change 0 ≤ ∑ j : Fin n, translationFrequency m hm (nullRightShift a) (p j)
    refine Finset.sum_nonneg fun j _ => ?_
    rw [translationFrequency_expand]
    change 0 ≤ 2 * Real.pi * (a * onShellEnergy m hm (p j) + a * p j 0 + 0 * p j 1 + 0 * p j 2)
    have hω_sq : onShellEnergy m hm (p j) ^ 2 = ‖p j‖ ^ 2 + m ^ 2 := onShellEnergy_sq m hm (p j)
    have hp_sq : ‖p j‖ ^ 2 = p j 0 ^ 2 + p j 1 ^ 2 + p j 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    have hω_pos : 0 < onShellEnergy m hm (p j) := onShellEnergy_pos m hm (p j)
    have hplus_pos : 0 < onShellEnergy m hm (p j) + p j 0 := by
      have hgt : p j 0 ^ 2 < onShellEnergy m hm (p j) ^ 2 := by
        rw [hω_sq, hp_sq]
        nlinarith [sq_nonneg (p j 1), sq_nonneg (p j 2), sq_pos_of_pos hm]
      nlinarith [sq_nonneg (onShellEnergy m hm (p j) + p j 0)]
    have hsum : a * onShellEnergy m hm (p j) + a * p j 0 + 0 * p j 1 + 0 * p j 2 =
        a * (onShellEnergy m hm (p j) + p j 0) := by ring
    rw [hsum]
    exact mul_nonneg (by positivity) (mul_nonneg ha hplus_pos.le)
  · have hstep : ∀ s : ℝ, ((BorelPVM.stoneGroupB E).U s).toClm =
        ((wedgeNullTranslationGroup m hm a).U s).toClm := by
      intro s
      change ((FockJointSpectralMeasure.translationGroup
          (massShellMeasure m hm) k hk 0).U s).toClm =
        poincare m hm (poincTrans (nullRightShift (a * s)))
      rw [FockJointSpectralMeasure.translationGroup_apply]
      unfold poincare
      congr 1
      refine LinearIsometry.ext fun u => ?_
      change SymmetricL2Realization.phaseIsometry (massShellMeasure m hm) (k 0) (hk 0) s u =
        oneParticleTranslation m hm (nullRightShift (a * s))
          (lorentzPullback m hm (sl2c_to_lorentz 1) u)
      have hl1 : lorentzPullback m hm (sl2c_to_lorentz 1) u = u := by
        have hpo := DFunLike.congr_fun (poincareOneParticle_one m hm) u
        change oneParticleTranslation m hm 0
          (lorentzPullback m hm (sl2c_to_lorentz 1) u) = u at hpo
        rwa [oneParticleTranslation_zero] at hpo
      rw [hl1]
      let uLp : Lp ℂ 2 (massShellMeasure m hm) := u
      let hmeas_as : Measurable (translationFrequency m hm (nullRightShift (a * s))) :=
        (continuous_const.mul (continuous_const.inner
          (massShellEmbed_continuous m hm))).measurable
      let lhs : Lp ℂ 2 (massShellMeasure m hm) := UnboundedOperator.phaseL2 (k 0) (hk 0) s uLp
      let rhs : Lp ℂ 2 (massShellMeasure m hm) :=
        UnboundedOperator.phaseL2 (translationFrequency m hm (nullRightShift (a * s)))
          hmeas_as 1 uLp
      change lhs = rhs
      apply Lp.ext
      filter_upwards [UnboundedOperator.phaseL2_coeFn (k 0) (hk 0) s uLp,
        UnboundedOperator.phaseL2_coeFn (translationFrequency m hm (nullRightShift (a * s)))
          hmeas_as 1 uLp] with p hp1 hp2
      rw [hp1, hp2]
      congr 1
      unfold UnboundedOperator.phaseSymbol
      congr 2
      have hfreq : translationFrequency m hm (nullRightShift (a * s)) p =
          s * translationFrequency m hm (nullRightShift a) p := by
        rw [translationFrequency_expand, translationFrequency_expand]
        change 2 * Real.pi * (a * s * onShellEnergy m hm p + a * s * p 0 + 0 * p 1 + 0 * p 2) =
          s * (2 * Real.pi * (a * onShellEnergy m hm p + a * p 0 + 0 * p 1 + 0 * p 2))
        ring
      rw [one_mul, hfreq]
    cases hG1 : BorelPVM.stoneGroupB E with | mk f₁ z₁ a₁ c₁ =>
    cases hG2 : wedgeNullTranslationGroup m hm a with | mk f₂ z₂ a₂ c₂ =>
    congr
    funext s
    apply UnitaryOp.ext'
    have hs := hstep s
    rw [hG1, hG2] at hs
    exact hs

private theorem wedgeFockConj_nullShift (m : ℝ) (hm : 0 < m) (a s : ℝ)
    (x : ScalarFockSpace m hm) :
    (wedgeFockConj m hm).toFun (poincare m hm (poincTrans (nullRightShift (a * s))) x) =
      poincare m hm (poincTrans (nullRightShift (a * (-s)))) ((wedgeFockConj m hm).toFun x) := by
  refine FockAntiunitary.lift_secondQuantization _ _ _ _ ?_ x
  intro u
  let gr : PoincareCover := (0, xRotPi)
  let g : PoincareCover := poincTrans (nullRightShift (a * s))
  have hcomm : gr * g = g * gr := by
    apply Prod.ext
    · change (0 : MinkowskiSpace) +
          lorentzAction (sl2c_to_lorentz xRotPi) (nullRightShift (a * s)) =
        nullRightShift (a * s) + lorentzAction (sl2c_to_lorentz 1) 0
      rw [zero_add, lorentzAction_xRotPi]
      have hz : lorentzAction (sl2c_to_lorentz (1 : SL2C)) 0 = 0 := by simp [lorentzAction]
      rw [hz, add_zero]
      ext i
      fin_cases i <;> simp [nullRightShift]
    · change xRotPi * 1 = 1 * xRotPi
      simp
  have hneg_g : (-g.1, g.2) = poincTrans (nullRightShift (a * (-s))) := by
    apply Prod.ext
    · ext i
      fin_cases i <;> simp [g, poincTrans, nullRightShift]
    · rfl
  change MassShellConjugation.conjugate m hm
      (poincareOneParticle m hm gr (poincareOneParticle m hm g u)) =
    poincareOneParticle m hm (poincTrans (nullRightShift (a * (-s))))
      (MassShellConjugation.conjugate m hm (poincareOneParticle m hm gr u))
  have h1 : poincareOneParticle m hm gr (poincareOneParticle m hm g u) =
      poincareOneParticle m hm g (poincareOneParticle m hm gr u) := by
    have hL : poincareOneParticle m hm gr (poincareOneParticle m hm g u) =
        poincareOneParticle m hm (gr * g) u := by rw [poincareOneParticle_mul]; rfl
    have hR : poincareOneParticle m hm g (poincareOneParticle m hm gr u) =
        poincareOneParticle m hm (g * gr) u := by rw [poincareOneParticle_mul]; rfl
    rw [hL, hcomm, ← hR]
  rw [h1, conjugate_poincareOneParticle, hneg_g]

theorem wedgeNullTranslationGroup_isBorchersTranslation
    (m : ℝ) (hm : 0 < m) (a : ℝ) (ha : 0 ≤ a) :
    IsBorchersTranslation (wedgeNullShiftInclusion m hm a ha)
      (wedgeNullTranslationGroup m hm a) := by
  let I := wedgeNullShiftInclusion m hm a ha
  let U := wedgeNullTranslationGroup m hm a
  let S₀ := wedgeStandardModularData m hm
  let V := poincareFockEquiv m hm (poincTrans (nullRightShift a))
  let S_N_conj := conjStandardModularData V S₀
  have hM_eq_U : ∀ t : ℝ, I.modM.D.unitary t = poincare m hm (poincBoost (-2 * Real.pi * t)) := by
    intro t
    have h1 := standardModularData_unitary_eq I.modM S₀ rfl rfl t
    rw [h1]
    exact ContinuousLinearMap.ext (bisognano_wichmann_modular_flow m hm t)
  have hM_eq_J : ∀ x : ScalarFockSpace m hm, I.modM.J x = (wedgeFockConj m hm).toFun x := by
    intro x
    rw [standardModularData_J_eq I.modM S₀ rfl rfl x,
      bisognano_wichmann_modular_conjugation m hm x,
      ← wedgeFockConj_eq_cpt_comp_rotPi m hm x]
  have hSN_M : I.modN.M = S_N_conj.M := shiftedWedgeVN_eq_conj m hm (nullRightShift a)
  have hSN_xi : I.modN.xi = S_N_conj.xi := (secondQuantization_vacuum _ _).symm
  have hU1_clm : ∀ x, V x = (U.U 1).toClm x := fun x => by
    change poincare m hm (poincTrans (nullRightShift a)) x =
      poincare m hm (poincTrans (nullRightShift (a * 1))) x
    rw [mul_one]
  have hUm1_clm : ∀ x, V.symm x = (U.U (-1)).toClm x := fun x => by
    apply V.injective
    rw [V.apply_symm_apply, hU1_clm]
    exact (congrArg (fun T : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm => T x)
      (unitaryGroup_toClm_mul_neg U 1)).symm
  have hN_eq_U : ∀ t : ℝ,
      I.modN.D.unitary t = (U.U 1).toClm * I.modM.D.unitary t * (U.U (-1)).toClm := by
    intro t
    rw [standardModularData_unitary_eq I.modN S_N_conj hSN_M hSN_xi t]
    ext x
    change V (S₀.D.unitary t (V.symm x)) =
      (U.U 1).toClm (I.modM.D.unitary t ((U.U (-1)).toClm x))
    rw [hU1_clm, hUm1_clm, standardModularData_unitary_eq I.modM S₀ rfl rfl t]
  have hN_eq_J : ∀ x : ScalarFockSpace m hm,
      I.modN.J x = (U.U 1).toClm (I.modM.J ((U.U (-1)).toClm x)) := by
    intro x
    rw [standardModularData_J_eq I.modN S_N_conj hSN_M hSN_xi x]
    change V (S₀.J (V.symm x)) = (U.U 1).toClm (I.modM.J ((U.U (-1)).toClm x))
    rw [hU1_clm, hUm1_clm, standardModularData_J_eq I.modM S₀ rfl rfl]
  have hpos : HasPositiveGenerator U := wedgeNullTranslationGroup_hasPositiveGenerator m hm a ha
  have hfix : ∀ s : ℝ, (U.U s).toClm I.xi = I.xi := fun s => secondQuantization_vacuum _ _
  have hdilM : ∀ t s : ℝ,
      I.modM.D.unitary t * (U.U s).toClm * I.modM.D.unitary (-t) =
        (U.U (Real.exp (-2 * Real.pi * t) * s)).toClm := by
    intro t s
    rw [hM_eq_U t, hM_eq_U (-t)]
    have hneg_t : -2 * Real.pi * (-t) = -(-2 * Real.pi * t) := by ring
    rw [hneg_t]
    change poincare m hm (poincBoost (-2 * Real.pi * t)) *
        poincare m hm (poincTrans (nullRightShift (a * s))) *
        poincare m hm (poincBoost (-(-2 * Real.pi * t))) =
      poincare m hm (poincTrans (nullRightShift (a * (Real.exp (-2 * Real.pi * t) * s))))
    have hLHS : poincare m hm (poincBoost (-2 * Real.pi * t)) *
          poincare m hm (poincTrans (nullRightShift (a * s))) *
          poincare m hm (poincBoost (-(-2 * Real.pi * t))) =
        poincare m hm (poincBoost (-2 * Real.pi * t) *
          poincTrans (nullRightShift (a * s)) * poincBoost (-(-2 * Real.pi * t))) := by
      rw [poincare_mul, poincare_mul]; rfl
    rw [hLHS, poincare_xBoost_conj_nullShift (-2 * Real.pi * t) (a * s), mul_assoc]
    have hb0 : poincBoost (-2 * Real.pi * t) * poincBoost (-(-2 * Real.pi * t)) = 1 := by
      apply Prod.ext
      · change (0 : MinkowskiSpace) +
            lorentzAction (sl2c_to_lorentz (xBoost (-2 * Real.pi * t))) 0 = 0
        simp [lorentzAction]
      · change xBoost (-2 * Real.pi * t) * xBoost (-(-2 * Real.pi * t)) = 1
        rw [← xBoost_add, add_neg_cancel, xBoost_zero]
    rw [hb0, mul_one]
    have hmul_arg : Real.exp (-2 * Real.pi * t) * (a * s) =
        a * (Real.exp (-2 * Real.pi * t) * s) := by ring
    rw [hmul_arg]
  have hU_comm : ∀ s₁ s₂ : ℝ,
      (U.U s₁).toClm * (U.U s₂).toClm = (U.U s₂).toClm * (U.U s₁).toClm := by
    intro s₁ s₂
    change (U.U s₁).toClm.comp (U.U s₂).toClm = (U.U s₂).toClm.comp (U.U s₁).toClm
    rw [← U.map_add, ← U.map_add, add_comm]
  have hdilN : ∀ t s : ℝ,
      I.modN.D.unitary t * (U.U s).toClm * I.modN.D.unitary (-t) =
        (U.U (Real.exp (-2 * Real.pi * t) * s)).toClm := by
    intro t s
    rw [hN_eq_U t, hN_eq_U (-t)]
    have h1 : (U.U (-1)).toClm * (U.U s).toClm * (U.U 1).toClm = (U.U s).toClm := by
      rw [hU_comm (-1) s, mul_assoc, unitaryGroup_neg_mul_toClm, mul_one]
    calc ((U.U 1).toClm * I.modM.D.unitary t * (U.U (-1)).toClm) * (U.U s).toClm *
            ((U.U 1).toClm * I.modM.D.unitary (-t) * (U.U (-1)).toClm)
        = (U.U 1).toClm * (I.modM.D.unitary t *
            ((U.U (-1)).toClm * (U.U s).toClm * (U.U 1).toClm) *
            I.modM.D.unitary (-t)) * (U.U (-1)).toClm := by simp only [mul_assoc]
      _ = (U.U 1).toClm * (U.U (Real.exp (-2 * Real.pi * t) * s)).toClm * (U.U (-1)).toClm := by
          rw [h1, hdilM t s]
      _ = (U.U (Real.exp (-2 * Real.pi * t) * s)).toClm := by
          rw [hU_comm 1 _, mul_assoc, unitaryGroup_toClm_mul_neg, mul_one]
  have hJM : ∀ (s : ℝ) (x : ScalarFockSpace m hm),
      I.modM.J ((U.U s).toClm (I.modM.J x)) = (U.U (-s)).toClm x := by
    intro s x
    rw [hM_eq_J, hM_eq_J]
    exact (wedgeFockConj_nullShift m hm a s ((wedgeFockConj m hm).toFun x)).trans
      (by rw [(wedgeFockConj m hm).involution]; rfl)
  have hJN : ∀ (s : ℝ) (x : ScalarFockSpace m hm),
      I.modN.J ((U.U s).toClm (I.modN.J x)) = (U.U (-s)).toClm x := by
    intro s x
    rw [hN_eq_J, hN_eq_J]
    have hmid : (U.U (-1)).toClm ((U.U s).toClm ((U.U 1).toClm (I.modM.J ((U.U (-1)).toClm x)))) =
        (U.U s).toClm (I.modM.J ((U.U (-1)).toClm x)) := by
      change (((U.U (-1)).toClm * (U.U s).toClm * (U.U 1).toClm))
        (I.modM.J ((U.U (-1)).toClm x)) = _
      rw [hU_comm (-1) s, mul_assoc, unitaryGroup_neg_mul_toClm, mul_one]
    rw [hmid, hJM s ((U.U (-1)).toClm x)]
    change ((U.U 1).toClm * (U.U (-s)).toClm * (U.U (-1)).toClm) x = _
    rw [hU_comm 1 (-s), mul_assoc, unitaryGroup_toClm_mul_neg, mul_one]
  have hcocyc : ∀ t : ℝ,
      (U.U (1 - Real.exp (2 * Real.pi * t))).toClm =
        I.modN.D.unitary (-t) * I.modM.D.unitary t := by
    intro t
    rw [hN_eq_U (-t)]
    have h1 : I.modM.D.unitary (-t) * (U.U (-1)).toClm * I.modM.D.unitary t =
        (U.U (-Real.exp (2 * Real.pi * t))).toClm := by
      have hd := hdilM (-t) (-1)
      rw [neg_neg] at hd
      have harg : Real.exp (-2 * Real.pi * -t) * -1 = -Real.exp (2 * Real.pi * t) := by
        have : -2 * Real.pi * -t = 2 * Real.pi * t := by ring
        rw [this]; ring
      rwa [harg] at hd
    calc (U.U (1 - Real.exp (2 * Real.pi * t))).toClm
        = (U.U (1 + (-Real.exp (2 * Real.pi * t)))).toClm := by rw [sub_eq_add_neg]
      _ = (U.U 1).toClm * (U.U (-Real.exp (2 * Real.pi * t))).toClm := U.map_add 1 _
      _ = (U.U 1).toClm * (I.modM.D.unitary (-t) * (U.U (-1)).toClm * I.modM.D.unitary t) := by
          rw [h1]
      _ = ((U.U 1).toClm * I.modM.D.unitary (-t) * (U.U (-1)).toClm) * I.modM.D.unitary t := by
          simp only [mul_assoc]
  have hU2 : ∀ x : ScalarFockSpace m hm, (U.U 2).toClm x = I.modN.J (I.modM.J x) := by
    intro x
    rw [hN_eq_J, hJM (-1) x, neg_neg]
    have h2 : (2 : ℝ) = 1 + 1 := by norm_num
    rw [h2, U.map_add 1 1]
    rfl
  have hN_char : ∀ x : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      x ∈ I.N ↔ (U.U (-1)).toClm * x * (U.U 1).toClm ∈ I.M := by
    intro x
    change x ∈ shiftedWedgeVN m hm (nullRightShift a) ↔ _
    rw [shiftedWedgeVN_eq_conj, mem_conjVonNeumannAlgebra_iff]
    have hsymm : (poincareFockEquiv m hm (nullRightShift a, 1)).conjStarAlgEquiv.symm x =
        (U.U (-1)).toClm * x * (U.U 1).toClm := by
      ext ψ
      change V.symm (x (V ψ)) = (U.U (-1)).toClm (x ((U.U 1).toClm ψ))
      rw [hUm1_clm, hU1_clm]
    rw [hsymm]
    rfl
  have hcomp : ∀ s : ℝ, 0 ≤ s → ∀ x : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      x ∈ I.M → (U.U s).toClm * x * (U.U (-s)).toClm ∈ I.M := by
    intro s hs x hx
    let Vs := poincareFockEquiv m hm (poincTrans (nullRightShift (a * s)))
    have hVs : Vs.conjStarAlgEquiv x = (U.U s).toClm * x * (U.U (-s)).toClm := by
      ext ψ
      change poincare m hm (poincTrans (nullRightShift (a * s)))
          (x (poincare m hm (poincTrans (nullRightShift (a * s)))⁻¹ ψ)) =
        (U.U s).toClm (x ((U.U (-s)).toClm ψ))
      have hinv : (poincTrans (nullRightShift (a * s)))⁻¹ =
          poincTrans (nullRightShift (a * (-s))) := by
        apply inv_eq_of_mul_eq_one_right
        rw [poincare_nullShift_mul, add_neg_cancel, poincare_nullShift_zero]
      rw [hinv]
      rfl
    rw [← hVs]
    have hmem : Vs.conjStarAlgEquiv x ∈ shiftedWedgeVN m hm (nullRightShift (a * s)) := by
      rw [shiftedWedgeVN_eq_conj]
      exact ⟨x, hx, rfl⟩
    exact wedgeNullShift_subalgebra m hm (mul_nonneg ha hs) hmem
  exact ⟨hpos, hfix, hdilM, hdilN, hJM, hJN, hcocyc, hN_eq_U, hU2, hN_char, hcomp⟩

private def timeRevPos : PauliJordan.Position ≃ₗᵢ[ℝ] PauliJordan.Position where
  toFun x := WithLp.toLp 2 ![-x 0, x 1, x 2, x 3]
  invFun x := WithLp.toLp 2 ![-x 0, x 1, x 2, x 3]
  left_inv x := by
    apply WithLp.ofLp_injective 2
    ext i; fin_cases i <;> simp
  right_inv x := by
    apply WithLp.ofLp_injective 2
    ext i; fin_cases i <;> simp
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp
    ring
  map_smul' r x := by
    apply WithLp.ofLp_injective 2
    ext i; fin_cases i <;> simp
  norm_map' x := by
    change ‖WithLp.toLp 2 ![-x 0, x 1, x 2, x 3]‖ = ‖x‖
    have hsq : ‖WithLp.toLp 2 ![-x 0, x 1, x 2, x 3]‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_four]
      simp [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![-x 0, x 1, x 2, x 3]), norm_nonneg x]

private def timeRevTestFn : SchwartzSpace4 →L[ℝ] SchwartzSpace4 :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ timeRevPos.toContinuousLinearEquiv

private theorem negMom_measurePreserving (m : ℝ) (hm : 0 < m) :
    MeasurePreserving (fun p : PauliJordan.Momentum => -p)
      (massShellMeasure m hm) (massShellMeasure m hm) := by
  refine ⟨measurable_neg, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_neg hs]
  unfold massShellMeasure
  rw [withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs]
  have hmp : MeasurePreserving (fun p : PauliJordan.Momentum => -p) volume volume :=
    Measure.measurePreserving_neg volume
  have hl := hmp.setLIntegral_comp_preimage_emb (Homeomorph.neg _).measurableEmbedding
    (fun p => ENNReal.ofReal (1 / (2 * onShellEnergy m hm p))) s
  rw [← hl]
  refine setLIntegral_congr_fun (measurable_neg hs) fun p _ => ?_
  have hω : onShellEnergy m hm (-p) = onShellEnergy m hm p := by
    unfold onShellEnergy; rw [norm_neg]
  rw [hω]

private def negMomPullback (m : ℝ) (hm : 0 < m) :
    OneParticleSpace m hm →ₗᵢ[ℂ] OneParticleSpace m hm :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun p : PauliJordan.Momentum => -p)
    (negMom_measurePreserving m hm)

private theorem conjugate_negMomPullback (m : ℝ) (hm : 0 < m) (w : OneParticleSpace m hm) :
    negMomPullback m hm (MassShellConjugation.conjugate m hm w) =
      MassShellConjugation.conjugate m hm (negMomPullback m hm w) := by
  have hmp := negMom_measurePreserving m hm
  let lhs : Lp ℂ 2 (massShellMeasure m hm) :=
    negMomPullback m hm (MassShellConjugation.conjugate m hm w)
  let rhs : Lp ℂ 2 (massShellMeasure m hm) :=
    MassShellConjugation.conjugate m hm (negMomPullback m hm w)
  change lhs = rhs
  apply Lp.ext
  filter_upwards [MassShellConjugation.conjugate_coeFn m hm (negMomPullback m hm w),
    Lp.coeFn_compMeasurePreserving (w : Lp ℂ 2 (massShellMeasure m hm)) hmp,
    Lp.coeFn_compMeasurePreserving
      (MassShellConjugation.conjugate m hm w : Lp ℂ 2 (massShellMeasure m hm)) hmp,
    hmp.quasiMeasurePreserving.ae_eq_comp (MassShellConjugation.conjugate_coeFn m hm w)]
      with p h1 h2 h3 h4
  exact (h3.trans (h4.trans (congrArg conj h2).symm)).trans h1.symm

private def timeRevOneParticle (m : ℝ) (hm : 0 < m) :
    AntiunitaryInvolution (OneParticleSpace m hm) where
  toFun u := MassShellConjugation.conjugate m hm (negMomPullback m hm u)
  antilinear α β u v := by
    rw [map_add, map_smul, map_smul, map_add, map_smulₛₗ, map_smulₛₗ]
  antiunitary u v := by
    rw [MassShellConjugation.conjugate_inner, LinearIsometry.inner_map_map]
  involution u := by
    rw [conjugate_negMomPullback, MassShellConjugation.conjugate_conjugate]
    have hmp := negMom_measurePreserving m hm
    let nu : Lp ℂ 2 (massShellMeasure m hm) := negMomPullback m hm u
    let lhs : Lp ℂ 2 (massShellMeasure m hm) := negMomPullback m hm (negMomPullback m hm u)
    let rhs : Lp ℂ 2 (massShellMeasure m hm) := u
    change lhs = rhs
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving nu hmp,
      hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving rhs hmp)] with p h1 h2
    have h2' : nu (-p) = rhs (-(-p)) := h2
    rw [neg_neg] at h2'
    exact h1.trans h2'

private theorem timeRevOneParticle_restriction (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    (timeRevOneParticle m hm).toFun (massShellRestriction m hm f) =
      massShellRestriction m hm (timeRevTestFn f) := by
  have hmp := negMom_measurePreserving m hm
  let lhs : Lp ℂ 2 (massShellMeasure m hm) :=
    MassShellConjugation.conjugate m hm (negMomPullback m hm (massShellRestriction m hm f))
  let rhs : Lp ℂ 2 (massShellMeasure m hm) := massShellRestriction m hm (timeRevTestFn f)
  let mf : Lp ℂ 2 (massShellMeasure m hm) := massShellRestriction m hm f
  let mfn : Lp ℂ 2 (massShellMeasure m hm) := negMomPullback m hm (massShellRestriction m hm f)
  change lhs = rhs
  apply Lp.ext
  filter_upwards [MassShellConjugation.conjugate_coeFn m hm
      (negMomPullback m hm (massShellRestriction m hm f)),
    Lp.coeFn_compMeasurePreserving mf hmp,
    hmp.quasiMeasurePreserving.ae_eq_comp (massShellRestrictionFn_memLp m hm f).coeFn_toLp,
    (massShellRestrictionFn_memLp m hm (timeRevTestFn f)).coeFn_toLp] with p h1 h2 h3 h4
  have h1' : lhs p = conj (mfn p) := h1
  have h2' : mfn p = mf (-p) := h2
  have h3' : mf (-p) = massShellRestrictionFn m hm f (-p) := h3
  have h4' : rhs p = massShellRestrictionFn m hm (timeRevTestFn f) p := h4
  rw [h1', h2', h3', h4']
  have hfun : (⇑(toComplexSchwartz (timeRevTestFn f)) : PauliJordan.Position → ℂ) =
      (⇑(toComplexSchwartz f)) ∘ timeRevPos := by
    funext x
    rfl
  unfold massShellRestrictionFn
  symm
  rw [SchwartzMap.fourierInv_coe, hfun, Real.fourierInv_comp_linearIsometry]
  have htr : timeRevPos (massShellEmbed m hm p) = -massShellEmbed m hm (-p) := by
    apply WithLp.ofLp_injective 2
    ext i
    have hω : onShellEnergy m hm (-p) = onShellEnergy m hm p := by
      unfold onShellEnergy; rw [norm_neg]
    fin_cases i <;> simp [timeRevPos, massShellEmbed, hω]
  rw [htr, ← SchwartzMap.fourierInv_coe, PauliJordan.inverseFourier_neg_eq_conj]

private theorem timeRevTestFn_xBoost (s : ℝ) (f : SchwartzSpace4) :
    timeRevTestFn (poincareActTestFn (poincBoost s) f) =
      poincareActTestFn (poincBoost (-s)) (timeRevTestFn f) := by
  ext x
  change poincareActTestFn (poincBoost s) f (timeRevPos x) =
    poincareActTestFn (poincBoost (-s)) (timeRevTestFn f) x
  rw [poincareActTestFn_eq_inverse, poincareActTestFn_eq_inverse]
  change f _ = f (timeRevPos _)
  congr 1
  apply WithLp.ofLp_injective 2
  have hinv_pos : (sl2c_to_lorentz (xBoost s))⁻¹ = sl2c_to_lorentz (xBoost (-s)) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← map_mul, ← xBoost_add, add_neg_cancel, xBoost_zero, map_one]
  have hinv_neg : (sl2c_to_lorentz (xBoost (-s)))⁻¹ = sl2c_to_lorentz (xBoost s) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← map_mul, ← xBoost_add, neg_add_cancel, xBoost_zero, map_one]
  change ((sl2c_to_lorentz (xBoost s))⁻¹).val.mulVec (WithLp.ofLp (timeRevPos x) - 0) =
    WithLp.ofLp (timeRevPos (WithLp.toLp 2 (((sl2c_to_lorentz (xBoost (-s)))⁻¹).val.mulVec
      (WithLp.ofLp x - 0))))
  rw [sub_zero, sub_zero, hinv_pos, hinv_neg]
  change lorentzAction (sl2c_to_lorentz (xBoost (-s))) (WithLp.ofLp (timeRevPos x)) =
    WithLp.ofLp (timeRevPos (WithLp.toLp 2 (lorentzAction (sl2c_to_lorentz (xBoost s))
      (WithLp.ofLp x))))
  rw [lorentzAction_xBoost, lorentzAction_xBoost]
  ext i
  fin_cases i <;> simp [timeRevPos, boostX, Real.cosh_neg, Real.sinh_neg]
  ring

private theorem timeRevOneParticle_xBoost (m : ℝ) (hm : 0 < m) (s : ℝ)
    (u : OneParticleSpace m hm) :
    (timeRevOneParticle m hm).toFun (poincareOneParticle m hm (poincBoost s) u) =
      poincareOneParticle m hm (poincBoost (-s)) ((timeRevOneParticle m hm).toFun u) := by
  let TR : OneParticleSpace m hm →L⋆[ℂ] OneParticleSpace m hm :=
    (MassShellConjugation.conjugate m hm).comp (negMomPullback m hm).toContinuousLinearMap
  let A : OneParticleSpace m hm →L⋆[ℂ] OneParticleSpace m hm :=
    TR.comp (poincareOneParticle m hm (poincBoost s)).toContinuousLinearMap
  let B : OneParticleSpace m hm →L⋆[ℂ] OneParticleSpace m hm :=
    (poincareOneParticle m hm (poincBoost (-s))).toContinuousLinearMap.comp TR
  have hdense : Dense (Submodule.span ℂ (Set.range (massShellRestriction m hm)) :
      Set (OneParticleSpace m hm)) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr (massShellRestriction_dense_span m hm)
  have hspan : Set.EqOn A B (Submodule.span ℂ (Set.range (massShellRestriction m hm)) :
      Set (OneParticleSpace m hm)) := by
    refine LinearMap.eqOn_span' (f := A.toLinearMap) (g := B.toLinearMap) ?_
    rintro _ ⟨f, rfl⟩
    change (timeRevOneParticle m hm).toFun
        (poincareOneParticle m hm (poincBoost s) (massShellRestriction m hm f)) =
      poincareOneParticle m hm (poincBoost (-s))
        ((timeRevOneParticle m hm).toFun (massShellRestriction m hm f))
    rw [poincareOneParticle_restriction, timeRevOneParticle_restriction,
      timeRevOneParticle_restriction, poincareOneParticle_restriction, timeRevTestFn_xBoost]
  exact congrFun (Continuous.ext_on hdense A.continuous B.continuous hspan) u

private def timeRevFock (m : ℝ) (hm : 0 < m) :
    AntiunitaryInvolution (ScalarFockSpace m hm) :=
  FockAntiunitary.involution (OneParticleSpace m hm) (timeRevOneParticle m hm)

private theorem timeRevFock_shiftedWedgeVN (m : ℝ) (hm : 0 < m) (a : ℝ) :
    antiunitaryConj (timeRevFock m hm) ''
        (shiftedWedgeVN m hm ![0, a, 0, 0] :
          Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) =
      (shiftedWedgeVN m hm ![0, a, 0, 0] :
        Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) := by
  let v : MinkowskiSpace := ![0, a, 0, 0]
  let J := timeRevFock m hm
  have hgen : antiunitaryConj J '' segalUnitaryGenerators
        (localizedOneParticle m hm (WithLp.ofLp ⁻¹' shiftedRindlerWedge v)) =
      segalUnitaryGenerators
        (localizedOneParticle m hm (WithLp.ofLp ⁻¹' shiftedRindlerWedge v)) := by
    have hsub : ∀ A ∈ antiunitaryConj J '' segalUnitaryGenerators
        (localizedOneParticle m hm (WithLp.ofLp ⁻¹' shiftedRindlerWedge v)),
        A ∈ segalUnitaryGenerators
          (localizedOneParticle m hm (WithLp.ofLp ⁻¹' shiftedRindlerWedge v)) := by
      rintro A ⟨B, ⟨w, ⟨f, hf, rfl⟩, t, rfl⟩, rfl⟩
      refine ⟨(timeRevOneParticle m hm).toFun (massShellRestriction m hm f), ?_, -t, ?_⟩
      · refine ⟨timeRevTestFn f, ?_, timeRevOneParticle_restriction m hm f⟩
        intro x hx
        rw [Function.mem_support] at hx
        have hmem := hf (show f (timeRevPos x) ≠ 0 from hx)
        change |timeRevPos x 0 - 0| < timeRevPos x 1 - a at hmem
        change |x 0 - 0| < x 1 - a
        simpa [timeRevPos] using hmem
      · ext Ψ
        change FockAntiunitary.lift _ (timeRevOneParticle m hm)
          (((segalUnitaryGroup (massShellRestriction m hm f)).U t).toClm
            (FockAntiunitary.lift _ (timeRevOneParticle m hm) Ψ)) = _
        rw [PhysProof.Physics.QFT.FreeField.CoherentStatesWeyl.lift_segalUnitaryGroup]
        have hll : FockAntiunitary.lift (OneParticleSpace m hm) (timeRevOneParticle m hm)
            (FockAntiunitary.lift (OneParticleSpace m hm) (timeRevOneParticle m hm) Ψ) = Ψ :=
          FockAntiunitary.lift_lift (OneParticleSpace m hm) (timeRevOneParticle m hm) Ψ
        rw [hll]
        rfl
    apply Set.Subset.antisymm hsub
    intro A hA
    refine ⟨antiunitaryConj J A, hsub _ ⟨A, hA, rfl⟩, antiunitaryConj_involutive J A⟩
  have hreg : antiunitaryConj J ''
        (regionAlgebra m hm (shiftedRindlerWedge v) :
          Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) =
      (regionAlgebra m hm (shiftedRindlerWedge v) :
        Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) := by
    let P : StarSubalgebra ℂ (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) :=
      { carrier := {A | antiunitaryConj J A ∈ regionAlgebra m hm (shiftedRindlerWedge v)}
        mul_mem' := fun {a b} ha hb => by
          change antiunitaryConj J (a * b) ∈ regionAlgebra m hm (shiftedRindlerWedge v)
          rw [antiunitaryConj_mul]
          exact mul_mem ha hb
        add_mem' := fun {a b} ha hb => by
          change antiunitaryConj J (a + b) ∈ regionAlgebra m hm (shiftedRindlerWedge v)
          have hadd : antiunitaryConj J (a + b) = antiunitaryConj J a + antiunitaryConj J b := by
            ext x
            change (antiunitaryEquiv J) (a (J.toFun x) + b (J.toFun x)) =
              (antiunitaryEquiv J) (a (J.toFun x)) + (antiunitaryEquiv J) (b (J.toFun x))
            exact (antiunitaryEquiv J).map_add _ _
          rw [hadd]
          exact add_mem ha hb
        algebraMap_mem' := fun c => by
          change antiunitaryConj J (algebraMap ℂ _ c) ∈ regionAlgebra m hm (shiftedRindlerWedge v)
          have hsc : antiunitaryConj J (algebraMap ℂ _ c) = algebraMap ℂ _ (star c) := by
            ext x
            rw [antiunitaryConj_apply, Algebra.algebraMap_eq_smul_one,
              Algebra.algebraMap_eq_smul_one]
            change (antiunitaryEquiv J) (c • J.toFun x) = star c • x
            rw [map_smulₛₗ, show (antiunitaryEquiv J) (J.toFun x) = x from J.involution x]
            rfl
          rw [hsc]
          exact algebraMap_mem _ _
        star_mem' := fun {a} ha => by
          change antiunitaryConj J (star a) ∈ regionAlgebra m hm (shiftedRindlerWedge v)
          rw [antiunitaryConj_star]
          exact star_mem ha }
    have hPcl : IsClosed (P : Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) :=
      (regionAlgebra_closed m hm (shiftedRindlerWedge v)).preimage (antiunitaryConj_continuous J)
    have hle : regionAlgebra m hm (shiftedRindlerWedge v) ≤ P :=
      StarSubalgebra.topologicalClosure_minimal
        (StarAlgebra.adjoin_le fun A hA =>
          StarSubalgebra.le_topologicalClosure _
            (StarAlgebra.subset_adjoin ℂ _ (hgen.subset ⟨A, hA, rfl⟩))) hPcl
    apply Set.Subset.antisymm
    · rintro _ ⟨T, hT, rfl⟩; exact hle hT
    · intro T hT; exact ⟨antiunitaryConj J T, hle hT, antiunitaryConj_involutive J T⟩
  change antiunitaryConj J '' Set.centralizer (Set.centralizer
      (regionAlgebra m hm (shiftedRindlerWedge v) :
        Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm))) =
    Set.centralizer (Set.centralizer
      (regionAlgebra m hm (shiftedRindlerWedge v) :
        Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)))
  rw [antiunitaryConj_centralizer, antiunitaryConj_centralizer, hreg]

theorem spatialShift_not_halfSided_neg (m : ℝ) (hm : 0 < m) (a : ℝ) (ha : 0 < a) :
    let v : MinkowskiSpace := ![0, a, 0, 0]
    shiftedWedgeVN m hm v ≤ wedgeVN m hm ∧
    shiftedWedgeVN m hm v ≠ wedgeVN m hm ∧
    ¬ ∀ t : ℝ, t ≤ 0 → ∀ x : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      x ∈ shiftedWedgeVN m hm v →
      (wedgeStandardModularData m hm).sigma t x ∈ shiftedWedgeVN m hm v := by
  intro v
  have hle : shiftedWedgeVN m hm v ≤ wedgeVN m hm := by
    have h0 : wedgeVN m hm = shiftedWedgeVN m hm 0 := by
      rw [shiftedWedgeVN, shiftedRindlerWedge_zero, wedgeVN]
    rw [h0]
    refine shiftedWedgeVN_le_of_subset m hm ?_
    change |(0 : ℝ) - 0| ≤ a - 0
    simpa [sub_zero] using ha.le
  have hne : shiftedWedgeVN m hm v ≠ wedgeVN m hm := by
    refine shiftedWedgeVN_ne_wedgeVN_of_boost_ne m hm (s := 1) ?_
    intro h0
    have hc := congrArg (fun x : MinkowskiSpace => x 0) h0
    rw [Pi.sub_apply] at hc
    change 0 - (Real.cosh 1 * 0 + Real.sinh 1 * a) = 0 at hc
    have hsinh : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
    nlinarith
  refine ⟨hle, hne, ?_⟩
  intro hneg
  let J := timeRevFock m hm
  have hJ_mem : ∀ x : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      x ∈ shiftedWedgeVN m hm v → antiunitaryConj J x ∈ shiftedWedgeVN m hm v := by
    intro x hx
    have hmem : antiunitaryConj J x ∈ antiunitaryConj J ''
        (shiftedWedgeVN m hm v : Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) :=
      ⟨x, hx, rfl⟩
    rwa [timeRevFock_shiftedWedgeVN m hm a] at hmem
  have hJ_unit : ∀ (t : ℝ) (ψ : ScalarFockSpace m hm),
      J.toFun ((wedgeStandardModularData m hm).D.unitary t ψ) =
        (wedgeStandardModularData m hm).D.unitary (-t) (J.toFun ψ) := by
    intro t ψ
    rw [bisognano_wichmann_modular_flow m hm t, bisognano_wichmann_modular_flow m hm (-t)]
    have hneg_t : -2 * Real.pi * (-t) = -(-2 * Real.pi * t) := by ring
    rw [hneg_t]
    exact FockAntiunitary.lift_secondQuantization _ _ _ _
      (timeRevOneParticle_xBoost m hm (-2 * Real.pi * t)) ψ
  have hJ_sigma : ∀ (t : ℝ) (x : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm),
      antiunitaryConj J ((wedgeStandardModularData m hm).sigma (-t) (antiunitaryConj J x)) =
        (wedgeStandardModularData m hm).sigma t x := by
    intro t x
    ext ψ
    change J.toFun ((wedgeStandardModularData m hm).D.unitary (-t)
        (J.toFun (x (J.toFun ((wedgeStandardModularData m hm).D.unitary (-(-t)) (J.toFun ψ)))))) =
      (wedgeStandardModularData m hm).D.unitary t
        (x ((wedgeStandardModularData m hm).D.unitary (-t) ψ))
    rw [hJ_unit (-t), neg_neg, J.involution, hJ_unit t, J.involution]
  have hinv : ∀ (t : ℝ) (x : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm),
      x ∈ shiftedWedgeVN m hm v →
      (wedgeStandardModularData m hm).sigma t x ∈ shiftedWedgeVN m hm v := by
    intro t x hx
    rcases le_total t 0 with ht | ht
    · exact hneg t ht x hx
    · have h1 : antiunitaryConj J x ∈ shiftedWedgeVN m hm v := hJ_mem x hx
      have h2 : (wedgeStandardModularData m hm).sigma (-t) (antiunitaryConj J x) ∈
          shiftedWedgeVN m hm v := hneg (-t) (by linarith) _ h1
      have h3 : antiunitaryConj J
          ((wedgeStandardModularData m hm).sigma (-t) (antiunitaryConj J x)) ∈
          shiftedWedgeVN m hm v := hJ_mem _ h2
      rwa [hJ_sigma t x] at h3
  exact hne (eq_of_modular_invariant_of_cyclic (wedgeStandardModularData m hm)
    (shiftedWedgeVN m hm v) hle (shiftedWedgeVN_vacuum_cyclic' m hm v) hinv)

end FreeScalarWedgeExample

section BorchersArakiZsidoMain

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def standardJInvolution (S : StandardModularData H) : AntiunitaryInvolution H where
  toFun := S.J
  antilinear α β x y := by
    rw [map_add, map_smulₛₗ, map_smulₛₗ]
  antiunitary x y := by
    rw [antiunitary_inner S.J x y, Complex.star_def, inner_conj_symm]
  involution := S.conjugation

private def jConjCalculus (S : StandardModularData H) : RealSpectralCalculus H where
  calculus :=
    { toFun := fun f => S.jConjugate (S.D.calculus (star f))
      map_one' := by
        rw [star_one, map_one]
        ext x; simp [S.jConjugate_apply, S.conjugation x]
      map_mul' := fun f g => by
        have hsm : star (f * g) = star f * star g := by
          ext u; simp
        rw [hsm, map_mul]
        exact antiunitaryConj_mul (standardJInvolution S) _ _
      map_zero' := by
        rw [star_zero, map_zero]
        ext x; simp [S.jConjugate_apply]
      map_add' := fun f g => by
        rw [star_add, map_add]
        ext x; simp [S.jConjugate_apply]
      commutes' := fun c => by
        have hsc : star (algebraMap ℂ (BoundedContinuousFunction ℝ ℂ) c) =
            algebraMap ℂ (BoundedContinuousFunction ℝ ℂ) (starRingEnd ℂ c) := by
          ext u; simp
        rw [hsc, AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one,
          Algebra.algebraMap_eq_smul_one]
        ext x
        simp [S.jConjugate_apply, map_smulₛₗ, S.conjugation x]
      map_star' := fun f => by
        rw [star_star]
        have h := antiunitaryConj_star (standardJInvolution S) (S.D.calculus (star f))
        change S.jConjugate (star (S.D.calculus (star f))) =
          star (S.jConjugate (S.D.calculus (star f))) at h
        rw [← map_star, star_star] at h
        exact h }
  nondegenerate := by
    rw [dense_iff_closure_eq]
    ext y
    simp only [Set.mem_univ, iff_true]
    have hmem : S.J y ∈ closure {h : H | ∃ f : BoundedContinuousFunction ℝ ℂ,
        HasCompactSupport (f : ℝ → ℂ) ∧ ∃ k : H, S.D.calculus f k = h} := by
      rw [S.D.nondegenerate.closure_eq]; trivial
    have him := (S.J.continuous.tendsto (S.J y))
    rw [mem_closure_iff_seq_limit] at hmem ⊢
    obtain ⟨u, hu, hut⟩ := hmem
    refine ⟨fun n => S.J (u n), fun n => ?_, ?_⟩
    · rcases hu n with ⟨f, hf, k, hfk⟩
      refine ⟨star f, ?_, S.J k, ?_⟩
      · refine hf.mono (Function.support_subset_iff.mpr fun t ht h0 => ht ?_)
        change star (f t) = 0
        rw [h0, star_zero]
      · change S.J (S.D.calculus (star (star f)) (S.J (S.J k))) = S.J (u n)
        rw [star_star, S.conjugation k, hfk]
    · have hcomp := him.comp hut
      rw [S.conjugation y] at hcomp
      exact hcomp

private theorem standardModularData_J_comm_unitary'
    (S : StandardModularData H) (t : ℝ) (x : H) :
    S.J (S.D.unitary t x) = S.D.unitary t (S.J x) := by
  have hhg : ∀ u v : H,
      (u, v) ∈ (jConjCalculus S).halfGraph ↔ (S.J u, S.J v) ∈ S.D.halfGraph := by
    intro u v
    have hreal_cut (n : ℕ) : star (halfExponentialCutoff n) = halfExponentialCutoff n := by
      ext r
      change star ((Real.exp (min (n : ℝ) r / 2) : ℝ) : ℂ) =
        ((Real.exp (min (n : ℝ) r / 2) : ℝ) : ℂ)
      rw [Complex.star_def, Complex.conj_ofReal]
    have hfun : (fun n : ℕ => (jConjCalculus S).calculus (halfExponentialCutoff n) u) =
        fun n => S.J (S.D.calculus (halfExponentialCutoff n) (S.J u)) := by
      funext n
      change S.J (S.D.calculus (star (halfExponentialCutoff n)) (S.J u)) = _
      rw [hreal_cut n]
    change Tendsto (fun n : ℕ => (jConjCalculus S).calculus (halfExponentialCutoff n) u)
        atTop (𝓝 v) ↔
      Tendsto (fun n : ℕ => S.D.calculus (halfExponentialCutoff n) (S.J u))
        atTop (𝓝 (S.J v))
    rw [hfun]
    constructor
    · intro h
      have h' := (S.J.continuous.tendsto v).comp h
      refine h'.congr fun n => ?_
      change S.J (S.J (S.D.calculus (halfExponentialCutoff n) (S.J u))) = _
      exact S.conjugation _
    · intro h
      have h' := (S.J.continuous.tendsto (S.J v)).comp h
      rw [S.conjugation v] at h'
      exact h'
  let SJ : StandardModularData H :=
    { M := S.M.commutant
      xi := S.xi
      norm_xi := S.norm_xi
      cyclic := commutant_cyclic S.M S.xi S.separating
      separating := S.commutant_separating
      D := jConjCalculus S
      J := S.J
      conjugation := S.conjugation
      tomita_graph := by
        rw [S.commutant_tomita_graph]
        ext p
        change (S.J p.1, p.2) ∈ S.D.halfGraph ↔
          ∃ q, (p.1, q) ∈ (jConjCalculus S).halfGraph ∧ p.2 = S.J q
        simp_rw [hhg]
        constructor
        · intro hp
          refine ⟨S.J p.2, ?_, (S.conjugation p.2).symm⟩
          rwa [S.conjugation p.2]
        · rintro ⟨q, hq, heq⟩
          rwa [heq] }
  have heq := standardModularData_unitary_eq SJ S.commutantData rfl rfl (-t)
  have hstar_char : star (spectralCharacter (-t)) = spectralCharacter t := by
    ext u
    change star (Complex.exp (((-t * u : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (((t * u : ℝ) : ℂ) * Complex.I)
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  change S.jConjugate (S.D.calculus (star (spectralCharacter (-t)))) =
    S.D.reverse.unitary (-t) at heq
  rw [hstar_char, S.D.reverse_unitary, neg_neg] at heq
  have hx := congrArg (fun T : H →L[ℂ] H => T (S.J x)) heq
  rw [S.jConjugate_apply, S.conjugation x] at hx
  exact hx

private theorem standardModularData_nontrivial (S : StandardModularData H) : Nontrivial H :=
  ⟨⟨S.xi, 0, fun h => by
    have h1 := S.norm_xi
    rw [h, norm_zero] at h1
    norm_num at h1⟩⟩

private def modularPVM (S : StandardModularData H) : BorelPVM H :=
  letI : Nontrivial H := standardModularData_nontrivial S
  stoneSpectralPVMB (stonesEquivB.symm S.D.toUnitaryGroup)

private theorem modularPVM_stoneGroup_eq (S : StandardModularData H) :
    BorelPVM.stoneGroupB (modularPVM S) = S.D.toUnitaryGroup := by
  have : Nontrivial H := standardModularData_nontrivial S
  exact stonesEquivB.apply_symm_apply S.D.toUnitaryGroup

private theorem modularPVM_unitary_eq (S : StandardModularData H) (t : ℝ) :
    (borelRealSpectralCalculus (modularPVM S)).unitary t = S.D.unitary t := by
  rw [borelRealSpectralCalculus_unitary_eq, modularPVM_stoneGroup_eq S]
  rfl

private theorem modularPVM_D_eq (S : StandardModularData H) :
    S.D = borelRealSpectralCalculus (modularPVM S) := by
  have hcalc := realSpectralCalculus_eq_of_unitary_eq' S.D
    (borelRealSpectralCalculus (modularPVM S)) (fun t => (modularPVM_unitary_eq S t).symm)
  cases hD : S.D
  change RealSpectralCalculus.mk _ _ = RealSpectralCalculus.mk _ _
  congr 1
  ext f x
  exact congrArg (fun T : H →L[ℂ] H => T x) (by simpa [hD, borelRealSpectralCalculus] using hcalc f)

private theorem proj_Icc_tendsto_self' (E : BorelPVM H) (x : H) :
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

private def specExpFun (R : ℕ) (w : ℂ) (u : ℝ) : ℂ :=
  (Icc (-(R : ℝ)) R).indicator (fun _ => (1 : ℂ)) u * Complex.exp (w * (u : ℂ))

private theorem specExpFun_measurable (R : ℕ) (w : ℂ) : Measurable (specExpFun R w) :=
  (measurable_const.indicator measurableSet_Icc).mul (by fun_prop)

private theorem specExpFun_norm_le (R : ℕ) (w : ℂ) (u : ℝ) :
    ‖specExpFun R w u‖ ≤ Real.exp (|w.re| * (R : ℝ)) := by
  by_cases hu : u ∈ Icc (-(R : ℝ)) R
  · rw [specExpFun, indicator_of_mem hu, one_mul, Complex.norm_exp]
    have hre : (w * (u : ℂ)).re = w.re * u := by simp
    rw [hre]
    apply Real.exp_le_exp.mpr
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr hu) (abs_nonneg _))
  · rw [specExpFun, indicator_of_notMem hu, zero_mul, norm_zero]
    exact (Real.exp_pos _).le

private def specExp (E : BorelPVM H) (R : ℕ) (w : ℂ) : H →L[ℂ] H :=
  BorelPVM.offDiagOpB E (specExpFun R w) (specExpFun_measurable R w) (specExpFun_norm_le R w)

private theorem specExp_norm_le (E : BorelPVM H) (R : ℕ) (w : ℂ) :
    ‖specExp E R w‖ ≤ Real.exp (|w.re| * (R : ℝ)) :=
  BorelPVM.norm_offDiagOpB_le_sharp E (specExpFun R w) (specExpFun_measurable R w)
    (specExpFun_norm_le R w)

private theorem specExp_mul (E : BorelPVM H) (R : ℕ) (w₁ w₂ : ℂ) :
    specExp E R w₁ * specExp E R w₂ = specExp E R (w₁ + w₂) := by
  change (BorelPVM.offDiagOpB E (specExpFun R w₁) _ _).comp
      (BorelPVM.offDiagOpB E (specExpFun R w₂) _ _) = _
  rw [BorelPVM.offDiagOpB_mul E _ _ _ _ _ _
    ((specExpFun_measurable R w₂).mul (specExpFun_measurable R w₁))
    (Cp := Real.exp (|w₂.re| * (R : ℝ)) * Real.exp (|w₁.re| * (R : ℝ)))
    (fun u => by
      rw [norm_mul]
      exact mul_le_mul (specExpFun_norm_le R w₂ u) (specExpFun_norm_le R w₁ u)
        (norm_nonneg _) (Real.exp_pos _).le)]
  refine BorelPVM.offDiagOpB_congr E (funext fun u => ?_) _ _ _ _
  by_cases hu : u ∈ Icc (-(R : ℝ)) R
  · simp only [specExpFun, indicator_of_mem hu, one_mul, ← Complex.exp_add]
    congr 1; ring
  · simp [specExpFun, indicator_of_notMem hu]

private theorem specExp_star (E : BorelPVM H) (R : ℕ) (w : ℂ) :
    star (specExp E R w) = specExp E R (starRingEnd ℂ w) := by
  rw [ContinuousLinearMap.star_eq_adjoint, specExp, BorelPVM.offDiagOpB_adjoint]
  refine BorelPVM.offDiagOpB_congr E (funext fun u => ?_) _ _ _ _
  by_cases hu : u ∈ Icc (-(R : ℝ)) R
  · simp only [specExpFun, indicator_of_mem hu, one_mul, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal]
  · simp [specExpFun, indicator_of_notMem hu]

private theorem specExp_I_mul_real (E : BorelPVM H) (R : ℕ) (s : ℝ) :
    specExp E R (Complex.I * (s : ℂ)) =
      (E.proj (Icc (-(R : ℝ)) R) measurableSet_Icc).toClm *
        (borelRealSpectralCalculus E).unitary s := by
  change specExp E R (Complex.I * (s : ℂ)) =
    ((E.proj (Icc (-(R : ℝ)) R) measurableSet_Icc).toClm).comp
      (BorelPVM.offDiagOpB E (spectralCharacter s) (spectralCharacter s).continuous.measurable
        (spectralCharacter s).norm_coe_le_norm)
  rw [BorelPVM.offDiagOpB_proj_left_of E (spectralCharacter s)
    (spectralCharacter s).continuous.measurable (spectralCharacter s).norm_coe_le_norm
    measurableSet_Icc
    ((measurable_const.indicator measurableSet_Icc).mul
      (spectralCharacter s).continuous.measurable)
    (fun u => by
      by_cases hu : u ∈ Icc (-(R : ℝ)) R
      · simp only [indicator_of_mem hu, one_mul]
        exact (spectralCharacter s).norm_coe_le_norm u
      · simp only [indicator_of_notMem hu, zero_mul, norm_zero]
        exact norm_nonneg _)]
  refine BorelPVM.offDiagOpB_congr E (funext fun u => ?_) _ _ _ _
  by_cases hu : u ∈ Icc (-(R : ℝ)) R
  · simp only [specExpFun, indicator_of_mem hu, one_mul]
    change Complex.exp (Complex.I * (s : ℂ) * (u : ℂ)) =
      Complex.exp (((s * u : ℝ) : ℂ) * Complex.I)
    congr 1; push_cast; ring
  · simp [specExpFun, indicator_of_notMem hu]

private theorem specExp_proj_left (E : BorelPVM H) {R₁ R₂ : ℕ} (hR : R₁ ≤ R₂) (w : ℂ) :
    (E.proj (Icc (-(R₁ : ℝ)) R₁) measurableSet_Icc).toClm * specExp E R₂ w = specExp E R₁ w := by
  change ((E.proj (Icc (-(R₁ : ℝ)) R₁) measurableSet_Icc).toClm).comp
      (specExp E R₂ w) = specExp E R₁ w
  rw [specExp, BorelPVM.offDiagOpB_proj_left_of E _ (specExpFun_measurable R₂ w)
    (specExpFun_norm_le R₂ w) measurableSet_Icc
    ((measurable_const.indicator measurableSet_Icc).mul (specExpFun_measurable R₂ w))
    (fun u => by
      by_cases hu : u ∈ Icc (-(R₁ : ℝ)) R₁
      · simp only [indicator_of_mem hu, one_mul]; exact specExpFun_norm_le R₂ w u
      · simp only [indicator_of_notMem hu, zero_mul, norm_zero]; exact (Real.exp_pos _).le)]
  refine BorelPVM.offDiagOpB_congr E (funext fun u => ?_) _ _ _ _
  by_cases hu : u ∈ Icc (-(R₁ : ℝ)) R₁
  · have hu2 : u ∈ Icc (-(R₂ : ℝ)) R₂ :=
      ⟨by linarith [Nat.cast_le (α := ℝ).mpr hR, hu.1], hu.2.trans (Nat.cast_le.mpr hR)⟩
    simp [specExpFun, indicator_of_mem hu, indicator_of_mem hu2]
  · simp [specExpFun, indicator_of_notMem hu]

private theorem specExp_proj_right (E : BorelPVM H) {R₁ R₂ : ℕ} (hR : R₁ ≤ R₂) (w : ℂ) :
    specExp E R₂ w * (E.proj (Icc (-(R₁ : ℝ)) R₁) measurableSet_Icc).toClm = specExp E R₁ w := by
  have h1 := congrArg star (specExp_proj_left E hR (starRingEnd ℂ w))
  rw [star_mul, specExp_star, specExp_star, starRingEnd_self_apply] at h1
  have hp : star (E.proj (Icc (-(R₁ : ℝ)) R₁) measurableSet_Icc).toClm =
      (E.proj (Icc (-(R₁ : ℝ)) R₁) measurableSet_Icc).toClm := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    ext y
    apply ext_inner_left ℂ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact (E.proj (Icc (-(R₁ : ℝ)) R₁) measurableSet_Icc).self_adjoint x y
  rwa [hp] at h1

private theorem specExp_halfGraph (E : BorelPVM H) (R : ℕ) (w : ℂ) (x : H) :
    (specExp E R w x, specExp E R (w + 1 / 2) x) ∈ (borelRealSpectralCalculus E).halfGraph := by
  have h1 := proj_Icc_mem_halfGraph E R (specExp E R w x)
  have hpl : (E.proj (Icc (-(R : ℝ)) R) measurableSet_Icc).toClm (specExp E R w x) =
      specExp E R w x :=
    congrArg (fun T : H →L[ℂ] H => T x) (specExp_proj_left E (le_refl R) w)
  have hpr : (E.proj (Icc (-(R : ℝ)) R) measurableSet_Icc).toClm
      ((borelRealSpectralCalculus E).calculus (halfExponentialCutoff R) (specExp E R w x)) =
      specExp E R (w + 1 / 2) x := by
    change (((E.proj (Icc (-(R : ℝ)) R) measurableSet_Icc).toClm.comp
        (BorelPVM.offDiagOpB E (halfExponentialCutoff R)
          (halfExponentialCutoff R).continuous.measurable
          (halfExponentialCutoff R).norm_coe_le_norm)).comp (specExp E R w)) x = _
    have hm_cut : Measurable (fun u =>
        (Icc (-(R : ℝ)) R).indicator (fun _ => (1 : ℂ)) u * halfExponentialCutoff R u) :=
      (measurable_const.indicator measurableSet_Icc).mul
        (halfExponentialCutoff R).continuous.measurable
    have hb_cut : ∀ u, ‖(Icc (-(R : ℝ)) R).indicator (fun _ => (1 : ℂ)) u *
        halfExponentialCutoff R u‖ ≤ ‖halfExponentialCutoff R‖ := fun u => by
      by_cases hu : u ∈ Icc (-(R : ℝ)) R
      · simp only [indicator_of_mem hu, one_mul]
        exact (halfExponentialCutoff R).norm_coe_le_norm u
      · simp only [indicator_of_notMem hu, zero_mul, norm_zero]
        exact norm_nonneg _
    rw [BorelPVM.offDiagOpB_proj_left_of E (halfExponentialCutoff R)
      (halfExponentialCutoff R).continuous.measurable
      (halfExponentialCutoff R).norm_coe_le_norm measurableSet_Icc hm_cut hb_cut]
    have heq_half : BorelPVM.offDiagOpB E
        (fun u => (Icc (-(R : ℝ)) R).indicator (fun _ => (1 : ℂ)) u * halfExponentialCutoff R u)
        hm_cut hb_cut = specExp E R (1 / 2) := by
      refine BorelPVM.offDiagOpB_congr E (funext fun u => ?_) hm_cut hb_cut
        (specExpFun_measurable R (1 / 2)) (specExpFun_norm_le R (1 / 2))
      by_cases hu : u ∈ Icc (-(R : ℝ)) R
      · simp only [specExpFun, indicator_of_mem hu, one_mul]
        change (Real.exp (min (R : ℝ) u / 2) : ℂ) = Complex.exp ((1 / 2 : ℂ) * (u : ℂ))
        rw [min_eq_right hu.2, Complex.ofReal_exp]
        congr 1; push_cast; ring
      · simp [specExpFun, indicator_of_notMem hu]
    rw [heq_half]
    have hmul : (specExp E R (1 / 2)).comp (specExp E R w) = specExp E R (w + 1 / 2) := by
      change specExp E R (1 / 2) * specExp E R w = specExp E R (w + 1 / 2)
      rw [specExp_mul, add_comm]
    exact congrArg (fun T : H →L[ℂ] H => T x) hmul
  rwa [hpl, hpr] at h1

private theorem differentiable_specExp (E : BorelPVM H) (R : ℕ) :
    Differentiable ℂ (specExp E R) := by
  intro w
  let df : ℝ → ℂ := fun u => (u : ℂ) * specExpFun R w u
  have hmdf : Measurable df := Complex.measurable_ofReal.mul (specExpFun_measurable R w)
  have hbdf : ∀ u : ℝ, ‖df u‖ ≤ (R : ℝ) * Real.exp (|w.re| * (R : ℝ)) := fun u => by
    by_cases hu : u ∈ Icc (-(R : ℝ)) R
    · dsimp [df]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (abs_le.mpr hu) (specExpFun_norm_le R w u) (norm_nonneg _)
        (Nat.cast_nonneg R)
    · simp only [df, specExpFun, indicator_of_notMem hu, zero_mul, mul_zero, norm_zero]
      positivity
  let Dop : H →L[ℂ] H := BorelPVM.offDiagOpB E df hmdf hbdf
  refine (hasDerivAt_iff_isLittleO.mpr ?_).differentiableAt (f' := Dop)
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  let δ : ℝ := min (1 / ((R : ℝ) + 1)) (c / (((R : ℝ) + 1) ^ 2 * Real.exp (|w.re| * (R : ℝ)) + 1))
  have hδpos : 0 < δ := by
    dsimp [δ]
    exact lt_min (by positivity) (by positivity)
  filter_upwards [Metric.ball_mem_nhds w hδpos] with w' hw'
  have hdist : ‖w' - w‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw'
  set h : ℂ := w' - w
  have hw'_eq : w' = w + h := by simp [h]
  have hh1 : ‖h‖ * (R : ℝ) ≤ 1 := by
    have hlt : ‖h‖ < 1 / ((R : ℝ) + 1) := hdist.trans_le (min_le_left _ _)
    have hpos : (0 : ℝ) < (R : ℝ) + 1 := by positivity
    have hmul : ‖h‖ * ((R : ℝ) + 1) ≤ 1 := (le_div_iff₀ hpos).mp hlt.le
    nlinarith [norm_nonneg h]
  let rem : ℝ → ℂ := fun u => specExpFun R w' u - specExpFun R w u - h * df u
  have hmrem : Measurable rem :=
    ((specExpFun_measurable R w').sub (specExpFun_measurable R w)).sub (measurable_const.mul hmdf)
  have hbrem : ∀ u : ℝ, ‖rem u‖ ≤
      ((R : ℝ) ^ 2 * Real.exp (|w.re| * (R : ℝ))) * ‖h‖ ^ 2 := fun u => by
    by_cases hu : u ∈ Icc (-(R : ℝ)) R
    · have hfac : rem u = Complex.exp (w * (u : ℂ)) *
          (Complex.exp (h * (u : ℂ)) - 1 - h * (u : ℂ)) := by
        simp only [rem, df, specExpFun, indicator_of_mem hu, one_mul, hw'_eq, add_mul,
          Complex.exp_add]
        ring
      rw [hfac, norm_mul]
      have hhu : ‖h * (u : ℂ)‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (abs_le.mpr hu) (norm_nonneg h)).trans hh1
      have hbd := Complex.exp_bound hhu (by decide : 0 < 2)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at hbd
      have hsub_eq : Complex.exp (h * (u : ℂ)) - 1 - h * (u : ℂ) =
          Complex.exp (h * (u : ℂ)) - (1 + h * (u : ℂ)) := by ring
      rw [hsub_eq]
      have hbd' : ‖Complex.exp (h * (u : ℂ)) - (1 + h * (u : ℂ))‖ ≤ ‖h * (u : ℂ)‖ ^ 2 := by
        refine hbd.trans ?_
        have h34 : ((2 : ℕ).succ : ℝ) / ((2 : ℝ) * 2) ≤ 1 := by norm_num
        nlinarith [sq_nonneg ‖h * (u : ℂ)‖]
      have hu2 : ‖h * (u : ℂ)‖ ^ 2 ≤ (R : ℝ) ^ 2 * ‖h‖ ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hu) 2) (sq_nonneg _)
      have hexp : ‖Complex.exp (w * (u : ℂ))‖ ≤ Real.exp (|w.re| * (R : ℝ)) := by
        have h' := specExpFun_norm_le R w u
        simpa [specExpFun, indicator_of_mem hu] using h'
      calc
        ‖Complex.exp (w * (u : ℂ))‖ * ‖Complex.exp (h * (u : ℂ)) - (1 + h * (u : ℂ))‖ ≤
            Real.exp (|w.re| * (R : ℝ)) * ((R : ℝ) ^ 2 * ‖h‖ ^ 2) :=
          mul_le_mul hexp (hbd'.trans hu2) (norm_nonneg _) (Real.exp_pos _).le
        _ = (R : ℝ) ^ 2 * Real.exp (|w.re| * (R : ℝ)) * ‖h‖ ^ 2 := by ring
    · simp only [rem, df, specExpFun, indicator_of_notMem hu, zero_mul, mul_zero, sub_self,
        norm_zero]
      positivity
  have hdiff_op : specExp E R w' - specExp E R w - h • Dop =
      BorelPVM.offDiagOpB E rem hmrem hbrem := by
    have h1 := BorelPVM.offDiagOpB_sub E (specExpFun R w') (specExpFun R w)
      (specExpFun_measurable R w') (specExpFun_norm_le R w')
      (specExpFun_measurable R w) (specExpFun_norm_le R w)
      ((specExpFun_measurable R w').sub (specExpFun_measurable R w))
      (Cs := Real.exp (|w'.re| * (R : ℝ)) + Real.exp (|w.re| * (R : ℝ)))
      (fun u => (norm_sub_le _ _).trans
        (add_le_add (specExpFun_norm_le R w' u) (specExpFun_norm_le R w u)))
    have h2 := BorelPVM.offDiagOpB_const_smul E h df hmdf hbdf
      (measurable_const.mul hmdf)
      (Cs := ‖h‖ * ((R : ℝ) * Real.exp (|w.re| * (R : ℝ))))
      (fun u => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hbdf u) (norm_nonneg h))
    have h3 := BorelPVM.offDiagOpB_sub E (fun u => specExpFun R w' u - specExpFun R w u)
      (fun u => h • df u)
      ((specExpFun_measurable R w').sub (specExpFun_measurable R w))
      (fun u => (norm_sub_le _ _).trans
        (add_le_add (specExpFun_norm_le R w' u) (specExpFun_norm_le R w u)))
      (measurable_const.mul hmdf)
      (fun u => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hbdf u) (norm_nonneg h))
      hmrem hbrem
    change specExp E R w' - specExp E R w - h • Dop = _
    rw [specExp, specExp, ← h1, ← h2, ← h3]
    exact BorelPVM.offDiagOpB_congr E (funext fun _ => rfl) _ _ hmrem hbrem
  rw [hdiff_op]
  refine (BorelPVM.norm_offDiagOpB_le_sharp E rem hmrem hbrem).trans ?_
  have hlt2 : ‖h‖ ≤ c / (((R : ℝ) + 1) ^ 2 * Real.exp (|w.re| * (R : ℝ)) + 1) :=
    hdist.le.trans (min_le_right _ _)
  have hden_pos : 0 < ((R : ℝ) + 1) ^ 2 * Real.exp (|w.re| * (R : ℝ)) + 1 := by positivity
  have hcoeff : ((R : ℝ) ^ 2 * Real.exp (|w.re| * (R : ℝ))) * ‖h‖ ≤ c := by
    have hle1 : (R : ℝ) ^ 2 * Real.exp (|w.re| * (R : ℝ)) ≤
        ((R : ℝ) + 1) ^ 2 * Real.exp (|w.re| * (R : ℝ)) + 1 := by
      have hsq : (R : ℝ) ^ 2 ≤ ((R : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) R]
      have hexp := (Real.exp_pos (|w.re| * (R : ℝ))).le
      nlinarith
    have hmul := (le_div_iff₀ hden_pos).mp hlt2
    calc
      (R : ℝ) ^ 2 * Real.exp (|w.re| * (R : ℝ)) * ‖h‖ ≤
          (((R : ℝ) + 1) ^ 2 * Real.exp (|w.re| * (R : ℝ)) + 1) * ‖h‖ :=
        mul_le_mul_of_nonneg_right hle1 (norm_nonneg h)
      _ ≤ c := by linarith
  calc
    (R : ℝ) ^ 2 * Real.exp (|w.re| * (R : ℝ)) * ‖h‖ ^ 2 =
        ((R : ℝ) ^ 2 * Real.exp (|w.re| * (R : ℝ)) * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg h)

private theorem halfGraph_M_of_N (I : HalfSidedModularInclusion H) {u q : H}
    (huq : (u, q) ∈ I.modN.D.halfGraph) :
    (u, I.modM.J (I.modN.J q)) ∈ I.modM.D.halfGraph := by
  have hmemN : (u, I.modN.J q) ∈ closure {p : H × H | ∃ a : H →L[ℂ] H,
      a ∈ I.N ∧ p = (a I.xi, (star a) I.xi)} := by
    change (u, I.modN.J q) ∈ closure {p : H × H | ∃ a : H →L[ℂ] H,
      a ∈ I.modN.M ∧ p = (a I.modN.xi, (star a) I.modN.xi)}
    rw [I.modN.tomita_graph]
    exact ⟨q, huq, rfl⟩
  have hsub : {p : H × H | ∃ a : H →L[ℂ] H, a ∈ I.N ∧ p = (a I.xi, (star a) I.xi)} ⊆
      {p : H × H | ∃ a : H →L[ℂ] H, a ∈ I.M ∧ p = (a I.xi, (star a) I.xi)} := by
    rintro p ⟨a, ha, rfl⟩
    exact ⟨a, I.subalgebra ha, rfl⟩
  have hmemM : (u, I.modN.J q) ∈ closure {p : H × H | ∃ a : H →L[ℂ] H,
      a ∈ I.modM.M ∧ p = (a I.modM.xi, (star a) I.modM.xi)} :=
    closure_mono hsub hmemN
  rw [I.modM.tomita_graph] at hmemM
  rcases hmemM with ⟨q', hq', heq⟩
  have hq'eq : q' = I.modM.J (I.modN.J q) := by
    have h1 := congrArg I.modM.J heq
    rw [I.modM.conjugation q'] at h1
    exact h1.symm
  rwa [← hq'eq]

private def hsmiApproxF (I : HalfSidedModularInclusion H) (R : ℕ) (y x : H) (z : ℂ) : ℂ :=
  inner ℂ y (specExp (modularPVM I.modM) R (Complex.I * z)
    (specExp (modularPVM I.modN) R (-Complex.I * z) x))

private theorem hsmiApproxF_differentiable (I : HalfSidedModularInclusion H) (R : ℕ) (y x : H) :
    Differentiable ℂ (hsmiApproxF I R y x) := by
  have hM : Differentiable ℂ (fun z : ℂ => specExp (modularPVM I.modM) R (Complex.I * z)) :=
    (differentiable_specExp (modularPVM I.modM) R).comp (differentiable_id.const_mul Complex.I)
  have hN : Differentiable ℂ (fun z : ℂ => specExp (modularPVM I.modN) R (-Complex.I * z) x) :=
    ((differentiable_specExp (modularPVM I.modN) R).comp
      (differentiable_id.const_mul (-Complex.I))).clm_apply (differentiable_const x)
  have hvec : Differentiable ℂ (fun z : ℂ =>
      specExp (modularPVM I.modM) R (Complex.I * z)
        (specExp (modularPVM I.modN) R (-Complex.I * z) x)) := hM.clm_apply hN
  exact (innerSL ℂ y).differentiable.comp hvec

private theorem hsmiApproxF_real (I : HalfSidedModularInclusion H) (R : ℕ) (y x : H) (s : ℝ) :
    hsmiApproxF I R y x (s : ℂ) =
      inner ℂ ((modularPVM I.modM).proj (Icc (-(R : ℝ)) R) measurableSet_Icc |>.toClm y)
        (I.modM.D.unitary s (I.modN.D.unitary (-s)
          (((modularPVM I.modN).proj (Icc (-(R : ℝ)) R) measurableSet_Icc).toClm x))) := by
  unfold hsmiApproxF
  have hneg : -Complex.I * (s : ℂ) = Complex.I * ((-s : ℝ) : ℂ) := by push_cast; ring
  rw [hneg, specExp_I_mul_real, specExp_I_mul_real, modularPVM_unitary_eq, modularPVM_unitary_eq]
  change inner ℂ y (((modularPVM I.modM).proj (Icc (-(R : ℝ)) R) measurableSet_Icc).toClm
      (I.modM.D.unitary s (((modularPVM I.modN).proj (Icc (-(R : ℝ)) R) measurableSet_Icc).toClm
        (I.modN.D.unitary (-s) x)))) = _
  rw [← ((modularPVM I.modM).proj (Icc (-(R : ℝ)) R) measurableSet_Icc).self_adjoint]
  congr 2
  have hcomm :
      ((modularPVM I.modN).proj (Icc (-(R : ℝ)) R) measurableSet_Icc).toClm.comp
        (I.modN.D.unitary (-s)) =
      (I.modN.D.unitary (-s)).comp
        ((modularPVM I.modN).proj (Icc (-(R : ℝ)) R) measurableSet_Icc).toClm := by
    rw [← modularPVM_unitary_eq I.modN (-s)]
    exact BorelPVM.offDiagOpB_commutes_proj (modularPVM I.modN) (spectralCharacter (-s))
      (spectralCharacter (-s)).continuous.measurable (spectralCharacter (-s)).norm_coe_le_norm
      measurableSet_Icc
  exact congrArg (fun T : H →L[ℂ] H => T x) hcomm

private theorem hsmiApproxF_lower (I : HalfSidedModularInclusion H) (R : ℕ) (y x : H) (s : ℝ) :
    hsmiApproxF I R y x ((s : ℂ) - (1 / 2 : ℂ) * Complex.I) =
      inner ℂ ((modularPVM I.modM).proj (Icc (-(R : ℝ)) R) measurableSet_Icc |>.toClm y)
        (I.modM.J (I.modM.D.unitary s (I.modN.D.unitary (-s) (I.modN.J
          (((modularPVM I.modN).proj (Icc (-(R : ℝ)) R) measurableSet_Icc).toClm x))))) := by
  unfold hsmiApproxF
  have hargM : Complex.I * ((s : ℂ) - (1 / 2 : ℂ) * Complex.I) =
      Complex.I * (s : ℂ) + 1 / 2 := by
    linear_combination -(1 / 2 : ℂ) * Complex.I_sq
  have hargN : -Complex.I * ((s : ℂ) - (1 / 2 : ℂ) * Complex.I) =
      Complex.I * ((-s : ℝ) : ℂ) - 1 / 2 := by
    push_cast
    linear_combination (1 / 2 : ℂ) * Complex.I_sq
  rw [hargM, hargN]
  let u : H := specExp (modularPVM I.modN) R (Complex.I * ((-s : ℝ) : ℂ) - 1 / 2) x
  have haddN : Complex.I * ((-s : ℝ) : ℂ) - 1 / 2 + 1 / 2 = Complex.I * ((-s : ℝ) : ℂ) := by ring
  have hu_hgN : (u, specExp (modularPVM I.modN) R (Complex.I * ((-s : ℝ) : ℂ)) x) ∈
      I.modN.D.halfGraph := by
    rw [modularPVM_D_eq I.modN, ← haddN]
    exact specExp_halfGraph (modularPVM I.modN) R (Complex.I * ((-s : ℝ) : ℂ) - 1 / 2) x
  have hu_hgM := halfGraph_M_of_N I hu_hgN
  have hstarM : starRingEnd ℂ (Complex.I * (s : ℂ) + 1 / 2) =
      Complex.I * ((-s : ℝ) : ℂ) + 1 / 2 := by
    simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, map_div₀, map_one, map_ofNat]
    push_cast; ring
  have hy_hgM : (specExp (modularPVM I.modM) R (Complex.I * ((-s : ℝ) : ℂ)) y,
      specExp (modularPVM I.modM) R (Complex.I * ((-s : ℝ) : ℂ) + 1 / 2) y) ∈
      I.modM.D.halfGraph := by
    rw [modularPVM_D_eq I.modM]
    exact specExp_halfGraph (modularPVM I.modM) R (Complex.I * ((-s : ℝ) : ℂ)) y
  have hstep1 : inner ℂ y (specExp (modularPVM I.modM) R (Complex.I * (s : ℂ) + 1 / 2) u) =
      inner ℂ (specExp (modularPVM I.modM) R (Complex.I * ((-s : ℝ) : ℂ) + 1 / 2) y) u := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      specExp_star, hstarM]
  rw [hstep1, I.modM.D.halfGraph_symmetric hy_hgM hu_hgM]
  rw [specExp_I_mul_real, specExp_I_mul_real, modularPVM_unitary_eq, modularPVM_unitary_eq]
  have hcommM :
      ((modularPVM I.modM).proj (Icc (-(R : ℝ)) R) measurableSet_Icc).toClm.comp
        (I.modM.D.unitary (-s)) =
      (I.modM.D.unitary (-s)).comp
        ((modularPVM I.modM).proj (Icc (-(R : ℝ)) R) measurableSet_Icc).toClm := by
    rw [← modularPVM_unitary_eq I.modM (-s)]
    exact BorelPVM.offDiagOpB_commutes_proj (modularPVM I.modM) (spectralCharacter (-s))
      (spectralCharacter (-s)).continuous.measurable (spectralCharacter (-s)).norm_coe_le_norm
      measurableSet_Icc
  have hcommN :
      ((modularPVM I.modN).proj (Icc (-(R : ℝ)) R) measurableSet_Icc).toClm.comp
        (I.modN.D.unitary (-s)) =
      (I.modN.D.unitary (-s)).comp
        ((modularPVM I.modN).proj (Icc (-(R : ℝ)) R) measurableSet_Icc).toClm := by
    rw [← modularPVM_unitary_eq I.modN (-s)]
    exact BorelPVM.offDiagOpB_commutes_proj (modularPVM I.modN) (spectralCharacter (-s))
      (spectralCharacter (-s)).continuous.measurable (spectralCharacter (-s)).norm_coe_le_norm
      measurableSet_Icc
  change inner ℂ
      ((((modularPVM I.modM).proj (Icc (-(R : ℝ)) R) measurableSet_Icc).toClm.comp
        (I.modM.D.unitary (-s))) y)
      (I.modM.J (I.modN.J
        ((((modularPVM I.modN).proj (Icc (-(R : ℝ)) R) measurableSet_Icc).toClm.comp
          (I.modN.D.unitary (-s))) x))) = _
  rw [hcommM, hcommN]
  change inner ℂ (I.modM.D.unitary (-s)
      (((modularPVM I.modM).proj (Icc (-(R : ℝ)) R) measurableSet_Icc).toClm y))
      (I.modM.J (I.modN.J (I.modN.D.unitary (-s)
        (((modularPVM I.modN).proj (Icc (-(R : ℝ)) R) measurableSet_Icc).toClm x)))) = _
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    I.modM.D.unitary_star, neg_neg,
    ← standardModularData_J_comm_unitary' I.modM s,
    standardModularData_J_comm_unitary' I.modN (-s)]

private theorem hsmiApproxF_norm_le (I : HalfSidedModularInclusion H) (R : ℕ) (y x : H)
    {z : ℂ} (hz1 : -(1 / 2 : ℝ) ≤ z.im) (hz2 : z.im ≤ 0) :
    ‖hsmiApproxF I R y x z‖ ≤
      ‖((modularPVM I.modM).proj (Icc (-(R : ℝ)) R) measurableSet_Icc).toClm y‖ *
      ‖((modularPVM I.modN).proj (Icc (-(R : ℝ)) R) measurableSet_Icc).toClm x‖ := by
  have hdiff : DiffContOnCl ℂ (hsmiApproxF I R y x) (Complex.im ⁻¹' Ioo (-(1 / 2 : ℝ)) 0) :=
    (hsmiApproxF_differentiable I R y x).diffContOnCl
  have hB : ∃ c < Real.pi / ((0 : ℝ) - (-(1 / 2 : ℝ))), ∃ B,
      hsmiApproxF I R y x =O[comap (_root_.abs ∘ Complex.re) atTop ⊓
        𝓟 (Complex.im ⁻¹' Ioo (-(1 / 2 : ℝ)) 0)]
      fun w => Real.exp (B * Real.exp (c * |w.re|)) := by
    refine ⟨0, by positivity, 0, Asymptotics.IsBigO.of_bound
      (Real.exp (R : ℝ) * ‖y‖ * ‖x‖) ?_⟩
    filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with w hw
    have hw1 : -(1 / 2 : ℝ) < w.im := hw.1
    have hw2 : w.im < 0 := hw.2
    have hreM : |(Complex.I * w).re| ≤ 1 / 2 := by
      have : (Complex.I * w).re = -w.im := by simp
      rw [this, abs_neg, abs_of_nonpos hw2.le]; linarith
    have hreN : |(-Complex.I * w).re| ≤ 1 / 2 := by
      have : (-Complex.I * w).re = w.im := by simp
      rw [this, abs_of_nonpos hw2.le]; linarith
    have hbdM : ‖specExp (modularPVM I.modM) R (Complex.I * w)‖ ≤
        Real.exp ((1 / 2 : ℝ) * (R : ℝ)) :=
      (specExp_norm_le _ _ _).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hreM (Nat.cast_nonneg R)))
    have hbdN : ‖specExp (modularPVM I.modN) R (-Complex.I * w)‖ ≤
        Real.exp ((1 / 2 : ℝ) * (R : ℝ)) :=
      (specExp_norm_le _ _ _).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hreN (Nat.cast_nonneg R)))
    have hnorm : ‖hsmiApproxF I R y x w‖ ≤ Real.exp (R : ℝ) * ‖y‖ * ‖x‖ := by
      refine (norm_inner_le_norm _ _).trans ?_
      have h1 := (specExp (modularPVM I.modM) R (Complex.I * w)).le_opNorm
        (specExp (modularPVM I.modN) R (-Complex.I * w) x)
      have h2 := (specExp (modularPVM I.modN) R (-Complex.I * w)).le_opNorm x
      have h3 : ‖specExp (modularPVM I.modM) R (Complex.I * w)
          (specExp (modularPVM I.modN) R (-Complex.I * w) x)‖ ≤
          Real.exp ((1 / 2 : ℝ) * (R : ℝ)) * (Real.exp ((1 / 2 : ℝ) * (R : ℝ)) * ‖x‖) :=
        h1.trans (mul_le_mul hbdM (h2.trans (mul_le_mul_of_nonneg_right hbdN (norm_nonneg x)))
          (norm_nonneg _) (Real.exp_pos _).le)
      have hexp : Real.exp ((1 / 2 : ℝ) * (R : ℝ)) * Real.exp ((1 / 2 : ℝ) * (R : ℝ)) =
          Real.exp (R : ℝ) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        ‖y‖ * ‖specExp (modularPVM I.modM) R (Complex.I * w)
            (specExp (modularPVM I.modN) R (-Complex.I * w) x)‖ ≤
          ‖y‖ * (Real.exp ((1 / 2 : ℝ) * (R : ℝ)) *
            (Real.exp ((1 / 2 : ℝ) * (R : ℝ)) * ‖x‖)) :=
          mul_le_mul_of_nonneg_left h3 (norm_nonneg y)
        _ = (Real.exp ((1 / 2 : ℝ) * (R : ℝ)) * Real.exp ((1 / 2 : ℝ) * (R : ℝ))) *
            ‖y‖ * ‖x‖ := by ring
        _ = Real.exp (R : ℝ) * ‖y‖ * ‖x‖ := by rw [hexp]
    simpa only [zero_mul, Real.exp_zero, Real.norm_of_nonneg zero_le_one, mul_one] using hnorm
  refine PhragmenLindelof.horizontal_strip hdiff hB ?_ ?_ hz1 hz2
  · intro w hw
    have hw_eq : w = (w.re : ℂ) - (1 / 2 : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hw]
    rw [hw_eq, hsmiApproxF_lower]
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [I.modM.J.norm_map, I.modM.D.norm_unitary_apply, I.modN.D.norm_unitary_apply,
      I.modN.J.norm_map]
  · intro w hw
    have hw_eq : w = (w.re : ℂ) := by
      apply Complex.ext <;> simp [hw]
    rw [hw_eq, hsmiApproxF_real]
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [I.modM.D.norm_unitary_apply, I.modN.D.norm_unitary_apply]

private theorem specExp_pair_proj_left (E_M E_N : BorelPVM H) {R₁ R₂ : ℕ}
    (hR : R₁ ≤ R₂) (y x : H) (z : ℂ) :
    inner ℂ ((E_M.proj (Icc (-(R₁ : ℝ)) R₁) measurableSet_Icc).toClm y)
        (specExp E_M R₂ (Complex.I * z) (specExp E_N R₂ (-Complex.I * z) x)) =
      inner ℂ y (specExp E_M R₁ (Complex.I * z) (specExp E_N R₂ (-Complex.I * z) x)) := by
  rw [(E_M.proj (Icc (-(R₁ : ℝ)) R₁) measurableSet_Icc).self_adjoint]
  exact congrArg (inner ℂ y) (congrArg (fun T : H →L[ℂ] H => T _)
    (specExp_proj_left E_M hR (Complex.I * z)))

private theorem specExp_pair_proj_left' (E_M E_N : BorelPVM H) {R₁ R₂ : ℕ}
    (hR : R₁ ≤ R₂) (y x : H) (z : ℂ) :
    inner ℂ ((E_M.proj (Icc (-(R₁ : ℝ)) R₁) measurableSet_Icc).toClm y)
        (specExp E_M R₂ (Complex.I * z) (specExp E_N R₁ (-Complex.I * z) x)) =
      inner ℂ y (specExp E_M R₁ (Complex.I * z) (specExp E_N R₁ (-Complex.I * z) x)) := by
  rw [(E_M.proj (Icc (-(R₁ : ℝ)) R₁) measurableSet_Icc).self_adjoint]
  exact congrArg (inner ℂ y) (congrArg (fun T : H →L[ℂ] H => T _)
    (specExp_proj_left E_M hR (Complex.I * z)))

private theorem specExp_pair_proj_right (E_M E_N : BorelPVM H) {R₁ R₂ : ℕ}
    (hR : R₁ ≤ R₂) (y x : H) (z : ℂ) :
    inner ℂ y (specExp E_M R₂ (Complex.I * z)
        (specExp E_N R₂ (-Complex.I * z)
          ((E_N.proj (Icc (-(R₁ : ℝ)) R₁) measurableSet_Icc).toClm x))) =
      inner ℂ y (specExp E_M R₂ (Complex.I * z) (specExp E_N R₁ (-Complex.I * z) x)) := by
  congr 2
  exact congrArg (fun T : H →L[ℂ] H => T x) (specExp_proj_right E_N hR (-Complex.I * z))

private theorem hsmiApproxF_sub_bound (I : HalfSidedModularInclusion H) {R₁ R₂ : ℕ}
    (hR : R₁ ≤ R₂) (y x : H) {z : ℂ} (hz1 : -(1 / 2 : ℝ) ≤ z.im) (hz2 : z.im ≤ 0) :
    ‖hsmiApproxF I R₂ y x z - hsmiApproxF I R₁ y x z‖ ≤
      ‖((modularPVM I.modM).proj (Icc (-(R₂ : ℝ)) R₂) measurableSet_Icc).toClm y -
        ((modularPVM I.modM).proj (Icc (-(R₁ : ℝ)) R₁) measurableSet_Icc).toClm y‖ * ‖x‖ +
      ‖y‖ *
      ‖((modularPVM I.modN).proj (Icc (-(R₂ : ℝ)) R₂) measurableSet_Icc).toClm x -
        ((modularPVM I.modN).proj (Icc (-(R₁ : ℝ)) R₁) measurableSet_Icc).toClm x‖ := by
  set EM : BorelPVM H := modularPVM I.modM
  set EN : BorelPVM H := modularPVM I.modN
  set y1 : H := (EM.proj (Icc (-(R₁ : ℝ)) R₁) measurableSet_Icc).toClm y
  set y2 : H := (EM.proj (Icc (-(R₂ : ℝ)) R₂) measurableSet_Icc).toClm y
  set x1 : H := (EN.proj (Icc (-(R₁ : ℝ)) R₁) measurableSet_Icc).toClm x
  set x2 : H := (EN.proj (Icc (-(R₂ : ℝ)) R₂) measurableSet_Icc).toClm x
  have h1 : hsmiApproxF I R₂ (y2 - y1) x z =
      hsmiApproxF I R₂ y x z -
        inner ℂ y (specExp EM R₁ (Complex.I * z) (specExp EN R₂ (-Complex.I * z) x)) := by
    have hsub : hsmiApproxF I R₂ (y2 - y1) x z =
        hsmiApproxF I R₂ y2 x z - hsmiApproxF I R₂ y1 x z := by
      unfold hsmiApproxF; exact inner_sub_left y2 y1 _
    rw [hsub]
    have ha : hsmiApproxF I R₂ y2 x z = hsmiApproxF I R₂ y x z :=
      specExp_pair_proj_left EM EN (le_refl R₂) y x z
    have hb : hsmiApproxF I R₂ y1 x z =
        inner ℂ y (specExp EM R₁ (Complex.I * z) (specExp EN R₂ (-Complex.I * z) x)) :=
      specExp_pair_proj_left EM EN hR y x z
    rw [ha, hb]
  have h2 : hsmiApproxF I R₂ y1 (x2 - x1) z =
      inner ℂ y (specExp EM R₁ (Complex.I * z) (specExp EN R₂ (-Complex.I * z) x)) -
        hsmiApproxF I R₁ y x z := by
    have hsub : hsmiApproxF I R₂ y1 (x2 - x1) z =
        hsmiApproxF I R₂ y1 x2 z - hsmiApproxF I R₂ y1 x1 z := by
      unfold hsmiApproxF; rw [map_sub, map_sub, inner_sub_right]
    rw [hsub]
    have ha : hsmiApproxF I R₂ y1 x2 z =
        inner ℂ y (specExp EM R₁ (Complex.I * z) (specExp EN R₂ (-Complex.I * z) x)) := by
      exact (specExp_pair_proj_right EM EN (le_refl R₂) y1 x z).trans
        (specExp_pair_proj_left EM EN hR y x z)
    have hb : hsmiApproxF I R₂ y1 x1 z = hsmiApproxF I R₁ y x z :=
      (specExp_pair_proj_right EM EN hR y1 x z).trans
        (specExp_pair_proj_left' EM EN hR y x z)
    rw [ha, hb]
  have hsplit : hsmiApproxF I R₂ y x z - hsmiApproxF I R₁ y x z =
      hsmiApproxF I R₂ (y2 - y1) x z + hsmiApproxF I R₂ y1 (x2 - x1) z := by
    rw [h1, h2]; ring
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (hsmiApproxF_norm_le I R₂ (y2 - y1) x hz1 hz2).trans ?_
    exact mul_le_mul
      ((EM.proj (Icc (-(R₂ : ℝ)) R₂) measurableSet_Icc).norm_apply_le _)
      ((EN.proj (Icc (-(R₂ : ℝ)) R₂) measurableSet_Icc).norm_apply_le _)
      (norm_nonneg _) (norm_nonneg _)
  · refine (hsmiApproxF_norm_le I R₂ y1 (x2 - x1) hz1 hz2).trans ?_
    exact mul_le_mul
      (((EM.proj (Icc (-(R₂ : ℝ)) R₂) measurableSet_Icc).norm_apply_le _).trans
        ((EM.proj (Icc (-(R₁ : ℝ)) R₁) measurableSet_Icc).norm_apply_le _))
      ((EN.proj (Icc (-(R₂ : ℝ)) R₂) measurableSet_Icc).norm_apply_le _)
      (norm_nonneg _) (norm_nonneg _)

private def hsmiStrip : Set ℂ := {z : ℂ | -(1 / 2 : ℝ) ≤ z.im ∧ z.im ≤ 0}

private theorem hsmiApproxF_uniformCauchy (I : HalfSidedModularInclusion H) (y x : H) :
    UniformCauchySeqOn (fun R z => hsmiApproxF I R y x z) atTop hsmiStrip := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  have hcM : CauchySeq (fun R : ℕ =>
      ((modularPVM I.modM).proj (Icc (-(R : ℝ)) R) measurableSet_Icc).toClm y) :=
    (proj_Icc_tendsto_self' (modularPVM I.modM) y).cauchySeq
  have hcN : CauchySeq (fun R : ℕ =>
      ((modularPVM I.modN).proj (Icc (-(R : ℝ)) R) measurableSet_Icc).toClm x) :=
    (proj_Icc_tendsto_self' (modularPVM I.modN) x).cauchySeq
  have hεM : 0 < ε / (2 * (‖x‖ + 1)) := by positivity
  have hεN : 0 < ε / (2 * (‖y‖ + 1)) := by positivity
  obtain ⟨NM, hNM⟩ := Metric.cauchySeq_iff.mp hcM _ hεM
  obtain ⟨NN, hNN⟩ := Metric.cauchySeq_iff.mp hcN _ hεN
  refine ⟨max NM NN, fun m hm n hn z hz => ?_⟩
  have hbound_ord (a b : ℕ) (hab : a ≤ b) (ha : max NM NN ≤ a) (hb : max NM NN ≤ b) :
      ‖hsmiApproxF I b y x z - hsmiApproxF I a y x z‖ < ε := by
    have h1 := hsmiApproxF_sub_bound I hab y x hz.1 hz.2
    have hMlt : ‖((modularPVM I.modM).proj (Icc (-(b : ℝ)) b) measurableSet_Icc).toClm y -
        ((modularPVM I.modM).proj (Icc (-(a : ℝ)) a) measurableSet_Icc).toClm y‖ <
        ε / (2 * (‖x‖ + 1)) := by
      simpa only [dist_eq_norm] using hNM b (le_trans (le_max_left _ _) hb)
        a (le_trans (le_max_left _ _) ha)
    have hNlt : ‖((modularPVM I.modN).proj (Icc (-(b : ℝ)) b) measurableSet_Icc).toClm x -
        ((modularPVM I.modN).proj (Icc (-(a : ℝ)) a) measurableSet_Icc).toClm x‖ <
        ε / (2 * (‖y‖ + 1)) := by
      simpa only [dist_eq_norm] using hNN b (le_trans (le_max_right _ _) hb)
        a (le_trans (le_max_right _ _) ha)
    have hterm1 : ‖((modularPVM I.modM).proj (Icc (-(b : ℝ)) b) measurableSet_Icc).toClm y -
        ((modularPVM I.modM).proj (Icc (-(a : ℝ)) a) measurableSet_Icc).toClm y‖ * ‖x‖ <
        ε / 2 := by
      calc
        _ ≤ (ε / (2 * (‖x‖ + 1))) * ‖x‖ := mul_le_mul_of_nonneg_right hMlt.le (norm_nonneg x)
        _ < (ε / (2 * (‖x‖ + 1))) * (‖x‖ + 1) :=
          mul_lt_mul_of_pos_left (lt_add_one ‖x‖) hεM
        _ = ε / 2 := by field_simp [show ‖x‖ + 1 ≠ 0 by positivity]
    have hterm2 : ‖y‖ *
        ‖((modularPVM I.modN).proj (Icc (-(b : ℝ)) b) measurableSet_Icc).toClm x -
          ((modularPVM I.modN).proj (Icc (-(a : ℝ)) a) measurableSet_Icc).toClm x‖ <
        ε / 2 := by
      calc
        _ ≤ ‖y‖ * (ε / (2 * (‖y‖ + 1))) := mul_le_mul_of_nonneg_left hNlt.le (norm_nonneg y)
        _ < (‖y‖ + 1) * (ε / (2 * (‖y‖ + 1))) :=
          mul_lt_mul_of_pos_right (lt_add_one ‖y‖) hεN
        _ = ε / 2 := by field_simp [show ‖y‖ + 1 ≠ 0 by positivity]
    linarith
  rcases le_total m n with hmn | hnm
  · rw [dist_comm, dist_eq_norm]; exact hbound_ord m n hmn hm hn
  · rw [dist_eq_norm]; exact hbound_ord n m hnm hn hm

private def hsmiLim (I : HalfSidedModularInclusion H) (y x : H) (z : ℂ) : ℂ :=
  limUnder atTop (fun R => hsmiApproxF I R y x z)

private theorem hsmiApproxF_tendstoUniformlyOn (I : HalfSidedModularInclusion H) (y x : H) :
    TendstoUniformlyOn (fun R z => hsmiApproxF I R y x z) (hsmiLim I y x) atTop hsmiStrip := by
  refine (hsmiApproxF_uniformCauchy I y x).tendstoUniformlyOn_of_tendsto fun z hz => ?_
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete ((hsmiApproxF_uniformCauchy I y x).cauchySeq hz)
  dsimp only [hsmiLim]
  rwa [hl.limUnder_eq]

private theorem hsmiLim_norm_le (I : HalfSidedModularInclusion H) (y x : H)
    {z : ℂ} (hz : z ∈ hsmiStrip) :
    ‖hsmiLim I y x z‖ ≤ ‖y‖ * ‖x‖ := by
  refine le_of_tendsto ((hsmiApproxF_tendstoUniformlyOn I y x).tendsto_at hz).norm
    (Eventually.of_forall fun R => ?_)
  refine (hsmiApproxF_norm_le I R y x hz.1 hz.2).trans ?_
  exact mul_le_mul
    (((modularPVM I.modM).proj (Icc (-(R : ℝ)) R) measurableSet_Icc).norm_apply_le y)
    (((modularPVM I.modN).proj (Icc (-(R : ℝ)) R) measurableSet_Icc).norm_apply_le x)
    (norm_nonneg _) (norm_nonneg _)

private def hsmiI_op (I : HalfSidedModularInclusion H) (z : ℂ) : H →L[ℂ] H := by
  classical
  exact if hz : z ∈ hsmiStrip then
    let form : H → H →L[ℂ] ℂ := fun x =>
      LinearMap.mkContinuous
        { toFun := fun y => starRingEnd ℂ (hsmiLim I y x z)
          map_add' := fun y₁ y₂ => by
            have h1 := (hsmiApproxF_tendstoUniformlyOn I y₁ x).tendsto_at hz
            have h2 := (hsmiApproxF_tendstoUniformlyOn I y₂ x).tendsto_at hz
            have h12 := (hsmiApproxF_tendstoUniformlyOn I (y₁ + y₂) x).tendsto_at hz
            have hsum : hsmiLim I (y₁ + y₂) x z = hsmiLim I y₁ x z + hsmiLim I y₂ x z :=
              tendsto_nhds_unique h12 ((h1.add h2).congr fun R => by
                simp only [hsmiApproxF, inner_add_left])
            rw [hsum, map_add]
          map_smul' := fun c y => by
            have h1 := (hsmiApproxF_tendstoUniformlyOn I y x).tendsto_at hz
            have hc := (hsmiApproxF_tendstoUniformlyOn I (c • y) x).tendsto_at hz
            have hsm : hsmiLim I (c • y) x z = (starRingEnd ℂ c) * hsmiLim I y x z :=
              tendsto_nhds_unique hc ((h1.const_mul (starRingEnd ℂ c)).congr fun R => by
                simp only [hsmiApproxF, inner_smul_left])
            rw [hsm, map_mul, starRingEnd_self_apply]
            rfl }
        ‖x‖
        (fun y => by
          change ‖starRingEnd ℂ (hsmiLim I y x z)‖ ≤ ‖x‖ * ‖y‖
          rw [Complex.norm_conj, mul_comm]
          exact hsmiLim_norm_le I y x hz)
    let toVec : H → H := fun x => (InnerProductSpace.toDual ℂ H).symm (form x)
    have hinner : ∀ y x : H, inner ℂ y (toVec x) = hsmiLim I y x z := fun y x => by
      have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (x := y) (y := form x)
      have h' := congrArg (starRingEnd ℂ) h
      rw [inner_conj_symm] at h'
      change inner ℂ y (toVec x) = starRingEnd ℂ (starRingEnd ℂ (hsmiLim I y x z)) at h'
      rwa [starRingEnd_self_apply] at h'
    LinearMap.mkContinuous
      { toFun := toVec
        map_add' := fun x₁ x₂ => by
          apply ext_inner_left ℂ
          intro y
          rw [inner_add_right, hinner, hinner, hinner]
          have h1 := (hsmiApproxF_tendstoUniformlyOn I y x₁).tendsto_at hz
          have h2 := (hsmiApproxF_tendstoUniformlyOn I y x₂).tendsto_at hz
          have h12 := (hsmiApproxF_tendstoUniformlyOn I y (x₁ + x₂)).tendsto_at hz
          exact tendsto_nhds_unique h12 ((h1.add h2).congr fun R => by
            simp only [hsmiApproxF, map_add, inner_add_right])
        map_smul' := fun c x => by
          apply ext_inner_left ℂ
          intro y
          rw [inner_smul_right, hinner, hinner]
          have h1 := (hsmiApproxF_tendstoUniformlyOn I y x).tendsto_at hz
          have hc := (hsmiApproxF_tendstoUniformlyOn I y (c • x)).tendsto_at hz
          exact tendsto_nhds_unique hc ((h1.const_mul c).congr fun R => by
            simp only [hsmiApproxF, map_smul, inner_smul_right]) }
      1
      (fun x => by
        change ‖toVec x‖ ≤ 1 * ‖x‖
        rw [one_mul]
        dsimp [toVec]
        rw [LinearIsometryEquiv.norm_map]
        exact LinearMap.mkContinuous_norm_le _ (norm_nonneg x) _)
  else 0

private theorem hsmiI_op_inner (I : HalfSidedModularInclusion H) {z : ℂ} (hz : z ∈ hsmiStrip)
    (y x : H) :
    inner ℂ y (hsmiI_op I z x) = hsmiLim I y x z := by
  classical
  unfold hsmiI_op
  split_ifs
  dsimp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← inner_conj_symm, InnerProductSpace.toDual_symm_apply]
  change starRingEnd ℂ (starRingEnd ℂ (hsmiLim I y x z)) = hsmiLim I y x z
  exact starRingEnd_self_apply _

private theorem hsmiI_op_norm_le (I : HalfSidedModularInclusion H) (z : ℂ) :
    ‖hsmiI_op I z‖ ≤ 1 := by
  classical
  unfold hsmiI_op
  split_ifs with hz
  · exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  · simp

private theorem hsmiI_op_continuousOn (I : HalfSidedModularInclusion H) (y x : H) :
    ContinuousOn (fun z => inner ℂ y (hsmiI_op I z x)) hsmiStrip := by
  have hcont : ContinuousOn (hsmiLim I y x) hsmiStrip :=
    (hsmiApproxF_tendstoUniformlyOn I y x).continuousOn
      (Eventually.of_forall (p := fun R => ContinuousOn (hsmiApproxF I R y x) hsmiStrip)
        fun R => (hsmiApproxF_differentiable I R y x).continuous.continuousOn).frequently
  exact hcont.congr fun z hz => hsmiI_op_inner I hz y x

private theorem hsmiI_op_differentiableAt (I : HalfSidedModularInclusion H) (y x : H)
    {z : ℂ} (hz1 : -(1 / 2 : ℝ) < z.im) (hz2 : z.im < 0) :
    DifferentiableAt ℂ (fun w => inner ℂ y (hsmiI_op I w x)) z := by
  let U : Set ℂ := {w : ℂ | -(1 / 2 : ℝ) < w.im} ∩ {w : ℂ | w.im < 0}
  have hUopen : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have hUsub : U ⊆ hsmiStrip := fun w hw => ⟨hw.1.le, hw.2.le⟩
  have hdiffU : DifferentiableOn ℂ (hsmiLim I y x) U :=
    ((hsmiApproxF_tendstoUniformlyOn I y x).mono hUsub).tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun R => (hsmiApproxF_differentiable I R y x).differentiableOn) hUopen
  have hd : DifferentiableAt ℂ (hsmiLim I y x) z :=
    hdiffU.differentiableAt (hUopen.mem_nhds ⟨hz1, hz2⟩)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hUopen.mem_nhds ⟨hz1, hz2⟩] with w hw
  exact hsmiI_op_inner I (hUsub hw) y x

private theorem hsmiI_op_real (I : HalfSidedModularInclusion H) (s : ℝ) :
    hsmiI_op I (s : ℂ) = I.modM.D.unitary s * I.modN.D.unitary (-s) := by
  have hs : (s : ℂ) ∈ hsmiStrip := by simp [hsmiStrip]
  ext x
  apply ext_inner_left ℂ
  intro y
  rw [hsmiI_op_inner I hs y x]
  have hlim1 := (hsmiApproxF_tendstoUniformlyOn I y x).tendsto_at hs
  have hlim2 : Tendsto (fun R : ℕ => hsmiApproxF I R y x (s : ℂ)) atTop
      (𝓝 (inner ℂ y (I.modM.D.unitary s (I.modN.D.unitary (-s) x)))) := by
    simp_rw [hsmiApproxF_real]
    have hM := proj_Icc_tendsto_self' (modularPVM I.modM) y
    have hN := proj_Icc_tendsto_self' (modularPVM I.modN) x
    exact hM.inner (((I.modM.D.unitary s).continuous.comp
      (I.modN.D.unitary (-s)).continuous).tendsto x |>.comp hN)
  exact tendsto_nhds_unique hlim1 hlim2

private theorem hsmiI_op_lower (I : HalfSidedModularInclusion H) (s : ℝ) (x : H) :
    hsmiI_op I ((s : ℂ) - (1 / 2 : ℂ) * Complex.I) x =
      I.modM.J (hsmiI_op I (s : ℂ) (I.modN.J x)) := by
  have hz : (s : ℂ) - (1 / 2 : ℂ) * Complex.I ∈ hsmiStrip := by
    refine ⟨?_, ?_⟩ <;> simp
  apply ext_inner_left ℂ
  intro y
  rw [hsmiI_op_inner I hz y x, hsmiI_op_real]
  have hlim1 := (hsmiApproxF_tendstoUniformlyOn I y x).tendsto_at hz
  have hlim2 : Tendsto (fun R : ℕ =>
      hsmiApproxF I R y x ((s : ℂ) - (1 / 2 : ℂ) * Complex.I)) atTop
      (𝓝 (inner ℂ y (I.modM.J (I.modM.D.unitary s (I.modN.D.unitary (-s) (I.modN.J x)))))) := by
    simp_rw [hsmiApproxF_lower]
    have hM := proj_Icc_tendsto_self' (modularPVM I.modM) y
    have hN := proj_Icc_tendsto_self' (modularPVM I.modN) x
    have hcont : Continuous (fun v : H =>
        I.modM.J (I.modM.D.unitary s (I.modN.D.unitary (-s) (I.modN.J v)))) :=
      I.modM.J.continuous.comp ((I.modM.D.unitary s).continuous.comp
        ((I.modN.D.unitary (-s)).continuous.comp I.modN.J.continuous))
    exact hM.inner ((hcont.tendsto x).comp hN)
  exact tendsto_nhds_unique hlim1 hlim2

private def hsmiW (I : HalfSidedModularInclusion H) (ζ : ℂ) : H →L[ℂ] H :=
  star (hsmiI_op I (-starRingEnd ℂ ζ))

private theorem neg_conj_mem_hsmiStrip {ζ : ℂ} (hζ : ζ ∈ hsmiStrip) :
    -starRingEnd ℂ ζ ∈ hsmiStrip := by
  simpa [hsmiStrip] using hζ

private theorem hsmiW_norm_le (I : HalfSidedModularInclusion H) (ζ : ℂ) :
    ‖hsmiW I ζ‖ ≤ 1 := by
  unfold hsmiW
  rw [norm_star]
  exact hsmiI_op_norm_le I _

private theorem hsmiW_inner (I : HalfSidedModularInclusion H) (ζ : ℂ) (y x : H) :
    inner ℂ y (hsmiW I ζ x) = starRingEnd ℂ (inner ℂ x (hsmiI_op I (-starRingEnd ℂ ζ) y)) := by
  unfold hsmiW
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    inner_conj_symm]

private theorem hsmiW_continuousOn (I : HalfSidedModularInclusion H) (y x : H) :
    ContinuousOn (fun ζ => inner ℂ y (hsmiW I ζ x)) hsmiStrip := by
  have heq : (fun ζ => inner ℂ y (hsmiW I ζ x)) =
      fun ζ => starRingEnd ℂ (inner ℂ x (hsmiI_op I (-starRingEnd ℂ ζ) y)) :=
    funext fun ζ => hsmiW_inner I ζ y x
  rw [heq]
  exact Complex.continuous_conj.comp_continuousOn
    ((hsmiI_op_continuousOn I x y).comp (Complex.continuous_conj.neg.continuousOn)
      (fun ζ hζ => neg_conj_mem_hsmiStrip hζ))

private theorem hasDerivAt_conj_comp_neg_conj {f : ℂ → ℂ} {c ζ₀ : ℂ}
    (hf : HasDerivAt f c (-starRingEnd ℂ ζ₀)) :
    HasDerivAt (fun ζ => starRingEnd ℂ (f (-starRingEnd ℂ ζ))) (-starRingEnd ℂ c) ζ₀ := by
  rw [hasDerivAt_iff_isLittleO] at hf ⊢
  rw [Asymptotics.isLittleO_iff] at hf ⊢
  intro ε hε
  have h1 := hf hε
  have hcont : Continuous (fun ζ : ℂ => -starRingEnd ℂ ζ) := Complex.continuous_conj.neg
  filter_upwards [(hcont.tendsto ζ₀).eventually h1] with ζ hζ
  have hsub1 : -starRingEnd ℂ ζ - -starRingEnd ℂ ζ₀ = -starRingEnd ℂ (ζ - ζ₀) := by
    rw [map_sub]; ring
  rw [hsub1] at hζ
  have hval : starRingEnd ℂ (f (-starRingEnd ℂ ζ)) - starRingEnd ℂ (f (-starRingEnd ℂ ζ₀)) -
      (ζ - ζ₀) • (-starRingEnd ℂ c) =
      starRingEnd ℂ (f (-starRingEnd ℂ ζ) - f (-starRingEnd ℂ ζ₀) -
        (-starRingEnd ℂ (ζ - ζ₀)) • c) := by
    simp only [smul_eq_mul, map_sub, map_mul, map_neg, starRingEnd_self_apply]
    ring
  rw [hval, Complex.norm_conj]
  simpa only [norm_neg, Complex.norm_conj] using hζ

private theorem hsmiW_differentiableAt (I : HalfSidedModularInclusion H) (y x : H)
    {ζ : ℂ} (hζ1 : -(1 / 2 : ℝ) < ζ.im) (hζ2 : ζ.im < 0) :
    DifferentiableAt ℂ (fun w => inner ℂ y (hsmiW I w x)) ζ := by
  have heq : (fun w => inner ℂ y (hsmiW I w x)) =
      fun w => starRingEnd ℂ (inner ℂ x (hsmiI_op I (-starRingEnd ℂ w) y)) :=
    funext fun w => hsmiW_inner I w y x
  rw [heq]
  have hd := hsmiI_op_differentiableAt I x y (z := -starRingEnd ℂ ζ) (by simpa using hζ1)
    (by simpa using hζ2)
  exact (hasDerivAt_conj_comp_neg_conj hd.hasDerivAt).differentiableAt

private theorem hsmiW_real (I : HalfSidedModularInclusion H) (s : ℝ) :
    hsmiW I (s : ℂ) = I.modN.D.unitary (-s) * I.modM.D.unitary s := by
  unfold hsmiW
  have hnc : -starRingEnd ℂ (s : ℂ) = ((-s : ℝ) : ℂ) := by simp
  rw [hnc, hsmiI_op_real, star_mul, I.modN.D.unitary_star, I.modM.D.unitary_star, neg_neg, neg_neg]

private theorem hsmiW_lower (I : HalfSidedModularInclusion H) (s : ℝ) (x : H) :
    hsmiW I ((s : ℂ) - (1 / 2 : ℂ) * Complex.I) x =
      I.modN.J (hsmiW I (s : ℂ) (I.modM.J x)) := by
  apply ext_inner_left ℂ
  intro y
  have hnc : -starRingEnd ℂ ((s : ℂ) - (1 / 2 : ℂ) * Complex.I) =
      ((-s : ℝ) : ℂ) - (1 / 2 : ℂ) * Complex.I := by
    simp only [map_sub, Complex.conj_ofReal, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_I,
      Complex.ofReal_neg]
    ring
  have hW : star (hsmiI_op I ((-s : ℝ) : ℂ)) = hsmiW I (s : ℂ) := by
    unfold hsmiW
    have : -starRingEnd ℂ (s : ℂ) = ((-s : ℝ) : ℂ) := by simp
    rw [this]
  calc
    inner ℂ y (hsmiW I ((s : ℂ) - (1 / 2 : ℂ) * Complex.I) x)
        = inner ℂ (hsmiI_op I (((-s : ℝ) : ℂ) - (1 / 2 : ℂ) * Complex.I) y) x := by
          unfold hsmiW
          rw [hnc, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    _ = inner ℂ (I.modM.J (hsmiI_op I ((-s : ℝ) : ℂ) (I.modN.J y))) x := by
          rw [hsmiI_op_lower]
    _ = inner ℂ (I.modM.J x) (hsmiI_op I ((-s : ℝ) : ℂ) (I.modN.J y)) :=
          I.modM.J_inner_flip _ _
    _ = inner ℂ (hsmiW I (s : ℂ) (I.modM.J x)) (I.modN.J y) := by
          rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hW]
    _ = inner ℂ y (I.modN.J (hsmiW I (s : ℂ) (I.modM.J x))) := by
          have h := I.modN.J_inner_flip (I.modN.J (hsmiW I (s : ℂ) (I.modM.J x))) (I.modN.J y)
          rw [I.modN.conjugation _, I.modN.conjugation y] at h
          exact h

private theorem hsmiW_zero (I : HalfSidedModularInclusion H) :
    hsmiW I 0 = 1 := by
  have h := hsmiW_real I 0
  simp only [Complex.ofReal_zero, neg_zero, RealSpectralCalculus.unitary_zero, mul_one] at h
  exact h

private theorem hsmiW_xi (I : HalfSidedModularInclusion H) {ζ : ℂ} (hζ : ζ ∈ hsmiStrip) :
    hsmiW I ζ I.xi = I.xi := by
  apply ext_inner_left ℂ
  intro y
  let f : ℂ → ℂ := fun w => inner ℂ y (hsmiW I (-w) I.xi) - inner ℂ y I.xi
  have hcont : ContinuousOn f {w : ℂ | 0 ≤ w.im ∧ w.im ≤ 1 / 2} := by
    refine ContinuousOn.sub ?_ continuousOn_const
    exact (hsmiW_continuousOn I y I.xi).comp continuous_neg.continuousOn fun w hw => by
      simp only [hsmiStrip, Set.mem_ofPred_eq, Complex.neg_im]
      exact ⟨by linarith [hw.2], by linarith [hw.1]⟩
  have hdiff : ∀ w : ℂ, 0 < w.im → w.im < 1 / 2 → DifferentiableAt ℂ f w := by
    intro w hw0 hw2
    refine DifferentiableAt.sub ?_ (differentiableAt_const _)
    exact (hsmiW_differentiableAt I y I.xi (ζ := -w)
      (by simp only [Complex.neg_im]; linarith) (by simp only [Complex.neg_im]; linarith)).comp
      w differentiableAt_id.neg
  have hreal : ∀ t : ℝ, f (t : ℂ) = 0 := by
    intro t
    dsimp [f]
    have hneg : -(t : ℂ) = ((-t : ℝ) : ℂ) := by simp
    rw [hneg, hsmiW_real, sub_eq_zero]
    change inner ℂ y (I.modN.D.unitary (-(-t)) (I.modM.D.unitary (-t) I.modM.xi)) = inner ℂ y I.xi
    rw [I.modM.fixes_xi]
    change inner ℂ y (I.modN.D.unitary (-(-t)) I.modN.xi) = inner ℂ y I.modN.xi
    rw [I.modN.fixes_xi]
  have hz := strip_eq_zero_of_real_eq_zero (by norm_num : (0 : ℝ) < 1 / 2) hcont hdiff hreal
    (-ζ) (by simp only [Complex.neg_im]; linarith [hζ.2])
    (by simp only [Complex.neg_im]; linarith [hζ.1])
  dsimp [f] at hz
  rw [neg_neg, sub_eq_zero] at hz
  exact hz

private def IsModularHermitian (S : StandardModularData H) (T : H →L[ℂ] H) : Prop :=
  ∀ a b : H →L[ℂ] H, a ∈ S.M → b ∈ S.M →
    inner ℂ (S.J ((star b) S.xi)) (T ((star a) S.xi)) =
      inner ℂ (T (a S.xi)) (S.J (b S.xi))

private theorem modular_commutant_inner (S : StandardModularData H) {a b : H →L[ℂ] H}
    (ha : a ∈ S.M) (hb : b ∈ S.M) :
    inner ℂ (S.J ((star b) S.xi)) ((star a) S.xi) = inner ℂ (a S.xi) (S.J (b S.xi)) := by
  have hjb : S.jConjugate b ∈ S.M.commutant := S.jConjugate_mem_commutant b hb
  have hstar_jb : star (S.jConjugate b) = S.jConjugate (star b) :=
    (antiunitaryConj_star (standardJInvolution S) b).symm
  have hLvec : S.J ((star b) S.xi) = (star (S.jConjugate b)) S.xi := by
    rw [hstar_jb, S.jConjugate_apply, S.J_fixes_xi]
  have hRvec : S.J (b S.xi) = (S.jConjugate b) S.xi := by
    rw [S.jConjugate_apply, S.J_fixes_xi]
  have hcomm : S.jConjugate b * star a = star a * S.jConjugate b :=
    ((VonNeumannAlgebra.mem_commutant_iff.mp hjb) (star a) (star_mem ha)).symm
  rw [hLvec, hRvec, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  change inner ℂ S.xi ((S.jConjugate b * star a) S.xi) = _
  rw [hcomm]
  change inner ℂ S.xi ((star a) ((S.jConjugate b) S.xi)) = _
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

private theorem hsmiW_lower_isModularHermitian (I : HalfSidedModularInclusion H) (s : ℝ) :
    IsModularHermitian I.modN (hsmiW I ((s : ℂ) - (1 / 2 : ℂ) * Complex.I)) := by
  intro a b ha hb
  have haM : a ∈ I.modM.M := I.subalgebra ha
  have hbN : b ∈ I.modN.M := hb
  let c : H →L[ℂ] H := I.modM.sigma s a
  let d : H →L[ℂ] H := I.modN.sigma s b
  have hcM : c ∈ I.modM.M := I.modM.modular_covariance s a haM
  have hdN : d ∈ I.modN.M := I.modN.modular_covariance s b hbN
  have hdM : d ∈ I.modM.M := I.subalgebra hdN
  have hc_vec : c I.modM.xi = I.modM.D.unitary s (a I.modM.xi) := by
    change I.modM.D.unitary s (a (I.modM.D.unitary (-s) I.modM.xi)) = _
    rw [I.modM.fixes_xi]
  have hc_star_vec : (star c) I.modM.xi = I.modM.D.unitary s ((star a) I.modM.xi) := by
    have hsc : star c = I.modM.sigma s (star a) := by
      simp only [c, StandardModularData.sigma, star_mul, I.modM.D.unitary_star, neg_neg, mul_assoc]
    rw [hsc]
    change I.modM.D.unitary s ((star a) (I.modM.D.unitary (-s) I.modM.xi)) = _
    rw [I.modM.fixes_xi]
  have hd_vec : d I.modM.xi = I.modN.D.unitary s (b I.modN.xi) := by
    change I.modN.D.unitary s (b (I.modN.D.unitary (-s) I.modN.xi)) = _
    rw [I.modN.fixes_xi]
  have hd_star_vec : (star d) I.modM.xi = I.modN.D.unitary s ((star b) I.modN.xi) := by
    have hsd : star d = I.modN.sigma s (star b) := by
      simp only [d, StandardModularData.sigma, star_mul, I.modN.D.unitary_star, neg_neg, mul_assoc]
    rw [hsd]
    change I.modN.D.unitary s ((star b) (I.modN.D.unitary (-s) I.modN.xi)) = _
    rw [I.modN.fixes_xi]
  have hmid := modular_commutant_inner I.modM hdM hcM
  rw [hc_star_vec, hd_star_vec, hc_vec, hd_vec] at hmid
  calc
    inner ℂ (I.modN.J ((star b) I.modN.xi))
        (hsmiW I ((s : ℂ) - (1 / 2 : ℂ) * Complex.I) ((star a) I.modN.xi))
        = inner ℂ (I.modN.J ((star b) I.modN.xi))
            (I.modN.J (hsmiW I (s : ℂ) (I.modM.J ((star a) I.modN.xi)))) := by
          rw [hsmiW_lower]
    _ = inner ℂ (hsmiW I (s : ℂ) (I.modM.J ((star a) I.modN.xi))) ((star b) I.modN.xi) := by
          rw [antiunitary_inner I.modN.J, Complex.star_def, inner_conj_symm]
    _ = inner ℂ (I.modM.J (I.modM.D.unitary s ((star a) I.modM.xi)))
          (I.modN.D.unitary s ((star b) I.modN.xi)) := by
          rw [hsmiW_real]
          change inner ℂ (I.modN.D.unitary (-s) (I.modM.D.unitary s
              (I.modM.J ((star a) I.modM.xi)))) ((star b) I.modN.xi) = _
          rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
            I.modN.D.unitary_star, neg_neg, standardModularData_J_comm_unitary' I.modM s]
    _ = inner ℂ (I.modN.D.unitary s (b I.modN.xi))
          (I.modM.J (I.modM.D.unitary s (a I.modM.xi))) := hmid
    _ = inner ℂ (b I.modN.xi) (hsmiW I (s : ℂ) (I.modM.J (a I.modN.xi))) := by
          rw [hsmiW_real]
          change _ = inner ℂ (b I.modN.xi)
            (I.modN.D.unitary (-s) (I.modM.D.unitary s (I.modM.J (a I.modM.xi))))
          rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
            I.modN.D.unitary_star, neg_neg, standardModularData_J_comm_unitary' I.modM s]
    _ = inner ℂ (I.modN.J (hsmiW I (s : ℂ) (I.modM.J (a I.modN.xi))))
          (I.modN.J (b I.modN.xi)) := by
          rw [antiunitary_inner I.modN.J, Complex.star_def, inner_conj_symm]
    _ = inner ℂ (hsmiW I ((s : ℂ) - (1 / 2 : ℂ) * Complex.I) (a I.modN.xi))
          (I.modN.J (b I.modN.xi)) := by
          rw [hsmiW_lower]

private theorem hsmiW_nonpos_isModularHermitian (I : HalfSidedModularInclusion H)
    {s : ℝ} (hs : s ≤ 0) :
    IsModularHermitian I.modN (hsmiW I (s : ℂ)) := by
  intro a b ha hb
  have h1 : I.modM.sigma s a ∈ I.modN.M := I.half_sided_neg s hs a ha
  let d : H →L[ℂ] H := I.modN.sigma (-s) (I.modM.sigma s a)
  have hdN : d ∈ I.modN.M := I.modN.modular_covariance (-s) _ h1
  have hd_vec : d I.modN.xi = hsmiW I (s : ℂ) (a I.modN.xi) := by
    rw [hsmiW_real]
    change I.modN.D.unitary (-s) (I.modM.D.unitary s (a (I.modM.D.unitary (-s)
      (I.modN.D.unitary (-(-s)) I.modN.xi)))) = _
    rw [I.modN.fixes_xi]
    change I.modN.D.unitary (-s) (I.modM.D.unitary s (a (I.modM.D.unitary (-s) I.modM.xi))) = _
    rw [I.modM.fixes_xi]; rfl
  have hd_star_vec : (star d) I.modN.xi = hsmiW I (s : ℂ) ((star a) I.modN.xi) := by
    have hsd : star d = I.modN.sigma (-s) (I.modM.sigma s (star a)) := by
      simp only [d, StandardModularData.sigma, star_mul, I.modN.D.unitary_star,
        I.modM.D.unitary_star, neg_neg, mul_assoc]
    rw [hsd, hsmiW_real]
    change I.modN.D.unitary (-s) (I.modM.D.unitary s ((star a) (I.modM.D.unitary (-s)
      (I.modN.D.unitary (-(-s)) I.modN.xi)))) = _
    rw [I.modN.fixes_xi]
    change I.modN.D.unitary (-s) (I.modM.D.unitary s
      ((star a) (I.modM.D.unitary (-s) I.modM.xi))) = _
    rw [I.modM.fixes_xi]; rfl
  rw [← hd_star_vec, ← hd_vec]
  exact modular_commutant_inner I.modN hdN hb

private theorem hsmiW_jConj_nonneg_isModularHermitian (I : HalfSidedModularInclusion H)
    {s : ℝ} (hs : 0 ≤ s) :
    IsModularHermitian I.modN (I.modN.jConjugate (hsmiW I (s : ℂ))) := by
  intro a b ha hb
  have h1 : I.modN.sigma s b ∈ I.modN.M := I.modN.modular_covariance s b hb
  let c : H →L[ℂ] H := I.modM.sigma (-s) (I.modN.sigma s b)
  have hcN : c ∈ I.modN.M := I.half_sided_neg (-s) (by linarith) _ h1
  have hWstar : star (hsmiW I (s : ℂ)) = I.modM.D.unitary (-s) * I.modN.D.unitary s := by
    rw [hsmiW_real, star_mul, I.modM.D.unitary_star, I.modN.D.unitary_star, neg_neg]
  have hc_vec : c I.modN.xi = (star (hsmiW I (s : ℂ))) (b I.modN.xi) := by
    rw [hWstar]
    change I.modM.D.unitary (-s) (I.modN.D.unitary s (b (I.modN.D.unitary (-s)
      (I.modM.D.unitary (-(-s)) I.modM.xi)))) = _
    rw [I.modM.fixes_xi]
    change I.modM.D.unitary (-s) (I.modN.D.unitary s (b (I.modN.D.unitary (-s) I.modN.xi))) = _
    rw [I.modN.fixes_xi]; rfl
  have hc_star_vec : (star c) I.modN.xi = (star (hsmiW I (s : ℂ))) ((star b) I.modN.xi) := by
    have hsc : star c = I.modM.sigma (-s) (I.modN.sigma s (star b)) := by
      simp only [c, StandardModularData.sigma, star_mul, I.modM.D.unitary_star,
        I.modN.D.unitary_star, neg_neg, mul_assoc]
    rw [hsc, hWstar]
    change I.modM.D.unitary (-s) (I.modN.D.unitary s ((star b) (I.modN.D.unitary (-s)
      (I.modM.D.unitary (-(-s)) I.modM.xi)))) = _
    rw [I.modM.fixes_xi]
    change I.modM.D.unitary (-s) (I.modN.D.unitary s
      ((star b) (I.modN.D.unitary (-s) I.modN.xi))) = _
    rw [I.modN.fixes_xi]; rfl
  calc
    inner ℂ (I.modN.J ((star b) I.modN.xi))
        (I.modN.jConjugate (hsmiW I (s : ℂ)) ((star a) I.modN.xi))
        = inner ℂ (I.modN.J ((star b) I.modN.xi))
            (I.modN.J (hsmiW I (s : ℂ) (I.modN.J ((star a) I.modN.xi)))) := rfl
    _ = inner ℂ (hsmiW I (s : ℂ) (I.modN.J ((star a) I.modN.xi))) ((star b) I.modN.xi) := by
          rw [antiunitary_inner I.modN.J, Complex.star_def, inner_conj_symm]
    _ = inner ℂ (I.modN.J ((star a) I.modN.xi))
          ((star (hsmiW I (s : ℂ))) ((star b) I.modN.xi)) := by
          rw [ContinuousLinearMap.star_eq_adjoint (hsmiW I (s : ℂ)),
            ContinuousLinearMap.adjoint_inner_right]
    _ = inner ℂ (I.modN.J ((star a) I.modN.xi)) ((star c) I.modN.xi) := by rw [hc_star_vec]
    _ = inner ℂ (c I.modN.xi) (I.modN.J (a I.modN.xi)) := modular_commutant_inner I.modN hcN ha
    _ = inner ℂ ((star (hsmiW I (s : ℂ))) (b I.modN.xi)) (I.modN.J (a I.modN.xi)) := by
          rw [hc_vec]
    _ = inner ℂ (b I.modN.xi) (hsmiW I (s : ℂ) (I.modN.J (a I.modN.xi))) := by
          rw [ContinuousLinearMap.star_eq_adjoint (hsmiW I (s : ℂ)),
            ContinuousLinearMap.adjoint_inner_left]
    _ = inner ℂ (I.modN.J (hsmiW I (s : ℂ) (I.modN.J (a I.modN.xi))))
          (I.modN.J (b I.modN.xi)) := by
          rw [antiunitary_inner I.modN.J, Complex.star_def, inner_conj_symm]
    _ = inner ℂ (I.modN.jConjugate (hsmiW I (s : ℂ)) (a I.modN.xi))
          (I.modN.J (b I.modN.xi)) := rfl

private def logMinus (w : ℂ) : ℂ :=
  Complex.log (Complex.I * w) - ((Real.pi / 2 : ℝ) : ℂ) * Complex.I

private theorem logMinus_ofReal_pos {r : ℝ} (hr : 0 < r) :
    logMinus (r : ℂ) = (Real.log r : ℂ) := by
  unfold logMinus
  have hmul : Complex.I * (r : ℂ) = (r : ℂ) * Complex.I := mul_comm _ _
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.log_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  · simp only [Complex.sub_im, Complex.log_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero]
    rw [hmul, Complex.arg_ofReal_mul hr Complex.I, Complex.arg_I, sub_self]

private theorem logMinus_ofReal_neg {r : ℝ} (hr : 0 < r) :
    logMinus (-(r : ℂ)) = (Real.log r : ℂ) - (Real.pi : ℂ) * Complex.I := by
  unfold logMinus
  have hmul : Complex.I * (-(r : ℂ)) = (r : ℂ) * (-Complex.I) := by ring
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.log_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, norm_mul,
      Complex.norm_I, one_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.le]
  · simp only [Complex.sub_im, Complex.log_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero]
    rw [hmul, Complex.arg_ofReal_mul hr (-Complex.I), Complex.arg_neg_I]
    ring

private theorem logMinus_im_of_im_neg {w : ℂ} (hw : w.im < 0) :
    -Real.pi < (logMinus w).im ∧ (logMinus w).im < 0 := by
  have hre : 0 < (Complex.I * w).re := by simp [hw]
  have harg : |(Complex.I * w).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  rw [abs_lt] at harg
  unfold logMinus
  simp only [Complex.sub_im, Complex.log_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero]
  exact ⟨by linarith [harg.1], by linarith [harg.2]⟩

private def psiInv (z : ℂ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) * logMinus (1 - Complex.exp z)

private theorem psiInv_slitPlane {z : ℂ} (hz0 : 0 ≤ z.im) (hzpi : z.im ≤ Real.pi)
    (hne : z ≠ 0) :
    Complex.I * (1 - Complex.exp z) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  have him : (1 - Complex.exp z).im = -Real.exp z.re * Real.sin z.im := by
    simp [Complex.exp_im]
  rcases eq_or_lt_of_le hz0 with h0 | hpos
  · right
    have hre_z : z.re ≠ 0 := fun hr => hne (Complex.ext hr h0.symm)
    have hne1 : Real.exp z.re ≠ 1 := fun he =>
      hre_z (Real.exp_injective (he.trans Real.exp_zero.symm))
    have hval : (Complex.I * (1 - Complex.exp z)).im = 1 - Real.exp z.re := by
      simp [Complex.exp_re, ← h0]
    rw [hval]
    exact sub_ne_zero.mpr hne1.symm
  · rcases eq_or_lt_of_le hzpi with hpi | hlt
    · right
      have hval : (Complex.I * (1 - Complex.exp z)).im = 1 + Real.exp z.re := by
        simp [Complex.exp_re, hpi]
      rw [hval]
      linarith [Real.exp_pos z.re]
    · left
      have hsin : 0 < Real.sin z.im := Real.sin_pos_of_pos_of_lt_pi hpos hlt
      have hval : (Complex.I * (1 - Complex.exp z)).re = Real.exp z.re * Real.sin z.im := by
        simp [Complex.exp_im]
      rw [hval]
      positivity

private theorem psiInv_differentiableAt {z : ℂ} (hz0 : 0 ≤ z.im) (hzpi : z.im ≤ Real.pi)
    (hne : z ≠ 0) :
    DifferentiableAt ℂ psiInv z := by
  unfold psiInv logMinus
  have hf : DifferentiableAt ℂ (fun w : ℂ => Complex.I * (1 - Complex.exp w)) z := by fun_prop
  exact ((hf.clog (psiInv_slitPlane hz0 hzpi hne)).sub (differentiableAt_const _)).const_mul _

private theorem psiInv_mem_hsmiStrip_open {z : ℂ} (hz0 : 0 < z.im) (hzpi : z.im < Real.pi) :
    -(1 / 2 : ℝ) < (psiInv z).im ∧ (psiInv z).im < 0 := by
  have him : (1 - Complex.exp z).im < 0 := by
    have hsin : 0 < Real.sin z.im := Real.sin_pos_of_pos_of_lt_pi hz0 hzpi
    have hval : (1 - Complex.exp z).im = -Real.exp z.re * Real.sin z.im := by
      simp [Complex.exp_im]
    rw [hval]
    nlinarith [Real.exp_pos z.re]
  have hlm := logMinus_im_of_im_neg him
  unfold psiInv
  have hfac : (1 / (2 * (Real.pi : ℂ))) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by
    push_cast; simp
  rw [hfac, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have h2pi : 0 < 2 * Real.pi := by positivity
  constructor
  · rw [← div_eq_inv_mul, lt_div_iff₀ h2pi]
    linarith [hlm.1]
  · rw [← div_eq_inv_mul, div_lt_iff₀ h2pi]
    linarith [hlm.2]

private theorem psiInv_neg_real {x : ℝ} (hpos : 0 < 1 - Real.exp x) :
    psiInv (x : ℂ) = ((Real.log (1 - Real.exp x) / (2 * Real.pi) : ℝ) : ℂ) := by
  unfold psiInv
  have heq : 1 - Complex.exp (x : ℂ) = ((1 - Real.exp x : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp]; push_cast; ring
  rw [heq, logMinus_ofReal_pos hpos]
  push_cast; ring

private theorem psiInv_pos_real {x : ℝ} (hpos : 0 < Real.exp x - 1) :
    psiInv (x : ℂ) =
      ((Real.log (Real.exp x - 1) / (2 * Real.pi) : ℝ) : ℂ) - (1 / 2 : ℂ) * Complex.I := by
  unfold psiInv
  have heq : 1 - Complex.exp (x : ℂ) = -((Real.exp x - 1 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp]; push_cast; ring
  rw [heq, logMinus_ofReal_neg hpos]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  push_cast
  field_simp [hpi]

private theorem psiInv_top (x : ℝ) :
    psiInv ((x : ℂ) + (Real.pi : ℂ) * Complex.I) =
      ((Real.log (1 + Real.exp x) / (2 * Real.pi) : ℝ) : ℂ) := by
  unfold psiInv
  have hpos : 0 < 1 + Real.exp x := by positivity
  have heq : 1 - Complex.exp ((x : ℂ) + (Real.pi : ℂ) * Complex.I) =
      ((1 + Real.exp x : ℝ) : ℂ) := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]
    push_cast; ring
  rw [heq, logMinus_ofReal_pos hpos]
  push_cast; ring

private theorem psiInv_mem_hsmiStrip {z : ℂ} (hz0 : 0 ≤ z.im) (hzpi : z.im ≤ Real.pi)
    (hne : z ≠ 0) :
    psiInv z ∈ hsmiStrip := by
  rcases eq_or_lt_of_le hz0 with h0 | hpos
  · have hz_eq : z = (z.re : ℂ) := Complex.ext rfl h0.symm
    have hne_re : z.re ≠ 0 := fun hr => hne (Complex.ext hr h0.symm)
    rw [hz_eq]
    rcases lt_or_gt_of_ne hne_re with hneg | hpos'
    · rw [psiInv_neg_real (by linarith [Real.exp_lt_one_iff.mpr hneg])]
      simp only [hsmiStrip, Set.mem_ofPred_eq, Complex.ofReal_im]
      norm_num
    · rw [psiInv_pos_real (by linarith [Real.one_lt_exp_iff.mpr hpos'])]
      simp only [hsmiStrip, Set.mem_ofPred_eq, Complex.sub_im, Complex.ofReal_im,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.div_ofNat_re, Complex.one_re,
        Complex.div_ofNat_im, Complex.one_im]
      norm_num
  · rcases eq_or_lt_of_le hzpi with hpi | hlt
    · have hz_eq : z = (z.re : ℂ) + (Real.pi : ℂ) * Complex.I :=
        Complex.ext (by simp) (by simp [hpi])
      rw [hz_eq, psiInv_top]
      simp only [hsmiStrip, Set.mem_ofPred_eq, Complex.ofReal_im]
      norm_num
    · have h := psiInv_mem_hsmiStrip_open hpos hlt
      exact ⟨h.1.le, h.2.le⟩

private def hsmiV (I : HalfSidedModularInclusion H) (z : ℂ) : H →L[ℂ] H :=
  hsmiW I (psiInv z)

private theorem hsmiV_norm_le (I : HalfSidedModularInclusion H) (z : ℂ) :
    ‖hsmiV I z‖ ≤ 1 :=
  hsmiW_norm_le I (psiInv z)

private theorem hsmiV_continuousOn (I : HalfSidedModularInclusion H) (y x : H) :
    ContinuousOn (fun z => inner ℂ y (hsmiV I z x))
      ({z : ℂ | 0 ≤ z.im ∧ z.im ≤ Real.pi} \ {0}) := by
  refine (hsmiW_continuousOn I y x).comp ?_ (fun z hz => psiInv_mem_hsmiStrip hz.1.1 hz.1.2 hz.2)
  intro z hz
  exact (psiInv_differentiableAt hz.1.1 hz.1.2 hz.2).continuousAt.continuousWithinAt

private theorem hsmiV_differentiableAt (I : HalfSidedModularInclusion H) (y x : H)
    {z : ℂ} (hz0 : 0 < z.im) (hzpi : z.im < Real.pi) :
    DifferentiableAt ℂ (fun w => inner ℂ y (hsmiV I w x)) z := by
  have hne : z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hz0; exact lt_irrefl _ hz0
  have hpsi := psiInv_mem_hsmiStrip_open hz0 hzpi
  exact (hsmiW_differentiableAt I y x hpsi.1 hpsi.2).comp z
    (psiInv_differentiableAt hz0.le hzpi.le hne)

private theorem hsmiV_real_isModularHermitian (I : HalfSidedModularInclusion H)
    {s : ℝ} (hs : s ≠ 0) :
    IsModularHermitian I.modN (hsmiV I (s : ℂ)) := by
  unfold hsmiV
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · rw [psiInv_neg_real (by linarith [Real.exp_lt_one_iff.mpr hneg])]
    have hlog : Real.log (1 - Real.exp s) / (2 * Real.pi) ≤ 0 := by
      refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
      exact Real.log_nonpos (by linarith [Real.exp_lt_one_iff.mpr hneg])
        (by linarith [Real.exp_pos s])
    exact hsmiW_nonpos_isModularHermitian I hlog
  · rw [psiInv_pos_real (by linarith [Real.one_lt_exp_iff.mpr hpos])]
    exact hsmiW_lower_isModularHermitian I _

private theorem hsmiV_top_isModularHermitian (I : HalfSidedModularInclusion H) (s : ℝ) :
    IsModularHermitian I.modN
      (I.modN.jConjugate (hsmiV I ((s : ℂ) + (Real.pi : ℂ) * Complex.I))) := by
  unfold hsmiV
  rw [psiInv_top]
  have hlog : 0 ≤ Real.log (1 + Real.exp s) / (2 * Real.pi) := by
    refine div_nonneg ?_ (by positivity)
    exact Real.log_nonneg (by linarith [Real.exp_pos s])
  exact hsmiW_jConj_nonneg_isModularHermitian I hlog

private theorem hsmiV_xi (I : HalfSidedModularInclusion H) {z : ℂ}
    (hz0 : 0 ≤ z.im) (hzpi : z.im ≤ Real.pi) (hne : z ≠ 0) :
    hsmiV I z I.xi = I.xi :=
  hsmiW_xi I (psiInv_mem_hsmiStrip hz0 hzpi hne)

private def gKern (n : ℕ) (w : ℂ) : ℂ :=
  ((Real.sqrt (((n : ℝ) + 1) / Real.pi) : ℝ) : ℂ) *
    Complex.exp (-((((n : ℝ) + 1 : ℝ) : ℂ)) * w ^ 2)

private def gKern' (n : ℕ) (w : ℂ) : ℂ :=
  -2 * (((n : ℝ) + 1 : ℝ) : ℂ) * w * gKern n w

private def gKern'' (n : ℕ) (w : ℂ) : ℂ :=
  (-2 * (((n : ℝ) + 1 : ℝ) : ℂ) + 4 * (((n : ℝ) + 1 : ℝ) : ℂ) ^ 2 * w ^ 2) * gKern n w

private theorem gKern_norm (n : ℕ) (w : ℂ) :
    ‖gKern n w‖ =
      Real.sqrt (((n : ℝ) + 1) / Real.pi) * Real.exp (((n : ℝ) + 1) * (w.im ^ 2 - w.re ^ 2)) := by
  unfold gKern
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp]
  congr 2
  have hre : (-((((n : ℝ) + 1 : ℝ) : ℂ)) * w ^ 2).re =
      ((n : ℝ) + 1) * (w.im ^ 2 - w.re ^ 2) := by
    simp only [sq, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_im, neg_zero, zero_mul, sub_zero]
    ring
  exact hre

private theorem gKern_conj (n : ℕ) (w : ℂ) :
    starRingEnd ℂ (gKern n w) = gKern n (starRingEnd ℂ w) := by
  unfold gKern
  simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, map_pow]

private theorem gKern_real_eq (n : ℕ) (t : ℝ) :
    gKern n (t : ℂ) =
      ((Real.sqrt (((n : ℝ) + 1) / Real.pi) * Real.exp (-((n : ℝ) + 1) * t ^ 2) : ℝ) : ℂ) := by
  unfold gKern
  rw [Complex.ofReal_mul, Complex.ofReal_exp]
  congr 2
  push_cast; ring

private theorem gKern_integrable (n : ℕ) (z : ℂ) :
    Integrable (fun t : ℝ => gKern n ((t : ℂ) - z)) := by
  set m : ℝ := (n : ℝ) + 1
  have hm : 0 < m := by positivity
  have hdom : Integrable (fun t : ℝ =>
      (Real.sqrt (m / Real.pi) * Real.exp (m * z.im ^ 2)) *
        Real.exp (-m * (t - z.re) ^ 2)) :=
    ((integrable_exp_neg_mul_sq hm).comp_sub_right z.re).const_mul _
  refine hdom.mono' (by unfold gKern; fun_prop : Continuous fun t : ℝ =>
      gKern n ((t : ℂ) - z)).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [gKern_norm]
  have hre : ((t : ℂ) - z).re = t - z.re := by simp
  have him : ((t : ℂ) - z).im = -z.im := by simp
  rw [hre, him, neg_sq]
  have hexp : Real.exp (m * (z.im ^ 2 - (t - z.re) ^ 2)) =
      Real.exp (m * z.im ^ 2) * Real.exp (-m * (t - z.re) ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  change Real.sqrt (m / Real.pi) * Real.exp (m * (z.im ^ 2 - (t - z.re) ^ 2)) ≤ _
  rw [hexp, mul_assoc]

private theorem gKern_integral_norm (n : ℕ) (z : ℂ) :
    ∫ t : ℝ, ‖gKern n ((t : ℂ) - z)‖ = Real.exp (((n : ℝ) + 1) * z.im ^ 2) := by
  set m : ℝ := (n : ℝ) + 1
  have hm : 0 < m := by positivity
  have hfun : (fun t : ℝ => ‖gKern n ((t : ℂ) - z)‖) = fun t : ℝ =>
      (Real.sqrt (m / Real.pi) * Real.exp (m * z.im ^ 2)) * Real.exp (-m * (t - z.re) ^ 2) := by
    funext t
    rw [gKern_norm]
    have hre : ((t : ℂ) - z).re = t - z.re := by simp
    have him : ((t : ℂ) - z).im = -z.im := by simp
    rw [hre, him, neg_sq]
    have hexp : Real.exp (m * (z.im ^ 2 - (t - z.re) ^ 2)) =
        Real.exp (m * z.im ^ 2) * Real.exp (-m * (t - z.re) ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    change Real.sqrt (m / Real.pi) * Real.exp (m * (z.im ^ 2 - (t - z.re) ^ 2)) = _
    rw [hexp, mul_assoc]
  rw [hfun, integral_const_mul, integral_sub_right_eq_self (fun u => Real.exp (-m * u ^ 2)) z.re,
    integral_gaussian m]
  have hprod : Real.sqrt (m / Real.pi) * Real.sqrt (Real.pi / m) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have h1 : (m / Real.pi) * (Real.pi / m) = 1 := by
      field_simp [hm.ne', Real.pi_pos.ne']
    rw [h1, Real.sqrt_one]
  calc
    Real.sqrt (m / Real.pi) * Real.exp (m * z.im ^ 2) * Real.sqrt (Real.pi / m) =
        (Real.sqrt (m / Real.pi) * Real.sqrt (Real.pi / m)) * Real.exp (m * z.im ^ 2) := by ring
    _ = Real.exp (m * z.im ^ 2) := by rw [hprod, one_mul]

private theorem gKern_real_integral (n : ℕ) (s : ℝ) :
    ∫ t : ℝ, gKern n ((t : ℂ) - (s : ℂ)) = 1 := by
  have hfun : (fun t : ℝ => gKern n ((t : ℂ) - (s : ℂ))) =
      fun t : ℝ => ((‖gKern n ((t : ℂ) - (s : ℂ))‖ : ℝ) : ℂ) := by
    funext t
    rw [show ((t : ℂ) - (s : ℂ)) = ((t - s : ℝ) : ℂ) by push_cast; ring, gKern_real_eq,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hfun, integral_complex_ofReal, gKern_integral_norm n (s : ℂ)]
  simp

private theorem hasDerivAt_gKern (n : ℕ) (w : ℂ) :
    HasDerivAt (gKern n) (gKern' n w) w := by
  unfold gKern gKern'
  have h1 : HasDerivAt (fun u : ℂ => -((((n : ℝ) + 1 : ℝ) : ℂ)) * u ^ 2)
      (-2 * (((n : ℝ) + 1 : ℝ) : ℂ) * w) w := by
    have hsq : HasDerivAt (fun u : ℂ => u ^ 2) (2 * w) w := by
      simpa using (hasDerivAt_pow 2 w)
    refine (hsq.const_mul (-((((n : ℝ) + 1 : ℝ) : ℂ)))).congr_deriv ?_
    ring
  refine (h1.cexp.const_mul (((Real.sqrt (((n : ℝ) + 1) / Real.pi) : ℝ) : ℂ))).congr_deriv ?_
  unfold gKern
  ring

private theorem hasDerivAt_gKern' (n : ℕ) (w : ℂ) :
    HasDerivAt (gKern' n) (gKern'' n w) w := by
  unfold gKern' gKern''
  have h1 : HasDerivAt (fun u : ℂ => -2 * (((n : ℝ) + 1 : ℝ) : ℂ) * u)
      (-2 * (((n : ℝ) + 1 : ℝ) : ℂ)) w := by
    simpa using (hasDerivAt_id w).const_mul (-2 * (((n : ℝ) + 1 : ℝ) : ℂ))
  refine (h1.mul (hasDerivAt_gKern n w)).congr_deriv ?_
  unfold gKern'
  ring

private theorem gKern'_integrable (n : ℕ) (z : ℂ) :
    Integrable (fun t : ℝ => gKern' n ((t : ℂ) - z)) := by
  set m : ℝ := (n : ℝ) + 1
  have hm : 0 < m := by positivity
  let K : ℝ := 2 * m * Real.sqrt (m / Real.pi) * Real.exp (m * z.im ^ 2) *
    (Real.sqrt (2 / m) + |z.im| + 1)
  have hdom : Integrable (fun t : ℝ => K * Real.exp (-(m / 2) * (t - z.re) ^ 2)) :=
    ((integrable_exp_neg_mul_sq (by positivity : 0 < m / 2)).comp_sub_right z.re).const_mul K
  refine hdom.mono' (by unfold gKern' gKern; fun_prop : Continuous fun t : ℝ =>
      gKern' n ((t : ℂ) - z)).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  unfold gKern'
  rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg hm.le, gKern_norm]
  have hre : ((t : ℂ) - z).re = t - z.re := by simp
  have him : ((t : ℂ) - z).im = -z.im := by simp
  rw [hre, him, neg_sq]
  have hnorm_sub : ‖(t : ℂ) - z‖ ≤ |t - z.re| + |z.im| := by
    have h1 := Complex.norm_le_abs_re_add_abs_im ((t : ℂ) - z)
    simpa only [hre, him, abs_neg] using h1
  have hlin : |t - z.re| * Real.exp (-(m / 2) * (t - z.re) ^ 2) ≤ Real.sqrt (2 / m) + 1 := by
    have hx : (m / 2) * (t - z.re) ^ 2 ≤ Real.exp ((m / 2) * (t - z.re) ^ 2) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    have h1 : |t - z.re| ≤ (Real.sqrt (2 / m) + 1) * Real.exp ((m / 2) * (t - z.re) ^ 2) := by
      rcases le_or_gt |t - z.re| 1 with hle1 | hgt1
      · calc
          |t - z.re| ≤ 1 := hle1
          _ ≤ (Real.sqrt (2 / m) + 1) * 1 := by linarith [Real.sqrt_nonneg (2 / m)]
          _ ≤ (Real.sqrt (2 / m) + 1) * Real.exp ((m / 2) * (t - z.re) ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity)) (by positivity)
      · have hsq : |t - z.re| ≤ (t - z.re) ^ 2 := by
          nlinarith [sq_abs (t - z.re)]
        have h2 : (t - z.re) ^ 2 ≤ (2 / m) * Real.exp ((m / 2) * (t - z.re) ^ 2) := by
          have := mul_le_mul_of_nonneg_left hx (show 0 ≤ 2 / m by positivity)
          have hcancel : (2 / m) * ((m / 2) * (t - z.re) ^ 2) = (t - z.re) ^ 2 := by
            field_simp [hm.ne']
          linarith
        have h2m : 2 / m ≤ Real.sqrt (2 / m) + 1 := by
          have hm1 : 1 ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) n]
          have hle2 : 2 / m ≤ 2 := by
            rw [div_le_iff₀ hm]; linarith
          have hsqrt1 : 1 ≤ Real.sqrt (2 / m) ∨ 2 / m ≤ 1 := by
            rcases le_or_gt (2 / m) 1 with h | h
            · exact Or.inr h
            · exact Or.inl (by rw [Real.le_sqrt zero_le_one (by positivity)]; linarith)
          rcases hsqrt1 with h | h
          · linarith
          · linarith [Real.sqrt_nonneg (2 / m)]
        exact hsq.trans (h2.trans (mul_le_mul_of_nonneg_right h2m (Real.exp_pos _).le))
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(m / 2) * (t - z.re) ^ 2)).le
    have hcan : (m / 2) * (t - z.re) ^ 2 + -(m / 2) * (t - z.re) ^ 2 = 0 := by ring
    rwa [mul_assoc, ← Real.exp_add, hcan, Real.exp_zero, mul_one] at hmul
  have hexp_split : Real.exp (m * (z.im ^ 2 - (t - z.re) ^ 2)) =
      Real.exp (m * z.im ^ 2) * Real.exp (-(m / 2) * (t - z.re) ^ 2) *
        Real.exp (-(m / 2) * (t - z.re) ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hle1 : Real.exp (-(m / 2) * (t - z.re) ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (t - z.re)])
  have hcomb : ‖(t : ℂ) - z‖ * Real.exp (-(m / 2) * (t - z.re) ^ 2) ≤
      Real.sqrt (2 / m) + |z.im| + 1 := by
    calc
      ‖(t : ℂ) - z‖ * Real.exp (-(m / 2) * (t - z.re) ^ 2)
          ≤ (|t - z.re| + |z.im|) * Real.exp (-(m / 2) * (t - z.re) ^ 2) :=
        mul_le_mul_of_nonneg_right hnorm_sub (Real.exp_pos _).le
      _ = |t - z.re| * Real.exp (-(m / 2) * (t - z.re) ^ 2) +
          |z.im| * Real.exp (-(m / 2) * (t - z.re) ^ 2) := by ring
      _ ≤ (Real.sqrt (2 / m) + 1) + |z.im| * 1 :=
        add_le_add hlin (mul_le_mul_of_nonneg_left hle1 (abs_nonneg _))
      _ = Real.sqrt (2 / m) + |z.im| + 1 := by ring
  change 2 * m * ‖(t : ℂ) - z‖ *
      (Real.sqrt (m / Real.pi) * Real.exp (m * (z.im ^ 2 - (t - z.re) ^ 2))) ≤ _
  rw [hexp_split]
  have hnn : 0 ≤ 2 * m * Real.sqrt (m / Real.pi) * Real.exp (m * z.im ^ 2) *
      Real.exp (-(m / 2) * (t - z.re) ^ 2) := by positivity
  have hkey := mul_le_mul_of_nonneg_left hcomb hnn
  dsimp [K]
  linarith

private theorem gKern_taylor_bound (n : ℕ) (z₀ : ℂ) (y₀ : ℝ) :
    ∃ B : ℝ → ℝ, Integrable B ∧ (∀ t : ℝ, 0 ≤ B t) ∧
      ∀ (t : ℝ) (w : ℂ), w ∈ Metric.ball z₀ 1 →
        ‖gKern n ((t : ℂ) + (y₀ : ℂ) * Complex.I - w) -
          gKern n ((t : ℂ) + (y₀ : ℂ) * Complex.I - z₀) -
          (w - z₀) * (-gKern' n ((t : ℂ) + (y₀ : ℂ) * Complex.I - z₀))‖ ≤
          B t * ‖w - z₀‖ ^ 2 := by
  set m : ℝ := (n : ℝ) + 1
  have hm : 0 < m := by positivity
  let R : ℝ := |y₀ - z₀.im| + 2
  let C₀ : ℝ := (2 * m + 4 * m ^ 2 * (8 / m + 2 * R ^ 2 + 2)) *
    Real.sqrt (m / Real.pi) * Real.exp (m * R ^ 2 + m)
  let B : ℝ → ℝ := fun t => C₀ * Real.exp (-(m / 4) * (t - z₀.re) ^ 2)
  refine ⟨B, ((integrable_exp_neg_mul_sq (by positivity : 0 < m / 4)).comp_sub_right
      z₀.re).const_mul C₀, fun t => by dsimp [B, C₀]; positivity, fun t w hw => ?_⟩
  let a : ℂ := (t : ℂ) + (y₀ : ℂ) * Complex.I
  have hdist : ‖w - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hsub_ball : Metric.closedBall z₀ ‖w - z₀‖ ⊆ Metric.ball z₀ 1 := fun v hv => by
    rw [Metric.mem_closedBall, dist_eq_norm] at hv
    rw [Metric.mem_ball, dist_eq_norm]
    exact hv.trans_lt hdist
  have hbd2 : ∀ v ∈ Metric.ball z₀ 1, ‖gKern'' n (a - v)‖ ≤ B t := by
    intro v hv
    have hdv : ‖v - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hv
    have hvre : |v.re - z₀.re| ≤ 1 :=
      (show |v.re - z₀.re| ≤ ‖v - z₀‖ by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (v - z₀)).trans hdv.le
    have hvim : |v.im - z₀.im| ≤ 1 :=
      (show |v.im - z₀.im| ≤ ‖v - z₀‖ by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (v - z₀)).trans hdv.le
    have him_av : |(a - v).im| ≤ R := by
      have h1 : (a - v).im = (y₀ - z₀.im) - (v.im - z₀.im) := by
        simp only [a, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
        ring
      rw [h1]
      exact (abs_sub _ _).trans (by dsimp [R]; linarith)
    have hre_av : (a - v).re = (t - z₀.re) - (v.re - z₀.re) := by
      simp only [a, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      ring
    have hsq_re : (1 / 2 : ℝ) * (t - z₀.re) ^ 2 - 1 ≤ (a - v).re ^ 2 := by
      rw [hre_av]
      have h1 : (v.re - z₀.re) ^ 2 ≤ 1 := by
        nlinarith [sq_abs (v.re - z₀.re), abs_nonneg (v.re - z₀.re), hvre]
      nlinarith [sq_nonneg ((t - z₀.re) / 2 - (v.re - z₀.re))]
    have hnorm_av_sq : ‖a - v‖ ^ 2 ≤ 2 * (t - z₀.re) ^ 2 + 2 * R ^ 2 + 2 := by
      have h1 : ‖a - v‖ ^ 2 = (a - v).re ^ 2 + (a - v).im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [h1, hre_av]
      have h2 : (v.re - z₀.re) ^ 2 ≤ 1 := by
        nlinarith [sq_abs (v.re - z₀.re), abs_nonneg (v.re - z₀.re), hvre]
      have h3 : (a - v).im ^ 2 ≤ R ^ 2 := by
        nlinarith [sq_abs (a - v).im, abs_nonneg (a - v).im, him_av]
      nlinarith [sq_nonneg ((t - z₀.re) + (v.re - z₀.re))]
    have hgk_bd : ‖gKern n (a - v)‖ ≤
        Real.sqrt (m / Real.pi) * Real.exp (m * R ^ 2 + m) *
          Real.exp (-(m / 2) * (t - z₀.re) ^ 2) := by
      rw [gKern_norm]
      have h1 : Real.exp (m * ((a - v).im ^ 2 - (a - v).re ^ 2)) ≤
          Real.exp (m * R ^ 2 + m) * Real.exp (-(m / 2) * (t - z₀.re) ^ 2) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h3 : (a - v).im ^ 2 ≤ R ^ 2 := by
          nlinarith [sq_abs (a - v).im, abs_nonneg (a - v).im, him_av]
        nlinarith
      calc
        Real.sqrt (m / Real.pi) * Real.exp (m * ((a - v).im ^ 2 - (a - v).re ^ 2)) ≤
            Real.sqrt (m / Real.pi) *
              (Real.exp (m * R ^ 2 + m) * Real.exp (-(m / 2) * (t - z₀.re) ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
        _ = _ := by ring
    have hpoly : ‖(-2 * (((n : ℝ) + 1 : ℝ) : ℂ) +
        4 * (((n : ℝ) + 1 : ℝ) : ℂ) ^ 2 * (a - v) ^ 2)‖ ≤
        2 * m + 4 * m ^ 2 * (2 * (t - z₀.re) ^ 2 + 2 * R ^ 2 + 2) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hm.le]
      · rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hm.le]
        exact mul_le_mul_of_nonneg_left hnorm_av_sq (by positivity)
    have hquad_exp : (2 * (t - z₀.re) ^ 2) * Real.exp (-(m / 4) * (t - z₀.re) ^ 2) ≤
        8 / m := by
      have hx : (m / 4) * (t - z₀.re) ^ 2 ≤ Real.exp ((m / 4) * (t - z₀.re) ^ 2) :=
        (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
      have h1 := mul_le_mul_of_nonneg_left hx (show 0 ≤ 8 / m by positivity)
      have hcan : (8 / m) * ((m / 4) * (t - z₀.re) ^ 2) = 2 * (t - z₀.re) ^ 2 := by
        field_simp [hm.ne']; ring
      rw [hcan] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(m / 4) * (t - z₀.re) ^ 2)).le
      have hcan2 : (m / 4) * (t - z₀.re) ^ 2 + -(m / 4) * (t - z₀.re) ^ 2 = 0 := by ring
      rwa [mul_assoc (8 / m), ← Real.exp_add, hcan2, Real.exp_zero, mul_one] at h2
    have hle1 : Real.exp (-(m / 4) * (t - z₀.re) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (t - z₀.re)])
    have hexp_half : Real.exp (-(m / 2) * (t - z₀.re) ^ 2) =
        Real.exp (-(m / 4) * (t - z₀.re) ^ 2) * Real.exp (-(m / 4) * (t - z₀.re) ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hterm_bd : (2 * m + 4 * m ^ 2 * (2 * (t - z₀.re) ^ 2 + 2 * R ^ 2 + 2)) *
        Real.exp (-(m / 4) * (t - z₀.re) ^ 2) ≤
        2 * m + 4 * m ^ 2 * (8 / m + 2 * R ^ 2 + 2) := by
      have hnn1 : 0 ≤ 2 * m + 4 * m ^ 2 * (2 * R ^ 2 + 2) := by positivity
      have hmul1 : (2 * m + 4 * m ^ 2 * (2 * R ^ 2 + 2)) *
          Real.exp (-(m / 4) * (t - z₀.re) ^ 2) ≤
          2 * m + 4 * m ^ 2 * (2 * R ^ 2 + 2) := by nlinarith
      have hmul2 : (4 * m ^ 2) * (2 * (t - z₀.re) ^ 2 * Real.exp (-(m / 4) * (t - z₀.re) ^ 2)) ≤
          (4 * m ^ 2) * (8 / m) := mul_le_mul_of_nonneg_left hquad_exp (by positivity)
      linarith
    unfold gKern''
    rw [norm_mul]
    refine (mul_le_mul hpoly hgk_bd (norm_nonneg _) (by positivity)).trans ?_
    rw [hexp_half]
    have hnn : 0 ≤ Real.sqrt (m / Real.pi) * Real.exp (m * R ^ 2 + m) *
        Real.exp (-(m / 4) * (t - z₀.re) ^ 2) := by positivity
    have hkey := mul_le_mul_of_nonneg_left hterm_bd hnn
    dsimp [B, C₀]
    linarith
  let remFn : ℂ → ℂ := fun u =>
    gKern n (a - u) - gKern n (a - z₀) - (u - z₀) * (-gKern' n (a - z₀))
  have hrem_deriv : ∀ u : ℂ, HasDerivAt remFn (-gKern' n (a - u) - (-gKern' n (a - z₀))) u := by
    intro u
    have hf1 : HasDerivAt (fun x : ℂ => gKern n (a - x)) (-gKern' n (a - u)) u := by
      have hsub : HasDerivAt (fun x : ℂ => a - x) (-1) u := (hasDerivAt_id u).const_sub a
      have hc := (hasDerivAt_gKern n (a - u)).comp u hsub
      simpa only [Function.comp_def, mul_neg, mul_one] using hc
    have hf2 : HasDerivAt (fun x : ℂ => (x - z₀) * (-gKern' n (a - z₀)))
        (-gKern' n (a - z₀)) u := by
      simpa using ((hasDerivAt_id u).sub_const z₀).mul_const (-gKern' n (a - z₀))
    exact (hf1.sub_const _).sub hf2
  have hg'_deriv : ∀ u : ℂ, HasDerivAt (fun x : ℂ => -gKern' n (a - x)) (gKern'' n (a - u)) u := by
    intro u
    have hsub : HasDerivAt (fun x : ℂ => a - x) (-1) u := (hasDerivAt_id u).const_sub a
    have hc : HasDerivAt (fun x : ℂ => gKern' n (a - x)) (-gKern'' n (a - u)) u := by
      have hc0 := (hasDerivAt_gKern' n (a - u)).comp u hsub
      simpa only [Function.comp_def, mul_neg, mul_one] using hc0
    have hneg : HasDerivAt (fun x : ℂ => -gKern' n (a - x)) (-(-gKern'' n (a - u))) u := hc.neg
    rwa [neg_neg] at hneg
  have hrem_bd : ∀ u ∈ Metric.closedBall z₀ ‖w - z₀‖,
      ‖deriv remFn u‖ ≤ B t * ‖w - z₀‖ := by
    intro u hu
    rw [(hrem_deriv u).deriv]
    have h1 := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := fun x : ℂ => -gKern' n (a - x)) (C := B t)
      (fun v _ => (hg'_deriv v).differentiableAt)
      (fun v hv => by rw [(hg'_deriv v).deriv]; exact hbd2 v (hsub_ball hv))
      (convex_closedBall z₀ ‖w - z₀‖) (Metric.mem_closedBall_self (norm_nonneg _)) hu
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by dsimp [B, C₀]; positivity))
    simpa [Metric.mem_closedBall, dist_eq_norm] using hu
  have hw_cb : w ∈ Metric.closedBall z₀ ‖w - z₀‖ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
  have hfinal := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := remFn) (C := B t * ‖w - z₀‖)
    (fun u _ => (hrem_deriv u).differentiableAt)
    hrem_bd (convex_closedBall z₀ ‖w - z₀‖)
    (Metric.mem_closedBall_self (norm_nonneg _)) hw_cb
  have hrem0 : remFn z₀ = 0 := by simp [remFn]
  rw [hrem0, sub_zero, mul_assoc, ← sq] at hfinal
  exact hfinal

private theorem tendsto_gaussian_conv_of_continuousAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {φ : ℝ → E} {C : ℝ} (hC : 0 ≤ C) (hmeas : AEStronglyMeasurable φ volume)
    (hbd : ∀ t : ℝ, ‖φ t‖ ≤ C) {s : ℝ} (hcont : ContinuousAt φ s) :
    Tendsto (fun n : ℕ => ∫ t : ℝ, gKern n ((t : ℂ) - (s : ℂ)) • φ t) atTop (𝓝 (φ s)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (by positivity)
  have htail : Tendsto (fun n : ℕ =>
      (2 * Real.sqrt 2 * C) * Real.exp (-(((n : ℝ) + 1) / 2) * δ ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => -(((n : ℝ) + 1) / 2) * δ ^ 2) atTop atBot := by
      have hpos : 0 < δ ^ 2 / 2 := by positivity
      have hlin : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (δ ^ 2 / 2)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hpos
      exact (tendsto_neg_atTop_atBot.comp hlin).congr fun n => by dsimp; ring
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp h1).const_mul (2 * Real.sqrt 2 * C)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htail) (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  set m : ℝ := (n : ℝ) + 1
  have hm : 0 < m := by positivity
  have hint1 : Integrable (fun t : ℝ => gKern n ((t : ℂ) - (s : ℂ)) • φ t) :=
    ((gKern_integrable n (s : ℂ)).norm.mul_const C).mono'
      ((gKern_integrable n (s : ℂ)).aestronglyMeasurable.smul hmeas)
      (ae_of_all _ fun t => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hbd t) (norm_nonneg _))
  have hint2 : Integrable (fun t : ℝ => gKern n ((t : ℂ) - (s : ℂ)) • φ s) :=
    (gKern_integrable n (s : ℂ)).smul_const (φ s)
  have hsub_eq : (∫ t : ℝ, gKern n ((t : ℂ) - (s : ℂ)) • φ t) - φ s =
      ∫ t : ℝ, gKern n ((t : ℂ) - (s : ℂ)) • (φ t - φ s) := by
    have hconst : ∫ t : ℝ, gKern n ((t : ℂ) - (s : ℂ)) • φ s = φ s := by
      rw [integral_smul_const, gKern_real_integral n s, one_smul]
    conv_lhs => rw [← hconst]
    rw [← integral_sub hint1 hint2]
    exact integral_congr_ae (ae_of_all _ fun t => by dsimp only; rw [smul_sub])
  rw [dist_eq_norm, hsub_eq]
  let g1 : ℝ → ℝ := fun t => (ε / 2) * ‖gKern n ((t : ℂ) - (s : ℂ))‖
  let g2 : ℝ → ℝ := fun t =>
    (2 * C * Real.exp (-(m / 2) * δ ^ 2) * Real.sqrt (m / Real.pi)) *
      Real.exp (-(m / 2) * (t - s) ^ 2)
  have hg1_int : Integrable g1 := (gKern_integrable n (s : ℂ)).norm.const_mul (ε / 2)
  have hg2_int : Integrable g2 :=
    ((integrable_exp_neg_mul_sq (by positivity : 0 < m / 2)).comp_sub_right s).const_mul _
  have hpt : ∀ t : ℝ, ‖gKern n ((t : ℂ) - (s : ℂ)) • (φ t - φ s)‖ ≤ g1 t + g2 t := by
    intro t
    rw [norm_smul]
    by_cases hlt : |t - s| < δ
    · have hclose : ‖φ t - φ s‖ < ε / 2 := by
        simpa only [Real.dist_eq, dist_eq_norm] using hδ hlt
      have hg2_nn : 0 ≤ g2 t := by dsimp [g2]; positivity
      have h1 : ‖gKern n ((t : ℂ) - (s : ℂ))‖ * ‖φ t - φ s‖ ≤ g1 t := by
        dsimp [g1]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hclose.le (norm_nonneg _)
      linarith
    · have hge : δ ≤ |t - s| := not_lt.mp hlt
      have hsq : δ ^ 2 ≤ (t - s) ^ 2 := by
        nlinarith [sq_abs (t - s), hδpos.le]
      have hnorm_diff : ‖φ t - φ s‖ ≤ 2 * C := by
        refine (norm_sub_le _ _).trans ?_
        linarith [hbd t, hbd s]
      have hgk : ‖gKern n ((t : ℂ) - (s : ℂ))‖ ≤
          Real.sqrt (m / Real.pi) * Real.exp (-(m / 2) * δ ^ 2) *
            Real.exp (-(m / 2) * (t - s) ^ 2) := by
        rw [gKern_norm]
        have hre : ((t : ℂ) - (s : ℂ)).re = t - s := by simp
        have him : ((t : ℂ) - (s : ℂ)).im = 0 := by simp
        rw [hre, him]
        have hexp : Real.exp (m * (0 ^ 2 - (t - s) ^ 2)) =
            Real.exp (-(m / 2) * (t - s) ^ 2) * Real.exp (-(m / 2) * (t - s) ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
        change Real.sqrt (m / Real.pi) * Real.exp (m * (0 ^ 2 - (t - s) ^ 2)) ≤ _
        rw [hexp, mul_assoc]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le) (Real.sqrt_nonneg _)
      have h2 : ‖gKern n ((t : ℂ) - (s : ℂ))‖ * ‖φ t - φ s‖ ≤ g2 t := by
        calc
          ‖gKern n ((t : ℂ) - (s : ℂ))‖ * ‖φ t - φ s‖ ≤
              (Real.sqrt (m / Real.pi) * Real.exp (-(m / 2) * δ ^ 2) *
                Real.exp (-(m / 2) * (t - s) ^ 2)) * (2 * C) :=
            mul_le_mul hgk hnorm_diff (norm_nonneg _) (by positivity)
          _ = g2 t := by dsimp [g2]; ring
      have hg1_nn : 0 ≤ g1 t := by dsimp [g1]; positivity
      linarith
  have hnorm_int := norm_integral_le_of_norm_le (hg1_int.add hg2_int) (ae_of_all _ hpt)
  change ‖∫ t : ℝ, gKern n ((t : ℂ) - (s : ℂ)) • (φ t - φ s)‖ ≤ ∫ t : ℝ, g1 t + g2 t at hnorm_int
  rw [integral_add hg1_int hg2_int] at hnorm_int
  have hig1 : ∫ t : ℝ, g1 t = ε / 2 := by
    dsimp [g1]
    rw [integral_const_mul, gKern_integral_norm n (s : ℂ)]
    simp
  have hig2 : ∫ t : ℝ, g2 t = (2 * Real.sqrt 2 * C) * Real.exp (-(m / 2) * δ ^ 2) := by
    dsimp [g2]
    rw [integral_const_mul,
      integral_sub_right_eq_self (fun u => Real.exp (-(m / 2) * u ^ 2)) s,
      integral_gaussian (m / 2)]
    have hsqrt : Real.sqrt (m / Real.pi) * Real.sqrt (Real.pi / (m / 2)) = Real.sqrt 2 := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp [hm.ne', Real.pi_pos.ne']
    calc
      2 * C * Real.exp (-(m / 2) * δ ^ 2) * Real.sqrt (m / Real.pi) *
          Real.sqrt (Real.pi / (m / 2)) =
        2 * C * Real.exp (-(m / 2) * δ ^ 2) *
          (Real.sqrt (m / Real.pi) * Real.sqrt (Real.pi / (m / 2))) := by ring
      _ = 2 * Real.sqrt 2 * C * Real.exp (-(m / 2) * δ ^ 2) := by rw [hsqrt]; ring
  rw [hig1, hig2] at hnorm_int
  have hlt := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
  linarith

private def rieszOpOfIntegral (K : ℝ → ℂ) (hK : Integrable K) (A : ℝ → H →L[ℂ] H)
    (hA_cont : ∀ y x : H, Continuous (fun t => inner ℂ y (A t x)))
    (hA_bd : ∀ t : ℝ, ‖A t‖ ≤ 1) : H →L[ℂ] H :=
  have hint : ∀ y x : H, Integrable (fun t : ℝ => K t * inner ℂ y (A t x)) := fun y x => by
    refine (hK.norm.mul_const (‖y‖ * ‖x‖)).mono'
      (hK.aestronglyMeasurable.mul (hA_cont y x).aestronglyMeasurable)
      (ae_of_all _ fun t => ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg y))
    exact ((A t).le_opNorm x).trans
      (by simpa using mul_le_mul_of_nonneg_right (hA_bd t) (norm_nonneg x))
  have hnorm_form : ∀ y x : H,
      ‖∫ t : ℝ, K t * inner ℂ y (A t x)‖ ≤ (∫ t : ℝ, ‖K t‖) * (‖y‖ * ‖x‖) := fun y x => by
    calc
      ‖∫ t : ℝ, K t * inner ℂ y (A t x)‖ ≤ ∫ t : ℝ, ‖K t‖ * (‖y‖ * ‖x‖) :=
        norm_integral_le_of_norm_le (hK.norm.mul_const _) (ae_of_all _ fun t => by
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg y))
          exact ((A t).le_opNorm x).trans
            (by simpa using mul_le_mul_of_nonneg_right (hA_bd t) (norm_nonneg x)))
      _ = (∫ t : ℝ, ‖K t‖) * (‖y‖ * ‖x‖) := integral_mul_const _ _
  let form : H → H →L[ℂ] ℂ := fun x =>
    LinearMap.mkContinuous
      { toFun := fun y => starRingEnd ℂ (∫ t : ℝ, K t * inner ℂ y (A t x))
        map_add' := fun y₁ y₂ => by
          have hadd : (fun t : ℝ => K t * inner ℂ (y₁ + y₂) (A t x)) =
              fun t => K t * inner ℂ y₁ (A t x) + K t * inner ℂ y₂ (A t x) := by
            funext t; rw [inner_add_left, mul_add]
          rw [hadd, integral_add (hint y₁ x) (hint y₂ x), map_add]
        map_smul' := fun c y => by
          have hsm : (fun t : ℝ => K t * inner ℂ (c • y) (A t x)) =
              fun t => starRingEnd ℂ c * (K t * inner ℂ y (A t x)) := by
            funext t; rw [inner_smul_left]; ring
          rw [hsm, integral_const_mul, map_mul, starRingEnd_self_apply]
          rfl }
      ((∫ t : ℝ, ‖K t‖) * ‖x‖)
      (fun y => by
        change ‖starRingEnd ℂ (∫ t : ℝ, K t * inner ℂ y (A t x))‖ ≤ _
        rw [Complex.norm_conj]
        exact (hnorm_form y x).trans_eq (by ring))
  let toVec : H → H := fun x => (InnerProductSpace.toDual ℂ H).symm (form x)
  have hinner : ∀ y x : H, inner ℂ y (toVec x) = ∫ t : ℝ, K t * inner ℂ y (A t x) := fun y x => by
    dsimp [toVec]
    rw [← inner_conj_symm, InnerProductSpace.toDual_symm_apply]
    change starRingEnd ℂ (starRingEnd ℂ _) = _
    exact starRingEnd_self_apply _
  LinearMap.mkContinuous
    { toFun := toVec
      map_add' := fun x₁ x₂ => by
        apply ext_inner_left ℂ
        intro y
        rw [inner_add_right, hinner, hinner, hinner]
        have hadd : (fun t : ℝ => K t * inner ℂ y (A t (x₁ + x₂))) =
            fun t => K t * inner ℂ y (A t x₁) + K t * inner ℂ y (A t x₂) := by
          funext t; rw [map_add, inner_add_right, mul_add]
        rw [hadd, integral_add (hint y x₁) (hint y x₂)]
      map_smul' := fun c x => by
        apply ext_inner_left ℂ
        intro y
        rw [inner_smul_right, hinner, hinner]
        have hsm : (fun t : ℝ => K t * inner ℂ y (A t (c • x))) =
            fun t => c * (K t * inner ℂ y (A t x)) := by
          funext t; rw [map_smul, inner_smul_right]; ring
        rw [hsm, integral_const_mul]; rfl }
    (∫ t : ℝ, ‖K t‖)
    (fun x => by
      change ‖toVec x‖ ≤ _
      dsimp [toVec]
      rw [LinearIsometryEquiv.norm_map]
      exact LinearMap.mkContinuous_norm_le _
        (mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (norm_nonneg x)) _)

private theorem rieszOpOfIntegral_inner (K : ℝ → ℂ) (hK : Integrable K) (A : ℝ → H →L[ℂ] H)
    (hA_cont : ∀ y x : H, Continuous (fun t => inner ℂ y (A t x)))
    (hA_bd : ∀ t : ℝ, ‖A t‖ ≤ 1) (y x : H) :
    inner ℂ y (rieszOpOfIntegral K hK A hA_cont hA_bd x) =
      ∫ t : ℝ, K t * inner ℂ y (A t x) := by
  unfold rieszOpOfIntegral
  dsimp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← inner_conj_symm, InnerProductSpace.toDual_symm_apply]
  change starRingEnd ℂ (starRingEnd ℂ _) = _
  exact starRingEnd_self_apply _

private theorem rieszOpOfIntegral_norm_le (K : ℝ → ℂ) (hK : Integrable K) (A : ℝ → H →L[ℂ] H)
    (hA_cont : ∀ y x : H, Continuous (fun t => inner ℂ y (A t x)))
    (hA_bd : ∀ t : ℝ, ‖A t‖ ≤ 1) :
    ‖rieszOpOfIntegral K hK A hA_cont hA_bd‖ ≤ ∫ t : ℝ, ‖K t‖ := by
  unfold rieszOpOfIntegral
  exact LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ => norm_nonneg _) _

private theorem hsmiV_midline_continuous (I : HalfSidedModularInclusion H) (y x : H) :
    Continuous (fun t : ℝ =>
      inner ℂ y (hsmiV I ((t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) x)) := by
  refine (hsmiV_continuousOn I y x).comp_continuous (by fun_prop) fun t => ?_
  have him : ((t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I).im = Real.pi / 2 := by
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
  refine ⟨⟨by rw [him]; positivity, by rw [him]; linarith [Real.pi_pos]⟩, fun h => ?_⟩
  have h' := congrArg Complex.im h
  rw [him, Complex.zero_im] at h'
  linarith [Real.pi_pos]

private def hsmiVn (I : HalfSidedModularInclusion H) (n : ℕ) (z : ℂ) : H →L[ℂ] H :=
  rieszOpOfIntegral
    (fun t : ℝ => gKern n ((t : ℂ) - (z - ((Real.pi / 2 : ℝ) : ℂ) * Complex.I)))
    (gKern_integrable n (z - ((Real.pi / 2 : ℝ) : ℂ) * Complex.I))
    (fun t : ℝ => hsmiV I ((t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I))
    (hsmiV_midline_continuous I)
    (fun _ => hsmiV_norm_le I _)

private theorem hsmiVn_inner (I : HalfSidedModularInclusion H) (n : ℕ) (z : ℂ) (y x : H) :
    inner ℂ y (hsmiVn I n z x) =
      ∫ t : ℝ, gKern n ((t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I - z) *
        inner ℂ y (hsmiV I ((t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) x) := by
  unfold hsmiVn
  rw [rieszOpOfIntegral_inner]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  have hsub : (t : ℂ) - (z - ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
      (t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I - z := by ring
  rw [hsub]

private theorem hsmiVn_norm_le (I : HalfSidedModularInclusion H) (n : ℕ) (z : ℂ) :
    ‖hsmiVn I n z‖ ≤ Real.exp (((n : ℝ) + 1) * (Real.pi / 2 - z.im) ^ 2) := by
  unfold hsmiVn
  refine (rieszOpOfIntegral_norm_le _ _ _ _ _).trans_eq ?_
  rw [gKern_integral_norm]
  congr 2
  have him : (z - ((Real.pi / 2 : ℝ) : ℂ) * Complex.I).im = z.im - Real.pi / 2 := by simp
  rw [him]
  ring

private theorem differentiable_hsmiVn (I : HalfSidedModularInclusion H) (n : ℕ) :
    Differentiable ℂ (hsmiVn I n) := by
  intro z₀
  let K' : ℝ → ℂ := fun t => -gKern' n ((t : ℂ) - (z₀ - ((Real.pi / 2 : ℝ) : ℂ) * Complex.I))
  have hK' : Integrable K' := (gKern'_integrable n _).neg
  let Dop : H →L[ℂ] H :=
    rieszOpOfIntegral K' hK'
      (fun t : ℝ => hsmiV I ((t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I))
      (hsmiV_midline_continuous I) (fun t => hsmiV_norm_le I _)
  obtain ⟨B, hB_int, hB_nn, hB⟩ := gKern_taylor_bound n z₀ (Real.pi / 2)
  refine (hasDerivAt_iff_isLittleO.mpr ?_).differentiableAt (f' := Dop)
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set IB : ℝ := ∫ t : ℝ, B t
  have hIB_nn : 0 ≤ IB := integral_nonneg hB_nn
  let δ : ℝ := min 1 (c / (IB + 1))
  have hδpos : 0 < δ := lt_min zero_lt_one (by positivity)
  filter_upwards [Metric.ball_mem_nhds z₀ hδpos] with w hw
  have hdw : ‖w - z₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hw1 : w ∈ Metric.ball z₀ 1 := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hdw.trans_le (min_le_left _ _)
  have hop_le : ‖hsmiVn I n w - hsmiVn I n z₀ - (w - z₀) • Dop‖ ≤ IB * ‖w - z₀‖ ^ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set v : H := (hsmiVn I n w - hsmiVn I n z₀ - (w - z₀) • Dop) x
    by_cases hv : v = 0
    · rw [hv, norm_zero]; positivity
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hsq : ‖v‖ ^ 2 ≤ IB * ‖w - z₀‖ ^ 2 * ‖x‖ * ‖v‖ := by
        have hin : (‖v‖ ^ 2 : ℝ) = (inner ℂ v v).re := by
          simpa using (norm_sq_eq_re_inner (𝕜 := ℂ) v)
        have hre_le : (inner ℂ v v).re ≤ ‖inner ℂ v v‖ := Complex.re_le_norm _
        rw [hin]
        refine hre_le.trans ?_
        have hexpand : inner ℂ v ((hsmiVn I n w - hsmiVn I n z₀ - (w - z₀) • Dop) x) =
            ∫ t : ℝ,
              (gKern n ((t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I - w) -
               gKern n ((t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I - z₀) -
               (w - z₀) * (-gKern' n ((t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I - z₀))) *
              inner ℂ v (hsmiV I ((t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) x) := by
          change inner ℂ v (hsmiVn I n w x - hsmiVn I n z₀ x - (w - z₀) • Dop x) = _
          simp only [inner_sub_right, inner_smul_right, hsmiVn_inner]
          have hD : inner ℂ v (Dop x) =
              ∫ t : ℝ, (-gKern' n ((t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I - z₀)) *
                inner ℂ v (hsmiV I ((t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) x) := by
            dsimp [Dop]
            rw [rieszOpOfIntegral_inner]
            refine integral_congr_ae (ae_of_all _ fun t => ?_)
            dsimp [K']
            rw [show (t : ℂ) - (z₀ - ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
              (t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I - z₀ by ring]
          rw [hD, ← integral_const_mul]
          have hint_term (K : ℝ → ℂ) (hKi : Integrable K) :
              Integrable (fun t : ℝ => K t *
                inner ℂ v (hsmiV I ((t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) x)) := by
            refine (hKi.norm.mul_const (‖v‖ * ‖x‖)).mono'
              (hKi.aestronglyMeasurable.mul (hsmiV_midline_continuous I v x).aestronglyMeasurable)
              (ae_of_all _ fun t => ?_)
            rw [norm_mul]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg v))
            have hv_le := hsmiV_norm_le I ((t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I)
            exact ((hsmiV I ((t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I)).le_opNorm x).trans
              (by simpa using mul_le_mul_of_nonneg_right hv_le (norm_nonneg x))
          have hi1 := hint_term
            (fun t => gKern n ((t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I - w))
            ((gKern_integrable n (w - ((Real.pi / 2 : ℝ) : ℂ) * Complex.I)).congr
              (ae_of_all _ fun t => congrArg (gKern n) (by ring)))
          have hi2 := hint_term
            (fun t => gKern n ((t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I - z₀))
            ((gKern_integrable n (z₀ - ((Real.pi / 2 : ℝ) : ℂ) * Complex.I)).congr
              (ae_of_all _ fun t => congrArg (gKern n) (by ring)))
          have hi12 : Integrable (fun t : ℝ =>
              gKern n ((t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I - w) *
                inner ℂ v (hsmiV I ((t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) x) -
              gKern n ((t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I - z₀) *
                inner ℂ v (hsmiV I ((t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) x)) :=
            hi1.sub hi2
          have hi3 := (hint_term
            (fun t => -gKern' n ((t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I - z₀))
            (hK'.congr (ae_of_all _ fun t => by
              dsimp [K']
              exact congrArg (fun u => -gKern' n u) (by ring)))).const_mul (w - z₀)
          rw [← integral_sub hi1 hi2, ← integral_sub hi12 hi3]
          refine integral_congr_ae (ae_of_all _ fun t => ?_)
          dsimp only; ring
        have hexpand' : inner ℂ v v =
            ∫ t : ℝ,
              (gKern n ((t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I - w) -
               gKern n ((t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I - z₀) -
               (w - z₀) * (-gKern' n ((t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I - z₀))) *
              inner ℂ v (hsmiV I ((t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) x) := hexpand
        rw [hexpand']
        have hdom_int : Integrable (fun t : ℝ => B t * (‖w - z₀‖ ^ 2 * (‖v‖ * ‖x‖))) :=
          hB_int.mul_const _
        have hle :
            ‖∫ t : ℝ,
              (gKern n ((t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I - w) -
               gKern n ((t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I - z₀) -
               (w - z₀) * (-gKern' n ((t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I - z₀))) *
              inner ℂ v (hsmiV I ((t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) x)‖ ≤
            ∫ t : ℝ, B t * (‖w - z₀‖ ^ 2 * (‖v‖ * ‖x‖)) :=
          norm_integral_le_of_norm_le hdom_int (ae_of_all _ fun t => by
            rw [norm_mul]
            have h1 := hB t w hw1
            have h2 : ‖inner ℂ v (hsmiV I ((t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) x)‖ ≤
                ‖v‖ * ‖x‖ := by
              refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg v))
              have hv_le := hsmiV_norm_le I ((t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I)
              exact ((hsmiV I ((t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I)).le_opNorm x).trans
                (by simpa using mul_le_mul_of_nonneg_right hv_le (norm_nonneg x))
            calc
              _ ≤ (B t * ‖w - z₀‖ ^ 2) * (‖v‖ * ‖x‖) :=
                mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (hB_nn t) (sq_nonneg _))
              _ = B t * (‖w - z₀‖ ^ 2 * (‖v‖ * ‖x‖)) := by ring)
        rw [integral_mul_const] at hle
        exact hle.trans_eq (by ring)
      have hdiv : ‖v‖ ≤ IB * ‖w - z₀‖ ^ 2 * ‖x‖ := by
        nlinarith [sq_nonneg ‖v‖]
      linarith
  refine hop_le.trans ?_
  have hlt2 : ‖w - z₀‖ ≤ c / (IB + 1) := hdw.le.trans (min_le_right _ _)
  have hcoeff : IB * ‖w - z₀‖ ≤ c := by
    have hmul := (le_div_iff₀ (show 0 < IB + 1 by positivity)).mp hlt2
    nlinarith [norm_nonneg (w - z₀)]
  calc
    IB * ‖w - z₀‖ ^ 2 = (IB * ‖w - z₀‖) * ‖w - z₀‖ := by ring
    _ ≤ c * ‖w - z₀‖ := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)

private theorem hsmiVn_eq_line (I : HalfSidedModularInclusion H) (n : ℕ) (z : ℂ) (y x : H)
    {y₀ : ℝ} (hy0 : 0 < y₀) (hypi : y₀ < Real.pi) :
    inner ℂ y (hsmiVn I n z x) =
      ∫ t : ℝ, gKern n ((t : ℂ) + (y₀ : ℂ) * Complex.I - z) *
        inner ℂ y (hsmiV I ((t : ℂ) + (y₀ : ℂ) * Complex.I) x) := by
  let h : ℂ → ℂ := fun w => gKern n (w - z) * inner ℂ y (hsmiV I w x)
  have hdiff_open : ∀ w : ℂ, 0 < w.im → w.im < Real.pi → DifferentiableAt ℂ h w := by
    intro w hw0 hwpi
    have hsub_d : DifferentiableAt ℂ (fun u : ℂ => u - z) w :=
      (differentiableAt_id : DifferentiableAt ℂ (fun u : ℂ => u) w).sub_const z
    have hg : DifferentiableAt ℂ (fun u : ℂ => gKern n (u - z)) w :=
      DifferentiableAt.comp (f := fun u : ℂ => u - z) (g := gKern n) w
        (hasDerivAt_gKern n (w - z)).differentiableAt hsub_d
    exact hg.mul (hsmiV_differentiableAt I y x hw0 hwpi)
  have hline_int (c : ℝ) (hc0 : 0 < c) (hcpi : c < Real.pi) :
      Integrable (fun t : ℝ => h ((t : ℂ) + (c : ℂ) * Complex.I)) := by
    have hg_cont : Continuous (fun t : ℝ => gKern n ((t : ℂ) + (c : ℂ) * Complex.I - z)) := by
      unfold gKern; fun_prop
    have hv_cont :
        Continuous (fun t : ℝ => inner ℂ y (hsmiV I ((t : ℂ) + (c : ℂ) * Complex.I) x)) := by
      refine (hsmiV_continuousOn I y x).comp_continuous (by fun_prop) fun t => ?_
      have him : ((t : ℂ) + (c : ℂ) * Complex.I).im = c := by
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
      exact ⟨⟨by rw [him]; exact hc0.le, by rw [him]; exact hcpi.le⟩, fun h0 => by
        have h' := congrArg Complex.im h0; rw [him, Complex.zero_im] at h'; linarith⟩
    have hcont : Continuous (fun t : ℝ => h ((t : ℂ) + (c : ℂ) * Complex.I)) := hg_cont.mul hv_cont
    have hki : Integrable (fun t : ℝ => gKern n ((t : ℂ) - (z - (c : ℂ) * Complex.I))) :=
      gKern_integrable n (z - (c : ℂ) * Complex.I)
    refine (hki.norm.mul_const (‖y‖ * ‖x‖)).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun t => ?_)
    dsimp [h]
    rw [norm_mul, show (t : ℂ) + (c : ℂ) * Complex.I - z =
        (t : ℂ) - (z - (c : ℂ) * Complex.I) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg y))
    exact ((hsmiV I _).le_opNorm x).trans
      (by simpa using mul_le_mul_of_nonneg_right (hsmiV_norm_le I _) (norm_nonneg x))
  have hrect (R : ℕ) :
      (∫ t in (-(R : ℝ))..(R : ℝ), h ((t : ℂ) + (y₀ : ℂ) * Complex.I)) -
        (∫ t in (-(R : ℝ))..(R : ℝ), h ((t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) +
        Complex.I * (∫ u in y₀..(Real.pi / 2), h ((R : ℂ) + (u : ℂ) * Complex.I)) -
        Complex.I * (∫ u in y₀..(Real.pi / 2), h ((-(R : ℝ) : ℂ) + (u : ℂ) * Complex.I)) = 0 := by
    let z₁ : ℂ := (-(R : ℝ) : ℂ) + (y₀ : ℂ) * Complex.I
    let z₂ : ℂ := (R : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I
    have hrect_sub : ∀ w ∈ Set.uIcc z₁.re z₂.re ×ℂ Set.uIcc z₁.im z₂.im,
        0 < w.im ∧ w.im < Real.pi := by
      intro w hw
      have him : w.im ∈ Set.uIcc z₁.im z₂.im := hw.2
      have hz1im : z₁.im = y₀ := by simp [z₁]
      have hz2im : z₂.im = Real.pi / 2 := by simp [z₂]
      rw [hz1im, hz2im, Set.mem_uIcc] at him
      rcases him with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hc : ContinuousOn h (Set.uIcc z₁.re z₂.re ×ℂ Set.uIcc z₁.im z₂.im) := fun w hw =>
      (hdiff_open w (hrect_sub w hw).1 (hrect_sub w hw).2).continuousAt.continuousWithinAt
    have hd : DifferentiableOn ℂ h
        (Ioo (min z₁.re z₂.re) (max z₁.re z₂.re) ×ℂ Ioo (min z₁.im z₂.im) (max z₁.im z₂.im)) := by
      intro w hw
      have hmem : w ∈ Set.uIcc z₁.re z₂.re ×ℂ Set.uIcc z₁.im z₂.im :=
        ⟨⟨hw.1.1.le, hw.1.2.le⟩, ⟨hw.2.1.le, hw.2.2.le⟩⟩
      exact (hdiff_open w (hrect_sub w hmem).1 (hrect_sub w hmem).2).differentiableWithinAt
    have h0 := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
      h z₁ z₂ hc hd
    simpa [z₁, z₂, smul_eq_mul] using h0
  have hbot : Tendsto (fun R : ℕ =>
      ∫ t in (-(R : ℝ))..(R : ℝ), h ((t : ℂ) + (y₀ : ℂ) * Complex.I)) atTop
      (𝓝 (∫ t : ℝ, h ((t : ℂ) + (y₀ : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral (hline_int y₀ hy0 hypi)
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
  have htop : Tendsto (fun R : ℕ =>
      ∫ t in (-(R : ℝ))..(R : ℝ), h ((t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) atTop
      (𝓝 (∫ t : ℝ, h ((t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral
      (hline_int (Real.pi / 2) (by positivity) (by linarith [Real.pi_pos]))
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
  have hvert (sg : ℝ) (hsg : |sg| = 1) :
      Tendsto (fun R : ℕ =>
        ∫ u in y₀..(Real.pi / 2), h (((sg * (R : ℝ) : ℝ) : ℂ) + (u : ℂ) * Complex.I))
        atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set m : ℝ := (n : ℝ) + 1
    let C : ℝ := Real.sqrt (m / Real.pi) * Real.exp (m * (Real.pi + |z.im|) ^ 2) *
      (‖y‖ * ‖x‖) * |Real.pi / 2 - y₀|
    have hbd (R : ℕ) :
        ‖∫ u in y₀..(Real.pi / 2), h (((sg * (R : ℝ) : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ≤
          C * Real.exp (-m * (sg * (R : ℝ) - z.re) ^ 2) := by
      have hpt : ∀ u ∈ Set.uIcc y₀ (Real.pi / 2),
          ‖h (((sg * (R : ℝ) : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ≤
            Real.sqrt (m / Real.pi) * Real.exp (m * (Real.pi + |z.im|) ^ 2) * (‖y‖ * ‖x‖) *
              Real.exp (-m * (sg * (R : ℝ) - z.re) ^ 2) := by
        intro u hu
        dsimp [h]
        rw [norm_mul, gKern_norm]
        have hre : (((sg * (R : ℝ) : ℝ) : ℂ) + (u : ℂ) * Complex.I - z).re =
            sg * (R : ℝ) - z.re := by simp
        have him : (((sg * (R : ℝ) : ℝ) : ℂ) + (u : ℂ) * Complex.I - z).im = u - z.im := by simp
        rw [hre, him]
        have hu_bd : |u - z.im| ≤ Real.pi + |z.im| := by
          rw [Set.mem_uIcc] at hu
          have hu_le : |u| ≤ Real.pi := by
            rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [abs_of_nonneg (by linarith)]; linarith [Real.pi_pos]
            · rw [abs_of_nonneg (by linarith [Real.pi_pos])]; linarith
          exact (abs_sub u z.im).trans (by linarith)
        have hexp : Real.exp (m * ((u - z.im) ^ 2 - (sg * (R : ℝ) - z.re) ^ 2)) ≤
            Real.exp (m * (Real.pi + |z.im|) ^ 2) * Real.exp (-m * (sg * (R : ℝ) - z.re) ^ 2) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hsq : (u - z.im) ^ 2 ≤ (Real.pi + |z.im|) ^ 2 := by
            nlinarith [sq_abs (u - z.im), abs_nonneg (u - z.im), hu_bd, Real.pi_pos]
          have hm0 : 0 ≤ m := by positivity
          nlinarith
        have hinner_bd :
            ‖inner ℂ y (hsmiV I (((sg * (R : ℝ) : ℝ) : ℂ) + (u : ℂ) * Complex.I) x)‖ ≤
              ‖y‖ * ‖x‖ := by
          refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg y))
          have hv_le := hsmiV_norm_le I (((sg * (R : ℝ) : ℝ) : ℂ) + (u : ℂ) * Complex.I)
          exact ((hsmiV I (((sg * (R : ℝ) : ℝ) : ℂ) + (u : ℂ) * Complex.I)).le_opNorm x).trans
            (by simpa using mul_le_mul_of_nonneg_right hv_le (norm_nonneg x))
        calc
          Real.sqrt (m / Real.pi) *
              Real.exp (m * ((u - z.im) ^ 2 - (sg * (R : ℝ) - z.re) ^ 2)) *
              ‖inner ℂ y (hsmiV I (((sg * (R : ℝ) : ℝ) : ℂ) + (u : ℂ) * Complex.I) x)‖ ≤
            (Real.sqrt (m / Real.pi) *
              (Real.exp (m * (Real.pi + |z.im|) ^ 2) *
                Real.exp (-m * (sg * (R : ℝ) - z.re) ^ 2))) * (‖y‖ * ‖x‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp (Real.sqrt_nonneg _)) hinner_bd
              (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (fun u hu =>
        hpt u (Set.uIoc_subset_uIcc hu))
      exact hint_le.trans_eq (by dsimp [C]; ring)
    refine squeeze_zero (fun _ => norm_nonneg _) hbd ?_
    have hsq_top : Tendsto (fun R : ℕ => (sg * (R : ℝ) - z.re) ^ 2) atTop atTop := by
      have habs : Tendsto (fun R : ℕ => |sg * (R : ℝ) - z.re|) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro b
        obtain ⟨N, hN⟩ := exists_nat_ge (b + |z.re|)
        refine ⟨N, fun R hR => ?_⟩
        have h1 : |sg * (R : ℝ)| = (R : ℝ) := by
          rw [abs_mul, hsg, one_mul, abs_of_nonneg (Nat.cast_nonneg R)]
        have h2 := abs_sub_abs_le_abs_sub (sg * (R : ℝ)) z.re
        rw [h1] at h2
        have hNR : (N : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr hR
        linarith
      exact ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp habs).congr fun R => sq_abs _
    have hneg : Tendsto (fun R : ℕ => -m * (sg * (R : ℝ) - z.re) ^ 2) atTop atBot := by
      have h1 : Tendsto (fun R : ℕ => m * (sg * (R : ℝ) - z.re) ^ 2) atTop atTop :=
        hsq_top.const_mul_atTop (by positivity)
      exact (tendsto_neg_atTop_atBot.comp h1).congr fun R => by dsimp; ring
    simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp hneg).const_mul C
  have hvR := hvert 1 (by simp)
  have hvL := hvert (-1) (by simp)
  have hlim : Tendsto (fun R : ℕ =>
      (∫ t in (-(R : ℝ))..(R : ℝ), h ((t : ℂ) + (y₀ : ℂ) * Complex.I)) -
        (∫ t in (-(R : ℝ))..(R : ℝ), h ((t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) +
        Complex.I * (∫ u in y₀..(Real.pi / 2), h ((R : ℂ) + (u : ℂ) * Complex.I)) -
        Complex.I * (∫ u in y₀..(Real.pi / 2), h ((-(R : ℝ) : ℂ) + (u : ℂ) * Complex.I)))
      atTop
      (𝓝 ((∫ t : ℝ, h ((t : ℂ) + (y₀ : ℂ) * Complex.I)) -
        (∫ t : ℝ, h ((t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) +
        Complex.I * 0 - Complex.I * 0)) := by
    have hvR' : Tendsto (fun R : ℕ =>
        ∫ u in y₀..(Real.pi / 2), h ((R : ℂ) + (u : ℂ) * Complex.I)) atTop (𝓝 0) :=
      hvR.congr fun R => intervalIntegral.integral_congr fun u _ => by
        rw [one_mul, Complex.ofReal_natCast]
    have hvL' : Tendsto (fun R : ℕ =>
        ∫ u in y₀..(Real.pi / 2), h ((-(R : ℝ) : ℂ) + (u : ℂ) * Complex.I)) atTop (𝓝 0) :=
      hvL.congr fun R => intervalIntegral.integral_congr fun u _ => by
        rw [neg_one_mul, Complex.ofReal_neg]
    exact (((hbot.sub htop).add (hvR'.const_mul Complex.I)).sub (hvL'.const_mul Complex.I))
  have heq0 := tendsto_nhds_unique hlim (by simpa only [hrect] using tendsto_const_nhds)
  simp only [mul_zero, add_zero, sub_zero, sub_eq_zero] at heq0
  rw [hsmiVn_inner]
  exact heq0.symm

private theorem hsmiVn_eq_real_line (I : HalfSidedModularInclusion H) (n : ℕ) (z : ℂ) (y x : H) :
    inner ℂ y (hsmiVn I n z x) =
      ∫ t : ℝ, gKern n ((t : ℂ) - z) * inner ℂ y (hsmiV I (t : ℂ) x) := by
  let yseq : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 2)
  have hy_pos (k : ℕ) : 0 < yseq k := by dsimp [yseq]; positivity
  have hy_pi (k : ℕ) : yseq k < Real.pi := by
    dsimp [yseq]
    have h1 : 1 / ((k : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    linarith [Real.pi_gt_three]
  have hy_tend : Tendsto yseq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  set m : ℝ := (n : ℝ) + 1
  let bound : ℝ → ℝ := fun t =>
    (Real.sqrt (m / Real.pi) * Real.exp (m * (Real.pi + |z.im|) ^ 2) * (‖y‖ * ‖x‖)) *
      Real.exp (-m * (t - z.re) ^ 2)
  have hbound_int : Integrable bound :=
    ((integrable_exp_neg_mul_sq (by positivity : 0 < m)).comp_sub_right z.re).const_mul _
  have hmeas (k : ℕ) : AEStronglyMeasurable (fun t : ℝ =>
      gKern n ((t : ℂ) + (yseq k : ℂ) * Complex.I - z) *
        inner ℂ y (hsmiV I ((t : ℂ) + (yseq k : ℂ) * Complex.I) x)) volume := by
    refine Continuous.aestronglyMeasurable (Continuous.mul (by unfold gKern; fun_prop) ?_)
    refine (hsmiV_continuousOn I y x).comp_continuous (by fun_prop) fun t => ?_
    refine ⟨⟨by simp [(hy_pos k).le], by simp [(hy_pi k).le]⟩, fun h0 => ?_⟩
    have him := congrArg Complex.im h0
    simp at him
    linarith [hy_pos k]
  have hdom (k : ℕ) : ∀ᵐ (t : ℝ) ∂(volume : Measure ℝ),
      ‖gKern n ((t : ℂ) + (yseq k : ℂ) * Complex.I - z) *
        inner ℂ y (hsmiV I ((t : ℂ) + (yseq k : ℂ) * Complex.I) x)‖ ≤ bound t := by
    refine ae_of_all _ fun t => ?_
    rw [norm_mul, gKern_norm]
    have hre : ((t : ℂ) + (yseq k : ℂ) * Complex.I - z).re = t - z.re := by
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    have him : ((t : ℂ) + (yseq k : ℂ) * Complex.I - z).im = yseq k - z.im := by
      simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
    rw [hre, him]
    have h1 : |yseq k - z.im| ≤ Real.pi + |z.im| := by
      have h2 := abs_sub (yseq k) z.im
      rw [abs_of_pos (hy_pos k)] at h2
      linarith [hy_pi k]
    have hexp : Real.exp (m * ((yseq k - z.im) ^ 2 - (t - z.re) ^ 2)) ≤
        Real.exp (m * (Real.pi + |z.im|) ^ 2) * Real.exp (-m * (t - z.re) ^ 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsq : (yseq k - z.im) ^ 2 ≤ (Real.pi + |z.im|) ^ 2 := by
        nlinarith [sq_abs (yseq k - z.im), abs_nonneg (yseq k - z.im), h1, Real.pi_pos]
      have hm0 : 0 ≤ m := by positivity
      nlinarith
    have hin : ‖inner ℂ y (hsmiV I ((t : ℂ) + (yseq k : ℂ) * Complex.I) x)‖ ≤ ‖y‖ * ‖x‖ := by
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg y))
      have hv_le := hsmiV_norm_le I ((t : ℂ) + (yseq k : ℂ) * Complex.I)
      exact ((hsmiV I ((t : ℂ) + (yseq k : ℂ) * Complex.I)).le_opNorm x).trans
        (by simpa using mul_le_mul_of_nonneg_right hv_le (norm_nonneg x))
    calc
      Real.sqrt (m / Real.pi) * Real.exp (m * ((yseq k - z.im) ^ 2 - (t - z.re) ^ 2)) *
          ‖inner ℂ y (hsmiV I ((t : ℂ) + (yseq k : ℂ) * Complex.I) x)‖ ≤
        (Real.sqrt (m / Real.pi) *
          (Real.exp (m * (Real.pi + |z.im|) ^ 2) * Real.exp (-m * (t - z.re) ^ 2))) *
          (‖y‖ * ‖x‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp (Real.sqrt_nonneg _)) hin (norm_nonneg _)
          (by positivity)
      _ = bound t := by dsimp [bound]; ring
  have hpt : ∀ᵐ (t : ℝ) ∂(volume : Measure ℝ), Tendsto (fun k : ℕ =>
      gKern n ((t : ℂ) + (yseq k : ℂ) * Complex.I - z) *
        inner ℂ y (hsmiV I ((t : ℂ) + (yseq k : ℂ) * Complex.I) x)) atTop
      (𝓝 (gKern n ((t : ℂ) - z) * inner ℂ y (hsmiV I (t : ℂ) x))) := by
    have hae : ∀ᵐ (t : ℝ) ∂(volume : Measure ℝ), t ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hae] with t ht
    have hw : Tendsto (fun k : ℕ => (t : ℂ) + (yseq k : ℂ) * Complex.I) atTop (𝓝 (t : ℂ)) := by
      have h1 : Tendsto (fun k : ℕ => (yseq k : ℂ) * Complex.I) atTop (𝓝 0) := by
        simpa using ((Complex.continuous_ofReal.tendsto 0).comp hy_tend).mul_const Complex.I
      simpa using tendsto_const_nhds.add h1
    have hg : Tendsto (fun k : ℕ => gKern n ((t : ℂ) + (yseq k : ℂ) * Complex.I - z)) atTop
        (𝓝 (gKern n ((t : ℂ) - z))) :=
      ((by unfold gKern; fun_prop : Continuous (gKern n)).tendsto _).comp (hw.sub_const z)
    have ht_mem : (t : ℂ) ∈ ({w : ℂ | 0 ≤ w.im ∧ w.im ≤ Real.pi} \ {0}) :=
      ⟨⟨by simp, by simp [Real.pi_pos.le]⟩, fun h0 => ht (Complex.ofReal_eq_zero.mp h0)⟩
    have hv : Tendsto (fun k : ℕ =>
        inner ℂ y (hsmiV I ((t : ℂ) + (yseq k : ℂ) * Complex.I) x)) atTop
        (𝓝 (inner ℂ y (hsmiV I (t : ℂ) x))) := by
      refine ((hsmiV_continuousOn I y x (t : ℂ) ht_mem).tendsto).comp ?_
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hw
        (Eventually.of_forall fun k => ⟨⟨by simp [(hy_pos k).le], by simp [(hy_pi k).le]⟩,
          fun h0 => by have him := congrArg Complex.im h0; simp at him; linarith [hy_pos k]⟩)
    exact hg.mul hv
  have hlim := tendsto_integral_of_dominated_convergence bound hmeas hbound_int hdom hpt
  have hconst : Tendsto (fun k : ℕ =>
      ∫ t : ℝ, gKern n ((t : ℂ) + (yseq k : ℂ) * Complex.I - z) *
        inner ℂ y (hsmiV I ((t : ℂ) + (yseq k : ℂ) * Complex.I) x)) atTop
      (𝓝 (inner ℂ y (hsmiVn I n z x))) := by
    refine tendsto_const_nhds.congr fun k => hsmiVn_eq_line I n z y x (hy_pos k) (hy_pi k)
  exact tendsto_nhds_unique hconst hlim

private theorem hsmiVn_eq_top_line (I : HalfSidedModularInclusion H) (n : ℕ) (z : ℂ) (y x : H) :
    inner ℂ y (hsmiVn I n z x) =
      ∫ t : ℝ, gKern n ((t : ℂ) + (Real.pi : ℂ) * Complex.I - z) *
        inner ℂ y (hsmiV I ((t : ℂ) + (Real.pi : ℂ) * Complex.I) x) := by
  let yseq : ℕ → ℝ := fun k => Real.pi - 1 / ((k : ℝ) + 2)
  have hy_pos (k : ℕ) : 0 < yseq k := by
    dsimp [yseq]
    have h1 : 1 / ((k : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    linarith [Real.pi_gt_three]
  have hy_pi (k : ℕ) : yseq k < Real.pi := by
    dsimp [yseq]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
  have hy_tend : Tendsto yseq atTop (𝓝 Real.pi) := by
    have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [sub_zero] using tendsto_const_nhds.sub h0
  set m : ℝ := (n : ℝ) + 1
  let bound : ℝ → ℝ := fun t =>
    (Real.sqrt (m / Real.pi) * Real.exp (m * (Real.pi + |z.im|) ^ 2) * (‖y‖ * ‖x‖)) *
      Real.exp (-m * (t - z.re) ^ 2)
  have hbound_int : Integrable bound :=
    ((integrable_exp_neg_mul_sq (by positivity : 0 < m)).comp_sub_right z.re).const_mul _
  have hmeas (k : ℕ) : AEStronglyMeasurable (fun t : ℝ =>
      gKern n ((t : ℂ) + (yseq k : ℂ) * Complex.I - z) *
        inner ℂ y (hsmiV I ((t : ℂ) + (yseq k : ℂ) * Complex.I) x)) volume := by
    refine Continuous.aestronglyMeasurable (Continuous.mul (by unfold gKern; fun_prop) ?_)
    refine (hsmiV_continuousOn I y x).comp_continuous (by fun_prop) fun t => ?_
    refine ⟨⟨by simp [(hy_pos k).le], by simp [(hy_pi k).le]⟩, fun h0 => ?_⟩
    have him := congrArg Complex.im h0
    simp at him
    linarith [hy_pos k]
  have hdom (k : ℕ) : ∀ᵐ (t : ℝ) ∂(volume : Measure ℝ),
      ‖gKern n ((t : ℂ) + (yseq k : ℂ) * Complex.I - z) *
        inner ℂ y (hsmiV I ((t : ℂ) + (yseq k : ℂ) * Complex.I) x)‖ ≤ bound t := by
    refine ae_of_all _ fun t => ?_
    rw [norm_mul, gKern_norm]
    have hre : ((t : ℂ) + (yseq k : ℂ) * Complex.I - z).re = t - z.re := by
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    have him : ((t : ℂ) + (yseq k : ℂ) * Complex.I - z).im = yseq k - z.im := by
      simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
    rw [hre, him]
    have h1 : |yseq k - z.im| ≤ Real.pi + |z.im| := by
      have h2 := abs_sub (yseq k) z.im
      rw [abs_of_pos (hy_pos k)] at h2
      linarith [hy_pi k]
    have hexp : Real.exp (m * ((yseq k - z.im) ^ 2 - (t - z.re) ^ 2)) ≤
        Real.exp (m * (Real.pi + |z.im|) ^ 2) * Real.exp (-m * (t - z.re) ^ 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsq : (yseq k - z.im) ^ 2 ≤ (Real.pi + |z.im|) ^ 2 := by
        nlinarith [sq_abs (yseq k - z.im), abs_nonneg (yseq k - z.im), h1, Real.pi_pos]
      have hm0 : 0 ≤ m := by positivity
      nlinarith
    have hin : ‖inner ℂ y (hsmiV I ((t : ℂ) + (yseq k : ℂ) * Complex.I) x)‖ ≤ ‖y‖ * ‖x‖ := by
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg y))
      have hv_le := hsmiV_norm_le I ((t : ℂ) + (yseq k : ℂ) * Complex.I)
      exact ((hsmiV I ((t : ℂ) + (yseq k : ℂ) * Complex.I)).le_opNorm x).trans
        (by simpa using mul_le_mul_of_nonneg_right hv_le (norm_nonneg x))
    calc
      Real.sqrt (m / Real.pi) * Real.exp (m * ((yseq k - z.im) ^ 2 - (t - z.re) ^ 2)) *
          ‖inner ℂ y (hsmiV I ((t : ℂ) + (yseq k : ℂ) * Complex.I) x)‖ ≤
        (Real.sqrt (m / Real.pi) *
          (Real.exp (m * (Real.pi + |z.im|) ^ 2) * Real.exp (-m * (t - z.re) ^ 2))) *
          (‖y‖ * ‖x‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp (Real.sqrt_nonneg _)) hin (norm_nonneg _)
          (by positivity)
      _ = bound t := by dsimp [bound]; ring
  have hpt : ∀ᵐ (t : ℝ) ∂(volume : Measure ℝ), Tendsto (fun k : ℕ =>
      gKern n ((t : ℂ) + (yseq k : ℂ) * Complex.I - z) *
        inner ℂ y (hsmiV I ((t : ℂ) + (yseq k : ℂ) * Complex.I) x)) atTop
      (𝓝 (gKern n ((t : ℂ) + (Real.pi : ℂ) * Complex.I - z) *
        inner ℂ y (hsmiV I ((t : ℂ) + (Real.pi : ℂ) * Complex.I) x))) := by
    refine ae_of_all _ fun t => ?_
    have hw : Tendsto (fun k : ℕ => (t : ℂ) + (yseq k : ℂ) * Complex.I) atTop
        (𝓝 ((t : ℂ) + (Real.pi : ℂ) * Complex.I)) :=
      tendsto_const_nhds.add
        (((Complex.continuous_ofReal.tendsto Real.pi).comp hy_tend).mul_const _)
    have hg := ((by unfold gKern; fun_prop : Continuous (gKern n)).tendsto _).comp (hw.sub_const z)
    have ht_im : ((t : ℂ) + (Real.pi : ℂ) * Complex.I).im = Real.pi := by
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
    have ht_mem : (t : ℂ) + (Real.pi : ℂ) * Complex.I ∈
        ({w : ℂ | 0 ≤ w.im ∧ w.im ≤ Real.pi} \ {0}) :=
      ⟨⟨by rw [ht_im]; exact Real.pi_pos.le, by rw [ht_im]⟩, fun h0 => by
        have him := congrArg Complex.im h0
        rw [ht_im, Complex.zero_im] at him
        linarith [Real.pi_pos]⟩
    have hv : Tendsto (fun k : ℕ =>
        inner ℂ y (hsmiV I ((t : ℂ) + (yseq k : ℂ) * Complex.I) x)) atTop
        (𝓝 (inner ℂ y (hsmiV I ((t : ℂ) + (Real.pi : ℂ) * Complex.I) x))) := by
      refine ((hsmiV_continuousOn I y x _ ht_mem).tendsto).comp ?_
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hw
        (Eventually.of_forall fun k => ?_)
      have hk_im : ((t : ℂ) + (yseq k : ℂ) * Complex.I).im = yseq k := by
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
      exact ⟨⟨by rw [hk_im]; exact (hy_pos k).le, by rw [hk_im]; exact (hy_pi k).le⟩, fun h0 => by
        have him := congrArg Complex.im h0
        rw [hk_im, Complex.zero_im] at him
        linarith [hy_pos k]⟩
    exact hg.mul hv
  have hlim := tendsto_integral_of_dominated_convergence bound hmeas hbound_int hdom hpt
  have hconst : Tendsto (fun k : ℕ =>
      ∫ t : ℝ, gKern n ((t : ℂ) + (yseq k : ℂ) * Complex.I - z) *
        inner ℂ y (hsmiV I ((t : ℂ) + (yseq k : ℂ) * Complex.I) x)) atTop
      (𝓝 (inner ℂ y (hsmiVn I n z x))) :=
    tendsto_const_nhds.congr fun k => hsmiVn_eq_line I n z y x (hy_pos k) (hy_pi k)
  exact tendsto_nhds_unique hconst hlim

private theorem hsmiVn_real_isModularHermitian (I : HalfSidedModularInclusion H) (n : ℕ) (s : ℝ) :
    IsModularHermitian I.modN (hsmiVn I n (s : ℂ)) := by
  intro a b ha hb
  rw [hsmiVn_eq_real_line, ← inner_conj_symm, hsmiVn_eq_real_line, ← integral_conj]
  have hae : ∀ᵐ (t : ℝ) ∂(volume : Measure ℝ), t ≠ 0 := by rw [ae_iff]; simp
  refine integral_congr_ae (hae.mono fun t ht => ?_)
  dsimp only
  rw [map_mul, gKern_conj]
  have hconj : starRingEnd ℂ ((t : ℂ) - (s : ℂ)) = (t : ℂ) - (s : ℂ) := by
    simp only [map_sub, Complex.conj_ofReal]
  rw [hconj, inner_conj_symm]
  exact congrArg (gKern n ((t : ℂ) - (s : ℂ)) * ·)
    (hsmiV_real_isModularHermitian I ht a b ha hb)

private theorem hsmiVn_top_isModularHermitian (I : HalfSidedModularInclusion H) (n : ℕ) (s : ℝ) :
    IsModularHermitian I.modN
      (I.modN.jConjugate (hsmiVn I n ((s : ℂ) + (Real.pi : ℂ) * Complex.I))) := by
  intro a b ha hb
  have hinner_j (y x : H) :
      inner ℂ y (I.modN.jConjugate (hsmiVn I n ((s : ℂ) + (Real.pi : ℂ) * Complex.I)) x) =
        ∫ t : ℝ, gKern n ((t : ℂ) - (s : ℂ)) *
          inner ℂ y (I.modN.jConjugate (hsmiV I ((t : ℂ) + (Real.pi : ℂ) * Complex.I)) x) := by
    change inner ℂ y (I.modN.J (hsmiVn I n ((s : ℂ) + (Real.pi : ℂ) * Complex.I) (I.modN.J x))) = _
    have hflip' (T : H →L[ℂ] H) :
        inner ℂ y (I.modN.J (T (I.modN.J x))) =
          starRingEnd ℂ (inner ℂ (I.modN.J y) (T (I.modN.J x))) := by
      have h := antiunitary_inner I.modN.J (I.modN.J y) (T (I.modN.J x))
      rw [I.modN.conjugation y, Complex.star_def] at h
      exact h
    rw [hflip', hsmiVn_eq_top_line, ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    have hsub : (t : ℂ) + (Real.pi : ℂ) * Complex.I - ((s : ℂ) + (Real.pi : ℂ) * Complex.I) =
        (t : ℂ) - (s : ℂ) := by ring
    rw [hsub, map_mul, gKern_conj]
    have hconj : starRingEnd ℂ ((t : ℂ) - (s : ℂ)) = (t : ℂ) - (s : ℂ) := by
      simp only [map_sub, Complex.conj_ofReal]
    rw [hconj, ← hflip']
    rfl
  rw [hinner_j, ← inner_conj_symm, hinner_j, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [map_mul, gKern_conj]
  have hconj : starRingEnd ℂ ((t : ℂ) - (s : ℂ)) = (t : ℂ) - (s : ℂ) := by
    simp only [map_sub, Complex.conj_ofReal]
  rw [hconj, inner_conj_symm]
  exact congrArg (gKern n ((t : ℂ) - (s : ℂ)) * ·)
    (hsmiV_top_isModularHermitian I t a b ha hb)

private theorem hsmiVn_tendsto_real (I : HalfSidedModularInclusion H) (y x : H)
    {s : ℝ} (hs : s ≠ 0) :
    Tendsto (fun n : ℕ => inner ℂ y (hsmiVn I n (s : ℂ) x)) atTop
      (𝓝 (inner ℂ y (hsmiV I (s : ℂ) x))) := by
  have hfun : (fun n : ℕ => inner ℂ y (hsmiVn I n (s : ℂ) x)) =
      fun n => ∫ t : ℝ, gKern n ((t : ℂ) - (s : ℂ)) • inner ℂ y (hsmiV I (t : ℂ) x) := by
    funext n; exact hsmiVn_eq_real_line I n (s : ℂ) y x
  rw [hfun]
  have hcont_on : ContinuousOn (fun t : ℝ => inner ℂ y (hsmiV I (t : ℂ) x)) ({0}ᶜ) := by
    refine (hsmiV_continuousOn I y x).comp Complex.continuous_ofReal.continuousOn fun t ht => ?_
    exact ⟨⟨by simp, by simp [Real.pi_pos.le]⟩, fun h0 => ht (Complex.ofReal_eq_zero.mp h0)⟩
  have hopen : IsOpen ({(0 : ℝ)}ᶜ) := isOpen_compl_singleton
  have hrest : (volume : Measure ℝ).restrict ({(0 : ℝ)}ᶜ) = volume :=
    Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; simp)
  have hmeas : AEStronglyMeasurable (fun t : ℝ => inner ℂ y (hsmiV I (t : ℂ) x)) volume := by
    rw [← hrest]
    exact hcont_on.aestronglyMeasurable hopen.measurableSet
  refine tendsto_gaussian_conv_of_continuousAt (C := ‖y‖ * ‖x‖) (by positivity) hmeas
    (fun t => (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (((hsmiV I _).le_opNorm x).trans
        (by simpa using mul_le_mul_of_nonneg_right (hsmiV_norm_le I _) (norm_nonneg x)))
      (norm_nonneg y)))
    (hcont_on.continuousAt (hopen.mem_nhds hs))

private theorem hsmiVn_tendsto_top (I : HalfSidedModularInclusion H) (y x : H) (s : ℝ) :
    Tendsto (fun n : ℕ => inner ℂ y (hsmiVn I n ((s : ℂ) + (Real.pi : ℂ) * Complex.I) x)) atTop
      (𝓝 (inner ℂ y (hsmiV I ((s : ℂ) + (Real.pi : ℂ) * Complex.I) x))) := by
  have hfun : (fun n : ℕ => inner ℂ y (hsmiVn I n ((s : ℂ) + (Real.pi : ℂ) * Complex.I) x)) =
      fun n => ∫ t : ℝ, gKern n ((t : ℂ) - (s : ℂ)) •
        inner ℂ y (hsmiV I ((t : ℂ) + (Real.pi : ℂ) * Complex.I) x) := by
    funext n
    rw [hsmiVn_eq_top_line]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    have hsub : (t : ℂ) + (Real.pi : ℂ) * Complex.I - ((s : ℂ) + (Real.pi : ℂ) * Complex.I) =
        (t : ℂ) - (s : ℂ) := by ring
    rw [hsub]; rfl
  rw [hfun]
  have hcont : Continuous (fun t : ℝ =>
      inner ℂ y (hsmiV I ((t : ℂ) + (Real.pi : ℂ) * Complex.I) x)) := by
    refine (hsmiV_continuousOn I y x).comp_continuous (by fun_prop) fun t => ?_
    have ht_im : ((t : ℂ) + (Real.pi : ℂ) * Complex.I).im = Real.pi := by
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
    exact ⟨⟨by rw [ht_im]; exact Real.pi_pos.le, by rw [ht_im]⟩, fun h0 => by
      have him := congrArg Complex.im h0
      rw [ht_im, Complex.zero_im] at him
      linarith [Real.pi_pos]⟩
  exact tendsto_gaussian_conv_of_continuousAt (C := ‖y‖ * ‖x‖) (by positivity)
    hcont.aestronglyMeasurable
    (fun t => (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (((hsmiV I _).le_opNorm x).trans
        (by simpa using mul_le_mul_of_nonneg_right (hsmiV_norm_le I _) (norm_nonneg x)))
      (norm_nonneg y)))
    hcont.continuousAt

private theorem continuous_sigma_apply (S : StandardModularData H) (a : H →L[ℂ] H) (h : H) :
    Continuous (fun t : ℝ => S.sigma t a h) := by
  have hcont1 : Continuous (fun t : ℝ => a (S.D.unitary (-t) h)) :=
    a.continuous.comp ((S.D.continuous_unitary_apply h).comp continuous_neg)
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have h1 := Metric.continuousAt_iff.mp
    ((S.D.continuous_unitary_apply (a (S.D.unitary (-t₀) h))).continuousAt (x := t₀))
    (ε / 2) (by positivity)
  have h2 := Metric.continuousAt_iff.mp (hcont1.continuousAt (x := t₀)) (ε / 2) (by positivity)
  obtain ⟨δ₁, hδ₁, hd1⟩ := h1
  obtain ⟨δ₂, hδ₂, hd2⟩ := h2
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht => ?_⟩
  have ht1 : dist t t₀ < δ₁ := ht.trans_le (min_le_left _ _)
  have ht2 : dist t t₀ < δ₂ := ht.trans_le (min_le_right _ _)
  change dist (S.D.unitary t (a (S.D.unitary (-t) h)))
      (S.D.unitary t₀ (a (S.D.unitary (-t₀) h))) < ε
  rw [dist_eq_norm]
  have hsplit : S.D.unitary t (a (S.D.unitary (-t) h)) -
      S.D.unitary t₀ (a (S.D.unitary (-t₀) h)) =
      S.D.unitary t (a (S.D.unitary (-t) h) - a (S.D.unitary (-t₀) h)) +
        (S.D.unitary t (a (S.D.unitary (-t₀) h)) - S.D.unitary t₀ (a (S.D.unitary (-t₀) h))) := by
    rw [map_sub]; abel
  rw [hsplit]
  refine (norm_add_le _ _).trans_lt ?_
  rw [S.D.norm_unitary_apply]
  have ha1 : ‖a (S.D.unitary (-t) h) - a (S.D.unitary (-t₀) h)‖ < ε / 2 := by
    simpa [dist_eq_norm] using hd2 ht2
  have ha2 : ‖S.D.unitary t (a (S.D.unitary (-t₀) h)) -
      S.D.unitary t₀ (a (S.D.unitary (-t₀) h))‖ < ε / 2 := by
    simpa [dist_eq_norm] using hd1 ht1
  linarith

private theorem norm_sigma_le (S : StandardModularData H) (a : H →L[ℂ] H) (t : ℝ) :
    ‖S.sigma t a‖ ≤ ‖a‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun x => ?_
  change ‖S.D.unitary t (a (S.D.unitary (-t) x))‖ ≤ ‖a‖ * ‖x‖
  rw [S.D.norm_unitary_apply]
  simpa only [S.D.norm_unitary_apply] using a.le_opNorm (S.D.unitary (-t) x)

private def smearOpN (I : HalfSidedModularInclusion H) (k : ℕ) (a : H →L[ℂ] H) (z : ℂ) :
    H →L[ℂ] H :=
  strongIntegral (fun t : ℝ => gKern k ((t : ℂ) - z)) (gKern_integrable k z)
    (fun t => I.modN.sigma t a) (continuous_sigma_apply I.modN a) ‖a‖
    (norm_sigma_le I.modN a)

private theorem smearOpN_mem (I : HalfSidedModularInclusion H) (k : ℕ) {a : H →L[ℂ] H}
    (ha : a ∈ I.N) (z : ℂ) :
    smearOpN I k a z ∈ I.N := by
  rw [← I.N.commutant_commutant]
  refine VonNeumannAlgebra.mem_commutant_iff.mpr fun c hc => ?_
  ext x
  change c (smearOpN I k a z x) = smearOpN I k a z (c x)
  unfold smearOpN
  rw [strongIntegral_apply, strongIntegral_apply]
  have hint := integrable_smul_bounded_orbit (gKern_integrable k z)
    (continuous_sigma_apply I.modN a x)
    (fun t => ((I.modN.sigma t a).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (norm_sigma_le I.modN a t) (norm_nonneg x)))
  rw [← c.integral_comp_comm hint]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [map_smul]
  congr 1
  have hcomm := (VonNeumannAlgebra.mem_commutant_iff.mp hc) (I.modN.sigma t a)
    (I.modN.modular_covariance t a ha)
  exact (congrArg (fun T : H →L[ℂ] H => T x) hcomm).symm

private theorem smearOpN_star (I : HalfSidedModularInclusion H) (k : ℕ) (a : H →L[ℂ] H) (z : ℂ) :
    star (smearOpN I k a z) = smearOpN I k (star a) (starRingEnd ℂ z) := by
  ext x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  unfold smearOpN
  rw [strongIntegral_apply, strongIntegral_apply]
  have hint1 := integrable_smul_bounded_orbit (gKern_integrable k z)
    (continuous_sigma_apply I.modN a y)
    (fun t => ((I.modN.sigma t a).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (norm_sigma_le I.modN a t) (norm_nonneg y)))
  have hint2 := integrable_smul_bounded_orbit (gKern_integrable k (starRingEnd ℂ z))
    (continuous_sigma_apply I.modN (star a) x)
    (fun t => ((I.modN.sigma t (star a)).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (norm_sigma_le I.modN (star a) t) (norm_nonneg x)))
  rw [← inner_conj_symm, ← integral_inner hint1, ← integral_conj, ← integral_inner hint2]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [inner_smul_right, inner_smul_right, map_mul, gKern_conj, map_sub, Complex.conj_ofReal,
    inner_conj_symm]
  congr 1
  have hstar_sig : star (I.modN.sigma t a) = I.modN.sigma t (star a) := by
    simp only [StandardModularData.sigma, star_mul, I.modN.D.unitary_star, neg_neg, mul_assoc]
  rw [← hstar_sig, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

private theorem smearOpN_norm_le (I : HalfSidedModularInclusion H) (k : ℕ) (a : H →L[ℂ] H)
    (z : ℂ) :
    ‖smearOpN I k a z‖ ≤ Real.exp (((k : ℝ) + 1) * z.im ^ 2) * ‖a‖ := by
  unfold smearOpN
  refine (norm_strongIntegral_le _ _ _ _ (norm_nonneg a) _).trans_eq ?_
  rw [gKern_integral_norm]

private theorem smearOpN_apply_xi (I : HalfSidedModularInclusion H) (k : ℕ) (a : H →L[ℂ] H)
    (z : ℂ) :
    smearOpN I k a z I.xi =
      ∫ t : ℝ, gKern k ((t : ℂ) - z) • I.modN.D.unitary t (a I.xi) := by
  unfold smearOpN
  rw [strongIntegral_apply]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  congr 1
  change I.modN.D.unitary t (a (I.modN.D.unitary (-t) I.modN.xi)) = I.modN.D.unitary t (a I.modN.xi)
  rw [I.modN.fixes_xi]

private theorem smearOpN_shift_real_xi (I : HalfSidedModularInclusion H) (k : ℕ) (a : H →L[ℂ] H)
    (r : ℝ) (z₀ : ℂ) :
    smearOpN I k a ((r : ℂ) + z₀) I.xi = I.modN.D.unitary r (smearOpN I k a z₀ I.xi) := by
  rw [smearOpN_apply_xi, smearOpN_apply_xi]
  have hint := integrable_smul_bounded_orbit (gKern_integrable k z₀)
    (I.modN.D.continuous_unitary_apply (a I.xi))
    (fun t => by rw [I.modN.D.norm_unitary_apply])
  rw [← (I.modN.D.unitary r).integral_comp_comm hint, ← integral_add_right_eq_self _ r]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [map_smul, show ((t + r : ℝ) : ℂ) - ((r : ℂ) + z₀) = (t : ℂ) - z₀ by push_cast; ring]
  congr 1
  have hadd : I.modN.D.unitary (t + r) = I.modN.D.unitary r * I.modN.D.unitary t := by
    rw [add_comm, I.modN.D.unitary_add]
  exact congrArg (fun T : H →L[ℂ] H => T (a I.xi)) hadd

private theorem differentiable_smearOpN_xi (I : HalfSidedModularInclusion H) (k : ℕ)
    (a : H →L[ℂ] H) :
    Differentiable ℂ (fun z : ℂ => smearOpN I k a z I.xi) := by
  intro z₀
  let Dvec : H := ∫ t : ℝ, (-gKern' k ((t : ℂ) - z₀)) • I.modN.D.unitary t (a I.xi)
  obtain ⟨B, hB_int, hB_nn, hB⟩ := gKern_taylor_bound k z₀ 0
  refine (hasDerivAt_iff_isLittleO.mpr ?_).differentiableAt (f' := Dvec)
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set IB : ℝ := (∫ t : ℝ, B t) * ‖a I.xi‖
  have hIB_nn : 0 ≤ IB := mul_nonneg (integral_nonneg hB_nn) (norm_nonneg _)
  let δ : ℝ := min 1 (c / (IB + 1))
  have hδpos : 0 < δ := lt_min zero_lt_one (by positivity)
  filter_upwards [Metric.ball_mem_nhds z₀ hδpos] with w hw
  have hdw : ‖w - z₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hw1 : w ∈ Metric.ball z₀ 1 := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hdw.trans_le (min_le_left _ _)
  have hint_g (z : ℂ) :
      Integrable (fun t : ℝ => gKern k ((t : ℂ) - z) • I.modN.D.unitary t (a I.xi)) :=
    integrable_smul_bounded_orbit (gKern_integrable k z)
      (I.modN.D.continuous_unitary_apply (a I.xi))
      (fun t => by rw [I.modN.D.norm_unitary_apply])
  have hint_d :
      Integrable (fun t : ℝ => (-gKern' k ((t : ℂ) - z₀)) • I.modN.D.unitary t (a I.xi)) :=
    integrable_smul_bounded_orbit (gKern'_integrable k z₀).neg
      (I.modN.D.continuous_unitary_apply (a I.xi))
      (fun t => by rw [I.modN.D.norm_unitary_apply])
  have hdiff_eq : smearOpN I k a w I.xi - smearOpN I k a z₀ I.xi - (w - z₀) • Dvec =
      ∫ t : ℝ, (gKern k ((t : ℂ) - w) - gKern k ((t : ℂ) - z₀) -
        (w - z₀) * (-gKern' k ((t : ℂ) - z₀))) • I.modN.D.unitary t (a I.xi) := by
    rw [smearOpN_apply_xi, smearOpN_apply_xi]
    dsimp [Dvec]
    have hint_sub : Integrable (fun t : ℝ =>
        gKern k ((t : ℂ) - w) • I.modN.D.unitary t (a I.xi) -
        gKern k ((t : ℂ) - z₀) • I.modN.D.unitary t (a I.xi)) :=
      (hint_g w).sub (hint_g z₀)
    have hint_sm : Integrable (fun t : ℝ =>
        (w - z₀) • ((-gKern' k ((t : ℂ) - z₀)) • I.modN.D.unitary t (a I.xi))) :=
      hint_d.smul (w - z₀)
    have h1 : (∫ t : ℝ, gKern k ((t : ℂ) - w) • I.modN.D.unitary t (a I.xi)) -
        (∫ t : ℝ, gKern k ((t : ℂ) - z₀) • I.modN.D.unitary t (a I.xi)) =
        ∫ t : ℝ, (gKern k ((t : ℂ) - w) • I.modN.D.unitary t (a I.xi) -
          gKern k ((t : ℂ) - z₀) • I.modN.D.unitary t (a I.xi)) :=
      (integral_sub (hint_g w) (hint_g z₀)).symm
    have h2 : (∫ t : ℝ, (gKern k ((t : ℂ) - w) • I.modN.D.unitary t (a I.xi) -
          gKern k ((t : ℂ) - z₀) • I.modN.D.unitary t (a I.xi))) -
        (∫ t : ℝ, (w - z₀) • ((-gKern' k ((t : ℂ) - z₀)) • I.modN.D.unitary t (a I.xi))) =
        ∫ t : ℝ, ((gKern k ((t : ℂ) - w) • I.modN.D.unitary t (a I.xi) -
          gKern k ((t : ℂ) - z₀) • I.modN.D.unitary t (a I.xi)) -
          (w - z₀) • ((-gKern' k ((t : ℂ) - z₀)) • I.modN.D.unitary t (a I.xi))) :=
      (integral_sub hint_sub hint_sm).symm
    rw [← integral_smul, h1, h2]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    rw [← sub_smul, ← mul_smul, ← sub_smul]
  rw [hdiff_eq]
  have hdom : Integrable (fun t : ℝ => B t * (‖w - z₀‖ ^ 2 * ‖a I.xi‖)) :=
    hB_int.mul_const _
  have hnorm_le :
      ‖∫ t : ℝ, (gKern k ((t : ℂ) - w) - gKern k ((t : ℂ) - z₀) -
        (w - z₀) * (-gKern' k ((t : ℂ) - z₀))) • I.modN.D.unitary t (a I.xi)‖ ≤
      ∫ t : ℝ, B t * (‖w - z₀‖ ^ 2 * ‖a I.xi‖) :=
    norm_integral_le_of_norm_le hdom (ae_of_all _ fun t => by
      rw [norm_smul, I.modN.D.norm_unitary_apply]
      have h1 := hB t w hw1
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at h1
      calc
        ‖gKern k ((t : ℂ) - w) - gKern k ((t : ℂ) - z₀) -
            (w - z₀) * (-gKern' k ((t : ℂ) - z₀))‖ * ‖a I.xi‖ ≤
          (B t * ‖w - z₀‖ ^ 2) * ‖a I.xi‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = B t * (‖w - z₀‖ ^ 2 * ‖a I.xi‖) := by ring)
  rw [integral_mul_const] at hnorm_le
  have hlt2 : ‖w - z₀‖ ≤ c / (IB + 1) := hdw.le.trans (min_le_right _ _)
  have hcoeff : IB * ‖w - z₀‖ ≤ c := by
    have hmul := (le_div_iff₀ (show 0 < IB + 1 by positivity)).mp hlt2
    nlinarith [norm_nonneg (w - z₀)]
  calc
    ‖∫ t : ℝ, (gKern k ((t : ℂ) - w) - gKern k ((t : ℂ) - z₀) -
        (w - z₀) * (-gKern' k ((t : ℂ) - z₀))) • I.modN.D.unitary t (a I.xi)‖ ≤
      IB * ‖w - z₀‖ ^ 2 :=
        hnorm_le.trans_eq (by rw [show IB = (∫ t : ℝ, B t) * ‖a I.xi‖ from rfl]; ring)
    _ = (IB * ‖w - z₀‖) * ‖w - z₀‖ := by ring
    _ ≤ c * ‖w - z₀‖ := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)

private theorem entire_eq_zero_of_real_eq_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hreal : ∀ r : ℝ, f (r : ℂ) = 0) (z : ℂ) : f z = 0 := by
  let b : ℝ := |z.im| + 1
  have hb : 0 < b := by dsimp [b]; positivity
  rcases le_or_gt 0 z.im with hz0 | hzneg
  · exact strip_eq_zero_of_real_eq_zero hb hf.continuous.continuousOn
      (fun w _ _ => hf w) hreal z hz0 (by dsimp [b]; linarith [le_abs_self z.im])
  · have hneg : f (-(-z)) = 0 :=
      strip_eq_zero_of_real_eq_zero (f := fun w => f (-w)) hb
        (hf.comp differentiable_id.neg).continuous.continuousOn
        (fun w _ _ => (hf (-w)).comp w differentiableAt_id.neg)
        (fun r => by simpa only [← Complex.ofReal_neg] using hreal (-r))
        (-z) (by simp; linarith) (by simp [b]; linarith [neg_le_abs z.im])
    simpa only [neg_neg] using hneg

private theorem hasDerivAt_conj_comp_conj {f : ℂ → ℂ} {c z₀ : ℂ}
    (hf : HasDerivAt f c (starRingEnd ℂ z₀)) :
    HasDerivAt (fun z => starRingEnd ℂ (f (starRingEnd ℂ z))) (starRingEnd ℂ c) z₀ := by
  rw [hasDerivAt_iff_isLittleO] at hf ⊢
  rw [Asymptotics.isLittleO_iff] at hf ⊢
  intro ε hε
  filter_upwards [(Complex.continuous_conj.tendsto z₀).eventually (hf hε)] with z hz
  have hval : starRingEnd ℂ (f (starRingEnd ℂ z)) - starRingEnd ℂ (f (starRingEnd ℂ z₀)) -
      (z - z₀) • (starRingEnd ℂ c) =
      starRingEnd ℂ (f (starRingEnd ℂ z) - f (starRingEnd ℂ z₀) -
        (starRingEnd ℂ z - starRingEnd ℂ z₀) • c) := by
    simp only [smul_eq_mul, map_sub, map_mul, starRingEnd_self_apply]
  rw [hval, Complex.norm_conj]
  simpa only [← map_sub, Complex.norm_conj] using hz

private theorem smearOpN_tomita_shift (I : HalfSidedModularInclusion H) (k : ℕ)
    {a : H →L[ℂ] H} (ha : a ∈ I.N) (z : ℂ) :
    I.modN.J (smearOpN I k (star a) (starRingEnd ℂ z) I.xi) =
      smearOpN I k a (z - (1 / 2 : ℂ) * Complex.I) I.xi := by
  have hproj_eq (R : ℕ) (w : ℂ) :
      ((modularPVM I.modN).proj (Icc (-(R : ℝ)) R) measurableSet_Icc).toClm
        (smearOpN I k a w I.xi) =
      specExp (modularPVM I.modN) R (Complex.I * w) (smearOpN I k a 0 I.xi) := by
    apply ext_inner_left ℂ
    intro y
    let P := ((modularPVM I.modN).proj (Icc (-(R : ℝ)) R) measurableSet_Icc).toClm
    let f : ℂ → ℂ := fun u =>
      inner ℂ y (P (smearOpN I k a u I.xi)) -
        inner ℂ y (specExp (modularPVM I.modN) R (Complex.I * u) (smearOpN I k a 0 I.xi))
    have hf : Differentiable ℂ f :=
      ((innerSL ℂ y).differentiable.comp
        (P.differentiable.comp (differentiable_smearOpN_xi I k a))).sub
        ((innerSL ℂ y).differentiable.comp
          (((differentiable_specExp (modularPVM I.modN) R).comp
            (differentiable_id.const_mul Complex.I)).clm_apply (differentiable_const _)))
    have hreal : ∀ r : ℝ, f (r : ℂ) = 0 := by
      intro r
      dsimp [f]
      have hsh := smearOpN_shift_real_xi I k a r 0
      rw [add_zero] at hsh
      rw [hsh, specExp_I_mul_real, modularPVM_unitary_eq, sub_eq_zero]
      rfl
    exact sub_eq_zero.mp (entire_eq_zero_of_real_eq_zero hf hreal w)
  have hzero : I.modN.J (smearOpN I k (star a) 0 I.xi) =
      smearOpN I k a (-(1 / 2 : ℂ) * Complex.I) I.xi := by
    have hmem : smearOpN I k a 0 ∈ I.modN.M := smearOpN_mem I k ha 0
    have hhg : (smearOpN I k a 0 I.xi, I.modN.J (smearOpN I k (star a) 0 I.xi)) ∈
        I.modN.D.halfGraph := by
      have hstar0 : star (smearOpN I k a 0) = smearOpN I k (star a) 0 := by
        rw [smearOpN_star, map_zero]
      rw [← hstar0]
      exact I.modN.core_halfGraph (smearOpN I k a 0) hmem
    have hhg' : (smearOpN I k a 0 I.xi, I.modN.J (smearOpN I k (star a) 0 I.xi)) ∈
        (borelRealSpectralCalculus (modularPVM I.modN)).halfGraph := by
      rwa [← modularPVM_D_eq I.modN]
    have hproj_match (R : ℕ) :
        ((modularPVM I.modN).proj (Icc (-(R : ℝ)) R) measurableSet_Icc).toClm
          (I.modN.J (smearOpN I k (star a) 0 I.xi)) =
        ((modularPVM I.modN).proj (Icc (-(R : ℝ)) R) measurableSet_Icc).toClm
          (smearOpN I k a (-(1 / 2 : ℂ) * Complex.I) I.xi) := by
      rw [halfGraph_proj_Icc_eq (modularPVM I.modN) hhg' R,
        hproj_eq R (-(1 / 2 : ℂ) * Complex.I)]
      have harg : Complex.I * (-(1 / 2 : ℂ) * Complex.I) = 1 / 2 := by
        linear_combination -(1 / 2 : ℂ) * Complex.I_sq
      rw [harg]
      have hcut : ((modularPVM I.modN).proj (Icc (-(R : ℝ)) R) measurableSet_Icc).toClm.comp
          ((borelRealSpectralCalculus (modularPVM I.modN)).calculus (halfExponentialCutoff R)) =
          specExp (modularPVM I.modN) R (1 / 2) := by
        have hm_cut : Measurable (fun u =>
            (Icc (-(R : ℝ)) R).indicator (fun _ => (1 : ℂ)) u * halfExponentialCutoff R u) :=
          (measurable_const.indicator measurableSet_Icc).mul
            (halfExponentialCutoff R).continuous.measurable
        have hb_cut : ∀ u, ‖(Icc (-(R : ℝ)) R).indicator (fun _ => (1 : ℂ)) u *
            halfExponentialCutoff R u‖ ≤ ‖halfExponentialCutoff R‖ := fun u => by
          by_cases hu : u ∈ Icc (-(R : ℝ)) R
          · simp only [indicator_of_mem hu, one_mul]
            exact (halfExponentialCutoff R).norm_coe_le_norm u
          · simp only [indicator_of_notMem hu, zero_mul, norm_zero]
            exact norm_nonneg _
        change ((modularPVM I.modN).proj (Icc (-(R : ℝ)) R) measurableSet_Icc).toClm.comp
          (BorelPVM.offDiagOpB (modularPVM I.modN) (halfExponentialCutoff R)
            (halfExponentialCutoff R).continuous.measurable
            (halfExponentialCutoff R).norm_coe_le_norm) = _
        rw [BorelPVM.offDiagOpB_proj_left_of (modularPVM I.modN) (halfExponentialCutoff R)
          (halfExponentialCutoff R).continuous.measurable
          (halfExponentialCutoff R).norm_coe_le_norm measurableSet_Icc hm_cut hb_cut]
        refine BorelPVM.offDiagOpB_congr (modularPVM I.modN) (funext fun u => ?_) hm_cut hb_cut
          (specExpFun_measurable R (1 / 2)) (specExpFun_norm_le R (1 / 2))
        by_cases hu : u ∈ Icc (-(R : ℝ)) R
        · simp only [specExpFun, indicator_of_mem hu, one_mul]
          change (Real.exp (min (R : ℝ) u / 2) : ℂ) = Complex.exp ((1 / 2 : ℂ) * (u : ℂ))
          rw [min_eq_right hu.2, Complex.ofReal_exp]; congr 1; push_cast; ring
        · simp [specExpFun, indicator_of_notMem hu]
      exact congrArg (fun T : H →L[ℂ] H => T (smearOpN I k a 0 I.xi)) hcut
    have h1 := proj_Icc_tendsto_self' (modularPVM I.modN)
      (I.modN.J (smearOpN I k (star a) 0 I.xi))
    have h2 := proj_Icc_tendsto_self' (modularPVM I.modN)
      (smearOpN I k a (-(1 / 2 : ℂ) * Complex.I) I.xi)
    exact tendsto_nhds_unique h1 (h2.congr fun R => (hproj_match R).symm)
  apply ext_inner_left ℂ
  intro y
  let f : ℂ → ℂ := fun w =>
    inner ℂ y (I.modN.J (smearOpN I k (star a) (starRingEnd ℂ w) I.xi)) -
      inner ℂ y (smearOpN I k a (w - (1 / 2 : ℂ) * Complex.I) I.xi)
  have hf : Differentiable ℂ f := by
    have hL : Differentiable ℂ (fun w : ℂ =>
        inner ℂ y (I.modN.J (smearOpN I k (star a) (starRingEnd ℂ w) I.xi))) := by
      have heq : (fun w : ℂ =>
          inner ℂ y (I.modN.J (smearOpN I k (star a) (starRingEnd ℂ w) I.xi))) =
          fun w => starRingEnd ℂ (inner ℂ (I.modN.J y)
            (smearOpN I k (star a) (starRingEnd ℂ w) I.xi)) := by
        funext w
        have h := antiunitary_inner I.modN.J (I.modN.J y)
          (smearOpN I k (star a) (starRingEnd ℂ w) I.xi)
        rw [I.modN.conjugation y, Complex.star_def] at h
        exact h
      rw [heq]
      intro w₀
      have hd := ((innerSL ℂ (I.modN.J y)).differentiable.comp
        (differentiable_smearOpN_xi I k (star a)) (starRingEnd ℂ w₀)).hasDerivAt
      exact (hasDerivAt_conj_comp_conj hd).differentiableAt
    have hR : Differentiable ℂ (fun w : ℂ =>
        inner ℂ y (smearOpN I k a (w - (1 / 2 : ℂ) * Complex.I) I.xi)) :=
      (innerSL ℂ y).differentiable.comp
        ((differentiable_smearOpN_xi I k a).comp (differentiable_id.sub_const _))
    exact hL.sub hR
  have hreal : ∀ r : ℝ, f (r : ℂ) = 0 := by
    intro r
    dsimp [f]
    rw [Complex.conj_ofReal, sub_eq_zero]
    have h1 := smearOpN_shift_real_xi I k (star a) r 0
    rw [add_zero] at h1
    have h2 := smearOpN_shift_real_xi I k a r (-(1 / 2 : ℂ) * Complex.I)
    have hsub : (r : ℂ) - (1 / 2 : ℂ) * Complex.I = (r : ℂ) + -(1 / 2 : ℂ) * Complex.I := by ring
    rw [h1, standardModularData_J_comm_unitary' I.modN r, hzero, hsub, h2]
  exact sub_eq_zero.mp (entire_eq_zero_of_real_eq_zero hf hreal z)

private theorem smearOpN_tendsto (I : HalfSidedModularInclusion H) (a : H →L[ℂ] H) :
    Tendsto (fun k : ℕ => smearOpN I k a 0 I.xi) atTop (𝓝 (a I.xi)) := by
  have hfun : (fun k : ℕ => smearOpN I k a 0 I.xi) =
      fun k => ∫ t : ℝ, gKern k ((t : ℂ) - (0 : ℝ)) • I.modN.D.unitary t (a I.xi) := by
    funext k
    rw [smearOpN_apply_xi, Complex.ofReal_zero]
  rw [hfun]
  have hcont : Continuous (fun t : ℝ => I.modN.D.unitary t (a I.xi)) :=
    I.modN.D.continuous_unitary_apply (a I.xi)
  simpa only [RealSpectralCalculus.unitary_zero, _root_.one_apply_eq_self] using
    tendsto_gaussian_conv_of_continuousAt (s := 0) (C := ‖a I.xi‖) (norm_nonneg _)
      hcont.aestronglyMeasurable (fun t => by rw [I.modN.D.norm_unitary_apply]) hcont.continuousAt

private def modularBilinear (S : StandardModularData H) : H →L[ℂ] H →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂
    { toFun := fun x =>
        { toFun := fun y => inner ℂ (S.J x) y
          map_add' := fun y₁ y₂ => inner_add_right _ _ _
          map_smul' := fun c y => by simp [inner_smul_right] }
      map_add' := fun x₁ x₂ => by
        ext y; simp [map_add, inner_add_left]
      map_smul' := fun c x => by
        ext y
        change inner ℂ (S.J (c • x)) y = c * inner ℂ (S.J x) y
        rw [map_smulₛₗ, inner_smul_left, starRingEnd_self_apply] }
    1
    (fun x y => by
      change ‖inner ℂ (S.J x) y‖ ≤ 1 * ‖x‖ * ‖y‖
      rw [one_mul]
      refine (norm_inner_le_norm _ _).trans ?_
      rw [S.J.norm_map])

private def hsmiVnConj (I : HalfSidedModularInclusion H) (n : ℕ) (w : ℂ) : H →L[ℂ] H :=
  I.modN.jConjugate (hsmiVn I n (starRingEnd ℂ w))

private theorem differentiable_hsmiVnConj (I : HalfSidedModularInclusion H) (n : ℕ) :
    Differentiable ℂ (hsmiVnConj I n) := by
  intro w₀
  have hd := (differentiable_hsmiVn I n (starRingEnd ℂ w₀)).hasDerivAt
  let D : H →L[ℂ] H := deriv (hsmiVn I n) (starRingEnd ℂ w₀)
  refine (hasDerivAt_iff_isLittleO.mpr ?_).differentiableAt (f' := I.modN.jConjugate D)
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hd
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [(Complex.continuous_conj.tendsto w₀).eventually (hd hε)] with w hw
  have hval : hsmiVnConj I n w - hsmiVnConj I n w₀ - (w - w₀) • I.modN.jConjugate D =
      I.modN.jConjugate (hsmiVn I n (starRingEnd ℂ w) - hsmiVn I n (starRingEnd ℂ w₀) -
        (starRingEnd ℂ w - starRingEnd ℂ w₀) • D) := by
    ext x
    change I.modN.J (hsmiVn I n (starRingEnd ℂ w) (I.modN.J x)) -
        I.modN.J (hsmiVn I n (starRingEnd ℂ w₀) (I.modN.J x)) -
        (w - w₀) • I.modN.J (D (I.modN.J x)) =
      I.modN.J ((hsmiVn I n (starRingEnd ℂ w) (I.modN.J x) -
        hsmiVn I n (starRingEnd ℂ w₀) (I.modN.J x)) -
        (starRingEnd ℂ w - starRingEnd ℂ w₀) • D (I.modN.J x))
    rw [map_sub, map_sub, map_smulₛₗ, map_sub, starRingEnd_self_apply, starRingEnd_self_apply]
  rw [hval]
  have hnorm_j : ‖I.modN.jConjugate (hsmiVn I n (starRingEnd ℂ w) -
      hsmiVn I n (starRingEnd ℂ w₀) - (starRingEnd ℂ w - starRingEnd ℂ w₀) • D)‖ =
      ‖hsmiVn I n (starRingEnd ℂ w) - hsmiVn I n (starRingEnd ℂ w₀) -
        (starRingEnd ℂ w - starRingEnd ℂ w₀) • D‖ :=
    antiunitaryConj_norm (standardJInvolution I.modN) _
  rw [hnorm_j]
  simpa only [← map_sub, Complex.norm_conj] using hw

private theorem entire_i_periodic_bounded_const {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hper : ∀ w : ℂ, f (w + Complex.I) = f w)
    {M : ℝ} (hbd_strip : ∀ w : ℂ, |w.im| ≤ 1 → ‖f w‖ ≤ M) (ζ : ℂ) :
    f ζ = f 0 := by
  have hper_int : ∀ (m : ℤ) (w : ℂ), f (w + (m : ℂ) * Complex.I) = f w := by
    intro m
    induction m using Int.induction_on with
    | zero => intro w; simp
    | succ d ih =>
      intro w
      push_cast
      have h1 : w + ((d : ℂ) + 1) * Complex.I = (w + ((d : ℤ) : ℂ) * Complex.I) + Complex.I := by
        push_cast; ring
      rw [h1, hper, ih]
    | pred d ih =>
      intro w
      push_cast
      have h1 : (w + (-(d : ℂ) - 1) * Complex.I) + Complex.I =
          w + ((-(d : ℤ) : ℤ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [← hper, h1, ih]
  have hbounded : Bornology.IsBounded (Set.range f) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨M, ?_⟩
    rintro _ ⟨w, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    let m : ℤ := ⌊w.im⌋
    let w₀ : ℂ := w - (m : ℂ) * Complex.I
    have hw_eq : w = w₀ + (m : ℂ) * Complex.I := by dsimp [w₀]; ring
    rw [hw_eq, hper_int m w₀]
    refine hbd_strip w₀ ?_
    have him : w₀.im = w.im - (m : ℝ) := by simp [w₀]
    rw [him, abs_le]
    have hfl1 : (m : ℝ) ≤ w.im := Int.floor_le w.im
    have hfl2 : w.im < (m : ℝ) + 1 := Int.lt_floor_add_one w.im
    exact ⟨by linarith, by linarith⟩
  exact hf.apply_eq_apply_of_bounded hbounded ζ 0

private theorem hsmiVn_liouville_period_line (I : HalfSidedModularInclusion H) (n k : ℕ) (s r : ℝ)
    {a b : H →L[ℂ] H} (ha : a ∈ I.N) (hb : b ∈ I.N) :
    modularBilinear I.modN
        (smearOpN I k b (-((r : ℂ) + (1 / 2 : ℂ) * Complex.I)) I.xi)
        (hsmiVn I n ((s : ℂ) + (2 * (Real.pi : ℂ)) * ((r : ℂ) + (1 / 2 : ℂ) * Complex.I))
          (smearOpN I k a (-((r : ℂ) + (1 / 2 : ℂ) * Complex.I)) I.xi)) =
      modularBilinear I.modN
        (hsmiVnConj I n ((s : ℂ) + (2 * (Real.pi : ℂ)) * ((r : ℂ) - (1 / 2 : ℂ) * Complex.I))
          (smearOpN I k a (-((r : ℂ) - (1 / 2 : ℂ) * Complex.I) -
            (1 / 2 : ℂ) * Complex.I) I.xi))
        (smearOpN I k b (-((r : ℂ) - (1 / 2 : ℂ) * Complex.I) - (1 / 2 : ℂ) * Complex.I) I.xi) := by
  have harg_p : (s : ℂ) + (2 * (Real.pi : ℂ)) * ((r : ℂ) + (1 / 2 : ℂ) * Complex.I) =
      ((s + 2 * Real.pi * r : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I := by
    push_cast; ring
  have harg_m : starRingEnd ℂ
      ((s : ℂ) + (2 * (Real.pi : ℂ)) * ((r : ℂ) - (1 / 2 : ℂ) * Complex.I)) =
      ((s + 2 * Real.pi * r : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I := by
    simp only [map_add, map_mul, map_sub, Complex.conj_ofReal, map_ofNat, map_div₀, map_one,
      Complex.conj_I]
    push_cast; ring
  have hneg_p : -((r : ℂ) + (1 / 2 : ℂ) * Complex.I) = -(r : ℂ) - (1 / 2 : ℂ) * Complex.I := by
    ring
  have hneg_m : -((r : ℂ) - (1 / 2 : ℂ) * Complex.I) - (1 / 2 : ℂ) * Complex.I = -(r : ℂ) := by
    ring
  have ha_mem : smearOpN I k (star a) (-(r : ℂ)) ∈ I.modN.M :=
    smearOpN_mem I k (star_mem ha) _
  have hb_mem : smearOpN I k (star b) (-(r : ℂ)) ∈ I.modN.M :=
    smearOpN_mem I k (star_mem hb) _
  have hstar_a : star (smearOpN I k (star a) (-(r : ℂ))) = smearOpN I k a (-(r : ℂ)) := by
    rw [smearOpN_star, star_star, map_neg, Complex.conj_ofReal]
  have hstar_b : star (smearOpN I k (star b) (-(r : ℂ))) = smearOpN I k b (-(r : ℂ)) := by
    rw [smearOpN_star, star_star, map_neg, Complex.conj_ofReal]
  have hherm := hsmiVn_top_isModularHermitian I n (s + 2 * Real.pi * r) _ _ ha_mem hb_mem
  rw [hstar_a, hstar_b] at hherm
  have hsh_a := smearOpN_tomita_shift I k ha (-(r : ℂ))
  have hsh_b := smearOpN_tomita_shift I k hb (-(r : ℂ))
  rw [map_neg, Complex.conj_ofReal] at hsh_a hsh_b
  change inner ℂ (I.modN.J (smearOpN I k b (-((r : ℂ) + (1 / 2 : ℂ) * Complex.I)) I.xi))
      (hsmiVn I n ((s : ℂ) + (2 * (Real.pi : ℂ)) * ((r : ℂ) + (1 / 2 : ℂ) * Complex.I))
        (smearOpN I k a (-((r : ℂ) + (1 / 2 : ℂ) * Complex.I)) I.xi)) =
    inner ℂ (I.modN.J (hsmiVnConj I n
        ((s : ℂ) + (2 * (Real.pi : ℂ)) * ((r : ℂ) - (1 / 2 : ℂ) * Complex.I))
        (smearOpN I k a (-((r : ℂ) - (1 / 2 : ℂ) * Complex.I) -
          (1 / 2 : ℂ) * Complex.I) I.xi)))
      (smearOpN I k b (-((r : ℂ) - (1 / 2 : ℂ) * Complex.I) - (1 / 2 : ℂ) * Complex.I) I.xi)
  rw [harg_p, hneg_p, hneg_m, ← hsh_b, ← hsh_a, I.modN.conjugation]
  have hR_simp : I.modN.J (hsmiVnConj I n
      ((s : ℂ) + (2 * (Real.pi : ℂ)) * ((r : ℂ) - (1 / 2 : ℂ) * Complex.I))
      (smearOpN I k a (-(r : ℂ)) I.xi)) =
      hsmiVn I n (((s + 2 * Real.pi * r : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I)
        (I.modN.J (smearOpN I k a (-(r : ℂ)) I.xi)) := by
    unfold hsmiVnConj
    rw [harg_m]
    exact I.modN.conjugation _
  rw [hR_simp]
  calc
    inner ℂ (smearOpN I k (star b) (-(r : ℂ)) I.xi)
        (hsmiVn I n (((s + 2 * Real.pi * r : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I)
          (I.modN.J (smearOpN I k (star a) (-(r : ℂ)) I.xi)))
        = inner ℂ (I.modN.jConjugate
            (hsmiVn I n (((s + 2 * Real.pi * r : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I))
            (smearOpN I k (star a) (-(r : ℂ)) I.xi))
          (I.modN.J (smearOpN I k (star b) (-(r : ℂ)) I.xi)) := by
          have h := antiunitary_inner I.modN.J
            (hsmiVn I n (((s + 2 * Real.pi * r : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I)
              (I.modN.J (smearOpN I k (star a) (-(r : ℂ)) I.xi)))
            (smearOpN I k (star b) (-(r : ℂ)) I.xi)
          rw [Complex.star_def, inner_conj_symm] at h
          exact h.symm
    _ = inner ℂ (I.modN.J (smearOpN I k b (-(r : ℂ)) I.xi))
          (I.modN.jConjugate
            (hsmiVn I n (((s + 2 * Real.pi * r : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I))
            (smearOpN I k a (-(r : ℂ)) I.xi)) := hherm.symm
    _ = inner ℂ (hsmiVn I n (((s + 2 * Real.pi * r : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I)
          (I.modN.J (smearOpN I k a (-(r : ℂ)) I.xi)))
        (smearOpN I k b (-(r : ℂ)) I.xi) := by
          have h := antiunitary_inner I.modN.J
            (smearOpN I k b (-(r : ℂ)) I.xi)
            (hsmiVn I n (((s + 2 * Real.pi * r : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I)
              (I.modN.J (smearOpN I k a (-(r : ℂ)) I.xi)))
          rw [Complex.star_def, inner_conj_symm] at h
          exact h

private theorem hsmiVn_liouville_const (I : HalfSidedModularInclusion H) (n k : ℕ) (s : ℝ)
    {a b : H →L[ℂ] H} (ha : a ∈ I.N) (hb : b ∈ I.N) (ζ : ℂ) :
    inner ℂ (I.modN.J (smearOpN I k b (-ζ) I.xi))
        (hsmiVn I n ((s : ℂ) + (2 * (Real.pi : ℂ)) * ζ) (smearOpN I k a (-ζ) I.xi)) =
      inner ℂ (I.modN.J (smearOpN I k b 0 I.xi))
        (hsmiVn I n (s : ℂ) (smearOpN I k a 0 I.xi)) := by
  let B := modularBilinear I.modN
  let g₁ : ℂ → ℂ := fun w =>
    B (smearOpN I k b (-w) I.xi)
      (hsmiVn I n ((s : ℂ) + (2 * (Real.pi : ℂ)) * w) (smearOpN I k a (-w) I.xi))
  let g₂ : ℂ → ℂ := fun w =>
    B (hsmiVnConj I n ((s : ℂ) + (2 * (Real.pi : ℂ)) * w)
        (smearOpN I k a (-w - (1 / 2 : ℂ) * Complex.I) I.xi))
      (smearOpN I k b (-w - (1 / 2 : ℂ) * Complex.I) I.xi)
  have haff : Differentiable ℂ (fun w : ℂ => (s : ℂ) + (2 * (Real.pi : ℂ)) * w) :=
    (differentiable_const _).add (differentiable_id.const_mul _)
  have hg₁ : Differentiable ℂ g₁ := by
    have h1 : Differentiable ℂ (fun w => B (smearOpN I k b (-w) I.xi)) :=
      B.differentiable.comp ((differentiable_smearOpN_xi I k b).comp differentiable_id.neg)
    have h2 : Differentiable ℂ (fun w =>
        hsmiVn I n ((s : ℂ) + (2 * (Real.pi : ℂ)) * w) (smearOpN I k a (-w) I.xi)) :=
      ((differentiable_hsmiVn I n).comp haff).clm_apply
        ((differentiable_smearOpN_xi I k a).comp differentiable_id.neg)
    exact h1.clm_apply h2
  have hg₂ : Differentiable ℂ g₂ := by
    have h1 : Differentiable ℂ (fun w =>
        B (hsmiVnConj I n ((s : ℂ) + (2 * (Real.pi : ℂ)) * w)
          (smearOpN I k a (-w - (1 / 2 : ℂ) * Complex.I) I.xi))) :=
      B.differentiable.comp
        (((differentiable_hsmiVnConj I n).comp haff).clm_apply
          ((differentiable_smearOpN_xi I k a).comp (differentiable_id.neg.sub_const _)))
    have h2 : Differentiable ℂ (fun w => smearOpN I k b (-w - (1 / 2 : ℂ) * Complex.I) I.xi) :=
      (differentiable_smearOpN_xi I k b).comp (differentiable_id.neg.sub_const _)
    exact h1.clm_apply h2
  have hg₁_eq_g₂_real : ∀ r : ℝ, g₁ (r : ℂ) = g₂ (r : ℂ) := by
    intro r
    have harg : (s : ℂ) + (2 * (Real.pi : ℂ)) * (r : ℂ) = ((s + 2 * Real.pi * r : ℝ) : ℂ) := by
      push_cast; ring
    have ha_mem : smearOpN I k (star a) (-(r : ℂ)) ∈ I.modN.M :=
      smearOpN_mem I k (star_mem ha) _
    have hb_mem : smearOpN I k (star b) (-(r : ℂ)) ∈ I.modN.M :=
      smearOpN_mem I k (star_mem hb) _
    have hstar_a : star (smearOpN I k (star a) (-(r : ℂ))) = smearOpN I k a (-(r : ℂ)) := by
      rw [smearOpN_star, star_star, map_neg, Complex.conj_ofReal]
    have hstar_b : star (smearOpN I k (star b) (-(r : ℂ))) = smearOpN I k b (-(r : ℂ)) := by
      rw [smearOpN_star, star_star, map_neg, Complex.conj_ofReal]
    have hherm := hsmiVn_real_isModularHermitian I n (s + 2 * Real.pi * r) _ _ ha_mem hb_mem
    rw [hstar_a, hstar_b] at hherm
    have hsh_a := smearOpN_tomita_shift I k ha (-(r : ℂ))
    have hsh_b := smearOpN_tomita_shift I k hb (-(r : ℂ))
    rw [map_neg, Complex.conj_ofReal] at hsh_a hsh_b
    have hJa : smearOpN I k (star a) (-(r : ℂ)) I.xi =
        I.modN.J (smearOpN I k a (-(r : ℂ) - (1 / 2 : ℂ) * Complex.I) I.xi) := by
      rw [← hsh_a, I.modN.conjugation]
    change inner ℂ (I.modN.J (smearOpN I k b (-(r : ℂ)) I.xi))
        (hsmiVn I n ((s : ℂ) + (2 * (Real.pi : ℂ)) * (r : ℂ))
          (smearOpN I k a (-(r : ℂ)) I.xi)) =
      inner ℂ (I.modN.J (hsmiVnConj I n ((s : ℂ) + (2 * (Real.pi : ℂ)) * (r : ℂ))
          (smearOpN I k a (-(r : ℂ) - (1 / 2 : ℂ) * Complex.I) I.xi)))
        (smearOpN I k b (-(r : ℂ) - (1 / 2 : ℂ) * Complex.I) I.xi)
    rw [harg]
    have hconj_arg : starRingEnd ℂ (((s + 2 * Real.pi * r : ℝ) : ℂ)) =
        ((s + 2 * Real.pi * r : ℝ) : ℂ) := Complex.conj_ofReal _
    have hJ_cancel : I.modN.J (hsmiVnConj I n ((s + 2 * Real.pi * r : ℝ) : ℂ)
        (smearOpN I k a (-(r : ℂ) - (1 / 2 : ℂ) * Complex.I) I.xi)) =
        hsmiVn I n ((s + 2 * Real.pi * r : ℝ) : ℂ)
          (I.modN.J (smearOpN I k a (-(r : ℂ) - (1 / 2 : ℂ) * Complex.I) I.xi)) := by
      unfold hsmiVnConj
      rw [hconj_arg]
      exact I.modN.conjugation _
    rw [hJ_cancel, ← hJa, ← hsh_b]
    exact hherm
  have hg₁_eq_g₂ : ∀ w : ℂ, g₁ w = g₂ w := fun w =>
    sub_eq_zero.mp (entire_eq_zero_of_real_eq_zero (hg₁.sub hg₂)
      (fun r => sub_eq_zero.mpr (hg₁_eq_g₂_real r)) w)
  have hper_line : ∀ r : ℝ,
      g₁ ((r : ℂ) + (1 / 2 : ℂ) * Complex.I) = g₂ ((r : ℂ) - (1 / 2 : ℂ) * Complex.I) :=
    fun r => hsmiVn_liouville_period_line I n k s r ha hb
  have hper : ∀ w : ℂ, g₁ (w + Complex.I) = g₁ w := by
    let p : ℂ → ℂ := fun w => g₁ (w + (1 / 2 : ℂ) * Complex.I) - g₁ (w - (1 / 2 : ℂ) * Complex.I)
    have hp : Differentiable ℂ p :=
      (hg₁.comp (differentiable_id.add_const _)).sub (hg₁.comp (differentiable_id.sub_const _))
    have hp_real : ∀ r : ℝ, p (r : ℂ) = 0 := fun r => by
      dsimp [p]
      rw [hper_line r, ← hg₁_eq_g₂, sub_self]
    intro w
    have h0 := entire_eq_zero_of_real_eq_zero hp hp_real (w + (1 / 2 : ℂ) * Complex.I)
    dsimp [p] at h0
    have h1 : w + (1 / 2 : ℂ) * Complex.I + (1 / 2 : ℂ) * Complex.I = w + Complex.I := by ring
    have h2 : w + (1 / 2 : ℂ) * Complex.I - (1 / 2 : ℂ) * Complex.I = w := by ring
    rw [h1, h2, sub_eq_zero] at h0
    exact h0
  let M : ℝ :=
    (Real.exp (((k : ℝ) + 1) * 1) * ‖b‖) *
    (Real.exp (((n : ℝ) + 1) * (5 * Real.pi / 2) ^ 2)) *
    (Real.exp (((k : ℝ) + 1) * 1) * ‖a‖)
  have hbd_strip : ∀ w : ℂ, |w.im| ≤ 1 → ‖g₁ w‖ ≤ M := by
    intro w hw
    have hnorm_b : ‖smearOpN I k b (-w) I.xi‖ ≤ Real.exp (((k : ℝ) + 1) * 1) * ‖b‖ := by
      refine ((smearOpN I k b (-w)).le_opNorm I.xi).trans ?_
      rw [I.norm_xi, mul_one]
      refine (smearOpN_norm_le I k b (-w)).trans ?_
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg b)
      have hsq : (-w).im ^ 2 ≤ 1 := by
        simp only [Complex.neg_im, neg_sq]
        nlinarith [sq_abs w.im, abs_nonneg w.im]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hnorm_a : ‖smearOpN I k a (-w) I.xi‖ ≤ Real.exp (((k : ℝ) + 1) * 1) * ‖a‖ := by
      refine ((smearOpN I k a (-w)).le_opNorm I.xi).trans ?_
      rw [I.norm_xi, mul_one]
      refine (smearOpN_norm_le I k a (-w)).trans ?_
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg a)
      have hsq : (-w).im ^ 2 ≤ 1 := by
        simp only [Complex.neg_im, neg_sq]
        nlinarith [sq_abs w.im, abs_nonneg w.im]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hnorm_V : ‖hsmiVn I n ((s : ℂ) + (2 * (Real.pi : ℂ)) * w)‖ ≤
        Real.exp (((n : ℝ) + 1) * (5 * Real.pi / 2) ^ 2) := by
      refine (hsmiVn_norm_le I n _).trans (Real.exp_le_exp.mpr ?_)
      have him : ((s : ℂ) + (2 * (Real.pi : ℂ)) * w).im = 2 * Real.pi * w.im := by simp
      rw [him]
      have habs : |Real.pi / 2 - 2 * Real.pi * w.im| ≤ 5 * Real.pi / 2 := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_pos (by positivity), abs_mul, abs_of_pos (by positivity)]
        nlinarith [Real.pi_pos]
      have hsq : (Real.pi / 2 - 2 * Real.pi * w.im) ^ 2 ≤ (5 * Real.pi / 2) ^ 2 := by
        nlinarith [sq_abs (Real.pi / 2 - 2 * Real.pi * w.im),
          abs_nonneg (Real.pi / 2 - 2 * Real.pi * w.im), habs, Real.pi_pos]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    change ‖inner ℂ (I.modN.J (smearOpN I k b (-w) I.xi))
        (hsmiVn I n ((s : ℂ) + (2 * (Real.pi : ℂ)) * w) (smearOpN I k a (-w) I.xi))‖ ≤ M
    refine (norm_inner_le_norm _ _).trans ?_
    rw [I.modN.J.norm_map]
    have hVa := (hsmiVn I n ((s : ℂ) + (2 * (Real.pi : ℂ)) * w)).le_opNorm
      (smearOpN I k a (-w) I.xi)
    have hVa_le : ‖hsmiVn I n ((s : ℂ) + (2 * (Real.pi : ℂ)) * w) (smearOpN I k a (-w) I.xi)‖ ≤
        Real.exp (((n : ℝ) + 1) * (5 * Real.pi / 2) ^ 2) *
          (Real.exp (((k : ℝ) + 1) * 1) * ‖a‖) :=
      hVa.trans (mul_le_mul hnorm_V hnorm_a (norm_nonneg _) (by positivity))
    calc
      ‖smearOpN I k b (-w) I.xi‖ *
          ‖hsmiVn I n ((s : ℂ) + (2 * (Real.pi : ℂ)) * w) (smearOpN I k a (-w) I.xi)‖ ≤
        (Real.exp (((k : ℝ) + 1) * 1) * ‖b‖) *
          (Real.exp (((n : ℝ) + 1) * (5 * Real.pi / 2) ^ 2) *
            (Real.exp (((k : ℝ) + 1) * 1) * ‖a‖)) :=
        mul_le_mul hnorm_b hVa_le (norm_nonneg _) (by positivity)
      _ = M := by dsimp [M]; ring
  have hconst := entire_i_periodic_bounded_const hg₁ hper hbd_strip ζ
  simpa only [g₁, B, modularBilinear, LinearMap.mkContinuous₂_apply, LinearMap.coe_mk,
    AddHom.coe_mk, neg_zero, mul_zero, add_zero] using hconst

private theorem hsmiVn_shift_real (I : HalfSidedModularInclusion H) (n : ℕ) (s u : ℝ) :
    hsmiVn I n ((s + u : ℝ) : ℂ) =
      I.modN.D.unitary (-u / (2 * Real.pi)) * hsmiVn I n (s : ℂ) *
        I.modN.D.unitary (u / (2 * Real.pi)) := by
  let L : H →L[ℂ] H := hsmiVn I n ((s + u : ℝ) : ℂ)
  let R : H →L[ℂ] H :=
    I.modN.D.unitary (-u / (2 * Real.pi)) * hsmiVn I n (s : ℂ) *
      I.modN.D.unitary (u / (2 * Real.pi))
  have hcore : ∀ (a b : H →L[ℂ] H), a ∈ I.N → b ∈ I.N →
      inner ℂ (I.modN.J (b I.xi)) (L (a I.xi)) = inner ℂ (I.modN.J (b I.xi)) (R (a I.xi)) := by
    intro a b ha hb
    have hseq (k : ℕ) :
        inner ℂ (I.modN.J (smearOpN I k b 0 I.xi)) (L (smearOpN I k a 0 I.xi)) =
          inner ℂ (I.modN.J (smearOpN I k b 0 I.xi)) (R (smearOpN I k a 0 I.xi)) := by
      let r : ℝ := u / (2 * Real.pi)
      have hconst := hsmiVn_liouville_const I n k s ha hb (r : ℂ)
      have harg : (s : ℂ) + (2 * (Real.pi : ℂ)) * (r : ℂ) = ((s + u : ℝ) : ℂ) := by
        dsimp [r]
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
        push_cast; field_simp [hpi]
      have hsha : smearOpN I k a (-(r : ℂ)) I.xi =
          I.modN.D.unitary (-r) (smearOpN I k a 0 I.xi) := by
        have h := smearOpN_shift_real_xi I k a (-r) 0
        simpa only [add_zero, Complex.ofReal_neg] using h
      have hshb : smearOpN I k b (-(r : ℂ)) I.xi =
          I.modN.D.unitary (-r) (smearOpN I k b 0 I.xi) := by
        have h := smearOpN_shift_real_xi I k b (-r) 0
        simpa only [add_zero, Complex.ofReal_neg] using h
      rw [harg, hsha, hshb, standardModularData_J_comm_unitary' I.modN (-r)] at hconst
      have hadj : inner ℂ (I.modN.D.unitary (-r) (I.modN.J (smearOpN I k b 0 I.xi)))
          (L (I.modN.D.unitary (-r) (smearOpN I k a 0 I.xi))) =
          inner ℂ (I.modN.J (smearOpN I k b 0 I.xi))
            (I.modN.D.unitary r (L (I.modN.D.unitary (-r) (smearOpN I k a 0 I.xi)))) := by
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          I.modN.D.unitary_star, neg_neg]
      rw [hadj] at hconst
      have hstep := hsmiVn_liouville_const I n k (s + u) ha hb ((-r : ℝ) : ℂ)
      have harg2 : ((s + u : ℝ) : ℂ) + (2 * (Real.pi : ℂ)) * ((-r : ℝ) : ℂ) = (s : ℂ) := by
        dsimp [r]
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
        push_cast; field_simp [hpi]; ring
      have hsha2 : smearOpN I k a (-((-r : ℝ) : ℂ)) I.xi =
          I.modN.D.unitary r (smearOpN I k a 0 I.xi) := by
        have h := smearOpN_shift_real_xi I k a r 0
        simpa only [add_zero, Complex.ofReal_neg, neg_neg] using h
      have hshb2 : smearOpN I k b (-((-r : ℝ) : ℂ)) I.xi =
          I.modN.D.unitary r (smearOpN I k b 0 I.xi) := by
        have h := smearOpN_shift_real_xi I k b r 0
        simpa only [add_zero, Complex.ofReal_neg, neg_neg] using h
      rw [harg2, hsha2, hshb2, standardModularData_J_comm_unitary' I.modN r] at hstep
      have hadj2 : inner ℂ (I.modN.D.unitary r (I.modN.J (smearOpN I k b 0 I.xi)))
          (hsmiVn I n (s : ℂ) (I.modN.D.unitary r (smearOpN I k a 0 I.xi))) =
          inner ℂ (I.modN.J (smearOpN I k b 0 I.xi))
            (R (smearOpN I k a 0 I.xi)) := by
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          I.modN.D.unitary_star]
        have hnr : -r = -u / (2 * Real.pi) := by dsimp [r]; ring
        rw [hnr]; rfl
      rw [hadj2] at hstep
      exact hstep.symm
    have hLlim : Tendsto (fun k : ℕ =>
        inner ℂ (I.modN.J (smearOpN I k b 0 I.xi)) (L (smearOpN I k a 0 I.xi))) atTop
        (𝓝 (inner ℂ (I.modN.J (b I.xi)) (L (a I.xi)))) :=
      ((I.modN.J.continuous.tendsto _).comp (smearOpN_tendsto I b)).inner
        ((L.continuous.tendsto _).comp (smearOpN_tendsto I a))
    have hRlim : Tendsto (fun k : ℕ =>
        inner ℂ (I.modN.J (smearOpN I k b 0 I.xi)) (R (smearOpN I k a 0 I.xi))) atTop
        (𝓝 (inner ℂ (I.modN.J (b I.xi)) (R (a I.xi)))) :=
      ((I.modN.J.continuous.tendsto _).comp (smearOpN_tendsto I b)).inner
        ((R.continuous.tendsto _).comp (smearOpN_tendsto I a))
    exact tendsto_nhds_unique hLlim (hRlim.congr fun k => (hseq k).symm)
  ext x
  apply ext_inner_left ℂ
  intro y
  have hfix_a : ∀ a : H →L[ℂ] H, a ∈ I.N → inner ℂ y (L (a I.xi)) = inner ℂ y (R (a I.xi)) := by
    intro a ha
    have hJdense : Dense {v : H | ∃ b : H →L[ℂ] H, b ∈ I.N ∧ I.modN.J (b I.xi) = v} := by
      rw [dense_iff_closure_eq]
      ext v
      simp only [Set.mem_univ, iff_true]
      have hmem : I.modN.J v ∈ closure {h : H | ∃ b : H →L[ℂ] H, b ∈ I.N ∧ b I.xi = h} := by
        rw [I.cyclic_N.closure_eq]; trivial
      rw [mem_closure_iff_seq_limit] at hmem ⊢
      obtain ⟨seq, hseq, hlim⟩ := hmem
      refine ⟨fun k => I.modN.J (seq k), fun k => ?_, ?_⟩
      · rcases hseq k with ⟨b, hb, hbx⟩
        exact ⟨b, hb, by rw [hbx]⟩
      · have hcomp := (I.modN.J.continuous.tendsto _).comp hlim
        rw [I.modN.conjugation v] at hcomp
        exact hcomp
    refine hJdense.induction ?_
      (isClosed_eq (continuous_id.inner continuous_const)
        (continuous_id.inner continuous_const)) y
    rintro _ ⟨b, hb, rfl⟩
    exact hcore a b ha hb
  refine I.cyclic_N.induction ?_
    (isClosed_eq (continuous_const.inner L.continuous)
      (continuous_const.inner R.continuous)) x
  rintro _ ⟨a, ha, rfl⟩
  exact hfix_a a ha

private theorem hsmiVn_top_eq_jConj (I : HalfSidedModularInclusion H) (n : ℕ) (s : ℝ) :
    I.modN.jConjugate (hsmiVn I n ((s : ℂ) + (Real.pi : ℂ) * Complex.I)) =
      hsmiVn I n (s : ℂ) := by
  let L : H →L[ℂ] H := I.modN.jConjugate (hsmiVn I n ((s : ℂ) + (Real.pi : ℂ) * Complex.I))
  let R : H →L[ℂ] H := hsmiVn I n (s : ℂ)
  have hcore : ∀ (a b : H →L[ℂ] H), a ∈ I.N → b ∈ I.N →
      inner ℂ (I.modN.J (b I.xi)) (L (a I.xi)) = inner ℂ (I.modN.J (b I.xi)) (R (a I.xi)) := by
    intro a b ha hb
    have hseq (k : ℕ) :
        inner ℂ (I.modN.J (smearOpN I k b 0 I.xi)) (L (smearOpN I k a 0 I.xi)) =
          inner ℂ (I.modN.J (smearOpN I k b 0 I.xi)) (R (smearOpN I k a 0 I.xi)) := by
      have hconst := hsmiVn_liouville_const I n k s ha hb ((1 / 2 : ℂ) * Complex.I)
      have harg : (s : ℂ) + (2 * (Real.pi : ℂ)) * ((1 / 2 : ℂ) * Complex.I) =
          (s : ℂ) + (Real.pi : ℂ) * Complex.I := by ring
      have hsh_a := smearOpN_tomita_shift I k ha 0
      have hsh_b := smearOpN_tomita_shift I k hb 0
      simp only [map_zero, zero_sub] at hsh_a hsh_b
      have hneg : -((1 / 2 : ℂ) * Complex.I) = -(1 / 2 : ℂ) * Complex.I := by ring
      rw [hneg] at hsh_a hsh_b
      rw [harg, hneg, ← hsh_a, ← hsh_b, I.modN.conjugation] at hconst
      have ha_mem : smearOpN I k (star a) 0 ∈ I.modN.M := smearOpN_mem I k (star_mem ha) 0
      have hb_mem : smearOpN I k (star b) 0 ∈ I.modN.M := smearOpN_mem I k (star_mem hb) 0
      have hstar_a : star (smearOpN I k (star a) 0) = smearOpN I k a 0 := by
        rw [smearOpN_star, star_star, map_zero]
      have hstar_b : star (smearOpN I k (star b) 0) = smearOpN I k b 0 := by
        rw [smearOpN_star, star_star, map_zero]
      have hherm := hsmiVn_top_isModularHermitian I n s _ _ ha_mem hb_mem
      rw [hstar_a, hstar_b] at hherm
      have hflip : inner ℂ (smearOpN I k (star b) 0 I.xi)
          (hsmiVn I n ((s : ℂ) + (Real.pi : ℂ) * Complex.I)
            (I.modN.J (smearOpN I k (star a) 0 I.xi))) =
          inner ℂ (L (smearOpN I k (star a) 0 I.xi))
            (I.modN.J (smearOpN I k (star b) 0 I.xi)) := by
        have h := antiunitary_inner I.modN.J
          (hsmiVn I n ((s : ℂ) + (Real.pi : ℂ) * Complex.I)
            (I.modN.J (smearOpN I k (star a) 0 I.xi)))
          (smearOpN I k (star b) 0 I.xi)
        rw [Complex.star_def, inner_conj_symm] at h
        exact h.symm
      rw [hflip] at hconst
      exact hherm.trans hconst
    have hLlim : Tendsto (fun k : ℕ =>
        inner ℂ (I.modN.J (smearOpN I k b 0 I.xi)) (L (smearOpN I k a 0 I.xi))) atTop
        (𝓝 (inner ℂ (I.modN.J (b I.xi)) (L (a I.xi)))) :=
      ((I.modN.J.continuous.tendsto _).comp (smearOpN_tendsto I b)).inner
        ((L.continuous.tendsto _).comp (smearOpN_tendsto I a))
    have hRlim : Tendsto (fun k : ℕ =>
        inner ℂ (I.modN.J (smearOpN I k b 0 I.xi)) (R (smearOpN I k a 0 I.xi))) atTop
        (𝓝 (inner ℂ (I.modN.J (b I.xi)) (R (a I.xi)))) :=
      ((I.modN.J.continuous.tendsto _).comp (smearOpN_tendsto I b)).inner
        ((R.continuous.tendsto _).comp (smearOpN_tendsto I a))
    exact tendsto_nhds_unique hLlim (hRlim.congr fun k => (hseq k).symm)
  ext x
  apply ext_inner_left ℂ
  intro y
  have hfix_a : ∀ a : H →L[ℂ] H, a ∈ I.N → inner ℂ y (L (a I.xi)) = inner ℂ y (R (a I.xi)) := by
    intro a ha
    have hJdense : Dense {v : H | ∃ b : H →L[ℂ] H, b ∈ I.N ∧ I.modN.J (b I.xi) = v} := by
      rw [dense_iff_closure_eq]
      ext v
      simp only [Set.mem_univ, iff_true]
      have hmem : I.modN.J v ∈ closure {h : H | ∃ b : H →L[ℂ] H, b ∈ I.N ∧ b I.xi = h} := by
        rw [I.cyclic_N.closure_eq]; trivial
      rw [mem_closure_iff_seq_limit] at hmem ⊢
      obtain ⟨seq, hseq, hlim⟩ := hmem
      refine ⟨fun k => I.modN.J (seq k), fun k => ?_, ?_⟩
      · rcases hseq k with ⟨b, hb, hbx⟩
        exact ⟨b, hb, by rw [hbx]⟩
      · have hcomp := (I.modN.J.continuous.tendsto _).comp hlim
        rw [I.modN.conjugation v] at hcomp
        exact hcomp
    refine hJdense.induction ?_
      (isClosed_eq (continuous_id.inner continuous_const)
        (continuous_id.inner continuous_const)) y
    rintro _ ⟨b, hb, rfl⟩
    exact hcore a b ha hb
  refine I.cyclic_N.induction ?_
    (isClosed_eq (continuous_const.inner L.continuous)
      (continuous_const.inner R.continuous)) x
  rintro _ ⟨a, ha, rfl⟩
  exact hfix_a a ha

private theorem hsmiV_shift_real (I : HalfSidedModularInclusion H) {s u : ℝ}
    (hs : s ≠ 0) (hsu : s + u ≠ 0) :
    hsmiV I ((s + u : ℝ) : ℂ) =
      I.modN.D.unitary (-u / (2 * Real.pi)) * hsmiV I (s : ℂ) *
        I.modN.D.unitary (u / (2 * Real.pi)) := by
  ext x
  apply ext_inner_left ℂ
  intro y
  have hL := hsmiVn_tendsto_real I y x hsu
  have hR := hsmiVn_tendsto_real I (I.modN.D.unitary (u / (2 * Real.pi)) y)
    (I.modN.D.unitary (u / (2 * Real.pi)) x) hs
  have hmatch (n : ℕ) :
      inner ℂ y (hsmiVn I n ((s + u : ℝ) : ℂ) x) =
        inner ℂ (I.modN.D.unitary (u / (2 * Real.pi)) y)
          (hsmiVn I n (s : ℂ) (I.modN.D.unitary (u / (2 * Real.pi)) x)) := by
    rw [hsmiVn_shift_real I n s u]
    change inner ℂ y (I.modN.D.unitary (-u / (2 * Real.pi))
      (hsmiVn I n (s : ℂ) (I.modN.D.unitary (u / (2 * Real.pi)) x))) = _
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      I.modN.D.unitary_star, show -(-u / (2 * Real.pi)) = u / (2 * Real.pi) by ring]
  have heq := tendsto_nhds_unique hL (hR.congr fun n => (hmatch n).symm)
  rw [heq]
  change _ = inner ℂ y (I.modN.D.unitary (-u / (2 * Real.pi))
    (hsmiV I (s : ℂ) (I.modN.D.unitary (u / (2 * Real.pi)) x)))
  rw [← ContinuousLinearMap.adjoint_inner_left (I.modN.D.unitary (-u / (2 * Real.pi))),
    ← ContinuousLinearMap.star_eq_adjoint, I.modN.D.unitary_star,
    show -(-u / (2 * Real.pi)) = u / (2 * Real.pi) by ring]

private theorem hsmiV_top_eq_jConj (I : HalfSidedModularInclusion H) {s : ℝ} (hs : s ≠ 0) :
    I.modN.jConjugate (hsmiV I ((s : ℂ) + (Real.pi : ℂ) * Complex.I)) = hsmiV I (s : ℂ) := by
  ext x
  apply ext_inner_left ℂ
  intro y
  have hL : Tendsto (fun n : ℕ =>
      inner ℂ y (I.modN.jConjugate (hsmiVn I n ((s : ℂ) + (Real.pi : ℂ) * Complex.I)) x))
      atTop
      (𝓝 (inner ℂ y (I.modN.jConjugate (hsmiV I ((s : ℂ) + (Real.pi : ℂ) * Complex.I)) x))) := by
    have hflip (T : H →L[ℂ] H) :
        inner ℂ y (I.modN.jConjugate T x) =
          starRingEnd ℂ (inner ℂ (I.modN.J y) (T (I.modN.J x))) := by
      have h := antiunitary_inner I.modN.J (I.modN.J y) (T (I.modN.J x))
      rw [I.modN.conjugation y, Complex.star_def] at h
      exact h
    simp_rw [hflip]
    exact (Complex.continuous_conj.tendsto _).comp
      (hsmiVn_tendsto_top I (I.modN.J y) (I.modN.J x) s)
  have hR := hsmiVn_tendsto_real I y x hs
  exact tendsto_nhds_unique hL (hR.congr fun n => by rw [hsmiVn_top_eq_jConj I n s])

private def hsmiV0 (I : HalfSidedModularInclusion H) : H →L[ℂ] H :=
  I.modN.jConjugate (hsmiV I ((Real.pi : ℂ) * Complex.I))

private theorem hsmiV0_unitary (I : HalfSidedModularInclusion H) :
    star (hsmiV0 I) * hsmiV0 I = 1 ∧ hsmiV0 I * star (hsmiV0 I) = 1 := by
  let t2 : ℝ := Real.log 2 / (2 * Real.pi)
  have hVpi : hsmiV I ((Real.pi : ℂ) * Complex.I) =
      I.modN.D.unitary (-t2) * I.modM.D.unitary t2 := by
    have h0 : (Real.pi : ℂ) * Complex.I = ((0 : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I := by simp
    unfold hsmiV
    rw [h0, psiInv_top, Real.exp_zero]
    have h11 : (1 : ℝ) + 1 = 2 := by norm_num
    rw [h11, hsmiW_real]
  have hstar_j : star (hsmiV0 I) = I.modN.jConjugate (star (hsmiV I ((Real.pi : ℂ) * Complex.I))) :=
    (antiunitaryConj_star (standardJInvolution I.modN) _).symm
  have hmul_j (A B : H →L[ℂ] H) :
      I.modN.jConjugate A * I.modN.jConjugate B = I.modN.jConjugate (A * B) :=
    (antiunitaryConj_mul (standardJInvolution I.modN) A B).symm
  have hone_j : I.modN.jConjugate (1 : H →L[ℂ] H) = 1 := by
    ext x; simp [StandardModularData.jConjugate_apply, I.modN.conjugation x]
  have huL : star (hsmiV I ((Real.pi : ℂ) * Complex.I)) *
      hsmiV I ((Real.pi : ℂ) * Complex.I) = 1 := by
    rw [hVpi, star_mul, I.modN.D.unitary_star, I.modM.D.unitary_star, neg_neg]
    calc
      I.modM.D.unitary (-t2) * I.modN.D.unitary t2 *
          (I.modN.D.unitary (-t2) * I.modM.D.unitary t2) =
        I.modM.D.unitary (-t2) * (I.modN.D.unitary t2 * I.modN.D.unitary (-t2)) *
          I.modM.D.unitary t2 := by simp only [mul_assoc]
      _ = 1 := by rw [I.modN.D.unitary_mul_neg, mul_one, I.modM.D.unitary_neg_mul]
  have huR : hsmiV I ((Real.pi : ℂ) * Complex.I) *
      star (hsmiV I ((Real.pi : ℂ) * Complex.I)) = 1 := by
    rw [hVpi, star_mul, I.modN.D.unitary_star, I.modM.D.unitary_star, neg_neg]
    calc
      I.modN.D.unitary (-t2) * I.modM.D.unitary t2 *
          (I.modM.D.unitary (-t2) * I.modN.D.unitary t2) =
        I.modN.D.unitary (-t2) * (I.modM.D.unitary t2 * I.modM.D.unitary (-t2)) *
          I.modN.D.unitary t2 := by simp only [mul_assoc]
      _ = 1 := by rw [I.modM.D.unitary_mul_neg, mul_one, I.modN.D.unitary_neg_mul]
  constructor
  · rw [hstar_j, hsmiV0, hmul_j, huL, hone_j]
  · rw [hstar_j, hsmiV0, hmul_j, huR, hone_j]

private theorem hsmiV0_xi (I : HalfSidedModularInclusion H) :
    hsmiV0 I I.xi = I.xi := by
  unfold hsmiV0
  rw [I.modN.jConjugate_apply]
  change I.modN.J (hsmiV I ((Real.pi : ℂ) * Complex.I) (I.modN.J I.modN.xi)) = I.modN.xi
  rw [I.modN.J_fixes_xi]
  have hpi_ne : (Real.pi : ℂ) * Complex.I ≠ 0 := by
    intro h; have him := congrArg Complex.im h; simp at him
  have hv := hsmiV_xi I (z := (Real.pi : ℂ) * Complex.I) (by simp [Real.pi_pos.le])
    (by simp) hpi_ne
  change I.modN.J (hsmiV I ((Real.pi : ℂ) * Complex.I) I.xi) = I.modN.xi
  rw [hv]
  exact I.modN.J_fixes_xi

private theorem hsmiV_eq_V0 (I : HalfSidedModularInclusion H) {x : ℝ} (hx : x ≠ 0) :
    hsmiV I (x : ℂ) =
      I.modN.D.unitary (-x / (2 * Real.pi)) * hsmiV0 I *
        I.modN.D.unitary (x / (2 * Real.pi)) := by
  let Vref : H →L[ℂ] H :=
    I.modN.D.unitary (-1 / (2 * Real.pi)) * hsmiV I ((-1 : ℝ) : ℂ) *
      I.modN.D.unitary (1 / (2 * Real.pi))
  have hshift (r : ℝ) (hr : r ≠ 0) :
      hsmiV I (r : ℂ) =
        I.modN.D.unitary (-r / (2 * Real.pi)) * Vref * I.modN.D.unitary (r / (2 * Real.pi)) := by
    have hsum : -1 + (r + 1) = r := by ring
    have h := hsmiV_shift_real I (s := -1) (u := r + 1) (by norm_num) (by rwa [hsum])
    rw [hsum] at h
    rw [h]
    dsimp [Vref]
    have hL : I.modN.D.unitary (-r / (2 * Real.pi)) * I.modN.D.unitary (-1 / (2 * Real.pi)) =
        I.modN.D.unitary (-(r + 1) / (2 * Real.pi)) := by
      rw [← I.modN.D.unitary_add]; congr 1; ring
    have hR : I.modN.D.unitary (1 / (2 * Real.pi)) * I.modN.D.unitary (r / (2 * Real.pi)) =
        I.modN.D.unitary ((r + 1) / (2 * Real.pi)) := by
      rw [← I.modN.D.unitary_add]; congr 1; ring
    calc
      I.modN.D.unitary (-(r + 1) / (2 * Real.pi)) * hsmiV I ((-1 : ℝ) : ℂ) *
          I.modN.D.unitary ((r + 1) / (2 * Real.pi)) =
        (I.modN.D.unitary (-r / (2 * Real.pi)) * I.modN.D.unitary (-1 / (2 * Real.pi))) *
          hsmiV I ((-1 : ℝ) : ℂ) *
          (I.modN.D.unitary (1 / (2 * Real.pi)) * I.modN.D.unitary (r / (2 * Real.pi))) := by
        rw [hL, hR]
      _ = _ := by simp only [mul_assoc]
  have hVref_eq : Vref = hsmiV0 I := by
    ext v
    apply ext_inner_left ℂ
    intro y
    let seq : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
    have hseq_ne (k : ℕ) : seq k ≠ 0 := by dsimp [seq]; positivity
    have hseq_0 : Tendsto seq atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim1 : Tendsto (fun k : ℕ => inner ℂ y (hsmiV I (seq k : ℂ) v)) atTop
        (𝓝 (inner ℂ y (Vref v))) := by
      have hrewrite (k : ℕ) :
          inner ℂ y (hsmiV I (seq k : ℂ) v) =
            inner ℂ (I.modN.D.unitary (seq k / (2 * Real.pi)) y)
              (Vref (I.modN.D.unitary (seq k / (2 * Real.pi)) v)) := by
        rw [hshift (seq k) (hseq_ne k)]
        change inner ℂ y (I.modN.D.unitary (-seq k / (2 * Real.pi))
          (Vref (I.modN.D.unitary (seq k / (2 * Real.pi)) v))) = _
        rw [← ContinuousLinearMap.adjoint_inner_left
            (I.modN.D.unitary (-seq k / (2 * Real.pi))),
          ← ContinuousLinearMap.star_eq_adjoint, I.modN.D.unitary_star,
          show -(-seq k / (2 * Real.pi)) = seq k / (2 * Real.pi) by ring]
      simp_rw [hrewrite]
      have hdiv0 : Tendsto (fun k : ℕ => seq k / (2 * Real.pi)) atTop (𝓝 0) := by
        simpa using hseq_0.div_const (2 * Real.pi)
      have hy0 : Tendsto (fun k : ℕ => I.modN.D.unitary (seq k / (2 * Real.pi)) y) atTop (𝓝 y) := by
        simpa only [Function.comp_def, RealSpectralCalculus.unitary_zero,
          _root_.one_apply_eq_self] using
          ((I.modN.D.continuous_unitary_apply y).tendsto 0).comp hdiv0
      have hv0 : Tendsto (fun k : ℕ => I.modN.D.unitary (seq k / (2 * Real.pi)) v) atTop (𝓝 v) := by
        simpa only [Function.comp_def, RealSpectralCalculus.unitary_zero,
          _root_.one_apply_eq_self] using
          ((I.modN.D.continuous_unitary_apply v).tendsto 0).comp hdiv0
      exact hy0.inner ((Vref.continuous.tendsto v).comp hv0)
    have hlim2 : Tendsto (fun k : ℕ => inner ℂ y (hsmiV I (seq k : ℂ) v)) atTop
        (𝓝 (inner ℂ y (hsmiV0 I v))) := by
      have hflip (T : H →L[ℂ] H) :
          inner ℂ y (I.modN.jConjugate T v) =
            starRingEnd ℂ (inner ℂ (I.modN.J y) (T (I.modN.J v))) := by
        have h := antiunitary_inner I.modN.J (I.modN.J y) (T (I.modN.J v))
        rw [I.modN.conjugation y, Complex.star_def] at h
        exact h
      have hrew (k : ℕ) :
          inner ℂ y (hsmiV I (seq k : ℂ) v) =
            starRingEnd ℂ (inner ℂ (I.modN.J y)
              (hsmiV I ((seq k : ℂ) + (Real.pi : ℂ) * Complex.I) (I.modN.J v))) := by
        rw [← hsmiV_top_eq_jConj I (hseq_ne k), hflip]
      simp_rw [hrew]
      unfold hsmiV0
      rw [hflip]
      refine (Complex.continuous_conj.tendsto _).comp ?_
      have hmem : (Real.pi : ℂ) * Complex.I ∈ ({w : ℂ | 0 ≤ w.im ∧ w.im ≤ Real.pi} \ {0}) :=
        ⟨⟨by simp [Real.pi_pos.le], by simp⟩, fun h0 => by
          have him := congrArg Complex.im h0; simp at him⟩
      have hw : Tendsto (fun k : ℕ => (seq k : ℂ) + (Real.pi : ℂ) * Complex.I) atTop
          (𝓝 ((Real.pi : ℂ) * Complex.I)) := by
        have h1 : Tendsto (fun k : ℕ => (seq k : ℂ)) atTop (𝓝 0) := by
          simpa only [Function.comp_def, Complex.ofReal_zero] using
            (Complex.continuous_ofReal.tendsto 0).comp hseq_0
        simpa only [zero_add] using h1.add tendsto_const_nhds
      refine ((hsmiV_continuousOn I (I.modN.J y) (I.modN.J v) _ hmem).tendsto).comp ?_
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hw
        (Eventually.of_forall fun k => ?_)
      have hk_im : ((seq k : ℂ) + (Real.pi : ℂ) * Complex.I).im = Real.pi := by
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
      exact ⟨⟨by rw [hk_im]; exact Real.pi_pos.le, by rw [hk_im]⟩, fun h0 => by
        have him := congrArg Complex.im h0
        rw [hk_im, Complex.zero_im] at him
        linarith [Real.pi_pos]⟩
    exact tendsto_nhds_unique hlim1 hlim2
  rw [← hVref_eq]
  exact hshift x hx

private def hsmiU_clm (I : HalfSidedModularInclusion H) (s : ℝ) : H →L[ℂ] H :=
  if 0 < s then
    I.modN.D.unitary (-Real.log s / (2 * Real.pi)) * hsmiV0 I *
      I.modN.D.unitary (Real.log s / (2 * Real.pi))
  else if s < 0 then
    I.modN.jConjugate
      (I.modN.D.unitary (-Real.log (-s) / (2 * Real.pi)) * hsmiV0 I *
        I.modN.D.unitary (Real.log (-s) / (2 * Real.pi)))
  else 1

private theorem hsmiU_clm_zero (I : HalfSidedModularInclusion H) : hsmiU_clm I 0 = 1 := by
  simp [hsmiU_clm]

private theorem hsmiU_clm_pos (I : HalfSidedModularInclusion H) {s : ℝ} (hs : 0 < s) :
    hsmiU_clm I s =
      I.modN.D.unitary (-Real.log s / (2 * Real.pi)) * hsmiV0 I *
        I.modN.D.unitary (Real.log s / (2 * Real.pi)) := by
  simp [hsmiU_clm, hs]

private theorem hsmiU_clm_one (I : HalfSidedModularInclusion H) : hsmiU_clm I 1 = hsmiV0 I := by
  rw [hsmiU_clm_pos I one_pos]
  simp [Real.log_one, RealSpectralCalculus.unitary_zero]

private theorem hsmiU_clm_pos_eq_V (I : HalfSidedModularInclusion H) {s : ℝ}
    (hs : 0 < s) (hs1 : s ≠ 1) :
    hsmiU_clm I s = hsmiV I ((Real.log s : ℝ) : ℂ) := by
  rw [hsmiU_clm_pos I hs]
  have hlog : Real.log s ≠ 0 := fun h =>
    hs1 (by rw [← Real.exp_log hs, h, Real.exp_zero])
  exact (hsmiV_eq_V0 I hlog).symm

private theorem hsmiU_clm_jConj (I : HalfSidedModularInclusion H) (s : ℝ) :
    I.modN.jConjugate (hsmiU_clm I s) = hsmiU_clm I (-s) := by
  rcases lt_trichotomy s 0 with hneg | rfl | hpos
  · have hpos' : 0 < -s := neg_pos.mpr hneg
    have hnot : ¬(0 < s) := not_lt.mpr hneg.le
    simp only [hsmiU_clm, hnot, hneg, hpos', ↓reduceIte, I.modN.jConjugate_involutive]
  · simp only [neg_zero, hsmiU_clm_zero]
    ext x; simp [StandardModularData.jConjugate_apply, I.modN.conjugation x]
  · have hneg' : -s < 0 := neg_lt_zero.mpr hpos
    have hnot : ¬(0 < -s) := not_lt.mpr hneg'.le
    simp only [hsmiU_clm, hpos, hnot, hneg', ↓reduceIte, neg_neg]

private theorem hsmiU_clm_unitary (I : HalfSidedModularInclusion H) (s : ℝ) :
    star (hsmiU_clm I s) * hsmiU_clm I s = 1 ∧ hsmiU_clm I s * star (hsmiU_clm I s) = 1 := by
  have hpos_unit (r : ℝ) (hr : 0 < r) :
      star (hsmiU_clm I r) * hsmiU_clm I r = 1 ∧ hsmiU_clm I r * star (hsmiU_clm I r) = 1 := by
    rw [hsmiU_clm_pos I hr]
    set t : ℝ := Real.log r / (2 * Real.pi)
    have hneg_t : -Real.log r / (2 * Real.pi) = -t := by dsimp [t]; ring
    rw [hneg_t]
    obtain ⟨hL, hR⟩ := hsmiV0_unitary I
    constructor
    · rw [star_mul, star_mul, I.modN.D.unitary_star, I.modN.D.unitary_star, neg_neg]
      calc
        I.modN.D.unitary (-t) * (star (hsmiV0 I) * I.modN.D.unitary t) *
            (I.modN.D.unitary (-t) * hsmiV0 I * I.modN.D.unitary t) =
          I.modN.D.unitary (-t) * star (hsmiV0 I) *
            (I.modN.D.unitary t * I.modN.D.unitary (-t)) * hsmiV0 I * I.modN.D.unitary t := by
          simp only [mul_assoc]
        _ = I.modN.D.unitary (-t) * (star (hsmiV0 I) * hsmiV0 I) * I.modN.D.unitary t := by
          rw [I.modN.D.unitary_mul_neg, mul_one]; simp only [mul_assoc]
        _ = 1 := by rw [hL, mul_one, I.modN.D.unitary_neg_mul]
    · rw [star_mul, star_mul, I.modN.D.unitary_star, I.modN.D.unitary_star, neg_neg]
      calc
        I.modN.D.unitary (-t) * hsmiV0 I * I.modN.D.unitary t *
            (I.modN.D.unitary (-t) * (star (hsmiV0 I) * I.modN.D.unitary t)) =
          I.modN.D.unitary (-t) * hsmiV0 I *
            (I.modN.D.unitary t * I.modN.D.unitary (-t)) * star (hsmiV0 I) *
            I.modN.D.unitary t := by simp only [mul_assoc]
        _ = I.modN.D.unitary (-t) * (hsmiV0 I * star (hsmiV0 I)) * I.modN.D.unitary t := by
          rw [I.modN.D.unitary_mul_neg, mul_one]; simp only [mul_assoc]
        _ = 1 := by rw [hR, mul_one, I.modN.D.unitary_neg_mul]
  rcases lt_trichotomy s 0 with hneg | rfl | hpos
  · have hpos' : 0 < -s := neg_pos.mpr hneg
    obtain ⟨hL, hR⟩ := hpos_unit (-s) hpos'
    have hjs : hsmiU_clm I s = I.modN.jConjugate (hsmiU_clm I (-s)) := by
      rw [hsmiU_clm_jConj, neg_neg]
    have hstar_j : star (hsmiU_clm I s) = I.modN.jConjugate (star (hsmiU_clm I (-s))) := by
      rw [hjs]; exact (antiunitaryConj_star (standardJInvolution I.modN) _).symm
    have hmul_j (A B : H →L[ℂ] H) :
        I.modN.jConjugate A * I.modN.jConjugate B = I.modN.jConjugate (A * B) :=
      (antiunitaryConj_mul (standardJInvolution I.modN) A B).symm
    have hone_j : I.modN.jConjugate (1 : H →L[ℂ] H) = 1 := by
      ext x; simp [StandardModularData.jConjugate_apply, I.modN.conjugation x]
    constructor
    · rw [hstar_j, hjs, hmul_j, hL, hone_j]
    · rw [hstar_j, hjs, hmul_j, hR, hone_j]
  · simp [hsmiU_clm_zero]
  · exact hpos_unit s hpos

private theorem hsmiU_clm_xi (I : HalfSidedModularInclusion H) (s : ℝ) :
    hsmiU_clm I s I.xi = I.xi := by
  have hpos_xi (r : ℝ) (hr : 0 < r) : hsmiU_clm I r I.xi = I.xi := by
    rw [hsmiU_clm_pos I hr]
    change I.modN.D.unitary (-Real.log r / (2 * Real.pi))
      (hsmiV0 I (I.modN.D.unitary (Real.log r / (2 * Real.pi)) I.modN.xi)) = I.modN.xi
    rw [I.modN.fixes_xi]
    change I.modN.D.unitary (-Real.log r / (2 * Real.pi)) (hsmiV0 I I.xi) = I.modN.xi
    rw [hsmiV0_xi]
    exact I.modN.fixes_xi _
  rcases lt_trichotomy s 0 with hneg | rfl | hpos
  · have hjs : hsmiU_clm I s = I.modN.jConjugate (hsmiU_clm I (-s)) := by
      rw [hsmiU_clm_jConj, neg_neg]
    rw [hjs]
    change I.modN.J (hsmiU_clm I (-s) (I.modN.J I.modN.xi)) = I.modN.xi
    rw [I.modN.J_fixes_xi]
    change I.modN.J (hsmiU_clm I (-s) I.xi) = I.modN.xi
    rw [hpos_xi (-s) (neg_pos.mpr hneg)]
    exact I.modN.J_fixes_xi
  · simp [hsmiU_clm_zero]
  · exact hpos_xi s hpos

private theorem hsmiU_clm_dilate_N (I : HalfSidedModularInclusion H) (t s : ℝ) :
    I.modN.D.unitary t * hsmiU_clm I s * I.modN.D.unitary (-t) =
      hsmiU_clm I (Real.exp (-2 * Real.pi * t) * s) := by
  have hpos_dil (r : ℝ) (hr : 0 < r) :
      I.modN.D.unitary t * hsmiU_clm I r * I.modN.D.unitary (-t) =
        hsmiU_clm I (Real.exp (-2 * Real.pi * t) * r) := by
    have hprod : 0 < Real.exp (-2 * Real.pi * t) * r := mul_pos (Real.exp_pos _) hr
    rw [hsmiU_clm_pos I hr, hsmiU_clm_pos I hprod, Real.log_mul (Real.exp_pos _).ne' hr.ne',
      Real.log_exp]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hL : I.modN.D.unitary t * I.modN.D.unitary (-Real.log r / (2 * Real.pi)) =
        I.modN.D.unitary (-(-2 * Real.pi * t + Real.log r) / (2 * Real.pi)) := by
      rw [← I.modN.D.unitary_add]; congr 1; field_simp [hpi]; ring
    have hR : I.modN.D.unitary (Real.log r / (2 * Real.pi)) * I.modN.D.unitary (-t) =
        I.modN.D.unitary ((-2 * Real.pi * t + Real.log r) / (2 * Real.pi)) := by
      rw [← I.modN.D.unitary_add]; congr 1; field_simp [hpi]; ring
    calc
      I.modN.D.unitary t * (I.modN.D.unitary (-Real.log r / (2 * Real.pi)) * hsmiV0 I *
          I.modN.D.unitary (Real.log r / (2 * Real.pi))) * I.modN.D.unitary (-t) =
        (I.modN.D.unitary t * I.modN.D.unitary (-Real.log r / (2 * Real.pi))) * hsmiV0 I *
          (I.modN.D.unitary (Real.log r / (2 * Real.pi)) * I.modN.D.unitary (-t)) := by
        simp only [mul_assoc]
      _ = _ := by rw [hL, hR]
  rcases lt_trichotomy s 0 with hneg | rfl | hpos
  · have hpos' : 0 < -s := neg_pos.mpr hneg
    have h := congrArg I.modN.jConjugate (hpos_dil (-s) hpos')
    have hJ_unit (r : ℝ) : I.modN.jConjugate (I.modN.D.unitary r) = I.modN.D.unitary r := by
      ext x
      rw [I.modN.jConjugate_apply, standardModularData_J_comm_unitary' I.modN r,
        I.modN.conjugation x]
    have hmul_j (A B : H →L[ℂ] H) :
        I.modN.jConjugate (A * B) = I.modN.jConjugate A * I.modN.jConjugate B :=
      antiunitaryConj_mul (standardJInvolution I.modN) A B
    rw [hmul_j, hmul_j, hJ_unit, hJ_unit, hsmiU_clm_jConj, hsmiU_clm_jConj, neg_neg,
      mul_neg, neg_neg] at h
    exact h
  · simp [hsmiU_clm_zero, I.modN.D.unitary_mul_neg]
  · exact hpos_dil s hpos

private theorem hsmiU_clm_two (I : HalfSidedModularInclusion H) (x : H) :
    hsmiU_clm I 2 x = I.modN.J (I.modM.J x) := by
  rw [hsmiU_clm_pos_eq_V I two_pos (by norm_num)]
  unfold hsmiV
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [psiInv_pos_real (by linarith [Real.one_lt_exp_iff.mpr hlog2]), Real.exp_log two_pos]
  have h1 : (2 : ℝ) - 1 = 1 := by norm_num
  rw [h1, Real.log_one, zero_div]
  simpa only [Complex.ofReal_zero, hsmiW_zero, _root_.one_apply_eq_self] using
    hsmiW_lower I 0 x

private theorem hsmiU_clm_cocycle (I : HalfSidedModularInclusion H) (t : ℝ) :
    hsmiU_clm I (1 - Real.exp (2 * Real.pi * t)) =
      I.modN.D.unitary (-t) * I.modM.D.unitary t := by
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · have hexp_lt : Real.exp (2 * Real.pi * t) < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (by positivity) hneg)
    have hs_pos : 0 < 1 - Real.exp (2 * Real.pi * t) := by linarith
    have hs_ne1 : 1 - Real.exp (2 * Real.pi * t) ≠ 1 := by linarith [Real.exp_pos (2 * Real.pi * t)]
    have hlog_neg : Real.log (1 - Real.exp (2 * Real.pi * t)) < 0 :=
      Real.log_neg hs_pos (by linarith [Real.exp_pos (2 * Real.pi * t)])
    rw [hsmiU_clm_pos_eq_V I hs_pos hs_ne1]
    unfold hsmiV
    rw [psiInv_neg_real (by linarith [Real.exp_lt_one_iff.mpr hlog_neg]), Real.exp_log hs_pos,
      show 1 - (1 - Real.exp (2 * Real.pi * t)) = Real.exp (2 * Real.pi * t) by ring,
      Real.log_exp]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hdiv : 2 * Real.pi * t / (2 * Real.pi) = t := by field_simp [hpi]
    rw [hdiv, hsmiW_real]
  · simp [hsmiU_clm_zero, RealSpectralCalculus.unitary_zero]
  · have hexp_gt : 1 < Real.exp (2 * Real.pi * t) :=
      Real.one_lt_exp_iff.mpr (mul_pos (by positivity) hpos)
    set s : ℝ := Real.exp (2 * Real.pi * t) - 1
    have hs_pos : 0 < s := by dsimp [s]; linarith
    have hneg_s : 1 - Real.exp (2 * Real.pi * t) = -s := by dsimp [s]; ring
    rw [hneg_s, ← hsmiU_clm_jConj]
    by_cases hs1 : s = 1
    · rw [hs1, hsmiU_clm_one]
      unfold hsmiV0
      rw [I.modN.jConjugate_involutive]
      have h0 : (Real.pi : ℂ) * Complex.I = ((0 : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I := by simp
      unfold hsmiV
      rw [h0, psiInv_top, Real.exp_zero]
      have hexp2 : Real.exp (2 * Real.pi * t) = 2 := by
        have : Real.exp (2 * Real.pi * t) - 1 = 1 := hs1
        linarith
      have ht_eq : Real.log (1 + 1) / (2 * Real.pi) = t := by
        have hnum : Real.log (1 + 1) = 2 * Real.pi * t := by
          calc
            Real.log (1 + 1) = Real.log 2 := by norm_num
            _ = Real.log (Real.exp (2 * Real.pi * t)) := congrArg Real.log hexp2.symm
            _ = 2 * Real.pi * t := Real.log_exp _
        rw [hnum]
        exact mul_div_cancel_left₀ t (by positivity)
      rw [ht_eq, hsmiW_real]
    · have hlog_ne : Real.log s ≠ 0 := fun h =>
        hs1 (by rw [← Real.exp_log hs_pos, h, Real.exp_zero])
      rw [hsmiU_clm_pos_eq_V I hs_pos hs1, ← hsmiV_top_eq_jConj I hlog_ne,
        I.modN.jConjugate_involutive]
      unfold hsmiV
      rw [psiInv_top, Real.exp_log hs_pos,
        show 1 + s = Real.exp (2 * Real.pi * t) by dsimp [s]; ring, Real.log_exp]
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hdiv : 2 * Real.pi * t / (2 * Real.pi) = t := by field_simp [hpi]
      rw [hdiv, hsmiW_real]

private theorem hsmiU_clm_intertwine (I : HalfSidedModularInclusion H) (t : ℝ) :
    I.modN.D.unitary t * hsmiU_clm I 1 = hsmiU_clm I 1 * I.modM.D.unitary t := by
  have hlim_one : ∀ (c : ℝ) (x : H),
      Tendsto (fun k : ℕ => hsmiU_clm I (1 - Real.exp (2 * Real.pi * (-(k : ℝ) - c))) x)
        atTop (𝓝 (hsmiU_clm I 1 x)) := by
    intro c x
    have hexp0 : Tendsto (fun k : ℕ => Real.exp (2 * Real.pi * (-(k : ℝ) - c))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => 2 * Real.pi * (-(k : ℝ) - c)) atTop atBot := by
        have h2 : Tendsto (fun k : ℕ => -(k : ℝ) - c) atTop atBot :=
          (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).atBot_add tendsto_const_nhds
        exact h2.const_mul_atBot (by positivity)
      exact Real.tendsto_exp_atBot.comp h1
    have harg1 : Tendsto (fun k : ℕ => 1 - Real.exp (2 * Real.pi * (-(k : ℝ) - c)))
        atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hexp0
    have hlog0 : Tendsto (fun k : ℕ =>
        Real.log (1 - Real.exp (2 * Real.pi * (-(k : ℝ) - c))) / (2 * Real.pi)) atTop (𝓝 0) := by
      have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp harg1
      rw [Real.log_one] at hlog
      simpa only [Function.comp_def, zero_div] using hlog.div_const (2 * Real.pi)
    have hneg_log0 : Tendsto (fun k : ℕ =>
        -Real.log (1 - Real.exp (2 * Real.pi * (-(k : ℝ) - c))) / (2 * Real.pi)) atTop (𝓝 0) := by
      simpa only [neg_div, neg_zero] using hlog0.neg
    have hev_pos : ∀ᶠ k : ℕ in atTop, 0 < 1 - Real.exp (2 * Real.pi * (-(k : ℝ) - c)) :=
      harg1.eventually (Ioi_mem_nhds zero_lt_one)
    have hstep1 : Tendsto (fun k : ℕ =>
        I.modN.D.unitary (Real.log (1 - Real.exp (2 * Real.pi * (-(k : ℝ) - c))) /
          (2 * Real.pi)) x) atTop (𝓝 x) := by
      simpa only [Function.comp_def, RealSpectralCalculus.unitary_zero,
        _root_.one_apply_eq_self] using
        ((I.modN.D.continuous_unitary_apply x).tendsto 0).comp hlog0
    have hstep2 : Tendsto (fun k : ℕ =>
        hsmiV0 I (I.modN.D.unitary (Real.log (1 - Real.exp (2 * Real.pi * (-(k : ℝ) - c))) /
          (2 * Real.pi)) x)) atTop (𝓝 (hsmiV0 I x)) :=
      ((hsmiV0 I).continuous.tendsto x).comp hstep1
    have hstep3 : Tendsto (fun k : ℕ =>
        I.modN.D.unitary (-Real.log (1 - Real.exp (2 * Real.pi * (-(k : ℝ) - c))) /
          (2 * Real.pi)) (hsmiV0 I (I.modN.D.unitary
            (Real.log (1 - Real.exp (2 * Real.pi * (-(k : ℝ) - c))) / (2 * Real.pi)) x)))
        atTop (𝓝 (hsmiV0 I x)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have ha := (Metric.tendsto_atTop.mp hstep2) (ε / 2) (by positivity)
      have hb : Tendsto (fun k : ℕ =>
          I.modN.D.unitary (-Real.log (1 - Real.exp (2 * Real.pi * (-(k : ℝ) - c))) /
            (2 * Real.pi)) (hsmiV0 I x)) atTop (𝓝 (hsmiV0 I x)) := by
        simpa only [Function.comp_def, RealSpectralCalculus.unitary_zero,
          _root_.one_apply_eq_self] using
          ((I.modN.D.continuous_unitary_apply (hsmiV0 I x)).tendsto 0).comp hneg_log0
      obtain ⟨N1, hN1⟩ := ha
      obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.mp hb) (ε / 2) (by positivity)
      refine ⟨max N1 N2, fun k hk => ?_⟩
      rw [dist_eq_norm]
      set t_k := Real.log (1 - Real.exp (2 * Real.pi * (-(k : ℝ) - c))) / (2 * Real.pi)
      have hsplit : I.modN.D.unitary (-t_k) (hsmiV0 I (I.modN.D.unitary t_k x)) - hsmiV0 I x =
          I.modN.D.unitary (-t_k) (hsmiV0 I (I.modN.D.unitary t_k x) - hsmiV0 I x) +
            (I.modN.D.unitary (-t_k) (hsmiV0 I x) - hsmiV0 I x) := by
        rw [map_sub]; abel
      have hneg_eq : -Real.log (1 - Real.exp (2 * Real.pi * (-(k : ℝ) - c))) / (2 * Real.pi) =
          -t_k := by dsimp [t_k]; ring
      rw [hneg_eq, hsplit]
      refine (norm_add_le _ _).trans_lt ?_
      rw [I.modN.D.norm_unitary_apply]
      have h1 : ‖hsmiV0 I (I.modN.D.unitary t_k x) - hsmiV0 I x‖ < ε / 2 := by
        simpa [dist_eq_norm, t_k] using hN1 k (le_trans (le_max_left _ _) hk)
      have h2 : ‖I.modN.D.unitary (-t_k) (hsmiV0 I x) - hsmiV0 I x‖ < ε / 2 := by
        simpa [dist_eq_norm, t_k, hneg_eq] using hN2 k (le_trans (le_max_right _ _) hk)
      linarith
    rw [hsmiU_clm_one]
    refine hstep3.congr' (hev_pos.mono fun k hk => ?_)
    dsimp only
    rw [hsmiU_clm_pos I hk]; rfl
  have hconj : I.modN.D.unitary t * hsmiU_clm I 1 * I.modM.D.unitary (-t) = hsmiU_clm I 1 := by
    ext x
    have hL : Tendsto (fun k : ℕ =>
        (I.modN.D.unitary t * hsmiU_clm I (1 - Real.exp (2 * Real.pi * (-(k : ℝ) - 0))) *
          I.modM.D.unitary (-t)) x) atTop
        (𝓝 ((I.modN.D.unitary t * hsmiU_clm I 1 * I.modM.D.unitary (-t)) x)) :=
      ((I.modN.D.unitary t).continuous.tendsto _).comp (hlim_one 0 (I.modM.D.unitary (-t) x))
    have hR := hlim_one t x
    have hmatch (k : ℕ) :
        (I.modN.D.unitary t * hsmiU_clm I (1 - Real.exp (2 * Real.pi * (-(k : ℝ) - 0))) *
          I.modM.D.unitary (-t)) x =
        hsmiU_clm I (1 - Real.exp (2 * Real.pi * (-(k : ℝ) - t))) x := by
      rw [hsmiU_clm_cocycle, hsmiU_clm_cocycle]
      have h1 : I.modN.D.unitary t * (I.modN.D.unitary (-(-(k : ℝ) - 0)) *
            I.modM.D.unitary (-(k : ℝ) - 0)) * I.modM.D.unitary (-t) =
          I.modN.D.unitary (-(-(k : ℝ) - t)) * I.modM.D.unitary (-(k : ℝ) - t) := by
        calc
          _ = (I.modN.D.unitary t * I.modN.D.unitary (-(-(k : ℝ) - 0))) *
              (I.modM.D.unitary (-(k : ℝ) - 0) * I.modM.D.unitary (-t)) := by
            simp only [mul_assoc]
          _ = _ := by
            rw [← I.modN.D.unitary_add, ← I.modM.D.unitary_add]
            congr 2 <;> ring
      exact congrArg (fun T : H →L[ℂ] H => T x) h1
    exact tendsto_nhds_unique hL (hR.congr fun k => (hmatch k).symm)
  calc
    I.modN.D.unitary t * hsmiU_clm I 1 =
        (I.modN.D.unitary t * hsmiU_clm I 1 * I.modM.D.unitary (-t)) * I.modM.D.unitary t := by
      rw [mul_assoc, I.modM.D.unitary_neg_mul, mul_one]
    _ = hsmiU_clm I 1 * I.modM.D.unitary t := by rw [hconj]

private theorem hsmiU_clm_add (I : HalfSidedModularInclusion H) (s₁ s₂ : ℝ) :
    hsmiU_clm I (s₁ + s₂) = hsmiU_clm I s₁ * hsmiU_clm I s₂ := by
  have hstepA : ∀ r : ℝ, 0 < r → hsmiU_clm I r * hsmiU_clm I (1 - r) = hsmiU_clm I 1 := by
    intro r hr
    let t : ℝ := Real.log r / (2 * Real.pi)
    have hr_eq : r = Real.exp (2 * Real.pi * t) := by
      dsimp [t]
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      have h1 : 2 * Real.pi * (Real.log r / (2 * Real.pi)) = Real.log r := by field_simp [hpi]
      rw [h1, Real.exp_log hr]
    have hdil := hsmiU_clm_dilate_N I (-t) 1
    have harg : Real.exp (-2 * Real.pi * -t) * 1 = r := by
      rw [mul_one, show -2 * Real.pi * -t = 2 * Real.pi * t by ring, ← hr_eq]
    rw [harg, neg_neg] at hdil
    rw [← hdil, hr_eq, hsmiU_clm_cocycle]
    calc
      I.modN.D.unitary (-t) * hsmiU_clm I 1 * I.modN.D.unitary t *
          (I.modN.D.unitary (-t) * I.modM.D.unitary t) =
        I.modN.D.unitary (-t) * hsmiU_clm I 1 *
          (I.modN.D.unitary t * I.modN.D.unitary (-t)) * I.modM.D.unitary t := by
        simp only [mul_assoc]
      _ = I.modN.D.unitary (-t) * (hsmiU_clm I 1 * I.modM.D.unitary t) := by
        rw [I.modN.D.unitary_mul_neg, mul_one, mul_assoc]
      _ = I.modN.D.unitary (-t) * (I.modN.D.unitary t * hsmiU_clm I 1) := by
        rw [hsmiU_clm_intertwine]
      _ = hsmiU_clm I 1 := by
        rw [← mul_assoc, I.modN.D.unitary_neg_mul, one_mul]
  have hstepB : ∀ a b : ℝ, 0 < a → 0 < a + b →
      hsmiU_clm I a * hsmiU_clm I b = hsmiU_clm I (a + b) := by
    intro a b ha hab
    let c : ℝ := a + b
    let t : ℝ := -Real.log c / (2 * Real.pi)
    have hc_eq : Real.exp (-2 * Real.pi * t) = c := by
      dsimp [t]
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      have h1 : -2 * Real.pi * (-Real.log c / (2 * Real.pi)) = Real.log c := by field_simp [hpi]
      rw [h1, Real.exp_log hab]
    have hA := hstepA (a / c) (div_pos ha hab)
    have hconj : I.modN.D.unitary t * (hsmiU_clm I (a / c) * hsmiU_clm I (1 - a / c)) *
        I.modN.D.unitary (-t) =
        I.modN.D.unitary t * hsmiU_clm I 1 * I.modN.D.unitary (-t) := by rw [hA]
    have hsplit : I.modN.D.unitary t * (hsmiU_clm I (a / c) * hsmiU_clm I (1 - a / c)) *
        I.modN.D.unitary (-t) =
        (I.modN.D.unitary t * hsmiU_clm I (a / c) * I.modN.D.unitary (-t)) *
        (I.modN.D.unitary t * hsmiU_clm I (1 - a / c) * I.modN.D.unitary (-t)) := by
      calc
        _ = I.modN.D.unitary t * hsmiU_clm I (a / c) * 1 *
            hsmiU_clm I (1 - a / c) * I.modN.D.unitary (-t) := by simp only [mul_assoc, mul_one]
        _ = I.modN.D.unitary t * hsmiU_clm I (a / c) *
            (I.modN.D.unitary (-t) * I.modN.D.unitary t) *
            hsmiU_clm I (1 - a / c) * I.modN.D.unitary (-t) := by
          rw [I.modN.D.unitary_neg_mul]
        _ = _ := by simp only [mul_assoc]
    rw [hsplit, hsmiU_clm_dilate_N, hsmiU_clm_dilate_N, hsmiU_clm_dilate_N, hc_eq] at hconj
    have ha_eq : c * (a / c) = a := mul_div_cancel₀ a hab.ne'
    have hb_eq : c * (1 - a / c) = b := by
      rw [mul_sub, mul_one, ha_eq]; dsimp [c]; ring
    rw [ha_eq, hb_eq, mul_one] at hconj
    exact hconj
  let c : ℝ := |s₁| + |s₂| + 1
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc1_pos : 0 < c + s₁ := by dsimp [c]; linarith [neg_le_abs s₁, abs_nonneg s₂]
  have hc12_pos : 0 < c + s₁ + s₂ := by
    dsimp [c]; linarith [neg_le_abs s₁, neg_le_abs s₂]
  have h1 := hstepB c s₁ hc_pos hc1_pos
  have h2 := hstepB (c + s₁) s₂ hc1_pos hc12_pos
  have h3 := hstepB c (s₁ + s₂) hc_pos (by dsimp [c]; linarith [neg_le_abs s₁, neg_le_abs s₂])
  have hcomb : hsmiU_clm I c * hsmiU_clm I (s₁ + s₂) =
      hsmiU_clm I c * (hsmiU_clm I s₁ * hsmiU_clm I s₂) := by
    rw [← mul_assoc, h1, h2, h3]
    congr 1; ring
  have huL := (hsmiU_clm_unitary I c).1
  calc
    hsmiU_clm I (s₁ + s₂) = (star (hsmiU_clm I c) * hsmiU_clm I c) * hsmiU_clm I (s₁ + s₂) := by
      rw [huL, one_mul]
    _ = star (hsmiU_clm I c) * (hsmiU_clm I c * hsmiU_clm I (s₁ + s₂)) := by rw [mul_assoc]
    _ = star (hsmiU_clm I c) * (hsmiU_clm I c * (hsmiU_clm I s₁ * hsmiU_clm I s₂)) := by
      rw [hcomb]
    _ = (star (hsmiU_clm I c) * hsmiU_clm I c) * (hsmiU_clm I s₁ * hsmiU_clm I s₂) := by
      rw [← mul_assoc]
    _ = hsmiU_clm I s₁ * hsmiU_clm I s₂ := by rw [huL, one_mul]

private theorem hsmiU_clm_star (I : HalfSidedModularInclusion H) (s : ℝ) :
    star (hsmiU_clm I s) = hsmiU_clm I (-s) := by
  have h1 : hsmiU_clm I s * hsmiU_clm I (-s) = 1 := by
    rw [← hsmiU_clm_add, add_neg_cancel, hsmiU_clm_zero]
  have huL := (hsmiU_clm_unitary I s).1
  calc
    star (hsmiU_clm I s) = star (hsmiU_clm I s) * (hsmiU_clm I s * hsmiU_clm I (-s)) := by
      rw [h1, mul_one]
    _ = (star (hsmiU_clm I s) * hsmiU_clm I s) * hsmiU_clm I (-s) := by rw [mul_assoc]
    _ = hsmiU_clm I (-s) := by rw [huL, one_mul]

private theorem hsmiU_clm_norm_apply (I : HalfSidedModularInclusion H) (s : ℝ) (x : H) :
    ‖hsmiU_clm I s x‖ = ‖x‖ := by
  have hsq : ‖hsmiU_clm I s x‖ ^ 2 = ‖x‖ ^ 2 := by
    have h1 : inner ℂ (hsmiU_clm I s x) (hsmiU_clm I s x) = inner ℂ x x := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
      change inner ℂ x ((star (hsmiU_clm I s) * hsmiU_clm I s) x) = inner ℂ x x
      rw [(hsmiU_clm_unitary I s).1]; rfl
    have hre := congrArg Complex.re h1
    have hL : (inner ℂ (hsmiU_clm I s x) (hsmiU_clm I s x)).re = ‖hsmiU_clm I s x‖ ^ 2 := by
      simpa using (norm_sq_eq_re_inner (𝕜 := ℂ) (hsmiU_clm I s x)).symm
    have hR : (inner ℂ x x).re = ‖x‖ ^ 2 := by
      simpa using (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
    rw [hL, hR] at hre
    exact hre
  nlinarith [norm_nonneg (hsmiU_clm I s x), norm_nonneg x]

private theorem hsmiU_clm_strong_cont (I : HalfSidedModularInclusion H) (x : H) :
    Continuous (fun s : ℝ => hsmiU_clm I s x) := by
  have h0 : ContinuousAt (fun s : ℝ => hsmiU_clm I s x) 0 := by
    let φ : ℝ → ℝ := fun s => Real.log (1 - s) / (2 * Real.pi)
    have hφ0 : ContinuousAt φ 0 := by
      have h1 : ContinuousAt (fun s : ℝ => 1 - s) 0 :=
        (continuous_const.sub continuous_id).continuousAt
      exact ((Real.continuousAt_log (by norm_num)).comp h1).div_const (2 * Real.pi)
    have hφ_val : φ 0 = 0 := by simp [φ]
    have hcoc_eq : (fun s : ℝ => hsmiU_clm I s x) =ᶠ[𝓝 (0 : ℝ)]
        (fun s : ℝ => I.modN.D.unitary (-φ s) (I.modM.D.unitary (φ s) x)) := by
      filter_upwards [(isOpen_Iio (a := (1 : ℝ))).mem_nhds
        (show (0 : ℝ) < 1 by norm_num)] with s hs
      have h1ms : 0 < 1 - s := by linarith [show s < 1 from hs]
      have hexp : 1 - Real.exp (2 * Real.pi * φ s) = s := by
        dsimp [φ]
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        have hmul : 2 * Real.pi * (Real.log (1 - s) / (2 * Real.pi)) = Real.log (1 - s) := by
          field_simp [hpi]
        rw [hmul, Real.exp_log h1ms]
        ring
      have hcoc := hsmiU_clm_cocycle I (φ s)
      rw [hexp] at hcoc
      exact congrArg (fun T : H →L[ℂ] H => T x) hcoc
    have hcont_rhs : ContinuousAt
        (fun s : ℝ => I.modN.D.unitary (-φ s) (I.modM.D.unitary (φ s) x)) 0 := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hM : ContinuousAt (fun s : ℝ => I.modM.D.unitary (φ s) x) 0 :=
        ((I.modM.D.continuous_unitary_apply x).continuousAt).comp hφ0
      have hN : ContinuousAt (fun s : ℝ => I.modN.D.unitary (-φ s) x) 0 :=
        ((I.modN.D.continuous_unitary_apply x).continuousAt).comp hφ0.neg
      obtain ⟨δ₁, hδ₁, hd1⟩ := Metric.continuousAt_iff.mp hM (ε / 2) (by positivity)
      obtain ⟨δ₂, hδ₂, hd2⟩ := Metric.continuousAt_iff.mp hN (ε / 2) (by positivity)
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs => ?_⟩
      simp only [hφ_val, neg_zero, RealSpectralCalculus.unitary_zero, _root_.one_apply_eq_self,
        dist_eq_norm]
      have hsplit : I.modN.D.unitary (-φ s) (I.modM.D.unitary (φ s) x) - x =
          I.modN.D.unitary (-φ s) (I.modM.D.unitary (φ s) x - x) +
            (I.modN.D.unitary (-φ s) x - x) := by
        rw [map_sub]; abel
      rw [hsplit]
      refine (norm_add_le _ _).trans_lt ?_
      rw [I.modN.D.norm_unitary_apply]
      have h1 : ‖I.modM.D.unitary (φ s) x - x‖ < ε / 2 := by
        have := hd1 (hs.trans_le (min_le_left _ _))
        simpa [dist_eq_norm, hφ_val, RealSpectralCalculus.unitary_zero] using this
      have h2 : ‖I.modN.D.unitary (-φ s) x - x‖ < ε / 2 := by
        have := hd2 (hs.trans_le (min_le_right _ _))
        simpa [dist_eq_norm, hφ_val, RealSpectralCalculus.unitary_zero] using this
      linarith
    exact hcont_rhs.congr hcoc_eq.symm
  rw [continuous_iff_continuousAt]
  intro s₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp h0 ε hε
  refine ⟨δ, hδ, fun s hs => ?_⟩
  rw [dist_eq_norm]
  have hfac : hsmiU_clm I s x - hsmiU_clm I s₀ x =
      hsmiU_clm I s₀ (hsmiU_clm I (s - s₀) x - x) := by
    rw [map_sub]
    have hmul : hsmiU_clm I s₀ (hsmiU_clm I (s - s₀) x) = hsmiU_clm I s x := by
      change (hsmiU_clm I s₀ * hsmiU_clm I (s - s₀)) x = _
      rw [← hsmiU_clm_add, add_sub_cancel]
    rw [hmul]
  rw [hfac, hsmiU_clm_norm_apply]
  have hlt : dist (s - s₀) 0 < δ := by
    simpa [Real.dist_eq] using hs
  simpa [dist_eq_norm, hsmiU_clm_zero] using hd hlt

private def hsmiU (I : HalfSidedModularInclusion H) : StronglyContUnitaryGroup H where
  U s :=
    { toClm := hsmiU_clm I s
      inner_preserving := fun x y => by
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
        change inner ℂ x ((star (hsmiU_clm I s) * hsmiU_clm I s) y) = inner ℂ x y
        rw [(hsmiU_clm_unitary I s).1]; rfl
      surjective := fun y =>
        ⟨hsmiU_clm I (-s) y, by
          change (hsmiU_clm I s * hsmiU_clm I (-s)) y = y
          rw [← hsmiU_clm_add, add_neg_cancel, hsmiU_clm_zero]; rfl⟩ }
  map_zero := UnitaryOp.ext' (hsmiU_clm_zero I)
  map_add s₁ s₂ := hsmiU_clm_add I s₁ s₂
  strong_continuity := hsmiU_clm_strong_cont I

private theorem hsmiU_neg_band_analytic_eq (I : HalfSidedModularInclusion H)
    {E : BorelPVM H} (hU_eq : ∀ s : ℝ, ((BorelPVM.stoneGroupB E).U s).toClm = hsmiU_clm I s)
    {N : ℕ} {x₀ : H} (hPN_x₀ : (E.proj (Icc (-(N : ℝ)) N) measurableSet_Icc).toClm x₀ = x₀)
    {ε : ℝ} (hε : 0 < ε) :
    inner ℂ x₀ (hsmiW I ((1 / (2 * (Real.pi : ℂ))) *
        logMinus (1 - ((1 / ε : ℝ) : ℂ) * Complex.I)) x₀) =
      inner ℂ x₀ (specExp E N (Complex.I * (((1 / ε : ℝ) : ℂ) * Complex.I)) x₀) := by
  let φ : ℂ → ℂ := fun ζ => (1 / (2 * (Real.pi : ℂ))) * logMinus (1 - ζ)
  have hφ_slit : ∀ ζ : ℂ, ζ.re < 1 → 0 ≤ ζ.im → Complex.I * (1 - ζ) ∈ Complex.slitPlane := by
    intro ζ hre him
    rw [Complex.mem_slitPlane_iff]
    right
    have hval : (Complex.I * (1 - ζ)).im = 1 - ζ.re := by simp
    rw [hval]
    linarith
  have hφ_diff : ∀ ζ : ℂ, ζ.re < 1 → 0 ≤ ζ.im → DifferentiableAt ℂ φ ζ := by
    intro ζ hre him
    unfold φ logMinus
    have hf : DifferentiableAt ℂ (fun w : ℂ => Complex.I * (1 - w)) ζ := by fun_prop
    exact ((hf.clog (hφ_slit ζ hre him)).sub (differentiableAt_const _)).const_mul _
  have hφ_open : ∀ ζ : ℂ, ζ.re < 1 → 0 < ζ.im →
      -(1 / 2 : ℝ) < (φ ζ).im ∧ (φ ζ).im < 0 := by
    intro ζ _ him
    have hneg : (1 - ζ).im < 0 := by simp [him]
    have hlm := logMinus_im_of_im_neg hneg
    dsimp [φ]
    have hfac : (1 / (2 * (Real.pi : ℂ))) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; simp
    rw [hfac, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    have h2pi : 0 < 2 * Real.pi := by positivity
    exact ⟨by rw [← div_eq_inv_mul, lt_div_iff₀ h2pi]; linarith [hlm.1],
      by rw [← div_eq_inv_mul, div_lt_iff₀ h2pi]; linarith [hlm.2]⟩
  have hφ_real : ∀ s : ℝ, s < 1 → φ (s : ℂ) = ((Real.log (1 - s) / (2 * Real.pi) : ℝ) : ℂ) := by
    intro s hs
    dsimp [φ]
    have hpos : 0 < 1 - s := by linarith
    rw [show (1 : ℂ) - (s : ℂ) = ((1 - s : ℝ) : ℂ) by push_cast; ring, logMinus_ofReal_pos hpos]
    push_cast; ring
  have hφ_strip : ∀ ζ : ℂ, ζ.re < 1 → 0 ≤ ζ.im → φ ζ ∈ hsmiStrip := by
    intro ζ hre him
    rcases eq_or_lt_of_le him with h0 | hpos
    · have hzeq : ζ = (ζ.re : ℂ) := Complex.ext rfl h0.symm
      rw [hzeq, hφ_real ζ.re hre]
      simp only [hsmiStrip, Set.mem_ofPred_eq, Complex.ofReal_im]
      norm_num
    · have h := hφ_open ζ hre hpos
      exact ⟨h.1.le, h.2.le⟩
  let g : ℂ → ℂ := fun ζ => inner ℂ x₀ (hsmiW I (φ ζ) x₀)
  let h : ℂ → ℂ := fun ζ => inner ℂ x₀ (specExp E N (Complex.I * ζ) x₀)
  have hh_diff : Differentiable ℂ h :=
    (innerSL ℂ x₀).differentiable.comp
      (((differentiable_specExp E N).comp (differentiable_id.const_mul Complex.I)).clm_apply
        (differentiable_const x₀))
  have hmatch_real : ∀ s : ℝ, s < 1 → g (s : ℂ) = h (s : ℂ) := by
    intro s hs
    dsimp [g, h]
    rw [hφ_real s hs, hsmiW_real]
    have h1ms : 0 < 1 - s := by linarith
    have hexp : 1 - Real.exp (2 * Real.pi * (Real.log (1 - s) / (2 * Real.pi))) = s := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hmul : 2 * Real.pi * (Real.log (1 - s) / (2 * Real.pi)) = Real.log (1 - s) := by
        field_simp [hpi]
      rw [hmul, Real.exp_log h1ms]; ring
    have hcoc := hsmiU_clm_cocycle I (Real.log (1 - s) / (2 * Real.pi))
    rw [hexp] at hcoc
    rw [← hcoc, specExp_I_mul_real, borelRealSpectralCalculus_unitary_eq, hU_eq]
    change inner ℂ x₀ (hsmiU_clm I s x₀) =
      inner ℂ x₀ ((E.proj (Icc (-(N : ℝ)) N) measurableSet_Icc).toClm (hsmiU_clm I s x₀))
    rw [← (E.proj (Icc (-(N : ℝ)) N) measurableSet_Icc).self_adjoint, hPN_x₀]
  let Udom : Set ℂ := {ζ : ℂ | ζ.re < 1}
  have hUopen : IsOpen Udom := isOpen_lt Complex.continuous_re continuous_const
  have hUconn : IsPreconnected Udom := by
    have hconv : Convex ℝ Udom := by
      intro a ha b hb t u ht hu htu
      change (t • a + u • b).re < 1
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      by_cases ht0 : t = 0
      · subst ht0; simp only [zero_add] at htu; subst htu; simpa [Udom] using hb
      · have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
        have h1 : t * a.re < t * 1 := mul_lt_mul_of_pos_left ha htp
        have h2 : u * b.re ≤ u * 1 := mul_le_mul_of_nonneg_left hb.le hu
        linarith
    exact hconv.isPreconnected
  let F : ℂ → ℂ := fun ζ => if 0 ≤ ζ.im then g ζ - h ζ else 0
  have hF_cont : ContinuousOn F Udom := by
    have hp : closure {ζ : ℂ | 0 ≤ ζ.im} ⊆ {ζ | 0 ≤ ζ.im} :=
      closure_minimal subset_rfl (isClosed_le continuous_const Complex.continuous_im)
    have hm : closure {ζ : ℂ | ¬0 ≤ ζ.im} ⊆ {ζ | ζ.im ≤ 0} :=
      closure_minimal (fun _ hz => le_of_not_ge hz)
        (isClosed_le Complex.continuous_im continuous_const)
    apply ContinuousOn.if
    · intro ζ hζ
      have hfront := hζ.2
      rw [frontier_eq_closure_inter_closure] at hfront
      have him : ζ.im = 0 := le_antisymm (hm hfront.2) (hp hfront.1)
      have hzeq : ζ = (ζ.re : ℂ) := Complex.ext rfl (by simp [him])
      rw [hzeq, hmatch_real ζ.re hζ.1, sub_self]
    · refine ContinuousOn.sub ?_ hh_diff.continuous.continuousOn
      have hg_cont : ContinuousOn g {ζ : ℂ | ζ.re < 1 ∧ 0 ≤ ζ.im} := by
        refine (hsmiW_continuousOn I x₀ x₀).comp
          (fun ζ hζ => (hφ_diff ζ hζ.1 hζ.2).continuousAt.continuousWithinAt)
          (fun ζ hζ => hφ_strip ζ hζ.1 hζ.2)
      exact hg_cont.mono fun ζ hζ => ⟨hζ.1, hp hζ.2⟩
    · exact continuousOn_const
  have hF_diff : DifferentiableOn ℂ F Udom := by
    apply RealAxisGluing.differentiableOn_of_off_axis hUopen hF_cont
    intro ζ hζ hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · refine (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq ?_
      have hop : IsOpen {w : ℂ | w.im < (0 : ℝ)} :=
        isOpen_lt Complex.continuous_im continuous_const
      filter_upwards [hop.mem_nhds hneg] with w hw
      have hw' : ¬(0 ≤ w.im) := not_le.mpr hw
      simp only [F, hw', ↓reduceIte]
    · have hg_d : DifferentiableAt ℂ g ζ := by
        have hst := hφ_open ζ hζ hpos
        exact (hsmiW_differentiableAt I x₀ x₀ hst.1 hst.2).comp ζ (hφ_diff ζ hζ hpos.le)
      refine (hg_d.sub (hh_diff ζ)).congr_of_eventuallyEq ?_
      have hop : IsOpen {w : ℂ | (0 : ℝ) < w.im} :=
        isOpen_lt continuous_const Complex.continuous_im
      filter_upwards [hop.mem_nhds hpos] with w hw
      simp only [F, hw.le, ↓reduceIte]; rfl
  have hFan : AnalyticOnNhd ℂ F Udom := hF_diff.analyticOnNhd hUopen
  have hz_base : (-Complex.I : ℂ) ∈ Udom := by simp [Udom]
  have hFev : F =ᶠ[𝓝 (-Complex.I : ℂ)] 0 := by
    have hop : IsOpen {w : ℂ | w.im < (0 : ℝ)} :=
      isOpen_lt Complex.continuous_im continuous_const
    filter_upwards [hop.mem_nhds (show (-Complex.I : ℂ).im < 0 by simp)] with w hw
    have hw' : ¬(0 ≤ w.im) := not_le.mpr hw
    simp only [F, hw', ↓reduceIte]; rfl
  have hFzero : EqOn F 0 Udom :=
    hFan.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUconn hz_base hFev
  let ζ₀ : ℂ := ((1 / ε : ℝ) : ℂ) * Complex.I
  have hζ₀_U : ζ₀ ∈ Udom := by simp [Udom, ζ₀]
  have hζ₀_im : 0 ≤ ζ₀.im := by
    rw [show ζ₀.im = 1 / ε by simp [ζ₀]]
    positivity
  have h0 := hFzero hζ₀_U
  simpa only [F, hζ₀_im, ↓reduceIte, Pi.zero_apply, sub_eq_zero] using h0

private theorem hsmiU_neg_band_zero (I : HalfSidedModularInclusion H)
    {E : BorelPVM H} (hU_eq : ∀ s : ℝ, ((BorelPVM.stoneGroupB E).U s).toClm = hsmiU_clm I s)
    {ε R : ℝ} (hε : 0 < ε) (hεR : ε < R) (x : H) :
    (E.proj (Icc (-R) (-ε)) measurableSet_Icc).toClm x = 0 := by
  set S : Set ℝ := Icc (-R) (-ε)
  set x₀ : H := (E.proj S measurableSet_Icc).toClm x
  set N : ℕ := Nat.ceil R
  have hRN : R ≤ (N : ℝ) := Nat.le_ceil R
  have hS_sub : S ⊆ Icc (-(N : ℝ)) N := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2, hε]⟩
  have hPN_x₀ : (E.proj (Icc (-(N : ℝ)) N) measurableSet_Icc).toClm x₀ = x₀ := by
    change ((E.proj (Icc (-(N : ℝ)) N) measurableSet_Icc).toClm.comp
      (E.proj S measurableSet_Icc).toClm) x = _
    rw [← E.proj_inter (Icc (-(N : ℝ)) N) S measurableSet_Icc measurableSet_Icc]
    have hinter : Icc (-(N : ℝ)) N ∩ S = S := Set.inter_eq_right.mpr hS_sub
    have hp : E.proj (Icc (-(N : ℝ)) N ∩ S) (measurableSet_Icc.inter measurableSet_Icc) =
        E.proj S measurableSet_Icc := by congr 1
    rw [hp]
  let ζ₀ : ℂ := ((1 / ε : ℝ) : ℂ) * Complex.I
  let w₀ : ℂ := (1 / (2 * (Real.pi : ℂ))) * logMinus (1 - ζ₀)
  have hgh : inner ℂ x₀ (hsmiW I w₀ x₀) =
      inner ℂ x₀ (specExp E N (Complex.I * ζ₀) x₀) :=
    hsmiU_neg_band_analytic_eq I hU_eq hPN_x₀ hε
  have hupper : (inner ℂ x₀ (specExp E N (Complex.I * ζ₀) x₀)).re ≤ ‖x₀‖ ^ 2 := by
    rw [← hgh]
    refine (Complex.re_le_norm _).trans ?_
    refine (norm_inner_le_norm _ _).trans ?_
    have h1 : ‖hsmiW I w₀ x₀‖ ≤ ‖x₀‖ :=
      ((hsmiW I w₀).le_opNorm x₀).trans
        (by simpa using mul_le_mul_of_nonneg_right (hsmiW_norm_le I w₀) (norm_nonneg x₀))
    rw [sq]
    exact mul_le_mul_of_nonneg_left h1 (norm_nonneg x₀)
  have hae_S : ∀ᵐ u ∂(BorelPVM.scalarPVMMeasureB E x₀), u ∈ S := by
    rw [ae_iff]
    change BorelPVM.scalarPVMMeasureB E x₀ Sᶜ = 0
    rw [BorelPVM.scalarPVMMeasureB_apply E x₀ Sᶜ measurableSet_Icc.compl]
    have h0 : (E.proj Sᶜ measurableSet_Icc.compl).toClm x₀ = 0 := by
      change ((E.proj Sᶜ measurableSet_Icc.compl).toClm.comp
        (E.proj S measurableSet_Icc).toClm) x = 0
      rw [← E.proj_inter Sᶜ S measurableSet_Icc.compl measurableSet_Icc]
      have hemp : Sᶜ ∩ S = ∅ := Set.compl_inter_self S
      have hp : E.proj (Sᶜ ∩ S) (measurableSet_Icc.compl.inter measurableSet_Icc) =
          OrthogonalProjection.zero := by
        rw [show E.proj (Sᶜ ∩ S) (measurableSet_Icc.compl.inter measurableSet_Icc) =
            E.proj ∅ MeasurableSet.empty by congr 1]
        exact E.proj_empty
      rw [hp]; rfl
    rw [h0, norm_zero, mul_zero, ENNReal.ofReal_zero]
  have hlower : Real.exp 1 * ‖x₀‖ ^ 2 ≤ (inner ℂ x₀ (specExp E N (Complex.I * ζ₀) x₀)).re := by
    have harg : Complex.I * ζ₀ = ((-(1 / ε) : ℝ) : ℂ) := by
      dsimp [ζ₀]
      push_cast
      rw [← mul_assoc, mul_comm Complex.I _, mul_assoc, Complex.I_mul_I]
      ring
    rw [harg, specExp, BorelPVM.offDiagOpB_inner, BorelPVM.offDiagIntegralB_diag]
    have hfun_real : (fun u : ℝ => specExpFun N ((-(1 / ε) : ℝ) : ℂ) u) =
        fun u => (((Icc (-(N : ℝ)) N).indicator
          (fun r => Real.exp (-(1 / ε) * r)) u : ℝ) : ℂ) := by
      funext u
      by_cases hu : u ∈ Icc (-(N : ℝ)) N
      · simp only [specExpFun, indicator_of_mem hu, one_mul, ← Complex.ofReal_mul,
          Complex.ofReal_exp]
      · simp [specExpFun, indicator_of_notMem hu]
    rw [hfun_real, integral_complex_ofReal, Complex.ofReal_re]
    have hconst_int : ∫ _ : ℝ, Real.exp 1 ∂(BorelPVM.scalarPVMMeasureB E x₀) =
        Real.exp 1 * ‖x₀‖ ^ 2 := by
      rw [integral_const, smul_eq_mul, mul_comm, BorelPVM.scalarPVMMeasureB_real_univ]
    rw [← hconst_int]
    have hint_rhs : Integrable
        (fun u : ℝ => (Icc (-(N : ℝ)) N).indicator (fun r => Real.exp (-(1 / ε) * r)) u)
        (BorelPVM.scalarPVMMeasureB E x₀) := by
      refine (integrable_const (Real.exp ((1 / ε) * (N : ℝ)))).mono'
        ((by fun_prop : Continuous fun r : ℝ =>
          Real.exp (-(1 / ε) * r)).measurable.indicator measurableSet_Icc).aestronglyMeasurable
        (ae_of_all _ fun u => ?_)
      by_cases hu : u ∈ Icc (-(N : ℝ)) N
      · rw [indicator_of_mem hu, Real.norm_of_nonneg (Real.exp_pos _).le]
        apply Real.exp_le_exp.mpr
        have h1 : -(1 / ε) * u ≤ (1 / ε) * (N : ℝ) := by
          have hle : -u ≤ (N : ℝ) := by linarith [hu.1]
          have hpos : 0 ≤ 1 / ε := by positivity
          nlinarith
        exact h1
      · rw [indicator_of_notMem hu, norm_zero]; exact (Real.exp_pos _).le
    refine integral_mono_ae (integrable_const _) hint_rhs (hae_S.mono fun u hu => ?_)
    rw [indicator_of_mem (hS_sub hu)]
    apply Real.exp_le_exp.mpr
    have h1 : 1 ≤ -(1 / ε) * u := by
      have hu2 : ε ≤ -u := by linarith [hu.2]
      have := (one_le_div hε).mpr hu2
      linarith [show -(1 / ε) * u = -u / ε by ring]
    exact h1
  have hexp1 : 1 < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
  have hsq0 : ‖x₀‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x₀‖, hexp1, hlower, hupper]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

private theorem hsmiU_hasPositiveGenerator (I : HalfSidedModularInclusion H) :
    HasPositiveGenerator (hsmiU I) := by
  have hnt : Nontrivial H := standardModularData_nontrivial I.modN
  let E : BorelPVM H := stoneSpectralPVMB (stonesEquivB.symm (hsmiU I))
  have hstone : BorelPVM.stoneGroupB E = hsmiU I := stonesEquivB.apply_symm_apply (hsmiU I)
  refine ⟨E, ?_, hstone⟩
  have hU_eq (s : ℝ) : ((BorelPVM.stoneGroupB E).U s).toClm = hsmiU_clm I s := by
    rw [hstone]; rfl
  unfold BorelPVM.SupportedOnNonneg BorelPVM.SupportedOnIci
  apply OrthogonalProjection.ext
  ext x
  have hIio : Iio (0 : ℝ) = ⋃ n : ℕ, Icc (-((n : ℝ) + 2)) (-(1 / ((n : ℝ) + 2))) := by
    ext u
    simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Icc]
    constructor
    · intro hu
      obtain ⟨N₁, hN₁⟩ := exists_nat_ge (-u)
      obtain ⟨N₂, hN₂⟩ := exists_nat_ge (1 / (-u))
      let M : ℕ := max N₁ N₂
      have h1 : (N₁ : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
      have h2 : (N₂ : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
      refine ⟨M, by linarith, ?_⟩
      have hpos_u : 0 < -u := by linarith
      have hdiv : 1 / ((M : ℝ) + 2) ≤ -u := by
        rw [div_le_iff₀ (by positivity)]
        have hmul := (div_le_iff₀ hpos_u).mp hN₂
        nlinarith
      linarith
    · rintro ⟨n, _, h2⟩
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
  have hnull : BorelPVM.scalarPVMMeasureB E x (Iio (0 : ℝ)) = 0 := by
    rw [hIio]
    refine measure_iUnion_null fun n => ?_
    rw [BorelPVM.scalarPVMMeasureB_apply E x _ measurableSet_Icc]
    have hlt : 1 / ((n : ℝ) + 2) < (n : ℝ) + 2 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    rw [hsmiU_neg_band_zero I hU_eq (by positivity) hlt x, norm_zero,
      mul_zero, ENNReal.ofReal_zero]
  rw [BorelPVM.scalarPVMMeasureB_apply E x (Iio 0) measurableSet_Iio] at hnull
  have hsq0 : ‖(E.proj (Iio 0) measurableSet_Iio).toClm x‖ *
      ‖(E.proj (Iio 0) measurableSet_Iio).toClm x‖ = 0 :=
    (ENNReal.ofReal_eq_zero.mp hnull).antisymm (mul_self_nonneg _)
  exact norm_eq_zero.mp (mul_self_eq_zero.mp hsq0)

private theorem hsmiU_clm_N_to_M (I : HalfSidedModularInclusion H)
    {a : H →L[ℂ] H} (ha : a ∈ I.N) :
    hsmiU_clm I (-1) * a * hsmiU_clm I 1 ∈ I.M := by
  rw [← I.M.commutant_commutant]
  refine VonNeumannAlgebra.mem_commutant_iff.mpr fun c hc => ?_
  ext x
  let rseq : ℕ → ℝ := fun k => -((k : ℝ) + 1)
  have harg_lim : Tendsto (fun k : ℕ => 1 - Real.exp (2 * Real.pi * rseq k)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k : ℕ => 2 * Real.pi * rseq k) atTop atBot := by
      dsimp [rseq]
      have h2 : Tendsto (fun k : ℕ => -((k : ℝ) + 1)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact h2.const_mul_atBot (by positivity)
    simpa only [Function.comp_def, sub_zero] using
      tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp h1)
  have harg_neg_lim : Tendsto (fun k : ℕ => -(1 - Real.exp (2 * Real.pi * rseq k)))
      atTop (𝓝 (-1)) := harg_lim.neg
  have hmem_k (k : ℕ) :
      hsmiU_clm I (-(1 - Real.exp (2 * Real.pi * rseq k))) * a *
        hsmiU_clm I (1 - Real.exp (2 * Real.pi * rseq k)) ∈ I.M := by
    have hcoc := hsmiU_clm_cocycle I (rseq k)
    have hcoc_neg : hsmiU_clm I (-(1 - Real.exp (2 * Real.pi * rseq k))) =
        I.modM.D.unitary (-rseq k) * I.modN.D.unitary (rseq k) := by
      rw [← hsmiU_clm_star, hcoc, star_mul, I.modM.D.unitary_star, I.modN.D.unitary_star, neg_neg]
    rw [hcoc, hcoc_neg]
    have h1 : I.modN.sigma (rseq k) a ∈ I.N := I.modN.modular_covariance (rseq k) a ha
    have h2 : I.modM.sigma (-rseq k) (I.modN.sigma (rseq k) a) ∈ I.M :=
      I.modM.modular_covariance (-rseq k) _ (I.subalgebra h1)
    have heq : I.modM.D.unitary (-rseq k) * I.modN.D.unitary (rseq k) * a *
        (I.modN.D.unitary (-rseq k) * I.modM.D.unitary (rseq k)) =
        I.modM.sigma (-rseq k) (I.modN.sigma (rseq k) a) := by
      simp only [StandardModularData.sigma, neg_neg, mul_assoc]
    rwa [heq]
  have hstrong (v : H) :
      Tendsto (fun k : ℕ =>
          (hsmiU_clm I (-(1 - Real.exp (2 * Real.pi * rseq k))) * a *
            hsmiU_clm I (1 - Real.exp (2 * Real.pi * rseq k))) v) atTop
        (𝓝 ((hsmiU_clm I (-1) * a * hsmiU_clm I 1) v)) := by
    have hR : Tendsto (fun k : ℕ =>
        a (hsmiU_clm I (1 - Real.exp (2 * Real.pi * rseq k)) v)) atTop
        (𝓝 (a (hsmiU_clm I 1 v))) :=
      (a.continuous.tendsto _).comp (((hsmiU_clm_strong_cont I v).tendsto 1).comp harg_lim)
    have hL : Tendsto (fun k : ℕ =>
        hsmiU_clm I (-(1 - Real.exp (2 * Real.pi * rseq k))) (a (hsmiU_clm I 1 v))) atTop
        (𝓝 (hsmiU_clm I (-1) (a (hsmiU_clm I 1 v)))) :=
      ((hsmiU_clm_strong_cont I (a (hsmiU_clm I 1 v))).tendsto (-1)).comp harg_neg_lim
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp hR) (ε / 2) (by positivity)
    obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.mp hL) (ε / 2) (by positivity)
    refine ⟨max N1 N2, fun k hk => ?_⟩
    rw [dist_eq_norm]
    set sk := 1 - Real.exp (2 * Real.pi * rseq k)
    change ‖hsmiU_clm I (-sk) (a (hsmiU_clm I sk v)) - hsmiU_clm I (-1) (a (hsmiU_clm I 1 v))‖ < ε
    have hsplit : hsmiU_clm I (-sk) (a (hsmiU_clm I sk v)) -
        hsmiU_clm I (-1) (a (hsmiU_clm I 1 v)) =
        hsmiU_clm I (-sk) (a (hsmiU_clm I sk v) - a (hsmiU_clm I 1 v)) +
          (hsmiU_clm I (-sk) (a (hsmiU_clm I 1 v)) - hsmiU_clm I (-1) (a (hsmiU_clm I 1 v))) := by
      rw [map_sub]; abel
    rw [hsplit]
    refine (norm_add_le _ _).trans_lt ?_
    rw [hsmiU_clm_norm_apply]
    have h1 : ‖a (hsmiU_clm I sk v) - a (hsmiU_clm I 1 v)‖ < ε / 2 := by
      simpa [dist_eq_norm, sk] using hN1 k (le_trans (le_max_left _ _) hk)
    have h2 : ‖hsmiU_clm I (-sk) (a (hsmiU_clm I 1 v)) -
        hsmiU_clm I (-1) (a (hsmiU_clm I 1 v))‖ < ε / 2 := by
      simpa [dist_eq_norm, sk] using hN2 k (le_trans (le_max_right _ _) hk)
    linarith
  have hLlim : Tendsto (fun k : ℕ =>
      c ((hsmiU_clm I (-(1 - Real.exp (2 * Real.pi * rseq k))) * a *
        hsmiU_clm I (1 - Real.exp (2 * Real.pi * rseq k))) x)) atTop
      (𝓝 (c ((hsmiU_clm I (-1) * a * hsmiU_clm I 1) x))) :=
    (c.continuous.tendsto _).comp (hstrong x)
  have hRlim := hstrong (c x)
  have hcomm_k (k : ℕ) :
      c ((hsmiU_clm I (-(1 - Real.exp (2 * Real.pi * rseq k))) * a *
        hsmiU_clm I (1 - Real.exp (2 * Real.pi * rseq k))) x) =
      (hsmiU_clm I (-(1 - Real.exp (2 * Real.pi * rseq k))) * a *
        hsmiU_clm I (1 - Real.exp (2 * Real.pi * rseq k))) (c x) :=
    (congrArg (fun T : H →L[ℂ] H => T x)
      ((VonNeumannAlgebra.mem_commutant_iff.mp hc) _ (hmem_k k))).symm
  exact tendsto_nhds_unique hLlim (hRlim.congr fun k => (hcomm_k k).symm)

private theorem hsmiU_isBorchersTranslation (I : HalfSidedModularInclusion H) :
    IsBorchersTranslation I (hsmiU I) := by
  have h_dilM (t s : ℝ) :
      I.modM.D.unitary t * hsmiU_clm I s * I.modM.D.unitary (-t) =
        hsmiU_clm I (Real.exp (-2 * Real.pi * t) * s) := by
    have hMt : I.modM.D.unitary t =
        hsmiU_clm I (-1) * I.modN.D.unitary t * hsmiU_clm I 1 := by
      have h := hsmiU_clm_intertwine I t
      calc
        I.modM.D.unitary t = (hsmiU_clm I (-1) * hsmiU_clm I 1) * I.modM.D.unitary t := by
          rw [← hsmiU_clm_add, neg_add_cancel, hsmiU_clm_zero, one_mul]
        _ = hsmiU_clm I (-1) * (hsmiU_clm I 1 * I.modM.D.unitary t) := by rw [mul_assoc]
        _ = hsmiU_clm I (-1) * (I.modN.D.unitary t * hsmiU_clm I 1) := by rw [← h]
        _ = _ := by rw [← mul_assoc]
    have hMnt : I.modM.D.unitary (-t) =
        hsmiU_clm I (-1) * I.modN.D.unitary (-t) * hsmiU_clm I 1 := by
      have h := hsmiU_clm_intertwine I (-t)
      calc
        I.modM.D.unitary (-t) = (hsmiU_clm I (-1) * hsmiU_clm I 1) * I.modM.D.unitary (-t) := by
          rw [← hsmiU_clm_add, neg_add_cancel, hsmiU_clm_zero, one_mul]
        _ = hsmiU_clm I (-1) * (hsmiU_clm I 1 * I.modM.D.unitary (-t)) := by rw [mul_assoc]
        _ = hsmiU_clm I (-1) * (I.modN.D.unitary (-t) * hsmiU_clm I 1) := by rw [← h]
        _ = _ := by rw [← mul_assoc]
    have hcomm (r : ℝ) : hsmiU_clm I 1 * hsmiU_clm I r * hsmiU_clm I (-1) = hsmiU_clm I r := by
      rw [← hsmiU_clm_add, ← hsmiU_clm_add]; congr 1; ring
    have hcomm' (r : ℝ) : hsmiU_clm I (-1) * hsmiU_clm I r * hsmiU_clm I 1 = hsmiU_clm I r := by
      rw [← hsmiU_clm_add, ← hsmiU_clm_add]; congr 1; ring
    calc
      I.modM.D.unitary t * hsmiU_clm I s * I.modM.D.unitary (-t) =
        hsmiU_clm I (-1) * (I.modN.D.unitary t * (hsmiU_clm I 1 * hsmiU_clm I s *
          hsmiU_clm I (-1)) * I.modN.D.unitary (-t)) * hsmiU_clm I 1 := by
        rw [hMt, hMnt]; simp only [mul_assoc]
      _ = hsmiU_clm I (-1) * hsmiU_clm I (Real.exp (-2 * Real.pi * t) * s) * hsmiU_clm I 1 := by
        rw [hcomm, hsmiU_clm_dilate_N]
      _ = hsmiU_clm I (Real.exp (-2 * Real.pi * t) * s) := hcomm' _
  have hJM_eq (x : H) : I.modM.J x = I.modN.J (hsmiU_clm I 2 x) := by
    rw [hsmiU_clm_two, I.modN.conjugation]
  have hJN_conj (s : ℝ) (x : H) :
      I.modN.J (hsmiU_clm I s (I.modN.J x)) = hsmiU_clm I (-s) x :=
    congrArg (fun T : H →L[ℂ] H => T x) (hsmiU_clm_jConj I s)
  have hJM_conj (s : ℝ) (x : H) :
      I.modM.J (hsmiU_clm I s (I.modM.J x)) = hsmiU_clm I (-s) x := by
    rw [hJM_eq, hJM_eq]
    have h1 : hsmiU_clm I 2 (hsmiU_clm I s (I.modN.J (hsmiU_clm I 2 x))) =
        hsmiU_clm I (2 + s) (I.modN.J (hsmiU_clm I 2 x)) := by
      rw [hsmiU_clm_add]; rfl
    rw [h1, hJN_conj]
    change (hsmiU_clm I (-(2 + s)) * hsmiU_clm I 2) x = _
    rw [← hsmiU_clm_add]; congr 2; ring
  have hU1_JM (x : H) : hsmiU_clm I 1 (I.modM.J x) = I.modN.J (hsmiU_clm I 1 x) := by
    rw [hJM_eq]
    have h1 : hsmiU_clm I 1 (I.modN.J (hsmiU_clm I 2 x)) =
        I.modN.J (hsmiU_clm I (-1) (hsmiU_clm I 2 x)) := by
      have h := hJN_conj 1 (hsmiU_clm I 2 x)
      have h' := congrArg I.modN.J h
      rw [I.modN.conjugation] at h'
      exact h'
    rw [h1]
    congr 1
    change (hsmiU_clm I (-1) * hsmiU_clm I 2) x = _
    rw [← hsmiU_clm_add]; congr 2; norm_num
  have hUm1_JN (x : H) : hsmiU_clm I (-1) (I.modN.J x) = I.modM.J (hsmiU_clm I (-1) x) := by
    have h := congrArg (hsmiU_clm I (-1)) (hU1_JM (hsmiU_clm I (-1) x))
    have hL : hsmiU_clm I (-1) (hsmiU_clm I 1 (I.modM.J (hsmiU_clm I (-1) x))) =
        I.modM.J (hsmiU_clm I (-1) x) := by
      change (hsmiU_clm I (-1) * hsmiU_clm I 1) _ = _
      rw [← hsmiU_clm_add, neg_add_cancel, hsmiU_clm_zero]; rfl
    have hR : hsmiU_clm I 1 (hsmiU_clm I (-1) x) = x := by
      change (hsmiU_clm I 1 * hsmiU_clm I (-1)) x = x
      rw [← hsmiU_clm_add, add_neg_cancel, hsmiU_clm_zero]; rfl
    rw [hL, hR] at h
    exact h.symm
  have hN_to_M : ∀ a : H →L[ℂ] H, a ∈ I.N → hsmiU_clm I (-1) * a * hsmiU_clm I 1 ∈ I.M :=
    fun _ ha => hsmiU_clm_N_to_M I ha
  have hM_to_N : ∀ m : H →L[ℂ] H, m ∈ I.M → hsmiU_clm I 1 * m * hsmiU_clm I (-1) ∈ I.N := by
    intro m hm
    rw [← I.N.commutant_commutant]
    refine VonNeumannAlgebra.mem_commutant_iff.mpr fun c hc => ?_
    let b : H →L[ℂ] H := I.modN.jConjugate c
    have hbN : b ∈ I.N := I.modN.jConjugate_mem c hc
    have hbM : hsmiU_clm I (-1) * b * hsmiU_clm I 1 ∈ I.M := hN_to_M b hbN
    have hcommM : I.modM.jConjugate (hsmiU_clm I (-1) * b * hsmiU_clm I 1) ∈ I.M.commutant :=
      I.modM.jConjugate_mem_commutant _ hbM
    have hconj_eq : I.modM.jConjugate (hsmiU_clm I (-1) * b * hsmiU_clm I 1) =
        hsmiU_clm I (-1) * c * hsmiU_clm I 1 := by
      ext x
      change I.modM.J (hsmiU_clm I (-1) (b (hsmiU_clm I 1 (I.modM.J x)))) =
        hsmiU_clm I (-1) (c (hsmiU_clm I 1 x))
      rw [hU1_JM, ← hUm1_JN]
      congr 1
      change I.modN.jConjugate (I.modN.jConjugate c) (hsmiU_clm I 1 x) = c (hsmiU_clm I 1 x)
      rw [I.modN.jConjugate_involutive]
    rw [hconj_eq] at hcommM
    have hmc : m * (hsmiU_clm I (-1) * c * hsmiU_clm I 1) =
        (hsmiU_clm I (-1) * c * hsmiU_clm I 1) * m :=
      (VonNeumannAlgebra.mem_commutant_iff.mp hcommM) m hm
    have hu1 : hsmiU_clm I 1 * hsmiU_clm I (-1) = 1 := by
      rw [← hsmiU_clm_add, add_neg_cancel, hsmiU_clm_zero]
    have hum1 : hsmiU_clm I (-1) * hsmiU_clm I 1 = 1 := by
      rw [← hsmiU_clm_add, neg_add_cancel, hsmiU_clm_zero]
    symm
    calc
      hsmiU_clm I 1 * m * hsmiU_clm I (-1) * c =
        hsmiU_clm I 1 * (m * (hsmiU_clm I (-1) * c * hsmiU_clm I 1)) * hsmiU_clm I (-1) := by
        calc
          _ = hsmiU_clm I 1 * m * hsmiU_clm I (-1) * c * (hsmiU_clm I 1 * hsmiU_clm I (-1)) := by
            rw [hu1, mul_one]
          _ = _ := by simp only [mul_assoc]
      _ = hsmiU_clm I 1 * ((hsmiU_clm I (-1) * c * hsmiU_clm I 1) * m) * hsmiU_clm I (-1) := by
        rw [hmc]
      _ = (hsmiU_clm I 1 * hsmiU_clm I (-1)) * c * (hsmiU_clm I 1 * m * hsmiU_clm I (-1)) := by
        simp only [mul_assoc]
      _ = c * (hsmiU_clm I 1 * m * hsmiU_clm I (-1)) := by rw [hu1, one_mul]
  have hN_iff_M (a : H →L[ℂ] H) : a ∈ I.N ↔ hsmiU_clm I (-1) * a * hsmiU_clm I 1 ∈ I.M := by
    constructor
    · exact hN_to_M a
    · intro hm
      have h1 := hM_to_N _ hm
      have hu1 : hsmiU_clm I 1 * hsmiU_clm I (-1) = 1 := by
        rw [← hsmiU_clm_add, add_neg_cancel, hsmiU_clm_zero]
      have heq : hsmiU_clm I 1 * (hsmiU_clm I (-1) * a * hsmiU_clm I 1) * hsmiU_clm I (-1) = a := by
        calc
          _ = (hsmiU_clm I 1 * hsmiU_clm I (-1)) * a * (hsmiU_clm I 1 * hsmiU_clm I (-1)) := by
            simp only [mul_assoc]
          _ = a := by rw [hu1, one_mul, mul_one]
      rwa [heq] at h1
  refine ⟨hsmiU_hasPositiveGenerator I, hsmiU_clm_xi I, h_dilM, hsmiU_clm_dilate_N I,
    hJM_conj, hJN_conj, hsmiU_clm_cocycle I, ?_, hsmiU_clm_two I, hN_iff_M, ?_⟩
  · intro t
    have h := hsmiU_clm_intertwine I t
    have hu1 : hsmiU_clm I 1 * hsmiU_clm I (-1) = 1 := by
      rw [← hsmiU_clm_add, add_neg_cancel, hsmiU_clm_zero]
    calc
      I.modN.D.unitary t = I.modN.D.unitary t * (hsmiU_clm I 1 * hsmiU_clm I (-1)) := by
        rw [hu1, mul_one]
      _ = (I.modN.D.unitary t * hsmiU_clm I 1) * hsmiU_clm I (-1) := by rw [← mul_assoc]
      _ = (hsmiU_clm I 1 * I.modM.D.unitary t) * hsmiU_clm I (-1) := by rw [h]
  · intro s hs a ha
    let t : ℝ := -Real.log (1 + s) / (2 * Real.pi)
    have ht_nonpos : t ≤ 0 := by
      dsimp [t]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
      linarith [Real.log_nonneg (show 1 ≤ 1 + s by linarith)]
    have hexp_t : Real.exp (-2 * Real.pi * t) = 1 + s := by
      dsimp [t]
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      have h1 : -2 * Real.pi * (-Real.log (1 + s) / (2 * Real.pi)) = Real.log (1 + s) := by
        field_simp [hpi]
      rw [h1, Real.exp_log (by linarith)]
    let a' : H →L[ℂ] H := I.modM.sigma (-t) a
    have ha' : a' ∈ I.M := I.modM.modular_covariance (-t) a ha
    have hbN : hsmiU_clm I 1 * a' * hsmiU_clm I (-1) ∈ I.N := hM_to_N a' ha'
    have hcN : I.modM.sigma t (hsmiU_clm I 1 * a' * hsmiU_clm I (-1)) ∈ I.N :=
      I.half_sided_neg t ht_nonpos _ hbN
    have hc_eq : I.modM.sigma t (hsmiU_clm I 1 * a' * hsmiU_clm I (-1)) =
        hsmiU_clm I (1 + s) * a * hsmiU_clm I (-(1 + s)) := by
      have h1 : I.modM.D.unitary t * hsmiU_clm I 1 * I.modM.D.unitary (-t) =
          hsmiU_clm I (1 + s) := by
        rw [h_dilM, hexp_t, mul_one]
      have h2 : I.modM.D.unitary t * hsmiU_clm I (-1) * I.modM.D.unitary (-t) =
          hsmiU_clm I (-(1 + s)) := by
        rw [h_dilM, hexp_t, mul_neg, mul_one]
      have h3 : I.modM.sigma t a' = a := by
        dsimp [a']
        rw [← I.modM.sigma_add_time, add_neg_cancel]
        simp [StandardModularData.sigma, RealSpectralCalculus.unitary_zero]
      calc
        I.modM.sigma t (hsmiU_clm I 1 * a' * hsmiU_clm I (-1)) =
          (I.modM.D.unitary t * hsmiU_clm I 1 * I.modM.D.unitary (-t)) *
          (I.modM.sigma t a') *
          (I.modM.D.unitary t * hsmiU_clm I (-1) * I.modM.D.unitary (-t)) := by
          simp only [StandardModularData.sigma]
          calc
            I.modM.D.unitary t * (hsmiU_clm I 1 * a' * hsmiU_clm I (-1)) *
                I.modM.D.unitary (-t) =
              I.modM.D.unitary t * hsmiU_clm I 1 * 1 * a' * 1 * hsmiU_clm I (-1) *
                I.modM.D.unitary (-t) := by simp only [mul_assoc, mul_one]
            _ = I.modM.D.unitary t * hsmiU_clm I 1 *
                (I.modM.D.unitary (-t) * I.modM.D.unitary t) * a' *
                (I.modM.D.unitary (-t) * I.modM.D.unitary t) * hsmiU_clm I (-1) *
                I.modM.D.unitary (-t) := by rw [I.modM.D.unitary_neg_mul]
            _ = _ := by simp only [mul_assoc]
        _ = hsmiU_clm I (1 + s) * a * hsmiU_clm I (-(1 + s)) := by rw [h1, h2, h3]
    rw [hc_eq] at hcN
    have hM := hN_to_M _ hcN
    have hfinal : hsmiU_clm I (-1) * (hsmiU_clm I (1 + s) * a * hsmiU_clm I (-(1 + s))) *
        hsmiU_clm I 1 = hsmiU_clm I s * a * hsmiU_clm I (-s) := by
      calc
        _ = (hsmiU_clm I (-1) * hsmiU_clm I (1 + s)) * a *
            (hsmiU_clm I (-(1 + s)) * hsmiU_clm I 1) := by simp only [mul_assoc]
        _ = hsmiU_clm I s * a * hsmiU_clm I (-s) := by
          rw [← hsmiU_clm_add, ← hsmiU_clm_add, show (-1 : ℝ) + (1 + s) = s by ring,
            show -(1 + s) + 1 = -s by ring]
    rwa [hfinal] at hM

theorem araki_zsido_half_sided_modular_translation
    (I : HalfSidedModularInclusion H) :
    ∃! U : StronglyContUnitaryGroup H, IsBorchersTranslation I U :=
  ⟨hsmiU I, hsmiU_isBorchersTranslation I,
    fun _ hU' => borchersTranslation_unique I hU' (hsmiU_isBorchersTranslation I)⟩

end BorchersArakiZsidoMain

assert_pure_kernel HalfSidedModularInclusion
assert_pure_kernel HalfSidedModularInclusion.dataM
assert_pure_kernel HalfSidedModularInclusion.dataN
assert_pure_kernel HalfSidedModularInclusion.modM
assert_pure_kernel HalfSidedModularInclusion.modN
assert_pure_kernel HalfSidedModularInclusion.IsProper
assert_pure_kernel HasPositiveGenerator
assert_pure_kernel IsBorchersTranslation
assert_pure_kernel unitaryOpEquiv
assert_pure_kernel diagLeftMulVN
assert_pure_kernel nullRightShift
assert_pure_kernel wedgeNullShiftVN
assert_pure_kernel wedgeNullTranslationGroup
assert_pure_kernel wedgeNullShiftInclusion
assert_pure_kernel unitNullWedgeInclusion

assert_no_sorry standardModularData_J_eq
assert_no_sorry eq_of_modular_invariant_of_cyclic
assert_no_sorry HalfSidedModularInclusion.not_pos_half_sided_of_isProper
assert_no_sorry HalfSidedModularInclusion.eq_of_tracial
assert_no_sorry generator_inner_nonneg_of_hasPositiveGenerator
assert_no_sorry borchersTranslation_unique
assert_no_sorry borchersTranslation_nontrivial_of_isProper
assert_no_sorry halfSidedModularInclusion_of_borchersTranslation
assert_no_sorry modular_subalgebra_invariant_of_finiteDimensional
assert_no_sorry HalfSidedModularInclusion.eq_of_finiteDimensional_algebra
assert_no_sorry HalfSidedModularInclusion.eq_of_finiteDimensional_hilbert
assert_no_sorry no_proper_halfSidedModularInclusion_of_matrix_starAlgEquiv
assert_no_sorry no_proper_halfSidedModularInclusion_leftMulVN
assert_no_sorry borchers_dilation_fixes_eigenvector
assert_no_sorry borchers_dilation_trivial_of_dense_eigenvectors
assert_no_sorry borchers_dilation_trivial_of_normContinuous
assert_no_sorry borchers_dilation_trivial_of_finiteDimensional
assert_no_sorry borchers_dilation_trivial_of_tracial
assert_no_sorry twoLevel_proper_subalgebra_modular_invariant_witness
assert_no_sorry wedgeNullShiftInclusion_isProper
assert_no_sorry unitNullWedgeInclusion_nontrivial
assert_no_sorry wedgeNullTranslationGroup_hasPositiveGenerator
assert_no_sorry wedgeNullTranslationGroup_isBorchersTranslation
assert_no_sorry spatialShift_not_halfSided_neg
assert_no_sorry araki_zsido_half_sided_modular_translation

assert_pure_kernel standardModularData_J_eq
assert_pure_kernel eq_of_modular_invariant_of_cyclic
assert_pure_kernel HalfSidedModularInclusion.not_pos_half_sided_of_isProper
assert_pure_kernel HalfSidedModularInclusion.eq_of_tracial
assert_pure_kernel generator_inner_nonneg_of_hasPositiveGenerator
assert_pure_kernel borchersTranslation_unique
assert_pure_kernel borchersTranslation_nontrivial_of_isProper
assert_pure_kernel halfSidedModularInclusion_of_borchersTranslation
assert_pure_kernel modular_subalgebra_invariant_of_finiteDimensional
assert_pure_kernel HalfSidedModularInclusion.eq_of_finiteDimensional_algebra
assert_pure_kernel HalfSidedModularInclusion.eq_of_finiteDimensional_hilbert
assert_pure_kernel no_proper_halfSidedModularInclusion_of_matrix_starAlgEquiv
assert_pure_kernel no_proper_halfSidedModularInclusion_leftMulVN
assert_pure_kernel borchers_dilation_fixes_eigenvector
assert_pure_kernel borchers_dilation_trivial_of_dense_eigenvectors
assert_pure_kernel borchers_dilation_trivial_of_normContinuous
assert_pure_kernel borchers_dilation_trivial_of_finiteDimensional
assert_pure_kernel borchers_dilation_trivial_of_tracial
assert_pure_kernel twoLevel_proper_subalgebra_modular_invariant_witness
assert_pure_kernel wedgeNullShiftInclusion_isProper
assert_pure_kernel unitNullWedgeInclusion_nontrivial
assert_pure_kernel wedgeNullTranslationGroup_hasPositiveGenerator
assert_pure_kernel wedgeNullTranslationGroup_isBorchersTranslation
assert_pure_kernel spatialShift_not_halfSided_neg
assert_pure_kernel araki_zsido_half_sided_modular_translation

assert_statement_coupled standardModularData_J_eq [StandardModularData]
assert_statement_coupled eq_of_modular_invariant_of_cyclic
  [StandardModularData, StandardModularData.sigma]
assert_statement_coupled HalfSidedModularInclusion.not_pos_half_sided_of_isProper
  [HalfSidedModularInclusion, HalfSidedModularInclusion.IsProper, HalfSidedModularInclusion.modM]
assert_statement_coupled HalfSidedModularInclusion.eq_of_tracial
  [HalfSidedModularInclusion, HalfSidedModularInclusion.modM, StandardModularData.state]
assert_statement_coupled generator_inner_nonneg_of_hasPositiveGenerator
  [HasPositiveGenerator, StronglyContUnitaryGroup.generator]
assert_statement_coupled borchersTranslation_unique
  [HalfSidedModularInclusion, IsBorchersTranslation]
assert_statement_coupled borchersTranslation_nontrivial_of_isProper
  [HalfSidedModularInclusion, HalfSidedModularInclusion.IsProper, IsBorchersTranslation]
assert_statement_coupled halfSidedModularInclusion_of_borchersTranslation
  [HalfSidedModularInclusion, CyclicSeparatingData.toStandardModularData,
    conjVonNeumannAlgebra, unitaryOpEquiv]
assert_statement_coupled modular_subalgebra_invariant_of_finiteDimensional
  [StandardModularData, StandardModularData.sigma]
assert_statement_coupled HalfSidedModularInclusion.eq_of_finiteDimensional_algebra
  [HalfSidedModularInclusion]
assert_statement_coupled HalfSidedModularInclusion.eq_of_finiteDimensional_hilbert
  [HalfSidedModularInclusion]
assert_statement_coupled no_proper_halfSidedModularInclusion_of_matrix_starAlgEquiv
  [HalfSidedModularInclusion]
assert_statement_coupled no_proper_halfSidedModularInclusion_leftMulVN
  [HalfSidedModularInclusion, leftMulVN]
assert_statement_coupled borchers_dilation_fixes_eigenvector [StronglyContUnitaryGroup]
assert_statement_coupled borchers_dilation_trivial_of_dense_eigenvectors
  [StronglyContUnitaryGroup]
assert_statement_coupled borchers_dilation_trivial_of_normContinuous [StronglyContUnitaryGroup]
assert_statement_coupled borchers_dilation_trivial_of_finiteDimensional [StronglyContUnitaryGroup]
assert_statement_coupled borchers_dilation_trivial_of_tracial
  [StandardModularData, StandardModularData.state, StronglyContUnitaryGroup]
assert_statement_coupled twoLevel_proper_subalgebra_modular_invariant_witness
  [diagLeftMulVN, twoLevelModularData]
assert_statement_coupled wedgeNullShiftInclusion_isProper
  [wedgeNullShiftInclusion, HalfSidedModularInclusion.IsProper]
assert_statement_coupled unitNullWedgeInclusion_nontrivial
  [unitNullWedgeInclusion, HalfSidedModularInclusion.IsProper]
assert_statement_coupled wedgeNullTranslationGroup_hasPositiveGenerator
  [HasPositiveGenerator, wedgeNullTranslationGroup]
assert_statement_coupled wedgeNullTranslationGroup_isBorchersTranslation
  [IsBorchersTranslation, wedgeNullShiftInclusion, wedgeNullTranslationGroup]
assert_statement_coupled spatialShift_not_halfSided_neg
  [shiftedWedgeVN, wedgeVN, wedgeStandardModularData]
assert_statement_coupled araki_zsido_half_sided_modular_translation
  [HalfSidedModularInclusion, IsBorchersTranslation]

end

end PhysProof.Physics.QFT.HalfSidedModularTranslation
