import PhysProof.Analysis.ModularTheory.StoneBridge
import PhysProof.Analysis.ModularTheory.KMSModularFlowUniqueness
import PhysProof.Analysis.UnboundedOperator.BorelPVMBridge
import PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy
import PhysProof.Physics.QFT.FreeField.RelativeEntropyMonotonicity
import PhysProof.Physics.QFT.FreeField.FreeScalarWedgeNoDensityMatrix
import PhysProof.Physics.QFT.FreeField.FockJointSpectralMeasure
import PhysProof.Physics.QFT.FreeField.FockPoincareStrongContinuity
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel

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

theorem araki_zsido_half_sided_modular_translation
    (I : HalfSidedModularInclusion H) :
    ∃! U : StronglyContUnitaryGroup H, IsBorchersTranslation I U := by
  sorry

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

end

end PhysProof.Physics.QFT.HalfSidedModularTranslation
