import PhysProof.Physics.QFT.FreeField.ScalarJointSpectralConstruction
import PhysProof.Physics.QFT.FreeField.FockSpace
import PhysProof.Physics.QFT.FreeField.FockCyclicity
import PhysProof.Physics.QFT.FreeField.FockImplementerRigidity
import PhysProof.Physics.QFT.FreeField.FockIsometricIntertwiner
import PhysProof.Physics.QFT.FreeField.FockStrongContinuity
import PhysProof.Physics.QFT.FreeField.FockWeakMixing
import PhysProof.Physics.QFT.FreeField.FockSecondQuantization
import PhysProof.Physics.QFT.FreeField.MassShellLorentz
import PhysProof.Physics.QFT.FreeField.PoincareFourierAction
import PhysProof.Analysis.UnboundedOperator.WeightedPhaseWeakMixing
import PhysProof.Analysis.UnboundedOperator.PhaseMultiplicationOnL2
import PhysProof.Physics.QFT.FreeField.PoincareActionLaw
import PhysProof.Analysis.UnboundedOperator.CyclicCovariance
import PhysProof.Physics.QFT.Axioms.WightmanAxioms
import PhysProof.Foundations.PhysicalConstants
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Util.AssertNotAxiom
import PhysProof.Linter
import PhysProof.Analysis.UnboundedOperator.ClampedIntegral
import PhysProof.Analysis.SpectralTheory.BorelSpectralMeasure
import PhysProof.Analysis.Distribution.GraphRestrictionDensity
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Scalar Mass Shell — This module provides the acyclic pure-kernel foundation for the free massive scalar field of mass `m > 0` in `(3+1)` dimensions. -/

namespace PhysProof

noncomputable def massShell (_m : ℝ) (_hm : 0 < _m) : Set (EuclideanSpace ℝ (Fin 3)) :=
  Set.univ

noncomputable def onShellEnergy (m : ℝ) (_hm : 0 < m)
    (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt (‖p‖ ^ 2 + m ^ 2)

theorem onShellEnergy_pos (m : ℝ) (hm : 0 < m)
    (p : EuclideanSpace ℝ (Fin 3)) : 0 < onShellEnergy m hm p := by
  unfold onShellEnergy
  apply Real.sqrt_pos.mpr
  positivity

theorem onShellEnergy_contDiff (m : ℝ) (hm : 0 < m) :
    ContDiff ℝ ⊤ (onShellEnergy m hm) := by
  unfold onShellEnergy
  exact ContDiff.sqrt ((contDiff_norm_sq ℝ).add contDiff_const) (fun p => by positivity)

theorem onShellEnergy_sq (m : ℝ) (hm : 0 < m) (p : EuclideanSpace ℝ (Fin 3)) :
    onShellEnergy m hm p ^ 2 = ‖p‖ ^ 2 + m ^ 2 := by
  unfold onShellEnergy
  rw [Real.sq_sqrt (by positivity)]

theorem onShellEnergy_ge_mass (m : ℝ) (hm : 0 < m)
    (p : EuclideanSpace ℝ (Fin 3)) : m ≤ onShellEnergy m hm p := by
  unfold onShellEnergy
  calc m = Real.sqrt (m ^ 2) := by rw [Real.sqrt_sq hm.le]
    _ ≤ Real.sqrt (‖p‖ ^ 2 + m ^ 2) := by
        apply Real.sqrt_le_sqrt; linarith [sq_nonneg ‖p‖]

theorem onShellEnergy_zero (m : ℝ) (hm : 0 < m) :
    onShellEnergy m hm 0 = m := by
  unfold onShellEnergy
  simp [Real.sqrt_sq hm.le]

theorem onShellEnergy_eq_mass_iff (m : ℝ) (hm : 0 < m)
    (p : EuclideanSpace ℝ (Fin 3)) :
    onShellEnergy m hm p = m ↔ p = 0 := by
  constructor
  · intro h
    unfold onShellEnergy at h
    have hsq : ‖p‖ ^ 2 + m ^ 2 = m ^ 2 := by
      have : (Real.sqrt (‖p‖ ^ 2 + m ^ 2)) ^ 2 = m ^ 2 := by rw [h]
      rwa [Real.sq_sqrt (by positivity)] at this
    have : ‖p‖ ^ 2 = 0 := by linarith
    have : ‖p‖ = 0 := by nlinarith [norm_nonneg p]
    exact norm_eq_zero.mp this
  · intro h
    rw [h]
    exact onShellEnergy_zero m hm

theorem multiParticle_energy_bound (m : ℝ) (hm : 0 < m) (n : ℕ)
    (momenta : Fin n → EuclideanSpace ℝ (Fin 3)) :
    (n : ℝ) * m ≤ ∑ i, onShellEnergy m hm (momenta i) := by
  calc (n : ℝ) * m = ∑ _i : Fin n, m := by simp [Finset.sum_const]
    _ ≤ ∑ i, onShellEnergy m hm (momenta i) := by
        apply Finset.sum_le_sum
        intro i _
        exact onShellEnergy_ge_mass m hm (momenta i)

theorem massShellDensity_pos (m : ℝ) (hm : 0 < m) (p : EuclideanSpace ℝ (Fin 3)) :
    0 < 1 / (2 * onShellEnergy m hm p) := by
  apply div_pos one_pos
  exact mul_pos two_pos (onShellEnergy_pos m hm p)

noncomputable def massShellMeasure (m : ℝ) (hm : 0 < m) :
    MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3)) :=
  MeasureTheory.volume.withDensity
    (fun p => .ofReal (1 / (2 * onShellEnergy m hm p)))

theorem massShellDensity_le (m : ℝ) (hm : 0 < m) (p : EuclideanSpace ℝ (Fin 3)) :
    (1 / (2 * onShellEnergy m hm p)) ≤ 1 / (2 * m) := by
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  gcongr; unfold onShellEnergy
  calc m = Real.sqrt (m ^ 2) := by rw [Real.sqrt_sq (le_of_lt hm)]
    _ ≤ Real.sqrt (‖p‖ ^ 2 + m ^ 2) := by
        apply Real.sqrt_le_sqrt; linarith [sq_nonneg ‖p‖]

noncomputable instance massShellMeasure_sigmaFinite (m : ℝ) (hm : 0 < m) :
    MeasureTheory.SigmaFinite (massShellMeasure m hm) := by
  unfold massShellMeasure
  exact MeasureTheory.SigmaFinite.withDensity_ofReal _

theorem massShellMeasure_le_smul_volume (m : ℝ) (hm : 0 < m) :
    massShellMeasure m hm ≤ ENNReal.ofReal (1 / (2 * m)) • MeasureTheory.volume := by
  rw [← MeasureTheory.withDensity_const]
  apply MeasureTheory.withDensity_mono
  filter_upwards with p
  apply ENNReal.ofReal_le_ofReal
  exact massShellDensity_le m hm p

noncomputable instance massShellMeasure_hasTemperateGrowth (m : ℝ) (hm : 0 < m) :
    (massShellMeasure m hm).HasTemperateGrowth := by
  constructor
  obtain ⟨n, hn⟩ := (inferInstance : (MeasureTheory.volume :
    MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).HasTemperateGrowth).exists_integrable
  exact ⟨n, hn.of_measure_le_smul ENNReal.ofReal_ne_top
    (massShellMeasure_le_smul_volume m hm)⟩

noncomputable instance massShellMeasure_isOpenPosMeasure (m : ℝ) (hm : 0 < m) :
    (massShellMeasure m hm).IsOpenPosMeasure := by
  constructor
  intro U hU ⟨x₀, hx₀⟩
  unfold massShellMeasure
  rw [MeasureTheory.withDensity_apply _ hU.measurableSet]
  apply ne_of_gt
  set f := fun p => ENNReal.ofReal (1 / (2 * onShellEnergy m hm p))
  have hf_meas : Measurable f :=
    Measurable.ennreal_ofReal (measurable_const.div (measurable_const.mul
      (onShellEnergy_contDiff m hm).continuous.measurable))
  have hf_support : Function.support f = Set.univ := by
    ext p; simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (massShellDensity_pos m hm p))
  rw [MeasureTheory.setLIntegral_pos_iff hf_meas, hf_support, Set.univ_inter]
  exact hU.measure_pos MeasureTheory.volume ⟨x₀, hx₀⟩

noncomputable def massShellEmbed (m : ℝ) (hm : 0 < m) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4) :=
  fun p => (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun i =>
    match i with
    | 0 => onShellEnergy m hm p
    | ⟨n + 1, h⟩ => (WithLp.equiv 2 (Fin 3 → ℝ) p) ⟨n, Nat.lt_of_succ_lt_succ h⟩)

theorem massShellEmbed_continuous (m : ℝ) (hm : 0 < m) :
    Continuous (massShellEmbed m hm) := by
  unfold massShellEmbed
  apply continuous_induced_rng.mpr
  apply continuous_pi; intro i; fin_cases i
  · change Continuous (fun p : EuclideanSpace ℝ (Fin 3) => onShellEnergy m hm p)
    unfold onShellEnergy
    exact Real.continuous_sqrt.comp (continuous_norm.pow 2 |>.add continuous_const)
  all_goals {
    change Continuous (fun p : EuclideanSpace ℝ (Fin 3) => WithLp.ofLp p _)
    exact PiLp.continuous_apply 2 (fun (_ : Fin 3) => ℝ) _
  }

theorem massShellEmbed_contDiff (m : ℝ) (hm : 0 < m) :
    ContDiff ℝ ⊤ (massShellEmbed m hm) := by
  change ContDiff ℝ ⊤ (fun p =>
    (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun i =>
      match i with
      | 0 => onShellEnergy m hm p
      | ⟨n + 1, h⟩ => (EuclideanSpace.equiv (Fin 3) ℝ) p ⟨n, Nat.lt_of_succ_lt_succ h⟩))
  apply (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp
  apply contDiff_pi.mpr
  intro i; fin_cases i
  · exact onShellEnergy_contDiff m hm
  all_goals
    exact (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) _).comp
      (EuclideanSpace.equiv (Fin 3) ℝ).contDiff

noncomputable def toComplexSchwartz (f : SchwartzSpace4) :
    SchwartzMap (EuclideanSpace ℝ (Fin 4)) ℂ where
  toFun := Complex.ofRealCLM ∘ f
  smooth' := Complex.ofRealCLM.contDiff.comp f.smooth'
  decay' := by
    intro k n; rcases f.decay' k n with ⟨C, hC⟩
    refine ⟨‖Complex.ofRealCLM‖ * C, fun x => ?_⟩
    have hle : (↑n : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (Complex.ofRealCLM ∘ ⇑f) x‖
        ≤ ‖x‖ ^ k * (‖Complex.ofRealCLM‖ * ‖iteratedFDeriv ℝ n f x‖) := by
          gcongr; exact Complex.ofRealCLM.norm_iteratedFDeriv_comp_left f.smooth'.contDiffAt hle
      _ = ‖Complex.ofRealCLM‖ * (‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) := by ring
      _ ≤ ‖Complex.ofRealCLM‖ * C := by gcongr; exact hC x

noncomputable def massShellRestrictionFn (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    EuclideanSpace ℝ (Fin 3) → ℂ :=
  fun p => FourierTransform.fourierInv (toComplexSchwartz f) (massShellEmbed m hm p)

theorem massShellRestrictionFn_continuous (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    Continuous (massShellRestrictionFn m hm f) :=
  (FourierTransform.fourierInv (toComplexSchwartz f)).continuous.comp
    (massShellEmbed_continuous m hm)

set_option maxHeartbeats 800000 in
theorem massShellEmbed_norm_le (m : ℝ) (hm : 0 < m) (p : EuclideanSpace ℝ (Fin 3)) :
    ‖massShellEmbed m hm p‖ ≤ m + 2 * ‖p‖ := by
  suffices h : ‖massShellEmbed m hm p‖ ^ 2 ≤ (m + 2 * ‖p‖) ^ 2 by
    exact (abs_le.mp (abs_le_of_sq_le_sq h (by positivity))).2
  unfold massShellEmbed
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_four]
  change ‖onShellEnergy m hm p‖ ^ 2 + ‖p.ofLp 0‖ ^ 2 + ‖p.ofLp 1‖ ^ 2 + ‖p.ofLp 2‖ ^ 2 ≤
    (m + 2 * ‖p‖) ^ 2
  have hω_sq : ‖onShellEnergy m hm p‖ ^ 2 = ‖p‖ ^ 2 + m ^ 2 := by
    unfold onShellEnergy
    rw [Real.norm_of_nonneg (le_of_lt (Real.sqrt_pos.mpr (by positivity)))]
    rw [Real.sq_sqrt (by positivity)]
  rw [hω_sq]
  have hnorm_sq : ‖p‖ ^ 2 = ‖p.ofLp 0‖ ^ 2 + ‖p.ofLp 1‖ ^ 2 + ‖p.ofLp 2‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_three]
  nlinarith [norm_nonneg p]

set_option maxHeartbeats 800000 in
theorem massShellEmbed_norm_ge (m : ℝ) (hm : 0 < m) (p : EuclideanSpace ℝ (Fin 3)) :
    ‖p‖ ≤ ‖massShellEmbed m hm p‖ := by
  suffices h : ‖p‖ ^ 2 ≤ ‖massShellEmbed m hm p‖ ^ 2 by
    nlinarith [norm_nonneg p, norm_nonneg (massShellEmbed m hm p),
               sq_nonneg (‖massShellEmbed m hm p‖ - ‖p‖)]
  unfold massShellEmbed
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_three, Fin.sum_univ_four]
  change ‖p.ofLp 0‖ ^ 2 + ‖p.ofLp 1‖ ^ 2 + ‖p.ofLp 2‖ ^ 2 ≤
    ‖(onShellEnergy m hm p)‖ ^ 2 + ‖p.ofLp 0‖ ^ 2 + ‖p.ofLp 1‖ ^ 2 + ‖p.ofLp 2‖ ^ 2
  linarith [sq_nonneg ‖onShellEnergy m hm p‖]

theorem onShellEnergy_hasTemperateGrowth (m : ℝ) (hm : 0 < m) :
    Function.HasTemperateGrowth (onShellEnergy m hm) := by
  suffices heq : onShellEnergy m hm =
      fun p : EuclideanSpace ℝ (Fin 3) =>
        m * ((fun x : EuclideanSpace ℝ (Fin 3) =>
          (1 + ‖x‖ ^ 2) ^ ((1:ℝ)/2)) (m⁻¹ • p)) by
    rw [heq]
    have htg : Function.HasTemperateGrowth
        (fun p : EuclideanSpace ℝ (Fin 3) =>
          ((fun x : EuclideanSpace ℝ (Fin 3) =>
            (1 + ‖x‖ ^ 2) ^ ((1:ℝ)/2)) (m⁻¹ • p))) := by
      change Function.HasTemperateGrowth
        ((fun x : EuclideanSpace ℝ (Fin 3) => (1 + ‖x‖ ^ 2) ^ ((1:ℝ)/2)) ∘
          (fun p : EuclideanSpace ℝ (Fin 3) => m⁻¹ • p))
      exact (Function.hasTemperateGrowth_one_add_norm_sq_rpow _ (1/2)).comp
        ((m⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).hasTemperateGrowth)
    exact (Function.HasTemperateGrowth.const m).mul htg
  ext p
  simp only [onShellEnergy, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm.le)]
  rw [show ‖p‖ ^ 2 + m ^ 2 = m ^ 2 * (1 + (m⁻¹ * ‖p‖) ^ 2) from by
    rw [mul_pow, inv_pow]
    field_simp
    ring]
  rw [Real.sqrt_mul (by positivity : (0:ℝ) ≤ m ^ 2)]
  rw [Real.sqrt_sq hm.le]
  rw [Real.sqrt_eq_rpow]

theorem massShellEmbed_hasTemperateGrowth (m : ℝ) (hm : 0 < m) :
    Function.HasTemperateGrowth (massShellEmbed m hm) := by
  set spatial : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    { toFun := fun p => (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun i =>
        match i with
        | 0 => 0
        | ⟨n + 1, h⟩ => (WithLp.equiv 2 (Fin 3 → ℝ) p) ⟨n, Nat.lt_of_succ_lt_succ h⟩)
      map_add' := fun p q => by
        apply (WithLp.equiv 2 (Fin 4 → ℝ)).injective
        ext i; fin_cases i <;> simp [WithLp.equiv]
      map_smul' := fun c p => by
        apply (WithLp.equiv 2 (Fin 4 → ℝ)).injective
        ext i; fin_cases i <;> simp [WithLp.equiv]
      cont := by
        apply continuous_induced_rng.mpr
        apply continuous_pi; intro i; fin_cases i
        · exact continuous_const
        all_goals exact PiLp.continuous_apply 2 (fun (_ : Fin 3) => ℝ) _ } with spatial_def
  set e₀ : EuclideanSpace ℝ (Fin 4) :=
    (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun i =>
      match i with | 0 => 1 | _ => 0) with e₀_def
  have hdecomp : massShellEmbed m hm =
      fun p => spatial p + onShellEnergy m hm p • e₀ := by
    ext p i : 2
    fin_cases i <;>
      simp [massShellEmbed, spatial, e₀, onShellEnergy, WithLp.equiv]
  rw [hdecomp]
  exact spatial.hasTemperateGrowth.add
    ((onShellEnergy_hasTemperateGrowth m hm).smul (.const e₀))

theorem massShellEmbed_polynomialBound (m : ℝ) (hm : 0 < m) :
    ∃ (k : ℕ) (C : ℝ), ∀ p, ‖p‖ ≤ C * (1 + ‖massShellEmbed m hm p‖) ^ k := by
  refine ⟨1, 1, fun p => ?_⟩
  simp only [pow_one, one_mul]
  linarith [massShellEmbed_norm_ge m hm p, norm_nonneg p]

noncomputable def massShellRestrictionSchwartz (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ :=
  SchwartzMap.compCLM ℂ
    (massShellEmbed_hasTemperateGrowth m hm)
    (massShellEmbed_polynomialBound m hm)
    (FourierTransform.fourierInv (toComplexSchwartz f))

theorem massShellRestrictionSchwartz_eq (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (p : EuclideanSpace ℝ (Fin 3)) :
    massShellRestrictionSchwartz m hm f p = massShellRestrictionFn m hm f p := by
  simp [massShellRestrictionSchwartz, massShellRestrictionFn, SchwartzMap.compCLM_apply]

theorem poincareActTestFn_timeTranslation_apply (t : ℝ) (f : SchwartzSpace4)
    (x : EuclideanSpace ℝ (Fin 4)) :
    poincareActTestFn ((Pi.single 0 t : MinkowskiSpace), (1 : SL2C)) f x =
      f (x + -((WithLp.equiv 2 (Fin 4 → ℝ)).symm (Pi.single 0 t))) := by
  have h1 : ((sl2c_to_lorentz (1 : SL2C))⁻¹ : RestrictedLorentzGroup).val = 1 := by
    rw [map_one, inv_one, RestrictedLorentzGroup.one_val]
  change f.toFun _ = f _
  simp only [h1, Matrix.one_mulVec]
  congr 1

theorem inner_timeTranslation_massShellEmbed (m : ℝ) (hm : 0 < m) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) :
    @inner ℝ _ _ (-((WithLp.equiv 2 (Fin 4 → ℝ)).symm (Pi.single 0 t)))
        (massShellEmbed m hm p) = -(t * onShellEnergy m hm p) := by
  rw [inner_neg_left]
  congr 1
  simp only [Fin.isValue, WithLp.equiv_symm_apply, PiLp.toLp_single, massShellEmbed,
    WithLp.equiv_apply, PiLp.inner_apply, PiLp.single_apply, Fin.sum_univ_four, ↓reduceIte,
    one_ne_zero, Fin.zero_eta, inner_zero_left, add_zero, Fin.reduceEq, Fin.mk_one,
    Fin.reduceFinMk]
  exact (RCLike.inner_apply' (𝕜 := ℝ) t _).trans (by simp)

theorem massShellRestrictionFn_timeTranslation (m : ℝ) (hm : 0 < m) (t : ℝ)
    (f : SchwartzSpace4) (p : EuclideanSpace ℝ (Fin 3)) :
    massShellRestrictionFn m hm
        (poincareActTestFn ((Pi.single 0 t : MinkowskiSpace), (1 : SL2C)) f) p =
      Complex.exp (Complex.I * ((2 * Real.pi * t * onShellEnergy m hm p : ℝ) : ℂ)) *
        massShellRestrictionFn m hm f p := by
  set a' : EuclideanSpace ℝ (Fin 4) := -((WithLp.equiv 2 (Fin 4 → ℝ)).symm (Pi.single 0 t))
  have hfun : (⇑(toComplexSchwartz
      (poincareActTestFn ((Pi.single 0 t : MinkowskiSpace), (1 : SL2C)) f)) :
      EuclideanSpace ℝ (Fin 4) → ℂ) = (⇑(toComplexSchwartz f)) ∘ fun v => v + a' := by
    funext x
    change (Complex.ofRealCLM ∘
        ⇑(poincareActTestFn ((Pi.single 0 t : MinkowskiSpace), (1 : SL2C)) f)) x =
      (Complex.ofRealCLM ∘ ⇑f) (x + a')
    simp only [Function.comp_apply, poincareActTestFn_timeTranslation_apply]
    rfl
  unfold massShellRestrictionFn
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe, hfun]
  have hshift := VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
    (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 4)))
    (-innerₗ (EuclideanSpace ℝ (Fin 4))) (⇑(toComplexSchwartz f)) a'
  change VectorFourier.fourierIntegral _ _ _ _ _ = _
  rw [hshift]
  simp only [LinearMap.neg_apply, innerₗ_apply_apply]
  rw [inner_timeTranslation_massShellEmbed, Circle.smul_def, Real.fourierChar_apply,
    smul_eq_mul]
  congr 2
  push_cast
  ring

theorem massShellRestrictionFn_coordinateTranslation (m : ℝ) (hm : 0 < m)
    (μ : Fin 4) (t : ℝ) (f : SchwartzSpace4) (p : EuclideanSpace ℝ (Fin 3)) :
    massShellRestrictionFn m hm
        (poincareActTestFn ((Pi.single μ t : MinkowskiSpace), (1 : SL2C)) f) p =
      Complex.exp (Complex.I * ((t * (2 * Real.pi * massShellEmbed m hm p μ) : ℝ) : ℂ)) *
        massShellRestrictionFn m hm f p := by
  set a' : EuclideanSpace ℝ (Fin 4) := -((WithLp.equiv 2 (Fin 4 → ℝ)).symm (Pi.single μ t))
  have hfun : (⇑(toComplexSchwartz
      (poincareActTestFn ((Pi.single μ t : MinkowskiSpace), (1 : SL2C)) f)) :
      EuclideanSpace ℝ (Fin 4) → ℂ) = (⇑(toComplexSchwartz f)) ∘ fun v => v + a' := by
    funext x
    change (Complex.ofRealCLM ∘
        ⇑(poincareActTestFn ((Pi.single μ t : MinkowskiSpace), (1 : SL2C)) f)) x =
      (Complex.ofRealCLM ∘ ⇑f) (x + a')
    simp only [Function.comp_apply, poincareActTestFn_translation_apply]
    congr 1
  have hinner : inner ℝ a' (massShellEmbed m hm p) =
      -(t * massShellEmbed m hm p μ) := by
    rw [show a' = -((WithLp.equiv 2 (Fin 4 → ℝ)).symm (Pi.single μ t)) from rfl,
      inner_neg_left]
    simp only [WithLp.equiv_symm_apply, PiLp.toLp_single]
    exact congrArg Neg.neg (by
      simpa only [conj_trivial] using
        EuclideanSpace.inner_single_left μ t (massShellEmbed m hm p))
  unfold massShellRestrictionFn
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe, hfun]
  have hshift := VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
    (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 4)))
    (-innerₗ (EuclideanSpace ℝ (Fin 4))) (⇑(toComplexSchwartz f)) a'
  change VectorFourier.fourierIntegral _ _ _ _ _ = _
  rw [hshift]
  simp only [LinearMap.neg_apply, innerₗ_apply_apply]
  rw [hinner, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  congr 2
  push_cast
  ring

assert_pure_kernel massShellRestrictionFn_coordinateTranslation

noncomputable def OneParticleSpace (_m : ℝ) (_hm : 0 < _m) : Type :=
  MeasureTheory.Lp ℂ 2 (massShellMeasure _m _hm)

noncomputable instance (m : ℝ) (hm : 0 < m) :
    NormedAddCommGroup (OneParticleSpace m hm) := by
  unfold OneParticleSpace
  exact inferInstance

noncomputable instance (m : ℝ) (hm : 0 < m) :
    InnerProductSpace ℂ (OneParticleSpace m hm) := by
  unfold OneParticleSpace
  exact MeasureTheory.L2.innerProductSpace

noncomputable instance (m : ℝ) (hm : 0 < m) :
    CompleteSpace (OneParticleSpace m hm) := by
  unfold OneParticleSpace
  exact MeasureTheory.Lp.instCompleteSpace

noncomputable instance (m : ℝ) (hm : 0 < m) :
    Star (OneParticleSpace m hm) := by
  unfold OneParticleSpace
  exact inferInstance

noncomputable instance (m : ℝ) (hm : 0 < m) :
    InvolutiveStar (OneParticleSpace m hm) := by
  unfold OneParticleSpace
  exact inferInstance

theorem OneParticleSpace.secondCountableTopology (m : ℝ) (hm : 0 < m) :
    SecondCountableTopology (OneParticleSpace m hm) := by
  unfold OneParticleSpace
  haveI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  exact MeasureTheory.Lp.SecondCountableTopology

noncomputable instance (m : ℝ) (hm : 0 < m) :
    SecondCountableTopology (OneParticleSpace m hm) :=
  OneParticleSpace.secondCountableTopology m hm

theorem OneParticleSpace.separableSpace (m : ℝ) (hm : 0 < m) :
    TopologicalSpace.SeparableSpace (OneParticleSpace m hm) :=
  TopologicalSpace.SecondCountableTopology.to_separableSpace

noncomputable instance (m : ℝ) (hm : 0 < m) :
    TopologicalSpace.SeparableSpace (OneParticleSpace m hm) :=
  OneParticleSpace.separableSpace m hm

example (m : ℝ) (hm : 0 < m) : TopologicalSpace.SeparableSpace (OneParticleSpace m hm) :=
  inferInstance
example (m : ℝ) (hm : 0 < m) : SecondCountableTopology (OneParticleSpace m hm) :=
  inferInstance
example (m : ℝ) (hm : 0 < m) :
    @TopologicalSpace.SeparableSpace (OneParticleSpace m hm)
      (@UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
        (@SeminormedAddCommGroup.toPseudoMetricSpace _
          (@NormedAddCommGroup.toSeminormedAddCommGroup _ inferInstance)))) :=
  inferInstance

assert_no_sorry OneParticleSpace.secondCountableTopology
assert_no_sorry OneParticleSpace.separableSpace
assert_pure_kernel OneParticleSpace.secondCountableTopology
assert_pure_kernel OneParticleSpace.separableSpace

noncomputable def ScalarFockSpace (m : ℝ) (hm : 0 < m) : Type :=
  BoseFockSpace (OneParticleSpace m hm)

noncomputable instance (m : ℝ) (hm : 0 < m) :
    NormedAddCommGroup (ScalarFockSpace m hm) :=
  BoseFockSpace.instNormedAddCommGroup (OneParticleSpace m hm)

noncomputable instance (m : ℝ) (hm : 0 < m) :
    InnerProductSpace ℂ (ScalarFockSpace m hm) :=
  BoseFockSpace.instInnerProductSpace (OneParticleSpace m hm)

noncomputable instance (m : ℝ) (hm : 0 < m) :
    CompleteSpace (ScalarFockSpace m hm) :=
  BoseFockSpace.instCompleteSpace (OneParticleSpace m hm)

theorem massShellRestrictionFn_memLp (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    MeasureTheory.MemLp (massShellRestrictionFn m hm f) 2 (massShellMeasure m hm) := by
  set g := massShellRestrictionSchwartz m hm f with hg_def
  have heq : ⇑g = massShellRestrictionFn m hm f := by
    ext p; exact massShellRestrictionSchwartz_eq m hm f p
  rw [← heq]
  exact g.memLp 2 (by norm_num) (massShellMeasure m hm)

noncomputable def massShellRestriction (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) :
    OneParticleSpace m hm :=
  (massShellRestrictionFn_memLp m hm f).toLp (massShellRestrictionFn m hm f)

noncomputable def massShellCoordinateFrequency (m : ℝ) (hm : 0 < m) (μ : Fin 4)
    (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  2 * Real.pi * massShellEmbed m hm p μ

theorem massShellCoordinateFrequency_measurable (m : ℝ) (hm : 0 < m) (μ : Fin 4) :
    Measurable (massShellCoordinateFrequency m hm μ) :=
  (continuous_const.mul ((EuclideanSpace.proj μ).continuous.comp
    (massShellEmbed_continuous m hm))).measurable

theorem massShellCoordinateFrequency_spatial (m : ℝ) (hm : 0 < m) (i : Fin 3) :
    massShellCoordinateFrequency m hm i.succ =
      (fun p => 2 * Real.pi * inner ℝ p (EuclideanSpace.single i 1)) := by
  funext p
  change 2 * Real.pi * p i = 2 * Real.pi * inner ℝ p (EuclideanSpace.single i 1)
  congr 1
  simpa only [one_mul, conj_trivial] using (EuclideanSpace.inner_single_right i 1 p).symm

assert_pure_kernel massShellCoordinateFrequency_spatial

theorem massShellRestriction_coordinateTranslation_eq_phaseL2
    (m : ℝ) (hm : 0 < m) (μ : Fin 4) (t : ℝ) (f : SchwartzSpace4) :
    (massShellRestriction m hm
      (poincareActTestFn ((Pi.single μ t : MinkowskiSpace), (1 : SL2C)) f) :
        MeasureTheory.Lp ℂ 2 (massShellMeasure m hm)) =
      UnboundedOperator.phaseL2 (massShellCoordinateFrequency m hm μ)
        (massShellCoordinateFrequency_measurable m hm μ) t (massShellRestriction m hm f) := by
  let u : MeasureTheory.Lp ℂ 2 (massShellMeasure m hm) := massShellRestriction m hm f
  let v : MeasureTheory.Lp ℂ 2 (massShellMeasure m hm) := massShellRestriction m hm
    (poincareActTestFn ((Pi.single μ t : MinkowskiSpace), (1 : SL2C)) f)
  change v = UnboundedOperator.phaseL2 _ _ t u
  apply UnboundedOperator.eq_phaseL2_of_ae
  filter_upwards [(massShellRestrictionFn_memLp m hm
    (poincareActTestFn ((Pi.single μ t : MinkowskiSpace), (1 : SL2C)) f)).coeFn_toLp,
    (massShellRestrictionFn_memLp m hm f).coeFn_toLp] with p htrans hf
  change v p = massShellRestrictionFn m hm
    (poincareActTestFn ((Pi.single μ t : MinkowskiSpace), (1 : SL2C)) f) p at htrans
  change u p = massShellRestrictionFn m hm f p at hf
  rw [htrans, hf]
  exact massShellRestrictionFn_coordinateTranslation m hm μ t f p

assert_pure_kernel massShellCoordinateFrequency_measurable
assert_pure_kernel massShellRestriction_coordinateTranslation_eq_phaseL2

theorem massShellRestriction_spatialTranslation_weakMixing (m : ℝ) (hm : 0 < m)
    (i : Fin 3) (f g : SchwartzSpace4) :
    Filter.Tendsto (fun t : ℝ => inner ℂ (massShellRestriction m hm f)
      (massShellRestriction m hm
        (poincareActTestFn ((Pi.single i.succ t : MinkowskiSpace), (1 : SL2C)) g)))
      Filter.atTop (nhds 0) := by
  let ρ (p : EuclideanSpace ℝ (Fin 3)) := ENNReal.ofReal (1 / (2 * onShellEnergy m hm p))
  have hρ : Measurable ρ :=
    Measurable.ennreal_ofReal (measurable_const.div (measurable_const.mul
      (onShellEnergy_contDiff m hm).continuous.measurable))
  have hfinite : ∀ᵐ p ∂MeasureTheory.volume, ρ p < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have he : EuclideanSpace.single i (1 : ℝ) ≠ 0 := by simp
  let u : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume.withDensity ρ) :=
    massShellRestriction m hm f
  let v : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume.withDensity ρ) :=
    massShellRestriction m hm g
  have h := UnboundedOperator.tendsto_inner_phaseL2_atTop ρ hρ hfinite
    (EuclideanSpace.single i 1) he u v
  have hphase (t : ℝ) :
      (massShellRestriction m hm
        (poincareActTestFn ((Pi.single i.succ t : MinkowskiSpace), (1 : SL2C)) g) :
          MeasureTheory.Lp ℂ 2 (massShellMeasure m hm)) =
        UnboundedOperator.phaseL2 (fun p => 2 * Real.pi *
          inner ℝ p (EuclideanSpace.single i 1)) (by fun_prop) t v := by
    have hphase := massShellRestriction_coordinateTranslation_eq_phaseL2 m hm i.succ t g
    simp only [massShellCoordinateFrequency_spatial] at hphase
    exact hphase
  change Filter.Tendsto (fun t : ℝ => inner ℂ u
    (massShellRestriction m hm
      (poincareActTestFn ((Pi.single i.succ t : MinkowskiSpace), (1 : SL2C)) g) :
        MeasureTheory.Lp ℂ 2 (massShellMeasure m hm))) _ _
  simp_rw [hphase]
  exact h

assert_pure_kernel massShellRestriction_spatialTranslation_weakMixing

theorem massShellRestriction_coordinateTranslation_continuous (m : ℝ) (hm : 0 < m)
    (μ : Fin 4) (f : SchwartzSpace4) :
    Continuous (fun t : ℝ => massShellRestriction m hm
      (poincareActTestFn ((Pi.single μ t : MinkowskiSpace), (1 : SL2C)) f)) := by
  let ω (p : EuclideanSpace ℝ (Fin 3)) := 2 * Real.pi * massShellEmbed m hm p μ
  have hω : Measurable ω :=
    (continuous_const.mul ((EuclideanSpace.proj μ).continuous.comp
      (massShellEmbed_continuous m hm))).measurable
  let u : MeasureTheory.Lp ℂ 2 (massShellMeasure m hm) := massShellRestriction m hm f
  let v (t : ℝ) : MeasureTheory.Lp ℂ 2 (massShellMeasure m hm) := massShellRestriction m hm
    (poincareActTestFn ((Pi.single μ t : MinkowskiSpace), (1 : SL2C)) f)
  change Continuous v
  apply UnboundedOperator.continuous_of_phase_relation ω hω u v
  intro t
  filter_upwards [(massShellRestrictionFn_memLp m hm
    (poincareActTestFn ((Pi.single μ t : MinkowskiSpace), (1 : SL2C)) f)).coeFn_toLp,
    (massShellRestrictionFn_memLp m hm f).coeFn_toLp] with p htrans hf
  change v t p = massShellRestrictionFn m hm
    (poincareActTestFn ((Pi.single μ t : MinkowskiSpace), (1 : SL2C)) f) p at htrans
  change u p = massShellRestrictionFn m hm f p at hf
  rw [htrans, hf]
  exact massShellRestrictionFn_coordinateTranslation m hm μ t f p

assert_pure_kernel massShellRestriction_coordinateTranslation_continuous

open scoped ContDiff

noncomputable def massShellCoordinates :
    EuclideanSpace ℝ (Fin 4) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (x 0, WithLp.toLp 2 (fun i : Fin 3 => x i.succ))
      invFun := fun z => WithLp.toLp 2 (Fin.cons z.1 (WithLp.ofLp z.2))
      left_inv := by
        intro x
        ext i
        refine Fin.cases ?_ (fun j => ?_) i <;> rfl
      right_inv := by intro z; rfl
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

@[simp] theorem massShellCoordinates_embed (m : ℝ) (hm : 0 < m)
    (p : EuclideanSpace ℝ (Fin 3)) :
    massShellCoordinates (massShellEmbed m hm p) = (onShellEnergy m hm p, p) := by
  rfl

theorem exists_schwartz_massShell_extension (m : ℝ) (hm : 0 < m)
    (g : EuclideanSpace ℝ (Fin 3) → ℂ) (hg : HasCompactSupport g)
    (hgs : ContDiff ℝ ∞ g) :
    ∃ F : SchwartzMap (EuclideanSpace ℝ (Fin 4)) ℂ,
      ∀ p, F (massShellEmbed m hm p) = g p := by
  obtain ⟨F, hF⟩ := GraphRestrictionDensity.exists_schwartz_extension
    (onShellEnergy m hm) (onShellEnergy_contDiff m hm).continuous g hg hgs
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ massShellCoordinates F, ?_⟩
  intro p
  change F (massShellCoordinates (massShellEmbed m hm p)) = g p
  rw [massShellCoordinates_embed]
  exact hF p

theorem exists_real_massShellRestrictionFn_decomposition (m : ℝ) (hm : 0 < m)
    (g : EuclideanSpace ℝ (Fin 3) → ℂ) (hg : HasCompactSupport g)
    (hgs : ContDiff ℝ ∞ g) :
    ∃ f₁ f₂ : SchwartzSpace4, ∀ p,
      massShellRestrictionFn m hm f₁ p + Complex.I * massShellRestrictionFn m hm f₂ p = g p := by
  obtain ⟨F, hF⟩ := exists_schwartz_massShell_extension m hm g hg hgs
  let f := FourierTransform.fourier F
  let f₁ : SchwartzSpace4 := SchwartzMap.postcompCLM Complex.reCLM f
  let f₂ : SchwartzSpace4 := SchwartzMap.postcompCLM Complex.imCLM f
  have hdecomp : f = toComplexSchwartz f₁ + Complex.I • toComplexSchwartz f₂ := by
    change f = f₁.postcompCLM Complex.ofRealCLM + Complex.I • f₂.postcompCLM Complex.ofRealCLM
    ext x
    simp only [SchwartzMap.add_apply, SchwartzMap.postcompCLM_apply,
      Complex.ofRealCLM_apply, SchwartzMap.smul_apply, smul_eq_mul]
    rw [mul_comm]
    exact (Complex.re_add_im (f x)).symm
  have hInv : FourierTransform.fourierInv (toComplexSchwartz f₁) +
      Complex.I • FourierTransform.fourierInv (toComplexSchwartz f₂) = F := by
    rw [← FourierTransform.fourierInv_smul, ← FourierTransform.fourierInv_add, ← hdecomp]
    exact FourierTransform.fourierInv_fourier_eq F
  refine ⟨f₁, f₂, fun p => ?_⟩
  have h := congr_fun (congr_arg SchwartzMap.toFun hInv) (massShellEmbed m hm p)
  change massShellRestrictionFn m hm f₁ p +
    Complex.I * massShellRestrictionFn m hm f₂ p = F (massShellEmbed m hm p) at h
  exact h.trans (hF p)

noncomputable instance massShellMeasure_isFiniteMeasureOnCompacts (m : ℝ) (hm : 0 < m) :
    MeasureTheory.IsFiniteMeasureOnCompacts (massShellMeasure m hm) := by
  letI := MeasureTheory.IsFiniteMeasureOnCompacts.smul
    (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3)))
    (c := ENNReal.ofReal (1 / (2 * m))) ENNReal.ofReal_ne_top
  constructor
  intro K hK
  exact lt_of_le_of_lt (massShellMeasure_le_smul_volume m hm K) hK.measure_lt_top

theorem mem_span_massShellRestriction_of_compact_smooth (m : ℝ) (hm : 0 < m)
    (ψ : MeasureTheory.Lp ℂ 2 (massShellMeasure m hm))
    (g : EuclideanSpace ℝ (Fin 3) → ℂ)
    (hψ : ⇑ψ =ᵐ[massShellMeasure m hm] g)
    (hg : HasCompactSupport g) (hgs : ContDiff ℝ ∞ g) :
    ψ ∈ Submodule.span ℂ (Set.range (massShellRestriction m hm)) := by
  obtain ⟨f₁, f₂, hf⟩ := exists_real_massShellRestrictionFn_decomposition m hm g hg hgs
  let u₁ : MeasureTheory.Lp ℂ 2 (massShellMeasure m hm) := massShellRestriction m hm f₁
  let u₂ : MeasureTheory.Lp ℂ 2 (massShellMeasure m hm) := massShellRestriction m hm f₂
  have heq : ψ = massShellRestriction m hm f₁ + Complex.I • massShellRestriction m hm f₂ := by
    change ψ = u₁ + Complex.I • u₂
    apply MeasureTheory.Lp.ext
    filter_upwards [hψ, MeasureTheory.Lp.coeFn_add u₁ (Complex.I • u₂),
      MeasureTheory.Lp.coeFn_smul Complex.I u₂,
      (massShellRestrictionFn_memLp m hm f₁).coeFn_toLp,
      (massShellRestrictionFn_memLp m hm f₂).coeFn_toLp] with p hψp hadd hsmul h₁ h₂
    change u₁ p = massShellRestrictionFn m hm f₁ p at h₁
    change u₂ p = massShellRestrictionFn m hm f₂ p at h₂
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hsmul
    calc
      ψ p = g p := hψp
      _ = massShellRestrictionFn m hm f₁ p + Complex.I *
        massShellRestrictionFn m hm f₂ p := (hf p).symm
      _ = u₁ p + Complex.I * u₂ p := by rw [h₁, h₂]
      _ = u₁ p + (Complex.I • u₂) p := by rw [hsmul]
      _ = (u₁ + Complex.I • u₂) p := hadd.symm
  rw [heq]
  let S : Submodule ℂ (OneParticleSpace m hm) :=
    Submodule.span ℂ (Set.range (massShellRestriction m hm))
  have h₁ : massShellRestriction m hm f₁ ∈ S := Submodule.subset_span ⟨f₁, rfl⟩
  have h₂ : massShellRestriction m hm f₂ ∈ S := Submodule.subset_span ⟨f₂, rfl⟩
  exact S.add_mem h₁ (S.smul_mem Complex.I h₂)

theorem massShellRestriction_dense_span (m : ℝ) (hm : 0 < m) :
    (Submodule.span ℂ (Set.range (massShellRestriction m hm))).topologicalClosure = ⊤ := by
  apply Submodule.dense_iff_topologicalClosure_eq_top.mp
  have hd := MeasureTheory.Lp.dense_hasCompactSupport_contDiff
    (μ := massShellMeasure m hm) (F := ℂ) (p := 2) (by norm_num)
  apply hd.mono
  intro ψ hψ
  obtain ⟨g, hψg, hg, hgs⟩ := hψ
  exact mem_span_massShellRestriction_of_compact_smooth m hm ψ g hψg hg hgs

theorem massShellRestriction_ext (m : ℝ) (hm : 0 < m)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T S : OneParticleSpace m hm →L[ℂ] E}
    (h : ∀ f : SchwartzSpace4, T (massShellRestriction m hm f) =
      S (massShellRestriction m hm f)) : T = S := by
  apply ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr (massShellRestriction_dense_span m hm))
  rintro _ ⟨f, rfl⟩
  exact h f

noncomputable def segalFieldFn (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    ScalarFockSpace m hm → ScalarFockSpace m hm :=
  fun Ψ =>
    BoseFockSpace.annihilation (OneParticleSpace m hm) (massShellRestriction m hm f) Ψ +
    BoseFockSpace.creation (OneParticleSpace m hm)
      (massShellRestriction m hm f) Ψ

noncomputable def scalarFPDomain (m : ℝ) (hm : 0 < m) : Submodule ℂ (ScalarFockSpace m hm) :=
  BoseFockSpace.finiteParticle (OneParticleSpace m hm)

theorem segalFieldFn_mem_fp (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    {Ψ : ScalarFockSpace m hm} (hΨ : Ψ ∈ scalarFPDomain m hm) :
    segalFieldFn m hm f Ψ ∈ scalarFPDomain m hm :=
  Submodule.add_mem _
    (BoseFockSpace.annihilation_mem_finiteParticle _ _ hΨ)
    (BoseFockSpace.creation_mem_finiteParticle _ _ hΨ)

private lemma exists_schwartz_ne_zero_at (x₀ : EuclideanSpace ℝ (Fin 4)) :
    ∃ h : SchwartzMap (EuclideanSpace ℝ (Fin 4)) ℂ, h x₀ ≠ 0 := by
  obtain ⟨g, _, hg_compact, hg_smooth, _, hg_one⟩ :=
    exists_contDiff_tsupport_subset (s := Set.univ) (x := x₀) (n := ⊤) (by exact Filter.univ_mem)
  refine ⟨(hg_compact.toSchwartzMap hg_smooth).postcompCLM Complex.ofRealCLM, ?_⟩
  simp only [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply]
  change ¬(Complex.ofReal (g x₀) = 0); rw [hg_one]
  exact Complex.ofReal_ne_zero.mpr one_ne_zero

private lemma massShellRestriction_ne_zero_of_fn_ne_zero (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (p₀ : EuclideanSpace ℝ (Fin 3)) (hp₀ : massShellRestrictionFn m hm f p₀ ≠ 0) :
    massShellRestriction m hm f ≠ 0 := by
  intro heq; apply hp₀
  have hcont := massShellRestrictionFn_continuous m hm f
  have hae : massShellRestrictionFn m hm f =ᵐ[massShellMeasure m hm] 0 := by
    have h1 := MeasureTheory.MemLp.coeFn_toLp (massShellRestrictionFn_memLp m hm f)
    have h2 : (massShellRestriction m hm f :
        MeasureTheory.Lp ℂ 2 (massShellMeasure m hm)) = 0 := heq
    change (MeasureTheory.MemLp.toLp _ _) = 0 at h2
    rw [h2] at h1
    exact h1.symm.trans (MeasureTheory.Lp.coeFn_zero _ _ _)
  exact congr_fun
    ((Continuous.ae_eq_iff_eq (massShellMeasure m hm) hcont continuous_const).mp hae) p₀

theorem massShellRestriction_nonzero (m : ℝ) (hm : 0 < m) :
    ∃ f : SchwartzSpace4, massShellRestriction m hm f ≠ 0 := by
  obtain ⟨h, hh⟩ := exists_schwartz_ne_zero_at (massShellEmbed m hm 0)
  set g := FourierTransform.fourier h
  set g_re : SchwartzSpace4 := SchwartzMap.postcompCLM Complex.reCLM g
  set g_im : SchwartzSpace4 := SchwartzMap.postcompCLM Complex.imCLM g
  set a := toComplexSchwartz g_re
  set b := toComplexSchwartz g_im
  have hdecomp : g = a + Complex.I • b := by
    change g = g_re.postcompCLM Complex.ofRealCLM + Complex.I • g_im.postcompCLM Complex.ofRealCLM
    ext x; simp [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply]
    rw [mul_comm]; exact (Complex.re_add_im (g x)).symm
  have hFg : FourierTransform.fourierInv a + Complex.I • FourierTransform.fourierInv b = h := by
    have h1 : FourierTransform.fourierInv g = h := FourierTransform.fourierInv_fourier_eq h
    have h2 : FourierTransform.fourierInv g =
        FourierTransform.fourierInv a + Complex.I • FourierTransform.fourierInv b := by
      conv_lhs => rw [hdecomp]
      rw [FourierTransform.fourierInv_add, FourierTransform.fourierInv_smul]
    rw [← h1, h2]
  have heval : (FourierTransform.fourierInv a) (massShellEmbed m hm 0) +
      Complex.I * (FourierTransform.fourierInv b) (massShellEmbed m hm 0) =
      h (massShellEmbed m hm 0) := by
    have := congr_fun (congr_arg SchwartzMap.toFun hFg) (massShellEmbed m hm 0)
    change (FourierTransform.fourierInv a) (massShellEmbed m hm 0) +
      Complex.I • (FourierTransform.fourierInv b) (massShellEmbed m hm 0) =
      h (massShellEmbed m hm 0) at this
    simpa only [smul_eq_mul] using this
  by_cases hre : (FourierTransform.fourierInv a) (massShellEmbed m hm 0) ≠ 0
  · exact ⟨g_re, massShellRestriction_ne_zero_of_fn_ne_zero m hm g_re 0 hre⟩
  · push_neg at hre
    have him : (FourierTransform.fourierInv b) (massShellEmbed m hm 0) ≠ 0 := fun h0 =>
      hh (by rw [← heval, hre, h0, mul_zero, zero_add])
    exact ⟨g_im, massShellRestriction_ne_zero_of_fn_ne_zero m hm g_im 0 him⟩

theorem segalFieldFn_vacuum (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    segalFieldFn m hm f (BoseFockSpace.vacuum (OneParticleSpace m hm)) =
    BoseFockSpace.creation (OneParticleSpace m hm)
      (massShellRestriction m hm f)
      (BoseFockSpace.vacuum (OneParticleSpace m hm)) := by
  exact BoseFockSpace.segalField_vacuum (massShellRestriction m hm f)

theorem toComplexSchwartz_zero :
    toComplexSchwartz (0 : SchwartzSpace4) = 0 := by
  ext x
  change Complex.ofRealCLM ((0 : SchwartzSpace4) x) = 0
  simp

theorem toComplexSchwartz_add (f g : SchwartzSpace4) :
    toComplexSchwartz (f + g) = toComplexSchwartz f + toComplexSchwartz g := by
  ext x
  change Complex.ofRealCLM ((f + g) x) =
    Complex.ofRealCLM (f x) + Complex.ofRealCLM (g x)
  simp

theorem toComplexSchwartz_neg (f : SchwartzSpace4) :
    toComplexSchwartz (-f) = -toComplexSchwartz f := by
  ext x
  change Complex.ofRealCLM ((-f) x) = -Complex.ofRealCLM (f x)
  simp

theorem toComplexSchwartz_sub (f g : SchwartzSpace4) :
    toComplexSchwartz (f - g) = toComplexSchwartz f - toComplexSchwartz g := by
  ext x
  change Complex.ofRealCLM ((f - g) x) =
    Complex.ofRealCLM (f x) - Complex.ofRealCLM (g x)
  simp

theorem toComplexSchwartz_smul (r : ℝ) (f : SchwartzSpace4) :
    toComplexSchwartz (r • f) = (r : ℂ) • toComplexSchwartz f := by
  ext x
  change Complex.ofRealCLM ((r • f) x) = (r : ℂ) * Complex.ofRealCLM (f x)
  simp

theorem massShellRestrictionFn_zero (m : ℝ) (hm : 0 < m) :
    massShellRestrictionFn m hm (0 : SchwartzSpace4) = 0 := by
  ext p
  simp [massShellRestrictionFn, toComplexSchwartz_zero]

theorem massShellRestrictionFn_add (m : ℝ) (hm : 0 < m) (f g : SchwartzSpace4) :
    massShellRestrictionFn m hm (f + g) =
      massShellRestrictionFn m hm f + massShellRestrictionFn m hm g := by
  ext p
  simp [massShellRestrictionFn, toComplexSchwartz_add, FourierTransform.fourierInv_add]

theorem massShellRestrictionFn_neg (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    massShellRestrictionFn m hm (-f) = -massShellRestrictionFn m hm f := by
  ext p
  have h := congr_fun (massShellRestrictionFn_add m hm f (-f)) p
  rw [add_neg_cancel, massShellRestrictionFn_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem massShellRestrictionFn_sub (m : ℝ) (hm : 0 < m) (f g : SchwartzSpace4) :
    massShellRestrictionFn m hm (f - g) =
      massShellRestrictionFn m hm f - massShellRestrictionFn m hm g := by
  rw [sub_eq_add_neg, massShellRestrictionFn_add, massShellRestrictionFn_neg, sub_eq_add_neg]

theorem massShellRestrictionFn_smul (m : ℝ) (hm : 0 < m) (r : ℝ) (f : SchwartzSpace4) :
    massShellRestrictionFn m hm (r • f) = (r : ℂ) • massShellRestrictionFn m hm f := by
  ext p
  unfold massShellRestrictionFn
  rw [toComplexSchwartz_smul, FourierTransform.fourierInv_smul]
  rfl

theorem massShellRestriction_add (m : ℝ) (hm : 0 < m) (f g : SchwartzSpace4) :
    massShellRestriction m hm (f + g) =
      massShellRestriction m hm f + massShellRestriction m hm g := by
  change (massShellRestrictionFn_memLp m hm (f + g)).toLp
      (massShellRestrictionFn m hm (f + g)) =
    ((massShellRestrictionFn_memLp m hm f).toLp (massShellRestrictionFn m hm f) +
     (massShellRestrictionFn_memLp m hm g).toLp (massShellRestrictionFn m hm g) :
      MeasureTheory.Lp ℂ 2 (massShellMeasure m hm))
  rw [← MeasureTheory.MemLp.toLp_add]
  exact MeasureTheory.MemLp.toLp_congr _ _
    (Filter.EventuallyEq.of_eq (massShellRestrictionFn_add m hm f g))

theorem massShellRestriction_zero (m : ℝ) (hm : 0 < m) :
    massShellRestriction m hm (0 : SchwartzSpace4) = 0 := by
  have h := massShellRestriction_add m hm 0 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem massShellRestriction_neg (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    massShellRestriction m hm (-f) = -massShellRestriction m hm f := by
  have h := massShellRestriction_add m hm f (-f)
  rw [add_neg_cancel, massShellRestriction_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem massShellRestriction_sub (m : ℝ) (hm : 0 < m) (f g : SchwartzSpace4) :
    massShellRestriction m hm (f - g) =
      massShellRestriction m hm f - massShellRestriction m hm g := by
  rw [sub_eq_add_neg, massShellRestriction_add, massShellRestriction_neg, sub_eq_add_neg]

theorem massShellRestriction_smul (m : ℝ) (hm : 0 < m) (r : ℝ) (f : SchwartzSpace4) :
    massShellRestriction m hm (r • f) = (r : ℂ) • massShellRestriction m hm f := by
  change (massShellRestrictionFn_memLp m hm (r • f)).toLp
      (massShellRestrictionFn m hm (r • f)) =
    ((r : ℂ) • (massShellRestrictionFn_memLp m hm f).toLp (massShellRestrictionFn m hm f) :
      MeasureTheory.Lp ℂ 2 (massShellMeasure m hm))
  rw [← MeasureTheory.MemLp.toLp_const_smul]
  exact MeasureTheory.MemLp.toLp_congr _ _
    (Filter.EventuallyEq.of_eq (massShellRestrictionFn_smul m hm r f))

example : massShellRestriction 1 one_pos (0 : SchwartzSpace4) = 0 :=
  massShellRestriction_zero 1 one_pos

assert_no_sorry OneParticleSpace
assert_no_sorry massShellMeasure
assert_no_sorry massShellEmbed_norm_le
assert_no_sorry massShellEmbed_norm_ge
assert_no_sorry massShellEmbed_polynomialBound
assert_no_sorry onShellEnergy_hasTemperateGrowth
assert_no_sorry massShellEmbed_hasTemperateGrowth
assert_no_sorry massShellRestrictionFn_memLp
assert_no_sorry onShellEnergy_sq
assert_no_sorry onShellEnergy_ge_mass
assert_no_sorry onShellEnergy_zero
assert_no_sorry onShellEnergy_eq_mass_iff
assert_no_sorry multiParticle_energy_bound
assert_no_sorry massShellDensity_pos
assert_no_sorry massShellMeasure_sigmaFinite
assert_no_sorry massShellMeasure_isOpenPosMeasure
assert_no_sorry massShellRestriction_nonzero
assert_no_sorry segalFieldFn_mem_fp
assert_pure_kernel segalFieldFn_mem_fp
assert_pure_kernel segalFieldFn_vacuum
assert_pure_kernel massShellRestriction_nonzero
assert_no_sorry toComplexSchwartz_zero
assert_no_sorry toComplexSchwartz_add
assert_no_sorry toComplexSchwartz_neg
assert_no_sorry toComplexSchwartz_sub
assert_no_sorry toComplexSchwartz_smul
assert_no_sorry massShellRestrictionFn_zero
assert_no_sorry massShellRestrictionFn_add
assert_no_sorry massShellRestrictionFn_neg
assert_no_sorry massShellRestrictionFn_sub
assert_no_sorry massShellRestrictionFn_smul
assert_no_sorry massShellRestriction_zero
assert_no_sorry massShellRestriction_add
assert_no_sorry massShellRestriction_neg
assert_no_sorry massShellRestriction_sub
assert_no_sorry massShellRestriction_smul
assert_pure_kernel toComplexSchwartz_zero
assert_pure_kernel toComplexSchwartz_add
assert_pure_kernel toComplexSchwartz_neg
assert_pure_kernel toComplexSchwartz_sub
assert_pure_kernel toComplexSchwartz_smul
assert_pure_kernel massShellRestrictionFn_zero
assert_pure_kernel massShellRestrictionFn_add
assert_pure_kernel massShellRestrictionFn_neg
assert_pure_kernel massShellRestrictionFn_sub
assert_pure_kernel massShellRestrictionFn_smul
assert_pure_kernel massShellRestriction_zero
assert_pure_kernel massShellRestriction_add
assert_pure_kernel massShellRestriction_neg
assert_pure_kernel massShellRestriction_sub
assert_pure_kernel massShellRestriction_smul
open scoped ContDiff

private def massShellControlBump : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) :=
  ⟨1, 2, by norm_num, by norm_num⟩

theorem massShellRestriction_imaginary_packet_control :
    ∃ f₁ f₂ : SchwartzSpace4,
      (∀ p, massShellRestrictionFn 1 (by norm_num) f₁ p +
        Complex.I * massShellRestrictionFn 1 (by norm_num) f₂ p =
          Complex.I * (massShellControlBump p : ℂ)) ∧
      (massShellRestrictionFn 1 (by norm_num) f₁ 0 +
        Complex.I * massShellRestrictionFn 1 (by norm_num) f₂ 0 = Complex.I) ∧
      (∀ p, 2 ≤ ‖p‖ → massShellRestrictionFn 1 (by norm_num) f₁ p +
        Complex.I * massShellRestrictionFn 1 (by norm_num) f₂ p = 0) := by
  let g : EuclideanSpace ℝ (Fin 3) → ℂ := fun p =>
    Complex.I * (massShellControlBump p : ℂ)
  have hg : HasCompactSupport g := massShellControlBump.hasCompactSupport.comp_left
    (g := fun y : ℝ => Complex.I * (y : ℂ)) (by simp)
  have hgs : ContDiff ℝ ∞ g :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp massShellControlBump.contDiff)
  obtain ⟨f₁, f₂, hf⟩ := exists_real_massShellRestrictionFn_decomposition 1 (by norm_num) g hg hgs
  refine ⟨f₁, f₂, hf, ?_, ?_⟩
  · have hb : massShellControlBump 0 = 1 :=
      massShellControlBump.one_of_mem_closedBall (by
        simp [massShellControlBump, Metric.mem_closedBall])
    simpa [g, hb] using hf 0
  · intro p hp
    have hb : massShellControlBump p = 0 := massShellControlBump.zero_of_le_dist (by
      simpa [massShellControlBump, dist_zero_right] using hp)
    simpa [g, hb] using hf p

example (T : OneParticleSpace 1 (by norm_num) →L[ℂ] OneParticleSpace 1 (by norm_num))
    (h : ∀ f, T (massShellRestriction 1 (by norm_num) f) =
      massShellRestriction 1 (by norm_num) f) : T = ContinuousLinearMap.id ℂ _ :=
  massShellRestriction_ext 1 (by norm_num) h

assert_pure_kernel massShellRestriction_imaginary_packet_control

assert_pure_kernel massShellMeasure_isFiniteMeasureOnCompacts
assert_pure_kernel mem_span_massShellRestriction_of_compact_smooth
assert_pure_kernel massShellRestriction_dense_span
assert_pure_kernel massShellRestriction_ext

assert_pure_kernel massShellCoordinates_embed
assert_pure_kernel exists_schwartz_massShell_extension
assert_pure_kernel exists_real_massShellRestrictionFn_decomposition

end PhysProof
