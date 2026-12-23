import PhysProof.Analysis.Measure.GaussianCylindrical
import PhysProof.Physics.QFT.FreeField.FreeScalarSchwartzTie
import PhysProof.Util.AssertPureKernel

/-! Free Scalar Field Tie — At every mass a rescaled free scalar field meets the Euclidean-invariant reconstruction specification for the Yukawa two-point function, and a theory whose fields are zero does not. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology Matrix

namespace PhysProof.FreeScalarFieldTie

open PhysProof.Physics.QFT.Axioms PhysProof.FreeScalarSchwartzTie

local notation "𝓢₄" => PhysProof.Physics.QFT.Axioms.SchwartzSpace4

section Transform

def momentumScale : (Fin 4 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm.trans
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi)⁻¹ (by positivity)))

theorem two_pi_mul_inner_momentumScale (x : EuclideanSpace ℝ (Fin 4)) (p : Fin 4 → ℝ) :
    2 * Real.pi * inner ℝ x (momentumScale p) =
      x 0 * p 0 + x 1 * p 1 + x 2 * p 2 + x 3 * p 3 := by
  have h : ∀ i, momentumScale p i = (2 * Real.pi)⁻¹ * p i := fun _ => rfl
  have hpi : 2 * Real.pi * (2 * Real.pi)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [h, RCLike.inner_apply, conj_trivial]
  linear_combination (x 0 * p 0 + x 1 * p 1 + x 2 * p 2 + x 3 * p 3) * hpi

theorem wickTransform_one_eq (f : 𝓢₄) (p : Fin 4 → ℝ) :
    wickTransform 1 f p =
      FourierTransform.fourierInv (toComplexSchwartz f) (momentumScale p) := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  change (∫ x : EuclideanSpace ℝ (Fin 4), Complex.exp (Complex.I *
    (1 * ((x 0 : ℝ) : ℂ) * ((p 0 : ℝ) : ℂ) + ((x 1 : ℝ) : ℂ) * ((p 1 : ℝ) : ℂ) +
      ((x 2 : ℝ) : ℂ) * ((p 2 : ℝ) : ℂ) + ((x 3 : ℝ) : ℂ) * ((p 3 : ℝ) : ℂ))) *
        ((f x : ℝ) : ℂ)) = _
  congr 1 with x
  change _ = Complex.exp _ * ((f x : ℝ) : ℂ)
  rw [two_pi_mul_inner_momentumScale]
  congr 2
  push_cast
  ring

def wickSchwartz (f : 𝓢₄) : SchwartzMap (Fin 4 → ℝ) ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ momentumScale
    (FourierTransform.fourierInv (toComplexSchwartz f))

theorem coe_wickSchwartz (f : 𝓢₄) : ⇑(wickSchwartz f) = wickTransform 1 f :=
  funext fun p => (wickTransform_one_eq f p).symm

theorem continuous_wickTransform_one (f : 𝓢₄) : Continuous (wickTransform 1 f) := by
  rw [← coe_wickSchwartz]
  exact (wickSchwartz f).continuous

theorem integrable_norm_sq_wickTransform_one (ν : Measure (Fin 4 → ℝ)) [ν.HasTemperateGrowth]
    (f : 𝓢₄) : Integrable (fun p => ‖wickTransform 1 f p‖ ^ 2) ν := by
  have h := (wickSchwartz f).memLp 2 (by norm_num) ν
  rw [coe_wickSchwartz] at h
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

theorem wickTransform_one_translate (a : Spacetime4) (f : 𝓢₄) (p : Fin 4 → ℝ) :
    wickTransform 1 (PhysProof.Physics.QFT.Axioms.translate a f) p =
      Complex.exp (Complex.I * ((coord0 a * p 0 + coord1 a * p 1 + coord2 a * p 2 +
        coord3 a * p 3 : ℝ) : ℂ)) * wickTransform 1 f p := by
  have h := integral_sub_right_eq_self (μ := (volume : Measure Spacetime4))
    (fun y : Spacetime4 => Complex.exp (Complex.I * (1 * coord0 (y + a) * p 0 +
      coord1 (y + a) * p 1 + coord2 (y + a) * p 2 + coord3 (y + a) * p 3)) * f y) a
  simp only [sub_add_cancel] at h
  unfold wickTransform
  refine h.trans ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [← mul_assoc, ← Complex.exp_add]
  refine congrArg (fun z : ℂ => Complex.exp z * ((f y : ℝ) : ℂ)) ?_
  simp only [map_add]
  push_cast
  ring

end Transform

section Uniqueness

def wickWeight (f : 𝓢₄) (p : Fin 4 → ℝ) : ENNReal :=
  ENNReal.ofReal (‖wickTransform 1 f p‖ ^ 2)

theorem measurable_wickWeight (f : 𝓢₄) : Measurable (wickWeight f) :=
  ((continuous_wickTransform_one f).norm.pow 2).measurable.ennreal_ofReal

theorem integral_withDensity_wickWeight (ν : Measure (Fin 4 → ℝ)) (f : 𝓢₄) (t : Fin 4 → ℝ) :
    ∫ p, Complex.exp (Complex.I * ((t ⬝ᵥ p : ℝ) : ℂ)) ∂(ν.withDensity (wickWeight f)) =
      ∫ p, starRingEnd ℂ (wickTransform 1 f p) *
        wickTransform 1 (PhysProof.Physics.QFT.Axioms.translate (WithLp.toLp 2 t) f) p ∂ν := by
  have hm : Measurable fun p => Real.toNNReal (‖wickTransform 1 f p‖ ^ 2) :=
    ((continuous_wickTransform_one f).norm.pow 2).measurable.real_toNNReal
  rw [show wickWeight f = fun p =>
      ((Real.toNNReal (‖wickTransform 1 f p‖ ^ 2) : NNReal) : ENNReal) from rfl,
    integral_withDensity_eq_integral_smul hm]
  congr 1 with p
  have hz : ((‖wickTransform 1 f p‖ ^ 2 : ℝ) : ℂ) =
      starRingEnd ℂ (wickTransform 1 f p) * wickTransform 1 f p := by
    rw [Complex.conj_mul', Complex.ofReal_pow]
  have ht : t ⬝ᵥ p = coord0 (WithLp.toLp 2 t) * p 0 + coord1 (WithLp.toLp 2 t) * p 1 +
      coord2 (WithLp.toLp 2 t) * p 2 + coord3 (WithLp.toLp 2 t) * p 3 :=
    Fin.sum_univ_four fun i => t i * p i
  rw [wickTransform_one_translate, ← ht, NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg _),
    Complex.real_smul, hz]
  ring

theorem withDensity_wickWeight_eq {ν₁ ν₂ : Measure (Fin 4 → ℝ)} [ν₁.HasTemperateGrowth]
    [ν₂.HasTemperateGrowth]
    (h : ∀ f g : 𝓢₄, ∫ p, starRingEnd ℂ (wickTransform 1 f p) * wickTransform 1 g p ∂ν₁ =
      ∫ p, starRingEnd ℂ (wickTransform 1 f p) * wickTransform 1 g p ∂ν₂) (f : 𝓢₄) :
    ν₁.withDensity (wickWeight f) = ν₂.withDensity (wickWeight f) := by
  have hfin₁ : IsFiniteMeasure (ν₁.withDensity (wickWeight f)) :=
    isFiniteMeasure_withDensity_ofReal
      (integrable_norm_sq_wickTransform_one ν₁ f).hasFiniteIntegral
  have hfin₂ : IsFiniteMeasure (ν₂.withDensity (wickWeight f)) :=
    isFiniteMeasure_withDensity_ofReal
      (integrable_norm_sq_wickTransform_one ν₂ f).hasFiniteIntegral
  refine GaussianCylindrical.measure_ext_of_dotProduct _ _ fun t => ?_
  rw [integral_withDensity_wickWeight, integral_withDensity_wickWeight]
  exact h f _

theorem restrict_eq_of_withDensity_eq {X : Type*} [MeasurableSpace X] {ν₁ ν₂ : Measure X}
    {w : X → ENNReal} (hw : Measurable w) (htop : ∀ x, w x ≠ ⊤)
    (h : ν₁.withDensity w = ν₂.withDensity w) :
    ν₁.restrict {x | w x ≠ 0} = ν₂.restrict {x | w x ≠ 0} := by
  have hs : MeasurableSet {x | w x ≠ 0} := (hw (measurableSet_singleton 0)).compl
  have hinv : ∀ ν : Measure X, ν.restrict {x | w x ≠ 0} =
      ((ν.withDensity w).restrict {x | w x ≠ 0}).withDensity fun x => (w x)⁻¹ := by
    intro ν
    rw [restrict_withDensity hs]
    exact (withDensity_inv_same hw (ae_restrict_mem hs) (Eventually.of_forall htop)).symm
  rw [hinv ν₁, hinv ν₂, h]

def dilatedBump (n : ℕ) : 𝓢₄ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 ((n : ℝ) + 1) (by positivity))) schwartzUnitBump

theorem wickTransform_dilatedBump (n : ℕ) (p : Fin 4 → ℝ) :
    wickTransform 1 (dilatedBump n) p =
      |(((n : ℝ) + 1) ^ Module.finrank ℝ Spacetime4)⁻¹| •
        wickTransform 1 schwartzUnitBump (((n : ℝ) + 1)⁻¹ • p) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have h := Measure.integral_comp_smul (volume : Measure Spacetime4)
    (fun y : Spacetime4 => Complex.exp (Complex.I *
      (1 * coord0 y * (((n : ℝ) + 1)⁻¹ • p) 0 + coord1 y * (((n : ℝ) + 1)⁻¹ • p) 1 +
        coord2 y * (((n : ℝ) + 1)⁻¹ • p) 2 + coord3 y * (((n : ℝ) + 1)⁻¹ • p) 3)) *
          schwartzUnitBump y) ((n : ℝ) + 1)
  have e : ∀ u v : ℝ, (u : ℂ) * (v : ℂ) =
      ((((n : ℝ) + 1) * u : ℝ) : ℂ) * ((((n : ℝ) + 1)⁻¹ * v : ℝ) : ℂ) := fun u v => by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_mul_mul_comm, mul_inv_cancel₀ hn, one_mul]
  unfold wickTransform
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) h
  refine congrArg₂ (fun a b : ℂ => Complex.exp a * b) ?_ rfl
  simp only [map_smul, smul_eq_mul, Pi.smul_apply, one_mul, ← e]

theorem wickTransform_schwartzUnitBump_zero : wickTransform 1 schwartzUnitBump 0 = 1 := by
  have h : ∫ x : Spacetime4, schwartzUnitBump x = 1 :=
    (schwartzIntegral_apply schwartzUnitBump).symm.trans schwartzIntegral_unitBump
  unfold wickTransform
  simp only [Pi.zero_apply, Complex.ofReal_zero, mul_zero, add_zero, Complex.exp_zero, one_mul]
  rw [integral_complex_ofReal, h, Complex.ofReal_one]

theorem exists_wickWeight_dilatedBump_ne_zero (p : Fin 4 → ℝ) :
    ∃ n, wickWeight (dilatedBump n) p ≠ 0 := by
  have hlim : Tendsto (fun n : ℕ => wickTransform 1 schwartzUnitBump (((n : ℝ) + 1)⁻¹ • p))
      atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ • p) atTop (𝓝 ((0 : ℝ) • p)) := by
      simpa only [one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const p
    rw [zero_smul] at h0
    have h1 := ((continuous_wickTransform_one schwartzUnitBump).tendsto 0).comp h0
    rw [wickTransform_schwartzUnitBump_zero] at h1
    exact h1
  obtain ⟨n, hn⟩ := (hlim.eventually_ne one_ne_zero).exists
  have hne : wickTransform 1 (dilatedBump n) p ≠ 0 := by
    rw [wickTransform_dilatedBump]
    exact smul_ne_zero (abs_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ (by positivity)))) hn
  exact ⟨n, (ENNReal.ofReal_pos.mpr (pow_pos (norm_pos_iff.mpr hne) 2)).ne'⟩

theorem measure_eq_of_pairing_eq {ν₁ ν₂ : Measure (Fin 4 → ℝ)} [ν₁.HasTemperateGrowth]
    [ν₂.HasTemperateGrowth]
    (h : ∀ f g : 𝓢₄, ∫ p, starRingEnd ℂ (wickTransform 1 f p) * wickTransform 1 g p ∂ν₁ =
      ∫ p, starRingEnd ℂ (wickTransform 1 f p) * wickTransform 1 g p ∂ν₂) : ν₁ = ν₂ :=
  Measure.ext_of_iUnion_eq_univ (s := fun n : ℕ => {p | wickWeight (dilatedBump n) p ≠ 0})
    (Set.iUnion_eq_univ_iff.mpr exists_wickWeight_dilatedBump_ne_zero) fun _ =>
      restrict_eq_of_withDensity_eq (measurable_wickWeight _) (fun _ => ENNReal.ofReal_ne_top)
        (withDensity_wickWeight_eq h _)

variable {FI : Type*} [Fintype FI] [DecidableEq FI]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem positiveTime_eq_of_schwartzFieldTie {T T' : SchwartzEuclideanTwoPoint}
    {qft : WightmanTheory FI H} {α : FI} (h : SchwartzFieldTie T qft α)
    (h' : SchwartzFieldTie T' qft α) :
    (∀ f, T.S₁ f = T'.S₁ f) ∧ ∀ f g, PositiveTimeSupported f → PositiveTimeSupported g →
      T.S₂ (timeReflect f) g = T'.S₂ (timeReflect f) g := by
  obtain ⟨h1, ν, hν, -, hW, hS⟩ := h
  obtain ⟨h1', ν', hν', -, hW', hS'⟩ := h'
  have hνν' : ν = ν' := measure_eq_of_pairing_eq fun f g => (hW f g).symm.trans (hW' f g)
  refine ⟨fun f => Complex.ofReal_injective ((h1 f).symm.trans (h1' f)), fun f g hf hg => ?_⟩
  refine Complex.ofReal_injective ((hS f g hf hg).trans ?_)
  rw [hνν']
  exact (hS' f g hf hg).symm

theorem not_schwartzFieldTie_zeroFieldTheory {T : SchwartzEuclideanTwoPoint} {M : ℝ}
    (hT : SchwartzOSMassGapHypotheses T M) (qft : WightmanTheory FI H) (α : FI) :
    ¬ SchwartzFieldTie T (WightmanTie.zeroFieldTheory qft) α := by
  rintro ⟨-, ν, hν, -, hW, hS⟩
  have hν0 : ν = 0 := measure_eq_of_pairing_eq fun f g => by
    rw [← hW f g, integral_zero_measure]
    change inner ℂ qft.vacuum (0 : H) = 0
    exact inner_zero_right _
  obtain ⟨f, hf, hpos⟩ := hT.connected_variance_pos
  have h := hS f f hf hf
  rw [hν0, integral_zero_measure, Complex.ofReal_eq_zero] at h
  rw [h] at hpos
  exact absurd hpos (not_lt.mpr (sq_nonneg _))

end Uniqueness

section Rescaled

variable {FI : Type*} [Fintype FI] [DecidableEq FI]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def rescaledTheory (c : ℂ) (qft : WightmanTheory FI H) : WightmanTheory FI H :=
  { qft with
    fieldMap := fun α f => c • qft.fieldMap α f
    covariance := fun g α f x => by
      change qft.poincareRep g (c • (qft.fieldMap α f x : H)) =
        ∑ β : FI, qft.spinRep g.2 α β • (c • (qft.fieldMap β (poincareActTestFn g f)
          ⟨qft.poincareRep g (x : H), qft.poincareRep_domain g x⟩ : H))
      rw [map_smul, qft.covariance g α f x, Finset.smul_sum]
      exact Finset.sum_congr rfl fun β _ => smul_comm _ _ _
    locality := fun α β f g hsep x => by
      change c • qft.fieldMap α f (c • qft.fieldMap β g x) =
        c • qft.fieldMap β g (c • qft.fieldMap α f x)
      rw [map_smul, map_smul, qft.locality α β f g hsep x] }

theorem smearedWightmanFunction_rescaledTheory_one (c : ℂ) (qft : WightmanTheory FI H) (α : FI)
    (f : PhysProof.SchwartzSpace4) :
    smearedWightmanFunction (rescaledTheory c qft) [(α, f)] =
      c * smearedWightmanFunction qft [(α, f)] := by
  change inner ℂ qft.vacuum
      (c • (qft.fieldMap α f ⟨qft.vacuum, qft.vacuum_in_domain⟩ : H)) =
    c * inner ℂ qft.vacuum (qft.fieldMap α f ⟨qft.vacuum, qft.vacuum_in_domain⟩ : H)
  exact inner_smul_right _ _ _

theorem smearedWightmanFunction_rescaledTheory_two (c : ℂ) (qft : WightmanTheory FI H) (α : FI)
    (f g : PhysProof.SchwartzSpace4) :
    smearedWightmanFunction (rescaledTheory c qft) [(α, f), (α, g)] =
      c * c * smearedWightmanFunction qft [(α, f), (α, g)] := by
  change inner ℂ qft.vacuum
      ((c • qft.fieldMap α f (c • qft.fieldMap α g ⟨qft.vacuum, qft.vacuum_in_domain⟩) :
        qft.commonDomain) : H) =
    c * c * inner ℂ qft.vacuum
      (qft.fieldMap α f (qft.fieldMap α g ⟨qft.vacuum, qft.vacuum_in_domain⟩) : H)
  rw [map_smul, smul_smul, Submodule.coe_smul, inner_smul_right]

theorem rescaledTheory_isNontrivial {c : ℂ} (hc : c ≠ 0) {qft : WightmanTheory FI H}
    (h : qft.isNontrivial) : (rescaledTheory c qft).isNontrivial := by
  obtain ⟨α, f, hf⟩ := h
  refine ⟨α, f, fun ⟨d, hd⟩ => hf ⟨c⁻¹ * d, Subtype.ext ?_⟩⟩
  have hd' : c • (qft.fieldMap α f ⟨qft.vacuum, qft.vacuum_in_domain⟩ : H) = d • qft.vacuum :=
    congrArg Subtype.val hd
  change (qft.fieldMap α f ⟨qft.vacuum, qft.vacuum_in_domain⟩ : H) = (c⁻¹ * d) • qft.vacuum
  rw [mul_smul, ← hd', inv_smul_smul₀ hc]

end Rescaled

section MassShell

variable (m : ℝ) (hm : 0 < m)

def shellMomentum (ξ : EuclideanSpace3) : Fin 4 → ℝ :=
  fun μ => 2 * Real.pi * massShellEmbed m hm ξ μ

theorem continuous_shellMomentum : Continuous (shellMomentum m hm) :=
  continuous_pi fun μ => continuous_const.mul
    ((EuclideanSpace.proj μ : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).continuous.comp
      (massShellEmbed_continuous m hm))

theorem measurableEmbedding_shellMomentum : MeasurableEmbedding (shellMomentum m hm) :=
  (continuous_shellMomentum m hm).measurableEmbedding fun ξ η h => by
    have hs : ∀ (ζ : EuclideanSpace3) (i : Fin 3),
        shellMomentum m hm ζ i.succ = 2 * Real.pi * ζ i := fun ζ i => by
      fin_cases i <;> rfl
    ext i
    have hi : 2 * Real.pi * ξ i = 2 * Real.pi * η i := by
      rw [← hs ξ i, ← hs η i, h]
    exact mul_left_cancel₀ (by positivity) hi

theorem shellMomentum_mem_forwardLightCone (ξ : EuclideanSpace3) :
    shellMomentum m hm ξ ∈ forwardLightCone := by
  have h0 : shellMomentum m hm ξ 0 = 2 * Real.pi * onShellEnergy m hm ξ := rfl
  have h1 : shellMomentum m hm ξ 1 = 2 * Real.pi * ξ 0 := rfl
  have h2 : shellMomentum m hm ξ 2 = 2 * Real.pi * ξ 1 := rfl
  have h3 : shellMomentum m hm ξ 3 = 2 * Real.pi * ξ 2 := rfl
  have hE : onShellEnergy m hm ξ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 + m ^ 2 := by
    rw [onShellEnergy_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  refine ⟨oneParticleEnergy_nonneg m hm ξ, ?_⟩
  rw [lorentzInner_apply, h0, h1, h2, h3]
  calc _ = -((2 * Real.pi * m) ^ 2) := by linear_combination (-(2 * Real.pi) ^ 2) * hE
    _ ≤ 0 := neg_nonpos.mpr (sq_nonneg _)

theorem norm_le_norm_shellMomentum (ξ : EuclideanSpace3) : ‖ξ‖ ≤ ‖shellMomentum m hm ξ‖ := by
  have hE : ‖ξ‖ ≤ onShellEnergy m hm ξ :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg m))
  have hpos := onShellEnergy_pos m hm ξ
  calc ‖ξ‖ ≤ 2 * Real.pi * onShellEnergy m hm ξ := by
        nlinarith [mul_pos (sub_pos.mpr Real.pi_gt_three) hpos]
    _ = shellMomentum m hm ξ 0 := rfl
    _ ≤ ‖shellMomentum m hm ξ 0‖ := Real.le_norm_self _
    _ ≤ ‖shellMomentum m hm ξ‖ := norm_le_pi_norm _ 0

def shellMeasure : Measure (Fin 4 → ℝ) :=
  ENNReal.ofReal (2 * Real.pi)⁻¹ • (massShellMeasure m hm).map (shellMomentum m hm)

theorem integral_shellMeasure (G : (Fin 4 → ℝ) → ℂ) :
    ∫ p, G p ∂(shellMeasure m hm) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
      ∫ ξ, G (shellMomentum m hm ξ) ∂(massShellMeasure m hm) := by
  rw [shellMeasure, integral_smul_measure, (measurableEmbedding_shellMomentum m hm).integral_map,
    ENNReal.toReal_ofReal (by positivity), Complex.real_smul]

theorem shellMeasure_compl_forwardLightCone : shellMeasure m hm forwardLightConeᶜ = 0 := by
  have h : shellMomentum m hm ⁻¹' forwardLightConeᶜ = ∅ :=
    Set.eq_empty_of_forall_notMem fun ξ hξ =>
      absurd (shellMomentum_mem_forwardLightCone m hm ξ) hξ
  rw [shellMeasure, smul_apply, (measurableEmbedding_shellMomentum m hm).map_apply, h,
    measure_empty, smul_zero]

theorem shellMeasure_hasTemperateGrowth : (shellMeasure m hm).HasTemperateGrowth := by
  obtain ⟨n, hn⟩ := (massShellMeasure_hasTemperateGrowth m hm).exists_integrable
  refine ⟨⟨n, Integrable.smul_measure ?_ ENNReal.ofReal_ne_top⟩⟩
  refine (measurableEmbedding_shellMomentum m hm).integrable_map_iff.mpr ?_
  refine hn.mono' ?_ (Eventually.of_forall fun ξ => ?_)
  · exact ((measurable_const.add
      (continuous_shellMomentum m hm).norm.measurable).pow_const _).aestronglyMeasurable
  · change ‖(1 + ‖shellMomentum m hm ξ‖) ^ (-(n : ℝ))‖ ≤ (1 + ‖ξ‖) ^ (-(n : ℝ))
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (by linarith [norm_le_norm_shellMomentum m hm ξ]) (neg_nonpos.mpr (Nat.cast_nonneg n))

theorem wickTransform_one_shellMomentum (f : 𝓢₄) (ξ : EuclideanSpace3) :
    wickTransform 1 f (shellMomentum m hm ξ) = massShellRestrictionFn m hm f ξ := by
  have h : momentumScale (shellMomentum m hm ξ) = massShellEmbed m hm ξ := by
    ext i
    change (2 * Real.pi)⁻¹ * (2 * Real.pi * massShellEmbed m hm ξ i) = massShellEmbed m hm ξ i
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  rw [wickTransform_one_eq, h]
  rfl

theorem wickTransform_I_shellMomentum {f : 𝓢₄} (hf : PositiveTimeSupported f)
    (ξ : EuclideanSpace3) :
    wickTransform Complex.I f (shellMomentum m hm ξ) =
      yukawaLaplaceMode (2 * Real.pi * m) f (-ξ) := by
  have h := measurePreserving_spacetimeSplit.symm.integral_comp
    spacetimeSplit.symm.measurableEmbedding
    (fun x : Spacetime4 => Complex.exp (Complex.I * (Complex.I * coord0 x *
      shellMomentum m hm ξ 0 + coord1 x * shellMomentum m hm ξ 1 +
        coord2 x * shellMomentum m hm ξ 2 + coord3 x * shellMomentum m hm ξ 3)) * f x)
  rw [yukawaLaplaceMode_eq_prod_integral]
  unfold wickTransform
  refine h.symm.trans ?_
  congr 1 with ⟨t, y⟩
  have hin : inner ℝ y ξ = y 0 * ξ 0 + y 1 * ξ 1 + y 2 * ξ 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  change Complex.exp (Complex.I * (Complex.I * ((t : ℝ) : ℂ) *
      ((oneParticleEnergy m hm ξ : ℝ) : ℂ) + ((y 0 : ℝ) : ℂ) * ((2 * Real.pi * ξ 0 : ℝ) : ℂ) +
        ((y 1 : ℝ) : ℂ) * ((2 * Real.pi * ξ 1 : ℝ) : ℂ) +
          ((y 2 : ℝ) : ℂ) * ((2 * Real.pi * ξ 2 : ℝ) : ℂ))) *
            ((f (spacetimeSplit.symm (t, y)) : ℝ) : ℂ) =
    Complex.ofReal (Real.exp (-yukawaDispersion (2 * Real.pi * m) (-ξ) * |t|)) *
      (Real.fourierChar (-inner ℝ y (-ξ)) • ((f (spacetimeSplit.symm (t, y)) : ℝ) : ℂ))
  rcases le_or_gt t 0 with ht | ht
  · have hzero : f (spacetimeSplit.symm (t, y)) = 0 :=
      eq_zero_of_positiveTimeSupported hf (by rw [spacetimeSplit_symm_coord0]; exact ht)
    rw [hzero, Complex.ofReal_zero, mul_zero, smul_zero, mul_zero]
  · rw [abs_of_pos ht, inner_neg_right, neg_neg, hin, yukawaDispersion_neg,
      yukawaDispersion_two_pi_mul m hm, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul,
      ← mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
    congr 2
    push_cast
    linear_combination ((t : ℂ) * (oneParticleEnergy m hm ξ : ℂ)) * Complex.I_mul_I

theorem freeWightman_twoPoint_eq_integral (f g : 𝓢₄) :
    smearedWightmanFunction (WightmanTie.freeWightman m hm) [((), f), ((), g)] =
      ∫ ξ, starRingEnd ℂ (massShellRestrictionFn m hm f ξ) * massShellRestrictionFn m hm g ξ
        ∂(massShellMeasure m hm) := by
  rw [WightmanTie.freeWightman_eq]
  refine (freeScalarField_twoPoint m hm f g).trans ?_
  refine (L2.inner_def (𝕜 := ℂ) (massShellRestriction m hm f : Lp ℂ 2 (massShellMeasure m hm))
    (massShellRestriction m hm g : Lp ℂ 2 (massShellMeasure m hm))).trans ?_
  refine integral_congr_ae ?_
  filter_upwards [(massShellRestrictionFn_memLp m hm f).coeFn_toLp,
    (massShellRestrictionFn_memLp m hm g).coeFn_toLp] with ξ h1 h2
  change inner ℂ ((massShellRestrictionFn_memLp m hm f).toLp _ ξ)
    ((massShellRestrictionFn_memLp m hm g).toLp _ ξ) = _
  rw [h1, h2, RCLike.inner_apply]
  ring

theorem yukawaForm_eq_integral_shellMeasure {f g : 𝓢₄} (hf : PositiveTimeSupported f)
    (hg : PositiveTimeSupported g) :
    ((yukawaForm (2 * Real.pi * m) (yukawaMass_pos m hm) (timeReflect f) g : ℝ) : ℂ) =
      ∫ p, starRingEnd ℂ (wickTransform Complex.I f p) * wickTransform Complex.I g p
        ∂(shellMeasure m hm) := by
  rw [integral_shellMeasure, ← integral_const_mul, integral_massShell_eq_yukawaWeight m hm]
  refine (laplacePairing_eq_ofReal_yukawaForm (yukawaMass_pos m hm) hf hg).symm.trans ?_
  refine (integral_neg_eq_self (fun ξ : EuclideanSpace3 =>
    (((2 * yukawaDispersion (2 * Real.pi * m) ξ)⁻¹ : ℝ) : ℂ) *
      starRingEnd ℂ (yukawaLaplaceMode (2 * Real.pi * m) f ξ) *
        yukawaLaplaceMode (2 * Real.pi * m) g ξ) volume).symm.trans ?_
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [wickTransform_I_shellMomentum m hm hf, wickTransform_I_shellMomentum m hm hg,
    yukawaDispersion_neg, mul_assoc]

theorem yukawaNorm_ne_zero : yukawaNorm ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne')

theorem yukawaNorm_mul_self : yukawaNorm * yukawaNorm = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by
  have h := conj_yukawaNorm_mul_self
  rwa [show starRingEnd ℂ yukawaNorm = yukawaNorm from Complex.conj_ofReal _] at h

theorem rescaledFreeWightman_schwartzFieldTie :
    SchwartzFieldTie (yukawaSchwartzTwoPoint (2 * Real.pi * m) (yukawaMass_pos m hm))
      (rescaledTheory yukawaNorm (WightmanTie.freeWightman m hm)) () := by
  refine ⟨fun f => ?_, shellMeasure m hm, shellMeasure_hasTemperateGrowth m hm,
    shellMeasure_compl_forwardLightCone m hm, fun f g => ?_, fun f g hf hg => ?_⟩
  · rw [smearedWightmanFunction_rescaledTheory_one, yukawaSchwartzTwoPoint_S₁_apply,
      Complex.ofReal_zero]
    exact mul_eq_zero_of_right _ (segalFieldFn_vacuum_vev_zero m hm f)
  · rw [smearedWightmanFunction_rescaledTheory_two, freeWightman_twoPoint_eq_integral,
      yukawaNorm_mul_self, integral_shellMeasure]
    simp only [wickTransform_one_shellMomentum]
  · rw [yukawaSchwartzTwoPoint_S₂_apply]
    exact yukawaForm_eq_integral_shellMeasure m hm hf hg

end MassShell

theorem yukawaSchwartzTwoPoint_isEuclideanInvariant {M : ℝ} (hM : 0 < M) :
    (yukawaSchwartzTwoPoint M hM).IsEuclideanInvariant :=
  fun R f g => yukawaForm_o4_invariant hM R f g

theorem yukawa_satisfies_reconstructionSpec {M : ℝ} (hM : 0 < M) :
    (yukawaSchwartzTwoPoint M hM).IsEuclideanInvariant ∧
      SchwartzOSMassGapHypotheses (yukawaSchwartzTwoPoint M hM) M ∧
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
        (_ : CompleteSpace H) (qft : PhysProof.WightmanTheory Unit H) (α : Unit),
        qft.isNontrivial ∧ qft.hasMassGap M ∧
          SchwartzTwoPointTie (yukawaSchwartzTwoPoint M hM) qft ∧
            SchwartzFieldTie (yukawaSchwartzTwoPoint M hM) qft α := by
  obtain ⟨m, hm, rfl⟩ : ∃ m : ℝ, 0 < m ∧ 2 * Real.pi * m = M :=
    ⟨M / (2 * Real.pi), by positivity, by field_simp⟩
  exact ⟨yukawaSchwartzTwoPoint_isEuclideanInvariant hM, yukawa_satisfies_massGapHypotheses hM,
    ScalarFockSpace m hm, inferInstance, inferInstance, inferInstance,
    rescaledTheory yukawaNorm (WightmanTie.freeWightman m hm), (),
    rescaledTheory_isNontrivial yukawaNorm_ne_zero (WightmanTie.freeWightman_isNontrivial m hm),
    WightmanTie.freeWightman_hasMassGap m hm, freeScalar_schwartzTwoPointTie m hm,
    rescaledFreeWightman_schwartzFieldTie m hm⟩

assert_pure_kernel momentumScale
assert_pure_kernel two_pi_mul_inner_momentumScale
assert_pure_kernel wickTransform_one_eq
assert_pure_kernel wickSchwartz
assert_pure_kernel coe_wickSchwartz
assert_pure_kernel continuous_wickTransform_one
assert_pure_kernel integrable_norm_sq_wickTransform_one
assert_pure_kernel wickTransform_one_translate
assert_pure_kernel wickWeight
assert_pure_kernel measurable_wickWeight
assert_pure_kernel integral_withDensity_wickWeight
assert_pure_kernel withDensity_wickWeight_eq
assert_pure_kernel restrict_eq_of_withDensity_eq
assert_pure_kernel dilatedBump
assert_pure_kernel wickTransform_dilatedBump
assert_pure_kernel wickTransform_schwartzUnitBump_zero
assert_pure_kernel exists_wickWeight_dilatedBump_ne_zero
assert_pure_kernel measure_eq_of_pairing_eq
assert_pure_kernel positiveTime_eq_of_schwartzFieldTie
assert_pure_kernel not_schwartzFieldTie_zeroFieldTheory
assert_pure_kernel rescaledTheory
assert_pure_kernel smearedWightmanFunction_rescaledTheory_one
assert_pure_kernel smearedWightmanFunction_rescaledTheory_two
assert_pure_kernel rescaledTheory_isNontrivial
assert_pure_kernel shellMomentum
assert_pure_kernel continuous_shellMomentum
assert_pure_kernel measurableEmbedding_shellMomentum
assert_pure_kernel shellMomentum_mem_forwardLightCone
assert_pure_kernel norm_le_norm_shellMomentum
assert_pure_kernel shellMeasure
assert_pure_kernel integral_shellMeasure
assert_pure_kernel shellMeasure_compl_forwardLightCone
assert_pure_kernel shellMeasure_hasTemperateGrowth
assert_pure_kernel wickTransform_one_shellMomentum
assert_pure_kernel wickTransform_I_shellMomentum
assert_pure_kernel freeWightman_twoPoint_eq_integral
assert_pure_kernel yukawaForm_eq_integral_shellMeasure
assert_pure_kernel yukawaNorm_ne_zero
assert_pure_kernel yukawaNorm_mul_self
assert_pure_kernel rescaledFreeWightman_schwartzFieldTie
assert_pure_kernel yukawaSchwartzTwoPoint_isEuclideanInvariant
assert_pure_kernel yukawa_satisfies_reconstructionSpec

end PhysProof.FreeScalarFieldTie
