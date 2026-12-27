import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.BenincasaDowkerFourDimensionalCone
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Volume of a Causal Diamond in Four-Dimensional Minkowski Space — The open order interval between two timelike related events has volume π/24 times the fourth power of their proper time. -/

namespace PhysProof.Pregeometry.BenincasaDowkerFourDimensional

open MeasureTheory Set Metric
open scoped RealInnerProductSpace

noncomputable section

def futureCone : Set Event4 := {z | ‖z.2‖ < z.1}

def tipDiamond (p : Event4) : Set Event4 := {z | z ∈ futureCone ∧ p - z ∈ futureCone}

theorem mem_futureCone_iff (z : Event4) : z ∈ futureCone ↔ 0 < z.1 ∧ 0 < z.1 ^ 2 - ‖z.2‖ ^ 2 := by
  have h0 := norm_nonneg z.2
  simp only [futureCone, mem_setOf_eq]
  constructor
  · intro h
    exact ⟨h0.trans_lt h, by nlinarith⟩
  · rintro ⟨h1, h2⟩
    exact lt_of_pow_lt_pow_left₀ 2 h1.le (by linarith)

def boost (T τ : ℝ) (a : Space3) : Event4 →ₗ[ℝ] Event4 where
  toFun z := ((T * z.1 + ⟪a, z.2⟫) / τ, z.2 + (z.1 / τ + ⟪a, z.2⟫ / (τ * (T + τ))) • a)
  map_add' x y := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.snd_add, inner_add_right]
      ring
    · simp only [Prod.fst_add, Prod.snd_add, inner_add_right]
      module
  map_smul' c x := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_right, smul_eq_mul, RingHom.id_apply]
      ring
    · simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_right, smul_eq_mul, RingHom.id_apply]
      module

theorem boost_apply (T τ : ℝ) (a : Space3) (z : Event4) : boost T τ a z =
    ((T * z.1 + ⟪a, z.2⟫) / τ, z.2 + (z.1 / τ + ⟪a, z.2⟫ / (τ * (T + τ))) • a) := rfl

theorem boost_neg_comp {T τ : ℝ} {a : Space3} (hT : 0 < T) (hτ : 0 < τ)
    (h : ‖a‖ ^ 2 = T ^ 2 - τ ^ 2) : (boost T τ (-a)).comp (boost T τ a) = LinearMap.id := by
  have hs : T + τ ≠ 0 := by positivity
  have hτ' := hτ.ne'
  refine LinearMap.ext fun z => ?_
  have hin : ⟪a, a⟫ = T ^ 2 - τ ^ 2 := by rw [real_inner_self_eq_norm_sq, h]
  simp only [LinearMap.comp_apply, boost_apply, LinearMap.id_apply, inner_neg_left, inner_add_right,
    inner_smul_right, hin]
  refine Prod.ext ?_ ?_
  · simp only
    field_simp
    ring
  · simp only
    rw [smul_neg, add_assoc, ← sub_eq_add_neg, ← sub_smul]
    have hz : z.1 / τ + ⟪a, z.2⟫ / (τ * (T + τ)) - ((T * z.1 + ⟪a, z.2⟫) / τ / τ +
        (-⟪a, z.2⟫ + (z.1 / τ + ⟪a, z.2⟫ / (τ * (T + τ))) * -(T ^ 2 - τ ^ 2)) /
          (τ * (T + τ))) = 0 := by
      field_simp
      ring
    rw [hz, zero_smul, add_zero]

def spaceReflection : Event4 →ₗ[ℝ] Event4 where
  toFun z := (z.1, -z.2)
  map_add' x y := Prod.ext rfl (by simp only [Prod.snd_add, neg_add])
  map_smul' c x := Prod.ext rfl (by simp only [Prod.smul_snd, smul_neg, RingHom.id_apply])

theorem boost_det_sq {T τ : ℝ} {a : Space3} (hT : 0 < T) (hτ : 0 < τ)
    (h : ‖a‖ ^ 2 = T ^ 2 - τ ^ 2) : LinearMap.det (boost T τ a) ^ 2 = 1 := by
  have h1 := congrArg LinearMap.det (boost_neg_comp hT hτ h)
  have h2 : boost T τ (-a) = spaceReflection.comp ((boost T τ a).comp spaceReflection) := by
    refine LinearMap.ext fun z => Prod.ext ?_ ?_
    · simp [boost_apply, spaceReflection]
    · simp [boost_apply, spaceReflection]
      abel
  have h3 : LinearMap.det spaceReflection * LinearMap.det spaceReflection = 1 := by
    rw [← LinearMap.det_comp]
    have h4 : spaceReflection.comp spaceReflection = LinearMap.id := by
      refine LinearMap.ext fun z => Prod.ext ?_ ?_ <;> simp [spaceReflection]
    rw [h4, LinearMap.det_id]
  rw [LinearMap.det_comp, h2, LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_id] at h1
  linear_combination h1 - LinearMap.det (boost T τ a) ^ 2 * h3

theorem boost_mem_futureCone {T τ : ℝ} {a : Space3} (hT : 0 < T) (hτ : 0 < τ)
    (h : ‖a‖ ^ 2 = T ^ 2 - τ ^ 2) {z : Event4} (hz : z ∈ futureCone) :
    boost T τ a z ∈ futureCone := by
  have hs : T + τ ≠ 0 := by positivity
  have hτ' := hτ.ne'
  obtain ⟨h1, h2⟩ := (mem_futureCone_iff z).mp hz
  have haT : ‖a‖ < T := lt_of_pow_lt_pow_left₀ 2 hT.le (by nlinarith)
  have hzt : ‖z.2‖ < z.1 := hz
  have hin := neg_le_of_abs_le (abs_real_inner_le_norm a z.2)
  have hprod : ‖a‖ * ‖z.2‖ ≤ T * ‖z.2‖ := mul_le_mul_of_nonneg_right haT.le (norm_nonneg _)
  have hprod' : T * ‖z.2‖ < T * z.1 := mul_lt_mul_of_pos_left hzt hT
  rw [mem_futureCone_iff]
  constructor
  · rw [boost_apply]
    exact div_pos (by linarith) hτ
  · have hq : (boost T τ a z).1 ^ 2 - ‖(boost T τ a z).2‖ ^ 2 = z.1 ^ 2 - ‖z.2‖ ^ 2 := by
      rw [boost_apply]
      simp only
      rw [norm_add_sq_real, norm_smul, mul_pow, h, inner_smul_right, real_inner_comm,
        Real.norm_eq_abs, sq_abs]
      field_simp
      ring
    rw [hq]
    exact h2

theorem boost_preimage {T τ : ℝ} {a : Space3} (hT : 0 < T) (hτ : 0 < τ)
    (h : ‖a‖ ^ 2 = T ^ 2 - τ ^ 2) :
    boost T τ a ⁻¹' tipDiamond (T, a) = tipDiamond (τ, 0) := by
  have hiff : ∀ z, boost T τ a z ∈ futureCone ↔ z ∈ futureCone := by
    intro z
    refine ⟨fun hz => ?_, boost_mem_futureCone hT hτ h⟩
    have h1 := boost_mem_futureCone (a := -a) hT hτ (by rw [norm_neg, h]) hz
    have h2 := LinearMap.congr_fun (boost_neg_comp hT hτ h) z
    rw [LinearMap.comp_apply, LinearMap.id_apply] at h2
    rwa [h2] at h1
  have htip : boost T τ a (τ, 0) = (T, a) := by
    rw [boost_apply]
    refine Prod.ext ?_ ?_
    · simp only [inner_zero_right, add_zero]
      field_simp
    · simp only [inner_zero_right, zero_div, add_zero, zero_add, div_self hτ.ne', one_smul]
  ext z
  simp only [tipDiamond, mem_preimage, mem_setOf_eq]
  rw [← htip, ← map_sub, hiff, hiff]

theorem radial_integral {τ : ℝ} (hτ : 0 < τ) :
    ∫ r in Ioi (0 : ℝ), r ^ 2 * max (τ - 2 * r) 0 = τ ^ 4 / 96 := by
  have hc : ∀ r ∈ Ioi (0 : ℝ), r ^ 2 * max (τ - 2 * r) 0 =
      (Iic (τ / 2)).indicator (fun r => τ * r ^ 2 - 2 * r ^ 3) r := by
    intro r _
    by_cases h : r ≤ τ / 2
    · rw [indicator_of_mem (show r ∈ Iic (τ / 2) from h), max_eq_left (by linarith)]
      ring
    · rw [indicator_of_notMem (show r ∉ Iic (τ / 2) from h),
        max_eq_right (by linarith [not_le.mp h]), mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hc, setIntegral_indicator measurableSet_Iic,
    Ioi_inter_Iic, ← intervalIntegral.integral_of_le (by positivity),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
    integral_pow]
  norm_num
  ring

theorem isOpen_tipDiamond (p : Event4) : IsOpen (tipDiamond p) := by
  have h1 : IsOpen futureCone := isOpen_lt (by fun_prop) (by fun_prop)
  exact h1.inter (h1.preimage (continuous_const.sub continuous_id))

theorem volume_static_diamond {τ : ℝ} (hτ : 0 < τ) :
    volume (tipDiamond (τ, 0)) = ENNReal.ofReal (Real.pi / 24 * τ ^ 4) := by
  let g : Space3 → ℝ := fun y => max (τ - 2 * ‖y‖) 0
  have hg : Integrable g := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.intro (isCompact_closedBall (0 : Space3) (τ / 2)) fun y hy => ?_)
    rw [mem_closedBall_zero_iff, not_le] at hy
    exact max_eq_right (by linarith)
  have hslice : ∀ y : Space3, volume ((fun t : ℝ => (t, y)) ⁻¹' tipDiamond (τ, 0)) =
      ENNReal.ofReal (g y) := by
    intro y
    have hset : (fun t : ℝ => (t, y)) ⁻¹' tipDiamond (τ, 0) = Ioo ‖y‖ (τ - ‖y‖) := by
      ext t
      simp only [tipDiamond, futureCone, mem_preimage, mem_setOf_eq, Prod.fst_sub, Prod.snd_sub,
        zero_sub, norm_neg, mem_Ioo]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [hset, Real.volume_Ioo, show τ - ‖y‖ - ‖y‖ = τ - 2 * ‖y‖ by ring]
    rcases le_total 0 (τ - 2 * ‖y‖) with h | h
    · simp only [g, max_eq_left h]
    · simp only [g, max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm (isOpen_tipDiamond _).measurableSet]
  simp only [hslice]
  rw [← ofReal_integral_eq_lintegral_ofReal hg
    (Filter.Eventually.of_forall fun y => le_max_right _ _), integral_polar hg]
  congr 1
  have hinner : ∀ ω : Sphere2, ∫ r in Ioi (0 : ℝ), r ^ 2 * g (r • (ω : Space3)) = τ ^ 4 / 96 := by
    intro ω
    rw [← radial_integral hτ]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    simp only [g, norm_smul_sphere, abs_of_pos (show 0 < r from hr)]
  simp only [hinner]
  rw [integral_const, sphereMeasure_real_univ, smul_eq_mul]
  ring

theorem volume_tipDiamond {p : Event4} (hp : p ∈ futureCone) :
    volume (tipDiamond p) = ENNReal.ofReal (Real.pi / 24 * (p.1 ^ 2 - ‖p.2‖ ^ 2) ^ 2) := by
  obtain ⟨hT, hq⟩ := (mem_futureCone_iff p).mp hp
  obtain ⟨T, a⟩ := p
  simp only at hT hq ⊢
  let τ := Real.sqrt (T ^ 2 - ‖a‖ ^ 2)
  have hτ : 0 < τ := Real.sqrt_pos.mpr hq
  have hτ2 : τ ^ 2 = T ^ 2 - ‖a‖ ^ 2 := Real.sq_sqrt hq.le
  have h : ‖a‖ ^ 2 = T ^ 2 - τ ^ 2 := by linarith
  have hdet := boost_det_sq hT hτ h
  have habs : |(LinearMap.det (boost T τ a))⁻¹| = 1 := by
    have h2 : |LinearMap.det (boost T τ a)| ^ 2 = 1 := by rw [sq_abs, hdet]
    rw [abs_inv, (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).mp h2, inv_one]
  have hne : LinearMap.det (boost T τ a) ≠ 0 := by
    intro h0
    rw [h0] at hdet
    norm_num at hdet
  have hh := volume_event_isAddHaar
  have hv := Measure.addHaar_preimage_linearMap (volume : Measure Event4) hne (tipDiamond (T, a))
  rw [boost_preimage hT hτ h, habs, ENNReal.ofReal_one, one_mul, volume_static_diamond hτ] at hv
  rw [← hv, ← hτ2]
  congr 1
  ring

def openInterval (y x : Event4) : Set Event4 :=
  {z | ‖z.2 - y.2‖ < z.1 - y.1 ∧ ‖x.2 - z.2‖ < x.1 - z.1}

theorem volume_openInterval {x y : Event4} (h : ‖x.2 - y.2‖ < x.1 - y.1) :
    volume (openInterval y x) =
      ENNReal.ofReal (Real.pi / 24 * ((x.1 - y.1) ^ 2 - ‖x.2 - y.2‖ ^ 2) ^ 2) := by
  have hh := volume_event_isAddHaar
  have hp : x - y ∈ futureCone := h
  have hset : (fun z => y + z) ⁻¹' openInterval y x = tipDiamond (x - y) := by
    ext z
    simp only [openInterval, tipDiamond, futureCone, mem_preimage, mem_setOf_eq, Prod.fst_add,
      Prod.snd_add, Prod.fst_sub, Prod.snd_sub, add_sub_cancel_left, sub_add_eq_sub_sub]
  rw [← measure_preimage_add volume y, hset, volume_tipDiamond hp]
  rfl

end

end PhysProof.Pregeometry.BenincasaDowkerFourDimensional

namespace PhysProof.Pregeometry.BenincasaDowkerFourDimensional
assert_no_sorry volume_openInterval
assert_pure_kernel volume_openInterval
end PhysProof.Pregeometry.BenincasaDowkerFourDimensional
