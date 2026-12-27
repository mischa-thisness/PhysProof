import PhysProof.Linter
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Util.AssertNoSorry
import PhysProof.Physics.Gravity.CovariantEntropyBoundSurface
import PhysProof.Util.AssertPureKernel

/-! Covariant Entropy Bound: Examples and Optimality — With the largest entropy flux the FMW condition allows, concentrated focusing shows that this condition gives no constant below 1/4G. The examples are functions, not spacetimes. -/

open MeasureTheory Set Filter Topology

namespace PhysProof.Physics.Gravity.CovariantEntropyBound

theorem uniform_energy_generator {GN T₀ Λ ω : ℝ} (hG : 0 < GN) (hΛ : 0 < Λ)
    (hω : 0 < ω) (hfocus : ω ^ 2 = 4 * Real.pi * GN * T₀) (hΛω : ω * Λ ≤ Real.pi / 2) :
    IsFMWGenerator GN Λ (fun t => Real.cos (ω * t) ^ 2) (fun t => -2 * ω * Real.tan (ω * t))
      (fun _ => 0) (fun _ => T₀) (fun t => Real.pi * (Λ - t) * T₀) := by
  have hπ := Real.pi_pos
  have hT : 0 < T₀ := by
    have h1 : 0 < 4 * Real.pi * GN * T₀ := hfocus ▸ pow_pos hω 2
    exact pos_of_mul_pos_right h1 (by positivity)
  have hcos : ∀ t ∈ Ico 0 Λ, 0 < Real.cos (ω * t) := fun t ht => by
    have h1 : 0 ≤ ω * t := mul_nonneg hω.le ht.1
    have h2 : ω * t < ω * Λ := mul_lt_mul_of_pos_left ht.2 hω
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hlin : ∀ t : ℝ, HasDerivAt (fun x => ω * x) ω t := fun t => by
    simpa using (hasDerivAt_id t).const_mul ω
  refine
    { newton_pos := hG
      length_pos := hΛ
      area_zero := by simp
      area_pos := fun t ht => pow_pos (hcos t ht) 2
      area_continuousOn := by fun_prop
      expansion_continuousOn := ?_
      area_deriv := ?_
      raychaudhuri := ?_
      shearSq_nonneg := fun _ _ => le_rfl
      expansion_zero_nonpos := by simp
      entropyFlux_measurable := by
        exact (Continuous.aestronglyMeasurable (by fun_prop))
      entropyFlux_le := ?_ }
  · intro t ht
    have h1 := (Real.hasDerivAt_tan (hcos t ht).ne').comp t (hlin t)
    exact (h1.continuousAt.const_mul (-2 * ω)).continuousWithinAt
  · intro t ht
    have hc := (hcos t ⟨ht.1.le, ht.2⟩).ne'
    have h1 := ((Real.hasDerivAt_cos (ω * t)).comp t (hlin t)).pow 2
    refine h1.congr_deriv ?_
    simp only [Function.comp_apply, Real.tan_eq_sin_div_cos]
    field_simp
    norm_num
    ring
  · intro t ht
    have hc := (hcos t ⟨ht.1.le, ht.2⟩).ne'
    have h1 := ((Real.hasDerivAt_tan hc).comp t (hlin t)).const_mul (-2 * ω)
    refine h1.congr_deriv ?_
    have h2 : 8 * Real.pi * GN * T₀ = 2 * ω ^ 2 := by rw [hfocus]; ring
    have h3 := Real.sin_sq_add_cos_sq (ω * t)
    rw [h2, Real.tan_eq_sin_div_cos]
    field_simp
    linear_combination (2 * ω ^ 2) * h3
  · intro t ht
    have h1 : 0 < Λ - t := sub_pos.2 ht.2
    exact (abs_of_nonneg (by positivity)).le

theorem uniform_energy_entropy_pos {GN T₀ Λ ω : ℝ} (hG : 0 < GN) (hΛ : 0 < Λ)
    (hω : 0 < ω) (hfocus : ω ^ 2 = 4 * Real.pi * GN * T₀) (hΛω : ω * Λ ≤ Real.pi / 2) :
    0 < ∫ t in 0..Λ, Real.pi * (Λ - t) * T₀ * Real.cos (ω * t) ^ 2 := by
  have h := uniform_energy_generator hG hΛ hω hfocus hΛω
  have hT : 0 < T₀ := by
    have h1 : 0 < 4 * Real.pi * GN * T₀ := hfocus ▸ pow_pos hω 2
    exact pos_of_mul_pos_right h1 (by have := Real.pi_pos; positivity)
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hΛ.le).2 h.integrableOn_entropy) ?_ hΛ
  intro t ht
  have h1 : 0 < Λ - t := sub_pos.2 ht.2
  exact mul_pos (mul_pos (mul_pos Real.pi_pos h1) hT) (h.area_pos t ⟨ht.1.le, ht.2⟩)

def constantLightSheet {B : Type*} [MeasurableSpace B] (μ : Measure B) {GN Λ : ℝ}
    {A θ σ2 T s : ℝ → ℝ} (h : IsFMWGenerator GN Λ A θ σ2 T s) (hA : Measurable A)
    (hs : Measurable s) : FMWLightSheet B μ GN where
  affineLength := fun _ => Λ
  areaFactor := fun _ => A
  expansion := fun _ => θ
  shearSq := fun _ => σ2
  energyFlux := fun _ => T
  entropyFlux := fun _ => s
  affineLength_measurable := measurable_const
  areaFactor_measurable := hA.comp measurable_snd
  entropyFlux_measurable := hs.comp measurable_snd
  generator := Eventually.of_forall fun _ => h

theorem constantLightSheet_entropy {B : Type*} [MeasurableSpace B] (μ : Measure B)
    [IsFiniteMeasure μ] {GN Λ : ℝ} {A θ σ2 T s : ℝ → ℝ} (h : IsFMWGenerator GN Λ A θ σ2 T s)
    (hA : Measurable A) (hs : Measurable s) :
    (constantLightSheet μ h hA hs).entropy = μ.real univ * ∫ t in 0..Λ, s t * A t := by
  rw [FMWLightSheet.entropy_eq_iterated]
  simp only [constantLightSheet, integral_const, smul_eq_mul]

theorem exists_classical_lightSheet_with_positive_entropy {B : Type*} [MeasurableSpace B]
    (μ : Measure B) [IsFiniteMeasure μ] (hB : 0 < μ.real univ) {GN T₀ : ℝ} (hG : 0 < GN)
    (hT : 0 < T₀) :
    ∃ L : FMWLightSheet B μ GN, (∀ x t, L.energyFlux x t = T₀) ∧ 0 < L.entropy ∧
      L.finalArea = 0 := by
  have hπ := Real.pi_pos
  have hpos : 0 < 4 * Real.pi * GN * T₀ := by positivity
  have hω : 0 < √(4 * Real.pi * GN * T₀) := Real.sqrt_pos.2 hpos
  have hfocus : √(4 * Real.pi * GN * T₀) ^ 2 = 4 * Real.pi * GN * T₀ := Real.sq_sqrt hpos.le
  have hΛ : 0 < Real.pi / 2 / √(4 * Real.pi * GN * T₀) := by positivity
  have hend : √(4 * Real.pi * GN * T₀) * (Real.pi / 2 / √(4 * Real.pi * GN * T₀)) =
      Real.pi / 2 := by
    field_simp
  refine ⟨constantLightSheet μ (uniform_energy_generator hG hΛ hω hfocus hend.le)
    (by fun_prop) (by fun_prop), fun _ _ => rfl, ?_, ?_⟩
  · rw [constantLightSheet_entropy]
    exact mul_pos hB (uniform_energy_entropy_pos hG hΛ hω hfocus hend.le)
  · simp only [FMWLightSheet.finalArea, constantLightSheet, hend, Real.cos_pi_div_two]
    simp

theorem concentrated_generator {GN p : ℝ} (hG : 0 < GN) (hp : 1 < p) :
    IsFMWGenerator GN 1 (fun t => (1 - t ^ p) ^ 2)
      (fun t => -2 * p * t ^ (p - 1) / (1 - t ^ p)) (fun _ => 0)
      (fun t => p * (p - 1) * t ^ (p - 2) / (1 - t ^ p) / (4 * Real.pi * GN))
      (fun t => Real.pi * (1 - t) *
        (p * (p - 1) * t ^ (p - 2) / (1 - t ^ p) / (4 * Real.pi * GN))) := by
  have hπ := Real.pi_pos
  have hg : ∀ t ∈ Ico (0 : ℝ) 1, 0 < 1 - t ^ p := fun t ht =>
    sub_pos.2 (Real.rpow_lt_one ht.1 ht.2 (by linarith))
  have hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun x : ℝ => 1 - x ^ p) (-(p * t ^ (p - 1))) t :=
    fun t ht => (Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')).const_sub 1
  have hcp : Continuous (fun t : ℝ => t ^ p) := Real.continuous_rpow_const (by linarith)
  have hcq : Continuous (fun t : ℝ => t ^ (p - 1)) := Real.continuous_rpow_const (by linarith)
  refine
    { newton_pos := hG
      length_pos := one_pos
      area_zero := by simp [Real.zero_rpow (by linarith : p ≠ 0)]
      area_pos := fun t ht => pow_pos (hg t ht) 2
      area_continuousOn := ((continuous_const.sub hcp).pow 2).continuousOn
      expansion_continuousOn := (continuous_const.mul hcq).continuousOn.div
        (continuous_const.sub hcp).continuousOn fun t ht => (hg t ht).ne'
      area_deriv := ?_
      raychaudhuri := ?_
      shearSq_nonneg := fun _ _ => le_rfl
      expansion_zero_nonpos := by simp [Real.zero_rpow (by linarith : p - 1 ≠ 0)]
      entropyFlux_measurable := by
        exact (Measurable.aestronglyMeasurable (by fun_prop))
      entropyFlux_le := ?_ }
  · intro t ht
    have h0 := (hg t ⟨ht.1.le, ht.2⟩).ne'
    refine ((hd t ht).pow 2).congr_deriv ?_
    field_simp
    norm_num
    ring
  · intro t ht
    have h0 := (hg t ⟨ht.1.le, ht.2⟩).ne'
    have h1 : HasDerivAt (fun x : ℝ => x ^ (p - 1)) ((p - 1) * t ^ (p - 1 - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')
    have h2 : p - 1 - 1 = p - 2 := by ring
    rw [h2] at h1
    refine ((h1.const_mul (-2 * p)).div (hd t ht) h0).congr_deriv ?_
    field_simp
    ring
  · intro t ht
    have h0 := hg t ⟨ht.1.le, ht.2⟩
    have h1 : 0 < 1 - t := sub_pos.2 ht.2
    have h2 : 0 < p - 1 := sub_pos.2 hp
    have h3 : 0 < p := by linarith
    have h4 : 0 < t ^ (p - 2) := Real.rpow_pos_of_pos ht.1 _
    exact (abs_of_nonneg (by positivity)).le

theorem concentrated_generator_entropy {GN p : ℝ} (hG : 0 < GN) (hp : 1 < p) :
    ∫ t in (0 : ℝ)..1, Real.pi * (1 - t) *
        (p * (p - 1) * t ^ (p - 2) / (1 - t ^ p) / (4 * Real.pi * GN)) * (1 - t ^ p) ^ 2 =
      (1 - (p - 1) / (2 * (2 * p - 1))) / (4 * GN) := by
  have hπ := Real.pi_pos
  have hint := (classical_covariant_entropy_bound_per_generator_of_FMW_flux_condition
    (concentrated_generator hG hp)).1
  have hq : (2 * p - 1) ≠ 0 := by linarith
  have hq' : p * (p - 1) / (2 * p - 1) * (2 * p - 1) = p * (p - 1) := div_mul_cancel₀ _ hq
  have hsplit : p * (p - 1) / (2 * p - 1) = (p - 1) / 2 + (p - 1) / (2 * (2 * p - 1)) := by
    rw [div_add_div _ _ two_ne_zero (mul_ne_zero two_ne_zero hq),
      div_eq_div_iff hq (mul_ne_zero two_ne_zero (mul_ne_zero two_ne_zero hq))]
    ring
  have hcont : Continuous (fun t : ℝ => (p * t ^ (p - 1) - (p - 1) * t ^ p -
      p * (p - 1) / (2 * p - 1) * t ^ (2 * p - 1) + (p - 1) / 2 * t ^ (2 * p)) / (4 * GN)) := by
    have h1 : Continuous (fun t : ℝ => t ^ (p - 1)) := Real.continuous_rpow_const (by linarith)
    have h2 : Continuous (fun t : ℝ => t ^ p) := Real.continuous_rpow_const (by linarith)
    have h3 : Continuous (fun t : ℝ => t ^ (2 * p - 1)) :=
      Real.continuous_rpow_const (by linarith)
    have h4 : Continuous (fun t : ℝ => t ^ (2 * p)) := Real.continuous_rpow_const (by linarith)
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont.continuousOn ?_ hint]
  · simp only [Real.one_rpow, Real.zero_rpow (by linarith : p - 1 ≠ 0),
      Real.zero_rpow (by linarith : p ≠ 0), Real.zero_rpow hq,
      Real.zero_rpow (by linarith : 2 * p ≠ 0)]
    rw [hsplit]
    ring
  · intro t ht
    have hr : ∀ r : ℝ, HasDerivAt (fun x : ℝ => x ^ r) (r * t ^ (r - 1)) t := fun r =>
      Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')
    have h0 : (1 - t ^ p) ≠ 0 :=
      (sub_pos.2 (Real.rpow_lt_one ht.1.le ht.2 (by linarith))).ne'
    have e1 : t ^ (p - 1) = t ^ (p - 2) * t := by
      rw [← Real.rpow_add_one ht.1.ne']
      congr 1
      ring
    have e2 : t ^ (2 * p - 1 - 1) = t ^ (p - 2) * t ^ p := by
      rw [← Real.rpow_add ht.1]
      congr 1
      ring
    have e3 : t ^ (2 * p - 1) = t ^ (p - 2) * t ^ p * t := by
      rw [← Real.rpow_add ht.1, ← Real.rpow_add_one ht.1.ne']
      congr 1
      ring
    have e4 : p - 1 - 1 = p - 2 := by ring
    have h1 := ((((hr (p - 1)).const_mul p).sub ((hr p).const_mul (p - 1))).sub
      ((hr (2 * p - 1)).const_mul (p * (p - 1) / (2 * p - 1)))).add
      ((hr (2 * p)).const_mul ((p - 1) / 2))
    refine (h1.div_const (4 * GN)).congr_deriv ?_
    rw [← mul_assoc (p * (p - 1) / (2 * p - 1)), hq', e2, e3, e4, e1]
    field_simp
    ring

theorem FMW_quarter_constant_optimal {B : Type*} [MeasurableSpace B] (μ : Measure B)
    [IsFiniteMeasure μ] (hB : 0 < μ.real univ) {GN c : ℝ} (hG : 0 < GN)
    (hc : c < 1 / (4 * GN)) :
    ∃ L : FMWLightSheet B μ GN, L.finalArea = 0 ∧ c * L.initialArea < L.entropy := by
  have hδ : 0 < 1 - c * (4 * GN) := by
    have h1 := (lt_div_iff₀ (by positivity : 0 < 4 * GN)).1 hc
    linarith
  obtain ⟨p, hpdef⟩ : ∃ p, p = 1 + (1 - c * (4 * GN)) := ⟨_, rfl⟩
  have hp : 1 < p := by linarith
  refine ⟨constantLightSheet μ (concentrated_generator hG hp) (by fun_prop) (by fun_prop), ?_, ?_⟩
  · simp [FMWLightSheet.finalArea, constantLightSheet]
  · rw [constantLightSheet_entropy, concentrated_generator_entropy hG hp,
      FMWLightSheet.initialArea, mul_comm c]
    refine mul_lt_mul_of_pos_left ?_ hB
    rw [lt_div_iff₀ (by positivity)]
    have h2 : (p - 1) / (2 * (2 * p - 1)) < p - 1 := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    linarith

end PhysProof.Physics.Gravity.CovariantEntropyBound

namespace PhysProof.Physics.Gravity.CovariantEntropyBound
assert_no_sorry uniform_energy_generator
assert_pure_kernel uniform_energy_generator
assert_no_sorry exists_classical_lightSheet_with_positive_entropy
assert_pure_kernel exists_classical_lightSheet_with_positive_entropy
assert_no_sorry FMW_quarter_constant_optimal
assert_pure_kernel FMW_quarter_constant_optimal
end PhysProof.Physics.Gravity.CovariantEntropyBound
