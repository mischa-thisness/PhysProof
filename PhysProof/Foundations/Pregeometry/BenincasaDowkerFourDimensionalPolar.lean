import PhysProof.Linter
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Polar Coordinates in Three Dimensions — Iterated integrals over directions and signed radii, and the second moments of the uniform measure on the unit sphere. -/

namespace PhysProof.Pregeometry.BenincasaDowkerFourDimensional

open MeasureTheory Set Metric Module

noncomputable section

abbrev Space3 : Type := EuclideanSpace ℝ (Fin 3)

abbrev Sphere2 : Type := sphere (0 : Space3) 1

abbrev sphereMeasure : Measure Sphere2 := (volume : Measure Space3).toSphere

theorem sphereMeasure_real_univ : sphereMeasure.real univ = 4 * Real.pi := by
  rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin, Measure.real,
    EuclideanSpace.volume_ball_fin_three]
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one,
    ENNReal.toReal_ofReal (by positivity)]
  push_cast
  ring

theorem integral_volumeIoiPow_two (g : ℝ → ℝ) :
    ∫ r : Ioi (0 : ℝ), g r ∂(Measure.volumeIoiPow 2) = ∫ r in Ioi (0 : ℝ), r ^ 2 * g r := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi fun a : ℝ => Real.toNNReal (a ^ 2) • g a,
    setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_]
  · rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (le_of_lt hx) _), smul_eq_mul]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

theorem polar_measurePreserving :
    MeasurePreserving (homeomorphUnitSphereProd Space3)
      ((volume : Measure Space3).comap (Subtype.val : ({(0 : Space3)}ᶜ : Set Space3) → Space3))
      (sphereMeasure.prod (Measure.volumeIoiPow 2)) := by
  have h := (volume : Measure Space3).measurePreserving_homeomorphUnitSphereProd
  have hd : finrank ℝ Space3 - 1 = 2 := by rw [finrank_euclideanSpace_fin]
  rw [hd] at h
  exact h

theorem polar_point (x : ({(0 : Space3)}ᶜ : Set Space3)) :
    ((homeomorphUnitSphereProd Space3 x).2 : ℝ) •
      ((homeomorphUnitSphereProd Space3 x).1 : Space3) = x := by
  have hx : ‖(x : Space3)‖ ≠ 0 := norm_ne_zero_iff.mpr x.2
  rw [homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe, smul_smul,
    mul_inv_cancel₀ hx, one_smul]

theorem integrable_polar {h : Space3 → ℝ} (hh : Integrable h) :
    Integrable (fun y : Sphere2 × Ioi (0 : ℝ) => h ((y.2 : ℝ) • (y.1 : Space3)))
      (sphereMeasure.prod (Measure.volumeIoiPow 2)) := by
  have h1 := polar_measurePreserving.integrable_comp_emb
    (g := fun y : Sphere2 × Ioi (0 : ℝ) => h ((y.2 : ℝ) • (y.1 : Space3)))
    (Homeomorph.measurableEmbedding _)
  rw [← h1]
  have h2 : IntegrableOn h ({(0 : Space3)}ᶜ) := hh.integrableOn
  rw [integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl] at h2
  refine h2.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply, polar_point]

theorem integral_polar {h : Space3 → ℝ} (hh : Integrable h) :
    ∫ x, h x = ∫ ω : Sphere2, (∫ r in Ioi (0 : ℝ), r ^ 2 * h (r • (ω : Space3))) ∂sphereMeasure := by
  have h1 := polar_measurePreserving.integral_comp (Homeomorph.measurableEmbedding _)
    (fun y : Sphere2 × Ioi (0 : ℝ) => h ((y.2 : ℝ) • (y.1 : Space3)))
  simp only [polar_point] at h1
  rw [integral_subtype_comap (measurableSet_singleton _).compl h,
    restrict_compl_singleton, integral_prod _ (integrable_polar hh)] at h1
  rw [h1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  exact integral_volumeIoiPow_two fun r => h (r • (ω : Space3))

theorem integrable_polar_inner {h : Space3 → ℝ} (hh : Integrable h) :
    Integrable (fun ω : Sphere2 => ∫ r in Ioi (0 : ℝ), r ^ 2 * h (r • (ω : Space3)))
      sphereMeasure := by
  refine (integrable_polar hh).integral_prod_left.congr (Filter.Eventually.of_forall fun ω => ?_)
  exact integral_volumeIoiPow_two fun r => h (r • (ω : Space3))

theorem integral_polar_signed {h : Space3 → ℝ} (hh : Integrable h)
    (hr : ∀ ω : Sphere2, Integrable fun r : ℝ => r ^ 2 * h (r • (ω : Space3))) :
    ∫ ω : Sphere2, (∫ r : ℝ, r ^ 2 * h (r • (ω : Space3))) ∂sphereMeasure = 2 * ∫ x, h x := by
  have hn : Integrable (fun x => h (-x)) := hh.comp_neg
  have hsplit : ∀ ω : Sphere2, ∫ r : ℝ, r ^ 2 * h (r • (ω : Space3)) =
      (∫ r in Ioi (0 : ℝ), r ^ 2 * h (-(r • (ω : Space3)))) +
        ∫ r in Ioi (0 : ℝ), r ^ 2 * h (r • (ω : Space3)) := by
    intro ω
    rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) (hr ω).integrableOn (hr ω).integrableOn]
    have h1 := integral_comp_neg_Ioi (0 : ℝ) fun r : ℝ => r ^ 2 * h (r • (ω : Space3))
    rw [neg_zero] at h1
    rw [← h1]
    simp only [neg_sq, neg_smul]
  simp only [hsplit]
  rw [integral_add (integrable_polar_inner hn) (integrable_polar_inner hh), ← integral_polar hn,
    ← integral_polar hh, integral_neg_eq_self h volume]
  ring

def ballMoment (i j : Fin 3) (x : Space3) : ℝ :=
  (closedBall (0 : Space3) 1).indicator (fun x => x i * x j) x

theorem continuous_coord_mul (i j : Fin 3) : Continuous fun x : Space3 => x i * x j := by
  fun_prop

theorem integrable_ballMoment (i j : Fin 3) : Integrable (ballMoment i j) :=
  ((continuous_coord_mul i j).continuousOn.integrableOn_compact
    (isCompact_closedBall _ _)).integrable_indicator measurableSet_closedBall

theorem integral_ballMoment_isometry (L : Space3 ≃ₗᵢ[ℝ] Space3) (i j : Fin 3) :
    ∫ x, ballMoment i j (L x) = ∫ x, ballMoment i j x :=
  L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding (ballMoment i j)

theorem ballMoment_offdiag {i j : Fin 3} (hij : i ≠ j) : ∫ x, ballMoment i j x = 0 := by
  let L : Space3 ≃ₗᵢ[ℝ] Space3 := LinearIsometryEquiv.piLpCongrRight 2
    fun k => if k = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
  have hL : ∀ x k, L x k = if k = i then -x k else x k := by
    intro x k
    simp only [L, LinearIsometryEquiv.piLpCongrRight_apply]
    split_ifs <;> simp
  have h := integral_ballMoment_isometry L i j
  have hneg : ∀ x, ballMoment i j (L x) = -ballMoment i j x := by
    intro x
    have hm : L x ∈ closedBall (0 : Space3) 1 ↔ x ∈ closedBall (0 : Space3) 1 := by
      rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, L.norm_map]
    by_cases hx : x ∈ closedBall (0 : Space3) 1
    · rw [ballMoment, ballMoment, indicator_of_mem (hm.mpr hx), indicator_of_mem hx, hL, hL,
        if_pos rfl, if_neg hij.symm]
      ring
    · rw [ballMoment, ballMoment, indicator_of_notMem (fun c => hx (hm.mp c)),
        indicator_of_notMem hx, neg_zero]
  simp only [hneg, integral_neg] at h
  linarith

theorem ballMoment_diag (i j : Fin 3) : ∫ x, ballMoment i i x = ∫ x, ballMoment j j x := by
  let L : Space3 ≃ₗᵢ[ℝ] Space3 := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
  have hL : ∀ x, L x i = x j := by
    intro x
    simp [L, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
  rw [← integral_ballMoment_isometry L i i]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hm : L x ∈ closedBall (0 : Space3) 1 ↔ x ∈ closedBall (0 : Space3) 1 := by
    rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, L.norm_map]
  by_cases hx : x ∈ closedBall (0 : Space3) 1
  · simp only [ballMoment, indicator_of_mem (hm.mpr hx), indicator_of_mem hx, hL]
  · simp only [ballMoment, indicator_of_notMem (fun c => hx (hm.mp c)), indicator_of_notMem hx]

theorem integral_ballMoment_eq (i j : Fin 3) :
    ∫ x, ballMoment i j x =
      (∫ ω : Sphere2, (ω : Space3) i * (ω : Space3) j ∂sphereMeasure) / 5 := by
  rw [integral_polar (integrable_ballMoment i j), ← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  have hω : ‖(ω : Space3)‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
  have hc : ∀ r ∈ Ioi (0 : ℝ), r ^ 2 * ballMoment i j (r • (ω : Space3)) =
      (Iic (1 : ℝ)).indicator (fun r => r ^ 4 * ((ω : Space3) i * (ω : Space3) j)) r := by
    intro r hr
    have hn : ‖r • (ω : Space3)‖ = r := by
      rw [norm_smul, hω, mul_one, Real.norm_of_nonneg (le_of_lt hr)]
    by_cases h1 : r ≤ 1
    · rw [ballMoment, indicator_of_mem (by rw [mem_closedBall_zero_iff, hn]; exact h1),
        indicator_of_mem (show r ∈ Iic (1 : ℝ) from h1)]
      simp only [PiLp.smul_apply, smul_eq_mul]
      ring
    · rw [ballMoment, indicator_of_notMem (by rw [mem_closedBall_zero_iff, hn]; exact h1),
        indicator_of_notMem (show r ∉ Iic (1 : ℝ) from h1), mul_zero]
  simp only
  rw [setIntegral_congr_fun measurableSet_Ioi hc, setIntegral_indicator measurableSet_Iic,
    Ioi_inter_Iic, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_mul_const, integral_pow]
  norm_num
  ring

theorem integrable_sphere_of_continuous {f : Sphere2 → ℝ} (hf : Continuous f) :
    Integrable f sphereMeasure :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem sphere_moment (i j : Fin 3) :
    ∫ ω : Sphere2, (ω : Space3) i * (ω : Space3) j ∂sphereMeasure =
      if i = j then 4 * Real.pi / 3 else 0 := by
  have hoff : ∀ i j : Fin 3, i ≠ j →
      ∫ ω : Sphere2, (ω : Space3) i * (ω : Space3) j ∂sphereMeasure = 0 := by
    intro i j hij
    have h1 := integral_ballMoment_eq i j
    rw [ballMoment_offdiag hij] at h1
    linarith
  split_ifs with h
  · subst h
    have hd : ∀ k : Fin 3, ∫ ω : Sphere2, (ω : Space3) k * (ω : Space3) k ∂sphereMeasure =
        ∫ ω : Sphere2, (ω : Space3) i * (ω : Space3) i ∂sphereMeasure := by
      intro k
      have h1 := integral_ballMoment_eq k k
      have h2 := integral_ballMoment_eq i i
      rw [ballMoment_diag k i] at h1
      linarith
    have hsum : ∑ k : Fin 3, ∫ ω : Sphere2, (ω : Space3) k * (ω : Space3) k ∂sphereMeasure =
        4 * Real.pi := by
      have hk : ∀ k : Fin 3, Integrable
          (fun ω : Sphere2 => (ω : Space3) k * (ω : Space3) k) sphereMeasure := fun k =>
        integrable_sphere_of_continuous ((continuous_coord_mul k k).comp continuous_subtype_val)
      rw [← integral_finsetSum _ fun k _ => hk k]
      have h1 : ∀ ω : Sphere2, ∑ k : Fin 3, (ω : Space3) k * (ω : Space3) k = 1 := by
        intro ω
        have hω : ‖(ω : Space3)‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
        have h2 := EuclideanSpace.real_norm_sq_eq (ω : Space3)
        rw [hω] at h2
        rw [one_pow] at h2
        rw [h2]
        exact Finset.sum_congr rfl fun k _ => (sq _).symm
      simp only [h1, integral_const, smul_eq_mul, mul_one]
      exact sphereMeasure_real_univ
    simp only [hd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    push_cast at hsum
    linarith
  · exact hoff i j h

theorem integral_sphere_quadratic (B : Space3 →L[ℝ] Space3 →L[ℝ] ℝ) :
    ∫ ω : Sphere2, B (ω : Space3) (ω : Space3) ∂sphereMeasure =
      4 * Real.pi / 3 * ∑ i : Fin 3,
        B (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  have hexp : ∀ x : Space3, B x x = ∑ i : Fin 3, ∑ j : Fin 3,
      x i * x j * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    intro x
    have hx : x = ∑ i : Fin 3, x i • EuclideanSpace.single i (1 : ℝ) := by
      ext k
      fin_cases k <;> simp [Fin.sum_univ_three]
    conv_lhs => rw [hx]
    simp only [Fin.sum_univ_three, map_add, map_smul, _root_.add_apply, _root_.smul_apply,
      smul_eq_mul]
    ring
  have hint : ∀ i j : Fin 3, Integrable (fun ω : Sphere2 =>
      (ω : Space3) i * (ω : Space3) j *
        B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) sphereMeasure := fun i j =>
    integrable_sphere_of_continuous
      (((continuous_coord_mul i j).comp continuous_subtype_val).mul continuous_const)
  have hl : ∫ ω : Sphere2, B (ω : Space3) (ω : Space3) ∂sphereMeasure =
      ∫ ω : Sphere2, (∑ i : Fin 3, ∑ j : Fin 3, (ω : Space3) i * (ω : Space3) j *
        B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ∂sphereMeasure :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω => hexp ω)
  rw [hl, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j]
  simp only [integral_mul_const, sphere_moment, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

end

end PhysProof.Pregeometry.BenincasaDowkerFourDimensional

namespace PhysProof.Pregeometry.BenincasaDowkerFourDimensional
assert_no_sorry sphereMeasure_real_univ
assert_pure_kernel sphereMeasure_real_univ
assert_no_sorry integral_polar_signed
assert_pure_kernel integral_polar_signed
assert_no_sorry integral_sphere_quadratic
assert_pure_kernel integral_sphere_quadratic
end PhysProof.Pregeometry.BenincasaDowkerFourDimensional
