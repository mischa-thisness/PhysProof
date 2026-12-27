import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Polar coordinates in Euclidean three-space with radii on the whole line, and the second moments `4π/3 · δᵢⱼ` of the unit sphere. -/

noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace PhysProof.Pregeometry.FourDimensionalLayer

abbrev Space3 := EuclideanSpace ℝ (Fin 3)

abbrev Dir3 := sphere (0 : Space3) 1

def dirLaw : Measure Dir3 := (volume : Measure Space3).toSphere

instance : IsFiniteMeasure dirLaw :=
  inferInstanceAs (IsFiniteMeasure (volume : Measure Space3).toSphere)

theorem integral_radius (f : ℝ → ℝ) (n : ℕ) :
    (∫ r : Ioi (0 : ℝ), f r ∂Measure.volumeIoiPow n) = ∫ r in Ioi (0 : ℝ), r ^ n * f r := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi fun a : ℝ => Real.toNNReal (a ^ n) • f a]
  · refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (le_of_lt hx) _), smul_eq_mul]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

theorem polar_pair {H : Space3 → ℝ} (hH : Integrable H) :
    Integrable (fun ω : Dir3 => ∫ r in Ioi (0 : ℝ), r ^ 2 * H (r • (ω : Space3))) dirLaw ∧
    (∫ x, H x) = ∫ ω : Dir3, (∫ r in Ioi (0 : ℝ), r ^ 2 * H (r • (ω : Space3))) ∂dirLaw := by
  have mp := (volume : Measure Space3).measurePreserving_homeomorphUnitSphereProd
  let G : Dir3 × Ioi (0 : ℝ) → ℝ := fun z => H ((z.2 : ℝ) • (z.1 : Space3))
  have hG : ∀ x : ({(0 : Space3)}ᶜ : Set Space3), G (homeomorphUnitSphereProd Space3 x) = H x := by
    intro x
    have hx : ‖(x : Space3)‖ ≠ 0 := norm_ne_zero_iff.2 x.property
    simp only [G, homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe]
    rw [smul_smul, mul_inv_cancel₀ hx, one_smul]
  have hcomp : G ∘ homeomorphUnitSphereProd Space3 = H ∘ Subtype.val := funext hG
  have hint : Integrable G (dirLaw.prod (Measure.volumeIoiPow (Module.finrank ℝ Space3 - 1))) := by
    refine (mp.integrable_comp_emb (Homeomorph.measurableEmbedding _)).1 ?_
    rw [hcomp]
    exact (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).1 hH.integrableOn
  have hrad : ∀ ω : Dir3, (∫ r : Ioi (0 : ℝ), G (ω, r)
      ∂(Measure.volumeIoiPow (Module.finrank ℝ Space3 - 1))) =
      ∫ r in Ioi (0 : ℝ), r ^ 2 * H (r • (ω : Space3)) := fun ω => by
    have h := integral_radius (fun r => H (r • (ω : Space3))) (Module.finrank ℝ Space3 - 1)
    simp only [finrank_euclideanSpace_fin] at h ⊢
    exact h
  refine ⟨hint.integral_prod_left.congr (Eventually.of_forall hrad), ?_⟩
  calc
    (∫ x, H x) = ∫ x : ({(0 : Space3)}ᶜ : Set Space3), H x ∂(volume.comap Subtype.val) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl H, restrict_compl_singleton]
    _ = ∫ x : ({(0 : Space3)}ᶜ : Set Space3), G (homeomorphUnitSphereProd Space3 x)
        ∂(volume.comap Subtype.val) := by simp only [hG]
    _ = ∫ z, G z ∂(dirLaw.prod (Measure.volumeIoiPow (Module.finrank ℝ Space3 - 1))) :=
      mp.integral_comp (Homeomorph.measurableEmbedding _) G
    _ = ∫ ω : Dir3, ∫ r : Ioi (0 : ℝ), G (ω, r)
        ∂(Measure.volumeIoiPow (Module.finrank ℝ Space3 - 1)) ∂dirLaw := integral_prod G hint
    _ = _ := integral_congr_ae (Eventually.of_forall hrad)

theorem integral_polar {H : Space3 → ℝ} (hH : Integrable H) :
    (∫ x, H x) = ∫ ω : Dir3, (∫ r in Ioi (0 : ℝ), r ^ 2 * H (r • (ω : Space3))) ∂dirLaw :=
  (polar_pair hH).2

theorem integral_isometry (L : Space3 ≃ₗᵢ[ℝ] Space3) (H : Space3 → ℝ) :
    (∫ x, H (L x)) = ∫ x, H x :=
  (L.measurePreserving).integral_comp L.toHomeomorph.measurableEmbedding H

def ballProd (i j : Fin 3) : Space3 → ℝ :=
  (closedBall (0 : Space3) 1).indicator fun x => x i * x j

theorem integrable_ballProd (i j : Fin 3) : Integrable (ballProd i j) := by
  refine (integrable_indicator_iff measurableSet_closedBall).2 ?_
  have hc : Continuous fun x : Space3 => x i * x j := by fun_prop
  exact hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)

def dirMoment (i j : Fin 3) : ℝ := ∫ ω : Dir3, (ω : Space3) i * (ω : Space3) j ∂dirLaw

theorem integral_ballProd (i j : Fin 3) : (∫ x, ballProd i j x) = 1 / 5 * dirMoment i j := by
  rw [integral_polar (integrable_ballProd i j), dirMoment, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  beta_reduce
  have hω : ‖(ω : Space3)‖ = 1 := by simpa using ω.property
  have h : ∀ r ∈ Ioi (0 : ℝ), r ^ 2 * ballProd i j (r • (ω : Space3)) =
      (Iic (1 : ℝ)).indicator (fun r => r ^ 4 * ((ω : Space3) i * (ω : Space3) j)) r := by
    intro r hr
    have hn : ‖r • (ω : Space3)‖ = r := by
      rw [norm_smul, hω, mul_one, Real.norm_eq_abs, abs_of_pos hr]
    by_cases h1 : r ≤ 1
    · have hm : r • (ω : Space3) ∈ closedBall (0 : Space3) 1 := by
        rw [mem_closedBall_zero_iff, hn]
        exact h1
      rw [ballProd, indicator_of_mem hm, indicator_of_mem (show r ∈ Iic (1 : ℝ) from h1)]
      simp only [PiLp.smul_apply, smul_eq_mul]
      ring
    · have hm : r • (ω : Space3) ∉ closedBall (0 : Space3) 1 := by
        rw [mem_closedBall_zero_iff, hn]
        exact h1
      rw [ballProd, indicator_of_notMem hm, indicator_of_notMem (show r ∉ Iic (1 : ℝ) from h1),
        mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi h, setIntegral_indicator measurableSet_Iic,
    Ioi_inter_Iic, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_mul_const, integral_pow]
  norm_num

theorem dirMoment_diag (i j : Fin 3) : dirMoment i i = dirMoment j j := by
  have h := integral_isometry (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j))
    (ballProd i i)
  have hf : (fun x => ballProd i i
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j) x)) = ballProd j j := by
    funext x
    have hmem : LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j) x ∈
        closedBall (0 : Space3) 1 ↔ x ∈ closedBall (0 : Space3) 1 := by
      rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
    have hval : (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j) x) i = x j := by
      change x ((Equiv.swap i j).symm i) = x j
      rw [Equiv.symm_swap, Equiv.swap_apply_left]
    by_cases hx : x ∈ closedBall (0 : Space3) 1
    · rw [ballProd, ballProd, indicator_of_mem (hmem.2 hx), indicator_of_mem hx, hval]
    · rw [ballProd, ballProd, indicator_of_notMem (fun hh => hx (hmem.1 hh)),
        indicator_of_notMem hx]
  rw [hf, integral_ballProd, integral_ballProd] at h
  linarith

def flipCoord (i : Fin 3) : Space3 ≃ₗᵢ[ℝ] Space3 :=
  LinearIsometryEquiv.piLpCongrRight 2 fun k =>
    if k = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

theorem dirMoment_offDiag {i j : Fin 3} (hij : i ≠ j) : dirMoment i j = 0 := by
  have h := integral_isometry (flipCoord i) (ballProd i j)
  have hi : ∀ x : Space3, flipCoord i x i = -x i := fun x => by
    simp [flipCoord, LinearIsometryEquiv.piLpCongrRight_apply]
  have hj : ∀ x : Space3, flipCoord i x j = x j := fun x => by
    simp [flipCoord, LinearIsometryEquiv.piLpCongrRight_apply, hij.symm]
  have hf : (fun x => ballProd i j (flipCoord i x)) = fun x => -ballProd i j x := by
    funext x
    have hmem : flipCoord i x ∈ closedBall (0 : Space3) 1 ↔ x ∈ closedBall (0 : Space3) 1 := by
      rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
    by_cases hx : x ∈ closedBall (0 : Space3) 1
    · rw [ballProd, indicator_of_mem (hmem.2 hx), indicator_of_mem hx, hi, hj]
      ring
    · rw [ballProd, indicator_of_notMem (fun hh => hx (hmem.1 hh)), indicator_of_notMem hx,
        neg_zero]
  rw [hf, integral_neg, integral_ballProd] at h
  linarith

theorem dirLaw_real_univ : dirLaw.real univ = 4 * Real.pi := by
  rw [dirLaw, Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin, measureReal_def,
    EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  norm_num
  ring

theorem integrable_dir {f : Dir3 → ℝ} (hf : Continuous f) : Integrable f dirLaw :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem dirMoment_self (i : Fin 3) : dirMoment i i = 4 * Real.pi / 3 := by
  have hc : ∀ k : Fin 3, Integrable (fun ω : Dir3 => (ω : Space3) k * (ω : Space3) k) dirLaw :=
    fun k => integrable_dir (by fun_prop)
  have hsum : dirMoment 0 0 + dirMoment 1 1 + dirMoment 2 2 = 4 * Real.pi := by
    rw [dirMoment, dirMoment, dirMoment, ← integral_add (hc 0) (hc 1),
      ← integral_add (f := fun ω : Dir3 => (ω : Space3) 0 * (ω : Space3) 0 +
        (ω : Space3) 1 * (ω : Space3) 1) ((hc 0).add (hc 1)) (hc 2)]
    have h1 : ∀ ω : Dir3, (ω : Space3) 0 * (ω : Space3) 0 + (ω : Space3) 1 * (ω : Space3) 1 +
        (ω : Space3) 2 * (ω : Space3) 2 = 1 := fun ω => by
      have hω : ‖(ω : Space3)‖ = 1 := by simpa using ω.property
      have h := EuclideanSpace.real_norm_sq_eq (ω : Space3)
      rw [hω, Fin.sum_univ_three] at h
      linarith
    calc
      _ = ∫ _ : Dir3, (1 : ℝ) ∂dirLaw :=
        integral_congr_ae (Eventually.of_forall fun ω => h1 ω)
      _ = 4 * Real.pi := by
        rw [integral_const, dirLaw_real_univ, smul_eq_mul, mul_one]
  have e0 := dirMoment_diag 0 i
  have e1 := dirMoment_diag 1 i
  have e2 := dirMoment_diag 2 i
  linarith

theorem integral_polar_line {H : Space3 → ℝ} (hH : Integrable H)
    (hr : ∀ ω : Dir3, Integrable fun r : ℝ => r ^ 2 * H (r • (ω : Space3))) :
    (∫ x, H x) = 1 / 2 * ∫ ω : Dir3, (∫ r : ℝ, r ^ 2 * H (r • (ω : Space3))) ∂dirLaw := by
  obtain ⟨ho, h1⟩ := polar_pair hH
  obtain ⟨ho', h2⟩ := polar_pair (H := fun x => H (-x)) hH.comp_neg
  rw [integral_neg_eq_self (μ := (volume : Measure Space3))] at h2
  have h3 : ∀ ω : Dir3, (∫ r : ℝ, r ^ 2 * H (r • (ω : Space3))) =
      (∫ r in Ioi (0 : ℝ), r ^ 2 * H (r • (ω : Space3))) +
        ∫ r in Ioi (0 : ℝ), r ^ 2 * H (-(r • (ω : Space3))) := by
    intro ω
    have hneg : (∫ r in Ioi (0 : ℝ), r ^ 2 * H (-(r • (ω : Space3)))) =
        ∫ r in Iic (0 : ℝ), r ^ 2 * H (r • (ω : Space3)) := by
      have h := integral_comp_neg_Ioi (0 : ℝ) fun r => r ^ 2 * H (r • (ω : Space3))
      rw [neg_zero] at h
      rw [← h]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
      simp only [neg_smul, neg_sq]
    rw [hneg, add_comm, intervalIntegral.integral_Iic_add_Ioi (hr ω).integrableOn
      (hr ω).integrableOn]
  simp only [h3]
  rw [integral_add ho ho', ← h1, ← h2]
  ring

end PhysProof.Pregeometry.FourDimensionalLayer
