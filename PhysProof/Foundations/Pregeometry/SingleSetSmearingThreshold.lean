import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.DeSitterFourDimensionalSingleSetConcentration
import Mathlib.Util.AssertNoSorry

/-! 4D de Sitter Single-Set Smearing Threshold — α=3/5 smeared 4D BD variance threshold (vanishes on (3/5,1), φ≡1 fails on [0,3/5]), ~58 m scale & >10 m Hubble-diamond witness; one chart, not full action, no collider transfer. -/

noncomputable section

open MeasureTheory Set Filter Topology Metric ProbabilityTheory
open scoped ContDiff NNReal ENNReal
open PhysProof.Pregeometry.DeSitterFourDimensional
open PhysProof.Pregeometry.DeSitterFourDimensionalSingleSet
open PhysProof.Pregeometry.BenincasaDowkerFourDimensional
open PhysProof.Pregeometry.PoissonSpatial
open PhysProof.SpacetimePointDictionary

namespace PhysProof.Pregeometry.SingleSetSmearingThreshold

def smearedVarBound4Sharp (H : ℝ) (p x : Event4) (M ρ ε : ℝ) : ℝ :=
  let T := (x.1 - p.1) / (-x.1)
  (10 ^ 13 : ℝ) * (M ^ 2 * T ^ 2 * (1 + T) ^ 10 / H ^ 2) *
    (ρ * ε ^ 2 * Real.sqrt (ε * ρ))

def smearingLengthScale (α ℓ R : ℝ) : ℝ :=
  ℓ ^ (1 - α) * R ^ α

def grainSprinklingDensity4 (ℓ : ℝ) : ℝ≥0 :=
  Real.toNNReal (1 / ℓ ^ 4)

def multiSetAverage4 (N : ℕ) (ρ ε : ℝ) (φ : Event4 → ℝ) (x : Event4)
    (v : Fin N → ℕ × (ℕ → Event4)) : ℝ :=
  (∑ i : Fin N, smearedSprinkledOperator4 ρ ε φ x (v i)) / (N : ℝ)

def planckLengthSI : ℝ := 1616255 / 10 ^ 41

def hubbleRadiusSI : ℝ := 137 * 10 ^ 24

private theorem circleMeasure_real_univ :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.real Set.univ = 2 * Real.pi := by
  rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin, Measure.real,
    EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal zero_le_one, ENNReal.toReal_ofReal Real.pi_pos.le]
  norm_num

private theorem integral_volumeIoiPow_one (g : ℝ → ℝ) :
    ∫ r : Set.Ioi (0 : ℝ), g r ∂(Measure.volumeIoiPow 1) = ∫ r in Set.Ioi (0 : ℝ), r * g r := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal, pow_one]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi fun a : ℝ => Real.toNNReal a • g a,
    setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_]
  · rw [NNReal.smul_def, Real.coe_toNNReal _ (le_of_lt hx), smul_eq_mul]
  · exact measurable_subtypeVal.real_toNNReal

private theorem polar2_measurePreserving :
    MeasurePreserving (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 2)))
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).comap
        (Subtype.val : ({(0 : EuclideanSpace ℝ (Fin 2))}ᶜ :
          Set (EuclideanSpace ℝ (Fin 2))) → EuclideanSpace ℝ (Fin 2)))
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.prod (Measure.volumeIoiPow 1)) := by
  have h := (volume : Measure (EuclideanSpace ℝ (Fin 2))).measurePreserving_homeomorphUnitSphereProd
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1 = 1 := by
    rw [finrank_euclideanSpace_fin]
  rw [hd] at h
  exact h

private theorem polar2_point
    (x : ({(0 : EuclideanSpace ℝ (Fin 2))}ᶜ : Set (EuclideanSpace ℝ (Fin 2)))) :
    ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 2)) x).2 : ℝ) •
      ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 2)) x).1 :
        EuclideanSpace ℝ (Fin 2)) = x := by
  have hx : ‖(x : EuclideanSpace ℝ (Fin 2))‖ ≠ 0 := norm_ne_zero_iff.mpr x.property
  rw [homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe, smul_smul,
    mul_inv_cancel₀ hx, one_smul]

private theorem integrable_polar2 {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : Integrable h) :
    Integrable (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Set.Ioi (0 : ℝ) =>
        h ((y.2 : ℝ) • (y.1 : EuclideanSpace ℝ (Fin 2))))
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.prod (Measure.volumeIoiPow 1)) := by
  have h1 := polar2_measurePreserving.integrable_comp_emb
    (g := fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Set.Ioi (0 : ℝ) =>
      h ((y.2 : ℝ) • (y.1 : EuclideanSpace ℝ (Fin 2))))
    (Homeomorph.measurableEmbedding _)
  rw [← h1]
  have h2 : IntegrableOn h ({(0 : EuclideanSpace ℝ (Fin 2))}ᶜ) := hh.integrableOn
  rw [integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl] at h2
  refine h2.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply, polar2_point]

private theorem integral_polar2 {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : Integrable h) :
    ∫ y, h y =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (∫ q in Set.Ioi (0 : ℝ), q * h (q • (u : EuclideanSpace ℝ (Fin 2))))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere := by
  have h1 := polar2_measurePreserving.integral_comp (Homeomorph.measurableEmbedding _)
    (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Set.Ioi (0 : ℝ) =>
      h ((y.2 : ℝ) • (y.1 : EuclideanSpace ℝ (Fin 2))))
  simp only [polar2_point] at h1
  rw [integral_subtype_comap (measurableSet_singleton _).compl h,
    restrict_compl_singleton, integral_prod _ (integrable_polar2 hh)] at h1
  rw [h1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  exact integral_volumeIoiPow_one fun q => h (q • (u : EuclideanSpace ℝ (Fin 2)))

private theorem integral_ball2_radial {s : ℝ} {f : ℝ → ℝ}
    (hf : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 2) => f ‖y‖)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) s)) :
    (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) s, f ‖y‖) =
      2 * Real.pi * ∫ q in Set.Ioo (0 : ℝ) s, q * f q := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ :=
    (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) s).indicator (fun y => f ‖y‖)
  have hg_int : Integrable g := hf.integrable_indicator Metric.isOpen_ball.measurableSet
  rw [← integral_indicator Metric.isOpen_ball.measurableSet]
  change (∫ y, g y) = _
  rw [integral_polar2 hg_int]
  have hinner : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (∫ q in Set.Ioi (0 : ℝ), q * g (q • (u : EuclideanSpace ℝ (Fin 2)))) =
        ∫ q in Set.Ioo (0 : ℝ) s, q * f q := by
    intro u
    have hcongr : Set.EqOn (fun q : ℝ => q * g (q • (u : EuclideanSpace ℝ (Fin 2))))
        ((Set.Ioo (0 : ℝ) s).indicator (fun q => q * f q)) (Set.Ioi (0 : ℝ)) := by
      intro q hq
      have hq0 : 0 < q := hq
      have hn : ‖q • (u : EuclideanSpace ℝ (Fin 2))‖ = q := by
        rw [norm_smul, Real.norm_of_nonneg hq0.le, mem_sphere_zero_iff_norm.mp u.property, mul_one]
      by_cases hlt : q < s
      · have hm : q • (u : EuclideanSpace ℝ (Fin 2)) ∈
            Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) s := by
          rw [Metric.mem_ball, dist_zero_right, hn]; exact hlt
        simp only [g, Set.indicator_of_mem hm,
          Set.indicator_of_mem (show q ∈ Set.Ioo (0 : ℝ) s from ⟨hq0, hlt⟩), hn]
      · have hnm : q • (u : EuclideanSpace ℝ (Fin 2)) ∉
            Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) s := by
          rw [Metric.mem_ball, dist_zero_right, hn]; exact hlt
        have hni : q ∉ Set.Ioo (0 : ℝ) s := fun h => hlt h.2
        simp only [g, Set.indicator_of_notMem hnm, Set.indicator_of_notMem hni, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_self_of_subset_left Set.Ioo_subset_Ioi_self]
  simp_rw [hinner]
  rw [integral_const, smul_eq_mul, circleMeasure_real_univ]

private theorem exists_space3_split_equiv :
    ∃ e : Space3 ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 2),
      MeasurePreserving e (volume : Measure Space3)
        ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin 2)))) ∧
      (∀ (w0 : ℝ) (wp : EuclideanSpace ℝ (Fin 2)), ‖e.symm (w0, wp)‖ ^ 2 = w0 ^ 2 + ‖wp‖ ^ 2) ∧
      (∀ (w0 : ℝ) (wp : EuclideanSpace ℝ (Fin 2)),
        inner ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (e.symm (w0, wp)) = w0) := by
  let e : Space3 ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 2) :=
    ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))
  have happly : ∀ (w0 : ℝ) (wp : EuclideanSpace ℝ (Fin 2)),
      e.symm (w0, wp) = WithLp.toLp 2 ![w0, wp 0, wp 1] := fun w0 wp => by
    ext i; fin_cases i <;> rfl
  refine ⟨e,
    ((MeasurePreserving.id (volume : Measure ℝ)).prod
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm).comp
      ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).comp
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))),
    fun w0 wp => by
      rw [happly, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_three, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring,
    fun w0 wp => by
      rw [happly, PiLp.inner_apply, Fin.sum_univ_three]
      simp⟩

private theorem exists_isometry_single_zero {e : Space3} (he : ‖e‖ = 1) :
    ∃ L : Space3 ≃ₗᵢ[ℝ] Space3, L (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = e := by
  let e0 : Space3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have he0 : ‖e0‖ = 1 := by simp [e0]
  by_cases hEq : e = e0
  · exact ⟨LinearIsometryEquiv.refl ℝ Space3, hEq.symm⟩
  · let d : Space3 := e - e0
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr hEq
    have hdn : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hd_ne
    let u : Space3 := ‖d‖⁻¹ • d
    have hu : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hdn]
    have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    have hnorm_aux : ∀ (w v : Space3), inner ℝ w w = 1 →
        ‖v - (2 * inner ℝ w v) • w‖ = ‖v‖ := by
      intro w v hww
      have hsq : ‖v - (2 * inner ℝ w v) • w‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
          inner_smul_left, inner_smul_right, real_inner_comm v w, hww]
        simp only [conj_trivial]
        ring
      nlinarith [norm_nonneg (v - (2 * inner ℝ w v) • w), norm_nonneg v]
    let f : Space3 →ₗ[ℝ] Space3 :=
      { toFun := fun v => v - (2 * inner ℝ u v) • u
        map_add' := fun v w => by
          rw [inner_add_right, mul_add, add_smul]
          abel
        map_smul' := fun c v => by
          simp only [RingHom.id_apply, inner_smul_right, smul_sub, smul_smul]
          congr 2; ring }
    have hinv : Function.Involutive f := fun v => by
      change (v - (2 * inner ℝ u v) • u) -
          (2 * inner ℝ u (v - (2 * inner ℝ u v) • u)) • u = v
      rw [inner_sub_right, inner_smul_right, huu, mul_one]
      have hcoef : 2 * (inner ℝ u v - 2 * inner ℝ u v) = -(2 * inner ℝ u v) := by ring
      rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hnorm : ∀ v : Space3, ‖f v‖ = ‖v‖ := fun v => hnorm_aux u v huu
    let L : Space3 ≃ₗᵢ[ℝ] Space3 :=
      { LinearEquiv.ofInvolutive f hinv with
        norm_map' := hnorm }
    refine ⟨L, ?_⟩
    change e0 - (2 * inner ℝ u e0) • u = e
    have hdsq : ‖d‖ ^ 2 = 2 - 2 * inner ℝ e e0 := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp only [d]
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, real_inner_comm e0 e, he, he0]
      ring
    have hde0 : inner ℝ d e0 = -(‖d‖ ^ 2 / 2) := by
      dsimp only [d]
      rw [inner_sub_left, real_inner_self_eq_norm_sq, he0]
      linarith
    have hue0 : 2 * inner ℝ u e0 = -‖d‖ := by
      dsimp only [u]
      rw [inner_smul_left, conj_trivial, hde0]
      field_simp [hdn]
    rw [hue0]
    dsimp only [u]
    rw [smul_smul, neg_mul, mul_inv_cancel₀ hdn, neg_one_smul, sub_neg_eq_add]
    dsimp only [d]
    abel

private theorem integral_exp_neg_mul_sq_Ioi {c : ℝ} (hc : 0 < c) :
    (∫ u in Set.Ioi (0 : ℝ), Real.exp (-(c * u ^ 2))) * (2 * Real.sqrt c) =
      Real.sqrt Real.pi := by
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hcomp := integral_comp_mul_left_Ioi' (fun w : ℝ => Real.exp (-w ^ 2)) 0 hsc
  rw [mul_zero] at hcomp
  have hrew : (fun v : ℝ => Real.exp (-(Real.sqrt c * v) ^ 2)) =
      fun v : ℝ => Real.exp (-(c * v ^ 2)) := by
    funext v; rw [mul_pow, Real.sq_sqrt hc.le]
  rw [hrew] at hcomp
  have h0 : (∫ w in Set.Ioi (0 : ℝ), Real.exp (-w ^ 2)) = Real.sqrt Real.pi / 2 := by
    have h := gaussMoment_zero
    unfold gaussMoment at h
    simpa using h
  have hmul : Real.sqrt c * (∫ v in Set.Ioi (0 : ℝ), Real.exp (-(c * v ^ 2))) =
      Real.sqrt Real.pi / 2 := by
    rw [← smul_eq_mul, hcomp, h0]
  linarith

private theorem integrableOn_exp_neg_mul_sq_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun u : ℝ => Real.exp (-(c * u ^ 2))) (Set.Ioi (0 : ℝ)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq hc (s := (0 : ℝ)) (by norm_num)
  refine (h.integrableOn (s := Set.Ioi 0)).congr_fun (fun v _ => by simp) measurableSet_Ioi

private theorem integral_exp_neg_mul_sq_Ioo_le {c R : ℝ} (hc : 0 < c) :
    (∫ u in Set.Ioo (0 : ℝ) R, Real.exp (-(c * u ^ 2))) * (2 * Real.sqrt c) ≤
      Real.sqrt Real.pi := by
  rw [← integral_exp_neg_mul_sq_Ioi hc]
  exact mul_le_mul_of_nonneg_right
    (setIntegral_mono_set (integrableOn_exp_neg_mul_sq_Ioi hc)
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (Filter.Eventually.of_forall Set.Ioo_subset_Ioi_self))
    (by positivity)

private theorem integral_exp_cone_radial_le {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    IntegrableOn
      (fun q : ℝ => if q ^ 2 < s ^ 2 ∧ 0 < Real.sqrt (s ^ 2 - q ^ 2) then
        q / Real.sqrt (s ^ 2 - q ^ 2) *
          Real.exp (-(c * (s - Real.sqrt (s ^ 2 - q ^ 2)) ^ 2)) else 0)
      (Set.Ioo (0 : ℝ) s) ∧
    (∫ q in Set.Ioo (0 : ℝ) s,
        if q ^ 2 < s ^ 2 ∧ 0 < Real.sqrt (s ^ 2 - q ^ 2) then
          q / Real.sqrt (s ^ 2 - q ^ 2) *
            Real.exp (-(c * (s - Real.sqrt (s ^ 2 - q ^ 2)) ^ 2)) else 0) *
      (2 * Real.sqrt c) ≤ Real.sqrt Real.pi := by
  let g : ℝ → ℝ := fun q =>
    q / Real.sqrt (s ^ 2 - q ^ 2) * Real.exp (-(c * (s - Real.sqrt (s ^ 2 - q ^ 2)) ^ 2))
  let t : ℕ → ℝ := fun n => s * ((n : ℝ) + 1) / ((n : ℝ) + 2)
  have ht_pos : ∀ n : ℕ, 0 < t n := fun n => by dsimp only [t]; positivity
  have ht_lt : ∀ n : ℕ, t n < s := fun n => by
    dsimp only [t]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
    nlinarith
  have ht_mono : Monotone t := fun m n hmn => by
    dsimp only [t]
    have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hunion : (⋃ n : ℕ, Set.Ioo (0 : ℝ) (t n)) = Set.Ioo (0 : ℝ) s := by
    ext q
    simp only [Set.mem_iUnion, Set.mem_Ioo]
    constructor
    · rintro ⟨n, hq0, hqn⟩; exact ⟨hq0, hqn.trans (ht_lt n)⟩
    · rintro ⟨hq0, hqs⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (s / (s - q))
      refine ⟨n, hq0, ?_⟩
      dsimp only [t]
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      have hsq : 0 < s - q := sub_pos.mpr hqs
      have h1 : s < (n : ℝ) * (s - q) := (div_lt_iff₀ hsq).mp hn
      nlinarith
  have hg_meas : Measurable g := by dsimp only [g]; fun_prop
  have hg_nn : ∀ q ∈ Set.Ioo (0 : ℝ) s, 0 ≤ g q := fun q hq => by
    dsimp only [g]
    exact mul_nonneg (div_nonneg hq.1.le (Real.sqrt_nonneg _)) (Real.exp_pos _).le
  have hpiece : ∀ n : ℕ, (∫ q in Set.Ioo (0 : ℝ) (t n), g q) ≤
      Real.sqrt Real.pi / (2 * Real.sqrt c) := by
    intro n
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (ht_pos n).le]
    let φ : ℝ → ℝ := fun q => s - Real.sqrt (s ^ 2 - q ^ 2)
    let φ' : ℝ → ℝ := fun q => q / Real.sqrt (s ^ 2 - q ^ 2)
    have hpos_on : ∀ q ∈ Set.uIcc (0 : ℝ) (t n), 0 < s ^ 2 - q ^ 2 := by
      intro q hq
      rw [Set.uIcc_of_le (ht_pos n).le] at hq
      have hqt : q < s := hq.2.trans_lt (ht_lt n)
      nlinarith [hq.1]
    have hderiv : ∀ q ∈ Set.uIcc (0 : ℝ) (t n), HasDerivAt φ (φ' q) q := by
      intro q hq
      have hp := hpos_on q hq
      have h1 : HasDerivAt (fun x : ℝ => s ^ 2 - x ^ 2) (-(2 * q)) q := by
        have h := (hasDerivAt_const q (s ^ 2)).sub (hasDerivAt_pow 2 q)
        exact h.congr_deriv (by ring)
      have h2 : HasDerivAt (fun x : ℝ => Real.sqrt (s ^ 2 - x ^ 2))
          (-(2 * q) / (2 * Real.sqrt (s ^ 2 - q ^ 2))) q := by
        have h := h1.sqrt hp.ne'
        exact h.congr_deriv (by ring)
      have h3 := (hasDerivAt_const q s).sub h2
      refine h3.congr_deriv ?_
      dsimp only [φ']
      have hsq_ne : Real.sqrt (s ^ 2 - q ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
      field_simp [hsq_ne]
      ring
    have hcont' : ContinuousOn φ' (Set.uIcc (0 : ℝ) (t n)) :=
      continuousOn_id.div
        (Real.continuous_sqrt.continuousOn.comp
          (continuousOn_const.sub (continuousOn_id.pow 2)) (fun _ _ => Set.mem_univ _))
        fun q hq => (Real.sqrt_pos.mpr (hpos_on q hq)).ne'
    have hsub := intervalIntegral.integral_comp_mul_deriv hderiv hcont'
      (g := fun u : ℝ => Real.exp (-(c * u ^ 2))) (by fun_prop)
    have hrew : (∫ q in (0 : ℝ)..t n, g q) =
        ∫ q in (0 : ℝ)..t n, ((fun u : ℝ => Real.exp (-(c * u ^ 2))) ∘ φ) q * φ' q := by
      refine intervalIntegral.integral_congr fun q _ => ?_
      dsimp only [g, φ, φ', Function.comp_apply]; ring
    rw [hrew, hsub]
    have hφ0 : φ 0 = 0 := by
      simp [φ, Real.sqrt_sq hs.le]
    have hφt_nn : 0 ≤ φ (t n) := by
      dsimp only [φ]
      have hle : Real.sqrt (s ^ 2 - t n ^ 2) ≤ s := by
        rw [Real.sqrt_le_left hs.le]; nlinarith
      linarith
    rw [hφ0, intervalIntegral.integral_of_le hφt_nn, integral_Ioc_eq_integral_Ioo]
    exact (le_div_iff₀ (by positivity)).mpr (integral_exp_neg_mul_sq_Ioo_le hc)
  have hpiece_int : ∀ n : ℕ, IntegrableOn g (Set.Ioo (0 : ℝ) (t n)) := fun n => by
    have hcont : ContinuousOn g (Set.Icc (0 : ℝ) (t n)) := by
      refine (continuousOn_id.div
        (Real.continuous_sqrt.continuousOn.comp
          (continuousOn_const.sub (continuousOn_id.pow 2)) (fun _ _ => Set.mem_univ _))
        fun q hq => (Real.sqrt_pos.mpr (by
          change 0 < s ^ 2 - q ^ 2
          have hqt : q < s := hq.2.trans_lt (ht_lt n)
          nlinarith [hq.1])).ne').mul ?_
      fun_prop
    exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hlint_le : (∫⁻ q in Set.Ioo (0 : ℝ) s, ENNReal.ofReal (g q)) ≤
      ENNReal.ofReal (Real.sqrt Real.pi / (2 * Real.sqrt c)) := by
    have hlim := MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone
      (μ := (volume : Measure ℝ))
      (f := fun n q => (Set.Ioo (0 : ℝ) (t n)).indicator (fun q => ENNReal.ofReal (g q)) q)
      (F := (Set.Ioo (0 : ℝ) s).indicator (fun q => ENNReal.ofReal (g q)))
      (fun n => (hg_meas.ennreal_ofReal.indicator measurableSet_Ioo).aemeasurable)
      (Filter.Eventually.of_forall fun q m n hmn => by
        by_cases hm : q ∈ Set.Ioo (0 : ℝ) (t m)
        · have hn : q ∈ Set.Ioo (0 : ℝ) (t n) := ⟨hm.1, hm.2.trans_le (ht_mono hmn)⟩
          simp [Set.indicator_of_mem hm, Set.indicator_of_mem hn]
        · simp [Set.indicator_of_notMem hm])
      (Filter.Eventually.of_forall fun q => by
        by_cases hq : q ∈ Set.Ioo (0 : ℝ) s
        · rw [← hunion, Set.mem_iUnion] at hq
          obtain ⟨n0, hn0⟩ := hq
          refine tendsto_atTop_of_eventually_const (i₀ := n0) fun n hn => ?_
          have hqn : q ∈ Set.Ioo (0 : ℝ) (t n) := ⟨hn0.1, hn0.2.trans_le (ht_mono hn)⟩
          have hqs : q ∈ Set.Ioo (0 : ℝ) s := ⟨hn0.1, hn0.2.trans (ht_lt n0)⟩
          simp [Set.indicator_of_mem hqn, Set.indicator_of_mem hqs]
        · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
          have hqn : q ∉ Set.Ioo (0 : ℝ) (t n) := fun h =>
            hq ⟨h.1, h.2.trans (ht_lt n)⟩
          simp [Set.indicator_of_notMem hqn, Set.indicator_of_notMem hq])
    rw [← lintegral_indicator measurableSet_Ioo]
    refine le_of_tendsto hlim (Filter.Eventually.of_forall fun n => ?_)
    rw [lintegral_indicator measurableSet_Ioo,
      ← ofReal_integral_eq_lintegral_ofReal (hpiece_int n)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun q hq =>
          hg_nn q ⟨hq.1, hq.2.trans (ht_lt n)⟩)]
    exact ENNReal.ofReal_le_ofReal (hpiece n)
  have hint : IntegrableOn g (Set.Ioo (0 : ℝ) s) := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioo hg_nn)]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  have heq_on : Set.EqOn g (fun q : ℝ =>
      if q ^ 2 < s ^ 2 ∧ 0 < Real.sqrt (s ^ 2 - q ^ 2) then
        q / Real.sqrt (s ^ 2 - q ^ 2) *
          Real.exp (-(c * (s - Real.sqrt (s ^ 2 - q ^ 2)) ^ 2)) else 0)
      (Set.Ioo (0 : ℝ) s) := fun q hq => by
    have hsq : q ^ 2 < s ^ 2 := by nlinarith [hq.1, hq.2]
    dsimp only [g]
    rw [ite_eq_left ⟨hsq, Real.sqrt_pos.mpr (by linarith)⟩]
  refine ⟨hint.congr_fun heq_on measurableSet_Ioo, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioo heq_on,
    ← le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt c)]
  have hof := ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioo hg_nn)
  rw [← hof] at hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint_le

private theorem integral_exp_cone_quartic_le {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    (∫ q in Set.Ioo (0 : ℝ) s, q * Real.exp (-(c * q ^ 4))) * (4 * Real.sqrt c) ≤
      Real.sqrt Real.pi := by
  rw [← le_div_iff₀ (by positivity : 0 < 4 * Real.sqrt c)]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.le]
  have hderiv : ∀ q ∈ Set.uIcc (0 : ℝ) s, HasDerivAt (fun x : ℝ => x ^ 2) (2 * q) q :=
    fun q _ => (hasDerivAt_pow 2 q).congr_deriv (by ring)
  have hsub := intervalIntegral.integral_comp_mul_deriv hderiv
    (continuous_const.mul continuous_id).continuousOn
    (g := fun u : ℝ => Real.exp (-(c * u ^ 2))) (by fun_prop)
  have hrew : (∫ q in (0 : ℝ)..s, q * Real.exp (-(c * q ^ 4))) =
      (1 / 2 : ℝ) * ∫ q in (0 : ℝ)..s,
        ((fun u : ℝ => Real.exp (-(c * u ^ 2))) ∘ (fun x : ℝ => x ^ 2)) q * (2 * q) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun q _ => ?_
    simp only [Function.comp_apply]
    have h4 : (q ^ 2) ^ 2 = q ^ 4 := by ring
    rw [h4]; ring
  rw [hrew, hsub, zero_pow two_ne_zero, intervalIntegral.integral_of_le (sq_nonneg s),
    integral_Ioc_eq_integral_Ioo]
  have hle := (le_div_iff₀ (by positivity)).mpr (integral_exp_neg_mul_sq_Ioo_le (R := s ^ 2) hc)
  have hmul := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 1 / 2)
  refine hmul.trans (le_of_eq ?_)
  ring

private theorem integral_sq_gauss_cut_Ioi_le {b T : ℝ} (hb : 0 < b) (hT : 0 < T) :
    IntegrableOn
      (fun v : ℝ => (∫ s in Set.Ioo (0 : ℝ) T, Real.exp (-(4 * b * v ^ 2 * s ^ 2))) ^ 2)
      (Set.Ioi (0 : ℝ)) ∧
    (∫ v in Set.Ioi (0 : ℝ),
        (∫ s in Set.Ioo (0 : ℝ) T, Real.exp (-(4 * b * v ^ 2 * s ^ 2))) ^ 2) *
      (2 * Real.sqrt b) ≤ Real.sqrt Real.pi * T := by
  let v0 : ℝ := Real.sqrt Real.pi / (4 * Real.sqrt b * T)
  have hv0 : 0 < v0 := by dsimp only [v0]; positivity
  let F : ℝ → ℝ := fun v =>
    (∫ s in Set.Ioo (0 : ℝ) T, Real.exp (-(4 * b * v ^ 2 * s ^ 2))) ^ 2
  let G : ℝ → ℝ := fun v =>
    if v ≤ v0 then T ^ 2 else Real.pi / (16 * b * v ^ 2)
  have hF_le : ∀ v : ℝ, 0 < v → F v ≤ G v := by
    intro v hv
    dsimp only [F, G]
    have hinner_nn : 0 ≤ ∫ s in Set.Ioo (0 : ℝ) T, Real.exp (-(4 * b * v ^ 2 * s ^ 2)) :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ => (Real.exp_pos _).le
    split_ifs with hle
    · have h1 : (∫ s in Set.Ioo (0 : ℝ) T, Real.exp (-(4 * b * v ^ 2 * s ^ 2))) ≤ T := by
        have hint_lhs : IntegrableOn (fun s : ℝ => Real.exp (-(4 * b * v ^ 2 * s ^ 2)))
            (Set.Ioo (0 : ℝ) T) :=
          ((by fun_prop : Continuous fun s : ℝ =>
            Real.exp (-(4 * b * v ^ 2 * s ^ 2))).continuousOn.integrableOn_Icc).mono_set
            Set.Ioo_subset_Icc_self
        have hint_rhs : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo (0 : ℝ) T) :=
          integrableOn_const (hs := measure_Ioo_lt_top.ne)
        calc
          (∫ s in Set.Ioo (0 : ℝ) T, Real.exp (-(4 * b * v ^ 2 * s ^ 2)))
              ≤ ∫ _ in Set.Ioo (0 : ℝ) T, (1 : ℝ) :=
                setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo fun s _ =>
                  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
          _ = T := by
                rw [setIntegral_const, Measure.real, Real.volume_Ioo,
                  ENNReal.toReal_ofReal (by linarith), smul_eq_mul, mul_one, sub_zero]
      exact pow_le_pow_left₀ hinner_nn h1 2
    · have h2 := (le_div_iff₀ (by positivity)).mpr
        (integral_exp_neg_mul_sq_Ioo_le (c := 4 * b * v ^ 2) (R := T) (by positivity))
      have hsq : Real.sqrt (4 * b * v ^ 2) = 2 * Real.sqrt b * v := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
          show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
          Real.sqrt_sq hv.le]
      rw [hsq] at h2
      have hpow := pow_le_pow_left₀ hinner_nn h2 2
      refine hpow.trans (le_of_eq ?_)
      rw [div_pow, Real.sq_sqrt Real.pi_pos.le, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt hb.le]
      ring
  have hGl : Set.EqOn G (fun _ => T ^ 2) (Set.Ioc (0 : ℝ) v0) := fun v hv => by
    dsimp only [G]; rw [ite_eq_left hv.2]
  have hGr : Set.EqOn G (fun v => (Real.pi / (16 * b)) * v ^ (-(2 : ℝ))) (Set.Ioi v0) := by
    intro v hv
    dsimp only [G]
    rw [ite_eq_right (not_le.mpr hv), Real.rpow_neg (hv0.trans hv).le,
      show (v : ℝ) ^ (2 : ℝ) = v ^ 2 by norm_cast]
    ring
  have hG_int_left : IntegrableOn G (Set.Ioc (0 : ℝ) v0) :=
    (integrableOn_const (C := T ^ 2) (hs := measure_Ioc_lt_top.ne)).congr_fun hGl.symm
      measurableSet_Ioc
  have hG_int_right : IntegrableOn G (Set.Ioi v0) := by
    have hpow : IntegrableOn (fun v : ℝ => (Real.pi / (16 * b)) * v ^ (-(2 : ℝ))) (Set.Ioi v0) :=
      (integrableOn_Ioi_rpow_of_lt (a := -2) (c := v0) (by norm_num) hv0).const_mul
        (Real.pi / (16 * b))
    exact hpow.congr_fun hGr.symm measurableSet_Ioi
  have hG_int : IntegrableOn G (Set.Ioi (0 : ℝ)) := by
    have hunion : Set.Ioc (0 : ℝ) v0 ∪ Set.Ioi v0 = Set.Ioi (0 : ℝ) :=
      Set.Ioc_union_Ioi_eq_Ioi hv0.le
    rw [← hunion]
    exact hG_int_left.union hG_int_right
  have hF_meas : Measurable F := by
    have hsm : StronglyMeasurable (fun p : ℝ × ℝ =>
        (Set.Ioo (0 : ℝ) T).indicator (fun s => Real.exp (-(4 * b * p.1 ^ 2 * s ^ 2))) p.2) := by
      have hm : Measurable (fun p : ℝ × ℝ =>
          (Set.Ioo (0 : ℝ) T).indicator (fun s => Real.exp (-(4 * b * p.1 ^ 2 * s ^ 2))) p.2) := by
        have hS : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Set.Ioo (0 : ℝ) T} :=
          measurableSet_Ioo.preimage measurable_snd
        have heq : (fun p : ℝ × ℝ =>
            (Set.Ioo (0 : ℝ) T).indicator (fun s => Real.exp (-(4 * b * p.1 ^ 2 * s ^ 2))) p.2) =
            {p : ℝ × ℝ | p.2 ∈ Set.Ioo (0 : ℝ) T}.indicator
              (fun p => Real.exp (-(4 * b * p.1 ^ 2 * p.2 ^ 2))) := by
          funext ⟨v, s⟩
          by_cases hs : s ∈ Set.Ioo (0 : ℝ) T
          · rw [Set.indicator_of_mem hs,
              Set.indicator_of_mem (show (v, s) ∈ {p : ℝ × ℝ | p.2 ∈ Set.Ioo (0 : ℝ) T} from hs)]
          · rw [Set.indicator_of_notMem hs,
              Set.indicator_of_notMem
                (show (v, s) ∉ {p : ℝ × ℝ | p.2 ∈ Set.Ioo (0 : ℝ) T} from hs)]
        rw [heq]
        exact (by fun_prop : Measurable fun p : ℝ × ℝ =>
          Real.exp (-(4 * b * p.1 ^ 2 * p.2 ^ 2))).indicator hS
      exact hm.stronglyMeasurable
    have hint_m : Measurable (fun v : ℝ =>
        ∫ s in Set.Ioo (0 : ℝ) T, Real.exp (-(4 * b * v ^ 2 * s ^ 2))) := by
      have hrew : (fun v : ℝ => ∫ s in Set.Ioo (0 : ℝ) T, Real.exp (-(4 * b * v ^ 2 * s ^ 2))) =
          fun v => ∫ s, (Set.Ioo (0 : ℝ) T).indicator
            (fun s => Real.exp (-(4 * b * v ^ 2 * s ^ 2))) s := by
        funext v; rw [integral_indicator measurableSet_Ioo]
      rw [hrew]
      exact hsm.integral_prod_right.measurable
    exact hint_m.pow_const 2
  have hF_int : IntegrableOn F (Set.Ioi (0 : ℝ)) := by
    refine hG_int.mono' hF_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hF_le v hv
  refine ⟨hF_int, ?_⟩
  rw [← le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt b)]
  have hmono : (∫ v in Set.Ioi (0 : ℝ), F v) ≤ ∫ v in Set.Ioi (0 : ℝ), G v :=
    setIntegral_mono_on hF_int hG_int measurableSet_Ioi hF_le
  refine hmono.trans ?_
  have hunion : Set.Ioc (0 : ℝ) v0 ∪ Set.Ioi v0 = Set.Ioi (0 : ℝ) :=
    Set.Ioc_union_Ioi_eq_Ioi hv0.le
  rw [← hunion, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    hG_int_left hG_int_right]
  have hleft_val : (∫ v in Set.Ioc (0 : ℝ) v0, G v) = T ^ 2 * v0 := by
    rw [setIntegral_congr_fun measurableSet_Ioc hGl,
      setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hv0.le, smul_eq_mul, mul_comm]
  have hright_val : (∫ v in Set.Ioi v0, G v) = Real.pi / (16 * b * v0) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hGr,
      integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hv0]
    have hpow : v0 ^ (-(2 : ℝ) + 1) = v0⁻¹ := by
      rw [show -(2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    rw [hpow]
    have h1 : -(2 : ℝ) + 1 = -1 := by norm_num
    rw [h1]
    field_simp [hb.ne', hv0.ne']
  rw [hleft_val, hright_val]
  dsimp only [v0]
  have hspi : (Real.sqrt Real.pi) ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hsb : (Real.sqrt b) ^ 2 = b := Real.sq_sqrt hb.le
  have hsb_ne : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  have hspi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  refine le_of_eq ?_
  field_simp [hT.ne', hb.ne', hsb_ne, hspi_ne]
  rw [hspi, hsb]
  ring

private theorem integral_exp_ball3_cone_step
    {s r b : ℝ} (hs : 0 < s) (hr : 0 < r) (hb : 0 < b) {e : Space3} (he : ‖e‖ = 1) :
    Real.sqrt b * (∫ w in Metric.ball (0 : Space3) s,
      Real.exp (-(b * ((s ^ 2 - ‖w‖ ^ 2) + 2 * r * (s - inner ℝ e w)) ^ 2))) ≤
    (2 * Real.pi * Real.sqrt Real.pi) *
      ∫ q in Set.Ioo (0 : ℝ) s,
        if q ^ 2 < s ^ 2 then
          q / (Real.sqrt (s ^ 2 - q ^ 2) + 2 * r) *
            Real.exp (-(4 * b * r ^ 2 * (s - Real.sqrt (s ^ 2 - q ^ 2)) ^ 2))
        else 0 := by
  rw [← le_div_iff₀' (Real.sqrt_pos.mpr hb), mul_div_right_comm,
    setIntegral_congr_fun measurableSet_Ioo fun q hq => ite_eq_left (by nlinarith [hq.1, hq.2])]
  obtain ⟨L, hLe⟩ := exists_isometry_single_zero he
  let e0 : Space3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let h0 : Space3 → ℝ := (Metric.ball (0 : Space3) s).indicator fun w =>
    Real.exp (-(b * ((s ^ 2 - ‖w‖ ^ 2) + 2 * r * (s - inner ℝ e0 w)) ^ 2))
  let h1 : Space3 → ℝ := (Metric.ball (0 : Space3) s).indicator fun w =>
    Real.exp (-(b * ((s ^ 2 - ‖w‖ ^ 2) + 2 * r * (s - inner ℝ e w)) ^ 2))
  have hrot : (∫ w in Metric.ball (0 : Space3) s,
      Real.exp (-(b * ((s ^ 2 - ‖w‖ ^ 2) + 2 * r * (s - inner ℝ e w)) ^ 2))) =
      ∫ w, h0 w := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet]
    change (∫ w, h1 w) = ∫ w, h0 w
    rw [← L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding h1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    have hm : L w ∈ Metric.ball (0 : Space3) s ↔ w ∈ Metric.ball (0 : Space3) s := by
      rw [Metric.mem_ball, Metric.mem_ball, dist_zero_right, dist_zero_right, L.norm_map]
    by_cases hw : w ∈ Metric.ball (0 : Space3) s
    · dsimp only [h1, h0]
      rw [Set.indicator_of_mem (hm.mpr hw), Set.indicator_of_mem hw, L.norm_map, ← hLe,
        L.inner_map_map]
    · dsimp only [h1, h0]
      rw [Set.indicator_of_notMem (fun c => hw (hm.mp c)), Set.indicator_of_notMem hw]
  rw [hrot]
  have hh0_int : Integrable h0 := by
    have hfin : (volume : Measure Space3) (Metric.ball (0 : Space3) s) ≠ ⊤ :=
      (measure_ball_lt_top (x := (0 : Space3)) (r := s)).ne
    have h1int : Integrable ((Metric.ball (0 : Space3) s).indicator (fun _ : Space3 => (1 : ℝ))) :=
      (integrableOn_const (C := (1 : ℝ)) (hs := hfin)).integrable_indicator
        Metric.isOpen_ball.measurableSet
    refine h1int.mono'
      ((by fun_prop : Continuous fun w : Space3 =>
        Real.exp (-(b * ((s ^ 2 - ‖w‖ ^ 2) +
          2 * r * (s - inner ℝ e0 w)) ^ 2))).measurable.indicator
        Metric.isOpen_ball.measurableSet).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => ?_)
    dsimp only [h0]
    by_cases hw : w ∈ Metric.ball (0 : Space3) s
    · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    · simp [Set.indicator_of_notMem hw]
  obtain ⟨space3SplitEquiv, measurePreserving_space3SplitEquiv,
    space3SplitEquiv_symm_norm_sq, space3SplitEquiv_symm_inner_single0⟩ :=
    exists_space3_split_equiv
  have hcomp_eq : (∫ w, h0 w) =
      ∫ p : ℝ × (EuclideanSpace ℝ (Fin 2)), h0 (space3SplitEquiv.symm p)
        ∂((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin 2)))) := by
    rw [← measurePreserving_space3SplitEquiv.symm.integral_comp
      space3SplitEquiv.symm.measurableEmbedding h0]
  have hcomp_int : Integrable (fun p : ℝ × (EuclideanSpace ℝ (Fin 2)) => h0 (space3SplitEquiv.symm p))
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :=
    (measurePreserving_space3SplitEquiv.symm.integrable_comp_emb
      space3SplitEquiv.symm.measurableEmbedding).mpr hh0_int
  rw [hcomp_eq, integral_prod_symm _ hcomp_int]
  let g2 : (EuclideanSpace ℝ (Fin 2)) → ℝ := fun wp =>
    (Real.sqrt Real.pi / (Real.sqrt b * (Real.sqrt (s ^ 2 - ‖wp‖ ^ 2) + 2 * r))) *
      Real.exp (-(4 * b * r ^ 2 * (s - Real.sqrt (s ^ 2 - ‖wp‖ ^ 2)) ^ 2))
  have hslice : ∀ wp : (EuclideanSpace ℝ (Fin 2)),
      (∫ w0 : ℝ, h0 (space3SplitEquiv.symm (w0, wp))) ≤
        (Metric.ball (0 : (EuclideanSpace ℝ (Fin 2))) s).indicator g2 wp := by
    intro wp
    by_cases hwp : wp ∈ Metric.ball (0 : (EuclideanSpace ℝ (Fin 2))) s
    · rw [Set.indicator_of_mem hwp]
      have hqn : ‖wp‖ < s := by rwa [Metric.mem_ball, dist_zero_right] at hwp
      set wm : ℝ := Real.sqrt (s ^ 2 - ‖wp‖ ^ 2)
      have hwm_pos : 0 < wm := Real.sqrt_pos.mpr (by nlinarith [norm_nonneg wp])
      have hwm_sq : wm ^ 2 = s ^ 2 - ‖wp‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg wp])
      have hwm_le : wm ≤ s := by
        dsimp only [wm]; rw [Real.sqrt_le_left hs.le]; nlinarith [norm_nonneg wp]
      have hpt : ∀ w0 : ℝ, h0 (space3SplitEquiv.symm (w0, wp)) =
          (Set.Ioo (-wm) wm).indicator
            (fun w0 => Real.exp (-(b * ((wm ^ 2 - w0 ^ 2) + 2 * r * (s - w0)) ^ 2))) w0 := by
        intro w0
        have hiff : space3SplitEquiv.symm (w0, wp) ∈ Metric.ball (0 : Space3) s ↔
            w0 ∈ Set.Ioo (-wm) wm := by
          rw [Metric.mem_ball, dist_zero_right, Set.mem_Ioo]
          have hnsq := space3SplitEquiv_symm_norm_sq w0 wp
          constructor
          · intro hlt
            have h1 : w0 ^ 2 < wm ^ 2 := by
              have h2 : ‖space3SplitEquiv.symm (w0, wp)‖ ^ 2 < s ^ 2 :=
                pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
              linarith
            have habs : |w0| < wm := by
              have := sq_lt_sq.mp h1
              rwa [abs_of_pos hwm_pos] at this
            exact abs_lt.mp habs
          · rintro ⟨h1, h2⟩
            have hsq : w0 ^ 2 < wm ^ 2 := by nlinarith [h1, h2]
            have hnsq_lt : ‖space3SplitEquiv.symm (w0, wp)‖ ^ 2 < s ^ 2 := by linarith
            nlinarith [norm_nonneg (space3SplitEquiv.symm (w0, wp))]
        by_cases hm : w0 ∈ Set.Ioo (-wm) wm
        · rw [Set.indicator_of_mem hm]
          dsimp only [h0]
          rw [Set.indicator_of_mem (hiff.mpr hm), space3SplitEquiv_symm_norm_sq,
            space3SplitEquiv_symm_inner_single0]
          congr 4
          linarith
        · rw [Set.indicator_of_notMem hm]
          dsimp only [h0]
          rw [Set.indicator_of_notMem (fun c => hm (hiff.mp c))]
      simp_rw [hpt]
      rw [integral_indicator measurableSet_Ioo]
      let K : ℝ := wm + 2 * r
      have hK_pos : 0 < K := by dsimp only [K]; positivity
      have hZ_nn : 0 ≤ 2 * r * (s - wm) := by nlinarith
      let f_dom : ℝ → ℝ := fun w0 =>
        Real.exp (-(4 * b * r ^ 2 * (s - wm) ^ 2)) *
          Real.exp (-(b * K ^ 2 * (wm - |w0|) ^ 2))
      have hdom_pt : ∀ w0 ∈ Set.Ioo (-wm) wm,
          Real.exp (-(b * ((wm ^ 2 - w0 ^ 2) + 2 * r * (s - w0)) ^ 2)) ≤ f_dom w0 := by
        intro w0 hw0
        dsimp only [f_dom]
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hY_ge : K * (wm - |w0|) ≤ (wm ^ 2 - w0 ^ 2) + 2 * r * (wm - w0) := by
          have habs_le : |w0| ≤ wm := le_of_lt (abs_lt.mpr hw0)
          have hsq_eq : wm ^ 2 - w0 ^ 2 = (wm + |w0|) * (wm - |w0|) := by
            rw [← sq_abs w0]; ring
          have h1 : wm * (wm - |w0|) ≤ wm ^ 2 - w0 ^ 2 := by
            rw [hsq_eq]; nlinarith [abs_nonneg w0, sub_nonneg.mpr habs_le]
          have h2 : wm - |w0| ≤ wm - w0 := by linarith [le_abs_self w0]
          dsimp only [K]; nlinarith
        have hsum_ge : 2 * r * (s - wm) + K * (wm - |w0|) ≤
            (wm ^ 2 - w0 ^ 2) + 2 * r * (s - w0) := by linarith
        have hY_nn : 0 ≤ K * (wm - |w0|) := mul_nonneg hK_pos.le (by
          have := (abs_lt.mpr hw0).le; linarith)
        have hsq_ge : (2 * r * (s - wm)) ^ 2 + (K * (wm - |w0|)) ^ 2 ≤
            ((wm ^ 2 - w0 ^ 2) + 2 * r * (s - w0)) ^ 2 := by
          have h1 : (2 * r * (s - wm) + K * (wm - |w0|)) ^ 2 ≤
              ((wm ^ 2 - w0 ^ 2) + 2 * r * (s - w0)) ^ 2 :=
            pow_le_pow_left₀ (add_nonneg hZ_nn hY_nn) hsum_ge 2
          nlinarith [mul_nonneg hZ_nn hY_nn]
        nlinarith
      have hlhs_int : IntegrableOn
          (fun w0 => Real.exp (-(b * ((wm ^ 2 - w0 ^ 2) + 2 * r * (s - w0)) ^ 2)))
          (Set.Ioo (-wm) wm) :=
        ((by fun_prop : Continuous fun w0 : ℝ =>
          Real.exp (-(b * ((wm ^ 2 - w0 ^ 2) +
            2 * r * (s - w0)) ^ 2))).continuousOn.integrableOn_Icc).mono_set
          Set.Ioo_subset_Icc_self
      have hrhs_int : IntegrableOn f_dom (Set.Ioo (-wm) wm) :=
        ((by fun_prop : Continuous f_dom).continuousOn.integrableOn_Icc).mono_set
          Set.Ioo_subset_Icc_self
      refine (setIntegral_mono_on hlhs_int hrhs_int measurableSet_Ioo hdom_pt).trans ?_
      dsimp only [f_dom]
      rw [integral_const_mul]
      have hsplit : (∫ w0 in Set.Ioo (-wm) wm, Real.exp (-(b * K ^ 2 * (wm - |w0|) ^ 2))) ≤
          Real.sqrt Real.pi / (Real.sqrt b * K) := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
          ← intervalIntegral.integral_add_adjacent_intervals
            ((by fun_prop : Continuous fun w0 : ℝ =>
              Real.exp (-(b * K ^ 2 * (wm - |w0|) ^ 2))).intervalIntegrable (-wm) 0)
            ((by fun_prop : Continuous fun w0 : ℝ =>
              Real.exp (-(b * K ^ 2 * (wm - |w0|) ^ 2))).intervalIntegrable 0 wm)]
        have hpos_half : (∫ w0 in (0 : ℝ)..wm, Real.exp (-(b * K ^ 2 * (wm - |w0|) ^ 2))) =
            ∫ u in Set.Ioo (0 : ℝ) wm, Real.exp (-(b * K ^ 2 * u ^ 2)) := by
          have hc : ∀ w0 ∈ Set.uIcc (0 : ℝ) wm,
              Real.exp (-(b * K ^ 2 * (wm - |w0|) ^ 2)) =
                Real.exp (-(b * K ^ 2 * (wm - w0) ^ 2)) := fun w0 hw0 => by
            rw [Set.uIcc_of_le hwm_pos.le] at hw0
            rw [abs_of_nonneg hw0.1]
          rw [intervalIntegral.integral_congr hc,
            intervalIntegral.integral_comp_sub_left
              (f := fun u : ℝ => Real.exp (-(b * K ^ 2 * u ^ 2))) wm,
            sub_self, sub_zero, intervalIntegral.integral_of_le hwm_pos.le,
            integral_Ioc_eq_integral_Ioo]
        have hneg_half : (∫ w0 in (-wm)..(0 : ℝ), Real.exp (-(b * K ^ 2 * (wm - |w0|) ^ 2))) =
            ∫ u in Set.Ioo (0 : ℝ) wm, Real.exp (-(b * K ^ 2 * u ^ 2)) := by
          have hc : ∀ w0 ∈ Set.uIcc (-wm) (0 : ℝ),
              Real.exp (-(b * K ^ 2 * (wm - |w0|) ^ 2)) =
                Real.exp (-(b * K ^ 2 * (wm + w0) ^ 2)) := fun w0 hw0 => by
            rw [Set.uIcc_of_le (by linarith)] at hw0
            rw [abs_of_nonpos hw0.2, sub_neg_eq_add]
          rw [intervalIntegral.integral_congr hc,
            intervalIntegral.integral_comp_add_left
              (f := fun u : ℝ => Real.exp (-(b * K ^ 2 * u ^ 2))) wm,
            add_neg_cancel, add_zero, intervalIntegral.integral_of_le hwm_pos.le,
            integral_Ioc_eq_integral_Ioo]
        rw [hpos_half, hneg_half]
        have hgauss := (le_div_iff₀ (by positivity)).mpr
          (integral_exp_neg_mul_sq_Ioo_le (c := b * K ^ 2) (R := wm) (by positivity))
        have hsq : Real.sqrt (b * K ^ 2) = Real.sqrt b * K := by
          rw [Real.sqrt_mul hb.le, Real.sqrt_sq hK_pos.le]
        rw [hsq] at hgauss
        have hdiv2 : Real.sqrt Real.pi / (2 * (Real.sqrt b * K)) +
            Real.sqrt Real.pi / (2 * (Real.sqrt b * K)) =
            Real.sqrt Real.pi / (Real.sqrt b * K) := by
          have hne : Real.sqrt b * K ≠ 0 := by positivity
          field_simp [hne]; ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsplit
        (Real.exp_pos (-(4 * b * r ^ 2 * (s - wm) ^ 2))).le
      dsimp only [g2]
      linarith
    · rw [Set.indicator_of_notMem hwp]
      have hzero : ∀ w0 : ℝ, h0 (space3SplitEquiv.symm (w0, wp)) = 0 := by
        intro w0
        dsimp only [h0]
        refine Set.indicator_of_notMem (fun hm => hwp ?_) _
        rw [Metric.mem_ball, dist_zero_right] at hm ⊢
        have hnsq := space3SplitEquiv_symm_norm_sq w0 wp
        have hlt : ‖space3SplitEquiv.symm (w0, wp)‖ ^ 2 < s ^ 2 :=
          pow_lt_pow_left₀ hm (norm_nonneg _) two_ne_zero
        have hwp_sq : ‖wp‖ ^ 2 < s ^ 2 := by nlinarith [sq_nonneg w0]
        nlinarith [norm_nonneg wp]
      simp [hzero]
  have hg2_int : IntegrableOn g2 (Metric.ball (0 : (EuclideanSpace ℝ (Fin 2))) s) := by
    have hfin : (volume : Measure (EuclideanSpace ℝ (Fin 2))) (Metric.ball (0 : (EuclideanSpace ℝ (Fin 2))) s) ≠ ⊤ :=
      (measure_ball_lt_top (x := (0 : (EuclideanSpace ℝ (Fin 2)))) (r := s)).ne
    have hC : IntegrableOn (fun _ : (EuclideanSpace ℝ (Fin 2)) => Real.sqrt Real.pi / (Real.sqrt b * (2 * r)))
        (Metric.ball (0 : (EuclideanSpace ℝ (Fin 2))) s) := integrableOn_const (hs := hfin)
    have hg2_cont : Continuous g2 := by
      unfold g2
      refine (continuous_const.div
        (continuous_const.mul ((Real.continuous_sqrt.comp
          (continuous_const.sub (continuous_norm.pow 2))).add continuous_const))
        fun wp => (mul_pos (Real.sqrt_pos.mpr hb)
          (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (by positivity))).ne').mul (by fun_prop)
    refine hC.mono' hg2_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with wp _
    dsimp only [g2]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : Real.exp (-(4 * b * r ^ 2 * (s - Real.sqrt (s ^ 2 - ‖wp‖ ^ 2)) ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have h2 : Real.sqrt Real.pi / (Real.sqrt b * (Real.sqrt (s ^ 2 - ‖wp‖ ^ 2) + 2 * r)) ≤
        Real.sqrt Real.pi / (Real.sqrt b * (2 * r)) :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg (s ^ 2 - ‖wp‖ ^ 2)])
          (Real.sqrt_nonneg _))
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (by linarith)
  have hmono_wp : (∫ wp : (EuclideanSpace ℝ (Fin 2)), ∫ w0 : ℝ, h0 (space3SplitEquiv.symm (w0, wp))) ≤
      ∫ wp : (EuclideanSpace ℝ (Fin 2)), (Metric.ball (0 : (EuclideanSpace ℝ (Fin 2))) s).indicator g2 wp :=
    integral_mono hcomp_int.integral_prod_right
      (hg2_int.integrable_indicator Metric.isOpen_ball.measurableSet) hslice
  refine hmono_wp.trans (le_of_eq ?_)
  rw [integral_indicator Metric.isOpen_ball.measurableSet]
  have hrad := integral_ball2_radial (s := s)
    (f := fun q => (Real.sqrt Real.pi / (Real.sqrt b * (Real.sqrt (s ^ 2 - q ^ 2) + 2 * r))) *
      Real.exp (-(4 * b * r ^ 2 * (s - Real.sqrt (s ^ 2 - q ^ 2)) ^ 2))) hg2_int
  rw [hrad, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun q _ => ?_
  have hsb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  have hden : Real.sqrt (s ^ 2 - q ^ 2) + 2 * r ≠ 0 := by positivity
  field_simp [hsb, hden]

private theorem integral_exp_ball3_cone_le
    {s r b : ℝ} (hs : 0 < s) (hr : 0 < r) (hb : 0 < b) {e : Space3} (he : ‖e‖ = 1) :
    (∫ w in Metric.ball (0 : Space3) s,
      Real.exp (-(b * ((s ^ 2 - ‖w‖ ^ 2) + 2 * r * (s - inner ℝ e w)) ^ 2))) ≤
      Real.pi ^ 2 / (2 * b * r) := by
  have hstep0 := (le_div_iff₀' (Real.sqrt_pos.mpr hb)).mpr (integral_exp_ball3_cone_step hs hr hb he)
  rw [mul_div_right_comm, setIntegral_congr_fun measurableSet_Ioo fun q hq =>
    ite_eq_left (by nlinarith [hq.1, hq.2])] at hstep0
  refine hstep0.trans ?_
  obtain ⟨hint_rad', hrad_le'⟩ := integral_exp_cone_radial_le hs (c := 4 * b * r ^ 2) (by positivity)
  have hrad_congr : Set.EqOn
      (fun q : ℝ => if q ^ 2 < s ^ 2 ∧ 0 < Real.sqrt (s ^ 2 - q ^ 2) then
        q / Real.sqrt (s ^ 2 - q ^ 2) *
          Real.exp (-(4 * b * r ^ 2 * (s - Real.sqrt (s ^ 2 - q ^ 2)) ^ 2)) else 0)
      (fun q : ℝ => q / Real.sqrt (s ^ 2 - q ^ 2) *
        Real.exp (-(4 * b * r ^ 2 * (s - Real.sqrt (s ^ 2 - q ^ 2)) ^ 2)))
      (Set.Ioo (0 : ℝ) s) := fun q hq => by
    have hsq : q ^ 2 < s ^ 2 := by nlinarith [hq.1, hq.2]
    dsimp only
    rw [ite_eq_left ⟨hsq, Real.sqrt_pos.mpr (by linarith)⟩]
  have hint_rad : IntegrableOn (fun q : ℝ => q / Real.sqrt (s ^ 2 - q ^ 2) *
        Real.exp (-(4 * b * r ^ 2 * (s - Real.sqrt (s ^ 2 - q ^ 2)) ^ 2)))
      (Set.Ioo (0 : ℝ) s) := hint_rad'.congr_fun hrad_congr measurableSet_Ioo
  have hrad_le : (∫ q in Set.Ioo (0 : ℝ) s, q / Real.sqrt (s ^ 2 - q ^ 2) *
        Real.exp (-(4 * b * r ^ 2 * (s - Real.sqrt (s ^ 2 - q ^ 2)) ^ 2))) ≤
      Real.sqrt Real.pi / (2 * Real.sqrt (4 * b * r ^ 2)) := by
    rw [← setIntegral_congr_fun measurableSet_Ioo hrad_congr]
    exact (le_div_iff₀ (by positivity)).mpr hrad_le'
  have hcont_lhs : Continuous fun q : ℝ =>
      q / (Real.sqrt (s ^ 2 - q ^ 2) + 2 * r) *
        Real.exp (-(4 * b * r ^ 2 * (s - Real.sqrt (s ^ 2 - q ^ 2)) ^ 2)) :=
    (continuous_id.div
      ((Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).add continuous_const)
      fun q => (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (by positivity)).ne').mul
      (by fun_prop)
  have hint_lhs : IntegrableOn (fun q : ℝ =>
      q / (Real.sqrt (s ^ 2 - q ^ 2) + 2 * r) *
        Real.exp (-(4 * b * r ^ 2 * (s - Real.sqrt (s ^ 2 - q ^ 2)) ^ 2)))
      (Set.Ioo (0 : ℝ) s) :=
    hcont_lhs.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hmono : (∫ q in Set.Ioo (0 : ℝ) s,
        q / (Real.sqrt (s ^ 2 - q ^ 2) + 2 * r) *
          Real.exp (-(4 * b * r ^ 2 * (s - Real.sqrt (s ^ 2 - q ^ 2)) ^ 2))) ≤
      ∫ q in Set.Ioo (0 : ℝ) s,
        q / Real.sqrt (s ^ 2 - q ^ 2) *
          Real.exp (-(4 * b * r ^ 2 * (s - Real.sqrt (s ^ 2 - q ^ 2)) ^ 2)) := by
    refine setIntegral_mono_on hint_lhs hint_rad measurableSet_Ioo fun q hq => ?_
    have hsq_pos : 0 < Real.sqrt (s ^ 2 - q ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hq.1, hq.2])
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact div_le_div_of_nonneg_left hq.1.le hsq_pos (by linarith)
  have hstep := mul_le_mul_of_nonneg_left (hmono.trans hrad_le)
    (by positivity : 0 ≤ 2 * Real.pi * Real.sqrt Real.pi / Real.sqrt b)
  refine hstep.trans (le_of_eq ?_)
  have hsq : Real.sqrt (4 * b * r ^ 2) = 2 * Real.sqrt b * r := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      Real.sqrt_sq hr.le]
  rw [hsq]
  have hsb_ne : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  have hsq_pi : (Real.sqrt Real.pi) ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hsq_b : (Real.sqrt b) ^ 2 = b := Real.sq_sqrt hb.le
  field_simp [hsb_ne, hr.ne', hb.ne']
  rw [hsq_pi, hsq_b]

private theorem integral_exp_ball3_cone_linear_le
    {s r b : ℝ} (hs : 0 < s) (hr : 0 < r) (hb : 0 < b) {e : Space3} (he : ‖e‖ = 1) :
    (∫ w in Metric.ball (0 : Space3) s,
      Real.exp (-(b * ((s ^ 2 - ‖w‖ ^ 2) + 2 * r * (s - inner ℝ e w)) ^ 2))) ≤
      Real.pi ^ 2 * s / (4 * b * r ^ 2) := by
  have hstep0 := (le_div_iff₀' (Real.sqrt_pos.mpr hb)).mpr (integral_exp_ball3_cone_step hs hr hb he)
  rw [mul_div_right_comm, setIntegral_congr_fun measurableSet_Ioo fun q hq =>
    ite_eq_left (by nlinarith [hq.1, hq.2])] at hstep0
  refine hstep0.trans ?_
  have hcont_lhs : Continuous fun q : ℝ =>
      q / (Real.sqrt (s ^ 2 - q ^ 2) + 2 * r) *
        Real.exp (-(4 * b * r ^ 2 * (s - Real.sqrt (s ^ 2 - q ^ 2)) ^ 2)) :=
    (continuous_id.div
      ((Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).add continuous_const)
      fun q => (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (by positivity)).ne').mul
      (by fun_prop)
  have hint_lhs : IntegrableOn (fun q : ℝ =>
      q / (Real.sqrt (s ^ 2 - q ^ 2) + 2 * r) *
        Real.exp (-(4 * b * r ^ 2 * (s - Real.sqrt (s ^ 2 - q ^ 2)) ^ 2)))
      (Set.Ioo (0 : ℝ) s) :=
    hcont_lhs.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hint_rhs : IntegrableOn (fun q : ℝ =>
      (1 / (2 * r)) * (q * Real.exp (-((b * r ^ 2 / s ^ 2) * q ^ 4))))
      (Set.Ioo (0 : ℝ) s) :=
    ((by fun_prop : Continuous fun q : ℝ =>
      (1 / (2 * r)) *
        (q * Real.exp (-((b * r ^ 2 / s ^ 2) * q ^ 4)))).continuousOn.integrableOn_Icc).mono_set
      Set.Ioo_subset_Icc_self
  have hmono : (∫ q in Set.Ioo (0 : ℝ) s,
        q / (Real.sqrt (s ^ 2 - q ^ 2) + 2 * r) *
          Real.exp (-(4 * b * r ^ 2 * (s - Real.sqrt (s ^ 2 - q ^ 2)) ^ 2))) ≤
      (1 / (2 * r)) * ∫ q in Set.Ioo (0 : ℝ) s, q * Real.exp (-((b * r ^ 2 / s ^ 2) * q ^ 4)) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo fun q hq => ?_
    have hwm_le : Real.sqrt (s ^ 2 - q ^ 2) ≤ s := by
      rw [Real.sqrt_le_left hs.le]; nlinarith [hq.1]
    have hwm_nn : 0 ≤ Real.sqrt (s ^ 2 - q ^ 2) := Real.sqrt_nonneg _
    have hsub_ge : q ^ 2 / (2 * s) ≤ s - Real.sqrt (s ^ 2 - q ^ 2) := by
      rw [div_le_iff₀ (by positivity : 0 < 2 * s)]
      have hmul : (s - Real.sqrt (s ^ 2 - q ^ 2)) * (s + Real.sqrt (s ^ 2 - q ^ 2)) = q ^ 2 := by
        have hsq : Real.sqrt (s ^ 2 - q ^ 2) ^ 2 = s ^ 2 - q ^ 2 :=
          Real.sq_sqrt (by nlinarith [hq.1, hq.2])
        nlinarith
      nlinarith
    have hsq_ge : (q ^ 2 / (2 * s)) ^ 2 ≤ (s - Real.sqrt (s ^ 2 - q ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsub_ge 2
    have hexp_le : Real.exp (-(4 * b * r ^ 2 * (s - Real.sqrt (s ^ 2 - q ^ 2)) ^ 2)) ≤
        Real.exp (-((b * r ^ 2 / s ^ 2) * q ^ 4)) := by
      refine Real.exp_le_exp.mpr ?_
      have halg : 4 * b * r ^ 2 * (q ^ 2 / (2 * s)) ^ 2 = (b * r ^ 2 / s ^ 2) * q ^ 4 := by
        field_simp [hs.ne']; ring
      nlinarith [mul_le_mul_of_nonneg_left hsq_ge (by positivity : 0 ≤ 4 * b * r ^ 2)]
    have hfrac_le : q / (Real.sqrt (s ^ 2 - q ^ 2) + 2 * r) ≤ (1 / (2 * r)) * q := by
      rw [show (1 / (2 * r)) * q = q / (2 * r) by ring]
      exact div_le_div_of_nonneg_left hq.1.le (by positivity) (by linarith)
    calc
      q / (Real.sqrt (s ^ 2 - q ^ 2) + 2 * r) *
          Real.exp (-(4 * b * r ^ 2 * (s - Real.sqrt (s ^ 2 - q ^ 2)) ^ 2))
          ≤ ((1 / (2 * r)) * q) * Real.exp (-((b * r ^ 2 / s ^ 2) * q ^ 4)) :=
            mul_le_mul hfrac_le hexp_le (Real.exp_pos _).le
              (mul_nonneg (by positivity) hq.1.le)
      _ = (1 / (2 * r)) * (q * Real.exp (-((b * r ^ 2 / s ^ 2) * q ^ 4))) := by ring
  have hq4 := (le_div_iff₀ (by positivity)).mpr
    (integral_exp_cone_quartic_le hs (c := b * r ^ 2 / s ^ 2) (by positivity))
  have hstep := mul_le_mul_of_nonneg_left
    (hmono.trans (mul_le_mul_of_nonneg_left hq4 (by positivity)))
    (by positivity : 0 ≤ 2 * Real.pi * Real.sqrt Real.pi / Real.sqrt b)
  refine hstep.trans (le_of_eq ?_)
  have hsq : Real.sqrt (b * r ^ 2 / s ^ 2) = Real.sqrt b * r / s := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul hb.le, Real.sqrt_sq hr.le, Real.sqrt_sq hs.le]
  rw [hsq]
  have hsb_ne : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  have hsq_pi : (Real.sqrt Real.pi) ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hsq_b : (Real.sqrt b) ^ 2 = b := Real.sq_sqrt hb.le
  field_simp [hsb_ne, hr.ne', hb.ne', hs.ne']
  rw [hsq_pi, hsq_b]

private theorem ds4_log_sub_div_ge_local {σ σmax : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ ≤ σmax) :
    σ ^ 2 / (2 * (1 + σmax) ^ 2) ≤ Real.log (1 + σ) - σ / (1 + σ) := by
  let f : ℝ → ℝ := fun t => Real.log (1 + t) - t / (1 + t)
  have hf_deriv : ∀ t ∈ Set.uIcc 0 σ, HasDerivAt f (t / (1 + t) ^ 2) t := by
    intro t ht
    rw [Set.uIcc_of_le hσ0] at ht
    have h1t : 0 < 1 + t := by linarith [ht.1]
    have hd1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
      have h1 : HasDerivAt (fun s : ℝ => 1 + s) (1 : ℝ) t :=
        ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).congr_deriv (by ring)
      exact ((Real.hasDerivAt_log h1t.ne').comp t h1).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun s : ℝ => s / (1 + s)) (1 / (1 + t) ^ 2) t := by
      have h1 : HasDerivAt (fun s : ℝ => 1 + s) (1 : ℝ) t :=
        ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).congr_deriv (by ring)
      exact ((hasDerivAt_id t).div h1 h1t.ne').congr_deriv (by field_simp [h1t.ne']; simp [id])
    exact (hd1.sub hd2).congr_deriv (by field_simp [h1t.ne']; ring)
  have hf_int : IntervalIntegrable (fun t : ℝ => t / (1 + t) ^ 2) volume 0 σ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hσ0]
    exact continuousOn_id.div ((continuousOn_const.add continuousOn_id).pow 2)
      fun t ht => by
        have h1t : 0 < 1 + t := by linarith [ht.1]
        exact pow_ne_zero 2 h1t.ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hf_deriv hf_int
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0, sub_zero] at hftc
  dsimp only [f] at hftc
  rw [← hftc]
  have hlin_int : IntervalIntegrable (fun t : ℝ => t / (1 + σmax) ^ 2) volume 0 σ :=
    (continuous_id.div_const _).intervalIntegrable 0 σ
  have hmono : (∫ t in (0 : ℝ)..σ, t / (1 + σmax) ^ 2) ≤ ∫ t in (0 : ℝ)..σ, t / (1 + t) ^ 2 := by
    refine intervalIntegral.integral_mono_on hσ0 hlin_int hf_int fun t ht => ?_
    have h1t : 0 < 1 + t := by linarith [ht.1]
    have hsq : (1 + t) ^ 2 ≤ (1 + σmax) ^ 2 := pow_le_pow_left₀ h1t.le (by linarith [ht.2, hσ]) 2
    exact div_le_div_of_nonneg_left ht.1 (sq_pos_of_pos h1t) hsq
  have heval : (∫ t in (0 : ℝ)..σ, t / (1 + σmax) ^ 2) = σ ^ 2 / (2 * (1 + σmax) ^ 2) := by
    rw [intervalIntegral.integral_div, integral_id]
    have h1m : 1 + σmax ≠ 0 := ne_of_gt (by linarith)
    field_simp [h1m]; ring
  linarith

private theorem ds4_vol_unit_lower_bound_sq {T : ℝ} {dvec : Space3} {y : Event4}
    (hT : 0 < T) (hy : y ∈ openInterval (-1 - T, dvec) (-1, 0)) :
    Real.pi / (24 * (1 + T) ^ 4) * ((-1 - y.1) ^ 2 - ‖y.2‖ ^ 2) ^ 2 ≤
      deSitter4DiamondVolume 1 y (-1, 0) := by
  have hy1_gt : -1 - T < y.1 := by
    have h1 : ‖y.2 - dvec‖ < y.1 - (-1 - T) := hy.1
    linarith [norm_nonneg (y.2 - dvec)]
  have hnorm_lt : ‖y.2‖ < -1 - y.1 := by
    have h2 : ‖(0 : Space3) - y.2‖ < (-1 : ℝ) - y.1 := hy.2
    simpa only [zero_sub, norm_neg] using h2
  set τ : ℝ := -1 - y.1
  have hτ0 : 0 < τ := by linarith [norm_nonneg y.2]
  have hτT : τ < T := by dsimp only [τ]; linarith
  set σ : ℝ := (τ ^ 2 - ‖y.2‖ ^ 2) / (4 * (1 + τ))
  have hσ_eq : (((-1 : ℝ) - y.1) ^ 2 - ‖(0 : Space3) - y.2‖ ^ 2) / (4 * y.1 * (-1 : ℝ)) = σ := by
    dsimp only [σ, τ]; rw [zero_sub, norm_neg]; congr 1; ring
  have hnum0 : 0 ≤ τ ^ 2 - ‖y.2‖ ^ 2 := by nlinarith [norm_nonneg y.2]
  have hσ0 : 0 ≤ σ := div_nonneg hnum0 (by positivity)
  have hσT : σ ≤ T := by
    dsimp only [σ]
    have h1 : τ ^ 2 - ‖y.2‖ ^ 2 ≤ τ ^ 2 := by nlinarith [norm_nonneg y.2]
    have h2 : τ ^ 2 ≤ T * (4 * (1 + τ)) := by nlinarith
    exact (div_le_iff₀ (by positivity : 0 < 4 * (1 + τ))).mpr (h1.trans h2)
  have hlog := ds4_log_sub_div_ge_local hσ0 hσT
  have hσ_lb : (τ ^ 2 - ‖y.2‖ ^ 2) / (4 * (1 + T)) ≤ σ :=
    div_le_div_of_nonneg_left hnum0 (by positivity) (by linarith)
  have hσsq : ((τ ^ 2 - ‖y.2‖ ^ 2) / (4 * (1 + T))) ^ 2 ≤ σ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hσ_lb 2
  unfold deSitter4DiamondVolume
  simp only [one_pow, mul_one]
  rw [hσ_eq]
  have hstep1 := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 4 * Real.pi / 3)
  have hstep2 := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hσsq (by positivity : 0 ≤ 2 * (1 + T) ^ 2))
    (by positivity : 0 ≤ 4 * Real.pi / 3)
  have halg : (4 * Real.pi / 3) *
      (((τ ^ 2 - ‖y.2‖ ^ 2) / (4 * (1 + T))) ^ 2 / (2 * (1 + T) ^ 2)) =
      Real.pi / (24 * (1 + T) ^ 4) * (τ ^ 2 - ‖y.2‖ ^ 2) ^ 2 := by
    have h1T : 1 + T ≠ 0 := by linarith
    field_simp [h1T]; ring
  linarith

open Classical in
private theorem integral_exp_past_z_unit_le {T : ℝ} {dvec : Space3} (hT : 0 < T)
    {a : ℝ} (ha : 0 < a) {z : Event4} (hz : z ∈ openInterval (-1 - T, dvec) (-1, 0))
    (hz2 : z.2 ≠ 0) :
    let cT := Real.pi / (24 * (1 + T) ^ 4)
    let b := a * cT
    let tz := -1 - z.1
    let rz := ‖z.2‖
    (2 * b * rz) * (∫ y in openInterval (-1 - T, dvec) (-1, 0),
        (if z ∈ openInterval y (-1, 0) then
          Real.exp (-(a * deSitter4DiamondVolume 1 y (-1, 0))) else 0)
        ∂deSitter4Measure 1) ≤
      Real.pi ^ 2 *
        ∫ s in Set.Ioo (0 : ℝ) T, Real.exp (-(4 * b * (tz - rz) ^ 2 * s ^ 2)) := by
  dsimp only
  set cT : ℝ := Real.pi / (24 * (1 + T) ^ 4)
  have hcT : 0 < cT := by dsimp only [cT]; positivity
  set b : ℝ := a * cT
  have hb : 0 < b := mul_pos ha hcT
  set tz : ℝ := -1 - z.1
  set rz : ℝ := ‖z.2‖
  have hrz_pos : 0 < rz := norm_pos_iff.mpr hz2
  rw [← le_div_iff₀' (by positivity : 0 < 2 * b * rz), mul_div_right_comm]
  have htz_gt_rz : rz < tz := by
    have h2 : ‖(0 : Space3) - z.2‖ < (-1 : ℝ) - z.1 := hz.2
    simpa only [zero_sub, norm_neg] using h2
  have htz_lt_T : tz < T := by
    have h1 : ‖z.2 - dvec‖ < z.1 - (-1 - T) := hz.1
    dsimp only [tz]; linarith [norm_nonneg (z.2 - dvec)]
  let D : Set Event4 := openInterval (-1 - T, dvec) (-1, 0)
  have hDm : MeasurableSet D := (isOpen_openInterval _ _).measurableSet
  let e : Space3 := rz⁻¹ • z.2
  have he : ‖e‖ = 1 := by
    dsimp only [e]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrz_pos.le),
      inv_mul_cancel₀ hrz_pos.ne']
  let Pset : Set Event4 := {y : Event4 | -1 - T < y.1 ∧ y.1 < z.1 ∧ ‖y.2 - z.2‖ < z.1 - y.1}
  have hPopen : IsOpen Pset :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        (isOpen_lt (continuous_snd.sub continuous_const).norm
          (continuous_const.sub continuous_fst)))
  have hPsub_box : Pset ⊆ Set.Icc (-1 - T) z.1 ×ˢ Metric.closedBall z.2 T := by
    intro y hy
    refine ⟨⟨hy.1.le, hy.2.1.le⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have : z.1 - y.1 < T := by linarith [hy.1, htz_gt_rz, hrz_pos]
    linarith [hy.2.2]
  have hPfin : volume Pset < ⊤ :=
    (measure_mono hPsub_box).trans_lt
      (isCompact_Icc.prod (isCompact_closedBall z.2 T)).measure_lt_top
  let Gdom : Event4 → ℝ := fun y =>
    let s := z.1 - y.1
    let w := y.2 - z.2
    Real.exp (-(4 * b * (tz - rz) ^ 2 * s ^ 2)) *
      Real.exp (-(b * ((s ^ 2 - ‖w‖ ^ 2) + 2 * rz * (s - inner ℝ e w)) ^ 2))
  have hGdom_cont : Continuous Gdom := by unfold Gdom; fun_prop
  have hGdom_int : IntegrableOn Gdom Pset volume := by
    have : IsFiniteMeasure ((volume : Measure Event4).restrict Pset) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hPfin⟩
    refine Integrable.of_bound hGdom_cont.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [Gdom]
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
    have h1 : Real.exp (-(4 * b * (tz - rz) ^ 2 * (z.1 - y.1) ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have h2 : Real.exp (-(b * (((z.1 - y.1) ^ 2 - ‖y.2 - z.2‖ ^ 2) +
        2 * rz * ((z.1 - y.1) - inner ℝ e (y.2 - z.2))) ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    nlinarith [Real.exp_pos (-(4 * b * (tz - rz) ^ 2 * (z.1 - y.1) ^ 2))]
  have hstep1 :
      (∫ y in D, (if z ∈ openInterval y (-1, 0) then
          Real.exp (-(a * deSitter4DiamondVolume 1 y (-1, 0))) else 0) ∂deSitter4Measure 1) ≤
      ∫ y in Pset, Gdom y ∂volume := by
    rw [deSitter4Measure, restrict_withDensity hDm,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hD_fin : volume D < ⊤ := by
      have hsub : D ⊆ Set.Icc (-1 - T) (-1) ×ˢ Metric.closedBall (0 : Space3) T := by
        intro y hy
        have h1 : ‖y.2 - dvec‖ < y.1 - (-1 - T) := hy.1
        have h2 : ‖(0 : Space3) - y.2‖ < (-1 : ℝ) - y.1 := hy.2
        rw [zero_sub, norm_neg] at h2
        refine ⟨⟨by linarith [norm_nonneg (y.2 - dvec)], by linarith [norm_nonneg y.2]⟩, ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right]; linarith [norm_nonneg (y.2 - dvec)]
      exact (measure_mono hsub).trans_lt
        (isCompact_Icc.prod (isCompact_closedBall (0 : Space3) T)).measure_lt_top
    have hS_open : IsOpen {y : Event4 | z ∈ openInterval y (-1, 0)} := by
      have heq : {y : Event4 | z ∈ openInterval y (-1, 0)} =
          {y : Event4 | ‖z.2 - y.2‖ < z.1 - y.1 ∧ ‖(0 : Space3) - z.2‖ < (-1 : ℝ) - z.1} := rfl
      rw [heq]
      exact (isOpen_lt (continuous_const.sub continuous_snd).norm
        (continuous_const.sub continuous_fst)).inter isOpen_const
    have hlhs_meas : Measurable (fun y : Event4 =>
        (ENNReal.ofReal ((1 * y.1) ^ 4)⁻¹).toReal •
          if z ∈ openInterval y (-1, 0) then
            Real.exp (-(a * deSitter4DiamondVolume 1 y (-1, 0))) else 0) := by
      have hV : Measurable fun y : Event4 => deSitter4DiamondVolume 1 y (-1, 0) := by
        unfold deSitter4DiamondVolume; fun_prop
      have hf : Measurable fun y : Event4 =>
          if z ∈ openInterval y (-1, 0) then
            Real.exp (-(a * deSitter4DiamondVolume 1 y (-1, 0))) else 0 := by
        have hrew : (fun y : Event4 =>
            if z ∈ openInterval y (-1, 0) then
              Real.exp (-(a * deSitter4DiamondVolume 1 y (-1, 0))) else 0) =
            {y : Event4 | z ∈ openInterval y (-1, 0)}.indicator
              (fun y => Real.exp (-(a * deSitter4DiamondVolume 1 y (-1, 0)))) := by
          funext y; by_cases h : z ∈ openInterval y (-1, 0) <;> simp [h]
        rw [hrew]
        exact (Real.continuous_exp.measurable.comp (measurable_const.mul hV).neg).indicator
          hS_open.measurableSet
      exact ((by fun_prop : Measurable fun y : Event4 =>
        (ENNReal.ofReal ((1 * y.1) ^ 4)⁻¹).toReal)).smul hf
    have hpt_le : ∀ y ∈ D,
        (ENNReal.ofReal ((1 * y.1) ^ 4)⁻¹).toReal •
          (if z ∈ openInterval y (-1, 0) then
            Real.exp (-(a * deSitter4DiamondVolume 1 y (-1, 0))) else 0) ≤
        Pset.indicator Gdom y := by
      intro y hy
      rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (by positivity)), smul_eq_mul]
      by_cases hzy : z ∈ openInterval y (-1, 0)
      · rw [ite_eq_left hzy]
        have hyP : y ∈ Pset := by
          have h1 : ‖y.2 - dvec‖ < y.1 - (-1 - T) := hy.1
          have h2 : ‖z.2 - y.2‖ < z.1 - y.1 := hzy.1
          rw [norm_sub_rev] at h2
          exact ⟨by linarith [norm_nonneg (y.2 - dvec)], by linarith [norm_nonneg (y.2 - z.2)], h2⟩
        rw [Set.indicator_of_mem hyP]
        have hdens : ((1 * y.1) ^ 4)⁻¹ ≤ 1 := by
          have hy1 : y.1 < -1 := by
            have h2 : ‖(0 : Space3) - y.2‖ < (-1 : ℝ) - y.1 := hy.2
            linarith [norm_nonneg ((0 : Space3) - y.2)]
          have hpow : (1 : ℝ) ≤ (1 * y.1) ^ 4 := by
            have h2 : (1 : ℝ) ^ 4 ≤ (-y.1) ^ 4 := pow_le_pow_left₀ zero_le_one (by linarith) 4
            linarith [show (-y.1) ^ 4 = (1 * y.1) ^ 4 by ring, show (1 : ℝ) ^ 4 = 1 by norm_num]
          exact inv_le_one_of_one_le₀ hpow
        have hexp_le : Real.exp (-(a * deSitter4DiamondVolume 1 y (-1, 0))) ≤ Gdom y := by
          dsimp only [Gdom]
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hv := ds4_vol_unit_lower_bound_sq hT hy
          have ha_v := mul_le_mul_of_nonneg_left hv ha.le
          set s := z.1 - y.1
          set w := y.2 - z.2
          have hs0 : 0 < s := by dsimp only [s]; linarith [hyP.2.1]
          have hw_lt : ‖w‖ < s := hyP.2.2
          have hty : -1 - y.1 = tz + s := by dsimp only [tz, s]; ring
          have hy2 : y.2 = z.2 + w := by dsimp only [w]; abel
          have hnorm_y2 : ‖y.2‖ ^ 2 = rz ^ 2 + ‖w‖ ^ 2 + 2 * rz * inner ℝ e w := by
            have hz2_inner : inner ℝ z.2 w = rz * inner ℝ e w := by
              have hz2_eq : z.2 = rz • e := by
                dsimp only [e]; rw [smul_smul, mul_inv_cancel₀ hrz_pos.ne', one_smul]
              conv_lhs => rw [hz2_eq]
              rw [inner_smul_left, conj_trivial]
            have hw_inner : inner ℝ w z.2 = rz * inner ℝ e w := by
              rw [real_inner_comm, hz2_inner]
            rw [hy2, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
              inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
              hz2_inner, hw_inner]
            dsimp only [rz]; ring
          have hident : (-1 - y.1) ^ 2 - ‖y.2‖ ^ 2 =
              (tz ^ 2 - rz ^ 2) + 2 * (tz - rz) * s +
                ((s ^ 2 - ‖w‖ ^ 2) + 2 * rz * (s - inner ℝ e w)) := by
            rw [hty, hnorm_y2]; ring
          have htz2 : 0 ≤ tz ^ 2 - rz ^ 2 := by nlinarith [htz_gt_rz, hrz_pos]
          have hX : 0 ≤ 2 * (tz - rz) * s := by nlinarith [htz_gt_rz, hs0]
          have hinner_le : inner ℝ e w ≤ s := by
            calc
              inner ℝ e w ≤ ‖e‖ * ‖w‖ := real_inner_le_norm e w
              _ = ‖w‖ := by rw [he, one_mul]
              _ ≤ s := hw_lt.le
          have hY : 0 ≤ (s ^ 2 - ‖w‖ ^ 2) + 2 * rz * (s - inner ℝ e w) := by
            have h1 : 0 ≤ s ^ 2 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w, hw_lt]
            nlinarith [hrz_pos, hinner_le]
          have hsq_ge : (2 * (tz - rz) * s) ^ 2 +
              ((s ^ 2 - ‖w‖ ^ 2) + 2 * rz * (s - inner ℝ e w)) ^ 2 ≤
              ((-1 - y.1) ^ 2 - ‖y.2‖ ^ 2) ^ 2 := by
            have hsum_le : 2 * (tz - rz) * s +
                ((s ^ 2 - ‖w‖ ^ 2) + 2 * rz * (s - inner ℝ e w)) ≤
                (-1 - y.1) ^ 2 - ‖y.2‖ ^ 2 := by linarith
            have h1 := pow_le_pow_left₀ (add_nonneg hX hY) hsum_le 2
            nlinarith [mul_nonneg hX hY]
          dsimp only [b, cT] at ha_v ⊢
          nlinarith [mul_le_mul_of_nonneg_left hsq_ge hb.le]
        have hmul := mul_le_mul hdens hexp_le (Real.exp_pos _).le zero_le_one
        linarith
      · rw [ite_eq_right hzy, mul_zero]
        by_cases hyP : y ∈ Pset
        · rw [Set.indicator_of_mem hyP]; dsimp only [Gdom]; positivity
        · rw [Set.indicator_of_notMem hyP]
    have hlhs_int : IntegrableOn (fun y : Event4 =>
        (ENNReal.ofReal ((1 * y.1) ^ 4)⁻¹).toReal •
          if z ∈ openInterval y (-1, 0) then
            Real.exp (-(a * deSitter4DiamondVolume 1 y (-1, 0))) else 0) D volume := by
      refine (hGdom_int.integrable_indicator hPopen.measurableSet).integrableOn.mono'
        hlhs_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hDm] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (by
        rw [smul_eq_mul]
        refine mul_nonneg ENNReal.toReal_nonneg ?_
        split_ifs
        · exact (Real.exp_pos _).le
        · exact le_rfl)]
      exact hpt_le y hy
    calc
      (∫ y in D, _ ∂volume)
          ≤ ∫ y in D, Pset.indicator Gdom y ∂volume :=
            setIntegral_mono_on hlhs_int
              (hGdom_int.integrable_indicator hPopen.measurableSet).integrableOn hDm hpt_le
      _ ≤ ∫ y, Pset.indicator Gdom y ∂volume :=
            setIntegral_le_integral (hGdom_int.integrable_indicator hPopen.measurableSet)
              (Filter.Eventually.of_forall fun y => by
                by_cases hy : y ∈ Pset
                · rw [Set.indicator_of_mem hy]; dsimp only [Gdom]; positivity
                · rw [Set.indicator_of_notMem hy]; exact le_rfl)
      _ = ∫ y in Pset, Gdom y ∂volume := integral_indicator hPopen.measurableSet
  refine hstep1.trans ?_
  rw [← integral_indicator hPopen.measurableSet, Measure.volume_eq_prod,
    integral_prod _ (hGdom_int.integrable_indicator hPopen.measurableSet)]
  have hinner_t : ∀ t : ℝ,
      (∫ y2 : Space3, Pset.indicator Gdom (t, y2)) =
      (Set.Ioo (-1 - T) z.1).indicator
        (fun t => Real.exp (-(4 * b * (tz - rz) ^ 2 * (z.1 - t) ^ 2)) *
          ∫ w in Metric.ball (0 : Space3) (z.1 - t),
            Real.exp (-(b * (((z.1 - t) ^ 2 - ‖w‖ ^ 2) +
              2 * rz * ((z.1 - t) - inner ℝ e w)) ^ 2))) t := by
    intro t
    by_cases ht : t ∈ Set.Ioo (-1 - T) z.1
    · rw [Set.indicator_of_mem ht]
      have hfn : (fun y2 : Space3 => Pset.indicator Gdom (t, y2)) =
          fun y2 => (Metric.ball (0 : Space3) (z.1 - t)).indicator
            (fun w => Real.exp (-(4 * b * (tz - rz) ^ 2 * (z.1 - t) ^ 2)) *
              Real.exp (-(b * (((z.1 - t) ^ 2 - ‖w‖ ^ 2) +
                2 * rz * ((z.1 - t) - inner ℝ e w)) ^ 2))) (y2 - z.2) := by
        funext y2
        by_cases hw : ‖y2 - z.2‖ < z.1 - t
        · have h1 : (t, y2) ∈ Pset := ⟨ht.1, ht.2, hw⟩
          have h2 : y2 - z.2 ∈ Metric.ball (0 : Space3) (z.1 - t) := by
            rwa [Metric.mem_ball, dist_zero_right]
          rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
        · have h1 : (t, y2) ∉ Pset := fun h => hw h.2.2
          have h2 : y2 - z.2 ∉ Metric.ball (0 : Space3) (z.1 - t) := by
            rwa [Metric.mem_ball, dist_zero_right]
          rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
      rw [hfn, integral_sub_right_eq_self, integral_indicator Metric.isOpen_ball.measurableSet,
        integral_const_mul]
    · rw [Set.indicator_of_notMem ht]
      have hzero : ∀ y2 : Space3, Pset.indicator Gdom (t, y2) = 0 := fun y2 =>
        Set.indicator_of_notMem (fun h : (t, y2) ∈ Pset => ht ⟨h.1, h.2.1⟩) _
      simp [hzero]
  simp_rw [hinner_t]
  rw [integral_indicator measurableSet_Ioo]
  have houter_int : IntegrableOn (fun t : ℝ =>
      Real.exp (-(4 * b * (tz - rz) ^ 2 * (z.1 - t) ^ 2)) *
        ∫ w in Metric.ball (0 : Space3) (z.1 - t),
          Real.exp (-(b * (((z.1 - t) ^ 2 - ‖w‖ ^ 2) +
            2 * rz * ((z.1 - t) - inner ℝ e w)) ^ 2)))
      (Set.Ioo (-1 - T) z.1) := by
    have h1 := (hGdom_int.integrable_indicator hPopen.measurableSet).integral_prod_left
    exact h1.integrableOn.congr_fun (fun t ht => by
      dsimp only; rw [hinner_t t, Set.indicator_of_mem ht]) measurableSet_Ioo
  have hbd_int : IntegrableOn (fun t : ℝ =>
      (Real.pi ^ 2 / (2 * b * rz)) * Real.exp (-(4 * b * (tz - rz) ^ 2 * (z.1 - t) ^ 2)))
      (Set.Ioo (-1 - T) z.1) :=
    ((by fun_prop : Continuous fun t : ℝ =>
      (Real.pi ^ 2 / (2 * b * rz)) *
        Real.exp (-(4 * b * (tz - rz) ^ 2 * (z.1 - t) ^ 2))).continuousOn.integrableOn_Icc).mono_set
      Set.Ioo_subset_Icc_self
  have hstep2 :
      (∫ t in Set.Ioo (-1 - T) z.1,
        Real.exp (-(4 * b * (tz - rz) ^ 2 * (z.1 - t) ^ 2)) *
          ∫ w in Metric.ball (0 : Space3) (z.1 - t),
            Real.exp (-(b * (((z.1 - t) ^ 2 - ‖w‖ ^ 2) +
              2 * rz * ((z.1 - t) - inner ℝ e w)) ^ 2))) ≤
      (Real.pi ^ 2 / (2 * b * rz)) *
        ∫ t in Set.Ioo (-1 - T) z.1, Real.exp (-(4 * b * (tz - rz) ^ 2 * (z.1 - t) ^ 2)) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on houter_int hbd_int measurableSet_Ioo fun t ht => ?_
    have hs : 0 < z.1 - t := sub_pos.mpr ht.2
    have hball := integral_exp_ball3_cone_le hs hrz_pos hb he
    have hmul := mul_le_mul_of_nonneg_left hball
      (Real.exp_pos (-(4 * b * (tz - rz) ^ 2 * (z.1 - t) ^ 2))).le
    linarith
  refine hstep2.trans ?_
  have hlen : 0 < z.1 - (-1 - T) := by dsimp only [tz] at htz_lt_T; linarith
  have hsub_t : (∫ t in Set.Ioo (-1 - T) z.1,
        Real.exp (-(4 * b * (tz - rz) ^ 2 * (z.1 - t) ^ 2))) =
      ∫ s in Set.Ioo (0 : ℝ) (z.1 - (-1 - T)), Real.exp (-(4 * b * (tz - rz) ^ 2 * s ^ 2)) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_of_le hlen.le]
    have h := intervalIntegral.integral_comp_sub_left
      (f := fun s : ℝ => Real.exp (-(4 * b * (tz - rz) ^ 2 * s ^ 2))) (a := -1 - T) (b := z.1) z.1
    simpa only [sub_self] using h
  rw [hsub_t]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hT_int : IntegrableOn (fun s : ℝ => Real.exp (-(4 * b * (tz - rz) ^ 2 * s ^ 2)))
      (Set.Ioo (0 : ℝ) T) :=
    ((by fun_prop : Continuous fun s : ℝ =>
      Real.exp (-(4 * b * (tz - rz) ^ 2 * s ^ 2))).continuousOn.integrableOn_Icc).mono_set
      Set.Ioo_subset_Icc_self
  have hsub_set : Set.Ioo (0 : ℝ) (z.1 - (-1 - T)) ⊆ Set.Ioo (0 : ℝ) T := fun s hs => by
    have hz1_lt : z.1 < -1 := by dsimp only [tz] at htz_gt_rz; linarith
    exact ⟨hs.1, by linarith [hs.2]⟩
  exact setIntegral_mono_set hT_int (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
    (Filter.Eventually.of_forall hsub_set)

open Classical in
private theorem integral_triple_overlap_ds4_unit_le
    {T : ℝ} {dvec : Space3} (hT : 0 < T) {a : ℝ} (ha : 0 < a) :
    (∫ z in openInterval (-1 - T, dvec) (-1, 0),
        (∫ y in openInterval (-1 - T, dvec) (-1, 0),
          (if z ∈ openInterval y (-1, 0) then
            Real.exp (-(a * deSitter4DiamondVolume 1 y (-1, 0))) else 0)
          ∂deSitter4Measure 1) ^ 2
        ∂deSitter4Measure 1) * (a ^ 2 * Real.sqrt a) ≤
      576 * Real.sqrt 6 * Real.pi ^ 3 * T ^ 2 * (1 + T) ^ 10 := by
  rw [← le_div_iff₀ (by positivity : 0 < a ^ 2 * Real.sqrt a)]
  let D : Set Event4 := openInterval (-1 - T, dvec) (-1, 0)
  have hDm : MeasurableSet D := (isOpen_openInterval _ _).measurableSet
  have hfin : IsFiniteMeasure ((deSitter4Measure 1).restrict D) :=
    isFiniteMeasure_deSitter4Measure_openInterval one_pos (by norm_num)
  set cT : ℝ := Real.pi / (24 * (1 + T) ^ 4)
  have hcT : 0 < cT := by dsimp only [cT]; positivity
  set b : ℝ := a * cT
  have hb : 0 < b := mul_pos ha hcT
  let J : Event4 → ℝ := fun z =>
    ∫ y in D, (if z ∈ openInterval y (-1, 0) then
      Real.exp (-(a * deSitter4DiamondVolume 1 y (-1, 0))) else 0) ∂deSitter4Measure 1
  let Cset : Set Event4 := {z : Event4 | -1 - T < z.1 ∧ z.1 < -1 ∧ ‖z.2‖ < -1 - z.1}
  have hCopen : IsOpen Cset :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        (isOpen_lt continuous_snd.norm (continuous_const.sub continuous_fst)))
  have hDsub : D ⊆ Cset := by
    intro z hz
    have h1 : ‖z.2 - dvec‖ < z.1 - (-1 - T) := hz.1
    have h2 : ‖(0 : Space3) - z.2‖ < (-1 : ℝ) - z.1 := hz.2
    rw [zero_sub, norm_neg] at h2
    exact ⟨by linarith [norm_nonneg (z.2 - dvec)], by linarith [norm_nonneg z.2], h2⟩
  let Hdom : Event4 → ℝ := fun z =>
    (Real.pi ^ 2 / (2 * b * ‖z.2‖)) ^ 2 *
      (∫ s in Set.Ioo (0 : ℝ) T, Real.exp (-(4 * b * (-1 - z.1 - ‖z.2‖) ^ 2 * s ^ 2))) ^ 2
  have hJ_meas : Measurable J := by
    let pairSet : Set (Event4 × Event4) := {q | q.1 ∈ openInterval q.2 (-1, 0)}
    have hpopen : IsOpen pairSet :=
      (isOpen_lt (continuous_fst.snd.sub continuous_snd.snd).norm
        (continuous_fst.fst.sub continuous_snd.fst)).inter
      (isOpen_lt (continuous_const.sub continuous_fst.snd).norm
        (continuous_const.sub continuous_fst.fst))
    have hV : Measurable fun y : Event4 => deSitter4DiamondVolume 1 y (-1, 0) := by
      unfold deSitter4DiamondVolume; fun_prop
    have hf : Measurable fun q : Event4 × Event4 =>
        pairSet.indicator (fun q => Real.exp (-(a * deSitter4DiamondVolume 1 q.2 (-1, 0)))) q :=
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (hV.comp measurable_snd)).neg).indicator hpopen.measurableSet
    have hsm : StronglyMeasurable fun z : Event4 =>
        ∫ y in D, pairSet.indicator
          (fun q => Real.exp (-(a * deSitter4DiamondVolume 1 q.2 (-1, 0)))) (z, y)
          ∂deSitter4Measure 1 := hf.stronglyMeasurable.integral_prod_right
    have heq : J = fun z : Event4 => ∫ y in D, pairSet.indicator
        (fun q => Real.exp (-(a * deSitter4DiamondVolume 1 q.2 (-1, 0)))) (z, y)
        ∂deSitter4Measure 1 := by
      funext z
      refine setIntegral_congr_fun hDm fun y _ => ?_
      by_cases h : z ∈ openInterval y (-1, 0)
      · rw [ite_eq_left h, Set.indicator_of_mem (show (z, y) ∈ pairSet from h)]
      · rw [ite_eq_right h, Set.indicator_of_notMem (show (z, y) ∉ pairSet from h)]
    rw [heq]
    exact hsm.measurable
  have hHdom_meas : Measurable Hdom := by
    have hF_m : Measurable fun v : ℝ =>
        (∫ s in Set.Ioo (0 : ℝ) T, Real.exp (-(4 * b * v ^ 2 * s ^ 2))) ^ 2 := by
      have hS : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Set.Ioo (0 : ℝ) T} :=
        measurableSet_Ioo.preimage measurable_snd
      have hsm : StronglyMeasurable fun p : ℝ × ℝ =>
          (Set.Ioo (0 : ℝ) T).indicator
            (fun s => Real.exp (-(4 * b * p.1 ^ 2 * s ^ 2))) p.2 := by
        have heq : (fun p : ℝ × ℝ =>
            (Set.Ioo (0 : ℝ) T).indicator
              (fun s => Real.exp (-(4 * b * p.1 ^ 2 * s ^ 2))) p.2) =
            {p : ℝ × ℝ | p.2 ∈ Set.Ioo (0 : ℝ) T}.indicator
              (fun p => Real.exp (-(4 * b * p.1 ^ 2 * p.2 ^ 2))) := by
          funext ⟨v, s⟩
          by_cases hs : s ∈ Set.Ioo (0 : ℝ) T
          · rw [Set.indicator_of_mem hs,
              Set.indicator_of_mem (show (v, s) ∈ {p : ℝ × ℝ | p.2 ∈ Set.Ioo (0 : ℝ) T} from hs)]
          · rw [Set.indicator_of_notMem hs,
              Set.indicator_of_notMem
                (show (v, s) ∉ {p : ℝ × ℝ | p.2 ∈ Set.Ioo (0 : ℝ) T} from hs)]
        rw [heq]
        exact ((by fun_prop : Measurable fun p : ℝ × ℝ =>
          Real.exp (-(4 * b * p.1 ^ 2 * p.2 ^ 2))).indicator hS).stronglyMeasurable
      have hm : Measurable fun v : ℝ =>
          ∫ s in Set.Ioo (0 : ℝ) T, Real.exp (-(4 * b * v ^ 2 * s ^ 2)) := by
        have hrew : (fun v : ℝ =>
            ∫ s in Set.Ioo (0 : ℝ) T, Real.exp (-(4 * b * v ^ 2 * s ^ 2))) =
            fun v => ∫ s, (Set.Ioo (0 : ℝ) T).indicator
              (fun s => Real.exp (-(4 * b * v ^ 2 * s ^ 2))) s := by
          funext v; rw [integral_indicator measurableSet_Ioo]
        rw [hrew]
        exact hsm.integral_prod_right.measurable
      exact hm.pow_const 2
    dsimp only [Hdom]
    exact ((by fun_prop : Measurable fun z : Event4 =>
      (Real.pi ^ 2 / (2 * b * ‖z.2‖)) ^ 2)).mul
      (hF_m.comp (by fun_prop : Measurable fun z : Event4 => -1 - z.1 - ‖z.2‖))
  have hslice_Hdom : ∀ t ∈ Set.Ioo (-1 - T) (-1 : ℝ),
      IntegrableOn (fun z2 : Space3 => Hdom (t, z2)) (Metric.ball (0 : Space3) (-1 - t)) ∧
      (∫ z2 in Metric.ball (0 : Space3) (-1 - t), Hdom (t, z2)) ≤
        (Real.pi ^ 4 / (4 * b ^ 2)) * (4 * Real.pi) *
          (Real.sqrt Real.pi * T / (2 * Real.sqrt b)) := by
    intro t ht
    have hτ : 0 < -1 - t := by linarith [ht.2]
    let rad : ℝ → ℝ := fun r =>
      (Real.pi ^ 2 / (2 * b * r)) ^ 2 *
        (∫ s in Set.Ioo (0 : ℝ) T, Real.exp (-(4 * b * (-1 - t - r) ^ 2 * s ^ 2))) ^ 2
    have hrad_val : ∀ z2 : Space3, Hdom (t, z2) = rad ‖z2‖ := fun _ => rfl
    have hF_bd : ∀ v : ℝ,
        (∫ s in Set.Ioo (0 : ℝ) T, Real.exp (-(4 * b * v ^ 2 * s ^ 2))) ^ 2 ≤ T ^ 2 := by
      intro v
      have hnn : 0 ≤ ∫ s in Set.Ioo (0 : ℝ) T, Real.exp (-(4 * b * v ^ 2 * s ^ 2)) :=
        setIntegral_nonneg measurableSet_Ioo fun _ _ => (Real.exp_pos _).le
      have h1 : (∫ s in Set.Ioo (0 : ℝ) T, Real.exp (-(4 * b * v ^ 2 * s ^ 2))) ≤ T := by
        have hl : IntegrableOn (fun s : ℝ => Real.exp (-(4 * b * v ^ 2 * s ^ 2)))
            (Set.Ioo (0 : ℝ) T) :=
          ((by fun_prop : Continuous fun s : ℝ =>
            Real.exp (-(4 * b * v ^ 2 * s ^ 2))).continuousOn.integrableOn_Icc).mono_set
            Set.Ioo_subset_Icc_self
        calc
          _ ≤ ∫ _ in Set.Ioo (0 : ℝ) T, (1 : ℝ) :=
            setIntegral_mono_on hl (integrableOn_const (hs := measure_Ioo_lt_top.ne))
              measurableSet_Ioo fun s _ =>
                Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
          _ = T := by
            rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
              ENNReal.toReal_ofReal hT.le, smul_eq_mul, mul_one]
      exact pow_le_pow_left₀ hnn h1 2
    have hint_inv : Integrable ((Metric.ball (0 : Space3) (-1 - t)).indicator
        (fun z2 : Space3 => (Real.pi ^ 2 / (2 * b * ‖z2‖)) ^ 2 * T ^ 2)) := by
      let ginv : Space3 → ℝ := (Metric.ball (0 : Space3) (-1 - t)).indicator
        (fun z2 => (Real.pi ^ 2 / (2 * b * ‖z2‖)) ^ 2 * T ^ 2)
      have hm_inv : Measurable ginv :=
        ((by fun_prop : Measurable fun z2 : Space3 =>
          (Real.pi ^ 2 / (2 * b * ‖z2‖)) ^ 2 * T ^ 2)).indicator Metric.isOpen_ball.measurableSet
      refine ⟨hm_inv.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun z2 => by
        by_cases h : z2 ∈ Metric.ball (0 : Space3) (-1 - t)
        · simp only [Set.indicator_of_mem h]; positivity
        · simp only [Set.indicator_of_notMem h]; exact le_rfl)]
      have hlint_eq : (∫⁻ z2 : Space3, ENNReal.ofReal (ginv z2)) =
          ∫⁻ p : Sphere2 × Set.Ioi (0 : ℝ), ENNReal.ofReal (ginv ((p.2 : ℝ) • (p.1 : Space3)))
            ∂(sphereMeasure.prod (Measure.volumeIoiPow 2)) := by
        have h1 := polar_measurePreserving.lintegral_comp_emb (Homeomorph.measurableEmbedding _)
          (fun p : Sphere2 × Set.Ioi (0 : ℝ) => ENNReal.ofReal (ginv ((p.2 : ℝ) • (p.1 : Space3))))
        simp only [polar_point] at h1
        rw [← h1, lintegral_subtype_comap (measurableSet_singleton _).compl
            (fun z2 : Space3 => ENNReal.ofReal (ginv z2)),
          restrict_compl_singleton]
      rw [hlint_eq, lintegral_prod _ (by
        have hmp := (hm_inv.comp (by fun_prop : Measurable fun p : Sphere2 × Set.Ioi (0 : ℝ) =>
          (p.2 : ℝ) • (p.1 : Space3))).ennreal_ofReal
        exact hmp.aemeasurable)]
      have hinner_le : ∀ u : Sphere2,
          (∫⁻ r : Set.Ioi (0 : ℝ), ENNReal.ofReal (ginv ((r : ℝ) • (u : Space3)))
            ∂Measure.volumeIoiPow 2) ≤
          ENNReal.ofReal ((Real.pi ^ 2 / (2 * b)) ^ 2 * T ^ 2 * (-1 - t)) := by
        intro u
        simp only [Measure.volumeIoiPow]
        have hm_ru : Measurable (fun r : Set.Ioi (0 : ℝ) =>
            ENNReal.ofReal (ginv ((r : ℝ) • (u : Space3)))) :=
          (hm_inv.comp (measurable_subtypeVal.smul_const (u : Space3))).ennreal_ofReal
        rw [lintegral_withDensity_eq_lintegral_mul _
          (by fun_prop : Measurable fun r : Set.Ioi (0 : ℝ) => ENNReal.ofReal ((r : ℝ) ^ 2)) hm_ru]
        simp only [Pi.mul_apply]
        rw [lintegral_subtype_comap measurableSet_Ioi
            (fun r : ℝ => ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (ginv (r • (u : Space3))))]
        have hle_pt : ∀ r ∈ Set.Ioi (0 : ℝ),
            ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (ginv (r • (u : Space3))) ≤
              (Set.Ioo (0 : ℝ) (-1 - t)).indicator
                (fun _ => ENNReal.ofReal ((Real.pi ^ 2 / (2 * b)) ^ 2 * T ^ 2)) r := by
          intro r hr
          have hr0 : 0 < r := hr
          have hn : ‖r • (u : Space3)‖ = r := by
            rw [norm_smul, Real.norm_of_nonneg hr0.le, mem_sphere_zero_iff_norm.mp u.property,
              mul_one]
          by_cases hlt : r < -1 - t
          · have hm : r • (u : Space3) ∈ Metric.ball (0 : Space3) (-1 - t) := by
              rw [Metric.mem_ball, dist_zero_right, hn]; exact hlt
            rw [Set.indicator_of_mem (show r ∈ Set.Ioo (0 : ℝ) (-1 - t) from ⟨hr0, hlt⟩)]
            dsimp only [ginv]
            rw [Set.indicator_of_mem hm, hn, ← ENNReal.ofReal_mul (sq_nonneg r)]
            refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
            field_simp [hb.ne', hr0.ne']
          · have hnm : r • (u : Space3) ∉ Metric.ball (0 : Space3) (-1 - t) := by
              rw [Metric.mem_ball, dist_zero_right, hn]; exact hlt
            dsimp only [ginv]
            rw [Set.indicator_of_notMem hnm, ENNReal.ofReal_zero, mul_zero]
            exact zero_le
        calc
          (∫⁻ r in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (ginv (r • (u : Space3))))
              ≤ ∫⁻ r in Set.Ioi (0 : ℝ), (Set.Ioo (0 : ℝ) (-1 - t)).indicator
                  (fun _ => ENNReal.ofReal ((Real.pi ^ 2 / (2 * b)) ^ 2 * T ^ 2)) r :=
                setLIntegral_mono' measurableSet_Ioi hle_pt
          _ = ENNReal.ofReal ((Real.pi ^ 2 / (2 * b)) ^ 2 * T ^ 2) *
                volume (Set.Ioo (0 : ℝ) (-1 - t)) := by
                rw [lintegral_indicator measurableSet_Ioo,
                  Measure.restrict_restrict measurableSet_Ioo,
                  Set.inter_eq_self_of_subset_left Set.Ioo_subset_Ioi_self,
                  setLIntegral_const]
          _ = ENNReal.ofReal ((Real.pi ^ 2 / (2 * b)) ^ 2 * T ^ 2 * (-1 - t)) := by
                rw [Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
      calc
        (∫⁻ u : Sphere2, ∫⁻ r : Set.Ioi (0 : ℝ), _ ∂Measure.volumeIoiPow 2 ∂sphereMeasure)
            ≤ ∫⁻ _ : Sphere2,
                ENNReal.ofReal ((Real.pi ^ 2 / (2 * b)) ^ 2 * T ^ 2 * (-1 - t)) ∂sphereMeasure :=
              lintegral_mono hinner_le
        _ = ENNReal.ofReal ((Real.pi ^ 2 / (2 * b)) ^ 2 * T ^ 2 * (-1 - t)) *
              sphereMeasure Set.univ := by rw [lintegral_const]
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
    have hint_H : Integrable ((Metric.ball (0 : Space3) (-1 - t)).indicator
        (fun z2 : Space3 => Hdom (t, z2))) := by
      refine hint_inv.mono'
        ((hHdom_meas.comp (measurable_const.prodMk measurable_id)).indicator
          Metric.isOpen_ball.measurableSet).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z2 => ?_)
      by_cases hz2 : z2 ∈ Metric.ball (0 : Space3) (-1 - t)
      · rw [Set.indicator_of_mem hz2, Set.indicator_of_mem hz2, Real.norm_eq_abs,
          abs_of_nonneg (by dsimp only [Hdom]; positivity)]
        dsimp only [Hdom]
        exact mul_le_mul_of_nonneg_left (hF_bd _) (sq_nonneg _)
      · simp [Set.indicator_of_notMem hz2]
    refine ⟨(integrable_indicator_iff Metric.isOpen_ball.measurableSet).mp hint_H, ?_⟩
    rw [← integral_indicator Metric.isOpen_ball.measurableSet, integral_polar hint_H]
    have hrad_eval : ∀ u : Sphere2,
        (∫ r in Set.Ioi (0 : ℝ),
            r ^ 2 * (Metric.ball (0 : Space3) (-1 - t)).indicator
              (fun z2 : Space3 => Hdom (t, z2)) (r • (u : Space3))) ≤
          (Real.pi ^ 4 / (4 * b ^ 2)) * (Real.sqrt Real.pi * T / (2 * Real.sqrt b)) := by
      intro u
      have hcongr : Set.EqOn
          (fun r : ℝ => r ^ 2 * (Metric.ball (0 : Space3) (-1 - t)).indicator
            (fun z2 : Space3 => Hdom (t, z2)) (r • (u : Space3)))
          ((Set.Ioo (0 : ℝ) (-1 - t)).indicator fun r =>
            (Real.pi ^ 4 / (4 * b ^ 2)) *
              (∫ s in Set.Ioo (0 : ℝ) T, Real.exp (-(4 * b * (-1 - t - r) ^ 2 * s ^ 2))) ^ 2)
          (Set.Ioi (0 : ℝ)) := by
        intro r hr
        have hr0 : 0 < r := hr
        have hn : ‖r • (u : Space3)‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg hr0.le, mem_sphere_zero_iff_norm.mp u.property,
            mul_one]
        by_cases hlt : r < -1 - t
        · have hm : r • (u : Space3) ∈ Metric.ball (0 : Space3) (-1 - t) := by
            rw [Metric.mem_ball, dist_zero_right, hn]; exact hlt
          dsimp only
          rw [Set.indicator_of_mem hm,
            Set.indicator_of_mem (show r ∈ Set.Ioo (0 : ℝ) (-1 - t) from ⟨hr0, hlt⟩)]
          dsimp only [Hdom]
          rw [hn]
          have hcoef : r ^ 2 * (Real.pi ^ 2 / (2 * b * r)) ^ 2 = Real.pi ^ 4 / (4 * b ^ 2) := by
            field_simp [hb.ne', hr0.ne']; ring
          rw [← mul_assoc, hcoef]
        · have hnm : r • (u : Space3) ∉ Metric.ball (0 : Space3) (-1 - t) := by
            rw [Metric.mem_ball, dist_zero_right, hn]; exact hlt
          have hni : r ∉ Set.Ioo (0 : ℝ) (-1 - t) := fun h => hlt h.2
          dsimp only
          rw [Set.indicator_of_notMem hnm, Set.indicator_of_notMem hni, mul_zero]
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_self_of_subset_left Set.Ioo_subset_Ioi_self, integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsub : (∫ r in Set.Ioo (0 : ℝ) (-1 - t),
            (∫ s in Set.Ioo (0 : ℝ) T, Real.exp (-(4 * b * (-1 - t - r) ^ 2 * s ^ 2))) ^ 2) =
          ∫ v in Set.Ioo (0 : ℝ) (-1 - t),
            (∫ s in Set.Ioo (0 : ℝ) T, Real.exp (-(4 * b * v ^ 2 * s ^ 2))) ^ 2 := by
        rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hτ.le, ← intervalIntegral.integral_of_le hτ.le]
        have h := intervalIntegral.integral_comp_sub_left
          (f := fun v : ℝ =>
            (∫ s in Set.Ioo (0 : ℝ) T, Real.exp (-(4 * b * v ^ 2 * s ^ 2))) ^ 2)
          (a := 0) (b := -1 - t) (-1 - t)
        simpa only [sub_self, sub_zero] using h
      rw [hsub]
      obtain ⟨hF_int_Ioi, hF_bound_Ioi'⟩ := integral_sq_gauss_cut_Ioi_le hb hT
      have hF_bound_Ioi := (le_div_iff₀ (by positivity)).mpr hF_bound_Ioi'
      exact (setIntegral_mono_set hF_int_Ioi (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (Filter.Eventually.of_forall Set.Ioo_subset_Ioi_self)).trans hF_bound_Ioi
    have hle_sph := integral_mono (integrable_polar_inner hint_H) (integrable_const _) hrad_eval
    rw [integral_const, sphereMeasure_real_univ, smul_eq_mul] at hle_sph
    linarith
  have hHdom_int : IntegrableOn Hdom Cset volume := by
    have hmeas_ind : Measurable (Cset.indicator Hdom) := hHdom_meas.indicator hCopen.measurableSet
    rw [← integrable_indicator_iff hCopen.measurableSet]
    refine ⟨hmeas_ind.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun z => by
      by_cases h : z ∈ Cset
      · rw [Set.indicator_of_mem h]; dsimp only [Hdom]; positivity
      · rw [Set.indicator_of_notMem h]; exact le_rfl)]
    rw [Measure.volume_eq_prod, lintegral_prod _ hmeas_ind.ennreal_ofReal.aemeasurable]
    have hinner : ∀ t : ℝ,
        (∫⁻ z2 : Space3, ENNReal.ofReal (Cset.indicator Hdom (t, z2))) ≤
        (Set.Ioo (-1 - T) (-1 : ℝ)).indicator
          (fun _ => ENNReal.ofReal ((Real.pi ^ 4 / (4 * b ^ 2)) * (4 * Real.pi) *
            (Real.sqrt Real.pi * T / (2 * Real.sqrt b)))) t := by
      intro t
      by_cases ht : t ∈ Set.Ioo (-1 - T) (-1 : ℝ)
      · rw [Set.indicator_of_mem ht]
        have hfn : (fun z2 : Space3 => ENNReal.ofReal (Cset.indicator Hdom (t, z2))) =
            (Metric.ball (0 : Space3) (-1 - t)).indicator
              (fun z2 => ENNReal.ofReal (Hdom (t, z2))) := by
          funext z2
          by_cases hz2 : ‖z2‖ < -1 - t
          · have h1 : (t, z2) ∈ Cset := ⟨ht.1, ht.2, hz2⟩
            have h2 : z2 ∈ Metric.ball (0 : Space3) (-1 - t) := by
              rwa [Metric.mem_ball, dist_zero_right]
            rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
          · have h1 : (t, z2) ∉ Cset := fun h => hz2 h.2.2
            have h2 : z2 ∉ Metric.ball (0 : Space3) (-1 - t) := by
              rwa [Metric.mem_ball, dist_zero_right]
            rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, ENNReal.ofReal_zero]
        rw [hfn, lintegral_indicator Metric.isOpen_ball.measurableSet]
        obtain ⟨hint_s, hbd_s⟩ := hslice_Hdom t ht
        rw [← ofReal_integral_eq_lintegral_ofReal hint_s
          (Filter.Eventually.of_forall fun _ => by dsimp only [Hdom]; positivity)]
        exact ENNReal.ofReal_le_ofReal hbd_s
      · rw [Set.indicator_of_notMem ht]
        have hzero : ∀ z2 : Space3, ENNReal.ofReal (Cset.indicator Hdom (t, z2)) = 0 := fun z2 => by
          rw [Set.indicator_of_notMem (fun h : (t, z2) ∈ Cset => ht ⟨h.1, h.2.1⟩),
            ENNReal.ofReal_zero]
        simp [hzero]
    calc
      (∫⁻ t : ℝ, ∫⁻ z2 : Space3, ENNReal.ofReal (Cset.indicator Hdom (t, z2)))
          ≤ ∫⁻ t : ℝ, (Set.Ioo (-1 - T) (-1 : ℝ)).indicator
              (fun _ => ENNReal.ofReal ((Real.pi ^ 4 / (4 * b ^ 2)) * (4 * Real.pi) *
                (Real.sqrt Real.pi * T / (2 * Real.sqrt b)))) t := lintegral_mono hinner
      _ = ENNReal.ofReal ((Real.pi ^ 4 / (4 * b ^ 2)) * (4 * Real.pi) *
            (Real.sqrt Real.pi * T / (2 * Real.sqrt b))) *
          volume (Set.Ioo (-1 - T) (-1 : ℝ)) := by
            rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioo_lt_top
  have hstep1 : (∫ z in D, (J z) ^ 2 ∂deSitter4Measure 1) ≤ ∫ z in Cset, Hdom z ∂volume := by
    rw [deSitter4Measure, restrict_withDensity hDm,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hzero_ae : ∀ᵐ z : Event4 ∂volume, z.2 ≠ 0 := by
      rw [Measure.volume_eq_prod]
      have h0 : (volume : Measure Space3) {(0 : Space3)} = 0 := measure_singleton 0
      have hpre : {z : Event4 | ¬ z.2 ≠ 0} = Set.univ ×ˢ {(0 : Space3)} := by
        ext ⟨t, z2⟩; simp
      rw [ae_iff, hpre, Measure.prod_prod, h0, mul_zero]
    have hae_le : ∀ᵐ z ∂(volume.restrict D),
        (ENNReal.ofReal ((1 * z.1) ^ 4)⁻¹).toReal • (J z) ^ 2 ≤ Hdom z := by
      filter_upwards [ae_restrict_mem hDm, ae_restrict_of_ae hzero_ae] with z hz hz2
      rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (by positivity)), smul_eq_mul]
      have hdens : ((1 * z.1) ^ 4)⁻¹ ≤ 1 := by
        have hz1 : z.1 < -1 := (hDsub hz).2.1
        have hpow : (1 : ℝ) ≤ (1 * z.1) ^ 4 := by
          have h2 : (1 : ℝ) ^ 4 ≤ (-z.1) ^ 4 := pow_le_pow_left₀ zero_le_one (by linarith) 4
          linarith [show (-z.1) ^ 4 = (1 * z.1) ^ 4 by ring, show (1 : ℝ) ^ 4 = 1 by norm_num]
        exact inv_le_one_of_one_le₀ hpow
      have hJ_nn : 0 ≤ J z := setIntegral_nonneg hDm fun y _ => by
        split_ifs
        · exact (Real.exp_pos _).le
        · exact le_rfl
      have hrz_pos : 0 < ‖z.2‖ := norm_pos_iff.mpr hz2
      have hJ_le := (le_div_iff₀' (by positivity : 0 < 2 * b * ‖z.2‖)).mpr
        (integral_exp_past_z_unit_le hT ha hz hz2)
      rw [mul_div_right_comm] at hJ_le
      have hJsq : (J z) ^ 2 ≤ Hdom z := by
        have h1 := pow_le_pow_left₀ hJ_nn hJ_le 2
        dsimp only [Hdom]
        rwa [mul_pow] at h1
      have hmul := mul_le_mul hdens hJsq (sq_nonneg _) zero_le_one
      linarith
    have hlhs_int : IntegrableOn (fun z : Event4 =>
        (ENNReal.ofReal ((1 * z.1) ^ 4)⁻¹).toReal • (J z) ^ 2) D volume := by
      refine (hHdom_int.mono_set hDsub).mono'
        (((by fun_prop : Measurable fun z : Event4 =>
          (ENNReal.ofReal ((1 * z.1) ^ 4)⁻¹).toReal).smul
            (hJ_meas.pow_const 2)).aestronglyMeasurable)
        ?_
      filter_upwards [hae_le] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (by
        rw [smul_eq_mul]
        exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))]
      exact hz
    calc
      (∫ z in D, _ ∂volume) ≤ ∫ z in D, Hdom z ∂volume :=
            integral_mono_ae hlhs_int (hHdom_int.mono_set hDsub) hae_le
      _ ≤ ∫ z in Cset, Hdom z ∂volume :=
            setIntegral_mono_set hHdom_int
              (Filter.Eventually.of_forall fun _ => by dsimp only [Hdom]; positivity)
              (Filter.Eventually.of_forall hDsub)
  change (∫ z in D, (J z) ^ 2 ∂deSitter4Measure 1) ≤ _
  refine hstep1.trans ?_
  rw [← integral_indicator hCopen.measurableSet, Measure.volume_eq_prod,
    integral_prod _ (hHdom_int.integrable_indicator hCopen.measurableSet)]
  have hinner_C : ∀ t : ℝ,
      (∫ z2 : Space3, Cset.indicator Hdom (t, z2)) =
      (Set.Ioo (-1 - T) (-1 : ℝ)).indicator
        (fun t => ∫ z2 in Metric.ball (0 : Space3) (-1 - t), Hdom (t, z2)) t := by
    intro t
    by_cases ht : t ∈ Set.Ioo (-1 - T) (-1 : ℝ)
    · rw [Set.indicator_of_mem ht]
      have hfn : (fun z2 : Space3 => Cset.indicator Hdom (t, z2)) =
          (Metric.ball (0 : Space3) (-1 - t)).indicator (fun z2 => Hdom (t, z2)) := by
        funext z2
        by_cases hz2 : ‖z2‖ < -1 - t
        · rw [Set.indicator_of_mem (show (t, z2) ∈ Cset from ⟨ht.1, ht.2, hz2⟩),
            Set.indicator_of_mem (by rwa [Metric.mem_ball, dist_zero_right])]
        · rw [Set.indicator_of_notMem (fun h : (t, z2) ∈ Cset => hz2 h.2.2),
            Set.indicator_of_notMem (by rwa [Metric.mem_ball, dist_zero_right])]
      rw [hfn, integral_indicator Metric.isOpen_ball.measurableSet]
    · rw [Set.indicator_of_notMem ht]
      have hzero : ∀ z2 : Space3, Cset.indicator Hdom (t, z2) = 0 := fun z2 =>
        Set.indicator_of_notMem (fun h : (t, z2) ∈ Cset => ht ⟨h.1, h.2.1⟩) _
      simp [hzero]
  simp_rw [hinner_C]
  rw [integral_indicator measurableSet_Ioo]
  have houter_int : IntegrableOn (fun t : ℝ =>
      ∫ z2 in Metric.ball (0 : Space3) (-1 - t), Hdom (t, z2)) (Set.Ioo (-1 - T) (-1 : ℝ)) :=
    (hHdom_int.integrable_indicator hCopen.measurableSet).integral_prod_left.integrableOn.congr_fun
      (fun t ht => by dsimp only; rw [hinner_C t, Set.indicator_of_mem ht]) measurableSet_Ioo
  have hstep2 :
      (∫ t in Set.Ioo (-1 - T) (-1 : ℝ),
        ∫ z2 in Metric.ball (0 : Space3) (-1 - t), Hdom (t, z2)) ≤
      T * ((Real.pi ^ 4 / (4 * b ^ 2)) * (4 * Real.pi) *
        (Real.sqrt Real.pi * T / (2 * Real.sqrt b))) := by
    calc
      _ ≤ ∫ _ in Set.Ioo (-1 - T) (-1 : ℝ),
            ((Real.pi ^ 4 / (4 * b ^ 2)) * (4 * Real.pi) *
              (Real.sqrt Real.pi * T / (2 * Real.sqrt b))) :=
            setIntegral_mono_on houter_int
              (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo
              fun t ht => (hslice_Hdom t ht).2
      _ = T * ((Real.pi ^ 4 / (4 * b ^ 2)) * (4 * Real.pi) *
            (Real.sqrt Real.pi * T / (2 * Real.sqrt b))) := by
            rw [setIntegral_const, Measure.real, Real.volume_Ioo,
              show (-1 : ℝ) - (-1 - T) = T by ring, ENNReal.toReal_ofReal hT.le, smul_eq_mul]
  refine hstep2.trans (le_of_eq ?_)
  dsimp only [b, cT]
  have hsq_b : Real.sqrt (a * (Real.pi / (24 * (1 + T) ^ 4))) =
      Real.sqrt a * Real.sqrt Real.pi / (2 * Real.sqrt 6 * (1 + T) ^ 2) := by
    rw [Real.sqrt_mul ha.le, Real.sqrt_div Real.pi_pos.le,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 24),
      show (24 : ℝ) = 2 ^ 2 * 6 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
      show (1 + T) ^ 4 = ((1 + T) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
    ring
  rw [hsq_b]
  have hsa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h1T : 1 + T ≠ 0 := by linarith
  field_simp [ha.ne', Real.pi_pos.ne', hsa, hspi, hs6, h1T]
  ring

open Classical in
private theorem integral_triple_overlap_ds4_le
    {H : ℝ} (hH : 0 < H) {p x : Event4} (hx : x.1 < 0)
    (hpx : p ∈ chronologicalPast x) {a : ℝ} (ha : 0 < a) :
    let T := (x.1 - p.1) / (-x.1)
    (∫ z in openInterval p x,
        (∫ y in openInterval p x,
          (if z ∈ openInterval y x then
            Real.exp (-(a * deSitter4DiamondVolume H y x)) else 0)
          ∂deSitter4Measure H) ^ 2
        ∂deSitter4Measure H) * (H ^ 2 * a ^ 2 * Real.sqrt a) ≤
      576 * Real.sqrt 6 * Real.pi ^ 3 * T ^ 2 * (1 + T) ^ 10 := by
  dsimp only
  rw [← le_div_iff₀ (by positivity : 0 < H ^ 2 * a ^ 2 * Real.sqrt a)]
  let lam : ℝ := -x.1
  have hlam : 0 < lam := neg_pos.mpr hx
  let T : ℝ := (x.1 - p.1) / lam
  let dvec : Space3 := lam⁻¹ • (p.2 - x.2)
  have hT : 0 < T := by
    have h1 : ‖x.2 - p.2‖ < x.1 - p.1 := hpx
    exact div_pos (by linarith [norm_nonneg (x.2 - p.2)]) hlam
  let st : Event4 → Event4 := fun z => (lam * z.1, x.2 + lam • z.2)
  let D0 : Set Event4 := openInterval (-1 - T, dvec) (-1, 0)
  let D1 : Set Event4 := openInterval p x
  have hS0 : MeasurableSet D0 := (isOpen_openInterval _ _).measurableSet
  have hS1 : MeasurableSet D1 := (isOpen_openInterval _ _).measurableSet
  have hst_img : st '' D0 = D1 := by
    ext w
    constructor
    · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
      have hp1 : p.1 = lam * (-1 - T) := by dsimp only [T, lam]; field_simp [hx.ne]; ring
      have hx1 : x.1 = lam * (-1 : ℝ) := by dsimp only [lam]; ring
      refine ⟨?_, ?_⟩
      · change ‖x.2 + lam • z.2 - p.2‖ < lam * z.1 - p.1
        have hs : x.2 + lam • z.2 - p.2 = lam • (z.2 - dvec) := by
          dsimp only [dvec]
          rw [smul_sub, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]; abel
        rw [hs, norm_smul, Real.norm_of_nonneg hlam.le, hp1, ← mul_sub]
        exact mul_lt_mul_of_pos_left h1 hlam
      · change ‖x.2 - (x.2 + lam • z.2)‖ < x.1 - lam * z.1
        have hs : x.2 - (x.2 + lam • z.2) = lam • ((0 : Space3) - z.2) := by
          rw [sub_add_eq_sub_sub, sub_self, zero_sub, zero_sub, smul_neg]
        rw [hs, norm_smul, Real.norm_of_nonneg hlam.le, hx1, ← mul_sub]
        exact mul_lt_mul_of_pos_left h2 hlam
    · intro ⟨h1, h2⟩
      refine ⟨(lam⁻¹ * w.1, lam⁻¹ • (w.2 - x.2)), ⟨?_, ?_⟩, ?_⟩
      · change ‖lam⁻¹ • (w.2 - x.2) - dvec‖ < lam⁻¹ * w.1 - (-1 - T)
        have hs : lam⁻¹ • (w.2 - x.2) - dvec = lam⁻¹ • (w.2 - p.2) := by
          dsimp only [dvec]; rw [← smul_sub]; congr 1; abel
        rw [hs, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le)]
        have ht : lam⁻¹ * w.1 - (-1 - T) = lam⁻¹ * (w.1 - p.1) := by
          dsimp only [T, lam]; field_simp [hx.ne]; ring
        rw [ht]
        exact mul_lt_mul_of_pos_left h1 (inv_pos.mpr hlam)
      · change ‖(0 : Space3) - lam⁻¹ • (w.2 - x.2)‖ < (-1 : ℝ) - lam⁻¹ * w.1
        have hs : (0 : Space3) - lam⁻¹ • (w.2 - x.2) = lam⁻¹ • (x.2 - w.2) := by
          rw [zero_sub, ← smul_neg, neg_sub]
        rw [hs, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le)]
        have ht : (-1 : ℝ) - lam⁻¹ * w.1 = lam⁻¹ * (x.1 - w.1) := by
          dsimp only [lam]; field_simp [hx.ne]; ring
        rw [ht]
        exact mul_lt_mul_of_pos_left h2 (inv_pos.mpr hlam)
      · refine Prod.ext (mul_inv_cancel_left₀ hlam.ne' w.1) ?_
        change x.2 + lam • (lam⁻¹ • (w.2 - x.2)) = w.2
        rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul, add_sub_cancel]
  have hst_mem_int : ∀ z0 y0 : Event4,
      st z0 ∈ openInterval (st y0) x ↔ z0 ∈ openInterval y0 (-1, 0) := by
    intro z0 y0
    have hx1 : x.1 = lam * (-1 : ℝ) := by dsimp only [lam]; ring
    have h1 : ‖(st z0).2 - (st y0).2‖ < (st z0).1 - (st y0).1 ↔ ‖z0.2 - y0.2‖ < z0.1 - y0.1 := by
      dsimp only [st]
      have hs : x.2 + lam • z0.2 - (x.2 + lam • y0.2) = lam • (z0.2 - y0.2) := by
        rw [smul_sub]; abel
      rw [hs, norm_smul, Real.norm_of_nonneg hlam.le, ← mul_sub, mul_lt_mul_iff_right₀ hlam]
    have h2 : ‖x.2 - (st z0).2‖ < x.1 - (st z0).1 ↔ ‖(0 : Space3) - z0.2‖ < (-1 : ℝ) - z0.1 := by
      dsimp only [st]
      have hs : x.2 - (x.2 + lam • z0.2) = lam • ((0 : Space3) - z0.2) := by
        rw [sub_add_eq_sub_sub, sub_self, zero_sub, zero_sub, smul_neg]
      rw [hs, norm_smul, Real.norm_of_nonneg hlam.le, hx1, ← mul_sub, mul_lt_mul_iff_right₀ hlam]
    exact and_congr h1 h2
  have hvol_scale : ∀ z : Event4,
      deSitter4DiamondVolume H (st z) x = (H ^ 4)⁻¹ * deSitter4DiamondVolume 1 z (-1, 0) := by
    intro z
    unfold deSitter4DiamondVolume
    have hsig : ((x.1 - (st z).1) ^ 2 - ‖x.2 - (st z).2‖ ^ 2) / (4 * (st z).1 * x.1) =
        (((-1 : ℝ) - z.1) ^ 2 - ‖(0 : Space3) - z.2‖ ^ 2) / (4 * z.1 * (-1 : ℝ)) := by
      have hx1 : x.1 = lam * (-1 : ℝ) := by dsimp only [lam]; ring
      have hsub2 : x.2 - (st z).2 = lam • ((0 : Space3) - z.2) := by
        dsimp only [st]; rw [sub_add_eq_sub_sub, sub_self, zero_sub, zero_sub, smul_neg]
      rw [hsub2, norm_smul, Real.norm_of_nonneg hlam.le, mul_pow]
      dsimp only [st]
      rw [hx1, ← mul_sub, mul_pow]
      by_cases hz1 : z.1 = 0
      · simp [hz1]
      · field_simp [hlam.ne', hz1]
    rw [hsig]; simp only [one_pow, mul_one]; field_simp [hH.ne']
  have hst_inj : Function.Injective st := by
    intro u v huv
    exact Prod.ext (mul_left_cancel₀ hlam.ne' (congrArg Prod.fst huv))
      (smul_right_injective Space3 hlam.ne' (add_left_cancel (congrArg Prod.snd huv)))
  have hst_deriv : ∀ z : Event4,
      HasFDerivAt st (lam • ContinuousLinearMap.id ℝ Event4) z := fun z => by
    have hfun : st = fun w : Event4 => (0, x.2) + lam • w := by funext w; ext <;> simp [st]
    rw [hfun]
    exact ((hasFDerivAt_id z).const_smul lam).const_add (0, x.2)
  have hst_det : LinearMap.det (lam • ContinuousLinearMap.id ℝ Event4).toLinearMap = lam ^ 4 := by
    change LinearMap.det (lam • (LinearMap.id : Event4 →ₗ[ℝ] Event4)) = lam ^ 4
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
    have hdim : Module.finrank ℝ Event4 = 4 := by
      rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
    rw [hdim]
  have hchange : ∀ F : Event4 → ℝ,
      (∫ w in D1, F w ∂deSitter4Measure H) =
      (H ^ 4)⁻¹ * ∫ z in D0, F (st z) ∂deSitter4Measure 1 := by
    intro F
    rw [deSitter4Measure, deSitter4Measure, restrict_withDensity hS1, restrict_withDensity hS0,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have := volume_event_isAddHaar
    rw [← hst_img, integral_image_eq_integral_abs_det_fderiv_smul volume hS0
      (fun z _ => (hst_deriv z).hasFDerivWithinAt) hst_inj.injOn, ← integral_const_mul]
    refine setIntegral_congr_fun hS0 fun z hz => ?_
    have hz1 : z.1 ≠ 0 := by
      have h2 : ‖(0 : Space3) - z.2‖ < (-1 : ℝ) - z.1 := hz.2
      linarith [norm_nonneg ((0 : Space3) - z.2)]
    rw [ContinuousLinearMap.det, hst_det, abs_of_pos (pow_pos hlam 4),
      ENNReal.toReal_ofReal (inv_nonneg.mpr (by positivity)),
      ENNReal.toReal_ofReal (inv_nonneg.mpr (by positivity)),
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    dsimp only [st]
    have hfac : lam ^ 4 * ((H * (lam * z.1)) ^ 4)⁻¹ = (H ^ 4)⁻¹ * ((1 * z.1) ^ 4)⁻¹ := by
      field_simp [hH.ne', hlam.ne', hz1]
    calc
      lam ^ 4 * (((H * (lam * z.1)) ^ 4)⁻¹ * F (lam * z.1, x.2 + lam • z.2))
          = (lam ^ 4 * ((H * (lam * z.1)) ^ 4)⁻¹) * F (lam * z.1, x.2 + lam • z.2) := by ring
      _ = (H ^ 4)⁻¹ * (((1 * z.1) ^ 4)⁻¹ * F (lam * z.1, x.2 + lam • z.2)) := by rw [hfac]; ring
  rw [hchange]
  have hinner_scale : ∀ z0 : Event4,
      (∫ y in D1, (if st z0 ∈ openInterval y x then
          Real.exp (-(a * deSitter4DiamondVolume H y x)) else 0) ∂deSitter4Measure H) ^ 2 =
      ((H ^ 4)⁻¹) ^ 2 *
        (∫ y0 in D0, (if z0 ∈ openInterval y0 (-1, 0) then
          Real.exp (-((a / H ^ 4) * deSitter4DiamondVolume 1 y0 (-1, 0))) else 0)
          ∂deSitter4Measure 1) ^ 2 := by
    intro z0
    rw [hchange, mul_pow]
    congr 2
    refine setIntegral_congr_fun hS0 fun y0 _ => ?_
    rw [hst_mem_int z0 y0, hvol_scale y0]
    congr 2
    ring
  change (H ^ 4)⁻¹ * ∫ z0 in D0, (∫ y in D1, (if st z0 ∈ openInterval y x then
      Real.exp (-(a * deSitter4DiamondVolume H y x)) else 0) ∂deSitter4Measure H) ^ 2
      ∂deSitter4Measure 1 ≤ _
  simp_rw [hinner_scale]
  rw [integral_const_mul]
  have hunit := (le_div_iff₀ (by positivity)).mpr
    (integral_triple_overlap_ds4_unit_le (dvec := dvec) hT
      (a := a / H ^ 4) (div_pos ha (pow_pos hH 4)))
  have hmul := mul_le_mul_of_nonneg_left hunit
    (by positivity : 0 ≤ (H ^ 4)⁻¹ * ((H ^ 4)⁻¹) ^ 2)
  rw [← mul_assoc]
  refine hmul.trans (le_of_eq ?_)
  have hsqH : Real.sqrt (a / H ^ 4) = Real.sqrt a / H ^ 2 := by
    rw [Real.sqrt_div ha.le, show H ^ 4 = (H ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg H)]
  rw [hsqH]
  have hsa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  field_simp [hH.ne', ha.ne', hsa]
  ring

private theorem integral_exp_ball3_le_local {τ b : ℝ} (hτ : 0 < τ) (hb : 0 < b) :
    Real.sqrt b * (∫ z in Metric.ball (0 : Space3) τ, Real.exp (-(b * (τ - ‖z‖) ^ 2))) ≤
      2 * Real.pi * Real.sqrt Real.pi * τ ^ 2 := by
  rw [← le_div_iff₀' (Real.sqrt_pos.mpr hb)]
  let g : Space3 → ℝ := (Metric.ball (0 : Space3) τ).indicator
    (fun z => Real.exp (-(b * (τ - ‖z‖) ^ 2)))
  have hg_int : Integrable g := by
    have hmeas : Measurable g :=
      (by fun_prop : Continuous fun z : Space3 =>
        Real.exp (-(b * (τ - ‖z‖) ^ 2))).measurable.indicator Metric.isOpen_ball.measurableSet
    have hball_fin : (volume : Measure Space3) (Metric.ball (0 : Space3) τ) ≠ ⊤ :=
      (measure_ball_lt_top (x := (0 : Space3)) (r := τ)).ne
    have h1int : Integrable ((Metric.ball (0 : Space3) τ).indicator (fun _ : Space3 => (1 : ℝ))) :=
      (integrableOn_const (C := (1 : ℝ)) (hs := hball_fin)).integrable_indicator
        Metric.isOpen_ball.measurableSet
    refine h1int.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    dsimp only [g]
    by_cases hz : z ∈ Metric.ball (0 : Space3) τ
    · simp only [Set.indicator_of_mem hz, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    · simp [Set.indicator_of_notMem hz]
  rw [← integral_indicator Metric.isOpen_ball.measurableSet]
  change (∫ z, g z) ≤ _
  rw [integral_polar hg_int]
  have hradial : ∀ u : Sphere2,
      (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * g (r • (u : Space3))) ≤
        τ ^ 2 * (Real.sqrt Real.pi / (2 * Real.sqrt b)) := by
    intro u
    have hnorm_smul : ∀ r : ℝ, 0 < r → ‖r • (u : Space3)‖ = r := fun r hr => by
      rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp u.property, mul_one]
    have hcongr : Set.EqOn (fun r : ℝ => r ^ 2 * g (r • (u : Space3)))
        ((Set.Ioo (0 : ℝ) τ).indicator (fun r => r ^ 2 * Real.exp (-(b * (τ - r) ^ 2))))
        (Set.Ioi (0 : ℝ)) := by
      intro r hr
      have hr0 : 0 < r := hr
      by_cases hlt : r < τ
      · have hm : r • (u : Space3) ∈ Metric.ball (0 : Space3) τ := by
          rw [Metric.mem_ball, dist_zero_right, hnorm_smul r hr0]; exact hlt
        simp only [g, Set.indicator_of_mem hm,
          Set.indicator_of_mem (show r ∈ Set.Ioo 0 τ from ⟨hr0, hlt⟩), hnorm_smul r hr0]
      · have hnm : r • (u : Space3) ∉ Metric.ball (0 : Space3) τ := by
          rw [Metric.mem_ball, dist_zero_right, hnorm_smul r hr0]; exact hlt
        have hni : r ∉ Set.Ioo (0 : ℝ) τ := fun h => hlt h.2
        simp only [g, Set.indicator_of_notMem hnm, Set.indicator_of_notMem hni, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_self_of_subset_left Set.Ioo_subset_Ioi_self]
    have hint_lhs : IntegrableOn (fun r : ℝ => r ^ 2 * Real.exp (-(b * (τ - r) ^ 2)))
        (Set.Ioo (0 : ℝ) τ) volume :=
      ((by fun_prop : Continuous fun r : ℝ =>
        r ^ 2 * Real.exp (-(b * (τ - r) ^ 2))).continuousOn.integrableOn_Icc).mono_set
        Set.Ioo_subset_Icc_self
    have hint_rhs : IntegrableOn (fun r : ℝ => τ ^ 2 * Real.exp (-(b * (τ - r) ^ 2)))
        (Set.Ioo (0 : ℝ) τ) volume :=
      ((by fun_prop : Continuous fun r : ℝ =>
        τ ^ 2 * Real.exp (-(b * (τ - r) ^ 2))).continuousOn.integrableOn_Icc).mono_set
        Set.Ioo_subset_Icc_self
    have hstep1 : (∫ r in Set.Ioo (0 : ℝ) τ, r ^ 2 * Real.exp (-(b * (τ - r) ^ 2))) ≤
        τ ^ 2 * ∫ r in Set.Ioo (0 : ℝ) τ, Real.exp (-(b * (τ - r) ^ 2)) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo fun r hr => ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.1.le hr.2.le 2) (Real.exp_pos _).le
    have hsub : (∫ r in Set.Ioo (0 : ℝ) τ, Real.exp (-(b * (τ - r) ^ 2))) =
        ∫ v in Set.Ioo (0 : ℝ) τ, Real.exp (-(b * v ^ 2)) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hτ.le, ← intervalIntegral.integral_of_le hτ.le]
      have h := intervalIntegral.integral_comp_sub_left
        (f := fun v : ℝ => Real.exp (-(b * v ^ 2))) (a := 0) (b := τ) τ
      simpa using h
    rw [hsub] at hstep1
    exact hstep1.trans
      (mul_le_mul_of_nonneg_left
        ((le_div_iff₀ (by positivity)).mpr (integral_exp_neg_mul_sq_Ioo_le hb)) (sq_nonneg τ))
  have hle_sph := integral_mono (integrable_polar_inner hg_int) (integrable_const _) hradial
  rw [integral_const, sphereMeasure_real_univ, smul_eq_mul] at hle_sph
  have hrew : 4 * Real.pi * (τ ^ 2 * (Real.sqrt Real.pi / (2 * Real.sqrt b))) =
      2 * Real.pi * Real.sqrt Real.pi * τ ^ 2 / Real.sqrt b := by
    field_simp [(Real.sqrt_pos.mpr hb).ne']; ring
  linarith

private theorem integral_exp_ds4_unit_le_local {T : ℝ} {dvec : Space3} (hT : 0 < T)
    {a : ℝ} (ha : 0 < a) :
    Real.sqrt a * (∫ y in openInterval (-1 - T, dvec) (-1, 0),
        Real.exp (-(a * deSitter4DiamondVolume 1 y (-1, 0))) ∂deSitter4Measure 1) ≤
      2 * Real.sqrt 6 * Real.pi * (T ^ 2 * (1 + T) ^ 2) := by
  rw [← le_div_iff₀' (Real.sqrt_pos.mpr ha)]
  let D : Set Event4 := openInterval (-1 - T, dvec) (-1, 0)
  have hDm : MeasurableSet D := (isOpen_openInterval _ _).measurableSet
  let c : ℝ := Real.pi / (24 * (1 + T) ^ 4)
  have hc0 : 0 < c := by dsimp only [c]; positivity
  let Cset : Set Event4 := {y : Event4 | -1 - T < y.1 ∧ y.1 < -1 ∧ ‖y.2‖ < -1 - y.1}
  have hCopen : IsOpen Cset :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        (isOpen_lt continuous_snd.norm (continuous_const.sub continuous_fst)))
  have hCsub : Cset ⊆ Set.Icc (-1 - T) (-1) ×ˢ Metric.closedBall (0 : Space3) T := fun y hy =>
    ⟨⟨hy.1.le, hy.2.1.le⟩, by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith [hy.1, hy.2.2]⟩
  have hCfin : volume Cset < ⊤ :=
    (measure_mono hCsub).trans_lt
      (isCompact_Icc.prod (isCompact_closedBall (0 : Space3) T)).measure_lt_top
  have hDsub : D ⊆ Cset := by
    intro y hy
    have h1 : ‖y.2 - dvec‖ < y.1 - (-1 - T) := hy.1
    have h2 : ‖(0 : Space3) - y.2‖ < (-1 : ℝ) - y.1 := hy.2
    rw [zero_sub, norm_neg] at h2
    exact ⟨by linarith [norm_nonneg (y.2 - dvec)], by linarith [norm_nonneg y.2], h2⟩
  let g_dom : Event4 → ℝ := fun y =>
    Real.exp (-(a * c * ((-1 - y.1) ^ 2 * (-1 - y.1 - ‖y.2‖) ^ 2)))
  have hg_int_vol : IntegrableOn g_dom Cset volume := by
    have : IsFiniteMeasure ((volume : Measure Event4).restrict Cset) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hCfin⟩
    refine Integrable.of_bound (by unfold g_dom; fun_prop : Continuous g_dom).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [g_dom]
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hstep1 :
      (∫ y in D, Real.exp (-(a * deSitter4DiamondVolume 1 y (-1, 0))) ∂deSitter4Measure 1) ≤
      ∫ y in Cset, g_dom y ∂volume := by
    have hV_meas : Measurable fun y : Event4 => deSitter4DiamondVolume 1 y (-1, 0) := by
      unfold deSitter4DiamondVolume; fun_prop
    have hle_pt : ∀ y ∈ D,
        Real.exp (-(a * deSitter4DiamondVolume 1 y (-1, 0))) ≤ g_dom y := fun y hy => by
      refine Real.exp_le_exp.mpr ?_
      have hv := ds4_vol_unit_lower_bound_sq hT hy
      have hnorm : ‖y.2‖ < -1 - y.1 := (hDsub hy).2.2
      have hprod : (-1 - y.1) * (-1 - y.1 - ‖y.2‖) ≤ (-1 - y.1) ^ 2 - ‖y.2‖ ^ 2 := by
        nlinarith [norm_nonneg y.2]
      have hsq : ((-1 - y.1) * (-1 - y.1 - ‖y.2‖)) ^ 2 ≤ ((-1 - y.1) ^ 2 - ‖y.2‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by nlinarith [norm_nonneg y.2]) hprod 2
      have hv' : c * ((-1 - y.1) ^ 2 * (-1 - y.1 - ‖y.2‖) ^ 2) ≤
          deSitter4DiamondVolume 1 y (-1, 0) := by
        have h1 : c * ((-1 - y.1) * (-1 - y.1 - ‖y.2‖)) ^ 2 ≤
            c * ((-1 - y.1) ^ 2 - ‖y.2‖ ^ 2) ^ 2 := mul_le_mul_of_nonneg_left hsq hc0.le
        dsimp only [c] at h1 ⊢
        linarith [show ((-1 - y.1) * (-1 - y.1 - ‖y.2‖)) ^ 2 =
          (-1 - y.1) ^ 2 * (-1 - y.1 - ‖y.2‖) ^ 2 by ring]
      nlinarith [mul_le_mul_of_nonneg_left hv' ha.le]
    have hdens_le : ∀ y ∈ D, ((1 * y.1) ^ 4)⁻¹ ≤ (1 : ℝ) := fun y hy => by
      have hy1 : y.1 < -1 := (hDsub hy).2.1
      have hpow : (1 : ℝ) ≤ (1 * y.1) ^ 4 := by
        have h2 : (1 : ℝ) ^ 4 ≤ (-y.1) ^ 4 := pow_le_pow_left₀ zero_le_one (by linarith) 4
        linarith [show (-y.1) ^ 4 = (1 * y.1) ^ 4 by ring, show (1 : ℝ) ^ 4 = 1 by norm_num]
      exact inv_le_one_of_one_le₀ hpow
    rw [deSitter4Measure, restrict_withDensity hDm,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hcongr : (∫ y in D, (ENNReal.ofReal ((1 * y.1) ^ 4)⁻¹).toReal •
          Real.exp (-(a * deSitter4DiamondVolume 1 y (-1, 0))) ∂volume) =
        ∫ y in D, ((1 * y.1) ^ 4)⁻¹ *
          Real.exp (-(a * deSitter4DiamondVolume 1 y (-1, 0))) ∂volume := by
      refine setIntegral_congr_fun hDm fun y _ => ?_
      rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (by positivity)), smul_eq_mul]
    rw [hcongr]
    have h_int_vol_D : IntegrableOn (fun y : Event4 =>
        ((1 * y.1) ^ 4)⁻¹ * Real.exp (-(a * deSitter4DiamondVolume 1 y (-1, 0)))) D volume := by
      refine (hg_int_vol.mono_set hDsub).mono'
        (((by fun_prop : Measurable fun y : Event4 => ((1 * y.1) ^ 4)⁻¹).mul
          (Real.continuous_exp.measurable.comp
            (measurable_const.mul hV_meas).neg)).aestronglyMeasurable)
        ?_
      filter_upwards [ae_restrict_mem hDm] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (by positivity))
        (Real.exp_pos _).le)]
      have hmul := mul_le_mul (hdens_le y hy) (hle_pt y hy) (Real.exp_pos _).le zero_le_one
      linarith
    calc
      (∫ y in D, _ ∂volume) ≤ ∫ y in D, g_dom y ∂volume :=
        setIntegral_mono_on h_int_vol_D (hg_int_vol.mono_set hDsub) hDm fun y hy => by
          have := mul_le_mul (hdens_le y hy) (hle_pt y hy) (Real.exp_pos _).le zero_le_one
          linarith
      _ ≤ ∫ y in Cset, g_dom y ∂volume :=
        setIntegral_mono_set hg_int_vol
          (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
          (Filter.Eventually.of_forall hDsub)
  refine hstep1.trans ?_
  rw [← integral_indicator hCopen.measurableSet, Measure.volume_eq_prod,
    integral_prod _ (hg_int_vol.integrable_indicator hCopen.measurableSet)]
  have hinner : ∀ t : ℝ,
      (∫ z : Space3, Cset.indicator g_dom (t, z)) =
      (Set.Ioo (-1 - T) (-1)).indicator
        (fun t => ∫ z in Metric.ball (0 : Space3) (-1 - t),
          Real.exp (-(a * c * (-1 - t) ^ 2 * (-1 - t - ‖z‖) ^ 2))) t := by
    intro t
    by_cases ht : t ∈ Set.Ioo (-1 - T) (-1)
    · rw [Set.indicator_of_mem ht]
      have hfn : (fun z : Space3 => Cset.indicator g_dom (t, z)) =
          (Metric.ball (0 : Space3) (-1 - t)).indicator
            (fun z => Real.exp (-(a * c * (-1 - t) ^ 2 * (-1 - t - ‖z‖) ^ 2))) := by
        funext z
        by_cases hz : ‖z‖ < -1 - t
        · rw [Set.indicator_of_mem (show (t, z) ∈ Cset from ⟨ht.1, ht.2, hz⟩),
            Set.indicator_of_mem (by rwa [Metric.mem_ball, dist_zero_right])]
          dsimp only [g_dom]; congr 1; ring
        · rw [Set.indicator_of_notMem (fun h : (t, z) ∈ Cset => hz h.2.2),
            Set.indicator_of_notMem (by rwa [Metric.mem_ball, dist_zero_right])]
      rw [hfn, integral_indicator Metric.isOpen_ball.measurableSet]
    · rw [Set.indicator_of_notMem ht]
      have hzero : ∀ z : Space3, Cset.indicator g_dom (t, z) = 0 := fun z =>
        Set.indicator_of_notMem (fun h : (t, z) ∈ Cset => ht ⟨h.1, h.2.1⟩) _
      simp [hzero]
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Ioo]
  have houter_int : IntegrableOn (fun t : ℝ =>
      ∫ z in Metric.ball (0 : Space3) (-1 - t),
        Real.exp (-(a * c * (-1 - t) ^ 2 * (-1 - t - ‖z‖) ^ 2)))
      (Set.Ioo (-1 - T) (-1)) volume :=
    (hg_int_vol.integrable_indicator hCopen.measurableSet).integral_prod_left.integrableOn.congr_fun
      (fun t ht => by dsimp only; rw [hinner t, Set.indicator_of_mem ht]) measurableSet_Ioo
  have hbound_int : IntegrableOn (fun t : ℝ =>
      (2 * Real.pi * Real.sqrt Real.pi / Real.sqrt (a * c)) * (-1 - t))
      (Set.Ioo (-1 - T) (-1)) volume :=
    ((by fun_prop : Continuous fun t : ℝ =>
      (2 * Real.pi * Real.sqrt Real.pi / Real.sqrt (a * c)) *
        (-1 - t)).continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hstep2 :
      (∫ t in Set.Ioo (-1 - T) (-1),
        ∫ z in Metric.ball (0 : Space3) (-1 - t),
          Real.exp (-(a * c * (-1 - t) ^ 2 * (-1 - t - ‖z‖) ^ 2))) ≤
      ∫ t in Set.Ioo (-1 - T) (-1),
        (2 * Real.pi * Real.sqrt Real.pi / Real.sqrt (a * c)) * (-1 - t) := by
    refine setIntegral_mono_on houter_int hbound_int measurableSet_Ioo fun t ht => ?_
    have hτ : 0 < -1 - t := by linarith [ht.2]
    have hb : 0 < a * c * (-1 - t) ^ 2 := by positivity
    have hball := (le_div_iff₀' (Real.sqrt_pos.mpr hb)).mpr (integral_exp_ball3_le_local hτ hb)
    have hsq_b : Real.sqrt (a * c * (-1 - t) ^ 2) = Real.sqrt (a * c) * (-1 - t) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hτ.le]
    rw [hsq_b] at hball
    have hrew : 2 * Real.pi * Real.sqrt Real.pi * (-1 - t) ^ 2 /
        (Real.sqrt (a * c) * (-1 - t)) =
        (2 * Real.pi * Real.sqrt Real.pi / Real.sqrt (a * c)) * (-1 - t) := by
      field_simp [hτ.ne', (Real.sqrt_pos.mpr (mul_pos ha hc0)).ne']
    linarith
  refine hstep2.trans ?_
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_const_mul]
  have hint_t : (∫ t in (-1 - T)..(-1 : ℝ), (-1 - t)) = T ^ 2 / 2 := by
    have hd : ∀ t ∈ Set.uIcc (-1 - T) (-1 : ℝ),
        HasDerivAt (fun s : ℝ => -(-1 - s) ^ 2 / 2) (-1 - t) t := fun t _ => by
      have h1 : HasDerivAt (fun s : ℝ => -1 - s) (-1 : ℝ) t :=
        ((hasDerivAt_const t (-1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
      exact (((h1.pow 2).neg).div_const 2).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun s : ℝ => -1 - s).intervalIntegrable _ _)]
    ring
  rw [hint_t]
  have hsqrt_c : Real.sqrt c = Real.sqrt Real.pi / (2 * Real.sqrt 6 * (1 + T) ^ 2) := by
    dsimp only [c]
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 24),
      show (24 : ℝ) = 2 ^ 2 * 6 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
      show (1 + T) ^ 4 = ((1 + T) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
  rw [Real.sqrt_mul ha.le c, hsqrt_c]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h1T : 1 + T ≠ 0 := by linarith
  exact (show 2 * Real.pi * Real.sqrt Real.pi /
      (Real.sqrt a * (Real.sqrt Real.pi / (2 * Real.sqrt 6 * (1 + T) ^ 2))) * (T ^ 2 / 2) =
      2 * Real.sqrt 6 * Real.pi * (T ^ 2 * (1 + T) ^ 2) / Real.sqrt a by
        field_simp [hpi, hsa, hs6, h1T]).le

private theorem integral_exp_ds4_le_local
    {H : ℝ} (hH : 0 < H) {p x : Event4} (hx : x.1 < 0)
    (hpx : p ∈ chronologicalPast x) {a : ℝ} (ha : 0 < a) :
    let T := (x.1 - p.1) / (-x.1)
    H ^ 2 * Real.sqrt a * (∫ y in openInterval p x,
        Real.exp (-(a * deSitter4DiamondVolume H y x)) ∂deSitter4Measure H) ≤
      2 * Real.sqrt 6 * Real.pi * (T ^ 2 * (1 + T) ^ 2) := by
  dsimp only
  rw [← le_div_iff₀' (by positivity : 0 < H ^ 2 * Real.sqrt a)]
  let lam : ℝ := -x.1
  have hlam : 0 < lam := neg_pos.mpr hx
  let T : ℝ := (x.1 - p.1) / lam
  let dvec : Space3 := lam⁻¹ • (p.2 - x.2)
  have hT : 0 < T := by
    have h1 : ‖x.2 - p.2‖ < x.1 - p.1 := hpx
    exact div_pos (by linarith [norm_nonneg (x.2 - p.2)]) hlam
  let st : Event4 → Event4 := fun z => (lam * z.1, x.2 + lam • z.2)
  have hst_img : st '' openInterval (-1 - T, dvec) (-1, 0) = openInterval p x := by
    ext w
    constructor
    · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
      have hp1 : p.1 = lam * (-1 - T) := by dsimp only [T, lam]; field_simp [hx.ne]; ring
      have hx1 : x.1 = lam * (-1 : ℝ) := by dsimp only [lam]; ring
      refine ⟨?_, ?_⟩
      · change ‖x.2 + lam • z.2 - p.2‖ < lam * z.1 - p.1
        have hs : x.2 + lam • z.2 - p.2 = lam • (z.2 - dvec) := by
          dsimp only [dvec]
          rw [smul_sub, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]; abel
        rw [hs, norm_smul, Real.norm_of_nonneg hlam.le, hp1, ← mul_sub]
        exact mul_lt_mul_of_pos_left h1 hlam
      · change ‖x.2 - (x.2 + lam • z.2)‖ < x.1 - lam * z.1
        have hs : x.2 - (x.2 + lam • z.2) = lam • ((0 : Space3) - z.2) := by
          rw [sub_add_eq_sub_sub, sub_self, zero_sub, zero_sub, smul_neg]
        rw [hs, norm_smul, Real.norm_of_nonneg hlam.le, hx1, ← mul_sub]
        exact mul_lt_mul_of_pos_left h2 hlam
    · intro ⟨h1, h2⟩
      refine ⟨(lam⁻¹ * w.1, lam⁻¹ • (w.2 - x.2)), ⟨?_, ?_⟩, ?_⟩
      · change ‖lam⁻¹ • (w.2 - x.2) - dvec‖ < lam⁻¹ * w.1 - (-1 - T)
        have hs : lam⁻¹ • (w.2 - x.2) - dvec = lam⁻¹ • (w.2 - p.2) := by
          dsimp only [dvec]; rw [← smul_sub]; congr 1; abel
        rw [hs, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le)]
        have ht : lam⁻¹ * w.1 - (-1 - T) = lam⁻¹ * (w.1 - p.1) := by
          dsimp only [T, lam]; field_simp [hx.ne]; ring
        rw [ht]
        exact mul_lt_mul_of_pos_left h1 (inv_pos.mpr hlam)
      · change ‖(0 : Space3) - lam⁻¹ • (w.2 - x.2)‖ < (-1 : ℝ) - lam⁻¹ * w.1
        have hs : (0 : Space3) - lam⁻¹ • (w.2 - x.2) = lam⁻¹ • (x.2 - w.2) := by
          rw [zero_sub, ← smul_neg, neg_sub]
        rw [hs, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le)]
        have ht : (-1 : ℝ) - lam⁻¹ * w.1 = lam⁻¹ * (x.1 - w.1) := by
          dsimp only [lam]; field_simp [hx.ne]; ring
        rw [ht]
        exact mul_lt_mul_of_pos_left h2 (inv_pos.mpr hlam)
      · refine Prod.ext (mul_inv_cancel_left₀ hlam.ne' w.1) ?_
        change x.2 + lam • (lam⁻¹ • (w.2 - x.2)) = w.2
        rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul, add_sub_cancel]
  have hvol_scale : ∀ z : Event4,
      deSitter4DiamondVolume H (st z) x = (H ^ 4)⁻¹ * deSitter4DiamondVolume 1 z (-1, 0) := by
    intro z
    unfold deSitter4DiamondVolume
    have hsig : ((x.1 - (st z).1) ^ 2 - ‖x.2 - (st z).2‖ ^ 2) / (4 * (st z).1 * x.1) =
        (((-1 : ℝ) - z.1) ^ 2 - ‖(0 : Space3) - z.2‖ ^ 2) / (4 * z.1 * (-1 : ℝ)) := by
      have hx1 : x.1 = lam * (-1 : ℝ) := by dsimp only [lam]; ring
      have hsub2 : x.2 - (st z).2 = lam • ((0 : Space3) - z.2) := by
        dsimp only [st]; rw [sub_add_eq_sub_sub, sub_self, zero_sub, zero_sub, smul_neg]
      rw [hsub2, norm_smul, Real.norm_of_nonneg hlam.le, mul_pow]
      dsimp only [st]
      rw [hx1, ← mul_sub, mul_pow]
      by_cases hz1 : z.1 = 0
      · simp [hz1]
      · field_simp [hlam.ne', hz1]
    rw [hsig]; simp only [one_pow, mul_one]; field_simp [hH.ne']
  have hS0 := (isOpen_openInterval (-1 - T, dvec) (-1, 0)).measurableSet
  have hS1 := (isOpen_openInterval p x).measurableSet
  have hst_inj : Function.Injective st := fun u v huv =>
    Prod.ext (mul_left_cancel₀ hlam.ne' (congrArg Prod.fst huv))
      (smul_right_injective Space3 hlam.ne' (add_left_cancel (congrArg Prod.snd huv)))
  have hst_deriv : ∀ z : Event4,
      HasFDerivAt st (lam • ContinuousLinearMap.id ℝ Event4) z := fun z => by
    have hfun : st = fun w : Event4 => (0, x.2) + lam • w := by funext w; ext <;> simp [st]
    rw [hfun]; exact ((hasFDerivAt_id z).const_smul lam).const_add (0, x.2)
  have hst_det : LinearMap.det (lam • ContinuousLinearMap.id ℝ Event4).toLinearMap = lam ^ 4 := by
    change LinearMap.det (lam • (LinearMap.id : Event4 →ₗ[ℝ] Event4)) = lam ^ 4
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
    have hdim : Module.finrank ℝ Event4 = 4 := by
      rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
    rw [hdim]
  have hmeas_eq :
      (∫ y in openInterval p x,
        Real.exp (-(a * deSitter4DiamondVolume H y x)) ∂deSitter4Measure H) =
      (H ^ 4)⁻¹ * ∫ z in openInterval (-1 - T, dvec) (-1, 0),
        Real.exp (-((a / H ^ 4) * deSitter4DiamondVolume 1 z (-1, 0))) ∂deSitter4Measure 1 := by
    rw [deSitter4Measure, deSitter4Measure, restrict_withDensity hS1, restrict_withDensity hS0,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have := volume_event_isAddHaar
    rw [← hst_img, integral_image_eq_integral_abs_det_fderiv_smul volume hS0
      (fun z _ => (hst_deriv z).hasFDerivWithinAt) hst_inj.injOn, ← integral_const_mul]
    refine setIntegral_congr_fun hS0 fun z hz => ?_
    have hz1 : z.1 ≠ 0 := by
      have h2 : ‖(0 : Space3) - z.2‖ < (-1 : ℝ) - z.1 := hz.2
      linarith [norm_nonneg ((0 : Space3) - z.2)]
    rw [ContinuousLinearMap.det, hst_det, abs_of_pos (pow_pos hlam 4),
      ENNReal.toReal_ofReal (inv_nonneg.mpr (by positivity)),
      ENNReal.toReal_ofReal (inv_nonneg.mpr (by positivity)),
      smul_eq_mul, smul_eq_mul, smul_eq_mul, hvol_scale z]
    have harg : a * ((H ^ 4)⁻¹ * deSitter4DiamondVolume 1 z (-1, 0)) =
        (a / H ^ 4) * deSitter4DiamondVolume 1 z (-1, 0) := by ring
    rw [harg]
    dsimp only [st]
    have hfac : lam ^ 4 * ((H * (lam * z.1)) ^ 4)⁻¹ = (H ^ 4)⁻¹ * ((1 * z.1) ^ 4)⁻¹ := by
      field_simp [hH.ne', hlam.ne', hz1]
    calc
      lam ^ 4 * (((H * (lam * z.1)) ^ 4)⁻¹ *
          Real.exp (-((a / H ^ 4) * deSitter4DiamondVolume 1 z (-1, 0))))
          = (lam ^ 4 * ((H * (lam * z.1)) ^ 4)⁻¹) *
            Real.exp (-((a / H ^ 4) * deSitter4DiamondVolume 1 z (-1, 0))) := by ring
      _ = (H ^ 4)⁻¹ * (((1 * z.1) ^ 4)⁻¹ *
            Real.exp (-((a / H ^ 4) * deSitter4DiamondVolume 1 z (-1, 0)))) := by
            rw [hfac]; ring
  rw [hmeas_eq]
  have hunit := (le_div_iff₀' (Real.sqrt_pos.mpr (div_pos ha (pow_pos hH 4)))).mpr
    (integral_exp_ds4_unit_le_local (dvec := dvec) hT (div_pos ha (pow_pos hH 4)))
  refine (mul_le_mul_of_nonneg_left hunit (inv_nonneg.mpr (pow_nonneg hH.le 4))).trans (le_of_eq ?_)
  have hsqH : Real.sqrt (a / H ^ 4) = Real.sqrt a / H ^ 2 := by
    rw [Real.sqrt_div ha.le, show H ^ 4 = (H ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg H)]
  rw [hsqH]
  have hsa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  field_simp [hH.ne', hsa]
  ring

private theorem natCountIn4_cast_eq_local (A : Set Event4) (s : ℕ × (ℕ → Event4)) :
    (natCountIn4 A s : ℝ) = countIn A s := by
  classical
  rw [countIn_eq_card]
  unfold natCountIn4
  congr 1

private theorem natCountIn4_eq_floor_local (A : Set Event4) (s : ℕ × (ℕ → Event4)) :
    natCountIn4 A s = Nat.floor (countIn A s) := by
  rw [← natCountIn4_cast_eq_local, Nat.floor_natCast]

private theorem natCountIn4_union_disjoint_local (B₁ B₂ : Set Event4) (hdisj : Disjoint B₁ B₂)
    (s : ℕ × (ℕ → Event4)) :
    natCountIn4 (B₁ ∪ B₂) s = natCountIn4 B₁ s + natCountIn4 B₂ s := by
  have hcast : (natCountIn4 (B₁ ∪ B₂) s : ℝ) =
      ((natCountIn4 B₁ s + natCountIn4 B₂ s : ℕ) : ℝ) := by
    rw [Nat.cast_add, natCountIn4_cast_eq_local, natCountIn4_cast_eq_local,
      natCountIn4_cast_eq_local, countIn, countIn, countIn, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : s.2 i ∈ B₁
    · have h2 : s.2 i ∉ B₂ := Set.disjoint_left.mp hdisj h1
      simp [Set.mem_union, h1, h2]
    · by_cases h2 : s.2 i ∈ B₂ <;> simp [Set.mem_union, h1, h2]
  exact_mod_cast hcast

private theorem measurable_natFloor_local : Measurable (Nat.floor : ℝ → ℕ) := by
  refine measurable_to_countable' fun n => ?_
  rcases n with _ | k
  · have hpre : (Nat.floor : ℝ → ℕ) ⁻¹' {0} = Set.Iio (1 : ℝ) := by
      ext t; simp
    rw [hpre]; exact measurableSet_Iio
  · have hpre : (Nat.floor : ℝ → ℕ) ⁻¹' {k + 1} =
        Set.Ico ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ) := by
      ext t
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico]
      constructor
      · intro h
        have ht0 : 0 ≤ t := by
          by_contra hlt
          have := Nat.floor_of_nonpos (le_of_not_ge hlt)
          omega
        have hle := Nat.floor_le ht0
        have hlt := Nat.lt_floor_add_one t
        rw [h] at hle hlt
        refine ⟨hle, ?_⟩
        push_cast at hlt ⊢; linarith
      · rintro ⟨h1, h2⟩
        have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg _) h1
        rw [Nat.floor_eq_iff ht0]
        refine ⟨h1, ?_⟩
        push_cast at h2 ⊢; linarith
    rw [hpre]; exact measurableSet_Ico

private theorem measurable_natCountIn4_openInterval_comp_local {α : Type*} [MeasurableSpace α]
    (x : Event4) (n : ℕ) {f : α → Event4} (hf : Measurable f)
    {g : α → ℕ → Event4} (hg : Measurable g) :
    Measurable fun a : α => natCountIn4 (openInterval (f a) x) (n, g a) := by
  have hcast : (fun a : α => natCountIn4 (openInterval (f a) x) (n, g a)) =
      fun a => Nat.floor (∑ j ∈ Finset.range n,
        {p : Event4 × Event4 | p.2 ∈ openInterval p.1 x}.indicator
          (fun _ => (1 : ℝ)) (f a, g a j)) := by
    funext a; rw [natCountIn4_eq_floor_local]; rfl
  rw [hcast]
  refine measurable_natFloor_local.comp (Finset.measurable_sum (Finset.range n) fun j _ => ?_)
  exact (measurable_const.indicator (measurableSet_openInterval_pair x)).comp
    (hf.prodMk ((measurable_pi_apply j).comp hg))

private theorem measurable_wSum4 (x : Event4) (w : ℕ → ℝ) {g : Event4 → ℝ} (hg : Measurable g) :
    Measurable (fun s : ℕ × (ℕ → Event4) =>
      ∑ i ∈ Finset.range s.1, g (s.2 i) * w (natCountIn4 (openInterval (s.2 i) x) s)) :=
  measurable_from_prod_countable_right fun n =>
    Finset.measurable_sum (Finset.range n) fun i _ =>
      (hg.comp (measurable_pi_apply i)).mul
        ((measurable_of_countable w).comp
          (measurable_natCountIn4_openInterval_comp_local x n (measurable_pi_apply i)
            measurable_id))

private theorem measurable_offSum4 (x : Event4) (w : ℕ → ℝ) {g : Event4 → ℝ} (hg : Measurable g) :
    Measurable (fun s : ℕ × (ℕ → Event4) =>
      ∑ ij ∈ (Finset.range s.1).offDiag,
        (g (s.2 ij.1) * w (natCountIn4 (openInterval (s.2 ij.1) x) s)) *
        (g (s.2 ij.2) * w (natCountIn4 (openInterval (s.2 ij.2) x) s))) :=
  measurable_from_prod_countable_right fun n =>
    Finset.measurable_sum (Finset.range n).offDiag fun ij _ =>
      ((hg.comp (measurable_pi_apply ij.1)).mul
        ((measurable_of_countable w).comp
          (measurable_natCountIn4_openInterval_comp_local x n (measurable_pi_apply ij.1)
            measurable_id))).mul
      ((hg.comp (measurable_pi_apply ij.2)).mul
        ((measurable_of_countable w).comp
          (measurable_natCountIn4_openInterval_comp_local x n (measurable_pi_apply ij.2)
            measurable_id)))

private theorem wSum4_sq_eq (x : Event4) (w : ℕ → ℝ) (g : Event4 → ℝ) (s : ℕ × (ℕ → Event4)) :
    (∑ i ∈ Finset.range s.1, g (s.2 i) * w (natCountIn4 (openInterval (s.2 i) x) s)) ^ 2 =
      (∑ i ∈ Finset.range s.1,
        (g (s.2 i)) ^ 2 * (w (natCountIn4 (openInterval (s.2 i) x) s)) ^ 2) +
      ∑ ij ∈ (Finset.range s.1).offDiag,
        (g (s.2 ij.1) * w (natCountIn4 (openInterval (s.2 ij.1) x) s)) *
        (g (s.2 ij.2) * w (natCountIn4 (openInterval (s.2 ij.2) x) s)) := by
  rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
  have hpart : (Finset.range s.1 ×ˢ Finset.range s.1) =
      (Finset.range s.1).diag ∪ (Finset.range s.1).offDiag :=
    (Finset.diag_union_offDiag (Finset.range s.1)).symm
  rw [hpart, Finset.sum_union (Finset.disjoint_diag_offDiag _)]
  congr 1
  rw [Finset.sum_diag]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem integrable_poisson_sq_local (r : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ) ^ 2) (poissonMeasure r) := by
  have hs := PoissonCount.hasSum_secondMoment r
  have hnorm : HasSum (fun n : ℕ => ‖(n : ℝ) ^ 2‖ * (poissonMeasure r).real {n})
      ((r : ℝ) ^ 2 + (r : ℝ)) :=
    hs.congr_fun fun n => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), poissonMeasure_real_singleton]; ring
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  have hsum_enn : (∫⁻ n : ℕ, ENNReal.ofReal ((n : ℝ) ^ 2) ∂poissonMeasure r) =
      ∑' n : ℕ, ENNReal.ofReal (‖(n : ℝ) ^ 2‖ * (poissonMeasure r).real {n}) := by
    rw [lintegral_countable']
    refine tsum_congr fun n => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ENNReal.ofReal_mul (sq_nonneg _),
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hsum_enn, ← ENNReal.ofReal_tsum_of_nonneg
    (fun _ => mul_nonneg (norm_nonneg _) measureReal_nonneg) hnorm.summable]
  exact ENNReal.ofReal_lt_top

private theorem ae_forall_mem_restrict_local {μ : Measure Event4} {D : Set Event4}
    (hD : MeasurableSet D) [IsFiniteMeasure (μ.restrict D)] [NeZero (μ.restrict D)] (ρ : ℝ≥0) :
    ∀ᵐ s ∂finiteVolumeLaw ρ (μ.restrict D), ∀ i : ℕ, s.2 i ∈ D := by
  let μD : Measure Event4 := μ.restrict D
  let m : ENNReal := μD Set.univ
  let P : Measure Event4 := m⁻¹ • μD
  have hPprob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel
      (fun h => NeZero.ne μD (Measure.measure_univ_eq_zero.mp h)) (measure_ne_top _ _)
  have hPc : P Dᶜ = 0 := by
    simp only [P, μD, smul_apply, smul_eq_mul, Measure.restrict_apply hD.compl,
      compl_inter_self, measure_empty, mul_zero]
  have hpi : ∀ i : ℕ, ∀ᵐ seq ∂placementLaw P, seq i ∈ D := fun i => by
    have hmap : (placementLaw P).map (fun seq : ℕ → Event4 => seq i) = P :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ => P) i).map_eq
    rw [ae_iff]
    have hpre : {seq : ℕ → Event4 | ¬ seq i ∈ D} = (fun seq : ℕ → Event4 => seq i) ⁻¹' Dᶜ := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply i) hD.compl, hmap, hPc]
  have hall : ∀ᵐ seq ∂placementLaw P, ∀ i : ℕ, seq i ∈ D := ae_all_iff.mpr hpi
  have hsnd : Measure.map Prod.snd (finiteVolumeLaw ρ μD) = placementLaw P := by
    unfold finiteVolumeLaw spatialLaw
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hmeas : MeasurableSet {seq : ℕ → Event4 | ∀ i : ℕ, seq i ∈ D} := by
    have : {seq : ℕ → Event4 | ∀ i : ℕ, seq i ∈ D} =
        ⋂ i : ℕ, (fun seq : ℕ → Event4 => seq i) ⁻¹' D := by ext seq; simp
    rw [this]
    exact MeasurableSet.iInter fun i => hD.preimage (measurable_pi_apply i)
  rw [ae_iff] at hall ⊢
  change (finiteVolumeLaw ρ μD) (Prod.snd ⁻¹' {seq : ℕ → Event4 | ∀ i : ℕ, seq i ∈ D}ᶜ) = 0
  rw [← Measure.map_apply measurable_snd hmeas.compl, hsnd]
  exact hall

private theorem openInterval_subset_of_mem_local {p x y : Event4} (hy : y ∈ openInterval p x) :
    openInterval y x ⊆ openInterval p x := fun z hz => by
  have h1 : ‖z.2 - p.2‖ ≤ ‖z.2 - y.2‖ + ‖y.2 - p.2‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (z.2 - y.2) (y.2 - p.2)
  exact ⟨by linarith [hy.1, hz.1], hz.2⟩

private theorem memLp_wSum4 (r : ℝ≥0) (P : Measure Event4) [IsProbabilityMeasure P]
    (x : Event4) (w : ℕ → ℝ) (W : ℝ) (hw : ∀ n, |w n| ≤ W)
    {g : Event4 → ℝ} (hg : Measurable g) (M : ℝ) (hM : ∀ y, |g y| ≤ M) :
    MemLp (fun s : ℕ × (ℕ → Event4) =>
      ∑ i ∈ Finset.range s.1, g (s.2 i) * w (natCountIn4 (openInterval (s.2 i) x) s))
      2 (spatialLaw r P) := by
  let wSum4 : ℕ × (ℕ → Event4) → ℝ := fun s =>
    ∑ i ∈ Finset.range s.1, g (s.2 i) * w (natCountIn4 (openInterval (s.2 i) x) s)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (0, 0))
  rw [memLp_two_iff_integrable_sq (measurable_wSum4 x w hg).aestronglyMeasurable]
  have hdom : Integrable (fun s : ℕ × (ℕ → Event4) => (W * M) ^ 2 * (s.1 : ℝ) ^ 2)
      (spatialLaw r P) :=
    ((integrable_poisson_sq_local r).const_mul ((W * M) ^ 2)).comp_fst (placementLaw P)
  refine hdom.mono' ((measurable_wSum4 x w hg).pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have habs : |wSum4 s| ≤ W * M * (s.1 : ℝ) := by
    dsimp only [wSum4]
    calc
      |∑ i ∈ Finset.range s.1, g (s.2 i) * w (natCountIn4 (openInterval (s.2 i) x) s)|
          ≤ ∑ i ∈ Finset.range s.1, |g (s.2 i) * w (natCountIn4 (openInterval (s.2 i) x) s)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range s.1, (W * M) :=
            Finset.sum_le_sum fun i _ => by
              rw [abs_mul, mul_comm W M]
              exact mul_le_mul (hM _) (hw _) (abs_nonneg _) hM0
      _ = W * M * (s.1 : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  have hsq := sq_le_sq' (by linarith [abs_nonneg (wSum4 s)]) habs
  rw [sq_abs] at hsq
  calc
    (wSum4 s) ^ 2 ≤ (W * M * (s.1 : ℝ)) ^ 2 := hsq
    _ = (W * M) ^ 2 * (s.1 : ℝ) ^ 2 := by ring

private theorem smearedTipSum4_ae_eq_wSum4
    {H : ℝ} (hH : 0 < H) {p x : Event4} (hx : x.1 < 0)
    (hpx : p ∈ chronologicalPast x) (ρ : ℝ≥0) (ε : ℝ) (φ : Event4 → ℝ) :
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hx
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
      neZero_deSitter4Measure_openInterval hH hx hpx
    smearedTipSum4 ε φ x =ᵐ[
      finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))]
      fun s : ℕ × (ℕ → Event4) =>
        ∑ i ∈ Finset.range s.1,
          (openInterval p x).indicator φ (s.2 i) *
            bd4SmearWeight ε (natCountIn4 (openInterval (s.2 i) x) s) := by
  let : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
    isFiniteMeasure_deSitter4Measure_openInterval hH hx
  let : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
    neZero_deSitter4Measure_openInterval hH hx hpx
  filter_upwards [ae_forall_mem_restrict_local (μ := deSitter4Measure H)
    (isOpen_openInterval p x).measurableSet ρ] with s hs
  unfold smearedTipSum4
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsi : s.2 i ∈ openInterval p x := hs i
  have hsi2 : s.2 i ∈ chronologicalPast x := hsi.2
  simp only [Set.indicator_of_mem hsi, Set.indicator_of_mem hsi2]

private theorem integral_natCountIn4_eq_poisson_local (r : ℝ≥0) (P : Measure Event4)
    [IsProbabilityMeasure P] (B : Set Event4) (hB : MeasurableSet B) (w : ℕ → ℝ) :
    (∫ s, w (natCountIn4 B s) ∂spatialLaw r P) =
      ∫ n : ℕ, w n ∂poissonMeasure (r * (P B).toNNReal) := by
  let F : ℝ → ℝ := fun t => w (Nat.floor t)
  have hF : Measurable F := (measurable_of_countable w).comp measurable_natFloor_local
  have h1 : (∫ s, w (natCountIn4 B s) ∂spatialLaw r P) = ∫ s, F (countIn B s) ∂spatialLaw r P :=
    integral_congr_ae (Filter.Eventually.of_forall fun s => by
      simp [F, natCountIn4_eq_floor_local])
  rw [h1, ← integral_map (countIn_measurable B hB).aemeasurable hF.aestronglyMeasurable,
    countIn_law r P B hB,
    integral_map (measurable_of_countable _).aemeasurable hF.aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun n => by simp [F])

private theorem expected_wSum4 (r : ℝ≥0) (P : Measure Event4) [IsProbabilityMeasure P]
    (x : Event4) (w : ℕ → ℝ) (W : ℝ) (hw : ∀ n, |w n| ≤ W)
    {g : Event4 → ℝ} (hg : Measurable g) (M : ℝ) (hM : ∀ y, |g y| ≤ M) :
    (∫ s, (∑ i ∈ Finset.range s.1, g (s.2 i) * w (natCountIn4 (openInterval (s.2 i) x) s))
      ∂spatialLaw r P) =
      (r : ℝ) * ∫ y : Event4,
        g y * (∫ n : ℕ, w n ∂poissonMeasure (r * (P (openInterval y x)).toNNReal)) ∂P := by
  let wSum4 : ℕ × (ℕ → Event4) → ℝ := fun s =>
    ∑ i ∈ Finset.range s.1, g (s.2 i) * w (natCountIn4 (openInterval (s.2 i) x) s)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (0, 0))
  have hWM : ∀ (n : ℕ) (y : Event4), ‖g y * w n‖ ≤ W * M := fun n y => by
    rw [Real.norm_eq_abs, abs_mul, mul_comm W M]
    exact mul_le_mul (hM y) (hw n) (abs_nonneg _) hM0
  have hS_int : Integrable wSum4 (spatialLaw r P) :=
    (memLp_wSum4 r P x w W hw hg M hM).integrable one_le_two
  let term : ℕ × (Event4 × (ℕ → Event4)) → ℝ := fun q =>
    g q.2.1 * w (natCountIn4 (openInterval q.2.1 x) (q.1, q.2.2))
  have hterm_meas : Measurable term := measurable_from_prod_countable_right fun n =>
    (hg.comp measurable_fst).mul ((measurable_of_countable w).comp
      (measurable_natCountIn4_openInterval_comp_local x n measurable_fst measurable_snd))
  have hterm_int : Integrable term ((poissonMeasure r).prod (P.prod (placementLaw P))) :=
    Integrable.of_bound hterm_meas.aestronglyMeasurable (W * M)
      (Filter.Eventually.of_forall fun _ => hWM _ _)
  let J : ℕ → ℝ := fun m =>
    ∫ q : Event4 × (ℕ → Event4), term (m, q) ∂(P.prod (placementLaw P))
  let T : ℕ → ℝ := fun n => ∫ seq, wSum4 (n, seq) ∂placementLaw P
  have hJ : Integrable J (poissonMeasure r) := hterm_int.integral_prod_left
  have hT : Integrable T (poissonMeasure r) := hS_int.integral_prod_left
  have hT0 : T 0 = 0 := by simp [T, wSum4]
  have hTs : ∀ m : ℕ, T (m + 1) = ((m + 1 : ℕ) : ℝ) * J m := by
    intro m
    have hmi : ∀ i : ℕ, Measurable fun seq : ℕ → Event4 =>
        g (seq i) * w (natCountIn4 (openInterval (seq i) x) (m + 1, seq)) := fun i =>
      (hg.comp (measurable_pi_apply i)).mul ((measurable_of_countable w).comp
        (measurable_natCountIn4_openInterval_comp_local x (m + 1)
          (measurable_pi_apply i) measurable_id))
    have hinti : ∀ i : ℕ, Integrable (fun seq : ℕ → Event4 =>
        g (seq i) * w (natCountIn4 (openInterval (seq i) x) (m + 1, seq))) (placementLaw P) :=
      fun i => Integrable.of_bound (hmi i).aestronglyMeasurable (W * M)
        (Filter.Eventually.of_forall fun _ => hWM _ _)
    dsimp only [T, wSum4]
    rw [integral_finsetSum _ fun i _ => hinti i]
    have hsingle : ∀ i ∈ Finset.range (m + 1),
        (∫ seq, g (seq i) * w (natCountIn4 (openInterval (seq i) x) (m + 1, seq))
          ∂placementLaw P) = J m := by
      intro i hi
      have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      conv_lhs => rw [← map_insertPoint P i]
      rw [integral_map (measurable_insertPoint i).aemeasurable (hmi i).aestronglyMeasurable]
      refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
      have hcnt : natCountIn4 (openInterval q.1 x) (m + 1, insertPoint i q) =
          natCountIn4 (openInterval q.1 x) (m, q.2) := by
        have h := sum_insertPoint ((openInterval q.1 x).indicator fun _ => (1 : ℝ)) hi' q
        rw [Set.indicator_of_notMem (notMem_openInterval_self x q.1), zero_add] at h
        have h' : (natCountIn4 (openInterval q.1 x) (m + 1, insertPoint i q) : ℝ) =
            (natCountIn4 (openInterval q.1 x) (m, q.2) : ℝ) := by
          simpa [natCountIn4_cast_eq_local, countIn] using h
        exact_mod_cast h'
      simp only [insertPoint_self, hcnt, term]
    rw [Finset.sum_congr rfl hsingle, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have sJ := (hasSum_integral_poissonMeasure hJ).mul_left (r : ℝ)
  have sT := hasSum_integral_poissonMeasure hT
  have hshift : HasSum (fun m : ℕ => (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 1) /
      ((m + 1).factorial : ℝ)) • T (m + 1)) ((r : ℝ) * ∫ n, J n ∂poissonMeasure r) := by
    have hfun : (fun m : ℕ => (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 1) /
        ((m + 1).factorial : ℝ)) • T (m + 1)) = fun m : ℕ => (r : ℝ) *
          ((Real.exp (-(r : ℝ)) * (r : ℝ) ^ m / (m.factorial : ℝ)) • J m) := by
      funext m
      have h := PoissonCount.weighted_mass_succ r m
      simp only [smul_eq_mul, hTs]; rw [← mul_assoc, h, mul_assoc]
    rw [hfun]; exact sJ
  have hshift' := (hasSum_nat_add_iff (f := fun n : ℕ =>
    (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) • T n) 1).mp hshift
  rw [Finset.sum_range_one, hT0, smul_zero, add_zero] at hshift'
  have hTJ : ∫ n, T n ∂poissonMeasure r = (r : ℝ) * ∫ n, J n ∂poissonMeasure r :=
    sT.unique hshift'
  have hleft : ∫ s, wSum4 s ∂spatialLaw r P = ∫ n, T n ∂poissonMeasure r :=
    integral_prod _ hS_int
  rw [hleft, hTJ]
  congr 1
  have hJy : ∫ n, J n ∂poissonMeasure r =
      ∫ y : Event4, (∫ n, (∫ seq, term (n, (y, seq)) ∂placementLaw P) ∂poissonMeasure r) ∂P := by
    have h1 : ∀ n, J n = ∫ y : Event4, (∫ seq, term (n, (y, seq)) ∂placementLaw P) ∂P := fun n =>
      integral_prod _ (Integrable.of_bound
        ((hterm_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) (W * M)
        (Filter.Eventually.of_forall fun _ => hWM _ _))
    simp only [h1]
    refine integral_integral_swap (f := fun (n : ℕ) (y : Event4) =>
      ∫ seq, term (n, (y, seq)) ∂placementLaw P) ?_
    have h2 : StronglyMeasurable fun q : (ℕ × Event4) × (ℕ → Event4) =>
        term (q.1.1, (q.1.2, q.2)) :=
      (hterm_meas.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).stronglyMeasurable
    refine Integrable.of_bound
      ((h2.integral_prod_right' (ν := placementLaw P)).aestronglyMeasurable) (W * M)
      (Filter.Eventually.of_forall fun _ =>
        (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun _ =>
          hWM _ _)).trans (le_of_eq (by rw [probReal_univ, mul_one])))
  rw [hJy]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  have hpm : Measurable fun s : ℕ × (ℕ → Event4) => term (s.1, (y, s.2)) :=
    hterm_meas.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hpint : Integrable (fun s : ℕ × (ℕ → Event4) => term (s.1, (y, s.2)))
      ((poissonMeasure r).prod (placementLaw P)) :=
    Integrable.of_bound hpm.aestronglyMeasurable (W * M)
      (Filter.Eventually.of_forall fun _ => hWM _ _)
  rw [← integral_prod _ hpint]
  change (∫ s, g y * w (natCountIn4 (openInterval y x) s) ∂spatialLaw r P) = _
  rw [integral_const_mul,
    integral_natCountIn4_eq_poisson_local r P (openInterval y x)
      (isOpen_openInterval y x).measurableSet w]

private theorem integral_fin3_poisson_map_local (r₀ r₁ r₂ : ℝ≥0)
    (f : ℕ → ℕ → ℕ → ℝ) (C : ℝ) (hf : ∀ a b c, |f a b c| ≤ C) :
    (∫ v : Fin 3 → ℝ, f (Nat.floor (v 0)) (Nat.floor (v 1)) (Nat.floor (v 2))
        ∂Measure.pi (fun i : Fin 3 =>
          (poissonMeasure (![r₀, r₁, r₂] i)).map (fun n : ℕ => (n : ℝ)))) =
      ∫ a : ℕ, (∫ b : ℕ, (∫ c : ℕ, f a b c ∂poissonMeasure r₂)
        ∂poissonMeasure r₁) ∂poissonMeasure r₀ := by
  let g : (Fin 3 → ℕ) → (Fin 3 → ℝ) := fun v i => (v i : ℝ)
  have hg_meas : Measurable g := Measurable.of_eval fun i =>
    (measurable_of_countable _).comp (measurable_pi_apply i)
  have hmap_pi : (Measure.pi (fun i : Fin 3 => poissonMeasure (![r₀, r₁, r₂] i))).map g =
      Measure.pi (fun i : Fin 3 =>
        (poissonMeasure (![r₀, r₁, r₂] i)).map (fun n : ℕ => (n : ℝ))) := by
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply hg_meas (MeasurableSet.univ_pi hs)]
    have hpre : g ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun i => (fun n : ℕ => (n : ℝ)) ⁻¹' s i) := by
      ext v; simp [g, Set.mem_pi]
    rw [hpre, Measure.pi_pi]
    exact Finset.prod_congr rfl fun i _ =>
      (Measure.map_apply (measurable_of_countable _) (hs i)).symm
  let F : (Fin 3 → ℝ) → ℝ := fun v => f (Nat.floor (v 0)) (Nat.floor (v 1)) (Nat.floor (v 2))
  have hF_meas : Measurable F := by
    let h0 : Measurable fun v : Fin 3 → ℝ =>
        (Nat.floor (v 0), Nat.floor (v 1), Nat.floor (v 2)) :=
      (measurable_natFloor_local.comp (measurable_pi_apply 0)).prodMk
        ((measurable_natFloor_local.comp (measurable_pi_apply 1)).prodMk
          (measurable_natFloor_local.comp (measurable_pi_apply 2)))
    exact (measurable_of_countable (fun t : ℕ × ℕ × ℕ => f t.1 t.2.1 t.2.2)).comp h0
  change ∫ v, F v ∂_ = _
  rw [← hmap_pi, integral_map hg_meas.aemeasurable hF_meas.aestronglyMeasurable]
  have hcomp : ∀ v : Fin 3 → ℕ, F (g v) = f (v 0) (v 1) (v 2) := fun v => by simp [F, g]
  simp_rw [hcomp]
  have he1 := measurePreserving_piFinSuccAbove
    (fun i : Fin 3 => poissonMeasure (![r₀, r₁, r₂] i)) 0
  have he2 := measurePreserving_piFinSuccAbove
    (fun i : Fin 2 => poissonMeasure (![r₁, r₂] i)) 0
  have he3 : MeasurePreserving (fun v : Fin 1 → ℕ => v 0)
      (Measure.pi fun _ : Fin 1 => poissonMeasure r₂) (poissonMeasure r₂) :=
    measurePreserving_eval (fun _ : Fin 1 => poissonMeasure r₂) 0
  have h2_eq : (fun i : Fin 2 => poissonMeasure (![r₀, r₁, r₂] ((0 : Fin 3).succAbove i))) =
      fun i : Fin 2 => poissonMeasure (![r₁, r₂] i) := by funext i; fin_cases i <;> rfl
  have h3_eq : (fun i : Fin 1 => poissonMeasure (![r₁, r₂] ((0 : Fin 2).succAbove i))) =
      fun _ : Fin 1 => poissonMeasure r₂ := by funext i; fin_cases i; rfl
  have he1' : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℕ) 0)
      (Measure.pi fun i : Fin 3 => poissonMeasure (![r₀, r₁, r₂] i))
      ((poissonMeasure r₀).prod (Measure.pi fun i : Fin 2 => poissonMeasure (![r₁, r₂] i))) := by
    simpa only [h2_eq, Matrix.cons_val_zero] using he1
  have he2' : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℕ) 0)
      (Measure.pi fun i : Fin 2 => poissonMeasure (![r₁, r₂] i))
      ((poissonMeasure r₁).prod (Measure.pi fun _ : Fin 1 => poissonMeasure r₂)) := by
    simpa only [h3_eq, Matrix.cons_val_zero] using he2
  have hmp123 : MeasurePreserving
      (fun v : Fin 3 → ℕ => (v 0, (v 1, v 2)))
      (Measure.pi fun i : Fin 3 => poissonMeasure (![r₀, r₁, r₂] i))
      ((poissonMeasure r₀).prod ((poissonMeasure r₁).prod (poissonMeasure r₂))) :=
    ((MeasurePreserving.id (poissonMeasure r₀)).prod
      (((MeasurePreserving.id (poissonMeasure r₁)).prod he3).comp he2')).comp he1'
  let f3 : ℕ × (ℕ × ℕ) → ℝ := fun t => f t.1 t.2.1 t.2.2
  have hf3_int : Integrable f3
      ((poissonMeasure r₀).prod ((poissonMeasure r₁).prod (poissonMeasure r₂))) :=
    Integrable.of_bound (measurable_of_countable f3).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hf t.1 t.2.1 t.2.2)
  have hmap_int := integral_map
    (μ := Measure.pi fun i : Fin 3 => poissonMeasure (![r₀, r₁, r₂] i))
    hmp123.measurable.aemeasurable (measurable_of_countable f3).aestronglyMeasurable
  rw [hmp123.map_eq] at hmap_int
  change ∫ v : Fin 3 → ℕ, f3 (v 0, (v 1, v 2)) ∂_ = _
  rw [← hmap_int, integral_prod _ hf3_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  exact integral_prod _ (Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun bc => by rw [Real.norm_eq_abs]; exact hf a bc.1 bc.2))

private theorem integral_three_disjoint_natCountIn4_local (r : ℝ≥0) (P : Measure Event4)
    [IsProbabilityMeasure P] (B₀ B₁ B₂ : Set Event4)
    (h₀ : MeasurableSet B₀) (h₁ : MeasurableSet B₁) (h₂ : MeasurableSet B₂)
    (h01 : Disjoint B₀ B₁) (h02 : Disjoint B₀ B₂) (h12 : Disjoint B₁ B₂)
    (f : ℕ → ℕ → ℕ → ℝ) (C : ℝ) (hf : ∀ a b c, |f a b c| ≤ C) :
    (∫ s, f (natCountIn4 B₀ s) (natCountIn4 B₁ s) (natCountIn4 B₂ s) ∂spatialLaw r P) =
      ∫ a : ℕ, (∫ b : ℕ, (∫ c : ℕ, f a b c
        ∂poissonMeasure (r * (P B₂).toNNReal))
        ∂poissonMeasure (r * (P B₁).toNNReal))
        ∂poissonMeasure (r * (P B₀).toNNReal) := by
  let A : Fin 3 → Set Event4 := ![B₀, B₁, B₂]
  have hA : ∀ i : Fin 3, MeasurableSet (A i) := fun i => by fin_cases i <;> assumption
  have hdisj : Pairwise fun i j : Fin 3 => Disjoint (A i) (A j) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [A, Disjoint.symm]
  have hlaw := countIn_family_law_of_pairwise_disjoint r P A hA hdisj
  let F : (Fin 3 → ℝ) → ℝ := fun v => f (Nat.floor (v 0)) (Nat.floor (v 1)) (Nat.floor (v 2))
  have hF_meas : Measurable F := by
    let h0 : Measurable fun v : Fin 3 → ℝ =>
        (Nat.floor (v 0), Nat.floor (v 1), Nat.floor (v 2)) :=
      (measurable_natFloor_local.comp (measurable_pi_apply 0)).prodMk
        ((measurable_natFloor_local.comp (measurable_pi_apply 1)).prodMk
          (measurable_natFloor_local.comp (measurable_pi_apply 2)))
    exact (measurable_of_countable (fun t : ℕ × ℕ × ℕ => f t.1 t.2.1 t.2.2)).comp h0
  have hm : Measurable (fun s (i : Fin 3) => countIn (A i) s) :=
    Measurable.of_eval fun i => countIn_measurable (A i) (hA i)
  have h1 : (∫ s, f (natCountIn4 B₀ s) (natCountIn4 B₁ s) (natCountIn4 B₂ s) ∂spatialLaw r P) =
      ∫ s, F (fun i => countIn (A i) s) ∂spatialLaw r P :=
    integral_congr_ae (Filter.Eventually.of_forall fun s => by
      dsimp only [F]
      rw [show A 0 = B₀ from rfl, show A 1 = B₁ from rfl, show A 2 = B₂ from rfl,
        natCountIn4_eq_floor_local, natCountIn4_eq_floor_local, natCountIn4_eq_floor_local])
  rw [h1, ← integral_map hm.aemeasurable hF_meas.aestronglyMeasurable, hlaw]
  have hvec : ∀ i : Fin 3, r * (P (A i)).toNNReal =
      ![r * (P B₀).toNNReal, r * (P B₁).toNNReal, r * (P B₂).toNNReal] i := fun i => by
    fin_cases i <;> rfl
  simp_rw [hvec]
  exact integral_fin3_poisson_map_local _ _ _ f C hf

open Classical in
private theorem measurable_offDiagTerm_local (x : Event4) (w : ℕ → ℝ) {g : Event4 → ℝ}
    (hg : Measurable g) :
    Measurable fun q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) =>
      (g q.2.1.1 * w (natCountIn4 (openInterval q.2.1.1 x) (q.1, q.2.2) +
          (if q.2.1.2 ∈ openInterval q.2.1.1 x then 1 else 0))) *
      (g q.2.1.2 * w (natCountIn4 (openInterval q.2.1.2 x) (q.1, q.2.2) +
          (if q.2.1.1 ∈ openInterval q.2.1.2 x then 1 else 0))) := by
  have h1 : Measurable fun q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) =>
      natCountIn4 (openInterval q.2.1.1 x) (q.1, q.2.2) :=
    measurable_from_prod_countable_right
      (f := fun q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) =>
        natCountIn4 (openInterval q.2.1.1 x) (q.1, q.2.2)) fun n =>
      measurable_natCountIn4_openInterval_comp_local x n (measurable_fst.comp measurable_fst)
        measurable_snd
  have h2 : Measurable fun q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) =>
      natCountIn4 (openInterval q.2.1.2 x) (q.1, q.2.2) :=
    measurable_from_prod_countable_right
      (f := fun q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) =>
        natCountIn4 (openInterval q.2.1.2 x) (q.1, q.2.2)) fun n =>
      measurable_natCountIn4_openInterval_comp_local x n (measurable_snd.comp measurable_fst)
        measurable_snd
  have hp12 : Measurable fun q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) => q.2.1 :=
    measurable_fst.comp measurable_snd
  have hS1 : MeasurableSet {q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) |
      q.2.1.2 ∈ openInterval q.2.1.1 x} := by
    have heq : {q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) |
        q.2.1.2 ∈ openInterval q.2.1.1 x} =
        (fun q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) => q.2.1) ⁻¹'
          {p : Event4 × Event4 | p.2 ∈ openInterval p.1 x} := by
      ext q; rfl
    rw [heq]
    exact (measurableSet_openInterval_pair x).preimage hp12
  have hS2 : MeasurableSet {q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) |
      q.2.1.1 ∈ openInterval q.2.1.2 x} := by
    have heq : {q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) |
        q.2.1.1 ∈ openInterval q.2.1.2 x} =
        (Prod.swap ∘ fun q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) => q.2.1) ⁻¹'
          {p : Event4 × Event4 | p.2 ∈ openInterval p.1 x} := by
      ext q; rfl
    rw [heq]
    exact (measurableSet_openInterval_pair x).preimage (measurable_swap.comp hp12)
  have hi1 : Measurable fun q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) =>
      if q.2.1.2 ∈ openInterval q.2.1.1 x then (1 : ℕ) else 0 := by
    have heq : (fun q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) =>
        if q.2.1.2 ∈ openInterval q.2.1.1 x then (1 : ℕ) else 0) =
        {q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) |
          q.2.1.2 ∈ openInterval q.2.1.1 x}.indicator (fun _ => (1 : ℕ)) := by
      funext q
      by_cases h : q.2.1.2 ∈ openInterval q.2.1.1 x
      · simp [h]
      · simp [h]
    rw [heq]; exact measurable_const.indicator hS1
  have hi2 : Measurable fun q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) =>
      if q.2.1.1 ∈ openInterval q.2.1.2 x then (1 : ℕ) else 0 := by
    have heq : (fun q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) =>
        if q.2.1.1 ∈ openInterval q.2.1.2 x then (1 : ℕ) else 0) =
        {q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) |
          q.2.1.1 ∈ openInterval q.2.1.2 x}.indicator (fun _ => (1 : ℕ)) := by
      funext q
      by_cases h : q.2.1.1 ∈ openInterval q.2.1.2 x
      · simp [h]
      · simp [h]
    rw [heq]; exact measurable_const.indicator hS2
  have hadd : Measurable fun p : ℕ × ℕ => p.1 + p.2 := measurable_of_countable _
  have hw1 : Measurable fun q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) =>
      w (natCountIn4 (openInterval q.2.1.1 x) (q.1, q.2.2) +
        (if q.2.1.2 ∈ openInterval q.2.1.1 x then 1 else 0)) :=
    (measurable_of_countable w).comp (hadd.comp (h1.prodMk hi1))
  have hw2 : Measurable fun q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) =>
      w (natCountIn4 (openInterval q.2.1.2 x) (q.1, q.2.2) +
        (if q.2.1.1 ∈ openInterval q.2.1.2 x then 1 else 0)) :=
    (measurable_of_countable w).comp (hadd.comp (h2.prodMk hi2))
  exact ((hg.comp (measurable_fst.comp hp12)).mul hw1).mul
    ((hg.comp (measurable_snd.comp hp12)).mul hw2)

open Classical in
private theorem expected_offSum4_single (P : Measure Event4) [IsProbabilityMeasure P]
    (x : Event4) (w : ℕ → ℝ) (W : ℝ) (hw : ∀ n, |w n| ≤ W)
    {g : Event4 → ℝ} (hg : Measurable g) (M : ℝ) (hM : ∀ y, |g y| ≤ M)
    (m i j : ℕ) (hi_lt : i < m + 2) (hj_lt : j < m + 2) (hne : i ≠ j) :
    (∫ seq, (g (seq i) * w (natCountIn4 (openInterval (seq i) x) (m + 2, seq))) *
          (g (seq j) * w (natCountIn4 (openInterval (seq j) x) (m + 2, seq)))
      ∂placementLaw P) =
      ∫ q : (Event4 × Event4) × (ℕ → Event4),
        (g q.1.1 * w (natCountIn4 (openInterval q.1.1 x) (m, q.2) +
            (if q.1.2 ∈ openInterval q.1.1 x then 1 else 0))) *
        (g q.1.2 * w (natCountIn4 (openInterval q.1.2 x) (m, q.2) +
            (if q.1.1 ∈ openInterval q.1.2 x then 1 else 0)))
      ∂((P.prod P).prod (placementLaw P)) := by
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hw 0)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (0, 0))
  have hWM2 : ∀ (n₁ n₂ : ℕ) (y₁ y₂ : Event4),
      ‖(g y₁ * w n₁) * (g y₂ * w n₂)‖ ≤ (W * M) ^ 2 := fun n₁ n₂ y₁ y₂ => by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, sq]
    have h1 : |g y₁| * |w n₁| ≤ W * M := by
      rw [mul_comm W M]; exact mul_le_mul (hM y₁) (hw n₁) (abs_nonneg _) hM0
    have h2 : |g y₂| * |w n₂| ≤ W * M := by
      rw [mul_comm W M]; exact mul_le_mul (hM y₂) (hw n₂) (abs_nonneg _) hM0
    exact mul_le_mul h1 h2 (by positivity) (mul_nonneg hW0 hM0)
  let j' : ℕ := if j < i then j else j - 1
  have hskip : skipIndex i j' = j := by
    dsimp only [j', skipIndex]
    by_cases hlt : j < i
    · simp only [hlt, ↓reduceIte]
    · have hge' : ¬ j - 1 < i := by omega
      simp only [hlt, hge', ↓reduceIte]; omega
  have hj'_le : j' ≤ m := by dsimp only [j']; split_ifs <;> omega
  have hi_le : i ≤ m + 1 := by omega
  let ins2 : (Event4 × Event4) × (ℕ → Event4) → (ℕ → Event4) :=
    fun q => insertPoint i (q.1.1, insertPoint j' (q.1.2, q.2))
  let F : (ℕ → Event4) → ℝ := fun seq =>
    (g (seq i) * w (natCountIn4 (openInterval (seq i) x) (m + 2, seq))) *
    (g (seq j) * w (natCountIn4 (openInterval (seq j) x) (m + 2, seq)))
  let term2m : (Event4 × Event4) × (ℕ → Event4) → ℝ := fun q =>
    (g q.1.1 * w (natCountIn4 (openInterval q.1.1 x) (m, q.2) +
        (if q.1.2 ∈ openInterval q.1.1 x then 1 else 0))) *
    (g q.1.2 * w (natCountIn4 (openInterval q.1.2 x) (m, q.2) +
        (if q.1.1 ∈ openInterval q.1.2 x then 1 else 0)))
  have hF_meas : Measurable F :=
    ((hg.comp (measurable_pi_apply i)).mul ((measurable_of_countable w).comp
      (measurable_natCountIn4_openInterval_comp_local x (m + 2)
        (measurable_pi_apply i) measurable_id))).mul
    ((hg.comp (measurable_pi_apply j)).mul ((measurable_of_countable w).comp
      (measurable_natCountIn4_openInterval_comp_local x (m + 2)
        (measurable_pi_apply j) measurable_id)))
  have hpt : ∀ (y₁ y₂ : Event4) (seq : ℕ → Event4),
      F (ins2 ((y₁, y₂), seq)) = term2m ((y₁, y₂), seq) := by
    intro y₁ y₂ seq
    have hev1 : ins2 ((y₁, y₂), seq) i = y₁ := insertPoint_self i _
    have hev2 : ins2 ((y₁, y₂), seq) j = y₂ := by
      dsimp only [ins2]; rw [← hskip, insertPoint_skip]; exact insertPoint_self j' (y₂, seq)
    have hsum_ins2 : ∀ B : Set Event4,
        natCountIn4 B (m + 2, ins2 ((y₁, y₂), seq)) =
          (if y₁ ∈ B then 1 else 0) + (if y₂ ∈ B then 1 else 0) + natCountIn4 B (m, seq) := by
      intro B
      have h1 := sum_insertPoint (B.indicator fun _ => (1 : ℝ)) hi_le
        (y₁, insertPoint j' (y₂, seq))
      have h2 := sum_insertPoint (B.indicator fun _ => (1 : ℝ)) hj'_le (y₂, seq)
      rw [h2] at h1
      have hcast : (natCountIn4 B (m + 2, ins2 ((y₁, y₂), seq)) : ℝ) =
          ((if y₁ ∈ B then (1 : ℕ) else 0) + (if y₂ ∈ B then (1 : ℕ) else 0) +
            natCountIn4 B (m, seq) : ℕ) := by
        rw [natCountIn4_cast_eq_local, countIn]; push_cast
        rw [natCountIn4_cast_eq_local, countIn]
        have hi1 : B.indicator (fun _ => (1 : ℝ)) y₁ = if y₁ ∈ B then 1 else 0 := by
          by_cases hy : y₁ ∈ B <;> simp [hy]
        have hi2 : B.indicator (fun _ => (1 : ℝ)) y₂ = if y₂ ∈ B then 1 else 0 := by
          by_cases hy : y₂ ∈ B <;> simp [hy]
        linarith
      exact_mod_cast hcast
    have hc1 : natCountIn4 (openInterval y₁ x) (m + 2, ins2 ((y₁, y₂), seq)) =
        natCountIn4 (openInterval y₁ x) (m, seq) + (if y₂ ∈ openInterval y₁ x then 1 else 0) := by
      rw [hsum_ins2, ite_eq_right (fun h => (notMem_openInterval_self x y₁ h).elim),
        zero_add, add_comm]
    have hc2 : natCountIn4 (openInterval y₂ x) (m + 2, ins2 ((y₁, y₂), seq)) =
        natCountIn4 (openInterval y₂ x) (m, seq) + (if y₁ ∈ openInterval y₂ x then 1 else 0) := by
      rw [hsum_ins2, ite_eq_right (fun h => (notMem_openInterval_self x y₂ h).elim),
        add_zero, add_comm]
    dsimp only [F, term2m]; rw [hev1, hev2, hc1, hc2]
  have hstep1 : (∫ seq, F seq ∂placementLaw P) =
      ∫ y₁ : Event4, (∫ seq', F (insertPoint i (y₁, seq')) ∂placementLaw P) ∂P := by
    conv_lhs => rw [← map_insertPoint P i]
    rw [integral_map (measurable_insertPoint i).aemeasurable hF_meas.aestronglyMeasurable]
    exact integral_prod _ (Integrable.of_bound
      (hF_meas.comp (measurable_insertPoint i)).aestronglyMeasurable ((W * M) ^ 2)
      (Filter.Eventually.of_forall fun _ => hWM2 _ _ _ _))
  have hstep2 : ∀ y₁ : Event4,
      (∫ seq', F (insertPoint i (y₁, seq')) ∂placementLaw P) =
        ∫ y₂ : Event4, (∫ seq, term2m ((y₁, y₂), seq) ∂placementLaw P) ∂P := by
    intro y₁
    have hFm : Measurable fun seq' : ℕ → Event4 => F (insertPoint i (y₁, seq')) :=
      hF_meas.comp ((measurable_insertPoint i).comp (measurable_const.prodMk measurable_id))
    conv_lhs => rw [← map_insertPoint P j']
    rw [integral_map (measurable_insertPoint j').aemeasurable hFm.aestronglyMeasurable,
      integral_prod (fun q : Event4 × (ℕ → Event4) => F (insertPoint i (y₁, insertPoint j' q)))
        (Integrable.of_bound (hFm.comp (measurable_insertPoint j')).aestronglyMeasurable
          ((W * M) ^ 2) (Filter.Eventually.of_forall fun _ => hWM2 _ _ _ _))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y₂ =>
      integral_congr_ae (Filter.Eventually.of_forall fun seq => hpt y₁ y₂ seq))
  have ht_int_m : Integrable term2m ((P.prod P).prod (placementLaw P)) :=
    Integrable.of_bound ((measurable_offDiagTerm_local x w hg).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      ((W * M) ^ 2) (Filter.Eventually.of_forall fun _ => hWM2 _ _ _ _)
  change (∫ seq, F seq ∂placementLaw P) = ∫ q, term2m q ∂((P.prod P).prod (placementLaw P))
  rw [hstep1]; simp_rw [hstep2]
  rw [integral_prod _ ht_int_m]
  exact (integral_prod _ ht_int_m.integral_prod_left).symm

open Classical in
private theorem expected_offSum4 (r : ℝ≥0) (P : Measure Event4) [IsProbabilityMeasure P]
    (x : Event4) (w : ℕ → ℝ) (W : ℝ) (hw : ∀ n, |w n| ≤ W)
    {g : Event4 → ℝ} (hg : Measurable g) (M : ℝ) (hM : ∀ y, |g y| ≤ M) :
    (∫ s, (∑ ij ∈ (Finset.range s.1).offDiag,
        (g (s.2 ij.1) * w (natCountIn4 (openInterval (s.2 ij.1) x) s)) *
        (g (s.2 ij.2) * w (natCountIn4 (openInterval (s.2 ij.2) x) s))) ∂spatialLaw r P) =
      (r : ℝ) ^ 2 * ∫ y : Event4 × Event4,
        g y.1 * g y.2 *
          (∫ a : ℕ, (∫ b : ℕ, (∫ c : ℕ,
              w (a + c + (if y.2 ∈ openInterval y.1 x then 1 else 0)) *
              w (b + c + (if y.1 ∈ openInterval y.2 x then 1 else 0))
            ∂poissonMeasure (r * (P (openInterval y.1 x ∩ openInterval y.2 x)).toNNReal))
            ∂poissonMeasure (r * (P (openInterval y.2 x \ openInterval y.1 x)).toNNReal))
            ∂poissonMeasure (r * (P (openInterval y.1 x \ openInterval y.2 x)).toNNReal))
        ∂(P.prod P) := by
  let offSum4 : ℕ × (ℕ → Event4) → ℝ := fun s =>
    ∑ ij ∈ (Finset.range s.1).offDiag,
      (g (s.2 ij.1) * w (natCountIn4 (openInterval (s.2 ij.1) x) s)) *
      (g (s.2 ij.2) * w (natCountIn4 (openInterval (s.2 ij.2) x) s))
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hw 0)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (0, 0))
  have hWM2 : ∀ (n₁ n₂ : ℕ) (y₁ y₂ : Event4),
      ‖(g y₁ * w n₁) * (g y₂ * w n₂)‖ ≤ (W * M) ^ 2 := fun n₁ n₂ y₁ y₂ => by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, sq]
    have h1 : |g y₁| * |w n₁| ≤ W * M := by
      rw [mul_comm W M]; exact mul_le_mul (hM y₁) (hw n₁) (abs_nonneg _) hM0
    have h2 : |g y₂| * |w n₂| ≤ W * M := by
      rw [mul_comm W M]; exact mul_le_mul (hM y₂) (hw n₂) (abs_nonneg _) hM0
    exact mul_le_mul h1 h2 (by positivity) (mul_nonneg hW0 hM0)
  have hS_int : Integrable offSum4 (spatialLaw r P) := by
    refine (((integrable_poisson_sq_local r).comp_fst (placementLaw P)).const_mul
      ((W * M) ^ 2)).mono' (measurable_offSum4 x w hg).aestronglyMeasurable
      (Filter.Eventually.of_forall fun s => ?_)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun _ _ => hWM2 _ _ _ _).trans ?_)
    rw [Finset.sum_const, Finset.offDiag_card, Finset.card_range, nsmul_eq_mul]
    have hle : ((s.1 * s.1 - s.1 : ℕ) : ℝ) ≤ (s.1 : ℝ) ^ 2 := by
      have hnat : s.1 * s.1 - s.1 ≤ s.1 * s.1 := Nat.sub_le _ _
      exact_mod_cast (by simp [sq, hnat] : s.1 * s.1 - s.1 ≤ s.1 ^ 2)
    nlinarith [sq_nonneg (W * M)]
  let term2 : ℕ × ((Event4 × Event4) × (ℕ → Event4)) → ℝ := fun q =>
    (g q.2.1.1 * w (natCountIn4 (openInterval q.2.1.1 x) (q.1, q.2.2) +
        (if q.2.1.2 ∈ openInterval q.2.1.1 x then 1 else 0))) *
    (g q.2.1.2 * w (natCountIn4 (openInterval q.2.1.2 x) (q.1, q.2.2) +
        (if q.2.1.1 ∈ openInterval q.2.1.2 x then 1 else 0)))
  have hterm2_meas : Measurable term2 := measurable_offDiagTerm_local x w hg
  have hterm2_int : Integrable term2
      ((poissonMeasure r).prod ((P.prod P).prod (placementLaw P))) :=
    Integrable.of_bound hterm2_meas.aestronglyMeasurable ((W * M) ^ 2)
      (Filter.Eventually.of_forall fun _ => hWM2 _ _ _ _)
  let J : ℕ → ℝ := fun m =>
    ∫ q : (Event4 × Event4) × (ℕ → Event4), term2 (m, q) ∂((P.prod P).prod (placementLaw P))
  let T : ℕ → ℝ := fun n => ∫ seq, offSum4 (n, seq) ∂placementLaw P
  have hJ : Integrable J (poissonMeasure r) := hterm2_int.integral_prod_left
  have hT : Integrable T (poissonMeasure r) := hS_int.integral_prod_left
  have hT0 : T 0 = 0 := by simp [T, offSum4]
  have hT1 : T 1 = 0 := by simp [T, offSum4]
  have hTs : ∀ m : ℕ, T (m + 2) = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * J m := by
    intro m
    have hmij : ∀ ij : ℕ × ℕ, Measurable fun seq : ℕ → Event4 =>
        (g (seq ij.1) * w (natCountIn4 (openInterval (seq ij.1) x) (m + 2, seq))) *
        (g (seq ij.2) * w (natCountIn4 (openInterval (seq ij.2) x) (m + 2, seq))) := fun ij =>
      ((hg.comp (measurable_pi_apply ij.1)).mul ((measurable_of_countable w).comp
        (measurable_natCountIn4_openInterval_comp_local x (m + 2)
          (measurable_pi_apply ij.1) measurable_id))).mul
      ((hg.comp (measurable_pi_apply ij.2)).mul ((measurable_of_countable w).comp
        (measurable_natCountIn4_openInterval_comp_local x (m + 2)
          (measurable_pi_apply ij.2) measurable_id)))
    have hintij : ∀ ij : ℕ × ℕ, Integrable (fun seq : ℕ → Event4 =>
        (g (seq ij.1) * w (natCountIn4 (openInterval (seq ij.1) x) (m + 2, seq))) *
        (g (seq ij.2) * w (natCountIn4 (openInterval (seq ij.2) x) (m + 2, seq))))
        (placementLaw P) := fun ij =>
      Integrable.of_bound (hmij ij).aestronglyMeasurable ((W * M) ^ 2)
        (Filter.Eventually.of_forall fun _ => hWM2 _ _ _ _)
    dsimp only [T, offSum4]
    rw [integral_finsetSum _ fun ij _ => hintij ij]
    have hsingle : ∀ ij ∈ (Finset.range (m + 2)).offDiag,
        (∫ seq, (g (seq ij.1) * w (natCountIn4 (openInterval (seq ij.1) x) (m + 2, seq))) *
              (g (seq ij.2) * w (natCountIn4 (openInterval (seq ij.2) x) (m + 2, seq)))
          ∂placementLaw P) = J m := fun ⟨i, j⟩ hij => by
      rcases Finset.mem_offDiag.mp hij with ⟨hi, hj, hne⟩
      exact expected_offSum4_single P x w W hw hg M hM m i j
        (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hne
    rw [Finset.sum_congr rfl hsingle, Finset.sum_const, Finset.offDiag_card, Finset.card_range,
      nsmul_eq_mul]
    have hcard : (((m + 2) * (m + 2) - (m + 2) : ℕ) : ℝ) =
        ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
      have hnat : (m + 2) * (m + 2) - (m + 2) = (m + 2) * (m + 1) := by
        rw [show (m + 2) * (m + 2) = (m + 2) * (m + 1) + (m + 2) by ring, Nat.add_sub_cancel]
      rw [hnat, Nat.cast_mul]
    rw [hcard]
  have sJ := (hasSum_integral_poissonMeasure hJ).mul_left ((r : ℝ) ^ 2)
  have sT := hasSum_integral_poissonMeasure hT
  have hshift : HasSum (fun m : ℕ => (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 2) /
      ((m + 2).factorial : ℝ)) • T (m + 2)) ((r : ℝ) ^ 2 * ∫ n, J n ∂poissonMeasure r) := by
    have hfun : (fun m : ℕ => (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 2) /
        ((m + 2).factorial : ℝ)) • T (m + 2)) = fun m : ℕ => (r : ℝ) ^ 2 *
          ((Real.exp (-(r : ℝ)) * (r : ℝ) ^ m / (m.factorial : ℝ)) • J m) := by
      funext m
      have h1 := PoissonCount.weighted_mass_succ r (m + 1)
      have h2 := PoissonCount.weighted_mass_succ r m
      simp only [smul_eq_mul, hTs]
      calc
        Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 2) / ((m + 2).factorial : ℝ) *
            (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * J m)
            = (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 1 + 1) / ((m + 1 + 1).factorial : ℝ) *
                ((m + 1 + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) * J m := by ring
        _ = (r : ℝ) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ) *
              ((m + 1 : ℕ) : ℝ)) * J m := by rw [h1]; ring
        _ = (r : ℝ) ^ 2 * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ m / (m.factorial : ℝ) * J m) := by
              rw [h2]; ring
    rw [hfun]; exact sJ
  have hshift' := (hasSum_nat_add_iff (f := fun n : ℕ =>
    (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) • T n) 2).mp hshift
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hT0, hT1, smul_zero, add_zero]
    at hshift'
  have hTJ : ∫ n, T n ∂poissonMeasure r = (r : ℝ) ^ 2 * ∫ n, J n ∂poissonMeasure r :=
    sT.unique hshift'
  have hleft : ∫ s, offSum4 s ∂spatialLaw r P = ∫ n, T n ∂poissonMeasure r :=
    integral_prod _ hS_int
  rw [hleft, hTJ]
  congr 1
  have hJp : ∫ n, J n ∂poissonMeasure r =
      ∫ y : Event4 × Event4, (∫ n, (∫ seq, term2 (n, (y, seq)) ∂placementLaw P)
        ∂poissonMeasure r) ∂(P.prod P) := by
    have h1 : ∀ n, J n = ∫ y : Event4 × Event4,
        (∫ seq, term2 (n, (y, seq)) ∂placementLaw P) ∂(P.prod P) := fun n =>
      integral_prod _ (Integrable.of_bound
        ((hterm2_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
        ((W * M) ^ 2) (Filter.Eventually.of_forall fun _ => hWM2 _ _ _ _))
    simp only [h1]
    refine integral_integral_swap (f := fun (n : ℕ) (y : Event4 × Event4) =>
      ∫ seq, term2 (n, (y, seq)) ∂placementLaw P) ?_
    have h2 : StronglyMeasurable fun q : (ℕ × (Event4 × Event4)) × (ℕ → Event4) =>
        term2 (q.1.1, (q.1.2, q.2)) :=
      (hterm2_meas.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).stronglyMeasurable
    refine Integrable.of_bound
      (h2.integral_prod_right' (ν := placementLaw P)).aestronglyMeasurable ((W * M) ^ 2)
      (Filter.Eventually.of_forall fun _ =>
        (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun _ =>
          hWM2 _ _ _ _)).trans (le_of_eq (by rw [probReal_univ, mul_one])))
  rw [hJp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨y₁, y₂⟩ => ?_)
  dsimp only
  have hpm2 : Measurable fun s : ℕ × (ℕ → Event4) => term2 (s.1, ((y₁, y₂), s.2)) :=
    hterm2_meas.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hpint : Integrable (fun s : ℕ × (ℕ → Event4) => term2 (s.1, ((y₁, y₂), s.2)))
      ((poissonMeasure r).prod (placementLaw P)) :=
    Integrable.of_bound hpm2.aestronglyMeasurable ((W * M) ^ 2)
      (Filter.Eventually.of_forall fun _ => hWM2 _ _ _ _)
  rw [← integral_prod _ hpint]
  set B₀ : Set Event4 := openInterval y₁ x \ openInterval y₂ x
  set B₁ : Set Event4 := openInterval y₂ x \ openInterval y₁ x
  set B₂ : Set Event4 := openInterval y₁ x ∩ openInterval y₂ x
  have hA1 := (isOpen_openInterval y₁ x).measurableSet
  have hA2 := (isOpen_openInterval y₂ x).measurableSet
  have h01 : Disjoint B₀ B₁ := Set.disjoint_left.mpr fun _ h1 h2 => h1.2 h2.1
  have h02 : Disjoint B₀ B₂ := Set.disjoint_left.mpr fun _ h1 h2 => h1.2 h2.2
  have h12 : Disjoint B₁ B₂ := Set.disjoint_left.mpr fun _ h1 h2 => h1.2 h2.1
  have hu1 : openInterval y₁ x = B₀ ∪ B₂ :=
    (Set.sdiff_union_inter (openInterval y₁ x) (openInterval y₂ x)).symm
  have hu2 : openInterval y₂ x = B₁ ∪ B₂ := by
    dsimp only [B₁, B₂]; rw [Set.inter_comm]
    exact (Set.sdiff_union_inter (openInterval y₂ x) (openInterval y₁ x)).symm
  have hrew : (fun s : ℕ × (ℕ → Event4) => term2 (s.1, ((y₁, y₂), s.2))) =
      fun s => g y₁ * g y₂ *
        (w (natCountIn4 B₀ s + natCountIn4 B₂ s + (if y₂ ∈ openInterval y₁ x then 1 else 0)) *
         w (natCountIn4 B₁ s + natCountIn4 B₂ s + (if y₁ ∈ openInterval y₂ x then 1 else 0))) := by
    funext s; dsimp only [term2]
    rw [hu1, natCountIn4_union_disjoint_local B₀ B₂ h02 s, ← hu1,
      hu2, natCountIn4_union_disjoint_local B₁ B₂ h12 s]
    ring
  rw [hrew, integral_const_mul]
  congr 1
  exact integral_three_disjoint_natCountIn4_local r P B₀ B₁ B₂ (hA1.diff hA2) (hA2.diff hA1)
    (hA1.inter hA2) h01 h02 h12
    (fun a b c => w (a + c + (if y₂ ∈ openInterval y₁ x then 1 else 0)) *
      w (b + c + (if y₁ ∈ openInterval y₂ x then 1 else 0))) (W ^ 2)
    (fun _ _ _ => by rw [abs_mul, sq]; exact mul_le_mul (hw _) (hw _) (abs_nonneg _) hW0)

open PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalIntegrals
  PhysProof.Pregeometry.SmearedCausalSetDAlembertian in
private theorem binomWeight_succ_local (n k : ℕ) (ε : ℝ) :
    binomWeight (n + 1) k ε =
      (1 - ε) * binomWeight n k ε + (if k = 0 then 0 else ε * binomWeight n (k - 1) ε) := by
  rcases k with _ | k'
  · simp [binomWeight, pow_succ]; ring
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    unfold binomWeight
    by_cases h1 : k' + 1 ≤ n
    · have h2 : k' + 1 ≤ n + 1 := by omega
      have h3 : k' ≤ n := by omega
      rw [ite_eq_left h2, ite_eq_left h1, ite_eq_left h3, Nat.choose_succ_succ, Nat.cast_add]
      rw [show n + 1 - (k' + 1) = n - k' by omega,
        show n - k' = (n - (k' + 1)) + 1 by omega, pow_succ, pow_succ]; ring
    · by_cases h2 : k' + 1 ≤ n + 1
      · have hkn : k' = n := by omega
        subst hkn
        rw [ite_eq_left h2, ite_eq_right h1, ite_eq_left (le_refl k')]
        simp [Nat.choose_self, pow_succ]; ring
      · have h3 : ¬ k' ≤ n := by omega
        rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h3]; ring

open PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalIntegrals
  PhysProof.Pregeometry.SmearedCausalSetDAlembertian in
private theorem binomWeight_add_local (a c k : ℕ) (ε : ℝ) :
    binomWeight (a + c) k ε =
      ∑ r ∈ Finset.range (k + 1),
        if r ≤ k then binomWeight a (k - r) ε * binomWeight c r ε else 0 := by
  rw [Finset.sum_congr rfl fun r hr => ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
  induction c generalizing k with
  | zero =>
    rw [add_zero, Finset.sum_range_succ']
    have hzero : ∑ r ∈ Finset.range k,
        binomWeight a (k - (r + 1)) ε * binomWeight 0 (r + 1) ε = 0 :=
      Finset.sum_eq_zero fun _ _ => by simp [binomWeight]
    rw [hzero, zero_add, Nat.sub_zero]; simp [binomWeight]
  | succ c ih =>
    rw [← Nat.add_assoc, binomWeight_succ_local, ih k]
    rcases k with _ | k'
    · simp [binomWeight, pow_succ]; ring
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [ih k']
      have hsplit : ∑ r ∈ Finset.range (k' + 2),
          binomWeight a (k' + 1 - r) ε * binomWeight (c + 1) r ε =
          (1 - ε) * (∑ r ∈ Finset.range (k' + 2),
            binomWeight a (k' + 1 - r) ε * binomWeight c r ε) +
          ε * (∑ r ∈ Finset.range (k' + 1),
            binomWeight a (k' - r) ε * binomWeight c r ε) := by
        simp_rw [binomWeight_succ_local c _ ε, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun _ _ => by ring
        · rw [Finset.sum_range_succ']
          simp only [↓reduceIte, mul_zero, add_zero]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hsub : k' + 1 - (r + 1) = k' - r := by omega
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hsub]; ring
      rw [hsplit]

open PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalIntegrals
  PhysProof.Pregeometry.SmearedCausalSetDAlembertian in
private theorem bd4SmearWeight_succ_sub_local (n : ℕ) (ε : ℝ) :
    bd4SmearWeight ε (n + 1) - bd4SmearWeight ε n =
      ε * (-10 * binomWeight n 0 ε + 25 * binomWeight n 1 ε -
        24 * binomWeight n 2 ε + 8 * binomWeight n 3 ε) := by
  unfold bd4SmearWeight
  rw [binomWeight_succ_local n 0 ε, binomWeight_succ_local n 1 ε,
    binomWeight_succ_local n 2 ε, binomWeight_succ_local n 3 ε]
  norm_num; ring

private theorem descFactorial_cast_eq_prod_local (c p : ℕ) :
    (Nat.descFactorial c p : ℝ) = ∏ i ∈ Finset.range p, ((c : ℝ) - (i : ℝ)) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.descFactorial_succ, Nat.cast_mul, ih, Finset.prod_range_succ]
    by_cases hpc : p ≤ c
    · rw [Nat.cast_sub hpc, mul_comm]
    · have hlt : c < p := Nat.lt_of_not_ge hpc
      rw [Nat.sub_eq_zero_of_le hlt.le, Nat.cast_zero, zero_mul,
        Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (sub_self _), zero_mul]

private theorem choose_mul_choose_eq_sum_desc_local (c : ℕ) {r s : ℕ} (hr : r ≤ 3) (hs : s ≤ 3) :
    (Nat.choose c r : ℝ) * (Nat.choose c s : ℝ) =
      ∑ m ∈ Finset.range (min r s + 1),
        if m ≤ r ∧ m ≤ s ∧ m ≤ r + s then
          (Nat.descFactorial c (r + s - m) : ℝ) /
            (((r - m).factorial : ℝ) * ((s - m).factorial : ℝ) * (m.factorial : ℝ))
        else 0 := by
  rw [Finset.sum_congr rfl fun m hm =>
    ite_eq_left (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); omega)]
  have hch : ∀ k : ℕ, (Nat.choose c k : ℝ) =
      (Nat.descFactorial c k : ℝ) / (k.factorial : ℝ) := fun k => by
    rw [eq_div_iff (by positivity : (k.factorial : ℝ) ≠ 0)]
    have h : c.choose k * k.factorial = c.descFactorial k := by
      rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
    exact_mod_cast h
  rw [hch r, hch s]
  interval_cases r <;> interval_cases s <;>
    simp only [min_self,
      show min 0 1 = 0 by omega, show min 0 2 = 0 by omega, show min 0 3 = 0 by omega,
      show min 1 0 = 0 by omega, show min 1 2 = 1 by omega, show min 1 3 = 1 by omega,
      show min 2 0 = 0 by omega, show min 2 1 = 1 by omega, show min 2 3 = 2 by omega,
      show min 3 0 = 0 by omega, show min 3 1 = 1 by omega, show min 3 2 = 2 by omega,
      Finset.sum_range_succ, Finset.sum_range_zero, descFactorial_cast_eq_prod_local,
      Finset.prod_range_succ, Finset.prod_range_zero, Nat.factorial] <;>
    norm_num <;> ring

open PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalIntegrals
  PhysProof.Pregeometry.SmearedCausalSetDAlembertian in
private theorem binomWeight_mul_eq_sum_desc_local (c : ℕ) {r s : ℕ} (hr : r ≤ 3) (hs : s ≤ 3)
    (ε : ℝ) :
    binomWeight c r ε * binomWeight c s ε =
      ∑ m ∈ Finset.range (min r s + 1),
        if m ≤ r ∧ m ≤ s ∧ m ≤ r + s ∧ 2 * m ≤ r + s then
          (ε ^ (r + s) * (1 - ε) ^ (r + s - 2 * m) /
            (((r - m).factorial : ℝ) * ((s - m).factorial : ℝ) * (m.factorial : ℝ))) *
          (if r + s - m ≤ c then
            (Nat.descFactorial c (r + s - m) : ℝ) * ((1 - ε) ^ 2) ^ (c - (r + s - m))
          else 0)
        else 0 := by
  have hcongr_rhs : (∑ m ∈ Finset.range (min r s + 1),
      if m ≤ r ∧ m ≤ s ∧ m ≤ r + s ∧ 2 * m ≤ r + s then
        (ε ^ (r + s) * (1 - ε) ^ (r + s - 2 * m) /
          (((r - m).factorial : ℝ) * ((s - m).factorial : ℝ) * (m.factorial : ℝ))) *
        (if r + s - m ≤ c then
          (Nat.descFactorial c (r + s - m) : ℝ) * ((1 - ε) ^ 2) ^ (c - (r + s - m))
        else 0)
      else 0) =
      ∑ m ∈ Finset.range (min r s + 1),
        (ε ^ (r + s) * (1 - ε) ^ (r + s - 2 * m) /
          (((r - m).factorial : ℝ) * ((s - m).factorial : ℝ) * (m.factorial : ℝ))) *
        ((Nat.descFactorial c (r + s - m) : ℝ) * ((1 - ε) ^ 2) ^ (c - (r + s - m))) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m ≤ min r s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [ite_eq_left (by omega)]
    by_cases hle : r + s - m ≤ c
    · rw [ite_eq_left hle]
    · rw [ite_eq_right hle, Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hle),
        Nat.cast_zero, zero_mul]
  rw [hcongr_rhs]
  by_cases hcr : r ≤ c
  · by_cases hcs : s ≤ c
    · unfold binomWeight
      rw [ite_eq_left hcr, ite_eq_left hcs]
      have hterm : ∀ m ∈ Finset.range (min r s + 1),
          (ε ^ (r + s) * (1 - ε) ^ (r + s - 2 * m) /
            (((r - m).factorial : ℝ) * ((s - m).factorial : ℝ) * (m.factorial : ℝ))) *
          ((Nat.descFactorial c (r + s - m) : ℝ) * ((1 - ε) ^ 2) ^ (c - (r + s - m))) =
          (ε ^ r * ε ^ s * ((1 - ε) ^ (c - r) * (1 - ε) ^ (c - s))) *
          ((Nat.descFactorial c (r + s - m) : ℝ) /
            (((r - m).factorial : ℝ) * ((s - m).factorial : ℝ) * (m.factorial : ℝ))) := by
        intro m hm
        have hm' : m ≤ min r s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        by_cases hp : r + s - m ≤ c
        · have hexp : (1 - ε) ^ (r + s - 2 * m) * ((1 - ε) ^ 2) ^ (c - (r + s - m)) =
              (1 - ε) ^ (c - r) * (1 - ε) ^ (c - s) := by
            rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
          rw [pow_add]
          calc
            _ = (ε ^ r * ε ^ s * ((1 - ε) ^ (r + s - 2 * m) *
                  ((1 - ε) ^ 2) ^ (c - (r + s - m)))) *
                ((Nat.descFactorial c (r + s - m) : ℝ) /
                  (((r - m).factorial : ℝ) * ((s - m).factorial : ℝ) * (m.factorial : ℝ))) := by
                ring
            _ = _ := by rw [hexp]
        · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hp)]
      have hch_eq : (Nat.choose c r : ℝ) * (Nat.choose c s : ℝ) =
          ∑ m ∈ Finset.range (min r s + 1),
            (Nat.descFactorial c (r + s - m) : ℝ) /
              (((r - m).factorial : ℝ) * ((s - m).factorial : ℝ) * (m.factorial : ℝ)) := by
        rw [choose_mul_choose_eq_sum_desc_local c hr hs]
        exact Finset.sum_congr rfl fun m hm =>
          ite_eq_left (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); omega)
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← hch_eq]
      ring
    · unfold binomWeight; rw [ite_eq_right hcs, mul_zero]; symm
      refine Finset.sum_eq_zero fun m hm => ?_
      have hm' : m ≤ min r s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      simp [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : c < r + s - m)]
  · unfold binomWeight; rw [ite_eq_right hcr, zero_mul]; symm
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm' : m ≤ min r s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    simp [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : c < r + s - m)]

private theorem hasSum_poisson_descPow_local (γ : ℝ≥0) (m : ℕ) (s : ℝ) :
    HasSum (fun w : ℕ =>
      (Real.exp (-(γ : ℝ)) * (γ : ℝ) ^ w / (w.factorial : ℝ)) *
        (if m ≤ w then (Nat.descFactorial w m : ℝ) * s ^ (w - m) else 0))
      ((γ : ℝ) ^ m * Real.exp ((γ : ℝ) * (s - 1))) := by
  have hfn : (fun w : ℕ =>
      (Real.exp (-(γ : ℝ)) * (γ : ℝ) ^ w / (w.factorial : ℝ)) *
        (if m ≤ w then (Nat.descFactorial w m : ℝ) * s ^ (w - m) else 0)) =
      fun w : ℕ =>
        (Real.exp (-(γ : ℝ)) * (γ : ℝ) ^ w / (w.factorial : ℝ)) *
          ((Nat.descFactorial w m : ℝ) * s ^ (w - m)) := by
    funext w; by_cases h : m ≤ w
    · rw [ite_eq_left h]
    · rw [ite_eq_right h, Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge h),
        Nat.cast_zero, zero_mul]
  rw [hfn]
  rw [← hasSum_nat_add_iff' m]
  have hzero : ∑ i ∈ Finset.range m,
      (Real.exp (-(γ : ℝ)) * (γ : ℝ) ^ i / (i.factorial : ℝ)) *
        ((Nat.descFactorial i m : ℝ) * s ^ (i - m)) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hi)]; simp
  rw [hzero, sub_zero]
  have hexp : HasSum (fun j : ℕ => ((γ : ℝ) * s) ^ j / (j.factorial : ℝ))
      (Real.exp ((γ : ℝ) * s)) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp ((γ : ℝ) * s)
  have hscaled := hexp.mul_left (Real.exp (-(γ : ℝ)) * (γ : ℝ) ^ m)
  have hlim : Real.exp (-(γ : ℝ)) * (γ : ℝ) ^ m * Real.exp ((γ : ℝ) * s) =
      (γ : ℝ) ^ m * Real.exp ((γ : ℝ) * (s - 1)) := by
    have hmul : Real.exp (-(γ : ℝ)) * Real.exp ((γ : ℝ) * s) = Real.exp ((γ : ℝ) * (s - 1)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      _ = (γ : ℝ) ^ m * (Real.exp (-(γ : ℝ)) * Real.exp ((γ : ℝ) * s)) := by ring
      _ = _ := by rw [hmul]
  rw [hlim] at hscaled
  refine hscaled.congr_fun fun j => ?_
  have hdesc : (Nat.descFactorial (j + m) m : ℝ) * (j.factorial : ℝ) =
      ((j + m).factorial : ℝ) := by
    have hnat : Nat.descFactorial (j + m) m * j.factorial = (j + m).factorial := by
      have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left m j)
      rw [Nat.add_sub_cancel] at hch
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      calc
        _ = (j + m).choose m * m.factorial * j.factorial := by ring
        _ = (j + m).factorial := hch
    exact_mod_cast hnat
  have hdesc_div : (Nat.descFactorial (j + m) m : ℝ) / ((j + m).factorial : ℝ) =
      1 / (j.factorial : ℝ) := by
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul, hdesc]
  rw [Nat.add_sub_cancel, pow_add, mul_pow]
  symm
  calc
    Real.exp (-(γ : ℝ)) * (γ : ℝ) ^ m * ((γ : ℝ) ^ j * s ^ j / (j.factorial : ℝ))
        = Real.exp (-(γ : ℝ)) * (γ : ℝ) ^ j * (γ : ℝ) ^ m * s ^ j * (1 / (j.factorial : ℝ)) := by
          ring
    _ = Real.exp (-(γ : ℝ)) * (γ : ℝ) ^ j * (γ : ℝ) ^ m * s ^ j *
          ((Nat.descFactorial (j + m) m : ℝ) / ((j + m).factorial : ℝ)) := by rw [hdesc_div]
    _ = _ := by ring

private theorem integrable_poisson_descPow_local (γ : ℝ≥0) (m : ℕ) {s : ℝ} (hs0 : 0 ≤ s) :
    Integrable (fun w : ℕ => if m ≤ w then (Nat.descFactorial w m : ℝ) * s ^ (w - m) else 0)
      (poissonMeasure γ) := by
  have hfn : (fun w : ℕ => if m ≤ w then (Nat.descFactorial w m : ℝ) * s ^ (w - m) else 0) =
      fun w : ℕ => (Nat.descFactorial w m : ℝ) * s ^ (w - m) := by
    funext w; by_cases h : m ≤ w
    · rw [ite_eq_left h]
    · rw [ite_eq_right h, Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge h),
        Nat.cast_zero, zero_mul]
  rw [hfn]
  have hs := (hasSum_poisson_descPow_local γ m s).congr_fun fun w => by
    rw [congrFun hfn w]
  have hnn : ∀ w : ℕ, 0 ≤ (Nat.descFactorial w m : ℝ) * s ^ (w - m) := fun _ => by positivity
  have hnorm : HasSum (fun w : ℕ =>
      ‖(Nat.descFactorial w m : ℝ) * s ^ (w - m)‖ * (poissonMeasure γ).real {w})
      ((γ : ℝ) ^ m * Real.exp ((γ : ℝ) * (s - 1))) :=
    hs.congr_fun fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn w), poissonMeasure_real_singleton]; ring
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnn)]
  have hsum_enn : (∫⁻ w : ℕ, ENNReal.ofReal ((Nat.descFactorial w m : ℝ) * s ^ (w - m))
        ∂poissonMeasure γ) =
      ∑' w : ℕ, ENNReal.ofReal
        (‖(Nat.descFactorial w m : ℝ) * s ^ (w - m)‖ * (poissonMeasure γ).real {w}) := by
    rw [lintegral_countable']
    refine tsum_congr fun w => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn w), ENNReal.ofReal_mul (hnn w),
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hsum_enn, ← ENNReal.ofReal_tsum_of_nonneg
    (fun _ => mul_nonneg (norm_nonneg _) measureReal_nonneg) hnorm.summable]
  exact ENNReal.ofReal_lt_top

private theorem integral_poisson_descPow_local (γ : ℝ≥0) (m : ℕ) {s : ℝ} (hs0 : 0 ≤ s) :
    (∫ w : ℕ, (if m ≤ w then (Nat.descFactorial w m : ℝ) * s ^ (w - m) else 0)
        ∂poissonMeasure γ) =
      (γ : ℝ) ^ m * Real.exp ((γ : ℝ) * (s - 1)) :=
  (hasSum_integral_poissonMeasure (integrable_poisson_descPow_local γ m hs0)).unique
    (by simpa only [smul_eq_mul] using hasSum_poisson_descPow_local γ m s)

open PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalIntegrals
  PhysProof.Pregeometry.SmearedCausalSetDAlembertian in
private theorem integral_poisson_binomWeight_mul_local (γ : ℝ≥0) {r s : ℕ}
    (hr : r ≤ 3) (hs : s ≤ 3) (ε : ℝ) :
    (∫ c : ℕ, binomWeight c r ε * binomWeight c s ε ∂poissonMeasure γ) =
      Real.exp (-2 * ε * (γ : ℝ) + ε ^ 2 * (γ : ℝ)) *
        ∑ m ∈ Finset.range (min r s + 1),
          if m ≤ r ∧ m ≤ s then
            (ε * (γ : ℝ) * (1 - ε)) ^ (r - m) / ((r - m).factorial : ℝ) *
            ((ε * (γ : ℝ) * (1 - ε)) ^ (s - m) / ((s - m).factorial : ℝ)) *
            ((ε ^ 2 * (γ : ℝ)) ^ m / (m.factorial : ℝ))
          else 0 := by
  rw [Finset.sum_congr rfl fun m hm =>
    ite_eq_left (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); omega)]
  have hpt : ∀ c : ℕ, binomWeight c r ε * binomWeight c s ε =
      ∑ m ∈ Finset.range (min r s + 1),
        (ε ^ (r + s) * (1 - ε) ^ (r + s - 2 * m) /
          (((r - m).factorial : ℝ) * ((s - m).factorial : ℝ) * (m.factorial : ℝ))) *
        (if r + s - m ≤ c then
          (Nat.descFactorial c (r + s - m) : ℝ) * ((1 - ε) ^ 2) ^ (c - (r + s - m))
        else 0) := fun c => by
    rw [binomWeight_mul_eq_sum_desc_local c hr hs ε]
    exact Finset.sum_congr rfl fun m hm =>
      ite_eq_left (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); omega)
  simp_rw [hpt]
  rw [integral_finsetSum _ fun m _ =>
    (integrable_poisson_descPow_local γ (r + s - m) (sq_nonneg (1 - ε))).const_mul _]
  simp_rw [integral_const_mul, integral_poisson_descPow_local γ _ (sq_nonneg (1 - ε))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : m ≤ min r s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hmr : m ≤ r := le_trans hm' (min_le_left _ _)
  have hms : m ≤ s := le_trans hm' (min_le_right _ _)
  have hexp : (γ : ℝ) * ((1 - ε) ^ 2 - 1) = -2 * ε * (γ : ℝ) + ε ^ 2 * (γ : ℝ) := by ring
  rw [hexp]
  have hp_ε : ε ^ (r + s) = ε ^ (r - m) * ε ^ (s - m) * (ε ^ 2) ^ m := by
    rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
  have hp_1m : (1 - ε) ^ (r + s - 2 * m) = (1 - ε) ^ (r - m) * (1 - ε) ^ (s - m) := by
    rw [← pow_add]; congr 1; omega
  have hp_γ : (γ : ℝ) ^ (r + s - m) = (γ : ℝ) ^ (r - m) * (γ : ℝ) ^ (s - m) * (γ : ℝ) ^ m := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [hp_ε, hp_1m, hp_γ]; simp only [mul_pow]; ring

open PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalIntegrals
  PhysProof.Pregeometry.SmearedCausalSetDAlembertian in
private theorem integral_three_poisson_binomWeight_local (α β γ : ℝ≥0) {k j : ℕ}
    (hk : k ≤ 3) (hj : j ≤ 3) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    let ξ₁ := ε * ((α : ℝ) + (γ : ℝ))
    let ξ₂ := ε * ((β : ℝ) + (γ : ℝ))
    let η := ε ^ 2 * (γ : ℝ)
    (∫ a : ℕ, (∫ b : ℕ, (∫ c : ℕ,
        binomWeight (a + c) k ε * binomWeight (b + c) j ε
      ∂poissonMeasure γ) ∂poissonMeasure β) ∂poissonMeasure α) =
      Real.exp (-ξ₁ - ξ₂ + η) *
        ∑ m ∈ Finset.range (min k j + 1),
          if m ≤ k ∧ m ≤ j then
            (ξ₁ - η) ^ (k - m) / ((k - m).factorial : ℝ) *
            ((ξ₂ - η) ^ (j - m) / ((j - m).factorial : ℝ)) *
            (η ^ m / (m.factorial : ℝ))
          else 0 := by
  dsimp only
  rw [Finset.sum_congr rfl fun m hm =>
    ite_eq_left (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); omega)]
  have hbw_add : ∀ a c k, binomWeight (a + c) k ε =
      ∑ r ∈ Finset.range (k + 1), binomWeight a (k - r) ε * binomWeight c r ε := fun a c k => by
    rw [binomWeight_add_local]
    exact Finset.sum_congr rfl fun r hr => ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
  have hbw_le : ∀ (n p : ℕ), |binomWeight n p ε| ≤ 1 := fun n p => by
    rw [abs_of_nonneg (binomWeight_nonneg hε0 hε1)]; exact binomWeight_le_one hε0 hε1
  have hinner : ∀ a b : ℕ,
      (∫ c : ℕ, binomWeight (a + c) k ε * binomWeight (b + c) j ε ∂poissonMeasure γ) =
      ∑ r ∈ Finset.range (k + 1), ∑ s ∈ Finset.range (j + 1),
        binomWeight a (k - r) ε * binomWeight b (j - s) ε *
          (∫ c : ℕ, binomWeight c r ε * binomWeight c s ε ∂poissonMeasure γ) := by
    intro a b
    have hpt : ∀ c : ℕ, binomWeight (a + c) k ε * binomWeight (b + c) j ε =
        ∑ r ∈ Finset.range (k + 1), ∑ s ∈ Finset.range (j + 1),
          (binomWeight a (k - r) ε * binomWeight b (j - s) ε) *
            (binomWeight c r ε * binomWeight c s ε) := fun c => by
      rw [hbw_add a c k, hbw_add b c j, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    simp_rw [hpt]
    have hint_c : ∀ r s : ℕ, Integrable (fun c : ℕ =>
        (binomWeight a (k - r) ε * binomWeight b (j - s) ε) *
          (binomWeight c r ε * binomWeight c s ε)) (poissonMeasure γ) := fun r s =>
      Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun c => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
          have h1 : |binomWeight a (k - r) ε| * |binomWeight b (j - s) ε| ≤ 1 := by
            simpa using mul_le_mul (hbw_le a (k - r)) (hbw_le b (j - s)) (abs_nonneg _) zero_le_one
          have h2 : |binomWeight c r ε| * |binomWeight c s ε| ≤ 1 := by
            simpa using mul_le_mul (hbw_le c r) (hbw_le c s) (abs_nonneg _) zero_le_one
          simpa using mul_le_mul h1 h2 (by positivity) zero_le_one)
    rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ => hint_c r s]
    exact Finset.sum_congr rfl fun r _ => by
      rw [integral_finsetSum _ fun s _ => hint_c r s]
      exact Finset.sum_congr rfl fun s _ => integral_const_mul _ _
  simp_rw [hinner]
  have hint_b : ∀ (a r s : ℕ), Integrable (fun b : ℕ =>
      binomWeight a (k - r) ε * binomWeight b (j - s) ε *
        (∫ c : ℕ, binomWeight c r ε * binomWeight c s ε ∂poissonMeasure γ))
      (poissonMeasure β) := fun a r s =>
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable
      (|binomWeight a (k - r) ε| *
        |∫ c : ℕ, binomWeight c r ε * binomWeight c s ε ∂poissonMeasure γ|)
      (Filter.Eventually.of_forall fun b => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left (hbw_le b (j - s)) (abs_nonneg _)).trans_eq (mul_one _))
          (abs_nonneg _))
  have hmid : ∀ a : ℕ,
      (∫ b : ℕ, ∑ r ∈ Finset.range (k + 1), ∑ s ∈ Finset.range (j + 1),
          binomWeight a (k - r) ε * binomWeight b (j - s) ε *
            (∫ c : ℕ, binomWeight c r ε * binomWeight c s ε ∂poissonMeasure γ)
        ∂poissonMeasure β) =
      ∑ r ∈ Finset.range (k + 1), ∑ s ∈ Finset.range (j + 1),
        binomWeight a (k - r) ε *
          ((ε * (β : ℝ)) ^ (j - s) / ((j - s).factorial : ℝ) * Real.exp (-(ε * (β : ℝ)))) *
          (∫ c : ℕ, binomWeight c r ε * binomWeight c s ε ∂poissonMeasure γ) := by
    intro a
    rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ => hint_b a r s]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [integral_finsetSum _ fun s _ => hint_b a r s]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hrew : (fun b : ℕ => binomWeight a (k - r) ε * binomWeight b (j - s) ε *
        (∫ c : ℕ, binomWeight c r ε * binomWeight c s ε ∂poissonMeasure γ)) =
        fun b => (binomWeight a (k - r) ε *
          (∫ c : ℕ, binomWeight c r ε * binomWeight c s ε ∂poissonMeasure γ)) *
          binomWeight b (j - s) ε := by funext b; ring
    rw [hrew, integral_const_mul, integral_poisson_binomWeight β (j - s) hε0 hε1]; ring
  simp_rw [hmid]
  have hint_a : ∀ (r s : ℕ), Integrable (fun a : ℕ =>
      binomWeight a (k - r) ε *
        ((ε * (β : ℝ)) ^ (j - s) / ((j - s).factorial : ℝ) * Real.exp (-(ε * (β : ℝ)))) *
        (∫ c : ℕ, binomWeight c r ε * binomWeight c s ε ∂poissonMeasure γ))
      (poissonMeasure α) := fun r s =>
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable
      (|((ε * (β : ℝ)) ^ (j - s) / ((j - s).factorial : ℝ) * Real.exp (-(ε * (β : ℝ)))) *
        (∫ c : ℕ, binomWeight c r ε * binomWeight c s ε ∂poissonMeasure γ)|)
      (Filter.Eventually.of_forall fun a => by
        rw [Real.norm_eq_abs, mul_assoc, abs_mul]
        exact (mul_le_mul_of_nonneg_right (hbw_le a (k - r)) (abs_nonneg _)).trans_eq (one_mul _))
  rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ => hint_a r s]
  have houter : ∀ r ∈ Finset.range (k + 1),
      (∫ a : ℕ, ∑ s ∈ Finset.range (j + 1),
          binomWeight a (k - r) ε *
            ((ε * (β : ℝ)) ^ (j - s) / ((j - s).factorial : ℝ) * Real.exp (-(ε * (β : ℝ)))) *
            (∫ c : ℕ, binomWeight c r ε * binomWeight c s ε ∂poissonMeasure γ)
        ∂poissonMeasure α) =
      ∑ s ∈ Finset.range (j + 1),
        ((ε * (α : ℝ)) ^ (k - r) / ((k - r).factorial : ℝ) * Real.exp (-(ε * (α : ℝ)))) *
        ((ε * (β : ℝ)) ^ (j - s) / ((j - s).factorial : ℝ) * Real.exp (-(ε * (β : ℝ)))) *
        (Real.exp (-2 * ε * (γ : ℝ) + ε ^ 2 * (γ : ℝ)) *
          ∑ m ∈ Finset.range (min r s + 1),
            (ε * (γ : ℝ) * (1 - ε)) ^ (r - m) / ((r - m).factorial : ℝ) *
            ((ε * (γ : ℝ) * (1 - ε)) ^ (s - m) / ((s - m).factorial : ℝ)) *
            ((ε ^ 2 * (γ : ℝ)) ^ m / (m.factorial : ℝ))) := by
    intro r hr'
    have hr3 : r ≤ 3 := by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr'); omega
    rw [integral_finsetSum _ fun s _ => hint_a r s]
    refine Finset.sum_congr rfl fun s hs' => ?_
    have hs3 : s ≤ 3 := by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs'); omega
    rw [integral_mul_const, integral_mul_const,
      integral_poisson_binomWeight α (k - r) hε0 hε1,
      integral_poisson_binomWeight_mul_local γ hr3 hs3 ε]
    congr 2
    exact Finset.sum_congr rfl fun m hm =>
      ite_eq_left (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); omega)
  rw [Finset.sum_congr rfl houter]
  have hexp_all : Real.exp (-(ε * (α : ℝ))) * Real.exp (-(ε * (β : ℝ))) *
      Real.exp (-2 * ε * (γ : ℝ) + ε ^ 2 * (γ : ℝ)) =
      Real.exp (-(ε * ((α : ℝ) + (γ : ℝ))) - ε * ((β : ℝ) + (γ : ℝ)) + ε ^ 2 * (γ : ℝ)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hsum_eq : (∑ r ∈ Finset.range (k + 1), ∑ s ∈ Finset.range (j + 1),
      ((ε * (α : ℝ)) ^ (k - r) / ((k - r).factorial : ℝ) * Real.exp (-(ε * (α : ℝ)))) *
      ((ε * (β : ℝ)) ^ (j - s) / ((j - s).factorial : ℝ) * Real.exp (-(ε * (β : ℝ)))) *
      (Real.exp (-2 * ε * (γ : ℝ) + ε ^ 2 * (γ : ℝ)) *
        ∑ m ∈ Finset.range (min r s + 1),
          (ε * (γ : ℝ) * (1 - ε)) ^ (r - m) / ((r - m).factorial : ℝ) *
          ((ε * (γ : ℝ) * (1 - ε)) ^ (s - m) / ((s - m).factorial : ℝ)) *
          ((ε ^ 2 * (γ : ℝ)) ^ m / (m.factorial : ℝ)))) =
      Real.exp (-(ε * ((α : ℝ) + (γ : ℝ))) - ε * ((β : ℝ) + (γ : ℝ)) + ε ^ 2 * (γ : ℝ)) *
        ∑ r ∈ Finset.range (k + 1), ∑ s ∈ Finset.range (j + 1),
          ((ε * (α : ℝ)) ^ (k - r) / ((k - r).factorial : ℝ) *
          ((ε * (β : ℝ)) ^ (j - s) / ((j - s).factorial : ℝ)) *
          ∑ m ∈ Finset.range (min r s + 1),
            (ε * (γ : ℝ) * (1 - ε)) ^ (r - m) / ((r - m).factorial : ℝ) *
            ((ε * (γ : ℝ) * (1 - ε)) ^ (s - m) / ((s - m).factorial : ℝ)) *
            ((ε ^ 2 * (γ : ℝ)) ^ m / (m.factorial : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [← hexp_all]; ring
  rw [hsum_eq]; congr 1
  interval_cases k <;> interval_cases j <;>
    simp only [min_self,
      show min 0 1 = 0 by omega, show min 0 2 = 0 by omega, show min 0 3 = 0 by omega,
      show min 1 0 = 0 by omega, show min 1 2 = 1 by omega, show min 1 3 = 1 by omega,
      show min 2 0 = 0 by omega, show min 2 1 = 1 by omega, show min 2 3 = 2 by omega,
      show min 3 0 = 0 by omega, show min 3 1 = 1 by omega, show min 3 2 = 2 by omega,
      Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] <;>
    norm_num <;> ring

private theorem pow_div_factorial_mul_exp_neg_le_local {b : ℝ} (hb : 0 < b) (k : ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    x ^ k / (k.factorial : ℝ) * Real.exp (-(b * x)) ≤ b⁻¹ ^ k := by
  have h1 : (b * x) ^ k / (k.factorial : ℝ) ≤ Real.exp (b * x) :=
    Real.pow_div_factorial_le_exp (b * x) (mul_nonneg hb.le hx) k
  have hmul : (b * x) ^ k / (k.factorial : ℝ) * Real.exp (-(b * x)) ≤ 1 := by
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(b * x))).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
  have heq : x ^ k / (k.factorial : ℝ) * Real.exp (-(b * x)) =
      b⁻¹ ^ k * ((b * x) ^ k / (k.factorial : ℝ) * Real.exp (-(b * x))) := by
    rw [mul_pow, inv_pow]; field_simp [pow_ne_zero k hb.ne']
  rw [heq]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hmul (pow_nonneg (inv_nonneg.mpr hb.le) k)

open PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalIntegrals
  PhysProof.Pregeometry.SmearedCausalSetDAlembertian in
private theorem bd4SmearWeight_eq_sum_local (ε : ℝ) (n : ℕ) :
    bd4SmearWeight ε n = ∑ k ∈ Finset.range 4,
      (if k = 0 then (1 : ℝ) else if k = 1 then -9 else if k = 2 then 16
        else if k = 3 then -8 else 0) * binomWeight n k ε := by
  simp only [bd4SmearWeight, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num; ring

open PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalIntegrals
  PhysProof.Pregeometry.SmearedCausalSetDAlembertian in
private theorem bd4SmearWeight_succ_sub_eq_sum_local (n : ℕ) (ε : ℝ) :
    bd4SmearWeight ε (n + 1) - bd4SmearWeight ε n =
      ε * ∑ k ∈ Finset.range 4,
        (if k = 0 then (-10 : ℝ) else if k = 1 then 25 else if k = 2 then -24
          else if k = 3 then 8 else 0) * binomWeight n k ε := by
  rw [bd4SmearWeight_succ_sub_local]
  congr 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num; ring

private theorem layerKernel_eq_sum_bd4CoeffL (ξ : ℝ) :
    layerKernel ξ =
      ∑ k ∈ Finset.range 4,
        (if k = 0 then (1 : ℝ) else if k = 1 then -9 else if k = 2 then 16
          else if k = 3 then -8 else 0) * (ξ ^ k / (k.factorial : ℝ) * Real.exp (-ξ)) := by
  simp only [layerKernel, layerPolynomial, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.factorial]; norm_num; ring

open PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalIntegrals
  PhysProof.Pregeometry.SmearedCausalSetDAlembertian in
private theorem diag_binomWeight_mul_bound_local (lam : ℝ≥0) {r s : ℕ} (hr : r ≤ 3) (hs : s ≤ 3)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    |∫ c : ℕ, binomWeight c r ε * binomWeight c s ε ∂poissonMeasure lam| ≤
      (∑ m ∈ Finset.range (min r s + 1),
        if m ≤ s then
          (Nat.choose r m : ℝ) * ((8 / 3 : ℝ) ^ r * (8 / 3 : ℝ) ^ (s - m))
        else 0) *
      Real.exp (-(ε * (lam : ℝ) / 4)) := by
  rw [Finset.sum_congr rfl fun m hm =>
    ite_eq_left (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); omega)]
  rw [integral_poisson_binomWeight_mul_local lam hr hs ε,
    Finset.sum_congr rfl fun m hm =>
      ite_eq_left (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); omega)]
  set ξ := ε * (lam : ℝ)
  have hξ0 : 0 ≤ ξ := mul_nonneg hε0 lam.coe_nonneg
  have hexp_le : Real.exp (-2 * ε * (lam : ℝ) + ε ^ 2 * (lam : ℝ)) ≤
      Real.exp (-(3 / 8 * ξ)) * Real.exp (-(3 / 8 * ξ)) * Real.exp (-(ξ / 4)) := by
    rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hε2 : ε ^ 2 * (lam : ℝ) ≤ ε * (lam : ℝ) :=
      mul_le_mul_of_nonneg_right (by nlinarith) lam.coe_nonneg
    dsimp only [ξ]; linarith
  have hsum_nn : 0 ≤ ∑ m ∈ Finset.range (min r s + 1),
      (ε * (lam : ℝ) * (1 - ε)) ^ (r - m) / ((r - m).factorial : ℝ) *
      ((ε * (lam : ℝ) * (1 - ε)) ^ (s - m) / ((s - m).factorial : ℝ)) *
      ((ε ^ 2 * (lam : ℝ)) ^ m / (m.factorial : ℝ)) :=
    Finset.sum_nonneg fun _ _ => by have : 0 ≤ 1 - ε := sub_nonneg.mpr hε1; positivity
  rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hsum_nn]
  calc
    _ ≤ (Real.exp (-(3 / 8 * ξ)) * Real.exp (-(3 / 8 * ξ)) * Real.exp (-(ξ / 4))) * _ :=
          mul_le_mul_of_nonneg_right hexp_le hsum_nn
    _ = (∑ m ∈ Finset.range (min r s + 1),
          ((ε * (lam : ℝ) * (1 - ε)) ^ (r - m) / ((r - m).factorial : ℝ) *
            ((ε ^ 2 * (lam : ℝ)) ^ m / (m.factorial : ℝ)) * Real.exp (-(3 / 8 * ξ))) *
          ((ε * (lam : ℝ) * (1 - ε)) ^ (s - m) / ((s - m).factorial : ℝ) *
            Real.exp (-(3 / 8 * ξ)))) * Real.exp (-(ξ / 4)) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun m hm => ?_) (Real.exp_pos _).le
          have h1m0 : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
          have hm' : m ≤ min r s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          have hmr : m ≤ r := le_trans hm' (min_le_left _ _)
          have hξ1m : ε * (lam : ℝ) * (1 - ε) ≤ ξ := by dsimp only [ξ]; nlinarith
          have hξe : ε ^ 2 * (lam : ℝ) ≤ ξ := by dsimp only [ξ]; nlinarith
          have hpow1 : (ε * (lam : ℝ) * (1 - ε)) ^ (r - m) * (ε ^ 2 * (lam : ℝ)) ^ m ≤ ξ ^ r := by
            calc
              _ ≤ ξ ^ (r - m) * ξ ^ m := mul_le_mul (pow_le_pow_left₀ (by positivity) hξ1m _)
                    (pow_le_pow_left₀ (by positivity) hξe _) (by positivity) (by positivity)
              _ = ξ ^ r := by rw [← pow_add, Nat.sub_add_cancel hmr]
          have hfac_eq : (1 : ℝ) / (((r - m).factorial : ℝ) * (m.factorial : ℝ)) =
              (Nat.choose r m : ℝ) / (r.factorial : ℝ) := by
            have hcast : (r.choose m : ℝ) * (m.factorial : ℝ) * ((r - m).factorial : ℝ) =
                (r.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmr
            rw [div_eq_div_iff (by positivity) (by positivity)]; linarith
          have hb1 := pow_div_factorial_mul_exp_neg_le_local (b := 3 / 8) (by norm_num) r hξ0
          have hb2 := pow_div_factorial_mul_exp_neg_le_local (b := 3 / 8) (by norm_num) (s - m) hξ0
          rw [show (3 / 8 : ℝ)⁻¹ = 8 / 3 by norm_num] at hb1 hb2
          have hA : (ε * (lam : ℝ) * (1 - ε)) ^ (r - m) / ((r - m).factorial : ℝ) *
              ((ε ^ 2 * (lam : ℝ)) ^ m / (m.factorial : ℝ)) * Real.exp (-(3 / 8 * ξ)) ≤
              (Nat.choose r m : ℝ) * (8 / 3 : ℝ) ^ r := by
            have hrew : (ε * (lam : ℝ) * (1 - ε)) ^ (r - m) / ((r - m).factorial : ℝ) *
                ((ε ^ 2 * (lam : ℝ)) ^ m / (m.factorial : ℝ)) * Real.exp (-(3 / 8 * ξ)) =
                ((ε * (lam : ℝ) * (1 - ε)) ^ (r - m) * (ε ^ 2 * (lam : ℝ)) ^ m) *
                  (1 / (((r - m).factorial : ℝ) * (m.factorial : ℝ))) *
                  Real.exp (-(3 / 8 * ξ)) := by ring
            rw [hrew, hfac_eq]
            calc
              _ ≤ ξ ^ r * ((Nat.choose r m : ℝ) / (r.factorial : ℝ)) * Real.exp (-(3 / 8 * ξ)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow1 (by positivity))
                  (Real.exp_pos _).le
              _ = (Nat.choose r m : ℝ) * (ξ ^ r / (r.factorial : ℝ) * Real.exp (-(3 / 8 * ξ))) :=
                by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left hb1 (Nat.cast_nonneg _)
          have hB : (ε * (lam : ℝ) * (1 - ε)) ^ (s - m) / ((s - m).factorial : ℝ) *
              Real.exp (-(3 / 8 * ξ)) ≤ (8 / 3 : ℝ) ^ (s - m) := by
            calc
              _ ≤ ξ ^ (s - m) / ((s - m).factorial : ℝ) * Real.exp (-(3 / 8 * ξ)) :=
                mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hξ1m _)
                    (by positivity)) (Real.exp_pos _).le
              _ ≤ _ := hb2
          have hmul := mul_le_mul hA hB (by positivity) (by positivity)
          exact hmul.trans (le_of_eq (by ring))

open PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalIntegrals
  PhysProof.Pregeometry.SmearedCausalSetDAlembertian in
private theorem diag_bd4_bound_local (lam : ℝ≥0) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (∫ n : ℕ, (bd4SmearWeight ε n) ^ 2 ∂poissonMeasure lam) ≤
      200000 * Real.exp (-(ε * (lam : ℝ) / 4)) := by
  let bd4CoeffL : ℕ → ℝ := fun k =>
    if k = 0 then (1 : ℝ) else if k = 1 then -9 else if k = 2 then 16
    else if k = 3 then -8 else 0
  have hsq : ∀ n : ℕ, (bd4SmearWeight ε n) ^ 2 =
      ∑ r ∈ Finset.range 4, ∑ s ∈ Finset.range 4,
        (bd4CoeffL r * bd4CoeffL s) * (binomWeight n r ε * binomWeight n s ε) := fun n => by
    dsimp only [bd4CoeffL]
    rw [bd4SmearWeight_eq_sum_local, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hsq]
  have hint : ∀ r s : ℕ, Integrable (fun n : ℕ =>
      (bd4CoeffL r * bd4CoeffL s) * (binomWeight n r ε * binomWeight n s ε))
      (poissonMeasure lam) := fun r s =>
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable
      (|bd4CoeffL r * bd4CoeffL s|) (Filter.Eventually.of_forall fun n => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul (binomWeight n r ε)]
        have h1 : |binomWeight n r ε| ≤ 1 := by
          rw [abs_of_nonneg (binomWeight_nonneg hε0 hε1)]; exact binomWeight_le_one hε0 hε1
        have h2 : |binomWeight n s ε| ≤ 1 := by
          rw [abs_of_nonneg (binomWeight_nonneg hε0 hε1)]; exact binomWeight_le_one hε0 hε1
        have h12 : |binomWeight n r ε| * |binomWeight n s ε| ≤ 1 :=
          (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
        exact (mul_le_mul_of_nonneg_left h12
          (abs_nonneg (bd4CoeffL r * bd4CoeffL s))).trans_eq (mul_one _))
  rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ => hint r s]
  refine (le_abs_self _).trans ?_
  calc
    |∑ r ∈ Finset.range 4, _|
        ≤ ∑ r ∈ Finset.range 4, ∑ s ∈ Finset.range 4,
          (|bd4CoeffL r| * |bd4CoeffL s| *
            (∑ m ∈ Finset.range (min r s + 1),
              (Nat.choose r m : ℝ) * ((8 / 3 : ℝ) ^ r * (8 / 3 : ℝ) ^ (s - m)))) *
          Real.exp (-(ε * (lam : ℝ) / 4)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr => ?_)
          rw [integral_finsetSum _ fun s _ => hint r s]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs => ?_)
          rw [integral_const_mul, abs_mul, abs_mul]
          have hd := diag_binomWeight_mul_bound_local lam (r := r) (s := s)
            (by have := Finset.mem_range.mp hr; omega)
            (by have := Finset.mem_range.mp hs; omega) hε0 hε1
          rw [Finset.sum_congr rfl fun m hm =>
            ite_eq_left (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); omega)] at hd
          have hmul := mul_le_mul_of_nonneg_left hd
            (mul_nonneg (abs_nonneg (bd4CoeffL r)) (abs_nonneg (bd4CoeffL s)))
          linarith
    _ = (∑ r ∈ Finset.range 4, ∑ s ∈ Finset.range 4,
          |bd4CoeffL r| * |bd4CoeffL s| *
            ∑ m ∈ Finset.range (min r s + 1),
              (Nat.choose r m : ℝ) * ((8 / 3 : ℝ) ^ r * (8 / 3 : ℝ) ^ (s - m))) *
        Real.exp (-(ε * (lam : ℝ) / 4)) := by simp_rw [← Finset.sum_mul]
    _ ≤ 200000 * Real.exp (-(ε * (lam : ℝ) / 4)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          dsimp only [bd4CoeffL]; norm_num [Finset.sum_range_succ, Nat.choose]

private theorem sub_pow_abs_le_local {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (k' : ℕ) :
    |(x - y) ^ (k' + 1) - x ^ (k' + 1)| ≤ ((k' + 1 : ℕ) : ℝ) * y * x ^ k' := by
  have hx0 : 0 ≤ x := hy0.trans hyx
  have hxy0 : 0 ≤ x - y := sub_nonneg.mpr hyx
  have hle : (x - y) ^ (k' + 1) ≤ x ^ (k' + 1) := pow_le_pow_left₀ hxy0 (by linarith) (k' + 1)
  rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  have hgeom : x ^ (k' + 1) - (x - y) ^ (k' + 1) =
      y * ∑ i ∈ Finset.range (k' + 1), x ^ i * (x - y) ^ (k' - i) := by
    clear hle hy0 hyx hx0 hxy0
    induction k' with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, mul_add]
      have hsum_shift : ∑ i ∈ Finset.range (n + 1), x ^ i * (x - y) ^ (n + 1 - i) =
          (x - y) * ∑ i ∈ Finset.range (n + 1), x ^ i * (x - y) ^ (n - i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [show n + 1 - i = (n - i) + 1 by omega, pow_succ]; ring
      rw [hsum_shift]
      have h1 : y * ((x - y) * ∑ i ∈ Finset.range (n + 1), x ^ i * (x - y) ^ (n - i)) =
          (x - y) * (x ^ (n + 1) - (x - y) ^ (n + 1)) := by
        calc
          _ = (x - y) * (y * ∑ i ∈ Finset.range (n + 1), x ^ i * (x - y) ^ (n - i)) := by ring
          _ = _ := by rw [← ih]
      rw [h1]; ring
  rw [hgeom]
  have hsum_le : ∑ i ∈ Finset.range (k' + 1), x ^ i * (x - y) ^ (k' - i) ≤
      ((k' + 1 : ℕ) : ℝ) * x ^ k' := by
    calc
      _ ≤ ∑ _i ∈ Finset.range (k' + 1), x ^ k' := Finset.sum_le_sum fun i hi => by
            have hik : i ≤ k' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            calc
              _ ≤ x ^ i * x ^ (k' - i) := mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ hxy0 (by linarith) _) (pow_nonneg hx0 _)
              _ = x ^ k' := by rw [← pow_add, Nat.add_sub_of_le hik]
      _ = ((k' + 1 : ℕ) : ℝ) * x ^ k' := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_left hsum_le hy0
  linarith

private theorem exp_sub_one_le_mul_exp_local (t : ℝ) :
    Real.exp t - 1 ≤ t * Real.exp t := by
  have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos t).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  linarith

private theorem three_poisson_binomWeight_diff_main_eta {ξ₁ ξ₂ η : ℝ} (k j : ℕ)
    (hξ₁0 : 0 ≤ ξ₁) (hξ₂0 : 0 ≤ ξ₂) (hη0 : 0 ≤ η) (hη1 : η ≤ ξ₁) (hη2 : η ≤ ξ₂) :
    |Real.exp (-ξ₁ - ξ₂ + η) *
        ((ξ₁ - η) ^ k / (k.factorial : ℝ) * ((ξ₂ - η) ^ j / (j.factorial : ℝ))) -
      Real.exp (-ξ₁ - ξ₂) * (ξ₁ ^ k / (k.factorial : ℝ) * (ξ₂ ^ j / (j.factorial : ℝ)))| ≤
      η * ((4 : ℝ) ^ k * (4 : ℝ) ^ j +
        (if k = 0 then (0 : ℝ) else (4 : ℝ) ^ (k - 1)) * (4 : ℝ) ^ j +
        (4 : ℝ) ^ k * (if j = 0 then (0 : ℝ) else (4 : ℝ) ^ (j - 1))) *
      Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)) := by
  have hu10 : 0 ≤ ξ₁ - η := sub_nonneg.mpr hη1
  have hu20 : 0 ≤ ξ₂ - η := sub_nonneg.mpr hη2
  have hexp_half : Real.exp (-ξ₁ - ξ₂ + η) ≤ Real.exp (-(ξ₁ / 2)) * Real.exp (-(ξ₂ / 2)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hexp_split1 : Real.exp (-(ξ₁ / 2)) = Real.exp (-(1 / 4 * ξ₁)) * Real.exp (-(ξ₁ / 4)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_split2 : Real.exp (-(ξ₂ / 2)) = Real.exp (-(1 / 4 * ξ₂)) * Real.exp (-(ξ₂ / 4)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hdecomp :
      Real.exp (-ξ₁ - ξ₂ + η) *
        ((ξ₁ - η) ^ k / (k.factorial : ℝ) * ((ξ₂ - η) ^ j / (j.factorial : ℝ))) -
      Real.exp (-ξ₁ - ξ₂) * (ξ₁ ^ k / (k.factorial : ℝ) * (ξ₂ ^ j / (j.factorial : ℝ))) =
      Real.exp (-ξ₁ - ξ₂) * (Real.exp η - 1) *
        ((ξ₁ - η) ^ k / (k.factorial : ℝ) * ((ξ₂ - η) ^ j / (j.factorial : ℝ))) +
      Real.exp (-ξ₁ - ξ₂) * (((ξ₁ - η) ^ k - ξ₁ ^ k) / (k.factorial : ℝ) *
        ((ξ₂ - η) ^ j / (j.factorial : ℝ))) +
      Real.exp (-ξ₁ - ξ₂) * ((ξ₁ ^ k / (k.factorial : ℝ)) *
        (((ξ₂ - η) ^ j - ξ₂ ^ j) / (j.factorial : ℝ))) := by
    rw [show -ξ₁ - ξ₂ + η = (-ξ₁ - ξ₂) + η by ring, Real.exp_add]; ring
  have hb1 := pow_div_factorial_mul_exp_neg_le_local (b := 1 / 4) (by norm_num) k hξ₁0
  have hb2 := pow_div_factorial_mul_exp_neg_le_local (b := 1 / 4) (by norm_num) j hξ₂0
  rw [show (1 / 4 : ℝ)⁻¹ = 4 by norm_num] at hb1 hb2
  have hpartA :
      |Real.exp (-ξ₁ - ξ₂) * (Real.exp η - 1) *
        ((ξ₁ - η) ^ k / (k.factorial : ℝ) * ((ξ₂ - η) ^ j / (j.factorial : ℝ)))| ≤
      η * ((4 : ℝ) ^ k * (4 : ℝ) ^ j) * Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)) := by
    have hnn : 0 ≤ Real.exp (-ξ₁ - ξ₂) * (Real.exp η - 1) *
        ((ξ₁ - η) ^ k / (k.factorial : ℝ) * ((ξ₂ - η) ^ j / (j.factorial : ℝ))) :=
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.one_le_exp hη0)))
        (by positivity)
    rw [abs_of_nonneg hnn]
    have he1 : Real.exp (-ξ₁ - ξ₂) * (Real.exp η - 1) ≤
        η * (Real.exp (-(ξ₁ / 2)) * Real.exp (-(ξ₂ / 2))) := by
      have h1 := mul_le_mul_of_nonneg_left (exp_sub_one_le_mul_exp_local η)
        (Real.exp_pos (-ξ₁ - ξ₂)).le
      have h2 : Real.exp (-ξ₁ - ξ₂) * (η * Real.exp η) = η * Real.exp (-ξ₁ - ξ₂ + η) := by
        rw [show -ξ₁ - ξ₂ + η = (-ξ₁ - ξ₂) + η by ring, Real.exp_add]; ring
      rw [h2] at h1; exact h1.trans (mul_le_mul_of_nonneg_left hexp_half hη0)
    calc
      _ ≤ η * (Real.exp (-(ξ₁ / 2)) * Real.exp (-(ξ₂ / 2))) *
            (ξ₁ ^ k / (k.factorial : ℝ) * (ξ₂ ^ j / (j.factorial : ℝ))) :=
            mul_le_mul he1
              (mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ hu10 (by linarith) k)
                (by positivity)) (div_le_div_of_nonneg_right (pow_le_pow_left₀ hu20 (by linarith) j)
                (by positivity)) (by positivity) (by positivity))
              (by positivity) (by positivity)
      _ = η * ((ξ₁ ^ k / (k.factorial : ℝ) * Real.exp (-(1 / 4 * ξ₁))) *
            (ξ₂ ^ j / (j.factorial : ℝ) * Real.exp (-(1 / 4 * ξ₂)))) *
            Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)) := by
            rw [hexp_split1, hexp_split2]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul hb1 hb2 (by positivity) (by positivity)) hη0)
            (Real.exp_pos _).le) (Real.exp_pos _).le
  have hpartB :
      |Real.exp (-ξ₁ - ξ₂) * (((ξ₁ - η) ^ k - ξ₁ ^ k) / (k.factorial : ℝ) *
        ((ξ₂ - η) ^ j / (j.factorial : ℝ)))| ≤
      η * ((if k = 0 then (0 : ℝ) else (4 : ℝ) ^ (k - 1)) * (4 : ℝ) ^ j) *
        Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)) := by
    rcases k with _ | k'
    · simp
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [abs_mul, abs_mul, abs_div, abs_of_pos (Real.exp_pos _),
        abs_of_pos (by positivity : 0 < ((k' + 1).factorial : ℝ)),
        abs_of_nonneg (by positivity : 0 ≤ (ξ₂ - η) ^ j / (j.factorial : ℝ))]
      have hexp_le : Real.exp (-ξ₁ - ξ₂) ≤ Real.exp (-(ξ₁ / 2)) * Real.exp (-(ξ₂ / 2)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      have hsub := sub_pow_abs_le_local hη0 hη1 k'
      have hb1' := pow_div_factorial_mul_exp_neg_le_local (b := 1 / 4) (by norm_num) k' hξ₁0
      rw [show (1 / 4 : ℝ)⁻¹ = 4 by norm_num] at hb1'
      calc
        _ ≤ (Real.exp (-(ξ₁ / 2)) * Real.exp (-(ξ₂ / 2))) *
            ((((k' + 1 : ℕ) : ℝ) * η * ξ₁ ^ k') / ((k' + 1).factorial : ℝ) *
              (ξ₂ ^ j / (j.factorial : ℝ))) :=
            mul_le_mul hexp_le
              (mul_le_mul (div_le_div_of_nonneg_right hsub (by positivity))
                (div_le_div_of_nonneg_right (pow_le_pow_left₀ hu20 (by linarith) j) (by positivity))
                (by positivity) (by positivity)) (by positivity) (by positivity)
        _ = η * ((ξ₁ ^ k' / (k'.factorial : ℝ) * Real.exp (-(1 / 4 * ξ₁))) *
              (ξ₂ ^ j / (j.factorial : ℝ) * Real.exp (-(1 / 4 * ξ₂)))) *
              Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)) := by
              rw [hexp_split1, hexp_split2, Nat.factorial_succ, Nat.cast_mul]
              have hne1 : ((k' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              have hne2 : (k'.factorial : ℝ) ≠ 0 := by positivity
              field_simp [hne1, hne2]
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (mul_le_mul hb1' hb2 (by positivity) (by positivity)) hη0)
              (Real.exp_pos _).le) (Real.exp_pos _).le
  have hpartC :
      |Real.exp (-ξ₁ - ξ₂) * ((ξ₁ ^ k / (k.factorial : ℝ)) *
        (((ξ₂ - η) ^ j - ξ₂ ^ j) / (j.factorial : ℝ)))| ≤
      η * ((4 : ℝ) ^ k * (if j = 0 then (0 : ℝ) else (4 : ℝ) ^ (j - 1))) *
        Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)) := by
    rcases j with _ | j'
    · simp
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (by positivity : 0 ≤ ξ₁ ^ k / (k.factorial : ℝ)),
        abs_div, abs_of_pos (by positivity : 0 < ((j' + 1).factorial : ℝ))]
      have hexp_le : Real.exp (-ξ₁ - ξ₂) ≤ Real.exp (-(ξ₁ / 2)) * Real.exp (-(ξ₂ / 2)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      have hsub := sub_pow_abs_le_local hη0 hη2 j'
      have hb2' := pow_div_factorial_mul_exp_neg_le_local (b := 1 / 4) (by norm_num) j' hξ₂0
      rw [show (1 / 4 : ℝ)⁻¹ = 4 by norm_num] at hb2'
      calc
        _ ≤ (Real.exp (-(ξ₁ / 2)) * Real.exp (-(ξ₂ / 2))) *
            ((ξ₁ ^ k / (k.factorial : ℝ)) *
              ((((j' + 1 : ℕ) : ℝ) * η * ξ₂ ^ j') / ((j' + 1).factorial : ℝ))) :=
            mul_le_mul hexp_le
              (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsub (by positivity))
                (by positivity)) (by positivity) (by positivity)
        _ = η * ((ξ₁ ^ k / (k.factorial : ℝ) * Real.exp (-(1 / 4 * ξ₁))) *
              (ξ₂ ^ j' / (j'.factorial : ℝ) * Real.exp (-(1 / 4 * ξ₂)))) *
              Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)) := by
              rw [hexp_split1, hexp_split2, Nat.factorial_succ, Nat.cast_mul]
              have hne1 : ((j' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              have hne2 : (j'.factorial : ℝ) ≠ 0 := by positivity
              field_simp [hne1, hne2]
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (mul_le_mul hb1 hb2' (by positivity) (by positivity)) hη0)
              (Real.exp_pos _).le) (Real.exp_pos _).le
  rw [hdecomp]
  have htri1 := abs_add_le
    (Real.exp (-ξ₁ - ξ₂) * (Real.exp η - 1) *
        ((ξ₁ - η) ^ k / (k.factorial : ℝ) * ((ξ₂ - η) ^ j / (j.factorial : ℝ))) +
      Real.exp (-ξ₁ - ξ₂) * (((ξ₁ - η) ^ k - ξ₁ ^ k) / (k.factorial : ℝ) *
        ((ξ₂ - η) ^ j / (j.factorial : ℝ))))
    (Real.exp (-ξ₁ - ξ₂) * ((ξ₁ ^ k / (k.factorial : ℝ)) *
      (((ξ₂ - η) ^ j - ξ₂ ^ j) / (j.factorial : ℝ))))
  have htri2 := abs_add_le
    (Real.exp (-ξ₁ - ξ₂) * (Real.exp η - 1) *
      ((ξ₁ - η) ^ k / (k.factorial : ℝ) * ((ξ₂ - η) ^ j / (j.factorial : ℝ))))
    (Real.exp (-ξ₁ - ξ₂) * (((ξ₁ - η) ^ k - ξ₁ ^ k) / (k.factorial : ℝ) *
      ((ξ₂ - η) ^ j / (j.factorial : ℝ))))
  linarith

private theorem three_poisson_binomWeight_diff_tail_eta {ξ₁ ξ₂ η : ℝ} (k j : ℕ)
    (hξ₁0 : 0 ≤ ξ₁) (hξ₂0 : 0 ≤ ξ₂) (hη0 : 0 ≤ η) (hη1 : η ≤ ξ₁) (hη2 : η ≤ ξ₂) :
    |Real.exp (-ξ₁ - ξ₂ + η) * ∑ m ∈ Finset.Ico 1 (min k j + 1),
        if m ≤ k ∧ m ≤ j then
          (ξ₁ - η) ^ (k - m) / ((k - m).factorial : ℝ) *
          ((ξ₂ - η) ^ (j - m) / ((j - m).factorial : ℝ)) *
          (η ^ m / (m.factorial : ℝ))
        else 0| ≤
      η * (∑ m ∈ Finset.Ico 1 (min k j + 1),
          if 1 ≤ k ∧ 1 ≤ m ∧ m ≤ j then
            (Nat.choose (k - 1) (m - 1) : ℝ) * (4 : ℝ) ^ (k - 1) * (4 : ℝ) ^ (j - m)
          else 0) *
        Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)) := by
  rw [Finset.sum_congr rfl fun m hm =>
      ite_eq_left (by rcases Finset.mem_Ico.mp hm with ⟨_, hlt⟩; omega),
    Finset.sum_congr rfl fun m hm =>
      ite_eq_left (by rcases Finset.mem_Ico.mp hm with ⟨h1, hlt⟩; omega)]
  have hu10 : 0 ≤ ξ₁ - η := sub_nonneg.mpr hη1
  have hu20 : 0 ≤ ξ₂ - η := sub_nonneg.mpr hη2
  have hexp_half : Real.exp (-ξ₁ - ξ₂ + η) ≤ Real.exp (-(ξ₁ / 2)) * Real.exp (-(ξ₂ / 2)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hexp_split1 : Real.exp (-(ξ₁ / 2)) = Real.exp (-(1 / 4 * ξ₁)) * Real.exp (-(ξ₁ / 4)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_split2 : Real.exp (-(ξ₂ / 2)) = Real.exp (-(1 / 4 * ξ₂)) * Real.exp (-(ξ₂ / 4)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hnn : 0 ≤ Real.exp (-ξ₁ - ξ₂ + η) * ∑ m ∈ Finset.Ico 1 (min k j + 1),
      (ξ₁ - η) ^ (k - m) / ((k - m).factorial : ℝ) *
      ((ξ₂ - η) ^ (j - m) / ((j - m).factorial : ℝ)) *
      (η ^ m / (m.factorial : ℝ)) :=
    mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => by positivity)
  rw [abs_of_nonneg hnn]
  calc
    _ ≤ (Real.exp (-(ξ₁ / 2)) * Real.exp (-(ξ₂ / 2))) * _ :=
          mul_le_mul_of_nonneg_right hexp_half (Finset.sum_nonneg fun _ _ => by positivity)
    _ = (∑ m ∈ Finset.Ico 1 (min k j + 1),
          ((ξ₁ - η) ^ (k - m) / ((k - m).factorial : ℝ) * (η ^ m / (m.factorial : ℝ)) *
            Real.exp (-(1 / 4 * ξ₁))) *
          ((ξ₂ - η) ^ (j - m) / ((j - m).factorial : ℝ) * Real.exp (-(1 / 4 * ξ₂)))) *
        Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)) := by
          rw [hexp_split1, hexp_split2, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by
          rw [Finset.mul_sum]
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun m hm => ?_)
              (Real.exp_pos _).le) (Real.exp_pos _).le
          rcases Finset.mem_Ico.mp hm with ⟨hm1, hm_lt⟩
          have hmk : m ≤ k := le_trans (Nat.lt_succ_iff.mp hm_lt) (min_le_left _ _)
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          have hm'k' : m' ≤ k' := by omega
          simp only [Nat.succ_sub_succ_eq_sub]
          have hpow1 : (ξ₁ - η) ^ (k' - m') * η ^ (m' + 1) ≤ η * ξ₁ ^ k' := by
            rw [pow_succ]
            calc
              (ξ₁ - η) ^ (k' - m') * (η ^ m' * η)
                  ≤ ξ₁ ^ (k' - m') * (ξ₁ ^ m' * η) :=
                    mul_le_mul (pow_le_pow_left₀ hu10 (by linarith) _)
                      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hη0 hη1 m') hη0)
                      (by positivity) (by positivity)
              _ = η * (ξ₁ ^ (k' - m') * ξ₁ ^ m') := by ring
              _ = η * ξ₁ ^ k' := by rw [← pow_add, Nat.sub_add_cancel hm'k']
          have hfac_le : (1 : ℝ) / (((k' - m').factorial : ℝ) * ((m' + 1).factorial : ℝ)) ≤
              (Nat.choose k' m' : ℝ) / (k'.factorial : ℝ) := by
            have h1 : (1 : ℝ) / (((k' - m').factorial : ℝ) * ((m' + 1).factorial : ℝ)) ≤
                1 / (((k' - m').factorial : ℝ) * (m'.factorial : ℝ)) :=
              one_div_le_one_div_of_le (by positivity)
                (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.factorial_le (Nat.le_succ m'))
                  (by positivity))
            have h2 : (1 : ℝ) / (((k' - m').factorial : ℝ) * (m'.factorial : ℝ)) =
                (Nat.choose k' m' : ℝ) / (k'.factorial : ℝ) := by
              have hcast : (k'.choose m' : ℝ) * (m'.factorial : ℝ) * ((k' - m').factorial : ℝ) =
                  (k'.factorial : ℝ) := by
                exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm'k'
              rw [div_eq_div_iff (by positivity) (by positivity)]; linarith
            linarith
          have hb1 := pow_div_factorial_mul_exp_neg_le_local (b := 1 / 4) (by norm_num) k' hξ₁0
          have hb2 := pow_div_factorial_mul_exp_neg_le_local (b := 1 / 4) (by norm_num)
            (j - (m' + 1)) hξ₂0
          rw [show (1 / 4 : ℝ)⁻¹ = 4 by norm_num] at hb1 hb2
          have hA : (ξ₁ - η) ^ (k' - m') / ((k' - m').factorial : ℝ) *
              (η ^ (m' + 1) / ((m' + 1).factorial : ℝ)) * Real.exp (-(1 / 4 * ξ₁)) ≤
              η * ((Nat.choose k' m' : ℝ) * (4 : ℝ) ^ k') := by
            have hrew : (ξ₁ - η) ^ (k' - m') / ((k' - m').factorial : ℝ) *
                (η ^ (m' + 1) / ((m' + 1).factorial : ℝ)) * Real.exp (-(1 / 4 * ξ₁)) =
                ((ξ₁ - η) ^ (k' - m') * η ^ (m' + 1)) *
                  (1 / (((k' - m').factorial : ℝ) * ((m' + 1).factorial : ℝ))) *
                  Real.exp (-(1 / 4 * ξ₁)) := by ring
            rw [hrew]
            calc
              _ ≤ (η * ξ₁ ^ k') * ((Nat.choose k' m' : ℝ) / (k'.factorial : ℝ)) *
                    Real.exp (-(1 / 4 * ξ₁)) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul hpow1 hfac_le (by positivity) (by positivity))
                  (Real.exp_pos _).le
              _ = η * ((Nat.choose k' m' : ℝ) *
                    (ξ₁ ^ k' / (k'.factorial : ℝ) * Real.exp (-(1 / 4 * ξ₁)))) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hb1 (Nat.cast_nonneg _)) hη0
          have hB : (ξ₂ - η) ^ (j - (m' + 1)) / ((j - (m' + 1)).factorial : ℝ) *
              Real.exp (-(1 / 4 * ξ₂)) ≤ (4 : ℝ) ^ (j - (m' + 1)) := by
            calc
              _ ≤ ξ₂ ^ (j - (m' + 1)) / ((j - (m' + 1)).factorial : ℝ) *
                    Real.exp (-(1 / 4 * ξ₂)) :=
                mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right (pow_le_pow_left₀ hu20 (by linarith) _)
                    (by positivity)) (Real.exp_pos _).le
              _ ≤ _ := hb2
          have hmul := mul_le_mul hA hB (by positivity) (by positivity)
          exact hmul.trans (le_of_eq (by simp only [Nat.sub_zero]; ring))

open PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalIntegrals
  PhysProof.Pregeometry.SmearedCausalSetDAlembertian in
private theorem three_poisson_binomWeight_abs_bound_local (α β γ : ℝ≥0) {k j : ℕ}
    (hk : k ≤ 3) (hj : j ≤ 3) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    let ξ₁ := ε * ((α : ℝ) + (γ : ℝ))
    let ξ₂ := ε * ((β : ℝ) + (γ : ℝ))
    |∫ a : ℕ, (∫ b : ℕ, (∫ c : ℕ,
        binomWeight (a + c) k ε * binomWeight (b + c) j ε
      ∂poissonMeasure γ) ∂poissonMeasure β) ∂poissonMeasure α| ≤
      (∑ m ∈ Finset.range (min k j + 1),
        if m ≤ j then
          (Nat.choose k m : ℝ) * (4 : ℝ) ^ k * (4 : ℝ) ^ (j - m)
        else 0) *
      Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)) := by
  dsimp only
  rw [Finset.sum_congr rfl fun m hm =>
    ite_eq_left (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); omega)]
  rw [integral_three_poisson_binomWeight_local α β γ hk hj hε0 hε1,
    Finset.sum_congr rfl fun m hm =>
      ite_eq_left (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); omega)]
  set ξ₁ := ε * ((α : ℝ) + (γ : ℝ))
  set ξ₂ := ε * ((β : ℝ) + (γ : ℝ))
  set η := ε ^ 2 * (γ : ℝ)
  have hξ₁0 : 0 ≤ ξ₁ := by positivity
  have hξ₂0 : 0 ≤ ξ₂ := by positivity
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ ξ₁ := by
    dsimp only [η, ξ₁]; have : (γ : ℝ) ≤ (α : ℝ) + (γ : ℝ) := le_add_of_nonneg_left α.coe_nonneg
    nlinarith [sq_nonneg ε]
  have hη2 : η ≤ ξ₂ := by
    dsimp only [η, ξ₂]; have : (γ : ℝ) ≤ (β : ℝ) + (γ : ℝ) := le_add_of_nonneg_left β.coe_nonneg
    nlinarith [sq_nonneg ε]
  have hu10 : 0 ≤ ξ₁ - η := sub_nonneg.mpr hη1
  have hu20 : 0 ≤ ξ₂ - η := sub_nonneg.mpr hη2
  have hexp_half : Real.exp (-ξ₁ - ξ₂ + η) ≤ Real.exp (-(ξ₁ / 2)) * Real.exp (-(ξ₂ / 2)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hexp_split1 : Real.exp (-(ξ₁ / 2)) = Real.exp (-(1 / 4 * ξ₁)) * Real.exp (-(ξ₁ / 4)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_split2 : Real.exp (-(ξ₂ / 2)) = Real.exp (-(1 / 4 * ξ₂)) * Real.exp (-(ξ₂ / 4)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hnn : 0 ≤ Real.exp (-ξ₁ - ξ₂ + η) * ∑ m ∈ Finset.range (min k j + 1),
      (ξ₁ - η) ^ (k - m) / ((k - m).factorial : ℝ) *
      ((ξ₂ - η) ^ (j - m) / ((j - m).factorial : ℝ)) *
      (η ^ m / (m.factorial : ℝ)) :=
    mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => by positivity)
  rw [abs_of_nonneg hnn]
  calc
    _ ≤ (Real.exp (-(ξ₁ / 2)) * Real.exp (-(ξ₂ / 2))) * _ :=
          mul_le_mul_of_nonneg_right hexp_half (Finset.sum_nonneg fun _ _ => by positivity)
    _ = (∑ m ∈ Finset.range (min k j + 1),
          ((ξ₁ - η) ^ (k - m) / ((k - m).factorial : ℝ) * (η ^ m / (m.factorial : ℝ)) *
            Real.exp (-(1 / 4 * ξ₁))) *
          ((ξ₂ - η) ^ (j - m) / ((j - m).factorial : ℝ) * Real.exp (-(1 / 4 * ξ₂)))) *
        Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)) := by
          rw [hexp_split1, hexp_split2, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun m hm => ?_)
              (Real.exp_pos _).le) (Real.exp_pos _).le
          have hmk : m ≤ k :=
            le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) (min_le_left _ _)
          have hpow1 : (ξ₁ - η) ^ (k - m) * η ^ m ≤ ξ₁ ^ k := by
            calc
              _ ≤ ξ₁ ^ (k - m) * ξ₁ ^ m := mul_le_mul (pow_le_pow_left₀ hu10 (by linarith) _)
                    (pow_le_pow_left₀ hη0 hη1 _) (by positivity) (by positivity)
              _ = ξ₁ ^ k := by rw [← pow_add, Nat.sub_add_cancel hmk]
          have hfac_eq : (1 : ℝ) / (((k - m).factorial : ℝ) * (m.factorial : ℝ)) =
              (Nat.choose k m : ℝ) / (k.factorial : ℝ) := by
            have hcast : (k.choose m : ℝ) * (m.factorial : ℝ) * ((k - m).factorial : ℝ) =
                (k.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmk
            rw [div_eq_div_iff (by positivity) (by positivity)]; linarith
          have hb1 := pow_div_factorial_mul_exp_neg_le_local (b := 1 / 4) (by norm_num) k hξ₁0
          have hb2 := pow_div_factorial_mul_exp_neg_le_local (b := 1 / 4) (by norm_num) (j - m) hξ₂0
          rw [show (1 / 4 : ℝ)⁻¹ = 4 by norm_num] at hb1 hb2
          have hA : (ξ₁ - η) ^ (k - m) / ((k - m).factorial : ℝ) * (η ^ m / (m.factorial : ℝ)) *
              Real.exp (-(1 / 4 * ξ₁)) ≤ (Nat.choose k m : ℝ) * (4 : ℝ) ^ k := by
            have hrew : (ξ₁ - η) ^ (k - m) / ((k - m).factorial : ℝ) * (η ^ m / (m.factorial : ℝ)) *
                Real.exp (-(1 / 4 * ξ₁)) = ((ξ₁ - η) ^ (k - m) * η ^ m) *
                  (1 / (((k - m).factorial : ℝ) * (m.factorial : ℝ))) *
                  Real.exp (-(1 / 4 * ξ₁)) := by ring
            rw [hrew, hfac_eq]
            calc
              _ ≤ ξ₁ ^ k * ((Nat.choose k m : ℝ) / (k.factorial : ℝ)) * Real.exp (-(1 / 4 * ξ₁)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow1 (by positivity))
                  (Real.exp_pos _).le
              _ = (Nat.choose k m : ℝ) * (ξ₁ ^ k / (k.factorial : ℝ) * Real.exp (-(1 / 4 * ξ₁))) :=
                by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left hb1 (Nat.cast_nonneg _)
          have hB : (ξ₂ - η) ^ (j - m) / ((j - m).factorial : ℝ) * Real.exp (-(1 / 4 * ξ₂)) ≤
              (4 : ℝ) ^ (j - m) := by
            calc
              _ ≤ ξ₂ ^ (j - m) / ((j - m).factorial : ℝ) * Real.exp (-(1 / 4 * ξ₂)) :=
                mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right (pow_le_pow_left₀ hu20 (by linarith) _)
                    (by positivity)) (Real.exp_pos _).le
              _ ≤ _ := hb2
          have hmul := mul_le_mul hA hB (by positivity) (by positivity)
          exact hmul

open PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalIntegrals
  PhysProof.Pregeometry.SmearedCausalSetDAlembertian in
private theorem integral_three_poisson_linear_combo_local (α β γ : ℝ≥0)
    (u v : ℕ → ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (∫ a : ℕ, (∫ b : ℕ, (∫ c : ℕ,
        (∑ k ∈ Finset.range 4, u k * binomWeight (a + c) k ε) *
        (∑ j ∈ Finset.range 4, v j * binomWeight (b + c) j ε)
      ∂poissonMeasure γ) ∂poissonMeasure β) ∂poissonMeasure α) =
      ∑ k ∈ Finset.range 4, ∑ j ∈ Finset.range 4, (u k * v j) *
        (∫ a : ℕ, (∫ b : ℕ, (∫ c : ℕ,
          binomWeight (a + c) k ε * binomWeight (b + c) j ε
        ∂poissonMeasure γ) ∂poissonMeasure β) ∂poissonMeasure α) := by
  have hbw_le : ∀ (n p : ℕ), |binomWeight n p ε| ≤ 1 := fun n p => by
    rw [abs_of_nonneg (binomWeight_nonneg hε0 hε1)]; exact binomWeight_le_one hε0 hε1
  have hpt : ∀ a b c : ℕ,
      (∑ k ∈ Finset.range 4, u k * binomWeight (a + c) k ε) *
      (∑ j ∈ Finset.range 4, v j * binomWeight (b + c) j ε) =
      ∑ k ∈ Finset.range 4, ∑ j ∈ Finset.range 4,
        (u k * v j) * (binomWeight (a + c) k ε * binomWeight (b + c) j ε) := fun _ _ _ => by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hpt]
  have hint_c : ∀ (a b k j : ℕ), Integrable (fun c : ℕ =>
      (u k * v j) * (binomWeight (a + c) k ε * binomWeight (b + c) j ε))
      (poissonMeasure γ) := fun a b k j =>
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (|u k * v j|)
      (Filter.Eventually.of_forall fun c => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul (binomWeight (a + c) k ε)]
        have h12 : |binomWeight (a + c) k ε| * |binomWeight (b + c) j ε| ≤ 1 :=
          (mul_le_mul (hbw_le _ _) (hbw_le _ _) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
        exact (mul_le_mul_of_nonneg_left h12 (abs_nonneg (u k * v j))).trans_eq (mul_one _))
  have hc_step : ∀ a b : ℕ,
      (∫ c : ℕ, ∑ k ∈ Finset.range 4, ∑ j ∈ Finset.range 4,
          (u k * v j) * (binomWeight (a + c) k ε * binomWeight (b + c) j ε)
        ∂poissonMeasure γ) =
      ∑ k ∈ Finset.range 4, ∑ j ∈ Finset.range 4, (u k * v j) *
        ∫ c : ℕ, binomWeight (a + c) k ε * binomWeight (b + c) j ε
          ∂poissonMeasure γ := fun a b => by
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ => hint_c a b k j]
    exact Finset.sum_congr rfl fun k _ => by
      rw [integral_finsetSum _ fun j _ => hint_c a b k j]
      exact Finset.sum_congr rfl fun _ _ => integral_const_mul _ _
  simp_rw [hc_step]
  have hbd_c : ∀ (a b k j : ℕ),
      |∫ c : ℕ, binomWeight (a + c) k ε * binomWeight (b + c) j ε ∂poissonMeasure γ| ≤ 1 :=
    fun a b k j => by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun c => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hbw_le _ _) (hbw_le _ _) (abs_nonneg _) zero_le_one).trans_eq
          (mul_one 1))).trans (by rw [probReal_univ, mul_one])
  have hint_b : ∀ (a k j : ℕ), Integrable (fun b : ℕ =>
      (u k * v j) * ∫ c : ℕ, binomWeight (a + c) k ε * binomWeight (b + c) j ε
        ∂poissonMeasure γ) (poissonMeasure β) := fun a k j =>
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (|u k * v j|)
      (Filter.Eventually.of_forall fun b => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul_of_nonneg_left (hbd_c a b k j)
          (abs_nonneg (u k * v j))).trans_eq (mul_one _))
  have hb_step : ∀ a : ℕ,
      (∫ b : ℕ, ∑ k ∈ Finset.range 4, ∑ j ∈ Finset.range 4, (u k * v j) *
          ∫ c : ℕ, binomWeight (a + c) k ε * binomWeight (b + c) j ε ∂poissonMeasure γ
        ∂poissonMeasure β) =
      ∑ k ∈ Finset.range 4, ∑ j ∈ Finset.range 4, (u k * v j) *
        ∫ b : ℕ, ∫ c : ℕ, binomWeight (a + c) k ε * binomWeight (b + c) j ε
          ∂poissonMeasure γ ∂poissonMeasure β := fun a => by
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ => hint_b a k j]
    exact Finset.sum_congr rfl fun k _ => by
      rw [integral_finsetSum _ fun j _ => hint_b a k j]
      exact Finset.sum_congr rfl fun _ _ => integral_const_mul _ _
  simp_rw [hb_step]
  have hbd_b : ∀ (a k j : ℕ),
      |∫ b : ℕ, ∫ c : ℕ, binomWeight (a + c) k ε * binomWeight (b + c) j ε
        ∂poissonMeasure γ ∂poissonMeasure β| ≤ 1 := fun a k j => by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun b => by
      rw [Real.norm_eq_abs]; exact hbd_c a b k j)).trans (by rw [probReal_univ, mul_one])
  have hint_a : ∀ (k j : ℕ), Integrable (fun a : ℕ =>
      (u k * v j) * ∫ b : ℕ, ∫ c : ℕ, binomWeight (a + c) k ε * binomWeight (b + c) j ε
        ∂poissonMeasure γ ∂poissonMeasure β) (poissonMeasure α) := fun k j =>
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (|u k * v j|)
      (Filter.Eventually.of_forall fun a => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul_of_nonneg_left (hbd_b a k j)
          (abs_nonneg (u k * v j))).trans_eq (mul_one _))
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ => hint_a k j]
  exact Finset.sum_congr rfl fun k _ => by
    rw [integral_finsetSum _ fun j _ => hint_a k j]
    exact Finset.sum_congr rfl fun _ _ => integral_const_mul _ _

open PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalIntegrals
  PhysProof.Pregeometry.SmearedCausalSetDAlembertian in
private theorem cov_bd4_case0_eta_bound (α β γ : ℝ≥0) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    let ξ₁ := ε * ((α : ℝ) + (γ : ℝ))
    let ξ₂ := ε * ((β : ℝ) + (γ : ℝ))
    let η := ε ^ 2 * (γ : ℝ)
    |(∫ a : ℕ, (∫ b : ℕ, (∫ c : ℕ,
        bd4SmearWeight ε (a + c) * bd4SmearWeight ε (b + c)
      ∂poissonMeasure γ) ∂poissonMeasure β) ∂poissonMeasure α) -
      layerKernel ξ₁ * layerKernel ξ₂| ≤
      1030000 * η * Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)) := by
  dsimp only
  let bd4CoeffL : ℕ → ℝ := fun k =>
    if k = 0 then (1 : ℝ) else if k = 1 then -9 else if k = 2 then 16
    else if k = 3 then -8 else 0
  let threePoissonTailEtaConst (k j : ℕ) : ℝ :=
    ∑ m ∈ Finset.Ico 1 (min k j + 1),
      (Nat.choose (k - 1) (m - 1) : ℝ) * (4 : ℝ) ^ (k - 1) * (4 : ℝ) ^ (j - m)
  set ξ₁ := ε * ((α : ℝ) + (γ : ℝ))
  set ξ₂ := ε * ((β : ℝ) + (γ : ℝ))
  set η := ε ^ 2 * (γ : ℝ)
  have hξ₁0 : 0 ≤ ξ₁ := by positivity
  have hξ₂0 : 0 ≤ ξ₂ := by positivity
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ ξ₁ := by
    dsimp only [η, ξ₁]; have : (γ : ℝ) ≤ (α : ℝ) + (γ : ℝ) := le_add_of_nonneg_left α.coe_nonneg
    nlinarith [sq_nonneg ε]
  have hη2 : η ≤ ξ₂ := by
    dsimp only [η, ξ₂]; have : (γ : ℝ) ≤ (β : ℝ) + (γ : ℝ) := le_add_of_nonneg_left β.coe_nonneg
    nlinarith [sq_nonneg ε]
  simp_rw [bd4SmearWeight_eq_sum_local]
  rw [integral_three_poisson_linear_combo_local α β γ bd4CoeffL bd4CoeffL hε0 hε1,
    layerKernel_eq_sum_bd4CoeffL ξ₁, layerKernel_eq_sum_bd4CoeffL ξ₂, Finset.sum_mul_sum]
  dsimp only [bd4CoeffL] at *
  have hrew : (∑ k ∈ Finset.range 4, ∑ j ∈ Finset.range 4, (bd4CoeffL k * bd4CoeffL j) *
        (∫ a : ℕ, ∫ b : ℕ, ∫ c : ℕ,
          binomWeight (a + c) k ε * binomWeight (b + c) j ε
          ∂poissonMeasure γ ∂poissonMeasure β ∂poissonMeasure α)) -
      (∑ k ∈ Finset.range 4, ∑ j ∈ Finset.range 4,
        (bd4CoeffL k * (ξ₁ ^ k / (k.factorial : ℝ) * Real.exp (-ξ₁))) *
        (bd4CoeffL j * (ξ₂ ^ j / (j.factorial : ℝ) * Real.exp (-ξ₂)))) =
      ∑ k ∈ Finset.range 4, ∑ j ∈ Finset.range 4, (bd4CoeffL k * bd4CoeffL j) *
        ((∫ a : ℕ, ∫ b : ℕ, ∫ c : ℕ,
          binomWeight (a + c) k ε * binomWeight (b + c) j ε
          ∂poissonMeasure γ ∂poissonMeasure β ∂poissonMeasure α) -
        (ξ₁ ^ k / (k.factorial : ℝ) * Real.exp (-ξ₁)) *
        (ξ₂ ^ j / (j.factorial : ℝ) * Real.exp (-ξ₂))) := by
    simp_rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hrew]
  have hkj : ∀ k ∈ Finset.range 4, ∀ j ∈ Finset.range 4,
      |(∫ a : ℕ, ∫ b : ℕ, ∫ c : ℕ,
          binomWeight (a + c) k ε * binomWeight (b + c) j ε
          ∂poissonMeasure γ ∂poissonMeasure β ∂poissonMeasure α) -
        (ξ₁ ^ k / (k.factorial : ℝ) * Real.exp (-ξ₁)) *
        (ξ₂ ^ j / (j.factorial : ℝ) * Real.exp (-ξ₂))| ≤
      η * ((4 : ℝ) ^ k * (4 : ℝ) ^ j +
        (if k = 0 then (0 : ℝ) else (4 : ℝ) ^ (k - 1)) * (4 : ℝ) ^ j +
        (4 : ℝ) ^ k * (if j = 0 then (0 : ℝ) else (4 : ℝ) ^ (j - 1)) +
        threePoissonTailEtaConst k j) *
      Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)) := by
    intro k hk j hj
    rw [integral_three_poisson_binomWeight_local α β γ
      (by have := Finset.mem_range.mp hk; omega) (by have := Finset.mem_range.mp hj; omega)
      hε0 hε1, Finset.sum_congr rfl fun m hm =>
        ite_eq_left (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); omega)]
    have hset : Finset.range (min k j + 1) = insert 0 (Finset.Ico 1 (min k j + 1)) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hset, Finset.sum_insert (by simp)]
    simp only [Nat.sub_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    rw [mul_add (Real.exp (-ξ₁ - ξ₂ + η))]
    have hprod_exp : (ξ₁ ^ k / (k.factorial : ℝ) * Real.exp (-ξ₁)) *
        (ξ₂ ^ j / (j.factorial : ℝ) * Real.exp (-ξ₂)) =
        Real.exp (-ξ₁ - ξ₂) * ((ξ₁ ^ k / (k.factorial : ℝ)) * (ξ₂ ^ j / (j.factorial : ℝ))) := by
      rw [show -ξ₁ - ξ₂ = -ξ₁ + -ξ₂ by ring, Real.exp_add]; ring
    rw [hprod_exp]
    have hmain := three_poisson_binomWeight_diff_main_eta k j hξ₁0 hξ₂0 hη0 hη1 hη2
    have htail := three_poisson_binomWeight_diff_tail_eta k j hξ₁0 hξ₂0 hη0 hη1 hη2
    rw [Finset.sum_congr rfl fun m hm =>
        ite_eq_left (by rcases Finset.mem_Ico.mp hm with ⟨_, hlt⟩; omega),
      Finset.sum_congr rfl fun m hm =>
        ite_eq_left (by rcases Finset.mem_Ico.mp hm with ⟨h1, hlt⟩; omega)] at htail
    have htri := abs_add_le
      (Real.exp (-ξ₁ - ξ₂ + η) *
          ((ξ₁ - η) ^ k / (k.factorial : ℝ) * ((ξ₂ - η) ^ j / (j.factorial : ℝ))) -
        Real.exp (-ξ₁ - ξ₂) * (ξ₁ ^ k / (k.factorial : ℝ) * (ξ₂ ^ j / (j.factorial : ℝ))))
      (Real.exp (-ξ₁ - ξ₂ + η) * ∑ m ∈ Finset.Ico 1 (min k j + 1),
        (ξ₁ - η) ^ (k - m) / ((k - m).factorial : ℝ) *
        ((ξ₂ - η) ^ (j - m) / ((j - m).factorial : ℝ)) *
        (η ^ m / (m.factorial : ℝ)))
    have hrew2 : Real.exp (-ξ₁ - ξ₂ + η) *
          ((ξ₁ - η) ^ k / (k.factorial : ℝ) * ((ξ₂ - η) ^ j / (j.factorial : ℝ))) +
        Real.exp (-ξ₁ - ξ₂ + η) * ∑ m ∈ Finset.Ico 1 (min k j + 1),
          (ξ₁ - η) ^ (k - m) / ((k - m).factorial : ℝ) *
          ((ξ₂ - η) ^ (j - m) / ((j - m).factorial : ℝ)) *
          (η ^ m / (m.factorial : ℝ)) -
        Real.exp (-ξ₁ - ξ₂) * (ξ₁ ^ k / (k.factorial : ℝ) * (ξ₂ ^ j / (j.factorial : ℝ))) =
        (Real.exp (-ξ₁ - ξ₂ + η) *
            ((ξ₁ - η) ^ k / (k.factorial : ℝ) * ((ξ₂ - η) ^ j / (j.factorial : ℝ))) -
          Real.exp (-ξ₁ - ξ₂) * (ξ₁ ^ k / (k.factorial : ℝ) * (ξ₂ ^ j / (j.factorial : ℝ)))) +
        Real.exp (-ξ₁ - ξ₂ + η) * ∑ m ∈ Finset.Ico 1 (min k j + 1),
          (ξ₁ - η) ^ (k - m) / ((k - m).factorial : ℝ) *
          ((ξ₂ - η) ^ (j - m) / ((j - m).factorial : ℝ)) *
          (η ^ m / (m.factorial : ℝ)) := by ring
    rw [hrew2]; linarith
  calc
    |∑ k ∈ Finset.range 4, ∑ j ∈ Finset.range 4, _|
        ≤ ∑ k ∈ Finset.range 4, ∑ j ∈ Finset.range 4,
          |bd4CoeffL k| * |bd4CoeffL j| *
            (η * ((4 : ℝ) ^ k * (4 : ℝ) ^ j +
              (if k = 0 then (0 : ℝ) else (4 : ℝ) ^ (k - 1)) * (4 : ℝ) ^ j +
              (4 : ℝ) ^ k * (if j = 0 then (0 : ℝ) else (4 : ℝ) ^ (j - 1)) +
              threePoissonTailEtaConst k j) *
            Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4))) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (hkj k hk j hj)
            (mul_nonneg (abs_nonneg (bd4CoeffL k)) (abs_nonneg (bd4CoeffL j)))
    _ = (∑ k ∈ Finset.range 4, ∑ j ∈ Finset.range 4,
          |bd4CoeffL k| * |bd4CoeffL j| *
            ((4 : ℝ) ^ k * (4 : ℝ) ^ j +
              (if k = 0 then (0 : ℝ) else (4 : ℝ) ^ (k - 1)) * (4 : ℝ) ^ j +
              (4 : ℝ) ^ k * (if j = 0 then (0 : ℝ) else (4 : ℝ) ^ (j - 1)) +
              threePoissonTailEtaConst k j)) *
        η * Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)) := by
          simp_rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ 1030000 * η * Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ?_ hη0) (Real.exp_pos _).le) (Real.exp_pos _).le
          dsimp only [threePoissonTailEtaConst, bd4CoeffL]
          norm_num [Finset.sum_range_succ, Finset.sum_Ico_succ_top, Finset.Ico_self,
            Finset.Ico_eq_empty_of_le, Nat.choose, min_def]

open PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalIntegrals
  PhysProof.Pregeometry.SmearedCausalSetDAlembertian in
private theorem cov_bd4_shift_extra_bound_local (α β γ : ℝ≥0) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    let ξ₁ := ε * ((α : ℝ) + (γ : ℝ))
    let ξ₂ := ε * ((β : ℝ) + (γ : ℝ))
    |∫ a : ℕ, (∫ b : ℕ, (∫ c : ℕ,
        (bd4SmearWeight ε (a + c + 1) - bd4SmearWeight ε (a + c)) * bd4SmearWeight ε (b + c)
      ∂poissonMeasure γ) ∂poissonMeasure β) ∂poissonMeasure α| ≤
      1800000 * ε * Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)) := by
  dsimp only
  let bd4CoeffL : ℕ → ℝ := fun k =>
    if k = 0 then (1 : ℝ) else if k = 1 then -9 else if k = 2 then 16
    else if k = 3 then -8 else 0
  let bd4DiffCoeffL : ℕ → ℝ := fun k =>
    if k = 0 then (-10 : ℝ) else if k = 1 then 25 else if k = 2 then -24
    else if k = 3 then 8 else 0
  set ξ₁ := ε * ((α : ℝ) + (γ : ℝ))
  set ξ₂ := ε * ((β : ℝ) + (γ : ℝ))
  simp_rw [bd4SmearWeight_succ_sub_eq_sum_local, bd4SmearWeight_eq_sum_local, mul_assoc,
    integral_const_mul]
  rw [integral_three_poisson_linear_combo_local α β γ bd4DiffCoeffL bd4CoeffL hε0 hε1,
    abs_mul, abs_of_nonneg hε0]
  calc
    ε * |∑ k ∈ Finset.range 4, ∑ j ∈ Finset.range 4, _|
        ≤ ε * ∑ k ∈ Finset.range 4, ∑ j ∈ Finset.range 4,
          |bd4DiffCoeffL k| * |bd4CoeffL j| *
            ((∑ m ∈ Finset.range (min k j + 1),
              (Nat.choose k m : ℝ) * (4 : ℝ) ^ k * (4 : ℝ) ^ (j - m)) *
            Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4))) := by
          refine mul_le_mul_of_nonneg_left ?_ hε0
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
          rw [abs_mul, abs_mul]
          have habs_kj := three_poisson_binomWeight_abs_bound_local α β γ (k := k) (j := j)
              (by have := Finset.mem_range.mp hk; omega)
              (by have := Finset.mem_range.mp hj; omega) hε0 hε1
          rw [Finset.sum_congr rfl fun m hm =>
            ite_eq_left (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); omega)] at habs_kj
          exact mul_le_mul_of_nonneg_left habs_kj
            (mul_nonneg (abs_nonneg (bd4DiffCoeffL k)) (abs_nonneg (bd4CoeffL j)))
    _ = (∑ k ∈ Finset.range 4, ∑ j ∈ Finset.range 4,
          |bd4DiffCoeffL k| * |bd4CoeffL j| *
            ∑ m ∈ Finset.range (min k j + 1),
              (Nat.choose k m : ℝ) * (4 : ℝ) ^ k * (4 : ℝ) ^ (j - m)) *
        ε * Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)) := by
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ 1800000 * ε * Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ?_ hε0) (Real.exp_pos _).le) (Real.exp_pos _).le
          dsimp only [bd4DiffCoeffL, bd4CoeffL]
          norm_num [Finset.sum_range_succ, Nat.choose, min_def]
    _ = _ := by ring

open PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalIntegrals
  PhysProof.Pregeometry.SmearedCausalSetDAlembertian in
private theorem exists_measurable_bd4SmearWeight_sq_closed_local {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∃ f : ℝ → ℝ, Measurable f ∧
      ∀ lam : ℝ≥0, (∫ n : ℕ, (bd4SmearWeight ε n) ^ 2 ∂poissonMeasure lam) = f (ε * (lam : ℝ)) := by
  let bd4CoeffL : ℕ → ℝ := fun k =>
    if k = 0 then (1 : ℝ) else if k = 1 then -9 else if k = 2 then 16
    else if k = 3 then -8 else 0
  let f : ℝ → ℝ := fun ξ =>
    ∑ r' ∈ Finset.range 4, ∑ s' ∈ Finset.range 4,
      (bd4CoeffL r' * bd4CoeffL s') *
        (Real.exp (-2 * ξ + ε * ξ) *
          ∑ m' ∈ Finset.range (min r' s' + 1),
            (ξ * (1 - ε)) ^ (r' - m') / ((r' - m').factorial : ℝ) *
            ((ξ * (1 - ε)) ^ (s' - m') / ((s' - m').factorial : ℝ)) *
            ((ε * ξ) ^ m' / (m'.factorial : ℝ)))
  refine ⟨f, ?_, fun lam => ?_⟩
  · refine Finset.measurable_sum _ fun r' _ => Finset.measurable_sum _ fun s' _ => ?_
    have hms : Measurable fun ξ : ℝ => ∑ m' ∈ Finset.range (min r' s' + 1),
        (ξ * (1 - ε)) ^ (r' - m') / ((r' - m').factorial : ℝ) *
        ((ξ * (1 - ε)) ^ (s' - m') / ((s' - m').factorial : ℝ)) *
        ((ε * ξ) ^ m' / (m'.factorial : ℝ)) :=
      Finset.measurable_sum _ fun m' _ => by fun_prop
    exact measurable_const.mul ((Real.continuous_exp.measurable.comp
      ((measurable_const.mul measurable_id).add (measurable_const.mul measurable_id))).mul hms)
  · have hsq : ∀ n : ℕ, (bd4SmearWeight ε n) ^ 2 =
        ∑ r' ∈ Finset.range 4, ∑ s' ∈ Finset.range 4,
          (bd4CoeffL r' * bd4CoeffL s') * (binomWeight n r' ε * binomWeight n s' ε) := fun n => by
      dsimp only [bd4CoeffL]
      rw [bd4SmearWeight_eq_sum_local, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [hsq]
    have hint : ∀ r' s' : ℕ, Integrable (fun n : ℕ =>
        (bd4CoeffL r' * bd4CoeffL s') * (binomWeight n r' ε * binomWeight n s' ε))
        (poissonMeasure lam) := fun r' s' =>
      Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable
        (|bd4CoeffL r' * bd4CoeffL s'|) (Filter.Eventually.of_forall fun n => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul (binomWeight n r' ε)]
          have h1 : |binomWeight n r' ε| ≤ 1 := by
            rw [abs_of_nonneg (binomWeight_nonneg hε0 hε1)]; exact binomWeight_le_one hε0 hε1
          have h2 : |binomWeight n s' ε| ≤ 1 := by
            rw [abs_of_nonneg (binomWeight_nonneg hε0 hε1)]; exact binomWeight_le_one hε0 hε1
          exact (mul_le_mul_of_nonneg_left
            ((mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1))
            (abs_nonneg _)).trans_eq (mul_one _))
    rw [integral_finsetSum _ fun r' _ => integrable_finsetSum _ fun s' _ => hint r' s']
    dsimp only [f]
    refine Finset.sum_congr rfl fun r' hr' => ?_
    rw [integral_finsetSum _ fun s' _ => hint r' s']
    refine Finset.sum_congr rfl fun s' hs' => ?_
    rw [integral_const_mul, integral_poisson_binomWeight_mul_local lam
      (by have := Finset.mem_range.mp hr'; omega) (by have := Finset.mem_range.mp hs'; omega) ε,
      Finset.sum_congr rfl fun m hm =>
        ite_eq_left (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); omega)]
    congr 1
    rw [show -2 * ε * (lam : ℝ) + ε ^ 2 * (lam : ℝ) = -2 * (ε * (lam : ℝ)) + ε * (ε * (lam : ℝ))
        by ring, show ε ^ 2 * (lam : ℝ) = ε * (ε * (lam : ℝ)) by ring]

private theorem integral_three_poisson_bd4_case1_diff (α β γ : ℝ≥0)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (∫ a : ℕ, ∫ b : ℕ, ∫ c : ℕ,
      bd4SmearWeight ε (a + c + 1) * bd4SmearWeight ε (b + c)
      ∂poissonMeasure γ ∂poissonMeasure β ∂poissonMeasure α) =
    (∫ a : ℕ, ∫ b : ℕ, ∫ c : ℕ,
      bd4SmearWeight ε (a + c) * bd4SmearWeight ε (b + c)
      ∂poissonMeasure γ ∂poissonMeasure β ∂poissonMeasure α) +
    (∫ a : ℕ, ∫ b : ℕ, ∫ c : ℕ,
      (bd4SmearWeight ε (a + c + 1) - bd4SmearWeight ε (a + c)) * bd4SmearWeight ε (b + c)
      ∂poissonMeasure γ ∂poissonMeasure β ∂poissonMeasure α) := by
  have hbw := abs_bd4SmearWeight_le hε0 hε1
  have h256 : ∀ n₁ n₂, |bd4SmearWeight ε n₁ * bd4SmearWeight ε n₂| ≤ 256 := fun n₁ n₂ => by
    rw [abs_mul]
    exact (mul_le_mul (hbw n₁) (hbw n₂) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hint_c : ∀ (a b d : ℕ), Integrable (fun c : ℕ =>
      bd4SmearWeight ε (a + c + d) * bd4SmearWeight ε (b + c)) (poissonMeasure γ) := fun _ _ _ =>
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 256
      (Filter.Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact h256 _ _)
  have hbd_c : ∀ (a b d : ℕ),
      |∫ c : ℕ, bd4SmearWeight ε (a + c + d) * bd4SmearWeight ε (b + c)
        ∂poissonMeasure γ| ≤ 256 :=
    fun _ _ _ => by
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_of_norm_le_const (C := (256 : ℝ))
        (Filter.Eventually.of_forall fun _ => by
          rw [Real.norm_eq_abs]; exact h256 _ _)).trans (by rw [probReal_univ, mul_one])
  have hint_b : ∀ (a d : ℕ), Integrable (fun b : ℕ =>
      ∫ c : ℕ, bd4SmearWeight ε (a + c + d) * bd4SmearWeight ε (b + c) ∂poissonMeasure γ)
      (poissonMeasure β) := fun a d =>
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 256
      (Filter.Eventually.of_forall fun b => by rw [Real.norm_eq_abs]; exact hbd_c a b d)
  have hbd_b : ∀ (a d : ℕ),
      |∫ b : ℕ, ∫ c : ℕ, bd4SmearWeight ε (a + c + d) * bd4SmearWeight ε (b + c)
        ∂poissonMeasure γ ∂poissonMeasure β| ≤ 256 := fun a d => by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (C := (256 : ℝ)) (Filter.Eventually.of_forall fun b =>
      by rw [Real.norm_eq_abs]; exact hbd_c a b d)).trans (by rw [probReal_univ, mul_one])
  have hint_a : ∀ (d : ℕ), Integrable (fun a : ℕ =>
      ∫ b : ℕ, ∫ c : ℕ, bd4SmearWeight ε (a + c + d) * bd4SmearWeight ε (b + c)
        ∂poissonMeasure γ ∂poissonMeasure β) (poissonMeasure α) := fun d =>
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 256
      (Filter.Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact hbd_b a d)
  have hsub : (∫ a : ℕ, ∫ b : ℕ, ∫ c : ℕ,
        bd4SmearWeight ε (a + c + 1) * bd4SmearWeight ε (b + c)
        ∂poissonMeasure γ ∂poissonMeasure β ∂poissonMeasure α) -
      (∫ a : ℕ, ∫ b : ℕ, ∫ c : ℕ,
        bd4SmearWeight ε (a + c) * bd4SmearWeight ε (b + c)
        ∂poissonMeasure γ ∂poissonMeasure β ∂poissonMeasure α) =
      ∫ a : ℕ, ∫ b : ℕ, ∫ c : ℕ,
        (bd4SmearWeight ε (a + c + 1) - bd4SmearWeight ε (a + c)) * bd4SmearWeight ε (b + c)
        ∂poissonMeasure γ ∂poissonMeasure β ∂poissonMeasure α := by
    change (∫ a : ℕ, ∫ b : ℕ, ∫ c : ℕ,
        bd4SmearWeight ε (a + c + 1) * bd4SmearWeight ε (b + c)
        ∂poissonMeasure γ ∂poissonMeasure β ∂poissonMeasure α) -
      (∫ a : ℕ, ∫ b : ℕ, ∫ c : ℕ,
        bd4SmearWeight ε (a + c + 0) * bd4SmearWeight ε (b + c)
        ∂poissonMeasure γ ∂poissonMeasure β ∂poissonMeasure α) = _
    rw [← integral_sub (hint_a 1) (hint_a 0)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    dsimp only; rw [← integral_sub (hint_b a 1) (hint_b a 0)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
    dsimp only; rw [← integral_sub (hint_c a b 1) (hint_c a b 0)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun c => by dsimp only; simp; ring)
  linarith

private theorem integral_three_poisson_bd4_swap_local (α β γ : ℝ≥0)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (∫ a : ℕ, (∫ b : ℕ, (∫ c : ℕ,
        bd4SmearWeight ε (a + c) * bd4SmearWeight ε (b + c + 1)
      ∂poissonMeasure γ) ∂poissonMeasure β) ∂poissonMeasure α) =
      ∫ b : ℕ, (∫ a : ℕ, (∫ c : ℕ,
        bd4SmearWeight ε (b + c + 1) * bd4SmearWeight ε (a + c)
      ∂poissonMeasure γ) ∂poissonMeasure α) ∂poissonMeasure β := by
  have hbw := abs_bd4SmearWeight_le hε0 hε1
  rw [integral_integral_swap]
  · exact integral_congr_ae (Filter.Eventually.of_forall fun _ =>
      integral_congr_ae (Filter.Eventually.of_forall fun _ =>
        integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)))
  · exact Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 256
      (Filter.Eventually.of_forall fun _ =>
        (norm_integral_le_of_norm_le_const (C := (256 : ℝ)) (Filter.Eventually.of_forall fun _ => by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul (hbw _) (hbw _) (abs_nonneg _) (by norm_num)).trans_eq
            (by norm_num))).trans (by rw [probReal_univ, mul_one]))

private theorem measurable_inter_measure_local (μD : Measure Event4) [IsFiniteMeasure μD]
    (x : Event4) :
    Measurable (fun y : Event4 × Event4 => μD.real (openInterval y.1 x ∩ openInterval y.2 x)) := by
  let pairTrip : Set ((Event4 × Event4) × Event4) :=
    {q | (‖q.2.2 - q.1.1.2‖ < q.2.1 - q.1.1.1 ∧ ‖x.2 - q.2.2‖ < x.1 - q.2.1) ∧
      (‖q.2.2 - q.1.2.2‖ < q.2.1 - q.1.2.1 ∧ ‖x.2 - q.2.2‖ < x.1 - q.2.1)}
  have hopen_trip : IsOpen pairTrip :=
    ((isOpen_lt (by fun_prop : Continuous fun q : (Event4 × Event4) × Event4 => ‖q.2.2 - q.1.1.2‖)
        (by fun_prop : Continuous fun q : (Event4 × Event4) × Event4 => q.2.1 - q.1.1.1)).inter
      (isOpen_lt (by fun_prop : Continuous fun q : (Event4 × Event4) × Event4 => ‖x.2 - q.2.2‖)
        (by fun_prop : Continuous fun q : (Event4 × Event4) × Event4 => x.1 - q.2.1))).inter
    ((isOpen_lt (by fun_prop : Continuous fun q : (Event4 × Event4) × Event4 => ‖q.2.2 - q.1.2.2‖)
        (by fun_prop : Continuous fun q : (Event4 × Event4) × Event4 => q.2.1 - q.1.2.1)).inter
      (isOpen_lt (by fun_prop : Continuous fun q : (Event4 × Event4) × Event4 => ‖x.2 - q.2.2‖)
        (by fun_prop : Continuous fun q : (Event4 × Event4) × Event4 => x.1 - q.2.1)))
  have hsm : StronglyMeasurable (fun y : Event4 × Event4 =>
      ∫ z, pairTrip.indicator (1 : (Event4 × Event4) × Event4 → ℝ) (y, z) ∂μD) :=
    (measurable_const.indicator hopen_trip.measurableSet).stronglyMeasurable.integral_prod_right'
  have heq : (fun y : Event4 × Event4 => μD.real (openInterval y.1 x ∩ openInterval y.2 x)) =
      fun y => ∫ z, pairTrip.indicator (1 : (Event4 × Event4) × Event4 → ℝ) (y, z) ∂μD := by
    funext ⟨y₁, y₂⟩
    have hfun : (fun z : Event4 =>
        pairTrip.indicator (1 : (Event4 × Event4) × Event4 → ℝ) ((y₁, y₂), z)) =
        (openInterval y₁ x ∩ openInterval y₂ x).indicator (1 : Event4 → ℝ) := by
      funext z
      by_cases hz : z ∈ openInterval y₁ x ∩ openInterval y₂ x
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (show ((y₁, y₂), z) ∈ pairTrip from hz)]
        rfl
      · rw [Set.indicator_of_notMem hz,
          Set.indicator_of_notMem (fun h : ((y₁, y₂), z) ∈ pairTrip => hz h)]
    rw [hfun, integral_indicator_one
      ((isOpen_openInterval y₁ x).measurableSet.inter (isOpen_openInterval y₂ x).measurableSet)]
  rw [heq]; exact hsm.measurable

private theorem variance_smeared_diag_bound_local (H : ℝ) (p x : Event4) (ρ r : ℝ≥0) (m : ENNReal)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hρ_pos : 0 < (ρ : ℝ))
    [IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x))]
    [IsProbabilityMeasure (m⁻¹ • (deSitter4Measure H).restrict (openInterval p x))]
    (hfac : (r : ℝ) * (m⁻¹).toReal = (ρ : ℝ))
    {φD : Event4 → ℝ} (hφDm : Measurable φD) {M : ℝ} (hφD_bd : ∀ y, |φD y| ≤ M)
    (hvol_eq : ∀ y ∈ openInterval p x,
      ((r * ((m⁻¹ • (deSitter4Measure H).restrict (openInterval p x))
        (openInterval y x)).toNNReal : ℝ≥0) : ℝ) = (ρ : ℝ) * deSitter4DiamondVolume H y x)
    (hE_int : IntegrableOn
      (fun y => Real.exp (-(ε * (ρ : ℝ) / 4 * deSitter4DiamondVolume H y x)))
      (openInterval p x) (deSitter4Measure H)) :
    (∫ s, (∑ i ∈ Finset.range s.1,
        (φD (s.2 i)) ^ 2 * (bd4SmearWeight ε (natCountIn4 (openInterval (s.2 i) x) s)) ^ 2)
      ∂spatialLaw r (m⁻¹ • (deSitter4Measure H).restrict (openInterval p x))) ≤
    (ρ : ℝ) * M ^ 2 * 200000 *
      ∫ y in openInterval p x,
        Real.exp (-(ε * (ρ : ℝ) / 4 * deSitter4DiamondVolume H y x)) ∂deSitter4Measure H := by
  let D : Set Event4 := openInterval p x
  have hDm : MeasurableSet D := (isOpen_openInterval p x).measurableSet
  let μD : Measure Event4 := (deSitter4Measure H).restrict D
  let P : Measure Event4 := m⁻¹ • μD
  have hV_meas : Measurable fun y : Event4 => deSitter4DiamondVolume H y x := by
    unfold deSitter4DiamondVolume; fun_prop
  rw [expected_wSum4 r P x (fun n => (bd4SmearWeight ε n) ^ 2) 256
    (fun n => by
      rw [abs_of_nonneg (sq_nonneg _)]
      have hsq := sq_le_sq' (by linarith [abs_nonneg (bd4SmearWeight ε n)])
        (abs_bd4SmearWeight_le hε0 hε1 n)
      rw [sq_abs] at hsq; linarith)
    (hφDm.pow_const 2) (M ^ 2)
    (fun y => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (φD y)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hφD_bd y) 2)]
  dsimp only [P]
  rw [integral_smul_measure, smul_eq_mul, ← mul_assoc, hfac]
  obtain ⟨f_diag, hf_diag_m, hf_diag_eq⟩ := exists_measurable_bd4SmearWeight_sq_closed_local hε0 hε1
  have hdiag_ae : (fun y : Event4 => (φD y) ^ 2 *
        (∫ n : ℕ, (bd4SmearWeight ε n) ^ 2 ∂poissonMeasure
          (r * ((m⁻¹ • μD) (openInterval y x)).toNNReal))) =ᵐ[μD]
      fun y : Event4 => (φD y) ^ 2 *
        f_diag (ε * ((ρ : ℝ) * deSitter4DiamondVolume H y x)) := by
    filter_upwards [ae_restrict_mem hDm] with y hy
    rw [hf_diag_eq _, hvol_eq y hy]
  have hmeas_diag : Measurable (fun y : Event4 => (φD y) ^ 2 *
      f_diag (ε * ((ρ : ℝ) * deSitter4DiamondVolume H y x))) :=
    (hφDm.pow_const 2).mul (hf_diag_m.comp (measurable_const.mul (measurable_const.mul hV_meas)))
  have hint_lhs : IntegrableOn (fun y : Event4 =>
      (φD y) ^ 2 * (∫ n : ℕ, (bd4SmearWeight ε n) ^ 2 ∂poissonMeasure
        (r * ((m⁻¹ • μD) (openInterval y x)).toNNReal))) D (deSitter4Measure H) := by
    refine Integrable.of_bound (hmeas_diag.aestronglyMeasurable.congr hdiag_ae.symm)
      (M ^ 2 * 256) (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    have h1 : (φD y) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs (φD y)]; exact pow_le_pow_left₀ (abs_nonneg _) (hφD_bd y) 2
    have h2 : (∫ n : ℕ, (bd4SmearWeight ε n) ^ 2 ∂poissonMeasure
        (r * ((m⁻¹ • μD) (openInterval y x)).toNNReal)) ≤ 256 := by
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_of_norm_le_const (C := (256 : ℝ))
        (Filter.Eventually.of_forall fun n => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (bd4SmearWeight ε n)]
          have hsq := pow_le_pow_left₀ (abs_nonneg _) (abs_bd4SmearWeight_le hε0 hε1 n) 2
          linarith)).trans (by rw [probReal_univ, mul_one])
    exact mul_le_mul h1 h2 (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg M)
  have hmono_diag :
      (∫ y in D, (φD y) ^ 2 * (∫ n : ℕ, (bd4SmearWeight ε n) ^ 2 ∂poissonMeasure
          (r * ((m⁻¹ • μD) (openInterval y x)).toNNReal)) ∂deSitter4Measure H) ≤
      M ^ 2 * 200000 * ∫ y in D,
        Real.exp (-(ε * (ρ : ℝ) / 4 * deSitter4DiamondVolume H y x)) ∂deSitter4Measure H := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint_lhs (hE_int.const_mul (M ^ 2 * 200000)) hDm fun y hy => ?_
    have h1 : (φD y) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs (φD y)]; exact pow_le_pow_left₀ (abs_nonneg _) (hφD_bd y) 2
    have h2 := diag_bd4_bound_local (r * (P (openInterval y x)).toNNReal) hε0 hε1
    rw [hvol_eq y hy, show ε * ((ρ : ℝ) * deSitter4DiamondVolume H y x) / 4 =
      ε * (ρ : ℝ) / 4 * deSitter4DiamondVolume H y x by ring] at h2
    have hmul := mul_le_mul h1 h2 (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg M)
    linarith
  have := mul_le_mul_of_nonneg_left hmono_diag hρ_pos.le
  linarith

open Classical PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalIntegrals
  PhysProof.Pregeometry.SmearedCausalSetDAlembertian in
private theorem variance_smeared_offDiag_integrable_local (H : ℝ) (p x : Event4) (ρ r : ℝ≥0)
    (m : ENNReal) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    [IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x))]
    [IsProbabilityMeasure (m⁻¹ • (deSitter4Measure H).restrict (openInterval p x))]
    (hfac : (r : ℝ) * (m⁻¹).toReal = (ρ : ℝ))
    {φD : Event4 → ℝ} (hφDm : Measurable φD) {M : ℝ} (hM0 : 0 ≤ M)
    (hφD_bd : ∀ y, |φD y| ≤ M)
    (hdisj_sum : ∀ y₁ y₂ : Event4, y₁ ∈ openInterval p x →
      ((r * ((m⁻¹ • (deSitter4Measure H).restrict (openInterval p x))
        (openInterval y₁ x \ openInterval y₂ x)).toNNReal : ℝ≥0) : ℝ) +
      ((r * ((m⁻¹ • (deSitter4Measure H).restrict (openInterval p x))
        (openInterval y₁ x ∩ openInterval y₂ x)).toNNReal : ℝ≥0) : ℝ) =
      (ρ : ℝ) * deSitter4DiamondVolume H y₁ x) :
    let μD := (deSitter4Measure H).restrict (openInterval p x)
    let P := m⁻¹ • μD
    Integrable
      (fun y : Event4 × Event4 => φD y.1 * φD y.2 *
        ∫ a : ℕ, (∫ b : ℕ, (∫ c : ℕ,
          bd4SmearWeight ε (a + c + (if y.2 ∈ openInterval y.1 x then 1 else 0)) *
          bd4SmearWeight ε (b + c + (if y.1 ∈ openInterval y.2 x then 1 else 0))
        ∂poissonMeasure (r * (P (openInterval y.1 x ∩ openInterval y.2 x)).toNNReal))
        ∂poissonMeasure (r * (P (openInterval y.2 x \ openInterval y.1 x)).toNNReal))
        ∂poissonMeasure (r * (P (openInterval y.1 x \ openInterval y.2 x)).toNNReal))
      (μD.prod μD) := by
  dsimp only
  let D : Set Event4 := openInterval p x
  have hDm : MeasurableSet D := (isOpen_openInterval p x).measurableSet
  let μD : Measure Event4 := (deSitter4Measure H).restrict D
  let P : Measure Event4 := m⁻¹ • μD
  let bd4CoeffL : ℕ → ℝ := fun k =>
    if k = 0 then (1 : ℝ) else if k = 1 then -9 else if k = 2 then 16
    else if k = 3 then -8 else 0
  let bd4DiffCoeffL : ℕ → ℝ := fun k =>
    if k = 0 then (-10 : ℝ) else if k = 1 then 25 else if k = 2 then -24
    else if k = 3 then 8 else 0
  let bd4OffDiagSumL (u v : ℕ → ℝ) (ξ₁ ξ₂ η : ℝ) : ℝ :=
    ∑ k ∈ Finset.range 4, ∑ j ∈ Finset.range 4, (u k * v j) *
      (Real.exp (-ξ₁ - ξ₂ + η) *
        ∑ m' ∈ Finset.range (min k j + 1),
          (ξ₁ - η) ^ (k - m') / ((k - m').factorial : ℝ) *
          ((ξ₂ - η) ^ (j - m') / ((j - m').factorial : ℝ)) *
          (η ^ m' / (m'.factorial : ℝ)))
  have bd4OffDiagSumL_symm : ∀ (u : ℕ → ℝ) (ξ₁ ξ₂ η : ℝ),
      bd4OffDiagSumL u u ξ₂ ξ₁ η = bd4OffDiagSumL u u ξ₁ ξ₂ η := fun u ξ₁ ξ₂ η => by
    dsimp only [bd4OffDiagSumL]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    rw [min_comm j k, show -ξ₂ - ξ₁ + η = -ξ₁ - ξ₂ + η by ring, mul_comm (u j) (u k)]
    congr 2; exact Finset.sum_congr rfl fun _ _ => by ring
  have integral_three_poisson_bd4_combo_local : ∀ (α β γ : ℝ≥0) (u v : ℕ → ℝ),
      (∫ a : ℕ, (∫ b : ℕ, (∫ c : ℕ,
          (∑ k ∈ Finset.range 4, u k * binomWeight (a + c) k ε) *
          (∑ j ∈ Finset.range 4, v j * binomWeight (b + c) j ε)
        ∂poissonMeasure γ) ∂poissonMeasure β) ∂poissonMeasure α) =
        bd4OffDiagSumL u v (ε * ((α : ℝ) + (γ : ℝ))) (ε * ((β : ℝ) + (γ : ℝ)))
          (ε ^ 2 * (γ : ℝ)) := fun α β γ u v => by
    rw [integral_three_poisson_linear_combo_local α β γ u v hε0 hε1]
    dsimp only [bd4OffDiagSumL]
    refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun j hj => ?_
    rw [integral_three_poisson_binomWeight_local α β γ
      (by have := Finset.mem_range.mp hk; omega) (by have := Finset.mem_range.mp hj; omega) hε0 hε1,
      Finset.sum_congr rfl fun m hm =>
        ite_eq_left (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); omega)]
  let bd4OffDiagKernelL (y : Event4 × Event4) : ℝ :=
    ∫ a : ℕ, (∫ b : ℕ, (∫ c : ℕ,
      bd4SmearWeight ε (a + c + (if y.2 ∈ openInterval y.1 x then 1 else 0)) *
      bd4SmearWeight ε (b + c + (if y.1 ∈ openInterval y.2 x then 1 else 0))
    ∂poissonMeasure (r * (P (openInterval y.1 x ∩ openInterval y.2 x)).toNNReal))
    ∂poissonMeasure (r * (P (openInterval y.2 x \ openInterval y.1 x)).toNNReal))
    ∂poissonMeasure (r * (P (openInterval y.1 x \ openInterval y.2 x)).toNNReal)
  have hV_meas : Measurable fun y : Event4 => deSitter4DiamondVolume H y x := by
    unfold deSitter4DiamondVolume; fun_prop
  have hmem_prod : ∀ᵐ y : Event4 × Event4 ∂(μD.prod μD), y.1 ∈ D ∧ y.2 ∈ D :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hDm)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hDm))
  let ξ1 : Event4 × Event4 → ℝ := fun y => ε * ((ρ : ℝ) * deSitter4DiamondVolume H y.1 x)
  let ξ2 : Event4 × Event4 → ℝ := fun y => ε * ((ρ : ℝ) * deSitter4DiamondVolume H y.2 x)
  let ηf : Event4 × Event4 → ℝ := fun y =>
    ε ^ 2 * ((ρ : ℝ) * μD.real (openInterval y.1 x ∩ openInterval y.2 x))
  let S12 : Set (Event4 × Event4) := {y | y.2 ∈ openInterval y.1 x}
  let S21 : Set (Event4 × Event4) := {y | y.1 ∈ openInterval y.2 x}
  let K_rhs : Event4 × Event4 → ℝ := fun y =>
    bd4OffDiagSumL bd4CoeffL bd4CoeffL (ξ1 y) (ξ2 y) (ηf y) +
    S12.indicator (fun y => ε * bd4OffDiagSumL bd4DiffCoeffL bd4CoeffL (ξ1 y) (ξ2 y) (ηf y)) y +
    S21.indicator (fun y => ε * bd4OffDiagSumL bd4DiffCoeffL bd4CoeffL (ξ2 y) (ξ1 y) (ηf y)) y
  have hK_ae : bd4OffDiagKernelL =ᵐ[μD.prod μD] K_rhs := by
    filter_upwards [hmem_prod] with ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩
    set α := r * (P (openInterval y₁ x \ openInterval y₂ x)).toNNReal
    set β := r * (P (openInterval y₂ x \ openInterval y₁ x)).toNNReal
    set γ := r * (P (openInterval y₁ x ∩ openInterval y₂ x)).toNNReal
    have hαγ : (α : ℝ) + (γ : ℝ) = (ρ : ℝ) * deSitter4DiamondVolume H y₁ x := hdisj_sum y₁ y₂ hy₁
    have hβγ : (β : ℝ) + (γ : ℝ) = (ρ : ℝ) * deSitter4DiamondVolume H y₂ x := by
      have h := hdisj_sum y₂ y₁ hy₂; rwa [Set.inter_comm] at h
    have hγ_eq : (γ : ℝ) = (ρ : ℝ) * μD.real (openInterval y₁ x ∩ openInterval y₂ x) := by
      dsimp only [γ, P]; rw [NNReal.coe_mul]
      change (r : ℝ) * (m⁻¹ • μD).real _ = _
      rw [measureReal_ennreal_smul_apply, ← mul_assoc, hfac]
    have hcase0_eq : ∀ a1 b1 c1 : ℝ≥0,
        (∫ a : ℕ, ∫ b : ℕ, ∫ c : ℕ, bd4SmearWeight ε (a + c) * bd4SmearWeight ε (b + c)
          ∂poissonMeasure c1 ∂poissonMeasure b1 ∂poissonMeasure a1) =
        bd4OffDiagSumL bd4CoeffL bd4CoeffL (ε * ((a1 : ℝ) + (c1 : ℝ)))
          (ε * ((b1 : ℝ) + (c1 : ℝ))) (ε ^ 2 * (c1 : ℝ)) := fun a1 b1 c1 => by
      simp_rw [bd4SmearWeight_eq_sum_local]
      exact integral_three_poisson_bd4_combo_local a1 b1 c1 bd4CoeffL bd4CoeffL
    have hcase1_eq : ∀ a1 b1 c1 : ℝ≥0,
        (∫ a : ℕ, ∫ b : ℕ, ∫ c : ℕ, bd4SmearWeight ε (a + c + 1) * bd4SmearWeight ε (b + c)
          ∂poissonMeasure c1 ∂poissonMeasure b1 ∂poissonMeasure a1) =
        bd4OffDiagSumL bd4CoeffL bd4CoeffL (ε * ((a1 : ℝ) + (c1 : ℝ)))
          (ε * ((b1 : ℝ) + (c1 : ℝ))) (ε ^ 2 * (c1 : ℝ)) +
        ε * bd4OffDiagSumL bd4DiffCoeffL bd4CoeffL (ε * ((a1 : ℝ) + (c1 : ℝ)))
          (ε * ((b1 : ℝ) + (c1 : ℝ))) (ε ^ 2 * (c1 : ℝ)) := fun a1 b1 c1 => by
      rw [integral_three_poisson_bd4_case1_diff a1 b1 c1 hε0 hε1, hcase0_eq a1 b1 c1]
      congr 1
      simp_rw [bd4SmearWeight_succ_sub_eq_sum_local, bd4SmearWeight_eq_sum_local, mul_assoc,
        integral_const_mul]
      rw [integral_three_poisson_bd4_combo_local a1 b1 c1 bd4DiffCoeffL bd4CoeffL]
    dsimp only [bd4OffDiagKernelL, K_rhs, ξ1, ξ2, ηf]
    by_cases h12 : y₂ ∈ openInterval y₁ x
    · have h21 : y₁ ∉ openInterval y₂ x := fun h => by
        have ht1 : y₁.1 < y₂.1 := by linarith [norm_nonneg (y₂.2 - y₁.2), h12.1]
        have ht2 : y₂.1 < y₁.1 := by linarith [norm_nonneg (y₁.2 - y₂.2), h.1]
        exact lt_asymm ht1 ht2
      rw [Set.indicator_of_mem (show (y₁, y₂) ∈ S12 from h12),
        Set.indicator_of_notMem (show (y₁, y₂) ∉ S21 from h21), add_zero]
      simp only [h12, h21, ↓reduceIte, add_zero]
      rw [hcase1_eq α β γ, hαγ, hβγ, hγ_eq]
    · by_cases h21 : y₁ ∈ openInterval y₂ x
      · rw [Set.indicator_of_notMem (show (y₁, y₂) ∉ S12 from h12),
          Set.indicator_of_mem (show (y₁, y₂) ∈ S21 from h21), add_zero]
        simp only [h12, h21, ↓reduceIte, add_zero]
        rw [integral_three_poisson_bd4_swap_local α β γ hε0 hε1, hcase1_eq β α γ, hαγ, hβγ,
          hγ_eq, bd4OffDiagSumL_symm]
      · rw [Set.indicator_of_notMem (show (y₁, y₂) ∉ S12 from h12),
          Set.indicator_of_notMem (show (y₁, y₂) ∉ S21 from h21), add_zero, add_zero]
        simp only [h12, h21, ↓reduceIte, add_zero]
        rw [hcase0_eq α β γ, hαγ, hβγ, hγ_eq]
  have hK_aem : AEStronglyMeasurable bd4OffDiagKernelL (μD.prod μD) := by
    have hξ1m : Measurable ξ1 :=
      measurable_const.mul (measurable_const.mul (hV_meas.comp measurable_fst))
    have hξ2m : Measurable ξ2 :=
      measurable_const.mul (measurable_const.mul (hV_meas.comp measurable_snd))
    have hηm : Measurable ηf :=
      measurable_const.mul (measurable_const.mul (measurable_inter_measure_local μD x))
    have hm_off : ∀ (u v : ℕ → ℝ) (f₁ f₂ f₃ : Event4 × Event4 → ℝ),
        Measurable f₁ → Measurable f₂ → Measurable f₃ →
        Measurable fun y => bd4OffDiagSumL u v (f₁ y) (f₂ y) (f₃ y) := fun u v f₁ f₂ f₃ h1 h2 h3 => by
      dsimp only [bd4OffDiagSumL]
      refine Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun j _ => ?_
      have hms : Measurable fun y : Event4 × Event4 => ∑ m' ∈ Finset.range (min k j + 1),
          (f₁ y - f₃ y) ^ (k - m') / ((k - m').factorial : ℝ) *
          ((f₂ y - f₃ y) ^ (j - m') / ((j - m').factorial : ℝ)) *
          ((f₃ y) ^ m' / (m'.factorial : ℝ)) :=
        Finset.measurable_sum _ fun m' _ =>
          ((((h1.sub h3).pow_const _).div_const _).mul
            (((h2.sub h3).pow_const _).div_const _)).mul ((h3.pow_const _).div_const _)
      exact measurable_const.mul ((Real.continuous_exp.measurable.comp
        ((h1.neg.sub h2).add h3)).mul hms)
    have hS12 : MeasurableSet S12 := measurableSet_openInterval_pair x
    have hS21 : MeasurableSet S21 := by
      have heq : S21 = Prod.swap ⁻¹' {q : Event4 × Event4 | q.2 ∈ openInterval q.1 x} := by
        ext q; rfl
      rw [heq]; exact (measurableSet_openInterval_pair x).preimage measurable_swap
    exact (((hm_off bd4CoeffL bd4CoeffL ξ1 ξ2 ηf hξ1m hξ2m hηm).add
      ((measurable_const.mul (hm_off bd4DiffCoeffL bd4CoeffL ξ1 ξ2 ηf hξ1m hξ2m hηm)).indicator
        hS12)).add
      ((measurable_const.mul (hm_off bd4DiffCoeffL bd4CoeffL ξ2 ξ1 ηf hξ2m hξ1m hηm)).indicator
        hS21)).aestronglyMeasurable.congr hK_ae.symm
  refine Integrable.of_bound
    ((((hφDm.comp measurable_fst).mul (hφDm.comp measurable_snd)).aestronglyMeasurable).mul
      hK_aem) (M ^ 2 * 256) (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have hK256 : |bd4OffDiagKernelL y| ≤ 256 := by
    dsimp only [bd4OffDiagKernelL]; rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := (256 : ℝ)) (Filter.Eventually.of_forall fun _ =>
      (norm_integral_le_of_norm_le_const (C := (256 : ℝ)) (Filter.Eventually.of_forall fun _ =>
        (norm_integral_le_of_norm_le_const (C := (256 : ℝ)) (Filter.Eventually.of_forall fun _ => by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul (abs_bd4SmearWeight_le hε0 hε1 _)
            (abs_bd4SmearWeight_le hε0 hε1 _) (abs_nonneg _) (by norm_num)).trans_eq
            (by norm_num))).trans (by rw [probReal_univ, mul_one]))).trans
        (by rw [probReal_univ, mul_one]))).trans (by rw [probReal_univ, mul_one])
  have hgg : |φD y.1| * |φD y.2| ≤ M ^ 2 := by
    rw [sq]; exact mul_le_mul (hφD_bd y.1) (hφD_bd y.2) (abs_nonneg _) hM0
  exact mul_le_mul hgg hK256 (abs_nonneg _) (sq_nonneg M)

private theorem variance_smeared_offDiag_B0_le {H : ℝ} (hH : 0 < H)
    {p x : Event4} (hx : x.1 < 0) (hpx : p ∈ chronologicalPast x) (ρ : ℝ≥0) {ε : ℝ}
    (hερ_pos : 0 < ε * (ρ : ℝ))
    [IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x))] :
    let D := openInterval p x
    let μD := (deSitter4Measure H).restrict D
    let E4 : Event4 → ℝ := fun y => Real.exp (-((ε * (ρ : ℝ) / 4) * deSitter4DiamondVolume H y x))
    (∫ y : Event4 × Event4,
        μD.real (openInterval y.1 x ∩ openInterval y.2 x) * (E4 y.1 * E4 y.2) ∂(μD.prod μD)) *
      (H ^ 2 * (ε * (ρ : ℝ)) ^ 2 * Real.sqrt (ε * (ρ : ℝ))) ≤
      18432 * Real.sqrt 6 * Real.pi ^ 3 * ((x.1 - p.1) / (-x.1)) ^ 2 *
        (1 + (x.1 - p.1) / (-x.1)) ^ 10 := by
  classical
  dsimp only
  rw [← le_div_iff₀ (by positivity : 0 < H ^ 2 * (ε * (ρ : ℝ)) ^ 2 * Real.sqrt (ε * (ρ : ℝ)))]
  let D : Set Event4 := openInterval p x
  have hDm : MeasurableSet D := (isOpen_openInterval p x).measurableSet
  let μD : Measure Event4 := (deSitter4Measure H).restrict D
  let a4 : ℝ := ε * (ρ : ℝ) / 4
  have ha4 : 0 < a4 := by positivity
  let E4 : Event4 → ℝ := fun y => Real.exp (-(a4 * deSitter4DiamondVolume H y x))
  have hV_meas : Measurable fun y : Event4 => deSitter4DiamondVolume H y x := by
    unfold deSitter4DiamondVolume; fun_prop
  have hV_nn : ∀ y ∈ D, 0 ≤ deSitter4DiamondVolume H y x := fun y hy => by
    rw [← deSitter4Measure_openInterval_eq hH hx hy.2]; exact ENNReal.toReal_nonneg
  have hE4_meas : Measurable E4 :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hV_meas).neg
  have hE4_le1 : ∀ y ∈ D, E4 y ≤ 1 := fun y hy =>
    Real.exp_le_one_iff.mpr (by nlinarith [hV_nn y hy])
  have hmem_prod : ∀ᵐ y : Event4 × Event4 ∂(μD.prod μD), y.1 ∈ D ∧ y.2 ∈ D :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hDm)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hDm))
  let F3 : (Event4 × Event4) × Event4 → ℝ := fun q =>
    (if q.2 ∈ openInterval q.1.1 x then E4 q.1.1 else 0) *
    (if q.2 ∈ openInterval q.1.2 x then E4 q.1.2 else 0)
  have hF3_meas : Measurable F3 := by
    have h1 : Measurable fun q : (Event4 × Event4) × Event4 =>
        if q.2 ∈ openInterval q.1.1 x then E4 q.1.1 else 0 := by
      let T1 : Set ((Event4 × Event4) × Event4) := {q | q.2 ∈ openInterval q.1.1 x}
      have hT1 : MeasurableSet T1 := by
        have heq : T1 = (fun q : (Event4 × Event4) × Event4 => (q.1.1, q.2)) ⁻¹'
            {p : Event4 × Event4 | p.2 ∈ openInterval p.1 x} := by ext q; rfl
        rw [heq]
        exact (measurableSet_openInterval_pair x).preimage
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
      have heq : (fun q : (Event4 × Event4) × Event4 =>
          if q.2 ∈ openInterval q.1.1 x then E4 q.1.1 else 0) =
          T1.indicator (fun q => E4 q.1.1) := by
        funext q; by_cases h : q.2 ∈ openInterval q.1.1 x <;> simp [T1, h]
      rw [heq]; exact (hE4_meas.comp (measurable_fst.comp measurable_fst)).indicator hT1
    have h2 : Measurable fun q : (Event4 × Event4) × Event4 =>
        if q.2 ∈ openInterval q.1.2 x then E4 q.1.2 else 0 := by
      let T2 : Set ((Event4 × Event4) × Event4) := {q | q.2 ∈ openInterval q.1.2 x}
      have hT2 : MeasurableSet T2 := by
        have heq : T2 = (fun q : (Event4 × Event4) × Event4 => (q.1.2, q.2)) ⁻¹'
            {p : Event4 × Event4 | p.2 ∈ openInterval p.1 x} := by ext q; rfl
        rw [heq]
        exact (measurableSet_openInterval_pair x).preimage
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
      have heq : (fun q : (Event4 × Event4) × Event4 =>
          if q.2 ∈ openInterval q.1.2 x then E4 q.1.2 else 0) =
          T2.indicator (fun q => E4 q.1.2) := by
        funext q; by_cases h : q.2 ∈ openInterval q.1.2 x <;> simp [T2, h]
      rw [heq]; exact (hE4_meas.comp (measurable_snd.comp measurable_fst)).indicator hT2
    exact h1.mul h2
  have hF3_int : Integrable F3 ((μD.prod μD).prod μD) := by
    refine Integrable.of_bound hF3_meas.aestronglyMeasurable 1 ?_
    have hmem3 : ∀ᵐ q : (Event4 × Event4) × Event4 ∂((μD.prod μD).prod μD),
        q.1.1 ∈ D ∧ q.1.2 ∈ D :=
      Measure.quasiMeasurePreserving_fst.ae hmem_prod
    filter_upwards [hmem3] with ⟨⟨y₁, y₂⟩, z⟩ ⟨hy₁, hy₂⟩
    dsimp only [F3]
    rw [Real.norm_eq_abs, abs_mul]
    have hb1 : |if z ∈ openInterval y₁ x then E4 y₁ else 0| ≤ 1 := by
      split_ifs
      · rw [abs_of_pos (Real.exp_pos _)]; exact hE4_le1 y₁ hy₁
      · simp
    have hb2 : |if z ∈ openInterval y₂ x then E4 y₂ else 0| ≤ 1 := by
      split_ifs
      · rw [abs_of_pos (Real.exp_pos _)]; exact hE4_le1 y₂ hy₂
      · simp
    exact (mul_le_mul hb1 hb2 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hrew_y : (∫ y : Event4 × Event4,
        μD.real (openInterval y.1 x ∩ openInterval y.2 x) * (E4 y.1 * E4 y.2) ∂(μD.prod μD)) =
      ∫ y : Event4 × Event4, (∫ z : Event4, F3 (y, z) ∂μD) ∂(μD.prod μD) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨y₁, y₂⟩ => ?_)
    have hfun : (fun z : Event4 => F3 ((y₁, y₂), z)) =
        (openInterval y₁ x ∩ openInterval y₂ x).indicator (fun _ => E4 y₁ * E4 y₂) := by
      funext z; dsimp only [F3]
      by_cases h1 : z ∈ openInterval y₁ x
      · by_cases h2 : z ∈ openInterval y₂ x
        · rw [ite_eq_left h1, ite_eq_left h2,
            Set.indicator_of_mem (show z ∈ openInterval y₁ x ∩ openInterval y₂ x from ⟨h1, h2⟩)]
        · rw [ite_eq_left h1, ite_eq_right h2, mul_zero,
            Set.indicator_of_notMem (fun (h : z ∈ openInterval y₁ x ∩ openInterval y₂ x) => h2 h.2)]
      · rw [ite_eq_right h1, zero_mul,
          Set.indicator_of_notMem (fun (h : z ∈ openInterval y₁ x ∩ openInterval y₂ x) => h1 h.1)]
    dsimp only
    rw [hfun, integral_indicator_const _
      ((isOpen_openInterval y₁ x).measurableSet.inter (isOpen_openInterval y₂ x).measurableSet),
      smul_eq_mul]
  rw [hrew_y, integral_integral_swap hF3_int]
  have hrew_z : (∫ z : Event4, (∫ y : Event4 × Event4, F3 (y, z) ∂(μD.prod μD)) ∂μD) =
      ∫ z in D, (∫ y in D, (if z ∈ openInterval y x then E4 y else 0)
        ∂deSitter4Measure H) ^ 2 ∂deSitter4Measure H := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only [F3, μD]
    rw [integral_prod_mul (f := fun y => if z ∈ openInterval y x then E4 y else 0)
      (g := fun y => if z ∈ openInterval y x then E4 y else 0), sq]
  rw [hrew_z]
  have htrip := (le_div_iff₀ (by positivity : 0 < H ^ 2 * a4 ^ 2 * Real.sqrt a4)).mpr
    (integral_triple_overlap_ds4_le hH hx hpx ha4)
  refine htrip.trans (le_of_eq ?_)
  have hsq4 : Real.sqrt a4 = Real.sqrt (ε * (ρ : ℝ)) / 2 := by
    dsimp only [a4]
    rw [Real.sqrt_div hερ_pos.le, show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [hsq4]; dsimp only [a4]
  have hsa : Real.sqrt (ε * (ρ : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hερ_pos).ne'
  field_simp [hH.ne', hερ_pos.ne', hsa]; ring

private theorem variance_smeared_offDiag_shift_le {H : ℝ} (hH : 0 < H)
    {p x : Event4} (hx : x.1 < 0) (hpx : p ∈ chronologicalPast x) (ρ : ℝ≥0) {ε : ℝ}
    (hερ_pos : 0 < ε * (ρ : ℝ))
    [IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x))] :
    let D := openInterval p x
    let μD := (deSitter4Measure H).restrict D
    let S12 : Set (Event4 × Event4) := {y | y.2 ∈ openInterval y.1 x}
    let E4 : Event4 → ℝ := fun y => Real.exp (-((ε * (ρ : ℝ) / 4) * deSitter4DiamondVolume H y x))
    (∫ y : Event4 × Event4, S12.indicator (fun y => E4 y.1) y ∂(μD.prod μD)) *
      (H ^ 2 * (ε * (ρ : ℝ)) * Real.sqrt (ε * (ρ : ℝ))) ≤
      64 * Real.sqrt 3 * Real.pi * ((x.1 - p.1) / (-x.1)) ^ 2 * (1 + (x.1 - p.1) / (-x.1)) ^ 2 := by
  dsimp only
  rw [← le_div_iff₀ (by positivity : 0 < H ^ 2 * (ε * (ρ : ℝ)) * Real.sqrt (ε * (ρ : ℝ)))]
  let D : Set Event4 := openInterval p x
  have hDm : MeasurableSet D := (isOpen_openInterval p x).measurableSet
  let μD : Measure Event4 := (deSitter4Measure H).restrict D
  let S12 : Set (Event4 × Event4) := {y | y.2 ∈ openInterval y.1 x}
  have hS12 : MeasurableSet S12 := measurableSet_openInterval_pair x
  let a4 : ℝ := ε * (ρ : ℝ) / 4
  have ha4 : 0 < a4 := by positivity
  let a8 : ℝ := ε * (ρ : ℝ) / 8
  have ha8 : 0 < a8 := by positivity
  let E4 : Event4 → ℝ := fun y => Real.exp (-(a4 * deSitter4DiamondVolume H y x))
  have hV_meas : Measurable fun y : Event4 => deSitter4DiamondVolume H y x := by
    unfold deSitter4DiamondVolume; fun_prop
  have hV_nn : ∀ y ∈ D, 0 ≤ deSitter4DiamondVolume H y x := fun y hy => by
    rw [← deSitter4Measure_openInterval_eq hH hx hy.2]; exact ENNReal.toReal_nonneg
  have hE4_meas : Measurable E4 :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hV_meas).neg
  have hE4_le1 : ∀ y ∈ D, E4 y ≤ 1 := fun y hy =>
    Real.exp_le_one_iff.mpr (by nlinarith [hV_nn y hy])
  have hmem_prod : ∀ᵐ y : Event4 × Event4 ∂(μD.prod μD), y.1 ∈ D ∧ y.2 ∈ D :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hDm)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hDm))
  have hs12_int : Integrable (S12.indicator (fun y : Event4 × Event4 => E4 y.1)) (μD.prod μD) := by
    refine Integrable.of_bound
      ((hE4_meas.comp measurable_fst).indicator hS12).aestronglyMeasurable 1 ?_
    filter_upwards [hmem_prod] with ⟨y₁, y₂⟩ ⟨hy₁, _⟩
    by_cases h12 : (y₁, y₂) ∈ S12
    · rw [Set.indicator_of_mem h12, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hE4_le1 y₁ hy₁
    · rw [Set.indicator_of_notMem h12, norm_zero]; exact zero_le_one
  rw [integral_prod _ hs12_int]
  have hinner : ∀ y₁ ∈ D, (∫ y₂ : Event4, S12.indicator (fun y => E4 y.1) (y₁, y₂) ∂μD) =
      deSitter4DiamondVolume H y₁ x * E4 y₁ := by
    intro y₁ hy₁
    have hfun : (fun y₂ : Event4 => S12.indicator (fun y => E4 y.1) (y₁, y₂)) =
        (openInterval y₁ x).indicator (fun _ => E4 y₁) := by
      funext y₂; by_cases h : y₂ ∈ openInterval y₁ x
      · rw [Set.indicator_of_mem (show (y₁, y₂) ∈ S12 from h), Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem (show (y₁, y₂) ∉ S12 from h), Set.indicator_of_notMem h]
    rw [hfun, integral_indicator_const _ (isOpen_openInterval y₁ x).measurableSet, smul_eq_mul,
      Measure.real, Measure.restrict_eq_self _ (openInterval_subset_of_mem_local hy₁),
      deSitter4Measure_openInterval_eq hH hx hy₁.2]
  change (∫ y₁ in D, _ ∂deSitter4Measure H) ≤ _
  rw [setIntegral_congr_fun hDm hinner]
  have hpt_le : ∀ y₁ ∈ D, deSitter4DiamondVolume H y₁ x * E4 y₁ ≤
      (8 / (ε * (ρ : ℝ))) * Real.exp (-(a8 * deSitter4DiamondVolume H y₁ x)) := by
    intro y₁ hy₁
    set V := deSitter4DiamondVolume H y₁ x
    have hV0 : 0 ≤ V := hV_nn y₁ hy₁
    have hexp_split : E4 y₁ = Real.exp (-(a8 * V)) * Real.exp (-(a8 * V)) := by
      dsimp only [E4, a4, a8, V]; rw [← Real.exp_add]; congr 1; ring
    have hlin : a8 * V * Real.exp (-(a8 * V)) ≤ 1 := by
      have h1 : a8 * V ≤ Real.exp (a8 * V) := by linarith [Real.add_one_le_exp (a8 * V)]
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(a8 * V))).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
    have hrew : V * Real.exp (-(a8 * V)) =
        (8 / (ε * (ρ : ℝ))) * (a8 * V * Real.exp (-(a8 * V))) := by
      have hmul1 : (8 / (ε * (ρ : ℝ))) * a8 = 1 := by
        dsimp only [a8]; rw [div_mul_div_comm, mul_comm (8 : ℝ), div_self (by positivity)]
      rw [← mul_assoc, ← mul_assoc, hmul1, one_mul]
    rw [hexp_split, ← mul_assoc, hrew]
    have hstep := mul_le_mul_of_nonneg_left hlin (by positivity : 0 ≤ 8 / (ε * (ρ : ℝ)))
    have := mul_le_mul_of_nonneg_right hstep (Real.exp_pos (-(a8 * V))).le
    linarith
  have hint_lhs : IntegrableOn (fun y₁ => deSitter4DiamondVolume H y₁ x * E4 y₁) D
      (deSitter4Measure H) :=
    IntegrableOn.congr_fun hs12_int.integral_prod_left hinner hDm
  have hint_rhs : IntegrableOn (fun y₁ =>
      (8 / (ε * (ρ : ℝ))) * Real.exp (-(a8 * deSitter4DiamondVolume H y₁ x))) D
      (deSitter4Measure H) := by
    refine Integrable.of_bound
      ((measurable_const.mul (Real.continuous_exp.measurable.comp
        (measurable_const.mul hV_meas).neg)).aestronglyMeasurable) (8 / (ε * (ρ : ℝ))) ?_
    filter_upwards [ae_restrict_mem hDm] with y₁ hy₁
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (by positivity) (Real.exp_pos _))]
    have h1 : Real.exp (-(a8 * deSitter4DiamondVolume H y₁ x)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hV_nn y₁ hy₁])
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 8 / (ε * (ρ : ℝ)))
    linarith
  calc
    (∫ y₁ in D, deSitter4DiamondVolume H y₁ x * E4 y₁ ∂deSitter4Measure H)
        ≤ ∫ y₁ in D, (8 / (ε * (ρ : ℝ))) * Real.exp (-(a8 * deSitter4DiamondVolume H y₁ x))
            ∂deSitter4Measure H := setIntegral_mono_on hint_lhs hint_rhs hDm hpt_le
    _ = (8 / (ε * (ρ : ℝ))) * ∫ y₁ in D, Real.exp (-(a8 * deSitter4DiamondVolume H y₁ x))
          ∂deSitter4Measure H := integral_const_mul _ _
    _ ≤ (8 / (ε * (ρ : ℝ))) *
          (2 * Real.sqrt 6 * Real.pi *
            (((x.1 - p.1) / (-x.1)) ^ 2 * (1 + (x.1 - p.1) / (-x.1)) ^ 2) /
            (H ^ 2 * Real.sqrt a8)) :=
          mul_le_mul_of_nonneg_left
            ((le_div_iff₀' (by positivity : 0 < H ^ 2 * Real.sqrt a8)).mpr
              (integral_exp_ds4_le_local hH hx hpx ha8)) (by positivity)
    _ = _ := by
          have hsq8 : Real.sqrt a8 = Real.sqrt (ε * (ρ : ℝ)) / (2 * Real.sqrt 2) := by
            dsimp only [a8]
            rw [Real.sqrt_div hερ_pos.le,
              show Real.sqrt (8 : ℝ) = 2 * Real.sqrt 2 by
                rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
                  Real.sqrt_sq (by norm_num)]]
          have hsq62 : Real.sqrt 6 * Real.sqrt 2 = 2 * Real.sqrt 3 := by
            rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6),
              show (6 : ℝ) * 2 = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by positivity),
              Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          rw [hsq8]
          have hsa : Real.sqrt (ε * (ρ : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hερ_pos).ne'
          have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          set T2 : ℝ := ((x.1 - p.1) / (-x.1)) ^ 2 * (1 + (x.1 - p.1) / (-x.1)) ^ 2
          have h1 : 8 / (ε * (ρ : ℝ)) * (2 * Real.sqrt 6 * Real.pi * T2 /
                (H ^ 2 * (Real.sqrt (ε * (ρ : ℝ)) / (2 * Real.sqrt 2)))) =
              32 * (Real.sqrt 6 * Real.sqrt 2) * Real.pi * T2 /
                (H ^ 2 * (ε * (ρ : ℝ)) * Real.sqrt (ε * (ρ : ℝ))) := by
            field_simp [hH.ne', hερ_pos.ne', hsa, hs2]; ring
          rw [h1, hsq62]; ring

private theorem variance_smeared_offDiag_sharp_bound4 {H : ℝ} (hH : 0 < H)
    {p x : Event4} (hx : x.1 < 0) (hpx : p ∈ chronologicalPast x) (ρ r : ℝ≥0)
    (m : ENNReal) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hρ_pos : 0 < (ρ : ℝ)) (hε_pos : 0 < ε)
    [IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x))]
    [IsProbabilityMeasure (m⁻¹ • (deSitter4Measure H).restrict (openInterval p x))]
    (hfac : (r : ℝ) * (m⁻¹).toReal = (ρ : ℝ))
    {φD : Event4 → ℝ} (hφDm : Measurable φD) {M : ℝ} (hM0 : 0 ≤ M)
    (hφD_bd : ∀ y, |φD y| ≤ M)
    (hvol_eq : ∀ y ∈ openInterval p x,
      ((r * ((m⁻¹ • (deSitter4Measure H).restrict (openInterval p x))
        (openInterval y x)).toNNReal : ℝ≥0) : ℝ) = (ρ : ℝ) * deSitter4DiamondVolume H y x) :
    let D := openInterval p x
    let T := (x.1 - p.1) / (-x.1)
    ((∫ s, (∑ ij ∈ (Finset.range s.1).offDiag,
        (φD (s.2 ij.1) * bd4SmearWeight ε (natCountIn4 (openInterval (s.2 ij.1) x) s)) *
        (φD (s.2 ij.2) * bd4SmearWeight ε (natCountIn4 (openInterval (s.2 ij.2) x) s)))
      ∂spatialLaw r (m⁻¹ • (deSitter4Measure H).restrict D)) -
    (∫ s, (∑ i ∈ Finset.range s.1,
        φD (s.2 i) * bd4SmearWeight ε (natCountIn4 (openInterval (s.2 i) x) s))
      ∂spatialLaw r (m⁻¹ • (deSitter4Measure H).restrict D)) ^ 2) *
      (H ^ 2 * Real.sqrt (ε * (ρ : ℝ))) ≤
    M ^ 2 * (ρ : ℝ) * (1030000 * 18432 * Real.sqrt 6 * Real.pi ^ 3 * T ^ 2 * (1 + T) ^ 10 +
      3600000 * 64 * Real.sqrt 3 * Real.pi * T ^ 2 * (1 + T) ^ 2) := by
  classical
  dsimp only
  rw [← le_div_iff₀ (by positivity : 0 < H ^ 2 * Real.sqrt (ε * (ρ : ℝ)))]
  let D : Set Event4 := openInterval p x
  have hDm : MeasurableSet D := (isOpen_openInterval p x).measurableSet
  let μD : Measure Event4 := (deSitter4Measure H).restrict D
  let P : Measure Event4 := m⁻¹ • μD
  let bd4OffDiagKernelL (r' : ℝ≥0) (P' : Measure Event4) (x' : Event4) (ε' : ℝ)
      (y : Event4 × Event4) : ℝ :=
    ∫ a : ℕ, (∫ b : ℕ, (∫ c : ℕ,
      bd4SmearWeight ε' (a + c + (if y.2 ∈ openInterval y.1 x' then 1 else 0)) *
      bd4SmearWeight ε' (b + c + (if y.1 ∈ openInterval y.2 x' then 1 else 0))
    ∂poissonMeasure (r' * (P' (openInterval y.1 x' ∩ openInterval y.2 x')).toNNReal))
    ∂poissonMeasure (r' * (P' (openInterval y.2 x' \ openInterval y.1 x')).toNNReal))
    ∂poissonMeasure (r' * (P' (openInterval y.1 x' \ openInterval y.2 x')).toNNReal)
  have hερ_pos : 0 < ε * (ρ : ℝ) := mul_pos hε_pos hρ_pos
  let a4 : ℝ := ε * (ρ : ℝ) / 4
  have ha4 : 0 < a4 := by positivity
  let E4 : Event4 → ℝ := fun y => Real.exp (-(a4 * deSitter4DiamondVolume H y x))
  have hV_meas : Measurable fun y : Event4 => deSitter4DiamondVolume H y x := by
    unfold deSitter4DiamondVolume; fun_prop
  have hV_nn : ∀ y ∈ D, 0 ≤ deSitter4DiamondVolume H y x := fun y hy => by
    rw [← deSitter4Measure_openInterval_eq hH hx hy.2]; exact ENNReal.toReal_nonneg
  have hE4_meas : Measurable E4 :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hV_meas).neg
  have hE4_le1 : ∀ y ∈ D, E4 y ≤ 1 := fun y hy =>
    Real.exp_le_one_iff.mpr (by nlinarith [hV_nn y hy])
  have hE4_int : IntegrableOn E4 D (deSitter4Measure H) := by
    refine Integrable.of_bound hE4_meas.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem hDm] with y hy
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hE4_le1 y hy
  rw [expected_offSum4 r P x (bd4SmearWeight ε) 16 (abs_bd4SmearWeight_le hε0 hε1) hφDm M hφD_bd,
    expected_wSum4 r P x (bd4SmearWeight ε) 16 (abs_bd4SmearWeight_le hε0 hε1) hφDm M hφD_bd]
  let m1 : Event4 → ℝ := fun y => φD y * layerKernel (ε * ((ρ : ℝ) * deSitter4DiamondVolume H y x))
  have hm1_mean :
      (r : ℝ) * (∫ y : Event4, φD y * (∫ n : ℕ, bd4SmearWeight ε n ∂poissonMeasure
          (r * (P (openInterval y x)).toNNReal)) ∂P) =
      (ρ : ℝ) * ∫ y in D, m1 y ∂deSitter4Measure H := by
    dsimp only [P]
    rw [integral_smul_measure, smul_eq_mul, ← mul_assoc, hfac]
    congr 1
    refine setIntegral_congr_fun hDm fun y hy => ?_
    dsimp only [m1]; rw [integral_poisson_bd4SmearWeight _ hε0 hε1, hvol_eq y hy]
  have hm1_int : IntegrableOn m1 D (deSitter4Measure H) := by
    refine Integrable.of_bound (hφDm.mul (continuous_cubicKernel.measurable.comp
      (measurable_const.mul (measurable_const.mul hV_meas)))).aestronglyMeasurable (M * 16) ?_
    filter_upwards [ae_restrict_mem hDm] with y hy
    rw [Real.norm_eq_abs, abs_mul]
    have hker : |layerKernel (ε * ((ρ : ℝ) * deSitter4DiamondVolume H y x))| ≤ 16 := by
      rw [← hvol_eq y hy, ← integral_poisson_bd4SmearWeight _ hε0 hε1, ← Real.norm_eq_abs]
      exact (norm_integral_le_of_norm_le_const (C := (16 : ℝ)) (Filter.Eventually.of_forall fun n =>
        by rw [Real.norm_eq_abs]; exact abs_bd4SmearWeight_le hε0 hε1 n)).trans
        (by rw [probReal_univ, mul_one])
    exact mul_le_mul (hφD_bd y) hker (abs_nonneg _) hM0
  have hoff_scale :
      (r : ℝ) ^ 2 * (∫ y : Event4 × Event4, φD y.1 * φD y.2 * bd4OffDiagKernelL r P x ε y
        ∂(P.prod P)) =
      (ρ : ℝ) ^ 2 * ∫ y : Event4 × Event4, φD y.1 * φD y.2 * bd4OffDiagKernelL r P x ε y
        ∂(μD.prod μD) := by
    dsimp only [P]
    rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, integral_smul_measure,
      smul_eq_mul, ENNReal.toReal_mul, ← mul_assoc]
    have hfac2 : (r : ℝ) ^ 2 * ((m⁻¹).toReal * (m⁻¹).toReal) = (ρ : ℝ) ^ 2 := by
      rw [show (r : ℝ) ^ 2 * ((m⁻¹).toReal * (m⁻¹).toReal) = ((r : ℝ) * (m⁻¹).toReal) ^ 2 by ring,
        hfac]
    rw [hfac2]
  change (r : ℝ) ^ 2 * (∫ y : Event4 × Event4, φD y.1 * φD y.2 * bd4OffDiagKernelL r P x ε y
      ∂(P.prod P)) - _ ≤ _
  rw [hm1_mean, hoff_scale, mul_pow, show (∫ y in D, m1 y ∂deSitter4Measure H) ^ 2 =
    ∫ y : Event4 × Event4, m1 y.1 * m1 y.2 ∂(μD.prod μD) by rw [sq, ← integral_prod_mul],
    ← mul_sub]
  have hmem_prod : ∀ᵐ y : Event4 × Event4 ∂(μD.prod μD), y.1 ∈ D ∧ y.2 ∈ D :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hDm)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hDm))
  have hdisj_sum : ∀ y₁ y₂ : Event4, y₁ ∈ D →
      ((r * (P (openInterval y₁ x \ openInterval y₂ x)).toNNReal : ℝ≥0) : ℝ) +
      ((r * (P (openInterval y₁ x ∩ openInterval y₂ x)).toNNReal : ℝ≥0) : ℝ) =
      (ρ : ℝ) * deSitter4DiamondVolume H y₁ x := fun y₁ y₂ hy₁ => by
    have hA1 := (isOpen_openInterval y₁ x).measurableSet
    have hA2 := (isOpen_openInterval y₂ x).measurableSet
    have hdisj : Disjoint (openInterval y₁ x \ openInterval y₂ x)
        (openInterval y₁ x ∩ openInterval y₂ x) :=
      Set.disjoint_left.mpr fun _ h1 h2 => h1.2 h2.2
    have hPsum : P (openInterval y₁ x \ openInterval y₂ x) +
        P (openInterval y₁ x ∩ openInterval y₂ x) = P (openInterval y₁ x) := by
      rw [← measure_union hdisj (hA1.inter hA2), Set.sdiff_union_inter]
    have htoReal : P.real (openInterval y₁ x \ openInterval y₂ x) +
        P.real (openInterval y₁ x ∩ openInterval y₂ x) = P.real (openInterval y₁ x) := by
      rw [Measure.real, Measure.real, Measure.real,
        ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hPsum]
    have h1 : ((r * (P (openInterval y₁ x \ openInterval y₂ x)).toNNReal : ℝ≥0) : ℝ) +
        ((r * (P (openInterval y₁ x ∩ openInterval y₂ x)).toNNReal : ℝ≥0) : ℝ) =
        (r : ℝ) * P.real (openInterval y₁ x) := by
      simp only [NNReal.coe_mul]
      change (r : ℝ) * P.real _ + (r : ℝ) * P.real _ = _
      rw [← mul_add, htoReal]
    rw [h1]
    have hv := hvol_eq y₁ hy₁; rw [NNReal.coe_mul] at hv; exact hv
  have hK_int := variance_smeared_offDiag_integrable_local H p x ρ r m hε0 hε1 hfac hφDm hM0
    hφD_bd hdisj_sum
  have hm12_int : Integrable (fun y : Event4 × Event4 => m1 y.1 * m1 y.2) (μD.prod μD) :=
    hm1_int.mul_prod hm1_int
  rw [← integral_sub hK_int hm12_int]
  let S12 : Set (Event4 × Event4) := {y | y.2 ∈ openInterval y.1 x}
  let S21 : Set (Event4 × Event4) := {y | y.1 ∈ openInterval y.2 x}
  have hS12 : MeasurableSet S12 := measurableSet_openInterval_pair x
  have hS21 : MeasurableSet S21 := by
    have heq : S21 = Prod.swap ⁻¹' {q : Event4 × Event4 | q.2 ∈ openInterval q.1 x} := by
      ext q; rfl
    rw [heq]; exact (measurableSet_openInterval_pair x).preimage measurable_swap
  let B0 : Event4 × Event4 → ℝ := fun y =>
    (M ^ 2 * 1030000 * ε ^ 2 * (ρ : ℝ)) *
      (μD.real (openInterval y.1 x ∩ openInterval y.2 x) * (E4 y.1 * E4 y.2))
  let B1 : Event4 × Event4 → ℝ := fun y =>
    (M ^ 2 * 1800000 * ε) * S12.indicator (fun y => E4 y.1) y
  let B2 : Event4 × Event4 → ℝ := fun y =>
    (M ^ 2 * 1800000 * ε) * S21.indicator (fun y => E4 y.2) y
  have hcov_ae : ∀ᵐ y : Event4 × Event4 ∂(μD.prod μD),
      φD y.1 * φD y.2 * bd4OffDiagKernelL r P x ε y - m1 y.1 * m1 y.2 ≤
        B0 y + B1 y + B2 y := by
    filter_upwards [hmem_prod] with ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩
    set α := r * (P (openInterval y₁ x \ openInterval y₂ x)).toNNReal
    set β := r * (P (openInterval y₂ x \ openInterval y₁ x)).toNNReal
    set γ := r * (P (openInterval y₁ x ∩ openInterval y₂ x)).toNNReal
    have hαγ : (α : ℝ) + (γ : ℝ) = (ρ : ℝ) * deSitter4DiamondVolume H y₁ x := hdisj_sum y₁ y₂ hy₁
    have hβγ : (β : ℝ) + (γ : ℝ) = (ρ : ℝ) * deSitter4DiamondVolume H y₂ x := by
      have h := hdisj_sum y₂ y₁ hy₂; rwa [Set.inter_comm] at h
    have hγ_eq : (γ : ℝ) = (ρ : ℝ) * μD.real (openInterval y₁ x ∩ openInterval y₂ x) := by
      dsimp only [γ, P]; rw [NNReal.coe_mul]
      change (r : ℝ) * (m⁻¹ • μD).real _ = _
      rw [measureReal_ennreal_smul_apply, ← mul_assoc, hfac]
    have hE1 : Real.exp (-(ε * ((α : ℝ) + (γ : ℝ)) / 4)) = E4 y₁ := by
      rw [hαγ]; dsimp only [E4, a4]; congr 1; ring
    have hE2 : Real.exp (-(ε * ((β : ℝ) + (γ : ℝ)) / 4)) = E4 y₂ := by
      rw [hβγ]; dsimp only [E4, a4]; congr 1; ring
    have hγ_eta : ε ^ 2 * (γ : ℝ) =
        ε ^ 2 * ((ρ : ℝ) * μD.real (openInterval y₁ x ∩ openInterval y₂ x)) := by rw [hγ_eq]
    have h0 := cov_bd4_case0_eta_bound α β γ hε0 hε1
    dsimp only at h0; rw [hE1, hE2, hγ_eta] at h0
    have hK_bd : |bd4OffDiagKernelL r P x ε (y₁, y₂) -
        layerKernel (ε * ((ρ : ℝ) * deSitter4DiamondVolume H y₁ x)) *
        layerKernel (ε * ((ρ : ℝ) * deSitter4DiamondVolume H y₂ x))| ≤
        1030000 * (ε ^ 2 * ((ρ : ℝ) * μD.real (openInterval y₁ x ∩ openInterval y₂ x))) *
          E4 y₁ * E4 y₂ +
        1800000 * ε * S12.indicator (fun y => E4 y.1) (y₁, y₂) +
        1800000 * ε * S21.indicator (fun y => E4 y.2) (y₁, y₂) := by
      rw [← hαγ, ← hβγ]
      dsimp only [bd4OffDiagKernelL]
      by_cases h12 : y₂ ∈ openInterval y₁ x
      · have h21 : y₁ ∉ openInterval y₂ x := fun h => by
          have ht1 : y₁.1 < y₂.1 := by linarith [norm_nonneg (y₂.2 - y₁.2), h12.1]
          have ht2 : y₂.1 < y₁.1 := by linarith [norm_nonneg (y₁.2 - y₂.2), h.1]
          exact lt_asymm ht1 ht2
        rw [Set.indicator_of_mem (show (y₁, y₂) ∈ S12 from h12),
          Set.indicator_of_notMem (show (y₁, y₂) ∉ S21 from h21), mul_zero, add_zero]
        simp only [h12, h21, ↓reduceIte, add_zero]
        rw [integral_three_poisson_bd4_case1_diff α β γ hε0 hε1]
        have hsh := cov_bd4_shift_extra_bound_local α β γ hε0 hε1
        dsimp only at hsh; rw [hE1, hE2] at hsh
        have hsh' : |∫ a : ℕ, ∫ b : ℕ, ∫ c : ℕ,
            (bd4SmearWeight ε (a + c + 1) - bd4SmearWeight ε (a + c)) * bd4SmearWeight ε (b + c)
            ∂poissonMeasure γ ∂poissonMeasure β ∂poissonMeasure α| ≤
            1800000 * ε * E4 y₁ := by
          have h1 := mul_le_mul_of_nonneg_left (hE4_le1 y₂ hy₂)
            (by positivity : 0 ≤ 1800000 * ε * E4 y₁)
          linarith
        have htri := abs_add_le
          ((∫ a : ℕ, ∫ b : ℕ, ∫ c : ℕ, bd4SmearWeight ε (a + c) * bd4SmearWeight ε (b + c)
            ∂poissonMeasure γ ∂poissonMeasure β ∂poissonMeasure α) -
            layerKernel (ε * ((α : ℝ) + (γ : ℝ))) * layerKernel (ε * ((β : ℝ) + (γ : ℝ))))
          (∫ a : ℕ, ∫ b : ℕ, ∫ c : ℕ,
            (bd4SmearWeight ε (a + c + 1) - bd4SmearWeight ε (a + c)) * bd4SmearWeight ε (b + c)
            ∂poissonMeasure γ ∂poissonMeasure β ∂poissonMeasure α)
        have hrew : (∫ a : ℕ, ∫ b : ℕ, ∫ c : ℕ, bd4SmearWeight ε (a + c) * bd4SmearWeight ε (b + c)
            ∂poissonMeasure γ ∂poissonMeasure β ∂poissonMeasure α) +
            (∫ a : ℕ, ∫ b : ℕ, ∫ c : ℕ,
              (bd4SmearWeight ε (a + c + 1) - bd4SmearWeight ε (a + c)) * bd4SmearWeight ε (b + c)
              ∂poissonMeasure γ ∂poissonMeasure β ∂poissonMeasure α) -
            layerKernel (ε * ((α : ℝ) + (γ : ℝ))) * layerKernel (ε * ((β : ℝ) + (γ : ℝ))) =
            ((∫ a : ℕ, ∫ b : ℕ, ∫ c : ℕ, bd4SmearWeight ε (a + c) * bd4SmearWeight ε (b + c)
              ∂poissonMeasure γ ∂poissonMeasure β ∂poissonMeasure α) -
              layerKernel (ε * ((α : ℝ) + (γ : ℝ))) * layerKernel (ε * ((β : ℝ) + (γ : ℝ)))) +
            (∫ a : ℕ, ∫ b : ℕ, ∫ c : ℕ,
              (bd4SmearWeight ε (a + c + 1) - bd4SmearWeight ε (a + c)) * bd4SmearWeight ε (b + c)
              ∂poissonMeasure γ ∂poissonMeasure β ∂poissonMeasure α) := by ring
        rw [hrew]; linarith
      · by_cases h21 : y₁ ∈ openInterval y₂ x
        · rw [Set.indicator_of_notMem (show (y₁, y₂) ∉ S12 from h12),
            Set.indicator_of_mem (show (y₁, y₂) ∈ S21 from h21), mul_zero, add_zero]
          simp only [h12, h21, ↓reduceIte, add_zero]
          rw [integral_three_poisson_bd4_swap_local α β γ hε0 hε1,
            integral_three_poisson_bd4_case1_diff β α γ hε0 hε1]
          have h0s := cov_bd4_case0_eta_bound β α γ hε0 hε1
          dsimp only at h0s; rw [hE1, hE2, hγ_eta] at h0s
          have hsh := cov_bd4_shift_extra_bound_local β α γ hε0 hε1
          dsimp only at hsh; rw [hE1, hE2] at hsh
          have hsh' : |∫ b : ℕ, ∫ a : ℕ, ∫ c : ℕ,
              (bd4SmearWeight ε (b + c + 1) - bd4SmearWeight ε (b + c)) * bd4SmearWeight ε (a + c)
              ∂poissonMeasure γ ∂poissonMeasure α ∂poissonMeasure β| ≤
              1800000 * ε * E4 y₂ := by
            have h1 := mul_le_mul_of_nonneg_left (hE4_le1 y₁ hy₁)
              (by positivity : 0 ≤ 1800000 * ε * E4 y₂)
            linarith
          have htri := abs_add_le
            ((∫ b : ℕ, ∫ a : ℕ, ∫ c : ℕ, bd4SmearWeight ε (b + c) * bd4SmearWeight ε (a + c)
              ∂poissonMeasure γ ∂poissonMeasure α ∂poissonMeasure β) -
              layerKernel (ε * ((β : ℝ) + (γ : ℝ))) * layerKernel (ε * ((α : ℝ) + (γ : ℝ))))
            (∫ b : ℕ, ∫ a : ℕ, ∫ c : ℕ,
              (bd4SmearWeight ε (b + c + 1) - bd4SmearWeight ε (b + c)) * bd4SmearWeight ε (a + c)
              ∂poissonMeasure γ ∂poissonMeasure α ∂poissonMeasure β)
          have hrew : (∫ b : ℕ, ∫ a : ℕ, ∫ c : ℕ,
                bd4SmearWeight ε (b + c) * bd4SmearWeight ε (a + c)
                ∂poissonMeasure γ ∂poissonMeasure α ∂poissonMeasure β) +
              (∫ b : ℕ, ∫ a : ℕ, ∫ c : ℕ,
                (bd4SmearWeight ε (b + c + 1) - bd4SmearWeight ε (b + c)) * bd4SmearWeight ε (a + c)
                ∂poissonMeasure γ ∂poissonMeasure α ∂poissonMeasure β) -
              layerKernel (ε * ((α : ℝ) + (γ : ℝ))) * layerKernel (ε * ((β : ℝ) + (γ : ℝ))) =
              ((∫ b : ℕ, ∫ a : ℕ, ∫ c : ℕ, bd4SmearWeight ε (b + c) * bd4SmearWeight ε (a + c)
                ∂poissonMeasure γ ∂poissonMeasure α ∂poissonMeasure β) -
                layerKernel (ε * ((β : ℝ) + (γ : ℝ))) * layerKernel (ε * ((α : ℝ) + (γ : ℝ)))) +
              (∫ b : ℕ, ∫ a : ℕ, ∫ c : ℕ,
                (bd4SmearWeight ε (b + c + 1) - bd4SmearWeight ε (b + c)) * bd4SmearWeight ε (a + c)
                ∂poissonMeasure γ ∂poissonMeasure α ∂poissonMeasure β) := by ring
          rw [hrew]; linarith
        · rw [Set.indicator_of_notMem (show (y₁, y₂) ∉ S12 from h12),
            Set.indicator_of_notMem (show (y₁, y₂) ∉ S21 from h21), mul_zero, add_zero, add_zero]
          simp only [h12, h21, ↓reduceIte, add_zero]; exact h0
    have hfac_sub : φD y₁ * φD y₂ * bd4OffDiagKernelL r P x ε (y₁, y₂) - m1 y₁ * m1 y₂ =
        φD y₁ * φD y₂ * (bd4OffDiagKernelL r P x ε (y₁, y₂) -
          layerKernel (ε * ((ρ : ℝ) * deSitter4DiamondVolume H y₁ x)) *
          layerKernel (ε * ((ρ : ℝ) * deSitter4DiamondVolume H y₂ x))) := by dsimp only [m1]; ring
    rw [hfac_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    have hgg : |φD y₁| * |φD y₂| ≤ M ^ 2 := by
      rw [sq]; exact mul_le_mul (hφD_bd y₁) (hφD_bd y₂) (abs_nonneg _) hM0
    have hmul := mul_le_mul hgg hK_bd (abs_nonneg _) (sq_nonneg M)
    dsimp only [B0, B1, B2]; linarith
  have hB0_int : Integrable B0 (μD.prod μD) := by
    refine Integrable.of_bound
      ((measurable_const.mul ((measurable_inter_measure_local μD x).mul
        ((hE4_meas.comp measurable_fst).mul (hE4_meas.comp measurable_snd)))).aestronglyMeasurable)
      ((M ^ 2 * 1030000 * ε ^ 2 * (ρ : ℝ)) * μD.real Set.univ) ?_
    filter_upwards [hmem_prod] with ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩
    dsimp only [B0]
    rw [Real.norm_eq_abs, abs_of_nonneg (by
      exact mul_nonneg (by positivity)
        (mul_nonneg measureReal_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)))]
    have hle_m : μD.real (openInterval y₁ x ∩ openInterval y₂ x) ≤ μD.real Set.univ :=
      measureReal_mono (Set.subset_univ _)
    have hE12 : E4 y₁ * E4 y₂ ≤ 1 := by
      have := mul_le_mul (hE4_le1 y₁ hy₁) (hE4_le1 y₂ hy₂) (Real.exp_pos _).le zero_le_one
      linarith
    have hprod_le : μD.real (openInterval y₁ x ∩ openInterval y₂ x) * (E4 y₁ * E4 y₂) ≤
        μD.real Set.univ := by
      have := mul_le_mul hle_m hE12 (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        measureReal_nonneg
      linarith
    exact mul_le_mul_of_nonneg_left hprod_le (by positivity)
  have hB1_int : Integrable B1 (μD.prod μD) := by
    refine Integrable.of_bound
      ((measurable_const.mul ((hE4_meas.comp measurable_fst).indicator hS12)).aestronglyMeasurable)
      (M ^ 2 * 1800000 * ε) ?_
    filter_upwards [hmem_prod] with ⟨y₁, y₂⟩ ⟨hy₁, _⟩
    dsimp only [B1]
    by_cases h12 : (y₁, y₂) ∈ S12
    · rw [Set.indicator_of_mem h12, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)]
      have := mul_le_mul_of_nonneg_left (hE4_le1 y₁ hy₁) (by positivity : 0 ≤ M ^ 2 * 1800000 * ε)
      linarith
    · rw [Set.indicator_of_notMem h12, mul_zero, norm_zero]; positivity
  have hB2_int : Integrable B2 (μD.prod μD) := by
    refine Integrable.of_bound
      ((measurable_const.mul ((hE4_meas.comp measurable_snd).indicator hS21)).aestronglyMeasurable)
      (M ^ 2 * 1800000 * ε) ?_
    filter_upwards [hmem_prod] with ⟨y₁, y₂⟩ ⟨_, hy₂⟩
    dsimp only [B2]
    by_cases h21 : (y₁, y₂) ∈ S21
    · rw [Set.indicator_of_mem h21, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)]
      have := mul_le_mul_of_nonneg_left (hE4_le1 y₂ hy₂) (by positivity : 0 ≤ M ^ 2 * 1800000 * ε)
      linarith
    · rw [Set.indicator_of_notMem h21, mul_zero, norm_zero]; positivity
  have hdiff_le : (∫ y : Event4 × Event4,
        (φD y.1 * φD y.2 * bd4OffDiagKernelL r P x ε y - m1 y.1 * m1 y.2) ∂(μD.prod μD)) ≤
      (∫ y, B0 y ∂(μD.prod μD)) + (∫ y, B1 y ∂(μD.prod μD)) + (∫ y, B2 y ∂(μD.prod μD)) := by
    calc
      _ ≤ ∫ y, (B0 y + B1 y + B2 y) ∂(μD.prod μD) :=
            integral_mono_ae (hK_int.sub hm12_int) ((hB0_int.add hB1_int).add hB2_int) hcov_ae
      _ = _ := by
            have h12 : Integrable (fun y => B0 y + B1 y) (μD.prod μD) := hB0_int.add hB1_int
            rw [integral_add h12 hB2_int, integral_add hB0_int hB1_int]
  have hB0_val := (le_div_iff₀ (by positivity : 0 < H ^ 2 * (ε * (ρ : ℝ)) ^ 2 * Real.sqrt (ε * (ρ : ℝ)))).mpr
    (variance_smeared_offDiag_B0_le hH hx hpx ρ hερ_pos)
  dsimp only at hB0_val
  have hshift_single := (le_div_iff₀ (by positivity : 0 < H ^ 2 * (ε * (ρ : ℝ)) * Real.sqrt (ε * (ρ : ℝ)))).mpr
    (variance_smeared_offDiag_shift_le hH hx hpx ρ hερ_pos)
  dsimp only at hshift_single
  have hB2_eq_B1 : (∫ y : Event4 × Event4, S21.indicator (fun y => E4 y.2) y ∂(μD.prod μD)) =
      ∫ y : Event4 × Event4, S12.indicator (fun y => E4 y.1) y ∂(μD.prod μD) := by
    have hmp : MeasurePreserving Prod.swap (μD.prod μD) (μD.prod μD) := Measure.measurePreserving_swap
    rw [← hmp.integral_comp MeasurableEquiv.prodComm.measurableEmbedding
      (S12.indicator (fun y : Event4 × Event4 => E4 y.1))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨y₁, y₂⟩ => ?_)
    dsimp only [Prod.swap]
    by_cases h : y₁ ∈ openInterval y₂ x
    · rw [Set.indicator_of_mem (show (y₁, y₂) ∈ S21 from h),
        Set.indicator_of_mem (show (y₂, y₁) ∈ S12 from h)]
    · rw [Set.indicator_of_notMem (show (y₁, y₂) ∉ S21 from h),
        Set.indicator_of_notMem (show (y₂, y₁) ∉ S12 from h)]
  have hB0_tot : (∫ y, B0 y ∂(μD.prod μD)) ≤
      (M ^ 2 * 1030000 * ε ^ 2 * (ρ : ℝ)) *
        (18432 * Real.sqrt 6 * Real.pi ^ 3 * ((x.1 - p.1) / (-x.1)) ^ 2 *
          (1 + (x.1 - p.1) / (-x.1)) ^ 10 /
          (H ^ 2 * (ε * (ρ : ℝ)) ^ 2 * Real.sqrt (ε * (ρ : ℝ)))) := by
    dsimp only [B0]; rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hB0_val (by positivity)
  have hB1_tot : (∫ y, B1 y ∂(μD.prod μD)) ≤
      (M ^ 2 * 1800000 * ε) *
        (64 * Real.sqrt 3 * Real.pi * ((x.1 - p.1) / (-x.1)) ^ 2 * (1 + (x.1 - p.1) / (-x.1)) ^ 2 /
          (H ^ 2 * (ε * (ρ : ℝ)) * Real.sqrt (ε * (ρ : ℝ)))) := by
    dsimp only [B1]; rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hshift_single (by positivity)
  have hB2_tot : (∫ y, B2 y ∂(μD.prod μD)) ≤
      (M ^ 2 * 1800000 * ε) *
        (64 * Real.sqrt 3 * Real.pi * ((x.1 - p.1) / (-x.1)) ^ 2 * (1 + (x.1 - p.1) / (-x.1)) ^ 2 /
          (H ^ 2 * (ε * (ρ : ℝ)) * Real.sqrt (ε * (ρ : ℝ)))) := by
    dsimp only [B2]; rw [integral_const_mul, hB2_eq_B1]
    exact mul_le_mul_of_nonneg_left hshift_single (by positivity)
  have hsum_int : (∫ y : Event4 × Event4,
      (φD y.1 * φD y.2 * bd4OffDiagKernelL r P x ε y - m1 y.1 * m1 y.2) ∂(μD.prod μD)) ≤
      (M ^ 2 * 1030000 * ε ^ 2 * (ρ : ℝ)) *
        (18432 * Real.sqrt 6 * Real.pi ^ 3 * ((x.1 - p.1) / (-x.1)) ^ 2 *
          (1 + (x.1 - p.1) / (-x.1)) ^ 10 /
          (H ^ 2 * (ε * (ρ : ℝ)) ^ 2 * Real.sqrt (ε * (ρ : ℝ)))) +
      (M ^ 2 * 1800000 * ε) *
        (64 * Real.sqrt 3 * Real.pi * ((x.1 - p.1) / (-x.1)) ^ 2 * (1 + (x.1 - p.1) / (-x.1)) ^ 2 /
          (H ^ 2 * (ε * (ρ : ℝ)) * Real.sqrt (ε * (ρ : ℝ)))) +
      (M ^ 2 * 1800000 * ε) *
        (64 * Real.sqrt 3 * Real.pi * ((x.1 - p.1) / (-x.1)) ^ 2 * (1 + (x.1 - p.1) / (-x.1)) ^ 2 /
          (H ^ 2 * (ε * (ρ : ℝ)) * Real.sqrt (ε * (ρ : ℝ)))) := by linarith
  have hsum := mul_le_mul_of_nonneg_left hsum_int (sq_nonneg (ρ : ℝ))
  refine hsum.trans (le_of_eq ?_)
  have hsa : Real.sqrt (ε * (ρ : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hερ_pos).ne'
  field_simp [hH.ne', hε_pos.ne', hρ_pos.ne', hsa]
  ring

theorem variance_smearedSprinkledOperator4_sharp_le
    {H : ℝ} (hH : 0 < H) {p x : Event4} (hx : x.1 < 0)
    (hpx : p ∈ chronologicalPast x) (ρ : ℝ≥0) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {φ : Event4 → ℝ} (hφ : Measurable φ) {M : ℝ}
    (hbound : ∀ y ∈ openInterval p x, |φ y| ≤ M) :
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hx
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
      neZero_deSitter4Measure_openInterval hH hx hpx
    Var[smearedSprinkledOperator4 (ρ : ℝ) ε φ x;
      finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))] ≤
      smearedVarBound4Sharp H p x M (ρ : ℝ) ε := by
  let : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
    isFiniteMeasure_deSitter4Measure_openInterval hH hx
  let : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
    neZero_deSitter4Measure_openInterval hH hx hpx
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hbound _ (midpoint_mem_openInterval hpx))
  set T : ℝ := (x.1 - p.1) / (-x.1)
  have hT_pos : 0 < T := by
    have h1 : ‖x.2 - p.2‖ < x.1 - p.1 := hpx
    exact div_pos (by linarith [norm_nonneg (x.2 - p.2)]) (neg_pos.mpr hx)
  by_cases hερ : ε * (ρ : ℝ) = 0
  · have hzero : smearedSprinkledOperator4 (ρ : ℝ) ε φ x = fun _ => 0 := by
      funext s; unfold smearedSprinkledOperator4; rw [hερ, Real.sqrt_zero, mul_zero, zero_mul]
    have hvar0 : Var[fun _ : ℕ × (ℕ → Event4) => (0 : ℝ);
        finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))] = 0 := by
      rw [variance_eq_sub (memLp_const _)]; simp
    rw [hzero, hvar0]; unfold smearedVarBound4Sharp; dsimp only; positivity
  · have hερ_pos : 0 < ε * (ρ : ℝ) := lt_of_le_of_ne (mul_nonneg hε0 ρ.coe_nonneg) (Ne.symm hερ)
    have hε_pos : 0 < ε := by
      by_contra hle; have h0 : ε = 0 := le_antisymm (not_lt.mp hle) hε0
      rw [h0, zero_mul] at hερ_pos; exact lt_irrefl 0 hερ_pos
    have hρ_pos : 0 < (ρ : ℝ) := by
      by_contra hle; have h0 : (ρ : ℝ) = 0 := le_antisymm (not_lt.mp hle) ρ.coe_nonneg
      rw [h0, mul_zero] at hερ_pos; exact lt_irrefl 0 hερ_pos
    let D : Set Event4 := openInterval p x
    have hDm : MeasurableSet D := (isOpen_openInterval p x).measurableSet
    let μD : Measure Event4 := (deSitter4Measure H).restrict D
    let m : ENNReal := μD Set.univ
    have hm0 : m ≠ 0 := fun h => NeZero.ne μD (Measure.measure_univ_eq_zero.mp h)
    have hmt : m ≠ ⊤ := measure_ne_top _ _
    have hmr : m.toReal ≠ 0 := (ENNReal.toReal_pos hm0 hmt).ne'
    let P : Measure Event4 := m⁻¹ • μD
    have hPprob : IsProbabilityMeasure P := by
      refine ⟨?_⟩; simp only [P, smul_apply, smul_eq_mul]; exact ENNReal.inv_mul_cancel hm0 hmt
    let r : ℝ≥0 := ρ * m.toNNReal
    have hfac : (r : ℝ) * (m⁻¹).toReal = (ρ : ℝ) := by
      have hrate : (r : ℝ) = (ρ : ℝ) * m.toReal := by dsimp only [r]; rw [NNReal.coe_mul]; rfl
      rw [hrate, ENNReal.toReal_inv, mul_assoc, mul_inv_cancel₀ hmr, mul_one]
    let φD : Event4 → ℝ := D.indicator φ
    have hφDm : Measurable φD := hφ.indicator hDm
    have hφD_bd : ∀ y, |φD y| ≤ M := fun y => by
      by_cases hy : y ∈ D
      · simpa [φD, Set.indicator_of_mem hy] using hbound y hy
      · simpa [φD, Set.indicator_of_notMem hy] using hM0
    let wSum4 (x : Event4) (w : ℕ → ℝ) (g : Event4 → ℝ) (s : ℕ × (ℕ → Event4)) : ℝ :=
      ∑ i ∈ Finset.range s.1, g (s.2 i) * w (natCountIn4 (openInterval (s.2 i) x) s)
    let offSum4 (x : Event4) (w : ℕ → ℝ) (g : Event4 → ℝ) (s : ℕ × (ℕ → Event4)) : ℝ :=
      ∑ ij ∈ (Finset.range s.1).offDiag,
        (g (s.2 ij.1) * w (natCountIn4 (openInterval (s.2 ij.1) x) s)) *
        (g (s.2 ij.2) * w (natCountIn4 (openInterval (s.2 ij.2) x) s))
    have hmem_w : MemLp (wSum4 x (bd4SmearWeight ε) φD) 2 (spatialLaw r P) :=
      memLp_wSum4 r P x (bd4SmearWeight ε) 16 (abs_bd4SmearWeight_le hε0 hε1) hφDm M hφD_bd
    have hvar_lin :
        Var[smearedSprinkledOperator4 (ρ : ℝ) ε φ x; finiteVolumeLaw ρ μD] =
        (8 / 3 * (ρ : ℝ) * ε ^ 3) * Var[wSum4 x (bd4SmearWeight ε) φD; spatialLaw r P] := by
      have hrew : smearedSprinkledOperator4 (ρ : ℝ) ε φ x =
          fun s => (-(4 / Real.sqrt 6) * Real.sqrt (ε * (ρ : ℝ)) * φ x) +
            ((4 / Real.sqrt 6) * Real.sqrt (ε * (ρ : ℝ)) * ε) * smearedTipSum4 ε φ x s := by
        funext s; unfold smearedSprinkledOperator4; ring
      have hmem_tip : MemLp (smearedTipSum4 ε φ x) 2 (finiteVolumeLaw ρ μD) :=
        hmem_w.ae_eq (smearedTipSum4_ae_eq_wSum4 hH hx hpx ρ ε φ).symm
      rw [hrew, variance_const_add (hmem_tip.const_mul _).aestronglyMeasurable, variance_const_mul,
        variance_congr (smearedTipSum4_ae_eq_wSum4 hH hx hpx ρ ε φ)]
      have hpref : ((4 / Real.sqrt 6) * Real.sqrt (ε * (ρ : ℝ)) * ε) ^ 2 =
          8 / 3 * (ρ : ℝ) * ε ^ 3 := by
        rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6),
          Real.sq_sqrt hερ_pos.le]; ring
      rw [hpref]; rfl
    rw [hvar_lin]
    set a_shell : ℝ := ε * (ρ : ℝ) / 4
    have ha_pos : 0 < a_shell := by positivity
    let E_exp : Event4 → ℝ := fun y => Real.exp (-(a_shell * deSitter4DiamondVolume H y x))
    have hV_meas : Measurable fun y : Event4 => deSitter4DiamondVolume H y x := by
      unfold deSitter4DiamondVolume; fun_prop
    have hV_nn : ∀ y ∈ D, 0 ≤ deSitter4DiamondVolume H y x := fun y hy => by
      rw [← deSitter4Measure_openInterval_eq hH hx hy.2]; exact ENNReal.toReal_nonneg
    have hE_int : IntegrableOn E_exp D (deSitter4Measure H) := by
      refine Integrable.of_bound
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul hV_meas).neg).aestronglyMeasurable 1 ?_
      filter_upwards [ae_restrict_mem hDm] with y hy
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [hV_nn y hy])
    have hE_bound : (∫ y in D, E_exp y ∂deSitter4Measure H) ≤
        4 * Real.sqrt 6 * Real.pi * (T ^ 2 * (1 + T) ^ 2) / (H ^ 2 * Real.sqrt (ε * (ρ : ℝ))) := by
      have h1 := (le_div_iff₀' (by positivity : 0 < H ^ 2 * Real.sqrt a_shell)).mpr
        (integral_exp_ds4_le_local hH hx hpx ha_pos)
      have hsq : Real.sqrt a_shell = Real.sqrt (ε * (ρ : ℝ)) / 2 := by
        dsimp only [a_shell]
        rw [Real.sqrt_div hερ_pos.le, show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      rw [hsq] at h1
      refine h1.trans (le_of_eq ?_)
      have hsa : Real.sqrt (ε * (ρ : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hερ_pos).ne'
      dsimp only [T]; field_simp [hH.ne', hsa]; ring
    have hvol_eq : ∀ y ∈ D,
        ((r * (P (openInterval y x)).toNNReal : ℝ≥0) : ℝ) =
          (ρ : ℝ) * deSitter4DiamondVolume H y x := fun y hy => by
      rw [NNReal.coe_mul]
      change (r : ℝ) * P.real (openInterval y x) = _
      dsimp only [P]
      rw [measureReal_ennreal_smul_apply, ← mul_assoc, hfac, Measure.real,
        Measure.restrict_eq_self _ (openInterval_subset_of_mem_local hy),
        deSitter4Measure_openInterval_eq hH hx hy.2]
    have hdiag_int : Integrable
        (wSum4 x (fun n => (bd4SmearWeight ε n) ^ 2) (fun y => (φD y) ^ 2)) (spatialLaw r P) :=
      (memLp_wSum4 r P x (fun n => (bd4SmearWeight ε n) ^ 2) 256
        (fun n => by
          rw [abs_of_nonneg (sq_nonneg _)]
          have hsq := sq_le_sq' (by linarith [abs_nonneg (bd4SmearWeight ε n)])
            (abs_bd4SmearWeight_le hε0 hε1 n)
          rw [sq_abs] at hsq; linarith)
        (hφDm.pow_const 2) (M ^ 2)
        (fun y => by
          rw [abs_of_nonneg (sq_nonneg _)]
          have hsq := sq_le_sq' (by linarith [abs_nonneg (φD y)]) (hφD_bd y)
          rwa [sq_abs] at hsq)).integrable one_le_two
    have hoff_int : Integrable (offSum4 x (bd4SmearWeight ε) φD) (spatialLaw r P) := by
      have hdiff : offSum4 x (bd4SmearWeight ε) φD =
          (fun s => (wSum4 x (bd4SmearWeight ε) φD s) ^ 2) -
          wSum4 x (fun n => (bd4SmearWeight ε n) ^ 2) (fun y => (φD y) ^ 2) := by
        funext s; dsimp only [Pi.sub_apply]; linarith [wSum4_sq_eq x (bd4SmearWeight ε) φD s]
      rw [hdiff]; exact hmem_w.integrable_sq.sub hdiag_int
    have hvar_split : Var[wSum4 x (bd4SmearWeight ε) φD; spatialLaw r P] =
        (∫ s, wSum4 x (fun n => (bd4SmearWeight ε n) ^ 2) (fun y => (φD y) ^ 2) s
          ∂spatialLaw r P) +
        ((∫ s, offSum4 x (bd4SmearWeight ε) φD s ∂spatialLaw r P) -
          (∫ s, wSum4 x (bd4SmearWeight ε) φD s ∂spatialLaw r P) ^ 2) := by
      rw [variance_eq_sub hmem_w]; simp only [Pi.pow_apply]
      have hsq_int : (∫ s, (wSum4 x (bd4SmearWeight ε) φD s) ^ 2 ∂spatialLaw r P) =
          (∫ s, wSum4 x (fun n => (bd4SmearWeight ε n) ^ 2) (fun y => (φD y) ^ 2) s
            ∂spatialLaw r P) + (∫ s, offSum4 x (bd4SmearWeight ε) φD s ∂spatialLaw r P) := by
        dsimp only [wSum4, offSum4]; simp_rw [wSum4_sq_eq]; exact integral_add hdiag_int hoff_int
      linarith
    have hdiag_le := (variance_smeared_diag_bound_local H p x ρ r m hε0 hε1 hρ_pos hfac
      hφDm hφD_bd hvol_eq hE_int).trans
      (mul_le_mul_of_nonneg_left hE_bound (by positivity : 0 ≤ (ρ : ℝ) * M ^ 2 * 200000))
    have hoff_le := (le_div_iff₀ (by positivity : 0 < H ^ 2 * Real.sqrt (ε * (ρ : ℝ)))).mpr
      (variance_smeared_offDiag_sharp_bound4 hH hx hpx ρ r m hε0 hε1 hρ_pos hε_pos
        hfac hφDm hM0 hφD_bd hvol_eq)
    have h1T8 : (1 + T) ^ 2 ≤ (1 + T) ^ 10 := by
      have h1 : (1 : ℝ) ≤ 1 + T := by linarith
      have h8 : (1 : ℝ) ≤ (1 + T) ^ 8 := one_le_pow₀ h1
      have := mul_le_mul_of_nonneg_left h8 (sq_nonneg (1 + T))
      linarith [show (1 + T) ^ 2 * (1 + T) ^ 8 = (1 + T) ^ 10 by ring]
    have hsq6 : Real.sqrt 6 ≤ 5 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hsq3 : Real.sqrt 3 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hpi : Real.pi ≤ 4 := Real.pi_lt_four.le
    have hpi3 : Real.pi ^ 3 ≤ 64 := by
      have := pow_le_pow_left₀ Real.pi_pos.le hpi 3; norm_num at this; exact this
    have hconst_le :
        8 / 3 * (800000 * Real.sqrt 6 * Real.pi +
          1030000 * 18432 * Real.sqrt 6 * Real.pi ^ 3 +
          3600000 * 64 * Real.sqrt 3 * Real.pi) ≤ (10 ^ 13 : ℝ) := by
      have h1 : 800000 * Real.sqrt 6 * Real.pi ≤ 800000 * (5 / 2) * 4 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsq6 (by norm_num)) hpi Real.pi_pos.le (by norm_num)
      have h2 : 1030000 * 18432 * Real.sqrt 6 * Real.pi ^ 3 ≤ 1030000 * 18432 * (5 / 2) * 64 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsq6 (by norm_num)) hpi3 (by positivity) (by norm_num)
      have h3 : 3600000 * 64 * Real.sqrt 3 * Real.pi ≤ 3600000 * 64 * 2 * 4 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsq3 (by norm_num)) hpi Real.pi_pos.le (by norm_num)
      linarith
    have hcomb : Var[wSum4 x (bd4SmearWeight ε) φD; spatialLaw r P] ≤
        (800000 * Real.sqrt 6 * Real.pi + 1030000 * 18432 * Real.sqrt 6 * Real.pi ^ 3 +
          3600000 * 64 * Real.sqrt 3 * Real.pi) *
          (M ^ 2 * (ρ : ℝ) * T ^ 2 * (1 + T) ^ 10 / (H ^ 2 * Real.sqrt (ε * (ρ : ℝ)))) := by
      have hden : 0 < H ^ 2 * Real.sqrt (ε * (ρ : ℝ)) := by positivity
      have hdiag_t : (ρ : ℝ) * M ^ 2 * 200000 *
          (4 * Real.sqrt 6 * Real.pi * (T ^ 2 * (1 + T) ^ 2) / (H ^ 2 * Real.sqrt (ε * (ρ : ℝ)))) ≤
          (800000 * Real.sqrt 6 * Real.pi) *
            (M ^ 2 * (ρ : ℝ) * T ^ 2 * (1 + T) ^ 10 / (H ^ 2 * Real.sqrt (ε * (ρ : ℝ)))) := by
        rw [show (ρ : ℝ) * M ^ 2 * 200000 *
            (4 * Real.sqrt 6 * Real.pi * (T ^ 2 * (1 + T) ^ 2) /
              (H ^ 2 * Real.sqrt (ε * (ρ : ℝ)))) =
            (800000 * Real.sqrt 6 * Real.pi * M ^ 2 * (ρ : ℝ) * T ^ 2 /
              (H ^ 2 * Real.sqrt (ε * (ρ : ℝ)))) * (1 + T) ^ 2 by ring,
          show (800000 * Real.sqrt 6 * Real.pi) *
            (M ^ 2 * (ρ : ℝ) * T ^ 2 * (1 + T) ^ 10 / (H ^ 2 * Real.sqrt (ε * (ρ : ℝ)))) =
            (800000 * Real.sqrt 6 * Real.pi * M ^ 2 * (ρ : ℝ) * T ^ 2 /
              (H ^ 2 * Real.sqrt (ε * (ρ : ℝ)))) * (1 + T) ^ 10 by ring]
        exact mul_le_mul_of_nonneg_left h1T8 (by positivity)
      have hoff_t : M ^ 2 * (ρ : ℝ) *
          (1030000 * 18432 * Real.sqrt 6 * Real.pi ^ 3 * T ^ 2 * (1 + T) ^ 10 +
            3600000 * 64 * Real.sqrt 3 * Real.pi * T ^ 2 * (1 + T) ^ 2) /
          (H ^ 2 * Real.sqrt (ε * (ρ : ℝ))) ≤
          (1030000 * 18432 * Real.sqrt 6 * Real.pi ^ 3 + 3600000 * 64 * Real.sqrt 3 * Real.pi) *
            (M ^ 2 * (ρ : ℝ) * T ^ 2 * (1 + T) ^ 10 / (H ^ 2 * Real.sqrt (ε * (ρ : ℝ)))) := by
        rw [← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ hden.le
        have hstep := mul_le_mul_of_nonneg_left h1T8
          (by positivity : 0 ≤ M ^ 2 * (ρ : ℝ) * (3600000 * 64 * Real.sqrt 3 * Real.pi * T ^ 2))
        linarith
      rw [hvar_split]
      have hT_eq : (x.1 - p.1) / (-x.1) = T := rfl
      rw [hT_eq] at hoff_le
      linarith
    have hmul_pref := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 8 / 3 * (ρ : ℝ) * ε ^ 3)
    refine hmul_pref.trans ?_
    unfold smearedVarBound4Sharp; dsimp only
    have hrew_lhs : (8 / 3 * (ρ : ℝ) * ε ^ 3) *
        ((800000 * Real.sqrt 6 * Real.pi + 1030000 * 18432 * Real.sqrt 6 * Real.pi ^ 3 +
          3600000 * 64 * Real.sqrt 3 * Real.pi) *
          (M ^ 2 * (ρ : ℝ) * T ^ 2 * (1 + T) ^ 10 / (H ^ 2 * Real.sqrt (ε * (ρ : ℝ))))) =
        (8 / 3 * (800000 * Real.sqrt 6 * Real.pi +
          1030000 * 18432 * Real.sqrt 6 * Real.pi ^ 3 +
          3600000 * 64 * Real.sqrt 3 * Real.pi)) *
          ((M ^ 2 * T ^ 2 * (1 + T) ^ 10 / H ^ 2) *
            ((ρ : ℝ) * ε ^ 2 * Real.sqrt (ε * (ρ : ℝ)))) := by
      have hsa : Real.sqrt (ε * (ρ : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hερ_pos).ne'
      have hsq : Real.sqrt (ε * (ρ : ℝ)) ^ 2 = ε * (ρ : ℝ) := Real.sq_sqrt hερ_pos.le
      field_simp [hH.ne', hsa]
      rw [mul_comm (ρ : ℝ) ε, hsq]; ring
    rw [hrew_lhs, mul_assoc (10 ^ 13 : ℝ)]
    exact mul_le_mul_of_nonneg_right hconst_le (by positivity)

private theorem continuous_bound_on_openInterval_local (p x : Event4) {φ : Event4 → ℝ}
    (hφ : Continuous φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ openInterval p x, |φ y| ≤ M := by
  let K : Set Event4 := Set.Icc p.1 x.1 ×ˢ Metric.closedBall p.2 (x.1 - p.1)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hφ.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun y hy => ?_⟩
  have h1 : ‖φ y‖ ≤ C := hC y (openInterval_subset_box hy)
  rw [Real.norm_eq_abs] at h1
  exact h1.trans (le_max_left _ _)

private theorem coe_nnreal_tendsto_atTop_local :
    Tendsto (fun ρ : ℝ≥0 => (ρ : ℝ)) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b =>
    ⟨⟨max b 0, le_max_right _ _⟩, fun _ hx => le_trans (le_max_left _ _) hx⟩

private theorem rpow_neg_tendsto_zero_local {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ρ : ℝ≥0 => (ρ : ℝ) ^ (-c)) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun ρ : ℝ≥0 => (1 : ℝ) / (ρ : ℝ) ^ c) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      ((tendsto_rpow_atTop hc).comp coe_nnreal_tendsto_atTop_local)
  refine hdiv.congr' ?_
  filter_upwards [coe_nnreal_tendsto_atTop_local.eventually (eventually_ge_atTop (1 : ℝ))]
    with ρ hρ1
  rw [Real.rpow_neg (by linarith), one_div]

private theorem power_diag_rpow_eq_local {ρ : ℝ} (hρ : 0 < ρ) (α : ℝ) :
    ρ * (ρ ^ (-α)) ^ 2 * Real.sqrt (ρ ^ (-α) * ρ) = ρ ^ (-(5 * α / 2 - 3 / 2)) := by
  have hsq : (ρ ^ (-α)) ^ 2 = ρ ^ (-2 * α) := by
    rw [← Real.rpow_natCast (ρ ^ (-α)) 2, ← Real.rpow_mul hρ.le]; congr 1; norm_num; ring
  have hprod : ρ ^ (-α) * ρ = ρ ^ (1 - α) := by
    rw [show ρ ^ (-α) * ρ = ρ ^ (-α) * ρ ^ (1 : ℝ) by rw [Real.rpow_one], ← Real.rpow_add hρ]
    congr 1; ring
  have hrt : Real.sqrt (ρ ^ (-α) * ρ) = ρ ^ ((1 - α) / 2) := by
    rw [hprod, Real.sqrt_eq_rpow, ← Real.rpow_mul hρ.le]; congr 1; ring
  rw [hsq, hrt, show ρ * ρ ^ (-2 * α) = ρ ^ (1 : ℝ) * ρ ^ (-2 * α) by rw [Real.rpow_one],
    ← Real.rpow_add hρ, ← Real.rpow_add hρ]
  congr 1; ring

private theorem l2_error_eq_variance_add_bias_sq_local {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) (a : ℝ) :
    (∫ s, (X s - a) ^ 2 ∂μ) = Var[X; μ] + ((∫ s, X s ∂μ) - a) ^ 2 := by
  have hX1 : Integrable X μ := hX.integrable one_le_two
  have hX2 : Integrable (fun s => (X s) ^ 2) μ := hX.integrable_sq
  have hsub_int : Integrable (fun s => (X s) ^ 2 - (2 * a) * X s) μ :=
    hX2.sub (hX1.const_mul (2 * a))
  have hexp : (fun s => (X s - a) ^ 2) = fun s => (X s) ^ 2 - (2 * a) * X s + a ^ 2 := by
    funext s; ring
  rw [hexp, integral_add hsub_int (integrable_const (a ^ 2)),
    integral_sub hX2 (hX1.const_mul (2 * a)), integral_const_mul, integral_const,
    probReal_univ, one_smul, variance_eq_sub hX]
  simp only [Pi.pow_apply]; ring

private theorem markov_l2_prob_le_local {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ)
    (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    μ.real {s | δ ≤ |X s - a|} ≤ (∫ s, (X s - a) ^ 2 ∂μ) / δ ^ 2 := by
  have hint : Integrable (fun s => (X s - a) ^ 2) μ := (hX.sub (memLp_const a)).integrable_sq
  have hsub : {s | δ ≤ |X s - a|} ⊆ {s | δ ^ 2 ≤ (X s - a) ^ 2} := fun s hs => by
    have h1 : δ ^ 2 ≤ |X s - a| ^ 2 := by rw [sq, sq]; exact mul_self_le_mul_self hδ.le hs
    rwa [sq_abs] at h1
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun s => sq_nonneg (X s - a))
    hint (δ ^ 2)
  exact (measureReal_mono hsub).trans ((le_div_iff₀ (sq_pos_of_pos hδ)).mpr (by linarith))

private theorem dyadic_borel_cantelli_ae_local
    {Ω : Type*} [MeasurableSpace Ω] (ν : ℕ → Measure Ω) [∀ m, IsProbabilityMeasure (ν m)]
    (X : ℕ → Ω → ℝ) (hXm : ∀ m, Measurable (X m)) (hX2 : ∀ m, MemLp (X m) 2 (ν m))
    (L : ℝ) (hmean : Tendsto (fun m : ℕ => ∫ s, X m s ∂ν m) atTop (𝓝 L))
    (B : ℕ → ℝ) (hB_nn : ∀ m, 0 ≤ B m) (hB_sum : Summable B)
    (hvar : ∀ m, Var[X m; ν m] ≤ B m) :
    ∀ᵐ seq ∂(Measure.infinitePi ν), Tendsto (fun m : ℕ => X m (seq m)) atTop (𝓝 L) := by
  let μ_seq : Measure (ℕ → Ω) := Measure.infinitePi ν
  have hae_k : ∀ k : ℕ, ∀ᵐ seq ∂μ_seq, ∀ᶠ m in atTop,
      |X m (seq m) - L| < 1 / ((k : ℝ) + 1) := by
    intro k
    set δ : ℝ := 1 / ((k : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    obtain ⟨m₀, hm₀⟩ := Metric.tendsto_atTop.mp hmean (δ / 2) (half_pos hδ)
    let E : ℕ → Set (ℕ → Ω) := fun m => {seq | δ ≤ |X m (seq m) - L|}
    let u : ℕ → ℝ := fun m => (if m < m₀ then (1 : ℝ) else 0) + B m / (δ / 2) ^ 2
    have hu_nn : ∀ m : ℕ, 0 ≤ u m := fun m => by
      dsimp only [u]; split_ifs <;> linarith [div_nonneg (hB_nn m) (sq_nonneg (δ / 2))]
    have hu_sum : Summable u :=
      (summable_of_ne_finset_zero (s := Finset.range m₀) fun m hm => by
        simp [show ¬ m < m₀ by simpa [Finset.mem_range] using hm]).add (hB_sum.div_const _)
    have hEm_le : ∀ m : ℕ, μ_seq (E m) ≤ ENNReal.ofReal (u m) := by
      intro m
      by_cases hlt : m < m₀
      · have hle1 : μ_seq (E m) ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq measure_univ
        have hu1 : (1 : ℝ) ≤ u m := by
          dsimp only [u]; rw [ite_eq_left hlt]
          linarith [div_nonneg (hB_nn m) (sq_nonneg (δ / 2))]
        exact (by simpa using hle1 : μ_seq (E m) ≤ ENNReal.ofReal 1).trans
          (ENNReal.ofReal_le_ofReal hu1)
      · have hbias : |(∫ s, X m s ∂ν m) - L| < δ / 2 := by
          have h := hm₀ m (Nat.le_of_not_lt hlt); rwa [Real.dist_eq] at h
        let Am : Set Ω := {s | δ / 2 ≤ |X m s - ∫ s', X m s' ∂ν m|}
        have hAm_meas : MeasurableSet Am :=
          measurableSet_le measurable_const ((hXm m).sub measurable_const).abs
        have hsub : E m ⊆ (fun seq : ℕ → Ω => seq m) ⁻¹' Am := fun seq hseq => by
          have h1 : δ ≤ |X m (seq m) - L| := hseq
          have htri := abs_add_le (X m (seq m) - ∫ s', X m s' ∂ν m)
            ((∫ s', X m s' ∂ν m) - L)
          rw [sub_add_sub_cancel] at htri
          change δ / 2 ≤ |X m (seq m) - ∫ s', X m s' ∂ν m|; linarith
        have hu_eq : u m = B m / (δ / 2) ^ 2 := by dsimp only [u]; rw [ite_eq_right hlt, zero_add]
        rw [hu_eq]
        calc
          μ_seq (E m) ≤ μ_seq ((fun seq : ℕ → Ω => seq m) ⁻¹' Am) := measure_mono hsub
          _ = ν m Am := (measurePreserving_eval_infinitePi ν m).measure_preimage
                hAm_meas.nullMeasurableSet
          _ ≤ ENNReal.ofReal (Var[X m; ν m] / (δ / 2) ^ 2) :=
                meas_ge_le_variance_div_sq (hX2 m) (half_pos hδ)
          _ ≤ ENNReal.ofReal (B m / (δ / 2) ^ 2) :=
                ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hvar m) (sq_nonneg _))
    have htsum_ne_top : (∑' m : ℕ, μ_seq (E m)) ≠ ⊤ := by
      have hle : (∑' m : ℕ, μ_seq (E m)) ≤ ∑' m : ℕ, ENNReal.ofReal (u m) := tsum_le_tsum hEm_le
      rw [← ENNReal.ofReal_tsum_of_nonneg hu_nn hu_sum] at hle
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    filter_upwards [ae_eventually_notMem htsum_ne_top] with seq hseq
    filter_upwards [hseq] with m hm
    exact not_le.mp (show ¬ (δ ≤ |X m (seq m) - L|) from hm)
  filter_upwards [ae_all_iff.mpr hae_k] with seq hseq
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hseq k)
  exact ⟨N, fun m hm => by rw [Real.dist_eq]; exact (hN m hm).trans hk⟩

theorem smearedSprinkledOperator4_above_threeFifths_limit
    {H : ℝ} (hH : 0 < H) {p x : Event4} (hx : x.1 < 0)
    (hpx : p ∈ chronologicalPast x) {φ : Event4 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {α : ℝ} (hα_lo : 3 / 5 < α) (hα_hi : α < 1) :
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hx
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
      neZero_deSitter4Measure_openInterval hH hx hpx
    let L : ℝ :=
      PhysProof.CurvedFieldConservation.covariantDalembertian (deSitter4Metric H)
          (fun q => φ (event4ToCoordinates.symm q)) (event4ToCoordinates x) -
        PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric H)
          (event4ToCoordinates x) / 2 * φ x
    Tendsto
      (fun ρ : ℝ≥0 =>
        Var[smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-α)) φ x;
          finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))])
      atTop (𝓝 0) ∧
    Tendsto
      (fun ρ : ℝ≥0 =>
        ∫ s, (smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-α)) φ x s - L) ^ 2
          ∂finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x)))
      atTop (𝓝 0) ∧
    (∀ δ : ℝ, 0 < δ →
      Tendsto
        (fun ρ : ℝ≥0 =>
          (finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))).real
            {s | δ ≤ |smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-α)) φ x s - L|})
        atTop (𝓝 0)) ∧
    (∀ᵐ seq ∂(Measure.infinitePi (fun m : ℕ =>
        finiteVolumeLaw ((2 : ℝ≥0) ^ m) ((deSitter4Measure H).restrict (openInterval p x)))),
      Tendsto
        (fun m : ℕ =>
          smearedSprinkledOperator4 (((2 : ℝ≥0) ^ m : ℝ≥0) : ℝ)
            ((((2 : ℝ≥0) ^ m : ℝ≥0) : ℝ) ^ (-α)) φ x (seq m))
        atTop (𝓝 L)) := by
  let : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
    isFiniteMeasure_deSitter4Measure_openInterval hH hx
  let : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
    neZero_deSitter4Measure_openInterval hH hx hpx
  obtain ⟨M, _, hbound⟩ := continuous_bound_on_openInterval_local p x hφ.continuous
  set L : ℝ :=
    PhysProof.CurvedFieldConservation.covariantDalembertian (deSitter4Metric H)
        (fun q => φ (event4ToCoordinates.symm q)) (event4ToCoordinates x) -
      PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric H)
        (event4ToCoordinates x) / 2 * φ x
  set T : ℝ := (x.1 - p.1) / (-x.1)
  have hT_pos : 0 < T := by
    have h1 : ‖x.2 - p.2‖ < x.1 - p.1 := hpx
    exact div_pos (by linarith [norm_nonneg (x.2 - p.2)]) (neg_pos.mpr hx)
  set C : ℝ := (10 ^ 13 : ℝ) * (M ^ 2 * T ^ 2 * (1 + T) ^ 10 / H ^ 2)
  have hvar : Tendsto
      (fun ρ : ℝ≥0 =>
        Var[smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-α)) φ x;
          finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))])
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun ρ : ℝ≥0 => C * (ρ : ℝ) ^ (-(5 * α / 2 - 3 / 2))) atTop (𝓝 0) := by
      simpa using (rpow_neg_tendsto_zero_local (by linarith : 0 < 5 * α / 2 - 3 / 2)).const_mul C
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => variance_nonneg _ _) ?_ hlim
    filter_upwards [coe_nnreal_tendsto_atTop_local.eventually (eventually_ge_atTop (1 : ℝ))]
      with ρ hρ1
    have hρ0 : 0 < (ρ : ℝ) := lt_of_lt_of_le zero_lt_one hρ1
    have hε0 : 0 ≤ (ρ : ℝ) ^ (-α) := Real.rpow_nonneg hρ0.le _
    have hε1 : (ρ : ℝ) ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hρ1 (by linarith)
    have hbd := variance_smearedSprinkledOperator4_sharp_le hH hx hpx ρ hε0 hε1
      hφ.continuous.measurable hbound
    refine hbd.trans (le_of_eq ?_)
    unfold smearedVarBound4Sharp; dsimp only [C, T]; rw [power_diag_rpow_eq_local hρ0 α]
  have hmean := expected_smearedSprinkledOperator4_power_tendsto hH hx hpx hφ
    (by linarith : 0 ≤ α) hα_hi
  have hl2 : Tendsto
      (fun ρ : ℝ≥0 =>
        ∫ s, (smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-α)) φ x s - L) ^ 2
          ∂finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x)))
      atTop (𝓝 0) := by
    have hbias_sq : Tendsto (fun ρ : ℝ≥0 =>
        ((∫ s, smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-α)) φ x s
          ∂finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))) - L) ^ 2)
        atTop (𝓝 0) := by
      have hsub := hmean.sub (tendsto_const_nhds (x := L))
      rw [sub_self] at hsub; simpa using hsub.pow 2
    have hsum : Tendsto (fun ρ : ℝ≥0 =>
        Var[smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-α)) φ x;
          finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))] +
        ((∫ s, smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-α)) φ x s
          ∂finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))) - L) ^ 2)
        atTop (𝓝 0) := by simpa using hvar.add hbias_sq
    refine hsum.congr' ?_
    filter_upwards [coe_nnreal_tendsto_atTop_local.eventually (eventually_ge_atTop (1 : ℝ))]
      with ρ hρ1
    have hε0 : 0 ≤ (ρ : ℝ) ^ (-α) := Real.rpow_nonneg ρ.coe_nonneg _
    have hε1 : (ρ : ℝ) ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hρ1 (by linarith)
    have hmem := memLp_smearedSprinkledOperator4 hH hx hpx ρ hε0 hε1
      hφ.continuous.measurable hbound
    exact (l2_error_eq_variance_add_bias_sq_local hmem L).symm
  have hprob : ∀ δ : ℝ, 0 < δ →
      Tendsto
        (fun ρ : ℝ≥0 =>
          (finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))).real
            {s | δ ≤ |smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-α)) φ x s - L|})
        atTop (𝓝 0) := by
    intro δ hδ
    have hdiv : Tendsto (fun ρ : ℝ≥0 =>
        (∫ s, (smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-α)) φ x s - L) ^ 2
          ∂finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))) / δ ^ 2)
        atTop (𝓝 0) := by simpa using hl2.div_const (δ ^ 2)
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => measureReal_nonneg) ?_ hdiv
    filter_upwards [coe_nnreal_tendsto_atTop_local.eventually (eventually_ge_atTop (1 : ℝ))]
      with ρ hρ1
    have hε0 : 0 ≤ (ρ : ℝ) ^ (-α) := Real.rpow_nonneg ρ.coe_nonneg _
    have hε1 : (ρ : ℝ) ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hρ1 (by linarith)
    have hmem := memLp_smearedSprinkledOperator4 hH hx hpx ρ hε0 hε1
      hφ.continuous.measurable hbound
    exact markov_l2_prob_le_local hmem L hδ
  have hae : ∀ᵐ seq ∂(Measure.infinitePi (fun m : ℕ =>
        finiteVolumeLaw ((2 : ℝ≥0) ^ m) ((deSitter4Measure H).restrict (openInterval p x)))),
      Tendsto
        (fun m : ℕ =>
          smearedSprinkledOperator4 (((2 : ℝ≥0) ^ m : ℝ≥0) : ℝ)
            ((((2 : ℝ≥0) ^ m : ℝ≥0) : ℝ) ^ (-α)) φ x (seq m))
        atTop (𝓝 L) := by
    have hdyad_atTop : Tendsto (fun m : ℕ => (2 : ℝ≥0) ^ m) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually
          (eventually_ge_atTop (b : ℝ)))
      exact ⟨N, fun m hm => by change (b : ℝ) ≤ (((2 : ℝ≥0) ^ m : ℝ≥0) : ℝ); simpa using hN m hm⟩
    set r₁ : ℝ := (2 : ℝ) ^ (-(5 * α / 2 - 3 / 2))
    have hr₁_nn : 0 ≤ r₁ := Real.rpow_nonneg (by norm_num) _
    have hr₁_lt : r₁ < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith)
    have hρ1 : ∀ m : ℕ, 1 ≤ (((2 : ℝ≥0) ^ m : ℝ≥0) : ℝ) := fun m => by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      simpa using this
    have hε0 : ∀ m : ℕ, 0 ≤ ((((2 : ℝ≥0) ^ m : ℝ≥0) : ℝ) ^ (-α)) := fun _ =>
      Real.rpow_nonneg (by positivity) _
    have hε1 : ∀ m : ℕ, ((((2 : ℝ≥0) ^ m : ℝ≥0) : ℝ) ^ (-α)) ≤ 1 := fun m =>
      Real.rpow_le_one_of_one_le_of_nonpos (hρ1 m) (by linarith)
    refine dyadic_borel_cantelli_ae_local
      (fun m : ℕ =>
        finiteVolumeLaw ((2 : ℝ≥0) ^ m) ((deSitter4Measure H).restrict (openInterval p x)))
      (fun m s =>
        smearedSprinkledOperator4 (((2 : ℝ≥0) ^ m : ℝ≥0) : ℝ)
          ((((2 : ℝ≥0) ^ m : ℝ≥0) : ℝ) ^ (-α)) φ x s)
      (fun m => measurable_smearedSprinkledOperator4 _ _ hφ.continuous.measurable x)
      (fun m => memLp_smearedSprinkledOperator4 hH hx hpx ((2 : ℝ≥0) ^ m) (hε0 m) (hε1 m)
        hφ.continuous.measurable hbound)
      L (hmean.comp hdyad_atTop) (fun m => C * r₁ ^ m)
      (fun _ => by dsimp only [C]; positivity)
      ((hasSum_geometric_of_lt_one hr₁_nn hr₁_lt).summable.mul_left C)
      (fun m => ?_)
    have hbd := variance_smearedSprinkledOperator4_sharp_le hH hx hpx ((2 : ℝ≥0) ^ m) (hε0 m)
      (hε1 m) hφ.continuous.measurable hbound
    refine hbd.trans (le_of_eq ?_)
    have hρm : (((2 : ℝ≥0) ^ m : ℝ≥0) : ℝ) = (2 : ℝ) ^ m := by push_cast; rfl
    unfold smearedVarBound4Sharp; dsimp only [C, T]
    rw [hρm, power_diag_rpow_eq_local (by positivity) α]
    have hp1 : ((2 : ℝ) ^ m) ^ (-(5 * α / 2 - 3 / 2)) = r₁ ^ m := by
      dsimp only [r₁]
      rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        mul_comm (m : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    rw [hp1]
  exact ⟨hvar, hl2, hprob, hae⟩

private theorem variance_ge_sq_cov_div_var_local {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hVY : 0 < Var[Y; μ]) :
    (∫ s, (X s - ∫ s', X s' ∂μ) * (Y s - ∫ s', Y s' ∂μ) ∂μ) ^ 2 / Var[Y; μ] ≤ Var[X; μ] := by
  set mX : ℝ := ∫ s', X s' ∂μ
  set mY : ℝ := ∫ s', Y s' ∂μ
  let Xc : Ω → ℝ := fun s => X s - mX
  let Yc : Ω → ℝ := fun s => Y s - mY
  have hXc : MemLp Xc 2 μ := hX.sub (memLp_const mX)
  have hYc : MemLp Yc 2 μ := hY.sub (memLp_const mY)
  set c : ℝ := ∫ s, Xc s * Yc s ∂μ
  set t : ℝ := c / Var[Y; μ]
  have hX2 : (∫ s, Xc s ^ 2 ∂μ) = Var[X; μ] := by
    have h := l2_error_eq_variance_add_bias_sq_local hX mX; simpa [Xc, mX] using h
  have hY2 : (∫ s, Yc s ^ 2 ∂μ) = Var[Y; μ] := by
    have h := l2_error_eq_variance_add_bias_sq_local hY mY; simpa [Yc, mY] using h
  have hXY_int : Integrable (fun s => Xc s * Yc s) μ := hXc.integrable_mul hYc
  have hnn : 0 ≤ ∫ s, (Xc s - t * Yc s) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hexp : (fun s => (Xc s - t * Yc s) ^ 2) =
      fun s => (Xc s ^ 2 - (2 * t) * (Xc s * Yc s)) + t ^ 2 * Yc s ^ 2 := by
    funext s; ring
  have hsub_int : Integrable (fun s => Xc s ^ 2 - (2 * t) * (Xc s * Yc s)) μ :=
    hXc.integrable_sq.sub (hXY_int.const_mul (2 * t))
  rw [hexp, integral_add hsub_int (hYc.integrable_sq.const_mul (t ^ 2)),
    integral_sub hXc.integrable_sq (hXY_int.const_mul (2 * t)),
    integral_const_mul, integral_const_mul, hX2, hY2] at hnn
  change c ^ 2 / Var[Y; μ] ≤ Var[X; μ]
  have hid : Var[X; μ] - 2 * t * c + t ^ 2 * Var[Y; μ] = Var[X; μ] - c ^ 2 / Var[Y; μ] := by
    dsimp only [t]; field_simp [hVY.ne']; ring
  linarith

private theorem layerKernel_ge_threeFifths_local {ξ : ℝ} (h1 : ξ ≤ 1 / 30) :
    (3 / 5 : ℝ) ≤ layerKernel ξ := by
  unfold layerKernel layerPolynomial
  have hp : (7 / 10 : ℝ) ≤ 1 - 9 * ξ + 8 * ξ ^ 2 - 4 / 3 * ξ ^ 3 := by
    have hq : 0 ≤ ξ ^ 2 * (8 - 4 / 3 * ξ) := mul_nonneg (sq_nonneg ξ) (by linarith)
    linarith
  have he : (29 / 30 : ℝ) ≤ Real.exp (-ξ) := by linarith [Real.add_one_le_exp (-ξ)]
  have hmul := mul_le_mul hp he (by norm_num) (by linarith)
  linarith

private theorem abs_layerKernelDerivL_le {ξ : ℝ} (h0 : 0 ≤ ξ) :
    |(-10 + 25 * ξ - 12 * ξ ^ 2 + (4 / 3 : ℝ) * ξ ^ 3) * Real.exp (-ξ)| ≤
      15 * Real.exp (-(ξ / 2)) := by
  rw [abs_mul, abs_of_pos (Real.exp_pos (-ξ))]
  have hexp_half : Real.exp (-(ξ / 2)) = Real.exp (ξ / 2) * Real.exp (-ξ) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_half, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have hsum : 1 + ξ / 2 + ξ ^ 2 / 8 + ξ ^ 3 / 48 + ξ ^ 4 / 384 ≤ Real.exp (ξ / 2) := by
    have h := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ ξ / 2) 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    linarith
  have h15 : 15 * (1 + ξ / 2 + ξ ^ 2 / 8 + ξ ^ 3 / 48 + ξ ^ 4 / 384) ≤ 15 * Real.exp (ξ / 2) :=
    mul_le_mul_of_nonneg_left hsum (by norm_num)
  have hpos1 : 0 ≤ 15 * (1 + ξ / 2 + ξ ^ 2 / 8 + ξ ^ 3 / 48 + ξ ^ 4 / 384) +
      (-10 + 25 * ξ - 12 * ξ ^ 2 + 4 / 3 * ξ ^ 3) := by
    have hid : 15 * (1 + ξ / 2 + ξ ^ 2 / 8 + ξ ^ 3 / 48 + ξ ^ 4 / 384) +
        (-10 + 25 * ξ - 12 * ξ ^ 2 + 4 / 3 * ξ ^ 3) =
        (79 / 48 : ℝ) * ξ * (ξ - 3) ^ 2 + (5 / 128 : ℝ) * (ξ ^ 2 - 16 / 5) ^ 2 +
        23 / 5 + (283 / 16 : ℝ) * ξ := by ring
    rw [hid]; positivity
  have hpos2 : 0 ≤ 15 * (1 + ξ / 2 + ξ ^ 2 / 8 + ξ ^ 3 / 48 + ξ ^ 4 / 384) -
      (-10 + 25 * ξ - 12 * ξ ^ 2 + 4 / 3 * ξ ^ 3) := by
    have hid : 15 * (1 + ξ / 2 + ξ ^ 2 / 8 + ξ ^ 3 / 48 + ξ ^ 4 / 384) -
        (-10 + 25 * ξ - 12 * ξ ^ 2 + 4 / 3 * ξ ^ 3) =
        (5 / 128 : ℝ) * ξ ^ 2 * (ξ - 14) ^ 2 + 6 * (ξ - 3 / 2) ^ 2 +
        23 / 2 + (1 / 2 : ℝ) * ξ + (7 / 32 : ℝ) * ξ ^ 2 + (7 / 96 : ℝ) * ξ ^ 3 := by ring
    rw [hid]; positivity
  rw [abs_le]; constructor <;> linarith

open PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalIntegrals
  PhysProof.Pregeometry.SmearedCausalSetDAlembertian in
private theorem integral_poisson_bd4SmearWeight_succ_sub_local (lam : ℝ≥0) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (∫ n : ℕ, (bd4SmearWeight ε (n + 1) - bd4SmearWeight ε n) ∂poissonMeasure lam) =
      ε * ((-10 + 25 * (ε * (lam : ℝ)) - 12 * (ε * (lam : ℝ)) ^ 2 +
        (4 / 3 : ℝ) * (ε * (lam : ℝ)) ^ 3) * Real.exp (-(ε * (lam : ℝ)))) := by
  simp_rw [bd4SmearWeight_succ_sub_local, integral_const_mul]
  congr 1
  have hint : ∀ k : ℕ, Integrable (fun n : ℕ => binomWeight n k ε) (poissonMeasure lam) :=
    fun k => Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun n => by
        rw [Real.norm_eq_abs, abs_of_nonneg (binomWeight_nonneg hε0 hε1)]
        exact binomWeight_le_one hε0 hε1)
  have h1 := (hint 0).const_mul (-10 : ℝ)
  have h2 := (hint 1).const_mul (25 : ℝ)
  have h3 := (hint 2).const_mul (24 : ℝ)
  have h4 := (hint 3).const_mul (8 : ℝ)
  have h12 : Integrable (fun n : ℕ => -10 * binomWeight n 0 ε + 25 * binomWeight n 1 ε)
      (poissonMeasure lam) := h1.add h2
  have h123 : Integrable (fun n : ℕ =>
      -10 * binomWeight n 0 ε + 25 * binomWeight n 1 ε - 24 * binomWeight n 2 ε)
      (poissonMeasure lam) := h12.sub h3
  rw [integral_add h123 h4, integral_sub h12 h3, integral_add h1 h2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_poisson_binomWeight lam 0 hε0 hε1, integral_poisson_binomWeight lam 1 hε0 hε1,
    integral_poisson_binomWeight lam 2 hε0 hε1, integral_poisson_binomWeight lam 3 hε0 hε1]
  simp only [Nat.factorial, pow_zero, pow_one, Nat.cast_one, div_one]
  norm_num; ring

private theorem wSum4_mul_countIn_eq (x : Event4) (w : ℕ → ℝ) (g : Event4 → ℝ)
    (A : Set Event4) (s : ℕ × (ℕ → Event4)) :
    (∑ i ∈ Finset.range s.1, g (s.2 i) * w (natCountIn4 (openInterval (s.2 i) x) s)) *
        countIn A s =
      (∑ i ∈ Finset.range s.1,
        (g (s.2 i) * A.indicator (fun _ => (1 : ℝ)) (s.2 i)) *
          w (natCountIn4 (openInterval (s.2 i) x) s)) +
      ∑ ij ∈ (Finset.range s.1).offDiag,
        (g (s.2 ij.1) * w (natCountIn4 (openInterval (s.2 ij.1) x) s)) *
          A.indicator (fun _ => (1 : ℝ)) (s.2 ij.2) := by
  unfold countIn
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have hpart : (Finset.range s.1).diag ∪ (Finset.range s.1).offDiag =
      Finset.range s.1 ×ˢ Finset.range s.1 := Finset.diag_union_offDiag _
  have hdisj : Disjoint (Finset.range s.1).diag (Finset.range s.1).offDiag :=
    Finset.disjoint_diag_offDiag _
  rw [← hpart, Finset.sum_union hdisj, Finset.sum_diag]
  congr 1; exact Finset.sum_congr rfl fun _ _ => by ring

private theorem measurable_crossOffSum4 (x : Event4) (w : ℕ → ℝ) {g h : Event4 → ℝ}
    (hg : Measurable g) (hh : Measurable h) :
    Measurable (fun s : ℕ × (ℕ → Event4) =>
      ∑ ij ∈ (Finset.range s.1).offDiag,
        (g (s.2 ij.1) * w (natCountIn4 (openInterval (s.2 ij.1) x) s)) * h (s.2 ij.2)) := by
  refine measurable_from_prod_countable_right fun n => ?_
  refine Finset.measurable_sum (Finset.range n).offDiag fun ij _ => ?_
  exact ((hg.comp (measurable_pi_apply ij.1)).mul
    ((measurable_of_countable w).comp
      (measurable_natCountIn4_openInterval_comp_local x n (measurable_pi_apply ij.1)
        measurable_id))).mul (hh.comp (measurable_pi_apply ij.2))

open Classical in
private theorem measurable_crossOffTerm_local (x : Event4) (w : ℕ → ℝ) {g h : Event4 → ℝ}
    (hg : Measurable g) (hh : Measurable h) :
    Measurable fun q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) =>
      (g q.2.1.1 * w (natCountIn4 (openInterval q.2.1.1 x) (q.1, q.2.2) +
          (if q.2.1.2 ∈ openInterval q.2.1.1 x then 1 else 0))) * h q.2.1.2 := by
  have h1 : Measurable fun q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) =>
      natCountIn4 (openInterval q.2.1.1 x) (q.1, q.2.2) :=
    measurable_from_prod_countable_right
      (f := fun q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) =>
        natCountIn4 (openInterval q.2.1.1 x) (q.1, q.2.2)) fun n =>
      measurable_natCountIn4_openInterval_comp_local x n (measurable_fst.comp measurable_fst)
        measurable_snd
  have hp12 : Measurable fun q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) => q.2.1 :=
    measurable_fst.comp measurable_snd
  have hS1 : MeasurableSet {q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) |
      q.2.1.2 ∈ openInterval q.2.1.1 x} := by
    have heq : {q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) |
        q.2.1.2 ∈ openInterval q.2.1.1 x} =
        (fun q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) => q.2.1) ⁻¹'
          {p : Event4 × Event4 | p.2 ∈ openInterval p.1 x} := by ext q; rfl
    rw [heq]; exact (measurableSet_openInterval_pair x).preimage hp12
  have hi1 : Measurable fun q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) =>
      if q.2.1.2 ∈ openInterval q.2.1.1 x then (1 : ℕ) else 0 := by
    have heq : (fun q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) =>
        if q.2.1.2 ∈ openInterval q.2.1.1 x then (1 : ℕ) else 0) =
        {q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) |
          q.2.1.2 ∈ openInterval q.2.1.1 x}.indicator (fun _ => (1 : ℕ)) := by
      funext q; by_cases h' : q.2.1.2 ∈ openInterval q.2.1.1 x <;> simp [h']
    rw [heq]; exact measurable_const.indicator hS1
  have hadd : Measurable fun p : ℕ × ℕ => p.1 + p.2 := measurable_of_countable _
  have hw1 : Measurable fun q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) =>
      w (natCountIn4 (openInterval q.2.1.1 x) (q.1, q.2.2) +
        (if q.2.1.2 ∈ openInterval q.2.1.1 x then 1 else 0)) :=
    (measurable_of_countable w).comp (hadd.comp (h1.prodMk hi1))
  exact ((hg.comp (measurable_fst.comp hp12)).mul hw1).mul (hh.comp (measurable_snd.comp hp12))

open Classical in
private theorem expected_crossOffSum4_single (P : Measure Event4) [IsProbabilityMeasure P]
    (x : Event4) (w : ℕ → ℝ) (W : ℝ) (hw : ∀ n, |w n| ≤ W)
    {g h : Event4 → ℝ} (hg : Measurable g) (hh : Measurable h)
    (M : ℝ) (hM : ∀ y, |g y| ≤ M) (hh1 : ∀ y, |h y| ≤ 1)
    (m i j : ℕ) (hi_lt : i < m + 2) (hj_lt : j < m + 2) (hne : i ≠ j) :
    (∫ seq, (g (seq i) * w (natCountIn4 (openInterval (seq i) x) (m + 2, seq))) * h (seq j)
      ∂placementLaw P) =
      ∫ q : (Event4 × Event4) × (ℕ → Event4),
        (g q.1.1 * w (natCountIn4 (openInterval q.1.1 x) (m, q.2) +
            (if q.1.2 ∈ openInterval q.1.1 x then 1 else 0))) * h q.1.2
      ∂((P.prod P).prod (placementLaw P)) := by
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hw 0)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (0, 0))
  have hWM : ∀ (n₁ : ℕ) (y₁ y₂ : Event4), ‖(g y₁ * w n₁) * h y₂‖ ≤ W * M := fun n₁ y₁ y₂ => by
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 : |g y₁| * |w n₁| ≤ W * M := by
      rw [mul_comm W M]; exact mul_le_mul (hM y₁) (hw n₁) (abs_nonneg _) hM0
    exact (mul_le_mul h1 (hh1 y₂) (abs_nonneg _) (mul_nonneg hW0 hM0)).trans_eq (mul_one _)
  let j' : ℕ := if j < i then j else j - 1
  have hskip : skipIndex i j' = j := by
    dsimp only [j', skipIndex]
    by_cases hlt : j < i
    · simp only [hlt, ↓reduceIte]
    · have hge' : ¬ j - 1 < i := by omega
      simp only [hlt, hge', ↓reduceIte]; omega
  have hj'_le : j' ≤ m := by dsimp only [j']; split_ifs <;> omega
  have hi_le : i ≤ m + 1 := by omega
  let ins2 : (Event4 × Event4) × (ℕ → Event4) → (ℕ → Event4) :=
    fun q => insertPoint i (q.1.1, insertPoint j' (q.1.2, q.2))
  let F : (ℕ → Event4) → ℝ := fun seq =>
    (g (seq i) * w (natCountIn4 (openInterval (seq i) x) (m + 2, seq))) * h (seq j)
  let term2m : (Event4 × Event4) × (ℕ → Event4) → ℝ := fun q =>
    (g q.1.1 * w (natCountIn4 (openInterval q.1.1 x) (m, q.2) +
        (if q.1.2 ∈ openInterval q.1.1 x then 1 else 0))) * h q.1.2
  have hF_meas : Measurable F :=
    ((hg.comp (measurable_pi_apply i)).mul ((measurable_of_countable w).comp
      (measurable_natCountIn4_openInterval_comp_local x (m + 2)
        (measurable_pi_apply i) measurable_id))).mul (hh.comp (measurable_pi_apply j))
  have hpt : ∀ (y₁ y₂ : Event4) (seq : ℕ → Event4),
      F (ins2 ((y₁, y₂), seq)) = term2m ((y₁, y₂), seq) := by
    intro y₁ y₂ seq
    have hev1 : ins2 ((y₁, y₂), seq) i = y₁ := insertPoint_self i _
    have hev2 : ins2 ((y₁, y₂), seq) j = y₂ := by
      dsimp only [ins2]; rw [← hskip, insertPoint_skip]; exact insertPoint_self j' (y₂, seq)
    have hsum_ins2 : ∀ B : Set Event4,
        natCountIn4 B (m + 2, ins2 ((y₁, y₂), seq)) =
          (if y₁ ∈ B then 1 else 0) + (if y₂ ∈ B then 1 else 0) + natCountIn4 B (m, seq) := by
      intro B
      have h1 := sum_insertPoint (B.indicator fun _ => (1 : ℝ)) hi_le
        (y₁, insertPoint j' (y₂, seq))
      have h2 := sum_insertPoint (B.indicator fun _ => (1 : ℝ)) hj'_le (y₂, seq)
      rw [h2] at h1
      have hcast : (natCountIn4 B (m + 2, ins2 ((y₁, y₂), seq)) : ℝ) =
          ((if y₁ ∈ B then (1 : ℕ) else 0) + (if y₂ ∈ B then (1 : ℕ) else 0) +
            natCountIn4 B (m, seq) : ℕ) := by
        rw [natCountIn4_cast_eq_local, countIn]; push_cast
        rw [natCountIn4_cast_eq_local, countIn]
        have hi1 : B.indicator (fun _ => (1 : ℝ)) y₁ = if y₁ ∈ B then 1 else 0 := by
          by_cases hy : y₁ ∈ B <;> simp [hy]
        have hi2 : B.indicator (fun _ => (1 : ℝ)) y₂ = if y₂ ∈ B then 1 else 0 := by
          by_cases hy : y₂ ∈ B <;> simp [hy]
        linarith
      exact_mod_cast hcast
    have hc1 : natCountIn4 (openInterval y₁ x) (m + 2, ins2 ((y₁, y₂), seq)) =
        natCountIn4 (openInterval y₁ x) (m, seq) + (if y₂ ∈ openInterval y₁ x then 1 else 0) := by
      rw [hsum_ins2, ite_eq_right (fun h' => (notMem_openInterval_self x y₁ h').elim),
        zero_add, add_comm]
    dsimp only [F, term2m]; rw [hev1, hev2, hc1]
  have hstep1 : (∫ seq, F seq ∂placementLaw P) =
      ∫ y₁ : Event4, (∫ seq', F (insertPoint i (y₁, seq')) ∂placementLaw P) ∂P := by
    conv_lhs => rw [← map_insertPoint P i]
    rw [integral_map (measurable_insertPoint i).aemeasurable hF_meas.aestronglyMeasurable]
    exact integral_prod _ (Integrable.of_bound
      (hF_meas.comp (measurable_insertPoint i)).aestronglyMeasurable (W * M)
      (Filter.Eventually.of_forall fun _ => hWM _ _ _))
  have hstep2 : ∀ y₁ : Event4,
      (∫ seq', F (insertPoint i (y₁, seq')) ∂placementLaw P) =
        ∫ y₂ : Event4, (∫ seq, term2m ((y₁, y₂), seq) ∂placementLaw P) ∂P := by
    intro y₁
    have hFm : Measurable fun seq' : ℕ → Event4 => F (insertPoint i (y₁, seq')) :=
      hF_meas.comp ((measurable_insertPoint i).comp (measurable_const.prodMk measurable_id))
    conv_lhs => rw [← map_insertPoint P j']
    rw [integral_map (measurable_insertPoint j').aemeasurable hFm.aestronglyMeasurable,
      integral_prod (fun q : Event4 × (ℕ → Event4) => F (insertPoint i (y₁, insertPoint j' q)))
        (Integrable.of_bound (hFm.comp (measurable_insertPoint j')).aestronglyMeasurable
          (W * M) (Filter.Eventually.of_forall fun _ => hWM _ _ _))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y₂ =>
      integral_congr_ae (Filter.Eventually.of_forall fun seq => hpt y₁ y₂ seq))
  have ht_int_m : Integrable term2m ((P.prod P).prod (placementLaw P)) :=
    Integrable.of_bound ((measurable_crossOffTerm_local x w hg hh).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (W * M) (Filter.Eventually.of_forall fun _ => hWM _ _ _)
  change (∫ seq, F seq ∂placementLaw P) = ∫ q, term2m q ∂((P.prod P).prod (placementLaw P))
  rw [hstep1]; simp_rw [hstep2]
  rw [integral_prod _ ht_int_m]
  exact (integral_prod _ ht_int_m.integral_prod_left).symm

open Classical in
private theorem expected_crossOffSum4 (r : ℝ≥0) (P : Measure Event4) [IsProbabilityMeasure P]
    (x : Event4) (w : ℕ → ℝ) (W : ℝ) (hw : ∀ n, |w n| ≤ W)
    {g h : Event4 → ℝ} (hg : Measurable g) (hh : Measurable h)
    (M : ℝ) (hM : ∀ y, |g y| ≤ M) (hh1 : ∀ y, |h y| ≤ 1) :
    (∫ s, (∑ ij ∈ (Finset.range s.1).offDiag,
        (g (s.2 ij.1) * w (natCountIn4 (openInterval (s.2 ij.1) x) s)) * h (s.2 ij.2))
      ∂spatialLaw r P) =
      (r : ℝ) ^ 2 * ∫ y : Event4 × Event4,
        g y.1 * h y.2 *
          (∫ n : ℕ, w (n + (if y.2 ∈ openInterval y.1 x then 1 else 0))
            ∂poissonMeasure (r * (P (openInterval y.1 x)).toNNReal))
        ∂(P.prod P) := by
  let crossOffSum4 : ℕ × (ℕ → Event4) → ℝ := fun s =>
    ∑ ij ∈ (Finset.range s.1).offDiag,
      (g (s.2 ij.1) * w (natCountIn4 (openInterval (s.2 ij.1) x) s)) * h (s.2 ij.2)
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hw 0)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (0, 0))
  have hWM : ∀ (n₁ : ℕ) (y₁ y₂ : Event4), ‖(g y₁ * w n₁) * h y₂‖ ≤ W * M := fun n₁ y₁ y₂ => by
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 : |g y₁| * |w n₁| ≤ W * M := by
      rw [mul_comm W M]; exact mul_le_mul (hM y₁) (hw n₁) (abs_nonneg _) hM0
    exact (mul_le_mul h1 (hh1 y₂) (abs_nonneg _) (mul_nonneg hW0 hM0)).trans_eq (mul_one _)
  have hS_int : Integrable crossOffSum4 (spatialLaw r P) := by
    refine (((integrable_poisson_sq_local r).comp_fst (placementLaw P)).const_mul
      (W * M)).mono' (measurable_crossOffSum4 x w hg hh).aestronglyMeasurable
      (Filter.Eventually.of_forall fun s => ?_)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun _ _ => hWM _ _ _).trans ?_)
    rw [Finset.sum_const, Finset.offDiag_card, Finset.card_range, nsmul_eq_mul]
    have hle : ((s.1 * s.1 - s.1 : ℕ) : ℝ) ≤ (s.1 : ℝ) ^ 2 := by
      have hnat : s.1 * s.1 - s.1 ≤ s.1 * s.1 := Nat.sub_le _ _
      exact_mod_cast (by simp [sq, hnat] : s.1 * s.1 - s.1 ≤ s.1 ^ 2)
    nlinarith [mul_nonneg hW0 hM0]
  let term2 : ℕ × ((Event4 × Event4) × (ℕ → Event4)) → ℝ := fun q =>
    (g q.2.1.1 * w (natCountIn4 (openInterval q.2.1.1 x) (q.1, q.2.2) +
        (if q.2.1.2 ∈ openInterval q.2.1.1 x then 1 else 0))) * h q.2.1.2
  have hterm2_meas : Measurable term2 := measurable_crossOffTerm_local x w hg hh
  have hterm2_int : Integrable term2
      ((poissonMeasure r).prod ((P.prod P).prod (placementLaw P))) :=
    Integrable.of_bound hterm2_meas.aestronglyMeasurable (W * M)
      (Filter.Eventually.of_forall fun _ => hWM _ _ _)
  let J : ℕ → ℝ := fun m =>
    ∫ q : (Event4 × Event4) × (ℕ → Event4), term2 (m, q) ∂((P.prod P).prod (placementLaw P))
  let T : ℕ → ℝ := fun n => ∫ seq, crossOffSum4 (n, seq) ∂placementLaw P
  have hJ : Integrable J (poissonMeasure r) := hterm2_int.integral_prod_left
  have hT : Integrable T (poissonMeasure r) := hS_int.integral_prod_left
  have hT0 : T 0 = 0 := by simp [T, crossOffSum4]
  have hT1 : T 1 = 0 := by simp [T, crossOffSum4]
  have hTs : ∀ m : ℕ, T (m + 2) = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * J m := by
    intro m
    have hintij : ∀ ij : ℕ × ℕ, Integrable (fun seq : ℕ → Event4 =>
        (g (seq ij.1) * w (natCountIn4 (openInterval (seq ij.1) x) (m + 2, seq))) * h (seq ij.2))
        (placementLaw P) := fun ij =>
      Integrable.of_bound
        (((hg.comp (measurable_pi_apply ij.1)).mul ((measurable_of_countable w).comp
          (measurable_natCountIn4_openInterval_comp_local x (m + 2)
            (measurable_pi_apply ij.1) measurable_id))).mul
          (hh.comp (measurable_pi_apply ij.2))).aestronglyMeasurable (W * M)
        (Filter.Eventually.of_forall fun _ => hWM _ _ _)
    dsimp only [T, crossOffSum4]
    rw [integral_finsetSum _ fun ij _ => hintij ij]
    have hsingle : ∀ ij ∈ (Finset.range (m + 2)).offDiag,
        (∫ seq, (g (seq ij.1) * w (natCountIn4 (openInterval (seq ij.1) x) (m + 2, seq))) *
          h (seq ij.2) ∂placementLaw P) = J m := fun ⟨i, j⟩ hij => by
      rcases Finset.mem_offDiag.mp hij with ⟨hi, hj, hne⟩
      exact expected_crossOffSum4_single P x w W hw hg hh M hM hh1 m i j
        (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hne
    rw [Finset.sum_congr rfl hsingle, Finset.sum_const, Finset.offDiag_card, Finset.card_range,
      nsmul_eq_mul]
    have hcard : (((m + 2) * (m + 2) - (m + 2) : ℕ) : ℝ) =
        ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
      have hnat : (m + 2) * (m + 2) - (m + 2) = (m + 2) * (m + 1) := by
        rw [show (m + 2) * (m + 2) = (m + 2) * (m + 1) + (m + 2) by ring, Nat.add_sub_cancel]
      rw [hnat, Nat.cast_mul]
    rw [hcard]
  have sJ := (hasSum_integral_poissonMeasure hJ).mul_left ((r : ℝ) ^ 2)
  have sT := hasSum_integral_poissonMeasure hT
  have hshift : HasSum (fun m : ℕ => (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 2) /
      ((m + 2).factorial : ℝ)) • T (m + 2)) ((r : ℝ) ^ 2 * ∫ n, J n ∂poissonMeasure r) := by
    have hfun : (fun m : ℕ => (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 2) /
        ((m + 2).factorial : ℝ)) • T (m + 2)) = fun m : ℕ => (r : ℝ) ^ 2 *
          ((Real.exp (-(r : ℝ)) * (r : ℝ) ^ m / (m.factorial : ℝ)) • J m) := by
      funext m
      have h1 := PoissonCount.weighted_mass_succ r (m + 1)
      have h2 := PoissonCount.weighted_mass_succ r m
      simp only [smul_eq_mul, hTs]
      calc
        Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 2) / ((m + 2).factorial : ℝ) *
            (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * J m)
            = (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 1 + 1) / ((m + 1 + 1).factorial : ℝ) *
                ((m + 1 + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) * J m := by ring
        _ = (r : ℝ) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ) *
              ((m + 1 : ℕ) : ℝ)) * J m := by rw [h1]; ring
        _ = (r : ℝ) ^ 2 * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ m / (m.factorial : ℝ) * J m) := by
              rw [h2]; ring
    rw [hfun]; exact sJ
  have hshift' := (hasSum_nat_add_iff (f := fun n : ℕ =>
    (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) • T n) 2).mp hshift
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hT0, hT1, smul_zero, add_zero]
    at hshift'
  have hTJ : ∫ n, T n ∂poissonMeasure r = (r : ℝ) ^ 2 * ∫ n, J n ∂poissonMeasure r :=
    sT.unique hshift'
  have hleft : ∫ s, crossOffSum4 s ∂spatialLaw r P = ∫ n, T n ∂poissonMeasure r :=
    integral_prod _ hS_int
  rw [hleft, hTJ]
  congr 1
  have hJp : ∫ n, J n ∂poissonMeasure r =
      ∫ y : Event4 × Event4, (∫ n, (∫ seq, term2 (n, (y, seq)) ∂placementLaw P)
        ∂poissonMeasure r) ∂(P.prod P) := by
    have h1 : ∀ n, J n = ∫ y : Event4 × Event4,
        (∫ seq, term2 (n, (y, seq)) ∂placementLaw P) ∂(P.prod P) := fun n =>
      integral_prod _ (Integrable.of_bound
        ((hterm2_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
        (W * M) (Filter.Eventually.of_forall fun _ => hWM _ _ _))
    simp only [h1]
    refine integral_integral_swap (f := fun (n : ℕ) (y : Event4 × Event4) =>
      ∫ seq, term2 (n, (y, seq)) ∂placementLaw P) ?_
    have h2 : StronglyMeasurable fun q : (ℕ × (Event4 × Event4)) × (ℕ → Event4) =>
        term2 (q.1.1, (q.1.2, q.2)) :=
      (hterm2_meas.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).stronglyMeasurable
    refine Integrable.of_bound
      (h2.integral_prod_right' (ν := placementLaw P)).aestronglyMeasurable (W * M)
      (Filter.Eventually.of_forall fun _ =>
        (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun _ =>
          hWM _ _ _)).trans (le_of_eq (by rw [probReal_univ, mul_one])))
  rw [hJp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨y₁, y₂⟩ => ?_)
  dsimp only
  have hpm2 : Measurable fun s : ℕ × (ℕ → Event4) => term2 (s.1, ((y₁, y₂), s.2)) :=
    hterm2_meas.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hpint : Integrable (fun s : ℕ × (ℕ → Event4) => term2 (s.1, ((y₁, y₂), s.2)))
      ((poissonMeasure r).prod (placementLaw P)) :=
    Integrable.of_bound hpm2.aestronglyMeasurable (W * M)
      (Filter.Eventually.of_forall fun _ => hWM _ _ _)
  rw [← integral_prod _ hpint]
  have hrew : (fun s : ℕ × (ℕ → Event4) => term2 (s.1, ((y₁, y₂), s.2))) =
      fun s => g y₁ * h y₂ *
        w (natCountIn4 (openInterval y₁ x) s + (if y₂ ∈ openInterval y₁ x then 1 else 0)) := by
    funext s; dsimp only [term2]; ring
  rw [hrew, integral_const_mul]
  congr 1
  exact integral_natCountIn4_eq_poisson_local r P (openInterval y₁ x)
    (isOpen_openInterval y₁ x).measurableSet
    (fun n => w (n + (if y₂ ∈ openInterval y₁ x then 1 else 0)))

private theorem memLp_countIn_local (r : ℝ≥0) (P : Measure Event4) [IsProbabilityMeasure P]
    (A : Set Event4) (hA : MeasurableSet A) : MemLp (countIn A) 2 (spatialLaw r P) := by
  have heq : countIn A = fun s : ℕ × (ℕ → Event4) =>
      ∑ i ∈ Finset.range s.1, A.indicator (fun _ => (1 : ℝ)) (s.2 i) * (1 : ℝ) := by
    funext s; simp [countIn]
  rw [heq]
  exact memLp_wSum4 r P (0, 0) (fun _ => 1) 1 (fun _ => by norm_num)
    (measurable_const.indicator hA) 1 (fun y => by
      by_cases hy : y ∈ A <;> simp [hy])

private theorem expected_countIn_local (r : ℝ≥0) (P : Measure Event4) [IsProbabilityMeasure P]
    (A : Set Event4) (hA : MeasurableSet A) :
    (∫ s, countIn A s ∂spatialLaw r P) = (r : ℝ) * P.real A := by
  have heq : countIn A = fun s : ℕ × (ℕ → Event4) =>
      ∑ i ∈ Finset.range s.1, A.indicator (fun _ => (1 : ℝ)) (s.2 i) * (1 : ℝ) := by
    funext s; simp [countIn]
  rw [heq, expected_wSum4 r P (0, 0) (fun _ => 1) 1 (fun _ => by norm_num)
    (measurable_const.indicator hA) 1 (fun y => by by_cases hy : y ∈ A <;> simp [hy])]
  simp [integral_indicator_const _ hA]

private theorem variance_countIn_eq_local (r : ℝ≥0) (P : Measure Event4) [IsProbabilityMeasure P]
    (A : Set Event4) (hA : MeasurableSet A) :
    Var[countIn A; spatialLaw r P] = (r : ℝ) * P.real A := by
  have hmem := memLp_countIn_local r P A hA
  rw [variance_eq_sub hmem, expected_countIn_local r P A hA]
  simp only [Pi.pow_apply]
  let hA_f : Event4 → ℝ := A.indicator (fun _ => (1 : ℝ))
  let wSum4 (x : Event4) (w : ℕ → ℝ) (g : Event4 → ℝ) (s : ℕ × (ℕ → Event4)) : ℝ :=
    ∑ i ∈ Finset.range s.1, g (s.2 i) * w (natCountIn4 (openInterval (s.2 i) x) s)
  let crossOffSum4 (x : Event4) (w : ℕ → ℝ) (g h : Event4 → ℝ) (s : ℕ × (ℕ → Event4)) : ℝ :=
    ∑ ij ∈ (Finset.range s.1).offDiag,
      (g (s.2 ij.1) * w (natCountIn4 (openInterval (s.2 ij.1) x) s)) * h (s.2 ij.2)
  have hhA : Measurable hA_f := measurable_const.indicator hA
  have hhA1 : ∀ y, |hA_f y| ≤ 1 := fun y => by dsimp only [hA_f]; by_cases hy : y ∈ A <;> simp [hy]
  have hsq : (fun s => (countIn A s) ^ 2) =
      fun s => countIn A s + crossOffSum4 (0, 0) (fun _ => 1) hA_f hA_f s := by
    funext s
    have h := wSum4_mul_countIn_eq (0, 0) (fun _ => 1) hA_f A s
    have hw : wSum4 (0, 0) (fun _ => 1) hA_f s = countIn A s := by simp [wSum4, countIn, hA_f]
    have hdiag : wSum4 (0, 0) (fun _ => 1) (fun y => hA_f y * hA_f y) s = countIn A s := by
      simp only [wSum4, countIn, hA_f]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hy : s.2 i ∈ A <;> simp [hy]
    calc
      countIn A s ^ 2 = wSum4 (0, 0) (fun _ => 1) hA_f s * countIn A s := by rw [sq, hw]
      _ = countIn A s + crossOffSum4 (0, 0) (fun _ => 1) hA_f hA_f s := by
        dsimp only [wSum4, crossOffSum4, hA_f] at h hdiag ⊢; rw [h, hdiag]
  have hcross_int : Integrable (crossOffSum4 (0, 0) (fun _ => 1) hA_f hA_f) (spatialLaw r P) := by
    have hsub : crossOffSum4 (0, 0) (fun _ => 1) hA_f hA_f =
        (fun s => (countIn A s) ^ 2) - countIn A := by
      funext s; dsimp only [Pi.sub_apply]; linarith [congrFun hsq s]
    rw [hsub]; exact hmem.integrable_sq.sub (hmem.integrable one_le_two)
  rw [hsq, integral_add (hmem.integrable one_le_two) hcross_int, expected_countIn_local r P A hA]
  dsimp only [crossOffSum4]
  rw [expected_crossOffSum4 r P (0, 0) (fun _ => 1) 1 (fun _ => by norm_num) hhA hhA 1 hhA1 hhA1]
  simp only [integral_const, probReal_univ, one_smul, mul_one]
  rw [integral_prod_mul, integral_indicator_const _ hA]
  simp only [smul_eq_mul, mul_one]; ring

private theorem chronologicalPast_trans_local {a b c : Event4}
    (h1 : a ∈ chronologicalPast b) (h2 : b ∈ chronologicalPast c) : a ∈ chronologicalPast c := by
  have htri : ‖c.2 - a.2‖ ≤ ‖c.2 - b.2‖ + ‖b.2 - a.2‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (c.2 - b.2) (b.2 - a.2)
  change ‖c.2 - a.2‖ < c.1 - a.1
  linarith [show ‖b.2 - a.2‖ < b.1 - a.1 from h1, show ‖c.2 - b.2‖ < c.1 - b.1 from h2]

open Classical in
private theorem cov_wSum4_countIn_ds4_eq {H : ℝ} (hH : 0 < H) {p x : Event4} (hx : x.1 < 0)
    (hpx : p ∈ chronologicalPast x) (ρ : ℝ≥0) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {A : Set Event4} (hA : MeasurableSet A) (hAsub : A ⊆ openInterval p x) :
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hx
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
      neZero_deSitter4Measure_openInterval hH hx hpx
    let law := finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))
    let W : ℕ × (ℕ → Event4) → ℝ := fun s =>
      ∑ i ∈ Finset.range s.1,
        (openInterval p x).indicator (fun _ => (1 : ℝ)) (s.2 i) *
          bd4SmearWeight ε (natCountIn4 (openInterval (s.2 i) x) s)
    (∫ s, (W s - ∫ s', W s' ∂law) * (countIn A s - ∫ s', countIn A s' ∂law) ∂law) =
      (ρ : ℝ) * ∫ y in A,
        (layerKernel (ε * ((ρ : ℝ) * deSitter4DiamondVolume H y x)) +
          ε * (ρ : ℝ) * ∫ z in openInterval p y,
            ((-10 + 25 * (ε * ((ρ : ℝ) * deSitter4DiamondVolume H z x)) -
              12 * (ε * ((ρ : ℝ) * deSitter4DiamondVolume H z x)) ^ 2 +
              (4 / 3 : ℝ) * (ε * ((ρ : ℝ) * deSitter4DiamondVolume H z x)) ^ 3) *
              Real.exp (-(ε * ((ρ : ℝ) * deSitter4DiamondVolume H z x))))
            ∂deSitter4Measure H)
        ∂deSitter4Measure H := by
  let : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
    isFiniteMeasure_deSitter4Measure_openInterval hH hx
  let : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
    neZero_deSitter4Measure_openInterval hH hx hpx
  dsimp only
  let layerKernelDerivL : ℝ → ℝ := fun ξ =>
    (-10 + 25 * ξ - 12 * ξ ^ 2 + (4 / 3 : ℝ) * ξ ^ 3) * Real.exp (-ξ)
  let wSum4 (x : Event4) (w : ℕ → ℝ) (g : Event4 → ℝ) (s : ℕ × (ℕ → Event4)) : ℝ :=
    ∑ i ∈ Finset.range s.1, g (s.2 i) * w (natCountIn4 (openInterval (s.2 i) x) s)
  let crossOffSum4 (x : Event4) (w : ℕ → ℝ) (g h : Event4 → ℝ) (s : ℕ × (ℕ → Event4)) : ℝ :=
    ∑ ij ∈ (Finset.range s.1).offDiag,
      (g (s.2 ij.1) * w (natCountIn4 (openInterval (s.2 ij.1) x) s)) * h (s.2 ij.2)
  let D : Set Event4 := openInterval p x
  have hDm : MeasurableSet D := (isOpen_openInterval p x).measurableSet
  let μD : Measure Event4 := (deSitter4Measure H).restrict D
  let m : ENNReal := μD Set.univ
  have hm0 : m ≠ 0 := Measure.measure_univ_ne_zero.mpr (NeZero.ne μD)
  have hmtop : m ≠ ⊤ := measure_ne_top μD Set.univ
  let P : Measure Event4 := m⁻¹ • μD
  let r : ℝ≥0 := ρ * m.toNNReal
  have hP_prob : IsProbabilityMeasure P := by
    constructor
    rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hm0 hmtop]
  have hfac : (r : ℝ) * (m⁻¹).toReal = (ρ : ℝ) := by
    dsimp only [r]; rw [NNReal.coe_mul, mul_assoc]
    have hinv : (m.toNNReal : ℝ) * (m⁻¹).toReal = 1 := by
      rw [ENNReal.toReal_inv, show (m.toNNReal : ℝ) = m.toReal from rfl,
        mul_inv_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨hm0, hmtop⟩)]
    rw [hinv, mul_one]
  let gD : Event4 → ℝ := D.indicator (fun _ => (1 : ℝ))
  let hA_f : Event4 → ℝ := A.indicator (fun _ => (1 : ℝ))
  have hgD : Measurable gD := measurable_const.indicator hDm
  have hhA : Measurable hA_f := measurable_const.indicator hA
  have hgD1 : ∀ y, |gD y| ≤ 1 := fun y => by dsimp only [gD]; by_cases hy : y ∈ D <;> simp [hy]
  have hhA1 : ∀ y, |hA_f y| ≤ 1 := fun y => by dsimp only [hA_f]; by_cases hy : y ∈ A <;> simp [hy]
  have hlaw_eq : finiteVolumeLaw ρ μD = spatialLaw r P := rfl
  let W : ℕ × (ℕ → Event4) → ℝ := wSum4 x (bd4SmearWeight ε) gD
  have hW_mem : MemLp W 2 (spatialLaw r P) :=
    memLp_wSum4 r P x (bd4SmearWeight ε) 16 (abs_bd4SmearWeight_le hε0 hε1) hgD 1 hgD1
  have hY_mem : MemLp (countIn A) 2 (spatialLaw r P) := memLp_countIn_local r P A hA
  have hcov_sub :
      (∫ s, (W s - ∫ s', W s' ∂spatialLaw r P) * (countIn A s - ∫ s', countIn A s' ∂spatialLaw r P)
        ∂spatialLaw r P) =
      (∫ s, W s * countIn A s ∂spatialLaw r P) -
        (∫ s, W s ∂spatialLaw r P) * (∫ s, countIn A s ∂spatialLaw r P) := by
    set mW := ∫ s', W s' ∂spatialLaw r P
    set mY := ∫ s', countIn A s' ∂spatialLaw r P
    have hW1 := hW_mem.integrable one_le_two
    have hY1 := hY_mem.integrable one_le_two
    have hWY : Integrable (fun s => W s * countIn A s) (spatialLaw r P) :=
      hW_mem.integrable_mul hY_mem
    have hexp : (fun s => (W s - mW) * (countIn A s - mY)) =
        fun s => ((W s * countIn A s - mY * W s) - mW * countIn A s) + mW * mY := by
      funext s; ring
    have hsub1 : Integrable (fun s => W s * countIn A s - mY * W s) (spatialLaw r P) :=
      hWY.sub (hW1.const_mul mY)
    have hsub2 : Integrable (fun s => W s * countIn A s - mY * W s - mW * countIn A s)
        (spatialLaw r P) := hsub1.sub (hY1.const_mul mW)
    rw [hexp, integral_add hsub2 (integrable_const _),
      integral_sub hsub1 (hY1.const_mul mW),
      integral_sub hWY (hW1.const_mul mY), integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul]
    ring
  rw [hlaw_eq, hcov_sub]
  have hgDhA : Measurable (fun y => gD y * hA_f y) := hgD.mul hhA
  have hdiag_mem : MemLp (wSum4 x (bd4SmearWeight ε) (fun y => gD y * hA_f y)) 2 (spatialLaw r P) :=
    memLp_wSum4 r P x (bd4SmearWeight ε) 16 (abs_bd4SmearWeight_le hε0 hε1) hgDhA 1
      (fun y => by rw [abs_mul]; exact (mul_le_mul (hgD1 y) (hhA1 y) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1))
  have hcross_int : Integrable (crossOffSum4 x (bd4SmearWeight ε) gD hA_f) (spatialLaw r P) := by
    have hsub : crossOffSum4 x (bd4SmearWeight ε) gD hA_f =
        (fun s => W s * countIn A s) - wSum4 x (bd4SmearWeight ε) (fun y => gD y * hA_f y) := by
      funext s; dsimp only [Pi.sub_apply, W, hA_f]; linarith [wSum4_mul_countIn_eq x (bd4SmearWeight ε) gD A s]
    rw [hsub]; exact (hW_mem.integrable_mul hY_mem).sub (hdiag_mem.integrable one_le_two)
  have hprod_split : (∫ s, W s * countIn A s ∂spatialLaw r P) =
      (∫ s, wSum4 x (bd4SmearWeight ε) (fun y => gD y * hA_f y) s ∂spatialLaw r P) +
      (∫ s, crossOffSum4 x (bd4SmearWeight ε) gD hA_f s ∂spatialLaw r P) := by
    have heq : (fun s => W s * countIn A s) = fun s =>
        wSum4 x (bd4SmearWeight ε) (fun y => gD y * hA_f y) s +
        crossOffSum4 x (bd4SmearWeight ε) gD hA_f s :=
      funext fun s => wSum4_mul_countIn_eq x (bd4SmearWeight ε) gD A s
    rw [heq, integral_add (hdiag_mem.integrable one_le_two) hcross_int]
  rw [hprod_split]
  dsimp only [W, wSum4, crossOffSum4]
  rw [expected_wSum4 r P x (bd4SmearWeight ε) 16 (abs_bd4SmearWeight_le hε0 hε1)
      hgDhA 1 (fun y => by
        rw [abs_mul]; exact (mul_le_mul (hgD1 y) (hhA1 y) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)),
    expected_crossOffSum4 r P x (bd4SmearWeight ε) 16 (abs_bd4SmearWeight_le hε0 hε1)
      hgD hhA 1 hgD1 hhA1,
    expected_wSum4 r P x (bd4SmearWeight ε) 16 (abs_bd4SmearWeight_le hε0 hε1) hgD 1 hgD1,
    expected_countIn_local r P A hA]
  have hvol_eq : ∀ y ∈ D,
      ((r * (P (openInterval y x)).toNNReal : ℝ≥0) : ℝ) =
        (ρ : ℝ) * deSitter4DiamondVolume H y x := fun y hy => by
    rw [NNReal.coe_mul]
    change (r : ℝ) * P.real (openInterval y x) = _
    dsimp only [P]
    rw [measureReal_ennreal_smul_apply, ← mul_assoc, hfac, Measure.real,
      Measure.restrict_eq_self _ (openInterval_subset_of_mem_local hy),
      deSitter4Measure_openInterval_eq hH hx hy.2]
  have hV_meas : Measurable fun y : Event4 => deSitter4DiamondVolume H y x := by
    unfold deSitter4DiamondVolume; fun_prop
  have hdiag_term :
      (r : ℝ) * (∫ y : Event4, gD y * hA_f y *
        (∫ n : ℕ, bd4SmearWeight ε n ∂poissonMeasure (r * (P (openInterval y x)).toNNReal)) ∂P) =
      (ρ : ℝ) * ∫ y in A, layerKernel (ε * ((ρ : ℝ) * deSitter4DiamondVolume H y x))
        ∂deSitter4Measure H := by
    dsimp only [P]
    rw [integral_smul_measure, smul_eq_mul, ← mul_assoc, hfac]
    congr 1
    have hfun : ∀ y ∈ D, gD y * hA_f y *
        (∫ n : ℕ, bd4SmearWeight ε n ∂poissonMeasure (r * (P (openInterval y x)).toNNReal)) =
        A.indicator (fun y => layerKernel (ε * ((ρ : ℝ) * deSitter4DiamondVolume H y x))) y := by
      intro y hy
      rw [integral_poisson_bd4SmearWeight _ hε0 hε1, hvol_eq y hy]
      dsimp only [gD, hA_f]; rw [Set.indicator_of_mem hy]
      by_cases hyA : y ∈ A <;> simp [hyA]
    change (∫ y in D, _ ∂deSitter4Measure H) = _
    rw [setIntegral_congr_fun hDm hfun, setIntegral_indicator hA, Set.inter_eq_right.mpr hAsub]
  have hmean_prod :
      ((r : ℝ) * ∫ y : Event4, gD y * (∫ n : ℕ, bd4SmearWeight ε n ∂poissonMeasure
          (r * (P (openInterval y x)).toNNReal)) ∂P) * ((r : ℝ) * P.real A) =
      (r : ℝ) ^ 2 * ∫ y : Event4 × Event4, gD y.1 * hA_f y.2 *
        (∫ n : ℕ, bd4SmearWeight ε n ∂poissonMeasure (r * (P (openInterval y.1 x)).toNNReal))
        ∂(P.prod P) := by
    have hPA : P.real A = ∫ y₂ : Event4, hA_f y₂ ∂P := by
      dsimp only [hA_f]; rw [integral_indicator_const _ hA, smul_eq_mul, mul_one]
    rw [show (r : ℝ) * (∫ y, gD y * (∫ n, bd4SmearWeight ε n ∂poissonMeasure
          (r * (P (openInterval y x)).toNNReal)) ∂P) * ((r : ℝ) * P.real A) =
        (r : ℝ) ^ 2 * ((∫ y₁, gD y₁ * (∫ n, bd4SmearWeight ε n ∂poissonMeasure
          (r * (P (openInterval y₁ x)).toNNReal)) ∂P) * (∫ y₂, hA_f y₂ ∂P)) by rw [hPA]; ring]
    congr 1; rw [← integral_prod_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring)
  have hmem_prod : ∀ᵐ y : Event4 × Event4 ∂(μD.prod μD), y.1 ∈ D ∧ y.2 ∈ D :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hDm)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hDm))
  have hlkd_meas : Measurable fun y : Event4 =>
      layerKernelDerivL (ε * ((ρ : ℝ) * deSitter4DiamondVolume H y x)) := by
    have hc : Continuous layerKernelDerivL := by dsimp only [layerKernelDerivL]; fun_prop
    exact hc.measurable.comp (measurable_const.mul (measurable_const.mul hV_meas))
  have hlkd_bd : ∀ y ∈ D, |layerKernelDerivL (ε * ((ρ : ℝ) * deSitter4DiamondVolume H y x))| ≤ 15 :=
    fun y hy => by
      have hV0 : 0 ≤ deSitter4DiamondVolume H y x := by
        rw [← deSitter4Measure_openInterval_eq hH hx hy.2]; exact ENNReal.toReal_nonneg
      have h1 := abs_layerKernelDerivL_le (by positivity : 0 ≤ ε * ((ρ : ℝ) * deSitter4DiamondVolume H y x))
      have h2 : Real.exp (-(ε * ((ρ : ℝ) * deSitter4DiamondVolume H y x) / 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      dsimp only [layerKernelDerivL]; linarith
  let S12 : Set (Event4 × Event4) := {y | y.2 ∈ openInterval y.1 x}
  have hS12 : MeasurableSet S12 := measurableSet_openInterval_pair x
  let Dker : Event4 × Event4 → ℝ := fun y =>
    gD y.1 * hA_f y.2 *
      (∫ n : ℕ, bd4SmearWeight ε (n + (if y.2 ∈ openInterval y.1 x then 1 else 0))
        ∂poissonMeasure (r * (P (openInterval y.1 x)).toNNReal))
  let Mker : Event4 × Event4 → ℝ := fun y =>
    gD y.1 * hA_f y.2 *
      (∫ n : ℕ, bd4SmearWeight ε n ∂poissonMeasure (r * (P (openInterval y.1 x)).toNNReal))
  let Rker : Event4 × Event4 → ℝ := fun y =>
    S12.indicator (fun y => gD y.1 * hA_f y.2 *
      (ε * layerKernelDerivL (ε * ((ρ : ℝ) * deSitter4DiamondVolume H y.1 x)))) y
  have hMker_ae : Mker =ᵐ[μD.prod μD] fun y =>
      gD y.1 * hA_f y.2 * layerKernel (ε * ((ρ : ℝ) * deSitter4DiamondVolume H y.1 x)) := by
    filter_upwards [hmem_prod] with ⟨y₁, y₂⟩ ⟨hy₁, _⟩
    dsimp only [Mker]; rw [integral_poisson_bd4SmearWeight _ hε0 hε1, hvol_eq y₁ hy₁]
  have hDker_sub_ae : (fun y => Dker y - Mker y) =ᵐ[μD.prod μD] Rker := by
    filter_upwards [hmem_prod] with ⟨y₁, y₂⟩ ⟨hy₁, _⟩
    dsimp only [Dker, Mker, Rker]
    by_cases h12 : y₂ ∈ openInterval y₁ x
    · rw [Set.indicator_of_mem (show (y₁, y₂) ∈ S12 from h12)]
      simp only [h12, ↓reduceIte]
      have h1 : Integrable (fun n => bd4SmearWeight ε (n + 1))
          (poissonMeasure (r * (P (openInterval y₁ x)).toNNReal)) :=
        Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 16
          (Filter.Eventually.of_forall fun n => by
            rw [Real.norm_eq_abs]; exact abs_bd4SmearWeight_le hε0 hε1 _)
      have h0 : Integrable (fun n => bd4SmearWeight ε n)
          (poissonMeasure (r * (P (openInterval y₁ x)).toNNReal)) :=
        Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 16
          (Filter.Eventually.of_forall fun n => by
            rw [Real.norm_eq_abs]; exact abs_bd4SmearWeight_le hε0 hε1 _)
      rw [← mul_sub, ← integral_sub h1 h0,
        integral_poisson_bd4SmearWeight_succ_sub_local _ hε0 hε1, hvol_eq y₁ hy₁]
    · rw [Set.indicator_of_notMem (show (y₁, y₂) ∉ S12 from h12)]
      simp only [h12, ↓reduceIte, add_zero, sub_self]
  have hMker_int : Integrable Mker (μD.prod μD) := by
    refine Integrable.of_bound
      ((((hgD.comp measurable_fst).mul (hhA.comp measurable_snd)).mul
        (continuous_cubicKernel.measurable.comp
          (measurable_const.mul (measurable_const.mul
            (hV_meas.comp measurable_fst))))).aestronglyMeasurable.congr hMker_ae.symm)
      16 (Filter.Eventually.of_forall fun ⟨y₁, y₂⟩ => ?_)
    dsimp only [Mker]; rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hki : |∫ n : ℕ, bd4SmearWeight ε n ∂poissonMeasure
        (r * (P (openInterval y₁ x)).toNNReal)| ≤ 16 := by
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_of_norm_le_const (C := (16 : ℝ)) (Filter.Eventually.of_forall fun n =>
        by rw [Real.norm_eq_abs]; exact abs_bd4SmearWeight_le hε0 hε1 n)).trans
        (by rw [probReal_univ, mul_one])
    have hgh : |gD y₁| * |hA_f y₂| ≤ 1 :=
      (mul_le_mul (hgD1 y₁) (hhA1 y₂) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
    exact (mul_le_mul hgh hki (abs_nonneg _) zero_le_one).trans_eq (one_mul 16)
  have hRker_int : Integrable Rker (μD.prod μD) := by
    have hm : Measurable Rker :=
      (((hgD.comp measurable_fst).mul (hhA.comp measurable_snd)).mul
        (measurable_const.mul (hlkd_meas.comp measurable_fst))).indicator hS12
    refine Integrable.of_bound hm.aestronglyMeasurable (ε * 15) ?_
    filter_upwards [hmem_prod] with ⟨y₁, y₂⟩ ⟨hy₁, _⟩
    dsimp only [Rker]
    by_cases h12 : (y₁, y₂) ∈ S12
    · rw [Set.indicator_of_mem h12, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg hε0]
      have hgh : |gD y₁| * |hA_f y₂| ≤ 1 :=
        (mul_le_mul (hgD1 y₁) (hhA1 y₂) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
      have h2 := mul_le_mul_of_nonneg_left (hlkd_bd y₁ hy₁) hε0
      exact (mul_le_mul hgh h2 (by positivity) zero_le_one).trans_eq (one_mul _)
    · rw [Set.indicator_of_notMem h12, norm_zero]; positivity
  have hDker_int : Integrable Dker (μD.prod μD) := by
    have hae : (fun y => Mker y + Rker y) =ᵐ[μD.prod μD] Dker := by
      filter_upwards [hDker_sub_ae] with y hy; linarith
    exact (hMker_int.add hRker_int).congr hae
  have hscale_PP : ∀ F : Event4 × Event4 → ℝ,
      (r : ℝ) ^ 2 * (∫ y, F y ∂(P.prod P)) = (ρ : ℝ) ^ 2 * ∫ y, F y ∂(μD.prod μD) := fun F => by
    dsimp only [P]
    rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, integral_smul_measure,
      smul_eq_mul, ENNReal.toReal_mul, ← mul_assoc]
    have hfac2 : (r : ℝ) ^ 2 * ((m⁻¹).toReal * (m⁻¹).toReal) = (ρ : ℝ) ^ 2 := by
      rw [show (r : ℝ) ^ 2 * ((m⁻¹).toReal * (m⁻¹).toReal) = ((r : ℝ) * (m⁻¹).toReal) ^ 2 by ring,
        hfac]
    rw [hfac2]
  have hoff_term :
      (r : ℝ) ^ 2 * (∫ y, Dker y ∂(P.prod P)) - (r : ℝ) ^ 2 * (∫ y, Mker y ∂(P.prod P)) =
      (ρ : ℝ) * ∫ y in A,
        (ε * (ρ : ℝ) * ∫ z in openInterval p y,
          layerKernelDerivL (ε * ((ρ : ℝ) * deSitter4DiamondVolume H z x))
          ∂deSitter4Measure H) ∂deSitter4Measure H := by
    rw [hscale_PP Dker, hscale_PP Mker, ← mul_sub, ← integral_sub hDker_int hMker_int,
      integral_congr_ae hDker_sub_ae, integral_prod_symm _ hRker_int]
    have hinner : ∀ y₂ ∈ D, (∫ y₁, Rker (y₁, y₂) ∂μD) =
        A.indicator (fun y₂ => ε * ∫ z in openInterval p y₂,
          layerKernelDerivL (ε * ((ρ : ℝ) * deSitter4DiamondVolume H z x))
          ∂deSitter4Measure H) y₂ := by
      intro y₂ hy₂
      by_cases hyA : y₂ ∈ A
      · rw [Set.indicator_of_mem hyA]
        have hsub_py : openInterval p y₂ ⊆ D := fun z hz =>
          ⟨hz.1, chronologicalPast_trans_local hz.2 hy₂.2⟩
        have hfun : ∀ y₁ ∈ D, Rker (y₁, y₂) =
            (openInterval p y₂).indicator (fun z =>
              ε * layerKernelDerivL (ε * ((ρ : ℝ) * deSitter4DiamondVolume H z x))) y₁ := by
          intro y₁ hy₁
          dsimp only [Rker, gD, hA_f]
          have hiff : y₂ ∈ openInterval y₁ x ↔ y₁ ∈ openInterval p y₂ :=
            ⟨fun h => ⟨hy₁.1, h.1⟩, fun h => ⟨h.2, hy₂.2⟩⟩
          by_cases h12 : y₂ ∈ openInterval y₁ x
          · rw [Set.indicator_of_mem (show (y₁, y₂) ∈ S12 from h12),
              Set.indicator_of_mem (hiff.mp h12), Set.indicator_of_mem hy₁,
              Set.indicator_of_mem hyA, one_mul, one_mul]
          · rw [Set.indicator_of_notMem (show (y₁, y₂) ∉ S12 from h12),
              Set.indicator_of_notMem (fun h => h12 (hiff.mpr h))]
        change (∫ y₁ in D, Rker (y₁, y₂) ∂deSitter4Measure H) = _
        rw [setIntegral_congr_fun hDm hfun,
          setIntegral_indicator (isOpen_openInterval p y₂).measurableSet,
          Set.inter_eq_right.mpr hsub_py, integral_const_mul]
      · rw [Set.indicator_of_notMem hyA]
        refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y₁ => ?_)
        dsimp only [Rker, hA_f]; by_cases h12 : (y₁, y₂) ∈ S12 <;> simp [h12, hyA]
    change (ρ : ℝ) ^ 2 * (∫ y₂ in D, (∫ y₁, Rker (y₁, y₂) ∂μD) ∂deSitter4Measure H) = _
    rw [setIntegral_congr_fun hDm hinner, setIntegral_indicator hA, Set.inter_eq_right.mpr hAsub,
      show (ρ : ℝ) ^ 2 = (ρ : ℝ) * (ρ : ℝ) by ring, mul_assoc, ← integral_const_mul]
    congr 1; refine setIntegral_congr_fun hA fun y _ => by ring
  rw [hdiag_term, hmean_prod]
  have hcomb_eq : (ρ : ℝ) * (∫ y in A, layerKernel (ε * ((ρ : ℝ) * deSitter4DiamondVolume H y x))
        ∂deSitter4Measure H) +
      (r : ℝ) ^ 2 * (∫ y, Dker y ∂(P.prod P)) - (r : ℝ) ^ 2 * (∫ y, Mker y ∂(P.prod P)) =
      (ρ : ℝ) * (∫ y in A, layerKernel (ε * ((ρ : ℝ) * deSitter4DiamondVolume H y x))
        ∂deSitter4Measure H) +
      (ρ : ℝ) * (∫ y in A, (ε * (ρ : ℝ) * ∫ z in openInterval p y,
        layerKernelDerivL (ε * ((ρ : ℝ) * deSitter4DiamondVolume H z x))
        ∂deSitter4Measure H) ∂deSitter4Measure H) := by linarith [hoff_term]
  change (ρ : ℝ) * (∫ y in A, layerKernel (ε * ((ρ : ℝ) * deSitter4DiamondVolume H y x))
        ∂deSitter4Measure H) +
      (r : ℝ) ^ 2 * (∫ y, Dker y ∂(P.prod P)) - (r : ℝ) ^ 2 * (∫ y, Mker y ∂(P.prod P)) = _
  rw [hcomb_eq, ← mul_add]
  congr 1
  have h1_int : IntegrableOn (fun y => layerKernel (ε * ((ρ : ℝ) * deSitter4DiamondVolume H y x)))
      A (deSitter4Measure H) := by
    have : IsFiniteMeasure ((deSitter4Measure H).restrict A) :=
      isFiniteMeasure_of_le _ (Measure.restrict_mono hAsub le_rfl)
    refine Integrable.of_bound (continuous_cubicKernel.measurable.comp
      (measurable_const.mul (measurable_const.mul hV_meas))).aestronglyMeasurable 16 ?_
    filter_upwards [ae_restrict_mem hA] with y hy
    rw [Real.norm_eq_abs, ← hvol_eq y (hAsub hy), ← integral_poisson_bd4SmearWeight _ hε0 hε1,
      ← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (C := (16 : ℝ)) (Filter.Eventually.of_forall fun n =>
      by rw [Real.norm_eq_abs]; exact abs_bd4SmearWeight_le hε0 hε1 n)).trans
      (by rw [probReal_univ, mul_one])
  have h2_int : IntegrableOn (fun y => ε * (ρ : ℝ) * ∫ z in openInterval p y,
      layerKernelDerivL (ε * ((ρ : ℝ) * deSitter4DiamondVolume H z x)) ∂deSitter4Measure H)
      A (deSitter4Measure H) := by
    have hR_right := hRker_int.integral_prod_right
    have hcongr_D : IntegrableOn (fun y₂ => A.indicator (fun y₂ =>
        ε * ∫ z in openInterval p y₂,
          layerKernelDerivL (ε * ((ρ : ℝ) * deSitter4DiamondVolume H z x))
          ∂deSitter4Measure H) y₂) D (deSitter4Measure H) := by
      refine IntegrableOn.congr_fun hR_right (fun y₂ hy₂ => ?_) hDm
      by_cases hyA : y₂ ∈ A
      · rw [Set.indicator_of_mem hyA]
        have hsub_py : openInterval p y₂ ⊆ D := fun z hz =>
          ⟨hz.1, chronologicalPast_trans_local hz.2 hy₂.2⟩
        have hfun : ∀ y₁ ∈ D, Rker (y₁, y₂) =
            (openInterval p y₂).indicator (fun z =>
              ε * layerKernelDerivL (ε * ((ρ : ℝ) * deSitter4DiamondVolume H z x))) y₁ := by
          intro y₁ hy₁
          dsimp only [Rker, gD, hA_f]
          have hiff : y₂ ∈ openInterval y₁ x ↔ y₁ ∈ openInterval p y₂ :=
            ⟨fun h => ⟨hy₁.1, h.1⟩, fun h => ⟨h.2, hy₂.2⟩⟩
          by_cases h12 : y₂ ∈ openInterval y₁ x
          · rw [Set.indicator_of_mem (show (y₁, y₂) ∈ S12 from h12),
              Set.indicator_of_mem (hiff.mp h12), Set.indicator_of_mem hy₁,
              Set.indicator_of_mem hyA, one_mul, one_mul]
          · rw [Set.indicator_of_notMem (show (y₁, y₂) ∉ S12 from h12),
              Set.indicator_of_notMem (fun h => h12 (hiff.mpr h))]
        change (∫ y₁ in D, Rker (y₁, y₂) ∂deSitter4Measure H) = _
        rw [setIntegral_congr_fun hDm hfun,
          setIntegral_indicator (isOpen_openInterval p y₂).measurableSet,
          Set.inter_eq_right.mpr hsub_py, integral_const_mul]
      · rw [Set.indicator_of_notMem hyA]
        refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y₁ => ?_)
        dsimp only [Rker, hA_f]; by_cases h12 : (y₁, y₂) ∈ S12 <;> simp [h12, hyA]
    have hA_int := IntegrableOn.congr_fun (hcongr_D.mono_set hAsub)
      (fun y hy => Set.indicator_of_mem hy _) hA
    have hmul := hA_int.const_mul (ρ : ℝ)
    exact IntegrableOn.congr_fun hmul (fun y _ => by ring) hA
  exact (integral_add h1_int h2_int).symm

private theorem log_add_one_sub_div_le_half_sq_local {σ : ℝ} (hσ : 0 ≤ σ) :
    Real.log (1 + σ) - σ / (1 + σ) ≤ σ ^ 2 / 2 := by
  let F : ℝ → ℝ := fun t => t ^ 2 / 2 - Real.log (1 + t) + t / (1 + t)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt F (t * (t ^ 2 + 2 * t) / (1 + t) ^ 2) t := by
    intro t ht
    have h1t : (1 : ℝ) + t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      have := (hasDerivAt_pow 2 t).div_const (2 : ℝ); exact this.congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
      have := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log h1t
      exact this.congr_deriv (by dsimp only [Pi.add_apply, id_eq]; ring)
    have h3 : HasDerivAt (fun s : ℝ => s / (1 + s)) (1 / (1 + t) ^ 2) t := by
      have := (hasDerivAt_id t).div ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)) h1t
      exact this.congr_deriv (by dsimp only [Pi.add_apply, id_eq]; field_simp [h1t]; ring)
    exact ((h1.sub h2).add h3).congr_deriv (by field_simp [h1t]; ring)
  have hmono : MonotoneOn F (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) ?_ ?_ ?_
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Ici] at ht
      exact (hderiv t (Set.Ioi_subset_Ici_self ht)).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ici] at ht
      have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
      rw [(hderiv t ht0).deriv]; positivity
  have hle := hmono (le_refl (0 : ℝ)) hσ hσ
  dsimp only [F] at hle; simp only [zero_div, add_zero, Real.log_one, sub_zero] at hle
  linarith

private theorem ds4_vol_unit_upper_bound_local {y : Event4} (hy : y ∈ chronologicalPast (-1, 0)) :
    deSitter4DiamondVolume 1 y (-1, 0) ≤ (Real.pi / 6) * (-1 - y.1 - ‖y.2‖) ^ 2 := by
  have hnorm_lt : ‖y.2‖ < -1 - y.1 := by
    have h : ‖(0 : Space3) - y.2‖ < (-1 : ℝ) - y.1 := hy; rwa [zero_sub, norm_neg] at h
  set τ : ℝ := -1 - y.1
  have hτ : 0 < τ := lt_of_le_of_lt (norm_nonneg y.2) hnorm_lt
  have hy1 : y.1 = -(1 + τ) := by dsimp only [τ]; ring
  set σ : ℝ := (τ ^ 2 - ‖y.2‖ ^ 2) / (4 * (1 + τ))
  have hσ0 : 0 ≤ σ := by
    have hdiff : 0 ≤ τ ^ 2 - ‖y.2‖ ^ 2 := by nlinarith [norm_nonneg y.2]
    exact div_nonneg hdiff (by positivity)
  have hV_eq : deSitter4DiamondVolume 1 y (-1, 0) =
      (4 * Real.pi / 3) * (Real.log (1 + σ) - σ / (1 + σ)) := by
    unfold deSitter4DiamondVolume
    have hsig : (((-1 : ℝ) - y.1) ^ 2 - ‖(0 : Space3) - y.2‖ ^ 2) / (4 * y.1 * (-1 : ℝ)) = σ := by
      rw [zero_sub, norm_neg, hy1]; dsimp only [σ, τ]; ring
    rw [hsig]; ring
  rw [hV_eq]
  have h1 := mul_le_mul_of_nonneg_left (log_add_one_sub_div_le_half_sq_local hσ0)
    (by positivity : 0 ≤ 4 * Real.pi / 3)
  refine h1.trans ?_
  have hfac : (τ + ‖y.2‖) / (1 + τ) ≤ 2 := by
    rw [div_le_iff₀ (by linarith : 0 < 1 + τ)]; linarith
  have hfac_sq : ((τ + ‖y.2‖) / (1 + τ)) ^ 2 ≤ 4 := by
    have := pow_le_pow_left₀ (by positivity) hfac 2; norm_num at this; exact this
  have hrew : 4 * Real.pi / 3 * (σ ^ 2 / 2) =
      (Real.pi / 24) * ((τ + ‖y.2‖) / (1 + τ)) ^ 2 * (τ - ‖y.2‖) ^ 2 := by
    dsimp only [σ]; field_simp [show (1 : ℝ) + τ ≠ 0 by linarith]; ring
  rw [hrew]
  have hmul := mul_le_mul_of_nonneg_left hfac_sq (by positivity : 0 ≤ Real.pi / 24)
  have hmul2 := mul_le_mul_of_nonneg_right hmul (sq_nonneg (τ - ‖y.2‖))
  linarith

private theorem integral_mul_exp_neg_mul_sq_Ioi_local {c : ℝ} (hc : 0 < c) :
    (∫ u in Set.Ioi (0 : ℝ), u * Real.exp (-(c * u ^ 2))) = 1 / (2 * c) := by
  let F : ℝ → ℝ := fun u => -(1 / (2 * c)) * Real.exp (-(c * u ^ 2))
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt F (u * Real.exp (-(c * u ^ 2))) u := fun u _ => by
    have h1 : HasDerivAt (fun t : ℝ => -(c * t ^ 2)) (-(2 * c * u)) u := by
      have := ((hasDerivAt_pow 2 u).const_mul c).neg; exact this.congr_deriv (by ring)
    exact (h1.exp.const_mul (-(1 / (2 * c)))).congr_deriv (by field_simp [hc.ne'])
  have htend : Tendsto F atTop (𝓝 0) := by
    have hquad : Tendsto (fun u : ℝ => -(c * u ^ 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop hc)
    simpa [F] using (Real.tendsto_exp_atBot.comp hquad).const_mul (-(1 / (2 * c)))
  have hres := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun u hu => by
    exact mul_nonneg (Set.mem_Ioi.mp hu).le (Real.exp_pos _).le) htend
  have hF0 : F 0 = -(1 / (2 * c)) := by dsimp only [F]; simp
  rw [hF0] at hres; linarith

private theorem integral_cone_tail_bound_1d_local {b r_y h τ_eq : ℝ}
    (hb : 0 < b) (hr_y : 0 < r_y) (hh : 0 < h) (hτ_eq : 0 < τ_eq) :
    let bound_s : ℝ → ℝ := fun s =>
      if s ≤ h then Real.pi ^ 2 * s / (4 * b * r_y ^ 2)
      else Real.pi ^ 2 * s / (2 * b * r_y ^ 2) * Real.exp (-(2 * b * τ_eq ^ 2 * (s - h) ^ 2))
    IntegrableOn bound_s (Set.Ioi (0 : ℝ)) volume ∧
    (∫ s in Set.Ioi (0 : ℝ), bound_s s) * Real.sqrt (2 * b) =
      (Real.pi ^ 2 / (4 * b * r_y ^ 2)) *
        (h ^ 2 * Real.sqrt (2 * b) / 2 + h * Real.sqrt Real.pi / τ_eq +
          Real.sqrt (2 * b) / (2 * b * τ_eq ^ 2)) := by
  dsimp only
  let bound_s : ℝ → ℝ := fun s =>
    if s ≤ h then Real.pi ^ 2 * s / (4 * b * r_y ^ 2)
    else Real.pi ^ 2 * s / (2 * b * r_y ^ 2) * Real.exp (-(2 * b * τ_eq ^ 2 * (s - h) ^ 2))
  have hc : 0 < 2 * b * τ_eq ^ 2 := by positivity
  have he1 : IntegrableOn (fun u : ℝ => Real.exp (-(2 * b * τ_eq ^ 2 * u ^ 2)))
      (Set.Ioi (0 : ℝ)) volume :=
    (integrable_exp_neg_mul_sq hc).integrableOn.congr_fun
      (fun u _ => by dsimp only; rw [neg_mul]) measurableSet_Ioi
  have he2 : IntegrableOn (fun u : ℝ => u * Real.exp (-(2 * b * τ_eq ^ 2 * u ^ 2)))
      (Set.Ioi (0 : ℝ)) volume := by
    let F : ℝ → ℝ := fun u => -(1 / (4 * b * τ_eq ^ 2)) * Real.exp (-(2 * b * τ_eq ^ 2 * u ^ 2))
    have htend : Tendsto F atTop (𝓝 0) := by
      have hq : Tendsto (fun u : ℝ => -(2 * b * τ_eq ^ 2 * u ^ 2)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop hc)
      have h1 := (Real.tendsto_exp_atBot.comp hq).const_mul (-(1 / (4 * b * τ_eq ^ 2)))
      rw [mul_zero] at h1; exact h1
    exact integrableOn_Ioi_deriv_of_nonneg (a := (0 : ℝ)) (g := F)
      (g' := fun u => u * Real.exp (-(2 * b * τ_eq ^ 2 * u ^ 2))) (l := 0)
      (by dsimp only [F]; fun_prop)
      (fun u _ => by
        have hd : HasDerivAt (fun t : ℝ => -(2 * b * τ_eq ^ 2 * t ^ 2))
            (-(4 * b * τ_eq ^ 2 * u)) u := by
          have := ((hasDerivAt_pow 2 u).const_mul (2 * b * τ_eq ^ 2)).neg
          exact this.congr_deriv (by ring)
        exact (hd.exp.const_mul (-(1 / (4 * b * τ_eq ^ 2)))).congr_deriv
          (by field_simp [hb.ne', hτ_eq.ne']))
      (fun u hu => mul_nonneg (Set.mem_Ioi.mp hu).le (Real.exp_pos _).le) htend
  have hbd_int : IntegrableOn bound_s (Set.Ioi (0 : ℝ)) volume := by
    have h1 : IntegrableOn (fun s : ℝ => (Set.Ioc (0 : ℝ) h).indicator
        (fun s => Real.pi ^ 2 * s / (4 * b * r_y ^ 2)) s) (Set.Ioi (0 : ℝ)) volume := by
      have hi : IntegrableOn (fun s : ℝ => Real.pi ^ 2 * s / (4 * b * r_y ^ 2))
          (Set.Ioc (0 : ℝ) h) volume :=
        (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      exact (hi.integrable_indicator measurableSet_Ioc).integrableOn
    have h2_raw : IntegrableOn (fun u : ℝ =>
        (Real.pi ^ 2 * (h + u) / (2 * b * r_y ^ 2)) * Real.exp (-(2 * b * τ_eq ^ 2 * u ^ 2)))
        (Set.Ioi (0 : ℝ)) volume := by
      have hsum := (he1.const_mul (Real.pi ^ 2 * h / (2 * b * r_y ^ 2))).add
        (he2.const_mul (Real.pi ^ 2 / (2 * b * r_y ^ 2)))
      exact IntegrableOn.congr_fun hsum (fun u _ => by dsimp only [Pi.add_apply]; ring)
        measurableSet_Ioi
    have h2 : IntegrableOn (fun s : ℝ => (Set.Ioi h).indicator
        (fun s => Real.pi ^ 2 * s / (2 * b * r_y ^ 2) *
          Real.exp (-(2 * b * τ_eq ^ 2 * (s - h) ^ 2))) s) (Set.Ioi (0 : ℝ)) volume := by
      have hshift : Integrable (fun s : ℝ => (Set.Ioi (0 : ℝ)).indicator
          (fun u => (Real.pi ^ 2 * (h + u) / (2 * b * r_y ^ 2)) *
            Real.exp (-(2 * b * τ_eq ^ 2 * u ^ 2))) (s - h)) volume :=
        (h2_raw.integrable_indicator measurableSet_Ioi).comp_sub_right h
      refine hshift.integrableOn.congr_fun (fun s _ => ?_) measurableSet_Ioi
      dsimp only
      by_cases hs : h < s
      · rw [Set.indicator_of_mem (show s - h ∈ Set.Ioi (0 : ℝ) from sub_pos.mpr hs),
          Set.indicator_of_mem (show s ∈ Set.Ioi h from hs), show h + (s - h) = s by ring]
      · rw [Set.indicator_of_notMem (fun (h' : s - h ∈ Set.Ioi (0 : ℝ)) => hs (sub_pos.mp h')),
          Set.indicator_of_notMem (show s ∉ Set.Ioi h from hs)]
    refine IntegrableOn.congr_fun (h1.add h2) (fun s hs => ?_) measurableSet_Ioi
    dsimp only [bound_s, Pi.add_apply]
    by_cases hle : s ≤ h
    · rw [ite_eq_left hle, Set.indicator_of_mem (show s ∈ Set.Ioc 0 h from ⟨hs, hle⟩),
        Set.indicator_of_notMem (show s ∉ Set.Ioi h from not_lt.mpr hle), add_zero]
    · have hgt : h < s := lt_of_not_ge hle
      rw [ite_eq_right hle, Set.indicator_of_notMem (show s ∉ Set.Ioc 0 h from fun h' => hle h'.2),
        Set.indicator_of_mem (show s ∈ Set.Ioi h from hgt), zero_add]
  refine ⟨hbd_int, ?_⟩
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) h ∪ Set.Ioi h :=
    (Set.Ioc_union_Ioi_eq_Ioi hh.le).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) h) (Set.Ioi h) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h1.2 h2
  rw [hunion, setIntegral_union hdisj measurableSet_Ioi
    (hbd_int.mono_set Set.Ioc_subset_Ioi_self)
    (hbd_int.mono_set (Set.Ioi_subset_Ioi hh.le))]
  have hpart1 : (∫ s in Set.Ioc (0 : ℝ) h, bound_s s) =
      Real.pi ^ 2 / (4 * b * r_y ^ 2) * (h ^ 2 / 2) := by
    have hcon : (∫ s in Set.Ioc (0 : ℝ) h, bound_s s) =
        ∫ s in Set.Ioc (0 : ℝ) h, (Real.pi ^ 2 / (4 * b * r_y ^ 2)) * s :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs => by
        dsimp only [bound_s]; rw [ite_eq_left hs.2]; ring
    rw [hcon, integral_const_mul, ← intervalIntegral.integral_of_le hh.le, integral_id]
    ring
  have hpart2 : (∫ s in Set.Ioi h, bound_s s) =
      (Real.pi ^ 2 / (4 * b * r_y ^ 2)) *
        (h * Real.sqrt Real.pi / (Real.sqrt (2 * b) * τ_eq) + 1 / (2 * b * τ_eq ^ 2)) := by
    have hcon : (∫ s in Set.Ioi h, bound_s s) =
        ∫ s in Set.Ioi h, Real.pi ^ 2 * s / (2 * b * r_y ^ 2) *
          Real.exp (-(2 * b * τ_eq ^ 2 * (s - h) ^ 2)) :=
      setIntegral_congr_fun measurableSet_Ioi fun s hs => by
        dsimp only [bound_s]; rw [ite_eq_right (not_le.mpr hs)]
    rw [hcon, ← integral_indicator measurableSet_Ioi]
    have hcomp := integral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun s : ℝ => (Set.Ioi h).indicator (fun s => Real.pi ^ 2 * s / (2 * b * r_y ^ 2) *
        Real.exp (-(2 * b * τ_eq ^ 2 * (s - h) ^ 2))) s) h
    rw [← hcomp]
    have hind : (fun u : ℝ => (Set.Ioi h).indicator (fun s =>
        Real.pi ^ 2 * s / (2 * b * r_y ^ 2) *
          Real.exp (-(2 * b * τ_eq ^ 2 * (s - h) ^ 2))) (u + h)) =
        (Set.Ioi (0 : ℝ)).indicator (fun u =>
          (Real.pi ^ 2 * h / (2 * b * r_y ^ 2)) * Real.exp (-(2 * b * τ_eq ^ 2 * u ^ 2)) +
          (Real.pi ^ 2 / (2 * b * r_y ^ 2)) * (u * Real.exp (-(2 * b * τ_eq ^ 2 * u ^ 2)))) := by
      funext u
      by_cases hu : 0 < u
      · rw [Set.indicator_of_mem (show u + h ∈ Set.Ioi h by simp [hu]),
          Set.indicator_of_mem (show u ∈ Set.Ioi (0 : ℝ) from hu), add_sub_cancel_right]; ring
      · rw [Set.indicator_of_notMem (show u + h ∉ Set.Ioi h by simp [hu]),
          Set.indicator_of_notMem (show u ∉ Set.Ioi (0 : ℝ) from hu)]
    rw [hind, integral_indicator measurableSet_Ioi,
      integral_add (he1.const_mul _) (he2.const_mul _),
      integral_const_mul, integral_const_mul,
      (eq_div_iff (by positivity)).mpr (integral_exp_neg_mul_sq_Ioi hc),
      integral_mul_exp_neg_mul_sq_Ioi_local hc]
    have hsq : Real.sqrt (2 * b * τ_eq ^ 2) = Real.sqrt (2 * b) * τ_eq := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hτ_eq.le]
    rw [hsq]
    have hsb : Real.sqrt (2 * b) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hb.ne', hr_y.ne', hτ_eq.ne', hsb]; ring
  rw [hpart1, hpart2]
  have hsb : Real.sqrt (2 * b) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hb.ne', hr_y.ne', hτ_eq.ne', hsb]
  ring

private theorem integral_past_feedback_unit_le {T : ℝ} (hT : 0 < T) {dvec : Space3}
    {a h : ℝ} (ha : 0 < a) (hh : 0 < h)
    {y : Event4} (hy : y ∈ openInterval (-1 - T, dvec) (-1, 0))
    (hτ_lo : (T + ‖dvec‖) / 2 - h < -1 - y.1)
    (hτ_hi : -1 - y.1 < (T + ‖dvec‖) / 2)
    (hr_lo : 3 * ((T + ‖dvec‖) / 2) / 4 ≤ ‖y.2‖) :
    |a * ∫ z in openInterval (-1 - T, dvec) y,
        ((-10 + 25 * (a * deSitter4DiamondVolume 1 z (-1, 0)) -
          12 * (a * deSitter4DiamondVolume 1 z (-1, 0)) ^ 2 +
          (4 / 3 : ℝ) * (a * deSitter4DiamondVolume 1 z (-1, 0)) ^ 3) *
          Real.exp (-(a * deSitter4DiamondVolume 1 z (-1, 0))))
        ∂deSitter4Measure 1| *
      Real.sqrt (2 * (a * (Real.pi / (48 * (1 + T) ^ 4)))) ≤
      (1280 * (1 + T) ^ 4 / ((T + ‖dvec‖) / 2) ^ 2) *
        (h ^ 2 * Real.sqrt (2 * (a * (Real.pi / (48 * (1 + T) ^ 4)))) / 2 +
          h * Real.sqrt Real.pi / ((T + ‖dvec‖) / 2) +
          Real.sqrt (2 * (a * (Real.pi / (48 * (1 + T) ^ 4)))) /
            (2 * (a * (Real.pi / (48 * (1 + T) ^ 4))) * ((T + ‖dvec‖) / 2) ^ 2)) := by
  let layerKernelDerivL : ℝ → ℝ := fun ξ =>
    (-10 + 25 * ξ - 12 * ξ ^ 2 + (4 / 3 : ℝ) * ξ ^ 3) * Real.exp (-ξ)
  set τ_eq : ℝ := (T + ‖dvec‖) / 2
  have hτ_eq : 0 < τ_eq := by dsimp only [τ_eq]; linarith [norm_nonneg dvec]
  set r_y : ℝ := ‖y.2‖
  have hr_y : 0 < r_y := by linarith
  set τ_y : ℝ := -1 - y.1
  have hnorm_y_lt : r_y < τ_y := by
    have h1 : ‖(0 : Space3) - y.2‖ < (-1 : ℝ) - y.1 := hy.2
    rwa [zero_sub, norm_neg] at h1
  let e_y : Space3 := r_y⁻¹ • y.2
  have he_y : ‖e_y‖ = 1 := by
    dsimp only [e_y]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_y.le)]
    exact inv_mul_cancel₀ hr_y.ne'
  set cT : ℝ := Real.pi / (24 * (1 + T) ^ 4)
  have hcT : 0 < cT := by dsimp only [cT]; positivity
  set b : ℝ := a * (Real.pi / (48 * (1 + T) ^ 4))
  have hb : 0 < b := by dsimp only [b]; positivity
  have hsb_pos : 0 < Real.sqrt (2 * b) := Real.sqrt_pos.mpr (by positivity)
  suffices hmain :
      |a * ∫ z in openInterval (-1 - T, dvec) y,
          ((-10 + 25 * (a * deSitter4DiamondVolume 1 z (-1, 0)) -
            12 * (a * deSitter4DiamondVolume 1 z (-1, 0)) ^ 2 +
            (4 / 3 : ℝ) * (a * deSitter4DiamondVolume 1 z (-1, 0)) ^ 3) *
            Real.exp (-(a * deSitter4DiamondVolume 1 z (-1, 0))))
          ∂deSitter4Measure 1| ≤
        (1280 * (1 + T) ^ 4 / τ_eq ^ 2) *
          (h ^ 2 / 2 + h * Real.sqrt Real.pi / (Real.sqrt (2 * b) * τ_eq) +
            1 / (2 * b * τ_eq ^ 2)) by
    have hmul := mul_le_mul_of_nonneg_right hmain hsb_pos.le
    refine hmul.trans (le_of_eq ?_)
    have hsb : Real.sqrt (2 * b) ≠ 0 := hsb_pos.ne'
    field_simp [hτ_eq.ne', hb.ne', hsb]
  have hbc : b = a / 2 * cT := by
    dsimp only [b, cT]; field_simp [show (1 : ℝ) + T ≠ 0 by linarith]; ring
  let D : Set Event4 := openInterval (-1 - T, dvec) (-1, 0)
  let Py : Set Event4 := openInterval (-1 - T, dvec) y
  have hPy_m : MeasurableSet Py := (isOpen_openInterval _ _).measurableSet
  have hPy_sub : Py ⊆ D := fun z hz =>
    ⟨hz.1, chronologicalPast_trans_local (show z ∈ chronologicalPast y from hz.2)
      (show y ∈ chronologicalPast (-1, 0) from hy.2)⟩
  have hV_meas : Measurable fun z : Event4 => deSitter4DiamondVolume 1 z (-1, 0) := by
    unfold deSitter4DiamondVolume; fun_prop
  let : IsFiniteMeasure ((deSitter4Measure 1).restrict D) :=
    isFiniteMeasure_deSitter4Measure_openInterval one_pos (by norm_num)
  have hPy_fin : IsFiniteMeasure ((deSitter4Measure 1).restrict Py) :=
    isFiniteMeasure_of_le _ (Measure.restrict_mono hPy_sub le_rfl)
  have hE_int : IntegrableOn (fun z : Event4 =>
      Real.exp (-(a / 2 * deSitter4DiamondVolume 1 z (-1, 0)))) Py (deSitter4Measure 1) := by
    refine Integrable.of_bound
      (Real.continuous_exp.measurable.comp (measurable_const.mul hV_meas).neg).aestronglyMeasurable
      1 ?_
    filter_upwards [ae_restrict_mem hPy_m] with z hz
    have hV0 : 0 ≤ deSitter4DiamondVolume 1 z (-1, 0) := by
      rw [← deSitter4Measure_openInterval_eq one_pos (by norm_num) (hPy_sub hz).2]
      exact ENNReal.toReal_nonneg
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have habs_le :
      |a * ∫ z in Py, layerKernelDerivL (a * deSitter4DiamondVolume 1 z (-1, 0))
        ∂deSitter4Measure 1| ≤
      15 * a * ∫ z in Py, Real.exp (-(a / 2 * deSitter4DiamondVolume 1 z (-1, 0)))
        ∂deSitter4Measure 1 := by
    rw [abs_mul, abs_of_pos ha, mul_comm 15 a, mul_assoc a 15]
    refine mul_le_mul_of_nonneg_left ?_ ha.le
    rw [← Real.norm_eq_abs, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hint_n : IntegrableOn (fun z : Event4 =>
        ‖layerKernelDerivL (a * deSitter4DiamondVolume 1 z (-1, 0))‖) Py (deSitter4Measure 1) := by
      refine (hE_int.const_mul 15).mono' ?_ ?_
      · have hc : Continuous layerKernelDerivL := by unfold layerKernelDerivL; fun_prop
        exact (hc.measurable.comp (measurable_const.mul hV_meas)).norm.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem hPy_m] with z hz
        have hV0 : 0 ≤ deSitter4DiamondVolume 1 z (-1, 0) := by
          rw [← deSitter4Measure_openInterval_eq one_pos (by norm_num) (hPy_sub hz).2]
          exact ENNReal.toReal_nonneg
        rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs]
        have h := abs_layerKernelDerivL_le (mul_nonneg ha.le hV0)
        simpa only [show a * deSitter4DiamondVolume 1 z (-1, 0) / 2 =
          a / 2 * deSitter4DiamondVolume 1 z (-1, 0) by ring] using h
    refine setIntegral_mono_on hint_n (hE_int.const_mul 15) hPy_m fun z hz => ?_
    have hV0 : 0 ≤ deSitter4DiamondVolume 1 z (-1, 0) := by
      rw [← deSitter4Measure_openInterval_eq one_pos (by norm_num) (hPy_sub hz).2]
      exact ENNReal.toReal_nonneg
    rw [Real.norm_eq_abs]
    have h := abs_layerKernelDerivL_le (mul_nonneg ha.le hV0)
    simpa only [show a * deSitter4DiamondVolume 1 z (-1, 0) / 2 =
      a / 2 * deSitter4DiamondVolume 1 z (-1, 0) by ring] using h
  refine habs_le.trans ?_
  let F_cone : ℝ → Space3 → ℝ := fun s w =>
    Real.exp (-(b * ((s ^ 2 - ‖w‖ ^ 2) + 2 * r_y * (s - inner ℝ e_y w)) ^ 2))
  let F_tail : ℝ → Space3 → ℝ := fun s w =>
    Real.exp (-(2 * b * τ_eq ^ 2 * (s - h) ^ 2)) *
    Real.exp (-((b / 2) * ((s ^ 2 - ‖w‖ ^ 2) + 2 * r_y * (s - inner ℝ e_y w)) ^ 2))
  let G_dom : Event4 → ℝ := fun z =>
    if y.1 - z.1 ≤ h then F_cone (y.1 - z.1) (z.2 - y.2) else F_tail (y.1 - z.1) (z.2 - y.2)
  have hQ_cone : ∀ z ∈ Py,
      let s := y.1 - z.1
      let w := z.2 - y.2
      0 ≤ (s ^ 2 - ‖w‖ ^ 2) + 2 * r_y * (s - inner ℝ e_y w) ∧
      (s ^ 2 - ‖w‖ ^ 2) + 2 * r_y * (s - inner ℝ e_y w) ≤ (-1 - z.1) ^ 2 - ‖z.2‖ ^ 2 := by
    intro z hz
    have hsw : ‖z.2 - y.2‖ < y.1 - z.1 := by
      have h1 : ‖y.2 - z.2‖ < y.1 - z.1 := hz.2; rwa [norm_sub_rev] at h1
    set s := y.1 - z.1
    set w := z.2 - y.2
    have hs0 : 0 < s := lt_of_le_of_lt (norm_nonneg w) hsw
    have hsw2 : 0 ≤ s ^ 2 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have hcs : inner ℝ e_y w ≤ ‖w‖ := by
      have h := real_inner_le_norm e_y w; rw [he_y, one_mul] at h; exact h
    have hlin : 0 ≤ s - inner ℝ e_y w := by linarith
    have hz1 : -1 - z.1 = τ_y + s := by dsimp only [τ_y, s]; ring
    have hz2 : z.2 = y.2 + w := by dsimp only [w]; abel
    have hnorm_sq : ‖y.2 + w‖ ^ 2 = r_y ^ 2 + 2 * r_y * inner ℝ e_y w + ‖w‖ ^ 2 := by
      rw [norm_add_sq_real]
      have hin : inner ℝ y.2 w = r_y * inner ℝ e_y w := by
        dsimp only [e_y]; rw [inner_smul_left]; simp [mul_inv_cancel_left₀ hr_y.ne']
      rw [hin]; ring
    have hdiff_eq : (-1 - z.1) ^ 2 - ‖z.2‖ ^ 2 =
        (τ_y ^ 2 - r_y ^ 2) + (s ^ 2 - ‖w‖ ^ 2) + 2 * (τ_y - r_y) * s +
        2 * r_y * (s - inner ℝ e_y w) := by
      rw [hz1, hz2, hnorm_sq]; ring
    refine ⟨by nlinarith, ?_⟩
    rw [hdiff_eq]
    have h1 : 0 ≤ τ_y ^ 2 - r_y ^ 2 := by nlinarith
    have h2 : 0 ≤ 2 * (τ_y - r_y) * s := by nlinarith
    linarith
  have hQ_tail : ∀ z ∈ Py, h < y.1 - z.1 →
      2 * τ_eq * (y.1 - z.1 - h) ≤ (-1 - z.1) ^ 2 - ‖z.2‖ ^ 2 := by
    intro z hz hgt
    set s := y.1 - z.1
    set τ_z := -1 - z.1
    have hτz_eq : τ_z = τ_y + s := by dsimp only [τ_z, τ_y, s]; ring
    have hzd : ‖z.2 - dvec‖ < T - τ_z := by
      have h1 : ‖z.2 - dvec‖ < z.1 - (-1 - T) := hz.1
      have : z.1 - (-1 - T) = T - τ_z := by dsimp only [τ_z]; ring
      linarith
    have hz_norm : ‖z.2‖ < 2 * τ_eq - τ_z := by
      have htri : ‖z.2‖ ≤ ‖z.2 - dvec‖ + ‖dvec‖ := by
        simpa [sub_add_cancel] using norm_add_le (z.2 - dvec) dvec
      dsimp only [τ_eq]; linarith
    have hdiff1 : 2 * (s - h) < τ_z - ‖z.2‖ := by linarith
    have hsum1 : τ_eq < τ_z + ‖z.2‖ := by linarith [norm_nonneg z.2]
    have hprod : (2 * (s - h)) * τ_eq ≤ (τ_z - ‖z.2‖) * (τ_z + ‖z.2‖) :=
      mul_le_mul hdiff1.le hsum1.le hτ_eq.le (by linarith)
    nlinarith
  have hdom_pt : ∀ z ∈ Py,
      Real.exp (-(a / 2 * deSitter4DiamondVolume 1 z (-1, 0))) ≤ G_dom z := by
    intro z hz
    have hV_lo := ds4_vol_unit_lower_bound_sq hT (hPy_sub hz)
    have hQ := hQ_cone z hz
    have hVb : b * ((-1 - z.1) ^ 2 - ‖z.2‖ ^ 2) ^ 2 ≤
        a / 2 * deSitter4DiamondVolume 1 z (-1, 0) := by
      rw [hbc, mul_assoc]
      exact mul_le_mul_of_nonneg_left hV_lo (by positivity : 0 ≤ a / 2)
    dsimp only [G_dom]
    by_cases hle : y.1 - z.1 ≤ h
    · rw [ite_eq_left hle]; dsimp only [F_cone]
      refine Real.exp_le_exp.mpr (neg_le_neg (le_trans ?_ hVb))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hQ.1 hQ.2 2) hb.le
    · rw [ite_eq_right hle]; dsimp only [F_tail]
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hgt : h < y.1 - z.1 := lt_of_not_ge hle
      have ht := hQ_tail z hz hgt
      have ht_sq : (2 * τ_eq * (y.1 - z.1 - h)) ^ 2 ≤ ((-1 - z.1) ^ 2 - ‖z.2‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by nlinarith) ht 2
      have hc_sq : ((y.1 - z.1) ^ 2 - ‖z.2 - y.2‖ ^ 2 +
          2 * r_y * (y.1 - z.1 - inner ℝ e_y (z.2 - y.2))) ^ 2 ≤
          ((-1 - z.1) ^ 2 - ‖z.2‖ ^ 2) ^ 2 := pow_le_pow_left₀ hQ.1 hQ.2 2
      have hsplit : 2 * b * τ_eq ^ 2 * (y.1 - z.1 - h) ^ 2 +
          b / 2 * ((y.1 - z.1) ^ 2 - ‖z.2 - y.2‖ ^ 2 +
            2 * r_y * (y.1 - z.1 - inner ℝ e_y (z.2 - y.2))) ^ 2 ≤
          b * ((-1 - z.1) ^ 2 - ‖z.2‖ ^ 2) ^ 2 := by
        have h1 : 2 * b * τ_eq ^ 2 * (y.1 - z.1 - h) ^ 2 =
            (b / 2) * (2 * τ_eq * (y.1 - z.1 - h)) ^ 2 := by ring
        rw [h1]; nlinarith
      linarith
  let C_cone : Set Event4 := {z : Event4 | -1 - T < z.1 ∧ z.1 < y.1 ∧ ‖z.2 - y.2‖ < y.1 - z.1}
  have hC_open : IsOpen C_cone :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        (isOpen_lt (continuous_snd.sub continuous_const).norm
          (continuous_const.sub continuous_fst)))
  have hPy_sub_C : Py ⊆ C_cone := fun z hz => by
    have h1 : ‖z.2 - dvec‖ < z.1 - (-1 - T) := hz.1
    have h2 : ‖y.2 - z.2‖ < y.1 - z.1 := hz.2
    rw [norm_sub_rev] at h2
    exact ⟨by linarith [norm_nonneg (z.2 - dvec)], by linarith [norm_nonneg (z.2 - y.2)], h2⟩
  have hC_fin : volume C_cone < ⊤ := by
    have hsub : C_cone ⊆ Set.Icc (-1 - T) y.1 ×ˢ Metric.closedBall y.2 T := fun z hz =>
      ⟨⟨hz.1.le, hz.2.1.le⟩, by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hy1_le : y.1 < -1 := by linarith [hy.2, norm_nonneg ((0 : Space3) - y.2)]
        linarith [hz.1, hz.2.2]⟩
    exact (measure_mono hsub).trans_lt
      (isCompact_Icc.prod (isCompact_closedBall y.2 T)).measure_lt_top
  have hG_meas : Measurable G_dom := by
    have hS : MeasurableSet {z : Event4 | y.1 - z.1 ≤ h} :=
      measurableSet_le (measurable_const.sub measurable_fst) measurable_const
    have h1 : Measurable fun z : Event4 => F_cone (y.1 - z.1) (z.2 - y.2) := by
      unfold F_cone; fun_prop
    have h2 : Measurable fun z : Event4 => F_tail (y.1 - z.1) (z.2 - y.2) := by
      unfold F_tail; fun_prop
    exact Measurable.ite hS h1 h2
  have hG_int_C : IntegrableOn G_dom C_cone volume := by
    have : IsFiniteMeasure ((volume : Measure Event4).restrict C_cone) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hC_fin⟩
    refine Integrable.of_bound hG_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z => ?_)
    dsimp only [G_dom]
    split_ifs
    · dsimp only [F_cone]; rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    · dsimp only [F_tail]; rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
      have h1 : Real.exp (-(2 * b * τ_eq ^ 2 * (y.1 - z.1 - h) ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      have h2 : Real.exp (-(b / 2 * ((y.1 - z.1) ^ 2 - ‖z.2 - y.2‖ ^ 2 +
          2 * r_y * (y.1 - z.1 - inner ℝ e_y (z.2 - y.2))) ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      exact (mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one).trans_eq (mul_one 1)
  have hstep1 :
      (∫ z in Py, Real.exp (-(a / 2 * deSitter4DiamondVolume 1 z (-1, 0))) ∂deSitter4Measure 1) ≤
      ∫ z in C_cone, G_dom z ∂volume := by
    rw [deSitter4Measure, restrict_withDensity hPy_m,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hdens : ∀ z ∈ Py, ((1 * z.1) ^ 4)⁻¹ ≤ 1 := fun z hz => by
      have hz1 : z.1 < -1 := by
        have h1 : ‖(0 : Space3) - z.2‖ < (-1 : ℝ) - z.1 := (hPy_sub hz).2
        linarith [norm_nonneg ((0 : Space3) - z.2)]
      have h1 : (1 : ℝ) ≤ (1 * z.1) ^ 4 := by
        have : (1 : ℝ) ≤ (-z.1) ^ 4 := one_le_pow₀ (by linarith)
        linarith [show (1 * z.1) ^ 4 = (-z.1) ^ 4 by ring]
      exact inv_le_one_of_one_le₀ h1
    have hcongr : (∫ z in Py, (ENNReal.ofReal ((1 * z.1) ^ 4)⁻¹).toReal •
          Real.exp (-(a / 2 * deSitter4DiamondVolume 1 z (-1, 0))) ∂volume) =
        ∫ z in Py, ((1 * z.1) ^ 4)⁻¹ *
          Real.exp (-(a / 2 * deSitter4DiamondVolume 1 z (-1, 0))) ∂volume :=
      setIntegral_congr_fun hPy_m fun z _ => by
        rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (by positivity)), smul_eq_mul]
    rw [hcongr]
    have hlhs_int : IntegrableOn (fun z : Event4 =>
        ((1 * z.1) ^ 4)⁻¹ * Real.exp (-(a / 2 * deSitter4DiamondVolume 1 z (-1, 0)))) Py volume := by
      refine (hG_int_C.mono_set hPy_sub_C).mono'
        (((by fun_prop : Measurable fun z : Event4 => ((1 * z.1) ^ 4)⁻¹).mul
          (Real.continuous_exp.measurable.comp
            (measurable_const.mul hV_meas).neg)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hPy_m] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (by positivity))
        (Real.exp_pos _).le)]
      have hmul := mul_le_mul (hdens z hz) (hdom_pt z hz) (Real.exp_pos _).le zero_le_one
      linarith
    calc
      (∫ z in Py, _ ∂volume) ≤ ∫ z in Py, G_dom z ∂volume :=
        setIntegral_mono_on hlhs_int (hG_int_C.mono_set hPy_sub_C) hPy_m fun z hz => by
          have := mul_le_mul (hdens z hz) (hdom_pt z hz) (Real.exp_pos _).le zero_le_one
          linarith
      _ ≤ ∫ z in C_cone, G_dom z ∂volume :=
        setIntegral_mono_set hG_int_C
          (Filter.Eventually.of_forall fun z => by
            dsimp only [G_dom]; split_ifs
            · exact (Real.exp_pos _).le
            · exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
          (Filter.Eventually.of_forall hPy_sub_C)
  have hstep2 : (∫ z in C_cone, G_dom z ∂volume) ≤
      (Real.pi ^ 2 / (4 * b * r_y ^ 2)) *
        (h ^ 2 / 2 + h * Real.sqrt Real.pi / (Real.sqrt (2 * b) * τ_eq) +
          1 / (2 * b * τ_eq ^ 2)) := by
    rw [← integral_indicator hC_open.measurableSet,
      Measure.volume_eq_prod, integral_prod _ (hG_int_C.integrable_indicator hC_open.measurableSet)]
    have hslice : ∀ t : ℝ,
        (∫ z2 : Space3, C_cone.indicator G_dom (t, z2)) =
        if t ∈ Set.Ioo (-1 - T) y.1 then
          ∫ w in Metric.ball (0 : Space3) (y.1 - t),
            (if y.1 - t ≤ h then F_cone (y.1 - t) w else F_tail (y.1 - t) w)
        else 0 := by
      intro t
      by_cases ht : t ∈ Set.Ioo (-1 - T) y.1
      · rw [ite_eq_left ht]
        have hfun : (fun z2 : Space3 => C_cone.indicator G_dom (t, z2)) =
            fun z2 => (Metric.ball (0 : Space3) (y.1 - t)).indicator
              (fun w => if y.1 - t ≤ h then F_cone (y.1 - t) w else F_tail (y.1 - t) w)
              (z2 - y.2) := by
          funext z2
          by_cases hw : ‖z2 - y.2‖ < y.1 - t
          · rw [Set.indicator_of_mem (show (t, z2) ∈ C_cone from ⟨ht.1, ht.2, hw⟩),
              Set.indicator_of_mem (show z2 - y.2 ∈ Metric.ball (0 : Space3) (y.1 - t) by
                rwa [Metric.mem_ball, dist_zero_right])]
          · rw [Set.indicator_of_notMem (fun (hz : (t, z2) ∈ C_cone) => hw hz.2.2),
              Set.indicator_of_notMem (fun h' => hw (by rwa [Metric.mem_ball, dist_zero_right] at h'))]
        rw [hfun, integral_sub_right_eq_self _ y.2, integral_indicator measurableSet_ball]
      · rw [ite_eq_right ht]
        refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun z2 => ?_)
        dsimp only; rw [Set.indicator_of_notMem (fun (hz : (t, z2) ∈ C_cone) => ht ⟨hz.1, hz.2.1⟩)]; rfl
    simp_rw [hslice]
    have hrew_Ioo : (∫ t : ℝ, if t ∈ Set.Ioo (-1 - T) y.1 then
          ∫ w in Metric.ball (0 : Space3) (y.1 - t),
            (if y.1 - t ≤ h then F_cone (y.1 - t) w else F_tail (y.1 - t) w) else 0) =
        ∫ s in Set.Ioo (0 : ℝ) (y.1 - (-1 - T)),
          ∫ w in Metric.ball (0 : Space3) s, (if s ≤ h then F_cone s w else F_tail s w) := by
      have h1 : (fun t : ℝ => if t ∈ Set.Ioo (-1 - T) y.1 then
            ∫ w in Metric.ball (0 : Space3) (y.1 - t),
              (if y.1 - t ≤ h then F_cone (y.1 - t) w else F_tail (y.1 - t) w) else 0) =
          (Set.Ioo (-1 - T) y.1).indicator (fun t =>
            ∫ w in Metric.ball (0 : Space3) (y.1 - t),
              (if y.1 - t ≤ h then F_cone (y.1 - t) w else F_tail (y.1 - t) w)) := by
        funext t; by_cases ht : t ∈ Set.Ioo (-1 - T) y.1 <;> simp [ht]
      rw [h1, integral_indicator measurableSet_Ioo]
      let g_s : ℝ → ℝ := fun s =>
        ∫ w in Metric.ball (0 : Space3) s, (if s ≤ h then F_cone s w else F_tail s w)
      have hsub := integral_sub_left_eq_self
        (fun s => (Set.Ioo (0 : ℝ) (y.1 - (-1 - T))).indicator g_s s) (volume : Measure ℝ) y.1
      rw [integral_indicator measurableSet_Ioo] at hsub
      rw [← hsub, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp only
      by_cases ht : t ∈ Set.Ioo (-1 - T) y.1
      · have hs : y.1 - t ∈ Set.Ioo (0 : ℝ) (y.1 - (-1 - T)) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        rw [Set.indicator_of_mem ht, Set.indicator_of_mem hs]
      · have hs : y.1 - t ∉ Set.Ioo (0 : ℝ) (y.1 - (-1 - T)) := fun h' => ht ⟨by linarith [h'.2], by linarith [h'.1]⟩
        rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem hs]
    rw [hrew_Ioo]
    let bound_s : ℝ → ℝ := fun s =>
      if s ≤ h then Real.pi ^ 2 * s / (4 * b * r_y ^ 2)
      else Real.pi ^ 2 * s / (2 * b * r_y ^ 2) * Real.exp (-(2 * b * τ_eq ^ 2 * (s - h) ^ 2))
    have hpt_s : ∀ s ∈ Set.Ioo (0 : ℝ) (y.1 - (-1 - T)),
        (∫ w in Metric.ball (0 : Space3) s, (if s ≤ h then F_cone s w else F_tail s w)) ≤
        bound_s s := by
      intro s hs
      have hs0 : 0 < s := hs.1
      dsimp only [bound_s]
      by_cases hle : s ≤ h
      · simp only [hle, ↓reduceIte]
        exact integral_exp_ball3_cone_linear_le hs0 hr_y hb he_y
      · simp only [hle, ↓reduceIte]
        dsimp only [F_tail]; rw [integral_const_mul]
        have hb2 : 0 < b / 2 := half_pos hb
        have hlin := integral_exp_ball3_cone_linear_le hs0 hr_y hb2 he_y
        have hmul := mul_le_mul_of_nonneg_left hlin
          (Real.exp_pos (-(2 * b * τ_eq ^ 2 * (s - h) ^ 2))).le
        refine hmul.trans (le_of_eq ?_); ring
    obtain ⟨hbd_int, hbd_eval'⟩ := integral_cone_tail_bound_1d_local hb hr_y hh hτ_eq
    have hbd_eval : (∫ s in Set.Ioi (0 : ℝ), bound_s s) =
        (Real.pi ^ 2 / (4 * b * r_y ^ 2)) *
          (h ^ 2 / 2 + h * Real.sqrt Real.pi / (Real.sqrt (2 * b) * τ_eq) +
            1 / (2 * b * τ_eq ^ 2)) := by
      have hsb : Real.sqrt (2 * b) ≠ 0 := hsb_pos.ne'
      apply mul_right_cancel₀ hsb
      rw [hbd_eval']
      field_simp [hb.ne', hr_y.ne', hτ_eq.ne', hsb]
    have hIoo_sub : Set.Ioo (0 : ℝ) (y.1 - (-1 - T)) ⊆ Set.Ioi (0 : ℝ) := fun _ hs => hs.1
    have hbd_int_Ioo : IntegrableOn bound_s (Set.Ioo (0 : ℝ) (y.1 - (-1 - T))) volume :=
      hbd_int.mono_set hIoo_sub
    have hlhs_int_s : IntegrableOn (fun s : ℝ =>
        ∫ w in Metric.ball (0 : Space3) s, (if s ≤ h then F_cone s w else F_tail s w))
        (Set.Ioo (0 : ℝ) (y.1 - (-1 - T))) volume := by
      have hraw := (hG_int_C.integrable_indicator hC_open.measurableSet).integral_prod_left
      have hshift := hraw.comp_sub_left y.1
      refine IntegrableOn.congr_fun hshift.integrableOn (fun s hs => ?_) measurableSet_Ioo
      have ht : y.1 - s ∈ Set.Ioo (-1 - T) y.1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      rw [hslice (y.1 - s), ite_eq_left ht, sub_sub_cancel]
    have hbd_nn : ∀ᵐ s ∂(volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)), 0 ≤ bound_s s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := hs
      dsimp only [bound_s]
      split_ifs
      · positivity
      · positivity
    exact ((setIntegral_mono_on hlhs_int_s hbd_int_Ioo measurableSet_Ioo hpt_s).trans
      (setIntegral_mono_set hbd_int hbd_nn (Filter.Eventually.of_forall hIoo_sub))).trans_eq hbd_eval
  have h12 : (∫ z in Py, Real.exp (-(a / 2 * deSitter4DiamondVolume 1 z (-1, 0)))
        ∂deSitter4Measure 1) ≤
      (Real.pi ^ 2 / (4 * b * r_y ^ 2)) *
        (h ^ 2 / 2 + h * Real.sqrt Real.pi / (Real.sqrt (2 * b) * τ_eq) +
          1 / (2 * b * τ_eq ^ 2)) := hstep1.trans hstep2
  have hmul := mul_le_mul_of_nonneg_left h12 (by positivity : 0 ≤ 15 * a)
  refine hmul.trans ?_
  have hcoef : 15 * a * (Real.pi ^ 2 / (4 * b * r_y ^ 2)) ≤ 1280 * (1 + T) ^ 4 / τ_eq ^ 2 := by
    have h1 : 15 * a * (Real.pi ^ 2 / (4 * b * r_y ^ 2)) =
        180 * Real.pi * (1 + T) ^ 4 / r_y ^ 2 := by
      dsimp only [b]; field_simp [ha.ne', Real.pi_pos.ne', hr_y.ne']; ring
    rw [h1]
    have hpi : Real.pi ≤ 4 := Real.pi_lt_four.le
    have hr2 : (3 * τ_eq / 4) ^ 2 ≤ r_y ^ 2 := pow_le_pow_left₀ (by positivity) hr_lo 2
    have hnum : 180 * Real.pi * (1 + T) ^ 4 ≤ 720 * (1 + T) ^ 4 := by
      have := mul_le_mul_of_nonneg_left hpi (by norm_num : (0 : ℝ) ≤ 180)
      nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + T) 4]
    have hdiv := div_le_div₀ (by positivity : 0 ≤ 720 * (1 + T) ^ 4) hnum (by positivity) hr2
    refine hdiv.trans (le_of_eq ?_); field_simp [hτ_eq.ne']; ring
  have hbrack : 0 ≤ h ^ 2 / 2 + h * Real.sqrt Real.pi / (Real.sqrt (2 * b) * τ_eq) +
      1 / (2 * b * τ_eq ^ 2) := by positivity
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcoef hbrack

private theorem volume_lower_cap_bstd_local {T τ_eq h ρ_p η : ℝ}
    (hh : 0 < h) (hρp : 0 < ρ_p) (hη_pos : 0 < η) (hη_le : η ≤ T)
    (umax : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (humax_m : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin 2) => umax p.1 p.2)
    (humax_bd : ∀ t ∈ Set.Ioo (-1 - τ_eq + h / 2) (-1 - τ_eq + h), ∀ wp,
      0 ≤ umax t wp ∧ umax t wp ≤ T) :
    let Bstd : Set (ℝ × (ℝ × (EuclideanSpace ℝ (Fin 2)))) :=
      {q | q.1 ∈ Set.Ioo (-1 - τ_eq + h / 2) (-1 - τ_eq + h) ∧
        ‖q.2.2‖ < ρ_p ∧
        q.2.1 ∈ Set.Ioo (umax q.1 q.2.2 - η / 2) (umax q.1 q.2.2)}
    ((volume : Measure ℝ).prod
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin 2))))).real Bstd =
      (h / 2) * (Real.pi * ρ_p ^ 2) * (η / 2) := by
  dsimp only
  let Bstd : Set (ℝ × (ℝ × (EuclideanSpace ℝ (Fin 2)))) :=
    {q | q.1 ∈ Set.Ioo (-1 - τ_eq + h / 2) (-1 - τ_eq + h) ∧
      ‖q.2.2‖ < ρ_p ∧
      q.2.1 ∈ Set.Ioo (umax q.1 q.2.2 - η / 2) (umax q.1 q.2.2)}
  have hBstd_m : MeasurableSet Bstd := by
    have h1 : MeasurableSet {q : ℝ × (ℝ × (EuclideanSpace ℝ (Fin 2))) |
        q.1 ∈ Set.Ioo (-1 - τ_eq + h / 2) (-1 - τ_eq + h)} :=
      measurableSet_Ioo.preimage measurable_fst
    have h2 : MeasurableSet {q : ℝ × (ℝ × (EuclideanSpace ℝ (Fin 2))) | ‖q.2.2‖ < ρ_p} :=
      measurableSet_lt (measurable_snd.comp measurable_snd).norm measurable_const
    have hm_umax : Measurable fun q : ℝ × (ℝ × (EuclideanSpace ℝ (Fin 2))) => umax q.1 q.2.2 :=
      humax_m.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    have h3 : MeasurableSet {q : ℝ × (ℝ × (EuclideanSpace ℝ (Fin 2))) |
        umax q.1 q.2.2 - η / 2 < q.2.1} :=
      measurableSet_lt (hm_umax.sub measurable_const) (measurable_fst.comp measurable_snd)
    have h4 : MeasurableSet {q : ℝ × (ℝ × (EuclideanSpace ℝ (Fin 2))) |
        q.2.1 < umax q.1 q.2.2} :=
      measurableSet_lt (measurable_fst.comp measurable_snd) hm_umax
    exact h1.inter (h2.inter (h3.inter h4))
  let I_t : Set ℝ := Set.Ioo (-1 - τ_eq + h / 2) (-1 - τ_eq + h)
  let B2 : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball (0 : (EuclideanSpace ℝ (Fin 2))) ρ_p
  have hfin_Bstd : ((volume : Measure ℝ).prod
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin 2))))) Bstd < ⊤ := by
    have hsub : Bstd ⊆ I_t ×ˢ (Set.Icc (-T) T ×ˢ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin 2))) ρ_p) := by
      rintro ⟨t, u, wp⟩ ⟨ht, hwp, hu_lo, hu_hi⟩
      obtain ⟨humax_nn, humax_le⟩ := humax_bd t ht wp
      refine ⟨ht, ⟨by linarith, by linarith⟩, by rw [Metric.mem_closedBall, dist_zero_right]; exact hwp.le⟩
    refine (measure_mono hsub).trans_lt ?_
    rw [Measure.prod_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioo_lt_top
      (ENNReal.mul_lt_top isCompact_Icc.measure_lt_top
        (isCompact_closedBall (0 : (EuclideanSpace ℝ (Fin 2))) ρ_p).measure_lt_top)
  rw [← integral_indicator_one hBstd_m]
  change (∫ z : ℝ × (ℝ × (EuclideanSpace ℝ (Fin 2))), Bstd.indicator (fun _ => (1 : ℝ)) z
      ∂((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin 2)))))) = _
  rw [integral_prod _ ((integrableOn_const hfin_Bstd.ne).integrable_indicator hBstd_m)]
  have hinner1 : ∀ t : ℝ,
      (∫ p2 : ℝ × (EuclideanSpace ℝ (Fin 2)), Bstd.indicator (fun _ => (1 : ℝ)) (t, p2)
        ∂((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin 2))))) =
      I_t.indicator (fun _ => (Real.pi * ρ_p ^ 2) * (η / 2)) t := by
    intro t
    by_cases ht : t ∈ I_t
    · rw [Set.indicator_of_mem ht]
      let S_t : Set (ℝ × (EuclideanSpace ℝ (Fin 2))) := {p2 | ‖p2.2‖ < ρ_p ∧
        p2.1 ∈ Set.Ioo (umax t p2.2 - η / 2) (umax t p2.2)}
      have hSt_m : MeasurableSet S_t := by
        have hm1 : Measurable fun p2 : ℝ × (EuclideanSpace ℝ (Fin 2)) => umax t p2.2 :=
          humax_m.comp (measurable_const.prodMk measurable_snd)
        exact (measurableSet_lt measurable_snd.norm measurable_const).inter
          ((measurableSet_lt (hm1.sub measurable_const) measurable_fst).inter
            (measurableSet_lt measurable_fst hm1))
      have hfin_St : ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin 2)))) S_t < ⊤ := by
        have hsub : S_t ⊆ Set.Icc (-T) T ×ˢ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin 2))) ρ_p := by
          rintro ⟨u, wp⟩ ⟨hwp, hu_lo, hu_hi⟩
          obtain ⟨humax_nn, humax_le⟩ := humax_bd t ht wp
          refine ⟨⟨by linarith, by linarith⟩, by rw [Metric.mem_closedBall, dist_zero_right]; exact hwp.le⟩
        refine (measure_mono hsub).trans_lt ?_
        rw [Measure.prod_prod]
        exact ENNReal.mul_lt_top isCompact_Icc.measure_lt_top
          (isCompact_closedBall (0 : (EuclideanSpace ℝ (Fin 2))) ρ_p).measure_lt_top
      have hfun : (fun p2 : ℝ × (EuclideanSpace ℝ (Fin 2)) => Bstd.indicator (fun _ => (1 : ℝ)) (t, p2)) =
          S_t.indicator (fun _ => (1 : ℝ)) := by
        funext ⟨u, wp⟩
        by_cases h1 : (u, wp) ∈ S_t
        · rw [Set.indicator_of_mem (show (t, u, wp) ∈ Bstd from ⟨ht, h1⟩),
            Set.indicator_of_mem h1]
        · rw [Set.indicator_of_notMem (fun (h' : (t, u, wp) ∈ Bstd) => h1 h'.2),
            Set.indicator_of_notMem h1]
      rw [hfun, integral_prod_symm _ ((integrableOn_const hfin_St.ne).integrable_indicator hSt_m)]
      have hinner2 : ∀ wp : (EuclideanSpace ℝ (Fin 2)),
          (∫ u : ℝ, S_t.indicator (fun _ => (1 : ℝ)) (u, wp)) =
          B2.indicator (fun _ => η / 2) wp := by
        intro wp
        by_cases hwp : wp ∈ B2
        · rw [Set.indicator_of_mem hwp]
          have hwp_lt : ‖wp‖ < ρ_p := by rwa [Metric.mem_ball, dist_zero_right] at hwp
          let a_u : ℝ := umax t wp - η / 2
          let b_u : ℝ := umax t wp
          have hfun2 : (fun u : ℝ => S_t.indicator (fun _ => (1 : ℝ)) (u, wp)) =
              (Set.Ioo a_u b_u).indicator (1 : ℝ → ℝ) := by
            funext u; by_cases hu : u ∈ Set.Ioo a_u b_u
            · rw [Set.indicator_of_mem (show (u, wp) ∈ S_t from ⟨hwp_lt, hu⟩),
                Set.indicator_of_mem hu]; rfl
            · rw [Set.indicator_of_notMem (fun (h' : (u, wp) ∈ S_t) => hu h'.2),
                Set.indicator_of_notMem hu]
          rw [hfun2, integral_indicator_one measurableSet_Ioo, Measure.real, Real.volume_Ioo,
            show b_u - a_u = η / 2 by dsimp only [a_u, b_u]; ring,
            ENNReal.toReal_ofReal (by positivity)]
        · rw [Set.indicator_of_notMem hwp]
          have hwp_ge : ¬ ‖wp‖ < ρ_p := fun h' => hwp (by rwa [Metric.mem_ball, dist_zero_right])
          refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun u => ?_)
          dsimp only; rw [Set.indicator_of_notMem (fun (h' : (u, wp) ∈ S_t) => hwp_ge h'.1)]; rfl
      simp_rw [hinner2]
      rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul, Measure.real,
        EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hρp.le, ENNReal.toReal_ofReal Real.pi_pos.le]
      ring
    · rw [Set.indicator_of_notMem ht]
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun p2 => ?_)
      dsimp only; rw [Set.indicator_of_notMem (fun (h' : (t, p2) ∈ Bstd) => ht h'.1)]; rfl
  simp_rw [hinner1]
  rw [integral_indicator_const _ measurableSet_Ioo, smul_eq_mul, Measure.real, Real.volume_Ioo,
    show (-1 - τ_eq + h) - (-1 - τ_eq + h / 2) = h / 2 by ring,
    ENNReal.toReal_ofReal (by positivity)]
  ring

private theorem lower_cap_geom_local {T : ℝ} (hT : 0 < T) {dvec : Space3}
    (hD : ‖dvec‖ < T) {τ_eq r_eq h ρ_p η : ℝ}
    (hτ_def : τ_eq = (T + ‖dvec‖) / 2) (hr_def : r_eq = (T - ‖dvec‖) / 2)
    (hh : 0 < h) (hη_pos : 0 < η)
    (hh_τ : h ≤ τ_eq / 8)
    (hρp_le : ρ_p ≤ 3 * τ_eq / 4)
    (hρp_nz : dvec ≠ 0 → ρ_p ^ 2 ≤ τ_eq * r_eq * h / (8 * T))
    (hη_τ : η ≤ τ_eq / 8) (hη_r : η ≤ r_eq / (2 * T) * h)
    {space3SplitEquiv : Space3 ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 2)}
    (space3SplitEquiv_symm_norm_sq : ∀ (w0 : ℝ) (wp : EuclideanSpace ℝ (Fin 2)),
      ‖space3SplitEquiv.symm (w0, wp)‖ ^ 2 = w0 ^ 2 + ‖wp‖ ^ 2)
    (space3SplitEquiv_symm_inner_single0 : ∀ (w0 : ℝ) (wp : EuclideanSpace ℝ (Fin 2)),
      inner ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (space3SplitEquiv.symm (w0, wp)) = w0)
    {L : Space3 ≃ₗᵢ[ℝ] Space3}
    (hL_dvec : dvec = ‖dvec‖ • L (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
    {y : Event4}
    (ht : y.1 ∈ Set.Ioo (-1 - τ_eq + h / 2) (-1 - τ_eq + h))
    (hwp : ‖(space3SplitEquiv (L.symm y.2)).2‖ < ρ_p)
    (hu_lo : Real.sqrt ((-1 - y.1) ^ 2 - ‖(space3SplitEquiv (L.symm y.2)).2‖ ^ 2) - η / 2 <
      (space3SplitEquiv (L.symm y.2)).1)
    (hu_hi : (space3SplitEquiv (L.symm y.2)).1 <
      Real.sqrt ((-1 - y.1) ^ 2 - ‖(space3SplitEquiv (L.symm y.2)).2‖ ^ 2)) :
    y ∈ openInterval (-1 - T, dvec) (-1, 0) ∧
    τ_eq - h < -1 - y.1 ∧ -1 - y.1 < τ_eq - h / 2 ∧
    3 * τ_eq / 4 ≤ ‖y.2‖ ∧ -1 - y.1 - ‖y.2‖ ≤ η := by
  have hτ : 0 < τ_eq := by linarith [norm_nonneg dvec]
  have hr : 0 < r_eq := by linarith
  set τ_y : ℝ := -1 - y.1
  set u : ℝ := (space3SplitEquiv (L.symm y.2)).1
  set wp : (EuclideanSpace ℝ (Fin 2)) := (space3SplitEquiv (L.symm y.2)).2
  have hτ_lo : τ_eq - h < τ_y := by dsimp only [τ_y]; linarith [ht.2]
  have hτ_hi : τ_y < τ_eq - h / 2 := by dsimp only [τ_y]; linarith [ht.1]
  have hτ_ge : 7 * τ_eq / 8 ≤ τ_y := by linarith
  have hτ_pos : 0 < τ_y := by linarith
  have hrad_ge : (3 * τ_eq / 8) ^ 2 ≤ τ_y ^ 2 - ‖wp‖ ^ 2 := by
    have h1 : ‖wp‖ ^ 2 ≤ (3 * τ_eq / 4) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg wp) (hwp.le.trans hρp_le) 2
    have h2 : (7 * τ_eq / 8) ^ 2 ≤ τ_y ^ 2 := pow_le_pow_left₀ (by positivity) hτ_ge 2
    nlinarith
  set u_max : ℝ := Real.sqrt (τ_y ^ 2 - ‖wp‖ ^ 2)
  have humax_ge : 3 * τ_eq / 8 ≤ u_max := by
    dsimp only [u_max]; rw [Real.le_sqrt (by positivity) (by nlinarith)]; exact hrad_ge
  have humax_le : u_max ≤ τ_y := by
    dsimp only [u_max]; rw [Real.sqrt_le_left hτ_pos.le]; nlinarith [sq_nonneg ‖wp‖]
  have hu_lo' : u_max - η / 2 < u := hu_lo
  have hu_hi' : u < u_max := hu_hi
  have hu_pos : 0 < u := by linarith
  have hy2_norm_sq : ‖y.2‖ ^ 2 = u ^ 2 + ‖wp‖ ^ 2 := by
    have h1 : y.2 = L (space3SplitEquiv.symm (u, wp)) := by dsimp only [u, wp]; simp
    rw [h1, L.norm_map, space3SplitEquiv_symm_norm_sq]
  have hsq_umax : u_max ^ 2 = τ_y ^ 2 - ‖wp‖ ^ 2 := Real.sq_sqrt (by nlinarith)
  have hy2_lt_τ : ‖y.2‖ < τ_y := by
    have hsq : ‖y.2‖ ^ 2 < τ_y ^ 2 := by rw [hy2_norm_sq]; nlinarith
    nlinarith [norm_nonneg y.2]
  have hgap_le : τ_y - ‖y.2‖ ≤ η := by
    have hsq_diff : τ_y ^ 2 - ‖y.2‖ ^ 2 < η * τ_y := by
      rw [hy2_norm_sq]
      have : τ_y ^ 2 - (u ^ 2 + ‖wp‖ ^ 2) = (u_max - u) * (u_max + u) := by linarith
      rw [this]; nlinarith
    have hden : τ_y ≤ τ_y + ‖y.2‖ := le_add_of_nonneg_right (norm_nonneg y.2)
    nlinarith
  have hy2_ge : 3 * τ_eq / 4 ≤ ‖y.2‖ := by linarith
  have hy_past : y ∈ chronologicalPast (-1, 0) := by
    change ‖(0 : Space3) - y.2‖ < (-1 : ℝ) - y.1; rw [zero_sub, norm_neg]; exact hy2_lt_τ
  have hy_fut : (-1 - T, dvec) ∈ chronologicalPast y := by
    change ‖y.2 - dvec‖ < y.1 - (-1 - T)
    have hrhs : y.1 - (-1 - T) = T - τ_y := by dsimp only [τ_y]; ring
    rw [hrhs]
    have hT_sub_pos : 0 < T - τ_y := by linarith [norm_nonneg dvec]
    by_cases hd0 : dvec = 0
    · rw [hd0, sub_zero]
      have hτ_eq_half : τ_eq = T / 2 := by rw [hτ_def, hd0, norm_zero, add_zero]
      linarith
    · have hρp_sq : ρ_p ^ 2 ≤ τ_eq * r_eq * h / (8 * T) := hρp_nz hd0
      have hgap_u1 : τ_y - u_max ≤ r_eq / (4 * T) * h := by
        have h1 : (τ_y - u_max) * (τ_y + u_max) = ‖wp‖ ^ 2 := by nlinarith
        have h2 : ‖wp‖ ^ 2 ≤ τ_eq * r_eq * h / (8 * T) :=
          (pow_le_pow_left₀ (norm_nonneg wp) hwp.le 2).trans hρp_sq
        have h3 : τ_eq / 2 ≤ τ_y + u_max := by linarith
        have h4 : (τ_y - u_max) * (τ_eq / 2) ≤ τ_eq * r_eq * h / (8 * T) := by
          have := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ τ_y - u_max)
          linarith
        have h5 : (τ_y - u_max) * (τ_eq / 2) ≤ (r_eq / (4 * T) * h) * (τ_eq / 2) := by
          refine h4.trans (le_of_eq ?_); ring
        exact le_of_mul_le_mul_right h5 (by positivity)
      have hquarter : r_eq / (4 * T) * h = (r_eq / (2 * T) * h) / 2 := by ring
      have hτ_sub_u : τ_y - u < r_eq / (2 * T) * h := by linarith
      have hτ_sub_u_nn : 0 ≤ τ_y - u := by linarith
      have hdist_sq : ‖y.2 - dvec‖ ^ 2 = u ^ 2 + ‖wp‖ ^ 2 - 2 * ‖dvec‖ * u + ‖dvec‖ ^ 2 := by
        have h1 : y.2 - dvec = L (space3SplitEquiv.symm (u, wp) -
            ‖dvec‖ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) := by
          rw [map_sub, map_smul, ← hL_dvec]; dsimp only [u, wp]; simp
        have hsn : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by simp
        rw [h1, L.norm_map, norm_sub_sq_real, space3SplitEquiv_symm_norm_sq,
          real_inner_smul_right, real_inner_comm, space3SplitEquiv_symm_inner_single0,
          norm_smul, Real.norm_of_nonneg (norm_nonneg dvec), hsn, mul_one]
        ring
      have hdiff_id : (T - τ_y) ^ 2 - (τ_y ^ 2 - 2 * ‖dvec‖ * u + ‖dvec‖ ^ 2) =
          4 * r_eq * (τ_eq - τ_y) - 2 * ‖dvec‖ * (τ_y - u) := by
        rw [hτ_def, hr_def]; ring
      have hstrict : ‖y.2 - dvec‖ ^ 2 < (T - τ_y) ^ 2 := by
        have h1 : ‖y.2 - dvec‖ ^ 2 < τ_y ^ 2 - 2 * ‖dvec‖ * u + ‖dvec‖ ^ 2 := by
          rw [hdist_sq]; nlinarith
        have h2 : 2 * ‖dvec‖ * (τ_y - u) < 2 * T * (r_eq / (2 * T) * h) := by
          have hlt1 : ‖dvec‖ * (τ_y - u) ≤ T * (τ_y - u) :=
            mul_le_mul_of_nonneg_right hD.le hτ_sub_u_nn
          have hlt2 : T * (τ_y - u) < T * (r_eq / (2 * T) * h) :=
            mul_lt_mul_of_pos_left hτ_sub_u hT
          linarith
        have h3 : 2 * T * (r_eq / (2 * T) * h) = r_eq * h := by field_simp [hT.ne']
        have h4 : 2 * r_eq * h < 4 * r_eq * (τ_eq - τ_y) := by nlinarith
        linarith [mul_pos hr hh]
      nlinarith [norm_nonneg (y.2 - dvec)]
  exact ⟨⟨hy_fut, hy_past⟩, hτ_lo, hτ_hi, hy2_ge, hgap_le⟩

open Classical in
private theorem exists_unit_lower_cap_local {T : ℝ} (hT : 0 < T) {dvec : Space3}
    (hD : ‖dvec‖ < T) :
    ∃ c₀ a₀ : ℝ, 0 < c₀ ∧ 0 < a₀ ∧
      (T = 1 → dvec = 0 → (1 / 10 ^ 6 : ℝ) < c₀ ∧ a₀ ≤ (10 ^ 12 : ℝ)) ∧
      ∀ {a : ℝ}, a₀ ≤ a →
        ∃ A0 : Set Event4, MeasurableSet A0 ∧ A0 ⊆ openInterval (-1 - T, dvec) (-1, 0) ∧
          6 * c₀ ≤ Real.sqrt a * (deSitter4Measure 1).real A0 ∧
          ∀ y ∈ A0, (1 / 4 : ℝ) ≤
            layerKernel (a * deSitter4DiamondVolume 1 y (-1, 0)) +
              a * ∫ z in openInterval (-1 - T, dvec) y,
                ((-10 + 25 * (a * deSitter4DiamondVolume 1 z (-1, 0)) -
                  12 * (a * deSitter4DiamondVolume 1 z (-1, 0)) ^ 2 +
                  (4 / 3 : ℝ) * (a * deSitter4DiamondVolume 1 z (-1, 0)) ^ 3) *
                  Real.exp (-(a * deSitter4DiamondVolume 1 z (-1, 0))))
                ∂deSitter4Measure 1 := by
  let layerKernelDerivL : ℝ → ℝ := fun ξ =>
    (-10 + 25 * ξ - 12 * ξ ^ 2 + (4 / 3 : ℝ) * ξ ^ 3) * Real.exp (-ξ)
  let τ_eq : ℝ := (T + ‖dvec‖) / 2
  let r_eq : ℝ := (T - ‖dvec‖) / 2
  let K_bar : ℝ := 1280 * (1 + T) ^ 4 / τ_eq ^ 2
  let h : ℝ := min (r_eq / 2) (min (τ_eq / 8) (1 / Real.sqrt (3 * K_bar)))
  let ρ_p : ℝ := if dvec = 0 then 3 * τ_eq / 4
    else min (3 * τ_eq / 4) (Real.sqrt (τ_eq * r_eq * h / (8 * T)))
  let c₀ : ℝ := (1 / (1 + τ_eq) ^ 4) * (h / 2) * (Real.pi * ρ_p ^ 2) * (1 / 60)
  let a₀ : ℝ := max 1 (max (8 * (1 + T) ^ 4 * (24 * K_bar * h / τ_eq) ^ 2)
    (max (8 * (1 + T) ^ 4 * (12 * K_bar / τ_eq ^ 2))
      ((1 / (5 * min (τ_eq / 8) (r_eq / (2 * T) * h))) ^ 2)))
  have hτ : 0 < τ_eq := by dsimp only [τ_eq]; linarith [norm_nonneg dvec]
  have hr : 0 < r_eq := by dsimp only [r_eq]; linarith
  have hK : 0 < K_bar := by dsimp only [K_bar]; positivity
  have hh : 0 < h := by
    dsimp only [h]; exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hρp : 0 < ρ_p := by
    dsimp only [ρ_p]; split_ifs
    · positivity
    · exact lt_min (by positivity) (by positivity)
  have hC : 0 < c₀ := by dsimp only [c₀]; positivity
  have hA : 0 < a₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hwit : T = 1 → dvec = 0 → (1 / 10 ^ 6 : ℝ) < c₀ ∧ a₀ ≤ (10 ^ 12 : ℝ) := by
    intro hT1 hd0
    have hτ1 : τ_eq = 1 / 2 := by simp [τ_eq, hT1, hd0]
    have hr1 : r_eq = 1 / 2 := by simp [r_eq, hT1, hd0]
    have hK1 : K_bar = 81920 := by dsimp only [K_bar]; rw [hT1, hτ1]; norm_num
    have hsq_lo : (400 : ℝ) < Real.sqrt (3 * 81920) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hsq_hi : Real.sqrt (3 * 81920) < (500 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hh1_eq : h = 1 / Real.sqrt (3 * 81920) := by
      dsimp only [h]; rw [hτ1, hr1, hK1]
      have hlt1 : 1 / Real.sqrt (3 * 81920) < 1 / 16 := by
        rw [one_div_lt_one_div (by positivity) (by norm_num)]; linarith
      rw [min_eq_right (by linarith : 1 / Real.sqrt (3 * 81920) ≤ 1 / 2 / 8),
        min_eq_right (by linarith : 1 / Real.sqrt (3 * 81920) ≤ 1 / 2 / 2)]
    have hh1_lo : (1 / 500 : ℝ) < h := by
      rw [hh1_eq]; exact one_div_lt_one_div_of_lt (by positivity) hsq_hi
    have hh1_hi : h < (1 / 400 : ℝ) := by
      rw [hh1_eq]; exact one_div_lt_one_div_of_lt (by norm_num) hsq_lo
    have hρp1 : ρ_p = 3 * (1 / 2) / 4 := by dsimp only [ρ_p]; rw [ite_eq_left hd0, hτ1]
    constructor
    · dsimp only [c₀]; rw [hτ1, hρp1]
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have h1 : (1 / 500 : ℝ) / 2 < h / 2 := by linarith
      have h2 : (3 : ℝ) * (3 * (1 / 2) / 4) ^ 2 < Real.pi * (3 * (1 / 2) / 4) ^ 2 :=
        mul_lt_mul_of_pos_right hpi3 (by positivity)
      have hmul := mul_lt_mul'' h1 h2 (by positivity) (by positivity)
      have hmul2 := mul_lt_mul_of_pos_left hmul (by positivity : 0 < (1 : ℝ) / (1 + 1 / 2) ^ 4)
      have hmul3 := mul_lt_mul_of_pos_right hmul2 (by positivity : 0 < (1 / 60 : ℝ))
      linarith
    · dsimp only [a₀]; rw [hT1, hτ1, hr1, hK1]
      refine max_le (by norm_num) (max_le ?_ (max_le ?_ ?_))
      · have h1 : 24 * 81920 * h / (1 / 2) ≤ 24 * 81920 * (1 / 400) / (1 / 2) := by linarith
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        nlinarith
      · norm_num
      · have hmin_ge : (1 / 2000 : ℝ) ≤ min (1 / 2 / 8) (1 / 2 / (2 * 1) * h) :=
          le_min (by norm_num) (by linarith)
        have hinv : 1 / (5 * min (1 / 2 / 8) (1 / 2 / (2 * 1) * h)) ≤ 400 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        have hsq := pow_le_pow_left₀ (by positivity) hinv 2
        linarith
  refine ⟨c₀, a₀, hC, hA, hwit, fun {a} ha => ?_⟩
  obtain ⟨space3SplitEquiv, measurePreserving_space3SplitEquiv,
    space3SplitEquiv_symm_norm_sq, space3SplitEquiv_symm_inner_single0⟩ :=
    exists_space3_split_equiv
  have ha_pos : 0 < a := lt_of_lt_of_le hA ha
  set η : ℝ := 1 / (5 * Real.sqrt a)
  have hη_pos : 0 < η := by positivity
  have hh_τ : h ≤ τ_eq / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hh_K : h ≤ 1 / Real.sqrt (3 * K_bar) := (min_le_right _ _).trans (min_le_right _ _)
  have hρp_le : ρ_p ≤ 3 * τ_eq / 4 := by
    dsimp only [ρ_p]; split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have hρp_nz : dvec ≠ 0 → ρ_p ^ 2 ≤ τ_eq * r_eq * h / (8 * T) := fun hd0 => by
    have h1 : ρ_p ≤ Real.sqrt (τ_eq * r_eq * h / (8 * T)) := by
      dsimp only [ρ_p]; rw [ite_eq_right hd0]; exact min_le_right _ _
    have h2 := pow_le_pow_left₀ hρp.le h1 2
    rwa [Real.sq_sqrt (by positivity)] at h2
  have hη_min : η ≤ min (τ_eq / 8) (r_eq / (2 * T) * h) := by
    have hm_pos : 0 < min (τ_eq / 8) (r_eq / (2 * T) * h) :=
      lt_min (by positivity) (by positivity)
    have ha3 : (1 / (5 * min (τ_eq / 8) (r_eq / (2 * T) * h))) ^ 2 ≤ a :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ha))
    have hsq := Real.sqrt_le_sqrt ha3
    rw [Real.sqrt_sq (by positivity)] at hsq
    dsimp only [η]
    rw [div_le_iff₀ (by positivity)] at hsq
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hη_τ : η ≤ τ_eq / 8 := hη_min.trans (min_le_left _ _)
  have hη_r : η ≤ r_eq / (2 * T) * h := hη_min.trans (min_le_right _ _)
  let e0 : Space3 := if dvec = 0 then EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    else ‖dvec‖⁻¹ • dvec
  have he0 : ‖e0‖ = 1 := by
    dsimp only [e0]; split_ifs with h0
    · simp
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg dvec)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
  have hdvec_eq : dvec = ‖dvec‖ • e0 := by
    dsimp only [e0]; split_ifs with h0
    · simp [h0]
    · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0), one_smul]
  obtain ⟨L, hL⟩ := exists_isometry_single_zero he0
  have hL_dvec : dvec = ‖dvec‖ • L (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) := by
    rw [hL]; exact hdvec_eq
  let φ : Event4 ≃ᵐ ℝ × (ℝ × (EuclideanSpace ℝ (Fin 2))) :=
    (MeasurableEquiv.refl ℝ).prodCongr (L.symm.toHomeomorph.toMeasurableEquiv.trans space3SplitEquiv)
  have hφ_mp : MeasurePreserving φ (volume : Measure Event4)
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin 2))))) := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id (volume : Measure ℝ)).prod
      (measurePreserving_space3SplitEquiv.comp L.symm.measurePreserving)
  let Bstd : Set (ℝ × (ℝ × (EuclideanSpace ℝ (Fin 2)))) :=
    {q | q.1 ∈ Set.Ioo (-1 - τ_eq + h / 2) (-1 - τ_eq + h) ∧
      ‖q.2.2‖ < ρ_p ∧
      q.2.1 ∈ Set.Ioo
        (Real.sqrt ((-1 - q.1) ^ 2 - ‖q.2.2‖ ^ 2) - η / 2)
        (Real.sqrt ((-1 - q.1) ^ 2 - ‖q.2.2‖ ^ 2))}
  have hBstd_m : MeasurableSet Bstd := by
    have h1 : MeasurableSet {q : ℝ × (ℝ × (EuclideanSpace ℝ (Fin 2))) |
        q.1 ∈ Set.Ioo (-1 - τ_eq + h / 2) (-1 - τ_eq + h)} :=
      measurableSet_Ioo.preimage measurable_fst
    have h2 : MeasurableSet {q : ℝ × (ℝ × (EuclideanSpace ℝ (Fin 2))) | ‖q.2.2‖ < ρ_p} :=
      measurableSet_lt (measurable_snd.comp measurable_snd).norm measurable_const
    have hm_umax : Measurable fun q : ℝ × (ℝ × (EuclideanSpace ℝ (Fin 2))) =>
        Real.sqrt ((-1 - q.1) ^ 2 - ‖q.2.2‖ ^ 2) := by fun_prop
    have h3 : MeasurableSet {q : ℝ × (ℝ × (EuclideanSpace ℝ (Fin 2))) |
        Real.sqrt ((-1 - q.1) ^ 2 - ‖q.2.2‖ ^ 2) - η / 2 < q.2.1} :=
      measurableSet_lt (hm_umax.sub measurable_const) (measurable_fst.comp measurable_snd)
    have h4 : MeasurableSet {q : ℝ × (ℝ × (EuclideanSpace ℝ (Fin 2))) |
        q.2.1 < Real.sqrt ((-1 - q.1) ^ 2 - ‖q.2.2‖ ^ 2)} :=
      measurableSet_lt (measurable_fst.comp measurable_snd) hm_umax
    exact h1.inter (h2.inter (h3.inter h4))
  let A0 : Set Event4 := φ ⁻¹' Bstd
  have hA0_m : MeasurableSet A0 := hBstd_m.preimage φ.measurable
  have hgeom : ∀ y ∈ A0,
      y ∈ openInterval (-1 - T, dvec) (-1, 0) ∧
      τ_eq - h < -1 - y.1 ∧ -1 - y.1 < τ_eq - h / 2 ∧
      3 * τ_eq / 4 ≤ ‖y.2‖ ∧ -1 - y.1 - ‖y.2‖ ≤ η := fun y hy => by
    rcases hy with ⟨ht, hwp, hu_lo, hu_hi⟩
    have hφ1 : (φ y).1 = y.1 := rfl
    have hφ2 : (φ y).2 = space3SplitEquiv (L.symm y.2) := rfl
    rw [hφ1] at ht hu_lo hu_hi
    rw [hφ2] at hwp hu_lo hu_hi
    exact lower_cap_geom_local hT hD rfl rfl hh hη_pos hh_τ hρp_le hρp_nz hη_τ hη_r
      space3SplitEquiv_symm_norm_sq space3SplitEquiv_symm_inner_single0 hL_dvec ht hwp hu_lo hu_hi
  have hA0_sub : A0 ⊆ openInterval (-1 - T, dvec) (-1, 0) := fun y hy => (hgeom y hy).1
  have hvol_Bstd : ((volume : Measure ℝ).prod
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin 2))))).real Bstd =
      (h / 2) * (Real.pi * ρ_p ^ 2) * (η / 2) :=
    volume_lower_cap_bstd_local (T := T) hh hρp hη_pos
      (by
        have hτT : τ_eq ≤ T := by dsimp only [τ_eq]; linarith
        linarith [hη_τ])
      (fun t wp => Real.sqrt ((-1 - t) ^ 2 - ‖wp‖ ^ 2))
      (by fun_prop)
      (fun t ht wp => ⟨Real.sqrt_nonneg _, by
        have hτ_le : -1 - t ≤ T := by dsimp only [τ_eq] at ht; linarith [ht.1, hh]
        have hτ_nn : 0 ≤ -1 - t := by linarith [ht.2, hh_τ]
        rw [Real.sqrt_le_left hT.le]; nlinarith [sq_nonneg ‖wp‖]⟩)
  have hvol_A0 : 6 * c₀ ≤ Real.sqrt a * (deSitter4Measure 1).real A0 := by
    rw [← div_le_iff₀' (Real.sqrt_pos.mpr ha_pos)]
    have hvol_eq : volume.real A0 = (h / 2) * (Real.pi * ρ_p ^ 2) * (η / 2) := by
      rw [Measure.real, ← hφ_mp.measure_preimage hBstd_m.nullMeasurableSet] at hvol_Bstd
      exact hvol_Bstd
    have hdens_ge : ∀ y ∈ A0, ENNReal.ofReal ((1 + τ_eq) ^ 4)⁻¹ ≤
        ENNReal.ofReal ((1 * y.1) ^ 4)⁻¹ := fun y hy => by
      have hτ_hi : -1 - y.1 < τ_eq - h / 2 := (hgeom y hy).2.2.1
      have h1 : 0 < -y.1 := by linarith [(hgeom y hy).2.1, hh_τ]
      have h2 : -y.1 ≤ 1 + τ_eq := by linarith
      have hpow : (1 * y.1) ^ 4 ≤ (1 + τ_eq) ^ 4 := by
        rw [show (1 * y.1) ^ 4 = (-y.1) ^ 4 by ring]
        exact pow_le_pow_left₀ h1.le h2 4
      exact ENNReal.ofReal_le_ofReal
        (inv_anti₀ (by rw [show (1 * y.1) ^ 4 = (-y.1) ^ 4 by ring]; positivity) hpow)
    have hle_enn : ENNReal.ofReal ((1 + τ_eq) ^ 4)⁻¹ * volume A0 ≤ deSitter4Measure 1 A0 := by
      rw [deSitter4Measure, withDensity_apply _ hA0_m, ← setLIntegral_const]
      exact setLIntegral_mono' hA0_m hdens_ge
    have hfin_A0 : deSitter4Measure 1 A0 ≠ ⊤ := by
      have : IsFiniteMeasure ((deSitter4Measure 1).restrict (openInterval (-1 - T, dvec) (-1, 0))) :=
        isFiniteMeasure_deSitter4Measure_openInterval one_pos (by norm_num)
      exact ne_top_of_le_ne_top (by
        have := measure_ne_top ((deSitter4Measure 1).restrict (openInterval (-1 - T, dvec) (-1, 0)))
          Set.univ
        rwa [Measure.restrict_apply_univ] at this) (measure_mono hA0_sub)
    have hle_real := ENNReal.toReal_mono hfin_A0 hle_enn
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr (by positivity))] at hle_real
    change ((1 + τ_eq) ^ 4)⁻¹ * volume.real A0 ≤ (deSitter4Measure 1).real A0 at hle_real
    refine le_trans (le_of_eq ?_) hle_real
    rw [hvol_eq]; dsimp only [c₀, η]
    have hsa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
    field_simp [hsa]; ring
  refine ⟨A0, hA0_m, hA0_sub, hvol_A0, fun y hy => ?_⟩
  obtain ⟨hyD, hτ_lo, hτ_hi, hr_lo, hgap_le⟩ := hgeom y hy
  have hV_le : a * deSitter4DiamondVolume 1 y (-1, 0) ≤ 1 / 30 := by
    have h1 := ds4_vol_unit_upper_bound_local hyD.2
    have h2 : (-1 - y.1 - ‖y.2‖) ^ 2 ≤ η ^ 2 := by
      have hnn : 0 ≤ -1 - y.1 - ‖y.2‖ := by
        have h' : ‖(0 : Space3) - y.2‖ < (-1 : ℝ) - y.1 := hyD.2
        rw [zero_sub, norm_neg] at h'; linarith
      exact pow_le_pow_left₀ hnn hgap_le 2
    have h3 : a * deSitter4DiamondVolume 1 y (-1, 0) ≤ a * (Real.pi / 6 * η ^ 2) :=
      mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) ha_pos.le
    have h4 : a * (Real.pi / 6 * η ^ 2) = Real.pi / 150 := by
      dsimp only [η]; rw [div_pow, mul_pow, Real.sq_sqrt ha_pos.le]; field_simp [ha_pos.ne']; ring
    linarith [Real.pi_lt_four]
  have hlk : (3 / 5 : ℝ) ≤ layerKernel (a * deSitter4DiamondVolume 1 y (-1, 0)) :=
    layerKernel_ge_threeFifths_local hV_le
  have hτ_def : τ_eq = (T + ‖dvec‖) / 2 := rfl
  have hP' := integral_past_feedback_unit_le hT ha_pos hh hyD
    (by rw [← hτ_def]; exact hτ_lo) (by rw [← hτ_def]; linarith) (by rw [← hτ_def]; exact hr_lo)
  set b : ℝ := a * (Real.pi / (48 * (1 + T) ^ 4))
  have h1T_pos : 0 < 1 + T := by linarith
  have hb_pos : 0 < b := by dsimp only [b]; positivity
  have hP : |a * ∫ z in openInterval (-1 - T, dvec) y,
      ((-10 + 25 * (a * deSitter4DiamondVolume 1 z (-1, 0)) -
        12 * (a * deSitter4DiamondVolume 1 z (-1, 0)) ^ 2 +
        (4 / 3 : ℝ) * (a * deSitter4DiamondVolume 1 z (-1, 0)) ^ 3) *
        Real.exp (-(a * deSitter4DiamondVolume 1 z (-1, 0))))
      ∂deSitter4Measure 1| ≤
      (1280 * (1 + T) ^ 4 / τ_eq ^ 2) *
        (h ^ 2 / 2 + h * Real.sqrt Real.pi / (Real.sqrt (2 * b) * τ_eq) +
          1 / (2 * b * τ_eq ^ 2)) := by
    have hsb_pos : 0 < Real.sqrt (2 * b) := Real.sqrt_pos.mpr (by positivity)
    rw [← hτ_def] at hP'
    change _ * Real.sqrt (2 * b) ≤ (1280 * (1 + T) ^ 4 / τ_eq ^ 2) *
      (h ^ 2 * Real.sqrt (2 * b) / 2 + h * Real.sqrt Real.pi / τ_eq +
        Real.sqrt (2 * b) / (2 * b * τ_eq ^ 2)) at hP'
    refine le_of_mul_le_mul_right (hP'.trans (le_of_eq ?_)) hsb_pos
    have hsb : Real.sqrt (2 * b) ≠ 0 := hsb_pos.ne'
    field_simp [hτ.ne', hb_pos.ne', hsb]
  have h2b_ge : a / (8 * (1 + T) ^ 4) ≤ 2 * b := by
    dsimp only [b]
    have hpi3 : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
    have hnum : 2 * (a * (3 / (48 * (1 + T) ^ 4))) ≤ 2 * (a * (Real.pi / (48 * (1 + T) ^ 4))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hpi3 (by positivity)) ha_pos.le) (by norm_num)
    refine le_trans (le_of_eq ?_) hnum; field_simp [h1T_pos.ne']; ring
  have hterm1 : K_bar * (h ^ 2 / 2) ≤ 1 / 6 := by
    have h1 : h ^ 2 ≤ 1 / (3 * K_bar) := by
      have := pow_le_pow_left₀ hh.le hh_K 2
      rwa [div_pow, one_pow, Real.sq_sqrt (by positivity)] at this
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ K_bar / 2)
    have h3 : K_bar / 2 * (1 / (3 * K_bar)) = 1 / 6 := by field_simp [hK.ne']; ring
    linarith
  have hterm2 : K_bar * (h * Real.sqrt Real.pi / (Real.sqrt (2 * b) * τ_eq)) ≤ 1 / 12 := by
    have ha1 : 8 * (1 + T) ^ 4 * (24 * K_bar * h / τ_eq) ^ 2 ≤ a :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ha)
    have h2b1 : (24 * K_bar * h / τ_eq) ^ 2 ≤ 2 * b := by
      have hdiv := div_le_div_of_nonneg_right ha1 (by positivity : 0 ≤ 8 * (1 + T) ^ 4)
      have hrew : 8 * (1 + T) ^ 4 * (24 * K_bar * h / τ_eq) ^ 2 / (8 * (1 + T) ^ 4) =
          (24 * K_bar * h / τ_eq) ^ 2 := by field_simp [show (1 : ℝ) + T ≠ 0 by linarith]
      rw [hrew] at hdiv; exact hdiv.trans h2b_ge
    have hsq := Real.sqrt_le_sqrt h2b1
    rw [Real.sqrt_sq (by positivity)] at hsq
    have hspi : Real.sqrt Real.pi ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_lt_four]
    have hstep1 : K_bar * (h * Real.sqrt Real.pi / (Real.sqrt (2 * b) * τ_eq)) ≤
        K_bar * (h * 2 / (Real.sqrt (2 * b) * τ_eq)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hspi hh.le) (by positivity)) hK.le
    refine hstep1.trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ τ_eq / 12)
    have hrew : 24 * K_bar * h / τ_eq * (τ_eq / 12) = K_bar * (h * 2) := by
      field_simp [hτ.ne']; ring
    linarith
  have hterm3 : K_bar * (1 / (2 * b * τ_eq ^ 2)) ≤ 1 / 12 := by
    have ha2 : 8 * (1 + T) ^ 4 * (12 * K_bar / τ_eq ^ 2) ≤ a :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ha))
    have h2b2 : 12 * K_bar / τ_eq ^ 2 ≤ 2 * b := by
      have hdiv := div_le_div_of_nonneg_right ha2 (by positivity : 0 ≤ 8 * (1 + T) ^ 4)
      have hrew : 8 * (1 + T) ^ 4 * (12 * K_bar / τ_eq ^ 2) / (8 * (1 + T) ^ 4) =
          12 * K_bar / τ_eq ^ 2 := by field_simp [show (1 : ℝ) + T ≠ 0 by linarith]
      rw [hrew] at hdiv; exact hdiv.trans h2b_ge
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right h2b2 (by positivity : 0 ≤ τ_eq ^ 2 / 12)
    have hrew : 12 * K_bar / τ_eq ^ 2 * (τ_eq ^ 2 / 12) = K_bar := by
      field_simp [hτ.ne']
    linarith
  have hP_le : |a * ∫ z in openInterval (-1 - T, dvec) y,
      layerKernelDerivL (a * deSitter4DiamondVolume 1 z (-1, 0)) ∂deSitter4Measure 1| ≤ 1 / 3 := by
    have hK_eq : 1280 * (1 + T) ^ 4 / τ_eq ^ 2 = K_bar := rfl
    rw [hK_eq] at hP
    have hdist : K_bar * (h ^ 2 / 2 + h * Real.sqrt Real.pi / (Real.sqrt (2 * b) * τ_eq) +
        1 / (2 * b * τ_eq ^ 2)) =
        K_bar * (h ^ 2 / 2) + K_bar * (h * Real.sqrt Real.pi / (Real.sqrt (2 * b) * τ_eq)) +
        K_bar * (1 / (2 * b * τ_eq ^ 2)) := by ring
    dsimp only [layerKernelDerivL]; linarith
  have hneg := (abs_le.mp hP_le).1
  dsimp only [layerKernelDerivL] at hneg; linarith

private theorem deSitter4Measure_setIntegral_scaleTranslate_local {H lam : ℝ}
    (hH : 0 < H) (hlam : 0 < lam) (x2 : Space3) {S0 : Set Event4} (hS0 : MeasurableSet S0)
    (hS0_ne0 : ∀ z ∈ S0, z.1 ≠ 0) (F : Event4 → ℝ) :
    let st : Event4 → Event4 := fun z => (lam * z.1, x2 + lam • z.2)
    (∫ w in st '' S0, F w ∂deSitter4Measure H) =
      (H ^ 4)⁻¹ * ∫ z in S0, F (st z) ∂deSitter4Measure 1 := by
  dsimp only
  let st : Event4 → Event4 := fun z => (lam * z.1, x2 + lam • z.2)
  let stInv : Event4 → Event4 := fun w => (lam⁻¹ * w.1, lam⁻¹ • (w.2 - x2))
  let stEquiv : Event4 ≃ᵐ Event4 :=
    { toFun := st
      invFun := stInv
      left_inv := fun z => Prod.ext (inv_mul_cancel_left₀ hlam.ne' z.1) (by
        change lam⁻¹ • (x2 + lam • z.2 - x2) = z.2
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul])
      right_inv := fun w => Prod.ext (mul_inv_cancel_left₀ hlam.ne' w.1) (by
        change x2 + lam • (lam⁻¹ • (w.2 - x2)) = w.2
        rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul, add_sub_cancel])
      measurable_toFun := by change Measurable st; unfold st; fun_prop
      measurable_invFun := by change Measurable stInv; unfold stInv; fun_prop }
  have hS1 : MeasurableSet (st '' S0) := stEquiv.measurableSet_image.mpr hS0
  have hst_inj : Function.Injective st := stEquiv.injective
  have hst_deriv : ∀ z : Event4,
      HasFDerivAt st (lam • ContinuousLinearMap.id ℝ Event4) z := fun z => by
    have hfun : st = fun w : Event4 => (0, x2) + lam • w := by funext w; ext <;> simp [st]
    rw [hfun]; exact ((hasFDerivAt_id z).const_smul lam).const_add (0, x2)
  have hst_det : LinearMap.det (lam • ContinuousLinearMap.id ℝ Event4).toLinearMap = lam ^ 4 := by
    change LinearMap.det (lam • (LinearMap.id : Event4 →ₗ[ℝ] Event4)) = lam ^ 4
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
    have hdim : Module.finrank ℝ Event4 = 4 := by
      rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
    rw [hdim]
  rw [deSitter4Measure, deSitter4Measure, restrict_withDensity hS1, restrict_withDensity hS0,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have := volume_event_isAddHaar
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hS0
    (fun z _ => (hst_deriv z).hasFDerivWithinAt) hst_inj.injOn, ← integral_const_mul]
  refine setIntegral_congr_fun hS0 fun z hz => ?_
  have hz1 : z.1 ≠ 0 := hS0_ne0 z hz
  rw [ContinuousLinearMap.det, hst_det, abs_of_pos (pow_pos hlam 4),
    ENNReal.toReal_ofReal (inv_nonneg.mpr (by positivity)),
    ENNReal.toReal_ofReal (inv_nonneg.mpr (by positivity)),
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  dsimp only [st]
  have hfac : lam ^ 4 * ((H * (lam * z.1)) ^ 4)⁻¹ = (H ^ 4)⁻¹ * ((1 * z.1) ^ 4)⁻¹ := by
    field_simp [hH.ne', hlam.ne', hz1]
  calc
    lam ^ 4 * (((H * (lam * z.1)) ^ 4)⁻¹ * F (lam * z.1, x2 + lam • z.2))
        = (lam ^ 4 * ((H * (lam * z.1)) ^ 4)⁻¹) * F (lam * z.1, x2 + lam • z.2) := by ring
    _ = (H ^ 4)⁻¹ * (((1 * z.1) ^ 4)⁻¹ * F (lam * z.1, x2 + lam • z.2)) := by rw [hfac]; ring

private theorem exists_variance_const_one_lower_bound_local
    {p x : Event4} (hx : x.1 < 0) (hpx : p ∈ chronologicalPast x) :
    ∃ c₀ a₀ : ℝ, 0 < c₀ ∧ 0 < a₀ ∧
      ((x.1 - p.1) / (-x.1) = 1 → (-x.1)⁻¹ • (p.2 - x.2) = 0 →
        (1 / 10 ^ 6 : ℝ) < c₀ ∧ a₀ ≤ (10 ^ 12 : ℝ)) ∧
      ∀ {H : ℝ} (hH : 0 < H) (ρ : ℝ≥0) {ε : ℝ},
        ε ≤ 1 → a₀ * H ^ 4 ≤ ε * (ρ : ℝ) →
          letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
            isFiniteMeasure_deSitter4Measure_openInterval hH hx
          letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
            neZero_deSitter4Measure_openInterval hH hx hpx
          c₀ / H ^ 2 * ((ρ : ℝ) * ε ^ 2 * Real.sqrt (ε * (ρ : ℝ))) ≤
            Var[smearedSprinkledOperator4 (ρ : ℝ) ε (fun _ => (1 : ℝ)) x;
              finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))] := by
  let layerKernelDerivL : ℝ → ℝ := fun ξ =>
    (-10 + 25 * ξ - 12 * ξ ^ 2 + (4 / 3 : ℝ) * ξ ^ 3) * Real.exp (-ξ)
  set lam : ℝ := -x.1
  have hlam : 0 < lam := neg_pos.mpr hx
  set T : ℝ := (x.1 - p.1) / lam
  set dvec : Space3 := lam⁻¹ • (p.2 - x.2)
  have hT : 0 < T := by
    have h1 : ‖x.2 - p.2‖ < x.1 - p.1 := hpx
    exact div_pos (by linarith [norm_nonneg (x.2 - p.2)]) hlam
  have hD : ‖dvec‖ < T := by
    dsimp only [dvec, T]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le), norm_sub_rev, inv_mul_eq_div]
    exact div_lt_div_of_pos_right hpx hlam
  obtain ⟨c₀, a₀, hC0_pos, hA0_pos, hwit, hcap⟩ := exists_unit_lower_cap_local hT hD
  refine ⟨c₀, a₀, hC0_pos, hA0_pos, hwit, fun {H} hH ρ {ε} hε1 hscale => ?_⟩
  let : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
    isFiniteMeasure_deSitter4Measure_openInterval hH hx
  let : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
    neZero_deSitter4Measure_openInterval hH hx hpx
  set a : ℝ := ε * (ρ : ℝ) / H ^ 4
  have ha_ge : a₀ ≤ a := by
    dsimp only [a]; exact (le_div_iff₀ (by positivity)).mpr hscale
  have ha_pos : 0 < a := lt_of_lt_of_le hA0_pos ha_ge
  have hερ_pos : 0 < ε * (ρ : ℝ) := by
    have : 0 < a₀ * H ^ 4 := by positivity
    linarith
  have hρ_pos : 0 < (ρ : ℝ) := by
    by_contra hle; have h0 : (ρ : ℝ) = 0 := le_antisymm (not_lt.mp hle) ρ.coe_nonneg
    rw [h0, mul_zero] at hερ_pos; exact lt_irrefl 0 hερ_pos
  have hε_pos : 0 < ε := by nlinarith
  obtain ⟨A0, hA0_m, hA0_sub, hA0_vol', hA0_pt⟩ := hcap ha_ge
  have hA0_vol : 6 * c₀ / Real.sqrt a ≤ (deSitter4Measure 1).real A0 :=
    (div_le_iff₀' (Real.sqrt_pos.mpr ha_pos)).mpr hA0_vol'
  let st : Event4 → Event4 := fun z => (lam * z.1, x.2 + lam • z.2)
  let stInv : Event4 → Event4 := fun w => (lam⁻¹ * w.1, lam⁻¹ • (w.2 - x.2))
  let stEquiv : Event4 ≃ᵐ Event4 :=
    { toFun := st
      invFun := stInv
      left_inv := fun z => Prod.ext (inv_mul_cancel_left₀ hlam.ne' z.1) (by
        change lam⁻¹ • (x.2 + lam • z.2 - x.2) = z.2
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul])
      right_inv := fun w => Prod.ext (mul_inv_cancel_left₀ hlam.ne' w.1) (by
        change x.2 + lam • (lam⁻¹ • (w.2 - x.2)) = w.2
        rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul, add_sub_cancel])
      measurable_toFun := by change Measurable st; unfold st; fun_prop
      measurable_invFun := by change Measurable stInv; unfold stInv; fun_prop }
  have hst_p : st (-1 - T, dvec) = p := by
    refine Prod.ext (by dsimp only [st, T, lam]; field_simp [hx.ne]; ring) ?_
    change x.2 + lam • (lam⁻¹ • (p.2 - x.2)) = p.2
    rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul, add_sub_cancel]
  have hst_mem_p : ∀ z0 y0 : Event4,
      st z0 ∈ openInterval p (st y0) ↔ z0 ∈ openInterval (-1 - T, dvec) y0 := fun z0 y0 => by
    have h1 : ‖(st z0).2 - p.2‖ < (st z0).1 - p.1 ↔ ‖z0.2 - dvec‖ < z0.1 - (-1 - T) := by
      rw [← hst_p]; dsimp only [st]
      have hs : x.2 + lam • z0.2 - (x.2 + lam • dvec) = lam • (z0.2 - dvec) := by
        rw [smul_sub]; abel
      rw [hs, norm_smul, Real.norm_of_nonneg hlam.le, ← mul_sub, mul_lt_mul_iff_right₀ hlam]
    have h2 : ‖(st y0).2 - (st z0).2‖ < (st y0).1 - (st z0).1 ↔ ‖y0.2 - z0.2‖ < y0.1 - z0.1 := by
      dsimp only [st]
      have hs : x.2 + lam • y0.2 - (x.2 + lam • z0.2) = lam • (y0.2 - z0.2) := by
        rw [smul_sub]; abel
      rw [hs, norm_smul, Real.norm_of_nonneg hlam.le, ← mul_sub, mul_lt_mul_iff_right₀ hlam]
    exact and_congr h1 h2
  have hst_x : st (-1, 0) = x := by
    refine Prod.ext (by dsimp only [st, lam]; ring) ?_
    change x.2 + lam • (0 : Space3) = x.2; simp
  have hst_mem_D : ∀ z0 : Event4, st z0 ∈ openInterval p x ↔ z0 ∈ openInterval (-1 - T, dvec) (-1, 0) :=
    fun z0 => by rw [← hst_x]; exact hst_mem_p z0 (-1, 0)
  have hvol_scale : ∀ z : Event4,
      deSitter4DiamondVolume H (st z) x = (H ^ 4)⁻¹ * deSitter4DiamondVolume 1 z (-1, 0) := by
    intro z; unfold deSitter4DiamondVolume
    have hx1 : x.1 = lam * (-1 : ℝ) := by dsimp only [lam]; ring
    have hsub2 : x.2 - (st z).2 = lam • ((0 : Space3) - z.2) := by
      dsimp only [st]; rw [sub_add_eq_sub_sub, sub_self, zero_sub, zero_sub, smul_neg]
    have hsig : ((x.1 - (st z).1) ^ 2 - ‖x.2 - (st z).2‖ ^ 2) / (4 * (st z).1 * x.1) =
        (((-1 : ℝ) - z.1) ^ 2 - ‖(0 : Space3) - z.2‖ ^ 2) / (4 * z.1 * (-1 : ℝ)) := by
      rw [hsub2, norm_smul, Real.norm_of_nonneg hlam.le, mul_pow]
      dsimp only [st]; rw [hx1, ← mul_sub, mul_pow]
      by_cases hz1 : z.1 = 0
      · simp [hz1]
      · field_simp [hlam.ne', hz1]
    rw [hsig]; simp only [one_pow, mul_one]; field_simp [hH.ne']
  let A : Set Event4 := st '' A0
  have hA_m : MeasurableSet A := stEquiv.measurableSet_image.mpr hA0_m
  have hA_sub : A ⊆ openInterval p x := by
    rintro w ⟨y, hy, rfl⟩
    exact (hst_mem_D y).mpr (hA0_sub hy)
  have hA_vol : (6 * c₀ / (H ^ 2 * Real.sqrt (ε * (ρ : ℝ)))) ≤
      (deSitter4Measure H).real A := by
    have hA0_ne0 : ∀ z ∈ A0, z.1 ≠ 0 := fun z hz => by
      have h2 : ‖(0 : Space3) - z.2‖ < (-1 : ℝ) - z.1 := (hA0_sub hz).2
      linarith [norm_nonneg ((0 : Space3) - z.2)]
    have hch := deSitter4Measure_setIntegral_scaleTranslate_local hH hlam x.2 hA0_m hA0_ne0
      (fun _ => (1 : ℝ))
    dsimp only at hch
    rw [setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hch
    have hreal : (deSitter4Measure H).real A = (H ^ 4)⁻¹ * (deSitter4Measure 1).real A0 := hch
    rw [hreal]
    have hmul := mul_le_mul_of_nonneg_left hA0_vol (by positivity : 0 ≤ (H ^ 4)⁻¹)
    refine le_trans (le_of_eq ?_) hmul
    dsimp only [a]
    rw [Real.sqrt_div hερ_pos.le, show H ^ 4 = (H ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg H)]
    have hsa : Real.sqrt (ε * (ρ : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hερ_pos).ne'
    field_simp [hH.ne', hsa]
  have hA_vol_pos : 0 < (deSitter4Measure H).real A :=
    lt_of_lt_of_le (by positivity) hA_vol
  let D : Set Event4 := openInterval p x
  let μD : Measure Event4 := (deSitter4Measure H).restrict D
  let law := finiteVolumeLaw ρ μD
  let W : ℕ × (ℕ → Event4) → ℝ := fun s =>
    ∑ i ∈ Finset.range s.1,
      D.indicator (fun _ => (1 : ℝ)) (s.2 i) *
        bd4SmearWeight ε (natCountIn4 (openInterval (s.2 i) x) s)
  have hW_mem : MemLp W 2 law :=
    memLp_wSum4 _ _ x (bd4SmearWeight ε) 16 (abs_bd4SmearWeight_le hε_pos.le hε1)
      (measurable_const.indicator (isOpen_openInterval p x).measurableSet) 1
      (fun y => by by_cases hy : y ∈ D <;> simp [hy])
  have hlaw_smul : Var[smearedSprinkledOperator4 (ρ : ℝ) ε (fun _ => (1 : ℝ)) x; law] =
      (8 / 3 * (ρ : ℝ) * ε ^ 3) * Var[W; law] := by
    have hrew : smearedSprinkledOperator4 (ρ : ℝ) ε (fun _ => (1 : ℝ)) x =
        fun s => (-(4 / Real.sqrt 6) * Real.sqrt (ε * (ρ : ℝ)) * (1 : ℝ)) +
          ((4 / Real.sqrt 6) * Real.sqrt (ε * (ρ : ℝ)) * ε) *
            smearedTipSum4 ε (fun _ => (1 : ℝ)) x s := by
      funext s; unfold smearedSprinkledOperator4; ring
    have hae_sum := smearedTipSum4_ae_eq_wSum4 hH hx hpx ρ ε (fun _ => (1 : ℝ))
    have hmem_tip : MemLp (smearedTipSum4 ε (fun _ => (1 : ℝ)) x) 2 law :=
      hW_mem.ae_eq hae_sum.symm
    rw [hrew, variance_const_add (hmem_tip.const_mul _).aestronglyMeasurable,
      variance_const_mul, variance_congr hae_sum]
    congr 1
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6),
      Real.sq_sqrt hερ_pos.le]
    ring
  rw [hlaw_smul]
  have hY_mem : MemLp (countIn A) 2 law := memLp_countIn_local _ _ A hA_m
  have hVY : Var[countIn A; law] = (ρ : ℝ) * (deSitter4Measure H).real A := by
    dsimp only [law, finiteVolumeLaw]
    rw [variance_countIn_eq_local _ _ A hA_m]
    have hm0 : μD Set.univ ≠ 0 := Measure.measure_univ_ne_zero.mpr (NeZero.ne μD)
    have hmtop : μD Set.univ ≠ ⊤ := measure_ne_top μD Set.univ
    rw [NNReal.coe_mul, measureReal_ennreal_smul_apply, mul_assoc]
    have hinv : ((μD Set.univ).toNNReal : ℝ) * ((μD Set.univ)⁻¹).toReal = 1 := by
      rw [ENNReal.toReal_inv, show ((μD Set.univ).toNNReal : ℝ) = (μD Set.univ).toReal from rfl,
        mul_inv_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨hm0, hmtop⟩)]
    rw [← mul_assoc ((μD Set.univ).toNNReal : ℝ), hinv, one_mul, Measure.real,
      Measure.restrict_eq_self _ hA_sub]
    rfl
  have hVY_pos : 0 < Var[countIn A; law] := by rw [hVY]; positivity
  have hcov := cov_wSum4_countIn_ds4_eq hH hx hpx ρ hε_pos.le hε1 hA_m hA_sub
  dsimp only at hcov
  have hcov_ge : (1 / 4 : ℝ) * ((ρ : ℝ) * (deSitter4Measure H).real A) ≤
      ∫ s, (W s - ∫ s', W s' ∂law) * (countIn A s - ∫ s', countIn A s' ∂law) ∂law := by
    dsimp only [W]; rw [hcov]
    have hpt_ge : ∀ w ∈ A, (1 / 4 : ℝ) ≤
        layerKernel (ε * ((ρ : ℝ) * deSitter4DiamondVolume H w x)) +
          ε * (ρ : ℝ) * ∫ z in openInterval p w,
            layerKernelDerivL (ε * ((ρ : ℝ) * deSitter4DiamondVolume H z x))
            ∂deSitter4Measure H := by
      rintro w ⟨y, hy, rfl⟩
      have harg : ∀ z0 : Event4,
          ε * ((ρ : ℝ) * deSitter4DiamondVolume H (st z0) x) =
            a * deSitter4DiamondVolume 1 z0 (-1, 0) := fun z0 => by
        rw [hvol_scale z0]; dsimp only [a]; ring
      have hint_scale : (∫ z in openInterval p (st y),
            layerKernelDerivL (ε * ((ρ : ℝ) * deSitter4DiamondVolume H z x))
            ∂deSitter4Measure H) =
          (H ^ 4)⁻¹ * ∫ z0 in openInterval (-1 - T, dvec) y,
            layerKernelDerivL (a * deSitter4DiamondVolume 1 z0 (-1, 0)) ∂deSitter4Measure 1 := by
        have himg : st '' openInterval (-1 - T, dvec) y = openInterval p (st y) := by
          ext w; constructor
          · rintro ⟨z0, hz0, rfl⟩; exact (hst_mem_p z0 y).mpr hz0
          · intro hw; refine ⟨stInv w, (hst_mem_p (stInv w) y).mp ?_, stEquiv.right_inv w⟩
            rw [show st (stInv w) = w from stEquiv.right_inv w]; exact hw
        have hne0 : ∀ z0 ∈ openInterval (-1 - T, dvec) y, z0.1 ≠ 0 := fun z0 hz0 => by
          have hz_past : z0 ∈ chronologicalPast (-1, 0) :=
            chronologicalPast_trans_local hz0.2 (hA0_sub hy).2
          have h2 : ‖(0 : Space3) - z0.2‖ < (-1 : ℝ) - z0.1 := hz_past
          linarith [norm_nonneg ((0 : Space3) - z0.2)]
        rw [← himg, deSitter4Measure_setIntegral_scaleTranslate_local hH hlam x.2
          (isOpen_openInterval _ _).measurableSet hne0]
        congr 1
        exact setIntegral_congr_fun (isOpen_openInterval _ _).measurableSet fun z0 _ => by
          rw [harg z0]
      rw [harg y, hint_scale, ← mul_assoc, show ε * (ρ : ℝ) * (H ^ 4)⁻¹ = a by dsimp only [a]; ring]
      exact hA0_pt y hy
    have hV_meas : Measurable fun w : Event4 => deSitter4DiamondVolume H w x := by
      unfold deSitter4DiamondVolume; fun_prop
    have hfin_A : IsFiniteMeasure ((deSitter4Measure H).restrict A) :=
      isFiniteMeasure_of_le _ (Measure.restrict_mono hA_sub le_rfl)
    have h_int_rhs : IntegrableOn (fun w =>
        layerKernel (ε * ((ρ : ℝ) * deSitter4DiamondVolume H w x)) +
          ε * (ρ : ℝ) * ∫ z in openInterval p w,
            layerKernelDerivL (ε * ((ρ : ℝ) * deSitter4DiamondVolume H z x))
            ∂deSitter4Measure H) A (deSitter4Measure H) := by
      have h1 : IntegrableOn (fun w =>
          layerKernel (ε * ((ρ : ℝ) * deSitter4DiamondVolume H w x))) A (deSitter4Measure H) := by
        refine Integrable.of_bound (continuous_cubicKernel.measurable.comp
          (measurable_const.mul (measurable_const.mul hV_meas))).aestronglyMeasurable 16 ?_
        filter_upwards [ae_restrict_mem hA_m] with w hw
        have hV0 : 0 ≤ deSitter4DiamondVolume H w x := by
          rw [← deSitter4Measure_openInterval_eq hH hx (hA_sub hw).2]; exact ENNReal.toReal_nonneg
        have hlam_eq : (ε * ((ρ : ℝ) * deSitter4DiamondVolume H w x)) =
            ε * ((Real.toNNReal ((ρ : ℝ) * deSitter4DiamondVolume H w x) : ℝ≥0) : ℝ) := by
          rw [Real.coe_toNNReal _ (mul_nonneg hρ_pos.le hV0)]
        rw [Real.norm_eq_abs, hlam_eq, ← integral_poisson_bd4SmearWeight _ hε_pos.le hε1,
          ← Real.norm_eq_abs]
        exact (norm_integral_le_of_norm_le_const (C := (16 : ℝ)) (Filter.Eventually.of_forall fun n =>
          by rw [Real.norm_eq_abs]; exact abs_bd4SmearWeight_le hε_pos.le hε1 n)).trans
          (by rw [probReal_univ, mul_one])
      have h2 : IntegrableOn (fun w =>
          ε * (ρ : ℝ) * ∫ z in openInterval p w,
            layerKernelDerivL (ε * ((ρ : ℝ) * deSitter4DiamondVolume H z x))
            ∂deSitter4Measure H) A (deSitter4Measure H) := by
        let S_pw : Set (Event4 × Event4) := {q | q.2 ∈ openInterval p q.1}
        have hSpw_o : IsOpen S_pw :=
          (isOpen_lt (by fun_prop : Continuous fun q : Event4 × Event4 => ‖q.2.2 - p.2‖)
            (by fun_prop : Continuous fun q : Event4 × Event4 => q.2.1 - p.1)).inter
          (isOpen_lt (by fun_prop : Continuous fun q : Event4 × Event4 => ‖q.1.2 - q.2.2‖)
            (by fun_prop : Continuous fun q : Event4 × Event4 => q.1.1 - q.2.1))
        have hc : Continuous layerKernelDerivL := by dsimp only [layerKernelDerivL]; fun_prop
        have hsm : StronglyMeasurable fun w : Event4 =>
            ∫ z, S_pw.indicator (fun q : Event4 × Event4 =>
              layerKernelDerivL (ε * ((ρ : ℝ) * deSitter4DiamondVolume H q.2 x))) (w, z) ∂μD :=
          ((hc.measurable.comp (measurable_const.mul (measurable_const.mul
            (hV_meas.comp measurable_snd)))).indicator hSpw_o.measurableSet).stronglyMeasurable.integral_prod_right'
        have hcongr_w : ∀ w ∈ A,
            (∫ z in openInterval p w,
              layerKernelDerivL (ε * ((ρ : ℝ) * deSitter4DiamondVolume H z x))
              ∂deSitter4Measure H) =
            ∫ z, S_pw.indicator (fun q : Event4 × Event4 =>
              layerKernelDerivL (ε * ((ρ : ℝ) * deSitter4DiamondVolume H q.2 x))) (w, z) ∂μD := by
          intro w hw
          have hsub_pw : openInterval p w ⊆ D := fun z hz =>
            ⟨hz.1, chronologicalPast_trans_local hz.2 (hA_sub hw).2⟩
          have hfun : (fun z => S_pw.indicator (fun q : Event4 × Event4 =>
              layerKernelDerivL (ε * ((ρ : ℝ) * deSitter4DiamondVolume H q.2 x))) (w, z)) =
              (openInterval p w).indicator (fun z =>
                layerKernelDerivL (ε * ((ρ : ℝ) * deSitter4DiamondVolume H z x))) := by
            funext z; by_cases hz : z ∈ openInterval p w
            · rw [Set.indicator_of_mem (show (w, z) ∈ S_pw from hz), Set.indicator_of_mem hz]
            · rw [Set.indicator_of_notMem (show (w, z) ∉ S_pw from hz), Set.indicator_of_notMem hz]
          change _ = ∫ z in D, _ ∂deSitter4Measure H
          rw [hfun, setIntegral_indicator (isOpen_openInterval p w).measurableSet,
            Set.inter_eq_right.mpr hsub_pw]
        have haesm : AEStronglyMeasurable (fun w =>
            ε * (ρ : ℝ) * ∫ z in openInterval p w,
              layerKernelDerivL (ε * ((ρ : ℝ) * deSitter4DiamondVolume H z x))
              ∂deSitter4Measure H) ((deSitter4Measure H).restrict A) :=
          (hsm.const_mul (ε * (ρ : ℝ))).aestronglyMeasurable.congr
            (by
              filter_upwards [ae_restrict_mem hA_m] with w hw
              exact congrArg (fun t => ε * (ρ : ℝ) * t) (hcongr_w w hw).symm)
        refine Integrable.of_bound haesm (ε * (ρ : ℝ) * (15 * μD.real Set.univ)) ?_
        filter_upwards [ae_restrict_mem hA_m] with w hw
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hερ_pos, ← Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ hερ_pos.le
        have hsub_pw : openInterval p w ⊆ D := fun z hz =>
          ⟨hz.1, chronologicalPast_trans_local hz.2 (hA_sub hw).2⟩
        have : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p w)) :=
          isFiniteMeasure_of_le _ (Measure.restrict_mono hsub_pw le_rfl)
        have hle_15 : ‖∫ z in openInterval p w,
            layerKernelDerivL (ε * ((ρ : ℝ) * deSitter4DiamondVolume H z x))
            ∂deSitter4Measure H‖ ≤
            15 * ((deSitter4Measure H).restrict (openInterval p w)).real Set.univ :=
          norm_integral_le_of_norm_le_const (by
            filter_upwards [ae_restrict_mem (isOpen_openInterval p w).measurableSet] with z hz
            have hV0 : 0 ≤ deSitter4DiamondVolume H z x := by
              rw [← deSitter4Measure_openInterval_eq hH hx (hsub_pw hz).2]; exact ENNReal.toReal_nonneg
            rw [Real.norm_eq_abs]
            have h1 := abs_layerKernelDerivL_le (by positivity : 0 ≤ ε * ((ρ : ℝ) * deSitter4DiamondVolume H z x))
            have h2 : Real.exp (-(ε * ((ρ : ℝ) * deSitter4DiamondVolume H z x) / 2)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
            dsimp only [layerKernelDerivL]; linarith)
        have hm_le : ((deSitter4Measure H).restrict (openInterval p w)).real Set.univ ≤
            μD.real Set.univ := by
          rw [Measure.real, Measure.real, Measure.restrict_apply_univ, Measure.restrict_apply_univ]
          exact ENNReal.toReal_mono (by
            have := measure_ne_top μD Set.univ; rwa [Measure.restrict_apply_univ] at this)
            (measure_mono hsub_pw)
        have := mul_le_mul_of_nonneg_left hm_le (by norm_num : (0 : ℝ) ≤ 15)
        linarith
      exact h1.add h2
    have hmono := setIntegral_mono_on (integrableOn_const (by
      have := measure_ne_top ((deSitter4Measure H).restrict A) Set.univ
      rwa [Measure.restrict_apply_univ] at this)) h_int_rhs hA_m hpt_ge
    rw [setIntegral_const, smul_eq_mul] at hmono
    have := mul_le_mul_of_nonneg_left hmono hρ_pos.le
    dsimp only [layerKernelDerivL] at this; linarith
  have hW_var_ge : (1 / 16 : ℝ) * ((ρ : ℝ) * (deSitter4Measure H).real A) ≤ Var[W; law] := by
    have hcs := variance_ge_sq_cov_div_var_local hW_mem hY_mem hVY_pos
    have hsq : ((1 / 4 : ℝ) * ((ρ : ℝ) * (deSitter4Measure H).real A)) ^ 2 ≤
        (∫ s, (W s - ∫ s', W s' ∂law) * (countIn A s - ∫ s', countIn A s' ∂law) ∂law) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hcov_ge 2
    have hdiv := (div_le_div_of_nonneg_right hsq hVY_pos.le).trans hcs
    refine le_trans (le_of_eq ?_) hdiv
    rw [hVY]; field_simp [hρ_pos.ne', hA_vol_pos.ne']; norm_num
  have hW_var_ge2 : (3 / 8 : ℝ) * c₀ * (ρ : ℝ) / (H ^ 2 * Real.sqrt (ε * (ρ : ℝ))) ≤
      Var[W; law] := by
    have h1 := mul_le_mul_of_nonneg_left hA_vol (by positivity : 0 ≤ (1 / 16 : ℝ) * (ρ : ℝ))
    refine (le_of_eq ?_).trans (h1.trans (by linarith : _ ≤ Var[W; law]))
    ring
  have hmul := mul_le_mul_of_nonneg_left hW_var_ge2 (by positivity : 0 ≤ 8 / 3 * (ρ : ℝ) * ε ^ 3)
  refine le_trans (le_of_eq ?_) hmul
  have hsa : Real.sqrt (ε * (ρ : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hερ_pos).ne'
  have hsq : Real.sqrt (ε * (ρ : ℝ)) ^ 2 = ε * (ρ : ℝ) := Real.sq_sqrt hερ_pos.le
  field_simp [hH.ne', hsa]
  rw [mul_comm (ρ : ℝ) ε, hsq]

theorem smearedSprinkledOperator4_const_one_lower_threshold
    {p x : Event4} (hx : x.1 < 0) (hpx : p ∈ chronologicalPast x) :
    ∃ c₀ a₀ : ℝ, 0 < c₀ ∧ 0 < a₀ ∧
      (∀ {H : ℝ} (hH : 0 < H) (ρ : ℝ≥0) {ε : ℝ},
        ε ≤ 1 → a₀ * H ^ 4 ≤ ε * (ρ : ℝ) →
          letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
            isFiniteMeasure_deSitter4Measure_openInterval hH hx
          letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
            neZero_deSitter4Measure_openInterval hH hx hpx
          c₀ / H ^ 2 * ((ρ : ℝ) * ε ^ 2 * Real.sqrt (ε * (ρ : ℝ))) ≤
            Var[smearedSprinkledOperator4 (ρ : ℝ) ε (fun _ => (1 : ℝ)) x;
              finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))]) ∧
      (∀ {H : ℝ} (hH : 0 < H) {α : ℝ}, 0 ≤ α → α < 3 / 5 →
        letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
          isFiniteMeasure_deSitter4Measure_openInterval hH hx
        letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
          neZero_deSitter4Measure_openInterval hH hx hpx
        Tendsto
          (fun ρ : ℝ≥0 =>
            Var[smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-α)) (fun _ => (1 : ℝ)) x;
              finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))])
          atTop atTop) ∧
      (∀ {H : ℝ} (hH : 0 < H),
        letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
          isFiniteMeasure_deSitter4Measure_openInterval hH hx
        letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
          neZero_deSitter4Measure_openInterval hH hx hpx
        (∀ᶠ ρ : ℝ≥0 in atTop,
          c₀ / H ^ 2 ≤
            Var[smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(3 / 5 : ℝ))) (fun _ => (1 : ℝ)) x;
              finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))]) ∧
        ¬ Tendsto
          (fun ρ : ℝ≥0 =>
            Var[smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(3 / 5 : ℝ))) (fun _ => (1 : ℝ)) x;
              finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))])
          atTop (𝓝 0) ∧
        ¬ Tendsto
          (fun ρ : ℝ≥0 =>
            ∫ s, (smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(3 / 5 : ℝ))) (fun _ => (1 : ℝ)) x s -
              (-(PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric H)
                (event4ToCoordinates x) / 2))) ^ 2
              ∂finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x)))
          atTop (𝓝 0)) ∧
      (∀ {H : ℝ} (hH : 0 < H) {α : ℝ}, 0 ≤ α → α < 1 →
        letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
          isFiniteMeasure_deSitter4Measure_openInterval hH hx
        letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
          neZero_deSitter4Measure_openInterval hH hx hpx
        Tendsto
          (fun ρ : ℝ≥0 =>
            ∫ s, smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-α)) (fun _ => (1 : ℝ)) x s
              ∂finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x)))
          atTop
          (𝓝 (-(PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric H)
            (event4ToCoordinates x) / 2)))) := by
  obtain ⟨c₀, a₀, hc₀, ha₀, _, hlo_fn⟩ := exists_variance_const_one_lower_bound_local hx hpx
  refine ⟨c₀, a₀, hc₀, ha₀, ?_, ?_, ?_, ?_⟩
  · intro H hH ρ ε hε1 hscale
    exact hlo_fn hH ρ hε1 hscale
  · intro H hH α hα0 hα_lt
    let : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hx
    let : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
      neZero_deSitter4Measure_openInterval hH hx hpx
    have h1a : 0 < 1 - α := by linarith
    have hexp_pos : 0 < 3 / 2 - 5 * α / 2 := by linarith
    have htend_lo : Tendsto (fun ρ : ℝ≥0 =>
        c₀ / H ^ 2 * (ρ : ℝ) ^ (3 / 2 - 5 * α / 2)) atTop atTop :=
      ((tendsto_rpow_atTop hexp_pos).comp coe_nnreal_tendsto_atTop_local).const_mul_atTop
        (by positivity)
    refine tendsto_atTop_mono' atTop ?_ htend_lo
    have hρ_lim : Tendsto (fun ρ : ℝ≥0 => (ρ : ℝ) ^ (1 - α)) atTop atTop :=
      (tendsto_rpow_atTop h1a).comp coe_nnreal_tendsto_atTop_local
    filter_upwards [coe_nnreal_tendsto_atTop_local.eventually (eventually_ge_atTop (1 : ℝ)),
      hρ_lim.eventually (eventually_ge_atTop (a₀ * H ^ 4))] with ρ hρ1 hρa
    have hρ0 : 0 < (ρ : ℝ) := lt_of_lt_of_le zero_lt_one hρ1
    have hε1 : (ρ : ℝ) ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hρ1 (by linarith)
    have hprod : (ρ : ℝ) ^ (-α) * (ρ : ℝ) = (ρ : ℝ) ^ (1 - α) := by
      rw [show (ρ : ℝ) ^ (-α) * (ρ : ℝ) = (ρ : ℝ) ^ (-α) * (ρ : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_add hρ0]; ring_nf
    have hscale : a₀ * H ^ 4 ≤ (ρ : ℝ) ^ (-α) * (ρ : ℝ) := by rw [hprod]; exact hρa
    have hge := hlo_fn hH ρ hε1 hscale
    refine le_trans (le_of_eq ?_) hge
    rw [power_diag_rpow_eq_local hρ0 α]; congr 2; ring
  · intro H hH
    let : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hx
    let : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
      neZero_deSitter4Measure_openInterval hH hx hpx
    have hev : ∀ᶠ ρ : ℝ≥0 in atTop,
        c₀ / H ^ 2 ≤
          Var[smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(3 / 5 : ℝ))) (fun _ => (1 : ℝ)) x;
            finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))] := by
      have hρ_lim : Tendsto (fun ρ : ℝ≥0 => (ρ : ℝ) ^ (2 / 5 : ℝ)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num)).comp coe_nnreal_tendsto_atTop_local
      filter_upwards [coe_nnreal_tendsto_atTop_local.eventually (eventually_ge_atTop (1 : ℝ)),
        hρ_lim.eventually (eventually_ge_atTop (a₀ * H ^ 4))] with ρ hρ1 hρa
      have hρ0 : 0 < (ρ : ℝ) := lt_of_lt_of_le zero_lt_one hρ1
      have hε1 : (ρ : ℝ) ^ (-(3 / 5 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hρ1 (by norm_num)
      have hprod : (ρ : ℝ) ^ (-(3 / 5 : ℝ)) * (ρ : ℝ) = (ρ : ℝ) ^ (2 / 5 : ℝ) := by
        rw [show (ρ : ℝ) ^ (-(3 / 5 : ℝ)) * (ρ : ℝ) = (ρ : ℝ) ^ (-(3 / 5 : ℝ)) * (ρ : ℝ) ^ (1 : ℝ)
          by rw [Real.rpow_one], ← Real.rpow_add hρ0]; norm_num
      have hge := hlo_fn hH ρ hε1 (by rw [hprod]; exact hρa)
      have hpow : (ρ : ℝ) * ((ρ : ℝ) ^ (-(3 / 5 : ℝ))) ^ 2 *
          Real.sqrt ((ρ : ℝ) ^ (-(3 / 5 : ℝ)) * (ρ : ℝ)) = 1 := by
        rw [power_diag_rpow_eq_local hρ0 (3 / 5 : ℝ)]
        norm_num
      rw [hpow, mul_one] at hge; exact hge
    have hnot_var : ¬ Tendsto (fun ρ : ℝ≥0 =>
        Var[smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(3 / 5 : ℝ))) (fun _ => (1 : ℝ)) x;
          finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))])
        atTop (𝓝 0) := by
      intro hlim
      have hle0 : c₀ / H ^ 2 ≤ 0 := ge_of_tendsto hlim hev
      linarith [show 0 < c₀ / H ^ 2 by positivity]
    have hnot_l2 : ¬ Tendsto (fun ρ : ℝ≥0 =>
        ∫ s, (smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(3 / 5 : ℝ))) (fun _ => (1 : ℝ)) x s -
          (-(PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric H)
            (event4ToCoordinates x) / 2))) ^ 2
          ∂finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x)))
        atTop (𝓝 0) := by
      intro hlim
      have hev_l2 : ∀ᶠ ρ : ℝ≥0 in atTop,
          c₀ / H ^ 2 ≤
            ∫ s, (smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(3 / 5 : ℝ))) (fun _ => (1 : ℝ)) x s -
              (-(PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric H)
                (event4ToCoordinates x) / 2))) ^ 2
              ∂finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x)) := by
        filter_upwards [hev, coe_nnreal_tendsto_atTop_local.eventually (eventually_ge_atTop (1 : ℝ))]
          with ρ hvar_ge hρ1
        have hε0 : 0 ≤ (ρ : ℝ) ^ (-(3 / 5 : ℝ)) := Real.rpow_nonneg ρ.coe_nonneg _
        have hε1 : (ρ : ℝ) ^ (-(3 / 5 : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hρ1 (by norm_num)
        have hmem := memLp_smearedSprinkledOperator4 hH hx hpx ρ hε0 hε1
          (φ := fun _ => (1 : ℝ)) measurable_const (M := 1) (fun _ _ => by norm_num)
        rw [l2_error_eq_variance_add_bias_sq_local hmem]
        linarith [sq_nonneg ((∫ s, smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(3 / 5 : ℝ)))
          (fun _ => (1 : ℝ)) x s ∂finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))) -
          (-(PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric H)
            (event4ToCoordinates x) / 2)))]
      have hle0 : c₀ / H ^ 2 ≤ 0 := ge_of_tendsto hlim hev_l2
      linarith [show 0 < c₀ / H ^ 2 by positivity]
    exact ⟨hev, hnot_var, hnot_l2⟩
  · intro H hH α hα0 hα1
    have hmean := expected_smearedSprinkledOperator4_power_tendsto hH hx hpx
      (φ := fun _ => (1 : ℝ)) contDiff_const hα0 hα1
    have hbox : PhysProof.CurvedFieldConservation.covariantDalembertian (deSitter4Metric H)
        (fun _ => (1 : ℝ)) (event4ToCoordinates x) = 0 := by
      rw [covariantDalembertian_deSitter4Metric hH _ (by rwa [event4ToCoordinates_zero])]
      have hpd : ∀ c : Fin 4, PhysProof.CoordinateCurvature.pd c (fun _ => (1 : ℝ)) =
          fun _ => (0 : ℝ) := fun c => funext fun q => by
        unfold PhysProof.CoordinateCurvature.pd
        rw [(hasFDerivAt_const (1 : ℝ) q).fderiv]; simp
      simp only [hpd, Fin.sum_univ_three]
      have hpd0 : ∀ c : Fin 4, PhysProof.CoordinateCurvature.pd c (fun _ => (0 : ℝ))
          (event4ToCoordinates x) = 0 := fun c => by
        unfold PhysProof.CoordinateCurvature.pd
        rw [(hasFDerivAt_const (0 : ℝ) (event4ToCoordinates x)).fderiv]; simp
      simp [hpd0]
    simpa only [hbox, zero_sub, mul_one] using hmean

private theorem single_point_scaling_identities_local {ℓ R l_k : ℝ}
    (hℓ : 0 < ℓ) (hR : 0 < R) (hlk : ℓ ≤ l_k) :
    (1 / (1 / R) ^ 2 * ((1 / ℓ ^ 4) * ((ℓ / l_k) ^ 4) ^ 2 *
        Real.sqrt (((ℓ / l_k) ^ 4) * (1 / ℓ ^ 4)))) / (1 / R) ^ 4 =
      (smearingLengthScale (3 / 5) ℓ R / l_k) ^ 10 ∧
    (1 / (1 / R) ^ 4 * ((1 / ℓ ^ 4) ^ 2 * ((ℓ / l_k) ^ 4) ^ 3)) / (1 / R) ^ 4 =
      (smearingLengthScale (2 / 3) ℓ R / l_k) ^ 12 ∧
    ∀ α : ℝ, l_k = smearingLengthScale α ℓ R ↔ (ℓ / l_k) ^ 4 = ((R / ℓ) ^ 4) ^ (-α) := by
  have hlk0 : 0 < l_k := lt_of_lt_of_le hℓ hlk
  refine ⟨?_, ?_, ?_⟩
  · have hsq : Real.sqrt (((ℓ / l_k) ^ 4) * (1 / ℓ ^ 4)) = 1 / l_k ^ 2 := by
      have h1 : ((ℓ / l_k) ^ 4) * (1 / ℓ ^ 4) = (1 / l_k ^ 2) ^ 2 := by
        field_simp [hℓ.ne', hlk0.ne']
      rw [h1, Real.sqrt_sq (by positivity)]
    have hrhs : (smearingLengthScale (3 / 5) ℓ R) ^ 10 = ℓ ^ 4 * R ^ 6 := by
      unfold smearingLengthScale
      rw [mul_pow, ← Real.rpow_natCast (ℓ ^ (1 - (3 / 5 : ℝ))) 10,
        ← Real.rpow_natCast (R ^ (3 / 5 : ℝ)) 10,
        ← Real.rpow_mul hℓ.le, ← Real.rpow_mul hR.le]
      norm_num
    rw [hsq, div_pow (smearingLengthScale (3 / 5) ℓ R) l_k 10, hrhs]
    field_simp [hℓ.ne', hR.ne', hlk0.ne']
  · have hrhs : (smearingLengthScale (2 / 3) ℓ R) ^ 12 = ℓ ^ 4 * R ^ 8 := by
      unfold smearingLengthScale
      rw [mul_pow, ← Real.rpow_natCast (ℓ ^ (1 - (2 / 3 : ℝ))) 12,
        ← Real.rpow_natCast (R ^ (2 / 3 : ℝ)) 12,
        ← Real.rpow_mul hℓ.le, ← Real.rpow_mul hR.le]
      norm_num
    rw [div_pow (smearingLengthScale (2 / 3) ℓ R) l_k 12, hrhs]
    field_simp [hℓ.ne', hR.ne', hlk0.ne']
  · intro α
    have hpow_rhs : ((R / ℓ) ^ 4) ^ (-α) = ((R / ℓ) ^ (-α)) ^ 4 := by
      rw [← Real.rpow_natCast (R / ℓ) 4, ← Real.rpow_mul (by positivity),
        mul_comm ((4 : ℕ) : ℝ) (-α), Real.rpow_mul (by positivity), Real.rpow_natCast]
    have hsm : smearingLengthScale α ℓ R = ℓ * (R / ℓ) ^ α := by
      unfold smearingLengthScale
      rw [Real.rpow_sub hℓ, Real.rpow_one, Real.div_rpow hR.le hℓ.le]
      field_simp [(Real.rpow_pos_of_pos hℓ α).ne']
    rw [hpow_rhs, pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 4 ≠ 0), hsm,
      Real.rpow_neg (by positivity)]
    have hpos_r : 0 < (R / ℓ) ^ α := Real.rpow_pos_of_pos (by positivity) α
    constructor
    · intro h; rw [h, div_mul_eq_div_div, div_self hℓ.ne', one_div]
    · intro h
      have h1 : ℓ / l_k = 1 / (R / ℓ) ^ α := by rwa [one_div]
      rw [div_eq_div_iff hlk0.ne' hpos_r.ne'] at h1
      linarith

theorem single_point_smearing_length_threshold
    {p x : Event4} (hx : x.1 < 0) (hpx : p ∈ chronologicalPast x)
    {κ : ℝ} (hκ : 0 < κ) :
    (∀ {ℓ R l_k : ℝ}, 0 < ℓ → 0 < R → ℓ ≤ l_k →
      (1 / (1 / R) ^ 2 * ((1 / ℓ ^ 4) * ((ℓ / l_k) ^ 4) ^ 2 *
          Real.sqrt (((ℓ / l_k) ^ 4) * (1 / ℓ ^ 4)))) / (1 / R) ^ 4 =
        (smearingLengthScale (3 / 5) ℓ R / l_k) ^ 10 ∧
      (1 / (1 / R) ^ 4 * ((1 / ℓ ^ 4) ^ 2 * ((ℓ / l_k) ^ 4) ^ 3)) / (1 / R) ^ 4 =
        (smearingLengthScale (2 / 3) ℓ R / l_k) ^ 12 ∧
      ∀ α : ℝ, l_k = smearingLengthScale α ℓ R ↔ (ℓ / l_k) ^ 4 = ((R / ℓ) ^ 4) ^ (-α)) ∧
    ∃ C_lo C_hi : ℝ, 0 < C_lo ∧ 0 < C_hi ∧
      (∀ {ℓ R l_k : ℝ}, 0 < ℓ → ∀ (hR : 0 < R), ℓ ≤ l_k →
        letI : IsFiniteMeasure ((deSitter4Measure (1 / R)).restrict (openInterval p x)) :=
          isFiniteMeasure_deSitter4Measure_openInterval (one_div_pos.mpr hR) hx
        letI : NeZero ((deSitter4Measure (1 / R)).restrict (openInterval p x)) :=
          neZero_deSitter4Measure_openInterval (one_div_pos.mpr hR) hx hpx
        Var[smearedSprinkledOperator4 (grainSprinklingDensity4 ℓ : ℝ) ((ℓ / l_k) ^ 4)
            (fun _ => (1 : ℝ)) x;
          finiteVolumeLaw (grainSprinklingDensity4 ℓ)
            ((deSitter4Measure (1 / R)).restrict (openInterval p x))] ≤ κ / R ^ 4 →
        C_lo * smearingLengthScale (3 / 5) ℓ R ≤ l_k) ∧
      (∀ {ℓ R l_k : ℝ}, 0 < ℓ → ∀ (hR : 0 < R), ℓ ≤ l_k →
        letI : IsFiniteMeasure ((deSitter4Measure (1 / R)).restrict (openInterval p x)) :=
          isFiniteMeasure_deSitter4Measure_openInterval (one_div_pos.mpr hR) hx
        letI : NeZero ((deSitter4Measure (1 / R)).restrict (openInterval p x)) :=
          neZero_deSitter4Measure_openInterval (one_div_pos.mpr hR) hx hpx
        C_hi * smearingLengthScale (3 / 5) ℓ R ≤ l_k →
        Var[smearedSprinkledOperator4 (grainSprinklingDensity4 ℓ : ℝ) ((ℓ / l_k) ^ 4)
            (fun _ => (1 : ℝ)) x;
          finiteVolumeLaw (grainSprinklingDensity4 ℓ)
            ((deSitter4Measure (1 / R)).restrict (openInterval p x))] ≤ κ / R ^ 4) ∧
      (∀ {ℓ R l_k : ℝ}, 0 < ℓ → ∀ (hR : 0 < R), ℓ ≤ l_k →
        letI : IsFiniteMeasure ((deSitter4Measure (1 / R)).restrict (openInterval p x)) :=
          isFiniteMeasure_deSitter4Measure_openInterval (one_div_pos.mpr hR) hx
        letI : NeZero ((deSitter4Measure (1 / R)).restrict (openInterval p x)) :=
          neZero_deSitter4Measure_openInterval (one_div_pos.mpr hR) hx hpx
        ∃ N : ℕ, 0 < N ∧
          Var[multiSetAverage4 N (grainSprinklingDensity4 ℓ : ℝ) ((ℓ / l_k) ^ 4)
              (fun _ => (1 : ℝ)) x;
            Measure.pi (fun _ : Fin N =>
              finiteVolumeLaw (grainSprinklingDensity4 ℓ)
                ((deSitter4Measure (1 / R)).restrict (openInterval p x)))] ≤ κ / R ^ 4 ∧
          (∫ v, multiSetAverage4 N (grainSprinklingDensity4 ℓ : ℝ) ((ℓ / l_k) ^ 4)
              (fun _ => (1 : ℝ)) x v
            ∂Measure.pi (fun _ : Fin N =>
              finiteVolumeLaw (grainSprinklingDensity4 ℓ)
                ((deSitter4Measure (1 / R)).restrict (openInterval p x)))) =
          (∫ s, smearedSprinkledOperator4 (grainSprinklingDensity4 ℓ : ℝ) ((ℓ / l_k) ^ 4)
              (fun _ => (1 : ℝ)) x s
            ∂finiteVolumeLaw (grainSprinklingDensity4 ℓ)
              ((deSitter4Measure (1 / R)).restrict (openInterval p x)))) := by
  refine ⟨fun hℓ hR hlk => single_point_scaling_identities_local hℓ hR hlk, ?_⟩
  obtain ⟨c₀, a₀, hc₀, ha₀, hvar_lo, _, _, _⟩ :=
    smearedSprinkledOperator4_const_one_lower_threshold hx hpx
  set T : ℝ := (x.1 - p.1) / (-x.1)
  have hT_pos : 0 < T := by
    have h1 : ‖x.2 - p.2‖ < x.1 - p.1 := hpx
    exact div_pos (by linarith [norm_nonneg (x.2 - p.2)]) (neg_pos.mpr hx)
  set K_hi : ℝ := (10 ^ 13 : ℝ) * (T ^ 2 * (1 + T) ^ 10)
  have hK_hi : 0 < K_hi := by dsimp only [K_hi]; positivity
  set C_lo : ℝ := min 1 (min (a₀ ^ (-(1 / 4 : ℝ))) ((c₀ / κ) ^ (1 / 10 : ℝ)))
  set C_hi : ℝ := (K_hi / κ) ^ (1 / 10 : ℝ)
  have hC_lo : 0 < C_lo :=
    lt_min zero_lt_one (lt_min (Real.rpow_pos_of_pos ha₀ _) (Real.rpow_pos_of_pos (by positivity) _))
  have hC_hi : 0 < C_hi := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨C_lo, C_hi, hC_lo, hC_hi, ?_, ?_, ?_⟩
  · intro ℓ R l_k hℓ hR hlk hvar
    have hlk0 : 0 < l_k := lt_of_lt_of_le hℓ hlk
    have hρ_eq : (grainSprinklingDensity4 ℓ : ℝ) = 1 / ℓ ^ 4 :=
      Real.coe_toNNReal _ (by positivity)
    have hε1 : (ℓ / l_k) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hlk0).mpr hlk)
    have hprod_eq : (ℓ / l_k) ^ 4 * (grainSprinklingDensity4 ℓ : ℝ) = 1 / l_k ^ 4 := by
      rw [hρ_eq]; field_simp [hℓ.ne', hlk0.ne']
    set L : ℝ := smearingLengthScale (3 / 5) ℓ R
    have hL_pos : 0 < L := by
      dsimp only [L, smearingLengthScale]
      exact mul_pos (Real.rpow_pos_of_pos hℓ _) (Real.rpow_pos_of_pos hR _)
    by_cases hsc : a₀ * (1 / R) ^ 4 ≤ (ℓ / l_k) ^ 4 * (grainSprinklingDensity4 ℓ : ℝ)
    · have hlo := hvar_lo (one_div_pos.mpr hR) (grainSprinklingDensity4 ℓ) hε1 hsc
      have hle_tot := hlo.trans hvar
      have hid := (single_point_scaling_identities_local hℓ hR hlk).1
      have hdiv_R : c₀ * (L / l_k) ^ 10 ≤ κ := by
        have hposR4 : 0 < (1 / R) ^ 4 := by positivity
        have h1 := div_le_div_of_nonneg_right hle_tot hposR4.le
        rw [hρ_eq] at h1
        have hlhs_eq : c₀ / (1 / R) ^ 2 * ((1 / ℓ ^ 4) * ((ℓ / l_k) ^ 4) ^ 2 *
            Real.sqrt ((ℓ / l_k) ^ 4 * (1 / ℓ ^ 4))) / (1 / R) ^ 4 =
            c₀ * ((1 / (1 / R) ^ 2 * ((1 / ℓ ^ 4) * ((ℓ / l_k) ^ 4) ^ 2 *
              Real.sqrt ((ℓ / l_k) ^ 4 * (1 / ℓ ^ 4)))) / (1 / R) ^ 4) := by ring
        have hrhs_eq : κ / R ^ 4 / (1 / R) ^ 4 = κ := by field_simp [hR.ne']
        rw [hlhs_eq, hid, hrhs_eq] at h1; exact h1
      have hpow10 : c₀ / κ ≤ (l_k / L) ^ 10 := by
        rw [div_pow, div_le_div_iff₀ hκ (by positivity)]
        rw [div_pow, ← mul_div_assoc] at hdiv_R
        have h2 := (div_le_iff₀ (by positivity : 0 < l_k ^ 10)).mp hdiv_R
        linarith
      have hrpow := Real.rpow_le_rpow (by positivity) hpow10 (by norm_num : (0 : ℝ) ≤ 1 / 10)
      rw [← Real.rpow_natCast (l_k / L) 10, ← Real.rpow_mul (by positivity)] at hrpow
      norm_num at hrpow
      have hmul := (le_div_iff₀ hL_pos).mp hrpow
      have hClo_le : C_lo ≤ (c₀ / κ) ^ (1 / 10 : ℝ) :=
        (min_le_right _ _).trans (min_le_right _ _)
      exact (mul_le_mul_of_nonneg_right hClo_le hL_pos.le).trans hmul
    · have hlt : 1 / l_k ^ 4 < a₀ * (1 / R) ^ 4 := by rw [← hprod_eq]; exact lt_of_not_ge hsc
      by_cases hRℓ : R ≤ ℓ
      · have hL_le_ℓ : L ≤ ℓ := by
          dsimp only [L, smearingLengthScale]
          have h1 : R ^ (3 / 5 : ℝ) ≤ ℓ ^ (3 / 5 : ℝ) :=
            Real.rpow_le_rpow hR.le hRℓ (by norm_num)
          calc
            ℓ ^ (1 - (3 / 5 : ℝ)) * R ^ (3 / 5 : ℝ) ≤ ℓ ^ (1 - (3 / 5 : ℝ)) * ℓ ^ (3 / 5 : ℝ) :=
              mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hℓ.le _)
            _ = ℓ := by rw [← Real.rpow_add hℓ]; norm_num
        exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hL_pos.le).trans
          (by linarith)
      · have hℓR : ℓ ≤ R := le_of_not_ge hRℓ
        have hL_le_R : L ≤ R := by
          dsimp only [L, smearingLengthScale]
          have h1 : ℓ ^ (1 - (3 / 5 : ℝ)) ≤ R ^ (1 - (3 / 5 : ℝ)) :=
            Real.rpow_le_rpow hℓ.le hℓR (by norm_num)
          calc
            ℓ ^ (1 - (3 / 5 : ℝ)) * R ^ (3 / 5 : ℝ) ≤ R ^ (1 - (3 / 5 : ℝ)) * R ^ (3 / 5 : ℝ) :=
              mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hR.le _)
            _ = R := by rw [← Real.rpow_add hR]; norm_num
        have hpow4 : R ^ 4 ≤ a₀ * l_k ^ 4 := by
          rw [one_div, one_div, inv_pow] at hlt
          have h1 : (l_k ^ 4)⁻¹ * (l_k ^ 4 * R ^ 4) < a₀ * (R ^ 4)⁻¹ * (l_k ^ 4 * R ^ 4) :=
            mul_lt_mul_of_pos_right hlt (by positivity)
          have hl : (l_k ^ 4)⁻¹ * (l_k ^ 4 * R ^ 4) = R ^ 4 := by field_simp [hlk0.ne']
          have hr : a₀ * (R ^ 4)⁻¹ * (l_k ^ 4 * R ^ 4) = a₀ * l_k ^ 4 := by field_simp [hR.ne']
          linarith
        have hdiv4 : a₀⁻¹ * R ^ 4 ≤ l_k ^ 4 := by
          have := mul_le_mul_of_nonneg_left hpow4 (inv_nonneg.mpr ha₀.le)
          rwa [← mul_assoc, inv_mul_cancel₀ ha₀.ne', one_mul] at this
        have hpow_le : (a₀ ^ (-(1 / 4 : ℝ)) * R) ^ 4 ≤ l_k ^ 4 := by
          rw [mul_pow, ← Real.rpow_natCast (a₀ ^ (-(1 / 4 : ℝ))) 4, ← Real.rpow_mul ha₀.le]
          norm_num; rw [Real.rpow_neg_one]; exact hdiv4
        have haR_le : a₀ ^ (-(1 / 4 : ℝ)) * R ≤ l_k :=
          le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) hlk0.le hpow_le
        have hClo_a : C_lo ≤ a₀ ^ (-(1 / 4 : ℝ)) :=
          (min_le_right _ _).trans (min_le_left _ _)
        exact (mul_le_mul hClo_a hL_le_R hL_pos.le (Real.rpow_nonneg ha₀.le _)).trans haR_le
  · intro ℓ R l_k hℓ hR hlk hhi
    have hlk0 : 0 < l_k := lt_of_lt_of_le hℓ hlk
    have hρ_eq : (grainSprinklingDensity4 ℓ : ℝ) = 1 / ℓ ^ 4 :=
      Real.coe_toNNReal _ (by positivity)
    have hε0 : 0 ≤ (ℓ / l_k) ^ 4 := by positivity
    have hε1 : (ℓ / l_k) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hlk0).mpr hlk)
    have hup := variance_smearedSprinkledOperator4_sharp_le (one_div_pos.mpr hR) hx hpx
      (grainSprinklingDensity4 ℓ) hε0 hε1 (φ := fun _ => (1 : ℝ)) measurable_const (M := 1)
      (fun _ _ => by norm_num)
    refine hup.trans ?_
    unfold smearedVarBound4Sharp; dsimp only
    rw [hρ_eq]
    have hid := (single_point_scaling_identities_local hℓ hR hlk).1
    have hrew : (10 ^ 13 : ℝ) * (1 ^ 2 * ((x.1 - p.1) / -x.1) ^ 2 *
          (1 + (x.1 - p.1) / -x.1) ^ 10 / (1 / R) ^ 2) *
          (1 / ℓ ^ 4 * ((ℓ / l_k) ^ 4) ^ 2 * Real.sqrt ((ℓ / l_k) ^ 4 * (1 / ℓ ^ 4))) =
        K_hi * ((1 / (1 / R) ^ 2 * (1 / ℓ ^ 4 * ((ℓ / l_k) ^ 4) ^ 2 *
          Real.sqrt ((ℓ / l_k) ^ 4 * (1 / ℓ ^ 4)))) / (1 / R) ^ 4) * (1 / R) ^ 4 := by
      dsimp only [K_hi, T]; field_simp [hR.ne']
    rw [hrew, hid]
    have hratio : smearingLengthScale (3 / 5) ℓ R / l_k ≤ C_hi⁻¹ := by
      rw [div_le_iff₀ hlk0]
      have := mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hC_hi.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hC_hi.ne', one_mul] at this
    have hpow10 : (smearingLengthScale (3 / 5) ℓ R / l_k) ^ 10 ≤ κ / K_hi := by
      have h1 : (smearingLengthScale (3 / 5) ℓ R / l_k) ^ 10 ≤ (C_hi⁻¹) ^ 10 :=
        pow_le_pow_left₀ (by
          dsimp only [smearingLengthScale]
          exact div_nonneg (mul_nonneg (Real.rpow_nonneg hℓ.le _) (Real.rpow_nonneg hR.le _))
            hlk0.le) hratio 10
      have h2 : (C_hi⁻¹) ^ 10 = κ / K_hi := by
        rw [inv_pow]; dsimp only [C_hi]
        rw [← Real.rpow_natCast ((K_hi / κ) ^ (1 / 10 : ℝ)) 10,
          ← Real.rpow_mul (by positivity)]
        norm_num
      exact h1.trans_eq h2
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow10 hK_hi.le) (by positivity : 0 ≤ (1 / R) ^ 4)
    refine hmul.trans (le_of_eq ?_)
    field_simp [hK_hi.ne', hR.ne']
  · intro ℓ R l_k hℓ hR hlk
    let : IsFiniteMeasure ((deSitter4Measure (1 / R)).restrict (openInterval p x)) :=
      isFiniteMeasure_deSitter4Measure_openInterval (one_div_pos.mpr hR) hx
    let : NeZero ((deSitter4Measure (1 / R)).restrict (openInterval p x)) :=
      neZero_deSitter4Measure_openInterval (one_div_pos.mpr hR) hx hpx
    have hlk0 : 0 < l_k := lt_of_lt_of_le hℓ hlk
    have hε0 : 0 ≤ (ℓ / l_k) ^ 4 := by positivity
    have hε1 : (ℓ / l_k) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hlk0).mpr hlk)
    let law := finiteVolumeLaw (grainSprinklingDensity4 ℓ)
      ((deSitter4Measure (1 / R)).restrict (openInterval p x))
    let X : ℕ × (ℕ → Event4) → ℝ :=
      smearedSprinkledOperator4 (grainSprinklingDensity4 ℓ : ℝ) ((ℓ / l_k) ^ 4)
        (fun _ => (1 : ℝ)) x
    have hX_meas : Measurable X :=
      measurable_smearedSprinkledOperator4 _ _ measurable_const x
    have hX_mem : MemLp X 2 law :=
      memLp_smearedSprinkledOperator4 (one_div_pos.mpr hR) hx hpx (grainSprinklingDensity4 ℓ)
        hε0 hε1 measurable_const (M := 1) (fun _ _ => by norm_num)
    set N : ℕ := Nat.floor (Var[X; law] / (κ / R ^ 4)) + 1
    have hN_pos : 0 < N := Nat.succ_pos _
    have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    let μN : Measure (Fin N → ℕ × (ℕ → Event4)) := Measure.pi (fun _ : Fin N => law)
    have havg_eq : multiSetAverage4 N (grainSprinklingDensity4 ℓ : ℝ) ((ℓ / l_k) ^ 4)
        (fun _ => (1 : ℝ)) x =
        fun v => ((N : ℝ)⁻¹) * (∑ i : Fin N, (fun w : Fin N → ℕ × (ℕ → Event4) => X (w i))) v := by
      funext v; unfold multiSetAverage4; simp [X, div_eq_inv_mul, Finset.sum_apply]
    have hvar_eq : Var[multiSetAverage4 N (grainSprinklingDensity4 ℓ : ℝ) ((ℓ / l_k) ^ 4)
        (fun _ => (1 : ℝ)) x; μN] = Var[X; law] / (N : ℝ) := by
      rw [havg_eq, variance_const_mul]
      have hind := iIndepFun_pi (μ := fun _ : Fin N => law)
        (X := fun _ : Fin N => X) (fun _ => hX_meas.aemeasurable)
      have hmem_i : ∀ i ∈ (Finset.univ : Finset (Fin N)),
          MemLp (fun v : Fin N → ℕ × (ℕ → Event4) => X (v i)) 2 μN := fun i _ =>
        hX_mem.comp_measurePreserving (measurePreserving_eval (fun _ : Fin N => law) i)
      have hpair : Set.Pairwise (↑(Finset.univ : Finset (Fin N)))
          (fun i j => (fun v => X (v i)) ⟂ᵢ[μN] (fun v => X (v j))) :=
        fun i _ j _ hij => hind.indepFun hij
      rw [IndepFun.variance_sum hmem_i hpair]
      have hvi : ∀ i : Fin N, Var[fun v : Fin N → ℕ × (ℕ → Event4) => X (v i); μN] =
          Var[X; law] := fun i => by
        have hmp := measurePreserving_eval (fun _ : Fin N => law) i
        have h := variance_map (μ := μN) (X := X) (Y := fun v : Fin N → ℕ × (ℕ → Event4) => v i)
          (by rw [hmp.map_eq]; exact hX_meas.aemeasurable) (measurable_pi_apply i).aemeasurable
        rw [hmp.map_eq] at h; exact h.symm
      simp_rw [hvi]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hN_real.ne']
    have hvar_le : Var[X; law] / (N : ℝ) ≤ κ / R ^ 4 := by
      have hlt : Var[X; law] / (κ / R ^ 4) < (N : ℝ) := by
        dsimp only [N]; push_cast; exact Nat.lt_floor_add_one _
      rw [div_le_iff₀ hN_real]
      have h1 := (div_lt_iff₀ (by positivity : 0 < κ / R ^ 4)).mp hlt
      linarith
    have hmean_eq : (∫ v, multiSetAverage4 N (grainSprinklingDensity4 ℓ : ℝ) ((ℓ / l_k) ^ 4)
          (fun _ => (1 : ℝ)) x v ∂μN) = ∫ s, X s ∂law := by
      have havg2 : multiSetAverage4 N (grainSprinklingDensity4 ℓ : ℝ) ((ℓ / l_k) ^ 4)
          (fun _ => (1 : ℝ)) x = fun v => ((N : ℝ)⁻¹) * ∑ i : Fin N, X (v i) := by
        funext v; unfold multiSetAverage4; simp [X, div_eq_inv_mul]
      have hint_i : ∀ i ∈ (Finset.univ : Finset (Fin N)),
          Integrable (fun v : Fin N → ℕ × (ℕ → Event4) => X (v i)) μN := fun i _ =>
        (hX_mem.comp_measurePreserving (measurePreserving_eval (fun _ : Fin N => law) i)).integrable
          one_le_two
      rw [havg2, integral_const_mul, integral_finsetSum Finset.univ hint_i]
      have hmi : ∀ i : Fin N, (∫ v, X (v i) ∂μN) = ∫ s, X s ∂law := fun i => by
        have hmp := measurePreserving_eval (fun _ : Fin N => law) i
        have h := integral_map (μ := μN) (measurable_pi_apply i).aemeasurable
          (by rw [hmp.map_eq]; exact hX_meas.aestronglyMeasurable)
        rw [hmp.map_eq] at h; exact h.symm
      simp_rw [hmi]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ hN_real.ne']
    exact ⟨N, hN_pos, hvar_eq.le.trans hvar_le, hmean_eq⟩

private theorem pd_coord_linear_local (j c : Fin 4) (a : ℝ)
    (q : PhysProof.EinsteinFromClausius.Coordinates) :
    PhysProof.CoordinateCurvature.pd c (fun y => a * y j) q = if c = j then a else 0 := by
  let L : PhysProof.EinsteinFromClausius.Coordinates →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) j
  have hderiv : HasFDerivAt (fun y : PhysProof.EinsteinFromClausius.Coordinates => a * y j)
      (a • L) q := (L.hasFDerivAt (x := q)).const_mul a
  unfold PhysProof.CoordinateCurvature.pd
  rw [hderiv.fderiv]
  change a * ((Pi.single c (1 : ℝ) : PhysProof.EinsteinFromClausius.Coordinates) j) =
    if c = j then a else 0
  by_cases hcj : c = j
  · subst hcj; simp
  · simp [hcj]

private theorem pd_one_add_coord_sq_local (j c : Fin 4)
    (q : PhysProof.EinsteinFromClausius.Coordinates) :
    PhysProof.CoordinateCurvature.pd c (fun y => 1 + (y j) ^ 2) q =
      if c = j then 2 * q j else 0 := by
  let L : PhysProof.EinsteinFromClausius.Coordinates →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) j
  have hd : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * q j) (L q) := by
    have h := (hasDerivAt_const (q j) (1 : ℝ)).add (hasDerivAt_pow 2 (q j))
    exact h.congr_deriv (by ring)
  have hcomp : HasFDerivAt ((fun t : ℝ => 1 + t ^ 2) ∘ L)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 * q j)).comp L) q :=
    hd.hasFDerivAt.comp q L.hasFDerivAt
  unfold PhysProof.CoordinateCurvature.pd
  rw [show (fun y : PhysProof.EinsteinFromClausius.Coordinates => 1 + (y j) ^ 2) =
      (fun t : ℝ => 1 + t ^ 2) ∘ L from rfl, hcomp.fderiv]
  change ((Pi.single c (1 : ℝ) : PhysProof.EinsteinFromClausius.Coordinates) j) * (2 * q j) =
    if c = j then 2 * q j else 0
  by_cases hcj : c = j
  · subst hcj; simp
  · simp [hcj]

theorem witness_single_set_smearing_threshold :
    letI : IsFiniteMeasure
        ((deSitter4Measure 1).restrict (openInterval witnessUprightPast witnessTip)) :=
      isFiniteMeasure_deSitter4Measure_openInterval one_pos (by norm_num [witnessTip])
    letI : NeZero
        ((deSitter4Measure 1).restrict (openInterval witnessUprightPast witnessTip)) :=
      neZero_deSitter4Measure_openInterval one_pos (by norm_num [witnessTip])
        witness_upright_hypotheses.2.2
    (0 < planckLengthSI ∧ 0 < hubbleRadiusSI) ∧
    ((3 / 5 : ℝ) < 5 / 8 ∧ (5 / 8 : ℝ) < 2 / 3) ∧
    Tendsto
      (fun ρ : ℝ≥0 =>
        ∫ s, (smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(5 / 8 : ℝ)))
          witnessNonzeroField witnessTip s - (-(4 : ℝ))) ^ 2
          ∂finiteVolumeLaw ρ
            ((deSitter4Measure 1).restrict (openInterval witnessUprightPast witnessTip)))
      atTop (𝓝 0) ∧
    (∀ δ : ℝ, 0 < δ →
      Tendsto
        (fun ρ : ℝ≥0 =>
          (finiteVolumeLaw ρ
            ((deSitter4Measure 1).restrict (openInterval witnessUprightPast witnessTip))).real
            {s | δ ≤ |smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(5 / 8 : ℝ)))
              witnessNonzeroField witnessTip s - (-(4 : ℝ))|})
        atTop (𝓝 0)) ∧
    Tendsto
      (fun ρ : ℝ≥0 =>
        Var[smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(1 / 2 : ℝ)))
          (fun _ => (1 : ℝ)) witnessTip;
          finiteVolumeLaw ρ
            ((deSitter4Measure 1).restrict (openInterval witnessUprightPast witnessTip))])
      atTop atTop ∧
    ¬ Tendsto
      (fun ρ : ℝ≥0 =>
        Var[smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(3 / 5 : ℝ)))
          (fun _ => (1 : ℝ)) witnessTip;
          finiteVolumeLaw ρ
            ((deSitter4Measure 1).restrict (openInterval witnessUprightPast witnessTip))])
      atTop (𝓝 0) ∧
    Tendsto
      (fun ρ : ℝ≥0 =>
        ∫ s, smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(3 / 5 : ℝ)))
          (fun _ => (1 : ℝ)) witnessTip s
          ∂finiteVolumeLaw ρ
            ((deSitter4Measure 1).restrict (openInterval witnessUprightPast witnessTip)))
      atTop (𝓝 (-(6 : ℝ))) ∧
    Tendsto
      (fun ρ : ℝ≥0 =>
        (finiteVolumeLaw ρ
          ((deSitter4Measure 1).restrict (openInterval witnessUprightPast witnessTip))).real
          {s | (3 : ℝ) ≤ |smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(1 : ℝ)))
            (fun _ => (1 : ℝ)) witnessTip s - (-(6 : ℝ))|})
      atTop (𝓝 1) ∧
    (58 < smearingLengthScale (3 / 5) planckLengthSI hubbleRadiusSI ∧
      smearingLengthScale (3 / 5) planckLengthSI hubbleRadiusSI < 59) ∧
    (671000 < smearingLengthScale (2 / 3) planckLengthSI hubbleRadiusSI ∧
      smearingLengthScale (2 / 3) planckLengthSI hubbleRadiusSI < 672000) ∧
    (∀ l_k : ℝ, planckLengthSI ≤ l_k →
      letI : IsFiniteMeasure
          ((deSitter4Measure (1 / hubbleRadiusSI)).restrict
            (openInterval witnessUprightPast witnessTip)) :=
        isFiniteMeasure_deSitter4Measure_openInterval (by unfold hubbleRadiusSI; positivity)
          (by norm_num [witnessTip])
      letI : NeZero
          ((deSitter4Measure (1 / hubbleRadiusSI)).restrict
            (openInterval witnessUprightPast witnessTip)) :=
        neZero_deSitter4Measure_openInterval (by unfold hubbleRadiusSI; positivity)
          (by norm_num [witnessTip]) witness_upright_hypotheses.2.2
      Var[smearedSprinkledOperator4 (grainSprinklingDensity4 planckLengthSI : ℝ)
          ((planckLengthSI / l_k) ^ 4) (fun _ => (1 : ℝ)) witnessTip;
        finiteVolumeLaw (grainSprinklingDensity4 planckLengthSI)
          ((deSitter4Measure (1 / hubbleRadiusSI)).restrict
            (openInterval witnessUprightPast witnessTip))] ≤ (6 / hubbleRadiusSI ^ 2) ^ 2 →
      (10 : ℝ) < l_k) := by
  have hx : witnessTip.1 < 0 := by norm_num [witnessTip]
  have hpx : witnessUprightPast ∈ chronologicalPast witnessTip := witness_upright_hypotheses.2.2
  have hℓP : 0 < planckLengthSI := by unfold planckLengthSI; norm_num
  have hRH : 0 < hubbleRadiusSI := by unfold hubbleRadiusSI; norm_num
  have h58_lim := smearedSprinkledOperator4_above_threeFifths_limit one_pos hx hpx
    witnessNonzeroField_contDiff (by norm_num : (3 / 5 : ℝ) < 5 / 8)
    (by norm_num : (5 / 8 : ℝ) < 1)
  have hψ : (fun q : PhysProof.EinsteinFromClausius.Coordinates =>
      witnessNonzeroField (event4ToCoordinates.symm q)) = fun q => 1 + (q 1) ^ 2 := by
    funext q; unfold witnessNonzeroField
    have hsucc := event4ToCoordinates_succ (event4ToCoordinates.symm q) (0 : Fin 3)
    rw [event4ToCoordinates.apply_symm_apply] at hsucc
    change 1 + ((event4ToCoordinates.symm q).2 0) ^ 2 = 1 + (q (Fin.succ (0 : Fin 3))) ^ 2
    rw [← hsucc]
  have hbox : PhysProof.CurvedFieldConservation.covariantDalembertian (deSitter4Metric 1)
      (fun q => witnessNonzeroField (event4ToCoordinates.symm q))
      (event4ToCoordinates witnessTip) = 2 := by
    rw [hψ, covariantDalembertian_deSitter4Metric one_pos _ (by rwa [event4ToCoordinates_zero])]
    have h0 : PhysProof.CoordinateCurvature.pd (0 : Fin 4)
        (fun y : Fin 4 → ℝ => 1 + (y 1) ^ 2) = fun _ => 0 :=
      funext fun q => by rw [pd_one_add_coord_sq_local 1 0 q]; norm_num
    have h1 : PhysProof.CoordinateCurvature.pd (1 : Fin 4)
        (fun y : Fin 4 → ℝ => 1 + (y 1) ^ 2) = fun y : Fin 4 → ℝ => 2 * y 1 :=
      funext fun q => by rw [pd_one_add_coord_sq_local 1 1 q]; simp
    have h2 : PhysProof.CoordinateCurvature.pd (2 : Fin 4)
        (fun y : Fin 4 → ℝ => 1 + (y 1) ^ 2) = fun _ => 0 :=
      funext fun q => by rw [pd_one_add_coord_sq_local 1 2 q]; norm_num
    have h3 : PhysProof.CoordinateCurvature.pd (3 : Fin 4)
        (fun y : Fin 4 → ℝ => 1 + (y 1) ^ 2) = fun _ => 0 :=
      funext fun q => by rw [pd_one_add_coord_sq_local 1 3 q]; norm_num
    have hpd0 : ∀ c : Fin 4, PhysProof.CoordinateCurvature.pd c (fun _ => (0 : ℝ))
        (event4ToCoordinates witnessTip) = 0 := fun c => by
      unfold PhysProof.CoordinateCurvature.pd
      rw [(hasFDerivAt_const (0 : ℝ) (event4ToCoordinates witnessTip)).fderiv]; simp
    rw [Fin.sum_univ_three]
    change (1 * event4ToCoordinates witnessTip 0) ^ 2 *
        (-PhysProof.CoordinateCurvature.pd (0 : Fin 4)
            (PhysProof.CoordinateCurvature.pd (0 : Fin 4) (fun y : Fin 4 → ℝ => 1 + (y 1) ^ 2))
            (event4ToCoordinates witnessTip) +
          (PhysProof.CoordinateCurvature.pd (1 : Fin 4)
              (PhysProof.CoordinateCurvature.pd (1 : Fin 4) (fun y : Fin 4 → ℝ => 1 + (y 1) ^ 2))
              (event4ToCoordinates witnessTip) +
            PhysProof.CoordinateCurvature.pd (2 : Fin 4)
              (PhysProof.CoordinateCurvature.pd (2 : Fin 4) (fun y : Fin 4 → ℝ => 1 + (y 1) ^ 2))
              (event4ToCoordinates witnessTip) +
            PhysProof.CoordinateCurvature.pd (3 : Fin 4)
              (PhysProof.CoordinateCurvature.pd (3 : Fin 4) (fun y : Fin 4 → ℝ => 1 + (y 1) ^ 2))
              (event4ToCoordinates witnessTip))) +
        2 * 1 ^ 2 * event4ToCoordinates witnessTip 0 *
          PhysProof.CoordinateCurvature.pd (0 : Fin 4) (fun y : Fin 4 → ℝ => 1 + (y 1) ^ 2)
            (event4ToCoordinates witnessTip) = 2
    rw [h0, h1, h2, h3, hpd0, pd_coord_linear_local, hpd0, hpd0, event4ToCoordinates_zero]
    simp [witnessTip]
  have hR1 : PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric 1)
      (event4ToCoordinates witnessTip) = 12 * 1 ^ 2 :=
    scalarCurvature_deSitter4Metric one_pos (by rwa [event4ToCoordinates_zero])
  have hφx : witnessNonzeroField witnessTip = 1 := by simp [witnessNonzeroField, witnessTip]
  have hL4 : PhysProof.CurvedFieldConservation.covariantDalembertian (deSitter4Metric 1)
        (fun q => witnessNonzeroField (event4ToCoordinates.symm q))
        (event4ToCoordinates witnessTip) -
      PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric 1)
        (event4ToCoordinates witnessTip) / 2 * witnessNonzeroField witnessTip = -(4 : ℝ) := by
    rw [hbox, hR1, hφx]; norm_num
  obtain ⟨_, _, _, _, _, hdiv, hcrit, hmean⟩ :=
    smearedSprinkledOperator4_const_one_lower_threshold hx hpx
  have h58_bounds : 58 < smearingLengthScale (3 / 5) planckLengthSI hubbleRadiusSI ∧
      smearingLengthScale (3 / 5) planckLengthSI hubbleRadiusSI < 59 := by
    set L5 := smearingLengthScale (3 / 5) planckLengthSI hubbleRadiusSI
    have hL5_pos : 0 < L5 := by
      dsimp only [L5, smearingLengthScale]
      exact mul_pos (Real.rpow_pos_of_pos hℓP _) (Real.rpow_pos_of_pos hRH _)
    have hpow5 : L5 ^ 5 = planckLengthSI ^ 2 * hubbleRadiusSI ^ 3 := by
      dsimp only [L5, smearingLengthScale]
      rw [mul_pow, ← Real.rpow_natCast (planckLengthSI ^ (1 - (3 / 5 : ℝ))) 5,
        ← Real.rpow_natCast (hubbleRadiusSI ^ (3 / 5 : ℝ)) 5,
        ← Real.rpow_mul hℓP.le, ← Real.rpow_mul hRH.le]
      norm_num
    constructor
    · refine lt_of_pow_lt_pow_left₀ 5 hL5_pos.le ?_
      rw [hpow5]; unfold planckLengthSI hubbleRadiusSI; norm_num
    · refine lt_of_pow_lt_pow_left₀ 5 (by norm_num : (0 : ℝ) ≤ 59) ?_
      rw [hpow5]; unfold planckLengthSI hubbleRadiusSI; norm_num
  have h671_bounds : 671000 < smearingLengthScale (2 / 3) planckLengthSI hubbleRadiusSI ∧
      smearingLengthScale (2 / 3) planckLengthSI hubbleRadiusSI < 672000 := by
    set L3 := smearingLengthScale (2 / 3) planckLengthSI hubbleRadiusSI
    have hL3_pos : 0 < L3 := by
      dsimp only [L3, smearingLengthScale]
      exact mul_pos (Real.rpow_pos_of_pos hℓP _) (Real.rpow_pos_of_pos hRH _)
    have hpow3 : L3 ^ 3 = planckLengthSI * hubbleRadiusSI ^ 2 := by
      dsimp only [L3, smearingLengthScale]
      rw [mul_pow, ← Real.rpow_natCast (planckLengthSI ^ (1 - (2 / 3 : ℝ))) 3,
        ← Real.rpow_natCast (hubbleRadiusSI ^ (2 / 3 : ℝ)) 3,
        ← Real.rpow_mul hℓP.le, ← Real.rpow_mul hRH.le]
      norm_num
    constructor
    · refine lt_of_pow_lt_pow_left₀ 3 hL3_pos.le ?_
      rw [hpow3]; unfold planckLengthSI hubbleRadiusSI; norm_num
    · refine lt_of_pow_lt_pow_left₀ 3 (by norm_num : (0 : ℝ) ≤ 672000) ?_
      rw [hpow3]; unfold planckLengthSI hubbleRadiusSI; norm_num
  have h10_lt : ∀ l_k : ℝ, planckLengthSI ≤ l_k →
      letI : IsFiniteMeasure
          ((deSitter4Measure (1 / hubbleRadiusSI)).restrict
            (openInterval witnessUprightPast witnessTip)) :=
        isFiniteMeasure_deSitter4Measure_openInterval (by unfold hubbleRadiusSI; positivity)
          (by norm_num [witnessTip])
      letI : NeZero
          ((deSitter4Measure (1 / hubbleRadiusSI)).restrict
            (openInterval witnessUprightPast witnessTip)) :=
        neZero_deSitter4Measure_openInterval (by unfold hubbleRadiusSI; positivity)
          (by norm_num [witnessTip]) witness_upright_hypotheses.2.2
      Var[smearedSprinkledOperator4 (grainSprinklingDensity4 planckLengthSI : ℝ)
          ((planckLengthSI / l_k) ^ 4) (fun _ => (1 : ℝ)) witnessTip;
        finiteVolumeLaw (grainSprinklingDensity4 planckLengthSI)
          ((deSitter4Measure (1 / hubbleRadiusSI)).restrict
            (openInterval witnessUprightPast witnessTip))] ≤ (6 / hubbleRadiusSI ^ 2) ^ 2 →
      (10 : ℝ) < l_k := by
    intro l_k hlk hvar
    have hlk0 : 0 < l_k := lt_of_lt_of_le hℓP hlk
    by_contra hle10
    have hlk10 : l_k ≤ 10 := le_of_not_gt hle10
    have hT_eq : (witnessTip.1 - witnessUprightPast.1) / (-witnessTip.1) = (1 : ℝ) := by
      norm_num [witnessTip, witnessUprightPast]
    have hd_eq : (-witnessTip.1)⁻¹ • (witnessUprightPast.2 - witnessTip.2) = (0 : Space3) := by
      simp [witnessTip, witnessUprightPast]
    obtain ⟨c₀, a₀, _, _, hwit, hlo_fn⟩ := exists_variance_const_one_lower_bound_local hx hpx
    obtain ⟨hC0_gt, hA0_le⟩ := hwit hT_eq hd_eq
    have hρ_eq : (grainSprinklingDensity4 planckLengthSI : ℝ) = 1 / planckLengthSI ^ 4 :=
      Real.coe_toNNReal _ (by positivity)
    have hε1 : (planckLengthSI / l_k) ^ 4 ≤ 1 :=
      pow_le_one₀ (by positivity) ((div_le_one hlk0).mpr hlk)
    have hscale : a₀ * (1 / hubbleRadiusSI) ^ 4 ≤
        (planckLengthSI / l_k) ^ 4 * (grainSprinklingDensity4 planckLengthSI : ℝ) := by
      rw [hρ_eq]
      have hprod : (planckLengthSI / l_k) ^ 4 * (1 / planckLengthSI ^ 4) = 1 / l_k ^ 4 := by
        field_simp [hℓP.ne', hlk0.ne']
      rw [hprod]
      have hlk4 : (1 / 10 ^ 4 : ℝ) ≤ 1 / l_k ^ 4 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hlk0.le hlk10 4)
      have hbig : (10 ^ 12 : ℝ) * (1 / hubbleRadiusSI) ^ 4 ≤ 1 / 10 ^ 4 := by
        unfold hubbleRadiusSI; norm_num
      have h1 := mul_le_mul_of_nonneg_right hA0_le (by positivity : 0 ≤ (1 / hubbleRadiusSI) ^ 4)
      linarith
    have hlo := hlo_fn (one_div_pos.mpr hRH) (grainSprinklingDensity4 planckLengthSI) hε1 hscale
    have htot := hlo.trans hvar
    have hdiv_R : c₀ *
        (smearingLengthScale (3 / 5) planckLengthSI hubbleRadiusSI / l_k) ^ 10 ≤ 36 := by
      have hid := (single_point_scaling_identities_local hℓP hRH hlk).1
      have h1 := div_le_div_of_nonneg_right htot (by positivity : 0 ≤ (1 / hubbleRadiusSI) ^ 4)
      rw [hρ_eq] at h1
      have hlhs : c₀ / (1 / hubbleRadiusSI) ^ 2 *
            (1 / planckLengthSI ^ 4 * ((planckLengthSI / l_k) ^ 4) ^ 2 *
              Real.sqrt ((planckLengthSI / l_k) ^ 4 * (1 / planckLengthSI ^ 4))) /
            (1 / hubbleRadiusSI) ^ 4 =
          c₀ *
            ((1 / (1 / hubbleRadiusSI) ^ 2 * (1 / planckLengthSI ^ 4 *
              ((planckLengthSI / l_k) ^ 4) ^ 2 *
              Real.sqrt ((planckLengthSI / l_k) ^ 4 * (1 / planckLengthSI ^ 4)))) /
              (1 / hubbleRadiusSI) ^ 4) := by ring
      have hrhs : (6 / hubbleRadiusSI ^ 2) ^ 2 / (1 / hubbleRadiusSI) ^ 4 = 36 := by
        field_simp [hRH.ne']; ring
      rw [hlhs, hid, hrhs] at h1; exact h1
    have hrat_gt : (58 / 10 : ℝ) < smearingLengthScale (3 / 5) planckLengthSI hubbleRadiusSI / l_k := by
      have h1 : (58 : ℝ) / 10 ≤ 58 / l_k :=
        div_le_div_of_nonneg_left (by norm_num) hlk0 hlk10
      have h2 : 58 / l_k < smearingLengthScale (3 / 5) planckLengthSI hubbleRadiusSI / l_k :=
        div_lt_div_of_pos_right h58_bounds.1 hlk0
      linarith
    have hpow_gt : (58 / 10 : ℝ) ^ 10 <
        (smearingLengthScale (3 / 5) planckLengthSI hubbleRadiusSI / l_k) ^ 10 :=
      pow_lt_pow_left₀ hrat_gt (by norm_num) (by norm_num)
    have hprod_gt : (1 / 10 ^ 6 : ℝ) * (58 / 10 : ℝ) ^ 10 <
        c₀ * (smearingLengthScale (3 / 5) planckLengthSI hubbleRadiusSI / l_k) ^ 10 :=
      mul_lt_mul'' hC0_gt hpow_gt (by positivity) (by positivity)
    have hnum : (36 : ℝ) < (1 / 10 ^ 6 : ℝ) * (58 / 10 : ℝ) ^ 10 := by norm_num
    linarith
  refine ⟨⟨hℓP, hRH⟩, ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_, ?_, ?_, h58_bounds, h671_bounds,
    h10_lt⟩
  · simpa only [hL4] using h58_lim.2.1
  · intro δ hδ; simpa only [hL4] using h58_lim.2.2.1 δ hδ
  · exact hdiv one_pos (by norm_num) (by norm_num)
  · exact (hcrit one_pos).2.1
  · have hm := hmean one_pos (by norm_num : (0 : ℝ) ≤ 3 / 5) (by norm_num : (3 / 5 : ℝ) < 1)
    rw [hR1] at hm; simpa only [show -(12 * (1 : ℝ) ^ 2 / 2) = -(6 : ℝ) by norm_num] using hm
  · exact oversmeared_inv_density_biased_prob_dev_tendsto_one.2.2

assert_pure_kernel smearedVarBound4Sharp
assert_pure_kernel smearingLengthScale
assert_pure_kernel grainSprinklingDensity4
assert_pure_kernel multiSetAverage4
assert_pure_kernel planckLengthSI
assert_pure_kernel hubbleRadiusSI

assert_no_sorry variance_smearedSprinkledOperator4_sharp_le
assert_pure_kernel variance_smearedSprinkledOperator4_sharp_le
set_option maxHeartbeats 2000000 in
assert_statement_coupled variance_smearedSprinkledOperator4_sharp_le
  [smearedSprinkledOperator4, finiteVolumeLaw, deSitter4Measure, openInterval,
    smearedVarBound4Sharp]

assert_no_sorry smearedSprinkledOperator4_above_threeFifths_limit
assert_pure_kernel smearedSprinkledOperator4_above_threeFifths_limit
set_option maxHeartbeats 2000000 in
assert_statement_coupled smearedSprinkledOperator4_above_threeFifths_limit
  [smearedSprinkledOperator4, finiteVolumeLaw, deSitter4Measure, openInterval,
    PhysProof.CurvedFieldConservation.covariantDalembertian,
    PhysProof.CoordinateCurvature.scalarCurvature, deSitter4Metric]

assert_no_sorry smearedSprinkledOperator4_const_one_lower_threshold
assert_pure_kernel smearedSprinkledOperator4_const_one_lower_threshold
set_option maxHeartbeats 2000000 in
assert_statement_coupled smearedSprinkledOperator4_const_one_lower_threshold
  [smearedSprinkledOperator4, finiteVolumeLaw, deSitter4Measure, openInterval,
    PhysProof.CoordinateCurvature.scalarCurvature, deSitter4Metric]

assert_no_sorry single_point_smearing_length_threshold
assert_pure_kernel single_point_smearing_length_threshold
set_option maxHeartbeats 2000000 in
assert_statement_coupled single_point_smearing_length_threshold
  [smearingLengthScale, smearedSprinkledOperator4, grainSprinklingDensity4,
    finiteVolumeLaw, deSitter4Measure, openInterval, multiSetAverage4]

assert_no_sorry witness_single_set_smearing_threshold
assert_pure_kernel witness_single_set_smearing_threshold
set_option maxHeartbeats 2000000 in
assert_statement_coupled witness_single_set_smearing_threshold
  [planckLengthSI, hubbleRadiusSI, smearedSprinkledOperator4, witnessNonzeroField,
    witnessTip, witnessUprightPast, finiteVolumeLaw, deSitter4Measure, openInterval,
    smearingLengthScale, grainSprinklingDensity4]

end PhysProof.Pregeometry.SingleSetSmearingThreshold
