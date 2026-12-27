import PhysProof.Foundations.Pregeometry.FourDimensionalLayerKernel
import PhysProof.Foundations.Pregeometry.FourDimensionalPolar
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The integral over the past cone in flat 3+1D written as an average over directions of integrals in the two null coordinates `p = r - t`, `q = -r - t`. -/

noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace PhysProof.Pregeometry.FourDimensionalLayer

abbrev Mink4 := ℝ × Space3

def pastCone4 : Set Mink4 := {y | ‖y.2‖ ≤ -y.1}

theorem isClosed_pastCone4 : IsClosed pastCone4 :=
  isClosed_le (by fun_prop) (by fun_prop)

def nullPlane : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((-(1 / 2 : ℝ)) • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
    ((1 / 2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ))

theorem nullPlane_apply (x : ℝ × ℝ) :
    nullPlane x = (-(1 / 2) * (x.1 + x.2), 1 / 2 * (x.1 - x.2)) := rfl

theorem nullPlane_bijective : Function.Bijective nullPlane := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun y => (y.2 - y.1, -y.2 - y.1), ?_, ?_⟩
  · intro x
    rw [nullPlane_apply]
    ext <;> dsimp only <;> ring
  · intro y
    rw [nullPlane_apply]
    ext <;> dsimp only <;> ring

theorem abs_det_nullPlane : |nullPlane.det| = 1 / 2 := by
  let b := Module.Basis.finTwoProd ℝ
  have h : nullPlane.det = -(1 / 2) * -(1 / 2) - -(1 / 2) * (1 / 2) := by
    change LinearMap.det nullPlane.toLinearMap = _
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, nullPlane_apply, b,
      Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one,
      Module.Basis.coe_finTwoProd_repr]
    norm_num
  rw [h]
  norm_num

theorem integral_nullPlane (g : ℝ × ℝ → ℝ) :
    (∫ y, g y) = 1 / 2 * ∫ x, g (nullPlane x) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure volume volume
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    (f := (nullPlane : ℝ × ℝ → ℝ × ℝ)) (f' := fun _ => nullPlane)
    (fun _ _ => nullPlane.hasFDerivAt.hasFDerivWithinAt) nullPlane_bijective.injective.injOn g
  rw [image_univ, nullPlane_bijective.surjective.range_eq, setIntegral_univ,
    setIntegral_univ] at h
  rw [h, abs_det_nullPlane]
  simp only [smul_eq_mul, integral_const_mul]

def coneMap (ω : Space3) : (ℝ × ℝ) →L[ℝ] Mink4 :=
  ((-(1 / 2 : ℝ)) • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
    (((1 / 2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)).smulRight ω)

theorem coneMap_apply (ω : Space3) (x : ℝ × ℝ) :
    coneMap ω x = (-(1 / 2) * (x.1 + x.2), (1 / 2 * (x.1 - x.2)) • ω) := rfl

theorem cone_iff (x : ℝ × ℝ) :
    |1 / 2 * (x.1 - x.2)| ≤ -(-(1 / 2) * (x.1 + x.2)) ↔ 0 ≤ x.1 ∧ 0 ≤ x.2 := by
  rw [abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith

theorem direction_integral {F : Mink4 → ℝ} (hF : Continuous F) (hc : HasCompactSupport F) {R : ℝ}
    (hR : 0 ≤ R) (ω : Dir3)
    (hz : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → (R ≤ p ∨ R ≤ q) → F (coneMap ω (p, q)) = 0) :
    Integrable (fun r : ℝ => r ^ 2 * ∫ t : ℝ, pastCone4.indicator F (t, r • (ω : Space3))) ∧
    (∫ r : ℝ, r ^ 2 * ∫ t : ℝ, pastCone4.indicator F (t, r • (ω : Space3))) =
      1 / 8 * ∫ p in (0 : ℝ)..R, ∫ q in (0 : ℝ)..R, (p - q) ^ 2 * F (coneMap ω (p, q)) := by
  have hω : ‖(ω : Space3)‖ = 1 := by simpa using ω.property
  let e : ℝ × ℝ → Mink4 := fun x => (x.1, x.2 • (ω : Space3))
  have he : Continuous e := by fun_prop
  let g : ℝ × ℝ → ℝ := fun x => x.2 ^ 2 * pastCone4.indicator F (e x)
  let g0 : ℝ × ℝ → ℝ := fun x => x.2 ^ 2 * F (e x)
  have hg0 : Continuous g0 := (by fun_prop : Continuous fun x : ℝ × ℝ => x.2 ^ 2).mul (hF.comp he)
  have hcemb : IsClosedEmbedding e := by
    refine (Isometry.of_dist_eq fun x y => ?_).isClosedEmbedding
    rw [Prod.dist_eq, Prod.dist_eq]
    congr 1
    change dist (x.2 • (ω : Space3)) (y.2 • (ω : Space3)) = dist x.2 y.2
    rw [dist_eq_norm, ← sub_smul, norm_smul, hω, mul_one, dist_eq_norm]
  have hsup : HasCompactSupport g0 := (hc.comp_isClosedEmbedding hcemb).mul_left
  have hgi : Integrable g := by
    have hS : MeasurableSet (e ⁻¹' pastCone4) := he.measurable isClosed_pastCone4.measurableSet
    have hind : g = (e ⁻¹' pastCone4).indicator g0 := by
      funext x
      by_cases hx : e x ∈ pastCone4
      · rw [indicator_of_mem (show x ∈ e ⁻¹' pastCone4 from hx)]
        simp only [g, g0, indicator_of_mem hx]
      · rw [indicator_of_notMem (show x ∉ e ⁻¹' pastCone4 from hx)]
        simp only [g, indicator_of_notMem hx, mul_zero]
    rw [hind]
    exact (hg0.integrable_of_hasCompactSupport hsup).indicator hS
  have hrow : ∀ r : ℝ, (∫ t : ℝ, g (t, r)) =
      r ^ 2 * ∫ t : ℝ, pastCone4.indicator F (t, r • (ω : Space3)) := fun r =>
    integral_const_mul _ _
  have hgi' : Integrable g ((volume : Measure ℝ).prod volume) := hgi
  refine ⟨hgi'.integral_prod_right.congr (Eventually.of_forall hrow), ?_⟩
  have h1 : (∫ r : ℝ, r ^ 2 * ∫ t : ℝ, pastCone4.indicator F (t, r • (ω : Space3))) =
      ∫ x, g x := by
    rw [Measure.volume_eq_prod, integral_prod_symm g hgi']
    exact (integral_congr_ae (Eventually.of_forall hrow)).symm
  let s : Set (ℝ × ℝ) := Ioc 0 R ×ˢ Ioc 0 R
  let k : ℝ × ℝ → ℝ := fun x => 1 / 4 * ((x.1 - x.2) ^ 2 * F (coneMap ω x))
  have hk : Continuous k := by
    refine continuous_const.mul ((by fun_prop : Continuous fun x : ℝ × ℝ =>
      (x.1 - x.2) ^ 2).mul (hF.comp (coneMap ω).continuous))
  have hae : (fun x => g (nullPlane x)) =ᵐ[volume] s.indicator k := by
    have hn1 : ∀ᵐ x : ℝ × ℝ, x.1 ≠ 0 := by
      have h := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
        (ν := (volume : Measure ℝ))).ae (Measure.ae_ne volume (0 : ℝ))
      rwa [← Measure.volume_eq_prod] at h
    have hn2 : ∀ᵐ x : ℝ × ℝ, x.2 ≠ 0 := by
      have h := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))
        (ν := (volume : Measure ℝ))).ae (Measure.ae_ne volume (0 : ℝ))
      rwa [← Measure.volume_eq_prod] at h
    filter_upwards [hn1, hn2] with x h1 h2
    have hex : e (nullPlane x) = coneMap ω x := rfl
    have hmem : e (nullPlane x) ∈ pastCone4 ↔ 0 ≤ x.1 ∧ 0 ≤ x.2 := by
      rw [← cone_iff x]
      change ‖(1 / 2 * (x.1 - x.2)) • (ω : Space3)‖ ≤ _ ↔ _
      rw [norm_smul, hω, mul_one, Real.norm_eq_abs]
      rfl
    have hsq : (nullPlane x).2 ^ 2 = 1 / 4 * (x.1 - x.2) ^ 2 := by
      rw [nullPlane_apply]
      ring
    by_cases hx : 0 ≤ x.1 ∧ 0 ≤ x.2
    · have hval : g (nullPlane x) = k x := by
        have hi := indicator_of_mem (hmem.2 hx) F
        rw [hex] at hi
        simp only [g, k, hsq, hex, hi]
        ring
      by_cases hs : x ∈ s
      · rw [indicator_of_mem hs, hval]
      · rw [indicator_of_notMem hs, hval]
        have hor : R ≤ x.1 ∨ R ≤ x.2 := by
          by_contra hcon
          push Not at hcon
          exact hs ⟨⟨lt_of_le_of_ne hx.1 h1.symm, hcon.1.le⟩, ⟨lt_of_le_of_ne hx.2 h2.symm,
            hcon.2.le⟩⟩
        have h0 := hz x.1 x.2 hx.1 hx.2 hor
        simp only [k]
        rw [show F (coneMap ω x) = 0 from h0]
        ring
    · have hs : x ∉ s := fun hs => hx ⟨hs.1.1.le, hs.2.1.le⟩
      rw [indicator_of_notMem hs]
      simp only [g, indicator_of_notMem (fun h => hx (hmem.1 h)), mul_zero]
  have hks : IntegrableOn k s ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hk.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have h2 : (∫ x, s.indicator k x) = ∫ p in (0 : ℝ)..R, ∫ q in (0 : ℝ)..R, k (p, q) := by
    rw [integral_indicator (measurableSet_Ioc.prod measurableSet_Ioc), Measure.volume_eq_prod,
      setIntegral_prod k hks, intervalIntegral.integral_of_le hR]
    refine setIntegral_congr_fun measurableSet_Ioc fun p _ => ?_
    beta_reduce
    rw [intervalIntegral.integral_of_le hR]
  rw [h1, integral_nullPlane g, integral_congr_ae hae, h2]
  simp only [k, intervalIntegral.integral_const_mul]
  ring

theorem cone_integral {F : Mink4 → ℝ} (hF : Continuous F) (hc : HasCompactSupport F) {R : ℝ}
    (hR : 0 ≤ R)
    (hz : ∀ (ω : Dir3) (p q : ℝ), 0 ≤ p → 0 ≤ q → (R ≤ p ∨ R ≤ q) →
      F (coneMap ω (p, q)) = 0) :
    (∫ y in pastCone4, F y) = 1 / 16 * ∫ ω : Dir3, (∫ p in (0 : ℝ)..R, ∫ q in (0 : ℝ)..R,
      (p - q) ^ 2 * F (coneMap ω (p, q))) ∂dirLaw := by
  have hi : Integrable (pastCone4.indicator F) :=
    (hF.integrable_of_hasCompactSupport hc).indicator isClosed_pastCone4.measurableSet
  have hi' : Integrable (pastCone4.indicator F)
      ((volume : Measure ℝ).prod (volume : Measure Space3)) := hi
  have h := integral_polar_line (H := fun x => ∫ t : ℝ, pastCone4.indicator F (t, x))
    hi'.integral_prod_right fun ω => (direction_integral hF hc hR ω (hz ω)).1
  rw [← integral_indicator isClosed_pastCone4.measurableSet, Measure.volume_eq_prod,
    integral_prod_symm _ hi', h]
  have hω : ∀ ω : Dir3, (∫ r : ℝ, r ^ 2 * ∫ t : ℝ,
      pastCone4.indicator F (t, r • (ω : Space3))) =
      1 / 8 * ∫ p in (0 : ℝ)..R, ∫ q in (0 : ℝ)..R, (p - q) ^ 2 * F (coneMap ω (p, q)) :=
    fun ω => (direction_integral hF hc hR ω (hz ω)).2
  simp only [hω]
  rw [integral_const_mul]
  ring

end PhysProof.Pregeometry.FourDimensionalLayer
