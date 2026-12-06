import PhysProof.Geometry.FiberBundle.HolonomyRateSharp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! The cubic rate is refuted, not merely doubted — road-002 U6d — corrected the general-C1 identification from a K*eps^3 rate to o(eps^2). -/

namespace PhysProof
namespace UnitaryBundleLift
namespace Identification

open Set MeasureTheory

noncomputable def sqrtCap (t : ℝ) : ℝ := min (Real.sqrt t) 1

theorem sqrtCap_continuous : Continuous sqrtCap :=
  Real.continuous_sqrt.min continuous_const

theorem sqrtCap_nonneg (t : ℝ) : 0 ≤ sqrtCap t :=
  le_min (Real.sqrt_nonneg t) zero_le_one

theorem sqrtCap_le_one (t : ℝ) : sqrtCap t ≤ 1 := min_le_right _ _

@[simp] theorem sqrtCap_zero : sqrtCap 0 = 0 := by
  simp [sqrtCap]

noncomputable def sqrtPrim (u : ℝ) : ℝ := ∫ v in (0 : ℝ)..u, sqrtCap v

theorem sqrtCap_intervalIntegrable (a b : ℝ) :
    IntervalIntegrable sqrtCap volume a b :=
  sqrtCap_continuous.intervalIntegrable a b

@[simp] theorem sqrtPrim_zero : sqrtPrim 0 = 0 := by
  simp [sqrtPrim]

theorem hasDerivAt_sqrtPrim (u : ℝ) : HasDerivAt sqrtPrim (sqrtCap u) u :=
  intervalIntegral.integral_hasDerivAt_right (sqrtCap_intervalIntegrable 0 u)
    (sqrtCap_continuous.stronglyMeasurableAtFilter _ _)
    sqrtCap_continuous.continuousAt

theorem sqrtPrim_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ sqrtPrim u :=
  intervalIntegral.integral_nonneg hu (fun v _ => sqrtCap_nonneg v)

theorem sqrtPrim_le {u : ℝ} (hu : 0 ≤ u) : sqrtPrim u ≤ u := by
  have h : (∫ v in (0 : ℝ)..u, sqrtCap v) ≤ ∫ _v in (0 : ℝ)..u, (1 : ℝ) :=
    intervalIntegral.integral_mono_on hu (sqrtCap_intervalIntegrable 0 u)
      intervalIntegrable_const (fun v _ => sqrtCap_le_one v)
  simpa [sqrtPrim] using h

theorem sqrtPrim_ge {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ε * Real.sqrt ε / 4 ≤ sqrtPrim ε := by
  have hhalf : (0 : ℝ) ≤ ε / 2 := by linarith
  have hle : ε / 2 ≤ ε := by linarith
  have hsq1 : Real.sqrt ε ≤ 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hε1
  have hlow : ∀ v ∈ Icc (ε / 2) ε, Real.sqrt ε / 2 ≤ sqrtCap v := by
    intro v hv
    refine le_min ?_ (by linarith)
    have h1 : Real.sqrt (ε / 2) ≤ Real.sqrt v := Real.sqrt_le_sqrt hv.1
    have h2 : Real.sqrt ε / 2 ≤ Real.sqrt (ε / 2) := by
      have hb : Real.sqrt (ε / 2) ^ 2 = ε / 2 := Real.sq_sqrt (by linarith)
      have ha : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt (by linarith)
      nlinarith [Real.sqrt_nonneg ε, Real.sqrt_nonneg (ε / 2), ha, hb]
    linarith
  have hsplit : sqrtPrim ε = (∫ v in (0 : ℝ)..(ε / 2), sqrtCap v)
      + ∫ v in (ε / 2)..ε, sqrtCap v := by
    rw [sqrtPrim, intervalIntegral.integral_add_adjacent_intervals
      (sqrtCap_intervalIntegrable 0 (ε / 2)) (sqrtCap_intervalIntegrable (ε / 2) ε)]
  have hfirst : (0 : ℝ) ≤ ∫ v in (0 : ℝ)..(ε / 2), sqrtCap v :=
    intervalIntegral.integral_nonneg hhalf (fun v _ => sqrtCap_nonneg v)
  have hsecond : (ε - ε / 2) * Real.sqrt ε / 2 ≤ ∫ v in (ε / 2)..ε, sqrtCap v := by
    have h := intervalIntegral.integral_mono_on hle intervalIntegrable_const
      (sqrtCap_intervalIntegrable (ε / 2) ε) hlow
    simpa using h
  have harith : ε * Real.sqrt ε / 4 = (ε - ε / 2) * Real.sqrt ε / 2 := by ring
  rw [hsplit, harith]
  linarith

noncomputable def sqrtShear : PlanarConnectionC1 (Quaternion ℝ) where
  A₁ := fun _ _ => quatI
  A₂ := fun _ t => sqrtCap t • quatJ
  bd := 1
  bd₁ := by
    intro _ _
    rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one, norm_quatI]
  bd₂ := by
    intro _ t
    rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one, norm_smul, norm_quatJ,
      mul_one, Real.norm_eq_abs, abs_of_nonneg (sqrtCap_nonneg t)]
    exact sqrtCap_le_one t
  cont₁ := continuous_const
  cont₂ := by
    have : Continuous fun p : ℝ × ℝ => sqrtCap p.2 • quatJ :=
      (sqrtCap_continuous.comp continuous_snd).smul continuous_const
    convert this using 1 <;> rfl
  anti₁ := fun _ _ => star_quatI
  anti₂ := by
    intro _ t
    rw [star_smul, star_trivial, star_quatJ, smul_neg]
  d₁A₂ := fun _ _ => 0
  d₂A₁ := fun _ _ => 0
  hd₁A₂ := fun s t => hasDerivAt_const s (sqrtCap t • quatJ)
  hd₂A₁ := fun s t => hasDerivAt_const t quatI
  contd₁A₂ := continuous_const
  contd₂A₁ := continuous_const

@[simp] theorem sqrtShear_F_zero : sqrtShear.F 0 0 = 0 := by
  simp [sqrtShear, PlanarConnectionC1.F]

@[simp] theorem sqrtShear_bottom (σ : ℝ) :
    sqrtShear.toPlanarConnection.bottom σ = quatI := rfl

@[simp] theorem sqrtShear_top (T σ : ℝ) :
    sqrtShear.toPlanarConnection.top T σ = quatI := rfl

@[simp] theorem sqrtShear_right (S τ : ℝ) :
    sqrtShear.toPlanarConnection.right S τ = sqrtCap τ • quatJ := rfl

@[simp] theorem sqrtShear_left (τ : ℝ) :
    sqrtShear.toPlanarConnection.left τ = sqrtCap τ • quatJ := rfl

noncomputable def gI : ℝ → Quaternion ℝ := fun u => NormedSpace.exp (-(u • quatI))

noncomputable def gJ : ℝ → Quaternion ℝ :=
  fun u => NormedSpace.exp (-(sqrtPrim u • quatJ))

theorem gI_isEdgeTransport (ε : ℝ) :
    IsEdgeTransport sqrtShear.toPlanarConnection.bottom ε gI :=
  ⟨by simp [gI], fun t ht => by
    convert hasDerivWithinAt_exp_neg_smul quatI ε t ht using 1 <;> rfl⟩

theorem gI_isEdgeTransport_top (ε T : ℝ) :
    IsEdgeTransport (sqrtShear.toPlanarConnection.top T) ε gI :=
  ⟨by simp [gI], fun t ht => by
    convert hasDerivWithinAt_exp_neg_smul quatI ε t ht using 1 <;> rfl⟩

theorem commute_quatJ_exp (r : ℝ) :
    quatJ * NormedSpace.exp (-(r • quatJ)) = NormedSpace.exp (-(r • quatJ)) * quatJ :=
  ((Commute.refl quatJ).smul_right r).neg_right.exp_right.eq

theorem gJ_hasDerivAt (u : ℝ) :
    HasDerivAt gJ (-((sqrtCap u • quatJ) * gJ u)) u := by
  have hG : HasDerivAt (fun r : ℝ => NormedSpace.exp (-(r • quatJ)))
      (-(quatJ * NormedSpace.exp (-(sqrtPrim u • quatJ)))) (sqrtPrim u) := by
    have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-quatJ) (sqrtPrim u)
    have hfun : (fun r : ℝ => NormedSpace.exp (r • (-quatJ)))
        = fun r : ℝ => NormedSpace.exp (-(r • quatJ)) := by
      funext r; rw [smul_neg]
    rw [hfun] at h
    have hval : (-quatJ) * NormedSpace.exp (sqrtPrim u • (-quatJ))
        = -(quatJ * NormedSpace.exp (-(sqrtPrim u • quatJ))) := by
      rw [smul_neg, neg_mul]
    rwa [hval] at h
  have hcomp := hG.scomp u (hasDerivAt_sqrtPrim u)
  have hval : sqrtCap u • -(quatJ * NormedSpace.exp (-(sqrtPrim u • quatJ)))
      = -((sqrtCap u • quatJ) * gJ u) := by
    rw [smul_neg, smul_mul_assoc, gJ]
  rw [hval] at hcomp
  exact hcomp

theorem gJ_isEdgeTransport_right (ε S : ℝ) :
    IsEdgeTransport (sqrtShear.toPlanarConnection.right S) ε gJ :=
  ⟨by simp [gJ], fun t _ => by
    simpa using (gJ_hasDerivAt t).hasDerivWithinAt⟩

theorem gJ_isEdgeTransport_left (ε : ℝ) :
    IsEdgeTransport sqrtShear.toPlanarConnection.left ε gJ :=
  ⟨by simp [gJ], fun t _ => by
    simpa using (gJ_hasDerivAt t).hasDerivWithinAt⟩

theorem sqrtShear_plaquette (ε : ℝ) :
    star (gJ ε) * star (gI ε) * gJ ε * gI ε
      = rectHolonomy quatI quatJ ε (sqrtPrim ε) := by
  have hJ : star (gJ ε) = NormedSpace.exp (sqrtPrim ε • quatJ) := by
    rw [gJ, NormedSpace.star_exp, star_neg, star_smul, star_trivial, star_quatJ,
      smul_neg, neg_neg]
  have hI : star (gI ε) = NormedSpace.exp (ε • quatI) := by
    rw [gI, NormedSpace.star_exp, star_neg, star_smul, star_trivial, star_quatI,
      smul_neg, neg_neg]
  rw [hJ, hI, gJ, gI, rectHolonomy]

theorem sqrtShear_deviation (ε : ℝ) :
    ‖star (gJ ε) * star (gI ε) * gJ ε * gI ε - (1 - (ε ^ 2) • sqrtShear.F 0 0)‖
      = 2 * |Real.sin ε| * |Real.sin (sqrtPrim ε)| := by
  rw [sqrtShear_F_zero, smul_zero, sub_zero, sqrtShear_plaquette,
    norm_rectHolonomy_quat_sub_one]

private theorem one_le_pi_div_two : (1 : ℝ) ≤ Real.pi / 2 := by
  nlinarith [Real.pi_gt_three]

private theorem pi_sq_le_sixteen : Real.pi ^ 2 ≤ 16 := by
  nlinarith [Real.pi_le_four, Real.pi_pos]

theorem sqrtShear_deviation_lower {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ε ^ 2 * Real.sqrt ε / 8 ≤ 2 * |Real.sin ε| * |Real.sin (sqrtPrim ε)| := by
  have hP0 : 0 ≤ sqrtPrim ε := sqrtPrim_nonneg hε0.le
  have hPle : sqrtPrim ε ≤ ε := sqrtPrim_le hε0.le
  have hPpi : sqrtPrim ε ≤ Real.pi / 2 := hPle.trans (hε1.trans one_le_pi_div_two)
  have hεpi : ε ≤ Real.pi / 2 := hε1.trans one_le_pi_div_two
  have hsε : 2 / Real.pi * ε ≤ |Real.sin ε| :=
    (Real.mul_le_sin hε0.le hεpi).trans (le_abs_self _)
  have hsP : 2 / Real.pi * sqrtPrim ε ≤ |Real.sin (sqrtPrim ε)| :=
    (Real.mul_le_sin hP0 hPpi).trans (le_abs_self _)
  have hεnn : (0 : ℝ) ≤ 2 / Real.pi * ε := by positivity
  have hPnn : (0 : ℝ) ≤ 2 / Real.pi * sqrtPrim ε := by positivity
  have hprod : (2 / Real.pi * ε) * (2 / Real.pi * sqrtPrim ε)
      ≤ |Real.sin ε| * |Real.sin (sqrtPrim ε)| :=
    mul_le_mul hsε hsP hPnn (abs_nonneg _)
  have hpipos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hexp : (2 / Real.pi * ε) * (2 / Real.pi * sqrtPrim ε)
      = 4 / Real.pi ^ 2 * (ε * sqrtPrim ε) := by field_simp; ring
  rw [hexp] at hprod
  have hPge : ε * Real.sqrt ε / 4 ≤ sqrtPrim ε := sqrtPrim_ge hε0 hε1
  have hεsq : (0 : ℝ) ≤ ε := hε0.le
  have hstep : ε * (ε * Real.sqrt ε / 4) ≤ ε * sqrtPrim ε :=
    mul_le_mul_of_nonneg_left hPge hεsq
  have hpi2 : (0 : ℝ) < Real.pi ^ 2 := by positivity
  have hcoef : (1 : ℝ) / 16 ≤ 1 / Real.pi ^ 2 :=
    one_div_le_one_div_of_le hpi2 pi_sq_le_sixteen
  have hsqnn : (0 : ℝ) ≤ Real.sqrt ε := Real.sqrt_nonneg ε
  have hbase : (0 : ℝ) ≤ ε ^ 2 * Real.sqrt ε := by positivity
  have hfourpos : (0 : ℝ) ≤ 4 / Real.pi ^ 2 := by positivity
  calc ε ^ 2 * Real.sqrt ε / 8
      = 2 * ((1 / 16) * (ε ^ 2 * Real.sqrt ε)) := by ring
    _ ≤ 2 * ((1 / Real.pi ^ 2) * (ε ^ 2 * Real.sqrt ε)) := by
        have := mul_le_mul_of_nonneg_right hcoef hbase
        linarith
    _ = 2 * (4 / Real.pi ^ 2 * (ε * (ε * Real.sqrt ε / 4))) := by ring
    _ ≤ 2 * (4 / Real.pi ^ 2 * (ε * sqrtPrim ε)) := by
        have := mul_le_mul_of_nonneg_left hstep hfourpos
        linarith
    _ ≤ 2 * (|Real.sin ε| * |Real.sin (sqrtPrim ε)|) := by linarith
    _ = 2 * |Real.sin ε| * |Real.sin (sqrtPrim ε)| := by ring

theorem cubic_rate_refuted :
    ¬ ∃ K : ℝ, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
        ∀ gb gr gt gl : ℝ → Quaternion ℝ,
          IsEdgeTransport sqrtShear.toPlanarConnection.bottom ε gb →
          IsEdgeTransport (sqrtShear.toPlanarConnection.right ε) ε gr →
          IsEdgeTransport (sqrtShear.toPlanarConnection.top ε) ε gt →
          IsEdgeTransport sqrtShear.toPlanarConnection.left ε gl →
          ‖star (gl ε) * star (gt ε) * gr ε * gb ε
              - (1 - (ε ^ 2) • sqrtShear.F 0 0)‖ ≤ K * ε ^ 3 := by
  rintro ⟨K, hK⟩
  set c : ℝ := 8 * (|K| + 1) with hcdef
  have hcpos : 0 < c := by rw [hcdef]; positivity
  set ε : ℝ := 1 / (c ^ 2 + 1) with hεdef
  have hden : (0 : ℝ) < c ^ 2 + 1 := by positivity
  have hε0 : 0 < ε := by rw [hεdef]; positivity
  have hε1 : ε ≤ 1 := by
    rw [hεdef, div_le_one hden]; nlinarith [sq_nonneg c]
  have h := hK ε hε0.le hε1 gI gJ gI gJ (gI_isEdgeTransport ε)
    (gJ_isEdgeTransport_right ε ε) (gI_isEdgeTransport_top ε ε)
    (gJ_isEdgeTransport_left ε)
  rw [sqrtShear_deviation] at h
  have hlow := sqrtShear_deviation_lower hε0 hε1
  have hr : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε0.le
  have hrpos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
  have hpow : (0 : ℝ) < Real.sqrt ε ^ 5 := by positivity
  have hε2 : ε ^ 2 = Real.sqrt ε ^ 4 := by
    have hx : Real.sqrt ε ^ 4 = (Real.sqrt ε ^ 2) ^ 2 := by ring
    rw [hx, hr]
  have hε3 : ε ^ 3 = Real.sqrt ε ^ 6 := by
    have hx : Real.sqrt ε ^ 6 = (Real.sqrt ε ^ 2) ^ 3 := by ring
    rw [hx, hr]
  have hchain : ε ^ 2 * Real.sqrt ε / 8 ≤ K * ε ^ 3 := hlow.trans h
  rw [hε2, hε3] at hchain
  have hmul : Real.sqrt ε ^ 5 * (1 / 8) ≤ Real.sqrt ε ^ 5 * (K * Real.sqrt ε) := by
    calc Real.sqrt ε ^ 5 * (1 / 8) = Real.sqrt ε ^ 4 * Real.sqrt ε / 8 := by ring
      _ ≤ K * Real.sqrt ε ^ 6 := hchain
      _ = Real.sqrt ε ^ 5 * (K * Real.sqrt ε) := by ring
  have hKr : (1 : ℝ) / 8 ≤ K * Real.sqrt ε := le_of_mul_le_mul_left hmul hpow
  have hsmall : Real.sqrt ε ≤ 1 / c := by
    have hle : ε ≤ (1 / c) ^ 2 := by
      rw [hεdef, div_pow, one_pow]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    calc Real.sqrt ε ≤ Real.sqrt ((1 / c) ^ 2) := Real.sqrt_le_sqrt hle
      _ = 1 / c := Real.sqrt_sq (by positivity)
  have h1 : K * Real.sqrt ε ≤ |K| * Real.sqrt ε :=
    mul_le_mul_of_nonneg_right (le_abs_self K) hrpos.le
  have h2 : |K| * Real.sqrt ε ≤ |K| * (1 / c) :=
    mul_le_mul_of_nonneg_left hsmall (abs_nonneg K)
  have hval : 1 / 8 - |K| * (1 / c) = 1 / c := by
    rw [hcdef]; field_simp; ring
  have hcinv : (0 : ℝ) < 1 / c := by positivity
  linarith

theorem sqrtShear_generalC1Identification :
    GeneralC1Identification sqrtShear := by
  intro η hη
  refine ⟨min 1 ((η / 2) ^ 2), lt_min one_pos (by positivity), ?_⟩
  intro ε hε0 hεδ gb gr gt gl hgb hgr hgt hgl
  have hε1 : ε ≤ 1 := hεδ.trans (min_le_left _ _)
  have hεη : ε ≤ (η / 2) ^ 2 := hεδ.trans (min_le_right _ _)
  have huniq : star (gl ε) * star (gt ε) * gr ε * gb ε
      = star (gJ ε) * star (gI ε) * gJ ε * gI ε :=
    PlanarConnection.rectangleHolonomy_well_defined _ hε0 hε0
      hgb.1 hgb.2 hgr.1 hgr.2 hgt.1 hgt.2 hgl.1 hgl.2
      (gI_isEdgeTransport ε).1 (gI_isEdgeTransport ε).2
      (gJ_isEdgeTransport_right ε ε).1 (gJ_isEdgeTransport_right ε ε).2
      (gI_isEdgeTransport_top ε ε).1 (gI_isEdgeTransport_top ε ε).2
      (gJ_isEdgeTransport_left ε).1 (gJ_isEdgeTransport_left ε).2
  rw [huniq, sqrtShear_deviation]
  have hP0 : 0 ≤ sqrtPrim ε := sqrtPrim_nonneg hε0
  have hsε : |Real.sin ε| ≤ ε := by
    have := Real.abs_sin_le_abs (x := ε)
    rwa [abs_of_nonneg hε0] at this
  have hsP : |Real.sin (sqrtPrim ε)| ≤ sqrtPrim ε := by
    have := Real.abs_sin_le_abs (x := sqrtPrim ε)
    rwa [abs_of_nonneg hP0] at this
  have hPle : sqrtPrim ε ≤ ε * Real.sqrt ε := by
    have hmono : ∀ v ∈ Icc (0 : ℝ) ε, sqrtCap v ≤ Real.sqrt ε := fun v hv =>
      (min_le_left _ _).trans (Real.sqrt_le_sqrt hv.2)
    have h := intervalIntegral.integral_mono_on hε0 (sqrtCap_intervalIntegrable 0 ε)
      intervalIntegrable_const hmono
    simpa [sqrtPrim, mul_comm] using h
  have hsqnn : (0 : ℝ) ≤ Real.sqrt ε := Real.sqrt_nonneg ε
  have hsqη : Real.sqrt ε ≤ η / 2 := by
    calc Real.sqrt ε ≤ Real.sqrt ((η / 2) ^ 2) := Real.sqrt_le_sqrt hεη
      _ = η / 2 := Real.sqrt_sq (by positivity)
  calc 2 * |Real.sin ε| * |Real.sin (sqrtPrim ε)|
      ≤ 2 * ε * (ε * Real.sqrt ε) := by
        have h1 : |Real.sin (sqrtPrim ε)| ≤ ε * Real.sqrt ε := hsP.trans hPle
        nlinarith [abs_nonneg (Real.sin ε), abs_nonneg (Real.sin (sqrtPrim ε)),
          hsε, h1, mul_nonneg hε0 hsqnn]
    _ = (2 * Real.sqrt ε) * ε ^ 2 := by ring
    _ ≤ η * ε ^ 2 := by nlinarith [sq_nonneg ε, hsqη]

end Identification
end UnitaryBundleLift
end PhysProof

namespace PhysProof.UnitaryBundleLift.Identification
assert_no_sorry sqrtPrim_ge
assert_no_sorry sqrtShear_F_zero
assert_no_sorry gJ_hasDerivAt
assert_no_sorry sqrtShear_plaquette
assert_no_sorry sqrtShear_deviation_lower
assert_no_sorry cubic_rate_refuted
assert_no_sorry sqrtShear_generalC1Identification
end PhysProof.UnitaryBundleLift.Identification

namespace PhysProof.UnitaryBundleLift.Identification
assert_pure_kernel sqrtPrim_ge
assert_pure_kernel sqrtShear_F_zero
assert_pure_kernel gJ_hasDerivAt
assert_pure_kernel sqrtShear_plaquette
assert_pure_kernel sqrtShear_deviation_lower
assert_pure_kernel cubic_rate_refuted
assert_pure_kernel sqrtShear_generalC1Identification
end PhysProof.UnitaryBundleLift.Identification
