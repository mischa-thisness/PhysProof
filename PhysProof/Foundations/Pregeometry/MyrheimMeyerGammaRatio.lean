import PhysProof.Foundations.Pregeometry.MyrheimMeyerStrongLaw
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Convex.Deriv

/-! The explicit Gamma dimension ratio — This file studies the actual Gamma expression on dimensions at least two. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PhysProof.MyrheimMeyerGammaRatio

def ratio (d : ℝ) : ℝ :=
  Real.Gamma (d+1)*Real.Gamma (d/2)/(4*Real.Gamma (3*d/2))

def gammaLog (x : ℝ) : ℝ := Real.log (Real.Gamma x)

theorem gammaLog_differentiable {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ gammaLog x := by
  apply DifferentiableAt.log _ (Real.Gamma_pos_of_pos hx).ne'
  apply Real.differentiableAt_Gamma
  intro m
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  linarith

theorem gammaLog_recurrence {x : ℝ} (hx : 0 < x) :
    gammaLog (x+1) = Real.log x + gammaLog x := by
  unfold gammaLog
  rw [Real.Gamma_add_one hx.ne',Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne']

theorem gammaLog_deriv_recurrence {x : ℝ} (hx : 0 < x) :
    deriv gammaLog (x+1) = 1/x + deriv gammaLog x := by
  have he : (fun y => gammaLog (y+1)) =ᶠ[𝓝 x] (fun y => Real.log y + gammaLog y) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact gammaLog_recurrence hy
  have hl := (gammaLog_differentiable (by linarith : 0 < x+1)).hasDerivAt.comp x
    ((hasDerivAt_id x).add_const 1)
  have hr := (Real.hasDerivAt_log hx.ne').add (gammaLog_differentiable hx).hasDerivAt
  have h := (hl.congr_of_eventuallyEq he.symm).unique hr
  simpa only [mul_one,one_div] using h

theorem gammaLog_deriv_monotone : MonotoneOn (deriv gammaLog) (Ioi 0) :=
  Real.convexOn_log_Gamma.monotoneOn_deriv (fun _ hx => gammaLog_differentiable hx)

def logRatio (d : ℝ) : ℝ :=
  gammaLog (d+1) + gammaLog (d/2) - gammaLog (3*d/2) - Real.log 4

def logSlope (d : ℝ) : ℝ :=
  deriv gammaLog (d+1) + deriv gammaLog (d/2)/2 - (3/2)*deriv gammaLog (3*d/2)

theorem logRatio_hasDeriv {d : ℝ} (hd : 0 < d) :
    HasDerivAt logRatio (logSlope d) d := by
  have h1 := (gammaLog_differentiable (by linarith : 0 < d+1)).hasDerivAt.comp d
    ((hasDerivAt_id d).add_const 1)
  have h2 := (gammaLog_differentiable (by linarith : 0 < d/2)).hasDerivAt.comp d
    ((hasDerivAt_id d).div_const 2)
  have h3 := (gammaLog_differentiable (by linarith : 0 < 3*d/2)).hasDerivAt.comp d
    (((hasDerivAt_id d).const_mul 3).div_const 2)
  convert! ((h1.add h2).sub h3).sub_const (Real.log 4) using 1
  dsimp [logSlope]
  ring

theorem logSlope_le {d : ℝ} (hd : 2 ≤ d) : logSlope d ≤ -1/d := by
  have hd0 : 0 < d := by linarith
  have h1 : deriv gammaLog (d + 1) ≤ deriv gammaLog (3 * d / 2) :=
    gammaLog_deriv_monotone (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith))
      (by linarith)
  have h2 : deriv gammaLog (d / 2 + 1) ≤ deriv gammaLog (3 * d / 2) :=
    gammaLog_deriv_monotone (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith))
      (by linarith)
  rw [gammaLog_deriv_recurrence (by linarith : 0 < d/2)] at h2
  have hi : 1/(d/2) = 2/d := by field_simp
  rw [hi] at h2
  calc
    logSlope d ≤ -(2/d)/2 := by dsimp [logSlope]; linarith
    _ = -1/d := by ring

theorem ratio_pos {d : ℝ} (hd : 0 < d) : 0 < ratio d := by
  unfold ratio
  apply div_pos
  · exact mul_pos (Real.Gamma_pos_of_pos (by linarith))
      (Real.Gamma_pos_of_pos (by linarith))
  · exact mul_pos (by norm_num) (Real.Gamma_pos_of_pos (by linarith))

theorem ratio_eq_exp_logRatio {d : ℝ} (hd : 0 < d) : ratio d = Real.exp (logRatio d) := by
  unfold ratio logRatio gammaLog
  rw [Real.exp_sub,Real.exp_sub,Real.exp_add]
  rw [Real.exp_log (Real.Gamma_pos_of_pos (by linarith)),
    Real.exp_log (Real.Gamma_pos_of_pos (by linarith)),
    Real.exp_log (Real.Gamma_pos_of_pos (by linarith)),Real.exp_log (by norm_num : (0:ℝ) < 4)]
  ring

theorem ratio_hasDeriv {d : ℝ} (hd : 0 < d) :
    HasDerivAt ratio (ratio d * logSlope d) d := by
  rw [ratio_eq_exp_logRatio hd]
  have h := (logRatio_hasDeriv hd).exp
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hd] with x hx
  exact ratio_eq_exp_logRatio hx

theorem ratio_deriv_le {d : ℝ} (hd : 2 ≤ d) : deriv ratio d ≤ -ratio d/d := by
  have hd0 : 0 < d := by linarith
  rw [(ratio_hasDeriv hd0).deriv]
  calc
    ratio d * logSlope d ≤ ratio d * (-1/d) :=
      mul_le_mul_of_nonneg_left (logSlope_le hd) (ratio_pos hd0).le
    _ = -ratio d/d := by ring

theorem ratio_strictAnti : StrictAntiOn ratio (Ici 2) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici 2)
  · intro d hd
    have hd2 : 2 ≤ d := hd
    exact (ratio_hasDeriv (by linarith)).continuousAt.continuousWithinAt
  · intro d hd
    have hd2 : 2 ≤ d := interior_subset hd
    exact lt_of_le_of_lt (ratio_deriv_le hd2)
      (div_neg_of_neg_of_pos (neg_neg_of_pos (ratio_pos (by linarith))) (by linarith))

theorem ratio_two : ratio 2 = 1/4 := by
  norm_num [ratio,Real.Gamma_nat_eq_factorial]

theorem ratio_four : ratio 4 = 1/20 := by
  norm_num [ratio,Real.Gamma_nat_eq_factorial]

theorem dimension_mul_ratio_antitone : AntitoneOn (fun d => d*ratio d) (Ici 2) := by
  have hderiv (d : ℝ) (hd : 0 < d) :
      HasDerivAt (fun x => x*ratio x) (ratio d+d*(ratio d*logSlope d)) d := by
    convert! (hasDerivAt_id d).mul (ratio_hasDeriv hd) using 1
    simp only [id_eq,one_mul]
  apply antitoneOn_of_deriv_nonpos (convex_Ici 2)
  · intro d hd
    exact (hderiv d (by have := hd; change 2 ≤ d at this; linarith)).continuousAt.continuousWithinAt
  · intro d hd
    have hd2 : 2 ≤ d := interior_subset hd
    exact (hderiv d (by linarith)).differentiableAt.differentiableWithinAt
  · intro d hd
    have hd2 : 2 ≤ d := interior_subset hd
    have hd0 : 0 < d := by linarith
    rw [(hderiv d hd0).deriv]
    have h := mul_le_mul_of_nonneg_left (ratio_deriv_le hd2) hd0.le
    rw [(ratio_hasDeriv hd0).deriv] at h
    have he : d*(-ratio d/d) = -ratio d := by field_simp
    rw [he] at h
    linarith

theorem ratio_le_reciprocal {d : ℝ} (hd : 2 ≤ d) : ratio d ≤ 1/(2*d) := by
  have h := dimension_mul_ratio_antitone (show 2 ∈ Ici (2:ℝ) by simp) hd hd
  dsimp only at h
  rw [ratio_two] at h
  have hd0 : 0 < d := by linarith
  apply (le_div_iff₀ (by positivity : 0 < 2*d)).2
  nlinarith

theorem ratio_tendsto_zero : Tendsto ratio atTop (𝓝 0) := by
  apply squeeze_zero'
    (by filter_upwards [eventually_ge_atTop (2:ℝ)] with d hd; exact (ratio_pos (by linarith)).le)
    (by filter_upwards [eventually_ge_atTop (2:ℝ)] with d hd; exact ratio_le_reciprocal hd)
  have h : Tendsto (fun d : ℝ => (1/2)/d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  convert h using 1
  ext d
  ring

theorem existsUnique_dimension {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 1 / 4) :
    ∃! d : ℝ, 2 ≤ d ∧ ratio d = r := by
  have hev : ∀ᶠ d : ℝ in atTop, ratio d < r := ratio_tendsto_zero.eventually (gt_mem_nhds hr)
  obtain ⟨b,hb,hbr⟩ := ((eventually_ge_atTop (2:ℝ)).and hev).exists
  have hc : ContinuousOn ratio (Icc 2 b) := fun d hd =>
    (ratio_hasDeriv (by have := hd.1; linarith)).continuousAt.continuousWithinAt
  have hi := intermediate_value_Icc' hb hc
  have hm : r ∈ Icc (ratio b) (ratio 2) := ⟨hbr.le,by simpa [ratio_two] using hr2⟩
  obtain ⟨d,hd,hdr⟩ := hi hm
  refine ⟨d,⟨hd.1,hdr⟩,?_⟩
  intro e he
  exact ratio_strictAnti.injOn he.1 hd.1 (he.2.trans hdr.symm)

theorem ratio_four_ne_one_sixtieth : ratio 4 ≠ 1/60 := by rw [ratio_four]; norm_num

theorem ratio_image : ratio '' Ici 2 = Ioc 0 (1/4) := by
  ext r
  constructor
  · rintro ⟨d,hd,rfl⟩
    refine ⟨ratio_pos (by have := hd; change 2 ≤ d at this; linarith),?_⟩
    simpa [ratio_two] using ratio_strictAnti.antitoneOn (by simp : (2:ℝ) ∈ Ici 2) hd hd
  · intro hr
    obtain ⟨d,hd,_⟩ := existsUnique_dimension hr.1 hr.2
    exact ⟨d,hd.1,hd.2⟩

theorem ae_normalized_count_tendsto_ratio_two (D : MyrheimMeyerDiamondTransport.Diamond) :
    ∀ᵐ ω ∂Pregeometry.PoissonSpatial.placementLaw D.law,
      Tendsto (fun n => MyrheimMeyerStrongLaw.prefixCount n ω/(n:ℝ)^2)
        atTop (𝓝 (ratio 2)) := by
  rw [ratio_two]
  exact MyrheimMeyerStrongLaw.ae_normalized_count_tendsto D

theorem ratio_eq_quarter_iff {d : ℝ} (hd : 2 ≤ d) : ratio d = 1/4 ↔ d = 2 := by
  constructor
  · intro h
    exact ratio_strictAnti.injOn hd (by simp) (h.trans ratio_two.symm)
  · rintro rfl
    exact ratio_two

theorem ratio_eq_twentieth_iff {d : ℝ} (hd : 2 ≤ d) : ratio d = 1/20 ↔ d = 4 := by
  constructor
  · intro h
    exact ratio_strictAnti.injOn hd (by norm_num) (h.trans ratio_four.symm)
  · rintro rfl
    exact ratio_four

example : ratio 4 < ratio 2 := by rw [ratio_four,ratio_two]; norm_num
example : ¬ ∃ d : ℝ, 2 ≤ d ∧ ratio d = 0 := by
  rintro ⟨d,hd,he⟩
  have h := ratio_pos (by linarith : 0 < d)
  linarith

assert_pure_kernel ratio
assert_pure_kernel gammaLog
assert_pure_kernel gammaLog_differentiable
assert_pure_kernel gammaLog_recurrence
assert_pure_kernel gammaLog_deriv_recurrence
assert_pure_kernel gammaLog_deriv_monotone
assert_pure_kernel logRatio
assert_pure_kernel logSlope
assert_pure_kernel logRatio_hasDeriv
assert_pure_kernel logSlope_le
assert_pure_kernel ratio_pos
assert_pure_kernel ratio_eq_exp_logRatio
assert_pure_kernel ratio_hasDeriv
assert_pure_kernel ratio_deriv_le
assert_pure_kernel ratio_strictAnti
assert_pure_kernel ratio_two
assert_pure_kernel ratio_four
assert_pure_kernel dimension_mul_ratio_antitone
assert_pure_kernel ratio_le_reciprocal
assert_pure_kernel ratio_tendsto_zero
assert_pure_kernel existsUnique_dimension
assert_pure_kernel ratio_four_ne_one_sixtieth
assert_pure_kernel ratio_image
assert_pure_kernel ae_normalized_count_tendsto_ratio_two
assert_pure_kernel ratio_eq_quarter_iff
assert_pure_kernel ratio_eq_twentieth_iff
end PhysProof.MyrheimMeyerGammaRatio
