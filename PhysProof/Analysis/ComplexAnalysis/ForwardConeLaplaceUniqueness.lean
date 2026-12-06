import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.PathConnected
import PhysProof.Analysis.ComplexAnalysis.ForwardConeLaplace
import PhysProof.Analysis.Measure.GaussianCylindrical
import PhysProof.Util.AssertPureKernel

/-! Forward-cone Laplace transforms determine the measure — `ForwardConeLaplace` builds, for a finite positive measure `μ` on `ℝ⁴` carried by the closed forward cone `V̄⁺`. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace PhysProof.ForwardConeLaplaceUniqueness

open PhysProof.ForwardConeLaplace

theorem coneLaplace_realPoint_eq_dotProduct (μ : Measure (Fin 4 → ℝ)) (x : Fin 4 → ℝ) :
    coneLaplace μ (realPoint x) =
      ∫ q, Complex.exp (Complex.I * ((x ⬝ᵥ q : ℝ) : ℂ)) ∂μ := by
  unfold coneLaplace
  congr 1
  funext q
  simp only [phase, realPoint, dotProduct]
  congr 2
  push_cast
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem approach_timeDir_mem_forwardTube {ε : ℝ} (hε : 0 < ε) (x : Fin 4 → ℝ) :
    approach timeDir ε x ∈ forwardTube := by
  rw [mem_forwardTube_iff, imPart_approach, margin, spatialNorm]
  simp [timeDir, hε]

theorem measure_eq_of_eq_on_approach {μ ν : Measure (Fin 4 → ℝ)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ q ∂μ, q ∈ closedForwardCone) (hν : ∀ᵐ q ∂ν, q ∈ closedForwardCone)
    (h : ∀ (x : Fin 4 → ℝ) (ε : ℝ), 0 < ε →
      coneLaplace μ (approach timeDir ε x) = coneLaplace ν (approach timeDir ε x)) :
    μ = ν := by
  refine GaussianCylindrical.measure_ext_of_dotProduct μ ν fun t => ?_
  rw [← coneLaplace_realPoint_eq_dotProduct, ← coneLaplace_realPoint_eq_dotProduct]
  have h1 := (tendsto_coneLaplace_approach μ hμ timeDir_mem t).mono_left
    (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have h2 := (tendsto_coneLaplace_approach ν hν timeDir_mem t).mono_left
    (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have h3 : Tendsto (fun ε => coneLaplace μ (approach timeDir ε t)) (𝓝[>] 0)
      (𝓝 (coneLaplace ν (realPoint t))) :=
    h2.congr' (eventually_nhdsWithin_of_forall fun ε hε => (h t ε hε).symm)
  exact tendsto_nhds_unique h1 h3

theorem measure_eq_of_coneLaplace_eqOn_forwardTube {μ ν : Measure (Fin 4 → ℝ)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ q ∂μ, q ∈ closedForwardCone) (hν : ∀ᵐ q ∂ν, q ∈ closedForwardCone)
    (h : EqOn (coneLaplace μ) (coneLaplace ν) forwardTube) : μ = ν :=
  measure_eq_of_eq_on_approach hμ hν fun x _ hε => h (approach_timeDir_mem_forwardTube hε x)

theorem eqOn_of_eventually_eq_along {f g : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) (hU : IsPreconnected U)
    {w₀ d : ℂ} (hw₀ : w₀ ∈ U) (hd : d ≠ 0)
    (h : ∀ᶠ s : ℝ in 𝓝 0, f (w₀ + s * d) = g (w₀ + s * d)) : EqOn f g U := by
  refine hf.eqOn_of_preconnected_of_frequently_eq hg hU hw₀ ?_
  have hmap : Tendsto (fun s : ℝ => w₀ + s * d) (𝓝[≠] 0) (𝓝[≠] w₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Continuous (fun s : ℝ => w₀ + s * d) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun s hs => by simpa [hd] using hs
  exact hmap.frequently (h.filter_mono nhdsWithin_le_nhds).frequently

def euclideanPoint (y : Fin 4 → ℝ) : Fin 4 → ℂ := fun i => (y i : ℂ) * Complex.I

theorem imPart_euclideanPoint (y : Fin 4 → ℝ) : imPart (euclideanPoint y) = y := by
  ext i
  simp [imPart, euclideanPoint]

theorem euclideanPoint_mem_forwardTube_iff (y : Fin 4 → ℝ) :
    euclideanPoint y ∈ forwardTube ↔ 0 < y 0 ∧ minkowskiSq y < 0 := by
  rw [mem_forwardTube_iff, imPart_euclideanPoint, open_cone_iff]

theorem coneLaplace_euclideanPoint (μ : Measure (Fin 4 → ℝ)) (y : Fin 4 → ℝ) :
    coneLaplace μ (euclideanPoint y) = ((∫ q, Real.exp (-∑ i, q i * y i) ∂μ : ℝ) : ℂ) := by
  rw [coneLaplace, ← integral_complex_ofReal]
  congr 1
  funext q
  rw [phase, Complex.ofReal_exp]
  congr 1
  simp only [euclideanPoint, Fin.sum_univ_four]
  push_cast
  linear_combination ((q 0 : ℂ) * y 0 + (q 1 : ℂ) * y 1 + (q 2 : ℂ) * y 2 + (q 3 : ℂ) * y 3) *
    Complex.I_sq

theorem imPart_line (y x : Fin 4 → ℝ) (w : ℂ) :
    imPart (euclideanPoint y + w • realPoint x) = y + w.im • x := by
  ext i
  simp [imPart, euclideanPoint, realPoint]

theorem coneLaplace_eqOn_forwardTube_of_euclidean {μ ν : Measure (Fin 4 → ℝ)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ q ∂μ, q ∈ closedForwardCone) (hν : ∀ᵐ q ∂ν, q ∈ closedForwardCone)
    (h : ∀ y : Fin 4 → ℝ, 0 < y 0 → minkowskiSq y < 0 →
      coneLaplace μ (euclideanPoint y) = coneLaplace ν (euclideanPoint y)) :
    EqOn (coneLaplace μ) (coneLaplace ν) forwardTube := by
  intro z hz
  set y := imPart z with hy_def
  set x : Fin 4 → ℝ := fun i => (z i).re with hx_def
  have hz_eq : euclideanPoint y + (1 : ℂ) • realPoint x = z := by
    ext i
    simp only [euclideanPoint, realPoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul,
      hy_def, hx_def, imPart]
    rw [add_comm]
    exact Complex.re_add_im (z i)
  have hy : 0 < margin y := (mem_forwardTube_iff z).1 hz
  have hopen : IsOpen {s : ℝ | 0 < margin (y + s • x)} :=
    isOpen_lt continuous_const (continuous_margin.comp (by fun_prop))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen 0 (by simpa using hy)
  set V : Set ℂ := Complex.imLm ⁻¹' Ioo (-δ) δ with hV_def
  have hVmem : ∀ w : ℂ, w ∈ V ↔ |w.im| < δ := by
    intro w
    simp [hV_def, abs_lt]
  have hVU : V ⊆ {w | euclideanPoint y + w • realPoint x ∈ forwardTube} := by
    intro w hw
    have hs : w.im ∈ Metric.ball (0 : ℝ) δ := by
      simpa [Real.dist_eq] using (hVmem w).1 hw
    show euclideanPoint y + w • realPoint x ∈ forwardTube
    rw [mem_forwardTube_iff, imPart_line]
    exact hball hs
  have hVc : IsPreconnected V :=
    ((convex_Ioo (-δ) δ).linear_preimage Complex.imLm).isPreconnected
  have h0 : (0 : ℂ) ∈ V := (hVmem 0).2 (by simpa using hδ)
  have h1 : (1 : ℂ) ∈ V := (hVmem 1).2 (by simpa using hδ)
  have hEq := eqOn_of_eventually_eq_along
    ((analyticOnNhd_coneLaplace_line μ hμ (euclideanPoint y) (realPoint x)).mono hVU)
    ((analyticOnNhd_coneLaplace_line ν hν (euclideanPoint y) (realPoint x)).mono hVU)
    hVc h0 Complex.I_ne_zero ?_ h1
  · rw [← hz_eq]
    exact hEq
  ·
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs
    have hpt : euclideanPoint y + ((0 : ℂ) + (s : ℂ) * Complex.I) • realPoint x =
        euclideanPoint (y + s • x) := by
      ext i
      simp only [euclideanPoint, realPoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_add]
      push_cast
      ring
    rw [hpt]
    have hm : 0 < margin (y + s • x) := hball hs
    exact h _ ((open_cone_iff _).2 hm).1 ((open_cone_iff _).2 hm).2

theorem measure_eq_of_euclideanLaplace_eq {μ ν : Measure (Fin 4 → ℝ)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ q ∂μ, q ∈ closedForwardCone) (hν : ∀ᵐ q ∂ν, q ∈ closedForwardCone)
    (h : ∀ y : Fin 4 → ℝ, 0 < y 0 → minkowskiSq y < 0 →
      coneLaplace μ (euclideanPoint y) = coneLaplace ν (euclideanPoint y)) :
    μ = ν :=
  measure_eq_of_coneLaplace_eqOn_forwardTube hμ hν
    (coneLaplace_eqOn_forwardTube_of_euclidean hμ hν h)

theorem measure_eq_of_realLaplace_eq {μ ν : Measure (Fin 4 → ℝ)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ q ∂μ, q ∈ closedForwardCone) (hν : ∀ᵐ q ∂ν, q ∈ closedForwardCone)
    (h : ∀ y : Fin 4 → ℝ, 0 < y 0 → minkowskiSq y < 0 →
      ∫ q, Real.exp (-∑ i, q i * y i) ∂μ = ∫ q, Real.exp (-∑ i, q i * y i) ∂ν) :
    μ = ν :=
  measure_eq_of_euclideanLaplace_eq hμ hν fun y h0 h1 => by
    rw [coneLaplace_euclideanPoint, coneLaplace_euclideanPoint, h y h0 h1]

theorem line_timeDir_eq_approach (x : Fin 4 → ℝ) (w : ℂ) :
    realPoint (Function.update x 0 0) + w • realPoint timeDir =
      approach timeDir w.im (Function.update x 0 w.re) := by
  ext i
  fin_cases i
  · simp [approach, realPoint, timeDir, Complex.re_add_im]
  · simp [approach, realPoint, timeDir]
  · simp [approach, realPoint, timeDir]
  · simp [approach, realPoint, timeDir]

theorem measure_eq_of_schwinger_eq {μ ν : Measure (Fin 4 → ℝ)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ q ∂μ, q ∈ closedForwardCone) (hν : ∀ᵐ q ∂ν, q ∈ closedForwardCone)
    (h : ∀ x : Fin 4 → ℝ, x 0 = 0 → ∀ τ : ℝ, 0 < τ →
      coneLaplace μ (approach timeDir τ x) = coneLaplace ν (approach timeDir τ x)) :
    μ = ν := by
  refine measure_eq_of_eq_on_approach hμ hν fun x ε hε => ?_
  set U : Set ℂ := {w | 0 < w.im} with hU_def
  have hUL : U ⊆
      {w | realPoint (Function.update x 0 0) + w • realPoint timeDir ∈ forwardTube} := by
    intro w hw
    show realPoint (Function.update x 0 0) + w • realPoint timeDir ∈ forwardTube
    rw [line_timeDir_eq_approach]
    exact approach_timeDir_mem_forwardTube hw _
  have hUc : IsPreconnected U := (convex_halfSpace_im_gt 0).isPreconnected
  have hI : Complex.I ∈ U := by simp [hU_def]
  have hEq := eqOn_of_eventually_eq_along
    ((analyticOnNhd_coneLaplace_line μ hμ (realPoint (Function.update x 0 0))
      (realPoint timeDir)).mono hUL)
    ((analyticOnNhd_coneLaplace_line ν hν (realPoint (Function.update x 0 0))
      (realPoint timeDir)).mono hUL)
    hUc hI Complex.I_ne_zero ?_
    (show ((x 0 : ℂ) + ε * Complex.I) ∈ U by simpa [hU_def] using hε)
  · have h1 := line_timeDir_eq_approach x ((x 0 : ℂ) + ε * Complex.I)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.mul_im] at h1
    simp only [mul_zero, sub_zero, mul_one, add_zero, zero_add, Function.update_eq_self] at h1
    rw [← h1]
    exact hEq
  ·
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with s hs
    have hs' : 0 < 1 + s := by
      have := abs_lt.1 (by simpa [Real.dist_eq] using hs : |s| < 1)
      linarith
    have h1 := line_timeDir_eq_approach x (Complex.I + (s : ℂ) * Complex.I)
    have hre : (Complex.I + (s : ℂ) * Complex.I).re = 0 := by simp
    have him : (Complex.I + (s : ℂ) * Complex.I).im = 1 + s := by simp
    rw [hre, him] at h1
    show coneLaplace μ _ = coneLaplace ν _
    rw [h1]
    exact h _ (by simp) _ hs'

def tiltedMomentum : Fin 4 → ℝ := ![1, 1 / 2, 0, 0]

theorem tiltedMomentum_mem : tiltedMomentum ∈ closedForwardCone := by
  refine ⟨by simp [tiltedMomentum], ?_⟩
  simp [tiltedMomentum, minkowskiSq]
  norm_num

theorem timeDir_ne_tiltedMomentum : timeDir ≠ tiltedMomentum := by
  intro h
  have := congrFun h 1
  simp [timeDir, tiltedMomentum] at this

theorem dirac_timeDir_ne_dirac_tiltedMomentum :
    Measure.dirac timeDir ≠ Measure.dirac tiltedMomentum := by
  intro h
  have := congrArg (fun m : Measure (Fin 4 → ℝ) => m {timeDir}) h
  simp [Measure.dirac_apply' _ (measurableSet_singleton _), timeDir_ne_tiltedMomentum.symm]
    at this

theorem coneLaplace_timeAxis_eq (τ : ℝ) :
    coneLaplace (Measure.dirac timeDir) (euclideanPoint (τ • timeDir)) =
      coneLaplace (Measure.dirac tiltedMomentum) (euclideanPoint (τ • timeDir)) := by
  rw [coneLaplace_dirac, coneLaplace_dirac, phase, phase]
  simp [euclideanPoint, timeDir, tiltedMomentum, Fin.sum_univ_four]

theorem timeAxis_uniqueness_false :
    ¬ ∀ (μ ν : Measure (Fin 4 → ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      (∀ᵐ q ∂μ, q ∈ closedForwardCone) → (∀ᵐ q ∂ν, q ∈ closedForwardCone) →
      (∀ τ : ℝ, 0 < τ → coneLaplace μ (euclideanPoint (τ • timeDir)) =
        coneLaplace ν (euclideanPoint (τ • timeDir))) → μ = ν := by
  intro h
  exact dirac_timeDir_ne_dirac_tiltedMomentum
    (h _ _ (ae_dirac_mem timeDir_mem) (ae_dirac_mem tiltedMomentum_mem)
      fun τ _ => coneLaplace_timeAxis_eq τ)

theorem exists_euclidean_separating :
    ∃ y : Fin 4 → ℝ, 0 < y 0 ∧ minkowskiSq y < 0 ∧
      coneLaplace (Measure.dirac timeDir) (euclideanPoint y) ≠
        coneLaplace (Measure.dirac tiltedMomentum) (euclideanPoint y) := by
  by_contra hc
  push Not at hc
  exact dirac_timeDir_ne_dirac_tiltedMomentum
    (measure_eq_of_euclideanLaplace_eq (ae_dirac_mem timeDir_mem)
      (ae_dirac_mem tiltedMomentum_mem) hc)

def tiltedDirection : Fin 4 → ℝ := ![1, -1 / 2, 0, 0]

theorem tiltedDirection_mem : 0 < tiltedDirection 0 ∧ minkowskiSq tiltedDirection < 0 := by
  refine ⟨by simp [tiltedDirection], ?_⟩
  simp [tiltedDirection, minkowskiSq]
  norm_num

theorem euclidean_separating_values :
    coneLaplace (Measure.dirac timeDir) (euclideanPoint tiltedDirection) =
        (Real.exp (-1) : ℂ) ∧
      coneLaplace (Measure.dirac tiltedMomentum) (euclideanPoint tiltedDirection) =
        (Real.exp (-(3 / 4)) : ℂ) := by
  constructor
  · rw [coneLaplace_euclideanPoint]
    simp [integral_dirac, timeDir, tiltedDirection, Fin.sum_univ_four]
  · rw [coneLaplace_euclideanPoint]
    simp [integral_dirac, tiltedMomentum, tiltedDirection, Fin.sum_univ_four]
    norm_num

example : Real.exp (-1) ≠ Real.exp (-(3 / 4)) := by
  rw [Ne, Real.exp_eq_exp]
  norm_num

def pastHeavy : Measure (Fin 4 → ℝ) := heavyTail.map (fun q => -q)

instance isFiniteMeasure_pastHeavy : IsFiniteMeasure pastHeavy := by
  unfold pastHeavy
  infer_instance

theorem pastHeavy_univ : pastHeavy univ = 2 := by
  rw [pastHeavy, Measure.map_apply measurable_neg MeasurableSet.univ, preimage_univ,
    heavyTail_univ]

theorem phase_neg (q : Fin 4 → ℝ) (z : Fin 4 → ℂ) : phase (-q) z = phase q (-z) := by
  simp [phase]

theorem not_integrable_phase_neg_heavyTail {z : Fin 4 → ℂ} (hz : 0 < (z 0).im) :
    ¬ Integrable (fun q => phase q (-z)) heavyTail := by
  intro hi
  apply not_integrable_heavyTail_past (neg_neg_of_pos hz)
  refine hi.norm.mono' (continuous_phase_left _).aestronglyMeasurable ?_
  rw [heavyTail, Measure.ae_sum_iff]
  intro n
  refine Measure.ae_smul_measure ?_ _
  rw [ae_dirac_eq]
  refine Filter.eventually_pure.2 ?_
  rw [norm_phase, norm_phase]
  simp [heavyPoint, imPart, approach, timeDir, Fin.sum_univ_four]

theorem coneLaplace_pastHeavy_eq_zero {z : Fin 4 → ℂ} (hz : z ∈ forwardTube) :
    coneLaplace pastHeavy z = 0 := by
  rw [coneLaplace, pastHeavy, integral_map measurable_neg.aemeasurable
    (continuous_phase_left z).aestronglyMeasurable]
  simp_rw [phase_neg]
  exact integral_undef (not_integrable_phase_neg_heavyTail hz.1)

theorem support_hypothesis_load_bearing_uniqueness :
    ¬ ∀ (μ ν : Measure (Fin 4 → ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      (∀ᵐ q ∂μ, q ∈ closedForwardCone) →
      EqOn (coneLaplace μ) (coneLaplace ν) forwardTube → μ = ν := by
  intro h
  have hEq : EqOn (coneLaplace 0) (coneLaplace pastHeavy) forwardTube := fun z hz => by
    rw [coneLaplace_pastHeavy_eq_zero hz]
    simp [coneLaplace]
  have h0 := h 0 pastHeavy (by simp) hEq
  have := congrArg (fun m : Measure (Fin 4 → ℝ) => m univ) h0
  simp [pastHeavy_univ] at this

example (ν : Measure (Fin 4 → ℝ)) [IsFiniteMeasure ν] (hν : ∀ᵐ q ∂ν, q ∈ closedForwardCone)
    (h : ∀ y : Fin 4 → ℝ, 0 < y 0 → minkowskiSq y < 0 →
      ∫ q, Real.exp (-∑ i, q i * y i) ∂ν = Real.exp (-(y 0 + y 1))) :
    ν = Measure.dirac nullMomentum := by
  refine measure_eq_of_realLaplace_eq hν (ae_dirac_mem nullMomentum_mem.1) fun y h0 h1 => ?_
  rw [h y h0 h1, integral_dirac]
  simp [nullMomentum, Fin.sum_univ_four]

example : euclideanPoint timeDir ∈ forwardTube :=
  (euclideanPoint_mem_forwardTube_iff _).2 ⟨by simp [timeDir], by simp [timeDir, minkowskiSq]⟩

assert_pure_kernel coneLaplace_realPoint_eq_dotProduct
assert_pure_kernel approach_timeDir_mem_forwardTube
assert_pure_kernel measure_eq_of_eq_on_approach
assert_pure_kernel measure_eq_of_coneLaplace_eqOn_forwardTube
assert_pure_kernel eqOn_of_eventually_eq_along
assert_pure_kernel imPart_euclideanPoint
assert_pure_kernel euclideanPoint_mem_forwardTube_iff
assert_pure_kernel coneLaplace_euclideanPoint
assert_pure_kernel imPart_line
assert_pure_kernel coneLaplace_eqOn_forwardTube_of_euclidean
assert_pure_kernel measure_eq_of_euclideanLaplace_eq
assert_pure_kernel measure_eq_of_realLaplace_eq
assert_pure_kernel line_timeDir_eq_approach
assert_pure_kernel measure_eq_of_schwinger_eq
assert_pure_kernel tiltedMomentum_mem
assert_pure_kernel timeDir_ne_tiltedMomentum
assert_pure_kernel dirac_timeDir_ne_dirac_tiltedMomentum
assert_pure_kernel coneLaplace_timeAxis_eq
assert_pure_kernel timeAxis_uniqueness_false
assert_pure_kernel exists_euclidean_separating
assert_pure_kernel tiltedDirection_mem
assert_pure_kernel euclidean_separating_values
assert_pure_kernel pastHeavy_univ
assert_pure_kernel phase_neg
assert_pure_kernel not_integrable_phase_neg_heavyTail
assert_pure_kernel coneLaplace_pastHeavy_eq_zero
assert_pure_kernel support_hypothesis_load_bearing_uniqueness

end PhysProof.ForwardConeLaplaceUniqueness
