import PhysProof.Foundations.Pregeometry.ConformallyFlatDAlembertian
import PhysProof.Foundations.Pregeometry.ConformallyFlatLayerLimit
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Limit of the mean 2D Benincasa–Dowker operator for a factor `w` that is smooth and positive only near the diamond, with the de Sitter case `w = t⁻²`, `t < 0`, `R = 2`. Means on conformally flat 1+1D diamonds only, not single sprinklings. -/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal NNReal

namespace PhysProof.Pregeometry.ConformallyFlatDiamond

open MyrheimMeyerTwoDimensional MyrheimMeyerDiamondTransport
open ConformallyFlatLayer

theorem layerLimit : LayerLimit := by
  intro a φ ha hpos hφ
  have h := layerMean_tendsto ha hpos hφ
  convert h using 2
  ring

theorem expected_tipDAlembertian_tendsto_conformallyFlat2d (D : Diamond) {w φ : Event → ℝ}
    (hw : ContDiff ℝ ∞ w) (hpos : ∀ p, 0 < w p) (hφ : ContDiff ℝ ∞ φ) :
    Tendsto (fun density : ℝ≥0 =>
      ∫ ζ, tipDAlembertian D density φ ζ ∂curvedSprinkling D w hw.continuous hpos density)
      atTop (𝓝 (curvedBox w φ D.future - scalarCurvature w D.future / 2 * φ D.future)) :=
  expected_tipDAlembertian_tendsto_of_layerLimit layerLimit D hw hpos hφ

theorem minkBox_congr {φ ψ : Event → ℝ} {p : Event} (h : φ =ᶠ[𝓝 p] ψ) :
    minkBox φ p = minkBox ψ p := by
  have hd : ∀ v : Event, (fun q => fderiv ℝ φ q v) =ᶠ[𝓝 p] fun q => fderiv ℝ ψ q v := fun v => by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with q hq
    rw [hq]
  rw [minkBox, minkBox, (hd (1, 0)).fderiv_eq, (hd (0, 1)).fderiv_eq]

theorem scalarCurvature_congr {w v : Event → ℝ} {p : Event} (h : w =ᶠ[𝓝 p] v) :
    scalarCurvature w p = scalarCurvature v p := by
  have hl : (fun q => Real.log (w q)) =ᶠ[𝓝 p] fun q => Real.log (v q) := by
    filter_upwards [h] with q hq
    rw [hq]
  rw [scalarCurvature, scalarCurvature, curvedBox, curvedBox, minkBox_congr hl, h.eq_of_nhds]

theorem curvedVolume_congr (D : Diamond) {w v : Event → ℝ} (h : EqOn w v D.region) :
    curvedVolume D w = curvedVolume D v := by
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem D.region_measurable] with y hy
  rw [h hy]

theorem finiteVolumeLaw_congr {μ ν : Measure Event} [hμ : IsFiniteMeasure μ] [hμ0 : NeZero μ]
    [hν : IsFiniteMeasure ν] [hν0 : NeZero ν] (h : μ = ν) (density : ℝ≥0) :
    PoissonSpatial.finiteVolumeLaw density μ = PoissonSpatial.finiteVolumeLaw density ν := by
  subst h
  rfl

theorem exists_smooth_positive_extension {K O : Set Event} (hK : IsCompact K) (hO : IsOpen O)
    (hKO : K ⊆ O) {w : Event → ℝ} (hw : ContDiffOn ℝ ∞ w O) (hpos : ∀ p ∈ O, 0 < w p) :
    ∃ (v : Event → ℝ) (W : Set Event), ContDiff ℝ ∞ v ∧ (∀ p, 0 < v p) ∧
      IsOpen W ∧ K ⊆ W ∧ EqOn v w W := by
  obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between hK hO hKO
  obtain ⟨M, hM, hLM, hMO⟩ := exists_compact_between hL hO hLO
  obtain ⟨g, hgs, hg, hgr⟩ := isOpen_interior.exists_contDiff_support_eq (n := (⊤ : ℕ∞))
    (s := interior M)
  obtain ⟨h, hhs, hh, hhr⟩ := hL.isClosed.isOpen_compl.exists_contDiff_support_eq
    (n := (⊤ : ℕ∞))
  have hg0 : ∀ p, 0 ≤ g p := fun p => (hgr ⟨p, rfl⟩).1
  have hh0 : ∀ p, 0 ≤ h p := fun p => (hhr ⟨p, rfl⟩).1
  have hsum : ∀ p, 0 < g p + h p := fun p => by
    by_cases hp : p ∈ L
    · have h1 : g p ≠ 0 := by
        rw [← Function.mem_support, hgs]
        exact hLM hp
      have h2 := lt_of_le_of_ne (hg0 p) h1.symm
      linarith [hh0 p]
    · have h1 : h p ≠ 0 := by
        rw [← Function.mem_support, hhs]
        exact hp
      have h2 := lt_of_le_of_ne (hh0 p) h1.symm
      linarith [hg0 p]
  have hout : ∀ p, p ∉ M → g p = 0 := fun p hp => by
    by_contra h1
    have h2 : p ∈ Function.support g := h1
    rw [hgs] at h2
    exact hp (interior_subset h2)
  refine ⟨fun p => (g p * w p + h p) / (g p + h p), interior L, ?_, fun p => ?_,
    isOpen_interior, hKL, fun p hp => ?_⟩
  · refine ContDiff.div ?_ (hg.add hh) fun p => (hsum p).ne'
    refine ContDiff.add ?_ hh
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p ∈ O
    · exact hg.contDiffAt.mul (hw.contDiffAt (hO.mem_nhds hp))
    · have hpM : p ∉ M := fun h1 => hp (hMO h1)
      refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [hM.isClosed.isOpen_compl.mem_nhds hpM] with q hq
      rw [hout q hq, zero_mul]
  · refine div_pos ?_ (hsum p)
    by_cases hp : p ∈ O
    · by_cases hg1 : g p = 0
      · have h1 := hsum p
        rw [hg1, zero_add] at h1
        rw [hg1, zero_mul, zero_add]
        exact h1
      · have h2 := lt_of_le_of_ne (hg0 p) (Ne.symm hg1)
        exact add_pos_of_pos_of_nonneg (mul_pos h2 (hpos p hp)) (hh0 p)
    · have hg1 := hout p fun h1 => hp (hMO h1)
      have h1 := hsum p
      rw [hg1, zero_add] at h1
      rw [hg1, zero_mul, zero_add]
      exact h1
  · have h1 : h p = 0 := by
      by_contra h2
      have h3 : p ∈ Function.support h := h2
      rw [hhs] at h3
      exact h3 (interior_subset hp)
    have h2 := hsum p
    rw [h1, add_zero] at h2
    dsimp only
    rw [h1, add_zero, add_zero, mul_div_cancel_left₀ _ h2.ne']

theorem isFiniteMeasure_curvedVolume_of_near {D : Diamond} {O : Set Event} (hO : IsOpen O)
    (hDO : D.region ⊆ O) {w : Event → ℝ} (hw : ContDiffOn ℝ ∞ w O) (hpos : ∀ p ∈ O, 0 < w p) :
    IsFiniteMeasure (curvedVolume D w) := by
  obtain ⟨v, W, hv, -, -, hKW, hvw⟩ :=
    exists_smooth_positive_extension (isCompact_region D) hO hDO hw hpos
  rw [← curvedVolume_congr D (hvw.mono hKW)]
  exact isFiniteMeasure_curvedVolume D hv.continuous

theorem neZero_curvedVolume_of_near {D : Diamond} {O : Set Event} (hO : IsOpen O)
    (hDO : D.region ⊆ O) {w : Event → ℝ} (hw : ContDiffOn ℝ ∞ w O) (hpos : ∀ p ∈ O, 0 < w p) :
    NeZero (curvedVolume D w) := by
  obtain ⟨v, W, hv, hv0, -, hKW, hvw⟩ :=
    exists_smooth_positive_extension (isCompact_region D) hO hDO hw hpos
  rw [← curvedVolume_congr D (hvw.mono hKW)]
  exact ⟨curvedVolume_ne_zero D hv.continuous hv0⟩

theorem future_mem_region (D : Diamond) : D.future ∈ D.region := by
  have h1 := (D.place_precedes_iff (0, 0) (1, 1)).2 ⟨zero_le_one, zero_le_one⟩
  have h2 := (D.place_precedes_iff (1, 1) (1, 1)).2 ⟨le_rfl, le_rfl⟩
  rw [D.place_zero, D.place_one] at h1
  rw [D.place_one] at h2
  exact ⟨h1, h2⟩

theorem expected_tipDAlembertian_tendsto_near (D : Diamond)
    {O : Set Event} (hO : IsOpen O) (hDO : D.region ⊆ O) {w φ : Event → ℝ}
    (hw : ContDiffOn ℝ ∞ w O) (hpos : ∀ p ∈ O, 0 < w p) (hφ : ContDiff ℝ ∞ φ)
    [IsFiniteMeasure (curvedVolume D w)] [NeZero (curvedVolume D w)] :
    Tendsto (fun density : ℝ≥0 => ∫ ζ, tipDAlembertian D density φ ζ
        ∂PoissonSpatial.finiteVolumeLaw density (curvedVolume D w))
      atTop (𝓝 (curvedBox w φ D.future - scalarCurvature w D.future / 2 * φ D.future)) := by
  obtain ⟨v, W, hv, hv0, hW, hKW, hvw⟩ :=
    exists_smooth_positive_extension (isCompact_region D) hO hDO hw hpos
  have hnear : v =ᶠ[𝓝 D.future] w := by
    filter_upwards [hW.mem_nhds (hKW (future_mem_region D))] with q hq
    exact hvw hq
  have h := expected_tipDAlembertian_tendsto_conformallyFlat2d D hv hv0 hφ
  rw [scalarCurvature_congr hnear, curvedBox, hnear.eq_of_nhds] at h
  refine h.congr fun density => ?_
  haveI : IsFiniteMeasure (curvedVolume D v) := isFiniteMeasure_curvedVolume D hv.continuous
  haveI : NeZero (curvedVolume D v) := ⟨curvedVolume_ne_zero D hv.continuous hv0⟩
  have hm := finiteVolumeLaw_congr (curvedVolume_congr D (hvw.mono hKW)) density
  exact congrArg (fun P => ∫ ζ, tipDAlembertian D density φ ζ ∂P) hm

theorem deSitter_region_subset {D : Diamond} (hD : D.future.1 < 0) :
    D.region ⊆ {p : Event | p.1 < 0} := by
  intro p hp
  have h1 : |D.future.2 - p.2| ≤ D.future.1 - p.1 := hp.2
  have h2 := (abs_nonneg _).trans h1
  change p.1 < 0
  linarith

theorem contDiffOn_deSitterFactor : ContDiffOn ℝ ∞ deSitterFactor {p : Event | p.1 < 0} := by
  refine ContDiffOn.inv (contDiff_fst.pow 2).contDiffOn fun p hp => ?_
  have hp' : p.1 < 0 := hp
  exact pow_ne_zero 2 hp'.ne

theorem deSitterFactor_pos : ∀ p ∈ {p : Event | p.1 < 0}, 0 < deSitterFactor p := by
  intro p hp
  have hp' : p.1 < 0 := hp
  exact inv_pos.2 (by nlinarith)

def deSitterSprinkling (D : Diamond) (hD : D.future.1 < 0) (density : ℝ≥0) :
    Measure (ℕ × (ℕ → Event)) :=
  haveI : IsFiniteMeasure (curvedVolume D deSitterFactor) :=
    isFiniteMeasure_curvedVolume_of_near (isOpen_lt continuous_fst continuous_const)
      (deSitter_region_subset hD) contDiffOn_deSitterFactor deSitterFactor_pos
  haveI : NeZero (curvedVolume D deSitterFactor) :=
    neZero_curvedVolume_of_near (isOpen_lt continuous_fst continuous_const)
      (deSitter_region_subset hD) contDiffOn_deSitterFactor deSitterFactor_pos
  PoissonSpatial.finiteVolumeLaw density (curvedVolume D deSitterFactor)

theorem expected_tipDAlembertian_tendsto_deSitter2d {D : Diamond} (hD : D.future.1 < 0)
    {φ : Event → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Tendsto (fun density : ℝ≥0 =>
      ∫ ζ, tipDAlembertian D density φ ζ ∂deSitterSprinkling D hD density)
      atTop (𝓝 (D.future.1 ^ 2 * minkBox φ D.future - φ D.future)) := by
  haveI : IsFiniteMeasure (curvedVolume D deSitterFactor) :=
    isFiniteMeasure_curvedVolume_of_near (isOpen_lt continuous_fst continuous_const)
      (deSitter_region_subset hD) contDiffOn_deSitterFactor deSitterFactor_pos
  haveI : NeZero (curvedVolume D deSitterFactor) :=
    neZero_curvedVolume_of_near (isOpen_lt continuous_fst continuous_const)
      (deSitter_region_subset hD) contDiffOn_deSitterFactor deSitterFactor_pos
  have h := expected_tipDAlembertian_tendsto_near D
    (isOpen_lt continuous_fst continuous_const) (deSitter_region_subset hD)
    contDiffOn_deSitterFactor deSitterFactor_pos hφ
  have hv : curvedBox deSitterFactor φ D.future -
      scalarCurvature deSitterFactor D.future / 2 * φ D.future =
      D.future.1 ^ 2 * minkBox φ D.future - φ D.future := by
    rw [scalarCurvature_deSitter hD, curvedBox, deSitterFactor, inv_inv]
    ring
  rw [hv] at h
  exact h

theorem expected_tipDAlembertian_one_tendsto_deSitter2d {D : Diamond} (hD : D.future.1 < 0) :
    Tendsto (fun density : ℝ≥0 =>
      ∫ ζ, tipDAlembertian D density (fun _ => 1) ζ ∂deSitterSprinkling D hD density)
      atTop (𝓝 (-1)) := by
  have h := expected_tipDAlembertian_tendsto_deSitter2d hD (φ := fun _ => 1) contDiff_const
  simpa [minkBox] using h

assert_no_sorry expected_tipDAlembertian_tendsto_conformallyFlat2d
assert_no_sorry expected_tipDAlembertian_tendsto_near
assert_no_sorry expected_tipDAlembertian_tendsto_deSitter2d
assert_pure_kernel expected_tipDAlembertian_tendsto_conformallyFlat2d
assert_pure_kernel expected_tipDAlembertian_tendsto_near
assert_pure_kernel expected_tipDAlembertian_tendsto_deSitter2d

end PhysProof.Pregeometry.ConformallyFlatDiamond
