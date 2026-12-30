import PhysProof.Foundations.Pregeometry.ConformallyFlatHeadline
import PhysProof.Foundations.Metatheory.StatementCoupling

/-! Mean 2D Benincasa–Dowker action on a curved diamond — Mean tends to `1 + ∫ R dV / 4` as `ρ → ∞` for smooth positive `w`; mean only, fluctuations may be large, and in 2D `∫ R dV` is a boundary term containing no gravity. -/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal NNReal

namespace PhysProof.Pregeometry.CurvedDiamondMeanAction2D

open MyrheimMeyerTwoDimensional MyrheimMeyerDiamondTransport
open BenincasaDowkerTwoDimensionalLimit
open ConformallyFlatLayer ConformallyFlatDiamond

def diamondDensity (D : Diamond) (w : Event → ℝ) (q : ℝ × ℝ) : ℝ :=
  (volume : Measure Event).real D.region * w (D.place q)

def diamondBoxVol (a : ℝ × ℝ → ℝ) (u₁ v₁ u₂ v₂ : ℝ) : ℝ :=
  ∫ u in u₁..u₂, ∫ v in v₁..v₂, a (u, v)

def unitDiamond : Diamond where
  past := (0, 0)
  future := (1, 0)
  timelike := by
    change |(0 : ℝ) - 0| < 1 - 0
    norm_num

def deSitterDiamond : Diamond where
  past := (-3, 0)
  future := (-1, 0)
  timelike := by
    change |(0 : ℝ) - 0| < (-1 : ℝ) - (-3)
    norm_num

theorem deSitterDiamond_future_neg : deSitterDiamond.future.1 < 0 := by
  change (-1 : ℝ) < 0
  norm_num

def expBilinearFactor (p : Event) : ℝ :=
  Real.exp (Real.log 2 * (p.1 + p.2) * (p.1 - p.2))

theorem expBilinearFactor_continuous : Continuous expBilinearFactor := by
  unfold expBilinearFactor
  fun_prop

theorem expBilinearFactor_pos (p : Event) : 0 < expBilinearFactor p :=
  Real.exp_pos _

def interiorBumpFactor (p : Event) : ℝ :=
  Real.exp ((p.1 + p.2) * (1 - (p.1 + p.2)) * (p.1 - p.2) * (1 - (p.1 - p.2)))

theorem interiorBumpFactor_continuous : Continuous interiorBumpFactor := by
  unfold interiorBumpFactor
  fun_prop

theorem interiorBumpFactor_pos (p : Event) : 0 < interiorBumpFactor p :=
  Real.exp_pos _

theorem benincasaDowkerAction_two_eq_sprinkledAction (ζ : ℕ × (ℕ → Event)) {maxK : ℕ}
    (hmaxK : 2 ≤ maxK) :
    @benincasaDowkerAction (SprinkledPoint (sprinkledFinset ζ))
      (sprinkledPointCausalSet (sprinkledFinset ζ))
      (Classical.decEq _)
      (sprinkledPointFintype (sprinkledFinset ζ))
      (Classical.decRel _)
      2 maxK = sprinkledAction ζ := by
  sorry

theorem integrable_sprinkledAction_curved (D : Diamond) {w : Event → ℝ}
    (hw : Continuous w) (hpos : ∀ p, 0 < w p) (density : ℝ≥0) :
    Integrable sprinkledAction (curvedSprinkling D w hw hpos density) := by
  sorry

theorem expected_sprinkledAction_curved_eq_nullIntegral (D : Diamond) {w : Event → ℝ}
    (hw : Continuous w) (hpos : ∀ p, 0 < w p) (density : ℝ≥0) :
    (∫ ζ, sprinkledAction ζ ∂curvedSprinkling D w hw hpos density) =
      (density : ℝ) * (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, diamondDensity D w (u, v)) -
      2 * (density : ℝ) ^ 2 *
        ∫ u₂ in (0 : ℝ)..1, ∫ v₂ in (0 : ℝ)..1,
          ∫ u₁ in (0 : ℝ)..u₂, ∫ v₁ in (0 : ℝ)..v₂,
            diamondDensity D w (u₂, v₂) * diamondDensity D w (u₁, v₁) *
              layerK ((density : ℝ) * diamondBoxVol (diamondDensity D w) u₁ v₁ u₂ v₂) := by
  sorry

theorem expected_sprinkledAction_tendsto_conformallyFlat2d (D : Diamond) {w : Event → ℝ}
    (hw : ContDiff ℝ ∞ w) (hpos : ∀ p, 0 < w p) :
    Tendsto
      (fun density : ℝ≥0 =>
        ∫ ζ, sprinkledAction ζ ∂curvedSprinkling D w hw.continuous hpos density)
      atTop
      (𝓝 (1 + (1 / 4 : ℝ) * ∫ y, scalarCurvature w y ∂curvedVolume D w)) := by
  sorry

theorem expected_sprinkledAction_tendsto_near (D : Diamond)
    {O : Set Event} (hO : IsOpen O) (hDO : D.region ⊆ O) {w : Event → ℝ}
    (hw : ContDiffOn ℝ ∞ w O) (hpos : ∀ p ∈ O, 0 < w p)
    [IsFiniteMeasure (curvedVolume D w)] [NeZero (curvedVolume D w)] :
    Tendsto
      (fun density : ℝ≥0 =>
        ∫ ζ, sprinkledAction ζ ∂PoissonSpatial.finiteVolumeLaw density (curvedVolume D w))
      atTop
      (𝓝 (1 + (1 / 4 : ℝ) * ∫ y, scalarCurvature w y ∂curvedVolume D w)) := by
  sorry

theorem expected_benincasaDowkerAction_two_tendsto_near (D : Diamond)
    {O : Set Event} (hO : IsOpen O) (hDO : D.region ⊆ O) {w : Event → ℝ}
    (hw : ContDiffOn ℝ ∞ w O) (hpos : ∀ p ∈ O, 0 < w p)
    [IsFiniteMeasure (curvedVolume D w)] [NeZero (curvedVolume D w)]
    {maxK : ℕ} (hmaxK : 2 ≤ maxK) :
    Tendsto
      (fun density : ℝ≥0 =>
        ∫ ζ, @benincasaDowkerAction (SprinkledPoint (sprinkledFinset ζ))
            (sprinkledPointCausalSet (sprinkledFinset ζ))
            (Classical.decEq _)
            (sprinkledPointFintype (sprinkledFinset ζ))
            (Classical.decRel _)
            2 maxK
          ∂PoissonSpatial.finiteVolumeLaw density (curvedVolume D w))
      atTop
      (𝓝 (1 + (1 / 4 : ℝ) * ∫ y, scalarCurvature w y ∂curvedVolume D w)) := by
  sorry

theorem exp_half_integral_scalarCurvature_eq_corners (D : Diamond)
    {O : Set Event} (hO : IsOpen O) (hDO : D.region ⊆ O) {w : Event → ℝ}
    (hw : ContDiffOn ℝ ∞ w O) (hpos : ∀ p ∈ O, 0 < w p) :
    Real.exp ((∫ y, scalarCurvature w y ∂curvedVolume D w) / 2) *
      (w (D.place (1, 0)) * w (D.place (0, 1))) =
      w D.future * w D.past := by
  sorry

theorem integral_scalarCurvature_eq_corner_log (D : Diamond)
    {O : Set Event} (hO : IsOpen O) (hDO : D.region ⊆ O) {w : Event → ℝ}
    (hw : ContDiffOn ℝ ∞ w O) (hpos : ∀ p ∈ O, 0 < w p) :
    (0 < w D.future ∧ 0 < w D.past ∧
      0 < w (D.place (1, 0)) ∧ 0 < w (D.place (0, 1))) ∧
    (∫ y, scalarCurvature w y ∂curvedVolume D w) =
      2 * (Real.log (w D.future) + Real.log (w D.past) -
        Real.log (w (D.place (1, 0))) - Real.log (w (D.place (0, 1)))) := by
  sorry

theorem integral_scalarCurvature_eq_of_eq_corners (D : Diamond)
    {O : Set Event} (hO : IsOpen O) (hDO : D.region ⊆ O) {w₁ w₂ : Event → ℝ}
    (hw₁ : ContDiffOn ℝ ∞ w₁ O) (hpos₁ : ∀ p ∈ O, 0 < w₁ p)
    (hw₂ : ContDiffOn ℝ ∞ w₂ O) (hpos₂ : ∀ p ∈ O, 0 < w₂ p)
    (h_past : w₁ D.past = w₂ D.past)
    (h_future : w₁ D.future = w₂ D.future)
    (h_right : w₁ (D.place (1, 0)) = w₂ (D.place (1, 0)))
    (h_left : w₁ (D.place (0, 1)) = w₂ (D.place (0, 1))) :
    (∫ y, scalarCurvature w₁ y ∂curvedVolume D w₁) =
      ∫ y, scalarCurvature w₂ y ∂curvedVolume D w₂ := by
  sorry

theorem expected_sprinkledAction_same_limit_of_eq_corners (D : Diamond)
    {O : Set Event} (hO : IsOpen O) (hDO : D.region ⊆ O) {w₁ w₂ : Event → ℝ}
    (hw₁ : ContDiffOn ℝ ∞ w₁ O) (hpos₁ : ∀ p ∈ O, 0 < w₁ p)
    (hw₂ : ContDiffOn ℝ ∞ w₂ O) (hpos₂ : ∀ p ∈ O, 0 < w₂ p)
    [IsFiniteMeasure (curvedVolume D w₁)] [NeZero (curvedVolume D w₁)]
    [IsFiniteMeasure (curvedVolume D w₂)] [NeZero (curvedVolume D w₂)]
    (h_past : w₁ D.past = w₂ D.past)
    (h_future : w₁ D.future = w₂ D.future)
    (h_right : w₁ (D.place (1, 0)) = w₂ (D.place (1, 0)))
    (h_left : w₁ (D.place (0, 1)) = w₂ (D.place (0, 1))) :
    ∃ L : ℝ,
      Tendsto
        (fun density : ℝ≥0 =>
          ∫ ζ, sprinkledAction ζ ∂PoissonSpatial.finiteVolumeLaw density (curvedVolume D w₁))
        atTop (𝓝 L) ∧
      Tendsto
        (fun density : ℝ≥0 =>
          ∫ ζ, sprinkledAction ζ ∂PoissonSpatial.finiteVolumeLaw density (curvedVolume D w₂))
        atTop (𝓝 L) := by
  sorry

theorem expected_sprinkledAction_tendsto_flat2d (D : Diamond) :
    (∀ p, scalarCurvature (fun _ => 1) p = 0) ∧
    (∫ y, scalarCurvature (fun _ => 1) y ∂curvedVolume D (fun _ => 1)) = 0 ∧
    Tendsto
      (fun density : ℝ≥0 =>
        ∫ ζ, sprinkledAction ζ
          ∂curvedSprinkling D (fun _ => 1) continuous_const (fun _ => zero_lt_one) density)
      atTop (𝓝 1) := by
  sorry

theorem expected_sprinkledAction_tendsto_deSitter2d {D : Diamond} (hD : D.future.1 < 0) :
    Tendsto
      (fun density : ℝ≥0 =>
        ∫ ζ, sprinkledAction ζ ∂deSitterSprinkling D hD density)
      atTop
      (𝓝 (1 + (1 / 2 : ℝ) * (curvedVolume D deSitterFactor).real Set.univ)) := by
  sorry

theorem deSitter_curved_diamond_witness :
    (∀ p ∈ deSitterDiamond.region, scalarCurvature deSitterFactor p = 2) ∧
    (∫ y, scalarCurvature deSitterFactor y ∂curvedVolume deSitterDiamond deSitterFactor) =
      4 * Real.log (4 / 3) ∧
    0 < (∫ y, scalarCurvature deSitterFactor y ∂curvedVolume deSitterDiamond deSitterFactor) ∧
    Tendsto
      (fun density : ℝ≥0 =>
        ∫ ζ, sprinkledAction ζ
          ∂deSitterSprinkling deSitterDiamond deSitterDiamond_future_neg density)
      atTop (𝓝 (1 + Real.log (4 / 3))) ∧
    (1 : ℝ) < 1 + Real.log (4 / 3) := by
  sorry

theorem expBilinear_curved_diamond_witness :
    ContDiff ℝ ∞ expBilinearFactor ∧
    (∀ p, 0 < expBilinearFactor p) ∧
    scalarCurvature expBilinearFactor unitDiamond.past = 4 * Real.log 2 ∧
    0 < scalarCurvature expBilinearFactor unitDiamond.past ∧
    (∫ y, scalarCurvature expBilinearFactor y ∂curvedVolume unitDiamond expBilinearFactor) =
      2 * Real.log 2 ∧
    0 < (∫ y, scalarCurvature expBilinearFactor y ∂curvedVolume unitDiamond expBilinearFactor) ∧
    Tendsto
      (fun density : ℝ≥0 =>
        ∫ ζ, sprinkledAction ζ
          ∂curvedSprinkling unitDiamond expBilinearFactor
            expBilinearFactor_continuous expBilinearFactor_pos density)
      atTop (𝓝 (1 + Real.log 2 / 2)) ∧
    (1 : ℝ) < 1 + Real.log 2 / 2 := by
  sorry

theorem interiorBump_curved_zero_integral_witness :
    ContDiff ℝ ∞ interiorBumpFactor ∧
    (∀ p, 0 < interiorBumpFactor p) ∧
    ((1 / 4 : ℝ), (0 : ℝ)) ∈ unitDiamond.region ∧
    0 < scalarCurvature interiorBumpFactor ((1 / 4 : ℝ), (0 : ℝ)) ∧
    (∫ y, scalarCurvature interiorBumpFactor y ∂curvedVolume unitDiamond interiorBumpFactor) = 0 ∧
    Tendsto
      (fun density : ℝ≥0 =>
        ∫ ζ, sprinkledAction ζ
          ∂curvedSprinkling unitDiamond interiorBumpFactor
            interiorBumpFactor_continuous interiorBumpFactor_pos density)
      atTop (𝓝 1) := by
  sorry

theorem curvedSprinkling_sprinkledAction_fluctuates {D : Diamond} {w : Event → ℝ}
    (hw : Continuous w) (hpos : ∀ p, 0 < w p) {density : ℝ≥0} (hd : 0 < density) :
    0 < (curvedSprinkling D w hw hpos density).real {ζ | ζ.1 = 2 ∧ sprinkledAction ζ = 0} ∧
    0 < (curvedSprinkling D w hw hpos density).real {ζ | ζ.1 = 2 ∧ sprinkledAction ζ = 2} := by
  sorry

assert_pure_kernel diamondDensity
assert_pure_kernel diamondBoxVol
assert_pure_kernel unitDiamond
assert_pure_kernel deSitterDiamond
assert_pure_kernel deSitterDiamond_future_neg
assert_pure_kernel expBilinearFactor
assert_pure_kernel expBilinearFactor_continuous
assert_pure_kernel expBilinearFactor_pos
assert_pure_kernel interiorBumpFactor
assert_pure_kernel interiorBumpFactor_continuous
assert_pure_kernel interiorBumpFactor_pos

end PhysProof.Pregeometry.CurvedDiamondMeanAction2D
