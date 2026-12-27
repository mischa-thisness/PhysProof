import PhysProof.Foundations.Pregeometry.ConformallyFlatLayerIntegral
import PhysProof.Foundations.Pregeometry.PoissonLayerMean

/-! Mean of the 2D Benincasa–Dowker operator at the tip of a 1+1D diamond with metric `w · (-dt² + dx²)`, sprinkled with density `ρ` in the curved volume. Means only, not single sprinklings; no other curved spacetimes. -/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff unitInterval ENNReal NNReal

namespace PhysProof.Pregeometry.ConformallyFlatDiamond

open MyrheimMeyerTwoDimensional MyrheimMeyerDiamondTransport
open BenincasaDowkerTwoDimensionalLimit PoissonLayerMean
open ConformallyFlatLayer

def tipInterval (D : Diamond) (y : Event) : Set Event :=
  {z | Precedes y z ∧ Precedes z D.future}

def curvedSprinkling (D : Diamond) (w : Event → ℝ) (hw : Continuous w) (hpos : ∀ p, 0 < w p)
    (density : ℝ≥0) : Measure (ℕ × (ℕ → Event)) :=
  haveI : IsFiniteMeasure (curvedVolume D w) := isFiniteMeasure_curvedVolume D hw
  haveI : NeZero (curvedVolume D w) := ⟨curvedVolume_ne_zero D hw hpos⟩
  PoissonSpatial.finiteVolumeLaw density (curvedVolume D w)

def tipDAlembertian (D : Diamond) (density : ℝ≥0) (φ : Event → ℝ)
    (ζ : ℕ × (ℕ → Event)) : ℝ :=
  2 * (density : ℝ) * (-φ D.future + 2 * layerSum (tipInterval D) φ 0 ζ -
    4 * layerSum (tipInterval D) φ 1 ζ + 2 * layerSum (tipInterval D) φ 2 ζ)

theorem measurableSet_tipInterval (D : Diamond) :
    MeasurableSet {p : Event × Event | p.2 ∈ tipInterval D p.1} := by
  change MeasurableSet ({p : Event × Event | |p.2.2 - p.1.2| ≤ p.2.1 - p.1.1} ∩
    {p : Event × Event | |D.future.2 - p.2.2| ≤ D.future.1 - p.2.1})
  apply MeasurableSet.inter <;> exact measurableSet_le (by fun_prop) (by fun_prop)

theorem integrable_curvedVolume (D : Diamond) {w φ : Event → ℝ} (hw : Continuous w)
    (hpos : ∀ p, 0 < w p) (hφ : Continuous φ) : Integrable φ (curvedVolume D w) := by
  rw [curvedVolume, integrable_withDensity_iff_integrable_smul' hw.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h : (fun y => (ENNReal.ofReal (w y)).toReal • φ y) = fun y => w y * φ y := by
    ext y
    rw [ENNReal.toReal_ofReal (hpos y).le, smul_eq_mul]
  rw [h]
  exact (hw.mul hφ).continuousOn.integrableOn_compact (isCompact_region D)

theorem expected_tipDAlembertian_eq_layerMean (D : Diamond) {w φ : Event → ℝ}
    (hw : Continuous w) (hpos : ∀ p, 0 < w p) (hφ : Continuous φ) (density : ℝ≥0) :
    (∫ ζ, tipDAlembertian D density φ ζ ∂curvedSprinkling D w hw hpos density) =
      layerMean (tipDensity D w) (fun q => φ (tipChart D q)) density := by
  haveI : IsFiniteMeasure (curvedVolume D w) := isFiniteMeasure_curvedVolume D hw
  haveI : NeZero (curvedVolume D w) := ⟨curvedVolume_ne_zero D hw hpos⟩
  have hI := measurableSet_tipInterval D
  have hint := integrable_curvedVolume D hw hpos hφ
  exact expected_combination_eq_layerMean D hw hpos hφ (density : ℝ)
    (P := PoissonSpatial.finiteVolumeLaw density (curvedVolume D w))
    (N := fun k => layerSum (tipInterval D) φ k)
    (fun k => integrable_layerSum_finiteVolume hI hφ.measurable density _ hint k)
    (fun k => expected_layerSum_finiteVolume hI hφ.measurable density _ hint k)

def LayerLimit : Prop :=
  ∀ a φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ a → (∀ p, 0 < a p) → ContDiff ℝ ∞ φ →
    Tendsto (layerMean a φ) atTop (𝓝 (-(2 / a (0, 0)) * (mixedST φ (0, 0) +
      φ (0, 0) / 2 * mixedST (fun q => Real.log (a q)) (0, 0))))

theorem expected_tipDAlembertian_tendsto_of_layerLimit (hL : LayerLimit) (D : Diamond)
    {w φ : Event → ℝ} (hw : ContDiff ℝ ∞ w) (hpos : ∀ p, 0 < w p) (hφ : ContDiff ℝ ∞ φ) :
    Tendsto (fun density : ℝ≥0 =>
      ∫ ζ, tipDAlembertian D density φ ζ ∂curvedSprinkling D w hw.continuous hpos density)
      atTop (𝓝 (curvedBox w φ D.future - scalarCurvature w D.future / 2 * φ D.future)) := by
  rw [← curvedTipValue_eq D hw hpos hφ]
  have h := hL (tipDensity D w) (fun q => φ (tipChart D q)) (contDiff_tipDensity D hw)
    (tipDensity_pos D hpos) (hφ.comp (contDiff_tipChart D))
  refine (h.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)).congr fun density => ?_
  exact (expected_tipDAlembertian_eq_layerMean D hw.continuous hpos hφ.continuous density).symm

end PhysProof.Pregeometry.ConformallyFlatDiamond
