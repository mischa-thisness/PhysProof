import PhysProof.Foundations.Pregeometry.ConformallyFlatLayerIBP
import PhysProof.Foundations.Pregeometry.ConformallyFlatLayerConcentration
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! High-density limit of the 2D layer mean — The wave operator minus half the curvature, for a smooth positive volume density on the plane. -/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace PhysProof.Pregeometry.ConformallyFlatLayer

theorem layerMean_tendsto {a φ : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hpos : ∀ p, 0 < a p)
    (hφ : ContDiff ℝ ∞ φ) :
    Tendsto (layerMean a φ) atTop
      (𝓝 (-(2 / a (0, 0)) * (mixedST φ (0, 0) +
        φ (0, 0) * mixedST (fun p => Real.log (a p)) (0, 0) / 2))) := by
  have heS := contDiff_edgeS ha hpos hφ
  have heT := contDiff_edgeT ha hpos hφ
  have h1 := (tendsto_corner_layerG ha.continuous hpos).const_mul (edgeS a φ (1, 1))
  have h2 := tendsto_boundary_layerG ha.continuous hpos (m := fun s => dS (edgeS a φ) (s, 1))
    ((contDiff_dS heS).continuous.comp (by fun_prop : Continuous fun s : ℝ => (s, (1 : ℝ))))
  have h3 := tendsto_boundary_layerG_swap ha.continuous hpos (m := fun t => edgeT a φ (1, t))
    (heT.continuous.comp (by fun_prop : Continuous fun t : ℝ => ((1 : ℝ), t)))
  have h4 := tendsto_layerG_double (ha.of_le (mod_cast le_top)) hpos
    ((contDiff_dS heT).of_le (mod_cast le_top))
  have h := (((h1.sub h2).sub h3).add h4).const_mul 4
  have hfun : layerMean a φ = fun ρ => 4 * (edgeS a φ (1, 1) *
      (ρ * layerG (ρ * boxVol a 1 1)) -
      ρ * (∫ s in (0 : ℝ)..1, dS (edgeS a φ) (s, 1) * layerG (ρ * boxVol a s 1)) -
      ρ * (∫ t in (0 : ℝ)..1, edgeT a φ (1, t) * layerG (ρ * boxVol a 1 t)) +
      ρ * ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        dS (edgeT a φ) (s, t) * layerG (ρ * boxVol a s t)) := by
    funext ρ
    rw [layerMean_identity ha hpos hφ ρ]
    ring
  rw [hfun]
  convert h using 2
  rw [dS_edgeT_origin ha hpos hφ]
  ring

theorem layerMean_const_density_tendsto {c : ℝ} (hc : 0 < c) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) :
    Tendsto (layerMean (fun _ => c) φ) atTop (𝓝 (-(2 / c) * mixedST φ (0, 0))) := by
  have h := layerMean_tendsto (a := fun _ => c) contDiff_const (fun _ => hc) hφ
  have h0 : mixedST (fun _ : ℝ × ℝ => Real.log c) (0, 0) = 0 := by
    simp [mixedST]
  simpa [h0] using h

theorem layerMean_const_field_tendsto {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hpos : ∀ p, 0 < a p) :
    Tendsto (layerMean a fun _ => 1) atTop
      (𝓝 (-(mixedST (fun p => Real.log (a p)) (0, 0) / a (0, 0)))) := by
  have h := layerMean_tendsto ha hpos (φ := fun _ => 1) contDiff_const
  have h0 : mixedST (fun _ : ℝ × ℝ => (1 : ℝ)) (0, 0) = 0 := by
    simp [mixedST]
  rw [h0] at h
  convert h using 2
  ring

end PhysProof.Pregeometry.ConformallyFlatLayer

assert_no_sorry PhysProof.Pregeometry.ConformallyFlatLayer.layerMean_tendsto
assert_no_sorry PhysProof.Pregeometry.ConformallyFlatLayer.layerMean_const_density_tendsto
assert_no_sorry PhysProof.Pregeometry.ConformallyFlatLayer.layerMean_const_field_tendsto
assert_pure_kernel PhysProof.Pregeometry.ConformallyFlatLayer.layerMean_identity
assert_pure_kernel PhysProof.Pregeometry.ConformallyFlatLayer.layerMean_tendsto
assert_pure_kernel PhysProof.Pregeometry.ConformallyFlatLayer.layerMean_const_density_tendsto
