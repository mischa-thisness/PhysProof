import PhysProof.Foundations.Pregeometry.ConformallyFlatGeometry
import PhysProof.Physics.QFT.LCQFTFreeScalar.ConformalCurvature

/-! Two scalar curvatures agree — The one from Christoffel symbols equals `-□_g log w` of the causal set files, on conformally flat 1+1D regions. -/

noncomputable section

namespace PhysProof.LCQFT.FreeScalar.Minkowski2

open PhysProof.Pregeometry

theorem ConformalRegion.scalarCurvature_eq_causalSet (A : ConformalRegion) {p : ℝ × ℝ}
    (hp : p ∈ A.region.carrier) :
    A.scalarCurvature p = ConformallyFlatDiamond.scalarCurvature A.factor p := by
  rw [A.scalarCurvature_eq_box hp, ConformalRegion.box, ConformallyFlatDiamond.scalarCurvature,
    ConformallyFlatDiamond.curvedBox, ConformallyFlatDiamond.minkBox, box2]
  change _ * (fderiv ℝ (fun q => fderiv ℝ (fun z => Real.log (A.factor z)) q (1, 0)) p (1, 0) -
    fderiv ℝ (fun q => fderiv ℝ (fun z => Real.log (A.factor z)) q (0, 1)) p (0, 1)) = _
  ring

end PhysProof.LCQFT.FreeScalar.Minkowski2

assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.ConformalRegion.scalarCurvature_eq_causalSet
