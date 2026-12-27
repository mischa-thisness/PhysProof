/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
import OSReconstruction.SCV.LocalProductDescent
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVILadderGrowthHandoff
import Init
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Pi
import OSReconstruction.SCV.Polydisc
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

noncomputable section

open Complex MeasureTheory Set
open scoped Classical

namespace OSReconstruction

namespace OSIITimeContinuationLadderVladimirovGrowthData

/-- At arity zero, every stage value is the same continuous spatial
functional, so a finite Schwartz-seminorm bound gives uniform ladder growth
without a regularization argument. -/
noncomputable def ofZeroArity
    {d : ℕ}
    (L : OSIITimeContinuationLadder d 0) :
    OSIITimeContinuationLadderVladimirovGrowthData L := by
  let T : SchwartzMap (Section43SpatialSpace d 0) ℂ →L[ℂ] ℂ :=
    L.toFullTimeContinuationStage.distribution (0 : Fin 0 → ℂ)
  let hboundData :=
    SCV.exists_schwartzFunctional_finsetSeminormBound T
  let s := hboundData.choose
  let C := hboundData.choose_spec.choose
  have hC : 0 ≤ C := hboundData.choose_spec.choose_spec.1
  have hbound :
      ∀ φ : SchwartzMap (Section43SpatialSpace d 0) ℂ,
        ‖T φ‖ ≤ C *
          s.sup
            (schwartzSeminormFamily ℂ
              (Section43SpatialSpace d 0) ℂ) φ :=
    hboundData.choose_spec.choose_spec.2
  refine
    { spatialSeminorms := s
      constant := C + 1
      polynomialDegree := 0
      boundaryDegree := 0
      constant_pos := by linarith
      bound := ?_ }
  intro stageIndex ζ hζ _hphysical χ
  have hstage :
      (L.stage stageIndex).distribution ζ χ = T χ := by
    rw [← L.toFullTimeContinuationStage_extends_stage stageIndex hζ]
    have hζ_zero : ζ = (0 : Fin 0 → ℂ) := Subsingleton.elim _ _
    simp [T, hζ_zero]
  rw [hstage]
  simp only [pow_zero, mul_one]
  exact
    (hbound χ).trans
      (mul_le_mul_of_nonneg_right (by linarith)
        (apply_nonneg
          (s.sup
            (schwartzSeminormFamily ℂ
              (Section43SpatialSpace d 0) ℂ)) χ))

end OSIITimeContinuationLadderVladimirovGrowthData

end OSReconstruction
