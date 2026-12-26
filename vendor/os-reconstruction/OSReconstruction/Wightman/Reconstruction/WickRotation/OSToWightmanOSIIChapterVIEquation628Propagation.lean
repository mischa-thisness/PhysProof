/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import Init
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIRecursiveAngleStageSelection
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIRegularizationRadius
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.Pi
public import OSReconstruction.SCV.Polydisc
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import OSReconstruction.SCV.EuclideanWeylPairing
public import OSReconstruction.SCV.SchwartzFiniteSeminormBound
public import OSReconstruction.Wightman.SchwartzTensorProduct
public import OSReconstruction.SCV.DistributionalRepresentationUniqueness
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIRegularizedLadderGrowth

@[expose] public section

noncomputable section

open Complex Set
open scoped Classical

namespace OSReconstruction

/-- Degree added to each final Vladimirov growth factor by the VI.2 depth
loss. -/
def osiiVI2DepthDegree (beta k : Nat) : Nat :=
  2 * beta * k

/-- The finite-depth loss in OS II `(6.28)`. -/
def osiiVI2DepthFactor (beta k N : Nat) : Real :=
  2 ^ (beta * k * N)

/-- Finite-arity constant produced by quantitative recursive-angle stage
selection. -/
noncomputable def osiiVI2SelectedDepthConstant
    (k : Nat) [NeZero k] : Real :=
  Real.sqrt 2 * (1 + recursiveAngleQuantitativeEnvelope k)

/-- Rewrite the `(6.28)` depth factor as the power controlled by recursive
angle selection. -/
theorem osiiVI2DepthFactor_eq_sqrtTwo
    (beta k N : Nat) :
    osiiVI2DepthFactor beta k N =
      ((Real.sqrt 2) ^ N) ^ osiiVI2DepthDegree beta k := by
  unfold osiiVI2DepthFactor osiiVI2DepthDegree
  have hsqrt_sq : (Real.sqrt 2) ^ 2 = (2 : Real) :=
    Real.sq_sqrt (by norm_num)
  calc
    (2 : Real) ^ (beta * k * N) =
        ((Real.sqrt 2) ^ 2) ^ (beta * k * N) := by
      rw [hsqrt_sq]
    _ = (Real.sqrt 2) ^ (2 * (beta * k * N)) := by
      exact (pow_mul (Real.sqrt 2) 2 (beta * k * N)).symm
    _ = (Real.sqrt 2) ^ (N * (2 * beta * k)) := by
      congr 1
      ring
    _ = ((Real.sqrt 2) ^ N) ^ (2 * beta * k) := by
      exact pow_mul (Real.sqrt 2) N (2 * beta * k)

theorem osiiVI2SelectedDepthConstant_pos
    (k : Nat) [NeZero k] :
    0 < osiiVI2SelectedDepthConstant k := by
  exact mul_pos (Real.sqrt_pos.2 (by norm_num))
    (by
      have := recursiveAngleQuantitativeEnvelope_pos k
      linarith)

/-- Select a containing recursive-angle stage and control its exact `(6.28)`
depth loss by the standard final growth factors. -/
theorem exists_recursiveAngle_stage_depthFactor_le
    {k : Nat} [NeZero k]
    (beta : Nat)
    (zeta : Fin k -> Complex)
    (hzeta : zeta ∈ osiiTimeRightHalfPlane k) :
    exists N : Nat,
      zeta ∈ OSIIChapterV.osiiTimeArgumentSector
        (fun i : Fin k => OSIIChapterV.recursiveAngle (i.val + 1) N) ∧
      osiiVI2DepthFactor beta k N <=
        osiiVI2SelectedDepthConstant k ^ osiiVI2DepthDegree beta k *
          (1 + ‖zeta‖) ^ osiiVI2DepthDegree beta k *
          (1 + (osiiTimeBoundaryDistance k zeta)⁻¹) ^
            osiiVI2DepthDegree beta k := by
  obtain ⟨N, hsector, hdepth⟩ :=
    exists_recursiveAngle_stage_with_standard_growth_depth zeta hzeta
  refine ⟨N, hsector, ?_⟩
  rw [osiiVI2DepthFactor_eq_sqrtTwo]
  have hpow := pow_le_pow_left₀
    (pow_nonneg (Real.sqrt_nonneg 2) N) hdepth
    (osiiVI2DepthDegree beta k)
  simpa [osiiVI2SelectedDepthConstant, mul_pow, mul_assoc] using hpow

end OSReconstruction
