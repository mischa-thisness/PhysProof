/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
import Init
import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.Core
import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.OrbitSetN1Geometry
import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.OrbitSetN1Preconnected
import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.Extend
import OSReconstruction.ComplexLieGroups.D1OrbitSet
import OSReconstruction.ComplexLieGroups.Connectedness.DimensionZero
import Mathlib.Analysis.LocallyConvex.Separation

noncomputable section

open Matrix LorentzLieGroup Set

namespace BHW.SliceGeometry

variable {d : ℕ}

def dot (p y : Fin (d + 1) → ℝ) : ℝ := ∑ i, p i * y i

def dotCLM (p : Fin (d + 1) → ℝ) : (Fin (d + 1) → ℝ) →L[ℝ] ℝ :=
  ∑ i, p i • ContinuousLinearMap.proj i

@[simp] theorem dotCLM_apply (p y : Fin (d + 1) → ℝ) : dotCLM p y = dot p y := by
  simp [dotCLM, dot, _root_.sum_apply]

def realPart (L : ComplexLorentzGroup d) :
    (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) :=
  Matrix.toLin' (fun i j => (L.val i j).re)

end BHW.SliceGeometry
