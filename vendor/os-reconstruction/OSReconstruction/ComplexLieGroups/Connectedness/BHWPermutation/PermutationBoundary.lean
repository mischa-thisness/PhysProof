/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import Init
public import OSReconstruction.ComplexLieGroups.JostPoints
public import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.Core
public import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.OrbitSetN1Geometry
public import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.OrbitSetN1Preconnected
public import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.Extend
public import OSReconstruction.SCV.DistributionalUniqueness
public import OSReconstruction.Wightman.Reconstruction.ForwardTubeDistributions
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section

/-!
# Permutation locality on real spacelike boundary tests

This layer is independent of permutation continuation. In particular, the
one-sided pairing theorem below only requires the permuted real support to
lie in the extended tube, not both orders of the real configuration.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Complex Topology Matrix LorentzLieGroup Classical Filter NormedSpace MeasureTheory

namespace BHW.PermutationBoundary

variable {d : ℕ}

abbrev permuteSchwartz {n : ℕ} (σ : Equiv.Perm (Fin n))
    (f : SchwartzNPoint d n) : SchwartzNPoint d n :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    ((LinearEquiv.funCongrLeft ℝ (Fin (d + 1) → ℝ) σ).toContinuousLinearEquiv) f

@[simp] theorem permuteSchwartz_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (f : SchwartzNPoint d n) (x : NPointDomain d n) :
    permuteSchwartz (d := d) σ f x = f (fun i => x (σ i)) := by
  rfl

@[simp] theorem permuteSchwartz_one {n : ℕ} (f : SchwartzNPoint d n) :
    permuteSchwartz (d := d) (1 : Equiv.Perm (Fin n)) f = f := by
  ext x
  simp [permuteSchwartz]

@[simp] theorem permuteSchwartz_mul {n : ℕ}
    (σ τ : Equiv.Perm (Fin n)) (f : SchwartzNPoint d n) :
    permuteSchwartz (d := d) (σ * τ) f =
      permuteSchwartz (d := d) σ (permuteSchwartz (d := d) τ f) := by
  ext x
  simp [permuteSchwartz]

end BHW.PermutationBoundary
