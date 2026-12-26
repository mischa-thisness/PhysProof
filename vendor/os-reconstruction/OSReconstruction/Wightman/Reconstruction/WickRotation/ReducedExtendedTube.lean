/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import OSReconstruction.Wightman.Reconstruction.WickRotation.BHWReducedInput
public import OSReconstruction.SCV.DistributionalEOWKernelRecovery
public import Init
public import OSReconstruction.SCV.TubeDomainExtension
public import OSReconstruction.SCV.DistributionalEOWSupport
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

noncomputable section

open Complex Topology Set

namespace BHW

variable {d m : ℕ} [NeZero d]

/-- Auxiliary cumulative-coordinate kernel; it has no physical permutation
symmetry assumption. -/
def ReducedForwardTubePreInput.cumulative (F : ReducedForwardTubePreInput d m) :
    (Fin m → Fin (d + 1) → ℂ) → ℂ :=
  F.toFun ∘ diffCoordEquiv m d

theorem ReducedForwardTubePreInput.cumulative_holomorphic
    (F : ReducedForwardTubePreInput d m) :
    DifferentiableOn ℂ F.cumulative (ForwardTube d m) := by
  apply F.holomorphic.comp (diffCoordEquiv m d).differentiableOn
  intro z hz
  change diffCoordEquiv m d z ∈ ProductForwardCone d m
  rwa [forwardTube_eq_diffCoord_preimage] at hz

theorem ReducedForwardTubePreInput.cumulative_real_invariant
    (F : ReducedForwardTubePreInput d m)
    (R : LorentzLieGroup.RestrictedLorentzGroup d)
    (z : Fin m → Fin (d + 1) → ℂ) (hz : z ∈ ForwardTube d m) :
    F.cumulative (fun k μ => ∑ ν, (R.val.val μ ν : ℂ) * z k ν) =
      F.cumulative z := by
  have hR : wightmanToLorentzGroup (lorentzGroupToWightman R) = R := by rfl
  have hz' : diffCoordEquiv m d z ∈ ReducedForwardTubeN d m := by
    change diffCoordEquiv m d z ∈ ProductForwardCone d m
    rwa [forwardTube_eq_diffCoord_preimage] at hz
  have hRz : complexLorentzAction (ComplexLorentzGroup.ofReal R)
      (diffCoordEquiv m d z) ∈ ReducedForwardTubeN d m := by
    rw [← diffCoordEquiv_action]
    change diffCoordEquiv m d _ ∈ ProductForwardCone d m
    exact (show complexLorentzAction (ComplexLorentzGroup.ofReal R) z ∈
      diffCoordEquiv m d ⁻¹' ProductForwardCone d m from
      (forwardTube_eq_diffCoord_preimage (n := m) (d := d)) ▸
        ofReal_preserves_forwardTube R z hz)
  have h := F.real_lorentz_invariant (lorentzGroupToWightman R) _ hz'
  rw [hR] at h
  change F.toFun (diffCoordEquiv m d
    (complexLorentzAction (ComplexLorentzGroup.ofReal R) z)) = _
  rw [diffCoordEquiv_action]
  exact h hRz

/-- Complex-Lorentz extension in reduced variables, before permutation gluing. -/
def ReducedForwardTubePreInput.extend (F : ReducedForwardTubePreInput d m) :
    ReducedNPointConfig d m → ℂ :=
  extendF F.cumulative ∘ (diffCoordEquiv m d).symm

theorem ReducedForwardTubePreInput.extend_eq
    (F : ReducedForwardTubePreInput d m)
    (η : ReducedNPointConfig d m) (hη : η ∈ ReducedForwardTubeN d m) :
    F.extend η = F.toFun η := by
  have hmem : (diffCoordEquiv m d).symm η ∈ ForwardTube d m := by
    rw [forwardTube_eq_diffCoord_preimage]
    simpa [ReducedForwardTubeN, ReducedForwardTube, ReducedForwardCone,
      Nat.add_sub_cancel_right] using hη
  have h := extendF_eq_on_forwardTube m F.cumulative F.cumulative_holomorphic
    F.cumulative_real_invariant _ hmem
  simpa [extend, cumulative] using h

end BHW
