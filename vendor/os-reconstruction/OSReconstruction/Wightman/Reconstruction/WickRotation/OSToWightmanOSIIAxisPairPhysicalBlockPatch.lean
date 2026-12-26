/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import Init
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanBase
public import OSReconstruction.SCV.ConnectedNeighborhood
public import OSReconstruction.SCV.TotallyRealIdentity
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIProductTensorSourceCurrent
public import OSReconstruction.SCV.DistributionalEOWKernel
public import OSReconstruction.SCV.DistributionalEOWKernelRecovery
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIAxisPairProductSourceAdapter

@[expose] public section

noncomputable section

open Complex Topology
open scoped Classical

namespace OSReconstruction

variable {d k : ℕ} [NeZero d]

/-- Embed one real axis-pair logarithmic coordinate family for every
chronological displacement block. -/
def osiiAxisPairSimultaneousLogRealEmbed
    (x : Fin k → osiiAxisPairIndex d → ℝ) :
    Fin k → osiiAxisPairIndex d → ℂ :=
  fun i => osiiAxisPairLogRealEmbed (x i)

namespace OSIIAxisPairPhysicalBlockPatch

end OSIIAxisPairPhysicalBlockPatch

end OSReconstruction
