/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
import Init
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanBase
import OSReconstruction.SCV.ConnectedNeighborhood
import OSReconstruction.SCV.TotallyRealIdentity
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIProductTensorSourceCurrent
import OSReconstruction.SCV.DistributionalEOWKernel
import OSReconstruction.SCV.DistributionalEOWKernelRecovery
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIAxisPairProductSourceAdapter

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
