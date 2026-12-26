/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import OSReconstruction.ComplexLieGroups.DifferenceCoordinates
public import OSReconstruction.SCV.TubeDomainExtension

@[expose] public section

noncomputable section

open Complex

namespace BHW

variable {d n : ℕ}

/-- `SCV.TubeDomain` membership for flattened configurations is exactly
    the flattened-imaginary-part cone condition. -/
theorem mem_tubeDomain_flatProductForwardConeReal
    (ξ : Fin n → Fin (d + 1) → ℂ) :
    flattenCfg n d ξ ∈ SCV.TubeDomain (FlatProductForwardConeReal d n) ↔
      (fun i => (flattenCfg n d ξ i).im) ∈ FlatProductForwardConeReal d n := by
  rfl

end BHW
