/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIBlockRadialEndpointUniformCompactTimeSource
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIBlockRadialSelectedBlockPositiveSource

@[expose] public section

noncomputable section

open Complex Set Topology
open scoped Classical

namespace OSReconstruction

variable {d n m : Nat} [NeZero d]

/-- The two full-chain imaginary variables used by a selected-block source
pair. -/
abbrev OSIIStep4SelectedBlockSourceParameter (d n m : Nat) :=
  (Fin ((n + 1 + m) * (d + 1)) -> Real) ×
    (Fin ((n + 1 + m) * (d + 1)) -> Real)

/-- Restrict the full-chain parameters to the reflected left endpoint and
the reversed left reduced blocks. -/
def osiiStep4SelectedBlockLeftEndpointSourceParameter
    (d n m : Nat)
    (p : OSIIStep4SelectedBlockSourceParameter d n m) :
    OSIIStep4RadialEndpointSourceParameter d n :=
  (osiiStep4SelectedBlockLeftEndpointImag d n m p.1 p.2,
    (osiiStep4ParityReversedBeforeRealBlocks d n m p.1,
      osiiStep4ParityReversedBeforeRealBlocks d n m p.2))

/-- Restrict the full-chain parameters to the right endpoint and right
reduced blocks. -/
def osiiStep4SelectedBlockRightEndpointSourceParameter
    (d n m : Nat)
    (p : OSIIStep4SelectedBlockSourceParameter d n m) :
    OSIIStep4RadialEndpointSourceParameter d m :=
  (osiiStep4SelectedBlockRightEndpointImag d n m p.2,
    (osiiStep4AfterRealBlocks n m (d + 1) p.1,
      osiiStep4AfterRealBlocks n m (d + 1) p.2))

/-- One compact absolute-coordinate carrier for every left selected-block
source at a fixed center. -/
noncomputable def osiiStep4SelectedBlockLeftCommonCarrier
    (d n m : Nat) [NeZero d]
    (rho : Real)
    (center : Fin ((n + 1 + m) * (d + 1)) -> Real) :
    Set (NPointDomain d (n + 1)) :=
  osiiStep4RadialEndpointCommonCarrier d n rho
    (osiiStep4SelectedBlockLeftEndpointCenter d n m center)
    (osiiStep4ParityReversedBeforeRealBlocks d n m center)

/-- One compact absolute-coordinate carrier for every right selected-block
source at a fixed center. -/
noncomputable def osiiStep4SelectedBlockRightCommonCarrier
    (d n m : Nat) [NeZero d]
    (rho : Real)
    (center : Fin ((n + 1 + m) * (d + 1)) -> Real) :
    Set (NPointDomain d (m + 1)) :=
  osiiStep4RadialEndpointCommonCarrier d m rho
    (osiiStep4SelectedBlockRightEndpointCenter d n m center)
    (osiiStep4AfterRealBlocks n m (d + 1) center)

theorem osiiStep4SelectedBlockLeftCommonCarrier_isCompact
    (d n m : Nat) [NeZero d]
    (rho : Real)
    (center : Fin ((n + 1 + m) * (d + 1)) -> Real) :
    IsCompact (osiiStep4SelectedBlockLeftCommonCarrier
      d n m rho center) :=
  osiiStep4RadialEndpointCommonCarrier_isCompact d n rho
    (osiiStep4SelectedBlockLeftEndpointCenter d n m center)
    (osiiStep4ParityReversedBeforeRealBlocks d n m center)

theorem osiiStep4SelectedBlockRightCommonCarrier_isCompact
    (d n m : Nat) [NeZero d]
    (rho : Real)
    (center : Fin ((n + 1 + m) * (d + 1)) -> Real) :
    IsCompact (osiiStep4SelectedBlockRightCommonCarrier
      d n m rho center) :=
  osiiStep4RadialEndpointCommonCarrier_isCompact d m rho
    (osiiStep4SelectedBlockRightEndpointCenter d n m center)
    (osiiStep4AfterRealBlocks n m (d + 1) center)

theorem osiiStep4SelectedBlockLeftCommonCarrier_orderedPositive
    (d n m : Nat) [NeZero d]
    {rho : Real} (hrho : 0 < rho)
    (center : Fin ((n + 1 + m) * (d + 1)) -> Real)
    (hcenter : forall i : Fin (n + 1 + m),
      rho / 2 <= center (finProdFinEquiv (i, (0 : Fin (d + 1))))) :
    osiiStep4SelectedBlockLeftCommonCarrier d n m rho center ⊆
      OrderedPositiveTimeRegion d (n + 1) :=
  osiiStep4RadialEndpointCommonCarrier_orderedPositive d n hrho
    (osiiStep4SelectedBlockLeftEndpointCenter d n m center)
    (osiiStep4ParityReversedBeforeRealBlocks d n m center)
    (osiiStep4SelectedBlockLeftEndpointCenter_time_lower
      d n m hrho center hcenter)
    (osiiStep4ParityReversedBeforeRealBlocks_time_lower
      d n m center hcenter)

theorem osiiStep4SelectedBlockRightCommonCarrier_orderedPositive
    (d n m : Nat) [NeZero d]
    {rho : Real} (hrho : 0 < rho)
    (center : Fin ((n + 1 + m) * (d + 1)) -> Real)
    (hcenter : forall i : Fin (n + 1 + m),
      rho / 2 <= center (finProdFinEquiv (i, (0 : Fin (d + 1))))) :
    osiiStep4SelectedBlockRightCommonCarrier d n m rho center ⊆
      OrderedPositiveTimeRegion d (m + 1) :=
  osiiStep4RadialEndpointCommonCarrier_orderedPositive d m hrho
    (osiiStep4SelectedBlockRightEndpointCenter d n m center)
    (osiiStep4AfterRealBlocks n m (d + 1) center)
    (osiiStep4SelectedBlockRightEndpointCenter_time_lower
      d n m hrho center hcenter)
    (osiiStep4AfterRealBlocks_time_lower d n m center hcenter)

theorem osiiStep4SelectedBlockLeftPositiveTimeSource_tsupport_subset_commonCarrier
    (d n m : Nat) [NeZero d]
    {rho : Real} (hrho : 0 < rho)
    (center y y' : Fin ((n + 1 + m) * (d + 1)) -> Real)
    (hcenter : forall i : Fin (n + 1 + m),
      rho / 2 <= center (finProdFinEquiv (i, (0 : Fin (d + 1))))) :
    tsupport
        ((osiiStep4SelectedBlockLeftPositiveTimeSource
          d n m hrho center y y' hcenter).1 :
          NPointDomain d (n + 1) -> Complex) ⊆
      osiiStep4SelectedBlockLeftCommonCarrier d n m rho center := by
  simpa [osiiStep4SelectedBlockLeftPositiveTimeSource,
    osiiStep4RadialEndpointPositiveTimeSource,
    osiiStep4RadialEndpointSourceFamily,
    osiiStep4SelectedBlockLeftEndpointSourceParameter,
    osiiStep4SelectedBlockLeftCommonCarrier] using
    osiiStep4RadialEndpointSourceFamily_tsupport_subset_commonCarrier
      d n hrho
      (osiiStep4SelectedBlockLeftEndpointCenter d n m center)
      (osiiStep4ParityReversedBeforeRealBlocks d n m center)
      (osiiStep4SelectedBlockLeftEndpointSourceParameter
        d n m (y, y'))

theorem osiiStep4SelectedBlockRightPositiveTimeSource_tsupport_subset_commonCarrier
    (d n m : Nat) [NeZero d]
    {rho : Real} (hrho : 0 < rho)
    (center y y' : Fin ((n + 1 + m) * (d + 1)) -> Real)
    (hcenter : forall i : Fin (n + 1 + m),
      rho / 2 <= center (finProdFinEquiv (i, (0 : Fin (d + 1))))) :
    tsupport
        ((osiiStep4SelectedBlockRightPositiveTimeSource
          d n m hrho center y y' hcenter).1 :
          NPointDomain d (m + 1) -> Complex) ⊆
      osiiStep4SelectedBlockRightCommonCarrier d n m rho center := by
  simpa [osiiStep4SelectedBlockRightPositiveTimeSource,
    osiiStep4RadialEndpointPositiveTimeSource,
    osiiStep4RadialEndpointSourceFamily,
    osiiStep4SelectedBlockRightEndpointSourceParameter,
    osiiStep4SelectedBlockRightCommonCarrier] using
    osiiStep4RadialEndpointSourceFamily_tsupport_subset_commonCarrier
      d m hrho
      (osiiStep4SelectedBlockRightEndpointCenter d n m center)
      (osiiStep4AfterRealBlocks n m (d + 1) center)
      (osiiStep4SelectedBlockRightEndpointSourceParameter
        d n m (y, y'))

end OSReconstruction
