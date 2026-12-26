/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIAxisPairMultiGapRealShift
public import Mathlib.Topology.Algebra.Module.Multilinear.Bounded
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVInitialFixedTimePacket
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIOrderedProductMultiGapPacketCenteredUniformBounds

@[expose] public section

noncomputable section

open Complex Set
open scoped Classical

namespace OSReconstruction

variable {d k : ℕ} [NeZero d] [NeZero k]

/-- The constant real logarithmic shift removed by the centered narrow-time
coordinate. -/
def osiiNarrowTimeRealLogShift
    (T : ℝ) :
    Fin k → osiiAxisPairIndex d → ℝ :=
  fun _ _ => Real.log (osiiNarrowTimeLogScale (d := d) T)

omit [NeZero k] in
@[simp] theorem osiiNarrowTimeCenteredRealLogCoordinate_sub
    (T : ℝ)
    (y : Fin k → osiiAxisPairIndex d → ℝ) :
    osiiNarrowTimeCenteredRealLogCoordinate T
        (osiiAxisPairMultiGapSub
          (osiiNarrowTimeRealLogShift (d := d) (k := k) T) y) =
      y := by
  funext i a
  simp [osiiAxisPairMultiGapSub, osiiNarrowTimeRealLogShift,
    osiiNarrowTimeCenteredRealLogCoordinate]

omit [NeZero k] in
@[simp] theorem osiiNarrowTimeCenteredLogCoordinate_subReal_shift
    (T : ℝ)
    (ζ : OSIITimeGapSpace k) :
    osiiAxisPairMultiGapSubReal
        (osiiNarrowTimeRealLogShift (d := d) (k := k) T)
        (osiiNarrowTimeCenteredLogCoordinate (d := d) T ζ) =
      osiiNarrowTimeLogCoordinate (d := d) T ζ := by
  funext i a
  simp [osiiAxisPairMultiGapSubReal, osiiNarrowTimeRealLogShift,
    osiiNarrowTimeCenteredLogCoordinate]

omit [NeZero k] in
theorem osiiNarrowTimeCentered_chartRealPart_sub
    (T : ℝ)
    (y : Fin k → osiiAxisPairIndex d → ℝ)
    (q : osiiAxisPairMultiGapIndex d k)
    (w : ℂ) :
    osiiNarrowTimeCenteredRealLogCoordinate T
        (osiiAxisPairMultiGapChartRealPart
          (osiiAxisPairMultiGapSub
            (osiiNarrowTimeRealLogShift (d := d) (k := k) T) y)
          q
          (w -
            (osiiNarrowTimeRealLogShift
              (d := d) (k := k) T q.1 q.2 : ℂ))) =
      osiiAxisPairMultiGapChartRealPart y q w := by
  funext i a
  by_cases hi : i = q.1
  · subst i
    by_cases ha : a = q.2
    · subst a
      simp [osiiAxisPairMultiGapChartRealPart,
        osiiAxisPairMultiGapUpdate,
        osiiAxisPairMultiGapSub,
        osiiNarrowTimeRealLogShift,
        osiiNarrowTimeCenteredRealLogCoordinate]
    · simp [osiiAxisPairMultiGapChartRealPart,
        osiiAxisPairMultiGapUpdate,
        osiiAxisPairMultiGapSub,
        osiiNarrowTimeRealLogShift,
        osiiNarrowTimeCenteredRealLogCoordinate,
        osiiAxisPairSimultaneousLogRealEmbed,
        osiiAxisPairLogRealEmbed, ha]
  · simp [osiiAxisPairMultiGapChartRealPart,
      osiiAxisPairMultiGapUpdate,
      osiiAxisPairMultiGapSub,
      osiiNarrowTimeRealLogShift,
      osiiNarrowTimeCenteredRealLogCoordinate,
      osiiAxisPairSimultaneousLogRealEmbed,
      osiiAxisPairLogRealEmbed, hi]

end OSReconstruction
