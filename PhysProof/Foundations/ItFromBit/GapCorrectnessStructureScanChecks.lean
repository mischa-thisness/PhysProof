import PhysProof.Foundations.ItFromBit.GapCorrectnessStructureTapeBounds
import PhysProof.Foundations.ItFromBit.GapCorrectnessStructureScanBody
import PhysProof.Foundations.ItFromBit.GapCorrectnessStructurePhases14
import PhysProof.Foundations.ItFromBit.GapCorrectnessStructurePhase6

/-! Scan-Checks Barrel — Re-exports bounded-excursion tape lemmas, scan-body verification, Phases 1–4 canonical state, and Phase 6 output theorems. -/

namespace PhysProof
assert_no_sorry scanBodyPrefix_run
assert_no_sorry scanBody_postState_single
assert_pure_kernel scanBody_wideTape_extract
assert_pure_kernel bfRunWithBounds_tape_outside
assert_pure_kernel bfRun_tape_outside_of_bfProgBounds
end PhysProof
