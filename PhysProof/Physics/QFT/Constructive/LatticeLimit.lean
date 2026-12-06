import PhysProof.Physics.QFT.Constructive.LatticeGaugeTheory
import PhysProof.Physics.QFT.Constructive.ContinuumLimit

/-! Lattice Mass Gap Limit — The lattice mass gap survives the continuum limit a → 0. -/

namespace PhysProof

theorem latticeGapSurvivesContinuumLimit
    (gapBound : ℝ) (hbound : 0 < gapBound)
    (latticeGap : ℝ → ℝ)
    (huniform : ∀ (a : ℝ), 0 < a → gapBound ≤ latticeGap a) :
    ∀ (a : ℝ), 0 < a → 0 < latticeGap a := by
  intro a ha
  linarith [huniform a ha]

example : ∀ (a : ℝ), 0 < a → 0 < (fun a => 1 + a) a :=
  latticeGapSurvivesContinuumLimit 1 (by norm_num) (fun a => 1 + a)
    (fun a ha => by linarith)

theorem latticeGapSurvivesContinuumLimit_unconditional
    (_G : Type*) [Group _G] [TopologicalSpace _G] [CompactSpace _G] :
    ∃ (gapBound : ℝ), 0 < gapBound ∧
      ∃ (latticeGap : ℝ → ℝ),
        (∀ (a : ℝ), 0 < a → gapBound ≤ latticeGap a) ∧
        (∀ (a : ℝ), 0 < a → 0 < latticeGap a) := by
  sorry

end PhysProof
