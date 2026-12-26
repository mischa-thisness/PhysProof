/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIBlockRadialMultiGapGrowth
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIBlockRadialSelectedBlockMZUniform
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIOrderedProductMultiGapPacketCenteredGrowth

@[expose] public section

noncomputable section

open Complex Metric Set
open scoped Classical

namespace OSReconstruction

/-- Reindexing a flattened block tuple along a selected chronological split
does not increase its sup norm. -/
theorem norm_osiiStep4MultiGapSplitCoordinates_le
    (q : Nat) {k : Nat} (i : Fin k)
    (x : Fin (k * q) -> Real) :
    norm (osiiStep4MultiGapSplitCoordinates q i x) <= norm x := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro a
  simpa [osiiStep4MultiGapSplitCoordinates] using
    (norm_le_pi_norm x (osiiStep4MultiGapSplitCoordinateEquiv q i a))

/-- The spectator center is controlled by the original center and the common
chronological translation majorant, independently of the selected gap. -/
theorem norm_osiiStep4MultiGapSpectatorCenter_le_majorant
    (d k : Nat) [NeZero d] [NeZero k]
    (T : Real)
    (x : Fin k -> osiiAxisPairIndex d -> Real)
    (selected : Fin k)
    (center : Fin (k * (d + 1)) -> Real) :
    norm (osiiStep4MultiGapSpectatorCenter
      d T x selected center) <=
      norm center + osiiAxisPairChronologicalTranslationMajorant T x := by
  rw [pi_norm_le_iff_of_nonneg]
  · intro a
    obtain ⟨⟨j, mu⟩, rfl⟩ := finProdFinEquiv.surjective a
    by_cases hj : j = selected
    · subst j
      rw [osiiStep4MultiGapSpectatorCenter_selected]
      exact (norm_le_pi_norm center
        (finProdFinEquiv (selected, mu))).trans
          (le_add_of_nonneg_right
            (osiiAxisPairChronologicalTranslationMajorant_nonneg T x))
    · rw [osiiStep4MultiGapSpectatorCenter_other d T x selected j hj]
      calc
        norm (center (finProdFinEquiv (j, mu)) +
            osiiAxisPairChronologicalGapTranslation T x j mu) <=
          norm (center (finProdFinEquiv (j, mu))) +
            norm (osiiAxisPairChronologicalGapTranslation T x j mu) :=
              norm_add_le _ _
        _ <= norm center +
            norm (osiiAxisPairChronologicalGapTranslation T x j) := by
          exact add_le_add
            (norm_le_pi_norm center (finProdFinEquiv (j, mu)))
            (norm_le_pi_norm
              (osiiAxisPairChronologicalGapTranslation T x j) mu)
        _ <= norm center +
            osiiAxisPairChronologicalTranslationMajorant T x := by
          exact add_le_add (le_refl (norm center))
            (norm_osiiAxisPairChronologicalGapTranslation_le_majorant
              T x j)
  · exact add_nonneg (norm_nonneg center)
      (osiiAxisPairChronologicalTranslationMajorant_nonneg T x)

/-- In centered logarithmic coordinates the auxiliary slope cancels before
the compact-window estimate is applied. -/
theorem osiiAxisPairChronologicalTranslationMajorant_le_centered_exp_mul
    (d k : Nat) [NeZero d] [NeZero k]
    (T : Real) (hT : 1 < T) (R : Real)
    (u x : Fin k -> osiiAxisPairIndex d -> Real)
    (hx : forall i a,
      osiiNarrowTimeCenteredRealLogCoordinate T x i a <= u i a + R) :
    osiiAxisPairChronologicalTranslationMajorant T x <=
      Real.exp R *
        (∑ i : Fin k, ∑ a : osiiAxisPairIndex d, Real.exp (u i a)) := by
  refine (osiiAxisPairChronologicalTranslationMajorant_le_centered_exp_sum
    T hT x).trans ?_
  calc
    (∑ i : Fin k, ∑ a : osiiAxisPairIndex d,
        Real.exp (osiiNarrowTimeCenteredRealLogCoordinate T x i a)) <=
      ∑ i : Fin k, ∑ a : osiiAxisPairIndex d,
        Real.exp R * Real.exp (u i a) := by
          apply Finset.sum_le_sum
          intro i _hi
          apply Finset.sum_le_sum
          intro a _ha
          calc
            Real.exp (osiiNarrowTimeCenteredRealLogCoordinate T x i a) <=
                Real.exp (u i a + R) := Real.exp_le_exp.mpr (hx i a)
            _ = Real.exp R * Real.exp (u i a) := by
              rw [Real.exp_add]
              ring
    _ = Real.exp R *
        (∑ i : Fin k, ∑ a : osiiAxisPairIndex d, Real.exp (u i a)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _hi
      rw [Finset.mul_sum]

end OSReconstruction
