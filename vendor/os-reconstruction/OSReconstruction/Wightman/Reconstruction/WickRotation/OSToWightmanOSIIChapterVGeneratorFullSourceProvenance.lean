/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVGeneratorCommonSpatialSource
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIAxisPairMultiGapFullSourceRealEdge

@[expose] public section

noncomputable section

open Complex Filter Set Topology
open scoped Classical

namespace OSReconstruction

variable {d k : ℕ} [NeZero d] [NeZero k]

/-- Fixed data for the full-source realization of one chronological multi-gap
real edge. -/
structure OSIIChronologicalFullSourceLocalizationData (d k : ℕ)
    [NeZero d] [NeZero k] where
  factors : OSIIChronologicalCompactFactors d k
  T : ℝ
  hT : 1 < T
  ordered :
    ∀ a : osiiAxisPairIndex d,
      ∀ i j : Fin (k + 1), i < j →
        ∀ y ∈ tsupport
            ((factors.factors i : SchwartzSpacetime d) :
              SpacetimeDim d → ℂ),
          ∀ z ∈ tsupport
              ((factors.factors j : SchwartzSpacetime d) :
                SpacetimeDim d → ℂ),
            ((osiiAxisPairRotationData T a).matrix.mulVec y) 0 <
              ((osiiAxisPairRotationData T a).matrix.mulVec z) 0

namespace OSIIChronologicalFullSourceLocalizationData

/-- Localize an arbitrary full Schwartz source at one real multi-gap
parameter. -/
noncomputable def localizedCLM
    (P : OSIIChronologicalFullSourceLocalizationData d k)
    (x : Fin k → osiiAxisPairIndex d → ℝ) :
    SchwartzNPoint d (k + 1) →L[ℂ] SchwartzNPoint d (k + 1) :=
  P.factors.sourcewiseLocalizedTranslatedFullCLM P.T x

/-- The same full-source localization, with its ordered-support
zero-diagonal certificate attached. -/
noncomputable def localizedZeroCLM
    (P : OSIIChronologicalFullSourceLocalizationData d k)
    (x : Fin k → osiiAxisPairIndex d → ℝ) :
    SchwartzNPoint d (k + 1) →L[ℂ]
      ZeroDiagonalSchwartz d (k + 1) :=
  P.factors.sourcewiseLocalizedTranslatedFullZeroCLM
    P.T P.hT P.ordered x

@[simp] theorem localizedZeroCLM_coe
    (P : OSIIChronologicalFullSourceLocalizationData d k)
    (x : Fin k → osiiAxisPairIndex d → ℝ)
    (f : SchwartzNPoint d (k + 1)) :
    (P.localizedZeroCLM x f).1 = P.localizedCLM x f := rfl

end OSIIChronologicalFullSourceLocalizationData

namespace OSIIChapterV
namespace GeneratorHermiteHilbertFieldFamilyData

variable {OS : ChronologicalSchwingerData d}

/-- Reindex an ordinary full configuration Schwartz source along a finite
equivalence of its point labels. -/
noncomputable def reindexSchwartzNPointCLM
    {n m : ℕ} (σ : Fin n ≃ Fin m) :
    SchwartzNPoint d n →L[ℂ] SchwartzNPoint d m :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    ((LinearEquiv.funCongrLeft ℝ (SpacetimeDim d) σ
      ).toContinuousLinearEquiv)

@[simp] theorem reindexSchwartzNPointCLM_apply
    {n m : ℕ} (σ : Fin n ≃ Fin m)
    (f : SchwartzNPoint d n) :
    reindexSchwartzNPointCLM (d := d) σ f =
      reindexSchwartz (d := d) σ f := rfl

end GeneratorHermiteHilbertFieldFamilyData
end OSIIChapterV
end OSReconstruction
