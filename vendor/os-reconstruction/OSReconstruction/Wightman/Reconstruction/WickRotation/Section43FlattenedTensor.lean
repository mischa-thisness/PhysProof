/- Added for PhysProof, 2026-12-26; builds on https://github.com/xiyin137/OSreconstruction.
SPDX-License-Identifier: Apache-2.0 -/
module

public import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43SpectralFactorization

@[expose] public section

noncomputable section

open scoped Topology FourierTransform LineDeriv
open Set MeasureTheory Filter

namespace OSReconstruction

/-- Unreindexed form of the flattened conjugate tensor product: the flat
`n+m`-point tensor is the inverse reindex of the Borchers-conjugated left
tensor product with the right factor. -/
theorem flatten_conjTensorProduct_eq_reindex_tensor
    (d n m : ℕ) [NeZero d]
    (φ : SchwartzNPoint d n) (ψ : SchwartzNPoint d m) :
    flattenSchwartzNPoint (d := d) (φ.conjTensorProduct ψ) =
      reindexSchwartzFin
        (by ring : n * (d + 1) + m * (d + 1) =
          (n + m) * (d + 1))
        (((flattenSchwartzNPoint (d := d) φ.borchersConj).tensorProduct
          (flattenSchwartzNPoint (d := d) ψ))) := by
  ext x
  rw [flattenSchwartzNPoint_apply, reindexSchwartzFin_apply,
    SchwartzMap.tensorProduct_apply, flattenSchwartzNPoint_apply,
    flattenSchwartzNPoint_apply, SchwartzMap.borchersConj_apply,
    SchwartzMap.conjTensorProduct_apply]
  apply congrArg₂ (· * ·)
  · apply congrArg (starRingEnd ℂ)
    apply congrArg φ
    funext i j
    apply congrArg x
    apply Fin.ext
    simp [finProdFinEquiv]
  · apply congrArg ψ
    funext i j
    apply congrArg x
    apply Fin.ext
    simp [finProdFinEquiv]
    ring

end OSReconstruction
