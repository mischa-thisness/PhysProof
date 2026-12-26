/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIBlockRadialMultiGapBoundedMZ
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIUniformE0PrimeDegree

@[expose] public section

noncomputable section

open Complex Metric Set
open scoped Classical

namespace OSReconstruction

/-- One coefficient and three rates, chosen before arity, for the actual
centered-window packet bounds. This is the input needed by the quantitative
VI.1 density construction. -/
structure OSIIUniformMultiGapGrowthData
    (d : Nat) [NeZero d]
    (OS : ChronologicalSchwingerData d)
    (lgc : OSLinearGrowthCondition d OS) where
  coefficient : Real
  arityRate : Nat
  scaleRate : Nat
  growthRate : Nat
  coefficient_nonneg : 0 <= coefficient
  toScaleBoundData : ∀ (k : Nat) [NeZero k],
    OSIIStep4MultiGapCenteredWindowScaleBoundData d k OS lgc
  constant_le : ∀ (k : Nat) [NeZero k],
    (toScaleBoundData k).constant <=
      coefficient * (k : Real) ^ (k * arityRate)
  scaleDegree_eq : ∀ (k : Nat) [NeZero k],
    (toScaleBoundData k).scaleDegree = k * scaleRate
  growthDegree_eq : ∀ (k : Nat) [NeZero k],
    (toScaleBoundData k).growthDegree = k * growthRate

/-- Corrected arity-linear E0' supplies the all-arity packet data. The
reflected point arities remain visible in the source theorem; the split
identity then gives the same coefficient and rates at every gap. -/
theorem nonempty_arityLinearUniformMultiGapGrowthData
    (d : Nat) [NeZero d]
    (OS : ChronologicalSchwingerData d)
    (lgc : OSLinearGrowthCondition d OS) :
    Nonempty (OSIIUniformMultiGapGrowthData d OS lgc) := by
  obtain ⟨A, hA, beta, hchart⟩ :=
    exists_selectedBlockAxisPairCoordinateChartBound_fixedArityMajorant
      d OS lgc
  let Q := 2 * (3 * (d + 1) + 4 * lgc.sobolev_index)
  let R := 8 * lgc.sobolev_index
  have hdata : ∀ (k : Nat) [NeZero k],
      ∃ G : OSIIStep4MultiGapCenteredWindowScaleBoundData d k OS lgc,
        G.constant = A * (k : Real) ^ (k * beta) ∧
        G.scaleDegree = k * Q ∧ G.growthDegree = k * R := by
    intro k inst
    let C := A * (k : Real) ^ (k * beta)
    have hC : 0 <= C := mul_nonneg hA (by positivity)
    refine ⟨{
      constant := C
      scaleDegree := k * Q
      growthDegree := k * R
      constant_nonneg := hC
      bound := ?_ }, rfl, rfl, rfl⟩
    intro rho hrho hrho_le center y y' hcenter hp D u x windowRadius hx q w hw
    let i := q.1
    let spectator := osiiStep4MultiGapSpectatorCenter d D.T x i center
    let splitCenter := osiiStep4MultiGapSplitCoordinates (d + 1) i spectator
    let splitY := osiiStep4MultiGapSplitCoordinates (d + 1) i y
    let splitY' := osiiStep4MultiGapSplitCoordinates (d + 1) i y'
    let hsplit := osiiStep4MultiGapSplitCoordinates_time_lower d k i spectator
      (osiiStep4MultiGapSpectatorCenter_time_lower
        d k D.T D.hT x i center hcenter)
    have hlocal := (D.spectatorPackage x i).norm_flatTubeBranch_coordinateChart_le
      OS lgc q.2 (x i) w hw
    rw [((D.spectatorPackage x i).toSemigroupPacketFamily OS lgc
      ).toDirectionalBranchFamily.flatTubeBranch_coordinate_line_eq_branch
        (x i) q.2 hw] at hlocal
    have hbranch :
        norm ((D.packetFamily OS lgc).logBranch x q
          (osiiAxisPairMultiGapUpdate
            (osiiAxisPairSimultaneousLogRealEmbed x) q w)) <=
          (D.spectatorPackage x i).flatTubeBranchCoordinateChartBound OS q.2 := by
      simpa [i, OSIIStep4MultiGapSelectedCommonSlopeData.packetFamily,
        OSIIAxisPairMultiGapSemigroupPacketFamily.logBranch,
        OSIIAxisPairGapRotatedSourcePacket.branch,
        OSIIAxisPairSemigroupPacketFamily.toDirectionalBranchFamily,
        OSIIAxisPairSemigroupPacketFamily.logBranch,
        osiiAxisPairMultiGapUpdate] using hlocal
    have hsource :
        (D.spectatorPackage x i).flatTubeBranchCoordinateChartBound OS q.2 <=
          C * (16 / rho) ^ (k * Q) * (1 + norm splitCenter) ^ (k * R) := by
      simpa [C, Q, R, i, spectator, splitCenter, splitY, splitY', hsplit,
        osiiStep4MultiGap_split_count, Nat.mul_assoc, Nat.mul_left_comm,
        Nat.mul_comm] using
        hchart i.val (osiiStep4MultiGapAfterCount i) hrho hrho_le
          splitCenter splitY splitY' hsplit (D.spectatorPackage x i) q.2
    have hcenterNorm : norm splitCenter <= norm center +
        osiiAxisPairChronologicalTranslationMajorant D.T x :=
      (norm_osiiStep4MultiGapSplitCoordinates_le (d + 1) i spectator).trans
        (norm_osiiStep4MultiGapSpectatorCenter_le_majorant
          d k D.T x i center)
    have hmajorant :=
      osiiAxisPairChronologicalTranslationMajorant_le_centered_exp_mul
        d k D.T D.hT windowRadius u x hx
    have hbase : 1 + norm splitCenter <=
        1 + norm center + Real.exp windowRadius *
          (∑ j : Fin k, ∑ a : osiiAxisPairIndex d, Real.exp (u j a)) := by
      linarith
    exact (hbranch.trans hsource).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hbase (k * R))
        (mul_nonneg hC (pow_nonneg (by positivity) _)))
  choose G hG using hdata
  exact ⟨{
    coefficient := A
    arityRate := beta
    scaleRate := Q
    growthRate := R
    coefficient_nonneg := hA
    toScaleBoundData := G
    constant_le := fun k => (hG k).1.le
    scaleDegree_eq := fun k => (hG k).2.1
    growthDegree_eq := fun k => (hG k).2.2 }⟩

/-- A single chosen all-arity packet bound from the genuine public input. -/
noncomputable def osiiArityLinearUniformMultiGapGrowthData
    (d : Nat) [NeZero d]
    (OS : ChronologicalSchwingerData d)
    (lgc : OSLinearGrowthCondition d OS) :
    OSIIUniformMultiGapGrowthData d OS lgc :=
  Classical.choice (nonempty_arityLinearUniformMultiGapGrowthData d OS lgc)

end OSReconstruction
