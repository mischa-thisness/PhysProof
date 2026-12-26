/- Added for PhysProof, 2026-12-26; builds on https://github.com/xiyin137/OSreconstruction.
SPDX-License-Identifier: Apache-2.0 -/
module

public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVICanonicalTimeBoundary
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVICanonicalFrequencyTransport
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVMovingSliceCanonicalEdge
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVReducedTranslation
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIOrderedProductReducedSupport

@[expose] public section

/-!
# Output of the one-field construction for chronological data

The input is a `ChronologicalSchwingerData d`: scalar functionals on test
functions flat at equal times, with reflection positivity and one contraction
evolution for each rotated direction. The output is, at every number `k` of
time gaps, a holomorphic continuation in all `k` complex times with values in
the tempered distributions of the spatial differences, its tempered boundary
value at real times, positivity of the energies, and equality with the given
functionals on time-ordered sources.

Rotation covariance, locality and cluster are neither used nor obtained.
-/

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Classical

namespace OSReconstruction

variable {d : ℕ} [NeZero d]

/-- The field `direction_bound` of `ChronologicalSchwingerData` follows from
the arity-linear bounds asked for in `OSArityLinearGrowthCondition`. -/
theorem _root_.ChronologicalSchwingerData.direction_bound_of_growth
    {S : SchwingerFunctions d}
    (direction : ∀ R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ,
      R.transpose * R = 1 → R.det = 1 → DirectionalBranch d S R)
    (s : ℕ) (alpha beta gamma : ℝ) (ha : 0 < alpha) (hb : 0 < beta)
    (hleft : ∀ R hR hdet (n : ℕ) (f : euclideanPositiveTimeSubmodule (d := d) n),
      ‖(direction R hR hdet).left n f‖ ^ 2 ≤
        (alpha * beta ^ (n + n) * ((n + n).factorial : ℝ) ^ gamma) *
          ((2 : ℝ) ^ ((n + n) * s + (n + n) * s + 1) *
            ((Finset.Iic ((n + n) * s, (n + n) * s)).sup
              (schwartzSeminormFamily ℝ (NPointDomain d n) ℂ) f.1) ^ 2))
    (hright : ∀ R hR hdet (n : ℕ) (f : euclideanPositiveTimeSubmodule (d := d) n),
      ‖(direction R hR hdet).right n f‖ ^ 2 ≤
        (alpha * beta ^ (n + n) * ((n + n).factorial : ℝ) ^ gamma) *
          ((2 : ℝ) ^ ((n + n) * s + (n + n) * s + 1) *
            ((Finset.Iic ((n + n) * s, (n + n) * s)).sup
              (schwartzSeminormFamily ℝ (NPointDomain d n) ℂ) f.1) ^ 2)) :
    ∀ n : ℕ, ∃ (L : ℕ) (K : ℝ), 0 ≤ K ∧
      ∀ (R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (hR : R.transpose * R = 1)
        (hdet : R.det = 1) (f : euclideanPositiveTimeSubmodule (d := d) n),
        ‖(direction R hR hdet).left n f‖ ^ 2 ≤ K * ((Finset.Iic (L, L)).sup
            (schwartzSeminormFamily ℝ (NPointDomain d n) ℂ) f.1) ^ 2 ∧
        ‖(direction R hR hdet).right n f‖ ^ 2 ≤ K * ((Finset.Iic (L, L)).sup
            (schwartzSeminormFamily ℝ (NPointDomain d n) ℂ) f.1) ^ 2 := by
  intro n
  refine ⟨(n + n) * s, (alpha * beta ^ (n + n) * ((n + n).factorial : ℝ) ^ gamma) *
    (2 : ℝ) ^ ((n + n) * s + (n + n) * s + 1), by positivity, ?_⟩
  intro R hR hdet f
  constructor
  · rw [mul_assoc]
    exact hleft R hR hdet n f
  · rw [mul_assoc]
    exact hright R hR hdet n f

/-- What the construction gives with `k` time gaps, that is for `k + 1` points. -/
structure ChronologicalContinuation (OS : ChronologicalSchwingerData d) (k : ℕ) where
  /-- The continuation: complex time gaps to spatial distributions. -/
  stage : OSIITimeContinuationStage d k
  /-- It is defined and weakly holomorphic for all gaps of positive real part. -/
  growth : OSIIFullTimeStageVladimirovGrowthData stage
  /-- Its tempered boundary value at imaginary gaps. -/
  boundary : OSIIFullTimeStageTemperedBoundaryData stage
  /-- The Fourier transform of the boundary value vanishes unless all `k`
  energies are nonnegative. -/
  energy : Distribution.IsVanishingOn
    (osiiCanonicalFrequencyDistribution boundary.reducedBoundary)
    (osiiCanonicalFrequencyTemporalCylinder d k)ᶜ
  /-- The local real edges, in the form used by the later chapters. -/
  edges : OSIIChapterV.HasCanonicalReducedCompactStageEdges OS stage

/-- The energies in `osiiCanonicalFrequencyTemporalCylinder` are the time
components of the momenta, particle by particle. -/
theorem mem_temporalCylinder_iff {k : ℕ} (p : Fin (k * (d + 1)) → ℝ) :
    p ∈ osiiCanonicalFrequencyTemporalCylinder d k ↔
      ∀ j : Fin k, 0 ≤ p (finProdFinEquiv (j, 0)) := by
  have htime : ∀ j : Fin k, (osiiFullFlatToTimeSpatialCLE d k p).1 j =
      p (finProdFinEquiv (j, 0)) := by
    intro j
    let z := osiiFullFlatTimeSpatialReindexCLE d k p
    have hs := section43TimeSpatialFlatCLE_splitFirst d k
      ((section43TimeSpatialFlatCLE d k).symm z).1
      ((section43TimeSpatialFlatCLE d k).symm z).2
    simp only [Prod.mk.eta, ContinuousLinearEquiv.apply_symm_apply] at hs
    change ((section43TimeSpatialFlatCLE d k).symm z).1 j = _
    rw [← hs]
    change (osiiFullFlatTimeSpatialReindexCLE d k p) (Fin.castAdd (k * d) j) = _
    rw [← osiiFullFlatTimeSpatialIndexEquiv_time j]
    exact Equiv.piCongrLeft_apply_apply (fun _ : Fin (k + k * d) => ℝ)
      (osiiFullFlatTimeSpatialIndexEquiv d k) p (finProdFinEquiv (j, 0))
  change (osiiFullFlatToTimeSpatialCLE d k p).1 ∈ DualConeFlat (osiiTimePositiveCone k) ↔ _
  rw [dualConeFlat_osiiTimePositiveCone]
  change (∀ j : Fin k, 0 ≤ (osiiFullFlatToTimeSpatialCLE d k p).1 j) ↔ _
  simp only [htime]

namespace ChronologicalContinuation

variable {OS : ChronologicalSchwingerData d} {k : ℕ}

/-- The real edge. At positive gaps the continuation is the given functional:
integrating it over the times against the spatial slices of a compactly
supported, strictly time-ordered source gives `S`. -/
theorem integral_eq_schwinger (C : ChronologicalContinuation OS k)
    (f : ZeroDiagonalSchwartz d (k + 1))
    (hcompact : HasCompactSupport (f.1 : NPointDomain d (k + 1) → ℂ))
    (horder : ∀ x ∈ tsupport (f.1 : NPointDomain d (k + 1) → ℂ),
      ∀ i j : Fin (k + 1), i < j → x i 0 < x j 0) :
    (∫ τ : Fin k → ℝ, C.stage.distribution (fun i => (τ i : ℂ))
      (osiiFullSourceSpatialSlice (diffVarReduction d k f.1) τ)) = OS.S (k + 1) f := by
  let K := OSIIChapterV.reducedTimeProjectionCLM d k ''
    tsupport (f.1 : NPointDomain d (k + 1) → ℂ)
  have hK : IsCompact K :=
    hcompact.image (OSIIChapterV.reducedTimeProjectionCLM d k).continuous
  have hKpos : K ⊆ section43TimeStrictPositiveRegion k := by
    rintro _ ⟨x, hx, rfl⟩ i
    have h := horder x hx i.castSucc i.succ Fin.castSucc_lt_succ
    change 0 < BHW.reducedDiffMapReal (k + 1) d x i 0
    rw [BHW.reducedDiffMapReal_apply]
    exact sub_pos.mpr h
  obtain ⟨D⟩ := C.edges K hK hKpos
  obtain ⟨E⟩ := OSIIChapterV.CanonicalReducedCompactMovingSliceCutoffData.nonempty D hK
  have hS := OSIIChapterV.movingSliceDistribution_zero_diffVarReduction_eq_schwinger
    D E.cutoff E.cutoff_support E.cutoff_compact E.cutoff_one_on f.1 f.2
    (fun x hx => ⟨x, hx, rfl⟩)
  have hzero : (0 : OSIITimeGapSpace k) ∈
      osiiStageMovingSliceCarrier C.stage E.cutoff := by
    intro tau htau
    simpa using (D.edge.stageEdge tau (E.cutoff_support htau)).1
  rw [osiiStageMovingSliceDistribution_apply_of_mem C.stage E.cutoff E.cutoff_compact 0
    hzero] at hS
  refine Eq.trans ?_ hS
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
  change C.stage.distribution (fun i => (τ i : ℂ))
      (osiiFullSourceSpatialSlice (diffVarReduction d k f.1) τ) =
    E.cutoff τ * C.stage.distribution (0 + osiiPositiveRealTimeEmbed τ)
      (osiiFullSourceSpatialSlice (diffVarReduction d k f.1) τ)
  rw [zero_add]
  by_cases hτ : τ ∈ K
  · rw [E.cutoff_one_on τ hτ, one_mul]
    rfl
  · have hslice : osiiFullSourceSpatialSlice (diffVarReduction d k f.1) τ = 0 := by
      ext η
      rw [osiiFullSourceSpatialSlice_apply]
      by_contra hne
      have hmem := diffVarReduction_tsupport_subset_reducedDiff_image_tsupport_of_compact
        f.1 hcompact (subset_tsupport _ (Function.mem_support.mpr hne))
      obtain ⟨x, hx, hxq⟩ := hmem
      refine hτ ⟨x, hx, ?_⟩
      have hq : BHW.reducedDiffMapReal (k + 1) d x =
          (nPointTimeSpatialCLE (d := d) k).symm (τ, η) := hxq
      rw [OSIIChapterV.reducedTimeProjectionCLM_apply, hq]
      simp [section43QTime]
    rw [hslice]
    simp

end ChronologicalContinuation

/-- The one-field construction for chronological data. The orders of growth in
the times and of the spatial seminorms are linear in the number of gaps. -/
theorem exists_chronologicalContinuation (OS : ChronologicalSchwingerData d)
    (lgc : OSArityLinearGrowthCondition d OS) :
    ∃ (C : ∀ k : ℕ, ChronologicalContinuation OS k) (N M : ℕ), ∀ k : ℕ, k ≠ 0 →
      (C k).growth.polynomialDegree = k * N ∧
      (C k).growth.boundaryDegree = k * N ∧
      (C k).growth.spatialSeminorms = Finset.Iic (k * M + 1, 0) := by
  obtain ⟨initial⟩ :=
    OSIIChapterV.InitialGeneratedLogarithmicStageLevelData.exists_initial_ofOS OS
  let t := (initial.toEquation621UniformPositiveRealSeedData lgc).exponent
  let b := osiiEquation621CanonicalSeedArityRate lgc
  refine ⟨fun k => ⟨initial.toStrictGeneratedFullTimeContinuationStage lgc k,
    initial.toStrictGeneratedFullTimeStageGrowthDataOfOSII lgc k,
    initial.toStrictGeneratedTemperedBoundaryDataOfOSII lgc k, ?_,
    initial.toStrictGeneratedFullTimeContinuationStage_hasCanonicalReducedCompactStageEdges
      lgc k⟩, t + 2 * b, t + d, ?_⟩
  · cases k with
    | zero =>
      intro phi hphi
      have hzero : phi = 0 := by
        ext p
        by_contra hp
        exact hphi (subset_tsupport _ (Function.mem_support.mpr hp))
          ((mem_temporalCylinder_iff p).mpr (fun j => Fin.elim0 j))
      rw [hzero, map_zero]
    | succ q =>
      exact (initial.toStrictGeneratedFullTimeStageGrowthDataOfOSII lgc (q + 1)
        ).osiiCanonicalFrequencyDistribution_isVanishingOn_compl_temporalCylinder
  · intro k hk
    have : NeZero k := ⟨hk⟩
    obtain ⟨h1, h2, h3⟩ :=
      initial.toStrictGeneratedFullTimeStageGrowthDataOfOSII_parameters lgc k
    refine ⟨h1, h2, h3.trans ?_⟩
    congr 2
    change k * t + (k * d + 1) = k * (t + d) + 1
    ring

end OSReconstruction
