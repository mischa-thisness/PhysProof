/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
module

public import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43SpectralSupport
public import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43FourierLaplaceTransform
public import OSReconstruction.GeneralResults.FinProductIntegral
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Group.Prod
public import Init
public import OSReconstruction.Wightman.Reconstruction.BlockIntegral
public import OSReconstruction.Wightman.Reconstruction.TranslationInvariantSchwartz
public import OSReconstruction.Wightman.Reconstruction.WickRotation.BHWReducedInput
public import OSReconstruction.SCV.DistributionalEOWKernelRecovery
public import OSReconstruction.SCV.TubeDomainExtension
public import OSReconstruction.SCV.DistributionalEOWSupport
public import Mathlib.Topology.MetricSpace.Thickening
public import OSReconstruction.ComplexLieGroups.Connectedness.BHWPermutation.PermutationBoundary
public import OSReconstruction.ComplexLieGroups.Connectedness.BHWPermutation.LorentzSliceBoundary

@[expose] public section

noncomputable section

open scoped Topology FourierTransform
open Set MeasureTheory

namespace OSReconstruction

variable {d : ℕ} [NeZero d]

/-- Split `Fin (d + 1)` into its time coordinate and spatial coordinates. -/
def section43FinSuccTimeSpatialEquiv (d : ℕ) :
    Fin (d + 1) ≃ PUnit.{1} ⊕ Fin d where
  toFun μ :=
    if h : μ = 0 then Sum.inl PUnit.unit
    else Sum.inr ⟨μ.val - 1, by
      have hμ : μ.val < d + 1 := μ.isLt
      have hpos : 0 < μ.val := by
        exact Nat.pos_of_ne_zero (by
          intro hzero
          apply h
          exact Fin.ext hzero)
      omega⟩
  invFun s :=
    match s with
    | Sum.inl _ => 0
    | Sum.inr μ => Fin.succ μ
  left_inv := by
    intro μ
    by_cases h : μ = 0
    · simp [h]
    · simp [h]
      apply Fin.ext
      have hpos : 0 < μ.val := by
        exact Nat.pos_of_ne_zero (by
          intro hzero
          apply h
          exact Fin.ext hzero)
      simp
      omega
  right_inv := by
    intro s
    cases s with
    | inl u =>
        cases u
        simp
    | inr μ =>
        simp [Fin.succ_ne_zero]

@[simp] theorem section43FinSuccTimeSpatialEquiv_zero (d : ℕ) :
    section43FinSuccTimeSpatialEquiv d (0 : Fin (d + 1)) =
      Sum.inl PUnit.unit := by
  simp [section43FinSuccTimeSpatialEquiv]

@[simp] theorem section43FinSuccTimeSpatialEquiv_succ (d : ℕ) (μ : Fin d) :
    section43FinSuccTimeSpatialEquiv d (Fin.succ μ) = Sum.inr μ := by
  simp [section43FinSuccTimeSpatialEquiv, Fin.succ_ne_zero]

/-- Split a spacetime index into a time-coordinate index or a spatial-coordinate
index. -/
def section43TimeSpatialIndexEquiv (d n : ℕ) :
    Fin n × Fin (d + 1) ≃ Fin n ⊕ (Fin n × Fin d) :=
  (((Equiv.refl (Fin n)).prodCongr (section43FinSuccTimeSpatialEquiv d)).trans
      (Equiv.prodSumDistrib (Fin n) PUnit.{1} (Fin d))).trans
    (Equiv.sumCongr (Equiv.prodPUnit (Fin n)) (Equiv.refl (Fin n × Fin d)))

@[simp] theorem section43TimeSpatialIndexEquiv_time
    (d n : ℕ) (i : Fin n) :
    section43TimeSpatialIndexEquiv d n (i, (0 : Fin (d + 1))) =
      Sum.inl i := by
  simp [section43TimeSpatialIndexEquiv]

@[simp] theorem section43TimeSpatialIndexEquiv_spatial
    (d n : ℕ) (i : Fin n) (μ : Fin d) :
    section43TimeSpatialIndexEquiv d n (i, Fin.succ μ) =
      Sum.inr (i, μ) := by
  simp [section43TimeSpatialIndexEquiv]

@[simp] theorem section43TimeSpatialIndexEquiv_symm_time
    (d n : ℕ) (i : Fin n) :
    (section43TimeSpatialIndexEquiv d n).symm (Sum.inl i) =
      (i, (0 : Fin (d + 1))) := by
  rw [Equiv.symm_apply_eq]
  exact section43TimeSpatialIndexEquiv_time d n i

@[simp] theorem section43TimeSpatialIndexEquiv_symm_spatial
    (d n : ℕ) (i : Fin n) (μ : Fin d) :
    (section43TimeSpatialIndexEquiv d n).symm (Sum.inr (i, μ)) =
      (i, Fin.succ μ) := by
  rw [Equiv.symm_apply_eq]
  exact section43TimeSpatialIndexEquiv_spatial d n i μ

theorem section43_volume_map_curry_symm (α β : Type*)
    [Fintype α] [Fintype β] :
    (volume : Measure (α → β → ℝ)).map
      (MeasurableEquiv.curry α β ℝ).symm =
    (volume : Measure (α × β → ℝ)) := by
  symm
  apply MeasureTheory.Measure.pi_eq
  intro s hs
  rw [MeasureTheory.Measure.map_apply
    (MeasurableEquiv.curry α β ℝ).symm.measurable
    (MeasurableSet.univ_pi hs)]
  have h_preimage : (MeasurableEquiv.curry α β ℝ).symm ⁻¹'
      (Set.univ.pi s) = Set.univ.pi (fun i => Set.univ.pi (fun j => s (i, j))) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_univ_pi, MeasurableEquiv.coe_curry_symm,
      Function.uncurry]
    exact ⟨fun h i j => h (i, j), fun h ⟨i, j⟩ => h i j⟩
  rw [h_preimage, MeasureTheory.volume_pi_pi]
  simp_rw [MeasureTheory.volume_pi_pi]
  rw [← Finset.prod_product', ← Finset.univ_product_univ]

/-- Function-space version of the time/spatial split for `NPointDomain`. -/
noncomputable def section43TimeSpatialFunctionMeasurableEquiv
    (d n : ℕ) :
    NPointDomain d n ≃ᵐ
      (Fin n → ℝ) × (Fin n × Fin d → ℝ) :=
  ((MeasurableEquiv.curry (Fin n) (Fin (d + 1)) ℝ).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ)
        (section43TimeSpatialIndexEquiv d n))).trans
    (MeasurableEquiv.sumPiEquivProdPi
      (fun _ : Fin n ⊕ (Fin n × Fin d) => ℝ))

@[simp] theorem section43TimeSpatialFunctionMeasurableEquiv_apply_fst
    (d n : ℕ) (x : NPointDomain d n) :
    (section43TimeSpatialFunctionMeasurableEquiv d n x).1 =
      fun i : Fin n => x i 0 := by
  ext i
  change
    (Equiv.piCongrLeft (fun _ => ℝ) (section43TimeSpatialIndexEquiv d n)
      (Function.uncurry x) (Sum.inl i)) = x i 0
  rw [Equiv.piCongrLeft_apply_eq_cast]
  simp

@[simp] theorem section43TimeSpatialFunctionMeasurableEquiv_apply_snd
    (d n : ℕ) (x : NPointDomain d n) :
    (section43TimeSpatialFunctionMeasurableEquiv d n x).2 =
      fun p : Fin n × Fin d => x p.1 (Fin.succ p.2) := by
  ext p
  rcases p with ⟨i, μ⟩
  change
    (Equiv.piCongrLeft (fun _ => ℝ) (section43TimeSpatialIndexEquiv d n)
      (Function.uncurry x) (Sum.inr (i, μ))) = x i (Fin.succ μ)
  rw [Equiv.piCongrLeft_apply_eq_cast]
  simp

/-- The function-space time/spatial split preserves product Lebesgue measure. -/
theorem section43TimeSpatialFunctionMeasurableEquiv_measurePreserving
    (d n : ℕ) :
    MeasurePreserving
      (section43TimeSpatialFunctionMeasurableEquiv d n)
      (volume : Measure (NPointDomain d n))
      (volume : Measure ((Fin n → ℝ) × (Fin n × Fin d → ℝ))) := by
  unfold section43TimeSpatialFunctionMeasurableEquiv
  have h_uncurry :
      MeasurePreserving
        (MeasurableEquiv.curry (Fin n) (Fin (d + 1)) ℝ).symm
        (volume : Measure (NPointDomain d n))
        (volume : Measure (Fin n × Fin (d + 1) → ℝ)) := by
    refine ⟨(MeasurableEquiv.curry (Fin n) (Fin (d + 1)) ℝ).symm.measurable, ?_⟩
    exact section43_volume_map_curry_symm (Fin n) (Fin (d + 1))
  exact
    (h_uncurry.trans
      (MeasureTheory.volume_measurePreserving_piCongrLeft
        (fun _ => ℝ) (section43TimeSpatialIndexEquiv d n))).trans
      (MeasureTheory.volume_measurePreserving_sumPiEquivProdPi
        (fun _ : Fin n ⊕ (Fin n × Fin d) => ℝ))

/-- The canonical measurable equivalence between finite Euclidean coordinates
and the corresponding function space, with the direction used by
`nPointTimeSpatialCLE`. -/
noncomputable def section43EuclideanSpaceMeasurableEquiv
    (ι : Type*) [Fintype ι] :
    EuclideanSpace ℝ ι ≃ᵐ (ι → ℝ) :=
  (EuclideanSpace.equiv (ι := ι) (𝕜 := ℝ)).toHomeomorph.toMeasurableEquiv

/-- The canonical Euclidean coordinate equivalence preserves Lebesgue measure. -/
theorem section43EuclideanSpaceMeasurableEquiv_measurePreserving
    (ι : Type*) [Fintype ι] :
    MeasurePreserving
      (section43EuclideanSpaceMeasurableEquiv ι)
      (volume : Measure (EuclideanSpace ℝ ι))
      (volume : Measure (ι → ℝ)) := by
  unfold section43EuclideanSpaceMeasurableEquiv
  change MeasurePreserving (EuclideanSpace.equiv (ι := ι) (𝕜 := ℝ)) volume volume
  exact EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι

/-- The measurable time/spatial split with the spatial block in the
`EuclideanSpace` surface used by `partialFourierSpatial_fun`. -/
noncomputable def section43NPointTimeSpatialMeasurableEquiv
    (d n : ℕ) [NeZero d] :
    NPointDomain d n ≃ᵐ
      (Fin n → ℝ) × EuclideanSpace ℝ (Fin n × Fin d) :=
  (section43TimeSpatialFunctionMeasurableEquiv d n).trans
    (MeasurableEquiv.prodCongr
      (MeasurableEquiv.refl (Fin n → ℝ))
      (section43EuclideanSpaceMeasurableEquiv (Fin n × Fin d)).symm)

@[simp] theorem section43NPointTimeSpatialMeasurableEquiv_apply
    (d n : ℕ) [NeZero d] (x : NPointDomain d n) :
    section43NPointTimeSpatialMeasurableEquiv d n x =
      nPointTimeSpatialCLE (d := d) n x := by
  ext i
  · change (section43TimeSpatialFunctionMeasurableEquiv d n x).1 i = x i 0
    simp
  · change
      (((section43EuclideanSpaceMeasurableEquiv (Fin n × Fin d)).symm
          ((section43TimeSpatialFunctionMeasurableEquiv d n x).2)).ofLp i) =
        x i.1 (Fin.succ i.2)
    simp [section43EuclideanSpaceMeasurableEquiv]

/-- The time/spatial split preserves product Lebesgue measure. -/
theorem section43NPointTimeSpatialCLE_measurePreserving
    (d n : ℕ) [NeZero d] :
    MeasurePreserving
      (section43NPointTimeSpatialMeasurableEquiv d n)
      (volume : Measure (NPointDomain d n))
      (volume : Measure
        ((Fin n → ℝ) × EuclideanSpace ℝ (Fin n × Fin d))) := by
  unfold section43NPointTimeSpatialMeasurableEquiv
  exact
    (section43TimeSpatialFunctionMeasurableEquiv_measurePreserving d n).trans
      ((MeasurePreserving.id (volume : Measure (Fin n → ℝ))).prod
        (section43EuclideanSpaceMeasurableEquiv_measurePreserving (Fin n × Fin d)).symm)

@[simp] theorem section43NPointTimeSpatialMeasurableEquiv_symm_apply_time
    (d n : ℕ) [NeZero d]
    (p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin n × Fin d))
    (k : Fin n) :
    ((section43NPointTimeSpatialMeasurableEquiv d n).symm p) k 0 =
      p.1 k := by
  have h :=
    congrArg Prod.fst
      ((section43NPointTimeSpatialMeasurableEquiv d n).apply_symm_apply p)
  change (section43TimeSpatialFunctionMeasurableEquiv d n
    ((section43NPointTimeSpatialMeasurableEquiv d n).symm p)).1 = p.1 at h
  exact congrFun h k

@[simp] theorem section43NPointTimeSpatialMeasurableEquiv_symm_apply_spatial
    (d n : ℕ) [NeZero d]
    (p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin n × Fin d))
    (i : Fin n × Fin d) :
    ((section43NPointTimeSpatialMeasurableEquiv d n).symm p) i.1
        (Fin.succ i.2) =
      (EuclideanSpace.equiv (ι := Fin n × Fin d) (𝕜 := ℝ) p.2) i := by
  have h :=
    congrArg Prod.snd
      ((section43NPointTimeSpatialMeasurableEquiv d n).apply_symm_apply p)
  change ((section43EuclideanSpaceMeasurableEquiv (Fin n × Fin d)).symm
    (section43TimeSpatialFunctionMeasurableEquiv d n
      ((section43NPointTimeSpatialMeasurableEquiv d n).symm p)).2) = p.2 at h
  have h2 := congrArg (section43EuclideanSpaceMeasurableEquiv (Fin n × Fin d)) h
  simp [section43EuclideanSpaceMeasurableEquiv] at h2
  have hcoord :=
    congrArg
      (fun v : EuclideanSpace ℝ (Fin n × Fin d) =>
        (EuclideanSpace.equiv (ι := Fin n × Fin d) (𝕜 := ℝ) v) i)
      h2
  simpa [section43EuclideanSpaceMeasurableEquiv] using hcoord

/-- Applying the unscaled cumulative-tail map to the inverse scaled
Section-4.3 cumulative-tail coordinates removes exactly the spatial Fourier
normalization. -/
theorem section43RawCumulativeTail_of_cumulativeTailMomentum_symm
    (d n : ℕ) [NeZero d] (q : NPointDomain d n) :
    section43RawCumulativeTailMomentumCLE d n
      ((section43CumulativeTailMomentumCLE d n).symm q) =
    (section43SpatialFourierScaleCLE d n).symm q := by
  rw [section43CumulativeTailMomentumCLE]
  simp

end OSReconstruction
