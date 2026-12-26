/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVGeneratorAbsoluteSpatialSource
public import Init
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVGeneratorSpatialGrowth
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVReflectedMovingSliceBridge
public import OSReconstruction.SCV.SchwartzFiniteSeminormBound

@[expose] public section

noncomputable section

open Complex Filter Set Topology
open scoped Classical

namespace OSReconstruction
namespace OSIIChapterV

variable {d k : ℕ} [NeZero d]
variable {OS : ChronologicalSchwingerData d}

namespace GeneratorHermiteHilbertFieldFamilyData

/-- Translating a compact chronological time profile preserves compact
support for every parameter value. -/
theorem hasCompactSupport_translatedTimeProfile
    {n : ℕ}
    (hn : 0 < n)
    (g : Section43CompactStrictPositiveTimeSource n)
    (u : Fin (n - 1) → ℝ) :
    HasCompactSupport
      ((SCV.translateSchwartz
          (chronologicalTimeProfileDisplacementOfPositive hn u) g.f :
        SchwartzMap (Fin n → ℝ) ℂ) :
        (Fin n → ℝ) → ℂ) :=
  hasCompactSupport_translateSchwartz g.f g.compact
    (chronologicalTimeProfileDisplacementOfPositive hn u)

/-- The global left coordinates of one generator split tend to zero with the
global real parameter. -/
theorem tendsto_leftRealCoordinates_zero
    (i : GeneratorIndex k) :
    Tendsto i.leftRealCoordinates (𝓝 0) (𝓝 0) := by
  have hcontinuous : Continuous i.leftRealCoordinates := by
    unfold GeneratorIndex.leftRealCoordinates
    fun_prop
  have hzero :
      i.leftRealCoordinates (0 : Fin k → ℝ) = 0 := by
    ext a
    simp [GeneratorIndex.leftRealCoordinates]
  rw [← hzero]
  exact hcontinuous.continuousAt

/-- The global right coordinates of one generator split tend to zero with the
global real parameter. -/
theorem tendsto_rightRealCoordinates_zero
    (i : GeneratorIndex k) :
    Tendsto i.rightRealCoordinates (𝓝 0) (𝓝 0) := by
  have hcontinuous : Continuous i.rightRealCoordinates := by
    unfold GeneratorIndex.rightRealCoordinates
    fun_prop
  have hzero :
      i.rightRealCoordinates (0 : Fin k → ℝ) = 0 := by
    ext b
    simp [GeneratorIndex.rightRealCoordinates]
  rw [← hzero]
  exact hcontinuous.continuousAt

/-- The endpoint displacement of the translated left profile is linear in the
global real generator parameter.  Bundling it as a CLM exposes one fixed
operator norm for all later growth estimates. -/
noncomputable def translatedLeftEndpointDisplacementCLM
    (i : GeneratorIndex k) :
    (Fin k → ℝ) →L[ℝ] (Fin i.n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun τ =>
        (section43ScalarDiffCLE i.n).symm
          (chronologicalTimeProfileDisplacementOfPositive i.hn
            (i.leftRealCoordinates τ))
      map_add' := by
        intro τ υ
        rw [← (section43ScalarDiffCLE i.n).symm.map_add]
        congr 1
        ext j
        unfold chronologicalTimeProfileDisplacementOfPositive
        simp only [Pi.add_apply]
        let q : Fin (i.n - 1 + 1) :=
          Fin.cast (Nat.sub_add_cancel i.hn).symm j
        change
          -(Fin.cases (0 : ℝ) (i.leftRealCoordinates (τ + υ)) q : ℝ) =
            -(Fin.cases (0 : ℝ) (i.leftRealCoordinates τ) q : ℝ) +
              -(Fin.cases (0 : ℝ) (i.leftRealCoordinates υ) q : ℝ)
        refine Fin.cases ?_ ?_ q
        · simp
        · intro a
          simp [GeneratorIndex.leftRealCoordinates]
      map_smul' := by
        intro c τ
        rw [← (section43ScalarDiffCLE i.n).symm.map_smul]
        congr 1
        ext j
        unfold chronologicalTimeProfileDisplacementOfPositive
        simp only [Pi.smul_apply]
        let q : Fin (i.n - 1 + 1) :=
          Fin.cast (Nat.sub_add_cancel i.hn).symm j
        change
          -(Fin.cases (0 : ℝ) (i.leftRealCoordinates (c • τ)) q : ℝ) =
            c * -(Fin.cases (0 : ℝ) (i.leftRealCoordinates τ) q : ℝ)
        refine Fin.cases ?_ ?_ q
        · simp
        · intro a
          simp [GeneratorIndex.leftRealCoordinates, smul_eq_mul] }

@[simp] theorem translatedLeftEndpointDisplacementCLM_apply
    (i : GeneratorIndex k)
    (τ : Fin k → ℝ) :
    translatedLeftEndpointDisplacementCLM i τ =
      (section43ScalarDiffCLE i.n).symm
        (chronologicalTimeProfileDisplacementOfPositive i.hn
          (i.leftRealCoordinates τ)) :=
  rfl

/-- Every open neighborhood of zero in the finite real parameter space meets
the strict-positive orthant. -/
theorem open_inter_strictPositive_nonempty
    (V : Set (Fin k → ℝ))
    (hVopen : IsOpen V)
    (h0V : (0 : Fin k → ℝ) ∈ V) :
    (V ∩ section43TimeStrictPositiveRegion k).Nonempty := by
  obtain ⟨ε, hε, hball⟩ :=
    Metric.mem_nhds_iff.mp (hVopen.mem_nhds h0V)
  let τ : Fin k → ℝ := fun _ => ε / 2
  refine ⟨τ, hball ?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right]
    calc
      ‖τ‖ ≤ ‖ε / 2‖ := by
        simpa [τ] using
          (pi_norm_const_le (ι := Fin k) (ε / 2 : ℝ))
      _ = ε / 2 := by
        rw [Real.norm_of_nonneg]
        linarith
      _ < ε := by linarith
  · intro j
    exact half_pos hε

/-- Reindex the point variables of an honest zero-diagonal source by a finite
equivalence. -/
noncomputable def reindexZeroDiagonalSchwartzCLM
    {n m : ℕ} (σ : Fin n ≃ Fin m) :
    ZeroDiagonalSchwartz d n →L[ℂ]
      ZeroDiagonalSchwartz d m :=
  (((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      ((LinearEquiv.funCongrLeft ℝ (SpacetimeDim d) σ
        ).toContinuousLinearEquiv)).comp
      (zeroDiagonalSubmodule d n).subtypeL).codRestrict
    (zeroDiagonalSubmodule d m)
    (fun f =>
      VanishesToInfiniteOrderOnCoincidence.compCLMOfContinuousLinearEquiv
        f.2 σ))

@[simp] theorem reindexZeroDiagonalSchwartzCLM_coe
    {n m : ℕ} (σ : Fin n ≃ Fin m)
    (f : ZeroDiagonalSchwartz d n) :
    (reindexZeroDiagonalSchwartzCLM (d := d) σ f).1 =
      reindexSchwartz (d := d) σ f.1 := rfl

/-- Reindexing by the canonical equivalence induced by an equality of
arities does not change the Schwinger value. -/
theorem schwinger_reindex_finCongr
    (OS : ChronologicalSchwingerData d)
    {n m : ℕ}
    (h : n = m)
    (f : ZeroDiagonalSchwartz d n) :
    OS.S m
        (reindexZeroDiagonalSchwartzCLM (d := d) (finCongr h) f) =
      OS.S n f := by
  subst m
  have hreindex :
      reindexZeroDiagonalSchwartzCLM
          (d := d) (finCongr rfl) f =
        f := by
    apply Subtype.ext
    ext x
    rfl
  rw [hreindex]

end GeneratorHermiteHilbertFieldFamilyData

end OSIIChapterV
end OSReconstruction
