/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43Codomain
public import OSReconstruction.SCV.PartialFourierSpatial
public import OSReconstruction.SCV.FourierSupportCone
public import OSReconstruction.SCV.PaleyWienerSchwartz
public import OSReconstruction.ComplexLieGroups.DifferenceCoordinatesReduced
public import OSReconstruction.Wightman.Reconstruction.ForwardTubeDistributions
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Data.Fin.Rev
public import OSReconstruction.Wightman.Reconstruction.WickRotation.EuclideanPositiveTime
public import OSReconstruction.SCV.PaleyWiener
public import Mathlib.Topology.Algebra.Module.Basic

@[expose] public section

noncomputable section

open scoped Topology FourierTransform LineDeriv
open Set MeasureTheory

namespace OSReconstruction

variable {d : ℕ} [NeZero d]

/-- The real difference-coordinate map used in OS I `(4.19)`.

This is only a local name for the existing BHW real difference-coordinate
equivalence, specialized to the `NPointDomain` abbreviation. -/
noncomputable abbrev section43DiffCoordRealCLE (d n : ℕ) :
    NPointDomain d n ≃L[ℝ] NPointDomain d n :=
  BHW.realDiffCoordCLE n d

@[simp] theorem section43DiffCoordRealCLE_apply (d n : ℕ)
    (x : NPointDomain d n) (k : Fin n) (μ : Fin (d + 1)) :
    section43DiffCoordRealCLE d n x k μ =
      if _hk : k.val = 0 then x k μ
      else x k μ - x ⟨k.val - 1, by omega⟩ μ := by
  simp [section43DiffCoordRealCLE]

@[simp] theorem section43DiffCoordRealCLE_symm_apply (d n : ℕ)
    (ξ : NPointDomain d n) (k : Fin n) (μ : Fin (d + 1)) :
    (section43DiffCoordRealCLE d n).symm ξ k μ =
      ∑ j : Fin (k.val + 1), ξ ⟨j.val, by omega⟩ μ := by
  simp [section43DiffCoordRealCLE]

/-- Pull a positive-time Euclidean test function back to difference coordinates.

This is the `f ↦ f⁺` step in OS I `(4.19)`. -/
noncomputable def section43DiffPullbackCLM (d n : ℕ) [NeZero d] :
    euclideanPositiveTimeSubmodule (d := d) n →L[ℂ] SchwartzNPoint d n :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (section43DiffCoordRealCLE d n).symm).comp
    (euclideanPositiveTimeSubmodule (d := d) n).subtypeL

@[simp] theorem section43DiffPullbackCLM_apply (d n : ℕ) [NeZero d]
    (f : euclideanPositiveTimeSubmodule (d := d) n)
    (ξ : NPointDomain d n) :
    section43DiffPullbackCLM d n f ξ =
      f.1 ((section43DiffCoordRealCLE d n).symm ξ) := by
  simp [section43DiffPullbackCLM, SchwartzMap.compCLMOfContinuousLinearEquiv_apply]

/-- Time coordinates after the standard time/spatial splitting. -/
def section43QTime (d n : ℕ) [NeZero d] (q : NPointDomain d n) : Fin n → ℝ :=
  (nPointTimeSpatialCLE (d := d) n q).1

/-- Spatial coordinates after the standard time/spatial splitting. -/
def section43QSpatial (d n : ℕ) [NeZero d] (q : NPointDomain d n) :
    EuclideanSpace ℝ (Fin n × Fin d) :=
  (nPointTimeSpatialCLE (d := d) n q).2

@[simp] theorem section43QSpatial_apply (d n : ℕ) [NeZero d]
    (q : NPointDomain d n) (p : Fin n × Fin d) :
    (EuclideanSpace.equiv (ι := Fin n × Fin d) (𝕜 := ℝ)
      (section43QSpatial (d := d) (n := n) q)) p =
      q p.1 (Fin.succ p.2) := by
  simp [section43QSpatial, nPointTimeSpatialCLE]

/-- Reverse the order of the point block.  This turns the existing prefix-sum
difference-coordinate inverse into a tail-sum map. -/
noncomputable def section43PointReverseCLE (d n : ℕ) [NeZero d] :
    NPointDomain d n ≃L[ℝ] NPointDomain d n :=
  (LinearEquiv.funCongrLeft ℝ (Fin (d + 1) → ℝ) Fin.revPerm).toContinuousLinearEquiv

@[simp] theorem section43PointReverseCLE_symm_apply (d n : ℕ) [NeZero d]
    (x : NPointDomain d n) (k : Fin n) :
    (section43PointReverseCLE d n).symm x k = x (Fin.rev k) := by
  rfl

theorem section43_fin_rev_prefix_sum_eq_tail_sum
    {n : ℕ} {A : Type*} [AddCommMonoid A]
    (f : Fin n → A) (j : Fin n) :
    (∑ l : Fin ((Fin.rev j).val + 1),
        f (Fin.rev ⟨l.val, by omega⟩)) =
      ∑ k : Fin n, if j ≤ k then f k else 0 := by
  classical
  rw [← Finset.sum_filter]
  refine Finset.sum_bij
    (fun l (_hl : l ∈ (Finset.univ : Finset (Fin ((Fin.rev j).val + 1)))) =>
      Fin.rev (⟨l.val, by omega⟩ : Fin n)) ?hmem ?hinj ?hsurj ?hval
  · intro l _hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply Fin.le_rev_iff.mpr
    exact Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp l.isLt)
  · intro a _ha b _hb h
    have h' := congrArg Fin.rev h
    simp only [Fin.rev_rev] at h'
    apply Fin.ext
    simpa using congrArg Fin.val h'
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    let a : Fin ((Fin.rev j).val + 1) :=
      ⟨(Fin.rev b).val, Nat.lt_succ_of_le (Fin.mk_le_mk.mp (Fin.rev_le_rev.mpr hb))⟩
    refine ⟨a, Finset.mem_univ _, ?_⟩
    change (⟨a.val, by omega⟩ : Fin n).rev = b
    have hcast : (⟨a.val, by omega⟩ : Fin n) = Fin.rev b := by
      apply Fin.ext
      rfl
    rw [hcast]
    exact Fin.rev_rev b
  · intro _l _hl
    rfl

/-- Unscaled cumulative tail momenta.  In coordinates this is
`q_j = ∑_{k ≥ j} ξ_k`, before the spatial Fourier normalization is applied. -/
noncomputable def section43RawCumulativeTailMomentumCLE (d n : ℕ) [NeZero d] :
    (Fin (n * (d + 1)) → ℝ) ≃L[ℝ] NPointDomain d n :=
  (((_root_.flattenCLEquivReal n (d + 1)).symm).trans
    (section43PointReverseCLE d n)).trans
    (((section43DiffCoordRealCLE d n).symm).trans
      (section43PointReverseCLE d n))

@[simp] theorem section43RawCumulativeTailMomentumCLE_apply
    (d n : ℕ) [NeZero d]
    (ξ : Fin (n * (d + 1)) → ℝ) (j : Fin n) (μ : Fin (d + 1)) :
    section43RawCumulativeTailMomentumCLE d n ξ j μ =
      ∑ k : Fin n,
        if j.val ≤ k.val then ξ (finProdFinEquiv (k, μ)) else 0 := by
  change (∑ l : Fin ((Fin.rev j).val + 1),
      ξ (finProdFinEquiv (Fin.rev ⟨l.val, by omega⟩, μ))) =
    ∑ k : Fin n, if j.val ≤ k.val then ξ (finProdFinEquiv (k, μ)) else 0
  simpa only [Fin.le_iff_val_le_val] using
    section43_fin_rev_prefix_sum_eq_tail_sum
      (fun k : Fin n => ξ (finProdFinEquiv (k, μ))) j

@[simp] theorem section43RawCumulativeTailMomentumCLE_symm_apply
    (d n : ℕ) [NeZero d]
    (q : NPointDomain d n) (k : Fin n) (μ : Fin (d + 1)) :
    (section43RawCumulativeTailMomentumCLE d n).symm q
        (finProdFinEquiv (k, μ)) =
      q k μ - if h : k.val + 1 < n then q ⟨k.val + 1, h⟩ μ else 0 := by
  rw [section43RawCumulativeTailMomentumCLE]
  simp only [ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.symm_symm,
    _root_.flattenCLEquivReal_apply, Equiv.symm_apply_apply]
  rw [section43PointReverseCLE_symm_apply]
  rw [section43DiffCoordRealCLE_apply]
  by_cases hlast : (Fin.rev k).val = 0
  · have hnot : ¬ k.val + 1 < n := by
      have hlast' : n - (k.val + 1) = 0 := by
        simpa [Fin.val_rev] using hlast
      omega
    have hlast' : n - (k.val + 1) = 0 := by
      simpa [Fin.val_rev] using hlast
    simp [section43PointReverseCLE_symm_apply, hlast', hnot]
  · have hsucc : k.val + 1 < n := by
      have hlast' : ¬ n - (k.val + 1) = 0 := by
        simpa [Fin.val_rev] using hlast
      omega
    have hlast' : ¬ n - (k.val + 1) = 0 := by
      simpa [Fin.val_rev] using hlast
    have hprev_rev :
        ∀ hprev : n - (k.val + 1) - 1 < n,
          Fin.rev (⟨n - (k.val + 1) - 1, hprev⟩ : Fin n) =
            ⟨k.val + 1, hsucc⟩ := by
      intro hprev
      apply Fin.ext
      rw [Fin.val_rev]
      simp only
      omega
    simp [section43PointReverseCLE_symm_apply, hlast', hsucc, hprev_rev]

/-- Diagonal scaling that converts Mathlib's spatial Fourier variables to the
Section 4.3 convention.  Time coordinates are unchanged; spatial coordinates
are multiplied by `-(1 / (2 * π))`. -/
noncomputable def section43SpatialFourierScaleLinearEquiv (d n : ℕ) [NeZero d] :
    NPointDomain d n ≃ₗ[ℝ] NPointDomain d n where
  toFun := fun q j μ =>
    if μ = 0 then q j μ else -(1 / (2 * Real.pi)) * q j μ
  invFun := fun q j μ =>
    if μ = 0 then q j μ else -(2 * Real.pi) * q j μ
  map_add' := by
    intro q r
    ext j μ
    by_cases hμ : μ = 0
    · simp [hμ]
    · simp [hμ]
      ring
  map_smul' := by
    intro a q
    ext j μ
    by_cases hμ : μ = 0
    · simp [hμ]
    · simp [hμ]
      ring
  left_inv := by
    intro q
    ext j μ
    by_cases hμ : μ = 0
    · simp [hμ]
    · simp [hμ]
      field_simp [Real.pi_ne_zero]
  right_inv := by
    intro q
    ext j μ
    by_cases hμ : μ = 0
    · simp [hμ]
    · simp [hμ]
      field_simp [Real.pi_ne_zero]

noncomputable def section43SpatialFourierScaleCLE (d n : ℕ) [NeZero d] :
    NPointDomain d n ≃L[ℝ] NPointDomain d n :=
  (section43SpatialFourierScaleLinearEquiv d n).toContinuousLinearEquiv

@[simp] theorem section43SpatialFourierScaleCLE_apply (d n : ℕ) [NeZero d]
    (q : NPointDomain d n) (j : Fin n) (μ : Fin (d + 1)) :
    section43SpatialFourierScaleCLE d n q j μ =
      if μ = 0 then q j μ else -(1 / (2 * Real.pi)) * q j μ := by
  rfl

@[simp] theorem section43SpatialFourierScaleCLE_symm_apply (d n : ℕ) [NeZero d]
    (q : NPointDomain d n) (j : Fin n) (μ : Fin (d + 1)) :
    (section43SpatialFourierScaleCLE d n).symm q j μ =
      if μ = 0 then q j μ else -(2 * Real.pi) * q j μ := by
  rfl

/-- Corrected cumulative tail momenta for Section 4.3.  Time components are
ordinary cumulative energies; spatial components include the
`-(1 / (2 * π))` Fourier-normalization factor. -/
noncomputable def section43CumulativeTailMomentumCLE (d n : ℕ) [NeZero d] :
    (Fin (n * (d + 1)) → ℝ) ≃L[ℝ] NPointDomain d n :=
  (section43RawCumulativeTailMomentumCLE d n).trans
    (section43SpatialFourierScaleCLE d n)

@[simp] theorem section43CumulativeTailMomentumCLE_apply
    (d n : ℕ) [NeZero d]
    (ξ : Fin (n * (d + 1)) → ℝ) (j : Fin n) (μ : Fin (d + 1)) :
    section43CumulativeTailMomentumCLE d n ξ j μ =
      if μ = 0 then
        ∑ k : Fin n,
          if j.val ≤ k.val then ξ (finProdFinEquiv (k, μ)) else 0
      else
        -(1 / (2 * Real.pi)) *
          ∑ k : Fin n,
            if j.val ≤ k.val then ξ (finProdFinEquiv (k, μ)) else 0 := by
  rw [section43CumulativeTailMomentumCLE]
  simp only [ContinuousLinearEquiv.trans_apply, section43SpatialFourierScaleCLE_apply,
    section43RawCumulativeTailMomentumCLE_apply]

@[simp] theorem section43CumulativeTailMomentumCLE_symm_apply
    (d n : ℕ) [NeZero d]
    (q : NPointDomain d n) (k : Fin n) (μ : Fin (d + 1)) :
    (section43CumulativeTailMomentumCLE d n).symm q
        (finProdFinEquiv (k, μ)) =
      if μ = 0 then
        q k μ - if h : k.val + 1 < n then q ⟨k.val + 1, h⟩ μ else 0
      else
        -(2 * Real.pi) *
          (q k μ - if h : k.val + 1 < n then q ⟨k.val + 1, h⟩ μ else 0) := by
  rw [section43CumulativeTailMomentumCLE]
  change (section43RawCumulativeTailMomentumCLE d n).symm
      ((section43SpatialFourierScaleCLE d n).symm q)
        (finProdFinEquiv (k, μ)) =
      if μ = 0 then
        q k μ - if h : k.val + 1 < n then q ⟨k.val + 1, h⟩ μ else 0
      else
        -(2 * Real.pi) *
          (q k μ - if h : k.val + 1 < n then q ⟨k.val + 1, h⟩ μ else 0)
  rw [section43RawCumulativeTailMomentumCLE_symm_apply]
  simp only [section43SpatialFourierScaleCLE_symm_apply]
  by_cases hμ : μ = 0
  · simp [hμ]
  · by_cases hsucc : k.val + 1 < n
    · simp [hμ, hsucc]
      ring
    · simp [hμ, hsucc]

noncomputable def section43FrequencyRepresentative (d n : ℕ) [NeZero d] :
    SchwartzNPoint d n →L[ℂ] SchwartzNPoint d n :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (section43CumulativeTailMomentumCLE d n).symm).comp
    ((physicsFourierFlatCLM : SchwartzMap (Fin (n * (d + 1)) → ℝ) ℂ →L[ℂ]
        SchwartzMap (Fin (n * (d + 1)) → ℝ) ℂ).comp
      (flattenSchwartzNPoint (d := d)))

theorem section43_physicsFourierFlatCLM_translateSchwartz_apply
    {m : ℕ}
    (a : Fin m → ℝ)
    (ψ : SchwartzMap (Fin m → ℝ) ℂ)
    (ξ : Fin m → ℝ) :
    physicsFourierFlatCLM (SCV.translateSchwartz a ψ) ξ =
      Complex.exp (-(Complex.I * ∑ i, (a i : ℂ) * (ξ i : ℂ))) *
        physicsFourierFlatCLM ψ ξ := by
  rw [← physicsFourierFlatCLM_integral, ← physicsFourierFlatCLM_integral]
  let g : (Fin m → ℝ) → ℂ := fun x =>
    Complex.exp (Complex.I * ∑ i, (((x i : ℂ) - (a i : ℂ)) * (ξ i : ℂ))) * ψ x
  have hg_shift :
      (fun x : Fin m → ℝ => g (x + a)) =
        (fun x : Fin m → ℝ =>
          Complex.exp (Complex.I * ∑ i, (x i : ℂ) * (ξ i : ℂ)) *
            SCV.translateSchwartz a ψ x) := by
    funext x
    simp [g, SCV.translateSchwartz_apply]
  calc
    ∫ x : Fin m → ℝ,
        Complex.exp (Complex.I * ∑ i, (x i : ℂ) * (ξ i : ℂ)) *
          SCV.translateSchwartz a ψ x
      = ∫ x : Fin m → ℝ, g (x + a) := by
          simp [hg_shift]
    _ = ∫ x : Fin m → ℝ, g x := by
          simpa [g] using MeasureTheory.integral_add_right_eq_self g a
    _ = ∫ x : Fin m → ℝ,
          Complex.exp (-(Complex.I * ∑ i, (a i : ℂ) * (ξ i : ℂ))) *
            (Complex.exp (Complex.I * ∑ i, (x i : ℂ) * (ξ i : ℂ)) * ψ x) := by
          refine MeasureTheory.integral_congr_ae ?_
          filter_upwards with x
          dsimp [g]
          have hsum :
              Complex.I * ∑ i, (((x i : ℂ) - (a i : ℂ)) * (ξ i : ℂ)) =
                -(Complex.I * ∑ i, (a i : ℂ) * (ξ i : ℂ)) +
                  Complex.I * ∑ i, (x i : ℂ) * (ξ i : ℂ) := by
            calc
              Complex.I * ∑ i, (((x i : ℂ) - (a i : ℂ)) * (ξ i : ℂ))
                  = ∑ i, Complex.I *
                      ((((x i : ℂ) - (a i : ℂ)) * (ξ i : ℂ))) := by
                      rw [Finset.mul_sum]
              _ = ∑ i, (Complex.I * ((x i : ℂ) * (ξ i : ℂ)) -
                    Complex.I * ((a i : ℂ) * (ξ i : ℂ))) := by
                      refine Finset.sum_congr rfl ?_
                      intro i _hi
                      ring
              _ = -(Complex.I * ∑ i, (a i : ℂ) * (ξ i : ℂ)) +
                    Complex.I * ∑ i, (x i : ℂ) * (ξ i : ℂ) := by
                      rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
                      ring
          rw [hsum, Complex.exp_add]
          simp [mul_assoc]
    _ = Complex.exp (-(Complex.I * ∑ i, (a i : ℂ) * (ξ i : ℂ))) *
          ∫ x : Fin m → ℝ,
            Complex.exp (Complex.I * ∑ i, (x i : ℂ) * (ξ i : ℂ)) * ψ x := by
          simpa [mul_assoc] using
            (MeasureTheory.integral_const_mul
              (Complex.exp (-(Complex.I * ∑ i, (a i : ℂ) * (ξ i : ℂ))))
              (fun x : Fin m → ℝ =>
                Complex.exp (Complex.I * ∑ i, (x i : ℂ) * (ξ i : ℂ)) * ψ x))

/-- Continuous linear right inverse for the physics-convention flat Fourier
transform.  This exposes the constructive inverse hidden in
`physicsFourierFlatCLM_surjective`, so later quotient descents can use a
linear/continuous section rather than arbitrary preimage choice. -/
noncomputable def physicsFourierFlatInvCLM {m : ℕ} :
    SchwartzMap (Fin m → ℝ) ℂ →L[ℂ] SchwartzMap (Fin m → ℝ) ℂ :=
  let a : ℝˣ := Units.mk0 (-(1 / (2 * Real.pi) : ℝ)) <| by
    apply neg_ne_zero.mpr
    exact one_div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  let scaleNeg : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearEquiv.smulLeft a
  let e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] (Fin m → ℝ) :=
    EuclideanSpace.equiv (Fin m) ℝ
  let toEuc : SchwartzMap (Fin m → ℝ) ℂ →L[ℂ]
      SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e
  let fromEuc : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ →L[ℂ]
      SchwartzMap (Fin m → ℝ) ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm
  fromEuc.comp
    ((FourierTransform.fourierInvCLM ℂ
        (SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ)).comp
      (toEuc.comp (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scaleNeg.symm)))

/-- The physics-convention flat Fourier transform composed with its explicit
continuous linear right inverse is the identity. -/
theorem physicsFourierFlatCLM_inv_right {m : ℕ}
    (K : SchwartzMap (Fin m → ℝ) ℂ) :
    physicsFourierFlatCLM (physicsFourierFlatInvCLM K) = K := by
  let a : ℝˣ := Units.mk0 (-(1 / (2 * Real.pi) : ℝ)) <| by
    apply neg_ne_zero.mpr
    exact one_div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  let scaleNeg : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearEquiv.smulLeft a
  let e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] (Fin m → ℝ) :=
    EuclideanSpace.equiv (Fin m) ℝ
  let toEuc : SchwartzMap (Fin m → ℝ) ℂ →L[ℂ]
      SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e
  let fromEuc : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ →L[ℂ]
      SchwartzMap (Fin m → ℝ) ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm
  let unscaleK : SchwartzMap (Fin m → ℝ) ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scaleNeg.symm K
  let A : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ := toEuc unscaleK
  let ψE : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ :=
    (FourierTransform.fourierInvCLM ℂ
      (SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ)) A
  let φ : SchwartzMap (Fin m → ℝ) ℂ := fromEuc ψE
  have hφ_def : physicsFourierFlatInvCLM K = φ := by
    rfl
  have h_to_from : toEuc φ = ψE := by
    ext y
    simp [toEuc, fromEuc, φ, e]
  have h_fourier : (SchwartzMap.fourierTransformCLM ℂ) (toEuc φ) = A := by
    rw [h_to_from]
    simp [ψE]
  have h_from_to : fromEuc A = unscaleK := by
    ext ξ
    change K (scaleNeg.symm ((EuclideanSpace.equiv (Fin m) ℝ) (WithLp.toLp 2 ξ))) =
      K (scaleNeg.symm ξ)
    have hx : ((EuclideanSpace.equiv (Fin m) ℝ) (WithLp.toLp 2 ξ)) = ξ := by
      ext i
      simp [EuclideanSpace.equiv]
    rw [hx]
  have h_scale :
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scaleNeg) unscaleK = K := by
    ext ξ
    change K (scaleNeg.symm (scaleNeg ξ)) = K ξ
    rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [hφ_def]
  calc
    physicsFourierFlatCLM φ
        = (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scaleNeg)
            (fromEuc ((SchwartzMap.fourierTransformCLM ℂ) (toEuc φ))) := by
            rfl
    _ = (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scaleNeg) (fromEuc A) := by
            rw [h_fourier]
    _ = (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scaleNeg) unscaleK := by
            rw [h_from_to]
    _ = K := h_scale

/-- The explicit continuous inverse also cancels the physics-convention flat
Fourier transform on the left. -/
theorem physicsFourierFlatInvCLM_left {m : ℕ}
    (φ : SchwartzMap (Fin m → ℝ) ℂ) :
    physicsFourierFlatInvCLM (physicsFourierFlatCLM φ) = φ := by
  let a : ℝˣ := Units.mk0 (-(1 / (2 * Real.pi) : ℝ)) <| by
    apply neg_ne_zero.mpr
    exact one_div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  let scaleNeg : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearEquiv.smulLeft a
  let e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] (Fin m → ℝ) :=
    EuclideanSpace.equiv (Fin m) ℝ
  let toEuc : SchwartzMap (Fin m → ℝ) ℂ →L[ℂ]
      SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e
  let fromEuc : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ →L[ℂ]
      SchwartzMap (Fin m → ℝ) ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm
  let ft : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ →L[ℂ]
      SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ :=
    SchwartzMap.fourierTransformCLM ℂ
  let ftInv : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ →L[ℂ]
      SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ :=
    FourierTransform.fourierInvCLM ℂ
      (SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ)
  have hphysics :
      physicsFourierFlatCLM φ =
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scaleNeg)
          (fromEuc (ft (toEuc φ))) := by
    rfl
  have hunscale :
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scaleNeg.symm
          (physicsFourierFlatCLM φ) =
        fromEuc (ft (toEuc φ)) := by
    rw [hphysics]
    ext ξ
    change
      (fromEuc (ft (toEuc φ))) (scaleNeg (scaleNeg.symm ξ)) =
        (fromEuc (ft (toEuc φ))) ξ
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have hto_from (K : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ) :
      toEuc (fromEuc K) = K := by
    ext x
    simp [toEuc, fromEuc, e]
  have hfrom_to : fromEuc (toEuc φ) = φ := by
    ext x
    change φ (e (e.symm x)) = φ x
    rw [ContinuousLinearEquiv.apply_symm_apply]
  calc
    physicsFourierFlatInvCLM (physicsFourierFlatCLM φ) =
        fromEuc
          (ftInv
            (toEuc
              (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scaleNeg.symm
                (physicsFourierFlatCLM φ)))) := by
          rfl
    _ = fromEuc (ftInv (toEuc (fromEuc (ft (toEuc φ))))) := by
          rw [hunscale]
    _ = fromEuc (ftInv (ft (toEuc φ))) := by
          rw [hto_from]
    _ = fromEuc (toEuc φ) := by
          simp [ftInv, ft]
    _ = φ := hfrom_to

def section43TotalMomentumFlat
    (d N : ℕ) [NeZero d]
    (ξ : Fin (N * (d + 1)) → ℝ) : Fin (d + 1) → ℝ :=
  fun μ => ∑ k : Fin N, ξ (finProdFinEquiv (k, μ))

noncomputable def section43TotalMomentumComponentCLM
    (d N : ℕ) [NeZero d]
    (μ : Fin (d + 1)) :
    (Fin (N * (d + 1)) → ℝ) →L[ℝ] ℝ :=
  ∑ k : Fin N,
    ContinuousLinearMap.proj (R := ℝ) (ι := Fin (N * (d + 1)))
      (φ := fun _ => ℝ) (finProdFinEquiv (k, μ))

@[simp] theorem section43TotalMomentumComponentCLM_apply
    (d N : ℕ) [NeZero d]
    (μ : Fin (d + 1))
    (ξ : Fin (N * (d + 1)) → ℝ) :
    section43TotalMomentumComponentCLM d N μ ξ =
      section43TotalMomentumFlat d N ξ μ := by
  simp [section43TotalMomentumComponentCLM, section43TotalMomentumFlat]

noncomputable def section43TotalMomentumPairingCLM
    (d N : ℕ) [NeZero d]
    (a : Fin (d + 1) → ℝ) :
    (Fin (N * (d + 1)) → ℝ) →L[ℝ] ℝ :=
  ∑ μ : Fin (d + 1), a μ • section43TotalMomentumComponentCLM d N μ

@[simp] theorem section43TotalMomentumPairingCLM_apply
    (d N : ℕ) [NeZero d]
    (a : Fin (d + 1) → ℝ)
    (ξ : Fin (N * (d + 1)) → ℝ) :
    section43TotalMomentumPairingCLM d N a ξ =
      ∑ μ : Fin (d + 1), a μ * section43TotalMomentumFlat d N ξ μ := by
  simp [section43TotalMomentumPairingCLM]

theorem section43_realOscillatoryPhase_hasTemperateGrowth (lam : ℝ) :
    (fun τ : ℝ =>
      Complex.exp (-(Complex.I * (lam : ℂ) * (τ : ℂ)))).HasTemperateGrowth := by
  let c : ℂ := -(Complex.I * (lam : ℂ))
  suffices htemp : (fun τ : ℝ => Complex.exp (c * (τ : ℂ))).HasTemperateGrowth by
    convert htemp using 1
    ext τ
    simp [c, mul_assoc]
  refine ⟨?_, ?_⟩
  · have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun τ : ℝ => c * (τ : ℂ)) := by
      simpa using (contDiff_const.mul Complex.ofRealCLM.contDiff)
    exact Complex.contDiff_exp.comp hlin
  · intro n
    refine ⟨0, ‖c ^ n‖, fun τ => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hiter := congr_fun (SCV.iteratedDeriv_cexp_const_mul_real n c) τ
    rw [hiter]
    have hre : (c * (τ : ℂ)).re = 0 := by
      simp [c, Complex.mul_re]
    calc
      ‖c ^ n * Complex.exp (c * (τ : ℂ))‖ = ‖c ^ n‖ := by
        rw [norm_mul, Complex.norm_exp, hre, Real.exp_zero, mul_one]
      _ ≤ ‖c ^ n‖ * (1 + ‖τ‖) ^ 0 := by simp

theorem section43TotalMomentumPhase_hasTemperateGrowth
    (d N : ℕ) [NeZero d]
    (a : Fin (d + 1) → ℝ) :
    (fun ξ : Fin (N * (d + 1)) → ℝ =>
      Complex.exp
        (-(Complex.I *
          ∑ μ : Fin (d + 1),
            (a μ : ℂ) * (section43TotalMomentumFlat d N ξ μ : ℂ)))).HasTemperateGrowth := by
  let L : (Fin (N * (d + 1)) → ℝ) →L[ℝ] ℝ :=
    section43TotalMomentumPairingCLM d N a
  have hL : Function.HasTemperateGrowth L := by
    exact L.hasTemperateGrowth
  have hphase := (section43_realOscillatoryPhase_hasTemperateGrowth 1).comp hL
  convert hphase using 1
  ext ξ
  simp [L]

noncomputable def section43TotalMomentumPhaseCLM
    (d N : ℕ) [NeZero d]
    (a : Fin (d + 1) → ℝ) :
    SchwartzMap (Fin (N * (d + 1)) → ℝ) ℂ →L[ℂ]
      SchwartzMap (Fin (N * (d + 1)) → ℝ) ℂ :=
  SchwartzMap.smulLeftCLM ℂ
    (fun ξ : Fin (N * (d + 1)) → ℝ =>
      Complex.exp
        (-(Complex.I *
          ∑ μ : Fin (d + 1),
            (a μ : ℂ) * (section43TotalMomentumFlat d N ξ μ : ℂ))))

@[simp] theorem section43TotalMomentumPhaseCLM_apply
    (d N : ℕ) [NeZero d]
    (a : Fin (d + 1) → ℝ)
    (K : SchwartzMap (Fin (N * (d + 1)) → ℝ) ℂ)
    (ξ : Fin (N * (d + 1)) → ℝ) :
    section43TotalMomentumPhaseCLM d N a K ξ =
      Complex.exp
        (-(Complex.I *
          ∑ μ : Fin (d + 1),
            (a μ : ℂ) * (section43TotalMomentumFlat d N ξ μ : ℂ))) * K ξ := by
  rw [section43TotalMomentumPhaseCLM]
  exact SchwartzMap.smulLeftCLM_apply_apply
    (section43TotalMomentumPhase_hasTemperateGrowth d N a) K ξ

theorem flatComplexPairing_hasTemperateGrowth {m : ℕ}
    (v : Fin m → ℝ) :
    (fun ξ : Fin m → ℝ =>
      ∑ i : Fin m, (v i : ℂ) * (ξ i : ℂ)).HasTemperateGrowth := by
  let L : (Fin m → ℝ) →L[ℝ] ℝ :=
    ∑ i : Fin m,
      v i • ContinuousLinearMap.proj (R := ℝ) (ι := Fin m)
        (φ := fun _ => ℝ) i
  have hL : Function.HasTemperateGrowth L := L.hasTemperateGrowth
  have hC := Complex.ofRealCLM.toContinuousLinearMap.hasTemperateGrowth.comp hL
  convert hC using 1
  ext ξ
  simp [L]

theorem physicsFourierFlatCLM_lineDeriv_eq_pairingMultiplier {m : ℕ}
    (v : Fin m → ℝ)
    (φ : SchwartzMap (Fin m → ℝ) ℂ) :
    physicsFourierFlatCLM (∂_{v} φ)
      =
    (-Complex.I) •
      SchwartzMap.smulLeftCLM ℂ
        (fun ξ : Fin m → ℝ =>
          ∑ i : Fin m, (v i : ℂ) * (ξ i : ℂ))
        (physicsFourierFlatCLM φ) := by
  let e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] (Fin m → ℝ) :=
    EuclideanSpace.equiv (Fin m) ℝ
  have hderiv :
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e) (∂_{v} φ) =
        ∂_{e.symm v} ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e) φ) := by
    symm
    simpa only [e.apply_symm_apply] using
      (SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv (𝕜 := ℂ)
        (m := e.symm v) (g := e) (f := φ))
  have hpair :
      (fun ξ : Fin m → ℝ =>
        ∑ i : Fin m, (v i : ℂ) * (ξ i : ℂ)).HasTemperateGrowth :=
    flatComplexPairing_hasTemperateGrowth v
  have hinner :
      (fun x : EuclideanSpace ℝ (Fin m) =>
        inner ℝ x (e.symm v)).HasTemperateGrowth := by
    have hL : Function.HasTemperateGrowth ((innerSL ℝ) (e.symm v)) := by
      exact ((innerSL ℝ) (e.symm v)).hasTemperateGrowth
    simpa [real_inner_comm] using hL
  ext ξ
  rw [physicsFourierFlatCLM_apply]
  rw [SchwartzMap.smul_apply]
  rw [SchwartzMap.smulLeftCLM_apply_apply hpair]
  rw [physicsFourierFlatCLM_apply]
  unfold inverseFourierFlatCLM
  simp only [ContinuousLinearMap.comp_apply]
  rw [hderiv]
  rw [SchwartzMap.fourierTransformCLM_apply]
  rw [SchwartzMap.fourier_lineDerivOp_eq]
  simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply]
  rw [SchwartzMap.smul_apply]
  rw [SchwartzMap.smulLeftCLM_apply_apply hinner]
  have hinner_eval :
      inner ℝ ((EuclideanSpace.equiv (Fin m) ℝ).symm
          (-(1 / (2 * Real.pi)) • ξ)) (e.symm v) =
        (-(1 / (2 * Real.pi))) * ∑ i : Fin m, ξ i * v i := by
    rw [PiLp.inner_apply]
    simp [e, EuclideanSpace.equiv, inner, Finset.mul_sum,
      mul_assoc, mul_comm]
  rw [hinner_eval]
  simp only [e]
  let Z : ℂ :=
    (𝓕 ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (EuclideanSpace.equiv (Fin m) ℝ)) φ))
      ((EuclideanSpace.equiv (Fin m) ℝ).symm (-(1 / (2 * Real.pi)) • ξ))
  change (2 * (Real.pi : ℂ) * Complex.I) •
      (((-(1 / (2 * Real.pi)) * ∑ i : Fin m, ξ i * v i) : ℝ) • Z) =
    ((-Complex.I) • ((∑ i : Fin m, (v i : ℂ) * (ξ i : ℂ)) • Z))
  simp [smul_eq_mul, Complex.real_smul, Complex.ofReal_sum, Finset.mul_sum,
    mul_assoc, mul_comm]
  have hscaled :
      (∑ x : Fin m,
          (v x : ℂ) * ((ξ x : ℂ) * ((Real.pi : ℂ)⁻¹ * 2⁻¹))) =
        (∑ i : Fin m, (v i : ℂ) * (ξ i : ℂ)) *
          ((Real.pi : ℂ)⁻¹ * 2⁻¹) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro i _hi
    ring
  rw [hscaled]
  have hπc : (Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast Real.pi_ne_zero
  field_simp [hπc]

/-- The distinguished difference coordinate at the boundary between the left
block and the shifted right tail. -/
def section43TailGapIndex {n m : ℕ} (hm : 0 < m) : Fin (n + m) :=
  ⟨n, Nat.lt_add_of_pos_right hm⟩

/-- The same distinguished tail-gap coordinate, written in the `(N + 1)` degree
form required by `section43TimeSplitMeasurableEquiv`, where
`N = n + m - 1`. -/
def section43TailGapSplitIndex {n m : ℕ} (hm : 0 < m) : Fin (n + m - 1 + 1) :=
  ⟨n, by omega⟩

@[simp] theorem section43TailGapIndex_val {n m : ℕ} (hm : 0 < m) :
    (section43TailGapIndex (n := n) (m := m) hm).val = n := rfl

@[simp] theorem section43TailGapSplitIndex_val {n m : ℕ} (hm : 0 < m) :
    (section43TailGapSplitIndex (n := n) (m := m) hm).val = n := rfl

/-- Background index corresponding to an un-reversed left-block coordinate
after the tail-gap coordinate has been removed. -/
def section43TailBgLeftIndex {n m : ℕ} (hm : 0 < m) (i : Fin n) :
    Fin (n + m - 1) :=
  ⟨i.val, by omega⟩

/-- Background index corresponding to a right-block internal coordinate after
the tail-gap coordinate has been removed. -/
def section43TailBgRightIndex {n m : ℕ} (hm : 0 < m) (j : Fin (m - 1)) :
    Fin (n + m - 1) :=
  ⟨n + j.val, by omega⟩

/-- Background index corresponding to the Borchers-reversed left block after
the tail-gap coordinate has been removed. -/
def section43TailBgLeftRevIndex {n m : ℕ} (hm : 0 < m) (i : Fin n) :
    Fin (n + m - 1) :=
  section43TailBgLeftIndex (n := n) (m := m) hm (Fin.rev i)

@[simp] theorem section43TailBgLeftIndex_val {n m : ℕ} (hm : 0 < m)
    (i : Fin n) :
    (section43TailBgLeftIndex (n := n) (m := m) hm i).val = i.val := rfl

@[simp] theorem section43TailBgRightIndex_val {n m : ℕ} (hm : 0 < m)
    (j : Fin (m - 1)) :
    (section43TailBgRightIndex (n := n) (m := m) hm j).val = n + j.val := rfl

@[simp] theorem section43TailBgLeftRevIndex_val {n m : ℕ} (hm : 0 < m)
    (i : Fin n) :
    (section43TailBgLeftRevIndex (n := n) (m := m) hm i).val = (Fin.rev i).val := rfl

/-- The left block of a full Section-4.3 positive-energy point. -/
def section43LeftBlock (d n m : ℕ) [NeZero d]
    (q : NPointDomain d (n + m)) : NPointDomain d n :=
  fun i => q (Fin.castAdd m i)

/-- The Borchers-reversed left block of a full Section-4.3 positive-energy
point. -/
def section43LeftRevBlock (d n m : ℕ) [NeZero d]
    (q : NPointDomain d (n + m)) : NPointDomain d n :=
  fun i => q (Fin.castAdd m (Fin.rev i))

/-- The right tail block of a full Section-4.3 positive-energy point,
including the boundary/tail-gap coordinate as its first coordinate. -/
def section43RightTailBlock (d n m : ℕ) [NeZero d]
    (q : NPointDomain d (n + m)) : NPointDomain d m :=
  fun j => q (Fin.natAdd n j)

@[simp] theorem section43LeftBlock_apply (d n m : ℕ) [NeZero d]
    (q : NPointDomain d (n + m)) (i : Fin n) :
    section43LeftBlock d n m q i = q (Fin.castAdd m i) := rfl

@[simp] theorem section43LeftRevBlock_apply (d n m : ℕ) [NeZero d]
    (q : NPointDomain d (n + m)) (i : Fin n) :
    section43LeftRevBlock d n m q i = q (Fin.castAdd m (Fin.rev i)) := rfl

@[simp] theorem section43RightTailBlock_apply (d n m : ℕ) [NeZero d]
    (q : NPointDomain d (n + m)) (j : Fin m) :
    section43RightTailBlock d n m q j = q (Fin.natAdd n j) := rfl

/-- Time coordinates of the left block are the corresponding full time
coordinates before the tail. -/
theorem section43QTime_leftBlock
    (d n m : ℕ) [NeZero d]
    (q : NPointDomain d (n + m)) (i : Fin n) :
    section43QTime (d := d) (n := n) (section43LeftBlock d n m q) i =
      section43QTime (d := d) (n := n + m) q (Fin.castAdd m i) := by
  simp [section43QTime, nPointTimeSpatialCLE, section43LeftBlock]

/-- Time coordinates of the right tail block are the corresponding full time
coordinates starting at the tail. -/
theorem section43QTime_rightTailBlock
    (d n m : ℕ) [NeZero d]
    (q : NPointDomain d (n + m)) (j : Fin m) :
    section43QTime (d := d) (n := m) (section43RightTailBlock d n m q) j =
      section43QTime (d := d) (n := n + m) q (Fin.natAdd n j) := by
  simp [section43QTime, nPointTimeSpatialCLE, section43RightTailBlock]

/-- Spatial coordinates of the left block are the corresponding full spatial
coordinates before the tail. -/
theorem section43QSpatial_leftBlock_apply
    (d n m : ℕ) [NeZero d]
    (q : NPointDomain d (n + m)) (p : Fin n × Fin d) :
    (EuclideanSpace.equiv (ι := Fin n × Fin d) (𝕜 := ℝ)
      (section43QSpatial (d := d) (n := n) (section43LeftBlock d n m q))) p =
    (EuclideanSpace.equiv (ι := Fin (n + m) × Fin d) (𝕜 := ℝ)
      (section43QSpatial (d := d) (n := n + m) q)) (Fin.castAdd m p.1, p.2) := by
  simp [section43QSpatial, nPointTimeSpatialCLE, section43LeftBlock]

/-- Spatial coordinates of the right tail block are the corresponding full
spatial coordinates starting at the tail. -/
theorem section43QSpatial_rightTailBlock_apply
    (d n m : ℕ) [NeZero d]
    (q : NPointDomain d (n + m)) (p : Fin m × Fin d) :
    (EuclideanSpace.equiv (ι := Fin m × Fin d) (𝕜 := ℝ)
      (section43QSpatial (d := d) (n := m) (section43RightTailBlock d n m q))) p =
    (EuclideanSpace.equiv (ι := Fin (n + m) × Fin d) (𝕜 := ℝ)
      (section43QSpatial (d := d) (n := n + m) q)) (Fin.natAdd n p.1, p.2) := by
  simp [section43QSpatial, nPointTimeSpatialCLE, section43RightTailBlock]

/-- Split the time-coordinate block into one distinguished coordinate and the
remaining background coordinates. -/
noncomputable def section43TimeSplitCLE {n : ℕ} (r : Fin n) :
    (Fin n → ℝ) ≃L[ℝ] ℝ × ({i : Fin n // i ≠ r} → ℝ) := by
  let e : (Fin n → ℝ) ≃ₗ[ℝ] ℝ × ({i : Fin n // i ≠ r} → ℝ) :=
    { toFun := fun τ => (τ r, fun i => τ i.1)
      invFun := fun p i => if hi : i = r then p.1 else p.2 ⟨i, hi⟩
      map_add' := by
        intro τ σ
        ext i <;> simp
      map_smul' := by
        intro a τ
        ext i <;> simp
      left_inv := by
        intro τ
        funext i
        by_cases hi : i = r
        · simp [hi]
        · simp [hi]
      right_inv := by
        intro p
        ext i
        · simp
        · simp [i.2] }
  exact e.toContinuousLinearEquiv

@[simp] theorem section43TimeSplitCLE_apply {n : ℕ} (r : Fin n)
    (τ : Fin n → ℝ) :
    section43TimeSplitCLE r τ =
      (τ r, fun i : {i : Fin n // i ≠ r} => τ i.1) := rfl

@[simp] theorem nPointTimeSpatialSchwartzCLE_section43DiffPullbackCLM_apply
    (d n : ℕ) [NeZero d]
    (f : euclideanPositiveTimeSubmodule (d := d) n)
    (τ : Fin n → ℝ) (η : EuclideanSpace ℝ (Fin n × Fin d)) :
    nPointTimeSpatialSchwartzCLE (d := d) (n := n)
        (section43DiffPullbackCLM d n f) (τ, η) =
      f.1 ((section43DiffCoordRealCLE d n).symm
        ((nPointTimeSpatialCLE (d := d) n).symm (τ, η))) := by
  simp [nPointTimeSpatialSchwartzCLE, SchwartzMap.compCLMOfContinuousLinearEquiv_apply]

end OSReconstruction
