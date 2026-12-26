/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43FourierLaplaceTransform
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.Algebra
public import Mathlib.Analysis.Normed.Operator.NormedSpace

@[expose] public section

noncomputable section

open scoped Topology FourierTransform LineDeriv
open Set MeasureTheory

namespace OSReconstruction

/-- Continuous-linear time projection used by the derivative formula for the
Section 4.3 Fourier-Laplace integral. -/
noncomputable def section43QTimeCLM (d n : ℕ) [NeZero d] :
    NPointDomain d n →L[ℝ] (Fin n → ℝ) :=
  (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (EuclideanSpace ℝ (Fin n × Fin d))).comp
    (nPointTimeSpatialCLE (d := d) n).toContinuousLinearMap

@[simp] theorem section43QTimeCLM_apply (d n : ℕ) [NeZero d]
    (q : NPointDomain d n) :
    section43QTimeCLM d n q = section43QTime (d := d) (n := n) q := by
  rfl

/-- Continuous-linear spatial projection used by the derivative formula for the
Section 4.3 Fourier-Laplace integral. -/
noncomputable def section43QSpatialCLM (d n : ℕ) [NeZero d] :
    NPointDomain d n →L[ℝ] EuclideanSpace ℝ (Fin n × Fin d) :=
  (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (EuclideanSpace ℝ (Fin n × Fin d))).comp
    (nPointTimeSpatialCLE (d := d) n).toContinuousLinearMap

@[simp] theorem section43QSpatialCLM_apply (d n : ℕ) [NeZero d]
    (q : NPointDomain d n) :
    section43QSpatialCLM d n q = section43QSpatial (d := d) (n := n) q := by
  rfl

/-- Coordinate multiplier Schwartz input produced by differentiating the
spatial Fourier variable in the Section 4.3 Fourier-Laplace integrand. -/
noncomputable def section43SpatialMultiplierTransport
    (d n : ℕ) [NeZero d]
    (F : SchwartzNPoint d n)
    (i : Fin n × Fin d) : SchwartzNPoint d n :=
  (nPointSpatialTimeSchwartzCLE (d := d) (n := n)).symm
    (-(2 * Real.pi * Complex.I) •
      SchwartzMap.smulLeftCLM ℂ
        (fun p : EuclideanSpace ℝ (Fin n × Fin d) × (Fin n → ℝ) =>
          ((p.1 i : ℝ) : ℂ))
        (nPointSpatialTimeSchwartzCLE (d := d) (n := n) F))

/-- Continuous-linear argument of the Laplace exponential in the Section 4.3
Fourier-Laplace integrand, with the time variable `τ` fixed. -/
noncomputable def section43FourierLaplace_expArgCLM
    (d n : ℕ) [NeZero d] (τ : Fin n → ℝ) :
    NPointDomain d n →L[ℝ] ℂ :=
  ∑ k : Fin n,
    (((ContinuousLinearMap.proj
        (R := ℝ) (ι := Fin n) (φ := fun _ => ℝ) k).comp
          (section43QTimeCLM d n)).smulRight
        (-(τ k : ℂ)))

@[simp] theorem section43FourierLaplace_expArgCLM_apply
    (d n : ℕ) [NeZero d] (τ : Fin n → ℝ) (q : NPointDomain d n) :
    section43FourierLaplace_expArgCLM d n τ q =
      -(∑ k : Fin n,
        (τ k : ℂ) * (section43QTime (d := d) (n := n) q k : ℂ)) := by
  simp [section43FourierLaplace_expArgCLM, mul_comm]

/-- CLM-valued first derivative candidate for the Section 4.3 Fourier-Laplace
time integrand.  Applied to a direction `m`, it is the derivative of the
Laplace exponential in the time variables plus the spatial derivative of the
partial spatial Fourier transform. -/
noncomputable def section43FourierLaplace_timeIntegrandFDerivCLM
    (d n : ℕ) [NeZero d]
    (F : SchwartzNPoint d n)
    (q : NPointDomain d n)
    (τ : Fin n → ℝ) :
    NPointDomain d n →L[ℝ] ℂ :=
  let E : ℂ :=
    Complex.exp
      (-(∑ k : Fin n,
        (τ k : ℂ) * (section43QTime (d := d) (n := n) q k : ℂ)))
  let P : ℂ :=
    partialFourierSpatial_fun (d := d) (n := n) F
      (τ, section43QSpatial (d := d) (n := n) q)
  (∑ k : Fin n,
    (((ContinuousLinearMap.proj
        (R := ℝ) (ι := Fin n) (φ := fun _ => ℝ) k).comp
          (section43QTimeCLM d n)).smulRight
        (-(τ k : ℂ) * E * P))) +
  E •
    ((fderiv ℝ
      (fun ξ : EuclideanSpace ℝ (Fin n × Fin d) =>
        partialFourierSpatial_fun (d := d) (n := n) F (τ, ξ))
      (section43QSpatial (d := d) (n := n) q)).comp
        (section43QSpatialCLM d n))

@[simp] theorem section43FourierLaplace_timeIntegrandFDerivCLM_apply
    (d n : ℕ) [NeZero d]
    (F : SchwartzNPoint d n)
    (q m : NPointDomain d n)
    (τ : Fin n → ℝ) :
    section43FourierLaplace_timeIntegrandFDerivCLM d n F q τ m =
      let E : ℂ :=
        Complex.exp
          (-(∑ k : Fin n,
            (τ k : ℂ) * (section43QTime (d := d) (n := n) q k : ℂ)))
      let P : ℂ :=
        partialFourierSpatial_fun (d := d) (n := n) F
          (τ, section43QSpatial (d := d) (n := n) q)
      (∑ k : Fin n,
        (section43QTime (d := d) (n := n) m k : ℝ) •
          (-(τ k : ℂ) * E * P)) +
      E •
        (fderiv ℝ
          (fun ξ : EuclideanSpace ℝ (Fin n × Fin d) =>
            partialFourierSpatial_fun (d := d) (n := n) F (τ, ξ))
          (section43QSpatial (d := d) (n := n) q))
          (section43QSpatial (d := d) (n := n) m) := by
  simp [section43FourierLaplace_timeIntegrandFDerivCLM]

/-- The finite sup norm on real-valued functions is bounded by the sum of
absolute coordinate values. -/
theorem pi_norm_le_sum_norm {ι : Type*} [Fintype ι]
    (x : ι → ℝ) :
    ‖x‖ ≤ ∑ i : ι, ‖x i‖ := by
  classical
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · obtain ⟨i, hi, hi_sup⟩ :=
      Finset.exists_mem_eq_sup (s := (Finset.univ : Finset ι)) hne
        (fun j : ι => ‖x j‖₊)
    have hnorm_eq : ‖x‖ = ‖x i‖ := by
      rw [Pi.norm_def]
      exact congrArg (fun y : NNReal => (y : ℝ)) hi_sup
    rw [hnorm_eq]
    exact Finset.single_le_sum (fun j _hj => norm_nonneg (x j)) hi
  · have hempty : (Finset.univ : Finset ι) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hne
    rw [Pi.norm_def]
    simp [hempty]

/-- On the nonnegative orthant, the finite sup norm is bounded by the sum of
coordinates. -/
theorem pi_norm_le_sum_of_nonneg {ι : Type*} [Fintype ι]
    {x : ι → ℝ} (hx : ∀ i : ι, 0 ≤ x i) :
    ‖x‖ ≤ ∑ i : ι, x i := by
  calc
    ‖x‖ ≤ ∑ i : ι, ‖x i‖ := pi_norm_le_sum_norm x
    _ = ∑ i : ι, x i := by
      apply Finset.sum_congr rfl
      intro i _hi
      exact Real.norm_of_nonneg (hx i)

end OSReconstruction
