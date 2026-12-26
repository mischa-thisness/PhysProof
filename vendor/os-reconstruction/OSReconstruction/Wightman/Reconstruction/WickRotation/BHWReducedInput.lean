/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
/-
Copyright (c) 2025 ModularPhysics Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: ModularPhysics Contributors
-/
module

public import OSReconstruction.Wightman.Reconstruction.PoincareRep
public import OSReconstruction.Wightman.Reconstruction.WickRotation.ForwardTubeLorentz
public import Init
public import OSReconstruction.ComplexLieGroups.JostPoints
public import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.Core
public import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.OrbitSetN1Geometry
public import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.OrbitSetN1Preconnected
public import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.Extend
public import OSReconstruction.SCV.DistributionalUniqueness
public import OSReconstruction.Wightman.Reconstruction.ForwardTubeDistributions
public import OSReconstruction.Wightman.Reconstruction.Core
public import OSReconstruction.Wightman.Reconstruction.DenseCLM
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.Algebra
public import OSReconstruction.Wightman.Reconstruction.SchwartzPartialEval
public import OSReconstruction.Wightman.Reconstruction.SliceIntegral
public import OSReconstruction.Wightman.Reconstruction.HeadTranslationInvariant
public import OSReconstruction.Wightman.Reconstruction.HeadBlockTranslationInvariant
public import OSReconstruction.Wightman.Reconstruction.SchwartzDensity
public import OSReconstruction.Wightman.Reconstruction.BlockIntegral
public import OSReconstruction.Wightman.Reconstruction.SchwartzCutoff
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import OSReconstruction.Wightman.Reconstruction.TranslationInvariantSchwartz
public import OSReconstruction.Wightman.Reconstruction.SchwingerOS
public import OSReconstruction.Wightman.WightmanAxioms
public import OSReconstruction.Wightman.Spacetime.MinkowskiGeometry
public import OSReconstruction.SCV.SeparatelyAnalytic
public import OSReconstruction.SCV.EdgeOfWedge
public import OSReconstruction.SCV.TubeDomainExtension
public import OSReconstruction.ComplexLieGroups.D1OrbitSet
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.LinearAlgebra.Reflection
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import OSReconstruction.SCV.IdentityTheorem
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Algebra.MvPolynomial.Basic
public import OSReconstruction.ComplexLieGroups.SOConnected
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fintype.Sort
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.Normed.Group.Submodule
public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.LinearAlgebra.Basis.Bilinear
public import Mathlib.LinearAlgebra.Basis.SMul
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import Mathlib.Topology.LocallyConstant.Basic
public import OSReconstruction.SCV.TotallyRealIdentity
public import OSReconstruction.ComplexLieGroups.Connectedness.BHWPermutation.PermutationBoundary
public import OSReconstruction.ComplexLieGroups.Connectedness.BHWPermutation.LorentzSliceBoundary
public import OSReconstruction.SCV.DistributionalEOWKernelRecovery
public import OSReconstruction.SCV.DistributionalEOWSupport
public import Mathlib.Topology.MetricSpace.Thickening
public import OSReconstruction.ComplexLieGroups.BHWCore
public import OSReconstruction.Bridge.AxiomBridge
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.MatrixPolynomialAlgebra
public import OSReconstruction.ComplexLieGroups.AdjacentOverlapWitness
public import OSReconstruction.ComplexLieGroups.Connectedness.ForwardTubeDomain
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Order.Filter.Basic
public import OSReconstruction.GeneralResults.FinProductIntegral
public import OSReconstruction.SCV.ConeDefs
public import OSReconstruction.SCV.LaplaceSchwartz
public import OSReconstruction.SCV.PaleyWienerSchwartz
public import OSReconstruction.Wightman.SchwartzTensorProduct
public import OSReconstruction.SCV.PaleyWiener
public import OSReconstruction.Wightman.Reconstruction.WickRotation.BHWReduced
public import OSReconstruction.ComplexLieGroups.DifferenceCoordinatesReduced
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace BHW

open scoped SchwartzMap

variable {d n : ℕ}

/-- Reduced complex configuration space with `n - 1` successive differences. -/
abbrev ReducedConfig (d n : ℕ) := Fin (n - 1) → Fin (d + 1) → ℂ

/-- Reduced configuration space indexed by the number of difference variables.

`ReducedNPointConfig d m` is the internal Route 1 reduced complex domain for an
`m`-variable object descended from the public literal `(m + 1)`-point family. -/
abbrev ReducedNPointConfig (d m : ℕ) := ReducedConfig d (m + 1)

/-- Reduced forward tube at reduced arity `m`. -/
abbrev ReducedForwardTubeN (d m : ℕ) : Set (ReducedNPointConfig d m) :=
  ReducedForwardTube d (m + 1)

/-- The canonical reduced real-side family used by Route 1, exposed here so the
reduced extension file can talk directly in reduced variables. -/
def route1ReducedWightmanFamily
    [NeZero d] (Wfn : WightmanFunctions d) (χ : NormalizedBasepointCutoff d) :
    (m : ℕ) → SchwartzNPoint d m → ℂ :=
  reducedWightmanFamily Wfn χ

@[simp] theorem route1ReducedWightmanFamily_apply
    [NeZero d] (Wfn : WightmanFunctions d) (χ : NormalizedBasepointCutoff d)
    (m : ℕ) (φ : SchwartzNPoint d m) :
    route1ReducedWightmanFamily Wfn χ m φ = reducedWightman Wfn m χ φ := by
  rfl

/-- Canonical future-timelike real vector used to place the absolute basepoint
safely inside the forward cone when descending to reduced coordinates. -/
def safeBasepointVec (d : ℕ) : Fin (d + 1) → ℝ :=
  Pi.single 0 1

/-- Shift every spacetime point by the same imaginary future-timelike vector. -/
def safeUniformShift (d m : ℕ) : Fin (m + 1) → Fin (d + 1) → ℂ :=
  fun _ μ => Complex.I * safeBasepointVec d μ

/-- `reducedDiffSection` normalized at the zero basepoint. -/
@[simp] theorem reducedDiffSection_zero (n d : ℕ) [NeZero n]
    (η : Fin (n - 1) → Fin (d + 1) → ℂ) (μ : Fin (d + 1)) :
    reducedDiffSection n d η ⟨0, Nat.pos_of_neZero n⟩ μ = 0 := by
  simp [reducedDiffSection, diffCoordEquiv_symm_apply, prependZeroDiff]

/-- The safe absolute representative of a reduced configuration, obtained by
placing the basepoint at `i e₀` instead of `0`. -/
def safeSection (d m : ℕ) :
    ReducedNPointConfig d m → (Fin (m + 1) → Fin (d + 1) → ℂ) :=
  fun η k μ => reducedDiffSection (m + 1) d η k μ + safeUniformShift d m k μ

@[simp] theorem safeSection_apply (d m : ℕ)
    (η : ReducedNPointConfig d m) (k : Fin (m + 1)) (μ : Fin (d + 1)) :
    safeSection d m η k μ =
      reducedDiffSection (m + 1) d η k μ + Complex.I * safeBasepointVec d μ := by
  rfl

@[simp] theorem safeSection_zero (d m : ℕ)
    (η : ReducedNPointConfig d m) (μ : Fin (d + 1)) :
    safeSection d m η 0 μ = Complex.I * safeBasepointVec d μ := by
  haveI : NeZero (m + 1) := ⟨Nat.succ_ne_zero m⟩
  have hzero :
      reducedDiffSection (m + 1) d η ⟨0, Nat.succ_pos _⟩ μ = 0 :=
    reducedDiffSection_zero (n := m + 1) (d := d) η μ
  change reducedDiffSection (m + 1) d η ⟨0, Nat.succ_pos _⟩ μ +
      safeUniformShift d m ⟨0, Nat.succ_pos _⟩ μ =
    Complex.I * safeBasepointVec d μ
  rw [hzero]
  simp [safeUniformShift]

/-- The safe section preserves reduced differences because the added basepoint
shift is uniform in the configuration index. -/
@[simp] theorem reducedDiffMap_safeSection (d m : ℕ)
    (η : ReducedNPointConfig d m) :
    reducedDiffMap (m + 1) d (safeSection d m η) = η := by
  calc
    reducedDiffMap (m + 1) d (safeSection d m η)
        = reducedDiffMap (m + 1) d
            (fun k μ => reducedDiffSection (m + 1) d η k μ +
              (Complex.I * safeBasepointVec d μ)) := by
              rfl
    _ = reducedDiffMap (m + 1) d (reducedDiffSection (m + 1) d η) := by
          simpa using reducedDiffMap_translate_uniform_eq (m + 1) d
            (reducedDiffSection (m + 1) d η) (fun μ => Complex.I * safeBasepointVec d μ)
    _ = η := reducedDiffMap_section (m + 1) d η

/-- Reduced real-Lorentz invariance on the reduced forward tube. This is the
part of the reduced symmetry that can already be descended directly from the
absolute forward-tube witness. -/
def IsReducedRealLorentzInvariantOnTube [NeZero d]
    (F : ReducedNPointConfig d m → ℂ) : Prop :=
  ∀ (Λ : LorentzGroup d) (η : ReducedNPointConfig d m),
    η ∈ ReducedForwardTubeN d m →
    complexLorentzAction
        (ComplexLorentzGroup.ofReal (wightmanToLorentzGroup Λ)) η ∈
      ReducedForwardTubeN d m →
    F
        (complexLorentzAction
          (ComplexLorentzGroup.ofReal (wightmanToLorentzGroup Λ)) η) =
      F η

/-- The part of the reduced forward-tube input that can be obtained immediately
from the absolute witness by safe-section descent, before solving the reduced
boundary-value and permutation-flow bridge. -/
structure ReducedForwardTubePreInput (d m : ℕ) [NeZero d] where
  toFun : ReducedNPointConfig d m → ℂ
  holomorphic :
    DifferentiableOn ℂ toFun (ReducedForwardTubeN d m)
  real_lorentz_invariant :
    IsReducedRealLorentzInvariantOnTube (d := d) (m := m) toFun

/-- Promote a reduced product-cone direction to a full `(m + 1)`-tuple of
difference coordinates by inserting a future-timelike basepoint direction in
the zeroth slot. -/
def liftReducedDirection (d m : ℕ) :
    (Fin m → Fin (d + 1) → ℝ) → Fin (m + 1) → Fin (d + 1) → ℝ :=
  fun η k =>
    if hk : k.val = 0 then safeBasepointVec d
    else η ⟨k.val - 1, by omega⟩

@[simp] theorem liftReducedDirection_zero (d m : ℕ)
    (η : Fin m → Fin (d + 1) → ℝ) :
    liftReducedDirection d m η 0 = safeBasepointVec d := by
  ext μ
  simp [liftReducedDirection]

@[simp] theorem liftReducedDirection_succ (d m : ℕ)
    (η : Fin m → Fin (d + 1) → ℝ) (j : Fin m) :
    liftReducedDirection d m η j.succ = η j := by
  ext μ
  simp [liftReducedDirection]

/-- The absolute approach direction obtained by partial summing a lifted reduced
product-cone direction satisfies the ordinary absolute forward-cone condition. -/
def absoluteDirectionOfReduced
    (d m : ℕ) (η : Fin m → Fin (d + 1) → ℝ) :
    Fin (m + 1) → Fin (d + 1) → ℝ :=
  (realDiffCoordCLE (m + 1) d).symm (liftReducedDirection d m η)

/-- Full real difference coordinates with a chosen real basepoint in slot `0`
and reduced variables in the remaining slots. -/
def prependBasepointReal (d m : ℕ) :
    SpacetimeDim d → (Fin m → Fin (d + 1) → ℝ) →
      Fin (m + 1) → Fin (d + 1) → ℝ :=
  fun x₀ ξ k =>
    if hk : k.val = 0 then x₀
    else ξ ⟨k.val - 1, by omega⟩

@[simp] theorem prependBasepointReal_zero (d m : ℕ)
    (x₀ : SpacetimeDim d) (ξ : Fin m → Fin (d + 1) → ℝ) :
    prependBasepointReal d m x₀ ξ 0 = x₀ := by
  ext μ
  simp [prependBasepointReal]

@[simp] theorem prependBasepointReal_succ (d m : ℕ)
    (x₀ : SpacetimeDim d) (ξ : Fin m → Fin (d + 1) → ℝ) (j : Fin m) :
    prependBasepointReal d m x₀ ξ j.succ = ξ j := by
  ext μ
  simp [prependBasepointReal]

@[simp] theorem reducedDiffMapReal_realDiffCoordCLE_symm_prependBasepointReal
    (d m : ℕ) (x₀ : SpacetimeDim d) (ξ : Fin m → Fin (d + 1) → ℝ) :
    reducedDiffMapReal (m + 1) d
      ((realDiffCoordCLE (m + 1) d).symm (prependBasepointReal d m x₀ ξ)) = ξ := by
  ext j μ
  change
    (realDiffCoordCLE (m + 1) d).symm (prependBasepointReal d m x₀ ξ)
        ⟨j.val + 1, by omega⟩ μ -
      (realDiffCoordCLE (m + 1) d).symm (prependBasepointReal d m x₀ ξ)
        ⟨j.val, by omega⟩ μ = ξ j μ
  have h :=
    congrFun
      (congrFun
        ((realDiffCoordCLE (m + 1) d).apply_symm_apply
          (prependBasepointReal d m x₀ ξ)) j.succ) μ
  simpa [realDiffCoordCLE_apply, prependBasepointReal] using h

@[simp] theorem absoluteDirectionOfReduced_zero (d m : ℕ)
    (η : Fin m → Fin (d + 1) → ℝ) :
    absoluteDirectionOfReduced d m η 0 = safeBasepointVec d := by
  ext μ
  have h :=
    congrFun
      (congrFun
        ((realDiffCoordCLE (m + 1) d).apply_symm_apply
          (liftReducedDirection d m η)) 0) μ
  simpa [absoluteDirectionOfReduced, realDiffCoordCLE_apply, liftReducedDirection] using h

@[simp] theorem reducedDiffMapReal_absoluteDirectionOfReduced (d m : ℕ)
    (η : Fin m → Fin (d + 1) → ℝ) :
    reducedDiffMapReal (m + 1) d (absoluteDirectionOfReduced d m η) = η := by
  ext j μ
  change
    absoluteDirectionOfReduced d m η ⟨j.val + 1, by omega⟩ μ -
      absoluteDirectionOfReduced d m η ⟨j.val, by omega⟩ μ = η j μ
  have h :=
    congrFun
      (congrFun
        ((realDiffCoordCLE (m + 1) d).apply_symm_apply
          (liftReducedDirection d m η)) j.succ) μ
  simpa [absoluteDirectionOfReduced, realDiffCoordCLE_apply, liftReducedDirection] using h

/-- The absolute complex approach point corresponding to a real basepoint
parameter `x₀`, reduced real coordinate `ξ`, reduced cone direction `η`, and
imaginary scale `ε > 0`. -/
def absoluteApproachOfReduced (d m : ℕ)
    (x₀ : SpacetimeDim d) (ξ η : Fin m → Fin (d + 1) → ℝ) (ε : ℝ) :
    Fin (m + 1) → Fin (d + 1) → ℂ :=
  fun k μ =>
    (((realDiffCoordCLE (m + 1) d).symm (prependBasepointReal d m x₀ ξ) k μ : ℂ) +
      ε * (absoluteDirectionOfReduced d m η k μ : ℂ) * Complex.I)

@[simp] theorem reducedDiffMap_absoluteApproachOfReduced
    (d m : ℕ) (x₀ : SpacetimeDim d)
    (ξ η : Fin m → Fin (d + 1) → ℝ) (ε : ℝ) :
    reducedDiffMap (m + 1) d (absoluteApproachOfReduced d m x₀ ξ η ε) =
      (fun j μ => (ξ j μ : ℂ) + ε * (η j μ : ℂ) * Complex.I) := by
  ext j μ
  change
    absoluteApproachOfReduced d m x₀ ξ η ε ⟨j.val + 1, by omega⟩ μ -
      absoluteApproachOfReduced d m x₀ ξ η ε ⟨j.val, by omega⟩ μ =
    (ξ j μ : ℂ) + ε * (η j μ : ℂ) * Complex.I
  have hξ :
      (realDiffCoordCLE (m + 1) d).symm (prependBasepointReal d m x₀ ξ)
          ⟨j.val + 1, by omega⟩ μ -
        (realDiffCoordCLE (m + 1) d).symm (prependBasepointReal d m x₀ ξ)
          ⟨j.val, by omega⟩ μ =
      ξ j μ := by
    have h := congrFun
      (congrFun
        (reducedDiffMapReal_realDiffCoordCLE_symm_prependBasepointReal
          (d := d) (m := m) x₀ ξ) j) μ
    change
      (realDiffCoordCLE (m + 1) d).symm (prependBasepointReal d m x₀ ξ)
          ⟨j.val + 1, by omega⟩ μ -
        (realDiffCoordCLE (m + 1) d).symm (prependBasepointReal d m x₀ ξ)
          ⟨j.val, by omega⟩ μ = ξ j μ at h
    exact h
  have hη :
      absoluteDirectionOfReduced d m η ⟨j.val + 1, by omega⟩ μ -
        absoluteDirectionOfReduced d m η ⟨j.val, by omega⟩ μ =
      η j μ := by
    have h := congrFun
      (congrFun
        (reducedDiffMapReal_absoluteDirectionOfReduced (d := d) (m := m) η) j) μ
    change
      absoluteDirectionOfReduced d m η ⟨j.val + 1, by omega⟩ μ -
        absoluteDirectionOfReduced d m η ⟨j.val, by omega⟩ μ = η j μ at h
    exact h
  have hξ' :
      (((realDiffCoordCLE (m + 1) d).symm (prependBasepointReal d m x₀ ξ)
        ⟨j.val + 1, by omega⟩ μ : ℂ) -
      ((realDiffCoordCLE (m + 1) d).symm (prependBasepointReal d m x₀ ξ)
        ⟨j.val, by omega⟩ μ : ℂ)) = ξ j μ := by
    exact_mod_cast hξ
  have hη' :
      ((absoluteDirectionOfReduced d m η ⟨j.val + 1, by omega⟩ μ : ℂ) -
        (absoluteDirectionOfReduced d m η ⟨j.val, by omega⟩ μ : ℂ)) = η j μ := by
    exact_mod_cast hη
  calc
    absoluteApproachOfReduced d m x₀ ξ η ε ⟨j.val + 1, by omega⟩ μ -
        absoluteApproachOfReduced d m x₀ ξ η ε ⟨j.val, by omega⟩ μ
      = (((realDiffCoordCLE (m + 1) d).symm (prependBasepointReal d m x₀ ξ)
            ⟨j.val + 1, by omega⟩ μ : ℂ) -
          ((realDiffCoordCLE (m + 1) d).symm (prependBasepointReal d m x₀ ξ)
            ⟨j.val, by omega⟩ μ : ℂ)) +
        ε * (((absoluteDirectionOfReduced d m η ⟨j.val + 1, by omega⟩ μ : ℂ) -
          (absoluteDirectionOfReduced d m η ⟨j.val, by omega⟩ μ : ℂ)) * Complex.I) := by
            simp [absoluteApproachOfReduced]
            ring
    _ = (ξ j μ : ℂ) + ε * ((η j μ : ℂ) * Complex.I) := by
          rw [hξ', hη']
    _ = (ξ j μ : ℂ) + ε * (η j μ : ℂ) * Complex.I := by
          ring

/-- Backward shift on `Fin n`-indexed tuples: sends index `k` to the value at
    index `k - 1`, with index `0` mapping to `0`. -/
def backwardShiftLM (n d : ℕ) :
    (Fin n → Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin n → Fin (d + 1) → ℝ) where
  toFun x k μ := if k.val = 0 then 0 else x ⟨k.val - 1, by omega⟩ μ
  map_add' x y := by ext k μ; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' r x := by
    ext k μ; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs <;> simp

theorem realDiffCoord_eq_id_sub_backwardShift (n d : ℕ) :
    (realDiffCoordLinearEquiv n d).toLinearMap = LinearMap.id - backwardShiftLM n d := by
  apply LinearMap.ext; intro x; funext k μ
  simp only [LinearEquiv.coe_toLinearMap, LinearMap.sub_apply, LinearMap.id_apply,
    backwardShiftLM, LinearMap.coe_mk, AddHom.coe_mk]
  show realDiffCoordFun n d x k μ = x k μ - (if k.val = 0 then 0 else x ⟨k.val - 1, _⟩ μ)
  simp only [realDiffCoordFun]
  by_cases hk : k.val = 0 <;> simp [hk]

theorem backwardShiftLM_pow_apply (n d : ℕ) :
    ∀ (m : ℕ) (x : Fin n → Fin (d + 1) → ℝ) (k : Fin n) (μ : Fin (d + 1)),
    (backwardShiftLM n d ^ m) x k μ =
      if k.val < m then 0 else x ⟨k.val - m, by omega⟩ μ := by
  intro m
  induction m with
  | zero => intro x k μ; simp
  | succ m ih =>
    intro x k μ
    -- f^(m+1) = f^m * f definitionally, so (f^(m+1)) x = f^m (f x)
    show (backwardShiftLM n d ^ m) (backwardShiftLM n d x) k μ = _
    rw [ih]
    simp only [backwardShiftLM, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hkm : k.val < m
    · simp [hkm, show k.val < m + 1 from by omega]
    · push_neg at hkm
      simp only [show ¬(k.val < m) from by omega, ↓reduceIte]
      by_cases hkm1 : k.val - m = 0
      · simp [hkm1, show k.val < m + 1 from by omega]
      · simp only [hkm1, ↓reduceIte, show ¬(k.val < m + 1) from by omega,
          show k.val - m - 1 = k.val - (m + 1) from by omega]

theorem backwardShiftLM_isNilpotent (n d : ℕ) :
    IsNilpotent (backwardShiftLM n d) := by
  refine ⟨n, ?_⟩
  apply LinearMap.ext; intro x; funext k μ
  simp only [LinearMap.zero_apply, Pi.zero_apply]
  rw [backwardShiftLM_pow_apply, if_pos k.isLt]

theorem realDiffCoord_det_eq_one (n d : ℕ) :
    LinearMap.det (realDiffCoordLinearEquiv n d).toLinearMap = 1 := by
  rw [realDiffCoord_eq_id_sub_backwardShift]
  have h_alg : LinearMap.id - backwardShiftLM n d =
      algebraMap ℝ (Module.End ℝ _) 1 - backwardShiftLM n d := by
    congr 1; ext; simp [Algebra.algebraMap_eq_smul_one]
  rw [h_alg, ← LinearMap.eval_charpoly (backwardShiftLM n d) 1,
    (backwardShiftLM_isNilpotent n d).charpoly_eq_X_pow_finrank]
  simp

/-- The partial-sum operator `(realDiffCoordCLE n d).symm` preserves Lebesgue
volume. Its matrix (in any standard basis ordering) is lower-triangular with
all-ones diagonal, so `|det| = 1` and the measure-theoretic Jacobian is `1`. -/
theorem realDiffCoordCLE_symm_measurePreserving (n d : ℕ) :
    MeasureTheory.MeasurePreserving
      (⇑(realDiffCoordCLE n d).symm)
      MeasureTheory.volume MeasureTheory.volume := by
  constructor
  · exact (realDiffCoordCLE n d).symm.continuous.measurable
  · have h_det := realDiffCoord_det_eq_one n d
    ext s hs
    rw [MeasureTheory.Measure.map_apply
      ((realDiffCoordCLE n d).symm.continuous.measurable) hs]
    change MeasureTheory.volume ((realDiffCoordLinearEquiv n d).symm ⁻¹' s) =
      MeasureTheory.volume s
    rw [MeasureTheory.Measure.addHaar_preimage_linearEquiv MeasureTheory.volume
      (realDiffCoordLinearEquiv n d).symm s, LinearEquiv.symm_symm]
    simp [h_det]

/-- `prependBasepointReal` agrees with Mathlib's `Fin.cons`. -/
theorem prependBasepointReal_eq_finCons (d m : ℕ)
    (x₀ : SpacetimeDim d) (ξ : Fin m → Fin (d + 1) → ℝ) :
    prependBasepointReal d m x₀ ξ = Fin.cons x₀ ξ := by
  ext ⟨k, hk⟩ μ
  simp only [prependBasepointReal]
  rcases k with _ | k
  · simp [Fin.cons]
  · simp [Fin.cons]

/-- Integrating over absolute real coordinates is equivalent to changing
variables to the real full-difference chart, whose Jacobian is `1`, and then
splitting the integral into basepoint and reduced-difference variables. -/
theorem integral_realDiffCoord_change_variables
    [NeZero d] (m : ℕ) (G : NPointDomain d (m + 1) → ℂ)
    (hG : MeasureTheory.Integrable G) :
    ∫ x, G x =
      ∫ ξ : NPointDomain d m, ∫ x₀ : SpacetimeDim d,
        G ((realDiffCoordCLE (m + 1) d).symm (prependBasepointReal d m x₀ ξ)) := by
  -- Step 1: Change variables by CLE.symm (volume-preserving, det = 1)
  let eCLE := (realDiffCoordCLE (m + 1) d).symm.toHomeomorph.toMeasurableEquiv
  have h_mp_cle : MeasureTheory.MeasurePreserving eCLE
      MeasureTheory.volume MeasureTheory.volume := by
    simpa [eCLE] using realDiffCoordCLE_symm_measurePreserving (m + 1) d
  set H := fun y => G (eCLE y) with hH_def
  have h1 : ∫ x, G x = ∫ y, H y :=
    (h_mp_cle.integral_comp' (g := G)).symm
  -- Step 2: Split Fin (m+1) → V into V × (Fin m → V) via piFinSuccAbove
  let eSplit := MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin (m + 1) => Fin (d + 1) → ℝ) 0
  have h_mp_split : MeasureTheory.MeasurePreserving eSplit
      MeasureTheory.volume
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
    simpa [eSplit, MeasureTheory.Measure.volume_eq_prod] using
      MeasureTheory.volume_preserving_piFinSuccAbove
      (fun _ : Fin (m + 1) => Fin (d + 1) → ℝ) 0
  -- Step 3: Integrability on the product space
  have hH_int : MeasureTheory.Integrable H := by
    exact (h_mp_cle.integrable_comp_emb eCLE.measurableEmbedding (g := G)).mpr hG
  have hH_pair_int : MeasureTheory.Integrable
      (fun p : (Fin (d + 1) → ℝ) × (Fin m → Fin (d + 1) → ℝ) =>
        H (eSplit.symm p))
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
    have hiff := h_mp_split.symm.integrable_comp_emb
      eSplit.symm.measurableEmbedding (g := H)
    exact hiff.2 hH_int
  -- Step 4: Fubini + algebraic identity
  rw [h1]
  calc ∫ y, H y
      = ∫ p : (Fin (d + 1) → ℝ) × (Fin m → Fin (d + 1) → ℝ),
          H (eSplit.symm p) := by
        symm
        exact h_mp_split.symm.integral_comp' (g := H)
    _ = ∫ ξ : NPointDomain d m, ∫ x₀ : SpacetimeDim d,
          H (eSplit.symm (x₀, ξ)) :=
        MeasureTheory.integral_prod_symm _ hH_pair_int
    _ = ∫ ξ, ∫ x₀, G ((realDiffCoordCLE (m + 1) d).symm
          (prependBasepointReal d m x₀ ξ)) := by
        simp [hH_def, eCLE, eSplit, MeasurableEquiv.piFinSuccAbove_symm_apply,
          Fin.consEquiv, prependBasepointReal_eq_finCons]

end BHW
