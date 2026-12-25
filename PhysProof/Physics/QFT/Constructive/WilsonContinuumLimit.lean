import PhysProof.Physics.QFT.Axioms.SchwingerHierarchy
import PhysProof.Physics.QFT.Constructive.LatticeRectangle
import PhysProof.Algebra.LieGroup.CompactSimple
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Instances.Matrix
import PhysProof.Util.AssertPureKernel

/-! Wilson Lattice Measure — The Wilson action, its probability measure on periodic lattices for a compact gauge group, and smearing functions of separated support. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace PhysProof.WilsonContinuum
open OSSchwartz LatticeRectangle

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure UnitaryEmbedding (G : Type*) [TopologicalSpace G] [Group G] where
  dim : ℕ
  hom : G →* Matrix.unitaryGroup (Fin dim) ℂ
  continuous_hom : Continuous hom
  injective_hom : Function.Injective hom

section correlations

variable {G : Type*} [TopologicalSpace G] [Group G] {L : ℕ}

def plaquette (U : Edge 4 L → G) (x : Site 4 L) (μ ν : Fin 4) : G :=
  U (x, μ) * U (shift x μ, ν) * (U (shift x ν, μ))⁻¹ * (U (x, ν))⁻¹

def actionDensity (ρ : UnitaryEmbedding G) (U : Edge 4 L → G) (x : Site 4 L) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then
    1 - (Matrix.trace (ρ.hom (plaquette U x μ ν) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)).re / ρ.dim
  else 0

def wilsonAction [NeZero L] (ρ : UnitaryEmbedding G) (U : Edge 4 L → G) : ℝ :=
  ∑ x : Site 4 L, actionDensity ρ U x

def latticePosition (a : ℝ) (x : Site 4 L) : Spacetime :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ => a * ((x μ).valMinAbs : ℝ)

variable [IsTopologicalGroup G]

theorem continuous_plaquette (x : Site 4 L) (μ ν : Fin 4) :
    Continuous fun U : Edge 4 L → G => plaquette U x μ ν := by
  unfold plaquette
  exact (((continuous_apply (x, μ)).mul (continuous_apply (shift x μ, ν))).mul
    (continuous_apply (shift x ν, μ)).inv).mul (continuous_apply (x, ν)).inv

theorem continuous_actionDensity (ρ : UnitaryEmbedding G) (x : Site 4 L) :
    Continuous fun U : Edge 4 L → G => actionDensity ρ U x := by
  unfold actionDensity
  refine continuous_finsetSum _ fun μ _ => continuous_finsetSum _ fun ν _ => ?_
  by_cases h : μ < ν
  · simp only [h, ite_true]
    exact continuous_const.sub ((Complex.continuous_re.comp (Continuous.matrix_trace
      (continuous_subtype_val.comp (ρ.continuous_hom.comp
        (continuous_plaquette x μ ν))))).div_const _)
  · simp only [h, ite_false]
    exact continuous_const

theorem continuous_wilsonAction [NeZero L] (ρ : UnitaryEmbedding G) :
    Continuous fun U : Edge 4 L → G => wilsonAction ρ U := by
  unfold wilsonAction
  exact continuous_finsetSum _ fun x _ => continuous_actionDensity ρ x

variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

def haarLinks (G : Type*) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (L : ℕ) [NeZero L] : Measure (Edge 4 L → G) :=
  Measure.pi fun _ => Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)

local instance haarLinks_isProbabilityMeasure [NeZero L] :
    IsProbabilityMeasure (haarLinks G L) := by
  haveI : IsProbabilityMeasure
      (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)) :=
    ⟨by simpa using Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G))⟩
  unfold haarLinks
  infer_instance

def wilsonExpectation [NeZero L] (ρ : UnitaryEmbedding G) (β : ℝ)
    (A : (Edge 4 L → G) → ℝ) : ℝ :=
  (∫ U, A U * Real.exp (-β * wilsonAction ρ U) ∂haarLinks G L) /
    ∫ U, Real.exp (-β * wilsonAction ρ U) ∂haarLinks G L

theorem wilsonExpectation_zero [NeZero L] (ρ : UnitaryEmbedding G) (β : ℝ) :
    wilsonExpectation (L := L) ρ β (fun _ => 0) = 0 := by
  unfold wilsonExpectation
  simp only [zero_mul, integral_zero, zero_div]

theorem wilsonExpectation_one [NeZero L] [SecondCountableTopology G] (ρ : UnitaryEmbedding G)
    (β : ℝ) : wilsonExpectation (L := L) ρ β (fun _ => 1) = 1 := by
  have h : 0 < ∫ U, Real.exp (-β * wilsonAction ρ U) ∂haarLinks G L :=
    WilsonGibbs.partitionZ_pos (haarLinks G L) (fun U => wilsonAction ρ U)
      (continuous_wilsonAction ρ) β
  unfold wilsonExpectation
  simp only [one_mul]
  exact div_self h.ne'

def SeparatedSupport {n : ℕ} (f : Test n) : Prop :=
  HasCompactSupport f ∧ ∀ x ∈ tsupport f, ∀ j k : Fin n, j ≠ k → point x j ≠ point x k

end correlations

assert_pure_kernel continuous_wilsonAction
assert_pure_kernel haarLinks_isProbabilityMeasure
assert_pure_kernel wilsonExpectation_one

end PhysProof.WilsonContinuum
