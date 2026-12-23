import PhysProof.Physics.QFT.Axioms.SchwingerHierarchy
import PhysProof.Physics.QFT.Constructive.LatticeRectangle
import PhysProof.Algebra.LieGroup.CompactSimple
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Instances.Matrix
import PhysProof.Util.AssertPureKernel

/-! Wilson Continuum Limit — Lattice correlations of the action density for a compact gauge group, their continuum limit, and the existence and mass gap statement. -/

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

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure LatticeData where
  spacing : ℕ → ℝ
  spacing_pos : ∀ i, 0 < spacing i
  size : ℕ → ℕ
  size_pos : ∀ i, 0 < size i
  inverseCoupling : ℕ → ℝ
  fieldStrength : ℕ → ℝ
  subtraction : ℕ → ℝ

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

def latticeCorrelation (ρ : UnitaryEmbedding G) (D : LatticeData) (i : ℕ) {n : ℕ}
    (f : Test n) : ℝ :=
  haveI : NeZero (D.size i) := ⟨(D.size_pos i).ne'⟩
  D.spacing i ^ (4 * n) * ∑ x : Fin n → Site 4 (D.size i),
    f (assemble fun k => latticePosition (D.spacing i) (x k)) *
      wilsonExpectation ρ (D.inverseCoupling i) fun U =>
        ∏ k, D.fieldStrength i * (actionDensity ρ U (x k) - D.subtraction i)

theorem latticeCorrelation_zero_points [SecondCountableTopology G] (ρ : UnitaryEmbedding G)
    (D : LatticeData) (i : ℕ) (f : Test 0) : latticeCorrelation ρ D i f = f 0 := by
  haveI : NeZero (D.size i) := ⟨(D.size_pos i).ne'⟩
  have hx : ∀ y : Configuration 0, y = 0 := fun y => by
    apply (WithLp.equiv 2 (Fin (4 * 0) → ℝ)).injective
    funext j
    exact absurd j.isLt (by omega)
  unfold latticeCorrelation
  simp only [Fin.prod_univ_zero, wilsonExpectation_one, mul_one, Nat.mul_zero, pow_zero, one_mul]
  rw [Fintype.sum_unique, hx (assemble _)]

theorem latticeCorrelation_eq_zero (ρ : UnitaryEmbedding G) (D : LatticeData) {i : ℕ}
    (hZ : D.fieldStrength i = 0) {n : ℕ} (hn : n ≠ 0) (f : Test n) :
    latticeCorrelation ρ D i f = 0 := by
  have hprod : ∀ g : Fin n → ℝ, ∏ k, D.fieldStrength i * g k = 0 := fun g =>
    Finset.prod_eq_zero (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hn⟩) (by rw [hZ, zero_mul])
  unfold latticeCorrelation
  simp only [hprod, wilsonExpectation_zero, mul_zero, Finset.sum_const_zero]

def SeparatedSupport {n : ℕ} (f : Test n) : Prop :=
  HasCompactSupport f ∧ ∀ x ∈ tsupport f, ∀ j k : Fin n, j ≠ k → point x j ≠ point x k

structure IsWilsonContinuumLimit (ρ : UnitaryEmbedding G) (D : LatticeData)
    (S : Hierarchy) : Prop where
  spacing_tendsto : Tendsto D.spacing atTop (𝓝 0)
  volume_tendsto : Tendsto (fun i => D.spacing i * (D.size i : ℝ)) atTop atTop
  inverseCoupling_tendsto : Tendsto D.inverseCoupling atTop atTop
  correlation_tendsto : ∀ (n : ℕ) (f : Test n), SeparatedSupport f →
    Tendsto (fun i => latticeCorrelation ρ D i f) atTop (𝓝 (S n f))

theorem IsWilsonContinuumLimit.eq_zero {ρ : UnitaryEmbedding G} {D : LatticeData}
    {S : Hierarchy} (h : IsWilsonContinuumLimit ρ D S) (hZ : ∀ i, D.fieldStrength i = 0)
    {n : ℕ} (hn : n ≠ 0) {f : Test n} (hf : SeparatedSupport f) : S n f = 0 :=
  tendsto_nhds_unique (h.correlation_tendsto n f hf)
    (Tendsto.congr (fun i => (latticeCorrelation_eq_zero ρ D (hZ i) hn f).symm)
      tendsto_const_nhds)

theorem separatedSupport_of_one {f : Test 1} (hf : HasCompactSupport f) : SeparatedSupport f :=
  ⟨hf, fun _ _ j k hjk => absurd (Subsingleton.elim j k) hjk⟩

theorem separatedSupport_reflectedProduct {f : Test 1} {h : Test (1 + 1)}
    (hf : HasCompactSupport f) (hpos : ∀ x ∈ tsupport f, 0 < time (point x 0))
    (hh : IsReflectedProduct f f h) : SeparatedSupport h := by
  refine ⟨hasCompactSupport_reflectedProduct hf hf hh, fun x hx i j hij heq => ?_⟩
  obtain ⟨h1, h2⟩ := tsupport_reflectedProduct_subset hh hx
  have ha : time (point x (Fin.castAdd 1 (0 : Fin 1))) < 0 := by
    have ht := hpos _ h1
    rw [time_point_timeReflectConfig, point_firstPoints] at ht
    exact neg_pos.mp ht
  have hb : 0 < time (point x (Fin.natAdd 1 (0 : Fin 1))) := by
    have ht := hpos _ h2
    rwa [point_lastPoints] at ht
  have hab : point x (Fin.castAdd 1 (0 : Fin 1)) ≠ point x (Fin.natAdd 1 (0 : Fin 1)) :=
    fun hp => (ha.trans hb).ne (congrArg time hp)
  have hcases : ∀ l : Fin (1 + 1),
      l = Fin.castAdd 1 (0 : Fin 1) ∨ l = Fin.natAdd 1 (0 : Fin 1) := by decide
  rcases hcases i with rfl | rfl <;> rcases hcases j with rfl | rfl
  · exact hij rfl
  · exact hab heq
  · exact hab heq.symm
  · exact hij rfl

theorem IsWilsonContinuumLimit.not_hasConnectedTwoPoint {ρ : UnitaryEmbedding G}
    {D : LatticeData} {S : Hierarchy} (h : IsWilsonContinuumLimit ρ D S)
    (hZ : ∀ i, D.fieldStrength i = 0) : ¬ HasConnectedTwoPoint S := by
  rintro ⟨f, g, hc, hpos, hg, hne⟩
  refine hne ?_
  rw [h.eq_zero hZ (by omega) (separatedSupport_reflectedProduct hc hpos hg),
    h.eq_zero hZ (by omega) (separatedSupport_of_one hc), mul_zero]

end correlations

section statement

variable (G : Type*) [TopologicalSpace G] [Group G] [hG : CompactSimpleLieGroup G]

def IsYangMillsHierarchy (S : Hierarchy) : Prop :=
  letI : MeasurableSpace G := borel G
  haveI : BorelSpace G := ⟨rfl⟩
  haveI : IsTopologicalGroup G := hG.topGroup
  haveI : CompactSpace G := hG.compact
  ∃ (ρ : UnitaryEmbedding G) (D : LatticeData), IsWilsonContinuumLimit ρ D S

def YangMillsMassGap : Prop :=
  ∃ (S : Hierarchy) (Δ : ℝ), 0 < Δ ∧ IsYangMillsHierarchy G S ∧ OSAxioms S ∧
    HasExponentialClustering S Δ ∧ HasConnectedTwoPoint S

def HasYangMillsTheory : Prop :=
  ∃ (S : Hierarchy) (Δ : ℝ), 0 < Δ ∧ IsYangMillsHierarchy G S ∧ HasReconstructedTheory S Δ

end statement

assert_pure_kernel continuous_wilsonAction
assert_pure_kernel haarLinks_isProbabilityMeasure
assert_pure_kernel wilsonExpectation_one
assert_pure_kernel latticeCorrelation_zero_points
assert_pure_kernel latticeCorrelation_eq_zero
assert_pure_kernel IsWilsonContinuumLimit.eq_zero
assert_pure_kernel separatedSupport_reflectedProduct
assert_pure_kernel IsWilsonContinuumLimit.not_hasConnectedTwoPoint

end PhysProof.WilsonContinuum
