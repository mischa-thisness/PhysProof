import PhysProof.Algebra.LieGroup.SOConnectivity
import PhysProof.Mathlib.MatrixMeasurableSpace
import PhysProof.Physics.QFT.Axioms.SchwingerHierarchyControls
import PhysProof.Physics.QFT.Constructive.WilsonContinuumLimit

/-! Wilson Continuum Controls — For SU(n) the zero theory meets every clause of the Yang–Mills statement except the connected two-point function. -/

noncomputable section
open Filter
open scoped Topology

namespace PhysProof.WilsonContinuum
open OSSchwartz SchwingerHierarchyControls

def specialUnitaryEmbedding (n : ℕ) : UnitaryEmbedding (SpecialUnitaryGroup n) where
  dim := n
  hom :=
    { toFun := fun A => ⟨A.val, Matrix.mem_unitaryGroup_iff.mpr A.prop.1⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl }
  continuous_hom := continuous_subtypeVal.subtype_mk _
  injective_hom := fun _ _ h =>
    Subtype.ext (congrArg (fun U : Matrix.unitaryGroup (Fin n) ℂ => U.val) h)

def zeroStrengthData : LatticeData where
  spacing := fun i => 1 / ((i : ℝ) + 1)
  spacing_pos := fun i => one_div_pos.mpr (Nat.cast_add_one_pos i)
  size := fun i => (i + 1) ^ 2
  size_pos := fun i => pow_pos (Nat.succ_pos i) 2
  inverseCoupling := fun i => i
  fieldStrength := fun _ => 0
  subtraction := fun _ => 0

theorem zeroStrengthData_volume (i : ℕ) :
    zeroStrengthData.spacing i * (zeroStrengthData.size i : ℝ) = (i : ℝ) + 1 := by
  have hi : (i : ℝ) + 1 ≠ 0 := (Nat.cast_add_one_pos i).ne'
  change 1 / ((i : ℝ) + 1) * (((i + 1) ^ 2 : ℕ) : ℝ) = (i : ℝ) + 1
  push_cast
  rw [one_div, pow_two, inv_mul_cancel_left₀ hi]

theorem zeroHierarchy_isWilsonContinuumLimit {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] (ρ : UnitaryEmbedding G) :
    IsWilsonContinuumLimit ρ zeroStrengthData zeroHierarchy where
  spacing_tendsto := tendsto_one_div_add_atTop_nhds_zero_nat
  volume_tendsto := Tendsto.congr (fun i => (zeroStrengthData_volume i).symm)
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  inverseCoupling_tendsto := tendsto_natCast_atTop_atTop
  correlation_tendsto := fun n f _ => by
    have h : ∀ i, latticeCorrelation ρ zeroStrengthData i f = zeroHierarchy n f := by
      intro i
      by_cases hn : n = 0
      · subst hn
        rw [latticeCorrelation_zero_points, zeroHierarchy_zero]
      · rw [latticeCorrelation_eq_zero ρ zeroStrengthData rfl hn, zeroHierarchy_of_ne hn]
    exact Tendsto.congr (fun i => (h i).symm) tendsto_const_nhds

theorem zeroHierarchy_meets_all_but_connected (n : ℕ) (hn : 2 ≤ n) (Δ : ℝ) :
    haveI : CompactSimpleLieGroup (SpecialUnitaryGroup n) := instCompactSimpleLieGroupSU n hn
    IsYangMillsHierarchy (SpecialUnitaryGroup n) zeroHierarchy ∧ OSAxioms zeroHierarchy ∧
      HasExponentialClustering zeroHierarchy Δ ∧ ¬ HasConnectedTwoPoint zeroHierarchy := by
  let _ : MeasurableSpace (SpecialUnitaryGroup n) := borel (SpecialUnitaryGroup n)
  have _ : BorelSpace (SpecialUnitaryGroup n) := ⟨rfl⟩
  have _ : IsTopologicalGroup (SpecialUnitaryGroup n) := instIsTopologicalGroupSU n
  have _ : SecondCountableTopology (SpecialUnitaryGroup n) :=
    TopologicalSpace.secondCountableTopology_induced (SpecialUnitaryGroup n)
      (Matrix (Fin n) (Fin n) ℂ) Subtype.val
  exact ⟨⟨specialUnitaryEmbedding n, zeroStrengthData,
      zeroHierarchy_isWilsonContinuumLimit (specialUnitaryEmbedding n)⟩,
    zeroHierarchy_osAxioms, zeroHierarchy_hasExponentialClustering Δ,
    zeroHierarchy_not_hasConnectedTwoPoint⟩

end PhysProof.WilsonContinuum

assert_pure_kernel PhysProof.WilsonContinuum.zeroHierarchy_isWilsonContinuumLimit
assert_pure_kernel PhysProof.WilsonContinuum.zeroHierarchy_meets_all_but_connected
