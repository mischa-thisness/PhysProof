import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Compactness of U(n) and SU(n) — road-003 U2's first brick, priced by the audit — Mathlib at our pin has NO compactness statement for Matrix.unitaryGroup or specialUnitaryGroup. -/

namespace PhysProof
namespace UnitaryGroupCompact

open Matrix Set Metric

variable (n : ℕ)

theorem norm_entry_le_one {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (k i : Fin n) : ‖U k i‖ ≤ 1 := by
  have h : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hii : (star U * U) i i = (1 : Matrix (Fin n) (Fin n) ℂ) i i := by rw [h]
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hii
  have hterm : ∀ j, (star U) i j * U j i = (Complex.normSq (U j i) : ℂ) := by
    intro j
    rw [Matrix.star_apply, RCLike.star_def]
    exact (Complex.normSq_eq_conj_mul_self).symm
  rw [Finset.sum_congr rfl fun j _ => hterm j] at hii
  have hre : (∑ j, (Complex.normSq (U j i) : ℂ)).re = 1 := by rw [hii]; simp
  rw [Complex.re_sum] at hre
  simp only [Complex.ofReal_re] at hre
  have hle : Complex.normSq (U k i) ≤ 1 := by
    rw [← hre]
    exact Finset.single_le_sum (f := fun j => Complex.normSq (U j i))
      (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ k)
  rw [Complex.normSq_eq_norm_sq] at hle
  nlinarith [norm_nonneg (U k i)]

theorem isClosed_unitaryGroup :
    IsClosed ((Matrix.unitaryGroup (Fin n) ℂ : Submonoid _)
      : Set (Matrix (Fin n) (Fin n) ℂ)) := by
  have hf : Continuous fun U : Matrix (Fin n) (Fin n) ℂ =>
      (star U * U, U * star U) :=
    (continuous_id.matrix_conjTranspose.matrix_mul continuous_id).prodMk
      (continuous_id.matrix_mul continuous_id.matrix_conjTranspose)
  have hset : ((Matrix.unitaryGroup (Fin n) ℂ : Submonoid _)
        : Set (Matrix (Fin n) (Fin n) ℂ))
      = (fun U : Matrix (Fin n) (Fin n) ℂ => (star U * U, U * star U))
          ⁻¹' {(1, 1)} := by
    ext U
    simp [Unitary.mem_iff, Prod.ext_iff]
  rw [hset]
  exact IsClosed.preimage hf isClosed_singleton

theorem isCompact_unitaryGroup :
    IsCompact ((Matrix.unitaryGroup (Fin n) ℂ : Submonoid _)
      : Set (Matrix (Fin n) (Fin n) ℂ)) := by
  have hpi : IsCompact (Set.pi Set.univ fun _ : Fin n =>
      Set.pi Set.univ fun _ : Fin n => closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ =>
      isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  refine IsCompact.of_isClosed_subset hpi (isClosed_unitaryGroup n) ?_
  intro U hU
  intro k _
  intro i _
  rw [mem_closedBall_zero_iff]
  exact norm_entry_le_one n hU k i

instance : CompactSpace (Matrix.unitaryGroup (Fin n) ℂ) :=
  isCompact_iff_compactSpace.mp (isCompact_unitaryGroup n)

theorem isCompact_specialUnitaryGroup :
    IsCompact ((Matrix.specialUnitaryGroup (Fin n) ℂ : Submonoid _)
      : Set (Matrix (Fin n) (Fin n) ℂ)) := by
  have hset : ((Matrix.specialUnitaryGroup (Fin n) ℂ : Submonoid _)
        : Set (Matrix (Fin n) (Fin n) ℂ))
      = ((Matrix.unitaryGroup (Fin n) ℂ : Submonoid _)
          : Set (Matrix (Fin n) (Fin n) ℂ))
        ∩ (fun U : Matrix (Fin n) (Fin n) ℂ => U.det) ⁻¹' {1} := by
    ext U
    simp [Matrix.mem_specialUnitaryGroup_iff]
  rw [hset]
  exact (isCompact_unitaryGroup n).inter_right
    (IsClosed.preimage (continuous_id.matrix_det) isClosed_singleton)

instance : CompactSpace (Matrix.specialUnitaryGroup (Fin n) ℂ) :=
  isCompact_iff_compactSpace.mp (isCompact_specialUnitaryGroup n)

instance : IsTopologicalGroup (Matrix.specialUnitaryGroup (Fin n) ℂ) where
  continuous_mul := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).matrix_mul
      (continuous_subtype_val.comp continuous_snd)
  continuous_inv := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.matrix_conjTranspose

example : CompactSpace (Matrix.unitaryGroup (Fin 2) ℂ) := inferInstance
example : CompactSpace (Matrix.specialUnitaryGroup (Fin 2) ℂ) := inferInstance

end UnitaryGroupCompact
end PhysProof

namespace PhysProof.UnitaryGroupCompact
assert_no_sorry norm_entry_le_one
assert_no_sorry isClosed_unitaryGroup
assert_no_sorry isCompact_unitaryGroup
assert_no_sorry isCompact_specialUnitaryGroup
end PhysProof.UnitaryGroupCompact

namespace PhysProof.UnitaryGroupCompact
assert_pure_kernel norm_entry_le_one
assert_pure_kernel isClosed_unitaryGroup
assert_pure_kernel isCompact_unitaryGroup
assert_pure_kernel isCompact_specialUnitaryGroup
end PhysProof.UnitaryGroupCompact
