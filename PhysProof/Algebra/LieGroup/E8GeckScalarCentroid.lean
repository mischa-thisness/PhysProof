import PhysProof.Algebra.LieGroup.E8GeckSimplicity

/-! The scalar centroid of the actual split real E8 algebra — An adjoint-module endomorphism preserves an actual one-dimensional root space. -/

noncomputable section
namespace PhysProof.E8GeckScalarCentroid
open E8RootSystem E8SimpleBase E8GeckConstruction E8GeckRootIdentification
open LieAlgebra LieModule
local instance : DecidableEq Root := Classical.decEq _
local instance : LieAlgebra.IsKilling ℝ Algebra := E8GeckKillingForm.isKilling
local instance : IsTriangularizable ℝ Cartan Algebra := cartan_triangularizable

abbrev AdjointEnd := Algebra →ₗ⁅ℝ, Algebra⁆ Algebra

theorem root_generator_mem : generators.e (baseIndex 0) ∈
    rootSpace Cartan (generators.baseSupp' (baseIndex 0)).val := by
  change generators.e (baseIndex 0) ∈
    genWeightSpace Algebra (generators.baseSupp (baseIndex 0))
  exact (mem_genWeightSpace _ _ _).mpr fun x => ⟨1, by simp⟩

theorem map_root_generator_mem (T : AdjointEnd) : T (generators.e (baseIndex 0)) ∈
    rootSpace Cartan (generators.baseSupp' (baseIndex 0)).val := by
  have h := LieSubmodule.map_le_iff_le_comap.mp
    (map_genWeightSpace_le (T.restrictLie Cartan)
      (χ := (generators.baseSupp' (baseIndex 0)).val))
  exact h root_generator_mem

theorem scalar_on_root (T : AdjointEnd) :
    ∃ t : ℝ, T (generators.e (baseIndex 0)) = t • generators.e (baseIndex 0) := by
  let α := generators.baseSupp' (baseIndex 0)
  let v : rootSpace Cartan α.val := ⟨generators.e (baseIndex 0), root_generator_mem⟩
  have hv : v ≠ 0 := by
    intro h
    exact (generators.sl2 (baseIndex 0)).e_ne_zero (congrArg Subtype.val h)
  obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_ne_zero' v hv).mp
    (actual_rootSpace_dimension α) ⟨T (generators.e (baseIndex 0)), map_root_generator_mem T⟩
  exact ⟨t, (congrArg Subtype.val ht).symm⟩

theorem exists_scalar (T : AdjointEnd) : ∃ t : ℝ, T = t • LieModuleHom.id := by
  obtain ⟨t, ht⟩ := scalar_on_root T
  let U : AdjointEnd := T - t • LieModuleHom.id
  have he : generators.e (baseIndex 0) ∈ U.ker := by
    rw [LieModuleHom.mem_ker]
    simp [U, ht]
  have hk : U.ker = ⊤ := E8GeckSimplicity.ideal_eq_top_of_nonzero he
    (generators.sl2 (baseIndex 0)).e_ne_zero
  refine ⟨t, LieModuleHom.ext fun x => ?_⟩
  have hx : x ∈ U.ker := by rw [hk]; exact LieSubmodule.mem_top x
  exact sub_eq_zero.mp ((LieModuleHom.mem_ker).mp hx)

theorem scalar_action_injective :
    Function.Injective (fun t : ℝ => (t • LieModuleHom.id : AdjointEnd)) := by
  intro t u h
  have he : (t-u) • generators.e (baseIndex 0) = 0 := by
    rw [sub_smul]
    exact sub_eq_zero.mpr (congrArg (fun T : AdjointEnd => T (generators.e (baseIndex 0))) h)
  rcases smul_eq_zero.mp he with hzero | hzero
  · exact sub_eq_zero.mp hzero
  · exact False.elim ((generators.sl2 (baseIndex 0)).e_ne_zero hzero)

theorem unique_scalar (T : AdjointEnd) : ∃! t : ℝ, T = t • LieModuleHom.id := by
  obtain ⟨t, ht⟩ := exists_scalar T
  exact ⟨t, ht, fun u hu => scalar_action_injective (hu.symm.trans ht)⟩

theorem idempotent_dichotomy (T : AdjointEnd) (h : ∀ x, T (T x) = T x) :
    T = 0 ∨ T = LieModuleHom.id := by
  obtain ⟨t, rfl⟩ := exists_scalar T
  have he : ((t*t)-t) • generators.e (baseIndex 0) = 0 := by
    rw [sub_smul, mul_smul]
    exact sub_eq_zero.mpr (h (generators.e (baseIndex 0)))
  have ht : t*t-t = 0 := (smul_eq_zero.mp he).resolve_right
    (generators.sl2 (baseIndex 0)).e_ne_zero
  have hf : t*(t-1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hf with hz | hz
  · left; simp [hz]
  · right; simp [sub_eq_zero.mp hz]

theorem two_scalar_control :
    ((2 : ℝ) • LieModuleHom.id : AdjointEnd) ≠ 0 ∧
      ((2 : ℝ) • LieModuleHom.id : AdjointEnd) ≠ LieModuleHom.id := by
  constructor
  · intro h
    have ht : (2 : ℝ) = 0 := scalar_action_injective (by simpa using h)
    norm_num at ht
  · intro h
    have ht : (2 : ℝ) = 1 := scalar_action_injective (by simpa using h)
    norm_num at ht

theorem two_scalar_not_idempotent :
    ¬ ∀ x : Algebra, ((2 : ℝ) • LieModuleHom.id : AdjointEnd)
      (((2 : ℝ) • LieModuleHom.id : AdjointEnd) x) =
        ((2 : ℝ) • LieModuleHom.id : AdjointEnd) x := by
  intro h
  rcases idempotent_dichotomy _ h with h | h
  · exact two_scalar_control.1 h
  · exact two_scalar_control.2 h

example : ∃! t : ℝ, ((2 : ℝ) • LieModuleHom.id : AdjointEnd) = t • LieModuleHom.id :=
  unique_scalar _
assert_pure_kernel root_generator_mem
assert_pure_kernel map_root_generator_mem
assert_pure_kernel scalar_on_root
assert_pure_kernel exists_scalar
assert_pure_kernel scalar_action_injective
assert_pure_kernel unique_scalar
assert_pure_kernel idempotent_dichotomy
assert_pure_kernel two_scalar_control
assert_pure_kernel two_scalar_not_idempotent
end PhysProof.E8GeckScalarCentroid
