import PhysProof.Linter
import PhysProof.Physics.QFT.Axioms.MinkowskiCausalRigidity
import Mathlib.Topology.Bases
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Dense Limit Fails in the Minkowski Plane — With one space dimension, two dense embeddings with the same causal order need not be related by any affine map, so the order alone does not fix the geometry up to scale. -/

namespace PhysProof

namespace LCQFT

theorem continuous_lightConeEquiv (e : ℝ ≃o ℝ) : Continuous (lightConeEquiv e) := by
  have he : Continuous e := e.continuous
  change Continuous fun x : ℝ × ℝ =>
    ((e (x.1 + x.2) + (x.1 - x.2)) / 2, (e (x.1 + x.2) - (x.1 - x.2)) / 2)
  fun_prop

theorem lightConeEquiv_sinh_not_affine (F : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (a : ℝ × ℝ) :
    ¬ ∀ x, lightConeEquiv Real.sinhOrderIso x = F x + a := by
  intro h
  have h0 := congrArg Prod.fst (h 0)
  have h1 := congrArg Prod.fst (h (1, 0))
  have h2 := congrArg Prod.fst (h ((2 : ℝ) • (1, 0)))
  rw [F.map_smul] at h2
  simp [lightConeEquiv] at h0 h1 h2
  have h3 := Real.sinh_two_mul 1
  rw [mul_one] at h3
  have h4 : 0 < Real.sinh 1 := Real.sinh_pos_iff.2 one_pos
  have h5 : 1 < Real.cosh 1 := Real.one_lt_cosh.2 one_ne_zero
  nlinarith

theorem hauptvermutung_dense_limit_fails_minkowski_plane : ∃ x y : ℕ → ℝ × ℝ,
    DenseRange x ∧ DenseRange y ∧
      (∀ i j, PlanePrecedes (x i) (x j) ↔ PlanePrecedes (y i) (y j)) ∧
      ¬ ∃ (F : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (a : ℝ × ℝ), ∀ i, y i = F (x i) + a := by
  let f := lightConeEquiv Real.sinhOrderIso
  have hf : Continuous f := continuous_lightConeEquiv _
  have hx := TopologicalSpace.denseRange_denseSeq (ℝ × ℝ)
  refine ⟨TopologicalSpace.denseSeq (ℝ × ℝ), fun i => f (TopologicalSpace.denseSeq (ℝ × ℝ) i),
    hx, f.surjective.denseRange.comp hx hf, fun i j => (lightConeEquiv_precedes _ _ _).symm, ?_⟩
  rintro ⟨F, a, h⟩
  have hF : Continuous fun v => F v + a :=
    (LinearMap.continuous_of_finiteDimensional F).add continuous_const
  exact lightConeEquiv_sinh_not_affine F a (congrFun (hx.equalizer hf hF (funext h)))

end LCQFT

end PhysProof

assert_no_sorry PhysProof.LCQFT.hauptvermutung_dense_limit_fails_minkowski_plane
assert_pure_kernel PhysProof.LCQFT.hauptvermutung_dense_limit_fails_minkowski_plane
