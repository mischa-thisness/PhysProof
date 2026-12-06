import Mathlib.Analysis.InnerProductSpace.l2Space
import PhysProof.Analysis.UnboundedOperator.BoundedMultiplication
import Mathlib.Util.AssertNoSorry

/-! Abstract diagonal operator (DiagonalOnHilbertBasis) — Defines diagOnBasis b c M hM, the bounded operator on any Hilbert space with a HilbertBasis that multiplies the i-th basis. -/

open scoped ENNReal

namespace PhysProof

namespace UnboundedOperator

variable {ι : Type*} [Nonempty ι] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]

noncomputable def diagOnBasis (b : HilbertBasis ι ℂ H) (c : ι → ℂ) (M : ℝ)
    (hM : ∀ i, ‖c i‖ ≤ M) : H →L[ℂ] H :=
  b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((mulLp (E := fun _ : ι => ℂ) c M hM).comp
      b.repr.toContinuousLinearEquiv.toContinuousLinearMap)

lemma diagOnBasis_apply (b : HilbertBasis ι ℂ H) (c : ι → ℂ) (M : ℝ)
    (hM : ∀ i, ‖c i‖ ≤ M) (x : H) :
    diagOnBasis b c M hM x
      = b.repr.symm (mulLp (E := fun _ : ι => ℂ) c M hM (b.repr x)) := rfl

@[simp] lemma diagOnBasis_repr_apply (b : HilbertBasis ι ℂ H) (c : ι → ℂ) (M : ℝ)
    (hM : ∀ i, ‖c i‖ ≤ M) (x : H) (i : ι) :
    (b.repr (diagOnBasis b c M hM x) : ∀ _ : ι, ℂ) i = c i * (b.repr x : ∀ _ : ι, ℂ) i := by
  rw [diagOnBasis_apply, LinearIsometryEquiv.apply_symm_apply, mulLp_apply, smul_eq_mul]

lemma diagOnBasis_norm_le (b : HilbertBasis ι ℂ H) (c : ι → ℂ) (M : ℝ)
    (hM : ∀ i, ‖c i‖ ≤ M) : ‖diagOnBasis b c M hM‖ ≤ M := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM (Classical.arbitrary ι))
  refine ContinuousLinearMap.opNorm_le_bound _ hM0 (fun x => ?_)
  rw [diagOnBasis_apply, LinearIsometryEquiv.norm_map]
  calc ‖mulLp (E := fun _ : ι => ℂ) c M hM (b.repr x)‖
      ≤ ‖mulLp (E := fun _ : ι => ℂ) c M hM‖ * ‖b.repr x‖ :=
        (mulLp (E := fun _ : ι => ℂ) c M hM).le_opNorm _
    _ ≤ M * ‖b.repr x‖ :=
        mul_le_mul_of_nonneg_right (mulLp_norm_le c M hM) (norm_nonneg _)
    _ = M * ‖x‖ := by rw [LinearIsometryEquiv.norm_map]

lemma diagOnBasis_repr_apply_zero (b : HilbertBasis ι ℂ H) (x : H) (i : ι) :
    (b.repr (diagOnBasis b (fun _ => 0) 0 (fun _ => by simp) x) : ∀ _ : ι, ℂ) i = 0 := by
  rw [diagOnBasis_repr_apply]; ring

example (b : HilbertBasis ι ℂ H) :
    ‖diagOnBasis b (fun _ => (1 : ℂ)) 1 (fun _ => by norm_num)‖ ≤ 1 :=
  diagOnBasis_norm_le b _ 1 _

end UnboundedOperator

end PhysProof

namespace PhysProof
assert_no_sorry UnboundedOperator.diagOnBasis
assert_no_sorry UnboundedOperator.diagOnBasis_apply
assert_no_sorry UnboundedOperator.diagOnBasis_repr_apply
assert_no_sorry UnboundedOperator.diagOnBasis_norm_le
assert_no_sorry UnboundedOperator.diagOnBasis_repr_apply_zero
end PhysProof
