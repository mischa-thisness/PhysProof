import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Util.AssertNoSorry

/-! Bounded multiplication on Hilbert sums (BoundedMultiplication) — Defines mulLp — sector-wise multiplication of an lp E 2 vector by a scalar sequence bounded by M. -/

open scoped ENNReal

namespace PhysProof

namespace UnboundedOperator

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℂ (E i)] [Nonempty ι]

lemma mulLp_memℓp (c : ι → ℂ) (M : ℝ) (hM : ∀ i, ‖c i‖ ≤ M) (x : lp E 2) :
    Memℓp (fun i => c i • (x : ∀ i, E i) i) 2 := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM (Classical.arbitrary ι))
  refine Memℓp.mono' (g := fun i => (M : ℂ) • (x : ∀ i, E i) i) ?_ ?_
  · have h : (fun i => (M : ℂ) • (x : ∀ i, E i) i) = (M : ℂ) • (x : ∀ i, E i) := rfl
    rw [h]; exact (lp.memℓp x).const_smul (M : ℂ)
  · intro i
    rw [norm_smul, norm_smul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM0]
    exact hM i

noncomputable def mulLp (c : ι → ℂ) (M : ℝ) (hM : ∀ i, ‖c i‖ ≤ M) : lp E 2 →L[ℂ] lp E 2 :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun i => c i • (x : ∀ i, E i) i, mulLp_memℓp c M hM x⟩
      map_add' := fun x y => by
        apply lp.ext; funext i
        change c i • (x i + y i) = c i • x i + c i • y i
        exact smul_add (c i) (x i) (y i)
      map_smul' := fun a x => by
        apply lp.ext; funext i
        simp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]
        exact smul_comm (c i) a ((x : ∀ i, E i) i) }
    M (by
      have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM (Classical.arbitrary ι))
      intro x
      calc ‖(⟨fun i => c i • (x : ∀ i, E i) i, mulLp_memℓp c M hM x⟩ : lp E 2)‖
          ≤ ‖(M : ℂ) • x‖ := by
            apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
            intro i
            rw [lp.coeFn_smul, Pi.smul_apply]
            change ‖c i • (x : ∀ i, E i) i‖ ≤ ‖(M : ℂ) • (x : ∀ i, E i) i‖
            rw [norm_smul, norm_smul]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM0]
            exact hM i
        _ = M * ‖x‖ := by
            rw [lp.norm_const_smul (by norm_num : (2 : ℝ≥0∞) ≠ 0), Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg hM0])

@[simp] lemma mulLp_apply (c : ι → ℂ) (M : ℝ) (hM : ∀ i, ‖c i‖ ≤ M) (x : lp E 2) (i : ι) :
    ((mulLp c M hM x) : ∀ i, E i) i = c i • (x : ∀ i, E i) i := rfl

lemma mulLp_norm_le (c : ι → ℂ) (M : ℝ) (hM : ∀ i, ‖c i‖ ≤ M) :
    ‖mulLp (E := E) c M hM‖ ≤ M := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM (Classical.arbitrary ι))
  exact LinearMap.mkContinuous_norm_le _ hM0 _

end UnboundedOperator

end PhysProof

namespace PhysProof
assert_no_sorry UnboundedOperator.mulLp_memℓp
assert_no_sorry UnboundedOperator.mulLp
assert_no_sorry UnboundedOperator.mulLp_norm_le
end PhysProof
