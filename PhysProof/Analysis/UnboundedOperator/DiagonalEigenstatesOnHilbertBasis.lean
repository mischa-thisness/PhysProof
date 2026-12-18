import PhysProof.Analysis.UnboundedOperator.DiagonalSpectrumOnHilbertBasis
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Util.AssertNoSorry

/-! Diagonal Eigenstates On Hilbert Basis — Proves the basis vectors are the eigenstates of the diagonal operator (diagOnBasis_apply_basis: diagOnBasis b c (b i) = c i • b i) and characterizes the point spectrum exactly. -/

namespace PhysProof

namespace UnboundedOperator

variable {ι : Type*} [Nonempty ι]

local notation "ℂℓ²" => lp (fun _ : ι => ℂ) 2

open scoped Classical in
theorem mulLp_hasEigenvalue (c : ι → ℂ) (M : ℝ) (hM : ∀ i, ‖c i‖ ≤ M) (i : ι) :
    Module.End.HasEigenvalue
      ((mulLp (E := fun _ : ι => ℂ) c M hM : ℂℓ² →L[ℂ] ℂℓ²) : Module.End ℂ ℂℓ²) (c i) :=
  Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr (mulLp_single c M hM i), single_one_ne_zero' i⟩

theorem mulLp_hasEigenvalue_iff (c : ι → ℂ) (M : ℝ) (hM : ∀ i, ‖c i‖ ≤ M) (z : ℂ) :
    Module.End.HasEigenvalue
        ((mulLp (E := fun _ : ι => ℂ) c M hM : ℂℓ² →L[ℂ] ℂℓ²) : Module.End ℂ ℂℓ²) z
      ↔ z ∈ Set.range c := by
  classical
  constructor
  · intro hz
    obtain ⟨x, hx_eig, hx_ne⟩ := hz.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff, ContinuousLinearMap.coe_coe] at hx_eig
    have hcoord : ∀ i, (c i - z) * (x : ∀ _ : ι, ℂ) i = 0 := by
      intro i
      have h : (c i) * (x : ∀ _ : ι, ℂ) i = z * (x : ∀ _ : ι, ℂ) i := by
        have e := congrArg (fun w : ℂℓ² => (w : ∀ _ : ι, ℂ) i) hx_eig
        simpa only [mulLp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] using e
      rw [sub_mul, h, sub_self]
    obtain ⟨i, hi⟩ : ∃ i, (x : ∀ _ : ι, ℂ) i ≠ 0 := by
      by_contra hcon
      simp only [not_exists, ne_eq, not_not] at hcon
      apply hx_ne
      apply lp.eq_zero_iff_coeFn_eq_zero.mpr
      funext i
      simpa using hcon i
    refine ⟨i, ?_⟩
    rcases mul_eq_zero.mp (hcoord i) with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hi
  · rintro ⟨i, rfl⟩
    exact mulLp_hasEigenvalue c M hM i

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open scoped Classical in
theorem diagOnBasis_apply_basis (b : HilbertBasis ι ℂ H) (c : ι → ℂ) (M : ℝ)
    (hM : ∀ i, ‖c i‖ ≤ M) (i : ι) :
    diagOnBasis b c M hM (b i) = c i • b i := by
  rw [diagOnBasis_apply, b.repr_self, mulLp_single, map_smul, ← b.repr_self,
    LinearIsometryEquiv.symm_apply_apply]

theorem diagOnBasis_hasEigenvalue (b : HilbertBasis ι ℂ H) (c : ι → ℂ) (M : ℝ)
    (hM : ∀ i, ‖c i‖ ≤ M) (i : ι) :
    Module.End.HasEigenvalue ((diagOnBasis b c M hM : H →L[ℂ] H) : Module.End ℂ H) (c i) :=
  Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr (diagOnBasis_apply_basis b c M hM i),
      b.orthonormal.ne_zero i⟩

end UnboundedOperator

end PhysProof

namespace PhysProof
assert_no_sorry UnboundedOperator.mulLp_hasEigenvalue
assert_no_sorry UnboundedOperator.mulLp_hasEigenvalue_iff
assert_no_sorry UnboundedOperator.diagOnBasis_apply_basis
assert_no_sorry UnboundedOperator.diagOnBasis_hasEigenvalue
end PhysProof
