import PhysProof.Analysis.UnboundedOperator.DiagonalSpectrumOnHilbertBasis
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Util.AssertNoSorry

/-! Proves mulLp_adjoint — the adjoint of a bounded multiplication operator multiplies by the conjugate symbol. -/

open scoped ComplexConjugate

namespace PhysProof

namespace UnboundedOperator

variable {ι : Type*} [Nonempty ι]

local notation "ℂℓ²" => lp (fun _ : ι => ℂ) 2

theorem mulLp_adjoint (c : ι → ℂ) (M : ℝ) (hM : ∀ i, ‖c i‖ ≤ M) :
    (mulLp (E := fun _ : ι => ℂ) c M hM).adjoint
      = mulLp (E := fun _ : ι => ℂ) (fun i => star (c i)) M
          (fun i => by rw [norm_star]; exact hM i) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr (fun i => ?_)
  simp only [mulLp_apply, inner_smul_left, inner_smul_right, starRingEnd_apply, star_star]

theorem mulLp_isSelfAdjoint (c : ι → ℂ) (M : ℝ) (hM : ∀ i, ‖c i‖ ≤ M)
    (hreal : ∀ i, star (c i) = c i) : IsSelfAdjoint (mulLp (E := fun _ : ι => ℂ) c M hM) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', mulLp_adjoint]
  apply ContinuousLinearMap.ext; intro x
  apply lp.ext; funext i
  simp only [mulLp_apply, hreal i]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [Nonempty ι] in
theorem repr_toContinuousLinearMap_adjoint (b : HilbertBasis ι ℂ H) :
    (b.repr.toContinuousLinearEquiv : H →L[ℂ] ℂℓ²).adjoint
      = (b.repr.toContinuousLinearEquiv.symm : ℂℓ² →L[ℂ] H) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv]
  rw [← b.repr.inner_map_map (b.repr.symm x) y, LinearIsometryEquiv.apply_symm_apply]

theorem diagOnBasis_isSelfAdjoint (b : HilbertBasis ι ℂ H) (c : ι → ℂ) (M : ℝ)
    (hM : ∀ i, ‖c i‖ ≤ M) (hreal : ∀ i, star (c i) = c i) :
    IsSelfAdjoint (diagOnBasis b c M hM) := by
  have hconj : diagOnBasis b c M hM
      = (b.repr.toContinuousLinearEquiv : H →L[ℂ] ℂℓ²).adjoint
          ∘L (mulLp (E := fun _ : ι => ℂ) c M hM)
          ∘L (b.repr.toContinuousLinearEquiv : H →L[ℂ] ℂℓ²) := by
    rw [repr_toContinuousLinearMap_adjoint]
    apply ContinuousLinearMap.ext; intro x
    rw [diagOnBasis_apply]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv]
  rw [hconj]
  exact (mulLp_isSelfAdjoint c M hM hreal).adjoint_conj _

omit [CompleteSpace H] in
theorem diagOnBasis_spectrum_real (b : HilbertBasis ι ℂ H) (c : ι → ℂ) (M : ℝ)
    (hM : ∀ i, ‖c i‖ ≤ M) (hreal : ∀ i, star (c i) = c i) :
    spectrum ℂ (diagOnBasis b c M hM) ⊆ {z : ℂ | z.im = 0} := by
  rw [diagOnBasis_spectrum]
  refine closure_minimal ?_ (isClosed_eq Complex.continuous_im continuous_const)
  rintro _ ⟨i, rfl⟩
  exact Complex.conj_eq_iff_im.mp (hreal i)

end UnboundedOperator

end PhysProof

namespace PhysProof
assert_no_sorry UnboundedOperator.mulLp_adjoint
assert_no_sorry UnboundedOperator.mulLp_isSelfAdjoint
assert_no_sorry UnboundedOperator.repr_toContinuousLinearMap_adjoint
assert_no_sorry UnboundedOperator.diagOnBasis_isSelfAdjoint
assert_no_sorry UnboundedOperator.diagOnBasis_spectrum_real
end PhysProof
