import PhysProof.Analysis.UnboundedOperator.Spectrum
import PhysProof.Util.AssertPureKernel

/-! Self-adjointness from a surjective real shift — A symmetric densely defined operator whose shift by a real scalar is onto is self-adjoint. -/

noncomputable section
namespace PhysProof.UnboundedOperator
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem isSelfAdjoint_of_surjective_real_shift {S : UnboundedOperator H}
    (hsym : S.IsSymmetric) (r : ℝ)
    (hsurj : Function.Surjective (S.shiftByScalar (r : ℂ))) : S.IsSelfAdjoint := by
  refine isSelfAdjoint_of_isSymmetric_of_adjointDomain_le hsym ?_
  intro z hz
  obtain ⟨zstar, hzstar⟩ := hz
  obtain ⟨x₀, hx₀⟩ := hsurj (zstar - (r : ℂ) • z)
  have hsymshift (x y : S.domain) :
      ⟪S.shiftByScalar (r : ℂ) x, (y : H)⟫_ℂ =
        ⟪(x : H), S.shiftByScalar (r : ℂ) y⟫_ℂ := by
    change ⟪S.toFun x - (r : ℂ) • (x : H), (y : H)⟫_ℂ =
      ⟪(x : H), S.toFun y - (r : ℂ) • (y : H)⟫_ℂ
    rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, hsym x y]
  have hzshift (w : S.domain) :
      ⟪z, S.shiftByScalar (r : ℂ) w⟫_ℂ = ⟪zstar - (r : ℂ) • z, (w : H)⟫_ℂ := by
    change ⟪z, S.toFun w - (r : ℂ) • (w : H)⟫_ℂ = _
    rw [inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left,
      Complex.conj_ofReal, hzstar w]
  have horth (w : S.domain) : ⟪z - (x₀ : H), S.shiftByScalar (r : ℂ) w⟫_ℂ = 0 := by
    rw [inner_sub_left, hzshift, ← hsymshift, hx₀, sub_self]
  have hall (y : H) : ⟪z - (x₀ : H), y⟫_ℂ = 0 := by
    obtain ⟨w, rfl⟩ := hsurj y
    exact horth w
  have he : z = (x₀ : H) := sub_eq_zero.mp (inner_self_eq_zero.mp (hall _))
  rw [he]
  exact x₀.property

assert_pure_kernel isSelfAdjoint_of_surjective_real_shift
end PhysProof.UnboundedOperator
