import PhysProof.Analysis.UnboundedOperator.StonesTheorem
import PhysProof.Util.AssertPureKernel

/-! Wheeler-DeWitt Constraint and Stone's Theorem — A state solves the constraint of a self-adjoint operator exactly when the evolution that the operator generates leaves the vector unchanged, not only up to a phase. -/

namespace PhysProof.WheelerDeWitt

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def SolvesConstraint (A : UnboundedOperator H) (ψ : H) : Prop :=
  ∃ h : ψ ∈ A.domain, A.toFun ⟨ψ, h⟩ = 0

def IsInvariantVector (G : StronglyContUnitaryGroup H) (ψ : H) : Prop :=
  ∀ t : ℝ, (G.U t).toClm ψ = ψ

theorem solvesConstraint_generator_iff_isInvariantVector (G : StronglyContUnitaryGroup H) (ψ : H) :
    SolvesConstraint G.generator ψ ↔ IsInvariantVector G ψ := by
  constructor
  · rintro ⟨hmem, hzero⟩ t
    have hderiv : ∀ s : ℝ, HasDerivAt (fun r : ℝ => (G.U r).toClm ψ) 0 s := by
      intro s
      have h := G.hasDerivAt_apply ⟨ψ, hmem⟩ s
      rw [hzero, map_zero, smul_zero] at h
      exact h
    have hconst := is_const_of_deriv_eq_zero
      (fun s => (hderiv s).differentiableAt) (fun s => (hderiv s).deriv) t 0
    simpa [G.map_zero, UnitaryOp.one] using hconst
  · intro hstat
    have hlim : Filter.Tendsto
        (fun (t : ℝ) => ((t : ℂ) * Complex.I)⁻¹ • ((G.U t).toClm ψ - ψ))
        (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds (0 : H)) := by
      have hzero : (fun (t : ℝ) => ((t : ℂ) * Complex.I)⁻¹ • ((G.U t).toClm ψ - ψ)) =
          fun _ => (0 : H) := by
        funext t
        rw [hstat t, sub_self, smul_zero]
      rw [hzero]
      exact tendsto_const_nhds
    have hmem : ψ ∈ G.generator.domain := ⟨0, hlim⟩
    exact ⟨hmem, tendsto_nhds_unique hmem.choose_spec hlim⟩

theorem exists_evolution_solvesConstraint_iff_isInvariantVector (A : UnboundedOperator H)
    (hA : A.IsSelfAdjoint) :
    ∃ G : StronglyContUnitaryGroup H, G.generator = A ∧
      ∀ ψ : H, SolvesConstraint A ψ ↔ IsInvariantVector G ψ := by
  obtain ⟨Φ, _, hgen, _⟩ := stones_theorem_unconditional (H := H)
  let G := Φ ⟨A, hA⟩
  have hG : G.generator = A := hgen ⟨A, hA⟩
  refine ⟨G, hG, fun ψ => ?_⟩
  have hiff := solvesConstraint_generator_iff_isInvariantVector G ψ
  rwa [hG] at hiff

theorem exists_not_isInvariantVector :
    ∃ (G : StronglyContUnitaryGroup ℂ) (ψ : ℂ), ¬ IsInvariantVector G ψ := by
  refine ⟨StronglyContUnitaryGroup.phaseGroup, 1, fun h => ?_⟩
  have hpi := h Real.pi
  norm_num [StronglyContUnitaryGroup.phaseGroup, StronglyContUnitaryGroup.phaseUnitary,
    Complex.exp_pi_mul_I] at hpi

end PhysProof.WheelerDeWitt

assert_pure_kernel PhysProof.WheelerDeWitt.solvesConstraint_generator_iff_isInvariantVector
assert_pure_kernel PhysProof.WheelerDeWitt.exists_evolution_solvesConstraint_iff_isInvariantVector
assert_pure_kernel PhysProof.WheelerDeWitt.exists_not_isInvariantVector
