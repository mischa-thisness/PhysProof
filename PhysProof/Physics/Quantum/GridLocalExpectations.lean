import PhysProof.Physics.Quantum.GridLocalAction

/-! Grid Local Expectations — The identity holds for arbitrary grid vectors and arbitrary complex local matrices. -/

noncomputable section
open scoped BigOperators ComplexOrder
namespace PhysProof.GridQuantumState
variable {L q : ℕ}

private theorem inner_eq_trace_coefficientMatrix (Ω Ψ : State L q)
    (A : Finset (Vertex L)) :
    inner ℂ Ω Ψ = Matrix.trace
      (coefficientMatrix Ψ A * (coefficientMatrix Ω A).conjTranspose) := by
  classical
  change (∑ x : Configuration L q, Ψ x * star (Ω x)) = _
  rw [← (configurationEquiv A).sum_comp
    (fun x : Configuration L q => Ψ x * star (Ω x))]
  simp only [Fintype.sum_prod_type, Matrix.trace]
  rfl

theorem inner_liftLocal_eq_trace_reducedDensity (Ω : State L q)
    (A : Finset (Vertex L))
    (a : Matrix (RegionConfiguration q A) (RegionConfiguration q A) ℂ) :
    inner ℂ Ω (asMap (liftLocal A a) Ω) = Matrix.trace (a * reducedDensity Ω A) := by
  rw [inner_eq_trace_coefficientMatrix Ω _ A, coefficientMatrix_liftLocal,
    reducedDensity, Matrix.mul_assoc]

example (A : Finset (Vertex L))
    (a : Matrix (RegionConfiguration q A) (RegionConfiguration q A) ℂ) :
    Matrix.trace (a * reducedDensity (0 : State L q) A) = 0 := by
  rw [← inner_liftLocal_eq_trace_reducedDensity]
  simp

example (Ω : State L q) (A : Finset (Vertex L)) :
    Matrix.trace (reducedDensity Ω A) = (‖Ω‖ : ℂ) ^ 2 := by
  have h := inner_liftLocal_eq_trace_reducedDensity Ω A 1
  simpa [asMap, inner_self_eq_norm_sq_to_K] using h.symm

example :
    let A : Finset (Vertex 2) := ∅
    let a : Matrix (RegionConfiguration 2 A) (RegionConfiguration 2 A) ℂ := Complex.I • 1
    let Ψ : State 2 2 := (2 : ℂ) • allZeroState
    ¬ a.IsHermitian ∧ ‖Ψ‖ = 2 ∧
      inner ℂ Ψ (asMap (liftLocal A a) Ψ) = 4 * Complex.I ∧
      Matrix.trace (a * reducedDensity Ψ A) = 4 * Complex.I := by
  dsimp only
  let A : Finset (Vertex 2) := ∅
  let a : Matrix (RegionConfiguration 2 A) (RegionConfiguration 2 A) ℂ := Complex.I • 1
  let Ψ : State 2 2 := (2 : ℂ) • allZeroState
  change ¬ a.IsHermitian ∧ ‖Ψ‖ = 2 ∧ _
  have hnot : ¬ a.IsHermitian := by
    intro h
    let c : RegionConfiguration 2 A := fun _ => 0
    have he := congrFun (congrFun h.eq c) c
    norm_num [a, Matrix.conjTranspose_apply] at he
    have hi := congrArg Complex.im he
    norm_num at hi
  have hn : ‖Ψ‖ = 2 := by simp [Ψ, norm_smul, allZeroState_norm]
  have happ : asMap (liftLocal A a) Ψ = Complex.I • Ψ := by
    simp [a, asMap]
  have he : inner ℂ Ψ (asMap (liftLocal A a) Ψ) = 4 * Complex.I := by
    rw [happ, inner_smul_right, inner_self_eq_norm_sq_to_K, hn]
    norm_num [mul_comm]
  exact ⟨hnot, hn, he, (inner_liftLocal_eq_trace_reducedDensity Ψ A a).symm.trans he⟩

assert_pure_kernel inner_liftLocal_eq_trace_reducedDensity
end PhysProof.GridQuantumState
