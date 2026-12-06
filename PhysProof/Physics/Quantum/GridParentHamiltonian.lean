import PhysProof.Physics.Quantum.GridProductGround

/-! An explicit parent Hamiltonian for every normalized grid vector — The actual matrix `I - |Ω⟩⟨Ω|` has `Ω` as its unique zero-energy ground state. -/

noncomputable section
open scoped ComplexOrder
namespace PhysProof.GridQuantumState

variable {L q : ℕ}

def parentHamiltonian (Ω : State L q) : Operator L q :=
  1 - Matrix.vecMulVec (Ω : Configuration L q → ℂ) (star (Ω : Configuration L q → ℂ))

theorem asMap_parentHamiltonian_apply (Ω ψ : State L q) :
    asMap (parentHamiltonian Ω) ψ = ψ - (inner ℂ Ω ψ) • Ω := by
  classical
  ext x
  exact congrFun (Matrix.ofLp_toEuclideanCLM (parentHamiltonian Ω) ψ) x |>.trans (by
    simp [parentHamiltonian, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec,
      EuclideanSpace.inner_eq_star_dotProduct, mul_comm, dotProduct_comm])

theorem asMap_parentHamiltonian (Ω : State L q) :
    asMap (parentHamiltonian Ω) = 1 - InnerProductSpace.rankOne ℂ Ω Ω := by
  apply ContinuousLinearMap.ext
  intro ψ
  exact asMap_parentHamiltonian_apply Ω ψ

theorem parentHamiltonian_isHermitian (Ω : State L q) :
    (parentHamiltonian Ω).IsHermitian :=
  Matrix.isHermitian_one.sub (Matrix.posSemidef_vecMulVec_self_star _).isHermitian

theorem parentHamiltonian_expectation (Ω ψ : State L q) :
    (inner ℂ ψ (asMap (parentHamiltonian Ω) ψ)).re =
      ‖ψ‖ ^ 2 - ‖inner ℂ Ω ψ‖ ^ 2 := by
  have hself : (inner ℂ ψ ψ).re = ‖ψ‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) ψ
  have hconj : inner ℂ ψ Ω = star (inner ℂ Ω ψ) := (inner_conj_symm ψ Ω).symm
  rw [asMap_parentHamiltonian_apply, inner_sub_right, inner_smul_right, hconj,
    Complex.star_def, Complex.mul_conj]
  simp only [Complex.sub_re, hself, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

theorem parentHamiltonian_ground (Ω : State L q) (hΩ : ‖Ω‖ = 1) :
    asMap (parentHamiltonian Ω) Ω = 0 := by
  rw [asMap_parentHamiltonian_apply, inner_self_eq_norm_sq_to_K, hΩ]
  simp

theorem parentHamiltonian_kernel (Ω ψ : State L q)
    (hψ : asMap (parentHamiltonian Ω) ψ = 0) :
    ψ = (inner ℂ Ω ψ) • Ω := by
  rw [asMap_parentHamiltonian_apply] at hψ
  exact sub_eq_zero.mp hψ

theorem parentHamiltonian_uniqueGround (Ω : State L q) (hΩ : ‖Ω‖ = 1) :
    UniqueGround (parentHamiltonian Ω) Ω 0 := by
  refine ⟨hΩ, by simpa using parentHamiltonian_ground Ω hΩ, ?_, ?_⟩
  · intro ψ
    rw [parentHamiltonian_expectation]
    have hcs := norm_inner_le_norm (𝕜 := ℂ) Ω ψ
    rw [hΩ, one_mul] at hcs
    have hn := norm_nonneg (inner ℂ Ω ψ)
    have hp := norm_nonneg ψ
    nlinarith
  · intro ψ hnorm hψ
    have hk := parentHamiltonian_kernel Ω ψ (by simpa using hψ)
    have hc : ‖inner ℂ Ω ψ‖ = 1 := by
      calc
        _ = ‖(inner ℂ Ω ψ) • Ω‖ := by simp [norm_smul, hΩ]
        _ = 1 := by rw [← hk, hnorm]
    obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff _).mp hc
    exact ⟨θ, by simpa only [phase, hθ] using hk⟩

theorem parentHamiltonian_gap (Ω : State L q) :
    FullSystemGap (parentHamiltonian Ω) Ω 0 1 := by
  intro ψ
  rw [parentHamiltonian_expectation]
  simp

theorem parentHamiltonian_opNorm_le (Ω : State L q) (hΩ : ‖Ω‖ = 1) :
    opNorm (parentHamiltonian Ω) ≤ 1 := by
  rw [opNorm, asMap_parentHamiltonian]
  exact IsStarProjection.norm_le _ (InnerProductSpace.isStarProjection_rankOne_self hΩ).one_sub

theorem parentHamiltonian_apply_of_orthogonal (Ω ψ : State L q)
    (horth : inner ℂ Ω ψ = 0) : asMap (parentHamiltonian Ω) ψ = ψ := by
  simp [asMap_parentHamiltonian_apply, horth]

example : let Ω : State 1 2 := productGround (fun _ => 0)
    let ψ : State 1 2 := productGround (fun _ => 1)
    ‖Ω‖ = 1 ∧ ‖ψ‖ = 1 ∧ inner ℂ Ω ψ = 0 ∧
      asMap (parentHamiltonian Ω) ψ = ψ := by
  dsimp only
  have h01 : (fun _ : Vertex 1 => (0 : Fin 2)) ≠ (fun _ => 1) := by
    intro h
    have := congrFun h (0, 0)
    norm_num at this
  have horth : inner ℂ (productGround (fun _ : Vertex 1 => (0 : Fin 2)))
      (productGround (fun _ => 1)) = 0 := by
    simp [productGround, EuclideanSpace.inner_single_left, h01]
  exact ⟨productGround_norm _, productGround_norm _, horth,
    parentHamiltonian_apply_of_orthogonal _ _ horth⟩

example : ¬ FullSystemGap
    (parentHamiltonian (productGround (fun _ : Vertex 1 => (0 : Fin 2))))
    (productGround (fun _ => 0)) 0 2 := by
  intro hgap
  have h01 : (fun _ : Vertex 1 => (0 : Fin 2)) ≠ (fun _ => 1) := by
    intro h
    have := congrFun h (0, 0)
    norm_num at this
  have horth : inner ℂ (productGround (fun _ : Vertex 1 => (0 : Fin 2)))
      (productGround (fun _ => 1)) = 0 := by
    simp [productGround, EuclideanSpace.inner_single_left, h01]
  have h := hgap (productGround (fun _ => 1))
  rw [parentHamiltonian_expectation, productGround_norm, horth] at h
  norm_num at h

example : let Ω : State 1 1 := productGround (fun _ => 0)
    parentHamiltonian Ω = 0 ∧ UniqueGround (parentHamiltonian Ω) Ω 0 ∧
      FullSystemGap (parentHamiltonian Ω) Ω 0 1 := by
  dsimp only
  refine ⟨?_, parentHamiltonian_uniqueGround _ (productGround_norm _), parentHamiltonian_gap _⟩
  ext x y
  have hx : x = (fun _ => (0 : Fin 1)) := Subsingleton.elim _ _
  have hy : y = (fun _ => (0 : Fin 1)) := Subsingleton.elim _ _
  subst x
  subst y
  simp [parentHamiltonian, productGround, Matrix.vecMulVec]

assert_pure_kernel parentHamiltonian
assert_pure_kernel asMap_parentHamiltonian_apply
assert_pure_kernel asMap_parentHamiltonian
assert_pure_kernel parentHamiltonian_isHermitian
assert_pure_kernel parentHamiltonian_expectation
assert_pure_kernel parentHamiltonian_ground
assert_pure_kernel parentHamiltonian_kernel
assert_pure_kernel parentHamiltonian_uniqueGround
assert_pure_kernel parentHamiltonian_gap
assert_pure_kernel parentHamiltonian_opNorm_le
assert_pure_kernel parentHamiltonian_apply_of_orthogonal

end PhysProof.GridQuantumState
