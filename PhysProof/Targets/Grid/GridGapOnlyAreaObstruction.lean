import PhysProof.Physics.Quantum.GridParentHamiltonian
import PhysProof.Targets.Grid.GridQuditAreaObstruction

/-! A unit gap and bounded global norm alone do not give an area law — At every fixed local dimension at least two, actual normalized grid states with growing cut entropy admit. -/

noncomputable section
namespace PhysProof.GridAreaLaw
open GridQuantumState

theorem exists_unitGap_entropy_mutualInfo_gt_linear_boundaries
    (q : ℕ) (hq : 2 ≤ q) (C : ℝ) :
    ∃ L : ℕ, 2 ≤ L ∧ Even L ∧ ∃ A : Finset (Vertex L),
      ∃ Ω : State L q, ∃ H : Operator L q,
      ‖Ω‖ = 1 ∧ H.IsHermitian ∧ opNorm H ≤ 1 ∧
      UniqueGround H Ω 0 ∧ FullSystemGap H Ω 0 1 ∧
      C * boundary A < vonNeumannEntropy Ω A ∧
      C * (boundary A + boundary Aᶜ) < mutualInformation Ω A Aᶜ := by
  obtain ⟨L, hL, heven, A, Ω, hΩ, hS⟩ :=
    exists_even_grid_qudit_entropy_gt_linear_boundary q hq C
  refine ⟨L, hL, heven, A, Ω, parentHamiltonian Ω, hΩ,
    parentHamiltonian_isHermitian Ω, parentHamiltonian_opNorm_le Ω hΩ,
    parentHamiltonian_uniqueGround Ω hΩ, parentHamiltonian_gap Ω, hS, ?_⟩
  rw [mutualInformation_compl_right Ω hΩ, boundary_compl]
  linarith

theorem not_uniform_unitGap_linear_entropy_bound (q : ℕ) (hq : 2 ≤ q) :
    ¬ ∃ C : ℝ, ∀ L : ℕ, 2 ≤ L → ∀ H : Operator L q, ∀ Ω : State L q,
      H.IsHermitian → opNorm H ≤ 1 → UniqueGround H Ω 0 → FullSystemGap H Ω 0 1 →
      ∀ A : Finset (Vertex L), vonNeumannEntropy Ω A ≤ C * boundary A := by
  rintro ⟨C, hC⟩
  obtain ⟨L, hL, _, A, Ω, H, _, hH, hnorm, hground, hgap, hS, _⟩ :=
    exists_unitGap_entropy_mutualInfo_gt_linear_boundaries q hq C
  exact (not_le_of_gt hS) (hC L hL H Ω hH hnorm hground hgap A)

theorem not_uniform_unitGap_linear_mutualInfo_bound (q : ℕ) (hq : 2 ≤ q) :
    ¬ ∃ C : ℝ, ∀ L : ℕ, 2 ≤ L → ∀ H : Operator L q, ∀ Ω : State L q,
      H.IsHermitian → opNorm H ≤ 1 → UniqueGround H Ω 0 → FullSystemGap H Ω 0 1 →
      ∀ A B : Finset (Vertex L), Disjoint A B →
      mutualInformation Ω A B ≤ C * (boundary A + boundary B) := by
  rintro ⟨C, hC⟩
  obtain ⟨L, hL, _, A, Ω, H, _, hH, hnorm, hground, hgap, _, hI⟩ :=
    exists_unitGap_entropy_mutualInfo_gt_linear_boundaries q hq C
  exact (not_le_of_gt hI) (hC L hL H Ω hH hnorm hground hgap A Aᶜ disjoint_compl_right)

example : ∃ Ω : State 2 3, ∃ H : Operator 2 3,
    H.IsHermitian ∧ opNorm H ≤ 1 ∧ UniqueGround H Ω 0 ∧ FullSystemGap H Ω 0 1 ∧
    vonNeumannEntropy Ω (halfGrid 1) = 2 * Real.log 3 ∧
    0 < vonNeumannEntropy Ω (halfGrid 1) := by
  obtain ⟨Ω, hΩ, hS, _⟩ :=
    exists_halfGrid_qudit_entropy_mutualInfo_saturation 3 (by norm_num) 1 (by norm_num)
  have hS' : vonNeumannEntropy Ω (halfGrid 1) = 2 * Real.log 3 := by
    rw [hS, boundary_halfGrid 1 (by norm_num)]
    norm_num
    ring
  refine ⟨Ω, parentHamiltonian Ω, parentHamiltonian_isHermitian Ω,
    parentHamiltonian_opNorm_le Ω hΩ, parentHamiltonian_uniqueGround Ω hΩ,
    parentHamiltonian_gap Ω, hS', ?_⟩
  rw [hS']
  exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

example : ∃ C : ℝ, ∀ L : ℕ, 2 ≤ L → ∀ H : Operator L 1, ∀ Ω : State L 1,
    H.IsHermitian → opNorm H ≤ 1 → UniqueGround H Ω 0 → FullSystemGap H Ω 0 1 →
    ∀ A : Finset (Vertex L), vonNeumannEntropy Ω A ≤ C * boundary A := by
  refine ⟨0, ?_⟩
  intro L _ H Ω _ _ hground _ A
  simpa using vonNeumannEntropy_le_volume Ω hground.1 A

assert_pure_kernel exists_unitGap_entropy_mutualInfo_gt_linear_boundaries
assert_pure_kernel not_uniform_unitGap_linear_entropy_bound
assert_pure_kernel not_uniform_unitGap_linear_mutualInfo_bound
end PhysProof.GridAreaLaw
