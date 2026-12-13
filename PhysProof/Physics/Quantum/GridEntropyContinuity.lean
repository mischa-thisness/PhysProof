import PhysProof.Physics.Quantum.GridEntropy

/-! Continuity of actual grid entropy on normalized vectors — The coefficient matrix is a finite collection of vector coordinates. -/

noncomputable section
open scoped BigOperators
namespace PhysProof.GridQuantumState

variable {L q : ℕ}

@[fun_prop] theorem continuous_coefficientMatrix (A : Finset (Vertex L)) :
    Continuous (fun Ω : State L q => coefficientMatrix Ω A) := by
  apply continuous_pi
  intro x
  apply continuous_pi
  intro z
  exact PiLp.continuous_apply 2 (fun _ : Configuration L q => ℂ) (joinConfigurations A x z)

@[fun_prop] theorem continuous_reducedDensity (A : Finset (Vertex L)) :
    Continuous (fun Ω : State L q => reducedDensity Ω A) := by
  unfold reducedDensity
  fun_prop

@[fun_prop] theorem continuous_reducedMState (A : Finset (Vertex L)) :
    Continuous (fun Ω : {Ω : State L q // ‖Ω‖ = 1} =>
      reducedMState Ω.val Ω.property A) := by
  apply continuous_induced_rng.mpr
  exact HermitianMat.continuous_of_continuous_mat
    ((continuous_reducedDensity A).comp continuous_subtype_val)

theorem continuous_vonNeumannEntropy_unit (A : Finset (Vertex L)) :
    Continuous (fun Ω : {Ω : State L q // ‖Ω‖ = 1} => vonNeumannEntropy Ω.val A) := by
  have h := Sᵥₙ_continuous.comp (continuous_reducedMState (q := q) A)
  apply h.congr
  intro Ω
  exact (vonNeumannEntropy_eq_library Ω.val Ω.property A).symm

theorem exists_norm_separation_of_entropy_gap (A : Finset (Vertex L))
    (Ω : State L q) (hΩ : ‖Ω‖ = 1) (C : ℝ)
    (hgap : C < vonNeumannEntropy Ω A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Ψ : State L q, ‖Ψ‖ = 1 →
      vonNeumannEntropy Ψ A ≤ C → ε ≤ ‖Ψ - Ω‖ := by
  let ω : {Ω : State L q // ‖Ω‖ = 1} := ⟨Ω, hΩ⟩
  obtain ⟨ε, hε, hnear⟩ := Metric.continuousAt_iff.mp
    ((continuous_vonNeumannEntropy_unit A).continuousAt (x := ω))
    (vonNeumannEntropy Ω A - C) (sub_pos.mpr hgap)
  refine ⟨ε, hε, ?_⟩
  intro Ψ hΨ hS
  by_contra hdist
  have hclose : dist (⟨Ψ, hΨ⟩ : {Ω : State L q // ‖Ω‖ = 1}) ω < ε := by
    simpa only [Subtype.dist_eq, dist_eq_norm] using lt_of_not_ge hdist
  have he := hnear hclose
  change dist (vonNeumannEntropy Ψ A) (vonNeumannEntropy Ω A) <
    vonNeumannEntropy Ω A - C at he
  rw [Real.dist_eq] at he
  have habs : vonNeumannEntropy Ω A - vonNeumannEntropy Ψ A ≤
      |vonNeumannEntropy Ψ A - vonNeumannEntropy Ω A| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  linarith

example (A : Finset (Vertex 2)) :
    Continuous (fun Ω : {Ω : State 2 3 // ‖Ω‖ = 1} => vonNeumannEntropy Ω.val A) :=
  continuous_vonNeumannEntropy_unit A

example (A : Finset (Vertex L)) (Ω : State L q) (hΩ : ‖Ω‖ = 1) :
    ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ Ψ : State L q, ‖Ψ‖ = 1 →
      vonNeumannEntropy Ψ A ≤ vonNeumannEntropy Ω A → ε ≤ ‖Ψ - Ω‖ := by
  rintro ⟨ε, hε, hsep⟩
  have h := hsep Ω hΩ le_rfl
  simp only [sub_self, norm_zero] at h
  exact (not_le_of_gt hε) h

assert_pure_kernel continuous_coefficientMatrix
assert_pure_kernel continuous_reducedDensity
assert_pure_kernel continuous_reducedMState
assert_pure_kernel continuous_vonNeumannEntropy_unit
assert_pure_kernel exists_norm_separation_of_entropy_gap

end PhysProof.GridQuantumState
