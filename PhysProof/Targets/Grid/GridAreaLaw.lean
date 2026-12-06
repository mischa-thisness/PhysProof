import PhysProof.Physics.Quantum.GridState
import PhysProof.Targets.HolographicEntropyCone
import PhysProof.Util.AssertPureKernel

/-! The two-dimensional gapped area-law target — This is an explicitly open manuscript-level target from OpenAI family 265. -/

noncomputable section
namespace PhysProof.GridAreaLaw
open GridQuantumState

def grid (L : ℕ) : SimpleGraph (Vertex L) where
  Adj v w := ForwardAdjacent v w ∨ ForwardAdjacent w v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    intro v
    simp only [ForwardAdjacent]
    omega⟩

instance (L : ℕ) : DecidableRel (grid L).Adj := fun v w => by
  change Decidable (ForwardAdjacent v w ∨ ForwardAdjacent w v)
  unfold ForwardAdjacent
  infer_instance

def boundary {L : ℕ} (A : Finset (Vertex L)) : ℝ :=
  Targets.HolographicEntropyCone.cut (grid L) A

theorem corner_boundary : boundary ({(0, 0)} : Finset (Vertex 2)) = 2 := by
  norm_num [boundary, Targets.HolographicEntropyCone.cut, grid, ForwardAdjacent,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_cast

def UniformAreaLaw : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ J Δ : ℝ, 0 < J → 0 < Δ →
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 2 ≤ L →
      ∀ (hv : Vertex L → Operator L q) (he : Edge L → Operator L q)
        (Ω : State L q) (E₀ : ℝ),
        IsGridHamiltonian J hv he →
        UniqueGround (Hamiltonian hv he) Ω E₀ →
        FullSystemGap (Hamiltonian hv he) Ω E₀ Δ →
        ∀ A : Finset (Vertex L), vonNeumannEntropy Ω A ≤ C * boundary A

theorem uniform_area_law_unconditional : UniformAreaLaw := by
  sorry

example : boundary ({(0, 0)} : Finset (Vertex 2)) = 2 := corner_boundary
assert_pure_kernel corner_boundary
end PhysProof.GridAreaLaw
