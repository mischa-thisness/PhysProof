import PhysProof.Physics.Quantum.GridEntropyContinuity
import PhysProof.Targets.Grid.GridQuditCircuitDepth

/-! A qualitative norm gap for bounded-depth preparation — Establishes that for each local dimension `q ≥ 2` and depth bound `D`, a normalized state on the grid of side `4D + 2` stays at a positive. -/

noncomputable section
namespace PhysProof.GridAreaLaw
open GridQuantumState

theorem exists_qudit_state_norm_separated_from_bounded_depth
    (q : ℕ) (hq : 2 ≤ q) (D : ℕ) :
    ∃ Ω : State (2 * (2 * D + 1)) q, ‖Ω‖ = 1 ∧
      vonNeumannEntropy Ω (halfGrid (2 * D + 1)) =
        (2 * (2 * D + 1) ^ 2 : ℕ) * Real.log q ∧
      ∃ ε : ℝ, 0 < ε ∧
        ∀ (layers : List (EdgeLayer (2 * (2 * D + 1)) q))
          (ψ : Ket (RegionConfiguration q (halfGrid (2 * D + 1))))
          (ξ : Ket (RegionConfiguration q (halfGrid (2 * D + 1))ᶜ)),
          layers.length ≤ D → ε ≤
            ‖runEdgeLayers layers (regionProductState (halfGrid (2 * D + 1)) ψ ξ) - Ω‖ := by
  let n := 2 * D + 1
  have hn : 0 < n := by dsimp [n]; omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : 0 < Real.log q := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
  obtain ⟨Ω, hΩ, hS, _⟩ :=
    exists_halfGrid_qudit_state_requiring_linear_depth q n hq hn
  let C : ℝ := (2 * D * Real.log q) * boundary (halfGrid n)
  have hdiff : vonNeumannEntropy Ω (halfGrid n) - C = 2 * (n : ℝ) * Real.log q := by
    rw [hS]
    dsimp [C]
    rw [boundary_halfGrid n hn]
    dsimp [n]
    push_cast
    ring
  have hgap : C < vonNeumannEntropy Ω (halfGrid n) := by
    have hp : 0 < 2 * (n : ℝ) * Real.log q := by positivity
    linarith
  obtain ⟨ε, hε, hsep⟩ := exists_norm_separation_of_entropy_gap (halfGrid n) Ω hΩ C hgap
  refine ⟨Ω, hΩ, hS, ε, hε, ?_⟩
  intro layers ψ ξ hD
  apply hsep
  · exact (runLocalGates_norm _ _).trans (regionProductState_norm _ _ _)
  · have he := entropy_edge_layers_regionProduct_le layers (halfGrid n) ψ ξ
    have hDR : (layers.length : ℝ) ≤ D := by exact_mod_cast hD
    have hb : 0 ≤ boundary (halfGrid n) := by rw [boundary_halfGrid n hn]; positivity
    apply he.trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by nlinarith : (2 : ℝ) * layers.length ≤ 2 * D)
        hlog.le) hb

example : ∃ Ω : State 2 3, ‖Ω‖ = 1 ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ (ψ : Ket (RegionConfiguration 3 (halfGrid 1)))
      (ξ : Ket (RegionConfiguration 3 (halfGrid 1)ᶜ)),
      ε ≤ ‖regionProductState (halfGrid 1) ψ ξ - Ω‖ := by
  obtain ⟨Ω, hΩ, _, ε, hε, hsep⟩ :=
    exists_qudit_state_norm_separated_from_bounded_depth 3 (by norm_num) 0
  exact ⟨Ω, hΩ, ε, hε, fun ψ ξ => hsep [] ψ ξ (by simp)⟩

example : ∃ (ψ : Ket (RegionConfiguration 3 (halfGrid 1)))
    (ξ : Ket (RegionConfiguration 3 (halfGrid 1)ᶜ)),
    ‖regionProductState (halfGrid 1) ψ ξ‖ = 1 :=
  ⟨Ket.basis (fun _ => 0), Ket.basis (fun _ => 0), regionProductState_norm _ _ _⟩

example : ∃ Ω : State 6 3, ‖Ω‖ = 1 ∧
    vonNeumannEntropy Ω (halfGrid 3) = 18 * Real.log 3 ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ (layer : EdgeLayer 6 3)
      (ψ : Ket (RegionConfiguration 3 (halfGrid 3)))
      (ξ : Ket (RegionConfiguration 3 (halfGrid 3)ᶜ)),
      ε ≤ ‖runEdgeLayers [layer] (regionProductState (halfGrid 3) ψ ξ) - Ω‖ := by
  obtain ⟨Ω, hΩ, hS, ε, hε, hsep⟩ :=
    exists_qudit_state_norm_separated_from_bounded_depth 3 (by norm_num) 1
  exact ⟨Ω, hΩ, by simpa using hS, ε, hε, fun layer ψ ξ => hsep [layer] ψ ξ (by simp)⟩

assert_pure_kernel exists_qudit_state_norm_separated_from_bounded_depth
end PhysProof.GridAreaLaw
