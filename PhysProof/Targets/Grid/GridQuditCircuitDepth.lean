import PhysProof.Targets.Grid.GridCircuitDepthLowerBound

/-! Grid Qudit Circuit Depth — Establishes that for every on-site dimension `q ≥ 2`, the maximal half-grid state on a `2n × 2n` grid requires at least `n²` crossing gates and at least `n/2` circuit layers. -/

noncomputable section
namespace PhysProof.GridAreaLaw
open GridQuantumState

theorem crossingCount_ge_of_prepares_maximalCut_qudit {q : ℕ} [NeZero q]
    (hq : 2 ≤ q) (n : ℕ)
    (e : RegionConfiguration q (halfGrid n)ᶜ ≃ RegionConfiguration q (halfGrid n))
    (gs : List (EdgeGate (2 * n) q))
    (ψ : Ket (RegionConfiguration q (halfGrid n)))
    (ξ : Ket (RegionConfiguration q (halfGrid n)ᶜ))
    (hprep : runLocalGates (gs.map EdgeGate.toLocalGate)
      (regionProductState (halfGrid n) ψ ξ) = maximalCutState (halfGrid n) e) :
    n ^ 2 ≤ edgeCrossingCount gs (halfGrid n) := by
  have h := entropy_edge_circuit_regionProduct_le gs (halfGrid n) ψ ξ
  rw [hprep, vonNeumannEntropy_maximalCutState, card_halfGrid] at h
  have hlog : 0 < Real.log q := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
  have hr : (n : ℝ) ^ 2 ≤ edgeCrossingCount gs (halfGrid n) := by
    push_cast at h
    apply (mul_le_mul_iff_right₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hlog)).mp
    nlinarith
  exact_mod_cast hr

theorem depth_ge_of_prepares_maximalCut_qudit {q : ℕ} [NeZero q]
    (hq : 2 ≤ q) (n : ℕ) (hn : 0 < n)
    (e : RegionConfiguration q (halfGrid n)ᶜ ≃ RegionConfiguration q (halfGrid n))
    (layers : List (EdgeLayer (2 * n) q))
    (ψ : Ket (RegionConfiguration q (halfGrid n)))
    (ξ : Ket (RegionConfiguration q (halfGrid n)ᶜ))
    (hprep : runEdgeLayers layers (regionProductState (halfGrid n) ψ ξ) =
      maximalCutState (halfGrid n) e) : n ≤ 2 * layers.length := by
  have h := entropy_edge_layers_regionProduct_le layers (halfGrid n) ψ ξ
  rw [hprep, vonNeumannEntropy_maximalCutState, card_halfGrid,
    boundary_halfGrid n hn] at h
  have hlog : 0 < Real.log q := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : (n : ℝ) ≤ 2 * layers.length := by
    push_cast at h
    apply (mul_le_mul_iff_right₀ (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2)
      hnR) hlog)).mp
    nlinarith
  exact_mod_cast hr

theorem exists_halfGrid_qudit_state_requiring_linear_depth (q n : ℕ)
    (hq : 2 ≤ q) (hn : 0 < n) :
    ∃ Ω : State (2 * n) q, ‖Ω‖ = 1 ∧
      vonNeumannEntropy Ω (halfGrid n) = (2 * n ^ 2 : ℕ) * Real.log q ∧
      ∀ (layers : List (EdgeLayer (2 * n) q))
        (ψ : Ket (RegionConfiguration q (halfGrid n)))
        (ξ : Ket (RegionConfiguration q (halfGrid n)ᶜ)),
        runEdgeLayers layers (regionProductState (halfGrid n) ψ ξ) = Ω →
          n ≤ 2 * layers.length := by
  let : NeZero q := ⟨by omega⟩
  have hA : (halfGrid n).card = (halfGrid n)ᶜ.card := by
    rw [card_halfGrid, card_compl_halfGrid]
  let e := balancedCutConfigurationEquiv (q := q) (halfGrid n) hA
  refine ⟨maximalCutState (halfGrid n) e, maximalCutState_norm _ _, ?_, ?_⟩
  · rw [vonNeumannEntropy_maximalCutState, card_halfGrid]
  · intro layers ψ ξ hprep
    exact depth_ge_of_prepares_maximalCut_qudit hq n hn e layers ψ ξ hprep

theorem exists_qudit_state_not_preparable_in_depth (q : ℕ) (hq : 2 ≤ q) (D : ℕ) :
    ∃ Ω : State (2 * (2 * D + 1)) q, ‖Ω‖ = 1 ∧
      vonNeumannEntropy Ω (halfGrid (2 * D + 1)) =
        (2 * (2 * D + 1) ^ 2 : ℕ) * Real.log q ∧
      ∀ (layers : List (EdgeLayer (2 * (2 * D + 1)) q))
        (ψ : Ket (RegionConfiguration q (halfGrid (2 * D + 1))))
        (ξ : Ket (RegionConfiguration q (halfGrid (2 * D + 1))ᶜ)),
        layers.length ≤ D →
          runEdgeLayers layers (regionProductState (halfGrid (2 * D + 1)) ψ ξ) ≠ Ω := by
  obtain ⟨Ω, hΩ, hS, hdepth⟩ :=
    exists_halfGrid_qudit_state_requiring_linear_depth q (2 * D + 1) hq (by omega)
  refine ⟨Ω, hΩ, hS, ?_⟩
  intro layers ψ ξ hD hprep
  have h := hdepth layers ψ ξ hprep
  omega

example (n : ℕ) (hn : 0 < n) :
    ∃ Ω : State (2 * n) 2, ‖Ω‖ = 1 ∧
      vonNeumannEntropy Ω (halfGrid n) = (2 * n ^ 2 : ℕ) * Real.log 2 ∧
      ∀ (layers : List (EdgeLayer (2 * n) 2))
        (ψ : Ket (RegionConfiguration 2 (halfGrid n)))
        (ξ : Ket (RegionConfiguration 2 (halfGrid n)ᶜ)),
        runEdgeLayers layers (regionProductState (halfGrid n) ψ ξ) = Ω →
          n ≤ 2 * layers.length := by
  simpa using exists_halfGrid_qudit_state_requiring_linear_depth 2 n (by norm_num) hn

example : ∃ Ω : State 6 3, ‖Ω‖ = 1 ∧
    vonNeumannEntropy Ω (halfGrid 3) = 18 * Real.log 3 ∧
    ∀ (layers : List (EdgeLayer 6 3))
      (ψ : Ket (RegionConfiguration 3 (halfGrid 3)))
      (ξ : Ket (RegionConfiguration 3 (halfGrid 3)ᶜ)),
      runEdgeLayers layers (regionProductState (halfGrid 3) ψ ξ) = Ω →
        2 ≤ layers.length := by
  obtain ⟨Ω, hΩ, hS, hdepth⟩ :=
    exists_halfGrid_qudit_state_requiring_linear_depth 3 3 (by norm_num) (by norm_num)
  refine ⟨Ω, hΩ, by simpa using hS, ?_⟩
  intro layers ψ ξ hprep
  have h := hdepth layers ψ ξ hprep
  omega

example : ∃ Ω : State 2 3, ‖Ω‖ = 1 ∧
    ∀ (ψ : Ket (RegionConfiguration 3 (halfGrid 1)))
      (ξ : Ket (RegionConfiguration 3 (halfGrid 1)ᶜ)),
      runEdgeLayers [] (regionProductState (halfGrid 1) ψ ξ) ≠ Ω := by
  obtain ⟨Ω, hΩ, _, hprep⟩ := exists_qudit_state_not_preparable_in_depth 3 (by norm_num) 0
  exact ⟨Ω, hΩ, fun ψ ξ => hprep [] ψ ξ (by simp)⟩

example : ∃ Ω : State 2 1, ‖Ω‖ = 1 ∧ vonNeumannEntropy Ω (halfGrid 1) = 0 := by
  have hA : (halfGrid 1).card = (halfGrid 1)ᶜ.card := by
    rw [card_halfGrid, card_compl_halfGrid]
  simpa using exists_maximalCut_state (by norm_num : 0 < 1) (halfGrid 1) hA

assert_pure_kernel crossingCount_ge_of_prepares_maximalCut_qudit
assert_pure_kernel depth_ge_of_prepares_maximalCut_qudit
assert_pure_kernel exists_halfGrid_qudit_state_requiring_linear_depth
assert_pure_kernel exists_qudit_state_not_preparable_in_depth

end PhysProof.GridAreaLaw
