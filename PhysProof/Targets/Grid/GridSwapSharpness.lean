import PhysProof.Targets.Grid.GridCircuitDepthLowerBound
import PhysProof.Physics.Quantum.GridEdgeBell

/-! A local SWAP saturates the factor-two crossing allowance — On a two-by-two qubit grid, prepare one Bell pair inside each column. -/

noncomputable section
open scoped BigOperators

namespace PhysProof.GridAreaLaw
open GridQuantumState

def swapCut : Finset (Vertex 2) := {(0, 0), (1, 0)}

private def leftCoordinates : RegionConfiguration 2 swapCut ≃ Fin 2 × Fin 2 where
  toFun x := (x ⟨(0, 0), by decide⟩, x ⟨(1, 0), by decide⟩)
  invFun p v := if v.val.1 = 0 then p.1 else p.2
  left_inv x := by
    funext ⟨v, hv⟩
    have hv' : v = (0, 0) ∨ v = (1, 0) := by simpa [swapCut] using hv
    rcases hv' with rfl | rfl <;> simp
  right_inv p := by simp

private def rightCoordinates : RegionConfiguration 2 swapCutᶜ ≃ Fin 2 × Fin 2 where
  toFun x := (x ⟨(0, 1), by decide⟩, x ⟨(1, 1), by decide⟩)
  invFun p v := if v.val.1 = 0 then p.1 else p.2
  left_inv x := by
    funext ⟨v, hv⟩
    have hc : swapCutᶜ = ({(0, 1), (1, 1)} : Finset (Vertex 2)) := by decide
    have hv' : v = (0, 1) ∨ v = (1, 1) := by simpa [hc] using hv
    rcases hv' with rfl | rfl <;> simp
  right_inv p := by simp

def swapInput : State 2 2 :=
  regionProductState swapCut (reindexKet leftCoordinates (Ket.MES (Fin 2)))
    (reindexKet rightCoordinates (Ket.MES (Fin 2)))

theorem swapInput_is_regionProduct :
    ∃ (ψ : Ket (RegionConfiguration 2 swapCut))
      (ξ : Ket (RegionConfiguration 2 swapCutᶜ)),
      swapInput = regionProductState swapCut ψ ξ := ⟨_, _, rfl⟩

theorem swapInput_norm : ‖swapInput‖ = 1 := regionProductState_norm _ _ _

theorem swapInput_entropy : vonNeumannEntropy swapInput swapCut = 0 :=
  vonNeumannEntropy_regionProductState _ _ _

private def topEdge : Edge 2 := ⟨((0, 0), (0, 1)), Or.inr ⟨rfl, rfl⟩⟩

private def swapLocalConfiguration :
    Equiv.Perm (RegionConfiguration 2 (EdgeSites topEdge)) :=
  (edgeBellCoordinates topEdge).trans
    ((Equiv.prodComm (Fin 2) (Fin 2)).trans (edgeBellCoordinates topEdge).symm)

def swapGate : EdgeGate 2 2 :=
  ⟨topEdge, ⟨swapLocalConfiguration.permMatrix ℂ,
    swapLocalConfiguration.permMatrix_mem_unitaryGroup⟩⟩

def swapPairing : RegionConfiguration 2 swapCutᶜ ≃ RegionConfiguration 2 swapCut :=
  rightCoordinates.trans ((Equiv.prodComm (Fin 2) (Fin 2)).trans leftCoordinates.symm)

private theorem swapInput_apply (x : Configuration 2 2) :
    swapInput x =
      if x (0, 0) = x (1, 0) ∧ x (0, 1) = x (1, 1) then (1 / 2 : ℂ) else 0 := by
  change (Ket.MES (Fin 2)).vec (x (0, 0), x (1, 0)) *
    (Ket.MES (Fin 2)).vec (x (0, 1), x (1, 1)) = _
  have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    norm_cast
    exact Real.mul_self_sqrt (by norm_num)
  have hh : (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) = (1 / 2 : ℂ) := by
    rw [div_mul_div_comm, hs]
    norm_num
  by_cases h₁ : x (0, 0) = x (1, 0) <;> by_cases h₂ : x (0, 1) = x (1, 1) <;>
    simp [Ket.MES, h₁, h₂]
  simpa only [one_div] using hh

private theorem maximalSwap_apply (x : Configuration 2 2) :
    maximalCutState swapCut swapPairing x =
      if x (0, 0) = x (1, 1) ∧ x (1, 0) = x (0, 1) then (1 / 2 : ℂ) else 0 := by
  have he : (fun v : {v // v ∈ swapCut} => x v.val) =
      swapPairing (fun v => x v.val) ↔
      x (0, 0) = x (1, 1) ∧ x (1, 0) = x (0, 1) := by
    rw [← leftCoordinates.injective.eq_iff]
    simp only [swapPairing, Equiv.trans_apply, Equiv.apply_symm_apply]
    change (x (0, 0), x (1, 0)) = (x (1, 1), x (0, 1)) ↔ _
    simp only [Prod.mk.injEq]
  have hc : Fintype.card (RegionConfiguration 2 swapCut) = 4 := by
    simp only [RegionConfiguration, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    norm_num [swapCut]
  change (Ket.MES (RegionConfiguration 2 swapCut)).vec
    ((fun v => x v.val), swapPairing (fun v => x v.val)) = _
  simp only [Ket.MES, hc, he]
  norm_num

private theorem swapGate_coefficientMatrix (Ω : State 2 2) :
    coefficientMatrix (swapGate.toLocalGate.apply Ω) (EdgeSites topEdge) =
      (coefficientMatrix Ω (EdgeSites topEdge)).submatrix swapLocalConfiguration id := by
  change coefficientMatrix
    (asMap (liftLocal (EdgeSites topEdge) (swapLocalConfiguration.permMatrix ℂ)) Ω) _ = _
  rw [coefficientMatrix_liftLocal]
  exact PEquiv.toMatrix_toPEquiv_mul _ _

private theorem topJoin₀₀ (u : RegionConfiguration 2 (EdgeSites topEdge))
    (z : RegionConfiguration 2 (EdgeSites topEdge)ᶜ) :
    joinConfigurations (EdgeSites topEdge) u z (0, 0) = u ⟨(0, 0), by decide⟩ := rfl

private theorem topJoin₀₁ (u : RegionConfiguration 2 (EdgeSites topEdge))
    (z : RegionConfiguration 2 (EdgeSites topEdge)ᶜ) :
    joinConfigurations (EdgeSites topEdge) u z (0, 1) = u ⟨(0, 1), by decide⟩ := rfl

private theorem topJoin₁₀ (u : RegionConfiguration 2 (EdgeSites topEdge))
    (z : RegionConfiguration 2 (EdgeSites topEdge)ᶜ) :
    joinConfigurations (EdgeSites topEdge) u z (1, 0) = z ⟨(1, 0), by decide⟩ := rfl

private theorem topJoin₁₁ (u : RegionConfiguration 2 (EdgeSites topEdge))
    (z : RegionConfiguration 2 (EdgeSites topEdge)ᶜ) :
    joinConfigurations (EdgeSites topEdge) u z (1, 1) = z ⟨(1, 1), by decide⟩ := rfl

theorem swapGate_prepares_maximalCut :
    swapGate.toLocalGate.apply swapInput = maximalCutState swapCut swapPairing := by
  apply coefficientMatrix_injective (EdgeSites topEdge)
  dsimp only
  rw [swapGate_coefficientMatrix]
  apply Matrix.ext
  intro x z
  change swapInput (joinConfigurations (EdgeSites topEdge) (swapLocalConfiguration x) z) =
    maximalCutState swapCut swapPairing (joinConfigurations (EdgeSites topEdge) x z)
  rw [swapInput_apply, maximalSwap_apply]
  have h₀ : swapLocalConfiguration x ⟨(0, 0), by decide⟩ =
      x ⟨(0, 1), by decide⟩ := rfl
  have h₁ : swapLocalConfiguration x ⟨(0, 1), by decide⟩ =
      x ⟨(0, 0), by decide⟩ := rfl
  simp only [topJoin₀₀, topJoin₀₁, topJoin₁₀, topJoin₁₁, h₀, h₁, and_comm, eq_comm]

theorem swapGate_entropy :
    vonNeumannEntropy (swapGate.toLocalGate.apply swapInput) swapCut = 2 * Real.log 2 := by
  rw [swapGate_prepares_maximalCut, vonNeumannEntropy_maximalCutState]
  simp [swapCut]

theorem swap_selectedCrossing_sharp :
    edgeCrossingCount [swapGate] swapCut = 1 ∧
    vonNeumannEntropy (swapGate.toLocalGate.apply swapInput) swapCut =
      2 * Real.log 2 * edgeCrossingCount [swapGate] swapCut ∧
    Real.log 2 * edgeCrossingCount [swapGate] swapCut <
      vonNeumannEntropy (swapGate.toLocalGate.apply swapInput) swapCut := by
  have hc : edgeCrossingCount [swapGate] swapCut = 1 := by
    norm_num [edgeCrossingCount, EdgeGate.Crosses, swapGate, swapCut, topEdge]
  rw [hc, swapGate_entropy]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  norm_num
  linarith

theorem swap_boundary_saturation :
    boundary swapCut = 2 ∧
    vonNeumannEntropy (swapGate.toLocalGate.apply swapInput) swapCut =
      Real.log 2 * boundary swapCut := by
  have hb : boundary swapCut = 2 := by
    norm_num [swapCut, boundary, Targets.HolographicEntropyCone.cut, grid,
      ForwardAdjacent, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_cast
  exact ⟨hb, by rw [swapGate_entropy, hb, mul_comm]⟩

private theorem swapLocalConfiguration_twice (x : RegionConfiguration 2 (EdgeSites topEdge)) :
    swapLocalConfiguration (swapLocalConfiguration x) = x := by
  simp [swapLocalConfiguration]

example (Ω : State 2 2) :
    swapGate.toLocalGate.apply (swapGate.toLocalGate.apply Ω) = Ω := by
  apply coefficientMatrix_injective (EdgeSites topEdge)
  dsimp only
  rw [swapGate_coefficientMatrix, swapGate_coefficientMatrix]
  ext x z
  change coefficientMatrix Ω (EdgeSites topEdge)
    (swapLocalConfiguration (swapLocalConfiguration x)) z = _
  rw [swapLocalConfiguration_twice]

example :
    vonNeumannEntropy
      ((⟨topEdge, 1⟩ : EdgeGate 2 2).toLocalGate.apply swapInput) swapCut = 0 := by
  simpa [EdgeGate.toLocalGate, LocalGate.apply, liftLocal_one, asMap] using swapInput_entropy

example : swapGate.toLocalGate.apply (productGround (fun _ => 0)) =
    productGround (fun _ => 0) := by
  apply coefficientMatrix_injective (EdgeSites topEdge)
  dsimp only
  rw [swapGate_coefficientMatrix]
  ext x z
  change productGround (fun _ => (0 : Fin 2))
    (joinConfigurations (EdgeSites topEdge) (swapLocalConfiguration x) z) =
    productGround (fun _ => (0 : Fin 2)) (joinConfigurations (EdgeSites topEdge) x z)
  have hz : swapLocalConfiguration (fun _ => 0) = (fun _ => 0) := by
    apply (edgeBellCoordinates topEdge).injective
    simp only [swapLocalConfiguration, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  have hj (u : RegionConfiguration 2 (EdgeSites topEdge)) :
      joinConfigurations (EdgeSites topEdge) u z = (fun _ => 0) ↔
      u = (fun _ => 0) ∧ z = (fun _ => 0) := by
    have hjzero : configurationEquiv (EdgeSites topEdge) ((fun _ => 0), (fun _ => 0)) =
        (fun _ => (0 : Fin 2)) := by
      funext v
      simp [configurationEquiv, joinConfigurations]
    change configurationEquiv (EdgeSites topEdge) (u, z) = (fun _ => 0) ↔ _
    rw [← hjzero, (configurationEquiv (EdgeSites topEdge)).injective.eq_iff]
    simp only [Prod.mk.injEq]
  have hx : swapLocalConfiguration x = (fun _ => 0) ↔ x = (fun _ => 0) := by
    constructor
    · intro h
      exact swapLocalConfiguration.injective (h.trans hz.symm)
    · intro h
      simpa only [h] using hz
  simp only [productGround, PiLp.single_apply, hj, hx]

assert_pure_kernel swapCut
assert_pure_kernel swapInput
assert_pure_kernel swapInput_is_regionProduct
assert_pure_kernel swapInput_norm
assert_pure_kernel swapInput_entropy
assert_pure_kernel swapGate
assert_pure_kernel swapPairing
assert_pure_kernel swapGate_prepares_maximalCut
assert_pure_kernel swapGate_entropy
assert_pure_kernel swap_selectedCrossing_sharp
assert_pure_kernel swap_boundary_saturation

end PhysProof.GridAreaLaw
