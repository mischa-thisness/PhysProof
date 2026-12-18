import PhysProof.Targets.Grid.GridTwoLayerGapObstruction
import PhysProof.Physics.Quantum.GridCircuitEntropy

/-! Grid Two Layer Phase Entropy — The actual two-layer output and its orthogonal phase partner differ by a single onsite unitary at (0,0). -/

noncomputable section
open scoped BigOperators ComplexOrder
namespace PhysProof.GridAreaLaw
open GridQuantumState

private def cornerPhase : RegionConfiguration 2 ({(0, 0)} : Finset (Vertex 4)) → ℂ :=
  fun x => if x ⟨(0, 0), Finset.mem_singleton_self _⟩ = 0 then 1 else -1

private theorem cornerPhase_unitary :
    Matrix.diagonal cornerPhase ∈
      Matrix.unitaryGroup (RegionConfiguration 2 ({(0, 0)} : Finset (Vertex 4))) ℂ := by
  classical
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext x y
  by_cases hxy : x = y
  · subst y
    by_cases hx : x ⟨(0, 0), Finset.mem_singleton_self _⟩ = 0 <;>
      simp [cornerPhase, hx]
  · simp [hxy]

def twoLayerPhaseGate : LocalGate 4 2 where
  support := {(0, 0)}
  unitary := ⟨Matrix.diagonal cornerPhase, cornerPhase_unitary⟩

theorem twoLayerPhaseGate_apply (Ω : State 4 2) (x : Configuration 4 2) :
    twoLayerPhaseGate.apply Ω x =
      (if x (0, 0) = 0 then (1 : ℂ) else -1) * Ω x := by
  change asMap (liftLocal {(0, 0)} (Matrix.diagonal cornerPhase)) Ω x = _
  rw [liftLocal_diagonal]
  exact congrFun (Matrix.ofLp_toEuclideanCLM _ Ω) x |>.trans
    (by simp [Matrix.mulVec_diagonal, cornerPhase])

theorem twoLayerPhaseGate_prepares :
    twoLayerPhaseGate.apply twoLayerOutput = twoLayerPhasePartner := by
  ext x
  rw [twoLayerPhaseGate_apply]
  rfl

theorem twoLayerPhasePartner_entropy (A : Finset (Vertex 4)) :
    vonNeumannEntropy twoLayerPhasePartner A = vonNeumannEntropy twoLayerOutput A := by
  classical
  have hc : twoLayerPhaseGate.entropyCost A = 0 := by
    by_cases ha : (0, 0) ∈ A
    · exact twoLayerPhaseGate.entropyCost_eq_zero_of_subset A
        (by simpa [twoLayerPhaseGate] using ha)
    · exact twoLayerPhaseGate.entropyCost_eq_zero_of_disjoint A
        (by simpa [twoLayerPhaseGate] using ha)
  have h := twoLayerPhaseGate.abs_entropy_change A twoLayerOutput twoLayerOutput_norm
  rw [hc, twoLayerPhaseGate_prepares] at h
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))

theorem twoLayerPhasePartner_cut_entropy :
    vonNeumannEntropy twoLayerPhasePartner swapBoundaryCut = 8 * Real.log 2 := by
  rw [twoLayerPhasePartner_entropy]
  exact twoLayerCircuit_entropy

example : ‖twoLayerOutput‖ = 1 ∧ ‖twoLayerPhasePartner‖ = 1 ∧
    inner ℂ twoLayerOutput twoLayerPhasePartner = 0 ∧
    vonNeumannEntropy twoLayerOutput swapBoundaryCut = 8 * Real.log 2 ∧
    vonNeumannEntropy twoLayerPhasePartner swapBoundaryCut = 8 * Real.log 2 := by
  exact ⟨twoLayerOutput_norm, twoLayerPhasePartner_norm,
    twoLayerOutput_inner_phasePartner, twoLayerCircuit_entropy,
    twoLayerPhasePartner_cut_entropy⟩

example (A : Finset (Vertex 4)) :
    1 - ‖inner ℂ twoLayerOutput twoLayerPhasePartner‖ ^ 2 = (1 : ℝ) ∧
    |vonNeumannEntropy twoLayerPhasePartner A - vonNeumannEntropy twoLayerOutput A| = 0 := by
  simp [twoLayerOutput_inner_phasePartner, twoLayerPhasePartner_entropy]

example : twoLayerPhaseGate.apply (productGround (fun _ => 0)) =
    productGround (fun _ => 0) := by
  ext x
  rw [twoLayerPhaseGate_apply]
  by_cases hx : x = fun _ => 0
  · subst x
    simp
  · simp [productGround, hx]

example : twoLayerPhaseGate.apply (productGround (fun _ => 1)) =
    -(productGround (fun _ => 1)) := by
  ext x
  rw [twoLayerPhaseGate_apply]
  by_cases hx : x = fun _ => 1
  · subst x
    simp
  · simp [productGround, hx]

assert_pure_kernel twoLayerPhaseGate
assert_pure_kernel twoLayerPhaseGate_apply
assert_pure_kernel twoLayerPhaseGate_prepares
assert_pure_kernel twoLayerPhasePartner_entropy
assert_pure_kernel twoLayerPhasePartner_cut_entropy

end PhysProof.GridAreaLaw
