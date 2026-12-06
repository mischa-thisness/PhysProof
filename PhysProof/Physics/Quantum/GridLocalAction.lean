import PhysProof.Physics.Quantum.GridLocalOperator

/-! Local operators acting on grid states — A matrix on the region acts on the left of its coefficient matrix. -/

noncomputable section
open scoped BigOperators ComplexOrder
open Kronecker
namespace PhysProof.GridQuantumState
variable {L q : ℕ}

theorem asMap_apply (H : Operator L q) (Ω : State L q) (x : Configuration L q) :
    asMap H Ω x = ∑ y, H x y * Ω y := rfl

theorem coefficientMatrix_injective (A : Finset (Vertex L)) :
    Function.Injective (fun Ω : State L q => coefficientMatrix Ω A) := by
  intro Ω ψ h
  ext v
  obtain ⟨⟨x, z⟩, rfl⟩ := (configurationEquiv A).surjective v
  exact congrFun (congrFun h x) z

theorem coefficientMatrix_liftLocal (A : Finset (Vertex L))
    (a : Matrix (RegionConfiguration q A) (RegionConfiguration q A) ℂ) (Ω : State L q) :
    coefficientMatrix (asMap (liftLocal A a) Ω) A = a * coefficientMatrix Ω A := by
  classical
  ext x z
  have he (p r : RegionConfiguration q A × RegionConfiguration q Aᶜ) :
      liftLocal A a (configurationEquiv A p) (configurationEquiv A r) =
        a p.1 r.1 * (1 : Matrix (RegionConfiguration q Aᶜ)
          (RegionConfiguration q Aᶜ) ℂ) p.2 r.2 :=
    congrFun (congrFun (splitOperator_liftLocal A a) p) r
  change asMap (liftLocal A a) Ω (configurationEquiv A (x, z)) = _
  rw [asMap_apply]
  rw [← (configurationEquiv A).sum_comp
    (fun y : Configuration L q => liftLocal A a (configurationEquiv A (x, z)) y * Ω y)]
  simp only [he, Fintype.sum_prod_type]
  simp [Matrix.mul_apply, Matrix.one_apply, coefficientMatrix, configurationEquiv]

theorem coefficientMatrix_liftLocal_compl (A : Finset (Vertex L))
    (b : Matrix (RegionConfiguration q Aᶜ) (RegionConfiguration q Aᶜ) ℂ) (Ω : State L q) :
    coefficientMatrix (asMap (liftLocal Aᶜ b) Ω) A = coefficientMatrix Ω A * b.transpose := by
  classical
  ext x z
  have he (p r : RegionConfiguration q A × RegionConfiguration q Aᶜ) :
      liftLocal Aᶜ b (configurationEquiv A p) (configurationEquiv A r) =
        (1 : Matrix (RegionConfiguration q A) (RegionConfiguration q A) ℂ) p.1 r.1 *
          b p.2 r.2 :=
    congrFun (congrFun (splitOperator_liftLocal_compl A b) p) r
  change asMap (liftLocal Aᶜ b) Ω (configurationEquiv A (x, z)) = _
  rw [asMap_apply]
  rw [← (configurationEquiv A).sum_comp
    (fun y : Configuration L q => liftLocal Aᶜ b (configurationEquiv A (x, z)) y * Ω y)]
  simp only [he, Fintype.sum_prod_type]
  simp [Matrix.mul_apply, Matrix.one_apply, coefficientMatrix, configurationEquiv, mul_comm]

theorem reducedDensity_liftLocal (A : Finset (Vertex L))
    (a : Matrix (RegionConfiguration q A) (RegionConfiguration q A) ℂ) (Ω : State L q) :
    reducedDensity (asMap (liftLocal A a) Ω) A =
      a * reducedDensity Ω A * a.conjTranspose := by
  simp only [reducedDensity, coefficientMatrix_liftLocal, Matrix.conjTranspose_mul,
    Matrix.mul_assoc]

theorem reducedDensity_liftLocal_compl_unitary (A : Finset (Vertex L))
    (b : Matrix (RegionConfiguration q Aᶜ) (RegionConfiguration q Aᶜ) ℂ)
    (hb : b.conjTranspose * b = 1) (Ω : State L q) :
    reducedDensity (asMap (liftLocal Aᶜ b) Ω) A = reducedDensity Ω A := by
  have ht : b.transpose * b.transpose.conjTranspose = 1 := by
    have h := congrArg Matrix.transpose hb
    simpa [Matrix.transpose_mul, Matrix.conjTranspose_transpose, Matrix.transpose_conjTranspose]
      using h
  simp only [reducedDensity, coefficientMatrix_liftLocal_compl, Matrix.conjTranspose_mul]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc b.transpose, ht, Matrix.one_mul]

theorem norm_liftLocal_compl_unitary (A : Finset (Vertex L))
    (b : Matrix (RegionConfiguration q Aᶜ) (RegionConfiguration q Aᶜ) ℂ)
    (hb : b.conjTranspose * b = 1) (Ω : State L q) :
    ‖asMap (liftLocal Aᶜ b) Ω‖ = ‖Ω‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← reducedDensity_trace_re _ A, ← reducedDensity_trace_re Ω A,
    reducedDensity_liftLocal_compl_unitary A b hb Ω]

theorem vonNeumannEntropy_liftLocal_compl_unitary (A : Finset (Vertex L))
    (b : Matrix (RegionConfiguration q Aᶜ) (RegionConfiguration q Aᶜ) ℂ)
    (hb : b.conjTranspose * b = 1) (Ω : State L q) :
    vonNeumannEntropy (asMap (liftLocal Aᶜ b) Ω) A = vonNeumannEntropy Ω A := by
  have hs (M N : Matrix (RegionConfiguration q A) (RegionConfiguration q A) ℂ)
      (hM : M.IsHermitian) (hN : N.IsHermitian) (h : M = N) :
      (∑ i, Real.negMulLog (hM.eigenvalues i)) = ∑ i, Real.negMulLog (hN.eigenvalues i) := by
    subst N
    rfl
  exact hs _ _ _ _ (reducedDensity_liftLocal_compl_unitary A b hb Ω)

example (Ω : State 2 2) :
    reducedDensity (asMap (liftLocal ({(0, 0)} : Finset (Vertex 2))ᶜ 1) Ω)
      ({(0, 0)} : Finset (Vertex 2)) = reducedDensity Ω {(0, 0)} := by
  apply reducedDensity_liftLocal_compl_unitary
  simp

theorem zeroExterior_control :
    let A : Finset (Vertex 2) := {(0, 0)}
    reducedDensity (asMap (liftLocal (q := 2) Aᶜ 0) allZeroState) A ≠
      reducedDensity allZeroState A := by
  dsimp only
  intro h
  have ht := congrArg (fun M => M.trace.re) h
  rw [reducedDensity_trace_re, reducedDensity_trace_re, allZeroState_norm] at ht
  norm_num [liftLocal_zero, asMap] at ht

assert_pure_kernel zeroExterior_control
assert_pure_kernel asMap_apply
assert_pure_kernel coefficientMatrix_injective
assert_pure_kernel coefficientMatrix_liftLocal
assert_pure_kernel coefficientMatrix_liftLocal_compl
assert_pure_kernel reducedDensity_liftLocal
assert_pure_kernel reducedDensity_liftLocal_compl_unitary
assert_pure_kernel norm_liftLocal_compl_unitary
assert_pure_kernel vonNeumannEntropy_liftLocal_compl_unitary
end PhysProof.GridQuantumState
