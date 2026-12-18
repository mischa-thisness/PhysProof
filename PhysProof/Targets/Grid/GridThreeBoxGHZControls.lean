import PhysProof.Targets.Grid.GridThreeBoxBellControls
import PhysProof.Foundations.QuantumDarwinism.FiniteQuantumPOVMInformation

/-! Grid Three Box GHZ Controls — One active qubit lies in each of the accepted regions F, G, H and K. -/

noncomputable section
open scoped BigOperators ComplexOrder Matrix
namespace PhysProof.GridAreaLaw
open GridQuantumState
open QuantumDarwinism.FiniteQuantumPOVMInformation

def threeBoxGHZActive : Finset (Vertex 3) := {(1, 2), (1, 1), (0, 1), (0, 0)}

def threeBoxGHZFlipped : Configuration 3 2 :=
  fun v => if v ∈ threeBoxGHZActive then 1 else 0

private def ghzAmplitude : ℂ := (Real.sqrt (1 / 2 : ℝ) : ℂ)

def threeBoxGHZState : State 3 2 :=
  ghzAmplitude • (productGround (fun _ => 0) + productGround threeBoxGHZFlipped)

private theorem amplitude_norm_sq : ‖ghzAmplitude‖ ^ 2 = (1 / 2 : ℝ) := by
  simp only [ghzAmplitude, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sq_sqrt (by norm_num)

private theorem amplitude_mul_star : ghzAmplitude * star ghzAmplitude = (1 / 2 : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, amplitude_norm_sq]
  norm_num

private theorem configurations_ne : (fun _ : Vertex 3 => (0 : Fin 2)) ≠
    threeBoxGHZFlipped := by
  intro h
  have hh := congrFun h (0, 0)
  norm_num [threeBoxGHZFlipped, threeBoxGHZActive] at hh

theorem threeBoxGHZState_norm : ‖threeBoxGHZState‖ = 1 := by
  have hi : inner ℂ (productGround (fun _ : Vertex 3 => (0 : Fin 2)))
      (productGround threeBoxGHZFlipped) = 0 := by
    simp [productGround, EuclideanSpace.inner_single_left, configurations_ne]
  have hs : ‖productGround (fun _ : Vertex 3 => (0 : Fin 2)) +
      productGround threeBoxGHZFlipped‖ ^ 2 = 2 := by
    have h := norm_add_sq (𝕜 := ℂ)
      (productGround (fun _ : Vertex 3 => (0 : Fin 2))) (productGround threeBoxGHZFlipped)
    norm_num [hi] at h
    exact h
  have hn : ‖threeBoxGHZState‖ ^ 2 = 1 := by
    rw [threeBoxGHZState, norm_smul, mul_pow, amplitude_norm_sq, hs]
    norm_num
  nlinarith [norm_nonneg threeBoxGHZState]

private def pairEmbedding {α : Type*} [DecidableEq α] (a b : α) : Matrix α (Fin 2) ℂ :=
  fun x i => if x = (if i = 0 then a else b) then 1 else 0

private theorem pairEmbedding_isometry {α : Type*} [Fintype α] [DecidableEq α]
    (a b : α) (hab : a ≠ b) : (pairEmbedding a b)ᴴ * pairEmbedding a b = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairEmbedding, Matrix.mul_apply, Matrix.conjTranspose_apply,
      hab, Ne.symm hab]

def threeBoxGHZEmbedding (A : Finset (Vertex 3)) :
    Matrix (RegionConfiguration 2 A) (Fin 2) ℂ :=
  pairEmbedding (fun _ => 0) (fun v => threeBoxGHZFlipped v.val)

private theorem restricted_branches_ne (A : Finset (Vertex 3))
    (hA : (A ∩ threeBoxGHZActive).Nonempty) :
    (fun _ : {v // v ∈ A} => (0 : Fin 2)) ≠ (fun v => threeBoxGHZFlipped v.val) := by
  obtain ⟨v, hv⟩ := hA
  obtain ⟨ha, ht⟩ := Finset.mem_inter.mp hv
  intro h
  have hh := congrFun h ⟨v, ha⟩
  norm_num [threeBoxGHZFlipped, ht] at hh

theorem threeBoxGHZEmbedding_isometry (A : Finset (Vertex 3))
    (hA : (A ∩ threeBoxGHZActive).Nonempty) :
    (threeBoxGHZEmbedding A)ᴴ * threeBoxGHZEmbedding A = 1 :=
  pairEmbedding_isometry _ _ (restricted_branches_ne A hA)

private theorem basis_coefficient (c : Configuration 3 2) (A : Finset (Vertex 3))
    (x : RegionConfiguration 2 A) (z : RegionConfiguration 2 Aᶜ) :
    coefficientMatrix (productGround c) A x z =
      (if x = (fun v => c v.val) then (1 : ℂ) else 0) *
        (if z = (fun v => c v.val) then (1 : ℂ) else 0) := by
  have hj : joinConfigurations A x z = c ↔
      x = (fun v => c v.val) ∧ z = (fun v => c v.val) := by
    change configurationEquiv A (x, z) = c ↔ _
    rw [← (configurationEquiv A).eq_symm_apply]
    exact ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,
      fun h => Prod.ext h.1 h.2⟩
  simp only [coefficientMatrix, productGround, PiLp.single_apply, hj]
  by_cases hx : x = (fun v => c v.val) <;> by_cases hz : z = (fun v => c v.val) <;>
    simp [hx, hz]

private theorem ghz_coefficient (A : Finset (Vertex 3)) :
    coefficientMatrix threeBoxGHZState A =
      ghzAmplitude • (threeBoxGHZEmbedding A * (threeBoxGHZEmbedding Aᶜ)ᴴ) := by
  ext x z
  change ghzAmplitude *
    (coefficientMatrix (productGround (fun _ => 0)) A x z +
      coefficientMatrix (productGround threeBoxGHZFlipped) A x z) = _
  rw [basis_coefficient, basis_coefficient]
  simp [threeBoxGHZEmbedding, pairEmbedding, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply, Matrix.smul_apply]

private theorem uniform_qubit_matrix :
    (MState.uniform : MState (Fin 2)).m = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  by_cases h : i = j <;>
    norm_num [MState.uniform, MState.ofClassical, MState.m, HermitianMat.diagonal,
      Matrix.diagonal_apply, Matrix.one_apply, ProbDistribution.uniform_def, h]

theorem threeBoxGHZ_reduced (A : Finset (Vertex 3))
    (hA : (A ∩ threeBoxGHZActive).Nonempty)
    (hAc : (Aᶜ ∩ threeBoxGHZActive).Nonempty) :
    reducedMState threeBoxGHZState threeBoxGHZState_norm A =
      embedState (threeBoxGHZEmbedding A) (threeBoxGHZEmbedding_isometry A hA)
        (MState.uniform : MState (Fin 2)) := by
  apply MState.ext_m
  change coefficientMatrix threeBoxGHZState A * (coefficientMatrix threeBoxGHZState A)ᴴ =
    threeBoxGHZEmbedding A * (MState.uniform : MState (Fin 2)).m *
      (threeBoxGHZEmbedding A)ᴴ
  calc
    _ = (ghzAmplitude * star ghzAmplitude) •
        (threeBoxGHZEmbedding A *
          ((threeBoxGHZEmbedding Aᶜ)ᴴ * threeBoxGHZEmbedding Aᶜ) *
          (threeBoxGHZEmbedding A)ᴴ) := by
      rw [ghz_coefficient, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      simp only [Matrix.mul_assoc]
    _ = (1 / 2 : ℂ) • (threeBoxGHZEmbedding A * (threeBoxGHZEmbedding A)ᴴ) := by
      rw [amplitude_mul_star, threeBoxGHZEmbedding_isometry Aᶜ hAc, Matrix.mul_one]
    _ = _ := by rw [uniform_qubit_matrix]; simp [Matrix.mul_smul, Matrix.smul_mul]

theorem threeBoxGHZ_entropy_of_split (A : Finset (Vertex 3))
    (hA : (A ∩ threeBoxGHZActive).Nonempty)
    (hAc : (Aᶜ ∩ threeBoxGHZActive).Nonempty) :
    vonNeumannEntropy threeBoxGHZState A = Real.log 2 := by
  rw [vonNeumannEntropy_eq_library _ threeBoxGHZState_norm, threeBoxGHZ_reduced A hA hAc,
    embedState_entropy, MState.uniform, Sᵥₙ_ofClassical, Hₛ_uniform, Finset.card_univ]
  norm_num

theorem threeBoxGHZ_entropies :
    vonNeumannEntropy threeBoxGHZState threeBoxBellF = Real.log 2 ∧
    vonNeumannEntropy threeBoxGHZState threeBoxBellG = Real.log 2 ∧
    vonNeumannEntropy threeBoxGHZState threeBoxBellH = Real.log 2 ∧
    vonNeumannEntropy threeBoxGHZState (threeBoxBellF ∪ threeBoxBellG) = Real.log 2 ∧
    vonNeumannEntropy threeBoxGHZState (threeBoxBellF ∪ threeBoxBellH) = Real.log 2 ∧
    vonNeumannEntropy threeBoxGHZState (threeBoxBellG ∪ threeBoxBellH) = Real.log 2 ∧
    vonNeumannEntropy threeBoxGHZState (threeBoxBellF ∪ threeBoxBellG ∪ threeBoxBellH) =
      Real.log 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact threeBoxGHZ_entropy_of_split _ (by decide) (by decide)

theorem threeBoxGHZ_tripartiteInformation :
    tripartiteInformation threeBoxGHZState threeBoxBellF threeBoxBellG threeBoxBellH =
      Real.log 2 := by
  obtain ⟨hF, hG, hH, hFG, hFH, hGH, hFGH⟩ := threeBoxGHZ_entropies
  rw [tripartiteInformation_eq_vonNeumannEntropy, hF, hG, hH, hFG, hFH, hGH, hFGH]
  ring

theorem threeBoxGHZ_tripartiteInformation_pos :
    0 < tripartiteInformation threeBoxGHZState threeBoxBellF threeBoxBellG threeBoxBellH := by
  rw [threeBoxGHZ_tripartiteInformation]
  exact Real.log_pos (by norm_num)

example : threeBoxBellK.Nonempty ∧
    vonNeumannEntropy threeBoxGHZState threeBoxBellK = Real.log 2 :=
  ⟨by decide, threeBoxGHZ_entropy_of_split _ (by decide) (by decide)⟩

example : vonNeumannEntropy threeBoxGHZState ∅ = 0 ∧
    vonNeumannEntropy threeBoxGHZState Finset.univ = 0 :=
  ⟨vonNeumannEntropy_empty _ threeBoxGHZState_norm,
    vonNeumannEntropy_univ _ threeBoxGHZState_norm⟩

example : tripartiteInformation threeBoxBellState threeBoxBellF threeBoxBellG threeBoxBellH =
    0 := by
  obtain ⟨hG, hH⟩ := threeBoxBell_each_family_information
  rw [tripartiteInformation, hG, hH, threeBoxBell_mutualInformation]
  ring

assert_pure_kernel threeBoxGHZActive
assert_pure_kernel threeBoxGHZFlipped
assert_pure_kernel threeBoxGHZState
assert_pure_kernel threeBoxGHZState_norm
assert_pure_kernel threeBoxGHZEmbedding
assert_pure_kernel threeBoxGHZEmbedding_isometry
assert_pure_kernel threeBoxGHZ_reduced
assert_pure_kernel threeBoxGHZ_entropy_of_split
assert_pure_kernel threeBoxGHZ_entropies
assert_pure_kernel threeBoxGHZ_tripartiteInformation
assert_pure_kernel threeBoxGHZ_tripartiteInformation_pos
end PhysProof.GridAreaLaw
