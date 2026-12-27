import PhysProof.Physics.Quantum.GHZFidelityWitness

/-! GHZ, Explicit Maps for Every Nontrivial Cut — Cut isometries for finite qubit registers put the GHZ state in balanced Schmidt form for every nontrivial cut, so its fidelity with mixtures of products across such cuts is at most 1/2. -/

set_option linter.style.longLine false

open scoped BigOperators TensorProduct

namespace PhysProof.GHZBipartitionMap

abbrev Register (n : ℕ) := EuclideanSpace ℂ (Fin n → Bool)
abbrev LeftAssignment {n : ℕ} (S : Finset (Fin n)) := ({i // i ∈ S} → Bool)
abbrev RightAssignment {n : ℕ} (S : Finset (Fin n)) := ({i // i ∉ S} → Bool)
abbrev LeftSpace {n : ℕ} (S : Finset (Fin n)) := EuclideanSpace ℂ (LeftAssignment S)
abbrev RightSpace {n : ℕ} (S : Finset (Fin n)) := EuclideanSpace ℂ (RightAssignment S)

def NontrivialCut (n : ℕ) := {S : Finset (Fin n) // S.Nonempty ∧ ∃ i, i ∉ S}

def assignmentSplit {n : ℕ} (S : Finset (Fin n)) :
    (Fin n → Bool) ≃ LeftAssignment S × RightAssignment S :=
  Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => Bool)

noncomputable def cutIsometry {n : ℕ} (S : Finset (Fin n)) :
    Register n ≃ₗᵢ[ℂ] LeftSpace S ⊗[ℂ] RightSpace S :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (assignmentSplit S)).trans
    ((EuclideanSpace.basisFun (LeftAssignment S) ℂ).tensorProduct
      (EuclideanSpace.basisFun (RightAssignment S) ℂ)).repr.symm

theorem cutIsometry_basis {n : ℕ} (S : Finset (Fin n)) (z : Fin n → Bool) :
    cutIsometry S (EuclideanSpace.basisFun (Fin n → Bool) ℂ z) =
      EuclideanSpace.basisFun (LeftAssignment S) ℂ (fun i => z i) ⊗ₜ[ℂ]
      EuclideanSpace.basisFun (RightAssignment S) ℂ (fun i => z i) := by
  classical
  rw [cutIsometry, LinearIsometryEquiv.trans_apply, EuclideanSpace.basisFun_apply,
    LinearIsometryEquiv.piLpCongrLeft_single]
  exact (OrthonormalBasis.repr_symm_single _ _).trans
    (OrthonormalBasis.tensorProduct_apply _ _ _ _)

def branchBit (i : Fin 2) : Bool := decide (i = 1)

theorem branchBit_injective : Function.Injective branchBit := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [branchBit]

noncomputable def branches (α : Type*) [Fintype α] [DecidableEq α] :
    Fin 2 → EuclideanSpace ℂ (α → Bool) :=
  fun i => EuclideanSpace.basisFun (α → Bool) ℂ (fun _ => branchBit i)

theorem branches_orthonormal (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] :
    Orthonormal ℂ (branches α) := by
  classical
  apply (EuclideanSpace.basisFun (α → Bool) ℂ).orthonormal.comp
  intro i j h
  apply branchBit_injective
  exact congrFun h (Classical.choice (inferInstance : Nonempty α))

noncomputable def ghz (n : ℕ) : Register n :=
  ∑ i : Fin 2, GHZFidelityWitness.halfAmplitude • branches (Fin n) i

theorem ghz_norm {n : ℕ} (hn : 0 < n) : ‖ghz n‖ = 1 := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hs : ‖ghz n‖ ^ 2 = 1 := by
    rw [ghz, GHZFidelityWitness.orthonormal_sum_norm_sq _ _ (branches_orthonormal (Fin n))]
    norm_num [GHZFidelityWitness.halfAmplitude_norm_sq]
  nlinarith [norm_nonneg (ghz n)]

theorem cutIsometry_ghz {n : ℕ} (S : Finset (Fin n)) :
    cutIsometry S (ghz n) = GHZFidelityWitness.balancedTarget
      (branches {i // i ∈ S}) (branches {i // i ∉ S}) := by
  simp only [ghz, map_sum, map_smul, branches, cutIsometry_basis,
    GHZFidelityWitness.balancedTarget, GHZFidelityWitness.schmidtState]

theorem left_branches_orthonormal {n : ℕ} (S : NontrivialCut n) :
    Orthonormal ℂ (branches {i // i ∈ S.val}) := by
  obtain ⟨i, hi⟩ := S.property.1
  haveI : Nonempty {i // i ∈ S.val} := ⟨⟨i, hi⟩⟩
  exact branches_orthonormal _

theorem right_branches_orthonormal {n : ℕ} (S : NontrivialCut n) :
    Orthonormal ℂ (branches {i // i ∉ S.val}) := by
  obtain ⟨i, hi⟩ := S.property.2
  haveI : Nonempty {i // i ∉ S.val} := ⟨⟨i, hi⟩⟩
  exact branches_orthonormal _

noncomputable def cutProduct {n : ℕ} (S : Finset (Fin n))
    (x : LeftSpace S) (y : RightSpace S) : Register n :=
  (cutIsometry S).symm (x ⊗ₜ[ℂ] y)

theorem cutProduct_norm {n : ℕ} (S : Finset (Fin n))
    (x : LeftSpace S) (y : RightSpace S) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖cutProduct S x y‖ = 1 := by
  simp [cutProduct, TensorProduct.norm_tmul, hx, hy]

theorem ghz_product_ensemble_fidelity_le {n : ℕ} {J : Type*} [Fintype J]
    (cuts : J → NontrivialCut n) (weight : J → ℝ)
    (x : ∀ j, LeftSpace (cuts j).val) (y : ∀ j, RightSpace (cuts j).val)
    (hweight : ∀ j, 0 ≤ weight j) (hsum : ∑ j, weight j = 1)
    (hx : ∀ j, ‖x j‖ = 1) (hy : ∀ j, ‖y j‖ = 1) :
    GHZFidelityWitness.ensembleFidelity (ghz n) weight
      (fun j => cutProduct (cuts j).val (x j) (y j)) ≤ 1 / 2 := by
  apply GHZFidelityWitness.finite_biseparable_fidelity_le
    (fun j => LeftSpace (cuts j).val) (fun j => RightSpace (cuts j).val)
    (ghz n) weight _ (fun j => (cutIsometry (cuts j).val).toLinearIsometry)
    (fun _ => fun _ : Fin 2 => GHZFidelityWitness.halfAmplitude)
    (fun j => branches {i // i ∈ (cuts j).val})
    (fun j => branches {i // i ∉ (cuts j).val}) x y hweight hsum
    (fun j => left_branches_orthonormal (cuts j))
    (fun j => right_branches_orthonormal (cuts j)) hx hy
  · intro j
    exact cutIsometry_ghz (cuts j).val
  · intro j
    exact (cutIsometry (cuts j).val).apply_symm_apply _
  · norm_num
  · intro j i
    exact le_of_eq GHZFidelityWitness.halfAmplitude_norm_sq

theorem branches_norm (α : Type*) [Fintype α] [DecidableEq α] (i : Fin 2) :
    ‖branches α i‖ = 1 :=
  (EuclideanSpace.basisFun (α → Bool) ℂ).orthonormal.norm_eq_one _

theorem cutProduct_branch {n : ℕ} (S : Finset (Fin n)) (i : Fin 2) :
    cutProduct S (branches {j // j ∈ S} i) (branches {j // j ∉ S} i) =
      branches (Fin n) i := by
  apply (cutIsometry S).injective
  rw [cutProduct, LinearIsometryEquiv.apply_symm_apply]
  exact (cutIsometry_basis S (fun _ => branchBit i)).symm

theorem ghz_branch_fidelity {n : ℕ} (S : NontrivialCut n) (i : Fin 2) :
    GHZFidelityWitness.pureFidelity (ghz n) (branches (Fin n) i) = 1 / 2 := by
  have hi := (cutIsometry S.val).inner_map_map (ghz n) (branches (Fin n) i)
  unfold GHZFidelityWitness.pureFidelity
  rw [← hi, cutIsometry_ghz]
  change ‖inner ℂ (GHZFidelityWitness.balancedTarget _ _)
    (cutIsometry S.val (EuclideanSpace.basisFun (Fin n → Bool) ℂ (fun _ => branchBit i)))‖ ^ 2 = _
  rw [cutIsometry_basis]
  exact (GHZFidelityWitness.schmidt_basis_fidelity _ _ _
    (left_branches_orthonormal S) (right_branches_orthonormal S) i).trans
    GHZFidelityWitness.halfAmplitude_norm_sq

def singletonCut (i : Fin 3) : NontrivialCut 3 :=
  ⟨{i}, by
    constructor
    · exact ⟨i, by simp⟩
    · fin_cases i
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩⟩

def exampleCuts : Fin 2 → NontrivialCut 3 := ![singletonCut 0, singletonCut 1]

theorem exampleCuts_different : (exampleCuts 0).val ≠ (exampleCuts 1).val := by decide

theorem three_qubit_mixture_saturates :
    (∑ _j : Fin 2, (1 : ℝ) / 2) = 1 ∧ (0 : ℝ) ≤ 1 / 2 ∧
    (∀ j : Fin 2, ‖branches {i // i ∈ (exampleCuts j).val} j‖ = 1 ∧
      ‖branches {i // i ∉ (exampleCuts j).val} j‖ = 1) ∧
    GHZFidelityWitness.ensembleFidelity (ghz 3) (fun _ : Fin 2 => (1 : ℝ) / 2)
      (fun j => cutProduct (exampleCuts j).val
        (branches {i // i ∈ (exampleCuts j).val} j)
        (branches {i // i ∉ (exampleCuts j).val} j)) = 1 / 2 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · intro j
    exact ⟨branches_norm _ _, branches_norm _ _⟩
  · unfold GHZFidelityWitness.ensembleFidelity
    simp only [cutProduct_branch, ghz_branch_fidelity (singletonCut 0)]
    norm_num

theorem three_qubit_self_fidelity :
    GHZFidelityWitness.pureFidelity (ghz 3) (ghz 3) = 1 := by
  simp [GHZFidelityWitness.pureFidelity, inner_self_eq_norm_sq_to_K,
    ghz_norm (show 0 < 3 by norm_num)]

theorem ghz_cut_product_fidelity_le {n : ℕ} (S : NontrivialCut n)
    (x : LeftSpace S.val) (y : RightSpace S.val) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    GHZFidelityWitness.pureFidelity (ghz n) (cutProduct S.val x y) ≤ 1 / 2 := by
  have h := ghz_product_ensemble_fidelity_le (fun _ : Unit => S) (fun _ => 1)
    (fun _ => x) (fun _ => y) (fun _ => by norm_num) (by simp)
    (fun _ => hx) (fun _ => hy)
  simpa [GHZFidelityWitness.ensembleFidelity] using h

theorem three_qubit_not_product (S : NontrivialCut 3) :
    ¬ ∃ (x : LeftSpace S.val) (y : RightSpace S.val),
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ghz 3 = cutProduct S.val x y := by
  rintro ⟨x, y, hx, hy, heq⟩
  have h := ghz_cut_product_fidelity_le S x y hx hy
  rw [← heq, three_qubit_self_fidelity] at h
  norm_num at h

theorem empty_side_branches_coincide (n : ℕ) :
    branches {i : Fin n // i ∈ (∅ : Finset (Fin n))} 0 =
      branches {i : Fin n // i ∈ (∅ : Finset (Fin n))} 1 := by
  unfold branches
  apply congrArg (fun f => EuclideanSpace.basisFun
    ({i : Fin n // i ∈ (∅ : Finset (Fin n))} → Bool) ℂ f)
  funext i
  exact False.elim (Finset.notMem_empty i.val i.property)

theorem empty_cut_product_control :
    ∃ (x : LeftSpace (∅ : Finset (Fin 3))) (y : RightSpace (∅ : Finset (Fin 3))),
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ghz 3 = cutProduct ∅ x y ∧
      GHZFidelityWitness.pureFidelity (ghz 3) (cutProduct ∅ x y) = 1 := by
  let x := branches {i : Fin 3 // i ∈ (∅ : Finset (Fin 3))} 0
  let y := ∑ j : Fin 2, GHZFidelityWitness.halfAmplitude •
    branches {i : Fin 3 // i ∉ (∅ : Finset (Fin 3))} j
  haveI : Nonempty {i : Fin 3 // i ∉ (∅ : Finset (Fin 3))} := ⟨⟨0, by simp⟩⟩
  have hy : ‖y‖ = 1 := by
    have hs : ‖y‖ ^ 2 = 1 := by
      dsimp [y]
      rw [GHZFidelityWitness.orthonormal_sum_norm_sq _ _ (branches_orthonormal _)]
      norm_num [GHZFidelityWitness.halfAmplitude_norm_sq]
    nlinarith [norm_nonneg y]
  have heq : ghz 3 = cutProduct ∅ x y := by
    apply (cutIsometry ∅).injective
    rw [cutProduct, LinearIsometryEquiv.apply_symm_apply, cutIsometry_ghz]
    simp only [GHZFidelityWitness.balancedTarget, GHZFidelityWitness.schmidtState,
      Fin.sum_univ_two, x, y, TensorProduct.tmul_add, TensorProduct.tmul_smul]
    rw [empty_side_branches_coincide]
  refine ⟨x, y, branches_norm _ _, hy, heq, ?_⟩
  rw [← heq]
  exact three_qubit_self_fidelity

example : ¬ (∅ : Finset (Fin 3)).Nonempty := by simp
example : ‖ghz 3‖ = 1 := ghz_norm (by norm_num)
example : (exampleCuts 0).val ≠ (exampleCuts 1).val := exampleCuts_different
example : ¬ ∃ (x : LeftSpace (singletonCut 0).val) (y : RightSpace (singletonCut 0).val),
    ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ghz 3 = cutProduct (singletonCut 0).val x y :=
  three_qubit_not_product (singletonCut 0)

assert_pure_kernel cutIsometry_basis
assert_pure_kernel branchBit_injective
assert_pure_kernel branches_orthonormal
assert_pure_kernel ghz_norm
assert_pure_kernel cutIsometry_ghz
assert_pure_kernel left_branches_orthonormal
assert_pure_kernel right_branches_orthonormal
assert_pure_kernel cutProduct_norm
assert_pure_kernel ghz_product_ensemble_fidelity_le

assert_pure_kernel branches_norm
assert_pure_kernel cutProduct_branch
assert_pure_kernel ghz_branch_fidelity
assert_pure_kernel exampleCuts_different
assert_pure_kernel three_qubit_mixture_saturates
assert_pure_kernel three_qubit_self_fidelity
assert_pure_kernel ghz_cut_product_fidelity_le
assert_pure_kernel three_qubit_not_product
assert_pure_kernel empty_side_branches_coincide
assert_pure_kernel empty_cut_product_control

end PhysProof.GHZBipartitionMap
