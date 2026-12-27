import PhysProof.Targets.Grid.GridThreeBoxClusterCoherentPair

/-! An actual decoder for the fixed cluster code on FGH — The coherent plus/minus vectors encode the logical computational basis. -/

noncomputable section
open scoped BigOperators ComplexOrder Matrix
open Kronecker
namespace PhysProof.GridAreaLaw
open GridQuantumState

private abbrev S : Finset (Vertex 3) := {(1, 2), (1, 1), (0, 1)}
private abbrev Triple := Fin 2 × (Fin 2 × Fin 2)
private abbrev c := threeBoxClusterConfiguration
private abbrev b (i : Fin 4) := productGround (c i)
private def r : ℂ := (Real.sqrt (1 / 2 : ℝ) : ℂ)

def threeBoxClusterLogicalState (ψ : Ket (Fin 2)) : State 3 2 :=
  ψ.vec 0 • threeBoxClusterCoherentPlus + ψ.vec 1 • threeBoxClusterCoherentMinus

theorem threeBoxClusterLogicalState_norm (ψ : Ket (Fin 2)) :
    ‖threeBoxClusterLogicalState ψ‖ = 1 := by
  have hz : inner ℂ (ψ.vec 0 • threeBoxClusterCoherentPlus)
      (ψ.vec 1 • threeBoxClusterCoherentMinus) = 0 := by
    simp [inner_smul_left, inner_smul_right, threeBoxClusterCoherent_norm_orthogonal.2.2]
  have hs : ‖threeBoxClusterLogicalState ψ‖ ^ 2 = 1 := by
    rw [threeBoxClusterLogicalState, norm_add_sq (𝕜 := ℂ), hz]
    simpa [norm_smul, threeBoxClusterCoherent_norm_orthogonal.1,
      threeBoxClusterCoherent_norm_orthogonal.2.1, Fin.sum_univ_two] using ψ.normalized'
  nlinarith [norm_nonneg (threeBoxClusterLogicalState ψ)]

private def tripleCoords : RegionConfiguration 2 S ≃ Triple where
  toFun x := (x ⟨(1, 2), by decide⟩,
    (x ⟨(1, 1), by decide⟩, x ⟨(0, 1), by decide⟩))
  invFun x := fun v => if v.val = (1, 2) then x.1
    else if v.val = (1, 1) then x.2.1 else x.2.2
  left_inv x := by
    funext ⟨v, hv⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> simp
  right_inv x := by simp

private def decodingUnitary : Matrix.unitaryGroup Triple ℂ :=
  Qubit.controllize ⟨Qubit.X.val ⊗ₖ Qubit.Z.val,
    Matrix.kronecker_mem_unitary Qubit.X.property Qubit.Z.property⟩

def threeBoxClusterDecoder :
    CPTPMap (RegionConfiguration 2 ({(1, 2), (1, 1), (0, 1)} : Finset (Vertex 3)))
      (Fin 2) :=
  CPTPMap.traceRight ∘ₘ CPTPMap.ofUnitary decodingUnitary ∘ₘ CPTPMap.ofEquiv tripleCoords

private theorem coherent_superposition :
    threeBoxClusterCoherentPlus = r • (b 0 + b 1) ∧
      threeBoxClusterCoherentMinus = r • (b 2 - b 3) :=
  threeBoxClusterCoherent_eq_superposition

private def amplitude (ψ : Ket (Fin 2)) : Fin 4 → ℂ :=
  ![r * ψ.vec 0, r * ψ.vec 0, r * ψ.vec 1, -(r * ψ.vec 1)]

private theorem logical_apply (ψ : Ket (Fin 2)) (x : Configuration 3 2) :
    threeBoxClusterLogicalState ψ x =
      ∑ i : Fin 4, amplitude ψ i * (if x = c i then (1 : ℂ) else 0) := by
  rw [threeBoxClusterLogicalState, coherent_superposition.1, coherent_superposition.2]
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    b, productGround, PiLp.single_apply, Fin.sum_univ_four, amplitude,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three]
  simp only [Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Matrix.cons_val_succ, Matrix.cons_val_zero]
  split_ifs <;> ring

private def regionBranch (A : Finset (Vertex 3)) (i : Fin 4) :
    RegionConfiguration 2 A := fun v => c i v.val

private def exterior (i : Fin 2) : RegionConfiguration 2 Sᶜ :=
  fun v => if v.val = (0, 0) then i else 0

private def lastBit : Fin 4 → Fin 2 := ![0, 1, 0, 1]
private def localBranch : Fin 4 → Triple :=
  ![(0, (0, 0)), (0, (0, 1)), (1, (1, 0)), (1, (1, 1))]

private theorem localBranch_eq (i : Fin 4) :
    tripleCoords (regionBranch S i) = localBranch i := by
  fin_cases i <;> rfl

private theorem exterior_eq (i : Fin 4) :
    regionBranch Sᶜ i = exterior (lastBit i) := by
  fin_cases i <;> decide

private theorem exterior_injective : Function.Injective exterior := by
  intro i j h
  have he := congrFun h ⟨(0, 0), by decide⟩
  simpa [exterior] using he

private def columns {α ι : Type*} [DecidableEq α] (f : ι → α) : Matrix α ι ℂ :=
  fun x i => if x = f i then 1 else 0

private theorem columns_isometry {α ι : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq ι] (f : ι → α) (hf : Function.Injective f) :
    (columns f)ᴴ * columns f = 1 := by
  ext i j
  simp [columns, Matrix.mul_apply, Matrix.conjTranspose_apply, hf.eq_iff,
    Matrix.one_apply, eq_comm]

private theorem columns_comp {α ι κ : Type*} [Fintype ι] [DecidableEq α]
    [DecidableEq ι] (f : ι → α) (g : κ → ι) :
    columns f * columns g = columns (f ∘ g) := by
  ext x j
  simp [columns, Matrix.mul_apply, mul_ite]

private def smallCoefficient (ψ : Ket (Fin 2)) : Matrix Triple (Fin 2) ℂ :=
  columns localBranch * Matrix.diagonal (amplitude ψ) * (columns lastBit)ᴴ

private theorem coefficient_factor (ψ : Ket (Fin 2)) :
    (coefficientMatrix (threeBoxClusterLogicalState ψ) S).submatrix tripleCoords.symm id =
      smallCoefficient ψ * (columns exterior)ᴴ := by
  have he : columns (regionBranch Sᶜ) = columns exterior * columns lastBit := by
    rw [columns_comp]
    congr 1
    funext i
    exact exterior_eq i
  have hc :
      (coefficientMatrix (threeBoxClusterLogicalState ψ) S).submatrix tripleCoords.symm id =
        columns localBranch * Matrix.diagonal (amplitude ψ) * (columns (regionBranch Sᶜ))ᴴ := by
    ext x z
    have hj (i : Fin 4) : joinConfigurations S (tripleCoords.symm x) z = c i ↔
        x = localBranch i ∧ z = regionBranch Sᶜ i := by
      change configurationEquiv S (tripleCoords.symm x, z) = c i ↔ _
      rw [← (configurationEquiv S).eq_symm_apply]
      constructor
      · intro h
        refine ⟨?_, congrArg Prod.snd h⟩
        have hh := congrArg tripleCoords (congrArg Prod.fst h)
        change tripleCoords (tripleCoords.symm x) = tripleCoords (regionBranch S i) at hh
        simpa only [Equiv.apply_symm_apply, localBranch_eq] using hh
      · rintro ⟨hx, hz⟩
        apply Prod.ext
        · apply tripleCoords.injective
          change tripleCoords (tripleCoords.symm x) = tripleCoords (regionBranch S i)
          simpa only [Equiv.apply_symm_apply, localBranch_eq] using hx
        · exact hz
    change threeBoxClusterLogicalState ψ (joinConfigurations S (tripleCoords.symm x) z) = _
    rw [logical_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, hj]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hx : x = localBranch i <;> by_cases hz : z = regionBranch Sᶜ i <;>
      simp [columns, hx, hz]
  rw [hc, he, Matrix.conjTranspose_mul]
  simp only [smallCoefficient, Matrix.mul_assoc]

private theorem retained_matrix (ψ : Ket (Fin 2)) :
    ((reducedMState (threeBoxClusterLogicalState ψ) (threeBoxClusterLogicalState_norm ψ) S).relabel
      tripleCoords.symm).m = smallCoefficient ψ * (smallCoefficient ψ)ᴴ := by
  change
    ((coefficientMatrix (threeBoxClusterLogicalState ψ) S).submatrix tripleCoords.symm id) *
      ((coefficientMatrix (threeBoxClusterLogicalState ψ) S).submatrix tripleCoords.symm id)ᴴ = _
  rw [coefficient_factor, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc
    _ = smallCoefficient ψ * ((columns exterior)ᴴ * columns exterior) *
        (smallCoefficient ψ)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [columns_isometry exterior exterior_injective, Matrix.mul_one]

private def decodedCoefficient (ψ : Ket (Fin 2)) : Matrix Triple (Fin 2) ℂ :=
  fun x j => if x.2.1 = 0 ∧ x.2.2 = j then r * ψ.vec x.1 else 0

private theorem unitary_small (ψ : Ket (Fin 2)) :
    decodingUnitary.val * smallCoefficient ψ = decodedCoefficient ψ := by
  ext ⟨a, g, h⟩ j
  fin_cases a <;> fin_cases g <;> fin_cases h <;> fin_cases j <;>
    norm_num [decodingUnitary, Qubit.controllize, Qubit.X, Qubit.Z,
      smallCoefficient, columns, localBranch, lastBit, amplitude, decodedCoefficient,
      Matrix.mul_apply, Matrix.mul_diagonal, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four,
      Matrix.kroneckerMap_apply]

private def auxiliary : MState (Fin 2 × Fin 2) :=
  (MState.pure (Ket.basis 0)).prod (MState.uniform : MState (Fin 2))

private theorem decoded_gram (ψ : Ket (Fin 2)) :
    decodedCoefficient ψ * (decodedCoefficient ψ)ᴴ = ((MState.pure ψ).prod auxiliary).m := by
  have hs : (starRingEnd ℂ) r = r := by exact Complex.conj_ofReal _
  have hr : r * r = (1 / 2 : ℂ) := by
    rw [r, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hp (i j : Fin 2) : (MState.pure (Ket.basis 0)).m i j =
      if i = 0 ∧ j = 0 then 1 else 0 := by
    rw [MState.pure_apply]
    fin_cases i <;> fin_cases j <;> norm_num [Ket.apply, Ket.basis]
  have hu (i j : Fin 2) : (MState.uniform : MState (Fin 2)).m i j =
      if i = j then (1 / 2 : ℂ) else 0 := by
    fin_cases i <;> fin_cases j <;>
      norm_num [MState.uniform, MState.ofClassical, MState.m,
        HermitianMat.diagonal, ProbDistribution.uniform_def]
  ext ⟨a, g, h⟩ ⟨a', g', h'⟩
  change _ = (ψ.vec a * star (ψ.vec a')) *
    (((MState.pure (Ket.basis 0)).m g g') * (MState.uniform : MState (Fin 2)).m h h')
  rw [hp, hu]
  fin_cases g <;> fin_cases g' <;> fin_cases h <;> fin_cases h' <;>
    simp only [decodedCoefficient, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq,
      and_self, and_false, false_and, true_and, and_true, ite_true, ite_false,
      map_mul, hs, map_zero, mul_zero, zero_mul, add_zero, zero_add, one_mul,
      RCLike.star_def, one_div]
  all_goals calc
    _ = (r * r) * (ψ.vec a * (starRingEnd ℂ) (ψ.vec a')) := by ring
    _ = _ := by rw [hr]; ring

private theorem ofEquiv_apply_m (ρ : MState (RegionConfiguration 2 S)) :
    (CPTPMap.ofEquiv tripleCoords ρ).m = (ρ.relabel tripleCoords.symm).m := by
  ext i j
  change (Matrix.of (fun r s => if tripleCoords s = r then (1 : ℂ) else 0) * ρ.m *
    (Matrix.of (fun r s => if tripleCoords s = r then (1 : ℂ) else 0))ᴴ) i j =
    ρ.m (tripleCoords.symm i) (tripleCoords.symm j)
  have h1 : ∀ (a : RegionConfiguration 2 S) (k : Triple),
      tripleCoords a = k ↔ a = tripleCoords.symm k :=
    fun a k => Equiv.apply_eq_iff_eq_symm_apply tripleCoords
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, h1]
  simp

theorem cptpMap_traceRight_apply {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] (ρ : MState (d₁ × d₂)) :
    (CPTPMap.traceRight (d₁ := d₁) (d₂ := d₂)) ρ = ρ.traceRight := by
  apply MState.ext_m
  ext i j
  change (∑ k : d₂,
    Matrix.of (fun (r : d₁) (p : d₁ × d₂) => if p.1 = r ∧ p.2 = k then (1 : ℂ) else 0) * ρ.m *
      (Matrix.of (fun (r : d₁) (p : d₁ × d₂) => if p.1 = r ∧ p.2 = k then (1 : ℂ) else 0))ᴴ) i j =
    ∑ k : d₂, ρ.m (i, k) (j, k)
  rw [Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type]
  simp [ite_and, apply_ite]

theorem cptpMap_ofEquiv_apply_relabel {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (e : a ≃ b) (ρ : MState a) :
    CPTPMap.ofEquiv e ρ = ρ.relabel e.symm := by
  apply MState.ext_m
  ext i j
  change (Matrix.of (fun r s => if e s = r then (1 : ℂ) else 0) * ρ.m *
    (Matrix.of (fun r s => if e s = r then (1 : ℂ) else 0))ᴴ) i j =
    ρ.m (e.symm i) (e.symm j)
  have h1 : ∀ (x : a) (k : b), e x = k ↔ x = e.symm k := fun x k => (e.eq_symm_apply).symm
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, h1]
  simp

private theorem decoded_state (ψ : Ket (Fin 2)) :
    CPTPMap.ofUnitary decodingUnitary
      (CPTPMap.ofEquiv tripleCoords
        (reducedMState (threeBoxClusterLogicalState ψ) (threeBoxClusterLogicalState_norm ψ) S)) =
      (MState.pure ψ).prod auxiliary := by
  apply MState.ext_m
  change decodingUnitary.val *
    (CPTPMap.ofEquiv tripleCoords
      (reducedMState (threeBoxClusterLogicalState ψ) (threeBoxClusterLogicalState_norm ψ) S)).m *
    decodingUnitary.valᴴ = _
  rw [ofEquiv_apply_m, retained_matrix]
  calc
    _ = (decodingUnitary.val * smallCoefficient ψ) *
        (decodingUnitary.val * smallCoefficient ψ)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [unitary_small, decoded_gram]

theorem threeBoxClusterDecoder_recovers (ψ : Ket (Fin 2)) :
    threeBoxClusterDecoder
      (reducedMState (threeBoxClusterLogicalState ψ) (threeBoxClusterLogicalState_norm ψ)
        ({(1, 2), (1, 1), (0, 1)} : Finset (Vertex 3))) = MState.pure ψ := by
  rw [threeBoxClusterDecoder, CPTPMap.compose_eq, CPTPMap.compose_eq, decoded_state,
    cptpMap_traceRight_apply, MState.traceRight_prod_eq]

private def phaseKet (z : ℂ) (hz : ‖z‖ = 1) : Ket (Fin 2) where
  vec := ![r, r * z]
  normalized' := by
    have hr : ‖r‖ ^ 2 = (1 / 2 : ℝ) := by
      simp [r, Complex.norm_real, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt]
    norm_num [Fin.sum_univ_two, norm_mul, hz, hr]

example : threeBoxClusterLogicalState (Ket.basis 0) = threeBoxClusterCoherentPlus ∧
    threeBoxClusterLogicalState (Ket.basis 1) = threeBoxClusterCoherentMinus ∧
    ∀ i : Fin 2, threeBoxClusterDecoder
      (reducedMState (threeBoxClusterLogicalState (Ket.basis i))
        (threeBoxClusterLogicalState_norm (Ket.basis i)) S) = MState.pure (Ket.basis i) := by
  exact ⟨by simp [threeBoxClusterLogicalState, Ket.basis],
    by simp [threeBoxClusterLogicalState, Ket.basis], fun i => threeBoxClusterDecoder_recovers _⟩

example : threeBoxClusterDecoder
    (reducedMState (threeBoxClusterLogicalState (phaseKet Complex.I (by simp)))
      (threeBoxClusterLogicalState_norm _) S) = MState.pure (phaseKet Complex.I (by simp)) :=
  threeBoxClusterDecoder_recovers _

example :
    threeBoxClusterLogicalState (phaseKet 1 (by simp)) = threeBoxClusterState ∧
    threeBoxClusterLogicalState (phaseKet (-1) (by simp)) = threeBoxClusterPartner ∧
    threeBoxClusterDecoder (reducedMState threeBoxClusterState threeBoxClusterState_norm S) =
      MState.pure (phaseKet 1 (by simp)) ∧
    threeBoxClusterDecoder (reducedMState threeBoxClusterPartner
      threeBoxClusterPartner_norm_orthogonal.1 S) = MState.pure (phaseKet (-1) (by simp)) := by
  have hr : r * r = (1 / 2 : ℂ) := by
    rw [r, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hp : threeBoxClusterLogicalState (phaseKet 1 (by simp)) = threeBoxClusterState := by
    simp only [threeBoxClusterLogicalState, phaseKet, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one]
    rw [threeBoxClusterCoherentPlus, threeBoxClusterCoherentMinus]
    change r • (r • (threeBoxClusterState + threeBoxClusterPartner)) +
      r • (r • (threeBoxClusterState - threeBoxClusterPartner)) = _
    simp only [smul_add, smul_sub, smul_smul, hr]
    module
  have hm : threeBoxClusterLogicalState (phaseKet (-1) (by simp)) = threeBoxClusterPartner := by
    simp only [threeBoxClusterLogicalState, phaseKet, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_neg_one]
    rw [threeBoxClusterCoherentPlus, threeBoxClusterCoherentMinus]
    change r • (r • (threeBoxClusterState + threeBoxClusterPartner)) +
      (-r) • (r • (threeBoxClusterState - threeBoxClusterPartner)) = _
    simp only [smul_add, smul_sub, smul_smul, neg_mul, hr]
    module
  refine ⟨hp, hm, ?_, ?_⟩
  · simpa only [hp] using threeBoxClusterDecoder_recovers (phaseKet 1 (by simp))
  · simpa only [hm] using threeBoxClusterDecoder_recovers (phaseKet (-1) (by simp))

example (ψ : Ket (Fin 2)) :
    CPTPMap.ofUnitary decodingUnitary
      (CPTPMap.ofEquiv tripleCoords
        (reducedMState (threeBoxClusterLogicalState ψ) (threeBoxClusterLogicalState_norm ψ) S)) =
      (MState.pure ψ).prod
        ((MState.pure (Ket.basis 0)).prod (MState.uniform : MState (Fin 2))) :=
  decoded_state ψ

assert_pure_kernel threeBoxClusterLogicalState
assert_pure_kernel threeBoxClusterLogicalState_norm
assert_pure_kernel threeBoxClusterDecoder
assert_pure_kernel threeBoxClusterDecoder_recovers
end PhysProof.GridAreaLaw
