import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import PhysProof.Foundations.QuantumDarwinism.DensityOperator
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Einselection — Environment-induced superselection — out of infinitely many ways to describe a quantum system. -/

open scoped TensorProduct

namespace PhysProof

namespace QuantumDarwinism

variable {H_S H_E : Type*}
  [NormedAddCommGroup H_S] [InnerProductSpace ℂ H_S] [FiniteDimensional ℂ H_S]
  [NormedAddCommGroup H_E] [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E]

structure PointerObservable (H_S H_E : Type*)
    [NormedAddCommGroup H_S] [InnerProductSpace ℂ H_S] [FiniteDimensional ℂ H_S]
    [NormedAddCommGroup H_E] [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E] where
  obs : H_S →ₗ[ℂ] H_S
  H_int : (H_S ⊗[ℂ] H_E) →ₗ[ℂ] (H_S ⊗[ℂ] H_E)
  obs_hermitian : ∀ (φ ψ : H_S), @inner ℂ H_S _ φ (obs ψ) = @inner ℂ H_S _ (obs φ) ψ
  commutes : (obs.rTensor H_E).comp H_int = H_int.comp (obs.rTensor H_E)

structure PureDecoherenceModel (d : ℕ) (H_S H_E : Type*)
    [NormedAddCommGroup H_S] [InnerProductSpace ℂ H_S] [FiniteDimensional ℂ H_S]
    [NormedAddCommGroup H_E] [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E] where
  pointer_states : Fin d → H_S
  hortho : Orthonormal ℂ pointer_states
  env_init : H_E
  henv_norm : ‖env_init‖ = 1
  amplitudes : Fin d → ℂ
  hnorm : ∑ i, ‖amplitudes i‖ ^ 2 = 1
  env_evolved : ℕ → Fin d → H_E
  henv_evolved_norm : ∀ t i, ‖env_evolved t i‖ = 1

def trivialPureDecoherenceModel (s : H_S) (hs : ‖s‖ = 1) (e : H_E) (he : ‖e‖ = 1) :
    PureDecoherenceModel 1 H_S H_E where
  pointer_states := fun _ => s
  hortho := ⟨fun _ => hs, Subsingleton.pairwise⟩
  env_init := e
  henv_norm := he
  amplitudes := fun _ => 1
  hnorm := by simp
  env_evolved := fun _ _ => e
  henv_evolved_norm := fun _ _ => he

theorem pureDecoherenceModel_nonempty : Nonempty (PureDecoherenceModel 1 ℂ ℂ) :=
  ⟨trivialPureDecoherenceModel (1 : ℂ) norm_one (1 : ℂ) norm_one⟩

assert_no_sorry pureDecoherenceModel_nonempty
assert_pure_kernel pureDecoherenceModel_nonempty

def PureDecoherenceModel.HasDecoherence {d : ℕ}
    (model : PureDecoherenceModel d H_S H_E) : Prop :=
  ∀ (i j : Fin d), i ≠ j →
    Filter.Tendsto
      (fun t => @inner ℂ _ _ (model.env_evolved t i) (model.env_evolved t j))
      Filter.atTop (nhds 0)

theorem einselection {d : ℕ} (model : PureDecoherenceModel d H_S H_E)
    (hdecohere : model.HasDecoherence) :
    ∀ (i j : Fin d), i ≠ j →
      Filter.Tendsto
        (fun t => model.amplitudes i * starRingEnd ℂ (model.amplitudes j) *
          @inner ℂ _ _ (model.env_evolved t j) (model.env_evolved t i))
        Filter.atTop (nhds 0) := by
  intro i j hij
  have h_inner_tends : Filter.Tendsto
      (fun t => @inner ℂ _ _ (model.env_evolved t j) (model.env_evolved t i))
      Filter.atTop (nhds 0) :=
    hdecohere j i (Ne.symm hij)
  have h_prod := Filter.Tendsto.mul
    (f := fun _ => model.amplitudes i * starRingEnd ℂ (model.amplitudes j))
    (g := fun t => @inner ℂ _ _ (model.env_evolved t j) (model.env_evolved t i))
    tendsto_const_nhds h_inner_tends
  simp [mul_zero] at h_prod
  exact h_prod

theorem no_broadcast_superposition
    (s : Fin 2 → H_S) (hs : Orthonormal ℂ s)
    (E₀ : H_E) (hE₀ : ‖E₀‖ = 1)
    (E_copy : Fin 2 → H_E)
    (hE_ortho : @inner ℂ _ _ (E_copy 0) (E_copy 1) = 0)
    (hE_norm : ∀ i, ‖E_copy i‖ = 1)
    (U : (H_S ⊗[ℂ] H_E) ≃ₗᵢ[ℂ] (H_S ⊗[ℂ] H_E))
    (hbroadcast : ∀ i : Fin 2,
      U (s i ⊗ₜ[ℂ] E₀) = s i ⊗ₜ[ℂ] E_copy i)
    (α β : ℂ) (hα : α ≠ 0) (hβ : β ≠ 0)
    (_hαβ : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    ¬ ∃ f : H_E,
      U ((α • s 0 + β • s 1) ⊗ₜ[ℂ] E₀) = (α • s 0 + β • s 1) ⊗ₜ[ℂ] f := by
  intro ⟨f, hf⟩
  have hs00 : @inner ℂ H_S _ (s 0) (s 0) = 1 :=
    inner_self_eq_one_of_norm_eq_one (hs.norm_eq_one 0)
  have hs11 : @inner ℂ H_S _ (s 1) (s 1) = 1 :=
    inner_self_eq_one_of_norm_eq_one (hs.norm_eq_one 1)
  have hs01 : @inner ℂ H_S _ (s 0) (s 1) = 0 :=
    hs.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)
  have hs10 : @inner ℂ H_S _ (s 1) (s 0) = 0 :=
    hs.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0)
  have hE00 : @inner ℂ H_E _ (E_copy 0) (E_copy 0) = 1 :=
    inner_self_eq_one_of_norm_eq_one (hE_norm 0)
  have hE11 : @inner ℂ H_E _ (E_copy 1) (E_copy 1) = 1 :=
    inner_self_eq_one_of_norm_eq_one (hE_norm 1)
  have hE10 : @inner ℂ H_E _ (E_copy 1) (E_copy 0) = 0 := by
    rw [← inner_conj_symm]; simp [hE_ortho]
  have hU_linear : U ((α • s 0 + β • s 1) ⊗ₜ[ℂ] E₀) =
      α • (s 0 ⊗ₜ[ℂ] E_copy 0) + β • (s 1 ⊗ₜ[ℂ] E_copy 1) := by
    have h1 : (α • s 0 + β • s 1) ⊗ₜ[ℂ] E₀ =
        α • (s 0 ⊗ₜ[ℂ] E₀) + β • (s 1 ⊗ₜ[ℂ] E₀) := by
      rw [TensorProduct.add_tmul, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    rw [h1, map_add, map_smul, map_smul, hbroadcast 0, hbroadcast 1]
  rw [hU_linear] at hf
  have hlhs0 : @inner ℂ _ _ (s 0 ⊗ₜ[ℂ] E_copy 0)
      (α • (s 0 ⊗ₜ[ℂ] E_copy 0) + β • (s 1 ⊗ₜ[ℂ] E_copy 1)) = α := by
    simp only [TensorProduct.smul_tmul']
    rw [inner_add_right, TensorProduct.inner_tmul, TensorProduct.inner_tmul,
      inner_smul_right, inner_smul_right, hs00, hs01, hE00, hE_ortho]
    ring
  have hrhs0 : @inner ℂ _ _ (s 0 ⊗ₜ[ℂ] E_copy 0) ((α • s 0 + β • s 1) ⊗ₜ[ℂ] f)
      = α * @inner ℂ H_E _ (E_copy 0) f := by
    rw [TensorProduct.inner_tmul, inner_add_right, inner_smul_right, inner_smul_right,
      hs00, hs01, mul_one, mul_zero, add_zero]
  have hinner0 : α = α * @inner ℂ H_E _ (E_copy 0) f := by
    have := congrArg (@inner ℂ _ _ (s 0 ⊗ₜ[ℂ] E_copy 0)) hf
    rw [hlhs0, hrhs0] at this; exact this
  have hlhs1 : @inner ℂ _ _ (s 1 ⊗ₜ[ℂ] E_copy 1)
      (α • (s 0 ⊗ₜ[ℂ] E_copy 0) + β • (s 1 ⊗ₜ[ℂ] E_copy 1)) = β := by
    simp only [TensorProduct.smul_tmul']
    rw [inner_add_right, TensorProduct.inner_tmul, TensorProduct.inner_tmul,
      inner_smul_right, inner_smul_right, hs10, hs11, hE10, hE11]
    ring
  have hrhs1 : @inner ℂ _ _ (s 1 ⊗ₜ[ℂ] E_copy 1) ((α • s 0 + β • s 1) ⊗ₜ[ℂ] f)
      = β * @inner ℂ H_E _ (E_copy 1) f := by
    rw [TensorProduct.inner_tmul, inner_add_right, inner_smul_right, inner_smul_right,
      hs10, hs11, mul_zero, zero_add, mul_one]
  have hinner1 : β = β * @inner ℂ H_E _ (E_copy 1) f := by
    have := congrArg (@inner ℂ _ _ (s 1 ⊗ₜ[ℂ] E_copy 1)) hf
    rw [hlhs1, hrhs1] at this; exact this
  have hif0 : @inner ℂ H_E _ (E_copy 0) f = 1 := by
    have h : α * @inner ℂ H_E _ (E_copy 0) f = α * 1 := by rw [mul_one]; exact hinner0.symm
    exact mul_left_cancel₀ hα h
  have hif1 : @inner ℂ H_E _ (E_copy 1) f = 1 := by
    have h : β * @inner ℂ H_E _ (E_copy 1) f = β * 1 := by rw [mul_one]; exact hinner1.symm
    exact mul_left_cancel₀ hβ h
  have hfnorm : ‖f‖ = 1 := by
    have hf_ne : f ≠ 0 := by
      intro hf0; rw [hf0] at hif0; simp at hif0
    have h_norm_eq := congrArg (‖·‖) hf
    simp only [TensorProduct.norm_tmul] at h_norm_eq
    have hU_eq := U.norm_map ((α • s 0 + β • s 1) ⊗ₜ[ℂ] E₀)
    rw [hU_linear] at hU_eq
    rw [h_norm_eq] at hU_eq
    rw [TensorProduct.norm_tmul, hE₀, mul_one] at hU_eq
    have hψ_ne : ‖α • s 0 + β • s 1‖ ≠ 0 := by
      rw [norm_ne_zero_iff]; intro h0
      have : @inner ℂ H_S _ (s 0) (α • s 0 + β • s 1) = 0 := by rw [h0]; simp
      rw [inner_add_right, inner_smul_right, inner_smul_right, hs00, hs01] at this
      simp at this; exact hα this
    have : ‖f‖ * ‖α • s 0 + β • s 1‖ = 1 * ‖α • s 0 + β • s 1‖ := by
      rw [mul_comm ‖f‖, hU_eq, one_mul]
    exact mul_right_cancel₀ hψ_ne this
  have hE0f : E_copy 0 = f :=
    (inner_eq_one_iff_of_norm_eq_one (hE_norm 0) hfnorm).mp hif0
  have hE1f : E_copy 1 = f :=
    (inner_eq_one_iff_of_norm_eq_one (hE_norm 1) hfnorm).mp hif1
  have : E_copy 0 = E_copy 1 := hE0f.trans hE1f.symm
  rw [this, inner_self_eq_one_of_norm_eq_one (hE_norm 1)] at hE_ortho
  exact one_ne_zero hE_ortho

noncomputable def partialTraceE
    (T : (H_S ⊗[ℂ] H_E) →ₗ[ℂ] (H_S ⊗[ℂ] H_E)) : H_S →ₗ[ℂ] H_S :=
  let bE := stdOrthonormalBasis ℂ H_E
  let bS := stdOrthonormalBasis ℂ H_S
  ∑ j : Fin (Module.finrank ℂ H_E), {
    toFun := fun ψ => ∑ a : Fin (Module.finrank ℂ H_S),
      @inner ℂ (H_S ⊗[ℂ] H_E) _
        (bS a ⊗ₜ[ℂ] bE j)
        (T (ψ ⊗ₜ[ℂ] bE j)) • bS a
    map_add' := by
      intro x y
      simp only [TensorProduct.add_tmul, map_add, inner_add_right, add_smul]
      rw [← Finset.sum_add_distrib]
    map_smul' := by
      intro c x
      simp only [RingHom.id_apply]
      have hrew : ∀ a, @inner ℂ (H_S ⊗[ℂ] H_E) _
          (bS a ⊗ₜ[ℂ] bE j)
          (T ((c • x) ⊗ₜ[ℂ] bE j)) • bS a =
        c • (@inner ℂ (H_S ⊗[ℂ] H_E) _
          (bS a ⊗ₜ[ℂ] bE j)
          (T (x ⊗ₜ[ℂ] bE j)) • bS a) := by
        intro a
        have h1 : (c • x) ⊗ₜ[ℂ] bE j = c • (x ⊗ₜ[ℂ] bE j) :=
          TensorProduct.smul_tmul' c x (bE j)
        rw [h1, map_smul, inner_smul_right, smul_smul]
      simp_rw [hrew, ← Finset.smul_sum]
  }

noncomputable def envSlice
    (Φ : H_S ⊗[ℂ] H_E) (j : Fin (Module.finrank ℂ H_E)) : H_S :=
  let bS := stdOrthonormalBasis ℂ H_S
  let bE := stdOrthonormalBasis ℂ H_E
  ∑ a : Fin (Module.finrank ℂ H_S),
    @inner ℂ (H_S ⊗[ℂ] H_E) _ (bS a ⊗ₜ[ℂ] bE j) Φ • bS a

noncomputable def reducedDensityOp
    (Φ : H_S ⊗[ℂ] H_E) : H_S →ₗ[ℂ] H_S :=
  ∑ j : Fin (Module.finrank ℂ H_E), {
    toFun := fun ψ => @inner ℂ H_S _ (envSlice Φ j) ψ • envSlice Φ j
    map_add' := by intro x y; simp [inner_add_right, add_smul]
    map_smul' := by intro c x; simp [inner_smul_right, smul_smul]
  }

theorem reducedDensityOp_isSymmetric
    (Φ : H_S ⊗[ℂ] H_E) :
    (reducedDensityOp Φ).IsSymmetric := by
  intro x y
  show @inner ℂ H_S _ (reducedDensityOp Φ x) y =
       @inner ℂ H_S _ x (reducedDensityOp Φ y)
  unfold reducedDensityOp
  simp only [LinearMap.sum_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sum_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [inner_smul_left, inner_smul_right]
  rw [inner_conj_symm, mul_comm]

noncomputable def predictabilitySieveEntropy
    (U : (H_S ⊗[ℂ] H_E) ≃ₗᵢ[ℂ] (H_S ⊗[ℂ] H_E))
    (E₀ : H_E) (_hE₀ : ‖E₀‖ = 1)
    (ψ : H_S) (_hψ : ‖ψ‖ = 1) : ℝ :=
  let Φ := U (ψ ⊗ₜ[ℂ] E₀)
  let ρ_S := reducedDensityOp Φ
  let hρ_sym := reducedDensityOp_isSymmetric Φ
  let n := Module.finrank ℂ H_S
  let eigs := hρ_sym.eigenvalues (rfl : Module.finrank ℂ H_S = n)
  ∑ i : Fin n, Real.negMulLog (eigs i)

theorem envSlice_tmul (ψ : H_S) (χ : H_E)
    (j : Fin (Module.finrank ℂ H_E)) :
    envSlice (ψ ⊗ₜ[ℂ] χ) j =
      @inner ℂ H_E _ ((stdOrthonormalBasis ℂ H_E) j) χ • ψ := by
  unfold envSlice
  simp only
  conv_lhs =>
    arg 2; ext a
    rw [TensorProduct.inner_tmul]
  set bS' := stdOrthonormalBasis ℂ H_S
  set bE' := stdOrthonormalBasis ℂ H_E
  conv_lhs =>
    arg 2; ext a
    rw [show @inner ℂ H_S _ (bS' a) ψ * @inner ℂ H_E _ (bE' j) χ =
        @inner ℂ H_E _ (bE' j) χ * @inner ℂ H_S _ (bS' a) ψ from mul_comm _ _,
      mul_smul]
  rw [← Finset.smul_sum]
  congr 1
  exact (stdOrthonormalBasis ℂ H_S).sum_repr' ψ

theorem reducedDensityOp_tmul (ψ : H_S) (χ : H_E) (hχ : ‖χ‖ = 1) :
    ∀ φ : H_S, reducedDensityOp (ψ ⊗ₜ[ℂ] χ) φ = @inner ℂ H_S _ ψ φ • ψ := by
  intro φ
  unfold reducedDensityOp
  simp only [LinearMap.sum_apply, LinearMap.coe_mk, AddHom.coe_mk]
  simp_rw [envSlice_tmul]
  simp only [inner_smul_left, smul_smul]
  rw [← Finset.sum_smul]
  congr 1
  conv_lhs =>
    arg 2; ext j
    rw [show starRingEnd ℂ (@inner ℂ H_E _
      ((stdOrthonormalBasis ℂ H_E) j) χ) *
      @inner ℂ H_S _ ψ φ * @inner ℂ H_E _
      ((stdOrthonormalBasis ℂ H_E) j) χ =
      @inner ℂ H_S _ ψ φ * (starRingEnd ℂ (@inner ℂ H_E _
        ((stdOrthonormalBasis ℂ H_E) j) χ) * @inner ℂ H_E _
        ((stdOrthonormalBasis ℂ H_E) j) χ) from by ring]
  rw [← Finset.mul_sum]
  have hparseval : ∑ j, starRingEnd ℂ (@inner ℂ H_E _
      ((stdOrthonormalBasis ℂ H_E) j) χ) * @inner ℂ H_E _
      ((stdOrthonormalBasis ℂ H_E) j) χ = 1 := by
    conv_lhs =>
      arg 2; ext j
      rw [inner_conj_symm]
    rw [(stdOrthonormalBasis ℂ H_E).sum_inner_mul_inner χ χ]
    rw [inner_self_eq_norm_sq_to_K, hχ]
    simp
  rw [hparseval, mul_one]

theorem reducedDensityOp_tmul_idempotent
    (ψ : H_S) (hψ : ‖ψ‖ = 1) (χ : H_E) (hχ : ‖χ‖ = 1) :
    ∀ φ : H_S, (reducedDensityOp (ψ ⊗ₜ[ℂ] χ)).comp (reducedDensityOp (ψ ⊗ₜ[ℂ] χ)) φ =
      reducedDensityOp (ψ ⊗ₜ[ℂ] χ) φ := by
  intro φ
  simp only [LinearMap.comp_apply]
  rw [reducedDensityOp_tmul ψ χ hχ φ, reducedDensityOp_tmul ψ χ hχ]
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]
  simp

theorem pointer_states_minimize_entropy {d : ℕ}
    (model : PureDecoherenceModel d H_S H_E)
    (U : (H_S ⊗[ℂ] H_E) ≃ₗᵢ[ℂ] (H_S ⊗[ℂ] H_E))
    (hU : ∀ i : Fin d, U (model.pointer_states i ⊗ₜ[ℂ] model.env_init) =
      model.pointer_states i ⊗ₜ[ℂ] model.env_evolved 1 i)
    (i : Fin d) :
    predictabilitySieveEntropy U model.env_init model.henv_norm
      (model.pointer_states i)
      (by rw [Orthonormal.norm_eq_one model.hortho]) = 0 := by
  unfold predictabilitySieveEntropy
  simp only
  set Φ := U (model.pointer_states i ⊗ₜ[ℂ] model.env_init)
  set ρ := reducedDensityOp Φ
  set hρ_sym := reducedDensityOp_isSymmetric Φ
  set n := Module.finrank ℂ H_S
  set eigs := hρ_sym.eigenvalues (rfl : Module.finrank ℂ H_S = n)
  set bv := hρ_sym.eigenvectorBasis (rfl : Module.finrank ℂ H_S = n)
  have heig_01 : ∀ k : Fin n, eigs k = 0 ∨ eigs k = 1 := by
    intro k
    have hΦ_eq : Φ = model.pointer_states i ⊗ₜ[ℂ] model.env_evolved 1 i := by
      exact hU i
    have hρ_act : ∀ φ : H_S, ρ φ = @inner ℂ H_S _
        (model.pointer_states i) φ • model.pointer_states i := by
      intro φ; change reducedDensityOp Φ φ = _
      rw [hΦ_eq]; exact reducedDensityOp_tmul _ _ (model.henv_evolved_norm 1 i) φ
    have hρ_idem : ∀ φ : H_S, ρ (ρ φ) = ρ φ := by
      intro φ
      rw [hρ_act (ρ φ), hρ_act φ, inner_smul_right,
        inner_self_eq_norm_sq_to_K, model.hortho.norm_eq_one i]
      simp
    have happ : ρ (bv k) = (eigs k : ℂ) • bv k :=
      hρ_sym.apply_eigenvectorBasis (rfl : Module.finrank ℂ H_S = n) k
    have hcomp := hρ_idem (bv k)
    rw [happ] at hcomp
    change ρ ((eigs k : ℂ) • bv k) = _ at hcomp
    rw [map_smul, happ, smul_smul] at hcomp
    have hbv_ne : (bv : Fin n → H_S) k ≠ 0 :=
      (hρ_sym.hasEigenvector_eigenvectorBasis (rfl : Module.finrank ℂ H_S = n) k).2
    have hceq : (eigs k : ℂ) * (eigs k : ℂ) = (eigs k : ℂ) := by
      by_contra h
      have hsub : ((eigs k : ℂ) * (eigs k : ℂ) - (eigs k : ℂ)) • bv k = 0 := by
        rw [sub_smul, hcomp, sub_self]
      rw [smul_eq_zero] at hsub
      exact hsub.elim (fun hc => h (sub_eq_zero.mp hc)) hbv_ne
    have hre : eigs k * eigs k = eigs k := by
      have : (↑(eigs k * eigs k) : ℂ) = ↑(eigs k) := by push_cast; exact hceq
      exact_mod_cast this
    have : eigs k * (eigs k - 1) = 0 := by nlinarith [hre]
    rcases mul_eq_zero.mp this with h0 | h1
    · left; exact h0
    · right; linarith
  apply Finset.sum_eq_zero
  intro k _
  rcases heig_01 k with h | h <;> simp [h]

end QuantumDarwinism

end PhysProof

namespace PhysProof
assert_no_sorry QuantumDarwinism.einselection
assert_no_sorry QuantumDarwinism.no_broadcast_superposition
assert_no_sorry QuantumDarwinism.reducedDensityOp_isSymmetric
assert_no_sorry QuantumDarwinism.envSlice_tmul
assert_no_sorry QuantumDarwinism.reducedDensityOp_tmul
assert_no_sorry QuantumDarwinism.reducedDensityOp_tmul_idempotent
assert_no_sorry QuantumDarwinism.pointer_states_minimize_entropy
end PhysProof
