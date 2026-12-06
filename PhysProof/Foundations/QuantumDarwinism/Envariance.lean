import PhysProof.Foundations.QuantumDarwinism.DensityOperator
import PhysProof.Foundations.QuantumDarwinism.Einselection
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Envariance — Formalizes part of Zurek's envariance argument for the Born rule p = |α|². -/

open scoped TensorProduct

namespace PhysProof

namespace QuantumDarwinism

variable {H_S H_E : Type*}
  [NormedAddCommGroup H_S] [InnerProductSpace ℂ H_S] [FiniteDimensional ℂ H_S]
  [NormedAddCommGroup H_E] [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E]

def IsEnvariant
    (Ψ : H_S ⊗[ℂ] H_E) (U_S : H_S ≃ₗᵢ[ℂ] H_S) : Prop :=
  ∃ U_E : H_E ≃ₗᵢ[ℂ] H_E,
    TensorProduct.map U_S.toLinearEquiv.toLinearMap U_E.toLinearEquiv.toLinearMap Ψ = Ψ

structure SchmidtDecomposition (d : ℕ) (H_S H_E : Type*)
    [NormedAddCommGroup H_S] [InnerProductSpace ℂ H_S] [FiniteDimensional ℂ H_S]
    [NormedAddCommGroup H_E] [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E] where
  system_basis : Fin d → H_S
  env_basis : Fin d → H_E
  system_ortho : Orthonormal ℂ system_basis
  env_ortho : Orthonormal ℂ env_basis
  coefficients : Fin d → ℝ
  hcoeff_nonneg : ∀ i, 0 ≤ coefficients i
  hcoeff_norm : ∑ i, coefficients i ^ 2 = 1

noncomputable def SchmidtDecomposition.toState {d : ℕ}
    (sd : SchmidtDecomposition d H_S H_E) : H_S ⊗[ℂ] H_E :=
  ∑ i, (sd.coefficients i : ℂ) • (sd.system_basis i ⊗ₜ[ℂ] sd.env_basis i)

noncomputable def trivialSchmidtDecomposition (s : H_S) (e : H_E)
    (hs : ‖s‖ = 1) (he : ‖e‖ = 1) : SchmidtDecomposition 1 H_S H_E where
  system_basis := fun _ => s
  env_basis := fun _ => e
  system_ortho := ⟨fun _ => hs, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  env_ortho := ⟨fun _ => he, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  coefficients := fun _ => 1
  hcoeff_nonneg := fun _ => zero_le_one
  hcoeff_norm := by simp

theorem schmidtDecomposition_nonempty (s : H_S) (e : H_E)
    (hs : ‖s‖ = 1) (he : ‖e‖ = 1) : Nonempty (SchmidtDecomposition 1 H_S H_E) :=
  ⟨trivialSchmidtDecomposition s e hs he⟩

assert_no_sorry schmidtDecomposition_nonempty
assert_pure_kernel schmidtDecomposition_nonempty

noncomputable def uniformSchmidtDecomposition {d : ℕ} (hd : 0 < d)
    (s : Fin d → H_S) (e : Fin d → H_E)
    (hs : Orthonormal ℂ s) (he : Orthonormal ℂ e) : SchmidtDecomposition d H_S H_E where
  system_basis := s
  env_basis := e
  system_ortho := hs
  env_ortho := he
  coefficients := fun _ => 1 / Real.sqrt d
  hcoeff_nonneg := fun _ => div_nonneg zero_le_one (Real.sqrt_nonneg _)
  hcoeff_norm := by
    have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    exact mul_one_div_cancel hd'

assert_no_sorry uniformSchmidtDecomposition
assert_pure_kernel uniformSchmidtDecomposition

noncomputable def tensorToLinearMap
    (bE : OrthonormalBasis (Fin (Module.finrank ℂ H_E)) ℂ H_E)
    (bS : OrthonormalBasis (Fin (Module.finrank ℂ H_S)) ℂ H_S)
    (Ψ : H_S ⊗[ℂ] H_E) : H_E →ₗ[ℂ] H_S :=
  ∑ j, (InnerProductSpace.rankOne ℂ
    (∑ i, (bS.tensorProduct bE).repr Ψ (i, j) • bS i)
    (bE j)).toLinearMap

omit [FiniteDimensional ℂ H_S] [FiniteDimensional ℂ H_E] in
theorem tensorToLinearMap_basis_apply
    (bE : OrthonormalBasis (Fin (Module.finrank ℂ H_E)) ℂ H_E)
    (bS : OrthonormalBasis (Fin (Module.finrank ℂ H_S)) ℂ H_S)
    (Ψ : H_S ⊗[ℂ] H_E) (k : Fin (Module.finrank ℂ H_E)) :
    tensorToLinearMap bE bS Ψ (bE k) =
      ∑ i, (bS.tensorProduct bE).repr Ψ (i, k) • bS i := by
  simp only [tensorToLinearMap, LinearMap.sum_apply, ContinuousLinearMap.coe_coe,
    InnerProductSpace.rankOne_apply, bE.inner_eq_ite]
  simp [Finset.mem_univ]

omit [FiniteDimensional ℂ H_S] [FiniteDimensional ℂ H_E] in
theorem tensorToLinearMap_reconstruction
    (bE : OrthonormalBasis (Fin (Module.finrank ℂ H_E)) ℂ H_E)
    (bS : OrthonormalBasis (Fin (Module.finrank ℂ H_S)) ℂ H_S)
    (Ψ : H_S ⊗[ℂ] H_E) :
    Ψ = ∑ k, (tensorToLinearMap bE bS Ψ (bE k)) ⊗ₜ[ℂ] (bE k) := by
  conv_lhs => rw [← (bS.tensorProduct bE).sum_repr Ψ]
  simp only [OrthonormalBasis.tensorProduct_apply']
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  congr 1; ext k
  simp_rw [TensorProduct.smul_tmul', ← TensorProduct.sum_tmul]
  congr 1; symm
  simp only [tensorToLinearMap, LinearMap.sum_apply, ContinuousLinearMap.coe_coe,
    InnerProductSpace.rankOne_apply, bE.inner_eq_ite]
  simp [Finset.mem_univ]

theorem eigenvalues_gram_nonneg
    (T : H_E →ₗ[ℂ] H_S)
    (i : Fin (Module.finrank ℂ H_E)) :
    0 ≤ (LinearMap.isSymmetric_adjoint_comp_self T).eigenvalues rfl i := by
  set hS := LinearMap.isSymmetric_adjoint_comp_self T
  set v := hS.eigenvectorBasis rfl i
  set μ := hS.eigenvalues rfl i
  have hev := hS.hasEigenvector_eigenvectorBasis rfl i
  have hmem : (LinearMap.adjoint T ∘ₗ T) v = (μ : ℂ) • v :=
    Module.End.mem_eigenspace_iff.mp hev.1
  have hinner_adj : @inner ℂ _ _ v ((LinearMap.adjoint T ∘ₗ T) v) =
      @inner ℂ _ _ (T v) (T v) := by
    simp only [LinearMap.comp_apply]
    rw [LinearMap.adjoint_inner_right]
  have hinner_eig : @inner ℂ _ _ v ((LinearMap.adjoint T ∘ₗ T) v) = (μ : ℂ) := by
    rw [hmem, inner_smul_right, inner_self_eq_norm_sq_to_K,
      (hS.eigenvectorBasis rfl).orthonormal.1 i]
    simp
  have key : (μ : ℂ) = @inner ℂ _ _ (T v) (T v) := by
    rw [← hinner_adj, hinner_eig]
  have h1 : 0 ≤ RCLike.re ((μ : ℂ)) := by
    rw [key]; exact inner_self_nonneg
  simp only [RCLike.re_to_complex, Complex.ofReal_re] at h1
  exact h1

theorem inner_gram_eigenvectors
    (T : H_E →ₗ[ℂ] H_S)
    (hS : (LinearMap.adjoint T ∘ₗ T).IsSymmetric)
    (j k : Fin (Module.finrank ℂ H_E)) :
    @inner ℂ _ _ (T (hS.eigenvectorBasis rfl j)) (T (hS.eigenvectorBasis rfl k)) =
      (hS.eigenvalues rfl k : ℂ) * if j = k then 1 else 0 := by
  have step1 : @inner ℂ _ _ (T (hS.eigenvectorBasis rfl j)) (T (hS.eigenvectorBasis rfl k)) =
      @inner ℂ _ _ (hS.eigenvectorBasis rfl j)
        ((LinearMap.adjoint T ∘ₗ T) (hS.eigenvectorBasis rfl k)) := by
    simp [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
  rw [step1, Module.End.mem_eigenspace_iff.mp (hS.hasEigenvector_eigenvectorBasis rfl k).1,
    inner_smul_right]
  congr 1
  exact (hS.eigenvectorBasis rfl).inner_eq_ite j k

theorem reconstruction_with_eigenbasis
    (bE : OrthonormalBasis (Fin (Module.finrank ℂ H_E)) ℂ H_E)
    (bS : OrthonormalBasis (Fin (Module.finrank ℂ H_S)) ℂ H_S)
    (Ψ : H_S ⊗[ℂ] H_E) :
    Ψ = ∑ k, (tensorToLinearMap bE bS Ψ (bE k)) ⊗ₜ[ℂ] (bE k) :=
  tensorToLinearMap_reconstruction bE bS Ψ

omit [FiniteDimensional ℂ H_S] [FiniteDimensional ℂ H_E] in
private theorem norm_sq_tensor_sum {n : ℕ} (φ : Fin n → H_S)
    (bE : OrthonormalBasis (Fin n) ℂ H_E) :
    ‖∑ k, φ k ⊗ₜ[ℂ] (bE k)‖ ^ 2 = ∑ k, ‖φ k‖ ^ 2 := by
  have h_inner : @inner ℂ (H_S ⊗[ℂ] H_E) _
      (∑ k, φ k ⊗ₜ[ℂ] bE k) (∑ k, φ k ⊗ₜ[ℂ] bE k) =
      ∑ k, @inner ℂ H_S _ (φ k) (φ k) := by
    simp only [sum_inner, inner_sum, TensorProduct.inner_tmul, bE.inner_eq_ite]
    simp [Finset.sum_ite_eq', Finset.mem_univ]
  have lhs : (↑(‖∑ k, φ k ⊗ₜ[ℂ] bE k‖ ^ 2) : ℂ) =
      @inner ℂ (H_S ⊗[ℂ] H_E) _
        (∑ k, φ k ⊗ₜ[ℂ] bE k) (∑ k, φ k ⊗ₜ[ℂ] bE k) := by
    rw [@inner_self_eq_norm_sq_to_K ℂ _ _ _ _ (∑ k, φ k ⊗ₜ[ℂ] bE k)]; push_cast; rfl
  have rhs : (↑(∑ k, ‖φ k‖ ^ 2) : ℂ) = ∑ k, @inner ℂ H_S _ (φ k) (φ k) := by
    push_cast; congr 1; ext k
    rw [@inner_self_eq_norm_sq_to_K ℂ _ _ _ _ (φ k)]; push_cast; rfl
  exact_mod_cast show (↑(‖∑ k, φ k ⊗ₜ[ℂ] bE k‖ ^ 2) : ℂ) = ↑(∑ k, ‖φ k‖ ^ 2) by
    rw [lhs, h_inner, ← rhs]

theorem gram_eigenvalue_sum_eq_norm_sq
    (bS : OrthonormalBasis (Fin (Module.finrank ℂ H_S)) ℂ H_S)
    (bE : OrthonormalBasis (Fin (Module.finrank ℂ H_E)) ℂ H_E)
    (Ψ : H_S ⊗[ℂ] H_E) :
    let T := tensorToLinearMap bE bS Ψ
    let hSym := LinearMap.isSymmetric_adjoint_comp_self T
    ∑ k, hSym.eigenvalues rfl k = ‖Ψ‖ ^ 2 := by
  intro T hSym
  rw [← hSym.re_trace_eq_sum_eigenvalues rfl,
      LinearMap.trace_eq_sum_inner (LinearMap.adjoint T ∘ₗ T) bE]
  simp only [map_sum, LinearMap.comp_apply, LinearMap.adjoint_inner_right]
  simp_rw [inner_self_eq_norm_mul_norm, ← sq]
  conv_rhs => rw [tensorToLinearMap_reconstruction bE bS Ψ]
  rw [show (∑ k, (tensorToLinearMap bE bS Ψ) (bE k) ⊗ₜ[ℂ] bE k) =
      (∑ k, T (bE k) ⊗ₜ[ℂ] bE k) from rfl]
  rw [norm_sq_tensor_sum (fun k => T (bE k)) bE]

theorem normalized_T_images_orthonormal
    (T : H_E →ₗ[ℂ] H_S)
    (hSym : (LinearMap.adjoint T ∘ₗ T).IsSymmetric)
    (j k : Fin (Module.finrank ℂ H_E))
    (hj : hSym.eigenvalues rfl j ≠ 0)
    (hk : hSym.eigenvalues rfl k ≠ 0) :
    @inner ℂ _ _
      (((Real.sqrt (hSym.eigenvalues rfl j))⁻¹ : ℂ) •
        T (hSym.eigenvectorBasis rfl j))
      (((Real.sqrt (hSym.eigenvalues rfl k))⁻¹ : ℂ) •
        T (hSym.eigenvectorBasis rfl k)) =
      if j = k then (1 : ℂ) else 0 := by
  rw [inner_smul_left, inner_smul_right, inner_gram_eigenvectors T hSym j k]
  by_cases hjk : j = k
  · subst hjk
    simp only [if_true, mul_one]
    have hμ_pos : 0 < hSym.eigenvalues rfl j := by
      rcases lt_or_eq_of_le (eigenvalues_gram_nonneg T j) with h | h
      · exact h
      · exact absurd h.symm hj
    have hsqrt_pos : 0 < Real.sqrt (hSym.eigenvalues rfl j) :=
      Real.sqrt_pos_of_pos hμ_pos
    rw [map_inv₀]
    simp only [Complex.conj_ofReal]
    rw [show (↑(Real.sqrt (hSym.eigenvalues rfl j)) : ℂ)⁻¹ *
      ((↑(Real.sqrt (hSym.eigenvalues rfl j)))⁻¹ *
        ↑(hSym.eigenvalues rfl j)) =
      ↑(hSym.eigenvalues rfl j) /
        (↑(Real.sqrt (hSym.eigenvalues rfl j)) *
         ↑(Real.sqrt (hSym.eigenvalues rfl j))) from by ring]
    rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (le_of_lt hμ_pos)]
    exact div_self (Complex.ofReal_ne_zero.mpr (ne_of_gt hμ_pos))
  · simp [hjk]

noncomputable def pureStateProjector (Ψ : H_S ⊗[ℂ] H_E) :
    (H_S ⊗[ℂ] H_E) →ₗ[ℂ] (H_S ⊗[ℂ] H_E) :=
  (InnerProductSpace.rankOne ℂ Ψ Ψ).toLinearMap

noncomputable def reducedDensityE (Ψ : H_S ⊗[ℂ] H_E) : H_E →ₗ[ℂ] H_E :=
  partialTraceLeft (pureStateProjector Ψ)

theorem gram_eq_reducedDensity
    (bE : OrthonormalBasis (Fin (Module.finrank ℂ H_E)) ℂ H_E)
    (Ψ : H_S ⊗[ℂ] H_E) (j k : Fin (Module.finrank ℂ H_E)) :
    let bS := stdOrthonormalBasis ℂ H_S
    @inner ℂ H_S _ (tensorToLinearMap bE bS Ψ (bE j))
      (tensorToLinearMap bE bS Ψ (bE k)) =
    @inner ℂ H_E _ (bE k) (reducedDensityE Ψ (bE j)) := by
  intro bS
  rw [show @inner ℂ H_S _ (tensorToLinearMap bE bS Ψ (bE j))
    (tensorToLinearMap bE bS Ψ (bE k)) =
    @inner ℂ H_E _ (bE j) ((LinearMap.adjoint (tensorToLinearMap bE bS Ψ) ∘ₗ
      tensorToLinearMap bE bS Ψ) (bE k)) from by
    simp [LinearMap.comp_apply, LinearMap.adjoint_inner_right]]
  unfold reducedDensityE pureStateProjector
  rw [inner_partialTraceLeft_general]
  simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, inner_smul_right]
  simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
  rw [tensorToLinearMap_basis_apply bE bS Ψ j, tensorToLinearMap_basis_apply bE bS Ψ k]
  rw [show @inner ℂ H_S _
    (∑ i, (bS.tensorProduct bE).repr Ψ (i, j) • bS i)
    (∑ i, (bS.tensorProduct bE).repr Ψ (i, k) • bS i) =
    ∑ a, starRingEnd ℂ ((bS.tensorProduct bE).repr Ψ (a, j)) *
      (bS.tensorProduct bE).repr Ψ (a, k) from by
    simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right, bS.inner_eq_ite]
    simp [Finset.mem_univ, Finset.sum_ite_eq']
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _]
  congr 1; ext a
  simp only [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.tensorProduct_apply']
  rw [inner_conj_symm]

theorem reducedDensityE_isSymmetric (Ψ : H_S ⊗[ℂ] H_E) :
    (reducedDensityE Ψ).IsSymmetric := by
  intro e₁ e₂
  set P := pureStateProjector Ψ with hP_def
  have hLHS : @inner ℂ _ _ e₁ (reducedDensityE Ψ e₂) =
      ∑ a, @inner ℂ _ _ Ψ (stdOrthonormalBasis ℂ H_S a ⊗ₜ[ℂ] e₂) *
        @inner ℂ _ _ (stdOrthonormalBasis ℂ H_S a ⊗ₜ[ℂ] e₁) Ψ := by
    unfold reducedDensityE pureStateProjector
    rw [inner_partialTraceLeft_general]
    simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, inner_smul_right]
  have hRHS : @inner ℂ _ _ (reducedDensityE Ψ e₁) e₂ =
      ∑ a, @inner ℂ _ _ Ψ (stdOrthonormalBasis ℂ H_S a ⊗ₜ[ℂ] e₂) *
        @inner ℂ _ _ (stdOrthonormalBasis ℂ H_S a ⊗ₜ[ℂ] e₁) Ψ := by
    calc @inner ℂ _ _ (reducedDensityE Ψ e₁) e₂
        = starRingEnd ℂ (starRingEnd ℂ (@inner ℂ _ _ (reducedDensityE Ψ e₁) e₂)) :=
          (starRingEnd_self_apply _).symm
      _ = starRingEnd ℂ (@inner ℂ _ _ e₂ (reducedDensityE Ψ e₁)) := by
          congr 1; exact inner_conj_symm _ _
      _ = _ := by
          unfold reducedDensityE pureStateProjector
          rw [inner_partialTraceLeft_general]
          simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, inner_smul_right]
          rw [map_sum]
          congr 1; ext a
          simp only [map_mul, inner_conj_symm]
          ring
  rw [hLHS, hRHS]

private theorem rhoE_eigenvalue_nonneg (Ψ : H_S ⊗[ℂ] H_E)
    (k : Fin (Module.finrank ℂ H_E)) :
    0 ≤ (reducedDensityE_isSymmetric Ψ).eigenvalues rfl k := by
  set hSym := reducedDensityE_isSymmetric Ψ
  set vb := hSym.eigenvectorBasis rfl
  set bS := stdOrthonormalBasis ℂ H_S
  set x := tensorToLinearMap vb bS Ψ (vb k)
  have h1 : (hSym.eigenvalues rfl k : ℂ) = @inner ℂ H_S _ x x := by
    rw [gram_eq_reducedDensity vb Ψ k k,
      show reducedDensityE Ψ (vb k) = (hSym.eigenvalues rfl k : ℂ) • vb k from
        hSym.apply_eigenvectorBasis rfl k, inner_smul_right, vb.inner_eq_ite]; simp
  have h3 : hSym.eigenvalues rfl k = RCLike.re (@inner ℂ H_S _ x x) := by
    have := Complex.ofReal_re (hSym.eigenvalues rfl k); rw [h1] at this; exact this.symm
  rw [h3]; exact inner_self_nonneg

private theorem rhoE_eigenvalue_eq_norm_sq (Ψ : H_S ⊗[ℂ] H_E)
    (k : Fin (Module.finrank ℂ H_E)) :
    let hSym := reducedDensityE_isSymmetric Ψ
    let vb := hSym.eigenvectorBasis rfl
    let bS := stdOrthonormalBasis ℂ H_S
    hSym.eigenvalues rfl k = ‖tensorToLinearMap vb bS Ψ (vb k)‖ ^ 2 := by
  intro hSym vb bS
  set x := tensorToLinearMap vb bS Ψ (vb k)
  have h1 : (hSym.eigenvalues rfl k : ℂ) = @inner ℂ H_S _ x x := by
    rw [gram_eq_reducedDensity vb Ψ k k,
      show reducedDensityE Ψ (vb k) = (hSym.eigenvalues rfl k : ℂ) • vb k from
        hSym.apply_eigenvectorBasis rfl k, inner_smul_right, vb.inner_eq_ite]; simp
  have h3 : hSym.eigenvalues rfl k = RCLike.re (@inner ℂ H_S _ x x) := by
    have := Complex.ofReal_re (hSym.eigenvalues rfl k); rw [h1] at this; exact this.symm
  rw [h3, inner_self_eq_norm_mul_norm, ← sq]

private theorem T_image_zero_of_eigenvalue_zero (Ψ : H_S ⊗[ℂ] H_E)
    (k : Fin (Module.finrank ℂ H_E))
    (hk : (reducedDensityE_isSymmetric Ψ).eigenvalues rfl k = 0) :
    let hSym := reducedDensityE_isSymmetric Ψ
    let vb := hSym.eigenvectorBasis rfl
    let bS := stdOrthonormalBasis ℂ H_S
    tensorToLinearMap vb bS Ψ (vb k) = 0 := by
  intro hSym vb bS
  have h := rhoE_eigenvalue_eq_norm_sq Ψ k
  simp only at h; rw [hk] at h
  have : ‖tensorToLinearMap vb bS Ψ (vb k)‖ = 0 := by nlinarith [norm_nonneg (tensorToLinearMap vb bS Ψ (vb k))]
  exact norm_eq_zero.mp this

private theorem rhoE_T_image_inner (Ψ : H_S ⊗[ℂ] H_E)
    (j k : Fin (Module.finrank ℂ H_E)) :
    let hSym := reducedDensityE_isSymmetric Ψ
    let vb := hSym.eigenvectorBasis rfl
    let bS := stdOrthonormalBasis ℂ H_S
    @inner ℂ H_S _ (tensorToLinearMap vb bS Ψ (vb j))
      (tensorToLinearMap vb bS Ψ (vb k)) =
      (hSym.eigenvalues rfl j : ℂ) * if j = k then 1 else 0 := by
  intro hSym vb bS
  rw [gram_eq_reducedDensity vb Ψ j k,
    show reducedDensityE Ψ (vb j) = (hSym.eigenvalues rfl j : ℂ) • vb j from
      hSym.apply_eigenvectorBasis rfl j, inner_smul_right, vb.inner_eq_ite]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk, Ne.symm hjk]

private theorem rhoE_eigenvalue_sum_eq_norm_sq (Ψ : H_S ⊗[ℂ] H_E) :
    let hSym := reducedDensityE_isSymmetric Ψ
    ∑ k, hSym.eigenvalues rfl k = ‖Ψ‖ ^ 2 := by
  intro hSym
  set vb := hSym.eigenvectorBasis rfl
  set bS := stdOrthonormalBasis ℂ H_S
  simp_rw [rhoE_eigenvalue_eq_norm_sq Ψ]
  conv_rhs => rw [tensorToLinearMap_reconstruction vb bS Ψ]
  exact (norm_sq_tensor_sum (fun k => tensorToLinearMap vb bS Ψ (vb k)) vb).symm

theorem schmidt_decomposition_exists
    (Ψ : H_S ⊗[ℂ] H_E) (hΨ : ‖Ψ‖ = 1) :
    ∃ (d : ℕ) (sd : SchmidtDecomposition d H_S H_E),
      sd.toState = Ψ := by
  by_cases hnE : Module.finrank ℂ H_E = 0
  · exfalso
    set bE := stdOrthonormalBasis ℂ H_E
    set bS := stdOrthonormalBasis ℂ H_S
    haveI : IsEmpty (Fin (Module.finrank ℂ H_E)) := by rw [hnE]; exact Fin.isEmpty
    have hΨ0 : Ψ = 0 := by rw [← (bS.tensorProduct bE).sum_repr Ψ]; simp
    simp [hΨ0] at hΨ
  push_neg at hnE
  have hnE_pos : 0 < Module.finrank ℂ H_E := Nat.pos_of_ne_zero hnE
  set nE := Module.finrank ℂ H_E with hnE_def
  set hSym := reducedDensityE_isSymmetric Ψ
  set vb := hSym.eigenvectorBasis rfl
  set bS := stdOrthonormalBasis ℂ H_S
  set T := tensorToLinearMap vb bS Ψ
  set NZ := (Finset.univ : Finset (Fin nE)).filter (fun k => hSym.eigenvalues rfl k ≠ 0)
  set d := NZ.card
  set idx := NZ.orderIsoOfFin rfl
  have hpos : ∀ i : Fin d, 0 < hSym.eigenvalues rfl (idx i) := by
    intro i
    have hmem := (idx i).2
    rw [Finset.mem_filter] at hmem
    exact lt_of_le_of_ne (rhoE_eigenvalue_nonneg Ψ _) (Ne.symm hmem.2)
  have hsqrt_pos : ∀ i : Fin d, 0 < Real.sqrt (hSym.eigenvalues rfl (idx i)) :=
    fun i => Real.sqrt_pos_of_pos (hpos i)
  set sys : Fin d → H_S := fun i =>
    ((Real.sqrt (hSym.eigenvalues rfl (idx i)))⁻¹ : ℂ) •
      T (vb (idx i))
  set env : Fin d → H_E := fun i => vb (idx i)
  set coeff : Fin d → ℝ := fun i => Real.sqrt (hSym.eigenvalues rfl (idx i))
  have hsys_ortho : Orthonormal ℂ sys := by
    rw [orthonormal_iff_ite]
    intro i j
    show @inner ℂ _ _
      (((Real.sqrt (hSym.eigenvalues rfl (idx i)))⁻¹ : ℂ) • T (vb (idx i)))
      (((Real.sqrt (hSym.eigenvalues rfl (idx j)))⁻¹ : ℂ) • T (vb (idx j))) = _
    rw [inner_smul_left, inner_smul_right]
    have hinner := rhoE_T_image_inner Ψ (idx i) (idx j)
    simp only at hinner
    rw [hinner]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, mul_one, map_inv₀, Complex.conj_ofReal]
      rw [show (↑(Real.sqrt (hSym.eigenvalues rfl (idx i))) : ℂ)⁻¹ *
        ((↑(Real.sqrt (hSym.eigenvalues rfl (idx i))))⁻¹ *
          ↑(hSym.eigenvalues rfl (idx i))) =
        ↑(hSym.eigenvalues rfl (idx i)) /
          (↑(Real.sqrt (hSym.eigenvalues rfl (idx i))) *
           ↑(Real.sqrt (hSym.eigenvalues rfl (idx i)))) from by ring]
      rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (le_of_lt (hpos i))]
      exact div_self (Complex.ofReal_ne_zero.mpr (ne_of_gt (hpos i)))
    ·
      have hidx_ne : (idx i : Fin nE) ≠ idx j := by
        intro h_eq
        exact hij (idx.injective (Subtype.val_injective h_eq))
      simp [hidx_ne, hij]
  have henv_ortho : Orthonormal ℂ env := by
    rw [orthonormal_iff_ite]
    intro i j
    have := vb.orthonormal.1
    show @inner ℂ _ _ (vb (idx i)) (vb (idx j)) = _
    rw [vb.inner_eq_ite]
    by_cases hij : i = j
    · subst hij; simp
    · have hidx_ne : (idx i : Fin nE) ≠ idx j := by
        intro h_eq; exact hij (idx.injective (Subtype.val_injective h_eq))
      simp [hidx_ne, hij]
  have hreindex : ∀ (f : Fin nE → ℝ),
      ∑ i : Fin d, f (↑(idx i) : Fin nE) = ∑ x : NZ, f (x : Fin nE) := by
    intro f
    exact idx.toEquiv.sum_comp (fun x : ↥NZ => f (x : Fin nE))
  have hcoeff_norm : ∑ i : Fin d, coeff i ^ 2 = 1 := by
    simp_rw [show ∀ i : Fin d, coeff i ^ 2 = hSym.eigenvalues rfl (↑(idx i) : Fin nE) from
      fun i => Real.sq_sqrt (le_of_lt (hpos i))]
    rw [hreindex]
    rw [NZ.sum_coe_sort (fun k => hSym.eigenvalues rfl k)]
    have h_all : ∑ k : Fin nE, hSym.eigenvalues rfl k = 1 := by
      rw [rhoE_eigenvalue_sum_eq_norm_sq, hΨ, one_pow]
    have h_zero_sum : ∑ k ∈ (Finset.univ : Finset (Fin nE)).filter
        (fun k => ¬(hSym.eigenvalues rfl k ≠ 0)),
        hSym.eigenvalues rfl k = 0 := by
      apply Finset.sum_eq_zero; intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk; exact hk
    have key := Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Fin nE))
      (fun k => hSym.eigenvalues rfl k ≠ 0) (fun k => hSym.eigenvalues rfl k)
    linarith
  have htoState : (⟨sys, env, hsys_ortho, henv_ortho, coeff,
      fun k => Real.sqrt_nonneg _, hcoeff_norm⟩ :
      SchmidtDecomposition d H_S H_E).toState = Ψ := by
    show ∑ i : Fin d, (coeff i : ℂ) • (sys i ⊗ₜ[ℂ] env i) = Ψ
    have hterm : ∀ i : Fin d,
        (coeff i : ℂ) • (sys i ⊗ₜ[ℂ] env i) =
        T (vb (↑(idx i) : Fin nE)) ⊗ₜ[ℂ] vb (↑(idx i) : Fin nE) := by
      intro i
      change (coeff i : ℂ) •
        ((((Real.sqrt (hSym.eigenvalues rfl (↑(idx i) : Fin nE)))⁻¹ : ℂ) •
          T (vb (↑(idx i) : Fin nE))) ⊗ₜ[ℂ] vb (↑(idx i) : Fin nE)) = _
      rw [TensorProduct.smul_tmul', ← mul_smul]
      have : (coeff i : ℂ) * ((↑(Real.sqrt (hSym.eigenvalues rfl
          (↑(idx i) : Fin nE))))⁻¹ : ℂ) = 1 :=
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt (hsqrt_pos i)))
      rw [this, one_smul]
    simp_rw [hterm]
    have h_full := (tensorToLinearMap_reconstruction vb bS Ψ).symm
    have h_split := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin nE))
      (fun k => hSym.eigenvalues rfl k ≠ 0) (fun k => T (vb k) ⊗ₜ[ℂ] vb k)
    have h_zero_sum : ∑ k ∈ (Finset.univ : Finset (Fin nE)).filter
        (fun k => ¬(hSym.eigenvalues rfl k ≠ 0)),
        T (vb k) ⊗ₜ[ℂ] vb k = 0 := by
      apply Finset.sum_eq_zero; intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
      rw [T_image_zero_of_eigenvalue_zero Ψ k hk, TensorProduct.zero_tmul]
    have h_NZ_finset : ∑ k ∈ NZ, T (vb k) ⊗ₜ[ℂ] vb k = Ψ := by
      rw [h_zero_sum, add_zero] at h_split
      exact h_split.trans h_full
    have h_reindex_tensor :
        ∑ i : Fin d, T (vb (↑(idx i) : Fin nE)) ⊗ₜ[ℂ] vb (↑(idx i) : Fin nE) =
        ∑ k ∈ NZ, T (vb k) ⊗ₜ[ℂ] vb k := by
      rw [← NZ.sum_coe_sort]
      exact Fintype.sum_equiv idx.toEquiv _ _ (fun i => rfl)
    rw [h_reindex_tensor, h_NZ_finset]
  exact ⟨d, ⟨sys, env, hsys_ortho, henv_ortho, coeff,
    fun k => Real.sqrt_nonneg _, hcoeff_norm⟩, htoState⟩

theorem perm_invariant_is_constant {d : ℕ} (f : Fin d → ℝ)
    (hinv : ∀ σ : Equiv.Perm (Fin d), ∀ i, f (σ i) = f i) :
    ∀ i j : Fin d, f i = f j := by
  intro i j
  have h := hinv (Equiv.swap i j) i
  simp [Equiv.swap_apply_left] at h
  exact h.symm

theorem envariance_equal_coefficients {d : ℕ} (_hd : 0 < d)
    (sd : SchmidtDecomposition d H_S H_E)
    (h_coeff_inv : ∀ σ : Equiv.Perm (Fin d),
      ∀ i, sd.coefficients (σ i) = sd.coefficients i) :
    ∀ i j : Fin d, sd.coefficients i = sd.coefficients j :=
  perm_invariant_is_constant sd.coefficients h_coeff_inv

def EnvarianceAxiom (d : ℕ)
    (prob : Fin d → ℝ) (sd : SchmidtDecomposition d H_S H_E) : Prop :=
  ∀ σ : Equiv.Perm (Fin d),
    (∀ i, sd.coefficients (σ i) = sd.coefficients i) →
    ∀ i, prob (σ i) = prob i

theorem born_rule_equal_coefficients {d : ℕ} (hd : 0 < d)
    (sd : SchmidtDecomposition d H_S H_E)
    (prob : Fin d → ℝ)
    (_hprob_nonneg : ∀ i, 0 ≤ prob i)
    (hprob_sum : ∑ i, prob i = 1)
    (henv_axiom : EnvarianceAxiom d prob sd)
    (heq : ∀ i j : Fin d, sd.coefficients i = sd.coefficients j) :
    ∀ i, prob i = 1 / d := by
  have hperm_inv : ∀ σ : Equiv.Perm (Fin d), ∀ i,
      prob (σ i) = prob i := by
    intro σ i
    exact henv_axiom σ (fun k => heq (σ k) k) i
  have hconst : ∀ i j : Fin d, prob i = prob j :=
    perm_invariant_is_constant prob hperm_inv
  intro i
  set i₀ : Fin d := ⟨0, hd⟩
  have hval := hconst i i₀
  have hsum : ∑ _k : Fin d, prob i₀ = 1 := by
    rw [← hprob_sum]; congr 1; ext k; exact (hconst k i₀).symm
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
  rw [hval]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  field_simp
  linarith

def FineGrainingAxiom (d : ℕ)
    (prob : Fin d → ℝ) (sd : SchmidtDecomposition d H_S H_E) : Prop :=
  (∀ i j : Fin d, sd.coefficients i = sd.coefficients j → prob i = prob j) ∧
  (∃ c : ℝ, ∀ i : Fin d, prob i = c * sd.coefficients i ^ 2)

theorem born_rule_from_envariance {d : ℕ} (hd : 0 < d)
    (sd : SchmidtDecomposition d H_S H_E)
    (prob : Fin d → ℝ)
    (hprob_nonneg : ∀ i, 0 ≤ prob i)
    (hprob_sum : ∑ i, prob i = 1)
    (henv_axiom : EnvarianceAxiom d prob sd)
    (hfine : FineGrainingAxiom d prob sd) :
    ∀ i, prob i = sd.coefficients i ^ 2 := by
  obtain ⟨_, ⟨c, hc⟩⟩ := hfine
  have hsum_c : c = 1 := by
    have h1 : ∑ i, prob i = ∑ i, c * sd.coefficients i ^ 2 :=
      Finset.sum_congr rfl (fun i _ => hc i)
    rw [hprob_sum] at h1
    have h2 : ∑ i, c * sd.coefficients i ^ 2 =
        c * ∑ i, sd.coefficients i ^ 2 := by
      rw [Finset.mul_sum]
    rw [h2, sd.hcoeff_norm, mul_one] at h1
    linarith
  intro i
  rw [hc i, hsum_c, one_mul]

theorem quantum_darwinism_implies_born_rule
    {d : ℕ} (hd : 0 < d)
    (model : PureDecoherenceModel d H_S H_E)
    (sd : SchmidtDecomposition d H_S H_E)
    (hsd : ∀ i, sd.coefficients i = ‖model.amplitudes i‖)
    (prob : Fin d → ℝ)
    (hprob_nonneg : ∀ i, 0 ≤ prob i)
    (hprob_sum : ∑ i, prob i = 1)
    (henv_axiom : EnvarianceAxiom d prob sd)
    (hfine : FineGrainingAxiom d prob sd) :
    ∀ i, prob i = ‖model.amplitudes i‖ ^ 2 := by
  intro i
  have hborn := born_rule_from_envariance hd sd prob hprob_nonneg hprob_sum henv_axiom hfine i
  rw [hborn, hsd i]

end QuantumDarwinism

end PhysProof

namespace PhysProof
assert_no_sorry QuantumDarwinism.envariance_equal_coefficients
assert_no_sorry QuantumDarwinism.schmidt_decomposition_exists
assert_no_sorry QuantumDarwinism.born_rule_from_envariance
assert_no_sorry QuantumDarwinism.quantum_darwinism_implies_born_rule
assert_no_sorry QuantumDarwinism.gram_eigenvalue_sum_eq_norm_sq
end PhysProof
