/-
Copyright (c) 2026 Alex Meiburg. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Alex Meiburg
-/
import QuantumInfo.Finite.Entropy.Relative
import QuantumInfo.ForMathlib.HermitianMat.Sqrt
import PhysProof.ThirdParty.DeepMind.PaperLib.InformationTheory.Quantum.PositiveDataProcessing
import PhysProof.ThirdParty.DeepMind.PaperLib.InformationTheory.QuantumEntropy.SandwichedRenyi
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.PosSemidef

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {d d₁ d₂ d₃ : Type*}
variable [Fintype d] [Fintype d₁] [Fintype d₂] [Fintype d₃]
variable [DecidableEq d] [DecidableEq d₁] [DecidableEq d₂] [DecidableEq d₃]
variable {dA dB dC dA₁ dA₂ : Type*}
variable [Fintype dA] [Fintype dB] [Fintype dC] [Fintype dA₁] [Fintype dA₂]
variable [DecidableEq dA] [DecidableEq dB] [DecidableEq dC] [DecidableEq dA₁] [DecidableEq dA₂]
variable {𝕜 : Type*} [RCLike 𝕜]
variable {α : ℝ} {ρ σ : MState d}

open scoped InnerProductSpace RealInnerProductSpace HermitianMat

/-!
# DPI (Data Processing Inequality)

The Data Processing Inequality (DPI) for the sandwiched Rényi relative entropy, and
as a consequence, the quantum relative entropy.
-/

open scoped Matrix ComplexOrder
open BigOperators

/-- The weighted norm \|X\|_{p, σ} defined in the paper. -/
noncomputable def weighted_norm (p : ℝ) (σ : MState d) (X : Matrix d d ℂ) : ℝ :=
  let σ_pow : HermitianMat d ℂ := σ.M.cfc (fun x => x ^ (1 / (2 * p)))
  schattenNorm (σ_pow.mat * X * σ_pow.mat) p

/-- The spectral norm (operator norm) of a matrix. -/
noncomputable def spectralNorm_mat (A : Matrix d d ℂ) : ℝ :=
  if h : Finset.univ.Nonempty then
    let A_dag_A : HermitianMat d ℂ := ⟨A.conjTranspose * A, by
      have h := Matrix.isHermitian_mul_conjTranspose_self A.conjTranspose
      rwa [Matrix.conjTranspose_conjTranspose] at h⟩
    Real.sqrt ((Finset.univ.image A_dag_A.H.eigenvalues).max' (Finset.Nonempty.image h _))
  else 0

/-- The weighted norm for p = \infty. -/
noncomputable def weighted_norm_infty (_ : MState d) (X : Matrix d d ℂ) : ℝ :=
  spectralNorm_mat X

/-- The map Γ_σ(X) = σ^{1/2} X σ^{1/2}. -/
noncomputable def Gamma (σ : MState d) (X : Matrix d d ℂ) : Matrix d d ℂ :=
  let σ_half : HermitianMat d ℂ := σ.M.cfc (fun x => x ^ (1/2 : ℝ))
  σ_half.mat * X * σ_half.mat

/-- The inverse map Γ_σ^{-1}(X) = σ^{-1/2} X σ^{-1/2}. -/
noncomputable def Gamma_inv (σ : MState d) (X : Matrix d d ℂ) : Matrix d d ℂ :=
  let σ_inv_half : HermitianMat d ℂ := σ.M.cfc (fun x => x ^ (-1/2 : ℝ))
  σ_inv_half.mat * X * σ_inv_half.mat

/-- The operator T = Γ_{Φ(σ)}^{-1} ∘ Φ ∘ Γ_σ. -/
noncomputable def T_op (Φ : CPTPMap d d₂) (σ : MState d) (X : Matrix d d ℂ) : Matrix d₂ d₂ ℂ :=
  Gamma_inv (Φ σ) (Φ.map (Gamma σ X))

/-- The induced norm of a map Ψ: M_d -> M_d2 with respect to weighted norms. -/
noncomputable def induced_norm (p : ℝ) (σ : MState d) (Φ : CPTPMap d d₂) (Ψ : Matrix d d ℂ → Matrix d₂ d₂ ℂ) : ℝ :=
  sSup { weighted_norm p (Φ σ) (Ψ X) / weighted_norm p σ X | (X : Matrix d d ℂ) (_ : weighted_norm p σ X ≠ 0) }

/-
The induced norm of a map Ψ with respect to the weighted infinity norm.
-/
noncomputable def induced_norm_infty_map (σ : MState d) (Φ : CPTPMap d d₂) (Ψ : Matrix d d ℂ → Matrix d₂ d₂ ℂ) : ℝ :=
  sSup { weighted_norm_infty (Φ σ) (Ψ X) / weighted_norm_infty σ X | (X : Matrix d d ℂ) (_ : weighted_norm_infty σ X ≠ 0) }

/-
The operator T = Γ_{Φ(σ)}^{-1} ∘ Φ ∘ Γ_σ as a linear map.
-/
noncomputable def T_map (σ : MState d) (Φ : CPTPMap d d₂) : MatrixMap d d₂ ℂ :=
  { toFun := fun X => T_op Φ σ X,
    map_add' := fun X Y => by
      unfold T_op Gamma Gamma_inv
      simp [Matrix.mul_add, Matrix.add_mul]
    map_smul' := fun c X => by
      unfold T_op
      simp
      unfold Gamma Gamma_inv
      simp [mul_assoc]
  }

/-
Gamma_map is the conjugation by the square root of sigma.
-/
noncomputable def Gamma_map (σ : MState d) : MatrixMap d d ℂ :=
  MatrixMap.conj (σ.M.cfc (fun x => x ^ (1/2 : ℝ))).mat

lemma Gamma_map_eq (σ : MState d) (X : Matrix d d ℂ) :
    Gamma_map σ X = Gamma σ X := by
  ext; simp [ Gamma_map, Gamma ];
  apply_rules [ IsSelfAdjoint.cfc ]

/-
Gamma_map is completely positive.
-/
lemma Gamma_map_CP (σ : MState d) : (Gamma_map σ).IsCompletelyPositive := by
  have := @MatrixMap.conj_isCompletelyPositive;
  exact this _

/-
Gamma_inv_map is the conjugation by the inverse square root of sigma.
-/
noncomputable def Gamma_inv_map (σ : MState d) : MatrixMap d d ℂ :=
  MatrixMap.conj (σ.M.cfc (fun x => x ^ (-1/2 : ℝ))).mat

lemma Gamma_inv_map_eq (σ : MState d) (X : Matrix d d ℂ) :
    Gamma_inv_map σ X = Gamma_inv σ X := by
  simp [Gamma_inv_map, Gamma_inv];
  congr;
  apply IsSelfAdjoint.cfc

/-
The inverse square root of sigma.
-/
noncomputable def sigma_inv_sqrt (σ : MState d) : Matrix d d ℂ :=
  (σ.M.cfc (fun x => x ^ (-1/2 : ℝ))).mat

/-
Gamma_inv_map is conjugation by sigma_inv_sqrt.
-/
lemma Gamma_inv_map_eq_conj (σ : MState d) :
    Gamma_inv_map σ = MatrixMap.conj (sigma_inv_sqrt σ) := by
  exact rfl

/-
Gamma_inv_map is completely positive.
-/
lemma Gamma_inv_map_CP (σ : MState d) : (Gamma_inv_map σ).IsCompletelyPositive := by
  exact MatrixMap.conj_isCompletelyPositive (σ.M.cfc (fun x => x ^ (-1 / 2 : ℝ))).mat

/-
T_map is the composition of Gamma_inv_map, Phi, and Gamma_map.
-/
lemma T_map_eq_comp (σ : MState d) (Φ : CPTPMap d d₂) :
    T_map σ Φ = (Gamma_inv_map (Φ σ)).comp (Φ.map.comp (Gamma_map σ)) := by
  ext;
  unfold T_map;
  simp [T_op]
  congr! 1;
  · exact funext fun x => Gamma_inv_map_eq ( Φ σ ) x ▸ rfl;
  · rw [ Gamma_map_eq ]

/-
T_map is completely positive.
-/
lemma T_is_CP (σ : MState d) (Φ : CPTPMap d d₂) :
    (T_map σ Φ).IsCompletelyPositive := by
  rw [ T_map_eq_comp ];
  apply MatrixMap.IsCompletelyPositive.comp;
  · apply MatrixMap.IsCompletelyPositive.comp;
    · exact Gamma_map_CP σ;
    · exact Φ.cp;
  · exact Gamma_inv_map_CP (Φ σ)

/-
T_map is positive.
-/
lemma T_is_positive (σ : MState d) (Φ : CPTPMap d d₂) :
    (T_map σ Φ).IsPositive := by
  exact T_is_CP σ Φ |> fun h => h.IsPositive

/-
The weighted 1-norm of X is the trace norm of Gamma(X).
-/
lemma weighted_norm_one_eq_trace_norm_Gamma (σ : MState d) (X : Matrix d d ℂ) :
    weighted_norm 1 σ X = schattenNorm (Gamma σ X) 1 := by
  unfold weighted_norm Gamma;
  norm_num

/-
The induced norm of a super-operator between weighted Schatten spaces.
-/
noncomputable def general_induced_norm
    (p q : ℝ) (σ : MState d) (σ' : MState d₂)
    (Ψ : MatrixMap d d₂ ℂ) : ℝ :=
  sSup { weighted_norm q σ' (Ψ X) / weighted_norm p σ X | (X : Matrix d d ℂ) (_ : weighted_norm p σ X ≠ 0) }

/-
Multiplication property for HermitianMat functional calculus.
-/
lemma HermitianMat.cfc_mul {d : Type*} [Fintype d] [DecidableEq d]
    (A : HermitianMat d ℂ) (f g : ℝ → ℝ) :
    (A.cfc f).mat * (A.cfc g).mat = (A.cfc (fun x => f x * g x)).mat := by
  symm
  apply mat_cfc_mul

/-
Gamma of identity is sigma.
-/
lemma Gamma_one (σ : MState d) : Gamma σ 1 = σ.M.mat := by
  have h_gamma_one : (σ.M.cfc (fun x => x ^ (1 / 2 : ℝ))).mat *
      (σ.M.cfc (fun x => x ^ (1 / 2 : ℝ))).mat =
      (σ.M.cfc (fun x => x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ))).mat :=
    (HermitianMat.mat_cfc_mul σ.M (fun x => x ^ (1 / 2 : ℝ)) (fun x => x ^ (1 / 2 : ℝ))).symm
  have h_eq : ∀ x ∈ spectrum ℝ σ.M.mat, Real.sqrt x * Real.sqrt x = x := fun x hx =>
    Real.mul_self_sqrt (Matrix.PosSemidef.pos_of_mem_spectrum σ.psd x (spectrum.mem_iff.mp hx))
  have h_cfc : (σ.M.cfc (fun x => x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ))).mat = σ.M.mat := by
    calc (σ.M.cfc (fun x => x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ))).mat
        = cfc (fun x => Real.sqrt x * Real.sqrt x) σ.M.mat := by
          simp only [HermitianMat.mat_cfc, ← Real.sqrt_eq_rpow]
      _ = cfc (id : ℝ → ℝ) σ.M.mat := cfc_congr h_eq
      _ = σ.M.mat := cfc_id (ha := σ.M.prop) ℝ σ.M.mat
  rw [← h_cfc, ← h_gamma_one]
  unfold Gamma
  simp only [Matrix.mul_one]

/-
Gamma inverse of sigma is identity.
-/
lemma Gamma_inv_self (σ : MState d) (hσ : σ.m.PosDef) :
    Gamma_inv σ σ.M.mat = 1 := by
  -- We use `HermitianMat.cfc_mul` and the fact that $x^{-1/2} * x * x^{-1/2} = 1$ for $x > 0$.
  have h_gamma_inv_sigma : (σ.M.cfc (fun x => x ^ (-1/2 : ℝ))).mat * (σ.M.mat) * (σ.M.cfc (fun x => x ^ (-1/2 : ℝ))).mat = (σ.M.cfc (fun x => x ^ (-1/2 : ℝ) * x * x ^ (-1/2 : ℝ))).mat := by
    have h_gamma_inv_sigma : (σ.M.cfc (fun x => x ^ (-1/2 : ℝ))).mat * (σ.M.cfc id).mat * (σ.M.cfc (fun x => x ^ (-1/2 : ℝ))).mat = (σ.M.cfc (fun x => x ^ (-1/2 : ℝ) * x * x ^ (-1/2 : ℝ))).mat := by
      have h_gamma_inv_sigma : ∀ (f g h : ℝ → ℝ), ContinuousOn f (spectrum ℝ σ.M.mat) → ContinuousOn g (spectrum ℝ σ.M.mat) → ContinuousOn h (spectrum ℝ σ.M.mat) → (σ.M.cfc f).mat * (σ.M.cfc g).mat * (σ.M.cfc h).mat = (σ.M.cfc (fun x => f x * g x * h x)).mat := by
        intro f g h hf hg hh
        have h_gamma_inv_sigma : (σ.M.cfc f).mat * (σ.M.cfc g).mat = (σ.M.cfc (fun x => f x * g x)).mat := by
          symm
          convert HermitianMat.mat_cfc_mul σ.M f g using 1;
        rw [ h_gamma_inv_sigma, ← HermitianMat.mat_cfc_mul ];
        congr! 2
      have h : ∀ x ∈ spectrum ℝ σ.M.mat, x ≠ 0 := by
        norm_num
        intro x hx h_zero
        have h_eigenvalue : ∃ v : d → ℂ, v ≠ 0 ∧ σ.m.mulVec v = x • v := by
          simp_all [ spectrum.mem_iff]
          contrapose! hx;
          exact Matrix.PosDef.isUnit hσ;
        obtain ⟨ v, hv_ne_zero, hv_eigenvalue ⟩ := h_eigenvalue
        rw [Matrix.posDef_iff_dotProduct_mulVec] at hσ
        have := hσ.2 hv_ne_zero
        simp [hv_eigenvalue, h_zero] at this
      apply h_gamma_inv_sigma
      · fun_prop
      · fun_prop
      · fun_prop
    convert h_gamma_inv_sigma using 1;
    ext i j ; simp [ Matrix.mul_apply]
  -- Since $x^{-1/2} * x * x^{-1/2} = 1$ for $x > 0$, we have $(σ.M.cfc (fun x => x ^ (-1/2 : ℝ))).mat * (σ.M.mat) * (σ.M.cfc (fun x => x ^ (-1/2 : ℝ))).mat = (σ.M.cfc (fun x => 1)).mat$.
  have h_gamma_inv_sigma_simplified : (σ.M.cfc (fun x => x ^ (-1/2 : ℝ))).mat * (σ.M.mat) * (σ.M.cfc (fun x => x ^ (-1/2 : ℝ))).mat = (σ.M.cfc (fun x => 1)).mat := by
    convert h_gamma_inv_sigma using 1;
    congr! 1;
    -- Since $x^{-1/2} * x * x^{-1/2} = 1$ for all $x > 0$, the functions are equal.
    have h_eq : ∀ x : ℝ, 0 < x → x ^ (-1 / 2 : ℝ) * x * x ^ (-1 / 2 : ℝ) = 1 := by
      intro x hx
      ring_nf
      norm_num [ hx.ne' ];
      rw [ ← Real.rpow_natCast, ← Real.rpow_mul hx.le ] ; norm_num [ hx.ne' ];
      rw [ Real.rpow_neg_one, inv_mul_cancel₀ hx.ne' ];
    exact Eq.symm (HermitianMat.cfc_congr_of_posDef hσ h_eq);
  simpa only [Gamma_inv, HermitianMat.cfc_const, one_smul, HermitianMat.mat_one] using
    h_gamma_inv_sigma_simplified

/-
The matrix of the output state is the map applied to the input matrix.
-/
lemma CPTPMap_apply_MState_M (Φ : CPTPMap d d₂) (σ : MState d) :
    (Φ σ).M.mat = Φ.map σ.M.mat := by
  exact rfl

/-
The map T is unital.
-/
theorem T_map_unital (σ : MState d) (Φ : CPTPMap d d₂) (hΦσ : (Φ σ).m.PosDef) :
    (T_map σ Φ) 1 = 1 := by
  dsimp [T_map, T_op]
  rw [Gamma_one σ]
  rw [← CPTPMap_apply_MState_M]
  rw [Gamma_inv_self (Φ σ) hΦσ]

/-
The map T is completely positive.
-/
theorem T_map_is_CP_proof (σ : MState d) (Φ : CPTPMap d d₂) :
    (T_map σ Φ).IsCompletelyPositive := by
  apply T_is_CP

/-
Gamma composed with Gamma inverse is identity.
-/
lemma Gamma_Gamma_inv (σ : MState d) (hσ : σ.m.PosDef) (X : Matrix d d ℂ) :
    Gamma σ (Gamma_inv σ X) = X := by
  -- By definition of Gamma and Gamma_inv, we can simplify the expression.
  have h_simp : (σ.M.cfc (fun x => x ^ (1 / 2 : ℝ))).mat * (σ.M.cfc (fun x => x ^ (-1 / 2 : ℝ))).mat = 1 := by
    symm
    convert HermitianMat.mat_cfc_mul _ _ _ using 1;
    · have h_gamma_gamma_inv : ∀ x ∈ spectrum ℝ σ.M.mat, x ^ (1 / 2 : ℝ) * x ^ (-1 / 2 : ℝ) = 1 := by
        intro x hx
        have hx_pos : 0 < x := by
          have := (Matrix.posDef_iff_dotProduct_mulVec.mp hσ).2;
          obtain ⟨v, hv⟩ : ∃ v : d → ℂ, v ≠ 0 ∧ σ.m.mulVec v = x • v := by
            rw [ spectrum.mem_iff ] at hx;
            simp_all [ Matrix.isUnit_iff_isUnit_det ];
            obtain ⟨ v, hv ⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hx;
            simp_all [ sub_eq_iff_eq_add, Matrix.sub_mulVec ];
            exact ⟨ v, hv.1, hv.2.symm.trans ( by ext i; erw [ Matrix.mulVec_diagonal ] ; aesop ) ⟩;
          specialize this hv.1;
          simp_all [ dotProduct];
          simp_all [ mul_assoc, mul_comm];
          simp_all [ mul_left_comm ( v _ ), Complex.mul_conj, Complex.normSq_eq_norm_sq ];
          norm_cast at this;
          exact lt_of_not_ge fun hx' => this.not_ge <| Finset.sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg hx' <| sq_nonneg _;
        rw [ ← Real.rpow_add hx_pos ] ; norm_num;
      rw [HermitianMat.cfc_congr (g := fun x ↦ 1)]
      · rw [ HermitianMat.cfc_const ]
        norm_num
      · exact fun x hx => h_gamma_gamma_inv x hx;
  unfold Gamma Gamma_inv; simp_all [ ← mul_assoc ] ;
  simp_all [ mul_assoc, mul_eq_one_comm.mp h_simp ]

/-
If a Hermitian matrix is bounded by M*I, then all its eigenvalues are at most M.
-/
theorem HermitianMat.le_smul_one_imp_eigenvalues_le (A : HermitianMat d ℂ) (M : ℝ)
    (h : A ≤ M • (1 : HermitianMat d ℂ)) (i : d) :
    A.H.eigenvalues i ≤ M := by
  -- By definition of eigenvalues, for any unit vector $v$, we have $\langle v, A v \rangle \leq M$.
  have h_eigenvalue_le_M_step : ∀ (v : EuclideanSpace ℂ d), ‖v‖ = 1 → ⟪v, .toLp 2 <| A.mat.mulVec v⟫_ℂ ≤ M := by
    intro v hv
    have h_inner : ⟪v, .toLp 2 <| A.mat.mulVec v⟫_ℂ ≤ ⟪v, .toLp 2 <| (M • 1 : Matrix d d ℂ).mulVec v⟫_ℂ := by
      have h_inner : ⟪v, .toLp 2 <| ((M • 1 : Matrix d d ℂ) - A.mat).mulVec v⟫_ℂ ≥ 0 := by
        have h_inner_le_M : ∀ (X : HermitianMat d ℂ), X ≥ 0 → ∀ (v : EuclideanSpace ℂ d), ⟪v, .toLp 2 <| X.mat.mulVec v⟫_ℂ ≥ 0 := by
          intro X hX v
          rw [ge_iff_le, HermitianMat.zero_le_iff, Matrix.posSemidef_iff_dotProduct_mulVec] at hX
          have := hX.2 v.ofLp
          rw [ge_iff_le, EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, dotProduct_comm]
          exact this
        have hX : 0 ≤ M • (1 : HermitianMat d ℂ) - A := sub_nonneg.mpr h
        simpa only [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one] using
          h_inner_le_M (M • (1 : HermitianMat d ℂ) - A) hX v
      simp_all [ Matrix.sub_mulVec]
    simp_all [ EuclideanSpace.norm_eq ];
    convert h_inner using 1;
    simp [ Matrix.mulVec, dotProduct, inner ];
    simp [ Matrix.one_apply,mul_assoc];
    simp [ ← Finset.mul_sum];
    simp [ Complex.mul_conj, Complex.normSq_eq_norm_sq ];
    norm_cast ; aesop;
  have := A.H.eigenvectorBasis.orthonormal;
  have := this.1 i;
  have := h_eigenvalue_le_M_step ( A.H.eigenvectorBasis i ) this;
  rw [ show A.mat.mulVec _ = ( Matrix.IsHermitian.eigenvalues A.H i : ℂ ) • ( Matrix.IsHermitian.eigenvectorBasis A.H i ) from ?_ ] at this;
  · simp_all
  · convert A.H.mulVec_eigenvectorBasis i using 1

set_option maxHeartbeats 400000 in
open MatrixOrder in
/-
If all eigenvalues of a Hermitian matrix are at most M, then the matrix is bounded by M*I.
-/
theorem HermitianMat.eigenvalues_le_imp_le_smul_one (A : HermitianMat d ℂ) (M : ℝ)
    (h : ∀ i, A.H.eigenvalues i ≤ M) :
    A ≤ M • (1 : HermitianMat d ℂ) := by
  let U : Matrix d d ℂ := A.H.eigenvectorUnitary
  let D : HermitianMat d ℂ := HermitianMat.diagonal ℂ A.H.eigenvalues
  have hU_unitary : U * star U = 1 := by simp [U]
  have hA_eq : A.mat = U * D.mat * star U := A.H.spectral_theorem
  have hD_le : D ≤ M • (1 : HermitianMat d ℂ) := by
    rw [HermitianMat.le_iff]
    have hsub : (M • (1 : HermitianMat d ℂ) - D).mat =
        Matrix.diagonal (fun i => ((M - A.H.eigenvalues i : ℝ) : ℂ)) := by
      ext i j
      rw [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one,
        Matrix.sub_apply, Matrix.smul_apply]
      dsimp only [D]
      rw [HermitianMat.diagonal_mat]
      by_cases hij : i = j
      · subst hij
        simp [Matrix.one_apply_eq, Complex.real_smul]
      · simp [Matrix.one_apply_ne hij, hij]
    rw [hsub, Matrix.posSemidef_diagonal_iff]
    intro i
    exact RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr (h i))
  have hA_le : U * D.mat * star U ≤ U * (M • (1 : HermitianMat d ℂ)).mat * star U := by
    have hconj := HermitianMat.conj_mono (M := U) hD_le
    simpa only [HermitianMat.conj, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Matrix.star_eq_conjTranspose] using Subtype.coe_le_coe.mpr hconj
  rw [← hA_eq] at hA_le
  simp only [HermitianMat.mat_smul, HermitianMat.mat_one, Algebra.mul_smul_comm, mul_one,
    Algebra.smul_mul_assoc, hU_unitary] at hA_le
  exact hA_le

/-- The block matrix [[1, X], [X†, X†X]] is positive semidefinite. -/
theorem block_matrix_posSemidef {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    (X : Matrix k n ℂ) (Y : Matrix k m ℂ):
    (Matrix.fromBlocks (Yᴴ * Y) (Yᴴ * X) (Xᴴ * Y) (Xᴴ * X)).PosSemidef := by
  set Z : Matrix (m ⊕ n) (m ⊕ n) ℂ := Matrix.fromBlocks (Yᴴ * Y) (Yᴴ * X) (Xᴴ * Y) (Xᴴ * X)
  have hZ : Z = Matrix.fromBlocks (m := k) Yᴴ 0 Xᴴ 0 * Matrix.fromBlocks Y X 0 0 := by
    simp only [Z]
    have := Matrix.fromBlocks_multiply Yᴴ (0 : Matrix m k ℂ) Xᴴ (0 : Matrix n k ℂ)
      Y X (0 : Matrix k m ℂ) (0 : Matrix k n ℂ)
    simp at this
    exact this.symm
  have hZ : Z = (Matrix.fromBlocks (o := k) Y X 0 0)ᴴ * Matrix.fromBlocks Y X 0 0 := by
    rw [hZ, Matrix.fromBlocks_conjTranspose]
    simp
  rw [hZ]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem block_matrix_one_posSemidef {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (X : Matrix m n ℂ) :
    (Matrix.fromBlocks 1 X Xᴴ (Xᴴ * X)).PosSemidef := by
  simpa using block_matrix_posSemidef X (1 : Matrix m m ℂ)

section DPIProofHelpers

set_option backward.isDefEq.respectTransparency true

open Filter Topology
open scoped MatrixOrder Matrix.Norms.L2Operator

private lemma dpi_l2_opNorm_cfc_le {k : Type*} [Fintype k] [DecidableEq k]
    {Q : Matrix k k ℂ} (hQ : Q.IsHermitian) {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ i : k, |f (hQ.eigenvalues i)| ≤ M) :
    ‖cfc f Q‖ ≤ M := by
  rw [hQ.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg hM).mpr fun i => ?_
  simpa [Complex.norm_real] using hf i

private lemma dpi_schattenNorm_mul_le_opNorm_mul {k : Type*} [Fintype k] [DecidableEq k]
    {p : ℝ} (hp : 0 < p) (K X : Matrix k k ℂ) :
    Matrix.schattenNorm p (K * X) ≤ ‖K‖ * Matrix.schattenNorm p X := by
  have hsv : ∀ i : Fin (Fintype.card k),
      (K * X).toEuclideanLin.singularValues i ≤ ‖K‖ * X.toEuclideanLin.singularValues i := by
    intro i
    have hG : (Xᴴ * X).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self X
    have hquad : ∀ x : EuclideanSpace ℂ k,
        ‖(K * X).toEuclideanLin x‖ ^ 2 ≤
          ‖K‖ ^ 2 * RCLike.re ⟪(Xᴴ * X).toEuclideanLin x, x⟫_ℂ := by
      intro x
      have hmul : (K * X).toEuclideanLin x = K.toEuclideanLin (X.toEuclideanLin x) := by
        simp [Matrix.toEuclideanLin]
      have hnorm : ‖(K * X).toEuclideanLin x‖ ≤ ‖K‖ * ‖X.toEuclideanLin x‖ := by
        rw [hmul, Matrix.l2_opNorm_def]
        exact ContinuousLinearMap.le_opNorm _ (X.toEuclideanLin x)
      have hgram : RCLike.re ⟪(Xᴴ * X).toEuclideanLin x, x⟫_ℂ = ‖X.toEuclideanLin x‖ ^ 2 := by
        have hcomp : (Xᴴ * X).toEuclideanLin =
            LinearMap.adjoint X.toEuclideanLin ∘ₗ X.toEuclideanLin := by
          rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
          simp [Matrix.toEuclideanLin]
        rw [hcomp, LinearMap.comp_apply, LinearMap.adjoint_inner_left, inner_self_eq_norm_sq]
      rw [hgram, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hle := Matrix.singularValues_toEuclideanLin_le_of_norm_sq_le_re_inner
      (sq_nonneg ‖K‖) hG hquad i.val
    rw [Real.sqrt_sq (norm_nonneg K)] at hle
    have hGsv : (Xᴴ * X).toEuclideanLin.singularValues i =
        X.toEuclideanLin.singularValues i ^ 2 := by
      rw [Matrix.singularValues_toEuclideanLin_of_posSemidef hG i]
      have hcomp : (Xᴴ * X).toEuclideanLin =
          LinearMap.adjoint X.toEuclideanLin ∘ₗ X.toEuclideanLin := by
        rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
        simp [Matrix.toEuclideanLin]
      have hsq := X.toEuclideanLin.sq_singularValues_fin finrank_euclideanSpace i
      rw [hsq]
      have hsym_eq : ∀ {S₁ S₂ : EuclideanSpace ℂ k →ₗ[ℂ] EuclideanSpace ℂ k}
          (h₁ : S₁.IsSymmetric) (h₂ : S₂.IsSymmetric), S₁ = S₂ →
          h₁.eigenvalues finrank_euclideanSpace i = h₂.eigenvalues finrank_euclideanSpace i := by
        rintro S₁ _ h₁ h₂ rfl; rfl
      exact hsym_eq _ _ hcomp
    rw [hGsv, Real.sqrt_sq (X.toEuclideanLin.singularValues_nonneg i)] at hle
    exact hle
  rw [Matrix.schattenNorm_def, Matrix.schattenNorm_def]
  have hsum :
      ∑ i : Fin (Fintype.card k), ((K * X).toEuclideanLin.singularValues i) ^ p ≤
        ‖K‖ ^ p * ∑ i : Fin (Fintype.card k), (X.toEuclideanLin.singularValues i) ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Real.mul_rpow (norm_nonneg K) (X.toEuclideanLin.singularValues_nonneg i)]
    exact Real.rpow_le_rpow ((K * X).toEuclideanLin.singularValues_nonneg i) (hsv i) hp.le
  have hnn : 0 ≤ ∑ i : Fin (Fintype.card k), ((K * X).toEuclideanLin.singularValues i) ^ p :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg ((K * X).toEuclideanLin.singularValues_nonneg i) p
  have hnnX : 0 ≤ ∑ i : Fin (Fintype.card k), (X.toEuclideanLin.singularValues i) ^ p :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (X.toEuclideanLin.singularValues_nonneg i) p
  calc (∑ i : Fin (Fintype.card k), ((K * X).toEuclideanLin.singularValues i) ^ p) ^ (1 / p)
      ≤ (‖K‖ ^ p * ∑ i : Fin (Fintype.card k), (X.toEuclideanLin.singularValues i) ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow hnn hsum (one_div_pos.mpr hp).le
    _ = ‖K‖ * (∑ i : Fin (Fintype.card k), (X.toEuclideanLin.singularValues i) ^ p) ^ (1 / p) := by
        rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg K) p) hnnX,
          ← Real.rpow_mul (norm_nonneg K), mul_one_div_cancel hp.ne', Real.rpow_one]

private lemma dpi_cfc_sqrt_mul_self {k : Type*} [Fintype k] [DecidableEq k]
    {P : Matrix k k ℂ} (hP : P.PosSemidef) :
    cfc Real.sqrt P * cfc Real.sqrt P = P := by
  rw [← cfc_mul Real.sqrt Real.sqrt P]
  calc cfc (fun x : ℝ => Real.sqrt x * Real.sqrt x) P
      = cfc (id : ℝ → ℝ) P := by
        refine cfc_congr fun x hx => ?_
        rw [hP.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
        obtain ⟨i, rfl⟩ := hx
        exact Real.mul_self_sqrt (hP.eigenvalues_nonneg i)
    _ = P := cfc_id (ha := hP.isHermitian.isSelfAdjoint) ℝ P

private lemma dpi_schattenNorm_eq_trace_rpow {k : Type*} [Fintype k] [DecidableEq k]
    {P Q : Matrix k k ℂ} (hP : P.PosSemidef) (f : ℝ → ℝ) {α : ℝ} (hα : 0 < α) :
    Matrix.schattenNorm (2 * α) (cfc f Q * cfc Real.sqrt P) =
      (RCLike.re (cfc (fun x : ℝ => x ^ α) (cfc f Q * P * cfc f Q)).trace) ^ (1 / (2 * α)) := by
  let S : Matrix k k ℂ := cfc f Q
  let R : Matrix k k ℂ := cfc Real.sqrt P
  let X : Matrix k k ℂ := S * R
  let M : Matrix k k ℂ := S * P * S
  have hS_herm : S.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate f Q)
  have hR_herm : R.IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.sqrt P)
  have hXX : X * Xᴴ = M := by
    simp only [X, M, Matrix.conjTranspose_mul, hS_herm.eq, hR_herm.eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R R S, dpi_cfc_sqrt_mul_self hP]
  have hM_psd : M.PosSemidef := by
    simpa only [M, hS_herm.eq] using hP.mul_mul_conjTranspose_same S
  have habs : CFC.abs Xᴴ = cfc Real.sqrt M := by
    rw [CFC.abs, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, hXX,
      CFC.sqrt_eq_real_sqrt _ hM_psd.nonneg, cfcₙ_eq_cfc]
  have hpow : (CFC.abs Xᴴ) ^ (2 * α) = cfc (fun x : ℝ => x ^ α) M := by
    rw [habs, CFC.rpow_eq_cfc_real (Matrix.posSemidef_cfc_of_nonneg fun t _ => Real.sqrt_nonneg t).nonneg]
    rw [← cfc_comp' (fun x : ℝ => x ^ (2 * α)) Real.sqrt M
      ((M.finite_real_spectrum.image _).continuousOn _)
      (M.finite_real_spectrum.continuousOn _) hM_psd.isHermitian.isSelfAdjoint]
    refine cfc_congr fun x hx => ?_
    rw [hM_psd.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    have hx_nn : 0 ≤ hM_psd.isHermitian.eigenvalues i := hM_psd.eigenvalues_nonneg i
    simp only [Real.sqrt_eq_rpow, ← Real.rpow_mul hx_nn]
    congr 1
    ring
  rw [← Matrix.schattenNorm_conjTranspose (by positivity : 0 < 2 * α) X,
    Matrix.schattenNorm_eq_re_trace_rpow (2 * α) Xᴴ, hpow]

private lemma dpi_opNorm_inv_sqrt_mul_sqrt_le {k : Type*} [Fintype k] [DecidableEq k]
    {P Q : Matrix k k ℂ} (hP : P.PosSemidef) (hQ : Q.PosDef) {C : ℝ} (hC : 0 ≤ C)
    (hCQ : (C • Q - P).PosSemidef) :
    ‖cfc (fun t : ℝ => t ^ (-1 / 2 : ℝ)) Q * cfc Real.sqrt P‖ ≤ Real.sqrt C := by
  let S : Matrix k k ℂ := cfc (fun t : ℝ => t ^ (-1 / 2 : ℝ)) Q
  let R : Matrix k k ℂ := cfc Real.sqrt P
  let Y : Matrix k k ℂ := S * R
  have hS_herm : S.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ Q)
  have hR_herm : R.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ P)
  have hSQS : S * Q * S = 1 := by
    have hmul : S * Q * S = cfc (fun t : ℝ => t ^ (-1 / 2 : ℝ) * t * t ^ (-1 / 2 : ℝ)) Q := by
      calc S * Q * S
          = cfc (fun t : ℝ => t ^ (-1 / 2 : ℝ)) Q * cfc (id : ℝ → ℝ) Q *
              cfc (fun t : ℝ => t ^ (-1 / 2 : ℝ)) Q := by
            rw [cfc_id (ha := hQ.isHermitian.isSelfAdjoint) ℝ Q]
        _ = cfc (fun t : ℝ => t ^ (-1 / 2 : ℝ) * t) Q *
              cfc (fun t : ℝ => t ^ (-1 / 2 : ℝ)) Q := by
            rw [← cfc_mul (fun t : ℝ => t ^ (-1 / 2 : ℝ)) id Q]; rfl
        _ = cfc (fun t : ℝ => t ^ (-1 / 2 : ℝ) * t * t ^ (-1 / 2 : ℝ)) Q := by
            rw [← cfc_mul _ _ Q]
    rw [hmul]
    calc cfc (fun t : ℝ => t ^ (-1 / 2 : ℝ) * t * t ^ (-1 / 2 : ℝ)) Q
        = cfc (fun _ : ℝ => (1 : ℝ)) Q := by
          refine cfc_congr fun t ht => ?_
          rw [hQ.isHermitian.spectrum_real_eq_range_eigenvalues] at ht
          obtain ⟨i, rfl⟩ := ht
          have ht_pos : 0 < hQ.isHermitian.eigenvalues i := hQ.eigenvalues_pos i
          rw [mul_comm (hQ.isHermitian.eigenvalues i ^ (-1 / 2 : ℝ)), mul_assoc,
            ← Real.rpow_add ht_pos]
          norm_num [Real.rpow_neg_one, mul_inv_cancel₀ ht_pos.ne']
      _ = 1 := cfc_const_one (ha := hQ.isHermitian.isSelfAdjoint) ℝ Q
  let W : Matrix k k ℂ := S * P * S
  have hYY : Y * Yᴴ = W := by
    simp only [Y, W, Matrix.conjTranspose_mul, hS_herm.eq, hR_herm.eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R R S, dpi_cfc_sqrt_mul_self hP]
  have hW_psd : W.PosSemidef := by
    simpa only [W, hS_herm.eq] using hP.mul_mul_conjTranspose_same S
  have hCW_psd : (C • (1 : Matrix k k ℂ) - W).PosSemidef := by
    have h1 := hCQ.mul_mul_conjTranspose_same S
    simpa only [hS_herm.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      hSQS, W] using h1
  have hW_norm : ‖W‖ ≤ C := by
    rw [hW_psd.isHermitian.l2_opNorm_eq_norm_eigenvalues]
    refine (pi_norm_le_iff_of_nonneg hC).mpr fun i => ?_
    rw [Real.norm_of_nonneg (hW_psd.eigenvalues_nonneg i)]
    let v : EuclideanSpace ℂ k := hW_psd.isHermitian.eigenvectorBasis i
    have hv_norm : star v.ofLp ⬝ᵥ v.ofLp = 1 := by
      have h1 := hW_psd.isHermitian.eigenvectorBasis.orthonormal.1 i
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K, h1]
      norm_num
    have hquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hCW_psd).2 v.ofLp
    have hWv : W *ᵥ v.ofLp = (hW_psd.isHermitian.eigenvalues i : ℝ) • v.ofLp :=
      hW_psd.isHermitian.mulVec_eigenvectorBasis i
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hWv, dotProduct_sub,
      dotProduct_smul, dotProduct_smul, hv_norm, Complex.real_smul, Complex.real_smul,
      mul_one, mul_one, ← Complex.ofReal_sub] at hquad
    have hre : 0 ≤ C - hW_psd.isHermitian.eigenvalues i := RCLike.ofReal_nonneg.mp hquad
    linarith
  have hsq : ‖Y‖ ^ 2 ≤ (Real.sqrt C) ^ 2 := by
    rw [Real.sq_sqrt hC, sq, ← Matrix.l2_opNorm_conjTranspose Y,
      ← Matrix.l2_opNorm_conjTranspose_mul_self Yᴴ, Matrix.conjTranspose_conjTranspose, hYY]
    exact hW_norm
  exact (sq_le_sq₀ (norm_nonneg Y) (Real.sqrt_nonneg C)).mp hsq

private lemma dpi_exists_C_ge_one (ρ σ : MState d) (hker : σ.M.ker ≤ ρ.M.ker) :
    ∃ C : ℝ, 1 ≤ C ∧ (C • σ.M.mat - ρ.M.mat).PosSemidef := by
  let s_pos : Finset d := Finset.univ.filter (fun i => 0 < σ.M.H.eigenvalues i)
  have hs_ne : s_pos.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hzero : ∀ i : d, σ.M.H.eigenvalues i = 0 := fun i =>
      le_antisymm (not_lt.mp fun hlt => by
        have : i ∈ s_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
        rw [hne] at this; exact Finset.notMem_empty i this) (σ.eigenvalue_nonneg i)
    have htr : σ.M.trace = 0 := by
      rw [← HermitianMat.sum_eigenvalues_eq_trace]
      exact Finset.sum_eq_zero fun i _ => hzero i
    linarith [σ.tr]
  let bmin : ℝ := s_pos.inf' hs_ne σ.M.H.eigenvalues
  have hbmin_pos : 0 < bmin :=
    (Finset.lt_inf'_iff hs_ne).mpr fun i hi => (Finset.mem_filter.mp hi).2
  have hbmin_le_one : bmin ≤ 1 := by
    obtain ⟨i₀, hi₀⟩ := hs_ne
    exact (Finset.inf'_le _ hi₀).trans (σ.eigenvalue_le_one i₀)
  refine ⟨bmin⁻¹, one_le_inv₀ hbmin_pos |>.mpr hbmin_le_one, ?_⟩
  have hρ_le_one : ρ.M ≤ (1 : HermitianMat d ℂ) := by
    simpa using HermitianMat.eigenvalues_le_imp_le_smul_one ρ.M 1 ρ.eigenvalue_le_one
  have hρ_le_supp : ρ.M ≤ σ.M.supportProj := by
    have hconj := HermitianMat.conj_mono (M := σ.M.supportProj.mat) hρ_le_one
    have hlhs : ρ.M.conj σ.M.supportProj.mat = ρ.M := by
      ext1
      rw [HermitianMat.conj_apply_mat, HermitianMat.conjTranspose_mat]
      have hmul : ρ.M.mat * σ.M.supportProj.mat = ρ.M.mat :=
        HermitianMat.mul_supportProj_of_ker_le hker
      have hmul' : σ.M.supportProj.mat * ρ.M.mat = ρ.M.mat := by
        have h := congrArg Matrix.conjTranspose hmul
        rw [Matrix.conjTranspose_mul, σ.M.supportProj.H.eq, ρ.M.H.eq] at h
        exact h
      rw [Matrix.mul_assoc, hmul, hmul']
    have hrhs : (1 : HermitianMat d ℂ).conj σ.M.supportProj.mat = σ.M.supportProj := by
      ext1
      rw [HermitianMat.conj_apply_mat, HermitianMat.conjTranspose_mat, HermitianMat.mat_one,
        Matrix.mul_one, HermitianMat.supportProj_eq_cfc, HermitianMat.mat_cfc, ← cfc_mul]
      refine cfc_congr fun x _ => ?_
      by_cases hx : x = 0 <;> simp [hx]
    rwa [hlhs, hrhs] at hconj
  have hsupp_le : σ.M.supportProj ≤ bmin⁻¹ • σ.M := by
    have h1 : bmin • σ.M.supportProj ≤ σ.M := by
      rw [HermitianMat.le_iff]
      have heq : σ.M - bmin • σ.M.supportProj =
          σ.M.cfc (fun t => t - bmin * (if t = 0 then 0 else 1)) := by
        ext1
        rw [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.supportProj_eq_cfc,
          HermitianMat.mat_cfc, HermitianMat.mat_cfc]
        nth_rw 1 [← cfc_id (ha := σ.M.H.isSelfAdjoint) ℝ σ.M.mat]
        rw [← cfc_smul bmin (fun t : ℝ => if t = 0 then (0 : ℝ) else 1) σ.M.mat,
          ← cfc_sub (id : ℝ → ℝ) (fun t : ℝ => bmin • (if t = 0 then (0 : ℝ) else 1)) σ.M.mat]
        refine cfc_congr fun t _ => ?_
        simp only [id_eq, smul_eq_mul]
      rw [← HermitianMat.zero_le_iff, heq, HermitianMat.cfc_nonneg_iff]
      intro i
      have hnn : 0 ≤ σ.M.H.eigenvalues i := σ.eigenvalue_nonneg i
      rcases hnn.eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · rw [ite_eq_right hpos.ne', mul_one, sub_nonneg]
        exact Finset.inf'_le (s := s_pos) σ.M.H.eigenvalues
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)
    have h2 := smul_le_smul_of_nonneg_left h1 (inv_nonneg.mpr hbmin_pos.le)
    rwa [smul_smul, inv_mul_cancel₀ hbmin_pos.ne', one_smul] at h2
  have hle : ρ.M ≤ bmin⁻¹ • σ.M := hρ_le_supp.trans hsupp_le
  simpa [HermitianMat.mat_sub, HermitianMat.mat_smul] using HermitianMat.le_iff.mp hle

private lemma dpi_cfc_cutoff_sandwich_eq {k : Type*} [Fintype k] [DecidableEq k]
    {P Q : Matrix k k ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hker : LinearMap.ker Q.mulVecLin ≤ LinearMap.ker P.mulVecLin)
    {s η : ℝ} (hη_le : ∀ j : k, 0 < hQ.isHermitian.eigenvalues j → η ≤ hQ.isHermitian.eigenvalues j) :
    cfc (fun t : ℝ => (max t η) ^ s) Q * P * cfc (fun t : ℝ => (max t η) ^ s) Q =
      cfc (fun t : ℝ => t ^ s) Q * P * cfc (fun t : ℝ => t ^ s) Q := by
  let g : ℝ → ℝ := fun t => (max t η) ^ s
  let D : Matrix k k ℂ := cfc g Q - cfc (fun t : ℝ => t ^ s) Q
  have hD_cfc : D = cfc (fun t : ℝ => g t - t ^ s) Q := (cfc_sub g (fun t : ℝ => t ^ s) Q).symm
  have hD_herm : D.IsHermitian :=
    (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate g Q)).sub
      (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ Q))
  have hPD : P * D = 0 := by
    have hlin : (P * D).toEuclideanLin = 0 := by
      refine hQ.isHermitian.eigenvectorBasis.toBasis.ext fun j => ?_
      simp only [OrthonormalBasis.coe_toBasis, LinearMap.zero_apply]
      have hDv : D.toEuclideanLin (hQ.isHermitian.eigenvectorBasis j) =
          (((g (hQ.isHermitian.eigenvalues j) - hQ.isHermitian.eigenvalues j ^ s : ℝ) : ℂ)) •
            hQ.isHermitian.eigenvectorBasis j := by
        rw [hD_cfc]
        refine hQ.isHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul _ (WithLp.ofLp_injective 2 ?_)
        simpa only [Matrix.toLpLin_apply, WithLp.ofLp_smul,
          RCLike.real_smul_eq_coe_smul (K := ℂ)] using hQ.isHermitian.mulVec_eigenvectorBasis j
      have hcomp : (P * D).toEuclideanLin (hQ.isHermitian.eigenvectorBasis j) =
          P.toEuclideanLin (D.toEuclideanLin (hQ.isHermitian.eigenvectorBasis j)) := by
        simp [Matrix.toEuclideanLin]
      rw [hcomp, hDv, map_smul]
      rcases (hQ.eigenvalues_nonneg j).eq_or_lt with h0 | hpos
      · have hQv : Q *ᵥ (hQ.isHermitian.eigenvectorBasis j).ofLp = 0 := by
          rw [hQ.isHermitian.mulVec_eigenvectorBasis j, ← h0, zero_smul]
        have hPv : P.toEuclideanLin (hQ.isHermitian.eigenvectorBasis j) = 0 := by
          apply WithLp.ofLp_injective 2
          simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hker hQv
        rw [hPv, smul_zero]
      · have hmax : max (hQ.isHermitian.eigenvalues j) η = hQ.isHermitian.eigenvalues j :=
          max_eq_left (hη_le j hpos)
        simp [g, hmax]
    exact Matrix.toEuclideanLin.map_eq_zero_iff.mp hlin
  have hDP : D * P = 0 := by
    have := congrArg Matrix.conjTranspose hPD
    simpa [Matrix.conjTranspose_mul, hP.isHermitian.eq, hD_herm.eq] using this
  have hleft : cfc g Q * P = cfc (fun t : ℝ => t ^ s) Q * P := by
    have : cfc g Q * P - cfc (fun t : ℝ => t ^ s) Q * P = 0 := by
      rw [← Matrix.sub_mul]; exact hDP
    exact sub_eq_zero.mp this
  have hright : P * cfc g Q = P * cfc (fun t : ℝ => t ^ s) Q := by
    have : P * cfc g Q - P * cfc (fun t : ℝ => t ^ s) Q = 0 := by
      rw [← Matrix.mul_sub]; exact hPD
    exact sub_eq_zero.mp this
  rw [hleft, Matrix.mul_assoc, hright, ← Matrix.mul_assoc]

private lemma dpi_sandwichedRenyiTrace_nonneg {k : Type*} [Fintype k] [DecidableEq k]
    {α : ℝ} {P Q : Matrix k k ℂ} (hP : P.PosSemidef) :
    0 ≤ Matrix.sandwichedRenyiTrace α P Q := by
  have hM := Matrix.sandwichedRenyiTrace_posSemidef_inner (σ := Q) hP ((1 - α) / (2 * α))
  have hpow : (cfc (fun x : ℝ => x ^ α) (cfc (fun x : ℝ => x ^ ((1 - α) / (2 * α))) Q * P *
      cfc (fun x : ℝ => x ^ ((1 - α) / (2 * α))) Q)).PosSemidef := by
    refine Matrix.posSemidef_cfc_of_nonneg fun t ht => ?_
    rw [hM.isHermitian.spectrum_real_eq_range_eigenvalues] at ht
    obtain ⟨i, rfl⟩ := ht
    exact Real.rpow_nonneg (hM.eigenvalues_nonneg i) α
  rw [Matrix.sandwichedRenyiTrace_def]
  exact (RCLike.nonneg_iff.mp hpow.trace_nonneg).1

private lemma dpi_F_eq {k : Type*} [Fintype k] [DecidableEq k]
    {P Q : Matrix k k ℂ} (hP : P.PosSemidef) (g : ℝ → ℝ) {α : ℝ} (hα : 0 < α) :
    (RCLike.re (cfc (fun x : ℝ => (max x 0) ^ α) (cfc g Q * P * cfc g Q)).trace) ^ (1 / (2 * α)) =
      Matrix.schattenNorm (2 * α) (cfc g Q * cfc Real.sqrt P) := by
  have hM_psd : (cfc g Q * P * cfc g Q).PosSemidef := by
    have hgQ : (cfc g Q).IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate g Q)
    simpa only [hgQ.eq] using hP.mul_mul_conjTranspose_same (cfc g Q)
  have hcfc_eq : cfc (fun x : ℝ => (max x 0) ^ α) (cfc g Q * P * cfc g Q) =
      cfc (fun x : ℝ => x ^ α) (cfc g Q * P * cfc g Q) := by
    refine cfc_congr fun x hx => ?_
    rw [hM_psd.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    rw [max_eq_left (hM_psd.eigenvalues_nonneg i)]
  rw [hcfc_eq, dpi_schattenNorm_eq_trace_rpow hP g hα]

private lemma dpi_F_lim {k : Type*} [Fintype k] [DecidableEq k]
    {g : ℝ → ℝ} (hg_cont : Continuous g) {α : ℝ} (hα : 0 < α)
    {P Q : ℝ → Matrix k k ℂ} {P₀ Q₀ : Matrix k k ℂ}
    (hP_psd : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, (P δ).PosSemidef)
    (hQ_herm : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, (Q δ).IsHermitian)
    (hP₀ : P₀.PosSemidef) (hQ₀ : Q₀.IsHermitian)
    (hPl : Tendsto P (𝓝[>] 0) (𝓝 P₀)) (hQl : Tendsto Q (𝓝[>] 0) (𝓝 Q₀)) :
    Tendsto (fun δ =>
      (RCLike.re (cfc (fun x : ℝ => (max x 0) ^ α) (cfc g (Q δ) * P δ * cfc g (Q δ))).trace) ^
        (1 / (2 * α)))
      (𝓝[>] 0)
      (𝓝 ((RCLike.re (cfc (fun x : ℝ => (max x 0) ^ α) (cfc g Q₀ * P₀ * cfc g Q₀)).trace) ^
        (1 / (2 * α)))) := by
  have h2α_pos : 0 < 2 * α := by positivity
  have hpow_cont : Continuous (fun x : ℝ => (max x 0) ^ α) :=
    (continuous_id.max continuous_const).rpow_const fun _ => Or.inr hα.le
  have hQ_within : Tendsto Q (𝓝[>] 0) (𝓝[{M : Matrix k k ℂ | M.IsHermitian}] Q₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Q hQl
      (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hQ_herm)
  have hgQ_lim : Tendsto (fun δ => cfc g (Q δ)) (𝓝[>] 0) (𝓝 (cfc g Q₀)) :=
    (TauCeti.continuousOn_matrix_cfc hg_cont Q₀ hQ₀).tendsto.comp hQ_within
  have hM_lim : Tendsto (fun δ => cfc g (Q δ) * P δ * cfc g (Q δ)) (𝓝[>] 0)
      (𝓝 (cfc g Q₀ * P₀ * cfc g Q₀)) := (hgQ_lim.mul hPl).mul hgQ_lim
  have hM₀_herm : (cfc g Q₀ * P₀ * cfc g Q₀).IsHermitian := by
    have hgQ₀ : (cfc g Q₀).IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate g Q₀)
    have hM₀ : (cfc g Q₀ * P₀ * cfc g Q₀).PosSemidef := by
      simpa only [hgQ₀.eq] using hP₀.mul_mul_conjTranspose_same (cfc g Q₀)
    exact hM₀.isHermitian
  have hM_within : Tendsto (fun δ => cfc g (Q δ) * P δ * cfc g (Q δ)) (𝓝[>] 0)
      (𝓝[{M : Matrix k k ℂ | M.IsHermitian}] (cfc g Q₀ * P₀ * cfc g Q₀)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hM_lim
      (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun δ hδ => by
        have hgQδ : (cfc g (Q δ)).IsHermitian :=
          Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate g (Q δ))
        have hMδ : (cfc g (Q δ) * P δ * cfc g (Q δ)).PosSemidef := by
          simpa only [hgQδ.eq] using (hP_psd δ hδ).mul_mul_conjTranspose_same (cfc g (Q δ))
        exact hMδ.isHermitian)
  have hcfc_lim := (TauCeti.continuousOn_matrix_cfc hpow_cont _ hM₀_herm).tendsto.comp hM_within
  have hre_lim := (RCLike.reCLM.continuous.tendsto _).comp
    ((continuous_id.matrix_trace.tendsto _).comp hcfc_lim)
  exact ((Real.continuous_rpow_const (one_div_pos.mpr h2α_pos).le).tendsto _).comp hre_lim

private lemma dpi_sandwiched_trace_eq {k : Type*} [Fintype k] [DecidableEq k]
    {α : ℝ} (A B : MState k) :
    ((A.M.conj (B.M ^ ((1 - α) / (2 * α))).mat) ^ α).trace =
      Matrix.sandwichedRenyiTrace α A.M.mat B.M.mat := by
  rw [HermitianMat.trace_eq_re_trace, HermitianMat.rpow_eq_cfc, HermitianMat.mat_cfc,
    HermitianMat.conj_apply_mat, HermitianMat.conjTranspose_mat, HermitianMat.rpow_eq_cfc,
    HermitianMat.mat_cfc, Matrix.sandwichedRenyiTrace_def]

set_option maxHeartbeats 800000 in
private lemma dpi_sandwichedRenyiTrace_map_le_posSemidef
    {α : ℝ} (hα : 1 < α) (ρ σ : MState d) (Φ : CPTPMap d d₂)
    (hker : σ.M.ker ≤ ρ.M.ker) :
    Matrix.sandwichedRenyiTrace α (Φ.map ρ.M.mat) (Φ.map σ.M.mat) ≤
      Matrix.sandwichedRenyiTrace α ρ.M.mat σ.M.mat := by
  have : Nonempty d := ρ.nonempty
  have : Nonempty d₂ := (Φ ρ).nonempty
  have hρ_psd : ρ.M.mat.PosSemidef := by simpa only [MState.mat_M] using ρ.psd
  have hσ_psd : σ.M.mat.PosSemidef := by simpa only [MState.mat_M] using σ.psd
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have h2α_pos : 0 < 2 * α := by positivity
  have h2α_ge_one : 1 ≤ 2 * α := by linarith
  set s : ℝ := (1 - α) / (2 * α) with hs_def
  have hs_neg : s < 0 := div_neg_of_neg_of_pos (by linarith) h2α_pos
  have hs_add_half : s + 1 / 2 = 1 / (2 * α) := by
    rw [hs_def]; field_simp [hα_pos.ne']; ring
  obtain ⟨C, hC_ge_one, hC_sub⟩ := dpi_exists_C_ge_one ρ σ hker
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC_ge_one
  have hΦp : Matrix.IsPositiveLinearMap Φ.map := fun _ hX => Φ.pos hX
  have hΦt : Matrix.IsTracePreservingLinearMap Φ.map := Φ.TP
  have hker' : LinearMap.ker σ.M.mat.mulVecLin ≤ LinearMap.ker ρ.M.mat.mulVecLin :=
    hermitianMat_ker_le_iff_mulVecLin.mp hker
  have hΦC_sub : (C • Φ.map σ.M.mat - Φ.map ρ.M.mat).PosSemidef := by
    have heq : C • Φ.map σ.M.mat - Φ.map ρ.M.mat = Φ.map (C • σ.M.mat - ρ.M.mat) := by
      rw [map_sub, ← Complex.coe_smul C σ.M.mat, Φ.map.map_smul, Complex.coe_smul]
    rw [heq]; exact hΦp hC_sub
  have hkerΦ' : LinearMap.ker (Φ.map σ.M.mat).mulVecLin ≤ LinearMap.ker (Φ.map ρ.M.mat).mulVecLin := by
    intro y hy
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hy ⊢
    exact Matrix.PosSemidef.mulVec_eq_zero_of_posSemidef_sub (hΦp hρ_psd) hΦC_sub
      (by rw [Matrix.smul_mulVec, hy, smul_zero])
  -- Regularized states and channels for δ ∈ (0, 1)
  let A_ : ℝ → Matrix d d ℂ := fun δ =>
    (1 - δ) • ρ.M.mat + (δ / (Fintype.card d : ℝ)) • (1 : Matrix d d ℂ)
  let B_ : ℝ → Matrix d d ℂ := fun δ =>
    (1 - δ) • σ.M.mat + (δ / (Fintype.card d : ℝ)) • (1 : Matrix d d ℂ)
  let Φ_ : ℝ → Matrix d d ℂ →ₗ[ℂ] Matrix d₂ d₂ ℂ := fun δ =>
    { toFun := fun X =>
        ((1 - δ : ℝ) : ℂ) • Φ.map X +
          ((δ / (Fintype.card d₂ : ℝ) : ℝ) : ℂ) • (X.trace • (1 : Matrix d₂ d₂ ℂ))
      map_add' := fun X Y => by simp only [map_add, Matrix.trace_add, add_smul, smul_add]; abel
      map_smul' := fun c X => by
        simp only [RingHom.id_apply, map_smul, Matrix.trace_smul, smul_eq_mul, smul_add]
        congr 1
        · rw [smul_comm]
        · rw [smul_smul, smul_smul, smul_smul]; congr 1; ring }
  have hA_pd : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, (A_ δ).PosDef := fun δ hδ => by
    have h1 := (Matrix.PosDef.one (R := ℂ) (n := d)).smul
      (div_pos hδ.1 (Nat.cast_pos.mpr (Fintype.card_pos (α := d))))
    simpa only [A_, add_comm] using h1.add_posSemidef (hρ_psd.smul (sub_pos.mpr hδ.2).le)
  have hB_pd : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, (B_ δ).PosDef := fun δ hδ => by
    have h1 := (Matrix.PosDef.one (R := ℂ) (n := d)).smul
      (div_pos hδ.1 (Nat.cast_pos.mpr (Fintype.card_pos (α := d))))
    simpa only [B_, add_comm] using h1.add_posSemidef (hσ_psd.smul (sub_pos.mpr hδ.2).le)
  have hB_tr : ∀ δ : ℝ, (B_ δ).trace = 1 := fun δ => by
    simp only [B_, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, MState.mat_M, MState.tr',
      Complex.real_smul, mul_one]
    have hd : ((Fintype.card d : ℝ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := d))
    push_cast; field_simp [hd]; ring
  have hΦ_pos : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, Matrix.IsPositiveLinearMap (Φ_ δ) := fun δ hδ X hX => by
    change (((1 - δ : ℝ) : ℂ) • Φ.map X +
      ((δ / (Fintype.card d₂ : ℝ) : ℝ) : ℂ) • (X.trace • (1 : Matrix d₂ d₂ ℂ))).PosSemidef
    have htr_ge := RCLike.nonneg_iff.mp hX.trace_nonneg
    have hX_tr : ((RCLike.re X.trace : ℝ) : ℂ) = X.trace :=
      Complex.ext rfl (by simpa using htr_ge.2.symm)
    have h1 : (((1 - δ : ℝ) : ℂ) • Φ.map X).PosSemidef := by
      rw [Complex.coe_smul]; exact (hΦp hX).smul (sub_pos.mpr hδ.2).le
    have h2 : (((δ / (Fintype.card d₂ : ℝ) : ℝ) : ℂ) • (X.trace • (1 : Matrix d₂ d₂ ℂ))).PosSemidef := by
      rw [← hX_tr, smul_smul, ← Complex.ofReal_mul, Complex.coe_smul]
      exact (Matrix.PosDef.one (R := ℂ) (n := d₂)).posSemidef.smul
        (mul_nonneg (div_nonneg hδ.1.le (Nat.cast_nonneg _)) htr_ge.1)
    exact h1.add h2
  have hΦ_tp : ∀ δ : ℝ, Matrix.IsTracePreservingLinearMap (Φ_ δ) := fun δ X => by
    change (((1 - δ : ℝ) : ℂ) • Φ.map X +
      ((δ / (Fintype.card d₂ : ℝ) : ℝ) : ℂ) • (X.trace • (1 : Matrix d₂ d₂ ℂ))).trace = X.trace
    have hd₂ : ((Fintype.card d₂ : ℝ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := d₂))
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
      hΦt X]
    simp only [smul_eq_mul]; push_cast; field_simp [hd₂]; ring
  have hΦB_pd : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, (Φ_ δ (B_ δ)).PosDef := fun δ hδ => by
    change (((1 - δ : ℝ) : ℂ) • Φ.map (B_ δ) +
      ((δ / (Fintype.card d₂ : ℝ) : ℝ) : ℂ) • ((B_ δ).trace • (1 : Matrix d₂ d₂ ℂ))).PosDef
    have h1 : (((1 - δ : ℝ) : ℂ) • Φ.map (B_ δ)).PosSemidef := by
      rw [Complex.coe_smul]; exact (hΦp (hB_pd δ hδ).posSemidef).smul (sub_pos.mpr hδ.2).le
    have h2 : (((δ / (Fintype.card d₂ : ℝ) : ℝ) : ℂ) • ((B_ δ).trace • (1 : Matrix d₂ d₂ ℂ))).PosDef := by
      rw [hB_tr δ, one_smul, Complex.coe_smul]
      exact (Matrix.PosDef.one (R := ℂ) (n := d₂)).smul
        (div_pos hδ.1 (Nat.cast_pos.mpr (Fintype.card_pos (α := d₂))))
    simpa only [add_comm] using h2.add_posSemidef h1
  have hCB_δ : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, (C • B_ δ - A_ δ).PosSemidef := fun δ hδ => by
    have heq : C • B_ δ - A_ δ = (1 - δ) • (C • σ.M.mat - ρ.M.mat) +
        (δ / (Fintype.card d : ℝ) * (C - 1)) • (1 : Matrix d d ℂ) := by
      ext i j
      simp only [A_, B_, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
      push_cast; ring
    rw [heq]
    exact (hC_sub.smul (sub_pos.mpr hδ.2).le).add
      ((Matrix.PosDef.one (R := ℂ) (n := d)).posSemidef.smul
        (mul_nonneg (div_pos hδ.1 (Nat.cast_pos.mpr (Fintype.card_pos (α := d)))).le
          (sub_nonneg.mpr hC_ge_one)))
  -- Prove Q̃_α(Φ ρ ‖ Φ σ)^{1/(2α)} ≤ Q̃_α(ρ ‖ σ)^{1/(2α)} via ∀ ε > 0
  have hQ_lhs_nn : 0 ≤ Matrix.sandwichedRenyiTrace α (Φ.map ρ.M.mat) (Φ.map σ.M.mat) :=
    dpi_sandwichedRenyiTrace_nonneg (hΦp hρ_psd)
  have hQ_rhs_nn : 0 ≤ Matrix.sandwichedRenyiTrace α ρ.M.mat σ.M.mat :=
    dpi_sandwichedRenyiTrace_nonneg hρ_psd
  suffices hpow_le :
      (Matrix.sandwichedRenyiTrace α (Φ.map ρ.M.mat) (Φ.map σ.M.mat)) ^ (1 / (2 * α)) ≤
        (Matrix.sandwichedRenyiTrace α ρ.M.mat σ.M.mat) ^ (1 / (2 * α)) by
    exact (Real.rpow_le_rpow_iff hQ_lhs_nn hQ_rhs_nn (one_div_pos.mpr h2α_pos)).mp hpow_le
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- Pick η > 0 smaller than every positive eigenvalue of σ and Φ σ, and with error ≤ ε
  have hη_exists : ∃ η : ℝ, 0 < η ∧
      (∀ j : d, 0 < hσ_psd.isHermitian.eigenvalues j → η ≤ hσ_psd.isHermitian.eigenvalues j) ∧
      (∀ j : d₂, 0 < (hΦp hσ_psd).isHermitian.eigenvalues j →
        η ≤ (hΦp hσ_psd).isHermitian.eigenvalues j) ∧
      (Fintype.card d : ℝ) ^ (1 / (2 * α)) * Real.sqrt C * η ^ (1 / (2 * α)) ≤ ε := by
    have h1 : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ j : d,
        0 < hσ_psd.isHermitian.eigenvalues j → η ≤ hσ_psd.isHermitian.eigenvalues j := by
      rw [Filter.eventually_all]
      intro j
      by_cases hj : 0 < hσ_psd.isHermitian.eigenvalues j
      · filter_upwards [Ioo_mem_nhdsGT hj] with η hη _ using hη.2.le
      · exact Filter.Eventually.of_forall fun _ h => absurd h hj
    have h2 : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ j : d₂,
        0 < (hΦp hσ_psd).isHermitian.eigenvalues j → η ≤ (hΦp hσ_psd).isHermitian.eigenvalues j := by
      rw [Filter.eventually_all]
      intro j
      by_cases hj : 0 < (hΦp hσ_psd).isHermitian.eigenvalues j
      · filter_upwards [Ioo_mem_nhdsGT hj] with η hη _ using hη.2.le
      · exact Filter.Eventually.of_forall fun _ h => absurd h hj
    have h3 : ∀ᶠ η : ℝ in 𝓝[>] 0,
        (Fintype.card d : ℝ) ^ (1 / (2 * α)) * Real.sqrt C * η ^ (1 / (2 * α)) ≤ ε := by
      have hlim : Tendsto (fun η : ℝ =>
          (Fintype.card d : ℝ) ^ (1 / (2 * α)) * Real.sqrt C * η ^ (1 / (2 * α)))
          (𝓝[>] 0) (𝓝 0) := by
        have hr : Tendsto (fun η : ℝ => η ^ (1 / (2 * α))) (𝓝[>] 0) (𝓝 0) := by
          have h0 := ((Real.continuous_rpow_const (one_div_pos.mpr h2α_pos).le).tendsto 0).mono_left
            (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
          rwa [Real.zero_rpow (one_div_pos.mpr h2α_pos).ne'] at h0
        have hmul := (tendsto_const_nhds (x := (Fintype.card d : ℝ) ^ (1 / (2 * α)) * Real.sqrt C)).mul hr
        rwa [mul_zero] at hmul
      exact (hlim.eventually (gt_mem_nhds hε)).mono fun _ h => h.le
    obtain ⟨η, hη_pos, hη1, hη2, hη3⟩ :=
      (Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ η : ℝ in 𝓝[>] 0, η ∈ Set.Ioi 0)
        (h1.and (h2.and h3))).exists
    exact ⟨η, hη_pos, hη1, hη2, hη3⟩
  obtain ⟨η, hη_pos, hη_σ, hη_Φσ, hη_err⟩ := hη_exists
  let g : ℝ → ℝ := fun t => (max t η) ^ s
  have hg_cont : Continuous g :=
    (continuous_id.max continuous_const).rpow_const fun t =>
      Or.inl (lt_max_of_lt_right hη_pos).ne'
  -- Continuous surrogate F_k(P, Q) = (Re Tr[(g(Q) P g(Q))_+^α])^{1/(2α)}
  let F_in : Matrix d d ℂ → Matrix d d ℂ → ℝ := fun P Q =>
    (RCLike.re (cfc (fun x : ℝ => (max x 0) ^ α) (cfc g Q * P * cfc g Q)).trace) ^ (1 / (2 * α))
  let F_out : Matrix d₂ d₂ ℂ → Matrix d₂ d₂ ℂ → ℝ := fun P Q =>
    (RCLike.re (cfc (fun x : ℝ => (max x 0) ^ α) (cfc g Q * P * cfc g Q)).trace) ^ (1 / (2 * α))
  -- Pointwise bound for δ ∈ (0, 1)
  have hδ_le : ∀ᶠ δ : ℝ in 𝓝[>] 0, F_out (Φ_ δ (A_ δ)) (Φ_ δ (B_ δ)) ≤ F_in (A_ δ) (B_ δ) + ε := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
    have hAδ := hA_pd δ hδ
    have hBδ := hB_pd δ hδ
    have hΦBδ := hΦB_pd δ hδ
    have hΦAδ_psd : (Φ_ δ (A_ δ)).PosSemidef := hΦ_pos δ hδ hAδ.posSemidef
    -- Beigi's DPI on positive definite regularized inputs
    have hbeigi := Matrix.sandwichedRenyiTrace_map_le_of_isPositive_isTracePreserving
      (hΦ_pos δ hδ) (hΦ_tp δ) hAδ.posSemidef hBδ hΦBδ hα
    have hbeigi_norm :
        Matrix.schattenNorm (2 * α) (cfc (fun t : ℝ => t ^ s) (Φ_ δ (B_ δ)) * cfc Real.sqrt (Φ_ δ (A_ δ))) ≤
          Matrix.schattenNorm (2 * α) (cfc (fun t : ℝ => t ^ s) (B_ δ) * cfc Real.sqrt (A_ δ)) := by
      rw [dpi_schattenNorm_eq_trace_rpow hΦAδ_psd _ hα_pos,
        dpi_schattenNorm_eq_trace_rpow hAδ.posSemidef _ hα_pos]
      exact Real.rpow_le_rpow (dpi_sandwichedRenyiTrace_nonneg hΦAδ_psd) hbeigi
        (one_div_pos.mpr h2α_pos).le
    -- LHS lower bound: ‖g(Φ_δ B_δ) (Φ_δ A_δ)^{1/2}‖_{2α} ≤ ‖(Φ_δ B_δ)^s (Φ_δ A_δ)^{1/2}‖_{2α}
    have hlhs :
        F_out (Φ_ δ (A_ δ)) (Φ_ δ (B_ δ)) ≤
          Matrix.schattenNorm (2 * α)
            (cfc (fun t : ℝ => t ^ s) (Φ_ δ (B_ δ)) * cfc Real.sqrt (Φ_ δ (A_ δ))) := by
      dsimp only [F_out]
      rw [dpi_F_eq hΦAδ_psd g hα_pos]
      let K : Matrix d₂ d₂ ℂ := cfc (fun t : ℝ => g t * t ^ (-s)) (Φ_ δ (B_ δ))
      have hfactor : cfc g (Φ_ δ (B_ δ)) = K * cfc (fun t : ℝ => t ^ s) (Φ_ δ (B_ δ)) := by
        dsimp only [K]
        rw [← cfc_mul (fun t : ℝ => g t * t ^ (-s)) (fun t : ℝ => t ^ s) (Φ_ δ (B_ δ))
          ((Φ_ δ (B_ δ)).finite_real_spectrum.continuousOn _)
          ((Φ_ δ (B_ δ)).finite_real_spectrum.continuousOn _)]
        refine cfc_congr fun t ht => ?_
        rw [hΦBδ.isHermitian.spectrum_real_eq_range_eigenvalues] at ht
        obtain ⟨i, rfl⟩ := ht
        have ht_pos : 0 < hΦBδ.isHermitian.eigenvalues i := hΦBδ.eigenvalues_pos i
        rw [mul_assoc, ← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      have hK_le : ‖K‖ ≤ 1 := by
        refine dpi_l2_opNorm_cfc_le hΦBδ.isHermitian zero_le_one fun i => ?_
        have ht_pos : 0 < hΦBδ.isHermitian.eigenvalues i := hΦBδ.eigenvalues_pos i
        have hgt_nn : 0 ≤ g (hΦBδ.isHermitian.eigenvalues i) * hΦBδ.isHermitian.eigenvalues i ^ (-s) :=
          mul_nonneg (Real.rpow_nonneg (lt_max_of_lt_right hη_pos).le s)
            (Real.rpow_nonneg ht_pos.le (-s))
        rw [abs_of_nonneg hgt_nn]
        have h1 : g (hΦBδ.isHermitian.eigenvalues i) ≤ hΦBδ.isHermitian.eigenvalues i ^ s :=
          Real.rpow_le_rpow_of_nonpos ht_pos (le_max_left _ _) hs_neg.le
        calc g (hΦBδ.isHermitian.eigenvalues i) * hΦBδ.isHermitian.eigenvalues i ^ (-s)
            ≤ hΦBδ.isHermitian.eigenvalues i ^ s * hΦBδ.isHermitian.eigenvalues i ^ (-s) :=
              mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ht_pos.le (-s))
          _ = 1 := by rw [← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero]
      rw [hfactor, Matrix.mul_assoc]
      exact (dpi_schattenNorm_mul_le_opNorm_mul h2α_pos K _).trans
        (by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hK_le (Matrix.schattenNorm_nonneg _ _))
    -- RHS upper bound via Schatten triangle inequality
    have hrhs :
        Matrix.schattenNorm (2 * α) (cfc (fun t : ℝ => t ^ s) (B_ δ) * cfc Real.sqrt (A_ δ)) ≤
          F_in (A_ δ) (B_ δ) + ε := by
      dsimp only [F_in]
      rw [dpi_F_eq hAδ.posSemidef g hα_pos]
      let Diff : Matrix d d ℂ := cfc (fun t : ℝ => t ^ s) (B_ δ) - cfc g (B_ δ)
      have hsplit : cfc (fun t : ℝ => t ^ s) (B_ δ) * cfc Real.sqrt (A_ δ) =
          cfc g (B_ δ) * cfc Real.sqrt (A_ δ) + Diff * cfc Real.sqrt (A_ δ) := by
        simp only [Diff, Matrix.sub_mul, add_sub_cancel]
      have htri := Matrix.schattenNorm_add_le h2α_ge_one
        (cfc g (B_ δ) * cfc Real.sqrt (A_ δ)) (Diff * cfc Real.sqrt (A_ δ))
      rw [← hsplit] at htri
      refine htri.trans (add_le_add le_rfl ?_)
      have hfactor : Diff * cfc Real.sqrt (A_ δ) =
          (Diff * cfc (fun t : ℝ => t ^ (1 / 2 : ℝ)) (B_ δ)) *
            (cfc (fun t : ℝ => t ^ (-1 / 2 : ℝ)) (B_ δ) * cfc Real.sqrt (A_ δ)) := by
        have hhalf : cfc (fun t : ℝ => t ^ (1 / 2 : ℝ)) (B_ δ) *
            cfc (fun t : ℝ => t ^ (-1 / 2 : ℝ)) (B_ δ) = 1 := by
          rw [← cfc_mul _ _ (B_ δ)
            ((B_ δ).finite_real_spectrum.continuousOn _)
            ((B_ δ).finite_real_spectrum.continuousOn _)]
          calc cfc (fun t : ℝ => t ^ (1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ)) (B_ δ)
              = cfc (fun _ : ℝ => (1 : ℝ)) (B_ δ) := by
                refine cfc_congr fun t ht => ?_
                rw [hBδ.isHermitian.spectrum_real_eq_range_eigenvalues] at ht
                obtain ⟨i, rfl⟩ := ht
                rw [← Real.rpow_add (hBδ.eigenvalues_pos i)]; norm_num
            _ = 1 := cfc_const_one (ha := hBδ.isHermitian.isSelfAdjoint) ℝ (B_ δ)
        rw [← Matrix.mul_assoc, Matrix.mul_assoc Diff, hhalf, Matrix.mul_one]
      have hDiff_half : ‖Diff * cfc (fun t : ℝ => t ^ (1 / 2 : ℝ)) (B_ δ)‖ ≤ η ^ (1 / (2 * α)) := by
        have hcfc : Diff * cfc (fun t : ℝ => t ^ (1 / 2 : ℝ)) (B_ δ) =
            cfc (fun t : ℝ => (t ^ s - g t) * t ^ (1 / 2 : ℝ)) (B_ δ) := by
          dsimp only [Diff]
          rw [← cfc_sub _ g (B_ δ)
              ((B_ δ).finite_real_spectrum.continuousOn _)
              ((B_ δ).finite_real_spectrum.continuousOn _),
            ← cfc_mul _ _ (B_ δ)
              ((B_ δ).finite_real_spectrum.continuousOn _)
              ((B_ δ).finite_real_spectrum.continuousOn _)]
        rw [hcfc]
        refine dpi_l2_opNorm_cfc_le hBδ.isHermitian (Real.rpow_nonneg hη_pos.le _) fun i => ?_
        set t := hBδ.isHermitian.eigenvalues i
        have ht_pos : 0 < t := hBδ.eigenvalues_pos i
        rcases le_or_gt η t with hle | hlt
        · have hmax : max t η = t := max_eq_left hle
          simp only [g, hmax, sub_self, zero_mul, abs_zero]
          exact Real.rpow_nonneg hη_pos.le _
        · have hmax : max t η = η := max_eq_right hlt.le
          have hsub_nn : 0 ≤ t ^ s - η ^ s :=
            sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos ht_pos hlt.le hs_neg.le)
          have hprod_nn : 0 ≤ (t ^ s - g t) * t ^ (1 / 2 : ℝ) := by
            simp only [g, hmax]
            exact mul_nonneg hsub_nn (Real.rpow_nonneg ht_pos.le _)
          rw [abs_of_nonneg hprod_nn]
          simp only [g, hmax]
          calc (t ^ s - η ^ s) * t ^ (1 / 2 : ℝ)
              ≤ t ^ s * t ^ (1 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_right
                  (sub_le_self _ (Real.rpow_nonneg hη_pos.le s))
                  (Real.rpow_nonneg ht_pos.le _)
            _ = t ^ (1 / (2 * α)) := by rw [← Real.rpow_add ht_pos, hs_add_half]
            _ ≤ η ^ (1 / (2 * α)) :=
                Real.rpow_le_rpow ht_pos.le hlt.le (one_div_pos.mpr h2α_pos).le
      have hY_le : ‖cfc (fun t : ℝ => t ^ (-1 / 2 : ℝ)) (B_ δ) * cfc Real.sqrt (A_ δ)‖ ≤
          Real.sqrt C :=
        dpi_opNorm_inv_sqrt_mul_sqrt_le hAδ.posSemidef hBδ hC_pos.le (hCB_δ δ hδ)
      calc Matrix.schattenNorm (2 * α) (Diff * cfc Real.sqrt (A_ δ))
          ≤ (Fintype.card d : ℝ) ^ (1 / (2 * α)) * ‖Diff * cfc Real.sqrt (A_ δ)‖ :=
            Matrix.schattenNorm_le_card_rpow_mul_l2_opNorm h2α_pos _
        _ ≤ (Fintype.card d : ℝ) ^ (1 / (2 * α)) *
              (‖Diff * cfc (fun t : ℝ => t ^ (1 / 2 : ℝ)) (B_ δ)‖ *
                ‖cfc (fun t : ℝ => t ^ (-1 / 2 : ℝ)) (B_ δ) * cfc Real.sqrt (A_ δ)‖) := by
            rw [hfactor]
            exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        _ ≤ (Fintype.card d : ℝ) ^ (1 / (2 * α)) * (η ^ (1 / (2 * α)) * Real.sqrt C) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            exact mul_le_mul hDiff_half hY_le (norm_nonneg _) (Real.rpow_nonneg hη_pos.le _)
        _ = (Fintype.card d : ℝ) ^ (1 / (2 * α)) * Real.sqrt C * η ^ (1 / (2 * α)) := by ring
        _ ≤ ε := hη_err
    exact hlhs.trans (hbeigi_norm.trans hrhs)
  -- Pass to the limit δ → 0⁺ via continuity of cfc for continuous functions
  have hA_lim : Tendsto A_ (𝓝[>] 0) (𝓝 ρ.M.mat) := by
    have hc : Continuous A_ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        ((continuous_id.div_const _).smul continuous_const)
    simpa [A_] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hB_lim : Tendsto B_ (𝓝[>] 0) (𝓝 σ.M.mat) := by
    have hc : Continuous B_ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        ((continuous_id.div_const _).smul continuous_const)
    simpa [B_] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hΦA_lim : Tendsto (fun δ => Φ_ δ (A_ δ)) (𝓝[>] 0) (𝓝 (Φ.map ρ.M.mat)) := by
    have hΦ_cont : Continuous Φ.map := Φ.map.continuous_of_finiteDimensional
    have hcA : Continuous A_ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        ((continuous_id.div_const _).smul continuous_const)
    have hc : Continuous (fun δ : ℝ => Φ_ δ (A_ δ)) :=
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul
        (hΦ_cont.comp hcA)).add
        ((Complex.continuous_ofReal.comp (continuous_id.div_const _)).smul
          ((continuous_id.matrix_trace.comp hcA).smul continuous_const))
    simpa [Φ_, A_] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hΦB_lim : Tendsto (fun δ => Φ_ δ (B_ δ)) (𝓝[>] 0) (𝓝 (Φ.map σ.M.mat)) := by
    have hΦ_cont : Continuous Φ.map := Φ.map.continuous_of_finiteDimensional
    have hcB : Continuous B_ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        ((continuous_id.div_const _).smul continuous_const)
    have hc : Continuous (fun δ : ℝ => Φ_ δ (B_ δ)) :=
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul
        (hΦ_cont.comp hcB)).add
        ((Complex.continuous_ofReal.comp (continuous_id.div_const _)).smul
          ((continuous_id.matrix_trace.comp hcB).smul continuous_const))
    simpa [Φ_, B_] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hlim_out := dpi_F_lim hg_cont hα_pos (fun δ hδ => hΦ_pos δ hδ (hA_pd δ hδ).posSemidef)
    (fun δ hδ => (hΦB_pd δ hδ).isHermitian) (hΦp hρ_psd) (hΦp hσ_psd).isHermitian hΦA_lim hΦB_lim
  have hlim_in := dpi_F_lim hg_cont hα_pos (fun δ hδ => (hA_pd δ hδ).posSemidef)
    (fun δ hδ => (hB_pd δ hδ).isHermitian) hρ_psd hσ_psd.isHermitian hA_lim hB_lim
  have hlim_le : F_out (Φ.map ρ.M.mat) (Φ.map σ.M.mat) ≤ F_in ρ.M.mat σ.M.mat + ε :=
    le_of_tendsto_of_tendsto hlim_out (hlim_in.add_const ε) hδ_le
  -- Collapse cutoff g back to (· ^ s) exactly since η ≤ min positive eigenvalue of σ and Φ σ
  have heq_in : F_in ρ.M.mat σ.M.mat =
      (Matrix.sandwichedRenyiTrace α ρ.M.mat σ.M.mat) ^ (1 / (2 * α)) := by
    dsimp only [F_in]
    rw [dpi_F_eq hρ_psd g hα_pos, dpi_schattenNorm_eq_trace_rpow hρ_psd g hα_pos]
    dsimp only [g]
    rw [dpi_cfc_cutoff_sandwich_eq hρ_psd hσ_psd hker' hη_σ, Matrix.sandwichedRenyiTrace_def, hs_def]
  have heq_out : F_out (Φ.map ρ.M.mat) (Φ.map σ.M.mat) =
      (Matrix.sandwichedRenyiTrace α (Φ.map ρ.M.mat) (Φ.map σ.M.mat)) ^ (1 / (2 * α)) := by
    dsimp only [F_out]
    rw [dpi_F_eq (hΦp hρ_psd) g hα_pos, dpi_schattenNorm_eq_trace_rpow (hΦp hρ_psd) g hα_pos]
    dsimp only [g]
    rw [dpi_cfc_cutoff_sandwich_eq (hΦp hρ_psd) (hΦp hσ_psd) hkerΦ' hη_Φσ,
      Matrix.sandwichedRenyiTrace_def, hs_def]
  rwa [heq_in, heq_out] at hlim_le

end DPIProofHelpers

/-- The Data Processing Inequality for the Sandwiched Renyi relative entropy.
Proved in `https://arxiv.org/pdf/1306.5920` (Beigi 2013; lifted unconditionally from
positive definite to arbitrary positive semidefinite density matrices via regularized
spectral cutoffs and Schatten `2α`-norm stability). -/
theorem sandwichedRenyiEntropy_DPI (hα : 1 ≤ α) (ρ σ : MState d) (Φ : CPTPMap d d₂) :
    D̃_ α(Φ ρ‖Φ σ) ≤ D̃_ α(ρ‖σ) := by
  rcases hα.eq_or_lt with rfl | hα_gt
  · -- Case α = 1: Umegaki quantum relative entropy DPI via PaperLib PositiveDataProcessing
    change 𝐃(Φ ρ‖Φ σ) ≤ 𝐃(ρ‖σ)
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff, qRelativeEnt_toEReal_eq, qRelativeEnt_toEReal_eq,
      CPTPMap_apply_MState_M, CPTPMap_apply_MState_M]
    exact Matrix.PosSemidef.relativeEntropy_map_le (fun _ hX => Φ.pos hX) Φ.TP ρ.psd σ.psd
  · -- Case 1 < α: Sandwiched Rényi DPI via PaperLib Beigi interpolation + PSD cutoff lift
    have hα_pos : 0 < α := zero_lt_one.trans hα_gt
    have hα_ne : α ≠ 1 := hα_gt.ne'
    by_cases hker : σ.M.ker ≤ ρ.M.ker
    · have hkerΦ : (Φ σ).M.ker ≤ (Φ ρ).M.ker := by
        obtain ⟨C, _, hC_sub⟩ := dpi_exists_C_ge_one ρ σ hker
        have hΦC : (C • Φ.map σ.M.mat - Φ.map ρ.M.mat).PosSemidef := by
          have heq : C • Φ.map σ.M.mat - Φ.map ρ.M.mat = Φ.map (C • σ.M.mat - ρ.M.mat) := by
            rw [map_sub, ← Complex.coe_smul C σ.M.mat, Φ.map.map_smul, Complex.coe_smul]
          rw [heq]; exact Φ.pos hC_sub
        refine hermitianMat_ker_le_iff_mulVecLin.mpr fun y hy => ?_
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, CPTPMap_apply_MState_M] at hy ⊢
        exact Matrix.PosSemidef.mulVec_eq_zero_of_posSemidef_sub (Φ.pos ρ.psd) hΦC
          (by rw [Matrix.smul_mulVec, hy, smul_zero])
      simp only [SandwichedRelRentropy, hα_pos, ↓reduceDIte, hker, hkerΦ, hα_ne, ↓reduceIte,
        ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
      change (((Φ ρ).M.conj ((Φ σ).M ^ ((1 - α) / (2 * α))).mat) ^ α).trace.log / (α - 1) ≤
        ((ρ.M.conj (σ.M ^ ((1 - α) / (2 * α))).mat) ^ α).trace.log / (α - 1)
      have hpos_out : 0 < (((Φ ρ).M.conj ((Φ σ).M ^ ((1 - α) / (2 * α))).mat) ^ α).trace := by
        apply HermitianMat.trace_pos
        apply HermitianMat.rpow_pos
        apply HermitianMat.conj_pos (Φ ρ).pos
        grw [← hkerΦ]
        exact HermitianMat.ker_rpow_le_of_nonneg (Φ σ).nonneg
      rw [dpi_sandwiched_trace_eq (Φ ρ) (Φ σ)] at hpos_out ⊢
      rw [dpi_sandwiched_trace_eq ρ σ]
      simp only [CPTPMap_apply_MState_M] at hpos_out ⊢
      exact div_le_div_of_nonneg_right
        (Real.log_le_log hpos_out (dpi_sandwichedRenyiTrace_map_le_posSemidef hα_gt ρ σ Φ hker))
        (sub_pos.mpr hα_gt).le
    · simp only [SandwichedRelRentropy, hα_pos, ↓reduceDIte, hker, le_top]

/-- Retired vendored axiom: now proved directly by `sandwichedRenyiEntropy_DPI`. -/
theorem sandwichedRenyiEntropy_DPI_ax : type_of% @sandwichedRenyiEntropy_DPI :=
  @sandwichedRenyiEntropy_DPI

/--
info: 'sandwichedRenyiEntropy_DPI_ax' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sandwichedRenyiEntropy_DPI_ax
