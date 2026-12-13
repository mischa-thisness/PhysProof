import PhysProof.QuantumInfo.Relative

/-! Quantum Data Processing Inequality — Frank–Lieb convexity and sandwiched Rényi DPI. -/

set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

noncomputable section

open scoped BigOperators ComplexOrder Matrix MatrixOrder Kronecker RealInnerProductSpace

section RpowAndYoung

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem herm_trace_cfc (A : HermitianMat d ℂ) (f : ℝ → ℝ) :
    (A.cfc f).trace = ∑ i : d, f (A.H.eigenvalues i) := by
  change (A.cfc f).mat.trace.re = _
  rw [HermitianMat.cfc_mat_eq, Matrix.trace_mul_cycle, unitary_conj_mul A.H.eigenvectorUnitary,
    Matrix.one_mul, Matrix.trace_diagonal]
  simp only [Complex.re_sum, Complex.ofReal_re]

theorem herm_rpow_posDef {A : HermitianMat d ℂ} (hA : A.mat.PosDef) (r : ℝ) :
    (A ^ r).mat.PosDef := by
  rw [HermitianMat.rpow_def, HermitianMat.cfc_mat_eq]
  have hD : (Matrix.diagonal (fun i : d => ((A.H.eigenvalues i ^ r : ℝ) : ℂ))).PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun i =>
      Complex.zero_lt_real.mpr (Real.rpow_pos_of_pos (hA.eigenvalues_pos i) r)
  exact posDef_conj_unitary hD A.H.eigenvectorUnitary

theorem herm_rpow_add {A : HermitianMat d ℂ} (hA : A.mat.PosDef) (r s : ℝ) :
    (A ^ r).mat * (A ^ s).mat = (A ^ (r + s)).mat := by
  let U := A.H.eigenvectorUnitary
  rw [HermitianMat.rpow_def, HermitianMat.rpow_def, HermitianMat.rpow_def,
    HermitianMat.cfc_mat_eq, HermitianMat.cfc_mat_eq, HermitianMat.cfc_mat_eq]
  have hassoc : (U.val * Matrix.diagonal (fun i => ((A.H.eigenvalues i ^ r : ℝ) : ℂ)) * U.valᴴ) *
      (U.val * Matrix.diagonal (fun i => ((A.H.eigenvalues i ^ s : ℝ) : ℂ)) * U.valᴴ) =
      U.val * (Matrix.diagonal (fun i => ((A.H.eigenvalues i ^ r : ℝ) : ℂ)) *
        ((U.valᴴ * U.val) * Matrix.diagonal (fun i => ((A.H.eigenvalues i ^ s : ℝ) : ℂ)))) * U.valᴴ := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, unitary_conj_mul U, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
  congr 2
  ext i j
  simp only [Matrix.diagonal_apply]
  split_ifs with h
  · rw [← Complex.ofReal_mul, ← Real.rpow_add (hA.eigenvalues_pos i)]
  · rfl

theorem herm_rpow_zero_of_posDef {A : HermitianMat d ℂ} :
    A ^ (0 : ℝ) = 1 := by
  apply HermitianMat.ext
  rw [HermitianMat.rpow_def, HermitianMat.cfc_mat_eq, HermitianMat.mat_one]
  have hd : Matrix.diagonal (fun i : d => ((A.H.eigenvalues i ^ (0 : ℝ) : ℝ) : ℂ)) = 1 := by
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply, Real.rpow_zero, Complex.ofReal_one]
  rw [hd, Matrix.mul_one, unitary_mul_conj A.H.eigenvectorUnitary]

theorem herm_rpow_one_of_nonneg {A : HermitianMat d ℂ} :
    A ^ (1 : ℝ) = A := by
  apply HermitianMat.ext
  rw [HermitianMat.rpow_def, HermitianMat.cfc_mat_eq]
  simp only [Real.rpow_one]
  have hspec : A.mat = A.H.eigenvectorUnitary.val *
      Matrix.diagonal (fun i => (A.H.eigenvalues i : ℂ)) * A.H.eigenvectorUnitary.valᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      A.H.spectral_theorem
  exact hspec.symm

theorem herm_rpow_rpow {A : HermitianMat d ℂ} (hA : A.mat.PosDef) (r s : ℝ) :
    (A ^ r) ^ s = A ^ (r * s) := by
  let U := A.H.eigenvectorUnitary
  have h1 : A ^ r = (HermitianMat.diagonal ℂ (fun i => A.H.eigenvalues i ^ r)).conj U.val := by
    apply HermitianMat.ext
    rw [HermitianMat.rpow_def, HermitianMat.cfc_mat_eq, HermitianMat.conj_apply_mat,
      HermitianMat.diagonal_mat]
  rw [h1, HermitianMat.rpow_def, HermitianMat.cfc_conj_unitary, HermitianMat.cfc_diagonal]
  apply HermitianMat.ext
  rw [HermitianMat.conj_apply_mat, HermitianMat.diagonal_mat, HermitianMat.rpow_def,
    HermitianMat.cfc_mat_eq]
  congr 2
  ext i j
  simp only [Matrix.diagonal_apply, Function.comp_apply]
  split_ifs with h
  · rw [← Real.rpow_mul (hA.eigenvalues_pos i).le]
  · rfl

theorem herm_rpow_neg_mul {A : HermitianMat d ℂ} (hA : A.mat.PosDef) (r : ℝ) :
    (A ^ (-r)).mat * (A ^ r).mat = 1 := by
  rw [herm_rpow_add hA (-r) r, neg_add_cancel, herm_rpow_zero_of_posDef, HermitianMat.mat_one]

theorem herm_rpow_mul_neg {A : HermitianMat d ℂ} (hA : A.mat.PosDef) (r : ℝ) :
    (A ^ r).mat * (A ^ (-r)).mat = 1 := by
  rw [herm_rpow_add hA r (-r), add_neg_cancel, herm_rpow_zero_of_posDef, HermitianMat.mat_one]

theorem herm_rpow_neg_one_eq_inv {A : HermitianMat d ℂ} (hA : A.mat.PosDef) :
    (A ^ (-1 : ℝ)).mat = A.mat⁻¹ := by
  have hmul : (A ^ (-1 : ℝ)).mat * A.mat = 1 := by
    have h1 := herm_rpow_neg_mul hA 1
    rw [herm_rpow_one_of_nonneg] at h1
    exact h1
  calc (A ^ (-1 : ℝ)).mat
    _ = (A ^ (-1 : ℝ)).mat * 1 := (Matrix.mul_one _).symm
    _ = (A ^ (-1 : ℝ)).mat * (A.mat * A.mat⁻¹) := by rw [posDef_mul_inv hA]
    _ = ((A ^ (-1 : ℝ)).mat * A.mat) * A.mat⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = A.mat⁻¹ := by rw [hmul, Matrix.one_mul]

theorem posDef_conj_posDef {A B : HermitianMat d ℂ} (hA : A.mat.PosDef) (hB : B.mat.PosDef) :
    (A.conj B.mat).mat.PosDef := by
  rw [HermitianMat.conj_apply_mat, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(A.conj B.mat).H, fun x hx => ?_⟩
  have hne : B.matᴴ.mulVec x ≠ 0 := by
    intro hz
    rw [B.H.eq] at hz
    have hx0 : x = 0 := by
      calc x = (1 : Matrix d d ℂ).mulVec x := (Matrix.one_mulVec x).symm
        _ = (B.mat⁻¹ * B.mat).mulVec x := by rw [posDef_inv_mul hB]
        _ = B.mat⁻¹.mulVec (B.mat.mulVec x) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hz, Matrix.mulVec_zero]
    exact hx hx0
  have hq : star x ⬝ᵥ (B.mat * A.mat * B.matᴴ).mulVec x =
      star (B.matᴴ.mulVec x) ⬝ᵥ A.mat.mulVec (B.matᴴ.mulVec x) := by
    calc star x ⬝ᵥ (B.mat * A.mat * B.matᴴ).mulVec x
      _ = star x ⬝ᵥ (B.mat * (A.mat * B.matᴴ)).mulVec x := by rw [Matrix.mul_assoc]
      _ = star x ⬝ᵥ B.mat.mulVec (A.mat.mulVec (B.matᴴ.mulVec x)) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = (star x ᵥ* B.mat) ⬝ᵥ A.mat.mulVec (B.matᴴ.mulVec x) := Matrix.dotProduct_mulVec _ _ _
      _ = star (B.matᴴ.mulVec x) ⬝ᵥ A.mat.mulVec (B.matᴴ.mulVec x) := by
          rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  rw [hq]
  exact posDef_dot_pos hA hne

theorem herm_rpow_neg_conj {A B : HermitianMat d ℂ} (hA : A.mat.PosDef) (hB : B.mat.PosDef) :
    ((A.conj B.mat) ^ (-1 : ℝ)).mat = (B.mat⁻¹ * A.mat⁻¹ * B.mat⁻¹).conjTransposeᴴ := by
  have hAB : (A.conj B.mat).mat.PosDef := posDef_conj_posDef hA hB
  rw [Matrix.conjTranspose_conjTranspose, herm_rpow_neg_one_eq_inv hAB, HermitianMat.conj_apply_mat,
    B.H.eq]
  have hmul : (B.mat * A.mat * B.mat) * (B.mat⁻¹ * A.mat⁻¹ * B.mat⁻¹) = 1 := by
    calc (B.mat * A.mat * B.mat) * (B.mat⁻¹ * A.mat⁻¹ * B.mat⁻¹)
      _ = B.mat * (A.mat * ((B.mat * B.mat⁻¹) * A.mat⁻¹)) * B.mat⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = B.mat * (A.mat * A.mat⁻¹) * B.mat⁻¹ := by rw [posDef_mul_inv hB, Matrix.one_mul]
      _ = B.mat * B.mat⁻¹ := by rw [posDef_mul_inv hA, Matrix.mul_one]
      _ = 1 := posDef_mul_inv hB
  calc (B.mat * A.mat * B.mat)⁻¹
    _ = (B.mat * A.mat * B.mat)⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = (B.mat * A.mat * B.mat)⁻¹ * ((B.mat * A.mat * B.mat) * (B.mat⁻¹ * A.mat⁻¹ * B.mat⁻¹)) := by
        rw [hmul]
    _ = ((B.mat * A.mat * B.mat)⁻¹ * (B.mat * A.mat * B.mat)) * (B.mat⁻¹ * A.mat⁻¹ * B.mat⁻¹) :=
        (Matrix.mul_assoc _ _ _).symm
    _ = B.mat⁻¹ * A.mat⁻¹ * B.mat⁻¹ := by
        have hAB' : (B.mat * A.mat * B.mat).PosDef := by
          simpa [HermitianMat.conj_apply_mat, B.H.eq] using hAB
        rw [posDef_inv_mul hAB', Matrix.one_mul]

theorem trace_cfc_eq_of_charpoly_eq {A B : HermitianMat d ℂ}
    (hcp : A.mat.charpoly = B.mat.charpoly) (f : ℝ → ℝ) :
    (A.cfc f).trace = (B.cfc f).trace := by
  have hev := MState.eigenvalues_eq_of_charpoly_eq hcp
  rw [herm_trace_cfc, herm_trace_cfc, hev]

theorem trace_rpow_conj_comm {A B : HermitianMat d ℂ}
    (hA : A.mat.PosDef) (hB : B.mat.PosDef) (r : ℝ) :
    ((A.conj (B ^ (1 / 2 : ℝ)).mat) ^ r).trace =
      ((B.conj (A ^ (1 / 2 : ℝ)).mat) ^ r).trace := by
  have hcp : (A.conj (B ^ (1 / 2 : ℝ)).mat).mat.charpoly =
      (B.conj (A ^ (1 / 2 : ℝ)).mat).mat.charpoly := by
    let X : Matrix d d ℂ := (B ^ (1 / 2 : ℝ)).mat * (A ^ (1 / 2 : ℝ)).mat
    have hA1 : (A ^ (1 / 2 : ℝ)).mat * (A ^ (1 / 2 : ℝ)).mat = A.mat := by
      rw [herm_rpow_add hA (1 / 2) (1 / 2)]
      norm_num
      exact congrArg HermitianMat.mat herm_rpow_one_of_nonneg
    have hB1 : (B ^ (1 / 2 : ℝ)).mat * (B ^ (1 / 2 : ℝ)).mat = B.mat := by
      rw [herm_rpow_add hB (1 / 2) (1 / 2)]
      norm_num
      exact congrArg HermitianMat.mat herm_rpow_one_of_nonneg
    have h1 : (A.conj (B ^ (1 / 2 : ℝ)).mat).mat = X * Xᴴ := by
      simp only [HermitianMat.conj_apply_mat, X, Matrix.conjTranspose_mul,
        (A ^ (1 / 2 : ℝ)).H.eq, (B ^ (1 / 2 : ℝ)).H.eq]
      calc (B ^ (1 / 2 : ℝ)).mat * A.mat * (B ^ (1 / 2 : ℝ)).mat
        _ = (B ^ (1 / 2 : ℝ)).mat * ((A ^ (1 / 2 : ℝ)).mat * (A ^ (1 / 2 : ℝ)).mat) *
              (B ^ (1 / 2 : ℝ)).mat := by rw [hA1]
        _ = (B ^ (1 / 2 : ℝ)).mat * (A ^ (1 / 2 : ℝ)).mat *
              ((A ^ (1 / 2 : ℝ)).mat * (B ^ (1 / 2 : ℝ)).mat) := by simp only [Matrix.mul_assoc]
    have h2 : (B.conj (A ^ (1 / 2 : ℝ)).mat).mat = Xᴴ * X := by
      simp only [HermitianMat.conj_apply_mat, X, Matrix.conjTranspose_mul,
        (A ^ (1 / 2 : ℝ)).H.eq, (B ^ (1 / 2 : ℝ)).H.eq]
      calc (A ^ (1 / 2 : ℝ)).mat * B.mat * (A ^ (1 / 2 : ℝ)).mat
        _ = (A ^ (1 / 2 : ℝ)).mat * ((B ^ (1 / 2 : ℝ)).mat * (B ^ (1 / 2 : ℝ)).mat) *
              (A ^ (1 / 2 : ℝ)).mat := by rw [hB1]
        _ = (A ^ (1 / 2 : ℝ)).mat * (B ^ (1 / 2 : ℝ)).mat *
              ((B ^ (1 / 2 : ℝ)).mat * (A ^ (1 / 2 : ℝ)).mat) := by simp only [Matrix.mul_assoc]
    rw [h1, h2]
    exact Matrix.charpoly_mul_comm X Xᴴ
  rw [HermitianMat.rpow_def, HermitianMat.rpow_def]
  exact trace_cfc_eq_of_charpoly_eq hcp (fun x => x ^ r)

theorem trace_rpow_mul_rpow_le {A B : HermitianMat d ℂ}
    (hA : A.mat.PosDef) (hB : B.mat.PosDef) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ((A ^ p).mat * (B ^ (1 - p)).mat).trace.re ≤ p * A.trace + (1 - p) * B.trace := by
  let WU : 𝐔[d] := star A.H.eigenvectorUnitary * B.H.eigenvectorUnitary
  have hWU : WU.val = A.H.eigenvectorUnitary.valᴴ * B.H.eigenvectorUnitary.val := rfl
  have hrow : ∀ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 = 1 := unitary_row_sq WU
  have hcol : ∀ j : d, ∑ i : d, ‖WU.val i j‖ ^ 2 = 1 := unitary_col_sq WU
  have hlhs : ((A ^ p).mat * (B ^ (1 - p)).mat).trace.re =
      ∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 * (A.H.eigenvalues i ^ p * B.H.eigenvalues j ^ (1 - p)) := by
    have h := trace_rpow_conj_eq_sum A B 1 p (1 - p)
    simpa only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, hWU] using h
  rw [hlhs]
  have hsumA : ∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 * A.H.eigenvalues i = A.trace := by
    simp_rw [← Finset.sum_mul, hrow, one_mul]
    exact HermitianMat.sum_eigenvalues_eq_trace A
  have hsumB : ∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 * B.H.eigenvalues j = B.trace := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hcol, one_mul]
    exact HermitianMat.sum_eigenvalues_eq_trace B
  have hle : ∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 *
        (A.H.eigenvalues i ^ p * B.H.eigenvalues j ^ (1 - p)) ≤
      ∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 *
        (p * A.H.eigenvalues i + (1 - p) * B.H.eigenvalues j) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact Real.geom_mean_le_arith_mean2_weighted hp0.le (sub_nonneg.mpr hp1.le)
      (hA.eigenvalues_pos i).le (hB.eigenvalues_pos j).le (add_sub_cancel p 1)
  have hsplit : ∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 *
        (p * A.H.eigenvalues i + (1 - p) * B.H.eigenvalues j) =
      p * A.trace + (1 - p) * B.trace := by
    rw [← hsumA, ← hsumB]
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  exact hle.trans_eq hsplit

theorem inner_cfc_eq_sum (A B : HermitianMat d ℂ) (f : ℝ → ℝ) :
    ⟪A, B.cfc f⟫ = ∑ i : d, ∑ j : d,
      ‖(A.H.eigenvectorUnitary.valᴴ * B.H.eigenvectorUnitary.val) i j‖ ^ 2 *
        (A.H.eigenvalues i * f (B.H.eigenvalues j)) := by
  let UA := A.H.eigenvectorUnitary.val
  let UB := B.H.eigenvectorUnitary.val
  let WU : 𝐔[d] := star A.H.eigenvectorUnitary * B.H.eigenvectorUnitary
  have hWU : WU.val = UAᴴ * UB := rfl
  have hW' : WU.valᴴ = UBᴴ * UA := by
    rw [hWU, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hsA : A.mat = UA * Matrix.diagonal (fun i => (A.H.eigenvalues i : ℂ)) * UAᴴ := by
    simpa [UA, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      A.H.spectral_theorem
  have hsB : (B.cfc f).mat = UB * Matrix.diagonal (fun j => (f (B.H.eigenvalues j) : ℂ)) * UBᴴ :=
    HermitianMat.cfc_mat_eq B f
  rw [HermitianMat.inner_eq_re_trace]
  have htr : (A.mat * (B.cfc f).mat).trace =
      (Matrix.diagonal (fun i => (A.H.eigenvalues i : ℂ)) * WU.val *
        Matrix.diagonal (fun j => (f (B.H.eigenvalues j) : ℂ)) * WU.valᴴ).trace := by
    conv_lhs => rw [hsA, hsB]
    have hassoc : (UA * Matrix.diagonal (fun i => (A.H.eigenvalues i : ℂ)) * UAᴴ) *
        (UB * Matrix.diagonal (fun j => (f (B.H.eigenvalues j) : ℂ)) * UBᴴ) =
        UA * (Matrix.diagonal (fun i => (A.H.eigenvalues i : ℂ)) * (UAᴴ * UB) *
          Matrix.diagonal (fun j => (f (B.H.eigenvalues j) : ℂ)) * UBᴴ) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, Matrix.trace_mul_comm]
    have h2 : Matrix.diagonal (fun i => (A.H.eigenvalues i : ℂ)) * (UAᴴ * UB) *
          Matrix.diagonal (fun j => (f (B.H.eigenvalues j) : ℂ)) * UBᴴ * UA =
        Matrix.diagonal (fun i => (A.H.eigenvalues i : ℂ)) * WU.val *
          Matrix.diagonal (fun j => (f (B.H.eigenvalues j) : ℂ)) * WU.valᴴ := by
      rw [hW', hWU]; simp only [Matrix.mul_assoc]
    rw [h2]
  rw [htr, trace_diag_mul_diag_conj WU.val (fun i => A.H.eigenvalues i) (fun j => f (B.H.eigenvalues j))]
  simp only [Complex.re_sum, Complex.ofReal_re, hWU, UA, UB]

theorem inner_eq_sum_eigenvalues (A B : HermitianMat d ℂ) :
    ⟪A, B⟫ = ∑ i : d, ∑ j : d,
      ‖(A.H.eigenvectorUnitary.valᴴ * B.H.eigenvectorUnitary.val) i j‖ ^ 2 *
        (A.H.eigenvalues i * B.H.eigenvalues j) := by
  simpa [HermitianMat.cfc_id] using inner_cfc_eq_sum A B id

theorem trace_rpow_le_young {X W : HermitianMat d ℂ}
    (hX : X.mat.PosDef) (hW : W.mat.PosDef) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (X ^ α).trace ≤ α * ⟪X, W⟫ + (1 - α) * (W ^ (-α / (1 - α))).trace := by
  let WU : 𝐔[d] := star X.H.eigenvectorUnitary * W.H.eigenvectorUnitary
  have hWU : WU.val = X.H.eigenvectorUnitary.valᴴ * W.H.eigenvectorUnitary.val := rfl
  have hrow : ∀ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 = 1 := unitary_row_sq WU
  have hcol : ∀ j : d, ∑ i : d, ‖WU.val i j‖ ^ 2 = 1 := unitary_col_sq WU
  have hXtr : (X ^ α).trace = ∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 * X.H.eigenvalues i ^ α := by
    rw [HermitianMat.rpow_def, herm_trace_cfc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, hrow i, one_mul]
  have hWtr : (W ^ (-α / (1 - α))).trace =
      ∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 * W.H.eigenvalues j ^ (-α / (1 - α)) := by
    rw [HermitianMat.rpow_def, herm_trace_cfc, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, hcol j, one_mul]
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  rw [hXtr, hWtr, inner_eq_sum_eigenvalues]
  have hpt : ∀ i j : d,
      X.H.eigenvalues i ^ α ≤
        α * (X.H.eigenvalues i * W.H.eigenvalues j) +
          (1 - α) * W.H.eigenvalues j ^ (-α / (1 - α)) := fun i j => by
    have hx := hX.eigenvalues_pos i
    have hw := hW.eigenvalues_pos j
    have hgm := Real.geom_mean_le_arith_mean2_weighted hα0.le h1α.le
      (mul_pos hx hw).le (Real.rpow_pos_of_pos hw (-α / (1 - α))).le (add_sub_cancel α 1)
    have heq : (X.H.eigenvalues i * W.H.eigenvalues j) ^ α *
        (W.H.eigenvalues j ^ (-α / (1 - α))) ^ (1 - α) = X.H.eigenvalues i ^ α := by
      rw [Real.mul_rpow hx.le hw.le, ← Real.rpow_mul hw.le, div_mul_cancel₀ _ h1α.ne',
        mul_assoc, ← Real.rpow_add hw, add_neg_cancel, Real.rpow_zero, mul_one]
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hpt i j) (sq_nonneg ‖WU.val i j‖)
  have hsplit : ∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 *
        (α * (X.H.eigenvalues i * W.H.eigenvalues j) +
          (1 - α) * W.H.eigenvalues j ^ (-α / (1 - α))) =
      α * (∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 * (X.H.eigenvalues i * W.H.eigenvalues j)) +
        (1 - α) * (∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 * W.H.eigenvalues j ^ (-α / (1 - α))) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simpa only [hWU] using hsum.trans_eq hsplit

theorem trace_rpow_ge_young {X W : HermitianMat d ℂ}
    (hX : X.mat.PosDef) (hW : W.mat.PosDef) {α : ℝ} (hα1 : 1 < α) :
    α * ⟪X, W⟫ - (α - 1) * (W ^ (α / (α - 1))).trace ≤ (X ^ α).trace := by
  let WU : 𝐔[d] := star X.H.eigenvectorUnitary * W.H.eigenvectorUnitary
  have hWU : WU.val = X.H.eigenvectorUnitary.valᴴ * W.H.eigenvectorUnitary.val := rfl
  have hrow : ∀ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 = 1 := unitary_row_sq WU
  have hcol : ∀ j : d, ∑ i : d, ‖WU.val i j‖ ^ 2 = 1 := unitary_col_sq WU
  have hXtr : (X ^ α).trace = ∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 * X.H.eigenvalues i ^ α := by
    rw [HermitianMat.rpow_def, herm_trace_cfc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, hrow i, one_mul]
  have hWtr : (W ^ (α / (α - 1))).trace =
      ∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 * W.H.eigenvalues j ^ (α / (α - 1)) := by
    rw [HermitianMat.rpow_def, herm_trace_cfc, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, hcol j, one_mul]
  have hα0 : 0 < α := lt_trans zero_lt_one hα1
  have hαm1 : 0 < α - 1 := sub_pos.mpr hα1
  rw [hXtr, hWtr, inner_eq_sum_eigenvalues]
  have hpt : ∀ i j : d,
      α * (X.H.eigenvalues i * W.H.eigenvalues j) -
          (α - 1) * W.H.eigenvalues j ^ (α / (α - 1)) ≤ X.H.eigenvalues i ^ α := fun i j => by
    have hx := hX.eigenvalues_pos i
    have hw := hW.eigenvalues_pos j
    have hp1 : 0 ≤ 1 / α := div_nonneg zero_le_one hα0.le
    have hp2 : 0 ≤ (α - 1) / α := div_nonneg hαm1.le hα0.le
    have hsum1 : 1 / α + (α - 1) / α = 1 := by field_simp [hα0.ne']; ring
    have hgm := Real.geom_mean_le_arith_mean2_weighted hp1 hp2
      (Real.rpow_pos_of_pos hx α).le (Real.rpow_pos_of_pos hw (α / (α - 1))).le hsum1
    have heq : (X.H.eigenvalues i ^ α) ^ (1 / α) *
        (W.H.eigenvalues j ^ (α / (α - 1))) ^ ((α - 1) / α) =
        X.H.eigenvalues i * W.H.eigenvalues j := by
      rw [← Real.rpow_mul hx.le, ← Real.rpow_mul hw.le, mul_one_div_cancel hα0.ne',
        div_mul_div_cancel₀ hαm1.ne', div_self hα0.ne', Real.rpow_one, Real.rpow_one]
    rw [heq] at hgm
    have hmul := mul_le_mul_of_nonneg_left hgm hα0.le
    have hrhs : α * (1 / α * X.H.eigenvalues i ^ α +
        (α - 1) / α * W.H.eigenvalues j ^ (α / (α - 1))) =
        X.H.eigenvalues i ^ α + (α - 1) * W.H.eigenvalues j ^ (α / (α - 1)) := by
      field_simp [hα0.ne']
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hpt i j) (sq_nonneg ‖WU.val i j‖)
  have hsplit : ∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 *
        (α * (X.H.eigenvalues i * W.H.eigenvalues j) -
          (α - 1) * W.H.eigenvalues j ^ (α / (α - 1))) =
      α * (∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 * (X.H.eigenvalues i * W.H.eigenvalues j)) -
        (α - 1) * (∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 * W.H.eigenvalues j ^ (α / (α - 1))) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simpa only [hWU] using hsplit.symm.le.trans hsum

end RpowAndYoung

section FrankLieb

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem epstein_concavity {C B₁ B₂ : HermitianMat d ℂ}
    (hC : C.mat.PosDef) (hB1 : B₁.mat.PosDef) (hB2 : B₂.mat.PosDef)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let B : HermitianMat d ℂ := s • B₁ + (1 - s) • B₂
    s * (((B₁ ^ p).conj C.mat) ^ (1 / p)).trace +
      (1 - s) * (((B₂ ^ p).conj C.mat) ^ (1 / p)).trace ≤
      (((B ^ p).conj C.mat) ^ (1 / p)).trace := by
  intro B
  have hB : B.mat.PosDef := posDef_convex_comb hB1 hB2 hs0 hs1
  let Y₁ : HermitianMat d ℂ := ((B₁ ^ p).conj C.mat) ^ (1 / p)
  let Y₂ : HermitianMat d ℂ := ((B₂ ^ p).conj C.mat) ^ (1 / p)
  let Y : HermitianMat d ℂ := s • Y₁ + (1 - s) • Y₂
  let Z : HermitianMat d ℂ := ((B ^ p).conj C.mat) ^ (1 / p)
  have hY1 : Y₁.mat.PosDef := herm_rpow_posDef (posDef_conj_posDef (herm_rpow_posDef hB1 p) hC) _
  have hY2 : Y₂.mat.PosDef := herm_rpow_posDef (posDef_conj_posDef (herm_rpow_posDef hB2 p) hC) _
  have hY : Y.mat.PosDef := posDef_convex_comb hY1 hY2 hs0 hs1
  have hZ : Z.mat.PosDef := herm_rpow_posDef (posDef_conj_posDef (herm_rpow_posDef hB p) hC) _
  have htr_id : ∀ (X M : HermitianMat d ℂ), X.mat.PosDef → M.mat.PosDef →
      (C.matᴴ * (X ^ (1 - p)).mat * C.mat * (M ^ p).mat).trace.re =
        ((X ^ (1 - p)).mat * ((((M ^ p).conj C.mat) ^ (1 / p)) ^ p).mat).trace.re := fun X M _hX hM => by
    have hpow : (((M ^ p).conj C.mat) ^ (1 / p)) ^ p = (M ^ p).conj C.mat := by
      rw [herm_rpow_rpow (posDef_conj_posDef (herm_rpow_posDef hM p) hC), one_div_mul_cancel hp0.ne',
        herm_rpow_one_of_nonneg]
    rw [hpow, HermitianMat.conj_apply_mat, C.H.eq]
    apply congrArg Complex.re
    calc (C.mat * (X ^ (1 - p)).mat * C.mat * (M ^ p).mat).trace
      _ = ((X ^ (1 - p)).mat * C.mat * (M ^ p).mat * C.mat).trace := by
          rw [Matrix.mul_assoc C.mat, Matrix.mul_assoc C.mat, Matrix.trace_mul_comm]
      _ = ((X ^ (1 - p)).mat * (C.mat * (M ^ p).mat * C.mat)).trace := by
          apply congrArg Matrix.trace; simp only [Matrix.mul_assoc]
  have htr_self : ∀ (M : HermitianMat d ℂ) (hM : M.mat.PosDef),
      let W : HermitianMat d ℂ := ((M ^ p).conj C.mat) ^ (1 / p)
      (C.matᴴ * (W ^ (1 - p)).mat * C.mat * (M ^ p).mat).trace.re = W.trace := fun M hM => by
    intro W
    have hW : W.mat.PosDef := herm_rpow_posDef (posDef_conj_posDef (herm_rpow_posDef hM p) hC) _
    rw [htr_id W M hW hM, herm_rpow_add hW (1 - p) p, sub_add_cancel,
      herm_rpow_one_of_nonneg]
    rfl
  have hlieb := lieb_concavity (p := 1 - p) (by linarith) (by linarith) hY1 hY2 hB1 hB2 C.mat hs0 hs1
  have h1p : (1 : ℝ) - (1 - p) = p := by ring
  rw [h1p] at hlieb
  have hL1 : (C.matᴴ * (Y₁ ^ (1 - p)).mat * C.mat * (B₁ ^ p).mat).trace.re = Y₁.trace := htr_self B₁ hB1
  have hL2 : (C.matᴴ * (Y₂ ^ (1 - p)).mat * C.mat * (B₂ ^ p).mat).trace.re = Y₂.trace := htr_self B₂ hB2
  have hR : (C.matᴴ * (Y ^ (1 - p)).mat * C.mat * (B ^ p).mat).trace.re =
      ((Y ^ (1 - p)).mat * (Z ^ p).mat).trace.re := htr_id Y B hY hB
  have hYtr : Y.trace = s * Y₁.trace + (1 - s) * Y₂.trace := by
    simp only [Y, HermitianMat.trace_add, HermitianMat.trace_smul]
  have hyoung : ((Y ^ (1 - p)).mat * (Z ^ p).mat).trace.re ≤ (1 - p) * Y.trace + p * Z.trace := by
    have hy := trace_rpow_mul_rpow_le hY hZ (p := 1 - p) (by linarith) (by linarith)
    rw [h1p] at hy
    exact hy
  have hcomb : Y.trace ≤ (1 - p) * Y.trace + p * Z.trace := by
    have hlieb' : s * Y₁.trace + (1 - s) * Y₂.trace ≤ ((Y ^ (1 - p)).mat * (Z ^ p).mat).trace.re := by
      have hYeq : s • Y₁ + (1 - s) • Y₂ = Y := rfl
      have hBeq : s • B₁ + (1 - s) • B₂ = B := rfl
      rw [← hL1, ← hL2, ← hR]
      exact hlieb
    linarith
  have hYZ : Y.trace ≤ Z.trace := by nlinarith
  linarith

def sandwichedRenyiQ (α : ℝ) (A B : HermitianMat d ℂ) : ℝ :=
  ((A.conj (B ^ ((1 - α) / (2 * α))).mat) ^ α).trace

theorem frank_lieb_concave {A₁ A₂ B₁ B₂ : HermitianMat d ℂ}
    (hA1 : A₁.mat.PosDef) (hA2 : A₂.mat.PosDef) (hB1 : B₁.mat.PosDef) (hB2 : B₂.mat.PosDef)
    {α : ℝ} (hα_lo : 1 / 2 ≤ α) (hα_hi : α < 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let A : HermitianMat d ℂ := s • A₁ + (1 - s) • A₂
    let B : HermitianMat d ℂ := s • B₁ + (1 - s) • B₂
    s * sandwichedRenyiQ α A₁ B₁ + (1 - s) * sandwichedRenyiQ α A₂ B₂ ≤
      sandwichedRenyiQ α A B := by
  intro A B
  have hα0 : 0 < α := by linarith
  have h1α : 0 < 1 - α := sub_pos.mpr hα_hi
  have hA : A.mat.PosDef := posDef_convex_comb hA1 hA2 hs0 hs1
  have hB : B.mat.PosDef := posDef_convex_comb hB1 hB2 hs0 hs1
  let r : ℝ := (1 - α) / α
  have hr0 : 0 < r := div_pos h1α hα0
  have hr1 : r ≤ 1 := by
    simp only [r]
    rw [div_le_one hα0]
    linarith
  have hr_half : r / 2 = (1 - α) / (2 * α) := by simp only [r]; ring
  let X : HermitianMat d ℂ := A.conj (B ^ (r / 2)).mat
  have hX : X.mat.PosDef := posDef_conj_posDef hA (herm_rpow_posDef hB _)
  let H : HermitianMat d ℂ := (X ^ (α - 1)).conj (B ^ (r / 2)).mat
  have hH : H.mat.PosDef := posDef_conj_posDef (herm_rpow_posDef hX _) (herm_rpow_posDef hB _)
  let Hinv : HermitianMat d ℂ := H ^ (-1 : ℝ)
  have hHinv : Hinv.mat.PosDef := herm_rpow_posDef hH (-1)
  have hHinv_half : (Hinv ^ (1 / 2 : ℝ)).mat.PosDef := herm_rpow_posDef hHinv (1 / 2)
  have hpair : ∀ (Ai Bi : HermitianMat d ℂ), Ai.mat.PosDef → Bi.mat.PosDef →
      sandwichedRenyiQ α Ai Bi ≤
        α * ⟪Ai, H⟫ + (1 - α) * (((Bi ^ r).conj (Hinv ^ (1 / 2 : ℝ)).mat) ^ (1 / r)).trace := by
    intro Ai Bi hAi hBi
    let Xi : HermitianMat d ℂ := Ai.conj (Bi ^ (r / 2)).mat
    let Wi : HermitianMat d ℂ := H.conj (Bi ^ (-r / 2)).mat
    have hXi : Xi.mat.PosDef := posDef_conj_posDef hAi (herm_rpow_posDef hBi _)
    have hWi : Wi.mat.PosDef := posDef_conj_posDef hH (herm_rpow_posDef hBi _)
    have hQ : sandwichedRenyiQ α Ai Bi = (Xi ^ α).trace := by
      simp only [sandwichedRenyiQ, Xi, hr_half]
    have hinner : ⟪Xi, Wi⟫ = ⟪Ai, H⟫ := by
      rw [HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]
      apply congrArg Complex.re
      simp only [Xi, Wi, HermitianMat.conj_apply_mat, (Bi ^ (r / 2)).H.eq, (Bi ^ (-r / 2)).H.eq]
      have hmul1 : (Bi ^ (r / 2)).mat * (Bi ^ (-r / 2)).mat = 1 := by
        have h := herm_rpow_mul_neg hBi (r / 2)
        have heq : -(r / 2) = -r / 2 := by ring
        rw [heq] at h; exact h
      calc ((Bi ^ (r / 2)).mat * Ai.mat * (Bi ^ (r / 2)).mat *
            ((Bi ^ (-r / 2)).mat * H.mat * (Bi ^ (-r / 2)).mat)).trace
        _ = ((Bi ^ (r / 2)).mat * Ai.mat * ((Bi ^ (r / 2)).mat * (Bi ^ (-r / 2)).mat) *
              H.mat * (Bi ^ (-r / 2)).mat).trace := by
            apply congrArg Matrix.trace; simp only [Matrix.mul_assoc]
        _ = ((Bi ^ (r / 2)).mat * Ai.mat * H.mat * (Bi ^ (-r / 2)).mat).trace := by
            rw [hmul1, Matrix.mul_one]
        _ = ((Bi ^ (-r / 2)).mat * (Bi ^ (r / 2)).mat * Ai.mat * H.mat).trace := by
            rw [Matrix.trace_mul_comm]
            apply congrArg Matrix.trace; simp only [Matrix.mul_assoc]
        _ = (Ai.mat * H.mat).trace := by
            have hmul2 : (Bi ^ (-r / 2)).mat * (Bi ^ (r / 2)).mat = 1 := by
              have h := herm_rpow_neg_mul hBi (r / 2)
              have heq : -(r / 2) = -r / 2 := by ring
              rw [heq] at h; exact h
            rw [hmul2, Matrix.one_mul]
    have hWpow : (Wi ^ (-α / (1 - α))).trace =
        (((Bi ^ r).conj (Hinv ^ (1 / 2 : ℝ)).mat) ^ (1 / r)).trace := by
      have hexp : -α / (1 - α) = (-1 : ℝ) * (1 / r) := by
        simp only [r]; field_simp [hα0.ne', h1α.ne']
      rw [hexp, ← herm_rpow_rpow hWi (-1) (1 / r)]
      have hWinv : Wi ^ (-1 : ℝ) = Hinv.conj ((Bi ^ r) ^ (1 / 2 : ℝ)).mat := by
        apply HermitianMat.ext
        rw [herm_rpow_neg_conj hH (herm_rpow_posDef hBi (-r / 2)),
          Matrix.conjTranspose_conjTranspose, herm_rpow_rpow hBi r (1 / 2)]
        have hr2 : r * (1 / 2 : ℝ) = r / 2 := by ring
        rw [hr2, HermitianMat.conj_apply_mat (Bi ^ (r / 2)).mat Hinv,
          (Bi ^ (r / 2)).H.eq, ← herm_rpow_neg_one_eq_inv hH]
        have hBinv : ((Bi ^ (-r / 2)).mat)⁻¹ = (Bi ^ (r / 2)).mat := by
          rw [← herm_rpow_neg_one_eq_inv (herm_rpow_posDef hBi (-r / 2)),
            herm_rpow_rpow hBi (-r / 2) (-1)]
          congr 2; ring
        rw [hBinv]
      rw [hWinv]
      exact trace_rpow_conj_comm hHinv (herm_rpow_posDef hBi r) (1 / r)
    rw [hQ, ← hinner, ← hWpow]
    exact trace_rpow_le_young hXi hWi hα0 hα_hi
  have h1 := hpair A₁ B₁ hA1 hB1
  have h2 := hpair A₂ B₂ hA2 hB2
  have hB_eq : α * ⟪A, H⟫ + (1 - α) * (((B ^ r).conj (Hinv ^ (1 / 2 : ℝ)).mat) ^ (1 / r)).trace =
      sandwichedRenyiQ α A B := by
    have hAH : ⟪A, H⟫ = (X ^ α).trace := by
      rw [HermitianMat.inner_eq_re_trace]
      have htr : (A.mat * H.mat).trace = (X.mat * (X ^ (α - 1)).mat).trace := by
        simp only [X, H, HermitianMat.conj_apply_mat, (B ^ (r / 2)).H.eq]
        rw [← Matrix.mul_assoc A.mat, Matrix.trace_mul_cycle]
        apply congrArg Matrix.trace; simp only [Matrix.mul_assoc]
      have hX1 : X.mat * (X ^ (α - 1)).mat = (X ^ α).mat := by
        have h1' : X.mat = (X ^ (1 : ℝ)).mat :=
          (congrArg HermitianMat.mat herm_rpow_one_of_nonneg).symm
        rw [h1', herm_rpow_add hX 1 (α - 1)]
        have h1a : 1 + (α - 1) = α := by ring
        rw [h1a]
      rw [htr, hX1]; rfl
    have hBH : (((B ^ r).conj (Hinv ^ (1 / 2 : ℝ)).mat) ^ (1 / r)).trace = (X ^ α).trace := by
      rw [← trace_rpow_conj_comm hHinv (herm_rpow_posDef hB r) (1 / r)]
      have hHinv_conj : Hinv.conj ((B ^ r) ^ (1 / 2 : ℝ)).mat = X ^ (1 - α) := by
        apply HermitianMat.ext
        rw [herm_rpow_rpow hB r (1 / 2)]
        have hr2 : r * (1 / 2 : ℝ) = r / 2 := by ring
        rw [hr2, HermitianMat.conj_apply_mat, (B ^ (r / 2)).H.eq]
        have hHinv_mat : Hinv.mat = (B ^ (-r / 2)).mat * (X ^ (1 - α)).mat * (B ^ (-r / 2)).mat := by
          simp only [Hinv, H]
          rw [herm_rpow_neg_conj (herm_rpow_posDef hX (α - 1)) (herm_rpow_posDef hB (r / 2)),
            Matrix.conjTranspose_conjTranspose]
          have hBinv : ((B ^ (r / 2)).mat)⁻¹ = (B ^ (-r / 2)).mat := by
            rw [← herm_rpow_neg_one_eq_inv (herm_rpow_posDef hB (r / 2)),
              herm_rpow_rpow hB (r / 2) (-1)]
            congr 2; ring
          have hXinv : ((X ^ (α - 1)).mat)⁻¹ = (X ^ (1 - α)).mat := by
            rw [← herm_rpow_neg_one_eq_inv (herm_rpow_posDef hX (α - 1)),
              herm_rpow_rpow hX (α - 1) (-1)]
            congr 2; ring
          rw [hBinv, hXinv]
        rw [hHinv_mat]
        have hmul1 : (B ^ (r / 2)).mat * (B ^ (-r / 2)).mat = 1 := by
          have h := herm_rpow_mul_neg hB (r / 2)
          have heq : -(r / 2) = -r / 2 := by ring
          rw [heq] at h; exact h
        have hmul2 : (B ^ (-r / 2)).mat * (B ^ (r / 2)).mat = 1 := by
          have h := herm_rpow_neg_mul hB (r / 2)
          have heq : -(r / 2) = -r / 2 := by ring
          rw [heq] at h; exact h
        calc (B ^ (r / 2)).mat * ((B ^ (-r / 2)).mat * (X ^ (1 - α)).mat * (B ^ (-r / 2)).mat) *
              (B ^ (r / 2)).mat
          _ = ((B ^ (r / 2)).mat * (B ^ (-r / 2)).mat) * (X ^ (1 - α)).mat *
                ((B ^ (-r / 2)).mat * (B ^ (r / 2)).mat) := by simp only [Matrix.mul_assoc]
          _ = (X ^ (1 - α)).mat := by rw [hmul1, hmul2, Matrix.one_mul, Matrix.mul_one]
      rw [hHinv_conj, herm_rpow_rpow hX (1 - α) (1 / r)]
      have hexp : (1 - α) * (1 / r) = α := by simp only [r]; field_simp [hα0.ne', h1α.ne']
      rw [hexp]
    have hQ : sandwichedRenyiQ α A B = (X ^ α).trace := by simp only [sandwichedRenyiQ, X, hr_half]
    rw [hAH, hBH, hQ]
    ring
  have hlinA : s * ⟪A₁, H⟫ + (1 - s) * ⟪A₂, H⟫ = ⟪A, H⟫ := by
    simp only [A, HermitianMat.inner_add_left, HermitianMat.inner_smul_left]
  have hconc : s * (((B₁ ^ r).conj (Hinv ^ (1 / 2 : ℝ)).mat) ^ (1 / r)).trace +
      (1 - s) * (((B₂ ^ r).conj (Hinv ^ (1 / 2 : ℝ)).mat) ^ (1 / r)).trace ≤
      (((B ^ r).conj (Hinv ^ (1 / 2 : ℝ)).mat) ^ (1 / r)).trace := by
    rcases eq_or_lt_of_le hr1 with hr_eq1 | hr_lt1
    · rw [hr_eq1, div_one]
      have hsimp : ∀ (M : HermitianMat d ℂ) (hM : M.mat.PosDef),
          (((M ^ (1 : ℝ)).conj (Hinv ^ (1 / 2 : ℝ)).mat) ^ (1 : ℝ)).trace = ⟪M, Hinv⟫ := fun M hM => by
        rw [herm_rpow_one_of_nonneg, herm_rpow_one_of_nonneg,
          HermitianMat.inner_eq_re_trace]
        apply congrArg Complex.re
        simp only [HermitianMat.conj_apply_mat, (Hinv ^ (1 / 2 : ℝ)).H.eq]
        have hsq : (Hinv ^ (1 / 2 : ℝ)).mat * (Hinv ^ (1 / 2 : ℝ)).mat = Hinv.mat := by
          rw [herm_rpow_add hHinv (1 / 2) (1 / 2)]
          norm_num
          exact congrArg HermitianMat.mat herm_rpow_one_of_nonneg
        rw [Matrix.trace_mul_cycle, hsq]
        exact Matrix.trace_mul_comm _ _
      rw [hsimp B₁ hB1, hsimp B₂ hB2, hsimp B hB]
      simp only [B, HermitianMat.inner_add_left, HermitianMat.inner_smul_left, le_refl]
    · exact epstein_concavity hHinv_half hB1 hB2 hr0 hr_lt1 hs0 hs1
  have hs1' : 0 ≤ 1 - s := sub_nonneg.mpr hs1
  nlinarith

theorem frank_lieb_convex {A₁ A₂ B₁ B₂ : HermitianMat d ℂ}
    (hA1 : A₁.mat.PosDef) (hA2 : A₂.mat.PosDef) (hB1 : B₁.mat.PosDef) (hB2 : B₂.mat.PosDef)
    {α : ℝ} (hα1 : 1 < α) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let A : HermitianMat d ℂ := s • A₁ + (1 - s) • A₂
    let B : HermitianMat d ℂ := s • B₁ + (1 - s) • B₂
    sandwichedRenyiQ α A B ≤
      s * sandwichedRenyiQ α A₁ B₁ + (1 - s) * sandwichedRenyiQ α A₂ B₂ := by
  intro A B
  have hα0 : 0 < α := lt_trans zero_lt_one hα1
  have hαm1 : 0 < α - 1 := sub_pos.mpr hα1
  have hA : A.mat.PosDef := posDef_convex_comb hA1 hA2 hs0 hs1
  have hB : B.mat.PosDef := posDef_convex_comb hB1 hB2 hs0 hs1
  let p : ℝ := (α - 1) / α
  have hp0 : 0 < p := div_pos hαm1 hα0
  have hp1 : p < 1 := by
    simp only [p]
    rw [div_lt_one hα0]
    linarith
  have hp_neg_half : -p / 2 = (1 - α) / (2 * α) := by simp only [p]; ring
  let X : HermitianMat d ℂ := A.conj (B ^ (-p / 2)).mat
  have hX : X.mat.PosDef := posDef_conj_posDef hA (herm_rpow_posDef hB _)
  let H : HermitianMat d ℂ := (X ^ (α - 1)).conj (B ^ (-p / 2)).mat
  have hH : H.mat.PosDef := posDef_conj_posDef (herm_rpow_posDef hX _) (herm_rpow_posDef hB _)
  have hH_half : (H ^ (1 / 2 : ℝ)).mat.PosDef := herm_rpow_posDef hH (1 / 2)
  have hpair : ∀ (Ai Bi : HermitianMat d ℂ), Ai.mat.PosDef → Bi.mat.PosDef →
      α * ⟪Ai, H⟫ - (α - 1) * (((Bi ^ p).conj (H ^ (1 / 2 : ℝ)).mat) ^ (1 / p)).trace ≤
        sandwichedRenyiQ α Ai Bi := by
    intro Ai Bi hAi hBi
    let Xi : HermitianMat d ℂ := Ai.conj (Bi ^ (-p / 2)).mat
    let Wi : HermitianMat d ℂ := H.conj (Bi ^ (p / 2)).mat
    have hXi : Xi.mat.PosDef := posDef_conj_posDef hAi (herm_rpow_posDef hBi _)
    have hWi : Wi.mat.PosDef := posDef_conj_posDef hH (herm_rpow_posDef hBi _)
    have hQ : sandwichedRenyiQ α Ai Bi = (Xi ^ α).trace := by
      simp only [sandwichedRenyiQ, Xi, hp_neg_half]
    have hinner : ⟪Xi, Wi⟫ = ⟪Ai, H⟫ := by
      rw [HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]
      apply congrArg Complex.re
      simp only [Xi, Wi, HermitianMat.conj_apply_mat, (Bi ^ (-p / 2)).H.eq, (Bi ^ (p / 2)).H.eq]
      have hmul1 : (Bi ^ (-p / 2)).mat * (Bi ^ (p / 2)).mat = 1 := by
        have h := herm_rpow_neg_mul hBi (p / 2)
        have heq : -(p / 2) = -p / 2 := by ring
        rw [heq] at h; exact h
      have hmul2 : (Bi ^ (p / 2)).mat * (Bi ^ (-p / 2)).mat = 1 := by
        have h := herm_rpow_mul_neg hBi (p / 2)
        have heq : -(p / 2) = -p / 2 := by ring
        rw [heq] at h; exact h
      calc ((Bi ^ (-p / 2)).mat * Ai.mat * (Bi ^ (-p / 2)).mat *
            ((Bi ^ (p / 2)).mat * H.mat * (Bi ^ (p / 2)).mat)).trace
        _ = ((Bi ^ (-p / 2)).mat * Ai.mat * ((Bi ^ (-p / 2)).mat * (Bi ^ (p / 2)).mat) *
              H.mat * (Bi ^ (p / 2)).mat).trace := by
            apply congrArg Matrix.trace; simp only [Matrix.mul_assoc]
        _ = ((Bi ^ (-p / 2)).mat * Ai.mat * H.mat * (Bi ^ (p / 2)).mat).trace := by
            rw [hmul1, Matrix.mul_one]
        _ = ((Bi ^ (p / 2)).mat * (Bi ^ (-p / 2)).mat * Ai.mat * H.mat).trace := by
            rw [Matrix.trace_mul_comm]
            apply congrArg Matrix.trace; simp only [Matrix.mul_assoc]
        _ = (Ai.mat * H.mat).trace := by rw [hmul2, Matrix.one_mul]
    have hWpow : (Wi ^ (α / (α - 1))).trace =
        (((Bi ^ p).conj (H ^ (1 / 2 : ℝ)).mat) ^ (1 / p)).trace := by
      have hexp : α / (α - 1) = 1 / p := by simp only [p]; field_simp [hα0.ne', hαm1.ne']
      rw [hexp]
      have hWi_eq : Wi = H.conj ((Bi ^ p) ^ (1 / 2 : ℝ)).mat := by
        rw [herm_rpow_rpow hBi p (1 / 2)]
        have hp2 : p * (1 / 2 : ℝ) = p / 2 := by ring
        rw [hp2]
      rw [hWi_eq]
      exact trace_rpow_conj_comm hH (herm_rpow_posDef hBi p) (1 / p)
    rw [hQ, ← hinner, ← hWpow]
    exact trace_rpow_ge_young hXi hWi hα1
  have h1 := hpair A₁ B₁ hA1 hB1
  have h2 := hpair A₂ B₂ hA2 hB2
  have hB_eq : α * ⟪A, H⟫ - (α - 1) * (((B ^ p).conj (H ^ (1 / 2 : ℝ)).mat) ^ (1 / p)).trace =
      sandwichedRenyiQ α A B := by
    have hAH : ⟪A, H⟫ = (X ^ α).trace := by
      rw [HermitianMat.inner_eq_re_trace]
      have htr : (A.mat * H.mat).trace = (X.mat * (X ^ (α - 1)).mat).trace := by
        simp only [X, H, HermitianMat.conj_apply_mat, (B ^ (-p / 2)).H.eq]
        rw [← Matrix.mul_assoc A.mat, Matrix.trace_mul_cycle]
        apply congrArg Matrix.trace; simp only [Matrix.mul_assoc]
      have hX1 : X.mat * (X ^ (α - 1)).mat = (X ^ α).mat := by
        have h1' : X.mat = (X ^ (1 : ℝ)).mat :=
          (congrArg HermitianMat.mat herm_rpow_one_of_nonneg).symm
        rw [h1', herm_rpow_add hX 1 (α - 1)]
        have h1a : 1 + (α - 1) = α := by ring
        rw [h1a]
      rw [htr, hX1]; rfl
    have hBH : (((B ^ p).conj (H ^ (1 / 2 : ℝ)).mat) ^ (1 / p)).trace = (X ^ α).trace := by
      rw [← trace_rpow_conj_comm hH (herm_rpow_posDef hB p) (1 / p)]
      have hHconj : H.conj ((B ^ p) ^ (1 / 2 : ℝ)).mat = X ^ (α - 1) := by
        apply HermitianMat.ext
        rw [herm_rpow_rpow hB p (1 / 2)]
        have hp2 : p * (1 / 2 : ℝ) = p / 2 := by ring
        rw [hp2]
        simp only [H, HermitianMat.conj_apply_mat, (B ^ (p / 2)).H.eq, (B ^ (-p / 2)).H.eq]
        have hmul1 : (B ^ (p / 2)).mat * (B ^ (-p / 2)).mat = 1 := by
          have h := herm_rpow_mul_neg hB (p / 2)
          have heq : -(p / 2) = -p / 2 := by ring
          rw [heq] at h; exact h
        have hmul2 : (B ^ (-p / 2)).mat * (B ^ (p / 2)).mat = 1 := by
          have h := herm_rpow_neg_mul hB (p / 2)
          have heq : -(p / 2) = -p / 2 := by ring
          rw [heq] at h; exact h
        calc (B ^ (p / 2)).mat * ((B ^ (-p / 2)).mat * (X ^ (α - 1)).mat * (B ^ (-p / 2)).mat) *
              (B ^ (p / 2)).mat
          _ = ((B ^ (p / 2)).mat * (B ^ (-p / 2)).mat) * (X ^ (α - 1)).mat *
                ((B ^ (-p / 2)).mat * (B ^ (p / 2)).mat) := by simp only [Matrix.mul_assoc]
          _ = (X ^ (α - 1)).mat := by rw [hmul1, hmul2, Matrix.one_mul, Matrix.mul_one]
      rw [hHconj, herm_rpow_rpow hX (α - 1) (1 / p)]
      have hexp : (α - 1) * (1 / p) = α := by simp only [p]; field_simp [hα0.ne', hαm1.ne']
      rw [hexp]
    have hQ : sandwichedRenyiQ α A B = (X ^ α).trace := by simp only [sandwichedRenyiQ, X, hp_neg_half]
    rw [hAH, hBH, hQ]
    ring
  have hlinA : s * ⟪A₁, H⟫ + (1 - s) * ⟪A₂, H⟫ = ⟪A, H⟫ := by
    simp only [A, HermitianMat.inner_add_left, HermitianMat.inner_smul_left]
  have hconc := epstein_concavity hH_half hB1 hB2 hp0 hp1 hs0 hs1
  have hs1' : 0 ≤ 1 - s := sub_nonneg.mpr hs1
  nlinarith

theorem frank_lieb_concave_finset {ι : Type*} [Fintype ι]
    (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (h1 : ∑ i ∈ s, f i = 1)
    (As Bs : ι → HermitianMat d ℂ) (hA : ∀ i ∈ s, (As i).mat.PosDef) (hB : ∀ i ∈ s, (Bs i).mat.PosDef)
    {α : ℝ} (hα_lo : 1 / 2 ≤ α) (hα_hi : α < 1) :
    ∑ i ∈ s, f i * sandwichedRenyiQ α (As i) (Bs i) ≤
      sandwichedRenyiQ α (∑ i ∈ s, f i • As i) (∑ i ∈ s, f i • Bs i) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp at h1
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at h1
    simp only [Finset.sum_insert ha]
    have hfa0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hrest0 : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfa1 : f a ≤ 1 := by linarith
    by_cases hfa_eq1 : f a = 1
    · have hrest_eq0 : ∑ i ∈ s, f i = 0 := by linarith
      have hzero : ∀ i ∈ s, f i = 0 := fun i hi =>
        (Finset.sum_eq_zero_iff_of_nonneg fun j hj => hf j (Finset.mem_insert_of_mem hj)).mp
          hrest_eq0 i hi
      have hsA : ∑ i ∈ s, f i • As i = 0 := Finset.sum_eq_zero fun i hi => by rw [hzero i hi, zero_smul]
      have hsB : ∑ i ∈ s, f i • Bs i = 0 := Finset.sum_eq_zero fun i hi => by rw [hzero i hi, zero_smul]
      have hsQ : ∑ i ∈ s, f i * sandwichedRenyiQ α (As i) (Bs i) = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hzero i hi, zero_mul]
      rw [hfa_eq1, one_mul, one_smul, one_smul, hsA, hsB, hsQ, add_zero, add_zero, add_zero]
    · have hrest_pos : 0 < 1 - f a := sub_pos.mpr (lt_of_le_of_ne hfa1 hfa_eq1)
      have hrest_eq : ∑ i ∈ s, f i = 1 - f a := by linarith
      let g : ι → ℝ := fun i => f i / (1 - f a)
      have hg_nn : ∀ i ∈ s, 0 ≤ g i := fun i hi =>
        div_nonneg (hf i (Finset.mem_insert_of_mem hi)) hrest_pos.le
      have hg1 : ∑ i ∈ s, g i = 1 := by
        simp only [g, ← Finset.sum_div, hrest_eq, div_self hrest_pos.ne']
      let Atail := ∑ i ∈ s, g i • As i
      let Btail := ∑ i ∈ s, g i • Bs i
      have hpos_sum : ∀ (Ms : ι → HermitianMat d ℂ), (∀ i ∈ s, (Ms i).mat.PosDef) →
          (∑ i ∈ s, g i • Ms i).mat.PosDef := fun Ms hMs => by
        have hex : ∃ i ∈ s, 0 < g i := by
          by_contra hall
          push Not at hall
          have hz : ∑ i ∈ s, g i = 0 := Finset.sum_eq_zero fun i hi => le_antisymm (hall i hi) (hg_nn i hi)
          linarith
        obtain ⟨i₀, hi₀, hgi₀⟩ := hex
        rw [HermitianMat.mat_finset_sum, Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨by rw [← HermitianMat.mat_finset_sum]; exact (∑ i ∈ s, g i • Ms i).H, fun x hx => ?_⟩
        rw [Matrix.sum_mulVec, dotProduct_sum]
        have hpos_i0 : 0 < star x ⬝ᵥ ((g i₀ • Ms i₀).mat).mulVec x := by
          rw [HermitianMat.mat_smul]
          exact posDef_dot_pos (posDef_smul (hMs i₀ hi₀) hgi₀) hx
        have hnn_rest : 0 ≤ ∑ i ∈ s.erase i₀, star x ⬝ᵥ ((g i • Ms i).mat).mulVec x := by
          refine Finset.sum_nonneg fun i hi => ?_
          rw [HermitianMat.mat_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
          exact mul_nonneg (Complex.zero_le_real.mpr (hg_nn i (Finset.mem_of_mem_erase hi)))
            (posSemidef_dot_nonneg (hMs i (Finset.mem_of_mem_erase hi)).posSemidef x)
        rw [← Finset.add_sum_erase _ _ hi₀]
        exact add_pos_of_pos_of_nonneg hpos_i0 hnn_rest
      have hAtail : Atail.mat.PosDef := hpos_sum As (fun i hi => hA i (Finset.mem_insert_of_mem hi))
      have hBtail : Btail.mat.PosDef := hpos_sum Bs (fun i hi => hB i (Finset.mem_insert_of_mem hi))
      have hAcomb : f a • As a + ∑ i ∈ s, f i • As i = f a • As a + (1 - f a) • Atail := by
        congr 1
        simp only [Atail, Finset.smul_sum, smul_smul, g]
        refine Finset.sum_congr rfl fun i _ => by rw [mul_div_cancel₀ _ hrest_pos.ne']
      have hBcomb : f a • Bs a + ∑ i ∈ s, f i • Bs i = f a • Bs a + (1 - f a) • Btail := by
        congr 1
        simp only [Btail, Finset.smul_sum, smul_smul, g]
        refine Finset.sum_congr rfl fun i _ => by rw [mul_div_cancel₀ _ hrest_pos.ne']
      have hQcomb : ∑ i ∈ s, f i * sandwichedRenyiQ α (As i) (Bs i) =
          (1 - f a) * ∑ i ∈ s, g i * sandwichedRenyiQ α (As i) (Bs i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by
          simp only [g]; rw [← mul_assoc, mul_div_cancel₀ _ hrest_pos.ne']
      rw [hAcomb, hBcomb, hQcomb]
      have hstep := frank_lieb_concave (hA a (Finset.mem_insert_self a s)) hAtail
        (hB a (Finset.mem_insert_self a s)) hBtail hα_lo hα_hi hfa0 hfa1
      have hih := ih g hg_nn hg1 (fun i hi => hA i (Finset.mem_insert_of_mem hi))
        (fun i hi => hB i (Finset.mem_insert_of_mem hi))
      nlinarith

theorem frank_lieb_convex_finset {ι : Type*} [Fintype ι]
    (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (h1 : ∑ i ∈ s, f i = 1)
    (As Bs : ι → HermitianMat d ℂ) (hA : ∀ i ∈ s, (As i).mat.PosDef) (hB : ∀ i ∈ s, (Bs i).mat.PosDef)
    {α : ℝ} (hα1 : 1 < α) :
    sandwichedRenyiQ α (∑ i ∈ s, f i • As i) (∑ i ∈ s, f i • Bs i) ≤
      ∑ i ∈ s, f i * sandwichedRenyiQ α (As i) (Bs i) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp at h1
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at h1
    simp only [Finset.sum_insert ha]
    have hfa0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hrest0 : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfa1 : f a ≤ 1 := by linarith
    by_cases hfa_eq1 : f a = 1
    · have hrest_eq0 : ∑ i ∈ s, f i = 0 := by linarith
      have hzero : ∀ i ∈ s, f i = 0 := fun i hi =>
        (Finset.sum_eq_zero_iff_of_nonneg fun j hj => hf j (Finset.mem_insert_of_mem hj)).mp
          hrest_eq0 i hi
      have hsA : ∑ i ∈ s, f i • As i = 0 := Finset.sum_eq_zero fun i hi => by rw [hzero i hi, zero_smul]
      have hsB : ∑ i ∈ s, f i • Bs i = 0 := Finset.sum_eq_zero fun i hi => by rw [hzero i hi, zero_smul]
      have hsQ : ∑ i ∈ s, f i * sandwichedRenyiQ α (As i) (Bs i) = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hzero i hi, zero_mul]
      rw [hfa_eq1, one_mul, one_smul, one_smul, hsA, hsB, hsQ, add_zero, add_zero, add_zero]
    · have hrest_pos : 0 < 1 - f a := sub_pos.mpr (lt_of_le_of_ne hfa1 hfa_eq1)
      have hrest_eq : ∑ i ∈ s, f i = 1 - f a := by linarith
      let g : ι → ℝ := fun i => f i / (1 - f a)
      have hg_nn : ∀ i ∈ s, 0 ≤ g i := fun i hi =>
        div_nonneg (hf i (Finset.mem_insert_of_mem hi)) hrest_pos.le
      have hg1 : ∑ i ∈ s, g i = 1 := by
        simp only [g, ← Finset.sum_div, hrest_eq, div_self hrest_pos.ne']
      let Atail := ∑ i ∈ s, g i • As i
      let Btail := ∑ i ∈ s, g i • Bs i
      have hpos_sum : ∀ (Ms : ι → HermitianMat d ℂ), (∀ i ∈ s, (Ms i).mat.PosDef) →
          (∑ i ∈ s, g i • Ms i).mat.PosDef := fun Ms hMs => by
        have hex : ∃ i ∈ s, 0 < g i := by
          by_contra hall
          push Not at hall
          have hz : ∑ i ∈ s, g i = 0 := Finset.sum_eq_zero fun i hi => le_antisymm (hall i hi) (hg_nn i hi)
          linarith
        obtain ⟨i₀, hi₀, hgi₀⟩ := hex
        rw [HermitianMat.mat_finset_sum, Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨by rw [← HermitianMat.mat_finset_sum]; exact (∑ i ∈ s, g i • Ms i).H, fun x hx => ?_⟩
        rw [Matrix.sum_mulVec, dotProduct_sum]
        have hpos_i0 : 0 < star x ⬝ᵥ ((g i₀ • Ms i₀).mat).mulVec x := by
          rw [HermitianMat.mat_smul]
          exact posDef_dot_pos (posDef_smul (hMs i₀ hi₀) hgi₀) hx
        have hnn_rest : 0 ≤ ∑ i ∈ s.erase i₀, star x ⬝ᵥ ((g i • Ms i).mat).mulVec x := by
          refine Finset.sum_nonneg fun i hi => ?_
          rw [HermitianMat.mat_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
          exact mul_nonneg (Complex.zero_le_real.mpr (hg_nn i (Finset.mem_of_mem_erase hi)))
            (posSemidef_dot_nonneg (hMs i (Finset.mem_of_mem_erase hi)).posSemidef x)
        rw [← Finset.add_sum_erase _ _ hi₀]
        exact add_pos_of_pos_of_nonneg hpos_i0 hnn_rest
      have hAtail : Atail.mat.PosDef := hpos_sum As (fun i hi => hA i (Finset.mem_insert_of_mem hi))
      have hBtail : Btail.mat.PosDef := hpos_sum Bs (fun i hi => hB i (Finset.mem_insert_of_mem hi))
      have hAcomb : f a • As a + ∑ i ∈ s, f i • As i = f a • As a + (1 - f a) • Atail := by
        congr 1
        simp only [Atail, Finset.smul_sum, smul_smul, g]
        refine Finset.sum_congr rfl fun i _ => by rw [mul_div_cancel₀ _ hrest_pos.ne']
      have hBcomb : f a • Bs a + ∑ i ∈ s, f i • Bs i = f a • Bs a + (1 - f a) • Btail := by
        congr 1
        simp only [Btail, Finset.smul_sum, smul_smul, g]
        refine Finset.sum_congr rfl fun i _ => by rw [mul_div_cancel₀ _ hrest_pos.ne']
      have hQcomb : ∑ i ∈ s, f i * sandwichedRenyiQ α (As i) (Bs i) =
          (1 - f a) * ∑ i ∈ s, g i * sandwichedRenyiQ α (As i) (Bs i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by
          simp only [g]; rw [← mul_assoc, mul_div_cancel₀ _ hrest_pos.ne']
      rw [hAcomb, hBcomb, hQcomb]
      have hstep := frank_lieb_convex (hA a (Finset.mem_insert_self a s)) hAtail
        (hB a (Finset.mem_insert_self a s)) hBtail hα1 hfa0 hfa1
      have hih := ih g hg_nn hg1 (fun i hi => hA i (Finset.mem_insert_of_mem hi))
        (fun i hi => hB i (Finset.mem_insert_of_mem hi))
      nlinarith

end FrankLieb

section WeylTwirlAndIsometry

variable {d e dIn dOut : Type*}
  [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
  [Fintype dIn] [DecidableEq dIn] [Fintype dOut] [DecidableEq dOut]

private def weylRoot (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))

private theorem weylRoot_mul_star (n : ℕ) (k : ℕ) :
    weylRoot n ^ k * star (weylRoot n ^ k) = 1 := by
  have h1 : weylRoot n * star (weylRoot n) = 1 := by
    rw [weylRoot, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hnorm : ‖Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))‖ = 1 := by
      have heq : (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ)) = ((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [heq]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hnorm]; norm_num
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, star_mul]
    calc weylRoot n ^ k * weylRoot n * (star (weylRoot n) * star (weylRoot n ^ k))
      _ = (weylRoot n ^ k * star (weylRoot n ^ k)) * (weylRoot n * star (weylRoot n)) := by ring
      _ = 1 := by rw [ih, h1, mul_one]

private theorem weylRoot_sum_eq_zero {n : ℕ} (hn : 0 < n) {c : ℕ} (hc0 : 0 < c) (hcn : c < n) :
    ∑ b : Fin n, weylRoot n ^ (c * b.val) = 0 := by
  let z : ℂ := weylRoot n ^ c
  have hz_pow : ∀ b : Fin n, weylRoot n ^ (c * b.val) = z ^ b.val := fun b => by
    simp only [z, pow_mul]
  simp_rw [hz_pow]
  rw [Fin.sum_univ_eq_sum_range (fun b => z ^ b)]
  have hzn : z ^ n = 1 := by
    simp only [z, weylRoot, ← Complex.exp_nat_mul]
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have heq : (n : ℂ) * ((c : ℂ) * (2 * Real.pi * Complex.I / (n : ℂ))) =
        (c : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hn_ne]
    rw [heq, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hz_ne1 : z ≠ 1 := by
    intro hz1
    simp only [z, weylRoot, ← Complex.exp_nat_mul] at hz1
    rw [Complex.exp_eq_one_iff] at hz1
    obtain ⟨k, hk⟩ := hz1
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      apply mul_ne_zero
      · exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      · exact Complex.I_ne_zero
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hdiv : (c : ℂ) / (n : ℂ) = (k : ℂ) := by
      have h1 : ((c : ℂ) / (n : ℂ)) * (2 * Real.pi * Complex.I) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        calc ((c : ℂ) / (n : ℂ)) * (2 * Real.pi * Complex.I)
          _ = (c : ℂ) * (2 * Real.pi * Complex.I / (n : ℂ)) := by ring
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
      exact mul_right_cancel₀ h2piI h1
    have hmul : (c : ℂ) = (k : ℂ) * (n : ℂ) := by
      rw [div_eq_iff hn_ne] at hdiv; exact hdiv
    have hre := congrArg Complex.re hmul
    simp only [Complex.natCast_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      Complex.natCast_im, mul_zero, sub_zero] at hre
    have hint : (c : ℤ) = k * (n : ℤ) := by exact_mod_cast hre
    have hk_pos : 0 < k := by nlinarith
    have hk_ge1 : 1 ≤ k := hk_pos
    nlinarith
  rw [geom_sum_eq hz_ne1, hzn, sub_self, zero_div]

private def weylUnitary [Nonempty e] (a b : Fin (Fintype.card e)) : 𝐔[e] := by
  let n := Fintype.card e
  let eqv : e ≃ Fin n := Fintype.equivFin e
  refine ⟨Matrix.of fun i j => if eqv i = eqv j + a then weylRoot n ^ ((eqv j).val * b.val) else 0, ?_⟩
  rw [Matrix.mem_unitaryGroup_iff]
  ext i k
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.of_apply, Matrix.one_apply]
  have hj0 : eqv i = eqv (eqv.symm (eqv i - a)) + a := by
    rw [Equiv.apply_symm_apply, sub_add_cancel]
  rw [Finset.sum_eq_single (eqv.symm (eqv i - a))]
  · by_cases hik : i = k
    · subst hik
      rw [if_pos hj0, weylRoot_mul_star, if_pos rfl]
    · have hne : eqv k ≠ eqv (eqv.symm (eqv i - a)) + a := by
        rw [Equiv.apply_symm_apply, sub_add_cancel]
        exact fun h => hik (eqv.injective h.symm)
      rw [if_pos hj0, if_neg hne, star_zero, mul_zero, if_neg hik]
  · intro j _ hj
    have hne : eqv i ≠ eqv j + a := by
      intro h; apply hj; apply eqv.injective
      rw [Equiv.apply_symm_apply, h, add_sub_cancel_right]
    rw [if_neg hne, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem weylUnitary_apply [Nonempty e] (a b : Fin (Fintype.card e)) (i j : e) :
    (weylUnitary (e := e) a b).val i j =
      if Fintype.equivFin e i = Fintype.equivFin e j + a then
        weylRoot (Fintype.card e) ^ ((Fintype.equivFin e j).val * b.val)
      else 0 := rfl

private theorem weyl_twirl_matrix [Nonempty e] (M : Matrix (d × e) (d × e) ℂ) :
    let n := Fintype.card e
    ((n * n : ℝ)⁻¹ : ℂ) •
      ∑ p : Fin n × Fin n,
        ((1 : Matrix d d ℂ) ⊗ₖ (weylUnitary (e := e) p.1 p.2).val) * M *
          ((1 : Matrix d d ℂ) ⊗ₖ (weylUnitary (e := e) p.1 p.2).val)ᴴ =
      M.traceRight ⊗ₖ (((n : ℝ)⁻¹ : ℂ) • (1 : Matrix e e ℂ)) := by
  intro n
  have hn : 0 < n := Fintype.card_pos
  let eqv : e ≃ Fin n := Fintype.equivFin e
  ext ⟨i, x⟩ ⟨j, y⟩
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.kronecker_apply,
    Matrix.traceRight_apply, Matrix.one_apply, Fintype.sum_prod_type]
  have hterm : ∀ (a b : Fin n),
      (((1 : Matrix d d ℂ) ⊗ₖ (weylUnitary (e := e) a b).val) * M *
        ((1 : Matrix d d ℂ) ⊗ₖ (weylUnitary (e := e) a b).val)ᴴ) (i, x) (j, y) =
      M (i, eqv.symm (eqv x - a)) (j, eqv.symm (eqv y - a)) *
        (weylRoot n ^ ((eqv x - a).val * b.val) * star (weylRoot n ^ ((eqv y - a).val * b.val))) := by
    intro a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kronecker_apply,
      Matrix.one_apply, Fintype.sum_prod_type]
    have hinner : ∀ (u : d) (v : e),
        (∑ p : d, ∑ q : e,
          (if i = p then (1 : ℂ) else 0) * (weylUnitary (e := e) a b).val x q * M (p, q) (u, v)) =
        weylRoot n ^ ((eqv x - a).val * b.val) * M (i, eqv.symm (eqv x - a)) (u, v) := fun u v => by
      have hp : ∀ p : d,
          (∑ q : e, (if i = p then (1 : ℂ) else 0) * (weylUnitary (e := e) a b).val x q * M (p, q) (u, v)) =
          if p = i then ∑ q : e, (weylUnitary (e := e) a b).val x q * M (i, q) (u, v) else 0 := fun p => by
        by_cases hpi : p = i
        · subst hpi; simp
        · simp [hpi, Ne.symm hpi]
      simp_rw [hp]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hq : ∀ q : e,
          (weylUnitary (e := e) a b).val x q * M (i, q) (u, v) =
          if q = eqv.symm (eqv x - a) then
            weylRoot n ^ ((eqv x - a).val * b.val) * M (i, eqv.symm (eqv x - a)) (u, v)
          else 0 := fun q => by
        rw [weylUnitary_apply]
        change (if eqv x = eqv q + a then weylRoot n ^ ((eqv q).val * b.val) else 0) * M (i, q) (u, v) = _
        by_cases hqx : q = eqv.symm (eqv x - a)
        · subst hqx
          have hx : eqv x = eqv (eqv.symm (eqv x - a)) + a := by rw [Equiv.apply_symm_apply, sub_add_cancel]
          rw [if_pos hx, if_pos rfl, Equiv.apply_symm_apply]
        · have hne : eqv x ≠ eqv q + a := by
            intro h; apply hqx; apply eqv.injective
            rw [Equiv.apply_symm_apply, h, add_sub_cancel_right]
          rw [if_neg hne, if_neg hqx, zero_mul]
      simp_rw [hq]
      simp
    simp_rw [hinner]
    have hu : ∀ u : d,
        (∑ v : e, weylRoot n ^ ((eqv x - a).val * b.val) * M (i, eqv.symm (eqv x - a)) (u, v) *
          star ((if j = u then (1 : ℂ) else 0) * (weylUnitary (e := e) a b).val y v)) =
        if u = j then
          ∑ v : e, weylRoot n ^ ((eqv x - a).val * b.val) * M (i, eqv.symm (eqv x - a)) (j, v) *
            star ((weylUnitary (e := e) a b).val y v)
        else 0 := fun u => by
      by_cases huj : u = j
      · subst huj; simp
      · simp [huj, Ne.symm huj]
    simp_rw [hu]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hv : ∀ v : e,
        weylRoot n ^ ((eqv x - a).val * b.val) * M (i, eqv.symm (eqv x - a)) (j, v) *
          star ((weylUnitary (e := e) a b).val y v) =
        if v = eqv.symm (eqv y - a) then
          M (i, eqv.symm (eqv x - a)) (j, eqv.symm (eqv y - a)) *
            (weylRoot n ^ ((eqv x - a).val * b.val) * star (weylRoot n ^ ((eqv y - a).val * b.val)))
        else 0 := fun v => by
      rw [weylUnitary_apply]
      change _ * star (if eqv y = eqv v + a then weylRoot n ^ ((eqv v).val * b.val) else 0) = _
      by_cases hvy : v = eqv.symm (eqv y - a)
      · subst hvy
        have hy : eqv y = eqv (eqv.symm (eqv y - a)) + a := by rw [Equiv.apply_symm_apply, sub_add_cancel]
        rw [if_pos hy, if_pos rfl, Equiv.apply_symm_apply]
        ring
      · have hne : eqv y ≠ eqv v + a := by
          intro h; apply hvy; apply eqv.injective
          rw [Equiv.apply_symm_apply, h, add_sub_cancel_right]
        rw [if_neg hne, if_neg hvy, star_zero, mul_zero]
    simp_rw [hv]
    simp
  simp_rw [hterm]
  by_cases hxy : x = y
  · subst hxy
    simp only [ite_true, mul_one]
    have hphase : ∀ (a b : Fin n),
        weylRoot n ^ ((eqv x - a).val * b.val) * star (weylRoot n ^ ((eqv x - a).val * b.val)) = 1 :=
      fun a b => weylRoot_mul_star n _
    simp_rw [hphase, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    let g : Fin n ≃ e :=
      { toFun := fun a => eqv.symm (eqv x - a)
        invFun := fun k => eqv x - eqv k
        left_inv := fun a => by simp
        right_inv := fun k => by simp }
    have hsum_e : (∑ a : Fin n, M (i, eqv.symm (eqv x - a)) (j, eqv.symm (eqv x - a))) =
        ∑ k : e, M (i, k) (j, k) := g.sum_comp (fun k => M (i, k) (j, k))
    rw [hsum_e]
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    push_cast
    field_simp [hn_ne]
  · simp only [hxy, ite_false, mul_zero]
    have hsum0 : ∀ a : Fin n,
        ∑ b : Fin n,
          M (i, eqv.symm (eqv x - a)) (j, eqv.symm (eqv y - a)) *
            (weylRoot n ^ ((eqv x - a).val * b.val) * star (weylRoot n ^ ((eqv y - a).val * b.val))) = 0 := by
      intro a
      rw [← Finset.mul_sum]
      suffices hz : ∑ b : Fin n,
          weylRoot n ^ ((eqv x - a).val * b.val) * star (weylRoot n ^ ((eqv y - a).val * b.val)) = 0 by
        rw [hz, mul_zero]
      let p1 := (eqv x - a).val
      let p2 := (eqv y - a).val
      change ∑ b : Fin n, weylRoot n ^ (p1 * b.val) * star (weylRoot n ^ (p2 * b.val)) = 0
      have hne_p : p1 ≠ p2 := fun h => by
        have hfin : eqv x - a = eqv y - a := Fin.ext h
        exact hxy (eqv.injective (by simpa using congrArg (· + a) hfin))
      rcases lt_or_gt_of_ne hne_p with hlt | hgt
      · have hc0 : 0 < p2 - p1 := Nat.sub_pos_of_lt hlt
        have hcn : p2 - p1 < n := lt_of_le_of_lt (Nat.sub_le _ _) (eqv y - a).isLt
        have hterm' : ∀ b : Fin n,
            weylRoot n ^ (p1 * b.val) * star (weylRoot n ^ (p2 * b.val)) =
              star (weylRoot n ^ ((p2 - p1) * b.val)) := fun b => by
          have hadd : p1 * b.val + (p2 - p1) * b.val = p2 * b.val := by
            rw [← add_mul, Nat.add_sub_of_le hlt.le]
          rw [← hadd, pow_add, star_mul]
          calc weylRoot n ^ (p1 * b.val) * (star (weylRoot n ^ ((p2 - p1) * b.val)) * star (weylRoot n ^ (p1 * b.val)))
            _ = (weylRoot n ^ (p1 * b.val) * star (weylRoot n ^ (p1 * b.val))) *
                  star (weylRoot n ^ ((p2 - p1) * b.val)) := by ring
            _ = star (weylRoot n ^ ((p2 - p1) * b.val)) := by rw [weylRoot_mul_star, one_mul]
        simp_rw [hterm', ← star_sum]
        rw [weylRoot_sum_eq_zero hn hc0 hcn, star_zero]
      · have hc0 : 0 < p1 - p2 := Nat.sub_pos_of_lt hgt
        have hcn : p1 - p2 < n := lt_of_le_of_lt (Nat.sub_le _ _) (eqv x - a).isLt
        have hterm' : ∀ b : Fin n,
            weylRoot n ^ (p1 * b.val) * star (weylRoot n ^ (p2 * b.val)) =
              weylRoot n ^ ((p1 - p2) * b.val) := fun b => by
          have hadd : (p1 - p2) * b.val + p2 * b.val = p1 * b.val := by
            rw [← add_mul, Nat.sub_add_cancel hgt.le]
          rw [← hadd, pow_add, mul_assoc, weylRoot_mul_star, mul_one]
        simp_rw [hterm']
        exact weylRoot_sum_eq_zero hn hc0 hcn
    simp_rw [hsum0]
    simp

theorem sandwichedRenyiQ_conj_unitary (α : ℝ) (A B : HermitianMat d ℂ) (U : 𝐔[d]) :
    sandwichedRenyiQ α (A.conj U.val) (B.conj U.val) = sandwichedRenyiQ α A B := by
  unfold sandwichedRenyiQ
  rw [HermitianMat.rpow_def (B.conj U.val), HermitianMat.cfc_conj_unitary, ← HermitianMat.rpow_def]
  have hconj : (A.conj U.val).conj ((B ^ ((1 - α) / (2 * α))).conj U.val).mat =
      (A.conj (B ^ ((1 - α) / (2 * α))).mat).conj U.val := by
    apply HermitianMat.ext
    simp only [HermitianMat.conj_apply_mat, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, (B ^ ((1 - α) / (2 * α))).H.eq]
    calc U.val * (B ^ ((1 - α) / (2 * α))).mat * U.valᴴ * (U.val * A.mat * U.valᴴ) *
          (U.val * ((B ^ ((1 - α) / (2 * α))).mat * U.valᴴ))
      _ = U.val * (B ^ ((1 - α) / (2 * α))).mat * (U.valᴴ * U.val) * A.mat *
            (U.valᴴ * U.val) * (B ^ ((1 - α) / (2 * α))).mat * U.valᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U.val * ((B ^ ((1 - α) / (2 * α))).mat * A.mat * (B ^ ((1 - α) / (2 * α))).mat) * U.valᴴ := by
          rw [unitary_conj_mul U, Matrix.mul_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  rw [hconj, HermitianMat.rpow_def, HermitianMat.cfc_conj_unitary, ← HermitianMat.rpow_def]
  change (U.val * ((A.conj (B ^ ((1 - α) / (2 * α))).mat) ^ α).mat * U.valᴴ).trace.re = _
  rw [Matrix.trace_mul_cycle, unitary_conj_mul U, Matrix.one_mul]
  rfl

theorem sandwichedRenyiQ_kron_uniform [Nonempty e] {α : ℝ} (hα : 0 < α)
    (A B : HermitianMat d ℂ) (hA : A.mat.PosDef) (hB : B.mat.PosDef) :
    let n : ℝ := (Fintype.card e : ℝ)
    let Ie : HermitianMat e ℂ := n⁻¹ • 1
    sandwichedRenyiQ α (A ⊗ₖ Ie) (B ⊗ₖ Ie) = sandwichedRenyiQ α A B := by
  intro n Ie
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hpow_kron_pos : ∀ (X : HermitianMat d ℂ) (hX : 0 ≤ X) (r c : ℝ), 0 < c →
      (X ⊗ₖ (c • (1 : HermitianMat e ℂ))) ^ r = (X ^ r) ⊗ₖ ((c ^ r) • (1 : HermitianMat e ℂ)) := by
    intro X hX r c hc
    let UX := X.H.eigenvectorUnitary
    let W : 𝐔[d × e] := ⟨UX.val ⊗ₖ (1 : Matrix e e ℂ),
      Matrix.kronecker_mem_unitary UX.2 (one_mem _)⟩
    have hdiag : X ⊗ₖ (c • (1 : HermitianMat e ℂ)) =
        (HermitianMat.diagonal ℂ (fun p : d × e => X.H.eigenvalues p.1 * c)).conj W.val := by
      apply HermitianMat.ext
      rw [HermitianMat.kronecker_mat, HermitianMat.mat_smul, HermitianMat.mat_one,
        HermitianMat.conj_apply_mat, HermitianMat.diagonal_mat]
      have hsX : X.mat = UX.val * Matrix.diagonal (fun i => (X.H.eigenvalues i : ℂ)) * UX.valᴴ := by
        simpa [UX, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
          X.H.spectral_theorem
      have h1 : (1 : Matrix e e ℂ) = (1 : Matrix e e ℂ) * (1 : Matrix e e ℂ) * (1 : Matrix e e ℂ)ᴴ := by
        simp
      have hW : W.val = UX.val ⊗ₖ (1 : Matrix e e ℂ) := rfl
      rw [hW, Matrix.conjTranspose_kronecker, Matrix.kronecker_smul]
      conv_lhs => rw [hsX]; rw [h1]
      rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul, ← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2
      ext ⟨i, x⟩ ⟨j, y⟩
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.kronecker_apply, Matrix.diagonal_apply,
        Matrix.one_apply, Prod.mk.injEq, Complex.ofReal_mul]
      by_cases h1' : i = j <;> by_cases h2' : x = y <;> simp [h1', h2', mul_comm]
    rw [hdiag, HermitianMat.rpow_def, HermitianMat.cfc_conj_unitary, HermitianMat.cfc_diagonal]
    apply HermitianMat.ext
    rw [HermitianMat.conj_apply_mat, HermitianMat.diagonal_mat, HermitianMat.kronecker_mat,
      HermitianMat.mat_smul, HermitianMat.mat_one, HermitianMat.rpow_def, HermitianMat.cfc_mat_eq]
    have h1 : (1 : Matrix e e ℂ) = (1 : Matrix e e ℂ) * (1 : Matrix e e ℂ) * (1 : Matrix e e ℂ)ᴴ := by
      simp
    have hW : W.val = UX.val ⊗ₖ (1 : Matrix e e ℂ) := rfl
    rw [hW, Matrix.conjTranspose_kronecker, Matrix.kronecker_smul]
    conv_rhs => rw [h1]
    rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext ⟨i, x⟩ ⟨j, y⟩
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.kronecker_apply, Matrix.diagonal_apply,
      Matrix.one_apply, Prod.mk.injEq, Function.comp_apply]
    by_cases h1' : i = j <;> by_cases h2' : x = y
    · subst h1'; subst h2'
      simp only [true_and, ↓reduceIte, mul_one, ← Complex.ofReal_mul]
      congr 1
      rw [Real.mul_rpow ((HermitianMat.zero_le_iff.mp hX).eigenvalues_nonneg i) hc.le, mul_comm]
    · simp [h1', h2']
    · simp [h1', h2']
    · simp [h1', h2']
  unfold sandwichedRenyiQ
  have hBnn : 0 ≤ B := HermitianMat.zero_le_iff.mpr hB.posSemidef
  rw [hpow_kron_pos B hBnn ((1 - α) / (2 * α)) n⁻¹ (inv_pos.mpr hn)]
  have hconj : (A ⊗ₖ Ie).conj ((B ^ ((1 - α) / (2 * α))) ⊗ₖ ((n⁻¹ ^ ((1 - α) / (2 * α))) • (1 : HermitianMat e ℂ))).mat =
      (A.conj (B ^ ((1 - α) / (2 * α))).mat) ⊗ₖ ((n⁻¹ ^ (1 / α)) • (1 : HermitianMat e ℂ)) := by
    apply HermitianMat.ext
    simp only [Ie, HermitianMat.conj_apply_mat, HermitianMat.kronecker_mat, HermitianMat.mat_smul,
      HermitianMat.mat_one, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [Matrix.mul_smul, Matrix.mul_one, smul_smul]
    congr 2
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    have h1 : (n⁻¹) ^ ((1 - α) / (2 * α)) * n⁻¹ * (n⁻¹) ^ ((1 - α) / (2 * α)) = (n⁻¹) ^ (1 / α) := by
      have hpos : 0 < n⁻¹ := inv_pos.mpr hn
      calc (n⁻¹) ^ ((1 - α) / (2 * α)) * n⁻¹ * (n⁻¹) ^ ((1 - α) / (2 * α))
        _ = (n⁻¹) ^ ((1 - α) / (2 * α)) * (n⁻¹) ^ ((1 - α) / (2 * α)) * (n⁻¹) ^ (1 : ℝ) := by
            rw [Real.rpow_one]; ring
        _ = (n⁻¹) ^ ((1 - α) / (2 * α) + (1 - α) / (2 * α) + 1) := by
            rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]
        _ = (n⁻¹) ^ (1 / α) := by congr 1; field_simp [hα.ne']; ring
    simpa only [mul_assoc] using h1
  rw [hconj]
  have hXnn : 0 ≤ A.conj (B ^ ((1 - α) / (2 * α))).mat :=
    HermitianMat.zero_le_iff.mpr (posDef_conj_posDef hA (herm_rpow_posDef hB _)).posSemidef
  rw [hpow_kron_pos _ hXnn α (n⁻¹ ^ (1 / α)) (Real.rpow_pos_of_pos (inv_pos.mpr hn) _)]
  rw [← Real.rpow_mul (inv_pos.mpr hn).le, one_div_mul_cancel hα.ne', Real.rpow_one]
  change ((((A.conj (B ^ ((1 - α) / (2 * α))).mat) ^ α).mat ⊗ₖ
    (((n⁻¹ : ℝ) : ℂ) • (1 : Matrix e e ℂ))).trace).re = _
  rw [Matrix.trace_kronecker, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
    ← HermitianMat.trace_eq_trace_complex]
  simp only [n, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [inv_mul_cancel₀ hn.ne', mul_one]

theorem sandwichedRenyiQ_traceRight_posDef [Nonempty e]
    {A B : HermitianMat (d × e) ℂ} (hA : A.mat.PosDef) (hB : B.mat.PosDef) :
    (∀ {α : ℝ}, 1 / 2 ≤ α → α < 1 →
      sandwichedRenyiQ α A B ≤ sandwichedRenyiQ α A.traceRight B.traceRight) ∧
    (∀ {α : ℝ}, 1 < α →
      sandwichedRenyiQ α A.traceRight B.traceRight ≤ sandwichedRenyiQ α A B) := by
  let n := Fintype.card e
  have hn : 0 < n := Fintype.card_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have htrPos : ∀ {M : HermitianMat (d × e) ℂ}, M.mat.PosDef → M.traceRight.mat.PosDef := by
    intro M hM
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨M.traceRight.H, fun x hx => ?_⟩
    obtain ⟨e₀⟩ := ‹Nonempty e›
    have hsum : star x ⬝ᵥ M.traceRight.mat.mulVec x =
        ∑ k : e, star (fun p : d × e => if p.2 = k then x p.1 else 0) ⬝ᵥ
          M.mat.mulVec (fun p : d × e => if p.2 = k then x p.1 else 0) := by
      have hL : star x ⬝ᵥ M.traceRight.mat.mulVec x =
          ∑ k : e, ∑ i : d, ∑ j : d, star (x i) * M.mat (i, k) (j, k) * x j := by
        simp only [dotProduct, Matrix.mulVec, HermitianMat.traceRight_mat, Matrix.traceRight_apply,
          Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
        calc (∑ i : d, ∑ j : d, ∑ k : e, star (x i) * (M.mat (i, k) (j, k) * x j))
          _ = ∑ i : d, ∑ k : e, ∑ j : d, star (x i) * M.mat (i, k) (j, k) * x j := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_comm.trans ?_
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ k : e, ∑ i : d, ∑ j : d, star (x i) * M.mat (i, k) (j, k) * x j := Finset.sum_comm
      rw [hL]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single k (fun a _ hak => by simp [hak]) (fun h => absurd (Finset.mem_univ k) h)]
      simp only [ite_true, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single k (fun b _ hbk => by simp [hbk]) (fun h => absurd (Finset.mem_univ k) h)]
      simp only [ite_true]; ring
    rw [hsum]
    have hne : (fun p : d × e => if p.2 = e₀ then x p.1 else 0) ≠ 0 := by
      intro hz
      apply hx
      funext i
      have hi := congrFun hz (i, e₀)
      simpa using hi
    have hpos_e0 : 0 < star (fun p : d × e => if p.2 = e₀ then x p.1 else 0) ⬝ᵥ
        M.mat.mulVec (fun p : d × e => if p.2 = e₀ then x p.1 else 0) := posDef_dot_pos hM hne
    have hnn : 0 ≤ ∑ k ∈ Finset.univ.erase e₀,
        star (fun p : d × e => if p.2 = k then x p.1 else 0) ⬝ᵥ
          M.mat.mulVec (fun p : d × e => if p.2 = k then x p.1 else 0) :=
      Finset.sum_nonneg fun k _ => posSemidef_dot_nonneg hM.posSemidef _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
    exact add_pos_of_pos_of_nonneg hpos_e0 hnn
  let V : Fin n × Fin n → 𝐔[d × e] := fun p =>
    ⟨(1 : Matrix d d ℂ) ⊗ₖ (weylUnitary (e := e) p.1 p.2).val,
      Matrix.kronecker_mem_unitary (one_mem _) (weylUnitary (e := e) p.1 p.2).2⟩
  let w : Fin n × Fin n → ℝ := fun _ => ((n : ℝ) * (n : ℝ))⁻¹
  have hw_nn : ∀ p ∈ (Finset.univ : Finset (Fin n × Fin n)), 0 ≤ w p := fun _ _ =>
    inv_nonneg.mpr (mul_nonneg hn_pos.le hn_pos.le)
  have hw1 : ∑ p : Fin n × Fin n, w p = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
    exact mul_inv_cancel₀ (mul_ne_zero hn_pos.ne' hn_pos.ne')
  let Ie : HermitianMat e ℂ := (n : ℝ)⁻¹ • 1
  have htwirl : ∀ (M : HermitianMat (d × e) ℂ),
      ∑ p : Fin n × Fin n, w p • M.conj (V p).val = M.traceRight ⊗ₖ Ie := fun M => by
    apply HermitianMat.ext
    rw [HermitianMat.mat_finset_sum, HermitianMat.kronecker_mat, HermitianMat.traceRight_mat]
    have hsum : ∑ p : Fin n × Fin n, (w p • M.conj (V p).val).mat =
        (((n * n : ℝ)⁻¹ : ℂ) • ∑ p : Fin n × Fin n,
          ((1 : Matrix d d ℂ) ⊗ₖ (weylUnitary (e := e) p.1 p.2).val) * M.mat *
            ((1 : Matrix d d ℂ) ⊗ₖ (weylUnitary (e := e) p.1 p.2).val)ᴴ) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ => by
        rw [HermitianMat.mat_smul]
        simp only [w, V, HermitianMat.conj_apply_mat, Complex.ofReal_inv]
    rw [hsum, weyl_twirl_matrix M.mat]
    simp only [Ie, HermitianMat.mat_smul, HermitianMat.mat_one, Complex.ofReal_inv, n]
  constructor
  · intro α hα_lo hα_hi
    have hfl := frank_lieb_concave_finset Finset.univ w hw_nn hw1
      (fun p => A.conj (V p).val) (fun p => B.conj (V p).val)
      (fun p _ => posDef_conj_unitary hA (V p)) (fun p _ => posDef_conj_unitary hB (V p))
      hα_lo hα_hi
    rw [htwirl A, htwirl B, sandwichedRenyiQ_kron_uniform (by linarith) A.traceRight B.traceRight
      (htrPos hA) (htrPos hB)] at hfl
    have hconst : ∑ p : Fin n × Fin n, w p * sandwichedRenyiQ α (A.conj (V p).val) (B.conj (V p).val) =
        sandwichedRenyiQ α A B := by
      simp_rw [sandwichedRenyiQ_conj_unitary, ← Finset.sum_mul, hw1, one_mul]
    linarith
  · intro α hα1
    have hfl := frank_lieb_convex_finset Finset.univ w hw_nn hw1
      (fun p => A.conj (V p).val) (fun p => B.conj (V p).val)
      (fun p _ => posDef_conj_unitary hA (V p)) (fun p _ => posDef_conj_unitary hB (V p))
      hα1
    rw [htwirl A, htwirl B, sandwichedRenyiQ_kron_uniform (by linarith) A.traceRight B.traceRight
      (htrPos hA) (htrPos hB)] at hfl
    have hconst : ∑ p : Fin n × Fin n, w p * sandwichedRenyiQ α (A.conj (V p).val) (B.conj (V p).val) =
        sandwichedRenyiQ α A B := by
      simp_rw [sandwichedRenyiQ_conj_unitary, ← Finset.sum_mul, hw1, one_mul]
    linarith

theorem qRelativeEnt_traceRight_le [Nonempty e] (ρ σ : MState (d × e)) :
    qRelativeEnt ρ.traceRight σ.traceRight ≤ qRelativeEnt ρ σ := by
  let n := Fintype.card e
  have hn : 0 < n := Fintype.card_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let V : Fin n × Fin n → 𝐔[d × e] := fun p =>
    ⟨(1 : Matrix d d ℂ) ⊗ₖ (weylUnitary (e := e) p.1 p.2).val,
      Matrix.kronecker_mem_unitary (one_mem _) (weylUnitary (e := e) p.1 p.2).2⟩
  let w : ProbDistribution (Fin n × Fin n) := ProbDistribution.uniform
  have hmix : ∀ (τ : MState (d × e)),
      MState.mixFinset w (fun p => τ.U_conj (V p)) = τ.traceRight.prod MState.uniform := fun τ => by
    apply MState.ext
    simp only [MState.mixFinset, MState.prod, MState.uniform, MState.coe_ofClassical]
    apply HermitianMat.ext
    rw [HermitianMat.mat_finset_sum, HermitianMat.kronecker_mat, MState.traceRight_M,
      HermitianMat.traceRight_mat]
    have hdiag : (HermitianMat.diagonal ℂ (fun x : e => (ProbDistribution.uniform x : ℝ))).mat =
        ((n : ℝ)⁻¹ : ℂ) • (1 : Matrix e e ℂ) := by
      ext x y
      simp only [HermitianMat.diagonal_mat, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply, ProbDistribution.uniform_def]
      by_cases h : x = y <;> simp [h, n]
    rw [hdiag]
    have hsum : ∑ p : Fin n × Fin n, ((w p : ℝ) • (τ.U_conj (V p)).M).mat =
        (((n * n : ℝ)⁻¹ : ℂ) • ∑ p : Fin n × Fin n,
          ((1 : Matrix d d ℂ) ⊗ₖ (weylUnitary (e := e) p.1 p.2).val) * τ.m *
            ((1 : Matrix d d ℂ) ⊗ₖ (weylUnitary (e := e) p.1 p.2).val)ᴴ) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hwp : (w p : ℝ) = (n * n : ℝ)⁻¹ := by
        simp [w, ProbDistribution.uniform_def, n]
      rw [HermitianMat.mat_smul, hwp]
      simp only [MState.U_conj, V, HermitianMat.conj_apply_mat, MState.m, Complex.ofReal_inv]
    rw [hsum]
    exact weyl_twirl_matrix τ.m
  have hU_inv : ∀ (τ₁ τ₂ : MState (d × e)) (U : 𝐔[d × e]),
      qRelativeEnt (τ₁.U_conj U) (τ₂.U_conj U) = qRelativeEnt τ₁ τ₂ := fun τ₁ τ₂ U => by
    unfold qRelativeEnt
    have hker : (τ₂.U_conj U).M.ker ≤ (τ₁.U_conj U).M.ker ↔ τ₂.M.ker ≤ τ₁.M.ker := by
      have hmem : ∀ (M : HermitianMat (d × e) ℂ) (v : EuclideanSpace ℂ (d × e)),
          v ∈ (M.conj U.val).ker ↔ WithLp.toLp 2 (U.valᴴ.mulVec v.ofLp) ∈ M.ker := fun M v => by
        simp only [HermitianMat.ker, LinearMap.mem_ker]
        constructor
        · intro hv
          apply WithLp.ofLp_injective 2
          change M.mat.mulVec (U.valᴴ.mulVec v.ofLp) = 0
          have h1 : (U.val * M.mat * U.valᴴ).mulVec v.ofLp = 0 := congrArg WithLp.ofLp hv
          calc M.mat.mulVec (U.valᴴ.mulVec v.ofLp)
            _ = (U.valᴴ * U.val).mulVec (M.mat.mulVec (U.valᴴ.mulVec v.ofLp)) := by
                rw [unitary_conj_mul U, Matrix.one_mulVec]
            _ = U.valᴴ.mulVec ((U.val * M.mat * U.valᴴ).mulVec v.ofLp) := by
                rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
                congr 1; simp only [Matrix.mul_assoc]
            _ = 0 := by rw [h1, Matrix.mulVec_zero]
        · intro hv
          apply WithLp.ofLp_injective 2
          change (U.val * M.mat * U.valᴴ).mulVec v.ofLp = 0
          have h1 : M.mat.mulVec (U.valᴴ.mulVec v.ofLp) = 0 := congrArg WithLp.ofLp hv
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]
      constructor
      · intro h v hv
        have h1 : WithLp.toLp 2 (U.val.mulVec v.ofLp) ∈ (τ₂.U_conj U).M.ker := by
          change WithLp.toLp 2 (U.val.mulVec v.ofLp) ∈ (τ₂.M.conj U.val).ker
          rw [hmem]
          have heq : WithLp.toLp 2 (U.valᴴ.mulVec (U.val.mulVec v.ofLp)) = v := by
            apply WithLp.ofLp_injective 2
            change U.valᴴ.mulVec (U.val.mulVec v.ofLp) = v.ofLp
            rw [Matrix.mulVec_mulVec, unitary_conj_mul U, Matrix.one_mulVec]
          rw [heq]; exact hv
        have h2 := (hmem τ₁.M _).mp (h h1)
        have heq : WithLp.toLp 2 (U.valᴴ.mulVec (U.val.mulVec v.ofLp)) = v := by
          apply WithLp.ofLp_injective 2
          change U.valᴴ.mulVec (U.val.mulVec v.ofLp) = v.ofLp
          rw [Matrix.mulVec_mulVec, unitary_conj_mul U, Matrix.one_mulVec]
        rwa [heq] at h2
      · intro h v hv
        change v ∈ (τ₂.M.conj U.val).ker at hv
        change v ∈ (τ₁.M.conj U.val).ker
        rw [hmem] at hv ⊢
        exact h hv
    have hlog : ∀ (M : HermitianMat (d × e) ℂ), (M.conj U.val).log = M.log.conj U.val := fun M =>
      HermitianMat.cfc_conj_unitary M Real.log U
    have htr : ⟪(τ₁.U_conj U).M, (τ₁.U_conj U).M.log - (τ₂.U_conj U).M.log⟫ =
        ⟪τ₁.M, τ₁.M.log - τ₂.M.log⟫ := by
      change ⟪τ₁.M.conj U.val, (τ₁.M.conj U.val).log - (τ₂.M.conj U.val).log⟫ = _
      rw [hlog τ₁.M, hlog τ₂.M, HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]
      apply congrArg Complex.re
      simp only [HermitianMat.mat_sub, HermitianMat.conj_apply_mat]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      calc (U.val * τ₁.m * U.valᴴ * (U.val * (τ₁.M.log.mat - τ₂.M.log.mat) * U.valᴴ)).trace
        _ = (U.val * τ₁.m * (U.valᴴ * U.val) * (τ₁.M.log.mat - τ₂.M.log.mat) * U.valᴴ).trace := by
            congr 1; simp only [Matrix.mul_assoc]
        _ = (U.val * τ₁.m * (τ₁.M.log.mat - τ₂.M.log.mat) * U.valᴴ).trace := by
            rw [unitary_conj_mul U, Matrix.mul_one]
        _ = (U.valᴴ * U.val * τ₁.m * (τ₁.M.log.mat - τ₂.M.log.mat)).trace := by
            rw [Matrix.trace_mul_comm]; congr 1; simp only [Matrix.mul_assoc]
        _ = (τ₁.m * (τ₁.M.log.mat - τ₂.M.log.mat)).trace := by
            rw [unitary_conj_mul U, Matrix.one_mul]
    by_cases hk : τ₂.M.ker ≤ τ₁.M.ker
    · simp only [hk, hker.mpr hk, ↓reduceIte, htr]
    · simp only [hk, mt hker.mp hk, ↓reduceIte]
  have hprod_eq : ∀ (ρ₀ σ₀ : MState d),
      qRelativeEnt (ρ₀.prod (MState.uniform : MState e)) (σ₀.prod (MState.uniform : MState e)) =
        qRelativeEnt ρ₀ σ₀ := fun ρ₀ σ₀ => by
    let Ie : HermitianMat e ℂ := (n : ℝ)⁻¹ • 1
    have hIe : (MState.uniform : MState e).M = Ie := by
      apply HermitianMat.ext
      ext x y
      simp only [MState.uniform, MState.coe_ofClassical, HermitianMat.diagonal_mat,
        Matrix.diagonal_apply, Ie, HermitianMat.mat_smul, HermitianMat.mat_one,
        Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, ProbDistribution.uniform_def, n]
      by_cases h : x = y <;> simp [h]
    have hker : (σ₀.prod (MState.uniform : MState e)).M.ker ≤
        (ρ₀.prod (MState.uniform : MState e)).M.ker ↔ σ₀.M.ker ≤ ρ₀.M.ker := by
      have hmem : ∀ (M : HermitianMat d ℂ) (v : EuclideanSpace ℂ (d × e)),
          v ∈ (M ⊗ₖ Ie).ker ↔ ∀ k : e, WithLp.toLp 2 (fun i => v.ofLp (i, k)) ∈ M.ker := fun M v => by
        simp only [HermitianMat.ker, LinearMap.mem_ker]
        constructor
        · intro hv k
          apply WithLp.ofLp_injective 2
          funext i
          have hik : ((M ⊗ₖ Ie).mat.mulVec v.ofLp) (i, k) = 0 := congrFun (congrArg WithLp.ofLp hv) (i, k)
          simp only [HermitianMat.kronecker_mat, Ie, HermitianMat.mat_smul, HermitianMat.mat_one,
            Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
            Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Complex.ofReal_inv,
            Complex.ofReal_natCast] at hik
          have hsum : (∑ a : d, ∑ b : e, M.mat i a * (((n : ℂ)⁻¹) * (if k = b then 1 else 0)) * v.ofLp (a, b)) =
              ((n : ℂ)⁻¹) * (M.mat.mulVec (fun a => v.ofLp (a, k)) i) := by
            rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_eq_single k (fun b _ hbk => by simp [Ne.symm hbk]) (fun h => absurd (Finset.mem_univ k) h)]
            simp only [ite_true, mul_one]; ring
          rw [hsum] at hik
          exact (mul_eq_zero.mp hik).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne'))
        · intro hv
          apply WithLp.ofLp_injective 2
          funext ⟨i, k⟩
          change ((M ⊗ₖ Ie).mat.mulVec v.ofLp) (i, k) = 0
          simp only [HermitianMat.kronecker_mat, Ie, HermitianMat.mat_smul, HermitianMat.mat_one,
            Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
            Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Complex.ofReal_inv,
            Complex.ofReal_natCast]
          have hsum : (∑ a : d, ∑ b : e, M.mat i a * (((n : ℂ)⁻¹) * (if k = b then 1 else 0)) * v.ofLp (a, b)) =
              ((n : ℂ)⁻¹) * (M.mat.mulVec (fun a => v.ofLp (a, k)) i) := by
            rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_eq_single k (fun b _ hbk => by simp [Ne.symm hbk]) (fun h => absurd (Finset.mem_univ k) h)]
            simp only [ite_true, mul_one]; ring
          have hvi : (M.mat.mulVec fun a => v.ofLp (a, k)) i = 0 :=
            congrFun (congrArg WithLp.ofLp (hv k)) i
          rw [hsum, hvi, mul_zero]
      change (σ₀.M ⊗ₖ (MState.uniform : MState e).M).ker ≤
        (ρ₀.M ⊗ₖ (MState.uniform : MState e).M).ker ↔ _
      rw [hIe]
      constructor
      · intro h v hv
        obtain ⟨e₀⟩ := ‹Nonempty e›
        let wv : EuclideanSpace ℂ (d × e) := WithLp.toLp 2 (fun p : d × e => if p.2 = e₀ then v.ofLp p.1 else 0)
        have hwv : wv ∈ (σ₀.M ⊗ₖ Ie).ker := by
          rw [hmem]
          intro k
          by_cases hke : k = e₀
          · subst hke; simpa [wv] using hv
          · simp only [wv, hke, ↓reduceIte, HermitianMat.ker, LinearMap.mem_ker]
            change σ₀.M.toLin 0 = 0
            exact map_zero _
        have h1 := (hmem ρ₀.M wv).mp (h hwv) e₀
        simpa [wv] using h1
      · intro h v hv
        rw [hmem] at hv ⊢
        exact fun k => h (hv k)
    have hlog_kron : ∀ (M : HermitianMat d ℂ) (_hM : 0 ≤ M),
        (M ⊗ₖ Ie).log = (M.log ⊗ₖ (1 : HermitianMat e ℂ)) +
          ((M.cfc (fun x => if x = 0 then 0 else Real.log (n : ℝ)⁻¹)) ⊗ₖ (1 : HermitianMat e ℂ)) := by
      intro M _hM
      let UM := M.H.eigenvectorUnitary
      let W : 𝐔[d × e] := ⟨UM.val ⊗ₖ (1 : Matrix e e ℂ),
        Matrix.kronecker_mem_unitary UM.2 (one_mem _)⟩
      have hdiag : M ⊗ₖ Ie =
          (HermitianMat.diagonal ℂ (fun p : d × e => M.H.eigenvalues p.1 * (n : ℝ)⁻¹)).conj W.val := by
        apply HermitianMat.ext
        rw [HermitianMat.kronecker_mat, HermitianMat.conj_apply_mat, HermitianMat.diagonal_mat]
        simp only [Ie, HermitianMat.mat_smul, HermitianMat.mat_one]
        have hsM : M.mat = UM.val * Matrix.diagonal (fun i => (M.H.eigenvalues i : ℂ)) * UM.valᴴ := by
          simpa [UM, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
            M.H.spectral_theorem
        have h1 : (1 : Matrix e e ℂ) = (1 : Matrix e e ℂ) * (1 : Matrix e e ℂ) * (1 : Matrix e e ℂ)ᴴ := by simp
        have hW : W.val = UM.val ⊗ₖ (1 : Matrix e e ℂ) := rfl
        rw [hW, Matrix.conjTranspose_kronecker, Matrix.kronecker_smul]
        conv_lhs => rw [hsM]; rw [h1]
        rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul, ← Matrix.smul_mul, ← Matrix.mul_smul]
        congr 2
        ext ⟨i, x⟩ ⟨j, y⟩
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.kronecker_apply, Matrix.diagonal_apply,
          Matrix.one_apply, Prod.mk.injEq, Complex.ofReal_mul]
        by_cases h1' : i = j <;> by_cases h2' : x = y <;> simp [h1', h2', mul_comm]
      rw [hdiag, HermitianMat.log, HermitianMat.cfc_conj_unitary, HermitianMat.cfc_diagonal]
      apply HermitianMat.ext
      rw [HermitianMat.conj_apply_mat, HermitianMat.diagonal_mat, HermitianMat.mat_add,
        HermitianMat.kronecker_mat, HermitianMat.kronecker_mat, HermitianMat.log,
        HermitianMat.cfc_mat_eq, HermitianMat.cfc_mat_eq, HermitianMat.mat_one]
      have hW : W.val = UM.val ⊗ₖ (1 : Matrix e e ℂ) := rfl
      rw [hW, Matrix.conjTranspose_kronecker, ← Matrix.add_kronecker, ← Matrix.add_mul, ← Matrix.mul_add]
      have h1 : (1 : Matrix e e ℂ) = (1 : Matrix e e ℂ) * (1 : Matrix e e ℂ) * (1 : Matrix e e ℂ)ᴴ := by simp
      conv_rhs => rw [h1]
      rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
      congr 2
      ext ⟨i, x⟩ ⟨j, y⟩
      simp only [Matrix.kronecker_apply, Matrix.diagonal_apply, Matrix.add_apply, Matrix.one_apply,
        Prod.mk.injEq, Function.comp_apply]
      by_cases h1' : i = j <;> by_cases h2' : x = y
      · subst h1'; subst h2'
        simp only [true_and, ↓reduceIte, mul_one, ← Complex.ofReal_add]
        congr 1
        by_cases h0 : M.H.eigenvalues i = 0
        · simp [h0]
        · simp only [h0, ↓reduceIte]
          exact Real.log_mul h0 (inv_ne_zero hn_pos.ne')
      · simp [h1', h2']
      · simp [h1', h2']
      · simp [h1', h2']
    have hinner_eq : σ₀.M.ker ≤ ρ₀.M.ker →
        ⟪(ρ₀.prod (MState.uniform : MState e)).M,
          (ρ₀.prod (MState.uniform : MState e)).M.log - (σ₀.prod (MState.uniform : MState e)).M.log⟫ =
        ⟪ρ₀.M, ρ₀.M.log - σ₀.M.log⟫ := fun hk => by
      change ⟪ρ₀.M ⊗ₖ (MState.uniform : MState e).M,
        (ρ₀.M ⊗ₖ (MState.uniform : MState e).M).log - (σ₀.M ⊗ₖ (MState.uniform : MState e).M).log⟫ = _
      rw [hIe, hlog_kron ρ₀.M ρ₀.nonneg, hlog_kron σ₀.M σ₀.nonneg]
      have htr_id : ∀ (X : HermitianMat d ℂ),
          ⟪ρ₀.M ⊗ₖ Ie, X ⊗ₖ (1 : HermitianMat e ℂ)⟫ = ⟪ρ₀.M, X⟫ := fun X => by
        rw [HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]
        simp only [Ie, HermitianMat.kronecker_mat, HermitianMat.mat_smul, HermitianMat.mat_one,
          ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.trace_kronecker, Matrix.trace_smul,
          Matrix.trace_one, smul_eq_mul]
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, inv_mul_cancel₀ hn_pos.ne',
          Complex.ofReal_one, mul_one]
      rw [HermitianMat.inner_sub_left, HermitianMat.inner_add_right, HermitianMat.inner_add_right,
        htr_id, htr_id, htr_id, htr_id]
      have hcancel : ⟪ρ₀.M, ρ₀.M.cfc (fun x => if x = 0 then 0 else Real.log (n : ℝ)⁻¹)⟫ =
          ⟪ρ₀.M, σ₀.M.cfc (fun x => if x = 0 then 0 else Real.log (n : ℝ)⁻¹)⟫ := by
        have hL : ⟪ρ₀.M, ρ₀.M.cfc (fun x => if x = 0 then 0 else Real.log (n : ℝ)⁻¹)⟫ = Real.log (n : ℝ)⁻¹ := by
          rw [HermitianMat.inner_eq_re_trace, HermitianMat.trace_mul_cfc]
          have ht : ∀ i : d, ρ₀.M.H.eigenvalues i * (if ρ₀.M.H.eigenvalues i = 0 then 0 else Real.log (n : ℝ)⁻¹) =
              ρ₀.M.H.eigenvalues i * Real.log (n : ℝ)⁻¹ := fun i => by
            by_cases h0 : ρ₀.M.H.eigenvalues i = 0 <;> simp [h0]
          simp_rw [ht, ← Finset.sum_mul, HermitianMat.sum_eigenvalues_eq_trace, ρ₀.tr, one_mul]
        have hR : ⟪ρ₀.M, σ₀.M.cfc (fun x => if x = 0 then 0 else Real.log (n : ℝ)⁻¹)⟫ = Real.log (n : ℝ)⁻¹ := by
          rw [inner_cfc_eq_sum]
          let WU : 𝐔[d] := star ρ₀.M.H.eigenvectorUnitary * σ₀.M.H.eigenvectorUnitary
          have hWU : WU.val = ρ₀.M.H.eigenvectorUnitary.valᴴ * σ₀.M.H.eigenvectorUnitary.val := rfl
          have hpt : ∀ i j : d,
              ‖WU.val i j‖ ^ 2 * (ρ₀.M.H.eigenvalues i * (if σ₀.M.H.eigenvalues j = 0 then 0 else Real.log (n : ℝ)⁻¹)) =
              ‖WU.val i j‖ ^ 2 * (ρ₀.M.H.eigenvalues i * Real.log (n : ℝ)⁻¹) := fun i j => by
            by_cases hai : ρ₀.M.H.eigenvalues i = 0
            · simp [hai]
            · by_cases hbj : σ₀.M.H.eigenvalues j = 0
              · have hW0 : WU.val i j = 0 := hWU ▸ overlap_eq_zero_of_ker_le hk hai hbj
                simp [hW0]
              · simp [hbj]
          change ∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 *
            (ρ₀.M.H.eigenvalues i * (if σ₀.M.H.eigenvalues j = 0 then 0 else Real.log (n : ℝ)⁻¹)) = Real.log (n : ℝ)⁻¹
          simp_rw [hpt, ← Finset.sum_mul, unitary_row_sq WU, one_mul, ← Finset.sum_mul,
            HermitianMat.sum_eigenvalues_eq_trace, ρ₀.tr, one_mul]
        rw [hL, hR]
      rw [HermitianMat.inner_sub_left]
      linarith
    unfold qRelativeEnt
    by_cases hk : σ₀.M.ker ≤ ρ₀.M.ker
    · simp only [hk, hker.mpr hk, ↓reduceIte, hinner_eq hk]
    · simp only [hk, mt hker.mp hk, ↓reduceIte]
  have hconv := qRelativeEnt_joint_convexity_finset w (fun p => ρ.U_conj (V p)) (fun p => σ.U_conj (V p))
  rw [hmix ρ, hmix σ, hprod_eq] at hconv
  have hsum : ∑ p : Fin n × Fin n, ENNReal.ofReal (w p : ℝ) * qRelativeEnt (ρ.U_conj (V p)) (σ.U_conj (V p)) =
      qRelativeEnt ρ σ := by
    simp_rw [hU_inv, ← Finset.sum_mul]
    have hw_enn : ∑ p : Fin n × Fin n, ENNReal.ofReal (w p : ℝ) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => (w p).2.1)]
      change ENNReal.ofReal (∑ p : Fin n × Fin n, (w.prob p : ℝ)) = 1
      rw [w.normalized', ENNReal.ofReal_one]
    rw [hw_enn, one_mul]
  exact hconv.trans_eq hsum

theorem cfc_mulVec_of_eigenvector (A : HermitianMat d ℂ) (f : ℝ → ℝ)
    {u : d → ℂ} {μ : ℝ} (hu : A.mat.mulVec u = (μ : ℂ) • u) :
    (A.cfc f).mat.mulVec u = (f μ : ℂ) • u := by
  let v : EuclideanSpace ℂ d := WithLp.toLp 2 u
  have hv_repr := A.H.eigenvectorBasis.sum_repr v
  have hcoeff : ∀ i : d, A.H.eigenvalues i ≠ μ → A.H.eigenvectorBasis.repr v i = 0 := fun i hne => by
    have h1 : inner ℂ (A.H.eigenvectorBasis i) (A.toLin v) =
        (μ : ℂ) * inner ℂ (A.H.eigenvectorBasis i) v := by
      have hAv : A.toLin v = (μ : ℂ) • v := by
        apply WithLp.ofLp_injective 2
        exact hu
      rw [hAv, inner_smul_right]
    have h2 : inner ℂ (A.H.eigenvectorBasis i) (A.toLin v) =
        (A.H.eigenvalues i : ℂ) * inner ℂ (A.H.eigenvectorBasis i) v := by
      have hsym : inner ℂ (A.H.eigenvectorBasis i) (A.toLin v) =
          inner ℂ (A.toLin (A.H.eigenvectorBasis i)) v := by
        simp only [HermitianMat.toLin, EuclideanSpace.inner_eq_star_dotProduct]
        change (A.mat.mulVec v.ofLp) ⬝ᵥ star (A.H.eigenvectorBasis i).ofLp =
          v.ofLp ⬝ᵥ star (A.mat.mulVec (A.H.eigenvectorBasis i).ofLp)
        rw [dotProduct_comm _ (star (A.H.eigenvectorBasis i).ofLp), dotProduct_comm v.ofLp,
          Matrix.star_mulVec, A.H.eq, Matrix.dotProduct_mulVec]
      rw [hsym]
      have heig : A.toLin (A.H.eigenvectorBasis i) = (A.H.eigenvalues i : ℂ) • A.H.eigenvectorBasis i := by
        apply WithLp.ofLp_injective 2
        exact A.H.mulVec_eigenvectorBasis i
      rw [heig, inner_smul_left, Complex.conj_ofReal]
    have hsub : ((A.H.eigenvalues i : ℂ) - (μ : ℂ)) * inner ℂ (A.H.eigenvectorBasis i) v = 0 := by
      linear_combination h1 - h2
    have hdiff : ((A.H.eigenvalues i : ℂ) - (μ : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne)
    rw [OrthonormalBasis.repr_apply_apply]
    exact (mul_eq_zero.mp hsub).resolve_left hdiff
  have hcfc_lin : (A.cfc f).toLin v = (f μ : ℂ) • v := by
    conv_lhs => rw [← hv_repr]
    conv_rhs => rw [← hv_repr]
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    by_cases heq : A.H.eigenvalues i = μ
    · have heig : (A.cfc f).toLin (A.H.eigenvectorBasis i) =
          (f (A.H.eigenvalues i) : ℂ) • A.H.eigenvectorBasis i := by
        apply WithLp.ofLp_injective 2
        change (A.cfc f).mat.mulVec (A.H.eigenvectorBasis i).ofLp = _
        rw [HermitianMat.cfc_mat_eq]
        have hcol : A.H.eigenvectorUnitary.valᴴ.mulVec (A.H.eigenvectorBasis i).ofLp =
            Pi.single i (1 : ℂ) := by
          funext j
          simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
            Matrix.IsHermitian.eigenvectorUnitary_apply, Pi.single_apply]
          have horth : ∑ k : d, star ((A.H.eigenvectorBasis j).ofLp k) * (A.H.eigenvectorBasis i).ofLp k =
              inner ℂ (A.H.eigenvectorBasis j) (A.H.eigenvectorBasis i) := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
            refine Finset.sum_congr rfl fun k _ => mul_comm _ _
          rw [horth]
          by_cases hji : j = i
          · subst hji; simp [A.H.eigenvectorBasis.orthonormal.1]
          · simp [hji, A.H.eigenvectorBasis.orthonormal.2 hji]
        have hdiag_single : (Matrix.diagonal (fun j : d => (f (A.H.eigenvalues j) : ℂ))).mulVec
            (Pi.single i (1 : ℂ)) = (f (A.H.eigenvalues i) : ℂ) • Pi.single i (1 : ℂ) := by
          funext j
          rw [Matrix.mulVec_diagonal]
          by_cases hji : j = i
          · subst hji; simp
          · simp [Pi.single_apply, hji]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hcol,
          hdiag_single, Matrix.mulVec_smul]
        change (f (A.H.eigenvalues i) : ℂ) • (A.H.eigenvectorUnitary.val.mulVec (Pi.single i (1 : ℂ))) =
          (f (A.H.eigenvalues i) : ℂ) • (A.H.eigenvectorBasis i).ofLp
        apply congrArg ((f (A.H.eigenvalues i) : ℂ) • ·)
        funext k
        simp only [Matrix.mulVec, dotProduct, Matrix.IsHermitian.eigenvectorUnitary_apply,
          Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [heig, heq, smul_comm]
    · rw [hcoeff i heq, zero_smul, zero_smul, smul_zero]
  exact congrArg WithLp.ofLp hcfc_lin

theorem cfc_isometry (A : HermitianMat dIn ℂ) (V : Matrix dOut dIn ℂ) (hV : Vᴴ * V = 1)
    {f : ℝ → ℝ} (hf0 : f 0 = 0) :
    (A.conj V).cfc f = (A.cfc f).conj V := by
  have hlin : ((A.conj V).cfc f).toLin = ((A.cfc f).conj V).toLin := by
    apply (A.conj V).H.eigenvectorBasis.toBasis.ext
    intro j
    let w := (A.conj V).H.eigenvectorBasis j
    let μ := (A.conj V).H.eigenvalues j
    have hw : (A.conj V).mat.mulVec w.ofLp = (μ : ℂ) • w.ofLp := (A.conj V).H.mulVec_eigenvectorBasis j
    have hL : ((A.conj V).cfc f).toLin w = (f μ : ℂ) • w := by
      apply WithLp.ofLp_injective 2
      exact cfc_mulVec_of_eigenvector (A.conj V) f hw
    have hAu : A.mat.mulVec (Vᴴ.mulVec w.ofLp) = (μ : ℂ) • (Vᴴ.mulVec w.ofLp) := by
      calc A.mat.mulVec (Vᴴ.mulVec w.ofLp)
        _ = (Vᴴ * V).mulVec (A.mat.mulVec (Vᴴ.mulVec w.ofLp)) := by rw [hV, Matrix.one_mulVec]
        _ = Vᴴ.mulVec ((V * A.mat * Vᴴ).mulVec w.ofLp) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
            congr 1; simp only [Matrix.mul_assoc]
        _ = Vᴴ.mulVec ((μ : ℂ) • w.ofLp) := by rw [← HermitianMat.conj_apply_mat, hw]
        _ = (μ : ℂ) • (Vᴴ.mulVec w.ofLp) := Matrix.mulVec_smul _ _ _
    have hR : ((A.cfc f).conj V).toLin w = (f μ : ℂ) • w := by
      apply WithLp.ofLp_injective 2
      change (V * (A.cfc f).mat * Vᴴ).mulVec w.ofLp = (f μ : ℂ) • w.ofLp
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        cfc_mulVec_of_eigenvector A f hAu, Matrix.mulVec_smul]
      by_cases hμ0 : μ = 0
      · rw [hμ0, hf0, Complex.ofReal_zero, zero_smul, zero_smul]
      · have hVVw : V.mulVec (Vᴴ.mulVec w.ofLp) = w.ofLp := by
          have h1 : w.ofLp = ((μ : ℂ)⁻¹) • (V * A.mat * Vᴴ).mulVec w.ofLp := by
            rw [← HermitianMat.conj_apply_mat, hw, smul_smul,
              inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hμ0), one_smul]
          conv_lhs => rw [h1]
          rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
            Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul,
            ← Matrix.mul_assoc, ← HermitianMat.conj_apply_mat, hw, smul_smul,
            inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hμ0), one_smul]
        rw [hVVw]
    change ((A.conj V).cfc f).toLin w = ((A.cfc f).conj V).toLin w
    rw [hL, hR]
  apply HermitianMat.ext
  ext i j
  have h := congrFun (congrArg WithLp.ofLp (congrFun (congrArg DFunLike.coe hlin)
    (WithLp.toLp 2 (Pi.single j (1 : ℂ))))) i
  change (((A.conj V).cfc f).mat.mulVec (Pi.single j (1 : ℂ))) i =
    (((A.cfc f).conj V).mat.mulVec (Pi.single j (1 : ℂ))) i at h
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using h

def MState.conj_isometry (ρ : MState dIn) (V : Matrix dOut dIn ℂ) (hV : Vᴴ * V = 1) : MState dOut where
  M := ρ.M.conj V
  nonneg := HermitianMat.conj_nonneg V ρ.nonneg
  tr := by
    change (V * ρ.m * Vᴴ).trace.re = 1
    rw [Matrix.trace_mul_cycle, hV, Matrix.one_mul]
    exact ρ.tr

theorem ker_conj_isometry_iff (A B : HermitianMat dIn ℂ) (V : Matrix dOut dIn ℂ) (hV : Vᴴ * V = 1) :
    (B.conj V).ker ≤ (A.conj V).ker ↔ B.ker ≤ A.ker := by
  have hmem : ∀ (M : HermitianMat dIn ℂ) (v : EuclideanSpace ℂ dOut),
      v ∈ (M.conj V).ker ↔ WithLp.toLp 2 (Vᴴ.mulVec v.ofLp) ∈ M.ker := fun M v => by
    simp only [HermitianMat.ker, LinearMap.mem_ker]
    constructor
    · intro hv
      apply WithLp.ofLp_injective 2
      change M.mat.mulVec (Vᴴ.mulVec v.ofLp) = 0
      have h1 : (V * M.mat * Vᴴ).mulVec v.ofLp = 0 := congrArg WithLp.ofLp hv
      calc M.mat.mulVec (Vᴴ.mulVec v.ofLp)
        _ = (Vᴴ * V).mulVec (M.mat.mulVec (Vᴴ.mulVec v.ofLp)) := by rw [hV, Matrix.one_mulVec]
        _ = Vᴴ.mulVec ((V * M.mat * Vᴴ).mulVec v.ofLp) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
            congr 1; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h1, Matrix.mulVec_zero]
    · intro hv
      apply WithLp.ofLp_injective 2
      change (V * M.mat * Vᴴ).mulVec v.ofLp = 0
      have h1 : M.mat.mulVec (Vᴴ.mulVec v.ofLp) = 0 := congrArg WithLp.ofLp hv
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]
  constructor
  · intro h v hv
    have h1 : WithLp.toLp 2 (V.mulVec v.ofLp) ∈ (B.conj V).ker := by
      rw [hmem]
      have heq : WithLp.toLp 2 (Vᴴ.mulVec (V.mulVec v.ofLp)) = v := by
        apply WithLp.ofLp_injective 2
        change Vᴴ.mulVec (V.mulVec v.ofLp) = v.ofLp
        rw [Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
      rw [heq]; exact hv
    have h2 := (hmem A _).mp (h h1)
    have heq : WithLp.toLp 2 (Vᴴ.mulVec (V.mulVec v.ofLp)) = v := by
      apply WithLp.ofLp_injective 2
      change Vᴴ.mulVec (V.mulVec v.ofLp) = v.ofLp
      rw [Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
    rwa [heq] at h2
  · intro h v hv
    rw [hmem] at hv ⊢
    exact h hv

theorem qRelativeEnt_isometry (ρ σ : MState dIn) (V : Matrix dOut dIn ℂ) (hV : Vᴴ * V = 1) :
    qRelativeEnt (ρ.conj_isometry V hV) (σ.conj_isometry V hV) = qRelativeEnt ρ σ := by
  unfold qRelativeEnt
  have hker := ker_conj_isometry_iff ρ.M σ.M V hV
  have htr : ⟪(ρ.conj_isometry V hV).M, (ρ.conj_isometry V hV).M.log - (σ.conj_isometry V hV).M.log⟫ =
      ⟪ρ.M, ρ.M.log - σ.M.log⟫ := by
    change ⟪ρ.M.conj V, (ρ.M.conj V).log - (σ.M.conj V).log⟫ = _
    rw [HermitianMat.log, HermitianMat.log, cfc_isometry ρ.M V hV Real.log_zero,
      cfc_isometry σ.M V hV Real.log_zero, ← HermitianMat.log, ← HermitianMat.log,
      HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]
    apply congrArg Complex.re
    simp only [HermitianMat.mat_sub, HermitianMat.conj_apply_mat]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    calc (V * ρ.m * Vᴴ * (V * (ρ.M.log.mat - σ.M.log.mat) * Vᴴ)).trace
      _ = (V * ρ.m * (Vᴴ * V) * (ρ.M.log.mat - σ.M.log.mat) * Vᴴ).trace := by
          congr 1; simp only [Matrix.mul_assoc]
      _ = (V * ρ.m * (ρ.M.log.mat - σ.M.log.mat) * Vᴴ).trace := by rw [hV, Matrix.mul_one]
      _ = (Vᴴ * V * ρ.m * (ρ.M.log.mat - σ.M.log.mat)).trace := by
          rw [Matrix.trace_mul_comm]; congr 1; simp only [Matrix.mul_assoc]
      _ = (ρ.m * (ρ.M.log.mat - σ.M.log.mat)).trace := by rw [hV, Matrix.one_mul]
  classical
  change (if (σ.M.conj V).ker ≤ (ρ.M.conj V).ker then
      ENNReal.ofReal ⟪(ρ.conj_isometry V hV).M, (ρ.conj_isometry V hV).M.log - (σ.conj_isometry V hV).M.log⟫
    else ⊤) = if σ.M.ker ≤ ρ.M.ker then ENNReal.ofReal ⟪ρ.M, ρ.M.log - σ.M.log⟫ else ⊤
  by_cases hk : σ.M.ker ≤ ρ.M.ker
  · simp only [hk, hker.mpr hk, ↓reduceIte, htr]
  · simp only [hk, mt hker.mp hk, ↓reduceIte]

theorem sandwichedRenyiQ_isometry {α : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1)
    (A B : HermitianMat dIn ℂ) (V : Matrix dOut dIn ℂ) (hV : Vᴴ * V = 1) :
    sandwichedRenyiQ α (A.conj V) (B.conj V) = sandwichedRenyiQ α A B := by
  unfold sandwichedRenyiQ
  have hr_ne : (1 - α) / (2 * α) ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr (Ne.symm hα1)) (mul_ne_zero two_ne_zero hα0)
  have hBiso : (B.conj V) ^ ((1 - α) / (2 * α)) = (B ^ ((1 - α) / (2 * α))).conj V := by
    rw [HermitianMat.rpow_def, HermitianMat.rpow_def]
    exact cfc_isometry B V hV (f := fun x : ℝ => x ^ ((1 - α) / (2 * α))) (Real.zero_rpow hr_ne)
  rw [hBiso]
  have hconj : (A.conj V).conj ((B ^ ((1 - α) / (2 * α))).conj V).mat =
      (A.conj (B ^ ((1 - α) / (2 * α))).mat).conj V := by
    apply HermitianMat.ext
    simp only [HermitianMat.conj_apply_mat, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, (B ^ ((1 - α) / (2 * α))).H.eq]
    calc V * (B ^ ((1 - α) / (2 * α))).mat * Vᴴ * (V * A.mat * Vᴴ) *
          (V * ((B ^ ((1 - α) / (2 * α))).mat * Vᴴ))
      _ = V * (B ^ ((1 - α) / (2 * α))).mat * (Vᴴ * V) * A.mat *
            (Vᴴ * V) * (B ^ ((1 - α) / (2 * α))).mat * Vᴴ := by
          simp only [Matrix.mul_assoc]
      _ = V * ((B ^ ((1 - α) / (2 * α))).mat * A.mat * (B ^ ((1 - α) / (2 * α))).mat) * Vᴴ := by
          rw [hV, Matrix.mul_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  rw [hconj, HermitianMat.rpow_def,
    cfc_isometry _ V hV (f := fun x : ℝ => x ^ α) (Real.zero_rpow hα0), ← HermitianMat.rpow_def]
  change (V * ((A.conj (B ^ ((1 - α) / (2 * α))).mat) ^ α).mat * Vᴴ).trace.re = _
  rw [Matrix.trace_mul_cycle, hV, Matrix.one_mul]
  rfl

theorem exists_stinespring_isometry (T : CPTPMap dIn dOut) :
    ∃ (V : Matrix (dOut × (dOut × dIn)) dIn ℂ) (hV : Vᴴ * V = 1),
      ∀ ρ : MState dIn, T ρ = (ρ.conj_isometry V hV).traceRight := by
  obtain ⟨K, hK⟩ := MatrixMap.exists_kraus T.map T.cp
  have hKsum : ∑ r : dOut × dIn, (K r)ᴴ * K r = 1 := by
    ext a b
    have htp := T.TP (Matrix.single b a (1 : ℂ))
    rw [hK] at htp
    simp only [MatrixMap.of_kraus_apply, Matrix.trace_sum] at htp
    have hlhs : ∑ r : dOut × dIn, (K r * Matrix.single b a (1 : ℂ) * (K r)ᴴ).trace =
        (∑ r : dOut × dIn, (K r)ᴴ * K r) a b := by
      simp only [Matrix.sum_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Matrix.trace_mul_cycle]
      have htr_single : ((K r)ᴴ * K r * Matrix.single b a (1 : ℂ)).trace = ((K r)ᴴ * K r) a b := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp
          · intro x _ hxb; simp [Ne.symm hxb]
          · intro h; exact absurd (Finset.mem_univ b) h
        · intro i _ hia
          exact Finset.sum_eq_zero fun x _ => by simp [Ne.symm hia]
        · intro h; exact absurd (Finset.mem_univ a) h
      exact htr_single
    rw [hlhs] at htp
    have htr1 : (Matrix.single b a (1 : ℂ)).trace = if a = b then 1 else 0 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.single_apply]
      rw [Finset.sum_eq_single b]
      · simp
      · intro i _ hib; simp [Ne.symm hib]
      · intro h; exact absurd (Finset.mem_univ b) h
    rw [htp, htr1, Matrix.one_apply]
  let V : Matrix (dOut × (dOut × dIn)) dIn ℂ := Matrix.of fun p a => K p.2 p.1 a
  have hV : Vᴴ * V = 1 := by
    rw [← hKsum]
    ext a b
    simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.sum_apply]
    rw [Fintype.sum_prod_type]
    exact Finset.sum_comm
  refine ⟨V, hV, fun ρ => ?_⟩
  apply MState.ext_m
  change T.map ρ.m = (V * ρ.m * Vᴴ).traceRight
  rw [hK]
  ext i j
  simp only [MatrixMap.of_kraus_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.traceRight_apply, V, Matrix.of_apply]

theorem qRelativeEnt_DPI (T : CPTPMap dIn dOut) (ρ σ : MState dIn) :
    qRelativeEnt (T ρ) (T σ) ≤ qRelativeEnt ρ σ := by
  have : Nonempty dIn := by
    by_contra h
    rw [not_nonempty_iff] at h
    have htr := ρ.tr
    rw [← HermitianMat.sum_eigenvalues_eq_trace, Finset.univ_eq_empty, Finset.sum_empty] at htr
    norm_num at htr
  have : Nonempty dOut := by
    by_contra h
    rw [not_nonempty_iff] at h
    have htr := (T ρ).tr
    rw [← HermitianMat.sum_eigenvalues_eq_trace, Finset.univ_eq_empty, Finset.sum_empty] at htr
    norm_num at htr
  obtain ⟨V, hV, hT⟩ := exists_stinespring_isometry T
  rw [hT ρ, hT σ]
  exact (qRelativeEnt_traceRight_le (ρ.conj_isometry V hV) (σ.conj_isometry V hV)).trans_eq
    (qRelativeEnt_isometry ρ σ V hV)

end WeylTwirlAndIsometry

section SandwichedRenyiDPI

variable {d e dIn dOut : Type*}
  [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
  [Fintype dIn] [DecidableEq dIn] [Fintype dOut] [DecidableEq dOut]

theorem ker_traceRight_le {A B : HermitianMat (d × e) ℂ}
    (hB : 0 ≤ B) (hker : B.ker ≤ A.ker) :
    B.traceRight.ker ≤ A.traceRight.ker := by
  intro v hv
  rw [HermitianMat.ker, LinearMap.mem_ker] at hv ⊢
  have hker_of_re0 : ∀ (M : HermitianMat (d × e) ℂ), 0 ≤ M →
      ∀ (w : EuclideanSpace ℂ (d × e)), (star w.ofLp ⬝ᵥ M.mat.mulVec w.ofLp).re = 0 → w ∈ M.ker := by
    intro M hM w h0
    rw [HermitianMat.ker, LinearMap.mem_ker]
    have hge := posSemidef_dot_nonneg (HermitianMat.zero_le_iff.mp hM) w.ofLp
    have hdot : star w.ofLp ⬝ᵥ M.mat.mulVec w.ofLp = 0 :=
      Complex.ext h0 (Complex.le_def.mp hge).2.symm
    have hsqrt_sq : M.sqrt.mat * M.sqrt.mat = M.mat := by
      simpa [HermitianMat.mat_pow, sq] using congrArg HermitianMat.mat (HermitianMat.sqrt_sq hM)
    have hsq_norm : star (M.sqrt.mat.mulVec w.ofLp) ⬝ᵥ M.sqrt.mat.mulVec w.ofLp = 0 := by
      calc star (M.sqrt.mat.mulVec w.ofLp) ⬝ᵥ M.sqrt.mat.mulVec w.ofLp
        _ = (star w.ofLp ᵥ* M.sqrt.matᴴ) ⬝ᵥ M.sqrt.mat.mulVec w.ofLp := by rw [Matrix.star_mulVec]
        _ = (star w.ofLp ᵥ* M.sqrt.mat) ⬝ᵥ M.sqrt.mat.mulVec w.ofLp := by rw [M.sqrt.H.eq]
        _ = star w.ofLp ⬝ᵥ M.sqrt.mat.mulVec (M.sqrt.mat.mulVec w.ofLp) :=
            (Matrix.dotProduct_mulVec _ _ _).symm
        _ = star w.ofLp ⬝ᵥ (M.sqrt.mat * M.sqrt.mat).mulVec w.ofLp := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hsqrt_sq, hdot]
    have hsv0 : M.sqrt.mat.mulVec w.ofLp = 0 := by
      funext p
      have hsum0 : ∑ q : d × e, ‖M.sqrt.mat.mulVec w.ofLp q‖ ^ 2 = 0 := by
        have hre := congrArg Complex.re hsq_norm
        simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.zero_re] at hre
        have ht : ∀ q : d × e, (star (M.sqrt.mat.mulVec w.ofLp q) * M.sqrt.mat.mulVec w.ofLp q).re =
            ‖M.sqrt.mat.mulVec w.ofLp q‖ ^ 2 := fun q => by
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        simpa only [ht] using hre
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 p (Finset.mem_univ p)))
    apply WithLp.ofLp_injective 2
    change M.mat.mulVec w.ofLp = 0
    rw [← hsqrt_sq, ← Matrix.mulVec_mulVec, hsv0, Matrix.mulVec_zero]
  have hsum : star v.ofLp ⬝ᵥ B.traceRight.mat.mulVec v.ofLp =
      ∑ k : e, star (fun p : d × e => if p.2 = k then v.ofLp p.1 else 0) ⬝ᵥ
        B.mat.mulVec (fun p : d × e => if p.2 = k then v.ofLp p.1 else 0) := by
    have hL : star v.ofLp ⬝ᵥ B.traceRight.mat.mulVec v.ofLp =
        ∑ k : e, ∑ i : d, ∑ j : d, star (v.ofLp i) * B.mat (i, k) (j, k) * v.ofLp j := by
      simp only [dotProduct, Matrix.mulVec, HermitianMat.traceRight_mat, Matrix.traceRight_apply,
        Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
      calc (∑ i : d, ∑ j : d, ∑ k : e, star (v.ofLp i) * (B.mat (i, k) (j, k) * v.ofLp j))
        _ = ∑ i : d, ∑ k : e, ∑ j : d, star (v.ofLp i) * B.mat (i, k) (j, k) * v.ofLp j := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm.trans ?_
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ k : e, ∑ i : d, ∑ j : d, star (v.ofLp i) * B.mat (i, k) (j, k) * v.ofLp j := Finset.sum_comm
    rw [hL]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single k (fun a _ hak => by simp [hak]) (fun h => absurd (Finset.mem_univ k) h)]
    simp only [ite_true, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single k (fun b _ hbk => by simp [hbk]) (fun h => absurd (Finset.mem_univ k) h)]
    simp only [ite_true]; ring
  have hre0 : ∑ k : e, (star (fun p : d × e => if p.2 = k then v.ofLp p.1 else 0) ⬝ᵥ
      B.mat.mulVec (fun p : d × e => if p.2 = k then v.ofLp p.1 else 0)).re = 0 := by
    have h0 : star v.ofLp ⬝ᵥ B.traceRight.mat.mulVec v.ofLp = 0 := by
      have hv' : B.traceRight.mat.mulVec v.ofLp = 0 := congrArg WithLp.ofLp hv
      rw [hv', dotProduct_zero]
    have hre := congrArg Complex.re (hsum.symm.trans h0)
    simpa only [Complex.re_sum, Complex.zero_re] using hre
  have hA_k : ∀ k : e, ∀ i : d, ∑ j : d, A.mat (i, k) (j, k) * v.ofLp j = 0 := fun k i => by
    have hk_re := (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
      (Complex.le_def.mp (posSemidef_dot_nonneg (HermitianMat.zero_le_iff.mp hB) _)).1).mp
      hre0 k (Finset.mem_univ k)
    let wk : EuclideanSpace ℂ (d × e) := WithLp.toLp 2 (fun p : d × e => if p.2 = k then v.ofLp p.1 else 0)
    have hwkB : wk ∈ B.ker := hker_of_re0 B hB wk hk_re
    have hwkA : A.mat.mulVec wk.ofLp = 0 := congrArg WithLp.ofLp (LinearMap.mem_ker.mp (hker hwkB))
    have hik := congrFun hwkA (i, k)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, wk] at hik
    have h1 : ∀ j : d, (∑ b : e, A.mat (i, k) (j, b) * (if b = k then v.ofLp j else 0)) =
        A.mat (i, k) (j, k) * v.ofLp j := fun j => by
      have hb : ∀ b : e, A.mat (i, k) (j, b) * (if b = k then v.ofLp j else 0) =
          if b = k then A.mat (i, k) (j, k) * v.ofLp j else 0 := fun b => by
        by_cases hbk : b = k <;> simp [hbk]
      simp_rw [hb]; simp
    simp_rw [h1] at hik
    exact hik
  apply WithLp.ofLp_injective 2
  funext i
  change ∑ j : d, (∑ k : e, A.mat (i, k) (j, k)) * v.ofLp j = 0
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun k _ => hA_k k i

private theorem trace_rpow_continuous {α : ℝ} (hα : 0 < α) :
    Continuous (fun X : HermitianMat d ℂ => (X ^ α).trace) := by
  have heq : (fun X : HermitianMat d ℂ => (X ^ α).trace) =
      fun X => ∑ k : Fin (Fintype.card d), (X.H.eigenvalues₀ k) ^ α := by
    funext X
    rw [HermitianMat.rpow_def, herm_trace_cfc]
    let eqv : Fin (Fintype.card d) ≃ d := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card d))
    rw [← eqv.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold Matrix.IsHermitian.eigenvalues
    simp [eqv]
  rw [heq]
  have hev_cont : ∀ k : Fin (Fintype.card d), Continuous (fun X : HermitianMat d ℂ => X.H.eigenvalues₀ k) := fun k => by
    rw [Metric.continuous_iff]
    intro X ε hε
    refine ⟨ε, hε, fun Y hYX => ?_⟩
    rw [Real.dist_eq, abs_lt]
    have h1 := weyl_eigenvalues₀_le Y X k
    have h2 := weyl_eigenvalues₀_le X Y k
    have hnorm : ‖Y - X‖ < ε := by simpa [dist_eq_norm] using hYX
    have hnorm' : ‖X - Y‖ < ε := by rwa [norm_sub_rev] at hnorm
    constructor <;> linarith
  have hrec : ∀ (s : Finset (Fin (Fintype.card d))),
      Continuous (fun X : HermitianMat d ℂ => ∑ k ∈ s, (X.H.eigenvalues₀ k) ^ α) := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert x s' hx ih =>
      simp_rw [Finset.sum_insert hx]
      exact ((Real.continuous_rpow_const hα.le).comp (hev_cont x)).add ih
  exact hrec Finset.univ

theorem sandwichedRenyiQ_tendsto_eps {α : ℝ} (hα : 0 < α)
    {A B : HermitianMat d ℂ} (hB : 0 ≤ B) (hcond : α < 1 ∨ B.ker ≤ A.ker) :
    Filter.Tendsto (fun ε : ℝ => sandwichedRenyiQ α (A + ε • 1) (B + ε • 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (sandwichedRenyiQ α A B)) := by
  let r : ℝ := (1 - α) / (2 * α)
  let M : ℝ → HermitianMat d ℂ := fun ε => (A + ε • 1).conj ((B + ε • 1) ^ r).mat
  let M0 : HermitianMat d ℂ := A.conj (B ^ r).mat
  have hM_tend : Filter.Tendsto M (nhdsWithin 0 (Set.Ioi 0)) (nhds M0) := by
    let UB := B.H.eigenvectorUnitary.val
    have hmat_tend : Filter.Tendsto (fun ε : ℝ => (M ε).mat) (nhdsWithin 0 (Set.Ioi 0)) (nhds M0.mat) := by
      have hinner_tend : Filter.Tendsto (fun ε : ℝ => UBᴴ * (M ε).mat * UB)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (UBᴴ * M0.mat * UB)) := by
        change Filter.Tendsto (fun ε j k => (UBᴴ * (M ε).mat * UB) j k)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (fun j k => (UBᴴ * M0.mat * UB) j k))
        rw [tendsto_pi_nhds]
        intro j
        rw [tendsto_pi_nhds]
        intro k
        have hentry : ∀ ε : ℝ, (UBᴴ * (M ε).mat * UB) j k =
            (((B.H.eigenvalues j + ε) ^ r : ℝ) : ℂ) *
              ((UBᴴ * A.mat * UB) j k + (ε : ℂ) * (if j = k then 1 else 0)) *
              (((B.H.eigenvalues k + ε) ^ r : ℝ) : ℂ) := fun ε => by
          have hBr : ((B + ε • 1) ^ r).mat =
              UB * Matrix.diagonal (fun i => (((B.H.eigenvalues i + ε) ^ r : ℝ) : ℂ)) * UBᴴ :=
            add_smul_one_cfc_mat B ε (fun x => x ^ r)
          have h1 : UBᴴ * (M ε).mat * UB =
              Matrix.diagonal (fun i => (((B.H.eigenvalues i + ε) ^ r : ℝ) : ℂ)) *
                (UBᴴ * (A.mat + (ε : ℂ) • (1 : Matrix d d ℂ)) * UB) *
                Matrix.diagonal (fun i => (((B.H.eigenvalues i + ε) ^ r : ℝ) : ℂ)) := by
            let D := Matrix.diagonal (fun i : d => (((B.H.eigenvalues i + ε) ^ r : ℝ) : ℂ))
            change UBᴴ * (((B + ε • 1) ^ r).mat * (A + ε • 1).mat * ((B + ε • 1) ^ r).matᴴ) * UB =
              D * (UBᴴ * (A.mat + (ε : ℂ) • (1 : Matrix d d ℂ)) * UB) * D
            rw [((B + ε • 1) ^ r).H.eq, HermitianMat.mat_add, HermitianMat.mat_smul,
              HermitianMat.mat_one, hBr]
            calc UBᴴ * (UB * D * UBᴴ * (A.mat + (ε : ℂ) • 1) * (UB * D * UBᴴ)) * UB
              _ = (UBᴴ * UB) * D * (UBᴴ * (A.mat + (ε : ℂ) • 1) * UB) * D * (UBᴴ * UB) := by
                  simp only [Matrix.mul_assoc]
              _ = D * (UBᴴ * (A.mat + (ε : ℂ) • 1) * UB) * D := by
                  rw [unitary_conj_mul B.H.eigenvectorUnitary, Matrix.one_mul, Matrix.mul_one]
          rw [h1, Matrix.mul_diagonal, Matrix.diagonal_mul]
          congr 2
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
            unitary_conj_mul B.H.eigenvectorUnitary]
          simp [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
        have hentry0 : (UBᴴ * M0.mat * UB) j k =
            (((B.H.eigenvalues j) ^ r : ℝ) : ℂ) * (UBᴴ * A.mat * UB) j k *
              (((B.H.eigenvalues k) ^ r : ℝ) : ℂ) := by
          have hBr0 : (B ^ r).mat = UB * Matrix.diagonal (fun i => (((B.H.eigenvalues i) ^ r : ℝ) : ℂ)) * UBᴴ :=
            HermitianMat.cfc_mat_eq B (fun x => x ^ r)
          have h1 : UBᴴ * M0.mat * UB =
              Matrix.diagonal (fun i => (((B.H.eigenvalues i) ^ r : ℝ) : ℂ)) *
                (UBᴴ * A.mat * UB) *
                Matrix.diagonal (fun i => (((B.H.eigenvalues i) ^ r : ℝ) : ℂ)) := by
            let D0 := Matrix.diagonal (fun i : d => (((B.H.eigenvalues i) ^ r : ℝ) : ℂ))
            change UBᴴ * ((B ^ r).mat * A.mat * (B ^ r).matᴴ) * UB = D0 * (UBᴴ * A.mat * UB) * D0
            rw [(B ^ r).H.eq, hBr0]
            calc UBᴴ * (UB * D0 * UBᴴ * A.mat * (UB * D0 * UBᴴ)) * UB
              _ = (UBᴴ * UB) * D0 * (UBᴴ * A.mat * UB) * D0 * (UBᴴ * UB) := by
                  simp only [Matrix.mul_assoc]
              _ = D0 * (UBᴴ * A.mat * UB) * D0 := by
                  rw [unitary_conj_mul B.H.eigenvectorUnitary, Matrix.one_mul, Matrix.mul_one]
          rw [h1, Matrix.mul_diagonal, Matrix.diagonal_mul]
        have hbj_nn : 0 ≤ B.H.eigenvalues j := (HermitianMat.zero_le_iff.mp hB).eigenvalues_nonneg j
        have hbk_nn : 0 ≤ B.H.eigenvalues k := (HermitianMat.zero_le_iff.mp hB).eigenvalues_nonneg k
        have hid : Filter.Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
          Filter.tendsto_id.mono_left nhdsWithin_le_nhds
        have ht_mid : Filter.Tendsto (fun ε : ℝ => (UBᴴ * A.mat * UB) j k + (ε : ℂ) * (if j = k then 1 else 0))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds ((UBᴴ * A.mat * UB) j k)) := by
          have hε_c : Filter.Tendsto (fun ε : ℝ => (ε : ℂ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
            Complex.continuous_ofReal.continuousAt.tendsto.comp hid
          have hm := hε_c.mul (tendsto_const_nhds (x := if j = k then (1 : ℂ) else 0))
          rw [zero_mul] at hm
          have ha := (tendsto_const_nhds (x := (UBᴴ * A.mat * UB) j k)).add hm
          rwa [add_zero] at ha
        rw [hentry0]
        refine Filter.Tendsto.congr (fun ε => (hentry ε).symm) ?_
        rcases hcond with hlt1 | hker
        · have hr : 0 < r := div_pos (sub_pos.mpr hlt1) (by linarith)
          have ht_pow : ∀ x : ℝ,
              Filter.Tendsto (fun ε : ℝ => (((x + ε) ^ r : ℝ) : ℂ))
                (nhdsWithin 0 (Set.Ioi 0)) (nhds ((x ^ r : ℝ) : ℂ)) := fun x => by
            have hadd : Filter.Tendsto (fun ε : ℝ => x + ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
              simpa only [add_zero] using (tendsto_const_nhds (x := x)).add hid
            have hrpow : Filter.Tendsto (fun ε : ℝ => (x + ε) ^ r)
                (nhdsWithin 0 (Set.Ioi 0)) (nhds (x ^ r)) :=
              (Real.continuous_rpow_const hr.le).continuousAt.tendsto.comp hadd
            exact Complex.continuous_ofReal.continuousAt.tendsto.comp hrpow
          exact ((ht_pow _).mul ht_mid).mul (ht_pow _)
        · have hzero_of_ker : ∀ i : d, B.H.eigenvalues i = 0 →
              (∀ l : d, (UBᴴ * A.mat * UB) i l = 0) ∧ (∀ l : d, (UBᴴ * A.mat * UB) l i = 0) := by
            intro i hbi
            have hvi : B.H.eigenvectorBasis i ∈ B.ker := by
              rw [HermitianMat.ker, LinearMap.mem_ker]
              apply WithLp.ofLp_injective 2
              change B.mat.mulVec (B.H.eigenvectorBasis i).ofLp = 0
              have hm := B.H.mulVec_eigenvectorBasis i
              rw [hbi, zero_smul] at hm; exact hm
            have hAvi : A.mat.mulVec (B.H.eigenvectorBasis i).ofLp = 0 :=
              congrArg WithLp.ofLp (LinearMap.mem_ker.mp (hker hvi))
            have hcol0 : ∀ l : d, (UBᴴ * A.mat * UB) l i = 0 := fun l => by
              have h1 : (A.mat * UB) = Matrix.of fun a b => A.mat.mulVec (B.H.eigenvectorBasis b).ofLp a := by
                ext a b
                simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct, UB,
                  Matrix.IsHermitian.eigenvectorUnitary_apply]
              rw [Matrix.mul_assoc, h1, Matrix.mul_apply]
              refine Finset.sum_eq_zero fun a _ => ?_
              have ha0 : (A.mat.mulVec (B.H.eigenvectorBasis i).ofLp) a = 0 := congrFun hAvi a
              simp only [Matrix.of_apply, ha0, mul_zero]
            refine ⟨fun l => ?_, hcol0⟩
            have hH : (UBᴴ * A.mat * UB)ᴴ = UBᴴ * A.mat * UB := by
              rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
                A.H.eq, Matrix.mul_assoc]
            have hconj := congrFun₂ hH i l
            rw [Matrix.conjTranspose_apply] at hconj
            rw [← hconj, hcol0 l, star_zero]
          by_cases hbj : B.H.eigenvalues j = 0
          · have hA0 := (hzero_of_ker j hbj).1 k
            by_cases hbk : B.H.eigenvalues k = 0
            · by_cases hjk : j = k
              · subst hjk
                have hfun : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
                    (((B.H.eigenvalues j + ε) ^ r : ℝ) : ℂ) *
                      ((UBᴴ * A.mat * UB) j j + (ε : ℂ) * (if j = j then 1 else 0)) *
                      (((B.H.eigenvalues j + ε) ^ r : ℝ) : ℂ) =
                    ((ε ^ (1 / α) : ℝ) : ℂ) := by
                  filter_upwards [self_mem_nhdsWithin] with ε hε
                  have hε0 : 0 < ε := hε
                  simp only [hbj, hA0, zero_add, ite_true, mul_one]
                  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
                  congr 1
                  calc ε ^ r * ε * ε ^ r
                    _ = ε ^ r * ε ^ r * ε ^ (1 : ℝ) := by rw [Real.rpow_one]; ring
                    _ = ε ^ (r + r + 1) := by rw [← Real.rpow_add hε0, ← Real.rpow_add hε0]
                    _ = ε ^ (1 / α) := by congr 1; simp only [r]; field_simp [hα.ne']; ring
                have hlim : (((B.H.eigenvalues j) ^ r : ℝ) : ℂ) * (UBᴴ * A.mat * UB) j j *
                    (((B.H.eigenvalues j) ^ r : ℝ) : ℂ) = ((0 ^ (1 / α) : ℝ) : ℂ) := by
                  rw [hA0, mul_zero, zero_mul, Real.zero_rpow (one_div_ne_zero hα.ne'), Complex.ofReal_zero]
                rw [hlim]
                have ht : Filter.Tendsto (fun ε : ℝ => ((ε ^ (1 / α) : ℝ) : ℂ))
                    (nhdsWithin 0 (Set.Ioi 0)) (nhds ((0 ^ (1 / α) : ℝ) : ℂ)) :=
                  Complex.continuous_ofReal.continuousAt.tendsto.comp
                    (((Real.continuous_rpow_const (one_div_nonneg.mpr hα.le)).continuousAt).tendsto.comp hid)
                exact ht.congr' (hfun.mono fun _ h => h.symm)
              · simp only [hA0, hjk, ite_false, mul_zero, add_zero, zero_mul]
                exact tendsto_const_nhds
            · have hjk : j ≠ k := fun h => hbk (h ▸ hbj)
              simp only [hA0, hjk, ite_false, mul_zero, add_zero, zero_mul]
              exact tendsto_const_nhds
          · by_cases hbk : B.H.eigenvalues k = 0
            · have hA0 := (hzero_of_ker k hbk).2 j
              have hjk : j ≠ k := fun h => hbj (h ▸ hbk)
              simp only [hA0, hjk, ite_false, mul_zero, add_zero, zero_mul]
              exact tendsto_const_nhds
            · have hbj_pos : 0 < B.H.eigenvalues j := lt_of_le_of_ne hbj_nn (Ne.symm hbj)
              have hbk_pos : 0 < B.H.eigenvalues k := lt_of_le_of_ne hbk_nn (Ne.symm hbk)
              have ht_pow : ∀ x : ℝ, 0 < x →
                  Filter.Tendsto (fun ε : ℝ => (((x + ε) ^ r : ℝ) : ℂ))
                    (nhdsWithin 0 (Set.Ioi 0)) (nhds ((x ^ r : ℝ) : ℂ)) := fun x hx => by
                have hadd : Filter.Tendsto (fun ε : ℝ => x + ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
                  simpa only [add_zero] using (tendsto_const_nhds (x := x)).add hid
                have hrpow : Filter.Tendsto (fun ε : ℝ => (x + ε) ^ r)
                    (nhdsWithin 0 (Set.Ioi 0)) (nhds (x ^ r)) :=
                  (Real.continuousAt_rpow_const x r (Or.inl hx.ne')).tendsto.comp hadd
                exact Complex.continuous_ofReal.continuousAt.tendsto.comp hrpow
              exact ((ht_pow _ hbj_pos).mul ht_mid).mul (ht_pow _ hbk_pos)
      have hmul_cont : Continuous (fun X : Matrix d d ℂ => UB * X * UBᴴ) :=
        (continuous_const.mul continuous_id).mul continuous_const
      have ht := hmul_cont.continuousAt.tendsto.comp hinner_tend
      have heq_f : ∀ ε : ℝ, UB * (UBᴴ * (M ε).mat * UB) * UBᴴ = (M ε).mat := fun ε => by
        calc UB * (UBᴴ * (M ε).mat * UB) * UBᴴ
          _ = (UB * UBᴴ) * (M ε).mat * (UB * UBᴴ) := by simp only [Matrix.mul_assoc]
          _ = (M ε).mat := by rw [unitary_mul_conj B.H.eigenvectorUnitary, Matrix.one_mul, Matrix.mul_one]
      have heq_0 : UB * (UBᴴ * M0.mat * UB) * UBᴴ = M0.mat := by
        calc UB * (UBᴴ * M0.mat * UB) * UBᴴ
          _ = (UB * UBᴴ) * M0.mat * (UB * UBᴴ) := by simp only [Matrix.mul_assoc]
          _ = M0.mat := by rw [unitary_mul_conj B.H.eigenvectorUnitary, Matrix.one_mul, Matrix.mul_one]
      rw [heq_0] at ht
      exact ht.congr heq_f
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hcont : Continuous (fun X : Matrix d d ℂ => Real.sqrt (((X - M0.mat) * (X - M0.mat)).trace.re)) := by
      refine Real.continuous_sqrt.comp (Complex.continuous_re.comp ?_)
      have htr : Continuous (fun Y : Matrix d d ℂ => Y.trace) := by
        change Continuous (fun Y : Matrix d d ℂ => ∑ i : d, Y i i)
        have hrec : ∀ s : Finset d, Continuous (fun Y : Matrix d d ℂ => ∑ i ∈ s, Y i i) := fun s => by
          classical
          induction s using Finset.induction_on with
          | empty => simpa using continuous_const
          | insert a s' ha ih =>
            simp_rw [Finset.sum_insert ha]
            have hdiag_a : Continuous (fun Y : Matrix d d ℂ => Y a a) :=
              (continuous_apply a).comp (continuous_apply a)
            exact hdiag_a.add ih
        exact hrec Finset.univ
      exact htr.comp ((continuous_id.sub continuous_const).mul (continuous_id.sub continuous_const))
    have ht := hcont.continuousAt.tendsto.comp hmat_tend
    have h0 : Real.sqrt (((M0.mat - M0.mat) * (M0.mat - M0.mat)).trace.re) = 0 := by simp
    rw [h0] at ht
    refine ht.congr fun ε => ?_
    rw [← Real.sqrt_sq (norm_nonneg (M ε - M0)), ← real_inner_self_eq_norm_sq,
      HermitianMat.inner_eq_re_trace, HermitianMat.mat_sub]
    rfl
  exact (trace_rpow_continuous hα).continuousAt.tendsto.comp hM_tend

theorem sandwichedRenyiQ_traceRight_le [Nonempty e]
    {α : ℝ} (hα_lo : 1 / 2 ≤ α) (hα_hi : α < 1)
    {A B : HermitianMat (d × e) ℂ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    sandwichedRenyiQ α A B ≤ sandwichedRenyiQ α A.traceRight B.traceRight := by
  have htr_eps : ∀ (M : HermitianMat (d × e) ℂ) (ε : ℝ),
      (M + ε • 1).traceRight = M.traceRight + (ε * (Fintype.card e : ℝ)) • 1 := fun M ε => by
    apply HermitianMat.ext
    ext i j
    simp only [HermitianMat.traceRight_mat, HermitianMat.mat_add, HermitianMat.mat_smul,
      HermitianMat.mat_one, Matrix.traceRight_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply, Prod.mk.injEq, and_true, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Complex.ofReal_mul, Complex.ofReal_natCast]
    by_cases hij : i = j <;> simp [hij, mul_comm]
  have hn_pos : (0 : ℝ) < (Fintype.card e : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hscale : Filter.Tendsto (fun ε : ℝ => ε * (Fintype.card e : ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hid : Filter.Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        Filter.tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hid.mul_const (Fintype.card e : ℝ)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact mul_pos hε hn_pos
  have hB_tr : 0 ≤ B.traceRight := HermitianMat.traceRight_nonneg hB
  have hα0 : 0 < α := by linarith
  have htL := sandwichedRenyiQ_tendsto_eps (A := A) hα0 hB (Or.inl hα_hi)
  have htR : Filter.Tendsto (fun ε : ℝ => sandwichedRenyiQ α (A + ε • 1).traceRight (B + ε • 1).traceRight)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (sandwichedRenyiQ α A.traceRight B.traceRight)) := by
    have ht0 := (sandwichedRenyiQ_tendsto_eps (A := A.traceRight) hα0 hB_tr (Or.inl hα_hi)).comp hscale
    refine ht0.congr fun ε => by simp only [Function.comp_apply, htr_eps]
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      sandwichedRenyiQ α (A + ε • 1) (B + ε • 1) ≤
        sandwichedRenyiQ α (A + ε • 1).traceRight (B + ε • 1).traceRight := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (sandwichedRenyiQ_traceRight_posDef (add_eps_posDef hA hε) (add_eps_posDef hB hε)).1 hα_lo hα_hi
  exact le_of_tendsto_of_tendsto htL htR hev

theorem sandwichedRenyiQ_traceRight_ge [Nonempty e]
    {α : ℝ} (hα1 : 1 < α)
    {A B : HermitianMat (d × e) ℂ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hker : B.ker ≤ A.ker) :
    sandwichedRenyiQ α A.traceRight B.traceRight ≤ sandwichedRenyiQ α A B := by
  have htr_eps : ∀ (M : HermitianMat (d × e) ℂ) (ε : ℝ),
      (M + ε • 1).traceRight = M.traceRight + (ε * (Fintype.card e : ℝ)) • 1 := fun M ε => by
    apply HermitianMat.ext
    ext i j
    simp only [HermitianMat.traceRight_mat, HermitianMat.mat_add, HermitianMat.mat_smul,
      HermitianMat.mat_one, Matrix.traceRight_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply, Prod.mk.injEq, and_true, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Complex.ofReal_mul, Complex.ofReal_natCast]
    by_cases hij : i = j <;> simp [hij, mul_comm]
  have hn_pos : (0 : ℝ) < (Fintype.card e : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hscale : Filter.Tendsto (fun ε : ℝ => ε * (Fintype.card e : ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hid : Filter.Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        Filter.tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hid.mul_const (Fintype.card e : ℝ)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact mul_pos hε hn_pos
  have hker_tr : B.traceRight.ker ≤ A.traceRight.ker := ker_traceRight_le hB hker
  have hB_tr : 0 ≤ B.traceRight := HermitianMat.traceRight_nonneg hB
  have hα0 : 0 < α := lt_trans zero_lt_one hα1
  have htL : Filter.Tendsto (fun ε : ℝ => sandwichedRenyiQ α (A + ε • 1).traceRight (B + ε • 1).traceRight)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (sandwichedRenyiQ α A.traceRight B.traceRight)) := by
    have ht0 := (sandwichedRenyiQ_tendsto_eps (A := A.traceRight) hα0 hB_tr (Or.inr hker_tr)).comp hscale
    refine ht0.congr fun ε => by simp only [Function.comp_apply, htr_eps]
  have htR := sandwichedRenyiQ_tendsto_eps (A := A) hα0 hB (Or.inr hker)
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      sandwichedRenyiQ α (A + ε • 1).traceRight (B + ε • 1).traceRight ≤
        sandwichedRenyiQ α (A + ε • 1) (B + ε • 1) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (sandwichedRenyiQ_traceRight_posDef (add_eps_posDef hA hε) (add_eps_posDef hB hε)).2 hα1
  exact le_of_tendsto_of_tendsto htL htR hev

theorem sandwichedRenyiQ_pos {α : ℝ}
    (ρ σ : MState d) (hker : σ.M.ker ≤ ρ.M.ker) :
    0 < sandwichedRenyiQ α ρ.M σ.M := by
  let r : ℝ := (1 - α) / (2 * α)
  let X : HermitianMat d ℂ := ρ.M.conj (σ.M ^ r).mat
  have hXnn : 0 ≤ X := HermitianMat.conj_nonneg _ ρ.nonneg
  have hX_psd := HermitianMat.zero_le_iff.mp hXnn
  have hX_tr_pos : 0 < X.trace := by
    have htr : X.trace = ∑ i : d, ∑ j : d,
        ‖(ρ.M.H.eigenvectorUnitary.valᴴ * σ.M.H.eigenvectorUnitary.val) i j‖ ^ 2 *
          (ρ.M.H.eigenvalues i * (σ.M.H.eigenvalues j ^ r) ^ 2) := by
      have h2 : (σ.M ^ r).mat * (σ.M ^ r).mat = (σ.M.cfc (fun x => (x ^ r) ^ 2)).mat := by
        rw [HermitianMat.rpow_def, HermitianMat.cfc_mat_eq, HermitianMat.cfc_mat_eq]
        let U := σ.M.H.eigenvectorUnitary
        have ha : (U.val * Matrix.diagonal (fun j => ((σ.M.H.eigenvalues j ^ r : ℝ) : ℂ)) * U.valᴴ) *
            (U.val * Matrix.diagonal (fun j => ((σ.M.H.eigenvalues j ^ r : ℝ) : ℂ)) * U.valᴴ) =
            U.val * (Matrix.diagonal (fun j => ((σ.M.H.eigenvalues j ^ r : ℝ) : ℂ)) *
              ((U.valᴴ * U.val) * Matrix.diagonal (fun j => ((σ.M.H.eigenvalues j ^ r : ℝ) : ℂ)))) * U.valᴴ := by
          simp only [Matrix.mul_assoc]
        rw [ha, unitary_conj_mul U, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
        congr 2
        ext i j; simp only [Matrix.diagonal_apply]
        split_ifs with h
        · rw [← Complex.ofReal_mul, sq]
        · rfl
      have hX_eq : X.trace = ⟪ρ.M, σ.M.cfc (fun x => (x ^ r) ^ 2)⟫ := by
        rw [HermitianMat.inner_eq_re_trace]
        change ((σ.M ^ r).mat * ρ.m * (σ.M ^ r).matᴴ).trace.re = _
        apply congrArg Complex.re
        rw [(σ.M ^ r).H.eq, ← h2]
        calc ((σ.M ^ r).mat * ρ.m * (σ.M ^ r).mat).trace
          _ = ((σ.M ^ r).mat * ((σ.M ^ r).mat * ρ.m)).trace := by
              rw [Matrix.trace_mul_comm]
          _ = (((σ.M ^ r).mat * (σ.M ^ r).mat) * ρ.m).trace := by
              apply congrArg Matrix.trace; simp only [Matrix.mul_assoc]
          _ = (ρ.M.mat * ((σ.M ^ r).mat * (σ.M ^ r).mat)).trace := Matrix.trace_mul_comm _ _
      rw [hX_eq, inner_cfc_eq_sum]
    rw [htr]
    have hex_i : ∃ i : d, 0 < ρ.M.H.eigenvalues i := by
      by_contra hall
      push Not at hall
      have h0 : ∑ i : d, ρ.M.H.eigenvalues i = 0 :=
        Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (ρ.psd.eigenvalues_nonneg i)
      rw [HermitianMat.sum_eigenvalues_eq_trace, ρ.tr] at h0
      norm_num at h0
    obtain ⟨i₀, hi₀⟩ := hex_i
    let WU : 𝐔[d] := star ρ.M.H.eigenvectorUnitary * σ.M.H.eigenvectorUnitary
    have hWU : WU.val = ρ.M.H.eigenvectorUnitary.valᴴ * σ.M.H.eigenvectorUnitary.val := rfl
    have hex_j : ∃ j : d, WU.val i₀ j ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : ∑ j : d, ‖WU.val i₀ j‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [hall j]
      rw [unitary_row_sq WU i₀] at h0
      norm_num at h0
    obtain ⟨j₀, hj₀⟩ := hex_j
    have hbj_ne : σ.M.H.eigenvalues j₀ ≠ 0 := fun hz =>
      hj₀ (hWU ▸ overlap_eq_zero_of_ker_le hker hi₀.ne' hz)
    have hbj_pos : 0 < σ.M.H.eigenvalues j₀ := lt_of_le_of_ne (σ.psd.eigenvalues_nonneg j₀) (Ne.symm hbj_ne)
    have hterm_pos : 0 < ‖WU.val i₀ j₀‖ ^ 2 * (ρ.M.H.eigenvalues i₀ * (σ.M.H.eigenvalues j₀ ^ r) ^ 2) :=
      mul_pos (pow_pos (norm_pos_iff.mpr hj₀) 2)
        (mul_pos hi₀ (pow_pos (Real.rpow_pos_of_pos hbj_pos r) 2))
    have hnn : ∀ i j : d, 0 ≤ ‖WU.val i j‖ ^ 2 * (ρ.M.H.eigenvalues i * (σ.M.H.eigenvalues j ^ r) ^ 2) :=
      fun i j => mul_nonneg (sq_nonneg _) (mul_nonneg (ρ.psd.eigenvalues_nonneg i) (sq_nonneg _))
    have h1 : ‖WU.val i₀ j₀‖ ^ 2 * (ρ.M.H.eigenvalues i₀ * (σ.M.H.eigenvalues j₀ ^ r) ^ 2) ≤
        ∑ j : d, ‖WU.val i₀ j‖ ^ 2 * (ρ.M.H.eigenvalues i₀ * (σ.M.H.eigenvalues j ^ r) ^ 2) :=
      Finset.single_le_sum (fun j _ => hnn i₀ j) (Finset.mem_univ j₀)
    have h2 : (∑ j : d, ‖WU.val i₀ j‖ ^ 2 * (ρ.M.H.eigenvalues i₀ * (σ.M.H.eigenvalues j ^ r) ^ 2)) ≤
        ∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 * (ρ.M.H.eigenvalues i * (σ.M.H.eigenvalues j ^ r) ^ 2) :=
      Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hnn i j) (Finset.mem_univ i₀)
    simpa only [hWU] using lt_of_lt_of_le hterm_pos (h1.trans h2)
  have hex_k : ∃ k : d, 0 < X.H.eigenvalues k := by
    by_contra hall
    push Not at hall
    have h0 : X.trace = 0 := by
      rw [← HermitianMat.sum_eigenvalues_eq_trace]
      exact Finset.sum_eq_zero fun k _ => le_antisymm (hall k) (hX_psd.eigenvalues_nonneg k)
    linarith
  obtain ⟨k₀, hk₀⟩ := hex_k
  change 0 < (X ^ α).trace
  rw [HermitianMat.rpow_def, herm_trace_cfc]
  have hpos_k0 : 0 < X.H.eigenvalues k₀ ^ α := Real.rpow_pos_of_pos hk₀ α
  have hle : X.H.eigenvalues k₀ ^ α ≤ ∑ k : d, X.H.eigenvalues k ^ α :=
    Finset.single_le_sum (fun k _ => Real.rpow_nonneg (hX_psd.eigenvalues_nonneg k) α) (Finset.mem_univ k₀)
  exact lt_of_lt_of_le hpos_k0 hle

def sandwichedRenyiEntropy (α : ℝ) (ρ σ : MState d) : ENNReal :=
  open Classical in
  if α = 1 then qRelativeEnt ρ σ
  else if α < 1 then
    if 0 < sandwichedRenyiQ α ρ.M σ.M then
      ENNReal.ofReal ((α - 1)⁻¹ * Real.log (sandwichedRenyiQ α ρ.M σ.M))
    else ⊤
  else
    if σ.M.ker ≤ ρ.M.ker then
      ENNReal.ofReal ((α - 1)⁻¹ * Real.log (sandwichedRenyiQ α ρ.M σ.M))
    else ⊤

theorem sandwichedRenyiEntropy_DPI {α : ℝ} (hα : 1 / 2 ≤ α)
    (T : CPTPMap dIn dOut) (ρ σ : MState dIn) :
    sandwichedRenyiEntropy α (T ρ) (T σ) ≤ sandwichedRenyiEntropy α ρ σ := by
  unfold sandwichedRenyiEntropy
  by_cases hα1 : α = 1
  · simp only [hα1, ↓reduceIte]
    exact qRelativeEnt_DPI T ρ σ
  · simp only [hα1, ↓reduceIte]
    have hα0 : 0 < α := by linarith
    have : Nonempty dIn := ρ.nonempty
    have : Nonempty dOut := (T ρ).nonempty
    obtain ⟨V, hV, hT⟩ := exists_stinespring_isometry T
    have hQ_iso : sandwichedRenyiQ α (ρ.conj_isometry V hV).M (σ.conj_isometry V hV).M =
        sandwichedRenyiQ α ρ.M σ.M :=
      sandwichedRenyiQ_isometry hα0.ne' hα1 ρ.M σ.M V hV
    rcases lt_or_gt_of_ne hα1 with hlt | hgt
    · simp only [hlt, ↓reduceIte]
      by_cases hQ_in_pos : 0 < sandwichedRenyiQ α ρ.M σ.M
      · have hQ_le : sandwichedRenyiQ α ρ.M σ.M ≤ sandwichedRenyiQ α (T ρ).M (T σ).M := by
          rw [← hQ_iso, hT ρ, hT σ]
          exact sandwichedRenyiQ_traceRight_le hα hlt
            (ρ.conj_isometry V hV).nonneg (σ.conj_isometry V hV).nonneg
        have hQ_out_pos : 0 < sandwichedRenyiQ α (T ρ).M (T σ).M :=
          lt_of_lt_of_le hQ_in_pos hQ_le
        simp only [hQ_in_pos, hQ_out_pos, ↓reduceIte]
        apply ENNReal.ofReal_le_ofReal
        have hlog : Real.log (sandwichedRenyiQ α ρ.M σ.M) ≤ Real.log (sandwichedRenyiQ α (T ρ).M (T σ).M) :=
          Real.log_le_log hQ_in_pos hQ_le
        have hinv_neg : (α - 1)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr hlt)
        exact mul_le_mul_of_nonpos_left hlog hinv_neg.le
      · simp only [hQ_in_pos, ↓reduceIte]
        exact le_top
    · have hnotlt : ¬ α < 1 := not_lt.mpr hgt.le
      simp only [hnotlt, ↓reduceIte]
      by_cases hker : σ.M.ker ≤ ρ.M.ker
      · have hkerV : (σ.conj_isometry V hV).M.ker ≤ (ρ.conj_isometry V hV).M.ker :=
          (ker_conj_isometry_iff ρ.M σ.M V hV).mpr hker
        have hker_out : (T σ).M.ker ≤ (T ρ).M.ker := by
          rw [hT ρ, hT σ]
          exact ker_traceRight_le (σ.conj_isometry V hV).nonneg hkerV
        simp only [hker, hker_out, ↓reduceIte]
        have hQ_out_pos : 0 < sandwichedRenyiQ α (T ρ).M (T σ).M :=
          sandwichedRenyiQ_pos (T ρ) (T σ) hker_out
        have hQ_le : sandwichedRenyiQ α (T ρ).M (T σ).M ≤ sandwichedRenyiQ α ρ.M σ.M := by
          rw [← hQ_iso, hT ρ, hT σ]
          exact sandwichedRenyiQ_traceRight_ge hgt
            (ρ.conj_isometry V hV).nonneg (σ.conj_isometry V hV).nonneg hkerV
        apply ENNReal.ofReal_le_ofReal
        have hlog : Real.log (sandwichedRenyiQ α (T ρ).M (T σ).M) ≤ Real.log (sandwichedRenyiQ α ρ.M σ.M) :=
          Real.log_le_log hQ_out_pos hQ_le
        have hinv_pos : 0 < (α - 1)⁻¹ := inv_pos.mpr (sub_pos.mpr hgt)
        exact mul_le_mul_of_nonneg_left hlog hinv_pos.le
      · simp only [hker, ↓reduceIte]
        exact le_top

theorem sandwichedRenyiEntropy_DPI_ax {α : ℝ} (hα : 1 / 2 ≤ α)
    (T : CPTPMap dIn dOut) (ρ σ : MState dIn) :
    sandwichedRenyiEntropy α (T ρ) (T σ) ≤ sandwichedRenyiEntropy α ρ σ :=
  sandwichedRenyiEntropy_DPI hα T ρ σ

end SandwichedRenyiDPI
