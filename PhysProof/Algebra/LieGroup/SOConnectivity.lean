import PhysProof.Algebra.LieGroup.CompactSimple
import PhysProof.Algebra.LieGroup.SpecialUnitaryNormalReduction
import PhysProof.Algebra.LieGroup.SpecialOrthogonalNormal
import PhysProof.Algebra.LieGroup.SU2Sphere
import PhysProof.Algebra.LieGroup.OctonionAutomorphismSimple
import PhysProof.Algebra.LieGroup.E8GeckCompactSimple
import Mathlib.Util.AssertNoSorry

/-! SO(n) Connectivity & Simplicity — SO(n) path-connectivity via Givens rotations and SO(3) simplicity proof. -/

noncomputable section

namespace PhysProof

section SOConnected

open Matrix in
private lemma skew_dotProduct_self_zero {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ)
    (hX : X.transpose = -X) (v : Fin m → ℝ) :
    v ⬝ᵥ (X *ᵥ v) = 0 := by
  have h1 : v ⬝ᵥ (X *ᵥ v) = (v ᵥ* X) ⬝ᵥ v :=
    dotProduct_mulVec v X v
  have h2 : v ᵥ* X = X.transpose *ᵥ v := by
    rw [← vecMul_transpose]; simp [Matrix.transpose_transpose]
  rw [h2, hX, neg_mulVec] at h1
  simp only [neg_dotProduct, dotProduct_comm (X *ᵥ v) v] at h1
  linarith

open Matrix in
private lemma skew_add_smul_injective {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ)
    (hX : X.transpose = -X) (t : ℝ)
    (v : Fin m → ℝ) (hv : (1 + t • X).mulVec v = 0) : v = 0 := by
  have h1 : v ⬝ᵥ ((1 + t • X).mulVec v) = 0 := by
    rw [hv]; exact dotProduct_zero v
  rw [add_mulVec, one_mulVec, dotProduct_add] at h1
  have hsm : (t • X).mulVec v = t • (X.mulVec v) := by
    ext i; simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply,
      Finset.mul_sum, mul_assoc]
  rw [hsm, dotProduct_smul, skew_dotProduct_self_zero X hX v, smul_zero, add_zero] at h1
  funext i
  have h4 : v i * v i ≤ v ⬝ᵥ v :=
    Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
  exact mul_self_eq_zero.mp (by linarith [mul_self_nonneg (v i)])

open Matrix in
private lemma isUnit_one_add_smul_skew {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ)
    (hX : X.transpose = -X) (t : ℝ) :
    IsUnit (1 + t • X : Matrix (Fin m) (Fin m) ℝ) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  have ⟨v, hv0, hvk⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  exact hv0 (skew_add_smul_injective X hX t v hvk)

private lemma exists_angle_of_unit_circle (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = c ∧ Real.sin θ = s := by
  have hc : c ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by nlinarith [sq_nonneg s], by nlinarith [sq_nonneg s]⟩
  by_cases hs : 0 ≤ s
  · exact ⟨Real.arccos c, Real.cos_arccos hc.1 hc.2,
      by rw [Real.sin_arccos, show 1 - c ^ 2 = s ^ 2 from by linarith]; exact Real.sqrt_sq hs⟩
  · push_neg at hs
    exact ⟨-(Real.arccos c), by simp [Real.cos_arccos hc.1 hc.2],
      by simp only [Real.sin_neg]
         rw [Real.sin_arccos, show 1 - c ^ 2 = s ^ 2 from by linarith,
             Real.sqrt_sq_eq_abs, abs_of_nonpos (le_of_lt hs), neg_neg]⟩

private instance soContinuousMul (n : ℕ) : ContinuousMul (SpecialOrthogonalGroup n) :=
  ⟨Continuous.subtype_mk (continuous_subtype_val.fst'.matrix_mul continuous_subtype_val.snd') _⟩

private instance soContinuousInv (n : ℕ) : ContinuousInv (SpecialOrthogonalGroup n) :=
  ⟨Continuous.subtype_mk continuous_subtype_val.matrix_transpose _⟩

private lemma joined_one_mul {n : ℕ} {a b : SpecialOrthogonalGroup n}
    (ha : Joined 1 a) (hb : Joined 1 b) : Joined 1 (a * b) := by
  have := ha.mul hb; rwa [mul_one] at this

private lemma joined_one_inv {n : ℕ} {a : SpecialOrthogonalGroup n}
    (ha : Joined 1 a) : Joined 1 a⁻¹ := by
  have := ha.inv; rwa [inv_one] at this

private def blockEmbedMatrix {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Fin.cons (Fin.cons 1 (fun _ => 0))
    (fun i => Fin.cons 0 (fun j => B i j))

@[simp]
private lemma blockEmbedMatrix_zero_zero {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    blockEmbedMatrix B 0 0 = 1 := by simp [blockEmbedMatrix]

@[simp]
private lemma blockEmbedMatrix_zero_succ {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) :
    blockEmbedMatrix B 0 j.succ = 0 := by simp [blockEmbedMatrix]

@[simp]
private lemma blockEmbedMatrix_succ_zero {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    blockEmbedMatrix B i.succ 0 = 0 := by simp [blockEmbedMatrix]

@[simp]
private lemma blockEmbedMatrix_succ_succ {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    blockEmbedMatrix B i.succ j.succ = B i j := by simp [blockEmbedMatrix]

private lemma blockEmbedMatrix_one {m : ℕ} :
    blockEmbedMatrix (1 : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp
  · simp [Matrix.one_apply, Ne.symm (Fin.succ_ne_zero j')]
  · simp [Matrix.one_apply, Fin.succ_ne_zero i']
  · simp [Matrix.one_apply, Fin.succ_inj]

private lemma blockEmbedMatrix_mul {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    blockEmbedMatrix (A * B) = blockEmbedMatrix A * blockEmbedMatrix B := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
    simp only [blockEmbedMatrix_zero_zero, blockEmbedMatrix_zero_succ,
      blockEmbedMatrix_succ_zero, blockEmbedMatrix_succ_succ, Matrix.mul_apply]
  ·
    conv_rhs => rw [Fin.sum_univ_succ]
    simp [Fin.sum_univ_succ]
  ·
    conv_rhs => rw [Fin.sum_univ_succ]
    simp [Fin.sum_univ_succ]
  ·
    conv_rhs => rw [Fin.sum_univ_succ]
    simp [Fin.sum_univ_succ]
  ·
    conv_rhs => rw [Fin.sum_univ_succ]
    simp [Fin.sum_univ_succ]

private lemma blockEmbedMatrix_transpose {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    (blockEmbedMatrix B).transpose = blockEmbedMatrix B.transpose := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
    simp [Matrix.transpose_apply]

private lemma blockEmbedMatrix_orthogonal {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    (hB : B * B.transpose = 1) :
    blockEmbedMatrix B * (blockEmbedMatrix B).transpose = 1 := by
  rw [blockEmbedMatrix_transpose, ← blockEmbedMatrix_mul, hB, blockEmbedMatrix_one]

section
set_option maxHeartbeats 800000
private lemma blockEmbedMatrix_det {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    (blockEmbedMatrix B).det = B.det := by
  rw [Matrix.det_succ_row_zero]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, blockEmbedMatrix_zero_zero]
  have hrest : (∑ j : Fin m, (-1) ^ (j.succ : Fin (m + 1)).val *
      blockEmbedMatrix B 0 j.succ *
      ((blockEmbedMatrix B).submatrix Fin.succ j.succ.succAbove).det) = 0 :=
    Finset.sum_eq_zero (fun j _ => by simp [blockEmbedMatrix_zero_succ])
  rw [hrest, add_zero]; congr 1
end

private def blockEmbedSO {m : ℕ} (B : SpecialOrthogonalGroup m) :
    SpecialOrthogonalGroup (m + 1) :=
  ⟨blockEmbedMatrix B.val,
   blockEmbedMatrix_orthogonal B.val B.prop.1,
   by rw [blockEmbedMatrix_det]; exact B.prop.2⟩

private lemma blockEmbedSO_one {m : ℕ} :
    blockEmbedSO (⟨1, by simp [Matrix.transpose_one], by simp⟩ : SpecialOrthogonalGroup m) =
    ⟨1, by simp [Matrix.transpose_one], by simp⟩ := by
  apply Subtype.ext; exact blockEmbedMatrix_one

private lemma blockEmbedSO_continuous {m : ℕ} :
    Continuous (blockEmbedSO : SpecialOrthogonalGroup m → SpecialOrthogonalGroup (m + 1)) := by
  apply Continuous.subtype_mk
  apply continuous_matrix; intro i j
  show Continuous (fun B : SpecialOrthogonalGroup m => (blockEmbedMatrix B.val) i j)
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp only [blockEmbedMatrix_zero_zero]; exact continuous_const
  · simp only [blockEmbedMatrix_zero_succ]; exact continuous_const
  · simp only [blockEmbedMatrix_succ_zero]; exact continuous_const
  · simp only [blockEmbedMatrix_succ_succ]
    exact continuous_subtype_val.matrix_elem i' j'

private lemma blockEmbedSO_joined {m : ℕ} {B : SpecialOrthogonalGroup m}
    (hB : Joined (⟨1, by simp [Matrix.transpose_one], by simp⟩ : SpecialOrthogonalGroup m) B) :
    Joined (⟨1, by simp [Matrix.transpose_one], by simp⟩ : SpecialOrthogonalGroup (m + 1))
           (blockEmbedSO B) := by
  obtain ⟨p⟩ := hB
  rw [← blockEmbedSO_one]
  exact ⟨p.map blockEmbedSO_continuous⟩

private lemma first_col_implies_first_row {m : ℕ} (C : SpecialOrthogonalGroup (m + 1))
    (hcol : ∀ i : Fin (m + 1), C.val i 0 = if i = 0 then 1 else 0) :
    ∀ j : Fin (m + 1), C.val 0 j = if j = 0 then 1 else 0 := by
  intro j
  have hTOC : C.val.transpose * C.val = 1 := mul_eq_one_comm.mp C.prop.1
  have h0j := congr_fun (congr_fun hTOC 0) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h0j
  have hsum : (∑ x, C.val x 0 * C.val x j) = C.val 0 j := by
    rw [Fin.sum_univ_succ]
    simp only [hcol, ite_true, one_mul]
    convert add_zero _
    apply Finset.sum_eq_zero; intro k _
    simp [hcol, Fin.succ_ne_zero]
  rw [hsum] at h0j
  rw [h0j]; simp only [eq_comm]

private lemma first_col_e0_eq_blockEmbed {m : ℕ} (C : SpecialOrthogonalGroup (m + 1))
    (hcol : ∀ i : Fin (m + 1), C.val i 0 = if i = 0 then 1 else 0) :
    ∃ B : SpecialOrthogonalGroup m, C = blockEmbedSO B := by
  have hrow := first_col_implies_first_row C hcol
  set B : Matrix (Fin m) (Fin m) ℝ := fun i j => C.val i.succ j.succ
  have hBorth : B * B.transpose = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, B, Matrix.one_apply]
    have hOT : C.val * C.val.transpose = 1 := C.prop.1
    have := congr_fun (congr_fun hOT i.succ) j.succ
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at this
    rw [Fin.sum_univ_succ] at this
    simp only [hcol, Fin.succ_ne_zero, ite_false, zero_mul, zero_add] at this
    convert this using 1 <;> first | rfl | simp [Fin.succ_inj]
  have hBdet : B.det = 1 := by
    have hCeq : C.val = blockEmbedMatrix B := by
      ext i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [hrow]
      · simp [hrow, Fin.succ_ne_zero]
      · simp [hcol, Fin.succ_ne_zero]
      · rfl
    have := C.prop.2; rw [hCeq, blockEmbedMatrix_det] at this; exact this
  exact ⟨⟨B, hBorth, hBdet⟩,
    Subtype.ext (by
      ext i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [blockEmbedSO, hrow]
      · simp [blockEmbedSO, hrow, Fin.succ_ne_zero]
      · simp [blockEmbedSO, hcol, Fin.succ_ne_zero]
      · rfl)⟩

private lemma givens_zero_entry (a b : ℝ) (hab : 0 < a ^ 2 + b ^ 2) :
    ∃ θ : ℝ, Real.cos θ * a + Real.sin θ * b = Real.sqrt (a ^ 2 + b ^ 2) ∧
             -(Real.sin θ) * a + Real.cos θ * b = 0 := by
  set r := Real.sqrt (a ^ 2 + b ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos_of_pos hab
  have hr_sq : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (le_of_lt hab)
  have hunit : (a / r) ^ 2 + (b / r) ^ 2 = 1 := by
    field_simp; linarith [hr_sq]
  obtain ⟨θ, hcos, hsin⟩ := exists_angle_of_unit_circle (a / r) (b / r) hunit
  exact ⟨θ,
    by rw [hcos, hsin]; field_simp; linarith [hr_sq],
    by rw [hcos, hsin]; ring⟩

section
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

private lemma givens_mul_entry_00 {m : ℕ} (k : Fin (m + 1)) (hk : (0 : Fin (m + 1)) ≠ k)
    (θ : ℝ) (C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    (givensRotation 0 k θ * C) 0 0 = Real.cos θ * C 0 0 - Real.sin θ * C k 0 := by
  simp only [Matrix.mul_apply]
  rw [finsum_pair hk (fun j => givensRotation (0 : Fin (m + 1)) k θ 0 j * C j 0)
    (fun j hj0 hjk => by
      have : givensRotation (0 : Fin (m + 1)) k θ 0 j = 0 := by
        unfold givensRotation; simp [hj0, hjk, hk, Ne.symm hk, Ne.symm hj0, Ne.symm hjk]
      simp [this])]
  unfold givensRotation; simp [hk, Ne.symm hk]; ring

private lemma givens_mul_entry_k0 {m : ℕ} (k : Fin (m + 1)) (hk : (0 : Fin (m + 1)) ≠ k)
    (θ : ℝ) (C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    (givensRotation 0 k θ * C) k 0 = Real.sin θ * C 0 0 + Real.cos θ * C k 0 := by
  simp only [Matrix.mul_apply]
  rw [finsum_pair hk (fun j => givensRotation (0 : Fin (m + 1)) k θ k j * C j 0)
    (fun j hj0 hjk => by
      have : givensRotation (0 : Fin (m + 1)) k θ k j = 0 := by
        unfold givensRotation; simp [hj0, hjk, hk, Ne.symm hk, Ne.symm hj0, Ne.symm hjk]
      simp [this])]
  unfold givensRotation; simp [hk, Ne.symm hk]

private lemma givens_mul_preserves_col0 {m : ℕ} (k : Fin (m + 1))
    (_hk : (0 : Fin (m + 1)) ≠ k)
    (θ : ℝ) (C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (i : Fin (m + 1))
    (hi0 : i ≠ 0) (hik : i ≠ k) :
    (givensRotation 0 k θ * C) i 0 = C i 0 := by
  simp only [Matrix.mul_apply]
  have hG : ∀ j, j ≠ i → givensRotation (0 : Fin (m + 1)) k θ i j * C j 0 = 0 := by
    intro j hji; unfold givensRotation; simp [hi0, hik, hji, Ne.symm hji]
  have hGi : givensRotation (0 : Fin (m + 1)) k θ i i = 1 := by
    unfold givensRotation; simp [hi0, hik]
  rw [Finset.sum_eq_single i (fun j _ hji => hG j hji)
    (fun h => absurd (Finset.mem_univ i) h)]
  simp [hGi]

end

private lemma so_joined_all :
    ∀ n : ℕ, ∀ C : SpecialOrthogonalGroup n,
      Joined (⟨1, by simp [Matrix.transpose_one], by simp⟩ : SpecialOrthogonalGroup n) C := by
  intro n
  suffices key : ∀ k : ℕ, ∀ C : SpecialOrthogonalGroup k,
      Joined (⟨1, by simp [Matrix.transpose_one], by simp⟩ : SpecialOrthogonalGroup k) C from
    fun C => key n C
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
  intro C
  match k with
  | 0 =>
    have : C = ⟨1, by simp [Matrix.transpose_one], by simp⟩ := by
      apply Subtype.ext; ext i; exact Fin.elim0 i
    rw [this]
  | 1 =>
    have hC : C = ⟨1, by simp [Matrix.transpose_one], by simp⟩ := by
      apply Subtype.ext; ext i j; fin_cases i; fin_cases j
      have := C.prop.2; simp at this; exact this
    rw [hC]
  | 2 =>
    set c := C.val 0 0 with hc_def
    set s := C.val 1 0 with hs_def
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      have hOT : C.val.transpose * C.val = 1 := mul_eq_one_comm.mp C.prop.1
      have h00 := congr_fun (congr_fun hOT 0) (0 : Fin 2)
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
        ite_true, Fin.sum_univ_two] at h00
      nlinarith [sq_nonneg c, sq_nonneg s]
    obtain ⟨θ, hcos, hsin⟩ := exists_angle_of_unit_circle c s hcs
    have h_orth : c * C.val 0 1 + s * C.val 1 1 = 0 := by
      have hOT : C.val.transpose * C.val = 1 := mul_eq_one_comm.mp C.prop.1
      have h01 := congr_fun (congr_fun hOT 0) (1 : Fin 2)
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
        Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one] at h01
      norm_num at h01
      linarith
    have h_det : c * C.val 1 1 - C.val 0 1 * s = 1 := by
      have := C.prop.2; simp only [Matrix.det_fin_two] at this; linarith
    have h01 : C.val 0 1 = -(Real.sin θ) := by
      have hA : c * (c * C.val 0 1 + s * C.val 1 1) = 0 := by rw [h_orth]; ring
      have hB : s * (c * C.val 1 1 - C.val 0 1 * s) = s := by rw [h_det]; ring
      have : (c ^ 2 + s ^ 2) * C.val 0 1 = -s := by ring_nf; ring_nf at hA hB; linarith
      rw [hcs, one_mul] at this; rw [this, hsin]
    have h11 : C.val 1 1 = Real.cos θ := by
      have hA : s * (c * C.val 0 1 + s * C.val 1 1) = 0 := by rw [h_orth]; ring
      have hB : c * (c * C.val 1 1 - C.val 0 1 * s) = c := by rw [h_det]; ring
      have : (c ^ 2 + s ^ 2) * C.val 1 1 = c := by ring_nf; ring_nf at hA hB; linarith
      rw [hcs, one_mul] at this; rw [this, hcos]
    have hCeq : C.val = givensRotation 0 1 θ := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [givensRotation, c, s, hcos, hsin, h01, h11]
    have hpq : (0 : Fin 2) ≠ 1 := by omega
    rw [show C = givensRotationSO 0 1 hpq θ from Subtype.ext hCeq]
    exact ⟨givensPath 0 1 hpq θ⟩
  | (n + 3) =>
    suffices hcol_elim : ∀ D : SpecialOrthogonalGroup (n + 3),
        ∃ G : SpecialOrthogonalGroup (n + 3),
          Joined (⟨1, by simp [Matrix.transpose_one], by simp⟩) G ∧
          (∀ i : Fin (n + 3), (G * D).val i 0 = if i = 0 then 1 else 0) by
      obtain ⟨G, hGJ, hGcol⟩ := hcol_elim C
      obtain ⟨B, hGCeq⟩ := first_col_e0_eq_blockEmbed (G * C) hGcol
      have hBJ := ih (n + 2) (by omega) B
      rw [show C = G⁻¹ * (G * C) from by rw [inv_mul_cancel_left], hGCeq]
      exact joined_one_mul (joined_one_inv hGJ) (blockEmbedSO_joined hBJ)
    intro D
    have hsub : ∀ j : ℕ, j ≤ n + 2 →
        ∃ G : SpecialOrthogonalGroup (n + 3),
          Joined (⟨1, by simp [Matrix.transpose_one], by simp⟩) G ∧
          (∀ i : Fin (n + 3), 1 ≤ i.val → i.val ≤ j → (G * D).val i 0 = 0) ∧
          0 ≤ (G * D).val 0 0 := by
      intro j
      induction j with
      | zero =>
        intro _
        by_cases h0 : 0 ≤ D.val 0 0
        · exact ⟨1, Joined.refl _, fun _ h1 h2 => absurd h2 (by omega), by simpa⟩
        · push_neg at h0
          have h01 : (0 : Fin (n + 3)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
          set Gflip := givensRotationSO 0 ⟨1, by omega⟩ h01 Real.pi
          have hflipJ : Joined (⟨1, by simp [Matrix.transpose_one], by simp⟩) Gflip :=
            ⟨givensPath 0 ⟨1, by omega⟩ h01 Real.pi⟩
          refine ⟨Gflip, hflipJ, fun _ h1 h2 => absurd h2 (by omega), ?_⟩
          have hval : (Gflip * D).val 0 0 =
              (givensRotation (0 : Fin (n + 3)) ⟨1, by omega⟩ Real.pi * D.val) 0 0 := rfl
          rw [hval, givens_mul_entry_00 ⟨1, by omega⟩ h01 Real.pi D.val]
          simp only [Real.cos_pi, Real.sin_pi]; linarith
      | succ j' ihj =>
        intro hj
        obtain ⟨G', hG'J, hG'zero, hG'pos⟩ := ihj (by omega)
        set idx : Fin (n + 3) := ⟨j' + 1, by omega⟩
        set a := (G' * D).val 0 0
        set b := (G' * D).val idx 0
        by_cases hb : b = 0
        · exact ⟨G', hG'J, fun i h1 hi => by
            rcases Nat.eq_or_lt_of_le hi with heq | hlt
            · have : i = idx := Fin.ext heq; subst this; exact hb
            · exact hG'zero i h1 (by omega), hG'pos⟩
        ·
          have hab : 0 < a ^ 2 + b ^ 2 := by positivity
          obtain ⟨θ, hcos_eq, hsin_eq⟩ := givens_zero_entry a b hab
          have h0idx : (0 : Fin (n + 3)) ≠ idx := by simp [idx]
          set Gk := givensRotationSO 0 idx h0idx (-θ)
          have hGkJ : Joined (⟨1, by simp [Matrix.transpose_one], by simp⟩) Gk :=
            ⟨givensPath 0 idx h0idx (-θ)⟩
          have hGk_mul : (Gk * G' * D).val = Gk.val * (G' * D).val :=
            Matrix.mul_assoc Gk.val G'.val D.val
          refine ⟨Gk * G', joined_one_mul hGkJ hG'J, fun i h1 hi => ?_, ?_⟩
          ·
            change (Gk * G' * D).val i 0 = 0
            rw [hGk_mul]
            change (givensRotation 0 idx (-θ) * (G' * D).val) i 0 = 0
            rcases Nat.eq_or_lt_of_le hi with heq | hlt
            ·
              have : i = idx := Fin.ext heq; subst this
              rw [givens_mul_entry_k0 idx h0idx (-θ) (G' * D).val]
              simp only [Real.sin_neg, Real.cos_neg, neg_mul]; linarith
            ·
              have hi0' : i ≠ (0 : Fin (n + 3)) := by
                intro h; subst h; simp at h1
              have hiidx : i ≠ idx := by
                intro h; subst h; exact absurd hlt (Nat.not_lt.mpr (Nat.le_refl _))
              rw [givens_mul_preserves_col0 idx h0idx (-θ) (G' * D).val i hi0' hiidx]
              exact hG'zero i h1 (Nat.le_of_lt_succ hlt)
          ·
            change 0 ≤ (Gk * G' * D).val 0 0
            rw [hGk_mul]
            change 0 ≤ (givensRotation 0 idx (-θ) * (G' * D).val) 0 0
            rw [givens_mul_entry_00 idx h0idx (-θ) (G' * D).val]
            simp only [Real.cos_neg, Real.sin_neg, neg_neg, neg_mul, sub_neg_eq_add]
            rw [hcos_eq]; exact Real.sqrt_nonneg _
    obtain ⟨G, hGJ, hGzero, hGpos⟩ := hsub (n + 2) (le_refl _)
    refine ⟨G, hGJ, fun i => ?_⟩
    split_ifs with hi
    ·
      subst hi
      have hOT : (G * D).val.transpose * (G * D).val = 1 :=
        mul_eq_one_comm.mp (G * D).prop.1
      have h00 := congr_fun (congr_fun hOT 0) 0
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ite_true] at h00
      rw [Fin.sum_univ_succ] at h00
      have hrest : ∀ k : Fin (n + 2),
          (G * D).val k.succ 0 * (G * D).val k.succ 0 = 0 := by
        intro k
        have h1 : (1 : ℕ) ≤ (k.succ : Fin (n + 3)).val := by simp [Fin.val_succ]
        have h2 : (k.succ : Fin (n + 3)).val ≤ n + 2 := by
          simp [Fin.val_succ]; exact Nat.lt_succ_iff.mp k.isLt
        simp [hGzero k.succ h1 h2]
      simp only [Finset.sum_eq_zero (fun k _ => hrest k), add_zero] at h00
      nlinarith [sq_nonneg ((G * D).val 0 0)]
    ·
      have h1 : (1 : ℕ) ≤ i.val := Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_of_ne hi)
      have h2 : i.val ≤ n + 2 := by exact Nat.le_of_lt_succ i.isLt
      exact hGzero i h1 h2

private theorem so_connected (n : ℕ) (_hn : 1 ≤ n) :
    ConnectedSpace (SpecialOrthogonalGroup n) := by
  suffices PathConnectedSpace (SpecialOrthogonalGroup n) from
    PathConnectedSpace.connectedSpace
  constructor
  · exact ⟨⟨1, by simp [Matrix.transpose_one], by simp⟩⟩
  · intro A B
    exact (so_joined_all n A).symm.trans (so_joined_all n B)

end SOConnected

section SO3Simplicity

private lemma so3_det_sub_one_eq_zero (R : SpecialOrthogonalGroup 3) :
    (R.val - 1).det = 0 := by
  have hort : R.val * R.val.transpose = 1 := R.prop.1
  have hdet : R.val.det = 1 := R.prop.2
  have hort' : R.val.transpose * R.val = 1 :=
    mul_eq_one_comm.mp hort
  have step1 : (R.val - 1).det = (1 - R.val.transpose).det := by
    have h : R.val.transpose.det * (R.val - 1).det =
        (1 - R.val.transpose).det := by
      rw [← Matrix.det_mul]; congr 1
      rw [Matrix.mul_sub, Matrix.mul_one, hort']
    have hdetT : R.val.transpose.det = 1 :=
      (Matrix.det_transpose _).trans hdet
    rw [hdetT, one_mul] at h; exact h
  have step2 : (1 - R.val.transpose).det = (1 - R.val).det := by
    have : (1 : Matrix (Fin 3) (Fin 3) ℝ) - R.val.transpose =
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) - R.val).transpose := by
      simp [Matrix.transpose_sub, Matrix.transpose_one]
    rw [this, Matrix.det_transpose]
  have step3 : (1 - R.val).det = -(R.val - 1).det := by
    have : (1 : Matrix (Fin 3) (Fin 3) ℝ) - R.val =
        (-1 : ℝ) • (R.val - 1) := by
      ext i j; simp [Matrix.smul_apply, Matrix.sub_apply,
        Matrix.one_apply, mul_comm]
    rw [this, Matrix.det_smul, Fintype.card_fin]; norm_num
  linarith [step1, step2, step3]

private def givensRotation12 (θ : ℝ) : SpecialOrthogonalGroup 3 :=
  givensRotationSO (0 : Fin 3) (1 : Fin 3) (by decide) θ

private lemma so3_trace_conj (R g : SpecialOrthogonalGroup 3) :
    Matrix.trace (g * R * g⁻¹).val = Matrix.trace R.val := by
  have hinv : (g⁻¹ : SpecialOrthogonalGroup 3).val =
      g.val.transpose := by
    show star g.val = g.val.transpose
    exact Matrix.conjTranspose_eq_transpose_of_trivial g.val
  change Matrix.trace (g.val * R.val * (g⁻¹).val) =
    Matrix.trace R.val
  rw [hinv]
  rw [Matrix.trace_mul_comm]
  rw [← Matrix.mul_assoc, mul_eq_one_comm.mp g.prop.1,
    Matrix.one_mul]

private lemma so3_trace_givens12 (θ : ℝ) :
    Matrix.trace (givensRotation12 θ).val = 1 + 2 * Real.cos θ := by
  show Matrix.trace (givensRotation (0 : Fin 3) (1 : Fin 3) θ) = 1 + 2 * Real.cos θ
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]
  have h0 : givensRotation (0 : Fin 3) (1 : Fin 3) θ 0 0 = Real.cos θ := by
    simp [givensRotation]
  have h1 : givensRotation (0 : Fin 3) (1 : Fin 3) θ 1 1 = Real.cos θ := by
    simp [givensRotation]
  have h2 : givensRotation (0 : Fin 3) (1 : Fin 3) θ 2 2 = 1 := by
    simp [givensRotation]
  rw [h0, h1, h2]; ring

private def piRotX : SpecialOrthogonalGroup 3 :=
  givensRotationSO (1 : Fin 3) (2 : Fin 3) (by decide) Real.pi

private def piRotZ : SpecialOrthogonalGroup 3 :=
  givensRotation12 Real.pi

private lemma adjugate_eq_transpose_of_so' {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hort : M * M.transpose = 1) (hdet : M.det = 1) :
    M.adjugate = M.transpose := by
  have h1 : M * M.adjugate = 1 := by rw [Matrix.mul_adjugate, hdet, one_smul]
  have hort' : M.transpose * M = 1 :=
    (mul_eq_one_comm (M := Matrix (Fin n) (Fin n) ℝ)).mp hort
  calc M.adjugate
    _ = 1 * M.adjugate := by rw [Matrix.one_mul]
    _ = (M.transpose * M) * M.adjugate := by rw [hort']
    _ = M.transpose * (M * M.adjugate) := by rw [Matrix.mul_assoc]
    _ = M.transpose * 1 := by rw [h1]
    _ = M.transpose := by rw [Matrix.mul_one]

private lemma sum_sq_zero_implies_all_zero' {ι : Type*} [Fintype ι]
    (f : ι → ℝ) (h : ∑ i, f i ^ 2 = 0) : ∀ i, f i = 0 := by
  intro i
  have hi : f i ^ 2 ≤ ∑ j, f j ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (f j)) (Finset.mem_univ i)
  have : f i ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.mp this

set_option maxHeartbeats 800000 in
private lemma so3_trace_neg1_sq_eq_one (R : SpecialOrthogonalGroup 3)
    (htr : Matrix.trace R.val = -1) :
    R.val * R.val = 1 := by
  set M := R.val with hM_def
  have hort : M * M.transpose = 1 := R.prop.1
  have hdet : M.det = 1 := R.prop.2
  suffices hsymm : M = M.transpose by
    rw [show M * M = M * M.transpose from by rw [← hsymm]]; exact hort
  have hadj := adjugate_eq_transpose_of_so' M hort hdet
  have htr_adj : Matrix.trace M.adjugate = -1 := by
    rw [hadj, Matrix.trace_transpose, htr]
  have newton : Matrix.trace (M * M) =
      Matrix.trace M ^ 2 - 2 * Matrix.trace M.adjugate := by
    have hadj3 := Matrix.adjugate_fin_three M
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three]
    have ha00 : M.adjugate 0 0 = M 1 1 * M 2 2 - M 1 2 * M 2 1 := by rw [hadj3]; simp
    have ha11 : M.adjugate 1 1 = M 0 0 * M 2 2 - M 0 2 * M 2 0 := by rw [hadj3]; simp
    have ha22 : M.adjugate 2 2 = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by rw [hadj3]; simp
    rw [ha00, ha11, ha22]; ring
  have htr_sq : Matrix.trace (M * M) = 3 := by rw [newton, htr, htr_adj]; ring
  have hfrob_sq : ∑ i : Fin 3, ∑ j : Fin 3, M i j ^ 2 = 3 := by
    have : ∀ i : Fin 3, (∑ j : Fin 3, M i j ^ 2 : ℝ) = 1 := by
      intro i
      have h := congr_fun (congr_fun hort i) i
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ite_true] at h
      convert h using 1; congr 1; ext j; ring
    simp only [Fin.sum_univ_three] at this ⊢; linarith [this 0, this 1, this 2]
  have hfrob_diff : ∑ i : Fin 3, ∑ j : Fin 3, (M i j - M j i) ^ 2 = 0 := by
    have hexp : ∑ i : Fin 3, ∑ j : Fin 3, (M i j - M j i) ^ 2 =
        2 * (∑ i, ∑ j, M i j ^ 2) - 2 * Matrix.trace (M * M) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three]; ring
    rw [hexp, hfrob_sq, htr_sq]; ring
  ext i j; simp only [Matrix.transpose_apply]
  have hnn : ∀ i' : Fin 3, 0 ≤ ∑ j' : Fin 3, (M i' j' - M j' i') ^ 2 :=
    fun i' => Finset.sum_nonneg fun k _ => sq_nonneg _
  have h3 : ∑ j' : Fin 3, (M i j' - M j' i) ^ 2 = 0 := by
    have h_le := Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ i)
    linarith [hnn i]
  exact sub_eq_zero.mp (sum_sq_zero_implies_all_zero' _ h3 j)

private lemma so3_trace_neg1_symmetric (R : SpecialOrthogonalGroup 3)
    (htr : Matrix.trace R.val = -1) :
    R.val = R.val.transpose := by
  set M := R.val with hM_def
  have hort : M * M.transpose = 1 := R.prop.1
  have hdet : M.det = 1 := R.prop.2
  have hadj := adjugate_eq_transpose_of_so' M hort hdet
  have htr_adj : Matrix.trace M.adjugate = -1 := by
    rw [hadj, Matrix.trace_transpose, htr]
  have newton : Matrix.trace (M * M) =
      Matrix.trace M ^ 2 - 2 * Matrix.trace M.adjugate := by
    have hadj3 := Matrix.adjugate_fin_three M
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three]
    have ha00 : M.adjugate 0 0 = M 1 1 * M 2 2 - M 1 2 * M 2 1 := by rw [hadj3]; simp
    have ha11 : M.adjugate 1 1 = M 0 0 * M 2 2 - M 0 2 * M 2 0 := by rw [hadj3]; simp
    have ha22 : M.adjugate 2 2 = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by rw [hadj3]; simp
    rw [ha00, ha11, ha22]; ring
  have htr_sq : Matrix.trace (M * M) = 3 := by rw [newton, htr, htr_adj]; ring
  have hfrob_sq : ∑ i : Fin 3, ∑ j : Fin 3, M i j ^ 2 = 3 := by
    have : ∀ i : Fin 3, (∑ j : Fin 3, M i j ^ 2 : ℝ) = 1 := by
      intro i
      have h := congr_fun (congr_fun hort i) i
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ite_true] at h
      convert h using 1; congr 1; ext j; ring
    simp only [Fin.sum_univ_three] at this ⊢; linarith [this 0, this 1, this 2]
  have hfrob_diff : ∑ i : Fin 3, ∑ j : Fin 3, (M i j - M j i) ^ 2 = 0 := by
    have hexp : ∑ i : Fin 3, ∑ j : Fin 3, (M i j - M j i) ^ 2 =
        2 * (∑ i, ∑ j, M i j ^ 2) - 2 * Matrix.trace (M * M) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three]; ring
    rw [hexp, hfrob_sq, htr_sq]; ring
  ext i j; simp only [Matrix.transpose_apply]
  have hnn : ∀ i' : Fin 3, 0 ≤ ∑ j' : Fin 3, (M i' j' - M j' i') ^ 2 :=
    fun i' => Finset.sum_nonneg fun k _ => sq_nonneg _
  have h3 : ∑ j' : Fin 3, (M i j' - M j' i) ^ 2 = 0 := by
    have h_le := Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ i)
    linarith [hnn i]
  exact sub_eq_zero.mp (sum_sq_zero_implies_all_zero' _ h3 j)

private lemma so3_trace_neg1_isHermitian (R : SpecialOrthogonalGroup 3)
    (htr : Matrix.trace R.val = -1) :
    R.val.IsHermitian := by
  show R.val.conjTranspose = R.val
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (so3_trace_neg1_symmetric R htr).symm

set_option maxHeartbeats 1200000 in
private lemma so3_pi_rotations_conjugate (R S : SpecialOrthogonalGroup 3)
    (hR : Matrix.trace R.val = -1) (hS : Matrix.trace S.val = -1) :
    ∃ g : SpecialOrthogonalGroup 3, g * R * g⁻¹ = S := by
  have hR_inv := so3_trace_neg1_sq_eq_one R hR
  have hS_inv := so3_trace_neg1_sq_eq_one S hS
  have hR_symm := so3_trace_neg1_symmetric R hR
  have hS_symm := so3_trace_neg1_symmetric S hS
  suffices h : ∀ M : SpecialOrthogonalGroup 3, Matrix.trace M.val = -1 →
      ∃ g : SpecialOrthogonalGroup 3, g * M * g⁻¹ = piRotX by
    obtain ⟨gR, hgR⟩ := h R hR
    obtain ⟨gS, hgS⟩ := h S hS
    refine ⟨gS⁻¹ * gR, ?_⟩
    have : gR * R * gR⁻¹ = piRotX := hgR
    have : gS * S * gS⁻¹ = piRotX := hgS
    rw [show (gS⁻¹ * gR)⁻¹ = gR⁻¹ * gS from by group]
    rw [show gS⁻¹ * gR * R * (gR⁻¹ * gS) =
        gS⁻¹ * (gR * R * gR⁻¹) * gS from by group]
    rw [hgR, show gS⁻¹ * piRotX * gS = gS⁻¹ * (gS * S * gS⁻¹) * gS from by rw [hgS]]
    group
  intro M hM
  have hM_inv := so3_trace_neg1_sq_eq_one M hM
  have hM_symm := so3_trace_neg1_symmetric M hM
  have hM_herm := so3_trace_neg1_isHermitian M hM
  have hev_pm1 : ∀ i : Fin 3,
      hM_herm.eigenvalues i = 1 ∨ hM_herm.eigenvalues i = -1 := by
    intro i
    set ei := hM_herm.eigenvalues i
    set vi : Fin 3 → ℝ := ⇑(hM_herm.eigenvectorBasis i)
    have hne : vi ≠ 0 := by
      intro h
      exact hM_herm.eigenvectorBasis.orthonormal.ne_zero i
        (show hM_herm.eigenvectorBasis i = 0 from by ext k; exact congr_fun h k)
    have hev : M.val.mulVec vi = ei • vi := hM_herm.mulVec_eigenvectorBasis i
    have hev2 : M.val.mulVec (M.val.mulVec vi) = (ei * ei) • vi := by
      rw [hev, Matrix.mulVec_smul, hev, smul_smul]
    have hev_id : M.val.mulVec (M.val.mulVec vi) = vi := by
      rw [Matrix.mulVec_mulVec, hM_inv, Matrix.one_mulVec]
    have hsq : ei * ei = 1 := by
      have : (ei * ei - 1) • vi = 0 := by
        rw [sub_smul, one_smul, sub_eq_zero, ← hev2, hev_id]
      exact sub_eq_zero.mp (smul_eq_zero.mp this |>.resolve_right hne)
    exact sq_eq_one_iff.mp (by rw [sq]; exact hsq)
  have hsum : ∑ i : Fin 3, hM_herm.eigenvalues i = -1 := by
    have h := hM_herm.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id] at h
    linarith [hM]
  have hprod : ∏ i : Fin 3, hM_herm.eigenvalues i = 1 := by
    have h := hM_herm.det_eq_prod_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id] at h
    linarith [M.prop.2]
  set a := hM_herm.eigenvalues 0
  set b := hM_herm.eigenvalues 1
  set c := hM_herm.eigenvalues 2
  have ha := hev_pm1 0; have hb := hev_pm1 1; have hc := hev_pm1 2
  have habcsum : a + b + c = -1 := by
    have := hsum; simp [Fin.sum_univ_three] at this; linarith
  have habcprod : a * b * c = 1 := by
    have := hprod; simp [Fin.prod_univ_three] at this; linarith

  set MI := M.val + (1 : Matrix (Fin 3) (Fin 3) ℝ)
  have hMI_ne : MI ≠ 0 := by
    intro heq
    have h1 : Matrix.trace MI = 2 := by
      show Matrix.trace (M.val + 1) = 2
      rw [Matrix.trace_add, hM, Matrix.trace_one]; norm_num
    rw [heq] at h1; simp [Matrix.trace] at h1
  have hMI_ev : ∀ v, M.val.mulVec (MI.mulVec v) = MI.mulVec v := by
    intro v
    show M.val.mulVec ((M.val + 1).mulVec v) = (M.val + 1).mulVec v
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, hM_inv, Matrix.one_mulVec, add_comm]
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin 3, MI.mulVec (Pi.single j 1) ≠ 0 := by
    by_contra hall; push_neg at hall; apply hMI_ne; ext i j
    have := congr_fun (hall j) i; rwa [Matrix.mulVec_single_one] at this
  set w := MI.mulVec (Pi.single j₀ 1)
  have hMw : M.val.mulVec w = w := hMI_ev _
  have hw_ne : w ≠ 0 := hj₀
  have hw_dot_pos : (0 : ℝ) < dotProduct w w := by
    simp only [dotProduct, Fin.sum_univ_three]
    have : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 > 0 := by
      by_contra h; push_neg at h
      have h0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
      have h1 : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
      have h2 : w 2 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
      exact hw_ne (funext fun i => by fin_cases i <;> assumption)
    nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
  have hw_sqrt_pos : (0 : ℝ) < Real.sqrt (dotProduct w w) :=
    Real.sqrt_pos_of_pos hw_dot_pos
  set u := (Real.sqrt (dotProduct w w))⁻¹ • w
  have hu_dot : dotProduct u u = 1 := by
    have hs_ne : Real.sqrt (dotProduct w w) ≠ 0 := ne_of_gt hw_sqrt_pos
    have hfactor : dotProduct ((Real.sqrt (dotProduct w w))⁻¹ • w)
        ((Real.sqrt (dotProduct w w))⁻¹ • w) =
      (Real.sqrt (dotProduct w w))⁻¹ ^ 2 * dotProduct w w := by
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [hfactor]
    have hsq : Real.sqrt (dotProduct w w) ^ 2 = dotProduct w w :=
      Real.sq_sqrt (le_of_lt hw_dot_pos)
    rw [show (Real.sqrt (dotProduct w w))⁻¹ ^ 2 * dotProduct w w =
      dotProduct w w / Real.sqrt (dotProduct w w) ^ 2 from by ring]
    rw [hsq, div_self (ne_of_gt hw_dot_pos)]
  have hMu : M.val.mulVec u = u := by
    show M.val.mulVec ((Real.sqrt (dotProduct w w))⁻¹ • w) =
      (Real.sqrt (dotProduct w w))⁻¹ • w
    rw [Matrix.mulVec_smul, hMw]

  suffices htrans : ∃ g : SpecialOrthogonalGroup 3,
      g.val.mulVec u = Pi.single (0 : Fin 3) 1 by
    obtain ⟨g, hgu⟩ := htrans; refine ⟨g, ?_⟩
    apply Subtype.ext
    change g.val * M.val * g.val.transpose = piRotX.val
    have hgTg : g.val.transpose * g.val = 1 := mul_eq_one_comm.mp g.prop.1
    have hgT_e1 : g.val.transpose.mulVec (Pi.single (0 : Fin 3) 1) = u := by
      have hinj : Function.Injective g.val.mulVec := by
        intro x y hxy
        have h1 := congr_arg g.val.transpose.mulVec hxy
        rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hgTg,
          Matrix.one_mulVec, Matrix.one_mulVec] at h1
      apply hinj
      rw [Matrix.mulVec_mulVec, g.prop.1, Matrix.one_mulVec, hgu]
    set B := g.val * M.val * g.val.transpose
    have hfix : B.mulVec (Pi.single (0 : Fin 3) 1) = Pi.single 0 1 := by
      show (g.val * M.val * g.val.transpose).mulVec (Pi.single 0 1) = Pi.single 0 1
      simp only [← Matrix.mulVec_mulVec]; rw [hgT_e1, hMu, hgu]
    have hBsymm : B = B.transpose := by
      show g.val * M.val * g.val.transpose =
        (g.val * M.val * g.val.transpose).transpose
      rw [show g.val * M.val * g.val.transpose =
        (g.val * M.val) * g.val.transpose from rfl,
        Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_mul, ← hM_symm, ← Matrix.mul_assoc]
    have hBsq : B * B = 1 := by
      show g.val * M.val * g.val.transpose *
        (g.val * M.val * g.val.transpose) = 1
      have : g.val * M.val * g.val.transpose *
          (g.val * M.val * g.val.transpose) =
          g.val * (M.val * (g.val.transpose * g.val) * M.val) *
          g.val.transpose := by simp only [Matrix.mul_assoc]
      rw [this, hgTg, Matrix.mul_one, hM_inv, Matrix.mul_one, g.prop.1]
    have hBtr : Matrix.trace B = -1 := by
      show Matrix.trace (g.val * M.val * g.val.transpose) = -1
      rw [show g.val * M.val * g.val.transpose =
        (g.val * M.val) * g.val.transpose from rfl,
        Matrix.trace_mul_comm, ← Matrix.mul_assoc, hgTg, Matrix.one_mul]
      exact hM
    have hB00 : B 0 0 = 1 := by
      have := congr_fun hfix (0 : Fin 3)
      simp [Matrix.mulVec, dotProduct, Pi.single, Fin.sum_univ_three] at this
      linarith
    have hB10 : B 1 0 = 0 := by
      have := congr_fun hfix (1 : Fin 3)
      simp [Matrix.mulVec, dotProduct, Pi.single, Fin.sum_univ_three] at this
      linarith
    have hB20 : B 2 0 = 0 := by
      have := congr_fun hfix (2 : Fin 3)
      simp [Matrix.mulVec, dotProduct, Pi.single, Fin.sum_univ_three] at this
      linarith
    have hB01 : B 0 1 = 0 := by
      have := congr_fun (congr_fun hBsymm 0) 1
      simp [Matrix.transpose_apply] at this; linarith [hB10]
    have hB02 : B 0 2 = 0 := by
      have := congr_fun (congr_fun hBsymm 0) 2
      simp [Matrix.transpose_apply] at this; linarith [hB20]
    have hB21_eq : B 2 1 = B 1 2 := by
      have := congr_fun (congr_fun hBsymm 1) 2
      simp [Matrix.transpose_apply] at this; exact this.symm
    have hsq11 : B 1 1 ^ 2 + B 1 2 ^ 2 = 1 := by
      have h := congr_fun (congr_fun hBsq 1) 1
      simp [Matrix.mul_apply, Fin.sum_univ_three] at h
      rw [hB10, hB21_eq] at h; nlinarith
    have hsq22 : B 1 2 ^ 2 + B 2 2 ^ 2 = 1 := by
      have h := congr_fun (congr_fun hBsq 2) 2
      simp [Matrix.mul_apply, Fin.sum_univ_three] at h
      rw [hB20, hB21_eq] at h; nlinarith
    have htr' : B 1 1 + B 2 2 = -2 := by
      have h := hBtr
      simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] at h
      linarith [hB00]
    have hB11_eq_B22 : B 1 1 = B 2 2 := by
      have : B 1 1 ^ 2 = B 2 2 ^ 2 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with h | h
      · exact h
      · exfalso; linarith
    have hB11 : B 1 1 = -1 := by linarith
    have hB22 : B 2 2 = -1 := by linarith
    have hB12 : B 1 2 = 0 := by nlinarith
    ext i j
    change B i j = piRotX.val i j
    change B i j = givensRotation (1 : Fin 3) (2 : Fin 3) Real.pi i j
    fin_cases i <;> fin_cases j <;>
      simp only [givensRotation, Real.cos_pi, Real.sin_pi] <;>
      simp (config := { decide := true }) <;>
      first
      | exact hB00 | exact hB01 | exact hB02
      | exact hB10 | exact hB11 | exact hB12
      | exact hB20 | exact hB21_eq.symm ▸ hB12 | exact hB22

  set u0 := u 0; set u1 := u 1; set u2 := u 2
  have hu_sq : u0 ^ 2 + u1 ^ 2 + u2 ^ 2 = 1 := by
    have := hu_dot; simp [dotProduct, Fin.sum_univ_three] at this; nlinarith
  have e0_0 : (Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) 0 = 1 := by
    simp [Pi.single]
  have e0_1 : (Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) 1 = 0 := by
    simp [Pi.single, Function.update, show (1 : Fin 3) ≠ 0 from by decide]
  have e0_2 : (Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) 2 = 0 := by
    simp [Pi.single, Function.update, show (2 : Fin 3) ≠ 0 from by decide]
  by_cases h02 : u0 ^ 2 + u2 ^ 2 = 0
  ·
    have hu0 : u0 = 0 := by nlinarith [sq_nonneg u0, sq_nonneg u2]
    have hu2 : u2 = 0 := by nlinarith [sq_nonneg u0, sq_nonneg u2]
    have hu1_sq : u1 ^ 2 = 1 := by linarith
    have h01_pos : (0 : ℝ) < u0 ^ 2 + u1 ^ 2 := by
      nlinarith [sq_nonneg u1]
    obtain ⟨θ₂, hcos₂, hsin₂⟩ := givens_zero_entry u0 u1 h01_pos
    have hsqrt_val : Real.sqrt (u0 ^ 2 + u1 ^ 2) = 1 := by
      rw [hu0, zero_pow (by norm_num : 2 ≠ 0), zero_add]
      rw [Real.sqrt_eq_one]; exact hu1_sq
    rw [hsqrt_val] at hcos₂
    set G₂ := givensRotationSO (0 : Fin 3) (1 : Fin 3)
      (show (0 : Fin 3) ≠ 1 from by decide) (-θ₂)
    refine ⟨G₂, ?_⟩
    suffices h : G₂.val.mulVec u = (Pi.single (0 : Fin 3) (1 : ℝ) :
        Fin 3 → ℝ) from h
    have hu_expand : u = ![u0, u1, u2] := by
      ext k; fin_cases k <;> rfl
    rw [hu_expand]
    ext i; fin_cases i <;>
      simp only [G₂, givensRotationSO, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, givensRotation, Pi.single, Function.update,
        Real.cos_neg, Real.sin_neg, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const] <;>
      simp (config := { decide := true }) <;>
      linarith [hcos₂, hsin₂, hu0, hu2]
  ·
    have h02_pos : (0 : ℝ) < u0 ^ 2 + u2 ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm h02)
    obtain ⟨θ₁, hcos₁, hsin₁⟩ := givens_zero_entry u0 u2 h02_pos
    set r₁ := Real.sqrt (u0 ^ 2 + u2 ^ 2)
    set G₁ := givensRotationSO (0 : Fin 3) (2 : Fin 3)
      (show (0 : Fin 3) ≠ 2 from by decide) (-θ₁)
    have hr1_sq : r₁ ^ 2 = u0 ^ 2 + u2 ^ 2 :=
      Real.sq_sqrt (le_of_lt h02_pos)
    have h_r1u1_sq : r₁ ^ 2 + u1 ^ 2 = 1 := by linarith
    have h_r1u1_pos : (0 : ℝ) < r₁ ^ 2 + u1 ^ 2 := by linarith
    obtain ⟨θ₂, hcos₂, hsin₂⟩ := givens_zero_entry r₁ u1 h_r1u1_pos
    set G₂ := givensRotationSO (0 : Fin 3) (1 : Fin 3)
      (show (0 : Fin 3) ≠ 1 from by decide) (-θ₂)
    refine ⟨G₂ * G₁, ?_⟩
    have hfact : (G₂ * G₁).val.mulVec u =
        G₂.val.mulVec (G₁.val.mulVec u) := by
      show (G₂.val * G₁.val).mulVec u = _; rw [Matrix.mulVec_mulVec]
    rw [hfact]
    have hu'0 : (G₁.val.mulVec u) 0 = r₁ := by
      simp only [G₁, givensRotationSO, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, givensRotation, Real.cos_neg, Real.sin_neg,
        Fin.isValue]
      simp (config := { decide := true })
      nlinarith [hcos₁, (show u 0 = u0 from rfl), (show u 2 = u2 from rfl)]
    have hu'1 : (G₁.val.mulVec u) 1 = u1 := by
      simp only [G₁, givensRotationSO, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, givensRotation, Real.cos_neg, Real.sin_neg,
        Fin.isValue]
      simp (config := { decide := true })
      exact (show u 1 = u1 from rfl)
    have hu'2 : (G₁.val.mulVec u) 2 = 0 := by
      simp only [G₁, givensRotationSO, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, givensRotation, Real.cos_neg, Real.sin_neg,
        Fin.isValue]
      simp (config := { decide := true })
      nlinarith [hsin₁, (show u 0 = u0 from rfl), (show u 2 = u2 from rfl)]
    have hcos₂' := hcos₂
    rw [h_r1u1_sq, Real.sqrt_one] at hcos₂'
    have hv_eq : G₁.val.mulVec u = ![r₁, u1, 0] := by
      ext k; fin_cases k
      · exact hu'0
      · exact hu'1
      · exact hu'2
    rw [hv_eq]
    ext i; fin_cases i
    ·
      change (G₂.val.mulVec ![r₁, u1, 0]) 0 = _
      simp only [G₂, givensRotationSO, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, givensRotation, Real.cos_neg, Real.sin_neg,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.head_fin_const, Pi.single,
        Function.update]
      simp (config := { decide := true })
      linarith [hcos₂']
    ·
      change (G₂.val.mulVec ![r₁, u1, 0]) 1 = _
      simp only [G₂, givensRotationSO, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, givensRotation, Real.cos_neg, Real.sin_neg,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.head_fin_const, Pi.single,
        Function.update]
      simp (config := { decide := true })
      linarith [hsin₂]
    ·
      change (G₂.val.mulVec ![r₁, u1, 0]) 2 = _
      simp only [G₂, givensRotationSO, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, givensRotation, Real.cos_neg, Real.sin_neg,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.head_fin_const, Pi.single,
        Function.update]
      simp (config := { decide := true })

private lemma givensRotation12_inv (alpha : ℝ) :
    (givensRotation12 alpha)⁻¹ = givensRotation12 (-alpha) := by
  have h : givensRotation12 alpha * givensRotation12 (-alpha) = 1 := by
    apply Subtype.ext
    show givensRotation (0 : Fin 3) (1 : Fin 3) alpha *
      givensRotation (0 : Fin 3) (1 : Fin 3) (-alpha) = 1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [givensRotation, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.one_apply, Real.cos_neg, Real.sin_neg] <;>
      nlinarith [Real.sin_sq_add_cos_sq alpha]
  exact DivisionMonoid.inv_eq_of_mul _ _ h

private lemma givensRotation12_mul (θ φ : ℝ) :
    givensRotation12 θ * givensRotation12 φ = givensRotation12 (θ + φ) := by
  apply Subtype.ext
  show givensRotation (0 : Fin 3) (1 : Fin 3) θ *
    givensRotation (0 : Fin 3) (1 : Fin 3) φ =
    givensRotation (0 : Fin 3) (1 : Fin 3) (θ + φ)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [givensRotation, Matrix.mul_apply, Fin.sum_univ_three,
      Real.cos_add, Real.sin_add] <;>
    ring

private lemma givensRotation12_pow (θ : ℝ) (n : ℕ) :
    givensRotation12 (n * θ) = (givensRotation12 θ) ^ n := by
  induction n with
  | zero =>
    simp only [Nat.zero_eq, Nat.cast_zero, zero_mul, pow_zero]
    show givensRotationSO (0 : Fin 3) (1 : Fin 3) (by decide) 0 = 1
    exact Subtype.ext (givensRotation_zero _ _)
  | succ k ih =>
    have : (↑(k + 1) : ℝ) * θ = ↑k * θ + θ := by push_cast; ring
    rw [this, ← givensRotation12_mul, ih, pow_succ]

private lemma givensRotation_entry {n : ℕ} (p q : Fin n) (θ : ℝ) (i j : Fin n) :
    givensRotation p q θ i j =
      if i = p ∧ j = p then Real.cos θ
      else if i = p ∧ j = q then -(Real.sin θ)
      else if i = q ∧ j = p then Real.sin θ
      else if i = q ∧ j = q then Real.cos θ
      else if i = j then 1
      else 0 := rfl

set_option maxHeartbeats 1600000 in
private lemma so3_pi_product_trace (alpha : ℝ) :
    Matrix.trace (piRotX * (givensRotation12 alpha * piRotX *
      (givensRotation12 alpha)⁻¹)).val =
    1 + 2 * Real.cos (2 * alpha) := by
  rw [givensRotation12_inv]
  show Matrix.trace
    (givensRotation (1 : Fin 3) (2 : Fin 3) Real.pi *
     (givensRotation (0 : Fin 3) (1 : Fin 3) alpha *
      givensRotation (1 : Fin 3) (2 : Fin 3) Real.pi *
      givensRotation (0 : Fin 3) (1 : Fin 3) (-alpha))) =
    1 + 2 * Real.cos (2 * alpha)
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three,
    Matrix.mul_apply, Fin.sum_univ_three, givensRotation,
    Real.cos_pi, Real.sin_pi, Real.cos_neg, Real.sin_neg]
  simp (config := { decide := true })
  nlinarith [Real.sin_sq_add_cos_sq alpha, Real.cos_two_mul alpha]

set_option maxHeartbeats 6400000 in
private lemma so3_pi_product_is_rotation (alpha : ℝ) :
    (piRotX * (givensRotation12 alpha * piRotX *
      (givensRotation12 alpha)⁻¹)).val =
      givensRotation (0 : Fin 3) (1 : Fin 3) (-(2 * alpha)) := by
  rw [givensRotation12_inv]
  show (givensRotation (1 : Fin 3) (2 : Fin 3) Real.pi *
     (givensRotation (0 : Fin 3) (1 : Fin 3) alpha *
      givensRotation (1 : Fin 3) (2 : Fin 3) Real.pi *
      givensRotation (0 : Fin 3) (1 : Fin 3) (-alpha))) =
    givensRotation (0 : Fin 3) (1 : Fin 3) (-(2 * alpha))
  have hsc := Real.sin_sq_add_cos_sq alpha
  ext i j
  simp only [givensRotation, Matrix.mul_apply,
    Fin.sum_univ_three, Real.cos_pi, Real.sin_pi,
    Real.cos_neg, Real.sin_neg, Fin.isValue]
  fin_cases i <;> fin_cases j <;>
    simp (config := { decide := true })
  all_goals first
    | (rw [Real.cos_two_mul]; nlinarith [hsc])
    | (rw [Real.sin_two_mul]; ring)

private def cyclePerm3 : SpecialOrthogonalGroup 3 :=
  ⟨!![(0:ℝ), 0, 1; 1, 0, 0; 0, 1, 0],
   by ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_three],
   by simp [Matrix.det_fin_three]⟩

set_option maxHeartbeats 3200000 in
private lemma conj_givens12_by_cycle (θ : ℝ) :
    cyclePerm3 * givensRotation12 θ * cyclePerm3⁻¹ =
      givensRotationSO (1 : Fin 3) (2 : Fin 3)
        (show (1 : Fin 3) ≠ 2 from by decide) θ := by
  apply Subtype.ext
  have hPinv : (cyclePerm3⁻¹ : SpecialOrthogonalGroup 3).val =
      cyclePerm3.val.transpose := by
    change star cyclePerm3.val = cyclePerm3.val.transpose
    exact Matrix.conjTranspose_eq_transpose_of_trivial cyclePerm3.val
  change cyclePerm3.val *
    (givensRotation (0 : Fin 3) (1 : Fin 3) θ) *
    cyclePerm3⁻¹.val =
    givensRotation (1 : Fin 3) (2 : Fin 3) θ
  rw [hPinv]
  ext i j
  simp only [cyclePerm3, Matrix.mul_apply, Fin.sum_univ_three,
    givensRotation, Matrix.transpose_apply, Fin.isValue]
  fin_cases i <;> fin_cases j <;>
    simp (config := { decide := true }) <;> ring

private lemma so3_fixes_e0_mem_of_givens12
    (B : SpecialOrthogonalGroup 3)
    (hfix : B.val.mulVec (Pi.single (0 : Fin 3) 1) =
      Pi.single (0 : Fin 3) 1)
    (N : Subgroup (SpecialOrthogonalGroup 3)) (hN : N.Normal)
    (hg12 : ∀ θ : ℝ, givensRotation12 θ ∈ N) :
    B ∈ N := by
  have hB00 : B.val 0 0 = 1 := by
    have := congr_fun hfix (0 : Fin 3)
    simp [Matrix.mulVec, dotProduct, Pi.single,
      Fin.sum_univ_three, Function.update] at this
    linarith
  have hB10 : B.val 1 0 = 0 := by
    have := congr_fun hfix (1 : Fin 3)
    simp [Matrix.mulVec, dotProduct, Pi.single,
      Fin.sum_univ_three, Function.update] at this
    linarith
  have hB20 : B.val 2 0 = 0 := by
    have := congr_fun hfix (2 : Fin 3)
    simp [Matrix.mulVec, dotProduct, Pi.single,
      Fin.sum_univ_three, Function.update] at this
    linarith
  have hort : B.val * B.val.transpose = 1 := B.prop.1
  have hB01 : B.val 0 1 = 0 := by
    have h := congr_fun (congr_fun hort 0) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_three, Matrix.one_apply] at h
    have h00 := congr_fun (congr_fun hort 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_three, Matrix.one_apply, ite_true] at h00
    nlinarith [sq_nonneg (B.val 0 1), sq_nonneg (B.val 0 2)]
  have hB02 : B.val 0 2 = 0 := by
    have h00 := congr_fun (congr_fun hort 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_three, Matrix.one_apply, ite_true] at h00
    nlinarith [sq_nonneg (B.val 0 1), sq_nonneg (B.val 0 2)]
  have hrow1 : B.val 1 1 ^ 2 + B.val 1 2 ^ 2 = 1 := by
    have h := congr_fun (congr_fun hort 1) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_three, Matrix.one_apply, ite_true] at h
    nlinarith [sq_nonneg (B.val 1 0)]
  have hrow2 : B.val 2 1 ^ 2 + B.val 2 2 ^ 2 = 1 := by
    have h := congr_fun (congr_fun hort 2) 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_three, Matrix.one_apply, ite_true] at h
    nlinarith [sq_nonneg (B.val 2 0)]
  have horth12 :
      B.val 1 1 * B.val 2 1 + B.val 1 2 * B.val 2 2 = 0 := by
    have h := congr_fun (congr_fun hort 1) 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_three, Matrix.one_apply, Fin.isValue] at h
    simp (config := { decide := true }) at h
    nlinarith
  have hdet :
      B.val 1 1 * B.val 2 2 - B.val 1 2 * B.val 2 1 = 1 := by
    have h := B.prop.2
    simp only [Matrix.det_fin_three, Fin.isValue] at h
    rw [hB00, hB01, hB02, hB10, hB20] at h
    linarith
  have hsumsq :
      (B.val 2 2 - B.val 1 1) ^ 2 +
        (B.val 2 1 + B.val 1 2) ^ 2 = 0 := by nlinarith
  have hB22_eq : B.val 2 2 = B.val 1 1 := by
    nlinarith [sq_nonneg (B.val 2 2 - B.val 1 1),
      sq_nonneg (B.val 2 1 + B.val 1 2)]
  have hB21_eq : B.val 2 1 = -(B.val 1 2) := by
    nlinarith [sq_nonneg (B.val 2 2 - B.val 1 1),
      sq_nonneg (B.val 2 1 + B.val 1 2)]
  have hunit : B.val 1 1 ^ 2 + (-(B.val 1 2)) ^ 2 = 1 := by
    nlinarith [hrow1]
  obtain ⟨θ, hcos, hsin⟩ :=
    exists_angle_of_unit_circle (B.val 1 1) (-(B.val 1 2)) hunit
  have hBeq : B = givensRotationSO (1 : Fin 3) (2 : Fin 3)
      (show (1 : Fin 3) ≠ 2 from by decide) θ := by
    apply Subtype.ext
    ext i j
    change B.val i j = givensRotation (1 : Fin 3) (2 : Fin 3) θ i j
    fin_cases i <;> fin_cases j <;>
      simp only [givensRotation, Fin.isValue] <;>
      simp (config := { decide := true })
    · exact hB00
    · exact hB01
    · exact hB02
    · exact hB10
    · linarith
    · linarith
    · exact hB20
    · linarith [hB21_eq]
    · linarith [hB22_eq]
  rw [hBeq, ← conj_givens12_by_cycle θ]
  exact hN.conj_mem (givensRotation12 θ) (hg12 θ) cyclePerm3

set_option maxHeartbeats 1600000 in
private lemma so3_transitivity_to_e0
    (u : Fin 3 → ℝ) (hu_dot : dotProduct u u = 1) :
    ∃ g : SpecialOrthogonalGroup 3,
      g.val.mulVec u = Pi.single (0 : Fin 3) 1 := by
  set u0 := u 0; set u1 := u 1; set u2 := u 2
  have hu_sq : u0 ^ 2 + u1 ^ 2 + u2 ^ 2 = 1 := by
    have := hu_dot
    simp [dotProduct, Fin.sum_univ_three] at this; nlinarith
  by_cases h02 : u0 ^ 2 + u2 ^ 2 = 0
  ·
    have hu0 : u0 = 0 := by
      nlinarith [sq_nonneg u0, sq_nonneg u2]
    have hu2 : u2 = 0 := by
      nlinarith [sq_nonneg u0, sq_nonneg u2]
    have hu1_sq : u1 ^ 2 = 1 := by linarith
    have h01_pos : (0 : ℝ) < u0 ^ 2 + u1 ^ 2 := by
      nlinarith [sq_nonneg u1]
    obtain ⟨θ₂, hcos₂, hsin₂⟩ := givens_zero_entry u0 u1 h01_pos
    have hsqrt_val : Real.sqrt (u0 ^ 2 + u1 ^ 2) = 1 := by
      rw [hu0, zero_pow (by norm_num : 2 ≠ 0), zero_add]
      rw [Real.sqrt_eq_one]; exact hu1_sq
    rw [hsqrt_val] at hcos₂
    set G₂ := givensRotationSO (0 : Fin 3) (1 : Fin 3)
      (show (0 : Fin 3) ≠ 1 from by decide) (-θ₂)
    refine ⟨G₂, ?_⟩
    have hu_expand : u = ![u0, u1, u2] := by
      ext k; fin_cases k <;> rfl
    rw [hu_expand]
    ext i; fin_cases i <;>
      simp only [G₂, givensRotationSO, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, givensRotation, Pi.single,
        Function.update, Real.cos_neg, Real.sin_neg,
        Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons,
        Matrix.head_fin_const] <;>
      simp (config := { decide := true }) <;>
      linarith [hcos₂, hsin₂, hu0, hu2]
  ·
    have h02_pos : (0 : ℝ) < u0 ^ 2 + u2 ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm h02)
    obtain ⟨θ₁, hcos₁, hsin₁⟩ := givens_zero_entry u0 u2 h02_pos
    set r₁ := Real.sqrt (u0 ^ 2 + u2 ^ 2)
    set G₁ := givensRotationSO (0 : Fin 3) (2 : Fin 3)
      (show (0 : Fin 3) ≠ 2 from by decide) (-θ₁)
    have hr1_sq : r₁ ^ 2 = u0 ^ 2 + u2 ^ 2 :=
      Real.sq_sqrt (le_of_lt h02_pos)
    have h_r1u1_sq : r₁ ^ 2 + u1 ^ 2 = 1 := by linarith
    have h_r1u1_pos : (0 : ℝ) < r₁ ^ 2 + u1 ^ 2 := by
      linarith
    obtain ⟨θ₂, hcos₂, hsin₂⟩ :=
      givens_zero_entry r₁ u1 h_r1u1_pos
    set G₂ := givensRotationSO (0 : Fin 3) (1 : Fin 3)
      (show (0 : Fin 3) ≠ 1 from by decide) (-θ₂)
    refine ⟨G₂ * G₁, ?_⟩
    have hfact : (G₂ * G₁).val.mulVec u =
        G₂.val.mulVec (G₁.val.mulVec u) := by
      change (G₂.val * G₁.val).mulVec u = _
      rw [Matrix.mulVec_mulVec]
    rw [hfact]
    have hu'0 : (G₁.val.mulVec u) 0 = r₁ := by
      simp only [G₁, givensRotationSO, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, givensRotation, Real.cos_neg,
        Real.sin_neg, Fin.isValue]
      simp (config := { decide := true })
      nlinarith [hcos₁, (show u 0 = u0 from rfl),
        (show u 2 = u2 from rfl)]
    have hu'1 : (G₁.val.mulVec u) 1 = u1 := by
      simp only [G₁, givensRotationSO, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, givensRotation, Real.cos_neg,
        Real.sin_neg, Fin.isValue]
      simp (config := { decide := true })
      exact (show u 1 = u1 from rfl)
    have hu'2 : (G₁.val.mulVec u) 2 = 0 := by
      simp only [G₁, givensRotationSO, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, givensRotation, Real.cos_neg,
        Real.sin_neg, Fin.isValue]
      simp (config := { decide := true })
      nlinarith [hsin₁, (show u 0 = u0 from rfl),
        (show u 2 = u2 from rfl)]
    have hcos₂' := hcos₂
    rw [h_r1u1_sq, Real.sqrt_one] at hcos₂'
    have hv_eq : G₁.val.mulVec u = ![r₁, u1, 0] := by
      ext k; fin_cases k
      · exact hu'0
      · exact hu'1
      · exact hu'2
    rw [hv_eq]
    ext i; fin_cases i
    ·
      change (G₂.val.mulVec ![r₁, u1, 0]) 0 = _
      simp only [G₂, givensRotationSO, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, givensRotation, Real.cos_neg,
        Real.sin_neg, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons,
        Matrix.head_fin_const, Pi.single, Function.update]
      simp (config := { decide := true })
      linarith [hcos₂']
    ·
      change (G₂.val.mulVec ![r₁, u1, 0]) 1 = _
      simp only [G₂, givensRotationSO, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, givensRotation, Real.cos_neg,
        Real.sin_neg, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons,
        Matrix.head_fin_const, Pi.single, Function.update]
      simp (config := { decide := true })
      linarith [hsin₂]
    ·
      change (G₂.val.mulVec ![r₁, u1, 0]) 2 = _
      simp only [G₂, givensRotationSO, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, givensRotation, Real.cos_neg,
        Real.sin_neg, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons,
        Matrix.head_fin_const, Pi.single, Function.update]
      simp (config := { decide := true })

private lemma so3_pi_rotations_cover_all_traces
    (N : Subgroup (SpecialOrthogonalGroup 3)) (hN : N.Normal)
    (hpi : ∃ R ∈ N, Matrix.trace R.val = -1) :
    N = ⊤ := by
  obtain ⟨A, hAN, hAtr⟩ := hpi
  have hPX_tr : Matrix.trace piRotX.val = -1 := by
    show Matrix.trace (givensRotation (1 : Fin 3) (2 : Fin 3) Real.pi) = -1
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three,
      givensRotation, Real.cos_pi, Real.sin_pi]
    simp (config := { decide := true })
  obtain ⟨g, hgconj⟩ := so3_pi_rotations_conjugate A piRotX hAtr hPX_tr
  have hPX : piRotX ∈ N := by
    rw [← hgconj]; exact hN.conj_mem A hAN g
  have hconj_in_N : ∀ alpha : ℝ,
      givensRotation12 alpha * piRotX * (givensRotation12 alpha)⁻¹ ∈ N :=
    fun alpha => hN.conj_mem piRotX hPX (givensRotation12 alpha)
  have hprod_in_N : ∀ alpha : ℝ,
      piRotX * (givensRotation12 alpha * piRotX * (givensRotation12 alpha)⁻¹) ∈ N :=
    fun alpha => N.mul_mem hPX (hconj_in_N alpha)
  have hpi_in_N : ∀ R : SpecialOrthogonalGroup 3,
      Matrix.trace R.val = -1 → R ∈ N := by
    intro R hR
    obtain ⟨h, hhconj⟩ := so3_pi_rotations_conjugate piRotX R hPX_tr hR
    rw [← hhconj]; exact hN.conj_mem piRotX hPX h
  have hgivens12_in_N : ∀ θ : ℝ, givensRotation12 θ ∈ N := by
    intro θ
    have hprod := hprod_in_N (-θ / 2)
    have heq : piRotX * (givensRotation12 (-θ / 2) * piRotX *
        (givensRotation12 (-θ / 2))⁻¹) = givensRotation12 θ := by
      apply Subtype.ext
      rw [so3_pi_product_is_rotation]
      show givensRotation (0 : Fin 3) (1 : Fin 3) (-(2 * (-θ / 2))) =
        givensRotation (0 : Fin 3) (1 : Fin 3) θ
      congr 1; ring
    rw [← heq]; exact hprod
  rw [eq_top_iff]; intro R _
  by_cases hR1 : R = 1
  · rw [hR1]; exact N.one_mem
  have hdet := so3_det_sub_one_eq_zero R
  obtain ⟨v, hv_ne, hv_zero⟩ :=
    Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hRv : R.val.mulVec v = v := by
    have h : (R.val - 1).mulVec v = 0 := hv_zero
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h
    exact sub_eq_zero.mp h
  have hv_dot_pos : (0 : ℝ) < dotProduct v v := by
    simp only [dotProduct, Fin.sum_univ_three]
    have : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 > 0 := by
      by_contra h; push_neg at h
      have h0 : v 0 = 0 := by
        nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      have h1 : v 1 = 0 := by
        nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      have h2 : v 2 = 0 := by
        nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      exact hv_ne (funext fun i => by fin_cases i <;> assumption)
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have hv_sqrt_pos : (0 : ℝ) < Real.sqrt (dotProduct v v) :=
    Real.sqrt_pos_of_pos hv_dot_pos
  set u := (Real.sqrt (dotProduct v v))⁻¹ • v
  have hu_dot : dotProduct u u = 1 := by
    have hs_ne : Real.sqrt (dotProduct v v) ≠ 0 :=
      ne_of_gt hv_sqrt_pos
    have hfactor :
        dotProduct ((Real.sqrt (dotProduct v v))⁻¹ • v)
          ((Real.sqrt (dotProduct v v))⁻¹ • v) =
        (Real.sqrt (dotProduct v v))⁻¹ ^ 2 *
          dotProduct v v := by
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul,
        Fin.sum_univ_three]; ring
    rw [hfactor]
    have hsq : Real.sqrt (dotProduct v v) ^ 2 =
        dotProduct v v :=
      Real.sq_sqrt (le_of_lt hv_dot_pos)
    rw [show (Real.sqrt (dotProduct v v))⁻¹ ^ 2 *
        dotProduct v v =
      dotProduct v v /
        Real.sqrt (dotProduct v v) ^ 2 from by ring]
    rw [hsq, div_self (ne_of_gt hv_dot_pos)]
  have hRu : R.val.mulVec u = u := by
    change R.val.mulVec
      ((Real.sqrt (dotProduct v v))⁻¹ • v) =
      (Real.sqrt (dotProduct v v))⁻¹ • v
    rw [Matrix.mulVec_smul, hRv]
  obtain ⟨g, hgu⟩ := so3_transitivity_to_e0 u hu_dot
  have hginv :
      (g⁻¹ : SpecialOrthogonalGroup 3).val =
        g.val.transpose := by
    change star g.val = g.val.transpose
    exact Matrix.conjTranspose_eq_transpose_of_trivial g.val
  have hgTg : g.val.transpose * g.val = 1 :=
    mul_eq_one_comm.mp g.prop.1
  have hgT_e0 :
      g.val.transpose.mulVec (Pi.single (0 : Fin 3) 1) =
        u := by
    have hinj : Function.Injective g.val.mulVec := by
      intro x y hxy
      have h1 := congr_arg g.val.transpose.mulVec hxy
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        hgTg, Matrix.one_mulVec,
        Matrix.one_mulVec] at h1
    apply hinj
    rw [Matrix.mulVec_mulVec, g.prop.1,
      Matrix.one_mulVec, hgu]
  set B := g * R * g⁻¹
  have hBval : B.val = g.val * R.val * g.val.transpose := by
    show g.val * R.val *
      (g⁻¹ : SpecialOrthogonalGroup 3).val =
      g.val * R.val * g.val.transpose
    rw [hginv]
  have hBfix :
      B.val.mulVec (Pi.single (0 : Fin 3) 1) =
        Pi.single (0 : Fin 3) 1 := by
    rw [hBval]
    show (g.val * R.val * g.val.transpose).mulVec
      (Pi.single 0 1) = Pi.single 0 1
    simp only [← Matrix.mulVec_mulVec]
    rw [hgT_e0, hRu, hgu]
  have hBN : B ∈ N :=
    so3_fixes_e0_mem_of_givens12 B hBfix N hN hgivens12_in_N
  have hR_eq : R = g⁻¹ * B * (g⁻¹)⁻¹ := by
    simp only [B]; group
  rw [hR_eq]
  exact hN.conj_mem B hBN g⁻¹

set_option maxHeartbeats 6400000 in
private lemma so3_product_trace_formula (θ α : ℝ) :
    Matrix.trace (givensRotation12 θ *
      (givensRotationSO (0 : Fin 3) (2 : Fin 3) (by decide) α *
       givensRotation12 θ *
       (givensRotationSO (0 : Fin 3) (2 : Fin 3) (by decide) α)⁻¹)).val =
    -1 + ((1 - Real.cos θ) * Real.cos α - (1 + Real.cos θ)) ^ 2 := by
  have hinv : (givensRotationSO (0 : Fin 3) (2 : Fin 3)
      (show (0 : Fin 3) ≠ 2 from by decide) α)⁻¹ =
      givensRotationSO (0 : Fin 3) (2 : Fin 3)
        (show (0 : Fin 3) ≠ 2 from by decide) (-α) := by
    have hmul : givensRotationSO (0 : Fin 3) (2 : Fin 3) (by decide) α *
        givensRotationSO (0 : Fin 3) (2 : Fin 3) (by decide) (-α) = 1 := by
      apply Subtype.ext
      show givensRotation (0 : Fin 3) (2 : Fin 3) α *
        givensRotation (0 : Fin 3) (2 : Fin 3) (-α) = 1
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [givensRotation, Matrix.mul_apply, Fin.sum_univ_three,
          Matrix.one_apply, Real.cos_neg, Real.sin_neg] <;>
        nlinarith [Real.sin_sq_add_cos_sq α]
    exact DivisionMonoid.inv_eq_of_mul _ _ hmul
  rw [hinv]
  show Matrix.trace
    (givensRotation (0 : Fin 3) (1 : Fin 3) θ *
     (givensRotation (0 : Fin 3) (2 : Fin 3) α *
      givensRotation (0 : Fin 3) (1 : Fin 3) θ *
      givensRotation (0 : Fin 3) (2 : Fin 3) (-α))) =
    -1 + ((1 - Real.cos θ) * Real.cos α - (1 + Real.cos θ)) ^ 2
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three,
    Matrix.mul_apply, Fin.sum_univ_three, givensRotation,
    Real.cos_neg, Real.sin_neg]
  simp (config := { decide := true })
  set c := Real.cos θ with hc_def; set s := Real.sin θ with hs_def
  set a := Real.cos α with ha_def; set b := Real.sin α with hb_def
  have hsc : s * s + c * c = 1 := by
    have := Real.sin_sq_add_cos_sq θ; nlinarith [sq_abs s, sq_abs c]
  have hab : b * b + a * a = 1 := by
    have := Real.sin_sq_add_cos_sq α; nlinarith [sq_abs b, sq_abs a]
  suffices h : c * (a * c * a + b * b) + -(s * (s * a)) +
    (-(s * (a * s)) + c * c) + (b * c * b + a * a) =
    -1 + ((1 - c) * a - (1 + c)) ^ 2 from h
  have hs2 : s * s = 1 - c * c := by linarith
  have hb2 : b * b = 1 - a * a := by linarith
  nlinarith [hs2, hb2, sq_nonneg (c * a - a + c + 1),
    sq_nonneg (c * a + a - c - 1),
    sq_nonneg (c * a - 1), sq_nonneg (a - 1),
    mul_comm s a, mul_comm a s, mul_comm b c, mul_comm c b,
    mul_self_nonneg (a * c - a - c - 1)]

set_option maxHeartbeats 1600000 in
private lemma so3_pi_from_half_turn
    (N : Subgroup (SpecialOrthogonalGroup 3)) (hN : N.Normal)
    (θ : ℝ) (hθ_in_N : givensRotation12 θ ∈ N)
    (hc_le : Real.cos θ ≤ 0) (_hc_ne : Real.cos θ ≠ -1 ∨ Real.sin θ ≠ 0) :
    ∃ R ∈ N, Matrix.trace R.val = -1 := by
  set c := Real.cos θ with hc_def
  set ratio := (1 + c) / (1 - c)
  have hc_le_one : c ≤ 1 := Real.cos_le_one θ
  have h1mc_pos : (0 : ℝ) < 1 - c := by linarith
  have hratio_ge : -1 ≤ ratio := by
    have hnum : 0 ≤ 1 + c := by linarith [Real.neg_one_le_cos θ]
    exact le_trans (by linarith) (div_nonneg hnum (le_of_lt h1mc_pos))
  have hratio_le_one : ratio ≤ 1 := by
    rw [show ratio = (1 + c) / (1 - c) from rfl, div_le_one h1mc_pos]
    linarith
  set α := Real.arccos ratio
  have hcos_α : Real.cos α = ratio :=
    Real.cos_arccos hratio_ge hratio_le_one
  let G := givensRotationSO (0 : Fin 3) (2 : Fin 3)
    (show (0 : Fin 3) ≠ 2 from by decide) α
  have hconj_in_N : G * givensRotation12 θ * G⁻¹ ∈ N :=
    hN.conj_mem _ hθ_in_N G
  let P := givensRotation12 θ * (G * givensRotation12 θ * G⁻¹)
  have hP_in_N : P ∈ N := N.mul_mem hθ_in_N hconj_in_N
  have hP_trace : Matrix.trace P.val = -1 := by
    have hform := so3_product_trace_formula θ α
    have hkey : (1 - c) * Real.cos α - (1 + c) = 0 := by
      rw [hcos_α, show ratio = (1 + c) / (1 - c) from rfl]
      rw [mul_div_cancel₀ _ (ne_of_gt h1mc_pos)]
      ring
    rw [show ((1 - Real.cos θ) * Real.cos α -
      (1 + Real.cos θ)) = (1 - c) * Real.cos α - (1 + c) from rfl] at hform
    rw [hkey] at hform
    simp at hform
    exact hform
  exact ⟨P, hP_in_N, hP_trace⟩

set_option maxHeartbeats 3200000 in
private lemma so3_conjugate_to_givens12
    (R : SpecialOrthogonalGroup 3) (_hR : R ≠ 1) :
    ∃ θ : ℝ, ∃ g : SpecialOrthogonalGroup 3,
      g * R * g⁻¹ = givensRotation12 θ ∧
      Matrix.trace R.val = 1 + 2 * Real.cos θ := by
  have hdet := so3_det_sub_one_eq_zero R
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hRv : R.val.mulVec v = v := by
    have h : (R.val - 1).mulVec v = 0 := hv_zero
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h
    exact sub_eq_zero.mp h
  have hv_dot_pos : (0 : ℝ) < dotProduct v v := by
    simp only [dotProduct, Fin.sum_univ_three]
    have : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 > 0 := by
      by_contra h; push_neg at h
      have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      exact hv_ne (funext fun i => by fin_cases i <;> assumption)
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have hv_sqrt_pos : (0 : ℝ) < Real.sqrt (dotProduct v v) :=
    Real.sqrt_pos_of_pos hv_dot_pos
  set u := (Real.sqrt (dotProduct v v))⁻¹ • v
  have hu_dot : dotProduct u u = 1 := by
    have hs_ne : Real.sqrt (dotProduct v v) ≠ 0 := ne_of_gt hv_sqrt_pos
    have hfactor : dotProduct ((Real.sqrt (dotProduct v v))⁻¹ • v)
        ((Real.sqrt (dotProduct v v))⁻¹ • v) =
        (Real.sqrt (dotProduct v v))⁻¹ ^ 2 * dotProduct v v := by
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [hfactor]
    have hsq : Real.sqrt (dotProduct v v) ^ 2 = dotProduct v v :=
      Real.sq_sqrt (le_of_lt hv_dot_pos)
    rw [show (Real.sqrt (dotProduct v v))⁻¹ ^ 2 * dotProduct v v =
      dotProduct v v / Real.sqrt (dotProduct v v) ^ 2 from by ring]
    rw [hsq, div_self (ne_of_gt hv_dot_pos)]
  have hRu : R.val.mulVec u = u := by
    change R.val.mulVec ((Real.sqrt (dotProduct v v))⁻¹ • v) =
      (Real.sqrt (dotProduct v v))⁻¹ • v
    rw [Matrix.mulVec_smul, hRv]
  obtain ⟨g₀, hg₀u⟩ := so3_transitivity_to_e0 u hu_dot
  have hg₀inv : (g₀⁻¹ : SpecialOrthogonalGroup 3).val = g₀.val.transpose := by
    change star g₀.val = g₀.val.transpose
    exact Matrix.conjTranspose_eq_transpose_of_trivial g₀.val
  have hg₀Tg₀ : g₀.val.transpose * g₀.val = 1 := mul_eq_one_comm.mp g₀.prop.1
  have hg₀T_e0 : g₀.val.transpose.mulVec (Pi.single (0 : Fin 3) 1) = u := by
    have hinj : Function.Injective g₀.val.mulVec := by
      intro x y hxy
      have h1 := congr_arg g₀.val.transpose.mulVec hxy
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hg₀Tg₀,
        Matrix.one_mulVec, Matrix.one_mulVec] at h1
    apply hinj
    rw [Matrix.mulVec_mulVec, g₀.prop.1, Matrix.one_mulVec, hg₀u]
  set B := g₀ * R * g₀⁻¹
  have hBval : B.val = g₀.val * R.val * g₀.val.transpose := by
    show g₀.val * R.val * (g₀⁻¹ : SpecialOrthogonalGroup 3).val =
      g₀.val * R.val * g₀.val.transpose
    rw [hg₀inv]
  have hBfix : B.val.mulVec (Pi.single (0 : Fin 3) 1) = Pi.single (0 : Fin 3) 1 := by
    rw [hBval]
    show (g₀.val * R.val * g₀.val.transpose).mulVec (Pi.single 0 1) = Pi.single 0 1
    simp only [← Matrix.mulVec_mulVec]
    rw [hg₀T_e0, hRu, hg₀u]
  have hB00 : B.val 0 0 = 1 := by
    have := congr_fun hBfix (0 : Fin 3)
    simp [Matrix.mulVec, dotProduct, Pi.single, Fin.sum_univ_three, Function.update] at this
    linarith
  have hB10 : B.val 1 0 = 0 := by
    have := congr_fun hBfix (1 : Fin 3)
    simp [Matrix.mulVec, dotProduct, Pi.single, Fin.sum_univ_three, Function.update] at this
    linarith
  have hB20 : B.val 2 0 = 0 := by
    have := congr_fun hBfix (2 : Fin 3)
    simp [Matrix.mulVec, dotProduct, Pi.single, Fin.sum_univ_three, Function.update] at this
    linarith
  have hort : B.val * B.val.transpose = 1 := B.prop.1
  have hB01 : B.val 0 1 = 0 := by
    have h := congr_fun (congr_fun hort 0) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.one_apply] at h
    have h00 := congr_fun (congr_fun hort 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.one_apply, ite_true] at h00
    nlinarith [sq_nonneg (B.val 0 1), sq_nonneg (B.val 0 2)]
  have hB02 : B.val 0 2 = 0 := by
    have h00 := congr_fun (congr_fun hort 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.one_apply, ite_true] at h00
    nlinarith [sq_nonneg (B.val 0 1), sq_nonneg (B.val 0 2)]
  have hrow1 : B.val 1 1 ^ 2 + B.val 1 2 ^ 2 = 1 := by
    have h := congr_fun (congr_fun hort 1) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.one_apply, ite_true] at h
    nlinarith [sq_nonneg (B.val 1 0)]
  have hrow2 : B.val 2 1 ^ 2 + B.val 2 2 ^ 2 = 1 := by
    have h := congr_fun (congr_fun hort 2) 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.one_apply, ite_true] at h
    nlinarith [sq_nonneg (B.val 2 0)]
  have horth12 : B.val 1 1 * B.val 2 1 + B.val 1 2 * B.val 2 2 = 0 := by
    have h := congr_fun (congr_fun hort 1) 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.one_apply, Fin.isValue] at h
    simp (config := { decide := true }) at h
    nlinarith
  have hdet_B : B.val 1 1 * B.val 2 2 - B.val 1 2 * B.val 2 1 = 1 := by
    have h := B.prop.2
    simp only [Matrix.det_fin_three, Fin.isValue] at h
    rw [hB00, hB01, hB02, hB10, hB20] at h
    linarith
  have hsumsq : (B.val 2 2 - B.val 1 1) ^ 2 + (B.val 2 1 + B.val 1 2) ^ 2 = 0 := by
    nlinarith
  have hB22_eq : B.val 2 2 = B.val 1 1 := by
    nlinarith [sq_nonneg (B.val 2 2 - B.val 1 1), sq_nonneg (B.val 2 1 + B.val 1 2)]
  have hB21_eq : B.val 2 1 = -(B.val 1 2) := by
    nlinarith [sq_nonneg (B.val 2 2 - B.val 1 1), sq_nonneg (B.val 2 1 + B.val 1 2)]
  have hunit : B.val 1 1 ^ 2 + (-(B.val 1 2)) ^ 2 = 1 := by nlinarith [hrow1]
  obtain ⟨θ, hcos, hsin⟩ := exists_angle_of_unit_circle (B.val 1 1) (-(B.val 1 2)) hunit
  have hBeq : B = givensRotationSO (1 : Fin 3) (2 : Fin 3)
      (show (1 : Fin 3) ≠ 2 from by decide) θ := by
    apply Subtype.ext
    ext i j
    change B.val i j = givensRotation (1 : Fin 3) (2 : Fin 3) θ i j
    fin_cases i <;> fin_cases j <;>
      simp only [givensRotation, Fin.isValue] <;>
      simp (config := { decide := true })
    · exact hB00
    · exact hB01
    · exact hB02
    · exact hB10
    · linarith
    · linarith
    · exact hB20
    · linarith [hB21_eq]
    · linarith [hB22_eq]
  have hB_eq_conj : B = cyclePerm3 * givensRotation12 θ * cyclePerm3⁻¹ := by
    rw [hBeq, ← conj_givens12_by_cycle θ]
  set h := cyclePerm3⁻¹ * g₀
  refine ⟨θ, h, ?_, ?_⟩
  ·
    show cyclePerm3⁻¹ * g₀ * R * (cyclePerm3⁻¹ * g₀)⁻¹ = givensRotation12 θ
    rw [mul_inv_rev, inv_inv]
    have : cyclePerm3⁻¹ * g₀ * R * (g₀⁻¹ * cyclePerm3) =
        cyclePerm3⁻¹ * (g₀ * R * g₀⁻¹) * cyclePerm3 := by group
    rw [this, show g₀ * R * g₀⁻¹ = B from rfl, hB_eq_conj]
    group
  ·
    calc Matrix.trace R.val
      _ = Matrix.trace (g₀ * R * g₀⁻¹).val := (so3_trace_conj R g₀).symm
      _ = Matrix.trace B.val := rfl
      _ = Matrix.trace (givensRotation12 θ).val := by
            rw [hB_eq_conj]; exact so3_trace_conj (givensRotation12 θ) cyclePerm3
      _ = 1 + 2 * Real.cos θ := so3_trace_givens12 θ

set_option maxHeartbeats 3200000 in
private lemma so3_iterate_to_pi_rotation
    (N : Subgroup (SpecialOrthogonalGroup 3)) (hN : N.Normal)
    (hne : ∃ R ∈ N, R ≠ 1) :
    ∃ R ∈ N, Matrix.trace R.val = -1 := by
  obtain ⟨R, hR_mem, hR_ne⟩ := hne
  by_cases htr : Matrix.trace R.val = -1
  · exact ⟨R, hR_mem, htr⟩
  obtain ⟨θ, g, hconj, htrace_eq⟩ := so3_conjugate_to_givens12 R hR_ne
  have hg12_in_N : givensRotation12 θ ∈ N := by
    rw [← hconj]; exact hN.conj_mem R hR_mem g
  by_cases hc : Real.cos θ ≤ 0
  ·
    have hc_ne_cond : Real.cos θ ≠ -1 ∨ Real.sin θ ≠ 0 := by
      by_contra h; push_neg at h
      have : Matrix.trace R.val = -1 := by
        rw [htrace_eq, h.1]; ring
      exact htr this
    exact so3_pi_from_half_turn N hN θ hg12_in_N hc hc_ne_cond
  ·
    push_neg at hc
    have hc_lt : Real.cos θ < 1 := by
      by_contra h; push_neg at h
      have hcos1 : Real.cos θ = 1 := le_antisymm (Real.cos_le_one θ) h
      have hsin0 : Real.sin θ = 0 := by
        have := Real.sin_sq_add_cos_sq θ
        nlinarith [sq_nonneg (Real.sin θ)]
      have hg12_id : givensRotation12 θ = 1 := by
        apply Subtype.ext
        change givensRotation (0 : Fin 3) (1 : Fin 3) θ = 1
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [givensRotation, hcos1, hsin0, Matrix.one_apply]
      have hconj1 : g * R * g⁻¹ = 1 := by rw [hconj, hg12_id]
      have hR1 : R = 1 := by
        have h1 : g⁻¹ * (g * R * g⁻¹) * g = R := by group
        rw [hconj1] at h1
        simp only [mul_one, inv_mul_cancel] at h1
        exact h1.symm
      exact hR_ne hR1
    have hsin_ne : Real.sin θ ≠ 0 := by
      intro hsin
      have hsq := Real.sin_sq_add_cos_sq θ
      rw [hsin, zero_pow (Nat.succ_ne_zero 1), zero_add] at hsq
      have : Real.cos θ = 1 := by nlinarith [sq_nonneg (Real.cos θ - 1)]
      linarith
    have hexists : ∃ k : ℕ, Real.cos (2 ^ k * θ) ≤ 0 := by
      by_contra hall
      push_neg at hall
      have hbound : ∀ k : ℕ, 1 - Real.cos (2 ^ k * θ) ≥
          (2 : ℝ) ^ k * (1 - Real.cos θ) := by
        intro k
        induction k with
        | zero => simp
        | succ n ih =>
          have hpos_n := hall n
          have hdouble : Real.cos (2 ^ (n + 1) * θ) =
              2 * (Real.cos (2 ^ n * θ)) ^ 2 - 1 := by
            have : 2 ^ (n + 1) * θ = 2 * (2 ^ n * θ) := by ring
            rw [this, Real.cos_two_mul]
          rw [hdouble]
          have h1mc : 1 - (2 * (Real.cos (2 ^ n * θ)) ^ 2 - 1) =
              2 * (1 - Real.cos (2 ^ n * θ)) *
                (1 + Real.cos (2 ^ n * θ)) := by ring
          rw [h1mc]
          have hge : 2 * (1 - Real.cos (2 ^ n * θ)) *
              (1 + Real.cos (2 ^ n * θ)) ≥
              2 * (1 - Real.cos (2 ^ n * θ)) := by
            have : 1 + Real.cos (2 ^ n * θ) ≥ 1 := by linarith
            nlinarith [Real.cos_le_one (2 ^ n * θ)]
          calc 2 * (1 - Real.cos (2 ^ n * θ)) *
                (1 + Real.cos (2 ^ n * θ))
              ≥ 2 * (1 - Real.cos (2 ^ n * θ)) := hge
            _ ≥ 2 * ((2 : ℝ) ^ n * (1 - Real.cos θ)) := by
                nlinarith
            _ = (2 : ℝ) ^ (n + 1) * (1 - Real.cos θ) := by
                rw [pow_succ]; ring
      have h1mc_pos : (0 : ℝ) < 1 - Real.cos θ := by linarith
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one h1mc_pos
        (show (1 : ℝ) / 2 < 1 from by norm_num)
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hgt1 : (2 : ℝ) ^ k * (1 - Real.cos θ) > 1 := by
        have hinv : ((1 : ℝ) / 2) ^ k = ((2 : ℝ) ^ k)⁻¹ := by
          rw [one_div, inv_pow]
        rw [hinv] at hk
        calc (1 : ℝ) = (2 : ℝ) ^ k * ((2 : ℝ) ^ k)⁻¹ :=
              (mul_inv_cancel₀ (ne_of_gt h2k_pos)).symm
          _ < (2 : ℝ) ^ k * (1 - Real.cos θ) :=
              mul_lt_mul_of_pos_left hk h2k_pos
      have := hbound k
      linarith [hall k]
    obtain ⟨k, hk_cos⟩ := hexists
    set n := (2 : ℕ) ^ k with hn_def
    have hcast : (2 : ℝ) ^ k = (↑n : ℝ) := by
      simp [hn_def, Nat.cast_pow]
    rw [hcast] at hk_cos
    have hpow_in_N : givensRotation12 (↑n * θ) ∈ N := by
      rw [givensRotation12_pow]
      exact Subgroup.pow_mem N hg12_in_N n
    set ψ := (↑n : ℝ) * θ with hψ_def
    by_cases hcos_m1 : Real.cos ψ = -1
    ·
      have htr : Matrix.trace (givensRotation12 ψ).val = -1 := by
        rw [so3_trace_givens12, hcos_m1]; ring
      exact ⟨givensRotation12 ψ, hpow_in_N, htr⟩
    ·
      exact so3_pi_from_half_turn N hN ψ
        hpow_in_N hk_cos (Or.inl hcos_m1)

end SO3Simplicity

private lemma connected_group_no_proper_finite_index
    {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [ConnectedSpace G]
    (H : Subgroup G) [H.FiniteIndex]
    (hclosed : IsClosed (H : Set G)) :
    H = ⊤ := by
  have hopen : IsOpen (H : Set G) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex H hclosed
  have hclopen : IsClopen (H : Set G) := ⟨hclosed, hopen⟩
  have hne : (H : Set G).Nonempty := ⟨1, H.one_mem⟩
  have huniv : (H : Set G) = Set.univ := hclopen.eq_univ hne
  rw [eq_top_iff]
  intro x _
  show x ∈ H
  rw [← SetLike.mem_coe]
  rw [huniv]
  exact Set.mem_univ x

private lemma so3_no_proper_normal_subgroup
    (N : Subgroup (SpecialOrthogonalGroup 3))
    (hN : N.Normal) (hne : N ≠ ⊥) : N = ⊤ := by
  have ⟨R, hR_mem, hR_ne⟩ : ∃ R ∈ N, R ≠ 1 := by
    by_contra h
    push_neg at h
    apply hne
    ext x
    simp only [Subgroup.mem_bot]
    constructor
    · intro hx; exact h x hx
    · intro hx; rw [hx]; exact N.one_mem
  have hpi := so3_iterate_to_pi_rotation N hN ⟨R, hR_mem, hR_ne⟩
  exact so3_pi_rotations_cover_all_traces N hN hpi

private lemma su2_simple
    (N : Subgroup (SpecialUnitaryGroup 2)) (hN : N.Normal)
    (hcl : IsClosed (N : Set (SpecialUnitaryGroup 2)))
    (hconn : ConnectedSpace N) :
    N = ⊥ ∨ N = ⊤ := by
  obtain ⟨ρ, hρ_surj, hker_card⟩ := SpecialOrthogonalGroup.SU2_double_covers_SO3
  have hρN_normal : (N.map ρ).Normal := hN.map ρ hρ_surj
  have hker_fin : Set.Finite (ρ.ker : Set (SpecialUnitaryGroup 2)) :=
    Set.finite_of_ncard_ne_zero (by rw [hker_card]; omega)
  by_cases hbot : N.map ρ = ⊥
  ·
    left
    rw [Subgroup.map_eq_bot_iff] at hbot
    have hN_fin : Set.Finite (N : Set (SpecialUnitaryGroup 2)) :=
      hker_fin.subset hbot
    rw [eq_bot_iff]
    intro x hx
    rw [Subgroup.mem_bot]
    by_contra hne
    have hnt : Set.Nontrivial (N : Set (SpecialUnitaryGroup 2)) :=
      ⟨1, N.one_mem, x, hx, fun h => hne h.symm⟩
    have hpc : IsPreconnected (N : Set (SpecialUnitaryGroup 2)) :=
      isPreconnected_iff_preconnectedSpace.mpr hconn.toPreconnectedSpace
    haveI : T2Space (SpecialUnitaryGroup 2) := instT2SpaceSubtype
    exact (hpc.infinite_of_nontrivial hnt).not_finite hN_fin
  ·
    right
    have hρN_top : N.map ρ = ⊤ :=
      so3_no_proper_normal_subgroup (N.map ρ) hρN_normal hbot
    have hfin_quot : Finite (SpecialUnitaryGroup 2 ⧸ N) := by
      haveI : Finite ρ.ker := hker_fin.to_subtype
      apply Finite.of_surjective
        (fun (k : ρ.ker) =>
          QuotientGroup.mk' N (k : SpecialUnitaryGroup 2))
      intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
      have hg_in : ρ g ∈ N.map ρ := by
        rw [hρN_top]; exact Subgroup.mem_top _
      obtain ⟨n, hn_mem, hn_eq⟩ := Subgroup.mem_map.mp hg_in
      refine ⟨⟨n⁻¹ * g, MonoidHom.mem_ker.mpr ?_⟩, ?_⟩
      · rw [map_mul, map_inv, hn_eq, inv_mul_cancel]
      ·
        rw [QuotientGroup.mk'_eq_mk']
        have hmem : g⁻¹ * n * g ∈ N := by
          have := hN.conj_mem n hn_mem g⁻¹
          rwa [inv_inv] at this
        exact ⟨g⁻¹ * n * g, hmem, by group⟩
    haveI : N.FiniteIndex := ⟨Subgroup.index_ne_zero_of_finite⟩
    haveI : IsTopologicalGroup (SpecialUnitaryGroup 2) :=
      { continuous_mul := by
          apply Continuous.subtype_mk
          exact continuous_subtype_val.fst'.matrix_mul
            continuous_subtype_val.snd'
        continuous_inv := by
          apply Continuous.subtype_mk
          exact continuous_subtype_val.matrix_conjTranspose }
    haveI : ConnectedSpace (SpecialUnitaryGroup 2) :=
      SpecialUnitaryGroup.connected 2 (by omega)
    exact connected_group_no_proper_finite_index N hcl

set_option maxHeartbeats 1600000 in
private lemma sun_center_finite (n : ℕ) (hn : 2 ≤ n) :
    Finite (Subgroup.center (SpecialUnitaryGroup n)) := by
  haveI : NeZero n := ⟨by omega⟩
  let suToSL (g : SpecialUnitaryGroup n) :
      Matrix.SpecialLinearGroup (Fin n) ℂ :=
    ⟨g.val, g.prop.2⟩
  have hsuToSL_inj : Function.Injective suToSL := by
    intro g h hgh
    have := congr_arg Subtype.val hgh
    exact Subtype.ext this
  haveI : Finite (Subgroup.center
      (Matrix.SpecialLinearGroup (Fin n) ℂ)) := by
    exact Finite.of_equiv _
      (Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity'
        (R := ℂ) (n := Fin n)
        ⟨0, by omega⟩).symm.toEquiv
  apply Finite.of_injective
    (f := fun (g : Subgroup.center
        (SpecialUnitaryGroup n)) =>
      (⟨suToSL g, by
        have hcomm_su : ∀ h : SpecialUnitaryGroup n,
            h.val * g.val.val = g.val.val * h.val :=
          fun h => congr_arg Subtype.val
            (Subgroup.mem_center_iff.mp g.prop h)
        have hoff : ∀ (r s : Fin n), r ≠ s → g.val.val r s = 0 := by
          intro r s hrs
          let dv : Fin n → ℂ := fun k =>
            if k = r then Complex.I
            else if k = s then -Complex.I else 1
          have hDu : Matrix.diagonal dv *
              Matrix.conjTranspose (Matrix.diagonal dv) = 1 := by
            rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
            ext a b
            simp only [Pi.star_apply, Pi.mul_apply,
              Matrix.diagonal_apply, Matrix.one_apply]
            split_ifs with hab
            · subst hab; simp only [dv]
              split_ifs <;> simp [Complex.mul_conj']
              all_goals norm_num [Complex.normSq, Complex.I_re, Complex.I_im]
            · rfl
          have hDd : (Matrix.diagonal dv).det = 1 := by
            simp only [Matrix.det_diagonal]
            have hmr := Finset.mem_univ r
            have hms : s ∈ Finset.univ.erase r :=
              Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩
            calc ∏ k, dv k
                = dv r * ∏ k ∈ Finset.univ.erase r, dv k := by
                  rw [← Finset.mul_prod_erase _ _ hmr]
              _ = dv r * (dv s * ∏ k ∈
                    (Finset.univ.erase r).erase s, dv k) := by
                  congr 1; rw [← Finset.mul_prod_erase _ _ hms]
              _ = 1 := by
                  simp only [dv, if_pos rfl, if_neg hrs,
                    if_neg (Ne.symm hrs), ite_true, ite_false]
                  rw [Finset.prod_eq_one (fun k hk => by
                    simp only [Finset.mem_erase] at hk
                    simp [dv, hk.1, hk.2.1])]
                  simp [Complex.I_sq]
          let D : SpecialUnitaryGroup n :=
            ⟨Matrix.diagonal dv, hDu, hDd⟩
          have h1 := congr_fun (congr_fun (hcomm_su D) r) s
          simp only [Matrix.mul_apply] at h1
          rw [show ∑ k, (Matrix.diagonal dv) r k * g.val.val k s =
            dv r * g.val.val r s from by
            simp [Matrix.diagonal_apply, Finset.sum_ite_eq',
              Finset.mem_univ]] at h1
          rw [show ∑ k, g.val.val r k * (Matrix.diagonal dv) k s =
            g.val.val r s * dv s from by
            simp [Matrix.diagonal_apply, Finset.sum_ite_eq',
              Finset.mem_univ]] at h1
          simp only [dv, if_pos rfl, if_neg hrs,
            if_neg (Ne.symm hrs), ite_true, ite_false] at h1
          have h2 : (2 : ℂ) * (Complex.I * g.val.val r s) = 0 := by
            have : Complex.I * g.val.val r s +
              Complex.I * g.val.val r s = 0 := by
              linear_combination h1
            linear_combination this
          rcases mul_eq_zero.mp h2 with h | h
          · norm_num at h
          · exact (mul_eq_zero.mp h).resolve_left Complex.I_ne_zero
        have hdiag : ∀ (r s : Fin n),
            g.val.val r r = g.val.val s s := by
          intro r s; by_cases hrs : r = s
          · subst hrs; rfl
          ·
            have key : ∀ h : SpecialUnitaryGroup n,
                g.val.val r r * h.val r s =
                h.val r s * g.val.val s s := by
              intro h
              have hc := congr_fun (congr_fun (hcomm_su h) r) s
              simp only [Matrix.mul_apply] at hc
              have lhs_eq : ∀ k, h.val r k * g.val.val k s =
                  if k = s then h.val r s * g.val.val s s
                  else 0 := fun k => by
                by_cases hk : k = s
                · rw [hk, if_pos rfl]
                · rw [hoff k s hk, mul_zero, if_neg hk]
              have rhs_eq : ∀ k, g.val.val r k * h.val k s =
                  if k = r then g.val.val r r * h.val r s
                  else 0 := fun k => by
                by_cases hk : k = r
                · rw [hk, if_pos rfl]
                · rw [hoff r k (Ne.symm hk), zero_mul, if_neg hk]
              have hlhs : ∑ k, h.val r k * g.val.val k s =
                  h.val r s * g.val.val s s :=
                (Finset.sum_eq_single s
                  (fun k _ hk => by rw [lhs_eq, if_neg hk])
                  (fun h => absurd (Finset.mem_univ s) h)).trans
                  (by rw [lhs_eq, if_pos rfl])
              have hrhs : ∑ k, g.val.val r k * h.val k s =
                  g.val.val r r * h.val r s :=
                (Finset.sum_eq_single r
                  (fun k _ hk => by rw [rhs_eq, if_neg hk])
                  (fun h => absurd (Finset.mem_univ r) h)).trans
                  (by rw [rhs_eq, if_pos rfl])
              rw [hlhs, hrhs] at hc; exact hc.symm
            set R : Matrix (Fin n) (Fin n) ℂ := fun a b =>
              if a = r ∧ b = s then 1
              else if a = s ∧ b = r then -1
              else if a = b ∧ a ≠ r ∧ a ≠ s then 1
              else 0 with hR_def
            have hR_entry : ∀ a k, R a k =
                if a = r ∧ k = s then 1
                else if a = s ∧ k = r then -1
                else if a = k ∧ a ≠ r ∧ a ≠ s then 1
                else 0 := fun a k => by rw [hR_def]
            have hRreal : ∀ a b,
                star (R a b) = R a b := fun a b => by
              simp only [hR_entry]; split_ifs <;> simp
            have hRu : R * Matrix.conjTranspose R = 1 := by
              ext a b
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
                Matrix.one_apply]
              simp_rw [hRreal]
              have hRsq : ∀ a b, ∑ k, R a k * R b k =
                  if a = b then 1 else 0 := by
                intro a b
                by_cases hab : a = b
                · rw [if_pos hab, hab]
                  have hsub : ∀ k, R b k * R b k =
                      if b = r then (if k = s then 1 else 0)
                      else if b = s then (if k = r then 1 else 0)
                      else (if b = k then 1 else 0) := by
                    intro k; simp only [hR_def]
                    by_cases hbr : b = r <;> by_cases hbs : b = s <;>
                      by_cases hkr : k = r <;> by_cases hks : k = s <;>
                      simp_all <;> ring
                  simp_rw [hsub]
                  split_ifs with hbr hbs
                  · exact Fintype.sum_ite_eq' s _
                  · exact Fintype.sum_ite_eq' r _
                  ·
                    have : (fun k => if b = k then (1:ℂ) else 0) =
                        fun k => if k = b then 1 else 0 := by
                      ext k; exact if_congr eq_comm rfl rfl
                    rw [this]; exact Fintype.sum_ite_eq' b _
                · rw [if_neg hab]
                  apply Finset.sum_eq_zero
                  intro k _; simp only [hR_def]
                  by_cases har : a = r <;> by_cases hbr : b = r <;>
                    by_cases has' : a = s <;> by_cases hbs : b = s <;>
                    by_cases hkr : k = r <;> by_cases hks : k = s
                  all_goals simp_all
                  all_goals first | ring | (intro h; simp_all)
              simp_rw [hRsq]
            have hRd : R.det = 1 := by
              rw [Matrix.det_apply',
                ← Finset.add_sum_erase _ _
                  (Finset.mem_univ (Equiv.swap r s))]
              rw [show ∑ σ ∈ Finset.univ.erase (Equiv.swap r s),
                ↑(Equiv.Perm.sign σ) * ∏ i, R (σ i) i = 0 from by
                apply Finset.sum_eq_zero; intro σ hσ
                rw [Finset.mem_erase] at hσ
                suffices ∏ i, R (σ i) i = 0 by
                  rw [this, mul_zero]
                by_contra hne
                exact hσ.1 (Equiv.ext fun i => by
                  have hpi : R (σ i) i ≠ 0 := fun h0 =>
                    hne (Finset.prod_eq_zero (Finset.mem_univ i) h0)
                  by_cases hir : i = r
                  ·
                    rw [hir]; rw [hir] at hpi
                    rw [Equiv.swap_apply_left]
                    by_contra hne2
                    apply hpi
                    rw [hR_entry]
                    simp [hrs, Ne.symm hrs, hne2]
                  · by_cases his : i = s
                    ·
                      rw [his]; rw [his] at hpi
                      rw [Equiv.swap_apply_right]
                      by_contra hne2
                      apply hpi
                      rw [hR_entry]
                      simp [hrs, Ne.symm hrs, hne2]
                    ·
                      rw [Equiv.swap_apply_of_ne_of_ne hir his]
                      by_contra hne2
                      apply hpi
                      rw [hR_entry]
                      simp [hir, his, hne2])]
              rw [add_zero, Equiv.Perm.sign_swap hrs]
              simp only [Units.val_neg, Units.val_one,
                Int.cast_neg, Int.cast_one]
              rw [← Finset.mul_prod_erase _ _
                    (Finset.mem_univ r),
                ← Finset.mul_prod_erase _ _
                  (Finset.mem_erase.mpr
                    ⟨Ne.symm hrs, Finset.mem_univ s⟩)]
              simp only [Equiv.swap_apply_left,
                Equiv.swap_apply_right, hR_entry]
              simp only [hrs, Ne.symm hrs, and_self, ite_true,
                and_true, ite_false, and_false, not_true,
                not_false_eq_true]
              rw [Finset.prod_eq_one fun k hk => by
                simp only [Finset.mem_erase] at hk
                have hks : k ≠ s := hk.1
                have hkr : k ≠ r := hk.2.1
                rw [Equiv.swap_apply_of_ne_of_ne hkr hks]
                simp only [hR_def]
                simp [hkr, hks]]
              ring
            let Rsu : SpecialUnitaryGroup n := ⟨R, hRu, hRd⟩
            have hRrs : Rsu.val r s = 1 := by
              show R r s = 1
              rw [hR_entry]; simp [hrs]
            have := key Rsu
            rw [hRrs, mul_one, one_mul] at this; exact this
        have hscalar : g.val.val ∈
            Set.range (Matrix.scalar (Fin n)) :=
          ⟨g.val.val ⟨0, by omega⟩ ⟨0, by omega⟩,
           Matrix.ext fun a b => by
            simp only [Matrix.scalar_apply, Matrix.diagonal_apply]
            split_ifs with hab
            · subst hab; exact (hdiag _ _).symm
            · exact (hoff a b hab).symm⟩
        obtain ⟨c, hc⟩ := hscalar
        rw [Subgroup.mem_center_iff]; intro k
        apply Subtype.ext
        simp only [Matrix.SpecialLinearGroup.coe_mul]
        rw [← hc]
        exact (Matrix.scalar_commute c
          (Commute.all c) k.val).symm⟩ :
        Subgroup.center
          (Matrix.SpecialLinearGroup (Fin n) ℂ)))
  intro ⟨g, hg⟩ ⟨h, hh⟩ heq
  simp only [Subtype.mk.injEq] at heq
  exact Subtype.ext (hsuToSL_inj heq)

theorem normal_subgroup_ncard_two_le_center {G : Type*} [Group G]
    (K : Subgroup G) [hK : K.Normal] (hcard : Set.ncard (K : Set G) = 2) :
    K ≤ Subgroup.center G := by
  intro k hk
  rw [Subgroup.mem_center_iff]
  intro g
  by_cases hk1 : k = 1
  · subst hk1; simp
  · have hpair_sub : ({1, k} : Set G) ⊆ (K : Set G) := by
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hxk
      · exact K.one_mem
      · rw [Set.mem_singleton_iff.mp hxk]; exact hk
    have hK_fin : Set.Finite (K : Set G) :=
      Set.finite_of_ncard_ne_zero (by rw [hcard]; omega)
    have hpair_card : Set.ncard ({1, k} : Set G) = 2 :=
      Set.ncard_pair (Ne.symm hk1)
    have hpair_eq : ({1, k} : Set G) = (K : Set G) :=
      Set.eq_of_subset_of_ncard_le hpair_sub (by rw [hcard, hpair_card]) hK_fin
    have hconj_mem : g * k * g⁻¹ ∈ ({1, k} : Set G) := by
      rw [hpair_eq]
      exact hK.conj_mem k hk g
    rcases Set.mem_insert_iff.mp hconj_mem with hconj1 | hconjk
    · exfalso
      apply hk1
      calc k = g⁻¹ * (g * k * g⁻¹) * g := by group
        _ = g⁻¹ * 1 * g := by rw [hconj1]
        _ = 1 := by group
    · have hgk : g * k * g⁻¹ = k := Set.mem_singleton_iff.mp hconjk
      calc g * k = (g * k * g⁻¹) * g := by group
        _ = k * g := by rw [hgk]

theorem so3_center_eq_bot :
    Subgroup.center (SpecialOrthogonalGroup 3) = ⊥ := by
  by_contra hne
  have htop : Subgroup.center (SpecialOrthogonalGroup 3) = ⊤ :=
    so3_no_proper_normal_subgroup _ inferInstance hne
  apply so_non_abelian 3 (by omega)
  intro g h
  have hg : g ∈ Subgroup.center (SpecialOrthogonalGroup 3) := by
    rw [htop]; exact Subgroup.mem_top g
  exact (Subgroup.mem_center_iff.mp hg h).symm

example : (1 : SpecialOrthogonalGroup 3) ∈ Subgroup.center (SpecialOrthogonalGroup 3) :=
  (Subgroup.center (SpecialOrthogonalGroup 3)).one_mem

theorem su2_center_ncard :
    Set.ncard (Subgroup.center (SpecialUnitaryGroup 2) : Set (SpecialUnitaryGroup 2)) = 2 := by
  obtain ⟨ρ, hρ_surj, hker_card⟩ := SpecialOrthogonalGroup.SU2_double_covers_SO3
  have hker_eq : ρ.ker = Subgroup.center (SpecialUnitaryGroup 2) := by
    apply le_antisymm
    · exact normal_subgroup_ncard_two_le_center ρ.ker hker_card
    · intro z hz
      rw [MonoidHom.mem_ker, ← Subgroup.mem_bot, ← so3_center_eq_bot, Subgroup.mem_center_iff]
      intro y
      obtain ⟨g, rfl⟩ := hρ_surj y
      rw [← map_mul, Subgroup.mem_center_iff.mp hz g, map_mul]
  rw [← hker_eq]
  exact hker_card

theorem su2_center_ne_bot_and_ne_top :
    Subgroup.center (SpecialUnitaryGroup 2) ≠ ⊥ ∧
      Subgroup.center (SpecialUnitaryGroup 2) ≠ ⊤ := by
  constructor
  · intro hbot
    have hcard := su2_center_ncard
    rw [hbot, Subgroup.coe_bot, Set.ncard_singleton] at hcard
    omega
  · intro htop
    apply su_non_abelian 2 (by omega)
    intro g h
    have hg : g ∈ Subgroup.center (SpecialUnitaryGroup 2) := by
      rw [htop]; exact Subgroup.mem_top g
    exact (Subgroup.mem_center_iff.mp hg h).symm

theorem su2_normal_above_center_dichotomy
    (N : Subgroup (SpecialUnitaryGroup 2)) (hN : N.Normal)
    (hZ : Subgroup.center (SpecialUnitaryGroup 2) ≤ N) :
    N = Subgroup.center (SpecialUnitaryGroup 2) ∨ N = ⊤ := by
  obtain ⟨ρ, hρ_surj, hker_card⟩ := SpecialOrthogonalGroup.SU2_double_covers_SO3
  have hker_le_Z : ρ.ker ≤ Subgroup.center (SpecialUnitaryGroup 2) :=
    normal_subgroup_ncard_two_le_center ρ.ker hker_card
  have hρN_normal : (N.map ρ).Normal := hN.map ρ hρ_surj
  by_cases hbot : N.map ρ = ⊥
  · left
    rw [Subgroup.map_eq_bot_iff] at hbot
    exact le_antisymm (hbot.trans hker_le_Z) hZ
  · right
    have htop : N.map ρ = ⊤ := so3_no_proper_normal_subgroup (N.map ρ) hρN_normal hbot
    rw [eq_top_iff]
    intro g _
    have hg_in : ρ g ∈ N.map ρ := by rw [htop]; exact Subgroup.mem_top _
    obtain ⟨n, hn_mem, hn_eq⟩ := Subgroup.mem_map.mp hg_in
    have hker_mem : n⁻¹ * g ∈ ρ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hn_eq, inv_mul_cancel]
    have hg_eq : g = n * (n⁻¹ * g) := by group
    rw [hg_eq]
    exact N.mul_mem hn_mem (hZ (hker_le_Z hker_mem))

theorem psu2_simple :
    ∀ (M : Subgroup (SpecialUnitaryGroup 2 ⧸ Subgroup.center
        (SpecialUnitaryGroup 2))),
      M.Normal → M = ⊥ ∨ M = ⊤ := by
  intro M hM
  set Z := Subgroup.center (SpecialUnitaryGroup 2)
  let π := QuotientGroup.mk' Z
  have hπ_surj : Function.Surjective π := QuotientGroup.mk'_surjective Z
  have hπ_ker : π.ker = Z := QuotientGroup.ker_mk' Z
  have hN_normal : (M.comap π).Normal := hM.comap π
  have hker_le : π.ker ≤ M.comap π := fun z hz => by
    rw [Subgroup.mem_comap, MonoidHom.mem_ker.mp hz]
    exact M.one_mem
  have hZ_le : Z ≤ M.comap π := (le_of_eq hπ_ker.symm).trans hker_le
  have hmap_comap : (M.comap π).map π = M :=
    Subgroup.map_comap_eq_self_of_surjective hπ_surj M
  rcases su2_normal_above_center_dichotomy (M.comap π) hN_normal hZ_le with hN_eq_Z | hN_eq_top
  · left
    rw [← hmap_comap, hN_eq_Z, Subgroup.map_eq_bot_iff]
    exact le_of_eq hπ_ker.symm
  · right
    rw [← hmap_comap, hN_eq_top]
    exact Subgroup.map_top_of_surjective π hπ_surj

theorem psu2_normal_ne_bot_eq_top
    (M : Subgroup (SpecialUnitaryGroup 2 ⧸ Subgroup.center (SpecialUnitaryGroup 2)))
    (hM : M.Normal) (hne : M ≠ ⊥) : M = ⊤ :=
  (psu2_simple M hM).resolve_left hne

theorem psu2_non_abelian :
    ¬ ∀ (x y : SpecialUnitaryGroup 2 ⧸ Subgroup.center (SpecialUnitaryGroup 2)),
      x * y = y * x := by
  intro hcomm
  obtain ⟨ρ, hρ_surj, _⟩ := SpecialOrthogonalGroup.SU2_double_covers_SO3
  have hZ_le_ker : Subgroup.center (SpecialUnitaryGroup 2) ≤ ρ.ker := by
    intro z hz
    rw [MonoidHom.mem_ker, ← Subgroup.mem_bot, ← so3_center_eq_bot, Subgroup.mem_center_iff]
    intro y
    obtain ⟨g, rfl⟩ := hρ_surj y
    rw [← map_mul, Subgroup.mem_center_iff.mp hz g, map_mul]
  apply so_non_abelian 3 (by omega)
  intro A B
  obtain ⟨g, rfl⟩ := hρ_surj A
  obtain ⟨h, rfl⟩ := hρ_surj B
  let Z := Subgroup.center (SpecialUnitaryGroup 2)
  let π := QuotientGroup.mk' Z
  have hπ_eq : π (h * g) = π (g * h) := by
    rw [map_mul, map_mul, hcomm (π h) (π g)]
  obtain ⟨z, hz_mem, hz_eq⟩ := (QuotientGroup.mk'_eq_mk' Z).mp hπ_eq
  have hρz : ρ z = 1 := MonoidHom.mem_ker.mp (hZ_le_ker hz_mem)
  calc ρ g * ρ h = ρ (g * h) := (map_mul ρ g h).symm
    _ = ρ (h * g * z) := by rw [hz_eq]
    _ = ρ (h * g) * ρ z := map_mul ρ (h * g) z
    _ = ρ h * ρ g := by rw [hρz, mul_one, map_mul]

theorem psu2_center_eq_bot :
    Subgroup.center (SpecialUnitaryGroup 2 ⧸ Subgroup.center (SpecialUnitaryGroup 2)) = ⊥ := by
  rcases psu2_simple
      (Subgroup.center (SpecialUnitaryGroup 2 ⧸ Subgroup.center (SpecialUnitaryGroup 2)))
      inferInstance with hbot | htop
  · exact hbot
  · exfalso
    apply psu2_non_abelian
    intro x y
    have hx : x ∈ Subgroup.center
        (SpecialUnitaryGroup 2 ⧸ Subgroup.center (SpecialUnitaryGroup 2)) := by
      rw [htop]; exact Subgroup.mem_top x
    exact (Subgroup.mem_center_iff.mp hx y).symm

theorem su2_square_surjective :
    Function.Surjective (fun U : SpecialUnitaryGroup 2 => U ^ 2) := by
  intro U
  obtain ⟨n, θ, hn, _, _, hU, _⟩ :=
    SpecialUnitaryGroup.SU2.exists_unit_axis_angle_toR4 U
  let u : SpecialUnitaryGroup.SU2.S2 :=
    ⟨n, mem_sphere_zero_iff_norm.mpr hn⟩
  refine ⟨SpecialUnitaryGroup.SU2.su2AxisAngle u (θ / 2), ?_⟩
  change SpecialUnitaryGroup.SU2.su2AxisAngle u (θ / 2) ^ 2 = U
  rw [pow_two, ← SpecialUnitaryGroup.SU2.su2AxisAngle_add,
    show θ / 2 + θ / 2 = θ by ring]
  apply SpecialUnitaryGroup.SU2.toR4_injective
  rw [SpecialUnitaryGroup.SU2.toR4_su2AxisAngle]
  exact hU.symm

theorem su2_center_sq_eq_one (z : SpecialUnitaryGroup 2)
    (hz : z ∈ Subgroup.center (SpecialUnitaryGroup 2)) : z ^ 2 = 1 := by
  have hcard : Nat.card (Subgroup.center (SpecialUnitaryGroup 2)) = 2 :=
    su2_center_ncard
  have h := @pow_card_eq_one' (Subgroup.center (SpecialUnitaryGroup 2)) _
    ⟨z, hz⟩
  rw [hcard] at h
  exact congrArg Subtype.val h

theorem su2_normal_noncentral_eq_top
    (N : Subgroup (SpecialUnitaryGroup 2)) (hN : N.Normal)
    (hcentral : ¬ N ≤ Subgroup.center (SpecialUnitaryGroup 2)) : N = ⊤ := by
  let π := QuotientGroup.mk' (Subgroup.center (SpecialUnitaryGroup 2))
  have hmap : N.map π = ⊤ := by
    rcases psu2_simple (N.map π)
        (hN.map π (QuotientGroup.mk'_surjective _)) with hbot | htop
    · exact False.elim (hcentral (by
        rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hbot))
    · exact htop
  exact SpecialUnitaryNormalReduction.eq_top_of_map_center_eq_top N 2
    su2_square_surjective su2_center_sq_eq_one hmap

assert_pure_kernel su2_square_surjective
assert_pure_kernel su2_center_sq_eq_one
assert_pure_kernel su2_normal_noncentral_eq_top

theorem sun_normal_noncentral_eq_top (n : ℕ) (hn : 2 ≤ n)
    (N : Subgroup (SpecialUnitaryGroup n)) (hN : N.Normal)
    (hcentral : ¬ N ≤ Subgroup.center (SpecialUnitaryGroup n)) : N = ⊤ := by
  letI : N.Normal := hN
  exact SpecialUnitaryNormalReduction.normal_noncentral_eq_top_of_su2
    su2_normal_noncentral_eq_top hn N hcentral

private theorem psu_simple_axiom (n : ℕ) (_hn : 2 ≤ n) :
    ∀ (M : Subgroup (SpecialUnitaryGroup n ⧸ Subgroup.center
        (SpecialUnitaryGroup n))), M.Normal → M = ⊥ ∨ M = ⊤ := by
  exact SpecialUnitaryNormalReduction.quotient_center_simple_of_normal_dichotomy
    (sun_normal_noncentral_eq_top n _hn)

private lemma psu_simple (n : ℕ) (hn : 2 ≤ n) :
    ∀ (M : Subgroup (SpecialUnitaryGroup n ⧸ Subgroup.center
        (SpecialUnitaryGroup n))), M.Normal → M = ⊥ ∨ M = ⊤ :=
  psu_simple_axiom n hn

theorem psu_algebraically_simple (n : ℕ) (hn : 2 ≤ n) :
    ∀ (M : Subgroup (SpecialUnitaryGroup n ⧸ Subgroup.center
        (SpecialUnitaryGroup n))), M.Normal → M = ⊥ ∨ M = ⊤ :=
  psu_simple n hn

example : ∀ M : Subgroup (SpecialUnitaryGroup 3 ⧸ Subgroup.center
    (SpecialUnitaryGroup 3)), M.Normal → M = ⊥ ∨ M = ⊤ :=
  psu_algebraically_simple 3 (by norm_num)

example : ∃ N : Subgroup (SpecialUnitaryGroup 2),
    N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ :=
  ⟨Subgroup.center _, inferInstance, su2_center_ne_bot_and_ne_top⟩

assert_pure_kernel sun_normal_noncentral_eq_top
assert_pure_kernel psu_simple_axiom
assert_pure_kernel psu_simple
assert_pure_kernel psu_algebraically_simple

private lemma sun_simple (n : ℕ) (hn : 3 ≤ n) :
    ∀ (N : Subgroup (SpecialUnitaryGroup n)), N.Normal →
      IsClosed (N : Set (SpecialUnitaryGroup n)) →
      ConnectedSpace N → N = ⊥ ∨ N = ⊤ := by
  intro N hN hcl hconn
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  · right
    have ⟨g, hg_mem, hg_ne⟩ : ∃ g ∈ N, g ≠ 1 := by
      by_contra h; push_neg at h; apply hbot
      ext x; simp only [Subgroup.mem_bot]
      exact ⟨fun hx => h x hx, fun hx => hx ▸ N.one_mem⟩
    have hN_inf : Set.Infinite (N : Set (SpecialUnitaryGroup n)) := by
      have hnt : Set.Nontrivial (N : Set (SpecialUnitaryGroup n)) :=
        ⟨1, N.one_mem, g, hg_mem, fun h => hg_ne h.symm⟩
      have hpc : IsPreconnected (N : Set (SpecialUnitaryGroup n)) :=
        isPreconnected_iff_preconnectedSpace.mpr
          hconn.toPreconnectedSpace
      haveI : T2Space (SpecialUnitaryGroup n) := instT2SpaceSubtype
      exact hpc.infinite_of_nontrivial hnt
    haveI : IsTopologicalGroup (SpecialUnitaryGroup n) :=
      { continuous_mul := by
          apply Continuous.subtype_mk
          exact continuous_subtype_val.fst'.matrix_mul
            continuous_subtype_val.snd'
        continuous_inv := by
          apply Continuous.subtype_mk
          exact continuous_subtype_val.matrix_conjTranspose }
    haveI : ConnectedSpace (SpecialUnitaryGroup n) :=
      SpecialUnitaryGroup.connected n (by omega)
    set Z := Subgroup.center (SpecialUnitaryGroup n)
    let π := QuotientGroup.mk' Z
    have hπN_normal : (N.map π).Normal :=
      hN.map π (QuotientGroup.mk'_surjective Z)
    haveI : Finite Z := sun_center_finite n (by omega)
    rcases psu_simple n (by omega) (N.map π) hπN_normal with
      hπbot | hπtop
    ·
      exfalso
      rw [Subgroup.map_eq_bot_iff] at hπbot
      rw [QuotientGroup.ker_mk'] at hπbot
      have hN_le_Z : (N : Set (SpecialUnitaryGroup n)) ⊆ Z :=
        hπbot
      exact hN_inf (Set.toFinite (Z : Set _) |>.subset hN_le_Z)
    ·
      have hfin_quot : Finite (SpecialUnitaryGroup n ⧸ N) := by
        apply Finite.of_surjective
          (fun (z : Z) => QuotientGroup.mk' N (z : SpecialUnitaryGroup n))
        intro q
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
        have hg_in : π g ∈ N.map π := by
          rw [hπtop]; exact Subgroup.mem_top _
        obtain ⟨a, ha_mem, ha_eq⟩ :=
          Subgroup.mem_map.mp hg_in
        have hmem : a⁻¹ * g ∈ Z := by
          have hker : (QuotientGroup.mk' Z).ker = Z :=
            QuotientGroup.ker_mk' Z
          rw [← hker, MonoidHom.mem_ker, map_mul, map_inv,
            ha_eq, inv_mul_cancel]
        refine ⟨⟨a⁻¹ * g, hmem⟩, ?_⟩
        rw [QuotientGroup.mk'_eq_mk']
        refine ⟨g⁻¹ * a * g, ?_, by group⟩
        have := hN.conj_mem a ha_mem g⁻¹
        rwa [inv_inv] at this
      haveI : N.FiniteIndex :=
        ⟨Subgroup.index_ne_zero_of_finite⟩
      exact connected_group_no_proper_finite_index N hcl

section MatrixNSS
open scoped Matrix.Norms.L2Operator

private lemma matrix_noSmallSubgroups_real (m : ℕ) :
    ∃ U ∈ nhds (1 : Matrix (Fin m) (Fin m) ℝ),
      ∀ (X : Matrix (Fin m) (Fin m) ℝ), (∀ k : ℕ, X ^ k ∈ U) → X = 1 := by
  haveI : NormedAlgebra ℚ (Matrix (Fin m) (Fin m) ℝ) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  have hexp : HasStrictFDerivAt NormedSpace.exp
      (ContinuousLinearEquiv.refl ℝ (Matrix (Fin m) (Fin m) ℝ) :
        Matrix (Fin m) (Fin m) ℝ →L[ℝ] Matrix (Fin m) (Fin m) ℝ)
      (0 : Matrix (Fin m) (Fin m) ℝ) := by
    convert @hasStrictFDerivAt_exp_zero ℝ (Matrix (Fin m) (Fin m) ℝ) _ _ _ _ <;> rfl
  let e := hexp.toOpenPartialHomeomorph NormedSpace.exp
  have h0_src : (0 : Matrix (Fin m) (Fin m) ℝ) ∈ e.source :=
    hexp.mem_toOpenPartialHomeomorph_source
  have h1_tgt : NormedSpace.exp (0 : Matrix (Fin m) (Fin m) ℝ) ∈ e.target :=
    hexp.image_mem_toOpenPartialHomeomorph_target
  rw [NormedSpace.exp_zero] at h1_tgt
  obtain ⟨r, hr_pos, hr_sub⟩ : ∃ r > 0, Metric.ball 0 r ⊆ e.source := by
    rcases Metric.isOpen_iff.mp e.open_source 0 h0_src with ⟨r, hr, hr_sub⟩
    exact ⟨r, hr, hr_sub⟩
  set halfr := r / 2 with halfr_def
  have halfr_pos : 0 < halfr := by positivity
  have ball_sub : Metric.ball 0 halfr ⊆ e.source := by
    intro x hx; apply hr_sub
    rw [Metric.mem_ball] at hx ⊢; linarith
  set U := e '' (Metric.ball (0 : Matrix (Fin m) (Fin m) ℝ) halfr) with U_def
  have hU_open : IsOpen U := by
    apply e.isOpen_image_of_subset_source (Metric.isOpen_ball) ball_sub
  have h1_U : (1 : Matrix (Fin m) (Fin m) ℝ) ∈ U := by
    rw [U_def]; exact ⟨0, Metric.mem_ball_self halfr_pos,
      (hexp.toOpenPartialHomeomorph_coe ▸ NormedSpace.exp_zero)⟩
  refine ⟨U, hU_open.mem_nhds h1_U, ?_⟩
  intro X hX_pow
  obtain ⟨Y, hY_ball, hY_eq⟩ : ∃ Y ∈ Metric.ball (0 : Matrix (Fin m) (Fin m) ℝ) halfr,
      e Y = X := by
    obtain ⟨Y, hY, hYe⟩ := hX_pow 1
    rw [pow_one] at hYe
    exact ⟨Y, hY, hYe⟩
  have hY_src : Y ∈ e.source := ball_sub hY_ball
  have hY_exp : NormedSpace.exp Y = X := by
    rwa [← hexp.toOpenPartialHomeomorph_coe]
  suffices hsmall : ∀ k : ℕ, k • Y ∈ Metric.ball (0 : Matrix (Fin m) (Fin m) ℝ) halfr by
    by_contra hY_ne
    push_neg at hY_ne
    have hY_norm_pos : 0 < ‖Y‖ := norm_pos_iff.mpr (fun h => by
      apply hY_ne; rw [← hY_exp, h, NormedSpace.exp_zero])
    obtain ⟨k, hk⟩ := exists_nat_gt (halfr / ‖Y‖)
    have hk_bound : halfr < k * ‖Y‖ := by
      rwa [div_lt_iff₀ hY_norm_pos] at hk
    have := Metric.mem_ball.mp (hsmall k)
    simp only [dist_zero_right] at this
    rw [RCLike.norm_nsmul (K := ℝ), nsmul_eq_mul] at this
    linarith
  intro k; induction k with
  | zero =>
    simp only [zero_smul]
    exact Metric.mem_ball.mpr (by simp [halfr_pos])
  | succ k ih =>
    obtain ⟨Z, hZ_ball, hZ_eq⟩ := hX_pow (k + 1)
    have hpow_exp : X ^ (k + 1) = NormedSpace.exp ((k + 1) • Y) := by
      rw [← hY_exp, ← NormedSpace.exp_nsmul]
    have hk_norm : (k : ℝ) * ‖Y‖ < halfr := by
      have h1 := Metric.mem_ball.mp ih
      rwa [dist_zero_right, RCLike.norm_nsmul (K := ℝ), nsmul_eq_mul] at h1
    have hY_norm : ‖Y‖ < halfr := by
      rwa [Metric.mem_ball, dist_zero_right] at hY_ball
    have hsucc_src : (k + 1) • Y ∈ e.source := by
      apply hr_sub; rw [Metric.mem_ball, dist_zero_right]
      rw [RCLike.norm_nsmul (K := ℝ), nsmul_eq_mul, Nat.cast_succ, add_mul, one_mul]
      linarith
    have hZ_src : Z ∈ e.source := ball_sub hZ_ball
    have heq : e Z = e ((k + 1) • Y) := by
      rw [hZ_eq, hpow_exp, hexp.toOpenPartialHomeomorph_coe]
    have hinj := e.injOn hZ_src hsucc_src heq
    rw [← hinj]; exact hZ_ball

private lemma matrix_noSmallSubgroups_complex (m : ℕ) :
    ∃ U ∈ nhds (1 : Matrix (Fin m) (Fin m) ℂ),
      ∀ (X : Matrix (Fin m) (Fin m) ℂ), (∀ k : ℕ, X ^ k ∈ U) → X = 1 := by
  haveI : NormedAlgebra ℚ (Matrix (Fin m) (Fin m) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  have hexp : HasStrictFDerivAt NormedSpace.exp
      (ContinuousLinearEquiv.refl ℂ (Matrix (Fin m) (Fin m) ℂ) :
        Matrix (Fin m) (Fin m) ℂ →L[ℂ] Matrix (Fin m) (Fin m) ℂ)
      (0 : Matrix (Fin m) (Fin m) ℂ) := by
    convert @hasStrictFDerivAt_exp_zero ℂ (Matrix (Fin m) (Fin m) ℂ) _ _ _ _ <;> rfl
  let e := hexp.toOpenPartialHomeomorph NormedSpace.exp
  have h0_src : (0 : Matrix (Fin m) (Fin m) ℂ) ∈ e.source :=
    hexp.mem_toOpenPartialHomeomorph_source
  obtain ⟨r, hr_pos, hr_sub⟩ : ∃ r > 0, Metric.ball 0 r ⊆ e.source := by
    rcases Metric.isOpen_iff.mp e.open_source 0 h0_src with ⟨r, hr, hr_sub⟩
    exact ⟨r, hr, hr_sub⟩
  set halfr := r / 2 with halfr_def
  have halfr_pos : 0 < halfr := by positivity
  have ball_sub : Metric.ball 0 halfr ⊆ e.source := by
    intro x hx; apply hr_sub; rw [Metric.mem_ball] at hx ⊢; linarith
  set U := e '' (Metric.ball (0 : Matrix (Fin m) (Fin m) ℂ) halfr)
  have hU_open : IsOpen U :=
    e.isOpen_image_of_subset_source Metric.isOpen_ball ball_sub
  have h1_U : (1 : Matrix (Fin m) (Fin m) ℂ) ∈ U :=
    ⟨0, Metric.mem_ball_self halfr_pos,
      hexp.toOpenPartialHomeomorph_coe ▸ NormedSpace.exp_zero⟩
  refine ⟨U, hU_open.mem_nhds h1_U, ?_⟩
  intro X hX_pow
  obtain ⟨Y, hY_ball, hY_eq⟩ : ∃ Y ∈ Metric.ball (0 : Matrix (Fin m) (Fin m) ℂ) halfr,
      e Y = X := by
    obtain ⟨Y, hY, hYe⟩ := hX_pow 1; rw [pow_one] at hYe; exact ⟨Y, hY, hYe⟩
  have hY_src : Y ∈ e.source := ball_sub hY_ball
  have hY_exp : NormedSpace.exp Y = X := by
    rwa [← hexp.toOpenPartialHomeomorph_coe]
  suffices hsmall : ∀ k : ℕ, k • Y ∈ Metric.ball (0 : Matrix (Fin m) (Fin m) ℂ) halfr by
    by_contra hY_ne; push_neg at hY_ne
    have hY_norm_pos : 0 < ‖Y‖ := norm_pos_iff.mpr (fun h => by
      apply hY_ne; rw [← hY_exp, h, NormedSpace.exp_zero])
    obtain ⟨k, hk⟩ := exists_nat_gt (halfr / ‖Y‖)
    have hk_bound : halfr < k * ‖Y‖ := by rwa [div_lt_iff₀ hY_norm_pos] at hk
    have := Metric.mem_ball.mp (hsmall k)
    simp only [dist_zero_right] at this
    rw [RCLike.norm_nsmul (K := ℂ), nsmul_eq_mul] at this
    linarith
  intro k; induction k with
  | zero =>
    simp only [zero_smul]
    exact Metric.mem_ball.mpr (by simp [halfr_pos])
  | succ k ih =>
    obtain ⟨Z, hZ_ball, hZ_eq⟩ := hX_pow (k + 1)
    have hpow_exp : X ^ (k + 1) = NormedSpace.exp ((k + 1) • Y) := by
      rw [← hY_exp, ← NormedSpace.exp_nsmul]
    have hk_norm : (k : ℝ) * ‖Y‖ < halfr := by
      have h1 := Metric.mem_ball.mp ih
      rwa [dist_zero_right, RCLike.norm_nsmul (K := ℂ), nsmul_eq_mul] at h1
    have hY_norm : ‖Y‖ < halfr := by
      rwa [Metric.mem_ball, dist_zero_right] at hY_ball
    have hsucc_src : (k + 1) • Y ∈ e.source := by
      apply hr_sub; rw [Metric.mem_ball, dist_zero_right]
      rw [RCLike.norm_nsmul (K := ℂ), nsmul_eq_mul, Nat.cast_succ, add_mul, one_mul]
      linarith
    have hZ_src : Z ∈ e.source := ball_sub hZ_ball
    have heq : e Z = e ((k + 1) • Y) := by
      rw [hZ_eq, hpow_exp, hexp.toOpenPartialHomeomorph_coe]
    rw [← e.injOn hZ_src hsucc_src heq]; exact hZ_ball

end MatrixNSS

instance instIsTopologicalGroupSU (n : ℕ) : IsTopologicalGroup (SpecialUnitaryGroup n) where
  continuous_mul := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.fst'.matrix_mul continuous_subtype_val.snd'
  continuous_inv := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.matrix_conjTranspose

private lemma su_noSmallSubgroups (n : ℕ) :
    ∃ U ∈ @nhds (SpecialUnitaryGroup n) _ 1,
      ∀ H : Subgroup (SpecialUnitaryGroup n), (H : Set (SpecialUnitaryGroup n)) ⊆ U → H = ⊥ := by
  obtain ⟨U_mat, hU_nhds, hU_triv⟩ := matrix_noSmallSubgroups_complex n
  refine ⟨Subtype.val ⁻¹' U_mat,
    continuous_subtype_val.continuousAt.preimage_mem_nhds (by
      convert hU_nhds using 1), ?_⟩
  intro H hH_sub
  ext g
  simp only [Subgroup.mem_bot]
  constructor
  · intro hg_mem
    have hval_pow : ∀ k : ℕ, (g ^ k).val = g.val ^ k := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ, pow_succ]; exact congr_arg (· * g.val) ih
    have hpow : ∀ k : ℕ, g.val ^ k ∈ U_mat := by
      intro k
      have hk_sub := hH_sub (H.pow_mem hg_mem k)
      change (g ^ k).val ∈ U_mat at hk_sub
      rw [hval_pow] at hk_sub
      exact hk_sub
    exact Subtype.ext (hU_triv g.val hpow)
  · intro h; rw [h]; exact H.one_mem

def instCompactSimpleLieGroupSU (n : ℕ) (hn : 2 ≤ n) :
    CompactSimpleLieGroup (SpecialUnitaryGroup n) where
  topGroup := instIsTopologicalGroupSU n
  compact := inferInstance
  connected := SpecialUnitaryGroup.connected n (by omega)
  t2 := instT2SpaceSubtype
  non_abelian := su_non_abelian n hn
  simple := by
    intro N hN_normal hN_closed hN_conn
    rcases eq_or_lt_of_le hn with h2 | h3
    ·
      subst h2
      exact su2_simple N hN_normal hN_closed hN_conn
    ·
      exact sun_simple n h3 N hN_normal hN_closed hN_conn
  noSmallSubgroups := su_noSmallSubgroups n

private theorem son_simple_axiom (n : ℕ) (_hn : 5 ≤ n) :
    ∀ (N : Subgroup (SpecialOrthogonalGroup n)), N.Normal →
      IsClosed (N : Set (SpecialOrthogonalGroup n)) →
      ConnectedSpace N → N = ⊥ ∨ N = ⊤ := by
  intro N hN _hclosed hconnected
  letI : N.Normal := hN
  letI : ConnectedSpace N := hconnected
  exact SpecialOrthogonalNormal.connected_normal_eq_bot_or_top
    so3_no_proper_normal_subgroup _hn N

theorem so_normal_le_center_or_eq_top {n : ℕ} (hn : 5 ≤ n)
    (N : Subgroup (SpecialOrthogonalGroup n)) [N.Normal] :
    N ≤ Subgroup.center (SpecialOrthogonalGroup n) ∨ N = ⊤ :=
  SpecialOrthogonalNormal.normal_le_center_or_eq_top so3_no_proper_normal_subgroup hn N

private lemma son_simple (n : ℕ) (hn : 5 ≤ n) :
    ∀ (N : Subgroup (SpecialOrthogonalGroup n)), N.Normal →
      IsClosed (N : Set (SpecialOrthogonalGroup n)) →
      ConnectedSpace N → N = ⊥ ∨ N = ⊤ :=
  son_simple_axiom n hn

instance instIsTopologicalGroupSO (n : ℕ) : IsTopologicalGroup (SpecialOrthogonalGroup n) where
  continuous_mul := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.fst'.matrix_mul continuous_subtype_val.snd'
  continuous_inv := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.matrix_transpose

private lemma so_noSmallSubgroups (n : ℕ) :
    ∃ U ∈ @nhds (SpecialOrthogonalGroup n) _ 1,
      ∀ H : Subgroup (SpecialOrthogonalGroup n),
        (H : Set (SpecialOrthogonalGroup n)) ⊆ U → H = ⊥ := by
  obtain ⟨U_mat, hU_nhds, hU_triv⟩ := matrix_noSmallSubgroups_real n
  refine ⟨Subtype.val ⁻¹' U_mat,
    continuous_subtype_val.continuousAt.preimage_mem_nhds (by
      convert hU_nhds using 1), ?_⟩
  intro H hH_sub
  ext g
  simp only [Subgroup.mem_bot]
  constructor
  · intro hg_mem
    have hval_pow : ∀ k : ℕ, (g ^ k).val = g.val ^ k := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ, pow_succ]; exact congr_arg (· * g.val) ih
    have hpow : ∀ k : ℕ, g.val ^ k ∈ U_mat := by
      intro k
      have hk_sub := hH_sub (H.pow_mem hg_mem k)
      change (g ^ k).val ∈ U_mat at hk_sub
      rw [hval_pow] at hk_sub
      exact hk_sub
    exact Subtype.ext (hU_triv g.val hpow)
  · intro h; rw [h]; exact H.one_mem

def SOSimple (n : ℕ) (hn : 3 ≤ n) (h4 : n ≠ 4) :
    CompactSimpleLieGroup (SpecialOrthogonalGroup n) where
  topGroup := instIsTopologicalGroupSO n
  compact := inferInstance
  t2 := instT2SpaceSubtype
  connected := so_connected n (by omega)
  non_abelian := so_non_abelian n hn
  simple := by
    intro N hN_normal hN_closed hN_conn
    rcases eq_or_lt_of_le hn with h3 | h4plus
    ·
      subst h3
      by_cases hbot : N = ⊥
      · exact Or.inl hbot
      · exact Or.inr (so3_no_proper_normal_subgroup N hN_normal hbot)
    ·
      have h5 : 5 ≤ n := by omega
      exact son_simple n h5 N hN_normal hN_closed hN_conn
  noSmallSubgroups := so_noSmallSubgroups n

theorem SO5_is_compact_simple : CompactSimpleLieGroup (SpecialOrthogonalGroup 5) :=
  SOSimple 5 (by omega) (by decide)

theorem SO6_is_compact_simple : CompactSimpleLieGroup (SpecialOrthogonalGroup 6) :=
  SOSimple 6 (by omega) (by decide)

def G₂ : Type := Octonion.Aut

@[implicit_reducible] def instTopologicalSpaceG₂ : TopologicalSpace G₂ :=
  inferInstanceAs (TopologicalSpace Octonion.Aut)

attribute [instance] instTopologicalSpaceG₂

@[implicit_reducible] def instGroupG₂ : Group G₂ := inferInstanceAs (Group Octonion.Aut)

attribute [instance] instGroupG₂

theorem instCompactSimpleLieGroupG₂ : CompactSimpleLieGroup G₂ where
  topGroup := Octonion.instIsTopologicalGroupAut
  compact := Octonion.instCompactSpaceAut
  connected := Octonion.aut_connected
  t2 := Octonion.instT2SpaceAut
  non_abelian := Octonion.not_commutative
  simple := fun N hN _ hconn => @Octonion.normal_connected_eq_bot_or_top N hN hconn
  noSmallSubgroups := Octonion.noSmallSubgroups

attribute [instance] instCompactSimpleLieGroupG₂

instance instT2SpaceG₂ : T2Space G₂ := Octonion.instT2SpaceAut

instance instIsTopologicalGroupG₂ : IsTopologicalGroup G₂ :=
  Octonion.instIsTopologicalGroupAut

theorem G₂_nontrivial : ∃ g : G₂, g ≠ 1 :=
  ⟨Octonion.gradingAut, Octonion.gradingAut_ne_one⟩

example : CompactSimpleLieGroup G₂ := inferInstance

def E₈ : Type := E8GeckCompactSimple.Carrier

@[implicit_reducible] def instTopologicalSpaceE₈ : TopologicalSpace E₈ :=
  inferInstanceAs (TopologicalSpace E8GeckCompactSimple.Carrier)

attribute [instance] instTopologicalSpaceE₈

@[implicit_reducible] def instGroupE₈ : Group E₈ :=
  inferInstanceAs (Group E8GeckCompactSimple.Carrier)

attribute [instance] instGroupE₈

theorem instCompactSimpleLieGroupE₈ : CompactSimpleLieGroup E₈ :=
  E8GeckCompactSimple.compactSimple

attribute [instance] instCompactSimpleLieGroupE₈

instance instT2SpaceE₈ : T2Space E₈ := instCompactSimpleLieGroupE₈.t2

instance instIsTopologicalGroupE₈ : IsTopologicalGroup E₈ :=
  E8GeckCompactExponential.identityAutTopologicalGroup

theorem E₈_nontrivial : ∃ g : E₈, g ≠ 1 := by
  by_contra! hall
  apply instCompactSimpleLieGroupE₈.non_abelian
  intro g h
  rw [hall g, hall h]

example : CompactSimpleLieGroup E₈ := inferInstance

theorem SU2_is_compact_simple : CompactSimpleLieGroup (SpecialUnitaryGroup 2) where
  topGroup := instIsTopologicalGroupSU 2
  compact := inferInstance
  connected := SpecialUnitaryGroup.connected 2 (by omega)
  t2 := instT2SpaceSubtype
  non_abelian := su_non_abelian 2 (by omega)
  simple := fun N hN hcl hconn => su2_simple N hN hcl hconn
  noSmallSubgroups := su_noSmallSubgroups 2

theorem SO3_is_compact_simple : CompactSimpleLieGroup (SpecialOrthogonalGroup 3) where
  topGroup := instIsTopologicalGroupSO 3
  compact := inferInstance
  t2 := instT2SpaceSubtype
  connected := so_connected 3 (by omega)
  non_abelian := so_non_abelian 3 (by omega)
  simple := fun N hN _ _ => by
    by_cases hbot : N = ⊥
    · exact Or.inl hbot
    · exact Or.inr (so3_no_proper_normal_subgroup N hN hbot)
  noSmallSubgroups := so_noSmallSubgroups 3

theorem SU3_is_compact_simple : CompactSimpleLieGroup (SpecialUnitaryGroup 3) :=
  instCompactSimpleLieGroupSU 3 (by omega)

end PhysProof

end

namespace PhysProof
assert_no_sorry so_joined_all
assert_no_sorry E₈
assert_no_sorry so3_no_proper_normal_subgroup
assert_no_sorry so3_pi_rotations_cover_all_traces
assert_no_sorry so3_trace_givens12
assert_no_sorry so3_pi_rotations_conjugate
assert_no_sorry so3_conjugate_to_givens12
assert_no_sorry so3_iterate_to_pi_rotation
assert_no_sorry SU2_is_compact_simple
assert_no_sorry SO3_is_compact_simple
assert_no_sorry SU3_is_compact_simple
assert_no_sorry sun_simple
assert_no_sorry sun_center_finite
assert_no_sorry psu_simple
assert_no_sorry son_simple
assert_pure_kernel normal_subgroup_ncard_two_le_center
assert_pure_kernel so3_center_eq_bot
assert_pure_kernel su2_center_ncard
assert_pure_kernel su2_center_ne_bot_and_ne_top
assert_pure_kernel su2_normal_above_center_dichotomy
assert_pure_kernel psu2_simple
assert_pure_kernel psu2_normal_ne_bot_eq_top
assert_pure_kernel psu2_non_abelian
assert_pure_kernel psu2_center_eq_bot
assert_pure_kernel sun_simple
assert_pure_kernel instCompactSimpleLieGroupSU
assert_pure_kernel SU3_is_compact_simple
assert_pure_kernel SU2_is_compact_simple
assert_pure_kernel SO3_is_compact_simple
assert_pure_kernel son_simple_axiom
assert_pure_kernel son_simple
assert_pure_kernel so_normal_le_center_or_eq_top
assert_pure_kernel SOSimple
assert_pure_kernel SO5_is_compact_simple
assert_pure_kernel SO6_is_compact_simple
assert_pure_kernel G₂
assert_pure_kernel instTopologicalSpaceG₂
assert_pure_kernel instGroupG₂
assert_pure_kernel instCompactSimpleLieGroupG₂
assert_not_axiom instCompactSimpleLieGroupG₂ uses instCompactSimpleLieGroupG₂
assert_pure_kernel instT2SpaceG₂
assert_pure_kernel instIsTopologicalGroupG₂
assert_pure_kernel G₂_nontrivial
assert_pure_kernel E₈
assert_pure_kernel instTopologicalSpaceE₈
assert_pure_kernel instGroupE₈
assert_pure_kernel instCompactSimpleLieGroupE₈
assert_not_axiom instCompactSimpleLieGroupE₈ uses instCompactSimpleLieGroupE₈
assert_pure_kernel instT2SpaceE₈
assert_pure_kernel instIsTopologicalGroupE₈
assert_pure_kernel E₈_nontrivial
end PhysProof
