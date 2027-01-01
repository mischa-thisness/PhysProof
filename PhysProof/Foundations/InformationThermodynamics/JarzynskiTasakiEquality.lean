import PhysProof.Foundations.InformationThermodynamics.QuantumLandauerErasure
import PhysProof.QuantumInfo.Qubit
import PhysProof.Foundations.Metatheory.StatementCoupling
import Mathlib.Util.AssertNoSorry

/-! Quantum Jarzynski–Tasaki Equality — For finite-dimensional isolated unitary systems in thermal equilibrium at positive β, two-point energy measurements obey equality, second law, and tail bound; excludes feedback and horizons. -/

set_option linter.style.longLine false

noncomputable section

open scoped BigOperators Matrix RealInnerProductSpace
open PhysProof.QuantumLandauerErasure

namespace PhysProof.InformationThermodynamics.JarzynskiTasakiEquality

def helmholtzFreeEnergy {α : Type*} [Fintype α] [DecidableEq α]
    (β : ℝ) (H : HermitianMat α ℂ) : ℝ :=
  -Real.log (partitionFunction β H) / β

def freeEnergyDiff {α : Type*} [Fintype α] [DecidableEq α]
    (β : ℝ) (H₀ H₁ : HermitianMat α ℂ) : ℝ :=
  helmholtzFreeEnergy β H₁ - helmholtzFreeEnergy β H₀

def eigenKet {α : Type*} [Fintype α] [DecidableEq α] (V : 𝐔[α]) (n : α) : Ket α where
  vec i := V.val i n
  normalized' :=
    Matrix.unitary_col_sum_norm_sq
      (by simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self V) n

def tpmTransition {α : Type*} [Fintype α] [DecidableEq α]
    (V₀ V₁ : 𝐔[α]) (Φ : CPTPMap α α) (m n : α) : ℝ :=
  (Φ (MState.pure (eigenKet V₀ n))).exp_val (MState.pure (eigenKet V₁ m)).M

def tpmJointProb {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (β : ℝ) (H₀ : HermitianMat α ℂ) (V₀ V₁ : 𝐔[α]) (Φ : CPTPMap α α) (n m : α) : ℝ :=
  (gibbsState β H₀).exp_val (MState.pure (eigenKet V₀ n)).M *
    tpmTransition V₀ V₁ Φ m n

def tpmExpWorkAvg {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (β : ℝ) (H₀ : HermitianMat α ℂ) (V₀ V₁ : 𝐔[α]) (E₀ E₁ : α → ℝ)
    (Φ : CPTPMap α α) : ℝ :=
  ∑ n : α, ∑ m : α, tpmJointProb β H₀ V₀ V₁ Φ n m * Real.exp (-β * (E₁ m - E₀ n))

def tpmMeanWork {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (β : ℝ) (H₀ : HermitianMat α ℂ) (V₀ V₁ : 𝐔[α]) (E₀ E₁ : α → ℝ)
    (Φ : CPTPMap α α) : ℝ :=
  ∑ n : α, ∑ m : α, tpmJointProb β H₀ V₀ V₁ Φ n m * (E₁ m - E₀ n)

def tpmViolationTailProb {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (β : ℝ) (H₀ H₁ : HermitianMat α ℂ) (V₀ V₁ : 𝐔[α]) (E₀ E₁ : α → ℝ)
    (Φ : CPTPMap α α) (x : ℝ) : ℝ :=
  open Classical in
  ∑ p ∈ Finset.univ.filter (fun p : α × α => E₁ p.2 - E₀ p.1 ≤ freeEnergyDiff β H₀ H₁ - x),
    tpmJointProb β H₀ V₀ V₁ Φ p.1 p.2

def tpmStrictViolationProb {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (β : ℝ) (H₀ H₁ : HermitianMat α ℂ) (V₀ V₁ : 𝐔[α]) (E₀ E₁ : α → ℝ)
    (Φ : CPTPMap α α) : ℝ :=
  open Classical in
  ∑ p ∈ Finset.univ.filter (fun p : α × α => E₁ p.2 - E₀ p.1 < freeEnergyDiff β H₀ H₁),
    tpmJointProb β H₀ V₀ V₁ Φ p.1 p.2

def twoLevelFinalH : HermitianMat (Fin 2) ℂ :=
  HermitianMat.diagonal ℂ ![0, 2]

def groundResetChannel : CPTPMap (Fin 2) (Fin 2) :=
  CPTPMap.replacement (MState.pure (Ket.basis (0 : Fin 2)))

private theorem trace_conj_unitary {α : Type*} [Fintype α] [DecidableEq α]
    (A : HermitianMat α ℂ) (V : 𝐔[α]) :
    (A.conj V.val).trace = A.trace := by
  simp only [HermitianMat.trace, HermitianMat.conj_apply_mat]
  rw [Matrix.trace_mul_cycle]
  have hV : V.valᴴ * V.val = 1 := Unitary.coe_star_mul_self V
  rw [hV, Matrix.one_mul]

private theorem exp_neg_beta_smul_conj_diagonal {α : Type*} [Fintype α] [DecidableEq α]
    (β : ℝ) (V : 𝐔[α]) (E : α → ℝ) :
    ((-β) • ((HermitianMat.diagonal ℂ E).conj V.val)).exp =
      (HermitianMat.diagonal ℂ (fun i => Real.exp (-β * E i))).conj V.val := by
  rw [← map_smul, HermitianMat.diagonal_mul, HermitianMat.exp, HermitianMat.cfc_conj,
    HermitianMat.cfc_diagonal]
  rfl

private theorem partitionFunction_eq_sum_exp {α : Type*} [Fintype α] [DecidableEq α]
    (β : ℝ) (H : HermitianMat α ℂ) (V : 𝐔[α]) (E : α → ℝ)
    (hH : H = (HermitianMat.diagonal ℂ E).conj V.val) :
    partitionFunction β H = ∑ i : α, Real.exp (-β * E i) := by
  rw [partitionFunction, hH, exp_neg_beta_smul_conj_diagonal, trace_conj_unitary,
    HermitianMat.trace_diagonal]

private theorem gibbsState_M_eq_conj_diagonal {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (β : ℝ) (H : HermitianMat α ℂ) (V : 𝐔[α]) (E : α → ℝ)
    (hH : H = (HermitianMat.diagonal ℂ E).conj V.val) :
    partitionFunction β H • (gibbsState β H).M =
      (HermitianMat.diagonal ℂ (fun i => Real.exp (-β * E i))).conj V.val := by
  change partitionFunction β H • ((partitionFunction β H)⁻¹ • ((-β) • H).exp) = _
  rw [smul_smul, mul_inv_cancel₀ (partitionFunction_pos β H).ne', one_smul, hH,
    exp_neg_beta_smul_conj_diagonal]

private theorem pure_eigenKet_M_eq_conj_proj {α : Type*} [Fintype α] [DecidableEq α]
    (V : 𝐔[α]) (n : α) :
    (MState.pure (eigenKet V n)).M =
      (HermitianMat.diagonal ℂ (fun k => if k = n then (1 : ℝ) else 0)).conj V.val := by
  apply HermitianMat.ext
  ext i j
  rw [MState.mat_M, MState.pure_apply, HermitianMat.conj_apply_mat, HermitianMat.diagonal_mat,
    Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, eigenKet, Ket.apply]
  rw [Finset.sum_eq_single n]
  · have h1 : Complex.ofReal (if n = n then (1 : ℝ) else 0) = 1 := by simp
    rw [h1, mul_one]
  · intro k _ hkn
    have h0 : Complex.ofReal (if k = n then (1 : ℝ) else 0) = 0 := by simp [hkn]
    rw [h0, mul_zero, zero_mul]
  · intro hn
    exact absurd (Finset.mem_univ n) hn

private theorem inner_conj_diagonal_unitary {α : Type*} [Fintype α] [DecidableEq α]
    (f g : α → ℝ) (A B : 𝐔[α]) :
    ⟪(HermitianMat.diagonal ℂ f).conj A.val, (HermitianMat.diagonal ℂ g).conj B.val⟫ =
      ∑ n : α, ∑ m : α, f n * g m * ‖(B.valᴴ * A.val) m n‖ ^ 2 := by
  let W : Matrix α α ℂ := B.valᴴ * A.val
  have htr :
      (((HermitianMat.diagonal ℂ f).conj A.val).mat *
        ((HermitianMat.diagonal ℂ g).conj B.val).mat).trace =
      ((HermitianMat.diagonal ℂ g).mat *
        (W * (HermitianMat.diagonal ℂ f).mat * Wᴴ)).trace := by
    simp only [HermitianMat.conj_apply_mat]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm B.val]
    simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [HermitianMat.inner_eq_re_trace, htr]
  have hsum :
      ((HermitianMat.diagonal ℂ g).mat *
        (W * (HermitianMat.diagonal ℂ f).mat * Wᴴ)).trace =
      ∑ m : α, ∑ n : α, ((f n * g m * ‖W m n‖ ^ 2 : ℝ) : ℂ) := by
    simp only [HermitianMat.diagonal_mat, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.diagonal_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hm :
        (∑ k : α, (if m = k then (g m : ℂ) else 0) *
          ∑ l : α, (∑ n : α, W k n * if n = l then (f n : ℂ) else 0) * star (W m l)) =
        (g m : ℂ) * ∑ n : α, W m n * (f n : ℂ) * star (W m n) := by
      simp [ite_mul, mul_ite]
    rw [hm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hc : W m n * star (W m n) = ((‖W m n‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_mul, Complex.ofReal_mul, ← hc]
    ring
  have hre := congrArg Complex.re hsum
  simp only [Complex.re_sum, Complex.ofReal_re] at hre
  rw [hre, Finset.sum_comm]

private theorem gibbs_exp_val_eigenKet {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (β : ℝ) (H₀ : HermitianMat α ℂ) (V₀ : 𝐔[α]) (E₀ : α → ℝ)
    (hH₀ : H₀ = (HermitianMat.diagonal ℂ E₀).conj V₀.val) (n : α) :
    partitionFunction β H₀ * (gibbsState β H₀).exp_val (MState.pure (eigenKet V₀ n)).M =
      Real.exp (-β * E₀ n) := by
  rw [MState.exp_val, ← HermitianMat.inner_smul_left,
    gibbsState_M_eq_conj_diagonal β H₀ V₀ E₀ hH₀, pure_eigenKet_M_eq_conj_proj,
    inner_conj_diagonal_unitary]
  have hV : V₀.valᴴ * V₀.val = 1 := Unitary.coe_star_mul_self V₀
  rw [hV]
  have hinner : ∀ k : α,
      (∑ m : α, Real.exp (-β * E₀ k) *
        (if m = n then (1 : ℝ) else 0) * ‖(1 : Matrix α α ℂ) m k‖ ^ 2) =
      if k = n then Real.exp (-β * E₀ n) else 0 := fun k => by
    have hm : ∀ m : α,
        Real.exp (-β * E₀ k) *
          (if m = n then (1 : ℝ) else 0) * ‖(1 : Matrix α α ℂ) m k‖ ^ 2 =
        if m = n then (if k = n then Real.exp (-β * E₀ n) else 0) else 0 := by
      intro m
      by_cases hmn : m = n
      · subst hmn
        by_cases hkm : k = m
        · subst hkm; simp
        · have hmk : m ≠ k := Ne.symm hkm
          simp [hkm, hmk]
      · simp [hmn]
    simp_rw [hm]
    simp
  simp_rw [hinner]
  simp

private theorem ofUnitary_pure_eigenKet_M {α : Type*} [Fintype α] [DecidableEq α]
    (U V₀ : 𝐔[α]) (n : α) :
    (CPTPMap.ofUnitary U (MState.pure (eigenKet V₀ n))).M =
      (HermitianMat.diagonal ℂ (fun k => if k = n then (1 : ℝ) else 0)).conj (U * V₀).val := by
  apply HermitianMat.ext
  change U.val * (MState.pure (eigenKet V₀ n)).m * U.valᴴ = _
  rw [← MState.mat_M, pure_eigenKet_M_eq_conj_proj, HermitianMat.conj_apply_mat,
    HermitianMat.conj_apply_mat]
  change U.val * (V₀.val * _ * V₀.valᴴ) * U.valᴴ = (U.val * V₀.val) * _ * (U.val * V₀.val)ᴴ
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private theorem tpmTransition_ofUnitary {α : Type*} [Fintype α] [DecidableEq α]
    (V₀ V₁ U : 𝐔[α]) (m n : α) :
    tpmTransition V₀ V₁ (CPTPMap.ofUnitary U) m n =
      ‖(V₁.valᴴ * U.val * V₀.val) m n‖ ^ 2 := by
  rw [tpmTransition, MState.exp_val, ofUnitary_pure_eigenKet_M, pure_eigenKet_M_eq_conj_proj,
    inner_conj_diagonal_unitary]
  rw [Finset.sum_eq_single n]
  · rw [Finset.sum_eq_single m]
    · simp only [ite_true, one_mul]
      have hmul : V₁.valᴴ * (U * V₀).val = V₁.valᴴ * U.val * V₀.val := by
        change V₁.valᴴ * (U.val * V₀.val) = V₁.valᴴ * U.val * V₀.val
        exact (Matrix.mul_assoc _ _ _).symm
      rw [hmul]
    · intro l _ hlm
      simp [hlm]
    · intro hm
      exact absurd (Finset.mem_univ m) hm
  · intro k _ hkn
    exact Finset.sum_eq_zero fun l _ => by simp [hkn]
  · intro hn
    exact absurd (Finset.mem_univ n) hn

private theorem transition_unitary_col_sum {α : Type*} [Fintype α] [DecidableEq α]
    (V₀ V₁ U : 𝐔[α]) (n : α) :
    ∑ m : α, ‖(V₁.valᴴ * U.val * V₀.val) m n‖ ^ 2 = 1 := by
  let W : 𝐔[α] := star V₁ * U * V₀
  have hW : W.val = V₁.valᴴ * U.val * V₀.val := rfl
  rw [← hW]
  exact Matrix.unitary_col_sum_norm_sq
    (by simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self W) n

private theorem transition_unitary_row_sum {α : Type*} [Fintype α] [DecidableEq α]
    (V₀ V₁ U : 𝐔[α]) (m : α) :
    ∑ n : α, ‖(V₁.valᴴ * U.val * V₀.val) m n‖ ^ 2 = 1 := by
  let W : 𝐔[α] := star V₁ * U * V₀
  have hW : W.val = V₁.valᴴ * U.val * V₀.val := rfl
  rw [← hW]
  exact Matrix.unitaryGroup_row_norm W m

private theorem gibbs_U_conj_exp_val_eq {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (β : ℝ) (H₀ H₁ : HermitianMat α ℂ) (V₀ V₁ : 𝐔[α]) (E₀ E₁ : α → ℝ)
    (hH₀ : H₀ = (HermitianMat.diagonal ℂ E₀).conj V₀.val)
    (hH₁ : H₁ = (HermitianMat.diagonal ℂ E₁).conj V₁.val)
    (U : 𝐔[α]) :
    partitionFunction β H₀ * ((gibbsState β H₀).U_conj U).exp_val H₁ =
      ∑ n : α, ∑ m : α,
        Real.exp (-β * E₀ n) * ‖(V₁.valᴴ * U.val * V₀.val) m n‖ ^ 2 * E₁ m := by
  have hM : partitionFunction β H₀ • ((gibbsState β H₀).U_conj U).M =
      (HermitianMat.diagonal ℂ (fun i => Real.exp (-β * E₀ i))).conj (U * V₀).val := by
    change partitionFunction β H₀ • (gibbsState β H₀).M.conj U.val = _
    rw [← map_smul, gibbsState_M_eq_conj_diagonal β H₀ V₀ E₀ hH₀, HermitianMat.conj_conj]
    rfl
  rw [MState.exp_val, ← HermitianMat.inner_smul_left, hM, hH₁, inner_conj_diagonal_unitary]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  have hmul : V₁.valᴴ * (U * V₀).val = V₁.valᴴ * U.val * V₀.val := by
    change V₁.valᴴ * (U.val * V₀.val) = V₁.valᴴ * U.val * V₀.val
    exact (Matrix.mul_assoc _ _ _).symm
  rw [hmul]
  ring

private theorem gibbs_exp_val_initial_eq {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (β : ℝ) (H₀ : HermitianMat α ℂ) (V₀ : 𝐔[α]) (E₀ : α → ℝ)
    (hH₀ : H₀ = (HermitianMat.diagonal ℂ E₀).conj V₀.val) :
    partitionFunction β H₀ * (gibbsState β H₀).exp_val H₀ =
      ∑ n : α, Real.exp (-β * E₀ n) * E₀ n := by
  rw [MState.exp_val, ← HermitianMat.inner_smul_left,
    gibbsState_M_eq_conj_diagonal β H₀ V₀ E₀ hH₀, hH₀, inner_conj_diagonal_unitary]
  have hV : V₀.valᴴ * V₀.val = 1 := Unitary.coe_star_mul_self V₀
  rw [hV]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_eq_single n]
  · simp
  · intro m _ hmn
    simp [hmn]
  · intro hn
    exact absurd (Finset.mem_univ n) hn

private theorem jarzynski_second_law_of_normalized_exp
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (β : ℝ) (hβ : 0 < β)
    (H₀ H₁ : HermitianMat α ℂ) (V₀ V₁ : 𝐔[α]) (E₀ E₁ : α → ℝ) (U : 𝐔[α])
    (hJoint_nonneg : ∀ n m : α, 0 ≤ tpmJointProb β H₀ V₀ V₁ (CPTPMap.ofUnitary U) n m)
    (hNorm : ∑ n : α, ∑ m : α, tpmJointProb β H₀ V₀ V₁ (CPTPMap.ofUnitary U) n m = 1)
    (hNormalizedExp :
      (∑ n : α, ∑ m : α,
        tpmJointProb β H₀ V₀ V₁ (CPTPMap.ofUnitary U) n m *
          Real.exp (-β * ((E₁ m - E₀ n) - freeEnergyDiff β H₀ H₁))) = 1) :
    freeEnergyDiff β H₀ H₁ ≤ tpmMeanWork β H₀ V₀ V₁ E₀ E₁ (CPTPMap.ofUnitary U) := by
  have hsum_le :
      (∑ n : α, ∑ m : α,
        tpmJointProb β H₀ V₀ V₁ (CPTPMap.ofUnitary U) n m *
          ((-β * ((E₁ m - E₀ n) - freeEnergyDiff β H₀ H₁)) + 1)) ≤
      (∑ n : α, ∑ m : α,
        tpmJointProb β H₀ V₀ V₁ (CPTPMap.ofUnitary U) n m *
          Real.exp (-β * ((E₁ m - E₀ n) - freeEnergyDiff β H₀ H₁))) := by
    refine Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun m _ => ?_
    exact mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (-β * ((E₁ m - E₀ n) - freeEnergyDiff β H₀ H₁)))
      (hJoint_nonneg n m)
  rw [hNormalizedExp] at hsum_le
  have hlhs :
      (∑ n : α, ∑ m : α,
        tpmJointProb β H₀ V₀ V₁ (CPTPMap.ofUnitary U) n m *
          ((-β * ((E₁ m - E₀ n) - freeEnergyDiff β H₀ H₁)) + 1)) =
      1 - β * (tpmMeanWork β H₀ V₀ V₁ E₀ E₁ (CPTPMap.ofUnitary U) -
        freeEnergyDiff β H₀ H₁) := by
    have hterm : ∀ n m : α,
        tpmJointProb β H₀ V₀ V₁ (CPTPMap.ofUnitary U) n m *
          ((-β * ((E₁ m - E₀ n) - freeEnergyDiff β H₀ H₁)) + 1) =
        tpmJointProb β H₀ V₀ V₁ (CPTPMap.ofUnitary U) n m -
          β * (tpmJointProb β H₀ V₀ V₁ (CPTPMap.ofUnitary U) n m * (E₁ m - E₀ n)) +
          (β * freeEnergyDiff β H₀ H₁) *
            tpmJointProb β H₀ V₀ V₁ (CPTPMap.ofUnitary U) n m := fun n m => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hNorm]
    change 1 - β * tpmMeanWork β H₀ V₀ V₁ E₀ E₁ (CPTPMap.ofUnitary U) +
      β * freeEnergyDiff β H₀ H₁ * 1 = _
    ring
  rw [hlhs] at hsum_le
  nlinarith

private theorem jarzynski_tail_of_normalized_exp
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (β : ℝ) (hβ : 0 < β)
    (H₀ H₁ : HermitianMat α ℂ) (V₀ V₁ : 𝐔[α]) (E₀ E₁ : α → ℝ) (U : 𝐔[α])
    (hJoint_nonneg : ∀ n m : α, 0 ≤ tpmJointProb β H₀ V₀ V₁ (CPTPMap.ofUnitary U) n m)
    (hNormalizedExp :
      (∑ n : α, ∑ m : α,
        tpmJointProb β H₀ V₀ V₁ (CPTPMap.ofUnitary U) n m *
          Real.exp (-β * ((E₁ m - E₀ n) - freeEnergyDiff β H₀ H₁))) = 1)
    (x : ℝ) :
    tpmViolationTailProb β H₀ H₁ V₀ V₁ E₀ E₁ (CPTPMap.ofUnitary U) x ≤
      Real.exp (-β * x) := by
  classical
  rw [tpmViolationTailProb]
  have hmarkov :
      Real.exp (β * x) *
        (∑ p ∈ Finset.univ.filter
          (fun p : α × α => E₁ p.2 - E₀ p.1 ≤ freeEnergyDiff β H₀ H₁ - x),
          tpmJointProb β H₀ V₀ V₁ (CPTPMap.ofUnitary U) p.1 p.2) ≤ 1 := by
    rw [Finset.mul_sum]
    have h1 :
        (∑ p ∈ Finset.univ.filter
          (fun p : α × α => E₁ p.2 - E₀ p.1 ≤ freeEnergyDiff β H₀ H₁ - x),
          Real.exp (β * x) * tpmJointProb β H₀ V₀ V₁ (CPTPMap.ofUnitary U) p.1 p.2) ≤
        (∑ p ∈ Finset.univ.filter
          (fun p : α × α => E₁ p.2 - E₀ p.1 ≤ freeEnergyDiff β H₀ H₁ - x),
          tpmJointProb β H₀ V₀ V₁ (CPTPMap.ofUnitary U) p.1 p.2 *
            Real.exp (-β * ((E₁ p.2 - E₀ p.1) - freeEnergyDiff β H₀ H₁))) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hcond : E₁ p.2 - E₀ p.1 ≤ freeEnergyDiff β H₀ H₁ - x :=
        (Finset.mem_filter.mp hp).2
      have hexp_le :
          Real.exp (β * x) ≤
            Real.exp (-β * ((E₁ p.2 - E₀ p.1) - freeEnergyDiff β H₀ H₁)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      rw [mul_comm (Real.exp (β * x))]
      exact mul_le_mul_of_nonneg_left hexp_le (hJoint_nonneg p.1 p.2)
    have h2 :
        (∑ p ∈ Finset.univ.filter
          (fun p : α × α => E₁ p.2 - E₀ p.1 ≤ freeEnergyDiff β H₀ H₁ - x),
          tpmJointProb β H₀ V₀ V₁ (CPTPMap.ofUnitary U) p.1 p.2 *
            Real.exp (-β * ((E₁ p.2 - E₀ p.1) - freeEnergyDiff β H₀ H₁))) ≤
        ∑ p : α × α,
          tpmJointProb β H₀ V₀ V₁ (CPTPMap.ofUnitary U) p.1 p.2 *
            Real.exp (-β * ((E₁ p.2 - E₀ p.1) - freeEnergyDiff β H₀ H₁)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ =>
        mul_nonneg (hJoint_nonneg p.1 p.2) (Real.exp_nonneg _)
    have h3 :
        (∑ p : α × α,
          tpmJointProb β H₀ V₀ V₁ (CPTPMap.ofUnitary U) p.1 p.2 *
            Real.exp (-β * ((E₁ p.2 - E₀ p.1) - freeEnergyDiff β H₀ H₁))) = 1 := by
      rw [Fintype.sum_prod_type]
      exact hNormalizedExp
    linarith
  have hmul := mul_le_mul_of_nonneg_left hmarkov (Real.exp_nonneg (-β * x))
  have hcancel : Real.exp (-β * x) * Real.exp (β * x) = 1 := by
    rw [← Real.exp_add]
    have hzero : -β * x + β * x = 0 := by ring
    rw [hzero, Real.exp_zero]
  rw [← mul_assoc, hcancel, one_mul, mul_one] at hmul
  exact hmul

theorem jarzynski_tasaki_equality_second_law_and_tail
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (β : ℝ) (hβ : 0 < β)
    (H₀ H₁ : HermitianMat α ℂ) (V₀ V₁ : 𝐔[α]) (E₀ E₁ : α → ℝ)
    (hH₀ : H₀ = (HermitianMat.diagonal ℂ E₀).conj V₀.val)
    (hH₁ : H₁ = (HermitianMat.diagonal ℂ E₁).conj V₁.val)
    (U : 𝐔[α]) :
    0 < partitionFunction β H₀ ∧
    (∀ n m : α,
      tpmJointProb β H₀ V₀ V₁ (CPTPMap.ofUnitary U) n m =
        (Real.exp (-β * E₀ n) / partitionFunction β H₀) *
          ‖(V₁.valᴴ * U.val * V₀.val) m n‖ ^ 2) ∧
    (∑ n : α, ∑ m : α, tpmJointProb β H₀ V₀ V₁ (CPTPMap.ofUnitary U) n m = 1) ∧
    tpmExpWorkAvg β H₀ V₀ V₁ E₀ E₁ (CPTPMap.ofUnitary U) =
      partitionFunction β H₁ / partitionFunction β H₀ ∧
    tpmExpWorkAvg β H₀ V₀ V₁ E₀ E₁ (CPTPMap.ofUnitary U) =
      Real.exp (-β * freeEnergyDiff β H₀ H₁) ∧
    tpmMeanWork β H₀ V₀ V₁ E₀ E₁ (CPTPMap.ofUnitary U) =
      ((gibbsState β H₀).U_conj U).exp_val H₁ - (gibbsState β H₀).exp_val H₀ ∧
    freeEnergyDiff β H₀ H₁ ≤ tpmMeanWork β H₀ V₀ V₁ E₀ E₁ (CPTPMap.ofUnitary U) ∧
    (∀ x : ℝ,
      tpmViolationTailProb β H₀ H₁ V₀ V₁ E₀ E₁ (CPTPMap.ofUnitary U) x ≤
        Real.exp (-β * x)) := by
  have hZ₀_pos : 0 < partitionFunction β H₀ := partitionFunction_pos β H₀
  have hZ₁_pos : 0 < partitionFunction β H₁ := partitionFunction_pos β H₁
  have hZ₀_sum : partitionFunction β H₀ = ∑ n : α, Real.exp (-β * E₀ n) :=
    partitionFunction_eq_sum_exp β H₀ V₀ E₀ hH₀
  have hZ₁_sum : partitionFunction β H₁ = ∑ m : α, Real.exp (-β * E₁ m) :=
    partitionFunction_eq_sum_exp β H₁ V₁ E₁ hH₁
  have hJoint : ∀ n m : α,
      tpmJointProb β H₀ V₀ V₁ (CPTPMap.ofUnitary U) n m =
        (Real.exp (-β * E₀ n) / partitionFunction β H₀) *
          ‖(V₁.valᴴ * U.val * V₀.val) m n‖ ^ 2 := fun n m => by
    have hgibbs :
        (gibbsState β H₀).exp_val (MState.pure (eigenKet V₀ n)).M =
          Real.exp (-β * E₀ n) / partitionFunction β H₀ := by
      rw [eq_div_iff hZ₀_pos.ne', mul_comm]
      exact gibbs_exp_val_eigenKet β H₀ V₀ E₀ hH₀ n
    rw [tpmJointProb, hgibbs, tpmTransition_ofUnitary V₀ V₁ U m n]
  have hJoint_nonneg : ∀ n m : α,
      0 ≤ tpmJointProb β H₀ V₀ V₁ (CPTPMap.ofUnitary U) n m := fun n m => by
    rw [hJoint n m]
    positivity
  have hNorm : ∑ n : α, ∑ m : α, tpmJointProb β H₀ V₀ V₁ (CPTPMap.ofUnitary U) n m = 1 := by
    simp_rw [hJoint, ← Finset.mul_sum, transition_unitary_col_sum, mul_one, ← Finset.sum_div,
      ← hZ₀_sum]
    exact div_self hZ₀_pos.ne'
  have hJE_ratio :
      tpmExpWorkAvg β H₀ V₀ V₁ E₀ E₁ (CPTPMap.ofUnitary U) =
        partitionFunction β H₁ / partitionFunction β H₀ := by
    rw [tpmExpWorkAvg]
    have hterm : ∀ n m : α,
        tpmJointProb β H₀ V₀ V₁ (CPTPMap.ofUnitary U) n m * Real.exp (-β * (E₁ m - E₀ n)) =
        (Real.exp (-β * E₁ m) / partitionFunction β H₀) *
          ‖(V₁.valᴴ * U.val * V₀.val) m n‖ ^ 2 := fun n m => by
      rw [hJoint n m]
      have hexp : Real.exp (-β * E₀ n) * Real.exp (-β * (E₁ m - E₀ n)) =
          Real.exp (-β * E₁ m) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc (Real.exp (-β * E₀ n) / partitionFunction β H₀) *
            ‖(V₁.valᴴ * U.val * V₀.val) m n‖ ^ 2 * Real.exp (-β * (E₁ m - E₀ n))
        _ = ((Real.exp (-β * E₀ n) * Real.exp (-β * (E₁ m - E₀ n))) / partitionFunction β H₀) *
            ‖(V₁.valᴴ * U.val * V₀.val) m n‖ ^ 2 := by ring
        _ = (Real.exp (-β * E₁ m) / partitionFunction β H₀) *
            ‖(V₁.valᴴ * U.val * V₀.val) m n‖ ^ 2 := by rw [hexp]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, transition_unitary_row_sum, mul_one, ← Finset.sum_div, ← hZ₁_sum]
  have hExpDeltaF :
      Real.exp (-β * freeEnergyDiff β H₀ H₁) =
        partitionFunction β H₁ / partitionFunction β H₀ := by
    have harg : -β * freeEnergyDiff β H₀ H₁ =
        Real.log (partitionFunction β H₁) - Real.log (partitionFunction β H₀) := by
      rw [freeEnergyDiff, helmholtzFreeEnergy, helmholtzFreeEnergy]
      have hβne : β ≠ 0 := hβ.ne'
      field_simp [hβne]
      ring
    rw [harg, Real.exp_sub, Real.exp_log hZ₁_pos, Real.exp_log hZ₀_pos]
  have hJE_exp :
      tpmExpWorkAvg β H₀ V₀ V₁ E₀ E₁ (CPTPMap.ofUnitary U) =
        Real.exp (-β * freeEnergyDiff β H₀ H₁) :=
    hJE_ratio.trans hExpDeltaF.symm
  have hMeanWork :
      tpmMeanWork β H₀ V₀ V₁ E₀ E₁ (CPTPMap.ofUnitary U) =
        ((gibbsState β H₀).U_conj U).exp_val H₁ - (gibbsState β H₀).exp_val H₀ := by
    have hE1 :
        ((gibbsState β H₀).U_conj U).exp_val H₁ =
          ∑ n : α, ∑ m : α,
            (Real.exp (-β * E₀ n) / partitionFunction β H₀) *
              ‖(V₁.valᴴ * U.val * V₀.val) m n‖ ^ 2 * E₁ m := by
      have hprod := gibbs_U_conj_exp_val_eq β H₀ H₁ V₀ V₁ E₀ E₁ hH₀ hH₁ U
      rw [eq_comm, ← mul_right_inj' hZ₀_pos.ne', hprod, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      field_simp [hZ₀_pos.ne']
    have hE0 :
        (gibbsState β H₀).exp_val H₀ =
          ∑ n : α, (Real.exp (-β * E₀ n) / partitionFunction β H₀) * E₀ n := by
      have hprod := gibbs_exp_val_initial_eq β H₀ V₀ E₀ hH₀
      rw [eq_comm, ← mul_right_inj' hZ₀_pos.ne', hprod, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      field_simp [hZ₀_pos.ne']
    rw [tpmMeanWork, hE1, hE0]
    have hsplit :
        (∑ n : α, ∑ m : α,
          tpmJointProb β H₀ V₀ V₁ (CPTPMap.ofUnitary U) n m * (E₁ m - E₀ n)) =
        (∑ n : α, ∑ m : α,
          tpmJointProb β H₀ V₀ V₁ (CPTPMap.ofUnitary U) n m * E₁ m) -
        (∑ n : α, ∑ m : α,
          tpmJointProb β H₀ V₀ V₁ (CPTPMap.ofUnitary U) n m * E₀ n) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hsplit]
    congr 1
    · refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
      rw [hJoint n m]
    · refine Finset.sum_congr rfl fun n _ => ?_
      have hinner :
          (∑ m : α, tpmJointProb β H₀ V₀ V₁ (CPTPMap.ofUnitary U) n m * E₀ n) =
          (Real.exp (-β * E₀ n) / partitionFunction β H₀) * E₀ n *
            (∑ m : α, ‖(V₁.valᴴ * U.val * V₀.val) m n‖ ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [hJoint n m]
        ring
      rw [hinner, transition_unitary_col_sum, mul_one]
  have hNormalizedExp :
      (∑ n : α, ∑ m : α,
        tpmJointProb β H₀ V₀ V₁ (CPTPMap.ofUnitary U) n m *
          Real.exp (-β * ((E₁ m - E₀ n) - freeEnergyDiff β H₀ H₁))) = 1 := by
    have hfac : ∀ n m : α,
        tpmJointProb β H₀ V₀ V₁ (CPTPMap.ofUnitary U) n m *
          Real.exp (-β * ((E₁ m - E₀ n) - freeEnergyDiff β H₀ H₁)) =
        (tpmJointProb β H₀ V₀ V₁ (CPTPMap.ofUnitary U) n m * Real.exp (-β * (E₁ m - E₀ n))) *
          Real.exp (β * freeEnergyDiff β H₀ H₁) := fun n m => by
      have hexp :
          Real.exp (-β * ((E₁ m - E₀ n) - freeEnergyDiff β H₀ H₁)) =
          Real.exp (-β * (E₁ m - E₀ n)) * Real.exp (β * freeEnergyDiff β H₀ H₁) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp, mul_assoc]
    simp_rw [hfac, ← Finset.sum_mul]
    change tpmExpWorkAvg β H₀ V₀ V₁ E₀ E₁ (CPTPMap.ofUnitary U) *
      Real.exp (β * freeEnergyDiff β H₀ H₁) = 1
    rw [hJE_exp, ← Real.exp_add]
    have hzero : -β * freeEnergyDiff β H₀ H₁ + β * freeEnergyDiff β H₀ H₁ = 0 := by ring
    rw [hzero, Real.exp_zero]
  have hSecondLaw :
      freeEnergyDiff β H₀ H₁ ≤ tpmMeanWork β H₀ V₀ V₁ E₀ E₁ (CPTPMap.ofUnitary U) :=
    jarzynski_second_law_of_normalized_exp β hβ H₀ H₁ V₀ V₁ E₀ E₁ U
      hJoint_nonneg hNorm hNormalizedExp
  have hTail : ∀ x : ℝ,
      tpmViolationTailProb β H₀ H₁ V₀ V₁ E₀ E₁ (CPTPMap.ofUnitary U) x ≤
        Real.exp (-β * x) :=
    jarzynski_tail_of_normalized_exp β hβ H₀ H₁ V₀ V₁ E₀ E₁ U hJoint_nonneg hNormalizedExp
  exact ⟨hZ₀_pos, hJoint, hNorm, hJE_ratio, hJE_exp, hMeanWork, hSecondLaw, hTail⟩

private theorem twoLevel_H0_eq :
    qubitHamiltonian = (HermitianMat.diagonal ℂ ![0, 1]).conj (1 : 𝐔[Fin 2]).val := by
  rw [qubitHamiltonian]
  exact (HermitianMat.conj_one _).symm

private theorem twoLevel_H1_eq :
    twoLevelFinalH = (HermitianMat.diagonal ℂ ![0, 2]).conj (1 : 𝐔[Fin 2]).val := by
  rw [twoLevelFinalH]
  exact (HermitianMat.conj_one _).symm

private theorem twoLevel_Z0_eq :
    partitionFunction 1 qubitHamiltonian = 1 + Real.exp (-1) := by
  rw [partitionFunction_eq_sum_exp 1 qubitHamiltonian 1 ![0, 1] twoLevel_H0_eq, Fin.sum_univ_two]
  simp

private theorem twoLevel_Z1_eq :
    partitionFunction 1 twoLevelFinalH = 1 + Real.exp (-2) := by
  rw [partitionFunction_eq_sum_exp 1 twoLevelFinalH 1 ![0, 2] twoLevel_H1_eq, Fin.sum_univ_two]
  norm_num

private theorem twoLevel_freeEnergyDiff_bounds :
    1 / 10 < freeEnergyDiff 1 qubitHamiltonian twoLevelFinalH ∧
      freeEnergyDiff 1 qubitHamiltonian twoLevelFinalH < 1 / 2 := by
  have hZ₀_pos : 0 < partitionFunction 1 qubitHamiltonian := partitionFunction_pos 1 qubitHamiltonian
  have hZ₁_pos : 0 < partitionFunction 1 twoLevelFinalH := partitionFunction_pos 1 twoLevelFinalH
  have hDF_eq :
      freeEnergyDiff 1 qubitHamiltonian twoLevelFinalH =
        Real.log (partitionFunction 1 qubitHamiltonian / partitionFunction 1 twoLevelFinalH) := by
    rw [freeEnergyDiff, helmholtzFreeEnergy, helmholtzFreeEnergy,
      Real.log_div hZ₀_pos.ne' hZ₁_pos.ne']
    ring
  have hZ₀ := twoLevel_Z0_eq
  have hZ₁ := twoLevel_Z1_eq
  set e : ℝ := Real.exp 1 with he_def
  have he_pos : 0 < e := Real.exp_pos 1
  have he_ge_two : 2 ≤ e := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have he_le_four : e ≤ 4 := by
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
      have h := Real.add_one_le_exp (-1 / 2 : ℝ)
      linarith
    have hprod : Real.exp (-1 / 2) * Real.exp (1 / 2) = 1 := by
      rw [← Real.exp_add]
      norm_num
    have hhalf_le : Real.exp (1 / 2) ≤ 2 := by
      have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
      nlinarith
    have hsq : e = Real.exp (1 / 2) * Real.exp (1 / 2) := by
      rw [he_def, ← Real.exp_add]
      norm_num
    have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
    nlinarith
  have hexp_neg1 : Real.exp (-1) = e⁻¹ := by
    rw [he_def, Real.exp_neg]
  have hexp_neg2 : Real.exp (-2) = (e ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.exp_neg]
    congr 1
    rw [he_def, sq, ← Real.exp_add]
    norm_num
  have hratio_eq :
      partitionFunction 1 qubitHamiltonian / partitionFunction 1 twoLevelFinalH =
        (e ^ 2 + e) / (e ^ 2 + 1) := by
    rw [hZ₀, hZ₁, hexp_neg1, hexp_neg2]
    field_simp [he_pos.ne']
  rw [hDF_eq]
  constructor
  · have h10 : Real.exp (1 / 10) ≤ 10 / 9 := by
      have h := Real.add_one_le_exp (-1 / 10 : ℝ)
      have hprod : Real.exp (-1 / 10) * Real.exp (1 / 10) = 1 := by
        rw [← Real.exp_add]
        norm_num
      have hpos : 0 < Real.exp (1 / 10) := Real.exp_pos _
      nlinarith
    have hgt : 10 / 9 < (e ^ 2 + e) / (e ^ 2 + 1) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    have hlt : Real.exp (1 / 10) <
        partitionFunction 1 qubitHamiltonian / partitionFunction 1 twoLevelFinalH := by
      rw [hratio_eq]
      linarith
    rw [← Real.log_exp (1 / 10)]
    exact Real.log_lt_log (Real.exp_pos _) hlt
  · have hlog_le :
        Real.log (partitionFunction 1 qubitHamiltonian / partitionFunction 1 twoLevelFinalH) ≤
          partitionFunction 1 qubitHamiltonian / partitionFunction 1 twoLevelFinalH - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hZ₀_pos hZ₁_pos)
    have hsub_lt : (e ^ 2 + e) / (e ^ 2 + 1) - 1 < 1 / 2 := by
      have hden : 0 < e ^ 2 + 1 := by positivity
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hden]
      nlinarith [sq_nonneg (e - 1)]
    rw [hratio_eq] at hlog_le ⊢
    linarith

private theorem hadamard_entry_norm_sq (m n : Fin 2) :
    ‖((1 : 𝐔[Fin 2]).valᴴ * Qubit.H.val * (1 : 𝐔[Fin 2]).val) m n‖ ^ 2 = 1 / 2 := by
  have h1 : (1 : 𝐔[Fin 2]).val = 1 := rfl
  rw [h1, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  fin_cases m <;> fin_cases n <;> simp [Qubit.H]

private theorem tpmJointProb_hadamard (n m : Fin 2) :
    2 * partitionFunction 1 qubitHamiltonian *
        tpmJointProb 1 qubitHamiltonian 1 1 (CPTPMap.ofUnitary Qubit.H) n m =
      Real.exp (-1 * ![(0 : ℝ), 1] n) := by
  rw [tpmJointProb, tpmTransition_ofUnitary, hadamard_entry_norm_sq]
  have hg := gibbs_exp_val_eigenKet 1 qubitHamiltonian 1 ![0, 1] twoLevel_H0_eq n
  calc 2 * partitionFunction 1 qubitHamiltonian *
        ((gibbsState 1 qubitHamiltonian).exp_val (MState.pure (eigenKet 1 n)).M * (1 / 2))
    _ = partitionFunction 1 qubitHamiltonian *
          (gibbsState 1 qubitHamiltonian).exp_val (MState.pure (eigenKet 1 n)).M := by ring
    _ = Real.exp (-1 * ![(0 : ℝ), 1] n) := hg

private theorem eigenKet_one_eq_basis (n : Fin 2) :
    eigenKet (1 : 𝐔[Fin 2]) n = Ket.basis n := by
  ext i
  simp [eigenKet, Ket.basis, Ket.apply, Matrix.one_apply, eq_comm]

private theorem tpmTransition_groundReset (m n : Fin 2) :
    tpmTransition 1 1 groundResetChannel m n = if m = 0 then 1 else 0 := by
  rw [tpmTransition, groundResetChannel, CPTPMap.replacement_apply, eigenKet_one_eq_basis,
    MState.exp_val, HermitianMat.inner_eq_re_trace]
  simp only [MState.mat_M, Matrix.trace, Matrix.diag, Matrix.mul_apply, MState.pure_apply,
    Ket.basis, Ket.apply, Fin.sum_univ_two]
  fin_cases m <;> simp

private theorem tpmJointProb_groundReset (n m : Fin 2) :
    partitionFunction 1 qubitHamiltonian *
        tpmJointProb 1 qubitHamiltonian 1 1 groundResetChannel n m =
      if m = 0 then Real.exp (-1 * ![(0 : ℝ), 1] n) else 0 := by
  rw [tpmJointProb, tpmTransition_groundReset, ← mul_assoc,
    gibbs_exp_val_eigenKet 1 qubitHamiltonian 1 ![0, 1] twoLevel_H0_eq n]
  split_ifs <;> simp

private theorem twoLevel_groundReset_controls :
    (∀ U : 𝐔[Fin 2], groundResetChannel ≠ CPTPMap.ofUnitary U) ∧
    groundResetChannel.map 1 ≠ 1 ∧
    (∑ n : Fin 2, ∑ m : Fin 2,
      tpmJointProb 1 qubitHamiltonian 1 1 groundResetChannel n m = 1) ∧
    tpmExpWorkAvg 1 qubitHamiltonian 1 1 ![0, 1] ![0, 2] groundResetChannel *
      partitionFunction 1 qubitHamiltonian = 2 ∧
    tpmExpWorkAvg 1 qubitHamiltonian 1 1 ![0, 1] ![0, 2] groundResetChannel *
      partitionFunction 1 qubitHamiltonian ≠ partitionFunction 1 twoLevelFinalH ∧
    tpmMeanWork 1 qubitHamiltonian 1 1 ![0, 1] ![0, 2] groundResetChannel <
      freeEnergyDiff 1 qubitHamiltonian twoLevelFinalH ∧
    Real.exp (-1 * (1 / 10 : ℝ)) <
      tpmViolationTailProb 1 qubitHamiltonian twoLevelFinalH 1 1 ![0, 1] ![0, 2]
        groundResetChannel (1 / 10) := by
  have hZ₀_pos : 0 < partitionFunction 1 qubitHamiltonian := partitionFunction_pos 1 qubitHamiltonian
  have hZ₀_eq := twoLevel_Z0_eq
  have hZ₁_eq := twoLevel_Z1_eq
  obtain ⟨hDF_gt, _⟩ := twoLevel_freeEnergyDiff_bounds
  have h10_fin : (1 : Fin 2) ≠ 0 := by decide
  have hJoint_R : ∀ n m : Fin 2,
      tpmJointProb 1 qubitHamiltonian 1 1 groundResetChannel n m =
        if m = 0 then Real.exp (-1 * ![(0 : ℝ), 1] n) / partitionFunction 1 qubitHamiltonian
        else 0 := fun n m => by
    have hprod := tpmJointProb_groundReset n m
    by_cases hm : m = 0
    · simp only [hm, ite_true] at hprod ⊢
      rw [eq_div_iff hZ₀_pos.ne', mul_comm]
      exact hprod
    · simp only [hm, ite_false] at hprod ⊢
      exact (mul_eq_zero.mp hprod).resolve_left hZ₀_pos.ne'
  have hReset_not_unital : groundResetChannel.map 1 ≠ 1 := by
    intro h
    have h11 := congrFun₂ h 1 1
    simp [groundResetChannel, CPTPMap.replacement, MState.pure_apply, Ket.basis, Ket.apply] at h11
  have hReset_not_unitary : ∀ U : 𝐔[Fin 2], groundResetChannel ≠ CPTPMap.ofUnitary U := by
    intro U h
    apply hReset_not_unital
    rw [h]
    change U.val * 1 * U.valᴴ = 1
    rw [Matrix.mul_one]
    exact Unitary.coe_mul_star_self U
  have hReset_norm :
      ∑ n : Fin 2, ∑ m : Fin 2,
        tpmJointProb 1 qubitHamiltonian 1 1 groundResetChannel n m = 1 := by
    simp only [Fin.sum_univ_two, hJoint_R, Matrix.cons_val_zero, Matrix.cons_val_one,
      ite_true, h10_fin, ite_false]
    have hsum :
        Real.exp (-1 * 0) / partitionFunction 1 qubitHamiltonian + 0 +
          (Real.exp (-1 * 1) / partitionFunction 1 qubitHamiltonian + 0) =
        (1 + Real.exp (-1)) / partitionFunction 1 qubitHamiltonian := by
      norm_num
      ring
    rw [hsum, ← hZ₀_eq, div_self hZ₀_pos.ne']
  have hReset_expWork :
      tpmExpWorkAvg 1 qubitHamiltonian 1 1 ![0, 1] ![0, 2] groundResetChannel *
        partitionFunction 1 qubitHamiltonian = 2 := by
    rw [tpmExpWorkAvg]
    simp only [Fin.sum_univ_two, hJoint_R, Matrix.cons_val_zero, Matrix.cons_val_one,
      ite_true, h10_fin, ite_false, zero_mul, add_zero]
    have hprod : Real.exp (-1) * Real.exp 1 = 1 := by
      rw [← Real.exp_add]
      norm_num
    have hterm :
        (Real.exp (-1 * 0) / partitionFunction 1 qubitHamiltonian * Real.exp (-1 * (0 - 0)) +
          Real.exp (-1 * 1) / partitionFunction 1 qubitHamiltonian * Real.exp (-1 * (0 - 1))) *
          partitionFunction 1 qubitHamiltonian =
        1 + Real.exp (-1) * Real.exp 1 := by
      field_simp [hZ₀_pos.ne']
      norm_num
    rw [hterm, hprod]
    norm_num
  have hReset_expWork_ne :
      tpmExpWorkAvg 1 qubitHamiltonian 1 1 ![0, 1] ![0, 2] groundResetChannel *
        partitionFunction 1 qubitHamiltonian ≠ partitionFunction 1 twoLevelFinalH := by
    rw [hReset_expWork, hZ₁_eq]
    intro heq
    have hexp_lt : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hReset_meanWork_lt :
      tpmMeanWork 1 qubitHamiltonian 1 1 ![0, 1] ![0, 2] groundResetChannel <
        freeEnergyDiff 1 qubitHamiltonian twoLevelFinalH := by
    rw [tpmMeanWork]
    simp only [Fin.sum_univ_two, hJoint_R, Matrix.cons_val_zero, Matrix.cons_val_one,
      ite_true, h10_fin, ite_false, zero_mul, add_zero]
    have hneg :
        Real.exp (-1 * 0) / partitionFunction 1 qubitHamiltonian * (0 - 0) +
          Real.exp (-1 * 1) / partitionFunction 1 qubitHamiltonian * (0 - 1) ≤ 0 := by
      have hpos : 0 ≤ Real.exp (-1) / partitionFunction 1 qubitHamiltonian := by positivity
      norm_num
      linarith
    linarith
  have hReset_tail_gt :
      Real.exp (-1 * (1 / 10 : ℝ)) <
        tpmViolationTailProb 1 qubitHamiltonian twoLevelFinalH 1 1 ![0, 1] ![0, 2]
          groundResetChannel (1 / 10) := by
    classical
    rw [tpmViolationTailProb, Finset.sum_filter, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, hJoint_R, ite_true, h10_fin, ite_false,
      ite_self, add_zero]
    have h00 : ![(0 : ℝ), 2] 0 - ![(0 : ℝ), 1] 0 ≤
        freeEnergyDiff 1 qubitHamiltonian twoLevelFinalH - 1 / 10 := by
      norm_num
      linarith
    have h10 : ![(0 : ℝ), 2] 0 - ![(0 : ℝ), 1] 1 ≤
        freeEnergyDiff 1 qubitHamiltonian twoLevelFinalH - 1 / 10 := by
      norm_num
      linarith
    simp only [h00, h10, ite_true]
    have hsum :
        Real.exp (-1 * ![(0 : ℝ), 1] 0) / partitionFunction 1 qubitHamiltonian +
          Real.exp (-1 * ![(0 : ℝ), 1] 1) / partitionFunction 1 qubitHamiltonian = 1 := by
      have h1 :
          Real.exp (-1 * ![(0 : ℝ), 1] 0) / partitionFunction 1 qubitHamiltonian +
            Real.exp (-1 * ![(0 : ℝ), 1] 1) / partitionFunction 1 qubitHamiltonian =
          (1 + Real.exp (-1)) / partitionFunction 1 qubitHamiltonian := by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
        ring
      rw [h1, ← hZ₀_eq, div_self hZ₀_pos.ne']
    rw [hsum]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  exact ⟨hReset_not_unitary, hReset_not_unital, hReset_norm, hReset_expWork, hReset_expWork_ne,
    hReset_meanWork_lt, hReset_tail_gt⟩

theorem jarzynski_two_level_witness_and_controls :
    0 < partitionFunction 1 qubitHamiltonian ∧
    qubitHamiltonian = (HermitianMat.diagonal ℂ ![0, 1]).conj (1 : 𝐔[Fin 2]).val ∧
    twoLevelFinalH = (HermitianMat.diagonal ℂ ![0, 2]).conj (1 : 𝐔[Fin 2]).val ∧
    tpmExpWorkAvg 1 qubitHamiltonian 1 1 ![0, 1] ![0, 2] (CPTPMap.ofUnitary Qubit.H) =
      partitionFunction 1 twoLevelFinalH / partitionFunction 1 qubitHamiltonian ∧
    tpmExpWorkAvg 1 qubitHamiltonian 1 1 ![0, 1] ![0, 2] (CPTPMap.ofUnitary Qubit.H) =
      Real.exp (-1 * freeEnergyDiff 1 qubitHamiltonian twoLevelFinalH) ∧
    freeEnergyDiff 1 qubitHamiltonian twoLevelFinalH <
      tpmMeanWork 1 qubitHamiltonian 1 1 ![0, 1] ![0, 2] (CPTPMap.ofUnitary Qubit.H) ∧
    tpmStrictViolationProb 1 qubitHamiltonian twoLevelFinalH 1 1 ![0, 1] ![0, 2]
        (CPTPMap.ofUnitary Qubit.H) = 1 / 2 ∧
    0 < tpmViolationTailProb 1 qubitHamiltonian twoLevelFinalH 1 1 ![0, 1] ![0, 2]
        (CPTPMap.ofUnitary Qubit.H) (1 / 2) ∧
    tpmViolationTailProb 1 qubitHamiltonian twoLevelFinalH 1 1 ![0, 1] ![0, 2]
        (CPTPMap.ofUnitary Qubit.H) (1 / 2) < Real.exp (-1 * (1 / 2 : ℝ)) ∧
    (∀ U : 𝐔[Fin 2], groundResetChannel ≠ CPTPMap.ofUnitary U) ∧
    groundResetChannel.map 1 ≠ 1 ∧
    (∑ n : Fin 2, ∑ m : Fin 2,
      tpmJointProb 1 qubitHamiltonian 1 1 groundResetChannel n m = 1) ∧
    tpmExpWorkAvg 1 qubitHamiltonian 1 1 ![0, 1] ![0, 2] groundResetChannel =
      2 / partitionFunction 1 qubitHamiltonian ∧
    tpmExpWorkAvg 1 qubitHamiltonian 1 1 ![0, 1] ![0, 2] groundResetChannel ≠
      partitionFunction 1 twoLevelFinalH / partitionFunction 1 qubitHamiltonian ∧
    tpmMeanWork 1 qubitHamiltonian 1 1 ![0, 1] ![0, 2] groundResetChannel <
      freeEnergyDiff 1 qubitHamiltonian twoLevelFinalH ∧
    Real.exp (-1 * (1 / 10 : ℝ)) <
      tpmViolationTailProb 1 qubitHamiltonian twoLevelFinalH 1 1 ![0, 1] ![0, 2]
        groundResetChannel (1 / 10) := by
  have hMain := jarzynski_tasaki_equality_second_law_and_tail
    1 one_pos qubitHamiltonian twoLevelFinalH 1 1 ![0, 1] ![0, 2]
    twoLevel_H0_eq twoLevel_H1_eq Qubit.H
  have hZ₀_pos : 0 < partitionFunction 1 qubitHamiltonian := hMain.1
  have hZ₀_eq := twoLevel_Z0_eq
  obtain ⟨hDF_gt, hDF_lt⟩ := twoLevel_freeEnergyDiff_bounds
  have hJoint_H : ∀ n m : Fin 2,
      tpmJointProb 1 qubitHamiltonian 1 1 (CPTPMap.ofUnitary Qubit.H) n m =
        (Real.exp (-1 * ![(0 : ℝ), 1] n) / partitionFunction 1 qubitHamiltonian) * (1 / 2) :=
    fun n m => by
      have hprod := tpmJointProb_hadamard n m
      have h2Z : 2 * partitionFunction 1 qubitHamiltonian ≠ 0 := by positivity
      calc tpmJointProb 1 qubitHamiltonian 1 1 (CPTPMap.ofUnitary Qubit.H) n m
        _ = (2 * partitionFunction 1 qubitHamiltonian *
              tpmJointProb 1 qubitHamiltonian 1 1 (CPTPMap.ofUnitary Qubit.H) n m) /
            (2 * partitionFunction 1 qubitHamiltonian) := by field_simp [h2Z]
        _ = Real.exp (-1 * ![(0 : ℝ), 1] n) / (2 * partitionFunction 1 qubitHamiltonian) := by
            rw [hprod]
        _ = (Real.exp (-1 * ![(0 : ℝ), 1] n) / partitionFunction 1 qubitHamiltonian) * (1 / 2) := by
            ring
  have hMeanWork_H :
      tpmMeanWork 1 qubitHamiltonian 1 1 ![0, 1] ![0, 2] (CPTPMap.ofUnitary Qubit.H) =
        1 / partitionFunction 1 qubitHamiltonian := by
    rw [tpmMeanWork, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, hJoint_H, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    ring
  have hStrict_SL_H :
      freeEnergyDiff 1 qubitHamiltonian twoLevelFinalH <
        tpmMeanWork 1 qubitHamiltonian 1 1 ![0, 1] ![0, 2] (CPTPMap.ofUnitary Qubit.H) := by
    rw [hMeanWork_H, hZ₀_eq]
    have h1 : (1 / 2 : ℝ) < 1 / (1 + Real.exp (-1)) := by
      have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      have hden : 0 < 1 + Real.exp (-1) := by positivity
      rw [div_lt_div_iff₀ (by norm_num) hden]
      linarith
    linarith
  have hStrictViol_H :
      tpmStrictViolationProb 1 qubitHamiltonian twoLevelFinalH 1 1 ![0, 1] ![0, 2]
        (CPTPMap.ofUnitary Qubit.H) = 1 / 2 := by
    classical
    rw [tpmStrictViolationProb, Finset.sum_filter, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, hJoint_H, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h00 : (0 : ℝ) - 0 < freeEnergyDiff 1 qubitHamiltonian twoLevelFinalH := by linarith
    have h01 : ¬ ((2 : ℝ) - 0 < freeEnergyDiff 1 qubitHamiltonian twoLevelFinalH) := by linarith
    have h10 : (0 : ℝ) - 1 < freeEnergyDiff 1 qubitHamiltonian twoLevelFinalH := by linarith
    have h11 : ¬ ((2 : ℝ) - 1 < freeEnergyDiff 1 qubitHamiltonian twoLevelFinalH) := by linarith
    simp only [h00, h01, h10, h11, ite_true, ite_false]
    have hsum :
        (Real.exp (-1 * 0) / partitionFunction 1 qubitHamiltonian) * (1 / 2) + 0 +
          ((Real.exp (-1 * 1) / partitionFunction 1 qubitHamiltonian) * (1 / 2) + 0) =
        (1 + Real.exp (-1)) / partitionFunction 1 qubitHamiltonian * (1 / 2) := by
      norm_num
      ring
    rw [hsum, ← hZ₀_eq, div_self hZ₀_pos.ne', one_mul]
  have hTailHalf_H :
      tpmViolationTailProb 1 qubitHamiltonian twoLevelFinalH 1 1 ![0, 1] ![0, 2]
        (CPTPMap.ofUnitary Qubit.H) (1 / 2) =
        (Real.exp (-1) / partitionFunction 1 qubitHamiltonian) * (1 / 2) := by
    classical
    rw [tpmViolationTailProb, Finset.sum_filter, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, hJoint_H, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h00 : ¬ ((0 : ℝ) - 0 ≤ freeEnergyDiff 1 qubitHamiltonian twoLevelFinalH - 1 / 2) := by
      linarith
    have h01 : ¬ ((2 : ℝ) - 0 ≤ freeEnergyDiff 1 qubitHamiltonian twoLevelFinalH - 1 / 2) := by
      linarith
    have h10 : (0 : ℝ) - 1 ≤ freeEnergyDiff 1 qubitHamiltonian twoLevelFinalH - 1 / 2 := by
      linarith
    have h11 : ¬ ((2 : ℝ) - 1 ≤ freeEnergyDiff 1 qubitHamiltonian twoLevelFinalH - 1 / 2) := by
      linarith
    simp only [h00, h01, h10, h11, ite_true, ite_false]
    norm_num
  have hTailHalf_pos :
      0 < tpmViolationTailProb 1 qubitHamiltonian twoLevelFinalH 1 1 ![0, 1] ![0, 2]
        (CPTPMap.ofUnitary Qubit.H) (1 / 2) := by
    rw [hTailHalf_H]
    positivity
  have hTailHalf_lt :
      tpmViolationTailProb 1 qubitHamiltonian twoLevelFinalH 1 1 ![0, 1] ![0, 2]
        (CPTPMap.ofUnitary Qubit.H) (1 / 2) < Real.exp (-1 * (1 / 2 : ℝ)) := by
    rw [hTailHalf_H, hZ₀_eq]
    set t : ℝ := Real.exp (-1 / 2) with ht_def
    have ht_pos : 0 < t := Real.exp_pos _
    have ht_lt_one : t < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hsq : Real.exp (-1) = t ^ 2 := by
      rw [ht_def, sq, ← Real.exp_add]
      norm_num
    have hrhs : Real.exp (-1 * (1 / 2 : ℝ)) = t := by
      rw [ht_def]
      congr 1
      norm_num
    rw [hsq, hrhs]
    have hden : 0 < 1 + t ^ 2 := by positivity
    rw [div_mul_div_comm, mul_one, div_lt_iff₀ (by positivity : 0 < (1 + t ^ 2) * 2)]
    nlinarith
  obtain ⟨hReset_not_unitary, hReset_not_unital, hReset_norm, hReset_expWork_mul,
    hReset_expWork_mul_ne, hReset_meanWork_lt, hReset_tail_gt⟩ := twoLevel_groundReset_controls
  have hReset_expWork :
      tpmExpWorkAvg 1 qubitHamiltonian 1 1 ![0, 1] ![0, 2] groundResetChannel =
        2 / partitionFunction 1 qubitHamiltonian :=
    (eq_div_iff hZ₀_pos.ne').mpr hReset_expWork_mul
  have hReset_expWork_ne :
      tpmExpWorkAvg 1 qubitHamiltonian 1 1 ![0, 1] ![0, 2] groundResetChannel ≠
        partitionFunction 1 twoLevelFinalH / partitionFunction 1 qubitHamiltonian := fun heq =>
    hReset_expWork_mul_ne (by rw [heq, div_mul_cancel₀ _ hZ₀_pos.ne'])
  exact ⟨hZ₀_pos, twoLevel_H0_eq, twoLevel_H1_eq, hMain.2.2.2.1, hMain.2.2.2.2.1,
    hStrict_SL_H, hStrictViol_H, hTailHalf_pos, hTailHalf_lt,
    hReset_not_unitary, hReset_not_unital, hReset_norm, hReset_expWork, hReset_expWork_ne,
    hReset_meanWork_lt, hReset_tail_gt⟩

assert_no_sorry jarzynski_tasaki_equality_second_law_and_tail
assert_pure_kernel jarzynski_tasaki_equality_second_law_and_tail
assert_statement_coupled jarzynski_tasaki_equality_second_law_and_tail [
  partitionFunction, gibbsState, freeEnergyDiff, tpmJointProb,
  tpmExpWorkAvg, tpmMeanWork, tpmViolationTailProb, CPTPMap.ofUnitary
]

assert_no_sorry jarzynski_two_level_witness_and_controls
assert_pure_kernel jarzynski_two_level_witness_and_controls
assert_statement_coupled jarzynski_two_level_witness_and_controls [
  partitionFunction, qubitHamiltonian, twoLevelFinalH, freeEnergyDiff,
  tpmJointProb, tpmExpWorkAvg, tpmMeanWork, tpmStrictViolationProb,
  tpmViolationTailProb, Qubit.H, groundResetChannel, CPTPMap.ofUnitary
]

end PhysProof.InformationThermodynamics.JarzynskiTasakiEquality
