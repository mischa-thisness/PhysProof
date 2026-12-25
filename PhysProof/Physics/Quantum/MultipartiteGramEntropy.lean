import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Rank
import PhysProof.QuantumInfo.Entanglement
import PhysProof.Util.AssertPureKernel

/-! Multipartite Gram Entropy — Product additivity, Schur-Hadamard channels, GHZ SSA, SLOCC rank vs Procrustean filter, and prime-cutoff entanglement. -/

noncomputable section

open scoped BigOperators ComplexOrder Matrix MatrixOrder Kronecker RealInnerProductSpace

section QuantumInfoPrimitives

variable {d a b c : Type*} [Fintype d] [DecidableEq d] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]

theorem Hₛ_prod {α β : Type*} [Fintype α] [Fintype β] (p : ProbDistribution α) (q : ProbDistribution β) :
    Hₛ (p.prod q) = Hₛ p + Hₛ q := by
  unfold Hₛ H₁; rw [Fintype.sum_prod_type]
  simp only [ProbDistribution.prod_def, Prob.coe_mul, Real.negMulLog_mul, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, q.normalized, p.normalized, one_mul]
theorem Sᵥₙ_prod (ρ : MState a) (σ : MState b) : Sᵥₙ (ρ ⊗ᴹ σ) = Sᵥₙ ρ + Sᵥₙ σ := by
  obtain ⟨e, he⟩ := MState.spectrum_prod ρ σ
  rw [Sᵥₙ, Hₛ, ← e.sum_comp]; simp_rw [he]; exact Hₛ_prod ρ.spectrum σ.spectrum
theorem qMutualInfo_prod_eq_zero (ρ : MState a) (σ : MState b) : qMutualInfo (ρ ⊗ᴹ σ) = 0 := by
  rw [qMutualInfo, MState.traceRight_prod_eq, MState.traceLeft_prod_eq, Sᵥₙ_prod]; ring
theorem Sᵥₙ_eq_zero_iff_pure (ρ : MState d) : Sᵥₙ ρ = 0 ↔ ∃ ψ : Ket d, ρ = MState.pure ψ := by
  refine ⟨fun hS => (MState.pure_iff_purity_one ρ).mpr ?_, fun ⟨ψ, hψ⟩ => hψ ▸ Sᵥₙ_of_pure_zero ψ⟩
  have hsq : ∀ i : d, ρ.M.H.eigenvalues i ^ 2 = ρ.M.H.eigenvalues i := fun i => by
    have hi : -ρ.M.H.eigenvalues i * Real.log (ρ.M.H.eigenvalues i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => H₁_nonneg (ρ.spectrum j)).mp hS i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hi with h | h
    · simp [neg_eq_zero.mp h]
    · rcases Real.log_eq_zero.mp h with h1 | h1 | h1 <;> first | (simp [h1]; done) | linarith [ρ.eigenvalue_nonneg i]
  rw [MState.purity, real_inner_self_eq_norm_sq, HermitianMat.norm_eq_sum_eigenvalues_sq]; simp_rw [hsq]; exact ρ.spectrum.normalized
theorem qMutualInfo_pure_pos_of_not_separable (ψ : Ket (a × b)) (h : ¬ (MState.pure ψ).IsSeparable) :
    0 < qMutualInfo (MState.pure ψ) := by
  rw [qMutualInfo, ← Sᵥₙ_of_partial_eq ψ, Sᵥₙ_of_pure_zero]
  have hne : Sᵥₙ (MState.pure ψ).traceLeft ≠ 0 := fun hz => by
    obtain ⟨φ, hφ⟩ := (Sᵥₙ_eq_zero_iff_pure _).mp hz; exact h ((MState.pure_separable_iff_traceLeft_pure_het ψ).mpr ⟨φ, hφ.symm⟩)
  linarith [lt_of_le_of_ne (Sᵥₙ_nonneg (MState.pure ψ).traceLeft) (Ne.symm hne)]

private def hadamardMap (C : Matrix d d ℂ) : MatrixMap d d ℂ where
  toFun X := C ⊙ X
  map_add' X Y := Matrix.hadamard_add C X Y
  map_smul' r X := by ext i j; simp [Matrix.hadamard_apply]; ring
def hadamardChannel (C : Matrix d d ℂ) (hPSD : C.PosSemidef) (hDiag : ∀ i, C i i = 1) : CPTPMap d d where
  map := hadamardMap C
  cp := by
    apply MatrixMap.isCompletelyPositive_of_choi_posSemidef
    let δ : d × d → ℂ := fun p => if p.1 = p.2 then 1 else 0
    have hchoi : (hadamardMap C).choi_matrix = C.submatrix Prod.fst Prod.fst ⊙ Matrix.vecMulVec δ (star δ) := by
      ext ⟨i, x⟩ ⟨j, y⟩
      simp only [MatrixMap.choi_matrix, hadamardMap, Matrix.of_apply, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.hadamard_apply, Matrix.single_apply, Matrix.submatrix_apply, Matrix.vecMulVec_apply, Pi.star_apply, δ]
      by_cases h1 : i = x <;> by_cases h2 : j = y <;> simp [h1, h2, eq_comm]
    rw [hchoi]; exact (hPSD.submatrix Prod.fst).hadamard (Matrix.PosSemidef.outer_self_conj δ)
  TP X := by simp only [hadamardMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace, Matrix.diag, Matrix.hadamard_apply, hDiag, one_mul]
theorem hadamardChannel_apply (C : Matrix d d ℂ) (hPSD : C.PosSemidef) (hDiag : ∀ i, C i i = 1) (ρ : MState d) : (hadamardChannel C hPSD hDiag ρ).m = C ⊙ ρ.m := rfl
theorem hadamardChannel_qRelativeEnt_DPI (C : Matrix d d ℂ) (hPSD : C.PosSemidef) (hDiag : ∀ i, C i i = 1) (ρ σ : MState d) :
    qRelativeEnt (hadamardChannel C hPSD hDiag ρ) (hadamardChannel C hPSD hDiag σ) ≤ qRelativeEnt ρ σ := qRelativeEnt_DPI (hadamardChannel C hPSD hDiag) ρ σ
theorem hadamardChannel_sandwichedRenyiEntropy_DPI {α : ℝ} (hα : 1 / 2 ≤ α) (C : Matrix d d ℂ) (hPSD : C.PosSemidef)
    (hDiag : ∀ i, C i i = 1) (ρ σ : MState d) :
    sandwichedRenyiEntropy α (hadamardChannel C hPSD hDiag ρ) (hadamardChannel C hPSD hDiag σ) ≤
      sandwichedRenyiEntropy α ρ σ := sandwichedRenyiEntropy_DPI hα (hadamardChannel C hPSD hDiag) ρ σ
theorem hadamardChannel_uniform [Nonempty d] (C : Matrix d d ℂ) (hPSD : C.PosSemidef) (hDiag : ∀ i, C i i = 1) :
    hadamardChannel C hPSD hDiag (MState.uniform : MState d) = MState.uniform := by
  apply MState.ext_m; ext i j
  by_cases hij : i = j <;> simp [hadamardChannel_apply, Matrix.hadamard_apply, MState.uniform,
    MState.ofClassical, MState.m, HermitianMat.diagonal_mat, hij, hDiag]
theorem qRelativeEnt_uniform [Nonempty d] (ρ : MState d) :
    qRelativeEnt ρ MState.uniform = ENNReal.ofReal (Real.log (Fintype.card d : ℝ) - Sᵥₙ ρ) := by
  have hn : (0 : ℝ) < (Fintype.card d : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have huM : (MState.uniform : MState d).M = HermitianMat.diagonal ℂ (fun _ => (Fintype.card d : ℝ)⁻¹) := by
    simp only [MState.uniform, MState.coe_ofClassical, ProbDistribution.uniform_def]
  have hker : (MState.uniform : MState d).M.ker ≤ ρ.M.ker := fun v hv => by
    have hv0 : v = 0 := WithLp.ofLp_injective 2 <| funext fun i => by
      have hi := congrFun (congrArg WithLp.ofLp (LinearMap.mem_ker.mp hv)) i
      change ((MState.uniform : MState d).M.mat.mulVec v.ofLp) i = 0 at hi
      rw [huM, HermitianMat.diagonal_mat, Matrix.mulVec_diagonal] at hi
      exact (mul_eq_zero.mp hi).resolve_left (Complex.ofReal_ne_zero.mpr (inv_ne_zero hn.ne'))
    exact hv0 ▸ Submodule.zero_mem _
  have hlog : (MState.uniform : MState d).M.log = Real.log (Fintype.card d : ℝ)⁻¹ • 1 := by
    rw [huM, HermitianMat.log, HermitianMat.cfc_diagonal]; apply HermitianMat.ext; ext i j
    by_cases hij : i = j <;> simp [HermitianMat.diagonal_mat, HermitianMat.mat_smul, HermitianMat.mat_one, hij]
  unfold qRelativeEnt
  simp only [hker, ↓reduceIte, hlog, HermitianMat.inner_sub_left, HermitianMat.inner_smul_right,
    HermitianMat.inner_one, ρ.tr, mul_one, Real.log_inv]
  rw [show ⟪ρ.M, ρ.M.log⟫ = -Sᵥₙ ρ by rw [Sᵥₙ_eq_neg_trace_log, HermitianMat.inner_comm]; ring]; congr 1; ring
theorem Sᵥₙ_le_hadamardChannel (C : Matrix d d ℂ) (hPSD : C.PosSemidef) (hDiag : ∀ i, C i i = 1) (ρ : MState d) :
    Sᵥₙ ρ ≤ Sᵥₙ (hadamardChannel C hPSD hDiag ρ) := by
  have : Nonempty d := ρ.nonempty
  have hdpi := hadamardChannel_qRelativeEnt_DPI C hPSD hDiag ρ MState.uniform
  rw [hadamardChannel_uniform C hPSD hDiag, qRelativeEnt_uniform, qRelativeEnt_uniform] at hdpi
  have hnn : 0 ≤ Real.log (Fintype.card d : ℝ) - Sᵥₙ ρ := by simpa [Finset.card_univ] using sub_nonneg.mpr (Sᵥₙ_le_log_d ρ)
  linarith [(ENNReal.ofReal_le_ofReal_iff hnn).mp hdpi]
omit [DecidableEq d] in private theorem ones_posSemidef : (Matrix.of fun _ _ : d => (1 : ℂ)).PosSemidef := by
  simpa [Matrix.vecMulVec] using Matrix.PosSemidef.outer_self_conj (fun _ : d => (1 : ℂ))
theorem hadamardChannel_ones_control (ρ : MState d) :
    hadamardChannel (Matrix.of fun _ _ : d => (1 : ℂ)) ones_posSemidef (fun _ => rfl) = CPTPMap.id ∧
    Sᵥₙ (hadamardChannel (Matrix.of fun _ _ : d => (1 : ℂ)) ones_posSemidef (fun _ => rfl) ρ) = Sᵥₙ ρ := by
  have hid : hadamardChannel (Matrix.of fun _ _ : d => (1 : ℂ)) ones_posSemidef (fun _ => rfl) = CPTPMap.id := by
    apply CPTPMap.ext; ext X i j; simp [hadamardChannel, hadamardMap, Matrix.hadamard_apply]
  exact ⟨hid, by rw [hid, CPTPMap.id_MState]⟩
theorem hadamardChannel_one_eq_diagonal (ρ : MState d) :
    (hadamardChannel (1 : Matrix d d ℂ) Matrix.PosSemidef.one (fun _ => Matrix.one_apply_eq _) ρ).m = Matrix.diagonal ρ.m.diag := by
  simpa [hadamardChannel_apply] using Matrix.one_hadamard (M := ρ.m)

end QuantumInfoPrimitives

section GhzAndSlocc

def ghz3Ket (r : ℕ) [NeZero r] : Ket (Fin r × Fin r × Fin r) where
  vec p := if p.1 = p.2.1 ∧ p.1 = p.2.2 then ((Real.sqrt (r : ℝ) : ℝ) : ℂ)⁻¹ else 0
  normalized' := by
    have hr : (0 : ℝ) < r := Nat.cast_pos.mpr (NeZero.pos r)
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    have h1 : ∀ i : Fin r, (∑ j : Fin r, ∑ k : Fin r,
        ‖(if i = j ∧ i = k then (((Real.sqrt (r : ℝ) : ℝ) : ℂ)⁻¹) else 0)‖ ^ 2) = (r : ℝ)⁻¹ := fun i => by
      rw [Finset.sum_eq_single i (fun j _ hj => Finset.sum_eq_zero fun k _ => by simp [Ne.symm hj]) (by simp),
        Finset.sum_eq_single i (fun k _ hk => by simp [Ne.symm hk]) (by simp)]; simp [Real.sq_sqrt hr.le]
    simp_rw [h1]; simp [mul_inv_cancel₀ hr.ne']
theorem Sᵥₙ_ghz3_marginals (r : ℕ) [NeZero r] :
    Sᵥₙ (MState.pure (ghz3Ket r)).traceRight = Real.log r ∧ Sᵥₙ (MState.pure (ghz3Ket r)).traceLeft = Real.log r ∧
    Sᵥₙ (MState.pure (ghz3Ket r)).traceLeft.traceRight = Real.log r ∧ Sᵥₙ (MState.pure (ghz3Ket r)).assoc'.traceRight = Real.log r := by
  have hr : (0 : ℝ) < r := Nat.cast_pos.mpr (NeZero.pos r)
  have hsq : (((Real.sqrt (r : ℝ) : ℝ) : ℂ)⁻¹) * (((Real.sqrt (r : ℝ) : ℝ) : ℂ)⁻¹) = ((r : ℝ)⁻¹ : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hr.le]
  have hu : Sᵥₙ (MState.uniform : MState (Fin r)) = Real.log r := by rw [MState.uniform, Sᵥₙ_ofClassical, Hₛ_uniform]; simp [Finset.card_univ]
  have hsym12 : ∀ x y z : Fin r, ghz3Ket r (y, x, z) = ghz3Ket r (x, y, z) := fun x y z => by
    simp only [ghz3Ket, Ket.apply]; by_cases h : x = y <;> simp [h, Ne.symm]
  have hsym13 : ∀ x y z : Fin r, ghz3Ket r (z, y, x) = ghz3Ket r (x, y, z) := fun x y z => by
    simp only [ghz3Ket, Ket.apply]; by_cases h : x = z <;> simp [h, Ne.symm]
  have hA : (MState.pure (ghz3Ket r)).traceRight = MState.uniform := by
    apply MState.ext_m; ext i j; change (∑ p : Fin r × Fin r, ghz3Ket r (i, p) * star (ghz3Ket r (j, p))) = _
    rw [Fintype.sum_prod_type,
      Finset.sum_eq_single i (fun x _ hx => Finset.sum_eq_zero fun y _ => by simp [ghz3Ket, Ket.apply, Ne.symm hx]) (by simp),
      Finset.sum_eq_single i (fun y _ hy => by simp [ghz3Ket, Ket.apply, Ne.symm hy]) (by simp)]
    by_cases hij : i = j <;> simp [ghz3Ket, Ket.apply, MState.uniform, MState.ofClassical, MState.m, HermitianMat.diagonal_mat, hij, Ne.symm, hsq]
  have hB : (MState.pure (ghz3Ket r)).traceLeft.traceRight = (MState.pure (ghz3Ket r)).traceRight := by
    apply MState.ext_m; ext i j
    change (∑ k, ∑ l, ghz3Ket r (l, i, k) * star (ghz3Ket r (l, j, k))) = ∑ p : Fin r × Fin r, ghz3Ket r (i, p) * star (ghz3Ket r (j, p))
    rw [Fintype.sum_prod_type, Finset.sum_comm]; simp_rw [hsym12]
  have hAB : (MState.pure (ghz3Ket r)).assoc'.traceRight = (MState.pure (ghz3Ket r)).traceLeft.SWAP := by
    apply MState.ext_m; ext ⟨x, y⟩ ⟨x', y'⟩
    change (∑ z, ghz3Ket r (x, y, z) * star (ghz3Ket r (x', y', z))) = ∑ z, ghz3Ket r (z, y, x) * star (ghz3Ket r (z, y', x'))
    simp_rw [hsym13]
  exact ⟨by rw [hA, hu], by rw [Sᵥₙ_of_partial_eq, hA, hu], by rw [hB, hA, hu], by rw [hAB, Sᵥₙ_of_SWAP_eq, Sᵥₙ_of_partial_eq, hA, hu]⟩
theorem ghz3_SSA_and_qcmi (r : ℕ) [NeZero r] :
    Sᵥₙ (MState.pure (ghz3Ket r)) + Sᵥₙ (MState.pure (ghz3Ket r)).traceLeft.traceRight ≤
      Sᵥₙ (MState.pure (ghz3Ket r)).assoc'.traceRight + Sᵥₙ (MState.pure (ghz3Ket r)).traceLeft ∧
    qcmi (MState.pure (ghz3Ket r)) = Real.log r := by
  refine ⟨Sᵥₙ_strong_subadditivity _, ?_⟩
  obtain ⟨_, hBC, hB, hAB⟩ := Sᵥₙ_ghz3_marginals r; rw [qcmi, hAB, hBC, hB, Sᵥₙ_of_pure_zero]; ring
theorem Sᵥₙ_ketProd3_marginals {a b c : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    (ψ₁ : Ket a) (ψ₂ : Ket b) (ψ₃ : Ket c) : Sᵥₙ (MState.pure (ψ₁ ⊗ᵠ (ψ₂ ⊗ᵠ ψ₃))).traceRight = 0 ∧ Sᵥₙ (MState.pure (ψ₁ ⊗ᵠ (ψ₂ ⊗ᵠ ψ₃))).traceLeft = 0 := by
  simp [MState.pure_prod_pure, Sᵥₙ_prod, Sᵥₙ_of_pure_zero]

def sloccKet {a b a' b' : Type*} [Fintype a] [Fintype b] [Fintype a'] [Fintype b']
    (A : Matrix a' a ℂ) (B : Matrix b' b ℂ) (ψ : Ket (a × b)) (h : (A ⊗ₖ B).mulVec ψ.vec ≠ 0) : Ket (a' × b') where
  vec p := ((Real.sqrt (∑ q, ‖(A ⊗ₖ B).mulVec ψ.vec q‖ ^ 2) : ℝ) : ℂ)⁻¹ * (A ⊗ₖ B).mulVec ψ.vec p
  normalized' := by
    have hpos : 0 < ∑ q, ‖(A ⊗ₖ B).mulVec ψ.vec q‖ ^ 2 := by
      by_contra hle; have h0 := le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      apply h; funext q
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h0 q (Finset.mem_univ q)))
    simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
      Real.sq_sqrt hpos.le, ← Finset.mul_sum]; exact inv_mul_cancel₀ hpos.ne'
theorem slocc_marginal_rank_le {a b a' b' : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b'] (A : Matrix a' a ℂ) (B : Matrix b' b ℂ)
    (ψ : Ket (a × b)) (h : (A ⊗ₖ B).mulVec ψ.vec ≠ 0) :
    ((MState.pure (sloccKet A B ψ h)).traceRight).m.rank ≤ ((MState.pure ψ).traceRight).m.rank := by
  let M : Matrix a b ℂ := Matrix.of fun i j => ψ (i, j)
  let c : ℂ := ((Real.sqrt (∑ q, ‖(A ⊗ₖ B).mulVec ψ.vec q‖ ^ 2) : ℝ) : ℂ)⁻¹
  let M' : Matrix a' b' ℂ := Matrix.of fun i j => sloccKet A B ψ h (i, j)
  have hR : ((MState.pure ψ).traceRight).m = M * Mᴴ := by ext i j; simp [M, MState.m, HermitianMat.traceRight_mat, Matrix.mul_apply]
  have hR' : ((MState.pure (sloccKet A B ψ h)).traceRight).m = M' * M'ᴴ := by ext i j; simp [M', MState.m, HermitianMat.traceRight_mat, Matrix.mul_apply]
  have hM' : M' = (Matrix.diagonal fun _ : a' => c) * (A * M * Bᵀ) := by
    ext i j; rw [Matrix.diagonal_mul]
    simp only [M', M, sloccKet, Ket.apply, c, Matrix.of_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Matrix.kronecker_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  rw [hR, hR', Matrix.rank_self_mul_conjTranspose, Matrix.rank_self_mul_conjTranspose, hM']
  exact (Matrix.rank_mul_le_right _ _).trans ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))

def procrusteanKet : Ket (Fin 2 × Fin 2) where
  vec p := if p = (0, 0) then (3 / 5 : ℂ) else if p = (1, 1) then (4 / 5 : ℂ) else 0
  normalized' := by rw [Fintype.sum_prod_type, Fin.sum_univ_two]; simp [Fin.sum_univ_two]; norm_num
def procrusteanFilter : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(4 / 5 : ℂ), (3 / 5 : ℂ)]
theorem slocc_localFilter_Sᵥₙ_not_monotone :
    IsUnit procrusteanFilter ∧
    ∃ h : (procrusteanFilter ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).mulVec procrusteanKet.vec ≠ 0,
      sloccKet procrusteanFilter 1 procrusteanKet h = Ket.MES (Fin 2) ∧
      Sᵥₙ (MState.pure procrusteanKet).traceRight < Sᵥₙ (MState.pure (sloccKet procrusteanFilter 1 procrusteanKet h)).traceRight ∧
      Sᵥₙ (MState.pure (sloccKet procrusteanFilter 1 procrusteanKet h)).traceRight = Real.log 2 := by
  have hunit : IsUnit procrusteanFilter := by
    rw [Matrix.isUnit_iff_isUnit_det, procrusteanFilter, Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  have hmv : ∀ p : Fin 2 × Fin 2, (procrusteanFilter ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).mulVec procrusteanKet.vec p =
      if p.1 = p.2 then (12 / 25 : ℂ) else 0 := fun ⟨i, j⟩ => by
    fin_cases i <;> fin_cases j <;>
      simp [procrusteanFilter, procrusteanKet, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num
  have hne : (procrusteanFilter ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).mulVec procrusteanKet.vec ≠ 0 := by
    intro hz; have h0 := congrFun hz (0, 0); rw [hmv (0, 0)] at h0; norm_num at h0
  have hmes : sloccKet procrusteanFilter 1 procrusteanKet hne = Ket.MES (Fin 2) := by
    have hsum : ∑ q : Fin 2 × Fin 2, ‖(procrusteanFilter ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).mulVec procrusteanKet.vec q‖ ^ 2 =
        2 * (12 / 25 : ℝ) ^ 2 := by simp_rw [hmv]; rw [Fintype.sum_prod_type, Fin.sum_univ_two]; simp [Fin.sum_univ_two]; norm_num
    have hrt : Real.sqrt (2 * (12 / 25 : ℝ) ^ 2) = Real.sqrt 2 * (12 / 25 : ℝ) := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    apply Ket.ext; intro ⟨i, j⟩; simp only [sloccKet, Ket.apply, Ket.MES, Fintype.card_fin]; rw [hsum, hrt, hmv]
    split_ifs <;> [ (push_cast; field_simp); simp ]
  have htr0 : (MState.pure procrusteanKet).traceRight = MState.ofClassical (ProbDistribution.coin ⟨9 / 25, by norm_num, by norm_num⟩) := by
    apply MState.ext_m; ext i j
    fin_cases i <;> fin_cases j <;> simp [procrusteanKet, MState.m, HermitianMat.traceRight_mat, MState.pure_apply,
      Ket.apply, MState.ofClassical, HermitianMat.diagonal_mat, ProbDistribution.coin, map_ofNat] <;> norm_num
  have hS0 : Sᵥₙ (MState.pure procrusteanKet).traceRight < Real.log 2 := by
    rw [htr0, Sᵥₙ_ofClassical, Hₛ_coin, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]; unfold Real.negMulLog
    have hlg : ∀ x : ℝ, 0 < x → Real.log (x⁻¹ / 2) = -Real.log x - Real.log 2 := fun x hx => by
      rw [Real.log_div (inv_ne_zero hx.ne') (by norm_num), Real.log_inv]
    have h1 := Real.log_lt_sub_one_of_pos (x := (9 / 25 : ℝ)⁻¹ / 2) (by norm_num) (by norm_num)
    have h2 := Real.log_lt_sub_one_of_pos (x := (1 - 9 / 25 : ℝ)⁻¹ / 2) (by norm_num) (by norm_num)
    rw [hlg _ (by norm_num)] at h1; rw [hlg _ (by norm_num)] at h2; linarith
  have hS1 : Sᵥₙ (MState.pure (sloccKet procrusteanFilter 1 procrusteanKet hne)).traceRight = Real.log 2 := by
    rw [hmes, traceRight_pure_MES, MState.uniform, Sᵥₙ_ofClassical, Hₛ_uniform]; simp [Finset.card_univ]
  exact ⟨hunit, hne, hmes, by linarith, hS1⟩

end GhzAndSlocc

section PrimeCutoffEntanglement

def primeBoxKet : Ket (Fin 3 × Fin 2) := ⟨fun _ => ((Real.sqrt 6 : ℝ) : ℂ)⁻¹, by simp⟩
theorem primeBoxKet_separable_and_zero_mutualInfo :
    (MState.pure primeBoxKet).IsSeparable ∧ qMutualInfo (MState.pure primeBoxKet) = 0 := by
  let ψ₂ : Ket (Fin 3) := ⟨fun _ => ((Real.sqrt 3 : ℝ) : ℂ)⁻¹, by simp⟩
  let ψ₃ : Ket (Fin 2) := ⟨fun _ => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹, by simp⟩
  have hprod : primeBoxKet = ψ₂ ⊗ᵠ ψ₃ := Ket.ext fun _ => by
    simp only [primeBoxKet, Ket.prod, Ket.apply, ψ₂, ψ₃, ← mul_inv, ← Complex.ofReal_mul, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  rw [hprod, MState.pure_prod_pure]; exact ⟨MState.IsSeparable_prod _ _, qMutualInfo_prod_eq_zero _ _⟩
theorem primeBoxWeighted_separable_and_zero_mutualInfo (ψ₂ : Ket (Fin 3)) (ψ₃ : Ket (Fin 2)) :
    (MState.pure (ψ₂ ⊗ᵠ ψ₃)).IsSeparable ∧ qMutualInfo (MState.pure (ψ₂ ⊗ᵠ ψ₃)) = 0 := by rw [MState.pure_prod_pure]; exact ⟨MState.IsSeparable_prod _ _, qMutualInfo_prod_eq_zero _ _⟩
def primeCutoffKet : Ket (Fin 3 × Fin 2) :=
  ⟨fun p => if 2 ^ p.1.val * 3 ^ p.2.val ≤ 6 then ((Real.sqrt 5 : ℝ) : ℂ)⁻¹ else 0, by
    rw [Fintype.sum_prod_type, Fin.sum_univ_three]; simp [Fin.sum_univ_two]; norm_num⟩
theorem primeCutoffKet_not_separable : ¬ (MState.pure primeCutoffKet).IsSeparable := by
  rw [MState.pure_separable_iff_IsProd]; rintro ⟨ξ, η, h⟩
  have h21 := congrFun (congrArg Ket.vec h) (2, 1)
  have h20 := congrFun (congrArg Ket.vec h) (2, 0)
  have h01 := congrFun (congrArg Ket.vec h) (0, 1)
  simp [primeCutoffKet, Ket.prod, Ket.apply] at h21 h20 h01
  have hne : (((Real.sqrt 5 : ℝ) : ℂ)⁻¹) ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))
  rcases h21 with hξ | hη <;> [ (rw [hξ, zero_mul] at h20; exact hne h20); (rw [hη, mul_zero] at h01; exact hne h01) ]
theorem primeCutoffKet_qMutualInfo_pos : 0 < qMutualInfo (MState.pure primeCutoffKet) := qMutualInfo_pure_pos_of_not_separable primeCutoffKet primeCutoffKet_not_separable

end PrimeCutoffEntanglement

assert_pure_kernel Sᵥₙ_prod
assert_pure_kernel Sᵥₙ_le_hadamardChannel
assert_pure_kernel slocc_marginal_rank_le
assert_pure_kernel slocc_localFilter_Sᵥₙ_not_monotone
assert_pure_kernel primeCutoffKet_qMutualInfo_pos
