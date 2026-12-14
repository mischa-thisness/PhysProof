import PhysProof.QuantumInfo.Channel
import PhysProof.QuantumInfo.TraceDistance
import PhysProof.QuantumInfo.Qubit

/-! Watrous Dual-SDP Diamond Distance — Dual-SDP upper bound and rational LDL^T verifier. -/

set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

noncomputable section

open scoped BigOperators ComplexOrder Matrix MatrixOrder Kronecker RealInnerProductSpace MatrixMap

namespace PhysProof.QuantumInfo.DiamondSDP

section GenericDiamond

variable {dIn dOut dRef : Type*}
  [Fintype dIn] [DecidableEq dIn]
  [Fintype dOut] [DecidableEq dOut]
  [Fintype dRef] [DecidableEq dRef]

private theorem posSemidef_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) : Mᵀ.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    exact congrFun₂ hM.1.eq j i
  · intro x
    have hstar := hM.2 (star x)
    have heq : star x ⬝ᵥ Mᵀ.mulVec x = star (star x) ⬝ᵥ M.mulVec (star x) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply, star_star,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [heq]
    exact hstar

omit [DecidableEq dIn] [Fintype dOut] [DecidableEq dOut] in
private theorem of_choi_matrix_sub (J₁ J₂ : Matrix (dOut × dIn) (dOut × dIn) ℂ) :
    MatrixMap.of_choi_matrix (J₁ - J₂) =
      MatrixMap.of_choi_matrix J₁ - MatrixMap.of_choi_matrix J₂ := by
  ext X i j
  simp only [MatrixMap.of_choi_matrix, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
    Matrix.of_apply, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

omit [Fintype dOut] [DecidableEq dOut] in
private theorem kron_sub_left (Φ₁ Φ₂ : MatrixMap dIn dOut ℂ)
    (Ψ : MatrixMap dRef dRef ℂ) :
    MatrixMap.kron (Φ₁ - Φ₂) Ψ = MatrixMap.kron Φ₁ Ψ - MatrixMap.kron Φ₂ Ψ := by
  ext X p q
  simp only [MatrixMap.kron_def, LinearMap.sub_apply, Matrix.sub_apply, sub_mul,
    Finset.sum_sub_distrib]

omit [DecidableEq dOut] in
theorem trace_of_choi_kron_id (Z : Matrix (dOut × dIn) (dOut × dIn) ℂ)
    (X : Matrix (dIn × dRef) (dIn × dRef) ℂ) :
    (((MatrixMap.of_choi_matrix Z) ⊗ₖₘ MatrixMap.id dRef ℂ) X).trace =
      (Z.traceLeftᵀ * X.traceRight).trace := by
  simp only [Matrix.trace, Matrix.diag, MatrixMap.kron_def, MatrixMap.of_choi_matrix,
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, MatrixMap.id_apply,
    Matrix.traceLeft_apply, Matrix.traceRight_apply, Matrix.transpose_apply, Matrix.mul_apply,
    Fintype.sum_prod_type]
  have hsingle : ∀ (i : dOut) (a₁ a₂ : dIn),
      (∑ x : dIn, ∑ y : dIn, Matrix.single a₁ a₂ (1 : ℂ) x y * Z (i, x) (i, y)) =
        Z (i, a₁) (i, a₂) := fun i a₁ a₂ => by
    have h1 : ∀ x : dIn,
        (∑ y : dIn, Matrix.single a₁ a₂ (1 : ℂ) x y * Z (i, x) (i, y)) =
          if x = a₁ then Z (i, a₁) (i, a₂) else 0 := fun x => by
      by_cases hx : x = a₁
      · subst hx
        simp only [↓reduceIte]
        have h2 : ∀ y : dIn, Matrix.single x a₂ (1 : ℂ) x y * Z (i, x) (i, y) =
            if y = a₂ then Z (i, x) (i, a₂) else 0 := fun y => by
          by_cases hy : y = a₂
          · subst hy
            simp
          · simp [hy, Ne.symm hy]
        rw [Finset.sum_congr rfl fun y _ => h2 y, Finset.sum_ite_eq']
        simp
      · simp only [hx, ↓reduceIte]
        refine Finset.sum_eq_zero fun y _ => ?_
        simp [Ne.symm hx]
    rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_ite_eq']
    simp
  simp_rw [hsingle]
  have hb : ∀ (i : dOut) (u : dRef) (a₁ a₂ : dIn),
      (∑ b₁ : dRef, ∑ b₂ : dRef,
        Z (i, a₁) (i, a₂) * Matrix.single b₁ b₂ (1 : ℂ) u u * X (a₁, b₁) (a₂, b₂)) =
        Z (i, a₁) (i, a₂) * X (a₁, u) (a₂, u) := fun i u a₁ a₂ => by
    have h1 : ∀ b₁ : dRef,
        (∑ b₂ : dRef,
          Z (i, a₁) (i, a₂) * Matrix.single b₁ b₂ (1 : ℂ) u u * X (a₁, b₁) (a₂, b₂)) =
          if b₁ = u then Z (i, a₁) (i, a₂) * X (a₁, u) (a₂, u) else 0 := fun b₁ => by
      by_cases hb1 : b₁ = u
      · subst hb1
        simp only [↓reduceIte]
        have h2 : ∀ b₂ : dRef,
            Z (i, a₁) (i, a₂) * Matrix.single b₁ b₂ (1 : ℂ) b₁ b₁ * X (a₁, b₁) (a₂, b₂) =
            if b₂ = b₁ then Z (i, a₁) (i, a₂) * X (a₁, b₁) (a₂, b₁) else 0 := fun b₂ => by
          by_cases hb2 : b₂ = b₁
          · subst hb2
            simp
          · simp [hb2]
        rw [Finset.sum_congr rfl fun b₂ _ => h2 b₂, Finset.sum_ite_eq']
        simp
      · simp only [hb1, ↓reduceIte]
        refine Finset.sum_eq_zero fun b₂ _ => ?_
        simp [hb1]
    rw [Finset.sum_congr rfl fun b₁ _ => h1 b₁, Finset.sum_ite_eq']
    simp
  have hlhs :
      (∑ i : dOut, ∑ u : dRef, ∑ a₁ : dIn, ∑ a₂ : dIn, ∑ b₁ : dRef, ∑ b₂ : dRef,
        Z (i, a₁) (i, a₂) * Matrix.single b₁ b₂ (1 : ℂ) u u * X (a₁, b₁) (a₂, b₂)) =
      ∑ i : dOut, ∑ u : dRef, ∑ a₁ : dIn, ∑ a₂ : dIn, Z (i, a₁) (i, a₂) * X (a₁, u) (a₂, u) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => hb i u a₁ a₂
  rw [hlhs]
  have hrhs :
      (∑ a₂ : dIn, ∑ a₁ : dIn, (∑ i : dOut, Z (i, a₁) (i, a₂)) * (∑ u : dRef, X (a₁, u) (a₂, u))) =
      ∑ i : dOut, ∑ u : dRef, ∑ a₁ : dIn, ∑ a₂ : dIn, Z (i, a₁) (i, a₂) * X (a₁, u) (a₂, u) := by
    calc (∑ a₂ : dIn, ∑ a₁ : dIn,
            (∑ i : dOut, Z (i, a₁) (i, a₂)) * (∑ u : dRef, X (a₁, u) (a₂, u)))
      _ = ∑ a₂ : dIn, ∑ a₁ : dIn, ∑ i : dOut, ∑ u : dRef,
            Z (i, a₁) (i, a₂) * X (a₁, u) (a₂, u) := by
          refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ = ∑ a₁ : dIn, ∑ a₂ : dIn, ∑ i : dOut, ∑ u : dRef,
            Z (i, a₁) (i, a₂) * X (a₁, u) (a₂, u) := Finset.sum_comm
      _ = ∑ a₁ : dIn, ∑ i : dOut, ∑ a₂ : dIn, ∑ u : dRef,
            Z (i, a₁) (i, a₂) * X (a₁, u) (a₂, u) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : dOut, ∑ a₁ : dIn, ∑ a₂ : dIn, ∑ u : dRef,
            Z (i, a₁) (i, a₂) * X (a₁, u) (a₂, u) := Finset.sum_comm
      _ = ∑ i : dOut, ∑ a₁ : dIn, ∑ u : dRef, ∑ a₂ : dIn,
            Z (i, a₁) (i, a₂) * X (a₁, u) (a₂, u) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : dOut, ∑ u : dRef, ∑ a₁ : dIn, ∑ a₂ : dIn,
            Z (i, a₁) (i, a₂) * X (a₁, u) (a₂, u) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  exact hrhs.symm

theorem trDistance_eq_posPart_trace {d : Type*} [Fintype d] [DecidableEq d]
    (ρ σ : MState d) :
    TrDistance ρ σ = (ρ.M - σ.M)⁺.trace := by
  let A : HermitianMat d ℂ := ρ.M - σ.M
  have h2 : 2 * A⁺.trace = A.trace + A.mat.traceNorm := by
    rw [HermitianMat.posPart_eq_cfc_max, HermitianMat.trace_cfc_eq,
      ← HermitianMat.sum_eigenvalues_eq_trace A,
      Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues A.H, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : 0 ≤ A.H.eigenvalues i
    · rw [max_eq_left h, abs_of_nonneg h]; ring
    · rw [max_eq_right (le_of_not_ge h), abs_of_neg (lt_of_not_ge h)]; ring
  have htr : A.trace = 0 := by simp [A, ρ.tr, σ.tr]
  rw [htr, zero_add] at h2
  unfold TrDistance
  change (1 / 2 : ℝ) * A.mat.traceNorm = A⁺.trace
  linarith

theorem inner_projLE_eq_trDistance {d : Type*} [Fintype d] [DecidableEq d]
    (ρ σ : MState d) :
    ⟪HermitianMat.projLE 0 (ρ.M - σ.M), ρ.M - σ.M⟫ = TrDistance ρ σ := by
  let A : HermitianMat d ℂ := ρ.M - σ.M
  have hm : (HermitianMat.projLE 0 A).mat * A.mat = A⁺.mat := by
    rw [HermitianMat.projLE_zero_cfc]
    calc (A.cfc (fun x => if 0 ≤ x then 1 else 0)).mat * A.mat
      _ = (A.cfc (fun x => if 0 ≤ x then 1 else 0)).mat * (A.cfc id).mat := by
          rw [HermitianMat.cfc_id]
      _ = (A.cfc (fun x => (if 0 ≤ x then 1 else 0) * x)).mat :=
          (HermitianMat.mat_cfc_mul_apply A _ _).symm
      _ = A⁺.mat := by
          rw [HermitianMat.posPart_eq_cfc_max]
          congr 2
          funext x
          by_cases h : 0 ≤ x
          · simp [h]
          · simp [h, max_eq_right (le_of_not_ge h)]
  rw [HermitianMat.inner_eq_re_trace, hm, ← HermitianMat.trace_eq_re_trace,
    ← trDistance_eq_posPart_trace]

theorem effect_inner_le_trDistance {d : Type*} [Fintype d] [DecidableEq d]
    (ρ σ : MState d) {P : HermitianMat d ℂ} (hP0 : 0 ≤ P) (hP1 : P ≤ 1) :
    ⟪P, ρ.M - σ.M⟫ ≤ TrDistance ρ σ := by
  let A : HermitianMat d ℂ := ρ.M - σ.M
  have hdecomp : A = A⁺ - (A⁺ - A) := by abel
  have h1 : ⟪P, A⟫ = ⟪P, A⁺⟫ - ⟪P, A⁺ - A⟫ := by
    conv_lhs => rw [hdecomp]
    exact HermitianMat.inner_sub_left P A⁺ (A⁺ - A)
  have hneg_nn : 0 ≤ A⁺ - A := sub_nonneg.mpr A.posPart_le
  have h2 : 0 ≤ ⟪P, A⁺ - A⟫ := HermitianMat.inner_ge_zero hP0 hneg_nn
  have h3 : ⟪P, A⁺⟫ ≤ A⁺.trace := by
    calc ⟪P, A⁺⟫
      _ ≤ ⟪1, A⁺⟫ := HermitianMat.inner_mono' A.posPart_nonneg hP1
      _ = A⁺.trace := HermitianMat.one_inner A⁺
  rw [trDistance_eq_posPart_trace]
  change ⟪P, A⟫ ≤ A⁺.trace
  linarith

def IsWatrousDualFeasible (Φ Ψ : CPTPMap dIn dOut)
    (Z : Matrix (dOut × dIn) (dOut × dIn) ℂ) (lam : ℝ) : Prop :=
  Z.PosSemidef ∧
  (Z - (Φ.choi - Ψ.choi)).PosSemidef ∧
  ((lam : ℂ) • (1 : Matrix dIn dIn ℂ) - Z.traceLeft).PosSemidef

theorem watrous_dual_sdp_bound (Φ Ψ : CPTPMap dIn dOut)
    (Z : Matrix (dOut × dIn) (dOut × dIn) ℂ) (lam : ℝ)
    (hDual : IsWatrousDualFeasible Φ Ψ Z lam)
    (ρ : MState (dIn × dRef)) :
    TrDistance ((Φ.prod (CPTPMap.id (dIn := dRef))) ρ)
      ((Ψ.prod (CPTPMap.id (dIn := dRef))) ρ) ≤ lam := by
  rcases hDual with ⟨hZ_psd, hDiff_psd, hTr_psd⟩
  let Ξ : MatrixMap dIn dOut ℂ := MatrixMap.of_choi_matrix Z
  let Δ : MatrixMap dIn dOut ℂ := MatrixMap.of_choi_matrix (Z - (Φ.choi - Ψ.choi))
  have hΞ_cp : Ξ.IsCompletelyPositive := by
    rw [MatrixMap.isCompletelyPositive_iff_choi_posSemidef, MatrixMap.map_choi_inv]
    exact hZ_psd
  have hΔ_cp : Δ.IsCompletelyPositive := by
    rw [MatrixMap.isCompletelyPositive_iff_choi_posSemidef, MatrixMap.map_choi_inv]
    exact hDiff_psd
  have hΞ_kron_cp : (Ξ ⊗ₖₘ MatrixMap.id dRef ℂ).IsCompletelyPositive :=
    MatrixMap.kron_isCompletelyPositive hΞ_cp (CPTPMap.id (dIn := dRef)).cp
  have hΔ_kron_cp : (Δ ⊗ₖₘ MatrixMap.id dRef ℂ).IsCompletelyPositive :=
    MatrixMap.kron_isCompletelyPositive hΔ_cp (CPTPMap.id (dIn := dRef)).cp
  have hΞ_psd : ((Ξ ⊗ₖₘ MatrixMap.id dRef ℂ) ρ.m).PosSemidef :=
    MatrixMap.pos_of_isCompletelyPositive hΞ_kron_cp ρ.psd
  have hΔ_psd : ((Δ ⊗ₖₘ MatrixMap.id dRef ℂ) ρ.m).PosSemidef :=
    MatrixMap.pos_of_isCompletelyPositive hΔ_kron_cp ρ.psd
  have hΔ_eq : Δ = Ξ - (Φ.map - Ψ.map) := by
    dsimp only [Δ, Ξ]
    rw [of_choi_matrix_sub, of_choi_matrix_sub, MatrixMap.choi_map_inv, MatrixMap.choi_map_inv]
  let A : HermitianMat (dOut × dRef) ℂ :=
    ((Φ.prod (CPTPMap.id (dIn := dRef))) ρ).M - ((Ψ.prod (CPTPMap.id (dIn := dRef))) ρ).M
  let XΞ : HermitianMat (dOut × dRef) ℂ :=
    ⟨(Ξ ⊗ₖₘ MatrixMap.id dRef ℂ) ρ.m, hΞ_psd.isHermitian⟩
  have hA_le_XΞ : A ≤ XΞ := by
    have hsub : XΞ.mat - A.mat = (Δ ⊗ₖₘ MatrixMap.id dRef ℂ) ρ.m := by
      rw [hΔ_eq, kron_sub_left, kron_sub_left]
      rfl
    rw [← sub_nonneg, HermitianMat.zero_le_iff]
    change (XΞ.mat - A.mat).PosSemidef
    rw [hsub]
    exact hΔ_psd
  have hXΞ_nn : 0 ≤ XΞ := HermitianMat.zero_le_iff.mpr hΞ_psd
  let P : HermitianMat (dOut × dRef) ℂ := HermitianMat.projLE 0 A
  have hdist_le_tr :
      TrDistance ((Φ.prod (CPTPMap.id (dIn := dRef))) ρ)
        ((Ψ.prod (CPTPMap.id (dIn := dRef))) ρ) ≤ XΞ.trace := by
    calc TrDistance ((Φ.prod (CPTPMap.id (dIn := dRef))) ρ)
          ((Ψ.prod (CPTPMap.id (dIn := dRef))) ρ)
      _ = ⟪P, A⟫ := (inner_projLE_eq_trDistance _ _).symm
      _ ≤ ⟪P, XΞ⟫ := HermitianMat.inner_mono (HermitianMat.projLE_nonneg 0 A) hA_le_XΞ
      _ ≤ ⟪1, XΞ⟫ := HermitianMat.inner_mono' hXΞ_nn (HermitianMat.projLE_le_one 0 A)
      _ = XΞ.trace := HermitianMat.one_inner XΞ
  have hTrT_psd : ((lam : ℂ) • (1 : Matrix dIn dIn ℂ) - Z.traceLeftᵀ).PosSemidef := by
    have hT := posSemidef_transpose hTr_psd
    have heq : ((lam : ℂ) • (1 : Matrix dIn dIn ℂ) - Z.traceLeft)ᵀ =
        (lam : ℂ) • (1 : Matrix dIn dIn ℂ) - Z.traceLeftᵀ := by
      ext i j
      simp [Matrix.transpose_apply, Matrix.one_apply, eq_comm]
    rw [heq] at hT
    exact hT
  let Mslack : HermitianMat dIn ℂ :=
    ⟨(lam : ℂ) • (1 : Matrix dIn dIn ℂ) - Z.traceLeftᵀ, hTrT_psd.isHermitian⟩
  have hslack_nn : 0 ≤ ⟪Mslack, ρ.traceRight.M⟫ :=
    HermitianMat.inner_ge_zero (HermitianMat.zero_le_iff.mpr hTrT_psd) ρ.traceRight.nonneg
  have hinner_eq : ⟪Mslack, ρ.traceRight.M⟫ = lam - XΞ.trace := by
    rw [HermitianMat.inner_eq_re_trace]
    have hmul :
        Mslack.mat * ρ.traceRight.m =
          (lam : ℂ) • ρ.traceRight.m - Z.traceLeftᵀ * ρ.traceRight.m := by
      change ((lam : ℂ) • (1 : Matrix dIn dIn ℂ) - Z.traceLeftᵀ) * ρ.traceRight.m = _
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
    rw [hmul, Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have htr1 : ρ.traceRight.m.trace.re = 1 := ρ.traceRight.tr
    have htr2 : (Z.traceLeftᵀ * ρ.traceRight.m).trace.re = XΞ.trace := by
      change (Z.traceLeftᵀ * ρ.m.traceRight).trace.re =
        (((Ξ ⊗ₖₘ MatrixMap.id dRef ℂ) ρ.m).trace).re
      rw [← trace_of_choi_kron_id]
    rw [htr1, mul_one, htr2]
  linarith

def diamondDistance (Φ Ψ : CPTPMap dIn dOut) : ℝ :=
  sSup { r : ℝ | ∃ (k : ℕ) (ρ : MState (dIn × Fin k)),
    r = TrDistance ((Φ.prod (CPTPMap.id (dIn := Fin k))) ρ)
      ((Ψ.prod (CPTPMap.id (dIn := Fin k))) ρ) }

private theorem diamondDistance_bddAbove (Φ Ψ : CPTPMap dIn dOut) :
    BddAbove { r : ℝ | ∃ (k : ℕ) (ρ : MState (dIn × Fin k)),
      r = TrDistance ((Φ.prod (CPTPMap.id (dIn := Fin k))) ρ)
        ((Ψ.prod (CPTPMap.id (dIn := Fin k))) ρ) } := by
  refine ⟨1, ?_⟩
  rintro r ⟨k, ρ, rfl⟩
  exact traceDistance_le_one _ _

private theorem diamondDistance_nonempty [Nonempty dIn] (Φ Ψ : CPTPMap dIn dOut) :
    { r : ℝ | ∃ (k : ℕ) (ρ : MState (dIn × Fin k)),
      r = TrDistance ((Φ.prod (CPTPMap.id (dIn := Fin k))) ρ)
        ((Ψ.prod (CPTPMap.id (dIn := Fin k))) ρ) }.Nonempty := by
  exact ⟨_, 1, MState.uniform, rfl⟩

theorem trDistance_le_diamondDistance (Φ Ψ : CPTPMap dIn dOut)
    (k : ℕ) (ρ : MState (dIn × Fin k)) :
    TrDistance ((Φ.prod (CPTPMap.id (dIn := Fin k))) ρ)
      ((Ψ.prod (CPTPMap.id (dIn := Fin k))) ρ) ≤ diamondDistance Φ Ψ :=
  le_csSup (diamondDistance_bddAbove Φ Ψ) ⟨k, ρ, rfl⟩

theorem effect_inner_le_diamondDistance (Φ Ψ : CPTPMap dIn dOut)
    (k : ℕ) (ρ : MState (dIn × Fin k)) {P : HermitianMat (dOut × Fin k) ℂ}
    (hP0 : 0 ≤ P) (hP1 : P ≤ 1) :
    ⟪P, ((Φ.prod (CPTPMap.id (dIn := Fin k))) ρ).M -
      ((Ψ.prod (CPTPMap.id (dIn := Fin k))) ρ).M⟫ ≤ diamondDistance Φ Ψ :=
  (effect_inner_le_trDistance _ _ hP0 hP1).trans (trDistance_le_diamondDistance Φ Ψ k ρ)

theorem diamondDistance_nonneg [Nonempty dIn] (Φ Ψ : CPTPMap dIn dOut) :
    0 ≤ diamondDistance Φ Ψ :=
  (traceDistance_nonneg _ _).trans (trDistance_le_diamondDistance Φ Ψ 1 MState.uniform)

theorem diamondDistance_le_one [Nonempty dIn] (Φ Ψ : CPTPMap dIn dOut) :
    diamondDistance Φ Ψ ≤ 1 := by
  refine csSup_le (diamondDistance_nonempty Φ Ψ) ?_
  rintro r ⟨k, ρ, rfl⟩
  exact traceDistance_le_one _ _

theorem diamondDistance_self [Nonempty dIn] (Φ : CPTPMap dIn dOut) :
    diamondDistance Φ Φ = 0 := by
  apply le_antisymm
  · refine csSup_le (diamondDistance_nonempty Φ Φ) ?_
    rintro r ⟨k, ρ, rfl⟩
    rw [traceDistance_self]
  · exact diamondDistance_nonneg Φ Φ

theorem diamondDistance_symm (Φ Ψ : CPTPMap dIn dOut) :
    diamondDistance Φ Ψ = diamondDistance Ψ Φ := by
  have hset :
      { r : ℝ | ∃ (k : ℕ) (ρ : MState (dIn × Fin k)),
        r = TrDistance ((Φ.prod (CPTPMap.id (dIn := Fin k))) ρ)
          ((Ψ.prod (CPTPMap.id (dIn := Fin k))) ρ) } =
      { r : ℝ | ∃ (k : ℕ) (ρ : MState (dIn × Fin k)),
        r = TrDistance ((Ψ.prod (CPTPMap.id (dIn := Fin k))) ρ)
          ((Φ.prod (CPTPMap.id (dIn := Fin k))) ρ) } := by
    ext r
    constructor <;> rintro ⟨k, ρ, rfl⟩ <;> exact ⟨k, ρ, traceDistance_symm _ _⟩
  rw [diamondDistance, diamondDistance, hset]

theorem diamondDistance_le_of_watrous_dual [Nonempty dIn] (Φ Ψ : CPTPMap dIn dOut)
    (Z : Matrix (dOut × dIn) (dOut × dIn) ℂ) (lam : ℝ)
    (hDual : IsWatrousDualFeasible Φ Ψ Z lam) :
    diamondDistance Φ Ψ ≤ lam := by
  refine csSup_le (diamondDistance_nonempty Φ Ψ) ?_
  rintro r ⟨k, ρ, rfl⟩
  exact watrous_dual_sdp_bound Φ Ψ Z lam hDual ρ

structure RatLDLCert (n : Type*) [Fintype n] where
  L : Matrix n n ℚ
  D : n → ℚ
  hD : ∀ i, 0 ≤ D i

def RatLDLCert.matrix {n : Type*} [Fintype n] [DecidableEq n] (c : RatLDLCert n) :
    Matrix n n ℚ :=
  c.L * Matrix.diagonal c.D * c.Lᵀ

theorem RatLDLCert.posSemidef_cast {n : Type*} [Fintype n] [DecidableEq n] (c : RatLDLCert n) :
    (c.matrix.map (Rat.cast : ℚ → ℂ)).PosSemidef := by
  have hcast : c.matrix.map (Rat.cast : ℚ → ℂ) =
      c.L.map (Rat.cast : ℚ → ℂ) *
        Matrix.diagonal (fun i => (c.D i : ℂ)) *
        (c.L.map (Rat.cast : ℚ → ℂ))ᴴ := by
    ext i j
    simp only [RatLDLCert.matrix, Matrix.map_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply, Matrix.conjTranspose_apply, Rat.cast_sum, Rat.cast_mul,
      Complex.star_def, map_ratCast]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hlk : l = k <;> simp [hlk]
  rw [hcast]
  have hd : (Matrix.diagonal (fun i => (c.D i : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    have hnn : (0 : ℝ) ≤ (c.D i : ℝ) := Rat.cast_nonneg.mpr (c.hD i)
    simpa [Complex.ofReal_ratCast] using Complex.zero_le_real.mpr hnn
  exact hd.mul_mul_conjTranspose_same (c.L.map (Rat.cast : ℚ → ℂ))

structure RatDualSDPWitness (dIn dOut : Type*) [Fintype dIn] [DecidableEq dIn]
    [Fintype dOut] [DecidableEq dOut] where
  lam : ℚ
  Z_cert : RatLDLCert (dOut × dIn)
  diff_cert : RatLDLCert (dOut × dIn)
  tr_cert : RatLDLCert dIn

def RatDualSDPWitness.Verifies (w : RatDualSDPWitness dIn dOut)
    (ΔJ : Matrix (dOut × dIn) (dOut × dIn) ℚ) : Prop :=
  w.Z_cert.matrix - ΔJ = w.diff_cert.matrix ∧
  w.lam • (1 : Matrix dIn dIn ℚ) - w.Z_cert.matrix.traceLeft = w.tr_cert.matrix

theorem RatDualSDPWitness.sound [Nonempty dIn] (Φ Ψ : CPTPMap dIn dOut)
    (ΔJ : Matrix (dOut × dIn) (dOut × dIn) ℚ)
    (hChoi : Φ.choi - Ψ.choi = ΔJ.map (Rat.cast : ℚ → ℂ))
    (w : RatDualSDPWitness dIn dOut) (hVer : w.Verifies ΔJ) :
    diamondDistance Φ Ψ ≤ (w.lam : ℝ) := by
  have hZ : (w.Z_cert.matrix.map (Rat.cast : ℚ → ℂ)).PosSemidef := w.Z_cert.posSemidef_cast
  have hDiff : (w.Z_cert.matrix.map (Rat.cast : ℚ → ℂ) - (Φ.choi - Ψ.choi)).PosSemidef := by
    have heq : w.Z_cert.matrix.map (Rat.cast : ℚ → ℂ) - (Φ.choi - Ψ.choi) =
        w.diff_cert.matrix.map (Rat.cast : ℚ → ℂ) := by
      rw [hChoi, ← hVer.1]
      ext p q
      simp [Matrix.map_apply, Matrix.sub_apply]
    rw [heq]
    exact w.diff_cert.posSemidef_cast
  have hTr : (((w.lam : ℝ) : ℂ) • (1 : Matrix dIn dIn ℂ) -
      (w.Z_cert.matrix.map (Rat.cast : ℚ → ℂ)).traceLeft).PosSemidef := by
    have heq : (((w.lam : ℝ) : ℂ) • (1 : Matrix dIn dIn ℂ) -
        (w.Z_cert.matrix.map (Rat.cast : ℚ → ℂ)).traceLeft) =
        w.tr_cert.matrix.map (Rat.cast : ℚ → ℂ) := by
      rw [← hVer.2]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
        Matrix.traceLeft_apply, Matrix.map_apply, Rat.cast_sub, Rat.cast_mul, Rat.cast_sum,
        Complex.ofReal_ratCast]
      by_cases hij : i = j <;> simp [hij]
    rw [heq]
    exact w.tr_cert.posSemidef_cast
  exact diamondDistance_le_of_watrous_dual Φ Ψ (w.Z_cert.matrix.map (Rat.cast : ℚ → ℂ))
    (w.lam : ℝ) ⟨hZ, hDiff, hTr⟩

end GenericDiamond

section QubitDephasing

def qubitDephasing (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : CPTPMap (Fin 2) (Fin 2) :=
  CPTPMap.of_kraus_CPTPMap
    (fun b : Fin 2 =>
      if b = 0 then ((Real.sqrt (1 - p) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
      else ((Real.sqrt p : ℝ) : ℂ) • Qubit.Z.val)
    (by
      have h1 : ((Real.sqrt (1 - p) : ℝ) : ℂ) * ((Real.sqrt (1 - p) : ℝ) : ℂ) = ((1 - p : ℝ) : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (by linarith)
      have h2 : ((Real.sqrt p : ℝ) : ℂ) * ((Real.sqrt p : ℝ) : ℂ) = (p : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt hp0
      have hZ2 : Qubit.Z.valᴴ * Qubit.Z.val = 1 := Unitary.coe_star_mul_self Qubit.Z
      ext i j
      simp only [Fin.sum_univ_two, Fin.isValue, ite_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
        ite_false, Matrix.add_apply, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.conjTranspose_one, Matrix.one_mul, hZ2, Complex.star_def, Complex.conj_ofReal,
        Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      rw [← mul_assoc, h1, ← mul_assoc, h2]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij])

theorem choi_sub_qubitDephasing (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (CPTPMap.id (dIn := Fin 2)).choi - (qubitDephasing p hp0 hp1).choi =
      (2 * p : ℂ) • Matrix.of fun (r c : Fin 2 × Fin 2) =>
        if r.1 = r.2 ∧ c.1 = c.2 then
          (if r.1 = c.1 then (0 : ℂ) else (1 : ℂ))
        else 0 := by
  have h1 : ((Real.sqrt (1 - p) : ℝ) : ℂ) * ((Real.sqrt (1 - p) : ℝ) : ℂ) = ((1 - p : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by linarith)
  have h2 : ((Real.sqrt p : ℝ) : ℂ) * ((Real.sqrt p : ℝ) : ℂ) = (p : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hp0
  have hZmul : ∀ (i x j y : Fin 2),
      (Qubit.Z.val * Matrix.single x y (1 : ℂ) * Qubit.Z.valᴴ) i j =
        Qubit.Z.val i x * Qubit.Z.val j y := fun i x j y => by
    fin_cases i <;> fin_cases x <;> fin_cases j <;> fin_cases y <;>
      simp [Qubit.Z, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply,
        Matrix.single_apply, Fin.sum_univ_two]
  ext ⟨i, x⟩ ⟨j, y⟩
  have hterm :
      (qubitDephasing p hp0 hp1).choi (i, x) (j, y) =
        ((1 - p : ℝ) : ℂ) * Matrix.single x y (1 : ℂ) i j +
          (p : ℂ) * (Qubit.Z.val i x * Qubit.Z.val j y) := by
    simp only [CPTPMap.choi, qubitDephasing, CPTPMap.of_kraus_CPTPMap, MatrixMap.choi_matrix,
      MatrixMap.of_kraus_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, ite_true,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false, Matrix.add_apply, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.one_mul,
      Matrix.mul_one, Complex.star_def, Complex.conj_ofReal, Matrix.smul_apply, smul_eq_mul]
    rw [← mul_assoc, h1, ← mul_assoc, h2, hZmul]
  rw [Matrix.sub_apply, hterm]
  fin_cases i <;> fin_cases x <;> fin_cases j <;> fin_cases y <;>
    simp [CPTPMap.choi, CPTPMap.id_map, MatrixMap.choi_matrix, MatrixMap.id_apply,
      Qubit.Z, Matrix.single_apply] <;> ring

def bellPhiPlusVec : (Fin 2 × Fin 2) → ℂ :=
  fun r => if r.1 = r.2 then 1 else 0

def bellPhiMinusVec : (Fin 2 × Fin 2) → ℂ :=
  fun r => if r = (0, 0) then 1 else if r = (1, 1) then -1 else 0

def dephasingDualZ (p : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (p : ℂ) • Matrix.vecMulVec bellPhiPlusVec (star bellPhiPlusVec)

theorem dephasingDualZ_feasible (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsWatrousDualFeasible (CPTPMap.id (dIn := Fin 2)) (qubitDephasing p hp0 hp1)
      (dephasingDualZ p) p := by
  refine ⟨?_, ?_, ?_⟩
  · unfold dephasingDualZ
    have hvec : (Matrix.vecMulVec bellPhiPlusVec (star bellPhiPlusVec)).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, ?_⟩
      · ext r c
        simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, bellPhiPlusVec]
        split_ifs <;> simp
      · intro x
        have heq : star x ⬝ᵥ (Matrix.vecMulVec bellPhiPlusVec (star bellPhiPlusVec)).mulVec x =
            star (∑ r, star (bellPhiPlusVec r) * x r) * (∑ c, star (bellPhiPlusVec c) * x c) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
            star_sum, star_mul', star_star]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by ring
        rw [heq]
        exact star_mul_self_nonneg _
    simpa [Complex.real_smul] using hvec.smul hp0
  · have hdiff : dephasingDualZ p - ((CPTPMap.id (dIn := Fin 2)).choi - (qubitDephasing p hp0 hp1).choi) =
        (p : ℂ) • Matrix.vecMulVec bellPhiMinusVec (star bellPhiMinusVec) := by
      rw [choi_sub_qubitDephasing]
      ext ⟨i, x⟩ ⟨j, y⟩
      fin_cases i <;> fin_cases x <;> fin_cases j <;> fin_cases y <;>
        simp [dephasingDualZ, bellPhiPlusVec, bellPhiMinusVec, Matrix.vecMulVec_apply,
          Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] <;> ring
    rw [hdiff]
    have hvec : (Matrix.vecMulVec bellPhiMinusVec (star bellPhiMinusVec)).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, ?_⟩
      · ext ⟨i, x⟩ ⟨j, y⟩
        fin_cases i <;> fin_cases x <;> fin_cases j <;> fin_cases y <;>
          simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, bellPhiMinusVec]
      · intro x
        have heq : star x ⬝ᵥ (Matrix.vecMulVec bellPhiMinusVec (star bellPhiMinusVec)).mulVec x =
            star (∑ r, star (bellPhiMinusVec r) * x r) * (∑ c, star (bellPhiMinusVec c) * x c) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
            star_sum, star_mul', star_star]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by ring
        rw [heq]
        exact star_mul_self_nonneg _
    simpa [Complex.real_smul] using hvec.smul hp0
  · have htr : (p : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (dephasingDualZ p).traceLeft = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [dephasingDualZ, bellPhiPlusVec, Matrix.traceLeft_apply, Matrix.vecMulVec_apply]
    rw [htr]
    exact Matrix.PosSemidef.zero

def plusStateMat : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ :=
  Matrix.of fun _ _ => (1 / 2 : ℂ)

def plusState : MState (Fin 2 × Fin 1) where
  M :=
    ⟨plusStateMat, by
      ext ⟨i, u⟩ ⟨j, v⟩
      simp [plusStateMat, Matrix.conjTranspose_apply]⟩
  nonneg := by
    apply HermitianMat.zero_le_iff.mpr
    change plusStateMat.PosSemidef
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext ⟨i, u⟩ ⟨j, v⟩; simp [plusStateMat, Matrix.conjTranspose_apply], fun x => ?_⟩
    have heq : star x ⬝ᵥ plusStateMat.mulVec x =
        ((1 / 2 : ℝ) : ℂ) * (star (∑ r, x r) * (∑ c, x c)) := by
      simp only [dotProduct, Matrix.mulVec, plusStateMat, Matrix.of_apply, Pi.star_apply, star_sum]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by push_cast; ring
    rw [heq]
    exact mul_nonneg (Complex.zero_le_real.mpr (by norm_num)) (star_mul_self_nonneg _)
  tr := by
    change plusStateMat.trace.re = 1
    simp [plusStateMat, Matrix.trace, Matrix.diag]

theorem diamondDistance_id_qubitDephasing (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    diamondDistance (CPTPMap.id (dIn := Fin 2)) (qubitDephasing p hp0 hp1) = p := by
  apply le_antisymm
  · exact diamondDistance_le_of_watrous_dual _ _ (dephasingDualZ p) p
      (dephasingDualZ_feasible p hp0 hp1)
  · have hP0 : (0 : HermitianMat (Fin 2 × Fin 1) ℂ) ≤ plusState.M := plusState.nonneg
    have hP1 : plusState.M ≤ 1 := by
      rw [← sub_nonneg, HermitianMat.zero_le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by
        change ((1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ) - plusState.m).IsHermitian
        ext ⟨i, u⟩ ⟨j, v⟩
        fin_cases i <;> fin_cases u <;> fin_cases j <;> fin_cases v <;>
          simp [plusState, plusStateMat, MState.m, Matrix.conjTranspose_apply], fun x => ?_⟩
      change 0 ≤ star x ⬝ᵥ ((1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ) - plusState.m).mulVec x
      have heq :
          star x ⬝ᵥ ((1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ) - plusState.m).mulVec x =
            ((1 / 2 : ℝ) : ℂ) * (star (x (0, 0) - x (1, 0)) * (x (0, 0) - x (1, 0))) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.one_apply, plusState,
          plusStateMat, MState.m, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
          Fin.sum_univ_one, Fin.isValue, star_sub]
        norm_num
        ring
      rw [heq]
      exact mul_nonneg (Complex.zero_le_real.mpr (by norm_num)) (star_mul_self_nonneg _)
    have hlow := effect_inner_le_diamondDistance (CPTPMap.id (dIn := Fin 2))
      (qubitDephasing p hp0 hp1) 1 plusState hP0 hP1
    have h1 : ((Real.sqrt (1 - p) : ℝ) : ℂ) * ((Real.sqrt (1 - p) : ℝ) : ℂ) = ((1 - p : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (by linarith)
    have h2 : ((Real.sqrt p : ℝ) : ℂ) * ((Real.sqrt p : ℝ) : ℂ) = (p : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hp0
    have hdiff_entry : ∀ (i j : Fin 2),
        ((((CPTPMap.id (dIn := Fin 2)).prod (CPTPMap.id (dIn := Fin 1))) plusState).m -
          (((qubitDephasing p hp0 hp1).prod (CPTPMap.id (dIn := Fin 1))) plusState).m) (i, 0) (j, 0) =
          if i = j then (0 : ℂ) else (p : ℂ) := by
      have hZmul : ∀ (i a₁ j a₂ : Fin 2),
          (Qubit.Z.val * Matrix.single a₁ a₂ (1 : ℂ) * Qubit.Z.valᴴ) i j =
            Qubit.Z.val i a₁ * Qubit.Z.val j a₂ := fun i a₁ j a₂ => by
        fin_cases i <;> fin_cases a₁ <;> fin_cases j <;> fin_cases a₂ <;>
          simp [Qubit.Z, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply,
            Matrix.single_apply, Fin.sum_univ_two]
      intro i j
      have hdep :
          (((qubitDephasing p hp0 hp1).prod (CPTPMap.id (dIn := Fin 1))) plusState).m (i, 0) (j, 0) =
            ∑ a₁ : Fin 2, ∑ a₂ : Fin 2,
              (((1 - p : ℝ) : ℂ) * Matrix.single a₁ a₂ (1 : ℂ) i j +
                (p : ℂ) * (Qubit.Z.val i a₁ * Qubit.Z.val j a₂)) * (1 / 2 : ℂ) := by
        simp only [CPTPMap.mat_coe_eq_apply_mat, CPTPMap.prod, CPTPMap.id_map, qubitDephasing,
          CPTPMap.of_kraus_CPTPMap, MatrixMap.kron_def, MatrixMap.id_apply,
          MatrixMap.of_kraus_apply, plusState, plusStateMat, MState.m, Fin.sum_univ_one,
          Fin.isValue]
        refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
        have h00 : Matrix.single (0 : Fin 1) (0 : Fin 1) (1 : ℂ) 0 0 = 1 := by simp
        rw [h00, mul_one]
        congr 1
        simp only [Fin.sum_univ_two, Fin.isValue, ite_true, Fin.one_eq_zero_iff,
          OfNat.ofNat_ne_one, ite_false, Matrix.add_apply, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
          Complex.star_def, Complex.conj_ofReal, Matrix.smul_apply, smul_eq_mul]
        rw [← mul_assoc, h1, ← mul_assoc, h2, hZmul]
      have hid :
          (((CPTPMap.id (dIn := Fin 2)).prod (CPTPMap.id (dIn := Fin 1))) plusState).m (i, 0) (j, 0) =
            (1 / 2 : ℂ) := by
        simp only [CPTPMap.mat_coe_eq_apply_mat, CPTPMap.prod, CPTPMap.id_map, MatrixMap.kron_id_id,
          MatrixMap.id_apply]
        rfl
      rw [Matrix.sub_apply, hid, hdep]
      fin_cases i <;> fin_cases j <;>
        simp [Qubit.Z, Matrix.single_apply, Fin.sum_univ_two] <;> ring
    have hinner :
        ⟪plusState.M,
          (((CPTPMap.id (dIn := Fin 2)).prod (CPTPMap.id (dIn := Fin 1))) plusState).M -
            (((qubitDephasing p hp0 hp1).prod (CPTPMap.id (dIn := Fin 1))) plusState).M⟫ = p := by
      rw [HermitianMat.inner_eq_re_trace]
      have htr :
          (plusState.m * ((((CPTPMap.id (dIn := Fin 2)).prod (CPTPMap.id (dIn := Fin 1))) plusState).m -
            (((qubitDephasing p hp0 hp1).prod (CPTPMap.id (dIn := Fin 1))) plusState).m)).trace =
            (p : ℂ) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
          Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, hdiff_entry]
        simp only [plusState, plusStateMat, MState.m, ite_true,
          Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false]
        norm_num
        ring
      change (plusState.m * ((((CPTPMap.id (dIn := Fin 2)).prod (CPTPMap.id (dIn := Fin 1))) plusState).m -
        (((qubitDephasing p hp0 hp1).prod (CPTPMap.id (dIn := Fin 1))) plusState).m)).trace.re = p
      rw [htr, Complex.ofReal_re]
    linarith

def dephasingHalfDeltaJ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ :=
  Matrix.of fun r c =>
    if r.1 = r.2 ∧ c.1 = c.2 then (if r.1 = c.1 then 0 else 1) else 0

def ratWitness_qubitDephasing_half : RatDualSDPWitness (Fin 2) (Fin 2) where
  lam := 1 / 2
  Z_cert :=
    { L := Matrix.of fun r c => if r.1 = r.2 ∧ c = (0, 0) then 1 else 0
      D := fun c => if c = (0, 0) then 1 / 2 else 0
      hD := fun c => by split_ifs <;> norm_num }
  diff_cert :=
    { L := Matrix.of fun r c =>
        if c = (0, 0) then (if r = (0, 0) then 1 else if r = (1, 1) then -1 else 0) else 0
      D := fun c => if c = (0, 0) then 1 / 2 else 0
      hD := fun c => by split_ifs <;> norm_num }
  tr_cert :=
    { L := 0
      D := fun _ => 0
      hD := fun _ => le_rfl }

theorem ratWitness_qubitDephasing_half_verifies :
    ratWitness_qubitDephasing_half.Verifies dephasingHalfDeltaJ := by
  constructor
  · ext ⟨i, x⟩ ⟨j, y⟩
    fin_cases i <;> fin_cases x <;> fin_cases j <;> fin_cases y <;>
      simp [ratWitness_qubitDephasing_half, RatLDLCert.matrix, dephasingHalfDeltaJ,
        Matrix.mul_apply, Matrix.diagonal_apply] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ratWitness_qubitDephasing_half, RatLDLCert.matrix, Matrix.traceLeft_apply,
        Matrix.mul_apply, Matrix.diagonal_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem ratWitness_qubitDephasing_half_sound :
    diamondDistance (CPTPMap.id (dIn := Fin 2))
      (qubitDephasing (1 / 2) (by norm_num) (by norm_num)) ≤ (1 / 2 : ℝ) := by
  have hchoi :
      (CPTPMap.id (dIn := Fin 2)).choi -
        (qubitDephasing (1 / 2) (by norm_num) (by norm_num)).choi =
      dephasingHalfDeltaJ.map (Rat.cast : ℚ → ℂ) := by
    rw [choi_sub_qubitDephasing]
    ext ⟨i, x⟩ ⟨j, y⟩
    fin_cases i <;> fin_cases x <;> fin_cases j <;> fin_cases y <;>
      simp [dephasingHalfDeltaJ]
  have h := RatDualSDPWitness.sound (CPTPMap.id (dIn := Fin 2))
    (qubitDephasing (1 / 2) (by norm_num) (by norm_num))
    dephasingHalfDeltaJ hchoi ratWitness_qubitDephasing_half
    ratWitness_qubitDephasing_half_verifies
  simpa [ratWitness_qubitDephasing_half] using h

theorem negControl_infeasible_dual_sdp_rejected
    (Z : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) {lam : ℝ} (hlam : lam < 1 / 2) :
    ¬ IsWatrousDualFeasible (CPTPMap.id (dIn := Fin 2))
        (qubitDephasing (1 / 2) (by norm_num) (by norm_num)) Z lam := by
  intro hDual
  have hle := diamondDistance_le_of_watrous_dual _ _ Z lam hDual
  rw [diamondDistance_id_qubitDephasing] at hle
  linarith

theorem dephasingDualZ_feasible_of_le (p z : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpz : p ≤ z) :
    IsWatrousDualFeasible (CPTPMap.id (dIn := Fin 2)) (qubitDephasing p hp0 hp1)
      (dephasingDualZ z) z := by
  have hz0 : 0 ≤ z := le_trans hp0 hpz
  have hzp : 0 ≤ z - p := sub_nonneg.mpr hpz
  refine ⟨?_, ?_, ?_⟩
  · simpa [dephasingDualZ, Complex.real_smul] using
      (Matrix.posSemidef_vecMulVec_self_star bellPhiPlusVec).smul hz0
  · have hsplit :
        dephasingDualZ z -
          ((CPTPMap.id (dIn := Fin 2)).choi - (qubitDephasing p hp0 hp1).choi) =
        ((z - p : ℝ) : ℂ) •
          Matrix.vecMulVec bellPhiPlusVec (star bellPhiPlusVec) +
        ((p : ℝ) : ℂ) •
          Matrix.vecMulVec
            (fun r : Fin 2 × Fin 2 =>
              if r = (0, 0) then (1 : ℂ) else if r = (1, 1) then (-1 : ℂ) else 0)
            (star (fun r : Fin 2 × Fin 2 =>
              if r = (0, 0) then (1 : ℂ) else if r = (1, 1) then (-1 : ℂ) else 0)) := by
      rw [choi_sub_qubitDephasing]
      ext ⟨i, x⟩ ⟨j, y⟩
      fin_cases i <;> fin_cases x <;> fin_cases j <;> fin_cases y <;>
        simp [dephasingDualZ, bellPhiPlusVec, Matrix.vecMulVec_apply] <;> ring
    rw [hsplit]
    have h1 : (((z - p : ℝ) : ℂ) •
        Matrix.vecMulVec bellPhiPlusVec (star bellPhiPlusVec)).PosSemidef := by
      change (z - p : ℝ) • Matrix.vecMulVec bellPhiPlusVec (star bellPhiPlusVec) |>.PosSemidef
      exact (Matrix.posSemidef_vecMulVec_self_star bellPhiPlusVec).smul hzp
    have h2 : (((p : ℝ) : ℂ) •
        Matrix.vecMulVec
          (fun r : Fin 2 × Fin 2 =>
            if r = (0, 0) then (1 : ℂ) else if r = (1, 1) then (-1 : ℂ) else 0)
          (star (fun r : Fin 2 × Fin 2 =>
            if r = (0, 0) then (1 : ℂ) else if r = (1, 1) then (-1 : ℂ) else 0))).PosSemidef := by
      change (p : ℝ) • Matrix.vecMulVec
          (fun r : Fin 2 × Fin 2 =>
            if r = (0, 0) then (1 : ℂ) else if r = (1, 1) then (-1 : ℂ) else 0)
          (star (fun r : Fin 2 × Fin 2 =>
            if r = (0, 0) then (1 : ℂ) else if r = (1, 1) then (-1 : ℂ) else 0)) |>.PosSemidef
      exact (Matrix.posSemidef_vecMulVec_self_star _).smul hp0
    exact h1.add h2
  · have htr : (z : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (dephasingDualZ z).traceLeft = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [dephasingDualZ, bellPhiPlusVec, Matrix.traceLeft_apply, Matrix.vecMulVec_apply]
    rw [htr]
    exact Matrix.PosSemidef.zero

def c5OsirisDeltaJ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ :=
  Matrix.of fun r c =>
    if r.1 = r.2 ∧ c.1 = c.2 then (if r.1 = c.1 then 0 else 403 / 2500) else 0

def ratWitness_c5_osiris_nominal : RatDualSDPWitness (Fin 2) (Fin 2) where
  lam := 1052 / 10000
  Z_cert :=
    { L := Matrix.of fun r c => if r.1 = r.2 ∧ c = (0, 0) then 1 else 0
      D := fun c => if c = (0, 0) then 1052 / 10000 else 0
      hD := fun c => by split_ifs <;> norm_num }
  diff_cert :=
    { L := Matrix.of fun r c =>
        if c = (0, 0) then (if r.1 = r.2 then 1 else 0)
        else if c = (1, 1) then (if r = (0, 0) then 1 else if r = (1, 1) then -1 else 0)
        else 0
      D := fun c =>
        if c = (0, 0) then 123 / 5000 else if c = (1, 1) then 806 / 10000 else 0
      hD := fun c => by split_ifs <;> norm_num }
  tr_cert :=
    { L := 0
      D := fun _ => 0
      hD := fun _ => le_rfl }

theorem ratWitness_c5_osiris_nominal_verifies :
    ratWitness_c5_osiris_nominal.Verifies c5OsirisDeltaJ := by
  constructor
  · ext ⟨i, x⟩ ⟨j, y⟩
    fin_cases i <;> fin_cases x <;> fin_cases j <;> fin_cases y <;>
      simp [ratWitness_c5_osiris_nominal, RatLDLCert.matrix, c5OsirisDeltaJ,
        Matrix.mul_apply, Matrix.diagonal_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
      norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ratWitness_c5_osiris_nominal, RatLDLCert.matrix, Matrix.traceLeft_apply,
        Matrix.mul_apply, Matrix.diagonal_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem ratWitness_c5_osiris_nominal_sound :
    diamondDistance (CPTPMap.id (dIn := Fin 2))
      (qubitDephasing (806 / 10000) (by norm_num) (by norm_num)) ≤ (1052 / 10000 : ℝ) := by
  have hchoi :
      (CPTPMap.id (dIn := Fin 2)).choi -
        (qubitDephasing (806 / 10000) (by norm_num) (by norm_num)).choi =
      c5OsirisDeltaJ.map (Rat.cast : ℚ → ℂ) := by
    rw [choi_sub_qubitDephasing]
    ext ⟨i, x⟩ ⟨j, y⟩
    fin_cases i <;> fin_cases x <;> fin_cases j <;> fin_cases y <;>
      simp [c5OsirisDeltaJ] <;> norm_num
  have h := RatDualSDPWitness.sound (CPTPMap.id (dIn := Fin 2))
    (qubitDephasing (806 / 10000) (by norm_num) (by norm_num))
    c5OsirisDeltaJ hchoi ratWitness_c5_osiris_nominal
    ratWitness_c5_osiris_nominal_verifies
  simpa [ratWitness_c5_osiris_nominal] using h

theorem c5_osiris_ibmFez_diamondDistance_certified :
    diamondDistance (CPTPMap.id (dIn := Fin 2))
      (qubitDephasing (806 / 10000) (by norm_num) (by norm_num)) = (806 / 10000 : ℝ) ∧
    (403 / 2500 : ℝ) ≤ 2 * diamondDistance (CPTPMap.id (dIn := Fin 2))
      (qubitDephasing (806 / 10000) (by norm_num) (by norm_num)) ∧
    (∀ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
      p ≤ (806 / 10000 : ℝ) + (123 / 5000 : ℝ) →
      IsWatrousDualFeasible (CPTPMap.id (dIn := Fin 2)) (qubitDephasing p hp0 hp1)
        (dephasingDualZ (1052 / 10000)) (1052 / 10000) ∧
      2 * diamondDistance (CPTPMap.id (dIn := Fin 2)) (qubitDephasing p hp0 hp1) ≤
        (263 / 1250 : ℝ)) ∧
    (∀ Z : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      ¬ IsWatrousDualFeasible (CPTPMap.id (dIn := Fin 2))
        (qubitDephasing (806 / 10000) (by norm_num) (by norm_num)) Z (805 / 10000)) := by
  have heq := diamondDistance_id_qubitDephasing (806 / 10000) (by norm_num) (by norm_num)
  refine ⟨heq, by rw [heq]; norm_num, fun p hp0 hp1 hp => ?_, fun Z hDual => ?_⟩
  · have hfeas : IsWatrousDualFeasible (CPTPMap.id (dIn := Fin 2)) (qubitDephasing p hp0 hp1)
        (dephasingDualZ (1052 / 10000)) (1052 / 10000) :=
      dephasingDualZ_feasible_of_le p (1052 / 10000) hp0 hp1 (by linarith)
    have hle := diamondDistance_le_of_watrous_dual _ _ _ _ hfeas
    exact ⟨hfeas, by linarith⟩
  · have hle := diamondDistance_le_of_watrous_dual _ _ Z (805 / 10000) hDual
    rw [heq] at hle
    linarith

end QubitDephasing

end PhysProof.QuantumInfo.DiamondSDP
