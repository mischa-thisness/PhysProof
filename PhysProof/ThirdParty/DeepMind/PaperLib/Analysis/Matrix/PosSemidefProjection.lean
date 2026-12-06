/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (see LICENSES/Apache-2.0.txt).
Ported from google-deepmind/formal-papers at commit 642cfe616ff9cac7357068d0bb3f4043ef4a7be6
(PaperLib/Analysis/Matrix/PosSemidefProjection.lean).
Modifications: rewrote `PaperLib.*` imports to `PhysProof.ThirdParty.DeepMind.PaperLib.*`.
-/

module

public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.Matrix.Frobenius

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-! Euclidean (Frobenius) Projection onto the Positive Semidefinite Cone — This module develops the spectral positive and negative parts of a Hermitian matrix. -/

@[expose] public section

noncomputable section

open scoped ComplexOrder InnerProductSpace MatrixOrder

namespace Matrix

section PosSemidefPart

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

def IsHermitian.posSemidefPart {A : Matrix n n 𝕜} (hA : A.IsHermitian) : Matrix n n 𝕜 :=
  hA.cfc (fun t : ℝ ↦ max t 0)

theorem IsHermitian.posSemidefPart_def {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.posSemidefPart = hA.cfc (fun t : ℝ ↦ max t 0) := rfl

theorem IsHermitian.posSemidefPart_eq_cfc {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.posSemidefPart = cfc (fun t : ℝ ↦ max t 0) A :=
  (hA.cfc_eq (fun t : ℝ ↦ max t 0)).symm

theorem IsHermitian.posSemidefPart_eq_posPart {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.posSemidefPart = A⁺ := by
  rw [posSemidefPart_eq_cfc, CFC.posPart_def, cfcₙ_eq_cfc]
  exact cfc_congr fun t _ ↦ rfl

theorem IsHermitian.posSemidefPart_eq_conjStarAlgAut {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.posSemidefPart =
      Unitary.conjStarAlgAut 𝕜 _ hA.eigenvectorUnitary
        (diagonal (RCLike.ofReal ∘ (fun t : ℝ ↦ max t 0) ∘ hA.eigenvalues)) := rfl

theorem IsHermitian.posSemidef_posSemidefPart {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.posSemidefPart.PosSemidef := by
  rw [hA.posSemidefPart_eq_posPart]
  exact nonneg_iff_posSemidef.mp (CFC.posPart_nonneg A)

theorem IsHermitian.isHermitian_posSemidefPart {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.posSemidefPart.IsHermitian :=
  hA.posSemidef_posSemidefPart.isHermitian

theorem IsHermitian.posSemidefPart_neg_eq_negPart {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.neg.posSemidefPart = A⁻ := by
  rw [hA.neg.posSemidefPart_eq_posPart, CFC.posPart_neg]

theorem IsHermitian.posSemidefPart_sub_neg {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.posSemidefPart - hA.neg.posSemidefPart = A := by
  rw [hA.posSemidefPart_eq_posPart, hA.posSemidefPart_neg_eq_negPart]
  exact CFC.posPart_sub_negPart A hA.isSelfAdjoint

@[simp]
theorem IsHermitian.posSemidefPart_mul_neg {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.posSemidefPart * hA.neg.posSemidefPart = 0 := by
  rw [hA.posSemidefPart_eq_posPart, hA.posSemidefPart_neg_eq_negPart]
  exact CFC.posPart_mul_negPart A

@[simp]
theorem IsHermitian.neg_mul_posSemidefPart {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.neg.posSemidefPart * hA.posSemidefPart = 0 := by
  rw [hA.posSemidefPart_eq_posPart, hA.posSemidefPart_neg_eq_negPart]
  exact CFC.negPart_mul_posPart A

theorem IsHermitian.posSemidefPart_sub_self {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.posSemidefPart - A = hA.neg.posSemidefPart := by
  have h := hA.posSemidefPart_sub_neg
  calc hA.posSemidefPart - A
      = hA.posSemidefPart - (hA.posSemidefPart - hA.neg.posSemidefPart) := by rw [h]
    _ = hA.neg.posSemidefPart := sub_sub_cancel _ _

@[simp]
theorem IsHermitian.posSemidefPart_eq_self_iff {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.posSemidefPart = A ↔ A.PosSemidef := by
  rw [hA.posSemidefPart_eq_posPart, CFC.posPart_eq_self, nonneg_iff_posSemidef]

theorem IsHermitian.posSemidefPart_eq_self_of_posSemidef {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    hA.isHermitian.posSemidefPart = A :=
  hA.isHermitian.posSemidefPart_eq_self_iff.mpr hA

theorem IsHermitian.posSemidefPart_eq_zero_iff {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.posSemidefPart = 0 ↔ (-A).PosSemidef := by
  rw [hA.posSemidefPart_eq_posPart, CFC.posPart_eq_zero_iff A hA.isSelfAdjoint,
    ← neg_nonneg, nonneg_iff_posSemidef]

@[simp]
theorem IsHermitian.posSemidefPart_idempotent {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.isHermitian_posSemidefPart.posSemidefPart = hA.posSemidefPart :=
  posSemidefPart_eq_self_of_posSemidef hA.posSemidef_posSemidefPart

@[simp]
theorem IsHermitian.posSemidefPart_zero :
    (isHermitian_zero : (0 : Matrix n n 𝕜).IsHermitian).posSemidefPart = 0 :=
  posSemidefPart_eq_self_of_posSemidef PosSemidef.zero

@[simp]
theorem IsHermitian.posSemidefPart_one :
    (isHermitian_one : (1 : Matrix n n 𝕜).IsHermitian).posSemidefPart = 1 :=
  posSemidefPart_eq_self_of_posSemidef PosSemidef.one

theorem IsHermitian.posSemidefPart_smul {A : Matrix n n 𝕜} (hA : A.IsHermitian) {c : ℝ}
    (hc : 0 ≤ c) (hcA : (c • A).IsHermitian := by
      rw [IsHermitian, conjTranspose_smul, star_trivial, hA.eq]) :
    hcA.posSemidefPart = c • hA.posSemidefPart := by
  rw [hcA.posSemidefPart_eq_posPart, hA.posSemidefPart_eq_posPart,
    CFC.posPart_smul_of_nonneg hc]

@[simp]
theorem IsHermitian.posSemidefPart_diagonal (d : n → ℝ)
    (hd : (diagonal (fun i ↦ (d i : 𝕜))).IsHermitian) :
    hd.posSemidefPart = diagonal (fun i ↦ ((max (d i) 0 : ℝ) : 𝕜)) := by
  refine toEuclideanLin.injective ((EuclideanSpace.basisFun n 𝕜).toBasis.ext fun k ↦ ?_)
  have heig :
      toEuclideanLin (diagonal (fun i ↦ (d i : 𝕜))) (EuclideanSpace.basisFun n 𝕜 k) =
      (d k : 𝕜) • EuclideanSpace.basisFun n 𝕜 k := by
    ext j
    simp only [toEuclideanLin, toLpLin_apply, mulVec_diagonal, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero]
    by_cases hjk : j = k <;> simp [hjk]
  simp only [OrthonormalBasis.coe_toBasis]
  rw [hd.posSemidefPart_eq_cfc, hd.toEuclideanLin_cfc_apply_of_apply_eq_smul _ heig]
  ext j
  simp only [toEuclideanLin, toLpLin_apply, mulVec_diagonal, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero]
  by_cases hjk : j = k <;> simp [hjk]

theorem IsHermitian.toEuclideanLin_posSemidefPart_apply_of_apply_eq_smul {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) {μ : ℝ} {x : EuclideanSpace 𝕜 n}
    (hx : toEuclideanLin A x = (μ : 𝕜) • x) :
    toEuclideanLin hA.posSemidefPart x = ((max μ 0 : ℝ) : 𝕜) • x := by
  rw [hA.posSemidefPart_eq_cfc]
  exact hA.toEuclideanLin_cfc_apply_of_apply_eq_smul (fun t : ℝ ↦ max t 0) hx

theorem IsHermitian.charpoly_posSemidefPart {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.posSemidefPart.charpoly =
      ∏ i, (Polynomial.X - Polynomial.C ((max (hA.eigenvalues i) 0 : ℝ) : 𝕜)) := by
  rw [hA.posSemidefPart_eq_cfc]
  exact hA.charpoly_cfc_eq (fun t : ℝ ↦ max t 0)

theorem IsHermitian.eigenvalues₀_posSemidefPart {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (k : Fin (Fintype.card n)) :
    hA.isHermitian_posSemidefPart.eigenvalues₀ k = max (hA.eigenvalues₀ k) 0 := by
  have hanti : Antitone (fun i : Fin (Fintype.card n) ↦ max (hA.eigenvalues₀ i) 0) :=
    fun _ _ hij ↦ max_le_max_right 0 (hA.eigenvalues₀_antitone hij)
  have hroots : hA.posSemidefPart.charpoly.roots =
      Multiset.map (RCLike.ofReal ∘ fun i ↦ max (hA.eigenvalues₀ i) 0) Finset.univ.val := by
    rw [hA.charpoly_posSemidefPart, Polynomial.roots_prod]
    · let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
      have hbind : (Finset.univ.val.bind fun a : n ↦
            ({((max (hA.eigenvalues a) 0 : ℝ) : 𝕜)} : Multiset 𝕜)) =
          Multiset.map (fun a : n ↦ ((max (hA.eigenvalues a) 0 : ℝ) : 𝕜))
            Finset.univ.val := by
        simp [Multiset.bind_singleton]
      simp only [Polynomial.roots_X_sub_C]
      rw [hbind]
      have hfun : (fun a : n ↦ ((max (hA.eigenvalues a) 0 : ℝ) : 𝕜)) =
          (RCLike.ofReal ∘ fun i ↦ max (hA.eigenvalues₀ i) 0) ∘ e.symm := by
        funext a; rfl
      rw [hfun, ← Multiset.map_map]
      congr 1
      have hmap : Multiset.map e.symm (Finset.univ : Finset n).val =
          (Finset.univ.map e.symm.toEmbedding).val := rfl
      rw [hmap, Finset.map_univ_equiv]
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hlist : List.ofFn hA.isHermitian_posSemidefPart.eigenvalues₀ =
      List.ofFn (fun i : Fin (Fintype.card n) ↦ max (hA.eigenvalues₀ i) 0) := by
    rw [← hA.isHermitian_posSemidefPart.sort_roots_charpoly_eq_eigenvalues₀, hroots,
      Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Multiset.coe_sort]
    simp only [Function.comp_def, RCLike.ofReal_re]
    apply List.mergeSort_of_pairwise
    simp only [decide_eq_true_eq]
    exact List.sortedGE_iff_pairwise.mp hanti.sortedGE_ofFn
  exact congrFun (List.ofFn_injective hlist) k

end PosSemidefPart

section HighamProjection

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

open scoped Matrix.Norms.Frobenius

theorem PosSemidef.re_frobenius_inner_nonneg {X Y : Matrix n n 𝕜}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ RCLike.re ⟪X, Y⟫_𝕜 := by
  classical
  rw [frobenius_inner_eq_trace_conjTranspose_mul, hX.isHermitian.eq]
  have htr : (X * Y).trace = (cfc (fun t : ℝ ↦ t) X * cfc (fun t : ℝ ↦ t) Y).trace := by
    rw [cfc_id' ℝ X hX.isHermitian.isSelfAdjoint, cfc_id' ℝ Y hY.isHermitian.isSelfAdjoint]
  rw [htr, hX.isHermitian.re_trace_cfc_mul_cfc hY.isHermitian
    (fun t : ℝ ↦ t) (fun t : ℝ ↦ t)]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  have hx : 0 ≤ hX.isHermitian.eigenvalues i := hX.eigenvalues_nonneg i
  have hy : 0 ≤ hY.isHermitian.eigenvalues j := hY.eigenvalues_nonneg j
  exact mul_nonneg (mul_nonneg hx hy) (sq_nonneg _)

variable [DecidableEq n]

theorem IsHermitian.frobenius_inner_posSemidefPart_neg {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    ⟪hA.posSemidefPart, hA.neg.posSemidefPart⟫_𝕜 = 0 := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, hA.isHermitian_posSemidefPart.eq,
    hA.posSemidefPart_mul_neg, trace_zero]

theorem IsHermitian.re_frobenius_inner_sub_posSemidefPart_nonpos {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosSemidef) :
    RCLike.re ⟪A - hA.posSemidefPart, B - hA.posSemidefPart⟫_𝕜 ≤ 0 := by
  have hsub : A - hA.posSemidefPart = -hA.neg.posSemidefPart := by
    rw [← neg_sub hA.posSemidefPart A, hA.posSemidefPart_sub_self]
  rw [hsub, inner_neg_left, inner_sub_right,
    inner_eq_zero_symm.mp hA.frobenius_inner_posSemidefPart_neg, sub_zero, map_neg]
  exact neg_nonpos.mpr (hA.neg.posSemidef_posSemidefPart.re_frobenius_inner_nonneg hB)

theorem IsHermitian.frobenius_norm_sq_add_le_of_posSemidef {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosSemidef) :
    ‖A - hA.posSemidefPart‖ ^ 2 + ‖hA.posSemidefPart - B‖ ^ 2 ≤ ‖A - B‖ ^ 2 := by
  have hsplit : A - B = (A - hA.posSemidefPart) - (B - hA.posSemidefPart) := by abel
  have hnorm : ‖B - hA.posSemidefPart‖ = ‖hA.posSemidefPart - B‖ := norm_sub_rev B _
  have hexp : ‖A - B‖ ^ 2 = ‖A - hA.posSemidefPart‖ ^ 2 -
      2 * RCLike.re ⟪A - hA.posSemidefPart, B - hA.posSemidefPart⟫_𝕜 +
      ‖hA.posSemidefPart - B‖ ^ 2 := by
    rw [hsplit, norm_sub_sq (𝕜 := 𝕜), hnorm]
  linarith [hA.re_frobenius_inner_sub_posSemidefPart_nonpos hB]

theorem IsHermitian.frobenius_norm_sub_posSemidefPart_le {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosSemidef) :
    ‖A - hA.posSemidefPart‖ ≤ ‖A - B‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  linarith [hA.frobenius_norm_sq_add_le_of_posSemidef hB, sq_nonneg ‖hA.posSemidefPart - B‖]

theorem IsHermitian.frobenius_norm_sub_posSemidefPart_eq_iff {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosSemidef) :
    ‖A - B‖ = ‖A - hA.posSemidefPart‖ ↔ B = hA.posSemidefPart := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hpyth := hA.frobenius_norm_sq_add_le_of_posSemidef hB
  rw [heq] at hpyth
  have hsq0 : ‖hA.posSemidefPart - B‖ ^ 2 = 0 :=
    le_antisymm (by linarith) (sq_nonneg _)
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))).symm

theorem IsHermitian.frobenius_norm_posSemidefPart_sub_le_of_posSemidef {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosSemidef) :
    ‖hA.posSemidefPart - B‖ ≤ ‖A - B‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  linarith [hA.frobenius_norm_sq_add_le_of_posSemidef hB, sq_nonneg ‖A - hA.posSemidefPart‖]

theorem IsHermitian.firmly_nonexpansive_posSemidefPart {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ‖hA.posSemidefPart - hB.posSemidefPart‖ ^ 2 ≤
      RCLike.re ⟪A - B, hA.posSemidefPart - hB.posSemidefPart⟫_𝕜 := by
  have h1 := hA.re_frobenius_inner_sub_posSemidefPart_nonpos hB.posSemidef_posSemidefPart
  have h2 := hB.re_frobenius_inner_sub_posSemidefPart_nonpos hA.posSemidef_posSemidefPart
  have h1' :
      RCLike.re ⟪hA.posSemidefPart - A, hA.posSemidefPart - hB.posSemidefPart⟫_𝕜 ≤ 0 := by
    have heq : ⟪hA.posSemidefPart - A, hA.posSemidefPart - hB.posSemidefPart⟫_𝕜 =
        ⟪A - hA.posSemidefPart, hB.posSemidefPart - hA.posSemidefPart⟫_𝕜 := by
      rw [← neg_sub A hA.posSemidefPart, ← neg_sub hB.posSemidefPart hA.posSemidefPart,
        inner_neg_left, inner_neg_right, neg_neg]
    rwa [heq]
  have hsum : RCLike.re ⟪(hA.posSemidefPart - A) + (B - hB.posSemidefPart),
      hA.posSemidefPart - hB.posSemidefPart⟫_𝕜 ≤ 0 := by
    rw [inner_add_left, map_add]
    linarith
  have hdecomp : (hA.posSemidefPart - A) + (B - hB.posSemidefPart) =
      (hA.posSemidefPart - hB.posSemidefPart) - (A - B) := by abel
  rw [hdecomp, inner_sub_left, map_sub, inner_self_eq_norm_sq (𝕜 := 𝕜)] at hsum
  linarith

theorem IsHermitian.frobenius_norm_posSemidefPart_sub_le {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ‖hA.posSemidefPart - hB.posSemidefPart‖ ≤ ‖A - B‖ := by
  have hfirm := hA.firmly_nonexpansive_posSemidefPart hB
  have hcs : RCLike.re ⟪A - B, hA.posSemidefPart - hB.posSemidefPart⟫_𝕜 ≤
      ‖A - B‖ * ‖hA.posSemidefPart - hB.posSemidefPart‖ :=
    (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hle : ‖hA.posSemidefPart - hB.posSemidefPart‖ ^ 2 ≤
      ‖A - B‖ * ‖hA.posSemidefPart - hB.posSemidefPart‖ := hfirm.trans hcs
  by_cases h0 : ‖hA.posSemidefPart - hB.posSemidefPart‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hpos : 0 < ‖hA.posSemidefPart - hB.posSemidefPart‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

end HighamProjection

section DiagonalCorollaries

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

open scoped Matrix.Norms.Frobenius

theorem sum_norm_diag_sq_le_frobenius_norm_sq (M : Matrix n n 𝕜) :
    ∑ i : n, ‖M i i‖ ^ 2 ≤ ‖M‖ ^ 2 := by
  have hsq : ‖M‖ ^ 2 = ∑ i : n, ∑ j : n, ‖M i j‖ ^ 2 := by
    rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp only [Real.rpow_two]
  rw [hsq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact Finset.single_le_sum (f := fun j ↦ ‖M i j‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

theorem norm_diag_le_frobenius_norm (M : Matrix n n 𝕜) (i : n) :
    ‖M i i‖ ≤ ‖M‖ :=
  norm_apply_le_frobenius_norm M i i

theorem abs_diag_le_frobenius_norm (M : Matrix n n ℝ) (i : n) :
    |M i i| ≤ ‖M‖ := by
  simpa only [Real.norm_eq_abs] using norm_diag_le_frobenius_norm M i

variable [DecidableEq n]

theorem IsHermitian.norm_diag_posSemidefPart_sub_le {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosSemidef) (i : n) :
    ‖(hA.posSemidefPart - B) i i‖ ≤ ‖A - B‖ :=
  (norm_diag_le_frobenius_norm _ i).trans (hA.frobenius_norm_posSemidefPart_sub_le_of_posSemidef hB)

theorem IsHermitian.abs_diag_posSemidefPart_sub_le {A B : Matrix n n ℝ}
    (hA : A.IsHermitian) (hB : B.PosSemidef) (i : n) :
    |(hA.posSemidefPart - B) i i| ≤ ‖A - B‖ := by
  simpa only [Real.norm_eq_abs] using hA.norm_diag_posSemidefPart_sub_le hB i

theorem IsHermitian.le_posSemidefPart_diag_sub_of_posSemidef {A : Matrix n n ℝ}
    (hA : A.IsHermitian) (i : n) :
    0 ≤ hA.posSemidefPart i i - A i i := by
  have hdiag : hA.posSemidefPart i i - A i i = hA.neg.posSemidefPart i i := by
    have := congrFun (congrFun hA.posSemidefPart_sub_self i) i
    exact this
  rw [hdiag]
  exact hA.neg.posSemidef_posSemidefPart.diag_nonneg

end DiagonalCorollaries

section WeylBound

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator

theorem IsHermitian.l2_opNorm_posSemidefPart_neg_le_of_posSemidef {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.PosSemidef) :
    ‖hA.neg.posSemidefPart‖ ≤ ‖B - A‖ := by
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [Subsingleton.elim hA.neg.posSemidefPart 0, norm_zero]
    exact norm_nonneg _
  · rw [hA.neg.posSemidef_posSemidefPart.l2_opNorm_eq_eigenvalues₀_zero,
      hA.neg.eigenvalues₀_posSemidefPart]
    refine max_le ?_ (norm_nonneg _)
    set μ : ℝ := hA.neg.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    have hmem : μ ∈ spectrum ℝ (-A) := by
      rw [hA.neg.spectrum_real_eq_range_eigenvalues]
      exact ⟨Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) ⟨0, Fintype.card_pos⟩,
        hA.neg.eigenvalues_apply_equivOfCardEq _⟩
    have hneg_mem : -μ ∈ spectrum ℝ A := by
      rw [spectrum.mem_iff] at hmem ⊢
      rw [show algebraMap ℝ (Matrix n n 𝕜) (-μ) - A = -(algebraMap ℝ (Matrix n n 𝕜) μ - -A) by
        rw [map_neg]; abel, IsUnit.neg_iff]
      exact hmem
    rw [hA.spectrum_real_eq_range_eigenvalues] at hneg_mem
    obtain ⟨j, hj⟩ := hneg_mem
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
    have hweyl := hB.isHermitian.abs_eigenvalues₀_sub_le_norm hA (e.symm j)
    have hBj : 0 ≤ hB.isHermitian.eigenvalues₀ (e.symm j) := hB.eigenvalues₀_nonneg (e.symm j)
    have hAj : hA.eigenvalues₀ (e.symm j) = -μ := by
      simpa only [IsHermitian.eigenvalues, e] using hj
    have hle := (abs_le.mp hweyl).2
    linarith

theorem IsHermitian.diag_posSemidefPart_sub_le_l2_opNorm_of_posSemidef {A B : Matrix n n ℝ}
    (hA : A.IsHermitian) (hB : B.PosSemidef) (i : n) :
    hA.posSemidefPart i i - A i i ≤ ‖B - A‖ := by
  have hdiag : hA.posSemidefPart i i - A i i = hA.neg.posSemidefPart i i := by
    exact congrFun (congrFun hA.posSemidefPart_sub_self i) i
  rw [hdiag]
  have hnn : 0 ≤ hA.neg.posSemidefPart i i := hA.neg.posSemidef_posSemidefPart.diag_nonneg
  calc hA.neg.posSemidefPart i i
      = ‖hA.neg.posSemidefPart i i‖ := by rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    _ ≤ ‖hA.neg.posSemidefPart‖ := norm_apply_le_l2_opNorm _ i i
    _ ≤ ‖B - A‖ := hA.l2_opNorm_posSemidefPart_neg_le_of_posSemidef hB

end WeylBound

section Witness

open scoped Matrix.Norms.Frobenius

theorem exists_indefinite_posSemidefPart_witness_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.IsHermitian),
      hA.posSemidefPart ≠ A ∧
      hA.posSemidefPart.PosSemidef ∧
      ‖A - hA.posSemidefPart‖ = 1 ∧
      ‖A - hA.posSemidefPart‖ < ‖A - (0 : Matrix (Fin 2) (Fin 2) ℝ)‖ := by
  let d : Fin 2 → ℝ := ![2, -1]
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal d
  have hA : A.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, diagonal_transpose]
  have hproj : hA.posSemidefPart = diagonal (fun i : Fin 2 ↦ max (d i) 0) :=
    hA.posSemidefPart_diagonal d
  have hne : hA.posSemidefPart ≠ A := by
    intro heq
    have h11 := congrFun (congrFun heq 1) 1
    simp [A, d] at h11
  have hdiff : A - hA.posSemidefPart = diagonal (fun i : Fin 2 ↦ d i - max (d i) 0) := by
    rw [hproj, diagonal_sub]
  have hnorm1 : ‖A - hA.posSemidefPart‖ = 1 := by
    rw [hdiff, frobenius_norm_diagonal, PiLp.norm_eq_of_L2]
    simp [d, Fin.sum_univ_two]
  have hnorm0 : 1 < ‖A - (0 : Matrix (Fin 2) (Fin 2) ℝ)‖ := by
    rw [sub_zero, frobenius_norm_diagonal, PiLp.norm_eq_of_L2]
    have hsum : ∑ i : Fin 2, ‖d i‖ ^ 2 = 5 := by
      simp [d, Fin.sum_univ_two]
      norm_num
    rw [hsum]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
  exact ⟨A, hA, hne, hA.posSemidef_posSemidefPart, hnorm1, hnorm1.symm ▸ hnorm0⟩

end Witness

end Matrix
