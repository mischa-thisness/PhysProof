import PhysProof.Foundations.QuantumCrypto.AuthenticatedPAComposition
import PhysProof.QuantumInfo.Channel
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.MeanInequalities
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! Rényi Privacy Amplification — Clean-room Dupuis (arXiv:2105.05342) CQ Rényi-α PA and `wcMac61` quantum-side-information bridge. -/

set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

noncomputable section

namespace PhysProof.Foundations.QuantumCrypto

open Finset BigOperators Matrix PhysProofISA.ItsCrypto
open scoped ComplexOrder MatrixOrder Kronecker ENNReal

def mkHerm {d : Type*} (M : Matrix d d ℂ) (hM : M.IsHermitian) : HermitianMat d ℂ :=
  ⟨M, hM⟩

private theorem real_smul_mat {d : Type*} (r : ℝ) (M : Matrix d d ℂ) :
    r • M = (r : ℂ) • M := by
  ext i j; simp [Complex.real_smul]

def uniformPMF (K : Type*) [Fintype K] [Nonempty K] : PMF K :=
  ⟨fun _ => ((Fintype.card K : ℝ≥0∞))⁻¹, by
    have hsum : ∑ _k : K, ((Fintype.card K : ℝ≥0∞))⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (by exact_mod_cast (Fintype.card_pos (α := K)).ne')
        (ENNReal.natCast_ne_top _)
    simpa [hsum] using hasSum_fintype (fun _ : K => ((Fintype.card K : ℝ≥0∞))⁻¹)⟩

theorem uniformPMF_apply {K : Type*} [Fintype K] [Nonempty K] (k : K) :
    uniformPMF K k = ((Fintype.card K : ℝ≥0∞))⁻¹ := rfl

section UnitaryHelpers

variable {d : Type*} [Fintype d] [DecidableEq d]

private theorem unitary_mul_conj (U : Matrix.unitaryGroup d ℂ) : U.val * U.valᴴ = 1 :=
  Unitary.coe_mul_star_self U

private theorem unitary_conj_mul (U : Matrix.unitaryGroup d ℂ) : U.valᴴ * U.val = 1 :=
  Unitary.coe_star_mul_self U

private theorem unitary_mk_of_conj_mul {U : Matrix d d ℂ} (h : Uᴴ * U = 1) :
    U ∈ Matrix.unitaryGroup d ℂ := by
  refine ⟨?_, ?_⟩
  · simpa [Matrix.star_eq_conjTranspose] using h
  · simpa [Matrix.star_eq_conjTranspose] using mul_eq_one_comm.mp h

private theorem re_star_mul_self (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem re_mul_star_self (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private theorem unitary_row_norm_sq (U : Matrix.unitaryGroup d ℂ) (i : d) :
    ∑ j : d, ‖U.val i j‖ ^ 2 = 1 := by
  have hii := congrFun₂ (unitary_mul_conj U) i i
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hii
  have hre := congrArg Complex.re hii
  simp only [Complex.re_sum, Complex.one_re] at hre
  rw [← hre]
  exact Finset.sum_congr rfl fun j _ => (re_mul_star_self (U.val i j)).symm

private theorem unitary_col_norm_sq (U : Matrix.unitaryGroup d ℂ) (j : d) :
    ∑ i : d, ‖U.val i j‖ ^ 2 = 1 := by
  have hjj := congrFun₂ (unitary_conj_mul U) j j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hjj
  have hre := congrArg Complex.re hjj
  simp only [Complex.re_sum, Complex.one_re] at hre
  rw [← hre]
  exact Finset.sum_congr rfl fun i _ => (re_star_mul_self (U.val i j)).symm

private theorem unitary_diag_norm (α : d → ℂ) (hα : ∀ i, star (α i) * α i = 1) :
    Matrix.diagonal α ∈ Matrix.unitaryGroup d ℂ := by
  apply unitary_mk_of_conj_mul
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply]
  split_ifs with h
  · exact hα i
  · rfl

end UnitaryHelpers

section SchattenAndSVD

variable {d : Type*} [Fintype d] [DecidableEq d]

def psdSqHerm (X : Matrix d d ℂ) : HermitianMat d ℂ :=
  ⟨Xᴴ * X, (Matrix.posSemidef_conjTranspose_mul_self X).isHermitian⟩

def schattenNorm (p : ℝ) (X : Matrix d d ℂ) : ℝ :=
  ((psdSqHerm X).cfc (fun x : ℝ => x ^ (p / 2))).trace ^ (1 / p)

private theorem extend_orthonormal_subfamily {d : Type*} [Fintype d] [DecidableEq d]
    (P : d → Prop) [DecidablePred P] (w : {i : d // P i} → EuclideanSpace ℂ d)
    (hw : Orthonormal ℂ w) :
    ∃ u : d → EuclideanSpace ℂ d, Orthonormal ℂ u ∧ ∀ i (hi : P i), u i = w ⟨i, hi⟩ := by
  let K : Submodule ℂ (EuclideanSpace ℂ d) := Submodule.span ℂ (Set.range w)
  have hfinK : Module.finrank ℂ K = Fintype.card {i : d // P i} :=
    finrank_span_eq_card hw.linearIndependent
  have hfinTot : Module.finrank ℂ (EuclideanSpace ℂ d) = Fintype.card d := finrank_euclideanSpace
  have hfinAdd : Module.finrank ℂ K + Module.finrank ℂ Kᗮ = Fintype.card d := by
    rw [← hfinTot]
    exact Submodule.finrank_add_finrank_orthogonal K
  have hcardPQ : Fintype.card {i : d // P i} + Fintype.card {i : d // ¬ P i} = Fintype.card d := by
    have hle := Fintype.card_subtype_le P
    have hcompl := Fintype.card_subtype_compl P
    omega
  have hcardPerp : Fintype.card {i : d // ¬ P i} = Module.finrank ℂ Kᗮ := by omega
  obtain ⟨bPerp⟩ : Nonempty (OrthonormalBasis (Fin (Module.finrank ℂ Kᗮ)) ℂ Kᗮ) :=
    ⟨stdOrthonormalBasis ℂ Kᗮ⟩
  obtain ⟨eQ⟩ : Nonempty ({i : d // ¬ P i} ≃ Fin (Module.finrank ℂ Kᗮ)) :=
    ⟨Fintype.equivOfCardEq (by simp [hcardPerp])⟩
  let u : d → EuclideanSpace ℂ d := fun i =>
    if h : P i then w ⟨i, h⟩ else (bPerp (eQ ⟨i, h⟩) : EuclideanSpace ℂ d)
  refine ⟨u, ?_, fun i hi => dif_pos hi⟩
  rw [orthonormal_iff_ite]
  intro i j
  by_cases hi : P i <;> by_cases hj : P j
  · simp only [u, dif_pos hi, dif_pos hj]
    rw [orthonormal_iff_ite.mp hw ⟨i, hi⟩ ⟨j, hj⟩]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (⟨i, hi⟩ : {i : d // P i}) ≠ ⟨j, hj⟩ := fun h => hij (congrArg Subtype.val h)
      simp [hij, hne]
  · simp only [u, dif_pos hi, dif_neg hj]
    have hne : i ≠ j := fun h => hj (h ▸ hi)
    rw [if_neg hne]
    have hmem : (bPerp (eQ ⟨j, hj⟩) : EuclideanSpace ℂ d) ∈ Kᗮ := (bPerp (eQ ⟨j, hj⟩)).2
    exact (Submodule.mem_orthogonal K _).mp hmem (w ⟨i, hi⟩)
      (Submodule.subset_span (Set.mem_range_self (⟨i, hi⟩ : {i : d // P i})))
  · simp only [u, dif_neg hi, dif_pos hj]
    have hne : i ≠ j := fun h => hi (h ▸ hj)
    rw [if_neg hne]
    have hmem : (bPerp (eQ ⟨i, hi⟩) : EuclideanSpace ℂ d) ∈ Kᗮ := (bPerp (eQ ⟨i, hi⟩)).2
    exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal K _).mp hmem (w ⟨j, hj⟩)
      (Submodule.subset_span (Set.mem_range_self (⟨j, hj⟩ : {i : d // P i}))))
  · simp only [u, dif_neg hi, dif_neg hj]
    have hb := orthonormal_iff_ite.mp bPerp.orthonormal (eQ ⟨i, hi⟩) (eQ ⟨j, hj⟩)
    change inner ℂ (bPerp (eQ ⟨i, hi⟩)) (bPerp (eQ ⟨j, hj⟩)) = _
    rw [hb]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : eQ ⟨i, hi⟩ ≠ eQ ⟨j, hj⟩ := fun h => hij (congrArg Subtype.val (eQ.injective h))
      simp [hij, hne]

theorem svd_exists (X : Matrix d d ℂ) :
    ∃ (U V : Matrix.unitaryGroup d ℂ) (s : d → ℝ),
      (∀ i, 0 ≤ s i) ∧ X = U.val * Matrix.diagonal (fun i => (s i : ℂ)) * V.valᴴ := by
  have hXX : (Xᴴ * X).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self X
  let hH := hXX.isHermitian
  let V : Matrix.unitaryGroup d ℂ := hH.eigenvectorUnitary
  let ev : d → ℝ := hH.eigenvalues
  let s : d → ℝ := fun i => Real.sqrt (ev i)
  let _ : DecidablePred (fun i : d => 0 < s i) := Classical.decPred _
  have hs_nn : ∀ i, 0 ≤ s i := fun i => Real.sqrt_nonneg _
  have hev_nn : ∀ i, 0 ≤ ev i := hXX.eigenvalues_nonneg
  have hs_sq : ∀ i, s i * s i = ev i := fun i => Real.mul_self_sqrt (hev_nn i)
  let v : d → EuclideanSpace ℂ d := fun i => hH.eigenvectorBasis i
  have hv_eig : ∀ i, (Xᴴ * X).mulVec (v i).ofLp = (ev i : ℂ) • (v i).ofLp := fun i =>
    hH.mulVec_eigenvectorBasis i
  have hv_orth : Orthonormal ℂ v := hH.eigenvectorBasis.orthonormal
  have hdot_v : ∀ i j, star (v i).ofLp ⬝ᵥ (v j).ofLp = if i = j then 1 else 0 := by
    intro i j
    have h2 : inner ℂ (v i) (v j) = star (v i).ofLp ⬝ᵥ (v j).ofLp := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [← h2]
    exact orthonormal_iff_ite.mp hv_orth i j
  have hXdot : ∀ i j, star (X.mulVec (v i).ofLp) ⬝ᵥ X.mulVec (v j).ofLp =
      (ev j : ℂ) * (if i = j then 1 else 0) := by
    intro i j
    calc star (X.mulVec (v i).ofLp) ⬝ᵥ X.mulVec (v j).ofLp
      _ = star (v i).ofLp ⬝ᵥ (Xᴴ * X).mulVec (v j).ofLp := by
          rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
            ← Matrix.dotProduct_mulVec]
      _ = star (v i).ofLp ⬝ᵥ ((ev j : ℂ) • (v j).ofLp) := by rw [hv_eig j]
      _ = (ev j : ℂ) * (star (v i).ofLp ⬝ᵥ (v j).ofLp) := dotProduct_smul _ _ _
      _ = (ev j : ℂ) * (if i = j then 1 else 0) := by rw [hdot_v i j]
  let w : {i : d // 0 < s i} → EuclideanSpace ℂ d := fun i =>
    WithLp.toLp 2 (((s i.1 : ℂ)⁻¹) • X.mulVec (v i.1).ofLp)
  have hw_orth : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]
    intro i j
    have hinner : inner ℂ (w i) (w j) = star (w i).ofLp ⬝ᵥ (w j).ofLp := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [hinner]
    change star (((s i.1 : ℂ)⁻¹) • X.mulVec (v i.1).ofLp) ⬝ᵥ
        (((s j.1 : ℂ)⁻¹) • X.mulVec (v j.1).ofLp) = _
    rw [star_smul, smul_dotProduct, dotProduct_smul, hXdot i.1 j.1]
    have hsi : (s i.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr i.2.ne'
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one, star_inv₀, Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
      have hev_eq : (ev i.1 : ℂ) = (s i.1 : ℂ) * (s i.1 : ℂ) := by exact_mod_cast (hs_sq i.1).symm
      rw [hev_eq]
      field_simp [hsi]
    · have hij' : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
      simp [hij, hij']
  obtain ⟨u, hu_orth, hu_eq⟩ := extend_orthonormal_subfamily (fun i : d => 0 < s i) w hw_orth
  let Umat : Matrix d d ℂ := Matrix.of fun r j => (u j).ofLp r
  have hU_star_mul : Umatᴴ * Umat = 1 := by
    ext i j
    simp only [Umat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    have h1 : inner ℂ (u i) (u j) = ∑ r : d, star ((u i).ofLp r) * (u j).ofLp r := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [← h1]
    exact orthonormal_iff_ite.mp hu_orth i j
  let U : Matrix.unitaryGroup d ℂ := ⟨Umat, unitary_mk_of_conj_mul hU_star_mul⟩
  refine ⟨U, V, s, hs_nn, ?_⟩
  have hXV : X * V.val = U.val * Matrix.diagonal (fun i => (s i : ℂ)) := by
    ext r j
    have hVcol : (X * V.val) r j = X.mulVec (v j).ofLp r := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, V, v,
        Matrix.IsHermitian.eigenvectorUnitary_apply]
    rw [hVcol]
    simp only [U, Umat, Matrix.mul_diagonal, Matrix.of_apply]
    by_cases hj : 0 < s j
    · rw [hu_eq j hj]
      simp only [w, WithLp.ofLp_toLp, Pi.smul_apply, smul_eq_mul]
      have hsj : (s j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hj.ne'
      field_simp [hsj]
    · have hsj0 : s j = 0 := le_antisymm (not_lt.mp hj) (hs_nn j)
      have hev0 : ev j = 0 := by rw [← hs_sq j, hsj0, mul_zero]
      have hnorm0 : ∑ k : d, ‖X.mulVec (v j).ofLp k‖ ^ 2 = 0 := by
        have hdot := hXdot j j
        rw [hev0, if_pos rfl, Complex.ofReal_zero, zero_mul] at hdot
        have hre := congrArg Complex.re hdot
        simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.zero_re] at hre
        rw [← hre]
        exact Finset.sum_congr rfl fun k _ => (re_star_mul_self _).symm
      have hterm0 : ‖X.mulVec (v j).ofLp r‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).mp hnorm0 r (Finset.mem_univ r)
      have hxr0 : X.mulVec (v j).ofLp r = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hterm0)
      rw [hxr0, hsj0, Complex.ofReal_zero, mul_zero]
  calc X = X * (V.val * V.valᴴ) := by rw [unitary_mul_conj V, Matrix.mul_one]
    _ = (X * V.val) * V.valᴴ := (Matrix.mul_assoc _ _ _).symm
    _ = U.val * Matrix.diagonal (fun i => (s i : ℂ)) * V.valᴴ := by rw [hXV]

theorem schattenNorm_eq_sum_rpow_of_svd {X : Matrix d d ℂ}
    {U V : Matrix.unitaryGroup d ℂ} {s : d → ℝ} (hs : ∀ i, 0 ≤ s i)
    (hX : X = U.val * Matrix.diagonal (fun i => (s i : ℂ)) * V.valᴴ)
    {p : ℝ} :
    schattenNorm p X = (∑ i : d, s i ^ p) ^ (1 / p) := by
  unfold schattenNorm
  congr 1
  have hXX : (psdSqHerm X).mat = V.val * Matrix.diagonal (fun i => ((s i ^ 2 : ℝ) : ℂ)) * V.valᴴ := by
    change Xᴴ * X = _
    rw [hX, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose]
    have hdiag : star (fun i : d => (s i : ℂ)) = fun i : d => (s i : ℂ) := by funext i; simp
    rw [hdiag]
    calc V.val * (Matrix.diagonal (fun i => (s i : ℂ)) * U.valᴴ) *
          (U.val * Matrix.diagonal (fun i => (s i : ℂ)) * V.valᴴ)
      _ = V.val * (Matrix.diagonal (fun i => (s i : ℂ)) *
            ((U.valᴴ * U.val) * Matrix.diagonal (fun i => (s i : ℂ)))) * V.valᴴ := by
          simp only [Matrix.mul_assoc]
      _ = V.val * (Matrix.diagonal (fun i => (s i : ℂ)) * Matrix.diagonal (fun i => (s i : ℂ))) *
            V.valᴴ := by rw [unitary_conj_mul U, Matrix.one_mul]
      _ = V.val * Matrix.diagonal (fun i => ((s i ^ 2 : ℝ) : ℂ)) * V.valᴴ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2; congr 1; funext i; simp [sq]
  have hcfc := HermitianMat.cfc_eq_of_eigenvector_basis (psdSqHerm X) (fun x : ℝ => x ^ (p / 2))
    V (fun i => s i ^ 2) hXX
  change ((psdSqHerm X).cfc (fun x : ℝ => x ^ (p / 2))).mat.trace.re = ∑ i : d, s i ^ p
  rw [hcfc, Matrix.trace_mul_cycle, unitary_conj_mul V, Matrix.one_mul, Matrix.trace_diagonal]
  simp only [Complex.re_sum, Complex.ofReal_re]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Real.rpow_natCast (s i) 2, ← Real.rpow_mul (hs i)]
  congr 1; ring

theorem schattenNorm_nonneg {p : ℝ} (X : Matrix d d ℂ) :
    0 ≤ schattenNorm p X := by
  obtain ⟨U, V, s, hs, hX⟩ := svd_exists X
  rw [schattenNorm_eq_sum_rpow_of_svd hs hX]
  exact Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hs i) p) _

theorem schattenNorm_zero {p : ℝ} (hp : 0 < p) :
    schattenNorm p (0 : Matrix d d ℂ) = 0 := by
  have h0 : (0 : Matrix d d ℂ) = (1 : Matrix.unitaryGroup d ℂ).val *
      Matrix.diagonal (fun _ : d => ((0 : ℝ) : ℂ)) * (1 : Matrix.unitaryGroup d ℂ).valᴴ := by
    simp
  rw [schattenNorm_eq_sum_rpow_of_svd (fun _ => le_rfl) h0]
  simp only [Real.zero_rpow hp.ne', Finset.sum_const_zero]
  exact Real.zero_rpow (one_div_ne_zero hp.ne')

theorem schattenNorm_smul {p : ℝ} (hp : 0 < p) (c : ℂ) (X : Matrix d d ℂ) :
    schattenNorm p (c • X) = ‖c‖ * schattenNorm p X := by
  obtain ⟨U, V, s, hs, hX⟩ := svd_exists X
  by_cases hc : c = 0
  · subst hc; simp [schattenNorm_zero hp]
  · let α : ℂ := c / (‖c‖ : ℂ)
    have hα_norm : ‖α‖ = 1 := by
      simp [α, div_self (norm_ne_zero_iff.mpr hc)]
    have hα_mul : star α * α = 1 := by
      rw [Complex.star_def, Complex.conj_mul', hα_norm]; simp
    have hU'_conj : (α • U.val)ᴴ * (α • U.val) = 1 := by
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hα_mul, one_smul, unitary_conj_mul U]
    let U' : Matrix.unitaryGroup d ℂ := ⟨α • U.val, unitary_mk_of_conj_mul hU'_conj⟩
    have hcX : c • X = U'.val * Matrix.diagonal (fun i => ((‖c‖ * s i : ℝ) : ℂ)) * V.valᴴ := by
      rw [hX]
      ext r j
      simp only [U', Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.conjTranspose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hαc : α * (‖c‖ : ℂ) = c :=
        div_mul_cancel₀ c (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc))
      simp only [Complex.ofReal_mul]
      linear_combination U.val r k * (s k : ℂ) * star (V.val j k) * hαc.symm
    rw [schattenNorm_eq_sum_rpow_of_svd (fun i => mul_nonneg (norm_nonneg c) (hs i)) hcX,
      schattenNorm_eq_sum_rpow_of_svd hs hX]
    have hsum : ∑ i : d, (‖c‖ * s i) ^ p = ‖c‖ ^ p * ∑ i : d, s i ^ p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Real.mul_rpow (norm_nonneg c) (hs i)
    rw [hsum, Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) p)
        (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hs i) p),
      ← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

theorem schattenNorm_eq_zero_iff {p : ℝ} (hp : 0 < p) (X : Matrix d d ℂ) :
    schattenNorm p X = 0 ↔ X = 0 := by
  constructor
  · intro hz
    obtain ⟨U, V, s, hs, hX⟩ := svd_exists X
    rw [schattenNorm_eq_sum_rpow_of_svd hs hX] at hz
    have hsum_nn : 0 ≤ ∑ i : d, s i ^ p := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hs i) p
    have hsum0 : ∑ i : d, s i ^ p = 0 := by
      by_contra hne
      exact (Real.rpow_pos_of_pos (lt_of_le_of_ne hsum_nn (Ne.symm hne)) (1 / p)).ne' hz
    have hs0 : ∀ i, s i = 0 := fun i => by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        Real.rpow_nonneg (hs j) p).mp hsum0 i (Finset.mem_univ i)
      by_contra hsi
      exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (hs i) (Ne.symm hsi)) p).ne' hi
    rw [hX]
    have hd0 : Matrix.diagonal (fun i => (s i : ℂ)) = 0 := by
      ext i j; simp [Matrix.diagonal_apply, hs0]
    rw [hd0, Matrix.mul_zero, Matrix.zero_mul]
  · rintro rfl
    exact schattenNorm_zero hp

theorem schattenNorm_one_eq_traceNorm (X : Matrix d d ℂ) :
    schattenNorm 1 X = X.traceNorm := by
  obtain ⟨U, V, s, hs, hX⟩ := svd_exists X
  rw [schattenNorm_eq_sum_rpow_of_svd hs hX]
  simp only [Real.rpow_one, div_one]
  unfold Matrix.traceNorm
  let S : Matrix d d ℂ := V.val * Matrix.diagonal (fun i => (s i : ℂ)) * V.valᴴ
  have hS_psd : S.PosSemidef := by
    have hd : (Matrix.diagonal (fun i => (s i : ℂ))).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun i => Complex.zero_le_real.mpr (hs i)
    exact hd.mul_mul_conjTranspose_same V.val
  have hS_sq : S * S = Xᴴ * X := by
    have hXX : Xᴴ * X = V.val * Matrix.diagonal (fun i => ((s i * s i : ℝ) : ℂ)) * V.valᴴ := by
      rw [hX, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.diagonal_conjTranspose]
      have hdiag : star (fun i : d => (s i : ℂ)) = fun i : d => (s i : ℂ) := by funext i; simp
      rw [hdiag]
      calc V.val * (Matrix.diagonal (fun i => (s i : ℂ)) * U.valᴴ) *
            (U.val * Matrix.diagonal (fun i => (s i : ℂ)) * V.valᴴ)
        _ = V.val * (Matrix.diagonal (fun i => (s i : ℂ)) *
              ((U.valᴴ * U.val) * Matrix.diagonal (fun i => (s i : ℂ)))) * V.valᴴ := by
            simp only [Matrix.mul_assoc]
        _ = V.val * (Matrix.diagonal (fun i => (s i : ℂ)) * Matrix.diagonal (fun i => (s i : ℂ))) *
              V.valᴴ := by rw [unitary_conj_mul U, Matrix.one_mul]
        _ = V.val * Matrix.diagonal (fun i => ((s i * s i : ℝ) : ℂ)) * V.valᴴ := by
            rw [Matrix.diagonal_mul_diagonal]; congr 2; congr 1; funext i; simp
    rw [hXX]
    calc S * S = V.val * (Matrix.diagonal (fun i => (s i : ℂ)) *
          ((V.valᴴ * V.val) * Matrix.diagonal (fun i => (s i : ℂ)))) * V.valᴴ := by
          simp only [S, Matrix.mul_assoc]
      _ = V.val * (Matrix.diagonal (fun i => (s i : ℂ)) * Matrix.diagonal (fun i => (s i : ℂ))) *
          V.valᴴ := by rw [unitary_conj_mul V, Matrix.one_mul]
      _ = V.val * Matrix.diagonal (fun i => ((s i * s i : ℝ) : ℂ)) * V.valᴴ := by
          rw [Matrix.diagonal_mul_diagonal]; congr 2; congr 1; funext i; simp
  have hsqrt : CFC.sqrt (Xᴴ * X) = S := by
    apply CFC.sqrt_unique
    · exact hS_sq
    · exact hS_psd.nonneg
  rw [hsqrt]
  simp only [S]
  rw [Matrix.trace_mul_cycle, unitary_conj_mul V, Matrix.one_mul, Matrix.trace_diagonal]
  simp

theorem schattenNorm_two_sq (X : Matrix d d ℂ) :
    schattenNorm 2 X ^ 2 = ∑ i : d, ∑ j : d, ‖X i j‖ ^ 2 := by
  unfold schattenNorm
  have h1 : (fun x : ℝ => x ^ ((2 : ℝ) / 2)) = id := by funext x; norm_num
  rw [h1, HermitianMat.cfc_id]
  have htr : (psdSqHerm X).trace = ∑ i : d, ∑ j : d, ‖X i j‖ ^ 2 := by
    change (Xᴴ * X).trace.re = _
    have hm : (Xᴴ * X).trace = ∑ j : d, ∑ i : d, ((‖X i j‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    rw [hm, Finset.sum_comm]
    simp only [Complex.re_sum, Complex.ofReal_re]
  rw [htr, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  norm_num

theorem schattenNorm_posSemidef_eq {Y : Matrix d d ℂ} (hY : Y.PosSemidef) {p : ℝ} :
    schattenNorm p Y =
      ((mkHerm Y hY.isHermitian).cfc (fun x => x ^ p)).trace ^ (1 / p) := by
  have hspec : Y = hY.isHermitian.eigenvectorUnitary.val *
      Matrix.diagonal (fun i => (hY.isHermitian.eigenvalues i : ℂ)) *
      hY.isHermitian.eigenvectorUnitary.valᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hY.isHermitian.spectral_theorem
  rw [schattenNorm_eq_sum_rpow_of_svd (fun i => hY.eigenvalues_nonneg i) hspec,
    HermitianMat.trace_cfc_eq]
  rfl

theorem schattenNorm_one_posSemidef {Y : Matrix d d ℂ} (hY : Y.PosSemidef) :
    schattenNorm 1 Y = Y.trace.re := by
  rw [schattenNorm_posSemidef_eq hY]
  have h1 : (fun x : ℝ => x ^ (1 : ℝ)) = id := by funext x; exact Real.rpow_one x
  rw [h1, HermitianMat.cfc_id, div_one, Real.rpow_one]
  rfl

theorem norm_trace_conjTranspose_mul_le_svd {X Y : Matrix d d ℂ}
    {U_X V_X U_Y V_Y : Matrix.unitaryGroup d ℂ} {s t : d → ℝ}
    (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 ≤ t i)
    (hX : X = U_X.val * Matrix.diagonal (fun i => (s i : ℂ)) * V_X.valᴴ)
    (hY : Y = U_Y.val * Matrix.diagonal (fun i => (t i : ℂ)) * V_Y.valᴴ) :
    ‖(Yᴴ * X).trace‖ ≤
      ∑ i : d, ∑ j : d,
        t i * s j * ((‖(U_Y.valᴴ * U_X.val) i j‖ ^ 2 + ‖(V_Y.valᴴ * V_X.val) i j‖ ^ 2) / 2) := by
  let W₁ : Matrix.unitaryGroup d ℂ := star U_Y * U_X
  let W₂ : Matrix.unitaryGroup d ℂ := star V_Y * V_X
  have hW₁ : W₁.val = U_Y.valᴴ * U_X.val := rfl
  have hW₂ : W₂.val = V_Y.valᴴ * V_X.val := rfl
  have htr : (Yᴴ * X).trace =
      ∑ i : d, ∑ j : d, (t i : ℂ) * (s j : ℂ) * W₁.val i j * star (W₂.val i j) := by
    have hdiag : star (fun i : d => (t i : ℂ)) = fun i : d => (t i : ℂ) := by funext i; simp
    have hY' : Yᴴ = V_Y.val * Matrix.diagonal (fun i => (t i : ℂ)) * U_Y.valᴴ := by
      rw [hY, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.diagonal_conjTranspose, hdiag, Matrix.mul_assoc]
    rw [hY', hX]
    have hcyc : (V_Y.val * Matrix.diagonal (fun i => (t i : ℂ)) * U_Y.valᴴ *
          (U_X.val * Matrix.diagonal (fun i => (s i : ℂ)) * V_X.valᴴ)).trace =
        (Matrix.diagonal (fun i => (t i : ℂ)) * W₁.val *
          Matrix.diagonal (fun i => (s i : ℂ)) * W₂.valᴴ).trace := by
      have hassoc : V_Y.val * Matrix.diagonal (fun i => (t i : ℂ)) * U_Y.valᴴ *
            (U_X.val * Matrix.diagonal (fun i => (s i : ℂ)) * V_X.valᴴ) =
          V_Y.val * (Matrix.diagonal (fun i => (t i : ℂ)) * (U_Y.valᴴ * U_X.val) *
            Matrix.diagonal (fun i => (s i : ℂ)) * V_X.valᴴ) := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, Matrix.trace_mul_comm]
      have h2 : Matrix.diagonal (fun i => (t i : ℂ)) * (U_Y.valᴴ * U_X.val) *
            Matrix.diagonal (fun i => (s i : ℂ)) * V_X.valᴴ * V_Y.val =
          Matrix.diagonal (fun i => (t i : ℂ)) * W₁.val *
            Matrix.diagonal (fun i => (s i : ℂ)) * W₂.valᴴ := by
        have hW₂' : W₂.valᴴ = V_X.valᴴ * V_Y.val := by
          rw [hW₂, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        rw [hW₁, hW₂']; simp only [Matrix.mul_assoc]
      rw [h2]
    rw [hcyc]
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply]
    ring
  rw [htr]
  calc ‖∑ i : d, ∑ j : d, (t i : ℂ) * (s j : ℂ) * W₁.val i j * star (W₂.val i j)‖
    _ ≤ ∑ i : d, ‖∑ j : d, (t i : ℂ) * (s j : ℂ) * W₁.val i j * star (W₂.val i j)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i : d, ∑ j : d, ‖(t i : ℂ) * (s j : ℂ) * W₁.val i j * star (W₂.val i j)‖ :=
        Finset.sum_le_sum fun i _ => norm_sum_le _ _
    _ ≤ ∑ i : d, ∑ j : d, t i * s j * ((‖W₁.val i j‖ ^ 2 + ‖W₂.val i j‖ ^ 2) / 2) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ht i),
          abs_of_nonneg (hs j), norm_star]
        have hts : 0 ≤ t i * s j := mul_nonneg (ht i) (hs j)
        have ham : ‖W₁.val i j‖ * ‖W₂.val i j‖ ≤ (‖W₁.val i j‖ ^ 2 + ‖W₂.val i j‖ ^ 2) / 2 := by
          nlinarith [sq_nonneg (‖W₁.val i j‖ - ‖W₂.val i j‖)]
        rw [mul_assoc (t i * s j)]
        exact mul_le_mul_of_nonneg_left ham hts

theorem norm_trace_conjTranspose_mul_le_holder {X Y : Matrix d d ℂ}
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1) :
    ‖(Yᴴ * X).trace‖ ≤ schattenNorm p X * schattenNorm q Y := by
  obtain ⟨U_X, V_X, s, hs, hX⟩ := svd_exists X
  obtain ⟨U_Y, V_Y, t, ht, hY⟩ := svd_exists Y
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  let W₁ : Matrix.unitaryGroup d ℂ := star U_Y * U_X
  let W₂ : Matrix.unitaryGroup d ℂ := star V_Y * V_X
  let w : d → d → ℝ := fun i j => (‖W₁.val i j‖ ^ 2 + ‖W₂.val i j‖ ^ 2) / 2
  have hw_nn : ∀ i j, 0 ≤ w i j := fun i j => by positivity
  have hw_row : ∀ i, ∑ j : d, w i j = 1 := fun i => by
    simp only [w, ← Finset.sum_div, Finset.sum_add_distrib, unitary_row_norm_sq W₁ i,
      unitary_row_norm_sq W₂ i]
    norm_num
  have hw_col : ∀ j, ∑ i : d, w i j = 1 := fun j => by
    simp only [w, ← Finset.sum_div, Finset.sum_add_distrib, unitary_col_norm_sq W₁ j,
      unitary_col_norm_sq W₂ j]
    norm_num
  have hbase : ‖(Yᴴ * X).trace‖ ≤ ∑ i : d, ∑ j : d, t i * s j * w i j :=
    norm_trace_conjTranspose_mul_le_svd hs ht hX hY
  rw [schattenNorm_eq_sum_rpow_of_svd hs hX, schattenNorm_eq_sum_rpow_of_svd ht hY]
  set A : ℝ := (∑ j : d, s j ^ p) ^ (1 / p)
  set B : ℝ := (∑ i : d, t i ^ q) ^ (1 / q)
  have hA_nn : 0 ≤ A := Real.rpow_nonneg (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hs j) p) _
  have hB_nn : 0 ≤ B := Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ht i) q) _
  by_cases hA0 : A = 0
  · have hsum0 : ∑ j : d, s j ^ p = 0 := by
      by_contra hne
      have hpos : 0 < ∑ j : d, s j ^ p :=
        lt_of_le_of_ne (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hs j) p) (Ne.symm hne)
      exact (Real.rpow_pos_of_pos hpos (1 / p)).ne' hA0
    have hs0 : ∀ j, s j = 0 := fun j => by
      have hj := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
        Real.rpow_nonneg (hs k) p).mp hsum0 j (Finset.mem_univ j)
      by_contra hne
      exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (hs j) (Ne.symm hne)) p).ne' hj
    have hz : ∑ i : d, ∑ j : d, t i * s j * w i j = 0 := by simp [hs0]
    rw [hA0, zero_mul]; linarith
  · by_cases hB0 : B = 0
    · have hsum0 : ∑ i : d, t i ^ q = 0 := by
        by_contra hne
        have hpos : 0 < ∑ i : d, t i ^ q :=
          lt_of_le_of_ne (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ht i) q) (Ne.symm hne)
        exact (Real.rpow_pos_of_pos hpos (1 / q)).ne' hB0
      have ht0 : ∀ i, t i = 0 := fun i => by
        have hi := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
          Real.rpow_nonneg (ht k) q).mp hsum0 i (Finset.mem_univ i)
        by_contra hne
        exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (ht i) (Ne.symm hne)) q).ne' hi
      have hz : ∑ i : d, ∑ j : d, t i * s j * w i j = 0 := by simp [ht0]
      rw [hB0, mul_zero]; linarith
    · have hApos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have hBpos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
      have hAp : A ^ p = ∑ j : d, s j ^ p := by
        rw [← Real.rpow_mul (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hs j) p),
          one_div_mul_cancel hp0.ne', Real.rpow_one]
      have hBq : B ^ q = ∑ i : d, t i ^ q := by
        rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ht i) q),
          one_div_mul_cancel hq0.ne', Real.rpow_one]
      have hpt : ∀ i j, t i / B * (s j / A) ≤
          (1 / p) * (s j / A) ^ p + (1 / q) * (t i / B) ^ q := fun i j => by
        have h1 : 0 ≤ (s j / A) ^ p := Real.rpow_nonneg (div_nonneg (hs j) hApos.le) p
        have h2 : 0 ≤ (t i / B) ^ q := Real.rpow_nonneg (div_nonneg (ht i) hBpos.le) q
        have hgm := Real.geom_mean_le_arith_mean2_weighted (div_nonneg zero_le_one hp0.le)
          (div_nonneg zero_le_one hq0.le) h1 h2 hpq
        rw [← Real.rpow_mul (div_nonneg (hs j) hApos.le), mul_one_div_cancel hp0.ne', Real.rpow_one,
          ← Real.rpow_mul (div_nonneg (ht i) hBpos.le), mul_one_div_cancel hq0.ne', Real.rpow_one] at hgm
        linarith
      have hsum_le : ∑ i : d, ∑ j : d, w i j * (t i / B * (s j / A)) ≤ 1 := by
        calc ∑ i : d, ∑ j : d, w i j * (t i / B * (s j / A))
          _ ≤ ∑ i : d, ∑ j : d, w i j * ((1 / p) * (s j / A) ^ p + (1 / q) * (t i / B) ^ q) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_left (hpt i j) (hw_nn i j)
          _ = (1 / p) * (∑ j : d, (∑ i : d, w i j) * (s j / A) ^ p) +
              (1 / q) * (∑ i : d, (∑ j : d, w i j) * (t i / B) ^ q) := by
              simp only [mul_add, Finset.sum_add_distrib]
              congr 1
              · rw [Finset.sum_comm, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun i _ => by ring
              · rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ => by ring
          _ = (1 / p) * ((∑ j : d, s j ^ p) / A ^ p) + (1 / q) * ((∑ i : d, t i ^ q) / B ^ q) := by
              simp only [hw_col, hw_row, one_mul]
              congr 2
              · rw [Finset.sum_div]
                exact Finset.sum_congr rfl fun j _ => Real.div_rpow (hs j) hApos.le p
              · rw [Finset.sum_div]
                exact Finset.sum_congr rfl fun i _ => Real.div_rpow (ht i) hBpos.le q
          _ = 1 := by
              rw [← hAp, ← hBq, div_self (Real.rpow_pos_of_pos hApos p).ne',
                div_self (Real.rpow_pos_of_pos hBpos q).ne', mul_one, mul_one, hpq]
      have hmul := mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hApos.le hBpos.le)
      have hrew : A * B * ∑ i : d, ∑ j : d, w i j * (t i / B * (s j / A)) =
          ∑ i : d, ∑ j : d, t i * s j * w i j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        field_simp [hApos.ne', hBpos.ne']
      rw [hrew, mul_one] at hmul
      exact hbase.trans hmul

theorem norm_trace_conjTranspose_mul_le_two (X Y : Matrix d d ℂ) :
    ‖(Yᴴ * X).trace‖ ≤ schattenNorm 2 X * schattenNorm 2 Y :=
  norm_trace_conjTranspose_mul_le_holder (p := 2) (q := 2) (by norm_num) (by norm_num) (by norm_num)

theorem norm_trace_conjTranspose_mul_le_one_of_svd_le {X Y : Matrix d d ℂ}
    {U_Y V_Y : Matrix.unitaryGroup d ℂ} {t : d → ℝ} {M : ℝ}
    (ht : ∀ i, 0 ≤ t i) (hM : ∀ i, t i ≤ M)
    (hY : Y = U_Y.val * Matrix.diagonal (fun i => (t i : ℂ)) * V_Y.valᴴ) :
    ‖(Yᴴ * X).trace‖ ≤ M * schattenNorm 1 X := by
  obtain ⟨U_X, V_X, s, hs, hX⟩ := svd_exists X
  let W₁ : Matrix.unitaryGroup d ℂ := star U_Y * U_X
  let W₂ : Matrix.unitaryGroup d ℂ := star V_Y * V_X
  let w : d → d → ℝ := fun i j => (‖W₁.val i j‖ ^ 2 + ‖W₂.val i j‖ ^ 2) / 2
  have hw_nn : ∀ i j, 0 ≤ w i j := fun i j => by positivity
  have hw_col : ∀ j, ∑ i : d, w i j = 1 := fun j => by
    simp only [w, ← Finset.sum_div, Finset.sum_add_distrib, unitary_col_norm_sq W₁ j,
      unitary_col_norm_sq W₂ j]
    norm_num
  have hbase : ‖(Yᴴ * X).trace‖ ≤ ∑ i : d, ∑ j : d, t i * s j * w i j :=
    norm_trace_conjTranspose_mul_le_svd hs ht hX hY
  rw [schattenNorm_eq_sum_rpow_of_svd hs hX]
  simp only [Real.rpow_one, div_one]
  calc ‖(Yᴴ * X).trace‖
    _ ≤ ∑ i : d, ∑ j : d, t i * s j * w i j := hbase
    _ ≤ ∑ i : d, ∑ j : d, M * s j * w i j :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hM i) (hs j)) (hw_nn i j)
    _ = M * ∑ j : d, s j * (∑ i : d, w i j) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = M * ∑ j : d, s j := by simp [hw_col]

theorem norm_trace_unitary_mul_le_schattenNorm_one (U : Matrix.unitaryGroup d ℂ)
    (X : Matrix d d ℂ) : ‖(U.valᴴ * X).trace‖ ≤ schattenNorm 1 X := by
  have hU : U.val = U.val * Matrix.diagonal (fun _ : d => ((1 : ℝ) : ℂ)) *
      (1 : Matrix.unitaryGroup d ℂ).valᴴ := by simp
  simpa using norm_trace_conjTranspose_mul_le_one_of_svd_le (X := X) (Y := U.val)
    (U_Y := U) (V_Y := 1) (t := fun _ => 1) (M := 1) (fun _ => zero_le_one)
    (fun _ => le_rfl) hU

theorem exists_unitary_trace_eq_schattenNorm_one (X : Matrix d d ℂ) :
    ∃ U : Matrix.unitaryGroup d ℂ, (U.valᴴ * X).trace = (schattenNorm 1 X : ℂ) := by
  obtain ⟨U_X, V_X, s, hs, hX⟩ := svd_exists X
  refine ⟨U_X * star V_X, ?_⟩
  rw [schattenNorm_eq_sum_rpow_of_svd hs hX]
  simp only [Real.rpow_one, div_one, hX]
  have hU : (U_X * star V_X).valᴴ = V_X.val * U_X.valᴴ := by
    change (U_X.val * V_X.valᴴ)ᴴ = V_X.val * U_X.valᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [hU]
  calc (V_X.val * U_X.valᴴ * (U_X.val * Matrix.diagonal (fun i => (s i : ℂ)) * V_X.valᴴ)).trace
    _ = (V_X.val * ((U_X.valᴴ * U_X.val) * Matrix.diagonal (fun i => (s i : ℂ))) * V_X.valᴴ).trace := by
        congr 1; simp only [Matrix.mul_assoc]
    _ = (V_X.val * Matrix.diagonal (fun i => (s i : ℂ)) * V_X.valᴴ).trace := by
        rw [unitary_conj_mul U_X, Matrix.one_mul]
    _ = (Matrix.diagonal (fun i => (s i : ℂ))).trace := by
        rw [Matrix.trace_mul_cycle, unitary_conj_mul V_X, Matrix.one_mul]
    _ = ((∑ i : d, s i : ℝ) : ℂ) := by
        rw [Matrix.trace_diagonal, Complex.ofReal_sum]

theorem schattenNorm_one_add_le (X Y : Matrix d d ℂ) :
    schattenNorm 1 (X + Y) ≤ schattenNorm 1 X + schattenNorm 1 Y := by
  obtain ⟨U, hU⟩ := exists_unitary_trace_eq_schattenNorm_one (X + Y)
  have h1 : schattenNorm 1 (X + Y) = ‖(U.valᴴ * (X + Y)).trace‖ := by
    rw [hU, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (schattenNorm_nonneg _)]
  rw [h1, Matrix.mul_add, Matrix.trace_add]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_trace_unitary_mul_le_schattenNorm_one U X)
    (norm_trace_unitary_mul_le_schattenNorm_one U Y))

theorem schattenNorm_one_sum_le {ι : Type*} (s : Finset ι) (f : ι → Matrix d d ℂ) :
    schattenNorm 1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, schattenNorm 1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [schattenNorm_zero zero_lt_one]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (schattenNorm_one_add_le (f a) (∑ i ∈ s, f i)).trans (by linarith)

theorem trDistance_triangle (ρ σ τ : MState d) :
    TrDistance ρ τ ≤ TrDistance ρ σ + TrDistance σ τ := by
  unfold TrDistance
  rw [← schattenNorm_one_eq_traceNorm, ← schattenNorm_one_eq_traceNorm,
    ← schattenNorm_one_eq_traceNorm]
  have hsub : ρ.m - τ.m = (ρ.m - σ.m) + (σ.m - τ.m) := by abel
  rw [hsub]
  linarith [schattenNorm_one_add_le (ρ.m - σ.m) (σ.m - τ.m)]

end SchattenAndSVD

section NormalAndChannels

def IsNormalMat {d : Type*} [Fintype d] (X : Matrix d d ℂ) : Prop :=
  X * Xᴴ = Xᴴ * X

def IsCQMat {A E : Type*} (X : Matrix (A × E) (A × E) ℂ) : Prop :=
  ∀ (a a' : A) (e e' : E), a ≠ a' → X (a, e) (a', e') = 0

def SupportedOnMat {d : Type*} [Fintype d] (ρ τ : Matrix d d ℂ) : Prop :=
  LinearMap.range ρ.mulVecLin ≤ LinearMap.range τ.mulVecLin

def genPowHerm {d : Type*} [Fintype d] [DecidableEq d] (s : ℝ) (σ : HermitianMat d ℂ) :
    HermitianMat d ℂ :=
  σ.cfc (fun x : ℝ => if x = 0 then 0 else x ^ s)

def genPowMat {d : Type*} [Fintype d] [DecidableEq d] (s : ℝ) (σ : Matrix d d ℂ) :
    Matrix d d ℂ :=
  letI := Classical.propDecidable σ.IsHermitian
  if h : σ.IsHermitian then (genPowHerm s (mkHerm σ h)).mat else 0

def tensorIdMap {A C E : Type*} (N : Matrix A A ℂ →ₗ[ℂ] Matrix C C ℂ)
    (X : Matrix (A × E) (A × E) ℂ) : Matrix (C × E) (C × E) ℂ :=
  fun ce ce' => N (fun a a' => X (a, ce.2) (a', ce'.2)) ce.1 ce'.1

def tensorIdLin {A C E : Type*} (N : Matrix A A ℂ →ₗ[ℂ] Matrix C C ℂ) :
    Matrix (A × E) (A × E) ℂ →ₗ[ℂ] Matrix (C × E) (C × E) ℂ where
  toFun := tensorIdMap N
  map_add' X Y := by
    ext ⟨c, e⟩ ⟨c', e'⟩
    let X' : Matrix A A ℂ := fun a a' => X (a, e) (a', e')
    let Y' : Matrix A A ℂ := fun a a' => Y (a, e) (a', e')
    have hadd : (fun a a' => (X + Y) (a, e) (a', e')) = X' + Y' := rfl
    change N (fun a a' => (X + Y) (a, e) (a', e')) c c' = N X' c c' + N Y' c c'
    rw [hadd, map_add]; rfl
  map_smul' r X := by
    ext ⟨c, e⟩ ⟨c', e'⟩
    let X' : Matrix A A ℂ := fun a a' => X (a, e) (a', e')
    have hsm : (fun a a' => (r • X) (a, e) (a', e')) = r • X' := rfl
    change N (fun a a' => (r • X) (a, e) (a', e')) c c' = r * N X' c c'
    rw [hsm, map_smul]; rfl

def IsCompletelyPositiveMap {A B : Type*} [Fintype A] [Fintype B]
    (N : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Prop :=
  ∀ (k : ℕ) (X : Matrix (A × Fin k) (A × Fin k) ℂ),
    X.PosSemidef → (tensorIdMap N X).PosSemidef

def IsTraceNonincreasingMap {A B : Type*} [Fintype A] [Fintype B]
    (N : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Prop :=
  ∀ X : Matrix A A ℂ, X.PosSemidef → (N X).trace.re ≤ X.trace.re

def IsTracePreservingMap {A B : Type*} [Fintype A] [Fintype B]
    (N : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Prop :=
  ∀ X : Matrix A A ℂ, (N X).trace = X.trace

def IsChannelMap {A B : Type*} [Fintype A] [Fintype B]
    (N : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Prop :=
  IsCompletelyPositiveMap N ∧ IsTracePreservingMap N

def hashChannelMap {A C : Type*} [Fintype A] [DecidableEq C] (f : A → C) :
    Matrix A A ℂ →ₗ[ℂ] Matrix C C ℂ where
  toFun θ := ∑ a : A, θ a a • Matrix.single (f a) (f a) (1 : ℂ)
  map_add' θ θ' := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c θ := by simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

def unifChannelMap (A C : Type*) [Fintype A] [Fintype C] [DecidableEq C] :
    Matrix A A ℂ →ₗ[ℂ] Matrix C C ℂ :=
  (Matrix.traceLinearMap A ℂ ℂ).smulRight (((Fintype.card C : ℂ))⁻¹ • (1 : Matrix C C ℂ))

private theorem subtype_apply_heq {d : Type*} {α : d → ℝ}
    {F : ∀ r : ℝ, Matrix {i : d // α i = r} {i : d // α i = r} ℂ}
    {r₁ r₂ : ℝ} (hr : r₁ = r₂) (p₁ : {i : d // α i = r₁}) (q₁ : {i : d // α i = r₁})
    (p₂ : {i : d // α i = r₂}) (q₂ : {i : d // α i = r₂})
    (hp : p₁.1 = p₂.1) (hq : q₁.1 = q₂.1) :
    F r₁ p₁ q₁ = F r₂ p₂ q₂ := by
  subst hr
  have hp' : p₁ = p₂ := Subtype.ext hp
  have hq' : q₁ = q₂ := Subtype.ext hq
  rw [hp', hq']

theorem normal_spectral_decomp {d : Type*} [Fintype d] [DecidableEq d]
    {M : Matrix d d ℂ} (hM : IsNormalMat M) :
    ∃ (U : Matrix.unitaryGroup d ℂ) (μ : d → ℂ),
      M = U.val * Matrix.diagonal μ * U.valᴴ := by
  classical
  let H₁ : Matrix d d ℂ := (2 : ℂ)⁻¹ • (M + Mᴴ)
  let H₂ : Matrix d d ℂ := (-(Complex.I / 2)) • (M - Mᴴ)
  have hH₁ : H₁.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, add_comm]
    simp [H₁]
  have hH₂ : H₂.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose]
    ext i j
    simp only [H₂, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, star_neg, star_div₀,
      Complex.star_def, Complex.conj_I, star_ofNat]
    ring
  have hM_eq : M = H₁ + Complex.I • H₂ := by
    ext i j
    simp only [H₁, H₂, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (M i j - Mᴴ i j) / 2 * hI
  have hcomm : H₁ * H₂ = H₂ * H₁ := by
    have h1 : (M + Mᴴ) * (M - Mᴴ) = (M - Mᴴ) * (M + Mᴴ) := by
      rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add,
        Matrix.mul_add, hM]
      abel
    simp only [H₁, H₂, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h1, mul_comm]
  let U₁ := hH₁.eigenvectorUnitary
  let α : d → ℝ := hH₁.eigenvalues
  have hH₁_spec : H₁ = U₁.val * Matrix.diagonal (fun i => (α i : ℂ)) * U₁.valᴴ := by
    simpa [U₁, α, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hH₁.spectral_theorem
  let K : Matrix d d ℂ := U₁.valᴴ * H₂ * U₁.val
  have hK_herm : K.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hH₂.eq, ← Matrix.mul_assoc]
  have hK_comm : Matrix.diagonal (fun i => (α i : ℂ)) * K = K * Matrix.diagonal (fun i => (α i : ℂ)) := by
    have hD : Matrix.diagonal (fun i => (α i : ℂ)) = U₁.valᴴ * H₁ * U₁.val := by
      rw [hH₁_spec]
      calc Matrix.diagonal (fun i => (α i : ℂ))
        _ = (U₁.valᴴ * U₁.val) * Matrix.diagonal (fun i => (α i : ℂ)) * (U₁.valᴴ * U₁.val) := by
            rw [unitary_conj_mul U₁, Matrix.one_mul, Matrix.mul_one]
        _ = U₁.valᴴ * (U₁.val * Matrix.diagonal (fun i => (α i : ℂ)) * U₁.valᴴ) * U₁.val := by
            simp only [Matrix.mul_assoc]
    rw [hD]
    calc (U₁.valᴴ * H₁ * U₁.val) * (U₁.valᴴ * H₂ * U₁.val)
      _ = U₁.valᴴ * H₁ * (U₁.val * U₁.valᴴ) * H₂ * U₁.val := by simp only [Matrix.mul_assoc]
      _ = U₁.valᴴ * (H₁ * H₂) * U₁.val := by
          rw [unitary_mul_conj U₁, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U₁.valᴴ * (H₂ * H₁) * U₁.val := by rw [hcomm]
      _ = U₁.valᴴ * H₂ * (U₁.val * U₁.valᴴ) * H₁ * U₁.val := by
          rw [unitary_mul_conj U₁, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (U₁.valᴴ * H₂ * U₁.val) * (U₁.valᴴ * H₁ * U₁.val) := by simp only [Matrix.mul_assoc]
  have hK_block : ∀ i j : d, α i ≠ α j → K i j = 0 := by
    intro i j hne
    have hij := congrFun₂ hK_comm i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
    have hdiff : ((α i : ℂ) - (α j : ℂ)) * K i j = 0 := by linear_combination hij
    have hneC : (α i : ℂ) - (α j : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
    exact (mul_eq_zero.mp hdiff).resolve_left hneC
  let B (r : ℝ) : Matrix {i : d // α i = r} {i : d // α i = r} ℂ := fun p q => K p.1 q.1
  have hB_herm : ∀ r : ℝ, (B r).IsHermitian := fun r => by
    ext p q
    simp only [B]
    have h := congrFun₂ hK_herm.eq p.1 q.1
    exact h
  let Wb (r : ℝ) := (hB_herm r).eigenvectorUnitary
  let βb (r : ℝ) := (hB_herm r).eigenvalues
  let Wmat : Matrix d d ℂ := Matrix.of fun i j =>
    if h : α i = α j then (Wb (α i)).val ⟨i, rfl⟩ ⟨j, h.symm⟩ else 0
  have hW_star_mul : Wmatᴴ * Wmat = 1 := by
    ext i j
    simp only [Wmat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hij : α i = α j
    · have hterm : ∀ k : d,
          star (if h : α k = α i then (Wb (α k)).val ⟨k, rfl⟩ ⟨i, h.symm⟩ else 0) *
            (if h : α k = α j then (Wb (α k)).val ⟨k, rfl⟩ ⟨j, h.symm⟩ else 0) =
          if hk : α k = α i then
            star ((Wb (α i)).val ⟨k, hk⟩ ⟨i, rfl⟩) * (Wb (α i)).val ⟨k, hk⟩ ⟨j, hij.symm⟩
          else 0 := fun k => by
        by_cases hk : α k = α i
        · have hk' : α k = α j := hk.trans hij
          simp only [dif_pos hk, dif_pos hk']
          congr 1
          · congr 1
            exact subtype_apply_heq (F := fun r => (Wb r).val) hk ⟨k, rfl⟩ ⟨i, hk.symm⟩ ⟨k, hk⟩ ⟨i, rfl⟩ rfl rfl
          · exact subtype_apply_heq (F := fun r => (Wb r).val) hk ⟨k, rfl⟩ ⟨j, hk'.symm⟩ ⟨k, hk⟩ ⟨j, hij.symm⟩ rfl rfl
        · have hk' : α k ≠ α j := fun h => hk (h.trans hij.symm)
          simp [dif_neg hk, dif_neg hk']
      simp_rw [hterm]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : d => α k = α i)]
      have h0 : ∑ k ∈ Finset.univ.filter (fun k : d => ¬ α k = α i),
          (if hk : α k = α i then
            star ((Wb (α i)).val ⟨k, hk⟩ ⟨i, rfl⟩) * (Wb (α i)).val ⟨k, hk⟩ ⟨j, hij.symm⟩
          else 0) = 0 :=
        Finset.sum_eq_zero fun k hk => by simp [(Finset.mem_filter.mp hk).2]
      rw [h0, add_zero]
      have hsub : ∑ k ∈ Finset.univ.filter (fun k : d => α k = α i),
          (if hk : α k = α i then
            star ((Wb (α i)).val ⟨k, hk⟩ ⟨i, rfl⟩) * (Wb (α i)).val ⟨k, hk⟩ ⟨j, hij.symm⟩
          else 0) =
        ∑ x : {k : d // α k = α i},
          star ((Wb (α i)).val x ⟨i, rfl⟩) * (Wb (α i)).val x ⟨j, hij.symm⟩ := by
        refine Finset.sum_bij (fun k hk => ⟨k, (Finset.mem_filter.mp hk).2⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun x _ => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, Subtype.ext rfl⟩)
          (fun k hk => by simp [(Finset.mem_filter.mp hk).2])
      rw [hsub]
      have hmul : (∑ x : {k : d // α k = α i},
            star ((Wb (α i)).val x ⟨i, rfl⟩) * (Wb (α i)).val x ⟨j, hij.symm⟩) =
          ((Wb (α i)).valᴴ * (Wb (α i)).val) ⟨i, rfl⟩ ⟨j, hij.symm⟩ := by
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [hmul, unitary_conj_mul (Wb (α i)), Matrix.one_apply]
      by_cases h : i = j <;> simp [h]
    · have hne : i ≠ j := fun h => hij (congrArg α h)
      rw [if_neg hne]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : α k = α i
      · have hk' : α k ≠ α j := fun h => hij (hk.symm.trans h)
        simp [dif_pos hk, dif_neg hk']
      · simp [dif_neg hk]
  let W : Matrix.unitaryGroup d ℂ := ⟨Wmat, unitary_mk_of_conj_mul hW_star_mul⟩
  have hW_comm_α : W.valᴴ * Matrix.diagonal (fun i => (α i : ℂ)) * W.val =
      Matrix.diagonal (fun i => (α i : ℂ)) := by
    have hc : Matrix.diagonal (fun i => (α i : ℂ)) * W.val =
        W.val * Matrix.diagonal (fun i => (α i : ℂ)) := by
      ext i j
      simp only [W, Wmat, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
      by_cases h : α i = α j
      · simp [h, mul_comm]
      · simp [h]
    rw [Matrix.mul_assoc, hc, ← Matrix.mul_assoc, unitary_conj_mul W, Matrix.one_mul]
  let β : d → ℝ := fun i => βb (α i) ⟨i, rfl⟩
  have hW_diag_K : W.valᴴ * K * W.val = Matrix.diagonal (fun i => (β i : ℂ)) := by
    have hKW : K * W.val = W.val * Matrix.diagonal (fun i => (β i : ℂ)) := by
      ext i j
      rw [Matrix.mul_diagonal]
      simp only [W, Wmat, Matrix.mul_apply, Matrix.of_apply]
      by_cases hij : α i = α j
      · have hterm : ∀ k : d,
            K i k * (if h : α k = α j then (Wb (α k)).val ⟨k, rfl⟩ ⟨j, h.symm⟩ else 0) =
            if hk : α k = α i then
              B (α i) ⟨i, rfl⟩ ⟨k, hk⟩ * (Wb (α i)).val ⟨k, hk⟩ ⟨j, hij.symm⟩
            else 0 := fun k => by
          by_cases hk : α k = α i
          · have hk' : α k = α j := hk.trans hij
            simp only [dif_pos hk, dif_pos hk', B]
            congr 1
            exact subtype_apply_heq (F := fun r => (Wb r).val) hk ⟨k, rfl⟩ ⟨j, hk'.symm⟩ ⟨k, hk⟩ ⟨j, hij.symm⟩ rfl rfl
          · have hk' : α k ≠ α j := fun h => hk (h.trans hij.symm)
            simp [dif_neg hk, dif_neg hk']
        simp_rw [hterm]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : d => α k = α i)]
        have h0 : ∑ k ∈ Finset.univ.filter (fun k : d => ¬ α k = α i),
            (if hk : α k = α i then
              B (α i) ⟨i, rfl⟩ ⟨k, hk⟩ * (Wb (α i)).val ⟨k, hk⟩ ⟨j, hij.symm⟩
            else 0) = 0 :=
          Finset.sum_eq_zero fun k hk => by simp [(Finset.mem_filter.mp hk).2]
        rw [h0, add_zero]
        have hsub : ∑ k ∈ Finset.univ.filter (fun k : d => α k = α i),
            (if hk : α k = α i then
              B (α i) ⟨i, rfl⟩ ⟨k, hk⟩ * (Wb (α i)).val ⟨k, hk⟩ ⟨j, hij.symm⟩
            else 0) =
          (B (α i) * (Wb (α i)).val) ⟨i, rfl⟩ ⟨j, hij.symm⟩ := by
          simp only [Matrix.mul_apply]
          refine Finset.sum_bij (fun k hk => ⟨k, (Finset.mem_filter.mp hk).2⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun x _ => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, Subtype.ext rfl⟩)
            (fun k hk => by simp [(Finset.mem_filter.mp hk).2])
        rw [hsub]
        have hspecB : B (α i) * (Wb (α i)).val =
            (Wb (α i)).val * Matrix.diagonal (fun p => (βb (α i) p : ℂ)) := by
          have hs : B (α i) = (Wb (α i)).val *
              Matrix.diagonal (fun p => (βb (α i) p : ℂ)) * (Wb (α i)).valᴴ := by
            simpa [Wb, βb, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
              Function.comp_def] using (hB_herm (α i)).spectral_theorem
          calc B (α i) * (Wb (α i)).val
            _ = (Wb (α i)).val * Matrix.diagonal (fun p => (βb (α i) p : ℂ)) *
                  ((Wb (α i)).valᴴ * (Wb (α i)).val) := by
                conv_lhs => rw [hs]
                simp only [Matrix.mul_assoc]
            _ = (Wb (α i)).val * Matrix.diagonal (fun p => (βb (α i) p : ℂ)) := by
                rw [unitary_conj_mul (Wb (α i)), Matrix.mul_one]
        rw [hspecB, Matrix.mul_diagonal, dif_pos hij]
        congr 1
        have hβ_eq : βb (α i) ⟨j, hij.symm⟩ = βb (α j) ⟨j, rfl⟩ := by
          have hgen : ∀ (r₁ r₂ : ℝ) (hr : r₁ = r₂) (p₁ : {x : d // α x = r₁})
              (p₂ : {x : d // α x = r₂}), p₁.1 = p₂.1 → βb r₁ p₁ = βb r₂ p₂ := by
            intro r₁ r₂ hr p₁ p₂ hp; subst hr; rw [Subtype.ext hp]
          exact hgen (α i) (α j) hij ⟨j, hij.symm⟩ ⟨j, rfl⟩ rfl
        exact congrArg Complex.ofReal hβ_eq
      · rw [dif_neg hij, zero_mul]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : α k = α j
        · have hik : α i ≠ α k := fun h => hij (h.trans hk)
          rw [hK_block i k hik, zero_mul]
        · simp [dif_neg hk]
    rw [Matrix.mul_assoc, hKW, ← Matrix.mul_assoc, unitary_conj_mul W, Matrix.one_mul]
  let U : Matrix.unitaryGroup d ℂ := U₁ * W
  let μ : d → ℂ := fun i => (α i : ℂ) + Complex.I * (β i : ℂ)
  refine ⟨U, μ, ?_⟩
  have hUMU : U.valᴴ * M * U.val = Matrix.diagonal μ := by
    have hUval : U.val = U₁.val * W.val := rfl
    have hUstar : U.valᴴ = W.valᴴ * U₁.valᴴ := by rw [hUval, Matrix.conjTranspose_mul]
    rw [hUstar, hUval, hM_eq, Matrix.mul_add, Matrix.add_mul]
    have hsm : W.valᴴ * U₁.valᴴ * (Complex.I • H₂) * (U₁.val * W.val) =
        Complex.I • (W.valᴴ * U₁.valᴴ * H₂ * (U₁.val * W.val)) := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [hsm]
    have h1 : W.valᴴ * U₁.valᴴ * H₁ * (U₁.val * W.val) = Matrix.diagonal (fun i => (α i : ℂ)) := by
      have ha : W.valᴴ * U₁.valᴴ * H₁ * (U₁.val * W.val) =
          W.valᴴ * (U₁.valᴴ * H₁ * U₁.val) * W.val := by simp only [Matrix.mul_assoc]
      have hb : U₁.valᴴ * H₁ * U₁.val = Matrix.diagonal (fun i => (α i : ℂ)) := by
        rw [hH₁_spec]
        calc U₁.valᴴ * (U₁.val * Matrix.diagonal (fun i => (α i : ℂ)) * U₁.valᴴ) * U₁.val
          _ = (U₁.valᴴ * U₁.val) * Matrix.diagonal (fun i => (α i : ℂ)) * (U₁.valᴴ * U₁.val) := by
              simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun i => (α i : ℂ)) := by
              rw [unitary_conj_mul U₁, Matrix.one_mul, Matrix.mul_one]
      rw [ha, hb, hW_comm_α]
    have h2 : W.valᴴ * U₁.valᴴ * H₂ * (U₁.val * W.val) = Matrix.diagonal (fun i => (β i : ℂ)) := by
      have ha : W.valᴴ * U₁.valᴴ * H₂ * (U₁.val * W.val) = W.valᴴ * K * W.val := by
        simp only [K, Matrix.mul_assoc]
      rw [ha, hW_diag_K]
    rw [h1, h2]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, μ]
    split_ifs <;> simp
  calc M = (U.val * U.valᴴ) * M * (U.val * U.valᴴ) := by
        rw [unitary_mul_conj U, Matrix.one_mul, Matrix.mul_one]
    _ = U.val * (U.valᴴ * M * U.val) * U.valᴴ := by simp only [Matrix.mul_assoc]
    _ = U.val * Matrix.diagonal μ * U.valᴴ := by rw [hUMU]

theorem pos_of_isCompletelyPositiveMap {A B : Type*} [Fintype A] [Fintype B]
    {N : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hCP : IsCompletelyPositiveMap N)
    {X : Matrix A A ℂ} (hX : X.PosSemidef) : (N X).PosSemidef := by
  let f : A × Fin 1 → A := Prod.fst
  have hX1 : (X.submatrix f f).PosSemidef := hX.submatrix f
  have hY1 : (tensorIdMap N (X.submatrix f f)).PosSemidef := hCP 1 _ hX1
  let g : B → B × Fin 1 := fun b => (b, 0)
  have hsub : (tensorIdMap N (X.submatrix f f)).submatrix g g = N X := by ext i j; rfl
  rw [← hsub]
  exact hY1.submatrix g

theorem cp_tni_traceNorm_contraction {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B]
    (N : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hCP : IsCompletelyPositiveMap N)
    (hTN : IsTraceNonincreasingMap N) (M : Matrix A A ℂ) (hM : IsNormalMat M) :
    schattenNorm 1 (N M) ≤ schattenNorm 1 M := by
  obtain ⟨U, μ, hspec⟩ := normal_spectral_decomp hM
  let P : A → Matrix A A ℂ := fun j =>
    Matrix.vecMulVec (fun r => U.val r j) (star fun r => U.val r j)
  have hP_psd : ∀ j, (P j).PosSemidef := fun j => Matrix.PosSemidef.outer_self_conj _
  have hP_tr : ∀ j, (P j).trace.re = 1 := fun j => by
    have htr : (P j).trace.re = ∑ r : A, ‖U.val r j‖ ^ 2 := by
      simp only [P, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply,
        Complex.re_sum]
      exact Finset.sum_congr rfl fun r _ => re_mul_star_self _
    rw [htr]
    exact unitary_col_norm_sq U j
  have hM_sum : M = ∑ j : A, μ j • P j := by
    rw [hspec]
    ext r c
    rw [Matrix.mul_apply]
    simp only [P, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
      Pi.star_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_diagonal]
    ring
  have hM_norm : schattenNorm 1 M = ∑ j : A, ‖μ j‖ := by
    let α : A → ℂ := fun j => if μ j = 0 then 1 else μ j / (‖μ j‖ : ℂ)
    have hα_mul : ∀ j, star (α j) * α j = 1 := fun j => by
      by_cases hj : μ j = 0
      · simp [α, hj]
      · have hnorm : ‖α j‖ = 1 := by simp [α, hj, div_self (norm_ne_zero_iff.mpr hj)]
        rw [Complex.star_def, Complex.conj_mul', hnorm]; simp
    let Dα : Matrix.unitaryGroup A ℂ := ⟨Matrix.diagonal α, unitary_diag_norm α hα_mul⟩
    have hsvd : M = (U * Dα).val * Matrix.diagonal (fun j => (‖μ j‖ : ℂ)) * U.valᴴ := by
      rw [hspec]
      change U.val * Matrix.diagonal μ * U.valᴴ =
        U.val * Matrix.diagonal α * Matrix.diagonal (fun j => (‖μ j‖ : ℂ)) * U.valᴴ
      rw [Matrix.mul_assoc U.val (Matrix.diagonal α), Matrix.diagonal_mul_diagonal]
      congr 2; congr 1; funext j
      by_cases hj : μ j = 0
      · simp [α, hj]
      · simp only [α, if_neg hj]
        exact (div_mul_cancel₀ (μ j) (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hj))).symm
    rw [schattenNorm_eq_sum_rpow_of_svd (fun j => norm_nonneg (μ j)) hsvd]
    simp
  rw [hM_norm, hM_sum, map_sum]
  calc schattenNorm 1 (∑ j : A, N (μ j • P j))
    _ ≤ ∑ j : A, schattenNorm 1 (N (μ j • P j)) := schattenNorm_one_sum_le _ _
    _ = ∑ j : A, ‖μ j‖ * schattenNorm 1 (N (P j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, schattenNorm_smul zero_lt_one]
    _ = ∑ j : A, ‖μ j‖ * (N (P j)).trace.re := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [schattenNorm_one_posSemidef (pos_of_isCompletelyPositiveMap hCP (hP_psd j))]
    _ ≤ ∑ j : A, ‖μ j‖ * 1 :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left ((hTN (P j) (hP_psd j)).trans_eq (hP_tr j)) (norm_nonneg _)
    _ = ∑ j : A, ‖μ j‖ := by simp

theorem tensorIdMap_isCompletelyPositive {A C E : Type*} [Fintype A] [Fintype C] [Fintype E]
    {N : Matrix A A ℂ →ₗ[ℂ] Matrix C C ℂ} (hCP : IsCompletelyPositiveMap N) :
    IsCompletelyPositiveMap (tensorIdLin (E := E) N) := by
  intro k X hX
  let e : E × Fin k ≃ Fin (Fintype.card (E × Fin k)) := Fintype.equivFin (E × Fin k)
  let fwd : A × Fin (Fintype.card (E × Fin k)) → (A × E) × Fin k :=
    fun p => ((p.1, (e.symm p.2).1), (e.symm p.2).2)
  let bwd : (C × E) × Fin k → C × Fin (Fintype.card (E × Fin k)) :=
    fun p => (p.1.1, e (p.1.2, p.2))
  have hX' : (X.submatrix fwd fwd).PosSemidef := hX.submatrix fwd
  have hY' : (tensorIdMap N (X.submatrix fwd fwd)).PosSemidef := hCP _ _ hX'
  have hsub : (tensorIdMap N (X.submatrix fwd fwd)).submatrix bwd bwd =
      tensorIdMap (tensorIdLin (E := E) N) X := by
    ext ⟨⟨c, r⟩, i⟩ ⟨⟨c', r'⟩, j⟩
    simp only [Matrix.submatrix_apply, tensorIdMap, tensorIdLin, LinearMap.coe_mk, AddHom.coe_mk,
      bwd, fwd, Equiv.symm_apply_apply]
  rw [← hsub]
  exact hY'.submatrix bwd

theorem tensorIdMap_isTracePreserving {A C E : Type*} [Fintype A] [Fintype C] [Fintype E]
    {N : Matrix A A ℂ →ₗ[ℂ] Matrix C C ℂ} (hTP : IsTracePreservingMap N) :
    IsTracePreservingMap (tensorIdLin (E := E) N) := by
  intro X
  change (∑ ce : C × E, N (fun a a' => X (a, ce.2) (a', ce.2)) ce.1 ce.1) =
    ∑ ae : A × E, X ae ae
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have h1 : ∀ e : E, (∑ c : C, N (fun a a' => X (a, e) (a', e)) c c) =
      ∑ a : A, X (a, e) (a, e) := fun e => hTP (fun a a' => X (a, e) (a', e))
  simp_rw [h1]
  rw [Finset.sum_comm]
  exact (Fintype.sum_prod_type (fun ae : A × E => X ae ae)).symm

theorem hashChannelMap_isChannel {A C : Type*} [Fintype A] [Fintype C] [DecidableEq C]
    (f : A → C) : IsChannelMap (hashChannelMap f) := by
  classical
  constructor
  · intro k X hX
    let K : A → Matrix (C × Fin k) (A × Fin k) ℂ := fun a =>
      Matrix.of fun ce ae => if ce.1 = f a ∧ ae.1 = a ∧ ce.2 = ae.2 then 1 else 0
    have heq : tensorIdMap (hashChannelMap f) X = ∑ a : A, K a * X * (K a)ᴴ := by
      ext ⟨c, i⟩ ⟨c', j⟩
      simp only [tensorIdMap, hashChannelMap, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
        Matrix.mul_apply, Matrix.conjTranspose_apply, K, Matrix.of_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hc : f a = c ∧ f a = c'
      · rcases hc with ⟨hc1, hc2⟩
        have hcc' : c = c' := hc1.symm.trans hc2
        subst hcc'
        simp only [hc1, and_self, ite_true, mul_one]
        have hinner : ∀ q : A × Fin k,
            (∑ p : A × Fin k, (if p.1 = a ∧ i = p.2 then (1 : ℂ) else 0) * X p q) =
              X (a, i) q := fun q => by
          rw [Finset.sum_eq_single (a, i)]
          · simp
          · intro p _ hne
            have hnot : ¬ (p.1 = a ∧ i = p.2) := fun ⟨h1, h2⟩ =>
              hne (Prod.ext h1 h2.symm)
            simp [hnot]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        simp_rw [true_and, hinner]
        rw [Finset.sum_eq_single (a, j)]
        · simp
        · intro q _ hne
          have hnot : ¬ (q.1 = a ∧ j = q.2) := fun ⟨h1, h2⟩ =>
            hne (Prod.ext h1 h2.symm)
          simp [hnot]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp only [if_neg hc, mul_zero]
        symm
        refine Finset.sum_eq_zero fun q _ => ?_
        by_cases hc1 : c = f a
        · have hc2 : c' ≠ f a := fun h => hc ⟨hc1.symm, h.symm⟩
          simp [hc2]
        · simp [hc1]
    rw [heq]
    exact Matrix.posSemidef_sum Finset.univ fun a _ => hX.mul_mul_conjTranspose_same (K a)
  · intro X
    simp only [hashChannelMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_sum,
      Matrix.trace_smul, smul_eq_mul]
    have htr : ∀ c : C, (Matrix.single c c (1 : ℂ)).trace = 1 := fun c => by
      simp [Matrix.trace, Matrix.diag, Matrix.single_apply]
    simp_rw [htr, mul_one]
    rfl

theorem unifChannelMap_isChannel {A C : Type*} [Fintype A] [Fintype C] [DecidableEq C]
    [Nonempty C] : IsChannelMap (unifChannelMap A C) := by
  classical
  constructor
  · intro k X hX
    have hCpos : (0 : ℝ) < (Fintype.card C : ℝ) := by exact_mod_cast Fintype.card_pos (α := C)
    have heq : tensorIdMap (unifChannelMap A C) X =
        ((Fintype.card C : ℝ)⁻¹ : ℝ) • ((1 : Matrix C C ℂ) ⊗ₖ X.traceLeft) := by
      ext ⟨c, i⟩ ⟨c', j⟩
      change (Matrix.trace (fun a a' => X (a, i) (a', j)) •
          (((Fintype.card C : ℂ))⁻¹ • (1 : Matrix C C ℂ))) c c' = _
      simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul, Matrix.one_apply,
        Matrix.kronecker_apply, Matrix.traceLeft_apply, Matrix.trace, Matrix.diag,
        Complex.ofReal_inv, Complex.ofReal_natCast]
      ring
    rw [heq]
    have hpsd : ((1 : Matrix C C ℂ) ⊗ₖ X.traceLeft).PosSemidef :=
      Matrix.PosSemidef.one.PosSemidef_kronecker hX.traceLeft
    exact hpsd.smul (inv_nonneg.mpr hCpos.le)
  · intro X
    have hCne : (Fintype.card C : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := C)).ne'
    simp only [unifChannelMap, LinearMap.smulRight_apply, Matrix.traceLinearMap_apply,
      Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    field_simp [hCne]

theorem tensorIdMap_sub {A C E : Type*} (N₁ N₂ : Matrix A A ℂ →ₗ[ℂ] Matrix C C ℂ)
    (X : Matrix (A × E) (A × E) ℂ) :
    tensorIdMap (N₁ - N₂) X = tensorIdMap N₁ X - tensorIdMap N₂ X := by
  ext ⟨c, e⟩ ⟨c', e'⟩; rfl

theorem tensorIdMap_conj_right {A C E : Type*} [Fintype A] [DecidableEq A]
    [Fintype C] [DecidableEq C] [Fintype E]
    (N : Matrix A A ℂ →ₗ[ℂ] Matrix C C ℂ) (K : Matrix E E ℂ) (X : Matrix (A × E) (A × E) ℂ) :
    tensorIdMap N (((1 : Matrix A A ℂ) ⊗ₖ K) * X * ((1 : Matrix A A ℂ) ⊗ₖ K)) =
      ((1 : Matrix C C ℂ) ⊗ₖ K) * tensorIdMap N X * ((1 : Matrix C C ℂ) ⊗ₖ K) := by
  ext ⟨c, e⟩ ⟨c', e'⟩
  have hL : (fun a a' => (((1 : Matrix A A ℂ) ⊗ₖ K) * X * ((1 : Matrix A A ℂ) ⊗ₖ K)) (a, e) (a', e')) =
      ∑ e₁ : E, ∑ e₂ : E, (K e e₁ * K e₂ e') • (fun a a' => X (a, e₁) (a', e₂)) := by
    ext a a'
    simp only [Matrix.mul_apply, Matrix.kronecker_apply, Matrix.one_apply, Fintype.sum_prod_type,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 : ∀ p1 : A, ∀ p2 : E,
        (∑ q1 : A, ∑ q2 : E, (if a = q1 then (1 : ℂ) else 0) * K e q2 * X (q1, q2) (p1, p2)) =
          ∑ q2 : E, K e q2 * X (a, q2) (p1, p2) := fun p1 p2 => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q2 _ => by simp [ite_mul, eq_comm]
    simp_rw [h1]
    have h2 : ∀ p1 : A,
        (∑ p2 : E, (∑ q2 : E, K e q2 * X (a, q2) (p1, p2)) *
          ((if p1 = a' then (1 : ℂ) else 0) * K p2 e')) =
        if p1 = a' then ∑ q2 : E, ∑ p2 : E, K e q2 * K p2 e' * X (a, q2) (a', p2) else 0 := fun p1 => by
      by_cases hp : p1 = a'
      · subst hp
        simp only [ite_true, one_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q2 _ => Finset.sum_congr rfl fun p2 _ => by ring
      · simp [hp]
    simp_rw [h2]; simp
  have hR : (((1 : Matrix C C ℂ) ⊗ₖ K) * tensorIdMap N X * ((1 : Matrix C C ℂ) ⊗ₖ K)) (c, e) (c', e') =
      ∑ e₁ : E, ∑ e₂ : E, K e e₁ * K e₂ e' * tensorIdMap N X (c, e₁) (c', e₂) := by
    simp only [Matrix.mul_apply, Matrix.kronecker_apply, Matrix.one_apply, Fintype.sum_prod_type]
    have h1 : ∀ p1 : C, ∀ p2 : E,
        (∑ q1 : C, ∑ q2 : E, (if c = q1 then (1 : ℂ) else 0) * K e q2 *
          tensorIdMap N X (q1, q2) (p1, p2)) =
        ∑ q2 : E, K e q2 * tensorIdMap N X (c, q2) (p1, p2) := fun p1 p2 => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q2 _ => by simp [ite_mul, eq_comm]
    simp_rw [h1]
    have h2 : ∀ p1 : C,
        (∑ p2 : E, (∑ q2 : E, K e q2 * tensorIdMap N X (c, q2) (p1, p2)) *
          ((if p1 = c' then (1 : ℂ) else 0) * K p2 e')) =
        if p1 = c' then ∑ q2 : E, ∑ p2 : E, K e q2 * K p2 e' *
          tensorIdMap N X (c, q2) (c', p2) else 0 := fun p1 => by
      by_cases hp : p1 = c'
      · subst hp
        simp only [ite_true, one_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q2 _ => Finset.sum_congr rfl fun p2 _ => by ring
      · simp [hp]
    simp_rw [h2]; simp
  rw [hR]
  let M : E → E → Matrix A A ℂ := fun e₁ e₂ a a' => X (a, e₁) (a', e₂)
  have hL' : (fun a a' => (((1 : Matrix A A ℂ) ⊗ₖ K) * X * ((1 : Matrix A A ℂ) ⊗ₖ K)) (a, e) (a', e')) =
      ∑ e₁ : E, ∑ e₂ : E, (K e e₁ * K e₂ e') • M e₁ e₂ := hL
  change N (fun a a' => (((1 : Matrix A A ℂ) ⊗ₖ K) * X * ((1 : Matrix A A ℂ) ⊗ₖ K)) (a, e) (a', e')) c c' = _
  rw [hL', map_sum]
  simp_rw [map_sum, map_smul]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, tensorIdMap, M]

end NormalAndChannels

section TwoUniversalAndRandomizing

def IsExactTwoUniversal {A C H : Type*} [Fintype C] (p : PMF H) (hash : H → A → C) : Prop :=
  ∀ a a' : A, a ≠ a' →
    p.toOuterMeasure {h | hash h a = hash h a'} = ((Fintype.card C : ℝ≥0∞))⁻¹

def IsRandomizingFamily (E : Type*) [Fintype E] [DecidableEq E] {A C H : Type*} [Fintype A]
    [DecidableEq A] [Fintype C] [DecidableEq C] (p : PMF H)
    (R : H → (Matrix A A ℂ →ₗ[ℂ] Matrix C C ℂ)) (lam : ℝ) : Prop :=
  ∀ X : Matrix (A × E) (A × E) ℂ,
    ∑' h, p h * ENNReal.ofReal (schattenNorm 2 (tensorIdMap (R h - unifChannelMap A C) X)) ≤
      ENNReal.ofReal (lam * schattenNorm 2 X)

def IsRandomizingCQFamily (E : Type*) [Fintype E] [DecidableEq E] {A C H : Type*} [Fintype A]
    [DecidableEq A] [Fintype C] [DecidableEq C] (p : PMF H) (hash : H → A → C) (lam : ℝ) : Prop :=
  ∀ X : Matrix (A × E) (A × E) ℂ, IsCQMat X →
    ∑' h, p h * ENNReal.ofReal
        (schattenNorm 2 (tensorIdMap (hashChannelMap (hash h) - unifChannelMap A C) X)) ≤
      ENNReal.ofReal (lam * schattenNorm 2 X)

theorem IsStronglyTwoUniversal.toExactTwoUniversal {K A C : Type*} [Fintype K] [Nonempty K]
    [Fintype C] [Nonempty C] [DecidableEq C] {h : K → A → C}
    (hs : IsStronglyTwoUniversal h) :
    IsExactTwoUniversal (uniformPMF K) h := by
  intro a a' hne
  have hpart :
      (Finset.univ.filter (fun k : K => h k a = h k a')).card =
        ∑ c : C, (Finset.univ.filter (fun k : K => h k a = c ∧ h k a' = c)).card := by
    classical
    rw [← Finset.card_biUnion]
    · congr 1; ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun heq => ⟨h k a, rfl, heq.symm⟩, fun ⟨_, h1, h2⟩ => h1.trans h2.symm⟩
    · intro c₁ _ c₂ _ hc
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro k hk₁ hk₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
      exact hc (hk₁.1.symm.trans hk₂.1)
  have hmul : (Finset.univ.filter (fun k : K => h k a = h k a')).card * Fintype.card C =
      Fintype.card K := by
    have hmul2 :
        (Finset.univ.filter (fun k : K => h k a = h k a')).card * Fintype.card C * Fintype.card C =
          Fintype.card K * Fintype.card C := by
      rw [hpart, Finset.sum_mul, Finset.sum_mul]
      have hterm : ∀ c : C,
          (Finset.univ.filter (fun k : K => h k a = c ∧ h k a' = c)).card *
            Fintype.card C * Fintype.card C = Fintype.card K := fun c => by
        have := hs a a' hne c c
        rwa [sq, ← mul_assoc] at this
      simp only [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      exact mul_comm _ _
    exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos hmul2
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  have hsum : ∑ k : K, Set.indicator {k | h k a = h k a'} (uniformPMF K) k =
      ((Finset.univ.filter (fun k : K => h k a = h k a')).card : ℝ≥0∞) *
        ((Fintype.card K : ℝ≥0∞))⁻¹ := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : K => h k a = h k a')]
    have h0 : ∑ k ∈ Finset.univ.filter (fun k : K => ¬ h k a = h k a'),
        Set.indicator {k | h k a = h k a'} (uniformPMF K) k = 0 :=
      Finset.sum_eq_zero fun k hk => by
        have hnm : k ∉ {k | h k a = h k a'} := (Finset.mem_filter.mp hk).2
        simp [Set.indicator_of_notMem hnm]
    rw [h0, add_zero]
    have hterm : ∀ k ∈ Finset.univ.filter (fun k : K => h k a = h k a'),
        Set.indicator {k | h k a = h k a'} (uniformPMF K) k =
          ((Fintype.card K : ℝ≥0∞))⁻¹ := fun k hk => by
      have hm : k ∈ {k | h k a = h k a'} := (Finset.mem_filter.mp hk).2
      simp [Set.indicator_of_mem hm, uniformPMF_apply]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  have hKne : (Fintype.card K : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := K)).ne'
  have hKtop : (Fintype.card K : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hCne : (Fintype.card C : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := C)).ne'
  have hCtop : (Fintype.card C : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hcast : ((Finset.univ.filter (fun k : K => h k a = h k a')).card : ℝ≥0∞) *
      (Fintype.card C : ℝ≥0∞) = (Fintype.card K : ℝ≥0∞) := by exact_mod_cast hmul
  calc ((Finset.univ.filter (fun k : K => h k a = h k a')).card : ℝ≥0∞) *
        (Fintype.card K : ℝ≥0∞)⁻¹
    _ = ((Finset.univ.filter (fun k : K => h k a = h k a')).card : ℝ≥0∞) *
        (Fintype.card C : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹ * (Fintype.card K : ℝ≥0∞)⁻¹ := by
        rw [mul_assoc _ (Fintype.card C : ℝ≥0∞), ENNReal.mul_inv_cancel hCne hCtop, mul_one]
    _ = (Fintype.card K : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞)⁻¹ * (Fintype.card C : ℝ≥0∞)⁻¹ := by
        rw [hcast]; ring
    _ = (Fintype.card C : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.mul_inv_cancel hKne hKtop, one_mul]

theorem wcMac61_isExactTwoUniversal :
    IsExactTwoUniversal (uniformPMF (Fin P61 × Fin P61)) (wcMacHash P61) := by
  haveI : Nonempty (Fin P61) := ⟨⟨0, by decide⟩⟩
  exact wcMac61_isStronglyTwoUniversal.toExactTwoUniversal

theorem pmf_nonempty {H : Type*} (p : PMF H) : Nonempty H := by
  by_contra hH
  haveI : IsEmpty H := not_nonempty_iff.mp hH
  have := p.tsum_coe
  simp at this

theorem pmf_toReal_summable {H : Type*} (p : PMF H) :
    Summable (fun h => (p h).toReal) := by
  have h1 : (∑' h, p h) ≠ ⊤ := by rw [p.tsum_coe]; exact ENNReal.one_ne_top
  exact ENNReal.summable_toReal h1

theorem pmf_toReal_tsum {H : Type*} (p : PMF H) :
    ∑' h, (p h).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun h => p.apply_ne_top h), p.tsum_coe, ENNReal.toReal_one]

theorem pmf_toReal_mul_summable {H : Type*} (p : PMF H) {f : H → ℝ} {M : ℝ}
    (hf : ∀ h, |f h| ≤ M) : Summable (fun h => (p h).toReal * f h) := by
  refine Summable.of_norm_bounded (g := fun h => (p h).toReal * M)
    ((pmf_toReal_summable p).mul_right M) fun h => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (hf h) ENNReal.toReal_nonneg

theorem exactTwoUniversal_isRandomizingCQ {A C : Type} [Fintype A] [DecidableEq A]
    [Fintype C] [DecidableEq C] {H : Type*} (p : PMF H) (hash : H → A → C)
    (h2 : IsExactTwoUniversal p hash) :
    ∀ (E : Type) [Fintype E] [DecidableEq E], IsRandomizingCQFamily E p hash 1 := by
  intro E _ _ X hcq
  rw [one_mul]
  by_cases hA : IsEmpty A
  · have hX0 : X = 0 := by ext ⟨a, _⟩ _; exact isEmptyElim a
    have hD0 : ∀ h, tensorIdMap (hashChannelMap (hash h) - unifChannelMap A C) X = 0 := fun h => by
      rw [hX0]
      ext ⟨c, e⟩ ⟨c', e'⟩
      change (hashChannelMap (hash h) - unifChannelMap A C) 0 c c' = 0
      rw [map_zero]; rfl
    simp [hD0, schattenNorm_zero (by norm_num : (0 : ℝ) < 2)]
  · rw [not_isEmpty_iff] at hA
    obtain ⟨a₀⟩ := hA
    obtain ⟨h₀⟩ := pmf_nonempty p
    haveI : Nonempty C := ⟨hash h₀ a₀⟩
    have hCpos : (0 : ℝ) < (Fintype.card C : ℝ) := by exact_mod_cast Fintype.card_pos (α := C)
    let D : H → Matrix (C × E) (C × E) ℂ := fun h =>
      tensorIdMap (hashChannelMap (hash h) - unifChannelMap A C) X
    have hD_sq : ∀ h, schattenNorm 2 (D h) ^ 2 =
        ∑ e : E, ∑ e' : E, ∑ a : A, ∑ a' : A,
          ((if hash h a = hash h a' then (1 : ℝ) else 0) - (Fintype.card C : ℝ)⁻¹) *
            (X (a, e) (a, e') * star (X (a', e) (a', e'))).re := fun h => by
      rw [schattenNorm_two_sq]
      have hD_apply : ∀ c c' : C, ∀ e e' : E,
          D h (c, e) (c', e') =
            if c = c' then
              (∑ a : A, if hash h a = c then X (a, e) (a, e') else 0) -
                ((Fintype.card C : ℂ)⁻¹ * ∑ a : A, X (a, e) (a, e'))
            else 0 := fun c c' e e' => by
        change (∑ a : A, X (a, e) (a, e') • Matrix.single (hash h a) (hash h a) (1 : ℂ)) c c' -
            (Matrix.trace (fun a a' => X (a, e) (a', e')) •
              (((Fintype.card C : ℂ))⁻¹ • (1 : Matrix C C ℂ))) c c' = _
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
          Matrix.one_apply, Matrix.trace, Matrix.diag]
        by_cases hcc : c = c'
        · subst hcc
          simp only [ite_true, mul_one, and_self, mul_ite, mul_zero]
          ring
        · simp only [ite_eq_right_iff.mpr (fun h' => absurd h' hcc), mul_zero, sub_zero]
          refine Finset.sum_eq_zero fun a _ => ?_
          have hnot : ¬ (hash h a = c ∧ hash h a = c') := fun ⟨h1, h2⟩ => hcc (h1.symm.trans h2)
          simp [hnot]
      have hsum_ce : ∑ p : C × E, ∑ q : C × E, ‖D h p q‖ ^ 2 =
          ∑ e : E, ∑ e' : E, ∑ c : C,
            ‖(∑ a : A, if hash h a = c then X (a, e) (a, e') else 0) -
              ((Fintype.card C : ℂ)⁻¹ * ∑ a : A, X (a, e) (a, e'))‖ ^ 2 := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        have hdiag_c : ∀ c : C, ∀ e : E,
            (∑ c' : C, ∑ e' : E, ‖D h (c, e) (c', e')‖ ^ 2) =
              ∑ e' : E, ‖(∑ a : A, if hash h a = c then X (a, e) (a, e') else 0) -
                ((Fintype.card C : ℂ)⁻¹ * ∑ a : A, X (a, e) (a, e'))‖ ^ 2 := fun c e => by
          rw [Finset.sum_eq_single c]
          · exact Finset.sum_congr rfl fun e' _ => by rw [hD_apply c c e e', if_pos rfl]
          · intro c' _ hne
            exact Finset.sum_eq_zero fun e' _ => by rw [hD_apply c c' e e', if_neg hne.symm]; simp
          · intro hm; exact absurd (Finset.mem_univ c) hm
        simp_rw [hdiag_c]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun e _ => Finset.sum_comm
      rw [hsum_ce]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
      let z : C → ℂ := fun c => ∑ a : A, if hash h a = c then X (a, e) (a, e') else 0
      let zbar : ℂ := ∑ a : A, X (a, e) (a, e')
      have hz_sum : ∑ c : C, z c = zbar := by
        simp only [z, zbar]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => by simp
      have hvar : ∑ c : C, ‖z c - (Fintype.card C : ℂ)⁻¹ * zbar‖ ^ 2 =
          (∑ c : C, ‖z c‖ ^ 2) - (Fintype.card C : ℝ)⁻¹ * ‖zbar‖ ^ 2 := by
        have hpt : ∀ c : C, ‖z c - (Fintype.card C : ℂ)⁻¹ * zbar‖ ^ 2 =
            ‖z c‖ ^ 2 - 2 * (Fintype.card C : ℝ)⁻¹ * (z c * star zbar).re +
              ((Fintype.card C : ℝ)⁻¹) ^ 2 * ‖zbar‖ ^ 2 := fun c => by
          rw [← re_mul_star_self]
          have h2 : (z c - (Fintype.card C : ℂ)⁻¹ * zbar) *
              star (z c - (Fintype.card C : ℂ)⁻¹ * zbar) =
              z c * star (z c) - ((Fintype.card C : ℝ)⁻¹ : ℂ) * (z c * star zbar + zbar * star (z c)) +
                (((Fintype.card C : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) * (zbar * star zbar) := by
            simp only [star_sub, star_mul', star_inv₀, Complex.star_def, Complex.conj_natCast,
              Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_pow]
            ring
          rw [h2, Complex.add_re, Complex.sub_re, re_mul_star_self (z c)]
          have hc : (zbar * star (z c)).re = (z c * star zbar).re := by
            simp [Complex.mul_re]; ring
          have hre1 : (((Fintype.card C : ℝ)⁻¹ : ℂ) * (z c * star zbar + zbar * star (z c))).re =
              (Fintype.card C : ℝ)⁻¹ * (2 * (z c * star zbar).re) := by
            have hcast : ((Fintype.card C : ℝ)⁻¹ : ℂ) = (((Fintype.card C : ℝ)⁻¹ : ℝ) : ℂ) := by
              simp
            rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
              Complex.add_re, hc]; ring
          have hre2 : ((((Fintype.card C : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) * (zbar * star zbar)).re =
              (Fintype.card C : ℝ)⁻¹ ^ 2 * ‖zbar‖ ^ 2 := by
            rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
              re_mul_star_self]
          rw [hre1, hre2]; ring
        simp_rw [hpt]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Complex.re_sum,
          ← Finset.sum_mul, hz_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          re_mul_star_self]
        field_simp [hCpos.ne']
        ring
      change ∑ c : C, ‖z c - (Fintype.card C : ℂ)⁻¹ * zbar‖ ^ 2 = _
      rw [hvar]
      have hzsq : ∑ c : C, ‖z c‖ ^ 2 =
          ∑ a : A, ∑ a' : A,
            (if hash h a = hash h a' then (1 : ℝ) else 0) *
              (X (a, e) (a, e') * star (X (a', e) (a', e'))).re := by
        have h1 : ∀ c : C, ‖z c‖ ^ 2 =
            ∑ a : A, ∑ a' : A,
              if hash h a = c ∧ hash h a' = c then
                (X (a, e) (a, e') * star (X (a', e) (a', e'))).re
              else 0 := fun c => by
          rw [← re_mul_star_self]
          simp only [z, Finset.sum_mul, Finset.mul_sum, star_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
          by_cases ha : hash h a = c <;> by_cases ha' : hash h a' = c <;> simp [ha, ha'] <;> ring
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a' _ => ?_
        by_cases heq : hash h a = hash h a'
        · simp only [heq, ite_true, one_mul]
          rw [Finset.sum_eq_single (hash h a')]
          · simp
          · intro c _ hne; simp [hne.symm]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · simp only [if_neg heq, zero_mul]
          refine Finset.sum_eq_zero fun c _ => ?_
          have hnot : ¬ (hash h a = c ∧ hash h a' = c) := fun ⟨h1, h2⟩ => heq (h1.trans h2.symm)
          simp [hnot]
      have hzbar_sq : ‖zbar‖ ^ 2 =
          ∑ a : A, ∑ a' : A, (X (a, e) (a, e') * star (X (a', e) (a', e'))).re := by
        rw [← re_mul_star_self]
        simp only [zbar, Finset.sum_mul, Finset.mul_sum, star_sum, Complex.re_sum]
        exact Finset.sum_comm
      rw [hzsq, hzbar_sq, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a' _ => by ring
    have hprob_eq : ∀ a a' : A, a ≠ a' →
        ∑' h : H, (p h).toReal * (if hash h a = hash h a' then (1 : ℝ) else 0) =
          (Fintype.card C : ℝ)⁻¹ := fun a a' hne => by
      have h2' := h2 a a' hne
      rw [PMF.toOuterMeasure_apply] at h2'
      have htsum : ∑' h : H, p h * ENNReal.ofReal (if hash h a = hash h a' then (1 : ℝ) else 0) =
          ((Fintype.card C : ℝ≥0∞))⁻¹ := by
        rw [← h2']
        refine tsum_congr fun h => ?_
        by_cases heq : hash h a = hash h a'
        · simp [Set.indicator_of_mem (show h ∈ {h | hash h a = hash h a'} from heq), heq]
        · simp [Set.indicator_of_notMem (show h ∉ {h | hash h a = hash h a'} from heq), heq]
      have htoReal := congrArg ENNReal.toReal htsum
      rw [ENNReal.tsum_toReal_eq (fun h => ENNReal.mul_ne_top (p.apply_ne_top h) ENNReal.ofReal_ne_top),
        ENNReal.toReal_inv, ENNReal.toReal_natCast] at htoReal
      rw [← htoReal]
      refine tsum_congr fun h => ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by split_ifs <;> norm_num)]
    have hzero_off : ∀ a a' : A, a ≠ a' →
        ∑' h : H, (p h).toReal *
          ((if hash h a = hash h a' then (1 : ℝ) else 0) - (Fintype.card C : ℝ)⁻¹) = 0 := fun a a' hne => by
      have hs1 : Summable (fun h : H => (p h).toReal * (if hash h a = hash h a' then (1 : ℝ) else 0)) :=
        pmf_toReal_mul_summable p (M := 1) fun h => by split_ifs <;> norm_num
      have hs2 : Summable (fun h : H => (p h).toReal * (Fintype.card C : ℝ)⁻¹) :=
        (pmf_toReal_summable p).mul_right _
      have hrew : (fun h : H => (p h).toReal *
          ((if hash h a = hash h a' then (1 : ℝ) else 0) - (Fintype.card C : ℝ)⁻¹)) =
          fun h => (p h).toReal * (if hash h a = hash h a' then (1 : ℝ) else 0) -
            (p h).toReal * (Fintype.card C : ℝ)⁻¹ := by funext h; ring
      rw [hrew, Summable.tsum_sub hs1 hs2, hprob_eq a a' hne, tsum_mul_right, pmf_toReal_tsum,
        one_mul, sub_self]
    have hdiag_on : ∀ a : A,
        ∑' h : H, (p h).toReal *
          ((if hash h a = hash h a then (1 : ℝ) else 0) - (Fintype.card C : ℝ)⁻¹) =
          1 - (Fintype.card C : ℝ)⁻¹ := fun a => by
      simp only [ite_true, tsum_mul_right, pmf_toReal_tsum, one_mul]
    have hX_cq_sq : schattenNorm 2 X ^ 2 =
        ∑ e : E, ∑ e' : E, ∑ a : A, ‖X (a, e) (a, e')‖ ^ 2 := by
      rw [schattenNorm_two_sq, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hcollapse : ∀ a : A, ∀ e : E,
          (∑ a' : A, ∑ e' : E, ‖X (a, e) (a', e')‖ ^ 2) = ∑ e' : E, ‖X (a, e) (a, e')‖ ^ 2 := fun a e => by
        rw [Finset.sum_eq_single a]
        · intro a' _ hne
          exact Finset.sum_eq_zero fun e' _ => by rw [hcq a a' e e' hne.symm]; simp
        · intro hm; exact absurd (Finset.mem_univ a) hm
      simp_rw [hcollapse]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun e _ => Finset.sum_comm
    have hsumm_term : ∀ e e' : E, ∀ a a' : A,
        Summable (fun h : H => (p h).toReal *
          (((if hash h a = hash h a' then (1 : ℝ) else 0) - (Fintype.card C : ℝ)⁻¹) *
            (X (a, e) (a, e') * star (X (a', e) (a', e'))).re)) := fun e e' a a' => by
      refine pmf_toReal_mul_summable p
        (M := (1 + (Fintype.card C : ℝ)⁻¹) * |(X (a, e) (a, e') * star (X (a', e) (a', e'))).re|)
        fun h => ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have h1 : |(if hash h a = hash h a' then (1 : ℝ) else 0) - (Fintype.card C : ℝ)⁻¹| ≤
          |(if hash h a = hash h a' then (1 : ℝ) else 0)| + |(Fintype.card C : ℝ)⁻¹| := abs_sub _ _
      have h2 : |(if hash h a = hash h a' then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
      have h3 : |(Fintype.card C : ℝ)⁻¹| = (Fintype.card C : ℝ)⁻¹ := abs_of_nonneg (inv_nonneg.mpr hCpos.le)
      linarith
    have hD_sq_summ : Summable (fun h : H => (p h).toReal * schattenNorm 2 (D h) ^ 2) := by
      simp_rw [hD_sq, Finset.mul_sum]
      exact summable_sum fun e _ => summable_sum fun e' _ =>
        summable_sum fun a _ => summable_sum fun a' _ => hsumm_term e e' a a'
    have hE_sq : ∑' h : H, (p h).toReal * schattenNorm 2 (D h) ^ 2 =
        (1 - (Fintype.card C : ℝ)⁻¹) * schattenNorm 2 X ^ 2 := by
      simp_rw [hD_sq, Finset.mul_sum]
      rw [Summable.tsum_finsetSum (fun e _ => summable_sum fun e' _ =>
        summable_sum fun a _ => summable_sum fun a' _ => hsumm_term e e' a a')]
      rw [hX_cq_sq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Summable.tsum_finsetSum (fun e' _ => summable_sum fun a _ =>
        summable_sum fun a' _ => hsumm_term e e' a a'), Finset.mul_sum]
      refine Finset.sum_congr rfl fun e' _ => ?_
      rw [Summable.tsum_finsetSum (fun a _ => summable_sum fun a' _ =>
        hsumm_term e e' a a'), Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Summable.tsum_finsetSum (fun a' _ => hsumm_term e e' a a')]
      rw [Finset.sum_eq_single a]
      · have hrew : (fun h : H => (p h).toReal *
            (((if hash h a = hash h a then (1 : ℝ) else 0) - (Fintype.card C : ℝ)⁻¹) *
              (X (a, e) (a, e') * star (X (a, e) (a, e'))).re)) =
            fun h => ((p h).toReal *
              ((if hash h a = hash h a then (1 : ℝ) else 0) - (Fintype.card C : ℝ)⁻¹)) *
              ‖X (a, e) (a, e')‖ ^ 2 := by
          funext h; rw [re_mul_star_self]; ring
        rw [hrew, tsum_mul_right, hdiag_on a]
      · intro a' _ hne
        have hrew : (fun h : H => (p h).toReal *
            (((if hash h a = hash h a' then (1 : ℝ) else 0) - (Fintype.card C : ℝ)⁻¹) *
              (X (a, e) (a, e') * star (X (a', e) (a', e'))).re)) =
            fun h => ((p h).toReal *
              ((if hash h a = hash h a' then (1 : ℝ) else 0) - (Fintype.card C : ℝ)⁻¹)) *
              (X (a, e) (a, e') * star (X (a', e) (a', e'))).re := by funext h; ring
        rw [hrew, tsum_mul_right, hzero_off a a' hne.symm, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ a) hm
    have hE_sq_le : ∑' h : H, (p h).toReal * schattenNorm 2 (D h) ^ 2 ≤ schattenNorm 2 X ^ 2 := by
      rw [hE_sq]
      have hle1 : 1 - (Fintype.card C : ℝ)⁻¹ ≤ 1 := by linarith [inv_pos.mpr hCpos]
      nlinarith [sq_nonneg (schattenNorm 2 X)]
    have hX_nn : 0 ≤ schattenNorm 2 X := schattenNorm_nonneg X
    by_cases hX0 : schattenNorm 2 X = 0
    · rw [hX0, ENNReal.ofReal_zero]
      have hsum0 : ∑' h : H, (p h).toReal * schattenNorm 2 (D h) ^ 2 = 0 :=
        le_antisymm (by simpa [hX0] using hE_sq_le)
          (tsum_nonneg fun h => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
      have hterm0 : ∀ h : H, p h * ENNReal.ofReal (schattenNorm 2 (D h)) = 0 := fun h => by
        by_cases hp0 : p h = 0
        · simp [hp0]
        · have hp_pos : 0 < (p h).toReal := ENNReal.toReal_pos hp0 (p.apply_ne_top h)
          have hle := hD_sq_summ.le_tsum h (fun h' _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
          rw [hsum0] at hle
          have hsq0 : schattenNorm 2 (D h) ^ 2 = 0 := by nlinarith [sq_nonneg (schattenNorm 2 (D h))]
          rw [sq_eq_zero_iff.mp hsq0, ENNReal.ofReal_zero, mul_zero]
      rw [tsum_congr hterm0, tsum_zero]
    · have hXpos : 0 < schattenNorm 2 X := lt_of_le_of_ne hX_nn (Ne.symm hX0)
      set t := schattenNorm 2 X
      have hbound_pt : ∀ h : H,
          (p h).toReal * schattenNorm 2 (D h) ≤
            (1 / (2 * t)) * ((p h).toReal * schattenNorm 2 (D h) ^ 2 + (p h).toReal * t ^ 2) := fun h => by
        have ham : 2 * t * schattenNorm 2 (D h) ≤ schattenNorm 2 (D h) ^ 2 + t ^ 2 := by
          nlinarith [sq_nonneg (schattenNorm 2 (D h) - t)]
        have hpos2t : 0 < 2 * t := by linarith
        have hm : (p h).toReal * (2 * t * schattenNorm 2 (D h)) ≤
            (p h).toReal * (schattenNorm 2 (D h) ^ 2 + t ^ 2) :=
          mul_le_mul_of_nonneg_left ham ENNReal.toReal_nonneg
        have hdiv : 0 ≤ 1 / (2 * t) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hm hdiv
        have hL : (1 / (2 * t)) * ((p h).toReal * (2 * t * schattenNorm 2 (D h))) =
            (p h).toReal * schattenNorm 2 (D h) := by
          field_simp [hpos2t.ne']
        have hR : (1 / (2 * t)) * ((p h).toReal * (schattenNorm 2 (D h) ^ 2 + t ^ 2)) =
            (1 / (2 * t)) * ((p h).toReal * schattenNorm 2 (D h) ^ 2 + (p h).toReal * t ^ 2) := by
          ring
        linarith
      have hdom_summ : Summable (fun h : H =>
          (1 / (2 * t)) * ((p h).toReal * schattenNorm 2 (D h) ^ 2 + (p h).toReal * t ^ 2)) :=
        (hD_sq_summ.add ((pmf_toReal_summable p).mul_right (t ^ 2))).mul_left _
      have hD_summ : Summable (fun h : H => (p h).toReal * schattenNorm 2 (D h)) :=
        Summable.of_nonneg_of_le
          (fun h => mul_nonneg ENNReal.toReal_nonneg (schattenNorm_nonneg _))
          hbound_pt hdom_summ
      have hE_le : ∑' h : H, (p h).toReal * schattenNorm 2 (D h) ≤ t := by
        calc ∑' h : H, (p h).toReal * schattenNorm 2 (D h)
          _ ≤ ∑' h : H, (1 / (2 * t)) *
                ((p h).toReal * schattenNorm 2 (D h) ^ 2 + (p h).toReal * t ^ 2) :=
              hD_summ.tsum_le_tsum hbound_pt hdom_summ
          _ = (1 / (2 * t)) *
                ((∑' h : H, (p h).toReal * schattenNorm 2 (D h) ^ 2) +
                  (∑' h : H, (p h).toReal * t ^ 2)) := by
              rw [tsum_mul_left, Summable.tsum_add hD_sq_summ ((pmf_toReal_summable p).mul_right _)]
          _ = (1 / (2 * t)) * ((∑' h : H, (p h).toReal * schattenNorm 2 (D h) ^ 2) + t ^ 2) := by
              rw [tsum_mul_right, pmf_toReal_tsum, one_mul]
          _ ≤ (1 / (2 * t)) * (t ^ 2 + t ^ 2) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = t := by field_simp [hXpos.ne']; ring
      have heq_enn : (∑' h : H, p h * ENNReal.ofReal (schattenNorm 2 (D h))) =
          ENNReal.ofReal (∑' h : H, (p h).toReal * schattenNorm 2 (D h)) := by
        rw [ENNReal.ofReal_tsum_of_nonneg
          (fun h => mul_nonneg ENNReal.toReal_nonneg (schattenNorm_nonneg _)) hD_summ]
        refine tsum_congr fun h => ?_
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (p.apply_ne_top h)]
      rw [heq_enn]
      exact ENNReal.ofReal_le_ofReal hE_le

theorem wcMac61_isRandomizingCQ :
    ∀ (E : Type) [Fintype E] [DecidableEq E],
      IsRandomizingCQFamily E (uniformPMF (Fin P61 × Fin P61)) (wcMacHash P61) 1 :=
  exactTwoUniversal_isRandomizingCQ _ _ wcMac61_isExactTwoUniversal

end TwoUniversalAndRandomizing

section ThreeLinesAndInterpolation

def sandwichedOpMat {A E : Type*} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]
    (α : ℝ) (σ : Matrix E E ℂ) (X : Matrix (A × E) (A × E) ℂ) : Matrix (A × E) (A × E) ℂ :=
  ((1 : Matrix A A ℂ) ⊗ₖ genPowMat ((1 - α) / (2 * α)) σ) * X *
    ((1 : Matrix A A ℂ) ⊗ₖ genPowMat ((1 - α) / (2 * α)) σ)

def traceRpowMat {d : Type*} [Fintype d] [DecidableEq d] (α : ℝ) (Y : Matrix d d ℂ) : ℝ :=
  letI := Classical.propDecidable Y.IsHermitian
  if h : Y.IsHermitian then ((mkHerm Y h).cfc (fun x : ℝ => x ^ α)).trace else 0

def sandwichedRenyiCond {A E : Type*} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]
    (α : ℝ) (ρ : Matrix (A × E) (A × E) ℂ) (σ : Matrix E E ℂ) : ℝ :=
  (1 / (1 - α)) * Real.logb 2 (traceRpowMat α (sandwichedOpMat α σ ρ))

def condRenyiExt {A E : Type*} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]
    (α : ℝ) (ρ : Matrix (A × E) (A × E) ℂ) (σ : Matrix E E ℂ) : EReal :=
  letI := Classical.propDecidable ((α < 1 ∧ (ρ * ((1 : Matrix A A ℂ) ⊗ₖ σ)).trace ≠ 0) ∨
    SupportedOnMat ρ ((1 : Matrix A A ℂ) ⊗ₖ σ))
  if (α < 1 ∧ (ρ * ((1 : Matrix A A ℂ) ⊗ₖ σ)).trace ≠ 0) ∨
      SupportedOnMat ρ ((1 : Matrix A A ℂ) ⊗ₖ σ)
  then ((sandwichedRenyiCond α ρ σ : ℝ) : EReal)
  else ⊥

def condRenyiOptExt {A E : Type*} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]
    (α : ℝ) (ρ : Matrix (A × E) (A × E) ℂ) : EReal :=
  ⨆ ω : MState E, condRenyiExt α ρ ω.m

theorem isCQMat_one {A E : Type*} [DecidableEq A] [DecidableEq E] :
    IsCQMat (1 : Matrix (A × E) (A × E) ℂ) := by
  intro a a' e e' hne
  have hp : (a, e) ≠ (a', e') := fun h => hne (congrArg Prod.fst h)
  simp [Matrix.one_apply, hp]

theorem isCQMat_add {A E : Type*} {X Y : Matrix (A × E) (A × E) ℂ}
    (hX : IsCQMat X) (hY : IsCQMat Y) : IsCQMat (X + Y) := by
  intro a a' e e' hne
  simp [hX a a' e e' hne, hY a a' e e' hne]

theorem isCQMat_sub {A E : Type*} {X Y : Matrix (A × E) (A × E) ℂ}
    (hX : IsCQMat X) (hY : IsCQMat Y) : IsCQMat (X - Y) := by
  intro a a' e e' hne
  simp [hX a a' e e' hne, hY a a' e e' hne]

theorem isCQMat_smul {A E : Type*} (c : ℂ) {X : Matrix (A × E) (A × E) ℂ}
    (hX : IsCQMat X) : IsCQMat (c • X) := by
  intro a a' e e' hne
  simp [hX a a' e e' hne]

theorem isCQMat_mul {A E : Type*} [Fintype A] [Fintype E]
    {X Y : Matrix (A × E) (A × E) ℂ} (hX : IsCQMat X) (hY : IsCQMat Y) :
    IsCQMat (X * Y) := by
  intro a a' e e' hne
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun a'' _ => Finset.sum_eq_zero fun e'' _ => ?_
  by_cases h1 : a = a''
  · subst h1; rw [hY a a' e'' e' hne, mul_zero]
  · rw [hX a a'' e e'' h1, zero_mul]

theorem isCQMat_sum {A E ι : Type*} (s : Finset ι) (f : ι → Matrix (A × E) (A × E) ℂ)
    (hf : ∀ i ∈ s, IsCQMat (f i)) : IsCQMat (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro a a' e e' _; simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact isCQMat_add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem isCQMat_list_prod {A E : Type*} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]
    (l : List (Matrix (A × E) (A × E) ℂ)) (hl : ∀ M ∈ l, IsCQMat M) :
    IsCQMat l.prod := by
  induction l with
  | nil => simpa using isCQMat_one
  | cons M tl ih =>
    rw [List.prod_cons]
    exact isCQMat_mul (hl M (by simp)) (ih fun N hN => hl N (by simp [hN]))

theorem isCQMat_conj_one_kron {A E : Type*} [Fintype A] [DecidableEq A] [Fintype E]
    (K : Matrix E E ℂ) {X : Matrix (A × E) (A × E) ℂ} (hX : IsCQMat X) :
    IsCQMat (((1 : Matrix A A ℂ) ⊗ₖ K) * X * ((1 : Matrix A A ℂ) ⊗ₖ K)) := by
  have hK : IsCQMat ((1 : Matrix A A ℂ) ⊗ₖ K) := by
    intro a a' e e' hne
    simp [Matrix.kronecker_apply, Matrix.one_apply, hne]
  exact isCQMat_mul (isCQMat_mul hK hX) hK

theorem isCQMat_spectral_func {A E : Type*} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]
    {Y : Matrix (A × E) (A × E) ℂ} (hY : Y.IsHermitian) (hcq : IsCQMat Y) (g : ℝ → ℂ) :
    IsCQMat (hY.eigenvectorUnitary.val *
      Matrix.diagonal (fun i => g (hY.eigenvalues i)) * hY.eigenvectorUnitary.valᴴ) := by
  classical
  let U := hY.eigenvectorUnitary
  let ev := hY.eigenvalues
  let S : Finset ℝ := Finset.univ.image ev
  have hYspec : Y = U.val * Matrix.diagonal (fun i => (ev i : ℂ)) * U.valᴴ := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hY.spectral_theorem
  let Q : ℝ → Matrix (A × E) (A × E) ℂ := fun μ =>
    ((S.erase μ).toList.map fun (ν : ℝ) =>
      (((μ : ℂ) - (ν : ℂ))⁻¹) • (Y - (ν : ℂ) • (1 : Matrix (A × E) (A × E) ℂ))).prod
  have hQ_cq : ∀ μ, IsCQMat (Q μ) := fun μ => by
    apply isCQMat_list_prod
    intro M hM
    rcases List.mem_map.mp hM with ⟨ν, _, rfl⟩
    exact isCQMat_smul _ (isCQMat_sub hcq (isCQMat_smul _ isCQMat_one))
  have hQ_eq : ∀ μ, Q μ = U.val * Matrix.diagonal (fun i => if ev i = μ then (1 : ℂ) else 0) * U.valᴴ := fun μ => by
    have hfac : ∀ ν : ℝ, (((μ : ℂ) - (ν : ℂ))⁻¹) • (Y - (ν : ℂ) • (1 : Matrix (A × E) (A × E) ℂ)) =
        U.val * Matrix.diagonal (fun i => (((μ : ℂ) - (ν : ℂ))⁻¹) * ((ev i : ℂ) - (ν : ℂ))) * U.valᴴ := fun ν => by
      have h1 : (1 : Matrix (A × E) (A × E) ℂ) = U.val * Matrix.diagonal (fun _ => (1 : ℂ)) * U.valᴴ := by
        simp [Matrix.diagonal_one, unitary_mul_conj U]
      have hsub : Y - (ν : ℂ) • (1 : Matrix (A × E) (A × E) ℂ) =
          U.val * Matrix.diagonal (fun i => (ev i : ℂ) - (ν : ℂ)) * U.valᴴ := by
        rw [hYspec, h1, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2; ext i j
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
        split_ifs <;> simp
      rw [hsub, ← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext i j
      simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> simp
    have hprod_conj : ∀ (L : List ℝ) (f : ℝ → (A × E) → ℂ),
        (L.map fun ν => U.val * Matrix.diagonal (f ν) * U.valᴴ).prod =
          U.val * Matrix.diagonal (fun i => (L.map fun ν => f ν i).prod) * U.valᴴ := fun L f => by
      induction L with
      | nil => simp [Matrix.diagonal_one, unitary_mul_conj U]
      | cons a L ih =>
        rw [List.map_cons, List.prod_cons, ih]
        calc U.val * Matrix.diagonal (f a) * U.valᴴ *
              (U.val * Matrix.diagonal (fun i => (L.map fun ν => f ν i).prod) * U.valᴴ)
          _ = U.val * (Matrix.diagonal (f a) *
                ((U.valᴴ * U.val) * Matrix.diagonal (fun i => (L.map fun ν => f ν i).prod))) * U.valᴴ := by
              simp only [Matrix.mul_assoc]
          _ = U.val * Matrix.diagonal (fun i => f a i * (L.map fun ν => f ν i).prod) * U.valᴴ := by
              rw [unitary_conj_mul U, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
          _ = U.val * Matrix.diagonal (fun i => ((a :: L).map fun ν => f ν i).prod) * U.valᴴ := by
              rfl
    have hmap : ((S.erase μ).toList.map fun (ν : ℝ) =>
        (((μ : ℂ) - (ν : ℂ))⁻¹) • (Y - (ν : ℂ) • (1 : Matrix (A × E) (A × E) ℂ))) =
        (S.erase μ).toList.map fun (ν : ℝ) =>
          U.val * Matrix.diagonal (fun i => (((μ : ℂ) - (ν : ℂ))⁻¹) * ((ev i : ℂ) - (ν : ℂ))) * U.valᴴ :=
      List.map_congr_left fun ν _ => hfac ν
    simp only [Q]
    rw [hmap, hprod_conj]
    congr 2; congr 1; funext i
    by_cases hi : ev i = μ
    · rw [if_pos hi]
      refine List.prod_eq_one fun x hx => ?_
      rcases List.mem_map.mp hx with ⟨ν, hν, rfl⟩
      have hneR : ν ≠ μ := (Finset.mem_erase.mp (Finset.mem_toList.mp hν)).1
      have hneC : (μ : ℂ) - (ν : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hneR.symm)
      rw [hi, inv_mul_cancel₀ hneC]
    · rw [if_neg hi]
      have hmem : ev i ∈ (S.erase μ).toList :=
        Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hi, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)
      have h0mem : (0 : ℂ) ∈ ((S.erase μ).toList.map fun (ν : ℝ) => (((μ : ℂ) - (ν : ℂ))⁻¹) * ((ev i : ℂ) - (ν : ℂ))) :=
        List.mem_map.mpr ⟨ev i, hmem, by simp⟩
      exact List.prod_eq_zero h0mem
  have hlin : U.val * Matrix.diagonal (fun i => g (ev i)) * U.valᴴ = ∑ μ ∈ S, g μ • Q μ := by
    have hsm : ∀ μ : ℝ, g μ • Q μ =
        U.val * Matrix.diagonal (fun i => if ev i = μ then g μ else 0) * U.valᴴ := fun μ => by
      rw [hQ_eq μ, ← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext i j
      simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> simp
    simp_rw [hsm]
    rw [← Finset.sum_mul, ← Matrix.mul_sum]
    congr 2
    ext i j
    simp only [Matrix.sum_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      rw [Finset.sum_eq_single (ev i)]
      · simp
      · intro μ _ hne; simp [hne.symm]
      · intro hm; exact absurd (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) hm
    · simp [hij]
  rw [hlin]
  exact isCQMat_sum S _ fun μ _ => isCQMat_smul _ (hQ_cq μ)

theorem hadamard_three_lines_unit_strip {F : ℂ → ℂ} {m₁ m₂ C : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hdiff : Differentiable ℂ F)
    (hbdd : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖F z‖ ≤ C)
    (h0 : ∀ t : ℝ, ‖F (Complex.I * (t : ℂ))‖ ≤ m₁)
    (h1 : ∀ t : ℝ, ‖F (1 + Complex.I * (t : ℂ))‖ ≤ m₂)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ‖F (θ : ℂ)‖ ≤ m₁ ^ (1 - θ) * m₂ ^ θ := by
  let G : ℂ → ℂ := fun z =>
    Complex.exp ((z - 1) * (Real.log m₁ : ℂ) - z * (Real.log m₂ : ℂ)) * F z
  have hG_norm : ∀ z : ℂ, ‖G z‖ = m₁ ^ (z.re - 1) * m₂ ^ (-z.re) * ‖F z‖ := fun z => by
    simp only [G, norm_mul, Complex.norm_exp]
    have hre : ((z - 1) * (Real.log m₁ : ℂ) - z * (Real.log m₂ : ℂ)).re =
        (z.re - 1) * Real.log m₁ + (-z.re) * Real.log m₂ := by
      simp [Complex.sub_re, Complex.mul_re]; ring
    rw [hre, Real.exp_add, Real.rpow_def_of_pos hm₁, Real.rpow_def_of_pos hm₂]
    congr 1; congr 1 <;> congr 1 <;> ring
  have hG_diff : DiffContOnCl ℂ G (Complex.re ⁻¹' Set.Ioo 0 1) := by
    have hGd : Differentiable ℂ G :=
      ((((differentiable_id.sub (differentiable_const 1)).mul (differentiable_const _)).sub
        (differentiable_id.mul (differentiable_const _))).cexp).mul hdiff
    exact hGd.diffContOnCl
  let Bbound : ℝ := max (m₁ ^ (-1 : ℝ)) 1 * max (m₂ ^ (-1 : ℝ)) 1 * max C 0
  have hG_unif : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖G z‖ ≤ Bbound := fun z hz0 hz1 => by
    rw [hG_norm]
    have hm1_le : m₁ ^ (z.re - 1) ≤ max (m₁ ^ (-1 : ℝ)) 1 := by
      rcases le_total 1 m₁ with h | h
      · exact le_trans (Real.rpow_le_rpow_of_exponent_le h (by linarith : z.re - 1 ≤ 0))
          (by rw [Real.rpow_zero]; exact le_max_right _ _)
      · exact le_trans (Real.rpow_le_rpow_of_exponent_ge hm₁ h (by linarith : (-1 : ℝ) ≤ z.re - 1))
          (le_max_left _ _)
    have hm2_le : m₂ ^ (-z.re) ≤ max (m₂ ^ (-1 : ℝ)) 1 := by
      rcases le_total 1 m₂ with h | h
      · exact le_trans (Real.rpow_le_rpow_of_exponent_le h (by linarith : -z.re ≤ 0))
          (by rw [Real.rpow_zero]; exact le_max_right _ _)
      · exact le_trans (Real.rpow_le_rpow_of_exponent_ge hm₂ h (by linarith : (-1 : ℝ) ≤ -z.re))
          (le_max_left _ _)
    have h12 : m₁ ^ (z.re - 1) * m₂ ^ (-z.re) ≤
        max (m₁ ^ (-1 : ℝ)) 1 * max (m₂ ^ (-1 : ℝ)) 1 :=
      mul_le_mul hm1_le hm2_le (Real.rpow_nonneg hm₂.le _) (le_trans zero_le_one (le_max_right _ _))
    exact mul_le_mul h12 ((hbdd z hz0 hz1).trans (le_max_left C 0)) (norm_nonneg _)
      (mul_nonneg (le_trans zero_le_one (le_max_right _ _))
        (le_trans zero_le_one (le_max_right _ _)))
  have hgrowth : ∃ c < Real.pi / (1 - 0), ∃ B : ℝ,
      G =O[Filter.comap (abs ∘ Complex.im) Filter.atTop ⊓
        Filter.principal (Complex.re ⁻¹' Set.Ioo 0 1)]
        fun z : ℂ => Real.exp (B * Real.exp (c * |z.im|)) := by
    refine ⟨0, div_pos Real.pi_pos (by norm_num), 0, ?_⟩
    apply Asymptotics.isBigO_iff.mpr
    refine ⟨Bbound, ?_⟩
    apply Filter.Eventually.filter_mono inf_le_right
    apply Filter.eventually_principal.mpr
    intro z hz
    simpa using hG_unif z hz.1.le hz.2.le
  have hleft : ∀ z : ℂ, z.re = 0 → ‖G z‖ ≤ 1 := fun z hz => by
    rw [hG_norm, hz, zero_sub, neg_zero, Real.rpow_zero, mul_one, Real.rpow_neg_one]
    have hz_eq : z = Complex.I * (z.im : ℂ) := by apply Complex.ext <;> simp [hz]
    rw [hz_eq, inv_mul_le_iff₀ hm₁, mul_one]
    exact h0 z.im
  have hright : ∀ z : ℂ, z.re = 1 → ‖G z‖ ≤ 1 := fun z hz => by
    rw [hG_norm, hz, sub_self, Real.rpow_zero, one_mul, Real.rpow_neg_one]
    have hz_eq : z = 1 + Complex.I * (z.im : ℂ) := by apply Complex.ext <;> simp [hz]
    rw [hz_eq, inv_mul_le_iff₀ hm₂, mul_one]
    exact h1 z.im
  have hstrip := PhragmenLindelof.vertical_strip hG_diff hgrowth hleft hright (z := (θ : ℂ))
    (by simpa using hθ0) (by simpa using hθ1)
  rw [hG_norm, Complex.ofReal_re] at hstrip
  have hpos1 : 0 < m₁ ^ (1 - θ) := Real.rpow_pos_of_pos hm₁ _
  have hpos2 : 0 < m₂ ^ θ := Real.rpow_pos_of_pos hm₂ _
  have hmul := mul_le_mul_of_nonneg_left hstrip (mul_pos hpos1 hpos2).le
  have hcancel : m₁ ^ (1 - θ) * m₂ ^ θ * (m₁ ^ (θ - 1) * m₂ ^ (-θ) * ‖F (θ : ℂ)‖) = ‖F (θ : ℂ)‖ := by
    have h1 : m₁ ^ (1 - θ) * m₁ ^ (θ - 1) = 1 := by
      rw [← Real.rpow_add hm₁, show (1 - θ) + (θ - 1) = 0 by ring, Real.rpow_zero]
    have h2 : m₂ ^ θ * m₂ ^ (-θ) = 1 := by
      rw [← Real.rpow_add hm₂, add_neg_cancel, Real.rpow_zero]
    calc m₁ ^ (1 - θ) * m₂ ^ θ * (m₁ ^ (θ - 1) * m₂ ^ (-θ) * ‖F (θ : ℂ)‖)
      _ = (m₁ ^ (1 - θ) * m₁ ^ (θ - 1)) * (m₂ ^ θ * m₂ ^ (-θ)) * ‖F (θ : ℂ)‖ := by ring
      _ = ‖F (θ : ℂ)‖ := by rw [h1, h2, one_mul, one_mul]
  rw [hcancel, mul_one] at hmul
  exact hmul

theorem norm_trace_mul_diag_unitary_diag_le_one {d : Type*} [Fintype d] [DecidableEq d]
    (Q : Matrix d d ℂ) (U_A U : Matrix.unitaryGroup d ℂ) (c : d → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1) :
    ‖(Q * (U_A.val * Matrix.diagonal c * (U_A.valᴴ * U.val * U_A.val) *
        Matrix.diagonal c * U_A.valᴴ)).trace‖ ≤ schattenNorm 1 Q := by
  let Utilde : Matrix.unitaryGroup d ℂ := star U_A * U * U_A
  let M : Matrix d d ℂ := U_A.val * Matrix.diagonal c * Utilde.val * Matrix.diagonal c * U_A.valᴴ
  change ‖(Q * M).trace‖ ≤ schattenNorm 1 Q
  obtain ⟨U_Q, V_Q, q, hq, hQ⟩ := svd_exists Q
  have htr : (Q * M).trace = ∑ j : d, (q j : ℂ) * (V_Q.valᴴ * M * U_Q.val) j j := by
    rw [hQ]
    have h1 : (U_Q.val * Matrix.diagonal (fun i => (q i : ℂ)) * V_Q.valᴴ * M).trace =
        (Matrix.diagonal (fun i => (q i : ℂ)) * (V_Q.valᴴ * M * U_Q.val)).trace := by
      have ha : U_Q.val * Matrix.diagonal (fun i => (q i : ℂ)) * V_Q.valᴴ * M =
          U_Q.val * (Matrix.diagonal (fun i => (q i : ℂ)) * V_Q.valᴴ * M) := by
        simp only [Matrix.mul_assoc]
      rw [ha, Matrix.trace_mul_comm]
      congr 1; simp only [Matrix.mul_assoc]
    rw [h1]
    simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
  rw [htr, schattenNorm_eq_sum_rpow_of_svd hq hQ]
  simp only [Real.rpow_one, div_one]
  calc ‖∑ j : d, (q j : ℂ) * (V_Q.valᴴ * M * U_Q.val) j j‖
    _ ≤ ∑ j : d, ‖(q j : ℂ) * (V_Q.valᴴ * M * U_Q.val) j j‖ := norm_sum_le _ _
    _ ≤ ∑ j : d, q j := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hq j)]
        refine mul_le_of_le_one_right (hq j) ?_
        let x : d → ℂ := fun k => (U_A.valᴴ * U_Q.val) k j
        let y : d → ℂ := fun k => (U_A.valᴴ * V_Q.val) k j
        have hx_norm : ∑ k : d, ‖x k‖ ^ 2 = 1 := unitary_col_norm_sq (star U_A * U_Q) j
        have hy_norm : ∑ k : d, ‖y k‖ ^ 2 = 1 := unitary_col_norm_sq (star U_A * V_Q) j
        let dx : EuclideanSpace ℂ d := WithLp.toLp 2 (fun k => c k * x k)
        let dy : EuclideanSpace ℂ d := WithLp.toLp 2 (fun k => star (c k) * y k)
        have hentry : (V_Q.valᴴ * M * U_Q.val) j j =
            inner ℂ dy (WithLp.toLp 2 (Utilde.val.mulVec dx.ofLp)) := by
          have hM_eq : V_Q.valᴴ * M * U_Q.val =
              ((U_A.valᴴ * V_Q.val)ᴴ * Matrix.diagonal c) * Utilde.val *
                (Matrix.diagonal c * (U_A.valᴴ * U_Q.val)) := by
            simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
          rw [hM_eq]
          simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mulVec,
            WithLp.ofLp_toLp, dy, dx, Pi.star_apply, star_mul', star_star, x, y]
          rw [Matrix.mul_apply]
          have hstep1 : ∀ k : d,
              (((U_A.valᴴ * V_Q.val)ᴴ * Matrix.diagonal c) * Utilde.val) j k *
                (Matrix.diagonal c * (U_A.valᴴ * U_Q.val)) k j =
              ∑ r : d, star ((U_A.valᴴ * V_Q.val) r j) * c r * Utilde.val r k *
                (c k * (U_A.valᴴ * U_Q.val) k j) := fun k => by
            rw [Matrix.mul_apply, Matrix.diagonal_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
          simp_rw [hstep1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
        rw [hentry]
        have hcs := @norm_inner_le_norm ℂ (EuclideanSpace ℂ d) _ _ _ dy (WithLp.toLp 2 (Utilde.val.mulVec dx.ofLp))
        have hdy_le : ‖dy‖ ≤ 1 := by
          have hsq : ‖dy‖ ^ 2 ≤ 1 := by
            rw [EuclideanSpace.norm_sq_eq]
            calc ∑ k : d, ‖dy.ofLp k‖ ^ 2
              _ = ∑ k : d, ‖c k‖ ^ 2 * ‖y k‖ ^ 2 :=
                  Finset.sum_congr rfl fun k _ => by simp [dy, norm_mul, mul_pow]
              _ ≤ ∑ k : d, 1 * ‖y k‖ ^ 2 :=
                  Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
                    (by nlinarith [hc k, norm_nonneg (c k)]) (sq_nonneg _)
              _ = 1 := by simp [hy_norm]
          nlinarith [norm_nonneg dy]
        have hUdx_eq : ‖WithLp.toLp 2 (Utilde.val.mulVec dx.ofLp)‖ ^ 2 = ‖dx‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          have h1 : (∑ k : d, ‖Utilde.val.mulVec dx.ofLp k‖ ^ 2 : ℝ) =
              (star (Utilde.val.mulVec dx.ofLp) ⬝ᵥ Utilde.val.mulVec dx.ofLp).re := by
            simp only [dotProduct, Pi.star_apply, Complex.re_sum]
            exact Finset.sum_congr rfl fun k _ => (re_star_mul_self _).symm
          have h2 : star (Utilde.val.mulVec dx.ofLp) ⬝ᵥ Utilde.val.mulVec dx.ofLp =
              star dx.ofLp ⬝ᵥ dx.ofLp := by
            rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
              ← Matrix.dotProduct_mulVec, unitary_conj_mul Utilde, Matrix.one_mulVec]
          rw [h1, h2]
          simp only [dotProduct, Pi.star_apply, Complex.re_sum]
          exact Finset.sum_congr rfl fun k _ => re_star_mul_self _
        have hdx_le : ‖dx‖ ≤ 1 := by
          have hsq : ‖dx‖ ^ 2 ≤ 1 := by
            rw [EuclideanSpace.norm_sq_eq]
            calc ∑ k : d, ‖dx.ofLp k‖ ^ 2
              _ = ∑ k : d, ‖c k‖ ^ 2 * ‖x k‖ ^ 2 :=
                  Finset.sum_congr rfl fun k _ => by simp [dx, norm_mul, mul_pow]
              _ ≤ ∑ k : d, 1 * ‖x k‖ ^ 2 :=
                  Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
                    (by nlinarith [hc k, norm_nonneg (c k)]) (sq_nonneg _)
              _ = 1 := by simp [hx_norm]
          nlinarith [norm_nonneg dx]
        have hUdx_le : ‖WithLp.toLp 2 (Utilde.val.mulVec dx.ofLp)‖ ≤ 1 := by
          nlinarith [norm_nonneg (WithLp.toLp 2 (Utilde.val.mulVec dx.ofLp)), norm_nonneg dx]
        exact hcs.trans (mul_le_one₀ hdy_le (norm_nonneg _) hUdx_le)

private theorem schattenNorm_unitary_diag_unitary {d : Type*} [Fintype d] [DecidableEq d]
    (U V : Matrix.unitaryGroup d ℂ) (c : d → ℂ) {p : ℝ} :
    schattenNorm p (U.val * Matrix.diagonal c * V.valᴴ) = (∑ i : d, ‖c i‖ ^ p) ^ (1 / p) := by
  letI : DecidablePred (fun i : d => c i = 0) := Classical.decPred _
  let α : d → ℂ := fun i => if c i = 0 then 1 else c i / (‖c i‖ : ℂ)
  have hα : ∀ i, star (α i) * α i = 1 := fun i => by
    by_cases hi : c i = 0
    · simp [α, hi]
    · have hn : ‖α i‖ = 1 := by simp [α, hi]
      rw [Complex.star_def, Complex.conj_mul', hn]; simp
  let Dα : Matrix.unitaryGroup d ℂ := ⟨Matrix.diagonal α, unitary_diag_norm α hα⟩
  have hsvd : U.val * Matrix.diagonal c * V.valᴴ =
      (U * Dα).val * Matrix.diagonal (fun i => (‖c i‖ : ℂ)) * V.valᴴ := by
    change U.val * Matrix.diagonal c * V.valᴴ =
      U.val * Matrix.diagonal α * Matrix.diagonal (fun i => (‖c i‖ : ℂ)) * V.valᴴ
    rw [Matrix.mul_assoc U.val (Matrix.diagonal α), Matrix.diagonal_mul_diagonal]
    apply congrArg (fun M => U.val * M * V.valᴴ)
    apply congrArg Matrix.diagonal
    funext i
    by_cases hi : c i = 0
    · simp [α, hi]
    · simp only [α, if_neg hi]
      exact (div_mul_cancel₀ (c i) (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hi))).symm
  exact schattenNorm_eq_sum_rpow_of_svd (fun i => norm_nonneg (c i)) hsvd

private theorem schattenNorm_two_conj_unitary {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) (M : Matrix d d ℂ) :
    schattenNorm 2 (U.val * M * U.valᴴ) ^ 2 = schattenNorm 2 M ^ 2 := by
  have htr : ∀ A : Matrix d d ℂ, schattenNorm 2 A ^ 2 = (Aᴴ * A).trace.re := fun A => by
    rw [schattenNorm_two_sq]
    have hm : (Aᴴ * A).trace = ∑ j : d, ∑ i : d, ((‖A i j‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    rw [hm, Finset.sum_comm]
    simp only [Complex.re_sum, Complex.ofReal_re]
  rw [htr, htr]
  apply congrArg Complex.re
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc (U.val * (Mᴴ * U.valᴴ) * (U.val * M * U.valᴴ)).trace
    _ = (U.val * (Mᴴ * ((U.valᴴ * U.val) * M)) * U.valᴴ).trace := by
        congr 1; simp only [Matrix.mul_assoc]
    _ = (U.val * (Mᴴ * M) * U.valᴴ).trace := by rw [unitary_conj_mul U, Matrix.one_mul]
    _ = (Mᴴ * M).trace := by rw [Matrix.trace_mul_cycle, unitary_conj_mul U, Matrix.one_mul]

private theorem trace_svd_dual_mul {d : Type*} [Fintype d] [DecidableEq d]
    (U V : Matrix.unitaryGroup d ℂ) (a b : d → ℂ) :
    (V.val * Matrix.diagonal a * U.valᴴ * (U.val * Matrix.diagonal b * V.valᴴ)).trace =
      ∑ i : d, a i * b i := by
  have h1 : V.val * Matrix.diagonal a * U.valᴴ * (U.val * Matrix.diagonal b * V.valᴴ) =
      V.val * (Matrix.diagonal a * ((U.valᴴ * U.val) * Matrix.diagonal b)) * V.valᴴ := by
    simp only [Matrix.mul_assoc]
  rw [h1, unitary_conj_mul U, Matrix.one_mul, Matrix.diagonal_mul_diagonal,
    Matrix.trace_mul_cycle, unitary_conj_mul V, Matrix.one_mul, Matrix.trace_diagonal]

private theorem entry_le_double_sum {ι : Type*} [Fintype ι] (f : ι → ι → ℝ)
    (hf : ∀ i j, 0 ≤ f i j) (i j : ι) : f i j ≤ ∑ i' : ι, ∑ j' : ι, f i' j' :=
  (Finset.single_le_sum (fun j' _ => hf i j') (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => hf i' j') (Finset.mem_univ i))

theorem schattenNorm_one_conj_psd_le {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℂ} (hA : A.PosSemidef) (B : Matrix d d ℂ)
    {α : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2) :
    schattenNorm 1 (A * B * A) ≤
      (schattenNorm (2 * α / (α - 1)) A) ^ 2 * schattenNorm α B := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hαm1 : 0 < α - 1 := sub_pos.mpr hα1
  let β : ℝ := α / (α - 1)
  have hβ0 : 0 < β := div_pos hα0 hαm1
  have hβ2 : 2 ≤ β := by simp only [β, le_div_iff₀ hαm1]; linarith
  have hβ1 : 1 < β := by linarith
  have h2β : 2 * β = 2 * α / (α - 1) := by simp only [β]; ring
  have h2β0 : 0 < 2 * α / (α - 1) := div_pos (by linarith) hαm1
  have hαβ : 1 / α + 1 / β = 1 := by simp only [β]; field_simp [hα0.ne', hαm1.ne']; ring
  obtain ⟨U, hU⟩ := exists_unitary_trace_eq_schattenNorm_one (A * B * A)
  have hnorm_eq : schattenNorm 1 (A * B * A) = ‖((A * U.val * A)ᴴ * B).trace‖ := by
    have htr : ((A * U.val * A)ᴴ * B).trace = (U.valᴴ * (A * B * A)).trace := by
      have hconj : (A * U.val * A)ᴴ = A * U.valᴴ * A := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA.isHermitian.eq, Matrix.mul_assoc]
      calc ((A * U.val * A)ᴴ * B).trace
        _ = (A * (U.valᴴ * A * B)).trace := by rw [hconj]; simp only [Matrix.mul_assoc]
        _ = ((U.valᴴ * A * B) * A).trace := Matrix.trace_mul_comm _ _
        _ = (U.valᴴ * (A * B * A)).trace := by simp only [Matrix.mul_assoc]
    rw [htr, hU, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (schattenNorm_nonneg _)]
  rw [hnorm_eq]
  have hhold := norm_trace_conjTranspose_mul_le_holder (X := B) (Y := A * U.val * A)
    (p := α) (q := β) hα1 hβ1 hαβ
  refine hhold.trans ?_
  rw [mul_comm (schattenNorm α B)]
  refine mul_le_mul_of_nonneg_right ?_ (schattenNorm_nonneg B)
  by_cases hA0 : A = 0
  · subst hA0; simp [schattenNorm_zero hβ0, schattenNorm_zero h2β0]
  · have hA_norm_pos : 0 < schattenNorm (2 * α / (α - 1)) A :=
      lt_of_le_of_ne (schattenNorm_nonneg A)
        (Ne.symm ((schattenNorm_eq_zero_iff h2β0 A).not.mpr hA0))
    set r : ℝ := (schattenNorm (2 * α / (α - 1)) A) ^ 2
    have hr_pos : 0 < r := sq_pos_of_pos hA_norm_pos
    let hH := hA.isHermitian
    let U_A := hH.eigenvectorUnitary
    let a : d → ℝ := hH.eigenvalues
    have ha_nn : ∀ i, 0 ≤ a i := hA.eigenvalues_nonneg
    have hA_spec : A = U_A.val * Matrix.diagonal (fun i => (a i : ℂ)) * U_A.valᴴ := by
      simpa [U_A, a, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Function.comp_def] using hH.spectral_theorem
    have hsum_a : ∑ i : d, a i ^ (2 * β) = r ^ β := by
      have hs := schattenNorm_eq_sum_rpow_of_svd (p := 2 * α / (α - 1)) ha_nn hA_spec
      rw [← h2β] at hs
      have h1 : (schattenNorm (2 * α / (α - 1)) A) ^ (2 * β) = ∑ i : d, a i ^ (2 * β) := by
        rw [← h2β, hs, ← Real.rpow_mul (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ha_nn i) _),
          one_div_mul_cancel (by linarith : (2 * β) ≠ 0), Real.rpow_one]
      rw [← h1]
      simp only [r]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hA_norm_pos.le]
      rfl
    by_cases hAU0 : A * U.val * A = 0
    · rw [hAU0, schattenNorm_zero hβ0]; exact hr_pos.le
    · obtain ⟨U_W, V_W, s, hs, hAU⟩ := svd_exists (A * U.val * A)
      set N_AU : ℝ := schattenNorm β (A * U.val * A)
      have hN_pos : 0 < N_AU :=
        lt_of_le_of_ne (schattenNorm_nonneg _)
          (Ne.symm ((schattenNorm_eq_zero_iff hβ0 _).not.mpr hAU0))
      have hN_eq : N_AU = (∑ i : d, s i ^ β) ^ (1 / β) :=
        schattenNorm_eq_sum_rpow_of_svd hs hAU
      let u : d → ℝ := fun i => s i / N_AU
      have hu_nn : ∀ i, 0 ≤ u i := fun i => div_nonneg (hs i) hN_pos.le
      have hu_sum : ∑ i : d, u i ^ β = 1 := by
        have h1 : N_AU ^ β = ∑ i : d, s i ^ β := by
          rw [hN_eq, ← Real.rpow_mul (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hs i) β),
            one_div_mul_cancel hβ0.ne', Real.rpow_one]
        simp only [u]
        have h2 : ∑ i : d, (s i / N_AU) ^ β = (∑ i : d, s i ^ β) / N_AU ^ β := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => Real.div_rpow (hs i) hN_pos.le β
        rw [h2, ← h1, div_self (Real.rpow_pos_of_pos hN_pos β).ne']
      let Wz : ℂ → Matrix d d ℂ := fun z =>
        V_W.val * Matrix.diagonal (fun i =>
          if u i = 0 then 0 else Complex.exp ((β : ℂ) * (1 - z / 2) * (Real.log (u i) : ℂ))) * U_W.valᴴ
      let Az : ℂ → Matrix d d ℂ := fun z =>
        U_A.val * Matrix.diagonal (fun i =>
          if a i = 0 then 0 else Complex.exp (((β : ℂ) * z / 2) * (Real.log (a i) : ℂ))) * U_A.valᴴ
      let F : ℂ → ℂ := fun z => (Wz z * (Az z * U.val * Az z)).trace
      have hWz_apply : ∀ z i j, Wz z i j =
          ∑ k : d, V_W.val i k * (if u k = 0 then 0 else Complex.exp ((β : ℂ) * (1 - z / 2) * (Real.log (u k) : ℂ))) *
            star (U_W.val j k) := fun z i j => by
        simp only [Wz]
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
      have hAz_apply : ∀ z i j, Az z i j =
          ∑ k : d, U_A.val i k * (if a k = 0 then 0 else Complex.exp (((β : ℂ) * z / 2) * (Real.log (a k) : ℂ))) *
            star (U_A.val j k) := fun z i j => by
        simp only [Az]
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
      have hWz_diff : ∀ i j, Differentiable ℂ (fun z => Wz z i j) := fun i j => by
        simp_rw [hWz_apply]
        refine Differentiable.fun_sum fun k _ => ?_
        by_cases hu0 : u k = 0
        · simp only [if_pos hu0, mul_zero, zero_mul]; exact differentiable_const _
        · simp only [if_neg hu0]
          have h1 : Differentiable ℂ (fun z : ℂ =>
              Complex.exp ((β : ℂ) * (1 - z / 2) * (Real.log (u k) : ℂ))) :=
            ((((differentiable_const (1 : ℂ)).sub (differentiable_id.div_const 2)).const_mul _).mul_const _).cexp
          exact ((h1.const_mul _).mul_const _)
      have hAz_diff : ∀ i j, Differentiable ℂ (fun z => Az z i j) := fun i j => by
        simp_rw [hAz_apply]
        refine Differentiable.fun_sum fun k _ => ?_
        by_cases ha0 : a k = 0
        · simp only [if_pos ha0, mul_zero, zero_mul]; exact differentiable_const _
        · simp only [if_neg ha0]
          have h1 : Differentiable ℂ (fun z : ℂ =>
              Complex.exp (((β : ℂ) * z / 2) * (Real.log (a k) : ℂ))) :=
            (((differentiable_id.const_mul _).div_const 2).mul_const _).cexp
          exact ((h1.const_mul _).mul_const _)
      have hF_diff : Differentiable ℂ F := by
        simp only [F, Matrix.trace, Matrix.diag, Matrix.mul_apply]
        refine Differentiable.fun_sum fun i _ => Differentiable.fun_sum fun j _ => ?_
        refine (hWz_diff i j).mul (Differentiable.fun_sum fun k _ => ?_)
        exact (Differentiable.fun_sum fun l _ => (hAz_diff j l).mul (differentiable_const _)).mul
          (hAz_diff k i)
      let K_W : ℝ := ∑ i : d, ∑ j : d, ∑ k : d, ‖V_W.val i k‖ * max (u k ^ β) (u k ^ (β / 2)) * ‖U_W.val j k‖
      let K_A : ℝ := ∑ i : d, ∑ j : d, ∑ k : d, ‖U_A.val i k‖ * max 1 (a k ^ (β / 2)) * ‖U_A.val j k‖
      let K_U : ℝ := ∑ i : d, ∑ j : d, ‖U.val i j‖
      have hKW_nn : 0 ≤ K_W := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (norm_nonneg _)
          (le_max_of_le_left (Real.rpow_nonneg (hu_nn k) _))) (norm_nonneg _)
      have hKA_nn : 0 ≤ K_A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (norm_nonneg _)
          (le_max_of_le_left zero_le_one)) (norm_nonneg _)
      have hF_bdd : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 →
          ‖F z‖ ≤ ((Fintype.card d : ℝ) ^ 2) * (K_W * K_A * K_U * K_A) := fun z hz0 hz1 => by
        have hW_ent : ∀ i j, ‖Wz z i j‖ ≤ K_W := fun i j => by
          have h1 : ‖Wz z i j‖ ≤ ∑ k : d, ‖V_W.val i k‖ * max (u k ^ β) (u k ^ (β / 2)) * ‖U_W.val j k‖ := by
            rw [hWz_apply]
            calc ‖∑ k : d, V_W.val i k * (if u k = 0 then 0 else Complex.exp ((β : ℂ) * (1 - z / 2) * (Real.log (u k) : ℂ))) * star (U_W.val j k)‖
              _ ≤ ∑ k : d, ‖V_W.val i k * (if u k = 0 then 0 else Complex.exp ((β : ℂ) * (1 - z / 2) * (Real.log (u k) : ℂ))) * star (U_W.val j k)‖ :=
                  norm_sum_le _ _
              _ ≤ ∑ k : d, ‖V_W.val i k‖ * max (u k ^ β) (u k ^ (β / 2)) * ‖U_W.val j k‖ := by
                  refine Finset.sum_le_sum fun k _ => ?_
                  simp only [norm_mul, norm_star]
                  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (norm_nonneg _)
                  by_cases hu0 : u k = 0
                  · rw [if_pos hu0, norm_zero]; exact le_max_of_le_left (Real.rpow_nonneg (hu_nn k) _)
                  · rw [if_neg hu0, Complex.norm_exp]
                    have huk : 0 < u k := lt_of_le_of_ne (hu_nn k) (Ne.symm hu0)
                    have hre : ((β : ℂ) * (1 - z / 2) * (Real.log (u k) : ℂ)).re =
                        Real.log (u k) * (β * (1 - z.re / 2)) := by
                      simp [Complex.mul_re, Complex.sub_re, Complex.div_ofNat_re]; ring
                    rw [hre, ← Real.rpow_def_of_pos huk]
                    rcases le_total 1 (u k) with hge | hle
                    · exact le_trans (Real.rpow_le_rpow_of_exponent_le hge (by nlinarith)) (le_max_left _ _)
                    · exact le_trans (Real.rpow_le_rpow_of_exponent_ge huk hle (by nlinarith)) (le_max_right _ _)
          have h2 : (∑ k : d, ‖V_W.val i k‖ * max (u k ^ β) (u k ^ (β / 2)) * ‖U_W.val j k‖) ≤
              ∑ j' : d, ∑ k : d, ‖V_W.val i k‖ * max (u k ^ β) (u k ^ (β / 2)) * ‖U_W.val j' k‖ :=
            Finset.single_le_sum
              (f := fun j' : d => ∑ k : d, ‖V_W.val i k‖ * max (u k ^ β) (u k ^ (β / 2)) * ‖U_W.val j' k‖)
              (fun _ _ => Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (norm_nonneg _)
                (le_max_of_le_left (Real.rpow_nonneg (hu_nn k) _))) (norm_nonneg _))
              (Finset.mem_univ j)
          have h3 : (∑ j' : d, ∑ k : d, ‖V_W.val i k‖ * max (u k ^ β) (u k ^ (β / 2)) * ‖U_W.val j' k‖) ≤ K_W :=
            Finset.single_le_sum
              (f := fun i' : d => ∑ j' : d, ∑ k : d, ‖V_W.val i' k‖ * max (u k ^ β) (u k ^ (β / 2)) * ‖U_W.val j' k‖)
              (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun k _ =>
                mul_nonneg (mul_nonneg (norm_nonneg _) (le_max_of_le_left (Real.rpow_nonneg (hu_nn k) _))) (norm_nonneg _))
              (Finset.mem_univ i)
          exact h1.trans (h2.trans h3)
        have hA_ent : ∀ i j, ‖Az z i j‖ ≤ K_A := fun i j => by
          have h1 : ‖Az z i j‖ ≤ ∑ k : d, ‖U_A.val i k‖ * max 1 (a k ^ (β / 2)) * ‖U_A.val j k‖ := by
            rw [hAz_apply]
            calc ‖∑ k : d, U_A.val i k * (if a k = 0 then 0 else Complex.exp (((β : ℂ) * z / 2) * (Real.log (a k) : ℂ))) * star (U_A.val j k)‖
              _ ≤ ∑ k : d, ‖U_A.val i k * (if a k = 0 then 0 else Complex.exp (((β : ℂ) * z / 2) * (Real.log (a k) : ℂ))) * star (U_A.val j k)‖ :=
                  norm_sum_le _ _
              _ ≤ ∑ k : d, ‖U_A.val i k‖ * max 1 (a k ^ (β / 2)) * ‖U_A.val j k‖ := by
                  refine Finset.sum_le_sum fun k _ => ?_
                  simp only [norm_mul, norm_star]
                  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (norm_nonneg _)
                  by_cases ha0 : a k = 0
                  · rw [if_pos ha0, norm_zero]; exact le_max_of_le_left zero_le_one
                  · rw [if_neg ha0, Complex.norm_exp]
                    have hak : 0 < a k := lt_of_le_of_ne (ha_nn k) (Ne.symm ha0)
                    have hre : (((β : ℂ) * z / 2) * (Real.log (a k) : ℂ)).re =
                        Real.log (a k) * (β * z.re / 2) := by
                      simp [Complex.mul_re, Complex.div_ofNat_re]; ring
                    rw [hre, ← Real.rpow_def_of_pos hak]
                    rcases le_total 1 (a k) with hge | hle
                    · exact le_trans (Real.rpow_le_rpow_of_exponent_le hge (by nlinarith)) (le_max_right _ _)
                    · exact le_trans (Real.rpow_le_rpow_of_exponent_ge hak hle (by nlinarith : (0 : ℝ) ≤ β * z.re / 2))
                        (by rw [Real.rpow_zero]; exact le_max_left _ _)
          have h2 : (∑ k : d, ‖U_A.val i k‖ * max 1 (a k ^ (β / 2)) * ‖U_A.val j k‖) ≤
              ∑ j' : d, ∑ k : d, ‖U_A.val i k‖ * max 1 (a k ^ (β / 2)) * ‖U_A.val j' k‖ :=
            Finset.single_le_sum
              (f := fun j' : d => ∑ k : d, ‖U_A.val i k‖ * max 1 (a k ^ (β / 2)) * ‖U_A.val j' k‖)
              (fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (norm_nonneg _)
                (le_max_of_le_left zero_le_one)) (norm_nonneg _))
              (Finset.mem_univ j)
          have h3 : (∑ j' : d, ∑ k : d, ‖U_A.val i k‖ * max 1 (a k ^ (β / 2)) * ‖U_A.val j' k‖) ≤ K_A :=
            Finset.single_le_sum
              (f := fun i' : d => ∑ j' : d, ∑ k : d, ‖U_A.val i' k‖ * max 1 (a k ^ (β / 2)) * ‖U_A.val j' k‖)
              (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                mul_nonneg (mul_nonneg (norm_nonneg _) (le_max_of_le_left zero_le_one)) (norm_nonneg _))
              (Finset.mem_univ i)
          exact h1.trans (h2.trans h3)
        simp only [F, Matrix.trace, Matrix.diag, Matrix.mul_apply]
        have hcard : ∀ i j k l, ‖Wz z i j * (Az z j l * U.val l k * Az z k i)‖ ≤ K_W * K_A * ‖U.val l k‖ * K_A := fun i j k l => by
          simp only [norm_mul]
          have h1 : ‖Wz z i j‖ * ‖Az z j l‖ ≤ K_W * K_A :=
            mul_le_mul (hW_ent i j) (hA_ent j l) (norm_nonneg _) hKW_nn
          have h2 : ‖Wz z i j‖ * ‖Az z j l‖ * ‖U.val l k‖ * ‖Az z k i‖ ≤ K_W * K_A * ‖U.val l k‖ * K_A :=
            mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (hA_ent k i) (norm_nonneg _)
              (mul_nonneg (mul_nonneg hKW_nn hKA_nn) (norm_nonneg _))
          linarith
        calc ‖∑ i : d, ∑ j : d, Wz z i j * ∑ k : d, (∑ l : d, Az z j l * U.val l k) * Az z k i‖
          _ ≤ ∑ i : d, ∑ j : d, ∑ k : d, ∑ l : d, ‖Wz z i j * (Az z j l * U.val l k * Az z k i)‖ := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
              rw [Finset.mul_sum]
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
              rw [Finset.sum_mul, Finset.mul_sum]
              exact norm_sum_le _ _
          _ ≤ ∑ i : d, ∑ j : d, ∑ k : d, ∑ l : d, K_W * K_A * ‖U.val l k‖ * K_A :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
                Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hcard i j k l
          _ = ((Fintype.card d : ℝ) ^ 2) * (K_W * K_A * K_U * K_A) := by
              have hinner : ∑ k : d, ∑ l : d, K_W * K_A * ‖U.val l k‖ * K_A =
                  K_W * K_A * K_U * K_A := by
                rw [Finset.sum_comm]
                simp only [K_U, Finset.mul_sum, Finset.sum_mul]
              simp only [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              ring
      have hleft : ∀ t : ℝ, ‖F (Complex.I * (t : ℂ))‖ ≤ 1 := fun t => by
        let c : d → ℂ := fun i =>
          if a i = 0 then 0 else Complex.exp (((β : ℂ) * (Complex.I * (t : ℂ)) / 2) * (Real.log (a i) : ℂ))
        have hc : ∀ i, ‖c i‖ ≤ 1 := fun i => by
          by_cases ha0 : a i = 0
          · simp [c, ha0]
          · simp only [c, if_neg ha0, Complex.norm_exp]
            have hre : (((β : ℂ) * (Complex.I * (t : ℂ)) / 2) * (Real.log (a i) : ℂ)).re = 0 := by
              simp [Complex.mul_re, Complex.div_ofNat_re]
            rw [hre, Real.exp_zero]
        have hAz_eq : Az (Complex.I * (t : ℂ)) * U.val * Az (Complex.I * (t : ℂ)) =
            U_A.val * Matrix.diagonal c * (U_A.valᴴ * U.val * U_A.val) *
              Matrix.diagonal c * U_A.valᴴ := by
          simp only [Az, c, Matrix.mul_assoc]
        have hW1 : schattenNorm 1 (Wz (Complex.I * (t : ℂ))) = 1 := by
          rw [schattenNorm_unitary_diag_unitary V_W U_W _]
          simp only [Real.rpow_one, div_one]
          have hterm : ∀ i : d,
              ‖if u i = 0 then (0 : ℂ) else Complex.exp ((β : ℂ) * (1 - Complex.I * (t : ℂ) / 2) * (Real.log (u i) : ℂ))‖ =
                u i ^ β := fun i => by
            by_cases hu0 : u i = 0
            · simp [hu0, Real.zero_rpow hβ0.ne']
            · rw [if_neg hu0, Complex.norm_exp]
              have hui : 0 < u i := lt_of_le_of_ne (hu_nn i) (Ne.symm hu0)
              have hre : ((β : ℂ) * (1 - Complex.I * (t : ℂ) / 2) * (Real.log (u i) : ℂ)).re =
                  Real.log (u i) * β := by
                simp [Complex.mul_re, Complex.sub_re, Complex.div_ofNat_re]; ring
              rw [hre, ← Real.rpow_def_of_pos hui]
          simp_rw [hterm]
          exact hu_sum
        change ‖(Wz (Complex.I * (t : ℂ)) * (Az (Complex.I * (t : ℂ)) * U.val * Az (Complex.I * (t : ℂ)))).trace‖ ≤ 1
        rw [hAz_eq]
        exact (norm_trace_mul_diag_unitary_diag_le_one _ U_A U c hc).trans_eq hW1
      have hright : ∀ t : ℝ, ‖F (1 + Complex.I * (t : ℂ))‖ ≤ r ^ (β / 2) := fun t => by
        let z : ℂ := 1 + Complex.I * (t : ℂ)
        have htr_cs : ‖(Wz z * (Az z * U.val * Az z)).trace‖ ≤
            schattenNorm 2 (Az z * U.val * Az z) * schattenNorm 2 (Wz z)ᴴ := by
          simpa [Matrix.conjTranspose_conjTranspose] using
            norm_trace_conjTranspose_mul_le_two (Az z * U.val * Az z) (Wz z)ᴴ
        have hW2 : schattenNorm 2 (Wz z)ᴴ = 1 := by
          have hWh : (Wz z)ᴴ = U_W.val * Matrix.diagonal (fun i =>
              star (if u i = 0 then (0 : ℂ) else Complex.exp ((β : ℂ) * (1 - z / 2) * (Real.log (u i) : ℂ)))) * V_W.valᴴ := by
            simp only [Wz, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.diagonal_conjTranspose, Matrix.mul_assoc]; rfl
          rw [hWh, schattenNorm_unitary_diag_unitary U_W V_W _]
          have hterm : ∀ i : d,
              ‖star (if u i = 0 then (0 : ℂ) else Complex.exp ((β : ℂ) * (1 - z / 2) * (Real.log (u i) : ℂ)))‖ ^ (2 : ℝ) =
                u i ^ β := fun i => by
            rw [norm_star]
            by_cases hu0 : u i = 0
            · simp [hu0, Real.zero_rpow hβ0.ne']
            · rw [if_neg hu0, Complex.norm_exp]
              have hui : 0 < u i := lt_of_le_of_ne (hu_nn i) (Ne.symm hu0)
              have hre : ((β : ℂ) * (1 - z / 2) * (Real.log (u i) : ℂ)).re =
                  Real.log (u i) * (β / 2) := by
                simp only [z, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.one_im,
                  Complex.add_re, Complex.add_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
                  Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
                  mul_zero, zero_mul, sub_zero, add_zero, zero_add, one_mul]
                ring
              rw [hre, ← Real.rpow_def_of_pos hui, ← Real.rpow_mul hui.le]
              congr 1; ring
          simp_rw [hterm, hu_sum, Real.one_rpow]
        have hA2 : schattenNorm 2 (Az z * U.val * Az z) ≤ r ^ (β / 2) := by
          let Utilde : Matrix.unitaryGroup d ℂ := star U_A * U * U_A
          have hUt_val : Utilde.val = U_A.valᴴ * U.val * U_A.val := rfl
          let dA : d → ℂ := fun i =>
            if a i = 0 then 0 else Complex.exp (((β : ℂ) * z / 2) * (Real.log (a i) : ℂ))
          have hdA_norm : ∀ i, ‖dA i‖ = a i ^ (β / 2) := fun i => by
            by_cases ha0 : a i = 0
            · simp [dA, ha0, Real.zero_rpow (by linarith : β / 2 ≠ 0)]
            · simp only [dA, if_neg ha0, Complex.norm_exp]
              have hai : 0 < a i := lt_of_le_of_ne (ha_nn i) (Ne.symm ha0)
              have hre : (((β : ℂ) * z / 2) * (Real.log (a i) : ℂ)).re =
                  Real.log (a i) * (β / 2) := by
                simp only [z, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.one_re,
                  Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re,
                  Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero,
                  add_zero, zero_add, one_mul]
                ring
              rw [hre, ← Real.rpow_def_of_pos hai]
          have hsq : schattenNorm 2 (Az z * U.val * Az z) ^ 2 ≤ (r ^ (β / 2)) ^ 2 := by
            have hconj : Az z * U.val * Az z =
                U_A.val * (Matrix.diagonal dA * Utilde.val * Matrix.diagonal dA) * U_A.valᴴ := by
              rw [hUt_val]
              simp only [Az, dA, Matrix.mul_assoc]
            have h2eq : schattenNorm 2 (Az z * U.val * Az z) ^ 2 =
                schattenNorm 2 (Matrix.diagonal dA * Utilde.val * Matrix.diagonal dA) ^ 2 := by
              rw [hconj]
              exact schattenNorm_two_conj_unitary U_A _
            rw [h2eq, schattenNorm_two_sq]
            have hent : ∀ i j : d, ‖(Matrix.diagonal dA * Utilde.val * Matrix.diagonal dA) i j‖ ^ 2 =
                a i ^ β * a j ^ β * ‖Utilde.val i j‖ ^ 2 := fun i j => by
              simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, norm_mul, hdA_norm, mul_pow]
              have hpow : ∀ x : ℝ, 0 ≤ x → (x ^ (β / 2)) ^ 2 = x ^ β := fun x hx => by
                rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx]; congr 1; ring
              rw [hpow (a i) (ha_nn i), hpow (a j) (ha_nn j)]
              ring
            simp_rw [hent]
            have ham : ∀ i j : d, a i ^ β * a j ^ β * ‖Utilde.val i j‖ ^ 2 ≤
                (1 / 2 : ℝ) * (a i ^ (2 * β) + a j ^ (2 * β)) * ‖Utilde.val i j‖ ^ 2 := fun i j => by
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              have hsqi : a i ^ (2 * β) = (a i ^ β) ^ 2 := by
                rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (ha_nn i)]; congr 1; ring
              have hsqj : a j ^ (2 * β) = (a j ^ β) ^ 2 := by
                rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (ha_nn j)]; congr 1; ring
              rw [hsqi, hsqj]
              nlinarith [sq_nonneg (a i ^ β - a j ^ β)]
            calc ∑ i : d, ∑ j : d, a i ^ β * a j ^ β * ‖Utilde.val i j‖ ^ 2
              _ ≤ ∑ i : d, ∑ j : d, (1 / 2 : ℝ) * (a i ^ (2 * β) + a j ^ (2 * β)) * ‖Utilde.val i j‖ ^ 2 :=
                  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ham i j
              _ = (1 / 2 : ℝ) * (∑ i : d, a i ^ (2 * β) * (∑ j : d, ‖Utilde.val i j‖ ^ 2)) +
                  (1 / 2 : ℝ) * (∑ j : d, a j ^ (2 * β) * (∑ i : d, ‖Utilde.val i j‖ ^ 2)) := by
                  simp only [mul_add, add_mul, Finset.sum_add_distrib]
                  congr 1
                  · rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [Finset.mul_sum, Finset.mul_sum]
                    exact Finset.sum_congr rfl fun j _ => by ring
                  · rw [Finset.sum_comm, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [Finset.mul_sum, Finset.mul_sum]
                    exact Finset.sum_congr rfl fun i _ => by ring
              _ = ∑ i : d, a i ^ (2 * β) := by
                  simp only [unitary_row_norm_sq Utilde, unitary_col_norm_sq Utilde, mul_one]; ring
              _ = r ^ β := hsum_a
              _ = (r ^ (β / 2)) ^ 2 := by
                  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hr_pos.le]; congr 1; ring
          exact le_of_sq_le_sq hsq (Real.rpow_nonneg hr_pos.le _)
        exact htr_cs.trans (by rw [hW2, mul_one]; exact hA2)
      let θ : ℝ := 2 / β
      have hθ0 : 0 ≤ θ := div_nonneg (by norm_num) hβ0.le
      have hθ1 : θ ≤ 1 := by simp only [θ, div_le_one hβ0]; exact hβ2
      have h3l := hadamard_three_lines_unit_strip zero_lt_one (Real.rpow_pos_of_pos hr_pos _)
        hF_diff hF_bdd hleft hright hθ0 hθ1
      have hF_eval : F (θ : ℂ) = (N_AU : ℂ) := by
        have hAz_θ : Az (θ : ℂ) = A := by
          rw [hA_spec]
          apply congrArg (fun M => U_A.val * M * U_A.valᴴ)
          apply congrArg Matrix.diagonal
          funext i
          by_cases ha0 : a i = 0
          · simp [ha0]
          · rw [if_neg ha0]
            have hai : 0 < a i := lt_of_le_of_ne (ha_nn i) (Ne.symm ha0)
            have hexp : ((β : ℂ) * (θ : ℂ) / 2) = (1 : ℂ) := by
              have h1 : β * θ / 2 = 1 := by simp only [θ]; field_simp [hβ0.ne']
              exact_mod_cast h1
            rw [hexp, one_mul, ← Complex.ofReal_exp, Real.exp_log hai]
        have hWz_θ : Wz (θ : ℂ) = V_W.val * Matrix.diagonal (fun i => ((u i ^ (β - 1) : ℝ) : ℂ)) * U_W.valᴴ := by
          apply congrArg (fun M => V_W.val * M * U_W.valᴴ)
          apply congrArg Matrix.diagonal
          funext i
          by_cases hu0 : u i = 0
          · simp [hu0, Real.zero_rpow (by linarith : β - 1 ≠ 0)]
          · rw [if_neg hu0]
            have hui : 0 < u i := lt_of_le_of_ne (hu_nn i) (Ne.symm hu0)
            have hexp : (β : ℂ) * (1 - (θ : ℂ) / 2) = ((β - 1 : ℝ) : ℂ) := by
              have h1 : β * (1 - θ / 2) = β - 1 := by simp only [θ]; field_simp [hβ0.ne']
              exact_mod_cast h1
            rw [hexp, ← Complex.ofReal_mul, mul_comm (β - 1), ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hui]
        simp only [F, hAz_θ, hWz_θ, hAU]
        rw [trace_svd_dual_mul]
        have htr_real : ∑ i : d, ((u i ^ (β - 1) : ℝ) : ℂ) * (s i : ℂ) =
            ((∑ i : d, u i ^ (β - 1) * s i : ℝ) : ℂ) := by
          simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum]
        rw [htr_real]
        congr 1
        have hsum_u : ∑ i : d, u i ^ (β - 1) * s i = N_AU * ∑ i : d, u i ^ β := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hsu : s i = N_AU * u i := by simp only [u]; field_simp [hN_pos.ne']
          rw [hsu]
          by_cases hu0 : u i = 0
          · simp [hu0, Real.zero_rpow hβ0.ne']
          · have hui : 0 < u i := lt_of_le_of_ne (hu_nn i) (Ne.symm hu0)
            have hpow : u i ^ (β - 1) * u i = u i ^ β := by
              conv_lhs => rhs; rw [← Real.rpow_one (u i)]
              rw [← Real.rpow_add hui, sub_add_cancel]
            linear_combination N_AU * hpow
        rw [hsum_u, hu_sum, mul_one]
      rw [hF_eval, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN_pos, Real.one_rpow,
        one_mul, ← Real.rpow_mul hr_pos.le] at h3l
      have hexp1 : β / 2 * θ = 1 := by simp only [θ]; field_simp [hβ0.ne']
      rw [hexp1, Real.rpow_one] at h3l
      exact h3l

theorem genPowMat_isHermitian {d : Type*} [Fintype d] [DecidableEq d]
    (s : ℝ) (σ : Matrix d d ℂ) : (genPowMat s σ).IsHermitian := by
  unfold genPowMat
  split_ifs with h
  · exact (genPowHerm s ⟨σ, h⟩).H
  · exact Matrix.isHermitian_zero

theorem sandwichedOpMat_posSemidef {A E : Type*} [Fintype A] [DecidableEq A]
    [Fintype E] [DecidableEq E] (α : ℝ) (σ : Matrix E E ℂ)
    {ρ : Matrix (A × E) (A × E) ℂ} (hρ : ρ.PosSemidef) :
    (sandwichedOpMat α σ ρ).PosSemidef := by
  unfold sandwichedOpMat
  have hK : ((1 : Matrix A A ℂ) ⊗ₖ genPowMat ((1 - α) / (2 * α)) σ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      (genPowMat_isHermitian _ σ).eq]
  have heq : ((1 : Matrix A A ℂ) ⊗ₖ genPowMat ((1 - α) / (2 * α)) σ) * ρ *
      ((1 : Matrix A A ℂ) ⊗ₖ genPowMat ((1 - α) / (2 * α)) σ) =
      ((1 : Matrix A A ℂ) ⊗ₖ genPowMat ((1 - α) / (2 * α)) σ) * ρ *
      ((1 : Matrix A A ℂ) ⊗ₖ genPowMat ((1 - α) / (2 * α)) σ)ᴴ := by rw [hK.eq]
  rw [heq]
  exact hρ.mul_mul_conjTranspose_same _

theorem renyi_schatten_interpolation_core {A B E : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] {H : Type*} (p : PMF H)
    (N : H → (Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)) (α : ℝ) (hα1 : 1 < α) (hα2 : α ≤ 2)
    (Y : Matrix (A × E) (A × E) ℂ) (hY : Y.PosSemidef) (hnorm : schattenNorm α Y = 1)
    (U_Y : Matrix.unitaryGroup (A × E) ℂ) (ev : (A × E) → ℝ) (hev_nn : ∀ i, 0 ≤ ev i)
    (hY_spec : Y = U_Y.val * Matrix.diagonal (fun i => (ev i : ℂ)) * U_Y.valᴴ)
    (P : Matrix (A × E) (A × E) ℂ → Prop)
    (hPY : ∀ g : ℝ → ℂ, P (U_Y.val * Matrix.diagonal (fun i => g (ev i)) * U_Y.valᴴ)) :
    ∑' h, p h * ENNReal.ofReal (schattenNorm α (tensorIdMap (N h) Y)) ≤
      (⨆ η : {η : Matrix (A × E) (A × E) ℂ //
            IsNormalMat η ∧ P η ∧ schattenNorm 1 η = 1},
          ∑' h, p h * ENNReal.ofReal (schattenNorm 1 (tensorIdMap (N h) η.1))) ^ (2 / α - 1) *
        (⨆ η : {η : Matrix (A × E) (A × E) ℂ //
            IsNormalMat η ∧ P η ∧ schattenNorm 2 η = 1},
          ∑' h, p h * ENNReal.ofReal (schattenNorm 2 (tensorIdMap (N h) η.1))) ^ (2 * ((α - 1) / α)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  set M₁ := ⨆ η : {η : Matrix (A × E) (A × E) ℂ //
      IsNormalMat η ∧ P η ∧ schattenNorm 1 η = 1},
    ∑' h, p h * ENNReal.ofReal (schattenNorm 1 (tensorIdMap (N h) η.1))
  set M₂ := ⨆ η : {η : Matrix (A × E) (A × E) ℂ //
      IsNormalMat η ∧ P η ∧ schattenNorm 2 η = 1},
    ∑' h, p h * ENNReal.ofReal (schattenNorm 2 (tensorIdMap (N h) η.1))
  have hH : Y.IsHermitian := hY.isHermitian
  have hY_norm_sum : ∑ i : A × E, ev i ^ α = 1 := by
    have hs := schattenNorm_eq_sum_rpow_of_svd (p := α) hev_nn hY_spec
    rw [hnorm] at hs
    have h1 := congrArg (fun x : ℝ => x ^ α) hs
    simp only [Real.one_rpow] at h1
    rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hev_nn i) α),
      one_div_mul_cancel hα0.ne', Real.rpow_one] at h1
    exact h1.symm
  have hY_ne0 : Y ≠ 0 := by
    intro h0; rw [h0, schattenNorm_zero hα0] at hnorm; norm_num at hnorm
  have hY_normal : IsNormalMat Y := by
    unfold IsNormalMat; rw [hH.eq]
  have hY_P : P Y := by
    rw [hY_spec]; exact hPY (fun x => (x : ℂ))
  rcases eq_or_lt_of_le hα2 with rfl | hα2_lt
  · have he1 : (2 : ℝ) / 2 - 1 = 0 := by norm_num
    have he2 : 2 * (((2 : ℝ) - 1) / 2) = 1 := by norm_num
    rw [he1, he2, ENNReal.rpow_zero, one_mul, ENNReal.rpow_one]
    exact le_iSup (fun η : {η : Matrix (A × E) (A × E) ℂ //
      IsNormalMat η ∧ P η ∧ schattenNorm 2 η = 1} =>
      ∑' h, p h * ENNReal.ofReal (schattenNorm 2 (tensorIdMap (N h) η.1)))
      ⟨Y, hY_normal, hY_P, hnorm⟩
  · have hθ1_pos : 0 < 2 / α - 1 := by rw [sub_pos, one_lt_div hα0]; exact hα2_lt
    have hθ2_pos : 0 < 2 * ((α - 1) / α) := mul_pos (by norm_num) (div_pos (sub_pos.mpr hα1) hα0)
    by_cases hM1_0 : M₁ = 0
    · have hY1_pos : 0 < schattenNorm 1 Y :=
        lt_of_le_of_ne (schattenNorm_nonneg Y)
          (Ne.symm ((schattenNorm_eq_zero_iff zero_lt_one Y).not.mpr hY_ne0))
      let η₁ : Matrix (A × E) (A × E) ℂ := ((schattenNorm 1 Y)⁻¹ : ℂ) • Y
      have hη₁_norm : schattenNorm 1 η₁ = 1 := by
        rw [schattenNorm_smul zero_lt_one, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hY1_pos, inv_mul_cancel₀ hY1_pos.ne']
      have hη₁_normal : IsNormalMat η₁ := by
        unfold IsNormalMat
        have hYn : Y * Yᴴ = Yᴴ * Y := hY_normal
        simp only [η₁, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hYn]
        rw [smul_comm]
      have hη₁_P : P η₁ := by
        have heq : η₁ = U_Y.val * Matrix.diagonal (fun i => ((schattenNorm 1 Y)⁻¹ : ℂ) * (ev i : ℂ)) * U_Y.valᴴ := by
          simp only [η₁, hY_spec]
          rw [← Matrix.smul_mul, ← Matrix.mul_smul]
          congr 2; ext i j; simp [Matrix.smul_apply, Matrix.diagonal_apply]
        rw [heq]; exact hPY (fun x => ((schattenNorm 1 Y)⁻¹ : ℂ) * (x : ℂ))
      have hle0 : ∑' h, p h * ENNReal.ofReal (schattenNorm 1 (tensorIdMap (N h) η₁)) = 0 :=
        le_antisymm ((le_iSup (fun η : {η // IsNormalMat η ∧ P η ∧ schattenNorm 1 η = 1} =>
          ∑' h, p h * ENNReal.ofReal (schattenNorm 1 (tensorIdMap (N h) η.1)))
          ⟨η₁, hη₁_normal, hη₁_P, hη₁_norm⟩).trans_eq hM1_0) bot_le
      have hterm0 : ∀ h, p h * ENNReal.ofReal (schattenNorm α (tensorIdMap (N h) Y)) = 0 := fun h => by
        by_cases hp0 : p h = 0
        · simp [hp0]
        · have hterm1 : p h * ENNReal.ofReal (schattenNorm 1 (tensorIdMap (N h) η₁)) = 0 :=
            le_antisymm ((ENNReal.le_tsum h).trans_eq hle0) bot_le
          have hof0 : ENNReal.ofReal (schattenNorm 1 (tensorIdMap (N h) η₁)) = 0 :=
            (mul_eq_zero.mp hterm1).resolve_left hp0
          have hsn0 : schattenNorm 1 (tensorIdMap (N h) η₁) = 0 :=
            le_antisymm (ENNReal.ofReal_eq_zero.mp hof0) (schattenNorm_nonneg _)
          have hNη0 : tensorIdMap (N h) η₁ = 0 := (schattenNorm_eq_zero_iff zero_lt_one _).mp hsn0
          have hNY0 : tensorIdMap (N h) Y = 0 := by
            have hlin : tensorIdMap (N h) η₁ = ((schattenNorm 1 Y)⁻¹ : ℂ) • tensorIdMap (N h) Y :=
              (tensorIdLin (N h)).map_smul _ Y
            rw [hlin] at hNη0
            exact (smul_eq_zero.mp hNη0).resolve_left (inv_ne_zero (Complex.ofReal_ne_zero.mpr hY1_pos.ne'))
          rw [hNY0, schattenNorm_zero hα0, ENNReal.ofReal_zero, mul_zero]
      rw [tsum_congr hterm0, tsum_zero]; exact bot_le
    · by_cases hM2_0 : M₂ = 0
      · have hY2_pos : 0 < schattenNorm 2 Y :=
          lt_of_le_of_ne (schattenNorm_nonneg Y)
            (Ne.symm ((schattenNorm_eq_zero_iff (by norm_num) Y).not.mpr hY_ne0))
        let η₂ : Matrix (A × E) (A × E) ℂ := ((schattenNorm 2 Y)⁻¹ : ℂ) • Y
        have hη₂_norm : schattenNorm 2 η₂ = 1 := by
          rw [schattenNorm_smul (by norm_num), norm_inv, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hY2_pos, inv_mul_cancel₀ hY2_pos.ne']
        have hη₂_normal : IsNormalMat η₂ := by
          unfold IsNormalMat
          have hYn : Y * Yᴴ = Yᴴ * Y := hY_normal
          simp only [η₂, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hYn]
          rw [smul_comm]
        have hη₂_P : P η₂ := by
          have heq : η₂ = U_Y.val * Matrix.diagonal (fun i => ((schattenNorm 2 Y)⁻¹ : ℂ) * (ev i : ℂ)) * U_Y.valᴴ := by
            simp only [η₂, hY_spec]
            rw [← Matrix.smul_mul, ← Matrix.mul_smul]
            congr 2; ext i j; simp [Matrix.smul_apply, Matrix.diagonal_apply]
          rw [heq]; exact hPY (fun x => ((schattenNorm 2 Y)⁻¹ : ℂ) * (x : ℂ))
        have hle0 : ∑' h, p h * ENNReal.ofReal (schattenNorm 2 (tensorIdMap (N h) η₂)) = 0 :=
          le_antisymm ((le_iSup (fun η : {η // IsNormalMat η ∧ P η ∧ schattenNorm 2 η = 1} =>
            ∑' h, p h * ENNReal.ofReal (schattenNorm 2 (tensorIdMap (N h) η.1)))
            ⟨η₂, hη₂_normal, hη₂_P, hη₂_norm⟩).trans_eq hM2_0) bot_le
        have hterm0 : ∀ h, p h * ENNReal.ofReal (schattenNorm α (tensorIdMap (N h) Y)) = 0 := fun h => by
          by_cases hp0 : p h = 0
          · simp [hp0]
          · have hterm2 : p h * ENNReal.ofReal (schattenNorm 2 (tensorIdMap (N h) η₂)) = 0 :=
              le_antisymm ((ENNReal.le_tsum h).trans_eq hle0) bot_le
            have hof0 : ENNReal.ofReal (schattenNorm 2 (tensorIdMap (N h) η₂)) = 0 :=
              (mul_eq_zero.mp hterm2).resolve_left hp0
            have hsn0 : schattenNorm 2 (tensorIdMap (N h) η₂) = 0 :=
              le_antisymm (ENNReal.ofReal_eq_zero.mp hof0) (schattenNorm_nonneg _)
            have hNη0 : tensorIdMap (N h) η₂ = 0 := (schattenNorm_eq_zero_iff (by norm_num) _).mp hsn0
            have hNY0 : tensorIdMap (N h) Y = 0 := by
              have hlin : tensorIdMap (N h) η₂ = ((schattenNorm 2 Y)⁻¹ : ℂ) • tensorIdMap (N h) Y :=
                (tensorIdLin (N h)).map_smul _ Y
              rw [hlin] at hNη0
              exact (smul_eq_zero.mp hNη0).resolve_left (inv_ne_zero (Complex.ofReal_ne_zero.mpr hY2_pos.ne'))
            rw [hNY0, schattenNorm_zero hα0, ENNReal.ofReal_zero, mul_zero]
        rw [tsum_congr hterm0, tsum_zero]; exact bot_le
      · by_cases hM1_top : M₁ = ⊤
        · rw [hM1_top, ENNReal.top_rpow_of_pos hθ1_pos]
          have h2ne : M₂ ^ (2 * ((α - 1) / α)) ≠ 0 := by
            intro h0
            exact hM2_0 ((ENNReal.rpow_eq_zero_iff.mp h0).resolve_right (fun ⟨_, hlt⟩ => by linarith)).1
          rw [ENNReal.top_mul h2ne]; exact le_top
        · by_cases hM2_top : M₂ = ⊤
          · rw [hM2_top, ENNReal.top_rpow_of_pos hθ2_pos]
            have h1ne : M₁ ^ (2 / α - 1) ≠ 0 := by
              intro h0
              exact hM1_0 ((ENNReal.rpow_eq_zero_iff.mp h0).resolve_right (fun ⟨_, hlt⟩ => by linarith)).1
            rw [ENNReal.mul_top h1ne]; exact le_top
          · set m₁ : ℝ := M₁.toReal
            set m₂ : ℝ := M₂.toReal
            have hm₁ : 0 < m₁ := ENNReal.toReal_pos hM1_0 hM1_top
            have hm₂ : 0 < m₂ := ENNReal.toReal_pos hM2_0 hM2_top
            rw [ENNReal.tsum_eq_iSup_sum]
            refine iSup_le fun S => ?_
            let Xz : ℂ → Matrix (A × E) (A × E) ℂ := fun z =>
              U_Y.val * Matrix.diagonal (fun i =>
                if ev i = 0 then 0 else Complex.exp ((α : ℂ) * (1 - z / 2) * (Real.log (ev i) : ℂ))) * U_Y.valᴴ
            have hXz_normal : ∀ z, IsNormalMat (Xz z) := fun z => by
              unfold IsNormalMat
              let dz : A × E → ℂ := fun i =>
                if ev i = 0 then 0 else Complex.exp ((α : ℂ) * (1 - z / 2) * (Real.log (ev i) : ℂ))
              have hXz_eq : Xz z = U_Y.val * Matrix.diagonal dz * U_Y.valᴴ := rfl
              have hXz_adj : (Xz z)ᴴ = U_Y.val * Matrix.diagonal (star dz) * U_Y.valᴴ := by
                rw [hXz_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
                  Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
              rw [hXz_eq, hXz_adj]
              calc U_Y.val * Matrix.diagonal dz * U_Y.valᴴ * (U_Y.val * Matrix.diagonal (star dz) * U_Y.valᴴ)
                _ = U_Y.val * (Matrix.diagonal dz * ((U_Y.valᴴ * U_Y.val) * Matrix.diagonal (star dz))) * U_Y.valᴴ := by
                    simp only [Matrix.mul_assoc]
                _ = U_Y.val * (Matrix.diagonal dz * Matrix.diagonal (star dz)) * U_Y.valᴴ := by
                    rw [unitary_conj_mul U_Y, Matrix.one_mul]
                _ = U_Y.val * (Matrix.diagonal (star dz) * Matrix.diagonal dz) * U_Y.valᴴ := by
                    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
                    congr 2; congr 1; funext i; exact mul_comm _ _
                _ = U_Y.val * (Matrix.diagonal (star dz) * ((U_Y.valᴴ * U_Y.val) * Matrix.diagonal dz)) * U_Y.valᴴ := by
                    rw [unitary_conj_mul U_Y, Matrix.one_mul]
                _ = U_Y.val * Matrix.diagonal (star dz) * U_Y.valᴴ * (U_Y.val * Matrix.diagonal dz * U_Y.valᴴ) := by
                    simp only [Matrix.mul_assoc]
            have hXz_P : ∀ z, P (Xz z) := fun z =>
              hPY (fun x => if x = 0 then 0 else Complex.exp ((α : ℂ) * (1 - z / 2) * (Real.log x : ℂ)))
            let R : H → Matrix (B × E) (B × E) ℂ := fun h => tensorIdMap (N h) Y
            choose U_h V_h s_h hs_h_nn hR_svd using fun h => svd_exists (R h)
            let u_h : H → (B × E) → ℝ := fun h i =>
              if R h = 0 then 0 else s_h h i / schattenNorm α (R h)
            let Zh : H → ℂ → Matrix (B × E) (B × E) ℂ := fun h z =>
              (V_h h).val * Matrix.diagonal (fun i =>
                if u_h h i = 0 then 0 else Complex.exp (((α : ℂ) * z / 2) * (Real.log (u_h h i) : ℂ))) * (U_h h).valᴴ
            let F : ℂ → ℂ := fun z =>
              ∑ h ∈ S, ((p h).toReal : ℂ) * (Zh h z * tensorIdMap (N h) (Xz z)).trace
            have hXz_apply : ∀ z i j, Xz z i j = ∑ k : A × E, U_Y.val i k *
                (if ev k = 0 then 0 else Complex.exp ((α : ℂ) * (1 - z / 2) * (Real.log (ev k) : ℂ))) *
                star (U_Y.val j k) := fun z i j => by
              simp only [Xz]
              rw [Matrix.mul_apply]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
            have hZh_apply : ∀ h z i j, Zh h z i j = ∑ k : B × E, (V_h h).val i k *
                (if u_h h k = 0 then 0 else Complex.exp (((α : ℂ) * z / 2) * (Real.log (u_h h k) : ℂ))) *
                star ((U_h h).val j k) := fun h z i j => by
              simp only [Zh]
              rw [Matrix.mul_apply]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
            have hXz_diff : ∀ i j, Differentiable ℂ (fun z => Xz z i j) := fun i j => by
              simp_rw [hXz_apply]
              refine Differentiable.fun_sum fun k _ => ?_
              by_cases he0 : ev k = 0
              · simp only [if_pos he0, mul_zero, zero_mul]; exact differentiable_const 0
              · simp only [if_neg he0]
                have h1 : Differentiable ℂ (fun z : ℂ =>
                    Complex.exp ((α : ℂ) * (1 - z / 2) * (Real.log (ev k) : ℂ))) :=
                  ((((differentiable_const (1 : ℂ)).sub (differentiable_id.div_const 2)).const_mul _).mul_const _).cexp
                exact (h1.const_mul _).mul_const _
            have hZh_diff : ∀ h i j, Differentiable ℂ (fun z => Zh h z i j) := fun h i j => by
              simp_rw [hZh_apply]
              refine Differentiable.fun_sum fun k _ => ?_
              by_cases hu0 : u_h h k = 0
              · simp only [if_pos hu0, mul_zero, zero_mul]; exact differentiable_const 0
              · simp only [if_neg hu0]
                have h1 : Differentiable ℂ (fun z : ℂ =>
                    Complex.exp (((α : ℂ) * z / 2) * (Real.log (u_h h k) : ℂ))) :=
                  (((differentiable_id.const_mul _).div_const 2).mul_const _).cexp
                exact (h1.const_mul _).mul_const _
            have hNX_diff : ∀ h i j, Differentiable ℂ (fun z => tensorIdMap (N h) (Xz z) i j) := fun h i j => by
              have hlin : ∀ z, tensorIdMap (N h) (Xz z) i j =
                  ∑ a₁ : A, ∑ a₂ : A, Xz z (a₁, i.2) (a₂, j.2) *
                    (N h) (Matrix.single a₁ a₂ (1 : ℂ)) i.1 j.1 := fun z => by
                change (N h) (fun a₁ a₂ => Xz z (a₁, i.2) (a₂, j.2)) i.1 j.1 = _
                conv_lhs => rw [MatrixMap.matrix_eq_sum_single (fun a₁ a₂ => Xz z (a₁, i.2) (a₂, j.2))]
                simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
              simp_rw [hlin]
              exact Differentiable.fun_sum fun a₁ _ => Differentiable.fun_sum fun a₂ _ =>
                (hXz_diff _ _).mul (differentiable_const _)
            have hF_diff : Differentiable ℂ F := by
              refine Differentiable.fun_sum fun h _ => (differentiable_const _).mul ?_
              simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
              exact Differentiable.fun_sum fun i _ => Differentiable.fun_sum fun j _ =>
                (hZh_diff h i j).mul (hNX_diff h j i)
            have hF_bdd : ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖F z‖ ≤ C := by
              have hX_bdd : ∃ C_X : ℝ, 0 ≤ C_X ∧ ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ∀ i j, ‖Xz z i j‖ ≤ C_X := by
                let K_X : ℝ := ∑ i : A × E, ∑ j : A × E, ∑ k : A × E,
                  ‖U_Y.val i k‖ * max (ev k ^ α) (ev k ^ (α / 2)) * ‖U_Y.val j k‖
                have hKX_term_nn : ∀ i j k : A × E,
                    0 ≤ ‖U_Y.val i k‖ * max (ev k ^ α) (ev k ^ (α / 2)) * ‖U_Y.val j k‖ := fun i j k =>
                  mul_nonneg (mul_nonneg (norm_nonneg _)
                    (le_max_of_le_left (Real.rpow_nonneg (hev_nn k) _))) (norm_nonneg _)
                have hKX_nn : 0 ≤ K_X :=
                  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
                    Finset.sum_nonneg fun k _ => hKX_term_nn i j k
                refine ⟨K_X, hKX_nn, fun z hz0 hz1 i j => ?_⟩
                have h1 : ‖Xz z i j‖ ≤ ∑ k : A × E, ‖U_Y.val i k‖ * max (ev k ^ α) (ev k ^ (α / 2)) * ‖U_Y.val j k‖ := by
                  rw [hXz_apply]
                  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
                  rw [norm_mul, norm_mul, norm_star]
                  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (norm_nonneg _)
                  by_cases he0 : ev k = 0
                  · rw [if_pos he0, norm_zero]; exact le_max_of_le_left (Real.rpow_nonneg (hev_nn k) _)
                  · rw [if_neg he0, Complex.norm_exp]
                    have hek : 0 < ev k := lt_of_le_of_ne (hev_nn k) (Ne.symm he0)
                    have hre : ((α : ℂ) * (1 - z / 2) * (Real.log (ev k) : ℂ)).re =
                        Real.log (ev k) * (α * (1 - z.re / 2)) := by
                      simp [Complex.mul_re, Complex.sub_re, Complex.div_ofNat_re]; ring
                    rw [hre, ← Real.rpow_def_of_pos hek]
                    rcases le_total 1 (ev k) with hge | hle
                    · exact le_trans (Real.rpow_le_rpow_of_exponent_le hge (by nlinarith)) (le_max_left _ _)
                    · exact le_trans (Real.rpow_le_rpow_of_exponent_ge hek hle (by nlinarith)) (le_max_right _ _)
                exact h1.trans (entry_le_double_sum
                  (fun i' j' => ∑ k : A × E, ‖U_Y.val i' k‖ * max (ev k ^ α) (ev k ^ (α / 2)) * ‖U_Y.val j' k‖)
                  (fun i' j' => Finset.sum_nonneg fun k _ => hKX_term_nn i' j' k) i j)
              obtain ⟨C_X, hC_X_nn, hC_X⟩ := hX_bdd
              have hterm_bdd : ∀ h : H, ∃ C_h : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 →
                  ‖((p h).toReal : ℂ) * (Zh h z * tensorIdMap (N h) (Xz z)).trace‖ ≤ C_h := fun h => by
                let fZ : (B × E) → (B × E) → ℝ := fun i j =>
                  ∑ k : B × E, ‖(V_h h).val i k‖ * max 1 (u_h h k ^ (α / 2)) * ‖(U_h h).val j k‖
                let fN : (B × E) → (B × E) → ℝ := fun i j =>
                  ∑ a₁ : A, ∑ a₂ : A, C_X * ‖(N h) (Matrix.single a₁ a₂ (1 : ℂ)) i.1 j.1‖
                let K_Z : ℝ := ∑ i : B × E, ∑ j : B × E, fZ i j
                let K_N : ℝ := ∑ i : B × E, ∑ j : B × E, fN i j
                have hfZ_nn : ∀ i j, 0 ≤ fZ i j := fun i j =>
                  Finset.sum_nonneg fun k _ =>
                    mul_nonneg (mul_nonneg (norm_nonneg _) (le_max_of_le_left zero_le_one)) (norm_nonneg _)
                have hfN_nn : ∀ i j, 0 ≤ fN i j := fun i j =>
                  Finset.sum_nonneg fun a₁ _ => Finset.sum_nonneg fun a₂ _ =>
                    mul_nonneg hC_X_nn (norm_nonneg _)
                have hKZ_nn : 0 ≤ K_Z :=
                  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hfZ_nn i j
                refine ⟨(p h).toReal * ((Fintype.card (B × E) : ℝ) ^ 2 * K_Z * K_N), fun z hz0 hz1 => ?_⟩
                have hZ_ent : ∀ i j, ‖Zh h z i j‖ ≤ K_Z := fun i j => by
                  have h1 : ‖Zh h z i j‖ ≤ fZ i j := by
                    rw [hZh_apply]
                    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
                    rw [norm_mul, norm_mul, norm_star]
                    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (norm_nonneg _)
                    by_cases hu0 : u_h h k = 0
                    · rw [if_pos hu0, norm_zero]; exact le_max_of_le_left zero_le_one
                    · rw [if_neg hu0, Complex.norm_exp]
                      have huk_nn : 0 ≤ u_h h k := by
                        simp only [u_h]; split_ifs
                        · exact le_rfl
                        · exact div_nonneg (hs_h_nn h k) (schattenNorm_nonneg _)
                      have huk : 0 < u_h h k := lt_of_le_of_ne huk_nn (Ne.symm hu0)
                      have hre : (((α : ℂ) * z / 2) * (Real.log (u_h h k) : ℂ)).re =
                          Real.log (u_h h k) * (α * z.re / 2) := by
                        simp [Complex.mul_re, Complex.div_ofNat_re]; ring
                      rw [hre, ← Real.rpow_def_of_pos huk]
                      rcases le_total 1 (u_h h k) with hge | hle
                      · exact le_trans (Real.rpow_le_rpow_of_exponent_le hge (by nlinarith)) (le_max_right _ _)
                      · exact le_trans (Real.rpow_le_rpow_of_exponent_ge huk hle (by nlinarith : (0 : ℝ) ≤ α * z.re / 2))
                          (by rw [Real.rpow_zero]; exact le_max_left _ _)
                  exact h1.trans (entry_le_double_sum fZ hfZ_nn i j)
                have hN_ent : ∀ i j, ‖tensorIdMap (N h) (Xz z) i j‖ ≤ K_N := fun i j => by
                  have hlin : tensorIdMap (N h) (Xz z) i j =
                      ∑ a₁ : A, ∑ a₂ : A, Xz z (a₁, i.2) (a₂, j.2) *
                        (N h) (Matrix.single a₁ a₂ (1 : ℂ)) i.1 j.1 := by
                    change (N h) (fun a₁ a₂ => Xz z (a₁, i.2) (a₂, j.2)) i.1 j.1 = _
                    conv_lhs => rw [MatrixMap.matrix_eq_sum_single (fun a₁ a₂ => Xz z (a₁, i.2) (a₂, j.2))]
                    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
                  rw [hlin]
                  have h1 : ‖∑ a₁ : A, ∑ a₂ : A, Xz z (a₁, i.2) (a₂, j.2) *
                        (N h) (Matrix.single a₁ a₂ (1 : ℂ)) i.1 j.1‖ ≤ fN i j := by
                    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a₁ _ =>
                      (norm_sum_le _ _).trans (Finset.sum_le_sum fun a₂ _ => ?_))
                    rw [norm_mul]
                    exact mul_le_mul_of_nonneg_right (hC_X z hz0 hz1 _ _) (norm_nonneg _)
                  exact h1.trans (entry_le_double_sum fN hfN_nn i j)
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
                refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
                calc ‖∑ i : B × E, ∑ j : B × E, Zh h z i j * tensorIdMap (N h) (Xz z) j i‖
                  _ ≤ ∑ i : B × E, ∑ j : B × E, ‖Zh h z i j‖ * ‖tensorIdMap (N h) (Xz z) j i‖ :=
                      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
                        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by rw [norm_mul]))
                  _ ≤ ∑ i : B × E, ∑ j : B × E, K_Z * K_N :=
                      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
                        mul_le_mul (hZ_ent i j) (hN_ent j i) (norm_nonneg _) hKZ_nn
                  _ = (Fintype.card (B × E) : ℝ) ^ 2 * K_Z * K_N := by
                      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
              choose C_h hC_h using hterm_bdd
              refine ⟨∑ h ∈ S, C_h h, fun z hz0 hz1 => ?_⟩
              exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => hC_h h z hz0 hz1)
            obtain ⟨C_F, hF_unif⟩ := hF_bdd
            have hleft : ∀ t : ℝ, ‖F (Complex.I * (t : ℂ))‖ ≤ m₁ := fun t => by
              let z := Complex.I * (t : ℂ)
              have hX1 : schattenNorm 1 (Xz z) = 1 := by
                rw [schattenNorm_unitary_diag_unitary U_Y U_Y _]
                simp only [Real.rpow_one, div_one]
                have hterm : ∀ i : A × E,
                    ‖if ev i = 0 then (0 : ℂ) else Complex.exp ((α : ℂ) * (1 - z / 2) * (Real.log (ev i) : ℂ))‖ =
                      ev i ^ α := fun i => by
                  by_cases he0 : ev i = 0
                  · simp [he0, Real.zero_rpow hα0.ne']
                  · rw [if_neg he0, Complex.norm_exp]
                    have hei : 0 < ev i := lt_of_le_of_ne (hev_nn i) (Ne.symm he0)
                    have hre : ((α : ℂ) * (1 - z / 2) * (Real.log (ev i) : ℂ)).re =
                        Real.log (ev i) * α := by
                      simp [z, Complex.mul_re, Complex.sub_re, Complex.div_ofNat_re]; ring
                    rw [hre, ← Real.rpow_def_of_pos hei]
                simp_rw [hterm]
                exact hY_norm_sum
              have hstep : ‖F z‖ ≤ ∑ h ∈ S, (p h).toReal * schattenNorm 1 (tensorIdMap (N h) (Xz z)) := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => ?_)
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
                refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                let dZ : (B × E) → ℂ := fun i =>
                  star (if u_h h i = 0 then (0 : ℂ) else Complex.exp (((α : ℂ) * z / 2) * (Real.log (u_h h i) : ℂ)))
                let αZ : (B × E) → ℂ := fun i => if dZ i = 0 then 1 else dZ i / (‖dZ i‖ : ℂ)
                have hαZ : ∀ i, star (αZ i) * αZ i = 1 := fun i => by
                  by_cases hi : dZ i = 0
                  · simp [αZ, hi]
                  · have hn : ‖αZ i‖ = 1 := by simp [αZ, hi, div_self (norm_ne_zero_iff.mpr hi)]
                    rw [Complex.star_def, Complex.conj_mul', hn]; simp
                let Dα : Matrix.unitaryGroup (B × E) ℂ := ⟨Matrix.diagonal αZ, unitary_diag_norm αZ hαZ⟩
                have hZsvd : (Zh h z)ᴴ = (U_h h * Dα).val *
                    Matrix.diagonal (fun i => (‖dZ i‖ : ℂ)) * (V_h h).valᴴ := by
                  have hZh : (Zh h z)ᴴ = (U_h h).val * Matrix.diagonal dZ * (V_h h).valᴴ := by
                    simp only [Zh, dZ, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
                      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]; rfl
                  rw [hZh]
                  change (U_h h).val * Matrix.diagonal dZ * (V_h h).valᴴ =
                    (U_h h).val * Matrix.diagonal αZ * Matrix.diagonal (fun i => (‖dZ i‖ : ℂ)) * (V_h h).valᴴ
                  rw [Matrix.mul_assoc (U_h h).val (Matrix.diagonal αZ), Matrix.diagonal_mul_diagonal]
                  congr 2; congr 1; funext i
                  by_cases hi : dZ i = 0
                  · simp [αZ, hi]
                  · simp only [αZ, if_neg hi]
                    exact (div_mul_cancel₀ (dZ i) (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hi))).symm
                have hdZ_le : ∀ i, ‖dZ i‖ ≤ 1 := fun i => by
                  simp only [dZ, norm_star]
                  by_cases hu0 : u_h h i = 0
                  · simp [hu0]
                  · rw [if_neg hu0, Complex.norm_exp]
                    have hre : (((α : ℂ) * z / 2) * (Real.log (u_h h i) : ℂ)).re = 0 := by
                      simp [z, Complex.mul_re, Complex.div_ofNat_re]
                    rw [hre, Real.exp_zero]
                simpa [Matrix.conjTranspose_conjTranspose] using
                  norm_trace_conjTranspose_mul_le_one_of_svd_le
                    (X := tensorIdMap (N h) (Xz z)) (Y := (Zh h z)ᴴ)
                    (t := fun i => ‖dZ i‖) (M := 1) (fun i => norm_nonneg _) hdZ_le hZsvd
              have hS_le : ENNReal.ofReal (∑ h ∈ S, (p h).toReal * schattenNorm 1 (tensorIdMap (N h) (Xz z))) ≤ M₁ := by
                rw [ENNReal.ofReal_sum_of_nonneg fun h _ =>
                  mul_nonneg ENNReal.toReal_nonneg (schattenNorm_nonneg _)]
                have hconv : ∑ h ∈ S, ENNReal.ofReal ((p h).toReal * schattenNorm 1 (tensorIdMap (N h) (Xz z))) =
                    ∑ h ∈ S, p h * ENNReal.ofReal (schattenNorm 1 (tensorIdMap (N h) (Xz z))) :=
                  Finset.sum_congr rfl fun h _ => by
                    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (p.apply_ne_top h)]
                rw [hconv]
                exact (ENNReal.sum_le_tsum S).trans
                  (le_iSup (fun η : {η // IsNormalMat η ∧ P η ∧ schattenNorm 1 η = 1} =>
                    ∑' h, p h * ENNReal.ofReal (schattenNorm 1 (tensorIdMap (N h) η.1)))
                    ⟨Xz z, hXz_normal z, hXz_P z, hX1⟩)
              have hreal := ENNReal.toReal_mono hM1_top hS_le
              rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun h _ =>
                mul_nonneg ENNReal.toReal_nonneg (schattenNorm_nonneg _))] at hreal
              exact hstep.trans hreal
            have hright : ∀ t : ℝ, ‖F (1 + Complex.I * (t : ℂ))‖ ≤ m₂ := fun t => by
              let z := 1 + Complex.I * (t : ℂ)
              have hX2 : schattenNorm 2 (Xz z) = 1 := by
                rw [schattenNorm_unitary_diag_unitary U_Y U_Y _]
                have hterm : ∀ i : A × E,
                    ‖if ev i = 0 then (0 : ℂ) else Complex.exp ((α : ℂ) * (1 - z / 2) * (Real.log (ev i) : ℂ))‖ ^ (2 : ℝ) =
                      ev i ^ α := fun i => by
                  by_cases he0 : ev i = 0
                  · simp [he0, Real.zero_rpow hα0.ne']
                  · rw [if_neg he0, Complex.norm_exp]
                    have hei : 0 < ev i := lt_of_le_of_ne (hev_nn i) (Ne.symm he0)
                    have hre : ((α : ℂ) * (1 - z / 2) * (Real.log (ev i) : ℂ)).re =
                        Real.log (ev i) * (α / 2) := by
                      simp only [z, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.one_im,
                        Complex.add_re, Complex.add_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
                        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
                        mul_zero, zero_mul, sub_zero, add_zero, zero_add, one_mul]
                      ring
                    rw [hre, ← Real.rpow_def_of_pos hei, ← Real.rpow_mul hei.le]
                    congr 1; ring
                simp_rw [hterm, hY_norm_sum, Real.one_rpow]
              have hstep : ‖F z‖ ≤ ∑ h ∈ S, (p h).toReal * schattenNorm 2 (tensorIdMap (N h) (Xz z)) := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => ?_)
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
                refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                have hcs : ‖(Zh h z * tensorIdMap (N h) (Xz z)).trace‖ ≤
                    schattenNorm 2 (tensorIdMap (N h) (Xz z)) * schattenNorm 2 (Zh h z)ᴴ := by
                  simpa [Matrix.conjTranspose_conjTranspose] using
                    norm_trace_conjTranspose_mul_le_two (tensorIdMap (N h) (Xz z)) (Zh h z)ᴴ
                have hZ2_le : schattenNorm 2 (Zh h z)ᴴ ≤ 1 := by
                  by_cases hR0 : R h = 0
                  · have hZ0 : Zh h z = 0 := by
                      have hd0 : Matrix.diagonal (fun i =>
                          if u_h h i = 0 then (0 : ℂ) else Complex.exp (((α : ℂ) * z / 2) * (Real.log (u_h h i) : ℂ))) = 0 := by
                        ext i j; simp [Matrix.diagonal_apply, u_h, hR0]
                      simp only [Zh, hd0, Matrix.mul_zero, Matrix.zero_mul]
                    rw [hZ0, Matrix.conjTranspose_zero, schattenNorm_zero (by norm_num)]; exact zero_le_one
                  · have hZh : (Zh h z)ᴴ = (U_h h).val * Matrix.diagonal (fun i =>
                        star (if u_h h i = 0 then (0 : ℂ) else Complex.exp (((α : ℂ) * z / 2) * (Real.log (u_h h i) : ℂ)))) * (V_h h).valᴴ := by
                      simp only [Zh, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
                        Matrix.diagonal_conjTranspose, Matrix.mul_assoc]; rfl
                    rw [hZh, schattenNorm_unitary_diag_unitary (U_h h) (V_h h) _]
                    have hRpos : 0 < schattenNorm α (R h) :=
                      lt_of_le_of_ne (schattenNorm_nonneg _)
                        (Ne.symm ((schattenNorm_eq_zero_iff hα0 _).not.mpr hR0))
                    have hterm : ∀ i : B × E,
                        ‖star (if u_h h i = 0 then (0 : ℂ) else Complex.exp (((α : ℂ) * z / 2) * (Real.log (u_h h i) : ℂ)))‖ ^ (2 : ℝ) =
                          u_h h i ^ α := fun i => by
                      rw [norm_star]
                      by_cases hu0 : u_h h i = 0
                      · simp [hu0, Real.zero_rpow hα0.ne']
                      · rw [if_neg hu0, Complex.norm_exp]
                        have hui : 0 < u_h h i := by
                          have hnn : 0 ≤ u_h h i := by
                            simp only [u_h, if_neg hR0]; exact div_nonneg (hs_h_nn h i) hRpos.le
                          exact lt_of_le_of_ne hnn (Ne.symm hu0)
                        have hre : (((α : ℂ) * z / 2) * (Real.log (u_h h i) : ℂ)).re =
                            Real.log (u_h h i) * (α / 2) := by
                          simp only [z, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.one_re,
                            Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
                            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
                            mul_zero, zero_mul, sub_zero, add_zero, zero_add, one_mul]
                          ring
                        rw [hre, ← Real.rpow_def_of_pos hui, ← Real.rpow_mul hui.le]
                        congr 1; ring
                    have hu_sum1 : ∑ i : B × E, u_h h i ^ α = 1 := by
                      have hRN : schattenNorm α (R h) ^ α = ∑ i : B × E, s_h h i ^ α := by
                        rw [schattenNorm_eq_sum_rpow_of_svd (hs_h_nn h) (hR_svd h),
                          ← Real.rpow_mul (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hs_h_nn h i) α),
                          one_div_mul_cancel hα0.ne', Real.rpow_one]
                      simp only [u_h, if_neg hR0]
                      have hdiv : ∑ i : B × E, (s_h h i / schattenNorm α (R h)) ^ α =
                          (∑ i : B × E, s_h h i ^ α) / schattenNorm α (R h) ^ α := by
                        rw [Finset.sum_div]
                        exact Finset.sum_congr rfl fun i _ => Real.div_rpow (hs_h_nn h i) hRpos.le α
                      rw [hdiv, ← hRN, div_self (Real.rpow_pos_of_pos hRpos α).ne']
                    simp_rw [hterm, hu_sum1, Real.one_rpow, le_refl]
                exact hcs.trans (mul_le_of_le_one_right (schattenNorm_nonneg _) hZ2_le)
              have hS_le : ENNReal.ofReal (∑ h ∈ S, (p h).toReal * schattenNorm 2 (tensorIdMap (N h) (Xz z))) ≤ M₂ := by
                rw [ENNReal.ofReal_sum_of_nonneg fun h _ =>
                  mul_nonneg ENNReal.toReal_nonneg (schattenNorm_nonneg _)]
                have hconv : ∑ h ∈ S, ENNReal.ofReal ((p h).toReal * schattenNorm 2 (tensorIdMap (N h) (Xz z))) =
                    ∑ h ∈ S, p h * ENNReal.ofReal (schattenNorm 2 (tensorIdMap (N h) (Xz z))) :=
                  Finset.sum_congr rfl fun h _ => by
                    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (p.apply_ne_top h)]
                rw [hconv]
                exact (ENNReal.sum_le_tsum S).trans
                  (le_iSup (fun η : {η // IsNormalMat η ∧ P η ∧ schattenNorm 2 η = 1} =>
                    ∑' h, p h * ENNReal.ofReal (schattenNorm 2 (tensorIdMap (N h) η.1)))
                    ⟨Xz z, hXz_normal z, hXz_P z, hX2⟩)
              have hreal := ENNReal.toReal_mono hM2_top hS_le
              rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun h _ =>
                mul_nonneg ENNReal.toReal_nonneg (schattenNorm_nonneg _))] at hreal
              exact hstep.trans hreal
            let θ : ℝ := 2 * ((α - 1) / α)
            have hθ0 : 0 ≤ θ := hθ2_pos.le
            have hθ1 : θ ≤ 1 := by
              have h1 : 1 - θ = 2 / α - 1 := by simp only [θ]; field_simp [hα0.ne']; ring
              linarith
            have h1mθ : 1 - θ = 2 / α - 1 := by simp only [θ]; field_simp [hα0.ne']; ring
            have h3l := hadamard_three_lines_unit_strip hm₁ hm₂ hF_diff hF_unif hleft hright hθ0 hθ1
            have hXz_θ : Xz (θ : ℂ) = Y := by
              rw [hY_spec]
              apply congrArg (fun M => U_Y.val * M * U_Y.valᴴ)
              apply congrArg Matrix.diagonal
              funext i
              by_cases he0 : ev i = 0
              · simp [he0]
              · rw [if_neg he0]
                have hei : 0 < ev i := lt_of_le_of_ne (hev_nn i) (Ne.symm he0)
                have hexp : (α : ℂ) * (1 - (θ : ℂ) / 2) = 1 := by
                  have h1 : α * (1 - θ / 2) = 1 := by simp only [θ]; field_simp [hα0.ne']; ring
                  exact_mod_cast h1
                rw [hexp, one_mul, ← Complex.ofReal_exp, Real.exp_log hei]
            have hF_eval : F (θ : ℂ) = ((∑ h ∈ S, (p h).toReal * schattenNorm α (R h) : ℝ) : ℂ) := by
              simp only [F, hXz_θ, Complex.ofReal_sum, Complex.ofReal_mul]
              refine Finset.sum_congr rfl fun h _ => ?_
              congr 1
              change (Zh h (θ : ℂ) * R h).trace = (schattenNorm α (R h) : ℂ)
              by_cases hR0 : R h = 0
              · simp [hR0, schattenNorm_zero hα0]
              · have hRpos : 0 < schattenNorm α (R h) :=
                  lt_of_le_of_ne (schattenNorm_nonneg _)
                    (Ne.symm ((schattenNorm_eq_zero_iff hα0 _).not.mpr hR0))
                have hZh_θ : Zh h (θ : ℂ) = (V_h h).val *
                    Matrix.diagonal (fun i => ((u_h h i ^ (α - 1) : ℝ) : ℂ)) * (U_h h).valᴴ := by
                  apply congrArg (fun M => (V_h h).val * M * (U_h h).valᴴ)
                  apply congrArg Matrix.diagonal
                  funext i
                  by_cases hu0 : u_h h i = 0
                  · simp [hu0, Real.zero_rpow (sub_pos.mpr hα1).ne']
                  · rw [if_neg hu0]
                    have hui : 0 < u_h h i := by
                      have hnn : 0 ≤ u_h h i := by
                        simp only [u_h, if_neg hR0]; exact div_nonneg (hs_h_nn h i) hRpos.le
                      exact lt_of_le_of_ne hnn (Ne.symm hu0)
                    have hexp : ((α : ℂ) * (θ : ℂ) / 2) = ((α - 1 : ℝ) : ℂ) := by
                      have h1 : α * θ / 2 = α - 1 := by simp only [θ]; field_simp [hα0.ne']
                      exact_mod_cast h1
                    rw [hexp, ← Complex.ofReal_mul, mul_comm (α - 1), ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hui]
                rw [hZh_θ, hR_svd h, trace_svd_dual_mul]
                have htr_real : ∑ i : B × E, ((u_h h i ^ (α - 1) : ℝ) : ℂ) * (s_h h i : ℂ) =
                    ((∑ i : B × E, u_h h i ^ (α - 1) * s_h h i : ℝ) : ℂ) := by
                  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum]
                rw [htr_real]
                congr 1
                have hsum_u : ∑ i : B × E, u_h h i ^ (α - 1) * s_h h i =
                    schattenNorm α (R h) * ∑ i : B × E, u_h h i ^ α := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  have hsu : s_h h i = schattenNorm α (R h) * u_h h i := by
                    simp only [u_h, if_neg hR0]; field_simp [hRpos.ne']
                  rw [hsu]
                  by_cases hu0 : u_h h i = 0
                  · simp [hu0, Real.zero_rpow hα0.ne']
                  · have hui : 0 < u_h h i := by
                      have hnn : 0 ≤ u_h h i := by
                        simp only [u_h, if_neg hR0]; exact div_nonneg (hs_h_nn h i) hRpos.le
                      exact lt_of_le_of_ne hnn (Ne.symm hu0)
                    have hpow : u_h h i ^ (α - 1) * u_h h i = u_h h i ^ α := by
                      conv_lhs => rhs; rw [← Real.rpow_one (u_h h i)]
                      rw [← Real.rpow_add hui, sub_add_cancel]
                    linear_combination schattenNorm α (R h) * hpow
                have hu_sum1 : ∑ i : B × E, u_h h i ^ α = 1 := by
                  have hRN : schattenNorm α (R h) ^ α = ∑ i : B × E, s_h h i ^ α := by
                    rw [schattenNorm_eq_sum_rpow_of_svd (hs_h_nn h) (hR_svd h),
                      ← Real.rpow_mul (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hs_h_nn h i) α),
                      one_div_mul_cancel hα0.ne', Real.rpow_one]
                  simp only [u_h, if_neg hR0]
                  have hdiv : ∑ i : B × E, (s_h h i / schattenNorm α (R h)) ^ α =
                      (∑ i : B × E, s_h h i ^ α) / schattenNorm α (R h) ^ α := by
                    rw [Finset.sum_div]
                    exact Finset.sum_congr rfl fun i _ => Real.div_rpow (hs_h_nn h i) hRpos.le α
                  rw [hdiv, ← hRN, div_self (Real.rpow_pos_of_pos hRpos α).ne']
                rw [hsum_u, hu_sum1, mul_one, ← hR_svd h]
            rw [hF_eval, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (Finset.sum_nonneg fun h _ =>
                mul_nonneg ENNReal.toReal_nonneg (schattenNorm_nonneg _)), h1mθ] at h3l
            have hconv : ∑ h ∈ S, p h * ENNReal.ofReal (schattenNorm α (tensorIdMap (N h) Y)) =
                ENNReal.ofReal (∑ h ∈ S, (p h).toReal * schattenNorm α (R h)) := by
              rw [ENNReal.ofReal_sum_of_nonneg fun h _ =>
                mul_nonneg ENNReal.toReal_nonneg (schattenNorm_nonneg _)]
              exact Finset.sum_congr rfl fun h _ => by
                rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (p.apply_ne_top h)]
            rw [hconv]
            calc ENNReal.ofReal (∑ h ∈ S, (p h).toReal * schattenNorm α (R h))
              _ ≤ ENNReal.ofReal (m₁ ^ (2 / α - 1) * m₂ ^ θ) := ENNReal.ofReal_le_ofReal h3l
              _ = ENNReal.ofReal (m₁ ^ (2 / α - 1)) * ENNReal.ofReal (m₂ ^ θ) :=
                  ENNReal.ofReal_mul (Real.rpow_nonneg hm₁.le _)
              _ = (ENNReal.ofReal m₁) ^ (2 / α - 1) * (ENNReal.ofReal m₂) ^ θ := by
                  rw [ENNReal.ofReal_rpow_of_pos hm₁, ENNReal.ofReal_rpow_of_pos hm₂]
              _ = M₁ ^ (2 / α - 1) * M₂ ^ θ := by
                  rw [ENNReal.ofReal_toReal hM1_top, ENNReal.ofReal_toReal hM2_top]

theorem renyi_schatten_interpolation {A B E : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] {H : Type*} (p : PMF H)
    (N : H → (Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)) (α : ℝ) (hα1 : 1 < α) (hα2 : α ≤ 2)
    (ρ : Matrix (A × E) (A × E) ℂ) (σ : Matrix E E ℂ) (hρ : ρ.PosSemidef)
    (hnorm : schattenNorm α (sandwichedOpMat α σ ρ) = 1) :
    (∑' h, p h * ENNReal.ofReal (schattenNorm α (tensorIdMap (N h) (sandwichedOpMat α σ ρ))) ≤
      (⨆ η : {η : Matrix (A × E) (A × E) ℂ // IsNormalMat η ∧ schattenNorm 1 η = 1},
          ∑' h, p h * ENNReal.ofReal (schattenNorm 1 (tensorIdMap (N h) η.1))) ^ (2 / α - 1) *
        (⨆ η : {η : Matrix (A × E) (A × E) ℂ // IsNormalMat η ∧ schattenNorm 2 η = 1},
          ∑' h, p h * ENNReal.ofReal (schattenNorm 2 (tensorIdMap (N h) η.1))) ^ (2 * ((α - 1) / α))) ∧
    (IsCQMat ρ →
      ∑' h, p h * ENNReal.ofReal (schattenNorm α (tensorIdMap (N h) (sandwichedOpMat α σ ρ))) ≤
        (⨆ η : {η : Matrix (A × E) (A × E) ℂ // IsNormalMat η ∧ IsCQMat η ∧ schattenNorm 1 η = 1},
            ∑' h, p h * ENNReal.ofReal (schattenNorm 1 (tensorIdMap (N h) η.1))) ^ (2 / α - 1) *
          (⨆ η : {η : Matrix (A × E) (A × E) ℂ // IsNormalMat η ∧ IsCQMat η ∧ schattenNorm 2 η = 1},
            ∑' h, p h * ENNReal.ofReal (schattenNorm 2 (tensorIdMap (N h) η.1))) ^ (2 * ((α - 1) / α))) := by
  have hY_psd : (sandwichedOpMat α σ ρ).PosSemidef := sandwichedOpMat_posSemidef α σ hρ
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hY_spec : sandwichedOpMat α σ ρ =
      hY_psd.isHermitian.eigenvectorUnitary.val *
        Matrix.diagonal (fun i => (hY_psd.isHermitian.eigenvalues i : ℂ)) *
        hY_psd.isHermitian.eigenvectorUnitary.valᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hY_psd.isHermitian.spectral_theorem
  constructor
  · have h := renyi_schatten_interpolation_core p N α hα1 hα2 (sandwichedOpMat α σ ρ)
      hY_psd hnorm hY_psd.isHermitian.eigenvectorUnitary hY_psd.isHermitian.eigenvalues
      hY_psd.eigenvalues_nonneg hY_spec (fun _ => True) (fun _ => trivial)
    refine h.trans ?_
    refine mul_le_mul'
      (ENNReal.rpow_le_rpow ?_ (by rw [sub_nonneg, one_le_div hα0]; exact hα2))
      (ENNReal.rpow_le_rpow ?_ (mul_nonneg (by norm_num) (div_nonneg (sub_pos.mpr hα1).le hα0.le)))
    · refine iSup_le fun η => le_iSup_of_le
        (⟨η.1, η.2.1, η.2.2.2⟩ : {η : Matrix (A × E) (A × E) ℂ // IsNormalMat η ∧ schattenNorm 1 η = 1})
        le_rfl
    · refine iSup_le fun η => le_iSup_of_le
        (⟨η.1, η.2.1, η.2.2.2⟩ : {η : Matrix (A × E) (A × E) ℂ // IsNormalMat η ∧ schattenNorm 2 η = 1})
        le_rfl
  · intro hcq
    have hY_cq : IsCQMat (sandwichedOpMat α σ ρ) := isCQMat_conj_one_kron _ hcq
    exact renyi_schatten_interpolation_core p N α hα1 hα2 (sandwichedOpMat α σ ρ)
      hY_psd hnorm hY_psd.isHermitian.eigenvectorUnitary hY_psd.isHermitian.eigenvalues
      hY_psd.eigenvalues_nonneg hY_spec IsCQMat
      (fun g => isCQMat_spectral_func hY_psd.isHermitian hY_cq g)

end ThreeLinesAndInterpolation

section DupuisMainTheorems

theorem genPowMat_mul_inv_eq_proj {d : Type*} [Fintype d] [DecidableEq d]
    {σ : Matrix d d ℂ} (hσ : σ.PosSemidef) (s : ℝ) :
    genPowMat s σ * genPowMat (-s) σ = genPowMat 0 σ := by
  unfold genPowMat
  rw [dif_pos hσ.isHermitian, dif_pos hσ.isHermitian, dif_pos hσ.isHermitian]
  unfold genPowHerm
  rw [← HermitianMat.mat_cfc_mul_apply]
  congr 1
  refine HermitianMat.cfc_congr_of_nonneg (mkHerm σ hσ.isHermitian) _ _
    (HermitianMat.zero_le_iff.mpr hσ) fun x hx => ?_
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    simp only [if_neg hx0]
    rw [← Real.rpow_add hxpos, add_neg_cancel, Real.rpow_zero]

theorem proj_mul_self_of_posSemidef {d : Type*} [Fintype d] [DecidableEq d]
    {σ : Matrix d d ℂ} (hσ : σ.PosSemidef) :
    genPowMat 0 σ * σ = σ := by
  unfold genPowMat
  rw [dif_pos hσ.isHermitian]
  unfold genPowHerm
  let H : HermitianMat d ℂ := mkHerm σ hσ.isHermitian
  have h1 : σ = (H.cfc id).mat := by rw [HermitianMat.cfc_id]; rfl
  conv_lhs => rhs; rw [h1]
  change (H.cfc _).mat * (H.cfc id).mat = _
  rw [← HermitianMat.mat_cfc_mul_apply]
  have heq : (fun x : ℝ => (if x = 0 then (0 : ℝ) else x ^ (0 : ℝ)) * id x) = id := by
    funext x
    by_cases hx : x = 0 <;> simp [hx]
  rw [heq, HermitianMat.cfc_id]
  rfl

theorem supportedOnMat_proj_mul {A E : Type*} [Fintype A] [DecidableEq A]
    [Fintype E] [DecidableEq E] {ρ : Matrix (A × E) (A × E) ℂ} {σ : Matrix E E ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.PosSemidef)
    (hsupp : SupportedOnMat ρ ((1 : Matrix A A ℂ) ⊗ₖ σ)) :
    ((1 : Matrix A A ℂ) ⊗ₖ genPowMat 0 σ) * ρ = ρ ∧
    ρ * ((1 : Matrix A A ℂ) ⊗ₖ genPowMat 0 σ) = ρ := by
  have hleft : ((1 : Matrix A A ℂ) ⊗ₖ genPowMat 0 σ) * ρ = ρ := by
    apply Matrix.ext_of_mulVec_single
    intro j
    have hmem : ρ.mulVec (Pi.single j 1) ∈ LinearMap.range (((1 : Matrix A A ℂ) ⊗ₖ σ).mulVecLin) :=
      hsupp ⟨Pi.single j 1, rfl⟩
    rcases hmem with ⟨w, hw⟩
    rw [Matrix.mulVecLin_apply] at hw
    change (((1 : Matrix A A ℂ) ⊗ₖ genPowMat 0 σ) * ρ).mulVec (Pi.single j 1) = ρ.mulVec (Pi.single j 1)
    rw [← Matrix.mulVec_mulVec, ← hw, Matrix.mulVec_mulVec]
    have hproj : ((1 : Matrix A A ℂ) ⊗ₖ genPowMat 0 σ) * ((1 : Matrix A A ℂ) ⊗ₖ σ) =
        (1 : Matrix A A ℂ) ⊗ₖ σ := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, proj_mul_self_of_posSemidef hσ]
    rw [hproj]
  refine ⟨hleft, ?_⟩
  have hP_herm : ((1 : Matrix A A ℂ) ⊗ₖ genPowMat 0 σ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      (genPowMat_isHermitian 0 σ).eq]
  have hconj := congrArg Matrix.conjTranspose hleft
  rw [Matrix.conjTranspose_mul, hρ.eq, hP_herm.eq] at hconj
  exact hconj

theorem recover_from_sandwichedOpMat {A E : Type*} [Fintype A] [DecidableEq A]
    [Fintype E] [DecidableEq E] {α : ℝ} {ρ : Matrix (A × E) (A × E) ℂ} {σ : Matrix E E ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.PosSemidef)
    (hsupp : SupportedOnMat ρ ((1 : Matrix A A ℂ) ⊗ₖ σ)) :
    ((1 : Matrix A A ℂ) ⊗ₖ genPowMat ((α - 1) / (2 * α)) σ) * sandwichedOpMat α σ ρ *
      ((1 : Matrix A A ℂ) ⊗ₖ genPowMat ((α - 1) / (2 * α)) σ) = ρ := by
  unfold sandwichedOpMat
  have hneg : -((α - 1) / (2 * α)) = (1 - α) / (2 * α) := by ring
  have hmul : ((1 : Matrix A A ℂ) ⊗ₖ genPowMat ((α - 1) / (2 * α)) σ) *
      ((1 : Matrix A A ℂ) ⊗ₖ genPowMat ((1 - α) / (2 * α)) σ) =
      (1 : Matrix A A ℂ) ⊗ₖ genPowMat 0 σ := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← hneg, genPowMat_mul_inv_eq_proj hσ]
  have hmul' : ((1 : Matrix A A ℂ) ⊗ₖ genPowMat ((1 - α) / (2 * α)) σ) *
      ((1 : Matrix A A ℂ) ⊗ₖ genPowMat ((α - 1) / (2 * α)) σ) =
      (1 : Matrix A A ℂ) ⊗ₖ genPowMat 0 σ := by
    have hcomm : genPowMat ((1 - α) / (2 * α)) σ * genPowMat ((α - 1) / (2 * α)) σ =
        genPowMat 0 σ := by
      have hneg' : -((1 - α) / (2 * α)) = (α - 1) / (2 * α) := by ring
      rw [← hneg', genPowMat_mul_inv_eq_proj hσ]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hcomm]
  have ⟨hL, hR⟩ := supportedOnMat_proj_mul hρ hσ hsupp
  calc ((1 : Matrix A A ℂ) ⊗ₖ genPowMat ((α - 1) / (2 * α)) σ) *
        (((1 : Matrix A A ℂ) ⊗ₖ genPowMat ((1 - α) / (2 * α)) σ) * ρ *
          ((1 : Matrix A A ℂ) ⊗ₖ genPowMat ((1 - α) / (2 * α)) σ)) *
        ((1 : Matrix A A ℂ) ⊗ₖ genPowMat ((α - 1) / (2 * α)) σ)
    _ = (((1 : Matrix A A ℂ) ⊗ₖ genPowMat ((α - 1) / (2 * α)) σ) *
          ((1 : Matrix A A ℂ) ⊗ₖ genPowMat ((1 - α) / (2 * α)) σ)) * ρ *
        (((1 : Matrix A A ℂ) ⊗ₖ genPowMat ((1 - α) / (2 * α)) σ) *
          ((1 : Matrix A A ℂ) ⊗ₖ genPowMat ((α - 1) / (2 * α)) σ)) := by
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix A A ℂ) ⊗ₖ genPowMat 0 σ) * ρ * ((1 : Matrix A A ℂ) ⊗ₖ genPowMat 0 σ) := by
        rw [hmul, hmul']
    _ = ρ := by rw [hL, hR]

theorem genPowMat_posSemidef {d : Type*} [Fintype d] [DecidableEq d]
    {σ : Matrix d d ℂ} (hσ : σ.PosSemidef) (s : ℝ) :
    (genPowMat s σ).PosSemidef := by
  unfold genPowMat
  rw [dif_pos hσ.isHermitian]
  unfold genPowHerm
  refine HermitianMat.zero_le_iff.mp (HermitianMat.cfc_nonneg_of_nonneg (mkHerm σ hσ.isHermitian) _ fun i => ?_)
  split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg (hσ.eigenvalues_nonneg i) _

theorem schattenNorm_one_kron_genPow {C E : Type*} [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] [Nonempty C]
    {α : ℝ} (hα1 : 1 < α) {σ : Matrix E E ℂ} (hσ : σ.PosSemidef) (hσ_tr : σ.trace = 1) :
    (schattenNorm (2 * α / (α - 1)) ((1 : Matrix C C ℂ) ⊗ₖ genPowMat ((α - 1) / (2 * α)) σ)) ^ 2 =
      (Fintype.card C : ℝ) ^ ((α - 1) / α) := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hαm1 : 0 < α - 1 := sub_pos.mpr hα1
  set r : ℝ := 2 * α / (α - 1)
  have hr0 : 0 < r := div_pos (by linarith) hαm1
  have hinv_r : (α - 1) / (2 * α) = 1 / r := by simp only [r]; field_simp [hα0.ne', hαm1.ne']
  let Hσ : HermitianMat E ℂ := mkHerm σ hσ.isHermitian
  let U_σ := Hσ.H.eigenvectorUnitary
  let ev := Hσ.H.eigenvalues
  have hev_nn : ∀ e, 0 ≤ ev e := fun e => hσ.eigenvalues_nonneg e
  have hK_spec : genPowMat ((α - 1) / (2 * α)) σ =
      U_σ.val * Matrix.diagonal (fun e => ((if ev e = 0 then (0 : ℝ) else ev e ^ ((α - 1) / (2 * α)) : ℝ) : ℂ)) * U_σ.valᴴ := by
    unfold genPowMat
    rw [dif_pos hσ.isHermitian]
    exact HermitianMat.cfc_mat_eq Hσ _
  obtain ⟨U_big, hU_big⟩ : ∃ U_big : Matrix.unitaryGroup (C × E) ℂ, U_big.val = (1 : Matrix C C ℂ) ⊗ₖ U_σ.val :=
    ⟨⟨(1 : Matrix C C ℂ) ⊗ₖ U_σ.val,
      unitary_mk_of_conj_mul (by
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
          Matrix.one_mul, unitary_conj_mul U_σ, Matrix.one_kronecker_one])⟩, rfl⟩
  let s_big : C × E → ℝ := fun p => if ev p.2 = 0 then 0 else ev p.2 ^ ((α - 1) / (2 * α))
  have hs_nn : ∀ p, 0 ≤ s_big p := fun p => by
    simp only [s_big]; split_ifs
    · exact le_rfl
    · exact Real.rpow_nonneg (hev_nn p.2) _
  have hsvd : (1 : Matrix C C ℂ) ⊗ₖ genPowMat ((α - 1) / (2 * α)) σ =
      U_big.val * Matrix.diagonal (fun p => (s_big p : ℂ)) * U_big.valᴴ := by
    rw [hK_spec]
    have hdiag : (1 : Matrix C C ℂ) ⊗ₖ
        Matrix.diagonal (fun e => ((if ev e = 0 then (0 : ℝ) else ev e ^ ((α - 1) / (2 * α)) : ℝ) : ℂ)) =
        Matrix.diagonal (fun p : C × E => (s_big p : ℂ)) := by
      ext ⟨c₁, e₁⟩ ⟨c₂, e₂⟩
      simp only [Matrix.kronecker_apply, Matrix.one_apply, Matrix.diagonal_apply, s_big, Prod.mk.injEq]
      by_cases hc : c₁ = c₂ <;> by_cases he : e₁ = e₂ <;> simp [hc, he]
    calc (1 : Matrix C C ℂ) ⊗ₖ (U_σ.val *
          Matrix.diagonal (fun e => ((if ev e = 0 then (0 : ℝ) else ev e ^ ((α - 1) / (2 * α)) : ℝ) : ℂ)) * U_σ.valᴴ)
      _ = ((1 : Matrix C C ℂ) ⊗ₖ U_σ.val) *
          ((1 : Matrix C C ℂ) ⊗ₖ Matrix.diagonal (fun e => ((if ev e = 0 then (0 : ℝ) else ev e ^ ((α - 1) / (2 * α)) : ℝ) : ℂ))) *
          ((1 : Matrix C C ℂ) ⊗ₖ U_σ.valᴴ) := by
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
      _ = U_big.val * Matrix.diagonal (fun p => (s_big p : ℂ)) * U_big.valᴴ := by
          rw [hdiag, hU_big, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  rw [schattenNorm_eq_sum_rpow_of_svd hs_nn hsvd]
  have hsum : ∑ p : C × E, s_big p ^ r = (Fintype.card C : ℝ) := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ c : C, ∑ e : E, s_big (c, e) ^ r = 1 := fun c => by
      have hterm : ∀ e : E, s_big (c, e) ^ r = ev e := fun e => by
        simp only [s_big]
        by_cases he0 : ev e = 0
        · simp [he0, Real.zero_rpow hr0.ne']
        · rw [if_neg he0, hinv_r, ← Real.rpow_mul (hev_nn e),
            one_div_mul_cancel hr0.ne', Real.rpow_one]
      simp_rw [hterm]
      have htr : ∑ e : E, ev e = σ.trace.re := HermitianMat.sum_eigenvalues_eq_trace Hσ
      rw [htr, hσ_tr, Complex.one_re]
    simp only [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [hsum, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
  congr 1
  simp only [r]; field_simp [hα0.ne', hαm1.ne']; ring

private theorem dupuis_pointwise_holder {A C E : Type*} [Fintype A] [DecidableEq A]
    [Fintype C] [DecidableEq C] [Nonempty C] [Fintype E] [DecidableEq E]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix C C ℂ)
    {α : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2)
    {ρ Y Ytilde : Matrix (A × E) (A × E) ℂ} {σ : Matrix E E ℂ}
    (hσ_psd : σ.PosSemidef) (hσ_tr : σ.trace = 1)
    (hrec : ((1 : Matrix A A ℂ) ⊗ₖ genPowMat ((α - 1) / (2 * α)) σ) * Y *
        ((1 : Matrix A A ℂ) ⊗ₖ genPowMat ((α - 1) / (2 * α)) σ) = ρ)
    (hY_pos : 0 < schattenNorm α Y)
    (hYtilde : Ytilde = ((schattenNorm α Y)⁻¹ : ℂ) • Y) :
    schattenNorm 1 (tensorIdMap Φ ρ) ≤
      (Fintype.card C : ℝ) ^ ((α - 1) / α) * schattenNorm α Y *
        schattenNorm α (tensorIdMap Φ Ytilde) := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hK_psd : ((1 : Matrix C C ℂ) ⊗ₖ genPowMat ((α - 1) / (2 * α)) σ).PosSemidef :=
    Matrix.PosSemidef.one.PosSemidef_kronecker (genPowMat_posSemidef hσ_psd _)
  have hK_norm : (schattenNorm (2 * α / (α - 1))
      ((1 : Matrix C C ℂ) ⊗ₖ genPowMat ((α - 1) / (2 * α)) σ)) ^ 2 =
      (Fintype.card C : ℝ) ^ ((α - 1) / α) :=
    schattenNorm_one_kron_genPow hα1 hσ_psd hσ_tr
  have hconj_eq : tensorIdMap Φ ρ =
      ((1 : Matrix C C ℂ) ⊗ₖ genPowMat ((α - 1) / (2 * α)) σ) *
        tensorIdMap Φ Y *
        ((1 : Matrix C C ℂ) ⊗ₖ genPowMat ((α - 1) / (2 * α)) σ) := by
    rw [← hrec]
    exact tensorIdMap_conj_right Φ (genPowMat ((α - 1) / (2 * α)) σ) Y
  rw [hconj_eq]
  have h1 := schattenNorm_one_conj_psd_le hK_psd (tensorIdMap Φ Y) hα1 hα2
  have hscale : tensorIdMap Φ Y = (schattenNorm α Y : ℂ) • tensorIdMap Φ Ytilde := by
    have hlin : tensorIdMap Φ (((schattenNorm α Y)⁻¹ : ℂ) • Y) =
        ((schattenNorm α Y)⁻¹ : ℂ) • tensorIdMap Φ Y :=
      (tensorIdLin (E := E) Φ).map_smul ((schattenNorm α Y)⁻¹ : ℂ) Y
    rw [hYtilde, hlin, smul_smul,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hY_pos.ne'), one_smul]
  have hnorm_scale : schattenNorm α (tensorIdMap Φ Y) =
      schattenNorm α Y * schattenNorm α (tensorIdMap Φ Ytilde) := by
    rw [hscale, schattenNorm_smul hα0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY_pos]
  rw [hK_norm, hnorm_scale, ← mul_assoc] at h1
  exact h1

theorem dupuis_renyi_privacy_amplification {A C E : Type} [Fintype A] [DecidableEq A]
    [Fintype C] [DecidableEq C] [Fintype E] [DecidableEq E] {H : Type*} (p : PMF H)
    (α : ℝ) (hα1 : 1 < α) (hα2 : α ≤ 2) (lam : ℝ) (hlam : 0 ≤ lam)
    (ρ : Matrix (A × E) (A × E) ℂ) (σ : Matrix E E ℂ)
    (hρ_psd : ρ.PosSemidef) (hρ_tr : ρ.trace = 1)
    (hσ_psd : σ.PosSemidef) (hσ_tr : σ.trace = 1)
    (hsupp : SupportedOnMat ρ ((1 : Matrix A A ℂ) ⊗ₖ σ)) :
    (∀ R : H → (Matrix A A ℂ →ₗ[ℂ] Matrix C C ℂ), (∀ h, IsChannelMap (R h)) →
      IsRandomizingFamily E p R lam →
      ∑' h, p h * ENNReal.ofReal
          (schattenNorm 1 (tensorIdMap (R h - unifChannelMap A C) ρ)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (2 / α - 1) *
          (2 : ℝ) ^ ((α - 1) / α * (Real.logb 2 (Fintype.card C) - sandwichedRenyiCond α ρ σ)) *
          lam ^ (2 * ((α - 1) / α)))) ∧
    (∀ hash : H → A → C, IsRandomizingCQFamily E p hash lam → IsCQMat ρ →
      ∑' h, p h * ENNReal.ofReal
          (schattenNorm 1 (tensorIdMap (hashChannelMap (hash h) - unifChannelMap A C) ρ)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (2 / α - 1) *
          (2 : ℝ) ^ ((α - 1) / α * (Real.logb 2 (Fintype.card C) - sandwichedRenyiCond α ρ σ)) *
          lam ^ (2 * ((α - 1) / α)))) := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hαm1 : 0 < α - 1 := sub_pos.mpr hα1
  let Y := sandwichedOpMat α σ ρ
  have hY_psd : Y.PosSemidef := sandwichedOpMat_posSemidef α σ hρ_psd
  have hrec := recover_from_sandwichedOpMat (α := α) hρ_psd.isHermitian hσ_psd hsupp
  have hY_ne0 : Y ≠ 0 := by
    intro h0
    rw [show sandwichedOpMat α σ ρ = 0 from h0, Matrix.mul_zero, Matrix.zero_mul] at hrec
    rw [← hrec, Matrix.trace_zero] at hρ_tr
    norm_num at hρ_tr
  have hY_norm_pos : 0 < schattenNorm α Y :=
    lt_of_le_of_ne (schattenNorm_nonneg Y)
      (Ne.symm ((schattenNorm_eq_zero_iff hα0 Y).not.mpr hY_ne0))
  have hY_rpow_eq : traceRpowMat α Y = schattenNorm α Y ^ α := by
    unfold traceRpowMat
    rw [dif_pos hY_psd.isHermitian]
    have hsn := schattenNorm_posSemidef_eq hY_psd (p := α)
    have htr_nn : 0 ≤ ((mkHerm Y hY_psd.isHermitian).cfc (fun x => x ^ α)).trace := by
      rw [HermitianMat.trace_cfc_eq]
      exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hY_psd.eigenvalues_nonneg i) α
    rw [hsn, ← Real.rpow_mul htr_nn, one_div_mul_cancel hα0.ne', Real.rpow_one]
  have hent_eq : (2 : ℝ) ^ (((α - 1) / α) * (-sandwichedRenyiCond α ρ σ)) = schattenNorm α Y := by
    unfold sandwichedRenyiCond
    change (2 : ℝ) ^ (((α - 1) / α) * -((1 / (1 - α)) * Real.logb 2 (traceRpowMat α Y))) = schattenNorm α Y
    rw [hY_rpow_eq, Real.logb_rpow_eq_mul_logb_of_pos hY_norm_pos]
    have hexp : ((α - 1) / α) * -((1 / (1 - α)) * (α * Real.logb 2 (schattenNorm α Y))) =
        Real.logb 2 (schattenNorm α Y) := by
      have h1mα : 1 - α ≠ 0 := by linarith
      field_simp [hα0.ne', h1mα]; ring
    rw [hexp, Real.rpow_logb (by norm_num) (by norm_num) hY_norm_pos]
  let ρtilde : Matrix (A × E) (A × E) ℂ := ((schattenNorm α Y)⁻¹ : ℝ) • ρ
  have hρtilde_psd : ρtilde.PosSemidef := hρ_psd.smul (inv_nonneg.mpr hY_norm_pos.le)
  have hYtilde_eq : sandwichedOpMat α σ ρtilde = ((schattenNorm α Y)⁻¹ : ℂ) • Y := by
    simp only [sandwichedOpMat, ρtilde, Y, real_smul_mat, Complex.ofReal_inv, Matrix.mul_smul, Matrix.smul_mul]
  have hYtilde_norm : schattenNorm α (sandwichedOpMat α σ ρtilde) = 1 := by
    rw [hYtilde_eq, schattenNorm_smul hα0, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hY_norm_pos, inv_mul_cancel₀ hY_norm_pos.ne']
  have hcommon : ∀ [Nonempty C] (R : H → (Matrix A A ℂ →ₗ[ℂ] Matrix C C ℂ)),
      (∀ h, IsChannelMap (R h)) →
      (∑' h, p h * ENNReal.ofReal
          (schattenNorm α (tensorIdMap (R h - unifChannelMap A C) (sandwichedOpMat α σ ρtilde))) ≤
        (2 : ℝ≥0∞) ^ (2 / α - 1) * (ENNReal.ofReal lam) ^ (2 * ((α - 1) / α))) →
      ∑' h, p h * ENNReal.ofReal (schattenNorm 1 (tensorIdMap (R h - unifChannelMap A C) ρ)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (2 / α - 1) *
          (2 : ℝ) ^ ((α - 1) / α * (Real.logb 2 (Fintype.card C) - sandwichedRenyiCond α ρ σ)) *
          lam ^ (2 * ((α - 1) / α))) := by
    intro _ R _ hinterp
    have hCpos : (0 : ℝ) < (Fintype.card C : ℝ) := by exact_mod_cast Fintype.card_pos (α := C)
    have hpt : ∀ h, schattenNorm 1 (tensorIdMap (R h - unifChannelMap A C) ρ) ≤
        (Fintype.card C : ℝ) ^ ((α - 1) / α) * schattenNorm α Y *
          schattenNorm α (tensorIdMap (R h - unifChannelMap A C) (sandwichedOpMat α σ ρtilde)) := fun h =>
      dupuis_pointwise_holder (R h - unifChannelMap A C) hα1 hα2 hσ_psd hσ_tr hrec hY_norm_pos hYtilde_eq
    have hsum_le : ∑' h, p h * ENNReal.ofReal (schattenNorm 1 (tensorIdMap (R h - unifChannelMap A C) ρ)) ≤
        ENNReal.ofReal ((Fintype.card C : ℝ) ^ ((α - 1) / α) * schattenNorm α Y) *
          ∑' h, p h * ENNReal.ofReal
            (schattenNorm α (tensorIdMap (R h - unifChannelMap A C) (sandwichedOpMat α σ ρtilde))) := by
      rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun h => ?_
      calc p h * ENNReal.ofReal (schattenNorm 1 (tensorIdMap (R h - unifChannelMap A C) ρ))
        _ ≤ p h * ENNReal.ofReal ((Fintype.card C : ℝ) ^ ((α - 1) / α) * schattenNorm α Y *
              schattenNorm α (tensorIdMap (R h - unifChannelMap A C) (sandwichedOpMat α σ ρtilde))) := by
            gcongr; exact hpt h
        _ = ENNReal.ofReal ((Fintype.card C : ℝ) ^ ((α - 1) / α) * schattenNorm α Y) *
              (p h * ENNReal.ofReal
                (schattenNorm α (tensorIdMap (R h - unifChannelMap A C) (sandwichedOpMat α σ ρtilde)))) := by
            rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hCpos.le _) hY_norm_pos.le)]; ring
    have hrhs_eq : ENNReal.ofReal ((Fintype.card C : ℝ) ^ ((α - 1) / α) * schattenNorm α Y) *
        ((2 : ℝ≥0∞) ^ (2 / α - 1) * (ENNReal.ofReal lam) ^ (2 * ((α - 1) / α))) =
        ENNReal.ofReal ((2 : ℝ) ^ (2 / α - 1) *
          (2 : ℝ) ^ ((α - 1) / α * (Real.logb 2 (Fintype.card C) - sandwichedRenyiCond α ρ σ)) *
          lam ^ (2 * ((α - 1) / α))) := by
      have h2_eq : (2 : ℝ≥0∞) ^ (2 / α - 1) = ENNReal.ofReal ((2 : ℝ) ^ (2 / α - 1)) := by
        rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]; simp
      have hlam_eq : (ENNReal.ofReal lam) ^ (2 * ((α - 1) / α)) =
          ENNReal.ofReal (lam ^ (2 * ((α - 1) / α))) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hlam (mul_nonneg (by norm_num) (div_nonneg hαm1.le hα0.le))]
      have hC_eq : (Fintype.card C : ℝ) ^ ((α - 1) / α) * schattenNorm α Y =
          (2 : ℝ) ^ ((α - 1) / α * (Real.logb 2 (Fintype.card C) - sandwichedRenyiCond α ρ σ)) := by
        have h1 : (Fintype.card C : ℝ) ^ ((α - 1) / α) =
            (2 : ℝ) ^ (((α - 1) / α) * Real.logb 2 (Fintype.card C)) := by
          rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hCpos]
        rw [h1, ← hent_eq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      rw [h2_eq, hlam_eq, hC_eq,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
      congr 1; ring
    exact hsum_le.trans ((by gcongr : _ ≤ ENNReal.ofReal ((Fintype.card C : ℝ) ^ ((α - 1) / α) * schattenNorm α Y) *
      ((2 : ℝ≥0∞) ^ (2 / α - 1) * (ENNReal.ofReal lam) ^ (2 * ((α - 1) / α)))).trans_eq hrhs_eq)
  have hM1_le2 : ∀ [Nonempty C] (R : H → (Matrix A A ℂ →ₗ[ℂ] Matrix C C ℂ)),
      (∀ h, IsChannelMap (R h)) →
      ∀ η : Matrix (A × E) (A × E) ℂ, IsNormalMat η → schattenNorm 1 η = 1 →
        ∑' h, p h * ENNReal.ofReal (schattenNorm 1 (tensorIdMap (R h - unifChannelMap A C) η)) ≤ 2 := by
    intro _ R hR η hη_norm hη1
    have hpt : ∀ h, schattenNorm 1 (tensorIdMap (R h - unifChannelMap A C) η) ≤ 2 := fun h => by
      rw [tensorIdMap_sub, sub_eq_add_neg]
      have hneg : schattenNorm 1 (-tensorIdMap (unifChannelMap A C) η) =
          schattenNorm 1 (tensorIdMap (unifChannelMap A C) η) := by
        simpa using schattenNorm_smul zero_lt_one (-1 : ℂ) (tensorIdMap (unifChannelMap A C) η)
      have h1 : schattenNorm 1 (tensorIdMap (R h) η) ≤ 1 := by
        have hcp := tensorIdMap_isCompletelyPositive (E := E) (hR h).1
        have htp := tensorIdMap_isTracePreserving (E := E) (hR h).2
        have htn : IsTraceNonincreasingMap (tensorIdLin (E := E) (R h)) := fun X _ => by
          rw [htp X]
        exact (cp_tni_traceNorm_contraction (tensorIdLin (E := E) (R h)) hcp htn η hη_norm).trans_eq hη1
      have h2 : schattenNorm 1 (tensorIdMap (unifChannelMap A C) η) ≤ 1 := by
        have hu := unifChannelMap_isChannel (A := A) (C := C)
        have hcp := tensorIdMap_isCompletelyPositive (E := E) hu.1
        have htp := tensorIdMap_isTracePreserving (E := E) hu.2
        have htn : IsTraceNonincreasingMap (tensorIdLin (E := E) (unifChannelMap A C)) := fun X _ => by
          rw [htp X]
        exact (cp_tni_traceNorm_contraction (tensorIdLin (E := E) (unifChannelMap A C)) hcp htn η hη_norm).trans_eq hη1
      linarith [schattenNorm_one_add_le (tensorIdMap (R h) η) (-tensorIdMap (unifChannelMap A C) η)]
    calc ∑' h, p h * ENNReal.ofReal (schattenNorm 1 (tensorIdMap (R h - unifChannelMap A C) η))
      _ ≤ ∑' h, p h * (2 : ℝ≥0∞) := ENNReal.tsum_le_tsum fun h => by
          gcongr; simpa using ENNReal.ofReal_le_ofReal (hpt h)
      _ = (∑' h, p h) * 2 := ENNReal.tsum_mul_right
      _ = 2 := by rw [p.tsum_coe, one_mul]
  constructor
  · intro R hR hrand
    haveI : Nonempty C := by
      obtain ⟨h₀⟩ := pmf_nonempty p
      by_contra hC
      haveI : IsEmpty C := not_nonempty_iff.mp hC
      have htr1 : (tensorIdMap (R h₀) ρ).trace = 1 :=
        (tensorIdMap_isTracePreserving (hR h₀).2 ρ).trans hρ_tr
      have htr0 : (tensorIdMap (R h₀) ρ).trace = 0 := by simp [Matrix.trace]
      rw [htr0] at htr1; norm_num at htr1
    refine hcommon R hR ?_
    have h7 := (renyi_schatten_interpolation p (fun h => R h - unifChannelMap A C) α hα1 hα2
      ρtilde σ hρtilde_psd hYtilde_norm).1
    refine h7.trans ?_
    refine mul_le_mul' (ENNReal.rpow_le_rpow ?_ (by rw [sub_nonneg, one_le_div hα0]; exact hα2))
      (ENNReal.rpow_le_rpow ?_ (mul_nonneg (by norm_num) (div_nonneg hαm1.le hα0.le)))
    · exact iSup_le fun η => hM1_le2 R hR η.1 η.2.1 η.2.2
    · exact iSup_le fun η => (hrand η.1).trans_eq (by rw [η.2.2, mul_one])
  · intro hash hrand hcq
    haveI : Nonempty C := by
      obtain ⟨h₀⟩ := pmf_nonempty p
      have hAE : Nonempty (A × E) := by
        by_contra h
        haveI : IsEmpty (A × E) := not_nonempty_iff.mp h
        have : ρ.trace = 0 := by simp [Matrix.trace]
        rw [this] at hρ_tr; norm_num at hρ_tr
      exact ⟨hash h₀ hAE.some.1⟩
    refine hcommon (fun h => hashChannelMap (hash h)) (fun h => hashChannelMap_isChannel (hash h)) ?_
    have hρtilde_cq : IsCQMat ρtilde := by
      have : ρtilde = (((schattenNorm α Y)⁻¹ : ℝ) : ℂ) • ρ := real_smul_mat _ ρ
      rw [this]; exact isCQMat_smul _ hcq
    have h7 := (renyi_schatten_interpolation p (fun h => hashChannelMap (hash h) - unifChannelMap A C)
      α hα1 hα2 ρtilde σ hρtilde_psd hYtilde_norm).2 hρtilde_cq
    refine h7.trans ?_
    refine mul_le_mul' (ENNReal.rpow_le_rpow ?_ (by rw [sub_nonneg, one_le_div hα0]; exact hα2))
      (ENNReal.rpow_le_rpow ?_ (mul_nonneg (by norm_num) (div_nonneg hαm1.le hα0.le)))
    · exact iSup_le fun η => hM1_le2 (fun h => hashChannelMap (hash h))
        (fun h => hashChannelMap_isChannel (hash h)) η.1 η.2.1 η.2.2.2
    · exact iSup_le fun η => (hrand η.1 η.2.2.1).trans_eq (by rw [η.2.2.2, mul_one])

theorem dupuis_renyi_error_exponent {A E' C : Type} [Fintype A] [DecidableEq A]
    [Fintype E'] [DecidableEq E'] [Fintype C] [DecidableEq C] {H : Type*} (p : PMF H)
    (hash : H → A → C) (n m : ℕ) (R : ℝ)
    (hC : Fintype.card C = 2 ^ m) (hm : (m : ℝ) = n * R)
    (hrand : IsRandomizingCQFamily E' p hash 1)
    (ρ : MState (A × E')) (hcq : IsCQMat ρ.m)
    (q f V : ℝ) (hq0 : 0 < q)
    (h15 : ∀ α : ℝ, 1 < α → α ≤ 2 →
      ((n * f - n * ((α - 1) / 4) * V ^ 2 - α / (α - 1) * Real.logb 2 (1 / q) : ℝ) : EReal) ≤
        condRenyiOptExt α ρ.m)
    (hfR : 0 < f - R) (hfRV : f - R ≤ V ^ 2 / 2) :
    ENNReal.ofReal q *
        ∑' h, p h * ENNReal.ofReal (schattenNorm 1
          (tensorIdMap (hashChannelMap (hash h)) ρ.m -
            ((((2 : ℂ) ^ m)⁻¹ • (1 : Matrix C C ℂ)) ⊗ₖ ρ.m.traceLeft))) ≤
      ENNReal.ofReal (2 * (2 : ℝ) ^ (-(n * ((1 / 2) * ((f - R) / V) ^ 2)))) := by
  have hVsq_pos : 0 < V ^ 2 := by linarith
  have hV_ne : V ≠ 0 := fun h0 => by rw [h0, zero_pow (by decide : 2 ≠ 0)] at hVsq_pos; exact lt_irrefl 0 hVsq_pos
  let α : ℝ := 1 + 2 * (f - R) / V ^ 2
  have hαm1 : α - 1 = 2 * (f - R) / V ^ 2 := by simp only [α]; ring
  have hα1 : 1 < α := by
    have : 0 < 2 * (f - R) / V ^ 2 := div_pos (by linarith) hVsq_pos
    linarith
  have hα2 : α ≤ 2 := by
    have : 2 * (f - R) / V ^ 2 ≤ 1 := (div_le_one hVsq_pos).mpr (by linarith)
    linarith
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hdiff_eq : ∀ h, tensorIdMap (hashChannelMap (hash h)) ρ.m -
        ((((2 : ℂ) ^ m)⁻¹ • (1 : Matrix C C ℂ)) ⊗ₖ ρ.m.traceLeft) =
      tensorIdMap (hashChannelMap (hash h) - unifChannelMap A C) ρ.m := fun h => by
    rw [tensorIdMap_sub]
    congr 1
    ext ⟨c, e⟩ ⟨c', e'⟩
    change _ = (Matrix.trace (fun a a' => ρ.m (a, e) (a', e')) •
      (((Fintype.card C : ℂ))⁻¹ • (1 : Matrix C C ℂ))) c c'
    simp only [Matrix.kronecker_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      Matrix.traceLeft_apply, Matrix.trace, Matrix.diag, hC, Nat.cast_pow, Nat.cast_ofNat]
    ring
  simp_rw [hdiff_eq]
  set E_sum := ∑' h, p h * ENNReal.ofReal
    (schattenNorm 1 (tensorIdMap (hashChannelMap (hash h) - unifChannelMap A C) ρ.m))
  set L : ℝ := n * f - n * ((α - 1) / 4) * V ^ 2 - α / (α - 1) * Real.logb 2 (1 / q)
  have hbound_eps : ∀ ε : ℝ, 0 < ε →
      ENNReal.ofReal q * E_sum ≤
        ENNReal.ofReal (2 * (2 : ℝ) ^ (-(n * ((1 / 2) * ((f - R) / V) ^ 2))) *
          (2 : ℝ) ^ (((α - 1) / α) * ε)) := fun ε hε => by
    have hlt : ((L - ε : ℝ) : EReal) < condRenyiOptExt α ρ.m :=
      lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by dsimp only [L]; linarith)) (h15 α hα1 hα2)
    obtain ⟨σ, hσ_lt⟩ := lt_iSup_iff.mp hlt
    have hnot_bot : condRenyiExt α ρ.m σ.m ≠ ⊥ := ne_of_gt (lt_of_le_of_lt bot_le hσ_lt)
    have hsupp : SupportedOnMat ρ.m ((1 : Matrix A A ℂ) ⊗ₖ σ.m) := by
      unfold condRenyiExt at hnot_bot
      split_ifs at hnot_bot with hcond
      · rcases hcond with ⟨hlt1, _⟩ | hs
        · linarith
        · exact hs
      · exact absurd rfl hnot_bot
    have hcond_eq : condRenyiExt α ρ.m σ.m = ((sandwichedRenyiCond α ρ.m σ.m : ℝ) : EReal) := by
      unfold condRenyiExt
      rw [if_pos (Or.inr hsupp)]
    rw [hcond_eq, EReal.coe_lt_coe_iff] at hσ_lt
    have h8 := (dupuis_renyi_privacy_amplification p α hα1 hα2 1 zero_le_one
      ρ.m σ.m ρ.psd ρ.trace_m σ.psd σ.trace_m hsupp).2 hash hrand hcq
    rw [Real.one_rpow, mul_one] at h8
    have hlogC : Real.logb 2 (Fintype.card C : ℝ) = (n : ℝ) * R := by
      rw [hC, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
        mul_one, hm]
    have h2_le : (2 : ℝ) ^ (2 / α - 1) ≤ 2 := by
      have hexp : 2 / α - 1 ≤ 1 := by
        have : 2 / α ≤ 2 := (div_le_iff₀ hα0).mpr (by linarith)
        linarith
      calc (2 : ℝ) ^ (2 / α - 1) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ = 2 := Real.rpow_one 2
    have hexp_le : (α - 1) / α * (Real.logb 2 (Fintype.card C) - sandwichedRenyiCond α ρ.m σ.m) ≤
        -(n * ((1 / 2) * ((f - R) / V) ^ 2)) + Real.logb 2 (1 / q) + ((α - 1) / α) * ε := by
      rw [hlogC]
      have h1 : (n : ℝ) * R - sandwichedRenyiCond α ρ.m σ.m ≤ (n : ℝ) * R - (L - ε) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg (sub_pos.mpr hα1).le hα0.le)
      have h3 : (α - 1) / α * ((n : ℝ) * R - (L - ε)) =
          -(n : ℝ) * ((1 / α) * ((f - R) / V) ^ 2) + Real.logb 2 (1 / q) + ((α - 1) / α) * ε := by
        simp only [L]
        have hαm1_ne : α - 1 ≠ 0 := (sub_pos.mpr hα1).ne'
        have hstep : (α - 1) / α * ((n : ℝ) * R - ((n : ℝ) * f - (n : ℝ) * ((α - 1) / 4) * V ^ 2 -
              α / (α - 1) * Real.logb 2 (1 / q) - ε)) =
            (n : ℝ) * ((α - 1) / α * (-(f - R) + ((α - 1) / 4) * V ^ 2)) +
              Real.logb 2 (1 / q) + ((α - 1) / α) * ε := by
          field_simp [hα0.ne', hαm1_ne]; ring
        rw [hstep, hαm1]
        have hcore : 2 * (f - R) / V ^ 2 / α * (-(f - R) + 2 * (f - R) / V ^ 2 / 4 * V ^ 2) =
            -((1 / α) * ((f - R) / V) ^ 2) := by
          field_simp [hα0.ne', hV_ne]; ring
        rw [hcore]; ring
      have h4 : (1 / 2 : ℝ) ≤ 1 / α := one_div_le_one_div_of_le hα0 hα2
      have h5 : -(n : ℝ) * ((1 / α) * ((f - R) / V) ^ 2) ≤ -(n : ℝ) * ((1 / 2) * ((f - R) / V) ^ 2) := by
        have hnn : 0 ≤ (n : ℝ) * ((f - R) / V) ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)
        nlinarith
      linarith
    have hq_inv : (2 : ℝ) ^ Real.logb 2 (1 / q) = 1 / q :=
      Real.rpow_logb (by norm_num) (by norm_num) (one_div_pos.mpr hq0)
    have hmul_q : q * ((2 : ℝ) ^ (2 / α - 1) *
        (2 : ℝ) ^ ((α - 1) / α * (Real.logb 2 (Fintype.card C) - sandwichedRenyiCond α ρ.m σ.m))) ≤
        2 * (2 : ℝ) ^ (-(n * ((1 / 2) * ((f - R) / V) ^ 2))) * (2 : ℝ) ^ (((α - 1) / α) * ε) := by
      have hrpow_le : (2 : ℝ) ^ ((α - 1) / α * (Real.logb 2 (Fintype.card C) - sandwichedRenyiCond α ρ.m σ.m)) ≤
          (2 : ℝ) ^ (-(n * ((1 / 2) * ((f - R) / V) ^ 2))) * (1 / q) * (2 : ℝ) ^ (((α - 1) / α) * ε) := by
        calc (2 : ℝ) ^ ((α - 1) / α * (Real.logb 2 (Fintype.card C) - sandwichedRenyiCond α ρ.m σ.m))
          _ ≤ (2 : ℝ) ^ (-(n * ((1 / 2) * ((f - R) / V) ^ 2)) + Real.logb 2 (1 / q) + ((α - 1) / α) * ε) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
          _ = (2 : ℝ) ^ (-(n * ((1 / 2) * ((f - R) / V) ^ 2))) * (2 : ℝ) ^ Real.logb 2 (1 / q) *
                (2 : ℝ) ^ (((α - 1) / α) * ε) := by
              rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]
          _ = (2 : ℝ) ^ (-(n * ((1 / 2) * ((f - R) / V) ^ 2))) * (1 / q) *
                (2 : ℝ) ^ (((α - 1) / α) * ε) := by rw [hq_inv]
      have hprod := mul_le_mul h2_le hrpow_le (Real.rpow_nonneg (by norm_num) _) (by norm_num)
      have hmul := mul_le_mul_of_nonneg_left hprod hq0.le
      have hsimp : q * (2 * ((2 : ℝ) ^ (-(n * ((1 / 2) * ((f - R) / V) ^ 2))) * (1 / q) *
          (2 : ℝ) ^ (((α - 1) / α) * ε))) =
          2 * (2 : ℝ) ^ (-(n * ((1 / 2) * ((f - R) / V) ^ 2))) * (2 : ℝ) ^ (((α - 1) / α) * ε) := by
        field_simp [hq0.ne']
      linarith
    calc ENNReal.ofReal q * E_sum
      _ ≤ ENNReal.ofReal q * ENNReal.ofReal ((2 : ℝ) ^ (2 / α - 1) *
            (2 : ℝ) ^ ((α - 1) / α * (Real.logb 2 (Fintype.card C) - sandwichedRenyiCond α ρ.m σ.m))) := by
          gcongr
      _ = ENNReal.ofReal (q * ((2 : ℝ) ^ (2 / α - 1) *
            (2 : ℝ) ^ ((α - 1) / α * (Real.logb 2 (Fintype.card C) - sandwichedRenyiCond α ρ.m σ.m)))) :=
          (ENNReal.ofReal_mul hq0.le).symm
      _ ≤ ENNReal.ofReal (2 * (2 : ℝ) ^ (-(n * ((1 / 2) * ((f - R) / V) ^ 2))) *
            (2 : ℝ) ^ (((α - 1) / α) * ε)) := ENNReal.ofReal_le_ofReal hmul_q
  have hfin : ENNReal.ofReal q * E_sum ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound_eps 1 zero_lt_one)
  rw [← ENNReal.ofReal_toReal hfin]
  apply ENNReal.ofReal_le_ofReal
  set target : ℝ := 2 * (2 : ℝ) ^ (-(n * ((1 / 2) * ((f - R) / V) ^ 2)))
  have htend : Filter.Tendsto (fun ε : ℝ => target * (2 : ℝ) ^ (((α - 1) / α) * ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds target) := by
    have hcont : Continuous (fun ε : ℝ => target * (2 : ℝ) ^ (((α - 1) / α) * ε)) :=
      continuous_const.mul (continuous_const.rpow (continuous_const.mul continuous_id)
        (fun _ => Or.inl (by norm_num)))
    have h0 : target * (2 : ℝ) ^ (((α - 1) / α) * (0 : ℝ)) = target := by simp
    conv_rhs => rw [← h0]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε => by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound_eps ε hε)
    rwa [ENNReal.toReal_ofReal (by positivity)] at h)

end DupuisMainTheorems

section SiliconCoupledCQPA

private def blockDiagMat {K C E : Type*} [DecidableEq K]
    (M : K → Matrix (C × E) (C × E) ℂ) : Matrix ((K × C) × E) ((K × C) × E) ℂ :=
  Matrix.of fun p q => if p.1.1 = q.1.1 then M p.1.1 (p.1.2, p.2) (q.1.2, q.2) else 0

private def blockDiagUnitary {K C E : Type*} [Fintype K] [DecidableEq K]
    [Fintype C] [DecidableEq C] [Fintype E] [DecidableEq E]
    (U : K → Matrix.unitaryGroup (C × E) ℂ) : Matrix.unitaryGroup ((K × C) × E) ℂ :=
  ⟨blockDiagMat fun k => (U k).val, unitary_mk_of_conj_mul (by
    ext ⟨⟨k₁, c₁⟩, e₁⟩ ⟨⟨k₂, c₂⟩, e₂⟩
    simp only [blockDiagMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, Fintype.sum_prod_type]
    by_cases hk : k₁ = k₂
    · subst hk
      rw [Finset.sum_eq_single k₁]
      · simp only [ite_true]
        have hmul : (∑ c : C, ∑ e : E, star ((U k₁).val (c, e) (c₁, e₁)) * (U k₁).val (c, e) (c₂, e₂)) =
            ((U k₁).valᴴ * (U k₁).val) (c₁, e₁) (c₂, e₂) := by
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
        rw [hmul, unitary_conj_mul (U k₁), Matrix.one_apply]
        by_cases h : (c₁, e₁) = (c₂, e₂)
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
        · have hne : ((k₁, c₁), e₁) ≠ ((k₁, c₂), e₂) := fun heq =>
            h (Prod.ext (congrArg (fun x : (K × C) × E => x.1.2) heq)
              (congrArg (fun x : (K × C) × E => x.2) heq))
          simp [h, hne]
      · intro k _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro hm; exact absurd (Finset.mem_univ k₁) hm
    · have hne : ((k₁, c₁), e₁) ≠ ((k₂, c₂), e₂) := fun h => hk (congrArg (fun x => x.1.1) h)
      rw [if_neg hne]
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun e _ => ?_
      by_cases h1 : k = k₁
      · subst h1; simp [hk]
      · simp [h1])⟩

theorem schattenNorm_one_blockDiag_eq_sum {K C E : Type*} [Fintype K] [DecidableEq K]
    [Fintype C] [DecidableEq C] [Fintype E] [DecidableEq E]
    (B : K → Matrix (C × E) (C × E) ℂ) :
    schattenNorm 1 (Matrix.of fun (p q : (K × C) × E) =>
        if p.1.1 = q.1.1 then B p.1.1 (p.1.2, p.2) (q.1.2, q.2) else 0) =
      ∑ k : K, schattenNorm 1 (B k) := by
  choose Uk Vk sk hsk_nn hBk_svd using fun k => svd_exists (B k)
  let Ubig : Matrix.unitaryGroup ((K × C) × E) ℂ := blockDiagUnitary Uk
  let Vbig : Matrix.unitaryGroup ((K × C) × E) ℂ := blockDiagUnitary Vk
  have hUbig : Ubig.val = blockDiagMat fun k => (Uk k).val := rfl
  have hVbig : Vbig.val = blockDiagMat fun k => (Vk k).val := rfl
  let sbig : (K × C) × E → ℝ := fun p => sk p.1.1 (p.1.2, p.2)
  have hsvd : blockDiagMat B = Ubig.val * Matrix.diagonal (fun p => (sbig p : ℂ)) * Vbig.valᴴ := by
    ext ⟨⟨k₁, c₁⟩, e₁⟩ ⟨⟨k₂, c₂⟩, e₂⟩
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, hUbig, hVbig]
    simp only [blockDiagMat, sbig, Matrix.of_apply, Fintype.sum_prod_type]
    by_cases hk : k₁ = k₂
    · subst hk
      rw [if_pos rfl, hBk_svd k₁, Matrix.mul_apply]
      simp_rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
      simp only [Fintype.sum_prod_type]
      symm
      rw [Finset.sum_eq_single k₁]
      · simp
      · intro k _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne.symm]
      · intro hm; exact absurd (Finset.mem_univ k₁) hm
    · rw [if_neg hk]
      symm
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun e _ => ?_
      by_cases h1 : k₁ = k
      · subst h1; simp [Ne.symm hk]
      · simp [h1]
  have hLHS : schattenNorm 1 (blockDiagMat B) = (∑ p : (K × C) × E, sbig p ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) :=
    schattenNorm_eq_sum_rpow_of_svd (U := Ubig) (V := Vbig) (s := sbig) (p := 1)
      (fun p => hsk_nn p.1.1 (p.1.2, p.2)) hsvd
  change schattenNorm 1 (blockDiagMat B) = _
  rw [hLHS]
  simp only [Real.rpow_one, div_one, sbig, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk_eq : schattenNorm 1 (B k) = (∑ i : C × E, sk k i ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) :=
    schattenNorm_eq_sum_rpow_of_svd (U := Uk k) (V := Vk k) (s := sk k) (p := 1) (hsk_nn k) (hBk_svd k)
  rw [hk_eq]
  simp only [Real.rpow_one, div_one, Fintype.sum_prod_type]

def hashJointCQState {K A C E : Type} [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C] [Fintype E] [DecidableEq E]
    (h : K → A → C) (ρ : MState (A × E)) : MState ((K × C) × E) :=
  let M_mat : Matrix ((K × C) × E) ((K × C) × E) ℂ :=
    Matrix.of fun p q =>
      if p.1.1 = q.1.1 then
        ((Fintype.card K : ℂ)⁻¹) * tensorIdMap (hashChannelMap (h p.1.1)) ρ.m (p.1.2, p.2) (q.1.2, q.2)
      else 0
  have hHerm : M_mat.IsHermitian := by
    ext ⟨⟨k₁, c₁⟩, e₁⟩ ⟨⟨k₂, c₂⟩, e₂⟩
    simp only [M_mat, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases hk : k₁ = k₂
    · subst hk
      simp only [ite_true, star_mul', star_inv₀, Complex.star_def, Complex.conj_natCast]
      congr 1
      have hpsd : (tensorIdMap (hashChannelMap (h k₁)) ρ.m).PosSemidef :=
        pos_of_isCompletelyPositiveMap (tensorIdMap_isCompletelyPositive (hashChannelMap_isChannel (h k₁)).1) ρ.psd
      exact congrFun₂ hpsd.isHermitian.eq (c₁, e₁) (c₂, e₂)
    · have hk' : k₂ ≠ k₁ := Ne.symm hk
      simp [hk, hk']
  { M := mkHerm M_mat hHerm
    nonneg := by
      rw [HermitianMat.zero_le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hHerm, fun x => ?_⟩
      change 0 ≤ star x ⬝ᵥ M_mat.mulVec x
      have hsum : star x ⬝ᵥ M_mat.mulVec x =
          ∑ k : K, (((Fintype.card K : ℝ)⁻¹ : ℝ) : ℂ) *
            (star (fun ce : C × E => x ((k, ce.1), ce.2)) ⬝ᵥ
              (tensorIdMap (hashChannelMap (h k)) ρ.m).mulVec (fun ce : C × E => x ((k, ce.1), ce.2))) := by
        simp only [M_mat, dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply,
          Fintype.sum_prod_type, Complex.ofReal_inv, Complex.ofReal_natCast]
        have hcollapse : ∀ k₁ : K, ∀ c₁ : C, ∀ e₁ : E,
            (∑ k₂ : K, ∑ c₂ : C, ∑ e₂ : E,
              (if k₁ = k₂ then (Fintype.card K : ℂ)⁻¹ *
                tensorIdMap (hashChannelMap (h k₁)) ρ.m (c₁, e₁) (c₂, e₂) else 0) * x ((k₂, c₂), e₂)) =
            ∑ c₂ : C, ∑ e₂ : E, (Fintype.card K : ℂ)⁻¹ *
              tensorIdMap (hashChannelMap (h k₁)) ρ.m (c₁, e₁) (c₂, e₂) * x ((k₁, c₂), e₂) := fun k₁ c₁ e₁ => by
          rw [Finset.sum_eq_single k₁]
          · simp
          · intro k₂ _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne.symm]
          · intro hm; exact absurd (Finset.mem_univ k₁) hm
        simp_rw [hcollapse]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun e₁ _ =>
          Finset.sum_congr rfl fun c₂ _ => Finset.sum_congr rfl fun e₂ _ => by ring
      rw [hsum]
      refine Finset.sum_nonneg fun k _ => ?_
      have hpsd : (tensorIdMap (hashChannelMap (h k)) ρ.m).PosSemidef :=
        pos_of_isCompletelyPositiveMap (tensorIdMap_isCompletelyPositive (hashChannelMap_isChannel (h k)).1) ρ.psd
      have hKpos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
      exact mul_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr hKpos.le))
        ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 _)
    tr := by
      change M_mat.trace.re = 1
      have htr : M_mat.trace = 1 := by
        simp only [M_mat, Matrix.trace, Matrix.diag, Matrix.of_apply, ite_true, Fintype.sum_prod_type]
        have hinner : ∀ k : K, (∑ c : C, ∑ e : E, (Fintype.card K : ℂ)⁻¹ *
            tensorIdMap (hashChannelMap (h k)) ρ.m (c, e) (c, e)) = (Fintype.card K : ℂ)⁻¹ := fun k => by
          simp_rw [← Finset.mul_sum]
          have htr_k : (∑ c : C, ∑ e : E, tensorIdMap (hashChannelMap (h k)) ρ.m (c, e) (c, e)) =
              (tensorIdMap (hashChannelMap (h k)) ρ.m).trace := by
            simp [Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
          have htr_eq : (tensorIdMap (hashChannelMap (h k)) ρ.m).trace = ρ.m.trace :=
            tensorIdMap_isTracePreserving (E := E) (hashChannelMap_isChannel (h k)).2 ρ.m
          rw [htr_k, htr_eq, ρ.trace_m, mul_one]
        simp_rw [hinner]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hKne : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := K)).ne'
        exact mul_inv_cancel₀ hKne
      rw [htr, Complex.one_re] }

def authMixtureMState {d : Type*} [Fintype d] [DecidableEq d] (pForge : ℝ)
    (h0 : 0 ≤ pForge) (h1 : pForge ≤ 1) (ρHonest ρForged : MState d) : MState d where
  M := (1 - pForge) • ρHonest.M + pForge • ρForged.M
  nonneg := add_nonneg (smul_nonneg (sub_nonneg.mpr h1) ρHonest.nonneg)
    (smul_nonneg h0 ρForged.nonneg)
  tr := by
    rw [HermitianMat.trace_add, HermitianMat.trace_smul, HermitianMat.trace_smul,
      ρHonest.tr, ρForged.tr]
    ring

theorem trDistance_authMixtureMState_le {d : Type*} [Fintype d] [DecidableEq d]
    (pForge : ℝ) (h0 : 0 ≤ pForge) (h1 : pForge ≤ 1) (ρHonest ρForged : MState d) :
    TrDistance (authMixtureMState pForge h0 h1 ρHonest ρForged) ρHonest ≤ pForge := by
  have hdiff : (authMixtureMState pForge h0 h1 ρHonest ρForged).m - ρHonest.m =
      (pForge : ℂ) • (ρForged.m - ρHonest.m) := by
    ext i j
    change ((1 - pForge : ℝ) : ℂ) * ρHonest.m i j + (pForge : ℂ) * ρForged.m i j - ρHonest.m i j =
      (pForge : ℂ) * (ρForged.m i j - ρHonest.m i j)
    push_cast; ring
  have heq : TrDistance (authMixtureMState pForge h0 h1 ρHonest ρForged) ρHonest =
      pForge * TrDistance ρForged ρHonest := by
    unfold TrDistance
    rw [← schattenNorm_one_eq_traceNorm, ← schattenNorm_one_eq_traceNorm, hdiff,
      schattenNorm_smul zero_lt_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
    ring
  rw [heq]
  exact mul_le_of_le_one_right h0 (traceDistance_le_one ρForged ρHonest)

def wcMac61AuthCQRenyiPAState {K A C E : Type} [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C] [Fintype E] [DecidableEq E]
    (h : K → A → C) (ρ : MState (A × E))
    (m₁ m₂ : Fin P61) (hne : m₁ ≠ m₂) (t₁ t₂ : Fin P61)
    (ρForged : MState ((K × C) × E)) : MState ((K × C) × E) :=
  authMixtureMState (wcMac61ForgeryProb m₁ m₂ t₁ t₂)
    (wcMac61ForgeryProb_nonneg m₁ m₂ hne t₁ t₂)
    (wcMac61ForgeryProb_le_one m₁ m₂ hne t₁ t₂)
    (hashJointCQState h ρ) ρForged

theorem authenticated_cq_renyi_pa_composable_security
    {K A C E : Type} [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype A] [DecidableEq A] [Fintype C] [Nonempty C] [DecidableEq C]
    [Fintype E] [DecidableEq E]
    {h : K → A → C} (hu : IsExactTwoUniversal (uniformPMF K) h)
    (α : ℝ) (hα1 : 1 < α) (hα2 : α ≤ 2)
    (ρ : MState (A × E)) (σ : MState E)
    (hcq : IsCQMat ρ.m) (hsupp : SupportedOnMat ρ.m ((1 : Matrix A A ℂ) ⊗ₖ σ.m))
    (m₁ m₂ : Fin P61) (hne : m₁ ≠ m₂) (t₁ t₂ : Fin P61)
    (ρForged : MState ((K × C) × E)) :
    TrDistance
      (wcMac61AuthCQRenyiPAState h ρ m₁ m₂ hne t₁ t₂ ρForged)
      ((MState.uniform : MState (K × C)) ⊗ᴹ ρ.traceLeft) ≤
      (2 : ℝ) ^ (2 / α - 2) *
        (2 : ℝ) ^ (((α - 1) / α) * (Real.logb 2 (Fintype.card C) - sandwichedRenyiCond α ρ.m σ.m)) +
        1 / (P61 : ℝ) := by
  have htri := trDistance_triangle
    (wcMac61AuthCQRenyiPAState h ρ m₁ m₂ hne t₁ t₂ ρForged)
    (hashJointCQState h ρ)
    ((MState.uniform : MState (K × C)) ⊗ᴹ ρ.traceLeft)
  have hauth : TrDistance (wcMac61AuthCQRenyiPAState h ρ m₁ m₂ hne t₁ t₂ ρForged)
      (hashJointCQState h ρ) ≤ 1 / (P61 : ℝ) :=
    (trDistance_authMixtureMState_le _ _ _ _ _).trans_eq (wcMac61ForgeryProb_eq m₁ m₂ hne t₁ t₂)
  have hpa : TrDistance (hashJointCQState h ρ) ((MState.uniform : MState (K × C)) ⊗ᴹ ρ.traceLeft) ≤
      (2 : ℝ) ^ (2 / α - 2) *
        (2 : ℝ) ^ (((α - 1) / α) * (Real.logb 2 (Fintype.card C) - sandwichedRenyiCond α ρ.m σ.m)) := by
    have hKpos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
    have hdiff : (hashJointCQState h ρ).m - ((MState.uniform : MState (K × C)) ⊗ᴹ ρ.traceLeft).m =
        Matrix.of fun (p q : (K × C) × E) =>
          if p.1.1 = q.1.1 then
            (((Fintype.card K : ℂ)⁻¹) •
              tensorIdMap (hashChannelMap (h p.1.1) - unifChannelMap A C) ρ.m) (p.1.2, p.2) (q.1.2, q.2)
          else 0 := by
      ext ⟨⟨k₁, c₁⟩, e₁⟩ ⟨⟨k₂, c₂⟩, e₂⟩
      simp only [hashJointCQState, mkHerm, HermitianMat.mat_mk, MState.m, MState.prod, MState.uniform,
        MState.ofClassical, MState.traceLeft, HermitianMat.kronecker_mat, HermitianMat.diagonal_mat,
        HermitianMat.traceLeft_mat, Matrix.sub_apply, Matrix.of_apply, Matrix.kronecker_apply,
        Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, ProbDistribution.uniform_def,
        Fintype.card_prod, Nat.cast_mul, _root_.mul_inv_rev]
      by_cases hk : k₁ = k₂
      · subst hk
        simp only [ite_true, tensorIdMap_sub, Matrix.sub_apply, mul_sub]
        congr 1
        change (if (k₁, c₁) = (k₁, c₂) then (((Fintype.card C : ℝ)⁻¹ * (Fintype.card K : ℝ)⁻¹ : ℝ) : ℂ) else 0) *
            ρ.m.traceLeft e₁ e₂ =
          (Fintype.card K : ℂ)⁻¹ * (Matrix.trace (fun a a' => ρ.m (a, e₁) (a', e₂)) •
            (((Fintype.card C : ℂ))⁻¹ • (1 : Matrix C C ℂ))) c₁ c₂
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.trace, Matrix.diag,
          Matrix.traceLeft_apply, Prod.mk.injEq, true_and]
        by_cases hc : c₁ = c₂
        · subst hc; simp only [ite_true, mul_one, Complex.ofReal_mul, Complex.ofReal_inv,
            Complex.ofReal_natCast]; ring
        · simp [hc]
      · have hne_kc : (k₁, c₁) ≠ (k₂, c₂) := fun h => hk (congrArg Prod.fst h)
        simp [hk, hne_kc]
    unfold TrDistance
    rw [← schattenNorm_one_eq_traceNorm, hdiff,
      schattenNorm_one_blockDiag_eq_sum (B := fun k =>
        ((Fintype.card K : ℂ)⁻¹) • tensorIdMap (hashChannelMap (h k) - unifChannelMap A C) ρ.m)]
    have hterm : ∀ k : K, schattenNorm 1 (((Fintype.card K : ℂ)⁻¹) •
        tensorIdMap (hashChannelMap (h k) - unifChannelMap A C) ρ.m) =
        (Fintype.card K : ℝ)⁻¹ * schattenNorm 1 (tensorIdMap (hashChannelMap (h k) - unifChannelMap A C) ρ.m) := fun k => by
      rw [schattenNorm_smul zero_lt_one, norm_inv, Complex.norm_natCast]
    simp_rw [hterm]
    have hrand := exactTwoUniversal_isRandomizingCQ (uniformPMF K) h hu E
    have h8 := (dupuis_renyi_privacy_amplification (uniformPMF K) α hα1 hα2 1 zero_le_one
      ρ.m σ.m ρ.psd ρ.trace_m σ.psd σ.trace_m hsupp).2 h hrand hcq
    rw [Real.one_rpow, mul_one, tsum_fintype] at h8
    have hsum_enn : ENNReal.ofReal (∑ k : K, (Fintype.card K : ℝ)⁻¹ *
        schattenNorm 1 (tensorIdMap (hashChannelMap (h k) - unifChannelMap A C) ρ.m)) =
        ∑ k : K, uniformPMF K k *
          ENNReal.ofReal (schattenNorm 1 (tensorIdMap (hashChannelMap (h k) - unifChannelMap A C) ρ.m)) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (inv_nonneg.mpr hKpos.le) (schattenNorm_nonneg _)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [uniformPMF_apply, ENNReal.ofReal_mul (inv_nonneg.mpr hKpos.le),
        ENNReal.ofReal_inv_of_pos hKpos, ENNReal.ofReal_natCast]
    rw [← hsum_enn] at h8
    have h8_real := ENNReal.toReal_mono ENNReal.ofReal_ne_top h8
    rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ => mul_nonneg (inv_nonneg.mpr hKpos.le) (schattenNorm_nonneg _)),
      ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by norm_num) _))] at h8_real
    have hhalf : (1 / 2 : ℝ) * (2 : ℝ) ^ (2 / α - 1) = (2 : ℝ) ^ (2 / α - 2) := by
      have h2inv : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
      rw [h2inv, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    calc (1 / 2 : ℝ) * ∑ k : K, (Fintype.card K : ℝ)⁻¹ *
          schattenNorm 1 (tensorIdMap (hashChannelMap (h k) - unifChannelMap A C) ρ.m)
      _ ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ (2 / α - 1) *
            (2 : ℝ) ^ (((α - 1) / α) * (Real.logb 2 (Fintype.card C) - sandwichedRenyiCond α ρ.m σ.m))) :=
          mul_le_mul_of_nonneg_left h8_real (by norm_num)
      _ = (2 : ℝ) ^ (2 / α - 2) *
            (2 : ℝ) ^ (((α - 1) / α) * (Real.logb 2 (Fintype.card C) - sandwichedRenyiCond α ρ.m σ.m)) := by
          rw [← mul_assoc, hhalf]
  linarith

theorem constHash_not_exactTwoUniversal {K A C : Type*} [Fintype K] [Nonempty K]
    [Fintype C] [DecidableEq C] (c₀ : C) (a₁ a₂ : A) (hne : a₁ ≠ a₂) (hC : 2 ≤ Fintype.card C) :
    ¬ IsExactTwoUniversal (uniformPMF K) (fun (_ : K) (_ : A) => c₀) := by
  intro hu
  have h := hu a₁ a₂ hne
  have hset : {k : K | c₀ = c₀} = Set.univ := by ext k; simp
  rw [hset, PMF.toOuterMeasure_apply, Set.indicator_univ, (uniformPMF K).tsum_coe] at h
  have h1 : (1 : ℝ≥0∞) = ((Fintype.card C : ℝ≥0∞))⁻¹ := h
  have htoReal := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_natCast] at htoReal
  have hC2 : (2 : ℝ) ≤ (Fintype.card C : ℝ) := by exact_mod_cast hC
  have hinv : (Fintype.card C : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hC2
  linarith

private def unitaryKronecker {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂]
    (U₁ : Matrix.unitaryGroup d₁ ℂ) (U₂ : Matrix.unitaryGroup d₂ ℂ) :
    Matrix.unitaryGroup (d₁ × d₂) ℂ :=
  ⟨U₁.val ⊗ₖ U₂.val, unitary_mk_of_conj_mul (by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, unitary_conj_mul U₁,
      unitary_conj_mul U₂, Matrix.one_kronecker_one])⟩

private theorem schattenNorm_one_kronecker {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] (A : Matrix d₁ d₁ ℂ) (B : Matrix d₂ d₂ ℂ) :
    schattenNorm 1 (A ⊗ₖ B) = schattenNorm 1 A * schattenNorm 1 B := by
  obtain ⟨U₁, V₁, s₁, hs₁, h1⟩ := svd_exists A
  obtain ⟨U₂, V₂, s₂, hs₂, h2⟩ := svd_exists B
  let Ubig : Matrix.unitaryGroup (d₁ × d₂) ℂ := unitaryKronecker U₁ U₂
  let Vbig : Matrix.unitaryGroup (d₁ × d₂) ℂ := unitaryKronecker V₁ V₂
  let sbig : d₁ × d₂ → ℝ := fun p => s₁ p.1 * s₂ p.2
  have hdiag : Matrix.diagonal (fun i => (s₁ i : ℂ)) ⊗ₖ Matrix.diagonal (fun j => (s₂ j : ℂ)) =
      Matrix.diagonal (fun p : d₁ × d₂ => (sbig p : ℂ)) := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [sbig, Matrix.kronecker_apply, Matrix.diagonal_apply, Prod.mk.injEq, Complex.ofReal_mul]
    by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj]
  have hUval : Ubig.val = U₁.val ⊗ₖ U₂.val := rfl
  have hVval : Vbig.valᴴ = V₁.valᴴ ⊗ₖ V₂.valᴴ := by
    change (V₁.val ⊗ₖ V₂.val)ᴴ = _
    exact Matrix.conjTranspose_kronecker V₁.val V₂.val
  have hsvd : A ⊗ₖ B = Ubig.val * Matrix.diagonal (fun p => (sbig p : ℂ)) * Vbig.valᴴ := by
    rw [h1, h2, hUval, hVval, ← hdiag, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  have hLHS : schattenNorm 1 (A ⊗ₖ B) = (∑ p : d₁ × d₂, sbig p ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) :=
    schattenNorm_eq_sum_rpow_of_svd (U := Ubig) (V := Vbig) (s := sbig) (p := 1)
      (fun p => mul_nonneg (hs₁ p.1) (hs₂ p.2)) hsvd
  have hA : schattenNorm 1 A = (∑ i : d₁, s₁ i ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) :=
    schattenNorm_eq_sum_rpow_of_svd (U := U₁) (V := V₁) (s := s₁) (p := 1) hs₁ h1
  have hB : schattenNorm 1 B = (∑ j : d₂, s₂ j ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) :=
    schattenNorm_eq_sum_rpow_of_svd (U := U₂) (V := V₂) (s := s₂) (p := 1) hs₂ h2
  rw [hLHS, hA, hB]
  simp only [Real.rpow_one, div_one, sbig, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

def wcMac61TwoMsgForgeryProb (m₁ m₂ m₃ t₁ t₂ t₃ : Fin P61) : ℝ :=
  ((Finset.univ.filter (fun k : Fin P61 × Fin P61 =>
      wcMacHash P61 k m₁ = t₁ ∧ wcMacHash P61 k m₂ = t₂ ∧ wcMacHash P61 k m₃ = t₃)).card : ℝ) /
    ((Finset.univ.filter (fun k : Fin P61 × Fin P61 =>
      wcMacHash P61 k m₁ = t₁ ∧ wcMacHash P61 k m₂ = t₂)).card : ℝ)

theorem wcMac61TwoMsgForgeryProb_eq_one (m₁ m₂ m₃ : Fin P61) (hne : m₁ ≠ m₂)
    (k₀ : Fin P61 × Fin P61) :
    wcMac61TwoMsgForgeryProb m₁ m₂ m₃
      (wcMacHash P61 k₀ m₁) (wcMacHash P61 k₀ m₂) (wcMacHash P61 k₀ m₃) = 1 := by
  have h2 : Finset.univ.filter (fun k : Fin P61 × Fin P61 =>
      wcMacHash P61 k m₁ = wcMacHash P61 k₀ m₁ ∧ wcMacHash P61 k m₂ = wcMacHash P61 k₀ m₂) = {k₀} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ => wcMac61_two_message_key_reuse_unique_key m₁ m₂ hne k k₀ h1 h2,
      fun h => by subst h; exact ⟨rfl, rfl⟩⟩
  have h3 : Finset.univ.filter (fun k : Fin P61 × Fin P61 =>
      wcMacHash P61 k m₁ = wcMacHash P61 k₀ m₁ ∧ wcMacHash P61 k m₂ = wcMacHash P61 k₀ m₂ ∧
      wcMacHash P61 k m₃ = wcMacHash P61 k₀ m₃) = {k₀} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2, _⟩ => wcMac61_two_message_key_reuse_unique_key m₁ m₂ hne k k₀ h1 h2,
      fun h => by subst h; exact ⟨rfl, rfl, rfl⟩⟩
  simp [wcMac61TwoMsgForgeryProb, h2, h3]

theorem auth_cq_key_reuse_breaks_composable_secrecy
    {K A C E : Type} [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype A] [DecidableEq A] [Fintype C] [Nonempty C] [DecidableEq C]
    [Fintype E] [Nonempty E] [DecidableEq E]
    (h : K → A → C) (ρ : MState (A × E))
    (hC : 2 ≤ Fintype.card C) (kc₀ : K × C)
    (m₁ m₂ m₃ : Fin P61) (hne : m₁ ≠ m₂) (k₀ : Fin P61 × Fin P61) :
    (1 / 2 : ℝ) ≤
      TrDistance
        (authMixtureMState
          (wcMac61TwoMsgForgeryProb m₁ m₂ m₃
            (wcMacHash P61 k₀ m₁) (wcMacHash P61 k₀ m₂) (wcMacHash P61 k₀ m₃))
          (by rw [wcMac61TwoMsgForgeryProb_eq_one m₁ m₂ m₃ hne k₀]; exact zero_le_one)
          (by rw [wcMac61TwoMsgForgeryProb_eq_one m₁ m₂ m₃ hne k₀])
          (hashJointCQState h ρ)
          (MState.ofClassical (finDistToProbDist (pointDist kc₀)) ⊗ᴹ ρ.traceLeft))
        ((MState.uniform : MState (K × C)) ⊗ᴹ ρ.traceLeft) := by
  have hp1 := wcMac61TwoMsgForgeryProb_eq_one m₁ m₂ m₃ hne k₀
  have hmix : authMixtureMState
      (wcMac61TwoMsgForgeryProb m₁ m₂ m₃
        (wcMacHash P61 k₀ m₁) (wcMacHash P61 k₀ m₂) (wcMacHash P61 k₀ m₃))
      (by rw [hp1]; exact zero_le_one)
      (by rw [hp1])
      (hashJointCQState h ρ)
      (MState.ofClassical (finDistToProbDist (pointDist kc₀)) ⊗ᴹ ρ.traceLeft) =
      MState.ofClassical (finDistToProbDist (pointDist kc₀)) ⊗ᴹ ρ.traceLeft := by
    apply MState.ext
    change (1 - wcMac61TwoMsgForgeryProb m₁ m₂ m₃
        (wcMacHash P61 k₀ m₁) (wcMacHash P61 k₀ m₂) (wcMacHash P61 k₀ m₃)) •
        (hashJointCQState h ρ).M +
      (wcMac61TwoMsgForgeryProb m₁ m₂ m₃
        (wcMacHash P61 k₀ m₁) (wcMacHash P61 k₀ m₂) (wcMacHash P61 k₀ m₃)) • _ = _
    rw [hp1]
    simp
  rw [hmix]
  let P : MState (K × C) := MState.ofClassical (finDistToProbDist (pointDist kc₀))
  let U : MState (K × C) := MState.uniform
  have hdiff : (P ⊗ᴹ ρ.traceLeft).m - (U ⊗ᴹ ρ.traceLeft).m = (P.m - U.m) ⊗ₖ ρ.traceLeft.m := by
    ext ⟨kc₁, e₁⟩ ⟨kc₂, e₂⟩
    simp only [MState.m, MState.prod, HermitianMat.kronecker_mat, Matrix.sub_apply,
      Matrix.kronecker_apply]
    ring
  have hsn : schattenNorm 1 ((P.m - U.m) ⊗ₖ ρ.traceLeft.m) =
      schattenNorm 1 (P.m - U.m) * schattenNorm 1 ρ.traceLeft.m :=
    schattenNorm_one_kronecker (P.m - U.m) ρ.traceLeft.m
  have htr : TrDistance (P ⊗ᴹ ρ.traceLeft) (U ⊗ᴹ ρ.traceLeft) = TrDistance P U := by
    unfold TrDistance
    rw [← schattenNorm_one_eq_traceNorm, ← schattenNorm_one_eq_traceNorm, hdiff, hsn,
      schattenNorm_one_posSemidef ρ.traceLeft.psd, ρ.traceLeft.trace_m, Complex.one_re, mul_one]
  rw [htr]
  change (1 / 2 : ℝ) ≤ TrDistance (MState.ofClassical (finDistToProbDist (pointDist kc₀))) MState.uniform
  rw [← ofClassical_finDist_uniform_eq_uniform, trDistance_ofClassical_eq_tvDist,
    tvDist_pointDist_uniform]
  have hKC : 2 ≤ Fintype.card (K × C) := by
    rw [Fintype.card_prod]
    have hK1 : 1 ≤ Fintype.card K := Fintype.card_pos
    nlinarith
  have hNreal : (2 : ℝ) ≤ (Fintype.card (K × C) : ℝ) := by exact_mod_cast hKC
  have hinv : 1 / (Fintype.card (K × C) : ℝ) ≤ 1 / 2 := by
    rw [one_div_le_one_div (by linarith) (by norm_num)]
    exact hNreal
  linarith

theorem constHash_breaks_cq_pa_security {K A C E : Type} [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype A] [DecidableEq A] [Fintype C] [Nonempty C] [DecidableEq C]
    [Fintype E] [DecidableEq E] (c₀ : C) (hC : 2 ≤ Fintype.card C) (ρ : MState (A × E)) :
    (1 / 2 : ℝ) ≤
      TrDistance (hashJointCQState (fun (_ : K) (_ : A) => c₀) ρ)
        ((MState.uniform : MState (K × C)) ⊗ᴹ ρ.traceLeft) := by
  let P : MState C := MState.ofClassical (finDistToProbDist (pointDist c₀))
  let U : MState C := MState.uniform
  have hKpos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  have hblock : tensorIdMap (hashChannelMap (fun _ : A => c₀) - unifChannelMap A C) ρ.m =
      (P.m - U.m) ⊗ₖ ρ.traceLeft.m := by
    ext ⟨c₁, e₁⟩ ⟨c₂, e₂⟩
    rw [tensorIdMap_sub, Matrix.sub_apply]
    simp only [P, U, MState.m, MState.uniform, MState.ofClassical, MState.traceLeft,
      HermitianMat.diagonal_mat, HermitianMat.traceLeft_mat, Matrix.kronecker_apply,
      Matrix.sub_apply, Matrix.diagonal_apply, ProbDistribution.uniform_def,
      finDistToProbDist, pointDist, Matrix.traceLeft_apply]
    have h1 : tensorIdMap (hashChannelMap (fun _ : A => c₀)) ρ.m (c₁, e₁) (c₂, e₂) =
        (if c₁ = c₂ then ((if c₁ = c₀ then (1 : ℝ) else 0) : ℂ) else 0) *
          ∑ a : A, ρ.m (a, e₁) (a, e₂) := by
      change (hashChannelMap (fun _ : A => c₀)) (fun a₁ a₂ => ρ.m (a₁, e₁) (a₂, e₂)) c₁ c₂ = _
      simp only [hashChannelMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply,
        Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      by_cases hc1 : c₁ = c₀ <;> by_cases hc2 : c₂ = c₀
      · simp [hc1, hc2, MState.m]
      · have h12 : c₁ ≠ c₂ := fun h => hc2 (h ▸ hc1)
        have hc2' : c₀ ≠ c₂ := Ne.symm hc2
        simp [hc1, hc2', h12]
      · have hc1' : c₀ ≠ c₁ := Ne.symm hc1
        simp [hc1, hc1']
      · have hc1' : c₀ ≠ c₁ := Ne.symm hc1
        simp [hc1, hc1']
    have h2 : tensorIdMap (unifChannelMap A C) ρ.m (c₁, e₁) (c₂, e₂) =
        (if c₁ = c₂ then (((Fintype.card C : ℝ)⁻¹ : ℝ) : ℂ) else 0) *
          ∑ a : A, ρ.m (a, e₁) (a, e₂) := by
      change (Matrix.trace (fun a₁ a₂ => ρ.m (a₁, e₁) (a₂, e₂)) •
        (((Fintype.card C : ℂ))⁻¹ • (1 : Matrix C C ℂ))) c₁ c₂ = _
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.trace, Matrix.diag]
      by_cases h12 : c₁ = c₂
      · subst h12; simp only [ite_true, mul_one, Complex.ofReal_inv, Complex.ofReal_natCast]; ring
      · simp [h12]
    rw [h1, h2]
    simp only [ProbDistribution.mk'_coe, MState.m]
    by_cases hc12 : c₁ = c₂
    · subst hc12
      by_cases hc0 : c₁ = c₀ <;> simp [hc0]
      · ring
    · simp [hc12]
  have hdiff : (hashJointCQState (fun (_ : K) (_ : A) => c₀) ρ).m -
      ((MState.uniform : MState (K × C)) ⊗ᴹ ρ.traceLeft).m =
      Matrix.of fun (p q : (K × C) × E) =>
        if p.1.1 = q.1.1 then
          (((Fintype.card K : ℂ)⁻¹) • ((P.m - U.m) ⊗ₖ ρ.traceLeft.m)) (p.1.2, p.2) (q.1.2, q.2)
        else 0 := by
    ext ⟨⟨k₁, c₁⟩, e₁⟩ ⟨⟨k₂, c₂⟩, e₂⟩
    simp only [hashJointCQState, mkHerm, HermitianMat.mat_mk, MState.m, MState.prod, MState.uniform,
      MState.ofClassical, MState.traceLeft, HermitianMat.kronecker_mat, HermitianMat.diagonal_mat,
      HermitianMat.traceLeft_mat, Matrix.sub_apply, Matrix.of_apply, Matrix.kronecker_apply,
      Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, ProbDistribution.uniform_def,
      Fintype.card_prod, Nat.cast_mul, _root_.mul_inv_rev]
    by_cases hk : k₁ = k₂
    · subst hk
      have hb : tensorIdMap (hashChannelMap (fun _ : A => c₀) - unifChannelMap A C) ρ.m (c₁, e₁) (c₂, e₂) =
          (P.m c₁ c₂ - U.m c₁ c₂) * ρ.traceLeft.m e₁ e₂ := by
        simpa [Matrix.kronecker_apply, Matrix.sub_apply] using congrFun₂ hblock (c₁, e₁) (c₂, e₂)
      simp only [ite_true]
      change (Fintype.card K : ℂ)⁻¹ * tensorIdMap (hashChannelMap (fun _ : A => c₀)) ρ.m (c₁, e₁) (c₂, e₂) -
          (if (k₁, c₁) = (k₁, c₂) then (((Fintype.card C : ℝ)⁻¹ * (Fintype.card K : ℝ)⁻¹ : ℝ) : ℂ) else 0) *
            ρ.m.traceLeft e₁ e₂ =
        (Fintype.card K : ℂ)⁻¹ * ((P.m c₁ c₂ - U.m c₁ c₂) * ρ.traceLeft.m e₁ e₂)
      rw [← hb, tensorIdMap_sub, Matrix.sub_apply, mul_sub]
      congr 1
      change (if (k₁, c₁) = (k₁, c₂) then (((Fintype.card C : ℝ)⁻¹ * (Fintype.card K : ℝ)⁻¹ : ℝ) : ℂ) else 0) *
          ρ.m.traceLeft e₁ e₂ =
        (Fintype.card K : ℂ)⁻¹ * (Matrix.trace (fun a a' => ρ.m (a, e₁) (a', e₂)) •
          (((Fintype.card C : ℂ))⁻¹ • (1 : Matrix C C ℂ))) c₁ c₂
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.trace, Matrix.diag,
        Matrix.traceLeft_apply, Prod.mk.injEq, true_and]
      by_cases hc : c₁ = c₂
      · subst hc; simp only [ite_true, mul_one, Complex.ofReal_mul, Complex.ofReal_inv,
          Complex.ofReal_natCast]; ring
      · simp [hc]
    · have hne_kc : (k₁, c₁) ≠ (k₂, c₂) := fun h => hk (congrArg Prod.fst h)
      simp [hk, hne_kc]
  have htr_eq : TrDistance (hashJointCQState (fun (_ : K) (_ : A) => c₀) ρ)
      ((MState.uniform : MState (K × C)) ⊗ᴹ ρ.traceLeft) = TrDistance P U := by
    unfold TrDistance
    rw [← schattenNorm_one_eq_traceNorm, ← schattenNorm_one_eq_traceNorm, hdiff,
      schattenNorm_one_blockDiag_eq_sum (B := fun _ : K =>
        ((Fintype.card K : ℂ)⁻¹) • ((P.m - U.m) ⊗ₖ ρ.traceLeft.m))]
    have hterm : schattenNorm 1 (((Fintype.card K : ℂ)⁻¹) • ((P.m - U.m) ⊗ₖ ρ.traceLeft.m)) =
        (Fintype.card K : ℝ)⁻¹ * schattenNorm 1 (P.m - U.m) := by
      rw [schattenNorm_smul zero_lt_one, norm_inv, Complex.norm_natCast,
        schattenNorm_one_kronecker, schattenNorm_one_posSemidef ρ.traceLeft.psd,
        ρ.traceLeft.trace_m, Complex.one_re, mul_one]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hterm]
    field_simp [hKpos.ne']
  rw [htr_eq]
  change (1 / 2 : ℝ) ≤ TrDistance (MState.ofClassical (finDistToProbDist (pointDist c₀))) MState.uniform
  rw [← ofClassical_finDist_uniform_eq_uniform, trDistance_ofClassical_eq_tvDist,
    tvDist_pointDist_uniform]
  have hCreal : (2 : ℝ) ≤ (Fintype.card C : ℝ) := by exact_mod_cast hC
  have hinv : 1 / (Fintype.card C : ℝ) ≤ 1 / 2 := by
    rw [one_div_le_one_div (by linarith) (by norm_num)]
    exact hCreal
  linarith

def bitDotHash42 (k a : Fin 4) : Fin 2 :=
  ⟨((k.val / 2) * (a.val / 2) + (k.val % 2) * (a.val % 2)) % 2, Nat.mod_lt _ (by decide)⟩

theorem bitDotHash42_distinct_outputs : bitDotHash42 1 0 ≠ bitDotHash42 1 1 := by
  decide

theorem bitDotHash42_isExactTwoUniversal :
    IsExactTwoUniversal (uniformPMF (Fin 4)) bitDotHash42 := by
  intro a₁ a₂ hne
  rw [PMF.toOuterMeasure_apply]
  have hsum : ∑' k : Fin 4, ({k : Fin 4 | bitDotHash42 k a₁ = bitDotHash42 k a₂}.indicator
      (uniformPMF (Fin 4)) k) =
      ((Finset.univ.filter (fun k : Fin 4 => bitDotHash42 k a₁ = bitDotHash42 k a₂)).card : ℝ≥0∞) *
        ((4 : ℝ≥0∞))⁻¹ := by
    rw [tsum_fintype]
    have h1 : ∑ k : Fin 4, ({k : Fin 4 | bitDotHash42 k a₁ = bitDotHash42 k a₂}.indicator
          (uniformPMF (Fin 4)) k) =
        ∑ k : Fin 4, if bitDotHash42 k a₁ = bitDotHash42 k a₂ then ((4 : ℝ≥0∞))⁻¹ else 0 :=
      Finset.sum_congr rfl fun k _ => by
        by_cases hk : bitDotHash42 k a₁ = bitDotHash42 k a₂ <;>
          simp [Set.indicator, hk, uniformPMF_apply]
    rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  have hcard : (Finset.univ.filter (fun k : Fin 4 => bitDotHash42 k a₁ = bitDotHash42 k a₂)).card = 2 := by
    fin_cases a₁ <;> fin_cases a₂ <;> first | exact absurd rfl hne | decide
  rw [hcard, Fintype.card_fin]
  simp only [Nat.cast_ofNat]
  have h4 : (4 : ℝ≥0∞) = (2 : ℝ≥0∞) * (2 : ℝ≥0∞) := by norm_num
  rw [h4, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

def cqTwoQubitMat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q =>
    if p.1 = 0 ∧ q.1 = 0 then (4 : ℂ)⁻¹
    else if p = (1, 0) ∧ q = (1, 0) then (2 : ℂ)⁻¹
    else 0

def cqTwoQubitWitness : MState (Fin 2 × Fin 2) :=
  have hHerm : cqTwoQubitMat.IsHermitian := by
    ext ⟨a₁, e₁⟩ ⟨a₂, e₂⟩
    fin_cases a₁ <;> fin_cases e₁ <;> fin_cases a₂ <;> fin_cases e₂ <;>
      simp [cqTwoQubitMat]
  { M := mkHerm cqTwoQubitMat hHerm
    nonneg := by
      rw [HermitianMat.zero_le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hHerm, fun x => ?_⟩
      change 0 ≤ star x ⬝ᵥ cqTwoQubitMat.mulVec x
      have hquad : star x ⬝ᵥ cqTwoQubitMat.mulVec x =
          (((4 : ℝ)⁻¹ : ℝ) : ℂ) * (star (x (0, 0) + x (0, 1)) * (x (0, 0) + x (0, 1))) +
          (((2 : ℝ)⁻¹ : ℝ) : ℂ) * (star (x (1, 0)) * x (1, 0)) := by
        simp only [dotProduct, Matrix.mulVec, cqTwoQubitMat, Matrix.of_apply, Pi.star_apply,
          Fintype.sum_prod_type, Fin.sum_univ_two, star_add]
        simp only [and_true, and_self, ite_true, zero_ne_one, one_ne_zero, and_false,
          ite_false, Prod.mk.injEq, zero_mul, mul_zero, add_zero, zero_add, Complex.ofReal_inv,
          Complex.ofReal_ofNat]
        ring
      rw [hquad]
      have h1 : star (x (0, 0) + x (0, 1)) * (x (0, 0) + x (0, 1)) =
          ((‖x (0, 0) + x (0, 1)‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      have h2 : star (x (1, 0)) * x (1, 0) = ((‖x (1, 0)‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [h1, h2, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
      exact Complex.zero_le_real.mpr (by positivity)
    tr := by
      change cqTwoQubitMat.trace.re = 1
      have htr : cqTwoQubitMat.trace = 1 := by
        simp only [Matrix.trace, Matrix.diag, cqTwoQubitMat, Matrix.of_apply,
          Fintype.sum_prod_type, Fin.sum_univ_two]
        norm_num
      rw [htr, Complex.one_re] }

theorem cqTwoQubitWitness_isCQ : IsCQMat cqTwoQubitWitness.m := by
  intro a a' e e' hne
  fin_cases a <;> fin_cases a' <;> simp_all [cqTwoQubitWitness, cqTwoQubitMat, MState.m, mkHerm]

theorem cqTwoQubitWitness_supportedOn_uniform :
    SupportedOnMat cqTwoQubitWitness.m
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (MState.uniform : MState (Fin 2)).m) := by
  have hid : (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (MState.uniform : MState (Fin 2)).m =
      ((2 : ℂ)⁻¹) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
    ext ⟨a₁, e₁⟩ ⟨a₂, e₂⟩
    simp only [MState.m, MState.uniform, MState.ofClassical, HermitianMat.diagonal_mat,
      Matrix.kronecker_apply, Matrix.one_apply, Matrix.diagonal_apply, Matrix.smul_apply,
      smul_eq_mul, ProbDistribution.uniform_def, Fintype.card_fin, Complex.ofReal_inv,
      Complex.ofReal_ofNat, Prod.mk.injEq]
    by_cases ha : a₁ = a₂ <;> by_cases he : e₁ = e₂ <;> simp [ha, he]
  intro v _
  refine ⟨(2 : ℂ) • v, ?_⟩
  rw [Matrix.mulVecLin_apply, hid, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul,
    inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]

theorem cqTwoQubitWitness_offdiag_ne_zero :
    cqTwoQubitWitness.m (0, 0) (0, 1) ≠ 0 := by
  simp [cqTwoQubitWitness, cqTwoQubitMat, MState.m, mkHerm]

end SiliconCoupledCQPA

section IidTensorPowerRenyiChainRule

open scoped RealInnerProductSpace

abbrev PowIdx (X : Type) : ℕ → Type
  | 0 => PUnit
  | n + 1 => X × PowIdx X n

scoped instance instFintypePowIdx (X : Type) [Fintype X] : ∀ n : ℕ, Fintype (PowIdx X n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n + 1 =>
      letI := instFintypePowIdx X n
      inferInstanceAs (Fintype (X × PowIdx X n))

scoped instance instDecidableEqPowIdx (X : Type) [DecidableEq X] : ∀ n : ℕ, DecidableEq (PowIdx X n)
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | n + 1 =>
      letI := instDecidableEqPowIdx X n
      inferInstanceAs (DecidableEq (X × PowIdx X n))

scoped instance instNonemptyPowIdx (X : Type) [Nonempty X] : ∀ n : ℕ, Nonempty (PowIdx X n)
  | 0 => ⟨PUnit.unit⟩
  | n + 1 =>
      letI := instNonemptyPowIdx X n
      inferInstanceAs (Nonempty (X × PowIdx X n))

def bipartiteProdEquiv (A₁ E₁ A₂ E₂ : Type*) :
    (A₁ × A₂) × (E₁ × E₂) ≃ (A₁ × E₁) × (A₂ × E₂) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def mstateKronecker {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (ρ₁ : MState d₁) (ρ₂ : MState d₂) : MState (d₁ × d₂) where
  M := HermitianMat.kronecker ρ₁.M ρ₂.M
  nonneg := HermitianMat.kronecker_nonneg ρ₁.nonneg ρ₂.nonneg
  tr := by
    change (ρ₁.m ⊗ₖ ρ₂.m).trace.re = 1
    rw [Matrix.trace_kronecker, ρ₁.trace_m, ρ₂.trace_m, mul_one, Complex.one_re]

def bipartiteTensor {A₁ E₁ A₂ E₂ : Type*}
    [Fintype A₁] [DecidableEq A₁] [Fintype E₁] [DecidableEq E₁]
    [Fintype A₂] [DecidableEq A₂] [Fintype E₂] [DecidableEq E₂]
    (ρ₁ : MState (A₁ × E₁)) (ρ₂ : MState (A₂ × E₂)) :
    MState ((A₁ × A₂) × (E₁ × E₂)) :=
  (mstateKronecker ρ₁ ρ₂).relabel (bipartiteProdEquiv A₁ E₁ A₂ E₂)

def bipartiteTensorPow {A E : Type} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]
    (ρ : MState (A × E)) : (n : ℕ) → MState (PowIdx A n × PowIdx E n)
  | 0 => MState.uniform
  | n + 1 => bipartiteTensor ρ (bipartiteTensorPow ρ n)

theorem isCQMat_bipartiteTensor {A₁ E₁ A₂ E₂ : Type*}
    [Fintype A₁] [DecidableEq A₁] [Fintype E₁] [DecidableEq E₁]
    [Fintype A₂] [DecidableEq A₂] [Fintype E₂] [DecidableEq E₂]
    {ρ₁ : MState (A₁ × E₁)} {ρ₂ : MState (A₂ × E₂)}
    (h₁ : IsCQMat ρ₁.m) (h₂ : IsCQMat ρ₂.m) :
    IsCQMat (bipartiteTensor ρ₁ ρ₂).m := by
  intro ⟨a₁, a₂⟩ ⟨a₁', a₂'⟩ ⟨e₁, e₂⟩ ⟨e₁', e₂'⟩ hne
  change ρ₁.m (a₁, e₁) (a₁', e₁') * ρ₂.m (a₂, e₂) (a₂', e₂') = 0
  by_cases ha₁ : a₁ = a₁'
  · have ha₂ : a₂ ≠ a₂' := fun h => hne (Prod.ext ha₁ h)
    rw [h₂ a₂ a₂' e₂ e₂' ha₂, mul_zero]
  · rw [h₁ a₁ a₁' e₁ e₁' ha₁, zero_mul]

theorem isCQMat_bipartiteTensorPow {A E : Type} [Fintype A] [DecidableEq A]
    [Fintype E] [DecidableEq E] {ρ : MState (A × E)} (hρ : IsCQMat ρ.m) :
    ∀ n : ℕ, IsCQMat (bipartiteTensorPow ρ n).m
  | 0 => by
      intro a a' _ _ hne
      exact absurd (Subsingleton.elim a a') hne
  | n + 1 => isCQMat_bipartiteTensor hρ (isCQMat_bipartiteTensorPow hρ n)

private theorem spectral_decomp_matrix {d : Type*} [Fintype d] [DecidableEq d]
    {M : Matrix d d ℂ} (hM : M.IsHermitian) :
    M = hM.eigenvectorUnitary.val *
      Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) *
      hM.eigenvectorUnitary.valᴴ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
    hM.spectral_theorem

private theorem genPowMat_kronecker {E₁ E₂ : Type*}
    [Fintype E₁] [DecidableEq E₁] [Fintype E₂] [DecidableEq E₂]
    (s : ℝ) {σ₁ : Matrix E₁ E₁ ℂ} {σ₂ : Matrix E₂ E₂ ℂ}
    (hσ₁ : σ₁.PosSemidef) (hσ₂ : σ₂.PosSemidef) :
    genPowMat s (σ₁ ⊗ₖ σ₂) = genPowMat s σ₁ ⊗ₖ genPowMat s σ₂ := by
  have hσ₁₂ : (σ₁ ⊗ₖ σ₂).PosSemidef := hσ₁.PosSemidef_kronecker hσ₂
  let H₁ : HermitianMat E₁ ℂ := mkHerm σ₁ hσ₁.isHermitian
  let H₂ : HermitianMat E₂ ℂ := mkHerm σ₂ hσ₂.isHermitian
  let H₁₂ : HermitianMat (E₁ × E₂) ℂ := mkHerm (σ₁ ⊗ₖ σ₂) hσ₁₂.isHermitian
  let U₁ := H₁.H.eigenvectorUnitary
  let U₂ := H₂.H.eigenvectorUnitary
  let U₁₂ := unitaryKronecker U₁ U₂
  let ev₁ := H₁.H.eigenvalues
  let ev₂ := H₂.H.eigenvalues
  let lam : E₁ × E₂ → ℝ := fun p => ev₁ p.1 * ev₂ p.2
  have hspec₁ : σ₁ = U₁.val * Matrix.diagonal (fun i => (ev₁ i : ℂ)) * U₁.valᴴ :=
    spectral_decomp_matrix hσ₁.isHermitian
  have hspec₂ : σ₂ = U₂.val * Matrix.diagonal (fun j => (ev₂ j : ℂ)) * U₂.valᴴ :=
    spectral_decomp_matrix hσ₂.isHermitian
  have hdiag : Matrix.diagonal (fun i => (ev₁ i : ℂ)) ⊗ₖ Matrix.diagonal (fun j => (ev₂ j : ℂ)) =
      Matrix.diagonal (fun p : E₁ × E₂ => (lam p : ℂ)) := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [lam, Matrix.kronecker_apply, Matrix.diagonal_apply, Prod.mk.injEq, Complex.ofReal_mul]
    by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj]
  have hH₁₂ : H₁₂.mat = U₁₂.val * Matrix.diagonal (fun p => (lam p : ℂ)) * U₁₂.valᴴ := by
    change σ₁ ⊗ₖ σ₂ = _
    have hUval : U₁₂.val = U₁.val ⊗ₖ U₂.val := rfl
    have hUhval : U₁₂.valᴴ = U₁.valᴴ ⊗ₖ U₂.valᴴ := Matrix.conjTranspose_kronecker U₁.val U₂.val
    rw [hspec₁, hspec₂, hUhval, hUval, ← hdiag, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  let f : ℝ → ℝ := fun x => if x = 0 then 0 else x ^ s
  have hf_mul : ∀ p : E₁ × E₂, f (lam p) = f (ev₁ p.1) * f (ev₂ p.2) := fun p => by
    simp only [f, lam]
    have h1 : 0 ≤ ev₁ p.1 := hσ₁.eigenvalues_nonneg p.1
    have h2 : 0 ≤ ev₂ p.2 := hσ₂.eigenvalues_nonneg p.2
    by_cases hz1 : ev₁ p.1 = 0
    · simp [hz1]
    · by_cases hz2 : ev₂ p.2 = 0
      · simp [hz2]
      · have hprod : ev₁ p.1 * ev₂ p.2 ≠ 0 := mul_ne_zero hz1 hz2
        rw [if_neg hprod, if_neg hz1, if_neg hz2, Real.mul_rpow h1 h2]
  have hdiag_f : Matrix.diagonal (fun p : E₁ × E₂ => (f (lam p) : ℂ)) =
      Matrix.diagonal (fun i => (f (ev₁ i) : ℂ)) ⊗ₖ Matrix.diagonal (fun j => (f (ev₂ j) : ℂ)) := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [Matrix.kronecker_apply, Matrix.diagonal_apply, Prod.mk.injEq]
    by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj, hf_mul]
  unfold genPowMat
  rw [dif_pos hσ₁₂.isHermitian, dif_pos hσ₁.isHermitian, dif_pos hσ₂.isHermitian]
  unfold genPowHerm
  change (H₁₂.cfc f).mat = (H₁.cfc f).mat ⊗ₖ (H₂.cfc f).mat
  rw [HermitianMat.cfc_eq_of_eigenvector_basis H₁₂ f U₁₂ lam hH₁₂, hdiag_f,
    HermitianMat.cfc_mat_eq H₁ f, HermitianMat.cfc_mat_eq H₂ f]
  have hUval : U₁₂.val = U₁.val ⊗ₖ U₂.val := rfl
  have hUhval : U₁₂.valᴴ = U₁.valᴴ ⊗ₖ U₂.valᴴ := Matrix.conjTranspose_kronecker U₁.val U₂.val
  rw [hUhval, hUval, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

private theorem traceRpowMat_kronecker {d₁ d₂ : Type*}
    [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    {α : ℝ} (hα : 0 < α) {X : Matrix d₁ d₁ ℂ} {Y : Matrix d₂ d₂ ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    traceRpowMat α (X ⊗ₖ Y) = traceRpowMat α X * traceRpowMat α Y := by
  have hXY : (X ⊗ₖ Y).PosSemidef := hX.PosSemidef_kronecker hY
  let HX : HermitianMat d₁ ℂ := mkHerm X hX.isHermitian
  let HY : HermitianMat d₂ ℂ := mkHerm Y hY.isHermitian
  let HXY : HermitianMat (d₁ × d₂) ℂ := mkHerm (X ⊗ₖ Y) hXY.isHermitian
  let UX := HX.H.eigenvectorUnitary
  let UY := HY.H.eigenvectorUnitary
  let UXY := unitaryKronecker UX UY
  let evX := HX.H.eigenvalues
  let evY := HY.H.eigenvalues
  let lam : d₁ × d₂ → ℝ := fun p => evX p.1 * evY p.2
  have hspecX : X = UX.val * Matrix.diagonal (fun i => (evX i : ℂ)) * UX.valᴴ :=
    spectral_decomp_matrix hX.isHermitian
  have hspecY : Y = UY.val * Matrix.diagonal (fun j => (evY j : ℂ)) * UY.valᴴ :=
    spectral_decomp_matrix hY.isHermitian
  have hdiag : Matrix.diagonal (fun i => (evX i : ℂ)) ⊗ₖ Matrix.diagonal (fun j => (evY j : ℂ)) =
      Matrix.diagonal (fun p : d₁ × d₂ => (lam p : ℂ)) := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [lam, Matrix.kronecker_apply, Matrix.diagonal_apply, Prod.mk.injEq, Complex.ofReal_mul]
    by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj]
  have hHXY : HXY.mat = UXY.val * Matrix.diagonal (fun p => (lam p : ℂ)) * UXY.valᴴ := by
    change X ⊗ₖ Y = _
    have hUval : UXY.val = UX.val ⊗ₖ UY.val := rfl
    have hUhval : UXY.valᴴ = UX.valᴴ ⊗ₖ UY.valᴴ := Matrix.conjTranspose_kronecker UX.val UY.val
    rw [hspecX, hspecY, hUhval, hUval, ← hdiag, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  have _ := hα
  unfold traceRpowMat
  rw [dif_pos hXY.isHermitian, dif_pos hX.isHermitian, dif_pos hY.isHermitian]
  change (HXY.cfc (fun x : ℝ => x ^ α)).trace =
    (HX.cfc (fun x : ℝ => x ^ α)).trace * (HY.cfc (fun x : ℝ => x ^ α)).trace
  rw [HermitianMat.trace_cfc_eq HX, HermitianMat.trace_cfc_eq HY]
  have htrXY : (HXY.cfc (fun x : ℝ => x ^ α)).trace = ∑ p : d₁ × d₂, (lam p) ^ α := by
    change ((HXY.cfc (fun x : ℝ => x ^ α)).mat).trace.re = _
    rw [HermitianMat.cfc_eq_of_eigenvector_basis HXY (fun x : ℝ => x ^ α) UXY lam hHXY,
      Matrix.trace_mul_cycle, unitary_conj_mul UXY, Matrix.one_mul, Matrix.trace_diagonal]
    simp
  rw [htrXY, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Real.mul_rpow (hX.eigenvalues_nonneg i) (hY.eigenvalues_nonneg j)

private theorem submatrix_equiv_mul {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    (e : d₁ ≃ d₂) (M N : Matrix d₂ d₂ ℂ) :
    M.submatrix e e * N.submatrix e e = (M * N).submatrix e e := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun k => M (e i) k * N k (e j))

private theorem traceRpowMat_submatrix_equiv {d₁ d₂ : Type*}
    [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (α : ℝ) (e : d₁ ≃ d₂) {X : Matrix d₂ d₂ ℂ} (hX : X.IsHermitian) :
    traceRpowMat α (X.submatrix e e) = traceRpowMat α X := by
  have hXe : (X.submatrix e e).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply]
    have h := congrFun₂ hX.eq (e i) (e j)
    simpa [Matrix.conjTranspose_apply] using h
  let HX : HermitianMat d₂ ℂ := mkHerm X hX
  let HXe : HermitianMat d₁ ℂ := mkHerm (X.submatrix e e) hXe
  let UX := HX.H.eigenvectorUnitary
  let evX := HX.H.eigenvalues
  let Ue : Matrix.unitaryGroup d₁ ℂ :=
    ⟨UX.val.submatrix e e, unitary_mk_of_conj_mul (by
      have hct : (UX.val.submatrix e e)ᴴ = UX.valᴴ.submatrix e e := by
        ext i j; simp [Matrix.conjTranspose_apply, Matrix.submatrix_apply]
      rw [hct, submatrix_equiv_mul, unitary_conj_mul UX]
      ext i j
      simp [Matrix.submatrix_apply, Matrix.one_apply, e.injective.eq_iff])⟩
  have hspecX : X = UX.val * Matrix.diagonal (fun j => (evX j : ℂ)) * UX.valᴴ :=
    spectral_decomp_matrix hX
  have hspecXe : HXe.mat = Ue.val * Matrix.diagonal (fun i => (evX (e i) : ℂ)) * Ue.valᴴ := by
    change X.submatrix e e = _
    have hdiag_sub : (Matrix.diagonal (fun j => (evX j : ℂ))).submatrix e e =
        Matrix.diagonal (fun i => (evX (e i) : ℂ)) := by
      ext i j
      simp [Matrix.submatrix_apply, Matrix.diagonal_apply, e.injective.eq_iff]
    have hct : Ue.valᴴ = UX.valᴴ.submatrix e e := by
      ext i j; simp [Ue, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
    calc X.submatrix e e
      _ = (UX.val * Matrix.diagonal (fun j => (evX j : ℂ)) * UX.valᴴ).submatrix e e := by rw [hspecX]
      _ = (UX.val * Matrix.diagonal (fun j => (evX j : ℂ))).submatrix e e * UX.valᴴ.submatrix e e := by
          rw [← submatrix_equiv_mul]
      _ = UX.val.submatrix e e * (Matrix.diagonal (fun j => (evX j : ℂ))).submatrix e e *
            UX.valᴴ.submatrix e e := by rw [← submatrix_equiv_mul]
      _ = Ue.val * Matrix.diagonal (fun i => (evX (e i) : ℂ)) * Ue.valᴴ := by
          rw [hdiag_sub, hct]
  unfold traceRpowMat
  rw [dif_pos hXe, dif_pos hX]
  change (HXe.cfc (fun x : ℝ => x ^ α)).trace = (HX.cfc (fun x : ℝ => x ^ α)).trace
  rw [HermitianMat.trace_cfc_eq HX]
  have htrXe : (HXe.cfc (fun x : ℝ => x ^ α)).trace = ∑ i : d₁, (evX (e i)) ^ α := by
    change ((HXe.cfc (fun x : ℝ => x ^ α)).mat).trace.re = _
    rw [HermitianMat.cfc_eq_of_eigenvector_basis HXe (fun x : ℝ => x ^ α) Ue (fun i => evX (e i)) hspecXe,
      Matrix.trace_mul_cycle, unitary_conj_mul Ue, Matrix.one_mul, Matrix.trace_diagonal]
    simp
  rw [htrXe]
  exact Equiv.sum_comp e (fun j => (evX j) ^ α)

private theorem one_kron_kronecker_submatrix {A₁ E₁ A₂ E₂ : Type*}
    [DecidableEq A₁] [DecidableEq A₂]
    (K₁ : Matrix E₁ E₁ ℂ) (K₂ : Matrix E₂ E₂ ℂ) :
    (1 : Matrix (A₁ × A₂) (A₁ × A₂) ℂ) ⊗ₖ (K₁ ⊗ₖ K₂) =
      (((1 : Matrix A₁ A₁ ℂ) ⊗ₖ K₁) ⊗ₖ ((1 : Matrix A₂ A₂ ℂ) ⊗ₖ K₂)).submatrix
        (bipartiteProdEquiv A₁ E₁ A₂ E₂) (bipartiteProdEquiv A₁ E₁ A₂ E₂) := by
  ext ⟨⟨a₁, a₂⟩, ⟨e₁, e₂⟩⟩ ⟨⟨a₁', a₂'⟩, ⟨e₁', e₂'⟩⟩
  simp only [bipartiteProdEquiv, Equiv.coe_fn_mk, Matrix.submatrix_apply, Matrix.kronecker_apply,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : a₁ = a₁' <;> by_cases h2 : a₂ = a₂' <;> simp [h1, h2] <;> ring

private theorem sandwichedOpMat_bipartiteTensor {A₁ E₁ A₂ E₂ : Type*}
    [Fintype A₁] [DecidableEq A₁] [Fintype E₁] [DecidableEq E₁]
    [Fintype A₂] [DecidableEq A₂] [Fintype E₂] [DecidableEq E₂]
    (α : ℝ) (ρ₁ : MState (A₁ × E₁)) (ρ₂ : MState (A₂ × E₂))
    {σ₁ : Matrix E₁ E₁ ℂ} {σ₂ : Matrix E₂ E₂ ℂ}
    (hσ₁ : σ₁.PosSemidef) (hσ₂ : σ₂.PosSemidef) :
    sandwichedOpMat α (σ₁ ⊗ₖ σ₂) (bipartiteTensor ρ₁ ρ₂).m =
      (sandwichedOpMat α σ₁ ρ₁.m ⊗ₖ sandwichedOpMat α σ₂ ρ₂.m).submatrix
        (bipartiteProdEquiv A₁ E₁ A₂ E₂) (bipartiteProdEquiv A₁ E₁ A₂ E₂) := by
  unfold sandwichedOpMat
  rw [genPowMat_kronecker ((1 - α) / (2 * α)) hσ₁ hσ₂,
    one_kron_kronecker_submatrix (genPowMat ((1 - α) / (2 * α)) σ₁) (genPowMat ((1 - α) / (2 * α)) σ₂)]
  have hρ : (bipartiteTensor ρ₁ ρ₂).m =
      (ρ₁.m ⊗ₖ ρ₂.m).submatrix (bipartiteProdEquiv A₁ E₁ A₂ E₂) (bipartiteProdEquiv A₁ E₁ A₂ E₂) := rfl
  rw [hρ, submatrix_equiv_mul, submatrix_equiv_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

private theorem supportedOnMat_kronecker {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂]
    {A₁ B₁ : Matrix d₁ d₁ ℂ} {A₂ B₂ : Matrix d₂ d₂ ℂ}
    (h₁ : SupportedOnMat A₁ B₁) (h₂ : SupportedOnMat A₂ B₂) :
    SupportedOnMat (A₁ ⊗ₖ A₂) (B₁ ⊗ₖ B₂) := by
  intro y hy
  rcases hy with ⟨x, rfl⟩
  rw [Matrix.mulVecLin_apply]
  have hx : x = ∑ p : d₁ × d₂, x p • Pi.single p (1 : ℂ) := by
    ext q
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hx, Matrix.mulVec_sum]
  refine Submodule.sum_mem _ fun p _ => ?_
  rw [Matrix.mulVec_smul]
  refine Submodule.smul_mem _ _ ?_
  obtain ⟨w₁, hw₁⟩ := h₁ ⟨Pi.single p.1 1, rfl⟩
  obtain ⟨w₂, hw₂⟩ := h₂ ⟨Pi.single p.2 1, rfl⟩
  simp only [Matrix.mulVecLin_apply] at hw₁ hw₂
  refine ⟨fun q => w₁ q.1 * w₂ q.2, ?_⟩
  rw [Matrix.mulVecLin_apply]
  ext ⟨i₁, i₂⟩
  have hL : ((B₁ ⊗ₖ B₂).mulVec (fun q => w₁ q.1 * w₂ q.2)) (i₁, i₂) =
      B₁.mulVec w₁ i₁ * B₂.mulVec w₂ i₂ := by
    simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ _ => by ring
  have hR : ((A₁ ⊗ₖ A₂).mulVec (Pi.single p 1)) (i₁, i₂) =
      A₁.mulVec (Pi.single p.1 1) i₁ * A₂.mulVec (Pi.single p.2 1) i₂ := by
    simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply, Pi.single_apply]
    rw [Finset.sum_eq_single p (fun q _ hq => by simp [hq]) (by simp),
      Finset.sum_eq_single p.1 (fun j _ hj => by simp [hj]) (by simp),
      Finset.sum_eq_single p.2 (fun j _ hj => by simp [hj]) (by simp)]
    simp
  rw [hL, hR, hw₁, hw₂]

private theorem supportedOnMat_submatrix_equiv {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    (e : d₁ ≃ d₂) {A B : Matrix d₂ d₂ ℂ} (h : SupportedOnMat A B) :
    SupportedOnMat (A.submatrix e e) (B.submatrix e e) := by
  intro y hy
  rcases hy with ⟨x, rfl⟩
  rw [Matrix.mulVecLin_apply]
  have hx_eq : (A.submatrix e e).mulVec x = (A.mulVec (x ∘ e.symm)) ∘ e := by
    ext i
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    calc ∑ j : d₁, A (e i) (e j) * x j
      _ = ∑ j : d₁, A (e i) (e j) * x (e.symm (e j)) := by simp
      _ = ∑ k : d₂, A (e i) k * x (e.symm k) :=
          Equiv.sum_comp e (fun k => A (e i) k * x (e.symm k))
  obtain ⟨w, hw⟩ := h ⟨x ∘ e.symm, rfl⟩
  simp only [Matrix.mulVecLin_apply] at hw
  refine ⟨w ∘ e, ?_⟩
  rw [Matrix.mulVecLin_apply, hx_eq, ← hw]
  ext i
  simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun k => B (e i) k * w k)

private theorem supportedOnMat_bipartiteTensor {A₁ E₁ A₂ E₂ : Type*}
    [Fintype A₁] [DecidableEq A₁] [Fintype E₁] [DecidableEq E₁]
    [Fintype A₂] [DecidableEq A₂] [Fintype E₂] [DecidableEq E₂]
    {ρ₁ : MState (A₁ × E₁)} {ρ₂ : MState (A₂ × E₂)}
    {σ₁ : Matrix E₁ E₁ ℂ} {σ₂ : Matrix E₂ E₂ ℂ}
    (h₁ : SupportedOnMat ρ₁.m ((1 : Matrix A₁ A₁ ℂ) ⊗ₖ σ₁))
    (h₂ : SupportedOnMat ρ₂.m ((1 : Matrix A₂ A₂ ℂ) ⊗ₖ σ₂)) :
    SupportedOnMat (bipartiteTensor ρ₁ ρ₂).m
      ((1 : Matrix (A₁ × A₂) (A₁ × A₂) ℂ) ⊗ₖ (σ₁ ⊗ₖ σ₂)) := by
  rw [one_kron_kronecker_submatrix σ₁ σ₂]
  exact supportedOnMat_submatrix_equiv (bipartiteProdEquiv A₁ E₁ A₂ E₂)
    (supportedOnMat_kronecker h₁ h₂)

private theorem traceRpowMat_sandwichedOpMat_pos {A E : Type*}
    [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]
    {α : ℝ} (hα : 0 < α) (ρ : MState (A × E)) {σ : Matrix E E ℂ}
    (hσ : σ.PosSemidef) (hsupp : SupportedOnMat ρ.m ((1 : Matrix A A ℂ) ⊗ₖ σ)) :
    0 < traceRpowMat α (sandwichedOpMat α σ ρ.m) := by
  let Y := sandwichedOpMat α σ ρ.m
  have hY_psd : Y.PosSemidef := sandwichedOpMat_posSemidef α σ ρ.psd
  have hrec := recover_from_sandwichedOpMat (α := α) ρ.Hermitian hσ hsupp
  have hY_ne0 : Y ≠ 0 := by
    intro h0
    rw [show sandwichedOpMat α σ ρ.m = 0 from h0, Matrix.mul_zero, Matrix.zero_mul] at hrec
    have htr := ρ.trace_m
    rw [← hrec, Matrix.trace_zero] at htr
    norm_num at htr
  have hsn_pos : 0 < schattenNorm α Y :=
    lt_of_le_of_ne (schattenNorm_nonneg Y)
      (Ne.symm ((schattenNorm_eq_zero_iff hα Y).not.mpr hY_ne0))
  have hY_rpow_eq : traceRpowMat α Y = schattenNorm α Y ^ α := by
    unfold traceRpowMat
    rw [dif_pos hY_psd.isHermitian]
    have hsn := schattenNorm_posSemidef_eq hY_psd (p := α)
    have htr_nn : 0 ≤ ((mkHerm Y hY_psd.isHermitian).cfc (fun x => x ^ α)).trace := by
      rw [HermitianMat.trace_cfc_eq]
      exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hY_psd.eigenvalues_nonneg i) α
    rw [hsn, ← Real.rpow_mul htr_nn, one_div_mul_cancel hα.ne', Real.rpow_one]
  rw [hY_rpow_eq]
  exact Real.rpow_pos_of_pos hsn_pos α

theorem sandwichedRenyiCond_bipartiteTensor {A₁ E₁ A₂ E₂ : Type*}
    [Fintype A₁] [DecidableEq A₁] [Fintype E₁] [DecidableEq E₁]
    [Fintype A₂] [DecidableEq A₂] [Fintype E₂] [DecidableEq E₂]
    {α : ℝ} (hα : 0 < α) (ρ₁ : MState (A₁ × E₁)) (ρ₂ : MState (A₂ × E₂))
    (σ₁ : MState E₁) (σ₂ : MState E₂)
    (h₁ : SupportedOnMat ρ₁.m ((1 : Matrix A₁ A₁ ℂ) ⊗ₖ σ₁.m))
    (h₂ : SupportedOnMat ρ₂.m ((1 : Matrix A₂ A₂ ℂ) ⊗ₖ σ₂.m)) :
    sandwichedRenyiCond α (bipartiteTensor ρ₁ ρ₂).m (mstateKronecker σ₁ σ₂).m =
      sandwichedRenyiCond α ρ₁.m σ₁.m + sandwichedRenyiCond α ρ₂.m σ₂.m := by
  unfold sandwichedRenyiCond
  change (1 / (1 - α)) * Real.logb 2 (traceRpowMat α (sandwichedOpMat α (σ₁.m ⊗ₖ σ₂.m) (bipartiteTensor ρ₁ ρ₂).m)) = _
  rw [sandwichedOpMat_bipartiteTensor α ρ₁ ρ₂ σ₁.psd σ₂.psd]
  have hY₁ : (sandwichedOpMat α σ₁.m ρ₁.m).PosSemidef := sandwichedOpMat_posSemidef α σ₁.m ρ₁.psd
  have hY₂ : (sandwichedOpMat α σ₂.m ρ₂.m).PosSemidef := sandwichedOpMat_posSemidef α σ₂.m ρ₂.psd
  rw [traceRpowMat_submatrix_equiv α (bipartiteProdEquiv A₁ E₁ A₂ E₂) (hY₁.PosSemidef_kronecker hY₂).isHermitian,
    traceRpowMat_kronecker hα hY₁ hY₂]
  have hpos₁ := traceRpowMat_sandwichedOpMat_pos hα ρ₁ σ₁.psd h₁
  have hpos₂ := traceRpowMat_sandwichedOpMat_pos hα ρ₂ σ₂.psd h₂
  rw [Real.logb_mul hpos₁.ne' hpos₂.ne', mul_add]

private theorem ereal_coe_le_of_forall_sub_pos {r : ℝ} {x : EReal}
    (h : ∀ ε : ℝ, 0 < ε → ((r - ε : ℝ) : EReal) ≤ x) :
    (r : EReal) ≤ x := by
  cases x with
  | bot =>
      exact absurd (h 1 zero_lt_one) (not_le.mpr (EReal.bot_lt_coe (r - 1)))
  | top => exact le_top
  | coe y =>
      rw [EReal.coe_le_coe_iff]
      apply le_of_forall_pos_le_add
      intro ε hε
      have h1 := EReal.coe_le_coe_iff.mp (h ε hε)
      linarith

theorem condRenyiOptExt_bipartiteTensor_ge {A₁ E₁ A₂ E₂ : Type*}
    [Fintype A₁] [DecidableEq A₁] [Fintype E₁] [DecidableEq E₁]
    [Fintype A₂] [DecidableEq A₂] [Fintype E₂] [DecidableEq E₂]
    {α : ℝ} (hα1 : 1 < α)
    (ρ₁ : MState (A₁ × E₁)) (ρ₂ : MState (A₂ × E₂))
    {r₁ r₂ : ℝ}
    (h₁ : (r₁ : EReal) ≤ condRenyiOptExt α ρ₁.m)
    (h₂ : (r₂ : EReal) ≤ condRenyiOptExt α ρ₂.m) :
    ((r₁ + r₂ : ℝ) : EReal) ≤ condRenyiOptExt α (bipartiteTensor ρ₁ ρ₂).m := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  apply ereal_coe_le_of_forall_sub_pos
  intro ε hε
  have hlt₁ : ((r₁ - ε / 2 : ℝ) : EReal) < condRenyiOptExt α ρ₁.m :=
    lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) h₁
  have hlt₂ : ((r₂ - ε / 2 : ℝ) : EReal) < condRenyiOptExt α ρ₂.m :=
    lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) h₂
  obtain ⟨σ₁, hσ₁⟩ := lt_iSup_iff.mp hlt₁
  obtain ⟨σ₂, hσ₂⟩ := lt_iSup_iff.mp hlt₂
  have hsupp₁ : SupportedOnMat ρ₁.m ((1 : Matrix A₁ A₁ ℂ) ⊗ₖ σ₁.m) := by
    have hnb : condRenyiExt α ρ₁.m σ₁.m ≠ ⊥ := ne_of_gt (lt_of_le_of_lt bot_le hσ₁)
    unfold condRenyiExt at hnb
    split_ifs at hnb with hc
    · rcases hc with ⟨hlt, _⟩ | hs
      · linarith
      · exact hs
    · exact absurd rfl hnb
  have hsupp₂ : SupportedOnMat ρ₂.m ((1 : Matrix A₂ A₂ ℂ) ⊗ₖ σ₂.m) := by
    have hnb : condRenyiExt α ρ₂.m σ₂.m ≠ ⊥ := ne_of_gt (lt_of_le_of_lt bot_le hσ₂)
    unfold condRenyiExt at hnb
    split_ifs at hnb with hc
    · rcases hc with ⟨hlt, _⟩ | hs
      · linarith
      · exact hs
    · exact absurd rfl hnb
  have hval₁ : r₁ - ε / 2 < sandwichedRenyiCond α ρ₁.m σ₁.m := by
    unfold condRenyiExt at hσ₁
    rw [if_pos (Or.inr hsupp₁), EReal.coe_lt_coe_iff] at hσ₁
    exact hσ₁
  have hval₂ : r₂ - ε / 2 < sandwichedRenyiCond α ρ₂.m σ₂.m := by
    unfold condRenyiExt at hσ₂
    rw [if_pos (Or.inr hsupp₂), EReal.coe_lt_coe_iff] at hσ₂
    exact hσ₂
  have hsupp₁₂ := supportedOnMat_bipartiteTensor hsupp₁ hsupp₂
  have hadd := sandwichedRenyiCond_bipartiteTensor hα0 ρ₁ ρ₂ σ₁ σ₂ hsupp₁ hsupp₂
  refine le_trans ?_ (le_iSup (fun ω : MState (E₁ × E₂) => condRenyiExt α (bipartiteTensor ρ₁ ρ₂).m ω.m)
    (mstateKronecker σ₁ σ₂))
  change ((r₁ + r₂ - ε : ℝ) : EReal) ≤ condRenyiExt α (bipartiteTensor ρ₁ ρ₂).m (σ₁.m ⊗ₖ σ₂.m)
  unfold condRenyiExt
  rw [if_pos (Or.inr hsupp₁₂), EReal.coe_le_coe_iff]
  change r₁ + r₂ - ε ≤ sandwichedRenyiCond α (bipartiteTensor ρ₁ ρ₂).m (mstateKronecker σ₁ σ₂).m
  rw [hadd]
  linarith

private theorem condRenyiOptExt_zero_pow {A E : Type} [Fintype A] [DecidableEq A]
    [Fintype E] [DecidableEq E] {α : ℝ} (ρ : MState (A × E)) :
    (0 : EReal) ≤ condRenyiOptExt α (bipartiteTensorPow ρ 0).m := by
  let σ₀ : MState PUnit := MState.uniform
  have hσ₀_eq : σ₀.m = (1 : Matrix PUnit PUnit ℂ) := by
    ext ⟨⟩ ⟨⟩
    simp [σ₀, MState.m, MState.uniform, MState.ofClassical, HermitianMat.diagonal_mat,
      ProbDistribution.uniform_def]
  have hρ₀_eq : (bipartiteTensorPow ρ 0).m = (1 : Matrix (PUnit × PUnit) (PUnit × PUnit) ℂ) := by
    ext ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
    simp [bipartiteTensorPow, MState.m, MState.uniform, MState.ofClassical, HermitianMat.diagonal_mat,
      ProbDistribution.uniform_def]
  have hsupp : SupportedOnMat (bipartiteTensorPow ρ 0).m ((1 : Matrix PUnit PUnit ℂ) ⊗ₖ σ₀.m) := by
    intro v _
    refine ⟨v, ?_⟩
    rw [Matrix.mulVecLin_apply, hσ₀_eq]
    have h11 : (1 : Matrix PUnit PUnit ℂ) ⊗ₖ (1 : Matrix PUnit PUnit ℂ) =
        (1 : Matrix (PUnit × PUnit) (PUnit × PUnit) ℂ) := Matrix.one_kronecker_one
    rw [h11, Matrix.one_mulVec]
  have hgp : genPowMat ((1 - α) / (2 * α)) σ₀.m = (1 : Matrix PUnit PUnit ℂ) := by
    unfold genPowMat
    rw [dif_pos σ₀.Hermitian]
    unfold genPowHerm
    have hdiag1 : mkHerm σ₀.m σ₀.Hermitian = HermitianMat.diagonal ℂ (fun _ : PUnit => (1 : ℝ)) := by
      apply HermitianMat.ext
      change σ₀.m = (HermitianMat.diagonal ℂ (fun _ : PUnit => (1 : ℝ))).mat
      rw [hσ₀_eq]
      ext ⟨⟩ ⟨⟩
      simp [HermitianMat.diagonal_mat]
    rw [hdiag1, HermitianMat.cfc_diagonal]
    ext ⟨⟩ ⟨⟩
    simp [HermitianMat.diagonal_mat]
  have hsand : sandwichedOpMat α σ₀.m (bipartiteTensorPow ρ 0).m =
      (1 : Matrix (PUnit × PUnit) (PUnit × PUnit) ℂ) := by
    unfold sandwichedOpMat
    rw [hgp, hρ₀_eq]
    have h11 : (1 : Matrix PUnit PUnit ℂ) ⊗ₖ (1 : Matrix PUnit PUnit ℂ) =
        (1 : Matrix (PUnit × PUnit) (PUnit × PUnit) ℂ) := Matrix.one_kronecker_one
    rw [h11, Matrix.one_mul, Matrix.mul_one]
  have htr : traceRpowMat α (sandwichedOpMat α σ₀.m (bipartiteTensorPow ρ 0).m) = 1 := by
    rw [hsand]
    have hH1 : (1 : Matrix (PUnit × PUnit) (PUnit × PUnit) ℂ).IsHermitian := Matrix.isHermitian_one
    unfold traceRpowMat
    rw [dif_pos hH1]
    have hdiag1 : mkHerm (1 : Matrix (PUnit × PUnit) (PUnit × PUnit) ℂ) hH1 =
        HermitianMat.diagonal ℂ (fun _ : PUnit × PUnit => (1 : ℝ)) := by
      apply HermitianMat.ext
      ext ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
      simp [mkHerm, HermitianMat.diagonal_mat]
    rw [hdiag1, HermitianMat.cfc_diagonal, HermitianMat.trace_diagonal]
    simp
  have hval : sandwichedRenyiCond α (bipartiteTensorPow ρ 0).m σ₀.m = 0 := by
    unfold sandwichedRenyiCond
    rw [htr, Real.logb_one, mul_zero]
  refine le_trans ?_ (le_iSup (fun ω : MState PUnit => condRenyiExt α (bipartiteTensorPow ρ 0).m ω.m) σ₀)
  unfold condRenyiExt
  rw [if_pos (Or.inr hsupp), hval]
  exact le_rfl

theorem condRenyiOptExt_bipartiteTensorPow_ge {A E : Type} [Fintype A] [DecidableEq A]
    [Fintype E] [DecidableEq E] {α : ℝ} (hα1 : 1 < α)
    (ρ : MState (A × E)) {r : ℝ} (h : (r : EReal) ≤ condRenyiOptExt α ρ.m) :
    ∀ n : ℕ, (((n : ℝ) * r : ℝ) : EReal) ≤ condRenyiOptExt α (bipartiteTensorPow ρ n).m
  | 0 => by
      simpa using condRenyiOptExt_zero_pow ρ
  | n + 1 => by
      have ih := condRenyiOptExt_bipartiteTensorPow_ge hα1 ρ h n
      have hstep := condRenyiOptExt_bipartiteTensor_ge hα1 ρ (bipartiteTensorPow ρ n) h ih
      have heq : r + (n : ℝ) * r = ((n + 1 : ℕ) : ℝ) * r := by push_cast; ring
      rwa [heq] at hstep

theorem traceRpowMat_mono_of_posSemidef_sub {d : Type*} [Fintype d] [DecidableEq d]
    {α : ℝ} (hα1 : 1 < α) {X Y : Matrix d d ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) (hXY : (Y - X).PosSemidef) :
    traceRpowMat α X ≤ traceRpowMat α Y := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hαm1 : 0 < α - 1 := sub_pos.mpr hα1
  let HX : HermitianMat d ℂ := mkHerm X hX.isHermitian
  let HY : HermitianMat d ℂ := mkHerm Y hY.isHermitian
  let Z : HermitianMat d ℂ := HX.cfc (fun x : ℝ => x ^ (α - 1))
  have hZ_nn : 0 ≤ Z :=
    HermitianMat.cfc_nonneg_of_nonneg HX _ fun i => Real.rpow_nonneg (hX.eigenvalues_nonneg i) _
  have hZ_psd : Z.mat.PosSemidef := HermitianMat.zero_le_iff.mp hZ_nn
  have hTX_eq : traceRpowMat α X = ∑ i : d, HX.H.eigenvalues i ^ α := by
    unfold traceRpowMat
    rw [dif_pos hX.isHermitian]
    exact HermitianMat.trace_cfc_eq HX (fun x : ℝ => x ^ α)
  have hTY_eq : traceRpowMat α Y = ∑ i : d, HY.H.eigenvalues i ^ α := by
    unfold traceRpowMat
    rw [dif_pos hY.isHermitian]
    exact HermitianMat.trace_cfc_eq HY (fun x : ℝ => x ^ α)
  have hTX_nn : 0 ≤ traceRpowMat α X := by
    rw [hTX_eq]
    exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hX.eigenvalues_nonneg i) α
  have hTY_nn : 0 ≤ traceRpowMat α Y := by
    rw [hTY_eq]
    exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hY.eigenvalues_nonneg i) α
  by_cases hTX0 : traceRpowMat α X = 0
  · linarith
  have hTX_pos : 0 < traceRpowMat α X := lt_of_le_of_ne hTX_nn (Ne.symm hTX0)
  have hinner_X : ⟪Z, HX⟫ = traceRpowMat α X := by
    rw [HermitianMat.inner_eq_re_trace]
    have hcomm : (Z.mat * HX.mat).trace.re = (HX.mat * Z.mat).trace.re := by
      rw [Matrix.trace_mul_comm]
    rw [hcomm, HermitianMat.trace_mul_cfc HX (fun x : ℝ => x ^ (α - 1)), hTX_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hev : 0 ≤ HX.H.eigenvalues i := hX.eigenvalues_nonneg i
    by_cases hz : HX.H.eigenvalues i = 0
    · rw [hz, zero_mul, Real.zero_rpow hα0.ne']
    · have hpos : 0 < HX.H.eigenvalues i := lt_of_le_of_ne hev (Ne.symm hz)
      conv_lhs => arg 1; rw [← Real.rpow_one (HX.H.eigenvalues i)]
      rw [← Real.rpow_add hpos]
      congr 1; ring
  have hle_mat : HX ≤ HY := by
    rw [HermitianMat.le_iff]
    exact hXY
  have hle_inner : traceRpowMat α X ≤ ⟪Z, HY⟫ := by
    rw [← hinner_X]
    exact HermitianMat.inner_mono hZ_nn hle_mat
  have hZ_herm : Z.matᴴ = Z.mat := Z.H.eq
  have hinner_Y_le : ⟪Z, HY⟫ ≤ ‖(Z.matᴴ * Y).trace‖ := by
    rw [HermitianMat.inner_eq_re_trace]
    change (Z.mat * Y).trace.re ≤ ‖(Z.matᴴ * Y).trace‖
    rw [hZ_herm]
    exact Complex.re_le_norm _
  let q : ℝ := α / (α - 1)
  have hq1 : 1 < q := by
    dsimp only [q]
    rw [one_lt_div hαm1]
    linarith
  have hpq : 1 / α + 1 / q = 1 := by
    dsimp only [q]
    field_simp [hα0.ne', hαm1.ne']
    ring
  have hholder := norm_trace_conjTranspose_mul_le_holder (X := Y) (Y := Z.mat) hα1 hq1 hpq
  have hsnY : schattenNorm α Y = traceRpowMat α Y ^ (1 / α) := by
    rw [schattenNorm_posSemidef_eq hY (p := α)]
    unfold traceRpowMat
    rw [dif_pos hY.isHermitian]
  have hsnZ : schattenNorm q Z.mat = traceRpowMat α X ^ ((α - 1) / α) := by
    rw [schattenNorm_posSemidef_eq hZ_psd (p := q)]
    have hcomp : (mkHerm Z.mat hZ_psd.isHermitian).cfc (fun x : ℝ => x ^ q) =
        HX.cfc (fun x : ℝ => x ^ α) := by
      have hmk : mkHerm Z.mat hZ_psd.isHermitian = Z := rfl
      rw [hmk, HermitianMat.cfc_comp]
      refine HermitianMat.cfc_congr_of_nonneg HX _ _ (HermitianMat.zero_le_iff.mpr hX) fun x hx => ?_
      change (x ^ (α - 1)) ^ q = x ^ α
      rw [← Real.rpow_mul hx]
      congr 1
      dsimp only [q]
      field_simp [hαm1.ne']
    have hinvq : 1 / q = (α - 1) / α := by
      dsimp only [q]; field_simp [hα0.ne', hαm1.ne']
    rw [hcomp, hinvq]
    unfold traceRpowMat
    rw [dif_pos hX.isHermitian]
  have hcomb : traceRpowMat α X ≤ traceRpowMat α Y ^ (1 / α) * traceRpowMat α X ^ ((α - 1) / α) := by
    calc traceRpowMat α X
      _ ≤ ⟪Z, HY⟫ := hle_inner
      _ ≤ ‖(Z.matᴴ * Y).trace‖ := hinner_Y_le
      _ ≤ schattenNorm α Y * schattenNorm q Z.mat := hholder
      _ = traceRpowMat α Y ^ (1 / α) * traceRpowMat α X ^ ((α - 1) / α) := by rw [hsnY, hsnZ]
  have hsplit : traceRpowMat α X = traceRpowMat α X ^ (1 / α) * traceRpowMat α X ^ ((α - 1) / α) := by
    rw [← Real.rpow_add hTX_pos]
    have h1 : 1 / α + (α - 1) / α = 1 := by field_simp [hα0.ne']; ring
    rw [h1, Real.rpow_one]
  have hfac_pos : 0 < traceRpowMat α X ^ ((α - 1) / α) := Real.rpow_pos_of_pos hTX_pos _
  have hroot_le : traceRpowMat α X ^ (1 / α) ≤ traceRpowMat α Y ^ (1 / α) :=
    le_of_mul_le_mul_right (hsplit.symm.le.trans hcomb) hfac_pos
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hTX_nn _) hroot_le hα0.le
  rw [← Real.rpow_mul hTX_nn, ← Real.rpow_mul hTY_nn, one_div_mul_cancel hα0.ne',
    Real.rpow_one, Real.rpow_one] at hpow
  exact hpow

private theorem psd_mulVec_eq_zero_of_quad_zero {d : Type*} [Fintype d] [DecidableEq d]
    {M : Matrix d d ℂ} (hM : M.PosSemidef) {v : d → ℂ} (hv : star v ⬝ᵥ M.mulVec v = 0) :
    M.mulVec v = 0 := by
  let H : HermitianMat d ℂ := mkHerm M hM.isHermitian
  let S : Matrix d d ℂ := (H.cfc Real.sqrt).mat
  have hS_herm : S.IsHermitian := (H.cfc Real.sqrt).H
  have hS_sq : Sᴴ * S = M := by
    rw [hS_herm.eq]
    have hmul : S * S = (H.cfc (fun x => Real.sqrt x * Real.sqrt x)).mat := by
      exact (HermitianMat.mat_cfc_mul_apply H Real.sqrt Real.sqrt).symm
    rw [hmul]
    have hcongr : H.cfc (fun x => Real.sqrt x * Real.sqrt x) = H.cfc id :=
      HermitianMat.cfc_congr_of_nonneg H _ _ (HermitianMat.zero_le_iff.mpr hM) fun x hx =>
        Real.mul_self_sqrt hx
    rw [hcongr, HermitianMat.cfc_id]; rfl
  have hnorm0 : ∑ i : d, ‖S.mulVec v i‖ ^ 2 = 0 := by
    have hquad : star v ⬝ᵥ M.mulVec v = ∑ i : d, star (S.mulVec v i) * S.mulVec v i := by
      rw [← hS_sq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
        star_star]
      rfl
    rw [hquad] at hv
    have hre := congrArg Complex.re hv
    rw [Complex.re_sum, Complex.zero_re] at hre
    rw [← hre]
    exact Finset.sum_congr rfl fun i _ => (re_star_mul_self (S.mulVec v i)).symm
  have hSv0 : S.mulVec v = 0 := by
    ext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg ‖S.mulVec v k‖).mp
      hnorm0 i (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
  rw [← hS_sq, ← Matrix.mulVec_mulVec, hSv0, Matrix.mulVec_zero]

private theorem supportedOnMat_of_smul_le {A E : Type*} [Fintype A] [DecidableEq A]
    [Fintype E] [DecidableEq E] {q : ℝ} (hq : 0 < q)
    {ρ_cond ρ_tot : Matrix (A × E) (A × E) ℂ} {σ : Matrix E E ℂ}
    (hcond : ρ_cond.PosSemidef) (htot : ρ_tot.PosSemidef) (hσ : σ.PosSemidef)
    (hle : (ρ_tot - (q : ℂ) • ρ_cond).PosSemidef)
    (hsupp : SupportedOnMat ρ_tot ((1 : Matrix A A ℂ) ⊗ₖ σ)) :
    SupportedOnMat ρ_cond ((1 : Matrix A A ℂ) ⊗ₖ σ) := by
  let P : Matrix (A × E) (A × E) ℂ := (1 : Matrix A A ℂ) ⊗ₖ genPowMat 0 σ
  have hP_herm : P.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      (genPowMat_isHermitian 0 σ).eq]
  have hP_idem : P * P = P := by
    change ((1 : Matrix A A ℂ) ⊗ₖ genPowMat 0 σ) * ((1 : Matrix A A ℂ) ⊗ₖ genPowMat 0 σ) = _
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    have h00 : genPowMat 0 σ * genPowMat 0 σ = genPowMat 0 σ := by
      have := genPowMat_mul_inv_eq_proj (s := 0) hσ
      simpa using this
    rw [h00]
  have hP_tot := supportedOnMat_proj_mul htot.isHermitian hσ hsupp
  have hQ_cond : (1 - P) * ρ_cond = 0 := by
    have hcond_Q : ρ_cond * (1 - P) = 0 := by
      apply Matrix.ext_of_mulVec_single
      intro j
      let w : A × E → ℂ := (1 - P).mulVec (Pi.single j 1)
      have hPw : P.mulVec w = 0 := by
        dsimp only [w]
        rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, hP_idem, sub_self, Matrix.zero_mulVec]
      have htot_w : ρ_tot.mulVec w = 0 := by
        rw [← hP_tot.2, ← Matrix.mulVec_mulVec, hPw, Matrix.mulVec_zero]
      have hquad_tot : star w ⬝ᵥ ρ_tot.mulVec w = 0 := by rw [htot_w, dotProduct_zero]
      have hquad_diff : 0 ≤ star w ⬝ᵥ (ρ_tot - (q : ℂ) • ρ_cond).mulVec w :=
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp hle).2 w
      have hquad_cond_nn : 0 ≤ star w ⬝ᵥ ρ_cond.mulVec w :=
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp hcond).2 w
      have hdiff_eq : star w ⬝ᵥ (ρ_tot - (q : ℂ) • ρ_cond).mulVec w =
          -((q : ℂ) * (star w ⬝ᵥ ρ_cond.mulVec w)) := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, hquad_tot,
          zero_sub, smul_eq_mul]
      rw [hdiff_eq] at hquad_diff
      have hre_le : -(q * (star w ⬝ᵥ ρ_cond.mulVec w).re) ≥ 0 := by
        have hre_ge : 0 ≤ (-((q : ℂ) * (star w ⬝ᵥ ρ_cond.mulVec w))).re :=
          (Complex.le_def.mp hquad_diff).1
        simpa using hre_ge
      have hcond_re_nn : 0 ≤ (star w ⬝ᵥ ρ_cond.mulVec w).re := (Complex.le_def.mp hquad_cond_nn).1
      have hcond_im : (star w ⬝ᵥ ρ_cond.mulVec w).im = 0 := (Complex.le_def.mp hquad_cond_nn).2.symm
      have hcond_re0 : (star w ⬝ᵥ ρ_cond.mulVec w).re = 0 := by nlinarith
      have hquad_cond0 : star w ⬝ᵥ ρ_cond.mulVec w = 0 := Complex.ext hcond_re0 hcond_im
      change (ρ_cond * (1 - P)).mulVec (Pi.single j 1) = (0 : Matrix _ _ ℂ).mulVec (Pi.single j 1)
      rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec]
      exact psd_mulVec_eq_zero_of_quad_zero hcond hquad_cond0
    have hconj := congrArg Matrix.conjTranspose hcond_Q
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      hP_herm.eq, hcond.isHermitian.eq, Matrix.conjTranspose_zero] at hconj
    exact hconj
  have hP_cond : P * ρ_cond = ρ_cond := by
    have h1 : ρ_cond - P * ρ_cond = 0 := by
      have hsub : (1 - P) * ρ_cond = ρ_cond - P * ρ_cond := by
        rw [Matrix.sub_mul, Matrix.one_mul]
      rw [← hsub]
      exact hQ_cond
    exact (sub_eq_zero.mp h1).symm
  have hσ_factor : σ * genPowMat (-1) σ = genPowMat 0 σ := by
    have h1 : genPowMat 1 σ = σ := by
      unfold genPowMat
      rw [dif_pos hσ.isHermitian]
      unfold genPowHerm
      have hcongr : (mkHerm σ hσ.isHermitian).cfc (fun x : ℝ => if x = 0 then 0 else x ^ (1 : ℝ)) =
          (mkHerm σ hσ.isHermitian).cfc id :=
        HermitianMat.cfc_congr_of_nonneg (mkHerm σ hσ.isHermitian) _ _
          (HermitianMat.zero_le_iff.mpr hσ) fun x _ => by
            by_cases hx : x = 0 <;> simp [hx]
      rw [hcongr, HermitianMat.cfc_id]; rfl
    conv_lhs => arg 1; rw [← h1]
    exact genPowMat_mul_inv_eq_proj hσ 1
  intro y hy
  rcases hy with ⟨x, rfl⟩
  rw [Matrix.mulVecLin_apply, ← hP_cond]
  refine ⟨(((1 : Matrix A A ℂ) ⊗ₖ genPowMat (-1) σ) * ρ_cond).mulVec x, ?_⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, hσ_factor]

theorem condRenyiOptExt_substate_ge {A E : Type*} [Fintype A] [DecidableEq A]
    [Fintype E] [DecidableEq E] {α q : ℝ} (hα1 : 1 < α) (hq : 0 < q)
    (ρ_cond ρ_tot : MState (A × E))
    (hle : (ρ_tot.m - (q : ℂ) • ρ_cond.m).PosSemidef)
    {r : ℝ} (h : (r : EReal) ≤ condRenyiOptExt α ρ_tot.m) :
    ((r - α / (α - 1) * Real.logb 2 (1 / q) : ℝ) : EReal) ≤ condRenyiOptExt α ρ_cond.m := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hαm1 : 0 < α - 1 := sub_pos.mpr hα1
  apply ereal_coe_le_of_forall_sub_pos
  intro ε hε
  have hlt : ((r - ε : ℝ) : EReal) < condRenyiOptExt α ρ_tot.m :=
    lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) h
  obtain ⟨σ, hσ⟩ := lt_iSup_iff.mp hlt
  have hsupp_tot : SupportedOnMat ρ_tot.m ((1 : Matrix A A ℂ) ⊗ₖ σ.m) := by
    have hnb : condRenyiExt α ρ_tot.m σ.m ≠ ⊥ := ne_of_gt (lt_of_le_of_lt bot_le hσ)
    unfold condRenyiExt at hnb
    split_ifs at hnb with hc
    · rcases hc with ⟨hlt1, _⟩ | hs
      · linarith
      · exact hs
    · exact absurd rfl hnb
  have hval_tot : r - ε < sandwichedRenyiCond α ρ_tot.m σ.m := by
    unfold condRenyiExt at hσ
    rw [if_pos (Or.inr hsupp_tot), EReal.coe_lt_coe_iff] at hσ
    exact hσ
  have hsupp_cond : SupportedOnMat ρ_cond.m ((1 : Matrix A A ℂ) ⊗ₖ σ.m) :=
    supportedOnMat_of_smul_le hq ρ_cond.psd ρ_tot.psd σ.psd hle hsupp_tot
  let Yc := sandwichedOpMat α σ.m ρ_cond.m
  let Yt := sandwichedOpMat α σ.m ρ_tot.m
  have hYc_psd : Yc.PosSemidef := sandwichedOpMat_posSemidef α σ.m ρ_cond.psd
  have hYt_psd : Yt.PosSemidef := sandwichedOpMat_posSemidef α σ.m ρ_tot.psd
  have hqYc_psd : ((q : ℂ) • Yc).PosSemidef := by
    rw [← real_smul_mat]
    exact hYc_psd.smul hq.le
  have hsub_sand : (Yt - (q : ℂ) • Yc).PosSemidef := by
    have heq : Yt - (q : ℂ) • Yc = sandwichedOpMat α σ.m (ρ_tot.m - (q : ℂ) • ρ_cond.m) := by
      simp only [Yt, Yc, sandwichedOpMat, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [heq]
    exact sandwichedOpMat_posSemidef α σ.m hle
  have hmono := traceRpowMat_mono_of_posSemidef_sub hα1 hqYc_psd hYt_psd hsub_sand
  have hscale_tr : traceRpowMat α ((q : ℂ) • Yc) = q ^ α * traceRpowMat α Yc := by
    have hsn1 : traceRpowMat α ((q : ℂ) • Yc) = schattenNorm α ((q : ℂ) • Yc) ^ α := by
      unfold traceRpowMat
      rw [dif_pos hqYc_psd.isHermitian]
      have hsn := schattenNorm_posSemidef_eq hqYc_psd (p := α)
      have hnn : 0 ≤ ((mkHerm ((q : ℂ) • Yc) hqYc_psd.isHermitian).cfc (fun x => x ^ α)).trace := by
        rw [HermitianMat.trace_cfc_eq]
        exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hqYc_psd.eigenvalues_nonneg i) α
      rw [hsn, ← Real.rpow_mul hnn, one_div_mul_cancel hα0.ne', Real.rpow_one]
    have hsn2 : traceRpowMat α Yc = schattenNorm α Yc ^ α := by
      unfold traceRpowMat
      rw [dif_pos hYc_psd.isHermitian]
      have hsn := schattenNorm_posSemidef_eq hYc_psd (p := α)
      have hnn : 0 ≤ ((mkHerm Yc hYc_psd.isHermitian).cfc (fun x => x ^ α)).trace := by
        rw [HermitianMat.trace_cfc_eq]
        exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hYc_psd.eigenvalues_nonneg i) α
      rw [hsn, ← Real.rpow_mul hnn, one_div_mul_cancel hα0.ne', Real.rpow_one]
    rw [hsn1, hsn2, schattenNorm_smul hα0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq,
      Real.mul_rpow hq.le (schattenNorm_nonneg Yc)]
  rw [hscale_tr] at hmono
  have hpos_c : 0 < traceRpowMat α Yc := traceRpowMat_sandwichedOpMat_pos hα0 ρ_cond σ.psd hsupp_cond
  have hpos_t : 0 < traceRpowMat α Yt := traceRpowMat_sandwichedOpMat_pos hα0 ρ_tot σ.psd hsupp_tot
  have hlog_le : Real.logb 2 (q ^ α * traceRpowMat α Yc) ≤ Real.logb 2 (traceRpowMat α Yt) :=
    Real.logb_le_logb_of_le (by norm_num) (mul_pos (Real.rpow_pos_of_pos hq α) hpos_c) hmono
  rw [Real.logb_mul (Real.rpow_pos_of_pos hq α).ne' hpos_c.ne',
    Real.logb_rpow_eq_mul_logb_of_pos hq] at hlog_le
  have hdiv_neg : 1 / (1 - α) < 0 := div_neg_of_pos_of_neg zero_lt_one (by linarith)
  have hmul_ge := mul_le_mul_of_nonpos_left hlog_le hdiv_neg.le
  have hlog_inv : Real.logb 2 (1 / q) = -Real.logb 2 q := by
    rw [one_div, Real.logb_inv]
  have hcond_ge : sandwichedRenyiCond α ρ_tot.m σ.m - α / (α - 1) * Real.logb 2 (1 / q) ≤
      sandwichedRenyiCond α ρ_cond.m σ.m := by
    unfold sandwichedRenyiCond
    change (1 / (1 - α)) * Real.logb 2 (traceRpowMat α Yt) - α / (α - 1) * Real.logb 2 (1 / q) ≤
      (1 / (1 - α)) * Real.logb 2 (traceRpowMat α Yc)
    rw [hlog_inv]
    have hcoeff : (1 / (1 - α)) * (α * Real.logb 2 q) = -(α / (α - 1)) * Real.logb 2 q := by
      have h1mα : 1 - α ≠ 0 := by linarith
      field_simp [h1mα, hαm1.ne']; ring
    linarith [hmul_ge, hcoeff]
  refine le_trans ?_ (le_iSup (fun ω : MState E => condRenyiExt α ρ_cond.m ω.m) σ)
  unfold condRenyiExt
  rw [if_pos (Or.inr hsupp_cond), EReal.coe_le_coe_iff]
  linarith

theorem condRenyiOptExt_iid_conditioned_chain_rule {A E : Type}
    [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]
    (ρ₁ : MState (A × E)) (n : ℕ)
    (ρ_cond : MState (PowIdx A n × PowIdx E n))
    (q f V : ℝ) (hq0 : 0 < q)
    (hle : ((bipartiteTensorPow ρ₁ n).m - (q : ℂ) • ρ_cond.m).PosSemidef)
    (h_single : ∀ α : ℝ, 1 < α → α ≤ 2 →
      ((f - ((α - 1) / 4) * V ^ 2 : ℝ) : EReal) ≤ condRenyiOptExt α ρ₁.m) :
    ∀ α : ℝ, 1 < α → α ≤ 2 →
      ((n * f - n * ((α - 1) / 4) * V ^ 2 - α / (α - 1) * Real.logb 2 (1 / q) : ℝ) : EReal) ≤
        condRenyiOptExt α ρ_cond.m := by
  intro α hα1 hα2
  have hpow := condRenyiOptExt_bipartiteTensorPow_ge hα1 ρ₁ (h_single α hα1 hα2) n
  have hsub := condRenyiOptExt_substate_ge hα1 hq0 ρ_cond (bipartiteTensorPow ρ₁ n) hle hpow
  have heq : (n : ℝ) * (f - ((α - 1) / 4) * V ^ 2) - α / (α - 1) * Real.logb 2 (1 / q) =
      (n : ℝ) * f - (n : ℝ) * ((α - 1) / 4) * V ^ 2 - α / (α - 1) * Real.logb 2 (1 / q) := by ring
  rwa [heq] at hsub

theorem dupuis_renyi_error_exponent_iid {A E C : Type}
    [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E] [Fintype C] [DecidableEq C]
    {H : Type*} (p : PMF H) (n m : ℕ)
    (hash : H → PowIdx A n → C) (R : ℝ)
    (hC : Fintype.card C = 2 ^ m) (hm : (m : ℝ) = n * R)
    (hrand : IsRandomizingCQFamily (PowIdx E n) p hash 1)
    (ρ₁ : MState (A × E))
    (ρ_cond : MState (PowIdx A n × PowIdx E n)) (hcq : IsCQMat ρ_cond.m)
    (q f V : ℝ) (hq0 : 0 < q)
    (hle : ((bipartiteTensorPow ρ₁ n).m - (q : ℂ) • ρ_cond.m).PosSemidef)
    (h_single : ∀ α : ℝ, 1 < α → α ≤ 2 →
      ((f - ((α - 1) / 4) * V ^ 2 : ℝ) : EReal) ≤ condRenyiOptExt α ρ₁.m)
    (hfR : 0 < f - R) (hfRV : f - R ≤ V ^ 2 / 2) :
    ENNReal.ofReal q *
        ∑' h, p h * ENNReal.ofReal (schattenNorm 1
          (tensorIdMap (hashChannelMap (hash h)) ρ_cond.m -
            ((((2 : ℂ) ^ m)⁻¹ • (1 : Matrix C C ℂ)) ⊗ₖ ρ_cond.m.traceLeft))) ≤
      ENNReal.ofReal (2 * (2 : ℝ) ^ (-(n * ((1 / 2) * ((f - R) / V) ^ 2)))) :=
  dupuis_renyi_error_exponent p hash n m R hC hm hrand ρ_cond hcq q f V hq0
    (condRenyiOptExt_iid_conditioned_chain_rule ρ₁ n ρ_cond q f V hq0 hle h_single)
    hfR hfRV

theorem dupuis_renyi_error_exponent_iid_unconditioned {A E C : Type}
    [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E] [Fintype C] [DecidableEq C]
    {H : Type*} (p : PMF H) (n m : ℕ)
    (hash : H → PowIdx A n → C) (R : ℝ)
    (hC : Fintype.card C = 2 ^ m) (hm : (m : ℝ) = n * R)
    (hrand : IsRandomizingCQFamily (PowIdx E n) p hash 1)
    (ρ₁ : MState (A × E)) (hcq₁ : IsCQMat ρ₁.m)
    (f V : ℝ)
    (h_single : ∀ α : ℝ, 1 < α → α ≤ 2 →
      ((f - ((α - 1) / 4) * V ^ 2 : ℝ) : EReal) ≤ condRenyiOptExt α ρ₁.m)
    (hfR : 0 < f - R) (hfRV : f - R ≤ V ^ 2 / 2) :
    ∑' h, p h * ENNReal.ofReal (schattenNorm 1
        (tensorIdMap (hashChannelMap (hash h)) (bipartiteTensorPow ρ₁ n).m -
          ((((2 : ℂ) ^ m)⁻¹ • (1 : Matrix C C ℂ)) ⊗ₖ (bipartiteTensorPow ρ₁ n).m.traceLeft))) ≤
      ENNReal.ofReal (2 * (2 : ℝ) ^ (-(n * ((1 / 2) * ((f - R) / V) ^ 2)))) := by
  have hle : ((bipartiteTensorPow ρ₁ n).m - ((1 : ℝ) : ℂ) • (bipartiteTensorPow ρ₁ n).m).PosSemidef := by
    simp [Matrix.PosSemidef.zero]
  have hmain := dupuis_renyi_error_exponent_iid p n m hash R hC hm hrand ρ₁
    (bipartiteTensorPow ρ₁ n) (isCQMat_bipartiteTensorPow hcq₁ n) 1 f V zero_lt_one hle h_single hfR hfRV
  simpa using hmain

theorem uniformBitProduct_condRenyiOptExt_ge_one (α : ℝ) (hα1 : 1 < α) :
    (1 : EReal) ≤ condRenyiOptExt α (MState.uniform : MState (Fin 2 × Fin 2)).m := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  let ρ : MState (Fin 2 × Fin 2) := MState.uniform
  let σ : MState (Fin 2) := MState.uniform
  have hρ_mat : ρ.m = ((4 : ℂ)⁻¹) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
    ext ⟨a₁, e₁⟩ ⟨a₂, e₂⟩
    simp only [ρ, MState.m, MState.uniform, MState.ofClassical, HermitianMat.diagonal_mat,
      Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      ProbDistribution.uniform_def, Fintype.card_prod, Fintype.card_fin]
    norm_num
  have hσ_mat : σ.m = ((2 : ℂ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext e₁ e₂
    simp only [σ, MState.m, MState.uniform, MState.ofClassical, HermitianMat.diagonal_mat,
      Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      ProbDistribution.uniform_def, Fintype.card_fin]
    norm_num
  have hsupp : SupportedOnMat ρ.m ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ σ.m) := by
    have hid : (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ σ.m =
        ((2 : ℂ)⁻¹) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
      rw [hσ_mat, Matrix.kronecker_smul, Matrix.one_kronecker_one]
    intro v _
    refine ⟨(2 : ℂ) • v, ?_⟩
    rw [Matrix.mulVecLin_apply, hid, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul,
      inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  have hgp : genPowMat ((1 - α) / (2 * α)) σ.m =
      ((((2 : ℝ)⁻¹ ^ ((1 - α) / (2 * α)) : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    unfold genPowMat
    rw [dif_pos σ.Hermitian]
    unfold genPowHerm
    have hdiag : mkHerm σ.m σ.Hermitian = HermitianMat.diagonal ℂ (fun _ : Fin 2 => (2 : ℝ)⁻¹) := by
      apply HermitianMat.ext
      change σ.m = (HermitianMat.diagonal ℂ (fun _ : Fin 2 => (2 : ℝ)⁻¹)).mat
      rw [hσ_mat]
      ext e₁ e₂
      by_cases h : e₁ = e₂ <;> simp [HermitianMat.diagonal_mat, h]
    rw [hdiag, HermitianMat.cfc_diagonal]
    ext e₁ e₂
    have hne : (2 : ℝ)⁻¹ ≠ 0 := by norm_num
    by_cases h : e₁ = e₂ <;> simp [HermitianMat.diagonal_mat, h, hne]
  let c : ℝ := (2 : ℝ)⁻¹ ^ ((1 - α) / (2 * α)) * (4 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ ((1 - α) / (2 * α))
  have hc_val : c = (2 : ℝ) ^ (-(1 + 1 / α)) := by
    dsimp only [c]
    have h2 : (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
    have h4 : (4 : ℝ)⁻¹ = (2 : ℝ) ^ (-2 : ℝ) := by norm_num
    rw [h2, h4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    field_simp [hα0.ne']; ring
  have hsand : sandwichedOpMat α σ.m ρ.m =
      (c : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
    unfold sandwichedOpMat
    rw [hgp, hρ_mat, Matrix.kronecker_smul, Matrix.one_kronecker_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one, smul_smul, smul_smul]
    congr 1
    simp only [c, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat]
    ring
  have htr : traceRpowMat α (sandwichedOpMat α σ.m ρ.m) = (2 : ℝ) ^ (1 - α) := by
    rw [hsand]
    have hH : ((c : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
        Complex.conj_ofReal]
    unfold traceRpowMat
    rw [dif_pos hH]
    have hdiag : mkHerm ((c : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) hH =
        HermitianMat.diagonal ℂ (fun _ : Fin 2 × Fin 2 => c) := by
      apply HermitianMat.ext
      ext p q
      by_cases h : p = q <;> simp [mkHerm, HermitianMat.diagonal_mat, h]
    rw [hdiag, HermitianMat.cfc_diagonal, HermitianMat.trace_diagonal]
    simp only [Function.comp_apply, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, hc_val]
    have h4 : (2 : ℝ) * 2 = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    field_simp [hα0.ne']; ring
  have hval : sandwichedRenyiCond α ρ.m σ.m = 1 := by
    unfold sandwichedRenyiCond
    rw [htr, Real.logb_rpow (by norm_num) (by norm_num)]
    have h1mα : 1 - α ≠ 0 := by linarith
    field_simp [h1mα]
  refine le_trans ?_ (le_iSup (fun ω : MState (Fin 2) => condRenyiExt α ρ.m ω.m) σ)
  unfold condRenyiExt
  rw [if_pos (Or.inr hsupp), hval]
  exact le_rfl

theorem uniformBitProduct_iid_h15_witness (n : ℕ) (V : ℝ) :
    ∀ α : ℝ, 1 < α → α ≤ 2 →
      ((n * (1 : ℝ) - n * ((α - 1) / 4) * V ^ 2 - α / (α - 1) * Real.logb 2 (1 / 1) : ℝ) : EReal) ≤
        condRenyiOptExt α (bipartiteTensorPow (MState.uniform : MState (Fin 2 × Fin 2)) n).m := by
  have hle : ((bipartiteTensorPow (MState.uniform : MState (Fin 2 × Fin 2)) n).m -
      ((1 : ℝ) : ℂ) • (bipartiteTensorPow (MState.uniform : MState (Fin 2 × Fin 2)) n).m).PosSemidef := by
    simp [Matrix.PosSemidef.zero]
  refine condRenyiOptExt_iid_conditioned_chain_rule (MState.uniform : MState (Fin 2 × Fin 2)) n
    (bipartiteTensorPow (MState.uniform : MState (Fin 2 × Fin 2)) n) 1 1 V zero_lt_one hle ?_
  intro α hα1 _
  have h1 := uniformBitProduct_condRenyiOptExt_ge_one α hα1
  have hle_r : ((1 - ((α - 1) / 4) * V ^ 2 : ℝ) : EReal) ≤ (1 : EReal) := by
    rw [← EReal.coe_one, EReal.coe_le_coe_iff]
    have hnn : 0 ≤ ((α - 1) / 4) * V ^ 2 := mul_nonneg (by linarith) (sq_nonneg V)
    linarith
  exact hle_r.trans h1

def powDotBit : (n : ℕ) → PowIdx (Fin 2) n → PowIdx (Fin 2) n → Fin 2
  | 0, _, _ => 0
  | n + 1, (k₁, k₂), (a₁, a₂) =>
      ⟨(k₁.val * a₁.val + (powDotBit n k₂ a₂).val) % 2, Nat.mod_lt _ (by decide)⟩

private theorem powDotBit_collision_card : ∀ (n : ℕ) (a₁ a₂ : PowIdx (Fin 2) n), a₁ ≠ a₂ →
    (Finset.univ.filter (fun k : PowIdx (Fin 2) n => powDotBit n k a₁ = powDotBit n k a₂)).card * 2 =
      Fintype.card (PowIdx (Fin 2) n)
  | 0, a₁, a₂, hne => absurd (Subsingleton.elim a₁ a₂) hne
  | n + 1, (x₁, r₁), (x₂, r₂), hne => by
      by_cases hx : x₁ = x₂
      · subst hx
        have hr : r₁ ≠ r₂ := fun h => hne (Prod.ext rfl h)
        have hfilt : Finset.univ.filter
              (fun k : Fin 2 × PowIdx (Fin 2) n =>
                powDotBit (n + 1) k (x₁, r₁) = powDotBit (n + 1) k (x₁, r₂)) =
            (Finset.univ : Finset (Fin 2)) ×ˢ
              Finset.univ.filter (fun k₂ : PowIdx (Fin 2) n => powDotBit n k₂ r₁ = powDotBit n k₂ r₂) := by
          ext ⟨k₁, k₂⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, powDotBit,
            Fin.ext_iff]
          have h1 := (powDotBit n k₂ r₁).isLt
          have h2 := (powDotBit n k₂ r₂).isLt
          omega
        rw [hfilt, Finset.card_product, Finset.card_univ, Fintype.card_fin,
          Fintype.card_prod, Fintype.card_fin]
        have ih := powDotBit_collision_card n r₁ r₂ hr
        omega
      · have hsum_card : (Finset.univ.filter
              (fun k : Fin 2 × PowIdx (Fin 2) n =>
                powDotBit (n + 1) k (x₁, r₁) = powDotBit (n + 1) k (x₂, r₂))).card =
            ∑ k₂ : PowIdx (Fin 2) n,
              (Finset.univ.filter (fun k₁ : Fin 2 =>
                powDotBit (n + 1) (k₁, k₂) (x₁, r₁) = powDotBit (n + 1) (k₁, k₂) (x₂, r₂))).card := by
          rw [Finset.card_filter, Fintype.sum_prod_type_right]
          refine Finset.sum_congr rfl fun k₂ _ => ?_
          rw [Finset.card_filter]
        have heach : ∀ k₂ : PowIdx (Fin 2) n,
            (Finset.univ.filter (fun k₁ : Fin 2 =>
              powDotBit (n + 1) (k₁, k₂) (x₁, r₁) = powDotBit (n + 1) (k₁, k₂) (x₂, r₂))).card = 1 := by
          intro k₂
          rw [Finset.card_filter, Fin.sum_univ_two]
          simp only [powDotBit, Fin.ext_iff]
          fin_cases x₁ <;> fin_cases x₂
          · exact absurd rfl hx
          · generalize powDotBit n k₂ r₁ = b₁
            generalize powDotBit n k₂ r₂ = b₂
            fin_cases b₁ <;> fin_cases b₂ <;> decide
          · generalize powDotBit n k₂ r₁ = b₁
            generalize powDotBit n k₂ r₂ = b₂
            fin_cases b₁ <;> fin_cases b₂ <;> decide
          · exact absurd rfl hx
        rw [hsum_card]
        simp_rw [heach]
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
          Fintype.card_prod, Fintype.card_fin, mul_comm]

theorem powDotBit_isExactTwoUniversal (n : ℕ) :
    IsExactTwoUniversal (uniformPMF (PowIdx (Fin 2) n)) (powDotBit n) := by
  intro a₁ a₂ hne
  rw [PMF.toOuterMeasure_apply]
  have hsum : ∑' k : PowIdx (Fin 2) n,
        ({k : PowIdx (Fin 2) n | powDotBit n k a₁ = powDotBit n k a₂}.indicator
          (uniformPMF (PowIdx (Fin 2) n)) k) =
      ((Finset.univ.filter (fun k : PowIdx (Fin 2) n => powDotBit n k a₁ = powDotBit n k a₂)).card : ℝ≥0∞) *
        ((Fintype.card (PowIdx (Fin 2) n) : ℝ≥0∞))⁻¹ := by
    rw [tsum_fintype]
    have h1 : ∑ k : PowIdx (Fin 2) n,
          ({k : PowIdx (Fin 2) n | powDotBit n k a₁ = powDotBit n k a₂}.indicator
            (uniformPMF (PowIdx (Fin 2) n)) k) =
        ∑ k : PowIdx (Fin 2) n,
          if powDotBit n k a₁ = powDotBit n k a₂ then ((Fintype.card (PowIdx (Fin 2) n) : ℝ≥0∞))⁻¹ else 0 :=
      Finset.sum_congr rfl fun k _ => by
        by_cases hk : powDotBit n k a₁ = powDotBit n k a₂ <;>
          simp [Set.indicator, hk, uniformPMF_apply]
    rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, Fintype.card_fin]
  have hcard := powDotBit_collision_card n a₁ a₂ hne
  have hcard_pos : 0 < (Finset.univ.filter
      (fun k : PowIdx (Fin 2) n => powDotBit n k a₁ = powDotBit n k a₂)).card := by
    have htot_pos : 0 < Fintype.card (PowIdx (Fin 2) n) := Fintype.card_pos
    omega
  have hc_ne : ((Finset.univ.filter
      (fun k : PowIdx (Fin 2) n => powDotBit n k a₁ = powDotBit n k a₂)).card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast hcard_pos.ne'
  have hc_top : ((Finset.univ.filter
      (fun k : PowIdx (Fin 2) n => powDotBit n k a₁ = powDotBit n k a₂)).card : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.natCast_ne_top _
  have hcast : (Fintype.card (PowIdx (Fin 2) n) : ℝ≥0∞) =
      ((Finset.univ.filter
        (fun k : PowIdx (Fin 2) n => powDotBit n k a₁ = powDotBit n k a₂)).card : ℝ≥0∞) *
        (2 : ℝ≥0∞) := by
    exact_mod_cast hcard.symm
  rw [hcast, ENNReal.mul_inv (Or.inl hc_ne) (Or.inl hc_top), ← mul_assoc,
    ENNReal.mul_inv_cancel hc_ne hc_top, one_mul]
  simp

def bit0CQState : MState (Fin 2 × Fin 2) where
  M := HermitianMat.diagonal ℂ (fun p : Fin 2 × Fin 2 => if p.1 = 0 then (2 : ℝ)⁻¹ else 0)
  nonneg := by
    rw [HermitianMat.zero_le_iff]
    change (Matrix.diagonal (fun p : Fin 2 × Fin 2 => (((if p.1 = 0 then (2 : ℝ)⁻¹ else 0 : ℝ) : ℂ)))).PosSemidef
    rw [Matrix.posSemidef_diagonal_iff]
    intro p
    by_cases hp : p.1 = 0 <;> simp [hp]
  tr := by
    rw [HermitianMat.trace_diagonal, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, ite_true, one_ne_zero, ite_false, add_zero]
    norm_num

theorem dupuis_renyi_error_exponent_iid_parametric_witness (k : ℕ) :
    let ρ₁ : MState (Fin 2 × Fin 2) := MState.uniform
    let ρ_tot := bipartiteTensorPow ρ₁ (k + 2)
    let ρ_cond := bipartiteTensor bit0CQState (bipartiteTensorPow ρ₁ (k + 1))
    ρ_cond ≠ ρ_tot ∧
      ENNReal.ofReal (1 / 2 : ℝ) *
          ∑' h : PowIdx (Fin 2) (k + 2),
            uniformPMF (PowIdx (Fin 2) (k + 2)) h * ENNReal.ofReal (schattenNorm 1
              (tensorIdMap (hashChannelMap (powDotBit (k + 2) h)) ρ_cond.m -
                ((((2 : ℂ) ^ 1)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ ρ_cond.m.traceLeft))) ≤
        ENNReal.ofReal (2 * (2 : ℝ) ^ (-(((k + 2 : ℕ) : ℝ) *
          ((1 / 2) * ((1 - 1 / ((k + 2 : ℕ) : ℝ)) / 2) ^ 2)))) := by
  intro ρ₁ ρ_tot ρ_cond
  have hρ₁_cq : IsCQMat ρ₁.m := by
    intro a₁ a₂ e₁ e₂ hne
    have hne' : (a₁, e₁) ≠ (a₂, e₂) := fun h => hne (congrArg Prod.fst h)
    simp [ρ₁, MState.m, MState.uniform, MState.ofClassical, HermitianMat.diagonal_mat, hne']
  have hbit0_cq : IsCQMat bit0CQState.m := by
    intro a₁ a₂ e₁ e₂ hne
    have hne' : (a₁, e₁) ≠ (a₂, e₂) := fun h => hne (congrArg Prod.fst h)
    simp [bit0CQState, MState.m, HermitianMat.diagonal_mat, hne']
  have hρ_cond_cq : IsCQMat ρ_cond.m :=
    isCQMat_bipartiteTensor hbit0_cq (isCQMat_bipartiteTensorPow hρ₁_cq (k + 1))
  have hsub1_psd : (ρ₁.m - ((1 / 2 : ℝ) : ℂ) • bit0CQState.m).PosSemidef := by
    have hdiag : ρ₁.m - ((1 / 2 : ℝ) : ℂ) • bit0CQState.m =
        Matrix.diagonal (fun p : Fin 2 × Fin 2 =>
          if p.1 = 0 then (0 : ℂ) else (4 : ℂ)⁻¹) := by
      ext ⟨a₁, e₁⟩ ⟨a₂, e₂⟩
      simp only [ρ₁, bit0CQState, MState.m, MState.uniform, MState.ofClassical,
        HermitianMat.diagonal_mat, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply,
        smul_eq_mul, ProbDistribution.uniform_def, Fintype.card_prod, Fintype.card_fin]
      by_cases heq : (a₁, e₁) = (a₂, e₂)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        by_cases ha : a₁ = 0
        · simp [ha]; norm_num
        · simp [ha]
      · simp [heq]
    rw [hdiag, Matrix.posSemidef_diagonal_iff]
    intro p
    by_cases hp : p.1 = 0
    · simp [hp]
    · simp only [hp, ite_false]
      simp
  have hle : (ρ_tot.m - ((1 / 2 : ℝ) : ℂ) • ρ_cond.m).PosSemidef := by
    have hmat : ρ_tot.m - ((1 / 2 : ℝ) : ℂ) • ρ_cond.m =
        ((ρ₁.m - ((1 / 2 : ℝ) : ℂ) • bit0CQState.m) ⊗ₖ (bipartiteTensorPow ρ₁ (k + 1)).m).submatrix
          (bipartiteProdEquiv (Fin 2) (Fin 2) (PowIdx (Fin 2) (k + 1)) (PowIdx (Fin 2) (k + 1)))
          (bipartiteProdEquiv (Fin 2) (Fin 2) (PowIdx (Fin 2) (k + 1)) (PowIdx (Fin 2) (k + 1))) := by
      ext ⟨⟨a₁, a₂⟩, ⟨e₁, e₂⟩⟩ ⟨⟨a₁', a₂'⟩, ⟨e₁', e₂'⟩⟩
      change ρ₁.m (a₁, e₁) (a₁', e₁') * (bipartiteTensorPow ρ₁ (k + 1)).m (a₂, e₂) (a₂', e₂') -
          ((1 / 2 : ℝ) : ℂ) * (bit0CQState.m (a₁, e₁) (a₁', e₁') *
            (bipartiteTensorPow ρ₁ (k + 1)).m (a₂, e₂) (a₂', e₂')) =
        (ρ₁.m (a₁, e₁) (a₁', e₁') - ((1 / 2 : ℝ) : ℂ) * bit0CQState.m (a₁, e₁) (a₁', e₁')) *
          (bipartiteTensorPow ρ₁ (k + 1)).m (a₂, e₂) (a₂', e₂')
      ring
    rw [hmat]
    exact (hsub1_psd.PosSemidef_kronecker (bipartiteTensorPow ρ₁ (k + 1)).psd).submatrix _
  have hne_state : ρ_cond ≠ ρ_tot := by
    intro heq
    have htr_diag : ∀ m : ℕ, ∃ a : PowIdx (Fin 2) m, ∃ e : PowIdx (Fin 2) m,
        (bipartiteTensorPow ρ₁ m).m (a, e) (a, e) ≠ 0 := by
      intro m
      induction m with
      | zero =>
          refine ⟨PUnit.unit, PUnit.unit, ?_⟩
          simp [bipartiteTensorPow, MState.m, MState.uniform, MState.ofClassical,
            HermitianMat.diagonal_mat, ProbDistribution.uniform_def]
      | succ j ih =>
          obtain ⟨aj, ej, hj⟩ := ih
          refine ⟨(0, aj), (0, ej), ?_⟩
          change ρ₁.m (0, 0) (0, 0) * (bipartiteTensorPow ρ₁ j).m (aj, ej) (aj, ej) ≠ 0
          refine mul_ne_zero ?_ hj
          simp [ρ₁, MState.m, MState.uniform, MState.ofClassical, HermitianMat.diagonal_mat,
            ProbDistribution.uniform_def]
    obtain ⟨a₂, e₂, hnz⟩ := htr_diag (k + 1)
    have hent := congrFun₂ (congrArg MState.m heq) ((1, a₂), (0, e₂)) ((1, a₂), (0, e₂))
    change bit0CQState.m (1, 0) (1, 0) * (bipartiteTensorPow ρ₁ (k + 1)).m (a₂, e₂) (a₂, e₂) =
        ρ₁.m (1, 0) (1, 0) * (bipartiteTensorPow ρ₁ (k + 1)).m (a₂, e₂) (a₂, e₂) at hent
    have hbit0_zero : bit0CQState.m (1, 0) (1, 0) = 0 := by
      simp [bit0CQState, MState.m, HermitianMat.diagonal_mat]
    have hρ₁_nz : ρ₁.m (1, 0) (1, 0) ≠ 0 := by
      simp [ρ₁, MState.m, MState.uniform, MState.ofClassical, HermitianMat.diagonal_mat,
        ProbDistribution.uniform_def]
    rw [hbit0_zero, zero_mul] at hent
    exact mul_ne_zero hρ₁_nz hnz hent.symm
  refine ⟨hne_state, ?_⟩
  have hn_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
  have hn_ge2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k + 2 by omega)
  have hC : Fintype.card (Fin 2) = 2 ^ 1 := by simp
  have hm : ((1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) * (1 / ((k + 2 : ℕ) : ℝ)) := by
    push_cast
    field_simp [hn_pos.ne']
  have hrand : IsRandomizingCQFamily (PowIdx (Fin 2) (k + 2))
      (uniformPMF (PowIdx (Fin 2) (k + 2))) (powDotBit (k + 2)) 1 :=
    exactTwoUniversal_isRandomizingCQ (uniformPMF (PowIdx (Fin 2) (k + 2)))
      (powDotBit (k + 2)) (powDotBit_isExactTwoUniversal (k + 2)) (PowIdx (Fin 2) (k + 2))
  have hsingle : ∀ α : ℝ, 1 < α → α ≤ 2 →
      (((1 : ℝ) - ((α - 1) / 4) * (2 : ℝ) ^ 2 : ℝ) : EReal) ≤ condRenyiOptExt α ρ₁.m := by
    intro α hα1 _
    have h1 := uniformBitProduct_condRenyiOptExt_ge_one α hα1
    have hle_r : (((1 : ℝ) - ((α - 1) / 4) * (2 : ℝ) ^ 2 : ℝ) : EReal) ≤ (1 : EReal) := by
      rw [← EReal.coe_one, EReal.coe_le_coe_iff]
      linarith
    exact hle_r.trans h1
  have hinv_le : 1 / ((k + 2 : ℕ) : ℝ) ≤ 1 / 2 := by
    rw [one_div_le_one_div hn_pos (by norm_num)]
    exact hn_ge2
  have hinv_pos : 0 < 1 / ((k + 2 : ℕ) : ℝ) := one_div_pos.mpr hn_pos
  have hfR : 0 < (1 : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) := by linarith
  have hfRV : (1 : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 2 / 2 := by linarith
  exact dupuis_renyi_error_exponent_iid (uniformPMF (PowIdx (Fin 2) (k + 2)))
    (k + 2) 1 (powDotBit (k + 2)) (1 / ((k + 2 : ℕ) : ℝ))
    hC hm hrand ρ₁ ρ_cond hρ_cond_cq (1 / 2) 1 2 (by norm_num) hle hsingle hfR hfRV

end IidTensorPowerRenyiChainRule

assert_pure_kernel svd_exists
assert_pure_kernel schattenNorm_eq_sum_rpow_of_svd
assert_pure_kernel schattenNorm_one_eq_traceNorm
assert_pure_kernel schattenNorm_two_sq
assert_pure_kernel norm_trace_conjTranspose_mul_le_holder
assert_pure_kernel schattenNorm_one_add_le
assert_pure_kernel trDistance_triangle
assert_pure_kernel normal_spectral_decomp
assert_pure_kernel cp_tni_traceNorm_contraction
assert_pure_kernel wcMac61_isExactTwoUniversal
assert_pure_kernel exactTwoUniversal_isRandomizingCQ
assert_pure_kernel wcMac61_isRandomizingCQ
assert_pure_kernel isCQMat_spectral_func
assert_pure_kernel hadamard_three_lines_unit_strip
assert_pure_kernel schattenNorm_one_conj_psd_le
assert_pure_kernel renyi_schatten_interpolation
assert_pure_kernel dupuis_renyi_privacy_amplification
assert_pure_kernel dupuis_renyi_error_exponent
assert_pure_kernel authenticated_cq_renyi_pa_composable_security
assert_pure_kernel constHash_not_exactTwoUniversal
assert_pure_kernel constHash_breaks_cq_pa_security
assert_pure_kernel wcMac61TwoMsgForgeryProb_eq_one
assert_pure_kernel auth_cq_key_reuse_breaks_composable_secrecy
assert_pure_kernel bitDotHash42_distinct_outputs
assert_pure_kernel bitDotHash42_isExactTwoUniversal
assert_pure_kernel cqTwoQubitWitness_isCQ
assert_pure_kernel cqTwoQubitWitness_supportedOn_uniform
assert_pure_kernel cqTwoQubitWitness_offdiag_ne_zero
assert_pure_kernel isCQMat_bipartiteTensor
assert_pure_kernel isCQMat_bipartiteTensorPow
assert_pure_kernel sandwichedRenyiCond_bipartiteTensor
assert_pure_kernel condRenyiOptExt_bipartiteTensor_ge
assert_pure_kernel condRenyiOptExt_bipartiteTensorPow_ge
assert_pure_kernel traceRpowMat_mono_of_posSemidef_sub
assert_pure_kernel condRenyiOptExt_substate_ge
assert_pure_kernel condRenyiOptExt_iid_conditioned_chain_rule
assert_pure_kernel dupuis_renyi_error_exponent_iid
assert_pure_kernel dupuis_renyi_error_exponent_iid_unconditioned
assert_pure_kernel uniformBitProduct_condRenyiOptExt_ge_one
assert_pure_kernel uniformBitProduct_iid_h15_witness
assert_pure_kernel powDotBit_isExactTwoUniversal
assert_pure_kernel dupuis_renyi_error_exponent_iid_parametric_witness

end PhysProof.Foundations.QuantumCrypto
