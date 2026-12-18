import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! Cauchy interlacing by eigenvalue counts — Establishes that for a Hermitian matrix, deleting its last row and column changes the number of eigenvalues below any real threshold by at most one. -/

open Finset Matrix Submodule Module

namespace PhysProof

namespace Hermitian

noncomputable def padLin (k : ℕ) :
    EuclideanSpace ℂ (Fin k) →ₗ[ℂ] EuclideanSpace ℂ (Fin (k + 1)) where
  toFun x := WithLp.toLp 2 (Fin.snoc (fun i => x i) 0 : Fin (k + 1) → ℂ)
  map_add' x y := by
    ext j
    refine Fin.lastCases ?_ ?_ j <;> simp
  map_smul' c x := by
    ext j
    refine Fin.lastCases ?_ ?_ j <;> simp

@[simp]
theorem padLin_apply_castSucc (k : ℕ) (x : EuclideanSpace ℂ (Fin k)) (i : Fin k) :
    (padLin k x) (Fin.castSucc i) = x i := by
  simp [padLin, Fin.snoc_castSucc]

@[simp]
theorem padLin_apply_last (k : ℕ) (x : EuclideanSpace ℂ (Fin k)) :
    (padLin k x) (Fin.last k) = 0 := by
  simp [padLin]

theorem padLin_injective (k : ℕ) : Function.Injective (padLin k) := by
  intro x y h
  ext i
  have := congrArg (fun z => z (Fin.castSucc i)) h
  simpa using this

@[simp]
theorem norm_padLin (k : ℕ) (x : EuclideanSpace ℂ (Fin k)) : ‖padLin k x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
  simp

noncomputable def lastCoord (k : ℕ) : EuclideanSpace ℂ (Fin (k + 1)) →ₗ[ℂ] ℂ :=
  EuclideanSpace.projₗ (Fin.last k)

@[simp]
theorem lastCoord_apply (k : ℕ) (y : EuclideanSpace ℂ (Fin (k + 1))) :
    lastCoord k y = y (Fin.last k) := rfl

theorem inner_padLin_toEuclideanLin (k : ℕ) (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (x : EuclideanSpace ℂ (Fin k)) :
    inner ℂ (padLin k x) (Matrix.toEuclideanLin M (padLin k x))
      = inner ℂ x (Matrix.toEuclideanLin (M.submatrix Fin.castSucc Fin.castSucc) x) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply', Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  rw [Fin.sum_univ_castSucc]
  simp only [padLin_apply_last, padLin_apply_castSucc, map_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_castSucc]
  simp

theorem range_padLin (k : ℕ) :
    LinearMap.range (padLin k) = LinearMap.ker (lastCoord k) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    simp [LinearMap.mem_ker]
  · intro hy
    have hy0 : y (Fin.last k) = 0 := by simpa using LinearMap.mem_ker.mp hy
    refine ⟨WithLp.toLp 2 (fun i : Fin k => y (Fin.castSucc i)), ?_⟩
    ext j
    refine Fin.lastCases ?_ ?_ j
    · simpa using hy0.symm
    · intro i
      simp

theorem finrank_map_padLin (k : ℕ) (W : Submodule ℂ (EuclideanSpace ℂ (Fin k))) :
    Module.finrank ℂ ↥(W.map (padLin k)) = Module.finrank ℂ W :=
  (Submodule.equivMapOfInjective (padLin k) (padLin_injective k) W).finrank_eq.symm

theorem finrank_inf_ker_last (k : ℕ) (W : Submodule ℂ (EuclideanSpace ℂ (Fin (k + 1)))) :
    Module.finrank ℂ W ≤ Module.finrank ℂ ↥(W ⊓ LinearMap.ker (lastCoord k)) + 1 := by
  set K := LinearMap.ker (lastCoord k) with hK
  set f : W →ₗ[ℂ] ℂ := (lastCoord k).comp W.subtype with hf
  have hker : LinearMap.ker f = Submodule.comap W.subtype (W ⊓ K) := by
    ext v
    simp [hf, hK, LinearMap.mem_ker]
  have h1 : Module.finrank ℂ ↥(LinearMap.ker f) = Module.finrank ℂ ↥(W ⊓ K) := by
    rw [hker]
    exact (Submodule.comapSubtypeEquivOfLe (inf_le_left : W ⊓ K ≤ W)).finrank_eq
  have h2 : Module.finrank ℂ ↥(LinearMap.range f) ≤ 1 := by
    simpa using Submodule.finrank_le (LinearMap.range f)
  have h3 := LinearMap.finrank_range_add_finrank_ker f
  omega

theorem finrank_comap_padLin (k : ℕ) (W' : Submodule ℂ (EuclideanSpace ℂ (Fin (k + 1))))
    (hW' : ∀ y ∈ W', y (Fin.last k) = 0) :
    Module.finrank ℂ ↥(W'.comap (padLin k)) = Module.finrank ℂ W' := by
  have hle : W' ≤ LinearMap.ker (lastCoord k) := fun y hy => by
    simpa [LinearMap.mem_ker] using hW' y hy
  have hmap : (W'.comap (padLin k)).map (padLin k) = W' := by
    rw [Submodule.map_comap_eq, range_padLin]
    exact inf_eq_right.mpr hle
  calc Module.finrank ℂ ↥(W'.comap (padLin k))
      = Module.finrank ℂ ↥((W'.comap (padLin k)).map (padLin k)) :=
        (finrank_map_padLin k _).symm
    _ = Module.finrank ℂ W' := by rw [hmap]

theorem finrank_ker_lastCoord (k : ℕ) :
    Module.finrank ℂ ↥(LinearMap.ker (lastCoord k)) = k := by
  rw [← range_padLin, ← Submodule.map_top, finrank_map_padLin, finrank_top,
    finrank_euclideanSpace_fin]

example (k : ℕ) (x : EuclideanSpace ℂ (Fin k)) (hx : x ≠ 0) : padLin k x ≠ 0 := fun h =>
  hx (padLin_injective k (by simpa using h))

variable {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ}

theorem toEuclideanLin_eigenvectorBasis (hM : M.IsHermitian) (i : Fin m) :
    Matrix.toEuclideanLin M (hM.eigenvectorBasis i)
      = (hM.eigenvalues i : ℂ) • (hM.eigenvectorBasis i) := by
  rw [Matrix.toLpLin_apply, hM.mulVec_eigenvectorBasis i]
  apply WithLp.ofLp_injective
  ext j
  exact Complex.real_smul.symm

theorem inner_eigenvectorBasis_toEuclideanLin (hM : M.IsHermitian)
    (x : EuclideanSpace ℂ (Fin m)) (i : Fin m) :
    inner ℂ (hM.eigenvectorBasis i) (Matrix.toEuclideanLin M x)
      = (hM.eigenvalues i : ℂ) * inner ℂ (hM.eigenvectorBasis i) x := by
  have hsym : (Matrix.toEuclideanLin M).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  rw [← hsym (hM.eigenvectorBasis i) x, toEuclideanLin_eigenvectorBasis hM i, inner_smul_left]
  simp

theorem re_inner_toEuclideanLin_self_eq_sum (hM : M.IsHermitian)
    (x : EuclideanSpace ℂ (Fin m)) :
    RCLike.re (inner ℂ x (Matrix.toEuclideanLin M x))
      = ∑ i, hM.eigenvalues i * ‖inner ℂ (hM.eigenvectorBasis i) x‖ ^ 2 := by
  rw [← hM.eigenvectorBasis.sum_inner_mul_inner x (Matrix.toEuclideanLin M x), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_eigenvectorBasis_toEuclideanLin hM x i, ← inner_conj_symm x (hM.eigenvectorBasis i),
    mul_left_comm, RCLike.conj_mul]
  simp [← Complex.ofReal_pow]

theorem norm_sq_eq_sum_eigenvectorBasis (hM : M.IsHermitian) (x : EuclideanSpace ℂ (Fin m)) :
    ‖x‖ ^ 2 = ∑ i, ‖inner ℂ (hM.eigenvectorBasis i) x‖ ^ 2 :=
  (hM.eigenvectorBasis.sum_sq_norm_inner_right x).symm

theorem finrank_span_eigenvectorBasis_subset (hM : M.IsHermitian) (s : Finset (Fin m)) :
    Module.finrank ℂ (Submodule.span ℂ
      ((fun i => (hM.eigenvectorBasis i : EuclideanSpace ℂ (Fin m))) '' (s : Set (Fin m))))
      = s.card := by
  have hli : LinearIndependent ℂ
      (fun i : ((s : Set (Fin m))) =>
        (hM.eigenvectorBasis (i : Fin m) : EuclideanSpace ℂ (Fin m))) :=
    (hM.eigenvectorBasis.orthonormal.comp (Subtype.val) Subtype.val_injective).linearIndependent
  have hr : ((fun i => (hM.eigenvectorBasis i : EuclideanSpace ℂ (Fin m))) '' (s : Set (Fin m)))
      = Set.range (fun i : ((s : Set (Fin m))) =>
        (hM.eigenvectorBasis (i : Fin m) : EuclideanSpace ℂ (Fin m))) :=
    Set.image_eq_range _ _
  rw [hr, finrank_span_eq_card hli]
  simp

theorem inner_eq_zero_of_mem_span (hM : M.IsHermitian) {s : Finset (Fin m)} {j : Fin m}
    (hj : j ∉ s) {x : EuclideanSpace ℂ (Fin m)}
    (hx : x ∈ Submodule.span ℂ
      ((fun i => (hM.eigenvectorBasis i : EuclideanSpace ℂ (Fin m))) '' (s : Set (Fin m)))) :
    inner ℂ (hM.eigenvectorBasis j) x = 0 := by
  have hle : Submodule.span ℂ
      ((fun i => (hM.eigenvectorBasis i : EuclideanSpace ℂ (Fin m))) '' (s : Set (Fin m)))
      ≤ LinearMap.ker ((innerSL ℂ (hM.eigenvectorBasis j)) : _ →L[ℂ] ℂ).toLinearMap := by
    rw [Submodule.span_le]
    rintro y ⟨i, hi, rfl⟩
    have hne : j ≠ i := by rintro rfl; exact hj (by simpa using hi)
    simpa using hM.eigenvectorBasis.inner_eq_zero hne
  simpa using hle hx

noncomputable def quadForm (M : Matrix (Fin m) (Fin m) ℂ) (x : EuclideanSpace ℂ (Fin m)) : ℝ :=
  RCLike.re (inner ℂ x (Matrix.toEuclideanLin M x))

def IsNegSubspace (M : Matrix (Fin m) (Fin m) ℂ) (t : ℝ)
    (W : Submodule ℂ (EuclideanSpace ℂ (Fin m))) : Prop :=
  ∀ x ∈ W, x ≠ 0 → quadForm M x < t * ‖x‖ ^ 2

theorem quadForm_eq_sum_on (hM : M.IsHermitian) {s : Finset (Fin m)}
    {x : EuclideanSpace ℂ (Fin m)}
    (hx : x ∈ Submodule.span ℂ
      ((fun i => (hM.eigenvectorBasis i : EuclideanSpace ℂ (Fin m))) '' (s : Set (Fin m)))) :
    quadForm M x = ∑ i ∈ s, hM.eigenvalues i * ‖inner ℂ (hM.eigenvectorBasis i) x‖ ^ 2 := by
  rw [quadForm, re_inner_toEuclideanLin_self_eq_sum hM x]
  refine (Finset.sum_subset (Finset.subset_univ s) ?_).symm
  intro j _ hj
  rw [inner_eq_zero_of_mem_span hM hj hx]
  simp

theorem norm_sq_eq_sum_on (hM : M.IsHermitian) {s : Finset (Fin m)}
    {x : EuclideanSpace ℂ (Fin m)}
    (hx : x ∈ Submodule.span ℂ
      ((fun i => (hM.eigenvectorBasis i : EuclideanSpace ℂ (Fin m))) '' (s : Set (Fin m)))) :
    ‖x‖ ^ 2 = ∑ i ∈ s, ‖inner ℂ (hM.eigenvectorBasis i) x‖ ^ 2 := by
  rw [norm_sq_eq_sum_eigenvectorBasis hM x]
  refine (Finset.sum_subset (Finset.subset_univ s) ?_).symm
  intro j _ hj
  rw [inner_eq_zero_of_mem_span hM hj hx]
  simp

theorem finrank_le_countLt_of_isNegSubspace (hM : M.IsHermitian) (t : ℝ)
    (W : Submodule ℂ (EuclideanSpace ℂ (Fin m))) (hW : IsNegSubspace M t W) :
    Module.finrank ℂ W ≤ (Finset.univ.filter (fun i => hM.eigenvalues i < t)).card := by
  set sc : Finset (Fin m) := Finset.univ.filter (fun i => ¬ hM.eigenvalues i < t) with hsc
  set P : Submodule ℂ (EuclideanSpace ℂ (Fin m)) := Submodule.span ℂ
    ((fun i => (hM.eigenvectorBasis i : EuclideanSpace ℂ (Fin m))) '' (sc : Set (Fin m))) with hP
  have hinf : W ⊓ P = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨hxW, hxP⟩ := Submodule.mem_inf.mp hx
    by_contra hx0
    have h1 : quadForm M x < t * ‖x‖ ^ 2 := hW x hxW hx0
    have h2 : quadForm M x
        = ∑ i ∈ sc, hM.eigenvalues i * ‖inner ℂ (hM.eigenvectorBasis i) x‖ ^ 2 :=
      quadForm_eq_sum_on hM hxP
    have h3 : ‖x‖ ^ 2 = ∑ i ∈ sc, ‖inner ℂ (hM.eigenvectorBasis i) x‖ ^ 2 :=
      norm_sq_eq_sum_on hM hxP
    have h4 : t * ‖x‖ ^ 2 ≤ quadForm M x := by
      rw [h2, h3, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      exact mul_le_mul_of_nonneg_right (not_lt.mp (Finset.mem_filter.mp hi).2) (by positivity)
    exact absurd h1 (not_lt.mpr h4)
  have hdim : Module.finrank ℂ (W ⊔ P : Submodule ℂ (EuclideanSpace ℂ (Fin m)))
      + Module.finrank ℂ (W ⊓ P : Submodule ℂ (EuclideanSpace ℂ (Fin m)))
      = Module.finrank ℂ W + Module.finrank ℂ P :=
    Submodule.finrank_sup_add_finrank_inf_eq W P
  have hPcard : Module.finrank ℂ P = sc.card := finrank_span_eigenvectorBasis_subset hM sc
  rw [hinf, finrank_bot, hPcard, Nat.add_zero] at hdim
  have hle : Module.finrank ℂ (W ⊔ P : Submodule ℂ (EuclideanSpace ℂ (Fin m))) ≤ m := by
    have h := Submodule.finrank_le (W ⊔ P)
    simpa using h
  have hcard : (Finset.univ.filter (fun i => hM.eigenvalues i < t)).card + sc.card = m := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m))) (fun i => hM.eigenvalues i < t)
    simpa [hsc] using h
  omega

theorem exists_isNegSubspace_finrank_eq_countLt (hM : M.IsHermitian) (t : ℝ) :
    ∃ W : Submodule ℂ (EuclideanSpace ℂ (Fin m)),
      Module.finrank ℂ W = (Finset.univ.filter (fun i => hM.eigenvalues i < t)).card
        ∧ IsNegSubspace M t W := by
  set s : Finset (Fin m) := Finset.univ.filter (fun i => hM.eigenvalues i < t) with hs
  refine ⟨Submodule.span ℂ
    ((fun i => (hM.eigenvectorBasis i : EuclideanSpace ℂ (Fin m))) '' (s : Set (Fin m))),
    finrank_span_eigenvectorBasis_subset hM s, ?_⟩
  intro x hx hx0
  have h2 : quadForm M x
      = ∑ i ∈ s, hM.eigenvalues i * ‖inner ℂ (hM.eigenvectorBasis i) x‖ ^ 2 :=
    quadForm_eq_sum_on hM hx
  have h3 : ‖x‖ ^ 2 = ∑ i ∈ s, ‖inner ℂ (hM.eigenvectorBasis i) x‖ ^ 2 :=
    norm_sq_eq_sum_on hM hx
  have hxpos : (0 : ℝ) < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx0) 2
  have hsumpos : (0 : ℝ) < ∑ i ∈ s, ‖inner ℂ (hM.eigenvectorBasis i) x‖ ^ 2 := h3 ▸ hxpos
  obtain ⟨i₀, hi₀, hc₀⟩ :
      ∃ i ∈ s, (0 : ℝ) < ‖inner ℂ (hM.eigenvectorBasis i) x‖ ^ 2 := by
    by_contra hcon
    have hz : ∑ i ∈ s, ‖inner ℂ (hM.eigenvectorBasis i) x‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi => by
        by_contra hne
        exact hcon ⟨i, hi, lt_of_le_of_ne (by positivity) (Ne.symm hne)⟩
    exact absurd hz (ne_of_gt hsumpos)
  rw [h2, h3, Finset.mul_sum]
  refine Finset.sum_lt_sum (fun i hi => ?_) ⟨i₀, hi₀, ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_of_lt (Finset.mem_filter.mp hi).2) (by positivity)
  · exact mul_lt_mul_of_pos_right (Finset.mem_filter.mp hi₀).2 hc₀

theorem quadForm_padLin (k : ℕ) (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (x : EuclideanSpace ℂ (Fin k)) :
    quadForm A (padLin k x) = quadForm (A.submatrix Fin.castSucc Fin.castSucc) x := by
  unfold quadForm
  rw [inner_padLin_toEuclideanLin]

theorem isNegSubspace_map_padLin (k : ℕ) (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (t : ℝ)
    {W : Submodule ℂ (EuclideanSpace ℂ (Fin k))}
    (hW : IsNegSubspace (A.submatrix Fin.castSucc Fin.castSucc) t W) :
    IsNegSubspace A t (W.map (padLin k)) := by
  rintro y hy hy0
  obtain ⟨x, hxW, rfl⟩ := Submodule.mem_map.mp hy
  have hx0 : x ≠ 0 := fun h => hy0 (by rw [h]; simp)
  rw [quadForm_padLin, norm_padLin]
  exact hW x hxW hx0

theorem isNegSubspace_comap_padLin (k : ℕ) (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (t : ℝ)
    {V : Submodule ℂ (EuclideanSpace ℂ (Fin (k + 1)))} (hV : IsNegSubspace A t V) :
    IsNegSubspace (A.submatrix Fin.castSucc Fin.castSucc) t (V.comap (padLin k)) := by
  intro x hx hx0
  have hxV : padLin k x ∈ V := Submodule.mem_comap.mp hx
  have hxne : padLin k x ≠ 0 := fun h => hx0 (padLin_injective k (by simpa using h))
  have h := hV _ hxV hxne
  rwa [quadForm_padLin, norm_padLin] at h

theorem countLt_interlace_le {k : ℕ} {M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    (hM : M.IsHermitian) (t : ℝ) :
    (Finset.univ.filter (fun i => (hM.submatrix Fin.castSucc).eigenvalues i < t)).card
      ≤ (Finset.univ.filter (fun i => hM.eigenvalues i < t)).card := by
  obtain ⟨W, hWdim, hWneg⟩ :=
    exists_isNegSubspace_finrank_eq_countLt (hM.submatrix Fin.castSucc) t
  have h1 : Module.finrank ℂ ↥(W.map (padLin k)) = Module.finrank ℂ ↥W :=
    finrank_map_padLin k W
  have h2 : Module.finrank ℂ ↥(W.map (padLin k))
      ≤ (Finset.univ.filter (fun i => hM.eigenvalues i < t)).card :=
    finrank_le_countLt_of_isNegSubspace hM t _ (isNegSubspace_map_padLin k M t hWneg)
  omega

theorem countLt_interlace_le_succ {k : ℕ} {M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    (hM : M.IsHermitian) (t : ℝ) :
    (Finset.univ.filter (fun i => hM.eigenvalues i < t)).card
      ≤ (Finset.univ.filter (fun i => (hM.submatrix Fin.castSucc).eigenvalues i < t)).card + 1 := by
  obtain ⟨W, hWdim, hWneg⟩ := exists_isNegSubspace_finrank_eq_countLt hM t
  set V : Submodule ℂ (EuclideanSpace ℂ (Fin (k + 1))) := W ⊓ LinearMap.ker (lastCoord k) with hVdef
  have hVlast : ∀ y ∈ V, y (Fin.last k) = 0 := by
    intro y hy
    have hy2 : y ∈ LinearMap.ker (lastCoord k) := (Submodule.mem_inf.mp hy).2
    simpa [LinearMap.mem_ker] using hy2
  have hVneg : IsNegSubspace M t V := fun y hy hy0 => hWneg y (Submodule.mem_inf.mp hy).1 hy0
  have h1 : Module.finrank ℂ ↥W ≤ Module.finrank ℂ ↥V + 1 := finrank_inf_ker_last k W
  have h2 : Module.finrank ℂ ↥(V.comap (padLin k)) = Module.finrank ℂ ↥V :=
    finrank_comap_padLin k V hVlast
  have h3 : Module.finrank ℂ ↥(V.comap (padLin k))
      ≤ (Finset.univ.filter (fun i => (hM.submatrix Fin.castSucc).eigenvalues i < t)).card :=
    finrank_le_countLt_of_isNegSubspace (hM.submatrix Fin.castSucc) t _
      (isNegSubspace_comap_padLin k M t hVneg)
  omega

theorem countLt_interlace {k : ℕ} {M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    (hM : M.IsHermitian) (t : ℝ) :
    (Finset.univ.filter (fun i => (hM.submatrix Fin.castSucc).eigenvalues i < t)).card
        ≤ (Finset.univ.filter (fun i => hM.eigenvalues i < t)).card
    ∧ (Finset.univ.filter (fun i => hM.eigenvalues i < t)).card
        ≤ (Finset.univ.filter (fun i => (hM.submatrix Fin.castSucc).eigenvalues i < t)).card + 1 :=
  ⟨countLt_interlace_le hM t, countLt_interlace_le_succ hM t⟩

theorem countLt_interlace_eq_or_eq_succ {k : ℕ} {M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    (hM : M.IsHermitian) (t : ℝ) :
    (Finset.univ.filter (fun i => hM.eigenvalues i < t)).card
        = (Finset.univ.filter (fun i => (hM.submatrix Fin.castSucc).eigenvalues i < t)).card
    ∨ (Finset.univ.filter (fun i => hM.eigenvalues i < t)).card
        = (Finset.univ.filter (fun i => (hM.submatrix Fin.castSucc).eigenvalues i < t)).card + 1 := by
  have h := countLt_interlace hM t
  omega

theorem countLt_interlace_sub_le_one {k : ℕ} {M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    (hM : M.IsHermitian) (t : ℝ) :
    (Finset.univ.filter (fun i => hM.eigenvalues i < t)).card
      - (Finset.univ.filter (fun i => (hM.submatrix Fin.castSucc).eigenvalues i < t)).card ≤ 1 := by
  have h := countLt_interlace hM t
  omega

theorem countLt_interlace_gap_one_attained (A : Matrix (Fin 1) (Fin 1) ℂ) (hA : A.IsHermitian) :
    (Finset.univ.filter (fun i => hA.eigenvalues i < hA.eigenvalues 0 + 1)).card = 1
    ∧ (Finset.univ.filter
        (fun i => (hA.submatrix Fin.castSucc).eigenvalues i < hA.eigenvalues 0 + 1)).card = 0 := by
  constructor
  · rw [Finset.filter_true_of_mem (fun i _ => by fin_cases i; exact lt_add_one _)]
    simp
  · simp

theorem countLt_interlace_gap_zero_attained (A : Matrix (Fin 1) (Fin 1) ℂ) (hA : A.IsHermitian) :
    (Finset.univ.filter (fun i => hA.eigenvalues i < hA.eigenvalues 0)).card = 0
    ∧ (Finset.univ.filter
        (fun i => (hA.submatrix Fin.castSucc).eigenvalues i < hA.eigenvalues 0)).card = 0 := by
  constructor
  · rw [Finset.filter_false_of_mem (fun i _ => by fin_cases i; exact lt_irrefl _)]
    simp
  · simp

theorem countLt_interlace_le_one (t : ℝ) :
    (Finset.univ.filter (fun i =>
        ((Matrix.isHermitian_one : (1 : Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℂ).IsHermitian).submatrix
          Fin.castSucc).eigenvalues i < t)).card
      ≤ (Finset.univ.filter (fun i =>
        (Matrix.isHermitian_one : (1 : Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℂ).IsHermitian).eigenvalues
          i < t)).card :=
  countLt_interlace_le _ t

theorem eigenvalues_of_eq_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (h : A = 1) (i : n) : hA.eigenvalues i = 1 := by
  subst h
  have hs := hA.spectrum_real_eq_range_eigenvalues
  rw [spectrum.one_eq] at hs
  have hmem : hA.eigenvalues i ∈ Set.range hA.eigenvalues := ⟨i, rfl⟩
  rw [← hs] at hmem
  simpa using hmem

theorem submatrix_one_castSucc (k : ℕ) :
    (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ).submatrix Fin.castSucc Fin.castSucc
      = (1 : Matrix (Fin k) (Fin k) ℂ) :=
  Matrix.submatrix_one Fin.castSucc (Fin.castSucc_injective k)

theorem parent_count_two :
    ((Finset.univ : Finset (Fin (1 + 1))).filter
      (fun i => (Matrix.isHermitian_one (α := ℂ) (n := Fin (1 + 1))).eigenvalues i < (2 : ℝ))).card
      = 2 := by
  rw [Finset.filter_true_of_mem (fun i _ => by
    rw [eigenvalues_of_eq_one _ rfl i]; norm_num)]
  simp

theorem sub_count_one :
    ((Finset.univ : Finset (Fin 1)).filter
      (fun i => ((Matrix.isHermitian_one (α := ℂ) (n := Fin (1 + 1))).submatrix
        Fin.castSucc).eigenvalues i < (2 : ℝ))).card = 1 := by
  rw [Finset.filter_true_of_mem (fun i _ => by
    rw [eigenvalues_of_eq_one _ (submatrix_one_castSucc 1) i]; norm_num)]
  simp

theorem decisive_instantiation : (1 : ℕ) ≤ 2 ∧ (2 : ℕ) ≤ 1 + 1 := by
  have h := countLt_interlace
    (M := (1 : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ)) Matrix.isHermitian_one 2
  rwa [parent_count_two, sub_count_one] at h

theorem decisive_instantiation_gap_zero : (0 : ℕ) ≤ 0 ∧ (0 : ℕ) ≤ 0 + 1 := by
  have h := countLt_interlace
    (M := (1 : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ)) Matrix.isHermitian_one 0
  have hp : ((Finset.univ : Finset (Fin (1 + 1))).filter
      (fun i => (Matrix.isHermitian_one (α := ℂ) (n := Fin (1 + 1))).eigenvalues i < (0 : ℝ))).card
      = 0 := by
    rw [Finset.filter_false_of_mem (fun i _ => by
      rw [eigenvalues_of_eq_one _ rfl i]; norm_num)]
    simp
  have hs : ((Finset.univ : Finset (Fin 1)).filter
      (fun i => ((Matrix.isHermitian_one (α := ℂ) (n := Fin (1 + 1))).submatrix
        Fin.castSucc).eigenvalues i < (0 : ℝ))).card = 0 := by
    rw [Finset.filter_false_of_mem (fun i _ => by
      rw [eigenvalues_of_eq_one _ (submatrix_one_castSucc 1) i]; norm_num)]
    simp
  rwa [hp, hs] at h

theorem exists_gap {a : ℕ} (e : Fin a → ℝ) (t : ℝ) :
    ∃ δ > 0, ∀ i, e i < t + δ ↔ e i ≤ t := by
  classical
  by_cases hne : (Finset.univ.filter (fun i => t < e i) : Finset (Fin a)).Nonempty
  · have hpos : 0 < (Finset.univ.filter (fun i => t < e i) : Finset (Fin a)).inf'
        hne (fun i => e i - t) := by
      rw [Finset.lt_inf'_iff]
      intro i hi
      have hti : t < e i := by
        simpa using (Finset.mem_filter.mp hi).2
      linarith
    refine ⟨_, hpos, fun i => ?_⟩
    constructor
    · intro hlt
      by_contra hge
      rw [not_le] at hge
      have hiS : i ∈ (Finset.univ.filter (fun i => t < e i) : Finset (Fin a)) := by
        simp [hge]
      have hle := Finset.inf'_le (f := fun i => e i - t) hiS
      linarith
    · intro hle
      linarith
  · refine ⟨1, one_pos, fun i => ?_⟩
    have hi : ¬ (t < e i) := by
      intro h
      exact hne ⟨i, by simp [h]⟩
    constructor
    · intro _; exact not_lt.mp hi
    · intro _; have := not_lt.mp hi; linarith

theorem exists_gap₂ {a b : ℕ} (e₁ : Fin a → ℝ) (e₂ : Fin b → ℝ) (t : ℝ) :
    ∃ δ > 0, (∀ i, e₁ i < t + δ ↔ e₁ i ≤ t) ∧ (∀ j, e₂ j < t + δ ↔ e₂ j ≤ t) := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_gap e₁ t
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_gap e₂ t
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_, ?_⟩
  · intro i
    constructor
    · intro h
      exact (h₁ i).mp (lt_of_lt_of_le h (by simp))
    · intro h
      have : (0:ℝ) < min δ₁ δ₂ := lt_min hδ₁ hδ₂
      linarith
  · intro j
    constructor
    · intro h
      exact (h₂ j).mp (lt_of_lt_of_le h (by simp))
    · intro h
      have : (0:ℝ) < min δ₁ δ₂ := lt_min hδ₁ hδ₂
      linarith

theorem card_filter_lt_add_one_le_of_mem {b : ℕ} (e₂ : Fin b → ℝ) (t δ : ℝ)
    (hδ : 0 < δ) {j : Fin b} (hj : e₂ j = t) :
    (Finset.univ.filter (fun k => e₂ k < t)).card + 1 ≤
      (Finset.univ.filter (fun k => e₂ k < t + δ)).card := by
  classical
  have hnotmem : j ∉ (Finset.univ.filter (fun k => e₂ k < t) : Finset (Fin b)) := by
    simp [hj]
  have hsub : insert j (Finset.univ.filter (fun k => e₂ k < t) : Finset (Fin b)) ⊆
      (Finset.univ.filter (fun k => e₂ k < t + δ) : Finset (Fin b)) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hj]
      linarith
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      linarith
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_insert_of_notMem hnotmem] at hcard

theorem countLt_eq_of_interlace_of_mem {a b : ℕ} (e₁ : Fin a → ℝ) (e₂ : Fin b → ℝ)
    (hinter : ∀ s : ℝ,
       (Finset.univ.filter (fun i => e₁ i < s)).card
         ≤ (Finset.univ.filter (fun j => e₂ j < s)).card
     ∧ (Finset.univ.filter (fun j => e₂ j < s)).card
         ≤ (Finset.univ.filter (fun i => e₁ i < s)).card + 1)
    (t : ℝ) (h₂ : ∃ j, e₂ j = t) (h₁ : ∀ i, e₁ i ≠ t) :
    (Finset.univ.filter (fun j => e₂ j < t)).card
      = (Finset.univ.filter (fun i => e₁ i < t)).card := by
  classical
  obtain ⟨δ, hδ, hg₁, _hg₂⟩ := exists_gap₂ e₁ e₂ t
  obtain ⟨j, hj⟩ := h₂
  have hA : (Finset.univ.filter (fun i => e₁ i < t + δ) : Finset (Fin a))
      = (Finset.univ.filter (fun i => e₁ i < t) : Finset (Fin a)) := by
    refine Finset.filter_congr ?_
    intro i _
    constructor
    · intro h
      exact lt_of_le_of_ne ((hg₁ i).mp h) (h₁ i)
    · intro h; linarith
  have hA' : (Finset.univ.filter (fun i => e₁ i < t + δ) : Finset (Fin a)).card
      = (Finset.univ.filter (fun i => e₁ i < t) : Finset (Fin a)).card :=
    congrArg Finset.card hA
  have hB := card_filter_lt_add_one_le_of_mem e₂ t δ hδ hj
  have hUp := (hinter (t + δ)).2
  have hLo := (hinter t).1
  omega

section Checks

example : ∃ δ > 0, ∀ i : Fin 3, ![(0:ℝ), 1, 2] i < (1:ℝ) + δ ↔ ![(0:ℝ), 1, 2] i ≤ 1 :=
  exists_gap _ _

private lemma check_count_one (s : ℝ) :
    (Finset.univ.filter (fun i : Fin 1 => ![(0:ℝ)] i < s)).card
      = if (0:ℝ) < s then 1 else 0 := by
  rw [Finset.card_filter, Fin.sum_univ_one]
  simp

private lemma check_count_two (s : ℝ) :
    (Finset.univ.filter (fun j : Fin 2 => ![(0:ℝ), 1] j < s)).card
      = (if (0:ℝ) < s then 1 else 0) + (if (1:ℝ) < s then 1 else 0) := by
  rw [Finset.card_filter, Fin.sum_univ_two]
  simp <;> rfl

example : (Finset.univ.filter (fun j : Fin 2 => ![(0:ℝ), 1] j < 1)).card = 1 := by
  rw [check_count_two]; norm_num

example :
    (Finset.univ.filter (fun j : Fin 2 => ![(0:ℝ), 1] j < 1)).card
      = (Finset.univ.filter (fun i : Fin 1 => ![(0:ℝ)] i < 1)).card := by
  refine countLt_eq_of_interlace_of_mem _ _ ?_ 1 ⟨1, by norm_num⟩ ?_
  · intro s
    rw [check_count_one, check_count_two]
    constructor <;> split_ifs <;> omega
  · intro i
    fin_cases i
    norm_num

example := @exists_gap
example := @exists_gap₂
example := @card_filter_lt_add_one_le_of_mem
example := @countLt_eq_of_interlace_of_mem

end Checks

end Hermitian

end PhysProof

assert_no_sorry PhysProof.Hermitian.countLt_interlace
assert_no_sorry PhysProof.Hermitian.countLt_interlace_le
assert_no_sorry PhysProof.Hermitian.countLt_interlace_le_succ
assert_no_sorry PhysProof.Hermitian.finrank_le_countLt_of_isNegSubspace
assert_no_sorry PhysProof.Hermitian.exists_isNegSubspace_finrank_eq_countLt

assert_pure_kernel PhysProof.Hermitian.countLt_interlace
assert_pure_kernel PhysProof.Hermitian.countLt_interlace_le
assert_pure_kernel PhysProof.Hermitian.countLt_interlace_le_succ
assert_pure_kernel PhysProof.Hermitian.finrank_le_countLt_of_isNegSubspace
assert_pure_kernel PhysProof.Hermitian.exists_isNegSubspace_finrank_eq_countLt

assert_no_sorry PhysProof.Hermitian.exists_gap
assert_no_sorry PhysProof.Hermitian.countLt_eq_of_interlace_of_mem
assert_pure_kernel PhysProof.Hermitian.exists_gap
assert_pure_kernel PhysProof.Hermitian.countLt_eq_of_interlace_of_mem

assert_no_sorry PhysProof.Hermitian.countLt_interlace_gap_one_attained
assert_no_sorry PhysProof.Hermitian.countLt_interlace_gap_zero_attained
assert_pure_kernel PhysProof.Hermitian.countLt_interlace_gap_one_attained
assert_pure_kernel PhysProof.Hermitian.countLt_interlace_gap_zero_attained

assert_no_sorry PhysProof.Hermitian.decisive_instantiation
assert_no_sorry PhysProof.Hermitian.decisive_instantiation_gap_zero
assert_pure_kernel PhysProof.Hermitian.decisive_instantiation
assert_pure_kernel PhysProof.Hermitian.decisive_instantiation_gap_zero
