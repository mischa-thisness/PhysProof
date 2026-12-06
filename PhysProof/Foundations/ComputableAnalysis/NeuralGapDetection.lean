import PhysProof.Foundations.ComputableAnalysis.NeuralApproximation
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Neural Gap Detection Bridge — Unconditional construction of a ReLU MLP approximating the spectral gap on bounded Hermitian matrices. -/

namespace PhysProof

namespace WeylPerturbation

open Matrix Finset

variable {n : ℕ}

noncomputable def qf (A : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  inner ℝ x (Matrix.toEuclideanLin A x)

theorem toEuclideanLin_eigenvectorBasis {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (i : Fin n) :
    Matrix.toEuclideanLin A (hA.eigenvectorBasis i)
      = hA.eigenvalues i • hA.eigenvectorBasis i := by
  rw [Matrix.toLpLin_apply, hA.mulVec_eigenvectorBasis i]
  apply WithLp.ofLp_injective
  ext j
  simp

theorem inner_eigenvectorBasis_toEuclideanLin {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    inner ℝ (hA.eigenvectorBasis i) (Matrix.toEuclideanLin A x)
      = hA.eigenvalues i * inner ℝ (hA.eigenvectorBasis i) x := by
  have hsym : (Matrix.toEuclideanLin A).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  rw [← hsym (hA.eigenvectorBasis i) x, toEuclideanLin_eigenvectorBasis hA i,
    real_inner_smul_left]

theorem qf_eq_sum {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (x : EuclideanSpace ℝ (Fin n)) :
    qf A x = ∑ i, hA.eigenvalues i * (inner ℝ (hA.eigenvectorBasis i) x) ^ 2 := by
  unfold qf
  have h := hA.eigenvectorBasis.sum_inner_mul_inner x (Matrix.toEuclideanLin A x)
  have h' : ∀ i, inner ℝ x (hA.eigenvectorBasis i)
      * inner ℝ (hA.eigenvectorBasis i) (Matrix.toEuclideanLin A x)
      = hA.eigenvalues i * (inner ℝ (hA.eigenvectorBasis i) x) ^ 2 := by
    intro i
    rw [inner_eigenvectorBasis_toEuclideanLin hA x i,
      real_inner_comm (hA.eigenvectorBasis i) x]
    ring
  rw [← Finset.sum_congr rfl (fun i _ => h' i)]
  exact h.symm

theorem norm_sq_eq_sum {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = ∑ i, (inner ℝ (hA.eigenvectorBasis i) x) ^ 2 := by
  have h := hA.eigenvectorBasis.sum_sq_norm_inner_right x
  simp only [Real.norm_eq_abs, sq_abs] at h
  exact h.symm

noncomputable def espan {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (s : Finset (Fin n)) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ
    ((fun i => (hA.eigenvectorBasis i : EuclideanSpace ℝ (Fin n))) '' (s : Set (Fin n)))

theorem finrank_espan {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (s : Finset (Fin n)) :
    Module.finrank ℝ (espan hA s) = s.card := by
  have hli : LinearIndependent ℝ
      (fun i : ((s : Set (Fin n))) =>
        (hA.eigenvectorBasis (i : Fin n) : EuclideanSpace ℝ (Fin n))) :=
    (hA.eigenvectorBasis.orthonormal.comp (Subtype.val) Subtype.val_injective).linearIndependent
  have hr : ((fun i => (hA.eigenvectorBasis i : EuclideanSpace ℝ (Fin n))) '' (s : Set (Fin n)))
      = Set.range (fun i : ((s : Set (Fin n))) =>
        (hA.eigenvectorBasis (i : Fin n) : EuclideanSpace ℝ (Fin n))) :=
    Set.image_eq_range _ _
  unfold espan
  rw [hr, finrank_span_eq_card hli]
  simp

theorem inner_eq_zero_of_mem_espan {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {s : Finset (Fin n)} {j : Fin n} (hj : j ∉ s) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ espan hA s) :
    inner ℝ (hA.eigenvectorBasis j) x = 0 := by
  have hle : espan hA s
      ≤ LinearMap.ker ((innerSL ℝ (hA.eigenvectorBasis j)) : _ →L[ℝ] ℝ).toLinearMap := by
    unfold espan
    rw [Submodule.span_le]
    rintro y ⟨i, hi, rfl⟩
    have hne : j ≠ i := by rintro rfl; exact hj (by simpa using hi)
    simpa using hA.eigenvectorBasis.inner_eq_zero hne
  simpa using hle hx

theorem qf_eq_sum_on {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {s : Finset (Fin n)} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ espan hA s) :
    qf A x = ∑ i ∈ s, hA.eigenvalues i * (inner ℝ (hA.eigenvectorBasis i) x) ^ 2 := by
  rw [qf_eq_sum hA x]
  refine (Finset.sum_subset (Finset.subset_univ s) ?_).symm
  intro j _ hj
  rw [inner_eq_zero_of_mem_espan hA hj hx]
  simp

theorem norm_sq_eq_sum_on {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {s : Finset (Fin n)} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ espan hA s) :
    ‖x‖ ^ 2 = ∑ i ∈ s, (inner ℝ (hA.eigenvectorBasis i) x) ^ 2 := by
  rw [norm_sq_eq_sum hA x]
  refine (Finset.sum_subset (Finset.subset_univ s) ?_).symm
  intro j _ hj
  rw [inner_eq_zero_of_mem_espan hA hj hx]
  simp

def IsNeg (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ W, x ≠ 0 → qf A x < t * ‖x‖ ^ 2

theorem finrank_le_count_of_isNeg {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (t : ℝ) (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hW : IsNeg A t W) :
    Module.finrank ℝ W ≤ (Finset.univ.filter (fun i => hA.eigenvalues i < t)).card := by
  set sc : Finset (Fin n) := Finset.univ.filter (fun i => ¬ hA.eigenvalues i < t) with hsc
  set P := espan hA sc with hP
  have hinf : W ⊓ P = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨hxW, hxP⟩ := Submodule.mem_inf.mp hx
    by_contra hx0
    have h1 : qf A x < t * ‖x‖ ^ 2 := hW x hxW hx0
    have h2 := qf_eq_sum_on hA hxP
    have h3 := norm_sq_eq_sum_on hA hxP
    have h4 : t * ‖x‖ ^ 2 ≤ qf A x := by
      rw [h2, h3, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      exact mul_le_mul_of_nonneg_right (not_lt.mp (Finset.mem_filter.mp hi).2) (by positivity)
    exact absurd h1 (not_lt.mpr h4)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq W P
  have hPcard : Module.finrank ℝ P = sc.card := finrank_espan hA sc
  rw [hinf, finrank_bot, hPcard, Nat.add_zero] at hdim
  have hle : Module.finrank ℝ (W ⊔ P : Submodule ℝ (EuclideanSpace ℝ (Fin n))) ≤ n := by
    have h := Submodule.finrank_le (W ⊔ P)
    simpa using h
  have hcard : (Finset.univ.filter (fun i => hA.eigenvalues i < t)).card + sc.card = n := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (fun i => hA.eigenvalues i < t)
    simpa [hsc] using h
  omega

theorem exists_isNeg_finrank_eq_count {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (t : ℝ) :
    ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      Module.finrank ℝ W = (Finset.univ.filter (fun i => hA.eigenvalues i < t)).card
        ∧ IsNeg A t W := by
  set s : Finset (Fin n) := Finset.univ.filter (fun i => hA.eigenvalues i < t) with hs
  refine ⟨espan hA s, finrank_espan hA s, ?_⟩
  intro x hx hx0
  have h2 := qf_eq_sum_on hA hx
  have h3 := norm_sq_eq_sum_on hA hx
  have hxpos : (0 : ℝ) < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx0) 2
  have hsumpos : (0 : ℝ) < ∑ i ∈ s, (inner ℝ (hA.eigenvectorBasis i) x) ^ 2 := h3 ▸ hxpos
  obtain ⟨i₀, hi₀, hc₀⟩ :
      ∃ i ∈ s, (0 : ℝ) < (inner ℝ (hA.eigenvectorBasis i) x) ^ 2 := by
    by_contra hcon
    have hz : ∑ i ∈ s, (inner ℝ (hA.eigenvectorBasis i) x) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi => by
        by_contra hne
        exact hcon ⟨i, hi, lt_of_le_of_ne (by positivity) (Ne.symm hne)⟩
    exact absurd hz (ne_of_gt hsumpos)
  rw [h2, h3, Finset.mul_sum]
  refine Finset.sum_lt_sum (fun i hi => ?_) ⟨i₀, hi₀, ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_of_lt (Finset.mem_filter.mp hi).2) (by positivity)
  · exact mul_lt_mul_of_pos_right (Finset.mem_filter.mp hi₀).2 hc₀

theorem count_le_count {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (δ t : ℝ) (h : ∀ x, qf B x ≤ qf A x + δ * ‖x‖ ^ 2) :
    (Finset.univ.filter (fun i => hA.eigenvalues i < t)).card
      ≤ (Finset.univ.filter (fun i => hB.eigenvalues i < t + δ)).card := by
  obtain ⟨W, hWdim, hWneg⟩ := exists_isNeg_finrank_eq_count hA t
  rw [← hWdim]
  apply finrank_le_count_of_isNeg hB (t + δ) W
  intro x hx hx0
  have h1 := hWneg x hx hx0
  have h2 := h x
  rw [add_mul]
  linarith

theorem count_eq_count₀ {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (t : ℝ) :
    (Finset.univ.filter (fun i : Fin n => hA.eigenvalues i < t)).card
      = (Finset.univ.filter
          (fun j : Fin (Fintype.card (Fin n)) => hA.eigenvalues₀ j < t)).card := by
  refine Finset.card_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm ?_
  intro i
  simp only [Finset.mem_filter_univ, Matrix.IsHermitian.eigenvalues]
  exact Finset.mem_filter_univ i

theorem antitone_lt_iff {m : ℕ} (α : Fin m → ℝ) (hα : Antitone α) (k : Fin m) (t : ℝ) :
    α k < t ↔ m - k ≤ (Finset.univ.filter (fun i => α i < t)).card := by
  constructor
  · intro hk
    have hsub : Finset.Ici k ⊆ Finset.univ.filter (fun i => α i < t) := by
      intro i hi
      simp only [Finset.mem_Ici] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact lt_of_le_of_lt (hα hi) hk
    have := Finset.card_le_card hsub
    simpa using this
  · intro hc
    by_contra hk
    push Not at hk
    have hsub : Finset.univ.filter (fun i => α i < t) ⊆ Finset.Ioi k := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_Ioi]
      by_contra hik
      push Not at hik
      have := hα hik
      linarith
    have h1 := Finset.card_le_card hsub
    simp only [Fin.card_Ioi] at h1
    have hkm : (k : ℕ) < m := k.2
    omega

theorem eigenvalues₀_le {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (δ : ℝ) (h : ∀ x, qf B x ≤ qf A x + δ * ‖x‖ ^ 2)
    (k : Fin (Fintype.card (Fin n))) :
    hB.eigenvalues₀ k ≤ hA.eigenvalues₀ k + δ := by
  by_contra hlt
  push Not at hlt
  set t := hB.eigenvalues₀ k - δ with ht
  have hAk : hA.eigenvalues₀ k < t := by rw [ht]; linarith
  have h1 := (antitone_lt_iff _ hA.eigenvalues₀_antitone k t).mp hAk
  have h2 := count_le_count hA hB δ t h
  rw [count_eq_count₀ hA, count_eq_count₀ hB] at h2
  have h3 : Fintype.card (Fin n) - (k : ℕ) ≤ (Finset.univ.filter
      (fun j : Fin (Fintype.card (Fin n)) => hB.eigenvalues₀ j < t + δ)).card := le_trans h1 h2
  have h4 := (antitone_lt_iff _ hB.eigenvalues₀_antitone k (t + δ)).mpr h3
  rw [ht] at h4
  linarith

theorem qf_sub_le (A B : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    qf B x ≤ qf A x + ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (B - A)‖ * ‖x‖ ^ 2 := by
  have hdiff : qf B x - qf A x
      = inner ℝ x (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (B - A) x) := by
    unfold qf
    rw [map_sub, ContinuousLinearMap.sub_apply, inner_sub_right]
    rfl
  have h1 : inner ℝ x (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (B - A) x)
      ≤ ‖x‖ * ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (B - A) x‖ :=
    real_inner_le_norm _ _
  have h2 := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (B - A)).le_opNorm x
  have h3 : ‖x‖ * ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (B - A) x‖
      ≤ ‖x‖ * (‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (B - A)‖ * ‖x‖) :=
    mul_le_mul_of_nonneg_left h2 (norm_nonneg x)
  nlinarith [hdiff, h1, h3]

theorem weyl {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (k : Fin (Fintype.card (Fin n))) :
    |hB.eigenvalues₀ k - hA.eigenvalues₀ k|
      ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (B - A)‖ := by
  have hBA := eigenvalues₀_le hA hB _ (qf_sub_le A B) k
  have hAB := eigenvalues₀_le hB hA _ (qf_sub_le B A) k
  have hsym : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (A - B)‖
      = ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (B - A)‖ := by
    rw [← neg_sub B A, map_neg, norm_neg]
  rw [hsym] at hAB
  rw [abs_le]
  constructor <;> linarith

theorem continuous_toEuclideanCLM :
    Continuous (fun M : Matrix (Fin n) (Fin n) ℝ =>
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M) := by
  let L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    { toFun := fun M => Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M
      map_add' := fun M N => map_add _ M N
      map_smul' := fun c M => map_smul _ c M }
  exact L.continuous_of_finiteDimensional

end WeylPerturbation

theorem hermitian_eigenvalues₀_continuous (n : ℕ)
    (k : Fin (Fintype.card (Fin n))) :
    Continuous (fun (p : { H : Matrix (Fin n) (Fin n) ℝ // H.IsHermitian }) =>
      p.2.eigenvalues₀ k) := by
  rw [Metric.continuous_iff']
  intro p ε hε
  have hg : Continuous (fun q : { H : Matrix (Fin n) (Fin n) ℝ // H.IsHermitian } =>
      ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (q.1 - p.1)‖) :=
    (WeylPerturbation.continuous_toEuclideanCLM.comp
      (continuous_subtype_val.sub continuous_const)).norm
  have hev : ∀ᶠ q in nhds p,
      ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (q.1 - p.1)‖ < ε := by
    have ht := hg.tendsto p
    have h0 : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (p.1 - p.1)‖ = 0 := by
      rw [sub_self, map_zero, norm_zero]
    rw [h0] at ht
    exact ht.eventually (gt_mem_nhds hε)
  filter_upwards [hev] with q hq
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (WeylPerturbation.weyl p.2 q.2 k) hq

lemma iInf_sphere_eq_iInf_nonzero_rayleigh
    {n : ℕ} (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    ⨅ x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1), T.rayleighQuotient x.val =
      ⨅ x : { x : EuclideanSpace ℝ (Fin n) // x ≠ 0 }, T.rayleighQuotient x.val :=
  (ContinuousLinearMap.iInf_rayleigh_eq_iInf_rayleigh_sphere T (one_pos)).symm

lemma continuous_iInf_sphere_of_jointly_continuous
    {α : Type*} [TopologicalSpace α] {n : ℕ}
    (f : α → EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : Continuous (Function.uncurry f)) (_hn : 0 < n) :
    Continuous (fun a => ⨅ x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      f a x.val) := by
  have hSphCompact : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_sphere _ _
  have h_eq :
      (fun a => ⨅ x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1), f a x.val)
        = (fun a => sInf (f a '' (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))) := by
    funext a
    rw [Set.image_eq_range]
    rfl
  rw [h_eq]
  exact IsCompact.continuous_sInf hSphCompact hf

lemma hermitian_eigenvalues₀_last_eq_iInf_rayleigh
    {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    hA.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩ =
      ⨅ x : { x : EuclideanSpace ℝ (Fin n) // x ≠ 0 },
        (LinearMap.toContinuousLinearMap
          (Matrix.toEuclideanLin A)).rayleighQuotient x.val := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  haveI : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    inferInstanceAs (Nontrivial (WithLp 2 (Fin n → ℝ)))
  set T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanLin A with hT_def
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) =
      Fintype.card (Fin n) := finrank_euclideanSpace
  set Tcl : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearMap.toContinuousLinearMap T with hTcl_def
  set μ : ℝ := ⨅ x : { x : EuclideanSpace ℝ (Fin n) // x ≠ 0 },
    Tcl.rayleighQuotient x.val with hμ_def
  have hRay : ∀ x : EuclideanSpace ℝ (Fin n),
      Tcl.rayleighQuotient x =
        (RCLike.re (inner ℝ (T x) x : ℝ) : ℝ) / ‖x‖ ^ 2 := by
    intro x
    rfl
  have hμ_eq :
      μ = ⨅ x : { x : EuclideanSpace ℝ (Fin n) // x ≠ 0 },
            (RCLike.re (inner ℝ (T x.val) x.val : ℝ) : ℝ) / ‖x.val‖ ^ 2 := by
    simp only [hμ_def, hRay]
  have hEig_μ : Module.End.HasEigenvalue T μ := by
    rw [hμ_eq]
    exact hT.hasEigenvalue_iInf_of_finiteDimensional
  obtain ⟨j, hj⟩ := hT.exists_eigenvalues_eq hfr hEig_μ
  have h_eigvals_eq : hA.eigenvalues₀ = hT.eigenvalues hfr := rfl
  have hBdd :
      BddBelow (Set.range (fun x : { x : EuclideanSpace ℝ (Fin n) // x ≠ 0 } =>
        Tcl.rayleighQuotient x.val)) := by
    refine ⟨-‖Tcl‖, ?_⟩
    rintro a ⟨x, rfl⟩
    have h := Tcl.rayleighQuotient_le_norm x.val
    have := abs_le.mp h
    linarith [this.1]
  have hj_real : hT.eigenvalues hfr j = μ := by
    have := hj
    exact_mod_cast hj
  refine le_antisymm ?_ ?_
  ·
    rw [h_eigvals_eq, ← hj_real]
    apply hA.eigenvalues₀_antitone
    have hj_lt : j.val < n := by
      have h1 : j.val < Fintype.card (Fin n) := j.isLt
      simpa [Fintype.card_fin] using h1
    change j.val ≤ n - 1
    omega
  ·
    let k : Fin (Fintype.card (Fin n)) :=
      ⟨n - 1, by rw [Fintype.card_fin]; omega⟩
    let e : EuclideanSpace ℝ (Fin n) := hT.eigenvectorBasis hfr k
    have he_norm : ‖e‖ = 1 := (hT.eigenvectorBasis hfr).orthonormal.1 k
    have he_ne : e ≠ 0 := by
      intro h
      have : ‖e‖ = 0 := by rw [h]; exact norm_zero
      rw [he_norm] at this
      norm_num at this
    have hTe : T e = (hT.eigenvalues hfr k : ℝ) • e :=
      hT.apply_eigenvectorBasis hfr k
    have hRay_e : Tcl.rayleighQuotient e = hT.eigenvalues hfr k := by
      change Tcl.reApplyInnerSelf e / ‖e‖ ^ 2 = _
      rw [ContinuousLinearMap.reApplyInnerSelf_apply]
      change (RCLike.re (inner ℝ (T e) e : ℝ) : ℝ) / ‖e‖ ^ 2 = _
      rw [hTe, inner_smul_left]
      simp [inner_self_eq_norm_sq, he_norm]
    have hμ_le : μ ≤ Tcl.rayleighQuotient e := by
      rw [hμ_def]
      exact ciInf_le hBdd ⟨e, he_ne⟩
    rw [h_eigvals_eq]
    calc μ ≤ Tcl.rayleighQuotient e := hμ_le
      _ = hT.eigenvalues hfr k := hRay_e

private lemma continuous_uncurry_unnormalized_rayleigh (n : ℕ) :
    Continuous (Function.uncurry
      (fun (p : { H : Matrix (Fin n) (Fin n) ℝ // H.IsHermitian })
           (x : EuclideanSpace ℝ (Fin n)) =>
        (RCLike.re (inner ℝ
          ((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin p.1)) x) x : ℝ) : ℝ))) := by
  have h_p1 : Continuous
      (fun pq : { H : Matrix (Fin n) (Fin n) ℝ // H.IsHermitian } ×
                EuclideanSpace ℝ (Fin n) =>
        pq.1.1) := by
    exact continuous_subtype_val.comp continuous_fst
  have h_x : Continuous
      (fun pq : { H : Matrix (Fin n) (Fin n) ℝ // H.IsHermitian } ×
                EuclideanSpace ℝ (Fin n) =>
        pq.2) := continuous_snd
  have h_ofLp : Continuous
      (fun pq : { H : Matrix (Fin n) (Fin n) ℝ // H.IsHermitian } ×
                EuclideanSpace ℝ (Fin n) =>
        WithLp.ofLp pq.2) := (PiLp.continuous_ofLp 2 _).comp h_x
  have h_mulVec : Continuous
      (fun pq : { H : Matrix (Fin n) (Fin n) ℝ // H.IsHermitian } ×
                EuclideanSpace ℝ (Fin n) =>
        Matrix.mulVec (pq.1.1) (WithLp.ofLp pq.2)) := h_p1.matrix_mulVec h_ofLp
  have h_toLp : Continuous
      (fun pq : { H : Matrix (Fin n) (Fin n) ℝ // H.IsHermitian } ×
                EuclideanSpace ℝ (Fin n) =>
        (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin pq.1.1)) pq.2) := by
    convert (PiLp.continuous_toLp 2 _).comp h_mulVec using 1
    funext pq
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Function.comp_apply]
  have h_inner : Continuous
      (fun pq : { H : Matrix (Fin n) (Fin n) ℝ // H.IsHermitian } ×
                EuclideanSpace ℝ (Fin n) =>
        (inner ℝ
          ((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin pq.1.1)) pq.2)
          pq.2 : ℝ)) := by
    exact continuous_inner.comp (h_toLp.prodMk h_x)
  exact (RCLike.continuous_re).comp h_inner

theorem hermitian_smallest_eigenvalue_continuous {n : ℕ} (hn : 1 ≤ n) :
    Continuous (fun (p : { H : Matrix (Fin n) (Fin n) ℝ // H.IsHermitian }) =>
      p.2.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩) := by
  set f :
    { H : Matrix (Fin n) (Fin n) ℝ // H.IsHermitian } →
      EuclideanSpace ℝ (Fin n) → ℝ :=
    fun p x => (RCLike.re (inner ℝ
      ((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin p.1)) x) x : ℝ) : ℝ)
    with hf_def
  have hf_cont : Continuous (Function.uncurry f) :=
    continuous_uncurry_unnormalized_rayleigh n
  have h_iInf_cont :
      Continuous (fun p =>
        ⨅ x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1), f p x.val) :=
    continuous_iInf_sphere_of_jointly_continuous f hf_cont (by omega)
  apply h_iInf_cont.congr
  intro p
  set Tcl : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin p.1) with hTcl_def
  have h_sphere_eq : ∀ x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      f p x.val = Tcl.rayleighQuotient x.val := by
    intro x
    have hx : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
    show (RCLike.re (inner ℝ (Tcl x.val) x.val : ℝ) : ℝ) =
      Tcl.reApplyInnerSelf x.val / ‖x.val‖ ^ 2
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, hx]
    ring
  have h_iInf_eq :
      (⨅ x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1), f p x.val) =
        ⨅ x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
          Tcl.rayleighQuotient x.val := by
    apply iInf_congr
    intro x
    exact h_sphere_eq x
  rw [h_iInf_eq]
  rw [iInf_sphere_eq_iInf_nonzero_rayleigh Tcl]
  rw [← hermitian_eigenvalues₀_last_eq_iInf_rayleigh hn p.1 p.2]

lemma iSup_sphere_eq_iSup_nonzero_rayleigh
    {n : ℕ} (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    ⨆ x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1), T.rayleighQuotient x.val =
      ⨆ x : { x : EuclideanSpace ℝ (Fin n) // x ≠ 0 }, T.rayleighQuotient x.val :=
  (ContinuousLinearMap.iSup_rayleigh_eq_iSup_rayleigh_sphere T (one_pos)).symm

lemma continuous_iSup_sphere_of_jointly_continuous
    {α : Type*} [TopologicalSpace α] {n : ℕ}
    (f : α → EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : Continuous (Function.uncurry f)) (_hn : 0 < n) :
    Continuous (fun a => ⨆ x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      f a x.val) := by
  have hSphCompact : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_sphere _ _
  have h_eq :
      (fun a => ⨆ x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1), f a x.val)
        = (fun a => sSup (f a '' (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))) := by
    funext a
    rw [Set.image_eq_range]
    rfl
  rw [h_eq]
  exact IsCompact.continuous_sSup hSphCompact hf

lemma hermitian_eigenvalues₀_first_eq_iSup_rayleigh
    {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    hA.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ =
      ⨆ x : { x : EuclideanSpace ℝ (Fin n) // x ≠ 0 },
        (LinearMap.toContinuousLinearMap
          (Matrix.toEuclideanLin A)).rayleighQuotient x.val := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  haveI : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    inferInstanceAs (Nontrivial (WithLp 2 (Fin n → ℝ)))
  set T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanLin A with hT_def
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) =
      Fintype.card (Fin n) := finrank_euclideanSpace
  set Tcl : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearMap.toContinuousLinearMap T with hTcl_def
  set μ : ℝ := ⨆ x : { x : EuclideanSpace ℝ (Fin n) // x ≠ 0 },
    Tcl.rayleighQuotient x.val with hμ_def
  have hRay : ∀ x : EuclideanSpace ℝ (Fin n),
      Tcl.rayleighQuotient x =
        (RCLike.re (inner ℝ (T x) x : ℝ) : ℝ) / ‖x‖ ^ 2 := by
    intro x
    rfl
  have hμ_eq :
      μ = ⨆ x : { x : EuclideanSpace ℝ (Fin n) // x ≠ 0 },
            (RCLike.re (inner ℝ (T x.val) x.val : ℝ) : ℝ) / ‖x.val‖ ^ 2 := by
    simp only [hμ_def, hRay]
  have hEig_μ : Module.End.HasEigenvalue T μ := by
    rw [hμ_eq]
    exact hT.hasEigenvalue_iSup_of_finiteDimensional
  obtain ⟨j, hj⟩ := hT.exists_eigenvalues_eq hfr hEig_μ
  have h_eigvals_eq : hA.eigenvalues₀ = hT.eigenvalues hfr := rfl
  have hBdd :
      BddAbove (Set.range (fun x : { x : EuclideanSpace ℝ (Fin n) // x ≠ 0 } =>
        Tcl.rayleighQuotient x.val)) := by
    refine ⟨‖Tcl‖, ?_⟩
    rintro a ⟨x, rfl⟩
    have h := Tcl.rayleighQuotient_le_norm x.val
    have := abs_le.mp h
    linarith [this.2]
  have hj_real : hT.eigenvalues hfr j = μ := by
    exact_mod_cast hj
  refine le_antisymm ?_ ?_
  ·
    let k : Fin (Fintype.card (Fin n)) :=
      ⟨0, by rw [Fintype.card_fin]; omega⟩
    let e : EuclideanSpace ℝ (Fin n) := hT.eigenvectorBasis hfr k
    have he_norm : ‖e‖ = 1 := (hT.eigenvectorBasis hfr).orthonormal.1 k
    have he_ne : e ≠ 0 := by
      intro h
      have : ‖e‖ = 0 := by rw [h]; exact norm_zero
      rw [he_norm] at this
      norm_num at this
    have hTe : T e = (hT.eigenvalues hfr k : ℝ) • e :=
      hT.apply_eigenvectorBasis hfr k
    have hRay_e : Tcl.rayleighQuotient e = hT.eigenvalues hfr k := by
      change Tcl.reApplyInnerSelf e / ‖e‖ ^ 2 = _
      rw [ContinuousLinearMap.reApplyInnerSelf_apply]
      change (RCLike.re (inner ℝ (T e) e : ℝ) : ℝ) / ‖e‖ ^ 2 = _
      rw [hTe, inner_smul_left]
      simp [inner_self_eq_norm_sq, he_norm]
    have hμ_ge : Tcl.rayleighQuotient e ≤ μ := by
      rw [hμ_def]
      exact le_ciSup hBdd ⟨e, he_ne⟩
    rw [h_eigvals_eq]
    calc hT.eigenvalues hfr k = Tcl.rayleighQuotient e := hRay_e.symm
      _ ≤ μ := hμ_ge
  ·
    rw [h_eigvals_eq, ← hj_real]
    apply hA.eigenvalues₀_antitone
    change (0 : ℕ) ≤ j.val
    exact Nat.zero_le _

theorem hermitian_largest_eigenvalue_continuous {n : ℕ} (hn : 1 ≤ n) :
    Continuous (fun (p : { H : Matrix (Fin n) (Fin n) ℝ // H.IsHermitian }) =>
      p.2.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩) := by
  set f :
    { H : Matrix (Fin n) (Fin n) ℝ // H.IsHermitian } →
      EuclideanSpace ℝ (Fin n) → ℝ :=
    fun p x => (RCLike.re (inner ℝ
      ((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin p.1)) x) x : ℝ) : ℝ)
    with hf_def
  have hf_cont : Continuous (Function.uncurry f) :=
    continuous_uncurry_unnormalized_rayleigh n
  have h_iSup_cont :
      Continuous (fun p =>
        ⨆ x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1), f p x.val) :=
    continuous_iSup_sphere_of_jointly_continuous f hf_cont (by omega)
  apply h_iSup_cont.congr
  intro p
  set Tcl : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin p.1) with hTcl_def
  have h_sphere_eq : ∀ x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      f p x.val = Tcl.rayleighQuotient x.val := by
    intro x
    have hx : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
    show (RCLike.re (inner ℝ (Tcl x.val) x.val : ℝ) : ℝ) =
      Tcl.reApplyInnerSelf x.val / ‖x.val‖ ^ 2
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, hx]
    ring
  have h_iSup_eq :
      (⨆ x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1), f p x.val) =
        ⨆ x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
          Tcl.rayleighQuotient x.val := by
    apply iSup_congr
    intro x
    exact h_sphere_eq x
  rw [h_iSup_eq]
  rw [iSup_sphere_eq_iSup_nonzero_rayleigh Tcl]
  rw [← hermitian_eigenvalues₀_first_eq_iSup_rayleigh hn p.1 p.2]

lemma trace_eq_sum_eigenvalues₀ {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    A.trace = ∑ i : Fin (Fintype.card (Fin n)), hA.eigenvalues₀ i := by
  rw [hA.trace_eq_sum_eigenvalues]
  set e : Fin n ≃ Fin (Fintype.card (Fin n)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin _)).symm with he_def
  symm
  refine (Fintype.sum_equiv e _ _ ?_).symm
  intro i
  show hA.eigenvalues₀ ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i) =
       hA.eigenvalues i
  rfl

private lemma continuous_trace_hermitian_subtype (n : ℕ) :
    Continuous (fun (p : { H : Matrix (Fin n) (Fin n) ℝ // H.IsHermitian }) =>
      p.1.trace) :=
  Continuous.matrix_trace continuous_subtype_val

theorem hermitian_eigenvalues₀_continuous_n3_middle :
    Continuous (fun (p : { H : Matrix (Fin 3) (Fin 3) ℝ // H.IsHermitian }) =>
      p.2.eigenvalues₀ ⟨1, by rw [Fintype.card_fin]; omega⟩) := by
  have h_trace : Continuous
      (fun (p : { H : Matrix (Fin 3) (Fin 3) ℝ // H.IsHermitian }) =>
        p.1.trace) :=
    continuous_trace_hermitian_subtype 3
  have h_largest : Continuous
      (fun (p : { H : Matrix (Fin 3) (Fin 3) ℝ // H.IsHermitian }) =>
        p.2.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩) :=
    hermitian_largest_eigenvalue_continuous (by omega : (1 : ℕ) ≤ 3)
  have h_smallest : Continuous
      (fun (p : { H : Matrix (Fin 3) (Fin 3) ℝ // H.IsHermitian }) =>
        p.2.eigenvalues₀ ⟨3 - 1, by rw [Fintype.card_fin]; omega⟩) :=
    hermitian_smallest_eigenvalue_continuous (by omega : (1 : ℕ) ≤ 3)
  have h_combined : Continuous
      (fun (p : { H : Matrix (Fin 3) (Fin 3) ℝ // H.IsHermitian }) =>
        p.1.trace
          - p.2.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩
          - p.2.eigenvalues₀ ⟨3 - 1, by rw [Fintype.card_fin]; omega⟩) :=
    (h_trace.sub h_largest).sub h_smallest
  apply h_combined.congr
  intro p
  have h_sum := trace_eq_sum_eigenvalues₀ p.1 p.2
  set i0 : Fin (Fintype.card (Fin 3)) := ⟨0, by rw [Fintype.card_fin]; omega⟩
    with hi0_def
  set i1 : Fin (Fintype.card (Fin 3)) := ⟨1, by rw [Fintype.card_fin]; omega⟩
    with hi1_def
  set i2 : Fin (Fintype.card (Fin 3)) := ⟨3 - 1, by rw [Fintype.card_fin]; omega⟩
    with hi2_def
  have h_three : (∑ i : Fin (Fintype.card (Fin 3)), p.2.eigenvalues₀ i) =
      p.2.eigenvalues₀ i0 + p.2.eigenvalues₀ i1 + p.2.eigenvalues₀ i2 := by
    show ∑ i : Fin 3, p.2.eigenvalues₀ i =
        p.2.eigenvalues₀ i0 + p.2.eigenvalues₀ i1 + p.2.eigenvalues₀ i2
    erw [Fin.sum_univ_three]
    congr 1
  rw [h_three] at h_sum
  linarith [h_sum]

theorem hermitian_middle_eigenvalues_sum_continuous {n : ℕ} (_hn : 2 ≤ n) :
    Continuous (fun (p : { H : Matrix (Fin n) (Fin n) ℝ // H.IsHermitian }) =>
      p.1.trace
        - p.2.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩
        - p.2.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩) := by
  have h_trace : Continuous
      (fun (p : { H : Matrix (Fin n) (Fin n) ℝ // H.IsHermitian }) =>
        p.1.trace) :=
    continuous_trace_hermitian_subtype n
  have h_largest := hermitian_largest_eigenvalue_continuous (by omega : 1 ≤ n)
  have h_smallest := hermitian_smallest_eigenvalue_continuous (by omega : 1 ≤ n)
  exact (h_trace.sub h_largest).sub h_smallest

lemma trace_sq_eq_sum_sq_eigenvalues₀ {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    (A * A).trace = ∑ i : Fin (Fintype.card (Fin n)),
      (hA.eigenvalues₀ i) ^ 2 := by
  classical
  have h_trace_eq :
      (A * A).trace = ∑ i, (hA.eigenvalues i) ^ 2 := by
    conv_lhs => rw [show A = _ from hA.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]
    set U : Matrix (Fin n) (Fin n) ℝ :=
      ((Matrix.IsHermitian.eigenvectorUnitary hA) : Matrix (Fin n) (Fin n) ℝ)
      with hU_def
    set D : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) with hD_def
    set V : Matrix (Fin n) (Fin n) ℝ :=
      ((star (Matrix.IsHermitian.eigenvectorUnitary hA)) :
        Matrix (Fin n) (Fin n) ℝ) with hV_def
    have h_assoc : (U * D * V) * (U * D * V) = U * D * (V * U) * D * V := by
      simp [Matrix.mul_assoc]
    rw [h_assoc]
    have h_star_mul_self : V * U = 1 := by
      simpa [hU_def, hV_def]
        using (Unitary.coe_star_mul_self (Matrix.IsHermitian.eigenvectorUnitary hA))
    rw [h_star_mul_self, Matrix.mul_one]
    have h_lhs_reduce : (U * D * D * V).trace =
        (D * D).trace := by
      calc (U * D * D * V).trace
          = ((U * D * D) * V).trace := by rfl
        _ = (V * (U * D * D)).trace := by rw [Matrix.trace_mul_comm]
        _ = ((V * U) * D * D).trace := by rw [show V * (U * D * D) = (V * U) * D * D from by
                                                simp [Matrix.mul_assoc]]
        _ = (1 * D * D).trace := by rw [h_star_mul_self]
        _ = (D * D).trace := by rw [Matrix.one_mul]
    rw [h_lhs_reduce, hD_def, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    apply Finset.sum_congr rfl
    intro i _
    show (RCLike.ofReal ∘ hA.eigenvalues) i * (RCLike.ofReal ∘ hA.eigenvalues) i =
         (hA.eigenvalues i) ^ 2
    show (hA.eigenvalues i : ℝ) * (hA.eigenvalues i : ℝ) = (hA.eigenvalues i) ^ 2
    ring
  rw [h_trace_eq]
  set e : Fin n ≃ Fin (Fintype.card (Fin n)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin _)).symm with he_def
  symm
  refine (Fintype.sum_equiv e _ _ ?_).symm
  intro i
  show (hA.eigenvalues₀ ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i)) ^ 2 =
       (hA.eigenvalues i) ^ 2
  rfl

private lemma continuous_trace_sq_hermitian_subtype (n : ℕ) :
    Continuous (fun (p : { H : Matrix (Fin n) (Fin n) ℝ // H.IsHermitian }) =>
      (p.1 * p.1).trace) :=
  Continuous.matrix_trace (Continuous.matrix_mul continuous_subtype_val
    continuous_subtype_val)

private lemma continuous_twice_e2_hermitian_subtype (n : ℕ) :
    Continuous (fun (p : { H : Matrix (Fin n) (Fin n) ℝ // H.IsHermitian }) =>
      (p.1.trace) ^ 2 - (p.1 * p.1).trace) := by
  have h_trace : Continuous
      (fun (p : { H : Matrix (Fin n) (Fin n) ℝ // H.IsHermitian }) =>
        p.1.trace) :=
    continuous_trace_hermitian_subtype n
  have h_trace_sq := continuous_trace_sq_hermitian_subtype n
  exact (h_trace.pow 2).sub h_trace_sq

theorem hermitian_n4_middle_pair_sum_continuous :
    Continuous (fun (p : { H : Matrix (Fin 4) (Fin 4) ℝ // H.IsHermitian }) =>
      p.1.trace
        - p.2.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩
        - p.2.eigenvalues₀ ⟨4 - 1, by rw [Fintype.card_fin]; omega⟩) :=
  hermitian_middle_eigenvalues_sum_continuous (by omega : (2 : ℕ) ≤ 4)

theorem hermitian_n4_middle_pair_product_continuous :
    Continuous (fun (p : { H : Matrix (Fin 4) (Fin 4) ℝ // H.IsHermitian }) =>
      p.2.eigenvalues₀ ⟨1, by rw [Fintype.card_fin]; omega⟩ *
      p.2.eigenvalues₀ ⟨2, by rw [Fintype.card_fin]; omega⟩) := by
  have h_largest : Continuous
      (fun (p : { H : Matrix (Fin 4) (Fin 4) ℝ // H.IsHermitian }) =>
        p.2.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩) :=
    hermitian_largest_eigenvalue_continuous (by omega : (1 : ℕ) ≤ 4)
  have h_smallest : Continuous
      (fun (p : { H : Matrix (Fin 4) (Fin 4) ℝ // H.IsHermitian }) =>
        p.2.eigenvalues₀ ⟨4 - 1, by rw [Fintype.card_fin]; omega⟩) :=
    hermitian_smallest_eigenvalue_continuous (by omega : (1 : ℕ) ≤ 4)
  have h_pair_sum : Continuous
      (fun (p : { H : Matrix (Fin 4) (Fin 4) ℝ // H.IsHermitian }) =>
        p.1.trace
          - p.2.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩
          - p.2.eigenvalues₀ ⟨4 - 1, by rw [Fintype.card_fin]; omega⟩) :=
    hermitian_n4_middle_pair_sum_continuous
  have h_twice_e2 := continuous_twice_e2_hermitian_subtype 4
  have h_combined : Continuous
      (fun (p : { H : Matrix (Fin 4) (Fin 4) ℝ // H.IsHermitian }) =>
        ((p.1.trace) ^ 2 - (p.1 * p.1).trace
          - 2 * ((p.2.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩) +
            (p.2.eigenvalues₀ ⟨4 - 1, by rw [Fintype.card_fin]; omega⟩)) *
            (p.1.trace
              - p.2.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩
              - p.2.eigenvalues₀ ⟨4 - 1, by rw [Fintype.card_fin]; omega⟩)
          - 2 * (p.2.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩) *
            (p.2.eigenvalues₀ ⟨4 - 1, by rw [Fintype.card_fin]; omega⟩)) / 2) := by
    apply Continuous.div_const
    apply Continuous.sub
    · apply Continuous.sub
      · exact h_twice_e2
      · exact (continuous_const.mul (h_largest.add h_smallest)).mul h_pair_sum
    · exact (continuous_const.mul h_largest).mul h_smallest
  apply h_combined.congr
  intro p
  have h_trace_sum := trace_eq_sum_eigenvalues₀ p.1 p.2
  have h_trace_sq_sum := trace_sq_eq_sum_sq_eigenvalues₀ p.1 p.2
  set i0 : Fin (Fintype.card (Fin 4)) := ⟨0, by rw [Fintype.card_fin]; omega⟩
  set i1 : Fin (Fintype.card (Fin 4)) := ⟨1, by rw [Fintype.card_fin]; omega⟩
  set i2 : Fin (Fintype.card (Fin 4)) := ⟨2, by rw [Fintype.card_fin]; omega⟩
  set i3 : Fin (Fintype.card (Fin 4)) := ⟨4 - 1, by rw [Fintype.card_fin]; omega⟩
  have h_expand : ∀ (f : Fin (Fintype.card (Fin 4)) → ℝ),
      ∑ i : Fin (Fintype.card (Fin 4)), f i = f i0 + f i1 + f i2 + f i3 := by
    intro f
    show ∑ i : Fin 4, f i = _
    erw [Fin.sum_univ_four]
    congr 1
  rw [h_expand] at h_trace_sum h_trace_sq_sum
  set t : ℝ := p.1.trace
  set u : ℝ := (p.1 * p.1).trace
  set l0 : ℝ := p.2.eigenvalues₀ i0
  set l1 : ℝ := p.2.eigenvalues₀ i1
  set l2 : ℝ := p.2.eigenvalues₀ i2
  set l3 : ℝ := p.2.eigenvalues₀ i3
  rw [h_trace_sum, h_trace_sq_sum]
  ring

theorem hermitian_eigenvalues₀_continuous_n4_k1 :
    Continuous (fun (p : { H : Matrix (Fin 4) (Fin 4) ℝ // H.IsHermitian }) =>
      p.2.eigenvalues₀ ⟨1, by rw [Fintype.card_fin]; omega⟩) := by
  have h_pair_sum := hermitian_n4_middle_pair_sum_continuous
  have h_pair_prod := hermitian_n4_middle_pair_product_continuous
  have h_candidate : Continuous
      (fun (p : { H : Matrix (Fin 4) (Fin 4) ℝ // H.IsHermitian }) =>
        ((p.1.trace
            - p.2.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩
            - p.2.eigenvalues₀ ⟨4 - 1, by rw [Fintype.card_fin]; omega⟩) +
          Real.sqrt
            ((p.1.trace
                - p.2.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩
                - p.2.eigenvalues₀ ⟨4 - 1, by rw [Fintype.card_fin]; omega⟩) ^ 2 -
              4 * (p.2.eigenvalues₀ ⟨1, by rw [Fintype.card_fin]; omega⟩ *
                p.2.eigenvalues₀ ⟨2, by rw [Fintype.card_fin]; omega⟩))) / 2) := by
    apply Continuous.div_const
    refine Continuous.add h_pair_sum ?_
    apply Real.continuous_sqrt.comp
    refine Continuous.sub (h_pair_sum.pow 2) ?_
    exact continuous_const.mul h_pair_prod
  apply h_candidate.congr
  intro p
  set i0 : Fin (Fintype.card (Fin 4)) := ⟨0, by rw [Fintype.card_fin]; omega⟩
  set i1 : Fin (Fintype.card (Fin 4)) := ⟨1, by rw [Fintype.card_fin]; omega⟩
  set i2 : Fin (Fintype.card (Fin 4)) := ⟨2, by rw [Fintype.card_fin]; omega⟩
  set i3 : Fin (Fintype.card (Fin 4)) := ⟨4 - 1, by rw [Fintype.card_fin]; omega⟩
  set l0 : ℝ := p.2.eigenvalues₀ i0
  set l1 : ℝ := p.2.eigenvalues₀ i1
  set l2 : ℝ := p.2.eigenvalues₀ i2
  set l3 : ℝ := p.2.eigenvalues₀ i3
  have h_trace_sum := trace_eq_sum_eigenvalues₀ p.1 p.2
  have h_expand : ∀ (f : Fin (Fintype.card (Fin 4)) → ℝ),
      ∑ i : Fin (Fintype.card (Fin 4)), f i = f i0 + f i1 + f i2 + f i3 := by
    intro f
    show ∑ i : Fin 4, f i = _
    erw [Fin.sum_univ_four]
    congr 1
  rw [h_expand] at h_trace_sum
  have h_anti : l2 ≤ l1 := by
    apply p.2.eigenvalues₀_antitone
    show (1 : ℕ) ≤ 2
    omega
  have h_disc_eq : (p.1.trace - l0 - l3) ^ 2 - 4 * (l1 * l2) = (l1 - l2) ^ 2 := by
    rw [h_trace_sum]
    ring
  rw [h_disc_eq]
  rw [Real.sqrt_sq (sub_nonneg.mpr h_anti)]
  rw [h_trace_sum]
  ring

theorem hermitian_eigenvalues₀_continuous_n4_k2 :
    Continuous (fun (p : { H : Matrix (Fin 4) (Fin 4) ℝ // H.IsHermitian }) =>
      p.2.eigenvalues₀ ⟨2, by rw [Fintype.card_fin]; omega⟩) := by
  have h_pair_sum := hermitian_n4_middle_pair_sum_continuous
  have h_pair_prod := hermitian_n4_middle_pair_product_continuous
  have h_candidate : Continuous
      (fun (p : { H : Matrix (Fin 4) (Fin 4) ℝ // H.IsHermitian }) =>
        ((p.1.trace
            - p.2.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩
            - p.2.eigenvalues₀ ⟨4 - 1, by rw [Fintype.card_fin]; omega⟩) -
          Real.sqrt
            ((p.1.trace
                - p.2.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩
                - p.2.eigenvalues₀ ⟨4 - 1, by rw [Fintype.card_fin]; omega⟩) ^ 2 -
              4 * (p.2.eigenvalues₀ ⟨1, by rw [Fintype.card_fin]; omega⟩ *
                p.2.eigenvalues₀ ⟨2, by rw [Fintype.card_fin]; omega⟩))) / 2) := by
    apply Continuous.div_const
    refine Continuous.sub h_pair_sum ?_
    apply Real.continuous_sqrt.comp
    refine Continuous.sub (h_pair_sum.pow 2) ?_
    exact continuous_const.mul h_pair_prod
  apply h_candidate.congr
  intro p
  set i0 : Fin (Fintype.card (Fin 4)) := ⟨0, by rw [Fintype.card_fin]; omega⟩
  set i1 : Fin (Fintype.card (Fin 4)) := ⟨1, by rw [Fintype.card_fin]; omega⟩
  set i2 : Fin (Fintype.card (Fin 4)) := ⟨2, by rw [Fintype.card_fin]; omega⟩
  set i3 : Fin (Fintype.card (Fin 4)) := ⟨4 - 1, by rw [Fintype.card_fin]; omega⟩
  set l0 : ℝ := p.2.eigenvalues₀ i0
  set l1 : ℝ := p.2.eigenvalues₀ i1
  set l2 : ℝ := p.2.eigenvalues₀ i2
  set l3 : ℝ := p.2.eigenvalues₀ i3
  have h_trace_sum := trace_eq_sum_eigenvalues₀ p.1 p.2
  have h_expand : ∀ (f : Fin (Fintype.card (Fin 4)) → ℝ),
      ∑ i : Fin (Fintype.card (Fin 4)), f i = f i0 + f i1 + f i2 + f i3 := by
    intro f
    show ∑ i : Fin 4, f i = _
    erw [Fin.sum_univ_four]
    congr 1
  rw [h_expand] at h_trace_sum
  have h_anti : l2 ≤ l1 := by
    apply p.2.eigenvalues₀_antitone
    show (1 : ℕ) ≤ 2
    omega
  have h_disc_eq : (p.1.trace - l0 - l3) ^ 2 - 4 * (l1 * l2) = (l1 - l2) ^ 2 := by
    rw [h_trace_sum]
    ring
  rw [h_disc_eq, Real.sqrt_sq (sub_nonneg.mpr h_anti), h_trace_sum]
  ring

theorem spectralGapMatrix_n3_continuous_unconditional :
    Continuous (fun (p : { H : Matrix (Fin 3) (Fin 3) ℝ // H.IsHermitian }) =>
      spectralGapMatrix p.1 p.2) := by
  have h_eig_1 : Continuous
      (fun (p : { H : Matrix (Fin 3) (Fin 3) ℝ // H.IsHermitian }) =>
        p.2.eigenvalues₀ ⟨3 - 2, by rw [Fintype.card_fin]; omega⟩) := by
    convert hermitian_eigenvalues₀_continuous_n3_middle using 2
  have h_eig_2 := hermitian_smallest_eigenvalue_continuous (by omega : (1 : ℕ) ≤ 3)
  exact spectralGapMatrix_continuous_split 3 (by omega) h_eig_1 h_eig_2

theorem spectralGapMatrix_n4_continuous_unconditional :
    Continuous (fun (p : { H : Matrix (Fin 4) (Fin 4) ℝ // H.IsHermitian }) =>
      spectralGapMatrix p.1 p.2) := by
  have h_eig_2 : Continuous
      (fun (p : { H : Matrix (Fin 4) (Fin 4) ℝ // H.IsHermitian }) =>
        p.2.eigenvalues₀ ⟨4 - 2, by rw [Fintype.card_fin]; omega⟩) := by
    convert hermitian_eigenvalues₀_continuous_n4_k2 using 2
  have h_eig_3 := hermitian_smallest_eigenvalue_continuous (by omega : (1 : ℕ) ≤ 4)
  exact spectralGapMatrix_continuous_split 4 (by omega) h_eig_2 h_eig_3

theorem spectralGapMatrix_n2_continuous_unconditional :
    Continuous (fun (p : { H : Matrix (Fin 2) (Fin 2) ℝ // H.IsHermitian }) =>
      spectralGapMatrix p.1 p.2) := by
  have h_eig_0 : Continuous
      (fun (p : { H : Matrix (Fin 2) (Fin 2) ℝ // H.IsHermitian }) =>
        p.2.eigenvalues₀ ⟨2 - 2, by rw [Fintype.card_fin]; omega⟩) := by
    convert hermitian_largest_eigenvalue_continuous (by omega : (1 : ℕ) ≤ 2) using 2
  have h_eig_1 := hermitian_smallest_eigenvalue_continuous (by omega : (1 : ℕ) ≤ 2)
  exact spectralGapMatrix_continuous_split 2 (by omega) h_eig_0 h_eig_1

noncomputable def symmetrizeMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (M i j + M j i) / 2

lemma symmetrizeMatrix_isHermitian {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (symmetrizeMatrix M).IsHermitian := by
  funext i j
  show star ((symmetrizeMatrix M) j i) = (symmetrizeMatrix M) i j
  unfold symmetrizeMatrix
  show star ((M j i + M i j) / 2) = (M i j + M j i) / 2
  rw [star_trivial]
  ring

lemma symmetrizeMatrix_of_isHermitian {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) : symmetrizeMatrix H = H := by
  funext i j
  have hji : H j i = H i j := by
    have := hH.apply i j
    simpa [star_trivial] using this
  unfold symmetrizeMatrix
  rw [hji]
  ring

lemma continuous_symmetrizeMatrix (n : ℕ) :
    Continuous (fun M : Matrix (Fin n) (Fin n) ℝ => symmetrizeMatrix M) := by
  apply continuous_matrix
  intro i j
  unfold symmetrizeMatrix
  exact ((continuous_apply_apply i j).add (continuous_apply_apply j i)).div_const 2

def unflattenMatrix {n : ℕ} (v : Fin (n * n) → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => v (finProdFinEquiv ⟨i, j⟩)

lemma unflattenMatrix_flattenMatrix {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) :
    unflattenMatrix (flattenMatrix H) = H := by
  funext i j
  unfold unflattenMatrix flattenMatrix
  simp [Equiv.symm_apply_apply]

lemma continuous_unflattenMatrix (n : ℕ) :
    Continuous (fun v : Fin (n * n) → ℝ => unflattenMatrix (n := n) v) := by
  apply continuous_matrix
  intro i j
  exact continuous_apply _

noncomputable def gapExtended (n : ℕ) (v : Fin (n * n) → ℝ) : Fin 1 → ℝ :=
  fun _ =>
    spectralGapMatrix (symmetrizeMatrix (unflattenMatrix v))
      (symmetrizeMatrix_isHermitian _)

noncomputable def symmUnflatSubtype (n : ℕ)
    (v : Fin (n * n) → ℝ) :
    { H : Matrix (Fin n) (Fin n) ℝ // H.IsHermitian } :=
  ⟨symmetrizeMatrix (unflattenMatrix v),
   symmetrizeMatrix_isHermitian (unflattenMatrix v)⟩

lemma continuous_symmUnflatSubtype (n : ℕ) :
    Continuous (symmUnflatSubtype n) := by
  unfold symmUnflatSubtype
  exact ((continuous_symmetrizeMatrix n).comp
    (continuous_unflattenMatrix n)).subtype_mk _

noncomputable def gapExtendedScalar (n : ℕ) (v : Fin (n * n) → ℝ) : ℝ :=
  spectralGapMatrix (symmUnflatSubtype n v).1 (symmUnflatSubtype n v).2

lemma continuous_gapExtendedScalar (n : ℕ) : Continuous (gapExtendedScalar n) := by
  by_cases hn : 2 ≤ n
  · have h_eig_n_minus_2 := hermitian_eigenvalues₀_continuous n
      ⟨n - 2, by rw [Fintype.card_fin]; omega⟩
    have h_eig_n_minus_1 := hermitian_smallest_eigenvalue_continuous (by omega : 1 ≤ n)
    have h_weyl :=
      spectralGapMatrix_continuous_split n hn h_eig_n_minus_2 h_eig_n_minus_1
    exact h_weyl.comp (continuous_symmUnflatSubtype n)
  ·
    have h_const : gapExtendedScalar n = fun _ => 0 := by
      ext v
      unfold gapExtendedScalar
      simp only [spectralGapMatrix, hn, ↓reduceDIte]
    rw [h_const]
    exact continuous_const

lemma continuous_gapExtended (n : ℕ) : Continuous (gapExtended n) := by
  apply continuous_pi
  intro _
  by_cases hn : 2 ≤ n
  · have h_eig_n_minus_2 := hermitian_eigenvalues₀_continuous n
      ⟨n - 2, by rw [Fintype.card_fin]; omega⟩
    have h_eig_n_minus_1 := hermitian_smallest_eigenvalue_continuous (by omega : 1 ≤ n)
    have h_weyl :
        Continuous (fun (p : { H : Matrix (Fin n) (Fin n) ℝ // H.IsHermitian }) =>
          spectralGapMatrix p.1 p.2) :=
      spectralGapMatrix_continuous_split n hn h_eig_n_minus_2 h_eig_n_minus_1
    have h_map :
        Continuous (fun v : Fin (n * n) → ℝ => symmUnflatSubtype n v) :=
      continuous_symmUnflatSubtype n
    have := h_weyl.comp h_map
    exact this
  ·
    have h_const : (fun v : Fin (n * n) → ℝ =>
        spectralGapMatrix (symmUnflatSubtype n v).1 (symmUnflatSubtype n v).2) =
        fun _ => 0 := by
      ext v
      simp only [spectralGapMatrix, hn, ↓reduceDIte]
    rw [show (fun v : Fin (n * n) → ℝ => gapExtended n v _) =
          fun v => spectralGapMatrix (symmUnflatSubtype n v).1
            (symmUnflatSubtype n v).2 from rfl, h_const]
    exact continuous_const

theorem spectralGapMatrix_continuous_for_n_le_4 (n : ℕ) (hn : n ≤ 4) :
    Continuous (fun (p : { H : Matrix (Fin n) (Fin n) ℝ // H.IsHermitian }) =>
      spectralGapMatrix p.1 p.2) := by
  match n, hn with
  | 0, _ =>
    have : (fun (p : { H : Matrix (Fin 0) (Fin 0) ℝ // H.IsHermitian }) =>
        spectralGapMatrix p.1 p.2) = fun _ => 0 := by
      ext p
      simp only [spectralGapMatrix, show ¬ (2 ≤ 0) from by omega, ↓reduceDIte]
    rw [this]
    exact continuous_const
  | 1, _ =>
    have : (fun (p : { H : Matrix (Fin 1) (Fin 1) ℝ // H.IsHermitian }) =>
        spectralGapMatrix p.1 p.2) = fun _ => 0 := by
      ext p
      simp only [spectralGapMatrix, show ¬ (2 ≤ 1) from by omega, ↓reduceDIte]
    rw [this]
    exact continuous_const
  | 2, _ =>
    exact spectralGapMatrix_n2_continuous_unconditional
  | 3, _ =>
    exact spectralGapMatrix_n3_continuous_unconditional
  | 4, _ =>
    exact spectralGapMatrix_n4_continuous_unconditional

theorem continuous_gapExtendedScalar_for_n_le_4 (n : ℕ) (hn : n ≤ 4) :
    Continuous (gapExtendedScalar n) := by
  exact (spectralGapMatrix_continuous_for_n_le_4 n hn).comp
    (continuous_symmUnflatSubtype n)

theorem continuous_gapExtended_for_n_le_4 (n : ℕ) (hn : n ≤ 4) :
    Continuous (gapExtended n) := by
  apply continuous_pi
  intro _
  have h_weyl :
      Continuous (fun (p : { H : Matrix (Fin n) (Fin n) ℝ // H.IsHermitian }) =>
        spectralGapMatrix p.1 p.2) :=
    spectralGapMatrix_continuous_for_n_le_4 n hn
  have h_map :
      Continuous (fun v : Fin (n * n) → ℝ => symmUnflatSubtype n v) :=
    continuous_symmUnflatSubtype n
  have := h_weyl.comp h_map
  exact this

theorem spectralGapMatrix_continuous_unconditional (n : ℕ) :
    Continuous (fun (p : { H : Matrix (Fin n) (Fin n) ℝ // H.IsHermitian }) =>
      spectralGapMatrix p.1 p.2) := by
  by_cases hn : n ≤ 4
  · exact spectralGapMatrix_continuous_for_n_le_4 n hn
  ·
    exact spectralGapMatrix_continuous n
      (fun k => hermitian_eigenvalues₀_continuous n k)

theorem continuous_gapExtendedScalar_unconditional (n : ℕ) :
    Continuous (gapExtendedScalar n) := by
  exact (spectralGapMatrix_continuous_unconditional n).comp
    (continuous_symmUnflatSubtype n)

theorem continuous_gapExtended_unconditional (n : ℕ) :
    Continuous (gapExtended n) := by
  apply continuous_pi
  intro _
  have h_weyl :
      Continuous (fun (p : { H : Matrix (Fin n) (Fin n) ℝ // H.IsHermitian }) =>
        spectralGapMatrix p.1 p.2) :=
    spectralGapMatrix_continuous_unconditional n
  have h_map :
      Continuous (fun v : Fin (n * n) → ℝ => symmUnflatSubtype n v) :=
    continuous_symmUnflatSubtype n
  have := h_weyl.comp h_map
  exact this

lemma spectralGapMatrix_congr {n : ℕ}
    {H₁ H₂ : Matrix (Fin n) (Fin n) ℝ}
    (h_eq : H₁ = H₂) (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian) :
    spectralGapMatrix H₁ hH₁ = spectralGapMatrix H₂ hH₂ := by
  subst h_eq
  rfl

lemma gapExtended_of_isHermitian {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsHermitian) :
    gapExtended n (flattenMatrix H) 0 = spectralGapMatrix H hH := by
  unfold gapExtended
  apply spectralGapMatrix_congr
  rw [unflattenMatrix_flattenMatrix]
  exact symmetrizeMatrix_of_isHermitian hH

def boundedCube (n : ℕ) (R : ℝ) : Set (Fin (n * n) → ℝ) :=
  Set.pi Set.univ (fun _ => Set.Icc (-R) R)

lemma isCompact_boundedCube (n : ℕ) (R : ℝ) : IsCompact (boundedCube n R) :=
  isCompact_univ_pi (fun _ => isCompact_Icc)

lemma flatten_mem_boundedCube {n : ℕ} (R : ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (hHbd : ∀ i j, |H i j| ≤ R) :
    flattenMatrix H ∈ boundedCube n R := by
  intro k _
  unfold flattenMatrix
  constructor
  ·
    have := hHbd ((finProdFinEquiv.symm k).1) ((finProdFinEquiv.symm k).2)
    linarith [abs_le.mp this |>.1]
  ·
    have := hHbd ((finProdFinEquiv.symm k).1) ((finProdFinEquiv.symm k).2)
    linarith [abs_le.mp this |>.2]

theorem neural_extends_bf_gap_detection_unconditional
    (n : ℕ) (_hn : 2 ≤ n) (ε : ℝ) (_hε : 0 < ε) (R : ℝ) (_hR : 0 < R) :
    ∃ (m : ℕ)
      (W₁ : Matrix (Fin m) (Fin (n * n)) ℝ) (b₁ : Fin m → ℝ)
      (W₂ : Matrix (Fin 1) (Fin m) ℝ) (b₂ : Fin 1 → ℝ),
      ∀ (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsHermitian),
        (∀ i j, |H i j| ≤ R) →
        |reluMLP W₁ b₁ W₂ b₂ (flattenMatrix H) 0 -
          spectralGapMatrix H hH| ≤ ε := by
  let f : (Fin (n * n) → ℝ) → Fin 1 → ℝ := gapExtended n
  have hf : Continuous f := continuous_gapExtended n
  let K : Set (Fin (n * n) → ℝ) := boundedCube n R
  have hK : IsCompact K := isCompact_boundedCube n R
  obtain ⟨approx, hε_bound⟩ :=
    universal_approximation_certified_unconditional (n * n) 1 f hf K hK ε _hε
  refine ⟨approx.hiddenDim, approx.W₁, approx.b₁, approx.W₂, approx.b₂, ?_⟩
  intro H hH hHbd
  have hmem : flattenMatrix H ∈ K := flatten_mem_boundedCube R H hHbd
  have h_approx : |reluMLP approx.W₁ approx.b₁ approx.W₂ approx.b₂ (flattenMatrix H) 0
                  - f (flattenMatrix H) 0| ≤ approx.ε :=
    approx.approx_bound (flattenMatrix H) hmem 0
  have h_agree : f (flattenMatrix H) 0 = spectralGapMatrix H hH :=
    gapExtended_of_isHermitian H hH
  rw [h_agree] at h_approx
  linarith [h_approx]

end PhysProof

namespace PhysProof
assert_no_sorry neural_extends_bf_gap_detection_unconditional
assert_no_sorry hermitian_smallest_eigenvalue_continuous
assert_no_sorry hermitian_largest_eigenvalue_continuous
assert_no_sorry hermitian_eigenvalues₀_continuous_n3_middle
assert_no_sorry hermitian_middle_eigenvalues_sum_continuous
assert_no_sorry spectralGapMatrix_n3_continuous_unconditional
assert_no_sorry trace_eq_sum_eigenvalues₀
assert_no_sorry trace_sq_eq_sum_sq_eigenvalues₀
assert_no_sorry hermitian_n4_middle_pair_sum_continuous
assert_no_sorry hermitian_n4_middle_pair_product_continuous
assert_no_sorry hermitian_eigenvalues₀_continuous_n4_k1
assert_no_sorry hermitian_eigenvalues₀_continuous_n4_k2
assert_no_sorry spectralGapMatrix_n4_continuous_unconditional
assert_no_sorry spectralGapMatrix_n2_continuous_unconditional
assert_no_sorry spectralGapMatrix_continuous_for_n_le_4
assert_no_sorry continuous_gapExtendedScalar_for_n_le_4
assert_no_sorry continuous_gapExtended_for_n_le_4
assert_no_sorry spectralGapMatrix_continuous_unconditional
assert_no_sorry continuous_gapExtendedScalar_unconditional
assert_no_sorry continuous_gapExtended_unconditional
assert_no_sorry hermitian_eigenvalues₀_continuous
assert_no_sorry WeylPerturbation.weyl
assert_pure_kernel hermitian_eigenvalues₀_continuous
assert_pure_kernel WeylPerturbation.weyl
assert_pure_kernel continuous_gapExtendedScalar
assert_pure_kernel continuous_gapExtended
assert_pure_kernel spectralGapMatrix_continuous_unconditional
assert_pure_kernel continuous_gapExtendedScalar_unconditional
assert_pure_kernel continuous_gapExtended_unconditional
end PhysProof
