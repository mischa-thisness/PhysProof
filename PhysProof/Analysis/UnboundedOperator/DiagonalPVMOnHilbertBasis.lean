import PhysProof.Analysis.UnboundedOperator.DiagonalOnHilbertBasis
import PhysProof.Analysis.UnboundedOperator.DiagonalAdjointOnHilbertBasis
import PhysProof.Analysis.UnboundedOperator.SpectralMeasure
import Mathlib.Util.AssertNoSorry

/-! Diagonal PVM (DiagonalPVMOnHilbertBasis) — Constructs diagPVM b lam, the map S ↦ 1_S(diag lam) sending a Borel set to the diagonal indicator operator. -/

open scoped ENNReal
open Filter Function

namespace PhysProof

namespace UnboundedOperator

variable {ι : Type*} [Nonempty ι] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]

noncomputable def indSymbol (lam : ι → ℝ) (S : Set ℝ) : ι → ℂ :=
  fun i => Set.indicator S (fun _ => (1 : ℂ)) (lam i)

lemma indSymbol_apply_mem {lam : ι → ℝ} {S : Set ℝ} {i : ι} (h : lam i ∈ S) :
    indSymbol lam S i = 1 := Set.indicator_of_mem h _

lemma indSymbol_apply_notMem {lam : ι → ℝ} {S : Set ℝ} {i : ι} (h : lam i ∉ S) :
    indSymbol lam S i = 0 := Set.indicator_of_notMem h _

lemma indSymbol_norm_le (lam : ι → ℝ) (S : Set ℝ) :
    ∀ i, ‖indSymbol lam S i‖ ≤ 1 := by
  intro i
  by_cases h : lam i ∈ S
  · rw [indSymbol_apply_mem h]; simp
  · rw [indSymbol_apply_notMem h]; simp

lemma indSymbol_star (lam : ι → ℝ) (S : Set ℝ) :
    ∀ i, star (indSymbol lam S i) = indSymbol lam S i := by
  intro i
  by_cases h : lam i ∈ S
  · rw [indSymbol_apply_mem h]; simp
  · rw [indSymbol_apply_notMem h]; simp

lemma indSymbol_mul (lam : ι → ℝ) (S T : Set ℝ) (i : ι) :
    indSymbol lam S i * indSymbol lam T i = indSymbol lam (S ∩ T) i := by
  by_cases hS : lam i ∈ S <;> by_cases hT : lam i ∈ T
  · rw [indSymbol_apply_mem hS, indSymbol_apply_mem hT,
      indSymbol_apply_mem (Set.mem_inter hS hT)]; ring
  · rw [indSymbol_apply_mem hS, indSymbol_apply_notMem hT,
      indSymbol_apply_notMem (S := S ∩ T) (fun h => hT h.2)]; ring
  · rw [indSymbol_apply_notMem hS, indSymbol_apply_mem hT,
      indSymbol_apply_notMem (S := S ∩ T) (fun h => hS h.1)]; ring
  · rw [indSymbol_apply_notMem hS, indSymbol_apply_notMem hT,
      indSymbol_apply_notMem (S := S ∩ T) (fun h => hS h.1)]; ring

lemma indSymbol_union_disjoint (lam : ι → ℝ) {S T : Set ℝ}
    (hST : Disjoint S T) (i : ι) :
    indSymbol lam (S ∪ T) i = indSymbol lam S i + indSymbol lam T i := by
  by_cases hS : lam i ∈ S
  · have hT : lam i ∉ T := fun hT => Set.disjoint_iff.mp hST ⟨hS, hT⟩
    rw [indSymbol_apply_mem (Set.mem_union_left _ hS),
      indSymbol_apply_mem hS, indSymbol_apply_notMem hT, add_zero]
  · by_cases hT : lam i ∈ T
    · rw [indSymbol_apply_mem (Set.mem_union_right _ hT),
        indSymbol_apply_notMem hS, indSymbol_apply_mem hT, zero_add]
    · rw [indSymbol_apply_notMem (S := S ∪ T) (fun h => h.elim hS hT),
        indSymbol_apply_notMem hS, indSymbol_apply_notMem hT, add_zero]

lemma indSymbol_diff (lam : ι → ℝ) {S T : Set ℝ} (hTS : T ⊆ S) (i : ι) :
    indSymbol lam (S \ T) i = indSymbol lam S i - indSymbol lam T i := by
  by_cases hT : lam i ∈ T
  · rw [indSymbol_apply_notMem (S := S \ T) (fun h => h.2 hT),
      indSymbol_apply_mem (hTS hT), indSymbol_apply_mem hT, sub_self]
  · by_cases hS : lam i ∈ S
    · rw [indSymbol_apply_mem ((Set.mem_diff _).mpr ⟨hS, hT⟩),
        indSymbol_apply_mem hS, indSymbol_apply_notMem hT, sub_zero]
    · rw [indSymbol_apply_notMem (S := S \ T) (fun h => hS h.1),
        indSymbol_apply_notMem hS, indSymbol_apply_notMem hT, sub_zero]

lemma eq_of_repr_eq (b : HilbertBasis ι ℂ H) {y z : H}
    (h : ∀ i, (b.repr y : ∀ _ : ι, ℂ) i = (b.repr z : ∀ _ : ι, ℂ) i) : y = z := by
  have : b.repr y = b.repr z := lp.ext (funext h)
  exact b.repr.injective this

lemma diagOnBasis_comp_apply (b : HilbertBasis ι ℂ H) (c d : ι → ℂ)
    (M N : ℝ) (hM : ∀ i, ‖c i‖ ≤ M) (hN : ∀ i, ‖d i‖ ≤ N) (x : H) (i : ι) :
    (b.repr (diagOnBasis b c M hM (diagOnBasis b d N hN x)) : ∀ _ : ι, ℂ) i
      = (c i * d i) * (b.repr x : ∀ _ : ι, ℂ) i := by
  rw [diagOnBasis_repr_apply, diagOnBasis_repr_apply, mul_assoc]

lemma diagOnBasis_congr_symbol (b : HilbertBasis ι ℂ H) {c d : ι → ℂ}
    {M N : ℝ} (hM : ∀ i, ‖c i‖ ≤ M) (hN : ∀ i, ‖d i‖ ≤ N)
    (h : ∀ i, c i = d i) (x : H) :
    diagOnBasis b c M hM x = diagOnBasis b d N hN x := by
  refine eq_of_repr_eq b (fun i => ?_)
  rw [diagOnBasis_repr_apply, diagOnBasis_repr_apply, h]

lemma diagOnBasis_add_symbol (b : HilbertBasis ι ℂ H) (c d : ι → ℂ)
    (M N : ℝ) (hM : ∀ i, ‖c i‖ ≤ M) (hN : ∀ i, ‖d i‖ ≤ N) (x : H) :
    diagOnBasis b (fun i => c i + d i) (M + N)
        (fun i => le_trans (norm_add_le _ _) (add_le_add (hM i) (hN i))) x
      = diagOnBasis b c M hM x + diagOnBasis b d N hN x := by
  refine eq_of_repr_eq b (fun i => ?_)
  rw [diagOnBasis_repr_apply, map_add]
  simp only [lp.coeFn_add, Pi.add_apply, diagOnBasis_repr_apply]
  ring

variable [CompleteSpace H]

noncomputable def diagProj (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (S : Set ℝ) : OrthogonalProjection H where
  toClm := diagOnBasis b (indSymbol lam S) 1 (indSymbol_norm_le lam S)
  idempotent := by
    ext x
    refine eq_of_repr_eq b (fun i => ?_)
    rw [ContinuousLinearMap.comp_apply, diagOnBasis_comp_apply,
      diagOnBasis_repr_apply, indSymbol_mul, Set.inter_self]
  self_adjoint := by
    intro x y
    have hsa : _root_.IsSelfAdjoint (diagOnBasis b (indSymbol lam S) 1
        (indSymbol_norm_le lam S)) :=
      diagOnBasis_isSelfAdjoint b _ 1 _ (indSymbol_star lam S)
    calc @inner ℂ H _ (diagOnBasis b (indSymbol lam S) 1
          (indSymbol_norm_le lam S) x) y
        = @inner ℂ H _ ((ContinuousLinearMap.adjoint
            (diagOnBasis b (indSymbol lam S) 1 (indSymbol_norm_le lam S))) x) y := by
          rw [hsa.adjoint_eq]
      _ = @inner ℂ H _ x (diagOnBasis b (indSymbol lam S) 1
            (indSymbol_norm_le lam S) y) :=
          ContinuousLinearMap.adjoint_inner_left _ y x

@[simp] lemma diagProj_repr_apply (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (S : Set ℝ) (x : H) (i : ι) :
    (b.repr ((diagProj b lam S).toClm x) : ∀ _ : ι, ℂ) i
      = indSymbol lam S i * (b.repr x : ∀ _ : ι, ℂ) i :=
  diagOnBasis_repr_apply b _ 1 _ x i

lemma tendsto_mulLp_norm_zero_of_pointwise (f₀ : lp (fun _ : ι => ℂ) 2)
    (χ : ℕ → ι → ℂ) (B : ℝ) (hbdd : ∀ n i, ‖χ n i‖ ≤ B)
    (hvanish : ∀ i, Tendsto (fun n => χ n i) atTop (nhds 0)) :
    Tendsto (fun n => ‖mulLp (E := fun _ : ι => ℂ) (χ n) B (hbdd n) f₀‖)
      atTop (nhds 0) := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hB : 0 ≤ B := le_trans (norm_nonneg _) (hbdd 0 (Classical.arbitrary ι))
  have hBp : 0 ≤ B ^ (2 : ℝ≥0∞).toReal := Real.rpow_nonneg hB _
  set g : ι → ℝ := fun i => ‖(f₀ : ∀ _ : ι, ℂ) i‖ ^ (2 : ℝ≥0∞).toReal with hg_def
  have hg_nonneg : ∀ i, 0 ≤ g i := fun i => by
    simp only [hg_def]; positivity
  have hsummable : Summable g := (lp.hasSum_norm h2 f₀).summable
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : (0 : ℝ) < ε ^ (2 : ℝ≥0∞).toReal := Real.rpow_pos_of_pos hε _
  set δ : ℝ := ε ^ (2 : ℝ≥0∞).toReal / (2 * (B ^ (2 : ℝ≥0∞).toReal + 1)) with hδ_def
  have hδpos : 0 < δ := by
    apply div_pos hε2
    linarith
  have htail := tendsto_tsum_compl_atTop_zero (G := ℝ) g
  obtain ⟨F, hF⟩ := (htail.eventually (gt_mem_nhds hδpos)).exists
  have hhead : Tendsto
      (fun n => ∑ i ∈ F, ‖χ n i * (f₀ : ∀ _ : ι, ℂ) i‖ ^ (2 : ℝ≥0∞).toReal)
      atTop (nhds 0) := by
    have hterm : ∀ i ∈ F, Tendsto
        (fun n => ‖χ n i * (f₀ : ∀ _ : ι, ℂ) i‖ ^ (2 : ℝ≥0∞).toReal)
        atTop (nhds 0) := by
      intro i _
      have h1 : Tendsto (fun n => χ n i * (f₀ : ∀ _ : ι, ℂ) i) atTop (nhds 0) := by
        simpa using (hvanish i).mul_const ((f₀ : ∀ _ : ι, ℂ) i)
      have h1' : Tendsto (fun n => ‖χ n i * (f₀ : ∀ _ : ι, ℂ) i‖) atTop (nhds 0) := by
        simpa using h1.norm
      have h3 := ((Real.continuousAt_rpow_const 0 ((2 : ℝ≥0∞).toReal)
        (Or.inr h2.le)).tendsto.comp h1')
      simp only [Function.comp_def] at h3
      rwa [Real.zero_rpow (ne_of_gt h2)] at h3
    have := tendsto_finsetSum F hterm
    simpa using this
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hhead.eventually (gt_mem_nhds (half_pos hε2)))
  refine ⟨N, fun n hn => ?_⟩
  set hcur : ι → ℝ :=
    fun i => ‖χ n i * (f₀ : ∀ _ : ι, ℂ) i‖ ^ (2 : ℝ≥0∞).toReal with hcur_def
  have hcur_nonneg : ∀ i, 0 ≤ hcur i := fun i => by
    simp only [hcur_def]; positivity
  have hcur_le : ∀ i, hcur i ≤ B ^ (2 : ℝ≥0∞).toReal * g i := by
    intro i
    simp only [hcur_def, hg_def]
    rw [← Real.mul_rpow hB (norm_nonneg _)]
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ h2.le
    calc ‖χ n i * (f₀ : ∀ _ : ι, ℂ) i‖
        = ‖χ n i‖ * ‖(f₀ : ∀ _ : ι, ℂ) i‖ := norm_mul _ _
      _ ≤ B * ‖(f₀ : ∀ _ : ι, ℂ) i‖ :=
          mul_le_mul_of_nonneg_right (hbdd n i) (norm_nonneg _)
  have hcur_summable : Summable hcur :=
    Summable.of_nonneg_of_le hcur_nonneg hcur_le (hsummable.mul_left _)
  have hsplit := hcur_summable.sum_add_tsum_compl (s := F)
  have htail_le : (∑' i : ↑((F : Set ι))ᶜ, hcur i)
      ≤ B ^ (2 : ℝ≥0∞).toReal * ∑' i : ↑((F : Set ι))ᶜ, g i := by
    rw [← tsum_mul_left]
    exact (hcur_summable.subtype _).tsum_le_tsum (fun i => hcur_le i)
      ((hsummable.mul_left _).subtype _)
  have hF' : (∑' i : ↑((F : Set ι))ᶜ, g i) < δ := hF
  have hval : B ^ (2 : ℝ≥0∞).toReal * δ ≤ ε ^ (2 : ℝ≥0∞).toReal / 2 := by
    rw [hδ_def, ← mul_div_assoc,
      div_le_div_iff₀ (by linarith) (by norm_num : (0:ℝ) < 2)]
    nlinarith
  have hhead_n : (∑ i ∈ F, hcur i) < ε ^ (2 : ℝ≥0∞).toReal / 2 := by
    simp only [hcur_def]
    exact hN n hn
  have hsum_bound : ∑' i, hcur i < ε ^ (2 : ℝ≥0∞).toReal := by
    rw [← hsplit]
    have htail_n : (∑' i : ↑((F : Set ι))ᶜ, hcur i) ≤ ε ^ (2 : ℝ≥0∞).toReal / 2 :=
      le_trans htail_le
        (le_trans (mul_le_mul_of_nonneg_left hF'.le hBp) hval)
    linarith
  have hnorm_sq : ‖mulLp (E := fun _ : ι => ℂ) (χ n) B (hbdd n) f₀‖
      ^ (2 : ℝ≥0∞).toReal = ∑' i, hcur i := by
    rw [lp.norm_rpow_eq_tsum h2]
    refine tsum_congr (fun i => ?_)
    simp only [hcur_def, mulLp_apply, smul_eq_mul]
  have hlt : ‖mulLp (E := fun _ : ι => ℂ) (χ n) B (hbdd n) f₀‖ < ε := by
    by_contra hge
    rw [not_lt] at hge
    have := Real.rpow_le_rpow hε.le hge h2.le
    rw [hnorm_sq] at this
    exact absurd (lt_of_le_of_lt this hsum_bound) (lt_irrefl _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  exact hlt

lemma tendsto_mulLp_norm_zero (f₀ : lp (fun _ : ι => ℂ) 2)
    (χ : ℕ → ι → ℂ) (hbdd : ∀ n i, ‖χ n i‖ ≤ 1)
    (hvanish : ∀ i, ∃ N, ∀ n ≥ N, χ n i = 0) :
    Tendsto (fun n => ‖mulLp (E := fun _ : ι => ℂ) (χ n) 1 (hbdd n) f₀‖)
      atTop (nhds 0) :=
  tendsto_mulLp_norm_zero_of_pointwise f₀ χ 1 hbdd fun i =>
    (hvanish i).elim fun _ hN => tendsto_atTop_of_eventually_const hN

lemma sum_diagProj_apply (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (f : ℕ → Set ℝ) (hf : Pairwise (Disjoint on f)) (n : ℕ) (x : H) :
    ∑ k ∈ Finset.range n, (diagProj b lam (f k)).toClm x
      = (diagProj b lam (⋃ k ∈ Finset.range n, f k)).toClm x := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    refine (eq_of_repr_eq b (fun i => ?_)).symm
    rw [diagProj_repr_apply]
    have : (⋃ k ∈ (∅ : Finset ℕ), f k) = (∅ : Set ℝ) := by simp
    rw [this, indSymbol_apply_notMem (Set.notMem_empty _), zero_mul, map_zero]
    rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    refine eq_of_repr_eq b (fun i => ?_)
    have hunion : (⋃ k ∈ Finset.range (n + 1), f k)
        = (⋃ k ∈ Finset.range n, f k) ∪ f n := by
      ext t
      simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_union]
      constructor
      · rintro ⟨k, hk, ht⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
        · exact Or.inl ⟨k, h, ht⟩
        · exact Or.inr ht
      · rintro (⟨k, hk, ht⟩ | ht)
        · exact ⟨k, Nat.lt_succ_of_lt hk, ht⟩
        · exact ⟨n, Nat.lt_succ_self n, ht⟩
    have hdisj : Disjoint (⋃ k ∈ Finset.range n, f k) (f n) := by
      refine Set.disjoint_iUnion_left.mpr (fun k => ?_)
      refine Set.disjoint_iUnion_left.mpr (fun hk => ?_)
      exact hf (Nat.ne_of_lt (Finset.mem_range.mp hk))
    rw [map_add]
    simp only [lp.coeFn_add, Pi.add_apply, diagProj_repr_apply, hunion,
      indSymbol_union_disjoint lam hdisj]
    ring

theorem diagProj_iUnion_disjoint (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (f : ℕ → Set ℝ) (hf : Pairwise (Disjoint on f)) (x : H) :
    Tendsto (fun n => ∑ k ∈ Finset.range n, (diagProj b lam (f k)).toClm x)
      atTop (nhds ((diagProj b lam (⋃ k, f k)).toClm x)) := by
  have hcollapse : ∀ n, ∑ k ∈ Finset.range n, (diagProj b lam (f k)).toClm x
      = (diagProj b lam (⋃ k ∈ Finset.range n, f k)).toClm x :=
    fun n => sum_diagProj_apply b lam f hf n x
  simp only [hcollapse]
  rw [← tendsto_sub_nhds_zero_iff]
  have hdeficit : ∀ n,
      (diagProj b lam (⋃ k ∈ Finset.range n, f k)).toClm x
        - (diagProj b lam (⋃ k, f k)).toClm x
      = - (diagOnBasis b (indSymbol lam ((⋃ k, f k) \ ⋃ k ∈ Finset.range n, f k))
            1 (indSymbol_norm_le lam _) x) := by
    intro n
    refine eq_of_repr_eq b (fun i => ?_)
    have hsub : (⋃ k ∈ Finset.range n, f k) ⊆ ⋃ k, f k := by
      refine Set.iUnion_subset (fun k => Set.iUnion_subset (fun _ => ?_))
      exact Set.subset_iUnion f k
    rw [map_sub, map_neg]
    simp only [lp.coeFn_sub, lp.coeFn_neg, Pi.sub_apply, Pi.neg_apply,
      diagProj_repr_apply, diagOnBasis_repr_apply,
      indSymbol_diff lam hsub]
    ring
  simp only [hdeficit]
  have hpos : Tendsto (fun n =>
      diagOnBasis b (indSymbol lam ((⋃ k, f k) \ ⋃ k ∈ Finset.range n, f k))
        1 (indSymbol_norm_le lam _) x) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm_eq : ∀ n,
        ‖diagOnBasis b (indSymbol lam ((⋃ k, f k) \ ⋃ k ∈ Finset.range n, f k))
          1 (indSymbol_norm_le lam _) x‖
        = ‖mulLp (E := fun _ : ι => ℂ)
            (indSymbol lam ((⋃ k, f k) \ ⋃ k ∈ Finset.range n, f k))
            1 (indSymbol_norm_le lam _) (b.repr x)‖ := fun n => by
      rw [diagOnBasis_apply, LinearIsometryEquiv.norm_map]
    simp only [hnorm_eq]
    refine tendsto_mulLp_norm_zero (b.repr x) _ _ (fun i => ?_)
    by_cases hcov : lam i ∈ ⋃ k, f k
    · obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp hcov
      refine ⟨k₀ + 1, fun n hn => ?_⟩
      refine indSymbol_apply_notMem (fun hmem => hmem.2 ?_)
      exact Set.mem_biUnion (Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self k₀) hn)) hk₀
    · exact ⟨0, fun n _ => indSymbol_apply_notMem (fun hmem => hcov hmem.1)⟩
  simpa using hpos.neg

private lemma projExt {P Q : OrthogonalProjection H} (h : P.toClm = Q.toClm) :
    P = Q := by
  cases P; cases Q
  simpa using h

noncomputable def diagPVM (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) :
    ProjectionValuedMeasure H where
  proj := diagProj b lam
  proj_empty := by
    refine projExt ?_
    ext x
    refine eq_of_repr_eq b (fun i => ?_)
    rw [diagProj_repr_apply, indSymbol_apply_notMem (Set.notMem_empty _),
      zero_mul]
    have hz : (OrthogonalProjection.zero (H := H)).toClm x = 0 := rfl
    rw [hz, map_zero]
    rfl
  proj_univ := by
    refine projExt ?_
    ext x
    refine eq_of_repr_eq b (fun i => ?_)
    rw [diagProj_repr_apply, indSymbol_apply_mem (Set.mem_univ _), one_mul]
    rfl
  proj_inter := by
    intro S T
    ext x
    refine eq_of_repr_eq b (fun i => ?_)
    rw [ContinuousLinearMap.comp_apply]
    show (b.repr ((diagProj b lam (S ∩ T)).toClm x) : ∀ _ : ι, ℂ) i
      = (b.repr ((diagProj b lam S).toClm ((diagProj b lam T).toClm x)) : ∀ _ : ι, ℂ) i
    rw [diagProj_repr_apply, diagProj_repr_apply, diagProj_repr_apply,
      ← indSymbol_mul]
    ring
  proj_iUnion_disjoint := diagProj_iUnion_disjoint b lam

@[simp] lemma diagPVM_proj (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (S : Set ℝ) :
    (diagPVM b lam).proj S = diagProj b lam S := rfl

lemma diagPVM_singleton_repr (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (r : ℝ) (x : H) (i : ι) :
    (b.repr (((diagPVM b lam).proj {r}).toClm x) : ∀ _ : ι, ℂ) i
      = if lam i = r then (b.repr x : ∀ _ : ι, ℂ) i else 0 := by
  rw [diagPVM_proj, diagProj_repr_apply]
  by_cases h : lam i = r
  · rw [indSymbol_apply_mem (by simpa using h), if_pos h, one_mul]
  · rw [indSymbol_apply_notMem (by simpa using h), if_neg h, zero_mul]

end UnboundedOperator

end PhysProof

namespace PhysProof
assert_no_sorry UnboundedOperator.indSymbol
assert_no_sorry UnboundedOperator.diagProj
assert_no_sorry UnboundedOperator.tendsto_mulLp_norm_zero
assert_no_sorry UnboundedOperator.sum_diagProj_apply
assert_no_sorry UnboundedOperator.diagProj_iUnion_disjoint
assert_no_sorry UnboundedOperator.diagPVM
assert_no_sorry UnboundedOperator.diagPVM_singleton_repr
end PhysProof
