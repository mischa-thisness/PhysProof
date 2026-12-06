import PhysProof.Analysis.UnboundedOperator.SpectralMeasure
import Mathlib.Util.AssertNoSorry

/-! Borel-grade PVM (BorelPVM) — PVMs with proj restricted to measurable sets — the grade where the textbook spectral theorem is true. -/

noncomputable section

namespace PhysProof

open MeasureTheory Set Function

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure BorelPVM (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  proj : ∀ S : Set ℝ, MeasurableSet S → OrthogonalProjection H
  proj_empty : proj ∅ MeasurableSet.empty = OrthogonalProjection.zero
  proj_univ : proj univ MeasurableSet.univ = OrthogonalProjection.id
  proj_inter : ∀ (S T : Set ℝ) (hS : MeasurableSet S) (hT : MeasurableSet T),
    (proj (S ∩ T) (hS.inter hT)).toClm = (proj S hS).toClm.comp (proj T hT).toClm
  proj_iUnion_disjoint : ∀ (f : ℕ → Set ℝ) (hf : ∀ i, MeasurableSet (f i)),
    Pairwise (Disjoint on f) →
    ∀ (x : H), Filter.Tendsto
      (fun n => Finset.sum (Finset.range n) (fun i => (proj (f i) (hf i)).toClm x))
      Filter.atTop (nhds ((proj (⋃ i, f i) (MeasurableSet.iUnion hf)).toClm x))

namespace BorelPVM

theorem proj_proof_irrel (E : BorelPVM H) (S : Set ℝ)
    (h₁ h₂ : MeasurableSet S) : E.proj S h₁ = E.proj S h₂ := rfl

theorem proj_congr (E : BorelPVM H) {S T : Set ℝ} (h : S = T)
    (hS : MeasurableSet S) (hT : MeasurableSet T) :
    E.proj S hS = E.proj T hT := by
  subst h; rfl

theorem inner_proj_disjoint (E : BorelPVM H) {S T : Set ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hST : Disjoint S T)
    (x y : H) :
    @inner ℂ H _ ((E.proj S hS).toClm x) ((E.proj T hT).toClm y) = 0 := by
  have hinter : S ∩ T = ∅ := Set.disjoint_iff_inter_eq_empty.mp hST
  have hproj : E.proj (S ∩ T) (hS.inter hT) = OrthogonalProjection.zero :=
    (E.proj_congr hinter (hS.inter hT) MeasurableSet.empty).trans E.proj_empty
  calc @inner ℂ H _ ((E.proj S hS).toClm x) ((E.proj T hT).toClm y)
      = @inner ℂ H _ x ((E.proj S hS).toClm ((E.proj T hT).toClm y)) := by
        rw [(E.proj S hS).self_adjoint]
    _ = @inner ℂ H _ x ((E.proj (S ∩ T) (hS.inter hT)).toClm y) := by
        rw [E.proj_inter S T hS hT]; rfl
    _ = 0 := by rw [hproj]; simp [OrthogonalProjection.zero]

theorem proj_finite_sum (E : BorelPVM H) (N : ℕ) (f : ℕ → Set ℝ)
    (hf : ∀ i, MeasurableSet (f i))
    (hf_disj : Pairwise (Disjoint on f))
    (hf_tail : ∀ k, N ≤ k → f k = ∅)
    (x : H) :
    Finset.sum (Finset.range N) (fun i => (E.proj (f i) (hf i)).toClm x) =
    (E.proj (⋃ i, f i) (MeasurableSet.iUnion hf)).toClm x := by
  have htend := E.proj_iUnion_disjoint f hf hf_disj x
  have hstab : ∀ n, N ≤ n →
      Finset.sum (Finset.range n) (fun i => (E.proj (f i) (hf i)).toClm x) =
      Finset.sum (Finset.range N) (fun i => (E.proj (f i) (hf i)).toClm x) := by
    intro n hn
    rw [← Finset.sum_range_add_sum_Ico (h := hn)]
    suffices Finset.sum (Finset.Ico N n)
        (fun i => (E.proj (f i) (hf i)).toClm x) = 0 by
      rw [this, add_zero]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [(E.proj_congr (hf_tail k hk.1) (hf k) MeasurableSet.empty).trans
      E.proj_empty]
    simp [OrthogonalProjection.zero]
  set target := Finset.sum (Finset.range N)
    (fun i => (E.proj (f i) (hf i)).toClm x)
  have hconv : Filter.Tendsto (fun n => Finset.sum (Finset.range n)
      (fun i => (E.proj (f i) (hf i)).toClm x)) Filter.atTop (nhds target) :=
    tendsto_atTop_of_eventually_const hstab
  exact tendsto_nhds_unique hconv htend

theorem proj_pair_add (E : BorelPVM H) {S T : Set ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hST : Disjoint S T)
    (x : H) :
    (E.proj (S ∪ T) (hS.union hT)).toClm x =
    (E.proj S hS).toClm x + (E.proj T hT).toClm x := by
  classical
  set f : ℕ → Set ℝ := fun k => if k = 0 then S else if k = 1 then T else ∅
    with hf
  have hfm : ∀ i, MeasurableSet (f i) := by
    intro i
    simp only [hf]
    split_ifs <;> first | exact hS | exact hT | exact MeasurableSet.empty
  have hf0 : f 0 = S := by simp [hf]
  have hf1 : f 1 = T := by simp [hf]
  have hf_tail : ∀ k, 2 ≤ k → f k = ∅ := by
    intro k hk
    have h0 : k ≠ 0 := by omega
    have h1 : k ≠ 1 := by omega
    simp [hf, h0, h1]
  have hf_disj : Pairwise (Disjoint on f) := by
    intro i j hij
    simp only [Function.onFun, hf]
    rcases lt_or_ge i 2 with hi | hi
    · rcases lt_or_ge j 2 with hj | hj
      · interval_cases i <;> interval_cases j <;> simp_all [hST.symm]
      · have hje : (if j = 0 then S else if j = 1 then T else ∅) = ∅ := by
          have h0 : j ≠ 0 := by omega
          have h1 : j ≠ 1 := by omega
          simp [h0, h1]
        rw [hje]
        exact Set.disjoint_iff_inter_eq_empty.mpr (Set.inter_empty _)
    · have hie : (if i = 0 then S else if i = 1 then T else ∅) = ∅ := by
        have h0 : i ≠ 0 := by omega
        have h1 : i ≠ 1 := by omega
        simp [h0, h1]
      rw [hie]
      exact Set.disjoint_iff_inter_eq_empty.mpr (Set.empty_inter _)
  have hunion : (⋃ i, f i) = S ∪ T := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_union, hf]
    constructor
    · rintro ⟨i, hi⟩
      split_ifs at hi with h0 h1
      · exact Or.inl hi
      · exact Or.inr hi
      · exact absurd hi (Set.notMem_empty y)
    · rintro (hS' | hT')
      · exact ⟨0, by simp [hS']⟩
      · exact ⟨1, by simp [hT']⟩
  have hsum := E.proj_finite_sum 2 f hfm hf_disj hf_tail x
  have hcongr : E.proj (⋃ i, f i) (MeasurableSet.iUnion hfm) =
      E.proj (S ∪ T) (hS.union hT) :=
    E.proj_congr hunion _ _
  rw [hcongr] at hsum
  have hproj0 : E.proj (f 0) (hfm 0) = E.proj S hS := E.proj_congr hf0 _ _
  have hproj1 : E.proj (f 1) (hfm 1) = E.proj T hT := E.proj_congr hf1 _ _
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    hproj0, hproj1] at hsum
  exact hsum.symm

theorem proj_compl (E : BorelPVM H) {S : Set ℝ} (hS : MeasurableSet S)
    (x : H) :
    (E.proj Sᶜ hS.compl).toClm x = x - (E.proj S hS).toClm x := by
  have hpair := E.proj_pair_add (S := S) (T := Sᶜ) hS hS.compl
    disjoint_compl_right x
  have hcongr : E.proj (S ∪ Sᶜ) (hS.union hS.compl) =
      E.proj univ MeasurableSet.univ :=
    E.proj_congr (Set.union_compl_self S) _ _
  rw [hcongr, E.proj_univ] at hpair
  simp only [OrthogonalProjection.id, ContinuousLinearMap.id_apply] at hpair
  rw [eq_comm, add_comm] at hpair
  exact eq_sub_of_add_eq hpair

theorem hasSum_norm_sq_proj (E : BorelPVM H) (f : ℕ → Set ℝ)
    (hf : ∀ i, MeasurableSet (f i)) (hf_disj : Pairwise (Disjoint on f))
    (x : H) :
    HasSum (fun i => ‖(E.proj (f i) (hf i)).toClm x‖ *
        ‖(E.proj (f i) (hf i)).toClm x‖)
      (‖(E.proj (⋃ i, f i) (MeasurableSet.iUnion hf)).toClm x‖ *
        ‖(E.proj (⋃ i, f i) (MeasurableSet.iUnion hf)).toClm x‖) := by
  have htend := E.proj_iUnion_disjoint f hf hf_disj x
  have hcont : Continuous (fun v : H => ‖v‖ * ‖v‖) :=
    continuous_norm.mul continuous_norm
  have hnorm_tend : Filter.Tendsto
      (fun n => ‖Finset.sum (Finset.range n)
          (fun i => (E.proj (f i) (hf i)).toClm x)‖ *
        ‖Finset.sum (Finset.range n)
          (fun i => (E.proj (f i) (hf i)).toClm x)‖)
      Filter.atTop
      (nhds (‖(E.proj (⋃ i, f i) (MeasurableSet.iUnion hf)).toClm x‖ *
        ‖(E.proj (⋃ i, f i) (MeasurableSet.iUnion hf)).toClm x‖)) :=
    hcont.continuousAt.tendsto.comp htend
  have hpyth : ∀ n, ‖Finset.sum (Finset.range n)
      (fun i => (E.proj (f i) (hf i)).toClm x)‖ *
      ‖Finset.sum (Finset.range n)
        (fun i => (E.proj (f i) (hf i)).toClm x)‖ =
      Finset.sum (Finset.range n)
        (fun i => ‖(E.proj (f i) (hf i)).toClm x‖ *
          ‖(E.proj (f i) (hf i)).toClm x‖) := by
    intro n
    apply ProjectionValuedMeasure.norm_sq_sum_orthogonal
    intro i _ j _ hij
    exact E.inner_proj_disjoint (hf i) (hf j) (hf_disj hij) x x
  have htend_sum : Filter.Tendsto
      (fun n => Finset.sum (Finset.range n)
        (fun i => ‖(E.proj (f i) (hf i)).toClm x‖ *
          ‖(E.proj (f i) (hf i)).toClm x‖))
      Filter.atTop
      (nhds (‖(E.proj (⋃ i, f i) (MeasurableSet.iUnion hf)).toClm x‖ *
        ‖(E.proj (⋃ i, f i) (MeasurableSet.iUnion hf)).toClm x‖)) := by
    have : (fun n => Finset.sum (Finset.range n)
        (fun i => ‖(E.proj (f i) (hf i)).toClm x‖ *
          ‖(E.proj (f i) (hf i)).toClm x‖)) =
      (fun n => ‖Finset.sum (Finset.range n)
          (fun i => (E.proj (f i) (hf i)).toClm x)‖ *
        ‖Finset.sum (Finset.range n)
          (fun i => (E.proj (f i) (hf i)).toClm x)‖) :=
      funext (fun n => (hpyth n).symm)
    rw [this]
    exact hnorm_tend
  exact (hasSum_iff_tendsto_nat_of_nonneg
    (fun i => mul_self_nonneg _) _).mpr htend_sum

private def scalarPVMSetFnB (E : BorelPVM H) (x : H) :
    ∀ (S : Set ℝ), MeasurableSet S → ENNReal :=
  fun S hS => ENNReal.ofReal
    (‖(E.proj S hS).toClm x‖ * ‖(E.proj S hS).toClm x‖)

private theorem scalarPVMSetFnB_empty (E : BorelPVM H) (x : H) :
    scalarPVMSetFnB E x ∅ MeasurableSet.empty = 0 := by
  simp only [scalarPVMSetFnB]
  rw [E.proj_empty]
  simp [OrthogonalProjection.zero]

private theorem scalarPVMSetFnB_iUnion (E : BorelPVM H) (x : H) :
    ∀ ⦃f : ℕ → Set ℝ⦄ (hf : ∀ i, MeasurableSet (f i)),
      Pairwise (Disjoint on f) →
      scalarPVMSetFnB E x (⋃ i, f i) (MeasurableSet.iUnion hf) =
      ∑' i, scalarPVMSetFnB E x (f i) (hf i) := by
  intro g hg hg_disj
  simp only [scalarPVMSetFnB]
  have hhas := E.hasSum_norm_sq_proj g hg hg_disj x
  set F : ℕ → ℝ := fun i =>
    ‖(E.proj (g i) (hg i)).toClm x‖ * ‖(E.proj (g i) (hg i)).toClm x‖
    with hF_def
  calc ENNReal.ofReal
        (‖(E.proj (⋃ i, g i) (MeasurableSet.iUnion hg)).toClm x‖ *
          ‖(E.proj (⋃ i, g i) (MeasurableSet.iUnion hg)).toClm x‖)
      = ENNReal.ofReal (∑' i, F i) := by rw [hhas.tsum_eq]
    _ = ∑' i, ENNReal.ofReal (F i) :=
        ENNReal.ofReal_tsum_of_nonneg (fun n => mul_self_nonneg _)
          hhas.summable

noncomputable def scalarPVMMeasureB (E : BorelPVM H) (x : H) :
    MeasureTheory.Measure ℝ :=
  Measure.ofMeasurable (scalarPVMSetFnB E x)
    (scalarPVMSetFnB_empty E x) (scalarPVMSetFnB_iUnion E x)

theorem scalarPVMMeasureB_apply (E : BorelPVM H) (x : H)
    (S : Set ℝ) (hS : MeasurableSet S) :
    scalarPVMMeasureB E x S =
    ENNReal.ofReal (‖(E.proj S hS).toClm x‖ * ‖(E.proj S hS).toClm x‖) := by
  unfold scalarPVMMeasureB
  rw [Measure.ofMeasurable_apply S hS]
  rfl

theorem scalarPVMMeasureB_eq_re_inner (E : BorelPVM H) (x : H)
    (S : Set ℝ) (hS : MeasurableSet S) :
    scalarPVMMeasureB E x S =
    ENNReal.ofReal (RCLike.re (@inner ℂ H _ x ((E.proj S hS).toClm x))) := by
  rw [scalarPVMMeasureB_apply E x S hS]
  congr 1
  calc ‖(E.proj S hS).toClm x‖ * ‖(E.proj S hS).toClm x‖
      = RCLike.re (@inner ℂ H _ ((E.proj S hS).toClm x)
          ((E.proj S hS).toClm x)) := by
        rw [inner_self_eq_norm_mul_norm]
    _ = RCLike.re (@inner ℂ H _ x ((E.proj S hS).toClm
          ((E.proj S hS).toClm x))) := by
        rw [(E.proj S hS).self_adjoint]
    _ = RCLike.re (@inner ℂ H _ x ((E.proj S hS).toClm x)) := by
        rw [(E.proj S hS).apply_apply]

theorem scalarPVMMeasureB_empty (E : BorelPVM H) (x : H) :
    scalarPVMMeasureB E x ∅ = 0 :=
  measure_empty

theorem scalarPVMMeasureB_univ (E : BorelPVM H) (x : H) :
    scalarPVMMeasureB E x univ = ENNReal.ofReal (‖x‖ * ‖x‖) := by
  rw [scalarPVMMeasureB_apply E x univ MeasurableSet.univ, E.proj_univ]
  simp [OrthogonalProjection.id]

instance scalarPVMMeasureB_isFiniteMeasure (E : BorelPVM H) (x : H) :
    IsFiniteMeasure (scalarPVMMeasureB E x) where
  measure_univ_lt_top := by
    rw [scalarPVMMeasureB_univ]
    exact ENNReal.ofReal_lt_top

theorem scalarPVMMeasureB_smul (E : BorelPVM H) (c : ℂ) (x : H)
    (S : Set ℝ) (hS : MeasurableSet S) :
    scalarPVMMeasureB E (c • x) S =
    ENNReal.ofReal (‖c‖ * ‖c‖) * scalarPVMMeasureB E x S := by
  rw [scalarPVMMeasureB_apply E (c • x) S hS, scalarPVMMeasureB_apply E x S hS,
    ← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg c) (norm_nonneg c))]
  congr 1
  simp only [map_smul, norm_smul]
  ring

theorem scalarPVMMeasureB_parallelogram (E : BorelPVM H) (x y : H)
    (S : Set ℝ) (hS : MeasurableSet S) :
    scalarPVMMeasureB E (x + y) S + scalarPVMMeasureB E (x - y) S =
    2 * (scalarPVMMeasureB E x S + scalarPVMMeasureB E y S) := by
  rw [scalarPVMMeasureB_apply E (x + y) S hS,
    scalarPVMMeasureB_apply E (x - y) S hS,
    scalarPVMMeasureB_apply E x S hS, scalarPVMMeasureB_apply E y S hS]
  simp only [map_add, map_sub]
  rw [← ENNReal.ofReal_add (mul_self_nonneg _) (mul_self_nonneg _),
    parallelogram_law_with_norm_mul ℂ,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_ofNat,
    ENNReal.ofReal_add (mul_self_nonneg _) (mul_self_nonneg _)]

theorem inner_proj_collapse (E : BorelPVM H) (x y : H) {S : Set ℝ}
    (hS : MeasurableSet S) :
    @inner ℂ H _ x ((E.proj S hS).toClm y) =
    @inner ℂ H _ ((E.proj S hS).toClm x) ((E.proj S hS).toClm y) := by
  rw [(E.proj S hS).self_adjoint x ((E.proj S hS).toClm y),
    (E.proj S hS).apply_apply y]

theorem inner_proj_eq_polarization (E : BorelPVM H) (x y : H) {S : Set ℝ}
    (hS : MeasurableSet S) :
    @inner ℂ H _ x ((E.proj S hS).toClm y) =
    ((‖(E.proj S hS).toClm (x + y)‖ : ℂ) ^ 2 -
        (‖(E.proj S hS).toClm (x - y)‖ : ℂ) ^ 2 +
      ((‖(E.proj S hS).toClm (x - Complex.I • y)‖ : ℂ) ^ 2 -
        (‖(E.proj S hS).toClm (x + Complex.I • y)‖ : ℂ) ^ 2) *
        Complex.I) / 4 := by
  rw [E.inner_proj_collapse x y hS,
    inner_eq_sum_norm_sq_div_four ((E.proj S hS).toClm x)
      ((E.proj S hS).toClm y)]
  simp only [map_add, map_sub, map_smul]
  rfl

theorem scalarPVMMeasureB_polarization (E : BorelPVM H) (x y : H)
    {S : Set ℝ} (hS : MeasurableSet S) :
    @inner ℂ H _ x ((E.proj S hS).toClm y) =
    (((scalarPVMMeasureB E (x + y) S).toReal : ℂ) -
        ((scalarPVMMeasureB E (x - y) S).toReal : ℂ) +
      (((scalarPVMMeasureB E (x - Complex.I • y) S).toReal : ℂ) -
        ((scalarPVMMeasureB E (x + Complex.I • y) S).toReal : ℂ)) *
        Complex.I) / 4 := by
  have hμ : ∀ v : H, (scalarPVMMeasureB E v S).toReal =
      ‖(E.proj S hS).toClm v‖ ^ 2 := by
    intro v
    rw [scalarPVMMeasureB_apply E v S hS,
      ENNReal.toReal_ofReal (mul_self_nonneg _)]
    ring
  rw [E.inner_proj_eq_polarization x y hS, hμ (x + y), hμ (x - y),
    hμ (x - Complex.I • y), hμ (x + Complex.I • y)]
  push_cast
  ring

theorem inner_proj_conj_symm (E : BorelPVM H) (x y : H) {S : Set ℝ}
    (hS : MeasurableSet S) :
    @inner ℂ H _ y ((E.proj S hS).toClm x) =
    (starRingEnd ℂ) (@inner ℂ H _ x ((E.proj S hS).toClm y)) := by
  rw [inner_conj_symm ((E.proj S hS).toClm y) x,
    (E.proj S hS).self_adjoint y x]

theorem inner_proj_pair_add (E : BorelPVM H) {S T : Set ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hST : Disjoint S T)
    (x y : H) :
    @inner ℂ H _ x ((E.proj (S ∪ T) (hS.union hT)).toClm y) =
    @inner ℂ H _ x ((E.proj S hS).toClm y) +
      @inner ℂ H _ x ((E.proj T hT).toClm y) := by
  rw [E.proj_pair_add hS hT hST y, inner_add_right]

theorem hasSum_inner_proj (E : BorelPVM H) (f : ℕ → Set ℝ)
    (hf : ∀ i, MeasurableSet (f i)) (hf_disj : Pairwise (Disjoint on f))
    (x y : H) :
    HasSum (fun i => @inner ℂ H _ x ((E.proj (f i) (hf i)).toClm y))
      (@inner ℂ H _ x
        ((E.proj (⋃ i, f i) (MeasurableSet.iUnion hf)).toClm y)) := by
  have hA := Complex.hasSum_ofReal.mpr
    (E.hasSum_norm_sq_proj f hf hf_disj (x + y))
  have hB := Complex.hasSum_ofReal.mpr
    (E.hasSum_norm_sq_proj f hf hf_disj (x - y))
  have hC := Complex.hasSum_ofReal.mpr
    (E.hasSum_norm_sq_proj f hf hf_disj (x - Complex.I • y))
  have hD := Complex.hasSum_ofReal.mpr
    (E.hasSum_norm_sq_proj f hf hf_disj (x + Complex.I • y))
  have hcomb :=
    (((hA.sub hB).add ((hC.sub hD).mul_right Complex.I)).div_const 4)
  convert hcomb using 2 with i
  · rw [E.inner_proj_eq_polarization x y (hf i)]; push_cast; ring
  · rw [E.inner_proj_eq_polarization x y (MeasurableSet.iUnion hf)]
    push_cast; ring

private noncomputable def offDiagSetFnB (E : BorelPVM H) (x y : H) :
    Set ℝ → ℂ :=
  fun S =>
    letI := Classical.propDecidable (MeasurableSet S)
    if hS : MeasurableSet S then @inner ℂ H _ x ((E.proj S hS).toClm y)
    else 0

private theorem offDiagSetFnB_empty (E : BorelPVM H) (x y : H) :
    offDiagSetFnB E x y ∅ = 0 := by
  unfold offDiagSetFnB
  rw [dif_pos MeasurableSet.empty, E.proj_empty]
  simp [OrthogonalProjection.zero, inner_zero_right]

private theorem offDiagSetFnB_not_measurable (E : BorelPVM H) (x y : H)
    {S : Set ℝ} (hS : ¬ MeasurableSet S) : offDiagSetFnB E x y S = 0 := by
  unfold offDiagSetFnB
  rw [dif_neg hS]

private theorem offDiagSetFnB_apply (E : BorelPVM H) (x y : H)
    {S : Set ℝ} (hS : MeasurableSet S) :
    offDiagSetFnB E x y S = @inner ℂ H _ x ((E.proj S hS).toClm y) := by
  unfold offDiagSetFnB
  rw [dif_pos hS]

private theorem offDiagSetFnB_iUnion (E : BorelPVM H) (x y : H)
    {f : ℕ → Set ℝ} (hf : ∀ i, MeasurableSet (f i))
    (hf_disj : Pairwise (Disjoint on f)) :
    HasSum (fun i => offDiagSetFnB E x y (f i))
      (offDiagSetFnB E x y (⋃ i, f i)) := by
  rw [offDiagSetFnB_apply E x y (MeasurableSet.iUnion hf)]
  have hfun : (fun i => offDiagSetFnB E x y (f i))
            = (fun i => @inner ℂ H _ x ((E.proj (f i) (hf i)).toClm y)) := by
    funext i
    exact offDiagSetFnB_apply E x y (hf i)
  rw [hfun]
  exact E.hasSum_inner_proj f hf hf_disj x y

noncomputable def offDiagComplexMeasureB (E : BorelPVM H) (x y : H) :
    MeasureTheory.ComplexMeasure ℝ where
  measureOf' := offDiagSetFnB E x y
  empty' := offDiagSetFnB_empty E x y
  not_measurable' _ hS := offDiagSetFnB_not_measurable E x y hS
  m_iUnion' _ hf hf_disj := offDiagSetFnB_iUnion E x y hf hf_disj

theorem offDiagComplexMeasureB_apply (E : BorelPVM H) (x y : H)
    {S : Set ℝ} (hS : MeasurableSet S) :
    offDiagComplexMeasureB E x y S =
    @inner ℂ H _ x ((E.proj S hS).toClm y) :=
  offDiagSetFnB_apply E x y hS

theorem scalarPVMMeasureB_smul_measure (E : BorelPVM H) (c : ℂ) (x : H) :
    scalarPVMMeasureB E (c • x) =
    (ENNReal.ofReal (‖c‖ * ‖c‖)) • scalarPVMMeasureB E x := by
  ext S hS
  rw [Measure.smul_apply, smul_eq_mul, scalarPVMMeasureB_smul E c x S hS]

theorem integral_scalarPVMMeasureB_smul (E : BorelPVM H) (c : ℂ) (x : H)
    (f : ℝ → ℂ) :
    ∫ t, f t ∂(scalarPVMMeasureB E (c • x)) =
      (‖c‖ * ‖c‖ : ℝ) • ∫ t, f t ∂(scalarPVMMeasureB E x) := by
  rw [scalarPVMMeasureB_smul_measure E c x, integral_smul_measure]
  congr 1
  exact ENNReal.toReal_ofReal (by positivity)

theorem scalarPVMMeasureB_integrable_of_bounded (E : BorelPVM H) (v : H)
    {f : ℝ → ℂ} {C : ℝ}
    (hf_meas : AEStronglyMeasurable f (scalarPVMMeasureB E v))
    (hf_bdd : ∀ t, ‖f t‖ ≤ C) :
    Integrable f (scalarPVMMeasureB E v) :=
  (integrable_const C).mono' hf_meas (Filter.Eventually.of_forall hf_bdd)

theorem scalarPVMMeasureB_parallelogram_measure (E : BorelPVM H) (x y : H) :
    scalarPVMMeasureB E (x + y) + scalarPVMMeasureB E (x - y) =
    (2 : ENNReal) • (scalarPVMMeasureB E x + scalarPVMMeasureB E y) := by
  ext S hS
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  exact scalarPVMMeasureB_parallelogram E x y S hS

theorem integral_scalarPVMMeasureB_parallelogram (E : BorelPVM H)
    (x y : H) (f : ℝ → ℂ)
    (h₁ : Integrable f (scalarPVMMeasureB E (x + y)))
    (h₂ : Integrable f (scalarPVMMeasureB E (x - y)))
    (h₃ : Integrable f (scalarPVMMeasureB E x))
    (h₄ : Integrable f (scalarPVMMeasureB E y)) :
    (∫ t, f t ∂(scalarPVMMeasureB E (x + y))) +
      (∫ t, f t ∂(scalarPVMMeasureB E (x - y))) =
    2 * ((∫ t, f t ∂(scalarPVMMeasureB E x)) +
      (∫ t, f t ∂(scalarPVMMeasureB E y))) := by
  rw [← integral_add_measure h₁ h₂,
    scalarPVMMeasureB_parallelogram_measure E x y,
    integral_smul_measure, ← integral_add_measure h₃ h₄,
    ENNReal.toReal_ofNat]
  rw [two_smul (R := ℝ), two_mul]

theorem integral_scalarPVMMeasureB_parallelogram_of_bounded (E : BorelPVM H)
    (x y : H) {f : ℝ → ℂ} {C : ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∀ t, ‖f t‖ ≤ C) :
    (∫ t, f t ∂(scalarPVMMeasureB E (x + y))) +
      (∫ t, f t ∂(scalarPVMMeasureB E (x - y))) =
    2 * ((∫ t, f t ∂(scalarPVMMeasureB E x)) +
      (∫ t, f t ∂(scalarPVMMeasureB E y))) :=
  integral_scalarPVMMeasureB_parallelogram E x y f
    (scalarPVMMeasureB_integrable_of_bounded E _
      hf_meas.aestronglyMeasurable hf_bdd)
    (scalarPVMMeasureB_integrable_of_bounded E _
      hf_meas.aestronglyMeasurable hf_bdd)
    (scalarPVMMeasureB_integrable_of_bounded E _
      hf_meas.aestronglyMeasurable hf_bdd)
    (scalarPVMMeasureB_integrable_of_bounded E _
      hf_meas.aestronglyMeasurable hf_bdd)

noncomputable def offDiagIntegralB (E : BorelPVM H) (f : ℝ → ℂ) (x y : H) :
    ℂ :=
  ((∫ t, f t ∂(scalarPVMMeasureB E (x + y))) -
      (∫ t, f t ∂(scalarPVMMeasureB E (x - y)))
    + ((∫ t, f t ∂(scalarPVMMeasureB E (x - Complex.I • y)))
        - (∫ t, f t ∂(scalarPVMMeasureB E (x + Complex.I • y))))
      * Complex.I) / 4

theorem offDiagIntegralB_indicator (E : BorelPVM H) (x y : H)
    {S : Set ℝ} (hS : MeasurableSet S) :
    offDiagIntegralB E (fun t => S.indicator (fun _ => (1 : ℂ)) t) x y =
    @inner ℂ H _ x ((E.proj S hS).toClm y) := by
  have hint : ∀ v : H,
      (∫ t, S.indicator (fun _ => (1 : ℂ)) t ∂(scalarPVMMeasureB E v))
        = ((scalarPVMMeasureB E v S).toReal : ℂ) := by
    intro v
    rw [integral_indicator_const (1 : ℂ) hS, MeasureTheory.measureReal_def]
    change (((scalarPVMMeasureB E v) S).toReal • (1 : ℂ)) =
      (((scalarPVMMeasureB E v) S).toReal : ℂ)
    simp [RCLike.real_smul_eq_coe_mul]
  simp only [offDiagIntegralB, hint]
  exact (scalarPVMMeasureB_polarization E x y hS).symm

theorem offDiagIntegralB_indicator_eq_measure (E : BorelPVM H) (x y : H)
    {S : Set ℝ} (hS : MeasurableSet S) :
    offDiagIntegralB E (fun t => S.indicator (fun _ => (1 : ℂ)) t) x y =
    offDiagComplexMeasureB E x y S := by
  rw [offDiagIntegralB_indicator E x y hS,
    offDiagComplexMeasureB_apply E x y hS]

theorem offDiagIntegralB_smul (E : BorelPVM H) (c : ℂ) (f : ℝ → ℂ)
    (x y : H) :
    offDiagIntegralB E (fun t => c • f t) x y =
    c • offDiagIntegralB E f x y := by
  simp only [offDiagIntegralB]
  rw [integral_smul c f, integral_smul c f, integral_smul c f,
    integral_smul c f]
  simp only [smul_eq_mul]
  ring

theorem offDiagIntegralB_zero (E : BorelPVM H) (x y : H) :
    offDiagIntegralB E (fun _ => (0 : ℂ)) x y = 0 := by
  unfold offDiagIntegralB
  simp [integral_zero]

theorem offDiagIntegralB_add (E : BorelPVM H) (f g : ℝ → ℂ) (x y : H)
    (hf₁ : Integrable f (scalarPVMMeasureB E (x + y)))
    (hg₁ : Integrable g (scalarPVMMeasureB E (x + y)))
    (hf₂ : Integrable f (scalarPVMMeasureB E (x - y)))
    (hg₂ : Integrable g (scalarPVMMeasureB E (x - y)))
    (hf₃ : Integrable f (scalarPVMMeasureB E (x - Complex.I • y)))
    (hg₃ : Integrable g (scalarPVMMeasureB E (x - Complex.I • y)))
    (hf₄ : Integrable f (scalarPVMMeasureB E (x + Complex.I • y)))
    (hg₄ : Integrable g (scalarPVMMeasureB E (x + Complex.I • y))) :
    offDiagIntegralB E (fun t => f t + g t) x y =
    offDiagIntegralB E f x y + offDiagIntegralB E g x y := by
  simp only [offDiagIntegralB]
  rw [integral_add hf₁ hg₁, integral_add hf₂ hg₂, integral_add hf₃ hg₃,
    integral_add hf₄ hg₄]
  ring

theorem offDiagIntegralB_sub (E : BorelPVM H) (f g : ℝ → ℂ) (x y : H)
    (hf₁ : Integrable f (scalarPVMMeasureB E (x + y)))
    (hg₁ : Integrable g (scalarPVMMeasureB E (x + y)))
    (hf₂ : Integrable f (scalarPVMMeasureB E (x - y)))
    (hg₂ : Integrable g (scalarPVMMeasureB E (x - y)))
    (hf₃ : Integrable f (scalarPVMMeasureB E (x - Complex.I • y)))
    (hg₃ : Integrable g (scalarPVMMeasureB E (x - Complex.I • y)))
    (hf₄ : Integrable f (scalarPVMMeasureB E (x + Complex.I • y)))
    (hg₄ : Integrable g (scalarPVMMeasureB E (x + Complex.I • y))) :
    offDiagIntegralB E (fun t => f t - g t) x y =
    offDiagIntegralB E f x y - offDiagIntegralB E g x y := by
  simp only [offDiagIntegralB]
  rw [integral_sub hf₁ hg₁, integral_sub hf₂ hg₂, integral_sub hf₃ hg₃,
    integral_sub hf₄ hg₄]
  ring

theorem offDiagIntegralB_add_of_bounded (E : BorelPVM H) (f g : ℝ → ℂ)
    (x y : H) {Cf Cg : ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_bdd : ∀ t, ‖f t‖ ≤ Cf) (hg_bdd : ∀ t, ‖g t‖ ≤ Cg) :
    offDiagIntegralB E (fun t => f t + g t) x y =
    offDiagIntegralB E f x y + offDiagIntegralB E g x y :=
  offDiagIntegralB_add E f g x y
    (scalarPVMMeasureB_integrable_of_bounded E _
      hf_meas.aestronglyMeasurable hf_bdd)
    (scalarPVMMeasureB_integrable_of_bounded E _
      hg_meas.aestronglyMeasurable hg_bdd)
    (scalarPVMMeasureB_integrable_of_bounded E _
      hf_meas.aestronglyMeasurable hf_bdd)
    (scalarPVMMeasureB_integrable_of_bounded E _
      hg_meas.aestronglyMeasurable hg_bdd)
    (scalarPVMMeasureB_integrable_of_bounded E _
      hf_meas.aestronglyMeasurable hf_bdd)
    (scalarPVMMeasureB_integrable_of_bounded E _
      hg_meas.aestronglyMeasurable hg_bdd)
    (scalarPVMMeasureB_integrable_of_bounded E _
      hf_meas.aestronglyMeasurable hf_bdd)
    (scalarPVMMeasureB_integrable_of_bounded E _
      hg_meas.aestronglyMeasurable hg_bdd)

theorem offDiagIntegralB_sub_of_bounded (E : BorelPVM H) (f g : ℝ → ℂ)
    (x y : H) {Cf Cg : ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_bdd : ∀ t, ‖f t‖ ≤ Cf) (hg_bdd : ∀ t, ‖g t‖ ≤ Cg) :
    offDiagIntegralB E (fun t => f t - g t) x y =
    offDiagIntegralB E f x y - offDiagIntegralB E g x y :=
  offDiagIntegralB_sub E f g x y
    (scalarPVMMeasureB_integrable_of_bounded E _
      hf_meas.aestronglyMeasurable hf_bdd)
    (scalarPVMMeasureB_integrable_of_bounded E _
      hg_meas.aestronglyMeasurable hg_bdd)
    (scalarPVMMeasureB_integrable_of_bounded E _
      hf_meas.aestronglyMeasurable hf_bdd)
    (scalarPVMMeasureB_integrable_of_bounded E _
      hg_meas.aestronglyMeasurable hg_bdd)
    (scalarPVMMeasureB_integrable_of_bounded E _
      hf_meas.aestronglyMeasurable hf_bdd)
    (scalarPVMMeasureB_integrable_of_bounded E _
      hg_meas.aestronglyMeasurable hg_bdd)
    (scalarPVMMeasureB_integrable_of_bounded E _
      hf_meas.aestronglyMeasurable hf_bdd)
    (scalarPVMMeasureB_integrable_of_bounded E _
      hg_meas.aestronglyMeasurable hg_bdd)

theorem offDiagIntegralB_indicator_add_right (E : BorelPVM H)
    (x y₁ y₂ : H) {S : Set ℝ} (hS : MeasurableSet S) :
    offDiagIntegralB E (fun t => S.indicator (fun _ => (1 : ℂ)) t) x
      (y₁ + y₂) =
    offDiagIntegralB E (fun t => S.indicator (fun _ => (1 : ℂ)) t) x y₁ +
    offDiagIntegralB E (fun t => S.indicator (fun _ => (1 : ℂ)) t) x y₂ := by
  rw [offDiagIntegralB_indicator E x (y₁ + y₂) hS,
    offDiagIntegralB_indicator E x y₁ hS,
    offDiagIntegralB_indicator E x y₂ hS, map_add, inner_add_right]

theorem offDiagIntegralB_indicator_smul_right (E : BorelPVM H)
    (c : ℂ) (x y : H) {S : Set ℝ} (hS : MeasurableSet S) :
    offDiagIntegralB E (fun t => S.indicator (fun _ => (1 : ℂ)) t) x
      (c • y) =
    c • offDiagIntegralB E (fun t => S.indicator (fun _ => (1 : ℂ)) t) x
      y := by
  rw [offDiagIntegralB_indicator E x (c • y) hS,
    offDiagIntegralB_indicator E x y hS, map_smul, inner_smul_right,
    smul_eq_mul]

theorem offDiagIntegralB_indicator_conj_symm (E : BorelPVM H) (x y : H)
    {S : Set ℝ} (hS : MeasurableSet S) :
    offDiagIntegralB E (fun t => S.indicator (fun _ => (1 : ℂ)) t) y x =
    (starRingEnd ℂ)
      (offDiagIntegralB E (fun t => S.indicator (fun _ => (1 : ℂ)) t)
        x y) := by
  rw [offDiagIntegralB_indicator E y x hS,
    offDiagIntegralB_indicator E x y hS]
  exact E.inner_proj_conj_symm x y hS

theorem offDiagIntegralB_indicator_add_left (E : BorelPVM H)
    (x₁ x₂ y : H) {S : Set ℝ} (hS : MeasurableSet S) :
    offDiagIntegralB E (fun t => S.indicator (fun _ => (1 : ℂ)) t)
      (x₁ + x₂) y =
    offDiagIntegralB E (fun t => S.indicator (fun _ => (1 : ℂ)) t) x₁ y +
    offDiagIntegralB E (fun t => S.indicator (fun _ => (1 : ℂ)) t) x₂ y := by
  rw [offDiagIntegralB_indicator E (x₁ + x₂) y hS,
    offDiagIntegralB_indicator E x₁ y hS,
    offDiagIntegralB_indicator E x₂ y hS, inner_add_left]

theorem offDiagIntegralB_indicator_smul_left (E : BorelPVM H)
    (c : ℂ) (x y : H) {S : Set ℝ} (hS : MeasurableSet S) :
    offDiagIntegralB E (fun t => S.indicator (fun _ => (1 : ℂ)) t)
      (c • x) y =
    (starRingEnd ℂ) c •
      offDiagIntegralB E (fun t => S.indicator (fun _ => (1 : ℂ)) t)
        x y := by
  rw [offDiagIntegralB_indicator E (c • x) y hS,
    offDiagIntegralB_indicator E x y hS, inner_smul_left, smul_eq_mul]

def stepApprox (E : BorelPVM H) (f : ℝ → ℂ) (n : ℕ) : H →L[ℂ] H :=
  let N := 2^n
  Finset.sum (Finset.range (2 * n * N)) (fun k =>
    let ik := (-(n : ℤ) * N + k : ℤ)
    let val := (ik : ℝ) / N
    (f val) • (E.proj (Ico val (val + 1/N)) measurableSet_Ico).toClm)

@[simp]
theorem stepApprox_zero (E : BorelPVM H) (n : ℕ) :
    stepApprox E (fun _ => (0 : ℂ)) n = 0 := by
  simp [stepApprox]

theorem stepApprox_congr (E : BorelPVM H)
    (f g : ℝ → ℂ) (n : ℕ)
    (h : ∀ k ∈ Finset.range (2 * n * 2 ^ n),
      f ((↑(-(n : ℤ) * (2 : ℤ) ^ n + ↑k) : ℝ) / (2 : ℝ) ^ n) =
      g ((↑(-(n : ℤ) * (2 : ℤ) ^ n + ↑k) : ℝ) / (2 : ℝ) ^ n)) :
    stepApprox E f n = stepApprox E g n := by
  simp only [stepApprox]
  apply Finset.sum_congr rfl
  intro k hk
  have hfg := h k hk
  congr 1
  convert hfg using 2 <;> push_cast <;> ring

theorem stepApprox_add (E : BorelPVM H)
    (f g : ℝ → ℂ) (n : ℕ) :
    stepApprox E (f + g) n = stepApprox E f n + stepApprox E g n := by
  simp only [stepApprox, Pi.add_apply, add_smul, ← Finset.sum_add_distrib]

theorem stepApprox_smul (E : BorelPVM H)
    (c : ℂ) (f : ℝ → ℂ) (n : ℕ) :
    stepApprox E (c • f) n = c • stepApprox E f n := by
  simp only [stepApprox, Pi.smul_apply, smul_eq_mul, mul_smul,
    Finset.smul_sum]

theorem stepApprox_neg (E : BorelPVM H)
    (f : ℝ → ℂ) (n : ℕ) :
    stepApprox E (-f) n = -stepApprox E f n := by
  simp only [stepApprox, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]

theorem stepApprox_sub' (E : BorelPVM H)
    (f g : ℝ → ℂ) (n : ℕ) :
    stepApprox E (f - g) n = stepApprox E f n - stepApprox E g n := by
  simp only [sub_eq_add_neg, stepApprox_add, stepApprox_neg]

def pushforward (E : BorelPVM H) (f : ℝ → ℝ) (hf : Measurable f) : BorelPVM H where
  proj S hS := E.proj (f ⁻¹' S) (hf hS)
  proj_empty := by
    have : f ⁻¹' (∅ : Set ℝ) = (∅ : Set ℝ) := Set.preimage_empty
    rw [proj_congr E this (hf MeasurableSet.empty) MeasurableSet.empty]
    exact E.proj_empty
  proj_univ := by
    have : f ⁻¹' (univ : Set ℝ) = (univ : Set ℝ) := Set.preimage_univ
    rw [proj_congr E this (hf MeasurableSet.univ) MeasurableSet.univ]
    exact E.proj_univ
  proj_inter := by
    intro S U hS hU
    have hpre : f ⁻¹' (S ∩ U) = (f ⁻¹' S) ∩ (f ⁻¹' U) := Set.preimage_inter
    rw [proj_congr E hpre (hf (hS.inter hU)) ((hf hS).inter (hf hU))]
    exact E.proj_inter _ _ (hf hS) (hf hU)
  proj_iUnion_disjoint := by
    intro g hg hd x
    have hpre : f ⁻¹' (⋃ i, g i) = ⋃ i, f ⁻¹' (g i) := Set.preimage_iUnion
    have hdis : Pairwise (Function.onFun Disjoint (fun i => f ⁻¹' (g i))) := by
      intro i j hij
      simp only [Function.onFun]
      rw [Set.disjoint_iff_inter_eq_empty, ← Set.preimage_inter]
      have h := hd hij
      simp only [Function.onFun] at h
      rw [h.inter_eq, Set.preimage_empty]
    have hmain := E.proj_iUnion_disjoint (fun i => f ⁻¹' (g i)) (fun i => hf (hg i)) hdis x
    rw [proj_congr E hpre (hf (MeasurableSet.iUnion hg))
      (MeasurableSet.iUnion (fun i => hf (hg i)))]
    exact hmain

@[simp]
theorem pushforward_proj (E : BorelPVM H) (f : ℝ → ℝ) (hf : Measurable f)
    (S : Set ℝ) (hS : MeasurableSet S) :
    (E.pushforward f hf).proj S hS = E.proj (f ⁻¹' S) (hf hS) := rfl

theorem pushforward_proj_eq_zero_of_disjoint_range (E : BorelPVM H) (f : ℝ → ℝ)
    (hf : Measurable f) {S : Set ℝ} (hS : MeasurableSet S)
    (h : Disjoint (Set.range f) S) :
    (E.pushforward f hf).proj S hS = OrthogonalProjection.zero := by
  have hemp : f ⁻¹' S = (∅ : Set ℝ) := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro t ht
    exact Set.disjoint_left.mp h ⟨t, rfl⟩ ht
  rw [pushforward_proj]
  exact (proj_congr E hemp (hf hS) MeasurableSet.empty).trans E.proj_empty

theorem pushforward_collapses_outside_bound (E : BorelPVM H) (f : ℝ → ℝ)
    (hf : Measurable f) {r : ℝ} (hr : ∀ t, |f t| < r)
    {S : Set ℝ} (hS : MeasurableSet S) (hS' : ∀ s ∈ S, r ≤ |s|) :
    (E.pushforward f hf).proj S hS = OrthogonalProjection.zero := by
  refine pushforward_proj_eq_zero_of_disjoint_range E f hf hS ?_
  rw [Set.disjoint_left]
  rintro s ⟨t, rfl⟩ hmem
  exact absurd (hS' _ hmem) (not_le.mpr (hr t))

theorem abs_boundedTransformSymbol_lt_one (t : ℝ) :
    |t / Real.sqrt (1 + t ^ 2)| < 1 := by
  have hpos : (0 : ℝ) < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [abs_div, abs_of_pos hpos, div_lt_one hpos, Real.lt_sqrt (abs_nonneg t), sq_abs]
  linarith

theorem pushforward_boundedTransformSymbol_collapses (E : BorelPVM H)
    (hm : Measurable (fun t : ℝ => t / Real.sqrt (1 + t ^ 2)))
    {S : Set ℝ} (hS : MeasurableSet S) (hS' : ∀ s ∈ S, 1 ≤ |s|) :
    (E.pushforward (fun t : ℝ => t / Real.sqrt (1 + t ^ 2)) hm).proj S hS
      = OrthogonalProjection.zero :=
  pushforward_collapses_outside_bound E _ hm
    (fun t => abs_boundedTransformSymbol_lt_one t) hS hS'

theorem scalarPVMMeasureB_pushforward (E : BorelPVM H) (f : ℝ → ℝ)
    (hf : Measurable f) (x : H) :
    scalarPVMMeasureB (E.pushforward f hf) x
      = MeasureTheory.Measure.map f (scalarPVMMeasureB E x) := by
  refine MeasureTheory.Measure.ext (fun S hS => ?_)
  rw [scalarPVMMeasureB_apply _ x S hS, MeasureTheory.Measure.map_apply hf hS,
    scalarPVMMeasureB_apply E x (f ⁻¹' S) (hf hS)]
  rfl

theorem integral_scalarPVMMeasureB_pushforward (E : BorelPVM H) (f : ℝ → ℝ)
    (hf : Measurable f) (x : H) {g : ℝ → ℝ}
    (hg : MeasureTheory.AEStronglyMeasurable g
      (MeasureTheory.Measure.map f (scalarPVMMeasureB E x))) :
    ∫ t, g t ∂(scalarPVMMeasureB (E.pushforward f hf) x)
      = ∫ t, g (f t) ∂(scalarPVMMeasureB E x) := by
  rw [scalarPVMMeasureB_pushforward E f hf x]
  exact MeasureTheory.integral_map hf.aemeasurable hg

theorem integral_scalarPVMMeasureB_pushforward_of_measurable (E : BorelPVM H)
    (f : ℝ → ℝ) (hf : Measurable f) (x : H) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ t, g t ∂(scalarPVMMeasureB (E.pushforward f hf) x)
      = ∫ t, g (f t) ∂(scalarPVMMeasureB E x) :=
  integral_scalarPVMMeasureB_pushforward E f hf x hg.aestronglyMeasurable

theorem scalarPVMMeasureB_pushforward_univ (E : BorelPVM H) (f : ℝ → ℝ)
    (hf : Measurable f) (x : H) :
    scalarPVMMeasureB (E.pushforward f hf) x Set.univ
      = scalarPVMMeasureB E x Set.univ := by
  rw [scalarPVMMeasureB_pushforward E f hf x,
    MeasureTheory.Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ]

end BorelPVM

def ProjectionValuedMeasure.toBorelPVM (E : ProjectionValuedMeasure H) :
    BorelPVM H where
  proj S _ := E.proj S
  proj_empty := E.proj_empty
  proj_univ := E.proj_univ
  proj_inter S T _ _ := E.proj_inter S T
  proj_iUnion_disjoint f _ hdisj x := E.proj_iUnion_disjoint f hdisj x

@[simp]
theorem ProjectionValuedMeasure.toBorelPVM_proj (E : ProjectionValuedMeasure H)
    (S : Set ℝ) (hS : MeasurableSet S) :
    E.toBorelPVM.proj S hS = E.proj S := rfl

section Probes

example (E : ProjectionValuedMeasure H) (x : H) (S : Set ℝ)
    (hS : MeasurableSet S) :
    E.toBorelPVM.scalarPVMMeasureB x S =
    ProjectionValuedMeasure.scalarPVMMeasure E x S := by
  rw [BorelPVM.scalarPVMMeasureB_apply _ x S hS,
    ProjectionValuedMeasure.scalarPVMMeasure_apply E x S hS]
  rfl

example (E : ProjectionValuedMeasure H) (x y : H) (S : Set ℝ)
    (hS : MeasurableSet S) :
    BorelPVM.offDiagComplexMeasureB E.toBorelPVM x y S =
    ProjectionValuedMeasure.offDiagComplexMeasure E x y S := by
  rw [BorelPVM.offDiagComplexMeasureB_apply _ x y hS,
    ProjectionValuedMeasure.offDiagComplexMeasure_apply E x y hS]
  rfl

example (E : ProjectionValuedMeasure H) (f : ℝ → ℂ) (n : ℕ) :
    BorelPVM.stepApprox E.toBorelPVM f n =
    ProjectionValuedMeasure.stepApprox E f n := rfl

end Probes

assert_no_sorry BorelPVM.scalarPVMMeasureB
assert_no_sorry BorelPVM.scalarPVMMeasureB_polarization
assert_no_sorry BorelPVM.offDiagComplexMeasureB
assert_no_sorry BorelPVM.offDiagIntegralB
assert_no_sorry BorelPVM.offDiagIntegralB_indicator
assert_no_sorry BorelPVM.hasSum_norm_sq_proj
assert_no_sorry BorelPVM.hasSum_inner_proj
assert_no_sorry BorelPVM.stepApprox
assert_no_sorry ProjectionValuedMeasure.toBorelPVM

assert_no_sorry BorelPVM.pushforward
assert_no_sorry BorelPVM.pushforward_proj
assert_no_sorry BorelPVM.pushforward_proj_eq_zero_of_disjoint_range
assert_no_sorry BorelPVM.pushforward_collapses_outside_bound
assert_no_sorry BorelPVM.abs_boundedTransformSymbol_lt_one
assert_no_sorry BorelPVM.pushforward_boundedTransformSymbol_collapses

assert_no_sorry BorelPVM.scalarPVMMeasureB_pushforward
assert_no_sorry BorelPVM.integral_scalarPVMMeasureB_pushforward
assert_no_sorry BorelPVM.integral_scalarPVMMeasureB_pushforward_of_measurable
assert_no_sorry BorelPVM.scalarPVMMeasureB_pushforward_univ

end PhysProof
