/-
Copyright (c) 2026 Michael R. Douglas. All rights reserved.
Released under Apache 2.0; see LICENSES/Apache-2.0.txt.

Modified for PhysProof on 2026-10-18 by Codex: imports and namespace adapted to
PhysProof's existing cylinder sigma-algebra and Lean/Mathlib v4.30.0-rc1;
the independent finite-dimensional Bochner/projective-family route is omitted.
Source: mrdouglasny/bochner, Minlos/MeasurableModification.lean,
commit 58405ecd328cf8383a1c0b53d37605fe61a0b3f6 (Apache-2.0).
-/

import PhysProof.Analysis.Measure.MinlosConcentration
import Mathlib.Topology.Bases
import Mathlib.Topology.ExtendFrom
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Encodable

/-! Measurable projection to the continuous dual — A countable dense set supports simultaneous rational linearity and seminorm bounds. -/

open BigOperators MeasureTheory Complex TopologicalSpace Classical Finsupp

noncomputable section

namespace PhysProof

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

def weakDualEmbed (E : Type*) [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] :
    WeakDual ℝ E → (E → ℝ) :=
  fun l f => (l : E →L[ℝ] ℝ) f

lemma weakDualEmbed_apply (l : WeakDual ℝ E) (f : E) :
    weakDualEmbed E l f = l f := rfl

lemma weakDualEmbed_injective : Function.Injective (weakDualEmbed E) := by
  intro l₁ l₂ h
  have : ∀ f, (l₁ : E →L[ℝ] ℝ) f = (l₂ : E →L[ℝ] ℝ) f := congr_fun h
  exact ContinuousLinearMap.ext this

lemma measurable_weakDualEmbed : Measurable (weakDualEmbed E) := by
  apply measurable_pi_lambda
  intro f
  exact WeakDual.measurable_eval f

def qLinearPaths (d : ℕ → E) : Set (E → ℝ) :=
  ⋂ (c : ℕ →₀ ℚ),
    { ω | ω (c.sum fun i a => (a : ℝ) • d i) =
      c.sum fun i a => (a : ℝ) * ω (d i) }

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
lemma qLinearPaths_measurableSet (d : ℕ → E) :
    MeasurableSet (qLinearPaths d) := by
  apply MeasurableSet.iInter; intro c
  apply measurableSet_eq_fun
  · exact measurable_pi_apply _
  · simp only [Finsupp.sum]
    apply Finset.measurable_sum
    intro i _
    exact (measurable_pi_apply (d i)).const_mul _

def boundedPaths (d : ℕ → E) (p : ℕ → Seminorm ℝ E) : Set (E → ℝ) :=
  ⋃ (s : Finset ℕ) (C : ℕ), ⋂ (c : ℕ →₀ ℚ),
    { ω | |ω (c.sum fun i a => (a : ℝ) • d i)| ≤
        (C : ℝ) * (s.sup p) (c.sum fun i a => (a : ℝ) • d i) }

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
lemma boundedPaths_measurableSet (d : ℕ → E) (p : ℕ → Seminorm ℝ E) :
    MeasurableSet (boundedPaths d p) := by
  apply MeasurableSet.iUnion; intro s
  apply MeasurableSet.iUnion; intro C
  apply MeasurableSet.iInter; intro c
  exact measurableSet_le
    ((measurable_pi_apply (c.sum fun i a => (a : ℝ) • d i)).norm) measurable_const

def goodPaths (d : ℕ → E) (p : ℕ → Seminorm ℝ E) : Set (E → ℝ) :=
  qLinearPaths d ∩ boundedPaths d p

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
lemma goodPaths_measurableSet (d : ℕ → E) (p : ℕ → Seminorm ℝ E) :
    MeasurableSet (goodPaths d p) :=
  (qLinearPaths_measurableSet d).inter (boundedPaths_measurableSet d p)

noncomputable def extensionFun [SeparableSpace E] [IsHilbertNuclear E] [Nonempty E]
    (d : ℕ → E) (_hd : DenseRange d)
    (p : ℕ → Seminorm ℝ E) (ω : E → ℝ) (_hω : ω ∈ goodPaths d p) : E → ℝ :=
  extendFrom (Set.range d) ω

omit [ContinuousSMul ℝ E] in
private lemma extensionFun_eq (d : ℕ → E) (hd : DenseRange d)
    (p : ℕ → Seminorm ℝ E) (hp_top : WithSeminorms (fun n => p n))
    (ω : E → ℝ) (hω : ω ∈ goodPaths d p) (n : ℕ)
    [SeparableSpace E] [IsHilbertNuclear E] [Nonempty E] :
    extensionFun d hd p ω hω (d n) = ω (d n) := by
  have h_cwat : ContinuousWithinAt ω (Set.range d) (d n) := by
    obtain ⟨hql, hbd⟩ := hω
    simp only [boundedPaths, Set.mem_iUnion, Set.mem_iInter, Set.mem_setOf_eq] at hbd
    obtain ⟨s, C, hC⟩ := hbd
    have h_bound : ∀ m : ℕ, |ω (d m) - ω (d n)| ≤ (C : ℝ) * (s.sup p) (d m - d n) := by
      intro m
      let c : ℕ →₀ ℚ := Finsupp.single m 1 + Finsupp.single n (-1)
      have hql_c := (Set.mem_iInter.mp hql) c
      simp only [Set.mem_setOf_eq] at hql_c
      have hbd_c := hC c
      have h1 : c.sum (fun i a => (a : ℝ) • d i) = d m - d n := by
        show (Finsupp.single m (1 : ℚ) + Finsupp.single n ((-1) : ℚ)).sum _ = _
        rw [Finsupp.sum_add_index (fun i => by simp) (fun i => by simp [add_smul]),
          Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
        simp [sub_eq_add_neg]
      have h2 : c.sum (fun i a => (a : ℝ) * ω (d i)) = ω (d m) - ω (d n) := by
        show (Finsupp.single m (1 : ℚ) + Finsupp.single n ((-1) : ℚ)).sum _ = _
        rw [Finsupp.sum_add_index (fun i => by simp) (fun i => by simp [add_mul]),
          Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
        ring
      rw [h1] at hql_c hbd_c
      rw [(hql_c.trans h2).symm]
      exact hbd_c
    show Filter.Tendsto ω (nhdsWithin (d n) (Set.range d)) (nhds (ω (d n)))
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hCε : (0 : ℝ) < (C : ℝ) + 1 := by positivity
    rw [Filter.Eventually, mem_nhdsWithin]
    have h_cont_sp : Continuous (fun x : E => (s.sup p) x) := by
      refine Seminorm.continuous_of_le ?_ (Seminorm.finset_sup_le_sum p s)
      change Continuous (fun x => FunLike.coeAddMonoidHom (Seminorm ℝ E) E (fun _ => ℝ) (∑ i ∈ s, p i) x)
      simp_rw [map_sum, Finset.sum_apply]
      exact continuous_finsetSum _ (fun i _ => hp_top.continuous_seminorm i)
    refine ⟨{x | (s.sup p) (x - d n) < ε / ((C : ℝ) + 1)},
      isOpen_lt (h_cont_sp.comp (continuous_sub_right _)) continuous_const,
      by simp only [Set.mem_setOf_eq, sub_self, map_zero]; exact div_pos hε hCε, ?_⟩
    intro x ⟨hx_U, hx_range⟩
    obtain ⟨m, rfl⟩ := hx_range
    simp only [Set.mem_setOf_eq, Real.dist_eq] at hx_U ⊢
    calc |ω (d m) - ω (d n)|
        ≤ (↑C : ℝ) * (s.sup p) (d m - d n) := h_bound m
      _ ≤ (↑C + 1) * (s.sup p) (d m - d n) := by
          apply mul_le_mul_of_nonneg_right (by linarith) (apply_nonneg _ _)
      _ < (↑C + 1) * (ε / (↑C + 1)) := by
          exact mul_lt_mul_of_pos_left hx_U hCε
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hCε)
  exact extendFrom_eq (subset_closure (Set.mem_range_self n)) h_cwat

omit [ContinuousSMul ℝ E] in
private lemma extensionFun_continuous (d : ℕ → E) (hd : DenseRange d)
    (p : ℕ → Seminorm ℝ E) (hp_top : WithSeminorms (fun n => p n))
    (ω : E → ℝ) (hω : ω ∈ goodPaths d p)
    [SeparableSpace E] [IsHilbertNuclear E] [Nonempty E] :
    Continuous (extensionFun d hd p ω hω) := by
  apply continuous_extendFrom (show Dense (Set.range d) from hd)
  intro x
  obtain ⟨hql, hbd⟩ := hω
  simp only [boundedPaths, Set.mem_iUnion, Set.mem_iInter, Set.mem_setOf_eq] at hbd
  obtain ⟨s, C, hC⟩ := hbd
  have h_bound : ∀ m n : ℕ, |ω (d m) - ω (d n)| ≤ (C : ℝ) * (s.sup p) (d m - d n) := by
    intro m n
    let c : ℕ →₀ ℚ := Finsupp.single m 1 + Finsupp.single n (-1)
    have hql_c := (Set.mem_iInter.mp hql) c
    simp only [Set.mem_setOf_eq] at hql_c
    have hbd_c := hC c
    have h1 : c.sum (fun i a => (a : ℝ) • d i) = d m - d n := by
      show (Finsupp.single m (1 : ℚ) + Finsupp.single n ((-1) : ℚ)).sum _ = _
      rw [Finsupp.sum_add_index (fun i => by simp) (fun i => by simp [add_smul]),
        Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
      simp [sub_eq_add_neg]
    have h2 : c.sum (fun i a => (a : ℝ) * ω (d i)) = ω (d m) - ω (d n) := by
      show (Finsupp.single m (1 : ℚ) + Finsupp.single n ((-1) : ℚ)).sum _ = _
      rw [Finsupp.sum_add_index (fun i => by simp) (fun i => by simp [add_mul]),
        Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
      ring
    rw [h1] at hql_c hbd_c; rw [(hql_c.trans h2).symm]; exact hbd_c
  have h_cont_sp : Continuous (fun x : E => (s.sup p) x) := by
    refine Seminorm.continuous_of_le ?_ (Seminorm.finset_sup_le_sum p s)
    change Continuous (fun x => FunLike.coeAddMonoidHom (Seminorm ℝ E) E (fun _ => ℝ) (∑ i ∈ s, p i) x)
    simp_rw [map_sum, Finset.sum_apply]
    exact continuous_finsetSum _ (fun i _ => hp_top.continuous_seminorm i)
  have h_cauchy : Cauchy (Filter.map ω (nhdsWithin x (Set.range d))) := by
    haveI : (nhdsWithin x (Set.range d)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp
        ((show Dense (Set.range d) from hd).closure_eq ▸ Set.mem_univ _)
    refine ⟨inferInstance, ?_⟩
    rw [Filter.prod_map_map_eq]
    intro V hV
    rw [Filter.mem_map]
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_uniformity_dist.mp hV
    have hCε : (0 : ℝ) < (C : ℝ) + 1 := by positivity
    set δ := ε / (2 * ((C : ℝ) + 1)) with hδ_def
    have hδ : 0 < δ := div_pos hε (mul_pos two_pos hCε)
    set A := {y : E | (s.sup p) (y - x) < δ} ∩ Set.range d
    have hA : A ∈ nhdsWithin x (Set.range d) :=
      Filter.inter_mem
        (mem_nhdsWithin_of_mem_nhds <|
          (isOpen_lt (h_cont_sp.comp (continuous_sub_right x)) continuous_const).mem_nhds
            (by simp [sub_self, map_zero, hδ]))
        self_mem_nhdsWithin
    exact Filter.mem_prod_iff.mpr ⟨A, hA, A, hA, fun ⟨a, b⟩ ⟨ha, hb⟩ => by
      obtain ⟨m, rfl⟩ := ha.2
      obtain ⟨n, rfl⟩ := hb.2
      apply hεV
      rw [Real.dist_eq]
      calc |ω (d m) - ω (d n)|
          ≤ (C : ℝ) * (s.sup p) (d m - d n) := h_bound m n
        _ ≤ ((C : ℝ) + 1) * (s.sup p) (d m - d n) := by
            apply mul_le_mul_of_nonneg_right (by linarith) (apply_nonneg _ _)
        _ ≤ ((C : ℝ) + 1) * ((s.sup p) (d m - x) + (s.sup p) (d n - x)) := by
            gcongr
            calc (s.sup p) (d m - d n)
                = (s.sup p) ((d m - x) + (x - d n)) := by congr 1; abel
              _ ≤ (s.sup p) (d m - x) + (s.sup p) (x - d n) := (s.sup p).add_le' _ _
              _ = (s.sup p) (d m - x) + (s.sup p) (d n - x) := by
                  congr 1; rw [show x - d n = -(d n - x) from by abel, map_neg_eq_map]
        _ < ((C : ℝ) + 1) * (δ + δ) := by
            apply mul_lt_mul_of_pos_left (add_lt_add ha.1 hb.1) hCε
        _ = ε := by rw [hδ_def]; field_simp; ring⟩
  exact CompleteSpace.complete h_cauchy

omit [ContinuousSMul ℝ E] in
private lemma extensionFun_map_add (d : ℕ → E) (hd : DenseRange d)
    (p : ℕ → Seminorm ℝ E) (hp_top : WithSeminorms (fun n => p n))
    (ω : E → ℝ) (hω : ω ∈ goodPaths d p)
    [SeparableSpace E] [IsHilbertNuclear E] [Nonempty E] :
    ∀ x y, extensionFun d hd p ω hω (x + y) =
      extensionFun d hd p ω hω x + extensionFun d hd p ω hω y := by
  set g := extensionFun d hd p ω hω
  have hg_cont := extensionFun_continuous d hd p hp_top ω hω
  intro x y
  have hg_eq : ∀ n, g (d n) = ω (d n) := fun n => extensionFun_eq d hd p hp_top ω hω n
  have hql := hω.1
  have hbd : ω ∈ boundedPaths d p := hω.2
  simp only [boundedPaths, Set.mem_iUnion, Set.mem_iInter, Set.mem_setOf_eq] at hbd
  obtain ⟨s, C, hC⟩ := hbd
  have h_cont_sp : Continuous (fun x : E => (s.sup p) x) := by
    refine Seminorm.continuous_of_le ?_ (Seminorm.finset_sup_le_sum p s)
    change Continuous (fun x => FunLike.coeAddMonoidHom (Seminorm ℝ E) E (fun _ => ℝ) (∑ i ∈ s, p i) x)
    simp_rw [map_sum, Finset.sum_apply]
    exact continuous_finsetSum _ (fun i _ => hp_top.continuous_seminorm i)
  have hg_add_dense : ∀ m n, g (d m + d n) = g (d m) + g (d n) := by
    intro m n
    let c : ℕ →₀ ℚ := Finsupp.single m 1 + Finsupp.single n 1
    have hql_c := (Set.mem_iInter.mp hql) c
    simp only [Set.mem_setOf_eq] at hql_c
    have h1 : c.sum (fun i a => (a : ℝ) • d i) = d m + d n := by
      show (Finsupp.single m (1 : ℚ) + Finsupp.single n (1 : ℚ)).sum _ = _
      rw [Finsupp.sum_add_index (fun i => by simp) (fun i => by simp [add_smul]),
        Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
      simp
    have h2 : c.sum (fun i a => (a : ℝ) * ω (d i)) = ω (d m) + ω (d n) := by
      show (Finsupp.single m (1 : ℚ) + Finsupp.single n (1 : ℚ)).sum _ = _
      rw [Finsupp.sum_add_index (fun i => by simp) (fun i => by simp [add_mul]),
        Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
      simp
    rw [h1] at hql_c
    have hg_at : g (d m + d n) = ω (d m + d n) := by
      apply extendFrom_eq ((show Dense (Set.range d) from hd).closure_eq ▸ Set.mem_univ _)
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hCε : (0 : ℝ) < (C : ℝ) + 1 := by positivity
      rw [Filter.Eventually, mem_nhdsWithin]
      refine ⟨{z | (s.sup p) (z - (d m + d n)) < ε / ((C : ℝ) + 1)},
        isOpen_lt (h_cont_sp.comp (continuous_sub_right _)) continuous_const,
        by simp [sub_self, map_zero, div_pos hε hCε], ?_⟩
      intro z ⟨hz_U, hz_range⟩
      obtain ⟨k, rfl⟩ := hz_range
      simp only [Set.mem_setOf_eq, Real.dist_eq] at hz_U ⊢
      let c' : ℕ →₀ ℚ := Finsupp.single k 1 + Finsupp.single m (-1) + Finsupp.single n (-1)
      have hql_c' := (Set.mem_iInter.mp hql) c'
      simp only [Set.mem_setOf_eq] at hql_c'
      have hbd_c' := hC c'
      have h1' : c'.sum (fun i a => (a : ℝ) • d i) = d k - (d m + d n) := by
        show (Finsupp.single k (1 : ℚ) + Finsupp.single m (-1 : ℚ) +
          Finsupp.single n (-1 : ℚ)).sum _ = _
        rw [Finsupp.sum_add_index (fun i => by simp) (fun i => by simp [add_smul]),
          Finsupp.sum_add_index (fun i => by simp) (fun i => by simp [add_smul]),
          Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
          Finsupp.sum_single_index (by simp)]
        simp [sub_eq_add_neg, neg_smul]; abel
      have h2' : c'.sum (fun i a => (a : ℝ) * ω (d i)) =
          ω (d k) - ω (d m) - ω (d n) := by
        show (Finsupp.single k (1 : ℚ) + Finsupp.single m (-1 : ℚ) +
          Finsupp.single n (-1 : ℚ)).sum _ = _
        rw [Finsupp.sum_add_index (fun i => by simp) (fun i => by simp [add_mul]),
          Finsupp.sum_add_index (fun i => by simp) (fun i => by simp [add_mul]),
          Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
          Finsupp.sum_single_index (by simp)]
        push_cast; ring
      rw [h1'] at hql_c' hbd_c'
      have h_ω_sum : ω (d m + d n) = ω (d m) + ω (d n) := hql_c.trans h2
      calc |ω (d k) - ω (d m + d n)|
          = |ω (d k - (d m + d n))| := by
              have := hql_c'.trans h2'
              rw [h_ω_sum]; congr 1; linarith
        _ ≤ (C : ℝ) * (s.sup p) (d k - (d m + d n)) := hbd_c'
        _ ≤ ((C : ℝ) + 1) * (s.sup p) (d k - (d m + d n)) := by
            apply mul_le_mul_of_nonneg_right (by linarith) (apply_nonneg _ _)
        _ < ((C : ℝ) + 1) * (ε / ((C : ℝ) + 1)) := mul_lt_mul_of_pos_left hz_U hCε
        _ = ε := mul_div_cancel₀ ε (ne_of_gt hCε)
    rw [hg_at, hql_c, h2, hg_eq, hg_eq]
  have h_fix_y : ∀ n, ∀ x', g (x' + d n) = g x' + g (d n) := by
    intro n
    exact congr_fun (Continuous.ext_on (show Dense (Set.range d) from hd)
      (hg_cont.comp (continuous_id.add continuous_const))
      (hg_cont.add continuous_const)
      (fun z hz => by obtain ⟨m, rfl⟩ := hz; exact hg_add_dense m n))
  exact congr_fun (Continuous.ext_on (show Dense (Set.range d) from hd)
    (hg_cont.comp (continuous_const.add continuous_id))
    (continuous_const.add hg_cont)
    (fun z hz => by obtain ⟨n, rfl⟩ := hz; exact h_fix_y n x)) y

private lemma extensionFun_map_smul (d : ℕ → E) (hd : DenseRange d)
    (p : ℕ → Seminorm ℝ E) (hp_top : WithSeminorms (fun n => p n))
    (ω : E → ℝ) (hω : ω ∈ goodPaths d p)
    [SeparableSpace E] [IsHilbertNuclear E] [Nonempty E] :
    ∀ (r : ℝ) x, extensionFun d hd p ω hω (r • x) =
      r * extensionFun d hd p ω hω x := by
  set g := extensionFun d hd p ω hω
  have hg_cont := extensionFun_continuous d hd p hp_top ω hω
  have hg_eq : ∀ n, g (d n) = ω (d n) := fun n => extensionFun_eq d hd p hp_top ω hω n
  have hql := hω.1
  have hbd : ω ∈ boundedPaths d p := hω.2
  simp only [boundedPaths, Set.mem_iUnion, Set.mem_iInter, Set.mem_setOf_eq] at hbd
  obtain ⟨s, C, hC⟩ := hbd
  have hg_rat_smul : ∀ (q : ℚ) (n : ℕ), g ((q : ℝ) • d n) = (q : ℝ) * g (d n) := by
    intro q n
    let c : ℕ →₀ ℚ := Finsupp.single n q
    have hql_c := (Set.mem_iInter.mp hql) c
    simp only [Set.mem_setOf_eq] at hql_c
    have h1 : c.sum (fun i a => (a : ℝ) • d i) = (q : ℝ) • d n := by
      show (Finsupp.single n q).sum _ = _
      rw [Finsupp.sum_single_index (by simp)]
    have h2 : c.sum (fun i a => (a : ℝ) * ω (d i)) = (q : ℝ) * ω (d n) := by
      show (Finsupp.single n q).sum _ = _
      rw [Finsupp.sum_single_index (by simp)]
    rw [h1] at hql_c
    have hg_at : g ((q : ℝ) • d n) = ω ((q : ℝ) • d n) := by
      show extendFrom (Set.range d) ω ((q : ℝ) • d n) = ω ((q : ℝ) • d n)
      apply extendFrom_eq ((show Dense (Set.range d) from hd).closure_eq ▸ Set.mem_univ _)
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hCε : (0 : ℝ) < (C : ℝ) + 1 := by positivity
      rw [Filter.Eventually, mem_nhdsWithin]
      have h_cont_sp : Continuous (fun x : E => (s.sup p) x) := by
        refine Seminorm.continuous_of_le ?_ (Seminorm.finset_sup_le_sum p s)
        change Continuous (fun x => FunLike.coeAddMonoidHom (Seminorm ℝ E) E (fun _ => ℝ) (∑ i ∈ s, p i) x)
        simp_rw [map_sum, Finset.sum_apply]
        exact continuous_finsetSum _ (fun i _ => hp_top.continuous_seminorm i)
      refine ⟨{x | (s.sup p) (x - (q : ℝ) • d n) < ε / ((C : ℝ) + 1)},
        isOpen_lt (h_cont_sp.comp (continuous_sub_right _)) continuous_const,
        by simp [sub_self, map_zero, div_pos hε hCε], ?_⟩
      intro x ⟨hx_U, hx_range⟩
      obtain ⟨m, rfl⟩ := hx_range
      simp only [Set.mem_setOf_eq, Real.dist_eq] at hx_U ⊢
      let c' : ℕ →₀ ℚ := Finsupp.single m 1 + Finsupp.single n (-q)
      have hql_c' := (Set.mem_iInter.mp hql) c'
      simp only [Set.mem_setOf_eq] at hql_c'
      have hbd_c' := hC c'
      have h1' : c'.sum (fun i a => (a : ℝ) • d i) = d m - (q : ℝ) • d n := by
        show (Finsupp.single m (1 : ℚ) + Finsupp.single n (-q)).sum _ = _
        rw [Finsupp.sum_add_index (fun i => by simp) (fun i => by simp [add_smul]),
          Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
        simp [sub_eq_add_neg, neg_smul]
      have h2' : c'.sum (fun i a => (a : ℝ) * ω (d i)) = ω (d m) - (q : ℝ) * ω (d n) := by
        show (Finsupp.single m (1 : ℚ) + Finsupp.single n (-q)).sum _ = _
        rw [Finsupp.sum_add_index (fun i => by simp) (fun i => by simp [add_mul]),
          Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
        push_cast; ring
      rw [h1'] at hql_c' hbd_c'
      have h_ω_qn : ω ((q : ℝ) • d n) = (q : ℝ) * ω (d n) := hql_c.trans h2
      calc |ω (d m) - ω ((q : ℝ) • d n)|
          = |ω (d m) - (q : ℝ) * ω (d n)| := by rw [h_ω_qn]
        _ = |ω (d m - (q : ℝ) • d n)| := by
              have := hql_c'.trans h2'
              congr 1; linarith
        _ ≤ (C : ℝ) * (s.sup p) (d m - (q : ℝ) • d n) := hbd_c'
        _ ≤ ((C : ℝ) + 1) * (s.sup p) (d m - (q : ℝ) • d n) := by
            apply mul_le_mul_of_nonneg_right (by linarith) (apply_nonneg _ _)
        _ < ((C : ℝ) + 1) * (ε / ((C : ℝ) + 1)) := mul_lt_mul_of_pos_left hx_U hCε
        _ = ε := mul_div_cancel₀ ε (ne_of_gt hCε)
    rw [hg_at, hql_c, h2, hg_eq]
  have h_fix_x : ∀ n, ∀ r : ℝ, g (r • d n) = r * g (d n) := by
    intro n
    have h_dense : Dense (Set.range (fun q : ℚ => (q : ℝ))) := Rat.denseRange_cast
    exact congr_fun (Continuous.ext_on h_dense
      (hg_cont.comp (continuous_id.smul continuous_const))
      (continuous_id.mul continuous_const)
      (fun r hr => by obtain ⟨q, rfl⟩ := hr; exact hg_rat_smul q n))
  intro r
  exact congr_fun (Continuous.ext_on (show Dense (Set.range d) from hd)
    (hg_cont.comp (continuous_const.smul continuous_id))
    (continuous_const.mul hg_cont)
    (fun z hz => by obtain ⟨n, rfl⟩ := hz; exact h_fix_x n r))

noncomputable def extensionCLM [SeparableSpace E] [IsHilbertNuclear E] [Nonempty E]
    (d : ℕ → E) (hd : DenseRange d)
    (p : ℕ → Seminorm ℝ E) (hp_top : WithSeminorms (fun n => p n))
    (ω : E → ℝ) (hω : ω ∈ goodPaths d p) :
    WeakDual ℝ E :=
  ⟨{ toFun := extensionFun d hd p ω hω
     map_add' := extensionFun_map_add d hd p hp_top ω hω
     map_smul' := fun r x => by
       simp [extensionFun_map_smul d hd p hp_top ω hω r x, smul_eq_mul] },
   extensionFun_continuous d hd p hp_top ω hω⟩

theorem extensionCLM_eq_on_dense [SeparableSpace E] [IsHilbertNuclear E] [Nonempty E]
    (d : ℕ → E) (hd : DenseRange d)
    (p : ℕ → Seminorm ℝ E) (hp_top : WithSeminorms (fun n => p n))
    (ω : E → ℝ) (hω : ω ∈ goodPaths d p) (n : ℕ) :
    (extensionCLM d hd p hp_top ω hω : E →L[ℝ] ℝ) (d n) = ω (d n) :=
  extensionFun_eq d hd p hp_top ω hω n

lemma embed_mem_goodPaths [SeparableSpace E] [IsHilbertNuclear E] [Nonempty E]
    (d : ℕ → E) (p : ℕ → Seminorm ℝ E)
    (hp_top : WithSeminorms (fun n => p n))
    (l : WeakDual ℝ E) :
    weakDualEmbed E l ∈ goodPaths d p := by
  constructor
  ·
    simp only [qLinearPaths, Set.mem_iInter, Set.mem_setOf_eq]
    intro c
    simp only [weakDualEmbed, Finsupp.sum]
    rw [map_sum]
    simp_rw [map_smul, smul_eq_mul]
  ·
    simp only [boundedPaths, Set.mem_iUnion, Set.mem_iInter, Set.mem_setOf_eq]
    have hl_cont : Continuous ((normSeminorm ℝ ℝ).comp l.toLinearMap) := by
      show Continuous (fun x => ‖l x‖)
      exact continuous_norm.comp l.cont
    obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous hp_top _ hl_cont
    refine ⟨s, ⌈(C : ℝ)⌉₊, fun c => ?_⟩
    set x := c.sum fun i a => (a : ℝ) • d i
    have h := hC x
    simp only [Seminorm.comp_apply, coe_normSeminorm, Seminorm.smul_apply,
      NNReal.smul_def] at h
    calc |weakDualEmbed E l x| = ‖l x‖ := (Real.norm_eq_abs _).symm
      _ ≤ (C : ℝ) * (s.sup p) x := h
      _ ≤ (↑⌈(C : ℝ)⌉₊ : ℝ) * (s.sup p) x := by
          apply mul_le_mul_of_nonneg_right _ (apply_nonneg _ _)
          exact Nat.le_ceil _

lemma extensionCLM_embed [SeparableSpace E] [IsHilbertNuclear E] [Nonempty E]
    (d : ℕ → E) (hd : DenseRange d)
    (p : ℕ → Seminorm ℝ E)
    (hp_top : WithSeminorms (fun n => p n))
    (l : WeakDual ℝ E) :
    extensionCLM d hd p hp_top (weakDualEmbed E l) (embed_mem_goodPaths d p hp_top l) = l := by
  apply ContinuousLinearMap.ext
  intro f
  have h_ext := Continuous.ext_on (show Dense (Set.range d) from hd)
    (extensionCLM d hd p hp_top (weakDualEmbed E l) (embed_mem_goodPaths d p hp_top l) :
      E →L[ℝ] ℝ).cont
    (l : E →L[ℝ] ℝ).cont
    (fun x hx => ?_)
  exact congr_fun h_ext f
  obtain ⟨n, rfl⟩ := hx
  exact extensionCLM_eq_on_dense d hd p hp_top (weakDualEmbed E l)
    (embed_mem_goodPaths d p hp_top l) n

def measurableProjectionAux [SeparableSpace E] [IsHilbertNuclear E] [Nonempty E]
    (d : ℕ → E) (hd : DenseRange d)
    (p : ℕ → Seminorm ℝ E) (hp_top : WithSeminorms (fun n => p n)) :
    (E → ℝ) → WeakDual ℝ E :=
  fun ω =>
    if hω : ω ∈ goodPaths d p then
      extensionCLM d hd p hp_top ω hω
    else 0

def measurableProjection [SeparableSpace E] [IsHilbertNuclear E] [Nonempty E] :
    (E → ℝ) → WeakDual ℝ E :=
  measurableProjectionAux (denseSeq E) (denseRange_denseSeq E)
    (IsHilbertNuclear.nuclear_hilbert_embeddings (E := E)).choose
    (IsHilbertNuclear.nuclear_hilbert_embeddings (E := E)).choose_spec.2.1

private lemma measurable_eval_comp_projection
    [SeparableSpace E] [IsHilbertNuclear E] [Nonempty E] (f : E) :
    Measurable (fun ω : E → ℝ => (measurableProjection (E := E) ω : E →L[ℝ] ℝ) f) := by
  set d := denseSeq E
  set p := (IsHilbertNuclear.nuclear_hilbert_embeddings (E := E)).choose
  have hp_top : WithSeminorms (fun n => p n) :=
    (IsHilbertNuclear.nuclear_hilbert_embeddings (E := E)).choose_spec.2.1
  haveI : FirstCountableTopology E := hp_top.firstCountableTopology
  have hf_mem : f ∈ closure (Set.range d) :=
    (denseRange_denseSeq E).closure_eq ▸ Set.mem_univ f
  obtain ⟨seq, hseq_mem, hseq_tendsto⟩ := mem_closure_iff_seq_limit.mp hf_mem
  choose φ hφ_eq using hseq_mem
  have hφ : Filter.Tendsto (fun k => d (φ k)) Filter.atTop (nhds f) := by
    convert hseq_tendsto using 1; ext k; exact hφ_eq k
  set gP := goodPaths d p
  have hgP_meas : MeasurableSet gP := goodPaths_measurableSet d p
  set g : (E → ℝ) → ℝ := fun ω => (measurableProjection (E := E) ω : E →L[ℝ] ℝ) f
  set F : ℕ → (E → ℝ) → ℝ := fun k ω => if ω ∈ gP then ω (d (φ k)) else 0
  have hF_meas : ∀ k, Measurable (F k) := fun k =>
    Measurable.ite hgP_meas (measurable_pi_apply _) measurable_const
  have hF_tendsto : Filter.Tendsto F Filter.atTop (nhds g) := by
    rw [tendsto_pi_nhds]
    intro ω
    show Filter.Tendsto (fun k => F k ω) Filter.atTop (nhds (g ω))
    change Filter.Tendsto (fun k => F k ω) Filter.atTop
      (nhds ((measurableProjectionAux d (denseRange_denseSeq E) p hp_top ω : E →L[ℝ] ℝ) f))
    by_cases hω : ω ∈ gP
    ·
      simp only [F, if_pos hω]
      have h_unfold : (measurableProjectionAux d (denseRange_denseSeq E) p hp_top ω
          : E →L[ℝ] ℝ) f = extensionFun d (denseRange_denseSeq E) p ω hω f := by
        unfold measurableProjectionAux
        rw [dif_pos hω]
        rfl
      rw [h_unfold]
      have hcont := extensionFun_continuous d (denseRange_denseSeq E) p hp_top ω hω
      have htend := hcont.continuousAt.tendsto.comp hφ
      convert htend using 1
      ext k
      exact (extensionFun_eq d (denseRange_denseSeq E) p hp_top ω hω (φ k)).symm
    ·
      simp only [F, if_neg hω]
      have h_unfold : (measurableProjectionAux d (denseRange_denseSeq E) p hp_top ω
          : E →L[ℝ] ℝ) f = 0 := by
        unfold measurableProjectionAux
        rw [dif_neg hω]
        rfl
      rw [h_unfold]
      exact tendsto_const_nhds
  exact measurable_of_tendsto_metrizable hF_meas hF_tendsto

theorem measurable_measurableProjection [SeparableSpace E] [IsHilbertNuclear E] [Nonempty E] :
    Measurable (measurableProjection (E := E)) := by
  rw [measurable_iff_comap_le]
  show (⨆ (f : E), (borel ℝ).comap (fun l : WeakDual ℝ E =>
    (l : E →L[ℝ] ℝ) f)).comap measurableProjection ≤ MeasurableSpace.pi
  rw [MeasurableSpace.comap_iSup]
  exact iSup_le fun f => by
    rw [MeasurableSpace.comap_comp]
    exact (measurable_eval_comp_projection f).comap_le

lemma projection_embed_eq [SeparableSpace E] [IsHilbertNuclear E] [Nonempty E] :
    (measurableProjection (E := E)) ∘ weakDualEmbed E = id := by
  ext l
  simp only [Function.comp_apply, id_eq]
  have hp_top : WithSeminorms (fun n =>
      (IsHilbertNuclear.nuclear_hilbert_embeddings (E := E)).choose n) :=
    (IsHilbertNuclear.nuclear_hilbert_embeddings (E := E)).choose_spec.2.1
  show measurableProjectionAux (denseSeq E) (denseRange_denseSeq E)
    (IsHilbertNuclear.nuclear_hilbert_embeddings (E := E)).choose hp_top
    (weakDualEmbed E l) = l
  have h_mem := embed_mem_goodPaths (denseSeq E)
    (IsHilbertNuclear.nuclear_hilbert_embeddings (E := E)).choose hp_top l
  simp only [measurableProjectionAux, dif_pos h_mem]
  exact extensionCLM_embed (denseSeq E) (denseRange_denseSeq E)
    (IsHilbertNuclear.nuclear_hilbert_embeddings (E := E)).choose hp_top l

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
theorem qLinearPaths_ae [SeparableSpace E] [IsHilbertNuclear E] [Nonempty E]
    (Φ : E → ℂ) (ν : Measure (E → ℝ)) [IsProbabilityMeasure ν]
    (h_cf_joint : ∀ (n : ℕ) (s : Fin n → ℝ) (x : Fin n → E),
      ∫ ω : E → ℝ, exp (I * ↑(∑ i, s i * ω (x i))) ∂ν =
        Φ (∑ i, s i • x i))
    (h_normalized : Φ 0 = 1) :
    ∀ᵐ ω ∂ν, ω ∈ qLinearPaths (denseSeq E) := by
  simp only [qLinearPaths, Set.mem_iInter, Set.mem_setOf_eq]
  rw [ae_all_iff]
  intro c
  set d := denseSeq E
  set y := c.sum (fun i a => (a : ℝ) • d i) with y_def
  set X : (E → ℝ) → ℝ := fun ω => ω y - c.sum (fun i a => (a : ℝ) * ω (d i))
  have hX_meas : Measurable X := by
    apply Measurable.sub (measurable_pi_apply y)
    simp only [Finsupp.sum]
    exact Finset.measurable_sum _ (fun i _ => (measurable_pi_apply (d i)).const_mul _)
  have hX_cf : ∀ t : ℝ, ∫ ω, exp (I * ↑(t * X ω)) ∂ν = 1 := by
    intro t
    set k := c.support.card with k_def
    let σ : Fin k → ℕ := fun j => (c.support.equivFin.symm j : ℕ)
    let x' : Fin (k + 1) → E := Fin.cons y (fun j => d (σ j))
    let s' : Fin (k + 1) → ℝ := Fin.cons t (fun j => -t * (c (σ j) : ℝ))
    have h := h_cf_joint (k + 1) s' x'
    have h_sum_x : ∑ i : Fin (k + 1), s' i • x' i = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, s', x']
      have h1 : ∑ j : Fin k, (-t * ↑(c (σ j))) • d (σ j) =
          -(∑ j : Fin k, (t * ↑(c (σ j))) • d (σ j)) := by
        rw [← Finset.sum_neg_distrib]; congr 1; ext j; simp [neg_smul, neg_mul]
      rw [h1]
      have h2 : ∑ j : Fin k, (t * ↑(c (σ j))) • d (σ j) =
          ∑ i ∈ c.support, (t * ↑(c i)) • d i := by
        simp only [← Finset.sum_coe_sort c.support, σ]
        exact Fintype.sum_equiv c.support.equivFin.symm _ _ (fun _ => rfl)
      rw [h2, y_def, Finsupp.sum]
      rw [show t • ∑ a ∈ c.support, (↑(c a) : ℝ) • d a =
          ∑ i ∈ c.support, (t * ↑(c i)) • d i from by
        rw [Finset.smul_sum]; congr 1; ext i; rw [smul_smul]]
      exact add_neg_cancel _
    have h_sum_ω : ∀ ω', (∑ i : Fin (k + 1), s' i * ω' (x' i)) = t * X ω' := by
      intro ω'
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, s', x', X, mul_sub]
      congr 1
      have h1 : ∑ j : Fin k, -t * ↑(c (σ j)) * ω' (d (σ j)) =
          -(t * ∑ j : Fin k, ↑(c (σ j)) * ω' (d (σ j))) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; congr 1; ext j; ring
      rw [h1]
      have h2 : ∑ j : Fin k, ↑(c (σ j)) * ω' (d (σ j)) =
          ∑ i ∈ c.support, ↑(c i) * ω' (d i) := by
        simp only [← Finset.sum_coe_sort c.support, σ]
        exact Fintype.sum_equiv c.support.equivFin.symm _ _ (fun _ => rfl)
      rw [h2, Finsupp.sum]
    rw [h_sum_x, h_normalized] at h
    rw [show (fun ω' => exp (I * ↑(t * X ω'))) =
      (fun ω' => exp (I * ↑(∑ i : Fin (k + 1), s' i * ω' (x' i)))) from by
      funext ω'; congr 2; exact_mod_cast (h_sum_ω ω').symm]
    exact h
  have := ae_eq_zero_of_charfun_eq_one hX_meas hX_cf
  filter_upwards [this] with ω hω
  linarith [show X ω = 0 from hω]

private lemma boundedPaths_tail_bound [SeparableSpace E] [IsHilbertNuclear E] [Nonempty E]
    (Φ : E → ℂ) (ν : Measure (E → ℝ)) [IsProbabilityMeasure ν]
    (h_cf_cont : Continuous Φ)
    (h_cf_joint : ∀ (n : ℕ) (s : Fin n → ℝ) (x : Fin n → E),
      ∫ ω : E → ℝ, exp (I * ↑(∑ i, s i * ω (x i))) ∂ν =
        Φ (∑ i, s i • x i))
    (h_normalized : Φ 0 = 1)
    (d : ℕ → E) (p : ℕ → Seminorm ℝ E) (hp_top : WithSeminorms (fun n => p n))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (s : Finset ℕ) (C : ℕ),
      ν {ω | ∃ c : ℕ →₀ ℚ,
        ¬ (|ω (c.sum fun i a => (a : ℝ) • d i)| ≤
          (C : ℝ) * (s.sup p) (c.sum fun i a => (a : ℝ) • d i))} < ENNReal.ofReal ε := by
  set p' := (IsHilbertNuclear.nuclear_hilbert_embeddings (E := E)).choose
  have hp'_data := (IsHilbertNuclear.nuclear_hilbert_embeddings (E := E)).choose_spec
  have hp'_hilb : ∀ n, (p' n).IsHilbertian := hp'_data.1
  have hp'_top : WithSeminorms (fun n => p' n) := hp'_data.2.1
  have hp'_hs : ∀ n, (p' (n + 1)).IsHilbertSchmidtEmbedding (p' n) := hp'_data.2.2
  obtain ⟨m, C, hC⟩ := minlos_concentration (E := E) Φ ν h_cf_cont h_cf_joint h_normalized
    d p' hp'_top hp'_hilb hp'_hs ε hε
  have h_pm_cont : Continuous (p' m) := hp'_top.continuous_seminorm m
  obtain ⟨s₀, C', _, hC'⟩ := Seminorm.bound_of_continuous hp_top _ h_pm_cont
  refine ⟨s₀, C * ⌈C'⌉₊, ?_⟩
  apply lt_of_le_of_lt _ hC
  apply measure_mono
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω ⊢
  obtain ⟨c, hc⟩ := hω
  refine ⟨c, fun h_le => hc ?_⟩
  set x := c.sum fun i a => (a : ℝ) • d i
  have h_pm_bound : (p' m) x ≤ C' * (s₀.sup p) x := by
    have := hC' x
    simp only [Seminorm.smul_apply, NNReal.smul_def] at this
    exact this
  calc |ω x| ≤ ↑C * (p' m) x := h_le
    _ ≤ ↑C * (C' * (s₀.sup p) x) :=
        mul_le_mul_of_nonneg_left h_pm_bound (Nat.cast_nonneg _)
    _ = (↑C * C') * (s₀.sup p) x := by ring
    _ ≤ (↑C * ↑⌈C'⌉₊) * (s₀.sup p) x := by
        apply mul_le_mul_of_nonneg_right _ (apply_nonneg _ _)
        exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)
    _ = (↑(C * ⌈C'⌉₊) : ℝ) * (s₀.sup p) x := by push_cast; ring

theorem boundedPaths_ae [SeparableSpace E] [IsHilbertNuclear E] [Nonempty E]
    (Φ : E → ℂ) (ν : Measure (E → ℝ)) [IsProbabilityMeasure ν]
    (h_cf_cont : Continuous Φ)
    (h_cf_joint : ∀ (n : ℕ) (s : Fin n → ℝ) (x : Fin n → E),
      ∫ ω : E → ℝ, exp (I * ↑(∑ i, s i * ω (x i))) ∂ν =
        Φ (∑ i, s i • x i))
    (h_normalized : Φ 0 = 1) :
    ∀ᵐ ω ∂ν, ω ∈ boundedPaths (denseSeq E)
      (IsHilbertNuclear.nuclear_hilbert_embeddings (E := E)).choose := by
  set d := denseSeq E
  set p := (IsHilbertNuclear.nuclear_hilbert_embeddings (E := E)).choose
  have hp_top : WithSeminorms (fun n => p n) :=
    (IsHilbertNuclear.nuclear_hilbert_embeddings (E := E)).choose_spec.2.1
  rw [ae_iff]
  by_contra h_pos
  rw [← Ne, ← pos_iff_ne_zero] at h_pos
  set ε₀ := (ν {ω | ω ∉ boundedPaths d p}).toReal with hε₀_def
  have hε₀_pos : 0 < ε₀ := by
    rw [hε₀_def]
    exact ENNReal.toReal_pos (ne_of_gt h_pos) (measure_ne_top ν _)
  obtain ⟨s, C, hC⟩ := boundedPaths_tail_bound Φ ν h_cf_cont h_cf_joint
    h_normalized d p hp_top ε₀ hε₀_pos
  have h_subset : {ω | ω ∉ boundedPaths d p} ⊆
      {ω | ∃ c : ℕ →₀ ℚ,
        ¬ (|ω (c.sum fun i a => (a : ℝ) • d i)| ≤
          (C : ℝ) * (s.sup p) (c.sum fun i a => (a : ℝ) • d i))} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, boundedPaths, Set.mem_iUnion, Set.mem_iInter] at hω ⊢
    push Not at hω ⊢
    exact hω s C
  have h_lt := lt_of_le_of_lt (measure_mono h_subset) hC
  rw [hε₀_def, ENNReal.ofReal_toReal (measure_ne_top ν _)] at h_lt
  exact absurd h_lt (lt_irrefl _)

lemma goodPaths_ae [SeparableSpace E] [IsHilbertNuclear E] [Nonempty E]
    (Φ : E → ℂ) (ν : Measure (E → ℝ)) [IsProbabilityMeasure ν]
    (h_cf_joint : ∀ (n : ℕ) (s : Fin n → ℝ) (x : Fin n → E),
      ∫ ω : E → ℝ, exp (I * ↑(∑ i, s i * ω (x i))) ∂ν =
        Φ (∑ i, s i • x i))
    (h_cf_cont : Continuous Φ)
    (h_normalized : Φ 0 = 1) :
    ∀ᵐ ω ∂ν, ω ∈ goodPaths (denseSeq E)
      (IsHilbertNuclear.nuclear_hilbert_embeddings (E := E)).choose := by
  have hq := qLinearPaths_ae Φ ν h_cf_joint h_normalized
  have hb := boundedPaths_ae Φ ν h_cf_cont h_cf_joint h_normalized
  filter_upwards [hq, hb] with ω h1 h2
  exact ⟨h1, h2⟩

theorem projection_ae_eq [SeparableSpace E] [IsHilbertNuclear E] [Nonempty E]
    (Φ : E → ℂ) (ν : Measure (E → ℝ)) [IsProbabilityMeasure ν]
    (h_cf_joint : ∀ (n : ℕ) (s : Fin n → ℝ) (x : Fin n → E),
      ∫ ω : E → ℝ, exp (I * ↑(∑ i, s i * ω (x i))) ∂ν =
        Φ (∑ i, s i • x i))
    (h_cf_cont : Continuous Φ)
    (f : E) :
    ∀ᵐ ω ∂ν, (measurableProjection ω : E →L[ℝ] ℝ) f = ω f := by
  set d := denseSeq E
  set p := (IsHilbertNuclear.nuclear_hilbert_embeddings (E := E)).choose
  have hp_top : WithSeminorms (fun n => p n) :=
    (IsHilbertNuclear.nuclear_hilbert_embeddings (E := E)).choose_spec.2.1
  have h_normalized : Φ 0 = 1 := by
    have h1 := h_cf_joint 1 (fun _ => 0) (fun _ => (0 : E))
    simp at h1
    exact h1.symm
  have h_good := goodPaths_ae Φ ν h_cf_joint h_cf_cont h_normalized
  haveI : FirstCountableTopology E := hp_top.firstCountableTopology
  have hf_mem : f ∈ closure (Set.range d) :=
    (denseRange_denseSeq E).closure_eq ▸ Set.mem_univ f
  obtain ⟨seq, hseq_mem, hseq_tendsto⟩ := mem_closure_iff_seq_limit.mp hf_mem
  choose φ hφ_eq using hseq_mem
  have hφ : Filter.Tendsto (fun k => d (φ k)) Filter.atTop (nhds f) := by
    convert hseq_tendsto using 1; ext k; exact hφ_eq k
  set Z : (E → ℝ) → ℝ := fun ω => (measurableProjection ω : E →L[ℝ] ℝ) f - ω f
  have hZ_meas : Measurable Z := by
    apply Measurable.sub
    · exact (WeakDual.measurable_eval f).comp measurable_measurableProjection
    · exact measurable_pi_apply f
  set Y : ℕ → (E → ℝ) → ℝ := fun k ω => ω (d (φ k)) - ω f
  have hY_cf : ∀ k t, ∫ ω, exp (I * ↑(t * Y k ω)) ∂ν = Φ (t • (d (φ k) - f)) := by
    intro k t
    have h2 := h_cf_joint 2 ![t, -t] ![d (φ k), f]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    have h_lhs : ∀ ω', t * ω' (d (φ k)) + -t * ω' f = t * Y k ω' := by
      intro ω'; simp only [Y]; ring
    conv at h2 =>
      lhs; arg 2; ext ω'
      rw [show t * ω' (d (φ k)) + -t * ω' f = t * Y k ω' from h_lhs ω']
    convert h2 using 2
    rw [smul_sub, sub_eq_add_neg, neg_smul]
  have hY_tendsto_Z : ∀ᵐ ω ∂ν, Filter.Tendsto (fun k => Y k ω) Filter.atTop (nhds (Z ω)) := by
    filter_upwards [h_good] with ω hω
    have h_mem : ω ∈ goodPaths d p := hω
    have h_eq_dense : ∀ k, (measurableProjection ω : E →L[ℝ] ℝ) (d (φ k)) = ω (d (φ k)) := by
      intro k
      show (measurableProjectionAux d (denseRange_denseSeq E) p hp_top ω : E →L[ℝ] ℝ) (d (φ k)) =
        ω (d (φ k))
      simp only [measurableProjectionAux, dif_pos h_mem]
      exact extensionCLM_eq_on_dense d (denseRange_denseSeq E) p hp_top ω h_mem (φ k)
    have h_Pω_cont : Continuous (measurableProjection ω : E →L[ℝ] ℝ) :=
      (measurableProjection ω : E →L[ℝ] ℝ).cont
    have h_Pω_tendsto : Filter.Tendsto (fun k => (measurableProjection ω : E →L[ℝ] ℝ) (d (φ k)))
        Filter.atTop (nhds ((measurableProjection ω : E →L[ℝ] ℝ) f)) :=
      h_Pω_cont.continuousAt.tendsto.comp hφ
    have h_ω_tendsto : Filter.Tendsto (fun k => ω (d (φ k)))
        Filter.atTop (nhds ((measurableProjection ω : E →L[ℝ] ℝ) f)) := by
      convert h_Pω_tendsto using 1
      ext k; exact (h_eq_dense k).symm
    exact Filter.Tendsto.sub h_ω_tendsto tendsto_const_nhds
  have hZ_cf : ∀ t : ℝ, ∫ ω, exp (I * ↑(t * Z ω)) ∂ν = 1 := by
    intro t
    have h_F_meas : ∀ k, AEStronglyMeasurable (fun ω => exp (I * ↑(t * Y k ω))) ν := by
      intro k
      have hY_meas : Measurable (Y k) :=
        (measurable_pi_apply (d (φ k))).sub (measurable_pi_apply f)
      apply Measurable.aestronglyMeasurable
      exact ((hY_meas.const_mul t).complex_ofReal.const_mul I).cexp
    have h_bound : ∀ k, ∀ᵐ ω ∂ν, ‖exp (I * ↑(t * Y k ω))‖ ≤ (1 : ℝ) := by
      intro k
      filter_upwards with ω
      simp [Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
    have h_lim_ae : ∀ᵐ ω ∂ν, Filter.Tendsto (fun k => exp (I * ↑(t * Y k ω)))
        Filter.atTop (nhds (exp (I * ↑(t * Z ω)))) := by
      filter_upwards [hY_tendsto_Z] with ω hω
      apply (Complex.continuous_exp.tendsto _).comp
      apply Filter.Tendsto.const_mul
      exact (Complex.continuous_ofReal.tendsto _).comp (hω.const_mul t)
    have h_dct := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      h_F_meas (integrable_const (1 : ℝ)) h_bound h_lim_ae
    have h_cf_lim : Filter.Tendsto (fun k => ∫ ω, exp (I * ↑(t * Y k ω)) ∂ν)
        Filter.atTop (nhds 1) := by
      rw [show (fun k => ∫ ω, exp (I * ↑(t * Y k ω)) ∂ν) =
        (fun k => Φ (t • (d (φ k) - f))) from funext (fun k => hY_cf k t)]
      rw [← h_normalized]
      apply h_cf_cont.continuousAt.tendsto.comp
      have : Filter.Tendsto (fun k => d (φ k) - f) Filter.atTop (nhds 0) := by
        rw [show (0 : E) = f - f from (sub_self f).symm]
        exact Filter.Tendsto.sub hφ tendsto_const_nhds
      have h_smul := Filter.Tendsto.const_smul this t
      rwa [smul_zero] at h_smul
    exact tendsto_nhds_unique h_dct h_cf_lim
  have hZ_zero := ae_eq_zero_of_charfun_eq_one hZ_meas hZ_cf
  filter_upwards [hZ_zero] with ω hω
  linarith

lemma isProbabilityMeasure_map_projection [SeparableSpace E] [IsHilbertNuclear E] [Nonempty E]
    (ν : Measure (E → ℝ)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (ν.map (measurableProjection (E := E))) :=
  inferInstance

lemma charFunctional_map_projection [SeparableSpace E] [IsHilbertNuclear E] [Nonempty E]
    (Φ : E → ℂ) (ν : Measure (E → ℝ)) [IsProbabilityMeasure ν]
    (h_cf_joint : ∀ (n : ℕ) (s : Fin n → ℝ) (x : Fin n → E),
      ∫ ω : E → ℝ, exp (I * ↑(∑ i, s i * ω (x i))) ∂ν =
        Φ (∑ i, s i • x i))
    (h_cf_cont : Continuous Φ) :
    ∀ f : E, ∫ l : WeakDual ℝ E, Complex.exp (Complex.I * ↑(l f))
      ∂(ν.map measurableProjection) = Φ f := by
  intro f
  have h_cf_single : ∀ f : E, ∫ ω : E → ℝ,
      Complex.exp (Complex.I * ↑(ω f)) ∂ν = Φ f := by
    intro f'
    have := h_cf_joint 1 (fun _ => 1) (fun _ => f')
    simp at this
    exact this
  rw [integral_map measurable_measurableProjection.aemeasurable]
  · have h_ae : ∀ᵐ ω ∂ν, (measurableProjection ω : E →L[ℝ] ℝ) f = ω f :=
      projection_ae_eq Φ ν h_cf_joint h_cf_cont f
    rw [← h_cf_single f]
    apply integral_congr_ae
    filter_upwards [h_ae] with ω hω
    simp [hω]
  · exact ((Complex.measurable_ofReal.comp (WeakDual.measurable_eval f)).const_mul
      Complex.I |>.cexp).aestronglyMeasurable

assert_pure_kernel measurable_measurableProjection
assert_pure_kernel projection_embed_eq
assert_pure_kernel projection_ae_eq
assert_pure_kernel charFunctional_map_projection

end PhysProof
end
