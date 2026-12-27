import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.ChronologyDeterminesTopologyContinuity
import PhysProof.Foundations.Pregeometry.ChronologyDeterminesTopologyMinkowski
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! Local Chronology of Flat Spacetimes — If small convex neighbourhoods contain the needed timelike paths, each open set has its own chronology; finite-dimensional flat spacetime meets all hypotheses used for distinguishing spaces. -/

namespace PhysProof.Chronology

open Topology Set TopologicalSpace

variable {M : Type*} [TopologicalSpace M] {R : M → M → Prop}

theorem TimelikePathIn.trans (htr : ∀ {a b c}, R a b → R b c → R a c) {U : Set M} {a b c : M}
    (h1 : TimelikePathIn R U a b) (h2 : TimelikePathIn R U b c) : TimelikePathIn R U a c := by
  obtain ⟨γ, hγ, rfl, hb, hγR, hγU⟩ := h1
  obtain ⟨δ, hδ, hb', rfl, hδR, hδU⟩ := h2
  have hm1 : MapsTo (fun t : ℝ => 2 * t) (Icc 0 (1 / 2)) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hm2 : MapsTo (fun t : ℝ => 2 * t - 1) (Icc (1 / 2) 1) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have e1 : ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      (if t ≤ 1 / 2 then γ (2 * t) else δ (2 * t - 1)) = γ (2 * t) := fun t ht => if_pos ht.2
  have e2 : ∀ t ∈ Icc (1 / 2 : ℝ) 1,
      (if t ≤ 1 / 2 then γ (2 * t) else δ (2 * t - 1)) = δ (2 * t - 1) := fun t ht => by
    rcases ht.1.eq_or_lt with h | h
    · rw [if_pos h.ge, ← h]
      norm_num [hb, hb']
    · exact if_neg (not_le.2 h)
  refine ⟨fun t => if t ≤ 1 / 2 then γ (2 * t) else δ (2 * t - 1), ?_, ?_, ?_, ?_, ?_⟩
  · have hu : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 :=
      (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
    rw [hu]
    exact ((hγ.comp (by fun_prop) hm1).congr e1).union_of_isClosed
      ((hδ.comp (by fun_prop) hm2).congr e2) isClosed_Icc isClosed_Icc
  · have := e1 0 (by norm_num)
    simpa using this
  · have := e2 1 (by norm_num)
    norm_num at this ⊢
  · intro s hs t ht hst
    rcases le_or_gt t (1 / 2) with h | h
    · have hs' : s ≤ 1 / 2 := by linarith
      simp only [if_pos h, if_pos hs']
      exact hγR _ (hm1 ⟨hs.1, hs'⟩) _ (hm1 ⟨ht.1, h⟩) (by linarith)
    · have ht2 : R b (δ (2 * t - 1)) := by
        rw [← hb']
        exact hδR 0 (by simp) _ (hm2 ⟨h.le, ht.2⟩) (by linarith)
      rcases le_or_gt s (1 / 2) with h' | h'
      · simp only [if_pos h', if_neg (not_le.2 h)]
        rcases h'.eq_or_lt with h3 | h3
        · have : 2 * s = 1 := by linarith
          rw [this, hb]
          exact ht2
        · refine htr ?_ ht2
          rw [← hb]
          exact hγR _ (hm1 ⟨hs.1, h'⟩) 1 (by simp) (by linarith)
      · simp only [if_neg (not_le.2 h'), if_neg (not_le.2 h)]
        exact hδR _ (hm2 ⟨h'.le, hs.2⟩) _ (hm2 ⟨h.le, ht.2⟩) (by linarith)
  · intro t ht
    rcases le_or_gt t (1 / 2) with h | h
    · simp only [if_pos h]
      exact hγU _ (hm1 ⟨ht.1, h⟩)
    · simp only [if_neg (not_le.2 h)]
      exact hδU _ (hm2 ⟨h.le, ht.2⟩)

def HasConvexNhds (R : M → M → Prop) : Prop :=
  ∀ q, ∀ O ∈ 𝓝 q, ∃ B ∈ 𝓝 q, B ⊆ O ∧ ∀ a ∈ B, ∀ b ∈ B, R a b → TimelikePathIn R B a b

theorem HasConvexNhds.flip (h : HasConvexNhds R) : HasConvexNhds (flip R) := fun q O hO => by
  obtain ⟨B, hB, hBO, hp⟩ := h q O hO
  exact ⟨B, hB, hBO, fun a ha b hb hab => (hp b hb a ha hab).flip⟩

theorem isOpen_local_future (h : IsChronology R) (hc : HasConvexNhds R) {O : Set M}
    (hO : IsOpen O) (a : M) : IsOpen {x | TimelikePathIn R O a x} := by
  refine isOpen_iff_mem_nhds.2 fun q hq => ?_
  obtain ⟨γ, hγ, rfl, rfl, hγR, hγU⟩ := hq
  obtain ⟨B, hB, hBO, hp⟩ := hc (γ 1) O (hO.mem_nhds (hγU 1 (by simp)))
  have h1 : ContinuousWithinAt γ (Ioo 0 1) 1 := (hγ 1 (by simp)).mono Ioo_subset_Icc_self
  haveI : (𝓝[Ioo (0 : ℝ) 1] 1).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num)]
    simp
  obtain ⟨t, htB, ht⟩ :=
    Filter.nonempty_of_mem (Filter.inter_mem (Filter.mem_map.1 (h1 hB))
      (self_mem_nhdsWithin (s := Ioo (0 : ℝ) 1)))
  have htB' : γ t ∈ B := htB
  have hm : MapsTo (fun s : ℝ => s * t) (Icc 0 1) (Icc 0 1) := fun s hs =>
    ⟨mul_nonneg hs.1 ht.1.le, by nlinarith [hs.1, hs.2, ht.1, ht.2]⟩
  have hat : TimelikePathIn R O (γ 0) (γ t) :=
    ⟨fun s => γ (s * t), hγ.comp (by fun_prop) hm, by simp, by simp,
      fun s hs s' hs' hss => hγR _ (hm hs) _ (hm hs') (mul_lt_mul_of_pos_right hss ht.1),
      fun s hs => hγU _ (hm hs)⟩
  have hR : R (γ t) (γ 1) := hγR t ⟨ht.1.le, ht.2.le⟩ 1 (by simp) ht.2
  filter_upwards [hB, h.future_mem_nhds hR] with x hx hx'
  exact TimelikePathIn.trans (R := R) h.trans hat ((hp _ htB' x hx hx').mono hBO)

theorem local_isChronology (h : IsChronology R) (hc : HasConvexNhds R) {O : Set M}
    (hO : IsOpen O) : IsChronology fun a b : O => TimelikePathIn R O a.1 b.1 where
  trans := fun h1 h2 => TimelikePathIn.trans (R := R) h.trans h1 h2
  isOpen_future := fun p => (isOpen_local_future h hc hO p.1).preimage continuous_subtype_val
  isOpen_past := fun p => by
    have h1 := (isOpen_local_future h.flip hc.flip hO p.1).preimage
      (continuous_subtype_val (p := (· ∈ O)))
    convert h1 using 1
    ext x
    exact ⟨fun hx => TimelikePathIn.flip hx, fun hx => TimelikePathIn.flip hx⟩
  mem_closure_future := fun p => mem_closure_iff_nhds.2 fun T hT => by
    obtain ⟨B, hB, hBO, hp⟩ := hc p.1 O (hO.mem_nhds p.2)
    obtain ⟨c, ⟨⟨c', hc', rfl⟩, hcB⟩, hpc⟩ := h.exists_future
      (Filter.inter_mem (hO.isOpenMap_subtype_val.image_mem_nhds hT) hB)
    exact ⟨c', hc', (hp _ (mem_of_mem_nhds hB) _ hcB hpc).mono hBO⟩
  mem_closure_past := fun p => mem_closure_iff_nhds.2 fun T hT => by
    obtain ⟨B, hB, hBO, hp⟩ := hc p.1 O (hO.mem_nhds p.2)
    obtain ⟨c, ⟨⟨c', hc', rfl⟩, hcB⟩, hpc⟩ := h.exists_past
      (Filter.inter_mem (hO.isOpenMap_subtype_val.image_mem_nhds hT) hB)
    exact ⟨c', hc', (hp _ hcB _ (mem_of_mem_nhds hB) hpc).mono hBO⟩

section Flat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem flatChron_hasConvexNhds : HasConvexNhds (flatChron (E := E)) := fun q O hO => by
  obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.1 hO
  refine ⟨Metric.ball q ε, Metric.ball_mem_nhds q hε, hεO, fun a ha b hb hab => ?_⟩
  refine ⟨fun t => a + t • (b - a), by fun_prop, by simp, by simp, fun s _ t _ hst => ?_,
    fun t ht => (convex_ball q ε).add_smul_sub_mem ha hb ht⟩
  unfold flatChron at *
  have h1 : (a + t • (b - a)).2 - (a + s • (b - a)).2 = (t - s) • (b.2 - a.2) := by
    simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, sub_smul]
    abel
  have h2 : (a + t • (b - a)).1 - (a + s • (b - a)).1 = (t - s) * (b.1 - a.1) := by
    simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
    ring
  rw [h1, h2, norm_smul, Real.norm_of_nonneg (by linarith)]
  exact mul_lt_mul_of_pos_left hab (by linarith)

theorem flatChron_spacetimeChronology [FiniteDimensional ℝ E] :
    SpacetimeChronology (flatChron (E := E)) where
  chron := flatChron_isChronology
  paths := flatChron_hasTimelikePaths
  simple := flatChron_locallySimple
  local_chron := fun _ hO => local_isChronology flatChron_isChronology flatChron_hasConvexNhds hO

end Flat

end PhysProof.Chronology

namespace PhysProof.Chronology
assert_no_sorry flatChron_spacetimeChronology
assert_pure_kernel TimelikePathIn.trans
assert_pure_kernel local_isChronology
assert_pure_kernel flatChron_spacetimeChronology
end PhysProof.Chronology
