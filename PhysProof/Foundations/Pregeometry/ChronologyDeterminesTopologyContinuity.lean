import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.ChronologyDeterminesTopologyDistinguishing
import PhysProof.Util.AssertPureKernel
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Maps.Basic
import Mathlib.Util.AssertNoSorry

/-! Continuity off a Locally Achronal Set — A chronological isomorphism of past- and future-distinguishing spaces is an open embedding on the open dense set of its continuity points, and the complement of that set is locally achronal. -/

namespace PhysProof.Chronology

open Topology Set TopologicalSpace

variable {M N : Type*}

structure SpacetimeChronology [TopologicalSpace M] (R : M → M → Prop) : Prop where
  chron : IsChronology R
  paths : HasTimelikePaths R
  simple : LocallySimple R
  local_chron : ∀ O : Set M, IsOpen O → IsChronology fun a b : O => TimelikePathIn R O a.1 b.1

theorem TimelikePathIn.mono [TopologicalSpace M] {R : M → M → Prop} {U V : Set M} {a b : M}
    (h : TimelikePathIn R U a b) (hUV : U ⊆ V) : TimelikePathIn R V a b := by
  obtain ⟨γ, hc, ha, hb, h, hU⟩ := h
  exact ⟨γ, hc, ha, hb, h, fun t ht => hUV (hU t ht)⟩

theorem TimelikePathIn.meets_frontier [TopologicalSpace M] {R : M → M → Prop} {P K : Set M}
    {a b : M} (h : TimelikePathIn R P a b) (ha : a ∈ K) (hb : b ∉ K) :
    (P ∩ frontier K).Nonempty := by
  obtain ⟨γ, hc, rfl, rfl, -, hP⟩ := h
  by_contra hne
  have hpre : IsPreconnected (γ '' Icc 0 1) := isPreconnected_Icc.image γ hc
  have hsub : γ '' Icc 0 1 ⊆ P := by
    rintro _ ⟨t, ht, rfl⟩
    exact hP t ht
  have hcov : γ '' Icc 0 1 ⊆ interior K ∪ (closure K)ᶜ := fun x hx => by
    by_contra hcon
    simp only [mem_union, mem_compl_iff, not_or, not_not] at hcon
    exact hne ⟨x, hsub hx, hcon.2, hcon.1⟩
  have h0 : γ 0 ∈ γ '' Icc 0 1 := ⟨0, by simp, rfl⟩
  have h1 : γ 1 ∈ γ '' Icc 0 1 := ⟨1, by simp, rfl⟩
  obtain ⟨x, -, hx1, hx2⟩ := hpre _ _ isOpen_interior isClosed_closure.isOpen_compl hcov
    ⟨_, h0, (hcov h0).resolve_right fun h => h (subset_closure ha)⟩
    ⟨_, h1, (hcov h1).resolve_left fun h => hb (interior_subset h)⟩
  exact hx2 (subset_closure (interior_subset hx1))

theorem local_squeeze [TopologicalSpace N] {S : N → N → Prop} (h : IsChronology S)
    (hw : WeaklyDistinguishing S) {K : Set N} (hK : IsCompact K)
    (hs : ∀ x y, (x, y) ∈ closure {z : N × N | TimelikePathIn S K z.1 z.2} →
      future S y ⊆ future S x ∧ past S x ⊆ past S y) {p : N} {U : Set N} (hU : U ∈ 𝓝 p) :
    ∃ V ∈ 𝓝 p, ∀ a b c, a ∈ V → c ∈ V → TimelikePathIn S K a b → TimelikePathIn S K b c →
      b ∈ U := by
  by_contra hcon
  simp only [not_exists, not_and, not_forall] at hcon
  obtain ⟨e, he, hcl⟩ := exists_cluster (hK.diff isOpen_interior) p
    (fun V => {b | b ∈ K \ interior U ∧ ∃ a ∈ V, ∃ c ∈ V, TimelikePathIn S K a b ∧
      TimelikePathIn S K b c})
    (fun V W hVW x hx => ⟨hx.1, hx.2.imp fun a ha => ⟨hVW ha.1, ha.2.imp fun c hc =>
      ⟨hVW hc.1, hc.2⟩⟩⟩)
    (fun V hV => by
      obtain ⟨a, b, c, ha, hc, hab, hbc, hb⟩ := hcon V hV
      refine ⟨b, ⟨?_, fun hb' => hb (interior_subset hb')⟩, a, ha, c, hc, hab, hbc⟩
      obtain ⟨γ, -, -, rfl, -, hγ⟩ := hab
      exact hγ 1 (by simp))
    (fun V x hx => hx.1)
  have h1 : (p, e) ∈ closure {z : N × N | TimelikePathIn S K z.1 z.2} := by
    refine mem_closure_iff_nhds.2 fun t ht => ?_
    obtain ⟨V, hV, A, hA, hAV⟩ := mem_nhds_prod_iff.1 ht
    obtain ⟨x, hxA, -, a, ha, _, _, hax, _⟩ := hcl V hV A hA
    exact ⟨(a, x), hAV ⟨ha, hxA⟩, hax⟩
  have h2 : (e, p) ∈ closure {z : N × N | TimelikePathIn S K z.1 z.2} := by
    refine mem_closure_iff_nhds.2 fun t ht => ?_
    obtain ⟨A, hA, V, hV, hAV⟩ := mem_nhds_prod_iff.1 ht
    obtain ⟨x, hxA, -, _, _, c, hc, _, hxc⟩ := hcl V hV A hA
    exact ⟨(x, c), hAV ⟨hxA, hc⟩, hxc⟩
  have hpe := hw p e ((hs _ _ h2).1.antisymm (hs _ _ h1).1)
    ((hs _ _ h1).2.antisymm (hs _ _ h2).2)
  subst hpe
  exact he.2 (mem_interior_iff_mem_nhds.2 hU)

section Two

variable [TopologicalSpace M] [TopologicalSpace N] {R : M → M → Prop} {S : N → N → Prop}

theorem TimelikePathIn.map [T2Space N] (hR : IsChronology R) (hS : SpacetimeChronology S)
    (hSf : FutureDistinguishing S) (hSb : PastDistinguishing S) (f : M ≃ N)
    (hf : ∀ a b, R a b ↔ S (f a) (f b)) {O : Set M} {K : Set N} (hOK : ∀ x ∈ O, f x ∈ K)
    {a b : M} (h : TimelikePathIn R O a b) : TimelikePathIn S K (f a) (f b) := by
  obtain ⟨γ, hc, rfl, rfl, h, hO⟩ := h
  exact ⟨f ∘ γ, continuousOn_comp_timelike hR hS.chron hS.paths hS.simple hSf hSb f hf hc h,
    rfl, rfl, fun s hs t ht hst => (hf _ _).1 (h s hs t ht hst), fun t ht => hOK _ (hO t ht)⟩

theorem exists_local_past (hR : SpacetimeChronology R) {O : Set M} (hO : IsOpen O) {q : M}
    (hq : q ∈ O) {A : Set M} (hA : A ∈ 𝓝[past R q] q) : ∃ u ∈ A, ∃ hu : u ∈ O,
      {x : M | TimelikePathIn R O u x} ∈ 𝓝 q := by
  obtain ⟨T, hT, hTA⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hA
  have hl := hR.local_chron O hO
  obtain ⟨u, huT, huq⟩ := hl.exists_past (p := ⟨q, hq⟩)
    (continuous_subtype_val.continuousAt.preimage_mem_nhds hT)
  refine ⟨u.1, hTA ⟨huT, huq.rel⟩, u.2, ?_⟩
  refine Filter.mem_of_superset
    (hO.isOpenMap_subtype_val.image_mem_nhds (hl.future_mem_nhds huq)) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hx

theorem exists_local_future (hR : SpacetimeChronology R) {O : Set M} (hO : IsOpen O) {q : M}
    (hq : q ∈ O) {A : Set M} (hA : A ∈ 𝓝[future R q] q) : ∃ v ∈ A, ∃ hv : v ∈ O,
      {x : M | TimelikePathIn R O x v} ∈ 𝓝 q := by
  obtain ⟨T, hT, hTA⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hA
  have hl := hR.local_chron O hO
  obtain ⟨u, huT, huq⟩ := hl.exists_future (p := ⟨q, hq⟩)
    (continuous_subtype_val.continuousAt.preimage_mem_nhds hT)
  refine ⟨u.1, hTA ⟨huT, huq.rel⟩, u.2, ?_⟩
  refine Filter.mem_of_superset
    (hO.isOpenMap_subtype_val.image_mem_nhds (hl.past_mem_nhds huq)) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hx

theorem continuousAt_of_mapsTo_simple [T2Space N] (hR : SpacetimeChronology R)
    (hS : SpacetimeChronology S) (hSf : FutureDistinguishing S) (hSb : PastDistinguishing S)
    (f : M ≃ N) (hf : ∀ a b, R a b ↔ S (f a) (f b)) {O : Set M} (hO : IsOpen O) {q : M}
    (hq : q ∈ O) {K : Set N} (hK : IsCompact K)
    (hs : ∀ x y, (x, y) ∈ closure {z : N × N | TimelikePathIn S K z.1 z.2} →
      future S y ⊆ future S x ∧ past S x ⊆ past S y) (hOK : ∀ x ∈ O, f x ∈ K) :
    ContinuousAt f q := fun U hU => by
  obtain ⟨V, hV, hVU⟩ := local_squeeze hS.chron hSf.weakly hK hs hU
  obtain ⟨u, huV, -, hu⟩ := exists_local_past hR hO hq
    (tendsto_nhdsWithin_past hR.chron hS.chron hS.paths hS.simple hSb f hf q hV)
  obtain ⟨v, hvV, -, hv⟩ := exists_local_future hR hO hq
    (tendsto_nhdsWithin_future hR.chron hS.chron hS.paths hS.simple hSf f hf q hV)
  refine Filter.mem_map.2 (Filter.mem_of_superset (Filter.inter_mem hu hv) ?_)
  rintro x ⟨hx1, hx2⟩
  exact hVU _ _ _ huV hvV (TimelikePathIn.map hR.chron hS hSf hSb f hf hOK hx1)
    (TimelikePathIn.map hR.chron hS hSf hSb f hf hOK hx2)

theorem isOpen_continuousAt [T2Space N] (hR : SpacetimeChronology R)
    (hS : SpacetimeChronology S) (hSf : FutureDistinguishing S) (hSb : PastDistinguishing S)
    (f : M ≃ N) (hf : ∀ a b, R a b ↔ S (f a) (f b)) : IsOpen {q | ContinuousAt f q} := by
  refine isOpen_iff_mem_nhds.2 fun q hq => ?_
  obtain ⟨K, hK, -, hKc, hs⟩ := hS.simple (f q) univ Filter.univ_mem
  obtain ⟨O, hOK, hO, hqO⟩ := mem_nhds_iff.1 (hq hK)
  exact Filter.mem_of_superset (hO.mem_nhds hqO) fun x hx =>
    continuousAt_of_mapsTo_simple hR hS hSf hSb f hf hO hx hKc hs hOK

theorem eventually_continuousAt_of_related [T2Space N] (hR : SpacetimeChronology R)
    (hS : SpacetimeChronology S) (hSf : FutureDistinguishing S) (hSb : PastDistinguishing S)
    (f : M ≃ N) (hf : ∀ a b, R a b ↔ S (f a) (f b)) (q : M) :
    ∃ V ∈ 𝓝 q, ∀ x ∈ V, R q x ∨ R x q → ContinuousAt f x := by
  obtain ⟨K, hK, -, hKc, hs⟩ := hS.simple (f q) univ Filter.univ_mem
  obtain ⟨T, hT, hTK⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (tendsto_nhdsWithin_future hR.chron hS.chron hS.paths hS.simple hSf f hf q hK)
  obtain ⟨T', hT', hTK'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (tendsto_nhdsWithin_past hR.chron hS.chron hS.paths hS.simple hSb f hf q hK)
  refine ⟨interior T ∩ interior T',
    Filter.inter_mem (interior_mem_nhds.2 hT) (interior_mem_nhds.2 hT'), ?_⟩
  rintro x ⟨hx1, hx2⟩ (hx | hx)
  · exact continuousAt_of_mapsTo_simple hR hS hSf hSb f hf
      (isOpen_interior.inter (hR.chron.isOpen_future q)) ⟨hx1, hx⟩ hKc hs
      fun y hy => hTK ⟨interior_subset hy.1, hy.2⟩
  · exact continuousAt_of_mapsTo_simple hR hS hSf hSb f hf
      (isOpen_interior.inter (hR.chron.isOpen_past q)) ⟨hx2, hx⟩ hKc hs
      fun y hy => hTK' ⟨interior_subset hy.1, hy.2⟩

theorem image_mem_nhds_of_continuousAt [T2Space M] [T2Space N] (hR : SpacetimeChronology R)
    (hS : SpacetimeChronology S) (hRf : FutureDistinguishing R) (hRb : PastDistinguishing R)
    (f : M ≃ N) (hf : ∀ a b, R a b ↔ S (f a) (f b)) {q : M} (hq : ContinuousAt f q)
    {W : Set M} (hW : W ∈ 𝓝 q) : f '' W ∈ 𝓝 (f q) := by
  have hSf := hRf.map f hf
  have hSb := hRb.map f hf
  obtain ⟨K, hK, hKW, hKc, -⟩ := hR.simple q _
    (Filter.inter_mem hW ((isOpen_continuousAt hR hS hSf hSb f hf).mem_nhds hq))
  have hfr : IsCompact (frontier K) :=
    hKc.of_isClosed_subset isClosed_frontier hKc.isClosed.frontier_subset
  have hcont : ContinuousOn f (frontier K) := fun x hx =>
    ContinuousAt.continuousWithinAt (hKW (hKc.isClosed.frontier_subset hx)).2
  have hP : IsOpen (f '' frontier K)ᶜ := (hfr.image_of_continuousOn hcont).isClosed.isOpen_compl
  have hqP : f q ∈ (f '' frontier K)ᶜ := by
    rintro ⟨x, hx, hxq⟩
    rw [f.injective hxq] at hx
    exact hx.2 (mem_interior_iff_mem_nhds.2 hK)
  have hK' : K ∈ 𝓝 (f.symm (f q)) := by rwa [f.symm_apply_apply]
  obtain ⟨u, huK, -, hu⟩ := exists_local_past hS hP hqP
    (tendsto_nhdsWithin_past hS.chron hR.chron hR.paths hR.simple hRb f.symm
      (symm_rel_iff f hf) (f q) hK')
  filter_upwards [hu] with x hx
  refine ⟨f.symm x, ?_, f.apply_symm_apply x⟩
  by_contra hxW
  have hpath : TimelikePathIn R (f ⁻¹' (f '' frontier K)ᶜ) (f.symm u) (f.symm x) :=
    TimelikePathIn.map hS.chron hR hRf hRb f.symm (symm_rel_iff f hf)
      (fun y hy => by simpa using hy) hx
  obtain ⟨z, hz, hzK⟩ := hpath.meets_frontier huK fun h => hxW (hKW h).1
  exact hz ⟨z, hzK, rfl⟩

theorem exists_open_dense_isOpenEmbedding_of_distinguishing [T2Space M] [T2Space N]
    (hR : SpacetimeChronology R) (hS : SpacetimeChronology S) (hRf : FutureDistinguishing R)
    (hRb : PastDistinguishing R) {f : M → N} (hb : Function.Bijective f)
    (hf : ∀ a b, R a b ↔ S (f a) (f b)) :
    ∃ C : Set M, IsOpen C ∧ Dense C ∧ (∀ x, x ∈ C ↔ ContinuousAt f x) ∧
      IsOpenEmbedding (C.restrict f) ∧
      ∀ q, ∃ V ∈ 𝓝 q, ∀ x ∈ V, R q x ∨ R x q → x ∈ C := by
  obtain ⟨F, rfl⟩ : ∃ F : M ≃ N, f = F := ⟨Equiv.ofBijective f hb, rfl⟩
  have hSf := hRf.map F hf
  have hSb := hRb.map F hf
  have hC : IsOpen {q | ContinuousAt F q} := isOpen_continuousAt hR hS hSf hSb F hf
  have hrel := eventually_continuousAt_of_related hR hS hSf hSb F hf
  refine ⟨{q | ContinuousAt F q}, hC, fun q => ?_, fun x => Iff.rfl, ?_, hrel⟩
  · refine mem_closure_iff_nhds.2 fun T hT => ?_
    obtain ⟨V, hV, hVC⟩ := hrel q
    obtain ⟨c, hc, hqc⟩ := hR.chron.exists_future (Filter.inter_mem hT hV)
    exact ⟨c, hc.1, hVC c hc.2 (Or.inl hqc)⟩
  · refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · exact continuousOn_iff_continuous_restrict.1 fun x hx =>
        ContinuousAt.continuousWithinAt hx
    · exact F.injective.comp Subtype.val_injective
    · refine isOpenMap_iff_nhds_le.2 fun x T hT => ?_
      have h1 : Subtype.val '' (Set.restrict {q | ContinuousAt F q} F ⁻¹' T) ∈ 𝓝 x.1 :=
        hC.isOpenMap_subtype_val.image_mem_nhds hT
      refine Filter.mem_of_superset
        (image_mem_nhds_of_continuousAt hR hS hRf hRb F hf x.2 h1) ?_
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact hy

end Two

end PhysProof.Chronology

namespace PhysProof.Chronology
assert_no_sorry exists_open_dense_isOpenEmbedding_of_distinguishing
assert_pure_kernel local_squeeze
assert_pure_kernel continuousAt_of_mapsTo_simple
assert_pure_kernel image_mem_nhds_of_continuousAt
assert_pure_kernel exists_open_dense_isOpenEmbedding_of_distinguishing
end PhysProof.Chronology
