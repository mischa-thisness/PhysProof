import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.ChronologyDeterminesTopology
import PhysProof.Util.AssertPureKernel
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.Lift
import Mathlib.Util.AssertNoSorry

/-! Chronology and Separation — With timelike paths, strong causality is equivalent to a Hausdorff Alexandrov topology and follows from reflection plus distinction, so one-sided order hypotheses make chronological isomorphisms homeomorphisms. -/

namespace PhysProof.Chronology

open Topology Set TopologicalSpace

variable {M N : Type*}

def TimelikePathIn [TopologicalSpace M] (R : M → M → Prop) (U : Set M) (a b : M) : Prop :=
  ∃ γ : ℝ → M, ContinuousOn γ (Icc 0 1) ∧ γ 0 = a ∧ γ 1 = b ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s < t → R (γ s) (γ t)) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U

def HasTimelikePaths [TopologicalSpace M] (R : M → M → Prop) : Prop :=
  ∀ a b, R a b → TimelikePathIn R univ a b

def DiamondsSeparate (R : M → M → Prop) : Prop :=
  ∀ p q, p ≠ q → ∃ a c a' c', p ∈ diamond R a c ∧ q ∈ diamond R a' c' ∧
    Disjoint (diamond R a c) (diamond R a' c')

def Reflecting (R : M → M → Prop) : Prop :=
  ∀ p q, future R q ⊆ future R p ↔ past R p ⊆ past R q

def WeaklyDistinguishing (R : M → M → Prop) : Prop :=
  ∀ p q, future R p = future R q → past R p = past R q → p = q

section One

variable [TopologicalSpace M] {R : M → M → Prop}

theorem TimelikePathIn.rel {U : Set M} {a b : M} (h : TimelikePathIn R U a b) : R a b := by
  obtain ⟨γ, -, rfl, rfl, h, -⟩ := h
  exact h 0 (by simp) 1 (by simp) one_pos

theorem TimelikePathIn.flip {U : Set M} {a b : M} (h : TimelikePathIn R U a b) :
    TimelikePathIn (flip R) U b a := by
  obtain ⟨γ, hc, ha, hb, h, hU⟩ := h
  have hm : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨fun t => γ (1 - t), hc.comp (by fun_prop) hm, by simpa using hb, by simpa using ha,
    fun s hs t ht hst => h _ (hm ht) _ (hm hs) (by linarith), fun t ht => hU _ (hm ht)⟩

theorem HasTimelikePaths.flip (h : HasTimelikePaths R) : HasTimelikePaths (flip R) :=
  fun a b hab => (h b a hab).flip

theorem TimelikePathIn.last_entry {K : Set M} (hK : IsClosed K) {a b : M}
    (h : TimelikePathIn R univ a b) (ha : a ∉ interior K) (hb : b ∈ interior K) :
    ∃ e ∈ frontier K, (e = a ∨ R a e) ∧ TimelikePathIn R K e b := by
  obtain ⟨γ, hc, rfl, rfl, h, -⟩ := h
  have hT : IsCompact (Icc (0 : ℝ) 1 ∩ γ ⁻¹' (interior K)ᶜ) :=
    isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isOpen_interior.isClosed_compl)
      inter_subset_left
  obtain ⟨u, ⟨hu, huK⟩, hmax⟩ := hT.exists_isGreatest ⟨0, by simp, ha⟩
  have hu1 : u < 1 := lt_of_le_of_ne hu.2 fun h1 => huK (by rw [h1]; exact hb)
  have hin : ∀ t ∈ Ioc u 1, γ t ∈ interior K := fun t ht => by
    by_contra hcon
    exact absurd (hmax ⟨⟨hu.1.trans ht.1.le, ht.2⟩, hcon⟩) (not_le.2 ht.1)
  have hsub : Ioc u 1 ⊆ Icc (0 : ℝ) 1 := fun t ht => ⟨hu.1.trans ht.1.le, ht.2⟩
  have hucl : u ∈ closure (Ioc u 1) := by
    rw [closure_Ioc hu1.ne]
    exact ⟨le_rfl, hu1.le⟩
  have hue : γ u ∈ K := by
    have := ((hc u hu).mono hsub).mem_closure hucl hin
    exact hK.closure_subset_iff.2 interior_subset this
  have hm : MapsTo (fun s : ℝ => u + s * (1 - u)) (Icc 0 1) (Icc 0 1) := fun s hs =>
    ⟨by nlinarith [hs.1, hu.1], by nlinarith [hs.2]⟩
  refine ⟨γ u, ⟨subset_closure hue, huK⟩, ?_, fun s => γ (u + s * (1 - u)),
    hc.comp (by fun_prop) hm, by simp, by simp,
    fun s hs t ht hst => h _ (hm hs) _ (hm ht) (by nlinarith), fun s hs => ?_⟩
  · rcases hu.1.eq_or_lt with h0 | h0
    · exact Or.inl (by rw [← h0])
    · exact Or.inr (h 0 (by simp) u hu h0)
  · rcases hs.1.eq_or_lt with h0 | h0
    · simpa [← h0] using hue
    · exact interior_subset (hin _ ⟨by nlinarith, (hm hs).2⟩)

theorem exists_cluster {C : Set M} (hC : IsCompact C) (p : M) (E : Set M → Set M)
    (hE : Monotone E) (hne : ∀ V ∈ 𝓝 p, (E V).Nonempty) (hEC : ∀ V, E V ⊆ C) :
    ∃ e ∈ C, ∀ V ∈ 𝓝 p, ∀ A ∈ 𝓝 e, ∃ x ∈ A, x ∈ E V := by
  have hF : ((𝓝 p).lift' E).NeBot := (Filter.lift'_neBot_iff hE).2 hne
  obtain ⟨e, he, hcl⟩ := hC (f := (𝓝 p).lift' E)
    (Filter.le_principal_iff.2 (Filter.mem_of_superset
      (Filter.mem_lift' Filter.univ_mem) (hEC _)))
  exact ⟨e, he, fun V hV A hA => (clusterPt_iff_nonempty.1 hcl hA (Filter.mem_lift' hV)).imp
    fun _ hx => hx⟩

theorem exists_limit_of_not_stronglyCausal [T2Space M] [LocallyCompactSpace M]
    (hp : HasTimelikePaths R) (htr : ∀ {a b c}, R a b → R b c → R a c)
    (hs : ¬ StronglyCausal R) :
    ∃ p e, p ≠ e ∧ ∀ V ∈ 𝓝 p, ∀ A ∈ 𝓝 e, ∃ x ∈ A, ∃ a ∈ V, ∃ c ∈ V, R a x ∧ R x c := by
  simp only [StronglyCausal, not_forall, not_exists, not_and] at hs
  obtain ⟨p, U, hU, hbad⟩ := hs
  obtain ⟨K, hKp, hKU, hK⟩ := local_compact_nhds hU
  have hfr : frontier K ⊆ K := hK.isClosed.frontier_subset
  obtain ⟨e, he, hcl⟩ := exists_cluster (hK.of_isClosed_subset isClosed_frontier hfr) p
    (fun V => {x | x ∈ frontier K ∧ ∃ a ∈ V, ∃ c ∈ V, R a x ∧ R x c})
    (fun V W hVW x hx => ⟨hx.1, hx.2.imp fun a ha => ⟨hVW ha.1, ha.2.imp fun c hc =>
      ⟨hVW hc.1, hc.2⟩⟩⟩)
    (fun V hV => by
      have := hbad (V ∩ interior K) (Filter.inter_mem hV (interior_mem_nhds.2 hKp))
      obtain ⟨a, b, c, ha, hc, hab, hbc, hb⟩ := this
      obtain ⟨x, hx, hbx, hxc⟩ := (hp b c hbc).last_entry hK.isClosed
        (fun hb' => hb (hKU (interior_subset hb'))) hc.2
      refine ⟨x, hx, a, ha.1, c, hc.1, ?_, hxc.rel⟩
      rcases hbx with rfl | hbx
      · exact hab
      · exact htr hab hbx)
    (fun V x hx => hx.1)
  refine ⟨p, e, ?_, fun V hV A hA => ?_⟩
  · rintro rfl
    exact he.2 (mem_interior_iff_mem_nhds.2 hKp)
  · obtain ⟨x, hxA, -, hx⟩ := hcl V hV A hA
    exact ⟨x, hxA, hx⟩

theorem StronglyCausal.diamondsSeparate [T2Space M] (h : IsChronology R)
    (hs : StronglyCausal R) : DiamondsSeparate R := fun p q hpq => by
  obtain ⟨U, V, hU, hV, hUV⟩ := t2_separation_nhds hpq
  obtain ⟨a, c, ha, hc, hac⟩ := hs.exists_diamond h hU
  obtain ⟨a', c', ha', hc', hac'⟩ := hs.exists_diamond h hV
  exact ⟨a, c, a', c', ⟨ha, hc⟩, ⟨ha', hc'⟩, hUV.mono hac hac'⟩

theorem DiamondsSeparate.stronglyCausal [T2Space M] [LocallyCompactSpace M] (h : IsChronology R)
    (hp : HasTimelikePaths R) (hd : DiamondsSeparate R) : StronglyCausal R := by
  by_contra hs
  obtain ⟨p, e, hpe, hlim⟩ := exists_limit_of_not_stronglyCausal hp h.trans hs
  obtain ⟨a, c, a', c', hpm, hem, hdis⟩ := hd p e hpe
  obtain ⟨x, hx, y, hy, z, hz, hyx, hxz⟩ := hlim _ ((h.isOpen_diamond a c).mem_nhds hpm)
    _ ((h.isOpen_diamond a' c').mem_nhds hem)
  exact Set.disjoint_left.1 hdis ⟨h.trans hy.1 hyx, h.trans hxz hz.2⟩ hx

theorem stronglyCausal_iff_diamondsSeparate [T2Space M] [LocallyCompactSpace M]
    (h : IsChronology R) (hp : HasTimelikePaths R) : StronglyCausal R ↔ DiamondsSeparate R :=
  ⟨fun hs => hs.diamondsSeparate h, fun hd => hd.stronglyCausal h hp⟩

theorem t2Space_alexandrov_iff (h : IsChronology R) :
    @T2Space M (alexandrov R) ↔ DiamondsSeparate R := by
  constructor
  · intro ht p q hpq
    obtain ⟨u, v, hu, hv, hpu, hqv, huv⟩ := @t2_separation M (alexandrov R) ht p q hpq
    obtain ⟨_, ⟨a, c, rfl⟩, hp, hac⟩ :=
      h.isTopologicalBasis_alexandrov.exists_subset_of_mem_open hpu hu
    obtain ⟨_, ⟨a', c', rfl⟩, hq, hac'⟩ :=
      h.isTopologicalBasis_alexandrov.exists_subset_of_mem_open hqv hv
    exact ⟨a, c, a', c', hp, hq, huv.mono hac hac'⟩
  · intro hd
    refine @T2Space.mk M (alexandrov R) fun p q hpq => ?_
    obtain ⟨a, c, a', c', hp, hq, hdis⟩ := hd p q hpq
    exact ⟨_, _, isOpen_generateFrom_of_mem ⟨a, c, rfl⟩,
      isOpen_generateFrom_of_mem ⟨a', c', rfl⟩, hp, hq, hdis⟩

theorem stronglyCausal_iff_t2Space_alexandrov [T2Space M] [LocallyCompactSpace M]
    (h : IsChronology R) (hp : HasTimelikePaths R) :
    StronglyCausal R ↔ @T2Space M (alexandrov R) :=
  (stronglyCausal_iff_diamondsSeparate h hp).trans (t2Space_alexandrov_iff h).symm

theorem Reflecting.flip (h : Reflecting R) : Reflecting (flip R) := fun p q => (h q p).symm

theorem past_subset_of_limit (h : IsChronology R) (hr : Reflecting R) {p e : M}
    (hlim : ∀ V ∈ 𝓝 p, ∀ A ∈ 𝓝 e, ∃ x ∈ A, ∃ a ∈ V, R a x) : past R p ⊆ past R e := by
  intro w hw
  obtain ⟨w', hww', hw'p⟩ := h.exists_between hw
  refine (hr w' e).1 (fun z hz => ?_) hww'
  obtain ⟨x, hx, a, ha, hax⟩ := hlim _ (h.future_mem_nhds hw'p) _ (h.past_mem_nhds hz)
  exact h.trans ha (h.trans hax hx)

theorem Reflecting.stronglyCausal [T2Space M] [LocallyCompactSpace M] (h : IsChronology R)
    (hp : HasTimelikePaths R) (hr : Reflecting R) (hw : WeaklyDistinguishing R) :
    StronglyCausal R := by
  by_contra hs
  obtain ⟨p, e, hpe, hlim⟩ := exists_limit_of_not_stronglyCausal hp h.trans hs
  have h1 : past R p ⊆ past R e := past_subset_of_limit h hr fun V hV A hA => by
    obtain ⟨x, hx, a, ha, _, _, hax, _⟩ := hlim V hV A hA
    exact ⟨x, hx, a, ha, hax⟩
  have h2 : future R p ⊆ future R e :=
    past_subset_of_limit h.flip hr.flip fun V hV A hA => by
      obtain ⟨x, hx, _, _, c, hc, _, hxc⟩ := hlim V hV A hA
      exact ⟨x, hx, c, hc, hxc⟩
  exact hpe (hw p e (h2.antisymm ((hr p e).2 h1)) (h1.antisymm ((hr e p).1 h2)))

end One

section Two

variable {R : M → M → Prop} {S : N → N → Prop}

theorem future_image (f : M ≃ N) (hf : ∀ a b, R a b ↔ S (f a) (f b)) (p : M) :
    future S (f p) = f.symm ⁻¹' future R p := by
  ext y
  simp [future, hf]

theorem past_image (f : M ≃ N) (hf : ∀ a b, R a b ↔ S (f a) (f b)) (p : M) :
    past S (f p) = f.symm ⁻¹' past R p := by
  ext y
  simp [past, hf]

theorem DiamondsSeparate.map (hd : DiamondsSeparate R) (f : M ≃ N)
    (hf : ∀ a b, R a b ↔ S (f a) (f b)) : DiamondsSeparate S := fun p q hpq => by
  obtain ⟨a, c, a', c', hp, hq, hdis⟩ := hd _ _ (f.symm.injective.ne hpq)
  have key : ∀ x y, diamond S (f x) (f y) = f.symm ⁻¹' diamond R x y := fun x y => by
    simp only [diamond, future_image f hf, past_image f hf, preimage_inter]
  refine ⟨f a, f c, f a', f c', ?_, ?_, ?_⟩
  · rw [key]; exact hp
  · rw [key]; exact hq
  · rw [key, key]; exact hdis.preimage _

theorem Reflecting.map (hr : Reflecting R) (f : M ≃ N)
    (hf : ∀ a b, R a b ↔ S (f a) (f b)) : Reflecting S := fun p q => by
  obtain ⟨p, rfl⟩ := f.surjective p
  obtain ⟨q, rfl⟩ := f.surjective q
  rw [future_image f hf, future_image f hf, past_image f hf, past_image f hf,
    f.symm.surjective.preimage_subset_preimage_iff, f.symm.surjective.preimage_subset_preimage_iff]
  exact hr p q

theorem WeaklyDistinguishing.map (hw : WeaklyDistinguishing R) (f : M ≃ N)
    (hf : ∀ a b, R a b ↔ S (f a) (f b)) : WeaklyDistinguishing S := fun p q h1 h2 => by
  obtain ⟨p, rfl⟩ := f.surjective p
  obtain ⟨q, rfl⟩ := f.surjective q
  rw [future_image f hf, future_image f hf] at h1
  rw [past_image f hf, past_image f hf] at h2
  rw [hw p q (f.symm.surjective.preimage_injective h1) (f.symm.surjective.preimage_injective h2)]

variable [TopologicalSpace M] [TopologicalSpace N]

theorem isHomeomorph_of_stronglyCausal_source [T2Space M] [T2Space N] [LocallyCompactSpace N]
    (hR : IsChronology R) (hS : IsChronology S) (hSp : HasTimelikePaths S)
    (hRs : StronglyCausal R) {f : M → N} (hb : Function.Bijective f)
    (hf : ∀ a b, R a b ↔ S (f a) (f b)) : StronglyCausal S ∧ IsHomeomorph f := by
  have hSs : StronglyCausal S :=
    ((hRs.diamondsSeparate hR).map (Equiv.ofBijective f hb) hf).stronglyCausal hS hSp
  exact ⟨hSs, isHomeomorph_of_bijective_of_chronology hR hS hRs hSs hb hf⟩

theorem isHomeomorph_of_reflecting_source [T2Space M] [T2Space N] [LocallyCompactSpace M]
    [LocallyCompactSpace N] (hR : IsChronology R) (hS : IsChronology S)
    (hRp : HasTimelikePaths R) (hSp : HasTimelikePaths S) (hr : Reflecting R)
    (hw : WeaklyDistinguishing R) {f : M → N} (hb : Function.Bijective f)
    (hf : ∀ a b, R a b ↔ S (f a) (f b)) : IsHomeomorph f :=
  (isHomeomorph_of_stronglyCausal_source hR hS hSp (hr.stronglyCausal hR hRp hw) hb hf).2

end Two

end PhysProof.Chronology

namespace PhysProof.Chronology
assert_no_sorry stronglyCausal_iff_t2Space_alexandrov
assert_no_sorry isHomeomorph_of_reflecting_source
assert_pure_kernel stronglyCausal_iff_t2Space_alexandrov
assert_pure_kernel Reflecting.stronglyCausal
assert_pure_kernel isHomeomorph_of_stronglyCausal_source
assert_pure_kernel isHomeomorph_of_reflecting_source
end PhysProof.Chronology
