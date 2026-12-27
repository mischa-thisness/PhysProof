import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.ChronologyDeterminesTopologySeparation
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! Chronology and Timelike Paths in Distinguishing Spaces — An abstract form of the key lemma in Malament's theorem, assuming timelike paths and locally simple neighbourhoods, checked only for flat space. Not Malament's theorem itself. -/

namespace PhysProof.Chronology

open Topology Set TopologicalSpace

variable {M N : Type*}

def FutureDistinguishing (R : M → M → Prop) : Prop := ∀ p q, future R p = future R q → p = q

def PastDistinguishing (R : M → M → Prop) : Prop := ∀ p q, past R p = past R q → p = q

def LocallySimple [TopologicalSpace M] (R : M → M → Prop) : Prop :=
  ∀ p, ∀ W ∈ 𝓝 p, ∃ K ∈ 𝓝 p, K ⊆ W ∧ IsCompact K ∧
    ∀ x y, (x, y) ∈ closure {z : M × M | TimelikePathIn R K z.1 z.2} →
      future R y ⊆ future R x ∧ past R x ⊆ past R y

def cone (R : M → M → Prop) (p : M) : Set M := {q | q = p ∨ R p q ∨ R q p}

section Order

variable {R : M → M → Prop} {S : N → N → Prop}

theorem FutureDistinguishing.weakly (h : FutureDistinguishing R) : WeaklyDistinguishing R :=
  fun p q h1 _ => h p q h1

theorem weaklyDistinguishing_iff_injective :
    WeaklyDistinguishing R ↔ Function.Injective fun p => (future R p, past R p) := by
  constructor
  · intro h p q hpq
    exact h p q (congrArg Prod.fst hpq) (congrArg Prod.snd hpq)
  · intro h p q h1 h2
    exact h (Prod.ext h1 h2)

theorem injective_of_weaklyDistinguishing (hw : WeaklyDistinguishing R) (f : M → N)
    (hf : ∀ a b, R a b ↔ S (f a) (f b)) : Function.Injective f := fun p q hpq =>
  hw p q (Set.ext fun x => by simp only [future, mem_ofPred_eq, hf, hpq])
    (Set.ext fun x => by simp only [past, mem_ofPred_eq, hf, hpq])

theorem FutureDistinguishing.map (hd : FutureDistinguishing R) (f : M ≃ N)
    (hf : ∀ a b, R a b ↔ S (f a) (f b)) : FutureDistinguishing S := fun p q h => by
  obtain ⟨p, rfl⟩ := f.surjective p
  obtain ⟨q, rfl⟩ := f.surjective q
  rw [future_image f hf, future_image f hf] at h
  rw [hd p q (f.symm.surjective.preimage_injective h)]

theorem PastDistinguishing.map (hd : PastDistinguishing R) (f : M ≃ N)
    (hf : ∀ a b, R a b ↔ S (f a) (f b)) : PastDistinguishing S :=
  FutureDistinguishing.map (R := flip R) (S := flip S) hd f fun a b => hf b a

end Order

section One

variable [TopologicalSpace M] {R : M → M → Prop}

theorem LocallySimple.flip (h : LocallySimple R) : LocallySimple (flip R) := fun p W hW => by
  obtain ⟨K, hK, hKW, hKc, hs⟩ := h p W hW
  refine ⟨K, hK, hKW, hKc, fun x y hxy => ?_⟩
  have hyx : Prod.swap (x, y) ∈ closure {z : M × M | TimelikePathIn R K z.1 z.2} := by
    refine map_mem_closure continuous_swap hxy fun z hz => ?_
    have hz' : TimelikePathIn (_root_.flip R) K z.1 z.2 := hz
    exact hz'.flip
  exact ⟨(hs y x hyx).2, (hs y x hyx).1⟩

theorem FutureDistinguishing.no_return [T2Space M] (h : IsChronology R)
    (hp : HasTimelikePaths R) (hl : LocallySimple R) (hd : FutureDistinguishing R) {p : M}
    {U : Set M} (hU : U ∈ 𝓝 p) :
    ∃ V ∈ 𝓝 p, ∀ b c, R p b → R b c → c ∈ V → b ∈ U := by
  by_contra hcon
  simp only [not_exists, not_and, not_forall] at hcon
  obtain ⟨K, hKp, hKU, hK, hs⟩ := hl p U hU
  have hfr : frontier K ⊆ K := hK.isClosed.frontier_subset
  obtain ⟨e, he, hcl⟩ := exists_cluster (hK.of_isClosed_subset isClosed_frontier hfr) p
    (fun V => {x | x ∈ frontier K ∧ R p x ∧ ∃ c ∈ V, TimelikePathIn R K x c})
    (fun V W hVW x hx => ⟨hx.1, hx.2.1, hx.2.2.imp fun c hc => ⟨hVW hc.1, hc.2⟩⟩)
    (fun V hV => by
      obtain ⟨b, c, hpb, hbc, hc, hb⟩ :=
        hcon (V ∩ interior K) (Filter.inter_mem hV (interior_mem_nhds.2 hKp))
      obtain ⟨x, hx, hbx, hxc⟩ := (hp b c hbc).last_entry hK.isClosed
        (fun hb' => hb (hKU (interior_subset hb'))) hc.2
      refine ⟨x, hx, ?_, c, hc.1, hxc⟩
      rcases hbx with rfl | hbx
      · exact hpb
      · exact h.trans hpb hbx)
    (fun V x hx => hx.1)
  have hep : (e, p) ∈ closure {z : M × M | TimelikePathIn R K z.1 z.2} := by
    refine mem_closure_iff_nhds.2 fun t ht => ?_
    obtain ⟨A, hA, V, hV, hAV⟩ := mem_nhds_prod_iff.1 ht
    obtain ⟨x, hxA, -, -, c, hcV, hxc⟩ := hcl V hV A hA
    exact ⟨(x, c), hAV ⟨hxA, hcV⟩, hxc⟩
  have h1 : future R p ⊆ future R e := (hs e p hep).1
  have h2 : future R e ⊆ future R p := fun z hz => by
    obtain ⟨x, hx, -, hpx, -⟩ := hcl univ Filter.univ_mem _ (h.past_mem_nhds hz)
    exact h.trans hpx hx
  have hpe := hd p e (h1.antisymm h2)
  subst hpe
  exact he.2 (mem_interior_iff_mem_nhds.2 hKp)

end One

section Two

variable [TopologicalSpace M] [TopologicalSpace N] {R : M → M → Prop} {S : N → N → Prop}

theorem tendsto_nhdsWithin_future [T2Space N] (hR : IsChronology R) (hS : IsChronology S)
    (hSp : HasTimelikePaths S) (hSl : LocallySimple S) (hSd : FutureDistinguishing S)
    (f : M ≃ N) (hf : ∀ a b, R a b ↔ S (f a) (f b)) (p : M) :
    Filter.Tendsto f (𝓝[future R p] p) (𝓝 (f p)) := fun U hU => by
  obtain ⟨V, hV, hVU⟩ := hSd.no_return hS hSp hSl hU
  obtain ⟨c, hcV, hpc⟩ := hS.exists_future hV
  have hpc' : R p (f.symm c) := by simpa [hf] using hpc
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2
    ⟨past R (f.symm c), hR.past_mem_nhds hpc', fun q hq => ?_⟩
  exact hVU (f q) c ((hf _ _).1 hq.2) (by simpa [past, hf] using hq.1) hcV

theorem tendsto_nhdsWithin_past [T2Space N] (hR : IsChronology R) (hS : IsChronology S)
    (hSp : HasTimelikePaths S) (hSl : LocallySimple S) (hSd : PastDistinguishing S)
    (f : M ≃ N) (hf : ∀ a b, R a b ↔ S (f a) (f b)) (p : M) :
    Filter.Tendsto f (𝓝[past R p] p) (𝓝 (f p)) :=
  tendsto_nhdsWithin_future (R := flip R) (S := flip S) hR.flip hS.flip hSp.flip hSl.flip hSd f
    (fun a b => hf b a) p

theorem continuousWithinAt_cone [T2Space N] (hR : IsChronology R) (hS : IsChronology S)
    (hSp : HasTimelikePaths S) (hSl : LocallySimple S) (hSf : FutureDistinguishing S)
    (hSb : PastDistinguishing S) (f : M ≃ N) (hf : ∀ a b, R a b ↔ S (f a) (f b)) (p : M) :
    ContinuousWithinAt f (cone R p) p := by
  have hc : cone R p = insert p (future R p ∪ past R p) := rfl
  rw [hc, continuousWithinAt_insert_self, ContinuousWithinAt, nhdsWithin_union]
  exact (tendsto_nhdsWithin_future hR hS hSp hSl hSf f hf p).sup
    (tendsto_nhdsWithin_past hR hS hSp hSl hSb f hf p)

theorem continuousOn_comp_timelike [T2Space N] (hR : IsChronology R) (hS : IsChronology S)
    (hSp : HasTimelikePaths S) (hSl : LocallySimple S) (hSf : FutureDistinguishing S)
    (hSb : PastDistinguishing S) (f : M ≃ N) (hf : ∀ a b, R a b ↔ S (f a) (f b)) {I : Set ℝ}
    {γ : ℝ → M} (hγ : ContinuousOn γ I) (ht : ∀ s ∈ I, ∀ t ∈ I, s < t → R (γ s) (γ t)) :
    ContinuousOn (f ∘ γ) I := fun t htI =>
  (continuousWithinAt_cone hR hS hSp hSl hSf hSb f hf (γ t)).comp (hγ t htI) fun s hs => by
    rcases lt_trichotomy s t with hst | rfl | hst
    · exact Or.inr (Or.inr (ht s hs t htI hst))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (ht t htI s hs hst))

theorem timelikePathIn_iff_of_distinguishing [T2Space M] [T2Space N] (hR : IsChronology R)
    (hS : IsChronology S) (hRp : HasTimelikePaths R) (hSp : HasTimelikePaths S)
    (hRl : LocallySimple R) (hSl : LocallySimple S) (hRf : FutureDistinguishing R)
    (hRb : PastDistinguishing R) {f : M → N} (hb : Function.Bijective f)
    (hf : ∀ a b, R a b ↔ S (f a) (f b)) (I : Set ℝ) (γ : ℝ → M) :
    (ContinuousOn γ I ∧ ∀ s ∈ I, ∀ t ∈ I, s < t → R (γ s) (γ t)) ↔
      ContinuousOn (f ∘ γ) I ∧ ∀ s ∈ I, ∀ t ∈ I, s < t → S (f (γ s)) (f (γ t)) := by
  obtain ⟨F, rfl⟩ : ∃ F : M ≃ N, f = F := ⟨Equiv.ofBijective f hb, rfl⟩
  constructor
  · rintro ⟨hc, ht⟩
    exact ⟨continuousOn_comp_timelike hR hS hSp hSl (hRf.map F hf) (hRb.map F hf) F hf hc ht,
      fun s hs t ht' hst => (hf _ _).1 (ht s hs t ht' hst)⟩
  · rintro ⟨hc, ht⟩
    refine ⟨?_, fun s hs t ht' hst => (hf _ _).2 (ht s hs t ht' hst)⟩
    have := continuousOn_comp_timelike hS hR hRp hRl hRf hRb F.symm (symm_rel_iff F hf) hc ht
    exact this.congr fun t _ => by simp

end Two

end PhysProof.Chronology

namespace PhysProof.Chronology
assert_no_sorry timelikePathIn_iff_of_distinguishing
assert_pure_kernel injective_of_weaklyDistinguishing
assert_pure_kernel weaklyDistinguishing_iff_injective
assert_pure_kernel FutureDistinguishing.no_return
assert_pure_kernel continuousWithinAt_cone
assert_pure_kernel timelikePathIn_iff_of_distinguishing
end PhysProof.Chronology
