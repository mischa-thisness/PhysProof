import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import Mathlib.Topology.Bases
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Separation.Basic
import Mathlib.Util.AssertNoSorry

/-! Chronology Determines Topology — Strong causality holds exactly when the Alexandrov topology is the given one, so a chronological isomorphism of strongly causal spaces is a homeomorphism (Kronheimer–Penrose; Hawking–King–McCarthy). -/

namespace PhysProof.Chronology

open Topology Set TopologicalSpace

variable {M N : Type*}

def future (R : M → M → Prop) (p : M) : Set M := {q | R p q}

def past (R : M → M → Prop) (p : M) : Set M := {q | R q p}

def diamond (R : M → M → Prop) (p q : M) : Set M := future R p ∩ past R q

def diamonds (R : M → M → Prop) : Set (Set M) := {D | ∃ p q, D = diamond R p q}

def alexandrov (R : M → M → Prop) : TopologicalSpace M := generateFrom (diamonds R)

structure IsChronology [TopologicalSpace M] (R : M → M → Prop) : Prop where
  trans : ∀ {a b c}, R a b → R b c → R a c
  isOpen_future : ∀ p, IsOpen (future R p)
  isOpen_past : ∀ p, IsOpen (past R p)
  mem_closure_future : ∀ p, p ∈ closure (future R p)
  mem_closure_past : ∀ p, p ∈ closure (past R p)

def StronglyCausal [TopologicalSpace M] (R : M → M → Prop) : Prop :=
  ∀ p, ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, ∀ a b c, a ∈ V → c ∈ V → R a b → R b c → b ∈ U

theorem future_flip (R : M → M → Prop) (p : M) : future (flip R) p = past R p := rfl

theorem past_flip (R : M → M → Prop) (p : M) : past (flip R) p = future R p := rfl

theorem isOpen_iff_of_basis_diamonds [TopologicalSpace M] {R : M → M → Prop}
    (hb : IsTopologicalBasis (diamonds R)) (U : Set M) :
    IsOpen U ↔ ∀ p ∈ U, ∃ a c, p ∈ diamond R a c ∧ diamond R a c ⊆ U := by
  rw [hb.isOpen_iff]
  refine forall₂_congr fun p _ => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨a, c, rfl⟩, h⟩
    exact ⟨a, c, h⟩
  · rintro ⟨a, c, h⟩
    exact ⟨_, ⟨a, c, rfl⟩, h⟩

section One

variable [TopologicalSpace M] {R : M → M → Prop}

theorem IsChronology.flip (h : IsChronology R) : IsChronology (flip R) where
  trans := fun hab hbc => h.trans hbc hab
  isOpen_future := h.isOpen_past
  isOpen_past := h.isOpen_future
  mem_closure_future := h.mem_closure_past
  mem_closure_past := h.mem_closure_future

theorem IsChronology.exists_future (h : IsChronology R) {p : M} {U : Set M} (hU : U ∈ 𝓝 p) :
    ∃ c ∈ U, R p c :=
  (mem_closure_iff_nhds.1 (h.mem_closure_future p) U hU).imp fun _ hc => hc

theorem IsChronology.exists_past (h : IsChronology R) {p : M} {U : Set M} (hU : U ∈ 𝓝 p) :
    ∃ a ∈ U, R a p :=
  h.flip.exists_future hU

theorem IsChronology.future_mem_nhds (h : IsChronology R) {a p : M} (hap : R a p) :
    future R a ∈ 𝓝 p :=
  (h.isOpen_future a).mem_nhds hap

theorem IsChronology.past_mem_nhds (h : IsChronology R) {p c : M} (hpc : R p c) :
    past R c ∈ 𝓝 p :=
  (h.isOpen_past c).mem_nhds hpc

theorem IsChronology.exists_between (h : IsChronology R) {a b : M} (hab : R a b) :
    ∃ c, R a c ∧ R c b :=
  (h.exists_past (h.future_mem_nhds hab)).imp fun _ hc => hc

theorem IsChronology.isOpen_diamond (h : IsChronology R) (p q : M) : IsOpen (diamond R p q) :=
  (h.isOpen_future p).inter (h.isOpen_past q)

theorem IsChronology.le_alexandrov (h : IsChronology R) :
    (inferInstance : TopologicalSpace M) ≤ alexandrov R := by
  refine le_generateFrom ?_
  rintro _ ⟨p, q, rfl⟩
  exact h.isOpen_diamond p q

theorem IsChronology.exists_diamond_subset_inter (h : IsChronology R) {p q p' q' x : M}
    (hx : x ∈ diamond R p q ∩ diamond R p' q') :
    ∃ D ∈ diamonds R, x ∈ D ∧ D ⊆ diamond R p q ∩ diamond R p' q' := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
  obtain ⟨a, ⟨ha1, ha2⟩, hax⟩ := h.exists_past
    (Filter.inter_mem (h.future_mem_nhds h1) (h.future_mem_nhds h3))
  obtain ⟨c, ⟨hc1, hc2⟩, hxc⟩ := h.exists_future
    (Filter.inter_mem (h.past_mem_nhds h2) (h.past_mem_nhds h4))
  exact ⟨_, ⟨a, c, rfl⟩, ⟨hax, hxc⟩, fun y hy =>
    ⟨⟨h.trans ha1 hy.1, h.trans hy.2 hc1⟩, h.trans ha2 hy.1, h.trans hy.2 hc2⟩⟩

theorem IsChronology.sUnion_diamonds (h : IsChronology R) : ⋃₀ diamonds R = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨a, -, hax⟩ := h.exists_past (p := x) Filter.univ_mem
  obtain ⟨c, -, hxc⟩ := h.exists_future (p := x) Filter.univ_mem
  exact ⟨_, ⟨a, c, rfl⟩, hax, hxc⟩

theorem IsChronology.isTopologicalBasis_alexandrov (h : IsChronology R) :
    @IsTopologicalBasis M (alexandrov R) (diamonds R) := by
  refine @IsTopologicalBasis.mk M (alexandrov R) _ ?_ h.sUnion_diamonds rfl
  rintro _ ⟨p, q, rfl⟩ _ ⟨p', q', rfl⟩ x hx
  exact h.exists_diamond_subset_inter hx

theorem IsChronology.isOpen_alexandrov_iff (h : IsChronology R) (U : Set M) :
    IsOpen[alexandrov R] U ↔ ∀ p ∈ U, ∃ a c, p ∈ diamond R a c ∧ diamond R a c ⊆ U :=
  @isOpen_iff_of_basis_diamonds M (alexandrov R) R h.isTopologicalBasis_alexandrov U

theorem StronglyCausal.exists_diamond (h : IsChronology R) (hs : StronglyCausal R) {p : M}
    {U : Set M} (hU : U ∈ 𝓝 p) : ∃ a c, R a p ∧ R p c ∧ diamond R a c ⊆ U := by
  obtain ⟨V, hV, hVU⟩ := hs p U hU
  obtain ⟨a, haV, hap⟩ := h.exists_past hV
  obtain ⟨c, hcV, hpc⟩ := h.exists_future hV
  exact ⟨a, c, hap, hpc, fun b hb => hVU a b c haV hcV hb.1 hb.2⟩

theorem stronglyCausal_iff_exists_diamond (h : IsChronology R) :
    StronglyCausal R ↔ ∀ p, ∀ U ∈ 𝓝 p, ∃ a c, R a p ∧ R p c ∧ diamond R a c ⊆ U := by
  refine ⟨fun hs p U hU => hs.exists_diamond h hU, fun hd p U hU => ?_⟩
  obtain ⟨a, c, hap, hpc, hU'⟩ := hd p U hU
  exact ⟨diamond R a c, (h.isOpen_diamond a c).mem_nhds ⟨hap, hpc⟩, fun x y z hx hz hxy hyz =>
    hU' ⟨h.trans hx.1 hxy, h.trans hyz hz.2⟩⟩

theorem StronglyCausal.irrefl [T1Space M] (h : IsChronology R) (hs : StronglyCausal R) {p q : M}
    (hpq : p ≠ q) (hqp : R p q) : ¬ R q p := fun hq => by
  obtain ⟨V, hV, hVU⟩ := hs p {q}ᶜ (isOpen_compl_singleton.mem_nhds hpq)
  exact hVU p q p (mem_of_mem_nhds hV) (mem_of_mem_nhds hV) hqp hq rfl

end One

theorem stronglyCausal_iff_alexandrov_eq [t : TopologicalSpace M] {R : M → M → Prop}
    (h : IsChronology R) : StronglyCausal R ↔ alexandrov R = t := by
  rw [stronglyCausal_iff_exists_diamond h]
  constructor
  · intro hd
    refine le_antisymm (fun U hU => ?_) h.le_alexandrov
    refine (h.isOpen_alexandrov_iff U).2 fun p hp => ?_
    obtain ⟨a, c, hap, hpc, hU'⟩ := hd p U (hU.mem_nhds hp)
    exact ⟨a, c, ⟨hap, hpc⟩, hU'⟩
  · intro heq p U hU
    obtain ⟨O, hOU, hO, hpO⟩ := mem_nhds_iff.1 hU
    have hO' : IsOpen[alexandrov R] O := by rw [heq]; exact hO
    obtain ⟨a, c, hp, hU'⟩ := (h.isOpen_alexandrov_iff O).1 hO' p hpO
    exact ⟨a, c, hp.1, hp.2, hU'.trans hOU⟩

section Two

variable [TopologicalSpace M] [TopologicalSpace N] {R : M → M → Prop} {S : N → N → Prop}

theorem symm_rel_iff (f : M ≃ N) (hf : ∀ a b, R a b ↔ S (f a) (f b)) (a b : N) :
    S a b ↔ R (f.symm a) (f.symm b) := by
  rw [hf, f.apply_symm_apply, f.apply_symm_apply]

theorem continuous_symm_of_stronglyCausal (hR : IsChronology R) (hS : IsChronology S)
    (hRs : StronglyCausal R) (f : M ≃ N) (hf : ∀ a b, R a b ↔ S (f a) (f b)) :
    Continuous f.symm := by
  refine continuous_iff_continuousAt.2 fun q U hU => ?_
  obtain ⟨a, c, ha, hc, hU'⟩ := hRs.exists_diamond hR hU
  refine Filter.mem_map.2 (Filter.mem_of_superset
    ((hS.isOpen_diamond (f a) (f c)).mem_nhds ⟨?_, ?_⟩) fun y hy => hU' ⟨?_, ?_⟩)
  · simpa [future, hf] using ha
  · simpa [past, hf] using hc
  · simpa [future, hf] using hy.1
  · simpa [past, hf] using hy.2

theorem isHomeomorph_of_chronology_iso (hR : IsChronology R) (hS : IsChronology S)
    (hRs : StronglyCausal R) (hSs : StronglyCausal S) (f : M ≃ N)
    (hf : ∀ a b, R a b ↔ S (f a) (f b)) : IsHomeomorph f := by
  have h1 : Continuous f.symm := continuous_symm_of_stronglyCausal hR hS hRs f hf
  have h2 : Continuous f :=
    continuous_symm_of_stronglyCausal hS hR hSs f.symm (symm_rel_iff f hf)
  exact (Homeomorph.mk f h2 h1).isHomeomorph

theorem isHomeomorph_of_bijective_of_chronology (hR : IsChronology R) (hS : IsChronology S)
    (hRs : StronglyCausal R) (hSs : StronglyCausal S) {f : M → N} (hb : Function.Bijective f)
    (hf : ∀ a b, R a b ↔ S (f a) (f b)) : IsHomeomorph f :=
  isHomeomorph_of_chronology_iso hR hS hRs hSs (Equiv.ofBijective f hb) hf

theorem stronglyCausal_iff_of_homeomorph (f : M ≃ₜ N) (hf : ∀ a b, R a b ↔ S (f a) (f b)) :
    StronglyCausal R ↔ StronglyCausal S := by
  constructor
  · intro h p U hU
    obtain ⟨V, hV, hVU⟩ := h (f.symm p) (f ⁻¹' U)
      (f.continuous.continuousAt (by simpa using hU))
    refine ⟨f.symm ⁻¹' V, f.symm.continuous.continuousAt hV, fun a b c ha hc hab hbc => ?_⟩
    simpa using hVU (f.symm a) (f.symm b) (f.symm c) ha hc (by simpa [hf] using hab)
      (by simpa [hf] using hbc)
  · intro h p U hU
    obtain ⟨V, hV, hVU⟩ := h (f p) (f.symm ⁻¹' U)
      (f.symm.continuous.continuousAt (by simpa using hU))
    refine ⟨f ⁻¹' V, f.continuous.continuousAt hV, fun a b c ha hc hab hbc => ?_⟩
    simpa using hVU (f a) (f b) (f c) ha hc ((hf _ _).1 hab) ((hf _ _).1 hbc)

end Two

section Restrict

variable [TopologicalSpace M] {R : M → M → Prop}

theorem IsChronology.restrict (h : IsChronology R) {O : Set M} (hO : IsOpen O) :
    IsChronology (fun a b : O => R a b) where
  trans := h.trans
  isOpen_future := fun p => (h.isOpen_future p).preimage continuous_subtype_val
  isOpen_past := fun p => (h.isOpen_past p).preimage continuous_subtype_val
  mem_closure_future := fun p => mem_closure_iff_nhds.2 fun U hU => by
    obtain ⟨c, ⟨c', hc', rfl⟩, hpc⟩ := h.exists_future (hO.isOpenMap_subtype_val.image_mem_nhds hU)
    exact ⟨c', hc', hpc⟩
  mem_closure_past := fun p => mem_closure_iff_nhds.2 fun U hU => by
    obtain ⟨c, ⟨c', hc', rfl⟩, hpc⟩ := h.exists_past (hO.isOpenMap_subtype_val.image_mem_nhds hU)
    exact ⟨c', hc', hpc⟩

theorem StronglyCausal.restrict (h : StronglyCausal R) {O : Set M} (hO : IsOpen O) :
    StronglyCausal (fun a b : O => R a b) := fun p U hU => by
  obtain ⟨V, hV, hVU⟩ := h p _ (hO.isOpenMap_subtype_val.image_mem_nhds hU)
  refine ⟨Subtype.val ⁻¹' V, continuous_subtype_val.continuousAt hV, fun a b c ha hc hab hbc => ?_⟩
  obtain ⟨b', hb', hbb⟩ := hVU a b c ha hc hab hbc
  exact Subtype.ext hbb ▸ hb'

end Restrict

end PhysProof.Chronology

namespace PhysProof.Chronology
assert_no_sorry stronglyCausal_iff_alexandrov_eq
assert_no_sorry isHomeomorph_of_bijective_of_chronology
assert_pure_kernel stronglyCausal_iff_alexandrov_eq
assert_pure_kernel IsChronology.isTopologicalBasis_alexandrov
assert_pure_kernel continuous_symm_of_stronglyCausal
assert_pure_kernel isHomeomorph_of_bijective_of_chronology
assert_pure_kernel stronglyCausal_iff_of_homeomorph
assert_pure_kernel StronglyCausal.restrict
end PhysProof.Chronology
