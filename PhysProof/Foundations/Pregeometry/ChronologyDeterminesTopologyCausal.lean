import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.ChronologyDeterminesTopologySeparation
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! Chronology and Causal Order — With timelike paths and closed causal cones, each of the two relations is recovered from the other, and the chronological isomorphisms are exactly the causal isomorphisms that are homeomorphisms. -/

namespace PhysProof.Chronology

open Topology Set TopologicalSpace

variable {M N : Type*}

structure IsCausalFor (R J : M → M → Prop) : Prop where
  refl : ∀ a, J a a
  trans : ∀ {a b c}, J a b → J b c → J a c
  of_rel : ∀ {a b}, R a b → J a b
  rel_left : ∀ {a b c}, J a b → R b c → R a c
  rel_right : ∀ {a b c}, R a b → J b c → R a c

def CausallySimple [TopologicalSpace M] (J : M → M → Prop) : Prop :=
  ∀ p, IsClosed (future J p) ∧ IsClosed (past J p)

section One

variable [TopologicalSpace M] {R J : M → M → Prop}

theorem causal_iff_future_subset (h : IsChronology R) (hJ : IsCausalFor R J)
    (hs : CausallySimple J) (p q : M) : J p q ↔ future R q ⊆ future R p := by
  refine ⟨fun hpq _ hz => hJ.rel_left hpq hz, fun hsub => ?_⟩
  have h1 : future R q ⊆ future J p := fun z hz => hJ.of_rel (hsub hz)
  exact (hs p).1.closure_subset_iff.2 h1 (h.mem_closure_future q)

theorem causal_iff_past_subset (h : IsChronology R) (hJ : IsCausalFor R J)
    (hs : CausallySimple J) (p q : M) : J p q ↔ past R p ⊆ past R q := by
  refine ⟨fun hpq _ hz => hJ.rel_right hz hpq, fun hsub => ?_⟩
  have h1 : past R p ⊆ past J q := fun z hz => hJ.of_rel (hsub hz)
  exact (hs q).2.closure_subset_iff.2 h1 (h.mem_closure_past p)

theorem chronology_eq_interior (h : IsChronology R) (hJ : IsCausalFor R J) (p : M) :
    future R p = interior (future J p) := by
  refine (interior_maximal (fun _ hz => hJ.of_rel hz) (h.isOpen_future p)).antisymm
    fun q hq => ?_
  obtain ⟨a, ha, haq⟩ := h.exists_past (mem_interior_iff_mem_nhds.1 hq)
  exact hJ.rel_left ha haq

theorem CausallySimple.reflecting (h : IsChronology R) (hJ : IsCausalFor R J)
    (hs : CausallySimple J) : Reflecting R := fun p q =>
  (causal_iff_future_subset h hJ hs p q).symm.trans (causal_iff_past_subset h hJ hs p q)

theorem CausallySimple.weaklyDistinguishing (h : IsChronology R) (hJ : IsCausalFor R J)
    (hs : CausallySimple J) (ha : ∀ a b, J a b → J b a → a = b) : WeaklyDistinguishing R :=
  fun p q h1 _ => ha p q ((causal_iff_future_subset h hJ hs p q).2 h1.ge)
    ((causal_iff_future_subset h hJ hs q p).2 h1.le)

theorem CausallySimple.stronglyCausal [T2Space M] [LocallyCompactSpace M] (h : IsChronology R)
    (hp : HasTimelikePaths R) (hJ : IsCausalFor R J) (hs : CausallySimple J)
    (ha : ∀ a b, J a b → J b a → a = b) : StronglyCausal R :=
  (hs.reflecting h hJ).stronglyCausal h hp (hs.weaklyDistinguishing h hJ ha)

end One

section Two

variable [TopologicalSpace M] [TopologicalSpace N] {R J : M → M → Prop} {S L : N → N → Prop}

theorem causal_iso_of_chronology_iso (hR : IsChronology R) (hS : IsChronology S)
    (hJ : IsCausalFor R J) (hL : IsCausalFor S L) (hJs : CausallySimple J)
    (hLs : CausallySimple L) (f : M ≃ N) (hf : ∀ a b, R a b ↔ S (f a) (f b)) (a b : M) :
    J a b ↔ L (f a) (f b) := by
  rw [causal_iff_future_subset hR hJ hJs, causal_iff_future_subset hS hL hLs,
    future_image f hf, future_image f hf, f.symm.surjective.preimage_subset_preimage_iff]

theorem chronology_iso_of_causal_homeomorph (hR : IsChronology R) (hS : IsChronology S)
    (hJ : IsCausalFor R J) (hL : IsCausalFor S L) (f : M ≃ₜ N)
    (hf : ∀ a b, J a b ↔ L (f a) (f b)) (a b : M) : R a b ↔ S (f a) (f b) := by
  have h1 : future J a = f ⁻¹' future L (f a) := Set.ext fun x => hf a x
  have h2 : future R a = f ⁻¹' future S (f a) := by
    rw [chronology_eq_interior hR hJ, chronology_eq_interior hS hL, h1, f.preimage_interior]
  exact Set.ext_iff.1 h2 b

theorem chronology_iso_iff_causal_iso_and_isHomeomorph [T2Space M] [T2Space N]
    [LocallyCompactSpace M] [LocallyCompactSpace N] (hR : IsChronology R) (hS : IsChronology S)
    (hRp : HasTimelikePaths R) (hSp : HasTimelikePaths S) (hJ : IsCausalFor R J)
    (hL : IsCausalFor S L) (hJs : CausallySimple J) (hLs : CausallySimple L)
    (ha : ∀ a b, J a b → J b a → a = b) {f : M → N} (hb : Function.Bijective f) :
    (∀ a b, R a b ↔ S (f a) (f b)) ↔ (∀ a b, J a b ↔ L (f a) (f b)) ∧ IsHomeomorph f := by
  constructor
  · intro hf
    exact ⟨causal_iso_of_chronology_iso hR hS hJ hL hJs hLs (Equiv.ofBijective f hb) hf,
      isHomeomorph_of_reflecting_source hR hS hRp hSp (hJs.reflecting hR hJ)
        (hJs.weaklyDistinguishing hR hJ ha) hb hf⟩
  · rintro ⟨hf, hh⟩
    exact chronology_iso_of_causal_homeomorph hR hS hJ hL (hh.homeomorph f) hf

end Two

end PhysProof.Chronology

namespace PhysProof.Chronology
assert_no_sorry chronology_iso_iff_causal_iso_and_isHomeomorph
assert_pure_kernel causal_iff_future_subset
assert_pure_kernel chronology_eq_interior
assert_pure_kernel CausallySimple.stronglyCausal
assert_pure_kernel chronology_iso_iff_causal_iso_and_isHomeomorph
end PhysProof.Chronology
