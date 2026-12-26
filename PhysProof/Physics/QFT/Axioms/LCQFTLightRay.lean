import PhysProof.Physics.QFT.Axioms.CausalMixin
import Mathlib.Algebra.FreeMonoid.Basic

/-! A Locally Covariant Theory on Light Rays — Each light ray in an open Minkowski region gets a free monoid. Causality and the time-slice axiom hold; nonempty open convex regions have non-commutative algebras. Trivial elsewhere. -/

namespace PhysProof

def NullAdj {X : Type*} [HasCausalOrder X] (x y : X) : Prop :=
  x = y ∨ IsNullPair x y ∨ IsNullPair y x

def lightRay {X : Type*} [HasCausalOrder X] (x y : X) : Set X :=
  {z | NullAdj x z ∧ NullAdj y z}

def IsLightRay {X : Type*} [HasCausalOrder X] (L : Set X) : Prop :=
  ∃ x y, IsNullPair x y ∧ L = lightRay x y

theorem left_mem_lightRay {X : Type*} [HasCausalOrder X] {x y : X} (h : IsNullPair x y) :
    x ∈ lightRay x y :=
  ⟨Or.inl rfl, Or.inr (Or.inr h)⟩

theorem right_mem_lightRay {X : Type*} [HasCausalOrder X] {x y : X} (h : IsNullPair x y) :
    y ∈ lightRay x y :=
  ⟨Or.inr (Or.inl h), Or.inl rfl⟩

namespace LCQFT

theorem mem_lightRay_iff {x y z : MinkowskiSpace} (h : IsNullPair x y) :
    z ∈ lightRay x y ↔ ∃ t, z = rayPoint x y t := by
  obtain ⟨hxy, hne, h0⟩ := isNullPair_iff.1 h
  constructor
  · rintro ⟨hx, hy⟩
    rcases hx with rfl | hx | hx
    · exact ⟨0, (rayPoint_zero _ _).symm⟩
    · rcases hy with rfl | hy | hy
      · exact ⟨1, (rayPoint_one _ _).symm⟩
      · obtain ⟨hxz, hxzne, hxz0⟩ := isNullPair_iff.1 hx
        obtain ⟨s, hs⟩ := exists_rayPoint_of_between hxy hy.1 hxzne hxz0
        have hs0 : s ≠ 0 := by
          rintro rfl
          rw [rayPoint_zero] at hs
          exact hne hs.symm
        refine ⟨s⁻¹, funext fun i => ?_⟩
        have := congrFun hs i
        simp only [rayPoint] at this ⊢
        rw [this]
        field_simp
        ring
      · exact exists_rayPoint_of_between hx.1 hy.1 hne h0
    · rcases hy with rfl | hy | hy
      · exact ⟨1, (rayPoint_one _ _).symm⟩
      · exact (hne (minkowskiPrecedes_antisymm hxy (minkowskiPrecedes_trans hy.1 hx.1))).elim
      · obtain ⟨hzy, hzyne, hzy0⟩ := isNullPair_iff.1 hy
        obtain ⟨s, hs⟩ := exists_rayPoint_of_between hx.1 hxy hzyne hzy0
        have hs1 : 1 - s ≠ 0 := by
          intro h1
          obtain rfl : s = 1 := by linarith
          rw [rayPoint_one] at hs
          exact hne hs
        refine ⟨-s / (1 - s), funext fun i => ?_⟩
        have := congrFun hs i
        simp only [rayPoint] at this ⊢
        rw [this]
        field_simp
        ring
  · rintro ⟨t, rfl⟩
    have key : ∀ s, NullAdj (rayPoint x y s) (rayPoint x y t) := by
      intro s
      rcases lt_trichotomy s t with hst | rfl | hst
      · exact Or.inr (Or.inl (isNullPair_rayPoint h hst))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (isNullPair_rayPoint h hst))
    have k0 := key 0
    have k1 := key 1
    rw [rayPoint_zero] at k0
    rw [rayPoint_one] at k1
    exact ⟨k0, k1⟩

theorem lightRay_eq_of_mem {x y u v : MinkowskiSpace} (h : IsNullPair x y)
    (huv : IsNullPair u v) (hu : u ∈ lightRay x y) (hv : v ∈ lightRay x y) :
    lightRay u v = lightRay x y := by
  obtain ⟨s, rfl⟩ := (mem_lightRay_iff h).1 hu
  obtain ⟨t, rfl⟩ := (mem_lightRay_iff h).1 hv
  have hst : t - s ≠ 0 := by
    intro h0
    obtain rfl : t = s := by linarith
    exact huv.2.1 rfl
  have hcomp : ∀ r, rayPoint (rayPoint x y s) (rayPoint x y t) r =
      rayPoint x y (s + r * (t - s)) := fun r => funext fun i => by
    simp only [rayPoint]
    ring
  ext z
  rw [mem_lightRay_iff huv, mem_lightRay_iff h]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨_, hcomp r⟩
  · rintro ⟨r, rfl⟩
    refine ⟨(r - s) / (t - s), ?_⟩
    rw [hcomp, div_mul_cancel₀ _ hst, add_sub_cancel]

theorem LocMorphism.isNullPair_iff {M N : GlobHypSpacetime} (f : LocMorphism M N)
    (x y : M.carrier) : IsNullPair (f.map x) (f.map y) ↔ IsNullPair x y := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(f.preservesCausalOrder x y).1 h1, fun h => h2 (congrArg f.map h), ?_⟩
    intro z w a b c d
    exact (h3 (f.map z) (f.map w) ((f.preservesCausalOrder _ _).2 a)
      ((f.preservesCausalOrder _ _).2 b) ((f.preservesCausalOrder _ _).2 c)
      ((f.preservesCausalOrder _ _).2 d)).imp (f.preservesCausalOrder _ _).1
      (f.preservesCausalOrder _ _).1
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(f.preservesCausalOrder x y).2 h1, fun h => h2 (f.injective h), ?_⟩
    intro z w a b c d
    obtain ⟨z, rfl⟩ := f.causallyConvex _ _ _ a b
    obtain ⟨w, rfl⟩ := f.causallyConvex _ _ _ c d
    exact (h3 z w ((f.preservesCausalOrder _ _).1 a) ((f.preservesCausalOrder _ _).1 b)
      ((f.preservesCausalOrder _ _).1 c) ((f.preservesCausalOrder _ _).1 d)).imp
      (f.preservesCausalOrder _ _).2 (f.preservesCausalOrder _ _).2

theorem LocMorphism.preimage_lightRay {M N : GlobHypSpacetime} (f : LocMorphism M N)
    (x y : M.carrier) : f.map ⁻¹' lightRay (f.map x) (f.map y) = lightRay x y := by
  have key : ∀ u v, NullAdj (f.map u) (f.map v) ↔ NullAdj u v := fun u v =>
    or_congr f.injective.eq_iff (or_congr (f.isNullPair_iff _ _) (f.isNullPair_iff _ _))
  ext z
  exact and_congr (key _ _) (key _ _)

def IsMinkowskiRegion (M : GlobHypSpacetime.{0}) : Prop :=
  Nonempty (LocMorphism M minkowskiGlobHyp)

theorem IsMinkowskiRegion.of_morphism {M N : GlobHypSpacetime.{0}} (hN : IsMinkowskiRegion N)
    (f : LocMorphism M N) : IsMinkowskiRegion M :=
  hN.map fun j => j.comp f

theorem IsMinkowskiRegion.lightRay_eq {N : GlobHypSpacetime.{0}} (hN : IsMinkowskiRegion N)
    {L : Set N.carrier} (hL : IsLightRay L) {u v : N.carrier} (huv : IsNullPair u v)
    (hu : u ∈ L) (hv : v ∈ L) : L = lightRay u v := by
  obtain ⟨j⟩ := hN
  obtain ⟨x, y, hxy, rfl⟩ := hL
  rw [← j.preimage_lightRay x y] at hu hv ⊢
  rw [← j.preimage_lightRay u v, lightRay_eq_of_mem ((j.isNullPair_iff _ _).2 hxy)
    ((j.isNullPair_iff _ _).2 huv) hu hv]

theorem IsMinkowskiRegion.comparable {N : GlobHypSpacetime.{0}} (hN : IsMinkowskiRegion N)
    {L : Set N.carrier} (hL : IsLightRay L) {u v : N.carrier} (hu : u ∈ L) (hv : v ∈ L) :
    causallyPrecedes u v ∨ causallyPrecedes v u := by
  obtain ⟨j⟩ := hN
  obtain ⟨x, y, hxy, rfl⟩ := hL
  have hxy' := (j.isNullPair_iff _ _).2 hxy
  rw [← j.preimage_lightRay x y] at hu hv
  obtain ⟨s, hs⟩ := (mem_lightRay_iff hxy').1 hu
  obtain ⟨t, ht⟩ := (mem_lightRay_iff hxy').1 hv
  rw [← j.preservesCausalOrder u v, ← j.preservesCausalOrder v u, hs, ht]
  exact (le_total s t).imp (rayPoint_precedes hxy'.1) (rayPoint_precedes hxy'.1)

theorem mem_ray_of_comparable {V : Set MinkowskiSpace} (hV : IsOpen V)
    (hconv : ∀ x ∈ V, ∀ y ∈ V, ∀ z, MinkowskiPrecedes x z → MinkowskiPrecedes z y → z ∈ V)
    {x y z : MinkowskiSpace} (hxy : IsNullPair x y) (hx : x ∈ V) (hz : z ∈ V)
    (hcmp : ∀ t, rayPoint x y t ∈ V →
      MinkowskiPrecedes (rayPoint x y t) z ∨ MinkowskiPrecedes z (rayPoint x y t)) :
    ∃ t, z = rayPoint x y t := by
  obtain ⟨hle, hne, -⟩ := isNullPair_iff.1 hxy
  have hd := sub_pos.2 (lt_of_minkowskiPrecedes_of_ne hle hne)
  let T : Set ℝ := {t | rayPoint x y t ∈ V}
  have hT : IsOpen T := hV.preimage (continuous_rayPoint x y)
  have h0T : (0 : ℝ) ∈ T := by
    change rayPoint x y 0 ∈ V
    rwa [rayPoint_zero]
  have hTconv : T.OrdConnected := ⟨fun a ha b hb c hc =>
    hconv _ ha _ hb _ (rayPoint_precedes hle hc.1) (rayPoint_precedes hle hc.2)⟩
  let A : Set ℝ := {t | MinkowskiPrecedes (rayPoint x y t) z}
  let B : Set ℝ := {t | MinkowskiPrecedes z (rayPoint x y t)}
  have hA : IsClosed A := (isClosed_minkowskiPast z).preimage (continuous_rayPoint x y)
  have hB : IsClosed B := (isClosed_minkowskiFuture z).preimage (continuous_rayPoint x y)
  have hTAB : T ⊆ A ∪ B := fun t ht => hcmp t ht
  have hnA : (T ∩ A).Nonempty := by
    by_contra hemp
    have hTB : T ⊆ B := fun t ht => (hTAB ht).resolve_left fun h => hemp ⟨t, ht, h⟩
    have hbdd : BddBelow T := by
      refine ⟨(z 0 - x 0) / (y 0 - x 0), fun t ht => ?_⟩
      rw [div_le_iff₀ hd]
      have h1 := (hTB ht).1
      simp only [rayPoint] at h1
      linarith
    have hs : sInf T ∈ B := (closure_minimal hTB hB) (csInf_mem_closure ⟨0, h0T⟩ hbdd)
    have hsT : sInf T ∈ T := by
      refine hconv z hz x hx _ hs ?_
      have h1 := rayPoint_precedes hle (csInf_le hbdd h0T)
      rwa [rayPoint_zero] at h1
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hT _ hsT
    have h2 : sInf T - ε / 2 ∈ T := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε)]
      exact half_lt_self hε)
    linarith [csInf_le hbdd h2]
  have hnB : (T ∩ B).Nonempty := by
    by_contra hemp
    have hTA : T ⊆ A := fun t ht => (hTAB ht).resolve_right fun h => hemp ⟨t, ht, h⟩
    have hbdd : BddAbove T := by
      refine ⟨(z 0 - x 0) / (y 0 - x 0), fun t ht => ?_⟩
      rw [le_div_iff₀ hd]
      have h1 := (hTA ht).1
      simp only [rayPoint] at h1
      linarith
    have hs : sSup T ∈ A := (closure_minimal hTA hA) (csSup_mem_closure ⟨0, h0T⟩ hbdd)
    have hsT : sSup T ∈ T := by
      refine hconv x hx z hz _ ?_ hs
      have h1 := rayPoint_precedes hle (le_csSup hbdd h0T)
      rwa [rayPoint_zero] at h1
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hT _ hsT
    have h2 : sSup T + ε / 2 ∈ T := hball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
      exact half_lt_self hε)
    linarith [le_csSup hbdd h2]
  obtain ⟨t, -, htA, htB⟩ := isPreconnected_closed_iff.1 hTconv.isPreconnected A B hA hB hTAB
    hnA hnB
  exact ⟨t, minkowskiPrecedes_antisymm htB htA⟩

theorem LocMorphism.exists_nullPair_of_mem {M : GlobHypSpacetime.{0}}
    (j : LocMorphism M minkowskiGlobHyp) {x y : MinkowskiSpace} (hxy : IsNullPair x y)
    {m : M.carrier} (hm : j.map m ∈ lightRay x y) :
    ∃ m', IsNullPair m m' ∧ j.map m' ∈ lightRay x y := by
  obtain ⟨t, ht⟩ := (mem_lightRay_iff hxy).1 hm
  have hopen : IsOpen {s | rayPoint x y s ∈ Set.range j.map} :=
    j.isOpenEmbedding.isOpen_range.preimage (continuous_rayPoint x y)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen t ⟨m, ht⟩
  obtain ⟨m', hm'⟩ : rayPoint x y (t + ε / 2) ∈ Set.range j.map := hball (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    exact half_lt_self hε)
  refine ⟨m', ?_, (mem_lightRay_iff hxy).2 ⟨_, hm'⟩⟩
  rw [← j.isNullPair_iff, ht, hm']
  exact isNullPair_rayPoint hxy (by linarith)

theorem IsCauchyMorphism.isLightRay_preimage {M N : GlobHypSpacetime.{0}} {f : LocMorphism M N}
    (hf : IsCauchyMorphism M N f) (hN : IsMinkowskiRegion N) {L : Set N.carrier}
    (hL : IsLightRay L) : IsLightRay (f.map ⁻¹' L) := by
  obtain ⟨S, hSf, hS⟩ := hf
  have hN' := hN
  obtain ⟨j⟩ := hN
  have hL' := hL
  obtain ⟨x, y, hxy, rfl⟩ := hL
  have hxy' := (j.isNullPair_iff _ _).2 hxy
  have hmax : IsMaxChain causallyPrecedes (lightRay x y) := by
    refine ⟨fun a ha b hb _ => hN'.comparable hL' ha hb, fun C hC hLC => ?_⟩
    refine hLC.antisymm fun z hz => ?_
    rw [← j.preimage_lightRay x y]
    refine (mem_lightRay_iff hxy').2 (mem_ray_of_comparable j.isOpenEmbedding.isOpen_range ?_
      hxy' ⟨x, rfl⟩ ⟨z, rfl⟩ ?_)
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ c hac hcb
      exact j.causallyConvex a b c hac hcb
    · rintro t ⟨w, hw⟩
      have hwL : w ∈ lightRay x y := by
        rw [← j.preimage_lightRay x y]
        exact (mem_lightRay_iff hxy').2 ⟨t, hw⟩
      rw [← hw]
      by_cases hwz : w = z
      · rw [hwz]
        exact Or.inl (minkowskiPrecedes_refl _)
      · exact (hC (hLC hwL) hz hwz).imp (j.preservesCausalOrder _ _).2
          (j.preservesCausalOrder _ _).2
  obtain ⟨s, ⟨hsL, hsS⟩, -⟩ := hS _ hmax
  obtain ⟨m, rfl⟩ := hSf hsS
  rw [← j.preimage_lightRay x y] at hsL
  obtain ⟨m', hmm', hm'⟩ := (j.comp f).exists_nullPair_of_mem hxy' hsL
  have hm'L : f.map m' ∈ lightRay x y := by
    rw [← j.preimage_lightRay x y]
    exact hm'
  refine ⟨m, m', hmm', ?_⟩
  rw [hN'.lightRay_eq hL' ((f.isNullPair_iff _ _).2 hmm') (by
    rw [← j.preimage_lightRay x y]
    exact hsL) hm'L, f.preimage_lightRay]

def RayIndex (M : GlobHypSpacetime.{0}) : Type :=
  {L : Set M.carrier // IsMinkowskiRegion M ∧ IsLightRay L}

open Classical in
noncomputable def rayPush {M N : GlobHypSpacetime.{0}} (f : LocMorphism M N)
    (a : RayIndex M → FreeMonoid Bool) : RayIndex N → FreeMonoid Bool :=
  fun L => if h : IsLightRay (f.map ⁻¹' L.1) then
    a ⟨f.map ⁻¹' L.1, L.2.1.of_morphism f, h⟩ else 1

theorem isLightRay_preimage_of_comp {M N P : GlobHypSpacetime.{0}} (f : LocMorphism N P)
    (g : LocMorphism M N) (hP : IsMinkowskiRegion P) {L : Set P.carrier} (hL : IsLightRay L)
    (h : IsLightRay (g.map ⁻¹' (f.map ⁻¹' L))) : IsLightRay (f.map ⁻¹' L) := by
  obtain ⟨u, v, huv, he⟩ := h
  have hu : u ∈ g.map ⁻¹' (f.map ⁻¹' L) := he ▸ left_mem_lightRay huv
  have hv : v ∈ g.map ⁻¹' (f.map ⁻¹' L) := he ▸ right_mem_lightRay huv
  have huv' := (g.isNullPair_iff _ _).2 huv
  refine ⟨g.map u, g.map v, huv', ?_⟩
  rw [hP.lightRay_eq hL ((f.isNullPair_iff _ _).2 huv') hu hv, f.preimage_lightRay]

theorem rayPush_comp {M N P : GlobHypSpacetime.{0}} (f : LocMorphism N P) (g : LocMorphism M N)
    (a : RayIndex M → FreeMonoid Bool) : rayPush (f.comp g) a = rayPush f (rayPush g a) := by
  funext L
  by_cases h : IsLightRay (g.map ⁻¹' (f.map ⁻¹' L.1))
  · have hf := isLightRay_preimage_of_comp f g L.2.1 L.2.2 h
    refine (dite_eq_left h).trans (Eq.symm ((dite_eq_left hf).trans (dite_eq_left h)))
  · refine (dite_eq_right h).trans (Eq.symm ?_)
    by_cases hf : IsLightRay (f.map ⁻¹' L.1)
    · exact (dite_eq_left hf).trans (dite_eq_right h)
    · exact dite_eq_right hf

theorem rayPush_mul {M N : GlobHypSpacetime.{0}} (f : LocMorphism M N)
    (a b : RayIndex M → FreeMonoid Bool) : rayPush f (a * b) = rayPush f a * rayPush f b := by
  funext L
  rw [Pi.mul_apply]
  unfold rayPush
  split_ifs
  · rfl
  · exact (one_mul 1).symm

theorem rayPush_causality {M₁ M₂ N : GlobHypSpacetime.{0}} (f₁ : LocMorphism M₁ N)
    (f₂ : LocMorphism M₂ N) (hsep : SpacelikeSeparated M₁ M₂ N f₁ f₂)
    (a₁ : RayIndex M₁ → FreeMonoid Bool) (a₂ : RayIndex M₂ → FreeMonoid Bool) :
    rayPush f₁ a₁ * rayPush f₂ a₂ = rayPush f₂ a₂ * rayPush f₁ a₁ := by
  funext L
  rw [Pi.mul_apply, Pi.mul_apply]
  unfold rayPush
  split_ifs with h₁ h₂ h₂
  · obtain ⟨u, v, huv, hu⟩ := h₁
    obtain ⟨u', v', huv', hu'⟩ := h₂
    have k₁ : u ∈ f₁.map ⁻¹' L.1 := hu ▸ left_mem_lightRay huv
    have k₂ : u' ∈ f₂.map ⁻¹' L.1 := hu' ▸ left_mem_lightRay huv'
    have hs := hsep _ ⟨u, rfl⟩ _ ⟨u', rfl⟩
    exact ((L.2.1.comparable L.2.2 k₁ k₂).elim hs.1 hs.2).elim
  · rw [mul_one, one_mul]
  · rw [mul_one, one_mul]
  · rfl

theorem rayPush_surjective {M N : GlobHypSpacetime.{0}} (f : LocMorphism M N)
    (hf : IsCauchyMorphism M N f) : Function.Surjective (rayPush f) := by
  intro b
  let r : RayIndex N → RayIndex M := fun L =>
    ⟨f.map ⁻¹' L.1, L.2.1.of_morphism f, hf.isLightRay_preimage L.2.1 L.2.2⟩
  have hr : Function.Injective r := by
    intro L L' h
    have h' : f.map ⁻¹' L.1 = f.map ⁻¹' L'.1 := congrArg Subtype.val h
    obtain ⟨u, v, huv, he⟩ := hf.isLightRay_preimage L.2.1 L.2.2
    have hu : u ∈ f.map ⁻¹' L.1 := he ▸ left_mem_lightRay huv
    have hv : v ∈ f.map ⁻¹' L.1 := he ▸ right_mem_lightRay huv
    have huv' := (f.isNullPair_iff _ _).2 huv
    have hu' : u ∈ f.map ⁻¹' L'.1 := h' ▸ hu
    have hv' : v ∈ f.map ⁻¹' L'.1 := h' ▸ hv
    exact Subtype.ext ((L.2.1.lightRay_eq L.2.2 huv' hu hv).trans
      (L'.2.1.lightRay_eq L'.2.2 huv' hu' hv').symm)
  refine ⟨Function.extend r b 1, funext fun L => ?_⟩
  exact (dite_eq_left (hf.isLightRay_preimage L.2.1 L.2.2)).trans (hr.extend_apply b 1 L)

noncomputable def lightRayTheory : LocCovQFTTheory where
  algebra := fun M => RayIndex M → FreeMonoid Bool
  algMonoid := fun _ => inferInstance
  push := rayPush
  push_id := fun _ _ => funext fun L => dite_eq_left L.2.2
  push_comp := rayPush_comp
  push_one := fun f => funext fun L => by
    change rayPush f 1 L = 1
    unfold rayPush
    split_ifs <;> rfl
  push_mul := rayPush_mul
  einsteinCausality := fun _ _ _ f₁ f₂ h a₁ a₂ => rayPush_causality f₁ f₂ h a₁ a₂
  timeSlice := fun _ _ f hf => rayPush_surjective f hf

theorem lightRayTheory_noncommutative {M : GlobHypSpacetime.{0}} (hM : IsMinkowskiRegion M)
    (hne : Nonempty M.carrier) : ∃ a b : lightRayTheory.algebra M,
      (lightRayTheory.algMonoid M).mul a b ≠ (lightRayTheory.algMonoid M).mul b a := by
  have hM' := hM
  obtain ⟨j⟩ := hM
  obtain ⟨m⟩ := hne
  have hxy : IsNullPair (j.map m) (fun i => j.map m i + (![1, 1, 0, 0] : MinkowskiSpace) i) := by
    refine isNullPair_iff.2 ⟨⟨by simp, ?_⟩, fun h => by simpa using congrFun h 0, ?_⟩ <;>
    · rw [lorentzInner_apply]
      simp
  obtain ⟨m', hmm', -⟩ := j.exists_nullPair_of_mem hxy (left_mem_lightRay hxy)
  let L : RayIndex M := ⟨lightRay m m', hM', m, m', hmm', rfl⟩
  refine ⟨fun _ => FreeMonoid.of true, fun _ => FreeMonoid.of false, fun h => ?_⟩
  have h1 : FreeMonoid.of true * FreeMonoid.of false =
      FreeMonoid.of false * FreeMonoid.of true := congrFun h L
  exact absurd (congrArg FreeMonoid.toList h1) (by decide)

theorem lightRayTheory_push_injective {M N : GlobHypSpacetime.{0}} (f : LocMorphism M N)
    (hN : IsMinkowskiRegion N) : Function.Injective (lightRayTheory.push f) := by
  intro a b h
  funext L
  obtain ⟨L, hM, u, v, huv, rfl⟩ := L
  have h1 := congrFun h ⟨lightRay (f.map u) (f.map v), hN, _, _, (f.isNullPair_iff _ _).2 huv, rfl⟩
  have hp : f.map ⁻¹' lightRay (f.map u) (f.map v) = lightRay u v := f.preimage_lightRay u v
  have hr : IsLightRay (f.map ⁻¹' lightRay (f.map u) (f.map v)) := hp ▸ ⟨u, v, huv, rfl⟩
  have h2 : a ⟨f.map ⁻¹' lightRay (f.map u) (f.map v), hN.of_morphism f, hr⟩ =
      b ⟨f.map ⁻¹' lightRay (f.map u) (f.map v), hN.of_morphism f, hr⟩ :=
    (dite_eq_left hr).symm.trans (h1.trans (dite_eq_left hr))
  simpa only [hp] using h2

theorem lightRayTheory_trivial_of_not_isMinkowskiRegion {M : GlobHypSpacetime.{0}}
    (h : ¬ IsMinkowskiRegion M) : Subsingleton (lightRayTheory.algebra M) :=
  ⟨fun _ _ => funext fun L => (h L.2.1).elim⟩

theorem exists_locCovQFTTheory_noncommutative_on_minkowski :
    ∃ A : LocCovQFTTheory.{0}, ∃ a b : A.algebra minkowskiGlobHyp,
      (A.algMonoid minkowskiGlobHyp).mul a b ≠ (A.algMonoid minkowskiGlobHyp).mul b a :=
  ⟨lightRayTheory, lightRayTheory_noncommutative ⟨LocMorphism.id _⟩ ⟨(0 : MinkowskiSpace)⟩⟩

theorem lightRayTheory_noncommutative_on_region (O : ConvexRegion) (hO : O.set.Nonempty) :
    ∃ a b : lightRayTheory.algebra (minkowskiRegion O),
      (lightRayTheory.algMonoid (minkowskiRegion O)).mul a b ≠
        (lightRayTheory.algMonoid (minkowskiRegion O)).mul b a :=
  lightRayTheory_noncommutative ⟨minkowskiRegionEmbed O⟩ hO.to_subtype

end LCQFT

end PhysProof

assert_pure_kernel PhysProof.LCQFT.lightRayTheory
assert_pure_kernel PhysProof.LCQFT.exists_locCovQFTTheory_noncommutative_on_minkowski
assert_pure_kernel PhysProof.LCQFT.lightRayTheory_noncommutative_on_region
assert_pure_kernel PhysProof.LCQFT.lightRayTheory_push_injective
