import PhysProof.Physics.QFT.Axioms.LCQFT
import PhysProof.Physics.QFT.Axioms.MinkowskiLightRay
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Minkowski space as a locally covariant spacetime — Open causally convex regions, functorial (not always injective) maps of algebras, commutation at spacelike separation, covariance, and the proof that time zero is a Cauchy set. -/

namespace PhysProof

instance HasCausalOrder.instSubtype {α : Type*} [HasCausalOrder α] (p : α → Prop) :
    HasCausalOrder (Subtype p) where
  causallyPrecedes x y := causallyPrecedes x.val y.val
  refl x := HasCausalOrder.refl x.val
  trans := fun hxy hyz => HasCausalOrder.trans hxy hyz

@[simp] theorem causallyPrecedes_subtype_iff {α : Type*} [HasCausalOrder α]
    {p : α → Prop} (x y : Subtype p) :
    causallyPrecedes x y ↔ causallyPrecedes x.val y.val :=
  Iff.rfl

structure IsCausalSymmetry (g : MinkowskiSpace → MinkowskiSpace) : Prop where
  map_precedes : ∀ x y, MinkowskiPrecedes x y → MinkowskiPrecedes (g x) (g y)
  exists_inverse : ∃ g' : MinkowskiSpace → MinkowskiSpace,
    (∀ x y, MinkowskiPrecedes x y → MinkowskiPrecedes (g' x) (g' y)) ∧
    Function.LeftInverse g' g ∧ Function.RightInverse g' g

theorem IsCausalSymmetry.injective {g : MinkowskiSpace → MinkowskiSpace}
    (hg : IsCausalSymmetry g) : Function.Injective g := by
  obtain ⟨g', -, hli, -⟩ := hg.exists_inverse
  exact hli.injective

theorem IsCausalSymmetry.reflect {g : MinkowskiSpace → MinkowskiSpace}
    (hg : IsCausalSymmetry g) {x y : MinkowskiSpace}
    (h : MinkowskiPrecedes (g x) (g y)) : MinkowskiPrecedes x y := by
  obtain ⟨g', hg', hli, -⟩ := hg.exists_inverse
  have hxy := hg' _ _ h
  rwa [hli x, hli y] at hxy

theorem isCausalSymmetry_id : IsCausalSymmetry (id : MinkowskiSpace → MinkowskiSpace) :=
  ⟨fun _ _ h => h, ⟨id, fun _ _ h => h, fun _ => rfl, fun _ => rfl⟩⟩

theorem IsLorentzMap.isCausalSymmetry {L L' : MinkowskiSpace → MinkowskiSpace}
    (hL : IsLorentzMap L) (hO : IsOrthochronous L)
    (hL' : IsLorentzMap L') (hO' : IsOrthochronous L')
    (hli : Function.LeftInverse L' L) (hri : Function.RightInverse L' L) :
    IsCausalSymmetry L :=
  ⟨fun _ _ h => minkowskiPrecedes_lorentz_invariant hL hO h,
   ⟨L', fun _ _ h => minkowskiPrecedes_lorentz_invariant hL' hO' h, hli, hri⟩⟩

theorem isCausalSymmetry_translation (a : MinkowskiSpace) :
    IsCausalSymmetry (fun x => x + a) := by
  refine ⟨fun _ _ h => minkowskiPrecedes_translation_invariant a h,
    ⟨fun x => x + (-a), fun _ _ h => minkowskiPrecedes_translation_invariant (-a) h,
     ?_, ?_⟩⟩
  · intro x
    simp
  · intro x
    simp

theorem SpacelikeSeparated.image {g : MinkowskiSpace → MinkowskiSpace}
    (hg : IsCausalSymmetry g) {x y : MinkowskiSpace}
    (h : SpacelikeSeparated x y) : SpacelikeSeparated (g x) (g y) :=
  ⟨fun hc => h.1 (hg.reflect hc), fun hc => h.2 (hg.reflect hc)⟩

theorem SpacelikeSeparatedRegions.image {g : MinkowskiSpace → MinkowskiSpace}
    (hg : IsCausalSymmetry g) {O₁ O₂ : Set MinkowskiSpace}
    (h : SpacelikeSeparatedRegions O₁ O₂) :
    SpacelikeSeparatedRegions (g '' O₁) (g '' O₂) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact (h x hx y hy).image hg

theorem spacelikeSeparatedRegions_nonvacuous :
    ∃ O₁ O₂ : Set MinkowskiSpace, O₁.Nonempty ∧ O₂.Nonempty ∧
      SpacelikeSeparatedRegions O₁ O₂ := by
  refine ⟨{0}, {![0, 1, 0, 0]}, ⟨0, rfl⟩, ⟨![0, 1, 0, 0], rfl⟩, ?_⟩
  intro x hx y hy
  rw [Set.mem_singleton_iff] at hx hy
  subst hx
  subst hy
  exact spacelikeSeparated_spatial_displacement

namespace LCQFT

def einsteinCausalityOn (M : GlobHypSpacetime)
    {A : Type*} (alg : Set M.carrier → A) (commutes : A → A → Prop) : Prop :=
  localityIsTypeable alg commutes

theorem isClosed_minkowskiFuture (x : MinkowskiSpace) : IsClosed {z | MinkowskiPrecedes x z} := by
  have h1 : IsClosed {z : MinkowskiSpace | x 0 ≤ z 0} := isClosed_le (by fun_prop) (by fun_prop)
  have h2 : IsClosed {z : MinkowskiSpace | lorentzInner (z - x) (z - x) ≤ 0} := by
    simp only [lorentzInner_apply, Pi.sub_apply]
    exact isClosed_le (by fun_prop) (by fun_prop)
  exact h1.inter h2

theorem isClosed_minkowskiPast (y : MinkowskiSpace) : IsClosed {z | MinkowskiPrecedes z y} := by
  have h1 : IsClosed {z : MinkowskiSpace | z 0 ≤ y 0} := isClosed_le (by fun_prop) (by fun_prop)
  have h2 : IsClosed {z : MinkowskiSpace | lorentzInner (y - z) (y - z) ≤ 0} := by
    simp only [lorentzInner_apply, Pi.sub_apply]
    exact isClosed_le (by fun_prop) (by fun_prop)
  exact h1.inter h2

theorem isCompact_minkowskiDiamond (x y : MinkowskiSpace) :
    IsCompact {z | MinkowskiPrecedes x z ∧ MinkowskiPrecedes z y} := by
  refine IsCompact.of_isClosed_subset
    (isCompact_Icc (a := fun i => x i - (y 0 - x 0)) (b := fun i => x i + (y 0 - x 0)))
    ((isClosed_minkowskiFuture x).inter (isClosed_minkowskiPast y)) ?_
  rintro z ⟨hxz, hzy⟩
  have hi := fun i => abs_le.1 (abs_sub_le_of_minkowskiPrecedes hxz i)
  have h0 := hzy.1
  exact ⟨fun i => by linarith [(hi i).1], fun i => by linarith [(hi i).2]⟩

@[reducible] def minkowskiGlobHyp : GlobHypSpacetime where
  carrier := MinkowskiSpace
  dim := 4
  isGloballyHyperbolic :=
    { antisymm := fun _ _ => minkowskiPrecedes_antisymm
      isCompact_diamond := isCompact_minkowskiDiamond }

theorem exists_timeZero_between {x y : MinkowskiSpace} (hxy : MinkowskiPrecedes x y)
    (hx : x 0 ≤ 0) (hy : 0 ≤ y 0) :
    ∃ z : MinkowskiSpace, z 0 = 0 ∧ MinkowskiPrecedes x z ∧ MinkowskiPrecedes z y := by
  rcases eq_or_lt_of_le hxy.1 with h | h
  · exact ⟨x, by linarith, minkowskiPrecedes_refl x, hxy⟩
  · have hd : 0 < y 0 - x 0 := by linarith
    set s := -x 0 / (y 0 - x 0) with hs
    have hsd : s * (y 0 - x 0) = -x 0 := div_mul_cancel₀ _ hd.ne'
    have hI := hxy.2
    rw [lorentzInner_apply] at hI
    simp only [Pi.sub_apply] at hI
    refine ⟨fun i => x i + s * (y i - x i), by linarith, ⟨by linarith, ?_⟩, ⟨by linarith, ?_⟩⟩
    · rw [lorentzInner_apply]
      simp only [Pi.sub_apply]
      nlinarith [mul_nonneg (sq_nonneg s) (neg_nonneg.2 hI)]
    · rw [lorentzInner_apply]
      simp only [Pi.sub_apply]
      nlinarith [mul_nonneg (sq_nonneg (1 - s)) (neg_nonneg.2 hI)]

theorem precedes_vertical (x : MinkowskiSpace) (s : ℝ) (hs : x 0 ≤ s) :
    MinkowskiPrecedes x (Function.update x 0 s) := by
  refine ⟨by simpa using hs, ?_⟩
  rw [lorentzInner_apply]
  simp
  nlinarith [mul_self_nonneg (s - x 0)]

theorem vertical_precedes (x : MinkowskiSpace) (s : ℝ) (hs : s ≤ x 0) :
    MinkowskiPrecedes (Function.update x 0 s) x := by
  refine ⟨by simpa using hs, ?_⟩
  rw [lorentzInner_apply]
  simp
  nlinarith [mul_self_nonneg (x 0 - s)]

theorem isClosed_timeZero : IsClosed {z : MinkowskiSpace | z 0 = 0} :=
  isClosed_eq (by fun_prop) (by fun_prop)

theorem isCompact_future_timeZero (c : MinkowskiSpace) :
    IsCompact {z : MinkowskiSpace | z 0 = 0 ∧ MinkowskiPrecedes c z} := by
  refine IsCompact.of_isClosed_subset
    (isCompact_Icc (a := fun i => c i - (0 - c 0)) (b := fun i => c i + (0 - c 0)))
    (isClosed_timeZero.inter (isClosed_minkowskiFuture c)) ?_
  rintro z ⟨h0, hz⟩
  have hi := fun i => abs_le.1 (abs_sub_le_of_minkowskiPrecedes hz i)
  rw [h0] at hi
  exact ⟨fun i => by linarith [(hi i).1], fun i => by linarith [(hi i).2]⟩

theorem isCompact_past_timeZero (d : MinkowskiSpace) :
    IsCompact {z : MinkowskiSpace | z 0 = 0 ∧ MinkowskiPrecedes z d} := by
  refine IsCompact.of_isClosed_subset
    (isCompact_Icc (a := fun i => d i - (d 0 - 0)) (b := fun i => d i + (d 0 - 0)))
    (isClosed_timeZero.inter (isClosed_minkowskiPast d)) ?_
  rintro z ⟨h0, hz⟩
  have hi := fun i => abs_le.1 (abs_sub_le_of_minkowskiPrecedes hz i)
  rw [h0] at hi
  exact ⟨fun i => by linarith [(hi i).2], fun i => by linarith [(hi i).1]⟩

theorem exists_timeZero_comparable {C : Set MinkowskiSpace}
    (hC : IsChain MinkowskiPrecedes C) (hne : C.Nonempty) :
    ∃ z : MinkowskiSpace, z 0 = 0 ∧
      ∀ c ∈ C, MinkowskiPrecedes c z ∨ MinkowskiPrecedes z c := by
  have htot : ∀ a ∈ C, ∀ b ∈ C, MinkowskiPrecedes a b ∨ MinkowskiPrecedes b a := by
    intro a ha b hb
    by_cases hab : a = b
    · exact Or.inl (hab ▸ minkowskiPrecedes_refl a)
    · exact hC ha hb hab
  have hmax : ∀ a ∈ C, ∀ b ∈ C, a 0 ≤ 0 → b 0 ≤ 0 → ∃ c ∈ C, c 0 ≤ 0 ∧
      MinkowskiPrecedes a c ∧ MinkowskiPrecedes b c := by
    intro a ha b hb ha0 hb0
    rcases htot a ha b hb with h | h
    · exact ⟨b, hb, hb0, h, minkowskiPrecedes_refl b⟩
    · exact ⟨a, ha, ha0, minkowskiPrecedes_refl a, h⟩
  have hmin : ∀ a ∈ C, ∀ b ∈ C, 0 ≤ a 0 → 0 ≤ b 0 → ∃ c ∈ C, 0 ≤ c 0 ∧
      MinkowskiPrecedes c a ∧ MinkowskiPrecedes c b := by
    intro a ha b hb ha0 hb0
    rcases htot a ha b hb with h | h
    · exact ⟨a, ha, ha0, minkowskiPrecedes_refl a, h⟩
    · exact ⟨b, hb, hb0, h, minkowskiPrecedes_refl b⟩
  let Neg := {c : MinkowskiSpace // c ∈ C ∧ c 0 ≤ 0}
  let Pos := {d : MinkowskiSpace // d ∈ C ∧ 0 ≤ d 0}
  by_cases hneg : Nonempty Neg <;> by_cases hpos : Nonempty Pos
  · obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun q : Neg × Pos => {z : MinkowskiSpace | (z 0 = 0 ∧ MinkowskiPrecedes q.1.1 z) ∧
        MinkowskiPrecedes z q.2.1})
      (by
        rintro ⟨⟨a, ha, ha0⟩, ⟨b, hb, hb0⟩⟩ ⟨⟨a', ha', ha0'⟩, ⟨b', hb', hb0'⟩⟩
        obtain ⟨c, hc, hc0, h1, h2⟩ := hmax a ha a' ha' ha0 ha0'
        obtain ⟨d, hd, hd0, h3, h4⟩ := hmin b hb b' hb' hb0 hb0'
        exact ⟨⟨⟨c, hc, hc0⟩, ⟨d, hd, hd0⟩⟩,
          fun z hz => ⟨⟨hz.1.1, minkowskiPrecedes_trans h1 hz.1.2⟩,
            minkowskiPrecedes_trans hz.2 h3⟩,
          fun z hz => ⟨⟨hz.1.1, minkowskiPrecedes_trans h2 hz.1.2⟩,
            minkowskiPrecedes_trans hz.2 h4⟩⟩)
      (by
        rintro ⟨⟨a, ha, ha0⟩, ⟨b, hb, hb0⟩⟩
        have hab : MinkowskiPrecedes a b := by
          rcases htot a ha b hb with h | h
          · exact h
          · have h0 : b 0 = a 0 := le_antisymm h.1 (ha0.trans hb0)
            have hI := h.2
            refine ⟨h0.ge, ?_⟩
            rw [lorentzInner_apply] at hI ⊢
            simp only [Pi.sub_apply] at hI ⊢
            linarith
        obtain ⟨z, h0, h1, h2⟩ := exists_timeZero_between hab ha0 hb0
        exact ⟨z, ⟨h0, h1⟩, h2⟩)
      (fun q => (isCompact_future_timeZero q.1.1).inter_right (isClosed_minkowskiPast q.2.1))
      (fun q => (isClosed_timeZero.inter (isClosed_minkowskiFuture q.1.1)).inter
        (isClosed_minkowskiPast q.2.1))
    rw [Set.mem_iInter] at hz
    refine ⟨z, (hz ⟨hneg.some, hpos.some⟩).1.1, fun c hc => ?_⟩
    rcases le_total (c 0) 0 with h | h
    · exact Or.inl (hz ⟨⟨c, hc, h⟩, hpos.some⟩).1.2
    · exact Or.inr (hz ⟨hneg.some, ⟨c, hc, h⟩⟩).2
  · obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun q : Neg => {z : MinkowskiSpace | z 0 = 0 ∧ MinkowskiPrecedes q.1 z})
      (by
        rintro ⟨a, ha, ha0⟩ ⟨a', ha', ha0'⟩
        obtain ⟨c, hc, hc0, h1, h2⟩ := hmax a ha a' ha' ha0 ha0'
        exact ⟨⟨c, hc, hc0⟩, fun z hz => ⟨hz.1, minkowskiPrecedes_trans h1 hz.2⟩,
          fun z hz => ⟨hz.1, minkowskiPrecedes_trans h2 hz.2⟩⟩)
      (fun q => ⟨Function.update q.1 0 0, by simp, precedes_vertical q.1 0 q.2.2⟩)
      (fun q => isCompact_future_timeZero q.1)
      (fun q => isClosed_timeZero.inter (isClosed_minkowskiFuture q.1))
    rw [Set.mem_iInter] at hz
    refine ⟨z, (hz hneg.some).1, fun c hc => ?_⟩
    rcases le_total (c 0) 0 with h | h
    · exact Or.inl (hz ⟨c, hc, h⟩).2
    · exact (hpos ⟨⟨c, hc, h⟩⟩).elim
  · obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun q : Pos => {z : MinkowskiSpace | z 0 = 0 ∧ MinkowskiPrecedes z q.1})
      (by
        rintro ⟨a, ha, ha0⟩ ⟨a', ha', ha0'⟩
        obtain ⟨c, hc, hc0, h1, h2⟩ := hmin a ha a' ha' ha0 ha0'
        exact ⟨⟨c, hc, hc0⟩, fun z hz => ⟨hz.1, minkowskiPrecedes_trans hz.2 h1⟩,
          fun z hz => ⟨hz.1, minkowskiPrecedes_trans hz.2 h2⟩⟩)
      (fun q => ⟨Function.update q.1 0 0, by simp, vertical_precedes q.1 0 q.2.2⟩)
      (fun q => isCompact_past_timeZero q.1)
      (fun q => isClosed_timeZero.inter (isClosed_minkowskiPast q.1))
    rw [Set.mem_iInter] at hz
    refine ⟨z, (hz hpos.some).1, fun c hc => ?_⟩
    rcases le_total (c 0) 0 with h | h
    · exact (hneg ⟨⟨c, hc, h⟩⟩).elim
    · exact Or.inr (hz ⟨c, hc, h⟩).2
  · obtain ⟨c, hc⟩ := hne
    rcases le_total (c 0) 0 with h | h
    · exact (hneg ⟨⟨c, hc, h⟩⟩).elim
    · exact (hpos ⟨⟨c, hc, h⟩⟩).elim

theorem isCauchySet_timeZero : IsCauchySet {x : MinkowskiSpace | x 0 = 0} := by
  intro C hC
  have hchain : IsChain MinkowskiPrecedes C := hC.1
  have hne : C.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h1 := hC.2 (Set.subsingleton_singleton (a := (0 : MinkowskiSpace))).isChain
      (h ▸ Set.empty_subset _)
    rw [h] at h1
    exact (Set.singleton_nonempty (0 : MinkowskiSpace)).ne_empty h1.symm
  obtain ⟨z, hz0, hz⟩ := exists_timeZero_comparable hchain hne
  have hzC : z ∈ C := by
    have h1 := hC.2 (hchain.insert fun c hc _ => (hz c hc).symm) (Set.subset_insert z C)
    rw [h1]
    exact Set.mem_insert z C
  refine ⟨z, ⟨hzC, hz0⟩, ?_⟩
  rintro w ⟨hwC, hw0⟩
  have hw0' : w 0 = 0 := hw0
  have key : ∀ {a b : MinkowskiSpace}, a 0 = 0 → b 0 = 0 → MinkowskiPrecedes a b → a = b := by
    intro a b ha hb h
    refine minkowskiPrecedes_antisymm h ⟨by linarith, ?_⟩
    have hI := h.2
    rw [lorentzInner_apply] at hI ⊢
    simp only [Pi.sub_apply] at hI ⊢
    linarith
  rcases hz w hwC with h | h
  · exact key hw0' hz0 h
  · exact (key hz0 hw0' h).symm

theorem minkowskiGlobHyp_causal_order_is_minkowskiPrecedes :
    (causallyPrecedes (α := minkowskiGlobHyp.carrier)) = MinkowskiPrecedes :=
  rfl

theorem minkowskiGlobHyp_causallyPrecedes_iff (x y : minkowskiGlobHyp.carrier) :
    causallyPrecedes x y ↔ MinkowskiPrecedes x y :=
  Iff.rfl

theorem _root_.PhysProof.IsCausalSymmetry.isHomeomorph {g : MinkowskiSpace → MinkowskiSpace}
    (hg : IsCausalSymmetry g) : IsHomeomorph g := by
  obtain ⟨g', hg', hli, hri⟩ := id hg.exists_inverse
  exact (Homeomorph.mk ⟨g, g', hli, hri⟩ (continuous_of_order_iso hg.map_precedes hg' hli hri)
    (continuous_of_order_iso hg' hg.map_precedes hri hli)).isHomeomorph

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure ConvexRegion where
  set : Set MinkowskiSpace
  isOpen : IsOpen set
  convex : ∀ x ∈ set, ∀ y ∈ set, ∀ z, MinkowskiPrecedes x z → MinkowskiPrecedes z y → z ∈ set

def ConvexRegion.univ : ConvexRegion where
  set := Set.univ
  isOpen := isOpen_univ
  convex := fun _ _ _ _ _ _ _ => Set.mem_univ _

theorem isOpen_causalFuture {U : Set MinkowskiSpace} (hU : IsOpen U) :
    IsOpen {z | ∃ p ∈ U, MinkowskiPrecedes p z} := by
  have h : {z | ∃ p ∈ U, MinkowskiPrecedes p z} =
      ⋃ v ∈ {v | MinkowskiPrecedes 0 v}, (fun z : MinkowskiSpace => z - v) ⁻¹' U := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_preimage, exists_prop]
    constructor
    · rintro ⟨p, hp, hpz⟩
      refine ⟨z - p, ?_, by rwa [sub_sub_cancel]⟩
      simpa [sub_eq_add_neg] using minkowskiPrecedes_translation_invariant (-p) hpz
    · rintro ⟨v, hv, hz⟩
      exact ⟨z - v, hz, by simpa using minkowskiPrecedes_translation_invariant (z - v) hv⟩
  rw [h]
  exact isOpen_biUnion fun v _ => hU.preimage (by fun_prop)

theorem isOpen_causalPast {U : Set MinkowskiSpace} (hU : IsOpen U) :
    IsOpen {z | ∃ q ∈ U, MinkowskiPrecedes z q} := by
  have h : {z | ∃ q ∈ U, MinkowskiPrecedes z q} =
      ⋃ v ∈ {v | MinkowskiPrecedes 0 v}, (fun z : MinkowskiSpace => z + v) ⁻¹' U := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_preimage, exists_prop]
    constructor
    · rintro ⟨q, hq, hzq⟩
      refine ⟨q - z, ?_, by rwa [add_sub_cancel]⟩
      simpa [sub_eq_add_neg] using minkowskiPrecedes_translation_invariant (-z) hzq
    · rintro ⟨v, hv, hz⟩
      refine ⟨z + v, hz, ?_⟩
      simpa [add_comm] using minkowskiPrecedes_translation_invariant z hv
  rw [h]
  exact isOpen_biUnion fun v _ => hU.preimage (by fun_prop)

def ConvexRegion.hull (U : Set MinkowskiSpace) (hU : IsOpen U) : ConvexRegion where
  set := {z | ∃ p ∈ U, MinkowskiPrecedes p z} ∩ {z | ∃ q ∈ U, MinkowskiPrecedes z q}
  isOpen := (isOpen_causalFuture hU).inter (isOpen_causalPast hU)
  convex := by
    rintro x ⟨⟨p, hp, hpx⟩, -⟩ y ⟨-, q, hq, hyq⟩ z hxz hzy
    exact ⟨⟨p, hp, minkowskiPrecedes_trans hpx hxz⟩, ⟨q, hq, minkowskiPrecedes_trans hzy hyq⟩⟩

theorem ConvexRegion.subset_hull (U : Set MinkowskiSpace) (hU : IsOpen U) :
    U ⊆ (ConvexRegion.hull U hU).set :=
  fun p hp => ⟨⟨p, hp, minkowskiPrecedes_refl p⟩, ⟨p, hp, minkowskiPrecedes_refl p⟩⟩

theorem ConvexRegion.hull_subset {U V : Set MinkowskiSpace} (hU : IsOpen U) (hUV : U ⊆ V)
    (hV : ∀ x ∈ V, ∀ y ∈ V, ∀ z, MinkowskiPrecedes x z → MinkowskiPrecedes z y → z ∈ V) :
    (ConvexRegion.hull U hU).set ⊆ V := by
  rintro z ⟨⟨p, hp, hpz⟩, q, hq, hzq⟩
  exact hV p (hUV hp) q (hUV hq) z hpz hzq

def ConvexRegion.image {g : MinkowskiSpace → MinkowskiSpace} (hg : IsCausalSymmetry g)
    (O : ConvexRegion) : ConvexRegion where
  set := g '' O.set
  isOpen := hg.isHomeomorph.isOpenMap _ O.isOpen
  convex := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ z hxz hzy
    obtain ⟨g', -, -, hri⟩ := id hg.exists_inverse
    rw [← hri z] at hxz hzy ⊢
    exact ⟨g' z, O.convex x hx y hy _ (hg.reflect hxz) (hg.reflect hzy), rfl⟩

theorem ConvexRegion.isGloballyHyperbolicOrder (O : ConvexRegion) :
    IsGloballyHyperbolicOrder ↥O.set where
  antisymm := fun _ _ hxy hyx => Subtype.ext (minkowskiPrecedes_antisymm hxy hyx)
  isCompact_diamond := fun x y => by
    rw [Subtype.isCompact_iff]
    convert isCompact_minkowskiDiamond x.val y.val using 1
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · rintro ⟨hxz, hzy⟩
      exact ⟨⟨z, O.convex _ x.2 _ y.2 z hxz hzy⟩, ⟨hxz, hzy⟩, rfl⟩

@[reducible] def minkowskiRegion (O : ConvexRegion) : GlobHypSpacetime where
  carrier := ↥O.set
  dim := 4
  isGloballyHyperbolic := O.isGloballyHyperbolicOrder

def minkowskiRegionEmbed (O : ConvexRegion) :
    LocMorphism (minkowskiRegion O) minkowskiGlobHyp where
  map := Subtype.val
  isOpenEmbedding := O.isOpen.isOpenEmbedding_subtypeVal
  causallyConvex := fun x y z hxz hzy => ⟨⟨z, O.convex _ x.2 _ y.2 z hxz hzy⟩, rfl⟩
  preservesCausalOrder := fun _ _ => Iff.rfl

def minkowskiRegionIncl {O₁ O₂ : ConvexRegion} (h : O₁.set ⊆ O₂.set) :
    LocMorphism (minkowskiRegion O₁) (minkowskiRegion O₂) where
  map := Set.inclusion h
  isOpenEmbedding := .of_comp _ O₂.isOpen.isOpenEmbedding_subtypeVal
    O₁.isOpen.isOpenEmbedding_subtypeVal
  causallyConvex := fun x y z hxz hzy =>
    ⟨⟨z.val, O₁.convex _ x.2 _ y.2 z.val hxz hzy⟩, rfl⟩
  preservesCausalOrder := fun _ _ => Iff.rfl

theorem minkowskiRegionIncl_refl (O : ConvexRegion) :
    minkowskiRegionIncl (Set.Subset.refl O.set) = LocMorphism.id (minkowskiRegion O) :=
  rfl

theorem minkowskiRegionIncl_trans {O₁ O₂ O₃ : ConvexRegion}
    (h₁ : O₁.set ⊆ O₂.set) (h₂ : O₂.set ⊆ O₃.set) :
    minkowskiRegionIncl (h₁.trans h₂)
      = LocMorphism.comp (minkowskiRegionIncl h₂) (minkowskiRegionIncl h₁) :=
  rfl

theorem minkowskiRegionEmbed_incl {O₁ O₂ : ConvexRegion} (h : O₁.set ⊆ O₂.set) :
    LocMorphism.comp (minkowskiRegionEmbed O₂) (minkowskiRegionIncl h)
      = minkowskiRegionEmbed O₁ :=
  rfl

def canonicalNet (A : LocCovQFTTheory) (O : ConvexRegion) : Type _ :=
  A.algebra (minkowskiRegion O)

def canonicalIncl (A : LocCovQFTTheory) {O₁ O₂ : ConvexRegion} (h : O₁.set ⊆ O₂.set) :
    canonicalNet A O₁ → canonicalNet A O₂ :=
  A.push (minkowskiRegionIncl h)

def canonicalEmbed (A : LocCovQFTTheory) (O : ConvexRegion) :
    canonicalNet A O → A.algebra minkowskiGlobHyp :=
  A.push (minkowskiRegionEmbed O)

theorem canonicalIncl_refl (A : LocCovQFTTheory) (O : ConvexRegion)
    (x : canonicalNet A O) : canonicalIncl A (Set.Subset.refl O.set) x = x := by
  show A.push (minkowskiRegionIncl (Set.Subset.refl O.set)) x = x
  rw [minkowskiRegionIncl_refl]
  exact A.push_id _ x

theorem canonicalIncl_trans (A : LocCovQFTTheory) {O₁ O₂ O₃ : ConvexRegion}
    (h₁ : O₁.set ⊆ O₂.set) (h₂ : O₂.set ⊆ O₃.set) (x : canonicalNet A O₁) :
    canonicalIncl A (h₁.trans h₂) x = canonicalIncl A h₂ (canonicalIncl A h₁ x) := by
  show A.push (minkowskiRegionIncl (h₁.trans h₂)) x
      = A.push (minkowskiRegionIncl h₂) (A.push (minkowskiRegionIncl h₁) x)
  rw [minkowskiRegionIncl_trans h₁ h₂]
  exact A.push_comp _ _ x

theorem canonicalEmbed_incl (A : LocCovQFTTheory) {O₁ O₂ : ConvexRegion}
    (h : O₁.set ⊆ O₂.set) (x : canonicalNet A O₁) :
    canonicalEmbed A O₂ (canonicalIncl A h x) = canonicalEmbed A O₁ x := by
  show A.push (minkowskiRegionEmbed O₂) (A.push (minkowskiRegionIncl h) x)
      = A.push (minkowskiRegionEmbed O₁) x
  rw [← minkowskiRegionEmbed_incl h]
  exact (A.push_comp _ _ x).symm

theorem spacelikeSeparatedRegions_locMorphism_separated {O₁ O₂ : ConvexRegion}
    (h : SpacelikeSeparatedRegions O₁.set O₂.set) :
    SpacelikeSeparated (minkowskiRegion O₁) (minkowskiRegion O₂) minkowskiGlobHyp
      (minkowskiRegionEmbed O₁) (minkowskiRegionEmbed O₂) := by
  change SpacelikeSeparatedRegions (Set.range (minkowskiRegionEmbed O₁).map)
      (Set.range (minkowskiRegionEmbed O₂).map)
  have h₁ : Set.range (minkowskiRegionEmbed O₁).map = O₁.set := Subtype.range_val
  have h₂ : Set.range (minkowskiRegionEmbed O₂).map = O₂.set := Subtype.range_val
  rw [h₁, h₂]
  exact h

theorem canonical_locality (A : LocCovQFTTheory) {O₁ O₂ : ConvexRegion}
    (h : SpacelikeSeparatedRegions O₁.set O₂.set) (x : canonicalNet A O₁)
    (y : canonicalNet A O₂) :
    (A.algMonoid minkowskiGlobHyp).mul (canonicalEmbed A O₁ x) (canonicalEmbed A O₂ y) =
      (A.algMonoid minkowskiGlobHyp).mul (canonicalEmbed A O₂ y) (canonicalEmbed A O₁ x) :=
  A.einsteinCausality _ _ _ _ _ (spacelikeSeparatedRegions_locMorphism_separated h) x y

def causalSymmetryMorphism {g : MinkowskiSpace → MinkowskiSpace}
    (hg : IsCausalSymmetry g) : LocMorphism minkowskiGlobHyp minkowskiGlobHyp where
  map := g
  isOpenEmbedding := hg.isHomeomorph.isOpenEmbedding
  causallyConvex := fun _ _ z _ _ => by
    obtain ⟨g', -, -, hri⟩ := id hg.exists_inverse
    exact ⟨g' z, hri z⟩
  preservesCausalOrder := fun x y => ⟨hg.reflect, hg.map_precedes x y⟩

def causalSymmetryOnRegion {g : MinkowskiSpace → MinkowskiSpace}
    (hg : IsCausalSymmetry g) (O : ConvexRegion) :
    LocMorphism (minkowskiRegion O) (minkowskiRegion (O.image hg)) where
  map := fun x => ⟨g x.val, ⟨x.val, x.property, rfl⟩⟩
  isOpenEmbedding := .of_comp _ (O.image hg).isOpen.isOpenEmbedding_subtypeVal
    (hg.isHomeomorph.isOpenEmbedding.comp O.isOpen.isOpenEmbedding_subtypeVal)
  causallyConvex := fun _ _ z _ _ => by
    obtain ⟨_, x, hx, rfl⟩ := z
    exact ⟨⟨x, hx⟩, rfl⟩
  preservesCausalOrder := fun x y => ⟨hg.reflect, hg.map_precedes x.val y.val⟩

theorem causalSymmetry_embed_comm {g : MinkowskiSpace → MinkowskiSpace}
    (hg : IsCausalSymmetry g) (O : ConvexRegion) :
    LocMorphism.comp (minkowskiRegionEmbed (O.image hg)) (causalSymmetryOnRegion hg O)
      = LocMorphism.comp (causalSymmetryMorphism hg) (minkowskiRegionEmbed O) :=
  rfl

theorem canonical_covariance (A : LocCovQFTTheory) {g : MinkowskiSpace → MinkowskiSpace}
    (hg : IsCausalSymmetry g) (O : ConvexRegion) (x : canonicalNet A O) :
    canonicalEmbed A (O.image hg) (A.push (causalSymmetryOnRegion hg O) x)
      = A.push (causalSymmetryMorphism hg) (canonicalEmbed A O x) := by
  change A.push (minkowskiRegionEmbed (O.image hg)) (A.push (causalSymmetryOnRegion hg O) x)
      = A.push (causalSymmetryMorphism hg) (A.push (minkowskiRegionEmbed O) x)
  exact (A.push_comp (minkowskiRegionEmbed (O.image hg))
    (causalSymmetryOnRegion hg O) x).symm.trans
      (A.push_comp (causalSymmetryMorphism hg) (minkowskiRegionEmbed O) x)

theorem haagKastler_is_lcqft_on_minkowski_causal (A : LocCovQFTTheory) :
    (∀ (O : ConvexRegion) (x : canonicalNet A O),
        canonicalIncl A (Set.Subset.refl O.set) x = x)
    ∧ (∀ (O₁ O₂ O₃ : ConvexRegion) (h₁ : O₁.set ⊆ O₂.set) (h₂ : O₂.set ⊆ O₃.set)
        (x : canonicalNet A O₁),
        canonicalIncl A (h₁.trans h₂) x = canonicalIncl A h₂ (canonicalIncl A h₁ x))
    ∧ (∀ (O₁ O₂ : ConvexRegion) (h : O₁.set ⊆ O₂.set) (x : canonicalNet A O₁),
        canonicalEmbed A O₂ (canonicalIncl A h x) = canonicalEmbed A O₁ x)
    ∧ (∀ (O₁ O₂ : ConvexRegion), SpacelikeSeparatedRegions O₁.set O₂.set →
        ∀ (x : canonicalNet A O₁) (y : canonicalNet A O₂),
          (A.algMonoid minkowskiGlobHyp).mul (canonicalEmbed A O₁ x) (canonicalEmbed A O₂ y) =
            (A.algMonoid minkowskiGlobHyp).mul (canonicalEmbed A O₂ y) (canonicalEmbed A O₁ x))
    ∧ (∀ (g : MinkowskiSpace → MinkowskiSpace) (hg : IsCausalSymmetry g)
        (O : ConvexRegion) (x : canonicalNet A O),
        canonicalEmbed A (O.image hg) (A.push (causalSymmetryOnRegion hg O) x)
          = A.push (causalSymmetryMorphism hg) (canonicalEmbed A O x)) :=
  ⟨canonicalIncl_refl A,
   fun _ _ _ h₁ h₂ x => canonicalIncl_trans A h₁ h₂ x,
   fun _ _ h x => canonicalEmbed_incl A h x,
   fun _ _ h x y => canonical_locality A h x y,
   fun _ hg O x => canonical_covariance A hg O x⟩

example (A : LocCovQFTTheory) (O : ConvexRegion) (x : canonicalNet A O) :
    canonicalEmbed A (O.image isCausalSymmetry_id) (A.push (causalSymmetryOnRegion isCausalSymmetry_id O) x)
      = A.push (causalSymmetryMorphism isCausalSymmetry_id) (canonicalEmbed A O x) :=
  canonical_covariance A isCausalSymmetry_id O x

end LCQFT

assert_pure_kernel IsCausalSymmetry.injective
assert_pure_kernel IsCausalSymmetry.reflect
assert_pure_kernel isCausalSymmetry_id
assert_pure_kernel IsLorentzMap.isCausalSymmetry
assert_pure_kernel isCausalSymmetry_translation
assert_pure_kernel SpacelikeSeparated.image
assert_pure_kernel SpacelikeSeparatedRegions.image
assert_pure_kernel spacelikeSeparatedRegions_nonvacuous
assert_no_sorry PhysProof.LCQFT.isCompact_minkowskiDiamond
assert_no_sorry PhysProof.LCQFT.ConvexRegion.isGloballyHyperbolicOrder
assert_no_sorry PhysProof.LCQFT.einsteinCausalityOn
assert_no_sorry PhysProof.LCQFT.canonical_locality
assert_no_sorry PhysProof.LCQFT.isCauchySet_timeZero
assert_no_sorry PhysProof.LCQFT.minkowskiGlobHyp_causal_order_is_minkowskiPrecedes
assert_no_sorry PhysProof.LCQFT.canonicalIncl_refl
assert_no_sorry PhysProof.LCQFT.canonicalIncl_trans
assert_no_sorry PhysProof.LCQFT.canonicalEmbed_incl
assert_no_sorry PhysProof.LCQFT.spacelikeSeparatedRegions_locMorphism_separated
assert_no_sorry PhysProof.LCQFT.canonical_covariance
assert_no_sorry PhysProof.LCQFT.haagKastler_is_lcqft_on_minkowski_causal

end PhysProof
