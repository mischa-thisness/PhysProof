import PhysProof.Physics.QFT.Axioms.CausalComplementBridge
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Locality for Monoid-Valued Functors on Spacetimes — The structure LocCovMonoidQFT asks that algebras of causally unrelated regions commute. It has no time-slice axiom, and its trace model violates that axiom. -/

namespace PhysProof.LCQFT

abbrev CausalGlobHyp := GlobHypSpacetime.{0}

def CausalGlobHyp.Prec (M : CausalGlobHyp) (x y : M.carrier) : Prop :=
  causallyPrecedes x y

def CausalGlobHyp.Sep (M : CausalGlobHyp) (x y : M.carrier) : Prop :=
  PhysProof.SpacelikeSeparated x y

def CausalGlobHyp.SepRegions (M : CausalGlobHyp) (O₁ O₂ : Set M.carrier) : Prop :=
  PhysProof.SpacelikeSeparatedRegions O₁ O₂

abbrev CausalEmbedding (M N : CausalGlobHyp) := LocMorphism M N

theorem CausalEmbedding.map_prec {M N : CausalGlobHyp} (f : CausalEmbedding M N)
    (x y : M.carrier) (h : M.Prec x y) : N.Prec (f.map x) (f.map y) :=
  (f.preservesCausalOrder x y).2 h

theorem CausalEmbedding.reflect_prec {M N : CausalGlobHyp} (f : CausalEmbedding M N)
    (x y : M.carrier) (h : N.Prec (f.map x) (f.map y)) : M.Prec x y :=
  (f.preservesCausalOrder x y).1 h

abbrev CausalEmbedding.id (M : CausalGlobHyp) : CausalEmbedding M M := LocMorphism.id M

abbrev CausalEmbedding.comp {M N P : CausalGlobHyp}
    (f : CausalEmbedding N P) (g : CausalEmbedding M N) : CausalEmbedding M P :=
  LocMorphism.comp f g

theorem CausalEmbedding.sep_map {M N : CausalGlobHyp} (f : CausalEmbedding M N)
    {x y : M.carrier} (h : M.Sep x y) : N.Sep (f.map x) (f.map y) :=
  ⟨fun hc => h.1 (CausalEmbedding.reflect_prec f _ _ hc),
    fun hc => h.2 (CausalEmbedding.reflect_prec f _ _ hc)⟩

structure LocCovMonoidFunctor where
  algebra : CausalGlobHyp → Type
  [inst : ∀ M, Monoid (algebra M)]
  push : ∀ {M N : CausalGlobHyp}, CausalEmbedding M N → (algebra M →* algebra N)
  push_id : ∀ (M : CausalGlobHyp) (a : algebra M), push (CausalEmbedding.id M) a = a
  push_comp : ∀ {M N P : CausalGlobHyp} (f : CausalEmbedding N P) (g : CausalEmbedding M N)
    (a : algebra M), push (CausalEmbedding.comp f g) a = push f (push g a)

attribute [instance] LocCovMonoidFunctor.inst

structure LocCovMonoidQFT extends LocCovMonoidFunctor where
  einsteinCausality : ∀ (M₁ M₂ N : CausalGlobHyp) (f₁ : CausalEmbedding M₁ N)
    (f₂ : CausalEmbedding M₂ N),
    N.SepRegions (Set.range f₁.map) (Set.range f₂.map) →
    ∀ (a₁ : algebra M₁) (a₂ : algebra M₂), Commute (push f₁ a₁) (push f₂ a₂)

abbrev CausalGlobHyp.mink : CausalGlobHyp := minkowskiGlobHyp

abbrev CausalGlobHyp.region (O : ConvexRegion) : CausalGlobHyp := minkowskiRegion O

abbrev CausalEmbedding.regionEmbed (O : ConvexRegion) :
    CausalEmbedding (CausalGlobHyp.region O) CausalGlobHyp.mink :=
  minkowskiRegionEmbed O

abbrev CausalEmbedding.regionIncl {O₁ O₂ : ConvexRegion} (h : O₁.set ⊆ O₂.set) :
    CausalEmbedding (CausalGlobHyp.region O₁) (CausalGlobHyp.region O₂) :=
  minkowskiRegionIncl h

abbrev CausalEmbedding.symMorph {g : MinkowskiSpace → MinkowskiSpace} (hg : IsCausalSymmetry g) :
    CausalEmbedding CausalGlobHyp.mink CausalGlobHyp.mink :=
  causalSymmetryMorphism hg

abbrev CausalEmbedding.symOnRegion {g : MinkowskiSpace → MinkowskiSpace}
    (hg : IsCausalSymmetry g) (O : ConvexRegion) :
    CausalEmbedding (CausalGlobHyp.region O) (CausalGlobHyp.region (O.image hg)) :=
  causalSymmetryOnRegion hg O

theorem doubleCone_convex (p q : MinkowskiSpace) :
    ∀ x ∈ DoubleCone p q, ∀ y ∈ DoubleCone p q, ∀ z,
      MinkowskiPrecedes x z → MinkowskiPrecedes z y → z ∈ DoubleCone p q := by
  rintro x ⟨h1, h2, -, -⟩ y ⟨-, -, h3, h4⟩ z hxz hzy
  have h5 := minkowskiPrecedes_trans (x := p) ⟨h1, h2⟩ hxz
  have h6 := minkowskiPrecedes_trans (z := q) hzy ⟨h3, h4⟩
  exact ⟨h5.1, h5.2, h6.1, h6.2⟩

def ConvexRegion.doubleCone (p q : MinkowskiSpace) : ConvexRegion :=
  .hull ({z | MinkowskiChronological p z} ∩ {z | MinkowskiChronological z q})
    ((isOpen_chronological_future p).inter (isOpen_chronological_past q))

theorem ConvexRegion.doubleCone_subset (p q : MinkowskiSpace) :
    (ConvexRegion.doubleCone p q).set ⊆ DoubleCone p q :=
  ConvexRegion.hull_subset _ (fun _ hz => ⟨hz.1.1.le, hz.1.2.le, hz.2.1.le, hz.2.2.le⟩)
    (doubleCone_convex p q)

def ConvexRegion.near (p : MinkowskiSpace) : ConvexRegion :=
  .hull {z | ∀ i, |z i - p i| < 1 / 20}
    (by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) (by fun_prop))

theorem ConvexRegion.mem_near (p : MinkowskiSpace) : p ∈ (ConvexRegion.near p).set :=
  ConvexRegion.subset_hull _ _ fun i => by simp

theorem ConvexRegion.abs_sub_lt_of_mem_near {p z : MinkowskiSpace}
    (hz : z ∈ (ConvexRegion.near p).set) (i : Fin 4) : |z i - p i| < 1 / 5 := by
  obtain ⟨⟨a, ha, haz⟩, b, hb, hzb⟩ := hz
  have h1 := abs_lt.1 (ha i)
  have h2 := abs_lt.1 (ha 0)
  have h3 := abs_lt.1 (hb 0)
  have h4 := abs_le.1 (abs_sub_le_of_minkowskiPrecedes haz i)
  have h5 := hzb.1
  rw [abs_lt]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

theorem ConvexRegion.near_separated :
    PhysProof.SpacelikeSeparatedRegions (ConvexRegion.near 0).set
      (ConvexRegion.near ![0, 1, 0, 0]).set := by
  intro x hx y hy
  have h1 := abs_lt.1 (abs_sub_lt_of_mem_near hx 0)
  have h2 := abs_lt.1 (abs_sub_lt_of_mem_near hx 1)
  have h3 := abs_lt.1 (abs_sub_lt_of_mem_near hy 0)
  have h4 := abs_lt.1 (abs_sub_lt_of_mem_near hy 1)
  simp only [Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2 h3 h4
  constructor
  · intro h
    have h5 := abs_le.1 (abs_sub_le_of_minkowskiPrecedes h 1)
    linarith [h1.1, h2.2, h3.2, h4.1, h5.2]
  · intro h
    have h5 := abs_le.1 (abs_sub_le_of_minkowskiPrecedes h 1)
    linarith [h1.2, h2.2, h3.1, h4.1, h5.1]

def rightConeRegion (a : ℝ) : ConvexRegion := .doubleCone ![-1, a + 4, 0, 0] ![1, a + 4, 0, 0]

def leftConeRegion (a : ℝ) : ConvexRegion :=
  .doubleCone ![-1, -(a + 4), 0, 0] ![1, -(a + 4), 0, 0]

theorem doubleCone_nonempty (s : ℝ) :
    (ConvexRegion.doubleCone ![-1, s, 0, 0] ![1, s, 0, 0]).set.Nonempty := by
  refine ⟨![0, s, 0, 0], ConvexRegion.subset_hull _ _ ⟨⟨by simp, ?_⟩, ⟨by simp, ?_⟩⟩⟩ <;>
  · rw [lorentzInner_apply]
    simp

theorem rightConeRegion_nonempty (a : ℝ) : (rightConeRegion a).set.Nonempty :=
  doubleCone_nonempty _

theorem leftConeRegion_nonempty (a : ℝ) : (leftConeRegion a).set.Nonempty :=
  doubleCone_nonempty _

open CausalGlobHyp (mink region)
open CausalEmbedding (regionEmbed regionIncl symMorph symOnRegion)

theorem CausalGlobHyp.mink_sepRegions_iff (O₁ O₂ : Set MinkowskiSpace) :
    mink.SepRegions O₁ O₂ ↔ PhysProof.SpacelikeSeparatedRegions O₁ O₂ :=
  Iff.rfl

theorem haagKastler_is_lcqft_on_minkowski_local (A : LocCovMonoidQFT) :
    (∀ (O : ConvexRegion) (x : A.algebra (region O)),
        A.push (regionIncl (Set.Subset.refl O.set)) x = x)
    ∧ (∀ (O₁ O₂ O₃ : ConvexRegion) (h₁ : O₁.set ⊆ O₂.set) (h₂ : O₂.set ⊆ O₃.set)
        (x : A.algebra (region O₁)),
        A.push (regionIncl (h₁.trans h₂)) x = A.push (regionIncl h₂) (A.push (regionIncl h₁) x))
    ∧ (∀ (O₁ O₂ : ConvexRegion) (h : O₁.set ⊆ O₂.set) (x : A.algebra (region O₁)),
        A.push (regionEmbed O₂) (A.push (regionIncl h) x) = A.push (regionEmbed O₁) x)
    ∧ (∀ (O₁ O₂ : ConvexRegion), PhysProof.SpacelikeSeparatedRegions O₁.set O₂.set →
        ∀ (x₁ : A.algebra (region O₁)) (x₂ : A.algebra (region O₂)),
          Commute (A.push (regionEmbed O₁) x₁) (A.push (regionEmbed O₂) x₂))
    ∧ (∀ (g : MinkowskiSpace → MinkowskiSpace) (hg : IsCausalSymmetry g)
        (O : ConvexRegion) (x : A.algebra (region O)),
        A.push (regionEmbed (O.image hg)) (A.push (symOnRegion hg O) x)
          = A.push (symMorph hg) (A.push (regionEmbed O) x)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro O x
    exact A.push_id (region O) x
  · intro O₁ O₂ O₃ h₁ h₂ x
    exact A.push_comp (regionIncl h₂) (regionIncl h₁) x
  · intro O₁ O₂ h x
    exact (A.push_comp (regionEmbed O₂) (regionIncl h) x).symm
  · intro O₁ O₂ h x₁ x₂
    apply A.einsteinCausality
    have h₁ : Set.range (regionEmbed O₁).map = O₁.set := Subtype.range_val
    have h₂ : Set.range (regionEmbed O₂).map = O₂.set := Subtype.range_val
    rw [h₁, h₂]
    exact h
  · intro g hg O x
    exact (A.push_comp (regionEmbed (O.image hg)) (symOnRegion hg O) x).symm.trans
      (A.push_comp (symMorph hg) (regionEmbed O) x)

theorem haagKastler_is_lcqft_on_minkowski_local_hkLocality (A : LocCovMonoidQFT)
    (O₁ O₂ : ConvexRegion) (h : O₂.set ⊆ causalComplement O₁.set)
    (x₁ : A.algebra (region O₁)) (x₂ : A.algebra (region O₂)) :
    Commute (A.push (regionEmbed O₁) x₁) (A.push (regionEmbed O₂) x₂) :=
  (haagKastler_is_lcqft_on_minkowski_local A).2.2.2.1 O₁ O₂
    ((subset_causalComplement_iff O₁.set O₂.set).1 h) x₁ x₂

theorem locCovMonoidFunctor_isotony_covariance (F : LocCovMonoidFunctor) :
    (∀ (O : ConvexRegion) (x : F.algebra (region O)),
        F.push (regionIncl (Set.Subset.refl O.set)) x = x)
    ∧ (∀ (O₁ O₂ O₃ : ConvexRegion) (h₁ : O₁.set ⊆ O₂.set) (h₂ : O₂.set ⊆ O₃.set)
        (x : F.algebra (region O₁)),
        F.push (regionIncl (h₁.trans h₂)) x = F.push (regionIncl h₂) (F.push (regionIncl h₁) x))
    ∧ (∀ (O₁ O₂ : ConvexRegion) (h : O₁.set ⊆ O₂.set) (x : F.algebra (region O₁)),
        F.push (regionEmbed O₂) (F.push (regionIncl h) x) = F.push (regionEmbed O₁) x)
    ∧ (∀ (g : MinkowskiSpace → MinkowskiSpace) (hg : IsCausalSymmetry g)
        (O : ConvexRegion) (x : F.algebra (region O)),
        F.push (regionEmbed (O.image hg)) (F.push (symOnRegion hg O) x)
          = F.push (symMorph hg) (F.push (regionEmbed O) x)) :=
  ⟨fun O x => F.push_id (region O) x,
   fun _ _ _ h₁ h₂ x => F.push_comp (regionIncl h₂) (regionIncl h₁) x,
   fun _ O₂ h x => (F.push_comp (regionEmbed O₂) (regionIncl h) x).symm,
   fun g hg O x => (F.push_comp (regionEmbed (O.image hg)) (symOnRegion hg O) x).symm.trans
      (F.push_comp (symMorph hg) (regionEmbed O) x)⟩

namespace TraceModel

theorem map_id_apply {α : Type} (w : FreeMonoid α) : FreeMonoid.map (fun x : α => x) w = w := by
  refine FreeMonoid.inductionOn' w ?_ ?_
  · simp
  · intro b a ih
    rw [map_mul, FreeMonoid.map_of, ih]

theorem map_comp_apply {α β γ : Type} (f : β → γ) (g : α → β) (w : FreeMonoid α) :
    FreeMonoid.map (fun x => f (g x)) w = FreeMonoid.map f (FreeMonoid.map g w) := by
  refine FreeMonoid.inductionOn' w ?_ ?_
  · simp
  · intro b a ih
    rw [map_mul, map_mul, map_mul, FreeMonoid.map_of, FreeMonoid.map_of, FreeMonoid.map_of, ih]

theorem commute_map_words {α β γ : Type} (c : Con (FreeMonoid α)) (f : β → α) (g : γ → α)
    (h : ∀ b e, Commute (c.mk' (FreeMonoid.of (f b))) (c.mk' (FreeMonoid.of (g e))))
    (u : FreeMonoid β) (v : FreeMonoid γ) :
    Commute (c.mk' (FreeMonoid.map f u)) (c.mk' (FreeMonoid.map g v)) := by
  refine FreeMonoid.inductionOn' u ?_ ?_
  · simp
  · intro b u ihu
    rw [map_mul, map_mul, FreeMonoid.map_of]
    refine Commute.mul_left ?_ ihu
    clear ihu
    refine FreeMonoid.inductionOn' v ?_ ?_
    · simp
    · intro e v ihv
      rw [map_mul, map_mul, FreeMonoid.map_of]
      exact Commute.mul_right (h b e) ihv

end TraceModel

def traceRel (M : CausalGlobHyp) (u v : FreeMonoid M.carrier) : Prop :=
  ∃ x y, M.Sep x y ∧ u = FreeMonoid.of x * FreeMonoid.of y ∧ v = FreeMonoid.of y * FreeMonoid.of x

def traceCon (M : CausalGlobHyp) : Con (FreeMonoid M.carrier) := conGen (traceRel M)

abbrev TraceAlg (M : CausalGlobHyp) : Type := (traceCon M).Quotient

theorem traceCon_of_rel (M : CausalGlobHyp) {u v : FreeMonoid M.carrier}
    (h : traceRel M u v) : traceCon M u v :=
  Con.conGen_le.1 le_rfl u v h

theorem trace_gen_commute (M : CausalGlobHyp) {x y : M.carrier} (h : M.Sep x y) :
    Commute ((traceCon M).mk' (FreeMonoid.of x)) ((traceCon M).mk' (FreeMonoid.of y)) := by
  change (traceCon M).mk' (FreeMonoid.of x) * (traceCon M).mk' (FreeMonoid.of y)
      = (traceCon M).mk' (FreeMonoid.of y) * (traceCon M).mk' (FreeMonoid.of x)
  rw [← map_mul, ← map_mul]
  exact (Con.eq _).2 (traceCon_of_rel M ⟨x, y, h, rfl, rfl⟩)

theorem traceCon_le_ker {M N : CausalGlobHyp} (f : CausalEmbedding M N) :
    traceCon M ≤ Con.ker ((traceCon N).mk'.comp (FreeMonoid.map f.map)) := by
  refine Con.conGen_le.2 ?_
  rintro u v ⟨x, y, h, rfl, rfl⟩
  refine (Con.ker_rel _).2 ?_
  simp only [MonoidHom.comp_apply, map_mul, FreeMonoid.map_of]
  exact (trace_gen_commute N (f.sep_map h)).eq

def tracePush {M N : CausalGlobHyp} (f : CausalEmbedding M N) : TraceAlg M →* TraceAlg N :=
  (traceCon M).lift ((traceCon N).mk'.comp (FreeMonoid.map f.map)) (traceCon_le_ker f)

theorem tracePush_coe {M N : CausalGlobHyp} (f : CausalEmbedding M N)
    (w : FreeMonoid M.carrier) :
    tracePush f (w : TraceAlg M) = (traceCon N).mk' (FreeMonoid.map f.map w) :=
  Con.lift_coe _ w

theorem tracePush_mk' {M N : CausalGlobHyp} (f : CausalEmbedding M N)
    (w : FreeMonoid M.carrier) :
    tracePush f ((traceCon M).mk' w) = (traceCon N).mk' (FreeMonoid.map f.map w) :=
  Con.lift_coe _ w

theorem tracePush_id (M : CausalGlobHyp) (a : TraceAlg M) :
    tracePush (CausalEmbedding.id M) a = a := by
  refine Con.induction_on a (fun w => ?_)
  rw [tracePush_coe]
  exact congrArg (traceCon M).mk' (TraceModel.map_id_apply w)

theorem tracePush_comp {M N P : CausalGlobHyp} (f : CausalEmbedding N P)
    (g : CausalEmbedding M N) (a : TraceAlg M) :
    tracePush (CausalEmbedding.comp f g) a = tracePush f (tracePush g a) := by
  refine Con.induction_on a (fun w => ?_)
  rw [tracePush_coe, tracePush_coe]
  change _ = tracePush f ((FreeMonoid.map g.map w : FreeMonoid N.carrier) : TraceAlg N)
  rw [tracePush_coe]
  exact congrArg (traceCon P).mk' (TraceModel.map_comp_apply f.map g.map w)

theorem trace_causality (M₁ M₂ N : CausalGlobHyp) (f₁ : CausalEmbedding M₁ N)
    (f₂ : CausalEmbedding M₂ N) (h : N.SepRegions (Set.range f₁.map) (Set.range f₂.map))
    (a₁ : TraceAlg M₁) (a₂ : TraceAlg M₂) : Commute (tracePush f₁ a₁) (tracePush f₂ a₂) := by
  refine Con.induction_on a₁ (fun w₁ => Con.induction_on a₂ (fun w₂ => ?_))
  rw [tracePush_coe, tracePush_coe]
  exact TraceModel.commute_map_words (traceCon N) f₁.map f₂.map
    (fun b e => trace_gen_commute N (h _ ⟨b, rfl⟩ _ ⟨e, rfl⟩)) w₁ w₂

def traceQFT : LocCovMonoidQFT where
  algebra := TraceAlg
  push := fun f => tracePush f
  push_id := tracePush_id
  push_comp := tracePush_comp
  einsteinCausality := trace_causality

theorem locCovMonoidQFT_nonempty : Nonempty LocCovMonoidQFT :=
  ⟨traceQFT⟩

namespace TraceModel

def ptA : MinkowskiSpace := 0

def ptB : MinkowskiSpace := ![1, 0, 0, 0]

theorem ptA_precedes_ptB : MinkowskiPrecedes ptA ptB := by
  refine ⟨by simp [ptA, ptB], ?_⟩
  rw [lorentzInner_apply]
  norm_num [ptA, ptB, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
    Matrix.head_cons]

theorem ptB_ne_ptA : ptB ≠ ptA := by
  intro h
  have := congrFun h 0
  simp [ptA, ptB] at this

open Classical in
noncomputable def detGen (z : MinkowskiSpace) : FreeMonoid Bool :=
  if z = ptA then FreeMonoid.of true else if z = ptB then FreeMonoid.of false else 1

theorem detGen_commute {x y : MinkowskiSpace} (h : mink.Sep x y) :
    Commute (detGen x) (detGen y) := by
  have hAB : ¬ mink.Sep ptA ptB := fun hs => hs.1 ptA_precedes_ptB
  have hBA : ¬ mink.Sep ptB ptA := fun hs => hs.2 ptA_precedes_ptB
  by_cases hx : x = ptA
  · subst hx
    by_cases hy : y = ptA
    · subst hy; exact Commute.refl _
    · by_cases hy' : y = ptB
      · subst hy'; exact absurd h hAB
      · simp [detGen, hy, hy']
  · by_cases hx' : x = ptB
    · subst hx'
      by_cases hy : y = ptA
      · subst hy; exact absurd h hBA
      · by_cases hy' : y = ptB
        · subst hy'; exact Commute.refl _
        · simp [detGen, hy, hy']
    · simp [detGen, hx, hx']

noncomputable def detect : FreeMonoid MinkowskiSpace →* FreeMonoid Bool :=
  FreeMonoid.lift detGen

theorem traceCon_mink_le_ker : traceCon mink ≤ Con.ker detect := by
  refine Con.conGen_le.2 ?_
  rintro u v ⟨x, y, h, rfl, rfl⟩
  refine (Con.ker_rel _).2 ?_
  simp only [detect]
  exact (detGen_commute h).eq

noncomputable def detectQ : TraceAlg mink →* FreeMonoid Bool :=
  (traceCon mink).lift detect traceCon_mink_le_ker

theorem not_isCauchyMorphism_of_bounded (O : ConvexRegion) (r : ℝ)
    (hO : ∀ x ∈ O.set, |x 0| ≤ r ∧ |x 1| ≤ r) :
    ¬ IsCauchyMorphism (minkowskiRegion O) minkowskiGlobHyp (minkowskiRegionEmbed O) := by
  intro h
  obtain ⟨⟨x, hx⟩, hxy⟩ := h.exists_comparable (fun i => if i = 1 then 2 * r + 1 else 0)
  have h0 := abs_le.1 (hO x hx).1
  have h1 := abs_le.1 (hO x hx).2
  have hsep : MinkowskiPrecedes x (fun i => if i = 1 then 2 * r + 1 else 0) ∨
      MinkowskiPrecedes (fun i => if i = 1 then 2 * r + 1 else 0) x := hxy
  rcases hsep with h | h <;>
  · have h2 := abs_le.1 (abs_sub_le_of_minkowskiPrecedes h 1)
    norm_num at h2
    linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

theorem near_not_isCauchyMorphism :
    ¬ IsCauchyMorphism (minkowskiRegion (.near 0)) minkowskiGlobHyp
      (minkowskiRegionEmbed (.near 0)) := by
  refine not_isCauchyMorphism_of_bounded _ 1 fun x hx => ?_
  have h := fun i => ConvexRegion.abs_sub_lt_of_mem_near hx i
  simp only [Pi.zero_apply, sub_zero] at h
  exact ⟨by linarith [h 0], by linarith [h 1]⟩

open Classical in
noncomputable def pointGen (p z : MinkowskiSpace) : FreeMonoid Bool :=
  if z = p then FreeMonoid.of true else 1

noncomputable def pointCount (p : MinkowskiSpace) : FreeMonoid MinkowskiSpace →* FreeMonoid Bool :=
  FreeMonoid.lift (pointGen p)

theorem pointGen_commute (p x y : MinkowskiSpace) : Commute (pointGen p x) (pointGen p y) := by
  by_cases hx : x = p
  · by_cases hy : y = p
    · rw [hx, hy]
    · simp [pointGen, hy]
  · simp [pointGen, hx]

theorem traceCon_mink_le_ker_pointCount (p : MinkowskiSpace) :
    traceCon mink ≤ Con.ker (pointCount p) := by
  refine Con.conGen_le.2 ?_
  rintro u v ⟨x, y, -, rfl, rfl⟩
  refine (Con.ker_rel _).2 ?_
  simp only [pointCount]
  exact (pointGen_commute p x y).eq

noncomputable def pointCountQ (p : MinkowskiSpace) : TraceAlg mink →* FreeMonoid Bool :=
  (traceCon mink).lift (pointCount p) (traceCon_mink_le_ker_pointCount p)

theorem pointCount_map_val {O : Set MinkowskiSpace} {p : MinkowskiSpace} (hp : p ∉ O)
    (u : FreeMonoid ↥O) : pointCount p (FreeMonoid.map Subtype.val u) = 1 := by
  refine FreeMonoid.inductionOn' u ?_ ?_
  · simp
  · rintro ⟨b, hb⟩ u ih
    rw [map_mul, map_mul, ih, FreeMonoid.map_of]
    have hb' : b ≠ p := fun h => hp (h ▸ hb)
    simp [pointCount, pointGen, hb']

theorem pointCountQ_push_of_notMem {O : ConvexRegion} {p : MinkowskiSpace} (hp : p ∉ O.set)
    (w : TraceAlg (region O)) : pointCountQ p (tracePush (regionEmbed O) w) = 1 := by
  refine Con.induction_on w (fun u => ?_)
  rw [tracePush_coe]
  exact pointCount_map_val hp u

theorem pointCountQ_gen (p : MinkowskiSpace) :
    pointCountQ p ((traceCon mink).mk' (FreeMonoid.of p)) = FreeMonoid.of true := by
  have : pointCountQ p ((traceCon mink).mk' (FreeMonoid.of p)) = pointCount p (FreeMonoid.of p) :=
    Con.lift_coe _ _
  rw [this]
  simp [pointCount, pointGen]

def timeSlab : Set MinkowskiSpace := {x | |x 0| < 1}

theorem timeZero_subset_timeSlab : {x : MinkowskiSpace | x 0 = 0} ⊆ timeSlab := by
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx
  simp [timeSlab, hx]

theorem timeSlab_causallyConvex {x y z : MinkowskiSpace} (hx : x ∈ timeSlab)
    (hy : y ∈ timeSlab) (hxz : MinkowskiPrecedes x z) (hzy : MinkowskiPrecedes z y) :
    z ∈ timeSlab := by
  simp only [timeSlab, Set.mem_ofPred_eq, abs_lt] at hx hy ⊢
  obtain ⟨h1, -⟩ := hxz
  obtain ⟨h2, -⟩ := hzy
  exact ⟨by linarith [hx.1], by linarith [hy.2]⟩

def timeSlabRegion : ConvexRegion where
  set := timeSlab
  isOpen := isOpen_lt (by fun_prop) (by fun_prop)
  convex := fun _ hx _ hy _ hxz hzy => timeSlab_causallyConvex hx hy hxz hzy

theorem timeSlab_isCauchyMorphism :
    IsCauchyMorphism (minkowskiRegion timeSlabRegion) minkowskiGlobHyp
      (minkowskiRegionEmbed timeSlabRegion) :=
  ⟨{x : MinkowskiSpace | x 0 = 0},
    fun x hx => ⟨⟨x, timeZero_subset_timeSlab hx⟩, rfl⟩, isCauchySet_timeZero⟩

theorem ptB_notMem_timeSlab : ptB ∉ timeSlab := by
  simp [timeSlab, ptB]

end TraceModel

open TraceModel (ptA ptB)

theorem trace_mink_timelike_noncomm :
    ¬ Commute ((traceCon mink).mk' (FreeMonoid.of ptA))
      ((traceCon mink).mk' (FreeMonoid.of ptB)) := by
  intro hc
  have h := congrArg TraceModel.detectQ hc.eq
  simp only [map_mul] at h
  have e1 : TraceModel.detectQ ((traceCon mink).mk' (FreeMonoid.of ptA))
      = FreeMonoid.of true := by
    have : TraceModel.detectQ ((traceCon mink).mk' (FreeMonoid.of ptA))
        = TraceModel.detect (FreeMonoid.of ptA) :=
      Con.lift_coe _ _
    rw [this]
    simp [TraceModel.detect, TraceModel.detGen]
  have e2 : TraceModel.detectQ ((traceCon mink).mk' (FreeMonoid.of ptB))
      = FreeMonoid.of false := by
    have : TraceModel.detectQ ((traceCon mink).mk' (FreeMonoid.of ptB))
        = TraceModel.detect (FreeMonoid.of ptB) :=
      Con.lift_coe _ _
    rw [this]
    simp [TraceModel.detect, TraceModel.detGen, TraceModel.ptB_ne_ptA]
  rw [e1, e2] at h
  exact absurd (congrArg FreeMonoid.toList h) (by decide)

theorem trace_refutes_range_keyed :
    Disjoint (Set.range (regionEmbed (.near ptA)).map) (Set.range (regionEmbed (.near ptB)).map) ∧
    ¬ Commute (traceQFT.push (regionEmbed (.near ptA))
                ((traceCon (region (.near ptA))).mk' (FreeMonoid.of ⟨ptA, ConvexRegion.mem_near ptA⟩)))
              (traceQFT.push (regionEmbed (.near ptB))
                ((traceCon (region (.near ptB))).mk' (FreeMonoid.of ⟨ptB, ConvexRegion.mem_near ptB⟩))) := by
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨⟨a, ha⟩, rfl⟩ ⟨⟨b, hb⟩, hab⟩
    obtain rfl : b = a := hab
    have h1 := abs_lt.1 (ConvexRegion.abs_sub_lt_of_mem_near ha 0)
    have h2 := abs_lt.1 (ConvexRegion.abs_sub_lt_of_mem_near hb 0)
    simp only [ptA, ptB, Pi.zero_apply, Matrix.cons_val_zero] at h1 h2
    linarith [h1.2, h2.1]
  · change ¬ Commute (tracePush (regionEmbed (.near ptA)) _) (tracePush (regionEmbed (.near ptB)) _)
    rw [tracePush_mk', tracePush_mk']
    exact trace_mink_timelike_noncomm

theorem trace_refutes_range_keyed_field :
    ¬ (∀ (M₁ M₂ N : CausalGlobHyp) (f₁ : CausalEmbedding M₁ N) (f₂ : CausalEmbedding M₂ N),
        Disjoint (Set.range f₁.map) (Set.range f₂.map) →
        ∀ (a₁ : traceQFT.algebra M₁) (a₂ : traceQFT.algebra M₂),
          Commute (traceQFT.push f₁ a₁) (traceQFT.push f₂ a₂)) := fun hall =>
  trace_refutes_range_keyed.2 (hall _ _ _ _ _ trace_refutes_range_keyed.1 _ _)

theorem einsteinCausality_of_range_keyed (F : LocCovMonoidFunctor)
    (h : ∀ (M₁ M₂ N : CausalGlobHyp) (f₁ : CausalEmbedding M₁ N) (f₂ : CausalEmbedding M₂ N),
        Disjoint (Set.range f₁.map) (Set.range f₂.map) →
        ∀ (a₁ : F.algebra M₁) (a₂ : F.algebra M₂), Commute (F.push f₁ a₁) (F.push f₂ a₂)) :
    ∀ (M₁ M₂ N : CausalGlobHyp) (f₁ : CausalEmbedding M₁ N) (f₂ : CausalEmbedding M₂ N),
      N.SepRegions (Set.range f₁.map) (Set.range f₂.map) →
      ∀ (a₁ : F.algebra M₁) (a₂ : F.algebra M₂), Commute (F.push f₁ a₁) (F.push f₂ a₂) := by
  intro M₁ M₂ N f₁ f₂ hsep
  refine h M₁ M₂ N f₁ f₂ (Set.disjoint_left.2 fun x hx₁ hx₂ => ?_)
  exact @PhysProof.not_spacelikeSeparated_self N.carrier N.order x (hsep x hx₁ x hx₂)

def freeFunctor : LocCovMonoidFunctor where
  algebra := fun M => FreeMonoid M.carrier
  push := fun f => FreeMonoid.map f.map
  push_id := fun _ a => TraceModel.map_id_apply a
  push_comp := fun f g a => TraceModel.map_comp_apply f.map g.map a

theorem freeFunctor_fails_locality :
    ¬ (∀ (O₁ O₂ : ConvexRegion), PhysProof.SpacelikeSeparatedRegions O₁.set O₂.set →
        ∀ (x₁ : freeFunctor.algebra (region O₁)) (x₂ : freeFunctor.algebra (region O₂)),
          Commute (freeFunctor.push (regionEmbed O₁) x₁)
            (freeFunctor.push (regionEmbed O₂) x₂)) := by
  intro hall
  have := (hall (.near 0) (.near ![0, 1, 0, 0]) ConvexRegion.near_separated
    (FreeMonoid.of ⟨0, ConvexRegion.mem_near _⟩) (FreeMonoid.of ⟨![0, 1, 0, 0], ConvexRegion.mem_near _⟩)).eq
  change FreeMonoid.of (0 : MinkowskiSpace) * FreeMonoid.of (![0, 1, 0, 0] : MinkowskiSpace)
    = FreeMonoid.of (![0, 1, 0, 0] : MinkowskiSpace) * FreeMonoid.of (0 : MinkowskiSpace) at this
  have h2 := congrArg FreeMonoid.toList this
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
    List.cons.injEq] at h2
  have h3 := congrFun h2.1 1
  simp at h3

theorem trace_push_not_surjective_of_notMem {O : ConvexRegion} {p : MinkowskiSpace}
    (hp : p ∉ O.set) : ¬ Function.Surjective (traceQFT.push (regionEmbed O)) := by
  intro hs
  obtain ⟨w, hw⟩ := hs ((traceCon mink).mk' (FreeMonoid.of p))
  have h := congrArg (TraceModel.pointCountQ p) hw
  have h1 : TraceModel.pointCountQ p (traceQFT.push (regionEmbed O) w) = 1 :=
    TraceModel.pointCountQ_push_of_notMem hp w
  rw [h1, TraceModel.pointCountQ_gen] at h
  exact absurd (congrArg FreeMonoid.toList h) (by decide)

theorem trace_push_surjective_iff (O : ConvexRegion) :
    Function.Surjective (traceQFT.push (regionEmbed O)) ↔ O.set = Set.univ := by
  constructor
  · intro hs
    by_contra hne
    obtain ⟨p, hp⟩ := (Set.ne_univ_iff_exists_notMem O.set).1 hne
    exact trace_push_not_surjective_of_notMem hp hs
  · intro hO a
    have hmem : ∀ x : MinkowskiSpace, x ∈ O.set := fun x => hO ▸ Set.mem_univ x
    let up : MinkowskiSpace → (region O).carrier := fun x => ⟨x, hmem x⟩
    refine Con.induction_on a (fun (w : FreeMonoid MinkowskiSpace) => ?_)
    refine ⟨(traceCon (region O)).mk' (FreeMonoid.map up w), ?_⟩
    change tracePush (regionEmbed O) ((traceCon (region O)).mk' (FreeMonoid.map up w))
      = (traceCon mink).mk' w
    rw [tracePush_mk']
    exact congrArg (traceCon mink).mk'
      ((TraceModel.map_comp_apply (regionEmbed O).map up w).symm.trans
        (TraceModel.map_id_apply w))

theorem trace_violates_timeSlice
    (IsCauchy : ∀ {M N : CausalGlobHyp}, CausalEmbedding M N → Prop)
    {O : ConvexRegion} (hO : O.set ≠ Set.univ) (hC : IsCauchy (regionEmbed O)) :
    ¬ (∀ {M N : CausalGlobHyp} (f : CausalEmbedding M N),
        IsCauchy f → Function.Surjective (traceQFT.push f)) := fun hall =>
  hO ((trace_push_surjective_iff O).1 (hall (regionEmbed O) hC))

theorem trace_timeSlab_not_surjective :
    {x : MinkowskiSpace | x 0 = 0} ⊆ TraceModel.timeSlab ∧
    (∀ x ∈ TraceModel.timeSlab, ∀ y ∈ TraceModel.timeSlab, ∀ z,
        MinkowskiPrecedes x z → MinkowskiPrecedes z y → z ∈ TraceModel.timeSlab) ∧
    ¬ Function.Surjective (traceQFT.push (regionEmbed TraceModel.timeSlabRegion)) :=
  ⟨TraceModel.timeZero_subset_timeSlab,
   fun _ hx _ hy _ hxz hzy => TraceModel.timeSlab_causallyConvex hx hy hxz hzy,
   trace_push_not_surjective_of_notMem TraceModel.ptB_notMem_timeSlab⟩

theorem trace_fails_timeSlice :
    ¬ ∀ (M N : CausalGlobHyp) (f : CausalEmbedding M N),
      IsCauchyMorphism M N f → Function.Surjective (traceQFT.push f) := fun h =>
  trace_push_not_surjective_of_notMem TraceModel.ptB_notMem_timeSlab
    (h _ _ _ TraceModel.timeSlab_isCauchyMorphism)

theorem isCausalSymmetry_dilation :
    IsCausalSymmetry (fun x : MinkowskiSpace => (2 : ℝ) • x) := by
  refine ⟨fun x y h => ?_, ⟨fun x => (1 / 2 : ℝ) • x, fun x y h => ?_, ?_, ?_⟩⟩
  · obtain ⟨h0, h1⟩ := h
    refine ⟨?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]; linarith
    · rw [lorentzInner_apply] at h1 ⊢
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
      nlinarith [h1]
  · obtain ⟨h0, h1⟩ := h
    refine ⟨?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]; linarith
    · rw [lorentzInner_apply] at h1 ⊢
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
      nlinarith [h1]
  · intro x; simp [smul_smul]
  · intro x; simp [smul_smul]

theorem dilation_not_isometric :
    lorentzInner ((2 : ℝ) • ptB - (2 : ℝ) • ptA) ((2 : ℝ) • ptB - (2 : ℝ) • ptA)
      ≠ lorentzInner (ptB - ptA) (ptB - ptA) := by
  rw [lorentzInner_apply, lorentzInner_apply]
  norm_num [ptA, ptB]

example : Commute
    (traceQFT.push (regionEmbed (.near 0))
      ((traceCon (region (.near 0))).mk' (FreeMonoid.of ⟨0, ConvexRegion.mem_near _⟩)))
    (traceQFT.push (regionEmbed (.near ![0, 1, 0, 0]))
      ((traceCon (region (.near ![0, 1, 0, 0]))).mk'
        (FreeMonoid.of ⟨![0, 1, 0, 0], ConvexRegion.mem_near _⟩))) :=
  (haagKastler_is_lcqft_on_minkowski_local traceQFT).2.2.2.1 _ _ ConvexRegion.near_separated _ _

example (x₁ : traceQFT.algebra (region (rightConeRegion 1)))
    (x₂ : traceQFT.algebra (region (leftConeRegion 1))) :
    Commute (traceQFT.push (regionEmbed (rightConeRegion 1)) x₁)
      (traceQFT.push (regionEmbed (leftConeRegion 1)) x₂) :=
  (haagKastler_is_lcqft_on_minkowski_local traceQFT).2.2.2.1 _ _
    (fun x hx y hy => (rightDoubleCone_leftDoubleCone_spacelikeSeparatedRegions one_pos).2.2 x
      (ConvexRegion.doubleCone_subset _ _ hx) y (ConvexRegion.doubleCone_subset _ _ hy)) x₁ x₂

example (A : LocCovMonoidQFT) (O : ConvexRegion) (x : A.algebra (region O)) :
    A.push (regionEmbed (O.image isCausalSymmetry_dilation))
        (A.push (symOnRegion isCausalSymmetry_dilation O) x)
      = A.push (symMorph isCausalSymmetry_dilation) (A.push (regionEmbed O) x) :=
  (haagKastler_is_lcqft_on_minkowski_local A).2.2.2.2 _ isCausalSymmetry_dilation O x

example : ¬ (∀ {M N : CausalGlobHyp} (f : CausalEmbedding M N),
    HEq f (regionEmbed TraceModel.timeSlabRegion) → Function.Surjective (traceQFT.push f)) :=
  trace_violates_timeSlice (fun f => HEq f (regionEmbed TraceModel.timeSlabRegion))
    (O := TraceModel.timeSlabRegion)
    (fun h => TraceModel.ptB_notMem_timeSlab
      ((Set.ext_iff.1 h ptB).2 (Set.mem_univ _))) HEq.rfl

example : Function.Surjective (traceQFT.push (regionEmbed ConvexRegion.univ)) :=
  (trace_push_surjective_iff _).2 rfl

example : LocCovMonoidQFT where
  algebra := fun _ => Unit
  push := fun _ => 1
  push_id := fun _ _ => rfl
  push_comp := fun _ _ _ => rfl
  einsteinCausality := fun _ _ _ _ _ _ _ _ => Commute.all _ _

end PhysProof.LCQFT

assert_pure_kernel PhysProof.LCQFT.CausalEmbedding.sep_map
assert_pure_kernel PhysProof.LCQFT.TraceModel.map_id_apply
assert_pure_kernel PhysProof.LCQFT.TraceModel.map_comp_apply
assert_pure_kernel PhysProof.LCQFT.TraceModel.commute_map_words
assert_pure_kernel PhysProof.LCQFT.traceCon_of_rel
assert_pure_kernel PhysProof.LCQFT.trace_gen_commute
assert_pure_kernel PhysProof.LCQFT.traceCon_le_ker
assert_pure_kernel PhysProof.LCQFT.tracePush_coe
assert_pure_kernel PhysProof.LCQFT.tracePush_mk'
assert_pure_kernel PhysProof.LCQFT.trace_causality
assert_pure_kernel PhysProof.LCQFT.TraceModel.ptA_precedes_ptB
assert_pure_kernel PhysProof.LCQFT.TraceModel.ptB_ne_ptA
assert_pure_kernel PhysProof.LCQFT.TraceModel.pointGen_commute
assert_pure_kernel PhysProof.LCQFT.TraceModel.pointCount_map_val
assert_pure_kernel PhysProof.LCQFT.TraceModel.timeZero_subset_timeSlab
assert_pure_kernel PhysProof.LCQFT.TraceModel.timeSlab_causallyConvex
assert_pure_kernel PhysProof.LCQFT.TraceModel.ptB_notMem_timeSlab
assert_pure_kernel PhysProof.LCQFT.isCausalSymmetry_dilation
assert_pure_kernel PhysProof.LCQFT.dilation_not_isometric
assert_no_sorry PhysProof.LCQFT.CausalGlobHyp.mink_sepRegions_iff
assert_no_sorry PhysProof.LCQFT.haagKastler_is_lcqft_on_minkowski_local
assert_no_sorry PhysProof.LCQFT.haagKastler_is_lcqft_on_minkowski_local_hkLocality
assert_no_sorry PhysProof.LCQFT.locCovMonoidFunctor_isotony_covariance
assert_no_sorry PhysProof.LCQFT.tracePush_id
assert_no_sorry PhysProof.LCQFT.tracePush_comp
assert_no_sorry PhysProof.LCQFT.traceQFT
assert_no_sorry PhysProof.LCQFT.locCovMonoidQFT_nonempty
assert_no_sorry PhysProof.LCQFT.TraceModel.detGen_commute
assert_no_sorry PhysProof.LCQFT.TraceModel.traceCon_mink_le_ker
assert_no_sorry PhysProof.LCQFT.TraceModel.near_not_isCauchyMorphism
assert_no_sorry PhysProof.LCQFT.TraceModel.timeSlab_isCauchyMorphism
assert_no_sorry PhysProof.LCQFT.TraceModel.traceCon_mink_le_ker_pointCount
assert_no_sorry PhysProof.LCQFT.TraceModel.pointCountQ_push_of_notMem
assert_no_sorry PhysProof.LCQFT.TraceModel.pointCountQ_gen
assert_no_sorry PhysProof.LCQFT.trace_mink_timelike_noncomm
assert_no_sorry PhysProof.LCQFT.trace_refutes_range_keyed
assert_no_sorry PhysProof.LCQFT.trace_refutes_range_keyed_field
assert_no_sorry PhysProof.LCQFT.einsteinCausality_of_range_keyed
assert_no_sorry PhysProof.LCQFT.freeFunctor
assert_no_sorry PhysProof.LCQFT.freeFunctor_fails_locality
assert_no_sorry PhysProof.LCQFT.trace_push_not_surjective_of_notMem
assert_no_sorry PhysProof.LCQFT.trace_push_surjective_iff
assert_no_sorry PhysProof.LCQFT.trace_violates_timeSlice
assert_no_sorry PhysProof.LCQFT.trace_timeSlab_not_surjective
assert_no_sorry PhysProof.LCQFT.trace_fails_timeSlice
assert_no_sorry PhysProof.LCQFT.CausalEmbedding.id
assert_no_sorry PhysProof.LCQFT.CausalEmbedding.comp
assert_no_sorry PhysProof.LCQFT.CausalEmbedding.regionEmbed
assert_no_sorry PhysProof.LCQFT.CausalEmbedding.regionIncl
assert_no_sorry PhysProof.LCQFT.CausalEmbedding.symMorph
assert_no_sorry PhysProof.LCQFT.CausalEmbedding.symOnRegion
assert_no_sorry PhysProof.LCQFT.CausalGlobHyp.mink
assert_no_sorry PhysProof.LCQFT.CausalGlobHyp.region
assert_no_sorry PhysProof.LCQFT.TraceModel.detectQ
assert_no_sorry PhysProof.LCQFT.TraceModel.pointCountQ
