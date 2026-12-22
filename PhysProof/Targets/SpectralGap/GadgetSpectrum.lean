import PhysProof.Targets.SpectralGap.EntangledGadget

/-! Gadget Spectrum — Without a valid layout every state orthogonal to the vacuum costs `1/2`. -/

namespace PhysProof.SpectralGap

open Finset

variable {A : Type*} {R : TileRel A} {L : ℕ}

theorem kind_step {l : Site L → SiteLabel A} {e : Bond L} {c : Bool}
    (h : bondKind R (l (bondSrc e)) (l (bondTgt e)) = some c) :
    (l (bondTgt e)).2 = (l (bondSrc e)).2 + (if c then 1 else 0) := by
  cases c with
  | false => simpa using (bondKind_false h).1
  | true => simpa using (bondKind_true h).1

theorem uniform_kind (l : Site L → SiteLabel A) (c : Bond L → Bool)
    (hc : ∀ e, bondKind R (l (bondSrc e)) (l (bondTgt e)) = some (c e))
    (hout : ∀ x y, c ((x + 1, y), false) ≠ c ((x, y), true))
    (hin : ∀ x y, c ((x, y), false) ≠ c ((x, y + 1), true)) (x y : ZMod L) :
    c ((x + 1, y), false) = c ((x, y), false) ∧ c ((x, y + 1), false) = c ((x, y), false) := by
  have hplaq : ∀ x y, c ((x + 1, y), false) = c ((x, y), false) := by
    intro x y
    have s1 := kind_step (hc ((x + 1, y), false))
    have s2 := kind_step (hc ((x, y), true))
    have s3 := kind_step (hc ((x, y + 1), true))
    have s4 := kind_step (hc ((x, y), false))
    simp only [bondSrc, bondTgt, Bool.false_eq_true, ite_false, ite_true] at s1 s2 s3 s4
    have o := hout x y
    have i := hin x y
    rw [s1, s4, s2] at s3
    have z := (l (x + 1, y)).2
    revert s3 o i
    generalize (l (x + 1, y)).2 = z
    generalize c ((x + 1, y), false) = c1
    generalize c ((x, y), true) = c2
    generalize c ((x, y + 1), true) = c3
    generalize c ((x, y), false) = c4
    revert z c1 c2 c3 c4
    decide
  refine ⟨hplaq x y, ?_⟩
  have h1 := hout x (y + 1)
  have h2 := hin x y
  have h3 := hplaq x (y + 1)
  revert h1 h2 h3
  generalize c ((x + 1, y + 1), false) = c1
  generalize c ((x, y + 1), true) = c2
  generalize c ((x, y + 1), false) = c3
  generalize c ((x, y), false) = c4
  revert c1 c2 c3 c4
  decide

theorem three_dvd_of_step {f : ZMod L → ZMod 3} (h : ∀ x, f (x + 1) = f x + 1) : 3 ∣ L := by
  have key : ∀ n : ℕ, f n = f 0 + n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, h, ih, Nat.cast_succ, add_assoc]
  have h' := key L
  rw [ZMod.natCast_self] at h'
  exact (ZMod.natCast_eq_zero_iff L 3).mp (left_eq_add.mp h')

theorem tiling_of_kinds [NeZero L] (l : Site L → SiteLabel A) (c : Bond L → Bool)
    (hc : ∀ e, bondKind R (l (bondSrc e)) (l (bondTgt e)) = some (c e))
    (hout : ∀ x y, c ((x + 1, y), false) ≠ c ((x, y), true))
    (hin : ∀ x y, c ((x, y), false) ≠ c ((x, y + 1), true)) : 3 ∣ L ∧ R.TilesTorus L := by
  have hu := uniform_kind l c hc hout hin
  have hconst : ∀ x y, c ((x, y), false) = c ((0, 0), false) := fun x y =>
    (zmod_const_of_succ (f := fun x => c ((x, y), false)) (fun x => (hu x y).1) x 0).trans
      (zmod_const_of_succ (f := fun y => c ((0, y), false)) (fun y => (hu 0 y).2) y 0)
  have hF : ∀ x y, bondKind R (l (x, y)) (l (x, y + 1)) = some (c ((0, 0), false)) := by
    intro x y
    have h := hc ((x, y), false)
    simpa only [bondSrc, bondTgt, Bool.false_eq_true, ite_false, hconst] using h
  have hT : ∀ x y, bondKind R (l (x + 1, y)) (l (x, y)) = some (!c ((0, 0), false)) := by
    intro x y
    have h := hc ((x, y), true)
    have h' := hout x y
    rw [hconst] at h'
    simp only [bondSrc, bondTgt, ite_true] at h
    rw [h]
    revert h'
    generalize c ((0, 0), false) = c1
    generalize c ((x, y), true) = c2
    revert c1 c2
    decide
  cases hb : c ((0, 0), false) with
  | false =>
    rw [hb] at hF hT
    refine ⟨three_dvd_of_step (f := fun x => (l (-x, 0)).2) fun x => ?_,
      fun x y => (l (-y, x)).1, fun x y => (bondKind_false (hF (-y) x)).2, fun x y => ?_⟩
    · have h := (bondKind_true (hT (-(x + 1)) 0)).1
      rwa [show -(x + 1) + 1 = -x by ring] at h
    · have h := (bondKind_true (hT (-(y + 1)) x)).2
      rwa [show -(y + 1) + 1 = -y by ring] at h
  | true =>
    rw [hb] at hF hT
    refine ⟨three_dvd_of_step (f := fun y => (l (0, y)).2) fun y => (bondKind_true (hF 0 y)).1,
      fun x y => (l (-x, y)).1, fun x y => ?_, fun x y => (bondKind_true (hF (-x) y)).2⟩
    have h := (bondKind_false (hT (-(x + 1)) y)).2
    rwa [show -(x + 1) + 1 = -x by ring] at h

theorem exists_frustrated (hL : 2 ≤ L) (hno : ¬ (3 ∣ L ∧ R.TilesTorus L)) (l : Site L → SiteLabel A)
    (hall : ∀ e, bondKind R (l (bondSrc e)) (l (bondTgt e)) ≠ none) :
    ∃ e e', Frustrated R l e e' := by
  have : NeZero L := ⟨by omega⟩
  have : Fact (1 < L) := ⟨hL⟩
  have hsome : ∀ e, ∃ c, bondKind R (l (bondSrc e)) (l (bondTgt e)) = some c :=
    fun e => Option.ne_none_iff_exists'.mp (hall e)
  choose c hc using hsome
  by_contra hnf
  push Not at hnf
  refine hno (tiling_of_kinds l c hc (fun x y heq => ?_) (fun x y heq => ?_))
  · refine hnf ((x + 1, y), false) ((x, y), true) ⟨by simp, ⟨_, hc _, by rw [hc, heq]⟩, ?_⟩
    left
    simp [bondSrc, bondTgt]
  · refine hnf ((x, y), false) ((x, y + 1), true) ⟨by simp, ⟨_, hc _, by rw [hc, heq]⟩, ?_⟩
    right
    simp [bondSrc, bondTgt]

structure VacuumFree (R : TileRel A) (a₀ : A) : Prop where
  hl : ∀ a, ¬ R.H a₀ a
  hr : ∀ a, ¬ R.H a a₀
  vl : ∀ a, ¬ R.V a₀ a
  vr : ∀ a, ¬ R.V a a₀

theorem VacuumFree.kind_left {a₀ : A} (hv : VacuumFree R a₀) (z : ZMod 3) (b : SiteLabel A) :
    bondKind R (a₀, z) b = none := by
  unfold bondKind
  rw [ite_eq_right (fun h => hv.hl _ h.2), ite_eq_right (fun h => hv.vl _ h.2)]

def vacuumConfig (a₀ : A) (L : ℕ) : Config A L := fun _ => vacuumCell a₀

theorem kindAt_vacuum {a₀ : A} (hv : VacuumFree R a₀) (e : Bond L) :
    kindAt R e (vacuumConfig a₀ L) = none :=
  hv.kind_left 0 _

theorem eq_vacuum_of_penalty {a₀ : A} (hv : VacuumFree R a₀) [NeZero L] {s : Config A L}
    (hpen : ∀ e, bondPenalty R a₀ e s < 1) {e₀ : Bond L} (he₀ : kindAt R e₀ s = none) :
    s = vacuumConfig a₀ L := by
  have hboth : ∀ e, kindAt R e s = none →
      s (bondSrc e) = vacuumCell a₀ ∧ s (bondTgt e) = vacuumCell a₀ := by
    intro e he
    by_contra h
    have hp := hpen e
    rw [bondPenalty_of_none a₀ he, ite_eq_right h] at hp
    exact lt_irrefl _ hp
  have hstep : ∀ e : Bond L, s (bondSrc e) = vacuumCell a₀ → s (bondTgt e) = vacuumCell a₀ := by
    intro e he
    refine (hboth e ?_).2
    simp only [kindAt, he, vacuumCell]
    exact hv.kind_left 0 _
  have hright : ∀ x y, s (x, y) = vacuumCell a₀ → s (x, y + 1) = vacuumCell a₀ := fun x y h => by
    simpa [bondTgt] using hstep ((x, y), false) (by simpa [bondSrc] using h)
  have hdown : ∀ x y, s (x + 1, y) = vacuumCell a₀ → s (x, y) = vacuumCell a₀ := fun x y h => by
    simpa [bondTgt] using hstep ((x, y), true) (by simpa [bondSrc] using h)
  obtain ⟨⟨x₀, y₀⟩, h₀⟩ : ∃ i, s i = vacuumCell a₀ := ⟨_, (hboth e₀ he₀).1⟩
  funext ⟨x, y⟩
  have hrow : ∀ y, s (x₀, y) = vacuumCell a₀ :=
    fun y => zmod_induction_add (p := fun y => s (x₀, y) = vacuumCell a₀) y₀ h₀ (hright x₀) y
  exact zmod_induction_sub (p := fun x => s (x, y) = vacuumCell a₀) x₀ (hrow y)
    (fun x => hdown x y) x

section Bound

variable [Fintype A] [NeZero L]

open Classical in
noncomputable def frustratedPair (R : TileRel A) (l : Site L → SiteLabel A) : Bond L × Bond L :=
  if h : ∃ p : Bond L × Bond L, Frustrated R l p.1 p.2 then h.choose else default

open Classical in
theorem gadget_energy_ge {a₀ : A} (hv : VacuumFree R a₀) (hL : 2 ≤ L)
    (hno : ¬ (3 ∣ L ∧ R.TilesTorus L)) (v : Config A L → ℂ) (hv0 : v (vacuumConfig a₀ L) = 0) :
    (∑ s, ‖v s‖ ^ 2) / 2 ≤
      ∑ e, bondForm (fun s => (bondPenalty R a₀ e s : ℝ)) (bondFlip R e) v := by
  set lab : Config A L → Site L → SiteLabel A := fun s i => (s i).1 with hlab
  set S₂ : Finset (Config A L) := univ.filter fun s => ∀ e, kindAt R e s ≠ none with hS₂
  set S₁ : Finset (Config A L) := univ.filter fun s =>
    s ≠ vacuumConfig a₀ L ∧ ∃ e, kindAt R e s = none with hS₁
  have hfr : ∀ s ∈ S₂, Frustrated R (lab s) (frustratedPair R (lab s)).1
      (frustratedPair R (lab s)).2 := by
    intro s hs
    have hex : ∃ p : Bond L × Bond L, Frustrated R (lab s) p.1 p.2 := by
      obtain ⟨e, e', h⟩ := exists_frustrated hL hno (lab s) (mem_filter.mp hs).2
      exact ⟨(e, e'), h⟩
    rw [frustratedPair, dite_eq_left hex]
    exact hex.choose_spec
  have hlabflip : ∀ e s, lab (bondFlip R e s) = lab s := fun e s =>
    funext fun i => bondFlip_label hL e s i
  have hmem : ∀ e, ∀ s ∈ S₂, bondFlip R e s ∈ S₂ := by
    intro e s hs
    refine mem_filter.mpr ⟨mem_univ _, fun e' => ?_⟩
    rw [kindAt_bondFlip hL]
    exact (mem_filter.mp hs).2 e'
  have hcover : ∑ s, ‖v s‖ ^ 2 = ∑ s ∈ S₁ ∪ S₂, ‖v s‖ ^ 2 := by
    symm
    refine sum_subset (subset_univ _) fun s _ hs => ?_
    have h : s = vacuumConfig a₀ L := by
      by_contra hne
      refine hs (mem_union.mpr ?_)
      by_cases h : ∀ e, kindAt R e s ≠ none
      · exact Or.inr (mem_filter.mpr ⟨mem_univ _, h⟩)
      · push Not at h
        exact Or.inl (mem_filter.mpr ⟨mem_univ _, hne, h⟩)
    rw [h, hv0]
    simp
  rw [hcover]
  refine sum_bondForm_ge (fun e => bondFlip_involutive hL e)
    (fun e s => by exact_mod_cast bondPenalty_nonneg a₀ e s) S₁ S₂ ?_ ?_
    (fun s => (frustratedPair R (lab s)).1) (fun s => (frustratedPair R (lab s)).2)
    (fun s hs => (hfr s hs).1) ?_ ?_ v
  · refine disjoint_left.mpr fun s h1 h2 => ?_
    obtain ⟨e, he⟩ := (mem_filter.mp h1).2.2
    exact (mem_filter.mp h2).2 e he
  · intro s hs
    obtain ⟨-, hne, e₀, he₀⟩ := mem_filter.mp hs
    by_contra hall
    push Not at hall
    exact hne (eq_vacuum_of_penalty hv (fun e => by exact_mod_cast hall e) he₀)
  · refine ⟨fun s hs => hmem _ s hs, fun s _ => by rw [hlabflip], fun s _ => by rw [hlabflip],
      fun s hs => ?_⟩
    exact_mod_cast (hfr s hs).toggle a₀ hL
  · refine ⟨fun s hs => hmem _ s hs, fun s _ => by rw [hlabflip], fun s _ => by rw [hlabflip],
      fun s hs => ?_⟩
    exact_mod_cast (hfr s hs).symm.toggle a₀ hL

end Bound

section ZeroMode

theorem vacuum_zero_mode {a₀ : A} (hv : VacuumFree R a₀) (e : Bond L) :
    bondPenalty R a₀ e (vacuumConfig a₀ L) = 0 ∧
      bondFlip R e (vacuumConfig a₀ L) = vacuumConfig a₀ L := by
  have h := kindAt_vacuum hv e
  refine ⟨?_, bondFlip_of_none h⟩
  rw [bondPenalty_of_none a₀ h, ite_eq_left ⟨rfl, rfl⟩]

theorem exists_layout (h : R.TilesTorus L) (h3 : 3 ∣ L) :
    ∃ l : Site L → SiteLabel A, ∀ e : Bond L,
      bondKind R (l (bondSrc e)) (l (bondTgt e)) = some e.2 := by
  obtain ⟨t, hH, hV⟩ := h
  let ζ : ZMod L →+* ZMod 3 := ZMod.castHom h3 (ZMod 3)
  refine ⟨fun i => (t i.2 (-i.1), ζ (-i.1)), fun e => ?_⟩
  obtain ⟨⟨x, y⟩, b⟩ := e
  cases b with
  | false => exact bondKind_of_H rfl (hH _ _)
  | true =>
    have hz : ζ (-x) = ζ (-(x + 1)) + 1 := by
      rw [← map_one ζ, ← map_add]
      congr 1
      ring
    have hv := hV y (-(x + 1))
    rw [show -(x + 1) + 1 = -x by ring] at hv
    exact bondKind_of_V hz hv

end ZeroMode

end PhysProof.SpectralGap

assert_pure_kernel PhysProof.SpectralGap.gadget_energy_ge
assert_pure_kernel PhysProof.SpectralGap.exists_layout
