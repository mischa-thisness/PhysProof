import PhysProof.Targets.SpectralGap.TorusTiling
import PhysProof.Targets.SpectralGap.PenaltyLaplacian
import Mathlib.Data.Rat.Cast.Order

/-! Entangled Gadget — One two-body interaction whose low-energy layouts are torus tilings. -/

namespace PhysProof.SpectralGap

variable {A : Type*}

abbrev SiteLabel (A : Type*) := A × ZMod 3

abbrev Cell (A : Type*) := SiteLabel A × (Bool × Bool → Bool)

open Classical in
noncomputable def bondKind (R : TileRel A) (a b : SiteLabel A) : Option Bool :=
  if b.2 = a.2 ∧ R.H a.1 b.1 then some false
  else if b.2 = a.2 + 1 ∧ R.V a.1 b.1 then some true
  else none

theorem bondKind_false {R : TileRel A} {a b : SiteLabel A} (h : bondKind R a b = some false) :
    b.2 = a.2 ∧ R.H a.1 b.1 := by
  unfold bondKind at h
  split_ifs at h with h1 h2
  · exact h1
  · simp at h

theorem bondKind_true {R : TileRel A} {a b : SiteLabel A} (h : bondKind R a b = some true) :
    b.2 = a.2 + 1 ∧ R.V a.1 b.1 := by
  unfold bondKind at h
  split_ifs at h with h1 h2
  · simp at h
  · exact h2

theorem bondKind_of_H {R : TileRel A} {a b : SiteLabel A} (hz : b.2 = a.2) (h : R.H a.1 b.1) :
    bondKind R a b = some false := by
  unfold bondKind
  exact ite_eq_left ⟨hz, h⟩

theorem bondKind_of_V {R : TileRel A} {a b : SiteLabel A} (hz : b.2 = a.2 + 1)
    (h : R.V a.1 b.1) : bondKind R a b = some true := by
  have hne : ¬ b.2 = a.2 := by
    rw [hz]
    generalize a.2 = z
    revert z
    decide
  unfold bondKind
  rw [ite_eq_right (fun h' => hne h'.1)]
  exact ite_eq_left ⟨hz, h⟩

def flipBit (k : Bool × Bool) (s : Cell A) : Cell A :=
  (s.1, Function.update s.2 k (!s.2 k))

def vacuumCell (a₀ : A) : Cell A := ((a₀, 0), fun _ => false)

open Classical in
noncomputable def cellPenalty (R : TileRel A) (a₀ : A) (s s' : Cell A) : ℚ :=
  match bondKind R s.1 s'.1 with
  | some c => if s.2 (false, c) = s'.2 (true, c) then 0 else 1
  | none => if s = vacuumCell a₀ ∧ s' = vacuumCell a₀ then 0 else 1

noncomputable def cellFlip (R : TileRel A) (p : Cell A × Cell A) : Cell A × Cell A :=
  match bondKind R p.1.1 p.2.1 with
  | some c => (flipBit (false, c) p.1, flipBit (true, c) p.2)
  | none => p

theorem flipBit_flipBit (k : Bool × Bool) (s : Cell A) : flipBit k (flipBit k s) = s := by
  refine Prod.ext rfl (funext fun k' => ?_)
  by_cases h : k' = k
  · subst h; simp [flipBit]
  · simp [flipBit]

theorem cellFlip_involutive (R : TileRel A) : Function.Involutive (cellFlip R) := by
  intro p
  cases h : bondKind R p.1.1 p.2.1 with
  | none => simp only [cellFlip, h]
  | some c =>
    have h' : bondKind R (flipBit (false, c) p.1).1 (flipBit (true, c) p.2).1 = some c := h
    simp only [cellFlip, h, h', flipBit_flipBit]

theorem cellPenalty_nonneg (R : TileRel A) (a₀ : A) (s s' : Cell A) :
    0 ≤ cellPenalty R a₀ s s' := by
  unfold cellPenalty
  split <;> split_ifs <;> norm_num

theorem cellPenalty_le_one (R : TileRel A) (a₀ : A) (s s' : Cell A) :
    cellPenalty R a₀ s s' ≤ 1 := by
  unfold cellPenalty
  split <;> split_ifs <;> norm_num

abbrev Site (L : ℕ) := ZMod L × ZMod L

abbrev Bond (L : ℕ) := Site L × Bool

def bondSrc {L : ℕ} (e : Bond L) : Site L := if e.2 then (e.1.1 + 1, e.1.2) else e.1

def bondTgt {L : ℕ} (e : Bond L) : Site L := if e.2 then e.1 else (e.1.1, e.1.2 + 1)

theorem bondSrc_ne_bondTgt {L : ℕ} (hL : 2 ≤ L) (e : Bond L) : bondSrc e ≠ bondTgt e := by
  have : Fact (1 < L) := ⟨hL⟩
  obtain ⟨⟨x, y⟩, b⟩ := e
  cases b <;> simp [bondSrc, bondTgt]

abbrev Config (A : Type*) (L : ℕ) := Site L → Cell A

section Global

variable {L : ℕ} (R : TileRel A) (a₀ : A)

noncomputable def bondPenalty (e : Bond L) (s : Config A L) : ℚ :=
  cellPenalty R a₀ (s (bondSrc e)) (s (bondTgt e))

open Classical in
noncomputable def bondFlip (e : Bond L) (s : Config A L) : Config A L :=
  Function.update (Function.update s (bondSrc e) (cellFlip R (s (bondSrc e), s (bondTgt e))).1)
    (bondTgt e) (cellFlip R (s (bondSrc e), s (bondTgt e))).2

noncomputable def kindAt (e : Bond L) (s : Config A L) : Option Bool :=
  bondKind R (s (bondSrc e)).1 (s (bondTgt e)).1

variable {R}

theorem bondFlip_of_none {e : Bond L} {s : Config A L} (h : kindAt R e s = none) :
    bondFlip R e s = s := by
  have h' : cellFlip R (s (bondSrc e), s (bondTgt e)) = (s (bondSrc e), s (bondTgt e)) := by
    simp only [cellFlip]
    rw [show bondKind R (s (bondSrc e)).1 (s (bondTgt e)).1 = none from h]
  simp only [bondFlip, h', Function.update_eq_self]

theorem bondFlip_of_some (hL : 2 ≤ L) {e : Bond L} {s : Config A L} {c : Bool}
    (h : kindAt R e s = some c) (i : Site L) :
    bondFlip R e s i = if i = bondSrc e then flipBit (false, c) (s i)
      else if i = bondTgt e then flipBit (true, c) (s i) else s i := by
  have h' : cellFlip R (s (bondSrc e), s (bondTgt e)) =
      (flipBit (false, c) (s (bondSrc e)), flipBit (true, c) (s (bondTgt e))) := by
    simp only [cellFlip]
    rw [show bondKind R (s (bondSrc e)).1 (s (bondTgt e)).1 = some c from h]
  have hne := bondSrc_ne_bondTgt hL e
  simp only [bondFlip, h']
  by_cases h1 : i = bondSrc e
  · subst h1
    rw [Function.update_of_ne hne, Function.update_self, ite_eq_left rfl]
  · by_cases h2 : i = bondTgt e
    · subst h2
      rw [Function.update_self, ite_eq_right h1, ite_eq_left rfl]
    · rw [Function.update_of_ne h2, Function.update_of_ne h1, ite_eq_right h1, ite_eq_right h2]

theorem bondFlip_label (hL : 2 ≤ L) (e : Bond L) (s : Config A L) (i : Site L) :
    (bondFlip R e s i).1 = (s i).1 := by
  cases h : kindAt R e s with
  | none => rw [bondFlip_of_none h]
  | some c =>
    rw [bondFlip_of_some hL h]
    split_ifs <;> rfl

theorem kindAt_bondFlip (hL : 2 ≤ L) (e e' : Bond L) (s : Config A L) :
    kindAt R e' (bondFlip R e s) = kindAt R e' s := by
  simp only [kindAt, bondFlip_label hL]

theorem bondFlip_bit (hL : 2 ≤ L) {e : Bond L} {s : Config A L} {c : Bool}
    (h : kindAt R e s = some c) (i : Site L) (k : Bool × Bool) :
    (bondFlip R e s i).2 k =
      if (i = bondSrc e ∧ k = (false, c)) ∨ (i = bondTgt e ∧ k = (true, c))
      then !(s i).2 k else (s i).2 k := by
  have hne := bondSrc_ne_bondTgt hL e
  rw [bondFlip_of_some hL h]
  by_cases h1 : i = bondSrc e
  · subst h1
    by_cases hk : k = (false, c)
    · subst hk; simp [flipBit]
    · simp [flipBit, hk, hne]
  · by_cases h2 : i = bondTgt e
    · subst h2
      by_cases hk : k = (true, c)
      · subst hk; simp [flipBit, h1]
      · simp [flipBit, hk, h1]
    · simp [h1, h2]

theorem bondFlip_involutive (hL : 2 ≤ L) (e : Bond L) :
    Function.Involutive (bondFlip R e : Config A L → Config A L) := by
  intro s
  cases h : kindAt R e s with
  | none => rw [bondFlip_of_none h, bondFlip_of_none h]
  | some c =>
    have h' : kindAt R e (bondFlip R e s) = some c := by rw [kindAt_bondFlip hL, h]
    funext i
    refine Prod.ext ?_ (funext fun k => ?_)
    · rw [bondFlip_label hL, bondFlip_label hL]
    · rw [bondFlip_bit hL h', bondFlip_bit hL h]
      split_ifs <;> simp

theorem bondPenalty_nonneg (e : Bond L) (s : Config A L) : 0 ≤ bondPenalty R a₀ e s :=
  cellPenalty_nonneg R a₀ _ _

theorem bondPenalty_of_some {e : Bond L} {s : Config A L} {c : Bool}
    (h : kindAt R e s = some c) :
    bondPenalty R a₀ e s =
      if (s (bondSrc e)).2 (false, c) = (s (bondTgt e)).2 (true, c) then 0 else 1 := by
  simp only [bondPenalty, cellPenalty]
  rw [show bondKind R (s (bondSrc e)).1 (s (bondTgt e)).1 = some c from h]

open Classical in
theorem bondPenalty_of_none {e : Bond L} {s : Config A L} (h : kindAt R e s = none) :
    bondPenalty R a₀ e s =
      if s (bondSrc e) = vacuumCell a₀ ∧ s (bondTgt e) = vacuumCell a₀ then 0 else 1 := by
  simp only [bondPenalty, cellPenalty]
  rw [show bondKind R (s (bondSrc e)).1 (s (bondTgt e)).1 = none from h]

def Frustrated (R : TileRel A) (l : Site L → SiteLabel A) (e e' : Bond L) : Prop :=
  e ≠ e' ∧ (∃ c, bondKind R (l (bondSrc e)) (l (bondTgt e)) = some c ∧
      bondKind R (l (bondSrc e')) (l (bondTgt e')) = some c) ∧
    ((bondSrc e = bondSrc e' ∧ bondTgt e ≠ bondTgt e') ∨
      (bondTgt e = bondTgt e' ∧ bondSrc e ≠ bondSrc e'))

theorem Frustrated.symm {l : Site L → SiteLabel A} {e e' : Bond L} (h : Frustrated R l e e') :
    Frustrated R l e' e := by
  obtain ⟨hne, ⟨c, h1, h2⟩, h3⟩ := h
  exact ⟨hne.symm, ⟨c, h2, h1⟩, h3.imp (fun h => ⟨h.1.symm, h.2.symm⟩)
    (fun h => ⟨h.1.symm, h.2.symm⟩)⟩

theorem Frustrated.toggle (hL : 2 ≤ L) {s : Config A L} {e e' : Bond L}
    (h : Frustrated R (fun i => (s i).1) e e') :
    1 ≤ bondPenalty R a₀ e' s ∨ 1 ≤ bondPenalty R a₀ e' (bondFlip R e s) := by
  obtain ⟨-, ⟨c, h1, h2⟩, h3⟩ := h
  have k1 : kindAt R e s = some c := h1
  have k2 : kindAt R e' s = some c := h2
  have k2' : kindAt R e' (bondFlip R e s) = some c := by rw [kindAt_bondFlip hL, k2]
  rw [bondPenalty_of_some a₀ k2, bondPenalty_of_some a₀ k2', bondFlip_bit hL k1,
    bondFlip_bit hL k1]
  rcases h3 with ⟨hs, ht⟩ | ⟨ht, hs⟩
  · simp only [hs, ht.symm, and_true, Prod.mk.injEq, reduceCtorEq, and_false, or_false, ite_true,
      ite_false]
    cases (s (bondSrc e')).2 (false, c) <;> cases (s (bondTgt e')).2 (true, c) <;> simp
  · simp only [ht, hs.symm, and_true, Prod.mk.injEq, reduceCtorEq, and_false, false_or, ite_true,
      ite_false]
    cases (s (bondSrc e')).2 (false, c) <;> cases (s (bondTgt e')).2 (true, c) <;> simp

end Global

end PhysProof.SpectralGap
