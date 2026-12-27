import PhysProof.Linter
import PhysProof.ThirdParty.DeepMind.Lean4Lean.Syntax
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! Verified universe-level comparison — An executable test for equality of universe levels by zero/successor case splits on parameters, proved sound for semantic equivalence. -/

namespace PhysProof.Metatheory.VerifiedInference

open PhysProof.ThirdParty.DeepMind.Lean4Lean

def wfLevel (n : Nat) : VLevel → Bool
  | .zero => true
  | .succ l => wfLevel n l
  | .max a b => wfLevel n a && wfLevel n b
  | .imax a b => wfLevel n a && wfLevel n b
  | .param i => decide (i < n)

theorem wfLevel_iff (n : Nat) (l : VLevel) : wfLevel n l = true ↔ l.WF n := by
  induction l with
  | zero => simp [wfLevel]
  | succ l ih => simpa [wfLevel] using ih
  | max a b iha ihb => simp [wfLevel, VLevel.wf_max_iff, iha, ihb]
  | imax a b iha ihb => simp [wfLevel, VLevel.wf_imax_iff, iha, ihb]
  | param i => simp [wfLevel]

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure LevelNF where
  base : Nat
  atoms : List (Nat × Nat)

def atomsVal (v : Nat → Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | p :: ps => Nat.max (v p.1 + p.2) (atomsVal v ps)

def LevelNF.val (v : Nat → Nat) (f : LevelNF) : Nat :=
  Nat.max f.base (atomsVal v f.atoms)

theorem atomsVal_append (v : Nat → Nat) (xs ys : List (Nat × Nat)) :
    atomsVal v (xs ++ ys) = Nat.max (atomsVal v xs) (atomsVal v ys) := by
  induction xs with
  | nil => simp [atomsVal]
  | cons x xs ih =>
    simp only [List.cons_append, atomsVal, ih]
    exact (Nat.max_assoc _ _ _).symm

theorem atomsVal_succ (v : Nat → Nat) (b : Nat) (xs : List (Nat × Nat)) :
    Nat.max (b + 1) (atomsVal v (xs.map fun p => (p.1, p.2 + 1))) =
      Nat.max b (atomsVal v xs) + 1 := by
  induction xs with
  | nil => simp [atomsVal]
  | cons x xs ih =>
    simp only [List.map_cons, atomsVal, Nat.max_def] at ih ⊢
    split at ih <;> split at ih <;> (repeat' split) <;> omega

theorem le_atomsVal {v : Nat → Nat} {xs : List (Nat × Nat)} {p : Nat × Nat} (h : p ∈ xs) :
    v p.1 + p.2 ≤ atomsVal v xs := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with h | h
    · subst h
      exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

def LevelNF.join (f g : LevelNF) : LevelNF :=
  ⟨Nat.max f.base g.base, f.atoms ++ g.atoms⟩

theorem LevelNF.val_join (v : Nat → Nat) (f g : LevelNF) :
    (f.join g).val v = Nat.max (f.val v) (g.val v) := by
  simp only [LevelNF.join, LevelNF.val, atomsVal_append, Nat.max_def]
  (repeat' split) <;> omega

def LevelNF.positive (f : LevelNF) : Bool :=
  decide (0 < f.base) || f.atoms.any fun p => decide (0 < p.2)

theorem LevelNF.val_pos {f : LevelNF} (h : f.positive = true) (v : Nat → Nat) : 0 < f.val v := by
  simp only [LevelNF.positive, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  rcases h with h | ⟨p, hp, hpos⟩
  · exact Nat.lt_of_lt_of_le h (Nat.le_max_left _ _)
  · have h1 := le_atomsVal (v := v) hp
    exact Nat.lt_of_lt_of_le (by omega) (Nat.le_trans h1 (Nat.le_max_right _ _))

def levelNF : VLevel → Option LevelNF
  | .zero => some ⟨0, []⟩
  | .succ l => (levelNF l).map fun f => ⟨f.base + 1, f.atoms.map fun p => (p.1, p.2 + 1)⟩
  | .max a b => (levelNF a).bind fun f => (levelNF b).map fun g => f.join g
  | .imax a b => (levelNF b).bind fun g =>
      if g.base = 0 ∧ g.atoms = [] then some ⟨0, []⟩
      else if g.positive then (levelNF a).map fun f => f.join g
      else none
  | .param i => some ⟨0, [(i, 0)]⟩

theorem levelNF_sound (v : Nat → Nat) (l : VLevel) :
    ∀ f, levelNF l = some f → f.val v = l.eval v := by
  induction l with
  | zero =>
    intro f h
    cases h
    rfl
  | succ l ih =>
    intro f h
    simp only [levelNF, Option.map_eq_some_iff] at h
    obtain ⟨g, hg, rfl⟩ := h
    rw [VLevel.eval_succ, ← ih g hg]
    exact atomsVal_succ v g.base g.atoms
  | max a b iha ihb =>
    intro f h
    simp only [levelNF, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨fa, ha, fb, hb, rfl⟩ := h
    rw [VLevel.eval_max, ← iha fa ha, ← ihb fb hb, LevelNF.val_join]
  | imax a b iha ihb =>
    intro f h
    simp only [levelNF, Option.bind_eq_some_iff] at h
    obtain ⟨g, hg, h⟩ := h
    have hb := ihb g hg
    split at h
    · rename_i hz
      cases h
      have h0 : b.eval v = 0 := by
        rw [← hb, LevelNF.val, hz.1, hz.2]
        rfl
      rw [VLevel.eval_imax, h0]
      rfl
    · split at h
      · rename_i hp
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨fa, ha, rfl⟩ := h
        have hpos := LevelNF.val_pos hp v
        have hne : ¬ b.eval v = 0 := by omega
        rw [VLevel.eval_imax, VLevel.natIMax, ite_eq_right hne, ← iha fa ha, ← hb, LevelNF.val_join]
      · cases h
  | param i =>
    intro f h
    cases h
    simp [LevelNF.val, atomsVal]

def LevelNF.leB (f g : LevelNF) : Bool :=
  (decide (f.base ≤ g.base) || g.atoms.any fun q => decide (f.base ≤ q.2)) &&
    f.atoms.all fun p => g.atoms.any fun q => decide (p.1 = q.1) && decide (p.2 ≤ q.2)

theorem atomsVal_le {v : Nat → Nat} {xs : List (Nat × Nat)} {m : Nat}
    (h : ∀ p ∈ xs, v p.1 + p.2 ≤ m) : atomsVal v xs ≤ m := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    exact Nat.max_le.mpr ⟨h x List.mem_cons_self,
      ih fun p hp => h p (List.mem_cons_of_mem _ hp)⟩

theorem LevelNF.leB_sound {f g : LevelNF} (h : f.leB g = true) (v : Nat → Nat) :
    f.val v ≤ g.val v := by
  simp only [LevelNF.leB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.all_eq_true] at h
  obtain ⟨hb, ha⟩ := h
  refine Nat.max_le.mpr ⟨?_, atomsVal_le fun p hp => ?_⟩
  · rcases hb with hb | ⟨q, hq, hle⟩
    · exact Nat.le_trans hb (Nat.le_max_left _ _)
    · have h1 := le_atomsVal (v := v) hq
      exact Nat.le_trans (by omega) (Nat.le_trans h1 (Nat.le_max_right _ _))
  · obtain ⟨q, hq, heq, hle⟩ := ha p hp
    have h1 := le_atomsVal (v := v) hq
    rw [← heq] at h1
    exact Nat.le_trans (by omega) (Nat.le_trans h1 (Nat.le_max_right _ _))

def substLevel (k : Nat) (r : VLevel) : VLevel → VLevel
  | .zero => .zero
  | .succ l => .succ (substLevel k r l)
  | .max a b => .max (substLevel k r a) (substLevel k r b)
  | .imax a b => .imax (substLevel k r a) (substLevel k r b)
  | .param i => if i = k then r else .param i

theorem eval_substLevel (k : Nat) (r : VLevel) (v w : Nat → Nat) (l : VLevel)
    (hk : r.eval w = v k) (ho : ∀ i, i ≠ k → w i = v i) :
    (substLevel k r l).eval w = l.eval v := by
  induction l with
  | zero => rfl
  | succ l ih => simp only [substLevel, VLevel.eval_succ, ih]
  | max a b iha ihb => simp only [substLevel, VLevel.eval_max, iha, ihb]
  | imax a b iha ihb => simp only [substLevel, VLevel.eval_imax, iha, ihb]
  | param i =>
    simp only [substLevel]
    split
    · rename_i h
      rw [hk, h, VLevel.eval_param]
    · rename_i h
      exact ho i h

def levelEqNF (a b : VLevel) : Bool :=
  match levelNF a, levelNF b with
  | some f, some g => f.leB g && g.leB f
  | _, _ => false

theorem levelEqNF_sound {a b : VLevel} (h : levelEqNF a b = true) : a.Equiv b := by
  intro v
  unfold levelEqNF at h
  split at h
  · rename_i f g hf hg
    simp only [Bool.and_eq_true] at h
    rw [← levelNF_sound v a f hf, ← levelNF_sound v b g hg]
    exact Nat.le_antisymm (LevelNF.leB_sound h.1 v) (LevelNF.leB_sound h.2 v)
  · cases h

def levelEqSplit : Nat → VLevel → VLevel → Bool
  | 0, a, b => levelEqNF a b
  | k + 1, a, b =>
    levelEqSplit k (substLevel k .zero a) (substLevel k .zero b) &&
      levelEqSplit k (substLevel k (.succ (.param k)) a) (substLevel k (.succ (.param k)) b)

theorem levelEqSplit_sound (n : Nat) :
    ∀ a b : VLevel, levelEqSplit n a b = true → a.Equiv b := by
  induction n with
  | zero => exact fun a b h => levelEqNF_sound h
  | succ k ih =>
    intro a b h v
    simp only [levelEqSplit, Bool.and_eq_true] at h
    cases hv : v k with
    | zero =>
      have h1 := ih _ _ h.1 v
      rwa [eval_substLevel k .zero v v a hv.symm fun _ _ => rfl,
        eval_substLevel k .zero v v b hv.symm fun _ _ => rfl] at h1
    | succ j =>
      let w : Nat → Nat := fun i => if i = k then j else v i
      have hw : (VLevel.succ (.param k)).eval w = v k := by
        simp [w, hv]
      have ho : ∀ i, i ≠ k → w i = v i := fun i hi => ite_eq_right hi
      have h2 := ih _ _ h.2 w
      rwa [eval_substLevel k _ v w a hw ho, eval_substLevel k _ v w b hw ho] at h2

def levelEq (n : Nat) (a b : VLevel) : Bool :=
  decide (a = b) || levelEqSplit n a b

theorem levelEq_sound {n : Nat} {a b : VLevel} (h : levelEq n a b = true) : a.Equiv b := by
  simp only [levelEq, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · subst h
    exact .refl a
  · exact levelEqSplit_sound n a b h

theorem levelEq_accepts_imax_self :
    levelEq 1 (.imax (.param 0) (.param 0)) (.param 0) = true := by decide

theorem levelEq_accepts_max_comm :
    levelEq 2 (.max (.param 0) (.param 1)) (.max (.param 1) (.param 0)) = true := by decide

theorem levelEq_accepts_succ_max :
    levelEq 2 (.succ (.imax (.param 0) (.param 1)))
      (.max (.succ (.param 1)) (.succ (.imax (.param 0) (.param 1)))) = true := by decide

theorem levelEq_rejects_distinct_params :
    levelEq 2 (.param 0) (.param 1) = false := by decide

theorem levelEq_rejects_imax_as_max :
    levelEq 2 (.imax (.param 0) (.param 1)) (.max (.param 0) (.param 1)) = false := by decide

assert_no_sorry levelEq_sound
assert_pure_kernel levelEq_sound

end PhysProof.Metatheory.VerifiedInference
