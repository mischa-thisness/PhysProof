import PhysProof.Util.AssertPureKernel

/-! Theorem Hashing Modulo Rewrites — 8-rule R normalizer and canonical hash (arXiv:2611.29603). -/

namespace PhysProof.Metatheory.TheoremIsoHash

inductive SigmaKind where
  | ex
  | and
  deriving DecidableEq, Repr, BEq, Ord

inductive CommOp where
  | or
  | iff
  deriving DecidableEq, Repr, BEq, Ord

inductive PisoTm where
  | bvar (idx : Nat)
  | fvar (name : String)
  | atom (id : Nat)
  | app (fn arg : PisoTm)
  | lam (dom body : PisoTm)
  | forallP (dom body : PisoTm)
  | piT (dom body : PisoTm)
  | sigma (kind : SigmaKind) (dom body : PisoTm)
  | commBin (op : CommOp) (lhs rhs : PisoTm)
  | eqT (ty lhs rhs : PisoTm)
  | top
  | unitIntro
  | pair (ty fst snd : PisoTm)
  | fst (t : PisoTm)
  | snd (t : PisoTm)
  deriving DecidableEq, Repr, BEq

def PisoTm.tag : PisoTm → Nat
  | .bvar _ => 0
  | .fvar _ => 1
  | .atom _ => 2
  | .app _ _ => 3
  | .lam _ _ => 4
  | .forallP _ _ => 5
  | .piT _ _ => 6
  | .sigma _ _ _ => 7
  | .commBin _ _ _ => 8
  | .eqT _ _ _ => 9
  | .top => 10
  | .unitIntro => 11
  | .pair _ _ _ => 12
  | .fst _ => 13
  | .snd _ => 14

def cmpLex (a b : Ordering) : Ordering :=
  match a with
  | .eq => b
  | other => other

def PisoTm.cmp (a b : PisoTm) : Ordering :=
  match compare a.tag b.tag with
  | .lt => .lt
  | .gt => .gt
  | .eq =>
      match a, b with
      | .bvar i, .bvar j => compare i j
      | .fvar s, .fvar t => compare s t
      | .atom i, .atom j => compare i j
      | .app f1 a1, .app f2 a2 => cmpLex (PisoTm.cmp f1 f2) (PisoTm.cmp a1 a2)
      | .lam d1 b1, .lam d2 b2 => cmpLex (PisoTm.cmp d1 d2) (PisoTm.cmp b1 b2)
      | .forallP d1 b1, .forallP d2 b2 => cmpLex (PisoTm.cmp d1 d2) (PisoTm.cmp b1 b2)
      | .piT d1 b1, .piT d2 b2 => cmpLex (PisoTm.cmp d1 d2) (PisoTm.cmp b1 b2)
      | .sigma k1 d1 b1, .sigma k2 d2 b2 =>
          cmpLex (compare k1 k2) (cmpLex (PisoTm.cmp d1 d2) (PisoTm.cmp b1 b2))
      | .commBin o1 l1 r1, .commBin o2 l2 r2 =>
          cmpLex (compare o1 o2) (cmpLex (PisoTm.cmp l1 l2) (PisoTm.cmp r1 r2))
      | .eqT t1 l1 r1, .eqT t2 l2 r2 =>
          cmpLex (PisoTm.cmp t1 t2) (cmpLex (PisoTm.cmp l1 l2) (PisoTm.cmp r1 r2))
      | .top, .top => .eq
      | .unitIntro, .unitIntro => .eq
      | .pair t1 a1 b1, .pair t2 a2 b2 =>
          cmpLex (PisoTm.cmp t1 t2) (cmpLex (PisoTm.cmp a1 a2) (PisoTm.cmp b1 b2))
      | .fst x, .fst y => PisoTm.cmp x y
      | .snd x, .snd y => PisoTm.cmp x y
      | _, _ => .eq

def PisoTm.le (a b : PisoTm) : Bool :=
  PisoTm.cmp a b != .gt

def PisoTm.hasBVar (idx : Nat) : PisoTm → Bool
  | .bvar i => decide (i == idx)
  | .fvar _ => false
  | .atom _ => false
  | .app f a => f.hasBVar idx || a.hasBVar idx
  | .lam d b => d.hasBVar idx || b.hasBVar (idx + 1)
  | .forallP d b => d.hasBVar idx || b.hasBVar (idx + 1)
  | .piT d b => d.hasBVar idx || b.hasBVar (idx + 1)
  | .sigma .ex d b => d.hasBVar idx || b.hasBVar (idx + 1)
  | .sigma .and d b => d.hasBVar idx || b.hasBVar idx
  | .commBin _ l r => l.hasBVar idx || r.hasBVar idx
  | .eqT t l r => t.hasBVar idx || l.hasBVar idx || r.hasBVar idx
  | .top => false
  | .unitIntro => false
  | .pair t a b => t.hasBVar idx || a.hasBVar idx || b.hasBVar idx
  | .fst a => a.hasBVar idx
  | .snd a => a.hasBVar idx

def PisoTm.shiftBVar (cutoff : Nat) (delta : Int) : PisoTm → PisoTm
  | .bvar i =>
      if i ≥ cutoff then
        .bvar (Int.toNat (Int.ofNat i + delta))
      else
        .bvar i
  | .fvar s => .fvar s
  | .atom k => .atom k
  | .app f a => .app (f.shiftBVar cutoff delta) (a.shiftBVar cutoff delta)
  | .lam d b => .lam (d.shiftBVar cutoff delta) (b.shiftBVar (cutoff + 1) delta)
  | .forallP d b => .forallP (d.shiftBVar cutoff delta) (b.shiftBVar (cutoff + 1) delta)
  | .piT d b => .piT (d.shiftBVar cutoff delta) (b.shiftBVar (cutoff + 1) delta)
  | .sigma .ex d b => .sigma .ex (d.shiftBVar cutoff delta) (b.shiftBVar (cutoff + 1) delta)
  | .sigma .and d b => .sigma .and (d.shiftBVar cutoff delta) (b.shiftBVar cutoff delta)
  | .commBin o l r => .commBin o (l.shiftBVar cutoff delta) (r.shiftBVar cutoff delta)
  | .eqT t l r =>
      .eqT (t.shiftBVar cutoff delta) (l.shiftBVar cutoff delta) (r.shiftBVar cutoff delta)
  | .top => .top
  | .unitIntro => .unitIntro
  | .pair t a b =>
      .pair (t.shiftBVar cutoff delta) (a.shiftBVar cutoff delta) (b.shiftBVar cutoff delta)
  | .fst a => .fst (a.shiftBVar cutoff delta)
  | .snd a => .snd (a.shiftBVar cutoff delta)

def insertSorted (x : PisoTm) : List PisoTm → List PisoTm
  | [] => [x]
  | y :: ys => if PisoTm.le x y then x :: y :: ys else y :: insertSorted x ys

def sortTms : List PisoTm → List PisoTm
  | [] => []
  | x :: xs => insertSorted x (sortTms xs)

def flattenAnd : PisoTm → List PisoTm
  | .top => []
  | .sigma .and a b => flattenAnd a ++ flattenAnd b
  | t => [t]

def rebuildAnd : List PisoTm → PisoTm
  | [] => .top
  | [x] => x
  | x :: xs => .sigma .and x (rebuildAnd xs)

def collectNonDepPremises : Nat → PisoTm → List PisoTm × PisoTm
  | 0, t => ([], t)
  | fuel + 1, .forallP d b =>
      if !b.hasBVar 0 then
        let b' := b.shiftBVar 1 (-1)
        let (ps, conc) := collectNonDepPremises fuel b'
        (flattenAnd d ++ ps, conc)
      else
        ([], .forallP d b)
  | _ + 1, t => ([], t)

def splitFirstExistsPremise : List PisoTm → Option (List PisoTm × PisoTm × PisoTm × List PisoTm)
  | [] => none
  | (.sigma .ex d1 d2) :: rest => some ([], d1, d2, rest)
  | p :: rest =>
      match splitFirstExistsPremise rest with
      | some (pre, d1, d2, post) => some (p :: pre, d1, d2, post)
      | none => none

def rebuildNonDepForall (ps : List PisoTm) (conc : PisoTm) : PisoTm :=
  ps.foldr (fun p acc => .forallP p (acc.shiftBVar 0 1)) conc

def pisoNorm : Nat → PisoTm → PisoTm
  | 0, t => t
  | fuel + 1, t =>
      match t with
      | .bvar i => .bvar i
      | .fvar s => .fvar s
      | .atom k => .atom k
      | .top => .top
      | .unitIntro => .unitIntro
      | .app f a => .app (pisoNorm fuel f) (pisoNorm fuel a)
      | .lam d b => .lam (pisoNorm fuel d) (pisoNorm fuel b)
      | .piT d b => .piT (pisoNorm fuel d) (pisoNorm fuel b)
      | .pair ty a b => .pair (pisoNorm fuel ty) (pisoNorm fuel a) (pisoNorm fuel b)
      | .fst a => .fst (pisoNorm fuel a)
      | .snd a => .snd (pisoNorm fuel a)
      | .commBin op l r =>
          let l' := pisoNorm fuel l
          let r' := pisoNorm fuel r
          if PisoTm.le l' r' then .commBin op l' r' else .commBin op r' l'
      | .eqT ty l r =>
          let ty' := pisoNorm fuel ty
          let l' := pisoNorm fuel l
          let r' := pisoNorm fuel r
          if PisoTm.le l' r' then .eqT ty' l' r' else .eqT ty' r' l'
      | .sigma .and a b =>
          let a' := pisoNorm fuel a
          let b' := pisoNorm fuel b
          rebuildAnd (sortTms (flattenAnd a' ++ flattenAnd b'))
      | .sigma .ex d b =>
          let d' := pisoNorm fuel d
          let b' := pisoNorm fuel b
          if d' == .top && !b'.hasBVar 0 then
            b'.shiftBVar 1 (-1)
          else
            .sigma .ex d' b'
      | .forallP d b =>
          let d' := pisoNorm fuel d
          let b' := pisoNorm fuel b
          if b' == .top then
            .top
          else if d' == .top && !b'.hasBVar 0 then
            b'.shiftBVar 1 (-1)
          else
            let (ps, conc) := collectNonDepPremises fuel (.forallP d' b')
            if conc == .top then
              .top
            else if ps.isEmpty then
              .forallP d' b'
            else
              let sortedPs := sortTms (ps.filter (fun p => p != .top))
              match splitFirstExistsPremise sortedPs with
              | some (pre, d1, d2, post) =>
                  let shiftedOthers := (pre ++ post).map (fun p => p.shiftBVar 0 1)
                  let inner := rebuildNonDepForall (d2 :: shiftedOthers) (conc.shiftBVar 0 1)
                  pisoNorm fuel (.forallP d1 inner)
              | none =>
                  match conc with
                  | .forallP dom depBody =>
                      if depBody.hasBVar 0 && !sortedPs.isEmpty then
                        let shiftedPs := sortedPs.map (fun p => p.shiftBVar 0 1)
                        pisoNorm fuel (.forallP dom (rebuildNonDepForall shiftedPs depBody))
                      else
                        rebuildNonDepForall sortedPs conc
                  | _ =>
                      rebuildNonDepForall sortedPs conc

def fnvOffset : UInt64 := 14695981039346656037
def fnvPrime : UInt64 := 1099511628211

def mixU64 (h v : UInt64) : UInt64 :=
  (h ^^^ v) * fnvPrime

def hashStringU64 (s : String) : UInt64 :=
  s.toUTF8.foldl (fun acc b => mixU64 acc b.toUInt64) fnvOffset

def pisoHashRaw : PisoTm → UInt64
  | .bvar i => mixU64 (mixU64 fnvOffset 1) i.toUInt64
  | .fvar s => mixU64 (mixU64 fnvOffset 2) (hashStringU64 s)
  | .atom k => mixU64 (mixU64 fnvOffset 3) k.toUInt64
  | .app f a => mixU64 (mixU64 (mixU64 fnvOffset 4) (pisoHashRaw f)) (pisoHashRaw a)
  | .lam d b => mixU64 (mixU64 (mixU64 fnvOffset 5) (pisoHashRaw d)) (pisoHashRaw b)
  | .forallP d b => mixU64 (mixU64 (mixU64 fnvOffset 6) (pisoHashRaw d)) (pisoHashRaw b)
  | .piT d b => mixU64 (mixU64 (mixU64 fnvOffset 7) (pisoHashRaw d)) (pisoHashRaw b)
  | .sigma .ex d b => mixU64 (mixU64 (mixU64 fnvOffset 8) (pisoHashRaw d)) (pisoHashRaw b)
  | .sigma .and d b => mixU64 (mixU64 (mixU64 fnvOffset 9) (pisoHashRaw d)) (pisoHashRaw b)
  | .commBin .or l r => mixU64 (mixU64 (mixU64 fnvOffset 10) (pisoHashRaw l)) (pisoHashRaw r)
  | .commBin .iff l r => mixU64 (mixU64 (mixU64 fnvOffset 11) (pisoHashRaw l)) (pisoHashRaw r)
  | .eqT ty l r =>
      mixU64 (mixU64 (mixU64 (mixU64 fnvOffset 12) (pisoHashRaw ty))
        (pisoHashRaw l)) (pisoHashRaw r)
  | .top => mixU64 fnvOffset 13
  | .unitIntro => mixU64 fnvOffset 14
  | .pair ty a b =>
      mixU64 (mixU64 (mixU64 (mixU64 fnvOffset 15) (pisoHashRaw ty))
        (pisoHashRaw a)) (pisoHashRaw b)
  | .fst a => mixU64 (mixU64 fnvOffset 16) (pisoHashRaw a)
  | .snd a => mixU64 (mixU64 fnvOffset 17) (pisoHashRaw a)

def pisoHash (t : PisoTm) : UInt64 :=
  pisoHashRaw (pisoNorm 64 t)

theorem pisoHash_of_pisoNorm_eq {t1 t2 : PisoTm} (h : pisoNorm 64 t1 = pisoNorm 64 t2) :
    pisoHash t1 = pisoHash t2 := by
  simp [pisoHash, h]

private theorem cmpLex_swap (a b : Ordering) :
    cmpLex a.swap b.swap = (cmpLex a b).swap := by
  cases a <;> cases b <;> rfl

private theorem cmpLex_eq_eq {a b : Ordering} (h : cmpLex a b = .eq) :
    a = .eq ∧ b = .eq := by
  cases a <;> simp [cmpLex] at h ⊢
  exact h

private theorem sigmaKind_cmp_swap (a b : SigmaKind) :
    compare a b = (compare b a).swap := by
  cases a <;> cases b <;> rfl

private theorem sigmaKind_eq_of_cmp {a b : SigmaKind} (h : compare a b = .eq) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem commOp_cmp_swap (a b : CommOp) :
    compare a b = (compare b a).swap := by
  cases a <;> cases b <;> rfl

private theorem commOp_eq_of_cmp {a b : CommOp} (h : compare a b = .eq) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem PisoTm.cmp_swap : ∀ a b : PisoTm, PisoTm.cmp a b = (PisoTm.cmp b a).swap := by
  intro a
  induction a with
  | bvar i =>
    intro b; unfold PisoTm.cmp
    rw [Std.OrientedCmp.eq_swap (cmp := (compare : Nat → Nat → Ordering))
      (a := (PisoTm.bvar i).tag)]
    cases h : compare b.tag (PisoTm.bvar i).tag
    · rfl
    · have heq : b.tag = 0 := Std.LawfulEqCmp.eq_of_compare h
      cases b <;> simp [PisoTm.tag] at heq
      exact Std.OrientedCmp.eq_swap (cmp := (compare : Nat → Nat → Ordering))
    · rfl
  | fvar s =>
    intro b; unfold PisoTm.cmp
    rw [Std.OrientedCmp.eq_swap (cmp := (compare : Nat → Nat → Ordering))
      (a := (PisoTm.fvar s).tag)]
    cases h : compare b.tag (PisoTm.fvar s).tag
    · rfl
    · have heq : b.tag = 1 := Std.LawfulEqCmp.eq_of_compare h
      cases b <;> simp [PisoTm.tag] at heq
      exact Std.OrientedCmp.eq_swap (cmp := (compare : String → String → Ordering))
    · rfl
  | atom i =>
    intro b; unfold PisoTm.cmp
    rw [Std.OrientedCmp.eq_swap (cmp := (compare : Nat → Nat → Ordering))
      (a := (PisoTm.atom i).tag)]
    cases h : compare b.tag (PisoTm.atom i).tag
    · rfl
    · have heq : b.tag = 2 := Std.LawfulEqCmp.eq_of_compare h
      cases b <;> simp [PisoTm.tag] at heq
      exact Std.OrientedCmp.eq_swap (cmp := (compare : Nat → Nat → Ordering))
    · rfl
  | app f1 a1 ihf iha =>
    intro b; unfold PisoTm.cmp
    rw [Std.OrientedCmp.eq_swap (cmp := (compare : Nat → Nat → Ordering))
      (a := (PisoTm.app f1 a1).tag)]
    cases h : compare b.tag (PisoTm.app f1 a1).tag
    · rfl
    · have heq : b.tag = 3 := Std.LawfulEqCmp.eq_of_compare h
      cases b <;> simp [PisoTm.tag] at heq
      rename_i f2 a2; simp only [Ordering.swap_eq]; rw [ihf f2, iha a2, cmpLex_swap]
    · rfl
  | lam d1 b1 ihd ihb =>
    intro b; unfold PisoTm.cmp
    rw [Std.OrientedCmp.eq_swap (cmp := (compare : Nat → Nat → Ordering))
      (a := (PisoTm.lam d1 b1).tag)]
    cases h : compare b.tag (PisoTm.lam d1 b1).tag
    · rfl
    · have heq : b.tag = 4 := Std.LawfulEqCmp.eq_of_compare h
      cases b <;> simp [PisoTm.tag] at heq
      rename_i d2 b2; simp only [Ordering.swap_eq]; rw [ihd d2, ihb b2, cmpLex_swap]
    · rfl
  | forallP d1 b1 ihd ihb =>
    intro b; unfold PisoTm.cmp
    rw [Std.OrientedCmp.eq_swap (cmp := (compare : Nat → Nat → Ordering))
      (a := (PisoTm.forallP d1 b1).tag)]
    cases h : compare b.tag (PisoTm.forallP d1 b1).tag
    · rfl
    · have heq : b.tag = 5 := Std.LawfulEqCmp.eq_of_compare h
      cases b <;> simp [PisoTm.tag] at heq
      rename_i d2 b2; simp only [Ordering.swap_eq]; rw [ihd d2, ihb b2, cmpLex_swap]
    · rfl
  | piT d1 b1 ihd ihb =>
    intro b; unfold PisoTm.cmp
    rw [Std.OrientedCmp.eq_swap (cmp := (compare : Nat → Nat → Ordering))
      (a := (PisoTm.piT d1 b1).tag)]
    cases h : compare b.tag (PisoTm.piT d1 b1).tag
    · rfl
    · have heq : b.tag = 6 := Std.LawfulEqCmp.eq_of_compare h
      cases b <;> simp [PisoTm.tag] at heq
      rename_i d2 b2; simp only [Ordering.swap_eq]; rw [ihd d2, ihb b2, cmpLex_swap]
    · rfl
  | sigma k1 d1 b1 ihd ihb =>
    intro b; unfold PisoTm.cmp
    rw [Std.OrientedCmp.eq_swap (cmp := (compare : Nat → Nat → Ordering))
      (a := (PisoTm.sigma k1 d1 b1).tag)]
    cases h : compare b.tag (PisoTm.sigma k1 d1 b1).tag
    · rfl
    · have heq : b.tag = 7 := Std.LawfulEqCmp.eq_of_compare h
      cases b <;> simp [PisoTm.tag] at heq
      rename_i k2 d2 b2; simp only [Ordering.swap_eq]
      rw [sigmaKind_cmp_swap k1 k2, ihd d2, ihb b2, cmpLex_swap, cmpLex_swap]
    · rfl
  | commBin o1 l1 r1 ihl ihr =>
    intro b; unfold PisoTm.cmp
    rw [Std.OrientedCmp.eq_swap (cmp := (compare : Nat → Nat → Ordering))
      (a := (PisoTm.commBin o1 l1 r1).tag)]
    cases h : compare b.tag (PisoTm.commBin o1 l1 r1).tag
    · rfl
    · have heq : b.tag = 8 := Std.LawfulEqCmp.eq_of_compare h
      cases b <;> simp [PisoTm.tag] at heq
      rename_i o2 l2 r2; simp only [Ordering.swap_eq]
      rw [commOp_cmp_swap o1 o2, ihl l2, ihr r2, cmpLex_swap, cmpLex_swap]
    · rfl
  | eqT t1 l1 r1 iht ihl ihr =>
    intro b; unfold PisoTm.cmp
    rw [Std.OrientedCmp.eq_swap (cmp := (compare : Nat → Nat → Ordering))
      (a := (PisoTm.eqT t1 l1 r1).tag)]
    cases h : compare b.tag (PisoTm.eqT t1 l1 r1).tag
    · rfl
    · have heq : b.tag = 9 := Std.LawfulEqCmp.eq_of_compare h
      cases b <;> simp [PisoTm.tag] at heq
      rename_i t2 l2 r2; simp only [Ordering.swap_eq]
      rw [iht t2, ihl l2, ihr r2, cmpLex_swap, cmpLex_swap]
    · rfl
  | top =>
    intro b; unfold PisoTm.cmp
    rw [Std.OrientedCmp.eq_swap (cmp := (compare : Nat → Nat → Ordering)) (a := PisoTm.top.tag)]
    cases h : compare b.tag PisoTm.top.tag
    · rfl
    · have heq : b.tag = 10 := Std.LawfulEqCmp.eq_of_compare h
      cases b <;> simp [PisoTm.tag] at heq
      rfl
    · rfl
  | unitIntro =>
    intro b; unfold PisoTm.cmp
    rw [Std.OrientedCmp.eq_swap (cmp := (compare : Nat → Nat → Ordering))
      (a := PisoTm.unitIntro.tag)]
    cases h : compare b.tag PisoTm.unitIntro.tag
    · rfl
    · have heq : b.tag = 11 := Std.LawfulEqCmp.eq_of_compare h
      cases b <;> simp [PisoTm.tag] at heq
      rfl
    · rfl
  | pair t1 a1 b1 iht iha ihb =>
    intro b; unfold PisoTm.cmp
    rw [Std.OrientedCmp.eq_swap (cmp := (compare : Nat → Nat → Ordering))
      (a := (PisoTm.pair t1 a1 b1).tag)]
    cases h : compare b.tag (PisoTm.pair t1 a1 b1).tag
    · rfl
    · have heq : b.tag = 12 := Std.LawfulEqCmp.eq_of_compare h
      cases b <;> simp [PisoTm.tag] at heq
      rename_i t2 a2 b2; simp only [Ordering.swap_eq]
      rw [iht t2, iha a2, ihb b2, cmpLex_swap, cmpLex_swap]
    · rfl
  | fst x ihx =>
    intro b; unfold PisoTm.cmp
    rw [Std.OrientedCmp.eq_swap (cmp := (compare : Nat → Nat → Ordering))
      (a := (PisoTm.fst x).tag)]
    cases h : compare b.tag (PisoTm.fst x).tag
    · rfl
    · have heq : b.tag = 13 := Std.LawfulEqCmp.eq_of_compare h
      cases b <;> simp [PisoTm.tag] at heq
      rename_i y; simp only [Ordering.swap_eq]; exact ihx y
    · rfl
  | snd x ihx =>
    intro b; unfold PisoTm.cmp
    rw [Std.OrientedCmp.eq_swap (cmp := (compare : Nat → Nat → Ordering))
      (a := (PisoTm.snd x).tag)]
    cases h : compare b.tag (PisoTm.snd x).tag
    · rfl
    · have heq : b.tag = 14 := Std.LawfulEqCmp.eq_of_compare h
      cases b <;> simp [PisoTm.tag] at heq
      rename_i y; simp only [Ordering.swap_eq]; exact ihx y
    · rfl

private theorem PisoTm.eq_of_cmp_eq : ∀ a b : PisoTm, PisoTm.cmp a b = .eq → a = b := by
  intro a
  induction a with
  | bvar i =>
    intro b h; unfold PisoTm.cmp at h
    cases ht : compare (PisoTm.bvar i).tag b.tag <;> rw [ht] at h <;> try cases h
    have heq : 0 = b.tag := Std.LawfulEqCmp.eq_of_compare ht
    cases b <;> simp [PisoTm.tag] at heq
    dsimp only at h
    exact congrArg PisoTm.bvar (Std.LawfulEqCmp.eq_of_compare h)
  | fvar s =>
    intro b h; unfold PisoTm.cmp at h
    cases ht : compare (PisoTm.fvar s).tag b.tag <;> rw [ht] at h <;> try cases h
    have heq : 1 = b.tag := Std.LawfulEqCmp.eq_of_compare ht
    cases b <;> simp [PisoTm.tag] at heq
    dsimp only at h
    exact congrArg PisoTm.fvar (Std.LawfulEqCmp.eq_of_compare h)
  | atom i =>
    intro b h; unfold PisoTm.cmp at h
    cases ht : compare (PisoTm.atom i).tag b.tag <;> rw [ht] at h <;> try cases h
    have heq : 2 = b.tag := Std.LawfulEqCmp.eq_of_compare ht
    cases b <;> simp [PisoTm.tag] at heq
    dsimp only at h
    exact congrArg PisoTm.atom (Std.LawfulEqCmp.eq_of_compare h)
  | app f1 a1 ihf iha =>
    intro b h; unfold PisoTm.cmp at h
    cases ht : compare (PisoTm.app f1 a1).tag b.tag <;> rw [ht] at h <;> try cases h
    have heq : 3 = b.tag := Std.LawfulEqCmp.eq_of_compare ht
    cases b <;> simp [PisoTm.tag] at heq
    rename_i f2 a2; obtain ⟨h1, h2⟩ := cmpLex_eq_eq h
    rw [ihf f2 h1, iha a2 h2]
  | lam d1 b1 ihd ihb =>
    intro b h; unfold PisoTm.cmp at h
    cases ht : compare (PisoTm.lam d1 b1).tag b.tag <;> rw [ht] at h <;> try cases h
    have heq : 4 = b.tag := Std.LawfulEqCmp.eq_of_compare ht
    cases b <;> simp [PisoTm.tag] at heq
    rename_i d2 b2; obtain ⟨h1, h2⟩ := cmpLex_eq_eq h
    rw [ihd d2 h1, ihb b2 h2]
  | forallP d1 b1 ihd ihb =>
    intro b h; unfold PisoTm.cmp at h
    cases ht : compare (PisoTm.forallP d1 b1).tag b.tag <;> rw [ht] at h <;> try cases h
    have heq : 5 = b.tag := Std.LawfulEqCmp.eq_of_compare ht
    cases b <;> simp [PisoTm.tag] at heq
    rename_i d2 b2; obtain ⟨h1, h2⟩ := cmpLex_eq_eq h
    rw [ihd d2 h1, ihb b2 h2]
  | piT d1 b1 ihd ihb =>
    intro b h; unfold PisoTm.cmp at h
    cases ht : compare (PisoTm.piT d1 b1).tag b.tag <;> rw [ht] at h <;> try cases h
    have heq : 6 = b.tag := Std.LawfulEqCmp.eq_of_compare ht
    cases b <;> simp [PisoTm.tag] at heq
    rename_i d2 b2; obtain ⟨h1, h2⟩ := cmpLex_eq_eq h
    rw [ihd d2 h1, ihb b2 h2]
  | sigma k1 d1 b1 ihd ihb =>
    intro b h; unfold PisoTm.cmp at h
    cases ht : compare (PisoTm.sigma k1 d1 b1).tag b.tag <;> rw [ht] at h <;> try cases h
    have heq : 7 = b.tag := Std.LawfulEqCmp.eq_of_compare ht
    cases b <;> simp [PisoTm.tag] at heq
    rename_i k2 d2 b2
    obtain ⟨hk, hdb⟩ := cmpLex_eq_eq h; obtain ⟨hd, hb⟩ := cmpLex_eq_eq hdb
    rw [sigmaKind_eq_of_cmp hk, ihd d2 hd, ihb b2 hb]
  | commBin o1 l1 r1 ihl ihr =>
    intro b h; unfold PisoTm.cmp at h
    cases ht : compare (PisoTm.commBin o1 l1 r1).tag b.tag <;> rw [ht] at h <;> try cases h
    have heq : 8 = b.tag := Std.LawfulEqCmp.eq_of_compare ht
    cases b <;> simp [PisoTm.tag] at heq
    rename_i o2 l2 r2
    obtain ⟨ho, hlr⟩ := cmpLex_eq_eq h; obtain ⟨hl, hr⟩ := cmpLex_eq_eq hlr
    rw [commOp_eq_of_cmp ho, ihl l2 hl, ihr r2 hr]
  | eqT t1 l1 r1 iht ihl ihr =>
    intro b h; unfold PisoTm.cmp at h
    cases ht : compare (PisoTm.eqT t1 l1 r1).tag b.tag <;> rw [ht] at h <;> try cases h
    have heq : 9 = b.tag := Std.LawfulEqCmp.eq_of_compare ht
    cases b <;> simp [PisoTm.tag] at heq
    rename_i t2 l2 r2; obtain ⟨h1, h23⟩ := cmpLex_eq_eq h; obtain ⟨h2, h3⟩ := cmpLex_eq_eq h23
    rw [iht t2 h1, ihl l2 h2, ihr r2 h3]
  | top =>
    intro b h; unfold PisoTm.cmp at h
    cases ht : compare PisoTm.top.tag b.tag <;> rw [ht] at h <;> try cases h
    have heq : 10 = b.tag := Std.LawfulEqCmp.eq_of_compare ht
    cases b <;> simp [PisoTm.tag] at heq
    rfl
  | unitIntro =>
    intro b h; unfold PisoTm.cmp at h
    cases ht : compare PisoTm.unitIntro.tag b.tag <;> rw [ht] at h <;> try cases h
    have heq : 11 = b.tag := Std.LawfulEqCmp.eq_of_compare ht
    cases b <;> simp [PisoTm.tag] at heq
    rfl
  | pair t1 a1 b1 iht iha ihb =>
    intro b h; unfold PisoTm.cmp at h
    cases ht : compare (PisoTm.pair t1 a1 b1).tag b.tag <;> rw [ht] at h <;> try cases h
    have heq : 12 = b.tag := Std.LawfulEqCmp.eq_of_compare ht
    cases b <;> simp [PisoTm.tag] at heq
    rename_i t2 a2 b2; obtain ⟨h1, h23⟩ := cmpLex_eq_eq h; obtain ⟨h2, h3⟩ := cmpLex_eq_eq h23
    rw [iht t2 h1, iha a2 h2, ihb b2 h3]
  | fst x ihx =>
    intro b h; unfold PisoTm.cmp at h
    cases ht : compare (PisoTm.fst x).tag b.tag <;> rw [ht] at h <;> try cases h
    have heq : 13 = b.tag := Std.LawfulEqCmp.eq_of_compare ht
    cases b <;> simp [PisoTm.tag] at heq
    rename_i y; rw [ihx y h]
  | snd x ihx =>
    intro b h; unfold PisoTm.cmp at h
    cases ht : compare (PisoTm.snd x).tag b.tag <;> rw [ht] at h <;> try cases h
    have heq : 14 = b.tag := Std.LawfulEqCmp.eq_of_compare ht
    cases b <;> simp [PisoTm.tag] at heq
    rename_i y; rw [ihx y h]

theorem pisoNorm_commBin_comm (fuel : Nat) (op : CommOp) (a b : PisoTm) :
    pisoNorm (fuel + 1) (.commBin op a b) = pisoNorm (fuel + 1) (.commBin op b a) := by
  simp only [pisoNorm]
  generalize pisoNorm fuel a = a'
  generalize pisoNorm fuel b = b'
  have hsw := PisoTm.cmp_swap a' b'
  cases h : PisoTm.cmp b' a'
  · simp [PisoTm.le, hsw, h]
  · have heq := PisoTm.eq_of_cmp_eq b' a' h
    subst heq
    rfl
  · simp [PisoTm.le, hsw, h]

theorem pisoHash_commBin_comm (op : CommOp) (a b : PisoTm) :
    pisoHash (.commBin op a b) = pisoHash (.commBin op b a) :=
  pisoHash_of_pisoNorm_eq (pisoNorm_commBin_comm 63 op a b)

theorem pisoNorm_eq_symm (fuel : Nat) (ty a b : PisoTm) :
    pisoNorm (fuel + 1) (.eqT ty a b) = pisoNorm (fuel + 1) (.eqT ty b a) := by
  simp only [pisoNorm]
  generalize pisoNorm fuel a = a'
  generalize pisoNorm fuel b = b'
  have hsw := PisoTm.cmp_swap a' b'
  cases h : PisoTm.cmp b' a'
  · simp [PisoTm.le, hsw, h]
  · have heq := PisoTm.eq_of_cmp_eq b' a' h
    subst heq
    rfl
  · simp [PisoTm.le, hsw, h]

theorem pisoHash_eq_symm (ty a b : PisoTm) :
    pisoHash (.eqT ty a b) = pisoHash (.eqT ty b a) :=
  pisoHash_of_pisoNorm_eq (pisoNorm_eq_symm 63 ty a b)

theorem pisoNorm_and_comm_witness :
    pisoHash (.sigma .and (.atom 1) (.atom 2)) = pisoHash (.sigma .and (.atom 2) (.atom 1)) := by
  decide

theorem pisoNorm_or_comm_witness :
    pisoHash (.commBin .or (.atom 1) (.atom 2)) = pisoHash (.commBin .or (.atom 2) (.atom 1)) := by
  decide

theorem pisoNorm_iff_comm_witness :
    pisoHash (.commBin .iff (.atom 1) (.atom 2)) =
      pisoHash (.commBin .iff (.atom 2) (.atom 1)) := by
  decide

theorem pisoNorm_eq_symm_witness :
    pisoHash (.eqT (.atom 0) (.atom 1) (.atom 2)) =
      pisoHash (.eqT (.atom 0) (.atom 2) (.atom 1)) := by
  decide

theorem pisoNorm_curry_uncurry_witness :
    pisoHash (.forallP (.sigma .and (.atom 1) (.atom 2)) (.atom 3)) =
    pisoHash (.forallP (.atom 1) (.forallP (.atom 2) (.atom 3))) := by
  decide

theorem pisoNorm_binder_perm_witness :
    pisoHash (.forallP (.atom 1) (.forallP (.atom 2) (.atom 3))) =
    pisoHash (.forallP (.atom 2) (.forallP (.atom 1) (.atom 3))) := by
  decide

theorem pisoNorm_under_outer_binder_witness :
    pisoHash (.forallP (.atom 0)
      (.forallP (.app (.atom 1) (.bvar 0))
        (.forallP (.app (.atom 2) (.bvar 1)) (.app (.atom 3) (.bvar 2))))) =
    pisoHash (.forallP (.atom 0)
      (.forallP (.app (.atom 2) (.bvar 0))
        (.forallP (.app (.atom 1) (.bvar 1)) (.app (.atom 3) (.bvar 2))))) := by
  decide

theorem pisoNorm_true_erase_witness :
    pisoHash (.forallP .top (.atom 7)) = pisoHash (.atom 7) ∧
    pisoHash (.sigma .and (.atom 7) .top) = pisoHash (.atom 7) ∧
    pisoHash (.forallP (.atom 7) .top) = pisoHash .top := by
  decide

theorem pisoHash_imp_noncomm_ne_control :
    pisoHash (.forallP (.atom 1) (.atom 2)) ≠ pisoHash (.forallP (.atom 2) (.atom 1)) := by
  decide

theorem pisoHash_imp_vs_and_ne_control :
    pisoHash (.forallP (.atom 1) (.atom 2)) ≠ pisoHash (.sigma .and (.atom 1) (.atom 2)) := by
  decide

theorem pisoNorm_nonhead_ex_premise_witness :
    let exAB : PisoTm := .sigma .ex (.atom 10) (.app (.atom 11) (.bvar 0))
    let p : PisoTm := .atom 12
    let q : PisoTm := .atom 13
    let exZ : PisoTm :=
      .sigma .ex (.app (.atom 10) (.bvar 0)) (.app (.app (.atom 11) (.bvar 1)) (.bvar 0))
    let pz : PisoTm := .app (.atom 12) (.bvar 0)
    let qz : PisoTm := .app (.atom 13) (.bvar 0)
    let form1 : PisoTm :=
      .forallP (.atom 9) (.forallP exZ (.forallP (pz.shiftBVar 0 1) (qz.shiftBVar 0 2)))
    let form2 : PisoTm :=
      .forallP (.atom 9) (.forallP pz (.forallP (exZ.shiftBVar 0 1) (qz.shiftBVar 0 2)))
    let form3 : PisoTm :=
      .forallP (.atom 9) (.forallP (.sigma .and pz exZ) (qz.shiftBVar 0 1))
    pisoHash (.forallP exAB (.forallP p q)) = pisoHash (.forallP p (.forallP exAB q)) ∧
    pisoHash (.forallP (.sigma .and p exAB) q) = pisoHash (.forallP exAB (.forallP p q)) ∧
    pisoHash form1 = pisoHash form2 ∧
    pisoHash form3 = pisoHash form1 := by
  decide

assert_pure_kernel pisoHash_of_pisoNorm_eq
assert_pure_kernel pisoNorm_commBin_comm
assert_pure_kernel pisoHash_commBin_comm
assert_pure_kernel pisoNorm_eq_symm
assert_pure_kernel pisoHash_eq_symm
assert_pure_kernel pisoNorm_and_comm_witness
assert_pure_kernel pisoNorm_or_comm_witness
assert_pure_kernel pisoNorm_iff_comm_witness
assert_pure_kernel pisoNorm_eq_symm_witness
assert_pure_kernel pisoNorm_curry_uncurry_witness
assert_pure_kernel pisoNorm_binder_perm_witness
assert_pure_kernel pisoNorm_under_outer_binder_witness
assert_pure_kernel pisoNorm_true_erase_witness
assert_pure_kernel pisoHash_imp_noncomm_ne_control
assert_pure_kernel pisoHash_imp_vs_and_ne_control
assert_pure_kernel pisoNorm_nonhead_ex_premise_witness

end PhysProof.Metatheory.TheoremIsoHash
