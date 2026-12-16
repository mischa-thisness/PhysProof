import PhysProof.Util.AssertPureKernel
import PhysProof.Util.ZeroAxiomKit

/-! Clean-Room Cell-Probe Micro-Kernel — Pure CIC_0 tree reduction and d=1 lower bounds. -/

namespace PhysProof.Complexity.CellProbeCleanRoom0

open PhysProof.ZeroAxiomKit

private theorem nat_le_antisymm {a : Nat} : ∀ {b : Nat}, a ≤ b → b ≤ a → a = b := by
  induction a with
  | zero =>
    intro b _ h2
    cases b with
    | zero => rfl
    | succ _ => exact False.elim (Nat.not_lt_zero _ h2)
  | succ a' ih =>
    intro b h1 h2
    cases b with
    | zero => exact False.elim (Nat.not_lt_zero _ h1)
    | succ b' =>
      exact congrArg Nat.succ
        (ih (Nat.le_of_succ_le_succ h1) (Nat.le_of_succ_le_succ h2))

private theorem nat_not_succ_le_self {n : Nat} : ¬ (n + 1 ≤ n) := by
  induction n with
  | zero => intro h; exact Nat.not_lt_zero 0 h
  | succ _ ih => intro h; exact ih (Nat.le_of_succ_le_succ h)

private theorem nat_lt_of_le_of_ne {a b : Nat} (hle : a ≤ b) (hne : a ≠ b) : a < b :=
  match Nat.lt_or_ge a b with
  | .inl hlt => hlt
  | .inr hge => False.elim (hne (nat_le_antisymm hle hge))

private theorem nat_ble_true_le {a : Nat} : ∀ {b : Nat}, Nat.ble a b = true → a ≤ b := by
  induction a with
  | zero => intro b _; exact Nat.zero_le b
  | succ a' ih =>
    intro b h
    cases b with
    | zero => cases h
    | succ b' => exact Nat.succ_le_succ (ih h)

private theorem nat_ble_false_gt {a : Nat} : ∀ {b : Nat}, Nat.ble a b = false → b < a := by
  induction a with
  | zero => intro _ h; cases h
  | succ a' ih =>
    intro b h
    cases b with
    | zero => exact Nat.succ_pos a'
    | succ b' => exact Nat.succ_le_succ (ih h)

private theorem nat_add_le_add_left {a b : Nat} (c : Nat) (h : a ≤ b) : c + a ≤ c + b := by
  induction c with
  | zero => rw [Nat.zero_add, Nat.zero_add]; exact h
  | succ c' ih =>
    rw [Nat.succ_add, Nat.succ_add]
    exact Nat.succ_le_succ ih

private theorem nat_add_le_add_right {a b : Nat} (h : a ≤ b) (c : Nat) : a + c ≤ b + c := by
  rw [Nat.add_comm a c, Nat.add_comm b c]
  exact nat_add_le_add_left c h

private theorem nat_add_le_add {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Nat.le_trans (nat_add_le_add_right h1 c) (nat_add_le_add_left b h2)

private theorem nat_eq_of_pred_eq {a b : Nat} (ha : 0 < a) (hb : 0 < b) (h : a - 1 = b - 1) :
    a = b := by
  cases a with
  | zero => exact False.elim (Nat.not_lt_zero 0 ha)
  | succ a' =>
    cases b with
    | zero => exact False.elim (Nat.not_lt_zero 0 hb)
    | succ b' => exact congrArg Nat.succ h

private theorem fin_mk_eq {n : Nat} {a b : Fin n} (h : a.val = b.val) : a = b := by
  cases a with
  | mk va ha =>
    cases b with
    | mk vb hb =>
      cases h
      rfl

private theorem fin_val_ne_of_ne {n : Nat} {a b : Fin n} (h : a ≠ b) : a.val ≠ b.val :=
  fun hv => h (fin_mk_eq hv)

private theorem fin_ne_of_val_ne {n : Nat} {a b : Fin n} (h : a.val ≠ b.val) : a ≠ b :=
  fun heq => h (congrArg Fin.val heq)

private theorem finEq_false_of_ne {n : Nat} {a b : Fin n} (h : a ≠ b) : finEq a b = false := by
  cases hb : finEq a b with
  | false => rfl
  | true => exact False.elim (h ((finEq_iff_eq a b).mp hb))

private theorem ne_of_finEq_false {n : Nat} {a b : Fin n} (h : finEq a b = false) : a ≠ b := by
  intro heq
  have ht := (finEq_iff_eq a b).mpr heq
  rw [h] at ht
  cases ht

private theorem false_ne_true0 (h : false = true) : False :=
  Eq.rec (motive := fun b _ => Bool.rec (motive := fun _ => Prop) False True b) trivial h.symm

private theorem some_ne_none0 {α : Type} {x : α} (h : some x = none) : False :=
  Eq.rec (motive := fun o _ => Option.rec (motive := fun _ => Prop) False (fun _ => True) o) trivial h

noncomputable def natEq0 : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool)
    (Nat.rec (motive := fun _ => Bool) true (fun _ _ => false))
    (fun _ ih => Nat.rec (motive := fun _ => Bool) false (fun b' _ => ih b'))

private theorem natEq0_eq : ∀ (a b : Nat), natEq0 a b = true → a = b :=
  Nat.rec (motive := fun a => ∀ b : Nat, natEq0 a b = true → a = b)
    (Nat.rec (motive := fun b => natEq0 Nat.zero b = true → Nat.zero = b)
      (fun _ => rfl)
      (fun _ _ h => False.elim (false_ne_true0 h)))
    (fun a' ih =>
      Nat.rec (motive := fun b => natEq0 (Nat.succ a') b = true → Nat.succ a' = b)
        (fun h => False.elim (false_ne_true0 h))
        (fun b' _ h => congrArg Nat.succ (ih b' h)))

noncomputable def finEq0 {n : Nat} (a b : Fin n) : Bool :=
  natEq0 a.val b.val

private theorem finEq0_eq {n : Nat} {a b : Fin n} (h : finEq0 a b = true) : a = b :=
  Fin.rec (motive := fun x => ∀ y : Fin n, finEq0 x y = true → x = y)
    (fun va ha =>
      Fin.rec (motive := fun y => finEq0 ⟨va, ha⟩ y = true → (⟨va, ha⟩ : Fin n) = y)
        (fun vb hb heq =>
          Eq.rec (motive := fun x _ => ∀ hx : x < n, (⟨va, ha⟩ : Fin n) = ⟨x, hx⟩)
            (fun _ => rfl) (natEq0_eq va vb heq) hb))
    a b h

abbrev Mem0 (S V : Nat) : Type := Fin S → Fin V

def MemEq0 {S V : Nat} (m₁ m₂ : Mem0 S V) : Prop :=
  ∀ j : Fin S, m₁ j = m₂ j

theorem memEq0_refl {S V : Nat} (m : Mem0 S V) : MemEq0 m m :=
  fun _ => rfl

noncomputable def writeMem0 {S V : Nat} (m : Mem0 S V) (a : Fin S) (v : Fin V) : Mem0 S V :=
  fun j => Bool.rec (motive := fun _ => Fin V) (m j) v (finEq0 j a)

noncomputable def lookupCache0 {S V : Nat} (cache : List (Fin S × Fin V)) (a : Fin S) :
    Option (Fin V) :=
  List.rec (motive := fun _ => Option (Fin V)) none
    (fun kv _ ih => Bool.rec (motive := fun _ => Option (Fin V)) ih (some kv.2) (finEq0 a kv.1))
    cache

noncomputable def applyCache0 {S V : Nat} (cache : List (Fin S × Fin V)) (m : Mem0 S V) :
    Mem0 S V :=
  fun j => Option.rec (motive := fun _ => Fin V) (m j) (fun v => v) (lookupCache0 cache j)

theorem memEq0_write_applyCache {S V : Nat} (cache : List (Fin S × Fin V))
    (m : Mem0 S V) (a : Fin S) (v : Fin V) :
    MemEq0 (writeMem0 (applyCache0 cache m) a v) (applyCache0 ((a, v) :: cache) m) :=
  fun j =>
    Bool.rec (motive := fun b =>
      Bool.rec (motive := fun _ => Fin V) (applyCache0 cache m j) v b =
        Option.rec (motive := fun _ => Fin V) (m j) (fun w => w)
          (Bool.rec (motive := fun _ => Option (Fin V)) (lookupCache0 cache j) (some v) b))
      rfl rfl (finEq0 j a)

theorem memEq0_cache_read_none {S V : Nat} (cache : List (Fin S × Fin V))
    (m : Mem0 S V) (a : Fin S) (hnone : lookupCache0 cache a = none) :
    MemEq0 (applyCache0 ((a, m a) :: cache) m) (applyCache0 cache m) :=
  fun j =>
    Bool.rec (motive := fun b => finEq0 j a = b →
      Option.rec (motive := fun _ => Fin V) (m j) (fun w => w)
        (Bool.rec (motive := fun _ => Option (Fin V)) (lookupCache0 cache j) (some (m a)) b) =
        applyCache0 cache m j)
      (fun _ => rfl)
      (fun hja =>
        Eq.rec (motive := fun x _ =>
          m a = Option.rec (motive := fun _ => Fin V) (m x) (fun w => w) (lookupCache0 cache x))
          (Eq.rec (motive := fun o _ =>
            m a = Option.rec (motive := fun _ => Fin V) (m a) (fun w => w) o)
            rfl hnone.symm)
          (finEq0_eq hja).symm)
      (finEq0 j a) rfl

inductive MutProbeTree0 (S V : Nat) (Ans : Type) : Type where
  | done (ans : Ans) : MutProbeTree0 S V Ans
  | read (addr : Fin S) (cont : Fin V → MutProbeTree0 S V Ans) : MutProbeTree0 S V Ans
  | write (addr : Fin S) (val : Fin V) (next : MutProbeTree0 S V Ans) : MutProbeTree0 S V Ans

inductive ReadOnlyTree0 (S V : Nat) (Ans : Type) : Type where
  | leaf (ans : Ans) : ReadOnlyTree0 S V Ans
  | probe (addr : Fin S) (cont : Fin V → ReadOnlyTree0 S V Ans) : ReadOnlyTree0 S V Ans

noncomputable def evalMutAnswer0 {S V : Nat} {Ans : Type} (t : MutProbeTree0 S V Ans)
    (m : Mem0 S V) : Ans :=
  MutProbeTree0.rec (motive := fun _ => Mem0 S V → Ans)
    (fun ans _ => ans)
    (fun addr _ ih m => ih (m addr) m)
    (fun addr val _ ih m => ih (writeMem0 m addr val))
    t m

noncomputable def evalReadOnly0 {S V : Nat} {Ans : Type} (r : ReadOnlyTree0 S V Ans)
    (m : Mem0 S V) : Ans :=
  ReadOnlyTree0.rec (motive := fun _ => Mem0 S V → Ans)
    (fun ans _ => ans)
    (fun addr _ ih m => ih (m addr) m)
    r m

theorem evalMutAnswer0_congr {S V : Nat} {Ans : Type} (t : MutProbeTree0 S V Ans) :
    ∀ {m₁ m₂ : Mem0 S V}, MemEq0 m₁ m₂ → evalMutAnswer0 t m₁ = evalMutAnswer0 t m₂ :=
  fun {m₁ m₂} h =>
    MutProbeTree0.rec
      (motive := fun t => ∀ (m₁ m₂ : Mem0 S V), MemEq0 m₁ m₂ →
        evalMutAnswer0 t m₁ = evalMutAnswer0 t m₂)
      (fun _ _ _ _ => rfl)
      (fun addr cont ih m₁ m₂ h =>
        Eq.rec (motive := fun v _ =>
          evalMutAnswer0 (cont (m₁ addr)) m₁ = evalMutAnswer0 (cont v) m₂)
          (ih (m₁ addr) m₁ m₂ h) (h addr))
      (fun addr val _ ih m₁ m₂ h =>
        ih (writeMem0 m₁ addr val) (writeMem0 m₂ addr val) (fun j =>
          Bool.rec (motive := fun b =>
            Bool.rec (motive := fun _ => Fin V) (m₁ j) val b =
              Bool.rec (motive := fun _ => Fin V) (m₂ j) val b)
            (h j) rfl (finEq0 j addr)))
      t m₁ m₂ h

noncomputable def compileReadOnly0 {S V : Nat} {Ans : Type} (cache : List (Fin S × Fin V))
    (t : MutProbeTree0 S V Ans) : ReadOnlyTree0 S V Ans :=
  MutProbeTree0.rec (motive := fun _ => List (Fin S × Fin V) → ReadOnlyTree0 S V Ans)
    (fun ans _ => .leaf ans)
    (fun addr _ ih c =>
      Option.rec (motive := fun _ => ReadOnlyTree0 S V Ans)
        (.probe addr (fun v => ih v ((addr, v) :: c)))
        (fun v => ih v c)
        (lookupCache0 c addr))
    (fun addr val _ ih c => ih ((addr, val) :: c))
    t cache

theorem compileReadOnly0_sound_gen {S V : Nat} {Ans : Type} (t : MutProbeTree0 S V Ans) :
    ∀ (cache : List (Fin S × Fin V)) (m : Mem0 S V),
      evalReadOnly0 (compileReadOnly0 cache t) m = evalMutAnswer0 t (applyCache0 cache m) :=
  MutProbeTree0.rec
    (motive := fun t => ∀ (cache : List (Fin S × Fin V)) (m : Mem0 S V),
      evalReadOnly0 (compileReadOnly0 cache t) m = evalMutAnswer0 t (applyCache0 cache m))
    (fun _ _ _ => rfl)
    (fun addr cont ih cache m =>
      Option.rec (motive := fun o => lookupCache0 cache addr = o →
        evalReadOnly0
          (Option.rec (motive := fun _ => ReadOnlyTree0 S V Ans)
            (.probe addr (fun v => compileReadOnly0 ((addr, v) :: cache) (cont v)))
            (fun v => compileReadOnly0 cache (cont v)) o) m =
        evalMutAnswer0 (cont (Option.rec (motive := fun _ => Fin V) (m addr) (fun v => v) o))
          (applyCache0 cache m))
        (fun hnone =>
          Eq.trans (ih (m addr) ((addr, m addr) :: cache) m)
            (evalMutAnswer0_congr (cont (m addr)) (memEq0_cache_read_none cache m addr hnone)))
        (fun v _ => ih v cache m)
        (lookupCache0 cache addr) rfl)
    (fun addr val next ih cache m =>
      Eq.trans (ih ((addr, val) :: cache) m)
        (evalMutAnswer0_congr next (memEq0_write_applyCache cache m addr val)).symm)
    t

theorem compileReadOnly0_sound {S V : Nat} {Ans : Type}
    (t : MutProbeTree0 S V Ans) (m : Mem0 S V) :
    evalReadOnly0 (compileReadOnly0 [] t) m = evalMutAnswer0 t m :=
  compileReadOnly0_sound_gen t [] m

inductive HasProbeBudget0 {S V : Nat} {Ans : Type} : Nat → MutProbeTree0 S V Ans → Prop where
  | done (L : Nat) (ans : Ans) : HasProbeBudget0 L (.done ans)
  | read (L : Nat) (addr : Fin S) (cont : Fin V → MutProbeTree0 S V Ans)
      (hcont : ∀ v, HasProbeBudget0 L (cont v)) :
      HasProbeBudget0 (Nat.succ L) (.read addr cont)
  | write (L : Nat) (addr : Fin S) (val : Fin V) (next : MutProbeTree0 S V Ans)
      (hnext : HasProbeBudget0 L next) :
      HasProbeBudget0 L (.write addr val next)

inductive ReadDepthLe0 {S V : Nat} {Ans : Type} : Nat → ReadOnlyTree0 S V Ans → Prop where
  | leaf (L : Nat) (ans : Ans) : ReadDepthLe0 L (.leaf ans)
  | probe (L : Nat) (addr : Fin S) (cont : Fin V → ReadOnlyTree0 S V Ans)
      (hcont : ∀ v, ReadDepthLe0 L (cont v)) :
      ReadDepthLe0 (Nat.succ L) (.probe addr cont)

theorem readDepthLe0_succ {S V : Nat} {Ans : Type} {L : Nat} {r : ReadOnlyTree0 S V Ans}
    (h : ReadDepthLe0 L r) : ReadDepthLe0 (Nat.succ L) r := by
  induction h with
  | leaf L ans => exact .leaf (Nat.succ L) ans
  | probe L addr cont _ ih => exact .probe (Nat.succ L) addr cont ih

theorem readDepthLe0_mono {S V : Nat} {Ans : Type} {L₁ : Nat} {r : ReadOnlyTree0 S V Ans}
    (h : ReadDepthLe0 L₁ r) : ∀ {L₂ : Nat}, L₁ ≤ L₂ → ReadDepthLe0 L₂ r := by
  intro L₂ hle
  induction hle with
  | refl => exact h
  | step _ ih => exact readDepthLe0_succ ih

theorem compileReadOnly0_readDepthLe {S V : Nat} {Ans : Type} {L : Nat}
    {t : MutProbeTree0 S V Ans} (hb : HasProbeBudget0 L t) :
    ∀ (cache : List (Fin S × Fin V)), ReadDepthLe0 L (compileReadOnly0 cache t) :=
  HasProbeBudget0.rec
    (motive := fun L t _ =>
      ∀ (cache : List (Fin S × Fin V)), ReadDepthLe0 L (compileReadOnly0 cache t))
    (fun L ans _ => .leaf L ans)
    (fun L addr cont _ ih cache =>
      Option.rec (motive := fun o =>
        ReadDepthLe0 (Nat.succ L)
          (Option.rec (motive := fun _ => ReadOnlyTree0 S V Ans)
            (.probe addr (fun v => compileReadOnly0 ((addr, v) :: cache) (cont v)))
            (fun v => compileReadOnly0 cache (cont v)) o))
        (.probe L addr (fun v => compileReadOnly0 ((addr, v) :: cache) (cont v))
          (fun v => ih v ((addr, v) :: cache)))
        (fun v => readDepthLe0_succ (ih v cache))
        (lookupCache0 cache addr))
    (fun _ addr val _ _ ih cache => ih ((addr, val) :: cache))
    hb

def natMax0 (a b : Nat) : Nat :=
  match Nat.ble a b with
  | true => b
  | false => a

private theorem natMax0_le {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) : natMax0 a b ≤ c := by
  unfold natMax0
  cases Nat.ble a b with
  | true => exact hb
  | false => exact ha

def finMaxGo0 {V : Nat} (f : Fin V → Nat) (k : Nat) (hk : k ≤ V) : Nat :=
  match k with
  | 0 => 0
  | k' + 1 => natMax0 (f ⟨k', hk⟩) (finMaxGo0 f k' (Nat.le_of_succ_le hk))

private theorem finMaxGo0_le {V : Nat} (f : Fin V → Nat) (L : Nat) (hf : ∀ v : Fin V, f v ≤ L)
    (k : Nat) : ∀ (hk : k ≤ V), finMaxGo0 f k hk ≤ L := by
  induction k with
  | zero => intro _; exact Nat.zero_le L
  | succ k' ih =>
    intro hk
    exact natMax0_le (hf ⟨k', hk⟩) (ih (Nat.le_of_succ_le hk))

def finMax0 {V : Nat} (f : Fin V → Nat) : Nat :=
  finMaxGo0 f V (Nat.le_refl V)

def roDepth0 {S V : Nat} {Ans : Type} (r : ReadOnlyTree0 S V Ans) : Nat :=
  match r with
  | .leaf _ => 0
  | .probe _ cont => finMax0 (fun v => roDepth0 (cont v)) + 1

theorem roDepth0_le_of_readDepthLe0 {S V : Nat} {Ans : Type} {L : Nat}
    {r : ReadOnlyTree0 S V Ans} (h : ReadDepthLe0 L r) : roDepth0 r ≤ L := by
  induction h with
  | leaf L _ => exact Nat.zero_le L
  | probe L _ cont _ ih =>
    exact Nat.succ_le_succ (finMaxGo0_le (fun v => roDepth0 (cont v)) L ih V (Nat.le_refl V))

theorem compileReadOnly0_depth_le {S V : Nat} {Ans : Type} {L : Nat}
    {t : MutProbeTree0 S V Ans} (hb : HasProbeBudget0 L t) (cache : List (Fin S × Fin V)) :
    roDepth0 (compileReadOnly0 cache t) ≤ L :=
  roDepth0_le_of_readDepthLe0 (compileReadOnly0_readDepthLe hb cache)

noncomputable def memFinList0 {S : Nat} (a : Fin S) (l : List (Fin S)) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x _ ih => Bool.rec (motive := fun _ => Bool) ih true (finEq0 a x))
    l

noncomputable def cacheKeys0 {S V : Nat} (cache : List (Fin S × Fin V)) : List (Fin S) :=
  List.rec (motive := fun _ => List (Fin S)) [] (fun kv _ ih => kv.1 :: ih) cache

private theorem memFinList0_cacheKeys_false_of_none {S V : Nat} (cache : List (Fin S × Fin V))
    (a : Fin S) : lookupCache0 cache a = none → memFinList0 a (cacheKeys0 cache) = false :=
  List.rec (motive := fun c => lookupCache0 c a = none → memFinList0 a (cacheKeys0 c) = false)
    (fun _ => rfl)
    (fun kv rest ih =>
      Bool.rec (motive := fun b =>
        Bool.rec (motive := fun _ => Option (Fin V)) (lookupCache0 rest a) (some kv.2) b = none →
          Bool.rec (motive := fun _ => Bool) (memFinList0 a (cacheKeys0 rest)) true b = false)
        ih
        (fun h => False.elim (some_ne_none0 h))
        (finEq0 a kv.1))
    cache

def NoReprobe0 {S V : Nat} {Ans : Type} (seen : List (Fin S)) (r : ReadOnlyTree0 S V Ans) : Prop :=
  ReadOnlyTree0.rec (motive := fun _ => List (Fin S) → Prop)
    (fun _ _ => True)
    (fun addr _ ih s => memFinList0 addr s = false ∧ ∀ v : Fin V, ih v (addr :: s))
    r seen

private theorem noReprobe0_mono {S V : Nat} {Ans : Type} (r : ReadOnlyTree0 S V Ans) :
    ∀ {s₁ s₂ : List (Fin S)},
      (∀ a, memFinList0 a s₂ = false → memFinList0 a s₁ = false) →
      NoReprobe0 s₂ r → NoReprobe0 s₁ r :=
  fun {s₁ s₂} hsub h =>
    ReadOnlyTree0.rec
      (motive := fun r => ∀ (s₁ s₂ : List (Fin S)),
        (∀ a, memFinList0 a s₂ = false → memFinList0 a s₁ = false) →
        NoReprobe0 s₂ r → NoReprobe0 s₁ r)
      (fun _ _ _ _ _ => trivial)
      (fun addr _ ih s₁ s₂ hsub h =>
        ⟨hsub addr h.1, fun v =>
          ih v (addr :: s₁) (addr :: s₂) (fun a ha =>
            Bool.rec (motive := fun b =>
              Bool.rec (motive := fun _ => Bool) (memFinList0 a s₂) true b = false →
                Bool.rec (motive := fun _ => Bool) (memFinList0 a s₁) true b = false)
              (hsub a)
              (fun ht => False.elim (false_ne_true0 ht.symm))
              (finEq0 a addr) ha)
            (h.2 v)⟩)
      r s₁ s₂ hsub h

theorem compileReadOnly0_noReprobe_gen {S V : Nat} {Ans : Type} (t : MutProbeTree0 S V Ans) :
    ∀ (cache : List (Fin S × Fin V)), NoReprobe0 (cacheKeys0 cache) (compileReadOnly0 cache t) :=
  MutProbeTree0.rec
    (motive := fun t => ∀ (cache : List (Fin S × Fin V)),
      NoReprobe0 (cacheKeys0 cache) (compileReadOnly0 cache t))
    (fun _ _ => trivial)
    (fun addr cont ih cache =>
      Option.rec (motive := fun o => lookupCache0 cache addr = o →
        NoReprobe0 (cacheKeys0 cache)
          (Option.rec (motive := fun _ => ReadOnlyTree0 S V Ans)
            (.probe addr (fun v => compileReadOnly0 ((addr, v) :: cache) (cont v)))
            (fun v => compileReadOnly0 cache (cont v)) o))
        (fun hnone =>
          ⟨memFinList0_cacheKeys_false_of_none cache addr hnone,
            fun v => ih v ((addr, v) :: cache)⟩)
        (fun v _ => ih v cache)
        (lookupCache0 cache addr) rfl)
    (fun addr val _ ih cache =>
      noReprobe0_mono _ (s₁ := cacheKeys0 cache) (s₂ := addr :: cacheKeys0 cache)
        (fun a ha =>
          Bool.rec (motive := fun b =>
            Bool.rec (motive := fun _ => Bool) (memFinList0 a (cacheKeys0 cache)) true b = false →
              memFinList0 a (cacheKeys0 cache) = false)
            (fun h => h)
            (fun ht => False.elim (false_ne_true0 ht.symm))
            (finEq0 a addr) ha)
        (ih ((addr, val) :: cache)))
    t

theorem compileReadOnly0_readOnce {S V : Nat} {Ans : Type} (t : MutProbeTree0 S V Ans) :
    NoReprobe0 [] (compileReadOnly0 [] t) :=
  compileReadOnly0_noReprobe_gen t []

private def findHitGo0 {U S : Nat} (f : Fin U → Fin S) (target : Fin S) (k : Nat) (hk : k ≤ U) :
    Option (Fin U) :=
  match k with
  | 0 => none
  | k' + 1 =>
    match finEq (f ⟨k', hk⟩) target with
    | true => some ⟨k', hk⟩
    | false => findHitGo0 f target k' (Nat.le_of_succ_le hk)

private theorem findHitGo0_some {U S : Nat} (f : Fin U → Fin S) (target : Fin S) (k : Nat) :
    ∀ (hk : k ≤ U) (x : Fin U), findHitGo0 f target k hk = some x → x.val < k ∧ f x = target := by
  induction k with
  | zero => intro _ _ h; cases h
  | succ k' ih =>
    intro hk x h
    unfold findHitGo0 at h
    cases heq : finEq (f ⟨k', hk⟩) target with
    | true =>
      rw [heq] at h
      cases h
      exact ⟨Nat.lt_succ_self k', (finEq_iff_eq _ _).mp heq⟩
    | false =>
      rw [heq] at h
      have hrec := ih (Nat.le_of_succ_le hk) x h
      exact ⟨Nat.le.step hrec.1, hrec.2⟩

private theorem findHitGo0_none {U S : Nat} (f : Fin U → Fin S) (target : Fin S) (k : Nat) :
    ∀ (hk : k ≤ U), findHitGo0 f target k hk = none →
      ∀ (i : Nat) (hi : i < k), f ⟨i, Nat.le_trans hi hk⟩ ≠ target := by
  induction k with
  | zero => intro _ _ _ hi; exact False.elim (Nat.not_lt_zero _ hi)
  | succ k' ih =>
    intro hk hnone i hi
    unfold findHitGo0 at hnone
    cases heq : finEq (f ⟨k', hk⟩) target with
    | true =>
      rw [heq] at hnone
      cases hnone
    | false =>
      rw [heq] at hnone
      cases hlt : Nat.ble (i + 1) k' with
      | true => exact ih (Nat.le_of_succ_le hk) hnone i (nat_ble_true_le hlt)
      | false =>
        have hge : k' ≤ i := Nat.le_of_succ_le_succ (nat_ble_false_gt hlt)
        have hle : i ≤ k' := Nat.le_of_succ_le_succ hi
        have hik : i = k' := nat_le_antisymm hle hge
        cases hik
        exact ne_of_finEq_false heq

private def punchOutAux0 {S : Nat} (s y : Fin (S + 1)) (hne : y ≠ s) :
    (b : Bool) → Nat.ble (y.val + 1) s.val = b → Fin S
  | true, hlt =>
    ⟨y.val, Nat.le_trans (nat_ble_true_le hlt) (Nat.le_of_succ_le_succ s.isLt)⟩
  | false, hlt =>
    ⟨y.val - 1, by
      have hge : s.val ≤ y.val := Nat.le_of_succ_le_succ (nat_ble_false_gt hlt)
      have hgt : s.val < y.val := nat_lt_of_le_of_ne hge (fun h => hne (fin_mk_eq h.symm))
      have hypos : 0 < y.val := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le s.val)) hgt
      cases hy : y.val with
      | zero => rw [hy] at hypos; exact False.elim (Nat.not_lt_zero 0 hypos)
      | succ y' =>
        have hltS := y.isLt
        rw [hy] at hltS
        exact Nat.le_of_succ_le_succ hltS⟩

private def punchOut0 {S : Nat} (s y : Fin (S + 1)) (hne : y ≠ s) : Fin S :=
  punchOutAux0 s y hne (Nat.ble (y.val + 1) s.val) rfl

private theorem punchOutAux0_val_true {S : Nat} (s y : Fin (S + 1)) (hne : y ≠ s)
    (b : Bool) (h : Nat.ble (y.val + 1) s.val = b) (hb : b = true) :
    (punchOutAux0 s y hne b h).val = y.val := by
  cases hb
  rfl

private theorem punchOutAux0_val_false {S : Nat} (s y : Fin (S + 1)) (hne : y ≠ s)
    (b : Bool) (h : Nat.ble (y.val + 1) s.val = b) (hb : b = false) :
    (punchOutAux0 s y hne b h).val = y.val - 1 := by
  cases hb
  rfl

private theorem punchOut0_inj {S : Nat} (s y₁ y₂ : Fin (S + 1))
    (h₁ : y₁ ≠ s) (h₂ : y₂ ≠ s) (heq : punchOut0 s y₁ h₁ = punchOut0 s y₂ h₂) :
    y₁ = y₂ := by
  have hv : (punchOut0 s y₁ h₁).val = (punchOut0 s y₂ h₂).val := congrArg Fin.val heq
  unfold punchOut0 at hv
  cases hb1 : Nat.ble (y₁.val + 1) s.val with
  | true =>
    cases hb2 : Nat.ble (y₂.val + 1) s.val with
    | true =>
      rw [punchOutAux0_val_true s y₁ h₁ _ rfl hb1,
          punchOutAux0_val_true s y₂ h₂ _ rfl hb2] at hv
      exact fin_mk_eq hv
    | false =>
      rw [punchOutAux0_val_true s y₁ h₁ _ rfl hb1,
          punchOutAux0_val_false s y₂ h₂ _ rfl hb2] at hv
      have h1lt : y₁.val < s.val := nat_ble_true_le hb1
      have h2ge : s.val ≤ y₂.val := Nat.le_of_succ_le_succ (nat_ble_false_gt hb2)
      have h2gt : s.val < y₂.val := nat_lt_of_le_of_ne h2ge (fun h => h₂ (fin_mk_eq h.symm))
      have h2pos : 0 < y₂.val := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le s.val)) h2gt
      have hadd : y₂.val - 1 + 1 = y₂.val := nat_sub_add_cancel h2pos
      have h1le : y₁.val + 1 ≤ s.val := h1lt
      rw [hv, hadd] at h1le
      exact False.elim (nat_not_succ_le_self (Nat.le_trans h2gt h1le))
  | false =>
    cases hb2 : Nat.ble (y₂.val + 1) s.val with
    | true =>
      rw [punchOutAux0_val_false s y₁ h₁ _ rfl hb1,
          punchOutAux0_val_true s y₂ h₂ _ rfl hb2] at hv
      have h2lt : y₂.val < s.val := nat_ble_true_le hb2
      have h1ge : s.val ≤ y₁.val := Nat.le_of_succ_le_succ (nat_ble_false_gt hb1)
      have h1gt : s.val < y₁.val := nat_lt_of_le_of_ne h1ge (fun h => h₁ (fin_mk_eq h.symm))
      have h1pos : 0 < y₁.val := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le s.val)) h1gt
      have hadd : y₁.val - 1 + 1 = y₁.val := nat_sub_add_cancel h1pos
      have h2le : y₂.val + 1 ≤ s.val := h2lt
      rw [← hv, hadd] at h2le
      exact False.elim (nat_not_succ_le_self (Nat.le_trans h1gt h2le))
    | false =>
      rw [punchOutAux0_val_false s y₁ h₁ _ rfl hb1,
          punchOutAux0_val_false s y₂ h₂ _ rfl hb2] at hv
      have h1ge : s.val ≤ y₁.val := Nat.le_of_succ_le_succ (nat_ble_false_gt hb1)
      have h1gt : s.val < y₁.val := nat_lt_of_le_of_ne h1ge (fun h => h₁ (fin_mk_eq h.symm))
      have h1pos : 0 < y₁.val := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le s.val)) h1gt
      have h2ge : s.val ≤ y₂.val := Nat.le_of_succ_le_succ (nat_ble_false_gt hb2)
      have h2gt : s.val < y₂.val := nat_lt_of_le_of_ne h2ge (fun h => h₂ (fin_mk_eq h.symm))
      have h2pos : 0 < y₂.val := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le s.val)) h2gt
      exact fin_mk_eq (nat_eq_of_pred_eq h1pos h2pos hv)

theorem pigeonhole0 {S : Nat} :
    ∀ {U : Nat}, S < U → ∀ (f : Fin U → Fin S), ∃ x₁ x₂ : Fin U, x₁ ≠ x₂ ∧ f x₁ = f x₂ := by
  induction S with
  | zero =>
    intro U hlt f
    exact False.elim (Nat.not_lt_zero _ (f ⟨0, hlt⟩).isLt)
  | succ S' ih =>
    intro U hlt f
    cases U with
    | zero => exact False.elim (Nat.not_lt_zero _ hlt)
    | succ U' =>
      let last : Fin (U' + 1) := ⟨U', Nat.lt_succ_self U'⟩
      cases hfind : findHitGo0 f (f last) U' (Nat.le.step (Nat.le_refl U')) with
      | some x =>
        have hx := findHitGo0_some f (f last) U' (Nat.le.step (Nat.le_refl U')) x hfind
        have hne : x ≠ last := fin_ne_of_val_ne (fun hv => by
          have hv' : x.val = U' := hv
          have hlt' : x.val < U' := hx.1
          rw [hv'] at hlt'
          exact nat_not_succ_le_self hlt')
        exact ⟨x, last, hne, hx.2⟩
      | none =>
        have hnone := findHitGo0_none f (f last) U' (Nat.le.step (Nat.le_refl U')) hfind
        let g : Fin U' → Fin S' := fun i =>
          punchOut0 (f last) (f ⟨i.val, Nat.le.step i.isLt⟩) (hnone i.val i.isLt)
        have hlt' : S' < U' := Nat.le_of_succ_le_succ hlt
        match ih hlt' g with
        | ⟨a, b, hab, hgab⟩ =>
          have hfeq : f ⟨a.val, Nat.le.step a.isLt⟩ = f ⟨b.val, Nat.le.step b.isLt⟩ :=
            punchOut0_inj (f last) _ _ (hnone a.val a.isLt) (hnone b.val b.isLt) hgab
          have hvalne : a.val ≠ b.val := fin_val_ne_of_ne hab
          exact ⟨⟨a.val, Nat.le.step a.isLt⟩, ⟨b.val, Nat.le.step b.isLt⟩,
            fin_ne_of_val_ne hvalne, hfeq⟩

structure OneProbeScheme0 (U S V : Nat) : Type where
  probeAddr : Fin U → Fin S
  probeAns : Fin U → Fin V → Bool

def evalOneProbe0 {U S V : Nat} (q : OneProbeScheme0 U S V) (x : Fin U) (m : Mem0 S V) : Bool :=
  q.probeAns x (m (q.probeAddr x))

theorem oneProbe_shared_cell_of_lt {U S V : Nat} (hlt : S < U) (q : OneProbeScheme0 U S V) :
    ∃ x₁ x₂ : Fin U, x₁ ≠ x₂ ∧ q.probeAddr x₁ = q.probeAddr x₂ :=
  pigeonhole0 hlt q.probeAddr

def FunNe0 {k : Nat} (f g : Fin k → Bool) : Prop :=
  ∃ i : Fin k, f i ≠ g i

def PairwiseNeFun0 {k : Nat} (l : List (Fin k → Bool)) : Prop :=
  match l with
  | [] => True
  | f :: rest => (∀ g, g ∈ rest → FunNe0 f g) ∧ PairwiseNeFun0 rest

def PairwiseNeFin0 {V : Nat} (l : List (Fin V)) : Prop :=
  match l with
  | [] => True
  | v :: rest => (∀ w, w ∈ rest → v ≠ w) ∧ PairwiseNeFin0 rest

private def listGet0 {α : Type} (l : List α) : Fin l.length → α :=
  match l with
  | [] => fun i => False.elim (Nat.not_lt_zero _ i.isLt)
  | x :: xs => fun i =>
    match h : i.val with
    | 0 => x
    | k + 1 =>
      listGet0 xs ⟨k, Nat.le_of_succ_le_succ (by rw [← h]; exact i.isLt)⟩

private theorem listGet0_mem {α : Type} (l : List α) : ∀ (i : Fin l.length), listGet0 l i ∈ l := by
  induction l with
  | nil => intro i; exact False.elim (Nat.not_lt_zero _ i.isLt)
  | cons x xs ih =>
    intro i
    cases i with
    | mk vi hvi =>
      cases vi with
      | zero => exact .head _
      | succ k => exact .tail _ (ih ⟨k, Nat.le_of_succ_le_succ hvi⟩)

private theorem pairwiseNeFin0_get_inj {V : Nat} (l : List (Fin V)) :
    PairwiseNeFin0 l → ∀ (a b : Fin l.length), listGet0 l a = listGet0 l b → a = b := by
  induction l with
  | nil => intro _ a _ _; exact False.elim (Nat.not_lt_zero _ a.isLt)
  | cons x xs ih =>
    intro hnd a b heq
    cases a with
    | mk va hva =>
      cases b with
      | mk vb hvb =>
        cases va with
        | zero =>
          cases vb with
          | zero => rfl
          | succ kb =>
            exact False.elim (hnd.1 (listGet0 xs ⟨kb, Nat.le_of_succ_le_succ hvb⟩)
              (listGet0_mem xs ⟨kb, Nat.le_of_succ_le_succ hvb⟩) heq)
        | succ ka =>
          cases vb with
          | zero =>
            exact False.elim (hnd.1 (listGet0 xs ⟨ka, Nat.le_of_succ_le_succ hva⟩)
              (listGet0_mem xs ⟨ka, Nat.le_of_succ_le_succ hva⟩) heq.symm)
          | succ kb =>
            have hab := ih hnd.2 ⟨ka, Nat.le_of_succ_le_succ hva⟩
              ⟨kb, Nat.le_of_succ_le_succ hvb⟩ heq
            exact fin_mk_eq (congrArg Nat.succ (congrArg Fin.val hab))

theorem pairwiseNeFin0_length_le {V : Nat} (vs : List (Fin V)) (hnd : PairwiseNeFin0 vs) :
    vs.length ≤ V :=
  match Nat.lt_or_ge V vs.length with
  | .inr hle => hle
  | .inl hlt =>
    match pigeonhole0 hlt (listGet0 vs) with
    | ⟨a, b, hab, heq⟩ => False.elim (hab (pairwiseNeFin0_get_inj vs hnd a b heq))

private def snocBoolAux0 {k : Nat} (b : Bool) (f : Fin k → Bool) (i : Fin (k + 1)) :
    (c : Bool) → Nat.ble (i.val + 1) k = c → Bool
  | true, h => f ⟨i.val, nat_ble_true_le h⟩
  | false, _ => b

private def snocBool0 {k : Nat} (b : Bool) (f : Fin k → Bool) (i : Fin (k + 1)) : Bool :=
  snocBoolAux0 b f i (Nat.ble (i.val + 1) k) rfl

private theorem snocBoolAux0_false {k : Nat} (b : Bool) (f : Fin k → Bool) (i : Fin (k + 1))
    (c : Bool) (h : Nat.ble (i.val + 1) k = c) (hc : c = false) :
    snocBoolAux0 b f i c h = b := by
  cases hc
  rfl

private theorem snocBoolAux0_true {k : Nat} (b : Bool) (f : Fin k → Bool) (i : Fin k)
    (c : Bool) (h : Nat.ble (i.val + 1) k = c) (hc : c = true) :
    snocBoolAux0 b f ⟨i.val, Nat.le.step i.isLt⟩ c h = f i := by
  cases hc
  rfl

private theorem snocBool0_last {k : Nat} (b : Bool) (f : Fin k → Bool) :
    snocBool0 b f ⟨k, Nat.lt_succ_self k⟩ = b := by
  have hbf : Nat.ble (k + 1) k = false := by
    cases h : Nat.ble (k + 1) k with
    | false => rfl
    | true => exact False.elim (nat_not_succ_le_self (nat_ble_true_le h))
  exact snocBoolAux0_false b f ⟨k, Nat.lt_succ_self k⟩ _ rfl hbf

private theorem snocBool0_cast {k : Nat} (b : Bool) (f : Fin k → Bool) (i : Fin k) :
    snocBool0 b f ⟨i.val, Nat.le.step i.isLt⟩ = f i := by
  have hbt : Nat.ble (i.val + 1) k = true := by
    cases h : Nat.ble (i.val + 1) k with
    | true => rfl
    | false =>
      have hge : k < i.val + 1 := nat_ble_false_gt h
      exact False.elim (nat_not_succ_le_self (Nat.le_trans hge i.isLt))
  exact snocBoolAux0_true b f i _ rfl hbt

private def allBoolFuns0 (k : Nat) : List (Fin k → Bool) :=
  match k with
  | 0 => [fun i => False.elim (Nat.not_lt_zero _ i.isLt)]
  | k' + 1 =>
    (allBoolFuns0 k').map (snocBool0 false) ++ (allBoolFuns0 k').map (snocBool0 true)

private theorem list_length_append0 {α : Type} (l₁ l₂ : List α) :
    (l₁ ++ l₂).length = l₁.length + l₂.length := by
  induction l₁ with
  | nil =>
    change l₂.length = 0 + l₂.length
    exact (Nat.zero_add l₂.length).symm
  | cons _ xs ih =>
    change (xs ++ l₂).length + 1 = (xs.length + 1) + l₂.length
    rw [ih, Nat.succ_add]

private theorem list_length_map0 {α β : Type} (g : α → β) (l : List α) :
    (l.map g).length = l.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

private theorem list_mem_map_inv0 {α β : Type} {g : α → β} (l : List α) :
    ∀ {y : β}, y ∈ l.map g → ∃ x, x ∈ l ∧ g x = y := by
  induction l with
  | nil => intro _ h; exact nomatch h
  | cons x xs ih =>
    intro y hmem
    cases hmem with
    | head => exact ⟨x, .head _, rfl⟩
    | tail _ htail =>
      match ih htail with
      | ⟨a, ha, hga⟩ => exact ⟨a, .tail _ ha, hga⟩

private theorem list_mem_append_inv0 {α : Type} (l₁ l₂ : List α) :
    ∀ {x : α}, x ∈ l₁ ++ l₂ → x ∈ l₁ ∨ x ∈ l₂ := by
  induction l₁ with
  | nil => intro _ h; exact .inr h
  | cons _ xs ih =>
    intro x hmem
    cases hmem with
    | head => exact .inl (.head _)
    | tail _ htail =>
      match ih htail with
      | .inl h1 => exact .inl (.tail _ h1)
      | .inr h2 => exact .inr h2

private theorem allBoolFuns0_length (k : Nat) : (allBoolFuns0 k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k' ih =>
    unfold allBoolFuns0
    rw [list_length_append0, list_length_map0, list_length_map0, ih,
      Nat.pow_succ, Nat.mul_succ, Nat.mul_one]

private theorem pairwiseNeFun0_map {k : Nat} (b : Bool) (l : List (Fin k → Bool)) :
    PairwiseNeFun0 l → PairwiseNeFun0 (l.map (snocBool0 b)) := by
  induction l with
  | nil => intro _; exact trivial
  | cons f rest ih =>
    intro hnd
    refine ⟨fun g hg => ?_, ih hnd.2⟩
    match list_mem_map_inv0 rest hg with
    | ⟨f', hf', hgf⟩ =>
      cases hgf
      match hnd.1 f' hf' with
      | ⟨i, hi⟩ =>
        refine ⟨⟨i.val, Nat.le.step i.isLt⟩, fun heq => hi ?_⟩
        rw [snocBool0_cast, snocBool0_cast] at heq
        exact heq

private theorem pairwiseNeFun0_append {k : Nat} (l₁ l₂ : List (Fin k → Bool)) :
    PairwiseNeFun0 l₁ → PairwiseNeFun0 l₂ →
    (∀ f, f ∈ l₁ → ∀ g, g ∈ l₂ → FunNe0 f g) →
    PairwiseNeFun0 (l₁ ++ l₂) := by
  induction l₁ with
  | nil => intro _ h2 _; exact h2
  | cons f rest ih =>
    intro h1 h2 hcross
    refine ⟨fun g hg => ?_, ih h1.2 h2 (fun f' hf' => hcross f' (.tail _ hf'))⟩
    match list_mem_append_inv0 rest l₂ hg with
    | .inl hgl1 => exact h1.1 g hgl1
    | .inr hgl2 => exact hcross f (.head _) g hgl2

private theorem allBoolFuns0_pairwiseNe (k : Nat) : PairwiseNeFun0 (allBoolFuns0 k) := by
  induction k with
  | zero => exact ⟨(fun _ h => nomatch h), trivial⟩
  | succ k' ih =>
    unfold allBoolFuns0
    refine pairwiseNeFun0_append _ _ (pairwiseNeFun0_map false _ ih)
      (pairwiseNeFun0_map true _ ih) (fun f hf g hg => ?_)
    match list_mem_map_inv0 (allBoolFuns0 k') hf with
    | ⟨f', _, hff⟩ =>
      match list_mem_map_inv0 (allBoolFuns0 k') hg with
      | ⟨g', _, hgg⟩ =>
        cases hff
        cases hgg
        refine ⟨⟨k', Nat.lt_succ_self k'⟩, fun heq => ?_⟩
        rw [snocBool0_last, snocBool0_last] at heq
        cases heq

private theorem extract_distinct_values0 {V k : Nat} (F : Fin V → Fin k → Bool)
    (ps : List (Fin k → Bool)) :
    PairwiseNeFun0 ps →
    (∀ P, P ∈ ps → ∃ v : Fin V, ∀ i : Fin k, F v i = P i) →
    ∃ vs : List (Fin V), vs.length = ps.length ∧ PairwiseNeFin0 vs ∧
      ∀ w, w ∈ vs → ∃ P, P ∈ ps ∧ ∀ i : Fin k, F w i = P i := by
  induction ps with
  | nil => intro _ _; exact ⟨[], rfl, trivial, fun _ h => nomatch h⟩
  | cons P rest ih =>
    intro hnd hreal
    match hreal P (.head _) with
    | ⟨v, hv⟩ =>
      match ih hnd.2 (fun Q hQ => hreal Q (.tail _ hQ)) with
      | ⟨vs, hlen, hndvs, hvs⟩ =>
        refine ⟨v :: vs, congrArg Nat.succ hlen, ⟨?_, hndvs⟩, ?_⟩
        · intro w hw hvw
          cases hvw
          match hvs v hw with
          | ⟨Q, hQ, hQv⟩ =>
            match hnd.1 Q hQ with
            | ⟨i, hi⟩ => exact hi ((hv i).symm.trans (hQv i))
        · intro w hw
          cases hw with
          | head => exact ⟨P, .head _, hv⟩
          | tail _ hw' =>
            match hvs w hw' with
            | ⟨Q, hQ, hQw⟩ => exact ⟨Q, .tail _ hQ, hQw⟩

theorem oneProbe_cluster_completeness_forces_word_domain {U S V k : Nat}
    (q : OneProbeScheme0 U S V) (C : Fin k → Fin U) (c : Fin S)
    (hshared : ∀ i : Fin k, q.probeAddr (C i) = c)
    (hcomplete : ∀ P : Fin k → Bool, ∃ m : Mem0 S V, ∀ i : Fin k, evalOneProbe0 q (C i) m = P i) :
    2 ^ k ≤ V := by
  let F : Fin V → Fin k → Bool := fun v i => q.probeAns (C i) v
  have hreal : ∀ P, P ∈ allBoolFuns0 k → ∃ v : Fin V, ∀ i : Fin k, F v i = P i := by
    intro P _
    match hcomplete P with
    | ⟨m, hm⟩ =>
      refine ⟨m c, fun i => ?_⟩
      have hi := hm i
      unfold evalOneProbe0 at hi
      rw [hshared i] at hi
      exact hi
  match extract_distinct_values0 F (allBoolFuns0 k) (allBoolFuns0_pairwiseNe k) hreal with
  | ⟨vs, hlen, hnd, _⟩ =>
    have hle := pairwiseNeFin0_length_le vs hnd
    rw [hlen, allBoolFuns0_length k] at hle
    exact hle

theorem oneProbe_binary_memory_incomplete_of_lt {U S : Nat} (hlt : S < U)
    (q : OneProbeScheme0 U S 2) :
    ¬ (∀ P : Fin U → Bool, ∃ m : Mem0 S 2, ∀ x : Fin U, evalOneProbe0 q x m = P x) := by
  intro hfull
  match oneProbe_shared_cell_of_lt hlt q with
  | ⟨x₁, x₂, hne, haddr⟩ =>
    let C : Fin 2 → Fin U := fun i =>
      match i.val with
      | 0 => x₁
      | _ + 1 => x₂
    have hshared : ∀ i : Fin 2, q.probeAddr (C i) = q.probeAddr x₁ := fun i => by
      cases i with
      | mk vi hvi =>
        cases vi with
        | zero => rfl
        | succ vi' =>
          cases vi' with
          | zero => exact haddr.symm
          | succ _ =>
            exact False.elim (Nat.not_lt_zero _ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hvi)))
    have hcomp : ∀ P : Fin 2 → Bool, ∃ m : Mem0 S 2, ∀ i : Fin 2, evalOneProbe0 q (C i) m = P i := by
      intro P
      let Pfull : Fin U → Bool := fun x =>
        match finEq x x₁ with
        | true => P ⟨0, Nat.succ_pos 1⟩
        | false => P ⟨1, Nat.lt_succ_self 1⟩
      match hfull Pfull with
      | ⟨m, hm⟩ =>
        refine ⟨m, fun i => ?_⟩
        cases i with
        | mk vi hvi =>
          cases vi with
          | zero =>
            have h0 := hm x₁
            have hr : finEq x₁ x₁ = true := (finEq_iff_eq x₁ x₁).mpr rfl
            change evalOneProbe0 q x₁ m = P ⟨0, Nat.succ_pos 1⟩
            rw [h0]
            change (match finEq x₁ x₁ with
              | true => P ⟨0, Nat.succ_pos 1⟩
              | false => P ⟨1, Nat.lt_succ_self 1⟩) = _
            rw [hr]
          | succ vi' =>
            cases vi' with
            | zero =>
              have h1 := hm x₂
              have hr : finEq x₂ x₁ = false := finEq_false_of_ne (fun heq => hne heq.symm)
              change evalOneProbe0 q x₂ m = P ⟨1, Nat.lt_succ_self 1⟩
              rw [h1]
              change (match finEq x₂ x₁ with
                | true => P ⟨0, Nat.succ_pos 1⟩
                | false => P ⟨1, Nat.lt_succ_self 1⟩) = _
              rw [hr]
            | succ _ =>
              exact False.elim (Nat.not_lt_zero _ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hvi)))
    have hbound := oneProbe_cluster_completeness_forces_word_domain q C (q.probeAddr x₁) hshared hcomp
    have h4 : 4 ≤ 2 := hbound
    exact Nat.not_lt_zero 1 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h4))

def cellChangesGo0 {S V : Nat} (m₁ m₂ : Mem0 S V) (k : Nat) (hk : k ≤ S) : Nat :=
  match k with
  | 0 => 0
  | k' + 1 =>
    (match finEq (m₁ ⟨k', hk⟩) (m₂ ⟨k', hk⟩) with | true => 0 | false => 1) +
      cellChangesGo0 m₁ m₂ k' (Nat.le_of_succ_le hk)

def cellChanges0 {S V : Nat} (m₁ m₂ : Mem0 S V) : Nat :=
  cellChangesGo0 m₁ m₂ S (Nat.le_refl S)

private theorem cellChangesGo0_ge_one_of_ne {S V : Nat} (m₁ m₂ : Mem0 S V) (k : Nat) :
    ∀ (hk : k ≤ S) (a : Fin S), a.val < k → m₁ a ≠ m₂ a → 1 ≤ cellChangesGo0 m₁ m₂ k hk := by
  induction k with
  | zero => intro _ _ ha _; exact False.elim (Nat.not_lt_zero _ ha)
  | succ k' ih =>
    intro hk a ha hne
    unfold cellChangesGo0
    cases hlt : Nat.ble (a.val + 1) k' with
    | true =>
      have hrec := ih (Nat.le_of_succ_le hk) a (nat_ble_true_le hlt) hne
      exact Nat.le_trans hrec (by
        rw [Nat.add_comm]
        exact Nat.le_add_right _ _)
    | false =>
      have hge : k' ≤ a.val := Nat.le_of_succ_le_succ (nat_ble_false_gt hlt)
      have hle : a.val ≤ k' := Nat.le_of_succ_le_succ ha
      have hak : a.val = k' := nat_le_antisymm hle hge
      have hfin : a = ⟨k', hk⟩ := fin_mk_eq hak
      cases hfin
      rw [finEq_false_of_ne hne]
      exact Nat.le_add_right 1 _

theorem cellChanges0_ge_one_of_answer_flip {U S V : Nat} (q : OneProbeScheme0 U S V)
    (x : Fin U) (m₁ m₂ : Mem0 S V)
    (hflip : evalOneProbe0 q x m₁ ≠ evalOneProbe0 q x m₂) :
    1 ≤ cellChanges0 m₁ m₂ := by
  have hcell : m₁ (q.probeAddr x) ≠ m₂ (q.probeAddr x) := fun heq =>
    hflip (congrArg (q.probeAns x) heq)
  exact cellChangesGo0_ge_one_of_ne m₁ m₂ S (Nat.le_refl S) (q.probeAddr x) (q.probeAddr x).isLt hcell

def traceCellChangesFrom0 {S V : Nat} (m₀ : Mem0 S V) (rest : List (Mem0 S V)) : Nat :=
  match rest with
  | [] => 0
  | m₁ :: tail => cellChanges0 m₀ m₁ + traceCellChangesFrom0 m₁ tail

theorem oneProbe_answer_flip_forces_cell_mutation {U S V : Nat}
    (q : OneProbeScheme0 U S V) (x : Fin U) (m₁ m₂ : Mem0 S V)
    (hflip : evalOneProbe0 q x m₁ ≠ evalOneProbe0 q x m₂) :
    m₁ (q.probeAddr x) ≠ m₂ (q.probeAddr x) :=
  fun heq => hflip (congrArg (q.probeAns x) heq)

def EpochFlipsFrom0 {U S V : Nat} (q : OneProbeScheme0 U S V) (m₀ : Mem0 S V)
    (rest : List (Mem0 S V)) : Prop :=
  List.rec (motive := fun _ => Mem0 S V → Prop) (fun _ => True)
    (fun m₁ _ ih m => (∃ x : Fin U, evalOneProbe0 q x m ≠ evalOneProbe0 q x m₁) ∧ ih m₁)
    rest m₀

def EpochCellMutFrom0 {U S V : Nat} (q : OneProbeScheme0 U S V) (m₀ : Mem0 S V)
    (rest : List (Mem0 S V)) : Prop :=
  List.rec (motive := fun _ => Mem0 S V → Prop) (fun _ => True)
    (fun m₁ _ ih m => (∃ x : Fin U, m (q.probeAddr x) ≠ m₁ (q.probeAddr x)) ∧ ih m₁)
    rest m₀

theorem oneProbe_epoch_flips_force_cell_mutations {U S V : Nat} (q : OneProbeScheme0 U S V)
    (rest : List (Mem0 S V)) :
    ∀ (m₀ : Mem0 S V), EpochFlipsFrom0 q m₀ rest → EpochCellMutFrom0 q m₀ rest :=
  List.rec (motive := fun r => ∀ m₀ : Mem0 S V, EpochFlipsFrom0 q m₀ r → EpochCellMutFrom0 q m₀ r)
    (fun _ _ => trivial)
    (fun m₁ _ ih m₀ h =>
      ⟨Exists.rec (fun x hx => ⟨x, oneProbe_answer_flip_forces_cell_mutation q x m₀ m₁ hx⟩) h.1,
        ih m₁ h.2⟩)
    rest

theorem oneProbe_trace_cellChanges_ge_epochs {U S V : Nat} (q : OneProbeScheme0 U S V)
    (rest : List (Mem0 S V)) :
    ∀ (m₀ : Mem0 S V), EpochFlipsFrom0 q m₀ rest → rest.length ≤ traceCellChangesFrom0 m₀ rest := by
  induction rest with
  | nil => intro _ _; exact Nat.le_refl 0
  | cons m₁ tail ih =>
    intro m₀ hflips
    change tail.length + 1 ≤ cellChanges0 m₀ m₁ + traceCellChangesFrom0 m₁ tail
    match hflips.1 with
    | ⟨x, hflip⟩ =>
      have h1 : 1 ≤ cellChanges0 m₀ m₁ := cellChanges0_ge_one_of_answer_flip q x m₀ m₁ hflip
      have h2 : tail.length ≤ traceCellChangesFrom0 m₁ tail := ih m₁ hflips.2
      rw [Nat.add_comm tail.length 1]
      exact nat_add_le_add h1 h2

noncomputable def witnessMutTree0 : MutProbeTree0 2 2 Bool :=
  .read ⟨0, Nat.le.step Nat.le.refl⟩ fun v0 =>
    .write ⟨0, Nat.le.step Nat.le.refl⟩ ⟨1, Nat.le.refl⟩
      (.read ⟨0, Nat.le.step Nat.le.refl⟩ fun v0' =>
        .read ⟨1, Nat.le.refl⟩ fun v1 =>
          .done (Bool.rec (motive := fun _ => Bool) false (finEq0 v1 ⟨1, Nat.le.refl⟩) (finEq0 v0 v0')))

theorem witnessMutTree0_budget : HasProbeBudget0 3 witnessMutTree0 :=
  .read 2 _ _ fun _ =>
    .write 2 _ _ _
      (.read 1 _ _ fun _ =>
        .read 0 _ _ fun _ => .done 0 _)

theorem witnessMutTree0_compiled_sound_and_shallow :
    roDepth0 (compileReadOnly0 [] witnessMutTree0) = 2 ∧
    roDepth0 (compileReadOnly0 [] witnessMutTree0) ≤ 3 ∧
    NoReprobe0 [] (compileReadOnly0 [] witnessMutTree0) ∧
    (∀ m : Mem0 2 2, evalReadOnly0 (compileReadOnly0 [] witnessMutTree0) m =
      evalMutAnswer0 witnessMutTree0 m) :=
  ⟨rfl, compileReadOnly0_depth_le witnessMutTree0_budget [],
    compileReadOnly0_readOnce witnessMutTree0,
    fun m => compileReadOnly0_sound witnessMutTree0 m⟩

def witnessScheme0 : OneProbeScheme0 3 2 2 where
  probeAddr x := match x.val with
    | 0 => ⟨0, Nat.succ_pos 1⟩
    | _ + 1 => ⟨1, Nat.lt_succ_self 1⟩
  probeAns x v := match x.val with
    | 0 => finEq v ⟨1, Nat.lt_succ_self 1⟩
    | k + 1 =>
      match k with
      | 0 => finEq v ⟨1, Nat.lt_succ_self 1⟩
      | _ + 1 => finEq v ⟨0, Nat.succ_pos 1⟩

def witnessMem00 : Mem0 2 2 := fun _ => ⟨0, Nat.le.step Nat.le.refl⟩
noncomputable def witnessMem10 : Mem0 2 2 := writeMem0 witnessMem00 ⟨0, Nat.le.step Nat.le.refl⟩ ⟨1, Nat.le.refl⟩
noncomputable def witnessMem11 : Mem0 2 2 := writeMem0 witnessMem10 ⟨1, Nat.le.refl⟩ ⟨1, Nat.le.refl⟩
noncomputable def witnessMem01 : Mem0 2 2 := writeMem0 witnessMem11 ⟨0, Nat.le.step Nat.le.refl⟩ ⟨0, Nat.le.step Nat.le.refl⟩

noncomputable def witnessMiniTree0 : MutProbeTree0 1 2 Bool :=
  .write ⟨0, Nat.le.refl⟩ ⟨1, Nat.le.refl⟩
    (.read ⟨0, Nat.le.refl⟩ fun v => .done (finEq0 v ⟨1, Nat.le.refl⟩))

def witnessMiniMem0 : Mem0 1 2 := fun _ => ⟨0, Nat.le.step Nat.le.refl⟩

theorem cellProbe0_cleanState_certificate :
    (∀ {S V : Nat} {Ans : Type} (t : MutProbeTree0 S V Ans) (m : Mem0 S V),
      evalReadOnly0 (compileReadOnly0 [] t) m = evalMutAnswer0 t m) ∧
    (∀ {S V : Nat} {Ans : Type} {L : Nat} {t : MutProbeTree0 S V Ans},
      HasProbeBudget0 L t → ReadDepthLe0 L (compileReadOnly0 [] t)) ∧
    (∀ {S V : Nat} {Ans : Type} (t : MutProbeTree0 S V Ans),
      NoReprobe0 [] (compileReadOnly0 [] t)) ∧
    (∀ {U S V : Nat} (q : OneProbeScheme0 U S V) (x : Fin U) (m₁ m₂ : Mem0 S V),
      evalOneProbe0 q x m₁ ≠ evalOneProbe0 q x m₂ → m₁ (q.probeAddr x) ≠ m₂ (q.probeAddr x)) ∧
    (∀ {U S V : Nat} (q : OneProbeScheme0 U S V) (m₀ : Mem0 S V) (rest : List (Mem0 S V)),
      EpochFlipsFrom0 q m₀ rest → EpochCellMutFrom0 q m₀ rest) ∧
    (evalReadOnly0 (compileReadOnly0 [] witnessMiniTree0) witnessMiniMem0 = true ∧
      evalMutAnswer0 witnessMiniTree0 witnessMiniMem0 = true) :=
  ⟨fun t m => compileReadOnly0_sound t m,
    fun hb => compileReadOnly0_readDepthLe hb [],
    fun t => compileReadOnly0_readOnce t,
    fun q x m₁ m₂ hf => oneProbe_answer_flip_forces_cell_mutation q x m₁ m₂ hf,
    fun q m₀ rest hf => oneProbe_epoch_flips_force_cell_mutations q rest m₀ hf,
    ⟨rfl, rfl⟩⟩

theorem oneProbe_word_lt_four_incomplete_of_lt {U S V : Nat} (hV : V ≤ 3) (hlt : S < U)
    (q : OneProbeScheme0 U S V) :
    ¬ (∀ P : Fin U → Bool, ∃ m : Mem0 S V, ∀ x : Fin U, evalOneProbe0 q x m = P x) := by
  intro hfull
  match oneProbe_shared_cell_of_lt hlt q with
  | ⟨x₁, x₂, hne, haddr⟩ =>
    let C : Fin 2 → Fin U := fun i =>
      match i.val with
      | 0 => x₁
      | _ + 1 => x₂
    have hshared : ∀ i : Fin 2, q.probeAddr (C i) = q.probeAddr x₁ := fun i => by
      cases i with
      | mk vi hvi =>
        cases vi with
        | zero => rfl
        | succ vi' =>
          cases vi' with
          | zero => exact haddr.symm
          | succ _ =>
            exact False.elim (Nat.not_lt_zero _ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hvi)))
    have hcomp : ∀ P : Fin 2 → Bool, ∃ m : Mem0 S V, ∀ i : Fin 2, evalOneProbe0 q (C i) m = P i := by
      intro P
      let Pfull : Fin U → Bool := fun x =>
        match finEq x x₁ with
        | true => P ⟨0, Nat.succ_pos 1⟩
        | false => P ⟨1, Nat.lt_succ_self 1⟩
      match hfull Pfull with
      | ⟨m, hm⟩ =>
        refine ⟨m, fun i => ?_⟩
        cases i with
        | mk vi hvi =>
          cases vi with
          | zero =>
            have h0 := hm x₁
            have hr : finEq x₁ x₁ = true := (finEq_iff_eq x₁ x₁).mpr rfl
            change evalOneProbe0 q x₁ m = P ⟨0, Nat.succ_pos 1⟩
            rw [h0]
            change (match finEq x₁ x₁ with
              | true => P ⟨0, Nat.succ_pos 1⟩
              | false => P ⟨1, Nat.lt_succ_self 1⟩) = _
            rw [hr]
          | succ vi' =>
            cases vi' with
            | zero =>
              have h1 := hm x₂
              have hr : finEq x₂ x₁ = false := finEq_false_of_ne (fun heq => hne heq.symm)
              change evalOneProbe0 q x₂ m = P ⟨1, Nat.lt_succ_self 1⟩
              rw [h1]
              change (match finEq x₂ x₁ with
                | true => P ⟨0, Nat.succ_pos 1⟩
                | false => P ⟨1, Nat.lt_succ_self 1⟩) = _
              rw [hr]
            | succ _ =>
              exact False.elim (Nat.not_lt_zero _ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hvi)))
    have hbound := oneProbe_cluster_completeness_forces_word_domain q C (q.probeAddr x₁) hshared hcomp
    have h4 : 4 ≤ V := hbound
    have h43 : 4 ≤ 3 := Nat.le_trans h4 hV
    exact Nat.not_lt_zero 0 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h43)))

theorem oneProbe_ternary_capacity_separation (q : OneProbeScheme0 5 4 3) :
    2 ^ 5 < 3 ^ 4 ∧
    ¬ (∀ P : Fin 5 → Bool, ∃ m : Mem0 4 3, ∀ x : Fin 5, evalOneProbe0 q x m = P x) :=
  ⟨by decide, oneProbe_word_lt_four_incomplete_of_lt (Nat.le_refl 3) (Nat.lt_succ_self 4) q⟩

private def roLeafAns0 {S V : Nat} (r : ReadOnlyTree0 S V Bool) : Bool :=
  match r with
  | .leaf ans => ans
  | .probe _ _ => false

private theorem evalReadOnly0_eq_leafAns0 {S V : Nat} {r : ReadOnlyTree0 S V Bool}
    (h0 : ReadDepthLe0 0 r) (m : Mem0 S V) : evalReadOnly0 r m = roLeafAns0 r :=
  ReadDepthLe0.rec
    (motive := fun L r _ => L = 0 → evalReadOnly0 r m = roLeafAns0 r)
    (fun _ _ _ => rfl)
    (fun _ _ _ _ _ h => False.elim (Nat.noConfusion h))
    h0 rfl

private theorem readDepthOne_probe_zero {S V : Nat} {addr : Fin S}
    {cont : Fin V → ReadOnlyTree0 S V Bool}
    (h1 : ReadDepthLe0 1 (.probe addr cont)) (v : Fin V) : ReadDepthLe0 0 (cont v) :=
  ReadDepthLe0.rec
    (motive := fun L r _ => L = 1 →
      ReadOnlyTree0.rec (motive := fun _ => Prop)
        (fun _ => True)
        (fun _ c _ => ∀ w : Fin V, ReadDepthLe0 0 (c w))
        r)
    (fun _ _ _ => trivial)
    (fun _ _ c hcont _ hL =>
      Nat.noConfusion hL (fun hL0 =>
        Eq.rec (motive := fun n _ => ∀ w : Fin V, ReadDepthLe0 n (c w)) hcont hL0))
    h1 rfl v

def readDepthOneToScheme0 {U S V : Nat} (c₀ : Fin S) (rs : Fin U → ReadOnlyTree0 S V Bool) :
    OneProbeScheme0 U S V where
  probeAddr x := match rs x with
    | .leaf _ => c₀
    | .probe addr _ => addr
  probeAns x v := match rs x with
    | .leaf ans => ans
    | .probe _ cont => roLeafAns0 (cont v)

theorem readDepthOne_to_oneProbe0 {U S V : Nat} (c₀ : Fin S)
    (rs : Fin U → ReadOnlyTree0 S V Bool) (hd : ∀ x : Fin U, ReadDepthLe0 1 (rs x)) :
    ∀ (x : Fin U) (m : Mem0 S V),
      evalOneProbe0 (readDepthOneToScheme0 c₀ rs) x m = evalReadOnly0 (rs x) m := by
  intro x m
  have hx := hd x
  unfold evalOneProbe0 readDepthOneToScheme0
  dsimp only
  cases hr : rs x with
  | leaf ans => rfl
  | probe addr cont =>
    rw [hr] at hx
    exact (evalReadOnly0_eq_leafAns0 (readDepthOne_probe_zero hx (m addr)) m).symm

theorem witnessScheme0_epoch_flips :
    EpochFlipsFrom0 witnessScheme0 witnessMem00 [witnessMem10, witnessMem11, witnessMem01] :=
  ⟨⟨⟨0, Nat.succ_pos 2⟩, fun h => false_ne_true0 h⟩,
    ⟨⟨1, Nat.le.step (Nat.le_refl 2)⟩, fun h => false_ne_true0 h⟩,
    ⟨⟨0, Nat.succ_pos 2⟩, fun h => false_ne_true0 h.symm⟩,
    trivial⟩

def witnessPack4Scheme : OneProbeScheme0 2 1 4 where
  probeAddr _ := ⟨0, Nat.succ_pos 0⟩
  probeAns x v := match x.val with
    | 0 => match v.val with
      | 0 => false
      | 1 => true
      | 2 => false
      | _ => true
    | _ + 1 => match v.val with
      | 0 => false
      | 1 => false
      | 2 => true
      | _ => true

private def pack4Val (b0 b1 : Bool) : Fin 4 :=
  match b0 with
  | false =>
    match b1 with
    | false => ⟨0, Nat.succ_pos 3⟩
    | true => ⟨2, Nat.le.step (Nat.le_refl 3)⟩
  | true =>
    match b1 with
    | false => ⟨1, Nat.le.step (Nat.le.step (Nat.le_refl 2))⟩
    | true => ⟨3, Nat.lt_succ_self 3⟩

theorem witnessPack4_complete :
    (∀ i : Fin 2, witnessPack4Scheme.probeAddr i = ⟨0, Nat.succ_pos 0⟩) ∧
    (∀ P : Fin 2 → Bool, ∃ m : Mem0 1 4,
      ∀ i : Fin 2, evalOneProbe0 witnessPack4Scheme i m = P i) ∧
    2 ^ 2 ≤ 4 := by
  have hshared : ∀ i : Fin 2, witnessPack4Scheme.probeAddr i = ⟨0, Nat.succ_pos 0⟩ := fun _ => rfl
  have hcomp : ∀ P : Fin 2 → Bool, ∃ m : Mem0 1 4,
      ∀ i : Fin 2, evalOneProbe0 witnessPack4Scheme i m = P i := by
    intro P
    refine ⟨fun _ => pack4Val (P ⟨0, Nat.succ_pos 1⟩) (P ⟨1, Nat.lt_succ_self 1⟩), fun i => ?_⟩
    cases i with
    | mk vi hvi =>
      cases vi with
      | zero =>
        change witnessPack4Scheme.probeAns ⟨0, Nat.succ_pos 1⟩
          (pack4Val (P ⟨0, Nat.succ_pos 1⟩) (P ⟨1, Nat.lt_succ_self 1⟩)) = P ⟨0, Nat.succ_pos 1⟩
        cases P ⟨0, Nat.succ_pos 1⟩ <;> cases P ⟨1, Nat.lt_succ_self 1⟩ <;> rfl
      | succ vi' =>
        cases vi' with
        | zero =>
          change witnessPack4Scheme.probeAns ⟨1, Nat.lt_succ_self 1⟩
            (pack4Val (P ⟨0, Nat.succ_pos 1⟩) (P ⟨1, Nat.lt_succ_self 1⟩)) = P ⟨1, Nat.lt_succ_self 1⟩
          cases P ⟨0, Nat.succ_pos 1⟩ <;> cases P ⟨1, Nat.lt_succ_self 1⟩ <;> rfl
        | succ _ =>
          exact False.elim (Nat.not_lt_zero _ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hvi)))
  exact ⟨hshared, hcomp,
    oneProbe_cluster_completeness_forces_word_domain witnessPack4Scheme (fun i => i)
      ⟨0, Nat.succ_pos 0⟩ hshared hcomp⟩

theorem witnessScheme0_controls :
    EpochFlipsFrom0 witnessScheme0 witnessMem00 [witnessMem10, witnessMem11, witnessMem01] ∧
    traceCellChangesFrom0 witnessMem00 [witnessMem10, witnessMem11, witnessMem01] = 3 ∧
    ¬ (∀ P : Fin 3 → Bool, ∃ m : Mem0 2 2, ∀ x : Fin 3, evalOneProbe0 witnessScheme0 x m = P x) :=
  ⟨witnessScheme0_epoch_flips, rfl,
    oneProbe_binary_memory_incomplete_of_lt (Nat.lt_succ_self 2) witnessScheme0⟩

theorem cellProbe0_master_certificate :
    (∀ {S V : Nat} {Ans : Type} {L : Nat} (t : MutProbeTree0 S V Ans),
      HasProbeBudget0 L t →
      roDepth0 (compileReadOnly0 [] t) ≤ L ∧
      NoReprobe0 [] (compileReadOnly0 [] t) ∧
      (∀ m : Mem0 S V, evalReadOnly0 (compileReadOnly0 [] t) m = evalMutAnswer0 t m)) ∧
    (∀ {U S V : Nat} (c₀ : Fin S) (rs : Fin U → ReadOnlyTree0 S V Bool),
      (∀ x : Fin U, ReadDepthLe0 1 (rs x)) →
      ∀ (x : Fin U) (m : Mem0 S V),
        evalOneProbe0 (readDepthOneToScheme0 c₀ rs) x m = evalReadOnly0 (rs x) m) ∧
    (∀ {U S V : Nat}, S < U → ∀ (q : OneProbeScheme0 U S V),
      ∃ x₁ x₂ : Fin U, x₁ ≠ x₂ ∧ q.probeAddr x₁ = q.probeAddr x₂) ∧
    (∀ {U S V k : Nat} (q : OneProbeScheme0 U S V) (C : Fin k → Fin U) (c : Fin S),
      (∀ i : Fin k, q.probeAddr (C i) = c) →
      (∀ P : Fin k → Bool, ∃ m : Mem0 S V, ∀ i : Fin k, evalOneProbe0 q (C i) m = P i) →
      2 ^ k ≤ V) ∧
    (∀ (q : OneProbeScheme0 5 4 3),
      2 ^ 5 < 3 ^ 4 ∧
      ¬ (∀ P : Fin 5 → Bool, ∃ m : Mem0 4 3, ∀ x : Fin 5, evalOneProbe0 q x m = P x)) ∧
    (∀ {U S V : Nat} (q : OneProbeScheme0 U S V) (m₀ : Mem0 S V) (rest : List (Mem0 S V)),
      EpochFlipsFrom0 q m₀ rest → rest.length ≤ traceCellChangesFrom0 m₀ rest) ∧
    (HasProbeBudget0 3 witnessMutTree0 ∧ roDepth0 (compileReadOnly0 [] witnessMutTree0) = 2) ∧
    (EpochFlipsFrom0 witnessScheme0 witnessMem00 [witnessMem10, witnessMem11, witnessMem01] ∧
      traceCellChangesFrom0 witnessMem00 [witnessMem10, witnessMem11, witnessMem01] = 3) :=
  ⟨fun t hb => ⟨compileReadOnly0_depth_le hb [], compileReadOnly0_readOnce t,
      fun m => compileReadOnly0_sound t m⟩,
    fun c₀ rs hd => readDepthOne_to_oneProbe0 c₀ rs hd,
    fun hlt q => oneProbe_shared_cell_of_lt hlt q,
    fun q C c hs hc => oneProbe_cluster_completeness_forces_word_domain q C c hs hc,
    fun q => oneProbe_ternary_capacity_separation q,
    fun q m₀ rest hf => oneProbe_trace_cellChanges_ge_epochs q rest m₀ hf,
    ⟨witnessMutTree0_budget, rfl⟩,
    ⟨witnessScheme0_epoch_flips, rfl⟩⟩

assert_zero_axioms compileReadOnly0_sound
assert_zero_axioms compileReadOnly0_readDepthLe
assert_zero_axioms compileReadOnly0_depth_le
assert_zero_axioms compileReadOnly0_readOnce
assert_zero_axioms readDepthOne_to_oneProbe0
assert_zero_axioms pigeonhole0
assert_zero_axioms oneProbe_shared_cell_of_lt
assert_zero_axioms oneProbe_cluster_completeness_forces_word_domain
assert_zero_axioms oneProbe_binary_memory_incomplete_of_lt
assert_zero_axioms oneProbe_word_lt_four_incomplete_of_lt
assert_zero_axioms oneProbe_ternary_capacity_separation
assert_zero_axioms cellChanges0_ge_one_of_answer_flip
assert_zero_axioms oneProbe_trace_cellChanges_ge_epochs
assert_zero_axioms witnessMutTree0_compiled_sound_and_shallow
assert_zero_axioms witnessScheme0_epoch_flips
assert_zero_axioms witnessPack4_complete
assert_zero_axioms witnessScheme0_controls
assert_zero_axioms oneProbe_answer_flip_forces_cell_mutation
assert_zero_axioms oneProbe_epoch_flips_force_cell_mutations
assert_zero_axioms cellProbe0_cleanState_certificate
assert_zero_axioms cellProbe0_master_certificate

end PhysProof.Complexity.CellProbeCleanRoom0
