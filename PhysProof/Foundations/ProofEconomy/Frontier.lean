import Mathlib.Data.Set.Finite.List
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Problem Frontier (difficulty is unbounded) — Slide 8 of Tao's Math 2.0 lecture as a pigeonhole theorem, with its converse and with what the pigeonhole does not say. -/

set_option linter.style.longLine false

namespace PhysProof.ProofEconomy

variable {α S : Type*}

def Provable (concl : List α → Option S) (s : S) : Prop := ∃ π, concl π = some s

def ProvableWithin (concl : List α → Option S) (k : ℕ) (s : S) : Prop :=
  ∃ π : List α, π.length ≤ k ∧ concl π = some s

theorem ProvableWithin.provable {concl : List α → Option S} {k : ℕ} {s : S}
    (h : ProvableWithin concl k s) : Provable concl s :=
  let ⟨π, _, hπ⟩ := h; ⟨π, hπ⟩

theorem ProvableWithin.mono {concl : List α → Option S} {k k' : ℕ} (hk : k ≤ k') {s : S}
    (h : ProvableWithin concl k s) : ProvableWithin concl k' s :=
  let ⟨π, hl, hπ⟩ := h; ⟨π, hl.trans hk, hπ⟩

theorem reach_mono {concl : List α → Option S} {k k' : ℕ} (hk : k ≤ k') :
    {s | ProvableWithin concl k s} ⊆ {s | ProvableWithin concl k' s} :=
  fun _ h => h.mono hk

theorem frontier_antitone {concl : List α → Option S} {k k' : ℕ} (hk : k ≤ k') :
    {s | Provable concl s ∧ ¬ ProvableWithin concl k' s} ⊆
      {s | Provable concl s ∧ ¬ ProvableWithin concl k s} :=
  fun _ ⟨hp, hn⟩ => ⟨hp, fun h => hn (h.mono hk)⟩

theorem unbounded_imp_infinite {concl : List α → Option S}
    (h : ∀ k, ∃ s, Provable concl s ∧ ¬ ProvableWithin concl k s) :
    {s | Provable concl s}.Infinite := by
  intro hfin
  classical
  let f : S → ℕ := fun s => if hs : Provable concl s then (Classical.choose hs).length else 0
  obtain ⟨K, hK⟩ := (hfin.image f).bddAbove
  obtain ⟨s, hs, hn⟩ := h K
  apply hn
  refine ⟨Classical.choose hs, ?_, Classical.choose_spec hs⟩
  have hfs : f s ≤ K := hK ⟨s, hs, rfl⟩
  simpa [f, dif_pos hs] using hfs

theorem provable_infinite_iff_range_infinite (concl : List α → Option S) :
    {s | Provable concl s}.Infinite ↔ (Set.range concl).Infinite := by
  have hEq : {s | Provable concl s} = Option.some ⁻¹' Set.range concl := by
    ext s
    simp [Provable, Set.mem_range]
  constructor
  · intro h hfin
    exact h (hEq ▸ hfin.preimage (Option.some_injective S).injOn)
  · intro h hfin
    apply h
    have hsub : Set.range concl ⊆ insert none (Option.some '' {s | Provable concl s}) := by
      rintro _ ⟨π, rfl⟩
      cases hc : concl π with
      | none => exact Or.inl rfl
      | some s => exact Or.inr ⟨s, ⟨π, hc⟩, rfl⟩
    exact ((hfin.image _).insert none).subset hsub

theorem schedule_eventually_reaches {concl : List α → Option S}
    (budget : ℕ → ℕ) (hb : ∀ k, ∃ t, k ≤ budget t) {s : S} (hs : Provable concl s) :
    ∃ t, ProvableWithin concl (budget t) s := by
  obtain ⟨π, hπ⟩ := hs
  obtain ⟨t, ht⟩ := hb π.length
  exact ⟨t, π, ht, hπ⟩

theorem schedule_reach_iUnion {concl : List α → Option S}
    (budget : ℕ → ℕ) (hb : ∀ k, ∃ t, k ≤ budget t) :
    (⋃ t, {s | ProvableWithin concl (budget t) s}) = {s | Provable concl s} := by
  ext s
  simp only [Set.mem_iUnion, Set.mem_setOf_eq]
  exact ⟨fun ⟨_, h⟩ => h.provable, fun hs => schedule_eventually_reaches budget hb hs⟩

variable [Finite α]

theorem provableWithin_finite (concl : List α → Option S) (k : ℕ) :
    {s | ProvableWithin concl k s}.Finite := by
  have hL : {l : List α | l.length ≤ k}.Finite := List.finite_length_le α k
  have hsub : {s | ProvableWithin concl k s} ⊆ Option.some ⁻¹' (concl '' {l | l.length ≤ k}) := by
    rintro s ⟨π, hπ, hc⟩
    exact ⟨π, hπ, hc⟩
  exact ((hL.image concl).preimage (Option.some_injective S).injOn).subset hsub

theorem frontier_infinite {concl : List α → Option S} (hinf : {s | Provable concl s}.Infinite)
    (k : ℕ) : {s | Provable concl s ∧ ¬ ProvableWithin concl k s}.Infinite := by
  have := hinf.diff (provableWithin_finite concl k)
  convert this using 1 <;> ext s <;> simp

theorem difficulty_unbounded {concl : List α → Option S} (hinf : {s | Provable concl s}.Infinite)
    (k : ℕ) : ∃ s, Provable concl s ∧ ¬ ProvableWithin concl k s :=
  (frontier_infinite hinf k).nonempty

theorem difficulty_unbounded_iff_infinite {concl : List α → Option S} :
    (∀ k, ∃ s, Provable concl s ∧ ¬ ProvableWithin concl k s) ↔
      {s | Provable concl s}.Infinite :=
  ⟨unbounded_imp_infinite, fun h k => difficulty_unbounded h k⟩

theorem reach_extends_without_end {concl : List α → Option S}
    (hinf : {s | Provable concl s}.Infinite) (k : ℕ) :
    ∃ k' > k, ∃ s, ProvableWithin concl k' s ∧ ¬ ProvableWithin concl k s := by
  obtain ⟨s, ⟨π, hπ⟩, hnot⟩ := difficulty_unbounded hinf k
  have hlen : k < π.length := by
    by_contra hle
    exact hnot ⟨π, not_lt.1 hle, hπ⟩
  exact ⟨π.length, hlen, s, ⟨π, le_rfl, hπ⟩, hnot⟩

theorem reach_extends_iff_infinite {concl : List α → Option S} :
    (∀ k, ∃ k' > k, ∃ s, ProvableWithin concl k' s ∧ ¬ ProvableWithin concl k s) ↔
      {s | Provable concl s}.Infinite := by
  refine ⟨fun h => unbounded_imp_infinite fun k => ?_, fun h k => reach_extends_without_end h k⟩
  obtain ⟨k', -, s, hs, hn⟩ := h k
  exact ⟨s, hs.provable, hn⟩

theorem budget_never_exhausts {concl : List α → Option S}
    (hinf : {s | Provable concl s}.Infinite) (budget : ℕ → ℕ) (t : ℕ) :
    {s | Provable concl s ∧ ¬ ProvableWithin concl (budget t) s}.Infinite :=
  frontier_infinite hinf (budget t)

theorem bounded_schedule_misses_infinitely_many {concl : List α → Option S}
    (hinf : {s | Provable concl s}.Infinite) (budget : ℕ → ℕ) (B : ℕ)
    (hB : ∀ t, budget t ≤ B) :
    {s | Provable concl s ∧ ∀ t, ¬ ProvableWithin concl (budget t) s}.Infinite := by
  refine (frontier_infinite hinf B).mono ?_
  rintro s ⟨hp, hn⟩
  exact ⟨hp, fun t h => hn (h.mono (hB t))⟩

theorem schedule_reaches_all_iff_unbounded {concl : List α → Option S}
    (hinf : {s | Provable concl s}.Infinite) (budget : ℕ → ℕ) :
    (∀ s, Provable concl s → ∃ t, ProvableWithin concl (budget t) s) ↔
      ∀ k, ∃ t, k ≤ budget t := by
  refine ⟨fun h => ?_, fun hb _ hs => schedule_eventually_reaches budget hb hs⟩
  by_contra hne
  push Not at hne
  obtain ⟨B, hB⟩ := hne
  obtain ⟨s, hs, hn⟩ :=
    (bounded_schedule_misses_infinitely_many hinf budget B fun t => (hB t).le).nonempty
  obtain ⟨t, ht⟩ := h s hs
  exact hn t ht

def unaryConcl : List Unit → Option ℕ := fun l => some l.length

theorem unary_provableWithin_iff (k n : ℕ) : ProvableWithin unaryConcl k n ↔ n ≤ k := by
  constructor
  · rintro ⟨π, hπ, hc⟩
    simp only [unaryConcl, Option.some.injEq] at hc
    omega
  · intro h
    exact ⟨List.replicate n (), by simpa using h, by simp [unaryConcl]⟩

theorem unary_provable_infinite : {n | Provable unaryConcl n}.Infinite := by
  have : {n | Provable unaryConcl n} = Set.univ := by
    ext n
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact ⟨List.replicate n (), by simp [unaryConcl]⟩
  rw [this]
  exact Set.infinite_univ

example (k : ℕ) : ∃ n, Provable unaryConcl n ∧ ¬ ProvableWithin unaryConcl k n :=
  difficulty_unbounded unary_provable_infinite k

example : ¬ {n | Provable (fun _ : List Unit => (none : Option ℕ)) n}.Infinite := by
  intro h
  apply h
  have : {n | Provable (fun _ : List Unit => (none : Option ℕ)) n} = ∅ := by
    ext n
    simp [Provable]
  rw [this]
  exact Set.finite_empty

def natConcl : List ℕ → Option ℕ
  | [n] => some n
  | _ => none

theorem natConcl_provableWithin_one (n : ℕ) : ProvableWithin natConcl 1 n :=
  ⟨[n], le_rfl, rfl⟩

theorem natConcl_provable_infinite : {n | Provable natConcl n}.Infinite := by
  have : {n | Provable natConcl n} = Set.univ := by
    ext n
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact ⟨[n], rfl⟩
  rw [this]
  exact Set.infinite_univ

theorem natConcl_infinite_not_unbounded :
    {n | Provable natConcl n}.Infinite ∧
      ¬ ∀ k, ∃ n, Provable natConcl n ∧ ¬ ProvableWithin natConcl k n := by
  refine ⟨natConcl_provable_infinite, fun h => ?_⟩
  obtain ⟨n, -, hn⟩ := h 1
  exact hn (natConcl_provableWithin_one n)

def evenConcl : List Unit → Option ℕ := fun l => if l.length % 2 = 0 then some l.length else none

theorem evenConcl_no_new_at_odd (m n : ℕ) :
    ProvableWithin evenConcl (2 * m + 1) n → ProvableWithin evenConcl (2 * m) n := by
  rintro ⟨π, hπ, hc⟩
  refine ⟨π, ?_, hc⟩
  simp only [evenConcl] at hc
  split_ifs at hc with h
  omega

theorem evenConcl_provable_iff (n : ℕ) : Provable evenConcl n ↔ n % 2 = 0 := by
  constructor
  · rintro ⟨π, hc⟩
    simp only [evenConcl] at hc
    split_ifs at hc with h
    simp only [Option.some.injEq] at hc
    omega
  · intro h
    exact ⟨List.replicate n (), by simp [evenConcl, h]⟩

theorem evenConcl_provable_infinite : {n | Provable evenConcl n}.Infinite := by
  refine Set.infinite_of_not_bddAbove fun ⟨b, hb⟩ => ?_
  have := hb (show 2 * (b + 1) ∈ {n | Provable evenConcl n} from
    (evenConcl_provable_iff _).2 (by omega))
  omega

theorem evenConcl_in_scope_but_stalls :
    {n | Provable evenConcl n}.Infinite ∧
      (∀ k, ∃ n, Provable evenConcl n ∧ ¬ ProvableWithin evenConcl k n) ∧
      ∀ m, {n | ProvableWithin evenConcl (2 * m + 1) n ∧ ¬ ProvableWithin evenConcl (2 * m) n} = ∅ := by
  refine ⟨evenConcl_provable_infinite, fun k => difficulty_unbounded evenConcl_provable_infinite k,
    fun m => ?_⟩
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
  exact evenConcl_no_new_at_odd m n

def echoConcl : List Bool → Option (List Bool)
  | [] => none
  | _ :: l => some l

theorem echo_provableWithin_iff (k : ℕ) (s : List Bool) :
    ProvableWithin echoConcl k s ↔ s.length + 1 ≤ k := by
  constructor
  · rintro ⟨π, hπ, hc⟩
    cases π with
    | nil => simp [echoConcl] at hc
    | cons b l =>
      simp only [echoConcl, Option.some.injEq] at hc
      subst hc
      simpa using hπ
  · intro h
    exact ⟨true :: s, by simpa using h, rfl⟩

theorem echo_provable_infinite : {s | Provable echoConcl s}.Infinite := by
  have : {s | Provable echoConcl s} = Set.univ := by
    ext s
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact ⟨true :: s, rfl⟩
  rw [this]
  exact Set.infinite_univ

example : ∀ t : ℕ, ¬ ProvableWithin unaryConcl ((fun _ : ℕ => 5) t) 6 := fun _ h => by
  have := (unary_provableWithin_iff 5 6).1 h; omega

example : ¬ ∀ n, Provable unaryConcl n → ∃ t, ProvableWithin unaryConcl ((fun _ : ℕ => 5) t) n :=
  fun h => by
    have := (schedule_reaches_all_iff_unbounded unary_provable_infinite (fun _ : ℕ => 5)).1 h 6
    obtain ⟨_, ht⟩ := this
    simp at ht

example : ProvableWithin unaryConcl 5 3 := (unary_provableWithin_iff 5 3).2 (by omega)
example : ¬ ProvableWithin unaryConcl 5 6 := fun h => by
  have := (unary_provableWithin_iff 5 6).1 h; omega

example {concl : List α → Option S} (hinf : {s | Provable concl s}.Infinite)
    (budget : ℕ → ℕ) (t : ℕ) :
    budget_never_exhausts hinf budget t = frontier_infinite hinf (budget t) := rfl

example (k : ℕ) : ∃ s, Provable echoConcl s ∧ ¬ ProvableWithin echoConcl k s :=
  difficulty_unbounded echo_provable_infinite k

example : ProvableWithin echoConcl 3 [true, false] := (echo_provableWithin_iff 3 _).2 (by simp)
example : ¬ ProvableWithin echoConcl 2 [true, false] := fun h => by
  have := (echo_provableWithin_iff 2 _).1 h; simp at this

example : ∃ t, ProvableWithin unaryConcl (id t) 7 :=
  schedule_eventually_reaches id (fun k => ⟨k, le_rfl⟩) ⟨List.replicate 7 (), by simp [unaryConcl]⟩

end PhysProof.ProofEconomy

namespace PhysProof.ProofEconomy
assert_no_sorry ProvableWithin.provable
assert_no_sorry ProvableWithin.mono
assert_no_sorry reach_mono
assert_no_sorry frontier_antitone
assert_no_sorry unbounded_imp_infinite
assert_no_sorry provable_infinite_iff_range_infinite
assert_no_sorry schedule_eventually_reaches
assert_no_sorry schedule_reach_iUnion
assert_no_sorry provableWithin_finite
assert_no_sorry frontier_infinite
assert_no_sorry difficulty_unbounded
assert_no_sorry difficulty_unbounded_iff_infinite
assert_no_sorry reach_extends_without_end
assert_no_sorry reach_extends_iff_infinite
assert_no_sorry budget_never_exhausts
assert_no_sorry bounded_schedule_misses_infinitely_many
assert_no_sorry schedule_reaches_all_iff_unbounded
assert_no_sorry unary_provableWithin_iff
assert_no_sorry unary_provable_infinite
assert_no_sorry natConcl_provableWithin_one
assert_no_sorry natConcl_provable_infinite
assert_no_sorry natConcl_infinite_not_unbounded
assert_no_sorry evenConcl_no_new_at_odd
assert_no_sorry evenConcl_provable_iff
assert_no_sorry evenConcl_provable_infinite
assert_no_sorry evenConcl_in_scope_but_stalls
assert_no_sorry echo_provableWithin_iff
assert_no_sorry echo_provable_infinite
assert_pure_kernel ProvableWithin.provable
assert_pure_kernel ProvableWithin.mono
assert_pure_kernel reach_mono
assert_pure_kernel frontier_antitone
assert_pure_kernel unbounded_imp_infinite
assert_pure_kernel provable_infinite_iff_range_infinite
assert_pure_kernel schedule_eventually_reaches
assert_pure_kernel schedule_reach_iUnion
assert_pure_kernel provableWithin_finite
assert_pure_kernel frontier_infinite
assert_pure_kernel difficulty_unbounded
assert_pure_kernel difficulty_unbounded_iff_infinite
assert_pure_kernel reach_extends_without_end
assert_pure_kernel reach_extends_iff_infinite
assert_pure_kernel budget_never_exhausts
assert_pure_kernel bounded_schedule_misses_infinitely_many
assert_pure_kernel schedule_reaches_all_iff_unbounded
assert_pure_kernel unary_provableWithin_iff
assert_pure_kernel unary_provable_infinite
assert_pure_kernel natConcl_provableWithin_one
assert_pure_kernel natConcl_provable_infinite
assert_pure_kernel natConcl_infinite_not_unbounded
assert_pure_kernel evenConcl_no_new_at_odd
assert_pure_kernel evenConcl_provable_iff
assert_pure_kernel evenConcl_provable_infinite
assert_pure_kernel evenConcl_in_scope_but_stalls
assert_pure_kernel echo_provableWithin_iff
assert_pure_kernel echo_provable_infinite
end PhysProof.ProofEconomy
