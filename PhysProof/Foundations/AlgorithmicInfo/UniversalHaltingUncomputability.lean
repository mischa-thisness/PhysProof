import Mathlib.Computability.Halting
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic
import PhysProof.Util.AssertPureKernel

/-! Universal Halting Uncomputability — If a binary single-valued prefix-free R.E. machine is prefix-universal, its halting probability lies in (0, 1) and is not a computable real. -/

set_option linter.style.longLine false

namespace PhysProof.AlgorithmicInfo

open Nat.Partrec (Code)
open Nat.Partrec.Code
open Encodable Denumerable

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure PrefixFreeREMachine where
  outputs : List Bool → ℕ → Prop
  enumerable : REPred fun n => ∃ (p : List Bool) (i : ℕ),
    Encodable.encode (p.map Bool.toNat, i) = n ∧ outputs p i
  prefix_free : ∀ ⦃p q i j⦄, outputs p i → outputs q j → p <+: q → p = q ∧ i = j

def PrefixFreeREMachine.halts (U : PrefixFreeREMachine) (p : List Bool) : Prop :=
  ∃ i : ℕ, U.outputs p i

def PrefixFreeREMachine.IsUniversal (U : PrefixFreeREMachine) : Prop :=
  ∀ V : PrefixFreeREMachine, ∃ c : List Bool,
    (∀ p i, U.outputs (c ++ p) i ↔ V.outputs p i) ∧
    (∀ p, p <+: c → U.halts p → p = c)

open Classical in
noncomputable def PrefixFreeREMachine.haltingProb (U : PrefixFreeREMachine) : ℝ :=
  ∑' p : List Bool, if U.halts p then (2⁻¹ : ℝ) ^ p.length else 0

def IsComputableReal (x : ℝ) : Prop :=
  ∃ (num : ℕ → ℤ) (den : ℕ → ℕ) (M : ℕ → ℕ),
    Computable num ∧ Computable den ∧ Computable M ∧
    ∀ k : ℕ, 0 < den (M k) ∧ |(num (M k) : ℝ) / (den (M k) : ℝ) - x| ≤ (2⁻¹ : ℝ) ^ k

private lemma kraft_finset_le_one :
    ∀ (L : ℕ) (S : Finset (List Bool)),
      (∀ p ∈ S, ∀ q ∈ S, p <+: q → p = q) →
      (∀ p ∈ S, p.length ≤ L) →
      ∑ p ∈ S, (2⁻¹ : ℝ) ^ p.length ≤ 1 := by
  intro L
  induction L with
  | zero =>
    intro S _ hlen
    by_cases hne : ([] : List Bool) ∈ S
    · have hS : S = {[]} := by
        ext p
        simp only [Finset.mem_singleton]
        exact ⟨fun hp => List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (hlen p hp)),
          fun hp => hp ▸ hne⟩
      rw [hS]
      simp
    · have hS : S = ∅ := by
        ext p
        simp only [Finset.notMem_empty, iff_false]
        intro hp
        exact hne (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (hlen p hp)) ▸ hp)
      rw [hS]
      simp
  | succ L ih =>
    intro S hpf hlen
    by_cases hnil : ([] : List Bool) ∈ S
    · have hS : S = {[]} := by
        ext p
        simp only [Finset.mem_singleton]
        exact ⟨fun hp => (hpf [] hnil p hp (List.nil_prefix)).symm, fun hp => hp ▸ hnil⟩
      rw [hS]
      simp
    · let S0 : Finset (List Bool) :=
        (S.filter (fun p => p.head? == some false)).image List.tail
      let S1 : Finset (List Bool) :=
        (S.filter (fun p => p.head? == some true)).image List.tail
      have hmem0 : ∀ t, t ∈ S0 ↔ (false :: t) ∈ S := by
        intro t
        simp only [S0, Finset.mem_image, Finset.mem_filter, beq_iff_eq]
        constructor
        · rintro ⟨q, ⟨hqS, hqhead⟩, rfl⟩
          cases q with
          | nil => simp at hqhead
          | cons b r =>
            simp only [List.head?_cons, Option.some.injEq] at hqhead
            subst hqhead
            simpa using hqS
        · intro ht
          exact ⟨false :: t, ⟨ht, rfl⟩, rfl⟩
      have hmem1 : ∀ t, t ∈ S1 ↔ (true :: t) ∈ S := by
        intro t
        simp only [S1, Finset.mem_image, Finset.mem_filter, beq_iff_eq]
        constructor
        · rintro ⟨q, ⟨hqS, hqhead⟩, rfl⟩
          cases q with
          | nil => simp at hqhead
          | cons b r =>
            simp only [List.head?_cons, Option.some.injEq] at hqhead
            subst hqhead
            simpa using hqS
        · intro ht
          exact ⟨true :: t, ⟨ht, rfl⟩, rfl⟩
      have hS_eq : S = S0.image (List.cons false) ∪ S1.image (List.cons true) := by
        ext p
        simp only [Finset.mem_union, Finset.mem_image]
        constructor
        · intro hp
          cases p with
          | nil => exact absurd hp hnil
          | cons b t =>
            cases b
            · exact Or.inl ⟨t, (hmem0 t).mpr hp, rfl⟩
            · exact Or.inr ⟨t, (hmem1 t).mpr hp, rfl⟩
        · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
          · exact (hmem0 t).mp ht
          · exact (hmem1 t).mp ht
      have hdisj : Disjoint (S0.image (List.cons false)) (S1.image (List.cons true)) := by
        rw [Finset.disjoint_left]
        intro p hp0 hp1
        rcases Finset.mem_image.mp hp0 with ⟨t0, _, rfl⟩
        rcases Finset.mem_image.mp hp1 with ⟨t1, _, h1⟩
        cases h1
      have hsum :
          ∑ p ∈ S, (2⁻¹ : ℝ) ^ p.length =
            (2⁻¹ : ℝ) * (∑ t ∈ S0, (2⁻¹ : ℝ) ^ t.length) +
            (2⁻¹ : ℝ) * (∑ t ∈ S1, (2⁻¹ : ℝ) ^ t.length) := by
        rw [hS_eq, Finset.sum_union hdisj,
          Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2),
          Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2),
          Finset.mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun t _ => ?_
          simp [pow_succ']
        · refine Finset.sum_congr rfl fun t _ => ?_
          simp [pow_succ']
      have h0 : ∑ t ∈ S0, (2⁻¹ : ℝ) ^ t.length ≤ 1 := by
        apply ih S0
        · intro p hp q hq hpq
          have := hpf (false :: p) ((hmem0 p).mp hp) (false :: q) ((hmem0 q).mp hq)
            (List.cons_prefix_cons.mpr ⟨rfl, hpq⟩)
          exact (List.cons.inj this).2
        · intro p hp
          have := hlen (false :: p) ((hmem0 p).mp hp)
          simp only [List.length_cons] at this
          omega
      have h1 : ∑ t ∈ S1, (2⁻¹ : ℝ) ^ t.length ≤ 1 := by
        apply ih S1
        · intro p hp q hq hpq
          have := hpf (true :: p) ((hmem1 p).mp hp) (true :: q) ((hmem1 q).mp hq)
            (List.cons_prefix_cons.mpr ⟨rfl, hpq⟩)
          exact (List.cons.inj this).2
        · intro p hp
          have := hlen (true :: p) ((hmem1 p).mp hp)
          simp only [List.length_cons] at this
          omega
      rw [hsum]
      linarith

private lemma kraft_finset_of_prefix_free (S : Finset (List Bool))
    (hpf : ∀ p ∈ S, ∀ q ∈ S, p <+: q → p = q) :
    ∑ p ∈ S, (2⁻¹ : ℝ) ^ p.length ≤ 1 :=
  kraft_finset_le_one (S.sup List.length) S hpf (fun _ hp => Finset.le_sup (f := List.length) hp)

private lemma halts_prefix_free (U : PrefixFreeREMachine) {p q : List Bool}
    (hp : U.halts p) (hq : U.halts q) (hpq : p <+: q) : p = q := by
  obtain ⟨i, hi⟩ := hp
  obtain ⟨j, hj⟩ := hq
  exact (U.prefix_free hi hj hpq).1

open Classical in
private lemma haltingTerm_nonneg (U : PrefixFreeREMachine) :
    0 ≤ fun p : List Bool => if U.halts p then (2⁻¹ : ℝ) ^ p.length else 0 := by
  intro p
  by_cases h : U.halts p
  · simp [h]
  · simp [h]

open Classical in
private lemma haltingTerm_finset_le_one (U : PrefixFreeREMachine) (s : Finset (List Bool)) :
    ∑ p ∈ s, (if U.halts p then (2⁻¹ : ℝ) ^ p.length else 0) ≤ 1 := by
  rw [← Finset.sum_filter]
  refine kraft_finset_of_prefix_free (s.filter fun p => U.halts p) ?_
  intro p hp q hq hpq
  exact halts_prefix_free U (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 hpq

open Classical in
private lemma haltingTerm_summable (U : PrefixFreeREMachine) :
    Summable (fun p : List Bool => if U.halts p then (2⁻¹ : ℝ) ^ p.length else 0) :=
  summable_of_sum_le (haltingTerm_nonneg U) (haltingTerm_finset_le_one U)

private lemma boolToNat_injective : Function.Injective Bool.toNat := by
  intro a b h
  cases a <;> cases b <;> simp_all

private lemma map_boolToNat_injective : Function.Injective (List.map Bool.toNat) :=
  List.map_injective_iff.mpr boolToNat_injective

private lemma primrec_two_pow : Primrec (fun k : ℕ => 2 ^ k) := by
  have hstep : Primrec₂ (fun (_ : ℕ) (ih : ℕ) => 2 * ih) :=
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to₂
  refine (Primrec.nat_rec₁ 1 hstep).of_eq fun k => ?_
  induction k with
  | zero => rfl
  | succ k ih => simp only [ih]; rw [pow_succ]; ring

private lemma primrec_int_toNat : Primrec Int.toNat := by
  have hcomp : Primrec (fun z : ℤ => cond (encode z).bodd 0 (encode z).div2) :=
    Primrec.cond (Primrec.nat_bodd.comp Primrec.encode) (Primrec.const 0)
      (Primrec.nat_div2.comp Primrec.encode)
  refine hcomp.of_eq fun z => ?_
  cases z with
  | ofNat n =>
    have he : encode (Int.ofNat n) = 2 * n := rfl
    rw [he]
    simp [Nat.bodd_mul, Nat.div2_val]
  | negSucc n =>
    have he : encode (Int.negSucc n) = 2 * n + 1 := rfl
    rw [he]
    simp [Nat.bodd_succ, Nat.bodd_mul]

private def decodeBits (l : List ℕ) : Option (List Bool) :=
  List.recOn (motive := fun _ => Option (List Bool)) l (some []) fun x _ ih =>
    Nat.casesOn (motive := fun _ => Option (List Bool)) x
      (ih.map (List.cons false))
      (fun x' => Nat.casesOn (motive := fun _ => Option (List Bool)) x'
        (ih.map (List.cons true))
        (fun _ => none))

private lemma decodeBits_eq_some : ∀ (l : List ℕ) (p : List Bool),
    decodeBits l = some p ↔ p.map Bool.toNat = l := by
  intro l
  induction l with
  | nil =>
    intro p
    simp [decodeBits]
  | cons x xs ih =>
    intro p
    cases x with
    | zero =>
      change (decodeBits xs).map (List.cons false) = some p ↔ p.map Bool.toNat = 0 :: xs
      simp only [Option.map_eq_some_iff]
      constructor
      · rintro ⟨tl, htl, rfl⟩
        simp [(ih tl).mp htl]
      · intro hmap
        cases p with
        | nil => simp at hmap
        | cons b tl =>
          simp only [List.map_cons, List.cons.injEq] at hmap
          have hb : b = false := by cases b <;> simp_all
          subst hb
          exact ⟨tl, (ih tl).mpr hmap.2, rfl⟩
    | succ x' =>
      cases x' with
      | zero =>
        change (decodeBits xs).map (List.cons true) = some p ↔ p.map Bool.toNat = 1 :: xs
        simp only [Option.map_eq_some_iff]
        constructor
        · rintro ⟨tl, htl, rfl⟩
          simp [(ih tl).mp htl]
        · intro hmap
          cases p with
          | nil => simp at hmap
          | cons b tl =>
            simp only [List.map_cons, List.cons.injEq] at hmap
            have hb : b = true := by cases b <;> simp_all
            subst hb
            exact ⟨tl, (ih tl).mpr hmap.2, rfl⟩
      | succ x'' =>
        change (none : Option (List Bool)) = some p ↔ p.map Bool.toNat = (x'' + 2) :: xs
        simp only [reduceCtorEq, false_iff]
        intro hmap
        cases p with
        | nil => simp at hmap
        | cons b tl =>
          cases b <;> simp at hmap

private lemma primrec_decodeBits : Primrec decodeBits := by
  have hconsF : Primrec (fun q : (List ℕ × (ℕ × List ℕ × Option (List Bool))) × List Bool =>
      false :: q.2) :=
    Primrec.list_cons.comp (Primrec.const false) Primrec.snd
  have hconsT : Primrec (fun q : ((List ℕ × (ℕ × List ℕ × Option (List Bool))) × ℕ) × List Bool =>
      true :: q.2) :=
    Primrec.list_cons.comp (Primrec.const true) Primrec.snd
  have hzero : Primrec (fun p : List ℕ × (ℕ × List ℕ × Option (List Bool)) =>
      p.2.2.2.map (List.cons false)) :=
    Primrec.option_map (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) hconsF.to₂
  have hsucc : Primrec₂ (fun (p : List ℕ × (ℕ × List ℕ × Option (List Bool))) (x' : ℕ) =>
      Nat.casesOn (motive := fun _ => Option (List Bool)) x'
        (p.2.2.2.map (List.cons true)) (fun _ => none)) :=
    (Primrec.nat_casesOn Primrec.snd
      (Primrec.option_map (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
        hconsT.to₂)
      (Primrec.const none).to₂).to₂
  have hstep : Primrec₂ (fun (_ : List ℕ) (p : ℕ × List ℕ × Option (List Bool)) =>
      Nat.casesOn (motive := fun _ => Option (List Bool)) p.1
        (p.2.2.map (List.cons false))
        (fun x' => Nat.casesOn (motive := fun _ => Option (List Bool)) x'
          (p.2.2.map (List.cons true)) (fun _ => none))) :=
    (Primrec.nat_casesOn (Primrec.fst.comp Primrec.snd) hzero hsucc).to₂
  exact (Primrec.list_rec Primrec.id (Primrec.const (some [])) hstep).of_eq fun _ => rfl

private def decodeProgOut (n : ℕ) : Option (List Bool × ℕ) :=
  (Encodable.decode (α := List ℕ × ℕ) n).bind fun li =>
    cond (Encodable.encode li == n) ((decodeBits li.1).map (fun p => (p, li.2))) none

private lemma decodeProgOut_eq_some (n : ℕ) (p : List Bool) (i : ℕ) :
    decodeProgOut n = some (p, i) ↔ Encodable.encode (p.map Bool.toNat, i) = n := by
  unfold decodeProgOut
  constructor
  · intro h
    rw [Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨l, j⟩, _, hcond⟩
    by_cases heq : Encodable.encode (l, j) = n
    · have hb : (Encodable.encode (l, j) == n) = true := beq_iff_eq.mpr heq
      rw [hb, Bool.cond_true, Option.map_eq_some_iff] at hcond
      rcases hcond with ⟨p', hp', hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      rw [(decodeBits_eq_some l p').mp hp']
      exact heq
    · have hb : (Encodable.encode (l, j) == n) = false := beq_false_of_ne heq
      rw [hb, Bool.cond_false] at hcond
      cases hcond
  · intro h
    rw [Option.bind_eq_some_iff]
    refine ⟨(p.map Bool.toNat, i), ?_, ?_⟩
    · rw [← h, Encodable.encodek]
    · simp [h, (decodeBits_eq_some (p.map Bool.toNat) p).mpr rfl]

private lemma primrec_decodeProgOut : Primrec decodeProgOut := by
  have hcond : Primrec₂ (fun (n : ℕ) (li : List ℕ × ℕ) =>
      cond (Encodable.encode li == n) ((decodeBits li.1).map (fun p => (p, li.2))) none) := by
    have htest : Primrec (fun q : ℕ × (List ℕ × ℕ) => Encodable.encode q.2 == q.1) :=
      Primrec.beq.comp (Primrec.encode.comp Primrec.snd) Primrec.fst
    have htrue : Primrec (fun q : ℕ × (List ℕ × ℕ) =>
        (decodeBits q.2.1).map (fun p => (p, q.2.2))) :=
      Primrec.option_map (primrec_decodeBits.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.pair Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).to₂
    exact (Primrec.cond htest htrue (Primrec.const none)).to₂
  exact Primrec.option_bind (Primrec.decode (α := List ℕ × ℕ)) hcond

private lemma rePred_exists_code {P : ℕ → Prop} (hP : REPred P) :
    ∃ c : Code, ∀ n : ℕ, (eval c n).Dom ↔ P n := by
  have hf : Partrec (fun n : ℕ => (Part.assert (P n) (fun _ => Part.some ())).map (fun _ => 0)) :=
    hP.map (Computable.const 0).to₂
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hf)
  refine ⟨c, fun n => ?_⟩
  rw [hc]
  simp only [Part.dom_iff_mem, Part.mem_map_iff, Part.mem_assert_iff, Part.mem_some_iff]
  exact ⟨fun ⟨_, _, ⟨h, _⟩, _⟩ => h, fun h => ⟨0, (), ⟨h, trivial⟩, rfl⟩⟩

private def unaryCode (n : ℕ) : List Bool :=
  Nat.rec (motive := fun _ => List Bool) [false] (fun _ ih => true :: ih) n

private lemma primrec_unaryCode : Primrec unaryCode :=
  (Primrec.nat_rec' Primrec.id (Primrec.const [false])
    (Primrec.list_cons.comp (Primrec.const true) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun _ => rfl

private lemma unaryCode_append_prefix : ∀ {e₁ e₂ : ℕ} {p₁ p₂ : List Bool},
    unaryCode e₁ ++ p₁ <+: unaryCode e₂ ++ p₂ → e₁ = e₂ ∧ p₁ <+: p₂ := by
  intro e₁
  induction e₁ with
  | zero =>
    intro e₂ p₁ p₂ h
    cases e₂ with
    | zero =>
      change false :: p₁ <+: false :: p₂ at h
      exact ⟨rfl, (List.cons_prefix_cons.mp h).2⟩
    | succ e₂ =>
      simp [unaryCode] at h
  | succ e₁ ih =>
    intro e₂ p₁ p₂ h
    cases e₂ with
    | zero => simp [unaryCode] at h
    | succ e₂ =>
      simp only [unaryCode, List.cons_append, List.cons_prefix_cons, true_and] at h
      obtain ⟨he, hp⟩ := ih h
      exact ⟨congrArg Nat.succ he, hp⟩

private def splitUnary (w : List Bool) : Option (ℕ × List Bool) :=
  List.recOn (motive := fun _ => Option (ℕ × List Bool)) w none fun b rest ih =>
    cond b (ih.map fun ep => (ep.1 + 1, ep.2)) (some (0, rest))

private lemma splitUnary_eq_some : ∀ (w : List Bool) (e : ℕ) (p : List Bool),
    splitUnary w = some (e, p) ↔ w = unaryCode e ++ p := by
  intro w
  induction w with
  | nil =>
    intro e p
    simp only [splitUnary, reduceCtorEq, false_iff]
    cases e <;> simp [unaryCode]
  | cons b rest ih =>
    intro e p
    cases b with
    | false =>
      change some (0, rest) = some (e, p) ↔ false :: rest = unaryCode e ++ p
      simp only [Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; rfl
      · intro h
        cases e with
        | zero =>
          change false :: rest = false :: p at h
          exact ⟨rfl, (List.cons.inj h).2⟩
        | succ e => simp [unaryCode] at h
    | true =>
      change (splitUnary rest).map (fun ep => (ep.1 + 1, ep.2)) = some (e, p) ↔
        true :: rest = unaryCode e ++ p
      simp only [Option.map_eq_some_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨e', p'⟩, hsp, rfl, rfl⟩
        have hr := (ih e' p').mp hsp
        simp [unaryCode, hr]
      · intro h
        cases e with
        | zero => simp [unaryCode] at h
        | succ e' =>
          simp only [unaryCode, List.cons_append, List.cons.injEq, true_and] at h
          exact ⟨(e', p), (ih e' p).mpr h, rfl, rfl⟩

private lemma primrec_splitUnary : Primrec splitUnary := by
  have hstep : Primrec₂ (fun (_ : List Bool) (q : Bool × List Bool × Option (ℕ × List Bool)) =>
      cond q.1 (q.2.2.map (fun ep => (ep.1 + 1, ep.2))) (some (0, q.2.1))) := by
    have hmap : Primrec (fun r : List Bool × (Bool × List Bool × Option (ℕ × List Bool)) =>
        r.2.2.2.map (fun ep => (ep.1 + 1, ep.2))) :=
      Primrec.option_map (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.pair (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.snd.comp Primrec.snd)).to₂
    have hfalse : Primrec (fun r : List Bool × (Bool × List Bool × Option (ℕ × List Bool)) =>
        some (0, r.2.2.1)) :=
      Primrec.option_some.comp (Primrec.pair (Primrec.const 0)
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
    exact (Primrec.cond (Primrec.fst.comp Primrec.snd) hmap hfalse).to₂
  exact (Primrec.list_rec Primrec.id (Primrec.const none) hstep).of_eq fun _ => rfl

def emptyMachine : PrefixFreeREMachine where
  outputs _ _ := False
  enumerable := by
    refine (ComputablePred.computable_iff.mpr ⟨fun _ => false, Computable.const false, by
      funext n; simp⟩).to_re
  prefix_free _ _ _ _ h := False.elim h

private def oneProgramMachine : PrefixFreeREMachine where
  outputs p i := p = [] ∧ i = 0
  enumerable := by
    refine (ComputablePred.computable_iff.mpr
      ⟨fun n => n == Encodable.encode (([] : List ℕ), (0 : ℕ)),
        Primrec.beq.to_comp.comp Computable.id (Computable.const _), ?_⟩).to_re
    funext n
    apply propext
    simp only [beq_iff_eq]
    constructor
    · rintro ⟨p, i, rfl, rfl, rfl⟩
      rfl
    · intro h
      exact ⟨[], 0, h.symm, rfl, rfl⟩
  prefix_free := by
    rintro p q i j ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ _
    exact ⟨rfl, rfl⟩

def twoProgramMachine : PrefixFreeREMachine where
  outputs p i := (p = [false] ∧ i = 0) ∨ (p = [true, false] ∧ i = 1)
  enumerable := by
    let n0 := Encodable.encode ([0], 0)
    let n1 := Encodable.encode ([1, 0], 1)
    have hcomp : Computable (fun n : ℕ => (n == n0) || (n == n1)) :=
      Primrec.or.to_comp.comp
        (Primrec.beq.to_comp.comp Computable.id (Computable.const n0))
        (Primrec.beq.to_comp.comp Computable.id (Computable.const n1))
    refine (ComputablePred.computable_iff.mpr ⟨_, hcomp, ?_⟩).to_re
    funext n
    apply propext
    simp only [Bool.or_eq_true, beq_iff_eq, n0, n1]
    constructor
    · rintro ⟨p, i, rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨[false], 0, rfl, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨[true, false], 1, rfl, Or.inr ⟨rfl, rfl⟩⟩
  prefix_free := by
    rintro p q i j (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) hpq
    · exact ⟨rfl, rfl⟩
    · simp at hpq
    · simp at hpq
    · exact ⟨rfl, rfl⟩

open Classical in
theorem prefixFreeREMachine_kraft_and_bounds (U : PrefixFreeREMachine) :
    (Summable (fun p : List Bool => if U.halts p then (2⁻¹ : ℝ) ^ p.length else 0) ∧
      0 ≤ U.haltingProb ∧ U.haltingProb ≤ 1) ∧
    (U.IsUniversal → 0 < U.haltingProb ∧ U.haltingProb < 1) := by
  have hsum := haltingTerm_summable U
  have hnn := haltingTerm_nonneg U
  have hle1 : U.haltingProb ≤ 1 :=
    Real.tsum_le_of_sum_le hnn (haltingTerm_finset_le_one U)
  have hge0 : 0 ≤ U.haltingProb := tsum_nonneg hnn
  refine ⟨⟨hsum, hge0, hle1⟩, fun hU => ?_⟩
  constructor
  · obtain ⟨c, hc, _⟩ := hU oneProgramMachine
    have hchalt : U.halts c := by
      refine ⟨0, ?_⟩
      have := (hc [] 0).mpr ⟨rfl, rfl⟩
      simpa using this
    have hle : (if U.halts c then (2⁻¹ : ℝ) ^ c.length else 0) ≤ U.haltingProb := by
      simpa [PrefixFreeREMachine.haltingProb] using hsum.sum_le_tsum {c} (fun p _ => hnn p)
    have hpos : (0 : ℝ) < (2⁻¹ : ℝ) ^ c.length := by positivity
    simp only [hchalt, ite_true] at hle
    exact lt_of_lt_of_le hpos hle
  · obtain ⟨c, hc, hcpref⟩ := hU emptyMachine
    have hnoext : ∀ r : List Bool, ¬ U.halts (c ++ r) := by
      rintro r ⟨i, hi⟩
      exact (hc r i).mp hi
    have hcnothalt : ¬ U.halts c := by
      simpa using hnoext []
    have hnopref : ∀ p : List Bool, p <+: c → ¬ U.halts p := fun p hp hph =>
      hcnothalt (hcpref p hp hph ▸ hph)
    have hfin : ∀ s : Finset (List Bool),
        ∑ p ∈ s, (if U.halts p then (2⁻¹ : ℝ) ^ p.length else 0) ≤ 1 - (2⁻¹ : ℝ) ^ c.length := by
      classical
      intro s
      rw [← Finset.sum_filter]
      set T := s.filter (fun p => U.halts p)
      have hcT : c ∉ T := by
        intro hmem
        exact hcnothalt (Finset.mem_filter.mp hmem).2
      have hpf : ∀ p ∈ insert c T, ∀ q ∈ insert c T, p <+: q → p = q := by
        intro p hp q hq hpq
        rcases Finset.mem_insert.mp hp with rfl | hpT <;>
          rcases Finset.mem_insert.mp hq with rfl | hqT
        · rfl
        · obtain ⟨r, hr⟩ := hpq
          exact absurd (hr ▸ (Finset.mem_filter.mp hqT).2) (hnoext r)
        · exact absurd (Finset.mem_filter.mp hpT).2 (hnopref p hpq)
        · exact halts_prefix_free U (Finset.mem_filter.mp hpT).2
            (Finset.mem_filter.mp hqT).2 hpq
      have hkraft := kraft_finset_of_prefix_free (insert c T) hpf
      rw [Finset.sum_insert hcT] at hkraft
      linarith
    have hub : U.haltingProb ≤ 1 - (2⁻¹ : ℝ) ^ c.length :=
      Real.tsum_le_of_sum_le hnn hfin
    have hpos : (0 : ℝ) < (2⁻¹ : ℝ) ^ c.length := by positivity
    linarith

private def memListBool (p : List Bool) (ls : List (List Bool)) : Bool :=
  ls.any (fun q => decide (p = q))

private lemma memListBool_eq_true (p : List Bool) (ls : List (List Bool)) :
    memListBool p ls = true ↔ p ∈ ls := by
  unfold memListBool
  rw [List.any_eq_true]
  exact ⟨fun ⟨q, hq, heq⟩ => (of_decide_eq_true heq) ▸ hq,
    fun h => ⟨p, h, decide_eq_true rfl⟩⟩

private lemma primrec_memListBool : Primrec₂ memListBool :=
  (Primrec.list_any Primrec.snd
    (Primrec.eq.decide.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).to₂.of_eq fun _ _ => rfl

private def seenList (enum : ℕ → Option (List Bool)) (t : ℕ) : List (List Bool) :=
  Nat.rec (motive := fun _ => List (List Bool)) [] (fun s prev =>
    Option.casesOn (motive := fun _ => List (List Bool)) (enum s) prev
      (fun p => cond (memListBool p prev) prev (p :: prev))) t

private lemma primrec_seenList {enum : ℕ → Option (List Bool)} (henum : Primrec enum) :
    Primrec (seenList enum) := by
  have hsome : Primrec₂ (fun (r : ℕ × (ℕ × List (List Bool))) (p : List Bool) =>
      cond (memListBool p r.2.2) r.2.2 (p :: r.2.2)) :=
    (Primrec.cond
      (primrec_memListBool.comp Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.list_cons.comp Primrec.snd
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).to₂
  have hstep : Primrec₂ (fun (_ : ℕ) (q : ℕ × List (List Bool)) =>
      Option.casesOn (motive := fun _ => List (List Bool)) (enum q.1) q.2
        (fun p => cond (memListBool p q.2) q.2 (p :: q.2))) :=
    (Primrec.option_casesOn (henum.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd) hsome).to₂
  exact (Primrec.nat_rec' Primrec.id (Primrec.const []) hstep).of_eq fun _ => rfl

private lemma seenList_nodup (enum : ℕ → Option (List Bool)) :
    ∀ t : ℕ, (seenList enum t).Nodup := by
  intro t
  induction t with
  | zero => exact List.nodup_nil
  | succ t ih =>
    change (Option.casesOn (motive := fun _ => List (List Bool)) (enum t) (seenList enum t)
      (fun p => cond (memListBool p (seenList enum t)) (seenList enum t) (p :: seenList enum t))).Nodup
    cases enum t with
    | none => exact ih
    | some p =>
      cases hmem : memListBool p (seenList enum t) with
      | true => simpa [hmem] using ih
      | false =>
        simp only [hmem, Bool.cond_false]
        refine List.nodup_cons.mpr ⟨?_, ih⟩
        intro hp
        rw [← memListBool_eq_true] at hp
        rw [hp] at hmem
        cases hmem

private lemma mem_seenList_iff (enum : ℕ → Option (List Bool)) :
    ∀ (t : ℕ) (p : List Bool), p ∈ seenList enum t ↔ ∃ s < t, enum s = some p := by
  intro t
  induction t with
  | zero =>
    intro p
    simp [seenList]
  | succ t ih =>
    intro p
    change p ∈ Option.casesOn (motive := fun _ => List (List Bool)) (enum t) (seenList enum t)
      (fun q => cond (memListBool q (seenList enum t)) (seenList enum t) (q :: seenList enum t)) ↔ _
    cases he : enum t with
    | none =>
      simp only [ih]
      constructor
      · rintro ⟨s, hs, hse⟩
        exact ⟨s, Nat.lt_succ_of_lt hs, hse⟩
      · rintro ⟨s, hs, hse⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
        · exact ⟨s, hlt, hse⟩
        · rw [he] at hse; cases hse
    | some q =>
      cases hmem : memListBool q (seenList enum t) with
      | true =>
        simp only [hmem, Bool.cond_true, ih]
        have hq : ∃ s < t, enum s = some q := (ih q).mp ((memListBool_eq_true q _).mp hmem)
        constructor
        · rintro ⟨s, hs, hse⟩
          exact ⟨s, Nat.lt_succ_of_lt hs, hse⟩
        · rintro ⟨s, hs, hse⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
          · exact ⟨s, hlt, hse⟩
          · rw [he, Option.some.injEq] at hse
            subst hse
            exact hq
      | false =>
        simp only [hmem, Bool.cond_false, List.mem_cons, ih]
        constructor
        · rintro (rfl | ⟨s, hs, hse⟩)
          · exact ⟨t, Nat.lt_succ_self t, he⟩
          · exact ⟨s, Nat.lt_succ_of_lt hs, hse⟩
        · rintro ⟨s, hs, hse⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
          · exact Or.inr ⟨s, hlt, hse⟩
          · rw [he, Option.some.injEq] at hse
            exact Or.inl hse.symm

private def maxLen (ls : List (List Bool)) : ℕ :=
  ls.foldr (fun p m => max p.length m) 0

private lemma le_maxLen_of_mem : ∀ (ls : List (List Bool)) {p : List Bool},
    p ∈ ls → p.length ≤ maxLen ls := by
  intro ls
  induction ls with
  | nil => intro p hp; cases hp
  | cons q tl ih =>
    intro p hp
    simp only [maxLen, List.foldr_cons]
    rcases List.mem_cons.mp hp with rfl | htl
    · exact le_max_left _ _
    · exact le_trans (ih htl) (le_max_right _ _)

private lemma primrec_maxLen : Primrec maxLen :=
  Primrec.list_foldr Primrec.id (Primrec.const 0)
    (Primrec.nat_max.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂

private def dyadicSumAt (M : ℕ) (ls : List (List Bool)) : ℕ :=
  ls.foldr (fun p acc => 2 ^ (M - p.length) + acc) 0

private def dyadicSumNum (ls : List (List Bool)) : ℕ :=
  dyadicSumAt (maxLen ls) ls

private lemma primrec_dyadicSumAt : Primrec₂ dyadicSumAt :=
  (Primrec.list_foldr Primrec.snd (Primrec.const 0)
    (Primrec.nat_add.comp
      (primrec_two_pow.comp
        (Primrec.nat_sub.comp (Primrec.fst.comp Primrec.fst)
          (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))))
      (Primrec.snd.comp Primrec.snd)).to₂).to₂

private lemma primrec_dyadicSumNum : Primrec dyadicSumNum :=
  primrec_dyadicSumAt.comp primrec_maxLen Primrec.id

private lemma dyadicSumAt_div_eq (M : ℕ) : ∀ (ls : List (List Bool)),
    (∀ p ∈ ls, p.length ≤ M) →
    ((dyadicSumAt M ls : ℕ) : ℝ) / (2 : ℝ) ^ M =
      (ls.map (fun p => (2⁻¹ : ℝ) ^ p.length)).sum := by
  intro ls
  induction ls with
  | nil =>
    intro _
    simp [dyadicSumAt]
  | cons p tl ih =>
    intro hle
    have hp : p.length ≤ M := hle p (List.mem_cons_self ..)
    have htl : ∀ q ∈ tl, q.length ≤ M := fun q hq => hle q (List.mem_cons_of_mem p hq)
    change ((2 ^ (M - p.length) + dyadicSumAt M tl : ℕ) : ℝ) / (2 : ℝ) ^ M =
      (2⁻¹ : ℝ) ^ p.length + (tl.map (fun q => (2⁻¹ : ℝ) ^ q.length)).sum
    push_cast
    rw [add_div, ih htl]
    congr 1
    have hpow : (2 : ℝ) ^ M = (2 : ℝ) ^ (M - p.length) * (2 : ℝ) ^ p.length := by
      rw [← pow_add, Nat.sub_add_cancel hp]
    rw [hpow, div_mul_eq_div_div, div_self (by positivity : (2 : ℝ) ^ (M - p.length) ≠ 0),
      one_div, inv_pow]

private lemma dyadicSumNum_eq_finset_sum (ls : List (List Bool)) (hnd : ls.Nodup) :
    ((dyadicSumNum ls : ℕ) : ℝ) / (2 : ℝ) ^ (maxLen ls) =
      ∑ p ∈ ls.toFinset, (2⁻¹ : ℝ) ^ p.length := by
  rw [dyadicSumNum, dyadicSumAt_div_eq (maxLen ls) ls (fun p hp => le_maxLen_of_mem ls hp),
    List.sum_toFinset _ hnd]

private def enumFromCode (c : Code) (t : ℕ) : Option (List Bool) :=
  let kn := Nat.unpair t
  cond (evaln kn.1 c kn.2).isSome ((decodeProgOut kn.2).map Prod.fst) none

private lemma primrec_enumFromCode (c : Code) : Primrec (enumFromCode c) := by
  have hev : Primrec (fun t : ℕ => evaln (Nat.unpair t).1 c (Nat.unpair t).2) :=
    primrec_evaln.comp
      (((Primrec.fst.comp Primrec.unpair).pair (Primrec.const c)).pair
        (Primrec.snd.comp Primrec.unpair))
  have his : Primrec (fun t : ℕ => (evaln (Nat.unpair t).1 c (Nat.unpair t).2).isSome) :=
    (Primrec.option_casesOn hev (Primrec.const false) (Primrec.const true).to₂).of_eq fun t => by
      cases evaln (Nat.unpair t).1 c (Nat.unpair t).2 <;> rfl
  have hdec : Primrec (fun t : ℕ => (decodeProgOut (Nat.unpair t).2).map Prod.fst) :=
    Primrec.option_map (primrec_decodeProgOut.comp (Primrec.snd.comp Primrec.unpair))
      (Primrec.fst.comp Primrec.snd).to₂
  exact Primrec.cond his hdec (Primrec.const none)

private lemma exists_primrec_enum_halts (U : PrefixFreeREMachine) :
    ∃ enum : ℕ → Option (List Bool), Primrec enum ∧
      ∀ p : List Bool, U.halts p ↔ ∃ t : ℕ, enum t = some p := by
  obtain ⟨c, hc⟩ := rePred_exists_code U.enumerable
  refine ⟨enumFromCode c, primrec_enumFromCode c, fun p => ?_⟩
  constructor
  · rintro ⟨i, hi⟩
    let n := Encodable.encode (p.map Bool.toNat, i)
    have hdom : (eval c n).Dom := (hc n).mpr ⟨p, i, rfl, hi⟩
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hdom
    obtain ⟨k, hk⟩ := evaln_complete.mp hy
    refine ⟨Nat.pair k n, ?_⟩
    unfold enumFromCode
    simp only [Nat.unpair_pair]
    have his : (evaln k c n).isSome = true := by
      rw [Option.mem_def] at hk
      simp [hk]
    rw [his, Bool.cond_true, (decodeProgOut_eq_some n p i).mpr rfl]
    rfl
  · rintro ⟨t, ht⟩
    unfold enumFromCode at ht
    cases his : (evaln (Nat.unpair t).1 c (Nat.unpair t).2).isSome with
    | false => simp [his] at ht
    | true =>
      simp only [his, Bool.cond_true, Option.map_eq_some_iff] at ht
      rcases ht with ⟨⟨p', i⟩, hdec, rfl⟩
      have henc := (decodeProgOut_eq_some (Nat.unpair t).2 p' i).mp hdec
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp his
      have hdom : (eval c (Nat.unpair t).2).Dom :=
        Part.dom_iff_mem.mpr ⟨y, evaln_sound (Option.mem_def.mpr hy)⟩
      obtain ⟨p'', i'', henc'', hout''⟩ := (hc (Nat.unpair t).2).mp hdom
      have heq := Encodable.encode_injective (henc''.trans henc.symm)
      rcases Prod.mk.inj heq with ⟨hmap, rfl⟩
      have hp : p'' = p' := map_boolToNat_injective hmap
      subst hp
      exact ⟨i'', hout''⟩

private def KMachine : PrefixFreeREMachine where
  outputs p i := i = 0 ∧ ∃ n : ℕ, p = unaryCode n ∧ (eval (ofNat Code n) 0).Dom
  enumerable := by
    let extract : ℕ → Option ℕ := fun x =>
      (decodeProgOut x).bind fun pi =>
        cond (decide (pi.2 = 0))
          ((splitUnary pi.1).bind fun ep => cond (decide (ep.2 = [])) (some ep.1) none)
          none
    have hextract : Primrec extract := by
      have hinner : Primrec₂ (fun (_ : ℕ × (List Bool × ℕ)) (ep : ℕ × List Bool) =>
          cond (decide (ep.2 = [])) (some ep.1) none) :=
        (Primrec.cond
          (Primrec.eq.decide.comp (Primrec.snd.comp Primrec.snd) (Primrec.const []))
          (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.const none)).to₂
      have hbody : Primrec₂ (fun (_ : ℕ) (pi : List Bool × ℕ) =>
          cond (decide (pi.2 = 0))
            ((splitUnary pi.1).bind fun ep => cond (decide (ep.2 = [])) (some ep.1) none)
            none) :=
        (Primrec.cond
          (Primrec.eq.decide.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0))
          (Primrec.option_bind (primrec_splitUnary.comp (Primrec.fst.comp Primrec.snd)) hinner)
          (Primrec.const none)).to₂
      exact Primrec.option_bind primrec_decodeProgOut hbody
    have hpart : Partrec (fun x : ℕ =>
        (extract x : Part ℕ).bind fun n => eval (ofNat Code n) 0) :=
      (hextract.to_comp.ofOption).bind
        (eval_part.comp ((Computable.ofNat Code).comp Computable.snd) (Computable.const 0)).to₂
    refine hpart.dom_re.of_eq fun x => ?_
    simp only [Part.dom_iff_mem, Part.mem_bind_iff, Part.mem_coe, Option.mem_def]
    constructor
    · rintro ⟨y, n, hn, hy⟩
      dsimp only [extract] at hn
      rw [Option.bind_eq_some_iff] at hn
      rcases hn with ⟨⟨p, i⟩, hdec, hcond⟩
      by_cases hi : i = 0
      · subst hi
        simp only [decide_true, Bool.cond_true, Option.bind_eq_some_iff] at hcond
        rcases hcond with ⟨⟨e, r⟩, hsp, hrcond⟩
        by_cases hr : r = []
        · subst hr
          simp only [decide_true, Bool.cond_true, Option.some.injEq] at hrcond
          subst hrcond
          have hp := (splitUnary_eq_some p e []).mp hsp
          simp only [List.append_nil] at hp
          exact ⟨p, 0, (decodeProgOut_eq_some x p 0).mp hdec, rfl, e, hp, y, hy⟩
        · simp [hr] at hrcond
      · simp [hi] at hcond
    · rintro ⟨p, i, henc, rfl, n, rfl, y, hy⟩
      have hex : extract x = some n := by
        dsimp only [extract]
        rw [(decodeProgOut_eq_some x (unaryCode n) 0).mpr henc]
        simp [(splitUnary_eq_some (unaryCode n) n []).mpr (by simp)]
      exact ⟨y, n, hex, hy⟩
  prefix_free := by
    rintro p q i j ⟨rfl, m, rfl, _⟩ ⟨rfl, n, rfl, _⟩ hpq
    have h1 : unaryCode m ++ [] <+: unaryCode n ++ [] := by simpa using hpq
    obtain ⟨rfl, _⟩ := unaryCode_append_prefix h1
    exact ⟨rfl, rfl⟩

open Classical in
private lemma halts_computable_of_computable_haltingProb
    (U : PrefixFreeREMachine) (hcomp : IsComputableReal U.haltingProb) :
    ComputablePred U.halts := by
  obtain ⟨num, den, M, hnum, hden, hM, happrox⟩ := hcomp
  obtain ⟨enum, henum, henum_iff⟩ := exists_primrec_enum_halts U
  have hseen : Primrec (seenList enum) := primrec_seenList henum
  have hsum_all := haltingTerm_summable U
  have hnn := haltingTerm_nonneg U
  have hOm_nonneg : 0 ≤ U.haltingProb := tsum_nonneg hnn
  let aFn : List Bool → ℕ := fun p₀ => Int.toNat (num (M (p₀.length + 2)))
  let dFn : List Bool → ℕ := fun p₀ => den (M (p₀.length + 2))
  let stopPred : List Bool → ℕ → Prop := fun p₀ t =>
    let ls := seenList enum t
    let m := maxLen ls
    let s := dyadicSumNum ls
    let L := p₀.length
    aFn p₀ * 2 ^ (m + L + 2) + dFn p₀ * 2 ^ m <
      s * dFn p₀ * 2 ^ (L + 2) + dFn p₀ * 2 ^ (m + 2)
  have hstop_iff : ∀ (p₀ : List Bool) (t : ℕ),
      stopPred p₀ t ↔
        (aFn p₀ : ℝ) / (dFn p₀ : ℝ) + (2⁻¹ : ℝ) ^ (p₀.length + 2) <
          (∑ p ∈ (seenList enum t).toFinset, (2⁻¹ : ℝ) ^ p.length) +
            (2⁻¹ : ℝ) ^ p₀.length := by
    intro p₀ t
    set ls := seenList enum t
    set m := maxLen ls
    set s := dyadicSumNum ls
    set L := p₀.length
    have hdpos : (0 : ℝ) < (dFn p₀ : ℝ) := Nat.cast_pos.mpr (happrox (L + 2)).1
    have hpowpos : (0 : ℝ) < (2 : ℝ) ^ (m + L + 2) := by positivity
    have hscale : (0 : ℝ) < (dFn p₀ : ℝ) * (2 : ℝ) ^ (m + L + 2) := mul_pos hdpos hpowpos
    rw [← dyadicSumNum_eq_finset_sum ls (seenList_nodup enum t)]
    change aFn p₀ * 2 ^ (m + L + 2) + dFn p₀ * 2 ^ m <
      s * dFn p₀ * 2 ^ (L + 2) + dFn p₀ * 2 ^ (m + 2) ↔ _
    rw [← Nat.cast_lt (α := ℝ)]
    have hdne : (dFn p₀ : ℝ) ≠ 0 := ne_of_gt hdpos
    have hlhs :
        ((aFn p₀ * 2 ^ (m + L + 2) + dFn p₀ * 2 ^ m : ℕ) : ℝ) =
          ((aFn p₀ : ℝ) / (dFn p₀ : ℝ) + (2⁻¹ : ℝ) ^ (L + 2)) *
            ((dFn p₀ : ℝ) * (2 : ℝ) ^ (m + L + 2)) := by
      push_cast
      rw [inv_pow, show m + L + 2 = m + (L + 2) by omega, pow_add]
      field_simp [hdne]
    have hrhs :
        ((s * dFn p₀ * 2 ^ (L + 2) + dFn p₀ * 2 ^ (m + 2) : ℕ) : ℝ) =
          ((s : ℝ) / (2 : ℝ) ^ m + (2⁻¹ : ℝ) ^ L) *
            ((dFn p₀ : ℝ) * (2 : ℝ) ^ (m + L + 2)) := by
      push_cast
      have hm1 : (2 : ℝ) ^ (m + L + 2) = (2 : ℝ) ^ m * ((2 : ℝ) ^ L * (2 : ℝ) ^ 2) := by
        rw [show m + L + 2 = m + (L + 2) by omega, pow_add, pow_add]
      rw [inv_pow, hm1, pow_add, pow_add]
      field_simp
    rw [hlhs, hrhs, mul_lt_mul_iff_left₀ hscale]
  have hu_bounds : ∀ p₀ : List Bool,
      U.haltingProb ≤ (aFn p₀ : ℝ) / (dFn p₀ : ℝ) + (2⁻¹ : ℝ) ^ (p₀.length + 2) ∧
      ((aFn p₀ : ℝ) / (dFn p₀ : ℝ) + (2⁻¹ : ℝ) ^ (p₀.length + 2)) - U.haltingProb ≤
        (2⁻¹ : ℝ) ^ (p₀.length + 1) := by
    intro p₀
    set L := p₀.length
    have ⟨hdposN, habs⟩ := happrox (L + 2)
    have hdpos : (0 : ℝ) < (dFn p₀ : ℝ) := Nat.cast_pos.mpr hdposN
    have hpow_half : (2⁻¹ : ℝ) ^ (L + 2) + (2⁻¹ : ℝ) ^ (L + 2) = (2⁻¹ : ℝ) ^ (L + 1) := by
      rw [pow_succ]; ring
    have hpow_le : (2⁻¹ : ℝ) ^ (L + 2) ≤ (2⁻¹ : ℝ) ^ (L + 1) := by
      have : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ (L + 2) := by positivity
      linarith
    rcases le_or_gt 0 (num (M (L + 2))) with hnonneg | hneg
    · have ha : (aFn p₀ : ℝ) = (num (M (L + 2)) : ℝ) := by
        dsimp only [aFn]
        exact_mod_cast Int.toNat_of_nonneg hnonneg
      rw [ha]
      have hlo := (abs_le.mp habs).1
      have hhi := (abs_le.mp habs).2
      constructor <;> linarith
    · have ha0 : aFn p₀ = 0 := Int.toNat_eq_zero.mpr (le_of_lt hneg)
      have hnum_neg : (num (M (L + 2)) : ℝ) / (dFn p₀ : ℝ) < 0 :=
        div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hneg) hdpos
      have hlo := (abs_le.mp habs).1
      simp only [ha0, Nat.cast_zero, zero_div, zero_add]
      constructor <;> linarith
  have hex : ∀ p₀ : List Bool, ∃ t : ℕ, stopPred p₀ t := by
    intro p₀
    set L := p₀.length
    have hεpos : (0 : ℝ) < (2⁻¹ : ℝ) ^ (L + 1) := by positivity
    have hfin_ex : ∃ F : Finset (List Bool),
        U.haltingProb - (2⁻¹ : ℝ) ^ (L + 1) <
          ∑ p ∈ F, (if U.halts p then (2⁻¹ : ℝ) ^ p.length else 0) := by
      by_contra hno
      push Not at hno
      have hle : U.haltingProb ≤ U.haltingProb - (2⁻¹ : ℝ) ^ (L + 1) :=
        Real.tsum_le_of_sum_le hnn hno
      linarith
    obtain ⟨F, hF⟩ := hfin_ex
    classical
    rw [← Finset.sum_filter] at hF
    set F' := F.filter (fun p => U.halts p)
    have htime : ∀ p ∈ F', ∃ t : ℕ, enum t = some p := fun p hp =>
      (henum_iff p).mp (Finset.mem_filter.mp hp).2
    let T : ℕ := F'.sup fun p =>
      if hp : p ∈ F' then Classical.choose (htime p hp) + 1 else 0
    have hsub : F' ⊆ (seenList enum T).toFinset := by
      intro p hp
      rw [List.mem_toFinset, mem_seenList_iff]
      refine ⟨Classical.choose (htime p hp), ?_, Classical.choose_spec (htime p hp)⟩
      have hleT : Classical.choose (htime p hp) + 1 ≤ T := by
        have hsup := Finset.le_sup (f := fun q =>
          if hq : q ∈ F' then Classical.choose (htime q hq) + 1 else 0) hp
        simp only [hp, dite_true] at hsup
        exact hsup
      omega
    have hsum_le :
        ∑ p ∈ F', (2⁻¹ : ℝ) ^ p.length ≤
          ∑ p ∈ (seenList enum T).toFinset, (2⁻¹ : ℝ) ^ p.length :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have h2 : (2⁻¹ : ℝ) ^ (L + 1) + (2⁻¹ : ℝ) ^ (L + 1) = (2⁻¹ : ℝ) ^ L := by
      rw [pow_succ]; ring
    have hub := (hu_bounds p₀).2
    refine ⟨T, (hstop_iff p₀ T).mpr ?_⟩
    linarith
  have haComp : Computable aFn :=
    primrec_int_toNat.to_comp.comp
      (hnum.comp (hM.comp
        (Computable.succ.comp (Computable.succ.comp Primrec.list_length.to_comp))))
  have hdComp : Computable dFn :=
    hden.comp (hM.comp
      (Computable.succ.comp (Computable.succ.comp Primrec.list_length.to_comp)))
  have hstop_comp : ComputablePred (fun q : List Bool × ℕ => stopPred q.1 q.2) := by
    have hL : Computable (fun q : List Bool × ℕ => q.1.length) :=
      Primrec.list_length.to_comp.comp Computable.fst
    have ha : Computable (fun q : List Bool × ℕ => aFn q.1) := haComp.comp Computable.fst
    have hd : Computable (fun q : List Bool × ℕ => dFn q.1) := hdComp.comp Computable.fst
    have hls : Computable (fun q : List Bool × ℕ => seenList enum q.2) :=
      hseen.to_comp.comp Computable.snd
    have hm : Computable (fun q : List Bool × ℕ => maxLen (seenList enum q.2)) :=
      primrec_maxLen.to_comp.comp hls
    have hs : Computable (fun q : List Bool × ℕ => dyadicSumNum (seenList enum q.2)) :=
      primrec_dyadicSumNum.to_comp.comp hls
    have hAdd : Computable₂ (· + · : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
    have hMul : Computable₂ (· * · : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
    have hPow : Computable (fun k : ℕ => 2 ^ k) := primrec_two_pow.to_comp
    have hlhs : Computable (fun q : List Bool × ℕ =>
        aFn q.1 * 2 ^ (maxLen (seenList enum q.2) + q.1.length + 2) +
          dFn q.1 * 2 ^ maxLen (seenList enum q.2)) :=
      hAdd.comp
        (hMul.comp ha (hPow.comp (hAdd.comp (hAdd.comp hm hL) (Computable.const 2))))
        (hMul.comp hd (hPow.comp hm))
    have hrhs : Computable (fun q : List Bool × ℕ =>
        dyadicSumNum (seenList enum q.2) * dFn q.1 * 2 ^ (q.1.length + 2) +
          dFn q.1 * 2 ^ (maxLen (seenList enum q.2) + 2)) :=
      hAdd.comp
        (hMul.comp (hMul.comp hs hd) (hPow.comp (hAdd.comp hL (Computable.const 2))))
        (hMul.comp hd (hPow.comp (hAdd.comp hm (Computable.const 2))))
    obtain ⟨inst, hlt⟩ := Primrec.nat_lt
    refine ComputablePred.computable_iff.mpr
      ⟨fun q => decide (stopPred q.1 q.2), ?_, funext fun q => by simp⟩
    exact (hlt.to_comp.comp (hlhs.pair hrhs)).of_eq fun q => by simp [stopPred]
  have hfind : Computable (fun p₀ : List Bool => Nat.find (hex p₀)) :=
    Computable.find hstop_comp hex
  have hdec_fn : Computable (fun p₀ : List Bool => memListBool p₀ (seenList enum (Nat.find (hex p₀)))) :=
    primrec_memListBool.to_comp.comp Computable.id (hseen.to_comp.comp hfind)
  refine ComputablePred.computable_iff.mpr ⟨_, hdec_fn, ?_⟩
  funext p₀
  apply propext
  rw [memListBool_eq_true]
  set t := Nat.find (hex p₀)
  constructor
  · intro hhalts
    by_contra hnotmem
    have hnotfin : p₀ ∉ (seenList enum t).toFinset := by
      rwa [List.mem_toFinset]
    have hsub_halts : ∀ p ∈ insert p₀ (seenList enum t).toFinset, U.halts p := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hmem
      · exact hhalts
      · rw [List.mem_toFinset, mem_seenList_iff] at hmem
        obtain ⟨s, _, hs⟩ := hmem
        exact (henum_iff p).mpr ⟨s, hs⟩
    have hsum_ins :
        (2⁻¹ : ℝ) ^ p₀.length + ∑ p ∈ (seenList enum t).toFinset, (2⁻¹ : ℝ) ^ p.length =
          ∑ p ∈ insert p₀ (seenList enum t).toFinset,
            (if U.halts p then (2⁻¹ : ℝ) ^ p.length else 0) := by
      rw [Finset.sum_insert hnotfin]
      simp only [hhalts, ite_true]
      congr 1
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [hsub_halts p (Finset.mem_insert_of_mem hp), ite_true]
    have hle_Om :
        ∑ p ∈ insert p₀ (seenList enum t).toFinset,
          (if U.halts p then (2⁻¹ : ℝ) ^ p.length else 0) ≤ U.haltingProb :=
      hsum_all.sum_le_tsum _ (fun p _ => hnn p)
    have hstop_t := (hstop_iff p₀ t).mp (Nat.find_spec (hex p₀))
    have hu_ge := (hu_bounds p₀).1
    linarith
  · intro hmem
    obtain ⟨s, _, hs⟩ := (mem_seenList_iff enum t p₀).mp hmem
    exact (henum_iff p₀).mpr ⟨s, hs⟩

theorem universal_prefix_halting_prob_uncomputable (U : PrefixFreeREMachine)
    (hU : U.IsUniversal) :
    0 < U.haltingProb ∧ U.haltingProb < 1 ∧ ¬ IsComputableReal U.haltingProb := by
  obtain ⟨hpos, hlt1⟩ := (prefixFreeREMachine_kraft_and_bounds U).2 hU
  refine ⟨hpos, hlt1, fun hcomp => ?_⟩
  have hdec := halts_computable_of_computable_haltingProb U hcomp
  obtain ⟨c, hc, _⟩ := hU KMachine
  obtain ⟨f, hf, hfeq⟩ := ComputablePred.computable_iff.mp hdec
  apply ComputablePred.halting_problem 0
  have hmap : Computable (fun code : Code => c ++ unaryCode (Encodable.encode code)) :=
    Primrec.list_append.to_comp.comp (Computable.const c)
      (primrec_unaryCode.to_comp.comp Computable.encode)
  refine ComputablePred.computable_iff.mpr ⟨fun code => f (c ++ unaryCode (Encodable.encode code)),
    hf.comp hmap, ?_⟩
  funext code
  have hf_at : U.halts (c ++ unaryCode (Encodable.encode code)) =
      (f (c ++ unaryCode (Encodable.encode code)) : Prop) :=
    congrFun hfeq (c ++ unaryCode (Encodable.encode code))
  rw [← hf_at]
  apply propext
  constructor
  · intro hdom
    refine ⟨0, (hc (unaryCode (Encodable.encode code)) 0).mpr ?_⟩
    exact ⟨rfl, Encodable.encode code, rfl, by simpa [Denumerable.ofNat_encode] using hdom⟩
  · rintro ⟨i, hi⟩
    obtain ⟨rfl, n, hn, hdom⟩ := (hc (unaryCode (Encodable.encode code)) i).mp hi
    have h1 : unaryCode (Encodable.encode code) ++ [] <+: unaryCode n ++ [] := by
      simp [hn]
    obtain ⟨heq, _⟩ := unaryCode_append_prefix h1
    rw [← heq, Denumerable.ofNat_encode] at hdom
    exact hdom

private def isPrefixBool (p q : List Bool) : Bool :=
  decide (q.take p.length = p)

private lemma isPrefixBool_eq_true (p q : List Bool) :
    isPrefixBool p q = true ↔ p <+: q := by
  unfold isPrefixBool
  rw [decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨q.drop p.length, ?_⟩
    calc
      p ++ q.drop p.length = q.take p.length ++ q.drop p.length := by rw [h]
      _ = q := List.take_append_drop _ _
  · rintro ⟨r, rfl⟩
    exact List.take_left

private lemma primrec_isPrefixBool : Primrec₂ isPrefixBool :=
  (Primrec.eq.decide.comp
    (Primrec.list_take.comp (Primrec.list_length.comp Primrec.fst) Primrec.snd)
    Primrec.fst).to₂.of_eq fun _ _ => rfl

private def compatiblePair (a b : List Bool × ℕ) : Bool :=
  (!(isPrefixBool a.1 b.1) && !(isPrefixBool b.1 a.1)) ||
    (decide (a.1 = b.1) && decide (a.2 = b.2))

private lemma compatiblePair_eq_true (a b : List Bool × ℕ) :
    compatiblePair a b = true ↔
      ((a.1 <+: b.1 → a.1 = b.1 ∧ a.2 = b.2) ∧ (b.1 <+: a.1 → b.1 = a.1 ∧ b.2 = a.2)) := by
  unfold compatiblePair
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    ne_eq, isPrefixBool_eq_true, decide_eq_true_eq]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    · exact ⟨fun _ => ⟨h1, h2⟩, fun _ => ⟨h1.symm, h2.symm⟩⟩
  · rintro ⟨h1, h2⟩
    by_cases hab : a.1 <+: b.1
    · exact Or.inr (h1 hab)
    · by_cases hba : b.1 <+: a.1
      · have h := h2 hba
        exact Or.inr ⟨h.1.symm, h.2.symm⟩
      · exact Or.inl ⟨hab, hba⟩

private lemma primrec_compatiblePair : Primrec₂ compatiblePair := by
  have h1 : Primrec (fun q : (List Bool × ℕ) × (List Bool × ℕ) =>
      !(isPrefixBool q.1.1 q.2.1)) :=
    Primrec.not.comp (primrec_isPrefixBool.comp
      (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
  have h2 : Primrec (fun q : (List Bool × ℕ) × (List Bool × ℕ) =>
      !(isPrefixBool q.2.1 q.1.1)) :=
    Primrec.not.comp (primrec_isPrefixBool.comp
      (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))
  have h3 : Primrec (fun q : (List Bool × ℕ) × (List Bool × ℕ) => decide (q.1.1 = q.2.1)) :=
    Primrec.eq.decide.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
  have h4 : Primrec (fun q : (List Bool × ℕ) × (List Bool × ℕ) => decide (q.1.2 = q.2.2)) :=
    Primrec.eq.decide.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)
  exact (Primrec.or.comp (Primrec.and.comp h1 h2) (Primrec.and.comp h3 h4)).to₂.of_eq fun _ _ => rfl

private def evalPairStep (c : Code) (t : ℕ) : Option (List Bool × ℕ) :=
  let kn := Nat.unpair t
  cond (evaln kn.1 c kn.2).isSome (decodeProgOut kn.2) none

private lemma primrec_evalPairStep : Primrec₂ evalPairStep := by
  have hev : Primrec (fun q : Code × ℕ => evaln (Nat.unpair q.2).1 q.1 (Nat.unpair q.2).2) :=
    primrec_evaln.comp
      (((Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).pair Primrec.fst).pair
        (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
  have his : Primrec (fun q : Code × ℕ => (evaln (Nat.unpair q.2).1 q.1 (Nat.unpair q.2).2).isSome) :=
    (Primrec.option_casesOn hev (Primrec.const false) (Primrec.const true).to₂).of_eq fun q => by
      cases evaln (Nat.unpair q.2).1 q.1 (Nat.unpair q.2).2 <;> rfl
  have hdec : Primrec (fun q : Code × ℕ => decodeProgOut (Nat.unpair q.2).2) :=
    primrec_decodeProgOut.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
  exact (Primrec.cond his hdec (Primrec.const none)).to₂.of_eq fun _ _ => rfl

private def acceptedUpTo (c : Code) (t : ℕ) : List (List Bool × ℕ) :=
  Nat.rec (motive := fun _ => List (List Bool × ℕ)) [] (fun s prev =>
    Option.casesOn (motive := fun _ => List (List Bool × ℕ)) (evalPairStep c s) prev
      (fun a => cond (prev.all (fun b => compatiblePair a b)) (a :: prev) prev)) t

private lemma primrec_acceptedUpTo : Primrec₂ acceptedUpTo := by
  have hsome : Primrec₂ (fun (r : (Code × ℕ) × (ℕ × List (List Bool × ℕ)))
      (a : List Bool × ℕ) =>
      cond (r.2.2.all (fun b => compatiblePair a b)) (a :: r.2.2) r.2.2) :=
    (Primrec.cond
      (Primrec.list_all (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (primrec_compatiblePair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂)
      (Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).to₂
  have hstep : Primrec₂ (fun (p : Code × ℕ) (q : ℕ × List (List Bool × ℕ)) =>
      Option.casesOn (motive := fun _ => List (List Bool × ℕ)) (evalPairStep p.1 q.1) q.2
        (fun a => cond (q.2.all (fun b => compatiblePair a b)) (a :: q.2) q.2)) :=
    (Primrec.option_casesOn
      (primrec_evalPairStep.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd) hsome).to₂
  exact (Primrec.nat_rec' Primrec.snd (Primrec.const []) hstep).to₂.of_eq fun _ _ => rfl

private lemma acceptedUpTo_mono (c : Code) {s t : ℕ} (hst : s ≤ t) :
    ∀ a, a ∈ acceptedUpTo c s → a ∈ acceptedUpTo c t := by
  induction t, hst using Nat.le_induction with
  | base => exact fun _ ha => ha
  | succ t _ ih =>
    intro a ha
    have hprev := ih a ha
    change a ∈ Option.casesOn (motive := fun _ => List (List Bool × ℕ))
      (evalPairStep c t) (acceptedUpTo c t)
      (fun x => cond ((acceptedUpTo c t).all (fun b => compatiblePair x b))
        (x :: acceptedUpTo c t) (acceptedUpTo c t))
    cases evalPairStep c t with
    | none => exact hprev
    | some x =>
      cases hall : (acceptedUpTo c t).all (fun b => compatiblePair x b) <;>
        simp [hall, hprev]

private lemma acceptedUpTo_prefix_free (c : Code) : ∀ (t : ℕ),
    ∀ ⦃p q i j⦄, (p, i) ∈ acceptedUpTo c t → (q, j) ∈ acceptedUpTo c t →
      p <+: q → p = q ∧ i = j := by
  intro t
  induction t with
  | zero =>
    intro _ _ _ _ h
    cases h
  | succ t ih =>
    intro p q i j hp hq hpq
    change (p, i) ∈ Option.casesOn (motive := fun _ => List (List Bool × ℕ))
      (evalPairStep c t) (acceptedUpTo c t)
      (fun x => cond ((acceptedUpTo c t).all (fun b => compatiblePair x b))
        (x :: acceptedUpTo c t) (acceptedUpTo c t)) at hp
    change (q, j) ∈ Option.casesOn (motive := fun _ => List (List Bool × ℕ))
      (evalPairStep c t) (acceptedUpTo c t)
      (fun x => cond ((acceptedUpTo c t).all (fun b => compatiblePair x b))
        (x :: acceptedUpTo c t) (acceptedUpTo c t)) at hq
    cases he : evalPairStep c t with
    | none =>
      rw [he] at hp hq
      exact ih hp hq hpq
    | some x =>
      rw [he] at hp hq
      cases hall : (acceptedUpTo c t).all (fun b => compatiblePair x b) with
      | false =>
        simp only [hall, Bool.cond_false] at hp hq
        exact ih hp hq hpq
      | true =>
        simp only [hall, Bool.cond_true, List.mem_cons] at hp hq
        have hall' : ∀ b ∈ acceptedUpTo c t, compatiblePair x b = true :=
          List.all_eq_true.mp hall
        rcases hp with hpx | hp' <;> rcases hq with hqx | hq'
        · have h := hpx.trans hqx.symm
          exact Prod.mk.inj h
        · rw [← hpx] at hall'
          exact ((compatiblePair_eq_true (p, i) (q, j)).mp (hall' (q, j) hq')).1 hpq
        · rw [← hqx] at hall'
          exact ((compatiblePair_eq_true (q, j) (p, i)).mp (hall' (p, i) hp')).2 hpq
        · exact ih hp' hq' hpq

private def simOutputs (c : Code) (p : List Bool) (i : ℕ) : Prop :=
  ∃ t : ℕ, (p, i) ∈ acceptedUpTo c t

private lemma simOutputs_prefix_free (c : Code) ⦃p q : List Bool⦄ ⦃i j : ℕ⦄
    (hp : simOutputs c p i) (hq : simOutputs c q j) (hpq : p <+: q) : p = q ∧ i = j := by
  obtain ⟨t₁, ht₁⟩ := hp
  obtain ⟨t₂, ht₂⟩ := hq
  exact acceptedUpTo_prefix_free c (max t₁ t₂)
    (acceptedUpTo_mono c (le_max_left t₁ t₂) _ ht₁)
    (acceptedUpTo_mono c (le_max_right t₁ t₂) _ ht₂) hpq

def universalMachine : PrefixFreeREMachine where
  outputs w i := ∃ (e : ℕ) (p : List Bool), w = unaryCode e ++ p ∧ simOutputs (ofNat Code e) p i
  enumerable := by
    let memPair : (List Bool × ℕ) → List (List Bool × ℕ) → Bool :=
      fun a ls => ls.any (fun b => decide (a = b))
    have hmemPair : Primrec₂ memPair :=
      (Primrec.list_any Primrec.snd
        (Primrec.eq.decide.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).to₂.of_eq fun _ _ => rfl
    let decodeTriple : ℕ → Option (ℕ × (List Bool × ℕ)) := fun n =>
      (decodeProgOut n).bind fun wi =>
        (splitUnary wi.1).map fun ep => (ep.1, (ep.2, wi.2))
    have hdecodeTriple : Primrec decodeTriple :=
      Primrec.option_bind primrec_decodeProgOut
        (Primrec.option_map (primrec_splitUnary.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.pair (Primrec.fst.comp Primrec.snd)
            (Primrec.pair (Primrec.snd.comp Primrec.snd)
              (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).to₂).to₂
    have hcheck : Primrec₂ (fun (tr : ℕ × (List Bool × ℕ)) (t : ℕ) =>
        memPair tr.2 (acceptedUpTo (ofNat Code tr.1) t)) :=
      (hmemPair.comp (Primrec.snd.comp Primrec.fst)
        (primrec_acceptedUpTo.comp
          ((Primrec.ofNat Code).comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)).to₂
    have hsearch : Partrec (fun tr : ℕ × (List Bool × ℕ) =>
        Nat.rfind fun t => Part.some (memPair tr.2 (acceptedUpTo (ofNat Code tr.1) t))) :=
      Partrec.rfind hcheck.to_comp.partrec₂
    have hpart : Partrec (fun n : ℕ =>
        (decodeTriple n : Part (ℕ × (List Bool × ℕ))).bind fun tr =>
          Nat.rfind fun t => Part.some (memPair tr.2 (acceptedUpTo (ofNat Code tr.1) t))) :=
      (hdecodeTriple.to_comp.ofOption).bind (hsearch.comp Computable.snd).to₂
    refine hpart.dom_re.of_eq fun n => ?_
    simp only [Part.dom_iff_mem, Part.mem_bind_iff, Part.mem_coe, Option.mem_def]
    constructor
    · rintro ⟨t, ⟨e, p, i⟩, htr, ht⟩
      have htrue : memPair (p, i) (acceptedUpTo (ofNat Code e) t) = true := by
        simpa using Nat.rfind_spec ht
      have hmem : (p, i) ∈ acceptedUpTo (ofNat Code e) t := by
        rcases List.any_eq_true.mp htrue with ⟨b, hb, hbeq⟩
        rwa [of_decide_eq_true hbeq]
      dsimp only [decodeTriple] at htr
      rw [Option.bind_eq_some_iff] at htr
      rcases htr with ⟨⟨w, i'⟩, hdec, hmap⟩
      rw [Option.map_eq_some_iff] at hmap
      rcases hmap with ⟨⟨e', p'⟩, hsp, hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, hp_eq⟩
      rcases Prod.mk.inj hp_eq with ⟨rfl, rfl⟩
      exact ⟨w, i', (decodeProgOut_eq_some n w i').mp hdec, e', p',
        (splitUnary_eq_some w e' p').mp hsp, t, hmem⟩
    · rintro ⟨w, i, henc, e, p, rfl, t, hmem⟩
      have htr : decodeTriple n = some (e, (p, i)) := by
        dsimp only [decodeTriple]
        rw [(decodeProgOut_eq_some n (unaryCode e ++ p) i).mpr henc]
        simp [(splitUnary_eq_some (unaryCode e ++ p) e p).mpr rfl]
      have hdom : (Nat.rfind fun k =>
          (Part.some (memPair (p, i) (acceptedUpTo (ofNat Code e) k)) : Part Bool)).Dom := by
        apply Nat.rfind_dom.mpr
        refine ⟨t, ?_, fun _ => Part.some_dom _⟩
        have : memPair (p, i) (acceptedUpTo (ofNat Code e) t) = true :=
          List.any_eq_true.mpr ⟨(p, i), hmem, decide_eq_true rfl⟩
        simpa using this
      obtain ⟨k, hk⟩ := Part.dom_iff_mem.mp hdom
      exact ⟨k, (e, (p, i)), htr, hk⟩
  prefix_free := by
    rintro w₁ w₂ i j ⟨e₁, p₁, rfl, h₁⟩ ⟨e₂, p₂, rfl, h₂⟩ hw
    obtain ⟨rfl, hp⟩ := unaryCode_append_prefix hw
    obtain ⟨rfl, rfl⟩ := simOutputs_prefix_free (ofNat Code e₁) h₁ h₂ hp
    exact ⟨rfl, rfl⟩

private lemma evalPairStep_sound (V : PrefixFreeREMachine) (c : Code)
    (hc : ∀ n, (eval c n).Dom ↔ ∃ p i, Encodable.encode (p.map Bool.toNat, i) = n ∧ V.outputs p i)
    {t : ℕ} {p : List Bool} {i : ℕ} (h : evalPairStep c t = some (p, i)) : V.outputs p i := by
  unfold evalPairStep at h
  cases his : (evaln (Nat.unpair t).1 c (Nat.unpair t).2).isSome with
  | false => simp [his] at h
  | true =>
    simp only [his, Bool.cond_true] at h
    have henc := (decodeProgOut_eq_some (Nat.unpair t).2 p i).mp h
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp his
    have hdom : (eval c (Nat.unpair t).2).Dom :=
      Part.dom_iff_mem.mpr ⟨y, evaln_sound (Option.mem_def.mpr hy)⟩
    obtain ⟨p', i', henc', hout'⟩ := (hc (Nat.unpair t).2).mp hdom
    have heq := Encodable.encode_injective (henc'.trans henc.symm)
    rcases Prod.mk.inj heq with ⟨hmap, rfl⟩
    have hp : p' = p := map_boolToNat_injective hmap
    subst hp
    exact hout'

private lemma acceptedUpTo_sound (V : PrefixFreeREMachine) (c : Code)
    (hc : ∀ n, (eval c n).Dom ↔ ∃ p i, Encodable.encode (p.map Bool.toNat, i) = n ∧ V.outputs p i) :
    ∀ t p i, (p, i) ∈ acceptedUpTo c t → V.outputs p i := by
  intro t
  induction t with
  | zero =>
    intro _ _ h
    cases h
  | succ t ih =>
    intro p i h
    change (p, i) ∈ Option.casesOn (motive := fun _ => List (List Bool × ℕ))
      (evalPairStep c t) (acceptedUpTo c t)
      (fun x => cond ((acceptedUpTo c t).all (fun b => compatiblePair x b))
        (x :: acceptedUpTo c t) (acceptedUpTo c t)) at h
    cases he : evalPairStep c t with
    | none =>
      rw [he] at h
      exact ih p i h
    | some x =>
      rw [he] at h
      cases hall : (acceptedUpTo c t).all (fun b => compatiblePair x b) with
      | false =>
        simp only [hall, Bool.cond_false] at h
        exact ih p i h
      | true =>
        simp only [hall, Bool.cond_true, List.mem_cons] at h
        rcases h with rfl | hprev
        · exact evalPairStep_sound V c hc he
        · exact ih p i hprev

theorem exists_universal_prefixFreeREMachine :
    ∃ U : PrefixFreeREMachine, U.IsUniversal := by
  refine ⟨universalMachine, fun V => ?_⟩
  obtain ⟨cV, hcV⟩ := rePred_exists_code V.enumerable
  let e := Encodable.encode cV
  refine ⟨unaryCode e, ?_, ?_⟩
  · intro p i
    constructor
    · rintro ⟨e', p', heq, t, ht⟩
      have hpref : unaryCode e ++ p <+: unaryCode e' ++ p' := by rw [heq]
      obtain ⟨rfl, _⟩ := unaryCode_append_prefix hpref
      have hp : p = p' := List.append_cancel_left heq
      subst hp
      rw [Denumerable.ofNat_encode] at ht
      exact acceptedUpTo_sound V cV hcV t p i ht
    · intro hout
      refine ⟨e, p, rfl, ?_⟩
      rw [Denumerable.ofNat_encode]
      let n := Encodable.encode (p.map Bool.toNat, i)
      have hdom : (eval cV n).Dom := (hcV n).mpr ⟨p, i, rfl, hout⟩
      obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hdom
      obtain ⟨k, hk⟩ := evaln_complete.mp hy
      let t := Nat.pair k n
      have hstep : evalPairStep cV t = some (p, i) := by
        unfold evalPairStep
        simp only [t, Nat.unpair_pair]
        have his : (evaln k cV n).isSome = true := by
          rw [Option.mem_def] at hk
          simp [hk]
        rw [his, Bool.cond_true]
        exact (decodeProgOut_eq_some n p i).mpr rfl
      have hall : (acceptedUpTo cV t).all (fun b => compatiblePair (p, i) b) = true := by
        rw [List.all_eq_true]
        rintro ⟨q, j⟩ hqj
        have hqout := acceptedUpTo_sound V cV hcV t q j hqj
        rw [compatiblePair_eq_true]
        exact ⟨fun hpq => V.prefix_free hout hqout hpq,
          fun hqp => V.prefix_free hqout hout hqp⟩
      refine ⟨t + 1, ?_⟩
      change (p, i) ∈ Option.casesOn (motive := fun _ => List (List Bool × ℕ))
        (evalPairStep cV t) (acceptedUpTo cV t)
        (fun x => cond ((acceptedUpTo cV t).all (fun b => compatiblePair x b))
          (x :: acceptedUpTo cV t) (acceptedUpTo cV t))
      rw [hstep]
      simp [hall]
  · intro p hp ⟨i, e', r, heq, _⟩
    rw [heq] at hp
    have hp' : unaryCode e' ++ r <+: unaryCode e ++ [] := by simpa using hp
    obtain ⟨rfl, hr⟩ := unaryCode_append_prefix hp'
    have hrnil : r = [] := List.prefix_nil.mp hr
    rw [heq, hrnil, List.append_nil]

theorem exists_universal_uncomputable_halting_prob :
    ∃ U : PrefixFreeREMachine,
      U.IsUniversal ∧ 0 < U.haltingProb ∧ U.haltingProb < 1 ∧
        ¬ IsComputableReal U.haltingProb := by
  obtain ⟨U, hU⟩ := exists_universal_prefixFreeREMachine
  exact ⟨U, hU, universal_prefix_halting_prob_uncomputable U hU⟩

theorem isComputableReal_of_rat (a : ℤ) (b : ℕ) (hb : 0 < b) :
    IsComputableReal ((a : ℝ) / (b : ℝ)) :=
  ⟨fun _ => a, fun _ => b, fun _ => 0,
    Computable.const a, Computable.const b, Computable.const 0,
    fun k => ⟨hb, by simp⟩⟩

theorem finite_prefix_machine_controls :
    (twoProgramMachine.haltingProb = 3 / 4 ∧
      IsComputableReal twoProgramMachine.haltingProb ∧
      ¬ twoProgramMachine.IsUniversal) ∧
    (emptyMachine.haltingProb = 0 ∧
      IsComputableReal emptyMachine.haltingProb ∧
      ¬ emptyMachine.IsUniversal) := by
  have htwo_halts : ∀ p : List Bool, twoProgramMachine.halts p ↔ p = [false] ∨ p = [true, false] := by
    intro p
    constructor
    · rintro ⟨i, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨1, Or.inr ⟨rfl, rfl⟩⟩
  have htwo_prob : twoProgramMachine.haltingProb = 3 / 4 := by
    unfold PrefixFreeREMachine.haltingProb
    rw [tsum_eq_sum (s := ({[false], [true, false]} : Finset (List Bool)))]
    · have hne : ([false] : List Bool) ≠ [true, false] := by decide
      rw [Finset.sum_pair hne]
      have h1 : twoProgramMachine.halts [false] := (htwo_halts _).mpr (Or.inl rfl)
      have h2 : twoProgramMachine.halts [true, false] := (htwo_halts _).mpr (Or.inr rfl)
      simp only [h1, h2, ite_true, List.length_cons, List.length_nil]
      norm_num
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      have hnh : ¬ twoProgramMachine.halts p := fun hh => by
        rcases (htwo_halts p).mp hh with rfl | rfl
        · exact hp.1 rfl
        · exact hp.2 rfl
      simp [hnh]
  have htwo_comp : IsComputableReal twoProgramMachine.haltingProb := by
    rw [htwo_prob]
    simpa using isComputableReal_of_rat 3 4 (by omega)
  have htwo_not_univ : ¬ twoProgramMachine.IsUniversal := fun hU =>
    (universal_prefix_halting_prob_uncomputable twoProgramMachine hU).2.2 htwo_comp
  have hempty_prob : emptyMachine.haltingProb = 0 := by
    unfold PrefixFreeREMachine.haltingProb
    have hnh : ∀ p : List Bool, ¬ emptyMachine.halts p := fun _ ⟨_, h⟩ => h
    simp [hnh]
  have hempty_comp : IsComputableReal emptyMachine.haltingProb := by
    rw [hempty_prob]
    simpa using isComputableReal_of_rat 0 1 (by omega)
  have hempty_not_univ : ¬ emptyMachine.IsUniversal := fun hU => by
    have hpos := (universal_prefix_halting_prob_uncomputable emptyMachine hU).1
    linarith
  exact ⟨⟨htwo_prob, htwo_comp, htwo_not_univ⟩, ⟨hempty_prob, hempty_comp, hempty_not_univ⟩⟩

assert_pure_kernel prefixFreeREMachine_kraft_and_bounds
assert_pure_kernel universal_prefix_halting_prob_uncomputable
assert_pure_kernel exists_universal_prefixFreeREMachine
assert_pure_kernel exists_universal_uncomputable_halting_prob
assert_pure_kernel isComputableReal_of_rat
assert_pure_kernel finite_prefix_machine_controls

end PhysProof.AlgorithmicInfo
