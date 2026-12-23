import Mathlib.Computability.RE
import Mathlib.Tactic
import PhysProof.Util.AssertPureKernel

/-! Computable Blind Spots — One computable map sends every sound certifier of a halting-encoded gap property to a gapped instance that it misses. -/

open Nat.Partrec (Code)
open Encodable Denumerable

namespace PhysProof.Foundations.Computability.BlindSpot

variable {α : Type*} [Primcodable α]

def Accepts (s : Code) (a : α) : Prop := (s.eval (encode a)).Dom

def selfApply (c : Code) : Code := Code.comp c (Code.const (encode c))

lemma eval_comp_const (c : Code) (m n : ℕ) : (Code.comp c (Code.const m)).eval n = c.eval m := by
  change (Code.const m).eval n >>= c.eval = c.eval m
  rw [Code.eval_const]
  exact Part.bind_some _ _

lemma eval_selfApply (c : Code) (n : ℕ) : (selfApply c).eval n = c.eval (encode c) :=
  eval_comp_const c _ n

private lemma const_computable₂ : Computable₂ fun (_ : ℕ) (_ : Unit) => (0 : ℕ) :=
  (Computable.const (0 : ℕ) : Computable fun _ : ℕ × Unit => (0 : ℕ)).to₂

lemma selfApply_computable : Computable selfApply :=
  (Code.primrec₂_comp.comp Primrec.id (Code.primrec_const.comp Primrec.encode)).to_comp

theorem exists_diagonal (enc : Code → α) (henc : Computable enc) :
    ∃ g : Code → Code, Computable g ∧
      ∀ s : Code, ((g s).eval 0).Dom ↔ Accepts s (enc (g s)) := by
  have hU : Partrec fun p : ℕ => (ofNat Code p.unpair.1).eval
      (encode (enc (selfApply (ofNat Code p.unpair.2)))) :=
    Code.eval_part.comp
      ((Computable.ofNat Code).comp (Computable.fst.comp Computable.unpair))
      (Computable.encode.comp (henc.comp (selfApply_computable.comp
        ((Computable.ofNat Code).comp (Computable.snd.comp Computable.unpair)))))
  obtain ⟨u, hu⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hU)
  have hA : Computable fun s : Code => Code.curry u (encode s) :=
    (Code.primrec₂_curry.comp (Primrec.const u) Primrec.encode).to_comp
  refine ⟨fun s => selfApply (Code.curry u (encode s)), selfApply_computable.comp hA, fun s => ?_⟩
  rw [eval_selfApply, Code.eval_curry, hu]
  simp only [Nat.unpair_pair, ofNat_encode]
  exact Iff.rfl

section Promise

variable (enc : Code → α) (henc : Computable enc) {Gapped Gapless : α → Prop}
  (h₁ : ∀ c, (c.eval 0).Dom → Gapless (enc c)) (h₂ : ∀ c, ¬ (c.eval 0).Dom → Gapped (enc c))

include henc h₁ h₂

theorem computable_blind_spot :
    ∃ G : Code → α, Computable G ∧ ∀ s : Code, (∀ a, Gapless a → ¬ Accepts s a) →
      Gapped (G s) ∧ ¬ Accepts s (G s) := by
  obtain ⟨g, hg, hs⟩ := exists_diagonal enc henc
  refine ⟨fun s => enc (g s), henc.comp hg, fun s hsound => ?_⟩
  have hno : ¬ ((g s).eval 0).Dom := fun hd => hsound _ (h₁ _ hd) ((hs s).mp hd)
  exact ⟨h₂ _ hno, fun ha => hno ((hs s).mpr ha)⟩

theorem computable_sequence_misses (s : ℕ → Code) (hs : Computable s)
    (hsound : ∀ n a, Gapless a → ¬ Accepts (s n) a) :
    ∃ a, Gapped a ∧ ∀ n, ¬ Accepts (s n) a := by
  have hf : Partrec fun x : ℕ =>
      Nat.rfindOpt fun m => Code.evaln m.unpair.1 (s m.unpair.2) x := by
    refine Partrec.rfindOpt (f := fun x m => Code.evaln m.unpair.1 (s m.unpair.2) x) ?_
    exact Code.primrec_evaln.to_comp.comp
      (((Computable.fst.comp (Computable.unpair.comp Computable.snd)).pair
        (hs.comp (Computable.snd.comp (Computable.unpair.comp Computable.snd)))).pair
          Computable.fst)
  obtain ⟨t, ht⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hf)
  have hacc : ∀ a : α, Accepts t a ↔ ∃ n, Accepts (s n) a := by
    intro a
    unfold Accepts
    rw [ht, Nat.rfindOpt_dom]
    constructor
    · rintro ⟨m, x, hx⟩
      exact ⟨m.unpair.2, Part.dom_iff_mem.mpr ⟨x, Code.evaln_sound hx⟩⟩
    · rintro ⟨n, hn⟩
      obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp hn
      obtain ⟨k, hk⟩ := Code.evaln_complete.mp hx
      exact ⟨Nat.pair k n, x, by simpa using hk⟩
  obtain ⟨G, _, hG⟩ := computable_blind_spot enc henc h₁ h₂
  obtain ⟨hgap, hmiss⟩ := hG t fun a ha hta => by
    obtain ⟨n, hn⟩ := (hacc a).mp hta
    exact hsound n a ha hn
  exact ⟨G t, hgap, fun n hn => hmiss ((hacc _).mpr ⟨n, hn⟩)⟩

theorem dual_search_silent (S : α → ℕ → Option Bool) (hS : Computable₂ S)
    (htrue : ∀ a b, S a b = some true → ¬ Gapless a)
    (hfalse : ∀ a b, S a b = some false → ¬ Gapped a) :
    ∃ a, Gapped a ∧ ∀ b, S a b = none := by
  have hf : Partrec fun x : ℕ => Nat.rfindOpt fun b =>
      (decode (α := α) x).bind fun a => (S a b).bind fun v => bif v then some () else none := by
    refine Partrec.rfindOpt (f := fun x b =>
      (decode (α := α) x).bind fun a => (S a b).bind fun v => bif v then some () else none) ?_
    refine Computable.option_bind (Computable.decode.comp Computable.fst) ?_
    refine Computable.option_bind (hS.comp Computable.snd (Computable.snd.comp Computable.fst)) ?_
    exact Computable.cond Computable.snd (Computable.const _) (Computable.const _)
  obtain ⟨t, ht⟩ := Code.exists_code.mp (Partrec.nat_iff.mp
    (hf.map const_computable₂))
  have hacc : ∀ a : α, Accepts t a ↔ ∃ b, S a b = some true := by
    intro a
    unfold Accepts
    rw [ht]
    change (Nat.rfindOpt _).Dom ↔ _
    rw [Nat.rfindOpt_dom]
    simp only [encodek, Option.bind_some]
    refine exists_congr fun b => ?_
    rcases h : S a b with _ | _ | _ <;> simp
  obtain ⟨G, _, hG⟩ := computable_blind_spot enc henc h₁ h₂
  obtain ⟨hgap, hmiss⟩ := hG t fun a ha hta => by
    obtain ⟨b, hb⟩ := (hacc a).mp hta
    exact htrue a b hb ha
  refine ⟨G t, hgap, fun b => ?_⟩
  rcases h : S (G t) b with _ | _ | _
  · rfl
  · exact absurd hgap (hfalse _ b h)
  · exact absurd ((hacc _).mpr ⟨b, h⟩) hmiss

theorem exists_computable_instances_of_rePred {p : ℕ → Prop} (hp : REPred p) :
    ∃ H : ℕ → α, Computable H ∧ ∀ n, (p n → Gapless (H n)) ∧ (¬ p n → Gapped (H n)) := by
  have hp' : Partrec fun n : ℕ => (Part.assert (p n) fun _ => Part.some ()).map fun _ => (0 : ℕ) :=
    hp.map const_computable₂
  obtain ⟨u, hu⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hp')
  let k : ℕ → Code := fun n => Code.comp u (Code.const n)
  have hk : Computable k :=
    (Code.primrec₂_comp.comp (Primrec.const u) (Code.primrec_const.comp Primrec.id)).to_comp
  have hdom : ∀ n, ((k n).eval 0).Dom ↔ p n := fun n => by
    rw [show (k n).eval 0 = u.eval n from eval_comp_const u n 0, hu]
    simp [Part.assert]
  exact ⟨fun n => enc (k n), henc.comp hk, fun n =>
    ⟨fun h => h₁ _ ((hdom n).mpr h), fun h => h₂ _ (mt (hdom n).mp h)⟩⟩

theorem semidecidable_misses {p : α → Prop} (hp : REPred p) (hsound : ∀ a, Gapless a → ¬ p a) :
    ∃ a, Gapped a ∧ ¬ p a := by
  have hf : Partrec fun x : ℕ => Part.bind (decode (α := α) x : Part α) fun a =>
      (Part.assert (p a) fun _ => Part.some ()).map fun _ => (0 : ℕ) :=
    Computable.decode.ofOption.bind ((hp.comp Computable.snd).map
      (Computable.const (0 : ℕ) : Computable fun _ : (ℕ × α) × Unit => (0 : ℕ)).to₂)
  obtain ⟨t, ht⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hf)
  have hacc : ∀ a : α, Accepts t a ↔ p a := by
    intro a
    unfold Accepts
    rw [ht]
    simp [Part.assert]
  obtain ⟨G, _, hG⟩ := computable_blind_spot enc henc h₁ h₂
  obtain ⟨hgap, hmiss⟩ := hG t fun a ha hta => hsound a ha ((hacc a).mp hta)
  exact ⟨G t, hgap, fun h => hmiss ((hacc _).mpr h)⟩

end Promise

assert_pure_kernel exists_diagonal
assert_pure_kernel computable_blind_spot
assert_pure_kernel computable_sequence_misses
assert_pure_kernel dual_search_silent
assert_pure_kernel exists_computable_instances_of_rePred
assert_pure_kernel semidecidable_misses

end PhysProof.Foundations.Computability.BlindSpot
