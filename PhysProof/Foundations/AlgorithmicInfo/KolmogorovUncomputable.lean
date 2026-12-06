import Mathlib.Computability.Halting
import Mathlib.Data.Nat.Log
import Mathlib.Tactic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.AlgorithmicInfo.KolmogorovComplexity

/-! Least-Index Complexity Is Uncomputable (Code numbering) — One result family, for ONE concrete machine — Mathlib's numbering of Nat.Partrec.Code run on input 0. -/

set_option linter.style.longLine false

namespace PhysProof.KolmogorovUncomputable

open Nat.Partrec (Code)
open Nat.Partrec.Code
open Encodable Denumerable

theorem unbounded_of_injective {g : ℕ → ℕ} (hg : Function.Injective g) (b : ℕ) :
    ∃ x, b < g x := by
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := (Set.infinite_range_of_injective hg).exists_gt b
  exact ⟨x, hx⟩

theorem exists_program (x : ℕ) : ∃ e : ℕ, x ∈ eval (ofNat Code e) 0 :=
  ⟨encode (Code.const x), by rw [ofNat_encode, eval_const]; exact Part.mem_some x⟩

open Classical in
noncomputable def Kc (x : ℕ) : ℕ := Nat.find (exists_program x)

open Classical in
theorem Kc_spec (x : ℕ) : x ∈ eval (ofNat Code (Kc x)) 0 := Nat.find_spec (exists_program x)

open Classical in
theorem Kc_le_of_mem {x : ℕ} {c : Code} (h : x ∈ eval c 0) : Kc x ≤ encode c :=
  Nat.find_min' (exists_program x) (by rw [ofNat_encode]; exact h)

open Classical in
theorem Kc_le_of_mem_ofNat {x e : ℕ} (h : x ∈ eval (ofNat Code e) 0) : Kc x ≤ e :=
  Nat.find_min' (exists_program x) h

theorem Kc_injective : Function.Injective Kc := by
  intro x y hxy
  have hx := Kc_spec x
  rw [hxy] at hx
  exact Part.mem_unique hx (Kc_spec y)

theorem exists_Kc_gt (b : ℕ) : ∃ x : ℕ, b < Kc x := unbounded_of_injective Kc_injective b

theorem Kc_le_const (x : ℕ) : Kc x ≤ encode (Code.const x) :=
  Kc_le_of_mem (by rw [eval_const]; exact Part.mem_some x)

theorem Kc_zero : Kc 0 = 0 := by
  have h : (0 : ℕ) ∈ eval Code.zero 0 := by
    have h0 : (0 : ℕ) ∈ eval (Code.const 0) 0 := by rw [eval_const]; exact Part.mem_some 0
    exact h0
  have h2 : encode Code.zero = 0 := rfl
  have := Kc_le_of_mem h
  omega

theorem Kc_one_pos : 0 < Kc 1 := by
  rcases Nat.eq_zero_or_pos (Kc 1) with h | h
  · exact absurd (Kc_injective (h.trans Kc_zero.symm)) (by decide)
  · exact h

def bitLen (p : ℕ) : ℕ := Nat.log 2 (p + 1)

theorem bitLen_mono : Monotone bitLen := fun _ _ h => Nat.log_mono_right (by omega)

theorem bitLen_le_self (p : ℕ) : bitLen p ≤ p := by
  unfold bitLen
  have : Nat.log 2 (p + 1) < p + 1 := Nat.log_lt_of_lt_pow (by omega) Nat.lt_two_pow_self
  omega

theorem exists_bitLen_Kc_gt (b : ℕ) : ∃ x : ℕ, b < bitLen (Kc x) := by
  obtain ⟨x, hx⟩ := exists_Kc_gt (2 ^ (b + 1))
  refine ⟨x, ?_⟩
  unfold bitLen
  have h1 : 2 ^ (b + 1) ≤ Kc x + 1 := by omega
  have := Nat.log_mono_right (b := 2) h1
  rw [Nat.log_pow (by omega)] at this
  omega

theorem bitLen_Kc_is_min (x : ℕ) :
    (∃ e, x ∈ eval (ofNat Code e) 0 ∧ bitLen e = bitLen (Kc x)) ∧
    ∀ e, x ∈ eval (ofNat Code e) 0 → bitLen (Kc x) ≤ bitLen e :=
  ⟨⟨Kc x, Kc_spec x, rfl⟩, fun _ h => bitLen_mono (Kc_le_of_mem_ofNat h)⟩

theorem primrec_two_pow : Primrec (fun k : ℕ => 2 ^ k) := by
  have hstep : Primrec₂ (fun (_ : ℕ) (ih : ℕ) => 2 * ih) :=
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to₂
  refine (Primrec.nat_rec₁ 1 hstep).of_eq (fun k => ?_)
  induction k with
  | zero => rfl
  | succ k ih => simp only [ih]; rw [pow_succ]; ring

theorem bitLen_computable : Computable bitLen := by
  have hdec : Computable₂ (fun (p : ℕ) (k : ℕ) => decide (p + 1 < 2 ^ (k + 1))) := by
    have h1 : Computable (fun q : ℕ × ℕ => q.1 + 1) := Computable.succ.comp Computable.fst
    have h2 : Computable (fun q : ℕ × ℕ => 2 ^ (q.2 + 1)) :=
      primrec_two_pow.to_comp.comp (Computable.succ.comp Computable.snd)
    obtain ⟨inst, hlt⟩ := Primrec.nat_lt
    exact (hlt.to_comp.comp (h1.pair h2)).of_eq (fun q => by simp)
  refine (Partrec.rfind hdec.partrec₂).of_eq_tot (fun p => ?_)
  rw [Nat.mem_rfind]
  unfold bitLen
  refine ⟨?_, fun {m} hm => ?_⟩
  · simpa using Nat.lt_pow_succ_log_self (by omega : 1 < 2) (p + 1)
  · have : 2 ^ (m + 1) ≤ p + 1 :=
      le_trans (Nat.pow_le_pow_right (by omega) hm) (Nat.pow_log_le_self 2 (by omega))
    simpa using this

theorem no_computable_unbounded_lower_bound (L : ℕ → ℕ) (hL : Computable L)
    (hle : ∀ x, L x ≤ Kc x) (hunb : ∀ b, ∃ x, b < L x) : False := by
  let f : Code → ℕ →. ℕ := fun c _ => Nat.rfind (fun x => Part.some (decide (encode c < L x)))
  have hdec : Computable₂ (fun (a : Code × ℕ) (x : ℕ) => decide (encode a.1 < L x)) := by
    have h1 : Computable (fun p : (Code × ℕ) × ℕ => encode p.1.1) :=
      Computable.encode.comp (Computable.fst.comp Computable.fst)
    have h2 : Computable (fun p : (Code × ℕ) × ℕ => L p.2) := hL.comp Computable.snd
    obtain ⟨inst, hlt⟩ := Primrec.nat_lt
    exact (hlt.to_comp.comp (h1.pair h2)).of_eq (fun p => by simp)
  have hf : Partrec₂ f :=
    Partrec.rfind (p := fun (a : Code × ℕ) (x : ℕ) =>
      (Part.some (decide (encode a.1 < L x)) : Part Bool)) hdec.partrec₂
  obtain ⟨c, hc⟩ := fixed_point₂ hf
  obtain ⟨x₀, hx₀⟩ := hunb (encode c)
  have hdom : (f c 0).Dom := by
    change (Nat.rfind _).Dom
    apply Nat.rfind_dom.mpr
    exact ⟨x₀, by simpa using hx₀, fun _ => trivial⟩
  have hymem : (f c 0).get hdom ∈ f c 0 := Part.get_mem hdom
  have hspec : encode c < L ((f c 0).get hdom) := by
    have := Nat.rfind_spec hymem
    simpa using this
  have h1 : Kc ((f c 0).get hdom) ≤ encode c := Kc_le_of_mem (by rw [hc]; exact hymem)
  have h2 := hle ((f c 0).get hdom)
  omega

theorem Kc_not_computable : ¬ Computable Kc := fun hK =>
  no_computable_unbounded_lower_bound Kc hK (fun _ => le_rfl) exists_Kc_gt

theorem bitLen_Kc_not_computable : ¬ Computable (fun x => bitLen (Kc x)) := fun hK =>
  no_computable_unbounded_lower_bound _ hK (fun x => bitLen_le_self (Kc x)) exists_bitLen_Kc_gt

def runMax (t : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (t 0) (fun y IH => max IH (t (y + 1))) n

theorem runMax_ge (t : ℕ → ℕ) : ∀ b n, n ≤ b → t n ≤ runMax t b := by
  intro b
  induction b with
  | zero =>
    intro n hn
    have h0 : n = 0 := by omega
    subst h0
    exact le_rfl
  | succ b ih =>
    intro n hn
    change t n ≤ max (runMax t b) (t (b + 1))
    rcases Nat.lt_or_ge n (b + 1) with h | h
    · exact le_trans (ih n (by omega)) (le_max_left _ _)
    · have h1 : n = b + 1 := by omega
      subst h1
      exact le_max_right _ _

theorem runMax_mono (t : ℕ → ℕ) : Monotone (runMax t) :=
  monotone_nat_of_le_succ (fun n => by
    change runMax t n ≤ max (runMax t n) (t (n + 1))
    exact le_max_left _ _)

theorem runMax_computable {t : ℕ → ℕ} (ht : Computable t) : Computable (runMax t) := by
  have hh : Computable₂ (fun (_ : ℕ) (p : ℕ × ℕ) => max p.2 (t (p.1 + 1))) := by
    have h1 : Computable (fun q : ℕ × (ℕ × ℕ) => q.2.2) := Computable.snd.comp Computable.snd
    have h2 : Computable (fun q : ℕ × (ℕ × ℕ) => t (q.2.1 + 1)) :=
      ht.comp (Computable.succ.comp (Computable.fst.comp Computable.snd))
    exact Primrec.nat_max.to_comp.comp h1 h2
  exact (Computable.nat_rec Computable.id (Computable.const (t 0)) hh).of_eq (fun n => rfl)

theorem no_computable_injection_below_slack (t g : ℕ → ℕ) (ht : Computable t)
    (hg : Computable g) (hinj : Function.Injective g) (hle : ∀ x, g x ≤ t (Kc x)) : False := by
  have hex : ∀ x, ∃ n, g x ≤ runMax t n :=
    fun x => ⟨Kc x, (hle x).trans (runMax_ge t _ _ le_rfl)⟩
  have hdec : Computable₂ (fun (x : ℕ) (n : ℕ) => decide (g x ≤ runMax t n)) := by
    have h1 : Computable (fun p : ℕ × ℕ => g p.1) := hg.comp Computable.fst
    have h2 : Computable (fun p : ℕ × ℕ => runMax t p.2) :=
      (runMax_computable ht).comp Computable.snd
    obtain ⟨inst, hlt⟩ := Primrec.nat_le
    exact (hlt.to_comp.comp (h1.pair h2)).of_eq (fun p => by simp)
  have hLc : Computable (fun x => Nat.find (hex x)) := by
    refine (Partrec.rfind hdec.partrec₂).of_eq_tot (fun x => ?_)
    rw [Nat.mem_rfind]
    refine ⟨by simpa using Nat.find_spec (hex x), fun {m} hm => ?_⟩
    have := Nat.find_min (hex x) hm
    simpa using this
  refine no_computable_unbounded_lower_bound _ hLc
    (fun x => Nat.find_min' (hex x) ((hle x).trans (runMax_ge t _ _ le_rfl))) (fun b => ?_)
  obtain ⟨x, hx⟩ := unbounded_of_injective hinj (runMax t b)
  refine ⟨x, ?_⟩
  by_contra hcon
  have h1 : g x ≤ runMax t (Nat.find (hex x)) := Nat.find_spec (hex x)
  have h2 := runMax_mono t (not_lt.mp hcon)
  omega

theorem no_computable_finder_up_to_computable_slack (t : ℕ → ℕ) (ht : Computable t) :
    ¬ ∃ g : ℕ → ℕ, Computable g ∧
      ∀ x, x ∈ eval (ofNat Code (g x)) 0 ∧ g x ≤ t (Kc x) := by
  rintro ⟨g, hg, hspec⟩
  refine no_computable_injection_below_slack t g ht hg (fun x y hxy => ?_) (fun x => (hspec x).2)
  have hx := (hspec x).1
  rw [hxy] at hx
  exact Part.mem_unique hx (hspec y).1

theorem no_computable_finder_up_to_additive_bits (k : ℕ) :
    ¬ ∃ g : ℕ → ℕ, Computable g ∧
      ∀ x, x ∈ eval (ofNat Code (g x)) 0 ∧ bitLen (g x) ≤ bitLen (Kc x) + k := by
  rintro ⟨g, hg, hspec⟩
  refine no_computable_finder_up_to_computable_slack (fun n => 2 ^ (k + 1) * (n + 1))
    ((Primrec.nat_mul.comp (Primrec.const (2 ^ (k + 1))) Primrec.succ).to_comp.of_eq
      (fun _ => rfl)) ⟨g, hg, fun x => ⟨(hspec x).1, ?_⟩⟩
  have h := (hspec x).2
  unfold bitLen at h
  have h1 : g x + 1 < 2 ^ (Nat.log 2 (g x + 1) + 1) :=
    Nat.lt_pow_succ_log_self (by omega) _
  have h2 : 2 ^ (Nat.log 2 (g x + 1) + 1) ≤ 2 ^ (Nat.log 2 (Kc x + 1) + k + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 2 ^ Nat.log 2 (Kc x + 1) ≤ Kc x + 1 := Nat.pow_log_le_self 2 (by omega)
  have h4 : 2 ^ (Nat.log 2 (Kc x + 1) + k + 1) = 2 ^ (k + 1) * 2 ^ Nat.log 2 (Kc x + 1) := by
    rw [add_assoc, pow_add, mul_comm]
  have h5 : 2 ^ (k + 1) * 2 ^ Nat.log 2 (Kc x + 1) ≤ 2 ^ (k + 1) * (Kc x + 1) :=
    Nat.mul_le_mul_left _ h3
  change g x ≤ 2 ^ (k + 1) * (Kc x + 1)
  omega

theorem computable_finder_exists :
    ∃ g : ℕ → ℕ, Computable g ∧ ∀ x, x ∈ eval (ofNat Code (g x)) 0 :=
  ⟨fun x => encode (Code.const x), Computable.encode.comp primrec_const.to_comp,
    fun x => by rw [ofNat_encode, eval_const]; exact Part.mem_some x⟩

example : ∃ L : ℕ → ℕ, Computable L ∧ ∀ x, L x ≤ Kc x :=
  ⟨fun _ => 0, Computable.const 0, fun _ => Nat.zero_le _⟩

example : ∃ L : ℕ → ℕ, (∀ x, L x ≤ Kc x) ∧ ∀ b, ∃ x, b < L x :=
  ⟨Kc, fun _ => le_rfl, exists_Kc_gt⟩

example : ∃ L : ℕ → ℕ, Computable L ∧ ∀ b, ∃ x, b < L x :=
  ⟨id, Computable.id, fun b => ⟨b + 1, Nat.lt_succ_self b⟩⟩

example : ∃ g : ℕ → ℕ, ∀ x, x ∈ eval (ofNat Code (g x)) 0 ∧ bitLen (g x) ≤ bitLen (Kc x) :=
  ⟨Kc, fun x => ⟨Kc_spec x, le_rfl⟩⟩

def printsWithinFuel (t e x : ℕ) : Bool :=
  decide (evaln t (ofNat Code e) 0 = some x) || decide (e = encode (Code.const x))

theorem exists_printsWithinFuel (t x : ℕ) : ∃ e : ℕ, printsWithinFuel t e x = true :=
  ⟨encode (Code.const x), by simp [printsWithinFuel]⟩

def KcFuel (t x : ℕ) : ℕ := Nat.find (exists_printsWithinFuel t x)

theorem KcFuel_spec (t x : ℕ) :
    evaln t (ofNat Code (KcFuel t x)) 0 = some x ∨ KcFuel t x = encode (Code.const x) := by
  have hs : printsWithinFuel t (KcFuel t x) x = true := Nat.find_spec (exists_printsWithinFuel t x)
  simpa [printsWithinFuel] using hs

theorem KcFuel_le_of (t x e : ℕ)
    (h : evaln t (ofNat Code e) 0 = some x ∨ e = encode (Code.const x)) : KcFuel t x ≤ e :=
  Nat.find_min' (exists_printsWithinFuel t x) (by simpa [printsWithinFuel] using h)

theorem printsWithinFuel_primrec :
    Primrec (fun p : (ℕ × ℕ) × ℕ => printsWithinFuel p.1.1 p.2 p.1.2) := by
  have ht : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
  have hx : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
  have he : Primrec (fun p : (ℕ × ℕ) × ℕ => p.2) := Primrec.snd
  have hcode : Primrec (fun p : (ℕ × ℕ) × ℕ => ofNat Code p.2) := (Primrec.ofNat Code).comp he
  have hev : Primrec (fun p : (ℕ × ℕ) × ℕ => evaln p.1.1 (ofNat Code p.2) 0) :=
    primrec_evaln.comp ((ht.pair hcode).pair (Primrec.const 0))
  have hsome : Primrec (fun p : (ℕ × ℕ) × ℕ => some p.1.2) := Primrec.option_some.comp hx
  have h1 : Primrec (fun p : (ℕ × ℕ) × ℕ =>
      decide (evaln p.1.1 (ofNat Code p.2) 0 = some p.1.2)) := Primrec.eq.decide.comp hev hsome
  have hconst : Primrec (fun p : (ℕ × ℕ) × ℕ => encode (Code.const p.1.2)) :=
    Primrec.encode.comp (primrec_const.comp hx)
  have h2 : Primrec (fun p : (ℕ × ℕ) × ℕ => decide (p.2 = encode (Code.const p.1.2))) :=
    Primrec.eq.decide.comp he hconst
  exact (Primrec.or.comp h1 h2).of_eq (fun p => by simp [printsWithinFuel])

theorem KcFuel_eq_findIdx (t x : ℕ) :
    KcFuel t x =
      (List.range (encode (Code.const x) + 1)).findIdx (fun e => printsWithinFuel t e x) := by
  have hex : ∃ e ∈ List.range (encode (Code.const x) + 1), printsWithinFuel t e x = true :=
    ⟨encode (Code.const x), by simp, by simp [printsWithinFuel]⟩
  have hlt := List.findIdx_lt_length_of_exists hex
  unfold KcFuel
  rw [Nat.find_eq_iff]
  constructor
  · have := List.findIdx_getElem (w := hlt)
    simpa using this
  · intro n hn
    have := List.not_of_lt_findIdx hn
    simpa using this

theorem KcFuel_primrec : Primrec₂ KcFuel := by
  have hrange : Primrec (fun p : ℕ × ℕ => List.range (encode (Code.const p.2) + 1)) :=
    Primrec.list_range.comp
      (Primrec.succ.comp (Primrec.encode.comp (primrec_const.comp Primrec.snd)))
  have hp : Primrec₂ (fun (p : ℕ × ℕ) (e : ℕ) => printsWithinFuel p.1 e p.2) :=
    printsWithinFuel_primrec
  exact (Primrec.list_findIdx hrange hp).of_eq (fun p => (KcFuel_eq_findIdx p.1 p.2).symm)

theorem KcFuel_computable : Computable₂ KcFuel := KcFuel_primrec.to_comp

theorem KcFuel_antitone (x : ℕ) : Antitone (fun t => KcFuel t x) := by
  intro s t hst
  apply KcFuel_le_of
  rcases KcFuel_spec s x with h | h
  · exact Or.inl (evaln_mono hst h)
  · exact Or.inr h

theorem Kc_le_KcFuel (t x : ℕ) : Kc x ≤ KcFuel t x := by
  rcases KcFuel_spec t x with h | h
  · exact Kc_le_of_mem_ofNat (evaln_sound h)
  · exact (Kc_le_const x).trans (le_of_eq h.symm)

theorem KcFuel_eventually_eq (x : ℕ) : ∃ T, ∀ t, T ≤ t → KcFuel t x = Kc x := by
  obtain ⟨k, hk⟩ := evaln_complete.mp (Kc_spec x)
  refine ⟨k, fun t ht => le_antisymm ?_ (Kc_le_KcFuel t x)⟩
  exact KcFuel_le_of t x _ (Or.inl (evaln_mono ht hk))

theorem KcFuel_zero (x : ℕ) : KcFuel 0 x = encode (Code.const x) := by
  rcases KcFuel_spec 0 x with h | h
  · simp [evaln] at h
  · exact h

theorem unpair_right_lt {n : ℕ} (hn : 2 ≤ n) : (Nat.unpair n).2 < n := by
  refine lt_of_le_of_ne (Nat.unpair_right_le n) (fun h => ?_)
  have hp : Nat.pair (Nat.unpair n).1 (Nat.unpair n).2 = n := Nat.pair_unpair n
  rw [h] at hp
  unfold Nat.pair at hp
  split_ifs at hp with hlt
  · have h2 : 2 * n ≤ n * n := Nat.mul_le_mul_right n hn
    omega
  · have h0 : (Nat.unpair n).1 = 0 := by
      have : (Nat.unpair n).1 * (Nat.unpair n).1 + (Nat.unpair n).1 = 0 := by omega
      omega
    omega

theorem fuel_one_prints_everything (x : ℕ) : ∃ c : Code, evaln 1 c 0 = some x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rcases Nat.lt_or_ge x 2 with hx | hx
    · interval_cases x
      · exact ⟨Code.zero, by simp [evaln]⟩
      · exact ⟨Code.succ, by simp [evaln]⟩
    · obtain ⟨ca, ha⟩ := ih (Nat.unpair x).1 (Nat.unpair_lt (by omega))
      obtain ⟨cb, hb⟩ := ih (Nat.unpair x).2 (unpair_right_lt hx)
      exact ⟨Code.pair ca cb, by simp [evaln, ha, hb, Nat.pair_unpair]⟩

def UpperSemicomputable {α : Type} [Primcodable α] (f : α → ℕ) : Prop :=
  ∃ g : α → ℕ → ℕ, Computable₂ g ∧ (∀ a, Antitone (g a)) ∧
    ∀ a, ∃ T, ∀ t, T ≤ t → g a t = f a

theorem upperSemicomputable_of_computable (f : ℕ → ℕ) (hf : Computable f) :
    UpperSemicomputable f :=
  ⟨fun a _ => f a, hf.comp Computable.fst, fun _ _ _ _ => le_rfl, fun _ => ⟨0, fun _ _ => rfl⟩⟩

open Classical in
theorem halting_indicator_not_upperSemicomputable :
    ¬ UpperSemicomputable (fun c : Code => if (eval c 0).Dom then 1 else 0) := by
  rintro ⟨g, hg, hanti, hlim⟩
  apply ComputablePred.halting_problem_not_re 0
  have hiff : ∀ c : Code, (∃ t, g c t = 0) ↔ ¬ (eval c 0).Dom := by
    intro c
    obtain ⟨T, hT⟩ := hlim c
    constructor
    · rintro ⟨t, ht⟩ hdom
      have h1 := hT (max t T) (le_max_right _ _)
      have h2 : g c (max t T) ≤ g c t := hanti c (le_max_left _ _)
      simp only [hdom, if_true] at h1
      omega
    · intro hnd
      refine ⟨T, ?_⟩
      have := hT T le_rfl
      simpa [hnd] using this
  have hdec : Computable₂ (fun (c : Code) (t : ℕ) => decide (g c t = 0)) := by
    have h1 : Computable (fun p : Code × ℕ => g p.1 p.2) := hg
    exact Primrec.eq.decide.to_comp.comp h1 (Computable.const 0)
  have hp : Partrec (fun c : Code =>
      Nat.rfind (fun t => (Part.some (decide (g c t = 0)) : Part Bool))) :=
    Partrec.rfind hdec.partrec₂
  refine hp.dom_re.of_eq (fun c => ?_)
  refine Nat.rfind_dom.trans ?_
  rw [← hiff]
  constructor
  · rintro ⟨t, ht, _⟩
    exact ⟨t, by simpa using ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, by simpa using ht, fun _ => trivial⟩

theorem Kc_upperSemicomputable : UpperSemicomputable Kc :=
  ⟨fun x t => KcFuel t x,
   KcFuel_computable.comp₂ Computable.snd.to₂ Computable.fst.to₂,
   KcFuel_antitone, KcFuel_eventually_eq⟩

theorem generic_no_computable_modulus {f : ℕ → ℕ} (hf : ¬ Computable f)
    (g : ℕ → ℕ → ℕ) (hg : Computable₂ g)
    (hlim : ∀ x, ∃ T, ∀ t, T ≤ t → g t x = f x) :
    ¬ ∃ B : ℕ → ℕ, Computable B ∧ ∀ x t, B x ≤ t → g t x = g (B x) x := by
  rintro ⟨B, hB, hstab⟩
  apply hf
  have hcomp : Computable (fun x => g (B x) x) := hg.comp hB Computable.id
  refine hcomp.of_eq (fun x => ?_)
  obtain ⟨T, hT⟩ := hlim x
  have h1 := hstab x (max T (B x)) (le_max_right _ _)
  have h2 := hT (max T (B x)) (le_max_left _ _)
  rw [← h1, h2]

theorem generic_modulus_of_decidable (g : ℕ → ℕ → ℕ)
    (hstab : ∀ x, ∃ s, ∀ t, s ≤ t → g t x = g s x)
    (hdecP : ComputablePred (fun p : ℕ × ℕ => ∀ t, p.1 ≤ t → g t p.2 = g p.1 p.2)) :
    ∃ B : ℕ → ℕ, Computable B ∧ ∀ x t, B x ≤ t → g t x = g (B x) x := by
  obtain ⟨inst, hdec⟩ := hdecP
  have hp : Partrec₂ (fun (x : ℕ) (s : ℕ) =>
      (Part.some (@decide _ (inst (s, x))) : Part Bool)) :=
    (hdec.comp (Computable.snd.pair Computable.fst)).partrec
  have hdomx : ∀ x,
      (Nat.rfind (fun s => (Part.some (@decide _ (inst (s, x))) : Part Bool))).Dom := by
    intro x
    apply Nat.rfind_dom.mpr
    obtain ⟨s, hs⟩ := hstab x
    exact ⟨s, by simpa using hs, fun _ => Part.some_dom _⟩
  refine ⟨fun x =>
      (Nat.rfind (fun s => (Part.some (@decide _ (inst (s, x))) : Part Bool))).get (hdomx x),
    (Partrec.rfind hp).of_eq_tot (fun x => Part.get_mem (hdomx x)), fun x t ht => ?_⟩
  have hspec := Nat.rfind_spec (Part.get_mem (hdomx x))
  have hperm : ∀ t,
      (Nat.rfind (fun s => (Part.some (@decide _ (inst (s, x))) : Part Bool))).get (hdomx x) ≤ t →
      g t x = g ((Nat.rfind (fun s =>
        (Part.some (@decide _ (inst (s, x))) : Part Bool))).get (hdomx x)) x := by
    simpa using hspec
  exact hperm t ht

theorem generic_decidable_of_limit_computable (f : ℕ → ℕ) (g : ℕ → ℕ → ℕ) (hg : Computable₂ g)
    (hanti : ∀ x, Antitone (fun t => g t x))
    (hlim : ∀ x, ∃ T, ∀ t, T ≤ t → g t x = f x) (hf : Computable f) :
    ComputablePred (fun p : ℕ × ℕ => ∀ t, p.1 ≤ t → g t p.2 = g p.1 p.2) := by
  have hiff : ∀ p : ℕ × ℕ, (g p.1 p.2 = f p.2) ↔ (∀ t, p.1 ≤ t → g t p.2 = g p.1 p.2) := by
    rintro ⟨s, x⟩
    obtain ⟨T, hT⟩ := hlim x
    have hge : ∀ t, f x ≤ g t x := fun t => by
      rw [← hT (max t T) (le_max_right _ _)]; exact hanti x (le_max_left _ _)
    constructor
    · intro h t ht
      exact le_antisymm (hanti x ht) (by rw [h]; exact hge t)
    · intro h
      change g s x = f x
      rw [← h (max s T) (le_max_left _ _), hT _ (le_max_right _ _)]
  have h0 : ComputablePred (fun p : ℕ × ℕ => g p.1 p.2 = f p.2) := by
    refine ComputablePred.computable_iff.mpr ⟨fun p => decide (g p.1 p.2 = f p.2), ?_, ?_⟩
    · have h1 : Computable (fun p : ℕ × ℕ => g p.1 p.2) := hg
      have h2 : Computable (fun p : ℕ × ℕ => f p.2) := hf.comp Computable.snd
      exact Primrec.eq.decide.to_comp.comp h1 h2
    · funext p; simp
  exact h0.of_eq hiff

theorem generic_modulus_iff_computable (f : ℕ → ℕ) (g : ℕ → ℕ → ℕ) (hg : Computable₂ g)
    (hanti : ∀ x, Antitone (fun t => g t x))
    (hlim : ∀ x, ∃ T, ∀ t, T ≤ t → g t x = f x) :
    ((∃ B : ℕ → ℕ, Computable B ∧ ∀ x t, B x ≤ t → g t x = g (B x) x) ↔ Computable f) ∧
    (ComputablePred (fun p : ℕ × ℕ => ∀ t, p.1 ≤ t → g t p.2 = g p.1 p.2) ↔ Computable f) := by
  have hstab : ∀ x, ∃ s, ∀ t, s ≤ t → g t x = g s x := fun x => by
    obtain ⟨T, hT⟩ := hlim x
    exact ⟨T, fun t ht => by rw [hT t ht, hT T le_rfl]⟩
  have h21 : (∃ B : ℕ → ℕ, Computable B ∧ ∀ x t, B x ≤ t → g t x = g (B x) x) →
      Computable f := by
    intro hB
    by_contra hf
    exact generic_no_computable_modulus hf g hg hlim hB
  have h13 := generic_decidable_of_limit_computable f g hg hanti hlim
  have h32 := generic_modulus_of_decidable g hstab
  exact ⟨⟨h21, fun hf => h32 (h13 hf)⟩, ⟨fun h => h21 (h32 h), h13⟩⟩

theorem no_computable_boredom_time_any_observer
    (g : ℕ → ℕ → ℕ) (hg : Computable₂ g)
    (hlim : ∀ x, ∃ T, ∀ t, T ≤ t → g t x = Kc x) :
    ¬ ∃ B : ℕ → ℕ, Computable B ∧ ∀ x t, B x ≤ t → g t x = g (B x) x :=
  generic_no_computable_modulus Kc_not_computable g hg hlim

theorem no_computable_boredom_time :
    ¬ ∃ B : ℕ → ℕ, Computable B ∧ ∀ x t, B x ≤ t → KcFuel t x = KcFuel (B x) x :=
  no_computable_boredom_time_any_observer KcFuel KcFuel_computable KcFuel_eventually_eq

theorem boredom_time_exists_noncomputably :
    ∃ B : ℕ → ℕ, ∀ x t, B x ≤ t → KcFuel t x = KcFuel (B x) x := by
  choose T hT using KcFuel_eventually_eq
  exact ⟨T, fun x t ht => by rw [hT x t ht, hT x (T x) le_rfl]⟩

theorem permanent_boredom_undecidable :
    ¬ ComputablePred (fun p : ℕ × ℕ => ∀ t, p.1 ≤ t → KcFuel t p.2 = KcFuel p.1 p.2) :=
  fun h => Kc_not_computable
    ((generic_modulus_iff_computable Kc KcFuel KcFuel_computable KcFuel_antitone
      KcFuel_eventually_eq).2.mp h)

theorem not_permanent_iff_witness (s x : ℕ) :
    (¬ ∀ t, s ≤ t → KcFuel t x = KcFuel s x) ↔ ∃ t, s ≤ t ∧ KcFuel t x < KcFuel s x := by
  constructor
  · intro h
    push Not at h
    obtain ⟨t, ht, hne⟩ := h
    exact ⟨t, ht, lt_of_le_of_ne (KcFuel_antitone x ht) hne⟩
  · rintro ⟨t, ht, hlt⟩ h
    exact absurd (h t ht) (Nat.ne_of_lt hlt)

theorem permanent_iff_eq_Kc (s x : ℕ) :
    (∀ t, s ≤ t → KcFuel t x = KcFuel s x) ↔ KcFuel s x = Kc x := by
  obtain ⟨T, hT⟩ := KcFuel_eventually_eq x
  constructor
  · intro h
    rw [← h (max s T) (le_max_left _ _), hT _ (le_max_right _ _)]
  · intro h t ht
    exact le_antisymm (KcFuel_antitone x ht) (by rw [h]; exact Kc_le_KcFuel t x)

theorem not_permanent_re :
    REPred (fun p : ℕ × ℕ => ¬ ∀ t, p.1 ≤ t → KcFuel t p.2 = KcFuel p.1 p.2) := by
  have hdec : Computable₂ (fun (p : ℕ × ℕ) (k : ℕ) =>
      decide (KcFuel (p.1 + k) p.2 < KcFuel p.1 p.2)) := by
    have h1 : Computable (fun q : (ℕ × ℕ) × ℕ => KcFuel (q.1.1 + q.2) q.1.2) :=
      KcFuel_computable.comp
        (Primrec.nat_add.to_comp.comp (Computable.fst.comp Computable.fst) Computable.snd)
        (Computable.snd.comp Computable.fst)
    have h2 : Computable (fun q : (ℕ × ℕ) × ℕ => KcFuel q.1.1 q.1.2) :=
      KcFuel_computable.comp (Computable.fst.comp Computable.fst)
        (Computable.snd.comp Computable.fst)
    obtain ⟨inst, hlt⟩ := Primrec.nat_lt
    exact (hlt.to_comp.comp (h1.pair h2)).of_eq (fun q => by simp)
  have hp : Partrec (fun p : ℕ × ℕ =>
      Nat.rfind (fun k => (Part.some (decide (KcFuel (p.1 + k) p.2 < KcFuel p.1 p.2)) : Part Bool))) :=
    Partrec.rfind hdec.partrec₂
  refine hp.dom_re.of_eq (fun p => ?_)
  refine Nat.rfind_dom.trans ?_
  rw [not_permanent_iff_witness]
  constructor
  · rintro ⟨k, hk, _⟩
    exact ⟨p.1 + k, Nat.le_add_right _ _, by simpa using hk⟩
  · rintro ⟨t, ht, hlt⟩
    refine ⟨t - p.1, ?_, fun _ => trivial⟩
    have : p.1 + (t - p.1) = t := by omega
    simpa [this] using hlt

theorem permanent_not_re :
    ¬ REPred (fun p : ℕ × ℕ => ∀ t, p.1 ≤ t → KcFuel t p.2 = KcFuel p.1 p.2) :=
  fun h => permanent_boredom_undecidable
    (ComputablePred.computable_iff_re_compl_re'.2 ⟨h, not_permanent_re⟩)

theorem permanent_decidable_per_datum (x : ℕ) :
    ComputablePred (fun s : ℕ => ∀ t, s ≤ t → KcFuel t x = KcFuel s x) := by
  have h0 : ComputablePred (fun s : ℕ => KcFuel s x = Kc x) := by
    refine ComputablePred.computable_iff.mpr ⟨fun s => decide (KcFuel s x = Kc x), ?_, ?_⟩
    · have h1 : Computable (fun s : ℕ => KcFuel s x) :=
        KcFuel_computable.comp Computable.id (Computable.const x)
      exact Primrec.eq.decide.to_comp.comp h1 (Computable.const (Kc x))
    · funext s; simp
  exact h0.of_eq (fun s => (permanent_iff_eq_Kc s x).symm)

example :
    (∃ B : ℕ → ℕ, Computable B ∧
      ∀ x t, B x ≤ t → (fun _ _ : ℕ => 0) t x = (fun _ _ : ℕ => 0) (B x) x) ∧
    ComputablePred (fun p : ℕ × ℕ =>
      ∀ t, p.1 ≤ t → (fun _ _ : ℕ => 0) t p.2 = (fun _ _ : ℕ => 0) p.1 p.2) := by
  have hg : Computable₂ (fun _ _ : ℕ => 0) := Computable.const 0
  have h := generic_modulus_iff_computable (fun _ => 0) (fun _ _ => 0) hg
    (fun _ _ _ _ => le_rfl) (fun _ => ⟨0, fun _ _ => rfl⟩)
  exact ⟨h.1.mpr (Computable.const 0), h.2.mpr (Computable.const 0)⟩

theorem permanent_boredom_undecidable_bits :
    ¬ ComputablePred (fun p : ℕ × ℕ =>
      ∀ t, p.1 ≤ t → bitLen (KcFuel t p.2) = bitLen (KcFuel p.1 p.2)) := by
  intro h
  have hg : Computable₂ (fun t x => bitLen (KcFuel t x)) :=
    bitLen_computable.comp KcFuel_computable
  refine bitLen_Kc_not_computable
    ((generic_modulus_iff_computable (fun x => bitLen (Kc x)) (fun t x => bitLen (KcFuel t x)) hg
      (fun x _ _ hst => bitLen_mono (KcFuel_antitone x hst)) (fun x => ?_)).2.mp h)
  obtain ⟨T, hT⟩ := KcFuel_eventually_eq x
  exact ⟨T, fun t ht => by change bitLen (KcFuel t x) = bitLen (Kc x); rw [hT t ht]⟩

theorem Kc_comp_not_computable (f : ℕ → ℕ) (hf : Computable f) (hinj : Function.Injective f) :
    ¬ Computable (fun n => Kc (f n)) := by
  intro hK
  obtain ⟨cf, hcf⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hf)
  refine no_computable_injection_below_slack
    (fun k => encode (Code.comp cf (ofNat Code k))) _ ?_ hK
    (fun a b hab => hinj (Kc_injective hab)) (fun n => Kc_le_of_mem ?_)
  · exact Computable.encode.comp
      (primrec₂_comp.to_comp.comp (Computable.const cf) (Computable.ofNat Code))
  · have h := Part.eq_some_iff.mpr (Kc_spec n)
    simp only [eval, h, hcf]
    change f n ∈ (Part.some n).bind (fun x => Part.some (f x))
    exact Part.mem_bind (Part.mem_some n) (Part.mem_some (f n))

theorem no_computable_boredom_time_on_any_family (f : ℕ → ℕ) (hf : Computable f)
    (hinj : Function.Injective f) :
    ¬ ∃ B : ℕ → ℕ, Computable B ∧ ∀ n t, B n ≤ t → KcFuel t (f n) = KcFuel (B n) (f n) := by
  rintro ⟨B, hB, hstab⟩
  apply Kc_comp_not_computable f hf hinj
  refine (KcFuel_computable.comp hB hf).of_eq (fun n => ?_)
  obtain ⟨T, hT⟩ := KcFuel_eventually_eq (f n)
  have h1 := hstab n (max T (B n)) (le_max_right _ _)
  have h2 := hT (max T (B n)) (le_max_left _ _)
  rw [← h1, h2]

def interest (t x : ℕ) : ℕ := KcFuel t x - KcFuel (t + 1) x

theorem no_computable_patience (w : ℕ → ℕ → ℕ) (hw : Computable₂ w) :
    ∃ s x, KcFuel (s + w s x) x = KcFuel s x ∧ ∃ t, s ≤ t ∧ KcFuel t x < KcFuel s x := by
  by_contra hcon
  push Not at hcon
  apply permanent_boredom_undecidable
  have h0 : ComputablePred (fun p : ℕ × ℕ => KcFuel (p.1 + w p.1 p.2) p.2 = KcFuel p.1 p.2) := by
    refine ComputablePred.computable_iff.mpr
      ⟨fun p => decide (KcFuel (p.1 + w p.1 p.2) p.2 = KcFuel p.1 p.2), ?_, ?_⟩
    · have h1 : Computable (fun p : ℕ × ℕ => KcFuel (p.1 + w p.1 p.2) p.2) :=
        KcFuel_computable.comp (Primrec.nat_add.to_comp.comp Computable.fst hw) Computable.snd
      have h2 : Computable (fun p : ℕ × ℕ => KcFuel p.1 p.2) := KcFuel_computable
      exact Primrec.eq.decide.to_comp.comp h1 h2
    · funext p; simp
  refine h0.of_eq (fun p => ?_)
  constructor
  · intro hi t ht
    exact le_antisymm (KcFuel_antitone p.2 ht) (hcon p.1 p.2 hi t ht)
  · intro hperm
    exact hperm _ (Nat.le_add_right _ _)

theorem plateau_of_endpoints (s k x : ℕ) (h : KcFuel (s + k) x = KcFuel s x) :
    ∀ t, s ≤ t → t ≤ s + k → KcFuel t x = KcFuel s x := by
  intro t h1 h2
  have a := KcFuel_antitone x h1
  have b := KcFuel_antitone x h2
  simp only at a b
  omega

theorem plateau_before_progress :
    ∃ s x, interest s x = 0 ∧ ∃ t, s ≤ t ∧ KcFuel t x < KcFuel s x := by
  obtain ⟨s, x, h, ht⟩ := no_computable_patience (fun _ _ => 1) (Computable.const 1)
  exact ⟨s, x, by simp [interest, h], ht⟩

theorem frozen_of_no_interest (c x : ℕ) (h : ∀ t, c ≤ t → interest t x = 0) :
    ∀ t, c ≤ t → KcFuel t x = KcFuel c x := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    have h0 := h t ht
    have h1 : KcFuel (t + 1) x ≤ KcFuel t x := KcFuel_antitone x (Nat.le_succ t)
    simp only [interest] at h0
    omega

theorem late_interest (c : ℕ) : ∃ x t, c ≤ t ∧ 0 < interest t x := by
  by_contra hcon
  push Not at hcon
  apply no_computable_boredom_time
  refine ⟨fun _ => c, Computable.const c, fun x t ht => ?_⟩
  exact frozen_of_no_interest c x (fun t ht => Nat.le_zero.mp (hcon x t ht)) t ht

def fuelCost (t x : ℕ) : ℕ := bitLen (KcFuel t x) + bitLen t

def fuelCostMin (n x : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (fuelCost 0 x) (fun y ih => min ih (fuelCost (y + 1) x)) n

def KT (x : ℕ) : ℕ := fuelCostMin (2 ^ (fuelCost 0 x + 1)) x

theorem fuelCostMin_le (n x t : ℕ) (ht : t ≤ n) : fuelCostMin n x ≤ fuelCost t x := by
  induction n with
  | zero =>
    have : t = 0 := by omega
    subst this
    exact le_rfl
  | succ n ih =>
    change min (fuelCostMin n x) (fuelCost (n + 1) x) ≤ fuelCost t x
    rcases Nat.lt_or_ge t (n + 1) with h | h
    · exact le_trans (min_le_left _ _) (ih (by omega))
    · have : t = n + 1 := by omega
      subst this
      exact min_le_right _ _

theorem fuelCostMin_attained (n x : ℕ) : ∃ t, t ≤ n ∧ fuelCostMin n x = fuelCost t x := by
  induction n with
  | zero => exact ⟨0, le_refl 0, rfl⟩
  | succ n ih =>
    obtain ⟨t, ht, he⟩ := ih
    change ∃ t, t ≤ n + 1 ∧ min (fuelCostMin n x) (fuelCost (n + 1) x) = fuelCost t x
    rcases le_total (fuelCostMin n x) (fuelCost (n + 1) x) with h | h
    · exact ⟨t, by omega, by rw [min_eq_left h, he]⟩
    · exact ⟨n + 1, le_refl _, by rw [min_eq_right h]⟩

theorem bitLen_gt_of_horizon_lt (B t : ℕ) (h : 2 ^ (B + 1) < t) : B < bitLen t := by
  unfold bitLen
  have h1 : 2 ^ (B + 1) ≤ t + 1 := by omega
  have h2 : B + 1 ≤ Nat.log 2 (t + 1) := Nat.le_log_of_pow_le (by omega) h1
  omega

theorem KT_le (x t : ℕ) : KT x ≤ fuelCost t x := by
  unfold KT
  rcases Nat.lt_or_ge (2 ^ (fuelCost 0 x + 1)) t with h | h
  · have h0 : fuelCostMin (2 ^ (fuelCost 0 x + 1)) x ≤ fuelCost 0 x :=
      fuelCostMin_le _ x 0 (Nat.zero_le _)
    have h1 : fuelCost 0 x < bitLen t := bitLen_gt_of_horizon_lt _ t h
    have h2 : bitLen t ≤ fuelCost t x := by unfold fuelCost; omega
    omega
  · exact fuelCostMin_le _ x t h

theorem KT_attained (x : ℕ) : ∃ t, KT x = fuelCost t x := by
  obtain ⟨t, -, he⟩ := fuelCostMin_attained (2 ^ (fuelCost 0 x + 1)) x
  exact ⟨t, he⟩

theorem KT_isLeast (x : ℕ) : IsLeast (Set.range (fun t => fuelCost t x)) (KT x) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨t, ht⟩ := KT_attained x
    exact ⟨t, ht.symm⟩
  · rintro _ ⟨t, rfl⟩
    exact KT_le x t

theorem KT_le_pair (x e t : ℕ) (h : evaln t (ofNat Code e) 0 = some x) :
    KT x ≤ bitLen e + bitLen t := by
  have h1 : KcFuel t x ≤ e := KcFuel_le_of t x e (Or.inl h)
  have h2 : bitLen (KcFuel t x) ≤ bitLen e := bitLen_mono h1
  have h3 := KT_le x t
  unfold fuelCost at h3
  omega

theorem fuelCost_computable : Computable₂ fuelCost := by
  have h1 : Computable (fun p : ℕ × ℕ => bitLen (KcFuel p.1 p.2)) :=
    bitLen_computable.comp KcFuel_computable
  have h2 : Computable (fun p : ℕ × ℕ => bitLen p.1) := bitLen_computable.comp Computable.fst
  exact (Primrec.nat_add.to_comp.comp h1 h2).of_eq (fun p => rfl)

theorem fuelCostMin_computable : Computable₂ fuelCostMin := by
  have hg : Computable (fun p : ℕ × ℕ => fuelCost 0 p.2) :=
    fuelCost_computable.comp (Computable.const 0) Computable.snd
  have hh : Computable₂ (fun (p : ℕ × ℕ) (q : ℕ × ℕ) => min q.2 (fuelCost (q.1 + 1) p.2)) := by
    have a1 : Computable (fun r : (ℕ × ℕ) × (ℕ × ℕ) => r.2.2) :=
      Computable.snd.comp Computable.snd
    have a2 : Computable (fun r : (ℕ × ℕ) × (ℕ × ℕ) => fuelCost (r.2.1 + 1) r.1.2) :=
      fuelCost_computable.comp
        (Computable.succ.comp (Computable.fst.comp Computable.snd))
        (Computable.snd.comp Computable.fst)
    exact (Primrec.nat_min.to_comp.comp a1 a2).of_eq (fun r => rfl)
  have := Computable.nat_rec (f := fun p : ℕ × ℕ => p.1) (g := fun p : ℕ × ℕ => fuelCost 0 p.2)
    (h := fun (p : ℕ × ℕ) (q : ℕ × ℕ) => min q.2 (fuelCost (q.1 + 1) p.2))
    Computable.fst hg hh
  exact this.of_eq (fun p => rfl)

theorem KT_computable : Computable KT := by
  have hB : Computable (fun x : ℕ => 2 ^ (fuelCost 0 x + 1)) :=
    primrec_two_pow.to_comp.comp
      (Computable.succ.comp (fuelCost_computable.comp (Computable.const 0) Computable.id))
  exact (fuelCostMin_computable.comp hB Computable.id).of_eq (fun x => rfl)

theorem min_fuelCost_computable :
    ∃ K : ℕ → ℕ, Computable K ∧ ∀ x, IsLeast (Set.range (fun t => fuelCost t x)) (K x) :=
  ⟨KT, KT_computable, KT_isLeast⟩

theorem fuel_aware_computable_limit_not :
    Computable KT ∧ ¬ Computable Kc ∧ ∀ x t, bitLen (Kc x) ≤ fuelCost t x := by
  refine ⟨KT_computable, Kc_not_computable, fun x t => ?_⟩
  have := bitLen_mono (Kc_le_KcFuel t x)
  unfold fuelCost
  omega

theorem fuelCost_zero (x : ℕ) : fuelCost 0 x = bitLen (encode (Code.const x)) := by
  unfold fuelCost
  rw [KcFuel_zero]
  simp [bitLen]

theorem KT_one_lt_fuelCost_zero : KT 1 < fuelCost 0 1 := by
  have h1 : KcFuel 1 1 ≤ 1 := KcFuel_le_of 1 1 1 (Or.inl (by
    have : ofNat Code 1 = Code.succ := by rw [← ofNat_encode Code.succ]; rfl
    rw [this]; simp [evaln]))
  have h2 : bitLen (KcFuel 1 1) ≤ bitLen 1 := bitLen_mono h1
  have h3 : bitLen 1 = 1 := by decide
  have h4 := KT_le 1 1
  have h5 : fuelCost 0 1 = 3 := by
    rw [fuelCost_zero]
    have : encode (Code.const 1) = 14 := by decide
    rw [this]; decide
  unfold fuelCost at h4
  omega

def dataOf (n : ℕ) : List UInt8 := List.replicate n 0

theorem dataOf_injective : Function.Injective dataOf := by
  intro a b h
  have := congrArg List.length h
  simpa [dataOf] using this

noncomputable def codeInterp : UniversalInterpreter where
  eval := fun p => open Classical in
    if h : (eval (ofNat Code p) 0).Dom then some (dataOf ((eval (ofNat Code p) 0).get h)) else none

theorem codeInterp_eval_iff (p x : ℕ) :
    codeInterp.eval p = some (dataOf x) ↔ x ∈ eval (ofNat Code p) 0 := by
  unfold codeInterp
  simp only
  constructor
  · intro h
    by_cases hd : (eval (ofNat Code p) 0).Dom
    · rw [dif_pos hd] at h
      have := dataOf_injective (Option.some.inj h)
      exact this ▸ Part.get_mem hd
    · rw [dif_neg hd] at h; exact absurd h (by simp)
  · intro h
    have hd : (eval (ofNat Code p) 0).Dom := Part.dom_iff_mem.mpr ⟨x, h⟩
    rw [dif_pos hd]
    exact congrArg (fun n => some (dataOf n)) (Part.get_eq_of_mem h hd)

theorem kolmogorovComplexity_codeInterp (x : ℕ) :
    kolmogorovComplexity codeInterp (dataOf x) = Kc x := by
  have hex : ∃ p, codeInterp.eval p = some (dataOf x) :=
    ⟨Kc x, (codeInterp_eval_iff _ _).mpr (Kc_spec x)⟩
  unfold kolmogorovComplexity
  rw [dif_pos hex]
  apply le_antisymm
  · exact Nat.find_min' hex ((codeInterp_eval_iff _ _).mpr (Kc_spec x))
  · exact Kc_le_of_mem_ofNat ((codeInterp_eval_iff _ _).mp (Nat.find_spec hex))

theorem K_not_computable_of_simulates (U : UniversalInterpreter)
    (d : ℕ → List UInt8) (hd : Function.Injective d)
    (s : ℕ → ℕ) (hs : Computable s)
    (hsim : ∀ e x, x ∈ eval (ofNat Code e) 0 → U.eval (s e) = some (d x)) :
    ¬ Computable (fun x : ℕ => kolmogorovComplexity U (d x)) := by
  intro hK
  have hex : ∀ x, ∃ p, U.eval p = some (d x) := fun x => ⟨s (Kc x), hsim _ _ (Kc_spec x)⟩
  have hκspec : ∀ x, U.eval (kolmogorovComplexity U (d x)) = some (d x) := by
    intro x
    unfold kolmogorovComplexity
    rw [dif_pos (hex x)]
    exact Nat.find_spec (hex x)
  have hκle : ∀ x, kolmogorovComplexity U (d x) ≤ s (Kc x) := by
    intro x
    unfold kolmogorovComplexity
    rw [dif_pos (hex x)]
    exact Nat.find_min' (hex x) (hsim _ _ (Kc_spec x))
  refine no_computable_injection_below_slack s _ hs hK (fun x y hxy => ?_) hκle
  have hx := hκspec x
  rw [hxy] at hx
  exact hd (Option.some.inj (hx.symm.trans (hκspec y)))

theorem kolmogorovComplexity_codeInterp_not_computable :
    ¬ Computable (fun x : ℕ => kolmogorovComplexity codeInterp (dataOf x)) :=
  K_not_computable_of_simulates codeInterp dataOf dataOf_injective id Computable.id
    (fun e x h => (codeInterp_eval_iff e x).mpr h)

theorem codeInterp_range (p : ℕ) (s : List UInt8) (h : codeInterp.eval p = some s) :
    ∃ n, s = dataOf n := by
  unfold codeInterp at h
  simp only at h
  by_cases hd : (eval (ofNat Code p) 0).Dom
  · rw [dif_pos hd] at h; exact ⟨_, (Option.some.inj h).symm⟩
  · rw [dif_neg hd] at h; exact absurd h (by simp)

theorem K_codeInterp_off_image (s : List UInt8) (hs : ∀ n, s ≠ dataOf n) :
    kolmogorovComplexity codeInterp s = 0 := by
  have hneg : ¬ ∃ p, codeInterp.eval p = some s := by
    rintro ⟨p, hp⟩
    obtain ⟨n, hn⟩ := codeInterp_range p s hp
    exact hs n hn
  unfold kolmogorovComplexity
  rw [dif_neg hneg]

def idInterp : UniversalInterpreter where
  eval := fun p => some (dataOf p)

theorem K_idInterp (x : ℕ) : kolmogorovComplexity idInterp (dataOf x) = x := by
  have hex : ∃ p, idInterp.eval p = some (dataOf x) := ⟨x, rfl⟩
  unfold kolmogorovComplexity
  rw [dif_pos hex]
  have hspec : idInterp.eval (Nat.find hex) = some (dataOf x) := Nat.find_spec hex
  exact dataOf_injective (Option.some.inj hspec)

theorem K_idInterp_computable :
    Computable (fun x : ℕ => kolmogorovComplexity idInterp (dataOf x)) :=
  Computable.id.of_eq (fun x => (K_idInterp x).symm)

theorem general_interpreter_mutant_false :
    ¬ ∀ U : UniversalInterpreter,
        ¬ Computable (fun x : ℕ => kolmogorovComplexity U (dataOf x)) :=
  fun h => h idInterp K_idInterp_computable

example : (List.range 8).map bitLen = [0, 1, 1, 2, 2, 2, 2, 3] := by decide

example : ¬ ∃ g : ℕ → ℕ, Computable g ∧
    ∀ x, x ∈ eval (ofNat Code (g x)) 0 ∧ bitLen (g x) ≤ bitLen (Kc x) := by
  simpa using no_computable_finder_up_to_additive_bits 0

example : ¬ ∃ g : ℕ → ℕ, Computable g ∧
    ∀ x, x ∈ eval (ofNat Code (g x)) 0 ∧ g x ≤ 2 * Kc x + 1 :=
  no_computable_finder_up_to_computable_slack (fun n => 2 * n + 1)
    ((Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
      (Primrec.const 1)).to_comp.of_eq (fun _ => rfl))

example : ∃ s x, KcFuel (s + 100) x = KcFuel s x ∧ ∃ t, s ≤ t ∧ KcFuel t x < KcFuel s x :=
  no_computable_patience (fun _ _ => 100) (Computable.const 100)

example : ¬ ∃ B : ℕ → ℕ, Computable B ∧
    ∀ n t, B n ≤ t → KcFuel t (2 * n) = KcFuel (B n) (2 * n) :=
  no_computable_boredom_time_on_any_family (fun n => 2 * n)
    ((Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).to_comp.of_eq (fun _ => rfl))
    (fun a b h => by simpa using h)

example : ∃ f : ℕ → ℕ, Computable f ∧ ∃ B : ℕ → ℕ, Computable B ∧
    ∀ n t, B n ≤ t → KcFuel t (f n) = KcFuel (B n) (f n) := by
  have hz : ∀ t, KcFuel t 0 = 0 := fun t => by
    have h1 : KcFuel t 0 ≤ KcFuel 0 0 := KcFuel_antitone 0 (Nat.zero_le t)
    have h2 : KcFuel 0 0 = 0 := by rw [KcFuel_zero]; rfl
    omega
  exact ⟨fun _ => 0, Computable.const 0, fun _ => 0, Computable.const 0,
    fun _ t _ => by rw [hz t, hz 0]⟩

example : fuelCost 0 1 = 3 := by
  rw [fuelCost_zero]
  have : encode (Code.const 1) = 14 := by decide
  rw [this]; decide
example : KT 1 < fuelCost 0 1 := KT_one_lt_fuelCost_zero

example : IsLeast (Set.range (fun t => fuelCost t 0)) 0 := by
  have h0 : fuelCost 0 0 = 0 := by rw [fuelCost_zero]; decide
  have hle : KT 0 ≤ fuelCost 0 0 := KT_le 0 0
  have h : KT 0 = 0 := by omega
  have hl := KT_isLeast 0
  rwa [h] at hl

example : kolmogorovComplexity codeInterp (dataOf 0) = 0 := by
  rw [kolmogorovComplexity_codeInterp, Kc_zero]

example : kolmogorovComplexity codeInterp [1] = 0 := by
  apply K_codeInterp_off_image
  intro n h
  cases n with
  | zero => simp [dataOf] at h
  | succ n => simp [dataOf, List.replicate_succ] at h

end PhysProof.KolmogorovUncomputable

namespace PhysProof.KolmogorovUncomputable
assert_no_sorry unbounded_of_injective
assert_no_sorry exists_program
assert_no_sorry Kc_spec
assert_no_sorry Kc_le_of_mem
assert_no_sorry Kc_le_of_mem_ofNat
assert_no_sorry Kc_injective
assert_no_sorry exists_Kc_gt
assert_no_sorry Kc_le_const
assert_no_sorry Kc_zero
assert_no_sorry Kc_one_pos
assert_no_sorry bitLen_mono
assert_no_sorry bitLen_le_self
assert_no_sorry exists_bitLen_Kc_gt
assert_no_sorry bitLen_Kc_is_min
assert_no_sorry primrec_two_pow
assert_no_sorry bitLen_computable
assert_no_sorry no_computable_unbounded_lower_bound
assert_no_sorry Kc_not_computable
assert_no_sorry bitLen_Kc_not_computable
assert_no_sorry runMax_ge
assert_no_sorry runMax_mono
assert_no_sorry runMax_computable
assert_no_sorry no_computable_injection_below_slack
assert_no_sorry no_computable_finder_up_to_computable_slack
assert_no_sorry no_computable_finder_up_to_additive_bits
assert_no_sorry computable_finder_exists
assert_no_sorry exists_printsWithinFuel
assert_no_sorry KcFuel_spec
assert_no_sorry KcFuel_le_of
assert_no_sorry printsWithinFuel_primrec
assert_no_sorry KcFuel_eq_findIdx
assert_no_sorry KcFuel_primrec
assert_no_sorry KcFuel_computable
assert_no_sorry KcFuel_antitone
assert_no_sorry Kc_le_KcFuel
assert_no_sorry KcFuel_eventually_eq
assert_no_sorry KcFuel_zero
assert_no_sorry unpair_right_lt
assert_no_sorry fuel_one_prints_everything
assert_no_sorry upperSemicomputable_of_computable
assert_no_sorry halting_indicator_not_upperSemicomputable
assert_no_sorry Kc_upperSemicomputable
assert_no_sorry generic_no_computable_modulus
assert_no_sorry generic_modulus_of_decidable
assert_no_sorry generic_decidable_of_limit_computable
assert_no_sorry generic_modulus_iff_computable
assert_no_sorry no_computable_boredom_time_any_observer
assert_no_sorry no_computable_boredom_time
assert_no_sorry boredom_time_exists_noncomputably
assert_no_sorry permanent_boredom_undecidable
assert_no_sorry not_permanent_iff_witness
assert_no_sorry permanent_iff_eq_Kc
assert_no_sorry not_permanent_re
assert_no_sorry permanent_not_re
assert_no_sorry permanent_decidable_per_datum
assert_no_sorry permanent_boredom_undecidable_bits
assert_no_sorry Kc_comp_not_computable
assert_no_sorry no_computable_boredom_time_on_any_family
assert_no_sorry no_computable_patience
assert_no_sorry plateau_of_endpoints
assert_no_sorry plateau_before_progress
assert_no_sorry frozen_of_no_interest
assert_no_sorry late_interest
assert_no_sorry fuelCostMin_le
assert_no_sorry fuelCostMin_attained
assert_no_sorry bitLen_gt_of_horizon_lt
assert_no_sorry KT_le
assert_no_sorry KT_attained
assert_no_sorry KT_isLeast
assert_no_sorry KT_le_pair
assert_no_sorry fuelCost_computable
assert_no_sorry fuelCostMin_computable
assert_no_sorry KT_computable
assert_no_sorry min_fuelCost_computable
assert_no_sorry fuel_aware_computable_limit_not
assert_no_sorry fuelCost_zero
assert_no_sorry KT_one_lt_fuelCost_zero
assert_no_sorry dataOf_injective
assert_no_sorry codeInterp_eval_iff
assert_no_sorry kolmogorovComplexity_codeInterp
assert_no_sorry K_not_computable_of_simulates
assert_no_sorry kolmogorovComplexity_codeInterp_not_computable
assert_no_sorry codeInterp_range
assert_no_sorry K_codeInterp_off_image
assert_no_sorry K_idInterp
assert_no_sorry K_idInterp_computable
assert_no_sorry general_interpreter_mutant_false
assert_pure_kernel unbounded_of_injective
assert_pure_kernel exists_program
assert_pure_kernel Kc_spec
assert_pure_kernel Kc_le_of_mem
assert_pure_kernel Kc_le_of_mem_ofNat
assert_pure_kernel Kc_injective
assert_pure_kernel exists_Kc_gt
assert_pure_kernel Kc_le_const
assert_pure_kernel Kc_zero
assert_pure_kernel Kc_one_pos
assert_pure_kernel bitLen_mono
assert_pure_kernel bitLen_le_self
assert_pure_kernel exists_bitLen_Kc_gt
assert_pure_kernel bitLen_Kc_is_min
assert_pure_kernel primrec_two_pow
assert_pure_kernel bitLen_computable
assert_pure_kernel no_computable_unbounded_lower_bound
assert_pure_kernel Kc_not_computable
assert_pure_kernel bitLen_Kc_not_computable
assert_pure_kernel runMax_ge
assert_pure_kernel runMax_mono
assert_pure_kernel runMax_computable
assert_pure_kernel no_computable_injection_below_slack
assert_pure_kernel no_computable_finder_up_to_computable_slack
assert_pure_kernel no_computable_finder_up_to_additive_bits
assert_pure_kernel computable_finder_exists
assert_pure_kernel exists_printsWithinFuel
assert_pure_kernel KcFuel_spec
assert_pure_kernel KcFuel_le_of
assert_pure_kernel printsWithinFuel_primrec
assert_pure_kernel KcFuel_eq_findIdx
assert_pure_kernel KcFuel_primrec
assert_pure_kernel KcFuel_computable
assert_pure_kernel KcFuel_antitone
assert_pure_kernel Kc_le_KcFuel
assert_pure_kernel KcFuel_eventually_eq
assert_pure_kernel KcFuel_zero
assert_pure_kernel unpair_right_lt
assert_pure_kernel fuel_one_prints_everything
assert_pure_kernel upperSemicomputable_of_computable
assert_pure_kernel halting_indicator_not_upperSemicomputable
assert_pure_kernel Kc_upperSemicomputable
assert_pure_kernel generic_no_computable_modulus
assert_pure_kernel generic_modulus_of_decidable
assert_pure_kernel generic_decidable_of_limit_computable
assert_pure_kernel generic_modulus_iff_computable
assert_pure_kernel no_computable_boredom_time_any_observer
assert_pure_kernel no_computable_boredom_time
assert_pure_kernel boredom_time_exists_noncomputably
assert_pure_kernel permanent_boredom_undecidable
assert_pure_kernel not_permanent_iff_witness
assert_pure_kernel permanent_iff_eq_Kc
assert_pure_kernel not_permanent_re
assert_pure_kernel permanent_not_re
assert_pure_kernel permanent_decidable_per_datum
assert_pure_kernel permanent_boredom_undecidable_bits
assert_pure_kernel Kc_comp_not_computable
assert_pure_kernel no_computable_boredom_time_on_any_family
assert_pure_kernel no_computable_patience
assert_pure_kernel plateau_of_endpoints
assert_pure_kernel plateau_before_progress
assert_pure_kernel frozen_of_no_interest
assert_pure_kernel late_interest
assert_pure_kernel fuelCostMin_le
assert_pure_kernel fuelCostMin_attained
assert_pure_kernel bitLen_gt_of_horizon_lt
assert_pure_kernel KT_le
assert_pure_kernel KT_attained
assert_pure_kernel KT_isLeast
assert_pure_kernel KT_le_pair
assert_pure_kernel fuelCost_computable
assert_pure_kernel fuelCostMin_computable
assert_pure_kernel KT_computable
assert_pure_kernel min_fuelCost_computable
assert_pure_kernel fuel_aware_computable_limit_not
assert_pure_kernel fuelCost_zero
assert_pure_kernel KT_one_lt_fuelCost_zero
assert_pure_kernel dataOf_injective
assert_pure_kernel codeInterp_eval_iff
assert_pure_kernel kolmogorovComplexity_codeInterp
assert_pure_kernel K_not_computable_of_simulates
assert_pure_kernel kolmogorovComplexity_codeInterp_not_computable
assert_pure_kernel codeInterp_range
assert_pure_kernel K_codeInterp_off_image
assert_pure_kernel K_idInterp
assert_pure_kernel K_idInterp_computable
assert_pure_kernel general_interpreter_mutant_false
end PhysProof.KolmogorovUncomputable
