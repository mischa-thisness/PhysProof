import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic
import PhysProof.Util.AssertPureKernel

/-! Restart Cost — Best worst-case ratio of spent to needed effort when one deterministic searcher tries a claim and its negation: 27/4 at full cost, 5 when a run stops on success, and 2 with saved state. -/

namespace PhysProof.ProofEconomy.Restart

open Finset

noncomputable def price (n : ℕ) : ℝ := (n + 1 : ℝ) ^ (n + 1) / (n : ℝ) ^ n

theorem price_mul_le {n : ℕ} (hn : n ≠ 0) {q : ℝ} (hq : 0 ≤ q) :
    price n * q ≤ (1 + q) ^ (n + 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hB := one_add_mul_le_pow (a := (n * q - 1) / (n + 1)) (by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg hn'.le hq]) (n + 1)
  have h1 : 1 + ((n + 1 : ℕ) : ℝ) * ((n * q - 1) / (n + 1)) = n * q := by
    push_cast
    field_simp
    ring
  have h2 : 1 + (n * q - 1) / (n + 1) = n * (1 + q) / (n + 1) := by
    field_simp
    ring
  rw [h1, h2, div_pow, mul_pow, le_div_iff₀ (by positivity)] at hB
  rw [price, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h3 : (n : ℝ) * ((n + 1 : ℝ) ^ (n + 1) * q) ≤ n * ((1 + q) ^ (n + 1) * (n : ℝ) ^ n) := by
    calc (n : ℝ) * ((n + 1 : ℝ) ^ (n + 1) * q) = n * q * (n + 1) ^ (n + 1) := by ring
      _ ≤ n ^ (n + 1) * (1 + q) ^ (n + 1) := hB
      _ = n * ((1 + q) ^ (n + 1) * (n : ℝ) ^ n) := by rw [pow_succ (n : ℝ) n]; ring
  exact le_of_mul_le_mul_left h3 hn'

theorem price_eq {n : ℕ} (hn : (0 : ℝ) < n) : (n : ℝ) * (1 + 1 / (n : ℝ)) ^ (n + 1) = price n := by
  rw [price, show 1 + 1 / (n : ℝ) = (n + 1) / n by field_simp, div_pow, pow_succ (n : ℝ) n]
  field_simp

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure Schedule (n : ℕ) where
  side : ℕ → Fin n
  budget : ℕ → ℝ
  budget_pos : ∀ i, 0 < budget i

namespace Schedule

variable {n : ℕ} (σ : Schedule n) {C : ℝ}

def before (i : ℕ) : ℝ := ∑ j ∈ range i, σ.budget j

def Competitive (C : ℝ) : Prop :=
  ∀ (s : Fin n) (T : ℝ), 1 ≤ T →
    ∃ i, σ.side i = s ∧ T ≤ σ.budget i ∧ σ.before (i + 1) ≤ C * T

def CompetitiveStopping (C : ℝ) : Prop :=
  ∀ (s : Fin n) (T : ℝ), 1 ≤ T →
    ∃ i, σ.side i = s ∧ T ≤ σ.budget i ∧ σ.before i + T ≤ C * T

def Exhaustive : Prop := ∀ (s : Fin n) (T : ℝ), ∃ i, σ.side i = s ∧ T ≤ σ.budget i

theorem Competitive.exhaustive {σ : Schedule n} (h : σ.Competitive C) : σ.Exhaustive := fun s T =>
  let ⟨i, hi, hT, _⟩ := h s (max 1 T) (le_max_left _ _)
  ⟨i, hi, (le_max_right _ _).trans hT⟩

theorem CompetitiveStopping.exhaustive {σ : Schedule n} (h : σ.CompetitiveStopping C) :
    σ.Exhaustive := fun s T =>
  let ⟨i, hi, hT, _⟩ := h s (max 1 T) (le_max_left _ _)
  ⟨i, hi, (le_max_right _ _).trans hT⟩

theorem before_mono : Monotone σ.before := fun _ _ h =>
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun j _ _ => (σ.budget_pos j).le

def Record (i : ℕ) : Prop :=
  1 ≤ σ.budget i ∧ ∀ j < i, σ.side j = σ.side i → σ.budget j < σ.budget i

def key (i : ℕ) : ℝ ×ₗ ℕ := toLex (σ.budget i, i)

theorem key_lt {i j : ℕ} :
    σ.key i < σ.key j ↔ σ.budget i < σ.budget j ∨ σ.budget i = σ.budget j ∧ i < j :=
  Prod.Lex.toLex_lt_toLex

theorem key_injective : Function.Injective σ.key := fun _ _ h =>
  congrArg (fun p : ℝ ×ₗ ℕ => (ofLex p).2) h

theorem budget_le {i j : ℕ} (h : σ.key i < σ.key j) : σ.budget i ≤ σ.budget j := by
  rcases σ.key_lt.mp h with h | h
  · exact h.le
  · exact h.1.le

theorem Record.lt_of_budget_lt {σ : Schedule n} {i j : ℕ} (hj : σ.Record j)
    (hside : σ.side i = σ.side j) (hlt : σ.budget j < σ.budget i) : j < i := by
  by_contra hge
  rcases (not_lt.mp hge).eq_or_lt with h | h
  · exact absurd hlt (h ▸ lt_irrefl _)
  · exact lt_asymm hlt (hj.2 _ h hside)

theorem finite_before (hσ : σ.Exhaustive) (e : ℕ) :
    {j | σ.Record j ∧ σ.key j < σ.key e}.Finite := by
  choose i hi hT using fun s => hσ s (σ.budget e + 1)
  refine (Set.finite_lt_nat (∑ s, (i s + 1))).subset ?_
  rintro j ⟨hj, hlt⟩
  have hb : σ.budget j ≤ σ.budget e := σ.budget_le hlt
  have hlt' : σ.budget j < σ.budget (i (σ.side j)) := by linarith [hT (σ.side j)]
  calc j < i (σ.side j) := hj.lt_of_budget_lt (hi _) hlt'
    _ ≤ i (σ.side j) + 1 := Nat.le_succ _
    _ ≤ ∑ s, (i s + 1) :=
      single_le_sum (f := fun s => i s + 1) (fun s _ => Nat.zero_le _) (mem_univ (σ.side j))

noncomputable def prior (hσ : σ.Exhaustive) (e : ℕ) : Finset ℕ :=
  (σ.finite_before hσ e).toFinset

theorem mem_prior {hσ : σ.Exhaustive} {e j : ℕ} :
    j ∈ σ.prior hσ e ↔ σ.Record j ∧ σ.key j < σ.key e := by
  simp [prior]

theorem self_notMem_prior {hσ : σ.Exhaustive} {e : ℕ} : e ∉ σ.prior hσ e :=
  fun h => lt_irrefl _ (σ.mem_prior.mp h).2

noncomputable def debt (hσ : σ.Exhaustive) (e : ℕ) : ℝ := ∑ j ∈ σ.prior hσ e, σ.budget j

theorem debt_nonneg (hσ : σ.Exhaustive) (e : ℕ) : 0 ≤ σ.debt hσ e :=
  sum_nonneg fun j _ => (σ.budget_pos j).le

theorem round (hσ : σ.Exhaustive) {e : ℕ} (he : σ.Record e) {T : ℝ} (hT : σ.budget e < T) :
    ∃ (i : ℕ) (F : Finset ℕ), F.card + 1 = n ∧ i ∉ F ∧
      (∀ f ∈ insert i F, σ.Record f ∧ σ.key e < σ.key f) ∧
      (∀ k, σ.side k = σ.side i → T ≤ σ.budget k → i ≤ k) ∧
      σ.debt hσ e + σ.budget e + ∑ f ∈ F, σ.budget f ≤ σ.before i := by
  classical
  have h1 : 1 ≤ T := he.1.trans hT.le
  let i : Fin n → ℕ := fun s => Nat.find (hσ s T)
  have hs : ∀ s, σ.side (i s) = s := fun s => (Nat.find_spec (hσ s T)).1
  have hb : ∀ s, T ≤ σ.budget (i s) := fun s => (Nat.find_spec (hσ s T)).2
  have hmin : ∀ s k, σ.side k = s → T ≤ σ.budget k → i s ≤ k := fun s k h h' =>
    Nat.find_min' (hσ s T) ⟨h, h'⟩
  have hrec : ∀ s, σ.Record (i s) := fun s => ⟨h1.trans (hb s), fun j hj hside => by
    have hlt : σ.budget j < T := by
      by_contra hge
      exact absurd (hmin s j (hside.trans (hs s)) (not_lt.mp hge)) (not_le.mpr hj)
    exact hlt.trans_le (hb s)⟩
  have hinj : Function.Injective i := fun s t h => by rw [← hs s, h, hs t]
  obtain ⟨t, -, ht⟩ := exists_max_image univ i ⟨σ.side e, mem_univ _⟩
  have hlate : ∀ j, σ.Record j → σ.budget j ≤ σ.budget e → j < i t := fun j hj hje =>
    (hj.lt_of_budget_lt (hs _) ((hje.trans_lt hT).trans_le (hb _))).trans_le
      (ht _ (mem_univ (σ.side j)))
  have hmem : i t ∈ univ.image i := mem_image_of_mem _ (mem_univ _)
  have hd : Disjoint (insert e (σ.prior hσ e)) ((univ.image i).erase (i t)) := by
    rw [disjoint_left]
    intro j hj hj'
    obtain ⟨s, -, rfl⟩ := mem_image.mp (mem_of_mem_erase hj')
    have : σ.budget (i s) ≤ σ.budget e := by
      rcases mem_insert.mp hj with h | h
      · rw [h]
      · exact σ.budget_le (σ.mem_prior.mp h).2
    linarith [hb s]
  refine ⟨i t, (univ.image i).erase (i t), ?_, notMem_erase _ _, ?_, ?_, ?_⟩
  · rw [card_erase_add_one hmem, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  · intro f hf
    rw [insert_erase hmem] at hf
    obtain ⟨s, -, rfl⟩ := mem_image.mp hf
    exact ⟨hrec s, σ.key_lt.mpr (Or.inl (hT.trans_le (hb s)))⟩
  · intro k hk hk'
    exact hmin t k (hk.trans (hs t)) hk'
  · have hsub : insert e (σ.prior hσ e) ∪ (univ.image i).erase (i t) ⊆ range (i t) := by
      intro j hj
      rw [mem_range]
      rcases mem_union.mp hj with h | h
      · rcases mem_insert.mp h with rfl | h
        · exact hlate _ he le_rfl
        · exact hlate j (σ.mem_prior.mp h).1 (σ.budget_le (σ.mem_prior.mp h).2)
      · obtain ⟨hne, h⟩ := mem_erase.mp h
        obtain ⟨s, -, rfl⟩ := mem_image.mp h
        exact lt_of_le_of_ne (ht s (mem_univ _)) hne
    calc σ.debt hσ e + σ.budget e + ∑ f ∈ (univ.image i).erase (i t), σ.budget f
        = ∑ j ∈ insert e (σ.prior hσ e) ∪ (univ.image i).erase (i t), σ.budget j := by
          rw [sum_union hd, sum_insert σ.self_notMem_prior, debt]
          ring
      _ ≤ σ.before (i t) :=
          sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => (σ.budget_pos j).le

theorem growth (hσ : σ.Exhaustive) {q : ℝ} (hq : 0 ≤ q)
    (hQ : ∀ f, σ.Record f → q * σ.debt hσ f ≤ σ.budget f) {e : ℕ} (he : σ.Record e)
    (F : Finset ℕ) (hF : ∀ f ∈ F, σ.Record f ∧ σ.key e < σ.key f) :
    (1 + q) ^ F.card * (σ.debt hσ e + σ.budget e) ≤
      σ.debt hσ e + σ.budget e + ∑ f ∈ F, σ.budget f := by
  classical
  revert hF
  refine Finset.induction_on_max_value σ.key F ?_ ?_
  · intro _
    simp
  · intro a s ha hmax ih hF
    have ih' := ih fun f hf => hF f (mem_insert_of_mem hf)
    obtain ⟨hra, hea⟩ := hF a (mem_insert_self _ _)
    have hsub : insert e (σ.prior hσ e) ∪ s ⊆ σ.prior hσ a := by
      intro j hj
      rw [mem_prior]
      rcases mem_union.mp hj with h | h
      · rcases mem_insert.mp h with rfl | h
        · exact ⟨he, hea⟩
        · exact ⟨(σ.mem_prior.mp h).1, (σ.mem_prior.mp h).2.trans hea⟩
      · exact ⟨(hF j (mem_insert_of_mem h)).1,
          lt_of_le_of_ne (hmax j h) fun hk => ha (σ.key_injective hk ▸ h)⟩
    have hd : Disjoint (insert e (σ.prior hσ e)) s := by
      rw [disjoint_left]
      intro j hj hjs
      have hlt := (hF j (mem_insert_of_mem hjs)).2
      rcases mem_insert.mp hj with rfl | h
      · exact lt_irrefl _ hlt
      · exact lt_asymm hlt (σ.mem_prior.mp h).2
    have hle : σ.debt hσ e + σ.budget e + ∑ f ∈ s, σ.budget f ≤ σ.debt hσ a := by
      calc σ.debt hσ e + σ.budget e + ∑ f ∈ s, σ.budget f
          = ∑ j ∈ insert e (σ.prior hσ e) ∪ s, σ.budget j := by
            rw [sum_union hd, sum_insert σ.self_notMem_prior, debt]
            ring
        _ ≤ σ.debt hσ a :=
          sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => (σ.budget_pos j).le
    have hqa := (mul_le_mul_of_nonneg_left hle hq).trans (hQ a hra)
    have hstep := mul_le_mul_of_nonneg_left ih' (by linarith : (0 : ℝ) ≤ 1 + q)
    rw [card_insert_of_notMem ha, sum_insert ha, pow_succ]
    linarith

def Rounds (hσ : σ.Exhaustive) (m : ℕ) (K : ℝ) : Prop :=
  ∀ e, σ.Record e → ∀ T, σ.budget e < T → ∃ F : Finset ℕ, F.card = m ∧
    (∀ f ∈ F, σ.Record f ∧ σ.key e < σ.key f) ∧
    σ.debt hσ e + σ.budget e + ∑ f ∈ F, σ.budget f ≤ K * T

theorem Competitive.rounds {σ : Schedule n} (h : σ.Competitive C) :
    σ.Rounds h.exhaustive n C := by
  intro e he T hT
  obtain ⟨i, F, hcard, hi, hF, hmin, hle⟩ := σ.round h.exhaustive he hT
  obtain ⟨k, hk, hTk, hcost⟩ := h (σ.side i) T (he.1.trans hT.le)
  refine ⟨insert i F, by rw [card_insert_of_notMem hi, hcard], hF, ?_⟩
  have hmono : σ.before (i + 1) ≤ σ.before (k + 1) :=
    σ.before_mono (Nat.succ_le_succ (hmin k hk hTk))
  have hsucc : σ.before (i + 1) = σ.before i + σ.budget i := sum_range_succ _ _
  rw [sum_insert hi]
  linarith

theorem CompetitiveStopping.rounds {m : ℕ} {σ : Schedule (m + 1)}
    (h : σ.CompetitiveStopping C) : σ.Rounds h.exhaustive m (C - 1) := by
  intro e he T hT
  obtain ⟨i, F, hcard, -, hF, hmin, hle⟩ := σ.round h.exhaustive he hT
  obtain ⟨k, hk, hTk, hcost⟩ := h (σ.side i) T (he.1.trans hT.le)
  refine ⟨F, by omega, fun f hf => hF f (mem_insert_of_mem hf), ?_⟩
  have hmono := σ.before_mono (hmin k hk hTk)
  linarith

theorem Rounds.bound {σ : Schedule n} {hσ : σ.Exhaustive} {m : ℕ} {K : ℝ}
    (H : σ.Rounds hσ m K) {q : ℝ} (hq : 0 ≤ q)
    (hQ : ∀ f, σ.Record f → q * σ.debt hσ f ≤ σ.budget f) {e : ℕ} (he : σ.Record e) :
    (1 + q) ^ m * (σ.debt hσ e + σ.budget e) ≤ K * σ.budget e := by
  have h : ∀ T, σ.budget e < T → (1 + q) ^ m * (σ.debt hσ e + σ.budget e) ≤ K * T := by
    intro T hT
    obtain ⟨F, hcard, hF, hle⟩ := H e he T hT
    have := σ.growth hσ hq hQ he F hF
    rw [hcard] at this
    exact this.trans hle
  have hb := σ.budget_pos e
  have hpos : 0 < (1 + q) ^ m * (σ.debt hσ e + σ.budget e) :=
    mul_pos (pow_pos (by linarith) _) (by linarith [σ.debt_nonneg hσ e])
  have hK : 0 < K := by
    have := hpos.trans_le (h (σ.budget e + 1) (by linarith))
    exact (mul_pos_iff_of_pos_right (by linarith)).mp this
  refine le_of_forall_pos_le_add fun ε hε => ?_
  calc (1 + q) ^ m * (σ.debt hσ e + σ.budget e)
      ≤ K * (σ.budget e + ε / K) := h _ (by linarith [div_pos hε hK])
    _ = K * σ.budget e + ε := by field_simp

theorem exists_record (hσ : σ.Exhaustive) : ∃ e, σ.Record e := by
  classical
  obtain ⟨i₀, -, hi₀⟩ := hσ (σ.side 0) 1
  have hex : ∃ i, 1 ≤ σ.budget i := ⟨i₀, hi₀⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun j hj _ =>
    (not_le.mp (Nat.find_min hex hj)).trans_le (Nat.find_spec hex)⟩

theorem debt_pos (hσ : σ.Exhaustive) {e f : ℕ} (he : σ.Record e) (h : σ.key e < σ.key f) :
    0 < σ.debt hσ f :=
  (σ.budget_pos e).trans_le (single_le_sum (f := σ.budget) (fun j _ => (σ.budget_pos j).le)
    (σ.mem_prior.mpr ⟨he, h⟩))

theorem Rounds.price_le {σ : Schedule n} {hσ : σ.Exhaustive} {m : ℕ} {K : ℝ}
    (H : σ.Rounds hσ m K) (hm : m ≠ 0) : price m ≤ K := by
  obtain ⟨e₀, he₀⟩ := σ.exists_record hσ
  obtain ⟨F, hcard, hF, -⟩ := H e₀ he₀ _ (lt_add_one _)
  obtain ⟨e, heF⟩ : F.Nonempty := card_pos.mp (hcard ▸ Nat.pos_of_ne_zero hm)
  obtain ⟨he, hlt⟩ := hF e heF
  have hdebt := σ.debt_pos hσ he₀ hlt
  let Q : Set ℝ := {q | 0 ≤ q ∧ ∀ f, σ.Record f → q * σ.debt hσ f ≤ σ.budget f}
  have h0 : (0 : ℝ) ∈ Q := ⟨le_rfl, fun f _ => by
    rw [zero_mul]
    exact (σ.budget_pos f).le⟩
  have hbdd : BddAbove Q :=
    ⟨σ.budget e / σ.debt hσ e, fun q hq => (le_div_iff₀ hdebt).mpr (hq.2 e he)⟩
  have hq0 : 0 ≤ sSup Q := le_csSup hbdd h0
  have hqQ : ∀ f, σ.Record f → sSup Q * σ.debt hσ f ≤ σ.budget f := fun f hf => by
    rcases (σ.debt_nonneg hσ f).eq_or_lt with h | h
    · rw [← h, mul_zero]
      exact (σ.budget_pos f).le
    · rw [← le_div_iff₀ h]
      exact csSup_le ⟨0, h0⟩ fun p hp => (le_div_iff₀ h).mpr (hp.2 f hf)
  have hround := fun f (hf : σ.Record f) => H.bound hq0 hqQ hf
  have hP : 0 < (1 + sSup Q) ^ m := pow_pos (by linarith) _
  have hgap : 0 < K - (1 + sSup Q) ^ m := by
    have h := hround e he
    have h' := mul_pos hP hdebt
    have hb := σ.budget_pos e
    exact (mul_pos_iff_of_pos_right hb).mp (by linarith)
  have hmem : (1 + sSup Q) ^ m / (K - (1 + sSup Q) ^ m) ∈ Q :=
    ⟨(div_pos hP hgap).le, fun f hf => by
      rw [div_mul_eq_mul_div, div_le_iff₀ hgap]
      linarith [hround f hf]⟩
  have h1 := (div_le_iff₀ hgap).mp (le_csSup hbdd hmem)
  have h2 : (1 + sSup Q) ^ (m + 1) ≤ K * sSup Q := by
    rw [pow_succ]
    linarith
  have hqpos : 0 < sSup Q := by
    rcases hq0.eq_or_lt with h | h
    · rw [← h] at h2
      norm_num at h2
    · exact h
  exact le_of_mul_le_mul_right ((price_mul_le hm hq0).trans h2) hqpos

end Schedule

noncomputable def geometric (k : ℕ) [NeZero k] {x : ℝ} (hx : 0 < x) : Schedule k where
  side i := ⟨i % k, Nat.mod_lt _ (NeZero.pos k)⟩
  budget i := (1 + 1 / x) ^ i
  budget_pos i := by positivity

theorem geometric_before (k : ℕ) [NeZero k] {x : ℝ} (hx : 0 < x) (i : ℕ) :
    (geometric k hx).before i ≤ x * (1 + 1 / x) ^ i := by
  have hr : 1 < 1 + 1 / x := by linarith [one_div_pos.mpr hx]
  change ∑ j ∈ range i, (1 + 1 / x) ^ j ≤ _
  rw [geom_sum_eq hr.ne', add_sub_cancel_left, div_le_iff₀ (one_div_pos.mpr hx)]
  have : x * (1 + 1 / x) ^ i * (1 / x) = (1 + 1 / x) ^ i := by field_simp
  linarith

theorem geometric_hit (k : ℕ) [NeZero k] {x : ℝ} (hx : 0 < x) (s : Fin k) {T : ℝ} (hT : 1 ≤ T) :
    ∃ i, (geometric k hx).side i = s ∧ T ≤ (geometric k hx).budget i ∧
      (1 + 1 / x) ^ i ≤ (1 + 1 / x) ^ k * T := by
  classical
  have hr : 1 < 1 + 1 / x := by linarith [one_div_pos.mpr hx]
  have hex : ∃ m : ℕ, T ≤ (1 + 1 / x) ^ (s.1 + k * m) := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt T hr
    refine ⟨m, hm.le.trans (pow_le_pow_right₀ hr.le ?_)⟩
    nlinarith [NeZero.pos k]
  refine ⟨s.1 + k * Nat.find hex, Fin.ext ?_, Nat.find_spec hex, ?_⟩
  · change (s.1 + k * Nat.find hex) % k = s.1
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.2]
  · rcases h : Nat.find hex with _ | m
    · calc (1 + 1 / x) ^ (s.1 + k * 0) ≤ (1 + 1 / x) ^ k := pow_le_pow_right₀ hr.le (by omega)
        _ ≤ (1 + 1 / x) ^ k * T := le_mul_of_one_le_right (by positivity) hT
    · have hlt : (1 + 1 / x) ^ (s.1 + k * m) < T := not_le.mp (Nat.find_min hex (by omega))
      calc (1 + 1 / x) ^ (s.1 + k * (m + 1))
          = (1 + 1 / x) ^ k * (1 + 1 / x) ^ (s.1 + k * m) := by ring
        _ ≤ (1 + 1 / x) ^ k * T := mul_le_mul_of_nonneg_left hlt.le (by positivity)

theorem price_of_restarts (n : ℕ) [NeZero n] :
    IsLeast {C : ℝ | ∃ σ : Schedule n, σ.Competitive C} (price n) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  refine ⟨⟨geometric n hn, fun s T hT => ?_⟩,
    fun C ⟨σ, hσ⟩ => hσ.rounds.price_le (NeZero.ne n)⟩
  obtain ⟨i, hi, hTi, hle⟩ := geometric_hit n hn s hT
  refine ⟨i, hi, hTi, (geometric_before n hn (i + 1)).trans ?_⟩
  calc (n : ℝ) * (1 + 1 / n) ^ (i + 1) = n * (1 + 1 / n) * (1 + 1 / n) ^ i := by ring
    _ ≤ n * (1 + 1 / n) * ((1 + 1 / n) ^ n * T) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = price n * T := by
      rw [← price_eq hn]
      ring

theorem price_when_stopping (n : ℕ) [NeZero n] :
    IsLeast {C : ℝ | ∃ σ : Schedule (n + 1), σ.CompetitiveStopping C} (price n + 1) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  refine ⟨⟨geometric (n + 1) hn, fun s T hT => ?_⟩, fun C ⟨σ, hσ⟩ => ?_⟩
  · obtain ⟨i, hi, hTi, hle⟩ := geometric_hit (n + 1) hn s hT
    refine ⟨i, hi, hTi, ?_⟩
    have h := (geometric_before (n + 1) hn i).trans (mul_le_mul_of_nonneg_left hle hn.le)
    have e : (n : ℝ) * ((1 + 1 / (n : ℝ)) ^ (n + 1) * T) = price n * T := by
      rw [← price_eq hn]
      ring
    linarith
  · linarith [hσ.rounds.price_le (NeZero.ne n)]

theorem prove_only : IsLeast {C : ℝ | ∃ σ : Schedule 1, σ.Competitive C} 4 := by
  have h := price_of_restarts 1
  have h4 : price 1 = 4 := by norm_num [price]
  rwa [h4] at h

theorem prove_or_disprove : IsLeast {C : ℝ | ∃ σ : Schedule 2, σ.Competitive C} (27 / 4) := by
  have h := price_of_restarts 2
  have h4 : price 2 = 27 / 4 := by norm_num [price]
  rwa [h4] at h

theorem prove_or_disprove_stopping :
    IsLeast {C : ℝ | ∃ σ : Schedule 2, σ.CompetitiveStopping C} 5 := by
  have h := price_when_stopping 1
  have h5 : price 1 + 1 = 5 := by norm_num [price]
  rwa [h5] at h

theorem doubling_rule :
    (∀ i, (geometric 2 (x := 1) one_pos).budget i = 2 ^ i) ∧
      (geometric 2 (x := 1) one_pos).CompetitiveStopping 5 := by
  refine ⟨fun i => ?_, fun s T hT => ?_⟩
  · change (1 + 1 / (1 : ℝ)) ^ i = 2 ^ i
    norm_num
  · obtain ⟨i, hi, hTi, hle⟩ := geometric_hit 2 one_pos s hT
    refine ⟨i, hi, hTi, ?_⟩
    have h := geometric_before 2 one_pos i
    norm_num at h hle
    linarith

theorem price_of_whole_units {n : ℕ} [NeZero n] {C : ℝ} (σ : Schedule (n + 1))
    (hσ : ∀ (s : Fin (n + 1)) (T : ℕ), 1 ≤ T →
      ∃ i, σ.side i = s ∧ (T : ℝ) ≤ σ.budget i ∧ σ.before i + T ≤ C * T) :
    price n + 1 ≤ C := by
  have hC : 0 ≤ C - 1 := by
    obtain ⟨i, -, -, h⟩ := hσ 0 1 le_rfl
    have h0 : 0 ≤ σ.before i := sum_nonneg fun j _ => (σ.budget_pos j).le
    push_cast at h
    linarith
  by_contra hlt
  push Not at hlt
  have hδ : 0 < price n + 1 - C := by linarith
  obtain ⟨M, hM⟩ := exists_nat_gt ((C - 1) / (price n + 1 - C))
  have hM0 : (0 : ℝ) < M := (div_nonneg hC hδ.le).trans_lt hM
  let τ : Schedule (n + 1) :=
    ⟨σ.side, fun i => σ.budget i / M, fun i => div_pos (σ.budget_pos i) hM0⟩
  have hτ : τ.CompetitiveStopping (1 + (C - 1) * (1 + 1 / M)) := by
    intro s T hT
    have hMT : 0 < M * T := mul_pos hM0 (by linarith)
    obtain ⟨i, hi, hTi, h⟩ := hσ s ⌈M * T⌉₊ (Nat.one_le_ceil_iff.mpr hMT)
    have h1 : M * T ≤ (⌈M * T⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈M * T⌉₊ : ℝ) < M * T + 1 := Nat.ceil_lt_add_one hMT.le
    refine ⟨i, hi, ?_, ?_⟩
    · change T ≤ σ.budget i / M
      rw [le_div_iff₀ hM0]
      linarith
    · have hbef : τ.before i = σ.before i / M := (sum_div _ _ _).symm
      have h3 : σ.before i ≤ (C - 1) * (M * T + 1) := by nlinarith
      have h4 : σ.before i / M ≤ (C - 1) * (T + 1 / M) := by
        rw [div_le_iff₀ hM0]
        calc σ.before i ≤ (C - 1) * (M * T + 1) := h3
          _ = (C - 1) * (T + 1 / M) * M := by field_simp
      have h5 : 1 / (M : ℝ) ≤ 1 / M * T := le_mul_of_one_le_right (by positivity) hT
      have h6 : (C - 1) * (T + 1 / M) ≤ (C - 1) * ((1 + 1 / M) * T) :=
        mul_le_mul_of_nonneg_left (by linarith) hC
      rw [hbef]
      linarith
  have h := (price_when_stopping n).2 ⟨τ, hτ⟩
  have h7 : (C - 1) / M < price n + 1 - C := by
    rw [div_lt_iff₀ hM0]
    rw [div_lt_iff₀ hδ] at hM
    linarith
  have h8 : 1 + (C - 1) * (1 + 1 / (M : ℝ)) = C + (C - 1) / M := by ring
  linarith

theorem prove_or_disprove_whole_units :
    IsLeast {C : ℝ | ∃ σ : Schedule 2, (∀ i, ∃ b : ℕ, σ.budget i = b) ∧
      ∀ (s : Fin 2) (T : ℕ), 1 ≤ T →
        ∃ i, σ.side i = s ∧ (T : ℝ) ≤ σ.budget i ∧ σ.before i + T ≤ C * T} 5 := by
  constructor
  · refine ⟨geometric 2 (x := 1) one_pos, fun i => ⟨2 ^ i, ?_⟩, fun s T hT => ?_⟩
    · rw [doubling_rule.1 i]
      push_cast
      rfl
    · exact doubling_rule.2 s T (by exact_mod_cast hT)
  · rintro C ⟨σ, -, hσ⟩
    have h := price_of_whole_units (n := 1) σ hσ
    have h5 : price 1 + 1 = 5 := by norm_num [price]
    linarith

theorem prove_only_stopping :
    {C : ℝ | ∃ σ : Schedule 1, σ.CompetitiveStopping C} = Set.Ioi 2 := by
  ext C
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨e, he⟩ := σ.exists_record hσ.exhaustive
    obtain ⟨i, F, -, -, hF, -, -⟩ := σ.round hσ.exhaustive he (lt_add_one _)
    obtain ⟨hi, hlt⟩ := hF i (mem_insert_self _ _)
    have hd := σ.debt_pos hσ.exhaustive he hlt
    have hb := σ.budget_pos i
    have h := hσ.rounds.bound le_rfl (fun f _ => by
      rw [zero_mul]
      exact (σ.budget_pos f).le) hi
    rw [pow_zero, one_mul] at h
    change 2 < C
    by_contra hC
    nlinarith
  · intro hC
    have hx : 0 < C - 2 := sub_pos.mpr hC
    refine ⟨geometric 1 hx, fun s T hT => ?_⟩
    obtain ⟨i, hi, hTi, hle⟩ := geometric_hit 1 hx s hT
    refine ⟨i, hi, hTi, ?_⟩
    have h := (geometric_before 1 hx i).trans (mul_le_mul_of_nonneg_left hle hx.le)
    have e : (C - 2) * ((1 + 1 / (C - 2)) ^ 1 * T) = (C - 1) * T := by
      field_simp
      ring
    linarith

def steps {n : ℕ} (side : ℕ → Fin n) (s : Fin n) (i : ℕ) : ℕ :=
  ((range i).filter fun j => side j = s).card

theorem resuming_wait {n : ℕ} [NeZero n] (side : ℕ → Fin n) (T : ℕ) :
    ∃ s, ∀ i, T ≤ steps side s i → n * T ≤ i := by
  classical
  by_contra hcon
  push Not at hcon
  choose i hi hlt using hcon
  obtain ⟨t, -, ht⟩ := exists_max_image univ i ⟨⟨0, NeZero.pos n⟩, mem_univ _⟩
  have hall : ∀ s, T ≤ steps side s (i t) := fun s =>
    (hi s).trans (card_le_card (filter_subset_filter _ (range_mono (ht s (mem_univ _)))))
  have hsum : ∑ s, steps side s (i t) = i t := by
    have := card_eq_sum_card_fiberwise (s := range (i t)) (t := (univ : Finset (Fin n)))
      (f := side) fun _ _ => mem_univ _
    rw [card_range] at this
    exact this.symm
  refine absurd (hlt t) (not_lt.mpr ?_)
  calc n * T = ∑ _s : Fin n, T := by simp
    _ ≤ ∑ s, steps side s (i t) := sum_le_sum fun s _ => hall s
    _ = i t := hsum

theorem price_of_resuming (n : ℕ) [NeZero n] :
    IsLeast {C : ℝ | ∃ side : ℕ → Fin n, ∀ s T, ∃ i, T ≤ steps side s i ∧ (i : ℝ) ≤ C * T}
      (n : ℝ) := by
  classical
  constructor
  · refine ⟨fun j => ⟨j % n, Nat.mod_lt _ (NeZero.pos n)⟩,
      fun s T => ⟨n * T, ?_, by push_cast; rfl⟩⟩
    calc T = (range T).card := (card_range T).symm
      _ ≤ _ := by
        refine card_le_card_of_injOn (fun t => s.1 + n * t) ?_ ?_
        · intro t ht
          have ht' : t < T := mem_range.mp ht
          have hlt : s.1 + n * t < n * T := by
            calc s.1 + n * t < n + n * t := Nat.add_lt_add_right s.2 _
              _ = n * (t + 1) := by ring
              _ ≤ n * T := Nat.mul_le_mul_left _ ht'
          refine mem_filter.mpr ⟨mem_range.mpr hlt, Fin.ext ?_⟩
          change (s.1 + n * t) % n = s.1
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.2]
        · intro t _ u _ h
          have h' : n * t = n * u := Nat.add_left_cancel h
          exact Nat.eq_of_mul_eq_mul_left (NeZero.pos n) h'
  · rintro C ⟨side, hside⟩
    obtain ⟨s, hs⟩ := resuming_wait side 1
    obtain ⟨i, hi, hC⟩ := hside s 1
    have h : (n : ℝ) ≤ i := by exact_mod_cast (mul_one n ▸ hs i hi)
    rw [Nat.cast_one, mul_one] at hC
    exact h.trans hC

assert_pure_kernel price_of_restarts
assert_pure_kernel price_when_stopping
assert_pure_kernel prove_only
assert_pure_kernel prove_or_disprove
assert_pure_kernel prove_or_disprove_stopping
assert_pure_kernel doubling_rule
assert_pure_kernel price_of_whole_units
assert_pure_kernel prove_or_disprove_whole_units
assert_pure_kernel prove_only_stopping
assert_pure_kernel resuming_wait
assert_pure_kernel price_of_resuming

end PhysProof.ProofEconomy.Restart
