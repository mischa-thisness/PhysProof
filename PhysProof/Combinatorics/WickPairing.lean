import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Wick Pairing Sums — Sums over perfect matchings, their expansion at any point, and their splitting by the number of pairs that join two groups. -/

noncomputable section
open Finset

namespace PhysProof.WickPairing

variable {ι κ ν : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq ν]

section sums

variable {M : Type*} [AddCommMonoid M]

theorem sum_erase_swap (t : Finset ι) (F : ι → ι → M) :
    ∑ c ∈ t, ∑ d ∈ t.erase c, F c d = ∑ d ∈ t, ∑ c ∈ t.erase d, F c d := by
  refine Finset.sum_comm' fun c d => ?_
  simp only [mem_erase]
  tauto

theorem sum_pairs_at {s : Finset ι} {a : ι} (ha : a ∈ s) (F : ι → ι → M) :
    ∑ c ∈ s, ∑ d ∈ s.erase c, F c d =
      ∑ d ∈ s.erase a, F a d + (∑ c ∈ s.erase a, F c a +
        ∑ c ∈ s.erase a, ∑ d ∈ (s.erase a).erase c, F c d) := by
  have key : ∑ c ∈ s.erase a, ∑ d ∈ s.erase c, F c d = ∑ c ∈ s.erase a, F c a +
      ∑ c ∈ s.erase a, ∑ d ∈ (s.erase a).erase c, F c d := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hac : a ∈ s.erase c := mem_erase.mpr ⟨(ne_of_mem_erase hc).symm, ha⟩
    rw [← Finset.add_sum_erase (s.erase c) (F c) hac, erase_right_comm]
  rw [← Finset.add_sum_erase s (fun c => ∑ d ∈ s.erase c, F c d) ha, key]

end sums

def pairings (C : ι → ι → ℝ) : ℕ → Finset ι → ℝ
  | 0, s => if s = ∅ then 1 else 0
  | k + 1, s => (2 * ((k : ℝ) + 1))⁻¹ *
      ∑ a ∈ s, ∑ b ∈ s.erase a, C a b * pairings C k ((s.erase a).erase b)

variable {C : ι → ι → ℝ}

theorem pairings_zero_of_mem {s : Finset ι} {a : ι} (ha : a ∈ s) : pairings C 0 s = 0 := by
  rw [pairings, if_neg (ne_empty_of_mem ha)]

theorem pairings_succ_mul (k : ℕ) (s : Finset ι) :
    2 * ((k : ℝ) + 1) * pairings C (k + 1) s =
      ∑ a ∈ s, ∑ b ∈ s.erase a, C a b * pairings C k ((s.erase a).erase b) := by
  have h : (2 * ((k : ℝ) + 1)) ≠ 0 := by positivity
  rw [pairings, mul_inv_cancel_left₀ h]

theorem pairings_succ (hC : ∀ a b, C a b = C b a) (k : ℕ) :
    ∀ (s : Finset ι) (a : ι), a ∈ s →
      pairings C (k + 1) s = ∑ b ∈ s.erase a, C a b * pairings C k ((s.erase a).erase b) := by
  induction k with
  | zero =>
    intro s a ha
    have h := pairings_succ_mul (C := C) 0 s
    rw [sum_pairs_at ha] at h
    have h2 : ∑ c ∈ s.erase a, C c a * pairings C 0 ((s.erase c).erase a) =
        ∑ b ∈ s.erase a, C a b * pairings C 0 ((s.erase a).erase b) :=
      Finset.sum_congr rfl fun c _ => by rw [hC c a, erase_right_comm]
    have h3 : ∑ c ∈ s.erase a, ∑ d ∈ (s.erase a).erase c,
        C c d * pairings C 0 ((s.erase c).erase d) = 0 := by
      refine Finset.sum_eq_zero fun c hc => Finset.sum_eq_zero fun d hd => ?_
      have hm : a ∈ (s.erase c).erase d := by
        simp only [mem_erase] at hc hd ⊢
        exact ⟨fun h => hd.2.1 h.symm, fun h => hc.1 h.symm, ha⟩
      rw [pairings_zero_of_mem hm, mul_zero]
    rw [h2, h3] at h
    push_cast at h
    linarith
  | succ k ih =>
    intro s a ha
    have h := pairings_succ_mul (C := C) (k + 1) s
    rw [sum_pairs_at ha] at h
    have h2 : ∑ c ∈ s.erase a, C c a * pairings C (k + 1) ((s.erase c).erase a) =
        ∑ b ∈ s.erase a, C a b * pairings C (k + 1) ((s.erase a).erase b) :=
      Finset.sum_congr rfl fun c _ => by rw [hC c a, erase_right_comm]
    have h3 : ∑ c ∈ s.erase a, ∑ d ∈ (s.erase a).erase c,
        C c d * pairings C (k + 1) ((s.erase c).erase d) =
          2 * ((k : ℝ) + 1) *
            ∑ b ∈ s.erase a, C a b * pairings C (k + 1) ((s.erase a).erase b) := by
      have e1 : ∀ c ∈ s.erase a, ∀ d ∈ (s.erase a).erase c,
          C c d * pairings C (k + 1) ((s.erase c).erase d) =
            ∑ b ∈ ((s.erase a).erase c).erase d, C a b * (C c d *
              pairings C k ((((s.erase a).erase b).erase c).erase d)) := by
        intro c hc d hd
        have hm : a ∈ (s.erase c).erase d := by
          simp only [mem_erase] at hc hd ⊢
          exact ⟨fun h => hd.2.1 h.symm, fun h => hc.1 h.symm, ha⟩
        have hs : ((s.erase c).erase d).erase a = ((s.erase a).erase c).erase d := by
          ext x; simp only [mem_erase]; tauto
        rw [ih _ a hm, Finset.mul_sum, hs]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hs' : (((s.erase a).erase c).erase d).erase b =
            (((s.erase a).erase b).erase c).erase d := by
          ext x; simp only [mem_erase]; tauto
        rw [hs']
        ring
      rw [Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl (e1 c hc)]
      rw [Finset.sum_congr rfl fun c _ => sum_erase_swap ((s.erase a).erase c) _]
      rw [sum_erase_swap (s.erase a), Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [show 2 * ((k : ℝ) + 1) * (C a b * pairings C (k + 1) ((s.erase a).erase b)) =
        C a b * (2 * ((k : ℝ) + 1) * pairings C (k + 1) ((s.erase a).erase b)) by ring,
        pairings_succ_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum, erase_right_comm]
    rw [h2, h3] at h
    push_cast at h
    have hk : (0 : ℝ) < 2 * ((k : ℝ) + 1 + 1) := by positivity
    refine mul_left_cancel₀ hk.ne' (h.trans ?_)
    ring

def wick (C : ι → ι → ℝ) (s : Finset ι) : ℝ := pairings C (s.card / 2) s

theorem wick_empty : wick C ∅ = 1 := by
  simp [wick, pairings]

theorem wick_eq_sum (hC : ∀ a b, C a b = C b a) {s : Finset ι} {a : ι} (ha : a ∈ s) :
    wick C s = ∑ b ∈ s.erase a, C a b * wick C ((s.erase a).erase b) := by
  have hcard : (s.erase a).card + 1 = s.card := card_erase_add_one ha
  rcases Nat.eq_zero_or_pos (s.erase a).card with h0 | hpos
  · rw [card_eq_zero.mp h0, sum_empty, wick, show s.card / 2 = 0 by omega,
      pairings_zero_of_mem ha]
  · rw [wick, show s.card / 2 = (s.card / 2 - 1) + 1 by omega, pairings_succ hC _ s a ha]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb' : ((s.erase a).erase b).card + 1 = (s.erase a).card := card_erase_add_one hb
    rw [wick, show ((s.erase a).erase b).card / 2 = s.card / 2 - 1 by omega]

theorem pairings_map (e : ι ↪ ν) (B : ν → ν → ℝ) (k : ℕ) :
    ∀ s : Finset ι, pairings B k (s.map e) = pairings (fun a b => B (e a) (e b)) k s := by
  induction k with
  | zero => intro s; simp only [pairings, map_eq_empty]
  | succ k ih =>
    intro s
    simp only [pairings, sum_map]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← map_erase, sum_map]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← map_erase, ih]

theorem wick_map (e : ι ↪ ν) (B : ν → ν → ℝ) (s : Finset ι) :
    wick B (s.map e) = wick (fun a b => B (e a) (e b)) s := by
  rw [wick, card_map, pairings_map, wick]

theorem pairings_congr {C' : ι → ι → ℝ} (k : ℕ) :
    ∀ s : Finset ι, (∀ a ∈ s, ∀ b ∈ s, a ≠ b → C a b = C' a b) →
      pairings C k s = pairings C' k s := by
  induction k with
  | zero => intro s _; rfl
  | succ k ih =>
    intro s h
    simp only [pairings]
    congr 1
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    have hb' := mem_erase.mp hb
    rw [h a ha b hb'.2 hb'.1.symm, ih _ fun c hc d hd => h c (mem_of_mem_erase
      (mem_of_mem_erase hc)) d (mem_of_mem_erase (mem_of_mem_erase hd))]

theorem wick_congr {C' : ι → ι → ℝ} {s : Finset ι}
    (h : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → C a b = C' a b) : wick C s = wick C' s :=
  pairings_congr _ s h

theorem pairings_nonneg (hC : ∀ a b, 0 ≤ C a b) (k : ℕ) :
    ∀ s : Finset ι, 0 ≤ pairings C k s := by
  induction k with
  | zero => intro s; rw [pairings]; split_ifs <;> norm_num
  | succ k ih =>
    intro s
    rw [pairings]
    exact mul_nonneg (by positivity)
      (sum_nonneg fun a _ => sum_nonneg fun b _ => mul_nonneg (hC a b) (ih _))

theorem wick_nonneg (hC : ∀ a b, 0 ≤ C a b) (s : Finset ι) : 0 ≤ wick C s :=
  pairings_nonneg hC _ s

theorem wick_le_pow (hC : ∀ a b, C a b = C b a) (h0 : ∀ a b, 0 ≤ C a b) {K M : ℝ}
    (hK : 1 ≤ K) (hM : 1 ≤ M) :
    ∀ (n : ℕ) (s : Finset ι), s.card = n → (s.card : ℝ) ≤ K →
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → C a b ≤ M) → wick C s ≤ (K * M) ^ s.card := by
  have hKM : 1 ≤ K * M := one_le_mul_of_one_le_of_one_le hK hM
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hn hs hb
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · rw [wick_empty, card_empty, pow_zero]
    · rw [wick_eq_sum hC ha]
      have hcard : (s.erase a).card + 1 = s.card := card_erase_add_one ha
      have hterm : ∀ b ∈ s.erase a, C a b * wick C ((s.erase a).erase b) ≤
          M * (K * M) ^ (s.card - 1) := by
        intro b hbs
        have hb' := mem_erase.mp hbs
        have hcard' : ((s.erase a).erase b).card + 1 = (s.erase a).card := card_erase_add_one hbs
        have hsub : (((s.erase a).erase b).card : ℝ) ≤ s.card := by
          exact_mod_cast (by omega : ((s.erase a).erase b).card ≤ s.card)
        have h1 := ih _ (by omega : ((s.erase a).erase b).card < n) _ rfl (hsub.trans hs)
          fun c hc d hd => hb c (mem_of_mem_erase (mem_of_mem_erase hc)) d
            (mem_of_mem_erase (mem_of_mem_erase hd))
        refine mul_le_mul (hb a ha b hb'.2 hb'.1.symm) (h1.trans ?_) (wick_nonneg h0 _)
          (zero_le_one.trans hM)
        exact pow_le_pow_right₀ hKM (by omega)
      calc ∑ b ∈ s.erase a, C a b * wick C ((s.erase a).erase b)
          ≤ (s.erase a).card • (M * (K * M) ^ (s.card - 1)) := sum_le_card_nsmul _ _ _ hterm
        _ ≤ K * (M * (K * M) ^ (s.card - 1)) := by
            rw [nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right (le_trans ?_ hs) (by positivity)
            exact_mod_cast (by omega : (s.erase a).card ≤ s.card)
        _ = (K * M) ^ s.card := by
            rw [← mul_assoc, ← pow_succ', show s.card - 1 + 1 = s.card by omega]

section cross

def cross (C₁ : ι → ι → ℝ) (C₂ : κ → κ → ℝ) (D : ι → κ → ℝ) :
    ℕ → Finset ι → Finset κ → ℝ
  | 0, X, Y => wick C₁ X * wick C₂ Y
  | l + 1, X, Y => ∑ a ∈ X, ∑ b ∈ Y, D a b * cross C₁ C₂ D l (X.erase a) (Y.erase b)

variable {C₁ : ι → ι → ℝ} {C₂ : κ → κ → ℝ} {D : ι → κ → ℝ}

theorem cross_zero (X : Finset ι) (Y : Finset κ) :
    cross C₁ C₂ D 0 X Y = wick C₁ X * wick C₂ Y := rfl

theorem cross_succ (l : ℕ) (X : Finset ι) (Y : Finset κ) :
    cross C₁ C₂ D (l + 1) X Y =
      ∑ a ∈ X, ∑ b ∈ Y, D a b * cross C₁ C₂ D l (X.erase a) (Y.erase b) := rfl

theorem cross_eq_sum (hC : ∀ a b, C₁ a b = C₁ b a) (l : ℕ) :
    ∀ (X : Finset ι) (Y : Finset κ) (a : ι), a ∈ X →
      cross C₁ C₂ D l X Y =
        ∑ d ∈ X.erase a, C₁ a d * cross C₁ C₂ D l ((X.erase a).erase d) Y +
          (l : ℝ) * ∑ b ∈ Y, D a b * cross C₁ C₂ D (l - 1) (X.erase a) (Y.erase b) := by
  induction l with
  | zero =>
    intro X Y a ha
    simp only [cross_zero, Nat.cast_zero, zero_mul, add_zero]
    rw [wick_eq_sum hC ha, Finset.sum_mul]
    exact Finset.sum_congr rfl fun d _ => mul_assoc _ _ _
  | succ l ih =>
    intro X Y a ha
    have hfirst : ∑ c ∈ X.erase a, ∑ b ∈ Y, D c b * cross C₁ C₂ D l (X.erase c) (Y.erase b) =
        ∑ d ∈ X.erase a, C₁ a d * cross C₁ C₂ D (l + 1) ((X.erase a).erase d) Y +
          (l : ℝ) * ∑ b ∈ Y, D a b * cross C₁ C₂ D l (X.erase a) (Y.erase b) := by
      have e1 : ∀ c ∈ X.erase a, ∑ b ∈ Y, D c b * cross C₁ C₂ D l (X.erase c) (Y.erase b) =
          ∑ d ∈ (X.erase a).erase c, C₁ a d * ∑ b ∈ Y,
              D c b * cross C₁ C₂ D l (((X.erase a).erase d).erase c) (Y.erase b) +
            (l : ℝ) * ∑ b' ∈ Y, D a b' * ∑ b ∈ Y.erase b',
              D c b * cross C₁ C₂ D (l - 1) ((X.erase a).erase c) ((Y.erase b').erase b) := by
        intro c hc
        have hac : a ∈ X.erase c := mem_erase.mpr ⟨(ne_of_mem_erase hc).symm, ha⟩
        have hA : ∑ d ∈ (X.erase a).erase c, C₁ a d * ∑ b ∈ Y,
              D c b * cross C₁ C₂ D l (((X.erase a).erase d).erase c) (Y.erase b) =
            ∑ b ∈ Y, ∑ d ∈ (X.erase a).erase c, C₁ a d *
              (D c b * cross C₁ C₂ D l (((X.erase a).erase d).erase c) (Y.erase b)) := by
          simp only [Finset.mul_sum]
          exact Finset.sum_comm
        have hB : ∑ b' ∈ Y, D a b' * ∑ b ∈ Y.erase b',
              D c b * cross C₁ C₂ D (l - 1) ((X.erase a).erase c) ((Y.erase b').erase b) =
            ∑ b ∈ Y, ∑ b' ∈ Y.erase b, D a b' *
              (D c b * cross C₁ C₂ D (l - 1) ((X.erase a).erase c) ((Y.erase b').erase b)) := by
          simp only [Finset.mul_sum]
          exact sum_erase_swap Y _
        rw [hA, hB, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [ih _ _ a hac, mul_add, erase_right_comm (a := c) (b := a)]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [erase_right_comm (a := c) (b := d)]
          ring
        · rw [mul_left_comm, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun b' _ => ?_
          rw [erase_right_comm (a := b) (b := b')]
          ring
      rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib]
      congr 1
      · rw [sum_erase_swap]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [cross_succ, Finset.mul_sum]
      · rw [← Finset.mul_sum, Finset.sum_comm]
        cases l with
        | zero => simp
        | succ l =>
          congr 1
          refine Finset.sum_congr rfl fun b' _ => ?_
          rw [cross_succ, Finset.mul_sum]
          rfl
    rw [cross_succ, ← Finset.add_sum_erase X _ ha, hfirst, Nat.add_sub_cancel]
    push_cast
    ring

theorem cross_empty_left (l : ℕ) (Y : Finset κ) : cross C₁ C₂ D (l + 1) ∅ Y = 0 := by
  rw [cross_succ, sum_empty]

theorem cross_nonneg (h₁ : ∀ a b, 0 ≤ C₁ a b) (h₂ : ∀ a b, 0 ≤ C₂ a b) (hD : ∀ a b, 0 ≤ D a b)
    (l : ℕ) : ∀ (X : Finset ι) (Y : Finset κ), 0 ≤ cross C₁ C₂ D l X Y := by
  induction l with
  | zero => intro X Y; exact mul_nonneg (wick_nonneg h₁ X) (wick_nonneg h₂ Y)
  | succ l ih =>
    intro X Y
    exact sum_nonneg fun a _ => sum_nonneg fun b _ => mul_nonneg (hD a b) (ih _ _)

theorem cross_le_pow (h₁s : ∀ a b, C₁ a b = C₁ b a) (h₂s : ∀ a b, C₂ a b = C₂ b a)
    (h₁ : ∀ a b, 0 ≤ C₁ a b) (h₂ : ∀ a b, 0 ≤ C₂ a b) (hD : ∀ a b, 0 ≤ D a b) {K M : ℝ}
    (hK : 1 ≤ K) (hM : 1 ≤ M) (l : ℕ) :
    ∀ (X : Finset ι) (Y : Finset κ), (X.card : ℝ) ≤ K → (Y.card : ℝ) ≤ K →
      (∀ a ∈ X, ∀ b ∈ X, a ≠ b → C₁ a b ≤ M) → (∀ a ∈ Y, ∀ b ∈ Y, a ≠ b → C₂ a b ≤ M) →
        (∀ a ∈ X, ∀ b ∈ Y, D a b ≤ M) →
          cross C₁ C₂ D l X Y ≤ (K * M) ^ (X.card + Y.card) := by
  have hKM : 1 ≤ K * M := one_le_mul_of_one_le_of_one_le hK hM
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  induction l with
  | zero =>
    intro X Y hX hY b₁ b₂ _
    rw [cross_zero, pow_add]
    exact mul_le_mul (wick_le_pow h₁s h₁ hK hM _ X rfl hX b₁)
      (wick_le_pow h₂s h₂ hK hM _ Y rfl hY b₂) (wick_nonneg h₂ Y) (by positivity)
  | succ l ih =>
    intro X Y hX hY b₁ b₂ bD
    rcases X.eq_empty_or_nonempty with rfl | hXne
    · rw [cross_empty_left]
      positivity
    rcases Y.eq_empty_or_nonempty with rfl | hYne
    · rw [cross_succ]
      simp only [sum_empty, sum_const_zero]
      positivity
    have hXc := hXne.card_pos
    have hYc := hYne.card_pos
    have hterm : ∀ a ∈ X, ∀ b ∈ Y, D a b * cross C₁ C₂ D l (X.erase a) (Y.erase b) ≤
        M * (K * M) ^ (X.card + Y.card - 2) := by
      intro a ha b hb
      have ca : (X.erase a).card + 1 = X.card := card_erase_add_one ha
      have cb : (Y.erase b).card + 1 = Y.card := card_erase_add_one hb
      have hxa : ((X.erase a).card : ℝ) ≤ K :=
        le_trans (by exact_mod_cast (by omega : (X.erase a).card ≤ X.card)) hX
      have hyb : ((Y.erase b).card : ℝ) ≤ K :=
        le_trans (by exact_mod_cast (by omega : (Y.erase b).card ≤ Y.card)) hY
      have h := ih (X.erase a) (Y.erase b) hxa hyb
        (fun c hc d hd => b₁ c (mem_of_mem_erase hc) d (mem_of_mem_erase hd))
        (fun c hc d hd => b₂ c (mem_of_mem_erase hc) d (mem_of_mem_erase hd))
        (fun c hc d hd => bD c (mem_of_mem_erase hc) d (mem_of_mem_erase hd))
      rw [show (X.erase a).card + (Y.erase b).card = X.card + Y.card - 2 by omega] at h
      exact mul_le_mul (bD a ha b hb) h (cross_nonneg h₁ h₂ hD l _ _) hM0
    calc cross C₁ C₂ D (l + 1) X Y
        ≤ X.card • (Y.card • (M * (K * M) ^ (X.card + Y.card - 2))) := by
          rw [cross_succ]
          exact sum_le_card_nsmul _ _ _ fun a ha => sum_le_card_nsmul _ _ _ (hterm a ha)
      _ ≤ K * (K * (M * (K * M) ^ (X.card + Y.card - 2))) := by
          rw [nsmul_eq_mul, nsmul_eq_mul]
          have hp : 0 ≤ M * (K * M) ^ (X.card + Y.card - 2) := by positivity
          exact mul_le_mul hX (mul_le_mul_of_nonneg_right hY hp) (by positivity) hK0
      _ ≤ K * (K * (M * (K * M) ^ (X.card + Y.card - 2))) * M :=
          le_mul_of_one_le_right (by positivity) hM
      _ = (K * M) ^ (X.card + Y.card - 2 + 2) := by ring
      _ = (K * M) ^ (X.card + Y.card) := by
          rw [show X.card + Y.card - 2 + 2 = X.card + Y.card by omega]

theorem cross_congr {C₁' : ι → ι → ℝ} {C₂' : κ → κ → ℝ} {D' : ι → κ → ℝ} (l : ℕ) :
    ∀ (X : Finset ι) (Y : Finset κ), (∀ a ∈ X, ∀ b ∈ X, a ≠ b → C₁ a b = C₁' a b) →
      (∀ a ∈ Y, ∀ b ∈ Y, a ≠ b → C₂ a b = C₂' a b) → (∀ a ∈ X, ∀ b ∈ Y, D a b = D' a b) →
        cross C₁ C₂ D l X Y = cross C₁' C₂' D' l X Y := by
  induction l with
  | zero =>
    intro X Y h₁ h₂ _
    rw [cross_zero, cross_zero, wick_congr h₁, wick_congr h₂]
  | succ l ih =>
    intro X Y h₁ h₂ h
    rw [cross_succ, cross_succ]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    rw [h a ha b hb, ih (X.erase a) (Y.erase b)
      (fun c hc d hd => h₁ c (mem_of_mem_erase hc) d (mem_of_mem_erase hd))
      (fun c hc d hd => h₂ c (mem_of_mem_erase hc) d (mem_of_mem_erase hd))
      (fun c hc d hd => h c (mem_of_mem_erase hc) d (mem_of_mem_erase hd))]

theorem cross_map (e₁ : ι ↪ ν) (e₂ : κ ↪ ν) (B : ν → ν → ℝ) (l : ℕ) :
    ∀ (X : Finset ι) (Y : Finset κ), cross B B B l (X.map e₁) (Y.map e₂) =
      cross (fun a b => B (e₁ a) (e₁ b)) (fun a b => B (e₂ a) (e₂ b))
        (fun a b => B (e₁ a) (e₂ b)) l X Y := by
  induction l with
  | zero => intro X Y; rw [cross_zero, cross_zero, wick_map, wick_map]
  | succ l ih =>
    intro X Y
    rw [cross_succ, cross_succ, sum_map]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sum_map]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← map_erase, ← map_erase, ih]

end cross

theorem wick_union (hC : ∀ a b, C a b = C b a) :
    ∀ (n : ℕ) (X Y : Finset ι) (L : ℕ), X.card + Y.card = n → Disjoint X Y → X.card ≤ L →
      wick C (X ∪ Y) = ∑ l ∈ range (L + 1), cross C C C l X Y / (l.factorial : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X Y L hn hXY hL
    rcases X.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · rw [sum_range_succ', empty_union]
      simp [cross_empty_left, cross_zero, wick_empty]
    · have hca : (X.erase a).card + 1 = X.card := card_erase_add_one ha
      obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
      have haY : a ∉ Y := disjoint_left.mp hXY ha
      have hdis : Disjoint (X.erase a) Y := disjoint_of_subset_left (erase_subset a X) hXY
      have hset : (X ∪ Y).erase a = X.erase a ∪ Y := by
        rw [erase_union_distrib, erase_eq_of_notMem haY]
      have h1 : ∀ d ∈ X.erase a, wick C ((X.erase a ∪ Y).erase d) =
          ∑ l ∈ range (L + 1 + 1),
            cross C C C l ((X.erase a).erase d) Y / (l.factorial : ℝ) := by
        intro d hd
        have hcd : ((X.erase a).erase d).card + 1 = (X.erase a).card := card_erase_add_one hd
        rw [erase_union_distrib, erase_eq_of_notMem (disjoint_left.mp hdis hd)]
        exact ih _ (by omega) _ _ _ rfl (disjoint_of_subset_left (erase_subset d _) hdis)
          (by omega)
      have h2 : ∀ b ∈ Y, wick C ((X.erase a ∪ Y).erase b) =
          ∑ l ∈ range (L + 1), cross C C C l (X.erase a) (Y.erase b) / (l.factorial : ℝ) := by
        intro b hb
        have hcb : (Y.erase b).card + 1 = Y.card := card_erase_add_one hb
        rw [erase_union_distrib, erase_eq_of_notMem (disjoint_right.mp hdis hb)]
        exact ih _ (by omega) _ _ _ rfl (disjoint_of_subset_right (erase_subset b _) hdis)
          (by omega)
      have h1' : ∑ d ∈ X.erase a, C a d * wick C ((X.erase a ∪ Y).erase d) =
          ∑ d ∈ X.erase a, C a d * ∑ l ∈ range (L + 1 + 1),
            cross C C C l ((X.erase a).erase d) Y / (l.factorial : ℝ) :=
        Finset.sum_congr rfl fun d hd => by rw [h1 d hd]
      have h2' : ∑ b ∈ Y, C a b * wick C ((X.erase a ∪ Y).erase b) =
          ∑ b ∈ Y, C a b * ∑ l ∈ range (L + 1),
            cross C C C l (X.erase a) (Y.erase b) / (l.factorial : ℝ) :=
        Finset.sum_congr rfl fun b hb => by rw [h2 b hb]
      have h3 : ∑ l ∈ range (L + 1 + 1), cross C C C l X Y / (l.factorial : ℝ) =
          ∑ l ∈ range (L + 1 + 1),
            (∑ d ∈ X.erase a, C a d * cross C C C l ((X.erase a).erase d) Y +
              (l : ℝ) * ∑ b ∈ Y, C a b * cross C C C (l - 1) (X.erase a) (Y.erase b)) /
                (l.factorial : ℝ) :=
        Finset.sum_congr rfl fun l _ => by
          rw [cross_eq_sum (C₂ := C) (D := C) hC l X Y a ha]
      rw [wick_eq_sum hC (mem_union_left Y ha), hset, sum_union hdis, h1', h2', h3]
      simp only [add_div, Finset.sum_add_distrib]
      congr 1
      · simp only [Finset.mul_sum, Finset.sum_div]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun d _ =>
          (mul_div_assoc _ _ _).symm
      · rw [sum_range_succ' (n := L + 1)]
        simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
        simp only [Finset.mul_sum, Finset.sum_div]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        have hl : ((l : ℝ) + 1) ≠ 0 := by positivity
        have hf : (l.factorial : ℝ) ≠ 0 := by positivity
        rw [Nat.add_sub_cancel, Nat.factorial_succ]
        push_cast
        field_simp

end PhysProof.WickPairing
