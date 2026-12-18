import PhysProof.ThirdParty.DeepMind.PaperLib.NumberTheory.Equidistribution.Polynomial
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Borel Normality and Effective Discrepancy Bounds for Pi — Base-b digit normality, Wall's equidistribution equivalence, polynomial equidistribution of pi, and quantitative Weyl/Erdos-Turan bounds. -/

namespace PhysProof.NumberTheory.Pi

open scoped BigOperators
open Filter Topology

noncomputable def baseDigit (b : ℕ) (α : ℝ) (n : ℕ) : ℕ :=
  ⌊(b : ℝ) * Int.fract ((b : ℝ) ^ n * α)⌋₊

theorem baseDigit_lt {b : ℕ} (hb : 0 < b) (α : ℝ) (n : ℕ) : baseDigit b α n < b := by
  unfold baseDigit
  rw [Nat.floor_lt (mul_nonneg (Nat.cast_nonneg b) (Int.fract_nonneg _))]
  have h1 : Int.fract ((b : ℝ) ^ n * α) < 1 := Int.fract_lt_one _
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  linarith [mul_lt_mul_of_pos_left h1 hbpos]

theorem baseDigit_eq_iff {b : ℕ} (hb : 0 < b) (α : ℝ) (n d : ℕ) :
    baseDigit b α n = d ↔
      (d : ℝ) / (b : ℝ) ≤ Int.fract ((b : ℝ) ^ n * α) ∧
        Int.fract ((b : ℝ) ^ n * α) < ((d : ℝ) + 1) / (b : ℝ) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  unfold baseDigit
  rw [Nat.floor_eq_iff (mul_nonneg hbpos.le (Int.fract_nonneg _)),
    div_le_iff₀ hbpos, lt_div_iff₀ hbpos, mul_comm (Int.fract _)]

private lemma fract_nat_mul_fract (m : ℕ) (x : ℝ) :
    Int.fract ((m : ℝ) * Int.fract x) = Int.fract ((m : ℝ) * x) := by
  rw [show (m : ℝ) * Int.fract x = (m : ℝ) * x - (((m : ℤ) * ⌊x⌋ : ℤ) : ℝ) by
    rw [Int.fract]; push_cast; ring]
  exact Int.fract_sub_intCast _ _

private lemma fract_pow_add_eq (b : ℕ) (α : ℝ) (n j : ℕ) :
    Int.fract ((b : ℝ) ^ (n + j) * α) =
      Int.fract ((b : ℝ) ^ j * Int.fract ((b : ℝ) ^ n * α)) := by
  have hcast : (b : ℝ) ^ j = ((b ^ j : ℕ) : ℝ) := by push_cast; rfl
  rw [hcast, fract_nat_mul_fract, ← hcast, pow_add]
  congr 1
  ring

def wordVal (b : ℕ) {k : ℕ} (w : Fin k → Fin b) : ℕ :=
  ∑ i : Fin k, (w i : ℕ) * b ^ (k - 1 - i.1)

theorem wordVal_zero (b : ℕ) (w : Fin 0 → Fin b) : wordVal b w = 0 := by
  simp [wordVal]

theorem wordVal_succ (b : ℕ) {k : ℕ} (w : Fin (k + 1) → Fin b) :
    wordVal b w = (w 0 : ℕ) * b ^ k + wordVal b (fun i : Fin k => w i.succ) := by
  unfold wordVal
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Fin.val_succ]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsub : k - (i.1 + 1) = k - 1 - i.1 := by omega
  rw [hsub]

theorem wordVal_lt (b : ℕ) : ∀ {k : ℕ} (w : Fin k → Fin b), wordVal b w < b ^ k
  | 0, w => by simp [wordVal]
  | k + 1, w => by
    rw [wordVal_succ]
    have ih := wordVal_lt b (fun i : Fin k => w i.succ)
    have hd : (w 0 : ℕ) + 1 ≤ b := Nat.succ_le_of_lt (w 0).isLt
    calc
      (w 0 : ℕ) * b ^ k + wordVal b (fun i : Fin k => w i.succ)
          < (w 0 : ℕ) * b ^ k + b ^ k := Nat.add_lt_add_left ih _
      _ = ((w 0 : ℕ) + 1) * b ^ k := by ring
      _ ≤ b * b ^ k := Nat.mul_le_mul_right (b ^ k) hd
      _ = b ^ (k + 1) := by rw [pow_succ']

private lemma exists_word_of_lt {b : ℕ} (hb : 0 < b) :
    ∀ (k m : ℕ), m < b ^ k → ∃ w : Fin k → Fin b, wordVal b w = m
  | 0, m, hm => ⟨Fin.elim0, by rw [wordVal_zero]; rw [pow_zero] at hm; omega⟩
  | k + 1, m, hm => by
    have hbk : 0 < b ^ k := pow_pos hb k
    have hq_lt : m / b ^ k < b := by
      rw [Nat.div_lt_iff_lt_mul hbk]
      simpa [pow_succ'] using hm
    obtain ⟨w', hw'⟩ := exists_word_of_lt hb k (m % b ^ k) (Nat.mod_lt m hbk)
    let w : Fin (k + 1) → Fin b := Fin.cons ⟨m / b ^ k, hq_lt⟩ w'
    refine ⟨w, ?_⟩
    rw [wordVal_succ]
    have h0 : (w 0 : ℕ) = m / b ^ k := rfl
    have htail : (fun i : Fin k => w i.succ) = w' := by
      funext i
      simp [w]
    rw [h0, htail, hw', mul_comm, Nat.div_add_mod]

def wordMatches (b : ℕ) (α : ℝ) {k : ℕ} (w : Fin k → Fin b) (n : ℕ) : Prop :=
  ∀ i : Fin k, baseDigit b α (n + i.1) = (w i : ℕ)

theorem wordMatches_iff_fract_mem_Ico {b : ℕ} (hb : 0 < b) (α : ℝ) :
    ∀ {k : ℕ} (w : Fin k → Fin b) (n : ℕ),
      wordMatches b α w n ↔
        (wordVal b w : ℝ) / (b : ℝ) ^ k ≤ Int.fract ((b : ℝ) ^ n * α) ∧
          Int.fract ((b : ℝ) ^ n * α) < ((wordVal b w : ℝ) + 1) / (b : ℝ) ^ k
  | 0, w, n => by
    simp [wordMatches, wordVal, Int.fract_nonneg, Int.fract_lt_one]
  | k + 1, w, n => by
    have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
    have hbkpos : (0 : ℝ) < (b : ℝ) ^ k := pow_pos hbpos k
    have hbk1pos : (0 : ℝ) < (b : ℝ) ^ (k + 1) := pow_pos hbpos (k + 1)
    let d : ℕ := (w 0 : ℕ)
    let w' : Fin k → Fin b := fun i => w i.succ
    let v : ℕ := wordVal b w'
    set x : ℝ := Int.fract ((b : ℝ) ^ n * α)
    have hv_lt : v < b ^ k := wordVal_lt b w'
    have hval : wordVal b w = d * b ^ k + v := wordVal_succ b w
    have hvalR : (wordVal b w : ℝ) = (d : ℝ) * (b : ℝ) ^ k + (v : ℝ) := by
      rw [hval]; push_cast; rfl
    have hfract_step : Int.fract ((b : ℝ) ^ (n + 1) * α) = Int.fract ((b : ℝ) * x) := by
      simpa only [pow_one] using fract_pow_add_eq b α n 1
    have hsplit : wordMatches b α w n ↔ baseDigit b α n = d ∧ wordMatches b α w' (n + 1) := by
      unfold wordMatches
      rw [Fin.forall_fin_succ]
      simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ, d, w']
      constructor
      · rintro ⟨h0, htail⟩
        exact ⟨h0, fun i => by simpa only [Nat.add_assoc, Nat.add_comm 1 i.1] using htail i⟩
      · rintro ⟨h0, htail⟩
        exact ⟨h0, fun i => by simpa only [Nat.add_assoc, Nat.add_comm i.1 1] using htail i⟩
    rw [hsplit, wordMatches_iff_fract_mem_Ico hb α w' (n + 1), hfract_step, hvalR]
    change baseDigit b α n = d ∧
        ((v : ℝ) / (b : ℝ) ^ k ≤ Int.fract ((b : ℝ) * x) ∧
          Int.fract ((b : ℝ) * x) < ((v : ℝ) + 1) / (b : ℝ) ^ k) ↔
      ((d : ℝ) * (b : ℝ) ^ k + (v : ℝ)) / (b : ℝ) ^ (k + 1) ≤ x ∧
        x < ((d : ℝ) * (b : ℝ) ^ k + (v : ℝ) + 1) / (b : ℝ) ^ (k + 1)
    constructor
    · rintro ⟨hd, hvlo, hvhi⟩
      have hdx := (baseDigit_eq_iff hb α n d).mp hd
      have hfl : ⌊(b : ℝ) * x⌋ = (d : ℤ) := by
        rw [Int.floor_eq_iff]
        have h1 : (d : ℝ) ≤ (b : ℝ) * x := by
          have := (div_le_iff₀ hbpos).mp hdx.1
          linarith
        have h2 : (b : ℝ) * x < (d : ℝ) + 1 := by
          have := (lt_div_iff₀ hbpos).mp hdx.2
          linarith
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      have hfx : Int.fract ((b : ℝ) * x) = (b : ℝ) * x - (d : ℝ) := by
        rw [Int.fract, hfl, Int.cast_natCast]
      rw [hfx] at hvlo hvhi
      rw [div_le_iff₀ hbkpos] at hvlo
      rw [lt_div_iff₀ hbkpos] at hvhi
      rw [div_le_iff₀ hbk1pos, lt_div_iff₀ hbk1pos, pow_succ']
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨hlo, hhi⟩
      rw [div_le_iff₀ hbk1pos] at hlo
      rw [lt_div_iff₀ hbk1pos] at hhi
      rw [pow_succ'] at hlo hhi
      have hv0 : (0 : ℝ) ≤ (v : ℝ) := Nat.cast_nonneg v
      have hv1 : (v : ℝ) + 1 ≤ (b : ℝ) ^ k := by exact_mod_cast Nat.succ_le_of_lt hv_lt
      have hbx_lo : (d : ℝ) ≤ (b : ℝ) * x := by nlinarith
      have hbx_hi : (b : ℝ) * x < (d : ℝ) + 1 := by nlinarith
      have hd : baseDigit b α n = d := by
        rw [baseDigit_eq_iff hb α n d, div_le_iff₀ hbpos, lt_div_iff₀ hbpos]
        exact ⟨by linarith, by linarith⟩
      have hfl : ⌊(b : ℝ) * x⌋ = (d : ℤ) := by
        rw [Int.floor_eq_iff]
        exact ⟨by exact_mod_cast hbx_lo, by exact_mod_cast hbx_hi⟩
      have hfx : Int.fract ((b : ℝ) * x) = (b : ℝ) * x - (d : ℝ) := by
        rw [Int.fract, hfl, Int.cast_natCast]
      refine ⟨hd, ?_, ?_⟩
      · rw [hfx, div_le_iff₀ hbkpos]; nlinarith
      · rw [hfx, lt_div_iff₀ hbkpos]; nlinarith

open Classical in
noncomputable def wordCount (b : ℕ) (α : ℝ) {k : ℕ} (w : Fin k → Fin b) (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun n => wordMatches b α w n).card

def IsSimplyNormal (b : ℕ) (α : ℝ) : Prop :=
  2 ≤ b ∧ ∀ d : Fin b,
    Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter fun n => baseDigit b α n = (d : ℕ)).card : ℝ) / (N : ℝ))
      atTop (nhds ((b : ℝ)⁻¹))

def IsBorelNormal (b : ℕ) (α : ℝ) : Prop :=
  2 ≤ b ∧ ∀ (k : ℕ), 1 ≤ k → ∀ (w : Fin k → Fin b),
    Tendsto
      (fun N : ℕ => (wordCount b α w N : ℝ) / (N : ℝ))
      atTop (nhds (((b : ℝ) ^ k)⁻¹))

theorem IsBorelNormal.isSimplyNormal {b : ℕ} {α : ℝ} (h : IsBorelNormal b α) :
    IsSimplyNormal b α := by
  refine ⟨h.1, fun d => ?_⟩
  let w : Fin 1 → Fin b := fun _ => d
  have h1 := h.2 1 le_rfl w
  have heq : ∀ N : ℕ,
      wordCount b α w N = ((Finset.range N).filter fun n => baseDigit b α n = (d : ℕ)).card := by
    intro N
    unfold wordCount
    refine congrArg Finset.card ?_
    ext n
    simp only [Finset.mem_filter, wordMatches, w, Fin.forall_fin_one, Fin.val_zero, Nat.add_zero]
  simpa only [heq, pow_one] using h1

private noncomputable def rangeIccFreq (s : ℕ → ℝ) (a b : ℝ) (N : ℕ) : ℝ :=
  (((Finset.range N).filter fun n => a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ b).card : ℝ) / (N : ℝ)

private noncomputable def rangeIcoFreq (s : ℕ → ℝ) (a b : ℝ) (N : ℕ) : ℝ :=
  (((Finset.range N).filter fun n => a ≤ Int.fract (s n) ∧ Int.fract (s n) < b).card : ℝ) / (N : ℝ)

private lemma rangeIcoFreq_le_rangeIccFreq (s : ℕ → ℝ) (a b : ℝ) (N : ℕ) :
    rangeIcoFreq s a b N ≤ rangeIccFreq s a b N := by
  unfold rangeIcoFreq rangeIccFreq
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun n hn => ?_))
    (Nat.cast_nonneg _)
  rw [Finset.mem_filter] at hn ⊢
  exact ⟨hn.1, hn.2.1, hn.2.2.le⟩

private lemma rangeIccFreq_le_rangeIcoFreq_of_lt (s : ℕ → ℝ) {a b c : ℝ} (hbc : b < c) (N : ℕ) :
    rangeIccFreq s a b N ≤ rangeIcoFreq s a c N := by
  unfold rangeIccFreq rangeIcoFreq
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun n hn => ?_))
    (Nat.cast_nonneg _)
  rw [Finset.mem_filter] at hn ⊢
  exact ⟨hn.1, hn.2.1, hn.2.2.trans_lt hbc⟩

theorem isEquidistributedModOne_iff_Ico (s : ℕ → ℝ) :
    Real.IsEquidistributedModOne s ↔
      ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
        Tendsto
          (fun N : ℕ =>
            (((Finset.range N).filter fun n =>
              a ≤ Int.fract (s n) ∧ Int.fract (s n) < b).card : ℝ) / (N : ℝ))
          atTop (nhds (b - a)) := by
  rw [Real.isEquidistributedModOne_iff_range]
  change (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → Tendsto (rangeIccFreq s a b) atTop (nhds (b - a))) ↔
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → Tendsto (rangeIcoFreq s a b) atTop (nhds (b - a)))
  constructor
  · intro hIcc a b ha hab hb
    rw [Metric.tendsto_atTop]
    intro ε hε
    set δ : ℝ := min (ε / 2) ((b - a) / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hab))
    have hδ_le_eps : δ ≤ ε / 2 := min_le_left _ _
    have hδ_le_ba : δ ≤ (b - a) / 2 := min_le_right _ _
    have hlo_lim := hIcc a (b - δ) ha (by linarith) (by linarith)
    have hhi_lim := hIcc a b ha hab hb
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hlo_lim (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hhi_lim ε hε
    refine ⟨max N₁ N₂, fun N hN => ?_⟩
    rw [Real.dist_eq, abs_lt]
    have h1 := hN₁ N (le_of_max_le_left hN)
    have h2 := hN₂ N (le_of_max_le_right hN)
    rw [Real.dist_eq, abs_lt] at h1 h2
    have hle1 : rangeIccFreq s a (b - δ) N ≤ rangeIcoFreq s a b N :=
      rangeIccFreq_le_rangeIcoFreq_of_lt s (by linarith) N
    have hle2 : rangeIcoFreq s a b N ≤ rangeIccFreq s a b N :=
      rangeIcoFreq_le_rangeIccFreq s a b N
    exact ⟨by linarith, by linarith⟩
  · intro hIco a b ha hab hb
    rcases eq_or_lt_of_le hb with rfl | hb_lt
    · have heq : rangeIccFreq s a 1 = rangeIcoFreq s a 1 := by
        funext N
        unfold rangeIccFreq rangeIcoFreq
        refine congrArg (fun S : Finset ℕ => (S.card : ℝ) / (N : ℝ)) ?_
        ext n
        simp only [Finset.mem_filter, Int.fract_lt_one, (Int.fract_lt_one _).le, and_true]
      rw [heq]
      exact hIco a 1 ha hab le_rfl
    · rw [Metric.tendsto_atTop]
      intro ε hε
      set δ : ℝ := min (ε / 2) ((1 - b) / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hb_lt))
      have hδ_le_eps : δ ≤ ε / 2 := min_le_left _ _
      have hδ_le_b : δ ≤ (1 - b) / 2 := min_le_right _ _
      have hlo_lim := hIco a b ha hab hb
      have hhi_lim := hIco a (b + δ) ha (by linarith) (by linarith)
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hlo_lim ε hε
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hhi_lim (ε / 2) (half_pos hε)
      refine ⟨max N₁ N₂, fun N hN => ?_⟩
      rw [Real.dist_eq, abs_lt]
      have h1 := hN₁ N (le_of_max_le_left hN)
      have h2 := hN₂ N (le_of_max_le_right hN)
      rw [Real.dist_eq, abs_lt] at h1 h2
      have hle1 : rangeIcoFreq s a b N ≤ rangeIccFreq s a b N :=
        rangeIcoFreq_le_rangeIccFreq s a b N
      have hle2 : rangeIccFreq s a b N ≤ rangeIcoFreq s a (b + δ) N :=
        rangeIccFreq_le_rangeIcoFreq_of_lt s (by linarith) N
      exact ⟨by linarith, by linarith⟩

private lemma tendsto_sum_adic_union {b k : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k) {α : ℝ}
    (hnorm : IsBorelNormal b α) (S : Finset ℕ) (hS : S ⊆ Finset.range (b ^ k)) :
    Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter fun n =>
          ∃ m ∈ S, (m : ℝ) / (b : ℝ) ^ k ≤ Int.fract ((b : ℝ) ^ n * α) ∧
            Int.fract ((b : ℝ) ^ n * α) < ((m : ℝ) + 1) / (b : ℝ) ^ k).card : ℝ) / (N : ℝ))
      atTop (nhds ((S.card : ℝ) / (b : ℝ) ^ k)) := by
  have hbpos : 0 < b := by omega
  have hbkpos : (0 : ℝ) < (b : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hbpos) k
  have hsingle : ∀ m ∈ S,
      Tendsto
        (fun N : ℕ =>
          (((Finset.range N).filter fun n =>
            (m : ℝ) / (b : ℝ) ^ k ≤ Int.fract ((b : ℝ) ^ n * α) ∧
              Int.fract ((b : ℝ) ^ n * α) < ((m : ℝ) + 1) / (b : ℝ) ^ k).card : ℝ) / (N : ℝ))
        atTop (nhds (((b : ℝ) ^ k)⁻¹)) := by
    intro m hm
    have hm_lt : m < b ^ k := Finset.mem_range.mp (hS hm)
    obtain ⟨w, hw⟩ := exists_word_of_lt hbpos k m hm_lt
    have hlim := hnorm.2 k hk w
    have hpred : ∀ n : ℕ,
        wordMatches b α w n ↔
          (m : ℝ) / (b : ℝ) ^ k ≤ Int.fract ((b : ℝ) ^ n * α) ∧
            Int.fract ((b : ℝ) ^ n * α) < ((m : ℝ) + 1) / (b : ℝ) ^ k := by
      intro n
      rw [wordMatches_iff_fract_mem_Ico hbpos α w n, hw]
    have hcnt : ∀ N : ℕ,
        wordCount b α w N =
          ((Finset.range N).filter fun n =>
            (m : ℝ) / (b : ℝ) ^ k ≤ Int.fract ((b : ℝ) ^ n * α) ∧
              Int.fract ((b : ℝ) ^ n * α) < ((m : ℝ) + 1) / (b : ℝ) ^ k).card := by
      intro N
      unfold wordCount
      refine congrArg Finset.card ?_
      ext n
      simp only [Finset.mem_filter, hpred]
    simpa only [hcnt] using hlim
  have hcard_eq : ∀ N : ℕ,
      (((Finset.range N).filter fun n =>
        ∃ m ∈ S, (m : ℝ) / (b : ℝ) ^ k ≤ Int.fract ((b : ℝ) ^ n * α) ∧
          Int.fract ((b : ℝ) ^ n * α) < ((m : ℝ) + 1) / (b : ℝ) ^ k).card : ℝ) / (N : ℝ) =
      ∑ m ∈ S,
        (((Finset.range N).filter fun n =>
          (m : ℝ) / (b : ℝ) ^ k ≤ Int.fract ((b : ℝ) ^ n * α) ∧
            Int.fract ((b : ℝ) ^ n * α) < ((m : ℝ) + 1) / (b : ℝ) ^ k).card : ℝ) / (N : ℝ) := by
    intro N
    rw [← Finset.sum_div, ← Nat.cast_sum]
    congr 2
    have hbiUnion :
        ((Finset.range N).filter fun n =>
          ∃ m ∈ S, (m : ℝ) / (b : ℝ) ^ k ≤ Int.fract ((b : ℝ) ^ n * α) ∧
            Int.fract ((b : ℝ) ^ n * α) < ((m : ℝ) + 1) / (b : ℝ) ^ k) =
        S.biUnion fun m => (Finset.range N).filter fun n =>
          (m : ℝ) / (b : ℝ) ^ k ≤ Int.fract ((b : ℝ) ^ n * α) ∧
            Int.fract ((b : ℝ) ^ n * α) < ((m : ℝ) + 1) / (b : ℝ) ^ k := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨hn, m, hm, h1, h2⟩; exact ⟨m, hm, hn, h1, h2⟩
      · rintro ⟨m, hm, hn, h1, h2⟩; exact ⟨hn, m, hm, h1, h2⟩
    rw [hbiUnion, Finset.card_biUnion]
    intro m₁ _ m₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    rw [Finset.mem_filter] at hn₁ hn₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : ((m₁ : ℝ) + 1) / (b : ℝ) ^ k ≤ (m₂ : ℝ) / (b : ℝ) ^ k :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hbkpos.le
      linarith [hn₁.2.2, hn₂.2.1]
    · have hle : ((m₂ : ℝ) + 1) / (b : ℝ) ^ k ≤ (m₁ : ℝ) / (b : ℝ) ^ k :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hbkpos.le
      linarith [hn₂.2.2, hn₁.2.1]
  simp_rw [hcard_eq]
  have hsum := tendsto_finsetSum S hsingle
  simpa only [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv] using hsum

theorem isBorelNormal_iff_isEquidistributedModOne_pow {b : ℕ} (hb : 2 ≤ b) (α : ℝ) :
    IsBorelNormal b α ↔ Real.IsEquidistributedModOne (fun n : ℕ => (b : ℝ) ^ n * α) := by
  have hbpos : 0 < b := by omega
  rw [isEquidistributedModOne_iff_Ico]
  constructor
  · intro hnorm u v hu huv hv
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hbR : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
    have hpow_top : Tendsto (fun k : ℕ => (b : ℝ) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hbR
    obtain ⟨k₀, hk₀⟩ := (Filter.tendsto_atTop.mp hpow_top (4 / ε + 1)).exists
    set k : ℕ := max k₀ 1
    have hk1 : 1 ≤ k := le_max_right k₀ 1
    have hbk_pos : (0 : ℝ) < (b : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hbpos) k
    have hbk_ge : 4 / ε < (b : ℝ) ^ k := by
      have hmon : (b : ℝ) ^ k₀ ≤ (b : ℝ) ^ k :=
        pow_le_pow_right₀ hbR.le (le_max_left k₀ 1)
      linarith
    set M : ℝ := (b : ℝ) ^ k
    have h2div : 2 / M < ε / 2 := by
      rw [div_lt_div_iff₀ hbk_pos zero_lt_two]
      have := (div_lt_iff₀ hε).mp hbk_ge
      linarith
    set Sin : Finset ℕ :=
      (Finset.range (b ^ k)).filter fun m =>
        u ≤ (m : ℝ) / M ∧ ((m : ℝ) + 1) / M ≤ v
    set Sout : Finset ℕ :=
      (Finset.range (b ^ k)).filter fun m =>
        ⌊u * M⌋₊ ≤ m ∧ m < ⌈v * M⌉₊
    have hSin_card : (v - u) - 2 / M ≤ (Sin.card : ℝ) / M := by
      set lo : ℕ := ⌈u * M⌉₊
      set hi : ℕ := ⌊v * M⌋₊
      rcases le_or_gt lo hi with hle | hgt
      · have hsub : Finset.Ico lo hi ⊆ Sin := by
          intro m hm
          rw [Finset.mem_Ico] at hm
          rw [Finset.mem_filter, Finset.mem_range]
          have hm_hi : m + 1 ≤ hi := Nat.succ_le_of_lt hm.2
          have hhi_le : (hi : ℝ) ≤ v * M := Nat.floor_le (mul_nonneg (by linarith) hbk_pos.le)
          have hhi_bk : hi ≤ b ^ k := by
            have : (hi : ℝ) ≤ (b ^ k : ℕ) := by
              calc (hi : ℝ) ≤ v * M := hhi_le
                _ ≤ 1 * M := by nlinarith
                _ = (b ^ k : ℕ) := by simp [M]
            exact_mod_cast this
          refine ⟨by omega, ?_, ?_⟩
          · rw [le_div_iff₀ hbk_pos]
            exact (Nat.le_ceil (u * M)).trans (Nat.cast_le.mpr hm.1)
          · rw [div_le_iff₀ hbk_pos]
            exact (by exact_mod_cast hm_hi : (m : ℝ) + 1 ≤ (hi : ℝ)).trans hhi_le
        have hcard_ge : hi - lo ≤ Sin.card := by
          simpa only [Nat.card_Ico] using Finset.card_le_card hsub
        have hlo_lt : (lo : ℝ) < u * M + 1 := Nat.ceil_lt_add_one (mul_nonneg hu hbk_pos.le)
        have hhi_gt : v * M - 1 < (hi : ℝ) := by
          linarith [Nat.lt_floor_add_one (v * M)]
        have hsubR : (hi : ℝ) - (lo : ℝ) ≤ (Sin.card : ℝ) := by
          have : ((hi - lo : ℕ) : ℝ) ≤ (Sin.card : ℝ) := Nat.cast_le.mpr hcard_ge
          rwa [Nat.cast_sub hle] at this
        rw [le_div_iff₀ hbk_pos]
        have : ((v - u) - 2 / M) * M = v * M - u * M - 2 := by field_simp [hbk_pos.ne']
        linarith
      · have hlo_lt : (lo : ℝ) < u * M + 1 := Nat.ceil_lt_add_one (mul_nonneg hu hbk_pos.le)
        have hhi_gt : v * M - 1 < (hi : ℝ) := by
          linarith [Nat.lt_floor_add_one (v * M)]
        have hgtR : (hi : ℝ) < (lo : ℝ) := Nat.cast_lt.mpr hgt
        have hneg : (v - u) - 2 / M ≤ 0 := by
          have : ((v - u) - 2 / M) * M ≤ 0 := by
            have h1 : ((v - u) - 2 / M) * M = v * M - u * M - 2 := by field_simp [hbk_pos.ne']
            linarith
          exact nonpos_of_mul_nonpos_left this hbk_pos
        exact hneg.trans (div_nonneg (Nat.cast_nonneg _) hbk_pos.le)
    have hSout_card : (Sout.card : ℝ) / M ≤ (v - u) + 2 / M := by
      set lo : ℕ := ⌊u * M⌋₊
      set hi : ℕ := ⌈v * M⌉₊
      have hsub : Sout ⊆ Finset.Ico lo hi := by
        intro m hm
        rw [Finset.mem_filter] at hm
        exact Finset.mem_Ico.mpr hm.2
      have hcard_le : Sout.card ≤ hi - lo := by
        simpa only [Nat.card_Ico] using Finset.card_le_card hsub
      have hlo_le : (lo : ℝ) ≤ (hi : ℝ) := by
        calc (lo : ℝ) ≤ u * M := Nat.floor_le (mul_nonneg hu hbk_pos.le)
          _ ≤ v * M := by nlinarith
          _ ≤ (hi : ℝ) := Nat.le_ceil (v * M)
      have hlo_leN : lo ≤ hi := Nat.cast_le.mp hlo_le
      have hlo_gt : u * M - 1 < (lo : ℝ) := by linarith [Nat.lt_floor_add_one (u * M)]
      have hhi_lt : (hi : ℝ) < v * M + 1 := Nat.ceil_lt_add_one (mul_nonneg (by linarith) hbk_pos.le)
      have hcardR : (Sout.card : ℝ) ≤ (hi : ℝ) - (lo : ℝ) := by
        have : (Sout.card : ℝ) ≤ ((hi - lo : ℕ) : ℝ) := Nat.cast_le.mpr hcard_le
        rwa [Nat.cast_sub hlo_leN] at this
      rw [div_le_iff₀ hbk_pos]
      have : ((v - u) + 2 / M) * M = v * M - u * M + 2 := by field_simp [hbk_pos.ne']
      linarith
    have hlim_in := tendsto_sum_adic_union hb hk1 hnorm Sin (Finset.filter_subset _ _)
    have hlim_out := tendsto_sum_adic_union hb hk1 hnorm Sout (Finset.filter_subset _ _)
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hlim_in (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hlim_out (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun N hN => ?_⟩
    have h1 := hN₁ N (le_of_max_le_left hN)
    have h2 := hN₂ N (le_of_max_le_right hN)
    rw [Real.dist_eq, abs_lt] at h1 h2
    have hle_in :
        (((Finset.range N).filter fun n =>
          ∃ m ∈ Sin, (m : ℝ) / M ≤ Int.fract ((b : ℝ) ^ n * α) ∧
            Int.fract ((b : ℝ) ^ n * α) < ((m : ℝ) + 1) / M).card : ℝ) / (N : ℝ) ≤
        (((Finset.range N).filter fun n =>
          u ≤ Int.fract ((b : ℝ) ^ n * α) ∧ Int.fract ((b : ℝ) ^ n * α) < v).card : ℝ) / (N : ℝ) := by
      refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun n hn => ?_))
        (Nat.cast_nonneg _)
      rw [Finset.mem_filter] at hn ⊢
      rcases hn with ⟨hnR, m, hm, hmlo, hmhi⟩
      rw [Finset.mem_filter] at hm
      exact ⟨hnR, hm.2.1.trans hmlo, hmhi.trans_le hm.2.2⟩
    have hle_out :
        (((Finset.range N).filter fun n =>
          u ≤ Int.fract ((b : ℝ) ^ n * α) ∧ Int.fract ((b : ℝ) ^ n * α) < v).card : ℝ) / (N : ℝ) ≤
        (((Finset.range N).filter fun n =>
          ∃ m ∈ Sout, (m : ℝ) / M ≤ Int.fract ((b : ℝ) ^ n * α) ∧
            Int.fract ((b : ℝ) ^ n * α) < ((m : ℝ) + 1) / M).card : ℝ) / (N : ℝ) := by
      refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun n hn => ?_))
        (Nat.cast_nonneg _)
      rw [Finset.mem_filter] at hn ⊢
      rcases hn with ⟨hnR, hulo, hvhi⟩
      set x : ℝ := Int.fract ((b : ℝ) ^ n * α)
      set m : ℕ := ⌊x * M⌋₊
      have hx0 : 0 ≤ x := Int.fract_nonneg _
      have hx1 : x < 1 := Int.fract_lt_one _
      have hm_lt_bk : m < b ^ k := by
        rw [Nat.floor_lt (mul_nonneg hx0 hbk_pos.le)]
        have : x * M < M := by nlinarith
        simpa [M] using this
      have hm_mem : m ∈ Sout := by
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨hm_lt_bk, Nat.floor_mono (by nlinarith), ?_⟩
        have hltR : (m : ℝ) < (⌈v * M⌉₊ : ℝ) := by
          calc (m : ℝ) ≤ x * M := Nat.floor_le (mul_nonneg hx0 hbk_pos.le)
            _ < v * M := mul_lt_mul_of_pos_right hvhi hbk_pos
            _ ≤ (⌈v * M⌉₊ : ℝ) := Nat.le_ceil (v * M)
        exact Nat.cast_lt.mp hltR
      refine ⟨hnR, m, hm_mem, ?_, ?_⟩
      · rw [div_le_iff₀ hbk_pos]
        exact Nat.floor_le (mul_nonneg hx0 hbk_pos.le)
      · rw [lt_div_iff₀ hbk_pos]
        exact Nat.lt_floor_add_one (x * M)
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  · intro heq
    refine ⟨hb, fun k _ w => ?_⟩
    have hbkpos : (0 : ℝ) < (b : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hbpos) k
    set u : ℝ := (wordVal b w : ℝ) / (b : ℝ) ^ k
    set v : ℝ := ((wordVal b w : ℝ) + 1) / (b : ℝ) ^ k
    have hu : 0 ≤ u := div_nonneg (Nat.cast_nonneg _) hbkpos.le
    have huv : u < v := div_lt_div_of_pos_right (by linarith) hbkpos
    have hv : v ≤ 1 := by
      rw [div_le_one hbkpos]
      exact_mod_cast Nat.succ_le_of_lt (wordVal_lt b w)
    have hvsub : v - u = ((b : ℝ) ^ k)⁻¹ := by
      dsimp only [u, v]
      field_simp [hbkpos.ne']
      ring
    have hlim := heq u v hu huv hv
    rw [hvsub] at hlim
    have hcnt : ∀ N : ℕ,
        wordCount b α w N =
          ((Finset.range N).filter fun n =>
            u ≤ Int.fract ((b : ℝ) ^ n * α) ∧ Int.fract ((b : ℝ) ^ n * α) < v).card := by
      intro N
      unfold wordCount
      refine congrArg Finset.card ?_
      ext n
      simp only [Finset.mem_filter, wordMatches_iff_fract_mem_Ico hbpos α w n, u, v]
    simpa only [hcnt] using hlim

theorem isBorelNormal_of_pow {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) {α : ℝ}
    (h : IsBorelNormal (b ^ m) α) : IsBorelNormal b α := by
  have hbm : 2 ≤ b ^ m := by
    calc 2 ≤ b := hb
      _ = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ m := Nat.pow_le_pow_right (by omega) hm
  have heq_bm : Real.IsEquidistributedModOne (fun k : ℕ => ((b ^ m : ℕ) : ℝ) ^ k * α) :=
    (isBorelNormal_iff_isEquidistributedModOne_pow hbm α).mp h
  rw [isBorelNormal_iff_isEquidistributedModOne_pow hb α]
  refine Real.isEquidistributedModOne_of_arithProg hm fun r _ => ?_
  have hbr_ne : ((b ^ r : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast pow_ne_zero r (by omega : b ≠ 0)
  have hr := heq_bm.int_mul hbr_ne
  have hseq :
      (fun k : ℕ => (((b ^ r : ℕ) : ℤ) : ℝ) * (((b ^ m : ℕ) : ℝ) ^ k * α)) =
        fun k : ℕ => (b : ℝ) ^ (m * k + r) * α := by
    funext k
    push_cast
    rw [pow_add, pow_mul]
    ring
  rwa [hseq] at hr

theorem isWellDistributedModOne_intPoly_mul_irrational {α : ℝ} (hα : Irrational α)
    (P : Polynomial ℤ) (hP : 1 ≤ P.natDegree) :
    Real.IsWellDistributedModOne (fun n : ℕ => ((P.eval (n : ℤ) : ℤ) : ℝ) * α) := by
  let Q : Polynomial ℝ := P.map (Int.castRingHom ℝ) * Polynomial.C α
  have heval : (fun n : ℕ => ((P.eval (n : ℤ) : ℤ) : ℝ) * α) = fun n : ℕ => Q.eval (n : ℝ) := by
    funext n
    dsimp only [Q]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map]
    congr 1
    have hhom := Polynomial.hom_eval₂ P (RingHom.id ℤ) (Int.castRingHom ℝ) (n : ℤ)
    rw [RingHom.comp_id, Polynomial.eval₂_id] at hhom
    simpa only [Int.coe_castRingHom, Int.cast_natCast] using hhom
  rw [heval, Real.isWellDistributedModOne_polynomial_eval_iff]
  refine ⟨P.natDegree, hP, ?_⟩
  have hPne : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hP
    omega
  have hlc : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPne
  have hcoeff : Q.coeff P.natDegree = ((P.coeff P.natDegree : ℤ) : ℝ) * α := by
    simp [Q, Polynomial.coeff_mul_C, Polynomial.coeff_map]
  rw [hcoeff]
  exact hα.intCast_mul hlc

theorem isWellDistributedModOne_intPoly_mul_pi (P : Polynomial ℤ) (hP : 1 ≤ P.natDegree) :
    Real.IsWellDistributedModOne (fun n : ℕ => ((P.eval (n : ℤ) : ℤ) : ℝ) * Real.pi) :=
  isWellDistributedModOne_intPoly_mul_irrational irrational_pi P hP

theorem isEquidistributedModOne_intPoly_mul_pi (P : Polynomial ℤ) (hP : 1 ≤ P.natDegree) :
    Real.IsEquidistributedModOne (fun n : ℕ => ((P.eval (n : ℤ) : ℤ) : ℝ) * Real.pi) :=
  (isWellDistributedModOne_intPoly_mul_pi P hP).isEquidistributedModOne

theorem isEquidistributedModOne_nat_mul_pi :
    Real.IsEquidistributedModOne (fun n : ℕ => (n : ℝ) * Real.pi) :=
  (Real.isEquidistributedModOne_nat_mul_iff Real.pi).mpr irrational_pi

def HasEffectiveIrrationalityBound (α M C : ℝ) : Prop :=
  0 < C ∧ 2 ≤ M ∧
    ∀ (p : ℤ) (q : ℕ), 0 < q → C / (q : ℝ) ^ M ≤ |α - (p : ℝ) / (q : ℝ)|

theorem HasEffectiveIrrationalityBound.irrational {α M C : ℝ}
    (h : HasEffectiveIrrationalityBound α M C) : Irrational α := by
  rintro ⟨r, rfl⟩
  have hbound := h.2.2 r.num r.den r.pos
  have hreq : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by exact_mod_cast (Rat.num_div_den r).symm
  rw [hreq, sub_self, abs_zero] at hbound
  have hpos : 0 < C / (r.den : ℝ) ^ M :=
    div_pos h.1 (Real.rpow_pos_of_pos (Nat.cast_pos.mpr r.pos) M)
  linarith

theorem HasEffectiveIrrationalityBound.distInt_nat_mul_ge {α M C : ℝ}
    (h : HasEffectiveIrrationalityBound α M C) {q : ℕ} (hq : 1 ≤ q) :
    C / (q : ℝ) ^ (M - 1) ≤ Real.distInt ((q : ℝ) * α) := by
  have hqpos : 0 < q := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hqpos
  obtain ⟨p, hp⟩ := Real.exists_int_distInt_eq ((q : ℝ) * α)
  rw [hp]
  have hfactor : |(q : ℝ) * α - (p : ℝ)| = (q : ℝ) * |α - (p : ℝ) / (q : ℝ)| := by
    rw [show (q : ℝ) * α - (p : ℝ) = (q : ℝ) * (α - (p : ℝ) / (q : ℝ)) by field_simp [hqR.ne'],
      abs_mul, abs_of_pos hqR]
  rw [hfactor]
  have hbound := h.2.2 p q hqpos
  have hpow : (q : ℝ) ^ M = (q : ℝ) ^ (M - 1) * (q : ℝ) := by
    rw [← Real.rpow_add_one hqR.ne', sub_add_cancel]
  calc
    C / (q : ℝ) ^ (M - 1) = (q : ℝ) * (C / (q : ℝ) ^ M) := by
      rw [hpow]
      field_simp [hqR.ne', (Real.rpow_pos_of_pos hqR (M - 1)).ne']
    _ ≤ (q : ℝ) * |α - (p : ℝ) / (q : ℝ)| := mul_le_mul_of_nonneg_left hbound hqR.le

theorem norm_weylSum_nat_mul_le_of_irrationalityBound {α M C : ℝ}
    (hα : HasEffectiveIrrationalityBound α M C) {h : ℕ} (hh : 1 ≤ h) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, CircleMethod.stdExp ((h : ℝ) * ((n : ℝ) * α))‖ ≤
      (h : ℝ) ^ (M - 1) / (2 * C) := by
  set θ : ℝ := (h : ℝ) * α
  have hdist_ge : C / (h : ℝ) ^ (M - 1) ≤ Real.distInt θ := hα.distInt_nat_mul_ge hh
  have hhR : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdist_pos : 0 < Real.distInt θ :=
    lt_of_lt_of_le (div_pos hα.1 (Real.rpow_pos_of_pos hhR (M - 1))) hdist_ge
  have h4 := CircleMethod.four_mul_distInt_le_norm_stdExp_sub_one θ
  have hne1 : CircleMethod.stdExp θ ≠ 1 := fun he => by
    rw [he, sub_self, norm_zero] at h4
    linarith
  have hgeom :
      ∑ n ∈ Finset.range N, CircleMethod.stdExp ((h : ℝ) * ((n : ℝ) * α)) =
        ∑ n ∈ Finset.range N, CircleMethod.stdExp θ ^ n := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← CircleMethod.stdExp_nat_mul]
    congr 1
    dsimp only [θ]
    ring
  rw [hgeom, geom_sum_eq hne1, norm_div]
  have hnum : ‖CircleMethod.stdExp θ ^ N - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by norm_num [norm_pow, CircleMethod.norm_stdExp])
  have hstep1 : ‖CircleMethod.stdExp θ ^ N - 1‖ / ‖CircleMethod.stdExp θ - 1‖ ≤
      (2 * Real.distInt θ)⁻¹ :=
    (div_le_div₀ zero_le_two hnum (by positivity) h4).trans_eq (by field_simp; ring)
  refine hstep1.trans ?_
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  have hCpos : 0 < C := hα.1
  have hpowpos : 0 < (h : ℝ) ^ (M - 1) := Real.rpow_pos_of_pos hhR (M - 1)
  have hmul : C ≤ Real.distInt θ * (h : ℝ) ^ (M - 1) := (div_le_iff₀ hpowpos).mp hdist_ge
  have : ((h : ℝ) ^ (M - 1) / (2 * C)) * (2 * Real.distInt θ) =
      (Real.distInt θ * (h : ℝ) ^ (M - 1)) / C := by
    field_simp [hCpos.ne']
  rw [this, one_le_div hCpos]
  exact hmul

theorem norm_weylAvg_nat_mul_le_of_irrationalityBound {α M C : ℝ}
    (hα : HasEffectiveIrrationalityBound α M C) {h N : ℕ} (hh : 1 ≤ h) (hN : 1 ≤ N) :
    ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, CircleMethod.stdExp ((h : ℝ) * ((n : ℝ) * α))‖ ≤
      (h : ℝ) ^ (M - 1) / (2 * C * (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc
    (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.range N, CircleMethod.stdExp ((h : ℝ) * ((n : ℝ) * α))‖
        ≤ (N : ℝ)⁻¹ * ((h : ℝ) ^ (M - 1) / (2 * C)) :=
      mul_le_mul_of_nonneg_left (norm_weylSum_nat_mul_le_of_irrationalityBound hα hh N) (by positivity)
    _ = (h : ℝ) ^ (M - 1) / (2 * C * (N : ℝ)) := by ring

theorem norm_weylSum_nat_mul_pi_le_of_irrationalityBound {M C : ℝ}
    (hpi : HasEffectiveIrrationalityBound Real.pi M C) {h : ℕ} (hh : 1 ≤ h) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, CircleMethod.stdExp ((h : ℝ) * ((n : ℝ) * Real.pi))‖ ≤
      (h : ℝ) ^ (M - 1) / (2 * C) :=
  norm_weylSum_nat_mul_le_of_irrationalityBound hpi hh N

noncomputable def intervalDiscrepancy (s : ℕ → ℝ) (a b : ℝ) (N : ℕ) : ℝ :=
  |(((Finset.range N).filter fun n => a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ b).card : ℝ) /
      (N : ℝ) - (b - a)|

private noncomputable def trapFn (c r δ x : ℝ) : ℝ :=
  max 0 (min 1 ((r + δ - Real.distInt (x - c)) / δ))

private lemma continuous_trapFn (c r δ : ℝ) : Continuous (trapFn c r δ) := by
  unfold trapFn; fun_prop

private lemma periodic_trapFn (c r δ : ℝ) : Function.Periodic (trapFn c r δ) 1 := by
  intro x
  simp only [trapFn, show x + 1 - c = (x - c) + ((1 : ℤ) : ℝ) by push_cast; ring,
    Real.distInt_add_intCast]

private lemma trapFn_nonneg (c r δ x : ℝ) : 0 ≤ trapFn c r δ x :=
  le_max_left 0 _

private lemma trapFn_le_one (c r δ x : ℝ) : trapFn c r δ x ≤ 1 :=
  max_le zero_le_one (min_le_left 1 _)

private noncomputable def liftTrap (c r δ : ℝ) : C(UnitAddCircle, ℂ) :=
  ⟨fun z => ((periodic_trapFn c r δ).lift z : ℂ),
    Complex.continuous_ofReal.comp (continuous_coinduced_dom.mpr (continuous_trapFn c r δ))⟩

@[simp] private lemma liftTrap_coe (c r δ x : ℝ) :
    liftTrap c r δ (x : UnitAddCircle) = (trapFn c r δ x : ℂ) := rfl

private lemma distInt_eq_abs_of_le_half {y : ℝ} (hy : |y| ≤ 1 / 2) :
    Real.distInt y = |y| := by
  refine le_antisymm (Real.distInt_le_abs y) ?_
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq y
  rw [hm]
  rcases eq_or_ne m 0 with rfl | hne
  · simp
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      have hya := abs_le.mp hy
      have : |y - (m : ℝ)| = y - (m : ℝ) := abs_of_nonneg (by linarith)
      rw [this]; linarith
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      have hya := abs_le.mp hy
      have : |y - (m : ℝ)| = (m : ℝ) - y := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
      rw [this]; linarith

private lemma trapFn_zero_symm (r δ y : ℝ) : trapFn 0 r δ (-y) = trapFn 0 r δ y := by
  simp only [trapFn, sub_zero, Real.distInt_neg]

private lemma trapFn_zero_on_Icc_left {r δ u : ℝ} (hδ : 0 < δ) (hu0 : 0 ≤ u) (hur : u ≤ r)
    (hrδ : r + δ ≤ 1 / 2) : trapFn 0 r δ u = 1 := by
  have hd : Real.distInt (u - 0) = u := by
    rw [sub_zero, distInt_eq_abs_of_le_half (by rw [abs_of_nonneg hu0]; linarith), abs_of_nonneg hu0]
  unfold trapFn
  rw [hd, min_eq_left (by rw [le_div_iff₀ hδ]; linarith)]
  exact max_eq_right zero_le_one

private lemma trapFn_zero_on_Icc_mid {r δ u : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ)
    (hru : r ≤ u) (hu : u ≤ r + δ) (hrδ : r + δ ≤ 1 / 2) :
    trapFn 0 r δ u = (r + δ - u) / δ := by
  have hu0 : 0 ≤ u := by linarith
  have hd : Real.distInt (u - 0) = u := by
    rw [sub_zero, distInt_eq_abs_of_le_half (by rw [abs_of_nonneg hu0]; linarith), abs_of_nonneg hu0]
  unfold trapFn
  rw [hd, min_eq_right (by rw [div_le_one hδ]; linarith),
    max_eq_right (div_nonneg (by linarith) hδ.le)]

private lemma trapFn_zero_on_Icc_right {r δ u : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ)
    (hu : r + δ ≤ u) (hu1 : u ≤ 1 / 2) : trapFn 0 r δ u = 0 := by
  have hu0 : 0 ≤ u := by linarith
  have hd : Real.distInt (u - 0) = u := by
    rw [sub_zero, distInt_eq_abs_of_le_half (by rw [abs_of_nonneg hu0]; linarith), abs_of_nonneg hu0]
  unfold trapFn
  rw [hd]
  exact max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le))

private lemma fourier_unit_coe (k : ℤ) (x : ℝ) :
    @AddCircle.fourier (1 : ℝ) k (x : UnitAddCircle) = CircleMethod.stdExp ((k : ℝ) * x) := by
  rw [AddCircle.fourier_coe_apply, CircleMethod.stdExp_def]
  congr 1; push_cast; ring

private lemma stdExp_add_stdExp_neg (t : ℝ) :
    CircleMethod.stdExp t + CircleMethod.stdExp (-t) = ((2 * Real.cos (2 * Real.pi * t) : ℝ) : ℂ) := by
  rw [CircleMethod.stdExp_def, CircleMethod.stdExp_def, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_cos, Complex.cos]
  have h1 : (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : (2 * (Real.pi : ℂ) * Complex.I * ((-t : ℝ) : ℂ)) = (-((2 * Real.pi * t : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [h1, h2]
  ring

private lemma fourierCoeff_liftTrap_eq (c r δ : ℝ) (k : ℤ) :
    AddCircle.fourierCoeff (liftTrap c r δ) k =
      CircleMethod.stdExp (-(k : ℝ) * c) *
        ((2 * ∫ u in (0 : ℝ)..(1 / 2 : ℝ), Real.cos (2 * Real.pi * (k : ℝ) * u) * trapFn 0 r δ u : ℝ) : ℂ) := by
  rw [AddCircle.fourierCoeff_eq_intervalIntegral (liftTrap c r δ) k (c - 1 / 2)]
  simp only [div_one, one_smul, show c - 1 / 2 + 1 = c + 1 / 2 by ring]
  have hshift :
      (∫ x in (c - 1 / 2)..(c + 1 / 2), @AddCircle.fourier (1 : ℝ) (-k) x • liftTrap c r δ x) =
        ∫ y in (-(1 / 2) : ℝ)..(1 / 2 : ℝ),
          CircleMethod.stdExp (-(k : ℝ) * (y + c)) * (trapFn 0 r δ y : ℂ) := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun x : ℝ => @AddCircle.fourier (1 : ℝ) (-k) x • liftTrap c r δ x) c
      (a := -(1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    have ha : -(1 / 2 : ℝ) + c = c - 1 / 2 := by ring
    have hb : (1 / 2 : ℝ) + c = c + 1 / 2 := by ring
    rw [ha, hb] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [smul_eq_mul, fourier_unit_coe, liftTrap_coe, Int.cast_neg]
    congr 2
    simp only [trapFn, add_sub_cancel_right, sub_zero]
  rw [hshift]
  have hpull :
      (∫ y in (-(1 / 2) : ℝ)..(1 / 2 : ℝ),
        CircleMethod.stdExp (-(k : ℝ) * (y + c)) * (trapFn 0 r δ y : ℂ)) =
      CircleMethod.stdExp (-(k : ℝ) * c) *
        ∫ y in (-(1 / 2) : ℝ)..(1 / 2 : ℝ),
          CircleMethod.stdExp (-(k : ℝ) * y) * (trapFn 0 r δ y : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    rw [show -(k : ℝ) * (y + c) = -(k : ℝ) * c + -(k : ℝ) * y by ring, CircleMethod.stdExp_add,
      mul_assoc]
  rw [hpull]
  apply congrArg (CircleMethod.stdExp (-(k : ℝ) * c) * ·)
  have hcont : Continuous (fun y : ℝ => CircleMethod.stdExp (-(k : ℝ) * y) * (trapFn 0 r δ y : ℂ)) := by
    have h1 : Continuous (fun y : ℝ => CircleMethod.stdExp (-(k : ℝ) * y)) :=
      CircleMethod.continuous_stdExp.comp (continuous_const.mul continuous_id)
    have h2 : Continuous (fun y : ℝ => (trapFn 0 r δ y : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_trapFn 0 r δ)
    exact h1.mul h2
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-(1 / 2)) 0) (hcont.intervalIntegrable 0 (1 / 2))]
  have hneg :
      (∫ y in (-(1 / 2) : ℝ)..(0 : ℝ),
        CircleMethod.stdExp (-(k : ℝ) * y) * (trapFn 0 r δ y : ℂ)) =
      ∫ u in (0 : ℝ)..(1 / 2 : ℝ),
        CircleMethod.stdExp ((k : ℝ) * u) * (trapFn 0 r δ u : ℂ) := by
    have := intervalIntegral.integral_comp_neg
      (fun y : ℝ => CircleMethod.stdExp (-(k : ℝ) * y) * (trapFn 0 r δ y : ℂ))
      (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
    simp only [neg_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [trapFn_zero_symm, neg_mul_neg]
  rw [hneg]
  have hcont_pos : Continuous (fun u : ℝ => CircleMethod.stdExp ((k : ℝ) * u) * (trapFn 0 r δ u : ℂ)) :=
    (CircleMethod.continuous_stdExp.comp (continuous_const.mul continuous_id)).mul
      (Complex.continuous_ofReal.comp (continuous_trapFn 0 r δ))
  rw [← intervalIntegral.integral_add (hcont_pos.intervalIntegrable 0 (1 / 2))
    (hcont.intervalIntegrable 0 (1 / 2))]
  have hsimp :
      (∫ u in (0 : ℝ)..(1 / 2 : ℝ),
        (CircleMethod.stdExp ((k : ℝ) * u) * (trapFn 0 r δ u : ℂ) +
          CircleMethod.stdExp (-(k : ℝ) * u) * (trapFn 0 r δ u : ℂ))) =
      ∫ u in (0 : ℝ)..(1 / 2 : ℝ),
        ((2 * (Real.cos (2 * Real.pi * (k : ℝ) * u) * trapFn 0 r δ u) : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [← add_mul, show -(k : ℝ) * u = -((k : ℝ) * u) by ring, stdExp_add_stdExp_neg, ← mul_assoc]
    push_cast
    ring
  rw [hsimp, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]

private lemma fourierCoeff_liftTrap_zero {c r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ)
    (hrδ : r + δ ≤ 1 / 2) :
    AddCircle.fourierCoeff (liftTrap c r δ) 0 = ((2 * r + δ : ℝ) : ℂ) := by
  rw [fourierCoeff_liftTrap_eq]
  simp only [Int.cast_zero, neg_zero, zero_mul, CircleMethod.stdExp_zero, one_mul, mul_zero,
    Real.cos_zero, one_mul]
  have hcont : Continuous (trapFn 0 r δ) := continuous_trapFn 0 r δ
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (r + δ)) (hcont.intervalIntegrable (r + δ) (1 / 2)),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 r) (hcont.intervalIntegrable r (r + δ))]
  have hI1 : ∫ u in (0 : ℝ)..r, trapFn 0 r δ u = r := by
    refine (intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) ?_).trans (by simp)
    rw [Set.uIcc_of_le hr]
    intro u hu
    exact trapFn_zero_on_Icc_left hδ hu.1 hu.2 hrδ
  have hI2 : ∫ u in r..(r + δ), trapFn 0 r δ u = δ / 2 := by
    have hcongr : ∫ u in r..(r + δ), trapFn 0 r δ u =
        ∫ u in r..(r + δ), ((r + δ - u) / δ) := by
      refine intervalIntegral.integral_congr ?_
      rw [Set.uIcc_of_le (by linarith)]
      intro u hu
      exact trapFn_zero_on_Icc_mid hr hδ hu.1 hu.2 hrδ
    rw [hcongr]
    let F : ℝ → ℝ := fun u => -(r + δ - u) ^ 2 / (2 * δ)
    have hderiv : ∀ u ∈ Set.uIcc r (r + δ), HasDerivAt F ((r + δ - u) / δ) u := by
      intro u _
      have h1 : HasDerivAt (fun x : ℝ => r + δ - x) (-1) u := by
        simpa using (hasDerivAt_id' u).const_sub (r + δ)
      have h2 := h1.pow 2
      have h3 := (h2.neg).div_const (2 * δ)
      refine h3.congr_deriv ?_
      field_simp [hδ.ne']
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun u : ℝ => (r + δ - u) / δ).intervalIntegrable r (r + δ))]
    dsimp only [F]
    field_simp [hδ.ne']
    ring
  have hI3 : ∫ u in (r + δ)..(1 / 2 : ℝ), trapFn 0 r δ u = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_).trans (by simp)
    rw [Set.uIcc_of_le hrδ]
    intro u hu
    exact trapFn_zero_on_Icc_right hr hδ hu.1 hu.2
  rw [hI1, hI2, hI3]
  congr 1
  ring

private lemma fourierCoeff_liftTrap_ne_zero {c r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ)
    (hrδ : r + δ ≤ 1 / 2) {k : ℤ} (hk : k ≠ 0) :
    AddCircle.fourierCoeff (liftTrap c r δ) k =
      CircleMethod.stdExp (-(k : ℝ) * c) *
        ((2 * (Real.cos (2 * Real.pi * (k : ℝ) * r) -
          Real.cos (2 * Real.pi * (k : ℝ) * (r + δ))) /
          (δ * (2 * Real.pi * (k : ℝ)) ^ 2) : ℝ) : ℂ) := by
  rw [fourierCoeff_liftTrap_eq]
  congr 1
  set ω : ℝ := 2 * Real.pi * (k : ℝ)
  have hω : ω ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hk)
  have hcont : Continuous (fun u : ℝ => Real.cos (ω * u) * trapFn 0 r δ u) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul (continuous_trapFn 0 r δ)
  have hsplit :
      ∫ u in (0 : ℝ)..(1 / 2 : ℝ), Real.cos (ω * u) * trapFn 0 r δ u =
        (∫ u in (0 : ℝ)..r, Real.cos (ω * u) * trapFn 0 r δ u) +
        (∫ u in r..(r + δ), Real.cos (ω * u) * trapFn 0 r δ u) +
        (∫ u in (r + δ)..(1 / 2 : ℝ), Real.cos (ω * u) * trapFn 0 r δ u) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 (r + δ)) (hcont.intervalIntegrable (r + δ) (1 / 2)),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 r) (hcont.intervalIntegrable r (r + δ))]
  have hI1 : ∫ u in (0 : ℝ)..r, Real.cos (ω * u) * trapFn 0 r δ u = Real.sin (ω * r) / ω := by
    have hcongr : ∫ u in (0 : ℝ)..r, Real.cos (ω * u) * trapFn 0 r δ u =
        ∫ u in (0 : ℝ)..r, Real.cos (ω * u) := by
      refine intervalIntegral.integral_congr ?_
      rw [Set.uIcc_of_le hr]
      intro u hu
      dsimp only
      rw [trapFn_zero_on_Icc_left hδ hu.1 hu.2 hrδ, mul_one]
    rw [hcongr]
    let F₁ : ℝ → ℝ := fun u => Real.sin (ω * u) / ω
    have hderiv₁ : ∀ u ∈ Set.uIcc (0 : ℝ) r, HasDerivAt F₁ (Real.cos (ω * u)) u := by
      intro u _
      have hlin : HasDerivAt (fun x : ℝ => ω * x) ω u := by
        simpa using (hasDerivAt_id' u).const_mul ω
      have hsin := (Real.hasDerivAt_sin (ω * u)).comp u hlin
      refine (hsin.div_const ω).congr_deriv ?_
      field_simp [hω]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv₁
      ((by fun_prop : Continuous fun x : ℝ => Real.cos (ω * x)).intervalIntegrable 0 r)]
    simp [F₁]
  have hI2 : ∫ u in r..(r + δ), Real.cos (ω * u) * trapFn 0 r δ u =
      -Real.sin (ω * r) / ω + (Real.cos (ω * r) - Real.cos (ω * (r + δ))) / (δ * ω ^ 2) := by
    have hcongr : ∫ u in r..(r + δ), Real.cos (ω * u) * trapFn 0 r δ u =
        ∫ u in r..(r + δ), Real.cos (ω * u) * ((r + δ - u) / δ) := by
      refine intervalIntegral.integral_congr ?_
      rw [Set.uIcc_of_le (by linarith)]
      intro u hu
      dsimp only
      rw [trapFn_zero_on_Icc_mid hr hδ hu.1 hu.2 hrδ]
    rw [hcongr]
    let F₂ : ℝ → ℝ := fun u =>
      ((r + δ - u) / δ) * (Real.sin (ω * u) / ω) - Real.cos (ω * u) / (δ * ω ^ 2)
    have hderiv₂ : ∀ u ∈ Set.uIcc r (r + δ),
        HasDerivAt F₂ (Real.cos (ω * u) * ((r + δ - u) / δ)) u := by
      intro u _
      have hlin1 : HasDerivAt (fun x : ℝ => (r + δ - x) / δ) (-1 / δ) u := by
        have := ((hasDerivAt_id' u).const_sub (r + δ)).div_const δ
        simpa using this
      have hlinω : HasDerivAt (fun x : ℝ => ω * x) ω u := by
        simpa using (hasDerivAt_id' u).const_mul ω
      have hsin : HasDerivAt (fun x : ℝ => Real.sin (ω * x) / ω) (Real.cos (ω * u)) u := by
        refine (((Real.hasDerivAt_sin (ω * u)).comp u hlinω).div_const ω).congr_deriv ?_
        field_simp [hω]
      have hcos : HasDerivAt (fun x : ℝ => Real.cos (ω * x) / (δ * ω ^ 2))
          (-(Real.sin (ω * u) * ω) / (δ * ω ^ 2)) u := by
        have := ((Real.hasDerivAt_cos (ω * u)).comp u hlinω).div_const (δ * ω ^ 2)
        refine this.congr_deriv ?_
        ring
      have htot := (hlin1.mul hsin).sub hcos
      refine htot.congr_deriv ?_
      field_simp [hδ.ne', hω]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv₂
      ((by fun_prop : Continuous fun u : ℝ => Real.cos (ω * u) * ((r + δ - u) / δ)).intervalIntegrable r (r + δ))]
    dsimp only [F₂]
    field_simp [hδ.ne', hω]
    ring
  have hI3 : ∫ u in (r + δ)..(1 / 2 : ℝ), Real.cos (ω * u) * trapFn 0 r δ u = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_).trans (by simp)
    rw [Set.uIcc_of_le hrδ]
    intro u hu
    dsimp only
    rw [trapFn_zero_on_Icc_right hr hδ hu.1 hu.2, mul_zero]
  rw [hsplit, hI1, hI2, hI3]
  congr 1
  field_simp [hδ.ne', hω]
  ring

private lemma norm_fourierCoeff_liftTrap_le_inv {c r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ)
    (hrδ : r + δ ≤ 1 / 2) {k : ℤ} (hk : k ≠ 0) :
    ‖AddCircle.fourierCoeff (liftTrap c r δ) k‖ ≤ 1 / (Real.pi * (k.natAbs : ℝ)) := by
  rw [fourierCoeff_liftTrap_ne_zero hr hδ hrδ hk, norm_mul, CircleMethod.norm_stdExp, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_div]
  have hkpos : (0 : ℝ) < (k.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hk)
  have habsk : |(k : ℝ)| = (k.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hcos : |Real.cos (2 * Real.pi * (k : ℝ) * r) - Real.cos (2 * Real.pi * (k : ℝ) * (r + δ))| ≤
      2 * Real.pi * (k.natAbs : ℝ) * δ := by
    refine (Real.abs_cos_sub_cos_le _ _).trans_eq ?_
    rw [show 2 * Real.pi * (k : ℝ) * r - 2 * Real.pi * (k : ℝ) * (r + δ) =
        -(2 * Real.pi * (k : ℝ) * δ) by ring,
      abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos,
      abs_of_pos hδ, habsk]
  have hden : |δ * (2 * Real.pi * (k : ℝ)) ^ 2| = 4 * Real.pi ^ 2 * (k.natAbs : ℝ) ^ 2 * δ := by
    rw [abs_of_pos (mul_pos hδ (sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
      (Int.cast_ne_zero.mpr hk))))]
    have hsq : ((k : ℝ)) ^ 2 = (k.natAbs : ℝ) ^ 2 := by
      rw [← sq_abs, habsk]
    calc δ * (2 * Real.pi * (k : ℝ)) ^ 2 = 4 * Real.pi ^ 2 * ((k : ℝ)) ^ 2 * δ := by ring
      _ = 4 * Real.pi ^ 2 * (k.natAbs : ℝ) ^ 2 * δ := by rw [hsq]
  rw [hden, abs_mul, abs_of_pos two_pos]
  calc
    2 * |Real.cos (2 * Real.pi * (k : ℝ) * r) - Real.cos (2 * Real.pi * (k : ℝ) * (r + δ))| /
        (4 * Real.pi ^ 2 * (k.natAbs : ℝ) ^ 2 * δ)
        ≤ 2 * (2 * Real.pi * (k.natAbs : ℝ) * δ) /
            (4 * Real.pi ^ 2 * (k.natAbs : ℝ) ^ 2 * δ) := by gcongr
    _ = 1 / (Real.pi * (k.natAbs : ℝ)) := by
        field_simp [Real.pi_ne_zero, hkpos.ne', hδ.ne']
        ring

private lemma norm_fourierCoeff_liftTrap_le_inv_sq {c r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ)
    (hrδ : r + δ ≤ 1 / 2) {k : ℤ} (hk : k ≠ 0) :
    ‖AddCircle.fourierCoeff (liftTrap c r δ) k‖ ≤ 1 / (Real.pi ^ 2 * (k.natAbs : ℝ) ^ 2 * δ) := by
  rw [fourierCoeff_liftTrap_ne_zero hr hδ hrδ hk, norm_mul, CircleMethod.norm_stdExp, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_div]
  have hkpos : (0 : ℝ) < (k.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hk)
  have habsk : |(k : ℝ)| = (k.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hcos : |Real.cos (2 * Real.pi * (k : ℝ) * r) - Real.cos (2 * Real.pi * (k : ℝ) * (r + δ))| ≤ 2 := by
    calc
      |Real.cos (2 * Real.pi * (k : ℝ) * r) - Real.cos (2 * Real.pi * (k : ℝ) * (r + δ))|
          ≤ |Real.cos (2 * Real.pi * (k : ℝ) * r)| + |Real.cos (2 * Real.pi * (k : ℝ) * (r + δ))| :=
        abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
      _ = 2 := by norm_num
  have hden : |δ * (2 * Real.pi * (k : ℝ)) ^ 2| = 4 * Real.pi ^ 2 * (k.natAbs : ℝ) ^ 2 * δ := by
    rw [abs_of_pos (mul_pos hδ (sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
      (Int.cast_ne_zero.mpr hk))))]
    have hsq : ((k : ℝ)) ^ 2 = (k.natAbs : ℝ) ^ 2 := by
      rw [← sq_abs, habsk]
    calc δ * (2 * Real.pi * (k : ℝ)) ^ 2 = 4 * Real.pi ^ 2 * ((k : ℝ)) ^ 2 * δ := by ring
      _ = 4 * Real.pi ^ 2 * (k.natAbs : ℝ) ^ 2 * δ := by rw [hsq]
  rw [hden, abs_mul, abs_of_pos two_pos]
  calc
    2 * |Real.cos (2 * Real.pi * (k : ℝ) * r) - Real.cos (2 * Real.pi * (k : ℝ) * (r + δ))| /
        (4 * Real.pi ^ 2 * (k.natAbs : ℝ) ^ 2 * δ)
        ≤ 2 * 2 / (4 * Real.pi ^ 2 * (k.natAbs : ℝ) ^ 2 * δ) := by gcongr
    _ = 1 / (Real.pi ^ 2 * (k.natAbs : ℝ) ^ 2 * δ) := by
        field_simp [Real.pi_ne_zero, hkpos.ne', hδ.ne']
        ring

private lemma summable_fourierCoeff_liftTrap {c r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ)
    (hrδ : r + δ ≤ 1 / 2) : Summable (AddCircle.fourierCoeff (liftTrap c r δ)) := by
  refine Summable.of_norm ?_
  rw [summable_int_iff_summable_nat_and_neg]
  have hnat : Summable fun n : ℕ => (1 / (Real.pi ^ 2 * δ)) * (1 / (((n + 1 : ℕ) : ℝ) ^ 2)) :=
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.succ_injective).mul_left
      (1 / (Real.pi ^ 2 * δ))
  constructor
  · rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hnat
    have hne : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
    have hle := norm_fourierCoeff_liftTrap_le_inv_sq (c := c) hr hδ hrδ hne
    rw [Int.natAbs_natCast] at hle
    exact hle.trans_eq (by ring)
  · rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hnat
    have hne : -((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
    have hle := norm_fourierCoeff_liftTrap_le_inv_sq (c := c) hr hδ hrδ hne
    rw [Int.natAbs_neg, Int.natAbs_natCast] at hle
    exact hle.trans_eq (by ring)

private lemma tsum_int_eq_zero_add_symm {g : ℤ → ℂ} (hg : Summable g) :
    ∑' k : ℤ, g k = g 0 + ∑' n : ℕ, (g ((n + 1 : ℕ) : ℤ) + g (-((n + 1 : ℕ) : ℤ))) := by
  have hpos : Summable fun n : ℕ => g ((n + 1 : ℕ) : ℤ) :=
    hg.comp_injective fun a b hab => by omega
  have hneg : Summable fun n : ℕ => g (-((n + 1 : ℕ) : ℤ)) :=
    hg.comp_injective fun a b hab => by omega
  have hsymm_lim : Tendsto
      (fun M : ℕ => g 0 + ∑ n ∈ Finset.range M, (g ((n + 1 : ℕ) : ℤ) + g (-((n + 1 : ℕ) : ℤ))))
      atTop (nhds (g 0 + ∑' n : ℕ, (g ((n + 1 : ℕ) : ℤ) + g (-((n + 1 : ℕ) : ℤ))))) :=
    tendsto_const_nhds.add (hpos.add hneg).hasSum.tendsto_sum_nat
  have hIcc_eq : ∀ M : ℕ,
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), g k =
        g 0 + ∑ n ∈ Finset.range M, (g ((n + 1 : ℕ) : ℤ) + g (-((n + 1 : ℕ) : ℤ))) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      have hsplit : Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
          insert ((M + 1 : ℕ) : ℤ) (insert (-((M + 1 : ℕ) : ℤ)) (Finset.Icc (-(M : ℤ)) (M : ℤ))) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot1 : ((M + 1 : ℕ) : ℤ) ∉ insert (-((M + 1 : ℕ) : ℤ)) (Finset.Icc (-(M : ℤ)) (M : ℤ)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot2 : -((M + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
        simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih, Finset.sum_range_succ]
      ring
  have hcofinal : Tendsto (fun M : ℕ => Finset.Icc (-(M : ℤ)) (M : ℤ)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup Int.natAbs, fun M hM => ?_⟩
    intro k hk
    have hle : k.natAbs ≤ M := (Finset.le_sup (f := Int.natAbs) hk).trans hM
    rw [Finset.mem_Icc]
    omega
  have hint_lim : Tendsto (fun M : ℕ => ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), g k) atTop (nhds (∑' k : ℤ, g k)) :=
    hg.hasSum.comp hcofinal
  simp_rw [hIcc_eq] at hint_lim
  exact tendsto_nhds_unique hint_lim hsymm_lim

private lemma tsum_inv_sq_tail_le {K : ℕ} (hK : 1 ≤ K) :
    (∑' m : ℕ, 1 / (((K + 1 + m : ℕ) : ℝ) ^ 2)) ≤ 1 / (K : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_sq : Summable (fun m : ℕ => 1 / (((K + 1 + m : ℕ) : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective (add_right_injective (K + 1))
  have htele : HasSum (fun m : ℕ => 1 / (((K + m : ℕ) : ℝ)) - 1 / (((K + 1 + m : ℕ) : ℝ)))
      (1 / (K : ℝ)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hpart : ∀ M : ℕ,
          (∑ m ∈ Finset.range M, (1 / (((K + m : ℕ) : ℝ)) - 1 / (((K + 1 + m : ℕ) : ℝ)))) =
            1 / (K : ℝ) - 1 / (((K + M : ℕ) : ℝ)) := by
        intro M
        induction M with
        | zero => simp
        | succ M ih =>
          rw [Finset.sum_range_succ, ih]
          have : K + (M + 1) = K + 1 + M := by omega
          rw [this]
          ring
      simp_rw [hpart]
      have h0 : Tendsto (fun M : ℕ => 1 / (((K + M : ℕ) : ℝ))) atTop (nhds 0) :=
        (tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat K)).congr fun M => by
          simp [Nat.add_comm]
      simpa only [sub_zero] using tendsto_const_nhds.sub h0
    · intro m
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : K + m ≤ K + 1 + m))
  refine (Summable.tsum_le_tsum (fun m => ?_) hsum_sq htele.summable).trans_eq htele.tsum_eq
  have h1 : (0 : ℝ) < ((K + m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2 : (0 : ℝ) < ((K + 1 + m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiff : ((K + 1 + m : ℕ) : ℝ) - ((K + m : ℕ) : ℝ) = 1 := by push_cast; ring
  have hrew : 1 / ((K + m : ℕ) : ℝ) - 1 / ((K + 1 + m : ℕ) : ℝ) =
      1 / (((K + m : ℕ) : ℝ) * ((K + 1 + m : ℕ) : ℝ)) := by
    field_simp [h1.ne', h2.ne']
    linarith
  rw [hrew]
  exact one_div_le_one_div_of_le (mul_pos h1 h2) (by
    have hle : ((K + m : ℕ) : ℝ) ≤ ((K + 1 + m : ℕ) : ℝ) := by exact_mod_cast (by omega : K + m ≤ K + 1 + m)
    nlinarith)

private lemma abs_trapAvg_sub_zero_le {s : ℕ → ℝ} {c r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ)
    (hrδ : r + δ ≤ 1 / 2) {K N : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) :
    |(N : ℝ)⁻¹ * (∑ n ∈ Finset.range N, trapFn c r δ (s n)) - (2 * r + δ)| ≤
      2 / (Real.pi ^ 2 * δ * (K : ℝ)) +
        (2 / Real.pi) * ∑ h ∈ Finset.Icc 1 K,
          (h : ℝ)⁻¹ * ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, CircleMethod.stdExp ((h : ℝ) * s n)‖ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsumm := summable_fourierCoeff_liftTrap (c := c) hr hδ hrδ
  let S : ℤ → ℂ := fun k => (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, CircleMethod.stdExp ((k : ℝ) * s n)
  have hS_norm_le : ∀ k : ℤ, ‖S k‖ ≤ 1 := fun k => by
    dsimp only [S]
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hNpos, mul_one]
    exact (norm_sum_le _ _).trans_eq (by simp)
  have hS_neg : ∀ h : ℕ, ‖S (-(h : ℤ))‖ = ‖S (h : ℤ)‖ := fun h => by
    dsimp only [S]
    rw [← norm_star]
    congr 1
    simp only [star_mul, star_inv₀, star_natCast, star_sum, CircleMethod.star_stdExp,
      Int.cast_neg, neg_mul, neg_neg]
    exact mul_comm _ _
  have hpoint : ∀ n : ℕ,
      HasSum (fun k : ℤ => AddCircle.fourierCoeff (liftTrap c r δ) k * CircleMethod.stdExp ((k : ℝ) * s n))
        (trapFn c r δ (s n) : ℂ) := fun n => by
    have h := AddCircle.hasSum_fourier_series_apply_of_summable hsumm (s n : UnitAddCircle)
    simpa only [smul_eq_mul, fourier_unit_coe, liftTrap_coe] using h
  have havg_sum :
      HasSum (fun k : ℤ => AddCircle.fourierCoeff (liftTrap c r δ) k * S k)
        (((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, trapFn c r δ (s n) : ℝ) : ℂ) := by
    have hfin := hasSum_sum (s := Finset.range N) (fun n _ => hpoint n)
    have hmul := hfin.mul_left ((N : ℂ)⁻¹)
    have hterm : (fun k : ℤ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
          AddCircle.fourierCoeff (liftTrap c r δ) k * CircleMethod.stdExp ((k : ℝ) * s n)) =
        fun k : ℤ => AddCircle.fourierCoeff (liftTrap c r δ) k * S k := by
      funext k
      dsimp only [S]
      rw [← Finset.mul_sum]
      ring
    rw [hterm] at hmul
    convert hmul using 1
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
  have hS0 : S 0 = 1 := by
    simp [S, inv_mul_cancel₀ hNne]
  have h0_term : AddCircle.fourierCoeff (liftTrap c r δ) 0 * S 0 = ((2 * r + δ : ℝ) : ℂ) := by
    rw [fourierCoeff_liftTrap_zero hr hδ hrδ, hS0, mul_one]
  let g : ℤ → ℂ := fun k => AddCircle.fourierCoeff (liftTrap c r δ) k * S k
  have hg_summ : Summable (fun k : ℤ => ‖g k‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hsumm.norm
    dsimp only [g]
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hS_norm_le k)
  have hdiff_eq :
      (((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, trapFn c r δ (s n) - (2 * r + δ) : ℝ) : ℂ) =
        ∑' n : ℕ, (g ((n + 1 : ℕ) : ℤ) + g (-((n + 1 : ℕ) : ℤ))) := by
    have hsum_int := havg_sum.tsum_eq.symm
    have hsplit_int : ∑' k : ℤ, g k = g 0 + ∑' n : ℕ, (g ((n + 1 : ℕ) : ℤ) + g (-((n + 1 : ℕ) : ℤ))) :=
      tsum_int_eq_zero_add_symm (Summable.of_norm hg_summ)
    rw [Complex.ofReal_sub, hsum_int]
    change (∑' k : ℤ, g k) - ↑(2 * r + δ) = _
    rw [hsplit_int]
    have hg0 : g 0 = ((2 * r + δ : ℝ) : ℂ) := h0_term
    rw [hg0]
    ring
  have habs_eq :
      |(N : ℝ)⁻¹ * (∑ n ∈ Finset.range N, trapFn c r δ (s n)) - (2 * r + δ)| =
        ‖∑' n : ℕ, (g ((n + 1 : ℕ) : ℤ) + g (-((n + 1 : ℕ) : ℤ)))‖ := by
    rw [← hdiff_eq, Complex.norm_real, Real.norm_eq_abs]
  rw [habs_eq]
  let a : ℕ → ℂ := fun n => g ((n + 1 : ℕ) : ℤ) + g (-((n + 1 : ℕ) : ℤ))
  have ha_norm_summ : Summable fun n : ℕ => ‖a n‖ := by
    have h1 : Summable fun n : ℕ => ‖g ((n + 1 : ℕ) : ℤ)‖ :=
      hg_summ.comp_injective fun i j hij => by omega
    have h2 : Summable fun n : ℕ => ‖g (-((n + 1 : ℕ) : ℤ))‖ :=
      hg_summ.comp_injective fun i j hij => by omega
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_add_le _ _) (h1.add h2)
  have hnorm_le : ‖∑' n : ℕ, a n‖ ≤ ∑' n : ℕ, ‖a n‖ := norm_tsum_le_tsum_norm ha_norm_summ
  have hsplit_K : ∑' n : ℕ, ‖a n‖ = (∑ n ∈ Finset.range K, ‖a n‖) + ∑' m : ℕ, ‖a (m + K)‖ :=
    (ha_norm_summ.sum_add_tsum_nat_add K).symm
  have hhead :
      ∑ n ∈ Finset.range K, ‖a n‖ ≤
        (2 / Real.pi) * ∑ h ∈ Finset.Icc 1 K, (h : ℝ)⁻¹ * ‖S (h : ℤ)‖ := by
    have hbij : ∑ n ∈ Finset.range K, ‖a n‖ = ∑ h ∈ Finset.Icc 1 K, ‖a (h - 1)‖ := by
      refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ fun n _ => by simp
      · intro n hn; rw [Finset.mem_range] at hn; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro n₁ _ n₂ _ h; omega
      · intro h hh; rw [Finset.mem_Icc] at hh
        exact ⟨h - 1, Finset.mem_range.mpr (by omega), by omega⟩
    rw [hbij, Finset.mul_sum]
    refine Finset.sum_le_sum fun h hh => ?_
    rw [Finset.mem_Icc] at hh
    have hsub : h - 1 + 1 = h := by omega
    have hhne : (h : ℤ) ≠ 0 := by omega
    have hneg_ne : (-(h : ℤ)) ≠ 0 := neg_ne_zero.mpr hhne
    have hpos_le : ‖g (h : ℤ)‖ ≤ (1 / (Real.pi * (h : ℝ))) * ‖S (h : ℤ)‖ := by
      dsimp only [g]
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      simpa only [Int.natAbs_natCast] using norm_fourierCoeff_liftTrap_le_inv hr hδ hrδ hhne
    have hneg_le : ‖g (-(h : ℤ))‖ ≤ (1 / (Real.pi * (h : ℝ))) * ‖S (h : ℤ)‖ := by
      dsimp only [g]
      rw [norm_mul, hS_neg h]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      simpa only [Int.natAbs_neg, Int.natAbs_natCast] using
        norm_fourierCoeff_liftTrap_le_inv hr hδ hrδ hneg_ne
    calc
      ‖a (h - 1)‖ = ‖g (h : ℤ) + g (-(h : ℤ))‖ := by simp only [a, hsub]
      _ ≤ ‖g (h : ℤ)‖ + ‖g (-(h : ℤ))‖ := norm_add_le _ _
      _ ≤ (1 / (Real.pi * (h : ℝ))) * ‖S (h : ℤ)‖ + (1 / (Real.pi * (h : ℝ))) * ‖S (h : ℤ)‖ :=
        add_le_add hpos_le hneg_le
      _ = 2 / Real.pi * ((h : ℝ)⁻¹ * ‖S (h : ℤ)‖) := by ring
  have htail : ∑' m : ℕ, ‖a (m + K)‖ ≤ 2 / (Real.pi ^ 2 * δ * (K : ℝ)) := by
    have hsum_maj : Summable fun m : ℕ =>
        (2 / (Real.pi ^ 2 * δ)) * (1 / (((K + 1 + m : ℕ) : ℝ) ^ 2)) :=
      ((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective
        (add_right_injective (K + 1))).mul_left (2 / (Real.pi ^ 2 * δ))
    have hle_m : ∀ m : ℕ,
        ‖a (m + K)‖ ≤ (2 / (Real.pi ^ 2 * δ)) * (1 / (((K + 1 + m : ℕ) : ℝ) ^ 2)) := fun m => by
      have hidx : m + K + 1 = K + 1 + m := by omega
      have hne : ((K + 1 + m : ℕ) : ℤ) ≠ 0 := by omega
      have hneg_ne : (-((K + 1 + m : ℕ) : ℤ)) ≠ 0 := neg_ne_zero.mpr hne
      have h1 : ‖g ((K + 1 + m : ℕ) : ℤ)‖ ≤ 1 / (Real.pi ^ 2 * ((K + 1 + m : ℕ) : ℝ) ^ 2 * δ) := by
        dsimp only [g]
        rw [norm_mul]
        refine (mul_le_of_le_one_right (norm_nonneg _) (hS_norm_le _)).trans ?_
        simpa only [Int.natAbs_natCast] using norm_fourierCoeff_liftTrap_le_inv_sq hr hδ hrδ hne
      have h2 : ‖g (-((K + 1 + m : ℕ) : ℤ))‖ ≤ 1 / (Real.pi ^ 2 * ((K + 1 + m : ℕ) : ℝ) ^ 2 * δ) := by
        dsimp only [g]
        rw [norm_mul]
        refine (mul_le_of_le_one_right (norm_nonneg _) (hS_norm_le _)).trans ?_
        simpa only [Int.natAbs_neg, Int.natAbs_natCast] using
          norm_fourierCoeff_liftTrap_le_inv_sq hr hδ hrδ hneg_ne
      calc
        ‖a (m + K)‖ = ‖g ((K + 1 + m : ℕ) : ℤ) + g (-((K + 1 + m : ℕ) : ℤ))‖ := by
          simp only [a, hidx]
        _ ≤ ‖g ((K + 1 + m : ℕ) : ℤ)‖ + ‖g (-((K + 1 + m : ℕ) : ℤ))‖ := norm_add_le _ _
        _ ≤ 1 / (Real.pi ^ 2 * ((K + 1 + m : ℕ) : ℝ) ^ 2 * δ) +
            1 / (Real.pi ^ 2 * ((K + 1 + m : ℕ) : ℝ) ^ 2 * δ) := add_le_add h1 h2
        _ = (2 / (Real.pi ^ 2 * δ)) * (1 / (((K + 1 + m : ℕ) : ℝ) ^ 2)) := by ring
    calc
      ∑' m : ℕ, ‖a (m + K)‖
          ≤ ∑' m : ℕ, (2 / (Real.pi ^ 2 * δ)) * (1 / (((K + 1 + m : ℕ) : ℝ) ^ 2)) :=
        Summable.tsum_le_tsum hle_m (ha_norm_summ.comp_injective (add_left_injective K)) hsum_maj
      _ = (2 / (Real.pi ^ 2 * δ)) * ∑' m : ℕ, 1 / (((K + 1 + m : ℕ) : ℝ) ^ 2) := tsum_mul_left
      _ ≤ (2 / (Real.pi ^ 2 * δ)) * (1 / (K : ℝ)) :=
        mul_le_mul_of_nonneg_left (tsum_inv_sq_tail_le hK) (by positivity)
      _ = 2 / (Real.pi ^ 2 * δ * (K : ℝ)) := by ring
  dsimp only [a, S] at hnorm_le hsplit_K hhead htail
  simp only [Int.cast_natCast] at hhead
  linarith [hnorm_le, hsplit_K, hhead, htail]

private lemma card_Icc_le_sum_trapFn_up {u v δ : ℝ} (hδ : 0 < δ)
    (s : ℕ → ℝ) (N : ℕ) :
    (((Finset.range N).filter fun n => u ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ v).card : ℝ) ≤
      ∑ n ∈ Finset.range N, trapFn ((u + v) / 2) ((v - u) / 2) δ (s n) := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  split_ifs with hmem
  · simp only [Nat.cast_one]
    have hd : Real.distInt (s n - (u + v) / 2) ≤ (v - u) / 2 := by
      have h1 : Real.distInt (s n - (u + v) / 2) = Real.distInt (Int.fract (s n) - (u + v) / 2) := by
        rw [show Int.fract (s n) - (u + v) / 2 = (s n - (u + v) / 2) - (⌊s n⌋ : ℝ) by
          rw [Int.fract]; ring, Real.distInt_sub_intCast]
      rw [h1]
      exact (Real.distInt_le_abs _).trans (abs_le.mpr ⟨by linarith [hmem.1, hmem.2], by linarith [hmem.1, hmem.2]⟩)
    unfold trapFn
    have hge1 : 1 ≤ ((v - u) / 2 + δ - Real.distInt (s n - (u + v) / 2)) / δ := by
      rw [le_div_iff₀ hδ]; linarith
    rw [min_eq_left hge1, max_eq_right zero_le_one]
  · simp only [Nat.cast_zero]
    exact trapFn_nonneg _ _ _ _

private lemma sum_trapFn_lo_le_card_Ico {u v δ : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1)
    (hδ : 0 < δ) (s : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, trapFn ((u + v) / 2) ((v - u) / 2 - δ) δ (s n) ≤
      (((Finset.range N).filter fun n => u ≤ Int.fract (s n) ∧ Int.fract (s n) < v).card : ℝ) := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  split_ifs with hmem
  · simp only [Nat.cast_one]; exact trapFn_le_one _ _ _ _
  · simp only [Nat.cast_zero]
    have hge : (v - u) / 2 ≤ Real.distInt (s n - (u + v) / 2) := by
      by_contra! hlt
      apply hmem
      have hd : Real.distInt (Int.fract (s n) - (u + v) / 2) < (v - u) / 2 := by
        rw [show Int.fract (s n) - (u + v) / 2 = (s n - (u + v) / 2) - (⌊s n⌋ : ℝ) by
          rw [Int.fract]; ring, Real.distInt_sub_intCast]
        exact hlt
      obtain ⟨t, ht⟩ := Real.exists_int_distInt_eq (Int.fract (s n) - (u + v) / 2)
      rw [ht, abs_lt] at hd
      have hf0 := Int.fract_nonneg (s n)
      have hf1 := Int.fract_lt_one (s n)
      have ht0 : t = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · linarith [show (t : ℝ) ≤ -1 by exact_mod_cast Int.le_sub_one_of_lt hlt']
        · linarith [show (1 : ℝ) ≤ (t : ℝ) by exact_mod_cast Int.add_one_le_iff.mpr hgt']
      subst ht0
      simp only [Int.cast_zero, sub_zero] at hd
      exact ⟨by linarith, by linarith⟩
    unfold trapFn
    have hnonpos : ((v - u) / 2 - δ + δ - Real.distInt (s n - (u + v) / 2)) / δ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    exact (max_eq_left ((min_le_right _ _).trans hnonpos)).le

private lemma short_interval_discrepancy_le {s : ℕ → ℝ} {u v δ : ℝ}
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (hlen : v - u ≤ 1 / 2)
    (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) {K N : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) :
    |rangeIcoFreq s u v N - (v - u)| ≤
        2 * δ + 2 / (Real.pi ^ 2 * δ * (K : ℝ)) +
          (2 / Real.pi) * ∑ h ∈ Finset.Icc 1 K,
            (h : ℝ)⁻¹ * ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, CircleMethod.stdExp ((h : ℝ) * s n)‖ ∧
    |rangeIccFreq s u v N - (v - u)| ≤
        2 * δ + 2 / (Real.pi ^ 2 * δ * (K : ℝ)) +
          (2 / Real.pi) * ∑ h ∈ Finset.Icc 1 K,
            (h : ℝ)⁻¹ * ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, CircleMethod.stdExp ((h : ℝ) * s n)‖ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set E : ℝ := 2 / (Real.pi ^ 2 * δ * (K : ℝ)) +
    (2 / Real.pi) * ∑ h ∈ Finset.Icc 1 K,
      (h : ℝ)⁻¹ * ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, CircleMethod.stdExp ((h : ℝ) * s n)‖
  have hE_nn : 0 ≤ E := by
    refine add_nonneg (by positivity) (mul_nonneg (by positivity) ?_)
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (norm_nonneg _)
  have hup_trap := abs_trapAvg_sub_zero_le (s := s) (c := (u + v) / 2) (r := (v - u) / 2)
    (δ := δ) (by linarith) hδ (by linarith) hK hN
  have hup_Icc : rangeIccFreq s u v N ≤ (v - u) + δ + E := by
    have hcard : rangeIccFreq s u v N ≤
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, trapFn ((u + v) / 2) ((v - u) / 2) δ (s n) := by
      unfold rangeIccFreq
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (card_Icc_le_sum_trapFn_up hδ s N) (by positivity)
    linarith [(abs_le.mp hup_trap).2]
  have hlo_Ico : (v - u) - 2 * δ - E ≤ rangeIcoFreq s u v N := by
    rcases le_or_gt (v - u) (2 * δ) with hsmall | hbig
    · have hnn : 0 ≤ rangeIcoFreq s u v N := div_nonneg (Nat.cast_nonneg _) hNpos.le
      linarith
    · have hlo_trap := abs_trapAvg_sub_zero_le (s := s) (c := (u + v) / 2)
        (r := (v - u) / 2 - δ) (δ := δ) (by linarith) hδ (by linarith) hK hN
      have hcard :
          (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, trapFn ((u + v) / 2) ((v - u) / 2 - δ) δ (s n) ≤
            rangeIcoFreq s u v N := by
        unfold rangeIcoFreq
        conv_rhs => rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (sum_trapFn_lo_le_card_Ico hu hv hδ s N)
          (inv_nonneg.mpr hNpos.le)
      linarith [(abs_le.mp hlo_trap).1]
  have hmono := rangeIcoFreq_le_rangeIccFreq s u v N
  constructor <;> rw [abs_le] <;> exact ⟨by linarith, by linarith⟩

theorem intervalDiscrepancy_le_erdosTuran (s : ℕ → ℝ) {a b δ : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    {K N : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) :
    intervalDiscrepancy s a b N ≤
      4 * δ + 4 / (Real.pi ^ 2 * δ * (K : ℝ)) +
        (4 / Real.pi) * ∑ h ∈ Finset.Icc 1 K,
          (h : ℝ)⁻¹ * ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, CircleMethod.stdExp ((h : ℝ) * s n)‖ := by
  set m : ℝ := (a + b) / 2 with hm
  have hsplit_card :
      ((Finset.range N).filter fun n => a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ b).card =
        ((Finset.range N).filter fun n => a ≤ Int.fract (s n) ∧ Int.fract (s n) < m).card +
        ((Finset.range N).filter fun n => m ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ b).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext n
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hn, hlo, hhi⟩
        rcases lt_or_ge (Int.fract (s n)) m with hlt | hge
        · exact Or.inl ⟨hn, hlo, hlt⟩
        · exact Or.inr ⟨hn, hge, hhi⟩
      · rintro (⟨hn, hlo, hlt⟩ | ⟨hn, hge, hhi⟩)
        · exact ⟨hn, hlo, by linarith [hm]⟩
        · exact ⟨hn, by linarith [hm], hhi⟩
    · rw [Finset.disjoint_left]
      intro n hn1 hn2
      rw [Finset.mem_filter] at hn1 hn2
      linarith [hn1.2.2, hn2.2.1]
  have hfreq_eq : rangeIccFreq s a b N = rangeIcoFreq s a m N + rangeIccFreq s m b N := by
    unfold rangeIccFreq rangeIcoFreq
    rw [hsplit_card, Nat.cast_add, add_div]
  have h1 := (short_interval_discrepancy_le (s := s) ha (by linarith [hm] : a < m)
    (by linarith [hm] : m ≤ 1) (by linarith [hm] : m - a ≤ 1 / 2) hδ hδ4 hK hN).1
  have h2 := (short_interval_discrepancy_le (s := s) (by linarith [hm] : 0 ≤ m)
    (by linarith [hm] : m < b) hb (by linarith [hm] : b - m ≤ 1 / 2) hδ hδ4 hK hN).2
  change |rangeIccFreq s a b N - (b - a)| ≤ _
  rw [hfreq_eq, show rangeIcoFreq s a m N + rangeIccFreq s m b N - (b - a) =
      (rangeIcoFreq s a m N - (m - a)) + (rangeIccFreq s m b N - (b - m)) by ring]
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  ring

theorem intervalDiscrepancy_nat_mul_le_of_irrationalityBound {α M C : ℝ}
    (hα : HasEffectiveIrrationalityBound α M C) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) {K N : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) :
    intervalDiscrepancy (fun n : ℕ => (n : ℝ) * α) a b N ≤
      (1 + 16 / Real.pi ^ 2) / Real.sqrt (K : ℝ) +
        2 * (K : ℝ) ^ (M - 1) / (Real.pi * C * (N : ℝ)) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hsqK_ge1 : 1 ≤ Real.sqrt (K : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hK1
  have hsqK_pos : 0 < Real.sqrt (K : ℝ) := by linarith
  set δ : ℝ := 1 / (4 * Real.sqrt (K : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have hδ4 : δ ≤ 1 / 4 := by
    dsimp only [δ]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have het := intervalDiscrepancy_le_erdosTuran (fun n : ℕ => (n : ℝ) * α) ha hab hb hδ_pos hδ4 hK hN
  have hsum_le :
      ∑ h ∈ Finset.Icc 1 K,
        (h : ℝ)⁻¹ * ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, CircleMethod.stdExp ((h : ℝ) * ((n : ℝ) * α))‖ ≤
      (K : ℝ) ^ (M - 1) / (2 * C * (N : ℝ)) := by
    have hterm : ∀ h ∈ Finset.Icc 1 K,
        (h : ℝ)⁻¹ * ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, CircleMethod.stdExp ((h : ℝ) * ((n : ℝ) * α))‖ ≤
          (K : ℝ) ^ (M - 2) / (2 * C * (N : ℝ)) := by
      intro h hh
      rw [Finset.mem_Icc] at hh
      have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
      have hweyl := norm_weylAvg_nat_mul_le_of_irrationalityBound hα hh.1 hN
      have hpow_sub : (h : ℝ)⁻¹ * (h : ℝ) ^ (M - 1) = (h : ℝ) ^ (M - 2) := by
        rw [show M - 1 = (M - 2) + 1 by ring, Real.rpow_add_one hhpos.ne']
        field_simp [hhpos.ne']
      have hpow_le : (h : ℝ) ^ (M - 2) ≤ (K : ℝ) ^ (M - 2) :=
        Real.rpow_le_rpow hhpos.le (Nat.cast_le.mpr hh.2) (by linarith [hα.2.1])
      calc
        (h : ℝ)⁻¹ * ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, CircleMethod.stdExp ((h : ℝ) * ((n : ℝ) * α))‖
            ≤ (h : ℝ)⁻¹ * ((h : ℝ) ^ (M - 1) / (2 * C * (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hweyl (by positivity)
        _ = ((h : ℝ)⁻¹ * (h : ℝ) ^ (M - 1)) / (2 * C * (N : ℝ)) := by ring
        _ = (h : ℝ) ^ (M - 2) / (2 * C * (N : ℝ)) := by rw [hpow_sub]
        _ ≤ (K : ℝ) ^ (M - 2) / (2 * C * (N : ℝ)) :=
          div_le_div_of_nonneg_right hpow_le (by have := hα.1; positivity)
    calc
      ∑ h ∈ Finset.Icc 1 K,
          (h : ℝ)⁻¹ * ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, CircleMethod.stdExp ((h : ℝ) * ((n : ℝ) * α))‖
          ≤ ∑ _ ∈ Finset.Icc 1 K, ((K : ℝ) ^ (M - 2) / (2 * C * (N : ℝ))) :=
        Finset.sum_le_sum hterm
      _ = (K : ℝ) * ((K : ℝ) ^ (M - 2) / (2 * C * (N : ℝ))) := by
        simp [Nat.card_Icc]
      _ = ((K : ℝ) ^ (M - 2) * (K : ℝ)) / (2 * C * (N : ℝ)) := by ring
      _ = (K : ℝ) ^ (M - 1) / (2 * C * (N : ℝ)) := by
        rw [← Real.rpow_add_one hKpos.ne', show M - 2 + 1 = M - 1 by ring]
  have h1 : 4 * δ = 1 / Real.sqrt (K : ℝ) := by
    dsimp only [δ]; field_simp [hsqK_pos.ne']
  have h2 : 4 / (Real.pi ^ 2 * δ * (K : ℝ)) = (16 / Real.pi ^ 2) / Real.sqrt (K : ℝ) := by
    dsimp only [δ]
    have hsq : Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) = (K : ℝ) := Real.mul_self_sqrt hKpos.le
    field_simp [Real.pi_ne_zero, hsqK_pos.ne', hKpos.ne']
    nlinarith [hsq]
  have h3 : (4 / Real.pi) * ((K : ℝ) ^ (M - 1) / (2 * C * (N : ℝ))) =
      2 * (K : ℝ) ^ (M - 1) / (Real.pi * C * (N : ℝ)) := by
    have hCne : C ≠ 0 := hα.1.ne'
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [Real.pi_ne_zero, hCne, hNne]
    ring
  calc
    intervalDiscrepancy (fun n : ℕ => (n : ℝ) * α) a b N
        ≤ 4 * δ + 4 / (Real.pi ^ 2 * δ * (K : ℝ)) +
            (4 / Real.pi) * ((K : ℝ) ^ (M - 1) / (2 * C * (N : ℝ))) := by
      refine het.trans ?_
      gcongr
    _ = (1 + 16 / Real.pi ^ 2) / Real.sqrt (K : ℝ) +
          2 * (K : ℝ) ^ (M - 1) / (Real.pi * C * (N : ℝ)) := by
      rw [h1, h2, h3]
      ring

theorem intervalDiscrepancy_nat_mul_pi_le_of_irrationalityBound {M C : ℝ}
    (hpi : HasEffectiveIrrationalityBound Real.pi M C) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) {K N : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) :
    intervalDiscrepancy (fun n : ℕ => (n : ℝ) * Real.pi) a b N ≤
      (1 + 16 / Real.pi ^ 2) / Real.sqrt (K : ℝ) +
        2 * (K : ℝ) ^ (M - 1) / (Real.pi * C * (N : ℝ)) :=
  intervalDiscrepancy_nat_mul_le_of_irrationalityBound hpi ha hab hb hK hN

theorem intervalDiscrepancy_nat_mul_pi_power_decay {M C : ℝ}
    (hpi : HasEffectiveIrrationalityBound Real.pi M C) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) {N : ℕ} (hCN : 1 ≤ C * (N : ℝ)) :
    intervalDiscrepancy (fun n : ℕ => (n : ℝ) * Real.pi) a b N ≤
      (Real.sqrt 2 * (1 + 16 / Real.pi ^ 2) + 2 / Real.pi) *
        (C * (N : ℝ)) ^ (-(1 / (2 * M - 1))) := by
  have hCpos : 0 < C := hpi.1
  have hN1 : 1 ≤ N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0
    simp at hCN
    linarith
  have hCNpos : 0 < C * (N : ℝ) := by linarith
  have h2Mpos : 0 < 2 * M - 1 := by linarith [hpi.2.1]
  set X : ℝ := (C * (N : ℝ)) ^ (2 / (2 * M - 1))
  have hX1 : 1 ≤ X := Real.one_le_rpow hCN (by positivity)
  set K : ℕ := ⌊X⌋₊
  have hK1 : 1 ≤ K := Nat.floor_pos.mpr hX1
  have hK_le : (K : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hX_le_2K : X ≤ 2 * (K : ℝ) := by
    have hlt : X < (K : ℝ) + 1 := Nat.lt_floor_add_one X
    have hK1R : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    linarith
  have hbase := intervalDiscrepancy_nat_mul_pi_le_of_irrationalityBound hpi ha hab hb hK1 hN1
  have hsqK : 1 / Real.sqrt (K : ℝ) ≤ Real.sqrt 2 * (C * (N : ℝ)) ^ (-(1 / (2 * M - 1))) := by
    have hsq_le : Real.sqrt X ≤ Real.sqrt 2 * Real.sqrt (K : ℝ) := by
      rw [← Real.sqrt_mul zero_le_two]
      exact Real.sqrt_le_sqrt hX_le_2K
    have hsqX : Real.sqrt X = (C * (N : ℝ)) ^ (1 / (2 * M - 1)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hCNpos.le]
      congr 1
      field_simp [h2Mpos.ne']
    rw [Real.rpow_neg hCNpos.le, ← hsqX]
    have hsqK_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hsqX_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr (by linarith)
    rw [div_le_iff₀ hsqK_pos, mul_comm (Real.sqrt 2), mul_assoc, ← div_eq_inv_mul,
      one_le_div hsqX_pos]
    exact hsq_le
  have hpowK : (K : ℝ) ^ (M - 1) / (C * (N : ℝ)) ≤ (C * (N : ℝ)) ^ (-(1 / (2 * M - 1))) := by
    have h1 : (K : ℝ) ^ (M - 1) ≤ X ^ (M - 1) :=
      Real.rpow_le_rpow (Nat.cast_nonneg K) hK_le (by linarith [hpi.2.1])
    have hXpow : X ^ (M - 1) / (C * (N : ℝ)) = (C * (N : ℝ)) ^ (-(1 / (2 * M - 1))) := by
      rw [← Real.rpow_mul hCNpos.le, ← Real.rpow_sub_one hCNpos.ne']
      congr 1
      field_simp [h2Mpos.ne']
      ring
    rw [← hXpow]
    exact div_le_div_of_nonneg_right h1 hCNpos.le
  calc
    intervalDiscrepancy (fun n : ℕ => (n : ℝ) * Real.pi) a b N
        ≤ (1 + 16 / Real.pi ^ 2) * (1 / Real.sqrt (K : ℝ)) +
            (2 / Real.pi) * ((K : ℝ) ^ (M - 1) / (C * (N : ℝ))) := by
      refine hbase.trans_eq ?_
      ring
    _ ≤ (1 + 16 / Real.pi ^ 2) * (Real.sqrt 2 * (C * (N : ℝ)) ^ (-(1 / (2 * M - 1)))) +
          (2 / Real.pi) * (C * (N : ℝ)) ^ (-(1 / (2 * M - 1))) := by
      refine add_le_add ?_ ?_
      · exact mul_le_mul_of_nonneg_left hsqK (by positivity)
      · exact mul_le_mul_of_nonneg_left hpowK (by positivity)
    _ = (Real.sqrt 2 * (1 + 16 / Real.pi ^ 2) + 2 / Real.pi) *
          (C * (N : ℝ)) ^ (-(1 / (2 * M - 1))) := by ring

end PhysProof.NumberTheory.Pi
