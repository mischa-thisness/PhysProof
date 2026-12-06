import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Filter Precision (verification, reporting, curation) — One identity, three readings, from Terence Tao's Math 2.0 lecture (Caltech, 2026-10-09), his AI-views summary page. -/

set_option linter.style.longLine false

namespace PhysProof.ProofEconomy

open Filter Topology

noncomputable def precision (p c ε : ℝ) : ℝ := p * c / (p * c + (1 - p) * ε)

noncomputable def acceptRate (p c ε : ℝ) : ℝ := p * c + (1 - p) * ε

theorem precision_eq_div_acceptRate (p c ε : ℝ) :
    precision p c ε = p * c / acceptRate p c ε := rfl

theorem precision_sound {p c : ℝ} (hp : 0 < p) (hc : 0 < c) : precision p c 0 = 1 := by
  unfold precision
  rw [mul_zero, add_zero, div_self (mul_pos hp hc).ne']

theorem sound_filter_erases_base_rate {p p' c : ℝ} (hp : 0 < p) (hp' : 0 < p') (hc : 0 < c) :
    precision p c 0 = precision p' c 0 := by
  rw [precision_sound hp hc, precision_sound hp' hc]

theorem acceptRate_injective_iff {c ε : ℝ} :
    Function.Injective (fun p => acceptRate p c ε) ↔ c ≠ ε := by
  constructor
  · intro h hce
    have h01 : acceptRate 0 c ε = acceptRate 1 c ε := by
      simp [acceptRate, hce]
    exact zero_ne_one (h h01)
  · intro hce p₁ p₂ heq
    have heq' : acceptRate p₁ c ε = acceptRate p₂ c ε := heq
    have hprod : (p₁ - p₂) * (c - ε) = 0 := by
      have hexp : (p₁ - p₂) * (c - ε) = acceptRate p₁ c ε - acceptRate p₂ c ε := by
        unfold acceptRate; ring
      rw [hexp, heq', sub_self]
    rcases mul_eq_zero.1 hprod with h | h
    · exact sub_eq_zero.1 h
    · exact absurd (sub_eq_zero.1 h) hce

theorem sound_acceptRate_injective {c : ℝ} (hc : c ≠ 0) :
    Function.Injective (fun p => acceptRate p c 0) :=
  acceptRate_injective_iff.2 hc

theorem precision_uninformative (p : ℝ) {a : ℝ} (ha : a ≠ 0) : precision p a a = p := by
  unfold precision
  have h : p * a + (1 - p) * a = a := by ring
  rw [h, mul_div_assoc, div_self ha, mul_one]

theorem base_lt_precision_iff {p c ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hc : 0 ≤ c) (hε : 0 ≤ ε) :
    p < precision p c ε ↔ ε < c := by
  unfold precision
  have hq : 0 < 1 - p := sub_pos.2 hp1
  have hD0 : 0 ≤ p * c + (1 - p) * ε := add_nonneg (mul_nonneg hp0.le hc) (mul_nonneg hq.le hε)
  rcases hD0.eq_or_lt with hD | hD
  ·
    have h1 : p * c = 0 ∧ (1 - p) * ε = 0 :=
      (add_eq_zero_iff_of_nonneg (mul_nonneg hp0.le hc) (mul_nonneg hq.le hε)).1 hD.symm
    have hc0 : c = 0 := by
      rcases mul_eq_zero.1 h1.1 with h | h
      · exact absurd h hp0.ne'
      · exact h
    have hε0 : ε = 0 := by
      rcases mul_eq_zero.1 h1.2 with h | h
      · exact absurd h hq.ne'
      · exact h
    rw [← hD, div_zero, hc0, hε0]
    constructor <;> intro h <;> linarith
  · rw [lt_div_iff₀ hD]
    have hk : 0 < p * (1 - p) := mul_pos hp0 hq
    have key : p * c - p * (p * c + (1 - p) * ε) = p * (1 - p) * (c - ε) := by ring
    constructor
    · intro h
      by_contra hne
      have : p * (1 - p) * (c - ε) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hk.le (sub_nonpos.2 (not_lt.1 hne))
      linarith
    · intro h
      have : 0 < p * (1 - p) * (c - ε) := mul_pos hk (sub_pos.2 h)
      linarith

theorem precision_lt_base_iff {p c ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (hpos : 0 < c + ε) :
    precision p c ε < p ↔ c < ε := by
  unfold precision
  have hq : 0 < 1 - p := sub_pos.2 hp1
  have hD : 0 < p * c + (1 - p) * ε := by
    rcases hc.eq_or_lt with h | h
    · rw [← h, mul_zero, zero_add]
      exact mul_pos hq (by linarith)
    · exact add_pos_of_pos_of_nonneg (mul_pos hp0 h) (mul_nonneg hq.le hε)
  rw [div_lt_iff₀ hD]
  have hk : 0 < p * (1 - p) := mul_pos hp0 hq
  have key : p * (p * c + (1 - p) * ε) - p * c = p * (1 - p) * (ε - c) := by ring
  constructor
  · intro h
    by_contra hne
    have : p * (1 - p) * (ε - c) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hk.le (sub_nonpos.2 (not_lt.1 hne))
    linarith
  · intro h
    have : 0 < p * (1 - p) * (ε - c) := mul_pos hk (sub_pos.2 h)
    linarith

theorem precision_tendsto_zero_of_rare (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun p => precision p c ε) (𝓝 0) (𝓝 0) := by
  have h1 : Tendsto (fun p : ℝ => p * c) (𝓝 0) (𝓝 (0 * c)) :=
    tendsto_id.mul tendsto_const_nhds
  have h2 : Tendsto (fun p : ℝ => p * c + (1 - p) * ε) (𝓝 0) (𝓝 (0 * c + (1 - 0) * ε)) :=
    (tendsto_id.mul tendsto_const_nhds).add
      ((tendsto_const_nhds.sub tendsto_id).mul tendsto_const_nhds)
  have hne : (0 * c + (1 - 0) * ε) ≠ 0 := by simpa using hε.ne'
  have h3 := h1.div h2 hne
  convert h3 using 1 <;> first | rfl | simp

theorem precision_ge_iff {p c ε π : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hc : 0 < c) (hε : 0 ≤ ε)
    (hπ : 0 < π) :
    π ≤ precision p c ε ↔ ε ≤ p * c * (1 - π) / ((1 - p) * π) := by
  unfold precision
  have hq : 0 < 1 - p := sub_pos.2 hp1
  have hD : 0 < p * c + (1 - p) * ε := add_pos_of_pos_of_nonneg (mul_pos hp0 hc) (mul_nonneg hq.le hε)
  rw [le_div_iff₀ hD, le_div_iff₀ (mul_pos hq hπ)]
  constructor <;> intro h <;> nlinarith

noncomputable def searchSuccess (p : ℝ) (k : ℕ) : ℝ := 1 - (1 - p) ^ k

theorem searchSuccess_tendsto_one {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    Tendsto (searchSuccess p) atTop (𝓝 1) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.2 hp1) (by linarith : 1 - p < 1)
  have h' := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  convert h' using 1 <;> first | rfl | simp

theorem searchSuccess_incomplete_tendsto_one {p c : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hc0 : 0 < c)
    (hc1 : c ≤ 1) : Tendsto (searchSuccess (p * c)) atTop (𝓝 1) :=
  searchSuccess_tendsto_one (mul_pos hp0 hc0) (by nlinarith)

theorem base_lt_searchSuccess {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {k : ℕ} (hk : 2 ≤ k) :
    p < searchSuccess p k := by
  unfold searchSuccess
  have hq0 : 0 < 1 - p := sub_pos.2 hp1
  have hq1 : 1 - p < 1 := by linarith
  have : (1 - p) ^ k < (1 - p) ^ 1 := pow_lt_pow_right_of_lt_one₀ hq0 hq1 (by omega)
  rw [pow_one] at this
  linarith

theorem jagged_capability {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (searchSuccess p) atTop (𝓝 1) ∧
    (∀ k, 2 ≤ k → p < searchSuccess p k) ∧
    (∀ a : ℝ, a ≠ 0 → precision p a a = p) :=
  ⟨searchSuccess_tendsto_one hp0 hp1.le, fun _ hk => base_lt_searchSuccess hp0 hp1 hk,
   fun _ ha => precision_uninformative p ha⟩

noncomputable def reportedRate (p q : ℝ) : ℝ := precision p 1 q

theorem success_only_reporting {p : ℝ} (hp : 0 < p) : reportedRate p 0 = 1 :=
  precision_sound hp one_pos

theorem success_only_reporting_uninformative {p p' : ℝ} (hp : 0 < p) (hp' : 0 < p') :
    reportedRate p 0 = reportedRate p' 0 := by
  rw [success_only_reporting hp, success_only_reporting hp']

theorem le_reportedRate {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    p ≤ reportedRate p q := by
  rcases hq1.lt_or_eq with hq | hq
  · exact ((base_lt_precision_iff hp0 hp1 zero_le_one hq0).2 hq).le
  · rw [reportedRate, hq, precision_uninformative p one_ne_zero]

theorem reportedRate_eq_iff_full {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    reportedRate p q = p ↔ q = 1 := by
  constructor
  · intro h
    by_contra hne
    have hlt : q < 1 := lt_of_le_of_ne hq1 hne
    have := (base_lt_precision_iff hp0 hp1 zero_le_one hq0).2 hlt
    rw [← reportedRate] at this
    linarith
  · rintro rfl
    exact precision_uninformative p one_ne_zero

theorem reportedRate_injOn {q : ℝ} (hq : 0 < q) :
    Set.InjOn (fun p => reportedRate p q) (Set.Icc 0 1) := by
  intro p₁ h₁ p₂ h₂ heq
  simp only [reportedRate, precision, mul_one] at heq
  have hD : ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 < p + (1 - p) * q := by
    intro p hp
    rcases hp.1.eq_or_lt with h0 | h0
    · rw [← h0]; simpa using hq
    · exact add_pos_of_pos_of_nonneg h0 (mul_nonneg (sub_nonneg.2 hp.2) hq.le)
  rw [div_eq_div_iff (hD p₁ h₁).ne' (hD p₂ h₂).ne'] at heq
  have : (p₁ - p₂) * q = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · exact absurd h hq.ne'

theorem more_compute_beats_better {p p' : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hp'1 : p' < 1)
    (k : ℕ) : ∃ k', searchSuccess p' k < searchSuccess p k' := by
  have hlt : searchSuccess p' k < 1 := by
    unfold searchSuccess
    have : 0 < (1 - p') ^ k := pow_pos (by linarith) k
    linarith
  exact ((searchSuccess_tendsto_one hp0 hp1).eventually (lt_mem_nhds hlt)).exists

theorem searchSuccess_injOn {k : ℕ} (hk : k ≠ 0) :
    Set.InjOn (fun p => searchSuccess p k) (Set.Iic 1) := by
  intro p hp q hq h
  simp only [searchSuccess] at h
  have h' : (1 - p) ^ k = (1 - q) ^ k := by linarith
  have hp' : 0 ≤ 1 - p := by simp only [Set.mem_Iic] at hp; linarith
  have hq' : 0 ≤ 1 - q := by simp only [Set.mem_Iic] at hq; linarith
  have := (pow_left_inj₀ hp' hq' hk).1 h'
  linarith

noncomputable def share (W T : ℝ) : ℝ := W / T

noncomputable def snr (W T : ℝ) : ℝ := W / (T - W)

theorem share_lt_iff {W T W' T' : ℝ} (hW : 0 < W) (hT : 0 < T) (hT' : 0 < T') :
    share W' T' < share W T ↔ W' / W < T' / T := by
  unfold share
  rw [div_lt_div_iff₀ hT' hT, div_lt_div_iff₀ hW hT]
  constructor <;> intro h <;> linarith

theorem tao_toy_counts_rise_share_falls :
    (90 : ℝ) < 500 ∧ (100 : ℝ) < 5000 ∧
    share 90 100 = 9 / 10 ∧ share 500 5000 = 1 / 10 ∧ share 500 5000 < share 90 100 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩ <;> norm_num [share]

theorem tao_toy_snr_inverts :
    snr 90 100 = 9 ∧ snr 500 5000 = 1 / 9 ∧ snr 500 5000 = (snr 90 100)⁻¹ := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [snr]

theorem curation_precision_eq {W T ε : ℝ} (hW : 0 < W) (hTW : W < T) :
    precision (W / T) 1 ε = W / (W + ε * (T - W)) := by
  have hT : 0 < T := hW.trans hTW
  unfold precision
  rw [mul_one]
  have h1 : 1 - W / T = (T - W) / T := by field_simp
  rw [h1]
  field_simp

theorem curation_requirement {W T ε π : ℝ} (hW : 0 < W) (hTW : W < T) (hε : 0 ≤ ε)
    (hπ : 0 < π) :
    π ≤ precision (W / T) 1 ε ↔ ε ≤ snr W T * ((1 - π) / π) := by
  have hT : 0 < T := hW.trans hTW
  have hp0 : 0 < W / T := div_pos hW hT
  have hp1 : W / T < 1 := (div_lt_one hT).2 hTW
  rw [precision_ge_iff hp0 hp1 one_pos hε hπ]
  have hTW' : 0 < T - W := sub_pos.2 hTW
  have : W / T * 1 * (1 - π) / ((1 - W / T) * π) = snr W T * ((1 - π) / π) := by
    unfold snr
    field_simp
  rw [this]

theorem tao_toy_curation_81 (π : ℝ) :
    snr 500 5000 * ((1 - π) / π) = snr 90 100 * ((1 - π) / π) / 81 := by
  norm_num [snr]
  ring

theorem tao_toy_light_curation :
    precision (90 / 100) 1 (1 / 2) = 18 / 19 ∧ precision (500 / 5000) 1 (1 / 2) = 2 / 11 := by
  constructor <;> norm_num [precision]

example : precision (1 / 100) (9 / 10) (1 / 10) = 1 / 12 := by norm_num [precision]

example : precision (1 / 2) (1 / 4) (3 / 4) = 1 / 4 := by norm_num [precision]

example : precision (1 / 10) 1 0 = precision (2 / 10) 1 0 ∧
    acceptRate (1 / 10) 1 0 = 1 / 10 ∧ acceptRate (2 / 10) 1 0 = 1 / 5 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [precision, acceptRate]

example : reportedRate (1 / 10) (1 / 4) = 4 / 13 := by norm_num [reportedRate, precision]

example (q : ℝ) : reportedRate 1 q = 1 := by norm_num [reportedRate, precision]

example {q : ℝ} (hq : 0 < q) : 0 < (0 : ℝ) * 1 + (1 - 0) * q ∧ reportedRate 0 q = 0 := by
  constructor
  · simpa using hq
  · norm_num [reportedRate, precision]

example : (0 : ℝ) * 1 + (1 - 0) * 0 = 0 ∧ reportedRate 0 0 = 0 := by
  constructor <;> norm_num [reportedRate, precision]

example : searchSuccess (1 / 2) 1 < searchSuccess (1 / 10) 7 := by norm_num [searchSuccess]

example : searchSuccess (1 / 2) 3 = 7 / 8 := by norm_num [searchSuccess]

example : searchSuccess ((1 / 2) * (1 / 4)) 2 = 15 / 64 ∧
    searchSuccess ((1 / 2) * (1 / 4)) 2 < 1 / 2 := by
  constructor <;> norm_num [searchSuccess]

example : searchSuccess ((1 / 2) * 1) 2 = 3 / 4 := by norm_num [searchSuccess]

example : searchSuccess ((1 / 2) * (9 / 10)) 2 = 279 / 400 ∧
    (1 / 2 : ℝ) < searchSuccess ((1 / 2) * (9 / 10)) 2 := by
  constructor <;> norm_num [searchSuccess]

end PhysProof.ProofEconomy

namespace PhysProof.ProofEconomy
assert_no_sorry precision_eq_div_acceptRate
assert_no_sorry precision_sound
assert_no_sorry sound_filter_erases_base_rate
assert_no_sorry acceptRate_injective_iff
assert_no_sorry sound_acceptRate_injective
assert_no_sorry precision_uninformative
assert_no_sorry base_lt_precision_iff
assert_no_sorry precision_lt_base_iff
assert_no_sorry precision_tendsto_zero_of_rare
assert_no_sorry precision_ge_iff
assert_no_sorry searchSuccess_tendsto_one
assert_no_sorry searchSuccess_incomplete_tendsto_one
assert_no_sorry base_lt_searchSuccess
assert_no_sorry jagged_capability
assert_no_sorry success_only_reporting
assert_no_sorry success_only_reporting_uninformative
assert_no_sorry le_reportedRate
assert_no_sorry reportedRate_eq_iff_full
assert_no_sorry reportedRate_injOn
assert_no_sorry more_compute_beats_better
assert_no_sorry searchSuccess_injOn
assert_no_sorry share_lt_iff
assert_no_sorry tao_toy_counts_rise_share_falls
assert_no_sorry tao_toy_snr_inverts
assert_no_sorry curation_precision_eq
assert_no_sorry curation_requirement
assert_no_sorry tao_toy_curation_81
assert_no_sorry tao_toy_light_curation
assert_pure_kernel precision_eq_div_acceptRate
assert_pure_kernel precision_sound
assert_pure_kernel sound_filter_erases_base_rate
assert_pure_kernel acceptRate_injective_iff
assert_pure_kernel sound_acceptRate_injective
assert_pure_kernel precision_uninformative
assert_pure_kernel base_lt_precision_iff
assert_pure_kernel precision_lt_base_iff
assert_pure_kernel precision_tendsto_zero_of_rare
assert_pure_kernel precision_ge_iff
assert_pure_kernel searchSuccess_tendsto_one
assert_pure_kernel searchSuccess_incomplete_tendsto_one
assert_pure_kernel base_lt_searchSuccess
assert_pure_kernel jagged_capability
assert_pure_kernel success_only_reporting
assert_pure_kernel success_only_reporting_uninformative
assert_pure_kernel le_reportedRate
assert_pure_kernel reportedRate_eq_iff_full
assert_pure_kernel reportedRate_injOn
assert_pure_kernel more_compute_beats_better
assert_pure_kernel searchSuccess_injOn
assert_pure_kernel share_lt_iff
assert_pure_kernel tao_toy_counts_rise_share_falls
assert_pure_kernel tao_toy_snr_inverts
assert_pure_kernel curation_precision_eq
assert_pure_kernel curation_requirement
assert_pure_kernel tao_toy_curation_81
assert_pure_kernel tao_toy_light_curation
end PhysProof.ProofEconomy
