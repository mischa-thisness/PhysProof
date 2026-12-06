import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Problem Renewal (the renewable cycle as a geometric series) — A two-parameter model of Tao's renewable cycle (Math 2.0, slides 16–19). Companion paper: Math 2.0, Compiled. -/

set_option linter.style.longLine false

namespace PhysProof.ProofEconomy

open Filter Topology

def renewalRatio (s r : ℝ) : ℝ := 1 - s * (1 - r)

noncomputable def pool (P₀ s r : ℝ) (t : ℕ) : ℝ := P₀ * renewalRatio s r ^ t

noncomputable def harvest (P₀ s r : ℝ) (t : ℕ) : ℝ := s * pool P₀ s r t

theorem pool_zero (P₀ s r : ℝ) : pool P₀ s r 0 = P₀ := by simp [pool]

theorem pool_succ (P₀ s r : ℝ) (t : ℕ) :
    pool P₀ s r (t + 1) = pool P₀ s r t - harvest P₀ s r t + r * harvest P₀ s r t := by
  simp only [harvest, pool, renewalRatio, pow_succ]
  ring

theorem harvest_eq (P₀ s r : ℝ) : harvest P₀ s r = fun t => (s * P₀) * renewalRatio s r ^ t := by
  funext t
  simp only [harvest, pool]
  ring

theorem harvest_hasSum {P₀ s r : ℝ} (h₀ : 0 < s * (1 - r)) (h₂ : s * (1 - r) < 2) :
    HasSum (harvest P₀ s r) (P₀ / (1 - r)) := by
  have habs : |renewalRatio s r| < 1 := by
    rw [abs_lt]; unfold renewalRatio; constructor <;> linarith
  have hg := (hasSum_geometric_of_abs_lt_one habs).mul_left (s * P₀)
  have hs : s ≠ 0 := by rintro rfl; simp at h₀
  have hr : 1 - r ≠ 0 := by intro h; rw [h, mul_zero] at h₀; exact lt_irrefl _ h₀
  rw [harvest_eq]
  convert hg using 1
  unfold renewalRatio
  field_simp
  ring

theorem lifetime_yield_eq {P₀ s r : ℝ} (h₀ : 0 < s * (1 - r)) (h₂ : s * (1 - r) < 2) :
    ∑' t, harvest P₀ s r t = P₀ / (1 - r) :=
  (harvest_hasSum h₀ h₂).tsum_eq

theorem lifetime_yield_independent_of_speed {P₀ s s' r : ℝ}
    (h₀ : 0 < s * (1 - r)) (h₂ : s * (1 - r) < 2)
    (h₀' : 0 < s' * (1 - r)) (h₂' : s' * (1 - r) < 2) :
    ∑' t, harvest P₀ s r t = ∑' t, harvest P₀ s' r t := by
  rw [lifetime_yield_eq h₀ h₂, lifetime_yield_eq h₀' h₂']

theorem conservation_with_inflow {r : ℝ} (P h I : ℕ → ℝ)
    (hrec : ∀ t, P (t + 1) = P t - h t + r * h t + I t) (n : ℕ) :
    (1 - r) * ∑ t ∈ Finset.range n, h t = P 0 + ∑ t ∈ Finset.range n, I t - P n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih, hrec n]
    ring

theorem conservation {r : ℝ} (P h : ℕ → ℝ)
    (hrec : ∀ t, P (t + 1) = P t - h t + r * h t) (n : ℕ) :
    (1 - r) * ∑ t ∈ Finset.range n, h t = P 0 - P n := by
  have := conservation_with_inflow (r := r) P h (fun _ => 0) (fun t => by rw [hrec t]; ring) n
  simpa using this

theorem cumulative_harvest_eq (P₀ s r : ℝ) (n : ℕ) :
    (1 - r) * ∑ t ∈ Finset.range n, harvest P₀ s r t = P₀ - pool P₀ s r n := by
  rw [conservation (pool P₀ s r) (harvest P₀ s r) (pool_succ P₀ s r) n, pool_zero]

theorem lifetime_yield_of_drain {r : ℝ} (hr : r ≠ 1) (P h : ℕ → ℝ)
    (hrec : ∀ t, P (t + 1) = P t - h t + r * h t) (hP : Tendsto P atTop (𝓝 0)) :
    Tendsto (fun n => ∑ t ∈ Finset.range n, h t) atTop (𝓝 (P 0 / (1 - r))) := by
  have h1r : (1 - r) ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  have hform : ∀ n, ∑ t ∈ Finset.range n, h t = (P 0 - P n) / (1 - r) := by
    intro n
    rw [eq_div_iff h1r, mul_comm]
    exact conservation P h hrec n
  simp_rw [hform]
  have : Tendsto (fun n => (P 0 - P n) / (1 - r)) atTop (𝓝 ((P 0 - 0) / (1 - r))) :=
    ((tendsto_const_nhds.sub hP).div_const (1 - r))
  simpa using this

theorem lifetime_yield_of_drain_hasSum {r : ℝ} (hr : r ≠ 1) (P h : ℕ → ℝ)
    (hrec : ∀ t, P (t + 1) = P t - h t + r * h t) (hP : Tendsto P atTop (𝓝 0))
    (hh : ∀ t, 0 ≤ h t) :
    HasSum h (P 0 / (1 - r)) :=
  (hasSum_iff_tendsto_nat_of_nonneg hh _).mpr (lifetime_yield_of_drain hr P h hrec hP)

theorem drain_without_hasSum :
    ∃ P h : ℕ → ℝ, (∀ t, P (t + 1) = P t - h t + 0 * h t) ∧
      Tendsto P atTop (𝓝 0) ∧ ¬ Summable h := by
  set h : ℕ → ℝ := fun t => (-1) ^ t * (1 / ((t : ℝ) + 1)) with hh
  have hanti : Antitone (fun t : ℕ => 1 / ((t : ℝ) + 1)) := by
    intro a b hab
    apply one_div_le_one_div_of_le
    · positivity
    · exact_mod_cast Nat.add_le_add_right hab 1
  have hlim : Tendsto (fun t : ℕ => 1 / ((t : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨l, hl⟩ := hanti.tendsto_alternating_series_of_tendsto_zero hlim
  refine ⟨fun n => l - ∑ t ∈ Finset.range n, h t, h, ?_, ?_, ?_⟩
  · intro t
    simp only [Finset.sum_range_succ]
    ring
  · have := (tendsto_const_nhds (x := l)).sub hl
    rw [sub_self] at this
    exact this
  · intro hs
    have habs := hs.abs
    have : Summable (fun t : ℕ => 1 / ((t : ℝ) + 1)) := by
      refine habs.congr (fun t => ?_)
      simp only [hh, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact abs_of_pos (by positivity)
    have h3 : Summable (fun n : ℕ => 1 / (n : ℝ)) :=
      (summable_nat_add_iff 1).mp (by simpa [Nat.cast_add, Nat.cast_one] using this)
    exact Real.not_summable_one_div_natCast h3

theorem faster_ahead_at_every_step {P₀ s s' r : ℝ} (hP : 0 ≤ P₀) (hr : r < 1)
    (hss : s ≤ s') (h1' : s' * (1 - r) ≤ 1) (n : ℕ) :
    ∑ t ∈ Finset.range n, harvest P₀ s r t ≤ ∑ t ∈ Finset.range n, harvest P₀ s' r t := by
  have h1r : 0 < 1 - r := by linarith
  have hq' : 0 ≤ renewalRatio s' r := by unfold renewalRatio; linarith
  have hqq : renewalRatio s' r ≤ renewalRatio s r := by
    unfold renewalRatio; nlinarith
  have hpow : renewalRatio s' r ^ n ≤ renewalRatio s r ^ n := pow_le_pow_left₀ hq' hqq n
  have key : (1 - r) * ∑ t ∈ Finset.range n, harvest P₀ s r t ≤
      (1 - r) * ∑ t ∈ Finset.range n, harvest P₀ s' r t := by
    rw [cumulative_harvest_eq, cumulative_harvest_eq]
    simp only [pool]
    nlinarith [mul_le_mul_of_nonneg_left hpow hP]
  exact le_of_mul_le_mul_left key h1r

theorem faster_strictly_ahead {P₀ s s' r : ℝ} (hP : 0 < P₀) (hr : r < 1)
    (hss : s < s') (h1' : s' * (1 - r) ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    ∑ t ∈ Finset.range n, harvest P₀ s r t < ∑ t ∈ Finset.range n, harvest P₀ s' r t := by
  have h1r : 0 < 1 - r := by linarith [hr]
  have hq' : 0 ≤ renewalRatio s' r := by unfold renewalRatio; linarith [h1']
  have hqq : renewalRatio s' r < renewalRatio s r := by
    unfold renewalRatio; nlinarith [hss, h1r]
  have hpow : renewalRatio s' r ^ n < renewalRatio s r ^ n :=
    pow_lt_pow_left₀ hqq hq' (Nat.one_le_iff_ne_zero.mp hn)
  have key : (1 - r) * ∑ t ∈ Finset.range n, harvest P₀ s r t <
      (1 - r) * ∑ t ∈ Finset.range n, harvest P₀ s' r t := by
    rw [cumulative_harvest_eq, cumulative_harvest_eq]
    simp only [pool]
    nlinarith [mul_lt_mul_of_pos_left hpow hP]
  exact lt_of_mul_lt_mul_left key h1r.le

theorem faster_behind_in_alternating_band :
    ∑ t ∈ Finset.range 2, harvest 1 (3 / 2) 0 t < ∑ t ∈ Finset.range 2, harvest 1 1 0 t := by
  simp [Finset.sum_range_succ, harvest, pool, renewalRatio]
  norm_num

theorem discounted_hasSum {P₀ s r δ : ℝ} (h : |δ * renewalRatio s r| < 1) :
    HasSum (fun t => δ ^ t * harvest P₀ s r t) (s * P₀ / (1 - δ * renewalRatio s r)) := by
  have hg := (hasSum_geometric_of_abs_lt_one h).mul_left (s * P₀)
  convert hg using 1
  · funext t; rw [harvest_eq]; simp only [mul_pow]; ring
  · exact div_eq_mul_inv _ _

theorem discounted_closed_strictMono_speed {P₀ s s' r δ : ℝ} (hP : 0 < P₀)
    (hδ1 : δ < 1) (hss : s < s')
    (hD : 0 < 1 - δ * renewalRatio s r) (hD' : 0 < 1 - δ * renewalRatio s' r) :
    s * P₀ / (1 - δ * renewalRatio s r) < s' * P₀ / (1 - δ * renewalRatio s' r) := by
  unfold renewalRatio at *
  rw [div_lt_div_iff₀ hD hD']
  nlinarith [mul_pos (mul_pos hP (sub_pos.2 hss)) (sub_pos.2 hδ1)]

theorem discounted_yield_strictMono_speed {P₀ s s' r δ : ℝ} (hP : 0 < P₀)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hss : s < s')
    (h₀ : 0 < s * (1 - r)) (h₂ : s * (1 - r) < 2)
    (h₀' : 0 < s' * (1 - r)) (h₂' : s' * (1 - r) < 2) :
    ∑' t, δ ^ t * harvest P₀ s r t < ∑' t, δ ^ t * harvest P₀ s' r t := by
  have hab : ∀ {u : ℝ}, 0 < u * (1 - r) → u * (1 - r) < 2 →
      |δ * renewalRatio u r| < 1 := by
    intro u hu0 hu2
    unfold renewalRatio
    rw [abs_mul, abs_of_pos hδ0]
    have hu : |1 - u * (1 - r)| < 1 := by rw [abs_lt]; constructor <;> linarith
    calc δ * |1 - u * (1 - r)| < 1 * 1 := mul_lt_mul'' hδ1 hu hδ0.le (abs_nonneg _)
      _ = 1 := by ring
  have hpos : ∀ {u : ℝ}, 0 < u * (1 - r) → u * (1 - r) < 2 →
      0 < 1 - δ * renewalRatio u r := by
    intro u hu0 hu2
    linarith [(abs_lt.mp (hab hu0 hu2)).2]
  rw [(discounted_hasSum (P₀ := P₀) (hab h₀ h₂)).tsum_eq,
    (discounted_hasSum (P₀ := P₀) (hab h₀' h₂')).tsum_eq]
  exact discounted_closed_strictMono_speed hP hδ1 hss (hpos h₀ h₂) (hpos h₀' h₂')

noncomputable def poolA (P₀ s r a : ℝ) (t : ℕ) : ℝ := P₀ * (renewalRatio s r + a) ^ t

noncomputable def harvestA (P₀ s r a : ℝ) (t : ℕ) : ℝ := s * poolA P₀ s r a t

theorem poolA_succ (P₀ s r a : ℝ) (t : ℕ) :
    poolA P₀ s r a (t + 1) =
      poolA P₀ s r a t - harvestA P₀ s r a t + r * harvestA P₀ s r a t
        + a * poolA P₀ s r a t := by
  simp only [poolA, harvestA, renewalRatio, pow_succ]; ring

theorem harvestA_hasSum {P₀ s r a : ℝ} (h₀ : 0 < s * (1 - r) - a)
    (h₂ : s * (1 - r) - a < 2) :
    HasSum (harvestA P₀ s r a) (s * P₀ / (s * (1 - r) - a)) := by
  have habs : |renewalRatio s r + a| < 1 := by
    rw [abs_lt]; unfold renewalRatio; constructor <;> linarith [h₀, h₂]
  have hg := (hasSum_geometric_of_abs_lt_one habs).mul_left (s * P₀)
  have hne : 1 - (renewalRatio s r + a) = s * (1 - r) - a := by unfold renewalRatio; ring
  rw [hne] at hg
  convert hg using 1
  · funext t; simp only [harvestA, poolA]; ring
  · exact div_eq_mul_inv _ _

theorem attempt_effective_renewal {P₀ s r a : ℝ} (hs : s ≠ 0) :
    s * P₀ / (s * (1 - r) - a) = P₀ / (1 - (r + a / s)) := by
  have h2 : 1 - (r + a / s) = (s * (1 - r) - a) / s := by field_simp [hs]; ring
  rw [h2, div_div_eq_mul_div, mul_comm]

theorem attempt_renewal_speed_hurts {P₀ s s' r a : ℝ} (hP : 0 < P₀) (ha : 0 < a)
    (hss : s < s') (h₀ : 0 < s * (1 - r) - a) (h₀' : 0 < s' * (1 - r) - a) :
    s' * P₀ / (s' * (1 - r) - a) < s * P₀ / (s * (1 - r) - a) := by
  rw [div_lt_div_iff₀ h₀' h₀]
  nlinarith [mul_pos (mul_pos hP ha) (sub_pos.2 hss)]

theorem attempt_lifetime_yield_strictAnti_speed {P₀ s s' r a : ℝ} (hP : 0 < P₀)
    (ha : 0 < a) (hss : s < s')
    (h₀ : 0 < s * (1 - r) - a) (h₂ : s * (1 - r) - a < 2)
    (h₀' : 0 < s' * (1 - r) - a) (h₂' : s' * (1 - r) - a < 2) :
    ∑' t, harvestA P₀ s' r a t < ∑' t, harvestA P₀ s r a t := by
  rw [(harvestA_hasSum h₀' h₂').tsum_eq, (harvestA_hasSum h₀ h₂).tsum_eq]
  exact attempt_renewal_speed_hurts hP ha hss h₀ h₀'

theorem attempt_closed_lt_iff {P₀ s s' r a a' : ℝ} (hP : 0 < P₀) (hs : 0 < s)
    (hs' : 0 < s') (h₀ : 0 < s * (1 - r) - a) (h₀' : 0 < s' * (1 - r) - a') :
    s' * P₀ / (s' * (1 - r) - a') < s * P₀ / (s * (1 - r) - a) ↔ a' / s' < a / s := by
  rw [div_lt_div_iff₀ h₀' h₀, div_lt_div_iff₀ hs' hs, ← sub_pos, ← sub_pos (a := a * s')]
  have hgap : s * P₀ * (s' * (1 - r) - a') - s' * P₀ * (s * (1 - r) - a) =
      P₀ * (a * s' - a' * s) := by ring
  rw [hgap]
  exact mul_pos_iff_of_pos_left hP

theorem attempt_renewable_iff {P₀ s r a : ℝ} (hP : 0 < P₀) :
    (∀ t, poolA P₀ s r a t ≤ poolA P₀ s r a (t + 1)) ↔ s * (1 - r) ≤ a := by
  constructor
  · intro h
    have h0 := h 0
    simp only [poolA, pow_zero, zero_add, pow_one, mul_one, renewalRatio] at h0
    have : 0 ≤ P₀ * (a - s * (1 - r)) := by linarith [h0]
    have := nonneg_of_mul_nonneg_right this hP
    linarith
  · intro h t
    have hq : 1 ≤ renewalRatio s r + a := by unfold renewalRatio; linarith [h]
    have hpow : 0 ≤ P₀ * (renewalRatio s r + a) ^ t :=
      mul_nonneg hP.le (pow_nonneg (by linarith) t)
    simp only [poolA, pow_succ]
    nlinarith [hpow, hq]

theorem physicalA_iff {P₀ s r a : ℝ} (hP : 0 < P₀) :
    (∀ t, 0 ≤ harvestA P₀ s r a t ∧ harvestA P₀ s r a t ≤ poolA P₀ s r a t ∧
      0 ≤ poolA P₀ s r a t) ↔
      0 ≤ s ∧ s ≤ 1 ∧ s * (1 - r) - a ≤ 1 := by
  constructor
  · intro h
    obtain ⟨h0, h1, _⟩ := h 0
    obtain ⟨_, _, hp1⟩ := h 1
    simp only [harvestA, poolA, pow_zero, mul_one, pow_one, renewalRatio] at h0 h1 hp1
    refine ⟨nonneg_of_mul_nonneg_left h0 hP, by nlinarith, ?_⟩
    have := nonneg_of_mul_nonneg_right hp1 hP
    linarith
  · rintro ⟨hs0, hs1, h⟩ t
    have hq : 0 ≤ renewalRatio s r + a := by unfold renewalRatio; linarith
    have hp : 0 ≤ poolA P₀ s r a t := mul_nonneg hP.le (pow_nonneg hq t)
    refine ⟨mul_nonneg hs0 hp, ?_, hp⟩
    simp only [harvestA]
    nlinarith

theorem renewal_beats_speed {P₀ r r' : ℝ} (hP : 0 < P₀) (hr : r' < r) (hr1 : r < 1) :
    P₀ / (1 - r') < P₀ / (1 - r) :=
  div_lt_div_of_pos_left hP (by linarith) (by linarith)

theorem lifetime_yield_strictMono_stock {P₀ P₀' s s' r : ℝ} (hr : r < 1) (hPP : P₀ < P₀')
    (h₀ : 0 < s * (1 - r)) (h₂ : s * (1 - r) < 2)
    (h₀' : 0 < s' * (1 - r)) (h₂' : s' * (1 - r) < 2) :
    ∑' t, harvest P₀ s r t < ∑' t, harvest P₀' s' r t := by
  rw [lifetime_yield_eq h₀ h₂, lifetime_yield_eq h₀' h₂']
  exact div_lt_div_of_pos_right hPP (by linarith)

theorem fast_low_renewal_crossover {P₀ s s' r r' : ℝ} (hP : 0 < P₀) (hs : s < s')
    (hr : r' < r) (hr1 : r < 1)
    (h₀ : 0 < s * (1 - r)) (h₂ : s * (1 - r) < 2)
    (h₀' : 0 < s' * (1 - r')) (h₂' : s' * (1 - r') < 2) :
    harvest P₀ s r 0 < harvest P₀ s' r' 0 ∧
    ∑' t, harvest P₀ s' r' t < ∑' t, harvest P₀ s r t := by
  refine ⟨?_, ?_⟩
  · simp only [harvest, pool, pow_zero, mul_one]
    exact mul_lt_mul_of_pos_right hs hP
  · rw [lifetime_yield_eq h₀ h₂, lifetime_yield_eq h₀' h₂']
    exact renewal_beats_speed hP hr hr1

theorem fast_harvester_eventually_trails {P₀ s s' r r' : ℝ} (hP : 0 < P₀)
    (hr : r' < r) (hr1 : r < 1)
    (h₀ : 0 < s * (1 - r)) (h₂ : s * (1 - r) < 2)
    (h₀' : 0 < s' * (1 - r')) (h₂' : s' * (1 - r') < 2) :
    ∀ᶠ n in atTop, ∑ t ∈ Finset.range n, harvest P₀ s' r' t <
      ∑ t ∈ Finset.range n, harvest P₀ s r t :=
  (harvest_hasSum h₀' h₂').tendsto_sum_nat.eventually_lt (harvest_hasSum h₀ h₂).tendsto_sum_nat
    (renewal_beats_speed hP hr hr1)

theorem contamination_yield_lt_stock {P₀ r : ℝ} (hP : 0 < P₀) (hr : r < 0) :
    P₀ / (1 - r) < P₀ := by
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

theorem contamination_lifetime_yield_lt_stock {P₀ s r : ℝ} (hP : 0 < P₀) (hr : r < 0)
    (h₀ : 0 < s * (1 - r)) (h₂ : s * (1 - r) < 2) :
    ∑' t, harvest P₀ s r t < P₀ := by
  rw [lifetime_yield_eq h₀ h₂]
  exact contamination_yield_lt_stock hP hr

theorem mining_yield_eq_stock (P₀ : ℝ) : P₀ / (1 - 0) = P₀ := by simp

theorem mining_lifetime_yield_eq_stock {P₀ s : ℝ} (h₀ : 0 < s) (h₂ : s < 2) :
    ∑' t, harvest P₀ s 0 t = P₀ := by
  rw [lifetime_yield_eq (by rw [sub_zero, mul_one]; exact h₀) (by rw [sub_zero, mul_one]; exact h₂)]
  exact mining_yield_eq_stock P₀

theorem pool_tendsto_zero {P₀ s r : ℝ} (h₀ : 0 < s * (1 - r)) (h₂ : s * (1 - r) < 2) :
    Tendsto (pool P₀ s r) atTop (𝓝 0) := by
  have habs : |renewalRatio s r| < 1 := by
    rw [abs_lt]; unfold renewalRatio; constructor <;> linarith
  have := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs).const_mul P₀
  convert this using 1 <;> first | rfl | simp

theorem renewable_pool_constant (P₀ s : ℝ) (t : ℕ) : pool P₀ s 1 t = P₀ := by
  simp [pool, renewalRatio]

theorem renewable_cumulative_unbounded {P₀ s : ℝ} (hP : 0 < P₀) (hs : 0 < s) (B : ℝ) :
    ∃ n : ℕ, B < ∑ t ∈ Finset.range n, harvest P₀ s 1 t := by
  have hsum : ∀ n : ℕ, ∑ t ∈ Finset.range n, harvest P₀ s 1 t = n * (s * P₀) := by
    intro n
    simp [harvest, renewable_pool_constant]
  obtain ⟨n, hn⟩ := exists_nat_gt (B / (s * P₀))
  refine ⟨n, ?_⟩
  rw [hsum]
  have hsP : 0 < s * P₀ := mul_pos hs hP
  rwa [div_lt_iff₀ hsP] at hn

theorem harvest_summable_iff {P₀ s r : ℝ} (hsP : s * P₀ ≠ 0) :
    Summable (harvest P₀ s r) ↔ 0 < s * (1 - r) ∧ s * (1 - r) < 2 := by
  rw [harvest_eq, summable_mul_left_iff hsP, summable_geometric_iff_norm_lt_one,
    Real.norm_eq_abs, abs_lt]
  unfold renewalRatio
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem not_summable_at_lower_edge : ¬ Summable (harvest 1 1 1) := by
  rw [harvest_summable_iff (by norm_num)]
  norm_num

theorem not_summable_at_upper_edge : ¬ Summable (harvest 1 1 (-1)) := by
  rw [harvest_summable_iff (by norm_num)]
  norm_num

theorem pool_nonneg_iff {P₀ s r : ℝ} (hP : 0 < P₀) :
    (∀ t, 0 ≤ pool P₀ s r t) ↔ s * (1 - r) ≤ 1 := by
  constructor
  · intro h
    have h1 := h 1
    simp only [pool, pow_one, renewalRatio] at h1
    have : 0 ≤ 1 - s * (1 - r) := nonneg_of_mul_nonneg_right (by linarith [h1]) hP
    linarith
  · intro h t
    exact mul_nonneg hP.le (pow_nonneg (by unfold renewalRatio; linarith) t)

theorem summable_and_nonneg_iff {P₀ s r : ℝ} (hP : 0 < P₀) (hs : s ≠ 0) :
    (Summable (harvest P₀ s r) ∧ ∀ t, 0 ≤ pool P₀ s r t) ↔
      0 < s * (1 - r) ∧ s * (1 - r) ≤ 1 := by
  rw [harvest_summable_iff (mul_ne_zero hs hP.ne'), pool_nonneg_iff hP]
  constructor
  · rintro ⟨⟨h0, _⟩, h1⟩; exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩; exact ⟨⟨h0, by linarith⟩, h1⟩

theorem formula_outlives_physics :
    ¬ (∀ t, 0 ≤ pool 1 1 (-1 / 2) t) ∧ HasSum (harvest 1 1 (-1 / 2)) (1 / (1 - (-1 / 2))) := by
  refine ⟨?_, harvest_hasSum (by norm_num) (by norm_num)⟩
  rw [pool_nonneg_iff one_pos]
  norm_num

theorem nonneg_pool_without_summability :
    (∀ t, 0 ≤ pool 1 1 1 t) ∧ ¬ Summable (harvest 1 1 1) :=
  ⟨(pool_nonneg_iff one_pos).mpr (by norm_num), not_summable_at_lower_edge⟩

theorem summable_with_negative_pool {P₀ s r : ℝ} (hP : 0 < P₀)
    (h₁ : 1 < s * (1 - r)) (h₂ : s * (1 - r) < 2) :
    ¬ (∀ t, 0 ≤ pool P₀ s r t) ∧ HasSum (harvest P₀ s r) (P₀ / (1 - r)) := by
  refine ⟨?_, harvest_hasSum (by linarith) h₂⟩
  rw [pool_nonneg_iff hP]
  exact not_le.mpr h₁

theorem nonneg_pool_not_summable_of_nonpos {P₀ s r : ℝ} (hP : 0 < P₀) (hs : s ≠ 0)
    (h : s * (1 - r) ≤ 0) :
    (∀ t, 0 ≤ pool P₀ s r t) ∧ ¬ Summable (harvest P₀ s r) := by
  refine ⟨(pool_nonneg_iff hP).mpr (by linarith), fun hsum => ?_⟩
  have h0 := ((harvest_summable_iff (mul_ne_zero hs hP.ne')).mp hsum).1
  linarith

theorem zero_speed_hasSum (P₀ r : ℝ) : HasSum (harvest P₀ 0 r) 0 := by
  have h0 : harvest P₀ 0 r = fun _ => 0 := by
    funext t
    simp only [harvest, zero_mul]
  rw [h0]
  exact hasSum_zero

theorem physical_iff {P₀ s r : ℝ} (hP : 0 < P₀) :
    (∀ t, 0 ≤ harvest P₀ s r t ∧ harvest P₀ s r t ≤ pool P₀ s r t ∧ 0 ≤ pool P₀ s r t) ↔
      0 ≤ s ∧ s ≤ 1 ∧ s * (1 - r) ≤ 1 := by
  constructor
  · intro h
    obtain ⟨h0, h1, _⟩ := h 0
    simp only [harvest, pool_zero] at h0 h1
    refine ⟨nonneg_of_mul_nonneg_left h0 hP, ?_, (pool_nonneg_iff hP).mp fun t => (h t).2.2⟩
    nlinarith
  · rintro ⟨hs0, hs1, h⟩ t
    have hp : 0 ≤ pool P₀ s r t := (pool_nonneg_iff hP).mpr h t
    refine ⟨mul_nonneg hs0 hp, ?_, hp⟩
    simp only [harvest]
    nlinarith

example : ∑' t, harvest 100 (1 / 10) (1 / 2) t = 200 ∧ ∑' t, harvest 100 (9 / 10) (1 / 2) t = 200 := by
  constructor
  · rw [lifetime_yield_eq (by norm_num) (by norm_num)]; norm_num
  · rw [lifetime_yield_eq (by norm_num) (by norm_num)]; norm_num

example : ∑ t ∈ Finset.range 3, harvest 100 (1 / 10) (1 / 2) t ≤
    ∑ t ∈ Finset.range 3, harvest 100 (9 / 10) (1 / 2) t :=
  faster_ahead_at_every_step (by norm_num) (by norm_num) (by norm_num) (by norm_num) 3

example : ∑ t ∈ Finset.range 3, harvest 100 (1 / 10) (1 / 2) t <
    ∑ t ∈ Finset.range 3, harvest 100 (9 / 10) (1 / 2) t :=
  faster_strictly_ahead (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : ∑' t, (1 / 2 : ℝ) ^ t * harvest 1 (1 / 2) 0 t = 2 / 3 ∧
    ∑' t, (1 / 2 : ℝ) ^ t * harvest 1 1 0 t = 1 ∧
    ∑' t, harvest 1 (1 / 2) 0 t = ∑' t, harvest 1 1 0 t := by
  refine ⟨?_, ?_, ?_⟩
  · rw [(discounted_hasSum (P₀ := 1) (s := 1 / 2) (r := 0) (δ := 1 / 2)
      (by norm_num [renewalRatio, abs_of_pos])).tsum_eq]
    norm_num [renewalRatio]
  · rw [(discounted_hasSum (P₀ := 1) (s := 1) (r := 0) (δ := 1 / 2)
      (by norm_num [renewalRatio])).tsum_eq]
    norm_num [renewalRatio]
  · exact lifetime_yield_independent_of_speed (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example {P₀ s r : ℝ} (h : 0 < s * (1 - r)) :
    s * P₀ / (1 - 1 * renewalRatio s r) = P₀ / (1 - r) := by
  unfold renewalRatio
  have hs : s ≠ 0 := by rintro rfl; simp at h
  have h1 : (1 - r) ≠ 0 := by rintro h'; rw [h'] at h; simp at h
  field_simp
  ring

example (P₀ s r : ℝ) : poolA P₀ s r 0 = pool P₀ s r := by
  funext t; simp [poolA, pool]

example (P₀ s r a : ℝ) (n : ℕ) :
    (1 - r) * ∑ t ∈ Finset.range n, harvestA P₀ s r a t =
      poolA P₀ s r a 0 + ∑ t ∈ Finset.range n, a * poolA P₀ s r a t - poolA P₀ s r a n :=
  conservation_with_inflow (poolA P₀ s r a) (harvestA P₀ s r a) (fun t => a * poolA P₀ s r a t)
    (poolA_succ P₀ s r a) n

example {P₀ s r : ℝ} (h₀ : 0 < s * (1 - r)) :
    s * P₀ / (s * (1 - r) - 0) = P₀ / (1 - r) := by
  have hs : s ≠ 0 := by rintro rfl; simp at h₀
  have hr : 1 - r ≠ 0 := by intro h; rw [h, mul_zero] at h₀; exact lt_irrefl _ h₀
  field_simp
  ring

example : ∑' t, harvestA 1 (1 / 5) 0 (1 / 10) t = 2 ∧
    ∑' t, harvestA 1 (1 / 2) 0 (1 / 10) t = 5 / 4 := by
  constructor
  · rw [(harvestA_hasSum (P₀ := 1) (s := 1 / 5) (r := 0) (a := 1 / 10)
      (by norm_num) (by norm_num)).tsum_eq]
    norm_num
  · rw [(harvestA_hasSum (P₀ := 1) (s := 1 / 2) (r := 0) (a := 1 / 10)
      (by norm_num) (by norm_num)).tsum_eq]
    norm_num

example : (∀ t, 0 ≤ harvestA 1 (1 / 5) 0 (1 / 10) t ∧
      harvestA 1 (1 / 5) 0 (1 / 10) t ≤ poolA 1 (1 / 5) 0 (1 / 10) t ∧
      0 ≤ poolA 1 (1 / 5) 0 (1 / 10) t) ∧
    (∀ t, 0 ≤ harvestA 1 (1 / 2) 0 (1 / 10) t ∧
      harvestA 1 (1 / 2) 0 (1 / 10) t ≤ poolA 1 (1 / 2) 0 (1 / 10) t ∧
      0 ≤ poolA 1 (1 / 2) 0 (1 / 10) t) :=
  ⟨(physicalA_iff one_pos).mpr (by norm_num), (physicalA_iff one_pos).mpr (by norm_num)⟩

example : ∑' t, harvestA 1 (3 / 2) 0 (1 / 10) t < ∑' t, harvestA 1 1 0 (1 / 10) t ∧
    poolA 1 (3 / 2) 0 (1 / 10) 0 < harvestA 1 (3 / 2) 0 (1 / 10) 0 ∧
    ¬ (∀ t, 0 ≤ harvestA 1 (3 / 2) 0 (1 / 10) t ∧
      harvestA 1 (3 / 2) 0 (1 / 10) t ≤ poolA 1 (3 / 2) 0 (1 / 10) t ∧
      0 ≤ poolA 1 (3 / 2) 0 (1 / 10) t) := by
  refine ⟨attempt_lifetime_yield_strictAnti_speed (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_, ?_⟩
  · norm_num [harvestA, poolA]
  · rw [physicalA_iff one_pos]
    norm_num

example : ∑' t, harvestA 1 (1 / 5) 0 (1 / 10) t = 2 ∧
    ∑' t, harvestA 1 (2 / 5) 0 (1 / 5) t = 2 := by
  constructor
  · rw [(harvestA_hasSum (P₀ := 1) (s := 1 / 5) (r := 0) (a := 1 / 10)
      (by norm_num) (by norm_num)).tsum_eq]
    norm_num
  · rw [(harvestA_hasSum (P₀ := 1) (s := 2 / 5) (r := 0) (a := 1 / 5)
      (by norm_num) (by norm_num)).tsum_eq]
    norm_num

example {P₀ s r : ℝ} (h₀ : 0 < s * (1 - r)) (h₂ : s * (1 - r) < 2) :
    Tendsto (fun n => ∑ t ∈ Finset.range n, harvest P₀ s r t) atTop (𝓝 (P₀ / (1 - r))) := by
  have hr : r ≠ 1 := by rintro rfl; simp at h₀
  simpa [pool_zero] using
    lifetime_yield_of_drain hr (pool P₀ s r) (harvest P₀ s r) (pool_succ P₀ s r)
      (pool_tendsto_zero h₀ h₂)

example : pool 100 (1 / 2) (1 / 2) 1 = 75 := by norm_num [pool, renewalRatio]

end PhysProof.ProofEconomy

namespace PhysProof.ProofEconomy
assert_no_sorry pool_zero
assert_no_sorry pool_succ
assert_no_sorry harvest_eq
assert_no_sorry harvest_hasSum
assert_no_sorry lifetime_yield_eq
assert_no_sorry lifetime_yield_independent_of_speed
assert_no_sorry conservation_with_inflow
assert_no_sorry conservation
assert_no_sorry cumulative_harvest_eq
assert_no_sorry lifetime_yield_of_drain
assert_no_sorry lifetime_yield_of_drain_hasSum
assert_no_sorry drain_without_hasSum
assert_no_sorry faster_ahead_at_every_step
assert_no_sorry faster_strictly_ahead
assert_no_sorry faster_behind_in_alternating_band
assert_no_sorry discounted_hasSum
assert_no_sorry discounted_closed_strictMono_speed
assert_no_sorry discounted_yield_strictMono_speed
assert_no_sorry poolA_succ
assert_no_sorry harvestA_hasSum
assert_no_sorry attempt_effective_renewal
assert_no_sorry attempt_renewal_speed_hurts
assert_no_sorry attempt_lifetime_yield_strictAnti_speed
assert_no_sorry attempt_closed_lt_iff
assert_no_sorry attempt_renewable_iff
assert_no_sorry physicalA_iff
assert_no_sorry renewal_beats_speed
assert_no_sorry lifetime_yield_strictMono_stock
assert_no_sorry fast_low_renewal_crossover
assert_no_sorry fast_harvester_eventually_trails
assert_no_sorry contamination_yield_lt_stock
assert_no_sorry contamination_lifetime_yield_lt_stock
assert_no_sorry mining_yield_eq_stock
assert_no_sorry mining_lifetime_yield_eq_stock
assert_no_sorry pool_tendsto_zero
assert_no_sorry renewable_pool_constant
assert_no_sorry renewable_cumulative_unbounded
assert_no_sorry harvest_summable_iff
assert_no_sorry not_summable_at_lower_edge
assert_no_sorry not_summable_at_upper_edge
assert_no_sorry pool_nonneg_iff
assert_no_sorry summable_and_nonneg_iff
assert_no_sorry formula_outlives_physics
assert_no_sorry nonneg_pool_without_summability
assert_no_sorry summable_with_negative_pool
assert_no_sorry nonneg_pool_not_summable_of_nonpos
assert_no_sorry zero_speed_hasSum
assert_no_sorry physical_iff
assert_pure_kernel pool_zero
assert_pure_kernel pool_succ
assert_pure_kernel harvest_eq
assert_pure_kernel harvest_hasSum
assert_pure_kernel lifetime_yield_eq
assert_pure_kernel lifetime_yield_independent_of_speed
assert_pure_kernel conservation_with_inflow
assert_pure_kernel conservation
assert_pure_kernel cumulative_harvest_eq
assert_pure_kernel lifetime_yield_of_drain
assert_pure_kernel lifetime_yield_of_drain_hasSum
assert_pure_kernel drain_without_hasSum
assert_pure_kernel faster_ahead_at_every_step
assert_pure_kernel faster_strictly_ahead
assert_pure_kernel faster_behind_in_alternating_band
assert_pure_kernel discounted_hasSum
assert_pure_kernel discounted_closed_strictMono_speed
assert_pure_kernel discounted_yield_strictMono_speed
assert_pure_kernel poolA_succ
assert_pure_kernel harvestA_hasSum
assert_pure_kernel attempt_effective_renewal
assert_pure_kernel attempt_renewal_speed_hurts
assert_pure_kernel attempt_lifetime_yield_strictAnti_speed
assert_pure_kernel attempt_closed_lt_iff
assert_pure_kernel attempt_renewable_iff
assert_pure_kernel physicalA_iff
assert_pure_kernel renewal_beats_speed
assert_pure_kernel lifetime_yield_strictMono_stock
assert_pure_kernel fast_low_renewal_crossover
assert_pure_kernel fast_harvester_eventually_trails
assert_pure_kernel contamination_yield_lt_stock
assert_pure_kernel contamination_lifetime_yield_lt_stock
assert_pure_kernel mining_yield_eq_stock
assert_pure_kernel mining_lifetime_yield_eq_stock
assert_pure_kernel pool_tendsto_zero
assert_pure_kernel renewable_pool_constant
assert_pure_kernel renewable_cumulative_unbounded
assert_pure_kernel harvest_summable_iff
assert_pure_kernel not_summable_at_lower_edge
assert_pure_kernel not_summable_at_upper_edge
assert_pure_kernel pool_nonneg_iff
assert_pure_kernel summable_and_nonneg_iff
assert_pure_kernel formula_outlives_physics
assert_pure_kernel nonneg_pool_without_summability
assert_pure_kernel summable_with_negative_pool
assert_pure_kernel nonneg_pool_not_summable_of_nonpos
assert_pure_kernel zero_speed_hasSum
assert_pure_kernel physical_iff
end PhysProof.ProofEconomy
