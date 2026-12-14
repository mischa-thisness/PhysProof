import Mathlib.Data.Nat.Log
import Mathlib.Util.AssertNoSorry
import OAI.NumberTheory.PiExponent.Main
import PhysProof.NumberTheory.Pi.BorelNormality
import PhysProof.NumberTheory.Pi.DigitDecidability
import PhysProof.Util.AssertPureKernel

/-! Frontier Pi Irrationality Bridge — Unconditional μ(π) = 2, Flint-Hills, and discrepancy. -/

namespace PhysProof.NumberTheory.Pi

open scoped BigOperators
open Finset

theorem pi_eventual_irrationality_lower_bound :
    ∀ ν : ℝ, 2 < ν → ∃ Q : ℤ, 2 ≤ Q ∧
      ∀ p q : ℤ, Q ≤ q → (q : ℝ) ^ (-ν) ≤ |Real.pi - (p : ℝ) / (q : ℝ)| :=
  OAI.PiExponent.main.1

theorem pi_irrationalityExponent_eq_two :
    OAI.PiExponent.irrationalityExponent Real.pi = 2 :=
  OAI.PiExponent.pi_irrationalityExponent_eq_two

theorem pi_irrationality_measure_exact :
    sSup {ν : ℝ | 0 < ν ∧
      Set.Infinite {r : ℚ | 2 ≤ r.den ∧
        0 < |Real.pi - (r : ℝ)| ∧
        |Real.pi - (r : ℝ)| < (r.den : ℝ) ^ (-ν)}} = 2 :=
  OAI.PiExponent.main.2

theorem flint_hills_summable :
    Summable (fun n : ℕ =>
      1 / (((n + 1 : ℕ) : ℝ) ^ 3 * Real.sin (n + 1 : ℕ) ^ 2)) :=
  OAI.PiExponent.flint_hills_summable

theorem pi_hasEffectiveIrrationalityBound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, HasEffectiveIrrationalityBound Real.pi (2 + ε) C := by
  obtain ⟨c, hc, _, hbound⟩ :=
    OAI.PiExponent.uniform_pi_distance_of_eventual_lower_bound
      OAI.PiExponent.pi_eventual_lower_bound (ν := 2 + ε) (by linarith)
  refine ⟨c, hc, by linarith, fun p q hq => ?_⟩
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hdist : c * (q : ℝ) ^ (1 - (2 + ε)) ≤ |(q : ℝ) * Real.pi - (p : ℝ)| :=
    (hbound q hq).trans (OAI.PiExponent.integerDistance_le ((q : ℝ) * Real.pi) p)
  have hfactor : |(q : ℝ) * Real.pi - (p : ℝ)| = (q : ℝ) * |Real.pi - (p : ℝ) / (q : ℝ)| := by
    rw [show (q : ℝ) * Real.pi - (p : ℝ) = (q : ℝ) * (Real.pi - (p : ℝ) / (q : ℝ)) by
        field_simp [hqR.ne'],
      abs_mul, abs_of_pos hqR]
  have hpow : (q : ℝ) ^ (1 - (2 + ε)) = (q : ℝ) / (q : ℝ) ^ (2 + ε) := by
    rw [Real.rpow_sub hqR, Real.rpow_one]
  rw [hfactor, hpow] at hdist
  have hmul : (q : ℝ) * (c / (q : ℝ) ^ (2 + ε)) ≤ (q : ℝ) * |Real.pi - (p : ℝ) / (q : ℝ)| := by
    calc
      (q : ℝ) * (c / (q : ℝ) ^ (2 + ε)) = c * ((q : ℝ) / (q : ℝ) ^ (2 + ε)) := by ring
      _ ≤ (q : ℝ) * |Real.pi - (p : ℝ) / (q : ℝ)| := hdist
  exact le_of_mul_le_mul_left hmul hqR

theorem pi_hasEffectiveIrrationalityBound_three :
    ∃ C : ℝ, HasEffectiveIrrationalityBound Real.pi 3 C := by
  obtain ⟨C, hC⟩ := pi_hasEffectiveIrrationalityBound (ε := 1) zero_lt_one
  exact ⟨C, by simpa only [show (2 : ℝ) + 1 = 3 by norm_num] using hC⟩

theorem pi_weylSum_unconditional_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {h : ℕ}, 1 ≤ h → ∀ N : ℕ,
      ‖∑ n ∈ Finset.range N, CircleMethod.stdExp ((h : ℝ) * ((n : ℝ) * Real.pi))‖ ≤
        (h : ℝ) ^ (1 + ε) / (2 * C) := by
  obtain ⟨C, hpi⟩ := pi_hasEffectiveIrrationalityBound hε
  refine ⟨C, hpi.1, fun {h} hh N => ?_⟩
  simpa only [show 2 + ε - 1 = 1 + ε by ring] using
    norm_weylSum_nat_mul_pi_le_of_irrationalityBound hpi hh N

theorem pi_weylAvg_unconditional_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {h N : ℕ}, 1 ≤ h → 1 ≤ N →
      ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
        CircleMethod.stdExp ((h : ℝ) * ((n : ℝ) * Real.pi))‖ ≤
        (h : ℝ) ^ (1 + ε) / (2 * C * (N : ℝ)) := by
  obtain ⟨C, hpi⟩ := pi_hasEffectiveIrrationalityBound hε
  refine ⟨C, hpi.1, fun {h N} hh hN => ?_⟩
  simpa only [show 2 + ε - 1 = 1 + ε by ring] using
    norm_weylAvg_nat_mul_le_of_irrationalityBound hpi hh hN

theorem pi_intervalDiscrepancy_unconditional_power_decay {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ 1 → ∀ {N : ℕ}, 1 ≤ C * (N : ℝ) →
      intervalDiscrepancy (fun n : ℕ => (n : ℝ) * Real.pi) a b N ≤
        (Real.sqrt 2 * (1 + 16 / Real.pi ^ 2) + 2 / Real.pi) *
          (C * (N : ℝ)) ^ (-(1 / (3 + 2 * ε))) := by
  obtain ⟨C, hpi⟩ := pi_hasEffectiveIrrationalityBound hε
  refine ⟨C, hpi.1, fun {a b} ha hab hb {N} hCN => ?_⟩
  simpa only [show 2 * (2 + ε) - 1 = 3 + 2 * ε by ring] using
    intervalDiscrepancy_nat_mul_pi_power_decay hpi ha hab hb hCN

private lemma integerDistance_le_distInt (x : ℝ) :
    OAI.PiExponent.integerDistance x ≤ Real.distInt x := by
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq x
  rw [hm]
  exact OAI.PiExponent.integerDistance_le x m

private lemma norm_weylAvg_nat_mul_pi_le_inv_dist {h N : ℕ} (hh : 1 ≤ h) (hN : 1 ≤ N) :
    ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, CircleMethod.stdExp ((h : ℝ) * ((n : ℝ) * Real.pi))‖ ≤
      1 / (2 * (N : ℝ) * OAI.PiExponent.integerDistance ((h : ℝ) * Real.pi)) := by
  set θ : ℝ := (h : ℝ) * Real.pi
  have hhpos : 0 < h := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdist_oai_pos : 0 < OAI.PiExponent.integerDistance θ :=
    OAI.PiExponent.integerDistance_mul_pos irrational_pi hhpos
  have hdist_le : OAI.PiExponent.integerDistance θ ≤ Real.distInt θ :=
    integerDistance_le_distInt θ
  have hdist_pos : 0 < Real.distInt θ := lt_of_lt_of_le hdist_oai_pos hdist_le
  have h4 := CircleMethod.four_mul_distInt_le_norm_stdExp_sub_one θ
  have hne1 : CircleMethod.stdExp θ ≠ 1 := fun he => by
    rw [he, sub_self, norm_zero] at h4
    linarith
  have hgeom :
      ∑ n ∈ Finset.range N, CircleMethod.stdExp ((h : ℝ) * ((n : ℝ) * Real.pi)) =
        ∑ n ∈ Finset.range N, CircleMethod.stdExp θ ^ n := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← CircleMethod.stdExp_nat_mul]
    congr 1
    dsimp only [θ]
    ring
  have hsum_le :
      ‖∑ n ∈ Finset.range N, CircleMethod.stdExp ((h : ℝ) * ((n : ℝ) * Real.pi))‖ ≤
        (2 * OAI.PiExponent.integerDistance θ)⁻¹ := by
    rw [hgeom, geom_sum_eq hne1, norm_div]
    have hnum : ‖CircleMethod.stdExp θ ^ N - 1‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by norm_num [norm_pow, CircleMethod.norm_stdExp])
    have hstep1 : ‖CircleMethod.stdExp θ ^ N - 1‖ / ‖CircleMethod.stdExp θ - 1‖ ≤
        (2 * Real.distInt θ)⁻¹ :=
      (div_le_div₀ zero_le_two hnum (by positivity) h4).trans_eq (by field_simp; ring)
    exact hstep1.trans (inv_anti₀ (by positivity) (by linarith))
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc
    (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.range N, CircleMethod.stdExp ((h : ℝ) * ((n : ℝ) * Real.pi))‖
        ≤ (N : ℝ)⁻¹ * (2 * OAI.PiExponent.integerDistance θ)⁻¹ :=
      mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 1 / (2 * (N : ℝ) * OAI.PiExponent.integerDistance θ) := by
      field_simp [hNpos.ne', hdist_oai_pos.ne']

private lemma harmonic_sum_range_pow_two_le (j : ℕ) :
    (∑ k ∈ Finset.range (2 ^ j), 1 / ((k : ℝ) + 1)) ≤ (j : ℝ) + 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, mul_two, Finset.sum_range_add]
    have hpow_pos : (0 : ℝ) < (2 ^ j : ℕ) := Nat.cast_pos.mpr (pow_pos (by norm_num) j)
    have htail :
        (∑ k ∈ Finset.range (2 ^ j), 1 / (((2 ^ j + k : ℕ) : ℝ) + 1)) ≤ 1 := by
      calc
        ∑ k ∈ Finset.range (2 ^ j), 1 / (((2 ^ j + k : ℕ) : ℝ) + 1)
            ≤ ∑ _ ∈ Finset.range (2 ^ j), (1 / ((2 ^ j : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          exact one_div_le_one_div_of_le hpow_pos (by push_cast; linarith)
        _ = ((2 ^ j : ℕ) : ℝ) * (1 / ((2 ^ j : ℕ) : ℝ)) := by simp
        _ = 1 := by field_simp [hpow_pos.ne']
    have hj1 : ((j + 1 : ℕ) : ℝ) + 1 = ((j : ℝ) + 1) + 1 := by push_cast; ring
    rw [hj1]
    linarith

private lemma sum_inv_le_of_spacing_indexed {ι : Type*} (rows : Finset ι) (x : ι → ℝ)
    {d : ℝ} (hd : 0 < d) {j : ℕ} (hcard : rows.card ≤ 2 ^ j)
    (hmin : ∀ i ∈ rows, d ≤ x i)
    (hsep : ∀ i ∈ rows, ∀ k ∈ rows, i ≠ k → d ≤ |x i - x k|) :
    (∑ i ∈ rows, 1 / x i) ≤ ((j : ℝ) + 1) / d := by
  classical
  have hinj : Set.InjOn x (rows : Set ι) := by
    intro i hi k hk h
    by_contra hik
    have hs := hsep i hi k hk hik
    rw [h, sub_self, abs_zero] at hs
    exact (not_le_of_gt hd) hs
  let s : Finset ℝ := rows.image x
  have hs_card : s.card ≤ 2 ^ j := by
    dsimp only [s]
    rw [Finset.card_image_of_injOn hinj]
    exact hcard
  let e := s.orderEmbOfFin rfl
  have hmem : ∀ i : Fin s.card, e i ∈ s := fun i => s.orderEmbOfFin_mem rfl i
  have hmin_e : ∀ i : Fin s.card, d ≤ e i := fun i => by
    obtain ⟨r, hr, hrx⟩ := Finset.mem_image.mp (hmem i)
    rw [← hrx]
    exact hmin r hr
  have hstep : ∀ i k : Fin s.card, i < k → d ≤ e k - e i := fun i k hik => by
    have hik' : e i < e k := e.strictMono hik
    obtain ⟨ri, hri, hrix⟩ := Finset.mem_image.mp (hmem i)
    obtain ⟨rk, hrk, hrkx⟩ := Finset.mem_image.mp (hmem k)
    have hne : ri ≠ rk := fun h => by
      subst h
      exact (ne_of_lt hik') (hrix.symm.trans hrkx)
    have h := hsep rk hrk ri hri hne.symm
    rw [hrkx, hrix, abs_of_pos (sub_pos.mpr hik')] at h
    exact h
  have hlower := OAI.PiExponent.FiniteSpacing.lower_bound_of_spacing e hmin_e hstep
  have hsum_rows : (∑ i ∈ rows, 1 / x i) = ∑ i : Fin s.card, 1 / e i := by
    have himage : Finset.univ.image e = s := s.image_orderEmbOfFin_univ rfl
    calc
      ∑ i ∈ rows, 1 / x i = ∑ y ∈ s, 1 / y := (Finset.sum_image hinj).symm
      _ = ∑ y ∈ Finset.univ.image e, 1 / y := congrArg (fun t => ∑ y ∈ t, 1 / y) himage.symm
      _ = ∑ i : Fin s.card, 1 / e i := Finset.sum_image e.injective.injOn
  rw [hsum_rows]
  calc
    (∑ i : Fin s.card, 1 / e i)
        ≤ ∑ i : Fin s.card, 1 / (((i.val : ℝ) + 1) * d) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hpos : 0 < ((i.val : ℝ) + 1) * d := by positivity
      exact one_div_le_one_div_of_le hpos (hlower i)
    _ = (1 / d) * ∑ i : Fin s.card, 1 / ((i.val : ℝ) + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [one_div_mul_one_div]
      ring
    _ = (1 / d) * ∑ k ∈ Finset.range s.card, 1 / ((k : ℝ) + 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => 1 / ((k : ℝ) + 1))]
    _ ≤ (1 / d) * ∑ k ∈ Finset.range (2 ^ j), 1 / ((k : ℝ) + 1) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hs_card)
        (fun k _ _ => by positivity)
    _ ≤ (1 / d) * ((j : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (harmonic_sum_range_pow_two_le j) (by positivity)
    _ = ((j : ℝ) + 1) / d := by ring

private lemma dyadic_inv_mul_integerDistance_block_sum {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hlower : ∀ q : ℕ, 0 < q →
      c * (q : ℝ) ^ (1 - (2 + ε)) ≤ OAI.PiExponent.integerDistance ((q : ℝ) * Real.pi))
    (j : ℕ) :
    (∑ h ∈ Finset.Ico ((2 : ℕ) ^ j) ((2 : ℕ) ^ (j + 1)),
        (h : ℝ)⁻¹ * (1 / OAI.PiExponent.integerDistance ((h : ℝ) * Real.pi))) ≤
      (2 * (2 : ℝ) ^ (1 + ε) / c) * ((j : ℝ) + 1) * ((2 : ℝ) ^ ε) ^ j := by
  classical
  have hK : 0 < 2 ^ j := pow_pos (by norm_num) j
  have h2K : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ, Nat.mul_comm]
  let rows : Finset ℕ := Finset.Ico (2 ^ j) (2 * 2 ^ j)
  let d : ℝ := c * (2 * ((2 ^ j : ℕ) : ℝ)) ^ (1 - (2 + ε))
  have hd : 0 < d := by dsimp only [d]; positivity
  have hmin : ∀ q ∈ rows, d ≤ OAI.PiExponent.integerDistance ((q : ℝ) * Real.pi) :=
    fun q hq => OAI.PiExponent.integerDistance_block_lower hc (by linarith) hlower hK hq
  have hsep : ∀ q ∈ rows, ∀ r ∈ rows, q ≠ r →
      d ≤ |OAI.PiExponent.centeredResidue Real.pi q -
        OAI.PiExponent.centeredResidue Real.pi r| := by
    intro q hq r hr hqr
    rcases lt_or_gt_of_ne hqr with hqr | hrq
    · simpa only [abs_sub_comm] using
        OAI.PiExponent.centeredResidue_separation hc (by linarith) hlower hq hr hqr
    · exact OAI.PiExponent.centeredResidue_separation hc (by linarith) hlower hr hq hrq
  have hrows_card : rows.card = 2 ^ j := by
    dsimp only [rows]
    rw [Nat.card_Ico]
    omega
  have hpos := sum_inv_le_of_spacing_indexed
    (rows.filter fun q => 0 ≤ OAI.PiExponent.centeredResidue Real.pi q)
    (fun q => OAI.PiExponent.integerDistance ((q : ℝ) * Real.pi)) hd
    ((Finset.card_filter_le _ _).trans_eq hrows_card)
    (fun q hq => hmin q (Finset.mem_filter.mp hq).1)
    (fun q hq r hr hqr => by
      change d ≤ |(|OAI.PiExponent.centeredResidue Real.pi q|) -
        (|OAI.PiExponent.centeredResidue Real.pi r|)|
      rw [abs_of_nonneg (Finset.mem_filter.mp hq).2, abs_of_nonneg (Finset.mem_filter.mp hr).2]
      exact hsep q (Finset.mem_filter.mp hq).1 r (Finset.mem_filter.mp hr).1 hqr)
  have hneg := sum_inv_le_of_spacing_indexed
    (rows.filter fun q => ¬ 0 ≤ OAI.PiExponent.centeredResidue Real.pi q)
    (fun q => OAI.PiExponent.integerDistance ((q : ℝ) * Real.pi)) hd
    ((Finset.card_filter_le _ _).trans_eq hrows_card)
    (fun q hq => hmin q (Finset.mem_filter.mp hq).1)
    (fun q hq r hr hqr => by
      change d ≤ |(|OAI.PiExponent.centeredResidue Real.pi q|) -
        (|OAI.PiExponent.centeredResidue Real.pi r|)|
      rw [abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp hq).2),
        abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp hr).2), neg_sub_neg, abs_sub_comm]
      exact hsep q (Finset.mem_filter.mp hq).1 r (Finset.mem_filter.mp hr).1 hqr)
  have hblock :
      (∑ q ∈ rows, 1 / OAI.PiExponent.integerDistance ((q : ℝ) * Real.pi)) ≤
        2 * ((j : ℝ) + 1) / d := by
    rw [← Finset.sum_filter_add_sum_filter_not rows
      (fun q => 0 ≤ OAI.PiExponent.centeredResidue Real.pi q)]
    calc
      _ ≤ ((j : ℝ) + 1) / d + ((j : ℝ) + 1) / d := add_le_add hpos hneg
      _ = 2 * ((j : ℝ) + 1) / d := by ring
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hd_eq : d = c / ((2 : ℝ) ^ (1 + ε) * ((2 : ℝ) ^ j * ((2 : ℝ) ^ ε) ^ j)) := by
    dsimp only [d]
    have hcast : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by push_cast; rfl
    rw [hcast, show 1 - (2 + ε) = -(1 + ε) by ring, Real.rpow_neg (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.rpow_add h2j_pos, Real.rpow_one]
    have hpow_swap : ((2 : ℝ) ^ j) ^ ε = ((2 : ℝ) ^ ε) ^ j := by
      rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by positivity), mul_comm,
        Real.rpow_mul (by positivity), Real.rpow_natCast]
    rw [hpow_swap, div_eq_mul_inv]
  rw [← h2K]
  calc
    ∑ h ∈ rows, (h : ℝ)⁻¹ * (1 / OAI.PiExponent.integerDistance ((h : ℝ) * Real.pi))
        ≤ ∑ h ∈ rows,
            ((2 : ℝ) ^ j)⁻¹ * (1 / OAI.PiExponent.integerDistance ((h : ℝ) * Real.pi)) := by
      refine Finset.sum_le_sum fun h hh => ?_
      have hle : (2 : ℝ) ^ j ≤ (h : ℝ) := by
        exact_mod_cast (Finset.mem_Ico.mp hh).1
      have hdist_pos : 0 < OAI.PiExponent.integerDistance ((h : ℝ) * Real.pi) :=
        hd.trans_le (hmin h hh)
      exact mul_le_mul_of_nonneg_right (inv_anti₀ h2j_pos hle) (by positivity)
    _ = ((2 : ℝ) ^ j)⁻¹ * ∑ h ∈ rows, 1 / OAI.PiExponent.integerDistance ((h : ℝ) * Real.pi) := by
      rw [Finset.mul_sum]
    _ ≤ ((2 : ℝ) ^ j)⁻¹ * (2 * ((j : ℝ) + 1) / d) :=
      mul_le_mul_of_nonneg_left hblock (by positivity)
    _ = (2 * (2 : ℝ) ^ (1 + ε) / c) * ((j : ℝ) + 1) * ((2 : ℝ) ^ ε) ^ j := by
      rw [hd_eq]
      field_simp [hc.ne', h2j_pos.ne']

private lemma succ_le_const_mul_rpow_two {ε : ℝ} (hε : 0 < ε) (j : ℕ) :
    (j : ℝ) + 1 ≤ (min 1 ((2 : ℝ) ^ ε - 1))⁻¹ * ((2 : ℝ) ^ ε) ^ j := by
  have h2gt1 : (1 : ℝ) < (2 : ℝ) ^ ε := Real.one_lt_rpow one_lt_two hε
  set t : ℝ := (2 : ℝ) ^ ε - 1
  have ht : 0 < t := sub_pos.mpr h2gt1
  set m : ℝ := min 1 t
  have hm : 0 < m := lt_min zero_lt_one ht
  have hbern : 1 + (j : ℝ) * t ≤ (1 + t) ^ j := one_add_mul_le_pow (by linarith) j
  have h1t : 1 + t = (2 : ℝ) ^ ε := by dsimp only [t]; ring
  rw [h1t] at hbern
  have hmul : ((j : ℝ) + 1) * m ≤ ((2 : ℝ) ^ ε) ^ j := by
    have hm1 : m ≤ 1 := min_le_left 1 t
    have hmt : m ≤ t := min_le_right 1 t
    have hj : (j : ℝ) * m ≤ (j : ℝ) * t := mul_le_mul_of_nonneg_left hmt (Nat.cast_nonneg j)
    linarith
  rw [← le_div_iff₀ hm] at hmul
  simpa only [div_eq_inv_mul] using hmul

private lemma sum_Ico_pow_two (f : ℕ → ℝ) (J : ℕ) :
    (∑ h ∈ Finset.Ico 1 (2 ^ (J + 1)), f h) =
      ∑ j ∈ Finset.range (J + 1), ∑ h ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), f h := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hle1 : 1 ≤ 2 ^ (J + 1) := Nat.one_le_pow (J + 1) 2 (by norm_num)
    have hle2 : 2 ^ (J + 1) ≤ 2 ^ (J + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact (Finset.sum_Ico_consecutive f hle1 hle2).symm

theorem pi_intervalDiscrepancy_optimal_decay {η : ℝ} (hη : 0 < η) :
    ∃ A : ℝ, 0 < A ∧ ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ 1 → ∀ {N : ℕ}, 1 ≤ N →
      intervalDiscrepancy (fun n : ℕ => (n : ℝ) * Real.pi) a b N ≤
        A * (N : ℝ) ^ (-(1 - η)) := by
  set ε : ℝ := min (η / 4) 1
  have hε : 0 < ε := lt_min (by positivity) zero_lt_one
  have h4ε : 4 * ε ≤ η := by
    have hle : ε ≤ η / 4 := min_le_left _ _
    linarith
  obtain ⟨c, hc, _, hlower⟩ :=
    OAI.PiExponent.uniform_pi_distance_of_eventual_lower_bound
      OAI.PiExponent.pi_eventual_lower_bound (ν := 2 + ε) (by linarith)
  set m : ℝ := min 1 ((2 : ℝ) ^ ε - 1)
  have hm : 0 < m := lt_min zero_lt_one (sub_pos.mpr (Real.one_lt_rpow one_lt_two hε))
  set q : ℝ := (2 : ℝ) ^ (2 * ε)
  have hq_gt1 : 1 < q := Real.one_lt_rpow one_lt_two (by positivity)
  have hq_sub : 0 < q - 1 := sub_pos.mpr hq_gt1
  set B : ℝ := (2 * (2 : ℝ) ^ (1 + ε) / c) * m⁻¹ * (q / (q - 1))
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  set A : ℝ := 1 + 16 / Real.pi ^ 2 + 2 * B / Real.pi
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  refine ⟨A, hA_pos, fun {a b} ha hab hb {N} hN => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set K : ℕ := N ^ 2
  have hK1 : 1 ≤ K := by
    dsimp only [K]
    exact Nat.one_le_pow 2 N (by omega)
  set δ : ℝ := 1 / (4 * (N : ℝ))
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ4 : δ ≤ 1 / 4 := by
    dsimp only [δ]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have het := intervalDiscrepancy_le_erdosTuran (fun n : ℕ => (n : ℝ) * Real.pi)
    ha hab hb hδ_pos hδ4 hK1 hN
  set J : ℕ := Nat.log 2 K
  have h2J_le : 2 ^ J ≤ K := Nat.pow_log_le_self 2 (by omega)
  have hK_lt : K < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self one_lt_two K
  have hsum_h :
      ∑ h ∈ Finset.Icc 1 K,
          (h : ℝ)⁻¹ * (1 / OAI.PiExponent.integerDistance ((h : ℝ) * Real.pi)) ≤
        B * (N : ℝ) ^ (4 * ε) := by
    have hsub : Finset.Icc 1 K ⊆ Finset.Ico 1 (2 ^ (J + 1)) := by
      intro h hh
      rw [Finset.mem_Icc] at hh
      exact Finset.mem_Ico.mpr ⟨hh.1, lt_of_le_of_lt hh.2 hK_lt⟩
    have hle_dyad :
        ∑ h ∈ Finset.Icc 1 K,
            (h : ℝ)⁻¹ * (1 / OAI.PiExponent.integerDistance ((h : ℝ) * Real.pi)) ≤
          ∑ j ∈ Finset.range (J + 1),
            ∑ h ∈ Finset.Ico ((2 : ℕ) ^ j) ((2 : ℕ) ^ (j + 1)),
              (h : ℝ)⁻¹ * (1 / OAI.PiExponent.integerDistance ((h : ℝ) * Real.pi)) := by
      rw [← sum_Ico_pow_two]
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun h hh _ => ?_
      have hhpos : 0 < h := (Finset.mem_Ico.mp hh).1
      have hdist_pos : 0 < OAI.PiExponent.integerDistance ((h : ℝ) * Real.pi) :=
        OAI.PiExponent.integerDistance_mul_pos irrational_pi hhpos
      positivity
    have hterm_le : ∀ j ∈ Finset.range (J + 1),
        (∑ h ∈ Finset.Ico ((2 : ℕ) ^ j) ((2 : ℕ) ^ (j + 1)),
            (h : ℝ)⁻¹ * (1 / OAI.PiExponent.integerDistance ((h : ℝ) * Real.pi))) ≤
          ((2 * (2 : ℝ) ^ (1 + ε) / c) * m⁻¹) * q ^ j := fun j _ => by
      have hblk := dyadic_inv_mul_integerDistance_block_sum hc hε hlower j
      have hj := succ_le_const_mul_rpow_two hε j
      have hsq : ((2 : ℝ) ^ ε) ^ j * ((2 : ℝ) ^ ε) ^ j = q ^ j := by
        rw [← mul_pow]
        congr 1
        dsimp only [q]
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), two_mul]
      calc
        ∑ h ∈ Finset.Ico ((2 : ℕ) ^ j) ((2 : ℕ) ^ (j + 1)),
            (h : ℝ)⁻¹ * (1 / OAI.PiExponent.integerDistance ((h : ℝ) * Real.pi))
            ≤ (2 * (2 : ℝ) ^ (1 + ε) / c) * ((j : ℝ) + 1) * ((2 : ℝ) ^ ε) ^ j := hblk
        _ ≤ (2 * (2 : ℝ) ^ (1 + ε) / c) * (m⁻¹ * ((2 : ℝ) ^ ε) ^ j) * ((2 : ℝ) ^ ε) ^ j := by
          gcongr
        _ = ((2 * (2 : ℝ) ^ (1 + ε) / c) * m⁻¹) * (((2 : ℝ) ^ ε) ^ j * ((2 : ℝ) ^ ε) ^ j) := by
          ring
        _ = ((2 * (2 : ℝ) ^ (1 + ε) / c) * m⁻¹) * q ^ j := by rw [hsq]
    have hgeom : (∑ j ∈ Finset.range (J + 1), q ^ j) ≤ (q / (q - 1)) * q ^ J := by
      rw [geom_sum_eq (ne_of_gt hq_gt1), pow_succ']
      have hnum : q * q ^ J - 1 ≤ q * q ^ J := by linarith
      calc
        (q * q ^ J - 1) / (q - 1) ≤ (q * q ^ J) / (q - 1) :=
          div_le_div_of_nonneg_right hnum hq_sub.le
        _ = (q / (q - 1)) * q ^ J := by ring
    have hqJ_le : q ^ J ≤ (N : ℝ) ^ (4 * ε) := by
      have h1 : q ^ J = ((2 ^ J : ℕ) : ℝ) ^ (2 * ε) := by
        dsimp only [q]
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (2 * ε)) J, ← Real.rpow_mul (by positivity),
          mul_comm (2 * ε), Real.rpow_mul (by positivity), Real.rpow_natCast]
        push_cast
        rfl
      have h2 : ((2 ^ J : ℕ) : ℝ) ^ (2 * ε) ≤ (K : ℝ) ^ (2 * ε) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h2J_le) (by positivity)
      have h3 : (K : ℝ) ^ (2 * ε) = (N : ℝ) ^ (4 * ε) := by
        dsimp only [K]
        push_cast
        rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_mul hNpos.le]
        congr 1
        push_cast
        ring
      exact (h1.trans_le h2).trans_eq h3
    calc
      ∑ h ∈ Finset.Icc 1 K,
          (h : ℝ)⁻¹ * (1 / OAI.PiExponent.integerDistance ((h : ℝ) * Real.pi))
          ≤ ∑ j ∈ Finset.range (J + 1), ((2 * (2 : ℝ) ^ (1 + ε) / c) * m⁻¹) * q ^ j :=
        hle_dyad.trans (Finset.sum_le_sum hterm_le)
      _ = ((2 * (2 : ℝ) ^ (1 + ε) / c) * m⁻¹) * ∑ j ∈ Finset.range (J + 1), q ^ j := by
        rw [← Finset.mul_sum]
      _ ≤ ((2 * (2 : ℝ) ^ (1 + ε) / c) * m⁻¹) * ((q / (q - 1)) * q ^ J) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = B * q ^ J := by dsimp only [B]; ring
      _ ≤ B * (N : ℝ) ^ (4 * ε) := mul_le_mul_of_nonneg_left hqJ_le hB_pos.le
  have hsum_weyl :
      ∑ h ∈ Finset.Icc 1 K,
          (h : ℝ)⁻¹ * ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
            CircleMethod.stdExp ((h : ℝ) * ((n : ℝ) * Real.pi))‖ ≤
        (1 / (2 * (N : ℝ))) * (B * (N : ℝ) ^ (4 * ε)) := by
    calc
      ∑ h ∈ Finset.Icc 1 K,
          (h : ℝ)⁻¹ * ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
            CircleMethod.stdExp ((h : ℝ) * ((n : ℝ) * Real.pi))‖
          ≤ ∑ h ∈ Finset.Icc 1 K,
              (h : ℝ)⁻¹ *
                (1 / (2 * (N : ℝ) * OAI.PiExponent.integerDistance ((h : ℝ) * Real.pi))) := by
        refine Finset.sum_le_sum fun h hh => ?_
        exact mul_le_mul_of_nonneg_left
          (norm_weylAvg_nat_mul_pi_le_inv_dist (Finset.mem_Icc.mp hh).1 hN) (by positivity)
      _ = (1 / (2 * (N : ℝ))) * ∑ h ∈ Finset.Icc 1 K,
            (h : ℝ)⁻¹ * (1 / OAI.PiExponent.integerDistance ((h : ℝ) * Real.pi)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        ring
      _ ≤ (1 / (2 * (N : ℝ))) * (B * (N : ℝ) ^ (4 * ε)) :=
        mul_le_mul_of_nonneg_left hsum_h (by positivity)
  have hterm1 : 4 * δ = (N : ℝ) ^ (-1 : ℝ) := by
    dsimp only [δ]
    rw [Real.rpow_neg_one]
    field_simp [hNpos.ne']
  have hterm2 : 4 / (Real.pi ^ 2 * δ * (K : ℝ)) = (16 / Real.pi ^ 2) * (N : ℝ) ^ (-1 : ℝ) := by
    dsimp only [δ, K]
    push_cast
    rw [Real.rpow_neg_one]
    field_simp [Real.pi_ne_zero, hNpos.ne']
    ring
  have hterm3 :
      (4 / Real.pi) * ((1 / (2 * (N : ℝ))) * (B * (N : ℝ) ^ (4 * ε))) =
        (2 * B / Real.pi) * (N : ℝ) ^ (-(1 - 4 * ε)) := by
    have hpow : (N : ℝ) ^ (4 * ε) / (N : ℝ) = (N : ℝ) ^ (-(1 - 4 * ε)) := by
      rw [show -(1 - 4 * ε) = 4 * ε - 1 by ring, Real.rpow_sub_one hNpos.ne']
    calc
      (4 / Real.pi) * ((1 / (2 * (N : ℝ))) * (B * (N : ℝ) ^ (4 * ε)))
          = (2 * B / Real.pi) * ((N : ℝ) ^ (4 * ε) / (N : ℝ)) := by
        field_simp [Real.pi_ne_zero, hNpos.ne']
        ring
      _ = (2 * B / Real.pi) * (N : ℝ) ^ (-(1 - 4 * ε)) := by rw [hpow]
  have hpow1 : (N : ℝ) ^ (-1 : ℝ) ≤ (N : ℝ) ^ (-(1 - η)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hpow2 : (N : ℝ) ^ (-(1 - 4 * ε)) ≤ (N : ℝ) ^ (-(1 - η)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  calc
    intervalDiscrepancy (fun n : ℕ => (n : ℝ) * Real.pi) a b N
        ≤ 4 * δ + 4 / (Real.pi ^ 2 * δ * (K : ℝ)) +
            (4 / Real.pi) * ((1 / (2 * (N : ℝ))) * (B * (N : ℝ) ^ (4 * ε))) := by
      refine het.trans ?_
      gcongr
    _ = (N : ℝ) ^ (-1 : ℝ) + (16 / Real.pi ^ 2) * (N : ℝ) ^ (-1 : ℝ) +
          (2 * B / Real.pi) * (N : ℝ) ^ (-(1 - 4 * ε)) := by
      rw [hterm1, hterm2, hterm3]
    _ ≤ (N : ℝ) ^ (-(1 - η)) + (16 / Real.pi ^ 2) * (N : ℝ) ^ (-(1 - η)) +
          (2 * B / Real.pi) * (N : ℝ) ^ (-(1 - η)) := by
      refine add_le_add (add_le_add hpow1 (mul_le_mul_of_nonneg_left hpow1 (by positivity)))
        (mul_le_mul_of_nonneg_left hpow2 (by positivity))
    _ = A * (N : ℝ) ^ (-(1 - η)) := by dsimp only [A]; ring

theorem pi_tableMakersDilemma_defeat {b : ℕ} (hb : 2 ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ (n L : ℕ),
      ((∀ i : ℕ, i < L → baseDigit b Real.pi (n + i) = 0) ∨
        (∀ i : ℕ, i < L → baseDigit b Real.pi (n + i) = b - 1)) →
      (L : ℝ) ≤ (1 + ε) * (n : ℝ) + (K : ℝ) := by
  obtain ⟨C, hpi⟩ := pi_hasEffectiveIrrationalityBound hε
  obtain ⟨K, hK⟩ := tableMakersDilemma_defeat hb hpi
  refine ⟨K, fun n L hrun => ?_⟩
  simpa only [show 2 + ε - 1 = 1 + ε by ring] using hK n L hrun

private lemma exists_nat_mul_pow_ge_one {b : ℕ} (hb : 2 ≤ b) {C : ℝ} (hC : 0 < C) :
    ∃ K : ℕ, 1 ≤ C * (b : ℝ) ^ K := by
  obtain ⟨K, hK⟩ := exists_nat_gt C⁻¹
  have hpow_ge : (K : ℝ) ≤ (b : ℝ) ^ K := by
    have hnat : ∀ m : ℕ, m ≤ b ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        have h1 : 1 ≤ b ^ k := Nat.one_le_pow k b (by omega)
        calc
          k + 1 ≤ b ^ k + b ^ k := by omega
          _ = 2 * b ^ k := by ring
          _ ≤ b * b ^ k := Nat.mul_le_mul_right (b ^ k) hb
          _ = b ^ (k + 1) := (pow_succ' b k).symm
    exact_mod_cast hnat K
  refine ⟨K, ?_⟩
  have h := mul_lt_mul_of_pos_left (lt_of_lt_of_le hK hpow_ge) hC
  rw [mul_inv_cancel₀ hC.ne'] at h
  exact h.le

theorem pi_tableMakersDilemma_defeat_linear {b : ℕ} (hb : 2 ≤ b) :
    ∃ K : ℕ, ∀ (n L : ℕ),
      ((∀ i : ℕ, i < L → baseDigit b Real.pi (n + i) = 0) ∨
        (∀ i : ℕ, i < L → baseDigit b Real.pi (n + i) = b - 1)) →
      L ≤ 2 * n + K := by
  obtain ⟨C, hpi⟩ := pi_hasEffectiveIrrationalityBound_three
  obtain ⟨K, hK⟩ := exists_nat_mul_pow_ge_one hb hpi.1
  exact ⟨K, fun n L hrun =>
    tableMakersDilemma_defeat_nat (Mnat := 3) hb hpi (by norm_num) hK n L hrun⟩

theorem pi_totalBaseDigit_unconditional {b : ℕ} (hb : 2 ≤ b) :
    ∃ C₀ : ℕ, ∀ n : ℕ,
      totalBaseDigit b 3 C₀ computablePi n = baseDigit b Real.pi n := by
  obtain ⟨C, hpi⟩ := pi_hasEffectiveIrrationalityBound_three
  obtain ⟨C₀, hC₀⟩ := exists_nat_gt C⁻¹
  have hCC₀ : 1 ≤ C * (C₀ : ℝ) := by
    have h := mul_lt_mul_of_pos_left hC₀ hpi.1
    rw [mul_inv_cancel₀ hpi.1.ne'] at h
    exact h.le
  have hpi' : HasEffectiveIrrationalityBound computablePi.toReal 3 C := by
    rwa [computablePi_toReal]
  refine ⟨C₀, fun n => ?_⟩
  simpa only [computablePi_toReal] using
    totalBaseDigit_eq_baseDigit (Mnat := 3) hb computablePi hpi' (by norm_num) hCC₀ n

theorem pi_polynomial_lookahead_digit_decidability {b : ℕ} (hb : 2 ≤ b) :
    ∃ K : ℕ, ∀ (approx : ℕ → ℚ),
      (∀ L : ℕ, |Real.pi - (approx L : ℝ)| ≤ 1 / (b : ℝ) ^ L) →
      ∀ n : ℕ,
        ratBaseDigit b (approx (polynomialLookaheadDepth 3 K n)) n =
          baseDigit b Real.pi n := by
  obtain ⟨C, hpi⟩ := pi_hasEffectiveIrrationalityBound_three
  obtain ⟨K, hK⟩ := exists_nat_mul_pow_ge_one hb hpi.1
  exact ⟨K, fun approx happrox n =>
    polynomial_lookahead_digit_decidability (Mnat := 3) hb hpi (by norm_num) hK approx happrox n⟩

theorem pi_rung2_unconditional_package :
    sSup {ν : ℝ | 0 < ν ∧
      Set.Infinite {r : ℚ | 2 ≤ r.den ∧
        0 < |Real.pi - (r : ℝ)| ∧
        |Real.pi - (r : ℝ)| < (r.den : ℝ) ^ (-ν)}} = 2 ∧
    Summable (fun n : ℕ =>
      1 / (((n + 1 : ℕ) : ℝ) ^ 3 * Real.sin (n + 1 : ℕ) ^ 2)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, HasEffectiveIrrationalityBound Real.pi (2 + ε) C) ∧
    (∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 < A ∧
      ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ 1 → ∀ {N : ℕ}, 1 ≤ N →
        intervalDiscrepancy (fun n : ℕ => (n : ℝ) * Real.pi) a b N ≤
          A * (N : ℝ) ^ (-(1 - η))) ∧
    (∀ b : ℕ, 2 ≤ b → ∃ C₀ : ℕ, ∀ n : ℕ,
      totalBaseDigit b 3 C₀ computablePi n = baseDigit b Real.pi n) :=
  ⟨pi_irrationality_measure_exact,
    flint_hills_summable,
    fun _ hε => pi_hasEffectiveIrrationalityBound hε,
    fun _ hη => pi_intervalDiscrepancy_optimal_decay hη,
    fun _ hb => pi_totalBaseDigit_unconditional hb⟩

assert_no_sorry pi_eventual_irrationality_lower_bound
assert_no_sorry pi_irrationalityExponent_eq_two
assert_no_sorry pi_irrationality_measure_exact
assert_no_sorry flint_hills_summable
assert_no_sorry pi_hasEffectiveIrrationalityBound
assert_no_sorry pi_hasEffectiveIrrationalityBound_three
assert_no_sorry pi_weylSum_unconditional_bound
assert_no_sorry pi_weylAvg_unconditional_bound
assert_no_sorry pi_intervalDiscrepancy_unconditional_power_decay
assert_no_sorry pi_intervalDiscrepancy_optimal_decay
assert_no_sorry pi_tableMakersDilemma_defeat
assert_no_sorry pi_tableMakersDilemma_defeat_linear
assert_no_sorry pi_totalBaseDigit_unconditional
assert_no_sorry pi_polynomial_lookahead_digit_decidability
assert_no_sorry pi_rung2_unconditional_package

assert_pure_kernel pi_eventual_irrationality_lower_bound
assert_pure_kernel pi_irrationalityExponent_eq_two
assert_pure_kernel pi_irrationality_measure_exact
assert_pure_kernel flint_hills_summable
assert_pure_kernel pi_hasEffectiveIrrationalityBound
assert_pure_kernel pi_hasEffectiveIrrationalityBound_three
assert_pure_kernel pi_weylSum_unconditional_bound
assert_pure_kernel pi_weylAvg_unconditional_bound
assert_pure_kernel pi_intervalDiscrepancy_unconditional_power_decay
assert_pure_kernel pi_intervalDiscrepancy_optimal_decay
assert_pure_kernel pi_tableMakersDilemma_defeat
assert_pure_kernel pi_tableMakersDilemma_defeat_linear
assert_pure_kernel pi_totalBaseDigit_unconditional
assert_pure_kernel pi_polynomial_lookahead_digit_decidability
assert_pure_kernel pi_rung2_unconditional_package

end PhysProof.NumberTheory.Pi
