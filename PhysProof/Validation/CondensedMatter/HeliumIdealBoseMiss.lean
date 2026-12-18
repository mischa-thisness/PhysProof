import PhysProof.Validation.CondensedMatter.CondensedMatterClassicsTest
import PhysProof.Validation.ParticlePhysics.QEDTwoLoopClosedForm
import PhysProof.Util.AssertPureKernel
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds

/-! Helium Ideal Bose Miss — Evaluates London's free-gas Bose–Einstein condensation temperature T_BEC = (2πħ²/(m k_B))·(n/ζ(3/2))^(2/3) for liquid ⁴He in the kernel and shows it misses the measured λ point. -/

set_option linter.style.longLine false

namespace PhysProof.HeliumIdealBoseMiss

open Filter Topology

noncomputable def zetaTerm (n : ℕ) : ℝ := 1 / (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1))

noncomputable def zetaThreeHalves : ℝ := ∑' n : ℕ, zetaTerm n

theorem zetaTerm_nonneg (n : ℕ) : 0 ≤ zetaTerm n := by
  unfold zetaTerm; positivity

theorem zetaTerm_eq_rpow (n : ℕ) : zetaTerm n = 1 / ((n : ℝ) + 1) ^ ((3 : ℝ) / 2) := by
  have hx : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [zetaTerm, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one,
    ← Real.sqrt_eq_rpow]

theorem zetaTerm_summable : Summable zetaTerm := by
  have h := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2))
  refine h.congr (fun n => ?_)
  rw [zetaTerm_eq_rpow]
  push_cast
  rfl

theorem riemannZeta_three_halves : riemannZeta (3 / 2) = (zetaThreeHalves : ℂ) := by
  have hs : 1 < (3 / 2 : ℂ).re := by norm_num
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs, zetaThreeHalves, Complex.ofReal_tsum]
  congr 1
  funext n
  have hx : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  rw [zetaTerm_eq_rpow, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow hx]
  push_cast
  rfl

theorem upper_step (n : ℕ) :
    zetaTerm n ≤ 2 / Real.sqrt ((n : ℝ) + 1 / 2) -
      2 / Real.sqrt (((n + 1 : ℕ) : ℝ) + 1 / 2) := by
  push_cast
  set a := Real.sqrt ((n : ℝ) + 1 / 2) with ha_def
  set b := Real.sqrt ((n : ℝ) + 1 + 1 / 2) with hb_def
  set c := Real.sqrt ((n : ℝ) + 1) with hc_def
  have hx : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have ha2 : a ^ 2 = (n : ℝ) + 1 / 2 := Real.sq_sqrt (by positivity)
  have hb2 : b ^ 2 = (n : ℝ) + 1 + 1 / 2 := Real.sq_sqrt (by positivity)
  have hc2 : c ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hab : a * b ≤ c ^ 2 := by
    have h1 : (a * b) ^ 2 ≤ (c ^ 2) ^ 2 := by
      rw [mul_pow, ha2, hb2, hc2]; nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h1
  have hapb : a + b ≤ 2 * c := by
    have h1 : (a + b) ^ 2 ≤ (2 * c) ^ 2 := by
      have : (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * (a * b) := by ring
      rw [this, ha2, hb2, mul_pow, hc2]
      have := hab; rw [hc2] at this; nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h1
  have hdiff : (b - a) * (a + b) = 1 := by
    have : (b - a) * (a + b) = b ^ 2 - a ^ 2 := by ring
    rw [this, ha2, hb2]; ring
  have hba : 0 < b - a := by
    by_contra hcon
    replace hcon := not_lt.mp hcon
    have : (b - a) * (a + b) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcon (by positivity)
    linarith
  unfold zetaTerm
  rw [← hc_def, show (n : ℝ) + 1 = c ^ 2 from hc2.symm]
  rw [show 2 / a - 2 / b = 2 * (b - a) / (a * b) by field_simp]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hbc : 0 ≤ (b - a) * c ^ 2 := by positivity
  have h3 := mul_le_mul_of_nonneg_left hapb hbc
  have h4 : (b - a) * (a + b) * c ^ 2 = c ^ 2 := by rw [hdiff]; ring
  nlinarith

noncomputable def lowerTail (n : ℕ) : ℝ := 2 / Real.sqrt ((n : ℝ) + 1) + zetaTerm n / 2

theorem lower_step (n : ℕ) : lowerTail n - lowerTail (n + 1) ≤ zetaTerm n := by
  unfold lowerTail zetaTerm
  push_cast
  set a := Real.sqrt ((n : ℝ) + 1) with ha_def
  set b := Real.sqrt ((n : ℝ) + 1 + 1) with hb_def
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have ha2 : a ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hb2 : b ^ 2 = (n : ℝ) + 1 + 1 := Real.sq_sqrt (by positivity)
  have hdiff : (b - a) * (a + b) = 1 := by
    have : (b - a) * (a + b) = b ^ 2 - a ^ 2 := by ring
    rw [this, ha2, hb2]; ring
  have hba : 0 < b - a := by
    by_contra hcon
    replace hcon := not_lt.mp hcon
    have : (b - a) * (a + b) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcon (by positivity)
    linarith
  rw [show (n : ℝ) + 1 + 1 = b ^ 2 from hb2.symm, show (n : ℝ) + 1 = a ^ 2 from ha2.symm]
  have key : 1 / (a ^ 2 * a) - (2 / a + 1 / (a ^ 2 * a) / 2 - (2 / b + 1 / (b ^ 2 * b) / 2)) =
      (a ^ 3 + b ^ 3 - 4 * a ^ 2 * b ^ 2 * (b - a)) / (2 * a ^ 3 * b ^ 3) := by
    field_simp
    ring
  have hnum : a ^ 3 + b ^ 3 - 4 * a ^ 2 * b ^ 2 * (b - a) =
      (b - a) * ((a - b) ^ 2 * ((a + b) ^ 2 + a * b)) +
        (a ^ 3 + b ^ 3) * (1 - (b - a) * (a + b)) := by ring
  have hnn : 0 ≤ (a ^ 3 + b ^ 3 - 4 * a ^ 2 * b ^ 2 * (b - a)) / (2 * a ^ 3 * b ^ 3) := by
    rw [hnum, hdiff, sub_self, mul_zero, add_zero]
    positivity
  linarith

theorem lowerTail_tendsto : Tendsto lowerTail atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => Real.sqrt (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).sqrt
  have h2 := (h1.const_mul 2).add (zetaTerm_summable.tendsto_atTop_zero.div_const 2)
  simp only [mul_zero, zero_div, add_zero] at h2
  refine h2.congr (fun n => ?_)
  rw [lowerTail, one_div, Real.sqrt_inv]
  ring

theorem zetaThreeHalves_le_partial_add (M : ℕ) :
    zetaThreeHalves ≤
      ∑ n ∈ Finset.range M, zetaTerm n + 2 / Real.sqrt ((M : ℝ) + 1 / 2) :=
  QEDTwoLoop.tsum_le_sum_range_add_of_telescoping zetaTerm_nonneg
    (u := fun n : ℕ => 2 / Real.sqrt ((n : ℝ) + 1 / 2)) (fun n => by positivity) M
    (fun n _ => upper_step n)

theorem partial_add_le_zetaThreeHalves (M : ℕ) :
    ∑ n ∈ Finset.range M, zetaTerm n + lowerTail M ≤ zetaThreeHalves :=
  QEDTwoLoop.sum_range_add_le_tsum_of_telescoping zetaTerm_nonneg zetaTerm_summable M
    (fun n _ => lower_step n) lowerTail_tendsto

theorem zetaTerm_le (n : ℕ) (q : ℝ) (hq : 0 < q) (h : q ^ 2 ≤ (n : ℝ) + 1) :
    zetaTerm n ≤ 1 / (((n : ℝ) + 1) * q) := by
  have hs : q ≤ Real.sqrt ((n : ℝ) + 1) := Real.le_sqrt_of_sq_le h
  unfold zetaTerm
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hs (by positivity))

theorem le_zetaTerm (n : ℕ) (q : ℝ) (h : (n : ℝ) + 1 ≤ q ^ 2) :
    1 / (((n : ℝ) + 1) * q) ≤ zetaTerm n := by
  rcases le_or_gt q 0 with hq | hq
  · have : 1 / (((n : ℝ) + 1) * q) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos zero_le_one (mul_nonpos_of_nonneg_of_nonpos (by positivity) hq)
    exact this.trans (zetaTerm_nonneg n)
  have hs : Real.sqrt ((n : ℝ) + 1) ≤ q := Real.sqrt_le_iff.mpr ⟨hq.le, h⟩
  have hpos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  unfold zetaTerm
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hs (by positivity))

theorem zetaThreeHalves_lt : zetaThreeHalves < 26127 / 10 ^ 4 := by
  have h := zetaThreeHalves_le_partial_add 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have t : 2 / Real.sqrt (((8 : ℕ) : ℝ) + 1 / 2) ≤ 20000000 / 29154759 := by
    have hs : (29154759 / 10 ^ 7 : ℝ) ≤ Real.sqrt (((8 : ℕ) : ℝ) + 1 / 2) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    calc 2 / Real.sqrt (((8 : ℕ) : ℝ) + 1 / 2) ≤ 2 / (29154759 / 10 ^ 7) := by gcongr
      _ = 20000000 / 29154759 := by norm_num
  have h0 := zetaTerm_le 0 1 one_pos (by norm_num)
  have h1 := zetaTerm_le 1 (2828427 / 2000000) (by norm_num) (by norm_num)
  have h2 := zetaTerm_le 2 (4330127 / 2500000) (by norm_num) (by norm_num)
  have h3 := zetaTerm_le 3 2 (by norm_num) (by norm_num)
  have h4 := zetaTerm_le 4 (22360679 / 10 ^ 7) (by norm_num) (by norm_num)
  have h5 := zetaTerm_le 5 (24494897 / 10 ^ 7) (by norm_num) (by norm_num)
  have h6 := zetaTerm_le 6 (26457513 / 10 ^ 7) (by norm_num) (by norm_num)
  have h7 := zetaTerm_le 7 (28284271 / 10 ^ 7) (by norm_num) (by norm_num)
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7
  linarith

theorem lt_zetaThreeHalves : (26118 / 10 ^ 4 : ℝ) < zetaThreeHalves := by
  have h := partial_add_le_zetaThreeHalves 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have t : 2 / 3 + 1 / ((((8 : ℕ) : ℝ) + 1) * 3) / 2 ≤ lowerTail 8 := by
    have hs : Real.sqrt (((8 : ℕ) : ℝ) + 1) ≤ 3 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hz := le_zetaTerm 8 3 (by norm_num)
    have hp : 0 < Real.sqrt (((8 : ℕ) : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have h2 : (2 : ℝ) / 3 ≤ 2 / Real.sqrt (((8 : ℕ) : ℝ) + 1) := by gcongr
    unfold lowerTail
    linarith
  have h0 := le_zetaTerm 0 1 (by norm_num)
  have h1 := le_zetaTerm 1 (1767767 / 1250000) (by norm_num)
  have h2 := le_zetaTerm 2 (17320509 / 10 ^ 7) (by norm_num)
  have h3 := le_zetaTerm 3 2 (by norm_num)
  have h4 := le_zetaTerm 4 (559017 / 250000) (by norm_num)
  have h5 := le_zetaTerm 5 (12247449 / 5000000) (by norm_num)
  have h6 := le_zetaTerm 6 (13228757 / 5000000) (by norm_num)
  have h7 := le_zetaTerm 7 (1767767 / 625000) (by norm_num)
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 t
  linarith

theorem zetaThreeHalves_bracket :
    (26118 / 10 ^ 4 : ℝ) < zetaThreeHalves ∧ zetaThreeHalves < 26127 / 10 ^ 4 :=
  ⟨lt_zetaThreeHalves, zetaThreeHalves_lt⟩

theorem zetaThreeHalves_pos : 0 < zetaThreeHalves :=
  lt_trans (by norm_num) lt_zetaThreeHalves

theorem riemannZeta_three_halves_bracket :
    (riemannZeta (3 / 2)).im = 0 ∧
      (26118 / 10 ^ 4 : ℝ) < (riemannZeta (3 / 2)).re ∧
      (riemannZeta (3 / 2)).re < 26127 / 10 ^ 4 := by
  rw [riemannZeta_three_halves, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨rfl, zetaThreeHalves_bracket⟩

noncomputable def idealBoseTc (h kB m n : ℝ) : ℝ :=
  2 * Real.pi * (h / (2 * Real.pi)) ^ 2 / (m * kB) * (n / zetaThreeHalves) ^ ((2 : ℝ) / 3)

theorem idealBoseTc_prefactor (h kB m : ℝ) :
    2 * Real.pi * (h / (2 * Real.pi)) ^ 2 / (m * kB) = h ^ 2 / (2 * Real.pi * m * kB) := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have e : 2 * Real.pi * (h / (2 * Real.pi)) ^ 2 = h ^ 2 / (2 * Real.pi) := by
    field_simp
  rw [e, div_div]
  ring

theorem idealBoseTc_cube (h kB m n : ℝ) (hn : 0 ≤ n) :
    idealBoseTc h kB m n ^ 3 =
      (2 * Real.pi * (h / (2 * Real.pi)) ^ 2 / (m * kB)) ^ 3 * (n / zetaThreeHalves) ^ 2 := by
  have hx : 0 ≤ n / zetaThreeHalves := div_nonneg hn zetaThreeHalves_pos.le
  have hr : ((n / zetaThreeHalves) ^ ((2 : ℝ) / 3)) ^ 3 = (n / zetaThreeHalves) ^ 2 := by
    rw [← Real.rpow_mul_natCast hx, show (2 : ℝ) / 3 * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  rw [idealBoseTc, mul_pow, hr]

theorem idealBoseTc_pos {h kB m n : ℝ} (hh : h ≠ 0) (hk : 0 < kB) (hm : 0 < m) (hn : 0 < n) :
    0 < idealBoseTc h kB m n := by
  unfold idealBoseTc
  have hz := zetaThreeHalves_pos
  have := Real.pi_pos
  have : 0 < (n / zetaThreeHalves) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos (by positivity) _
  have : 0 < (h / (2 * Real.pi)) ^ 2 := by
    have : h / (2 * Real.pi) ≠ 0 := div_ne_zero hh (by positivity)
    positivity
  positivity

theorem idealBoseTc_nonneg {h kB m n : ℝ} (hk : 0 < kB) (hm : 0 < m) (hn : 0 ≤ n) :
    0 ≤ idealBoseTc h kB m n := by
  unfold idealBoseTc
  have := Real.pi_pos
  have : 0 ≤ (n / zetaThreeHalves) ^ ((2 : ℝ) / 3) :=
    Real.rpow_nonneg (div_nonneg hn zetaThreeHalves_pos.le) _
  positivity

theorem idealBoseTc_iff_degeneracy {h kB m n T : ℝ} (hk : 0 < kB) (hm : 0 < m)
    (hn : 0 < n) (hT : 0 < T) :
    n ^ 2 * (cm_classics_w5_thermalDeBroglieSq h m kB T) ^ 3 = zetaThreeHalves ^ 2 ↔
      T = idealBoseTc h kB m n := by
  have hz := zetaThreeHalves_pos
  have hπ := Real.pi_pos
  have hTc := idealBoseTc_nonneg (h := h) hk hm hn.le
  rw [← pow_left_inj₀ hT.le hTc (by norm_num : (3 : ℕ) ≠ 0), idealBoseTc_cube h kB m n hn.le,
    idealBoseTc_prefactor]
  unfold cm_classics_w5_thermalDeBroglieSq
  have hA : 0 < 2 * Real.pi * m * kB := by positivity
  rw [div_pow, div_pow, div_pow]
  constructor
  · intro H
    field_simp at H ⊢
    linear_combination (-1 : ℝ) * H
  · intro H
    field_simp at H ⊢
    linear_combination (-1 : ℝ) * H

noncomputable def planckSI : ℝ := 662607015 / 10 ^ 42

noncomputable def boltzmannSI : ℝ := 1380649 / 10 ^ 29

noncomputable def helium4AtomMass : ℝ := 66464791 / 10 ^ 34

noncomputable def helium4LiquidDensity : ℝ := 1461049 / 10 ^ 4

noncomputable def heliumIdealBoseTc (ρ : ℝ) : ℝ :=
  idealBoseTc planckSI boltzmannSI helium4AtomMass (ρ / helium4AtomMass)

theorem helium4AtomMass_pos : 0 < helium4AtomMass := by
  unfold helium4AtomMass; norm_num

theorem heliumIdealBoseTc_nonneg (ρ : ℝ) (hρ : 0 ≤ ρ) : 0 ≤ heliumIdealBoseTc ρ := by
  unfold heliumIdealBoseTc idealBoseTc
  have hr := Real.rpow_nonneg
    (div_nonneg (div_nonneg hρ helium4AtomMass_pos.le) zetaThreeHalves_pos.le) ((2 : ℝ) / 3)
  have hπ := Real.pi_pos
  have hp : 0 ≤ 2 * Real.pi * (planckSI / (2 * Real.pi)) ^ 2 / (helium4AtomMass * boltzmannSI) := by
    unfold planckSI boltzmannSI helium4AtomMass
    positivity
  exact mul_nonneg hp hr

theorem heliumIdealBoseTc_cube (ρ : ℝ) (hρ : 0 ≤ ρ) :
    heliumIdealBoseTc ρ ^ 3 =
      ρ ^ 2 * (planckSI ^ 6 / (8 * helium4AtomMass ^ 5 * boltzmannSI ^ 3)) /
        (Real.pi ^ 3 * zetaThreeHalves ^ 2) := by
  have hm := helium4AtomMass_pos
  rw [heliumIdealBoseTc, idealBoseTc_cube _ _ _ _ (div_nonneg hρ hm.le), idealBoseTc_prefactor]
  have hz := zetaThreeHalves_pos.ne'
  have hπ := Real.pi_ne_zero
  have hk : boltzmannSI ≠ 0 := by unfold boltzmannSI; norm_num
  have hm' : helium4AtomMass ≠ 0 := hm.ne'
  field_simp
  ring

theorem pi_lt_rat : Real.pi < 3141593 / 10 ^ 6 := by
  have := Real.pi_lt_d6
  norm_num at this ⊢
  linarith

theorem rat_lt_pi : (3141592 / 10 ^ 6 : ℝ) < Real.pi := by
  have := Real.pi_gt_d6
  norm_num at this ⊢
  linarith

theorem heliumIdealBoseTc_cube_bounds (ρ : ℝ) (hρ : 0 < ρ) :
    ρ ^ 2 * (planckSI ^ 6 / (8 * helium4AtomMass ^ 5 * boltzmannSI ^ 3)) /
        ((3141593 / 10 ^ 6) ^ 3 * (26127 / 10 ^ 4) ^ 2) < heliumIdealBoseTc ρ ^ 3 ∧
      heliumIdealBoseTc ρ ^ 3 <
        ρ ^ 2 * (planckSI ^ 6 / (8 * helium4AtomMass ^ 5 * boltzmannSI ^ 3)) /
          ((3141592 / 10 ^ 6) ^ 3 * (26118 / 10 ^ 4) ^ 2) := by
  rw [heliumIdealBoseTc_cube ρ hρ.le]
  have hK : 0 < ρ ^ 2 * (planckSI ^ 6 / (8 * helium4AtomMass ^ 5 * boltzmannSI ^ 3)) := by
    unfold planckSI helium4AtomMass boltzmannSI
    positivity
  have hπ := Real.pi_pos
  have hz := zetaThreeHalves_pos
  obtain ⟨hzlo, hzhi⟩ := zetaThreeHalves_bracket
  have hπlo := rat_lt_pi
  have hπhi := pi_lt_rat
  constructor
  · gcongr
  · gcongr

theorem heliumIdealBoseTc_gt_of_density (ρ : ℝ) (hρ : 85 ≤ ρ) :
    (218 / 100 : ℝ) < heliumIdealBoseTc ρ := by
  have hρ0 : 0 < ρ := by linarith
  have h := (heliumIdealBoseTc_cube_bounds ρ hρ0).1
  have hK : 0 ≤ planckSI ^ 6 / (8 * helium4AtomMass ^ 5 * boltzmannSI ^ 3) := by
    unfold planckSI helium4AtomMass boltzmannSI
    positivity
  have hsq : (85 : ℝ) ^ 2 ≤ ρ ^ 2 := by nlinarith
  have h2 : (218 / 100 : ℝ) ^ 3 < heliumIdealBoseTc ρ ^ 3 := by
    refine lt_of_le_of_lt ?_ h
    rw [le_div_iff₀ (by positivity)]
    calc (218 / 100 : ℝ) ^ 3 * ((3141593 / 10 ^ 6) ^ 3 * (26127 / 10 ^ 4) ^ 2)
        ≤ 85 ^ 2 * (planckSI ^ 6 / (8 * helium4AtomMass ^ 5 * boltzmannSI ^ 3)) := by
          unfold planckSI helium4AtomMass boltzmannSI
          norm_num
      _ ≤ ρ ^ 2 * (planckSI ^ 6 / (8 * helium4AtomMass ^ 5 * boltzmannSI ^ 3)) :=
          mul_le_mul_of_nonneg_right hsq hK
  exact lt_of_pow_lt_pow_left₀ 3 (heliumIdealBoseTc_nonneg ρ hρ0.le) h2

theorem heliumIdealBoseTc_bracket :
    (3150 / 1000 : ℝ) < heliumIdealBoseTc helium4LiquidDensity ∧
      heliumIdealBoseTc helium4LiquidDensity < 3151 / 1000 := by
  have hρ : (0 : ℝ) < helium4LiquidDensity := by unfold helium4LiquidDensity; norm_num
  obtain ⟨hlo, hhi⟩ := heliumIdealBoseTc_cube_bounds helium4LiquidDensity hρ
  have hT := heliumIdealBoseTc_nonneg helium4LiquidDensity hρ.le
  constructor
  · have h3 : (3150 / 1000 : ℝ) ^ 3 < heliumIdealBoseTc helium4LiquidDensity ^ 3 := by
      refine lt_trans ?_ hlo
      rw [lt_div_iff₀ (by positivity)]
      unfold helium4LiquidDensity planckSI helium4AtomMass boltzmannSI
      norm_num
    exact lt_of_pow_lt_pow_left₀ 3 hT h3
  · have h3 : heliumIdealBoseTc helium4LiquidDensity ^ 3 < (3151 / 1000 : ℝ) ^ 3 := by
      refine lt_trans hhi ?_
      rw [div_lt_iff₀ (by positivity)]
      unfold helium4LiquidDensity planckSI helium4AtomMass boltzmannSI
      norm_num
    exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) h3

theorem heliumIdealBoseTc_overshoot :
    (1447 / 1000 : ℝ) <
        heliumIdealBoseTc helium4LiquidDensity / (helium4_lambda_temperature.value : ℝ) ∧
      heliumIdealBoseTc helium4LiquidDensity / (helium4_lambda_temperature.value : ℝ) <
        1448 / 1000 := by
  have hv : (helium4_lambda_temperature.value : ℝ) = 21768 / 10000 := by
    simp [helium4_lambda_temperature]
  obtain ⟨hlo, hhi⟩ := heliumIdealBoseTc_bracket
  rw [hv]
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

theorem heliumIdealBoseTc_misses_lambda_band (ρ : ℝ) (hρ : 85 ≤ ρ) :
    (∀ x ∈ TestablePrediction.theoreticalBound (alpha := Helium4LambdaTest),
        x < heliumIdealBoseTc ρ) ∧
      (∀ x ∈ helium4_lambda_temperature.interval, x < heliumIdealBoseTc ρ) ∧
      heliumIdealBoseTc ρ ∉ TestablePrediction.theoreticalBound (alpha := Helium4LambdaTest) ∧
      heliumIdealBoseTc ρ ∉ helium4_lambda_temperature.interval := by
  have hT := heliumIdealBoseTc_gt_of_density ρ hρ
  have hband : ∀ x ∈ TestablePrediction.theoreticalBound (alpha := Helium4LambdaTest),
      x < heliumIdealBoseTc ρ := by
    intro x hx
    change x ∈ Set.Icc (217 / 100 : ℝ) (218 / 100) at hx
    exact lt_of_le_of_lt hx.2 hT
  have hint : ∀ x ∈ helium4_lambda_temperature.interval, x < heliumIdealBoseTc ρ := by
    intro x hx
    rw [Measurement.interval, Set.mem_Icc] at hx
    simp only [helium4_lambda_temperature] at hx
    push_cast at hx
    linarith [hx.2]
  exact ⟨hband, hint, fun h => lt_irrefl _ (hband _ h), fun h => lt_irrefl _ (hint _ h)⟩

theorem heliumIdealBoseTc_in_band_at_84 :
    heliumIdealBoseTc 84 ∈ TestablePrediction.theoreticalBound (alpha := Helium4LambdaTest) := by
  change heliumIdealBoseTc 84 ∈ Set.Icc (217 / 100 : ℝ) (218 / 100)
  obtain ⟨hlo, hhi⟩ := heliumIdealBoseTc_cube_bounds 84 (by norm_num)
  have hT := heliumIdealBoseTc_nonneg 84 (by norm_num)
  constructor
  · have h3 : (217 / 100 : ℝ) ^ 3 < heliumIdealBoseTc 84 ^ 3 := by
      refine lt_trans ?_ hlo
      rw [lt_div_iff₀ (by positivity)]
      unfold planckSI helium4AtomMass boltzmannSI
      norm_num
    exact (lt_of_pow_lt_pow_left₀ 3 hT h3).le
  · have h3 : heliumIdealBoseTc 84 ^ 3 < (218 / 100 : ℝ) ^ 3 := by
      refine lt_trans hhi ?_
      rw [div_lt_iff₀ (by positivity)]
      unfold planckSI helium4AtomMass boltzmannSI
      norm_num
    exact (lt_of_pow_lt_pow_left₀ 3 (by norm_num) h3).le

theorem heliumIdealBoseTc_density_threshold_needed :
    ¬ ∀ ρ : ℝ, 84 ≤ ρ → (218 / 100 : ℝ) < heliumIdealBoseTc ρ := by
  intro H
  have h1 := H 84 le_rfl
  have h2 := heliumIdealBoseTc_in_band_at_84
  change heliumIdealBoseTc 84 ∈ Set.Icc (217 / 100 : ℝ) (218 / 100) at h2
  linarith [h2.2]

theorem unshifted_majorant_fails :
    ¬ ∀ n : ℕ, zetaTerm n ≤ 2 / Real.sqrt ((n : ℝ) + 1) - 2 / Real.sqrt ((n : ℝ) + 2) := by
  intro H
  have h0 := H 0
  have e1 : zetaTerm 0 = 1 := by unfold zetaTerm; simp
  have e2 : ((0 : ℕ) : ℝ) + 1 = 1 := by norm_num
  have e3 : ((0 : ℕ) : ℝ) + 2 = 2 := by norm_num
  rw [e1, e2, e3, Real.sqrt_one] at h0
  have hs : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hp : 0 < Real.sqrt 2 := by positivity
  have : 1 < 2 / Real.sqrt 2 := by rw [lt_div_iff₀ hp]; linarith
  linarith

example : (13 / 5 : ℝ) < (riemannZeta (3 / 2)).re ∧ (riemannZeta (3 / 2)).re < 131 / 50 := by
  obtain ⟨_, h1, h2⟩ := riemannZeta_three_halves_bracket
  constructor <;> linarith

example : zetaThreeHalves ≤ ∑ n ∈ Finset.range 0, zetaTerm n + 2 / Real.sqrt (((0 : ℕ) : ℝ) + 1 / 2) :=
  zetaThreeHalves_le_partial_add 0

example :
    (helium4LiquidDensity / helium4AtomMass) ^ 2 *
        (cm_classics_w5_thermalDeBroglieSq planckSI helium4AtomMass boltzmannSI
          (heliumIdealBoseTc helium4LiquidDensity)) ^ 3 = zetaThreeHalves ^ 2 := by
  have hρ : (0 : ℝ) < helium4LiquidDensity / helium4AtomMass := by
    unfold helium4LiquidDensity helium4AtomMass; norm_num
  have hk : (0 : ℝ) < boltzmannSI := by unfold boltzmannSI; norm_num
  have hT : 0 < heliumIdealBoseTc helium4LiquidDensity :=
    lt_trans (by norm_num) heliumIdealBoseTc_bracket.1
  exact (idealBoseTc_iff_degeneracy hk helium4AtomMass_pos hρ hT).mpr rfl

example : (218 / 100 : ℝ) < heliumIdealBoseTc (1451397 / 10 ^ 4) ∧
    (218 / 100 : ℝ) < heliumIdealBoseTc (1254075 / 10 ^ 4) :=
  ⟨heliumIdealBoseTc_gt_of_density _ (by norm_num),
    heliumIdealBoseTc_gt_of_density _ (by norm_num)⟩

example : heliumIdealBoseTc helium4LiquidDensity ∉
    TestablePrediction.theoreticalBound (alpha := Helium4LambdaTest) :=
  (heliumIdealBoseTc_misses_lambda_band _ (by unfold helium4LiquidDensity; norm_num)).2.2.1

assert_pure_kernel zetaTerm_nonneg
assert_pure_kernel zetaTerm_eq_rpow
assert_pure_kernel zetaTerm_summable
assert_pure_kernel riemannZeta_three_halves
assert_pure_kernel upper_step
assert_pure_kernel lower_step
assert_pure_kernel lowerTail_tendsto
assert_pure_kernel zetaThreeHalves_le_partial_add
assert_pure_kernel partial_add_le_zetaThreeHalves
assert_pure_kernel zetaTerm_le
assert_pure_kernel le_zetaTerm
assert_pure_kernel zetaThreeHalves_lt
assert_pure_kernel lt_zetaThreeHalves
assert_pure_kernel zetaThreeHalves_bracket
assert_pure_kernel zetaThreeHalves_pos
assert_pure_kernel riemannZeta_three_halves_bracket
assert_pure_kernel idealBoseTc_prefactor
assert_pure_kernel idealBoseTc_cube
assert_pure_kernel idealBoseTc_pos
assert_pure_kernel idealBoseTc_nonneg
assert_pure_kernel idealBoseTc_iff_degeneracy
assert_pure_kernel helium4AtomMass_pos
assert_pure_kernel heliumIdealBoseTc_nonneg
assert_pure_kernel heliumIdealBoseTc_cube
assert_pure_kernel pi_lt_rat
assert_pure_kernel rat_lt_pi
assert_pure_kernel heliumIdealBoseTc_cube_bounds
assert_pure_kernel heliumIdealBoseTc_gt_of_density
assert_pure_kernel heliumIdealBoseTc_bracket
assert_pure_kernel heliumIdealBoseTc_overshoot
assert_pure_kernel heliumIdealBoseTc_misses_lambda_band
assert_pure_kernel heliumIdealBoseTc_in_band_at_84
assert_pure_kernel heliumIdealBoseTc_density_threshold_needed
assert_pure_kernel unshifted_majorant_fails

end PhysProof.HeliumIdealBoseMiss
