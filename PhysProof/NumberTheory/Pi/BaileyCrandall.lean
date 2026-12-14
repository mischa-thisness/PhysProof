import PhysProof.NumberTheory.Pi.BorelNormality
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! BBP Identity and Bailey-Crandall Reduction — Proves the base-16 BBP identity for pi and proves unconditionally that equidistribution of the Bailey-Crandall orbit implies base-16 and base-2 normality of pi. -/

namespace PhysProof.NumberTheory.Pi

open scoped BigOperators
open Filter Topology MeasureTheory

noncomputable def bbpTerm (k : ℕ) : ℝ :=
  4 / (8 * (k : ℝ) + 1) - 2 / (8 * (k : ℝ) + 4) -
    1 / (8 * (k : ℝ) + 5) - 1 / (8 * (k : ℝ) + 6)

private noncomputable def bbpIntegrand (t : ℝ) : ℝ :=
  16 * (4 - 2 * t ^ 3 - t ^ 4 - t ^ 5) / (16 - t ^ 8)

private noncomputable def bbpAntideriv (t : ℝ) : ℝ :=
  2 * Real.log (2 - t ^ 2) - 2 * Real.log (t ^ 2 - 2 * t + 2) + 4 * Real.arctan (t - 1)

private lemma hasDerivAt_bbpAntideriv {t : ℝ} (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
    HasDerivAt bbpAntideriv (bbpIntegrand t) t := by
  rw [Set.uIcc_of_le zero_le_one] at ht
  rcases ht with ⟨ht0, ht1⟩
  have h1pos : 0 < 2 - t ^ 2 := by nlinarith
  have h2pos : 0 < t ^ 2 - 2 * t + 2 := by nlinarith
  have hden : 0 < 16 - t ^ 8 := by
    have ht8 : t ^ 8 ≤ 1 := by
      have hle : t ^ 8 ≤ (1 : ℝ) ^ 8 := pow_le_pow_left₀ ht0 ht1 8
      simpa using hle
    linarith
  have hd1 : HasDerivAt (fun x : ℝ => 2 - x ^ 2) (-2 * t) t := by
    have := ((hasDerivAt_id' t).pow 2).const_sub (2 : ℝ)
    refine this.congr_deriv ?_
    ring
  have hlog1 : HasDerivAt (fun x : ℝ => 2 * Real.log (2 - x ^ 2)) (2 * ((-2 * t) / (2 - t ^ 2))) t :=
    (hd1.log h1pos.ne').const_mul 2
  have hd2 : HasDerivAt (fun x : ℝ => x ^ 2 - 2 * x + 2) (2 * t - 2) t := by
    have := (((hasDerivAt_id' t).pow 2).sub ((hasDerivAt_id' t).const_mul 2)).add_const (2 : ℝ)
    refine this.congr_deriv ?_
    ring
  have hlog2 : HasDerivAt (fun x : ℝ => 2 * Real.log (x ^ 2 - 2 * x + 2))
      (2 * ((2 * t - 2) / (t ^ 2 - 2 * t + 2))) t :=
    (hd2.log h2pos.ne').const_mul 2
  have hd3 : HasDerivAt (fun x : ℝ => x - 1) 1 t := by
    simpa using (hasDerivAt_id' t).sub_const (1 : ℝ)
  have harc : HasDerivAt (fun x : ℝ => 4 * Real.arctan (x - 1)) (4 * (1 / (1 + (t - 1) ^ 2))) t := by
    have := (Real.hasDerivAt_arctan (t - 1)).comp t hd3
    simpa using this.const_mul 4
  have htot := (hlog1.sub hlog2).add harc
  refine htot.congr_deriv ?_
  have hq : 1 + (t - 1) ^ 2 = t ^ 2 - 2 * t + 2 := by ring
  rw [hq]
  unfold bbpIntegrand
  have h1ne : 2 - t ^ 2 ≠ 0 := h1pos.ne'
  have h2ne : t ^ 2 - 2 * t + 2 ≠ 0 := h2pos.ne'
  have hdenne : 16 - t ^ 8 ≠ 0 := hden.ne'
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h1ne h2ne) hdenne)
  have hL1 : (2 - t ^ 2) * (t ^ 2 - 2 * t + 2) * (16 - t ^ 8) *
      (2 * (-2 * t / (2 - t ^ 2))) =
      -4 * t * (t ^ 2 - 2 * t + 2) * (16 - t ^ 8) := by
    calc
      (2 - t ^ 2) * (t ^ 2 - 2 * t + 2) * (16 - t ^ 8) * (2 * (-2 * t / (2 - t ^ 2)))
          = (-4 * t * (t ^ 2 - 2 * t + 2) * (16 - t ^ 8)) * ((2 - t ^ 2) / (2 - t ^ 2)) := by ring
      _ = -4 * t * (t ^ 2 - 2 * t + 2) * (16 - t ^ 8) := by rw [div_self h1ne, mul_one]
  have hL2 : (2 - t ^ 2) * (t ^ 2 - 2 * t + 2) * (16 - t ^ 8) *
      (2 * ((2 * t - 2) / (t ^ 2 - 2 * t + 2))) =
      2 * (2 * t - 2) * (2 - t ^ 2) * (16 - t ^ 8) := by
    calc
      (2 - t ^ 2) * (t ^ 2 - 2 * t + 2) * (16 - t ^ 8) *
          (2 * ((2 * t - 2) / (t ^ 2 - 2 * t + 2)))
          = (2 * (2 * t - 2) * (2 - t ^ 2) * (16 - t ^ 8)) *
              ((t ^ 2 - 2 * t + 2) / (t ^ 2 - 2 * t + 2)) := by ring
      _ = 2 * (2 * t - 2) * (2 - t ^ 2) * (16 - t ^ 8) := by rw [div_self h2ne, mul_one]
  have hL3 : (2 - t ^ 2) * (t ^ 2 - 2 * t + 2) * (16 - t ^ 8) *
      (4 * (1 / (t ^ 2 - 2 * t + 2))) =
      4 * (2 - t ^ 2) * (16 - t ^ 8) := by
    calc
      (2 - t ^ 2) * (t ^ 2 - 2 * t + 2) * (16 - t ^ 8) * (4 * (1 / (t ^ 2 - 2 * t + 2)))
          = (4 * (2 - t ^ 2) * (16 - t ^ 8)) * ((t ^ 2 - 2 * t + 2) / (t ^ 2 - 2 * t + 2)) := by ring
      _ = 4 * (2 - t ^ 2) * (16 - t ^ 8) := by rw [div_self h2ne, mul_one]
  have hR : (2 - t ^ 2) * (t ^ 2 - 2 * t + 2) * (16 - t ^ 8) *
      (16 * (4 - 2 * t ^ 3 - t ^ 4 - t ^ 5) / (16 - t ^ 8)) =
      (2 - t ^ 2) * (t ^ 2 - 2 * t + 2) * (16 * (4 - 2 * t ^ 3 - t ^ 4 - t ^ 5)) := by
    calc
      (2 - t ^ 2) * (t ^ 2 - 2 * t + 2) * (16 - t ^ 8) *
          (16 * (4 - 2 * t ^ 3 - t ^ 4 - t ^ 5) / (16 - t ^ 8))
          = ((2 - t ^ 2) * (t ^ 2 - 2 * t + 2) * (16 * (4 - 2 * t ^ 3 - t ^ 4 - t ^ 5))) *
              ((16 - t ^ 8) / (16 - t ^ 8)) := by ring
      _ = (2 - t ^ 2) * (t ^ 2 - 2 * t + 2) * (16 * (4 - 2 * t ^ 3 - t ^ 4 - t ^ 5)) := by
        rw [div_self hdenne, mul_one]
  rw [mul_add, mul_sub, hL1, hL2, hL3, hR]
  ring

private lemma continuousOn_bbpIntegrand : ContinuousOn bbpIntegrand (Set.uIcc (0 : ℝ) 1) := by
  rw [Set.uIcc_of_le zero_le_one]
  have hnum : ContinuousOn (fun t : ℝ => 16 * (4 - 2 * t ^ 3 - t ^ 4 - t ^ 5)) (Set.Icc 0 1) := by
    fun_prop
  have hden : ContinuousOn (fun t : ℝ => 16 - t ^ 8) (Set.Icc 0 1) := by
    fun_prop
  exact hnum.div hden fun t ht => by
    have ht8 : t ^ 8 ≤ 1 := by
      simpa using pow_le_pow_left₀ ht.1 ht.2 8
    linarith

private lemma integral_bbpIntegrand : ∫ t in (0 : ℝ)..1, bbpIntegrand t = Real.pi := by
  have hint : IntervalIntegrable bbpIntegrand volume (0 : ℝ) 1 :=
    continuousOn_bbpIntegrand.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hasDerivAt_bbpAntideriv ht) hint]
  unfold bbpAntideriv
  norm_num [Real.arctan_neg, Real.arctan_one]
  ring

private lemma integral_bbpTerm_piece (k : ℕ) :
    ∫ t in (0 : ℝ)..1, (t ^ 8 / 16) ^ k * (4 - 2 * t ^ 3 - t ^ 4 - t ^ 5) =
      (16 : ℝ) ^ (-(k : ℤ)) * bbpTerm k := by
  have hrewrite :
      (fun t : ℝ => (t ^ 8 / 16) ^ k * (4 - 2 * t ^ 3 - t ^ 4 - t ^ 5)) =
      fun t : ℝ => (16 : ℝ) ^ (-(k : ℤ)) *
        (4 * t ^ (8 * k) - 2 * t ^ (8 * k + 3) - t ^ (8 * k + 4) - t ^ (8 * k + 5)) := by
    funext t
    rw [div_pow, ← pow_mul, zpow_neg, zpow_natCast, div_eq_mul_inv]
    simp only [pow_add]
    ring
  rw [hrewrite, intervalIntegral.integral_const_mul]
  congr 1
  have hint_pow : ∀ m : ℕ, IntervalIntegrable (fun t : ℝ => t ^ m) volume (0 : ℝ) 1 :=
    fun m => (continuous_pow m).intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub
      ((((hint_pow (8 * k)).const_mul 4).sub ((hint_pow (8 * k + 3)).const_mul 2)).sub (hint_pow (8 * k + 4)))
      (hint_pow (8 * k + 5)),
    intervalIntegral.integral_sub
      (((hint_pow (8 * k)).const_mul 4).sub ((hint_pow (8 * k + 3)).const_mul 2))
      (hint_pow (8 * k + 4)),
    intervalIntegral.integral_sub
      ((hint_pow (8 * k)).const_mul 4) ((hint_pow (8 * k + 3)).const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow, integral_pow, integral_pow]
  unfold bbpTerm
  simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
  push_cast
  ring

theorem hasSum_bbp_pi :
    HasSum (fun k : ℕ => (16 : ℝ) ^ (-(k : ℤ)) * bbpTerm k) Real.pi := by
  let F : ℕ → ℝ → ℝ := fun k t => (t ^ 8 / 16) ^ k * (4 - 2 * t ^ 3 - t ^ 4 - t ^ 5)
  let bound : ℕ → ℝ → ℝ := fun k _ => 8 * (1 / 16 : ℝ) ^ k
  have hsum_geom : Summable fun k : ℕ => (1 / 16 : ℝ) ^ k :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hbound_summ : Summable fun k : ℕ => (8 : ℝ) * (1 / 16 : ℝ) ^ k := hsum_geom.mul_left 8
  have hmeas : ∀ k : ℕ, AEStronglyMeasurable (F k) (volume.restrict (Set.uIoc (0 : ℝ) 1)) :=
    fun k => (by fun_prop : Continuous (F k)).aestronglyMeasurable
  have hbound : ∀ k : ℕ, ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 → ‖F k t‖ ≤ bound k t := by
    intro k
    refine Filter.Eventually.of_forall fun t ht => ?_
    rw [Set.uIoc_of_le zero_le_one, Set.mem_Ioc] at ht
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : t ≤ 1 := ht.2
    have hpow_le : t ^ 8 / 16 ≤ 1 / 16 := by
      have ht8 : t ^ 8 ≤ 1 := by
        simpa using pow_le_pow_left₀ ht0 ht1 8
      linarith
    have hpow_nn : 0 ≤ t ^ 8 / 16 := by positivity
    have hpoly : |4 - 2 * t ^ 3 - t ^ 4 - t ^ 5| ≤ 8 := by
      have ht3 : t ^ 3 ≤ 1 := by simpa using pow_le_pow_left₀ ht0 ht1 3
      have ht4 : t ^ 4 ≤ 1 := by simpa using pow_le_pow_left₀ ht0 ht1 4
      have ht5 : t ^ 5 ≤ 1 := by simpa using pow_le_pow_left₀ ht0 ht1 5
      have ht30 : 0 ≤ t ^ 3 := pow_nonneg ht0 3
      have ht40 : 0 ≤ t ^ 4 := pow_nonneg ht0 4
      have ht50 : 0 ≤ t ^ 5 := pow_nonneg ht0 5
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    dsimp only [F, bound]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hpow_nn k)]
    calc
      (t ^ 8 / 16) ^ k * |4 - 2 * t ^ 3 - t ^ 4 - t ^ 5|
          ≤ (1 / 16 : ℝ) ^ k * 8 :=
        mul_le_mul (pow_le_pow_left₀ hpow_nn hpow_le k) hpoly (abs_nonneg _) (by positivity)
      _ = 8 * (1 / 16 : ℝ) ^ k := mul_comm _ _
  have hlim : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 → HasSum (fun k => F k t) (bbpIntegrand t) := by
    refine Filter.Eventually.of_forall fun t ht => ?_
    rw [Set.uIoc_of_le zero_le_one, Set.mem_Ioc] at ht
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : t ≤ 1 := ht.2
    have hlt : t ^ 8 / 16 < 1 := by
      have ht8 : t ^ 8 ≤ 1 := by simpa using pow_le_pow_left₀ ht0 ht1 8
      linarith
    have hgeom := (hasSum_geometric_of_lt_one (by positivity : 0 ≤ t ^ 8 / 16) hlt).mul_right
      (4 - 2 * t ^ 3 - t ^ 4 - t ^ 5)
    convert hgeom using 1
    unfold bbpIntegrand
    have hne : 16 - t ^ 8 ≠ 0 := by linarith
    field_simp [hne]
  have hbound_int : IntervalIntegrable (fun t : ℝ => ∑' n : ℕ, bound n t) volume (0 : ℝ) 1 := by
    simpa only [bound] using
      (intervalIntegrable_const (c := ∑' n : ℕ, (8 : ℝ) * (1 / 16 : ℝ) ^ n) (a := (0 : ℝ)) (b := 1))
  have hmain := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := (0 : ℝ)) (b := 1) (F := F) (f := bbpIntegrand) bound
    hmeas hbound (Filter.Eventually.of_forall fun _ _ => hbound_summ) hbound_int hlim
  simp_rw [F, integral_bbpTerm_piece] at hmain
  rwa [integral_bbpIntegrand] at hmain

theorem bbp_pi_identity :
    Real.pi =
      ∑' k : ℕ, (16 : ℝ) ^ (-(k : ℤ)) *
        (4 / (8 * (k : ℝ) + 1) - 2 / (8 * (k : ℝ) + 4) -
          1 / (8 * (k : ℝ) + 5) - 1 / (8 * (k : ℝ) + 6)) :=
  hasSum_bbp_pi.tsum_eq.symm

noncomputable def baileyCrandallR (n : ℕ) : ℝ :=
  (120 * (n : ℝ) ^ 2 - 89 * (n : ℝ) + 16) /
    (512 * (n : ℝ) ^ 4 - 1024 * (n : ℝ) ^ 3 + 712 * (n : ℝ) ^ 2 - 206 * (n : ℝ) + 21)

private lemma baileyCrandallR_denom_eq (n : ℕ) :
    512 * (n : ℝ) ^ 4 - 1024 * (n : ℝ) ^ 3 + 712 * (n : ℝ) ^ 2 - 206 * (n : ℝ) + 21 =
      (8 * (n : ℝ) - 7) * (2 * (n : ℝ) - 1) * (8 * (n : ℝ) - 3) * (4 * (n : ℝ) - 1) := by
  ring

theorem baileyCrandallR_succ_eq_bbpTerm (k : ℕ) :
    baileyCrandallR (k + 1) = bbpTerm k := by
  unfold baileyCrandallR bbpTerm
  push_cast
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have h1 : 8 * (k : ℝ) + 1 ≠ 0 := by linarith
  have h2 : 8 * (k : ℝ) + 4 ≠ 0 := by linarith
  have h3 : 8 * (k : ℝ) + 5 ≠ 0 := by linarith
  have h4 : 8 * (k : ℝ) + 6 ≠ 0 := by linarith
  set D : ℝ := (8 * (k : ℝ) + 1) * (8 * (k : ℝ) + 4) * (8 * (k : ℝ) + 5) * (8 * (k : ℝ) + 6)
  have hDne : D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4
  have hD_eq :
      D = 8 * (512 * ((k : ℝ) + 1) ^ 4 - 1024 * ((k : ℝ) + 1) ^ 3 +
        712 * ((k : ℝ) + 1) ^ 2 - 206 * ((k : ℝ) + 1) + 21) := by
    dsimp only [D]; ring
  have hden_ne :
      512 * ((k : ℝ) + 1) ^ 4 - 1024 * ((k : ℝ) + 1) ^ 3 +
        712 * ((k : ℝ) + 1) ^ 2 - 206 * ((k : ℝ) + 1) + 21 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hD_eq
    exact hDne hD_eq
  apply mul_left_cancel₀ hDne
  have hL :
      D * ((120 * ((k : ℝ) + 1) ^ 2 - 89 * ((k : ℝ) + 1) + 16) /
        (512 * ((k : ℝ) + 1) ^ 4 - 1024 * ((k : ℝ) + 1) ^ 3 +
          712 * ((k : ℝ) + 1) ^ 2 - 206 * ((k : ℝ) + 1) + 21)) =
      8 * (120 * ((k : ℝ) + 1) ^ 2 - 89 * ((k : ℝ) + 1) + 16) := by
    rw [hD_eq, mul_assoc, mul_div_cancel₀ _ hden_ne]
  have hR1 : D * (4 / (8 * (k : ℝ) + 1)) =
      4 * (8 * (k : ℝ) + 4) * (8 * (k : ℝ) + 5) * (8 * (k : ℝ) + 6) := by
    dsimp only [D]
    calc
      (8 * (k : ℝ) + 1) * (8 * (k : ℝ) + 4) * (8 * (k : ℝ) + 5) * (8 * (k : ℝ) + 6) *
          (4 / (8 * (k : ℝ) + 1))
          = (4 * (8 * (k : ℝ) + 4) * (8 * (k : ℝ) + 5) * (8 * (k : ℝ) + 6)) *
              ((8 * (k : ℝ) + 1) / (8 * (k : ℝ) + 1)) := by ring
      _ = 4 * (8 * (k : ℝ) + 4) * (8 * (k : ℝ) + 5) * (8 * (k : ℝ) + 6) := by
        rw [div_self h1, mul_one]
  have hR2 : D * (2 / (8 * (k : ℝ) + 4)) =
      2 * (8 * (k : ℝ) + 1) * (8 * (k : ℝ) + 5) * (8 * (k : ℝ) + 6) := by
    dsimp only [D]
    calc
      (8 * (k : ℝ) + 1) * (8 * (k : ℝ) + 4) * (8 * (k : ℝ) + 5) * (8 * (k : ℝ) + 6) *
          (2 / (8 * (k : ℝ) + 4))
          = (2 * (8 * (k : ℝ) + 1) * (8 * (k : ℝ) + 5) * (8 * (k : ℝ) + 6)) *
              ((8 * (k : ℝ) + 4) / (8 * (k : ℝ) + 4)) := by ring
      _ = 2 * (8 * (k : ℝ) + 1) * (8 * (k : ℝ) + 5) * (8 * (k : ℝ) + 6) := by
        rw [div_self h2, mul_one]
  have hR3 : D * (1 / (8 * (k : ℝ) + 5)) =
      (8 * (k : ℝ) + 1) * (8 * (k : ℝ) + 4) * (8 * (k : ℝ) + 6) := by
    dsimp only [D]
    calc
      (8 * (k : ℝ) + 1) * (8 * (k : ℝ) + 4) * (8 * (k : ℝ) + 5) * (8 * (k : ℝ) + 6) *
          (1 / (8 * (k : ℝ) + 5))
          = ((8 * (k : ℝ) + 1) * (8 * (k : ℝ) + 4) * (8 * (k : ℝ) + 6)) *
              ((8 * (k : ℝ) + 5) / (8 * (k : ℝ) + 5)) := by ring
      _ = (8 * (k : ℝ) + 1) * (8 * (k : ℝ) + 4) * (8 * (k : ℝ) + 6) := by
        rw [div_self h3, mul_one]
  have hR4 : D * (1 / (8 * (k : ℝ) + 6)) =
      (8 * (k : ℝ) + 1) * (8 * (k : ℝ) + 4) * (8 * (k : ℝ) + 5) := by
    dsimp only [D]
    calc
      (8 * (k : ℝ) + 1) * (8 * (k : ℝ) + 4) * (8 * (k : ℝ) + 5) * (8 * (k : ℝ) + 6) *
          (1 / (8 * (k : ℝ) + 6))
          = ((8 * (k : ℝ) + 1) * (8 * (k : ℝ) + 4) * (8 * (k : ℝ) + 5)) *
              ((8 * (k : ℝ) + 6) / (8 * (k : ℝ) + 6)) := by ring
      _ = (8 * (k : ℝ) + 1) * (8 * (k : ℝ) + 4) * (8 * (k : ℝ) + 5) := by
        rw [div_self h4, mul_one]
  rw [hL, mul_sub, mul_sub, mul_sub, hR1, hR2, hR3, hR4]
  ring

theorem baileyCrandallR_pos {n : ℕ} (hn : 1 ≤ n) : 0 < baileyCrandallR n := by
  unfold baileyCrandallR
  rw [baileyCrandallR_denom_eq]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnum : 0 < 120 * (n : ℝ) ^ 2 - 89 * (n : ℝ) + 16 := by nlinarith
  have hden : 0 < (8 * (n : ℝ) - 7) * (2 * (n : ℝ) - 1) * (8 * (n : ℝ) - 3) * (4 * (n : ℝ) - 1) := by
    have f1 : 0 < 8 * (n : ℝ) - 7 := by linarith
    have f2 : 0 < 2 * (n : ℝ) - 1 := by linarith
    have f3 : 0 < 8 * (n : ℝ) - 3 := by linarith
    have f4 : 0 < 4 * (n : ℝ) - 1 := by linarith
    positivity
  exact div_pos hnum hden

theorem baileyCrandallR_le {n : ℕ} (hn : 1 ≤ n) :
    baileyCrandallR n ≤ 8 / (n : ℝ) ^ 2 := by
  unfold baileyCrandallR
  rw [baileyCrandallR_denom_eq]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hnum : 120 * (n : ℝ) ^ 2 - 89 * (n : ℝ) + 16 ≤ 120 * (n : ℝ) ^ 2 := by linarith
  have hden : 15 * (n : ℝ) ^ 4 ≤
      (8 * (n : ℝ) - 7) * (2 * (n : ℝ) - 1) * (8 * (n : ℝ) - 3) * (4 * (n : ℝ) - 1) := by
    have f1 : (n : ℝ) ≤ 8 * (n : ℝ) - 7 := by linarith
    have f2 : (n : ℝ) ≤ 2 * (n : ℝ) - 1 := by linarith
    have f3 : 5 * (n : ℝ) ≤ 8 * (n : ℝ) - 3 := by linarith
    have f4 : 3 * (n : ℝ) ≤ 4 * (n : ℝ) - 1 := by linarith
    have p12 : (n : ℝ) * (n : ℝ) ≤ (8 * (n : ℝ) - 7) * (2 * (n : ℝ) - 1) :=
      mul_le_mul f1 f2 hn0.le (by linarith)
    have p34 : (5 * (n : ℝ)) * (3 * (n : ℝ)) ≤ (8 * (n : ℝ) - 3) * (4 * (n : ℝ) - 1) :=
      mul_le_mul f3 f4 (by positivity) (by linarith)
    have pall := mul_le_mul p12 p34 (by positivity) (by nlinarith)
    linarith [show (n : ℝ) * (n : ℝ) * (5 * (n : ℝ) * (3 * (n : ℝ))) = 15 * (n : ℝ) ^ 4 by ring]
  have hden_pos : 0 < (8 * (n : ℝ) - 7) * (2 * (n : ℝ) - 1) * (8 * (n : ℝ) - 3) * (4 * (n : ℝ) - 1) := by
    linarith [show (0 : ℝ) < 15 * (n : ℝ) ^ 4 by positivity]
  rw [div_le_div_iff₀ hden_pos (sq_pos_of_pos hn0)]
  nlinarith [sq_pos_of_pos hn0]

noncomputable def baileyCrandallOrbit : ℕ → ℝ
  | 0 => 0
  | n + 1 => Int.fract (16 * baileyCrandallOrbit n + baileyCrandallR (n + 1))

private lemma fract_sixteen_mul_fract_add (x y : ℝ) :
    Int.fract (16 * Int.fract x + y) = Int.fract (16 * x + y) := by
  rw [show 16 * Int.fract x + y = (16 * x + y) - (((16 * ⌊x⌋ : ℤ) : ℝ)) by
    rw [Int.fract]; push_cast; ring]
  exact Int.fract_sub_intCast _ _

theorem baileyCrandallOrbit_eq_fract_partialSum : ∀ n : ℕ,
    baileyCrandallOrbit n =
      Int.fract (∑ k ∈ Finset.range n, (16 : ℝ) ^ (n - 1 - k) * baileyCrandallR (k + 1))
  | 0 => by simp [baileyCrandallOrbit]
  | n + 1 => by
    rw [baileyCrandallOrbit, baileyCrandallOrbit_eq_fract_partialSum n,
      fract_sixteen_mul_fract_add]
    congr 1
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hexp : n - k = (n - 1 - k) + 1 := by omega
    rw [hexp, pow_succ', mul_assoc]

noncomputable def baileyCrandallTail (n : ℕ) : ℝ :=
  ∑' m : ℕ, (16 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) * baileyCrandallR (n + m + 1)

private lemma summable_baileyCrandallTail (n : ℕ) :
    Summable fun m : ℕ => (16 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) * baileyCrandallR (n + m + 1) := by
  have hgeom : Summable fun m : ℕ => (8 / ((n + 1 : ℕ) : ℝ) ^ 2) * (1 / 16 : ℝ) ^ (m + 1) :=
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num)).comp_injective
      Nat.succ_injective).mul_left _
  refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) hgeom
  · exact mul_nonneg (by positivity) (baileyCrandallR_pos (by omega)).le
  · have hR : baileyCrandallR (n + m + 1) ≤ 8 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
      refine (baileyCrandallR_le (by omega)).trans ?_
      refine div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos (Nat.cast_pos.mpr (by omega))) ?_
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : n + 1 ≤ n + m + 1)) 2
    have hpow : (16 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) = (1 / 16 : ℝ) ^ (m + 1) := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    rw [hpow, mul_comm]
    exact mul_le_mul_of_nonneg_right hR (by positivity)

theorem baileyCrandallTail_nonneg (n : ℕ) : 0 ≤ baileyCrandallTail n :=
  tsum_nonneg fun m => mul_nonneg (by positivity) (baileyCrandallR_pos (by omega)).le

theorem baileyCrandallTail_le (n : ℕ) :
    baileyCrandallTail n ≤ 8 / (15 * ((n + 1 : ℕ) : ℝ) ^ 2) := by
  have hgeom_sum : HasSum (fun m : ℕ => (1 / 16 : ℝ) ^ (m + 1)) (1 / 15 : ℝ) := by
    have h0 := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num)).mul_left (1 / 16 : ℝ)
    convert h0 using 1
    · funext m; rw [pow_succ']
    · norm_num
  have hmaj := hgeom_sum.mul_left (8 / ((n + 1 : ℕ) : ℝ) ^ 2)
  refine (Summable.tsum_le_tsum (fun m => ?_) (summable_baileyCrandallTail n) hmaj.summable).trans ?_
  · have hR : baileyCrandallR (n + m + 1) ≤ 8 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
      refine (baileyCrandallR_le (by omega)).trans ?_
      refine div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos (Nat.cast_pos.mpr (by omega))) ?_
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : n + 1 ≤ n + m + 1)) 2
    have hpow : (16 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) = (1 / 16 : ℝ) ^ (m + 1) := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    rw [hpow, mul_comm]
    exact mul_le_mul_of_nonneg_right hR (by positivity)
  · rw [hmaj.tsum_eq]
    refine le_of_eq ?_
    ring

theorem pow_sixteen_mul_pi_eq (n : ℕ) :
    (16 : ℝ) ^ n * Real.pi =
      (∑ k ∈ Finset.range (n + 1), (16 : ℝ) ^ (n - k) * baileyCrandallR (k + 1)) +
        baileyCrandallTail (n + 1) := by
  have hpi : Real.pi = ∑' k : ℕ, (16 : ℝ) ^ (-(k : ℤ)) * baileyCrandallR (k + 1) := by
    rw [hasSum_bbp_pi.tsum_eq.symm]
    exact tsum_congr fun k => by rw [baileyCrandallR_succ_eq_bbpTerm]
  have hsumm : Summable fun k : ℕ => (16 : ℝ) ^ (-(k : ℤ)) * baileyCrandallR (k + 1) := by
    simpa only [baileyCrandallR_succ_eq_bbpTerm] using hasSum_bbp_pi.summable
  rw [hpi, ← hsumm.sum_add_tsum_nat_add (n + 1), mul_add, Finset.mul_sum, ← tsum_mul_left]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [← mul_assoc]
    congr 1
    have hne : (16 : ℝ) ≠ 0 := by norm_num
    rw [← zpow_natCast (16 : ℝ) n, ← zpow_add₀ hne,
      show (n : ℤ) + -(k : ℤ) = ((n - k : ℕ) : ℤ) by omega, zpow_natCast]
  · unfold baileyCrandallTail
    refine tsum_congr fun m => ?_
    rw [← mul_assoc]
    have hidx : m + (n + 1) + 1 = n + 1 + m + 1 := by omega
    rw [hidx]
    congr 1
    have hne : (16 : ℝ) ≠ 0 := by norm_num
    rw [← zpow_natCast (16 : ℝ) n, ← zpow_add₀ hne]
    congr 1
    omega

theorem baileyCrandall_distInt_le (n : ℕ) :
    Real.distInt (baileyCrandallOrbit (n + 1) - (16 : ℝ) ^ n * Real.pi) ≤
      8 / (15 * ((n + 2 : ℕ) : ℝ) ^ 2) := by
  set P : ℝ := ∑ k ∈ Finset.range (n + 1), (16 : ℝ) ^ (n - k) * baileyCrandallR (k + 1)
  have horb : baileyCrandallOrbit (n + 1) = Int.fract P := by
    simpa only [Nat.add_sub_cancel, P] using baileyCrandallOrbit_eq_fract_partialSum (n + 1)
  have hpi := pow_sixteen_mul_pi_eq n
  have hsub : baileyCrandallOrbit (n + 1) - (16 : ℝ) ^ n * Real.pi =
      -baileyCrandallTail (n + 1) - (⌊P⌋ : ℝ) := by
    rw [horb, Int.fract, hpi]
    dsimp only [P]
    ring
  rw [hsub, Real.distInt_sub_intCast, Real.distInt_neg]
  calc
    Real.distInt (baileyCrandallTail (n + 1))
        ≤ |baileyCrandallTail (n + 1)| := Real.distInt_le_abs _
    _ = baileyCrandallTail (n + 1) := abs_of_nonneg (baileyCrandallTail_nonneg (n + 1))
    _ ≤ 8 / (15 * ((n + 2 : ℕ) : ℝ) ^ 2) := by
      simpa only [Nat.add_assoc] using baileyCrandallTail_le (n + 1)

theorem baileyCrandall_orbit_sub_fract_pow_pi_distInt_tendsto_zero :
    Tendsto
      (fun n : ℕ => Real.distInt (baileyCrandallOrbit (n + 1) - Int.fract ((16 : ℝ) ^ n * Real.pi)))
      atTop (nhds 0) := by
  have heq : ∀ n : ℕ,
      Real.distInt (baileyCrandallOrbit (n + 1) - Int.fract ((16 : ℝ) ^ n * Real.pi)) =
        Real.distInt (baileyCrandallOrbit (n + 1) - (16 : ℝ) ^ n * Real.pi) := fun n => by
    rw [show baileyCrandallOrbit (n + 1) - Int.fract ((16 : ℝ) ^ n * Real.pi) =
        (baileyCrandallOrbit (n + 1) - (16 : ℝ) ^ n * Real.pi) + (⌊(16 : ℝ) ^ n * Real.pi⌋ : ℝ) by
      rw [Int.fract]; ring, Real.distInt_add_intCast]
  simp_rw [heq]
  have hupper : Tendsto (fun n : ℕ => 8 / (15 * ((n + 2 : ℕ) : ℝ) ^ 2)) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => (1 / ((n + 2 : ℕ) : ℝ))) atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)
    have h2 : Tendsto (fun n : ℕ => (8 / 15 : ℝ) * ((1 / ((n + 2 : ℕ) : ℝ)) * (1 / ((n + 2 : ℕ) : ℝ))))
        atTop (nhds 0) := by
      simpa only [mul_zero] using (h1.mul h1).const_mul (8 / 15 : ℝ)
    refine h2.congr fun n => ?_
    ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun n => Real.distInt_nonneg _) baileyCrandall_distInt_le

theorem baileyCrandall_orbit_sub_fract_pow_pi_tendsto_zero :
    Tendsto
      (fun n : ℕ =>
        CircleMethod.stdExp (baileyCrandallOrbit (n + 1)) -
          CircleMethod.stdExp (Int.fract ((16 : ℝ) ^ n * Real.pi)))
      atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hupper : Tendsto
      (fun n : ℕ => 2 * Real.pi *
        Real.distInt (baileyCrandallOrbit (n + 1) - Int.fract ((16 : ℝ) ^ n * Real.pi)))
      atTop (nhds 0) := by
    simpa only [mul_zero] using baileyCrandall_orbit_sub_fract_pow_pi_distInt_tendsto_zero.const_mul (2 * Real.pi)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ => norm_nonneg _)
    (fun n => CircleMethod.norm_stdExp_sub_stdExp_le_two_pi_mul_distInt _ _)

private lemma sum_Icc_inv_add_two_sq_le_one (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 ≤ 1 := by
  have hle : ∀ n ∈ Finset.Icc 1 N,
      (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 ≤
        1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ) := by
    intro n _
    have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiff : ((n + 2 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
    have hrew : 1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ) =
        1 / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) := by
      field_simp [h1.ne', h2.ne']
      linarith
    rw [hrew]
    exact one_div_le_one_div_of_le (mul_pos h1 h2) (by
      have : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ n + 2)
      nlinarith)
  have htele : ∀ M : ℕ,
      ∑ n ∈ Finset.Icc 1 M, (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) =
        1 / 2 - 1 / ((M + 2 : ℕ) : ℝ) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 M), ih]
      push_cast
      ring
  calc
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2
        ≤ ∑ n ∈ Finset.Icc 1 N, (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) :=
      Finset.sum_le_sum hle
    _ = 1 / 2 - 1 / ((N + 2 : ℕ) : ℝ) := htele N
    _ ≤ 1 := by
      have : 0 ≤ 1 / ((N + 2 : ℕ) : ℝ) := by positivity
      linarith

theorem baileyCrandall_weyl_sum_diff_le (h : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    ‖(N : ℂ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h : ℝ) * baileyCrandallOrbit (n + 1))) -
      (N : ℂ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h : ℝ) * ((16 : ℝ) ^ n * Real.pi)))‖ ≤
      16 * Real.pi * (h : ℝ) / (15 * (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  have hdist_mul : ∀ n : ℕ,
      Real.distInt ((h : ℝ) * baileyCrandallOrbit (n + 1) - (h : ℝ) * ((16 : ℝ) ^ n * Real.pi)) ≤
        (h : ℝ) * Real.distInt (baileyCrandallOrbit (n + 1) - (16 : ℝ) ^ n * Real.pi) := by
    intro n
    obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq (baileyCrandallOrbit (n + 1) - (16 : ℝ) ^ n * Real.pi)
    rw [hm, ← mul_sub]
    calc
      Real.distInt ((h : ℝ) * (baileyCrandallOrbit (n + 1) - (16 : ℝ) ^ n * Real.pi))
          ≤ |(h : ℝ) * (baileyCrandallOrbit (n + 1) - (16 : ℝ) ^ n * Real.pi) - (((h : ℤ) * m : ℤ) : ℝ)| :=
        Real.distInt_le_abs_sub_int _ ((h : ℤ) * m)
      _ = |(h : ℝ) * (baileyCrandallOrbit (n + 1) - (16 : ℝ) ^ n * Real.pi - (m : ℝ))| := by
        push_cast; ring_nf
      _ = (h : ℝ) * |baileyCrandallOrbit (n + 1) - (16 : ℝ) ^ n * Real.pi - (m : ℝ)| := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg h)]
  have hsum_le :
      ‖∑ n ∈ Finset.Icc 1 N,
        (CircleMethod.stdExp ((h : ℝ) * baileyCrandallOrbit (n + 1)) -
          CircleMethod.stdExp ((h : ℝ) * ((16 : ℝ) ^ n * Real.pi)))‖ ≤
      16 * Real.pi * (h : ℝ) / 15 := by
    calc
      ‖∑ n ∈ Finset.Icc 1 N,
          (CircleMethod.stdExp ((h : ℝ) * baileyCrandallOrbit (n + 1)) -
            CircleMethod.stdExp ((h : ℝ) * ((16 : ℝ) ^ n * Real.pi)))‖
          ≤ ∑ n ∈ Finset.Icc 1 N,
              ‖CircleMethod.stdExp ((h : ℝ) * baileyCrandallOrbit (n + 1)) -
                CircleMethod.stdExp ((h : ℝ) * ((16 : ℝ) ^ n * Real.pi))‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 N,
            (16 * Real.pi * (h : ℝ) / 15) * ((1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun n _ => ?_
          calc
            ‖CircleMethod.stdExp ((h : ℝ) * baileyCrandallOrbit (n + 1)) -
                CircleMethod.stdExp ((h : ℝ) * ((16 : ℝ) ^ n * Real.pi))‖
                ≤ 2 * Real.pi * Real.distInt ((h : ℝ) * baileyCrandallOrbit (n + 1) -
                    (h : ℝ) * ((16 : ℝ) ^ n * Real.pi)) :=
              CircleMethod.norm_stdExp_sub_stdExp_le_two_pi_mul_distInt _ _
            _ ≤ 2 * Real.pi * ((h : ℝ) * Real.distInt (baileyCrandallOrbit (n + 1) - (16 : ℝ) ^ n * Real.pi)) :=
              mul_le_mul_of_nonneg_left (hdist_mul n) (by positivity)
            _ ≤ 2 * Real.pi * ((h : ℝ) * (8 / (15 * ((n + 2 : ℕ) : ℝ) ^ 2))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (baileyCrandall_distInt_le n) (Nat.cast_nonneg h))
                (by positivity)
            _ = (16 * Real.pi * (h : ℝ) / 15) * ((1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2) := by ring
      _ = (16 * Real.pi * (h : ℝ) / 15) * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ (16 * Real.pi * (h : ℝ) / 15) * 1 :=
        mul_le_mul_of_nonneg_left (sum_Icc_inv_add_two_sq_le_one N) (by positivity)
      _ = 16 * Real.pi * (h : ℝ) / 15 := mul_one _
  calc
    (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc 1 N,
        (CircleMethod.stdExp ((h : ℝ) * baileyCrandallOrbit (n + 1)) -
          CircleMethod.stdExp ((h : ℝ) * ((16 : ℝ) ^ n * Real.pi)))‖
        ≤ (N : ℝ)⁻¹ * (16 * Real.pi * (h : ℝ) / 15) :=
      mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 16 * Real.pi * (h : ℝ) / (15 * (N : ℝ)) := by ring

theorem baileyCrandall_equidistributed_iff_pow_pi :
    Real.IsEquidistributedModOne baileyCrandallOrbit ↔
      Real.IsEquidistributedModOne (fun n : ℕ => (16 : ℝ) ^ n * Real.pi) := by
  rw [← Real.isEquidistributedModOne_shift_iff 1,
    Real.isEquidistributedModOne_iff_tendsto_stdExp,
    Real.isEquidistributedModOne_iff_tendsto_stdExp]
  have hdiff : ∀ h : ℕ,
      Tendsto
        (fun N : ℕ =>
          (N : ℂ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h : ℝ) * baileyCrandallOrbit (n + 1))) -
          (N : ℂ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h : ℝ) * ((16 : ℝ) ^ n * Real.pi))))
        atTop (nhds 0) := fun h => by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hupper : Tendsto (fun N : ℕ => (16 * Real.pi * (h : ℝ) / 15) * (1 / (N : ℝ))) atTop (nhds 0) := by
      simpa only [mul_zero] using tendsto_one_div_atTop_nhds_zero_nat.const_mul (16 * Real.pi * (h : ℝ) / 15)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact (baileyCrandall_weyl_sum_diff_le h hN).trans_eq (by ring)
  constructor
  · intro horb h hh
    have hsub := (horb h hh).sub (hdiff h)
    simp only [sub_zero] at hsub
    refine hsub.congr fun N => ?_
    ring
  · intro hpi h hh
    have hadd := (hpi h hh).add (hdiff h)
    simp only [zero_add] at hadd
    refine hadd.congr fun N => ?_
    ring

theorem baileyCrandall_equidistributed_iff_borelNormal_16 :
    Real.IsEquidistributedModOne baileyCrandallOrbit ↔ IsBorelNormal 16 Real.pi :=
  baileyCrandall_equidistributed_iff_pow_pi.trans
    (isBorelNormal_iff_isEquidistributedModOne_pow (b := 16) (by norm_num) Real.pi).symm

theorem baileyCrandall_equidistributed_implies_borelNormal_16
    (h : Real.IsEquidistributedModOne baileyCrandallOrbit) :
    IsBorelNormal 16 Real.pi :=
  baileyCrandall_equidistributed_iff_borelNormal_16.mp h

theorem baileyCrandall_equidistributed_implies_borelNormal_2
    (h : Real.IsEquidistributedModOne baileyCrandallOrbit) :
    IsBorelNormal 2 Real.pi := by
  have h16 : IsBorelNormal (2 ^ 4) Real.pi := by
    simpa only [show (2 : ℕ) ^ 4 = 16 by norm_num] using
      baileyCrandall_equidistributed_implies_borelNormal_16 h
  exact isBorelNormal_of_pow (b := 2) (m := 4) (by norm_num) (by norm_num) h16

end PhysProof.NumberTheory.Pi
