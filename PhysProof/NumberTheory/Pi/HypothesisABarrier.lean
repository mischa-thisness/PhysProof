import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Real.Irrational
import PhysProof.ThirdParty.DeepMind.PaperLib.NumberTheory.Equidistribution.Basic
import PhysProof.ThirdParty.DeepMind.PaperLib.NumberTheory.Equidistribution.WeylCriterion

/-! Bailey-Crandall Hypothesis A Barrier — BBP tail, Weyl transfer, and obstructions. -/

namespace PhysProof.NumberTheory.Pi.HypothesisABarrier

noncomputable def bbpTerm (k : ℕ) : ℝ :=
  4 / (8 * (k : ℝ) + 1) - 2 / (8 * (k : ℝ) + 4) -
    1 / (8 * (k : ℝ) + 5) - 1 / (8 * (k : ℝ) + 6)

noncomputable def baileyCrandallR (n : ℕ) : ℝ :=
  (120 * (n : ℝ) ^ 2 - 89 * (n : ℝ) + 16) /
    (512 * (n : ℝ) ^ 4 - 1024 * (n : ℝ) ^ 3 + 712 * (n : ℝ) ^ 2 - 206 * (n : ℝ) + 21)

noncomputable def baileyCrandallOrbit : ℕ → ℝ
  | 0 => 0
  | n + 1 => Int.fract (16 * baileyCrandallOrbit n + baileyCrandallR (n + 1))

noncomputable def bbpTail (n : ℕ) : ℝ :=
  ∑' j : ℕ, baileyCrandallR (n + j + 1) / (16 : ℝ) ^ (j + 1)

noncomputable def weylAvg (s : ℕ → ℝ) (h N : ℕ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h : ℝ) * s n)

def BaileyCrandallHypothesisA : Prop :=
  (∃ (F : Finset ℝ) (hF : F.Nonempty),
    Filter.Tendsto (fun n : ℕ ↦ F.inf' hF fun c ↦ Real.distInt (baileyCrandallOrbit n - c))
      Filter.atTop (nhds 0)) ∨
    Real.IsEquidistributedModOne baileyCrandallOrbit

noncomputable def baseDigit (b : ℕ) (α : ℝ) (n : ℕ) : ℕ :=
  ⌊(b : ℝ) * Int.fract ((b : ℝ) ^ n * α)⌋₊

def wordVal (b : ℕ) {k : ℕ} (w : Fin k → Fin b) : ℕ :=
  ∑ i : Fin k, (w i : ℕ) * b ^ (k - 1 - i.1)

def wordMatches (b : ℕ) (α : ℝ) {k : ℕ} (w : Fin k → Fin b) (n : ℕ) : Prop :=
  ∀ i : Fin k, baseDigit b α (n + i.1) = (w i : ℕ)

noncomputable def wordCount (b : ℕ) (α : ℝ) {k : ℕ} (w : Fin k → Fin b) (N : ℕ) : ℕ :=
  letI := Classical.decPred (wordMatches b α w)
  ((Finset.range N).filter fun n ↦ wordMatches b α w n).card

def IsBorelNormal (b : ℕ) (α : ℝ) : Prop :=
  2 ≤ b ∧ ∀ (k : ℕ), 1 ≤ k → ∀ w : Fin k → Fin b,
    Filter.Tendsto (fun N : ℕ ↦ (wordCount b α w N : ℝ) / (N : ℝ))
      Filter.atTop (nhds (((b : ℝ) ^ k)⁻¹))

noncomputable def barrierKick (n : ℕ) : ℝ :=
  if n = 0 then 0 else 1 / (16 : ℝ) ^ (n ^ 2 + 2)

noncomputable def barrierAlpha : ℝ :=
  ∑' k : ℕ, barrierKick (k + 1) / (16 : ℝ) ^ k

noncomputable def barrierOrbit : ℕ → ℝ
  | 0 => 0
  | n + 1 => Int.fract (16 * barrierOrbit n + barrierKick (n + 1))

noncomputable def barrierTail (n : ℕ) : ℝ :=
  ∑' j : ℕ, barrierKick (n + j + 1) / (16 : ℝ) ^ (j + 1)

theorem baileyCrandallR_den_factor (k : ℕ) :
    512 * ((k + 1 : ℕ) : ℝ) ^ 4 - 1024 * ((k + 1 : ℕ) : ℝ) ^ 3 +
        712 * ((k + 1 : ℕ) : ℝ) ^ 2 - 206 * ((k + 1 : ℕ) : ℝ) + 21 =
      (8 * (k : ℝ) + 1) * (2 * (k : ℝ) + 1) * (8 * (k : ℝ) + 5) * (4 * (k : ℝ) + 3) := by
  push_cast
  ring

private lemma baileyCrandallR_den_pos (k : ℕ) :
    0 < 512 * ((k + 1 : ℕ) : ℝ) ^ 4 - 1024 * ((k + 1 : ℕ) : ℝ) ^ 3 +
      712 * ((k + 1 : ℕ) : ℝ) ^ 2 - 206 * ((k + 1 : ℕ) : ℝ) + 21 := by
  rw [baileyCrandallR_den_factor]
  positivity

theorem baileyCrandallR_eq_bbpTerm (k : ℕ) :
    baileyCrandallR (k + 1) = bbpTerm k := by
  unfold baileyCrandallR bbpTerm
  rw [baileyCrandallR_den_factor]
  have h1 : (8 * (k : ℝ) + 1) ≠ 0 := by positivity
  have h2 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  have h3 : (4 * (k : ℝ) + 3) ≠ 0 := by positivity
  have h4 : (8 * (k : ℝ) + 4) ≠ 0 := by positivity
  have h5 : (8 * (k : ℝ) + 5) ≠ 0 := by positivity
  have h6 : (8 * (k : ℝ) + 6) ≠ 0 := by positivity
  push_cast
  field_simp [h1, h2, h3, h4, h5, h6]
  ring

theorem baileyCrandallR_den_odd {n : ℕ} (hn : 1 ≤ n) :
    ∃ q : ℚ, Odd q.den ∧ baileyCrandallR n = (q : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let a : ℤ := 120 * ((k + 1 : ℕ) : ℤ) ^ 2 - 89 * ((k + 1 : ℕ) : ℤ) + 16
  let d : ℕ := (8 * k + 1) * (2 * k + 1) * (8 * k + 5) * (4 * k + 3)
  have hd_odd : Odd d := by
    have h1 : Odd (8 * k + 1) := ⟨4 * k, by omega⟩
    have h2 : Odd (2 * k + 1) := ⟨k, by omega⟩
    have h3 : Odd (8 * k + 5) := ⟨4 * k + 2, by omega⟩
    have h4 : Odd (4 * k + 3) := ⟨2 * k + 1, by omega⟩
    exact ((h1.mul h2).mul h3).mul h4
  have hd_pos : 0 < d := by
    dsimp only [d]
    positivity
  let q : ℚ := (a : ℚ) / (d : ℚ)
  have hq_den_dvd : q.den ∣ d := by
    have hmul : q * (d : ℚ) = (a : ℚ) := div_mul_cancel₀ (a : ℚ) (Nat.cast_ne_zero.mpr hd_pos.ne')
    have hq_eq : (q.num : ℚ) / (q.den : ℚ) * (d : ℚ) = (a : ℚ) := by
      rwa [Rat.num_div_den]
    have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    have hZ : (q.num : ℤ) * (d : ℤ) = (a : ℤ) * (q.den : ℤ) := by
      have hQ : (q.num : ℚ) * (d : ℚ) = (a : ℚ) * (q.den : ℚ) := by
        field_simp [hden0] at hq_eq
        linarith
      exact_mod_cast hQ
    have hnat : q.den ∣ q.num.natAbs * d := by
      refine ⟨a.natAbs, ?_⟩
      have h1 := congrArg Int.natAbs hZ
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1
      linarith
    exact (q.reduced.symm.dvd_of_dvd_mul_left hnat)
  refine ⟨q, hd_odd.of_dvd_nat hq_den_dvd, ?_⟩
  unfold baileyCrandallR
  rw [baileyCrandallR_den_factor]
  dsimp only [q, a, d]
  push_cast
  rfl

private lemma baileyCrandallR_gt_lower {n : ℕ} (hn : 1 ≤ n) :
    15 / (64 * (n : ℝ) ^ 2) < baileyCrandallR n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  unfold baileyCrandallR
  have hD : 0 < 512 * ((k + 1 : ℕ) : ℝ) ^ 4 - 1024 * ((k + 1 : ℕ) : ℝ) ^ 3 +
      712 * ((k + 1 : ℕ) : ℝ) ^ 2 - 206 * ((k + 1 : ℕ) : ℝ) + 21 := baileyCrandallR_den_pos k
  rw [div_lt_div_iff₀ (by positivity) hD]
  have hdiff : (120 * ((k + 1 : ℕ) : ℝ) ^ 2 - 89 * ((k + 1 : ℕ) : ℝ) + 16) *
        (64 * ((k + 1 : ℕ) : ℝ) ^ 2) -
      15 * (512 * ((k + 1 : ℕ) : ℝ) ^ 4 - 1024 * ((k + 1 : ℕ) : ℝ) ^ 3 +
        712 * ((k + 1 : ℕ) : ℝ) ^ 2 - 206 * ((k + 1 : ℕ) : ℝ) + 21) =
      9664 * (k : ℝ) ^ 3 + 19336 * (k : ℝ) ^ 2 + 12770 * (k : ℝ) + 2783 := by
    push_cast
    ring
  have hpos : 0 < 9664 * (k : ℝ) ^ 3 + 19336 * (k : ℝ) ^ 2 + 12770 * (k : ℝ) + 2783 := by
    positivity
  linarith

private lemma baileyCrandallR_pos {n : ℕ} (hn : 1 ≤ n) : 0 < baileyCrandallR n :=
  lt_trans (by positivity) (baileyCrandallR_gt_lower hn)

private lemma baileyCrandallR_lt_upper {n : ℕ} (hn : 2 ≤ n) :
    baileyCrandallR n < 15 / (64 * ((n : ℝ) - 1) ^ 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  unfold baileyCrandallR
  have hD : 0 < 512 * ((k + 2 : ℕ) : ℝ) ^ 4 - 1024 * ((k + 2 : ℕ) : ℝ) ^ 3 +
      712 * ((k + 2 : ℕ) : ℝ) ^ 2 - 206 * ((k + 2 : ℕ) : ℝ) + 21 := by
    simpa [Nat.add_assoc] using baileyCrandallR_den_pos (k + 1)
  have hm1 : ((k + 2 : ℕ) : ℝ) - 1 = (k : ℝ) + 1 := by push_cast; ring
  have hden2 : 0 < 64 * (((k + 2 : ℕ) : ℝ) - 1) ^ 2 := by rw [hm1]; positivity
  rw [div_lt_div_iff₀ hD hden2]
  have hdiff : 15 * (512 * ((k + 2 : ℕ) : ℝ) ^ 4 - 1024 * ((k + 2 : ℕ) : ℝ) ^ 3 +
        712 * ((k + 2 : ℕ) : ℝ) ^ 2 - 206 * ((k + 2 : ℕ) : ℝ) + 21) -
      (120 * ((k + 2 : ℕ) : ℝ) ^ 2 - 89 * ((k + 2 : ℕ) : ℝ) + 16) *
        (64 * (((k + 2 : ℕ) : ℝ) - 1) ^ 2) =
      5696 * (k : ℝ) ^ 3 + 24760 * (k : ℝ) ^ 2 + 35342 * (k : ℝ) + 16503 := by
    push_cast
    ring
  have hpos : 0 < 5696 * (k : ℝ) ^ 3 + 24760 * (k : ℝ) ^ 2 + 35342 * (k : ℝ) + 16503 := by
    positivity
  linarith

private lemma baileyCrandallR_le_four {n : ℕ} (hn : 1 ≤ n) : baileyCrandallR n ≤ 4 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [baileyCrandallR_eq_bbpTerm, bbpTerm]
  have h1 : 4 / (8 * (k : ℝ) + 1) ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have h4 : 0 ≤ 2 / (8 * (k : ℝ) + 4) := by positivity
  have h5 : 0 ≤ 1 / (8 * (k : ℝ) + 5) := by positivity
  have h6 : 0 ≤ 1 / (8 * (k : ℝ) + 6) := by positivity
  linarith

private lemma integral_bbp_term (k : ℕ) :
    ∫ t in (0 : ℝ)..1, (t ^ 8 / 16) ^ k * (4 - 2 * t ^ 3 - t ^ 4 - t ^ 5) =
      bbpTerm k / (16 : ℝ) ^ k := by
  have heq : (fun t : ℝ ↦ (t ^ 8 / 16) ^ k * (4 - 2 * t ^ 3 - t ^ 4 - t ^ 5)) =
      fun t : ℝ ↦ ((16 : ℝ) ^ k)⁻¹ * (4 * t ^ (8 * k) - 2 * t ^ (8 * k + 3) -
        t ^ (8 * k + 4) - t ^ (8 * k + 5)) := by
    ext t
    rw [div_pow, div_eq_mul_inv, mul_comm ((t ^ 8) ^ k), mul_assoc, ← pow_mul]
    congr 1
    simp only [pow_add]
    ring
  rw [heq, intervalIntegral.integral_const_mul]
  have hi (m : ℕ) : IntervalIntegrable (fun t : ℝ ↦ t ^ m) MeasureTheory.volume 0 1 :=
    (continuous_pow m).intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub
        (((hi (8 * k)).const_mul 4).sub ((hi (8 * k + 3)).const_mul 2) |>.sub (hi (8 * k + 4)))
        (hi (8 * k + 5)),
      intervalIntegral.integral_sub
        (((hi (8 * k)).const_mul 4).sub ((hi (8 * k + 3)).const_mul 2)) (hi (8 * k + 4)),
      intervalIntegral.integral_sub ((hi (8 * k)).const_mul 4) ((hi (8 * k + 3)).const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp only [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
  unfold bbpTerm
  push_cast
  ring

private lemma bbp_integrand_eq (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (4 - 2 * t ^ 3 - t ^ 4 - t ^ 5) / (1 - t ^ 8 / 16) =
      16 * (1 - t) / ((2 - t ^ 2) * (t ^ 2 - 2 * t + 2)) := by
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have ht8 : t ^ 8 ≤ 1 := by
    have h4 : t ^ 4 ≤ 1 := by nlinarith [sq_nonneg t]
    nlinarith [sq_nonneg (t ^ 2)]
  have h1 : 1 - t ^ 8 / 16 ≠ 0 := by linarith
  have h2 : 2 - t ^ 2 ≠ 0 := by linarith
  have h3 : t ^ 2 - 2 * t + 2 ≠ 0 := by nlinarith [sq_nonneg (t - 1)]
  rw [div_eq_div_iff h1 (mul_ne_zero h2 h3)]
  ring

private lemma hasDerivAt_bbp_antideriv (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    HasDerivAt (fun x : ℝ ↦ 2 * Real.log (2 - x ^ 2) - 2 * Real.log ((x - 1) ^ 2 + 1) +
        4 * Real.arctan (x - 1))
      (16 * (1 - t) / ((2 - t ^ 2) * (t ^ 2 - 2 * t + 2))) t := by
  have h2t : 2 - t ^ 2 ≠ 0 := by nlinarith
  have hsq : (t - 1) ^ 2 + 1 ≠ 0 := by positivity
  have hd1 : HasDerivAt (fun x : ℝ ↦ 2 - x ^ 2) (-2 * t) t := by
    simpa [neg_mul] using (hasDerivAt_pow 2 t).const_sub (2 : ℝ)
  have hlog1 : HasDerivAt (fun x : ℝ ↦ 2 * Real.log (2 - x ^ 2))
      (2 * (-2 * t / (2 - t ^ 2))) t :=
    (hd1.log h2t).const_mul 2
  have hd2 : HasDerivAt (fun x : ℝ ↦ (x - 1) ^ 2 + 1) (2 * (t - 1)) t := by
    have hsub : HasDerivAt (fun x : ℝ ↦ x - 1) 1 t := (hasDerivAt_id t).sub_const 1
    simpa using ((hsub.pow 2).add_const (1 : ℝ))
  have hlog2 : HasDerivAt (fun x : ℝ ↦ 2 * Real.log ((x - 1) ^ 2 + 1))
      (2 * (2 * (t - 1) / ((t - 1) ^ 2 + 1))) t :=
    (hd2.log hsq).const_mul 2
  have harc : HasDerivAt (fun x : ℝ ↦ 4 * Real.arctan (x - 1))
      (4 * (1 + (t - 1) ^ 2)⁻¹) t := by
    have hsub : HasDerivAt (fun x : ℝ ↦ x - 1) 1 t := (hasDerivAt_id t).sub_const 1
    have hc := (Real.hasDerivAt_arctan (t - 1)).comp t hsub
    simpa using hc.const_mul 4
  have htot := (hlog1.sub hlog2).add harc
  convert htot using 1
  have h3 : t ^ 2 - 2 * t + 2 = (t - 1) ^ 2 + 1 := by ring
  have h4 : 1 + (t - 1) ^ 2 ≠ 0 := by positivity
  rw [h3]
  field_simp [h2t, hsq, h4]
  ring

private lemma continuousOn_bbp_main :
    ContinuousOn (fun t : ℝ ↦ 16 * (1 - t) / ((2 - t ^ 2) * (t ^ 2 - 2 * t + 2)))
      (Set.uIcc 0 1) := by
  rw [Set.uIcc_of_le zero_le_one]
  refine ContinuousOn.div
    ((by fun_prop : Continuous fun t : ℝ ↦ 16 * (1 - t)).continuousOn)
    ((by fun_prop : Continuous fun t : ℝ ↦ (2 - t ^ 2) * (t ^ 2 - 2 * t + 2)).continuousOn) ?_
  intro t ht
  have h2 : 2 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
  have h3 : t ^ 2 - 2 * t + 2 ≠ 0 := by nlinarith [sq_nonneg (t - 1)]
  exact mul_ne_zero h2 h3

private lemma integral_bbp_main :
    ∫ t in (0 : ℝ)..1, 16 * (1 - t) / ((2 - t ^ 2) * (t ^ 2 - 2 * t + 2)) = Real.pi := by
  let G : ℝ → ℝ := fun x ↦
    2 * Real.log (2 - x ^ 2) - 2 * Real.log ((x - 1) ^ 2 + 1) + 4 * Real.arctan (x - 1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := G) (f' := fun t : ℝ ↦ 16 * (1 - t) / ((2 - t ^ 2) * (t ^ 2 - 2 * t + 2)))
    (a := 0) (b := 1)
    (fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      exact hasDerivAt_bbp_antideriv t ht.1 ht.2)
    continuousOn_bbp_main.intervalIntegrable
  rw [hftc]
  dsimp only [G]
  norm_num [Real.arctan_neg, Real.arctan_one]
  ring

theorem bbp_pi_eq_tsum :
    Real.pi = ∑' k : ℕ, bbpTerm k / (16 : ℝ) ^ k := by
  have hnonneg : ∀ k : ℕ, 0 ≤ bbpTerm k / (16 : ℝ) ^ k := fun k ↦ by
    rw [← baileyCrandallR_eq_bbpTerm]
    exact div_nonneg (baileyCrandallR_pos (Nat.succ_le_succ (Nat.zero_le k))).le (by positivity)
  suffices htend : Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, bbpTerm k / (16 : ℝ) ^ k)
      Filter.atTop (nhds Real.pi) by
    exact ((hasSum_iff_tendsto_nat_of_nonneg hnonneg Real.pi).mpr htend).tsum_eq.symm
  let g : ℝ → ℝ := fun t ↦ 16 * (1 - t) / ((2 - t ^ 2) * (t ^ 2 - 2 * t + 2))
  have hg_cont : ContinuousOn g (Set.uIcc 0 1) := continuousOn_bbp_main
  have hpart (N : ℕ) :
      (∑ k ∈ Finset.range N, bbpTerm k / (16 : ℝ) ^ k) =
        Real.pi - ∫ t in (0 : ℝ)..1, (t ^ 8 / 16) ^ N * g t := by
    have hsum_int :
        (∑ k ∈ Finset.range N, bbpTerm k / (16 : ℝ) ^ k) =
          ∫ t in (0 : ℝ)..1, ∑ k ∈ Finset.range N,
            (t ^ 8 / 16) ^ k * (4 - 2 * t ^ 3 - t ^ 4 - t ^ 5) := by
      induction N with
      | zero => simp
      | succ M ih =>
        have hcM : Continuous fun t : ℝ ↦
            ∑ k ∈ Finset.range M, (t ^ 8 / 16) ^ k * (4 - 2 * t ^ 3 - t ^ 4 - t ^ 5) := by
          fun_prop
        have hc1 : Continuous fun t : ℝ ↦
            (t ^ 8 / 16) ^ M * (4 - 2 * t ^ 3 - t ^ 4 - t ^ 5) := by
          fun_prop
        rw [Finset.sum_range_succ, ih, ← integral_bbp_term M,
          ← intervalIntegral.integral_add (hcM.intervalIntegrable 0 1) (hc1.intervalIntegrable 0 1)]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [Finset.sum_range_succ]
    rw [hsum_int, ← integral_bbp_main]
    have hpow_cont (M : ℕ) : ContinuousOn (fun t : ℝ ↦ (t ^ 8 / 16) ^ M) (Set.uIcc 0 1) :=
      (by fun_prop : Continuous fun t : ℝ ↦ (t ^ 8 / 16) ^ M).continuousOn
    have hsub : ∫ t in (0 : ℝ)..1, (g t - (t ^ 8 / 16) ^ N * g t) =
        (∫ t in (0 : ℝ)..1, g t) - ∫ t in (0 : ℝ)..1, (t ^ 8 / 16) ^ N * g t :=
      intervalIntegral.integral_sub hg_cont.intervalIntegrable
        ((hpow_cont N).mul hg_cont).intervalIntegrable
    rw [← hsub]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    have ht8 : t ^ 8 ≤ 1 := by
      have h2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      have h4 : t ^ 4 ≤ 1 := by nlinarith [sq_nonneg t]
      nlinarith [sq_nonneg (t ^ 2)]
    have hne : t ^ 8 / 16 ≠ 1 := by linarith
    rw [← Finset.sum_mul, geom_sum_eq hne]
    have hmain := bbp_integrand_eq t ht.1 ht.2
    dsimp only [g]
    rw [← hmain]
    set r : ℝ := t ^ 8 / 16
    set p : ℝ := 4 - 2 * t ^ 3 - t ^ 4 - t ^ 5
    have hr1 : 1 - r ≠ 0 := by dsimp only [r]; linarith
    have hr2 : r - 1 ≠ 0 := by dsimp only [r]; linarith
    field_simp [hr1, hr2]
    ring
  have hrem : Filter.Tendsto (fun N : ℕ ↦ ∫ t in (0 : ℝ)..1, (t ^ 8 / 16) ^ N * g t)
      Filter.atTop (nhds 0) := by
    have hpow_lim : Filter.Tendsto (fun N : ℕ ↦ (1 / 16 : ℝ) ^ N) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 16 : ℝ) < 1)
    have hbd : Filter.Tendsto (fun N : ℕ ↦ (16 : ℝ) * ((1 / 16 : ℝ) ^ N))
        Filter.atTop (nhds 0) := by
      simpa using hpow_lim.const_mul (16 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbd
      (fun N ↦ ?_) (fun N ↦ ?_)
    · refine intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ ?_
      have hgn : 0 ≤ g t := div_nonneg (by linarith [ht.2])
        (mul_nonneg (by nlinarith [ht.1, ht.2]) (by nlinarith [sq_nonneg (t - 1)]))
      exact mul_nonneg (pow_nonneg (div_nonneg (pow_nonneg ht.1 8) (by norm_num)) N) hgn
    · have hpow_c : ContinuousOn (fun t : ℝ ↦ (t ^ 8 / 16) ^ N) (Set.uIcc 0 1) :=
        (by fun_prop : Continuous fun t : ℝ ↦ (t ^ 8 / 16) ^ N).continuousOn
      calc ∫ t in (0 : ℝ)..1, (t ^ 8 / 16) ^ N * g t
        _ ≤ ∫ _ in (0 : ℝ)..1, (16 : ℝ) * (1 / 16 : ℝ) ^ N := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (hpow_c.mul hg_cont).intervalIntegrable intervalIntegrable_const fun t ht ↦ ?_
          have ht8 : t ^ 8 ≤ 1 := by
            have h2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
            have h4 : t ^ 4 ≤ 1 := by nlinarith [sq_nonneg t]
            nlinarith [sq_nonneg (t ^ 2)]
          have hpow : (t ^ 8 / 16) ^ N ≤ (1 / 16 : ℝ) ^ N :=
            pow_le_pow_left₀ (div_nonneg (pow_nonneg ht.1 8) (by norm_num)) (by linarith) N
          have hgle : g t ≤ 16 := by
            dsimp only [g]
            have hden : 1 ≤ (2 - t ^ 2) * (t ^ 2 - 2 * t + 2) := by
              have h2 : 1 ≤ 2 - t ^ 2 := by nlinarith [ht.1, ht.2]
              have h3 : 1 ≤ t ^ 2 - 2 * t + 2 := by nlinarith [sq_nonneg (t - 1)]
              nlinarith
            rw [div_le_iff₀ (by linarith)]
            nlinarith [ht.1, ht.2]
          have hgn : 0 ≤ g t := div_nonneg (by linarith [ht.2])
            (mul_nonneg (by nlinarith [ht.1, ht.2]) (by nlinarith [sq_nonneg (t - 1)]))
          calc (t ^ 8 / 16) ^ N * g t
            _ ≤ (1 / 16 : ℝ) ^ N * 16 := mul_le_mul hpow hgle hgn (by positivity)
            _ = 16 * (1 / 16 : ℝ) ^ N := mul_comm _ _
        _ = 16 * (1 / 16 : ℝ) ^ N := by simp
  simpa only [hpart, sub_zero] using tendsto_const_nhds.sub hrem

private lemma summable_inv_sixteen_succ :
    Summable (fun j : ℕ ↦ (1 / 16 : ℝ) ^ (j + 1)) :=
  (summable_geometric_of_lt_one (by norm_num)
    (by norm_num : (1 / 16 : ℝ) < 1)).comp_injective Nat.succ_injective

private lemma summable_bbpTail (n : ℕ) :
    Summable (fun j : ℕ ↦ baileyCrandallR (n + j + 1) / (16 : ℝ) ^ (j + 1)) := by
  refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_) (summable_inv_sixteen_succ.mul_left 4)
  · exact div_nonneg (baileyCrandallR_pos (by omega)).le (by positivity)
  · rw [one_div_pow, mul_one_div]
    exact div_le_div_of_nonneg_right (baileyCrandallR_le_four (by omega)) (by positivity)

private lemma tsum_inv_sixteen_succ :
    (∑' j : ℕ, (1 / 16 : ℝ) ^ (j + 1)) = 1 / 15 := by
  have h : (∑' j : ℕ, (1 / 16 : ℝ) ^ (j + 1)) = (1 / 16 : ℝ) * ∑' j : ℕ, (1 / 16 : ℝ) ^ j := by
    simp_rw [pow_succ']
    exact tsum_mul_left
  rw [h, tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 16 : ℝ) < 1)]
  norm_num

theorem bbpTail_pos (n : ℕ) : 0 < bbpTail n := by
  unfold bbpTail
  have h0 : 0 < baileyCrandallR (n + 0 + 1) / (16 : ℝ) ^ (0 + 1) :=
    div_pos (baileyCrandallR_pos (by omega)) (by norm_num)
  exact lt_of_lt_of_le h0 ((summable_bbpTail n).le_tsum 0 fun j _ ↦
    div_nonneg (baileyCrandallR_pos (by omega)).le (by positivity))

theorem bbpTail_lt_sharp {n : ℕ} (hn : 1 ≤ n) :
    bbpTail n < 1 / (64 * (n : ℝ) ^ 2) := by
  unfold bbpTail
  have hdom : Summable (fun j : ℕ ↦ (15 / (64 * (n : ℝ) ^ 2)) * (1 / 16 : ℝ) ^ (j + 1)) :=
    summable_inv_sixteen_succ.mul_left _
  have hlt : ∀ j : ℕ, baileyCrandallR (n + j + 1) / (16 : ℝ) ^ (j + 1) <
      (15 / (64 * (n : ℝ) ^ 2)) * (1 / 16 : ℝ) ^ (j + 1) := by
    intro j
    rw [one_div_pow, mul_one_div]
    refine div_lt_div_of_pos_right ?_ (by positivity)
    have h1 := baileyCrandallR_lt_upper (n := n + j + 1) (by omega)
    have hsub : ((n + j + 1 : ℕ) : ℝ) - 1 = (n : ℝ) + (j : ℝ) := by push_cast; ring
    rw [hsub] at h1
    refine h1.trans_le (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_)
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hjR : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith
  have htsum := (summable_bbpTail n).tsum_lt_tsum (i := 0) (fun j ↦ (hlt j).le) (hlt 0) hdom
  rw [tsum_mul_left, tsum_inv_sixteen_succ] at htsum
  convert htsum using 1
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]

private lemma inv_one_add_sq_ge (x : ℝ) (hx : 0 ≤ x) : 1 - 2 * x ≤ 1 / (1 + x) ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg x]

private lemma nat_succ_le_two_pow (j : ℕ) : (j + 1 : ℝ) ≤ (2 : ℝ) ^ j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    push_cast
    rw [pow_succ']
    linarith

private lemma summable_succ_div_sixteen_pow :
    Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) / (16 : ℝ) ^ (j + 1)) := by
  have hgeom : Summable (fun j : ℕ ↦ (1 / 16 : ℝ) * (1 / 8 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 8 : ℝ) < 1)).mul_left _
  refine Summable.of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_) hgeom
  have h2 := nat_succ_le_two_pow j
  rw [pow_succ', div_eq_mul_inv, mul_inv, show ((16 : ℝ) ^ j)⁻¹ = (1 / 16 : ℝ) ^ j by
    rw [one_div, inv_pow]]
  have h18 : (2 : ℝ) ^ j * (1 / 16 : ℝ) ^ j = (1 / 8 : ℝ) ^ j := by
    rw [← mul_pow]; norm_num
  calc ((j + 1 : ℕ) : ℝ) * ((16 : ℝ)⁻¹ * (1 / 16 : ℝ) ^ j)
    _ = (1 / 16 : ℝ) * (((j + 1 : ℕ) : ℝ) * (1 / 16 : ℝ) ^ j) := by ring
    _ ≤ (1 / 16 : ℝ) * ((2 : ℝ) ^ j * (1 / 16 : ℝ) ^ j) := by
      gcongr; exact_mod_cast h2
    _ = (1 / 16 : ℝ) * (1 / 8 : ℝ) ^ j := by rw [h18]

theorem bbpTail_asymptotic_exact :
    Filter.Tendsto (fun n : ℕ ↦ 64 * (n : ℝ) ^ 2 * bbpTail n) Filter.atTop (nhds 1) := by
  set C : ℝ := 30 * ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) / (16 : ℝ) ^ (j + 1)
  have hlo : Filter.Tendsto (fun n : ℕ ↦ 1 - C / (n : ℝ)) Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ C * (1 / (n : ℝ))) Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using tendsto_one_div_atTop_nhds_zero_nat.const_mul C
    simpa only [sub_zero, mul_one_div] using tendsto_const_nhds.sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hgeom15 : Summable (fun j : ℕ ↦ 15 * (1 / 16 : ℝ) ^ (j + 1)) :=
      summable_inv_sixteen_succ.mul_left 15
    have hsum_lhs : Summable (fun j : ℕ ↦
        15 * (1 / 16 : ℝ) ^ (j + 1) -
          (30 / (n : ℝ)) * (((j + 1 : ℕ) : ℝ) / (16 : ℝ) ^ (j + 1))) :=
      hgeom15.sub (summable_succ_div_sixteen_pow.mul_left _)
    have hsum_rhs : Summable (fun j : ℕ ↦
        64 * (n : ℝ) ^ 2 * (baileyCrandallR (n + j + 1) / (16 : ℝ) ^ (j + 1))) :=
      (summable_bbpTail n).mul_left _
    have hpt : ∀ j : ℕ,
        15 * (1 / 16 : ℝ) ^ (j + 1) -
            (30 / (n : ℝ)) * (((j + 1 : ℕ) : ℝ) / (16 : ℝ) ^ (j + 1)) ≤
          64 * (n : ℝ) ^ 2 * (baileyCrandallR (n + j + 1) / (16 : ℝ) ^ (j + 1)) := by
      intro j
      have hR := (baileyCrandallR_gt_lower (n := n + j + 1) (by omega)).le
      have hinv := inv_one_add_sq_ge (((j + 1 : ℕ) : ℝ) / (n : ℝ)) (by positivity)
      have hfrac : (n : ℝ) ^ 2 / ((n + j + 1 : ℕ) : ℝ) ^ 2 =
          1 / (1 + ((j + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2 := by
        have hsum_n : ((n + j + 1 : ℕ) : ℝ) = (n : ℝ) * (1 + ((j + 1 : ℕ) : ℝ) / (n : ℝ)) := by
          push_cast; field_simp [hn_pos.ne']; ring
        rw [hsum_n, mul_pow]
        field_simp [hn_pos.ne']
      have hmain : 15 * (1 - 2 * (((j + 1 : ℕ) : ℝ) / (n : ℝ))) ≤
          64 * (n : ℝ) ^ 2 * baileyCrandallR (n + j + 1) := by
        calc 15 * (1 - 2 * (((j + 1 : ℕ) : ℝ) / (n : ℝ)))
          _ ≤ 15 * (1 / (1 + ((j + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2) := by gcongr
          _ = 64 * (n : ℝ) ^ 2 * (15 / (64 * ((n + j + 1 : ℕ) : ℝ) ^ 2)) := by
            rw [← hfrac]; ring
          _ ≤ 64 * (n : ℝ) ^ 2 * baileyCrandallR (n + j + 1) := by gcongr
      have h16 : (0 : ℝ) < (16 : ℝ) ^ (j + 1) := by positivity
      calc 15 * (1 / 16 : ℝ) ^ (j + 1) -
            (30 / (n : ℝ)) * (((j + 1 : ℕ) : ℝ) / (16 : ℝ) ^ (j + 1))
        _ = (15 * (1 - 2 * (((j + 1 : ℕ) : ℝ) / (n : ℝ)))) / (16 : ℝ) ^ (j + 1) := by
          rw [one_div_pow]; ring
        _ ≤ (64 * (n : ℝ) ^ 2 * baileyCrandallR (n + j + 1)) / (16 : ℝ) ^ (j + 1) :=
          div_le_div_of_nonneg_right hmain h16.le
        _ = 64 * (n : ℝ) ^ 2 * (baileyCrandallR (n + j + 1) / (16 : ℝ) ^ (j + 1)) := by ring
    have hle := hsum_lhs.tsum_le_tsum hpt hsum_rhs
    rw [hgeom15.tsum_sub (summable_succ_div_sixteen_pow.mul_left _),
        tsum_mul_left, tsum_inv_sixteen_succ, tsum_mul_left, tsum_mul_left] at hle
    have h15 : (15 : ℝ) * (1 / 15 : ℝ) = 1 := by norm_num
    rw [h15] at hle
    have hCeq : 30 / (n : ℝ) * ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) / (16 : ℝ) ^ (j + 1) = C / (n : ℝ) := by
      dsimp only [C]; ring
    rw [hCeq] at hle
    simpa only [bbpTail] using hle
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hlt := bbpTail_lt_sharp hn
    have hpos : (0 : ℝ) < 64 * (n : ℝ) ^ 2 := by positivity
    have hmul := mul_lt_mul_of_pos_left hlt hpos
    rw [mul_one_div_cancel hpos.ne'] at hmul
    exact hmul.le

private noncomputable def bcRaw : ℕ → ℝ
  | 0 => 0
  | n + 1 => 16 * bcRaw n + baileyCrandallR (n + 1)

private lemma baileyCrandallOrbit_eq_bcRaw_add_int (n : ℕ) :
    ∃ z : ℤ, baileyCrandallOrbit n = bcRaw n + z := by
  induction n with
  | zero => exact ⟨0, by simp [baileyCrandallOrbit, bcRaw]⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨16 * z - ⌊16 * baileyCrandallOrbit n + baileyCrandallR (n + 1)⌋, ?_⟩
    simp only [baileyCrandallOrbit, bcRaw, Int.fract, hz]
    push_cast
    ring

private lemma bbpTail_succ_eq (n : ℕ) :
    16 * bbpTail n = baileyCrandallR (n + 1) + bbpTail (n + 1) := by
  unfold bbpTail
  rw [(summable_bbpTail n).tsum_eq_zero_add, mul_add, ← tsum_mul_left]
  have h0 : 16 * (baileyCrandallR (n + 0 + 1) / (16 : ℝ) ^ (0 + 1)) = baileyCrandallR (n + 1) := by
    simp only [Nat.add_zero]; ring
  rw [h0]
  congr 1
  refine tsum_congr fun j ↦ ?_
  rw [show n + (j + 1) + 1 = n + 1 + j + 1 by omega, pow_succ' (16 : ℝ) (j + 1)]
  field_simp

private lemma bcRaw_add_bbpTail_eq_pow_pi (n : ℕ) :
    bcRaw (n + 1) + bbpTail (n + 1) = (16 : ℝ) ^ n * Real.pi := by
  induction n with
  | zero =>
    simp only [bcRaw, mul_zero, zero_add, pow_zero, one_mul, bbp_pi_eq_tsum]
    have hsum : Summable (fun k : ℕ ↦ bbpTerm k / (16 : ℝ) ^ k) := by
      have h : Summable (fun k : ℕ ↦ baileyCrandallR (k + 1) / (16 : ℝ) ^ k) := by
        have h16 := (summable_bbpTail 0).mul_left 16
        refine h16.congr fun k ↦ ?_
        simp only [Nat.zero_add, pow_succ']
        field_simp
      exact h.congr fun k ↦ by rw [baileyCrandallR_eq_bbpTerm]
    rw [hsum.tsum_eq_zero_add, pow_zero, div_one, ← baileyCrandallR_eq_bbpTerm 0]
    congr 1
    unfold bbpTail
    refine tsum_congr fun j ↦ ?_
    rw [show 1 + j + 1 = j + 1 + 1 by omega, baileyCrandallR_eq_bbpTerm (j + 1)]
  | succ n ih =>
    have hstep := bbpTail_succ_eq (n + 1)
    calc bcRaw (n + 2) + bbpTail (n + 2)
      _ = 16 * bcRaw (n + 1) + (baileyCrandallR (n + 2) + bbpTail (n + 2)) := by
        simp only [bcRaw]; ring
      _ = 16 * (bcRaw (n + 1) + bbpTail (n + 1)) := by rw [← hstep]; ring
      _ = 16 * ((16 : ℝ) ^ n * Real.pi) := by rw [ih]
      _ = (16 : ℝ) ^ (n + 1) * Real.pi := by rw [pow_succ']; ring

theorem baileyCrandallOrbit_add_bbpTail_sub_pow_pi_int (n : ℕ) :
    ∃ m : ℤ, baileyCrandallOrbit (n + 1) + bbpTail (n + 1) = (16 : ℝ) ^ n * Real.pi + m := by
  obtain ⟨z, hz⟩ := baileyCrandallOrbit_eq_bcRaw_add_int (n + 1)
  refine ⟨z, ?_⟩
  linarith [bcRaw_add_bbpTail_eq_pow_pi n]

private lemma distInt_eq_self_of_nonneg_of_le_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.distInt x = x := by
  refine le_antisymm ((Real.distInt_le_abs x).trans_eq (abs_of_nonneg hx0)) ?_
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq x
  rw [hm]
  rcases lt_trichotomy m 0 with hlt | rfl | hgt
  · have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
    rw [abs_of_nonneg (by linarith)]; linarith
  · simp [abs_of_nonneg hx0]
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    rw [abs_of_nonpos (by linarith)]; linarith

theorem distInt_baileyCrandallOrbit_sub_pow_pi_eq (n : ℕ) :
    Real.distInt (baileyCrandallOrbit (n + 1) - (16 : ℝ) ^ n * Real.pi) = bbpTail (n + 1) := by
  obtain ⟨m, hm⟩ := baileyCrandallOrbit_add_bbpTail_sub_pow_pi_int n
  have hsub : baileyCrandallOrbit (n + 1) - (16 : ℝ) ^ n * Real.pi = -bbpTail (n + 1) + m := by
    linarith
  rw [hsub, Real.distInt_add_intCast, Real.distInt_neg]
  have hpos := bbpTail_pos (n + 1)
  have hlt := bbpTail_lt_sharp (n := n + 1) (Nat.succ_le_succ (Nat.zero_le n))
  have hhalf : bbpTail (n + 1) ≤ 1 / 2 := by
    have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      nlinarith
    have h64 : 1 / (64 * ((n + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / 64 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    linarith
  exact distInt_eq_self_of_nonneg_of_le_half hpos.le hhalf

theorem distInt_baileyCrandallOrbit_sub_pow_pi_lt (n : ℕ) :
    Real.distInt (baileyCrandallOrbit (n + 1) - (16 : ℝ) ^ n * Real.pi) <
      1 / (64 * ((n + 1 : ℕ) : ℝ) ^ 2) := by
  rw [distInt_baileyCrandallOrbit_sub_pow_pi_eq]
  exact bbpTail_lt_sharp (Nat.succ_le_succ (Nat.zero_le n))

theorem abs_baileyCrandallOrbit_sub_fract_dichotomy (n : ℕ) :
    (bbpTail (n + 1) ≤ Int.fract ((16 : ℝ) ^ n * Real.pi) →
      |baileyCrandallOrbit (n + 1) - Int.fract ((16 : ℝ) ^ n * Real.pi)| = bbpTail (n + 1)) ∧
    (Int.fract ((16 : ℝ) ^ n * Real.pi) < bbpTail (n + 1) →
      |baileyCrandallOrbit (n + 1) - Int.fract ((16 : ℝ) ^ n * Real.pi)| =
        1 - bbpTail (n + 1)) := by
  obtain ⟨m, hm⟩ := baileyCrandallOrbit_add_bbpTail_sub_pow_pi_int n
  set u := Int.fract ((16 : ℝ) ^ n * Real.pi)
  set tl := bbpTail (n + 1)
  have hu0 : 0 ≤ u := Int.fract_nonneg _
  have hu1 : u < 1 := Int.fract_lt_one _
  have htl0 : 0 < tl := bbpTail_pos (n + 1)
  have htl1 : tl < 1 := by
    have hlt := bbpTail_lt_sharp (n := n + 1) (Nat.succ_le_succ (Nat.zero_le n))
    have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      nlinarith
    have h64 : 1 / (64 * ((n + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / 64 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    linarith
  have hx_eq : baileyCrandallOrbit (n + 1) = Int.fract (u - tl) := by
    have hx_fr : Int.fract (baileyCrandallOrbit (n + 1)) = baileyCrandallOrbit (n + 1) :=
      Int.fract_fract _
    rw [← hx_fr]
    have hrel : baileyCrandallOrbit (n + 1) =
        (u - tl) + ((⌊(16 : ℝ) ^ n * Real.pi⌋ + m : ℤ) : ℝ) := by
      dsimp only [u, tl, Int.fract]
      push_cast
      linarith
    rw [hrel, Int.fract_add_intCast]
  constructor
  · intro hle
    have hfr : Int.fract (u - tl) = u - tl := Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [hx_eq, hfr, show u - tl - u = -tl by ring, abs_neg, abs_of_pos htl0]
  · intro hlt
    have hfr : Int.fract (u - tl) = u - tl + 1 := by
      rw [← Int.fract_add_one (u - tl)]
      exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [hx_eq, hfr, show u - tl + 1 - u = 1 - tl by ring, abs_of_pos (by linarith)]

private lemma sum_inv_sq_Icc_le_two (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 2) ≤ 2 := by
  suffices h : ∀ k : ℕ, 1 ≤ k →
      (∑ n ∈ Finset.Icc 1 k, (1 : ℝ) / (n : ℝ) ^ 2) ≤ 2 - 1 / (k : ℝ) by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · norm_num
    · exact (h N hN).trans (by linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity])
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    have hstep : 1 / ((m + 2 : ℕ) : ℝ) ^ 2 ≤ 1 / ((m + 1 : ℕ) : ℝ) - 1 / ((m + 2 : ℕ) : ℝ) := by
      have hsub : 1 / ((m + 1 : ℕ) : ℝ) - 1 / ((m + 2 : ℕ) : ℝ) =
          1 / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) := by
        field_simp [hm1.ne', hm2.ne']
        push_cast
        ring
      rw [hsub]
      refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
      have hle : ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (m + 1)
      nlinarith
    linarith [ih (by omega)]

private lemma distInt_nat_mul_le (k : ℕ) (x : ℝ) :
    Real.distInt ((k : ℝ) * x) ≤ (k : ℝ) * Real.distInt x := by
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq x
  calc Real.distInt ((k : ℝ) * x)
    _ ≤ |(k : ℝ) * x - (((k : ℤ) * m : ℤ) : ℝ)| := Real.distInt_le_abs_sub_int _ _
    _ = |(k : ℝ) * (x - m)| := by push_cast; ring_nf
    _ = (k : ℝ) * |x - m| := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    _ = (k : ℝ) * Real.distInt x := by rw [hm]

private lemma distInt_eq_abs_sub_int_of_lt_half {y : ℝ} {k : ℤ} (h : |y - k| < 1 / 2) :
    Real.distInt y = |y - k| := by
  refine le_antisymm (Real.distInt_le_abs_sub_int y k) ?_
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq y
  rw [hm]
  rcases eq_or_ne m k with rfl | hne
  · exact le_rfl
  · have h1 : (1 : ℝ) ≤ |(k : ℝ) - (m : ℝ)| := by
      have : (1 : ℤ) ≤ |k - m| := Int.one_le_abs (sub_ne_zero.mpr hne.symm)
      exact_mod_cast this
    have htri : |(k : ℝ) - (m : ℝ)| ≤ |y - k| + |y - m| := by
      have := abs_sub_le (k : ℝ) y (m : ℝ)
      rwa [abs_sub_comm (k : ℝ) y] at this
    linarith

private lemma distInt_nat_mul_eq_of_lt_half {b : ℕ} {x : ℝ}
    (h : (b : ℝ) * Real.distInt x < 1 / 2) :
    Real.distInt ((b : ℝ) * x) = (b : ℝ) * Real.distInt x := by
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq x
  have heq : |(b : ℝ) * x - (((b : ℤ) * m : ℤ) : ℝ)| = (b : ℝ) * Real.distInt x := by
    calc |(b : ℝ) * x - (((b : ℤ) * m : ℤ) : ℝ)|
      _ = |(b : ℝ) * (x - m)| := by push_cast; ring_nf
      _ = |(b : ℝ)| * |x - m| := abs_mul _ _
      _ = (b : ℝ) * Real.distInt x := by rw [abs_of_nonneg (Nat.cast_nonneg b), hm]
  have hlt : |(b : ℝ) * x - (((b : ℤ) * m : ℤ) : ℝ)| < 1 / 2 := heq ▸ h
  rw [distInt_eq_abs_sub_int_of_lt_half hlt, heq]

theorem not_tendsto_finite_attractor_pow_mul_irrational {b : ℕ} (hb : 2 ≤ b) {α : ℝ}
    (hα : Irrational α) (F : Finset ℝ) (hF : F.Nonempty) :
    ¬ Filter.Tendsto (fun n : ℕ ↦ F.inf' hF fun c ↦ Real.distInt ((b : ℝ) ^ n * α - c))
        Filter.atTop (nhds 0) := by
  classical
  intro htend
  let u : ℕ → ℝ := fun n ↦ (b : ℝ) ^ n * α
  let isCluster : ℝ → Prop := fun c ↦ ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N, Real.distInt (u n - c) < ε
  let L : Finset ℝ := F.filter isCluster
  have hnotC : ∀ c ∈ F \ L, ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, δ ≤ Real.distInt (u n - c) := by
    intro c hc
    rw [Finset.mem_sdiff, Finset.mem_filter] at hc
    have hnc : ¬ isCluster c := fun h ↦ hc.2 ⟨hc.1, h⟩
    simp only [isCluster, not_forall, not_exists, not_and, not_lt] at hnc
    rcases hnc with ⟨δ, hδ, N, hN⟩
    exact ⟨δ, hδ, N, hN⟩
  have hL_nonempty : L.Nonempty := by
    by_contra hLe
    rw [Finset.not_nonempty_iff_eq_empty] at hLe
    have hall : ∀ c ∈ F, ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, δ ≤ Real.distInt (u n - c) := fun c hc ↦
      hnotC c (Finset.mem_sdiff.mpr ⟨hc, by simp [hLe]⟩)
    choose δf hδf Nf hNf using hall
    have hFatt : F.attach.Nonempty := ⟨⟨hF.choose, hF.choose_spec⟩, Finset.mem_attach _ _⟩
    let δ₀ : ℝ := F.attach.inf' hFatt fun c ↦ δf c.1 c.2
    have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff _).mpr fun c _ ↦ hδf c.1 c.2
    let N₀ : ℕ := F.attach.sup fun c ↦ Nf c.1 c.2
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp htend δ₀ hδ₀
    have hlt := hN₁ (max N₀ N₁) (le_max_right N₀ N₁)
    have hnn : 0 ≤ F.inf' hF fun c ↦ Real.distInt (u (max N₀ N₁) - c) :=
      Finset.le_inf' hF _ fun _ _ ↦ Real.distInt_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hlt
    have hge : δ₀ ≤ F.inf' hF fun c ↦ Real.distInt (u (max N₀ N₁) - c) := by
      refine Finset.le_inf' hF _ fun c hc ↦ ?_
      have h1 : δ₀ ≤ δf c hc := Finset.inf'_le (f := fun x : {x // x ∈ F} ↦ δf x.1 x.2)
        (Finset.mem_attach F ⟨c, hc⟩)
      have h2 : Nf c hc ≤ N₀ := Finset.le_sup (f := fun x : {x // x ∈ F} ↦ Nf x.1 x.2)
        (Finset.mem_attach F ⟨c, hc⟩)
      exact h1.trans (hNf c hc (max N₀ N₁) (h2.trans (le_max_left N₀ N₁)))
    linarith
  have htendL : Filter.Tendsto (fun n : ℕ ↦ L.inf' hL_nonempty fun c ↦ Real.distInt (u n - c))
      Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let D := F \ L
    by_cases hD : D.Nonempty
    · choose δf hδf Nf hNf using hnotC
      have hDatt : D.attach.Nonempty := ⟨⟨hD.choose, hD.choose_spec⟩, Finset.mem_attach _ _⟩
      let δ₁ : ℝ := D.attach.inf' hDatt fun c ↦ δf c.1 c.2
      have hδ₁ : 0 < δ₁ := (Finset.lt_inf'_iff _).mpr fun c _ ↦ hδf c.1 c.2
      let N₁ : ℕ := D.attach.sup fun c ↦ Nf c.1 c.2
      let η := min ε δ₁
      have hη : 0 < η := lt_min hε hδ₁
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp htend η hη
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      have hlt := hN₂ n ((le_max_right N₁ N₂).trans hn)
      have hnnF : 0 ≤ F.inf' hF fun c ↦ Real.distInt (u n - c) :=
        Finset.le_inf' hF _ fun _ _ ↦ Real.distInt_nonneg _
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnnF] at hlt
      obtain ⟨c, hcF, hceq⟩ := Finset.exists_mem_eq_inf' hF (fun c ↦ Real.distInt (u n - c))
      rw [hceq] at hlt
      have hcL : c ∈ L := by
        by_contra hcnotL
        have hcD : c ∈ D := Finset.mem_sdiff.mpr ⟨hcF, hcnotL⟩
        have h1 : δ₁ ≤ δf c hcD := Finset.inf'_le (f := fun x : {x // x ∈ D} ↦ δf x.1 x.2)
          (Finset.mem_attach D ⟨c, hcD⟩)
        have h2 : Nf c hcD ≤ N₁ := Finset.le_sup (f := fun x : {x // x ∈ D} ↦ Nf x.1 x.2)
          (Finset.mem_attach D ⟨c, hcD⟩)
        have h3 := hNf c hcD n ((h2.trans (le_max_left N₁ N₂)).trans hn)
        linarith [min_le_right ε δ₁]
      have hnnL : 0 ≤ L.inf' hL_nonempty fun c ↦ Real.distInt (u n - c) :=
        Finset.le_inf' hL_nonempty _ fun _ _ ↦ Real.distInt_nonneg _
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnnL]
      exact (Finset.inf'_le (fun c ↦ Real.distInt (u n - c)) hcL).trans_lt
        (hlt.trans_le (min_le_left ε δ₁))
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hD
      have hLF : L = F := Finset.Subset.antisymm (Finset.filter_subset _ _) hD
      simpa only [hLF] using Metric.tendsto_atTop.mp htend ε hε
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hL_inv : ∀ c ∈ L, ∃ c' ∈ L, Real.distInt ((b : ℝ) * c - c') = 0 := by
    intro c hcL
    have hc_cl : isCluster c := (Finset.mem_filter.mp hcL).2
    have hinf_zero : L.inf' hL_nonempty (fun c' ↦ Real.distInt ((b : ℝ) * c - c')) = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
        (Finset.le_inf' hL_nonempty _ fun _ _ ↦ Real.distInt_nonneg _)
      rw [zero_add]
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htendL (ε / 2) (half_pos hε)
      obtain ⟨n, hn, hnc⟩ := hc_cl (ε / (2 * (b : ℝ))) (by positivity) N₀
      have h1 := hN₀ (n + 1) (by omega)
      have hnnL : 0 ≤ L.inf' hL_nonempty fun c' ↦ Real.distInt (u (n + 1) - c') :=
        Finset.le_inf' hL_nonempty _ fun _ _ ↦ Real.distInt_nonneg _
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnnL] at h1
      obtain ⟨c', hc'L, hc'eq⟩ := Finset.exists_mem_eq_inf' hL_nonempty
        (fun c' ↦ Real.distInt (u (n + 1) - c'))
      rw [hc'eq] at h1
      have hstep : Real.distInt (u (n + 1) - (b : ℝ) * c) < ε / 2 := by
        have hu1 : u (n + 1) - (b : ℝ) * c = (b : ℝ) * (u n - c) := by
          dsimp only [u]; rw [pow_succ']; ring
        rw [hu1]
        calc Real.distInt ((b : ℝ) * (u n - c))
          _ ≤ (b : ℝ) * Real.distInt (u n - c) := distInt_nat_mul_le b _
          _ < (b : ℝ) * (ε / (2 * (b : ℝ))) := mul_lt_mul_of_pos_left hnc hb_pos
          _ = ε / 2 := by field_simp [hb_pos.ne']
      have htri : Real.distInt ((b : ℝ) * c - c') < ε := by
        have h := Real.distInt_sub_le ((b : ℝ) * c) (u (n + 1)) c'
        rw [Real.distInt_sub_comm ((b : ℝ) * c) (u (n + 1))] at h
        linarith
      exact (Finset.inf'_le (fun c' ↦ Real.distInt ((b : ℝ) * c - c')) hc'L).trans htri.le
    obtain ⟨c', hc'L, hc'eq⟩ := Finset.exists_mem_eq_inf' hL_nonempty
      (fun c' ↦ Real.distInt ((b : ℝ) * c - c'))
    exact ⟨c', hc'L, hc'eq.symm.trans hinf_zero⟩
  let pairs := (L ×ˢ L).filter fun p ↦ Real.distInt (p.1 - p.2) ≠ 0
  let δ : ℝ :=
    if hp : pairs.Nonempty then
      min (1 / 2) (pairs.inf' hp fun p ↦ Real.distInt (p.1 - p.2))
    else 1 / 2
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with hp
    · refine lt_min (by norm_num) ((Finset.lt_inf'_iff _).mpr fun p hp' ↦ ?_)
      exact lt_of_le_of_ne (Real.distInt_nonneg _) (Finset.mem_filter.mp hp').2.symm
    · norm_num
  have hδ_le_half : δ ≤ 1 / 2 := by
    dsimp only [δ]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
  have hδ_sep : ∀ c₁ ∈ L, ∀ c₂ ∈ L,
      Real.distInt (c₁ - c₂) < δ → Real.distInt (c₁ - c₂) = 0 := by
    intro c₁ hc₁ c₂ hc₂ hlt
    by_contra hne
    have hmem : (c₁, c₂) ∈ pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc₁, hc₂⟩, hne⟩
    have hp : pairs.Nonempty := ⟨(c₁, c₂), hmem⟩
    have hle : δ ≤ Real.distInt (c₁ - c₂) := by
      dsimp only [δ]
      simp only [hp, ↓reduceDIte]
      exact (min_le_right _ _).trans
        (Finset.inf'_le (fun p : ℝ × ℝ ↦ Real.distInt (p.1 - p.2)) hmem)
    linarith
  let ε : ℝ := δ / (4 * (b : ℝ))
  have hε_pos : 0 < ε := by positivity
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htendL ε hε_pos
  have hex : ∀ k : ℕ, ∃ c ∈ L, Real.distInt (u (N₀ + k) - c) < ε := by
    intro k
    have hk := hN₀ (N₀ + k) (Nat.le_add_right N₀ k)
    have hnnL : 0 ≤ L.inf' hL_nonempty fun c ↦ Real.distInt (u (N₀ + k) - c) :=
      Finset.le_inf' hL_nonempty _ fun _ _ ↦ Real.distInt_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnnL] at hk
    obtain ⟨c, hcL, hceq⟩ := Finset.exists_mem_eq_inf' hL_nonempty
      (fun c ↦ Real.distInt (u (N₀ + k) - c))
    exact ⟨c, hcL, hceq ▸ hk⟩
  choose seq hseq_mem hseq_lt using hex
  have hseq_inv : ∀ k : ℕ, Real.distInt ((b : ℝ) * seq k - seq (k + 1)) = 0 := by
    intro k
    obtain ⟨c', hc'L, hc'0⟩ := hL_inv (seq k) (hseq_mem k)
    have hclose : Real.distInt (c' - seq (k + 1)) < δ := by
      have h1 : Real.distInt (u (N₀ + (k + 1)) - (b : ℝ) * seq k) ≤ (b : ℝ) * ε := by
        have hu1 : u (N₀ + (k + 1)) - (b : ℝ) * seq k = (b : ℝ) * (u (N₀ + k) - seq k) := by
          dsimp only [u]; rw [← Nat.add_assoc, pow_succ']; ring
        rw [hu1]
        exact (distInt_nat_mul_le b _).trans
          (mul_le_mul_of_nonneg_left (hseq_lt k).le hb_pos.le)
      have h2 := Real.distInt_sub_le c' ((b : ℝ) * seq k) (seq (k + 1))
      rw [Real.distInt_sub_comm c' ((b : ℝ) * seq k), hc'0, zero_add] at h2
      have h3 := Real.distInt_sub_le ((b : ℝ) * seq k) (u (N₀ + (k + 1))) (seq (k + 1))
      rw [Real.distInt_sub_comm ((b : ℝ) * seq k) (u (N₀ + (k + 1)))] at h3
      have hbe : (b : ℝ) * ε = δ / 4 := by dsimp only [ε]; field_simp [hb_pos.ne']
      have he1 : ε ≤ δ / 4 := by
        dsimp only [ε]
        have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
        exact div_le_div_of_nonneg_left hδ_pos.le (by positivity) (by linarith)
      linarith [hseq_lt (k + 1)]
    have hc'eq := hδ_sep c' hc'L (seq (k + 1)) (hseq_mem (k + 1)) hclose
    have htri := Real.distInt_sub_le ((b : ℝ) * seq k) c' (seq (k + 1))
    rw [hc'0, hc'eq, add_zero] at htri
    exact le_antisymm htri (Real.distInt_nonneg _)
  have hexpand : ∀ k : ℕ,
      Real.distInt (u (N₀ + k) - seq k) = (b : ℝ) ^ k * Real.distInt (u N₀ - seq 0) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨m, hm⟩ := Real.distInt_eq_zero_iff.mp (hseq_inv k)
      have hrew : u (N₀ + (k + 1)) - seq (k + 1) =
          (b : ℝ) * (u (N₀ + k) - seq k) + (m : ℝ) := by
        dsimp only [u]; rw [← Nat.add_assoc, pow_succ']; linarith
      rw [hrew, Real.distInt_add_intCast]
      have hlt_half : (b : ℝ) * Real.distInt (u (N₀ + k) - seq k) < 1 / 2 := by
        have hbe : (b : ℝ) * ε = δ / 4 := by dsimp only [ε]; field_simp [hb_pos.ne']
        have := mul_lt_mul_of_pos_left (hseq_lt k) hb_pos
        linarith
      rw [distInt_nat_mul_eq_of_lt_half hlt_half, ih, pow_succ']
      ring
  have hzero0 : Real.distInt (u N₀ - seq 0) = 0 := by
    by_contra hne
    have hd_pos : 0 < Real.distInt (u N₀ - seq 0) :=
      lt_of_le_of_ne (Real.distInt_nonneg _) (Ne.symm hne)
    obtain ⟨k, hk⟩ := exists_nat_gt (ε / Real.distInt (u N₀ - seq 0))
    have hbk : (k : ℝ) ≤ (b : ℝ) ^ k := by
      have h2k : k ≤ 2 ^ k := Nat.le_of_lt (Nat.lt_two_pow_self)
      have h2b : 2 ^ k ≤ b ^ k := Nat.pow_le_pow_left hb k
      exact_mod_cast h2k.trans h2b
    have h1 : ε < (b : ℝ) ^ k * Real.distInt (u N₀ - seq 0) := by
      have := (div_lt_iff₀ hd_pos).mp hk
      nlinarith
    have h2 := hseq_lt k
    rw [hexpand k] at h2
    linarith
  have hzero : ∀ k : ℕ, Real.distInt (u (N₀ + k) - seq k) = 0 := fun k ↦ by
    rw [hexpand k, hzero0, mul_zero]
  let f : ℕ → L := fun k ↦ ⟨seq k, hseq_mem k⟩
  obtain ⟨i, j, hij, hfeq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hseq_eq : seq i = seq j := congrArg Subtype.val hfeq
  have hcontra : ∀ i j : ℕ, i < j → seq i = seq j → False := by
    intro i j hlt_ij hseq_eq
    have hdiff0 : Real.distInt (u (N₀ + j) - u (N₀ + i)) = 0 := by
      have htri := Real.distInt_sub_le (u (N₀ + j)) (seq j) (u (N₀ + i))
      rw [hzero j, zero_add, ← hseq_eq, Real.distInt_sub_comm (seq i) (u (N₀ + i)), hzero i] at htri
      exact le_antisymm htri (Real.distInt_nonneg _)
    obtain ⟨m, hm⟩ := Real.distInt_eq_zero_iff.mp hdiff0
    have hpow_lt : b ^ (N₀ + i) < b ^ (N₀ + j) := Nat.pow_lt_pow_right (by omega) (by omega)
    let q : ℕ := b ^ (N₀ + j) - b ^ (N₀ + i)
    have hq_pos : 0 < q := Nat.sub_pos_of_lt hpow_lt
    have hq_cast : (q : ℝ) = (b : ℝ) ^ (N₀ + j) - (b : ℝ) ^ (N₀ + i) := by
      dsimp only [q]
      rw [Nat.cast_sub hpow_lt.le]
      push_cast
      rfl
    have hα_eq : ((m : ℚ) / (q : ℚ) : ℝ) = α := by
      have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
      have hmul : (q : ℝ) * α = (m : ℝ) := by
        rw [hq_cast]; dsimp only [u] at hm; linarith
      push_cast
      rw [div_eq_iff hq0]
      linarith
    exact hα ⟨(m : ℚ) / (q : ℚ), by simpa using hα_eq⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hcontra i j hlt hseq_eq
  · exact hcontra j i hgt hseq_eq.symm

private lemma not_tendsto_finite_set_of_distInt_tendsto_zero {s t : ℕ → ℝ}
    (hclose : Filter.Tendsto (fun n : ℕ ↦ Real.distInt (s n - t n)) Filter.atTop (nhds 0))
    (F : Finset ℝ) (hF : F.Nonempty)
    (ht : ¬ Filter.Tendsto (fun n : ℕ ↦ F.inf' hF fun c ↦ Real.distInt (t n - c))
      Filter.atTop (nhds 0)) :
    ¬ Filter.Tendsto (fun n : ℕ ↦ F.inf' hF fun c ↦ Real.distInt (s n - c))
      Filter.atTop (nhds 0) := by
  intro hs
  apply ht
  have hsum : Filter.Tendsto (fun n : ℕ ↦
      Real.distInt (s n - t n) + F.inf' hF fun c ↦ Real.distInt (s n - c))
      Filter.atTop (nhds 0) := by
    simpa only [add_zero] using hclose.add hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ Finset.le_inf' hF _ fun _ _ ↦ Real.distInt_nonneg _) fun n ↦ ?_
  obtain ⟨c, hcF, hceq⟩ := Finset.exists_mem_eq_inf' hF (fun c ↦ Real.distInt (s n - c))
  rw [hceq]
  calc F.inf' hF (fun c ↦ Real.distInt (t n - c))
    _ ≤ Real.distInt (t n - c) := Finset.inf'_le (fun c ↦ Real.distInt (t n - c)) hcF
    _ ≤ Real.distInt (t n - s n) + Real.distInt (s n - c) := Real.distInt_sub_le (t n) (s n) c
    _ = Real.distInt (s n - t n) + Real.distInt (s n - c) := by rw [Real.distInt_sub_comm]

theorem baileyCrandallOrbit_not_tendsto_finite_set (F : Finset ℝ) (hF : F.Nonempty) :
    ¬ Filter.Tendsto (fun n : ℕ ↦ F.inf' hF fun c ↦ Real.distInt (baileyCrandallOrbit n - c))
        Filter.atTop (nhds 0) := by
  intro h
  have hshift : Filter.Tendsto
      (fun n : ℕ ↦ F.inf' hF fun c ↦ Real.distInt (baileyCrandallOrbit (n + 1) - c))
      Filter.atTop (nhds 0) :=
    h.comp (Filter.tendsto_add_atTop_nat 1)
  have hclose : Filter.Tendsto
      (fun n : ℕ ↦ Real.distInt (baileyCrandallOrbit (n + 1) - (16 : ℝ) ^ n * Real.pi))
      Filter.atTop (nhds 0) := by
    have hcomp : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)
    have hbd : Filter.Tendsto (fun n : ℕ ↦ (1 / 64 : ℝ) * (1 / ((n + 1 : ℕ) : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using hcomp.const_mul (1 / 64 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbd
      (fun _ ↦ Real.distInt_nonneg _) fun n ↦ ?_
    have hlt := (distInt_baileyCrandallOrbit_sub_pow_pi_lt n).le
    refine hlt.trans ?_
    have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have h2 : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    have h3 : 1 / (64 * ((n + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (64 * ((n + 1 : ℕ) : ℝ)) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    exact h3.trans_eq (by ring)
  exact not_tendsto_finite_set_of_distInt_tendsto_zero hclose F hF
    (not_tendsto_finite_attractor_pow_mul_irrational (by norm_num) irrational_pi F hF) hshift

theorem baileyCrandallOrbit_not_eventually_periodic {p : ℕ} (hp : 1 ≤ p) :
    ¬ ∀ᶠ n : ℕ in Filter.atTop, baileyCrandallOrbit (n + p) = baileyCrandallOrbit n := by
  classical
  intro hper
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hper
  have hmul : ∀ q r : ℕ, baileyCrandallOrbit (N₀ + r + p * q) = baileyCrandallOrbit (N₀ + r) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      intro r
      rw [show N₀ + r + p * (q + 1) = (N₀ + r + p * q) + p by ring,
        hN₀ _ (by omega), ih]
  let F : Finset ℝ := (Finset.range p).image fun r ↦ baileyCrandallOrbit (N₀ + r)
  have hF : F.Nonempty := (Finset.nonempty_range_iff.mpr (by omega)).image _
  apply baileyCrandallOrbit_not_tendsto_finite_set F hF
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
  have hmem : baileyCrandallOrbit n ∈ F := by
    rw [Finset.mem_image]
    refine ⟨(n - N₀) % p, Finset.mem_range.mpr (Nat.mod_lt _ hp), ?_⟩
    have hEq : n = N₀ + (n - N₀) % p + p * ((n - N₀) / p) := by
      have := Nat.mod_add_div (n - N₀) p
      omega
    conv_rhs => rw [hEq]
    exact (hmul ((n - N₀) / p) ((n - N₀) % p)).symm
  symm
  refine le_antisymm ?_ (Finset.le_inf' hF _ fun _ _ ↦ Real.distInt_nonneg _)
  calc F.inf' hF (fun c ↦ Real.distInt (baileyCrandallOrbit n - c))
    _ ≤ Real.distInt (baileyCrandallOrbit n - baileyCrandallOrbit n) :=
      Finset.inf'_le (fun c ↦ Real.distInt (baileyCrandallOrbit n - c)) hmem
    _ = 0 := by simp

theorem baileyCrandallOrbit_not_tendsto_modOne (L : ℝ) :
    ¬ Filter.Tendsto (fun n : ℕ ↦ Real.distInt (baileyCrandallOrbit n - L))
        Filter.atTop (nhds 0) := by
  intro h
  exact baileyCrandallOrbit_not_tendsto_finite_set {L} (Finset.singleton_nonempty L)
    (by simpa using h)

theorem baileyCrandallOrbit_infinite_range :
    (Set.range baileyCrandallOrbit).Infinite := by
  classical
  intro hfin
  let F : Finset ℝ := hfin.toFinset
  have hF : F.Nonempty := ⟨baileyCrandallOrbit 0, hfin.mem_toFinset.mpr ⟨0, rfl⟩⟩
  apply baileyCrandallOrbit_not_tendsto_finite_set F hF
  refine tendsto_const_nhds.congr fun n ↦ ?_
  symm
  refine le_antisymm ?_ (Finset.le_inf' hF _ fun _ _ ↦ Real.distInt_nonneg _)
  have hmem : baileyCrandallOrbit n ∈ F := hfin.mem_toFinset.mpr ⟨n, rfl⟩
  calc F.inf' hF (fun c ↦ Real.distInt (baileyCrandallOrbit n - c))
    _ ≤ Real.distInt (baileyCrandallOrbit n - baileyCrandallOrbit n) :=
      Finset.inf'_le (fun c ↦ Real.distInt (baileyCrandallOrbit n - c)) hmem
    _ = 0 := by simp

theorem baileyCrandallHypothesisA_iff_equidistributed :
    BaileyCrandallHypothesisA ↔ Real.IsEquidistributedModOne baileyCrandallOrbit :=
  ⟨fun h ↦ h.elim (fun ⟨F, hF, hT⟩ ↦ (baileyCrandallOrbit_not_tendsto_finite_set F hF hT).elim) id,
    Or.inr⟩

theorem norm_weylAvg_baileyCrandall_sub_pow_pi_le (h N : ℕ) :
    ‖weylAvg baileyCrandallOrbit h N -
        weylAvg (fun n ↦ (16 : ℝ) ^ (n - 1) * Real.pi) h N‖ ≤
      Real.pi * (h : ℝ) / (16 * (N : ℝ)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [weylAvg]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  unfold weylAvg
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      ‖CircleMethod.stdExp ((h : ℝ) * baileyCrandallOrbit n) -
          CircleMethod.stdExp ((h : ℝ) * ((16 : ℝ) ^ (n - 1) * Real.pi))‖ ≤
        2 * Real.pi * (h : ℝ) * (1 / (64 * (n : ℝ) ^ 2)) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn.1
    simp only [Nat.add_sub_cancel]
    calc ‖CircleMethod.stdExp ((h : ℝ) * baileyCrandallOrbit (k + 1)) -
            CircleMethod.stdExp ((h : ℝ) * ((16 : ℝ) ^ k * Real.pi))‖
      _ ≤ 2 * Real.pi * Real.distInt ((h : ℝ) * baileyCrandallOrbit (k + 1) -
            (h : ℝ) * ((16 : ℝ) ^ k * Real.pi)) :=
        CircleMethod.norm_stdExp_sub_stdExp_le_two_pi_mul_distInt _ _
      _ = 2 * Real.pi * Real.distInt ((h : ℝ) * (baileyCrandallOrbit (k + 1) -
            (16 : ℝ) ^ k * Real.pi)) := by ring_nf
      _ ≤ 2 * Real.pi * ((h : ℝ) * Real.distInt (baileyCrandallOrbit (k + 1) -
            (16 : ℝ) ^ k * Real.pi)) := by
        gcongr; exact distInt_nat_mul_le h _
      _ ≤ 2 * Real.pi * ((h : ℝ) * (1 / (64 * ((k + 1 : ℕ) : ℝ) ^ 2))) := by
        gcongr; exact (distInt_baileyCrandallOrbit_sub_pow_pi_lt k).le
      _ = 2 * Real.pi * (h : ℝ) * (1 / (64 * ((k + 1 : ℕ) : ℝ) ^ 2)) := by ring
  calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc 1 N,
          (CircleMethod.stdExp ((h : ℝ) * baileyCrandallOrbit n) -
            CircleMethod.stdExp ((h : ℝ) * ((16 : ℝ) ^ (n - 1) * Real.pi)))‖
    _ ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
          (2 * Real.pi * (h : ℝ) * (1 / (64 * (n : ℝ) ^ 2))) := by
      gcongr
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ = (Real.pi * (h : ℝ) / (32 * (N : ℝ))) * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    _ ≤ (Real.pi * (h : ℝ) / (32 * (N : ℝ))) * 2 := by
      gcongr
      exact sum_inv_sq_Icc_le_two N
    _ = Real.pi * (h : ℝ) / (16 * (N : ℝ)) := by ring

theorem baileyCrandallHypothesisA_iff_weyl :
    BaileyCrandallHypothesisA ↔
      ∀ h : ℕ, 1 ≤ h → Filter.Tendsto (fun N : ℕ ↦ weylAvg baileyCrandallOrbit h N)
        Filter.atTop (nhds 0) :=
  baileyCrandallHypothesisA_iff_equidistributed.trans
    (Real.isEquidistributedModOne_iff_tendsto_stdExp baileyCrandallOrbit)

theorem baileyCrandallHypothesisA_iff_pow_pi_equidistributed :
    BaileyCrandallHypothesisA ↔
      Real.IsEquidistributedModOne (fun n : ℕ ↦ (16 : ℝ) ^ n * Real.pi) := by
  have hshift : Real.IsEquidistributedModOne (fun n : ℕ ↦ (16 : ℝ) ^ (n - 1) * Real.pi) ↔
      Real.IsEquidistributedModOne (fun n : ℕ ↦ (16 : ℝ) ^ n * Real.pi) := by
    rw [← Real.isEquidistributedModOne_shift_iff 1]
    simp only [Nat.add_sub_cancel]
  rw [← hshift, baileyCrandallHypothesisA_iff_equidistributed,
    Real.isEquidistributedModOne_iff_tendsto_stdExp baileyCrandallOrbit,
    Real.isEquidistributedModOne_iff_tendsto_stdExp (fun n : ℕ ↦ (16 : ℝ) ^ (n - 1) * Real.pi)]
  have hdiff_zero (h : ℕ) :
      Filter.Tendsto (fun N : ℕ ↦ weylAvg baileyCrandallOrbit h N -
          weylAvg (fun n : ℕ ↦ (16 : ℝ) ^ (n - 1) * Real.pi) h N)
        Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd : Filter.Tendsto (fun N : ℕ ↦ (Real.pi * (h : ℝ) / 16) * (1 / (N : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using
        tendsto_one_div_atTop_nhds_zero_nat.const_mul (Real.pi * (h : ℝ) / 16)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbd
      (fun _ ↦ norm_nonneg _) fun N ↦
        (norm_weylAvg_baileyCrandall_sub_pow_pi_le h N).trans_eq (by ring)
  constructor
  · intro hbc h hh
    have := (hbc h hh).sub (hdiff_zero h)
    simpa only [weylAvg, sub_sub_cancel, sub_zero] using this
  · intro hpi h hh
    have := (hpi h hh).add (hdiff_zero h)
    simpa only [weylAvg, add_sub_cancel, zero_add] using this

private lemma baseDigit_eq_iff {b : ℕ} (hb : 2 ≤ b) (α : ℝ) (n d : ℕ) :
    baseDigit b α n = d ↔
      (d : ℝ) / (b : ℝ) ≤ Int.fract ((b : ℝ) ^ n * α) ∧
        Int.fract ((b : ℝ) ^ n * α) < ((d : ℝ) + 1) / (b : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  unfold baseDigit
  rw [Nat.floor_eq_iff (mul_nonneg hb_pos.le (Int.fract_nonneg _)),
    div_le_iff₀ hb_pos, lt_div_iff₀ hb_pos, mul_comm (Int.fract _)]

private lemma wordVal_lt_pow {b : ℕ} {k : ℕ} (w : Fin k → Fin b) :
    wordVal b w < b ^ k := by
  induction k with
  | zero => simp [wordVal]
  | succ k ih =>
    unfold wordVal
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, Fin.val_succ]
    have htail : (∑ x : Fin k, (w x.succ : ℕ) * b ^ (k - 1 - x.1)) < b ^ k :=
      ih (fun x ↦ w x.succ)
    have h0 : (w 0 : ℕ) + 1 ≤ b := (w 0).2
    have h1 : (w 0 : ℕ) * b ^ k + b ^ k ≤ b * b ^ k := by
      have := Nat.mul_le_mul_right (b ^ k) h0
      linarith
    have heq : ∑ x : Fin k, (w x.succ : ℕ) * b ^ (k - (x.1 + 1)) =
        ∑ x : Fin k, (w x.succ : ℕ) * b ^ (k - 1 - x.1) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      congr 2
      omega
    rw [heq, pow_succ']
    omega

private lemma wordMatches_iff_fract_mem_Ico {b : ℕ} (hb : 2 ≤ b) (α : ℝ) {k : ℕ}
    (w : Fin k → Fin b) (n : ℕ) :
    wordMatches b α w n ↔
      (wordVal b w : ℝ) / (b : ℝ) ^ k ≤ Int.fract ((b : ℝ) ^ n * α) ∧
        Int.fract ((b : ℝ) ^ n * α) < ((wordVal b w : ℝ) + 1) / (b : ℝ) ^ k := by
  induction k generalizing n with
  | zero =>
    simp [wordMatches, wordVal, Int.fract_nonneg, Int.fract_lt_one]
  | succ k ih =>
    have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
    let w' : Fin k → Fin b := fun i ↦ w i.succ
    have hsplit : wordMatches b α w n ↔
        baseDigit b α n = (w 0 : ℕ) ∧ wordMatches b α w' (n + 1) := by
      unfold wordMatches
      constructor
      · intro h
        refine ⟨by simpa using h 0, fun i ↦ ?_⟩
        simpa [w', Nat.add_assoc, Nat.add_comm 1 i.1] using h i.succ
      · rintro ⟨h0, ht⟩ i
        refine Fin.cases (by simpa using h0) (fun j ↦ ?_) i
        simpa [w', Nat.add_assoc, Nat.add_comm 1 j.1] using ht j
    have hwval : wordVal b w = (w 0 : ℕ) * b ^ k + wordVal b w' := by
      unfold wordVal
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, Fin.val_succ, w']
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      congr 2
      omega
    have hfr_step : Int.fract ((b : ℝ) ^ (n + 1) * α) =
        Int.fract ((b : ℝ) * Int.fract ((b : ℝ) ^ n * α)) := by
      have h1 : (b : ℝ) ^ (n + 1) * α =
          (b : ℝ) * Int.fract ((b : ℝ) ^ n * α) + ((b : ℤ) * ⌊(b : ℝ) ^ n * α⌋ : ℤ) := by
        rw [pow_succ', mul_assoc, Int.fract]
        push_cast
        ring
      rw [h1, Int.fract_add_intCast]
    rw [hsplit, ih w' (n + 1), hfr_step, baseDigit_eq_iff hb α n (w 0 : ℕ), hwval]
    have hw'lt : (wordVal b w' : ℝ) + 1 ≤ (b : ℝ) ^ k := by
      exact_mod_cast wordVal_lt_pow w'
    have hpow_pos : (0 : ℝ) < (b : ℝ) ^ k := by positivity
    have hpow1_pos : (0 : ℝ) < (b : ℝ) ^ (k + 1) := by positivity
    set x := Int.fract ((b : ℝ) ^ n * α)
    set d : ℕ := (w 0 : ℕ)
    set v : ℕ := wordVal b w'
    constructor
    · rintro ⟨⟨hlo0, hhi0⟩, ⟨hlo1, hhi1⟩⟩
      have hfl : ⌊(b : ℝ) * x⌋ = (d : ℤ) := by
        rw [Int.floor_eq_iff]
        exact ⟨by rwa [div_le_iff₀ hb_pos, mul_comm] at hlo0,
          by rwa [lt_div_iff₀ hb_pos, mul_comm] at hhi0⟩
      rw [Int.fract, hfl] at hlo1 hhi1
      push_cast at hlo1 hhi1 ⊢
      rw [div_le_iff₀ hpow1_pos, lt_div_iff₀ hpow1_pos, pow_succ']
      rw [div_le_iff₀ hpow_pos] at hlo1
      rw [lt_div_iff₀ hpow_pos] at hhi1
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hlo, hhi⟩
      push_cast at hlo hhi
      rw [div_le_iff₀ hpow1_pos, pow_succ'] at hlo
      rw [lt_div_iff₀ hpow1_pos, pow_succ'] at hhi
      have hv0 : (0 : ℝ) ≤ (v : ℝ) := Nat.cast_nonneg v
      have hlo0 : (d : ℝ) / (b : ℝ) ≤ x := by
        rw [div_le_iff₀ hb_pos]; nlinarith
      have hhi0 : x < ((d : ℝ) + 1) / (b : ℝ) := by
        rw [lt_div_iff₀ hb_pos]; nlinarith
      have hfl : ⌊(b : ℝ) * x⌋ = (d : ℤ) := by
        rw [Int.floor_eq_iff]
        exact ⟨by rwa [div_le_iff₀ hb_pos, mul_comm] at hlo0,
          by rwa [lt_div_iff₀ hb_pos, mul_comm] at hhi0⟩
      refine ⟨⟨hlo0, hhi0⟩, ?_⟩
      rw [Int.fract, hfl, div_le_iff₀ hpow_pos, lt_div_iff₀ hpow_pos]
      push_cast
      exact ⟨by linarith, by linarith⟩

private lemma tendsto_Ico_of_isEquidistributedModOne {s : ℕ → ℝ}
    (hs : Real.IsEquidistributedModOne s) {a c : ℝ} (ha : 0 ≤ a) (hac : a < c) (hc : c ≤ 1) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (((Finset.range N).filter fun n ↦
          a ≤ Int.fract (s n) ∧ Int.fract (s n) < c).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (c - a)) := by
  have hrange := (Real.isEquidistributedModOne_iff_range s).mp hs
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ := min (ε / 2) ((c - a) / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ1 : δ ≤ ε / 2 := min_le_left _ _
  have hδ2 : a < c - δ := by linarith [min_le_right (ε / 2) ((c - a) / 2)]
  have hlo := Metric.tendsto_atTop.mp (hrange a (c - δ) ha hδ2 (by linarith)) (ε / 2) (half_pos hε)
  have hhi := Metric.tendsto_atTop.mp (hrange a c ha hac hc) ε hε
  obtain ⟨N₁, hN₁⟩ := hlo
  obtain ⟨N₂, hN₂⟩ := hhi
  refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
  have h1 := hN₁ N (le_of_max_le_left hN)
  have h2 := hN₂ N (le_of_max_le_right hN)
  rw [Real.dist_eq] at h1 h2 ⊢
  have hsub1 : ((Finset.range N).filter fun n ↦ a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ c - δ) ⊆
      ((Finset.range N).filter fun n ↦ a ≤ Int.fract (s n) ∧ Int.fract (s n) < c) := by
    intro n hn; rw [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1, by linarith [hn.2.2]⟩
  have hsub2 : ((Finset.range N).filter fun n ↦ a ≤ Int.fract (s n) ∧ Int.fract (s n) < c) ⊆
      ((Finset.range N).filter fun n ↦ a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ c) := by
    intro n hn; rw [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1, hn.2.2.le⟩
  have hle1 : (((Finset.range N).filter fun n ↦
        a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ c - δ).card : ℝ) / (N : ℝ) ≤
      (((Finset.range N).filter fun n ↦
        a ≤ Int.fract (s n) ∧ Int.fract (s n) < c).card : ℝ) / (N : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub1)) (Nat.cast_nonneg N)
  have hle2 : (((Finset.range N).filter fun n ↦
        a ≤ Int.fract (s n) ∧ Int.fract (s n) < c).card : ℝ) / (N : ℝ) ≤
      (((Finset.range N).filter fun n ↦
        a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ c).card : ℝ) / (N : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub2)) (Nat.cast_nonneg N)
  rw [abs_lt] at h1 h2 ⊢
  exact ⟨by linarith, by linarith⟩

theorem baileyCrandallHypothesisA_implies_isBorelNormal_16 :
    BaileyCrandallHypothesisA → IsBorelNormal 16 Real.pi := by
  intro hA
  have hpi := baileyCrandallHypothesisA_iff_pow_pi_equidistributed.mp hA
  refine ⟨by norm_num, fun k hk w ↦ ?_⟩
  have hpow_pos : (0 : ℝ) < (16 : ℝ) ^ k := by positivity
  have hv_lt : (wordVal 16 w : ℝ) + 1 ≤ (16 : ℝ) ^ k := by
    exact_mod_cast wordVal_lt_pow w
  have ha : (0 : ℝ) ≤ (wordVal 16 w : ℝ) / (16 : ℝ) ^ k := by positivity
  have hac : (wordVal 16 w : ℝ) / (16 : ℝ) ^ k < ((wordVal 16 w : ℝ) + 1) / (16 : ℝ) ^ k :=
    div_lt_div_of_pos_right (by linarith) hpow_pos
  have hc : ((wordVal 16 w : ℝ) + 1) / (16 : ℝ) ^ k ≤ 1 := (div_le_one hpow_pos).mpr hv_lt
  have hlim := tendsto_Ico_of_isEquidistributedModOne hpi ha hac hc
  have hlen : ((wordVal 16 w : ℝ) + 1) / (16 : ℝ) ^ k - (wordVal 16 w : ℝ) / (16 : ℝ) ^ k =
      ((16 : ℝ) ^ k)⁻¹ := by
    rw [← sub_div, add_sub_cancel_left, one_div]
  rw [hlen] at hlim
  refine hlim.congr fun N ↦ ?_
  have hcard : wordCount 16 Real.pi w N =
      ((Finset.range N).filter fun n ↦
        (wordVal 16 w : ℝ) / (16 : ℝ) ^ k ≤ Int.fract ((16 : ℝ) ^ n * Real.pi) ∧
          Int.fract ((16 : ℝ) ^ n * Real.pi) < ((wordVal 16 w : ℝ) + 1) / (16 : ℝ) ^ k).card := by
    classical
    unfold wordCount
    congr 1
    ext n
    simp only [Finset.mem_filter,
      wordMatches_iff_fract_mem_Ico (by norm_num) Real.pi w n, Nat.cast_ofNat]
  rw [hcard]

private lemma exists_mem_Icc_fract_of_isEquidistributedModOne {s : ℕ → ℝ}
    (hs : Real.IsEquidistributedModOne s) {a c : ℝ} (ha : 0 ≤ a) (hac : a < c) (hc : c ≤ 1) :
    ∃ m : ℕ, a ≤ Int.fract (s m) ∧ Int.fract (s m) ≤ c := by
  have hlim := hs a c ha hac hc
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim ((c - a) / 2) (by linarith)
  have h1 := hN₀ (max N₀ 1) (le_max_left N₀ 1)
  rw [Real.dist_eq, abs_lt] at h1
  have hpos : 0 < (((Finset.Icc 1 (max N₀ 1)).filter fun n ↦
      a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ c).card : ℝ) / ((max N₀ 1 : ℕ) : ℝ) := by
    linarith
  have hcard_pos : 0 < ((Finset.Icc 1 (max N₀ 1)).filter fun n ↦
      a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ c).card := by
    by_contra h0
    have : ((Finset.Icc 1 (max N₀ 1)).filter fun n ↦
        a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ c).card = 0 := by omega
    simp [this] at hpos
  obtain ⟨m, hm⟩ := Finset.card_pos.mp hcard_pos
  exact ⟨m, (Finset.mem_filter.mp hm).2⟩

theorem not_isWellDistributedModOne_pow_mul (b : ℕ) (α : ℝ) :
    ¬ Real.IsWellDistributedModOne (fun n : ℕ ↦ (b : ℝ) ^ n * α) := by
  rcases lt_or_ge b 2 with hb | hb
  · have hcases : b = 0 ∨ b = 1 := by omega
    rcases hcases with rfl | rfl
    · refine Real.not_isWellDistributedModOne_of_finite_range_fract ?_
      refine (Set.finite_singleton (Int.fract α) |>.union (Set.finite_singleton (0 : ℝ))).subset ?_
      rintro _ ⟨n, rfl⟩
      cases n with
      | zero => simp
      | succ n => simp [zero_pow (Nat.succ_ne_zero n)]
    · simpa using Real.not_isWellDistributedModOne_const α
  · intro hwd
    have heq := hwd.isEquidistributedModOne
    have hlim := (Real.isWellDistributedModOne_iff _).mp hwd (1 / 2) 1
      (by norm_num) (by norm_num) le_rfl
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim (1 / 4) (by norm_num)
    set N := max N₀ 1
    have hsup := hN₀ N (le_max_left N₀ 1)
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (Real.iSup_abs_div_card_filter_fract_sub_nonneg
        (fun n : ℕ ↦ (b : ℝ) ^ n * α) (1 / 2) 1 N)] at hsup
    have hpow_pos : (0 : ℝ) < (b : ℝ) ^ N := by positivity
    have hδ_pos : 0 < (4 * (b : ℝ) ^ N)⁻¹ := by positivity
    have hδ_le : (4 * (b : ℝ) ^ N)⁻¹ ≤ 1 := by
      have : (1 : ℝ) ≤ (b : ℝ) ^ N := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
      rw [inv_le_one₀ (by positivity)]
      linarith
    obtain ⟨m, _, hm_hi⟩ := exists_mem_Icc_fract_of_isEquidistributedModOne heq le_rfl hδ_pos hδ_le
    have hempty : ((Finset.Icc 1 N).filter fun n ↦
        (1 / 2 : ℝ) ≤ Int.fract ((b : ℝ) ^ (n + m) * α) ∧
          Int.fract ((b : ℝ) ^ (n + m) * α) ≤ 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro n hn
      rw [Finset.mem_Icc] at hn
      have hdecomp : (b : ℝ) ^ (n + m) * α =
          (b : ℝ) ^ n * Int.fract ((b : ℝ) ^ m * α) +
            (((b : ℤ) ^ n * ⌊(b : ℝ) ^ m * α⌋ : ℤ) : ℝ) := by
        rw [pow_add, mul_assoc, Int.fract]
        push_cast
        ring
      have hbn_le : (b : ℝ) ^ n ≤ (b : ℝ) ^ N :=
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ b)) hn.2
      have hprod_lo : 0 ≤ (b : ℝ) ^ n * Int.fract ((b : ℝ) ^ m * α) :=
        mul_nonneg (by positivity) (Int.fract_nonneg _)
      have hprod_hi : (b : ℝ) ^ n * Int.fract ((b : ℝ) ^ m * α) ≤ 1 / 4 := by
        calc (b : ℝ) ^ n * Int.fract ((b : ℝ) ^ m * α)
          _ ≤ (b : ℝ) ^ N * (4 * (b : ℝ) ^ N)⁻¹ :=
            mul_le_mul hbn_le hm_hi (Int.fract_nonneg _) (by positivity)
          _ = 1 / 4 := by field_simp [hpow_pos.ne']
      have hfr : Int.fract ((b : ℝ) ^ (n + m) * α) =
          (b : ℝ) ^ n * Int.fract ((b : ℝ) ^ m * α) := by
        rw [hdecomp, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hprod_lo, by linarith⟩]
      rw [hfr]
      rintro ⟨hge, _⟩
      linarith
    have hm_bound := Real.abs_div_card_filter_fract_sub_le_iSup
      (fun n : ℕ ↦ (b : ℝ) ^ n * α) (1 / 2) 1 N m
    rw [hempty] at hm_bound
    norm_num at hm_bound
    linarith

theorem not_isWellDistributedModOne_baileyCrandall :
    ¬ Real.IsWellDistributedModOne baileyCrandallOrbit := by
  intro hwd
  have hpi : Real.IsEquidistributedModOne (fun n : ℕ ↦ (16 : ℝ) ^ n * Real.pi) :=
    baileyCrandallHypothesisA_iff_pow_pi_equidistributed.mp
      (Or.inr hwd.isEquidistributedModOne)
  have hlim := (Real.isWellDistributedModOne_iff _).mp hwd (1 / 2) 1
    (by norm_num) (by norm_num) le_rfl
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim (1 / 4) (by norm_num)
  set N := max N₀ 1
  have hsup := hN₀ N (le_max_left N₀ 1)
  have hnn := Real.iSup_abs_div_card_filter_fract_sub_nonneg baileyCrandallOrbit (1 / 2) 1 N
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hsup
  have hpow_pos : (0 : ℝ) < (16 : ℝ) ^ N := by positivity
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((16 : ℝ) ^ N)
  have hshift_eq : Real.IsEquidistributedModOne (fun k : ℕ ↦ (16 : ℝ) ^ (k + M₀) * Real.pi) :=
    hpi.shift M₀
  have ha : (0 : ℝ) ≤ (8 * (16 : ℝ) ^ N)⁻¹ := by positivity
  have hac : (8 * (16 : ℝ) ^ N)⁻¹ < (4 * (16 : ℝ) ^ N)⁻¹ :=
    inv_strictAnti₀ (by positivity) (by linarith)
  have hc : (4 * (16 : ℝ) ^ N)⁻¹ ≤ 1 := by
    have : (1 : ℝ) ≤ (16 : ℝ) ^ N := one_le_pow₀ (by norm_num)
    rw [inv_le_one₀ (by positivity)]; linarith
  obtain ⟨k, hk_lo, hk_hi⟩ := exists_mem_Icc_fract_of_isEquidistributedModOne hshift_eq ha hac hc
  set m := k + M₀
  have hempty : ((Finset.Icc 1 N).filter fun n ↦
      (1 / 2 : ℝ) ≤ Int.fract (baileyCrandallOrbit (n + (m + 1))) ∧
        Int.fract (baileyCrandallOrbit (n + (m + 1))) ≤ 1) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hdecomp : (16 : ℝ) ^ (n + m) * Real.pi =
        (16 : ℝ) ^ n * Int.fract ((16 : ℝ) ^ m * Real.pi) +
          (((16 : ℤ) ^ n * ⌊(16 : ℝ) ^ m * Real.pi⌋ : ℤ) : ℝ) := by
      rw [pow_add, mul_assoc, Int.fract]; push_cast; ring
    have h16n_le : (16 : ℝ) ^ n ≤ (16 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hn.2
    have h16n_ge : (1 : ℝ) ≤ (16 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hprod_hi : (16 : ℝ) ^ n * Int.fract ((16 : ℝ) ^ m * Real.pi) ≤ 1 / 4 := by
      calc (16 : ℝ) ^ n * Int.fract ((16 : ℝ) ^ m * Real.pi)
        _ ≤ (16 : ℝ) ^ N * (4 * (16 : ℝ) ^ N)⁻¹ :=
          mul_le_mul h16n_le hk_hi (Int.fract_nonneg _) (by positivity)
        _ = 1 / 4 := by field_simp [hpow_pos.ne']
    have hprod_lo : (8 * (16 : ℝ) ^ N)⁻¹ ≤
        (16 : ℝ) ^ n * Int.fract ((16 : ℝ) ^ m * Real.pi) := by
      calc (8 * (16 : ℝ) ^ N)⁻¹ = 1 * (8 * (16 : ℝ) ^ N)⁻¹ := (one_mul _).symm
        _ ≤ (16 : ℝ) ^ n * Int.fract ((16 : ℝ) ^ m * Real.pi) :=
          mul_le_mul h16n_ge hk_lo (by positivity) (by positivity)
    have hfr_pi : Int.fract ((16 : ℝ) ^ (n + m) * Real.pi) =
        (16 : ℝ) ^ n * Int.fract ((16 : ℝ) ^ m * Real.pi) := by
      rw [hdecomp, Int.fract_add_intCast,
        Int.fract_eq_self.mpr ⟨by linarith [ha], by linarith⟩]
    have htl_lt : bbpTail (n + m + 1) < (8 * (16 : ℝ) ^ N)⁻¹ := by
      have hlt1 := bbpTail_lt_sharp (n := n + m + 1) (by omega)
      refine hlt1.trans_le ?_
      rw [one_div]
      refine inv_anti₀ (by positivity) ?_
      have hm_gt : (16 : ℝ) ^ N < ((n + m + 1 : ℕ) : ℝ) := by
        have hle : (M₀ : ℝ) ≤ ((n + m + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : M₀ ≤ n + m + 1)
        linarith
      have h1 : (1 : ℝ) ≤ ((n + m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + m + 1)
      nlinarith
    have hidx : n + (m + 1) = (n + m) + 1 := by omega
    have hfr_bc : Int.fract (baileyCrandallOrbit ((n + m) + 1)) =
        baileyCrandallOrbit ((n + m) + 1) :=
      Int.fract_fract _
    rw [hidx, hfr_bc]
    obtain ⟨hno_wrap, _⟩ := abs_baileyCrandallOrbit_sub_fract_dichotomy (n + m)
    have hdiff := hno_wrap (by linarith)
    have hlt_half : baileyCrandallOrbit (n + m + 1) < 1 / 2 := by
      have habs := abs_lt.mp (hdiff.trans_lt (by linarith [bbpTail_pos (n + m + 1), htl_lt, hc] :
        bbpTail (n + m + 1) < 1 / 4))
      linarith
    rintro ⟨hge, _⟩
    linarith
  have hm_bound := Real.abs_div_card_filter_fract_sub_le_iSup
    baileyCrandallOrbit (1 / 2) 1 N (m + 1)
  rw [hempty] at hm_bound
  norm_num at hm_bound
  linarith

private def barrierExp (k : ℕ) : ℕ := k ^ 2 + 3 * k + 3

private lemma barrierKick_div_pow_eq (k : ℕ) :
    barrierKick (k + 1) / (16 : ℝ) ^ k = 1 / (16 : ℝ) ^ barrierExp k := by
  unfold barrierKick barrierExp
  simp only [Nat.succ_ne_zero, ↓reduceIte, div_div, ← pow_add]
  congr 2
  ring

private lemma barrierExp_strictMono : StrictMono barrierExp := by
  intro a b hab
  unfold barrierExp
  nlinarith

private lemma barrierExp_le_add (k : ℕ) : k ≤ barrierExp k := by
  unfold barrierExp; nlinarith

private lemma summable_barrierAlpha :
    Summable (fun k : ℕ ↦ barrierKick (k + 1) / (16 : ℝ) ^ k) := by
  have hgeom : Summable (fun k : ℕ ↦ (1 / 16 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 16 : ℝ) < 1)
  refine Summable.of_nonneg_of_le (fun k ↦ by rw [barrierKick_div_pow_eq]; positivity)
    (fun k ↦ ?_) hgeom
  rw [barrierKick_div_pow_eq, one_div_pow, one_div, one_div]
  exact inv_anti₀ (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 16) (barrierExp_le_add k))

theorem irrational_barrierAlpha : Irrational barrierAlpha := by
  intro ⟨r, hr⟩
  set q : ℕ := r.den
  have hq_pos : 0 < q := r.pos
  set K : ℕ := q
  have hsum : Summable (fun k : ℕ ↦ barrierKick (k + 1) / (16 : ℝ) ^ k) := summable_barrierAlpha
  have hsplit := hsum.sum_add_tsum_nat_add (K + 1)
  have hr_eq : (r : ℝ) =
      (∑ k ∈ Finset.range (K + 1), barrierKick (k + 1) / (16 : ℝ) ^ k) +
        ∑' j : ℕ, barrierKick (j + (K + 1) + 1) / (16 : ℝ) ^ (j + (K + 1)) := by
    rw [hr, barrierAlpha, ← hsplit]
  set M : ℝ := (q : ℝ) * (16 : ℝ) ^ barrierExp K
  set T : ℝ := M * ∑' j : ℕ, barrierKick (j + (K + 1) + 1) / (16 : ℝ) ^ (j + (K + 1))
  have hT_int : ∃ z : ℤ, T = (z : ℝ) := by
    have hM_r : M * (r : ℝ) = ((r.num * (16 : ℤ) ^ barrierExp K : ℤ) : ℝ) := by
      dsimp only [M, q]
      rw [Rat.cast_def]
      have hq0 : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
      push_cast
      field_simp [hq0]
    have hM_fin : ∃ zf : ℤ,
        M * (∑ k ∈ Finset.range (K + 1), barrierKick (k + 1) / (16 : ℝ) ^ k) = (zf : ℝ) := by
      refine ⟨∑ k ∈ Finset.range (K + 1), (q : ℤ) * (16 : ℤ) ^ (barrierExp K - barrierExp k), ?_⟩
      rw [Finset.mul_sum]
      push_cast
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hle : barrierExp k ≤ barrierExp K := barrierExp_strictMono.monotone (by omega)
      rw [barrierKick_div_pow_eq]
      dsimp only [M]
      have hpow : (16 : ℝ) ^ barrierExp K =
          (16 : ℝ) ^ (barrierExp K - barrierExp k) * (16 : ℝ) ^ barrierExp k := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [hpow]
      have hne : (16 : ℝ) ^ barrierExp k ≠ 0 := by positivity
      field_simp [hne]
    obtain ⟨zf, hzf⟩ := hM_fin
    refine ⟨r.num * (16 : ℤ) ^ barrierExp K - zf, ?_⟩
    have hmul : M * (r : ℝ) =
        M * (∑ k ∈ Finset.range (K + 1), barrierKick (k + 1) / (16 : ℝ) ^ k) + T := by
      rw [hr_eq, mul_add]
    push_cast at hM_r ⊢
    linarith
  have hsum_tail : Summable (fun j : ℕ ↦
      barrierKick (j + (K + 1) + 1) / (16 : ℝ) ^ (j + (K + 1))) :=
    hsum.comp_injective (add_left_injective (K + 1))
  have hT_pos : 0 < T := by
    have hM_pos : 0 < M := by positivity
    have h0 : 0 < barrierKick (0 + (K + 1) + 1) / (16 : ℝ) ^ (0 + (K + 1)) := by
      rw [barrierKick_div_pow_eq]; positivity
    have htsum_pos : 0 < ∑' j : ℕ, barrierKick (j + (K + 1) + 1) / (16 : ℝ) ^ (j + (K + 1)) :=
      lt_of_lt_of_le h0 (hsum_tail.le_tsum 0 fun j _ ↦ by rw [barrierKick_div_pow_eq]; positivity)
    exact mul_pos hM_pos htsum_pos
  have hT_lt_one : T < 1 := by
    have hdom : Summable (fun j : ℕ ↦
        (1 / (16 : ℝ) ^ (barrierExp K + 2 * K + 4)) * (1 / 16 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 16 : ℝ) < 1)).mul_left _
    have hpt : ∀ j : ℕ, barrierKick (j + (K + 1) + 1) / (16 : ℝ) ^ (j + (K + 1)) ≤
        (1 / (16 : ℝ) ^ (barrierExp K + 2 * K + 4)) * (1 / 16 : ℝ) ^ j := by
      intro j
      rw [barrierKick_div_pow_eq, one_div_pow, one_div, one_div, one_div, ← mul_inv, ← pow_add]
      refine inv_anti₀ (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 16) ?_)
      unfold barrierExp
      nlinarith
    have htsum_le := hsum_tail.tsum_le_tsum hpt hdom
    have hgeom_val := tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 16 : ℝ) < 1)
    rw [tsum_mul_left, hgeom_val] at htsum_le
    have hM_nonneg : 0 ≤ M := by positivity
    calc T ≤ M * ((1 / (16 : ℝ) ^ (barrierExp K + 2 * K + 4)) * (1 - 1 / 16 : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left htsum_le hM_nonneg
      _ = ((q : ℝ) * (16 / 15 : ℝ)) / (16 : ℝ) ^ (2 * K + 4) := by
          dsimp only [M]
          rw [show barrierExp K + 2 * K + 4 = barrierExp K + (2 * K + 4) by omega, pow_add]
          have h1 : (16 : ℝ) ^ barrierExp K ≠ 0 := by positivity
          field_simp [h1]
          norm_num
      _ < 1 := by
          rw [div_lt_one (by positivity)]
          have hq_le : (q : ℝ) ≤ (2 : ℝ) ^ q := by
            exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
          have h2_le : (2 : ℝ) ^ q ≤ (16 : ℝ) ^ q := pow_le_pow_left₀ zero_le_two (by norm_num) q
          have hpow_le : (16 : ℝ) ^ q * 16 ≤ (16 : ℝ) ^ (2 * K + 4) := by
            rw [← pow_succ]
            exact pow_le_pow_right₀ (by norm_num) (by dsimp only [K]; omega)
          have h16pos : (0 : ℝ) < (16 : ℝ) ^ q := by positivity
          linarith
  obtain ⟨z, hz⟩ := hT_int
  rw [hz] at hT_pos hT_lt_one
  have hz1 : (1 : ℤ) ≤ z := Int.add_one_le_iff.mpr (by exact_mod_cast hT_pos)
  have hz1R : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
  linarith

theorem barrierKick_pos_and_lt_baileyCrandallR {n : ℕ} (hn : 1 ≤ n) :
    0 < barrierKick n ∧ barrierKick n < baileyCrandallR n := by
  have hn0 : n ≠ 0 := by omega
  unfold barrierKick
  simp only [hn0, ↓reduceIte]
  refine ⟨by positivity, ?_⟩
  refine lt_trans ?_ (baileyCrandallR_gt_lower hn)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h2n : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
  have hn2 : n ^ 2 ≤ 4 ^ n := by
    calc n ^ 2 ≤ (2 ^ n) ^ 2 := Nat.pow_le_pow_left h2n 2
      _ = 4 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h4_16 : 4 ^ n ≤ 16 ^ (n ^ 2) := by
    calc 4 ^ n ≤ 16 ^ n := Nat.pow_le_pow_left (by norm_num) n
      _ ≤ 16 ^ (n ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hkey : (n : ℝ) ^ 2 ≤ (16 : ℝ) ^ (n ^ 2) := by exact_mod_cast (hn2.trans h4_16)
  have hpow : (16 : ℝ) ^ (n ^ 2 + 2) = 256 * (16 : ℝ) ^ (n ^ 2) := by rw [pow_add]; norm_num; ring
  have h16pos : (0 : ℝ) < (16 : ℝ) ^ (n ^ 2) := by positivity
  rw [hpow]
  linarith

private lemma summable_barrierTail (n : ℕ) :
    Summable (fun j : ℕ ↦ barrierKick (n + j + 1) / (16 : ℝ) ^ (j + 1)) := by
  refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_) (summable_bbpTail n)
  · exact div_nonneg (barrierKick_pos_and_lt_baileyCrandallR (by omega)).1.le (by positivity)
  · exact div_le_div_of_nonneg_right (barrierKick_pos_and_lt_baileyCrandallR (by omega)).2.le
      (by positivity)

private noncomputable def barrierRaw : ℕ → ℝ
  | 0 => 0
  | n + 1 => 16 * barrierRaw n + barrierKick (n + 1)

private lemma barrierOrbit_eq_barrierRaw_add_int (n : ℕ) :
    ∃ z : ℤ, barrierOrbit n = barrierRaw n + z := by
  induction n with
  | zero => exact ⟨0, by simp [barrierOrbit, barrierRaw]⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨16 * z - ⌊16 * barrierOrbit n + barrierKick (n + 1)⌋, ?_⟩
    simp only [barrierOrbit, barrierRaw, Int.fract, hz]
    push_cast
    ring

private lemma barrierTail_succ_eq (n : ℕ) :
    16 * barrierTail n = barrierKick (n + 1) + barrierTail (n + 1) := by
  unfold barrierTail
  rw [(summable_barrierTail n).tsum_eq_zero_add, mul_add, ← tsum_mul_left]
  have h0 : 16 * (barrierKick (n + 0 + 1) / (16 : ℝ) ^ (0 + 1)) = barrierKick (n + 1) := by
    simp only [Nat.add_zero]; ring
  rw [h0]
  congr 1
  refine tsum_congr fun j ↦ ?_
  rw [show n + (j + 1) + 1 = n + 1 + j + 1 by omega, pow_succ' (16 : ℝ) (j + 1)]
  field_simp

private lemma barrierRaw_add_barrierTail_eq_pow_alpha (n : ℕ) :
    barrierRaw (n + 1) + barrierTail (n + 1) = (16 : ℝ) ^ n * barrierAlpha := by
  induction n with
  | zero =>
    simp only [barrierRaw, mul_zero, zero_add, pow_zero, one_mul, barrierAlpha]
    rw [summable_barrierAlpha.tsum_eq_zero_add, pow_zero, div_one]
    congr 1
    unfold barrierTail
    refine tsum_congr fun j ↦ ?_
    rw [show 1 + j + 1 = j + 1 + 1 by omega]
  | succ n ih =>
    have hstep := barrierTail_succ_eq (n + 1)
    calc barrierRaw (n + 2) + barrierTail (n + 2)
      _ = 16 * barrierRaw (n + 1) + (barrierKick (n + 2) + barrierTail (n + 2)) := by
        simp only [barrierRaw]; ring
      _ = 16 * (barrierRaw (n + 1) + barrierTail (n + 1)) := by rw [← hstep]; ring
      _ = 16 * ((16 : ℝ) ^ n * barrierAlpha) := by rw [ih]
      _ = (16 : ℝ) ^ (n + 1) * barrierAlpha := by rw [pow_succ']; ring

private lemma barrierTail_lt_bbpTail (n : ℕ) : barrierTail n < bbpTail n := by
  unfold barrierTail bbpTail
  refine (summable_barrierTail n).tsum_lt_tsum (i := 0) (fun j ↦ ?_) ?_ (summable_bbpTail n)
  · exact div_le_div_of_nonneg_right (barrierKick_pos_and_lt_baileyCrandallR (by omega)).2.le
      (by positivity)
  · exact div_lt_div_of_pos_right (barrierKick_pos_and_lt_baileyCrandallR (by omega)).2
      (by norm_num)

theorem distInt_barrierOrbit_sub_pow_barrierAlpha_lt (n : ℕ) :
    Real.distInt (barrierOrbit (n + 1) - (16 : ℝ) ^ n * barrierAlpha) <
      1 / (64 * ((n + 1 : ℕ) : ℝ) ^ 2) := by
  obtain ⟨z, hz⟩ := barrierOrbit_eq_barrierRaw_add_int (n + 1)
  have hsub : barrierOrbit (n + 1) - (16 : ℝ) ^ n * barrierAlpha = -barrierTail (n + 1) + z := by
    linarith [barrierRaw_add_barrierTail_eq_pow_alpha n]
  rw [hsub, Real.distInt_add_intCast, Real.distInt_neg]
  have hnonneg : 0 ≤ barrierTail (n + 1) :=
    tsum_nonneg fun j ↦ div_nonneg (barrierKick_pos_and_lt_baileyCrandallR (by omega)).1.le
      (by positivity)
  calc Real.distInt (barrierTail (n + 1))
    _ ≤ |barrierTail (n + 1)| := Real.distInt_le_abs _
    _ = barrierTail (n + 1) := abs_of_nonneg hnonneg
    _ < bbpTail (n + 1) := barrierTail_lt_bbpTail (n + 1)
    _ < 1 / (64 * ((n + 1 : ℕ) : ℝ) ^ 2) := bbpTail_lt_sharp (Nat.succ_le_succ (Nat.zero_le n))

theorem barrierOrbit_not_tendsto_finite_set (F : Finset ℝ) (hF : F.Nonempty) :
    ¬ Filter.Tendsto (fun n : ℕ ↦ F.inf' hF fun c ↦ Real.distInt (barrierOrbit n - c))
        Filter.atTop (nhds 0) := by
  intro h
  have hshift : Filter.Tendsto
      (fun n : ℕ ↦ F.inf' hF fun c ↦ Real.distInt (barrierOrbit (n + 1) - c))
      Filter.atTop (nhds 0) :=
    h.comp (Filter.tendsto_add_atTop_nat 1)
  have hclose : Filter.Tendsto
      (fun n : ℕ ↦ Real.distInt (barrierOrbit (n + 1) - (16 : ℝ) ^ n * barrierAlpha))
      Filter.atTop (nhds 0) := by
    have hcomp : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)
    have hbd : Filter.Tendsto (fun n : ℕ ↦ (1 / 64 : ℝ) * (1 / ((n + 1 : ℕ) : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using hcomp.const_mul (1 / 64 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbd
      (fun _ ↦ Real.distInt_nonneg _) fun n ↦ ?_
    have hlt := (distInt_barrierOrbit_sub_pow_barrierAlpha_lt n).le
    refine hlt.trans ?_
    have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have h2 : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    have h3 : 1 / (64 * ((n + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (64 * ((n + 1 : ℕ) : ℝ)) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    exact h3.trans_eq (by ring)
  exact not_tendsto_finite_set_of_distInt_tendsto_zero hclose F hF
    (not_tendsto_finite_attractor_pow_mul_irrational (by norm_num) irrational_barrierAlpha F hF)
    hshift

private lemma barrierRaw_eq_sum (n : ℕ) :
    barrierRaw (n + 1) = ∑ k ∈ Finset.range (n + 1), (16 : ℝ) ^ n / (16 : ℝ) ^ barrierExp k := by
  induction n with
  | zero =>
    simp only [barrierRaw, mul_zero, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero]
    simpa only [pow_zero, div_one] using barrierKick_div_pow_eq 0
  | succ n ih =>
    rw [barrierRaw, ih, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ']; ring
    · have h := barrierKick_div_pow_eq (n + 1)
      have hne : (16 : ℝ) ^ (n + 1) ≠ 0 := by positivity
      have hmul := (div_eq_iff hne).mp h
      rw [hmul]; ring

private lemma barrierOrbit_le_inv_fifteen (n : ℕ) :
    barrierOrbit n ≤ 1 / 15 := by
  cases n with
  | zero => simp [barrierOrbit]
  | succ n =>
    obtain ⟨z, hz⟩ := barrierOrbit_eq_barrierRaw_add_int (n + 1)
    have hfr_eq : barrierOrbit (n + 1) = Int.fract (barrierRaw (n + 1)) := by
      have h1 : Int.fract (barrierOrbit (n + 1)) = barrierOrbit (n + 1) := Int.fract_fract _
      rw [← h1, hz, Int.fract_add_intCast]
    rw [hfr_eq, barrierRaw_eq_sum n]
    let S_le := (Finset.range (n + 1)).filter fun k ↦ barrierExp k ≤ n
    let S_gt := (Finset.range (n + 1)).filter fun k ↦ ¬ (barrierExp k ≤ n)
    have hpart : (∑ k ∈ Finset.range (n + 1), (16 : ℝ) ^ n / (16 : ℝ) ^ barrierExp k) =
        (∑ k ∈ S_gt, (16 : ℝ) ^ n / (16 : ℝ) ^ barrierExp k) +
          (∑ k ∈ S_le, (16 : ℝ) ^ n / (16 : ℝ) ^ barrierExp k) := by
      rw [add_comm (∑ k ∈ S_gt, _)]
      exact (Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1))
        (fun k ↦ barrierExp k ≤ n) _).symm
    have hle_int : (∑ k ∈ S_le, (16 : ℝ) ^ n / (16 : ℝ) ^ barrierExp k) =
        ((∑ k ∈ S_le, (16 : ℤ) ^ (n - barrierExp k) : ℤ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hle : barrierExp k ≤ n := (Finset.mem_filter.mp hk).2
      have hpow : (16 : ℝ) ^ n = (16 : ℝ) ^ (n - barrierExp k) * (16 : ℝ) ^ barrierExp k := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [hpow]
      have hne : (16 : ℝ) ^ barrierExp k ≠ 0 := by positivity
      field_simp [hne]
    rw [hpart, hle_int, Int.fract_add_intCast]
    have hgt_nonneg : 0 ≤ ∑ k ∈ S_gt, (16 : ℝ) ^ n / (16 : ℝ) ^ barrierExp k :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hgt_le : (∑ k ∈ S_gt, (16 : ℝ) ^ n / (16 : ℝ) ^ barrierExp k) ≤ 1 / 15 := by
      let φ : ℕ → ℕ := fun k ↦ barrierExp k - n - 1
      have hinj : Set.InjOn φ (S_gt : Set ℕ) := by
        intro a ha b hb heq
        have ha' : n < barrierExp a := Nat.lt_of_not_le (Finset.mem_filter.mp ha).2
        have hb' : n < barrierExp b := Nat.lt_of_not_le (Finset.mem_filter.mp hb).2
        have hba : barrierExp a = barrierExp b := by dsimp only [φ] at heq; omega
        exact barrierExp_strictMono.injective hba
      have hrew : (∑ k ∈ S_gt, (16 : ℝ) ^ n / (16 : ℝ) ^ barrierExp k) =
          ∑ m ∈ S_gt.image φ, (1 / 16 : ℝ) ^ (m + 1) := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hlt : n < barrierExp k := Nat.lt_of_not_le (Finset.mem_filter.mp hk).2
        have hexp : barrierExp k = n + (φ k + 1) := by dsimp only [φ]; omega
        rw [hexp, pow_add, one_div_pow]
        have hne : (16 : ℝ) ^ n ≠ 0 := by positivity
        field_simp [hne]
      rw [hrew]
      calc ∑ m ∈ S_gt.image φ, (1 / 16 : ℝ) ^ (m + 1)
        _ ≤ ∑' m : ℕ, (1 / 16 : ℝ) ^ (m + 1) :=
          summable_inv_sixteen_succ.sum_le_tsum (S_gt.image φ) (fun _ _ ↦ by positivity)
        _ = 1 / 15 := tsum_inv_sixteen_succ
    rw [Int.fract_eq_self.mpr ⟨hgt_nonneg, by linarith⟩]
    exact hgt_le

theorem not_isEquidistributedModOne_barrierOrbit :
    ¬ Real.IsEquidistributedModOne barrierOrbit := by
  intro heq
  have hlim := heq (1 / 2) 1 (by norm_num) (by norm_num) le_rfl
  have hempty : ∀ N : ℕ,
      ((Finset.Icc 1 N).filter fun n ↦
        (1 / 2 : ℝ) ≤ Int.fract (barrierOrbit n) ∧ Int.fract (barrierOrbit n) ≤ 1) = ∅ := by
    intro N
    rw [Finset.filter_eq_empty_iff]
    intro n _
    have hfr : Int.fract (barrierOrbit n) = barrierOrbit n := by
      cases n with
      | zero => simp [barrierOrbit]
      | succ n => exact Int.fract_fract _
    rw [hfr]
    have hle := barrierOrbit_le_inv_fifteen n
    rintro ⟨hge, _⟩
    linarith
  simp only [hempty, Finset.card_empty, Nat.cast_zero, zero_div] at hlim
  have h0 : (0 : ℝ) = 1 - 1 / 2 := tendsto_nhds_unique tendsto_const_nhds hlim
  norm_num at h0

theorem decay_and_irrationality_insufficient_for_hypothesisA :
    ∃ (α : ℝ) (ρ y : ℕ → ℝ),
      Irrational α ∧
      y 0 = 0 ∧
      (∀ n, y (n + 1) = Int.fract (16 * y n + ρ (n + 1))) ∧
      (∀ n, 1 ≤ n → 0 < ρ n ∧ ρ n < baileyCrandallR n) ∧
      (∀ n, Real.distInt (y (n + 1) - (16 : ℝ) ^ n * α) <
        1 / (64 * ((n + 1 : ℕ) : ℝ) ^ 2)) ∧
      (∀ (F : Finset ℝ) (hF : F.Nonempty),
        ¬ Filter.Tendsto (fun n : ℕ ↦ F.inf' hF fun c ↦ Real.distInt (y n - c))
            Filter.atTop (nhds 0)) ∧
      ¬ Real.IsEquidistributedModOne y :=
  ⟨barrierAlpha, barrierKick, barrierOrbit,
    irrational_barrierAlpha,
    rfl,
    fun _ ↦ rfl,
    fun _ hn ↦ barrierKick_pos_and_lt_baileyCrandallR hn,
    distInt_barrierOrbit_sub_pow_barrierAlpha_lt,
    barrierOrbit_not_tendsto_finite_set,
    not_isEquidistributedModOne_barrierOrbit⟩

end PhysProof.NumberTheory.Pi.HypothesisABarrier
