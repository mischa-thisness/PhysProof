import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic
import PhysProof.Util.AssertPureKernel

/-! Finite mixtures of conditional Poisson counts — The model specifies a nonnegative integrated intensity selected from a finite probability mixture. -/

namespace PhysProof.Quantum.SemiclassicalPhotonCounting

noncomputable section
open scoped BigOperators
set_option linter.style.longLine false

def poissonWeight (rate : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-rate) * rate ^ n / (n.factorial : ℝ)

theorem poissonWeight_nonneg (rate : ℝ) (hr : 0 ≤ rate) (n : ℕ) :
    0 ≤ poissonWeight rate n := by
  unfold poissonWeight
  positivity

theorem poissonWeight_hasSum (rate : ℝ) : HasSum (poissonWeight rate) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp rate).mul_left (Real.exp (-rate))
  rw [← Real.exp_eq_exp_ℝ] at h
  convert h using 1
  · funext n
    simp [poissonWeight, mul_div_assoc]
  · rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

theorem poissonWeight_succ (rate : ℝ) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * poissonWeight rate (n + 1) = rate * poissonWeight rate n := by
  unfold poissonWeight
  rw [Nat.factorial_succ]
  push_cast
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem poissonWeight_first_hasSum (rate : ℝ) :
    HasSum (fun n : ℕ => (n : ℝ) * poissonWeight rate n) rate := by
  have h := (poissonWeight_hasSum rate).mul_left rate
  simp only [mul_one] at h
  have heq : (fun n : ℕ => rate * poissonWeight rate n) =
      (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * poissonWeight rate (n + 1)) := by
    funext n
    exact (poissonWeight_succ rate n).symm
  rw [heq] at h
  have hs := (hasSum_nat_add_iff
    (f := fun n : ℕ => (n : ℝ) * poissonWeight rate n) 1).mp h
  simpa using hs

theorem poissonWeight_second_hasSum (rate : ℝ) :
    HasSum (fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * poissonWeight rate n)
      (rate ^ 2) := by
  have h := (poissonWeight_hasSum rate).mul_left (rate ^ 2)
  simp only [mul_one] at h
  have heq : (fun n : ℕ => rate ^ 2 * poissonWeight rate n) =
      (fun n : ℕ => ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) *
        poissonWeight rate (n + 2)) := by
    funext n
    have h1 := poissonWeight_succ rate n
    have h2 := poissonWeight_succ rate (n + 1)
    push_cast at h1 h2 ⊢
    nlinarith [congrArg (fun x : ℝ => x * ((n : ℝ) + 1)) h2,
      congrArg (fun x : ℝ => x * rate) h1]
  rw [heq] at h
  have hs := (hasSum_nat_add_iff
    (f := fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * poissonWeight rate n) 2).mp h
  simpa [Finset.sum_range_succ] using hs

def factorialG2 (p : ℕ → ℝ) : ℝ :=
  (∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) * p n) /
    (∑' n : ℕ, (n : ℝ) * p n) ^ 2

structure PoissonMixture (n : ℕ) where
  weight : Fin n → ℝ
  weight_nonneg : ∀ i, 0 ≤ weight i
  weight_sum : ∑ i, weight i = 1
  rate : Fin n → ℝ
  rate_nonneg : ∀ i, 0 ≤ rate i

def PoissonMixture.countWeight {n : ℕ} (m : PoissonMixture n) (k : ℕ) : ℝ :=
  ∑ i, m.weight i * poissonWeight (m.rate i) k

def PoissonMixture.mean {n : ℕ} (m : PoissonMixture n) : ℝ :=
  ∑ i, m.weight i * m.rate i

def PoissonMixture.second {n : ℕ} (m : PoissonMixture n) : ℝ :=
  ∑ i, m.weight i * m.rate i ^ 2

theorem PoissonMixture.countWeight_nonneg {n : ℕ} (m : PoissonMixture n) (k : ℕ) :
    0 ≤ m.countWeight k :=
  Finset.sum_nonneg fun i _ => mul_nonneg (m.weight_nonneg i)
    (poissonWeight_nonneg _ (m.rate_nonneg i) k)

theorem PoissonMixture.countWeight_hasSum {n : ℕ} (m : PoissonMixture n) :
    HasSum m.countWeight 1 := by
  have h := hasSum_sum (s := Finset.univ)
    (fun i _ => (poissonWeight_hasSum (m.rate i)).mul_left (m.weight i))
  convert h using 1 <;> first | rfl | simp [m.weight_sum]

theorem PoissonMixture.first_hasSum {n : ℕ} (m : PoissonMixture n) :
    HasSum (fun k : ℕ => (k : ℝ) * m.countWeight k) m.mean := by
  have h := hasSum_sum (s := Finset.univ)
    (fun i _ => (poissonWeight_first_hasSum (m.rate i)).mul_left (m.weight i))
  convert h using 1 <;> try rfl
  funext k
  simp only [PoissonMixture.countWeight, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem PoissonMixture.second_hasSum {n : ℕ} (m : PoissonMixture n) :
    HasSum (fun k : ℕ => (k : ℝ) * ((k : ℝ) - 1) * m.countWeight k) m.second := by
  have h := hasSum_sum (s := Finset.univ)
    (fun i _ => (poissonWeight_second_hasSum (m.rate i)).mul_left (m.weight i))
  convert h using 1 <;> try rfl
  funext k
  simp only [PoissonMixture.countWeight, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem PoissonMixture.factorialG2_eq {n : ℕ} (m : PoissonMixture n) :
    factorialG2 m.countWeight = m.second / m.mean ^ 2 := by
  unfold factorialG2
  rw [m.first_hasSum.tsum_eq, m.second_hasSum.tsum_eq]

theorem PoissonMixture.raw_second_hasSum {n : ℕ} (m : PoissonMixture n) :
    HasSum (fun k : ℕ => (k : ℝ) ^ 2 * m.countWeight k) (m.second + m.mean) := by
  convert m.second_hasSum.add m.first_hasSum using 1
  funext k
  ring

def PoissonMixture.rateVariance {n : ℕ} (m : PoissonMixture n) : ℝ :=
  ∑ i, m.weight i * (m.rate i - m.mean) ^ 2

theorem PoissonMixture.rateVariance_nonneg {n : ℕ} (m : PoissonMixture n) :
    0 ≤ m.rateVariance :=
  Finset.sum_nonneg fun i _ => mul_nonneg (m.weight_nonneg i) (sq_nonneg _)

theorem PoissonMixture.rateVariance_eq {n : ℕ} (m : PoissonMixture n) :
    m.rateVariance = m.second - m.mean ^ 2 := by
  unfold PoissonMixture.rateVariance PoissonMixture.second
  calc
    _ = ∑ i, (m.weight i * m.rate i ^ 2 -
        2 * m.mean * (m.weight i * m.rate i) + m.weight i * m.mean ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, m.weight_sum]
      change _ - 2 * m.mean * m.mean + 1 * m.mean ^ 2 = _
      ring

theorem PoissonMixture.count_variance_eq {n : ℕ} (m : PoissonMixture n) :
    (∑' k : ℕ, (k : ℝ) ^ 2 * m.countWeight k) -
      (∑' k : ℕ, (k : ℝ) * m.countWeight k) ^ 2 = m.mean + m.rateVariance := by
  rw [m.raw_second_hasSum.tsum_eq, m.first_hasSum.tsum_eq, m.rateVariance_eq]
  ring

theorem PoissonMixture.one_le_factorialG2 {n : ℕ} (m : PoissonMixture n)
    (hm : 0 < m.mean) : 1 ≤ factorialG2 m.countWeight := by
  rw [m.factorialG2_eq]
  apply (le_div_iff₀ (sq_pos_of_pos hm)).mpr
  have hv := m.rateVariance_nonneg
  rw [m.rateVariance_eq] at hv
  linarith

def PoissonMixture.scale {n : ℕ} (m : PoissonMixture n) (gain : ℝ) (hg : 0 ≤ gain) :
    PoissonMixture n where
  weight := m.weight
  weight_nonneg := m.weight_nonneg
  weight_sum := m.weight_sum
  rate i := gain * m.rate i
  rate_nonneg i := mul_nonneg hg (m.rate_nonneg i)

theorem PoissonMixture.scale_mean {n : ℕ} (m : PoissonMixture n) (gain : ℝ)
    (hg : 0 ≤ gain) : (m.scale gain hg).mean = gain * m.mean := by
  unfold PoissonMixture.mean PoissonMixture.scale
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem PoissonMixture.scale_second {n : ℕ} (m : PoissonMixture n) (gain : ℝ)
    (hg : 0 ≤ gain) : (m.scale gain hg).second = gain ^ 2 * m.second := by
  unfold PoissonMixture.second PoissonMixture.scale
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem PoissonMixture.factorialG2_scale {n : ℕ} (m : PoissonMixture n)
    (gain : ℝ) (hg : 0 < gain) (hm : 0 < m.mean) :
    factorialG2 (m.scale gain hg.le).countWeight = factorialG2 m.countWeight := by
  rw [(m.scale gain hg.le).factorialG2_eq, m.factorialG2_eq,
    m.scale_mean, m.scale_second]
  field_simp

def unitRate : PoissonMixture 1 where
  weight := fun _ => 1
  weight_nonneg := by intros; norm_num
  weight_sum := by simp
  rate := fun _ => 1
  rate_nonneg := by intros; norm_num

theorem unitRate_mean : unitRate.mean = 1 := by simp [PoissonMixture.mean, unitRate]

theorem unitRate_factorialG2 : factorialG2 unitRate.countWeight = 1 := by
  rw [unitRate.factorialG2_eq, unitRate_mean]
  norm_num [PoissonMixture.second, unitRate]

theorem unitRate_raw_ratio_control :
    (∑' k : ℕ, (k : ℝ) ^ 2 * unitRate.countWeight k) /
      (∑' k : ℕ, (k : ℝ) * unitRate.countWeight k) ^ 2 = 2 := by
  rw [unitRate.raw_second_hasSum.tsum_eq, unitRate.first_hasSum.tsum_eq, unitRate_mean]
  norm_num [PoissonMixture.second, unitRate]

def flickeringRate : PoissonMixture 2 where
  weight := fun _ => 1/2
  weight_nonneg := by intros; norm_num
  weight_sum := by norm_num [Fin.sum_univ_two]
  rate i := if i = 0 then 0 else 2
  rate_nonneg := by intro i; split_ifs <;> norm_num

example : flickeringRate.mean = 1 ∧ factorialG2 flickeringRate.countWeight = 2 := by
  rw [flickeringRate.factorialG2_eq]
  norm_num [PoissonMixture.mean, PoissonMixture.second, flickeringRate, Fin.sum_univ_two]

def thresholdWeight (rate : ℝ) (k : ℕ) : ℝ :=
  (if k = 0 then Real.exp (-rate) else 0) +
    (if k = 1 then 1 - Real.exp (-rate) else 0)

theorem thresholdWeight_nonneg (rate : ℝ) (hr : 0 ≤ rate) (k : ℕ) :
    0 ≤ thresholdWeight rate k := by
  have he : Real.exp (-rate) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)
  have hb : 0 ≤ 1 - Real.exp (-rate) := sub_nonneg.mpr he
  unfold thresholdWeight
  split_ifs <;> positivity

theorem thresholdWeight_hasSum (rate : ℝ) : HasSum (thresholdWeight rate) 1 := by
  have h := (hasSum_ite_eq 0 (Real.exp (-rate))).add
    (hasSum_ite_eq 1 (1 - Real.exp (-rate)))
  convert h using 1 <;> first | rfl | simp

theorem thresholdWeight_from_poisson (rate : ℝ) :
    thresholdWeight rate 0 = poissonWeight rate 0 ∧
      thresholdWeight rate 1 = ∑' k : ℕ, poissonWeight rate (k + 1) := by
  constructor
  · simp [thresholdWeight, poissonWeight]
  · have ht : HasSum (fun k : ℕ => poissonWeight rate (k + 1))
        (1 - Real.exp (-rate)) := by
      apply (hasSum_nat_add_iff (f := poissonWeight rate) 1).mpr
      simpa [poissonWeight] using poissonWeight_hasSum rate
    simpa [thresholdWeight] using ht.tsum_eq.symm

theorem thresholdWeight_first (rate : ℝ) :
    (∑' k : ℕ, (k : ℝ) * thresholdWeight rate k) = 1 - Real.exp (-rate) := by
  rw [tsum_eq_single 1]
  · simp [thresholdWeight]
  · intro k hk
    by_cases h0 : k = 0
    · subst k; simp
    · simp [thresholdWeight, h0, hk]

theorem thresholdWeight_factorialG2 (rate : ℝ) : factorialG2 (thresholdWeight rate) = 0 := by
  have hz : (fun k : ℕ => (k : ℝ) * ((k : ℝ) - 1) * thresholdWeight rate k) =
      (fun _ : ℕ => (0 : ℝ)) := by
    funext k
    by_cases h0 : k = 0
    · subst k; simp
    · by_cases h1 : k = 1
      · subst k; norm_num
      · simp [thresholdWeight, h0, h1]
  simp [factorialG2, hz]

theorem threshold_response_counterexample :
    factorialG2 unitRate.countWeight = 1 ∧
      factorialG2 (thresholdWeight 1) = 0 ∧
      0 < ∑' k : ℕ, (k : ℝ) * thresholdWeight 1 k := by
  refine ⟨unitRate_factorialG2, thresholdWeight_factorialG2 1, ?_⟩
  rw [thresholdWeight_first]
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))

example : factorialG2 (unitRate.scale (1/2) (by norm_num)).countWeight = 1 := by
  rw [unitRate.factorialG2_scale (1/2) (by norm_num) (by rw [unitRate_mean]; norm_num),
    unitRate_factorialG2]

end
end PhysProof.Quantum.SemiclassicalPhotonCounting

assert_pure_kernel PhysProof.Quantum.SemiclassicalPhotonCounting.PoissonMixture.countWeight_hasSum
assert_pure_kernel PhysProof.Quantum.SemiclassicalPhotonCounting.PoissonMixture.factorialG2_eq
assert_pure_kernel PhysProof.Quantum.SemiclassicalPhotonCounting.PoissonMixture.count_variance_eq
assert_pure_kernel PhysProof.Quantum.SemiclassicalPhotonCounting.PoissonMixture.one_le_factorialG2
assert_pure_kernel PhysProof.Quantum.SemiclassicalPhotonCounting.PoissonMixture.factorialG2_scale
assert_pure_kernel PhysProof.Quantum.SemiclassicalPhotonCounting.thresholdWeight_from_poisson
assert_pure_kernel PhysProof.Quantum.SemiclassicalPhotonCounting.threshold_response_counterexample
