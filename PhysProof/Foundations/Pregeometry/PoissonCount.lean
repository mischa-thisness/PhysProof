import PhysProof.Linter
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Regional Poisson count law — For nonnegative density and finite nonnegative region volume, construct the probability law on natural-number counts with intensity `density * volume`. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal Nat

namespace PhysProof.Pregeometry.PoissonCount

lemma weighted_mass_succ (r : ℝ≥0) (n : ℕ) :
    (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)) *
        (n + 1 : ℕ) =
      (r : ℝ) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) := by
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hn, hf]

theorem hasSum_firstMoment (r : ℝ≥0) :
    HasSum (fun n : ℕ =>
      (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) * (n : ℝ))
      (r : ℝ) := by
  have hs := (hasSum_one_poissonMeasure r).mul_left (r : ℝ)
  have hshift : HasSum (fun n : ℕ =>
      (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)) *
        ((n + 1 : ℕ) : ℝ)) (r : ℝ) := by
    simpa only [weighted_mass_succ, mul_one] using hs
  simpa using (hasSum_nat_add_iff (f := fun n : ℕ =>
    (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) * (n : ℝ)) 1).mp hshift

theorem integrable_count (r : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ)) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  simpa only [Real.norm_natCast] using (hasSum_firstMoment r).summable

theorem integral_count (r : ℝ≥0) :
    (∫ n : ℕ, (n : ℝ) ∂poissonMeasure r) = (r : ℝ) := by
  rw [integral_poissonMeasure]
  simpa only [smul_eq_mul] using (hasSum_firstMoment r).tsum_eq

theorem hasSum_factorialSecondMoment (r : ℝ≥0) :
    HasSum (fun n : ℕ =>
      (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) *
        (n : ℝ) * ((n : ℝ) - 1)) ((r : ℝ) ^ 2) := by
  have hs := (hasSum_firstMoment r).mul_left (r : ℝ)
  have hshift : HasSum (fun n : ℕ =>
      (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)) *
        ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1)) ((r : ℝ) ^ 2) := by
    simp_rw [weighted_mass_succ]
    simpa only [Nat.cast_add, Nat.cast_one,
      add_sub_cancel_right, mul_assoc, pow_two] using hs
  simpa using (hasSum_nat_add_iff (f := fun n : ℕ =>
    (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) *
      (n : ℝ) * ((n : ℝ) - 1)) 1).mp hshift

theorem hasSum_secondMoment (r : ℝ≥0) :
    HasSum (fun n : ℕ =>
      (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) * (n : ℝ) ^ 2)
      ((r : ℝ) ^ 2 + r) := by
  apply ((hasSum_factorialSecondMoment r).add (hasSum_firstMoment r)).congr
  intro n
  ring

theorem hasSum_centeredSecondMoment (r : ℝ≥0) :
    HasSum (fun n : ℕ =>
      (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) *
        ((n : ℝ) - r) ^ 2) (r : ℝ) := by
  have hs := ((hasSum_secondMoment r).sub
    ((hasSum_firstMoment r).mul_left (2 * (r : ℝ)))).add
    ((hasSum_one_poissonMeasure r).mul_left ((r : ℝ) ^ 2))
  convert hs using 1
  · ext n
    ring
  · ring

theorem integrable_centeredSquare (r : ℝ≥0) :
    Integrable (fun n : ℕ => ((n : ℝ) - r) ^ 2) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  simpa only [Real.norm_eq_abs, abs_sq] using
    (hasSum_centeredSecondMoment r).summable

theorem integral_centeredSquare (r : ℝ≥0) :
    (∫ n : ℕ, ((n : ℝ) - r) ^ 2 ∂poissonMeasure r) = (r : ℝ) := by
  rw [integral_poissonMeasure]
  simpa only [smul_eq_mul] using (hasSum_centeredSecondMoment r).tsum_eq

noncomputable def regionCountLaw (density volume : ℝ≥0) : Measure ℕ :=
  poissonMeasure (density * volume)

instance regionCountLaw_isProbabilityMeasure (density volume : ℝ≥0) :
    IsProbabilityMeasure (regionCountLaw density volume) :=
  inferInstanceAs (IsProbabilityMeasure (poissonMeasure (density * volume)))

theorem regionCount_integrable (density volume : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ)) (regionCountLaw density volume) :=
  integrable_count (density * volume)

theorem expected_count (density volume : ℝ≥0) :
    (∫ n : ℕ, (n : ℝ) ∂regionCountLaw density volume) =
      (density : ℝ) * (volume : ℝ) :=
  integral_count (density * volume)

theorem expected_count_of_map_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (count : Ω → ℕ) (density volume : ℝ≥0)
    (hc : AEMeasurable count μ)
    (hlaw : Measure.map count μ = regionCountLaw density volume) :
    (∫ ω, (count ω : ℝ) ∂μ) = (density : ℝ) * volume := by
  have hm : AEStronglyMeasurable (fun n : ℕ => (n : ℝ)) (Measure.map count μ) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).aestronglyMeasurable
  rw [← integral_map hc hm, hlaw]
  exact expected_count density volume

theorem count_integrable_of_map_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (count : Ω → ℕ) (density volume : ℝ≥0)
    (hc : AEMeasurable count μ)
    (hlaw : Measure.map count μ = regionCountLaw density volume) :
    Integrable (fun ω => (count ω : ℝ)) μ := by
  have h : Integrable (fun n : ℕ => (n : ℝ)) (Measure.map count μ) := by
    rw [hlaw]
    exact regionCount_integrable density volume
  exact h.comp_aemeasurable hc

theorem expected_count_add_volume (density firstVolume secondVolume : ℝ≥0) :
    (∫ n : ℕ, (n : ℝ) ∂regionCountLaw density (firstVolume + secondVolume)) =
      (∫ n : ℕ, (n : ℝ) ∂regionCountLaw density firstVolume) +
      (∫ n : ℕ, (n : ℝ) ∂regionCountLaw density secondVolume) := by
  simp only [expected_count, NNReal.coe_add, mul_add]

theorem count_variance (density volume : ℝ≥0) :
    (∫ n : ℕ, ((n : ℝ) - (density : ℝ) * volume) ^ 2
      ∂regionCountLaw density volume) = (density : ℝ) * volume :=
  integral_centeredSquare (density * volume)

theorem probability_zero (density volume : ℝ≥0) :
    (regionCountLaw density volume).real {0} =
      Real.exp (-((density : ℝ) * (volume : ℝ))) := by
  simp [regionCountLaw, poissonMeasure_real_singleton]

theorem probability_count_pos {density volume : ℝ≥0}
    (hd : 0 < density) (hv : 0 < volume) (n : ℕ) :
    0 < (regionCountLaw density volume).real {n} :=
  poissonMeasure_real_singleton_pos n (mul_pos hd hv)

theorem regionCountLaw_ne_dirac {density volume : ℝ≥0}
    (hd : 0 < density) (hv : 0 < volume) (n : ℕ) :
    regionCountLaw density volume ≠ Measure.dirac n := by
  intro h
  have hpos := probability_count_pos hd hv (n + 1)
  rw [h] at hpos
  simp [measureReal_def] at hpos

theorem zero_volume_empty (density : ℝ≥0) :
    (regionCountLaw density 0).real {0} = 1 := by
  simp [probability_zero]

example : (∫ n : ℕ, (n : ℝ) ∂regionCountLaw 1 1) = 1 := by
  simpa using expected_count 1 1

example : (∫ n : ℕ, (n : ℝ) ∂regionCountLaw 1 2) = 2 := by
  simpa using expected_count 1 2

example : 0 < (regionCountLaw 1 1).real {2} :=
  probability_count_pos (by positivity) (by positivity) 2

assert_no_sorry expected_count
assert_pure_kernel hasSum_firstMoment
assert_pure_kernel integrable_count
assert_pure_kernel integral_count
assert_pure_kernel hasSum_secondMoment
assert_pure_kernel integrable_centeredSquare
assert_pure_kernel integral_centeredSquare
assert_pure_kernel expected_count
assert_pure_kernel expected_count_of_map_eq
assert_pure_kernel count_integrable_of_map_eq
assert_pure_kernel expected_count_add_volume
assert_pure_kernel count_variance
assert_pure_kernel probability_count_pos
assert_pure_kernel regionCountLaw_ne_dirac
assert_pure_kernel zero_volume_empty

end PhysProof.Pregeometry.PoissonCount
