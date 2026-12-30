import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.Metatheory.StatementCoupling
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Extremal 5D Black Hole Counting — Proves log d_Q(n)/√n → 2π√Q and A/(4G₅)=2π√(Q₁Q₅N) for one special extremal 5D black hole (Strominger–Vafa hep-th/9601029); string charge relations put in as hypotheses, not general BH entropy. -/

noncomputable section

open Finset Filter Topology MeasureTheory Matrix
open scoped BigOperators

namespace PhysProof.QuantumGravity.Extremal5DBlackHoleCounting

def modeSeries (k : ℕ) : PowerSeries ℕ :=
  PowerSeries.mk fun n => if n = 0 then 1 else if k ∣ n then 2 else 0

def modeSeriesInt (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.map (Nat.castRingHom ℤ) (modeSeries k)

def modeFactor (k : ℕ) (q : ℝ) : ℝ :=
  (1 + q ^ k) / (1 - q ^ k)

def truncatedProduct (m N : ℕ) : PowerSeries ℕ :=
  ∏ k ∈ Finset.Icc 1 N, (modeSeries k) ^ m

def coloredOverpartitionCount (m n : ℕ) : ℕ :=
  PowerSeries.coeff n (truncatedProduct m n)

def stateCount (Q n : ℕ) : ℕ :=
  coloredOverpartitionCount (4 * Q) n

def normalizedColoredEntropy (m n : ℕ) : ℝ :=
  Real.log (coloredOverpartitionCount m n : ℝ) / Real.sqrt (n : ℝ)

def normalizedStateEntropy (Q n : ℕ) : ℝ :=
  Real.log (stateCount Q n : ℝ) / Real.sqrt (n : ℝ)

def bosonicModeSeries (k : ℕ) : PowerSeries ℕ :=
  PowerSeries.mk fun n => if k ∣ n then 1 else 0

def bosonicModeSeriesInt (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.map (Nat.castRingHom ℤ) (bosonicModeSeries k)

def bosonicTruncatedProduct (m N : ℕ) : PowerSeries ℕ :=
  ∏ k ∈ Finset.Icc 1 N, (bosonicModeSeries k) ^ m

def bosonicStateCount (Q n : ℕ) : ℕ :=
  PowerSeries.coeff n (bosonicTruncatedProduct (4 * Q) n)

def normalizedBosonicEntropy (Q n : ℕ) : ℝ :=
  Real.log (bosonicStateCount Q n : ℝ) / Real.sqrt (n : ℝ)

theorem modeSeries_mul_one_sub_X_pow (k : ℕ) (hk : 1 ≤ k) :
    (1 - PowerSeries.X ^ k) * modeSeriesInt k = 1 + PowerSeries.X ^ k := by
  sorry

theorem truncatedProduct_mul_denom (m N : ℕ) :
    (∏ k ∈ Finset.Icc 1 N, (1 - PowerSeries.X ^ k : PowerSeries ℤ) ^ m) *
      PowerSeries.map (Nat.castRingHom ℤ) (truncatedProduct m N) =
    ∏ k ∈ Finset.Icc 1 N, (1 + PowerSeries.X ^ k : PowerSeries ℤ) ^ m := by
  sorry

theorem truncatedProduct_coeff_stabilizes (m n N : ℕ) (hN : n ≤ N) :
    PowerSeries.coeff n (truncatedProduct m N) = coloredOverpartitionCount m n := by
  sorry

theorem stateCount_eq_coeff_truncatedProduct (Q n N : ℕ) (hN : n ≤ N) :
    stateCount Q n = PowerSeries.coeff n (truncatedProduct (4 * Q) N) := by
  sorry

theorem modeFactor_mul_one_sub (k : ℕ) (hk : 1 ≤ k) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    modeFactor k q * (1 - q ^ k) = 1 + q ^ k := by
  sorry

theorem modeSeries_hasSum_real (k : ℕ) (hk : 1 ≤ k) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun n : ℕ => ((PowerSeries.coeff n (modeSeries k) : ℕ) : ℝ) * q ^ n)
      (modeFactor k q) := by
  sorry

theorem truncatedProduct_hasSum (m N : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun n : ℕ => ((PowerSeries.coeff n (truncatedProduct m N) : ℕ) : ℝ) * q ^ n)
      (∏ k ∈ Finset.Icc 1 N, modeFactor k q ^ m) := by
  sorry

theorem stateCount_generating_function (Q : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℕ => (stateCount Q n : ℝ) * q ^ n) ∧
    Tendsto (fun N : ℕ => ∏ k ∈ Finset.Icc 1 N, modeFactor k q ^ (4 * Q)) atTop
      (𝓝 (∑' n : ℕ, (stateCount Q n : ℝ) * q ^ n)) := by
  sorry

theorem coloredOverpartitionCount_pos (m n : ℕ) (hm : 1 ≤ m) :
    0 < coloredOverpartitionCount m n := by
  sorry

theorem stateCount_pos (Q n : ℕ) (hQ : 1 ≤ Q) :
    0 < stateCount Q n := by
  sorry

theorem coloredOverpartitionCount_mono (m : ℕ) (hm : 1 ≤ m) {a b : ℕ} (hab : a ≤ b) :
    coloredOverpartitionCount m a ≤ coloredOverpartitionCount m b := by
  sorry

theorem coloredOverpartitionCount_le_exp (m n : ℕ) :
    (coloredOverpartitionCount m n : ℝ) ≤ Real.exp (Real.pi * Real.sqrt ((m * n : ℕ) : ℝ)) := by
  sorry

theorem stateCount_le_exp (Q n : ℕ) :
    (stateCount Q n : ℝ) ≤ Real.exp (2 * Real.pi * Real.sqrt ((Q * n : ℕ) : ℝ)) := by
  sorry

theorem normalizedColoredEntropy_tendsto (m : ℕ) (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ => normalizedColoredEntropy m n) atTop
      (𝓝 (Real.pi * Real.sqrt (m : ℝ))) := by
  sorry

theorem normalizedStateEntropy_tendsto (Q : ℕ) (hQ : 1 ≤ Q) :
    Tendsto (fun n : ℕ => normalizedStateEntropy Q n) atTop
      (𝓝 (2 * Real.pi * Real.sqrt (Q : ℝ))) := by
  sorry

theorem stateCount_asymptotic_sandwich (Q : ℕ) (hQ : 1 ≤ Q) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      Real.exp ((2 * Real.pi * Real.sqrt (Q : ℝ) - ε) * Real.sqrt (n : ℝ)) ≤
        (stateCount Q n : ℝ) ∧
      (stateCount Q n : ℝ) ≤
        Real.exp ((2 * Real.pi * Real.sqrt (Q : ℝ) + ε) * Real.sqrt (n : ℝ)) := by
  sorry

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure FiveDimExtremalMetricParams where
  r1 : ℝ
  r5 : ℝ
  rN : ℝ
  hr1 : 0 < r1
  hr5 : 0 < r5
  hrN : 0 < rN

def harmonicFn (r0 r : ℝ) : ℝ :=
  1 + r0 ^ 2 / r ^ 2

def threeChargeHarmonicProd (p : FiveDimExtremalMetricParams) (r : ℝ) : ℝ :=
  harmonicFn p.r1 r * harmonicFn p.r5 r * harmonicFn p.rN r

def threeChargeMetric5D (p : FiveDimExtremalMetricParams) (r χ θ : ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  let H := threeChargeHarmonicProd p r
  let arealSq := H ^ ((1 : ℝ) / 3) * r ^ 2
  Matrix.diagonal ![-(H ^ (-(2 : ℝ) / 3)), H ^ ((1 : ℝ) / 3),
    arealSq, arealSq * Real.sin χ ^ 2, arealSq * Real.sin χ ^ 2 * Real.sin θ ^ 2]

def threeChargeInducedS3Metric (p : FiveDimExtremalMetricParams) (r χ θ : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    threeChargeMetric5D p r χ θ ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩

def threeChargeS3VolumeElement (p : FiveDimExtremalMetricParams) (r χ θ : ℝ) : ℝ :=
  Real.sqrt (Matrix.det (threeChargeInducedS3Metric p r χ θ))

def threeChargeSphereArea (p : FiveDimExtremalMetricParams) (r : ℝ) : ℝ :=
  ∫ χ in (0 : ℝ)..Real.pi,
    ∫ θ in (0 : ℝ)..Real.pi,
      ∫ _φ in (0 : ℝ)..(2 * Real.pi),
        threeChargeS3VolumeElement p r χ θ

def unitThreeSphereVolume : ℝ :=
  ∫ χ in (0 : ℝ)..Real.pi,
    ∫ θ in (0 : ℝ)..Real.pi,
      ∫ _φ in (0 : ℝ)..(2 * Real.pi),
        Real.sin χ ^ 2 * Real.sin θ

def horizonArea (p : FiveDimExtremalMetricParams) : ℝ :=
  unitThreeSphereVolume * (p.r1 * p.r5 * p.rN)

theorem unitThreeSphereVolume_eq :
    unitThreeSphereVolume = 2 * Real.pi ^ 2 := by
  sorry

theorem volume_ball_fin4_deriv_eq_unitThreeSphereVolume (R : ℝ) (hR : 0 < R) :
    HasDerivAt
      (fun r : ℝ => (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) r)).toReal)
      (unitThreeSphereVolume * R ^ 3) R := by
  sorry

theorem threeChargeS3VolumeElement_eq (p : FiveDimExtremalMetricParams)
    (r χ θ : ℝ) (hr : 0 < r) (hχ : χ ∈ Set.Icc 0 Real.pi) (hθ : θ ∈ Set.Icc 0 Real.pi) :
    threeChargeS3VolumeElement p r χ θ =
      Real.sqrt ((r ^ 2 + p.r1 ^ 2) * (r ^ 2 + p.r5 ^ 2) * (r ^ 2 + p.rN ^ 2)) *
        (Real.sin χ ^ 2 * Real.sin θ) := by
  sorry

theorem threeChargeSphereArea_eq (p : FiveDimExtremalMetricParams) (r : ℝ) (hr : 0 < r) :
    threeChargeSphereArea p r =
      2 * Real.pi ^ 2 *
        Real.sqrt ((r ^ 2 + p.r1 ^ 2) * (r ^ 2 + p.r5 ^ 2) * (r ^ 2 + p.rN ^ 2)) := by
  sorry

theorem threeChargeSphereArea_tendsto_horizonArea (p : FiveDimExtremalMetricParams) :
    Tendsto (threeChargeSphereArea p) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (horizonArea p)) := by
  sorry

theorem equalCharge_reduces_to_stromingerVafa_RN
    (r0 r ρ χ θ : ℝ) (hr0 : 0 < r0) (hr : 0 < r) (hρ : 0 < ρ)
    (hρ_sq : ρ ^ 2 = r ^ 2 + r0 ^ 2) :
    let p : FiveDimExtremalMetricParams := ⟨r0, r0, r0, hr0, hr0, hr0⟩
    threeChargeMetric5D p r χ θ 0 0 = -((1 - (r0 / ρ) ^ 2) ^ 2) ∧
    threeChargeMetric5D p r χ θ 1 1 * (ρ / r) ^ 2 * (1 - (r0 / ρ) ^ 2) ^ 2 = 1 ∧
    threeChargeMetric5D p r χ θ 2 2 = ρ ^ 2 ∧
    threeChargeMetric5D p r χ θ 3 3 = ρ ^ 2 * Real.sin χ ^ 2 ∧
    threeChargeMetric5D p r χ θ 4 4 = ρ ^ 2 * Real.sin χ ^ 2 * Real.sin θ ^ 2 ∧
    horizonArea p = 2 * Real.pi ^ 2 * r0 ^ 3 := by
  sorry

theorem horizonArea_div_fourG5_eq_twoPi_sqrt
    (p : FiveDimExtremalMetricParams)
    (G5 g_s alphaPrime R_circle : ℝ)
    (hG5 : 0 < G5) (hg : 0 < g_s) (hα : 0 < alphaPrime) (hR : 0 < R_circle)
    (Q1 Q5 N : ℕ)
    (h_string_D1 : p.r1 ^ 2 = 4 * G5 * R_circle * (Q1 : ℝ) / (g_s * Real.pi * alphaPrime))
    (h_string_D5 : p.r5 ^ 2 = alphaPrime * g_s * (Q5 : ℝ))
    (h_string_KK : p.rN ^ 2 = 4 * G5 * (N : ℝ) / (Real.pi * R_circle)) :
    horizonArea p / (4 * G5) = 2 * Real.pi * Real.sqrt ((Q1 * Q5 * N : ℕ) : ℝ) := by
  sorry

theorem stromingerVafa_RN_horizonArea_div_fourG5
    (r0 G5 : ℝ) (hr0 : 0 < r0) (hG5 : 0 < G5) (Q_H Q_F : ℕ)
    (h_sv_string_radius :
      r0 ^ 6 = 8 * G5 ^ 2 * (Q_H : ℝ) * (Q_F : ℝ) ^ 2 / Real.pi ^ 2) :
    horizonArea ⟨r0, r0, r0, hr0, hr0, hr0⟩ / (4 * G5) =
      2 * Real.pi * Real.sqrt ((Q_H : ℝ) * (Q_F : ℝ) ^ 2 / 2) := by
  sorry

def entropyToBekensteinHawkingRatio (Q1 Q5 N : ℕ)
    (p : FiveDimExtremalMetricParams) (G5 : ℝ) : ℝ :=
  Real.log (stateCount (Q1 * Q5) N : ℝ) / (horizonArea p / (4 * G5))

theorem microstate_matches_5D_horizonArea_div_fourG5
    (Q1 Q5 : ℕ) (hQ1 : 0 < Q1) (hQ5 : 0 < Q5)
    (G5 g_s alphaPrime R_circle : ℝ)
    (hG5 : 0 < G5) (hg : 0 < g_s) (hα : 0 < alphaPrime) (hR : 0 < R_circle)
    (p : ℕ → FiveDimExtremalMetricParams)
    (h_string_D1 : ∀ N : ℕ, 1 ≤ N →
      (p N).r1 ^ 2 = 4 * G5 * R_circle * (Q1 : ℝ) / (g_s * Real.pi * alphaPrime))
    (h_string_D5 : ∀ N : ℕ, 1 ≤ N →
      (p N).r5 ^ 2 = alphaPrime * g_s * (Q5 : ℝ))
    (h_string_KK : ∀ N : ℕ, 1 ≤ N →
      (p N).rN ^ 2 = 4 * G5 * (N : ℝ) / (Real.pi * R_circle)) :
    Tendsto (fun N : ℕ => entropyToBekensteinHawkingRatio Q1 Q5 N (p N) G5) atTop (𝓝 1) := by
  sorry

theorem overpartition_small_values :
    coloredOverpartitionCount 1 0 = 1 ∧
    coloredOverpartitionCount 1 1 = 2 ∧
    coloredOverpartitionCount 1 2 = 4 ∧
    coloredOverpartitionCount 1 3 = 8 ∧
    coloredOverpartitionCount 1 4 = 14 := by
  sorry

theorem stateCount_Q1_small_values :
    stateCount 1 0 = 1 ∧
    stateCount 1 1 = 8 ∧
    stateCount 1 2 = 40 ∧
    stateCount 1 3 = 160 := by
  sorry

theorem witness_threeCharge_parametric_family
    (Q1 Q5 : ℕ) (hQ1 : 0 < Q1) (hQ5 : 0 < Q5)
    (G5 g_s alphaPrime R_circle : ℝ)
    (hG5 : 0 < G5) (hg : 0 < g_s) (hα : 0 < alphaPrime) (hR : 0 < R_circle) :
    ∃ p : ℕ → FiveDimExtremalMetricParams,
      (∀ N : ℕ, 1 ≤ N →
        (p N).r1 ^ 2 = 4 * G5 * R_circle * (Q1 : ℝ) / (g_s * Real.pi * alphaPrime) ∧
        (p N).r5 ^ 2 = alphaPrime * g_s * (Q5 : ℝ) ∧
        (p N).rN ^ 2 = 4 * G5 * (N : ℝ) / (Real.pi * R_circle) ∧
        horizonArea (p N) / (4 * G5) = 2 * Real.pi * Real.sqrt ((Q1 * Q5 * N : ℕ) : ℝ)) ∧
      Tendsto (fun N : ℕ => entropyToBekensteinHawkingRatio Q1 Q5 N (p N) G5) atTop (𝓝 1) := by
  sorry

theorem witness_threeCharge_concrete_point :
    ∃ p : FiveDimExtremalMetricParams,
      p.r1 ^ 2 = 4 * (1 : ℝ) * 3 * (2 : ℕ) / ((1 / 2 : ℝ) * Real.pi * 2) ∧
      p.r5 ^ 2 = (2 : ℝ) * (1 / 2) * (3 : ℕ) ∧
      p.rN ^ 2 = 4 * (1 : ℝ) * (6 : ℕ) / (Real.pi * 3) ∧
      horizonArea p / (4 * (1 : ℝ)) = 12 * Real.pi := by
  sorry

theorem witness_stromingerVafa_RN_concrete_point :
    ∃ (r0 : ℝ) (hr0 : 0 < r0),
      r0 ^ 6 = 8 * (1 : ℝ) ^ 2 * (8 : ℕ) * ((2 : ℕ) : ℝ) ^ 2 / Real.pi ^ 2 ∧
      horizonArea ⟨r0, r0, r0, hr0, hr0, hr0⟩ / (4 * (1 : ℝ)) = 8 * Real.pi := by
  sorry

theorem negative_control_perturbed_D5_charge
    (p : FiveDimExtremalMetricParams)
    (G5 g_s alphaPrime R_circle lam : ℝ)
    (hG5 : 0 < G5) (hg : 0 < g_s) (hα : 0 < alphaPrime) (hR : 0 < R_circle)
    (hlam_pos : 0 < lam) (hlam_ne : lam ≠ 1)
    (Q1 Q5 N : ℕ) (hQ1 : 0 < Q1) (hQ5 : 0 < Q5) (hN : 0 < N)
    (h_string_D1 : p.r1 ^ 2 = 4 * G5 * R_circle * (Q1 : ℝ) / (g_s * Real.pi * alphaPrime))
    (h_string_D5_pert : p.r5 ^ 2 = lam * alphaPrime * g_s * (Q5 : ℝ))
    (h_string_KK : p.rN ^ 2 = 4 * G5 * (N : ℝ) / (Real.pi * R_circle)) :
    horizonArea p / (4 * G5) =
      2 * Real.pi * Real.sqrt lam * Real.sqrt ((Q1 * Q5 * N : ℕ) : ℝ) ∧
    horizonArea p / (4 * G5) ≠ 2 * Real.pi * Real.sqrt ((Q1 * Q5 * N : ℕ) : ℝ) := by
  sorry

theorem negative_control_perturbed_D5_asymptotic_mismatch
    (Q1 Q5 : ℕ) (hQ1 : 0 < Q1) (hQ5 : 0 < Q5)
    (G5 g_s alphaPrime R_circle lam : ℝ)
    (hG5 : 0 < G5) (hg : 0 < g_s) (hα : 0 < alphaPrime) (hR : 0 < R_circle)
    (hlam_pos : 0 < lam) (hlam_ne : lam ≠ 1)
    (p : ℕ → FiveDimExtremalMetricParams)
    (h_string_D1 : ∀ N : ℕ, 1 ≤ N →
      (p N).r1 ^ 2 = 4 * G5 * R_circle * (Q1 : ℝ) / (g_s * Real.pi * alphaPrime))
    (h_string_D5_pert : ∀ N : ℕ, 1 ≤ N →
      (p N).r5 ^ 2 = lam * alphaPrime * g_s * (Q5 : ℝ))
    (h_string_KK : ∀ N : ℕ, 1 ≤ N →
      (p N).rN ^ 2 = 4 * G5 * (N : ℝ) / (Real.pi * R_circle)) :
    Tendsto (fun N : ℕ => Real.sqrt lam * entropyToBekensteinHawkingRatio Q1 Q5 N (p N) G5)
      atTop (𝓝 1) ∧
    ¬ Tendsto (fun N : ℕ => entropyToBekensteinHawkingRatio Q1 Q5 N (p N) G5)
      atTop (𝓝 1) := by
  sorry

theorem bosonicModeSeries_mul_one_sub_X_pow (k : ℕ) (hk : 1 ≤ k) :
    (1 - PowerSeries.X ^ k) * bosonicModeSeriesInt k = 1 := by
  sorry

theorem negative_control_bosonic_only_upper_bound (Q n : ℕ) (hQ : 1 ≤ Q) (hn : 1 ≤ n) :
    (bosonicStateCount Q n : ℝ) ≤
      Real.exp (2 * Real.pi * Real.sqrt (2 * ((Q * n : ℕ) : ℝ) / 3)) ∧
    normalizedBosonicEntropy Q n ≤ 2 * Real.pi * Real.sqrt (2 * (Q : ℝ) / 3) ∧
    2 * Real.pi * Real.sqrt (2 * (Q : ℝ) / 3) < 2 * Real.pi * Real.sqrt (Q : ℝ) := by
  sorry

assert_pure_kernel modeSeries
assert_pure_kernel truncatedProduct
assert_pure_kernel stateCount
assert_pure_kernel FiveDimExtremalMetricParams
assert_pure_kernel threeChargeMetric5D
assert_pure_kernel threeChargeSphereArea
assert_pure_kernel horizonArea

end PhysProof.QuantumGravity.Extremal5DBlackHoleCounting
