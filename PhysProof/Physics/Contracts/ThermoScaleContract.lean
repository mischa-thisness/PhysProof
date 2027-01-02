import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import PhysProof.Foundations.InformationThermodynamics.LandauerErasure
import PhysProof.Foundations.InformationThermodynamics.WassersteinLandauerBridge
import PhysProof.Physics.Contracts.ScaleCovariance
import PhysProof.Util.AssertPureKernel

/-! Thermodynamic Dimensional Scaling Contract — Proves SI energy scale covariance (M L^2 T^-2) of WassersteinLandauerBridge.finiteTimeLandauerFloor and shows omitting k_B T from H(fairCoin) + transportExcessWork breaks scale covariance. -/

set_option linter.style.longLine false
set_option genInjectivity false
set_option genSizeOfSpec false

namespace PhysProof.Physics.Contracts.ThermoScaleContract

open PhysProof.InformationTheory
open PhysProof.LandauerErasure
open PhysProof.InformationThermodynamics.WassersteinLandauerBridge
open PhysProof.Physics.Contracts.ScaleCovariance

noncomputable section

open scoped Classical

def siEnergyDim : DimVec
  | .mass => 1
  | .length => 2
  | .time => -2
  | .temperature => 0
  | .charge => 0

def scaleOverdampedProtocol (lam : BaseDim → ℝ) (hpos : ∀ b, 0 < lam b)
    (P : OverdampedErasureProtocol) : OverdampedErasureProtocol where
  kB := (lam .mass * (lam .length) ^ 2 / ((lam .time) ^ 2 * lam .temperature)) * P.kB
  temp := lam .temperature * P.temp
  mobility := (lam .time / lam .mass) * P.mobility
  duration := lam .time * P.duration
  w2Dist := lam .length * P.w2Dist
  hkB := mul_pos (div_pos (mul_pos (hpos .mass) (sq_pos_of_pos (hpos .length)))
    (mul_pos (sq_pos_of_pos (hpos .time)) (hpos .temperature))) P.hkB
  htemp := mul_pos (hpos .temperature) P.htemp
  hmobility := mul_pos (div_pos (hpos .time) (hpos .mass)) P.hmobility
  hduration := mul_pos (hpos .time) P.hduration
  hw2_nonneg := mul_nonneg (hpos .length).le P.hw2_nonneg

def scaleProtocolTotal (lam : BaseDim → ℝ) (P : OverdampedErasureProtocol) :
    OverdampedErasureProtocol :=
  if h : ∀ b, 0 < lam b then scaleOverdampedProtocol lam h P else P

private theorem scaleFactor_siEnergy_mul (lam : BaseDim → ℝ) (hpos : ∀ b, 0 < lam b) :
    scaleFactor lam siEnergyDim * (lam .time) ^ 2 = lam .mass * (lam .length) ^ 2 := by
  unfold scaleFactor allBaseDims siEnergyDim
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  have h1 : (lam .mass) ^ (((1 : ℚ) : ℝ)) = lam .mass := by simp
  have h2 : (lam .length) ^ (((2 : ℚ) : ℝ)) = (lam .length) ^ 2 := by
    rw [show ((2 : ℚ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h3 : (lam .time) ^ (((-2 : ℚ) : ℝ)) = ((lam .time) ^ 2)⁻¹ := by
    have hcast : (((-2 : ℚ) : ℝ)) = -((2 : ℕ) : ℝ) := by norm_num
    rw [hcast, Real.rpow_neg (hpos .time).le, Real.rpow_natCast]
  have h4 : (lam .temperature) ^ (((0 : ℚ) : ℝ)) = 1 := by simp
  have h5 : (lam .charge) ^ (((0 : ℚ) : ℝ)) = 1 := by simp
  rw [h1, h2, h3, h4, h5]
  field_simp [(hpos .time).ne']

theorem transportExcessWork_scaleCovariant :
    ScaleCovariant scaleProtocolTotal transportExcessWork siEnergyDim := by
  intro lam hpos P
  have hsc : scaleProtocolTotal lam P = scaleOverdampedProtocol lam hpos P := by
    simp [scaleProtocolTotal, hpos]
  have hsf : scaleFactor lam siEnergyDim = lam .mass * (lam .length) ^ 2 / (lam .time) ^ 2 := by
    exact eq_div_of_mul_eq (pow_ne_zero 2 (hpos .time).ne') (scaleFactor_siEnergy_mul lam hpos)
  rw [hsc, hsf]
  unfold transportExcessWork scaleOverdampedProtocol
  dsimp only
  have hm : lam .mass ≠ 0 := (hpos .mass).ne'
  have ht : lam .time ≠ 0 := (hpos .time).ne'
  have hmob : P.mobility ≠ 0 := P.hmobility.ne'
  have hdur : P.duration ≠ 0 := P.hduration.ne'
  field_simp [hm, ht, hmob, hdur]

theorem quasistaticLandauerWork_scaleCovariant :
    ScaleCovariant scaleProtocolTotal quasistaticLandauerWork siEnergyDim := by
  intro lam hpos P
  have hsc : scaleProtocolTotal lam P = scaleOverdampedProtocol lam hpos P := by
    simp [scaleProtocolTotal, hpos]
  have hsf : scaleFactor lam siEnergyDim = lam .mass * (lam .length) ^ 2 / (lam .time) ^ 2 := by
    exact eq_div_of_mul_eq (pow_ne_zero 2 (hpos .time).ne') (scaleFactor_siEnergy_mul lam hpos)
  rw [hsc, hsf]
  unfold quasistaticLandauerWork scaleOverdampedProtocol
  dsimp only
  have hT : lam .temperature ≠ 0 := (hpos .temperature).ne'
  have ht : lam .time ≠ 0 := (hpos .time).ne'
  field_simp [hT, ht]

theorem finiteTimeLandauerFloor_scaleCovariant :
    ScaleCovariant scaleProtocolTotal finiteTimeLandauerFloor siEnergyDim :=
  scaleCovariant_add_same_dim quasistaticLandauerWork_scaleCovariant
    transportExcessWork_scaleCovariant

theorem bare_entropy_plus_transportExcessWork_not_scaleCovariant :
    ¬ ∃ d : DimVec, ScaleCovariant scaleProtocolTotal
      (fun P => H fairCoin + transportExcessWork P) d := by
  have hH : ScaleCovariant scaleProtocolTotal (fun _ => H fairCoin) dimZero := by
    intro lam _ _
    simp [scaleFactor_zero]
  have hne : dimZero ≠ siEnergyDim := by
    intro h
    have hm := congrFun h .mass
    norm_num [dimZero, siEnergyDim] at hm
  let P0 : OverdampedErasureProtocol :=
    { kB := 1, temp := 1, mobility := 1, duration := 1, w2Dist := 1,
      hkB := by norm_num, htemp := by norm_num, hmobility := by norm_num,
      hduration := by norm_num, hw2_nonneg := by norm_num }
  have hHne : H fairCoin ≠ 0 := by
    rw [H_fairCoin]
    exact (Real.log_pos (by norm_num)).ne'
  have hWne : transportExcessWork P0 ≠ 0 := by
    unfold transportExcessWork
    norm_num [P0]
  exact scaleCovariant_add_distinct_dim_impossible hH transportExcessWork_scaleCovariant hne
    ⟨P0, hHne, hWne⟩

assert_pure_kernel transportExcessWork_scaleCovariant
assert_pure_kernel quasistaticLandauerWork_scaleCovariant
assert_pure_kernel finiteTimeLandauerFloor_scaleCovariant
assert_pure_kernel bare_entropy_plus_transportExcessWork_not_scaleCovariant

end

end PhysProof.Physics.Contracts.ThermoScaleContract
