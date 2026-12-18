import PhysProof.Foundations.InformationThermodynamics.LandauerErasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PhysProof.Util.AssertPureKernel

/-! Finite-Time Wasserstein-2 Landauer Bridge — Couples Reeb-Wolf bit-erasure entropy dissipation to Aurell-Proesmans quadratic optimal-transport excess work `W_2^2 / (μ τ)`. -/

namespace PhysProof.InformationThermodynamics.WassersteinLandauerBridge

open PhysProof.LandauerErasure
open PhysProof.InformationTheory

structure OverdampedErasureProtocol where
  kB : ℝ
  temp : ℝ
  mobility : ℝ
  duration : ℝ
  w2Dist : ℝ
  hkB : 0 < kB
  htemp : 0 < temp
  hmobility : 0 < mobility
  hduration : 0 < duration
  hw2_nonneg : 0 ≤ w2Dist

noncomputable def quasistaticLandauerWork (P : OverdampedErasureProtocol) : ℝ :=
  P.kB * P.temp * H fairCoin

noncomputable def transportExcessWork (P : OverdampedErasureProtocol) : ℝ :=
  P.w2Dist ^ 2 / (P.mobility * P.duration)

noncomputable def finiteTimeLandauerFloor (P : OverdampedErasureProtocol) : ℝ :=
  quasistaticLandauerWork P + transportExcessWork P

theorem transportExcessWork_nonneg (P : OverdampedErasureProtocol) :
    0 ≤ transportExcessWork P := by
  unfold transportExcessWork
  have hden : 0 < P.mobility * P.duration := mul_pos P.hmobility P.hduration
  exact div_nonneg (sq_nonneg P.w2Dist) hden.le

theorem transportExcessWork_pos_of_nontrivial_shift (P : OverdampedErasureProtocol)
    (hw2 : 0 < P.w2Dist) :
    0 < transportExcessWork P := by
  unfold transportExcessWork
  have hden : 0 < P.mobility * P.duration := mul_pos P.hmobility P.hduration
  exact div_pos (sq_pos_of_pos hw2) hden

theorem finiteTime_strictly_exceeds_quasistatic_landauer (P : OverdampedErasureProtocol)
    (hw2 : 0 < P.w2Dist) :
    P.kB * P.temp * Real.log 2 < finiteTimeLandauerFloor P := by
  unfold finiteTimeLandauerFloor quasistaticLandauerWork
  rw [H_fairCoin]
  linarith [transportExcessWork_pos_of_nontrivial_shift P hw2]

theorem speed_duration_uncertainty_product (P : OverdampedErasureProtocol) :
    P.duration * transportExcessWork P = P.w2Dist ^ 2 / P.mobility := by
  unfold transportExcessWork
  have hm : P.mobility ≠ 0 := P.hmobility.ne'
  have hτ : P.duration ≠ 0 := P.hduration.ne'
  field_simp [hm, hτ]

noncomputable def symmetricDoubleWellW2Sq (wellSeparation : ℝ) : ℝ :=
  (1 / 2 : ℝ) * 0 ^ 2 + (1 / 2 : ℝ) * wellSeparation ^ 2

theorem symmetricDoubleWell_transport_cost
    (kB temp mobility duration L : ℝ)
    (hkB : 0 < kB) (hT : 0 < temp) (hμ : 0 < mobility) (hτ : 0 < duration) (hL : 0 < L) :
    0 < kB * temp * H fairCoin ∧
    kB * temp * Real.log 2 + symmetricDoubleWellW2Sq L / (mobility * duration) =
      kB * temp * H fairCoin + L ^ 2 / (2 * mobility * duration) ∧
    0 < L ^ 2 / (2 * mobility * duration) := by
  rw [H_fairCoin]
  unfold symmetricDoubleWellW2Sq
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq : 0 < kB * temp * Real.log 2 := mul_pos (mul_pos hkB hT) hlog
  have hμ0 : mobility ≠ 0 := hμ.ne'
  have hτ0 : duration ≠ 0 := hτ.ne'
  refine ⟨hq, ?_, ?_⟩
  · field_simp [hμ0, hτ0]
    ring
  · positivity

theorem stationary_zero_transport_recovers_exact_quasistatic
    (kB temp mobility duration : ℝ)
    (hkB : 0 < kB) (hT : 0 < temp) (hμ : 0 < mobility) (hτ : 0 < duration) :
    let P : OverdampedErasureProtocol :=
      ⟨kB, temp, mobility, duration, 0, hkB, hT, hμ, hτ, le_rfl⟩
    transportExcessWork P = 0 ∧
    finiteTimeLandauerFloor P = kB * temp * Real.log 2 := by
  intro P
  simp [P, transportExcessWork, finiteTimeLandauerFloor, quasistaticLandauerWork, H_fairCoin]

assert_pure_kernel transportExcessWork_nonneg
assert_pure_kernel transportExcessWork_pos_of_nontrivial_shift
assert_pure_kernel finiteTime_strictly_exceeds_quasistatic_landauer
assert_pure_kernel speed_duration_uncertainty_product
assert_pure_kernel symmetricDoubleWell_transport_cost
assert_pure_kernel stationary_zero_transport_recovers_exact_quasistatic

end PhysProof.InformationThermodynamics.WassersteinLandauerBridge
