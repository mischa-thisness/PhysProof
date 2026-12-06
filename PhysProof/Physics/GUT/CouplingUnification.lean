import Mathlib.Tactic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Rat
import PhysProof.Physics.GUT.StandardModelGroup
import PhysProof.Physics.GUT.GeorgiGlashow
import PhysProof.Linter

/-! Coupling Unification — Running gauge coupling constants and the grand unification prediction — the three SM couplings converge at M_GUT. -/

noncomputable section

open Real

namespace PhysProof

structure BetaCoefficients where
  b1 : ℚ
  b2 : ℚ
  b3 : ℚ

def betaCoeff_SM : BetaCoefficients where
  b1 := -41/10
  b2 := 19/6
  b3 := 7

theorem su3_asymptotically_free : betaCoeff_SM.b3 > 0 := by
  simp [betaCoeff_SM]

theorem su2_asymptotically_free : betaCoeff_SM.b2 > 0 := by
  simp [betaCoeff_SM]

theorem u1_not_asymptotically_free : betaCoeff_SM.b1 < 0 := by
  norm_num [betaCoeff_SM]

def betaCoeff_MSSM : BetaCoefficients where
  b1 := -33/5
  b2 := -1
  b3 := 3

def runningCouplingInverse (α_inv_0 : ℝ) (b : ℝ) (μ μ₀ : ℝ) : ℝ :=
  α_inv_0 + b / (2 * Real.pi) * Real.log (μ / μ₀)

structure MeasuredCouplings where
  α1_inv : ℝ
  α2_inv : ℝ
  α3_inv : ℝ
  M_Z    : ℝ

def measuredCouplings : MeasuredCouplings where
  α1_inv := 59.0
  α2_inv := 29.57
  α3_inv := 8.5
  M_Z    := 91.19

def unification_condition (betas : BetaCoefficients) (mc : MeasuredCouplings) (M_GUT : ℝ) : Prop :=
  let α1_inv_GUT := runningCouplingInverse mc.α1_inv betas.b1 M_GUT mc.M_Z
  let α2_inv_GUT := runningCouplingInverse mc.α2_inv betas.b2 M_GUT mc.M_Z
  let α3_inv_GUT := runningCouplingInverse mc.α3_inv betas.b3 M_GUT mc.M_Z
  α1_inv_GUT = α2_inv_GUT ∧ α2_inv_GUT = α3_inv_GUT

def weinbergAngle_running (α1_inv α2_inv : ℝ) : ℝ :=
  3 * α2_inv / (5 * α1_inv + 3 * α2_inv)

theorem weinbergAngle_at_GUT (α_inv : ℝ) (hα : α_inv > 0) :
    weinbergAngle_running α_inv α_inv = 3 / 8 := by
  have hden : (5 : ℝ) * α_inv + 3 * α_inv ≠ 0 := by positivity
  unfold weinbergAngle_running
  rw [div_eq_div_iff hden (by norm_num : (8 : ℝ) ≠ 0)]
  ring

theorem weinbergAngle_running_MZ_band :
    weinbergAngle_running 59.0 29.57 ∈ Set.Icc ((231 : ℝ) / 1000) ((2315 : ℝ) / 10000) := by
  rw [Set.mem_Icc]
  constructor <;> norm_num [weinbergAngle_running]

theorem weinbergAngle_running_eq_GUT (α_inv : ℝ) (hα : α_inv > 0) :
    weinbergAngle_running α_inv α_inv = (weinbergAngle_GUT : ℝ) := by
  rw [weinbergAngle_at_GUT α_inv hα]
  norm_num [weinbergAngle_GUT]

def gutScale_estimate : ℝ := 2e16

def protonLifetime_from_gut (M_GUT α_GUT m_p : ℝ) : ℝ :=
  M_GUT ^ 4 / (α_GUT ^ 2 * m_p ^ 5)

theorem protonLifetime_scaling_eq_from_gut (M_X α_GUT m_p : ℝ)
    (hM : 0 < M_X) (hα : 0 < α_GUT) (hm : 0 < m_p) :
    protonLifetime_scaling M_X α_GUT m_p hM hα hm
      = protonLifetime_from_gut M_X α_GUT m_p := rfl

theorem sm_couplings_do_not_unify :
    ∀ M : ℝ, ¬ unification_condition betaCoeff_SM measuredCouplings M := by
  intro M h
  unfold unification_condition runningCouplingInverse at h
  simp only [betaCoeff_SM, measuredCouplings] at h
  obtain ⟨h1, h2⟩ := h
  push_cast at h1 h2
  have h2π : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  field_simp at h1 h2
  nlinarith [Real.pi_pos, h1, h2]

theorem mssm_couplings_do_not_unify_exactly :
    ∀ M : ℝ, ¬ unification_condition betaCoeff_MSSM measuredCouplings M := by
  intro M h
  unfold unification_condition runningCouplingInverse at h
  simp only [betaCoeff_MSSM, measuredCouplings] at h
  obtain ⟨h1, h2⟩ := h
  push_cast at h1 h2
  have h2π : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  field_simp at h1 h2
  nlinarith [Real.pi_pos, h1, h2]

theorem mssm_crossing_scales_agree :
    |(measuredCouplings.α1_inv - measuredCouplings.α2_inv) /
        ((betaCoeff_MSSM.b2 : ℝ) - (betaCoeff_MSSM.b1 : ℝ)) -
      (measuredCouplings.α2_inv - measuredCouplings.α3_inv) /
        ((betaCoeff_MSSM.b3 : ℝ) - (betaCoeff_MSSM.b2 : ℝ))| <
    (1 / 200) * ((measuredCouplings.α2_inv - measuredCouplings.α3_inv) /
        ((betaCoeff_MSSM.b3 : ℝ) - (betaCoeff_MSSM.b2 : ℝ))) := by
  simp only [betaCoeff_MSSM, measuredCouplings]
  push_cast
  rw [abs_lt]
  constructor <;> norm_num

theorem sm_crossing_scales_disagree :
    (1 / 4) * ((measuredCouplings.α2_inv - measuredCouplings.α3_inv) /
        ((betaCoeff_SM.b3 : ℝ) - (betaCoeff_SM.b2 : ℝ))) <
    |(measuredCouplings.α1_inv - measuredCouplings.α2_inv) /
        ((betaCoeff_SM.b2 : ℝ) - (betaCoeff_SM.b1 : ℝ)) -
      (measuredCouplings.α2_inv - measuredCouplings.α3_inv) /
        ((betaCoeff_SM.b3 : ℝ) - (betaCoeff_SM.b2 : ℝ))| := by
  simp only [betaCoeff_SM, measuredCouplings]
  push_cast
  rw [lt_abs]
  right
  norm_num

end PhysProof
