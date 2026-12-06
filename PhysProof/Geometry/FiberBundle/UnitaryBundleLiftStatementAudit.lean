import PhysProof.Geometry.FiberBundle.UnitaryBundleLift
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! The −ε²·F identification, statement-audited — Executes the statement audit for the road-002 target claim — "rectangleHolonomy(ε,ε) = 1 − ε²·F + O(ε³)". -/

open Set
open scoped NNReal

namespace PhysProof
namespace UnitaryBundleLift

namespace StatementAudit

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
  [StarRing 𝔸] [StarModule ℝ 𝔸] [ContinuousStar 𝔸]

def ConstIdentification (a b F : 𝔸) (K : ℝ) : Prop :=
  ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
    ‖rectHolonomy a b ε ε - (1 - (ε ^ 2) • F)‖ ≤ K * ε ^ 3

def constF (a b : 𝔸) : 𝔸 := a * b - b * a

theorem identification_existential_gameable (H : 𝔸) {ε : ℝ} (hε : 0 < ε)
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ F : 𝔸, ‖H - (1 - (ε ^ 2) • F)‖ ≤ K * ε ^ 3 := by
  refine ⟨(ε ^ 2)⁻¹ • ((1 : 𝔸) - H), ?_⟩
  have hε2 : (ε : ℝ) ^ 2 ≠ 0 := by positivity
  have hsolve : (ε ^ 2) • ((ε ^ 2)⁻¹ • ((1 : 𝔸) - H)) = (1 : 𝔸) - H := by
    rw [smul_smul, mul_inv_cancel₀ hε2, one_smul]
  rw [hsolve, sub_sub_cancel, sub_self, norm_zero]
  positivity

theorem constIdentification_K_nonneg {a b F : 𝔸} {K : ℝ}
    (h : ConstIdentification a b F K) : 0 ≤ K := by
  have h1 := h 1 zero_le_one le_rfl
  have h0 : (0 : ℝ) ≤ ‖rectHolonomy a b 1 1 - (1 - ((1 : ℝ) ^ 2) • F)‖ :=
    norm_nonneg _
  nlinarith

theorem constIdentification_F_unique {a b F F' : 𝔸} {K K' : ℝ}
    (h : ConstIdentification a b F K) (h' : ConstIdentification a b F' K') :
    F = F' := by
  have hK : 0 ≤ K := constIdentification_K_nonneg h
  have hK' : 0 ≤ K' := constIdentification_K_nonneg h'
  have key : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ‖F' - F‖ ≤ (K + K') * ε := by
    intro ε hε hε1
    have h1 := h ε hε.le hε1
    have h2 := h' ε hε.le hε1
    have hdiff : (ε ^ 2) • (F' - F)
        = (rectHolonomy a b ε ε - (1 - (ε ^ 2) • F'))
          - (rectHolonomy a b ε ε - (1 - (ε ^ 2) • F)) := by
      rw [smul_sub]; abel
    have hnorm : ‖(ε ^ 2) • (F' - F)‖ ≤ K' * ε ^ 3 + K * ε ^ 3 := by
      rw [hdiff]
      exact (norm_sub_le _ _).trans (add_le_add h2 h1)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) < ε ^ 2)]
      at hnorm
    have hε2 : (0 : ℝ) < ε ^ 2 := by positivity
    have hmul : ‖F' - F‖ * ε ^ 2 ≤ ((K + K') * ε) * ε ^ 2 := by nlinarith
    exact le_of_mul_le_mul_right hmul hε2
  have hle : ‖F' - F‖ ≤ 0 := by
    refine le_of_forall_pos_le_add (fun δ hδ => ?_)
    by_cases hC : (K + K') ≤ 0
    · have := key 1 one_pos le_rfl
      nlinarith
    · push_neg at hC
      set ε : ℝ := min 1 (δ / (K + K')) with hεdef
      have hεpos : 0 < ε := lt_min one_pos (div_pos hδ hC)
      have hε1 : ε ≤ 1 := min_le_left _ _
      have hstep := key ε hεpos hε1
      have hbound : (K + K') * ε ≤ δ := by
        have hεδ : ε ≤ δ / (K + K') := min_le_right _ _
        calc (K + K') * ε ≤ (K + K') * (δ / (K + K')) :=
              mul_le_mul_of_nonneg_left hεδ hC.le
          _ = δ := by field_simp
      linarith
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp hle)).symm

theorem constF_quat_ne_neg :
    constF quatI quatJ ≠ -constF quatI quatJ := by
  intro h
  apply quat_curvature_ne_zero
  have h2 : (2 : ℝ) • constF quatI quatJ = 0 := by
    rw [two_smul]
    calc constF quatI quatJ + constF quatI quatJ
        = constF quatI quatJ + -constF quatI quatJ := by rw [← h]
      _ = 0 := add_neg_cancel _
  have := smul_eq_zero.mp h2
  rcases this with h20 | hF0
  · norm_num at h20
  · exact hF0

theorem sign_dichotomy :
    ¬ (∃ K K' : ℝ,
        ConstIdentification quatI quatJ (constF quatI quatJ) K
          ∧ ConstIdentification quatI quatJ (-constF quatI quatJ) K') := by
  rintro ⟨K, K', h, h'⟩
  exact constF_quat_ne_neg (constIdentification_F_unique h h')

noncomputable def rampShear (c : 𝔸) (hc : star c = -c) : PlanarConnection 𝔸 where
  A₁ := fun _ t => (max (min t 1) 0) • c
  A₂ := fun _ _ => 0
  bd := ‖c‖₊
  bd₁ := by
    intro s t
    rw [nnnorm_smul]
    apply mul_le_of_le_one_left zero_le
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, NNReal.coe_one,
      abs_of_nonneg (le_max_right _ _)]
    exact max_le (min_le_right t 1) zero_le_one
  bd₂ := by intro _ _; simp
  cont₁ := by
    have : Continuous fun p : ℝ × ℝ => (max (min p.2 1) 0) • c :=
      ((continuous_snd.min continuous_const).max continuous_const).smul
        continuous_const
    convert this using 1 <;> rfl
  cont₂ := continuous_const
  anti₁ := by
    intro s t
    rw [star_smul, star_trivial, hc, smul_neg]
  anti₂ := by intro _ _; simp

theorem rampShear_firstOrderTerm (c : 𝔸) (hc : star c = -c)
    {S T : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    (rampShear c hc).firstOrderTerm S T = (S * T) • c := by
  have hrampT : max (min T 1) 0 = T := by
    rw [min_eq_left hT1, max_eq_left hT0]
  have hramp0 : max (min (0 : ℝ) 1) 0 = (0 : ℝ) := by norm_num
  simp only [PlanarConnection.firstOrderTerm, rampShear, hrampT, hramp0,
    zero_smul, sub_zero, sub_self]
  rw [intervalIntegral.integral_const, intervalIntegral.integral_zero,
    sub_zero, sub_zero, smul_smul]

theorem richModel_nondegenerate :
    constF quatI quatJ ≠ 0
      ∧ rectHolonomy quatI quatJ (Real.pi / 2) (Real.pi / 2) ≠ 1 :=
  ⟨quat_curvature_ne_zero, rectHolonomy_quatI_quatJ_ne_one⟩

theorem constIdentification_flat {a b : 𝔸} (h : Commute a b) :
    ConstIdentification a b 0 0 := by
  intro ε hε0 hε1
  rw [rectHolonomy_eq_one_of_commute h, smul_zero, sub_zero, sub_self,
    norm_zero, zero_mul]

def ThirdOrderDemand : Prop :=
  ∃ K : ℝ, ConstIdentification quatI quatJ (constF quatI quatJ) K

theorem regime_excludes_exact_instance :
    rectHolonomy quatI quatJ (Real.pi / 2) (Real.pi / 2) = -1
      ∧ (1 : ℝ) < Real.pi / 2 :=
  quatSquare_exact_but_out_of_range

theorem statement_audit_summary :
    (∃ F : Quaternion ℝ, ‖(1 : Quaternion ℝ) - (1 - (((1:ℝ)/2) ^ 2) • F)‖
        ≤ 1 * ((1:ℝ)/2) ^ 3)
      ∧ (¬ ∃ K K' : ℝ,
          ConstIdentification quatI quatJ (constF quatI quatJ) K
            ∧ ConstIdentification quatI quatJ (-constF quatI quatJ) K')
      ∧ (constF quatI quatJ ≠ 0)
      ∧ ConstIdentification (1 : Quaternion ℝ) 1 0 0 :=
  ⟨identification_existential_gameable (1 : Quaternion ℝ) (by norm_num)
      (by norm_num),
    sign_dichotomy, quat_curvature_ne_zero,
    constIdentification_flat (Commute.refl 1)⟩

example : max (min (0.7 : ℝ) 1) 0 = 0.7 := by norm_num
example : max (min (0 : ℝ) 1) 0 = 0 := by norm_num

end StatementAudit

end UnitaryBundleLift
end PhysProof

namespace PhysProof.UnitaryBundleLift
assert_no_sorry StatementAudit.identification_existential_gameable
assert_no_sorry StatementAudit.constIdentification_F_unique
assert_no_sorry StatementAudit.sign_dichotomy
assert_no_sorry StatementAudit.rampShear_firstOrderTerm
assert_no_sorry StatementAudit.constIdentification_flat
assert_no_sorry StatementAudit.statement_audit_summary
end PhysProof.UnitaryBundleLift

namespace PhysProof.UnitaryBundleLift.StatementAudit
assert_pure_kernel identification_existential_gameable
assert_pure_kernel constIdentification_F_unique
assert_pure_kernel sign_dichotomy
assert_pure_kernel rampShear_firstOrderTerm
assert_pure_kernel constIdentification_flat
assert_pure_kernel statement_audit_summary
end PhysProof.UnitaryBundleLift.StatementAudit
