import PhysProof.Geometry.FiberBundle.HolonomyIdentification
import Mathlib.Analysis.Normed.Algebra.QuaternionExponential
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! The quaternion plaquette, exactly — road-002 U6c — the exact norm of the quaternion group commutator. -/

namespace PhysProof
namespace UnitaryBundleLift
namespace Identification

open Set

private theorem sin_abs_div_mul (S : ℝ) : Real.sin |S| / |S| * S = Real.sin S := by
  rcases eq_or_ne S 0 with h | h
  · simp [h]
  · by_cases hS : 0 ≤ S
    · rw [abs_of_nonneg hS, div_mul_cancel₀ _ h]
    · push_neg at hS
      rw [abs_of_neg hS, Real.sin_neg, neg_div_neg_eq, div_mul_cancel₀ _ h]

theorem exp_smul_quatI (S : ℝ) :
    NormedSpace.exp (S • quatI) = ⟨Real.cos S, Real.sin S, 0, 0⟩ := by
  have hre : (S • quatI).re = 0 := by simp [quatI]
  have hnorm : ‖S • quatI‖ = |S| := by
    rw [norm_smul, norm_quatI, mul_one, Real.norm_eq_abs]
  rw [Quaternion.exp_of_re_eq_zero _ hre, hnorm]
  have hsin := sin_abs_div_mul S
  ext <;> simp [quatI, Real.cos_abs, hsin, mul_comm] <;> ring_nf <;>
    simp [hsin, mul_comm]

theorem exp_smul_quatJ (T : ℝ) :
    NormedSpace.exp (T • quatJ) = ⟨Real.cos T, 0, Real.sin T, 0⟩ := by
  have hre : (T • quatJ).re = 0 := by simp [quatJ]
  have hnorm : ‖T • quatJ‖ = |T| := by
    rw [norm_smul, norm_quatJ, mul_one, Real.norm_eq_abs]
  rw [Quaternion.exp_of_re_eq_zero _ hre, hnorm]
  have hsin := sin_abs_div_mul T
  ext <;> simp [quatJ, Real.cos_abs, hsin, mul_comm] <;> ring_nf <;>
    simp [hsin, mul_comm]

theorem exp_neg_smul_quatI (S : ℝ) :
    NormedSpace.exp (-(S • quatI)) = ⟨Real.cos S, -Real.sin S, 0, 0⟩ := by
  rw [← neg_smul, exp_smul_quatI, Real.cos_neg, Real.sin_neg]

theorem exp_neg_smul_quatJ (T : ℝ) :
    NormedSpace.exp (-(T • quatJ)) = ⟨Real.cos T, 0, -Real.sin T, 0⟩ := by
  rw [← neg_smul, exp_smul_quatJ, Real.cos_neg, Real.sin_neg]

theorem rectHolonomy_quat_eq (S T : ℝ) :
    rectHolonomy quatI quatJ S T
      = ⟨1 - 2 * Real.sin S ^ 2 * Real.sin T ^ 2,
          -(2 * Real.sin S * Real.cos S * Real.sin T ^ 2),
          2 * Real.sin S ^ 2 * Real.sin T * Real.cos T,
          -(2 * Real.sin S * Real.cos S * Real.sin T * Real.cos T)⟩ := by
  rw [rectHolonomy, exp_smul_quatJ, exp_smul_quatI, exp_neg_smul_quatJ,
    exp_neg_smul_quatI]
  have hS := Real.sin_sq_add_cos_sq S
  have hT := Real.sin_sq_add_cos_sq T
  have hcS : Real.cos S ^ 2 = 1 - Real.sin S ^ 2 := by linarith
  have hcT : Real.cos T ^ 2 = 1 - Real.sin T ^ 2 := by linarith
  have hre : Real.cos T ^ 2 * Real.cos S ^ 2 + Real.cos T ^ 2 * Real.sin S ^ 2
      + Real.cos S ^ 2 * Real.sin T ^ 2 - Real.sin T ^ 2 * Real.sin S ^ 2
      = 1 - Real.sin T ^ 2 * Real.sin S ^ 2 * 2 := by
    rw [hcS, hcT]; ring
  ext <;> try simp
  all_goals try ring
  all_goals try linarith [hre]
  all_goals nlinarith [hre, hS, hT]

theorem rectHolonomy_quat_sub_one_eq (S T : ℝ) :
    rectHolonomy quatI quatJ S T - 1
      = ⟨-(2 * Real.sin S ^ 2 * Real.sin T ^ 2),
          -(2 * Real.sin S * Real.cos S * Real.sin T ^ 2),
          2 * Real.sin S ^ 2 * Real.sin T * Real.cos T,
          -(2 * Real.sin S * Real.cos S * Real.sin T * Real.cos T)⟩ := by
  have h1re : (1 : Quaternion ℝ).re = 1 := rfl
  have h1i : (1 : Quaternion ℝ).imI = 0 := rfl
  have h1j : (1 : Quaternion ℝ).imJ = 0 := rfl
  have h1k : (1 : Quaternion ℝ).imK = 0 := rfl
  rw [rectHolonomy_quat_eq]
  ext <;> simp [h1re, h1i, h1j, h1k] <;> ring

theorem norm_rectHolonomy_quat_sub_one (S T : ℝ) :
    ‖rectHolonomy quatI quatJ S T - 1‖ = 2 * |Real.sin S| * |Real.sin T| := by
  have hS := Real.sin_sq_add_cos_sq S
  have hT := Real.sin_sq_add_cos_sq T
  have hnn : (0 : ℝ) ≤ 2 * |Real.sin S| * |Real.sin T| := by positivity
  have habs : (2 * |Real.sin S| * |Real.sin T|) * (2 * |Real.sin S| * |Real.sin T|)
      = 4 * Real.sin S ^ 2 * Real.sin T ^ 2 := by
    have h1 : |Real.sin S| * |Real.sin S| = Real.sin S ^ 2 := by
      rw [← abs_mul, abs_mul_self, sq]
    have h2 : |Real.sin T| * |Real.sin T| = Real.sin T ^ 2 := by
      rw [← abs_mul, abs_mul_self, sq]
    nlinarith [h1, h2]
  have hsq : Quaternion.normSq (rectHolonomy quatI quatJ S T - 1)
      = (2 * |Real.sin S| * |Real.sin T|) * (2 * |Real.sin S| * |Real.sin T|) := by
    rw [rectHolonomy_quat_sub_one_eq, Quaternion.normSq_def', habs]
    linear_combination
      (4 * Real.sin S ^ 2 * Real.sin T ^ 2 * (Real.sin T ^ 2 + Real.cos T ^ 2)) * hS
        + (4 * Real.sin S ^ 2 * Real.sin T ^ 2) * hT
  have hkey := Quaternion.normSq_eq_norm_mul_self (rectHolonomy quatI quatJ S T - 1)
  rw [hsq] at hkey
  nlinarith [norm_nonneg (rectHolonomy quatI quatJ S T - 1), hnn, hkey]

theorem constF_quat_eq : StatementAudit.constF quatI quatJ = ⟨0, 0, 0, 2⟩ := by
  ext <;> simp [StatementAudit.constF, quatI, quatJ] <;> norm_num

theorem norm_constF_quat : ‖StatementAudit.constF quatI quatJ‖ = 2 := by
  have hsq : Quaternion.normSq (StatementAudit.constF quatI quatJ) = 2 * 2 := by
    rw [constF_quat_eq, Quaternion.normSq_def']; norm_num
  have hkey := Quaternion.normSq_eq_norm_mul_self (StatementAudit.constF quatI quatJ)
  rw [hsq] at hkey
  nlinarith [norm_nonneg (StatementAudit.constF quatI quatJ), hkey]

theorem plaquette_quat_lower_bound {S T : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1)
    (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    8 / Real.pi ^ 2 * (S * T) ≤ ‖rectHolonomy quatI quatJ S T - 1‖ := by
  have hpi : (1 : ℝ) ≤ Real.pi / 2 := by
    nlinarith [Real.pi_gt_three]
  have hSs : 2 / Real.pi * S ≤ Real.sin S := Real.mul_le_sin hS0 (hS1.trans hpi)
  have hTs : 2 / Real.pi * T ≤ Real.sin T := Real.mul_le_sin hT0 (hT1.trans hpi)
  have hSa : 2 / Real.pi * S ≤ |Real.sin S| := hSs.trans (le_abs_self _)
  have hTa : 2 / Real.pi * T ≤ |Real.sin T| := hTs.trans (le_abs_self _)
  have hSnn : (0 : ℝ) ≤ 2 / Real.pi * S := by positivity
  have hTnn : (0 : ℝ) ≤ 2 / Real.pi * T := by positivity
  rw [norm_rectHolonomy_quat_sub_one]
  have hprod : (2 / Real.pi * S) * (2 / Real.pi * T) ≤ |Real.sin S| * |Real.sin T| :=
    mul_le_mul hSa hTa hTnn (abs_nonneg _)
  have hpipos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hexp : (2 / Real.pi * S) * (2 / Real.pi * T) = 4 / Real.pi ^ 2 * (S * T) := by
    field_simp; ring
  rw [hexp] at hprod
  calc 8 / Real.pi ^ 2 * (S * T) = 2 * (4 / Real.pi ^ 2 * (S * T)) := by ring
    _ ≤ 2 * (|Real.sin S| * |Real.sin T|) := by linarith
    _ = 2 * |Real.sin S| * |Real.sin T| := by ring

theorem rectHolonomy_quat_eq_one_iff (S T : ℝ) :
    rectHolonomy quatI quatJ S T = 1 ↔ Real.sin S = 0 ∨ Real.sin T = 0 := by
  rw [← sub_eq_zero, ← norm_eq_zero, norm_rectHolonomy_quat_sub_one]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h2
    · rcases mul_eq_zero.mp h1 with h3 | h4
      · norm_num at h3
      · exact Or.inl (abs_eq_zero.mp h4)
    · exact Or.inr (abs_eq_zero.mp h2)
  · rintro (h | h) <;> simp [h]

end Identification
end UnitaryBundleLift
end PhysProof

namespace PhysProof.UnitaryBundleLift.Identification
assert_no_sorry exp_smul_quatI
assert_no_sorry exp_smul_quatJ
assert_no_sorry rectHolonomy_quat_eq
assert_no_sorry rectHolonomy_quat_sub_one_eq
assert_no_sorry norm_rectHolonomy_quat_sub_one
assert_no_sorry rectHolonomy_quat_eq_one_iff
assert_no_sorry plaquette_quat_lower_bound
assert_no_sorry norm_constF_quat
assert_no_sorry constF_quat_eq
end PhysProof.UnitaryBundleLift.Identification

namespace PhysProof.UnitaryBundleLift.Identification
assert_pure_kernel exp_smul_quatI
assert_pure_kernel exp_smul_quatJ
assert_pure_kernel rectHolonomy_quat_eq
assert_pure_kernel rectHolonomy_quat_sub_one_eq
assert_pure_kernel norm_rectHolonomy_quat_sub_one
assert_pure_kernel rectHolonomy_quat_eq_one_iff
assert_pure_kernel plaquette_quat_lower_bound
assert_pure_kernel norm_constF_quat
assert_pure_kernel constF_quat_eq
end PhysProof.UnitaryBundleLift.Identification
