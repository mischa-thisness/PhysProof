import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Topology.Instances.Matrix
import PhysProof.Algebra.LieGroup.MatrixLieGroup
import PhysProof.Algebra.LieGroup.CompactSimple
import PhysProof.Algebra.LieGroup.Representations
import PhysProof.Linter
import Mathlib.Util.AssertNoSorry

/-! Standard Model Gauge Group — Formalizes SU(3) × SU(2) × U(1) and its Z₆ quotient as the foundation for GUT embeddings. -/

noncomputable section

open Matrix Circle Complex

namespace PhysProof

abbrev SMNaiveGroup : Type :=
  Matrix.specialUnitaryGroup (Fin 3) ℂ ×
  Matrix.specialUnitaryGroup (Fin 2) ℂ ×
  ↥(Subgroup.zpowers (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / 6))
    (Complex.exp_ne_zero _)))

def StandardModelGroup : Type :=
  Matrix.specialUnitaryGroup (Fin 3) ℂ ×
  Matrix.specialUnitaryGroup (Fin 2) ℂ ×
  Circle

instance : Group (StandardModelGroup) := by
  unfold StandardModelGroup
  infer_instance

instance : TopologicalSpace (StandardModelGroup) := by
  unfold StandardModelGroup
  infer_instance

def smKernelGenerator : StandardModelGroup := by
  refine (⟨?_, ?_⟩, ⟨?_, ?_⟩, Circle.exp (Real.pi / 3))
  ·
    exact Complex.exp (2 * Real.pi * Complex.I / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
  ·
    rw [Matrix.mem_specialUnitaryGroup_iff]
    constructor
    ·
      rw [Matrix.mem_unitaryGroup_iff']
      simp only [star_smul, star_one]
      rw [smul_mul_smul_comm, mul_one]
      suffices h : star (Complex.exp (2 * ↑Real.pi * Complex.I / 3)) *
             Complex.exp (2 * ↑Real.pi * Complex.I / 3) = 1 by
        rw [h, one_smul]
      have : 2 * (Real.pi : ℂ) * Complex.I / 3 = ↑(2 * Real.pi / 3) * Complex.I := by
        push_cast; ring
      rw [this, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      rw [show (starRingEnd ℂ) (↑(2 * Real.pi / 3) * Complex.I) +
          ↑(2 * Real.pi / 3) * Complex.I = 0 by
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat,
          map_inv₀, map_natCast]; ring]
      exact Complex.exp_zero
    ·
      simp only [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
      rw [← Complex.exp_nat_mul]
      push_cast
      rw [show (3 : ℂ) * (2 * ↑Real.pi * Complex.I / 3) = 2 * ↑Real.pi * Complex.I by ring]
      rw [show (2 : ℂ) * ↑Real.pi * Complex.I = ↑(2 * Real.pi) * Complex.I by push_cast; ring]
      rw [Complex.exp_mul_I]
      simp [Complex.cos_two_pi, Complex.sin_two_pi]
  ·
    exact -(1 : Matrix (Fin 2) (Fin 2) ℂ)
  ·
    rw [Matrix.mem_specialUnitaryGroup_iff]
    constructor
    ·
      rw [Matrix.mem_unitaryGroup_iff']
      simp [star_neg, star_one]
    ·
      simp [Matrix.det_neg, Matrix.det_one, Fintype.card_fin]

def SMKernel : Subgroup StandardModelGroup :=
  Subgroup.zpowers smKernelGenerator

private theorem smKernelGenerator_comm (g : StandardModelGroup) :
    g * smKernelGenerator = smKernelGenerator * g := by
  show (g.1 * smKernelGenerator.1, g.2 * smKernelGenerator.2) =
       (smKernelGenerator.1 * g.1, smKernelGenerator.2 * g.2)
  congr 1
  · apply Subtype.ext; simp only [Submonoid.coe_mul]
    rw [show (smKernelGenerator.1 : Matrix (Fin 3) (Fin 3) ℂ) =
        algebraMap ℂ _ (cexp (2 * ↑Real.pi * I / 3)) from by
      simp [smKernelGenerator, Algebra.algebraMap_eq_smul_one]]
    exact (Algebra.commutes _ _).symm
  · show (g.2.1 * smKernelGenerator.2.1, g.2.2 * smKernelGenerator.2.2) =
         (smKernelGenerator.2.1 * g.2.1, smKernelGenerator.2.2 * g.2.2)
    congr 1
    · apply Subtype.ext; simp only [Submonoid.coe_mul]
      rw [show (smKernelGenerator.2.1 : Matrix (Fin 2) (Fin 2) ℂ) =
          algebraMap ℂ _ (-1 : ℂ) from by
        simp [smKernelGenerator, Algebra.algebraMap_eq_smul_one]]
      exact (Algebra.commutes _ _).symm
    · exact mul_comm _ _

private theorem circle_exp_pi_third_pow_six : Circle.exp (Real.pi / 3) ^ 6 = 1 := by
  rw [show Circle.exp (Real.pi / 3) ^ 6 =
      Circle.exp ((6 : ℕ) * (Real.pi / 3)) from by rw [← Circle.exp_natCast_mul]]
  push_cast; rw [show (6 : ℝ) * (Real.pi / 3) = 2 * Real.pi from by ring]
  apply Subtype.ext; simp

private theorem smKernelGenerator_pow_six : smKernelGenerator ^ 6 = 1 := by
  show (smKernelGenerator.1 ^ 6, smKernelGenerator.2 ^ 6) = (1, 1)
  congr 1
  ·
    apply Subtype.ext; simp only [SubmonoidClass.coe_pow, OneMemClass.coe_one]
    rw [show (smKernelGenerator.1 : Matrix (Fin 3) (Fin 3) ℂ) =
        cexp (2 * ↑Real.pi * I / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ) from by
      simp [smKernelGenerator], smul_pow, one_pow]
    suffices h : cexp (2 * ↑Real.pi * I / 3) ^ 6 = 1 by rw [h, one_smul]
    rw [← Complex.exp_nat_mul]; push_cast
    rw [show (6 : ℂ) * (2 * ↑Real.pi * I / 3) = (2 : ℤ) * (2 * ↑Real.pi * I) from by
      push_cast; ring]
    exact exp_int_mul_two_pi_mul_I 2
  ·
    show (smKernelGenerator.2.1 ^ 6, smKernelGenerator.2.2 ^ 6) = (1, 1)
    congr 1
    ·
      apply Subtype.ext; simp only [SubmonoidClass.coe_pow, OneMemClass.coe_one]
      rw [show (smKernelGenerator.2.1 : Matrix (Fin 2) (Fin 2) ℂ) =
          -(1 : Matrix (Fin 2) (Fin 2) ℂ) from by simp [smKernelGenerator]]
      norm_num
    · exact circle_exp_pi_third_pow_six

private theorem smKernelGenerator_pow_three_ne : smKernelGenerator ^ 3 ≠ 1 := by
  intro h
  have h2 : smKernelGenerator.2.2 ^ 3 = 1 := congr_arg (fun x => x.2.2) h
  change Circle.exp (Real.pi / 3) ^ 3 = 1 at h2
  rw [← Circle.exp_natCast_mul] at h2; push_cast at h2
  rw [show (3 : ℝ) * (Real.pi / 3) = Real.pi from by ring] at h2
  exact Circle.exp_pi_ne_one h2

private theorem smKernelGenerator_pow_two_ne : smKernelGenerator ^ 2 ≠ 1 := by
  intro h
  have h1 : smKernelGenerator.1 ^ 2 = 1 := congr_arg (fun x => x.1) h
  have h2 : (smKernelGenerator.1 : Matrix (Fin 3) (Fin 3) ℂ) ^ 2 = 1 := by
    have := congr_arg Subtype.val h1
    simpa [SubmonoidClass.coe_pow, OneMemClass.coe_one] using this
  rw [show (smKernelGenerator.1 : Matrix (Fin 3) (Fin 3) ℂ) =
      cexp (2 * ↑Real.pi * I / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ) from by
    simp [smKernelGenerator], smul_pow, one_pow] at h2
  have hω : cexp (2 * ↑Real.pi * I / 3) ^ 2 = 1 := by
    have := congr_fun (congr_fun h2 (0 : Fin 3)) (0 : Fin 3); simpa using this
  rw [← Complex.exp_nat_mul] at hω; push_cast at hω
  rw [Complex.exp_eq_one_iff] at hω; obtain ⟨n, hn⟩ := hω
  have h2piI_ne : (2 : ℂ) * ↑Real.pi * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have heq : (n : ℂ) = 2 / 3 := by
    have : (2 : ℂ) * (2 * ↑Real.pi * I / 3) = 2 / 3 * (2 * ↑Real.pi * I) := by ring
    rw [this] at hn; exact mul_right_cancel₀ h2piI_ne hn.symm
  have hr : (n : ℝ) = 2 / 3 := by
    have := congr_arg Complex.re heq; simp at this; exact this
  have h3n : (3 : ℤ) * n = 2 := by exact_mod_cast show (3 : ℝ) * n = 2 by linarith
  omega

private theorem smKernelGenerator_orderOf : orderOf smKernelGenerator = 6 := by
  apply orderOf_eq_of_pow_and_pow_div_prime smKernelGenerator_pow_six
  intro p hp hd
  have hp2 : 2 ≤ p := hp.two_le
  have hp6 : p ≤ 6 := Nat.le_of_dvd (by norm_num) hd
  interval_cases p <;> simp_all (config := { decide := true })
  · exact smKernelGenerator_pow_three_ne
  · exact smKernelGenerator_pow_two_ne

theorem smKernel_order : Nat.card SMKernel = 6 := by
  change Nat.card ↥(Subgroup.zpowers smKernelGenerator) = 6
  rw [@Nat.card_zpowers StandardModelGroup _ smKernelGenerator]
  exact smKernelGenerator_orderOf

def StandardModelGaugeGroup : Type :=
  StandardModelGroup ⧸ SMKernel

instance : SMKernel.Normal := by
  constructor
  intro n hn g
  rw [SMKernel, Subgroup.mem_zpowers_iff] at hn ⊢
  obtain ⟨k, rfl⟩ := hn
  refine ⟨k, ?_⟩
  rw [← conj_zpow]; congr 1
  calc smKernelGenerator
      = smKernelGenerator * (g * g⁻¹) := by rw [mul_inv_cancel, mul_one]
    _ = smKernelGenerator * g * g⁻¹ := by rw [mul_assoc]
    _ = g * smKernelGenerator * g⁻¹ := by rw [← smKernelGenerator_comm g]

instance : Group StandardModelGaugeGroup := by
  unfold StandardModelGaugeGroup
  infer_instance

inductive SMFieldType where
  | quarkDoubletL
  | upQuarkR
  | downQuarkR
  | leptonDoubletL
  | electronR
  | neutrinoR
  deriving DecidableEq

set_option backward.isDefEq.respectTransparency false in
deriving instance Fintype for SMFieldType

def hypercharge : SMFieldType → ℚ
  | .quarkDoubletL  => 1/6
  | .upQuarkR       => 2/3
  | .downQuarkR     => -1/3
  | .leptonDoubletL => -1/2
  | .electronR      => -1
  | .neutrinoR      => 0

def colorDim : SMFieldType → ℕ
  | .quarkDoubletL  => 3
  | .upQuarkR       => 3
  | .downQuarkR     => 3
  | .leptonDoubletL => 1
  | .electronR      => 1
  | .neutrinoR      => 1

def weakIsospinDim : SMFieldType → ℕ
  | .quarkDoubletL  => 2
  | .upQuarkR       => 1
  | .downQuarkR     => 1
  | .leptonDoubletL => 2
  | .electronR      => 1
  | .neutrinoR      => 1

def electricCharge (f : SMFieldType) (t3 : ℚ) : ℚ :=
  t3 + hypercharge f

example : electricCharge .quarkDoubletL (1/2) = 2/3 := by norm_num [electricCharge, hypercharge]

example : electricCharge .quarkDoubletL (-1/2) = -1/3 := by norm_num [electricCharge, hypercharge]

example : electricCharge .electronR 0 = -1 := by norm_num [electricCharge, hypercharge]

example : electricCharge .leptonDoubletL (1/2) = 0 := by norm_num [electricCharge, hypercharge]

def weinbergAngle_GUT : ℚ := 3 / 8

theorem weinbergAngle_GUT_value : weinbergAngle_GUT = 3 / 8 := rfl

end PhysProof

namespace PhysProof
assert_no_sorry smKernel_order
end PhysProof
