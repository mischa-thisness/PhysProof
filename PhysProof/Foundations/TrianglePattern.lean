import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Triangle Pattern — Meta-theoretic Abstraction — A `TriangleFamily` is a Lean record carrying three vertex types plus one shared `Role` type plus three projection functions. -/

namespace TrianglePattern

universe u₁ u₂ u₃ u₄

structure TriangleFamily where
  V₁ : Type u₁
  V₂ : Type u₂
  V₃ : Type u₃
  Role : Type u₄
  ρ₁ : V₁ → Role
  ρ₂ : V₂ → Role
  ρ₃ : V₃ → Role
  v₁ : V₁
  v₂ : V₂
  v₃ : V₃
  unity : ρ₁ v₁ = ρ₂ v₂ ∧ ρ₂ v₂ = ρ₃ v₃

namespace TriangleFamily

variable (T : TriangleFamily.{u₁, u₂, u₃, u₄})

@[simp]
def commonRole : T.Role := T.ρ₁ T.v₁

@[simp]
theorem rho1_eq_commonRole : T.ρ₁ T.v₁ = T.commonRole := rfl

@[simp]
theorem rho2_eq_commonRole : T.ρ₂ T.v₂ = T.commonRole := T.unity.1.symm

@[simp]
theorem rho3_eq_commonRole : T.ρ₃ T.v₃ = T.commonRole := by
  show T.ρ₃ T.v₃ = T.ρ₁ T.v₁
  rw [T.unity.1, T.unity.2]

theorem all_projections_eq_commonRole :
    T.ρ₁ T.v₁ = T.commonRole
  ∧ T.ρ₂ T.v₂ = T.commonRole
  ∧ T.ρ₃ T.v₃ = T.commonRole :=
  ⟨T.rho1_eq_commonRole, T.rho2_eq_commonRole, T.rho3_eq_commonRole⟩

end TriangleFamily

def exampleSumTriangle : TriangleFamily.{0, 0, 0, 0} where
  V₁ := ℕ × ℕ
  V₂ := ℕ × ℕ
  V₃ := ℕ × ℕ
  Role := ℕ
  ρ₁ := fun p => p.1 + p.2
  ρ₂ := fun p => p.1 + p.2
  ρ₃ := fun p => p.1 + p.2
  v₁ := (1, 5)
  v₂ := (2, 4)
  v₃ := (3, 3)
  unity := ⟨rfl, rfl⟩

example : exampleSumTriangle.commonRole = (6 : ℕ) := rfl

noncomputable def infoThermoFamilyAbstract : TriangleFamily.{0, 0, 0, 0} where
  V₁ := Unit
  V₂ := Unit
  V₃ := Unit
  Role := ℝ
  ρ₁ := fun _ => Real.log 2
  ρ₂ := fun _ => Real.log 2
  ρ₃ := fun _ => Real.log 2
  v₁ := ()
  v₂ := ()
  v₃ := ()
  unity := ⟨rfl, rfl⟩

@[simp]
theorem infoThermoFamilyAbstract_commonRole :
    infoThermoFamilyAbstract.commonRole = Real.log 2 := rfl

noncomputable def holographicFamilyAbstract : TriangleFamily.{0, 0, 0, 0} where
  V₁ := Unit
  V₂ := Unit
  V₃ := Unit
  Role := ℝ
  ρ₁ := fun _ => (1 : ℝ) / 4
  ρ₂ := fun _ => (1 : ℝ) / 4
  ρ₃ := fun _ => (1 : ℝ) / 4
  v₁ := ()
  v₂ := ()
  v₃ := ()
  unity := ⟨rfl, rfl⟩

@[simp]
theorem holographicFamilyAbstract_commonRole :
    holographicFamilyAbstract.commonRole = (1 : ℝ) / 4 := rfl

def pregeometricFamilyAbstractAtMin : TriangleFamily.{0, 0, 0, 0} where
  V₁ := Unit
  V₂ := Unit
  V₃ := Unit
  Role := ℝ
  ρ₁ := fun _ => (1 : ℝ)
  ρ₂ := fun _ => (1 : ℝ)
  ρ₃ := fun _ => (1 : ℝ)
  v₁ := ()
  v₂ := ()
  v₃ := ()
  unity := ⟨rfl, rfl⟩

@[simp]
theorem pregeometricFamilyAbstractAtMin_commonRole :
    pregeometricFamilyAbstractAtMin.commonRole = (1 : ℝ) := rfl

theorem infoThermo_holographic_pregeometric_throughlines_distinct :
    infoThermoFamilyAbstract.commonRole ≠ holographicFamilyAbstract.commonRole ∧
    infoThermoFamilyAbstract.commonRole ≠ pregeometricFamilyAbstractAtMin.commonRole ∧
    holographicFamilyAbstract.commonRole ≠ pregeometricFamilyAbstractAtMin.commonRole := by
  refine ⟨?_, ?_, ?_⟩
  ·
    show Real.log 2 ≠ (1 : ℝ) / 4
    have h := Real.log_two_gt_d9
    intro heq
    linarith
  ·
    show Real.log 2 ≠ (1 : ℝ)
    have hlt := Real.log_two_lt_d9
    intro heq
    linarith
  ·
    show (1 : ℝ) / 4 ≠ (1 : ℝ)
    norm_num

theorem triangleFamily_sameRole_commonRole_heq
    (R : Type u₄) (target : R)
    (T₁ T₂ : TriangleFamily.{u₁, u₂, u₃, u₄})
    (_hR₁ : T₁.Role = R) (_hR₂ : T₂.Role = R)
    (ht₁ : HEq T₁.commonRole target)
    (ht₂ : HEq T₂.commonRole target) :
    HEq T₁.commonRole T₂.commonRole :=
  ht₁.trans ht₂.symm

end TrianglePattern
