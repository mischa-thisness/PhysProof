import PhysProof.Geometry.FiberBundle.Curvature
import Mathlib.Util.AssertNoSorry

/-! dω Exterior Derivative (discrete-index prototype) — Discrete-index prototype of the exterior derivative dω on 𝔤-valued 1-forms (charter Layer 7). -/

namespace PhysProof
namespace ExteriorDerivative

open GaugeLieAlgebra

abbrev Form1 (n : ℕ) : Type := Fin 4 → (Fin n → ℝ)

abbrev Form2 (n : ℕ) : Type := Fin 4 → Fin 4 → (Fin n → ℝ)

def isAntisym2 {n : ℕ} (F : Form2 n) : Prop :=
  ∀ μ ν, F μ ν = -F ν μ

def dAt {n : ℕ}
    (dop : Fin 4 → (Fin n → ℝ) → (Fin n → ℝ))
    (A : Form1 n) : Form2 n :=
  fun μ ν => dop μ (A ν) - dop ν (A μ)

theorem dAt_antisym {n : ℕ}
    (dop : Fin 4 → (Fin n → ℝ) → (Fin n → ℝ)) (A : Form1 n) :
    isAntisym2 (dAt dop A) := by
  intro μ ν
  funext a
  simp [dAt]

noncomputable def Fcurv
    (dop : Fin 4 → (Fin 8 → ℝ) → (Fin 8 → ℝ)) (A : Form1 8) : Form2 8 :=
  fun μ ν => dAt dop A μ ν + bracketSC gellMann (A μ) (A ν)

theorem Fcurv_antisym
    (dop : Fin 4 → (Fin 8 → ℝ) → (Fin 8 → ℝ)) (A : Form1 8) :
    isAntisym2 (Fcurv dop A) := by
  intro μ ν
  funext a
  have hd : dAt dop A μ ν = -dAt dop A ν μ := by
    funext b; simp [dAt]
  have hb : bracketSC gellMann (A μ) (A ν)
            = -bracketSC gellMann (A ν) (A μ) :=
    bracketSC_skew gellMann gellMann_isAntisym (A μ) (A ν)
  simp [Fcurv, hd, hb]
  ring

theorem Fcurv_zero_shift_eq_bracket
    (A : Form1 8) (μ ν : Fin 4) :
    Fcurv (fun _ _ => 0) A μ ν = bracketSC gellMann (A μ) (A ν) := by
  simp [Fcurv, dAt]

theorem Fcurv_constant_isospin_example :
    Fcurv (fun _ _ => 0)
        (fun μ : Fin 4 =>
          if μ = 0 then e8 0 else if μ = 1 then e8 1 else fun _ => 0)
        0 1
      = e8 2 := by
  simp [Fcurv, dAt]
  exact gellMann_bracket_e0_e1

end ExteriorDerivative
end PhysProof

namespace PhysProof.ExteriorDerivative
assert_no_sorry dAt_antisym
assert_no_sorry Fcurv_antisym
assert_no_sorry Fcurv_zero_shift_eq_bracket
assert_no_sorry Fcurv_constant_isospin_example
end PhysProof.ExteriorDerivative
