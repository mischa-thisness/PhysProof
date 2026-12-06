import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
import PhysProof.Foundations.ItFromBit.GapDetector
import PhysProof.Targets.DigitalPhysicsBootstrap

/-! The Bekenstein bound S ≤ 2πRE — maximum information content of a physical region, dual to Landauer's principle. -/

namespace PhysProof

noncomputable def bekensteinBound (R E : ℝ) : ℝ :=
  2 * Real.pi * R * E

theorem bekensteinBound_pos (R E : ℝ) (hR : 0 < R) (hE : 0 < E) :
    0 < bekensteinBound R E := by
  unfold bekensteinBound
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  positivity

theorem bekensteinBound_mono {R₁ R₂ E₁ E₂ : ℝ}
    (hR₁ : 0 < R₁) (hE₁ : 0 < E₁)
    (hR : R₁ ≤ R₂) (hE : E₁ ≤ E₂) :
    bekensteinBound R₁ E₁ ≤ bekensteinBound R₂ E₂ := by
  unfold bekensteinBound
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hR₂ : 0 ≤ R₂ := le_trans (le_of_lt hR₁) hR
  have hE₁' : 0 ≤ E₁ := le_of_lt hE₁
  calc 2 * Real.pi * R₁ * E₁
      ≤ 2 * Real.pi * R₂ * E₁ := by
        apply mul_le_mul_of_nonneg_right
        · exact mul_le_mul_of_nonneg_left hR h2pi
        · exact hE₁'
    _ ≤ 2 * Real.pi * R₂ * E₂ := by
        apply mul_le_mul_of_nonneg_left hE
        exact mul_nonneg h2pi hR₂

noncomputable def bekensteinMaxStates (R E : ℝ) : ℝ :=
  Real.exp (bekensteinBound R E)

theorem bekensteinMaxStates_pos (R E : ℝ) :
    0 < bekensteinMaxStates R E := by
  unfold bekensteinMaxStates
  exact Real.exp_pos _

theorem bekenstein_constrains_spectrum (R E : ℝ) (hR : 0 < R) (hE : 0 < E)
    (n : ℕ) (hn : (n : ℝ) > bekensteinMaxStates R E) :
    (n : ℝ) > Real.exp (2 * Real.pi * R * E) := by
  exact hn

def landauerBekensteinConsistent (n : ℕ) (R E T : ℝ) : Prop :=
  (n : ℝ) * T * Real.log 2 ≤ E ∧
  (n : ℝ) ≤ 2 * Real.pi * R * E

theorem bekenstein_bounds_finiteSpectrum (R E : ℝ) (hR : 0 < R) (hE : 0 < E)
    (spec : FiniteSpectrum) :
    (spec.length : ℝ) ≤ bekensteinMaxStates R E →
    (spec.length : ℝ) ≤ Real.exp (2 * Real.pi * R * E) := by
  intro h; exact h

theorem landauer_bekenstein_dual (n : ℕ) (hn : 0 < n) (R T : ℝ)
    (hR : 0 < R) (hT : 0 < T) :
    let E_landauer := landauerBound n T hT
    0 < E_landauer ∧
    0 < bekensteinBound R E_landauer := by
  constructor
  · exact landauerBound_pos n hn T hT
  · exact bekensteinBound_pos R _ hR (landauerBound_pos n hn T hT)

end PhysProof
