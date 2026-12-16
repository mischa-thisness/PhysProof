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
    (n : ℝ) > Real.exp (2 * Real.pi * R * E) ∧
    Real.log (n : ℝ) > bekensteinBound R E ∧
    2 ≤ n := by
  have hgt : Real.exp (2 * Real.pi * R * E) < (n : ℝ) := hn
  have hpos : 0 < 2 * Real.pi * R * E := bekensteinBound_pos R E hR hE
  have hexp_gt_one : (1 : ℝ) < Real.exp (2 * Real.pi * R * E) :=
    Real.one_lt_exp_iff.mpr hpos
  have hn_gt_one : (1 : ℝ) < (n : ℝ) := lt_trans hexp_gt_one hgt
  have hn_ge_two : 2 ≤ n := by
    have hn1 : 1 < n := by exact_mod_cast hn_gt_one
    omega
  have hlog : bekensteinBound R E < Real.log (n : ℝ) := by
    unfold bekensteinBound
    calc 2 * Real.pi * R * E = Real.log (Real.exp (2 * Real.pi * R * E)) :=
          (Real.log_exp _).symm
      _ < Real.log (n : ℝ) := Real.log_lt_log (Real.exp_pos _) hgt
  exact ⟨hgt, hlog, hn_ge_two⟩

def landauerBekensteinConsistent (n : ℕ) (R E T : ℝ) : Prop :=
  (n : ℝ) * T * Real.log 2 ≤ E ∧
  (n : ℝ) ≤ 2 * Real.pi * R * E

theorem bekenstein_bounds_finiteSpectrum (R E : ℝ) (hR : 0 < R) (hE : 0 < E)
    (spec : FiniteSpectrum) :
    (spec.length : ℝ) ≤ bekensteinMaxStates R E →
    (spec.length : ℝ) ≤ Real.exp (2 * Real.pi * R * E) ∧
    Real.log (spec.length : ℝ) ≤ 2 * Real.pi * R * E := by
  intro h
  refine ⟨h, ?_⟩
  by_cases hlen : spec.length = 0
  · rw [hlen, Nat.cast_zero, Real.log_zero]
    exact (bekensteinBound_pos R E hR hE).le
  · have hpos : (0 : ℝ) < (spec.length : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hlen)
    calc Real.log (spec.length : ℝ)
        ≤ Real.log (Real.exp (2 * Real.pi * R * E)) := Real.log_le_log hpos h
      _ = 2 * Real.pi * R * E := Real.log_exp _

theorem landauer_bekenstein_dual (n : ℕ) (hn : 0 < n) (R T : ℝ)
    (hR : 0 < R) (hT : 0 < T) :
    let E_landauer := landauerBound n T hT
    0 < E_landauer ∧
    0 < bekensteinBound R E_landauer := by
  constructor
  · exact landauerBound_pos n hn T hT
  · exact bekensteinBound_pos R _ hR (landauerBound_pos n hn T hT)

end PhysProof
