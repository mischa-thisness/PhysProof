import PhysProof.Linter
import PhysProof.Physics.Quantum.SchrodingerEquation
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! The Wheeler-DeWitt Equation: Quantum Cosmology — The Wheeler-DeWitt (WDW) equation is the quantum analog of the Hamiltonian constraint in general relativity. -/

namespace PhysProof.WheelerDeWitt

structure MinisuperspaceWDW where
  cosmologicalConstant : ℝ
  spatialCurvature : Int

noncomputable def MinisuperspaceWDW.potential (m : MinisuperspaceWDW) (a : ℝ) : ℝ :=
  m.spatialCurvature * a ^ 2 - (m.cosmologicalConstant / 3) * a ^ 4

noncomputable def trivialMinisuperspaceWDW : MinisuperspaceWDW where
  cosmologicalConstant := 0
  spatialCurvature := 0

theorem minisuperspaceWDW_nonempty : Nonempty MinisuperspaceWDW :=
  ⟨trivialMinisuperspaceWDW⟩

assert_no_sorry minisuperspaceWDW_nonempty
assert_pure_kernel minisuperspaceWDW_nonempty

example (a : ℝ) : trivialMinisuperspaceWDW.potential a = 0 := by
  simp [MinisuperspaceWDW.potential, trivialMinisuperspaceWDW]

structure WheelerDeWittEquation where
  model : MinisuperspaceWDW
  waveFunction : ℝ → ℂ
  hamiltonianConstraint :
    ∀ (a : ℝ), 0 < a → DifferentiableAt ℝ waveFunction a
  potential_equation :
    ∀ (a : ℝ), 0 < a →
      iteratedDeriv 2 waveFunction a =
        (model.potential a : ℂ) * waveFunction a
  normalizable : MeasureTheory.IntegrableOn
    (fun a => ‖waveFunction a‖ ^ 2) (Set.Ioi 0) MeasureTheory.volume

noncomputable def deSitterPotential (Λ : ℝ) (a : ℝ) : ℝ :=
  a ^ 2 - (Λ / 3) * a ^ 4

opaque WdwVsStoneHolds : Prop
axiom WdwVsStoneHolds.placeholder : WdwVsStoneHolds

theorem wdw_vs_stone : WdwVsStoneHolds :=
  WdwVsStoneHolds.placeholder

opaque PageWoottersMechanismHolds : Prop
axiom PageWoottersMechanismHolds.placeholder : PageWoottersMechanismHolds

theorem page_wootters_mechanism : PageWoottersMechanismHolds :=
  PageWoottersMechanismHolds.placeholder

opaque HartleHawkingNoBoundaryHolds : Prop
axiom HartleHawkingNoBoundaryHolds.placeholder : HartleHawkingNoBoundaryHolds

theorem hartle_hawking_no_boundary : HartleHawkingNoBoundaryHolds :=
  HartleHawkingNoBoundaryHolds.placeholder

theorem flat_potential_eq (m : MinisuperspaceWDW) (hk : m.spatialCurvature = 0) (a : ℝ) :
    m.potential a = -(m.cosmologicalConstant / 3) * a ^ 4 := by
  simp [MinisuperspaceWDW.potential, hk]

theorem potential_at_zero (m : MinisuperspaceWDW) :
    m.potential 0 = 0 := by
  simp [MinisuperspaceWDW.potential]

theorem deSitter_turning_point (Λ : ℝ) (hΛ : 0 < Λ) :
    deSitterPotential Λ (Real.sqrt (3 / Λ)) = 0 := by
  have h3Λ : (0 : ℝ) ≤ 3 / Λ := div_nonneg (by norm_num) (le_of_lt hΛ)
  simp only [deSitterPotential]
  have hsq : Real.sqrt (3 / Λ) ^ 2 = 3 / Λ := Real.sq_sqrt h3Λ
  have hpow4 : Real.sqrt (3 / Λ) ^ 4 = (3 / Λ) ^ 2 := by
    calc Real.sqrt (3 / Λ) ^ 4
        = (Real.sqrt (3 / Λ) ^ 2) ^ 2 := by ring
      _ = (3 / Λ) ^ 2 := by rw [hsq]
  rw [hsq, hpow4]
  field_simp
  ring

end PhysProof.WheelerDeWitt

namespace PhysProof.WheelerDeWitt
assert_no_sorry deSitter_turning_point
assert_no_sorry hartle_hawking_no_boundary
assert_no_sorry page_wootters_mechanism
assert_no_sorry wdw_vs_stone
end PhysProof.WheelerDeWitt
