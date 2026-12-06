import PhysProof.Physics.Quantum.CoulombRealization
import PhysProof.Analysis.CoulombForm.Ionization.IntegratedStability
import PhysProof.Analysis.CoulombForm.FormDomain.TrialSmoothTest
import PhysProof.Analysis.UnboundedOperator.Adjoint
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! A concrete hydrogen form and its unique self-adjoint operator — In atomic units (ℏ = m = 1), the one-electron Coulomb form is bounded below by −Z²/2. -/

noncomputable section
namespace PhysProof.HydrogenForm
open MeasureTheory CoulombAtom

theorem domain_nonempty : ∃ ψ : FormVector 1, FormAdmissible ψ :=
  formDomain_nonempty 1

theorem hydrogen_energy_lower_bound {ψ : FormVector 1} (hψ : FormAdmissible ψ) :
    -(1 / 2 : ℝ) ≤ formEnergy 1 ψ := by
  convert formEnergy_lower_bound (Z := 1) (by norm_num) hψ using 1 <;> norm_num

theorem hydrogen_ground_energy_lower_bound : -(1 / 2 : ℝ) ≤ energy 1 1 := by
  simp only [energy, one_ne_zero, ↓reduceIte]
  apply le_csInf (formValues_nonempty 1 1)
  rintro e ⟨ψ, hψ, rfl⟩
  exact hydrogen_energy_lower_bound hψ

theorem coulomb_selfadjoint_realization_unconditional (Z : ℝ) :
    ∃! T : UnboundedOperator CoulombHilbert, T.IsSelfAdjoint ∧ RealizesCoulomb Z T := by
  exact coulomb_realization_exists_unique Z

example {ψ : FormVector 1} (hψ : FormAdmissible ψ) :
    -(1 / 2 : ℝ) ≤ formEnergy 1 ψ := hydrogen_energy_lower_bound hψ
example : ∃! T : UnboundedOperator CoulombHilbert, T.IsSelfAdjoint ∧ RealizesCoulomb (-1) T :=
  coulomb_selfadjoint_realization_unconditional (-1)
assert_pure_kernel coulomb_selfadjoint_realization_unconditional
assert_pure_kernel domain_nonempty
assert_pure_kernel hydrogen_energy_lower_bound
assert_pure_kernel hydrogen_ground_energy_lower_bound
end PhysProof.HydrogenForm

namespace PhysProof.HydrogenForm
assert_no_sorry coulomb_selfadjoint_realization_unconditional
end PhysProof.HydrogenForm
