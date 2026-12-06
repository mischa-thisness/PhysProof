import PhysProof.Analysis.UnboundedOperator.PositionOperatorSpectrum
import PhysProof.Analysis.UnboundedOperator.UnitaryConjugation
import Mathlib.Analysis.Fourier.LpSpace

/-! Momentum operator spectrum (MomentumOperatorSpectrum) — Defines the momentum operator P on L²(ℝ) as the Fourier conjugate of position, P = F⁻¹QF with F the Plancherel unitary. -/

open MeasureTheory

namespace PhysProof

namespace UnboundedOperator

noncomputable def momentumOperator : UnboundedOperator (Lp ℂ 2 (volume : Measure ℝ)) :=
  conjugate (Lp.fourierTransformₗᵢ ℝ ℂ).symm positionOperator

theorem momentumOperator_def :
    momentumOperator = conjugate (Lp.fourierTransformₗᵢ ℝ ℂ).symm positionOperator := rfl

theorem momentumOperator_spectrum :
    momentumOperator.spectrum = {z : ℂ | z.im = 0} := by
  rw [momentumOperator, conjugate_spectrum, positionOperator_spectrum]

theorem momentumOperator_pointSpectrum_empty :
    momentumOperator.pointSpectrum = ∅ := by
  rw [momentumOperator, conjugate_pointSpectrum, positionOperator_pointSpectrum_empty]

theorem momentumOperator_isClosed : momentumOperator.IsClosed :=
  (conjugate_isClosed_iff _ _).mpr positionOperator_isClosed

theorem momentumOperator_isSelfAdjoint : momentumOperator.IsSelfAdjoint :=
  conjugate_isSelfAdjoint _ _ positionOperator_isSelfAdjoint

theorem momentumOperator_continuousSpectrum :
    momentumOperator.continuousSpectrum = {z : ℂ | z.im = 0} := by
  rw [momentumOperator, conjugate_continuousSpectrum, positionOperator_continuousSpectrum]

theorem momentumOperator_spectrum_eq_positionOperator_spectrum :
    momentumOperator.spectrum = positionOperator.spectrum := by
  rw [momentumOperator, conjugate_spectrum]

end UnboundedOperator

end PhysProof

namespace PhysProof
assert_no_sorry UnboundedOperator.momentumOperator
assert_no_sorry UnboundedOperator.momentumOperator_spectrum
assert_no_sorry UnboundedOperator.momentumOperator_pointSpectrum_empty
assert_no_sorry UnboundedOperator.momentumOperator_isClosed
assert_no_sorry UnboundedOperator.momentumOperator_isSelfAdjoint
assert_no_sorry UnboundedOperator.momentumOperator_continuousSpectrum
assert_no_sorry UnboundedOperator.momentumOperator_spectrum_eq_positionOperator_spectrum
end PhysProof
