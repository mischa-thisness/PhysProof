import PhysProof.Algebra.LieGroup.SU2PolynomialUnitarity
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Haar probability on SU(2) and spin characters — Setup for integrals of matrix elements. -/

noncomputable section
namespace PhysProof.SU2Haar
open MeasureTheory
open PhysProof.SU2PolynomialRepresentation PhysProof.SU2PolynomialUnitarity

scoped instance : MeasurableSpace SU2 := borel SU2
scoped instance : BorelSpace SU2 := ⟨rfl⟩

scoped instance : T2Space SU2 := (SpecialUnitaryGroup.nativeHomeomorph 2).isEmbedding.t2Space
scoped instance : SecondCountableTopology SU2 :=
  (SpecialUnitaryGroup.nativeHomeomorph 2).isEmbedding.secondCountableTopology

def su2Haar : Measure SU2 := Measure.haarMeasure ⊤

scoped instance : IsProbabilityMeasure su2Haar :=
  ⟨by simpa [su2Haar] using Measure.haarMeasure_self (G := SU2) (K₀ := ⊤)⟩

scoped instance : Measure.IsHaarMeasure su2Haar := by unfold su2Haar; infer_instance

def su2Character (n : ℕ) (U : SU2) : ℂ := (normalizedMatrix n U).trace

theorem continuous_entry (n : ℕ) (i j : Fin (n + 1)) :
    Continuous fun U : SU2 => normalizedMatrix n U i j :=
  (continuous_apply j).comp ((continuous_apply i).comp (continuous_normalizedMatrix n))

theorem integrable_of_continuous {f : SU2 → ℂ} (hf : Continuous f) : Integrable f su2Haar :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem normalizedMatrix_inv (n : ℕ) (U : SU2) :
    normalizedMatrix n U⁻¹ = (normalizedMatrix n U).conjTranspose := by
  have h1 : normalizedMatrix n U⁻¹ * normalizedMatrix n U = 1 := by
    rw [← normalizedMatrix_mul, inv_mul_cancel, normalizedMatrix_one]
  calc normalizedMatrix n U⁻¹
      = normalizedMatrix n U⁻¹ * (normalizedMatrix n U * (normalizedMatrix n U).conjTranspose) := by
        rw [normalizedMatrix_mul_conjTranspose, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

theorem su2Character_mul_inv (n : ℕ) (g h : SU2) :
    su2Character n (g * h⁻¹) =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        normalizedMatrix n g i j * star (normalizedMatrix n h i j) := by
  unfold su2Character
  rw [normalizedMatrix_mul, normalizedMatrix_inv]
  rfl

end PhysProof.SU2Haar
