import PhysProof.Validation.Consistency
import PhysProof.Linter

/-! TestablePrediction Typeclass — Generic typeclass abstracting theory-vs-experiment validation pattern. -/

set_option linter.style.longLine false
namespace PhysProof

class TestablePrediction (alpha : Type*) where
  theoreticalBound : Set ℝ
  measurement : Measurement

noncomputable def TestablePrediction.isConsistent
    {alpha : Type*} [inst : TestablePrediction alpha] : Prop :=
  inst.measurement.consistentWith inst.theoreticalBound

theorem TestablePrediction.falsify
    {alpha : Type*} [inst : TestablePrediction alpha]
    {T : Prop}
    (hTheory : T → TestablePrediction.isConsistent (alpha := alpha))
    (hViolation : ¬ TestablePrediction.isConsistent (alpha := alpha)) :
    ¬ T :=
  mt hTheory hViolation

inductive ToyExperiment : Type

private def toyMeasurement : Measurement where
  experimentName := "toy"
  source := "test"
  doi := ""
  year := 2024
  value := 5
  uncertainty := 1
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

noncomputable instance : TestablePrediction ToyExperiment where
  theoreticalBound := Set.Icc 0 10
  measurement := toyMeasurement

example : TestablePrediction.isConsistent (alpha := ToyExperiment) := by
  change toyMeasurement.consistentWith (Set.Icc 0 10)
  apply Measurement.consistentWith_Icc
  · simp [toyMeasurement]
  · simp [toyMeasurement]; norm_num

end PhysProof
