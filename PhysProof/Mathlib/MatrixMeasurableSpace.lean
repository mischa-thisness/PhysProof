import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.Complex.Basic

/-! Borel measurable structure on complex matrices — Upstream-candidate shim: Mathlib at our pin has NO MeasurableSpace instance on Matrix m n ℂ. -/

namespace PhysProof

noncomputable instance matrixMeasurableSpace {m n : Type*} [Fintype m]
    [Fintype n] : MeasurableSpace (Matrix m n ℂ) := borel _

instance matrixBorelSpace {m n : Type*} [Fintype m] [Fintype n] :
    BorelSpace (Matrix m n ℂ) := ⟨rfl⟩

instance matrixSecondCountable {m n : Type*} [Fintype m] [Fintype n] :
    SecondCountableTopology (Matrix m n ℂ) :=
  inferInstanceAs (SecondCountableTopology (m → n → ℂ))

end PhysProof
