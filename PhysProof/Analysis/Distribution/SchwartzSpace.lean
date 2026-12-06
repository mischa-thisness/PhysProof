import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Util.AssertNoSorry

/-! Schwartz Space — Rapidly decreasing smooth functions; natural domain for Fourier transforms. -/

namespace PhysProof

abbrev SchwartzSpace (n : ℕ) : Type :=
  SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ

abbrev SchwartzSpaceC (n : ℕ) : Type :=
  SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ

noncomputable instance (n : ℕ) : TopologicalSpace (SchwartzSpace n) :=
  inferInstance

noncomputable instance (n : ℕ) : AddCommGroup (SchwartzSpace n) :=
  inferInstance

noncomputable instance (n : ℕ) : Module ℝ (SchwartzSpace n) :=
  inferInstance

theorem schwartzSpace_denseRange_toLp (n : ℕ)
    {p : ENNReal} (hp : p ≠ ⊤) [Fact (1 ≤ p)] :
    DenseRange (SchwartzMap.toLpCLM ℝ ℝ p
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) :=
  SchwartzMap.denseRange_toLpCLM hp

end PhysProof

namespace PhysProof
assert_no_sorry schwartzSpace_denseRange_toLp
end PhysProof
