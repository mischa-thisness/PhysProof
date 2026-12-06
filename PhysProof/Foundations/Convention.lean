import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Tactic

/-! Conventions — Metric signature, index conventions, and Levi-Civita symbol for spacetime. -/

namespace PhysProof

abbrev SpacetimeIndex := Fin 4

abbrev SpatialIndex := Fin 3

def minkowskiMetric : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal (fun i =>
    if i = 0 then -1 else 1)

theorem minkowskiMetric_symm (μ ν : Fin 4) :
    minkowskiMetric μ ν = minkowskiMetric ν μ := by
  simp only [minkowskiMetric, Matrix.diagonal_apply]
  split <;> split <;> simp_all

theorem minkowskiMetric_signature :
    (minkowskiMetric 0 0 = -1) ∧
    (∀ i : Fin 3, minkowskiMetric i.succ i.succ = 1) := by
  constructor
  · simp [minkowskiMetric, Matrix.diagonal]
  · intro i
    simp [minkowskiMetric, Matrix.diagonal]

def lorentzInner (x y : Fin 4 → ℝ) : ℝ :=
  dotProduct (minkowskiMetric.mulVec x) y

def raiseIndex (T : Fin 4 → ℝ) : Fin 4 → ℝ :=
  minkowskiMetric.mulVec T

def lowerIndex (T : Fin 4 → ℝ) : Fin 4 → ℝ :=
  minkowskiMetric.mulVec T

theorem minkowskiMetric_sq_eq_one :
    minkowskiMetric * minkowskiMetric = 1 := by
  ext i j
  simp only [minkowskiMetric, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp

def leviCivita4 :
    Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
  fun μ ν ρ σ =>
    let row : Fin 4 → Fin 4 := ![μ, ν, ρ, σ]
    (Matrix.of fun (i : Fin 4) (j : Fin 4) =>
      if row i = j then (1 : ℝ) else 0).det

end PhysProof
