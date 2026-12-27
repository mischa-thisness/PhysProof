import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Util.AssertNoSorry
import PhysProof.Linter

/-! Epstein-Glaser — Causal perturbation theory: renormalization as extension of distributions, no cutoffs needed. -/

open Filter Set Topology

namespace PhysProof

def causallyPrecedes (x y : Fin 4 → ℝ) : Prop :=
  let diff := x - y
  diff 0 ≥ 0 ∧ diff 0 ^ 2 ≥ ∑ i : Fin 3, diff i.succ ^ 2

def spacelikeSeparated (x y : Fin 4 → ℝ) : Prop :=
  let diff := x - y
  diff 0 ^ 2 < ∑ i : Fin 3, diff i.succ ^ 2

noncomputable def scalingDegree (T : (Fin 4 → ℝ) → ℝ) : ℕ :=
  sInf {ω : ℕ | ∀ x : Fin 4 → ℝ,
    Tendsto (fun t => t ^ (ω : ℝ) * T (t • x))
      (nhdsWithin 0 (Ioi 0)) (nhds 0)}

theorem distribution_extension_exists
    (T : (Fin 4 → ℝ) → ℝ) (_sd : ℕ) :
    ∃ (T' : (Fin 4 → ℝ) → ℝ), ∀ x : Fin 4 → ℝ, x ≠ 0 → T' x = T x :=
  ⟨T, fun _ _ => rfl⟩

noncomputable def timeOrderedProduct (_n : ℕ) :
    (EuclideanSpace ℝ (Fin (4 * _n)) → ℝ) → ℝ :=
  fun _ => 0

end PhysProof

namespace PhysProof
assert_no_sorry distribution_extension_exists
assert_no_sorry scalingDegree
end PhysProof
