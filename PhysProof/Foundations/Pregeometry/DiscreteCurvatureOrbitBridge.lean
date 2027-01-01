module

public meta import Mathlib.Util.AssertNoSorry
public import OAI.Geometry.DiscreteCurvature
public meta import PhysProof.Util.AssertPureKernel
meta import PhysProof.Linter
meta import PhysProof.Axioms.LiveAxiomInventory

/-! Discrete Curvature Orbit Bridge — Finite orbits if val|10, tri=3, and edges hit div-5 ends. -/

public section

namespace PhysProof.Pregeometry.DiscreteCurvature

noncomputable section

theorem positive_curvature_triangulation_finite_orbit {α : Type*}
    (r s : α → α) (hr : ∀ x, r^[10] x = x)
    (hs : Function.Involutive s) (htri : ∀ x, (r ∘ s)^[3] x = x)
    (hsep : ∀ x, r^[5] x = x ∨ r^[5] (s x) = s x) (x : α) :
    Set.Finite { y | Relation.ReflTransGen (fun a b => b = r a ∨ b = s a) x y } :=
  OAI.Geometry.DiscreteCurvature.finite_orbit r s hr hs htri hsep x

theorem positive_curvature_triangulation_nonvacuous :
    ∃ (r s : Fin 5 → Fin 5),
      r ≠ id ∧ s ≠ id ∧
      (∀ x, r^[10] x = x) ∧
      Function.Involutive s ∧
      (∀ x, (r ∘ s)^[3] x = x) ∧
      (∀ x, r^[5] x = x ∨ r^[5] (s x) = s x) ∧
      ∀ x, Set.Finite { y | Relation.ReflTransGen (fun a b => b = r a ∨ b = s a) x y } := by
  let r : Fin 5 → Fin 5 := fun i => match i with
    | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 0
  let s : Fin 5 → Fin 5 := fun i => match i with
    | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 4
  have hr : ∀ x, r^[10] x = x := by decide
  have hs : Function.Involutive s := fun x => by revert x; decide
  have htri : ∀ x, (r ∘ s)^[3] x = x := by decide
  have hsep : ∀ x, r^[5] x = x ∨ r^[5] (s x) = s x := by decide
  have hr_ne : r ≠ id := fun h => absurd (congrFun h 0) (by decide)
  have hs_ne : s ≠ id := fun h => absurd (congrFun h 0) (by decide)
  exact ⟨r, s, hr_ne, hs_ne, hr, hs, htri, hsep,
    positive_curvature_triangulation_finite_orbit r s hr hs htri hsep⟩

assert_pure_kernel positive_curvature_triangulation_finite_orbit
assert_pure_kernel positive_curvature_triangulation_nonvacuous
assert_shard_nolint_and_underscore_hyps_confined
#lint only unusedPhysicsHyp sorryInDef in PhysProof

end

end PhysProof.Pregeometry.DiscreteCurvature

end
