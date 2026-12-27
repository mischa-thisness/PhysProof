import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.ReggeCalculus
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Causal Dynamical Triangulations (CDT) — CDT is the Lorentzian version of dynamical triangulations — a nonperturbative approach to quantum gravity via simplicial path integrals. -/

namespace PhysProof.Pregeometry

structure FoliatedMesh (d : ℕ) where
  mesh : SimplicialMesh d
  timeSlice : mesh.vertices → ℕ
  causalEdge : ∀ v w : mesh.vertices,
    mesh.edgeLengthSq v w ≠ 0 → (timeSlice v : ℤ) - (timeSlice w : ℤ) ∈ ({-1, 0, 1} : Set ℤ)
  spacelikeEdgeSq : ℝ
  timelikeEdgeSq : ℝ
  spacelike_pos : 0 < spacelikeEdgeSq
  timelike_neg : timelikeEdgeSq < 0
  numFourOneSimplices : ℕ
  numFourOne_le : numFourOneSimplices ≤ mesh.numSimplices

noncomputable def trivialFoliatedMesh (d : ℕ) : FoliatedMesh d where
  mesh := trivialSimplicialMesh d
  timeSlice := fun v : ULift (Fin (d + 1)) => if v.down = 0 then 1 else 0
  causalEdge := by
    intro v w _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    split_ifs <;> omega
  spacelikeEdgeSq := 1
  timelikeEdgeSq := -1
  spacelike_pos := one_pos
  timelike_neg := by norm_num
  numFourOneSimplices := 1
  numFourOne_le := le_refl 1

theorem foliatedMesh_nonempty (d : ℕ) : Nonempty (FoliatedMesh d) :=
  ⟨trivialFoliatedMesh d⟩

assert_pure_kernel foliatedMesh_nonempty

noncomputable def FoliatedMesh.numSlices {d : ℕ} (F : FoliatedMesh d) : ℕ :=
  (Finset.univ.image F.timeSlice).card

noncomputable def FoliatedMesh.sliceSize {d : ℕ} (F : FoliatedMesh d) (t : ℕ) : ℕ :=
  (Finset.univ.filter (fun v => F.timeSlice v = t)).card

noncomputable def CDTAction (F : FoliatedMesh 4)
    (kappa0 kappa4 Delta : ℝ) : ℝ :=
  -(kappa0 + 6 * Delta) * (Fintype.card F.mesh.vertices : ℝ) +
  kappa4 * (F.mesh.numSimplices : ℝ) +
  Delta * (((F.mesh.numSimplices : ℝ) - (F.numFourOneSimplices : ℝ)) +
    2 * (F.numFourOneSimplices : ℝ))

theorem CDTAction_eq_total_and_fourOne (F : FoliatedMesh 4)
    (kappa0 kappa4 Delta : ℝ) :
    CDTAction F kappa0 kappa4 Delta =
      -(kappa0 + 6 * Delta) * (Fintype.card F.mesh.vertices : ℝ) +
        (kappa4 + Delta) * (F.mesh.numSimplices : ℝ) +
        Delta * (F.numFourOneSimplices : ℝ) := by
  unfold CDTAction
  ring

theorem CDTAction_zero (F : FoliatedMesh 4) :
    CDTAction F 0 0 0 = 0 := by
  unfold CDTAction
  ring

end PhysProof.Pregeometry
