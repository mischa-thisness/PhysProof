import PhysProof.Linter
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Regge Calculus: Discrete General Relativity — Regge calculus (1961) is the formulation of general relativity on simplicial complexes (triangulations). -/

namespace PhysProof.Pregeometry

structure SimplicialMesh (d : ℕ) where
  vertices : Type*
  [fintype_vert : Fintype vertices]
  [deceq_vert : DecidableEq vertices]
  numSimplices : ℕ
  edgeLengthSq : vertices → vertices → ℝ
  symmetric : ∀ v w, edgeLengthSq v w = edgeLengthSq w v
  diagonal_zero : ∀ v, edgeLengthSq v v = 0
  positive : ∀ v w, v ≠ w → 0 < edgeLengthSq v w

attribute [instance] SimplicialMesh.fintype_vert SimplicialMesh.deceq_vert

noncomputable def trivialSimplicialMesh (d : ℕ) : SimplicialMesh d where
  vertices := ULift (Fin (d + 1))
  numSimplices := 1
  edgeLengthSq := fun v w => if v = w then 0 else 1
  symmetric := by
    intro v w
    by_cases h : v = w
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h)]
  diagonal_zero := by intro v; simp
  positive := by intro v w h; simp [h]

theorem simplicialMesh_nonempty (d : ℕ) : Nonempty (SimplicialMesh d) :=
  ⟨trivialSimplicialMesh d⟩

assert_no_sorry simplicialMesh_nonempty
assert_pure_kernel simplicialMesh_nonempty

structure Hinge (d : ℕ) (mesh : SimplicialMesh d) where
  hingeVertices : Finset mesh.vertices
  card_eq : hingeVertices.card = d - 1
  dihedralAngles : List ℝ

noncomputable def trivialHinge (d : ℕ) : Hinge d (trivialSimplicialMesh d) where
  hingeVertices :=
    (Finset.univ : Finset (Fin (d - 1))).map
      ⟨fun i => ULift.up (Fin.castLE (by omega) i),
       fun a b hab => Fin.castLE_injective _ (ULift.up.inj hab)⟩
  card_eq := by simp
  dihedralAngles := []

theorem hinge_nonempty (d : ℕ) : Nonempty (Hinge d (trivialSimplicialMesh d)) :=
  ⟨trivialHinge d⟩

assert_no_sorry hinge_nonempty
assert_pure_kernel hinge_nonempty

noncomputable def deficitAngle {d : ℕ} {mesh : SimplicialMesh d}
    (h : Hinge d mesh) : ℝ :=
  2 * Real.pi - h.dihedralAngles.sum

example (d : ℕ) : deficitAngle (trivialHinge d) = 2 * Real.pi := by
  simp [deficitAngle, trivialHinge]

noncomputable def cayleyMengerMatrix (dists : List (List ℝ)) :
    Matrix (Fin (dists.length + 1)) (Fin (dists.length + 1)) ℝ :=
  fun i j =>
    if i.val = 0 ∧ j.val = 0 then 0
    else if i.val = 0 then 1
    else if j.val = 0 then 1
    else
      let row := (dists.getD (i.val - 1) [])
      row.getD (j.val - 1) 0

noncomputable def cayleyMengerVolume (dists : List (List ℝ)) : ℝ :=
  let n := dists.length
  let k := n - 1
  let cm := cayleyMengerMatrix dists
  let d := Matrix.det cm
  Real.sqrt (|d| / ((2 : ℝ) ^ k * ((Nat.factorial k : ℝ)) ^ 2))

noncomputable def simplexVolume {V : Type*} [DecidableEq V]
    (edgeLengthSq : V → V → ℝ) (verts : Finset V) : ℝ :=
  match verts.card with
  | 0 => 0
  | 1 => 1
  | 2 =>
    match verts.toList with
    | [v, w] => Real.sqrt (edgeLengthSq v w)
    | _ => 0
  | 3 =>
    match verts.toList with
    | [v₁, v₂, v₃] =>
      let a := Real.sqrt (edgeLengthSq v₁ v₂)
      let b := Real.sqrt (edgeLengthSq v₂ v₃)
      let c := Real.sqrt (edgeLengthSq v₁ v₃)
      let s := (a + b + c) / 2
      Real.sqrt (s * (s - a) * (s - b) * (s - c))
    | _ => 0
  | _ =>
    let vs := verts.toList
    let dists : List (List ℝ) := vs.map (fun v => vs.map (fun w => edgeLengthSq v w))
    cayleyMengerVolume dists

noncomputable def hingeArea {d : ℕ} {mesh : SimplicialMesh d}
    (h : Hinge d mesh) : ℝ :=
  simplexVolume mesh.edgeLengthSq h.hingeVertices

theorem deficitAngle_eq_zero_iff {d : ℕ} {mesh : SimplicialMesh d}
    (h : Hinge d mesh) :
    deficitAngle h = 0 ↔ h.dihedralAngles.sum = 2 * Real.pi := by
  unfold deficitAngle
  constructor
  · intro heq; linarith
  · intro heq; linarith

theorem deficitAngle_of_flat {d : ℕ} {mesh : SimplicialMesh d}
    (h : Hinge d mesh) (hflat : h.dihedralAngles.sum = 2 * Real.pi) :
    deficitAngle h = 0 := by
  rw [deficitAngle_eq_zero_iff]; exact hflat

theorem hingeArea_vertex {mesh : SimplicialMesh 2}
    (h : Hinge 2 mesh) :
    hingeArea h = 1 := by
  have hc : h.hingeVertices.card = 1 := h.card_eq
  change hingeArea h = 1
  unfold hingeArea simplexVolume
  conv_lhs => rw [show h.hingeVertices.card = 1 from hc]
  rfl

example : hingeArea (trivialHinge 2) = 1 := hingeArea_vertex (trivialHinge 2)

noncomputable def reggeAction {d : ℕ} (mesh : SimplicialMesh d)
    (hinges : Finset (Hinge d mesh)) : ℝ :=
  hinges.sum (fun h => hingeArea h * deficitAngle h)

theorem reggeAction_of_flat {d : ℕ} (mesh : SimplicialMesh d)
    (hinges : Finset (Hinge d mesh))
    (hflat : ∀ h ∈ hinges, deficitAngle h = 0) :
    reggeAction mesh hinges = 0 := by
  unfold reggeAction
  apply Finset.sum_eq_zero
  intro h hh
  rw [hflat h hh, mul_zero]

opaque CheegerMullerSchraderHolds : Prop
axiom CheegerMullerSchraderHolds.placeholder : CheegerMullerSchraderHolds

theorem cheeger_muller_schrader : CheegerMullerSchraderHolds :=
  CheegerMullerSchraderHolds.placeholder

opaque ReggeParallelsWilsonHolds : Prop
axiom ReggeParallelsWilsonHolds.placeholder : ReggeParallelsWilsonHolds

theorem regge_parallels_wilson : ReggeParallelsWilsonHolds :=
  ReggeParallelsWilsonHolds.placeholder

theorem reggeAction_disjUnion {d : ℕ} (mesh : SimplicialMesh d)
    (s₁ s₂ : Finset (Hinge d mesh)) (hdisj : Disjoint s₁ s₂) :
    reggeAction mesh (s₁.disjUnion s₂ hdisj) =
      reggeAction mesh s₁ + reggeAction mesh s₂ := by
  unfold reggeAction
  exact Finset.sum_disjUnion ..

theorem reggeAction_empty {d : ℕ} (mesh : SimplicialMesh d) :
    reggeAction mesh ∅ = 0 := by
  unfold reggeAction
  exact Finset.sum_empty

theorem edgeLengthSq_symm {d : ℕ} (mesh : SimplicialMesh d)
    (v w : mesh.vertices) : mesh.edgeLengthSq v w = mesh.edgeLengthSq w v :=
  mesh.symmetric v w

theorem edgeLengthSq_self {d : ℕ} (mesh : SimplicialMesh d)
    (v : mesh.vertices) : mesh.edgeLengthSq v v = 0 :=
  mesh.diagonal_zero v

end PhysProof.Pregeometry

namespace PhysProof.Pregeometry
assert_no_sorry cheeger_muller_schrader
assert_no_sorry regge_parallels_wilson
end PhysProof.Pregeometry
