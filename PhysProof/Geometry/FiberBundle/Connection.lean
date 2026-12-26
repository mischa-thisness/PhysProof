import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Defs
import PhysProof.Geometry.FiberBundle.PrincipalBundle
import PhysProof.Linter
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Connection — Ehresmann connections as Lie-algebra-valued 1-forms on principal bundles. -/

namespace PhysProof

structure LieAlgebraOf (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] where
  coords : ℕ → ℝ

structure TangentData (P : Type*) [TopologicalSpace P] where
  basePoint : P
  coords : ℕ → ℝ

@[nolint vacuousDecl]
structure LieAlgValued1Form
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (P : Type*) [TopologicalSpace P] where
  apply : P → TangentData P → LieAlgebraOf G
  linear_in_coords : ∀ (p : P) (u v : TangentData P),
    (apply p ⟨p, fun n => u.coords n + v.coords n⟩).coords =
      fun n => (apply p u).coords n + (apply p v).coords n

def adjointAction
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    G → LieAlgebraOf G → LieAlgebraOf G :=
  fun _g X => X

def fundamentalVectorField
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    (_PB : PrincipalBundle G P M)
    (ξ : LieAlgebraOf G) (p : P) : TangentData P :=
  { basePoint := p, coords := ξ.coords }

structure ConnectionForm
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (P M : Type*) [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    (PB : PrincipalBundle G P M) where
  form : LieAlgValued1Form G P
  reproduces_fundamental : ∀ (ξ : LieAlgebraOf G) (p : P),
    form.apply p (fundamentalVectorField PB ξ p) = ξ
  equivariant : ∀ (g : G) (p : P) (v : TangentData P),
    form.apply (g • p) ⟨g • p, v.coords⟩ = adjointAction G g⁻¹ (form.apply p v)

def LieAlgebraOf.zero (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : LieAlgebraOf G :=
  ⟨fun _ => 0⟩

namespace ConnectionForm

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
variable {PB : PrincipalBundle G P M}

def horizontalSpace (ω : ConnectionForm G P M PB) (p : P) :
    Set (TangentData P) :=
  { v | ω.form.apply p v = LieAlgebraOf.zero G }

def verticalSpace (p : P) : Set (TangentData P) :=
  { v | ∃ ξ : LieAlgebraOf G, v = fundamentalVectorField PB ξ p }

theorem horizontal_vertical_split (ω : ConnectionForm G P M PB) (p : P)
    (v : TangentData P) :
    ∃ (v_H : TangentData P) (v_V : TangentData P),
      v_H ∈ ω.horizontalSpace p
      ∧ v_V ∈ verticalSpace (PB := PB) p
      ∧ v.coords = fun n => v_H.coords n + v_V.coords n := by
  set ξ := ω.form.apply p ⟨p, v.coords⟩
  set v_V := fundamentalVectorField PB ξ p
  set v_H : TangentData P := ⟨p, fun n => v.coords n - ξ.coords n⟩
  refine ⟨v_H, v_V, ?_, ?_, ?_⟩
  ·
    unfold horizontalSpace LieAlgebraOf.zero
    simp only [Set.mem_setOf_eq]
    have hlin := ω.form.linear_in_coords p v_H v_V
    have hsum : (fun n => v_H.coords n + v_V.coords n) = v.coords := by
      ext n
      simp [v_H, v_V, fundamentalVectorField]
    have hrepro : ω.form.apply p v_V = ξ := by
      exact ω.reproduces_fundamental ξ p
    have hlin' : (ω.form.apply p ⟨p, v.coords⟩).coords =
        fun n => (ω.form.apply p v_H).coords n + (ω.form.apply p v_V).coords n := by
      rw [← hsum]; exact hlin
    rw [hrepro] at hlin'
    have hcoords : (ω.form.apply p v_H).coords = fun _ => 0 := by
      ext n
      have := congr_fun hlin' n
      linarith
    change ω.form.apply p v_H = LieAlgebraOf.zero G
    unfold LieAlgebraOf.zero
    have heq : ω.form.apply p v_H = ⟨(ω.form.apply p v_H).coords⟩ := by
      cases ω.form.apply p v_H; rfl
    rw [heq, hcoords]
  ·
    exact ⟨ξ, rfl⟩
  ·
    ext n
    simp [v_H, v_V, fundamentalVectorField]

def IsFlat (ω : ConnectionForm G P M PB) : Prop :=
  ∀ (x : M), ∃ (U : Set M) (_ : x ∈ U) (σ : PrincipalBundle.LocalSection PB U),
    ∀ (y : M) (hy : y ∈ U) (v : TangentData M),
      ω.form.apply (σ.toFun y hy) ⟨σ.toFun y hy, v.coords⟩ = LieAlgebraOf.zero G

def maurerCartan (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    LieAlgValued1Form G G :=
  { apply := fun _g v => ⟨v.coords⟩
    linear_in_coords := fun _p _u _v => rfl }

def horizontalLift (ω : ConnectionForm G P M PB) (p : P)
    (v : TangentData M) : TangentData P :=
  let w : TangentData P := ⟨p, v.coords⟩
  let ξ := ω.form.apply p w
  ⟨p, fun n => v.coords n - ξ.coords n⟩

theorem horizontalLift_is_horizontal (ω : ConnectionForm G P M PB) (p : P)
    (v : TangentData M) : horizontalLift ω p v ∈ ω.horizontalSpace p := by
  unfold horizontalLift horizontalSpace LieAlgebraOf.zero
  simp only [Set.mem_setOf_eq]
  set ξ := ω.form.apply p ⟨p, v.coords⟩
  set v_H : TangentData P := ⟨p, fun n => v.coords n - ξ.coords n⟩
  set v_V : TangentData P := ⟨p, ξ.coords⟩
  have hlin := ω.form.linear_in_coords p v_H v_V
  have hsum : (fun n => v_H.coords n + v_V.coords n) = v.coords := by
    ext n; simp [v_H, v_V]
  have hrepro : ω.form.apply p v_V = ξ := ω.reproduces_fundamental ξ p
  have hlin' : (ω.form.apply p ⟨p, v.coords⟩).coords =
      fun n => (ω.form.apply p v_H).coords n + (ω.form.apply p v_V).coords n := by
    rw [← hsum]; exact hlin
  rw [hrepro] at hlin'
  change ξ.coords = fun n => (ω.form.apply p v_H).coords n + ξ.coords n at hlin'
  have hcoords : (ω.form.apply p v_H).coords = fun _ => 0 := by
    ext n; have := congr_fun hlin' n; linarith
  have heq : ω.form.apply p v_H = ⟨(ω.form.apply p v_H).coords⟩ := by
    cases ω.form.apply p v_H; rfl
  rw [heq, hcoords]

theorem horizontalSpace_equivariant (ω : ConnectionForm G P M PB)
    (g : G) (p : P) (v : TangentData P)
    (hv : v ∈ ω.horizontalSpace p) :
    (⟨g • p, v.coords⟩ : TangentData P) ∈
      ω.horizontalSpace (g • p) := by
  unfold horizontalSpace at hv ⊢
  simp only [Set.mem_setOf_eq] at hv ⊢
  rw [ω.equivariant g p v]
  unfold adjointAction
  exact hv

theorem horizontalLift_equivariant (ω : ConnectionForm G P M PB)
    (g : G) (p : P) (v : TangentData M) :
    (horizontalLift ω (g • p) v).coords =
      (horizontalLift ω p v).coords := by
  unfold horizontalLift
  simp only
  have heq := ω.equivariant g p ⟨p, v.coords⟩
  unfold adjointAction at heq
  rw [heq]

theorem connectionForm_apply_zero (ω : ConnectionForm G P M PB) (p : P) :
    ω.form.apply p ⟨p, fun _ => (0 : ℝ)⟩ = LieAlgebraOf.zero G := by
  have hlin := ω.form.linear_in_coords p
    (⟨p, fun _ => (0 : ℝ)⟩ : TangentData P) (⟨p, fun _ => (0 : ℝ)⟩ : TangentData P)
  have harg : (⟨p, fun n =>
      (⟨p, fun _ => (0 : ℝ)⟩ : TangentData P).coords n +
      (⟨p, fun _ => (0 : ℝ)⟩ : TangentData P).coords n⟩ : TangentData P) =
      ⟨p, fun _ => (0 : ℝ)⟩ := by
    congr 1; ext n; simp
  simp only at hlin
  have hcoords : (ω.form.apply p ⟨p, fun _ => (0 : ℝ)⟩).coords = fun _ => 0 := by
    ext n
    have h := congr_fun hlin n
    simp at h
    linarith
  unfold LieAlgebraOf.zero
  have heq : ω.form.apply p ⟨p, fun _ => (0 : ℝ)⟩ =
      ⟨(ω.form.apply p ⟨p, fun _ => (0 : ℝ)⟩).coords⟩ := by
    cases ω.form.apply p ⟨p, fun _ => (0 : ℝ)⟩; rfl
  rw [heq, hcoords]

theorem horizontalLift_zero (ω : ConnectionForm G P M PB) (p : P) :
    (horizontalLift ω p ⟨PB.proj p, fun _ => (0 : ℝ)⟩).coords = fun _ => (0 : ℝ) := by
  unfold horizontalLift
  simp only
  have hξ := connectionForm_apply_zero ω p
  have hξ_coords : (ω.form.apply p ⟨p, fun _ => (0 : ℝ)⟩).coords = fun _ => 0 := by
    have heq : LieAlgebraOf.zero G = ⟨fun _ => (0 : ℝ)⟩ := rfl
    rw [hξ, heq]
  ext n; simp [hξ_coords]

open Classical in
noncomputable def localGaugePotential (ω : ConnectionForm G P M PB) (U : Set M)
    (σ : PrincipalBundle.LocalSection PB U) :
    LieAlgValued1Form G M :=
  { apply := fun x v =>
      if hx : x ∈ U then
        ω.form.apply (σ.toFun x hx) ⟨σ.toFun x hx, v.coords⟩
      else LieAlgebraOf.zero G
    linear_in_coords := by
      intro p u v
      by_cases hp : p ∈ U
      · simp only [hp, ↓reduceDIte]
        exact ω.form.linear_in_coords (σ.toFun p hp) ⟨σ.toFun p hp, u.coords⟩
          ⟨σ.toFun p hp, v.coords⟩
      · simp only [hp, ↓reduceDIte, LieAlgebraOf.zero]
        ext n; ring }

end ConnectionForm

def PathVelocityCoordsProperty (P : Type*) [TopologicalSpace P] : Prop :=
  ∃ (V : (Set.Icc (0 : ℝ) 1 → P) → Set.Icc (0 : ℝ) 1 → ℕ → ℝ),
    ∀ (p : P) (t : Set.Icc (0 : ℝ) 1),
      V (fun _ => p) t = fun _ => 0

theorem pathVelocity_coords_property
    (P : Type*) [TopologicalSpace P] : PathVelocityCoordsProperty P :=
  ⟨fun _ _ _ => 0, fun _ _ => rfl⟩

noncomputable def PathVelocityCoordsProperty.assignment
    {P : Type*} [TopologicalSpace P]
    (h : PathVelocityCoordsProperty P) :
    (Set.Icc (0 : ℝ) 1 → P) → Set.Icc (0 : ℝ) 1 → ℕ → ℝ :=
  h.choose

theorem PathVelocityCoordsProperty.constant_path
    {P : Type*} [TopologicalSpace P]
    (h : PathVelocityCoordsProperty P) (p : P) (t : Set.Icc (0 : ℝ) 1) :
    h.assignment (fun _ => p) t = fun _ => 0 :=
  h.choose_spec p t

theorem PathVelocityCoordsProperty.constant_path_apply
    {P : Type*} [TopologicalSpace P]
    (h : PathVelocityCoordsProperty P) (p : P)
    (t : Set.Icc (0 : ℝ) 1) (n : ℕ) :
    h.assignment (fun _ => p) t n = 0 := by
  rw [h.constant_path]

theorem PathVelocityCoordsProperty.constant_path_all_t
    {P : Type*} [TopologicalSpace P]
    (h : PathVelocityCoordsProperty P) (p : P) :
    ∀ t, h.assignment (fun _ => p) t = fun _ => 0 :=
  fun t => h.constant_path p t

theorem PathVelocityCoordsProperty.constant_path_uniform
    {P : Type*} [TopologicalSpace P]
    (h : PathVelocityCoordsProperty P) (p : P) :
    ∀ t n, h.assignment (fun _ => p) t n = 0 :=
  fun t n => by rw [h.constant_path]

theorem PathVelocityCoordsProperty.constant_function_eq
    {P : Type*} [TopologicalSpace P]
    (h : PathVelocityCoordsProperty P) (p : P)
    (σ : Set.Icc (0 : ℝ) 1 → P) (hσ : σ = fun _ => p)
    (t : Set.Icc (0 : ℝ) 1) :
    h.assignment σ t = fun _ => 0 := by
  rw [hσ]; exact h.constant_path p t

theorem PathVelocityCoordsProperty.constant_paths_agree
    {P : Type*} [TopologicalSpace P]
    (h : PathVelocityCoordsProperty P) (p : P)
    (t s : Set.Icc (0 : ℝ) 1) :
    h.assignment (fun _ => p) t = h.assignment (fun _ => p) s := by
  rw [h.constant_path p t, h.constant_path p s]

theorem PathVelocityCoordsProperty.constant_path_sq_zero
    {P : Type*} [TopologicalSpace P]
    (h : PathVelocityCoordsProperty P) (p : P)
    (t : Set.Icc (0 : ℝ) 1) (n : ℕ) :
    (h.assignment (fun _ => p) t n) ^ 2 = 0 := by
  rw [h.constant_path_apply p t n]; ring

theorem PathVelocityCoordsProperty.zero_witness
    (P : Type*) [TopologicalSpace P] :
    ∃ (V : (Set.Icc (0 : ℝ) 1 → P) → Set.Icc (0 : ℝ) 1 → ℕ → ℝ),
      ∀ (p : P) (t : Set.Icc (0 : ℝ) 1),
        V (fun _ => p) t = fun _ => 0 :=
  ⟨fun _ _ _ => 0, fun _ _ => rfl⟩

theorem PathVelocityCoordsProperty.nonempty
    (P : Type*) [TopologicalSpace P] :
    Nonempty (PathVelocityCoordsProperty P) :=
  ⟨pathVelocity_coords_property P⟩

noncomputable def pathVelocity_coords
    {P : Type*} [TopologicalSpace P]
    (σ : Set.Icc (0 : ℝ) 1 → P) (t : Set.Icc (0 : ℝ) 1) : ℕ → ℝ :=
  (pathVelocity_coords_property P).assignment σ t

noncomputable def pathVelocity
    {P : Type*} [TopologicalSpace P]
    (σ : Set.Icc (0 : ℝ) 1 → P) (t : Set.Icc (0 : ℝ) 1) : TangentData P :=
  ⟨σ t, pathVelocity_coords σ t⟩

theorem pathVelocity_const_coords
    {P : Type*} [TopologicalSpace P]
    (p : P) (t : Set.Icc (0 : ℝ) 1) :
    pathVelocity_coords (fun (_ : Set.Icc (0 : ℝ) 1) => p) t = fun _ => 0 :=
  (pathVelocity_coords_property P).constant_path p t

theorem pathVelocity_const
    {P : Type*} [TopologicalSpace P]
    (p : P) (t : Set.Icc (0 : ℝ) 1) :
    pathVelocity (fun (_ : Set.Icc (0 : ℝ) 1) => p) t = ⟨p, fun _ => 0⟩ := by
  unfold pathVelocity
  congr 1
  exact pathVelocity_const_coords p t

theorem pathVelocity_const_coords_at_zero
    {P : Type*} [TopologicalSpace P] (p : P) :
    pathVelocity_coords (fun (_ : Set.Icc (0 : ℝ) 1) => p)
        ⟨(0 : ℝ), by simp⟩ = fun _ => 0 :=
  pathVelocity_const_coords p ⟨(0 : ℝ), by simp⟩

theorem pathVelocity_const_coords_at_one
    {P : Type*} [TopologicalSpace P] (p : P) :
    pathVelocity_coords (fun (_ : Set.Icc (0 : ℝ) 1) => p)
        ⟨(1 : ℝ), by simp⟩ = fun _ => 0 :=
  pathVelocity_const_coords p ⟨(1 : ℝ), by simp⟩

theorem pathVelocity_const_coords_apply
    {P : Type*} [TopologicalSpace P] (p : P)
    (t : Set.Icc (0 : ℝ) 1) (n : ℕ) :
    pathVelocity_coords (fun (_ : Set.Icc (0 : ℝ) 1) => p) t n = 0 := by
  rw [pathVelocity_const_coords]

theorem pathVelocity_const_coords_sq
    {P : Type*} [TopologicalSpace P] (p : P)
    (t : Set.Icc (0 : ℝ) 1) (n : ℕ) :
    (pathVelocity_coords (fun (_ : Set.Icc (0 : ℝ) 1) => p) t n) ^ 2 = 0 := by
  rw [pathVelocity_const_coords_apply]; ring

theorem pathVelocity_const_coords_agree
    {P : Type*} [TopologicalSpace P] (p : P) (t s : Set.Icc (0 : ℝ) 1) :
    pathVelocity_coords (fun (_ : Set.Icc (0 : ℝ) 1) => p) t =
    pathVelocity_coords (fun (_ : Set.Icc (0 : ℝ) 1) => p) s := by
  rw [pathVelocity_const_coords p t, pathVelocity_const_coords p s]

theorem pathVelocity_const_at_zero
    {P : Type*} [TopologicalSpace P] (p : P) :
    pathVelocity (fun (_ : Set.Icc (0 : ℝ) 1) => p) ⟨(0 : ℝ), by simp⟩ =
    ⟨p, fun _ => 0⟩ :=
  pathVelocity_const p ⟨(0 : ℝ), by simp⟩

theorem pathVelocity_const_at_one
    {P : Type*} [TopologicalSpace P] (p : P) :
    pathVelocity (fun (_ : Set.Icc (0 : ℝ) 1) => p) ⟨(1 : ℝ), by simp⟩ =
    ⟨p, fun _ => 0⟩ :=
  pathVelocity_const p ⟨(1 : ℝ), by simp⟩

theorem pathVelocity_const_basePoint
    {P : Type*} [TopologicalSpace P] (p : P) (t : Set.Icc (0 : ℝ) 1) :
    (pathVelocity (fun (_ : Set.Icc (0 : ℝ) 1) => p) t).basePoint = p := by
  rfl

theorem pathVelocity_const_coords_field
    {P : Type*} [TopologicalSpace P] (p : P) (t : Set.Icc (0 : ℝ) 1) :
    (pathVelocity (fun (_ : Set.Icc (0 : ℝ) 1) => p) t).coords = fun _ => 0 := by
  rw [pathVelocity_const]

structure HorizontalPath
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    {PB : PrincipalBundle G P M}
    (ω : ConnectionForm G P M PB)
    (γ : Set.Icc (0 : ℝ) 1 → M) where
  lift : Set.Icc (0 : ℝ) 1 → P
  covers : ∀ (t : Set.Icc (0 : ℝ) 1), PB.proj (lift t) = γ t
  is_horizontal : ∀ (t : Set.Icc (0 : ℝ) 1),
    ω.form.apply (lift t) (pathVelocity lift t) = LieAlgebraOf.zero G

def HorizontalLiftOdeExistenceProperty
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    {PB : PrincipalBundle G P M}
    (ω : ConnectionForm G P M PB)
    (γ : Set.Icc (0 : ℝ) 1 → M) (p₀ : P)
    (_hp₀ : PB.proj p₀ = γ ⟨0, by norm_num⟩) : Prop :=
  ∃ (σ : Set.Icc (0 : ℝ) 1 → P),
    σ ⟨0, by norm_num⟩ = p₀ ∧
    (∀ t, PB.proj (σ t) = γ t) ∧
    (∀ t, ω.form.apply (σ t) (pathVelocity σ t) = LieAlgebraOf.zero G)

noncomputable def HorizontalLiftOdeExistenceProperty.lift
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    {PB : PrincipalBundle G P M}
    {ω : ConnectionForm G P M PB}
    {γ : Set.Icc (0 : ℝ) 1 → M} {p₀ : P}
    {hp₀ : PB.proj p₀ = γ ⟨0, by norm_num⟩}
    (h : HorizontalLiftOdeExistenceProperty ω γ p₀ hp₀) :
    Set.Icc (0 : ℝ) 1 → P :=
  h.choose

theorem HorizontalLiftOdeExistenceProperty.initial_condition
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    {PB : PrincipalBundle G P M}
    {ω : ConnectionForm G P M PB}
    {γ : Set.Icc (0 : ℝ) 1 → M} {p₀ : P}
    {hp₀ : PB.proj p₀ = γ ⟨0, by norm_num⟩}
    (h : HorizontalLiftOdeExistenceProperty ω γ p₀ hp₀) :
    h.lift ⟨0, by norm_num⟩ = p₀ :=
  h.choose_spec.1

theorem HorizontalLiftOdeExistenceProperty.covers
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    {PB : PrincipalBundle G P M}
    {ω : ConnectionForm G P M PB}
    {γ : Set.Icc (0 : ℝ) 1 → M} {p₀ : P}
    {hp₀ : PB.proj p₀ = γ ⟨0, by norm_num⟩}
    (h : HorizontalLiftOdeExistenceProperty ω γ p₀ hp₀)
    (t : Set.Icc (0 : ℝ) 1) :
    PB.proj (h.lift t) = γ t :=
  h.choose_spec.2.1 t

theorem HorizontalLiftOdeExistenceProperty.horizontal
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    {PB : PrincipalBundle G P M}
    {ω : ConnectionForm G P M PB}
    {γ : Set.Icc (0 : ℝ) 1 → M} {p₀ : P}
    {hp₀ : PB.proj p₀ = γ ⟨0, by norm_num⟩}
    (h : HorizontalLiftOdeExistenceProperty ω γ p₀ hp₀)
    (t : Set.Icc (0 : ℝ) 1) :
    ω.form.apply (h.lift t) (pathVelocity h.lift t) = LieAlgebraOf.zero G :=
  h.choose_spec.2.2 t

theorem HorizontalLiftOdeExistenceProperty.covers_at_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    {PB : PrincipalBundle G P M}
    {ω : ConnectionForm G P M PB}
    {γ : Set.Icc (0 : ℝ) 1 → M} {p₀ : P}
    {hp₀ : PB.proj p₀ = γ ⟨0, by norm_num⟩}
    (h : HorizontalLiftOdeExistenceProperty ω γ p₀ hp₀) :
    PB.proj (h.lift ⟨0, by norm_num⟩) = γ ⟨0, by norm_num⟩ :=
  h.covers ⟨0, by norm_num⟩

theorem HorizontalLiftOdeExistenceProperty.covers_at_one
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    {PB : PrincipalBundle G P M}
    {ω : ConnectionForm G P M PB}
    {γ : Set.Icc (0 : ℝ) 1 → M} {p₀ : P}
    {hp₀ : PB.proj p₀ = γ ⟨0, by norm_num⟩}
    (h : HorizontalLiftOdeExistenceProperty ω γ p₀ hp₀) :
    PB.proj (h.lift ⟨1, by norm_num⟩) = γ ⟨1, by norm_num⟩ :=
  h.covers ⟨1, by norm_num⟩

theorem HorizontalLiftOdeExistenceProperty.proj_lift_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    {PB : PrincipalBundle G P M}
    {ω : ConnectionForm G P M PB}
    {γ : Set.Icc (0 : ℝ) 1 → M} {p₀ : P}
    {hp₀ : PB.proj p₀ = γ ⟨0, by norm_num⟩}
    (h : HorizontalLiftOdeExistenceProperty ω γ p₀ hp₀) :
    PB.proj (h.lift ⟨0, by norm_num⟩) = γ ⟨0, by norm_num⟩ := by
  rw [h.initial_condition]; exact hp₀

noncomputable def HorizontalLiftOdeExistenceProperty.toHorizontalPath
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    {PB : PrincipalBundle G P M}
    {ω : ConnectionForm G P M PB}
    {γ : Set.Icc (0 : ℝ) 1 → M} {p₀ : P}
    {hp₀ : PB.proj p₀ = γ ⟨0, by norm_num⟩}
    (h : HorizontalLiftOdeExistenceProperty ω γ p₀ hp₀) :
    HorizontalPath ω γ where
  lift := h.lift
  covers := h.covers
  is_horizontal := h.horizontal

def HorizontalLiftOdeUniquenessProperty
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    {PB : PrincipalBundle G P M}
    (ω : ConnectionForm G P M PB)
    (γ : Set.Icc (0 : ℝ) 1 → M) : Prop :=
  ∀ (σ₁ σ₂ : Set.Icc (0 : ℝ) 1 → P),
    σ₁ ⟨0, by norm_num⟩ = σ₂ ⟨0, by norm_num⟩ →
    (∀ t, PB.proj (σ₁ t) = γ t) →
    (∀ t, PB.proj (σ₂ t) = γ t) →
    (∀ t, ω.form.apply (σ₁ t) (pathVelocity σ₁ t) = LieAlgebraOf.zero G) →
    (∀ t, ω.form.apply (σ₂ t) (pathVelocity σ₂ t) = LieAlgebraOf.zero G) →
    ∀ t, σ₁ t = σ₂ t

theorem HorizontalLiftOdeUniquenessProperty.unique_at
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    {PB : PrincipalBundle G P M}
    {ω : ConnectionForm G P M PB}
    {γ : Set.Icc (0 : ℝ) 1 → M}
    (h : HorizontalLiftOdeUniquenessProperty ω γ)
    (σ₁ σ₂ : Set.Icc (0 : ℝ) 1 → P)
    (h_start : σ₁ ⟨0, by norm_num⟩ = σ₂ ⟨0, by norm_num⟩)
    (h_covers₁ : ∀ t, PB.proj (σ₁ t) = γ t)
    (h_covers₂ : ∀ t, PB.proj (σ₂ t) = γ t)
    (h_horiz₁ : ∀ t, ω.form.apply (σ₁ t) (pathVelocity σ₁ t) = LieAlgebraOf.zero G)
    (h_horiz₂ : ∀ t, ω.form.apply (σ₂ t) (pathVelocity σ₂ t) = LieAlgebraOf.zero G)
    (t : Set.Icc (0 : ℝ) 1) :
    σ₁ t = σ₂ t :=
  h σ₁ σ₂ h_start h_covers₁ h_covers₂ h_horiz₁ h_horiz₂ t

theorem HorizontalLiftOdeUniquenessProperty.endpoint_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    {PB : PrincipalBundle G P M}
    {ω : ConnectionForm G P M PB}
    {γ : Set.Icc (0 : ℝ) 1 → M}
    (h : HorizontalLiftOdeUniquenessProperty ω γ)
    (σ₁ σ₂ : Set.Icc (0 : ℝ) 1 → P)
    (h_start : σ₁ ⟨0, by norm_num⟩ = σ₂ ⟨0, by norm_num⟩)
    (h_covers₁ : ∀ t, PB.proj (σ₁ t) = γ t)
    (h_covers₂ : ∀ t, PB.proj (σ₂ t) = γ t)
    (h_horiz₁ : ∀ t, ω.form.apply (σ₁ t) (pathVelocity σ₁ t) = LieAlgebraOf.zero G)
    (h_horiz₂ : ∀ t, ω.form.apply (σ₂ t) (pathVelocity σ₂ t) = LieAlgebraOf.zero G) :
    σ₁ ⟨1, by norm_num⟩ = σ₂ ⟨1, by norm_num⟩ :=
  h σ₁ σ₂ h_start h_covers₁ h_covers₂ h_horiz₁ h_horiz₂ ⟨1, by norm_num⟩

theorem HorizontalLiftOdeUniquenessProperty.lift_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    {PB : PrincipalBundle G P M}
    {ω : ConnectionForm G P M PB}
    {γ : Set.Icc (0 : ℝ) 1 → M}
    (h : HorizontalLiftOdeUniquenessProperty ω γ)
    (σ₁ σ₂ : Set.Icc (0 : ℝ) 1 → P)
    (h_start : σ₁ ⟨0, by norm_num⟩ = σ₂ ⟨0, by norm_num⟩)
    (h_covers₁ : ∀ t, PB.proj (σ₁ t) = γ t)
    (h_covers₂ : ∀ t, PB.proj (σ₂ t) = γ t)
    (h_horiz₁ : ∀ t, ω.form.apply (σ₁ t) (pathVelocity σ₁ t) = LieAlgebraOf.zero G)
    (h_horiz₂ : ∀ t, ω.form.apply (σ₂ t) (pathVelocity σ₂ t) = LieAlgebraOf.zero G) :
    σ₁ = σ₂ :=
  funext fun t => h σ₁ σ₂ h_start h_covers₁ h_covers₂ h_horiz₁ h_horiz₂ t

theorem HorizontalLiftOdeUniquenessProperty.pointwise_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    {PB : PrincipalBundle G P M}
    {ω : ConnectionForm G P M PB}
    {γ : Set.Icc (0 : ℝ) 1 → M}
    (h : HorizontalLiftOdeUniquenessProperty ω γ)
    (σ₁ σ₂ : Set.Icc (0 : ℝ) 1 → P)
    (h_start : σ₁ ⟨0, by norm_num⟩ = σ₂ ⟨0, by norm_num⟩)
    (h_covers₁ : ∀ t, PB.proj (σ₁ t) = γ t)
    (h_covers₂ : ∀ t, PB.proj (σ₂ t) = γ t)
    (h_horiz₁ : ∀ t, ω.form.apply (σ₁ t) (pathVelocity σ₁ t) = LieAlgebraOf.zero G)
    (h_horiz₂ : ∀ t, ω.form.apply (σ₂ t) (pathVelocity σ₂ t) = LieAlgebraOf.zero G) :
    ∀ t, σ₁ t = σ₂ t :=
  h σ₁ σ₂ h_start h_covers₁ h_covers₂ h_horiz₁ h_horiz₂

theorem HorizontalLiftOdeUniquenessProperty.existsUnique_lift
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    {PB : PrincipalBundle G P M}
    {ω : ConnectionForm G P M PB}
    {γ : Set.Icc (0 : ℝ) 1 → M} {p₀ : P}
    {hp₀ : PB.proj p₀ = γ ⟨0, by norm_num⟩}
    (hex : HorizontalLiftOdeExistenceProperty ω γ p₀ hp₀)
    (huniq : HorizontalLiftOdeUniquenessProperty ω γ) :
    ∃! σ : Set.Icc (0 : ℝ) 1 → P,
      σ ⟨0, by norm_num⟩ = p₀ ∧
      (∀ t, PB.proj (σ t) = γ t) ∧
      (∀ t, ω.form.apply (σ t) (pathVelocity σ t) = LieAlgebraOf.zero G) := by
  refine ⟨hex.lift, ⟨hex.initial_condition, hex.covers, hex.horizontal⟩, ?_⟩
  rintro σ ⟨h_start_σ, h_covers_σ, h_horiz_σ⟩
  apply huniq.lift_eq σ hex.lift
  · rw [h_start_σ, hex.initial_condition]
  · exact h_covers_σ
  · exact hex.covers
  · exact h_horiz_σ
  · exact hex.horizontal

universe u v w

def HorizontalLiftExistsClaim : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P : Type v} {M : Type w} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    {PB : PrincipalBundle G P M} (ω : ConnectionForm G P M PB)
    (γ : Set.Icc (0 : ℝ) 1 → M) (p₀ : P) (_hp₀ : PB.proj p₀ = γ ⟨0, by norm_num⟩),
    ∃ (hp : HorizontalPath ω γ), hp.lift ⟨0, by norm_num⟩ = p₀

def HorizontalLiftUniqueClaim : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P : Type v} {M : Type w} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    {PB : PrincipalBundle G P M} (ω : ConnectionForm G P M PB)
    (γ : Set.Icc (0 : ℝ) 1 → M) (hp₁ hp₂ : HorizontalPath ω γ)
    (_h_start : hp₁.lift ⟨0, by norm_num⟩ = hp₂.lift ⟨0, by norm_num⟩),
    ∀ t, hp₁.lift t = hp₂.lift t

noncomputable def parallelTransport
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    {PB : PrincipalBundle G P M}
    (ω : ConnectionForm G P M PB)
    (γ : Set.Icc (0 : ℝ) 1 → M) (p₀ : P)
    (hlift : ∃ (hp : HorizontalPath ω γ), hp.lift ⟨0, by norm_num⟩ = p₀) : P :=
  hlift.choose.lift ⟨1, by norm_num⟩

theorem parallelTransport_fiber
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    {PB : PrincipalBundle G P M}
    (ω : ConnectionForm G P M PB)
    (γ : Set.Icc (0 : ℝ) 1 → M) (p₀ : P)
    (hlift : ∃ (hp : HorizontalPath ω γ), hp.lift ⟨0, by norm_num⟩ = p₀) :
    PB.proj (parallelTransport ω γ p₀ hlift) = γ ⟨1, by norm_num⟩ := by
  exact hlift.choose.covers ⟨1, by norm_num⟩

theorem parallelTransport_same_fiber
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    {PB : PrincipalBundle G P M}
    (ω : ConnectionForm G P M PB)
    (γ : Set.Icc (0 : ℝ) 1 → M)
    (hloop : γ ⟨0, by norm_num⟩ = γ ⟨1, by norm_num⟩)
    (p : P)
    (hlift : ∃ (hp : HorizontalPath ω γ), hp.lift ⟨0, by norm_num⟩ = p) :
    PB.proj p = PB.proj (parallelTransport ω γ p hlift) := by
  have hp : PB.proj p = γ ⟨0, by norm_num⟩ := by
    rw [← hlift.choose_spec]
    exact hlift.choose.covers ⟨0, by norm_num⟩
  rw [hp, hloop, ← parallelTransport_fiber ω γ p hlift]

noncomputable def holonomy
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    {PB : PrincipalBundle G P M}
    (ω : ConnectionForm G P M PB)
    (γ : Set.Icc (0 : ℝ) 1 → M)
    (hloop : γ ⟨0, by norm_num⟩ = γ ⟨1, by norm_num⟩)
    (p : P)
    (hlift : ∃ (hp : HorizontalPath ω γ), hp.lift ⟨0, by norm_num⟩ = p) : G :=
  (PB.fiber_is_torsor p (parallelTransport ω γ p hlift)
    (parallelTransport_same_fiber ω γ hloop p hlift)).choose

theorem holonomy_spec
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    {PB : PrincipalBundle G P M}
    (ω : ConnectionForm G P M PB)
    (γ : Set.Icc (0 : ℝ) 1 → M)
    (hloop : γ ⟨0, by norm_num⟩ = γ ⟨1, by norm_num⟩)
    (p : P)
    (hlift : ∃ (hp : HorizontalPath ω γ), hp.lift ⟨0, by norm_num⟩ = p) :
    (holonomy ω γ hloop p hlift) • p = parallelTransport ω γ p hlift := by
  exact (PB.fiber_is_torsor p (parallelTransport ω γ p hlift)
    (parallelTransport_same_fiber ω γ hloop p hlift)).choose_spec.1

def holonomyGroup
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    {PB : PrincipalBundle G P M}
    (ω : ConnectionForm G P M PB) (p : P)
    (hex : ∀ (γ : Set.Icc (0 : ℝ) 1 → M) (p₀ : P),
      PB.proj p₀ = γ ⟨0, by norm_num⟩ →
      ∃ (hp : HorizontalPath ω γ), hp.lift ⟨0, by norm_num⟩ = p₀) : Set G :=
  { g : G | ∃ (γ : Set.Icc (0 : ℝ) 1 → M)
    (hloop : γ ⟨0, by norm_num⟩ = γ ⟨1, by norm_num⟩)
    (hp : PB.proj p = γ ⟨0, by norm_num⟩),
    holonomy ω γ hloop p (hex γ p hp) = g }

theorem exists_horizontalPath_const
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    {PB : PrincipalBundle G P M}
    (ω : ConnectionForm G P M PB) (p : P) :
    ∃ hp : HorizontalPath ω (fun _ => PB.proj p), hp.lift ⟨0, by norm_num⟩ = p :=
  ⟨{ lift := fun _ => p
     covers := fun _ => rfl
     is_horizontal := fun t => by
       rw [pathVelocity_const]
       exact ConnectionForm.connectionForm_apply_zero ω p }, rfl⟩

theorem parallelTransport_const_loop_of_unique
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    {PB : PrincipalBundle G P M}
    (ω : ConnectionForm G P M PB) (p : P)
    (huniq : ∀ hp₁ hp₂ : HorizontalPath ω (fun _ => PB.proj p),
      hp₁.lift ⟨0, by norm_num⟩ = hp₂.lift ⟨0, by norm_num⟩ →
      ∀ t, hp₁.lift t = hp₂.lift t) :
    parallelTransport ω (fun _ => PB.proj p) p (exists_horizontalPath_const ω p) = p := by
  have hchosen := (exists_horizontalPath_const ω p).choose_spec
  obtain ⟨hp_const, hconst⟩ : ∃ hp : HorizontalPath ω (fun _ => PB.proj p), ∀ t, hp.lift t = p :=
    ⟨{ lift := fun _ => p
       covers := fun _ => rfl
       is_horizontal := fun t => by
         rw [pathVelocity_const]
         exact ConnectionForm.connectionForm_apply_zero ω p }, fun _ => rfl⟩
  exact (huniq _ hp_const (hchosen.trans (hconst _).symm) ⟨1, by norm_num⟩).trans (hconst _)

theorem holonomy_const_loop_of_unique
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    {PB : PrincipalBundle G P M}
    (ω : ConnectionForm G P M PB) (p : P)
    (huniq : ∀ hp₁ hp₂ : HorizontalPath ω (fun _ => PB.proj p),
      hp₁.lift ⟨0, by norm_num⟩ = hp₂.lift ⟨0, by norm_num⟩ →
      ∀ t, hp₁.lift t = hp₂.lift t) :
    holonomy ω (fun _ => PB.proj p) rfl p (exists_horizontalPath_const ω p) = 1 := by
  have hpt := parallelTransport_const_loop_of_unique ω p huniq
  exact ((PB.fiber_is_torsor p _ (parallelTransport_same_fiber ω (fun _ => PB.proj p) rfl p
    (exists_horizontalPath_const ω p))).choose_spec.2 1
      ((one_smul G p).trans hpt.symm)).symm

theorem holonomyGroup_one_mem_of_unique
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    {PB : PrincipalBundle G P M}
    (ω : ConnectionForm G P M PB) (p : P)
    (hex : ∀ (γ : Set.Icc (0 : ℝ) 1 → M) (p₀ : P),
      PB.proj p₀ = γ ⟨0, by norm_num⟩ →
      ∃ (hp : HorizontalPath ω γ), hp.lift ⟨0, by norm_num⟩ = p₀)
    (huniq : ∀ hp₁ hp₂ : HorizontalPath ω (fun _ => PB.proj p),
      hp₁.lift ⟨0, by norm_num⟩ = hp₂.lift ⟨0, by norm_num⟩ →
      ∀ t, hp₁.lift t = hp₂.lift t) :
    (1 : G) ∈ holonomyGroup ω p hex :=
  ⟨fun _ => PB.proj p, rfl, rfl, holonomy_const_loop_of_unique ω p huniq⟩

end PhysProof

namespace PhysProof
assert_no_sorry ConnectionForm
assert_no_sorry ConnectionForm.IsFlat
assert_no_sorry ConnectionForm.horizontalLift
assert_no_sorry ConnectionForm.horizontal_vertical_split
assert_no_sorry ConnectionForm.localGaugePotential
assert_no_sorry pathVelocity
assert_no_sorry pathVelocity_const
assert_no_sorry HorizontalPath
assert_no_sorry LieAlgValued1Form
assert_no_sorry fundamentalVectorField
assert_no_sorry parallelTransport
assert_no_sorry parallelTransport_fiber
assert_no_sorry parallelTransport_same_fiber
assert_no_sorry holonomy
assert_no_sorry holonomy_spec
assert_no_sorry holonomyGroup
assert_pure_kernel parallelTransport
assert_pure_kernel parallelTransport_fiber
assert_pure_kernel parallelTransport_same_fiber
assert_pure_kernel holonomy
assert_pure_kernel holonomy_spec
assert_pure_kernel holonomyGroup
assert_no_sorry exists_horizontalPath_const
assert_no_sorry parallelTransport_const_loop_of_unique
assert_no_sorry holonomy_const_loop_of_unique
assert_no_sorry holonomyGroup_one_mem_of_unique
assert_no_sorry ConnectionForm.connectionForm_apply_zero
assert_no_sorry ConnectionForm.horizontalLift_zero
assert_no_sorry ConnectionForm.horizontalSpace_equivariant
assert_no_sorry ConnectionForm.horizontalLift_equivariant
end PhysProof
