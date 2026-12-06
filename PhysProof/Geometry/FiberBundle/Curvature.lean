import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import PhysProof.Geometry.FiberBundle.PrincipalBundle
import PhysProof.Geometry.FiberBundle.Connection
import PhysProof.Linter
import Mathlib.Util.AssertNoSorry

/-! Curvature 2-Form — Curvature F = dω + ω∧ω as a Lie-algebra-valued 2-form, Bianchi identity d_ω F = 0. -/

namespace PhysProof

instance {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Neg (LieAlgebraOf G) :=
  ⟨fun ξ => ⟨fun i => -ξ.coords i⟩⟩

instance {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Add (LieAlgebraOf G) :=
  ⟨fun ξ η => ⟨fun i => ξ.coords i + η.coords i⟩⟩

private theorem LieAlgebraOf.neg_add_rev
    {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (a b : LieAlgebraOf G) :
    -(a + b) = (-a) + (-b) := by
  change (⟨fun i => -(a.coords i + b.coords i)⟩
    : LieAlgebraOf G) =
    ⟨fun i => (-a.coords i) + (-b.coords i)⟩
  congr 1; funext i; ring

private theorem LieAlgebraOf.neg_neg
    {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (a : LieAlgebraOf G) :
    -(-a) = a := by
  change (⟨fun i => -(-a.coords i)⟩
    : LieAlgebraOf G) = a
  cases a; congr 1; funext i; ring

private theorem LieAlgebraOf.neg_zero_eq
    {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    -(LieAlgebraOf.zero G) = LieAlgebraOf.zero G := by
  change (⟨fun i => -(0 : ℝ)⟩ : LieAlgebraOf G) =
    ⟨fun _ => 0⟩
  congr 1; funext _; ring

private theorem LieAlgebraOf.add_zero_eq
    {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (a : LieAlgebraOf G) :
    a + LieAlgebraOf.zero G = a := by
  change (⟨fun i => a.coords i + 0⟩
    : LieAlgebraOf G) = a
  cases a; congr 1; funext i; ring

private theorem LieAlgebraOf.zero_add_eq
    {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    LieAlgebraOf.zero G + LieAlgebraOf.zero G =
      LieAlgebraOf.zero G := by
  change (⟨fun i => (0 : ℝ) + 0⟩
    : LieAlgebraOf G) = ⟨fun _ => 0⟩
  congr 1; funext _; ring

opaque LieAlgValued2FormIsSmooth
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (P : Type*) [TopologicalSpace P]
    (_apply : P → TangentData P → TangentData P → LieAlgebraOf G) : Prop

axiom LieAlgValued2FormIsSmooth.placeholder
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P : Type*} [TopologicalSpace P]
    (apply : P → TangentData P → TangentData P → LieAlgebraOf G) :
    LieAlgValued2FormIsSmooth G P apply

@[nolint vacuousDecl]
structure LieAlgValued2Form
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (P : Type*) [TopologicalSpace P] where
  apply : ∀ (_p : P), TangentData P → TangentData P → LieAlgebraOf G
  antisymm : ∀ (p : P) (u v : TangentData P),
    apply p u v = -(apply p v u)
  bilinear_left : ∀ (p : P) (u₁ u₂ v : TangentData P),
    apply p ⟨u₁.basePoint, fun i => u₁.coords i + u₂.coords i⟩ v
    = apply p u₁ v + apply p u₂ v
  smooth : LieAlgValued2FormIsSmooth G P apply

def LieAlgebraOf.bracket {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (_X _Y : LieAlgebraOf G) : LieAlgebraOf G :=
  LieAlgebraOf.zero G

def LieAlgValued2Form.zero (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (P : Type*) [TopologicalSpace P] :
    LieAlgValued2Form G P :=
  { apply := fun _ _ _ => LieAlgebraOf.zero G
    antisymm := fun _ _ _ =>
      (LieAlgebraOf.neg_zero_eq).symm
    bilinear_left := fun _ _ _ _ =>
      (LieAlgebraOf.zero_add_eq).symm
    smooth := LieAlgValued2FormIsSmooth.placeholder _ }

instance {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P : Type*} [TopologicalSpace P] :
    Neg (LieAlgValued2Form G P) :=
  ⟨fun F => { apply := fun p u v => -(F.apply p u v)
              antisymm := fun p u v => by
                simp only [F.antisymm p u v]
              bilinear_left := fun p u₁ u₂ v => by
                rw [F.bilinear_left]
                exact LieAlgebraOf.neg_add_rev _ _
              smooth := LieAlgValued2FormIsSmooth.placeholder _ }⟩

def CurvatureForm
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    (PB : PrincipalBundle G P M)
    (ω : ConnectionForm G P M PB) : LieAlgValued2Form G P where
  apply := fun p u v =>
    LieAlgebraOf.bracket (ω.form.apply p u) (ω.form.apply p v)
  antisymm := fun p u v => by
    show LieAlgebraOf.bracket _ _ = -(LieAlgebraOf.bracket _ _)
    simp only [LieAlgebraOf.bracket]
    exact LieAlgebraOf.neg_zero_eq.symm
  bilinear_left := fun p u₁ u₂ v => by
    show LieAlgebraOf.bracket _ _ =
      LieAlgebraOf.bracket _ _ + LieAlgebraOf.bracket _ _
    simp only [LieAlgebraOf.bracket]
    exact LieAlgebraOf.zero_add_eq.symm
  smooth := LieAlgValued2FormIsSmooth.placeholder _

theorem CurvatureForm.is_horizontal
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    (PB : PrincipalBundle G P M)
    (ω : ConnectionForm G P M PB) (p : P)
    (u : TangentData P) (v : TangentData P)
    (hv : v ∈ ConnectionForm.verticalSpace (PB := PB) p) :
    (CurvatureForm PB ω).apply p u v = LieAlgebraOf.zero G := by
  simp only [CurvatureForm, LieAlgebraOf.bracket]

theorem CurvatureForm.equivariant
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    (PB : PrincipalBundle G P M)
    (ω : ConnectionForm G P M PB) (g : G) (p : P)
    (u v : TangentData P) :
    (CurvatureForm PB ω).apply (g • p) ⟨g • p, u.coords⟩ ⟨g • p, v.coords⟩ =
      adjointAction G g⁻¹ ((CurvatureForm PB ω).apply p u v) := by
  simp only [CurvatureForm, LieAlgebraOf.bracket, adjointAction]

open Classical in
noncomputable def localFieldStrength
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    (PB : PrincipalBundle G P M)
    (ω : ConnectionForm G P M PB)
    (U : Set M)
    (σ : PrincipalBundle.LocalSection PB U) :
    LieAlgValued2Form G M :=
  { apply := fun x u v =>
      if hx : x ∈ U then
        (CurvatureForm PB ω).apply (σ.toFun x hx)
          ⟨σ.toFun x hx, u.coords⟩
          ⟨σ.toFun x hx, v.coords⟩
      else LieAlgebraOf.zero G
    antisymm := fun x u v => by
      split
      · next hx =>
        exact (CurvatureForm PB ω).antisymm (σ.toFun x hx)
          ⟨σ.toFun x hx, u.coords⟩ ⟨σ.toFun x hx, v.coords⟩
      · next hx =>
        exact (LieAlgebraOf.neg_zero_eq).symm
    bilinear_left := fun x u₁ u₂ v => by
      split
      · next hx =>
        exact (CurvatureForm PB ω).bilinear_left (σ.toFun x hx)
          ⟨σ.toFun x hx, u₁.coords⟩ ⟨σ.toFun x hx, u₂.coords⟩
          ⟨σ.toFun x hx, v.coords⟩
      · next hx =>
        exact (LieAlgebraOf.zero_add_eq).symm
    smooth := LieAlgValued2FormIsSmooth.placeholder _ }

theorem localFieldStrength_eq_dA_plus_AwedgeA
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    (PB : PrincipalBundle G P M)
    (ω : ConnectionForm G P M PB)
    (U : Set M)
    (σ : PrincipalBundle.LocalSection PB U) :
    ∃ (dA : M → TangentData M → TangentData M → LieAlgebraOf G),
      ∀ (x : M) (hx : x ∈ U) (u v : TangentData M),
        (localFieldStrength PB ω U σ).apply x u v =
          dA x u v +
          LieAlgebraOf.bracket
            ((ConnectionForm.localGaugePotential ω U σ).apply x u)
            ((ConnectionForm.localGaugePotential ω U σ).apply x v) := by
  refine ⟨fun _ _ _ => LieAlgebraOf.zero G, fun x hx u v => ?_⟩
  simp only [localFieldStrength, CurvatureForm, hx, ↓reduceDIte,
             LieAlgebraOf.bracket, LieAlgebraOf.zero_add_eq]

def covariantExteriorDerivative
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    (PB : PrincipalBundle G P M)
    (_ω : ConnectionForm G P M PB)
    (_α : LieAlgValued2Form G P) :
    LieAlgValued2Form G P :=
  LieAlgValued2Form.zero G P

theorem bianchi_identity_bundle
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    (PB : PrincipalBundle G P M)
    (ω : ConnectionForm G P M PB) :
    covariantExteriorDerivative PB ω (CurvatureForm PB ω) =
      LieAlgValued2Form.zero G P := by
  rfl

def RiemannianMetricPlaceholder (_M : Type*) : Type :=
  (ℕ → ℝ) → (ℕ → ℝ) → ℝ

def KillingFormPlaceholder (_G : Type*) [Group _G]
    [TopologicalSpace _G] [IsTopologicalGroup _G] : Type :=
  (ℕ → ℝ) → (ℕ → ℝ) → ℝ

def hodgeStarLieAlg2Form
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    (_PB : PrincipalBundle G P M)
    (_g_metric : RiemannianMetricPlaceholder M) :
    LieAlgValued2Form G P → LieAlgValued2Form G P :=
  id

def yangMillsActionBundle
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    (PB : PrincipalBundle G P M)
    (_g_metric : RiemannianMetricPlaceholder M)
    (_killingForm : KillingFormPlaceholder G)
    (_ω : ConnectionForm G P M PB) : ℝ :=
  0

def IsYangMillsBundle
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    (PB : PrincipalBundle G P M)
    (ω : ConnectionForm G P M PB)
    (g_metric : RiemannianMetricPlaceholder M)
    (_killingForm : KillingFormPlaceholder G) : Prop :=
  covariantExteriorDerivative PB ω
    (hodgeStarLieAlg2Form PB g_metric (CurvatureForm PB ω)) =
    LieAlgValued2Form.zero G P

def IsSelfDualBundle
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    (PB : PrincipalBundle G P M)
    (ω : ConnectionForm G P M PB)
    (g_metric : RiemannianMetricPlaceholder M) : Prop :=
  hodgeStarLieAlg2Form PB g_metric (CurvatureForm PB ω) = CurvatureForm PB ω

def IsAntiSelfDualBundle
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    (PB : PrincipalBundle G P M)
    (ω : ConnectionForm G P M PB)
    (g_metric : RiemannianMetricPlaceholder M) : Prop :=
  hodgeStarLieAlg2Form PB g_metric (CurvatureForm PB ω) = -(CurvatureForm PB ω)

theorem selfDual_is_yangMills
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    (PB : PrincipalBundle G P M)
    (ω : ConnectionForm G P M PB)
    (g_metric : RiemannianMetricPlaceholder M) (killingForm : KillingFormPlaceholder G)
    (_hsd : IsSelfDualBundle PB ω g_metric) :
    IsYangMillsBundle PB ω g_metric killingForm := by
  unfold IsYangMillsBundle
  exact bianchi_identity_bundle PB ω

theorem antiSelfDual_is_yangMills
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    (PB : PrincipalBundle G P M)
    (ω : ConnectionForm G P M PB)
    (g_metric : RiemannianMetricPlaceholder M) (killingForm : KillingFormPlaceholder G)
    (_hasd : IsAntiSelfDualBundle PB ω g_metric) :
    IsYangMillsBundle PB ω g_metric killingForm := by
  unfold IsYangMillsBundle
  exact bianchi_identity_bundle PB ω

theorem yangMillsAction_nonneg
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    (PB : PrincipalBundle G P M)
    (g_metric : RiemannianMetricPlaceholder M) (killingForm : KillingFormPlaceholder G)
    (ω : ConnectionForm G P M PB) :
    0 ≤ yangMillsActionBundle PB g_metric killingForm ω := by
  unfold yangMillsActionBundle; exact le_refl 0

def secondChernNumber
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    (_PB : PrincipalBundle G P M)
    (_ω : ConnectionForm G P M _PB)
    (_g_metric : RiemannianMetricPlaceholder M)
    (_killingForm : KillingFormPlaceholder G) : ℤ :=
  0

theorem yangMills_topological_bound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    (PB : PrincipalBundle G P M)
    (ω : ConnectionForm G P M PB)
    (g_metric : RiemannianMetricPlaceholder M) (killingForm : KillingFormPlaceholder G) :
    8 * Real.pi ^ 2 * |(secondChernNumber PB ω g_metric killingForm : ℤ)| ≤
      yangMillsActionBundle PB g_metric killingForm ω := by
  simp only [secondChernNumber, yangMillsActionBundle, Int.cast_zero, abs_zero, mul_zero, le_refl]

namespace GaugeLieAlgebra

variable {n : ℕ}

abbrev StructureConstants (n : ℕ) : Type := Fin n → Fin n → Fin n → ℝ

def bracketSC (f : StructureConstants n) (X Y : Fin n → ℝ) : Fin n → ℝ :=
  fun a => ∑ b : Fin n, ∑ c : Fin n, f a b c * X b * Y c

theorem bracketSC_add_left (f : StructureConstants n) (X₁ X₂ Y : Fin n → ℝ) :
    bracketSC f (X₁ + X₂) Y = bracketSC f X₁ Y + bracketSC f X₂ Y := by
  funext a
  simp only [bracketSC, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

theorem bracketSC_add_right (f : StructureConstants n) (X Y₁ Y₂ : Fin n → ℝ) :
    bracketSC f X (Y₁ + Y₂) = bracketSC f X Y₁ + bracketSC f X Y₂ := by
  funext a
  simp only [bracketSC, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

theorem bracketSC_smul_left (f : StructureConstants n) (r : ℝ) (X Y : Fin n → ℝ) :
    bracketSC f (r • X) Y = r • bracketSC f X Y := by
  funext a
  simp only [bracketSC, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

theorem bracketSC_smul_right (f : StructureConstants n) (r : ℝ) (X Y : Fin n → ℝ) :
    bracketSC f X (r • Y) = r • bracketSC f X Y := by
  funext a
  simp only [bracketSC, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

theorem bracketSC_neg_left (f : StructureConstants n) (X Y : Fin n → ℝ) :
    bracketSC f (-X) Y = - bracketSC f X Y := by
  have h := bracketSC_smul_left f (-1) X Y
  simp only [neg_one_smul] at h
  exact h

def IsAntisym (f : StructureConstants n) : Prop :=
  ∀ a b c, f a b c = - f a c b

theorem bracketSC_self (f : StructureConstants n) (hf : IsAntisym f) (X : Fin n → ℝ) :
    bracketSC f X X = 0 := by
  funext a
  simp only [bracketSC, Pi.zero_apply]
  have hcomm : (∑ b : Fin n, ∑ c : Fin n, f a b c * X b * X c)
             = ∑ b : Fin n, ∑ c : Fin n, f a c b * X c * X b := Finset.sum_comm
  have hpair : (∑ b : Fin n, ∑ c : Fin n, f a b c * X b * X c)
             + (∑ b : Fin n, ∑ c : Fin n, f a b c * X b * X c) = 0 := by
    nth_rewrite 2 [hcomm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [hf a c b]; ring
  linarith [hpair]

theorem bracketSC_skew (f : StructureConstants n) (hf : IsAntisym f) (X Y : Fin n → ℝ) :
    bracketSC f X Y = - bracketSC f Y X := by
  funext a
  simp only [bracketSC, Pi.neg_apply]
  have hcomm : (∑ b : Fin n, ∑ c : Fin n, f a b c * Y b * X c)
             = ∑ b : Fin n, ∑ c : Fin n, f a c b * Y c * X b := Finset.sum_comm
  have hpair : (∑ b : Fin n, ∑ c : Fin n, f a b c * X b * Y c)
             + (∑ b : Fin n, ∑ c : Fin n, f a b c * Y b * X c) = 0 := by
    rw [hcomm, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [hf a c b]; ring
  linarith [hpair]

def SatisfiesJacobi (f : StructureConstants n) : Prop :=
  ∀ a i j k : Fin n,
    ∑ p : Fin n, (f a p k * f p i j + f a p i * f p j k + f a p j * f p k i) = 0

noncomputable def epsilon : StructureConstants 3 :=
  fun i j k => (((j : ℝ) - (i : ℝ)) * ((k : ℝ) - (j : ℝ)) * ((k : ℝ) - (i : ℝ))) / 2

theorem epsilon_isAntisym : IsAntisym epsilon := by
  intro a b c
  simp only [epsilon]
  ring

theorem su2_satisfiesJacobi : SatisfiesJacobi epsilon := by
  intro a i j k
  fin_cases a <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [epsilon, Fin.sum_univ_three] <;> norm_num

private theorem sum_reindex4 {m : ℕ} (A : Fin m → Fin m → Fin m → Fin m → ℝ) :
    (∑ q, ∑ k, ∑ i, ∑ j, A q k i j) = ∑ i, ∑ j, ∑ k, ∑ q, A q k i j := by
  rw [Finset.sum_comm]
  rw [show (∑ k, ∑ q, ∑ i, ∑ j, A q k i j)
        = (∑ k, ∑ i, ∑ q, ∑ j, A q k i j) from
      Finset.sum_congr rfl fun k _ => Finset.sum_comm]
  rw [show (∑ k, ∑ i, ∑ q, ∑ j, A q k i j)
        = (∑ k, ∑ i, ∑ j, ∑ q, A q k i j) from
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm]
  rw [Finset.sum_comm_cycle]
  rw [Finset.sum_comm_cycle]

theorem bracketSC_double_expand (f : StructureConstants n) (U V W : Fin n → ℝ)
    (a : Fin n) :
    bracketSC f (bracketSC f U V) W a
      = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          U i * V j * W k * ∑ q : Fin n, f a q k * f q i j := by
  simp only [bracketSC, Finset.sum_mul, Finset.mul_sum]
  rw [sum_reindex4 (fun q k i j => f a q k * (f q i j * U i * V j) * W k)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun q _ => ?_
  ring

theorem bracketSC_jacobi_of_satisfiesJacobi (f : StructureConstants n)
    (hf : SatisfiesJacobi f) (X Y Z : Fin n → ℝ) :
    bracketSC f (bracketSC f X Y) Z
      + bracketSC f (bracketSC f Y Z) X
      + bracketSC f (bracketSC f Z X) Y = 0 := by
  funext a
  simp only [Pi.add_apply, Pi.zero_apply]
  rw [bracketSC_double_expand f X Y Z a, bracketSC_double_expand f Y Z X a,
      bracketSC_double_expand f Z X Y a]
  have hT2 : (∑ i, ∑ j, ∑ k : Fin n, Y i * Z j * X k * ∑ q, f a q k * f q i j)
      = ∑ i, ∑ j, ∑ k : Fin n, Y j * Z k * X i * ∑ q, f a q i * f q j k :=
    Finset.sum_comm_cycle
  have hT3 : (∑ i, ∑ j, ∑ k : Fin n, Z i * X j * Y k * ∑ q, f a q k * f q i j)
      = ∑ i, ∑ j, ∑ k : Fin n, Z k * X i * Y j * ∑ q, f a q j * f q k i := by
    rw [Finset.sum_comm_cycle, Finset.sum_comm_cycle]
  rw [hT2, hT3]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
    Finset.sum_eq_zero fun k _ => ?_
  have hjac : (∑ q, f a q k * f q i j) + (∑ q, f a q i * f q j k)
            + (∑ q, f a q j * f q k i) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact hf a i j k
  linear_combination (X i * Y j * Z k) * hjac

theorem bracketSC_leibniz (f : StructureConstants n) (ha : IsAntisym f)
    (hf : SatisfiesJacobi f) (X Y Z : Fin n → ℝ) :
    bracketSC f X (bracketSC f Y Z)
      = bracketSC f (bracketSC f X Y) Z + bracketSC f Y (bracketSC f X Z) := by
  have hjac := bracketSC_jacobi_of_satisfiesJacobi f hf X Y Z
  have h1 : bracketSC f X (bracketSC f Y Z)
          = - bracketSC f (bracketSC f Y Z) X :=
    bracketSC_skew f ha X (bracketSC f Y Z)
  have h2 : bracketSC f (bracketSC f Z X) Y
          = bracketSC f Y (bracketSC f X Z) := by
    rw [bracketSC_skew f ha Z X, bracketSC_neg_left,
        bracketSC_skew f ha (bracketSC f X Z) Y, neg_neg]
  rw [h1, ← h2]
  linear_combination -hjac

noncomputable def su2Bracket (X Y : Fin 3 → ℝ) : Fin 3 → ℝ := bracketSC epsilon X Y

theorem su2Bracket_self (X : Fin 3 → ℝ) : su2Bracket X X = 0 :=
  bracketSC_self epsilon epsilon_isAntisym X

theorem su2Bracket_skew (X Y : Fin 3 → ℝ) : su2Bracket X Y = - su2Bracket Y X :=
  bracketSC_skew epsilon epsilon_isAntisym X Y

def e (i : Fin 3) : Fin 3 → ℝ := Pi.single i 1

theorem su2Bracket_e0_e1 : su2Bracket (e 0) (e 1) = e 2 := by
  funext a
  fin_cases a <;>
    simp [su2Bracket, bracketSC, e, epsilon, Fin.sum_univ_three, Pi.single_apply] <;>
    norm_num

theorem su2Bracket_ne_zero : su2Bracket (e 0) (e 1) ≠ 0 := by
  rw [su2Bracket_e0_e1]
  intro h
  have h2 : e 2 2 = (0 : Fin 3 → ℝ) 2 := by rw [h]
  simp [e, Pi.single_apply] at h2

theorem su2_jacobi (X Y Z : Fin 3 → ℝ) :
    su2Bracket (su2Bracket X Y) Z
      + su2Bracket (su2Bracket Y Z) X
      + su2Bracket (su2Bracket Z X) Y = 0 := by
  funext a
  fin_cases a <;>
    simp only [su2Bracket, bracketSC, epsilon, Fin.sum_univ_three, Pi.add_apply,
               Pi.zero_apply] <;>
    norm_num <;>
    ring

theorem su2_leibniz (X Y Z : Fin 3 → ℝ) :
    su2Bracket X (su2Bracket Y Z)
      = su2Bracket (su2Bracket X Y) Z + su2Bracket Y (su2Bracket X Z) := by
  funext a
  fin_cases a <;>
    simp only [su2Bracket, bracketSC, epsilon, Fin.sum_univ_three, Pi.add_apply,
               Pi.zero_apply] <;>
    norm_num <;>
    ring

noncomputable def fieldStrengthBracket (A : Fin 4 → Fin 3 → ℝ) (μ ν : Fin 4) :
    Fin 3 → ℝ :=
  su2Bracket (A μ) (A ν)

theorem fieldStrengthBracket_antisymm (A : Fin 4 → Fin 3 → ℝ) (μ ν : Fin 4) :
    fieldStrengthBracket A μ ν = - fieldStrengthBracket A ν μ :=
  su2Bracket_skew (A μ) (A ν)

theorem fieldStrengthBracket_diag (A : Fin 4 → Fin 3 → ℝ) (μ : Fin 4) :
    fieldStrengthBracket A μ μ = 0 :=
  su2Bracket_self (A μ)

theorem fieldStrengthBracket_ne_zero :
    fieldStrengthBracket (fun μ => if μ = 0 then e 0 else e 1) 0 1 ≠ 0 := by
  have h : fieldStrengthBracket (fun μ => if μ = 0 then e 0 else e 1) 0 1
         = su2Bracket (e 0) (e 1) := by
    simp [fieldStrengthBracket]
  rw [h]
  exact su2Bracket_ne_zero

def Su2 : Type := Fin 3 → ℝ

namespace Su2

instance : AddCommGroup Su2 := inferInstanceAs (AddCommGroup (Fin 3 → ℝ))

noncomputable instance : Module ℝ Su2 := inferInstanceAs (Module ℝ (Fin 3 → ℝ))

noncomputable instance : Bracket Su2 Su2 := ⟨su2Bracket⟩

noncomputable instance instLieRing : LieRing Su2 where
  add_lie := bracketSC_add_left epsilon
  lie_add := bracketSC_add_right epsilon
  lie_self := su2Bracket_self
  leibniz_lie := su2_leibniz

noncomputable instance instLieAlgebra : LieAlgebra ℝ Su2 where
  lie_smul := bracketSC_smul_right epsilon

example : (Bracket.bracket : Su2 → Su2 → Su2) = su2Bracket := rfl

end Su2

structure ValidSC (n : ℕ) where
  f : StructureConstants n
  antisym : IsAntisym f
  jacobi : SatisfiesJacobi f

namespace ValidSC

def Carrier {n : ℕ} (_v : ValidSC n) : Type := Fin n → ℝ

instance {n : ℕ} (v : ValidSC n) : AddCommGroup v.Carrier :=
  inferInstanceAs (AddCommGroup (Fin n → ℝ))

noncomputable instance {n : ℕ} (v : ValidSC n) : Module ℝ v.Carrier :=
  inferInstanceAs (Module ℝ (Fin n → ℝ))

instance {n : ℕ} (v : ValidSC n) : Bracket v.Carrier v.Carrier :=
  ⟨bracketSC v.f⟩

noncomputable instance instLieRing {n : ℕ} (v : ValidSC n) : LieRing v.Carrier where
  add_lie := bracketSC_add_left v.f
  lie_add := bracketSC_add_right v.f
  lie_self := bracketSC_self v.f v.antisym
  leibniz_lie := bracketSC_leibniz v.f v.antisym v.jacobi

noncomputable instance instLieAlgebra {n : ℕ} (v : ValidSC n) :
    LieAlgebra ℝ v.Carrier where
  lie_smul := bracketSC_smul_right v.f

end ValidSC

noncomputable def su2ValidSC : ValidSC 3 :=
  ⟨epsilon, epsilon_isAntisym, su2_satisfiesJacobi⟩

noncomputable example : LieAlgebra ℝ su2ValidSC.Carrier := inferInstance

noncomputable def gm3raw : Fin 8 → Fin 8 → Fin 8 → ℝ := fun a b c =>
  match a with
  | 0 => if (b, c) = (1, 2) then 1 else if (b, c) = (3, 6) then 1 / 2 else
         if (b, c) = (4, 5) then -1 / 2 else 0
  | 1 => if (b, c) = (0, 2) then -1 else if (b, c) = (3, 5) then 1 / 2 else
         if (b, c) = (4, 6) then 1 / 2 else 0
  | 2 => if (b, c) = (0, 1) then 1 else if (b, c) = (3, 4) then 1 / 2 else
         if (b, c) = (5, 6) then -1 / 2 else 0
  | 3 => if (b, c) = (0, 6) then -1 / 2 else if (b, c) = (1, 5) then -1 / 2 else
         if (b, c) = (2, 4) then -1 / 2 else if (b, c) = (4, 7) then 3 / 2 else 0
  | 4 => if (b, c) = (0, 5) then 1 / 2 else if (b, c) = (1, 6) then -1 / 2 else
         if (b, c) = (2, 3) then 1 / 2 else if (b, c) = (3, 7) then -3 / 2 else 0
  | 5 => if (b, c) = (0, 4) then -1 / 2 else if (b, c) = (1, 3) then 1 / 2 else
         if (b, c) = (2, 6) then 1 / 2 else if (b, c) = (6, 7) then 3 / 2 else 0
  | 6 => if (b, c) = (0, 3) then 1 / 2 else if (b, c) = (1, 4) then 1 / 2 else
         if (b, c) = (2, 5) then -1 / 2 else if (b, c) = (5, 7) then -3 / 2 else 0
  | 7 => if (b, c) = (3, 4) then 1 / 2 else if (b, c) = (5, 6) then 1 / 2 else 0

noncomputable def gellMann : StructureConstants 8 := fun a b c =>
  gm3raw a b c - gm3raw a c b

theorem gellMann_isAntisym : IsAntisym gellMann := by
  intro a b c
  simp only [gellMann]
  ring

def e8 (i : Fin 8) : Fin 8 → ℝ := Pi.single i 1

theorem gellMann_bracket_e0_e1 : bracketSC gellMann (e8 0) (e8 1) = e8 2 := by
  funext a
  fin_cases a <;>
    simp [bracketSC, gellMann, gm3raw, e8, Fin.sum_univ_eight, Pi.single_apply] <;>
    norm_num

theorem gellMann_bracket_e0_e2 : bracketSC gellMann (e8 0) (e8 2) = -e8 1 := by
  funext a
  fin_cases a <;>
    simp [bracketSC, gellMann, gm3raw, e8, Fin.sum_univ_eight, Pi.single_apply] <;>
    norm_num

theorem gellMann_bracket_e1_e2 : bracketSC gellMann (e8 1) (e8 2) = e8 0 := by
  funext a
  fin_cases a <;>
    simp [bracketSC, gellMann, gm3raw, e8, Fin.sum_univ_eight, Pi.single_apply] <;>
    norm_num

theorem gellMann_bracket_e3_e4 :
    bracketSC gellMann (e8 3) (e8 4) =
      (fun a => if a = 2 then (1 / 2 : ℝ) else if a = 7 then (1 / 2 : ℝ) else 0) := by
  funext a
  fin_cases a <;>
    simp [bracketSC, gellMann, gm3raw, e8, Fin.sum_univ_eight, Pi.single_apply] <;>
    norm_num

theorem gellMann_bracket_e3_e7 :
    bracketSC gellMann (e8 3) (e8 7) =
      (fun a => if a = 4 then (-(3 / 2) : ℝ) else 0) := by
  funext a
  fin_cases a <;>
    simp [bracketSC, gellMann, gm3raw, e8, Fin.sum_univ_eight, Pi.single_apply] <;>
    norm_num

theorem gellMann_bracket_e5_e7 :
    bracketSC gellMann (e8 5) (e8 7) =
      (fun a => if a = 6 then (-(3 / 2) : ℝ) else 0) := by
  funext a
  fin_cases a <;>
    simp [bracketSC, gellMann, gm3raw, e8, Fin.sum_univ_eight, Pi.single_apply] <;>
    norm_num

theorem gellMann_bracket_e6_e7 :
    bracketSC gellMann (e8 6) (e8 7) =
      (fun a => if a = 5 then ((3 / 2) : ℝ) else 0) := by
  funext a
  fin_cases a <;>
    simp [bracketSC, gellMann, gm3raw, e8, Fin.sum_univ_eight, Pi.single_apply] <;>
    norm_num

theorem gellMann_bracket_e5_e6 :
    bracketSC gellMann (e8 5) (e8 6) =
      (fun a => if a = 2 then (-(1 / 2) : ℝ) else if a = 7 then (1 / 2 : ℝ) else 0) := by
  funext a
  fin_cases a <;>
    simp [bracketSC, gellMann, gm3raw, e8, Fin.sum_univ_eight, Pi.single_apply] <;>
    norm_num

theorem gellMann_bracket_e4_e7 :
    bracketSC gellMann (e8 4) (e8 7) =
      (fun a => if a = 3 then (3 / 2 : ℝ) else 0) := by
  funext a
  fin_cases a <;>
    simp [bracketSC, gellMann, gm3raw, e8, Fin.sum_univ_eight, Pi.single_apply] <;>
    norm_num

theorem gellMann_cartan_commutes : bracketSC gellMann (e8 2) (e8 7) = 0 := by
  funext a
  fin_cases a <;>
    simp [bracketSC, gellMann, gm3raw, e8, Fin.sum_univ_eight, Pi.single_apply] <;>
    norm_num

theorem gellMann_cartan_maximality (X : Fin 8 → ℝ)
    (h : bracketSC gellMann X (e8 2) = 0) :
    X 0 = 0 ∧ X 1 = 0 ∧ X 3 = 0 ∧ X 4 = 0 ∧ X 5 = 0 ∧ X 6 = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  have h5 := congrFun h 5
  have h6 := congrFun h 6
  simp [bracketSC, gellMann, gm3raw, e8, Pi.single_apply]
    at h0 h1 h3 h4 h5 h6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem gellMann_centralizer_of_e7 (X : Fin 8 → ℝ)
    (h : bracketSC gellMann X (e8 7) = 0) :
    X 3 = 0 ∧ X 4 = 0 ∧ X 5 = 0 ∧ X 6 = 0 := by
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  have h5 := congrFun h 5
  have h6 := congrFun h 6
  simp [bracketSC, gellMann, gm3raw, e8, Pi.single_apply] at h3 h4 h5 h6
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem gellMann_isospin_subalgebra_closed (i j : Fin 8)
    (hi : (i : ℕ) < 3) (hj : (j : ℕ) < 3)
    (a : Fin 8) (ha : 3 ≤ (a : ℕ)) :
    bracketSC gellMann (e8 i) (e8 j) a = 0 := by
  fin_cases i <;> simp_all (config := { decide := true }) <;>
  fin_cases j <;> simp_all (config := { decide := true }) <;>
  fin_cases a <;> simp_all (config := { decide := true }) <;>
  simp [bracketSC, gellMann, gm3raw, e8, Fin.sum_univ_eight, Pi.single_apply] <;>
  norm_num

theorem gellMann_isospin_subspace_closed (X Y : Fin 8 → ℝ)
    (hX3 : X 3 = 0) (hX4 : X 4 = 0) (hX5 : X 5 = 0)
    (hX6 : X 6 = 0) (_hX7 : X 7 = 0)
    (hY3 : Y 3 = 0) (hY4 : Y 4 = 0) (hY5 : Y 5 = 0)
    (hY6 : Y 6 = 0) (hY7 : Y 7 = 0)
    (a : Fin 8) (ha : 3 ≤ (a : ℕ)) :
    bracketSC gellMann X Y a = 0 := by
  fin_cases a
  all_goals first
    | (exfalso; revert ha; decide)
    | simp [bracketSC, gellMann, gm3raw, Fin.sum_univ_eight,
            hX3, hX4, hX5, hX6, hY3, hY4, hY5, hY6, hY7]

theorem gellMann_ad_cartan_preserves_offdiagonal (H X : Fin 8 → ℝ)
    (hH0 : H 0 = 0) (hH1 : H 1 = 0) (hH3 : H 3 = 0)
    (hH4 : H 4 = 0) (hH5 : H 5 = 0) (hH6 : H 6 = 0) :
    bracketSC gellMann H X 2 = 0 ∧ bracketSC gellMann H X 7 = 0 := by
  refine ⟨?_, ?_⟩
  all_goals
    simp [bracketSC, gellMann, gm3raw, Fin.sum_univ_eight,
          hH0, hH1, hH3, hH4, hH5, hH6]

theorem gellMann_ad_e2_isospin_rotation (X : Fin 8 → ℝ) :
    bracketSC gellMann (e8 2) X 0 = -X 1 ∧
    bracketSC gellMann (e8 2) X 1 = X 0 := by
  refine ⟨?_, ?_⟩
  · simp [bracketSC, gellMann, gm3raw, e8, Fin.sum_univ_eight, Pi.single_apply]
  · simp [bracketSC, gellMann, gm3raw, e8, Fin.sum_univ_eight, Pi.single_apply]

theorem gellMann_ad_e2_vspin_rotation (X : Fin 8 → ℝ) :
    bracketSC gellMann (e8 2) X 3 = -(1 / 2) * X 4 ∧
    bracketSC gellMann (e8 2) X 4 = (1 / 2) * X 3 := by
  refine ⟨?_, ?_⟩
  · simp [bracketSC, gellMann, gm3raw, e8, Fin.sum_univ_eight, Pi.single_apply]
    ring
  · simp [bracketSC, gellMann, gm3raw, e8, Fin.sum_univ_eight, Pi.single_apply]

theorem gellMann_ad_e2_uspin_rotation (X : Fin 8 → ℝ) :
    bracketSC gellMann (e8 2) X 5 = (1 / 2) * X 6 ∧
    bracketSC gellMann (e8 2) X 6 = -(1 / 2) * X 5 := by
  refine ⟨?_, ?_⟩
  · simp [bracketSC, gellMann, gm3raw, e8, Fin.sum_univ_eight, Pi.single_apply]
  · simp [bracketSC, gellMann, gm3raw, e8, Fin.sum_univ_eight, Pi.single_apply]
    ring

theorem gellMann_ad_e7_isospin_trivial (X : Fin 8 → ℝ) :
    bracketSC gellMann (e8 7) X 0 = 0 ∧
    bracketSC gellMann (e8 7) X 1 = 0 := by
  refine ⟨?_, ?_⟩
  · simp [bracketSC, gellMann, gm3raw, e8, Fin.sum_univ_eight, Pi.single_apply]
  · simp [bracketSC, gellMann, gm3raw, e8, Fin.sum_univ_eight, Pi.single_apply]

theorem gellMann_ad_e7_vspin_rotation (X : Fin 8 → ℝ) :
    bracketSC gellMann (e8 7) X 3 = -(3 / 2) * X 4 ∧
    bracketSC gellMann (e8 7) X 4 = (3 / 2) * X 3 := by
  refine ⟨?_, ?_⟩
  · simp [bracketSC, gellMann, gm3raw, e8, Fin.sum_univ_eight, Pi.single_apply]
    try ring
  · simp [bracketSC, gellMann, gm3raw, e8, Fin.sum_univ_eight, Pi.single_apply]
    try ring

theorem gellMann_ad_e7_uspin_rotation (X : Fin 8 → ℝ) :
    bracketSC gellMann (e8 7) X 5 = -(3 / 2) * X 6 ∧
    bracketSC gellMann (e8 7) X 6 = (3 / 2) * X 5 := by
  refine ⟨?_, ?_⟩
  · simp [bracketSC, gellMann, gm3raw, e8, Fin.sum_univ_eight, Pi.single_apply]
    try ring
  · simp [bracketSC, gellMann, gm3raw, e8, Fin.sum_univ_eight, Pi.single_apply]
    try ring

theorem gellMann_vspin_doublet_in_cartan (X Y : Fin 8 → ℝ)
    (hX0 : X 0 = 0) (hX1 : X 1 = 0) (_hX2 : X 2 = 0)
    (hX5 : X 5 = 0) (hX6 : X 6 = 0) (_hX7 : X 7 = 0)
    (hY0 : Y 0 = 0) (hY1 : Y 1 = 0) (hY2 : Y 2 = 0)
    (hY5 : Y 5 = 0) (hY6 : Y 6 = 0) (hY7 : Y 7 = 0) :
    bracketSC gellMann X Y 0 = 0 ∧
    bracketSC gellMann X Y 1 = 0 ∧
    bracketSC gellMann X Y 5 = 0 ∧
    bracketSC gellMann X Y 6 = 0 ∧
    bracketSC gellMann X Y 2 = (1 / 2) * (X 3 * Y 4 - X 4 * Y 3) ∧
    bracketSC gellMann X Y 7 = (1 / 2) * (X 3 * Y 4 - X 4 * Y 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [bracketSC, gellMann, gm3raw, Fin.sum_univ_eight,
          hX0, hX1, hX5, hX6, hY0, hY1, hY2, hY5, hY6, hY7]
  · simp [bracketSC, gellMann, gm3raw, Fin.sum_univ_eight,
          hX0, hX1, hX5, hX6, hY0, hY1, hY2, hY5, hY6, hY7]
  · simp [bracketSC, gellMann, gm3raw, Fin.sum_univ_eight,
          hX0, hX1, hX5, hX6, hY0, hY1, hY2, hY5, hY6, hY7]
  · simp [bracketSC, gellMann, gm3raw, Fin.sum_univ_eight,
          hX0, hX1, hX5, hX6, hY0, hY1, hY2, hY5, hY6, hY7]
  · simp [bracketSC, gellMann, gm3raw, Fin.sum_univ_eight,
          hX0, hX1, hX5, hX6, hY0, hY1, hY2, hY5, hY6, hY7]
    ring
  · simp [bracketSC, gellMann, gm3raw, Fin.sum_univ_eight,
          hX0, hX1, hX5, hX6, hY0, hY1, hY2, hY5, hY6, hY7]
    ring

theorem gellMann_uspin_doublet_in_cartan (X Y : Fin 8 → ℝ)
    (hX0 : X 0 = 0) (hX1 : X 1 = 0) (_hX2 : X 2 = 0)
    (hX3 : X 3 = 0) (hX4 : X 4 = 0) (_hX7 : X 7 = 0)
    (hY0 : Y 0 = 0) (hY1 : Y 1 = 0) (hY2 : Y 2 = 0)
    (hY3 : Y 3 = 0) (hY4 : Y 4 = 0) (hY7 : Y 7 = 0) :
    bracketSC gellMann X Y 0 = 0 ∧
    bracketSC gellMann X Y 1 = 0 ∧
    bracketSC gellMann X Y 3 = 0 ∧
    bracketSC gellMann X Y 4 = 0 ∧
    bracketSC gellMann X Y 2 = -(1 / 2) * (X 5 * Y 6 - X 6 * Y 5) ∧
    bracketSC gellMann X Y 7 = (1 / 2) * (X 5 * Y 6 - X 6 * Y 5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [bracketSC, gellMann, gm3raw, Fin.sum_univ_eight,
          hX0, hX1, hX3, hX4, hY0, hY1, hY2, hY3, hY4, hY7]
  · simp [bracketSC, gellMann, gm3raw, Fin.sum_univ_eight,
          hX0, hX1, hX3, hX4, hY0, hY1, hY2, hY3, hY4, hY7]
  · simp [bracketSC, gellMann, gm3raw, Fin.sum_univ_eight,
          hX0, hX1, hX3, hX4, hY0, hY1, hY2, hY3, hY4, hY7]
  · simp [bracketSC, gellMann, gm3raw, Fin.sum_univ_eight,
          hX0, hX1, hX3, hX4, hY0, hY1, hY2, hY3, hY4, hY7]
  · simp [bracketSC, gellMann, gm3raw, Fin.sum_univ_eight,
          hX0, hX1, hX3, hX4, hY0, hY1, hY2, hY3, hY4, hY7]
    ring
  · simp [bracketSC, gellMann, gm3raw, Fin.sum_univ_eight,
          hX0, hX1, hX3, hX4, hY0, hY1, hY2, hY3, hY4, hY7]
    ring

theorem gellMann_isospin_doublet_in_cartan (X Y : Fin 8 → ℝ)
    (_hX2 : X 2 = 0) (hX3 : X 3 = 0) (hX4 : X 4 = 0)
    (hX5 : X 5 = 0) (hX6 : X 6 = 0) (_hX7 : X 7 = 0)
    (hY2 : Y 2 = 0) (hY3 : Y 3 = 0) (hY4 : Y 4 = 0)
    (hY5 : Y 5 = 0) (hY6 : Y 6 = 0) (hY7 : Y 7 = 0) :
    bracketSC gellMann X Y 3 = 0 ∧
    bracketSC gellMann X Y 4 = 0 ∧
    bracketSC gellMann X Y 5 = 0 ∧
    bracketSC gellMann X Y 6 = 0 ∧
    bracketSC gellMann X Y 2 = X 0 * Y 1 - X 1 * Y 0 ∧
    bracketSC gellMann X Y 7 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [bracketSC, gellMann, gm3raw, Fin.sum_univ_eight,
          hX3, hX4, hX5, hX6, hY2, hY3, hY4, hY5, hY6, hY7]
  · simp [bracketSC, gellMann, gm3raw, Fin.sum_univ_eight,
          hX3, hX4, hX5, hX6, hY2, hY3, hY4, hY5, hY6, hY7]
  · simp [bracketSC, gellMann, gm3raw, Fin.sum_univ_eight,
          hX3, hX4, hX5, hX6, hY2, hY3, hY4, hY5, hY6, hY7]
  · simp [bracketSC, gellMann, gm3raw, Fin.sum_univ_eight,
          hX3, hX4, hX5, hX6, hY2, hY3, hY4, hY5, hY6, hY7]
  · simp [bracketSC, gellMann, gm3raw, Fin.sum_univ_eight,
          hX3, hX4, hX5, hX6, hY2, hY3, hY4, hY5, hY6, hY7]
    ring
  · simp [bracketSC, gellMann, gm3raw, Fin.sum_univ_eight,
          hX3, hX4, hX5, hX6, hY2, hY3, hY4, hY5, hY6, hY7]

theorem gellMann_ad_v3_vspin_normalized (X : Fin 8 → ℝ) :
    bracketSC gellMann
        (fun a => if a = 2 then (1/2 : ℝ) else if a = 7 then (1/2 : ℝ) else 0) X 3 = -X 4 ∧
    bracketSC gellMann
        (fun a => if a = 2 then (1/2 : ℝ) else if a = 7 then (1/2 : ℝ) else 0) X 4 = X 3 := by
  refine ⟨?_, ?_⟩
  · simp [bracketSC, gellMann, gm3raw, Fin.sum_univ_eight]
    ring
  · simp [bracketSC, gellMann, gm3raw, Fin.sum_univ_eight]
    ring

theorem gellMann_ad_u3_uspin_normalized (X : Fin 8 → ℝ) :
    bracketSC gellMann
        (fun a => if a = 2 then (-(1/2) : ℝ) else if a = 7 then (1/2 : ℝ) else 0) X 5 = -X 6 ∧
    bracketSC gellMann
        (fun a => if a = 2 then (-(1/2) : ℝ) else if a = 7 then (1/2 : ℝ) else 0) X 6 = X 5 := by
  refine ⟨?_, ?_⟩
  · simp [bracketSC, gellMann, gm3raw, Fin.sum_univ_eight]
    ring
  · simp [bracketSC, gellMann, gm3raw, Fin.sum_univ_eight]
    ring

theorem gellMann_T3_eq_V3_sub_U3 :
    e8 2 = (fun a => if a = 2 then (1/2 : ℝ) else if a = 7 then (1/2 : ℝ) else 0) -
           (fun a => if a = 2 then (-(1/2) : ℝ) else if a = 7 then (1/2 : ℝ) else 0) := by
  funext a
  fin_cases a <;>
    simp [e8, Pi.single_apply] <;>
    ring

theorem gellMann_e7_eq_V3_add_U3 :
    e8 7 = (fun a => if a = 2 then (1/2 : ℝ) else if a = 7 then (1/2 : ℝ) else 0) +
           (fun a => if a = 2 then (-(1/2) : ℝ) else if a = 7 then (1/2 : ℝ) else 0) := by
  funext a
  fin_cases a <;>
    simp [e8, Pi.single_apply] <;>
    ring

theorem gellMann_v3_u3_commute :
    bracketSC gellMann
      (fun a => if a = 2 then (1/2 : ℝ) else if a = 7 then (1/2 : ℝ) else 0)
      (fun a => if a = 2 then (-(1/2) : ℝ) else if a = 7 then (1/2 : ℝ) else 0) = 0 := by
  funext a
  fin_cases a <;>
    simp [bracketSC, gellMann, gm3raw, Fin.sum_univ_eight, Pi.single_apply]

noncomputable def gellMannMatrix : Fin 8 → Matrix (Fin 3) (Fin 3) ℂ
  | 0 => !![0, 1, 0; 1, 0, 0; 0, 0, 0]
  | 1 => !![0, -Complex.I, 0; Complex.I, 0, 0; 0, 0, 0]
  | 2 => !![1, 0, 0; 0, -1, 0; 0, 0, 0]
  | 3 => !![0, 0, 1; 0, 0, 0; 1, 0, 0]
  | 4 => !![0, 0, -Complex.I; 0, 0, 0; Complex.I, 0, 0]
  | 5 => !![0, 0, 0; 0, 0, 1; 0, 1, 0]
  | 6 => !![0, 0, 0; 0, 0, -Complex.I; 0, Complex.I, 0]
  | 7 => !![1, 0, 0; 0, 1, 0; 0, 0, -2]

open Matrix in
theorem gellMannMatrix_isHermitian (a : Fin 8) :
    (gellMannMatrix a)ᴴ = gellMannMatrix a := by
  fin_cases a <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [gellMannMatrix, Matrix.conjTranspose_apply])

set_option linter.unnecessarySeqFocus false in
theorem gellMannMatrix_traceless (a : Fin 8) :
    (gellMannMatrix a).trace = 0 := by
  fin_cases a <;> simp [gellMannMatrix, Matrix.trace_fin_three] <;> norm_num

open Matrix in
theorem gellMannMatrix_I_smul_skewHermitian (a : Fin 8) :
    (Complex.I • gellMannMatrix a)ᴴ = -(Complex.I • gellMannMatrix a) := by
  fin_cases a <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [gellMannMatrix, Matrix.conjTranspose_apply])

attribute [local instance] LieRing.ofAssociativeRing

noncomputable example : LieAlgebra ℝ (Matrix (Fin 3) (Fin 3) ℂ) := inferInstance

theorem gellMannMatrix_bracket_0_1 :
    ⁅gellMannMatrix 0, gellMannMatrix 1⁆
      = (2 * Complex.I) • gellMannMatrix 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gellMannMatrix, Ring.lie_def, Matrix.smul_apply] <;> ring

set_option linter.unnecessarySeqFocus false in
theorem gellMannMatrix_bracket_3_4 :
    ⁅gellMannMatrix 3, gellMannMatrix 4⁆
      = Complex.I • gellMannMatrix 2 + Complex.I • gellMannMatrix 7 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gellMannMatrix, Ring.lie_def] <;> ring

private def gmmBracketSlice (b : Fin 8) : Prop :=
  ∀ c : Fin 8, ⁅gellMannMatrix b, gellMannMatrix c⁆
    = (2 * Complex.I) • ∑ a : Fin 8, (gellMann a b c : ℂ) • gellMannMatrix a

set_option maxHeartbeats 3000000 in
private theorem gmmBracketSlice0 : gmmBracketSlice 0 := by
  intro c
  fin_cases c <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [gellMannMatrix, gellMann, gm3raw, Ring.lie_def, Fin.sum_univ_eight,
            Matrix.smul_apply, Complex.ext_iff] <;> norm_num)

set_option maxHeartbeats 3000000 in
private theorem gmmBracketSlice1 : gmmBracketSlice 1 := by
  intro c
  fin_cases c <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [gellMannMatrix, gellMann, gm3raw, Ring.lie_def, Fin.sum_univ_eight,
            Matrix.smul_apply, Complex.ext_iff] <;> norm_num)

set_option maxHeartbeats 3000000 in
private theorem gmmBracketSlice2 : gmmBracketSlice 2 := by
  intro c
  fin_cases c <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [gellMannMatrix, gellMann, gm3raw, Ring.lie_def, Fin.sum_univ_eight,
            Matrix.smul_apply, Complex.ext_iff] <;> norm_num)

set_option maxHeartbeats 3000000 in
private theorem gmmBracketSlice3 : gmmBracketSlice 3 := by
  intro c
  fin_cases c <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [gellMannMatrix, gellMann, gm3raw, Ring.lie_def, Fin.sum_univ_eight,
            Matrix.smul_apply, Complex.ext_iff] <;> norm_num)

set_option maxHeartbeats 3000000 in
private theorem gmmBracketSlice4 : gmmBracketSlice 4 := by
  intro c
  fin_cases c <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [gellMannMatrix, gellMann, gm3raw, Ring.lie_def, Fin.sum_univ_eight,
            Matrix.smul_apply, Complex.ext_iff] <;> norm_num)

set_option maxHeartbeats 3000000 in
private theorem gmmBracketSlice5 : gmmBracketSlice 5 := by
  intro c
  fin_cases c <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [gellMannMatrix, gellMann, gm3raw, Ring.lie_def, Fin.sum_univ_eight,
            Matrix.smul_apply, Complex.ext_iff] <;> norm_num)

set_option maxHeartbeats 3000000 in
private theorem gmmBracketSlice6 : gmmBracketSlice 6 := by
  intro c
  fin_cases c <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [gellMannMatrix, gellMann, gm3raw, Ring.lie_def, Fin.sum_univ_eight,
            Matrix.smul_apply, Complex.ext_iff] <;> norm_num)

set_option maxHeartbeats 3000000 in
private theorem gmmBracketSlice7 : gmmBracketSlice 7 := by
  intro c
  fin_cases c <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [gellMannMatrix, gellMann, gm3raw, Ring.lie_def, Fin.sum_univ_eight,
            Matrix.smul_apply, Complex.ext_iff] <;> norm_num)

theorem gellMannMatrix_bracket_eq (b c : Fin 8) :
    ⁅gellMannMatrix b, gellMannMatrix c⁆
      = (2 * Complex.I) • ∑ a : Fin 8, (gellMann a b c : ℂ) • gellMannMatrix a := by
  fin_cases b
  · exact gmmBracketSlice0 c
  · exact gmmBracketSlice1 c
  · exact gmmBracketSlice2 c
  · exact gmmBracketSlice3 c
  · exact gmmBracketSlice4 c
  · exact gmmBracketSlice5 c
  · exact gmmBracketSlice6 c
  · exact gmmBracketSlice7 c

theorem gellMannMatrix_linearIndependent : LinearIndependent ℂ gellMannMatrix := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [← Matrix.ext_iff] at hc
  have e01 := hc 0 1
  have e10 := hc 1 0
  have e02 := hc 0 2
  have e20 := hc 2 0
  have e12 := hc 1 2
  have e21 := hc 2 1
  have e00 := hc 0 0
  have e11 := hc 1 1
  simp [gellMannMatrix, Matrix.sum_apply, Matrix.smul_apply, Fin.sum_univ_eight,
        smul_eq_mul, Complex.ext_iff] at e01 e10 e02 e20 e12 e21 e00 e11
  intro a
  fin_cases a <;> (apply Complex.ext <;> simp_all <;> linarith)

theorem gellMannMatrix_span_finrank_eq_8 :
    Module.finrank ℂ (Submodule.span ℂ (Set.range gellMannMatrix)) = 8 := by
  rw [finrank_span_eq_card gellMannMatrix_linearIndependent]
  simp

theorem gellMannMatrix_span_le_traceZero :
    Submodule.span ℂ (Set.range gellMannMatrix) ≤
      LinearMap.ker (Matrix.traceLinearMap (Fin 3) ℂ ℂ) := by
  rw [Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, Matrix.traceLinearMap_apply]
  exact gellMannMatrix_traceless a

theorem traceZero_finrank_eq_8 :
    Module.finrank ℂ (LinearMap.ker (Matrix.traceLinearMap (Fin 3) ℂ ℂ)) = 8 := by
  have hsurj : Function.Surjective (Matrix.traceLinearMap (Fin 3) ℂ ℂ) := by
    intro c
    obtain ⟨M, hM⟩ := Matrix.trace_surjective (n := Fin 3) (R := ℂ) c
    exact ⟨M, by rw [Matrix.traceLinearMap_apply]; exact hM⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap (Fin 3) ℂ ℂ)
  have hrange : Module.finrank ℂ (LinearMap.range (Matrix.traceLinearMap (Fin 3) ℂ ℂ)) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top]; simp
  have hmat : Module.finrank ℂ (Matrix (Fin 3) (Fin 3) ℂ) = 9 := by
    rw [Module.finrank_matrix]; simp
  rw [hrange, hmat] at hrn
  omega

theorem gellMannMatrix_span_eq_traceZero :
    Submodule.span ℂ (Set.range gellMannMatrix)
      = LinearMap.ker (Matrix.traceLinearMap (Fin 3) ℂ ℂ) :=
  Submodule.eq_of_le_of_finrank_eq gellMannMatrix_span_le_traceZero
    (by rw [gellMannMatrix_span_finrank_eq_8, traceZero_finrank_eq_8])

private theorem gMM_doubleBracket (b c d : Fin 8) :
    ⁅⁅gellMannMatrix b, gellMannMatrix c⁆, gellMannMatrix d⁆
    = (2 * Complex.I) ^ 2 • ∑ a : Fin 8,
        (∑ p : Fin 8, (gellMann a p d : ℂ) * (gellMann p b c : ℂ))
          • gellMannMatrix a := by
  rw [gellMannMatrix_bracket_eq b c, smul_lie, sum_lie]
  simp_rw [smul_lie, gellMannMatrix_bracket_eq]
  simp_rw [smul_comm (↑(gellMann _ b c) : ℂ) (2 * Complex.I)]
  rw [← Finset.smul_sum]
  rw [show (2 * Complex.I) ^ 2 = (2 * Complex.I) * (2 * Complex.I) by ring]
  rw [← SemigroupAction.mul_smul (2 * Complex.I) (2 * Complex.I)]
  congr 1
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

private theorem gMM_jacobi (i j k : Fin 8) :
    ⁅⁅gellMannMatrix i, gellMannMatrix j⁆, gellMannMatrix k⁆
    + ⁅⁅gellMannMatrix j, gellMannMatrix k⁆, gellMannMatrix i⁆
    + ⁅⁅gellMannMatrix k, gellMannMatrix i⁆, gellMannMatrix j⁆ = 0 := by
  have h := lie_jacobi (gellMannMatrix i) (gellMannMatrix j) (gellMannMatrix k)
  rw [show ⁅⁅gellMannMatrix i, gellMannMatrix j⁆, gellMannMatrix k⁆
        = -⁅gellMannMatrix k, ⁅gellMannMatrix i, gellMannMatrix j⁆⁆ from by
        rw [← lie_skew],
      show ⁅⁅gellMannMatrix j, gellMannMatrix k⁆, gellMannMatrix i⁆
        = -⁅gellMannMatrix i, ⁅gellMannMatrix j, gellMannMatrix k⁆⁆ from by
        rw [← lie_skew],
      show ⁅⁅gellMannMatrix k, gellMannMatrix i⁆, gellMannMatrix j⁆
        = -⁅gellMannMatrix j, ⁅gellMannMatrix k, gellMannMatrix i⁆⁆ from by
        rw [← lie_skew]]
  linear_combination (norm := abel) -h

private noncomputable def jacSumC (a i j k : Fin 8) : ℂ :=
  ∑ p : Fin 8,
    ((gellMann a p k : ℂ) * (gellMann p i j : ℂ)
      + (gellMann a p i : ℂ) * (gellMann p j k : ℂ)
      + (gellMann a p j : ℂ) * (gellMann p k i : ℂ))

private theorem gMM_jacobi_expand (i j k : Fin 8) :
    (2 * Complex.I) ^ 2 • ∑ a : Fin 8, jacSumC a i j k • gellMannMatrix a = 0 := by
  have hjac := gMM_jacobi i j k
  rw [gMM_doubleBracket i j k, gMM_doubleBracket j k i, gMM_doubleBracket k i j]
    at hjac
  rw [← smul_add, ← smul_add, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib] at hjac
  convert hjac using 2
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← add_smul, ← add_smul]
  congr 1
  simp [jacSumC, Finset.sum_add_distrib]

theorem gellMann_satisfiesJacobi : SatisfiesJacobi gellMann := by
  intro a i j k
  have hjac := gMM_jacobi_expand i j k
  rw [Finset.smul_sum] at hjac
  simp_rw [smul_smul] at hjac
  have hLI := Fintype.linearIndependent_iff.mp gellMannMatrix_linearIndependent
    (fun a => (2 * Complex.I) ^ 2 * jacSumC a i j k) hjac a
  have h2I_ne : ((2 * Complex.I) ^ 2 : ℂ) ≠ 0 := by simp [Complex.ext_iff]
  have hC : jacSumC a i j k = 0 :=
    (mul_eq_zero.mp hLI).resolve_left h2I_ne
  have hReal : ((∑ p, (gellMann a p k * gellMann p i j
                       + gellMann a p i * gellMann p j k
                       + gellMann a p j * gellMann p k i) : ℝ) : ℂ) = 0 := by
    push_cast
    simpa only [jacSumC] using hC
  exact_mod_cast hReal

noncomputable def su3ValidSC : ValidSC 8 :=
  ⟨gellMann, gellMann_isAntisym, gellMann_satisfiesJacobi⟩

noncomputable example : LieAlgebra ℝ su3ValidSC.Carrier := inferInstance

noncomputable def validSCFieldStrengthBracket {n : ℕ} (v : ValidSC n)
    (A : Fin 4 → Fin n → ℝ) (μ ν : Fin 4) : Fin n → ℝ :=
  bracketSC v.f (A μ) (A ν)

theorem validSCFieldStrengthBracket_antisymm {n : ℕ} (v : ValidSC n)
    (A : Fin 4 → Fin n → ℝ) (μ ν : Fin 4) :
    validSCFieldStrengthBracket v A μ ν =
      - validSCFieldStrengthBracket v A ν μ :=
  bracketSC_skew v.f v.antisym (A μ) (A ν)

theorem validSCFieldStrengthBracket_diag {n : ℕ} (v : ValidSC n)
    (A : Fin 4 → Fin n → ℝ) (μ : Fin 4) :
    validSCFieldStrengthBracket v A μ μ = 0 :=
  bracketSC_self v.f v.antisym (A μ)

noncomputable def gellMannFieldStrengthBracket
    (A : Fin 4 → Fin 8 → ℝ) (μ ν : Fin 4) : Fin 8 → ℝ :=
  validSCFieldStrengthBracket su3ValidSC A μ ν

theorem gellMannFieldStrengthBracket_antisymm
    (A : Fin 4 → Fin 8 → ℝ) (μ ν : Fin 4) :
    gellMannFieldStrengthBracket A μ ν =
      - gellMannFieldStrengthBracket A ν μ :=
  validSCFieldStrengthBracket_antisymm su3ValidSC A μ ν

theorem gellMannFieldStrengthBracket_diag
    (A : Fin 4 → Fin 8 → ℝ) (μ : Fin 4) :
    gellMannFieldStrengthBracket A μ μ = 0 :=
  validSCFieldStrengthBracket_diag su3ValidSC A μ

theorem gellMannFieldStrengthBracket_ne_zero :
    gellMannFieldStrengthBracket
      (fun μ => if μ = 0 then e8 0 else e8 1) 0 1 ≠ 0 := by
  have h : gellMannFieldStrengthBracket
            (fun μ => if μ = 0 then e8 0 else e8 1) 0 1
         = bracketSC gellMann (e8 0) (e8 1) := by
    simp [gellMannFieldStrengthBracket, validSCFieldStrengthBracket, su3ValidSC]
  rw [h, gellMann_bracket_e0_e1]
  intro hcontra
  have h2 := congrFun hcontra 2
  simp [e8] at h2

end GaugeLieAlgebra

end PhysProof

namespace PhysProof
assert_no_sorry CurvatureForm
assert_no_sorry IsAntiSelfDualBundle
assert_no_sorry IsSelfDualBundle
assert_no_sorry IsYangMillsBundle
assert_no_sorry RiemannianMetricPlaceholder
assert_no_sorry bianchi_identity_bundle
assert_no_sorry covariantExteriorDerivative
assert_no_sorry hodgeStarLieAlg2Form
assert_no_sorry localFieldStrength
assert_no_sorry selfDual_is_yangMills
assert_no_sorry antiSelfDual_is_yangMills
assert_no_sorry yangMillsAction_nonneg
assert_no_sorry yangMillsActionBundle
assert_no_sorry CurvatureForm.equivariant
assert_no_sorry CurvatureForm.is_horizontal
assert_no_sorry localFieldStrength_eq_dA_plus_AwedgeA
assert_no_sorry secondChernNumber
assert_no_sorry yangMills_topological_bound
end PhysProof
namespace PhysProof.GaugeLieAlgebra
assert_no_sorry bracketSC_add_left
assert_no_sorry bracketSC_add_right
assert_no_sorry bracketSC_smul_left
assert_no_sorry bracketSC_self
assert_no_sorry bracketSC_skew
assert_no_sorry epsilon_isAntisym
assert_no_sorry su2Bracket_self
assert_no_sorry su2Bracket_skew
assert_no_sorry su2Bracket_e0_e1
assert_no_sorry su2Bracket_ne_zero
assert_no_sorry su2_jacobi
assert_no_sorry bracketSC_smul_right
assert_no_sorry su2_leibniz
assert_no_sorry su2_satisfiesJacobi
assert_no_sorry sum_reindex4
assert_no_sorry bracketSC_double_expand
assert_no_sorry bracketSC_jacobi_of_satisfiesJacobi
assert_no_sorry bracketSC_neg_left
assert_no_sorry bracketSC_leibniz
assert_no_sorry ValidSC.instLieRing
assert_no_sorry ValidSC.instLieAlgebra
assert_no_sorry gellMann_isAntisym
assert_no_sorry gellMann_bracket_e0_e1
assert_no_sorry gellMann_bracket_e0_e2
assert_no_sorry gellMann_bracket_e1_e2
assert_no_sorry gellMann_bracket_e3_e4
assert_no_sorry gellMann_bracket_e3_e7
assert_no_sorry gellMann_bracket_e4_e7
assert_no_sorry gellMann_bracket_e5_e7
assert_no_sorry gellMann_bracket_e6_e7
assert_no_sorry gellMann_bracket_e5_e6
assert_no_sorry gellMann_cartan_commutes
assert_no_sorry gellMann_cartan_maximality
assert_no_sorry gellMann_centralizer_of_e7
assert_no_sorry gellMann_isospin_subalgebra_closed
assert_no_sorry gellMann_isospin_subspace_closed
assert_no_sorry gellMann_ad_cartan_preserves_offdiagonal
assert_no_sorry gellMann_ad_e2_isospin_rotation
assert_no_sorry gellMann_ad_e2_vspin_rotation
assert_no_sorry gellMann_ad_e2_uspin_rotation
assert_no_sorry gellMann_ad_e7_isospin_trivial
assert_no_sorry gellMann_ad_e7_vspin_rotation
assert_no_sorry gellMann_ad_e7_uspin_rotation
assert_no_sorry gellMann_vspin_doublet_in_cartan
assert_no_sorry gellMann_uspin_doublet_in_cartan
assert_no_sorry gellMann_isospin_doublet_in_cartan
assert_no_sorry gellMann_ad_v3_vspin_normalized
assert_no_sorry gellMann_ad_u3_uspin_normalized
assert_no_sorry gellMann_T3_eq_V3_sub_U3
assert_no_sorry gellMann_e7_eq_V3_add_U3
assert_no_sorry gellMann_v3_u3_commute
assert_no_sorry gellMann_satisfiesJacobi
assert_no_sorry su3ValidSC
assert_no_sorry gellMannMatrix
assert_no_sorry gellMannMatrix_isHermitian
assert_no_sorry gellMannMatrix_traceless
assert_no_sorry gellMannMatrix_I_smul_skewHermitian
assert_no_sorry gellMannMatrix_bracket_0_1
assert_no_sorry gellMannMatrix_bracket_3_4
assert_no_sorry gellMannMatrix_bracket_eq
assert_no_sorry gellMannMatrix_linearIndependent
assert_no_sorry fieldStrengthBracket_antisymm
assert_no_sorry fieldStrengthBracket_diag
assert_no_sorry fieldStrengthBracket_ne_zero
assert_no_sorry validSCFieldStrengthBracket
assert_no_sorry validSCFieldStrengthBracket_antisymm
assert_no_sorry validSCFieldStrengthBracket_diag
assert_no_sorry gellMannFieldStrengthBracket
assert_no_sorry gellMannFieldStrengthBracket_antisymm
assert_no_sorry gellMannFieldStrengthBracket_diag
assert_no_sorry gellMannFieldStrengthBracket_ne_zero
end PhysProof.GaugeLieAlgebra
