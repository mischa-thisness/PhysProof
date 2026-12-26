import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Data.Finsupp.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! CCR and Weyl Algebra Functor — Algebraic and C* Weyl functors from symplectic spaces. -/

noncomputable section

open scoped ComplexConjugate Topology ENNReal

namespace PhysProof.LCQFT.FreeScalar

universe u v w

set_option genSizeOfSpec false in
set_option genInjectivity false in
structure PresymplecticSpace where
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module ℝ carrier]
  form : carrier →ₗ[ℝ] carrier →ₗ[ℝ] ℝ
  self_zero : ∀ x, form x x = 0

attribute [instance] PresymplecticSpace.addCommGroup PresymplecticSpace.module

theorem PresymplecticSpace.skew (V : PresymplecticSpace.{u}) (x y : V.carrier) :
    V.form x y = -V.form y x := by
  have h := V.self_zero (x + y)
  simp only [map_add, LinearMap.add_apply, V.self_zero, zero_add, add_zero] at h
  linarith

set_option genSizeOfSpec false in
set_option genInjectivity false in
structure SymplecticSpace extends PresymplecticSpace.{u} where
  nondegenerate : ∀ x, (∀ y, form x y = 0) → x = 0

set_option genSizeOfSpec false in
set_option genInjectivity false in
@[ext]
structure SympHom (V : PresymplecticSpace.{u}) (W : PresymplecticSpace.{v}) where
  toLinearMap : V.carrier →ₗ[ℝ] W.carrier
  map_form : ∀ x y, W.form (toLinearMap x) (toLinearMap y) = V.form x y

def SympHom.id (V : PresymplecticSpace.{u}) : SympHom V V where
  toLinearMap := LinearMap.id
  map_form _ _ := rfl

def SympHom.comp {U : PresymplecticSpace.{u}} {V : PresymplecticSpace.{v}}
    {W : PresymplecticSpace.{w}} (g : SympHom V W) (f : SympHom U V) : SympHom U W where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_form x y := by
    simp only [LinearMap.comp_apply, g.map_form, f.map_form]

theorem SympHom.injective_of_nondegenerate {V : SymplecticSpace.{u}} {W : PresymplecticSpace.{v}}
    (T : SympHom V.toPresymplecticSpace W) : Function.Injective T.toLinearMap := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  apply V.nondegenerate
  intro y
  rw [← T.map_form x y, LinearMap.mem_ker.mp hx, map_zero, LinearMap.zero_apply]

set_option genSizeOfSpec false in
set_option genInjectivity false in
structure SympEquiv (V : PresymplecticSpace.{u}) (W : PresymplecticSpace.{v}) extends
    SympHom V W where
  invFun : W.carrier → V.carrier
  left_inv : Function.LeftInverse invFun toLinearMap
  right_inv : Function.RightInverse invFun toLinearMap

def SympEquiv.symm {V : PresymplecticSpace.{u}} {W : PresymplecticSpace.{v}}
    (e : SympEquiv V W) : SympEquiv W V where
  toLinearMap :=
    { toFun := e.invFun
      map_add' := fun x y => by
        apply e.left_inv.injective
        rw [map_add, e.right_inv, e.right_inv, e.right_inv]
      map_smul' := fun c x => by
        apply e.left_inv.injective
        rw [map_smul, RingHom.id_apply, e.right_inv, e.right_inv] }
  map_form x y := by
    change V.form (e.invFun x) (e.invFun y) = W.form x y
    rw [← e.map_form, e.right_inv, e.right_inv]
  invFun := e.toLinearMap
  left_inv := e.right_inv
  right_inv := e.left_inv

def SympEquiv.ofBijective {V : PresymplecticSpace.{u}} {W : PresymplecticSpace.{v}}
    (T : SympHom V W) (hbij : Function.Bijective T.toLinearMap) : SympEquiv V W :=
  let eq := Equiv.ofBijective T.toLinearMap hbij
  { toSympHom := T
    invFun := eq.symm
    left_inv := eq.left_inv
    right_inv := eq.right_inv }

def SympEquiv.ofSurjective {V : SymplecticSpace.{u}} {W : PresymplecticSpace.{v}}
    (T : SympHom V.toPresymplecticSpace W) (hsurj : Function.Surjective T.toLinearMap) :
    SympEquiv V.toPresymplecticSpace W :=
  SympEquiv.ofBijective T ⟨T.injective_of_nondegenerate, hsurj⟩

def weylPhase (V : PresymplecticSpace.{u}) (x y : V.carrier) : ℂ :=
  Complex.exp (-Complex.I * ((V.form x y / 2 : ℝ) : ℂ))

theorem weylPhase_zero_left (V : PresymplecticSpace.{u}) (y : V.carrier) :
    weylPhase V 0 y = 1 := by
  simp [weylPhase]

theorem weylPhase_zero_right (V : PresymplecticSpace.{u}) (x : V.carrier) :
    weylPhase V x 0 = 1 := by
  simp [weylPhase]

theorem weylPhase_self (V : PresymplecticSpace.{u}) (x : V.carrier) :
    weylPhase V x x = 1 := by
  simp [weylPhase, V.self_zero]

theorem weylPhase_neg_self (V : PresymplecticSpace.{u}) (x : V.carrier) :
    weylPhase V (-x) x = 1 := by
  simp [weylPhase, V.self_zero]

theorem weylPhase_self_neg (V : PresymplecticSpace.{u}) (x : V.carrier) :
    weylPhase V x (-x) = 1 := by
  simp [weylPhase, V.self_zero]

theorem weylPhase_cocycle (V : PresymplecticSpace.{u}) (x y z : V.carrier) :
    weylPhase V x y * weylPhase V (x + y) z = weylPhase V x (y + z) * weylPhase V y z := by
  unfold weylPhase
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [map_add, LinearMap.add_apply]
  push_cast
  ring

theorem weylPhase_neg_neg (V : PresymplecticSpace.{u}) (x y : V.carrier) :
    weylPhase V (-x) (-y) = weylPhase V x y := by
  unfold weylPhase
  simp

theorem star_weylPhase (V : PresymplecticSpace.{u}) (x y : V.carrier) :
    starRingEnd ℂ (weylPhase V x y) = weylPhase V y x := by
  unfold weylPhase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg, V.skew x y]
  push_cast
  ring

theorem norm_weylPhase (V : PresymplecticSpace.{u}) (x y : V.carrier) :
    ‖weylPhase V x y‖ = 1 := by
  unfold weylPhase
  have h : -Complex.I * ((V.form x y / 2 : ℝ) : ℂ) = (-(V.form x y / 2) : ℝ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

theorem weylPhase_mul_swap (V : PresymplecticSpace.{u}) (x y : V.carrier) :
    weylPhase V x y * weylPhase V y x = 1 := by
  unfold weylPhase
  rw [← Complex.exp_add, V.skew y x]
  have h : -Complex.I * ((V.form x y / 2 : ℝ) : ℂ) +
      -Complex.I * (((-V.form x y) / 2 : ℝ) : ℂ) = 0 := by
    push_cast
    ring
  rw [h, Complex.exp_zero]

theorem weylPhase_comm_factor (V : PresymplecticSpace.{u}) (x y : V.carrier) :
    weylPhase V x y = Complex.exp (-Complex.I * (V.form x y : ℂ)) * weylPhase V y x := by
  unfold weylPhase
  rw [← Complex.exp_add, V.skew y x]
  congr 1
  push_cast
  ring

theorem weylPhase_map {V : PresymplecticSpace.{u}} {W : PresymplecticSpace.{v}}
    (T : SympHom V W) (x y : V.carrier) :
    weylPhase W (T.toLinearMap x) (T.toLinearMap y) = weylPhase V x y := by
  unfold weylPhase
  rw [T.map_form]

set_option genSizeOfSpec false in
set_option genInjectivity false in
@[ext]
structure WeylAlg (V : PresymplecticSpace.{u}) where
  toFinsupp : V.carrier →₀ ℂ

namespace WeylAlg

variable {V : PresymplecticSpace.{u}}

scoped instance : Zero (WeylAlg V) := ⟨⟨0⟩⟩
scoped instance : Add (WeylAlg V) := ⟨fun a b => ⟨a.toFinsupp + b.toFinsupp⟩⟩
scoped instance : Neg (WeylAlg V) := ⟨fun a => ⟨-a.toFinsupp⟩⟩
scoped instance : Sub (WeylAlg V) := ⟨fun a b => ⟨a.toFinsupp - b.toFinsupp⟩⟩
scoped instance : SMul ℂ (WeylAlg V) := ⟨fun c a => ⟨c • a.toFinsupp⟩⟩

@[scoped simp] theorem zero_toFinsupp : (0 : WeylAlg V).toFinsupp = 0 := rfl
@[scoped simp] theorem add_toFinsupp (a b : WeylAlg V) :
    (a + b).toFinsupp = a.toFinsupp + b.toFinsupp := rfl
@[scoped simp] theorem neg_toFinsupp (a : WeylAlg V) : (-a).toFinsupp = -a.toFinsupp := rfl
@[scoped simp] theorem sub_toFinsupp (a b : WeylAlg V) :
    (a - b).toFinsupp = a.toFinsupp - b.toFinsupp := rfl
@[scoped simp] theorem smul_toFinsupp (c : ℂ) (a : WeylAlg V) :
    (c • a).toFinsupp = c • a.toFinsupp := rfl

scoped instance : AddCommGroup (WeylAlg V) where
  add_assoc a b c := by ext; exact add_assoc _ _ _
  zero_add a := by ext; exact zero_add _
  add_zero a := by ext; exact add_zero _
  add_comm a b := by ext; exact add_comm _ _
  neg_add_cancel a := by ext; exact neg_add_cancel _
  sub_eq_add_neg a b := by ext; exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

scoped instance : Module ℂ (WeylAlg V) where
  one_smul a := by ext; exact one_smul _ _
  mul_smul c d a := by ext; exact mul_smul _ _ _
  smul_zero c := by ext; exact smul_zero _
  smul_add c a b := by ext; exact smul_add _ _ _
  add_smul c d a := by ext; exact add_smul _ _ _
  zero_smul a := by ext; exact zero_smul _ _

def W (V : PresymplecticSpace.{u}) (x : V.carrier) : WeylAlg V :=
  ⟨Finsupp.single x 1⟩

theorem W_ne_zero (x : V.carrier) : W V x ≠ 0 := by
  intro h
  have h1 := congrArg (fun a : WeylAlg V => a.toFinsupp x) h
  simp [W] at h1

theorem W_injective : Function.Injective (W V) := by
  intro x y h
  have h1 := congrArg (fun a : WeylAlg V => a.toFinsupp x) h
  simp only [W, Finsupp.single_eq_same] at h1
  by_contra hne
  rw [Finsupp.single_eq_of_ne hne] at h1
  exact one_ne_zero h1

theorem induction_linear {P : WeylAlg V → Prop}
    (h0 : P 0)
    (hW : ∀ (x : V.carrier) (c : ℂ), P (c • W V x))
    (hadd : ∀ a b, P a → P b → P (a + b)) (a : WeylAlg V) : P a := by
  rcases a with ⟨f⟩
  induction f using Finsupp.induction_linear with
  | zero => exact h0
  | add f₁ f₂ h₁ h₂ => exact hadd ⟨f₁⟩ ⟨f₂⟩ h₁ h₂
  | single x c =>
    have hsm : (⟨Finsupp.single x c⟩ : WeylAlg V) = c • W V x := by
      ext y
      simp [W]
    rw [hsm]
    exact hW x c

scoped instance : One (WeylAlg V) := ⟨W V 0⟩

theorem one_def : (1 : WeylAlg V) = W V 0 := rfl

scoped instance : Mul (WeylAlg V) :=
  ⟨fun a b =>
    ⟨a.toFinsupp.sum fun x cx =>
      b.toFinsupp.sum fun y cy =>
        Finsupp.single (x + y) (cx * cy * weylPhase V x y)⟩⟩

theorem mul_toFinsupp (a b : WeylAlg V) :
    (a * b).toFinsupp =
      a.toFinsupp.sum fun x cx =>
        b.toFinsupp.sum fun y cy =>
          Finsupp.single (x + y) (cx * cy * weylPhase V x y) := rfl

theorem smul_W_mul_smul_W (x y : V.carrier) (c d : ℂ) :
    (c • W V x) * (d • W V y) = (c * d * weylPhase V x y) • W V (x + y) := by
  ext z
  simp only [mul_toFinsupp, smul_toFinsupp, W, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [Finsupp.sum_single_index (by simp)]
  rw [Finsupp.sum_single_index (by simp)]

theorem W_mul_W (x y : V.carrier) :
    W V x * W V y = weylPhase V x y • W V (x + y) := by
  have h := smul_W_mul_smul_W (V := V) x y 1 1
  simpa only [one_smul, one_mul] using h

theorem zero_mul' (a : WeylAlg V) : (0 : WeylAlg V) * a = 0 := by
  ext z
  simp [mul_toFinsupp]

theorem mul_zero' (a : WeylAlg V) : a * (0 : WeylAlg V) = 0 := by
  ext z
  simp [mul_toFinsupp]

theorem add_mul' (a b c : WeylAlg V) : (a + b) * c = a * c + b * c := by
  ext z
  simp only [mul_toFinsupp, add_toFinsupp]
  rw [Finsupp.sum_add_index']
  · intro x
    simp
  · intro x c₁ c₂
    have h : ∀ y cy, Finsupp.single (x + y) ((c₁ + c₂) * cy * weylPhase V x y) =
        Finsupp.single (x + y) (c₁ * cy * weylPhase V x y) +
        Finsupp.single (x + y) (c₂ * cy * weylPhase V x y) := by
      intro y cy
      rw [← Finsupp.single_add]
      congr 1
      ring
    simp_rw [h, Finsupp.sum_add]

theorem mul_add' (a b c : WeylAlg V) : a * (b + c) = a * b + a * c := by
  ext z
  simp only [mul_toFinsupp, add_toFinsupp]
  have hinner : ∀ x cx,
      (b.toFinsupp + c.toFinsupp).sum (fun y cy =>
        Finsupp.single (x + y) (cx * cy * weylPhase V x y)) =
      b.toFinsupp.sum (fun y cy => Finsupp.single (x + y) (cx * cy * weylPhase V x y)) +
      c.toFinsupp.sum (fun y cy => Finsupp.single (x + y) (cx * cy * weylPhase V x y)) := by
    intro x cx
    rw [Finsupp.sum_add_index']
    · intro y; simp
    · intro y d₁ d₂
      rw [← Finsupp.single_add]
      congr 1
      ring
  simp_rw [hinner, Finsupp.sum_add]

theorem smul_mul_assoc' (k : ℂ) (a b : WeylAlg V) : (k • a) * b = k • (a * b) := by
  induction a using induction_linear with
  | h0 => simp [zero_mul']
  | hadd a₁ a₂ h₁ h₂ => rw [smul_add, add_mul', h₁, h₂, add_mul', smul_add]
  | hW x c =>
    induction b using induction_linear with
    | h0 => simp [mul_zero']
    | hadd b₁ b₂ h₁ h₂ => rw [mul_add', h₁, h₂, mul_add', smul_add]
    | hW y d =>
      rw [smul_smul, smul_W_mul_smul_W, smul_W_mul_smul_W, smul_smul]
      congr 1
      ring

theorem mul_smul_comm' (k : ℂ) (a b : WeylAlg V) : a * (k • b) = k • (a * b) := by
  induction a using induction_linear with
  | h0 => simp [zero_mul']
  | hadd a₁ a₂ h₁ h₂ => rw [add_mul', h₁, h₂, add_mul', smul_add]
  | hW x c =>
    induction b using induction_linear with
    | h0 => simp [mul_zero']
    | hadd b₁ b₂ h₁ h₂ => rw [smul_add, mul_add', h₁, h₂, mul_add', smul_add]
    | hW y d =>
      rw [smul_smul, smul_W_mul_smul_W, smul_W_mul_smul_W, smul_smul]
      congr 1
      ring

theorem one_mul' (a : WeylAlg V) : (1 : WeylAlg V) * a = a := by
  induction a using induction_linear with
  | h0 => exact mul_zero' 1
  | hadd a₁ a₂ h₁ h₂ => rw [mul_add', h₁, h₂]
  | hW x c =>
    rw [mul_smul_comm', one_def, W_mul_W, weylPhase_zero_left, one_smul, zero_add]

theorem mul_one' (a : WeylAlg V) : a * (1 : WeylAlg V) = a := by
  induction a using induction_linear with
  | h0 => exact zero_mul' 1
  | hadd a₁ a₂ h₁ h₂ => rw [add_mul', h₁, h₂]
  | hW x c =>
    rw [smul_mul_assoc', one_def, W_mul_W, weylPhase_zero_right, one_smul, add_zero]

theorem mul_assoc' (a b c : WeylAlg V) : a * b * c = a * (b * c) := by
  induction a using induction_linear with
  | h0 => simp [zero_mul']
  | hadd a₁ a₂ h₁ h₂ => simp only [add_mul', h₁, h₂]
  | hW x cx =>
    induction b using induction_linear with
    | h0 => simp [zero_mul', mul_zero']
    | hadd b₁ b₂ h₁ h₂ => simp only [mul_add', add_mul', h₁, h₂]
    | hW y cy =>
      induction c using induction_linear with
      | h0 => simp [mul_zero']
      | hadd c₁ c₂ h₁ h₂ => simp only [mul_add', h₁, h₂]
      | hW z cz =>
        simp only [smul_mul_assoc', mul_smul_comm', W_mul_W, smul_smul, add_assoc]
        refine congrArg (· • W V (x + (y + z))) ?_
        have hcoc := weylPhase_cocycle V x y z
        calc
          cz * (cy * (cx * weylPhase V x y) * weylPhase V (x + y) z)
              = cx * cy * cz * (weylPhase V x y * weylPhase V (x + y) z) := by ring
          _ = cx * cy * cz * (weylPhase V x (y + z) * weylPhase V y z) := by rw [hcoc]
          _ = cz * (cy * weylPhase V y z) * (cx * weylPhase V x (y + z)) := by ring

scoped instance : Ring (WeylAlg V) where
  mul_assoc := mul_assoc'
  one_mul := one_mul'
  mul_one := mul_one'
  left_distrib := mul_add'
  right_distrib := add_mul'
  zero_mul := zero_mul'
  mul_zero := mul_zero'

private def algebraMapHom (V : PresymplecticSpace.{u}) : ℂ →+* WeylAlg V where
  toFun c := c • (1 : WeylAlg V)
  map_one' := one_smul ℂ (1 : WeylAlg V)
  map_mul' c d := by rw [smul_mul_assoc', mul_smul_comm', mul_one', smul_smul]
  map_zero' := zero_smul ℂ (1 : WeylAlg V)
  map_add' c d := add_smul c d (1 : WeylAlg V)

scoped instance : Algebra ℂ (WeylAlg V) where
  algebraMap := algebraMapHom V
  commutes' c a := by
    change (c • (1 : WeylAlg V)) * a = a * (c • (1 : WeylAlg V))
    rw [smul_mul_assoc', mul_smul_comm', one_mul', mul_one']
  smul_def' c a := by
    change c • a = (c • (1 : WeylAlg V)) * a
    rw [smul_mul_assoc', one_mul']

theorem algebraMap_eq (c : ℂ) : algebraMap ℂ (WeylAlg V) c = c • (1 : WeylAlg V) :=
  Algebra.algebraMap_eq_smul_one c

scoped instance : Star (WeylAlg V) :=
  ⟨fun a => ⟨a.toFinsupp.sum fun x c => Finsupp.single (-x) (starRingEnd ℂ c)⟩⟩

theorem star_toFinsupp (a : WeylAlg V) :
    (star a).toFinsupp = a.toFinsupp.sum fun x c => Finsupp.single (-x) (starRingEnd ℂ c) := rfl

theorem star_zero' : star (0 : WeylAlg V) = 0 := by
  ext z
  simp [star_toFinsupp]

theorem star_add' (a b : WeylAlg V) : star (a + b) = star a + star b := by
  ext z
  simp only [star_toFinsupp, add_toFinsupp]
  rw [Finsupp.sum_add_index']
  · intro x; simp
  · intro x c₁ c₂
    rw [map_add, Finsupp.single_add]

theorem star_smul_W (x : V.carrier) (c : ℂ) : star (c • W V x) = star c • W V (-x) := by
  ext z
  simp only [star_toFinsupp, smul_toFinsupp, W, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [Finsupp.sum_single_index (by simp)]
  rfl

theorem star_W (x : V.carrier) : star (W V x) = W V (-x) := by
  have h := star_smul_W (V := V) x 1
  simpa using h

theorem star_smul' (k : ℂ) (a : WeylAlg V) : star (k • a) = star k • star a := by
  induction a using induction_linear with
  | h0 => simp [star_zero']
  | hadd a₁ a₂ h₁ h₂ => rw [smul_add, star_add', h₁, h₂, star_add', smul_add]
  | hW x c =>
    rw [smul_smul, star_smul_W, star_smul_W, smul_smul, star_mul, mul_comm]

theorem star_involutive' (a : WeylAlg V) : star (star a) = a := by
  induction a using induction_linear with
  | h0 => simp [star_zero']
  | hadd a₁ a₂ h₁ h₂ => rw [star_add', star_add', h₁, h₂]
  | hW x c =>
    rw [star_smul_W, star_smul_W, star_star, neg_neg]

theorem star_mul' (a b : WeylAlg V) : star (a * b) = star b * star a := by
  induction a using induction_linear with
  | h0 => simp [star_zero']
  | hadd a₁ a₂ h₁ h₂ => rw [add_mul, star_add', h₁, h₂, star_add', mul_add]
  | hW x cx =>
    induction b using induction_linear with
    | h0 => simp [star_zero']
    | hadd b₁ b₂ h₁ h₂ => rw [mul_add, star_add', h₁, h₂, star_add', add_mul]
    | hW y cy =>
      rw [smul_mul_assoc, mul_smul_comm, W_mul_W, star_smul', star_smul', star_smul', star_W,
        star_smul_W, star_smul_W, smul_mul_assoc, mul_smul_comm, W_mul_W, smul_smul, smul_smul,
        smul_smul, smul_smul, neg_add_rev,
        show star (weylPhase V x y) = weylPhase V y x from star_weylPhase V x y,
        weylPhase_neg_neg V y x]
      congr 1
      ring

scoped instance : StarRing (WeylAlg V) where
  star_involutive := star_involutive'
  star_mul := star_mul'
  star_add := star_add'

scoped instance : StarModule ℂ (WeylAlg V) where
  star_smul := star_smul'

theorem W_zero : W V 0 = 1 := rfl

theorem W_mul_W_neg (x : V.carrier) : W V x * W V (-x) = 1 := by
  rw [W_mul_W, weylPhase_self_neg, one_smul, add_neg_cancel, W_zero]

theorem W_neg_mul_W (x : V.carrier) : W V (-x) * W V x = 1 := by
  rw [W_mul_W, weylPhase_neg_self, one_smul, neg_add_cancel, W_zero]

theorem W_comm_phase (x y : V.carrier) :
    W V x * W V y = Complex.exp (-Complex.I * (V.form x y : ℂ)) • (W V y * W V x) := by
  rw [W_mul_W, W_mul_W, smul_smul, add_comm y x, ← weylPhase_comm_factor]

theorem W_commute_iff (x y : V.carrier) :
    Commute (W V x) (W V y) ↔ ∃ k : ℤ, V.form x y = 2 * Real.pi * k := by
  constructor
  · intro hc
    have h1 := hc.eq
    rw [W_mul_W, W_mul_W, add_comm y x] at h1
    have h2 := congrArg (fun a : WeylAlg V => a.toFinsupp (x + y)) h1
    simp only [smul_toFinsupp, W, smul_apply, Finsupp.single_eq_same, smul_eq_mul,
      mul_one] at h2
    have h3 : Complex.exp (-Complex.I * (V.form x y : ℂ)) = 1 := by
      have hp := weylPhase_comm_factor V x y
      rw [h2] at hp
      have hne : weylPhase V y x ≠ 0 := Complex.exp_ne_zero _
      exact mul_right_cancel₀ hne (by rw [one_mul]; exact hp.symm)
    rw [Complex.exp_eq_one_iff] at h3
    obtain ⟨n, hn⟩ := h3
    refine ⟨-n, ?_⟩
    have him := congrArg Complex.im hn
    simp only [Complex.mul_im, Complex.neg_im, Complex.I_im, Complex.neg_re, Complex.I_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_mul, neg_zero,
      Complex.intCast_im, Complex.intCast_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat] at him
    push_cast
    linarith
  · rintro ⟨k, hk⟩
    change W V x * W V y = W V y * W V x
    rw [W_comm_phase, hk]
    have hexp : Complex.exp (-Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      refine ⟨-k, ?_⟩
      push_cast
      ring
    rw [hexp, one_smul]

theorem W_commute_of_form_zero {x y : V.carrier} (h : V.form x y = 0) :
    Commute (W V x) (W V y) :=
  (W_commute_iff x y).2 ⟨0, by simpa using h⟩

theorem W_anticommute_of_form_pi {x y : V.carrier} (h : V.form x y = Real.pi) :
    W V x * W V y = -(W V y * W V x) := by
  rw [W_comm_phase, h]
  have hexp : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
    have h1 : -Complex.I * (Real.pi : ℂ) = -(Real.pi * Complex.I) := by ring
    rw [h1, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [hexp, neg_one_smul]

theorem noncommutative_of_form_ne_zero {x y : V.carrier} (h : V.form x y ≠ 0) :
    ∃ a b : WeylAlg V, a * b ≠ b * a := by
  let t : ℝ := Real.pi / V.form x y
  have ht : V.form (t • x) y = Real.pi := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, t]
    exact div_mul_cancel₀ Real.pi h
  refine ⟨W V (t • x), W V y, ?_⟩
  intro hc
  have hanti := W_anticommute_of_form_pi ht
  rw [hc] at hanti
  have h2 : (2 : ℂ) • (W V y * W V (t • x)) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.1 hanti
  have h3 := congrArg (fun a : WeylAlg V => a.toFinsupp (y + t • x)) h2
  rw [W_mul_W] at h3
  simp only [smul_toFinsupp, W, smul_apply, Finsupp.single_eq_same, smul_eq_mul,
    mul_one, zero_toFinsupp, zero_apply] at h3
  exact (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)) h3

def map {V : PresymplecticSpace.{u}} {W_sp : PresymplecticSpace.{v}}
    (T : SympHom V W_sp) : WeylAlg V →⋆ₐ[ℂ] WeylAlg W_sp where
  toFun a := ⟨a.toFinsupp.mapDomain T.toLinearMap⟩
  map_one' := by
    ext z
    simp [one_def, W, Finsupp.mapDomain_single]
  map_mul' a b := by
    change (⟨(a * b).toFinsupp.mapDomain T.toLinearMap⟩ : WeylAlg W_sp) =
      ⟨a.toFinsupp.mapDomain T.toLinearMap⟩ * ⟨b.toFinsupp.mapDomain T.toLinearMap⟩
    induction a using induction_linear with
    | h0 =>
      simp only [zero_mul, zero_toFinsupp, Finsupp.mapDomain_zero]
      exact (zero_mul _).symm
    | hadd a₁ a₂ h₁ h₂ =>
      simp only [add_mul, add_toFinsupp, Finsupp.mapDomain_add]
      change (⟨(a₁ * b).toFinsupp.mapDomain T.toLinearMap⟩ : WeylAlg W_sp) +
          ⟨(a₂ * b).toFinsupp.mapDomain T.toLinearMap⟩ =
        (⟨a₁.toFinsupp.mapDomain T.toLinearMap⟩ + ⟨a₂.toFinsupp.mapDomain T.toLinearMap⟩) *
          ⟨b.toFinsupp.mapDomain T.toLinearMap⟩
      rw [h₁, h₂, add_mul]
    | hW x cx =>
      induction b using induction_linear with
      | h0 =>
        simp only [mul_zero, zero_toFinsupp, Finsupp.mapDomain_zero]
        exact (mul_zero _).symm
      | hadd b₁ b₂ h₁ h₂ =>
        simp only [mul_add, add_toFinsupp, Finsupp.mapDomain_add]
        change (⟨(cx • W V x * b₁).toFinsupp.mapDomain T.toLinearMap⟩ : WeylAlg W_sp) +
            ⟨(cx • W V x * b₂).toFinsupp.mapDomain T.toLinearMap⟩ =
          ⟨(cx • W V x).toFinsupp.mapDomain T.toLinearMap⟩ *
            (⟨b₁.toFinsupp.mapDomain T.toLinearMap⟩ + ⟨b₂.toFinsupp.mapDomain T.toLinearMap⟩)
        rw [h₁, h₂, mul_add]
      | hW y cy =>
        rw [smul_W_mul_smul_W]
        ext z
        simp only [smul_toFinsupp, W, Finsupp.smul_single, smul_eq_mul, mul_one,
          Finsupp.mapDomain_single, map_add]
        have h : (⟨Finsupp.single (T.toLinearMap x) cx⟩ : WeylAlg W_sp) *
            ⟨Finsupp.single (T.toLinearMap y) cy⟩ =
            (cx * cy * weylPhase W_sp (T.toLinearMap x) (T.toLinearMap y)) •
              W W_sp (T.toLinearMap x + T.toLinearMap y) := by
          have h1 : (⟨Finsupp.single (T.toLinearMap x) cx⟩ : WeylAlg W_sp) =
              cx • W W_sp (T.toLinearMap x) := by ext; simp [W]
          have h2 : (⟨Finsupp.single (T.toLinearMap y) cy⟩ : WeylAlg W_sp) =
              cy • W W_sp (T.toLinearMap y) := by ext; simp [W]
          rw [h1, h2, smul_W_mul_smul_W]
        rw [h, weylPhase_map T x y]
        simp [W]
  map_zero' := by ext z; simp
  map_add' a b := by ext z; simp [Finsupp.mapDomain_add]
  commutes' c := by
    ext z
    simp [algebraMap_eq, one_def, W, Finsupp.mapDomain_single]
  map_star' a := by
    induction a using induction_linear with
    | h0 =>
      simp only [star_zero, zero_toFinsupp, Finsupp.mapDomain_zero]
      exact (star_zero (WeylAlg W_sp)).symm
    | hadd a₁ a₂ h₁ h₂ =>
      simp only [star_add, add_toFinsupp, Finsupp.mapDomain_add]
      change (⟨(star a₁).toFinsupp.mapDomain T.toLinearMap⟩ : WeylAlg W_sp) +
          ⟨(star a₂).toFinsupp.mapDomain T.toLinearMap⟩ =
        star (⟨a₁.toFinsupp.mapDomain T.toLinearMap⟩ + ⟨a₂.toFinsupp.mapDomain T.toLinearMap⟩)
      rw [h₁, h₂, star_add]
    | hW x c =>
      rw [star_smul_W]
      ext z
      simp only [smul_toFinsupp, W, Finsupp.smul_single, smul_eq_mul, mul_one,
        Finsupp.mapDomain_single, map_neg]
      have h : star (⟨Finsupp.single (T.toLinearMap x) c⟩ : WeylAlg W_sp) =
          star c • W W_sp (-(T.toLinearMap x)) := by
        have h1 : (⟨Finsupp.single (T.toLinearMap x) c⟩ : WeylAlg W_sp) =
            c • W W_sp (T.toLinearMap x) := by ext; simp [W]
        rw [h1, star_smul_W]
      rw [h]
      simp [W]

@[scoped simp] theorem map_W {V : PresymplecticSpace.{u}} {W_sp : PresymplecticSpace.{v}}
    (T : SympHom V W_sp) (x : V.carrier) :
    map T (W V x) = W W_sp (T.toLinearMap x) := by
  ext z
  simp [map, W, Finsupp.mapDomain_single]

theorem map_id (V : PresymplecticSpace.{u}) (a : WeylAlg V) :
    map (SympHom.id V) a = a := by
  ext z
  simp [map, SympHom.id]

theorem map_comp {U : PresymplecticSpace.{u}} {V : PresymplecticSpace.{v}}
    {W_sp : PresymplecticSpace.{w}} (g : SympHom V W_sp) (f : SympHom U V) (a : WeylAlg U) :
    map (g.comp f) a = map g (map f a) := by
  ext z
  simp [map, SympHom.comp, Finsupp.mapDomain_comp]

theorem map_injective {V : PresymplecticSpace.{u}} {W_sp : PresymplecticSpace.{v}}
    (T : SympHom V W_sp) (hT : Function.Injective T.toLinearMap) :
    Function.Injective (map T) := by
  intro a b h
  ext z
  have h1 : a.toFinsupp.mapDomain T.toLinearMap = b.toFinsupp.mapDomain T.toLinearMap :=
    congrArg toFinsupp h
  exact congrArg (fun f => f z) (Finsupp.mapDomain_injective hT h1)

theorem map_surjective {V : PresymplecticSpace.{u}} {W_sp : PresymplecticSpace.{v}}
    (T : SympHom V W_sp) (hT : Function.Surjective T.toLinearMap) :
    Function.Surjective (map T) := by
  intro b
  induction b using induction_linear with
  | h0 => exact ⟨0, map_zero _⟩
  | hadd b₁ b₂ h₁ h₂ =>
    obtain ⟨a₁, rfl⟩ := h₁
    obtain ⟨a₂, rfl⟩ := h₂
    exact ⟨a₁ + a₂, map_add _ _ _⟩
  | hW y c =>
    obtain ⟨x, rfl⟩ := hT y
    exact ⟨c • W V x, by simp⟩

def equiv {V : PresymplecticSpace.{u}} {W_sp : PresymplecticSpace.{v}}
    (e : SympEquiv V W_sp) : WeylAlg V ≃⋆ₐ[ℂ] WeylAlg W_sp :=
  StarAlgEquiv.ofStarAlgHom (map e.toSympHom) (map e.symm.toSympHom)
    (StarAlgHom.ext fun a => by
      simp only [StarAlgHom.comp_apply, StarAlgHom.coe_id, id_eq, ← map_comp]
      have h : e.symm.toSympHom.comp e.toSympHom = SympHom.id V := by
        ext x
        exact e.left_inv x
      rw [h, map_id])
    (StarAlgHom.ext fun a => by
      simp only [StarAlgHom.comp_apply, StarAlgHom.coe_id, id_eq, ← map_comp]
      have h : e.toSympHom.comp e.symm.toSympHom = SympHom.id W_sp := by
        ext y
        exact e.right_inv y
      rw [h, map_id])

theorem commute_of_sympOrthogonal {V₁ : PresymplecticSpace.{u}}
    {V₂ : PresymplecticSpace.{v}} {W_sp : PresymplecticSpace.{w}}
    (T₁ : SympHom V₁ W_sp) (T₂ : SympHom V₂ W_sp)
    (horth : ∀ x₁ x₂, W_sp.form (T₁.toLinearMap x₁) (T₂.toLinearMap x₂) = 0)
    (a₁ : WeylAlg V₁) (a₂ : WeylAlg V₂) :
    Commute (map T₁ a₁) (map T₂ a₂) := by
  induction a₁ using induction_linear with
  | h0 => simp
  | hadd x y hx hy =>
    rw [map_add]
    exact hx.add_left hy
  | hW x₁ c₁ =>
    induction a₂ using induction_linear with
    | h0 => simp
    | hadd x y hx hy =>
      rw [map_add]
      exact hx.add_right hy
    | hW x₂ c₂ =>
      simp only [map_smul, map_W]
      exact ((W_commute_of_form_zero (horth x₁ x₂)).smul_left c₁).smul_right c₂

end WeylAlg

abbrev WeylHilbert (V : PresymplecticSpace.{u}) : Type u :=
  lp (fun _ : V.carrier => ℂ) 2

namespace WeylCStar

open scoped WeylAlg

open WeylAlg

private theorem norm_mul_weylPhase (V : PresymplecticSpace.{u}) (s y : V.carrier) (z : ℂ) :
    ‖weylPhase V s y * z‖ = ‖z‖ := by
  rw [norm_mul, norm_weylPhase, one_mul]

private def weylUnitaryLinIso (V : PresymplecticSpace.{u}) (s : V.carrier) :
    WeylHilbert V →ₗᵢ[ℂ] WeylHilbert V where
  toFun ψ :=
    ⟨fun y => weylPhase V s y * ψ (y - s), by
      have hmem := lp.memℓp ψ
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hmem ⊢
      have hcomp := (Equiv.subRight s).summable_iff.2 hmem
      refine hcomp.congr fun y => ?_
      simp only [Function.comp_apply, Equiv.subRight_apply, norm_mul_weylPhase]⟩
  map_add' ψ₁ ψ₂ := by
    ext y
    change weylPhase V s y * (ψ₁ (y - s) + ψ₂ (y - s)) =
      weylPhase V s y * ψ₁ (y - s) + weylPhase V s y * ψ₂ (y - s)
    ring
  map_smul' c ψ := by
    ext y
    change weylPhase V s y * (c * ψ (y - s)) = c * (weylPhase V s y * ψ (y - s))
    ring
  norm_map' ψ := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by rw [h2]; norm_num
    have hnorm : ∀ φ : WeylHilbert V, ‖φ‖ ^ 2 = ∑' y, ‖φ y‖ ^ 2 := fun φ => by
      have := lp.norm_rpow_eq_tsum hpos φ
      simpa only [h2, Real.rpow_two] using this
    let res : WeylHilbert V := ⟨fun y => weylPhase V s y * ψ (y - s), by
      have hmem := lp.memℓp ψ
      rw [memℓp_gen_iff hpos] at hmem ⊢
      exact ((Equiv.subRight s).summable_iff.2 hmem).congr fun y => by
        simp only [Function.comp_apply, Equiv.subRight_apply, norm_mul_weylPhase]⟩
    change ‖res‖ = ‖ψ‖
    have hsq : ‖res‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [hnorm, hnorm]
      calc
        ∑' y, ‖weylPhase V s y * ψ (y - s)‖ ^ 2
            = ∑' y, ‖ψ (y - s)‖ ^ 2 := by
              congr 1; ext y; rw [norm_mul_weylPhase]
        _ = ∑' y, ‖ψ y‖ ^ 2 := (Equiv.subRight s).tsum_eq (fun y => ‖ψ y‖ ^ 2)
    nlinarith [norm_nonneg ψ, norm_nonneg res]

def weylUnitary (V : PresymplecticSpace.{u}) (s : V.carrier) :
    WeylHilbert V →L[ℂ] WeylHilbert V :=
  (weylUnitaryLinIso V s).toContinuousLinearMap

@[scoped simp] theorem weylUnitary_apply (V : PresymplecticSpace.{u}) (s : V.carrier)
    (ψ : WeylHilbert V) (y : V.carrier) :
    weylUnitary V s ψ y = weylPhase V s y * ψ (y - s) := rfl

theorem weylUnitary_norm_apply (V : PresymplecticSpace.{u}) (s : V.carrier)
    (ψ : WeylHilbert V) : ‖weylUnitary V s ψ‖ = ‖ψ‖ :=
  (weylUnitaryLinIso V s).norm_map ψ

theorem weylUnitary_norm (V : PresymplecticSpace.{u}) (s : V.carrier) :
    ‖weylUnitary V s‖ = 1 := by
  classical
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => by
      rw [one_mul, weylUnitary_norm_apply]
  · have h := ContinuousLinearMap.le_opNorm (weylUnitary V s) (lp.single 2 (0 : V.carrier) (1 : ℂ))
    have h1 : ‖lp.single (E := fun _ : V.carrier => ℂ) 2 (0 : V.carrier) (1 : ℂ)‖ = 1 := by
      rw [lp.norm_single (by norm_num), norm_one]
    rw [weylUnitary_norm_apply, h1, mul_one] at h
    exact h

theorem weylUnitary_zero (V : PresymplecticSpace.{u}) :
    weylUnitary V 0 = 1 := by
  ext ψ y
  simp [weylPhase_zero_left]

theorem weylUnitary_mul (V : PresymplecticSpace.{u}) (s₁ s₂ : V.carrier) :
    weylUnitary V s₁ * weylUnitary V s₂ =
      weylPhase V s₁ s₂ • weylUnitary V (s₁ + s₂) := by
  ext ψ y
  change weylPhase V s₁ y * (weylPhase V s₂ (y - s₁) * ψ (y - s₁ - s₂)) =
    weylPhase V s₁ s₂ * (weylPhase V (s₁ + s₂) y * ψ (y - (s₁ + s₂)))
  rw [sub_sub]
  have hph : weylPhase V s₁ y * weylPhase V s₂ (y - s₁) =
      weylPhase V s₁ s₂ * weylPhase V (s₁ + s₂) y := by
    unfold weylPhase
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [map_sub, map_add, LinearMap.add_apply, V.skew s₂ s₁]
    push_cast
    ring
  rw [← mul_assoc, ← mul_assoc, hph]

theorem weylUnitary_star (V : PresymplecticSpace.{u}) (s : V.carrier) :
    star (weylUnitary V s) = weylUnitary V (-s) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  apply ContinuousLinearMap.ext
  intro ψ
  apply ext_inner_left ℂ
  intro φ
  rw [ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hph : ∀ z : V.carrier,
      starRingEnd ℂ (weylPhase V s (z + s)) = weylPhase V (-s) z := fun z => by
    rw [star_weylPhase]
    unfold weylPhase
    congr 1
    simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, V.self_zero]
    rw [V.skew z s]
    push_cast
    ring
  calc
    ∑' y, inner ℂ (weylUnitary V s φ y) (ψ y)
        = ∑' y, inner ℂ (weylPhase V s y * φ (y - s)) (ψ y) := rfl
    _ = ∑' y, inner ℂ (φ (y - s)) (starRingEnd ℂ (weylPhase V s y) * ψ y) := by
          congr 1; ext y
          rw [RCLike.inner_apply, RCLike.inner_apply, map_mul]
          ring
    _ = ∑' z, inner ℂ (φ z) (starRingEnd ℂ (weylPhase V s (z + s)) * ψ (z + s)) :=
          ((Equiv.addRight s).tsum_eq
            (fun y => inner ℂ (φ (y - s)) (starRingEnd ℂ (weylPhase V s y) * ψ y))).symm.trans
            (by
              congr 1; ext z
              change inner ℂ (φ ((z + s) - s))
                (starRingEnd ℂ (weylPhase V s (z + s)) * ψ (z + s)) = _
              rw [add_sub_cancel_right])
    _ = ∑' z, inner ℂ (φ z) (weylUnitary V (-s) ψ z) :=
          tsum_congr fun z => by
            change inner ℂ (φ z) (starRingEnd ℂ (weylPhase V s (z + s)) * ψ (z + s)) =
              inner ℂ (φ z) (weylPhase V (-s) z * ψ (z - -s))
            rw [sub_neg_eq_add, hph z]

def regRep (V : PresymplecticSpace.{u}) :
    WeylAlg V →⋆ₐ[ℂ] (WeylHilbert V →L[ℂ] WeylHilbert V) where
  toFun a := a.toFinsupp.sum fun s c => c • weylUnitary V s
  map_one' := by
    change (Finsupp.single (0 : V.carrier) (1 : ℂ)).sum (fun s c => c • weylUnitary V s) = 1
    rw [Finsupp.sum_single_index (by simp), one_smul, weylUnitary_zero]
  map_zero' := by simp
  map_add' a b := by
    change (a.toFinsupp + b.toFinsupp).sum (fun s c => c • weylUnitary V s) = _
    rw [Finsupp.sum_add_index']
    · intro s; simp
    · intro s c₁ c₂; rw [add_smul]
  commutes' c := by
    change (c • (1 : WeylAlg V)).toFinsupp.sum (fun s d => d • weylUnitary V s) =
      algebraMap ℂ (WeylHilbert V →L[ℂ] WeylHilbert V) c
    simp only [smul_toFinsupp, one_def, W, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [Finsupp.sum_single_index (by simp), weylUnitary_zero, Algebra.algebraMap_eq_smul_one]
  map_mul' a b := by
    have hadd : ∀ x y : WeylAlg V,
        (x + y).toFinsupp.sum (fun s c => c • weylUnitary V s) =
        x.toFinsupp.sum (fun s c => c • weylUnitary V s) +
        y.toFinsupp.sum (fun s c => c • weylUnitary V s) := fun x y =>
      Finsupp.sum_add_index' (f := x.toFinsupp) (g := y.toFinsupp)
        (h := fun s c => c • weylUnitary V s) (fun _ => zero_smul _ _)
        (fun _ _ _ => add_smul _ _ _)
    have hsmul : ∀ (x : V.carrier) (c : ℂ),
        (c • W V x).toFinsupp.sum (fun s d => d • weylUnitary V s) =
          c • weylUnitary V x := fun x c => by
      simp only [smul_toFinsupp, W, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [Finsupp.sum_single_index (by simp)]
    induction a using WeylAlg.induction_linear with
    | h0 => simp
    | hadd a₁ a₂ h₁ h₂ => rw [add_mul, hadd, h₁, h₂, hadd, add_mul]
    | hW x cx =>
      induction b using WeylAlg.induction_linear with
      | h0 => simp
      | hadd b₁ b₂ h₁ h₂ => rw [mul_add, hadd, h₁, h₂, hadd, mul_add]
      | hW y cy =>
        rw [smul_W_mul_smul_W, hsmul, hsmul, hsmul, smul_mul_assoc, mul_smul_comm,
          weylUnitary_mul, smul_smul, smul_smul]
  map_star' a := by
    have hadd : ∀ x y : WeylAlg V,
        (x + y).toFinsupp.sum (fun s c => c • weylUnitary V s) =
        x.toFinsupp.sum (fun s c => c • weylUnitary V s) +
        y.toFinsupp.sum (fun s c => c • weylUnitary V s) := fun x y =>
      Finsupp.sum_add_index' (f := x.toFinsupp) (g := y.toFinsupp)
        (h := fun s c => c • weylUnitary V s) (fun _ => zero_smul _ _)
        (fun _ _ _ => add_smul _ _ _)
    have hsmul : ∀ (x : V.carrier) (c : ℂ),
        (c • W V x).toFinsupp.sum (fun s d => d • weylUnitary V s) =
          c • weylUnitary V x := fun x c => by
      simp only [smul_toFinsupp, W, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [Finsupp.sum_single_index (by simp)]
    induction a using WeylAlg.induction_linear with
    | h0 => simp
    | hadd a₁ a₂ h₁ h₂ => rw [star_add, hadd, h₁, h₂, hadd, star_add]
    | hW x c =>
      rw [star_smul_W, hsmul, hsmul, star_smul, weylUnitary_star]

@[scoped simp] theorem regRep_W (V : PresymplecticSpace.{u}) (s : V.carrier) :
    regRep V (W V s) = weylUnitary V s := by
  change (Finsupp.single s (1 : ℂ)).sum (fun x c => c • weylUnitary V x) = weylUnitary V s
  rw [Finsupp.sum_single_index (by simp), one_smul]

theorem regRep_apply_deltaZero (V : PresymplecticSpace.{u}) (a : WeylAlg V) (y : V.carrier) :
    letI : DecidableEq V.carrier := Classical.decEq V.carrier
    regRep V a (lp.single 2 (0 : V.carrier) (1 : ℂ)) y = a.toFinsupp y := by
  classical
  induction a using WeylAlg.induction_linear with
  | h0 => simp
  | hadd a₁ a₂ h₁ h₂ =>
    rw [map_add, _root_.add_apply, FunLike.coe_add, Pi.add_apply, h₁, h₂,
      add_toFinsupp, add_apply]
  | hW x c =>
    rw [map_smul, regRep_W, _root_.smul_apply, FunLike.coe_smul, Pi.smul_apply,
      weylUnitary_apply, lp.coeFn_single]
    simp only [smul_toFinsupp, W, smul_apply, smul_eq_mul]
    by_cases hxy : y = x
    · subst hxy
      simp [weylPhase_self]
    · have hne : y - x ≠ 0 := sub_ne_zero.2 hxy
      rw [Pi.single_eq_of_ne hne, mul_zero, mul_zero, Finsupp.single_eq_of_ne hxy,
        mul_zero]

theorem regRep_injective (V : PresymplecticSpace.{u}) : Function.Injective (regRep V) := by
  intro a b h
  ext y
  rw [← regRep_apply_deltaZero V a y, ← regRep_apply_deltaZero V b y, h]

def preCStar (V : PresymplecticSpace.{u}) :
    StarSubalgebra ℂ (WeylHilbert V →L[ℂ] WeylHilbert V) :=
  (regRep V).range

def alg (V : PresymplecticSpace.{u}) :
    StarSubalgebra ℂ (WeylHilbert V →L[ℂ] WeylHilbert V) :=
  (preCStar V).topologicalClosure

theorem alg_isClosed (V : PresymplecticSpace.{u}) :
    IsClosed (alg V : Set (WeylHilbert V →L[ℂ] WeylHilbert V)) :=
  StarSubalgebra.isClosed_topologicalClosure _

scoped instance alg_cstarAlgebra (V : PresymplecticSpace.{u}) : CStarAlgebra (alg V) :=
  letI : IsClosed (alg V : Set (WeylHilbert V →L[ℂ] WeylHilbert V)) := alg_isClosed V
  inferInstance

def weylOp (V : PresymplecticSpace.{u}) (s : V.carrier) : alg V :=
  ⟨weylUnitary V s, StarSubalgebra.le_topologicalClosure _ ⟨W V s, regRep_W V s⟩⟩

@[scoped simp] theorem weylOp_coe (V : PresymplecticSpace.{u}) (s : V.carrier) :
    (weylOp V s : WeylHilbert V →L[ℂ] WeylHilbert V) = weylUnitary V s := rfl

theorem weylOp_zero (V : PresymplecticSpace.{u}) : weylOp V 0 = 1 :=
  Subtype.ext (weylUnitary_zero V)

theorem weylOp_mul (V : PresymplecticSpace.{u}) (s₁ s₂ : V.carrier) :
    weylOp V s₁ * weylOp V s₂ = weylPhase V s₁ s₂ • weylOp V (s₁ + s₂) :=
  Subtype.ext (weylUnitary_mul V s₁ s₂)

theorem weylOp_star (V : PresymplecticSpace.{u}) (s : V.carrier) :
    star (weylOp V s) = weylOp V (-s) :=
  Subtype.ext (weylUnitary_star V s)

theorem weylOp_mul_neg (V : PresymplecticSpace.{u}) (s : V.carrier) :
    weylOp V s * weylOp V (-s) = 1 := by
  rw [weylOp_mul, weylPhase_self_neg, one_smul, add_neg_cancel, weylOp_zero]

theorem weylOp_norm (V : PresymplecticSpace.{u}) (s : V.carrier) :
    ‖weylOp V s‖ = 1 :=
  weylUnitary_norm V s

theorem weylOp_comm_phase (V : PresymplecticSpace.{u}) (x y : V.carrier) :
    weylOp V x * weylOp V y =
      Complex.exp (-Complex.I * (V.form x y : ℂ)) • (weylOp V y * weylOp V x) := by
  rw [weylOp_mul, weylOp_mul, smul_smul, add_comm y x, ← weylPhase_comm_factor]

theorem weylOp_commute_iff (V : PresymplecticSpace.{u}) (x y : V.carrier) :
    Commute (weylOp V x) (weylOp V y) ↔ ∃ k : ℤ, V.form x y = 2 * Real.pi * k := by
  rw [← W_commute_iff (V := V) x y]
  constructor
  · intro h
    change W V x * W V y = W V y * W V x
    apply regRep_injective V
    rw [map_mul, map_mul, regRep_W, regRep_W]
    exact congrArg Subtype.val h.eq
  · intro h
    exact Subtype.ext (by
      change weylUnitary V x * weylUnitary V y = weylUnitary V y * weylUnitary V x
      rw [← regRep_W, ← regRep_W, ← map_mul, ← map_mul, h.eq])

theorem noncommutative_of_form_ne_zero {V : PresymplecticSpace.{u}} {x y : V.carrier}
    (h : V.form x y ≠ 0) : ∃ a b : alg V, a * b ≠ b * a := by
  obtain ⟨a, b, hab⟩ := WeylAlg.noncommutative_of_form_ne_zero h
  refine ⟨⟨regRep V a, StarSubalgebra.le_topologicalClosure _ ⟨a, rfl⟩⟩,
    ⟨regRep V b, StarSubalgebra.le_topologicalClosure _ ⟨b, rfl⟩⟩, ?_⟩
  intro hc
  apply hab
  apply regRep_injective V
  rw [map_mul, map_mul]
  exact congrArg Subtype.val hc

private def embedZero {V : PresymplecticSpace.{u}} {W_sp : PresymplecticSpace.{v}}
    (T : SympHom V W_sp) (hT : Function.Injective T.toLinearMap) :
    WeylHilbert V →ₗᵢ[ℂ] WeylHilbert W_sp := by
  classical
  let f : WeylHilbert V → W_sp.carrier → ℂ := fun ψ y =>
    if h : ∃ x, T.toLinearMap x = y then ψ h.choose else 0
  have hf_apply : ∀ ψ x, f ψ (T.toLinearMap x) = ψ x := fun ψ x => by
    simp only [f]
    have hex : ∃ x', T.toLinearMap x' = T.toLinearMap x := ⟨x, rfl⟩
    rw [dite_eq_left hex, hT hex.choose_spec]
  have hf_zero : ∀ ψ y, y ∉ Set.range T.toLinearMap → f ψ y = 0 := fun ψ y hy => by
    simp only [f]
    exact dite_eq_right hy
  have hmem : ∀ ψ : WeylHilbert V, Memℓp (f ψ) 2 := fun ψ => by
    have hψ := lp.memℓp ψ
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hψ ⊢
    have hts := hT.summable_iff (f := fun y => ‖f ψ y‖ ^ (2 : ℝ≥0∞).toReal) (by
      intro y hy
      rw [hf_zero ψ y hy, norm_zero]
      norm_num)
    exact hts.1 (hψ.congr fun x => by
      change ‖ψ x‖ ^ (2 : ℝ≥0∞).toReal = ‖f ψ (T.toLinearMap x)‖ ^ (2 : ℝ≥0∞).toReal
      rw [hf_apply])
  refine
    { toFun := fun ψ => ⟨f ψ, hmem ψ⟩
      map_add' := fun ψ₁ ψ₂ => by
        ext y
        change f (ψ₁ + ψ₂) y = f ψ₁ y + f ψ₂ y
        simp only [f]
        split_ifs <;> simp
      map_smul' := fun c ψ => by
        ext y
        change f (c • ψ) y = c * f ψ y
        simp only [f]
        split_ifs <;> simp
      norm_map' := fun ψ => by
        have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
        have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by rw [h2]; norm_num
        have hnormV : ∀ φ : WeylHilbert V, ‖φ‖ ^ 2 = ∑' x, ‖φ x‖ ^ 2 := fun φ => by
          simpa only [h2, Real.rpow_two] using lp.norm_rpow_eq_tsum hpos φ
        have hnormW : ∀ φ : WeylHilbert W_sp, ‖φ‖ ^ 2 = ∑' y, ‖φ y‖ ^ 2 := fun φ => by
          simpa only [h2, Real.rpow_two] using lp.norm_rpow_eq_tsum hpos φ
        let res : WeylHilbert W_sp := ⟨f ψ, hmem ψ⟩
        change ‖res‖ = ‖ψ‖
        have hsq : ‖res‖ ^ 2 = ‖ψ‖ ^ 2 := by
          rw [hnormW, hnormV]
          calc
            ∑' y, ‖f ψ y‖ ^ 2
                = ∑' x, ‖f ψ (T.toLinearMap x)‖ ^ 2 := by
                  rw [← tsum_range (f := fun y => ‖f ψ y‖ ^ 2) hT]
                  exact (tsum_subtype_eq_of_support_subset (fun y hy => by
                    by_contra hnot
                    exact hy (by
                      change ‖f ψ y‖ ^ 2 = 0
                      rw [hf_zero ψ y hnot, norm_zero, zero_pow two_ne_zero]))).symm
            _ = ∑' x, ‖ψ x‖ ^ 2 := by congr 1; ext x; rw [hf_apply]
        nlinarith [norm_nonneg ψ, norm_nonneg res] }

private theorem embedZero_apply_map {V : PresymplecticSpace.{u}}
    {W_sp : PresymplecticSpace.{v}} (T : SympHom V W_sp)
    (hT : Function.Injective T.toLinearMap) (ψ : WeylHilbert V) (x : V.carrier) :
    embedZero T hT ψ (T.toLinearMap x) = ψ x := by
  classical
  change (if h : ∃ x', T.toLinearMap x' = T.toLinearMap x then ψ h.choose else 0) = ψ x
  have hex : ∃ x', T.toLinearMap x' = T.toLinearMap x := ⟨x, rfl⟩
  rw [dite_eq_left hex, hT hex.choose_spec]

private theorem embedZero_apply_of_notMem {V : PresymplecticSpace.{u}}
    {W_sp : PresymplecticSpace.{v}} (T : SympHom V W_sp)
    (hT : Function.Injective T.toLinearMap) (ψ : WeylHilbert V) {y : W_sp.carrier}
    (hy : y ∉ Set.range T.toLinearMap) :
    embedZero T hT ψ y = 0 := by
  classical
  change (if h : ∃ x', T.toLinearMap x' = y then ψ h.choose else 0) = 0
  exact dite_eq_right hy

private theorem embedZero_intertwine {V : PresymplecticSpace.{u}}
    {W_sp : PresymplecticSpace.{v}} (T : SympHom V W_sp)
    (hT : Function.Injective T.toLinearMap) (a : WeylAlg V) (ψ : WeylHilbert V) :
    regRep W_sp (WeylAlg.map T a) (embedZero T hT ψ) = embedZero T hT (regRep V a ψ) := by
  induction a using WeylAlg.induction_linear with
  | h0 => simp
  | hadd a₁ a₂ h₁ h₂ =>
    simp only [map_add, _root_.add_apply, h₁, h₂]
  | hW s c =>
    simp only [map_smul, map_W, regRep_W, _root_.smul_apply]
    congr 1
    ext y
    change weylPhase W_sp (T.toLinearMap s) y * embedZero T hT ψ (y - T.toLinearMap s) =
      embedZero T hT (weylUnitary V s ψ) y
    by_cases hy : y ∈ Set.range T.toLinearMap
    · obtain ⟨x, rfl⟩ := hy
      rw [← map_sub, embedZero_apply_map, embedZero_apply_map, weylUnitary_apply, weylPhase_map]
    · have h2 : y - T.toLinearMap s ∉ Set.range T.toLinearMap := by
        rintro ⟨x', hx'⟩
        exact hy ⟨x' + s, by rw [map_add, hx', sub_add_cancel]⟩
      rw [embedZero_apply_of_notMem T hT _ hy, embedZero_apply_of_notMem T hT _ h2, mul_zero]

private theorem norm_regRep_le_map {V : PresymplecticSpace.{u}}
    {W_sp : PresymplecticSpace.{v}} (T : SympHom V W_sp)
    (hT : Function.Injective T.toLinearMap) (a : WeylAlg V) :
    ‖regRep V a‖ ≤ ‖regRep W_sp (WeylAlg.map T a)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ψ => ?_
  calc
    ‖regRep V a ψ‖ = ‖embedZero T hT (regRep V a ψ)‖ := ((embedZero T hT).norm_map _).symm
    _ = ‖regRep W_sp (WeylAlg.map T a) (embedZero T hT ψ)‖ := by rw [embedZero_intertwine]
    _ ≤ ‖regRep W_sp (WeylAlg.map T a)‖ * ‖embedZero T hT ψ‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ = ‖regRep W_sp (WeylAlg.map T a)‖ * ‖ψ‖ := by rw [(embedZero T hT).norm_map]

private def cosetEquiv {V : PresymplecticSpace.{u}} {W_sp : PresymplecticSpace.{v}}
    (T : SympHom V W_sp) (hT : Function.Injective T.toLinearMap) :
    (W_sp.carrier ⧸ T.toLinearMap.range.toAddSubgroup) × V.carrier ≃ W_sp.carrier :=
  let H : AddSubgroup W_sp.carrier := T.toLinearMap.range.toAddSubgroup
  Equiv.ofBijective (fun p : (W_sp.carrier ⧸ H) × V.carrier =>
      Quotient.out p.1 + T.toLinearMap p.2)
    ⟨by
      rintro ⟨q₁, x₁⟩ ⟨q₂, x₂⟩ heq
      have hdiff : -Quotient.out q₁ + Quotient.out q₂ ∈ H := by
        refine ⟨x₁ - x₂, ?_⟩
        rw [map_sub]
        have h1 : Quotient.out q₁ + T.toLinearMap x₁ = Quotient.out q₂ + T.toLinearMap x₂ := heq
        calc
          T.toLinearMap x₁ - T.toLinearMap x₂
              = (-Quotient.out q₁ + (Quotient.out q₁ + T.toLinearMap x₁)) - T.toLinearMap x₂ := by
                rw [neg_add_cancel_left]
          _ = (-Quotient.out q₁ + (Quotient.out q₂ + T.toLinearMap x₂)) - T.toLinearMap x₂ := by
                rw [h1]
          _ = -Quotient.out q₁ + Quotient.out q₂ := by
                rw [← add_assoc, add_sub_cancel_right]
      have hq : q₁ = q₂ := by
        have hmk : (QuotientAddGroup.mk (Quotient.out q₁) : W_sp.carrier ⧸ H) =
            QuotientAddGroup.mk (Quotient.out q₂) :=
          QuotientAddGroup.eq.2 hdiff
        rwa [QuotientAddGroup.out_eq', QuotientAddGroup.out_eq'] at hmk
      subst hq
      exact Prod.ext rfl (hT (add_left_cancel heq)),
     by
      intro y
      let q : W_sp.carrier ⧸ H := QuotientAddGroup.mk y
      have hrel : -Quotient.out q + y ∈ H :=
        QuotientAddGroup.eq.1 (Quotient.out_eq q)
      obtain ⟨x, hx⟩ := hrel
      refine ⟨(q, x), ?_⟩
      change Quotient.out q + T.toLinearMap x = y
      rw [hx, add_neg_cancel_left]⟩

private theorem cosetEquiv_apply {V : PresymplecticSpace.{u}} {W_sp : PresymplecticSpace.{v}}
    (T : SympHom V W_sp) (hT : Function.Injective T.toLinearMap)
    (q : W_sp.carrier ⧸ T.toLinearMap.range.toAddSubgroup) (x : V.carrier) :
    cosetEquiv T hT (q, x) = Quotient.out q + T.toLinearMap x := rfl

private def cosetSlice {V : PresymplecticSpace.{u}} {W_sp : PresymplecticSpace.{v}}
    (T : SympHom V W_sp) (hT : Function.Injective T.toLinearMap) (Ψ : WeylHilbert W_sp)
    (q : W_sp.carrier ⧸ T.toLinearMap.range.toAddSubgroup) : WeylHilbert V :=
  ⟨fun x => weylPhase W_sp (Quotient.out q) (T.toLinearMap x) * Ψ (cosetEquiv T hT (q, x)), by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by rw [h2]; norm_num
    have hsumΨ : Summable (fun y : W_sp.carrier => ‖Ψ y‖ ^ 2) := by
      have hm := lp.memℓp Ψ
      rw [memℓp_gen_iff hpos] at hm
      simpa only [h2, Real.rpow_two] using hm
    have hsumProd : Summable (fun p :
        (W_sp.carrier ⧸ T.toLinearMap.range.toAddSubgroup) × V.carrier =>
        ‖Ψ (cosetEquiv T hT p)‖ ^ 2) :=
      (cosetEquiv T hT).summable_iff.2 hsumΨ
    rw [memℓp_gen_iff hpos]
    have hq : Summable (fun x : V.carrier => ‖Ψ (cosetEquiv T hT (q, x))‖ ^ 2) :=
      hsumProd.comp_injective (show Function.Injective (fun x : V.carrier => (q, x)) from
        fun _ _ h => (Prod.mk.inj h).2)
    refine hq.congr fun x => ?_
    simp only [h2, Real.rpow_two, norm_mul_weylPhase]⟩

private theorem cosetSlice_apply {V : PresymplecticSpace.{u}} {W_sp : PresymplecticSpace.{v}}
    (T : SympHom V W_sp) (hT : Function.Injective T.toLinearMap) (Ψ : WeylHilbert W_sp)
    (q : W_sp.carrier ⧸ T.toLinearMap.range.toAddSubgroup) (x : V.carrier) :
    cosetSlice T hT Ψ q x =
      weylPhase W_sp (Quotient.out q) (T.toLinearMap x) * Ψ (cosetEquiv T hT (q, x)) := rfl

private theorem cosetSlice_intertwine {V : PresymplecticSpace.{u}}
    {W_sp : PresymplecticSpace.{v}} (T : SympHom V W_sp)
    (hT : Function.Injective T.toLinearMap) (Ψ : WeylHilbert W_sp) (b : WeylAlg V)
    (q : W_sp.carrier ⧸ T.toLinearMap.range.toAddSubgroup) (x : V.carrier) :
    regRep W_sp (WeylAlg.map T b) Ψ (cosetEquiv T hT (q, x)) =
      weylPhase W_sp (T.toLinearMap x) (Quotient.out q) *
        regRep V b (cosetSlice T hT Ψ q) x := by
  induction b using WeylAlg.induction_linear with
  | h0 => simp
  | hadd b₁ b₂ h₁ h₂ =>
    simp only [map_add, _root_.add_apply, h₁, h₂]
    ring
  | hW s c =>
    simp only [map_smul, map_W, regRep_W, _root_.smul_apply, smul_eq_mul, weylUnitary_apply,
      cosetSlice_apply, cosetEquiv_apply]
    have harg : Quotient.out q + T.toLinearMap x - T.toLinearMap s =
        Quotient.out q + T.toLinearMap (x - s) := by
      rw [map_sub, add_sub_assoc]
    rw [harg]
    have hph : weylPhase W_sp (T.toLinearMap s) (Quotient.out q + T.toLinearMap x) =
        weylPhase W_sp (T.toLinearMap x) (Quotient.out q) * weylPhase V s x *
          weylPhase W_sp (Quotient.out q) (T.toLinearMap (x - s)) := by
      rw [← weylPhase_map T s x]
      unfold weylPhase
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [map_add, map_sub]
      rw [W_sp.skew (Quotient.out q) (T.toLinearMap x),
        W_sp.skew (Quotient.out q) (T.toLinearMap s)]
      push_cast
      ring
    rw [hph]
    ring

private theorem norm_regRep_map_le {V : PresymplecticSpace.{u}}
    {W_sp : PresymplecticSpace.{v}} (T : SympHom V W_sp)
    (hT : Function.Injective T.toLinearMap) (a : WeylAlg V) :
    ‖regRep W_sp (WeylAlg.map T a)‖ ≤ ‖regRep V a‖ := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by rw [h2]; norm_num
  have hnormV : ∀ φ : WeylHilbert V, ‖φ‖ ^ 2 = ∑' x, ‖φ x‖ ^ 2 := fun φ => by
    simpa only [h2, Real.rpow_two] using lp.norm_rpow_eq_tsum hpos φ
  have hnormW : ∀ φ : WeylHilbert W_sp, ‖φ‖ ^ 2 = ∑' y, ‖φ y‖ ^ 2 := fun φ => by
    simpa only [h2, Real.rpow_two] using lp.norm_rpow_eq_tsum hpos φ
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun Ψ => ?_
  have hsumΨ : Summable (fun y : W_sp.carrier => ‖Ψ y‖ ^ 2) := by
    have hm := lp.memℓp Ψ
    rw [memℓp_gen_iff hpos] at hm
    simpa only [h2, Real.rpow_two] using hm
  have hsumProd := (cosetEquiv T hT).summable_iff.2 hsumΨ
  have hslice_norm_sq : ∀ q, ‖cosetSlice T hT Ψ q‖ ^ 2 =
      ∑' x : V.carrier, ‖Ψ (cosetEquiv T hT (q, x))‖ ^ 2 := fun q => by
    rw [hnormV]
    congr 1; ext x
    rw [cosetSlice_apply, norm_mul_weylPhase]
  have hsumRes : Summable (fun y : W_sp.carrier => ‖regRep W_sp (WeylAlg.map T a) Ψ y‖ ^ 2) := by
    have hm := lp.memℓp (regRep W_sp (WeylAlg.map T a) Ψ)
    rw [memℓp_gen_iff hpos] at hm
    simpa only [h2, Real.rpow_two] using hm
  have hsumResProd := (cosetEquiv T hT).summable_iff.2 hsumRes
  have hsumSlice : Summable (fun q => ‖cosetSlice T hT Ψ q‖ ^ 2) :=
    ((summable_prod_of_nonneg (f := fun p => ‖Ψ (cosetEquiv T hT p)‖ ^ 2)
      (fun _ => sq_nonneg _)).1 hsumProd).2.congr fun q => (hslice_norm_sq q).symm
  have hterm : ∀ q, ‖regRep V a (cosetSlice T hT Ψ q)‖ ^ 2 ≤
      ‖regRep V a‖ ^ 2 * ‖cosetSlice T hT Ψ q‖ ^ 2 := fun q => by
    calc
      ‖regRep V a (cosetSlice T hT Ψ q)‖ ^ 2
          ≤ (‖regRep V a‖ * ‖cosetSlice T hT Ψ q‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _) 2
      _ = ‖regRep V a‖ ^ 2 * ‖cosetSlice T hT Ψ q‖ ^ 2 := mul_pow _ _ 2
  have hsq_le : ‖regRep W_sp (WeylAlg.map T a) Ψ‖ ^ 2 ≤ (‖regRep V a‖ * ‖Ψ‖) ^ 2 := by
    calc
      ‖regRep W_sp (WeylAlg.map T a) Ψ‖ ^ 2
          = ∑' y, ‖regRep W_sp (WeylAlg.map T a) Ψ y‖ ^ 2 := hnormW _
      _ = ∑' p, ‖regRep W_sp (WeylAlg.map T a) Ψ (cosetEquiv T hT p)‖ ^ 2 :=
            ((cosetEquiv T hT).tsum_eq _).symm
      _ = ∑' q, ∑' x, ‖regRep W_sp (WeylAlg.map T a) Ψ (cosetEquiv T hT (q, x))‖ ^ 2 :=
            hsumResProd.tsum_prod
      _ = ∑' q, ‖regRep V a (cosetSlice T hT Ψ q)‖ ^ 2 := by
            congr 1; ext q
            rw [hnormV]
            congr 1; ext x
            rw [cosetSlice_intertwine T hT Ψ a q x, norm_mul_weylPhase]
      _ ≤ ∑' q, (‖regRep V a‖ ^ 2 * ‖cosetSlice T hT Ψ q‖ ^ 2) :=
            Summable.tsum_le_tsum hterm
              ((hsumSlice.mul_left _).of_nonneg_of_le (fun _ => sq_nonneg _) hterm)
              (hsumSlice.mul_left _)
      _ = ‖regRep V a‖ ^ 2 * ∑' q, ‖cosetSlice T hT Ψ q‖ ^ 2 := tsum_mul_left
      _ = ‖regRep V a‖ ^ 2 * ∑' q, ∑' x, ‖Ψ (cosetEquiv T hT (q, x))‖ ^ 2 := by
            congr 1; congr 1; ext q; exact hslice_norm_sq q
      _ = ‖regRep V a‖ ^ 2 * ∑' p, ‖Ψ (cosetEquiv T hT p)‖ ^ 2 := by
            congr 1; exact (hsumProd.tsum_prod).symm
      _ = ‖regRep V a‖ ^ 2 * ∑' y, ‖Ψ y‖ ^ 2 := by
            congr 1; exact (cosetEquiv T hT).tsum_eq (fun y => ‖Ψ y‖ ^ 2)
      _ = ‖regRep V a‖ ^ 2 * ‖Ψ‖ ^ 2 := by rw [← hnormW]
      _ = (‖regRep V a‖ * ‖Ψ‖) ^ 2 := by ring
  nlinarith [norm_nonneg (regRep W_sp (WeylAlg.map T a) Ψ),
    mul_nonneg (norm_nonneg (regRep V a)) (norm_nonneg Ψ)]

theorem norm_regRep_map_eq {V : PresymplecticSpace.{u}} {W_sp : PresymplecticSpace.{v}}
    (T : SympHom V W_sp) (hT : Function.Injective T.toLinearMap) (a : WeylAlg V) :
    ‖regRep W_sp (WeylAlg.map T a)‖ = ‖regRep V a‖ :=
  le_antisymm (norm_regRep_map_le T hT a) (norm_regRep_le_map T hT a)

private def inclPre (V : PresymplecticSpace.{u}) : preCStar V →L[ℂ] alg V where
  toLinearMap :=
    (StarSubalgebra.inclusion (StarSubalgebra.le_topologicalClosure (preCStar V))).toLinearMap
  cont := continuous_subtypeVal.subtype_mk _

private theorem denseRange_inclPre (V : PresymplecticSpace.{u}) : DenseRange (inclPre V) := by
  intro x
  have hx : (x : WeylHilbert V →L[ℂ] WeylHilbert V) ∈
      closure (preCStar V : Set (WeylHilbert V →L[ℂ] WeylHilbert V)) := x.property
  rw [Metric.mem_closure_iff] at hx ⊢
  intro ε hε
  obtain ⟨y, hy, hdist⟩ := hx ε hε
  exact ⟨inclPre V ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩, hdist⟩

private theorem isUniformInducing_inclPre (V : PresymplecticSpace.{u}) :
    IsUniformInducing (inclPre V) :=
  Isometry.isUniformInducing fun _ _ => rfl

private def regRepEquiv (V : PresymplecticSpace.{u}) : WeylAlg V ≃⋆ₐ[ℂ] preCStar V :=
  StarAlgEquiv.ofBijective (regRep V).rangeRestrict
    ⟨fun _ _ h => regRep_injective V (congrArg Subtype.val h),
     fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩

private theorem regRepEquiv_apply (V : PresymplecticSpace.{u}) (a : WeylAlg V) :
    (regRepEquiv V a : WeylHilbert V →L[ℂ] WeylHilbert V) = regRep V a := rfl

private def mapPreHom {V : PresymplecticSpace.{u}} {W_sp : PresymplecticSpace.{v}}
    (T : SympHom V W_sp) : preCStar V →⋆ₐ[ℂ] alg W_sp :=
  (StarSubalgebra.inclusion (StarSubalgebra.le_topologicalClosure (preCStar W_sp))).comp
    (((regRep W_sp).rangeRestrict.comp (WeylAlg.map T)).comp (regRepEquiv V).symm.toStarAlgHom)

private theorem mapPreHom_regRep {V : PresymplecticSpace.{u}} {W_sp : PresymplecticSpace.{v}}
    (T : SympHom V W_sp) (a : WeylAlg V) :
    (mapPreHom T (regRepEquiv V a) : WeylHilbert W_sp →L[ℂ] WeylHilbert W_sp) =
      regRep W_sp (WeylAlg.map T a) := by
  change (regRep W_sp (WeylAlg.map T ((regRepEquiv V).symm (regRepEquiv V a)))) = _
  rw [StarAlgEquiv.symm_apply_apply]

private def mapPreCLM {V : PresymplecticSpace.{u}} {W_sp : PresymplecticSpace.{v}}
    (T : SympHom V W_sp) (hT : Function.Injective T.toLinearMap) :
    preCStar V →L[ℂ] alg W_sp :=
  LinearMap.mkContinuous (mapPreHom T).toLinearMap 1 fun x => by
    obtain ⟨a, ha⟩ := (regRepEquiv V).surjective x
    subst ha
    rw [one_mul]
    change ‖(mapPreHom T (regRepEquiv V a) : WeylHilbert W_sp →L[ℂ] WeylHilbert W_sp)‖ ≤
      ‖(regRepEquiv V a : WeylHilbert V →L[ℂ] WeylHilbert V)‖
    rw [mapPreHom_regRep, regRepEquiv_apply]
    exact (norm_regRep_map_eq T hT a).le

private def mapCLM {V : PresymplecticSpace.{u}} {W_sp : PresymplecticSpace.{v}}
    (T : SympHom V W_sp) (hT : Function.Injective T.toLinearMap) :
    alg V →L[ℂ] alg W_sp :=
  ContinuousLinearMap.extend (mapPreCLM T hT) (inclPre V)

private theorem mapCLM_incl {V : PresymplecticSpace.{u}} {W_sp : PresymplecticSpace.{v}}
    (T : SympHom V W_sp) (hT : Function.Injective T.toLinearMap) (x : preCStar V) :
    mapCLM T hT (inclPre V x) = mapPreHom T x :=
  ContinuousLinearMap.extend_eq (mapPreCLM T hT) (denseRange_inclPre V)
    (isUniformInducing_inclPre V) x

def map {V : PresymplecticSpace.{u}} {W_sp : PresymplecticSpace.{v}}
    (T : SympHom V W_sp) (hT : Function.Injective T.toLinearMap) :
    alg V →⋆ₐ[ℂ] alg W_sp where
  toFun := mapCLM T hT
  map_one' := by
    have h1 : (1 : alg V) = inclPre V 1 := rfl
    rw [h1, mapCLM_incl, map_one]
  map_zero' := map_zero (mapCLM T hT)
  map_add' := map_add (mapCLM T hT)
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul]
    congr 1
    have h1 : (1 : alg V) = inclPre V 1 := rfl
    rw [h1, mapCLM_incl, map_one]
  map_mul' := by
    let F := mapCLM T hT
    intro x y
    refine (denseRange_inclPre V).induction_on x
      (isClosed_eq (F.continuous.comp (continuous_id.mul continuous_const))
        (F.continuous.mul continuous_const)) fun x₀ => ?_
    refine (denseRange_inclPre V).induction_on y
      (isClosed_eq (F.continuous.comp (continuous_const.mul continuous_id))
        (continuous_const.mul F.continuous)) fun y₀ => ?_
    have hmul : inclPre V x₀ * inclPre V y₀ = inclPre V (x₀ * y₀) := rfl
    change F (inclPre V x₀ * inclPre V y₀) = F (inclPre V x₀) * F (inclPre V y₀)
    rw [hmul, mapCLM_incl, mapCLM_incl, mapCLM_incl, map_mul]
  map_star' := by
    let F := mapCLM T hT
    intro x
    refine (denseRange_inclPre V).induction_on x
      (isClosed_eq (F.continuous.comp continuous_star) (continuous_star.comp F.continuous))
      fun x₀ => ?_
    have hst : star (inclPre V x₀) = inclPre V (star x₀) := rfl
    change F (star (inclPre V x₀)) = star (F (inclPre V x₀))
    rw [hst, mapCLM_incl, mapCLM_incl, map_star]

theorem map_continuous {V : PresymplecticSpace.{u}} {W_sp : PresymplecticSpace.{v}}
    (T : SympHom V W_sp) (hT : Function.Injective T.toLinearMap) :
    Continuous (map T hT) :=
  (mapCLM T hT).continuous

theorem map_incl {V : PresymplecticSpace.{u}} {W_sp : PresymplecticSpace.{v}}
    (T : SympHom V W_sp) (hT : Function.Injective T.toLinearMap) (x : preCStar V) :
    map T hT (inclPre V x) = mapPreHom T x :=
  mapCLM_incl T hT x

theorem map_regRep {V : PresymplecticSpace.{u}} {W_sp : PresymplecticSpace.{v}}
    (T : SympHom V W_sp) (hT : Function.Injective T.toLinearMap) (a : WeylAlg V) :
    (map T hT (inclPre V (regRepEquiv V a)) : WeylHilbert W_sp →L[ℂ] WeylHilbert W_sp) =
      regRep W_sp (WeylAlg.map T a) := by
  rw [map_incl, mapPreHom_regRep]

@[scoped simp] theorem map_weylOp {V : PresymplecticSpace.{u}} {W_sp : PresymplecticSpace.{v}}
    (T : SympHom V W_sp) (hT : Function.Injective T.toLinearMap) (s : V.carrier) :
    map T hT (weylOp V s) = weylOp W_sp (T.toLinearMap s) := by
  apply Subtype.ext
  have h1 : weylOp V s = inclPre V (regRepEquiv V (W V s)) :=
    Subtype.ext (regRep_W V s).symm
  rw [h1, map_regRep, map_W, regRep_W]
  rfl

theorem map_norm {V : PresymplecticSpace.{u}} {W_sp : PresymplecticSpace.{v}}
    (T : SympHom V W_sp) (hT : Function.Injective T.toLinearMap) (x : alg V) :
    ‖map T hT x‖ = ‖x‖ := by
  refine (denseRange_inclPre V).induction_on x
    (isClosed_eq (continuous_norm.comp (map_continuous T hT)) continuous_norm) fun x₀ => ?_
  obtain ⟨a, ha⟩ := (regRepEquiv V).surjective x₀
  subst ha
  change ‖(map T hT (inclPre V (regRepEquiv V a)) : WeylHilbert W_sp →L[ℂ] WeylHilbert W_sp)‖ =
    ‖(inclPre V (regRepEquiv V a) : WeylHilbert V →L[ℂ] WeylHilbert V)‖
  rw [map_regRep]
  exact norm_regRep_map_eq T hT a

theorem map_isometry {V : PresymplecticSpace.{u}} {W_sp : PresymplecticSpace.{v}}
    (T : SympHom V W_sp) (hT : Function.Injective T.toLinearMap) :
    Isometry (map T hT) :=
  AddMonoidHomClass.isometry_of_norm (mapCLM T hT) (map_norm T hT)

theorem map_isometry_same_univ {V W_sp : PresymplecticSpace.{u}}
    (T : SympHom V W_sp) (hT : Function.Injective T.toLinearMap) :
    Isometry (map T hT) :=
  map_isometry T hT

theorem map_injective {V : PresymplecticSpace.{u}} {W_sp : PresymplecticSpace.{v}}
    (T : SympHom V W_sp) (hT : Function.Injective T.toLinearMap) :
    Function.Injective (map T hT) :=
  (map_isometry T hT).injective

theorem map_id (V : PresymplecticSpace.{u}) (x : alg V) :
    map (SympHom.id V) Function.injective_id x = x := by
  refine (denseRange_inclPre V).induction_on x
    (isClosed_eq (map_continuous _ _) continuous_id) fun x₀ => ?_
  obtain ⟨a, ha⟩ := (regRepEquiv V).surjective x₀
  subst ha
  apply Subtype.ext
  change (map (SympHom.id V) Function.injective_id (inclPre V (regRepEquiv V a)) :
      WeylHilbert V →L[ℂ] WeylHilbert V) = regRep V a
  rw [map_regRep (SympHom.id V) Function.injective_id a, WeylAlg.map_id]

theorem map_comp {U : PresymplecticSpace.{u}} {V : PresymplecticSpace.{v}}
    {W_sp : PresymplecticSpace.{w}}
    (g : SympHom V W_sp) (hg : Function.Injective g.toLinearMap)
    (f : SympHom U V) (hf : Function.Injective f.toLinearMap) (x : alg U) :
    map (g.comp f) (hg.comp hf) x = map g hg (map f hf x) := by
  refine (denseRange_inclPre U).induction_on x
    (isClosed_eq (map_continuous _ _) ((map_continuous _ _).comp (map_continuous _ _)))
    fun x₀ => ?_
  obtain ⟨a, ha⟩ := (regRepEquiv U).surjective x₀
  subst ha
  apply Subtype.ext
  have h1 : map f hf (inclPre U (regRepEquiv U a)) =
      inclPre V (regRepEquiv V (WeylAlg.map f a)) :=
    Subtype.ext (map_regRep f hf a)
  change (map (g.comp f) (hg.comp hf) (inclPre U (regRepEquiv U a)) :
      WeylHilbert W_sp →L[ℂ] WeylHilbert W_sp) =
    (map g hg (map f hf (inclPre U (regRepEquiv U a))) :
      WeylHilbert W_sp →L[ℂ] WeylHilbert W_sp)
  rw [map_regRep (g.comp f) (hg.comp hf) a, h1, map_regRep g hg, WeylAlg.map_comp]

theorem commute_of_sympOrthogonal {V₁ : PresymplecticSpace.{u}}
    {V₂ : PresymplecticSpace.{v}} {W_sp : PresymplecticSpace.{w}}
    (T₁ : SympHom V₁ W_sp) (hT₁ : Function.Injective T₁.toLinearMap)
    (T₂ : SympHom V₂ W_sp) (hT₂ : Function.Injective T₂.toLinearMap)
    (horth : ∀ x₁ x₂, W_sp.form (T₁.toLinearMap x₁) (T₂.toLinearMap x₂) = 0)
    (a₁ : alg V₁) (a₂ : alg V₂) :
    Commute (map T₁ hT₁ a₁) (map T₂ hT₂ a₂) := by
  refine (denseRange_inclPre V₁).induction_on a₁
    (isClosed_eq
      ((map_continuous T₁ hT₁).mul continuous_const)
      (continuous_const.mul (map_continuous T₁ hT₁))) fun x₁ => ?_
  refine (denseRange_inclPre V₂).induction_on a₂
    (isClosed_eq
      (continuous_const.mul (map_continuous T₂ hT₂))
      ((map_continuous T₂ hT₂).mul continuous_const)) fun x₂ => ?_
  obtain ⟨b₁, rfl⟩ := (regRepEquiv V₁).surjective x₁
  obtain ⟨b₂, rfl⟩ := (regRepEquiv V₂).surjective x₂
  apply Subtype.ext
  change (map T₁ hT₁ (inclPre V₁ (regRepEquiv V₁ b₁)) : WeylHilbert W_sp →L[ℂ] WeylHilbert W_sp) *
      (map T₂ hT₂ (inclPre V₂ (regRepEquiv V₂ b₂)) : WeylHilbert W_sp →L[ℂ] WeylHilbert W_sp) =
    (map T₂ hT₂ (inclPre V₂ (regRepEquiv V₂ b₂)) : WeylHilbert W_sp →L[ℂ] WeylHilbert W_sp) *
      (map T₁ hT₁ (inclPre V₁ (regRepEquiv V₁ b₁)) : WeylHilbert W_sp →L[ℂ] WeylHilbert W_sp)
  rw [map_regRep, map_regRep, ← map_mul, ← map_mul,
    (WeylAlg.commute_of_sympOrthogonal T₁ T₂ horth b₁ b₂).eq]

def equiv {V : PresymplecticSpace.{u}} {W_sp : PresymplecticSpace.{v}}
    (e : SympEquiv V W_sp) : alg V ≃⋆ₐ[ℂ] alg W_sp :=
  StarAlgEquiv.ofStarAlgHom
    (map e.toSympHom e.left_inv.injective)
    (map e.symm.toSympHom e.symm.left_inv.injective)
    (StarAlgHom.ext fun x => by
      simp only [StarAlgHom.comp_apply, StarAlgHom.coe_id, id_eq, ← map_comp]
      have h : e.symm.toSympHom.comp e.toSympHom = SympHom.id V := by
        ext v
        exact e.left_inv v
      have hheq : ∀ (T : SympHom V V) (hT : Function.Injective T.toLinearMap),
          T = SympHom.id V → map T hT x = x := by
        rintro _ _ rfl
        exact map_id V x
      exact hheq _ _ h)
    (StarAlgHom.ext fun y => by
      simp only [StarAlgHom.comp_apply, StarAlgHom.coe_id, id_eq, ← map_comp]
      have h : e.toSympHom.comp e.symm.toSympHom = SympHom.id W_sp := by
        ext w
        exact e.right_inv w
      have hheq : ∀ (T : SympHom W_sp W_sp) (hT : Function.Injective T.toLinearMap),
          T = SympHom.id W_sp → map T hT y = y := by
        rintro _ _ rfl
        exact map_id W_sp y
      exact hheq _ _ h)

theorem map_surjective_of_sympEquiv {V : PresymplecticSpace.{u}} {W_sp : PresymplecticSpace.{v}}
    (e : SympEquiv V W_sp) :
    Function.Surjective (map e.toSympHom e.left_inv.injective) :=
  (equiv e).surjective

end WeylCStar

end PhysProof.LCQFT.FreeScalar

assert_no_sorry PhysProof.LCQFT.FreeScalar.WeylAlg.W_commute_iff
assert_no_sorry PhysProof.LCQFT.FreeScalar.WeylAlg.noncommutative_of_form_ne_zero
assert_no_sorry PhysProof.LCQFT.FreeScalar.WeylAlg.commute_of_sympOrthogonal
assert_no_sorry PhysProof.LCQFT.FreeScalar.WeylCStar.norm_regRep_map_eq
assert_no_sorry PhysProof.LCQFT.FreeScalar.WeylCStar.map_isometry
assert_no_sorry PhysProof.LCQFT.FreeScalar.WeylCStar.map_isometry_same_univ
assert_no_sorry PhysProof.LCQFT.FreeScalar.WeylCStar.commute_of_sympOrthogonal
assert_no_sorry PhysProof.LCQFT.FreeScalar.WeylCStar.equiv
assert_pure_kernel PhysProof.LCQFT.FreeScalar.SympHom.injective_of_nondegenerate
assert_pure_kernel PhysProof.LCQFT.FreeScalar.WeylAlg.W_mul_W
assert_pure_kernel PhysProof.LCQFT.FreeScalar.WeylAlg.W_comm_phase
assert_pure_kernel PhysProof.LCQFT.FreeScalar.WeylAlg.W_commute_iff
assert_pure_kernel PhysProof.LCQFT.FreeScalar.WeylAlg.noncommutative_of_form_ne_zero
assert_pure_kernel PhysProof.LCQFT.FreeScalar.WeylAlg.map_injective
assert_pure_kernel PhysProof.LCQFT.FreeScalar.WeylAlg.commute_of_sympOrthogonal
assert_pure_kernel PhysProof.LCQFT.FreeScalar.WeylCStar.regRep_injective
assert_pure_kernel PhysProof.LCQFT.FreeScalar.WeylCStar.weylOp_mul
assert_pure_kernel PhysProof.LCQFT.FreeScalar.WeylCStar.weylOp_commute_iff
assert_pure_kernel PhysProof.LCQFT.FreeScalar.WeylCStar.noncommutative_of_form_ne_zero
assert_pure_kernel PhysProof.LCQFT.FreeScalar.WeylCStar.norm_regRep_map_eq
assert_pure_kernel PhysProof.LCQFT.FreeScalar.WeylCStar.map_isometry
assert_pure_kernel PhysProof.LCQFT.FreeScalar.WeylCStar.map_isometry_same_univ
assert_pure_kernel PhysProof.LCQFT.FreeScalar.WeylCStar.map_injective
assert_pure_kernel PhysProof.LCQFT.FreeScalar.WeylCStar.map_id
assert_pure_kernel PhysProof.LCQFT.FreeScalar.WeylCStar.map_comp
assert_pure_kernel PhysProof.LCQFT.FreeScalar.WeylCStar.commute_of_sympOrthogonal
assert_pure_kernel PhysProof.LCQFT.FreeScalar.WeylCStar.equiv
