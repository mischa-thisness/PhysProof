import PhysProof.Algebra.LieGroup.SpecialUnitaryAdjoint
import PhysProof.Algebra.LieGroup.SpecialUnitaryRealKilling
import PhysProof.Util.AssertPureKernel

/-! Special Unitary Adjoint Killing — Establishes that for `g` in the in-house special unitary group `SpecialUnitaryGroup n` and Mathlib's real Lie subalgebra `suLie n` of `Matrix (Fin n) (Fin n) ℂ`. -/

noncomputable section
namespace PhysProof.SpecialUnitaryAdjointKilling

open Matrix LieAlgebra
open PhysProof.SpecialUnitaryRealKilling (suLie mem_suLie_iff toLieAlg killingForm_suLie_eq_inHouse)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

def ofLieAlg (X : SpecialUnitaryGroup.LieAlg n) : suLie n := ⟨X.val, X.prop⟩

@[simp] theorem ofLieAlg_val (X : SpecialUnitaryGroup.LieAlg n) :
    ((ofLieAlg X : suLie n) : Matrix (Fin n) (Fin n) ℂ) = X.val := rfl

@[simp] theorem toLieAlg_val (X : suLie n) :
    (toLieAlg X).val = (X : Matrix (Fin n) (Fin n) ℂ) := rfl

theorem toLieAlg_ofLieAlg (X : SpecialUnitaryGroup.LieAlg n) : toLieAlg (ofLieAlg X) = X := rfl

theorem ofLieAlg_toLieAlg (X : suLie n) : ofLieAlg (toLieAlg X) = X := rfl

theorem lie_val (X Y : suLie n) :
    ((⁅X, Y⁆ : suLie n) : Matrix (Fin n) (Fin n) ℂ) =
      (X : Matrix (Fin n) (Fin n) ℂ) * Y - (Y : Matrix (Fin n) (Fin n) ℂ) * X := by
  rw [LieSubalgebra.coe_bracket, Ring.lie_def]

theorem ad_eq_lieAlgebra_ad (X Y : suLie n) :
    toLieAlg (LieAlgebra.ad ℝ (suLie n) X Y) =
      SpecialUnitaryAdjoint.ad (toLieAlg X) (toLieAlg Y) := by
  apply Subtype.ext
  rw [LieAlgebra.ad_apply, toLieAlg_val, lie_val, SpecialUnitaryAdjoint.ad_val, toLieAlg_val,
    toLieAlg_val]

theorem inHouse_killingForm_eq_trace_ad (X Y : suLie n) :
    SpecialUnitaryGroup.killingForm n (toLieAlg X) (toLieAlg Y) =
      LinearMap.trace ℝ (suLie n) (LieAlgebra.ad ℝ (suLie n) X ∘ₗ LieAlgebra.ad ℝ (suLie n) Y) := by
  rw [← killingForm_suLie_eq_inHouse, killingForm_apply_apply]

theorem ofLieAlg_ad (X : SpecialUnitaryGroup.LieAlg n) (Y : suLie n) :
    ofLieAlg (SpecialUnitaryAdjoint.ad X (toLieAlg Y)) =
      LieAlgebra.ad ℝ (suLie n) (ofLieAlg X) Y :=
  (congrArg ofLieAlg (ad_eq_lieAlgebra_ad (ofLieAlg X) Y)).symm

def adInHouseLinear (X : SpecialUnitaryGroup.LieAlg n) : suLie n →ₗ[ℝ] suLie n where
  toFun Y := ofLieAlg (SpecialUnitaryAdjoint.ad X (toLieAlg Y))
  map_add' Y Z := by simp only [ofLieAlg_ad, map_add]
  map_smul' r Y := by simp only [ofLieAlg_ad, map_smul, RingHom.id_apply]

@[simp] theorem adInHouseLinear_apply (X : SpecialUnitaryGroup.LieAlg n) (Y : suLie n) :
    adInHouseLinear X Y = ofLieAlg (SpecialUnitaryAdjoint.ad X (toLieAlg Y)) := rfl

theorem adInHouseLinear_eq (X : SpecialUnitaryGroup.LieAlg n) :
    adInHouseLinear X = LieAlgebra.ad ℝ (suLie n) (ofLieAlg X) :=
  LinearMap.ext (ofLieAlg_ad X)

theorem inHouse_killingForm_eq_trace_adInHouse (X Y : SpecialUnitaryGroup.LieAlg n) :
    SpecialUnitaryGroup.killingForm n X Y =
      LinearMap.trace ℝ (suLie n) (adInHouseLinear X ∘ₗ adInHouseLinear Y) := by
  rw [adInHouseLinear_eq, adInHouseLinear_eq, ← killingForm_apply_apply]
  exact (killingForm_suLie_eq_inHouse (ofLieAlg X) (ofLieAlg Y)).symm

def adSuLinear (g : SpecialUnitaryGroup n) : suLie n →ₗ[ℝ] suLie n where
  toFun X := ⟨g.val * X.1 * g.valᴴ, SpecialUnitaryAdjoint.Ad_mem g X.2⟩
  map_add' X Y := Subtype.ext (by
    change g.val * (X.1 + Y.1) * g.valᴴ = g.val * X.1 * g.valᴴ + g.val * Y.1 * g.valᴴ
    rw [Matrix.mul_add, Matrix.add_mul])
  map_smul' r X := Subtype.ext (by
    change g.val * (r • X.1) * g.valᴴ = r • (g.val * X.1 * g.valᴴ)
    rw [Matrix.mul_smul, Matrix.smul_mul])

@[simp] theorem adSuLinear_val (g : SpecialUnitaryGroup n) (X : suLie n) :
    ((adSuLinear g X : suLie n) : Matrix (Fin n) (Fin n) ℂ) = g.val * X.1 * g.valᴴ := rfl

theorem adSuLinear_lie (g : SpecialUnitaryGroup n) (X Y : suLie n) :
    adSuLinear g ⁅X, Y⁆ = ⁅adSuLinear g X, adSuLinear g Y⁆ := by
  apply Subtype.ext
  rw [adSuLinear_val, lie_val, lie_val, adSuLinear_val, adSuLinear_val]
  exact congrArg Subtype.val (SpecialUnitaryAdjoint.Ad_bracket g (toLieAlg X) (toLieAlg Y))

theorem adSuLinear_inv_apply (g : SpecialUnitaryGroup n) (X : suLie n) :
    adSuLinear g⁻¹ (adSuLinear g X) = X :=
  congrArg ofLieAlg (SpecialUnitaryAdjoint.Ad_inv_Ad g (toLieAlg X))

theorem adSuLinear_apply_inv (g : SpecialUnitaryGroup n) (X : suLie n) :
    adSuLinear g (adSuLinear g⁻¹ X) = X :=
  congrArg ofLieAlg (SpecialUnitaryAdjoint.Ad_Ad_inv g (toLieAlg X))

def adSuLie (g : SpecialUnitaryGroup n) : suLie n ≃ₗ⁅ℝ⁆ suLie n :=
  { adSuLinear g with
    map_lie' := fun {X Y} => adSuLinear_lie g X Y
    invFun := adSuLinear g⁻¹
    left_inv := adSuLinear_inv_apply g
    right_inv := adSuLinear_apply_inv g }

@[simp] theorem adSuLie_apply_val (g : SpecialUnitaryGroup n) (X : suLie n) :
    ((adSuLie g X : suLie n) : Matrix (Fin n) (Fin n) ℂ) = g.val * X.1 * g.valᴴ := rfl

theorem adSuLie_toLieAlg (g : SpecialUnitaryGroup n) (X : suLie n) :
    toLieAlg (adSuLie g X) = SpecialUnitaryAdjoint.Ad g (toLieAlg X) := rfl

theorem adSuLie_ofLieAlg (g : SpecialUnitaryGroup n) (X : SpecialUnitaryGroup.LieAlg n) :
    adSuLie g (ofLieAlg X) = ofLieAlg (SpecialUnitaryAdjoint.Ad g X) := rfl

theorem adSuLie_symm (g : SpecialUnitaryGroup n) : (adSuLie g).symm = adSuLie g⁻¹ :=
  LieEquiv.ext fun _ => rfl

theorem adSuLie_one : adSuLie (1 : SpecialUnitaryGroup n) = 1 :=
  LieEquiv.ext fun X => congrArg ofLieAlg (SpecialUnitaryAdjoint.Ad_one (toLieAlg X))

theorem adSuLie_mul (g h : SpecialUnitaryGroup n) :
    adSuLie (g * h) = (adSuLie h).trans (adSuLie g) :=
  LieEquiv.ext fun X => congrArg ofLieAlg (SpecialUnitaryAdjoint.Ad_mul g h (toLieAlg X))

theorem adSuLie_mul_apply (g h : SpecialUnitaryGroup n) (X : suLie n) :
    adSuLie (g * h) X = adSuLie g (adSuLie h X) := by
  rw [adSuLie_mul, LieEquiv.trans_apply]

theorem killingForm_adSuLie (g : SpecialUnitaryGroup n) (X Y : suLie n) :
    killingForm ℝ (suLie n) (adSuLie g X) (adSuLie g Y) = killingForm ℝ (suLie n) X Y :=
  killingForm_of_equiv_apply (adSuLie g) X Y

theorem killingForm_adSuLinear_via_inHouse (g : SpecialUnitaryGroup n) (X Y : suLie n) :
    killingForm ℝ (suLie n) (adSuLinear g X) (adSuLinear g Y) = killingForm ℝ (suLie n) X Y := by
  rw [killingForm_suLie_eq_inHouse, killingForm_suLie_eq_inHouse]
  exact SpecialUnitaryAdjoint.killingForm_Ad g (toLieAlg X) (toLieAlg Y)

theorem killingForm_adSuLie_via_inHouse (g : SpecialUnitaryGroup n) (X Y : suLie n) :
    killingForm ℝ (suLie n) (adSuLie g X) (adSuLie g Y) = killingForm ℝ (suLie n) X Y :=
  killingForm_adSuLinear_via_inHouse g X Y

theorem scaled_traceForm_Ad (c : ℝ) (g : SpecialUnitaryGroup n)
    (X Y : SpecialUnitaryGroup.LieAlg n) :
    c * ((SpecialUnitaryAdjoint.Ad g X).val * (SpecialUnitaryAdjoint.Ad g Y).val).trace.re =
      c * (X.val * Y.val).trace.re := by
  rw [SpecialUnitaryAdjoint.Ad_val, SpecialUnitaryAdjoint.Ad_val,
    SpecialUnitaryAdjoint.conj_mul_conj, SpecialUnitaryAdjoint.trace_conj]

theorem lieAlgebra_ad_adSuLie (g : SpecialUnitaryGroup n) (X Y : suLie n) :
    LieAlgebra.ad ℝ (suLie n) (adSuLie g X) Y =
      adSuLie g (LieAlgebra.ad ℝ (suLie n) X (adSuLie g⁻¹ Y)) := by
  rw [LieAlgebra.ad_apply, LieAlgebra.ad_apply, LieEquiv.map_lie, ← adSuLie_symm,
    LieEquiv.apply_symm_apply]

section LieAut

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

def lieAutSubgroup : Subgroup (L ≃ₗ[R] L) where
  carrier := {e | ∀ x y : L, e ⁅x, y⁆ = ⁅e x, e y⁆}
  one_mem' _ _ := rfl
  mul_mem' {e f} he hf x y := by
    rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, LinearEquiv.mul_apply, hf, he]
  inv_mem' {e} he x y := by
    rw [LinearEquiv.coe_inv]
    apply e.injective
    rw [he, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]

variable {R L}

def toLieEquiv (e : lieAutSubgroup R L) : L ≃ₗ⁅R⁆ L :=
  { (e : L ≃ₗ[R] L) with map_lie' := fun {x y} => e.2 x y }

@[simp] theorem toLieEquiv_apply (e : lieAutSubgroup R L) (x : L) :
    toLieEquiv e x = (e : L ≃ₗ[R] L) x := rfl

theorem mem_lieAutSubgroup_iff (e : L ≃ₗ[R] L) :
    e ∈ lieAutSubgroup R L ↔ ∃ f : L ≃ₗ⁅R⁆ L, f.toLinearEquiv = e := by
  constructor
  · intro he
    exact ⟨toLieEquiv ⟨e, he⟩, LinearEquiv.ext fun _ => rfl⟩
  · rintro ⟨f, rfl⟩ x y
    exact f.map_lie x y

theorem killingForm_lieAut [Module.Free R L] [Module.Finite R L] (e : lieAutSubgroup R L)
    (x y : L) :
    killingForm R L ((e : L ≃ₗ[R] L) x) ((e : L ≃ₗ[R] L) y) = killingForm R L x y :=
  killingForm_of_equiv_apply (toLieEquiv e) x y

end LieAut

variable (n) in
def adSuAut : SpecialUnitaryGroup n →* lieAutSubgroup ℝ (suLie n) where
  toFun g := ⟨(adSuLie g).toLinearEquiv, fun X Y => (adSuLie g).map_lie X Y⟩
  map_one' := Subtype.ext (LinearEquiv.ext fun X =>
    congrArg ofLieAlg (SpecialUnitaryAdjoint.Ad_one (toLieAlg X)))
  map_mul' g h := Subtype.ext (LinearEquiv.ext fun X => adSuLie_mul_apply g h X)

@[simp] theorem adSuAut_apply (g : SpecialUnitaryGroup n) (X : suLie n) :
    ((adSuAut n g : lieAutSubgroup ℝ (suLie n)) : suLie n ≃ₗ[ℝ] suLie n) X = adSuLie g X := rfl

theorem toLieEquiv_adSuAut (g : SpecialUnitaryGroup n) : toLieEquiv (adSuAut n g) = adSuLie g :=
  LieEquiv.ext fun _ => rfl

variable (n) in
def adSuRep : Representation ℝ (SpecialUnitaryGroup n) (suLie n) :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
    ((lieAutSubgroup ℝ (suLie n)).subtype.comp (adSuAut n))

@[simp] theorem adSuRep_apply (g : SpecialUnitaryGroup n) (X : suLie n) :
    adSuRep n g X = adSuLie g X := rfl

theorem adSuRep_lie (g : SpecialUnitaryGroup n) (X Y : suLie n) :
    adSuRep n g ⁅X, Y⁆ = ⁅adSuRep n g X, adSuRep n g Y⁆ :=
  (adSuLie g).map_lie X Y

variable (n) in
def suSubmoduleEquiv : SpecialUnitaryAdjoint.suSubmodule n ≃ₗ[ℝ] suLie n where
  toFun M := ⟨M.1, M.2⟩
  invFun X := ⟨X.1, X.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem adSuRep_suSubmoduleEquiv (g : SpecialUnitaryGroup n)
    (M : SpecialUnitaryAdjoint.suSubmodule n) :
    adSuRep n g (suSubmoduleEquiv n M) =
      suSubmoduleEquiv n (SpecialUnitaryAdjoint.adRep n g M) := rfl

theorem killingForm_adSuAut (g : SpecialUnitaryGroup n) (X Y : suLie n) :
    killingForm ℝ (suLie n) (adSuRep n g X) (adSuRep n g Y) = killingForm ℝ (suLie n) X Y :=
  killingForm_lieAut (adSuAut n g) X Y

theorem adSuLie_su_one (g : SpecialUnitaryGroup 1) : adSuLie g = 1 :=
  LieEquiv.ext fun X => congrArg ofLieAlg (SpecialUnitaryAdjoint.Ad_su_one g (toLieAlg X))

namespace SU2Control

open PhysProof.SpecialUnitaryAdjoint.SU2Control (diagI negOne Ad_diagI_T₁_val Ad_diagI_T₁_ne
  Ad_negOne negOne_ne_one T₁_val)
open PhysProof.SpecialUnitaryGroup.SU2 (T₁)
open PhysProof.SpecialUnitaryRealKilling (suH killingForm_suH killingForm_suLie_apply)

theorem adSuLie_diagI_T₁_ne : adSuLie diagI (ofLieAlg T₁) ≠ ofLieAlg T₁ := fun h =>
  Ad_diagI_T₁_ne (congrArg toLieAlg h)

theorem adSuLie_diagI_ne_one : adSuLie diagI ≠ 1 := fun h =>
  adSuLie_diagI_T₁_ne (by rw [h]; rfl)

theorem adSuAut_ne_one : adSuAut 2 ≠ 1 := fun h =>
  adSuLie_diagI_T₁_ne (by
    have h1 := congrArg (fun φ : SpecialUnitaryGroup 2 →* lieAutSubgroup ℝ (suLie 2) =>
      ((φ diagI : lieAutSubgroup ℝ (suLie 2)) : suLie 2 ≃ₗ[ℝ] suLie 2) (ofLieAlg T₁)) h
    exact h1)

theorem adSuLie_negOne : adSuLie negOne = 1 :=
  LieEquiv.ext fun X => congrArg ofLieAlg (Ad_negOne (toLieAlg X))

theorem adSuAut_not_injective : ¬ Function.Injective (adSuAut 2) := by
  intro hinj
  apply negOne_ne_one
  apply hinj
  rw [map_one]
  exact Subtype.ext (LinearEquiv.ext fun X => congrArg ofLieAlg (Ad_negOne (toLieAlg X)))

theorem adSuRep_not_injective : ¬ Function.Injective (adSuRep 2) := by
  intro hinj
  apply negOne_ne_one
  apply hinj
  rw [map_one]
  exact LinearMap.ext fun X => congrArg ofLieAlg (Ad_negOne (toLieAlg X))

theorem killingForm_adSuLie_diagI_T₁ :
    killingForm ℝ (suLie 2) (adSuLie diagI (ofLieAlg T₁)) (adSuLie diagI (ofLieAlg T₁)) = -2 := by
  rw [killingForm_adSuLie, killingForm_suLie_apply, ofLieAlg_val, T₁_val]
  simp [Matrix.trace_fin_two]
  norm_num

def scaleTwo : suLie 2 ≃ₗ[ℝ] suLie 2 := LinearEquiv.smulOfNeZero ℝ (suLie 2) 2 two_ne_zero

theorem killingForm_scaleTwo_suH :
    killingForm ℝ (suLie 2) (scaleTwo suH) (scaleTwo suH) = -32 := by
  change killingForm ℝ (suLie 2) ((2 : ℝ) • suH) ((2 : ℝ) • suH) = -32
  simp only [map_smul, LinearMap.smul_apply, killingForm_suH, smul_eq_mul]
  norm_num

theorem scaleTwo_changes_killingForm :
    killingForm ℝ (suLie 2) (scaleTwo suH) (scaleTwo suH) ≠ killingForm ℝ (suLie 2) suH suH := by
  rw [killingForm_scaleTwo_suH, killingForm_suH]
  norm_num

theorem scaleTwo_not_mem_lieAutSubgroup : scaleTwo ∉ lieAutSubgroup ℝ (suLie 2) := fun h =>
  scaleTwo_changes_killingForm (killingForm_lieAut ⟨scaleTwo, h⟩ suH suH)

theorem not_forall_linearEquiv_preserves_killingForm :
    ¬ ∀ (e : suLie 2 ≃ₗ[ℝ] suLie 2) (X Y : suLie 2),
      killingForm ℝ (suLie 2) (e X) (e Y) = killingForm ℝ (suLie 2) X Y := fun h =>
  scaleTwo_changes_killingForm (h scaleTwo suH suH)

def quarterTurn : SpecialUnitaryGroup 2 :=
  SpecialUnitaryGroup.expMap 2
    (SpecialUnitaryAdjoint.rsmul (Real.pi / 2) SpecialUnitaryGroup.SU2.T₃)

theorem quarterTurn_mul_self : quarterTurn * quarterTurn = diagI := by
  rw [← SpecialUnitaryAdjoint.SU2Control.expMap_pi_T₃]
  apply Subtype.ext
  simp only [SpecialUnitaryAdjoint.mul_val, quarterTurn, SpecialUnitaryAdjoint.expMap_val,
    SpecialUnitaryAdjoint.rsmul_val]
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul,
    show ((Real.pi / 2 : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi : ℝ) : ℂ) by
      push_cast; ring]

theorem adSuLie_symm_ne_self : (adSuLie quarterTurn).symm ≠ adSuLie quarterTurn := by
  intro h
  apply adSuLie_diagI_T₁_ne
  have h1 := congrArg (fun e : suLie 2 ≃ₗ⁅ℝ⁆ suLie 2 => e (adSuLie quarterTurn (ofLieAlg T₁))) h
  simp only [LieEquiv.symm_apply_apply] at h1
  rw [← quarterTurn_mul_self, adSuLie_mul_apply]
  exact h1.symm

theorem diagI_mul_self : diagI * diagI = negOne := by
  apply Subtype.ext
  rw [SpecialUnitaryAdjoint.mul_val, SpecialUnitaryAdjoint.SU2Control.diagI_val,
    SpecialUnitaryAdjoint.SU2Control.negOne_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem adSuLie_diagI_symm : (adSuLie diagI).symm = adSuLie diagI :=
  LieEquiv.ext fun X => by
    have h : adSuLie diagI (adSuLie diagI X) = X := by
      rw [← adSuLie_mul_apply, diagI_mul_self, adSuLie_negOne, one_apply_eq_self]
    conv_lhs => rw [← h]
    exact LieEquiv.symm_apply_apply _ _

end SU2Control

example (g : SpecialUnitaryGroup 3) (X Y : suLie 3) :
    killingForm ℝ (suLie 3) (adSuLie g X) (adSuLie g Y) = killingForm ℝ (suLie 3) X Y :=
  killingForm_adSuLie g X Y

example (g : SpecialUnitaryGroup 3) (X Y : suLie 3) :
    killingForm_adSuLie g X Y = killingForm_adSuLie_via_inHouse g X Y := rfl

example :
    LinearMap.trace ℝ (suLie 2)
      (adInHouseLinear SpecialUnitaryGroup.SU2.T₁ ∘ₗ adInHouseLinear SpecialUnitaryGroup.SU2.T₁) =
      -2 := by
  rw [← inHouse_killingForm_eq_trace_adInHouse, ← toLieAlg_ofLieAlg SpecialUnitaryGroup.SU2.T₁,
    ← killingForm_suLie_eq_inHouse, ← SU2Control.killingForm_adSuLie_diagI_T₁,
    killingForm_adSuLie]

example (g h : SpecialUnitaryGroup 4) : adSuAut 4 (g * h) = adSuAut 4 g * adSuAut 4 h :=
  map_mul _ g h

example (g : SpecialUnitaryGroup 3) : adSuAut 3 g⁻¹ = (adSuAut 3 g)⁻¹ := map_inv _ g

example (g : SpecialUnitaryGroup 3) (X Y : suLie 3) :
    adSuLie g ⁅X, Y⁆ = ⁅adSuLie g X, adSuLie g Y⁆ := LieEquiv.map_lie _ X Y

example (g : SpecialUnitaryGroup 3) (X : suLie 3) :
    ((adSuLie g X : suLie 3) : Matrix (Fin 3) (Fin 3) ℂ) = g.val * X.1 * (g⁻¹).val := rfl

example : adSuLie SpecialUnitaryAdjoint.SU2Control.negOne = 1 := SU2Control.adSuLie_negOne

assert_pure_kernel ofLieAlg
assert_pure_kernel ofLieAlg_val
assert_pure_kernel toLieAlg_val
assert_pure_kernel toLieAlg_ofLieAlg
assert_pure_kernel ofLieAlg_toLieAlg
assert_pure_kernel lie_val
assert_pure_kernel ad_eq_lieAlgebra_ad
assert_pure_kernel inHouse_killingForm_eq_trace_ad
assert_pure_kernel ofLieAlg_ad
assert_pure_kernel adInHouseLinear
assert_pure_kernel adInHouseLinear_apply
assert_pure_kernel adInHouseLinear_eq
assert_pure_kernel inHouse_killingForm_eq_trace_adInHouse
assert_pure_kernel adSuLinear
assert_pure_kernel adSuLinear_val
assert_pure_kernel adSuLinear_lie
assert_pure_kernel adSuLinear_inv_apply
assert_pure_kernel adSuLinear_apply_inv
assert_pure_kernel adSuLie
assert_pure_kernel adSuLie_apply_val
assert_pure_kernel adSuLie_toLieAlg
assert_pure_kernel adSuLie_ofLieAlg
assert_pure_kernel adSuLie_symm
assert_pure_kernel adSuLie_one
assert_pure_kernel adSuLie_mul
assert_pure_kernel adSuLie_mul_apply
assert_pure_kernel killingForm_adSuLie
assert_pure_kernel killingForm_adSuLinear_via_inHouse
assert_pure_kernel killingForm_adSuLie_via_inHouse
assert_pure_kernel scaled_traceForm_Ad
assert_pure_kernel lieAlgebra_ad_adSuLie
assert_pure_kernel lieAutSubgroup
assert_pure_kernel toLieEquiv
assert_pure_kernel toLieEquiv_apply
assert_pure_kernel mem_lieAutSubgroup_iff
assert_pure_kernel killingForm_lieAut
assert_pure_kernel adSuAut
assert_pure_kernel adSuAut_apply
assert_pure_kernel toLieEquiv_adSuAut
assert_pure_kernel adSuRep
assert_pure_kernel adSuRep_apply
assert_pure_kernel adSuRep_lie
assert_pure_kernel suSubmoduleEquiv
assert_pure_kernel adSuRep_suSubmoduleEquiv
assert_pure_kernel killingForm_adSuAut
assert_pure_kernel adSuLie_su_one
assert_pure_kernel SU2Control.adSuLie_diagI_T₁_ne
assert_pure_kernel SU2Control.adSuLie_diagI_ne_one
assert_pure_kernel SU2Control.adSuAut_ne_one
assert_pure_kernel SU2Control.adSuLie_negOne
assert_pure_kernel SU2Control.adSuAut_not_injective
assert_pure_kernel SU2Control.adSuRep_not_injective
assert_pure_kernel SU2Control.killingForm_adSuLie_diagI_T₁
assert_pure_kernel SU2Control.scaleTwo
assert_pure_kernel SU2Control.killingForm_scaleTwo_suH
assert_pure_kernel SU2Control.scaleTwo_changes_killingForm
assert_pure_kernel SU2Control.scaleTwo_not_mem_lieAutSubgroup
assert_pure_kernel SU2Control.not_forall_linearEquiv_preserves_killingForm
assert_pure_kernel SU2Control.quarterTurn
assert_pure_kernel SU2Control.quarterTurn_mul_self
assert_pure_kernel SU2Control.adSuLie_symm_ne_self
assert_pure_kernel SU2Control.diagI_mul_self
assert_pure_kernel SU2Control.adSuLie_diagI_symm

end PhysProof.SpecialUnitaryAdjointKilling
