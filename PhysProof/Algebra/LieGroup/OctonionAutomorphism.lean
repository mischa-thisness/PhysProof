import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Util.AssertNoSorry

/-! Real octonions and their automorphism group — The Cayley–Dickson product on two real quaternions constructs the octonion algebra explicitly. -/

noncomputable section

open scoped Quaternion

namespace PhysProof.Octonion

abbrev Space := Quaternion ℝ × Quaternion ℝ

def mul (x y : Space) : Space :=
  (x.1 * y.1 - star y.2 * x.2, y.2 * x.1 + x.2 * star y.1)

def one : Space := (1, 0)

def normSq (x : Space) : ℝ := Quaternion.normSq x.1 + Quaternion.normSq x.2

theorem finrank_space : Module.finrank ℝ Space = 8 := by
  simp [Space, Module.finrank_prod, Quaternion.finrank_eq_four]

@[simp] theorem one_mul (x : Space) : mul one x = x := by
  simp [mul, one]

@[simp] theorem mul_one (x : Space) : mul x one = x := by
  simp [mul, one]

@[simp] theorem mul_zero (x : Space) : mul x 0 = 0 := by simp [mul]
@[simp] theorem zero_mul (x : Space) : mul 0 x = 0 := by simp [mul]

theorem mul_add (x y z : Space) : mul x (y + z) = mul x y + mul x z := by
  ext <;> simp [mul, _root_.mul_add, add_mul, sub_eq_add_neg] <;> abel

theorem add_mul (x y z : Space) : mul (x + y) z = mul x z + mul y z := by
  ext <;> simp [mul, _root_.mul_add, _root_.add_mul, sub_eq_add_neg] <;> abel

theorem smul_mul (r : ℝ) (x y : Space) : mul (r • x) y = r • mul x y := by
  ext <;> simp [mul] <;> ring

theorem mul_smul (r : ℝ) (x y : Space) : mul x (r • y) = r • mul x y := by
  ext <;> simp [mul] <;> ring

def conj (x : Space) : Space := (star x.1, -x.2)

theorem mul_conj (x : Space) : mul x (conj x) = normSq x • one := by
  ext <;> simp [mul, conj, normSq, one, Quaternion.normSq_def'] <;> ring

theorem conj_mul (x : Space) : mul (conj x) x = normSq x • one := by
  ext <;> simp [mul, conj, normSq, one, Quaternion.normSq_def'] <;> ring

theorem normSq_nonneg (x : Space) : 0 ≤ normSq x :=
  add_nonneg Quaternion.normSq_nonneg Quaternion.normSq_nonneg

theorem normSq_eq_zero (x : Space) : normSq x = 0 ↔ x = 0 := by
  rw [normSq, add_eq_zero_iff_of_nonneg Quaternion.normSq_nonneg Quaternion.normSq_nonneg]
  simp [Prod.ext_iff]

theorem inverse_formula (x : Space) (hx : x ≠ 0) :
    mul ((normSq x)⁻¹ • conj x) x = one ∧
      mul x ((normSq x)⁻¹ • conj x) = one := by
  have hn : normSq x ≠ 0 := mt (normSq_eq_zero x).mp hx
  simp [smul_mul, mul_smul, conj_mul, mul_conj, smul_smul, hn]

theorem normSq_mul (x y : Space) : normSq (mul x y) = normSq x * normSq y := by
  simp only [normSq, mul, Quaternion.normSq_def', Quaternion.re_sub,
    Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
    Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  ring

theorem mul_eq_zero_iff (x y : Space) : mul x y = 0 ↔ x = 0 ∨ y = 0 := by
  rw [← normSq_eq_zero, normSq_mul, _root_.mul_eq_zero,
    normSq_eq_zero, normSq_eq_zero]

theorem not_associative : ¬ ∀ x y z : Space, mul (mul x y) z = mul x (mul y z) := by
  intro h
  have hc := congrArg (fun x : Space => x.2.imK)
    (h (⟨0, 1, 0, 0⟩, 0) (⟨0, 0, 1, 0⟩, 0) (0, 1))
  norm_num [mul] at hc

theorem left_alternative (x y : Space) : mul x (mul x y) = mul (mul x x) y := by
  ext <;> simp [mul] <;> ring

theorem right_alternative (x y : Space) : mul (mul x y) y = mul x (mul y y) := by
  ext <;> simp [mul] <;> ring

def automorphismSubgroup : Subgroup (Space →L[ℝ] Space)ˣ where
  carrier := {u | ∀ x y, (u : Space →L[ℝ] Space) (mul x y) =
    mul ((u : Space →L[ℝ] Space) x) ((u : Space →L[ℝ] Space) y)}
  one_mem' := by intro x y; rfl
  mul_mem' := by
    intro u v hu hv x y
    change u.val (v.val (mul x y)) = mul (u.val (v.val x)) (u.val (v.val y))
    rw [hv, hu]
  inv_mem' := by
    intro u hu x y
    let e := ContinuousLinearEquiv.unitsEquiv ℝ Space u
    apply e.injective
    change e (e.symm (mul x y)) = e (mul (e.symm x) (e.symm y))
    have he : ∀ a b, e (mul a b) = mul (e a) (e b) := hu
    rw [e.apply_symm_apply, he]
    simp

abbrev Aut := ↥automorphismSubgroup

def equiv (g : Aut) : Space ≃L[ℝ] Space :=
  ContinuousLinearEquiv.unitsEquiv ℝ Space g.val

theorem equiv_mul (g : Aut) (x y : Space) :
    equiv g (mul x y) = mul (equiv g x) (equiv g y) := g.property x y

@[simp] theorem equiv_one (g : Aut) : equiv g one = one := by
  obtain ⟨x, hx⟩ := (equiv g).surjective one
  have h := equiv_mul g one x
  simpa [hx] using h.symm

def ofLinearEquiv (f : Space ≃ₗ[ℝ] Space)
    (hf : ∀ x y, f (mul x y) = mul (f x) (f y)) : Aut :=
  ⟨f.toContinuousLinearEquiv.toUnit, hf⟩

@[simp] theorem equiv_ofLinearEquiv (f : Space ≃ₗ[ℝ] Space)
    (hf : ∀ x y, f (mul x y) = mul (f x) (f y)) (x : Space) :
    equiv (ofLinearEquiv f hf) x = f x := rfl

def gradingEquiv : Space ≃ₗ[ℝ] Space :=
  (LinearEquiv.refl ℝ (Quaternion ℝ)).prodCongr
    (LinearEquiv.neg ℝ : Quaternion ℝ ≃ₗ[ℝ] Quaternion ℝ)

theorem gradingEquiv_mul (x y : Space) :
    gradingEquiv (mul x y) = mul (gradingEquiv x) (gradingEquiv y) := by
  ext <;> simp [gradingEquiv, mul] <;> ring

def gradingAut : Aut := ofLinearEquiv gradingEquiv gradingEquiv_mul

theorem gradingAut_ne_one : gradingAut ≠ 1 := by
  intro h
  have hc := congrArg (fun g : Aut => (equiv g (0, 1)).2.re) h
  simp only [gradingAut, gradingEquiv, equiv, ofLinearEquiv,
    ContinuousLinearEquiv.unitsEquiv,
    ContinuousLinearEquiv.toUnit] at hc
  change (-1 : ℝ) = 1 at hc
  norm_num at hc

def quaternionCycle : Quaternion ℝ ≃ₗ[ℝ] Quaternion ℝ where
  toFun q := ⟨q.re, q.imK, q.imI, q.imJ⟩
  invFun q := ⟨q.re, q.imJ, q.imK, q.imI⟩
  left_inv q := by ext <;> rfl
  right_inv q := by ext <;> rfl
  map_add' q r := by ext <;> rfl
  map_smul' r q := by ext <;> rfl

def quaternionHalfTurn : Quaternion ℝ ≃ₗ[ℝ] Quaternion ℝ where
  toFun q := ⟨q.re, q.imI, -q.imJ, -q.imK⟩
  invFun q := ⟨q.re, q.imI, -q.imJ, -q.imK⟩
  left_inv q := by ext <;> simp
  right_inv q := by ext <;> simp
  map_add' q r := by ext <;> simp <;> ring
  map_smul' r q := by ext <;> simp

theorem quaternionCycle_mul (q r : Quaternion ℝ) :
    quaternionCycle (q * r) = quaternionCycle q * quaternionCycle r := by
  ext <;> simp [quaternionCycle] <;> ring

theorem quaternionHalfTurn_mul (q r : Quaternion ℝ) :
    quaternionHalfTurn (q * r) = quaternionHalfTurn q * quaternionHalfTurn r := by
  ext <;> simp [quaternionHalfTurn] <;> ring

theorem quaternionCycle_star (q : Quaternion ℝ) :
    quaternionCycle (star q) = star (quaternionCycle q) := by
  ext <;> simp [quaternionCycle]

theorem quaternionHalfTurn_star (q : Quaternion ℝ) :
    quaternionHalfTurn (star q) = star (quaternionHalfTurn q) := by
  ext <;> simp [quaternionHalfTurn]

def ofQuaternionAutomorphism (f : Quaternion ℝ ≃ₗ[ℝ] Quaternion ℝ)
    (hmul : ∀ q r, f (q * r) = f q * f r)
    (hstar : ∀ q, f (star q) = star (f q)) : Aut :=
  ofLinearEquiv (f.prodCongr f) (by
    intro x y
    apply Prod.ext <;> simp [mul, hmul, hstar])

def cycleAut : Aut :=
  ofQuaternionAutomorphism quaternionCycle quaternionCycle_mul quaternionCycle_star

def halfTurnAut : Aut :=
  ofQuaternionAutomorphism quaternionHalfTurn quaternionHalfTurn_mul quaternionHalfTurn_star

@[simp] theorem equiv_mul_apply (g h : Aut) (x : Space) :
    equiv (g * h) x = equiv g (equiv h x) := rfl

theorem cycleAut_halfTurnAut_ne : cycleAut * halfTurnAut ≠ halfTurnAut * cycleAut := by
  intro h
  have hc := congrArg (fun g : Aut => (equiv g (⟨0, 1, 0, 0⟩, 0)).1.imJ) h
  change (1 : ℝ) = -1 at hc
  norm_num at hc

theorem not_commutative : ¬ ∀ (g h : Aut), g * h = h * g := by
  intro h
  exact cycleAut_halfTurnAut_ne (h cycleAut halfTurnAut)

example : equiv cycleAut (⟨0, 1, 0, 0⟩, 0) = (⟨0, 0, 1, 0⟩, 0) := rfl
example : equiv halfTurnAut (⟨0, 0, 1, 0⟩, 0) = (⟨0, 0, -1, 0⟩, 0) := by
  change (quaternionHalfTurn ⟨0, 0, 1, 0⟩, quaternionHalfTurn 0) = _
  ext <;> simp [quaternionHalfTurn]

instance instT2SpaceAut : T2Space Aut := inferInstance

instance instIsTopologicalGroupAut : IsTopologicalGroup Aut := inferInstance

end PhysProof.Octonion

assert_no_sorry PhysProof.Octonion.automorphismSubgroup
assert_no_sorry PhysProof.Octonion.normSq_mul
assert_pure_kernel PhysProof.Octonion.Aut
assert_pure_kernel PhysProof.Octonion.normSq_mul
assert_pure_kernel PhysProof.Octonion.inverse_formula
assert_pure_kernel PhysProof.Octonion.left_alternative
assert_pure_kernel PhysProof.Octonion.right_alternative
assert_pure_kernel PhysProof.Octonion.not_associative
assert_pure_kernel PhysProof.Octonion.gradingAut_ne_one
assert_pure_kernel PhysProof.Octonion.instT2SpaceAut
assert_pure_kernel PhysProof.Octonion.instIsTopologicalGroupAut
assert_pure_kernel PhysProof.Octonion.quaternionCycle_mul
assert_pure_kernel PhysProof.Octonion.quaternionHalfTurn_mul
assert_pure_kernel PhysProof.Octonion.ofQuaternionAutomorphism
assert_pure_kernel PhysProof.Octonion.cycleAut_halfTurnAut_ne
assert_pure_kernel PhysProof.Octonion.not_commutative
