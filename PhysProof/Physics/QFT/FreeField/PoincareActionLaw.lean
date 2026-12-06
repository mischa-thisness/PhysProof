import PhysProof.Physics.QFT.Axioms.WightmanAxioms
import PhysProof.Util.AssertPureKernel

/-! Composition of the Poincaré action on Schwartz test functions — The existing action pulls a test function back along the inverse affine Poincaré transformation. -/

noncomputable section

namespace PhysProof

def poincareInverseCoordinate (g : PoincareCover) (x : MinkowskiSpace) : MinkowskiSpace :=
  ((sl2c_to_lorentz g.2)⁻¹).val.mulVec (x - g.1)

theorem poincareInverseCoordinate_mul (g₁ g₂ : PoincareCover) (x : MinkowskiSpace) :
    poincareInverseCoordinate (g₁ * g₂) x =
      poincareInverseCoordinate g₂ (poincareInverseCoordinate g₁ x) := by
  rcases g₁ with ⟨a, A⟩
  rcases g₂ with ⟨b, B⟩
  have hcancel : ((sl2c_to_lorentz A)⁻¹).val.mulVec
      ((sl2c_to_lorentz A).val.mulVec b) = b := by
    rw [Matrix.mulVec_mulVec, ← RestrictedLorentzGroup.mul_val, inv_mul_cancel,
      RestrictedLorentzGroup.one_val, Matrix.one_mulVec]
  change ((sl2c_to_lorentz (A * B))⁻¹).val.mulVec
      (x - (a + (sl2c_to_lorentz A).val.mulVec b)) =
    ((sl2c_to_lorentz B)⁻¹).val.mulVec
      (((sl2c_to_lorentz A)⁻¹).val.mulVec (x - a) - b)
  rw [map_mul, mul_inv_rev, RestrictedLorentzGroup.mul_val, ← Matrix.mulVec_mulVec]
  rw [sub_add_eq_sub_sub, Matrix.mulVec_sub, hcancel]

@[simp] theorem poincareInverseCoordinate_one (x : MinkowskiSpace) :
    poincareInverseCoordinate 1 x = x := by
  change ((sl2c_to_lorentz (1 : SL2C))⁻¹).val.mulVec (x - 0) = x
  simp

theorem poincareActTestFn_apply (g : PoincareCover) (f : SchwartzSpace4)
    (x : EuclideanSpace ℝ (Fin 4)) :
    poincareActTestFn g f x =
      f ((WithLp.equiv 2 (Fin 4 → ℝ)).symm
        (poincareInverseCoordinate g ((WithLp.equiv 2 (Fin 4 → ℝ)) x))) := rfl

theorem poincareActTestFn_mul (g₁ g₂ : PoincareCover) (f : SchwartzSpace4) :
    poincareActTestFn (g₁ * g₂) f = poincareActTestFn g₁ (poincareActTestFn g₂ f) := by
  ext x
  simp only [poincareActTestFn_apply, poincareInverseCoordinate_mul,
    Equiv.apply_symm_apply]

@[simp] theorem poincareActTestFn_one (f : SchwartzSpace4) : poincareActTestFn 1 f = f := by
  ext x
  simp only [poincareActTestFn_apply, poincareInverseCoordinate_one, Equiv.symm_apply_apply]

@[simp] theorem poincareActTestFn_inv_act (g : PoincareCover) (f : SchwartzSpace4) :
    poincareActTestFn g⁻¹ (poincareActTestFn g f) = f := by
  rw [← poincareActTestFn_mul, inv_mul_cancel, poincareActTestFn_one]

@[simp] theorem poincareActTestFn_act_inv (g : PoincareCover) (f : SchwartzSpace4) :
    poincareActTestFn g (poincareActTestFn g⁻¹ f) = f := by
  rw [← poincareActTestFn_mul, mul_inv_cancel, poincareActTestFn_one]

@[simp] theorem poincareInverseCoordinate_translation (a x : MinkowskiSpace) :
    poincareInverseCoordinate (a, (1 : SL2C)) x = x - a := by
  simp [poincareInverseCoordinate]

theorem poincareActTestFn_translation_apply (a : MinkowskiSpace) (f : SchwartzSpace4)
    (x : EuclideanSpace ℝ (Fin 4)) :
    poincareActTestFn (a, (1 : SL2C)) f x =
      f ((WithLp.equiv 2 (Fin 4 → ℝ)).symm
        ((WithLp.equiv 2 (Fin 4 → ℝ)) x - a)) := by
  change poincareActTestFn (show PoincareCover from (a, (1 : SL2C))) f x = _
  rw [poincareActTestFn_apply, poincareInverseCoordinate_translation]

example : poincareInverseCoordinate ((Pi.single 0 2 : MinkowskiSpace), (1 : SL2C)) 0 0 = -2 := by
  simp

example (f : SchwartzSpace4) :
    poincareActTestFn ((Pi.single 0 2 : MinkowskiSpace), (1 : SL2C))⁻¹
      (poincareActTestFn ((Pi.single 0 2 : MinkowskiSpace), (1 : SL2C)) f) = f := by
  exact poincareActTestFn_inv_act _ _

assert_pure_kernel poincareInverseCoordinate_mul
assert_pure_kernel poincareActTestFn_apply
assert_pure_kernel poincareActTestFn_mul
assert_pure_kernel poincareActTestFn_one
assert_pure_kernel poincareActTestFn_inv_act
assert_pure_kernel poincareActTestFn_act_inv
assert_pure_kernel poincareActTestFn_translation_apply

end PhysProof
