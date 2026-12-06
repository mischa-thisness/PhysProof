import PhysProof.Algebra.LieGroup.SpecialUnitaryLocPathConnected
import PhysProof.Algebra.LieGroup.EuclideanSpinCovering
import Mathlib.Topology.Homotopy.Lifting

/-! The faithful special unitary inclusion into the actual Spin group — The continuous realification SU(n) → SO(2n) has a unique continuous lift to Spin(2n) sending identity. -/

noncomputable section

namespace PhysProof.SpecialUnitarySpinLift

open SpecialUnitaryRealification EuclideanSpin

theorem native_simplyConnected (n : ℕ) : SimplyConnectedSpace (SU n) := by
  cases n with
  | zero =>
    letI : Unique (SU 0) := {
      default := 1
      uniq := fun U => (realification_zero_control U).1 }
    exact SimplyConnectedSpace.ofContractible (SU 0)
  | succ n => exact SpecialUnitarySimplyConnected.simplyConnected_succ n

theorem existsUnique_pointedLift (n : ℕ) :
    ∃! F : C(SU n, Spin (n * 2)),
      F 1 = 1 ∧ toSpecialOrthogonal (n * 2) ∘ F = realification n := by
  letI : SimplyConnectedSpace (SU n) := native_simplyConnected n
  letI : LocallyPathConnectedSpace (SU n) := SpecialUnitaryLocPathConnected.locPathConnected n
  exact (toSpecialOrthogonal_isCoveringMap (n * 2)).existsUnique_continuousMap_lifts
    ⟨realification n, continuous_realification n⟩ 1 1 (by simp)

def pointedLift (n : ℕ) : C(SU n, Spin (n * 2)) :=
  Classical.choose (existsUnique_pointedLift n)

@[simp] theorem pointedLift_one (n : ℕ) : pointedLift n 1 = 1 :=
  (Classical.choose_spec (existsUnique_pointedLift n)).1.1

@[simp] theorem pointedLift_projection (n : ℕ) (U : SU n) :
    toSpecialOrthogonal (n * 2) (pointedLift n U) = realification n U :=
  congrFun (Classical.choose_spec (existsUnique_pointedLift n)).1.2 U

theorem pointedLift_mul (n : ℕ) (a b : SU n) :
    pointedLift n (a * b) = pointedLift n a * pointedLift n b := by
  letI : SimplyConnectedSpace (SU n) := native_simplyConnected n
  have he : (fun x => pointedLift n (a * x)) =
      (fun x => pointedLift n a * pointedLift n x) :=
    (toSpecialOrthogonal_isCoveringMap (n * 2)).eq_of_comp_eq
      ((pointedLift n).continuous.comp (continuous_const.mul continuous_id))
      (continuous_const.mul (pointedLift n).continuous)
      (by funext x; simp only [Function.comp_apply, pointedLift_projection, map_mul])
      1 (by simp only [mul_one, pointedLift_one])
  exact congrFun he b

def spinLift (n : ℕ) : SU n →* Spin (n * 2) where
  toFun := pointedLift n
  map_one' := pointedLift_one n
  map_mul' := pointedLift_mul n

@[simp] theorem spinLift_projection_apply (n : ℕ) (U : SU n) :
    toSpecialOrthogonal (n * 2) (spinLift n U) = realification n U :=
  pointedLift_projection n U

theorem spinLift_projection (n : ℕ) :
    (toSpecialOrthogonal (n * 2)).comp (spinLift n) = realification n :=
  MonoidHom.ext (spinLift_projection_apply n)

theorem continuous_spinLift (n : ℕ) : Continuous (spinLift n) :=
  (pointedLift n).continuous

theorem spinLift_injective (n : ℕ) : Function.Injective (spinLift n) := by
  intro U V h
  apply realification_injective n
  simpa only [spinLift_projection_apply] using congrArg (toSpecialOrthogonal (n * 2)) h

theorem spinLift_unique (n : ℕ) (f : SU n →* Spin (n * 2)) (hf : Continuous f)
    (hproj : (toSpecialOrthogonal (n * 2)).comp f = realification n) : f = spinLift n := by
  letI : SimplyConnectedSpace (SU n) := native_simplyConnected n
  apply MonoidHom.ext
  have he : (f : SU n → Spin (n * 2)) = spinLift n :=
    (toSpecialOrthogonal_isCoveringMap (n * 2)).eq_of_comp_eq hf
      (continuous_spinLift n) (by
        funext U
        exact (DFunLike.congr_fun hproj U).trans (spinLift_projection_apply n U).symm)
      1 (by rw [map_one, map_one])
  exact congrFun he

theorem spinLift_vectorAction (n : ℕ) (U : SU n) (z : CVec n) :
    vectorAction (n * 2) (spinLift n U) (WithLp.ofLp (realCoordinates n z)) =
      WithLp.ofLp (realCoordinates n (U.val.toEuclideanLin z)) := by
  rw [← toSpecialOrthogonal_mulVec, spinLift_projection_apply]
  exact congrArg WithLp.ofLp (realification_action U z)

theorem rank_zero_control (U : SU 0) : U = 1 ∧ spinLift 0 U = 1 := by
  have hu := (realification_zero_control U).1
  exact ⟨hu, hu ▸ (spinLift 0).map_one⟩

theorem rank_one_control (U : SU 1) : U = 1 ∧ spinLift 1 U = 1 := by
  have hu := (realification_one_control U).1
  exact ⟨hu, hu ▸ (spinLift 1).map_one⟩

theorem minusOne_not_mem_range (n : ℕ) (i : Fin (n * 2)) :
    minusOne i ∉ (spinLift n).range := by
  rintro ⟨U, hU⟩
  have hr : realification n U = 1 := by
    rw [← spinLift_projection_apply, hU, toSpecialOrthogonal_minusOne]
  have hu : U = 1 := realification_injective n (hr.trans (map_one _).symm)
  exact minusOne_ne_one i (hU.symm.trans (hu ▸ (spinLift n).map_one))

theorem su5_phase_nonidentity : spinLift 5 su5Phase ≠ 1 := by
  intro h
  apply su5Phase_nonidentity
  rw [← spinLift_projection_apply, h, map_one]

theorem su5_phase_vectorAction :
    vectorAction 10 (spinLift 5 su5Phase)
        (WithLp.ofLp (realCoordinates 5 (EuclideanSpace.single 0 1))) =
      WithLp.ofLp (realCoordinates 5 (EuclideanSpace.single 0 Complex.I)) := by
  rw [spinLift_vectorAction 5 su5Phase, su5Phase_complex_action, mul_one]

theorem su5_halfTurn_nonidentity : spinLift 5 su5HalfTurn ≠ 1 := by
  intro h
  apply su5HalfTurn_nonidentity
  rw [← spinLift_projection_apply, h, map_one]

theorem su5_halfTurn_vectorAction :
    vectorAction 10 (spinLift 5 su5HalfTurn)
        (WithLp.ofLp (realCoordinates 5 (EuclideanSpace.single 0 1))) =
      WithLp.ofLp (realCoordinates 5 (EuclideanSpace.single 0 (-1))) := by
  rw [← toSpecialOrthogonal_mulVec, spinLift_projection_apply 5 su5HalfTurn]
  exact congrArg WithLp.ofLp su5HalfTurn_real_action

theorem su5_sign_kernel_control :
    toSpecialOrthogonal 10 (minusOne (0 : Fin 10)) = 1 ∧
      minusOne (0 : Fin 10) ≠ 1 ∧
      minusOne (0 : Fin 10) ∉ (spinLift 5).range :=
  ⟨toSpecialOrthogonal_minusOne 0, minusOne_ne_one 0, minusOne_not_mem_range 5 0⟩

example : Function.Injective (spinLift 5) := spinLift_injective 5

assert_pure_kernel native_simplyConnected
assert_pure_kernel existsUnique_pointedLift
assert_pure_kernel pointedLift
assert_pure_kernel pointedLift_mul
assert_pure_kernel spinLift
assert_pure_kernel spinLift_projection
assert_pure_kernel continuous_spinLift
assert_pure_kernel spinLift_injective
assert_pure_kernel spinLift_unique
assert_pure_kernel spinLift_vectorAction
assert_pure_kernel rank_zero_control
assert_pure_kernel rank_one_control
assert_pure_kernel minusOne_not_mem_range
assert_pure_kernel su5_phase_nonidentity
assert_pure_kernel su5_phase_vectorAction
assert_pure_kernel su5_halfTurn_nonidentity
assert_pure_kernel su5_halfTurn_vectorAction
assert_pure_kernel su5_sign_kernel_control

end PhysProof.SpecialUnitarySpinLift
