import PhysProof.Physics.QFT.Antiparticles.FermiModes
import PhysProof.Physics.QFT.Antiparticles.QuietBeforeLight
import Mathlib.Analysis.Fourier.AddCircle

/-! A Charged Fermi Field On A Ring — Waves that run around a ring at the speed of light, with devices that act through bounded operators. -/

noncomputable section
open MeasureTheory Set
open AddCircle (haarAddCircle)
open scoped ComplexConjugate

namespace PhysProof.Antiparticles
open UnboundedOperator MeasurableMapPVMOnL2

namespace RingWorld

section vacuum

def nothing : Fock :=
  indicatorConstLp 2 (s := {∅}) MeasurableSet.of_discrete
    (by rw [Measure.count_singleton]; exact ENNReal.one_ne_top) 1

theorem nothing_apply (S : Finset ℤ) : nothing S = if S = ∅ then 1 else 0 := by
  refine (everywhere indicatorConstLp_coeFn S).trans ?_
  by_cases h : S = ∅ <;> simp [h]

theorem norm_nothing : ‖nothing‖ = 1 := by
  rw [nothing, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, measureReal_def,
    Measure.count_singleton]
  simp

theorem observable_nothing (w : ℤ → ℝ) (t : ℝ) : (observable w).expOp t nothing = nothing := by
  refine ext_apply fun S => ?_
  rw [observable_apply, nothing_apply]
  by_cases h : S = ∅ <;> simp [h, total]

theorem lower_nothing (k : ℤ) : lower k nothing = 0 := by
  refine ext_apply fun S => ?_
  rw [lower_apply, nothing_apply, zero_apply]
  by_cases h : k ∈ S
  · rw [ite_eq_left h]
  · have h1 : toggle k S ≠ ∅ := Finset.ne_empty_of_mem ((self_mem_toggle k S).mpr h)
    rw [ite_eq_right h, ite_eq_right h1, mul_zero]

end vacuum

section loop

variable {T : ℝ}

def freq (T : ℝ) (k : ℤ) : ℝ := 2 * Real.pi * (k + 1 / 2) / T

def later (t : ℝ) (f : C(AddCircle T, ℂ)) : C(AddCircle T, ℂ) :=
  Complex.exp (Complex.I * ((t * freq T 0 : ℝ) : ℂ)) •
    f.comp (ContinuousMap.addRight (t : AddCircle T))

theorem later_apply (t : ℝ) (f : C(AddCircle T, ℂ)) (x : AddCircle T) :
    later t f x = Complex.exp (Complex.I * ((t * freq T 0 : ℝ) : ℂ)) * f (x + t) := rfl

variable [hT : Fact (0 < T)]

theorem fourierCoeff_later (t : ℝ) (f : C(AddCircle T, ℂ)) (k : ℤ) :
    AddCircle.fourierCoeff (later t f) k =
      Complex.exp (Complex.I * ((t * freq T k : ℝ) : ℂ)) * AddCircle.fourierCoeff f k := by
  set τ : AddCircle T := (t : AddCircle T) with hτ
  have h1 : AddCircle.fourier k τ * AddCircle.fourier (-k) τ = (1 : ℂ) := by
    rw [← AddCircle.fourier_add, add_neg_cancel, AddCircle.fourier_zero]
  have h2 : ∀ x : AddCircle T, AddCircle.fourier (-k) x • f (x + τ) =
      AddCircle.fourier k τ * (AddCircle.fourier (-k) (x + τ) • f (x + τ)) := fun x => by
    have h3 : (AddCircle.fourier (-k) (x + τ) : ℂ) =
        AddCircle.fourier (-k) x * AddCircle.fourier (-k) τ := by
      rw [AddCircle.fourier_apply, AddCircle.fourier_apply, AddCircle.fourier_apply, zsmul_add,
        AddCircle.toCircle_add, Circle.coe_mul]
    rw [h3, smul_eq_mul, smul_eq_mul]
    linear_combination (-(AddCircle.fourier (-k) x * f (x + τ))) * h1
  have h4 : AddCircle.fourierCoeff (fun x => f (x + τ)) k =
      AddCircle.fourier k τ * AddCircle.fourierCoeff f k := by
    rw [AddCircle.fourierCoeff, integral_congr_ae (ae_of_all _ h2),
      integral_add_right_eq_self (μ := haarAddCircle)
        (fun y => AddCircle.fourier k τ * (AddCircle.fourier (-k) y • f y)) τ, integral_const_mul]
    rfl
  refine (AddCircle.fourierCoeff_const_mul (fun x => f (x + τ)) _ k).trans ?_
  rw [h4, hτ, AddCircle.fourier_coe_apply, ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [freq, freq]
  push_cast
  ring

theorem summable_fourierCoeff (f : C(AddCircle T, ℂ)) :
    Summable fun k => ‖AddCircle.fourierCoeff f k‖ ^ 2 := by
  have h := (AddCircle.hasSum_sq_fourierCoeff
    (ContinuousMap.toLp (E := ℂ) 2 (haarAddCircle (T := T)) ℂ f)).summable
  simpa only [AddCircle.fourierCoeff_toLp] using h

theorem hasSum_overlap (f g : C(AddCircle T, ℂ)) :
    HasSum (fun k => conj (AddCircle.fourierCoeff f k) * AddCircle.fourierCoeff g k)
      (∫ x, g x * conj (f x) ∂haarAddCircle) := by
  have h := (AddCircle.fourierBasis (T := T)).hasSum_inner_mul_inner
    (ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ f)
    (ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ g)
  rw [ContinuousMap.inner_toLp] at h
  convert h using 2 with k
  rw [← AddCircle.fourierCoeff_toLp f, ← AddCircle.fourierCoeff_toLp g,
    ← AddCircle.fourierBasis_repr, ← AddCircle.fourierBasis_repr, HilbertBasis.repr_apply_apply,
    HilbertBasis.repr_apply_apply, inner_conj_symm]

end loop

theorem turn_star (P : BorelPVM Fock) {A : Fock →L[ℂ] Fock} {s : ℝ}
    (h : P.expOp s * A * P.expOp (-s) = Complex.exp (-(Complex.I * s)) • A) (x : Fock) :
    P.expOp s (star A x) = Complex.exp (Complex.I * s) • star A (P.expOp s x) := by
  have h1 := congrArg star h
  rw [star_mul, star_mul, star_smul, ContinuousLinearMap.star_eq_adjoint (P.expOp s),
    ContinuousLinearMap.star_eq_adjoint (P.expOp (-s)), BorelPVM.expOp_adjoint,
    BorelPVM.expOp_adjoint, neg_neg, RCLike.star_def, ← Complex.exp_conj] at h1
  have h2 := congrArg (fun B : Fock →L[ℂ] Fock => B (P.expOp s x)) h1
  have h3 := ChargedTheory.expOp_neg_cancel P (-s) x
  rw [neg_neg] at h3
  have h4 : conj (-(Complex.I * s)) = Complex.I * s := by simp
  rw [h4] at h2
  refine Eq.trans ?_ h2
  change _ = P.expOp s (star A (P.expOp (-s) (P.expOp s x)))
  rw [h3]

end RingWorld

open RingWorld

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure RingField (T : ℝ) where
  modes : FermiModes ℤ Fock
  cost : ℤ → ℝ
  unit : ℤ → ℝ
  cost_nonneg (k : ℤ) : 0 ≤ cost k
  turn_cost (t : ℝ) (k : ℤ) :
    (observable cost).expOp t * modes.mode k * (observable cost).expOp (-t) =
      Complex.exp (-(Complex.I * ((t * freq T k : ℝ) : ℂ))) • modes.mode k
  turn_unit (s : ℝ) (k : ℤ) :
    (observable unit).expOp s * modes.mode k * (observable unit).expOp (-s) =
      Complex.exp (-(Complex.I * s)) • modes.mode k

namespace RingField

variable {T : ℝ} [hT : Fact (0 < T)] (F : RingField T)

def absorb (f : C(AddCircle T, ℂ)) : Fock →L[ℂ] Fock := F.modes.smear (AddCircle.fourierCoeff f)

theorem absorb_later (t : ℝ) (f : C(AddCircle T, ℂ)) :
    (observable F.cost).expOp t * F.absorb f * (observable F.cost).expOp (-t) =
      F.absorb (later t f) := by
  have h := F.modes.turn_smear (c := fun k => Complex.exp (Complex.I * ((t * freq T k : ℝ) : ℂ)))
    (fun k => by rw [F.turn_cost t k, ← Complex.exp_conj]; simp) (summable_fourierCoeff f)
  refine h.trans (congrArg F.modes.smear (funext fun k => ?_))
  exact (fourierCoeff_later t f k).symm

theorem absorb_scale (c : ℂ) (f : C(AddCircle T, ℂ)) : F.absorb (c • f) = conj c • F.absorb f := by
  refine Eq.trans (congrArg F.modes.smear (funext fun k => ?_))
    (F.modes.smear_scale c _ (summable_fourierCoeff f))
  exact AddCircle.fourierCoeff_const_mul f c k

theorem absorb_turn (s : ℝ) (f : C(AddCircle T, ℂ)) :
    (observable F.unit).expOp s * F.absorb f * (observable F.unit).expOp (-s) =
      Complex.exp (-(Complex.I * s)) • F.absorb f := by
  have hc : conj (Complex.exp (Complex.I * s)) = Complex.exp (-(Complex.I * s)) := by
    rw [← Complex.exp_conj]
    simp
  have h := F.modes.turn_smear (c := fun _ => Complex.exp (Complex.I * s))
    (fun k => by rw [F.turn_unit s k, hc]) (summable_fourierCoeff f)
  refine h.trans ((F.modes.smear_scale _ _ (summable_fourierCoeff f)).trans ?_)
  rw [hc]
  rfl

theorem emit_turn (s : ℝ) (f : C(AddCircle T, ℂ)) (x : Fock) :
    (observable F.unit).expOp s (star (F.absorb f) x) =
      Complex.exp (Complex.I * s) • star (F.absorb f) ((observable F.unit).expOp s x) :=
  turn_star _ (F.absorb_turn s f) x

theorem emit_inner (f : C(AddCircle T, ℂ)) (x y : Fock) :
    inner ℂ (star (F.absorb f) x) y = inner ℂ x (F.absorb f y) := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

def onAll (A : Fock →L[ℂ] Fock) : (⊤ : Submodule ℂ Fock) →ₗ[ℂ] (⊤ : Submodule ℂ Fock) :=
  A.toLinearMap.restrict fun _ _ => trivial

def theory : ChargedTheory (AddCircle T) C(AddCircle T, ℂ) Fock where
  energy := observable F.cost
  charge := observable F.unit
  vacuum := nothing
  domain := ⊤
  place f := tsupport f
  emit f := onAll (star (F.absorb f))
  absorb f := onAll (F.absorb f)
  norm_vacuum := norm_nothing
  vacuum_mem := trivial
  dense_domain := dense_univ
  energy_vacuum := observable_nothing _
  charge_vacuum := observable_nothing _
  energy_charge t s x := ext_apply fun S => by
    rw [observable_apply, observable_apply, observable_apply, observable_apply]
    ring
  energy_mem _ _ _ := trivial
  charge_mem _ _ _ := trivial
  emit_adjoint f x y := F.emit_inner f x y
  emit_charge f s x := F.emit_turn s f x

theorem absorbAt_eq (t : ℝ) (f : C(AddCircle T, ℂ)) :
    F.theory.absorbAt t f = onAll (F.absorb (later t f)) := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  exact congrArg (fun A : Fock →L[ℂ] Fock => A x) (F.absorb_later t f)

theorem lowestEnergy : F.theory.LowestEnergy := by
  have h0 : total F.cost ⁻¹' Iio 0 = ∅ := eq_empty_of_forall_notMem fun S hS =>
    absurd hS (not_lt.mpr (Finset.sum_nonneg fun k _ => F.cost_nonneg k))
  have h1 : ((observable F.cost).proj (Iio 0) measurableSet_Iio).toClm = 0 :=
    (indicatorOp_congr h0 MeasurableSet.of_discrete MeasurableSet.empty).trans indicatorOp_empty
  refine ⟨0, ?_⟩
  change (observable F.cost).proj (Iio 0) measurableSet_Iio = OrthogonalProjection.zero
  generalize (observable F.cost).proj (Iio 0) measurableSet_Iio = P at h1 ⊢
  cases P
  cases h1
  rfl

theorem absorb_absorb (f g : C(AddCircle T, ℂ)) :
    F.absorb f * F.absorb g + F.absorb g * F.absorb f = 0 :=
  F.modes.smear_smear (summable_fourierCoeff f) (summable_fourierCoeff g)

theorem absorb_twice (f : C(AddCircle T, ℂ)) : F.absorb f * F.absorb f = 0 := by
  have h := F.absorb_absorb f f
  rw [← two_smul ℂ] at h
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

theorem absorb_emit (hw : ∀ k, F.modes.weight k = 1) {f g : C(AddCircle T, ℂ)}
    (h : ∀ x, f x = 0 ∨ g x = 0) :
    F.absorb f * star (F.absorb g) + star (F.absorb g) * F.absorb f = 0 := by
  have h0 : ∫ x, g x * conj (f x) ∂haarAddCircle = 0 := by
    refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
    rcases h x with h | h <;> simp [h]
  have h1 := hasSum_overlap f g
  rw [h0] at h1
  have h2 := F.modes.smear_star_smear (summable_fourierCoeff f) (summable_fourierCoeff g) (z := 0)
    (by simpa only [hw, Complex.ofReal_one, mul_one] using h1)
  rw [zero_smul] at h2
  exact h2

theorem speedLimit_of_full_weight (hw : ∀ k, F.modes.weight k = 1) : F.theory.SpeedLimit := by
  intro a b t hr
  have h : ∀ x, later t b x = 0 ∨ a x = 0 := fun x => by
    by_contra hne
    push Not at hne
    have h1 : b (x + t) ≠ 0 := fun h0 => hne.1 (by rw [later_apply, h0, mul_zero])
    have h2 := hr x (subset_tsupport _ hne.2) (x + t) (subset_tsupport _ h1)
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg] at h2
    exact absurd h2 (not_lt.mpr (QuotientAddGroup.norm_mk_le_norm))
  refine ⟨-1, ?_, ?_⟩
  · rw [absorbAt_eq, Units.neg_smul, one_smul]
    refine LinearMap.ext fun x => Subtype.ext ?_
    have h1 := congrArg (fun A : Fock →L[ℂ] Fock => A x) (F.absorb_emit hw h)
    exact eq_neg_of_add_eq_zero_left h1
  · rw [absorbAt_eq, Units.neg_smul, one_smul]
    refine LinearMap.ext fun x => Subtype.ext ?_
    have h1 := congrArg (fun A : Fock →L[ℂ] Fock => A x) (F.absorb_absorb (later t b) a)
    exact eq_neg_of_add_eq_zero_left h1

end RingField

namespace RingWorld

variable (T : ℝ)

def bump : C(AddCircle T, ℂ) := ⟨fun x => ((max 0 (T / 8 - ‖x‖) : ℝ) : ℂ), by fun_prop⟩

def farBump : C(AddCircle T, ℂ) :=
  (bump T).comp (ContinuousMap.addRight (-((T / 2 : ℝ) : AddCircle T)))

theorem tsupport_bump : tsupport (bump T) ⊆ Metric.closedBall 0 (T / 8) := by
  refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
  rw [mem_closedBall_zero_iff]
  by_contra h
  refine hx ?_
  change ((max 0 (T / 8 - ‖x‖) : ℝ) : ℂ) = 0
  rw [max_eq_left (by linarith [not_le.mp h]), Complex.ofReal_zero]

theorem tsupport_farBump :
    tsupport (farBump T) ⊆ Metric.closedBall ((T / 2 : ℝ) : AddCircle T) (T / 8) := by
  refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
  have h := tsupport_bump T
    (subset_tsupport _ (show bump T (x + -((T / 2 : ℝ) : AddCircle T)) ≠ 0 from hx))
  rwa [mem_closedBall_zero_iff, ← sub_eq_add_neg, ← dist_eq_norm] at h

theorem later_farBump : later (T / 2) (farBump T) =
    Complex.exp (Complex.I * ((T / 2 * freq T 0 : ℝ) : ℂ)) • bump T := by
  refine ContinuousMap.ext fun x => ?_
  rw [later_apply]
  change _ * bump T (x + ((T / 2 : ℝ) : AddCircle T) + -((T / 2 : ℝ) : AddCircle T)) = _
  rw [add_neg_cancel_right]
  rfl

variable [hT : Fact (0 < T)]

theorem bump_zero : bump T 0 ≠ 0 := by
  have := hT.out
  change ((max 0 (T / 8 - ‖(0 : AddCircle T)‖) : ℝ) : ℂ) ≠ 0
  rw [norm_zero, sub_zero, max_eq_right (by positivity)]
  exact_mod_cast (by positivity : T / 8 ≠ 0)

theorem fourierCoeff_bump : AddCircle.fourierCoeff (bump T) 0 ≠ 0 := by
  have h0 : AddCircle.fourierCoeff (bump T) 0 =
      ((∫ x : AddCircle T, max 0 (T / 8 - ‖x‖) ∂haarAddCircle : ℝ) : ℂ) := by
    refine Eq.trans ?_ integral_ofReal
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change AddCircle.fourier (-0) x • ((max 0 (T / 8 - ‖x‖) : ℝ) : ℂ) = _
    rw [neg_zero, AddCircle.fourier_zero, one_smul]
    rfl
  rw [h0, Complex.ofReal_ne_zero]
  have hc : Continuous fun x : AddCircle T => max 0 (T / 8 - ‖x‖) := by fun_prop
  refine (hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0)
    (HasCompactSupport.of_compactSpace _) (fun x => le_max_left _ _) fun h => ?_).ne'
  exact bump_zero T (congrArg Complex.ofReal h)

end RingWorld

assert_pure_kernel RingWorld.fourierCoeff_later
assert_pure_kernel RingWorld.hasSum_overlap
assert_pure_kernel RingField.absorbAt_eq
assert_pure_kernel RingField.lowestEnergy
assert_pure_kernel RingField.speedLimit_of_full_weight

end PhysProof.Antiparticles
