import PhysProof.Physics.QFT.Axioms.CausalStructure
import PhysProof.Foundations.Convention
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Minkowski is a causal order — The proof that flat spacetime's causal relation really is a HasCausalOrder — reflexive and transitive. -/

namespace PhysProof

theorem lorentzInner_apply (x y : Fin 4 → ℝ) :
    lorentzInner x y = -(x 0 * y 0) + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  have h1 : ((1 : Fin 4) = 0) = False := by decide
  have h2 : ((2 : Fin 4) = 0) = False := by decide
  have h3 : ((3 : Fin 4) = 0) = False := by decide
  simp only [lorentzInner, minkowskiMetric, Matrix.mulVec_diagonal, dotProduct,
    Fin.sum_univ_four, h1, h2, h3, if_false, if_true, eq_self_iff_true]
  ring

def FuturePointingCausal (u : Fin 4 → ℝ) : Prop :=
  0 ≤ u 0 ∧ lorentzInner u u ≤ 0

theorem lorentzInner_nonpos_of_futureCausal {u v : Fin 4 → ℝ}
    (hu : FuturePointingCausal u) (hv : FuturePointingCausal v) :
    lorentzInner u v ≤ 0 := by
  obtain ⟨hu0, huc⟩ := hu
  obtain ⟨hv0, hvc⟩ := hv
  rw [lorentzInner_apply] at huc hvc ⊢
  nlinarith [sq_nonneg (u 1 * v 2 - u 2 * v 1), sq_nonneg (u 1 * v 3 - u 3 * v 1),
    sq_nonneg (u 2 * v 3 - u 3 * v 2), sq_nonneg (u 1 * v 1 + u 2 * v 2 + u 3 * v 3),
    mul_nonneg hu0 hv0, sq_nonneg (u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3),
    sq_nonneg (u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3)]

def MinkowskiPrecedes (x y : Fin 4 → ℝ) : Prop :=
  x 0 ≤ y 0 ∧ lorentzInner (y - x) (y - x) ≤ 0

theorem minkowskiPrecedes_refl (x : Fin 4 → ℝ) : MinkowskiPrecedes x x := by
  refine ⟨le_refl _, ?_⟩
  simp [lorentzInner_apply]

theorem futurePointingCausal_sub {x y : Fin 4 → ℝ} (h : MinkowskiPrecedes x y) :
    FuturePointingCausal (y - x) := by
  refine ⟨?_, h.2⟩
  have := h.1
  simp only [Pi.sub_apply]
  linarith

theorem minkowskiPrecedes_trans {x y z : Fin 4 → ℝ}
    (hxy : MinkowskiPrecedes x y) (hyz : MinkowskiPrecedes y z) :
    MinkowskiPrecedes x z := by
  refine ⟨le_trans hxy.1 hyz.1, ?_⟩
  have hcross := lorentzInner_nonpos_of_futureCausal
    (futurePointingCausal_sub hxy) (futurePointingCausal_sub hyz)
  have h1 := hxy.2
  have h2 := hyz.2
  rw [lorentzInner_apply] at hcross h1 h2 ⊢
  simp only [Pi.sub_apply] at hcross h1 h2 ⊢
  nlinarith [hcross, h1, h2]

instance : HasCausalOrder (Fin 4 → ℝ) where
  causallyPrecedes := MinkowskiPrecedes
  refl := minkowskiPrecedes_refl
  trans := minkowskiPrecedes_trans

example : causallyPrecedes (0 : Fin 4 → ℝ) ![1, 0, 0, 0] := by
  refine ⟨by norm_num, ?_⟩
  rw [lorentzInner_apply]
  norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]

theorem spacelikeSeparated_spatial_displacement :
    SpacelikeSeparated (0 : Fin 4 → ℝ) ![0, 1, 0, 0] := by
  constructor
  · rintro ⟨-, hc⟩
    rw [lorentzInner_apply] at hc
    norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      Matrix.head_cons] at hc
  · rintro ⟨-, hc⟩
    rw [lorentzInner_apply] at hc
    norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      Matrix.head_cons] at hc

structure IsLorentzMap (L : (Fin 4 → ℝ) → (Fin 4 → ℝ)) : Prop where
  map_sub : ∀ x y, L (x - y) = L x - L y
  map_inner : ∀ x y, lorentzInner (L x) (L y) = lorentzInner x y

theorem isLorentzMap_id : IsLorentzMap (id : (Fin 4 → ℝ) → (Fin 4 → ℝ)) where
  map_sub _ _ := rfl
  map_inner _ _ := rfl

theorem isLorentzMap_neg : IsLorentzMap (fun x : Fin 4 → ℝ => -x) where
  map_sub x y := by
    funext i; simp only [Pi.neg_apply, Pi.sub_apply]; ring
  map_inner x y := by
    simp only [lorentzInner_apply, Pi.neg_apply]; ring

noncomputable def boostX (η : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![Real.cosh η * x 0 + Real.sinh η * x 1, Real.sinh η * x 0 + Real.cosh η * x 1, x 2, x 3]

theorem isLorentzMap_boostX (η : ℝ) : IsLorentzMap (boostX η) where
  map_sub x y := by
    funext i
    fin_cases i <;> simp [boostX] <;> ring
  map_inner x y := by
    simp only [lorentzInner_apply, boostX, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
    linear_combination (x 1 * y 1 - x 0 * y 0) * Real.cosh_sq_sub_sinh_sq η

def IsOrthochronous (L : (Fin 4 → ℝ) → (Fin 4 → ℝ)) : Prop :=
  ∀ u, FuturePointingCausal u → 0 ≤ (L u) 0

theorem isOrthochronous_id : IsOrthochronous (id : (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
  fun _ hu => hu.1

theorem isOrthochronous_boostX (η : ℝ) : IsOrthochronous (boostX η) := by
  intro u hu
  obtain ⟨hu0, huc⟩ := hu
  rw [lorentzInner_apply] at huc
  simp only [boostX, Matrix.cons_val_zero]
  have hcs := Real.cosh_sq_sub_sinh_sq η
  have hc := Real.cosh_pos η
  by_contra hneg
  push_neg at hneg
  nlinarith [sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3), sq_nonneg (Real.sinh η),
    mul_pos hc hc, sq_nonneg (Real.cosh η * u 0 + Real.sinh η * u 1),
    sq_nonneg (Real.sinh η * u 0 + Real.cosh η * u 1),
    mul_nonneg hc.le hu0, sq_nonneg (Real.cosh η * u 1 + Real.sinh η * u 0)]

theorem minkowskiPrecedes_lorentz_invariant {L : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hL : IsLorentzMap L) (hO : IsOrthochronous L) {x y : Fin 4 → ℝ}
    (h : MinkowskiPrecedes x y) : MinkowskiPrecedes (L x) (L y) := by
  have hfc : FuturePointingCausal (y - x) := futurePointingCausal_sub h
  constructor
  · have hpos := hO _ hfc
    rw [hL.map_sub] at hpos
    simp only [Pi.sub_apply] at hpos
    linarith
  · rw [← hL.map_sub, hL.map_inner]
    exact h.2

theorem minkowskiPrecedes_translation_invariant (a : Fin 4 → ℝ) {x y : Fin 4 → ℝ}
    (h : MinkowskiPrecedes x y) : MinkowskiPrecedes (x + a) (y + a) := by
  constructor
  · simp only [Pi.add_apply]
    linarith [h.1]
  · have hdiff : (y + a) - (x + a) = y - x := by
      funext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [hdiff]
    exact h.2

theorem timeReversal_preserves_form_but_reverses_order :
    (∀ x y : Fin 4 → ℝ, lorentzInner (-x) (-y) = lorentzInner x y) ∧
    ¬ MinkowskiPrecedes (-(0 : Fin 4 → ℝ)) (-(![1, 0, 0, 0] : Fin 4 → ℝ)) := by
  constructor
  · intro x y
    simp only [lorentzInner_apply, Pi.neg_apply]
    ring
  · rintro ⟨ht, -⟩
    simp only [Pi.neg_apply, Pi.zero_apply, neg_zero] at ht
    norm_num [Matrix.cons_val_zero] at ht

assert_no_sorry MinkowskiPrecedes
assert_no_sorry FuturePointingCausal
assert_pure_kernel lorentzInner_apply
assert_pure_kernel lorentzInner_nonpos_of_futureCausal
assert_pure_kernel minkowskiPrecedes_refl
assert_pure_kernel minkowskiPrecedes_trans
assert_pure_kernel spacelikeSeparated_spatial_displacement
assert_pure_kernel minkowskiPrecedes_lorentz_invariant
assert_pure_kernel minkowskiPrecedes_translation_invariant
assert_pure_kernel timeReversal_preserves_form_but_reverses_order
assert_no_sorry isLorentzMap_id
assert_pure_kernel isLorentzMap_id
assert_no_sorry isLorentzMap_neg
assert_pure_kernel isLorentzMap_neg
assert_no_sorry isLorentzMap_boostX
assert_pure_kernel isLorentzMap_boostX
assert_no_sorry isOrthochronous_id
assert_pure_kernel isOrthochronous_id
assert_no_sorry isOrthochronous_boostX
assert_pure_kernel isOrthochronous_boostX

end PhysProof
