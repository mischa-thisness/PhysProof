import PhysProof.Analysis.UnboundedOperator.MeasurableMapPVMOnL2

/-! Modes Of A Fermi Field — Filling or emptying one mode is a bounded operation, and operations on different modes anticommute. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ComplexConjugate Topology

namespace PhysProof.Antiparticles

namespace RingWorld
open UnboundedOperator MeasurableMapPVMOnL2

abbrev Fock : Type := Lp ℂ 2 (Measure.count : Measure (Finset ℤ))

theorem everywhere {P : Finset ℤ → Prop} (h : ∀ᵐ S ∂(Measure.count : Measure (Finset ℤ)), P S)
    (S : Finset ℤ) : P S := by
  rw [Measure.ae_count_iff] at h
  exact h S

theorem ext_apply {x y : Fock} (h : ∀ S, x S = y S) : x = y := Lp.ext (ae_of_all _ h)

theorem add_apply (x y : Fock) (S : Finset ℤ) : (x + y) S = x S + y S :=
  everywhere (Lp.coeFn_add x y) S

theorem smul_apply (c : ℂ) (x : Fock) (S : Finset ℤ) : (c • x) S = c * x S :=
  everywhere (Lp.coeFn_smul c x) S

theorem zero_apply (S : Finset ℤ) : (0 : Fock) S = 0 := everywhere (Lp.coeFn_zero ℂ 2 _) S

section toggle

def toggle (k : ℤ) (S : Finset ℤ) : Finset ℤ := if k ∈ S then S.erase k else insert k S

theorem self_mem_toggle (k : ℤ) (S : Finset ℤ) : k ∈ toggle k S ↔ k ∉ S := by
  by_cases h : k ∈ S <;> simp [toggle, h]

theorem mem_toggle_of_ne {j k : ℤ} (h : j ≠ k) (S : Finset ℤ) : j ∈ toggle k S ↔ j ∈ S := by
  by_cases hk : k ∈ S <;> simp [toggle, hk, h]

theorem toggle_toggle (k : ℤ) (S : Finset ℤ) : toggle k (toggle k S) = S := by
  ext j
  by_cases h : j = k
  · subst h
    rw [self_mem_toggle, self_mem_toggle, not_not]
  · rw [mem_toggle_of_ne h, mem_toggle_of_ne h]

theorem toggle_comm (j k : ℤ) (S : Finset ℤ) : toggle j (toggle k S) = toggle k (toggle j S) := by
  by_cases h : j = k
  · rw [h]
  · ext i
    by_cases hj : i = j
    · subst hj
      rw [self_mem_toggle, mem_toggle_of_ne h, mem_toggle_of_ne h, self_mem_toggle]
    · by_cases hk : i = k
      · subst hk
        rw [mem_toggle_of_ne hj, self_mem_toggle, self_mem_toggle, mem_toggle_of_ne hj]
      · rw [mem_toggle_of_ne hj, mem_toggle_of_ne hk, mem_toggle_of_ne hk, mem_toggle_of_ne hj]

def sign (k : ℤ) (S : Finset ℤ) : ℂ := ∏ i ∈ S, if i < k then -1 else 1

theorem sign_toggle (j k : ℤ) (S : Finset ℤ) :
    sign k (toggle j S) = (if j < k then -1 else 1) * sign k S := by
  by_cases h : j ∈ S
  · rw [toggle, ite_eq_left h, sign, sign, ← Finset.mul_prod_erase S _ h, ← mul_assoc]
    split_ifs <;> norm_num
  · rw [toggle, ite_eq_right h, sign, sign, Finset.prod_insert h]

theorem sign_mul_self (k : ℤ) (S : Finset ℤ) : sign k S * sign k S = 1 := by
  rw [sign, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => by split_ifs <;> norm_num

theorem conj_sign (k : ℤ) (S : Finset ℤ) : conj (sign k S) = sign k S := by
  rw [sign, map_prod]
  exact Finset.prod_congr rfl fun i _ => by split_ifs <;> simp

theorem norm_sign (k : ℤ) (S : Finset ℤ) : ‖sign k S‖ = 1 := by
  rw [sign, norm_prod]
  exact Finset.prod_eq_one fun i _ => by split_ifs <;> simp

def total (w : ℤ → ℝ) (S : Finset ℤ) : ℝ := ∑ k ∈ S, w k

theorem total_toggle_of_notMem (w : ℤ → ℝ) {k : ℤ} {S : Finset ℤ} (h : k ∉ S) :
    total w (toggle k S) = total w S + w k := by
  rw [toggle, ite_eq_right h, total, Finset.sum_insert h, add_comm]
  rfl

theorem total_toggle_of_mem (w : ℤ → ℝ) {k : ℤ} {S : Finset ℤ} (h : k ∈ S) :
    total w (toggle k S) = total w S - w k := by
  have h1 := total_toggle_of_notMem w ((self_mem_toggle k S).not.mpr (not_not.mpr h))
  rw [toggle_toggle] at h1
  rw [h1, add_sub_cancel_right]

def toggleEquiv (k : ℤ) : Finset ℤ ≃ᵐ Finset ℤ where
  toFun := toggle k
  invFun := toggle k
  left_inv := toggle_toggle k
  right_inv := toggle_toggle k
  measurable_toFun := Measurable.of_discrete
  measurable_invFun := Measurable.of_discrete

theorem measurePreserving_toggle (k : ℤ) :
    MeasurePreserving (toggleEquiv k) (Measure.count : Measure (Finset ℤ)) Measure.count := by
  refine ⟨Measurable.of_discrete, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply Measurable.of_discrete hs, Measure.count_apply MeasurableSet.of_discrete,
    Measure.count_apply hs, Set.encard_preimage_of_bijective (toggleEquiv k).bijective]

end toggle

section modes

def move (k : ℤ) : Fock →L[ℂ] Fock :=
  (Lp.compMeasurePreservingₗᵢ ℂ (toggleEquiv k)
    (measurePreserving_toggle k)).toContinuousLinearMap

theorem move_apply (k : ℤ) (x : Fock) (S : Finset ℤ) : move k x S = x (toggle k S) :=
  everywhere (Lp.coeFn_compMeasurePreserving x (measurePreserving_toggle k)) S

def scale (φ : Finset ℤ → ℂ) (h : ∀ S, ‖φ S‖ ≤ 1) : Fock →L[ℂ] Fock :=
  mulL2 Measurable.of_discrete (ae_of_all _ h) zero_le_one

theorem scale_apply (φ : Finset ℤ → ℂ) (h : ∀ S, ‖φ S‖ ≤ 1) (x : Fock) (S : Finset ℤ) :
    scale φ h x S = φ S * x S := everywhere (mulL2_coeFn _ _ _ x) S

def lower (k : ℤ) : Fock →L[ℂ] Fock :=
  scale (fun S => if k ∈ S then 0 else sign k S)
    (fun S => by split_ifs <;> simp [norm_sign]) ∘L move k

def raise (k : ℤ) : Fock →L[ℂ] Fock :=
  scale (fun S => if k ∈ S then sign k S else 0)
    (fun S => by split_ifs <;> simp [norm_sign]) ∘L move k

theorem lower_apply (k : ℤ) (x : Fock) (S : Finset ℤ) :
    lower k x S = if k ∈ S then 0 else sign k S * x (toggle k S) := by
  rw [lower, ContinuousLinearMap.comp_apply, scale_apply, move_apply, ite_mul, zero_mul]

theorem raise_apply (k : ℤ) (x : Fock) (S : Finset ℤ) :
    raise k x S = if k ∈ S then sign k S * x (toggle k S) else 0 := by
  rw [raise, ContinuousLinearMap.comp_apply, scale_apply, move_apply, ite_mul, zero_mul]

theorem star_lower (k : ℤ) : star (lower k) = raise k := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y => ?_).symm
  rw [L2.inner_def, L2.inner_def, ← (measurePreserving_toggle k).integral_comp']
  refine integral_congr_ae (ae_of_all _ fun S => ?_)
  change inner ℂ (raise k x (toggle k S)) (y (toggle k S)) = inner ℂ (x S) (lower k y S)
  rw [raise_apply, lower_apply, toggle_toggle, sign_toggle, ite_eq_right (lt_irrefl k), one_mul]
  by_cases h : k ∈ S
  · rw [ite_eq_right ((self_mem_toggle k S).not.mpr (not_not.mpr h)), ite_eq_left h,
      inner_zero_left, inner_zero_right]
  · rw [ite_eq_left ((self_mem_toggle k S).mpr h), ite_eq_right h]
    simp only [RCLike.inner_apply, map_mul, conj_sign]
    ring

theorem star_raise (k : ℤ) : star (raise k) = lower k := by rw [← star_lower, star_star]

theorem opposite_signs {j k : ℤ} (h : j ≠ k) (S : Finset ℤ) (z : ℂ) :
    sign j S * (sign k (toggle j S) * z) + sign k S * (sign j (toggle k S) * z) = 0 := by
  rw [sign_toggle, sign_toggle]
  rcases lt_or_gt_of_ne h with h1 | h1
  · rw [ite_eq_left h1, ite_eq_right (not_lt.mpr h1.le)]
    ring
  · rw [ite_eq_right (not_lt.mpr h1.le), ite_eq_left h1]
    ring

theorem lower_raise (j k : ℤ) :
    lower j * raise k + raise k * lower j = if j = k then 1 else 0 := by
  refine ContinuousLinearMap.ext fun x => ext_apply fun S => ?_
  refine (add_apply _ _ S).trans ?_
  change lower j (raise k x) S + raise k (lower j x) S = _
  rw [lower_apply, raise_apply, raise_apply, lower_apply]
  by_cases h : j = k
  · subst h
    rw [ite_eq_left rfl, toggle_toggle, sign_toggle, ite_eq_right (lt_irrefl j), one_mul]
    change _ = x S
    by_cases hS : j ∈ S
    · rw [ite_eq_left hS, ite_eq_left hS, zero_add,
        ite_eq_right ((self_mem_toggle j S).not.mpr (not_not.mpr hS)), ← mul_assoc,
        sign_mul_self, one_mul]
    · rw [ite_eq_right hS, ite_eq_right hS, ite_eq_left ((self_mem_toggle j S).mpr hS), add_zero,
        ← mul_assoc, sign_mul_self, one_mul]
  · rw [ite_eq_right h]
    change _ = (0 : Fock) S
    rw [zero_apply]
    simp only [mem_toggle_of_ne h, mem_toggle_of_ne (Ne.symm h)]
    by_cases hj : j ∈ S <;> by_cases hk : k ∈ S <;> simp only [hj, hk, ite_true, ite_false,
      mul_zero, add_zero]
    rw [toggle_comm j k]
    exact opposite_signs h S _

theorem lower_lower (j k : ℤ) : lower j * lower k + lower k * lower j = 0 := by
  refine ContinuousLinearMap.ext fun x => ext_apply fun S => ?_
  refine (add_apply _ _ S).trans ?_
  change lower j (lower k x) S + lower k (lower j x) S = (0 : Fock) S
  rw [lower_apply, lower_apply, lower_apply, lower_apply, zero_apply]
  by_cases h : j = k
  · subst h
    by_cases hS : j ∈ S <;> simp [hS, self_mem_toggle]
  · simp only [mem_toggle_of_ne h, mem_toggle_of_ne (Ne.symm h)]
    by_cases hj : j ∈ S <;> by_cases hk : k ∈ S <;> simp only [hj, hk, ite_true, ite_false,
      mul_zero, add_zero]
    rw [toggle_comm j k]
    exact opposite_signs h S _

theorem raise_raise (j k : ℤ) : raise j * raise k + raise k * raise j = 0 := by
  have h := congrArg star (lower_lower j k)
  rw [star_add, star_mul, star_mul, star_lower, star_lower, star_zero, add_comm] at h
  exact h

def observable (w : ℤ → ℝ) : BorelPVM Fock := borelPVM (total w) Measurable.of_discrete

theorem observable_apply (w : ℤ → ℝ) (t : ℝ) (x : Fock) (S : Finset ℤ) :
    (observable w).expOp t x S = Complex.exp (Complex.I * ((t * total w S : ℝ) : ℂ)) * x S := by
  rw [observable, expOp_eq_phaseL2]
  exact everywhere (phaseL2_coeFn _ Measurable.of_discrete t x) S

theorem turn_lower (w : ℤ → ℝ) (t : ℝ) (k : ℤ) :
    (observable w).expOp t * lower k * (observable w).expOp (-t) =
      Complex.exp (-(Complex.I * ((t * w k : ℝ) : ℂ))) • lower k := by
  refine ContinuousLinearMap.ext fun x => ext_apply fun S => ?_
  change (observable w).expOp t (lower k ((observable w).expOp (-t) x)) S =
    (Complex.exp (-(Complex.I * ((t * w k : ℝ) : ℂ))) • lower k x) S
  rw [smul_apply, observable_apply, lower_apply, lower_apply, observable_apply]
  by_cases h : k ∈ S
  · rw [ite_eq_left h, ite_eq_left h, mul_zero, mul_zero]
  · rw [ite_eq_right h, ite_eq_right h, total_toggle_of_notMem w h]
    have he : Complex.exp (Complex.I * ((t * total w S : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((-t * (total w S + w k) : ℝ) : ℂ)) =
          Complex.exp (-(Complex.I * ((t * w k : ℝ) : ℂ))) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [← he]
    ring

theorem turn_raise (w : ℤ → ℝ) (t : ℝ) (k : ℤ) :
    (observable w).expOp t * raise k * (observable w).expOp (-t) =
      Complex.exp (Complex.I * ((t * w k : ℝ) : ℂ)) • raise k := by
  have h := congrArg star (turn_lower w t k)
  rw [star_mul, star_mul, star_smul, star_lower, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.star_eq_adjoint, BorelPVM.expOp_adjoint, BorelPVM.expOp_adjoint, neg_neg,
    ← mul_assoc] at h
  rw [h]
  congr 1
  change conj _ = _
  rw [← Complex.exp_conj]
  simp

end modes

end RingWorld

assert_pure_kernel RingWorld.lower_raise
assert_pure_kernel RingWorld.turn_raise

end PhysProof.Antiparticles
