import PhysProof.Physics.Classical.Symplectic.ShadowHamiltonian
import PhysProof.Util.AssertPureKernel

/-! Symplectic Negative Controls — Euler blowup, RK4 non-symplecticity, and adaptive-step break. -/

namespace PhysProof.Symplectic

def explicitEulerHO (ω h : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  fun z => (z.1 + h * z.2, z.2 - h * ω ^ 2 * z.1)

noncomputable def rk4Step {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    (f : Q × Q → Q × Q) (h : ℝ) (z : Q × Q) : Q × Q :=
  let k₁ := f z
  let k₂ := f (z + (h / 2) • k₁)
  let k₃ := f (z + (h / 2) • k₂)
  let k₄ := f (z + h • k₃)
  z + (h / 6) • (k₁ + (2 : ℝ) • k₂ + (2 : ℝ) • k₃ + k₄)

noncomputable def rk4HO (ω h : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  rk4Step (fun z : ℝ × ℝ => (z.2, -(ω ^ 2 * z.1))) h

noncomputable def adaptiveStep (q : ℝ) : ℝ :=
  1 / 2 + q ^ 2 / 2

noncomputable def adaptiveStormerVerletHO (z : ℝ × ℝ) : ℝ × ℝ :=
  verletHO 1 (adaptiveStep z.1) z

theorem explicitEulerHO_energy_step (ω h : ℝ) (z : ℝ × ℝ) :
    hoEnergy ω (explicitEulerHO ω h z) = (1 + (h * ω) ^ 2) * hoEnergy ω z := by
  rcases z with ⟨q, p⟩
  simp only [hoEnergy, explicitEulerHO]
  ring

theorem explicitEulerHO_energy_iterate (ω h : ℝ) :
    ∀ (k : ℕ) (z : ℝ × ℝ),
      hoEnergy ω ((explicitEulerHO ω h)^[k] z) = (1 + (h * ω) ^ 2) ^ k * hoEnergy ω z
  | 0, _ => by simp
  | k + 1, z => by
      rw [Function.iterate_succ_apply', explicitEulerHO_energy_step,
        explicitEulerHO_energy_iterate ω h k z, pow_succ']
      ring

theorem explicitEulerHO_unit_energy_iterate (h : ℝ) (k : ℕ) (z : ℝ × ℝ) :
    hoEnergy 1 ((explicitEulerHO 1 h)^[k] z) = (1 + h ^ 2) ^ k * hoEnergy 1 z := by
  simpa only [mul_one] using explicitEulerHO_energy_iterate 1 h k z

theorem explicitEulerHO_energy_unbounded (ω h : ℝ) (hω : ω ≠ 0) (hh : h ≠ 0)
    (z : ℝ × ℝ) (hE : 0 < hoEnergy ω z) (M : ℝ) :
    ∃ k : ℕ, M < hoEnergy ω ((explicitEulerHO ω h)^[k] z) := by
  have hpos : 0 < (h * ω) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hh hω)
  obtain ⟨k, hk⟩ := exists_nat_gt ((M - hoEnergy ω z) / ((h * ω) ^ 2 * hoEnergy ω z))
  refine ⟨k, ?_⟩
  rw [explicitEulerHO_energy_iterate]
  have hbern : 1 + (k : ℝ) * (h * ω) ^ 2 ≤ (1 + (h * ω) ^ 2) ^ k :=
    one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ (h * ω) ^ 2) k
  have hden : 0 < (h * ω) ^ 2 * hoEnergy ω z := mul_pos hpos hE
  have hlt : M - hoEnergy ω z < (k : ℝ) * ((h * ω) ^ 2 * hoEnergy ω z) :=
    (div_lt_iff₀ hden).mp hk
  have hmul : (1 + (k : ℝ) * (h * ω) ^ 2) * hoEnergy ω z ≤
      (1 + (h * ω) ^ 2) ^ k * hoEnergy ω z :=
    mul_le_mul_of_nonneg_right hbern hE.le
  linarith

private lemma linear2D_hasFDerivAt (a b c d : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (fun w : ℝ × ℝ => (a * w.1 + b * w.2, c * w.1 + d * w.2))
      ((a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
  ((hasFDerivAt_fst.const_mul a).add (hasFDerivAt_snd.const_mul b)).prodMk
    ((hasFDerivAt_fst.const_mul c).add (hasFDerivAt_snd.const_mul d))

private lemma symplectic_2D_det_eq_one (a b c d : ℝ)
    (h : PreservesSymplecticForm
      ((a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ))) :
    a * d - b * c = 1 := by
  have h0 := h (1, 0) (0, 1)
  have h10 : ((a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)) (1, 0) =
      (a, c) := by
    ext <;> simp
  have h01 : ((a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 1) =
      (b, d) := by
    ext <;> simp
  rw [h10, h01] at h0
  simp only [canonicalSymplecticForm, RCLike.inner_apply, conj_trivial] at h0
  linarith

theorem explicitEulerHO_not_symplectic (ω h : ℝ) (hωh : h * ω ≠ 0) :
    ¬ IsSymplecticMap (explicitEulerHO ω h) := by
  intro hsymp
  have heq : explicitEulerHO ω h =
      (fun w : ℝ × ℝ => ((1 : ℝ) * w.1 + h * w.2, -(h * ω ^ 2) * w.1 + (1 : ℝ) * w.2)) := by
    funext ⟨q, p⟩; simp only [explicitEulerHO]; ext <;> ring
  have hd := linear2D_hasFDerivAt (1 : ℝ) h (-(h * ω ^ 2)) (1 : ℝ) (0, 0)
  rw [← heq] at hd
  have hpres := (hsymp (0, 0)).2
  rw [hd.fderiv] at hpres
  have hdet := symplectic_2D_det_eq_one 1 h (-(h * ω ^ 2)) 1 hpres
  have hsq : (h * ω) ^ 2 = 0 := by linarith
  exact hωh (sq_eq_zero_iff.mp hsq)

theorem rk4HO_eq (ω h q p : ℝ) :
    let x := h * ω
    rk4HO ω h (q, p) =
      ((1 - x ^ 2 / 2 + x ^ 4 / 24) * q + (h - h ^ 3 * ω ^ 2 / 6) * p,
       -(h * ω ^ 2 - h ^ 3 * ω ^ 4 / 6) * q + (1 - x ^ 2 / 2 + x ^ 4 / 24) * p) := by
  intro x
  simp only [rk4HO, rk4Step, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, x]
  ext <;> ring

theorem rk4HO_energy_step (ω h : ℝ) (z : ℝ × ℝ) :
    hoEnergy ω (rk4HO ω h z) =
      (1 - (h * ω) ^ 6 / 72 + (h * ω) ^ 8 / 576) * hoEnergy ω z := by
  rcases z with ⟨q, p⟩
  rw [rk4HO_eq]
  simp only [hoEnergy]
  ring

theorem rk4HO_energy_strict_decay (ω h : ℝ)
    (hpos : 0 < (h * ω) ^ 2) (hlt : (h * ω) ^ 2 < 8)
    (z : ℝ × ℝ) (hE : 0 < hoEnergy ω z) :
    hoEnergy ω (rk4HO ω h z) < hoEnergy ω z := by
  rw [rk4HO_energy_step]
  have hfac : 1 - (h * ω) ^ 6 / 72 + (h * ω) ^ 8 / 576 < 1 := by
    have h6 : 0 < ((h * ω) ^ 2) ^ 3 := pow_pos hpos 3
    have h8 : 0 < 8 - (h * ω) ^ 2 := by linarith
    have hprod : 0 < ((h * ω) ^ 2) ^ 3 * (8 - (h * ω) ^ 2) / 576 := by positivity
    nlinarith
  nlinarith

theorem rk4HO_not_symplectic (ω h : ℝ)
    (hpos : 0 < (h * ω) ^ 2) (hlt : (h * ω) ^ 2 < 8) :
    ¬ IsSymplecticMap (rk4HO ω h) := by
  intro hsymp
  set a : ℝ := 1 - (h * ω) ^ 2 / 2 + (h * ω) ^ 4 / 24
  set b : ℝ := h - h ^ 3 * ω ^ 2 / 6
  set c : ℝ := -(h * ω ^ 2 - h ^ 3 * ω ^ 4 / 6)
  have heq : rk4HO ω h = fun w : ℝ × ℝ => (a * w.1 + b * w.2, c * w.1 + a * w.2) := by
    funext ⟨q, p⟩
    exact rk4HO_eq ω h q p
  have hd : HasFDerivAt (rk4HO ω h)
      ((a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (c • ContinuousLinearMap.fst ℝ ℝ ℝ + a • ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 0) := by
    rw [heq]
    exact linear2D_hasFDerivAt a b c a (0, 0)
  have hpres := (hsymp (0, 0)).2
  rw [hd.fderiv] at hpres
  have hdet1 := symplectic_2D_det_eq_one a b c a hpres
  have hdet : a * a - b * c = 1 - (h * ω) ^ 6 / 72 + (h * ω) ^ 8 / 576 := by
    simp only [a, b, c]; ring
  have hfac : 1 - (h * ω) ^ 6 / 72 + (h * ω) ^ 8 / 576 < 1 := by
    have h6 : 0 < ((h * ω) ^ 2) ^ 3 := pow_pos hpos 3
    have h8 : 0 < 8 - (h * ω) ^ 2 := by linarith
    have hprod : 0 < ((h * ω) ^ 2) ^ 3 * (8 - (h * ω) ^ 2) / 576 := by positivity
    nlinarith
  linarith

theorem adaptiveStep_pos (q : ℝ) : 0 < adaptiveStep q := by
  unfold adaptiveStep
  positivity

theorem adaptiveStormerVerletHO_not_symplectic :
    ¬ IsSymplecticMap adaptiveStormerVerletHO := by
  intro hsymp
  set z₀ : ℝ × ℝ := (1, 1)
  have hfst : HasFDerivAt (fun w : ℝ × ℝ => w.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z₀ :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun w : ℝ × ℝ => w.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z₀ :=
    hasFDerivAt_snd
  have hh_val : adaptiveStep z₀.1 = 1 := by
    simp only [adaptiveStep, z₀]; norm_num
  have hh : HasFDerivAt (fun w : ℝ × ℝ => adaptiveStep w.1)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) z₀ := by
    have h1 : HasFDerivAt (fun w : ℝ × ℝ => w.1 ^ 2) _ z₀ := hfst.pow 2
    have h2 : HasFDerivAt (fun w : ℝ × ℝ => (1 / 2 : ℝ) + w.1 ^ 2 * (2 : ℝ)⁻¹) _ z₀ :=
      (hasFDerivAt_const (1 / 2 : ℝ) z₀).fun_add (h1.mul_const (2 : ℝ)⁻¹)
    have hfun : (fun w : ℝ × ℝ => adaptiveStep w.1) =
        fun w => (1 / 2 : ℝ) + w.1 ^ 2 * (2 : ℝ)⁻¹ := by
      funext w; simp only [adaptiveStep, div_eq_mul_inv]
    rw [hfun]
    refine h2.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨u, v⟩
    simp [z₀]
  have hh2 : HasFDerivAt (fun w : ℝ × ℝ => adaptiveStep w.1 ^ 2)
      ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) z₀ := by
    have h1 := hh.pow 2
    refine h1.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨u, v⟩
    simp [hh_val]
  have ha : HasFDerivAt (fun w : ℝ × ℝ => 1 - adaptiveStep w.1 ^ 2 / 2)
      ((-1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) z₀ := by
    have h1 := (hasFDerivAt_const (1 : ℝ) z₀).fun_sub (hh2.mul_const (2 : ℝ)⁻¹)
    have hfun : (fun w : ℝ × ℝ => 1 - adaptiveStep w.1 ^ 2 / 2) =
        fun w => 1 - adaptiveStep w.1 ^ 2 * (2 : ℝ)⁻¹ := by
      funext w; simp only [div_eq_mul_inv]
    rw [hfun]
    refine h1.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨u, v⟩
    simp
  have hb1 : HasFDerivAt (fun w : ℝ × ℝ => 1 - adaptiveStep w.1 ^ 2 / 4)
      ((-1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) z₀ := by
    have h1 := (hasFDerivAt_const (1 : ℝ) z₀).fun_sub (hh2.mul_const (4 : ℝ)⁻¹)
    have hfun : (fun w : ℝ × ℝ => 1 - adaptiveStep w.1 ^ 2 / 4) =
        fun w => 1 - adaptiveStep w.1 ^ 2 * (4 : ℝ)⁻¹ := by
      funext w; simp only [div_eq_mul_inv]
    rw [hfun]
    refine h1.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨u, v⟩
    simp
    ring
  have hq1 : HasFDerivAt (fun w : ℝ × ℝ => (adaptiveStormerVerletHO w).1)
      ((1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) z₀ := by
    have hfun : (fun w : ℝ × ℝ => (adaptiveStormerVerletHO w).1) =
        fun w => (1 - adaptiveStep w.1 ^ 2 / 2) * w.1 + adaptiveStep w.1 * w.2 := by
      funext ⟨q, p⟩
      simp only [adaptiveStormerVerletHO, verletHO_eq, mul_one]
    rw [hfun]
    have hsum := (ha.fun_mul hfst).fun_add (hh.fun_mul hsnd)
    refine hsum.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨u, v⟩
    simp [z₀, hh_val]
    ring
  have hp1 : HasFDerivAt (fun w : ℝ × ℝ => (adaptiveStormerVerletHO w).2)
      ((-2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) z₀ := by
    have hfun : (fun w : ℝ × ℝ => (adaptiveStormerVerletHO w).2) =
        fun w => -(adaptiveStep w.1 * (1 - adaptiveStep w.1 ^ 2 / 4) * w.1) +
          (1 - adaptiveStep w.1 ^ 2 / 2) * w.2 := by
      funext ⟨q, p⟩
      simp only [adaptiveStormerVerletHO, verletHO_eq, mul_one, one_pow]
      ring
    rw [hfun]
    have hsum := (((hh.fun_mul hb1).fun_mul hfst).neg).fun_add (ha.fun_mul hsnd)
    refine hsum.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨u, v⟩
    simp [z₀, hh_val]
    ring
  have hd := hq1.prodMk hp1
  have hpres := (hsymp z₀).2
  rw [hd.fderiv] at hpres
  have hdet := symplectic_2D_det_eq_one (1 / 2 : ℝ) (1 : ℝ) (-2 : ℝ) (1 / 2 : ℝ) hpres
  norm_num at hdet

end PhysProof.Symplectic

namespace PhysProof.Symplectic
assert_pure_kernel explicitEulerHO_energy_step
assert_pure_kernel explicitEulerHO_energy_iterate
assert_pure_kernel explicitEulerHO_unit_energy_iterate
assert_pure_kernel explicitEulerHO_energy_unbounded
assert_pure_kernel explicitEulerHO_not_symplectic
assert_pure_kernel rk4HO_eq
assert_pure_kernel rk4HO_energy_step
assert_pure_kernel rk4HO_energy_strict_decay
assert_pure_kernel rk4HO_not_symplectic
assert_pure_kernel adaptiveStep_pos
assert_pure_kernel adaptiveStormerVerletHO_not_symplectic
end PhysProof.Symplectic
