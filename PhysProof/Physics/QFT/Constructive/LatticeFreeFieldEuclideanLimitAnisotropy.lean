import PhysProof.Linter
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import PhysProof.Physics.QFT.Constructive.LatticeFreeFieldEuclideanLimit

/-! Lattice Free Field, Anisotropy — At a fixed lattice spacing the two-point form keeps the signed coordinate permutations, but in two dimensions some isometry changes it. -/

noncomputable section

namespace PhysProof.LatticeFreeField

open MeasureTheory Filter Topology Real
open scoped FourierTransform SchwartzMap

variable {d : ℕ} {a m : ℝ}

def signedPermutation (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool) : Space d ≃ₗᵢ[ℝ] Space d :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).trans
    (LinearIsometryEquiv.piLpCongrRight 2 fun i =>
      if ε i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

theorem signedPermutation_apply (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool) (p : Space d)
    (i : Fin d) :
    signedPermutation σ ε p i = if ε i then -p (σ.symm i) else p (σ.symm i) := by
  have h : signedPermutation σ ε p i =
      (if ε i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ :
        ℝ ≃ₗᵢ[ℝ] ℝ) (p (σ.symm i)) := rfl
  rw [h]
  split_ifs <;> simp

theorem latticeSymbol_signedPermutation (a : ℝ) (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool)
    (p : Space d) : latticeSymbol a (signedPermutation σ ε p) = latticeSymbol a p := by
  have h : ∀ i, 2 / a ^ 2 * (1 - Real.cos (a * signedPermutation σ ε p i)) =
      2 / a ^ 2 * (1 - Real.cos (a * p (σ.symm i))) := fun i => by
    rw [signedPermutation_apply]
    split_ifs
    · rw [mul_neg, Real.cos_neg]
    · rfl
  simp only [latticeSymbol, h]
  exact Equiv.sum_comp σ.symm fun i => 2 / a ^ 2 * (1 - Real.cos (a * p i))

theorem signedPermutation_mem_zone_iff (a : ℝ) (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool)
    (p : Space d) : signedPermutation σ ε p ∈ brillouinZone d a ↔ p ∈ brillouinZone d a := by
  have h : ∀ i, |signedPermutation σ ε p i| = |p (σ.symm i)| := fun i => by
    rw [signedPermutation_apply]
    split_ifs
    · rw [abs_neg]
    · rfl
  simp only [brillouinZone, Set.mem_setOf_eq, h]
  exact ⟨fun h2 i => by simpa using h2 (σ i), fun h2 i => h2 (σ.symm i)⟩

theorem latticeWeight_signedPermutation (a m : ℝ) (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool)
    (p : Space d) : latticeWeight a m (signedPermutation σ ε p) = latticeWeight a m p := by
  by_cases h : p ∈ brillouinZone d a
  · rw [latticeWeight, latticeWeight, Set.indicator_of_mem h,
      Set.indicator_of_mem ((signedPermutation_mem_zone_iff a σ ε p).mpr h),
      latticeSymbol_signedPermutation]
  · rw [latticeWeight, latticeWeight, Set.indicator_of_notMem h,
      Set.indicator_of_notMem ((signedPermutation_mem_zone_iff a σ ε p).not.mpr h)]

theorem latticeTwoPoint_comp_isometry (a m : ℝ) (R : Space d ≃ₗᵢ[ℝ] Space d)
    (f g : Space d → ℂ) :
    latticeTwoPoint a m (f ∘ R) (g ∘ R) =
      ∫ ξ : Space d, (latticeWeight a m ((2 * π) • ξ) : ℂ) * (𝓕 f (-R ξ) * 𝓕 g (R ξ)) := by
  unfold latticeTwoPoint
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [Real.fourier_comp_linearIsometry, map_neg]

theorem latticeTwoPoint_change_variable (a m : ℝ) (R : Space d ≃ₗᵢ[ℝ] Space d)
    (f g : Space d → ℂ) :
    latticeTwoPoint a m f g =
      ∫ ξ : Space d, (latticeWeight a m ((2 * π) • R ξ) : ℂ) * (𝓕 f (-R ξ) * 𝓕 g (R ξ)) :=
  (R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding
    fun ξ : Space d => (latticeWeight a m ((2 * π) • ξ) : ℂ) * (𝓕 f (-ξ) * 𝓕 g ξ)).symm

theorem latticeTwoPoint_hypercubic_invariant (a m : ℝ) (σ : Equiv.Perm (Fin d))
    (ε : Fin d → Bool) (f g : Space d → ℂ) :
    latticeTwoPoint a m (f ∘ signedPermutation σ ε) (g ∘ signedPermutation σ ε) =
      latticeTwoPoint a m f g := by
  rw [latticeTwoPoint_comp_isometry, latticeTwoPoint_change_variable a m (signedPermutation σ ε)]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only
  rw [← map_smul, latticeWeight_signedPermutation]

theorem latticeWeight_continuousAt (hm : 0 < m) {p : Space d} (hp : ∀ i, |p i| < π / a) :
    ContinuousAt (latticeWeight a m) p := by
  have hopen : IsOpen {q : Space d | ∀ i, |q i| < π / a} := by
    simp only [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  have h1 : ContinuousAt (fun q : Space d => (latticeSymbol a q + m ^ 2)⁻¹) p := by
    have h2 := latticeSymbol_nonneg a p
    exact ((continuous_latticeSymbol a).add continuous_const).continuousAt.inv₀
      (by positivity : latticeSymbol a p + m ^ 2 ≠ 0)
  refine h1.congr ?_
  filter_upwards [hopen.mem_nhds hp] with q hq
  have hq' : q ∈ brillouinZone d a := fun i => (hq i).le
  rw [latticeWeight, Set.indicator_of_mem hq']

theorem latticeWeight_eq_of_invariant (hm : 0 < m) (R : Space d ≃ₗᵢ[ℝ] Space d)
    (h : ∀ f g : 𝓢(Space d, ℂ), latticeTwoPoint a m (f ∘ R) (g ∘ R) = latticeTwoPoint a m f g)
    {ξ : Space d} (h1 : ContinuousAt (latticeWeight a m) ((2 * π) • ξ))
    (h2 : ContinuousAt (latticeWeight a m) ((2 * π) • R ξ)) :
    latticeWeight a m ((2 * π) • R ξ) = latticeWeight a m ((2 * π) • ξ) := by
  let D : Space d → ℝ := fun η =>
    latticeWeight a m ((2 * π) • R η) - latticeWeight a m ((2 * π) • η)
  by_contra hne
  have hD0 : D ξ ≠ 0 := sub_ne_zero.mpr hne
  have hDc : ContinuousAt (fun η => D ξ * D η) ξ := by
    have c1 : ContinuousAt (fun η : Space d => latticeWeight a m ((2 * π) • R η)) ξ :=
      ContinuousAt.comp (f := fun η : Space d => (2 * π) • R η) h2
        (by fun_prop : Continuous fun η : Space d => (2 * π) • R η).continuousAt
    have c2 : ContinuousAt (fun η : Space d => latticeWeight a m ((2 * π) • η)) ξ :=
      ContinuousAt.comp (f := fun η : Space d => (2 * π) • η) h1
        (by fun_prop : Continuous fun η : Space d => (2 * π) • η).continuousAt
    exact continuousAt_const.mul (c1.sub c2)
  have hpos : 0 < D ξ * D ξ := mul_self_pos.mpr hD0
  have hev : ∀ᶠ η in 𝓝 ξ, D ξ * D ξ / 2 < D ξ * D η :=
    hDc.eventually (lt_mem_nhds (by linarith))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  let b : ContDiffBump (R ξ) := ⟨r / 2, r, by linarith, by linarith⟩
  have hbs : HasCompactSupport fun x => ((b x : ℝ) : ℂ) :=
    b.hasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero
  have hbc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x => ((b x : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  let φ : 𝓢(Space d, ℂ) := hbs.toSchwartzMap hbc
  have hφ : ∀ x, φ x = ((b x : ℝ) : ℂ) := fun x => rfl
  have hg : ∀ x, 𝓕 ((𝓕⁻ φ : 𝓢(Space d, ℂ)) : Space d → ℂ) x = φ x := fun x => by
    rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
  have hf : ∀ x, 𝓕 ((𝓕 φ : 𝓢(Space d, ℂ)) : Space d → ℂ) (-x) = φ x := fun x => by
    rw [← Real.fourierInv_eq_fourier_neg, ← SchwartzMap.fourierInv_coe,
      FourierTransform.fourierInv_fourier_eq]
  have key := h (𝓕 φ) (𝓕⁻ φ)
  rw [latticeTwoPoint_comp_isometry, latticeTwoPoint_change_variable a m R] at key
  simp only [hf, hg, hφ, ← Complex.ofReal_mul, integral_complex_ofReal] at key
  have key2 := Complex.ofReal_injective key
  have hint : Integrable fun η : Space d => b (R η) * b (R η) :=
    ((b.continuous.mul b.continuous).comp R.continuous).integrable_of_hasCompactSupport
      ((b.hasCompactSupport.mul_right (f' := b)).comp_homeomorph R.toHomeomorph)
  have hwint : ∀ S : Space d → Space d, Measurable S →
      Integrable fun η : Space d => latticeWeight a m ((2 * π) • S η) * (b (R η) * b (R η)) :=
    fun S hS => by
      refine hint.bdd_mul (c := (m ^ 2)⁻¹) ((measurable_latticeWeight a m).comp
        ((measurable_const_smul (2 * π)).comp hS)).aestronglyMeasurable
          (Eventually.of_forall fun η => ?_)
      rw [Real.norm_of_nonneg (latticeWeight_nonneg a m _)]
      exact latticeWeight_le a hm _
  have w1 : Integrable fun η : Space d =>
      latticeWeight a m ((2 * π) • R η) * (b (R η) * b (R η)) :=
    hwint (fun η => R η) R.continuous.measurable
  have w2 : Integrable fun η : Space d =>
      latticeWeight a m ((2 * π) • η) * (b (R η) * b (R η)) := hwint id measurable_id
  have hzero : ∫ η : Space d, D η * (b (R η) * b (R η)) = 0 := by
    simp only [D, sub_mul]
    rw [integral_sub w1 w2]
    exact sub_eq_zero.mpr key2.symm
  have hDint : Integrable fun η : Space d => D η * (b (R η) * b (R η)) := by
    simp only [D, sub_mul]
    exact w1.sub w2
  have hle : ∫ η : Space d, D ξ * D ξ / 2 * (b (R η) * b (R η)) ≤
      ∫ η : Space d, D ξ * (D η * (b (R η) * b (R η))) := by
    refine integral_mono (hint.const_mul _) (hDint.const_mul _) fun η => ?_
    simp only
    by_cases hη : dist η ξ < r
    · have h5 := mul_le_mul_of_nonneg_right (hball η hη).le (mul_self_nonneg (b (R η)))
      linarith
    · have hz : b (R η) = 0 := b.zero_of_le_dist (by
        rw [R.dist_map]
        exact not_lt.mp hη)
      simp [hz]
  rw [integral_const_mul, integral_const_mul, hzero, mul_zero] at hle
  have hpos2 : 0 < ∫ η : Space d, b (R η) * b (R η) := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := ξ)
      ((b.continuous.mul b.continuous).comp R.continuous)
      ((b.hasCompactSupport.mul_right (f' := b)).comp_homeomorph R.toHomeomorph)
      (fun η => mul_self_nonneg _) ?_
    have h3 : 0 < b (R ξ) := b.pos_of_mem_ball (Metric.mem_ball_self hr)
    exact (mul_pos h3 h3).ne'
  have := mul_pos (half_pos hpos) hpos2
  linarith

theorem symbol_half_angle {s : ℝ} (hs0 : 0 < s) (hs2 : s ^ 2 = 1 / 2) :
    Real.cos (s * (π / 2)) < 1 / 2 := by
  have h1 : 2 / 3 < s := by nlinarith
  have h2 : s < 1 := by nlinarith
  rw [← Real.cos_pi_div_three]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
    (by nlinarith [Real.pi_pos])

theorem exists_anisotropic_isometry (ha : 0 < a) :
    ∃ (R : Space 2 ≃ₗᵢ[ℝ] Space 2) (p : Space 2), (∀ i, |p i| < π / a) ∧
      (∀ i, |R p i| < π / a) ∧ latticeSymbol a p < latticeSymbol a (R p) := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = √2 / 2 := ⟨_, rfl⟩
  have hs2 : s ^ 2 = 1 / 2 := by
    rw [hs, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hs0 : 0 < s := by rw [hs]; positivity
  have hs1 : s < 1 := by nlinarith
  let t : ℝ := π / 2 / a
  have ht : 0 < t := by positivity
  have ht2 : t < π / a := by
    simp only [t]
    gcongr
    linarith [Real.pi_pos]
  let p : Space 2 := !₂[t, 0]
  let q : Space 2 := !₂[s * t, s * t]
  have hn : ‖p‖ = ‖q‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two, p, q, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_pow, hs2]
    ring
  have hR : (Submodule.reflection (ℝ ∙ (p - q))ᗮ) p = q := Submodule.reflection_sub hn
  refine ⟨Submodule.reflection (ℝ ∙ (p - q))ᗮ, p, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · simpa [p, abs_of_pos ht] using ht2
    · simpa [p] using ht.trans ht2
  · rw [hR]
    have hlt : |s * t| < π / a := by
      rw [abs_of_pos (by positivity)]
      nlinarith
    intro i
    fin_cases i
    · simpa [q] using hlt
    · simpa [q] using hlt
  · rw [hR]
    have e1 : a * t = π / 2 := by simp only [t]; field_simp
    have e2 : a * (s * t) = s * (π / 2) := by rw [mul_left_comm, e1]
    have hp : latticeSymbol a p = 2 / a ^ 2 * 1 := by
      simp only [latticeSymbol, Fin.sum_univ_two, p, PiLp.toLp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, e1, mul_zero, Real.cos_pi_div_two, Real.cos_zero]
      ring
    have hq : latticeSymbol a q = 2 / a ^ 2 * (2 - 2 * Real.cos (s * (π / 2))) := by
      simp only [latticeSymbol, Fin.sum_univ_two, q, PiLp.toLp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, e2]
      ring
    rw [hp, hq]
    have := symbol_half_angle hs0 hs2
    gcongr
    linarith

theorem latticeTwoPoint_not_isometry_invariant_two_dimensional (ha : 0 < a) (hm : 0 < m) :
    ∃ (R : Space 2 ≃ₗᵢ[ℝ] Space 2) (f g : 𝓢(Space 2, ℂ)),
      latticeTwoPoint a m (f ∘ R) (g ∘ R) ≠ latticeTwoPoint a m f g := by
  obtain ⟨R, p, hp, hq, hlt⟩ := exists_anisotropic_isometry ha
  refine ⟨R, ?_⟩
  by_contra hcon
  push Not at hcon
  have hpi : (2 * π) ≠ 0 := by positivity
  have e1 : (2 * π) • ((2 * π)⁻¹ • p) = p := smul_inv_smul₀ hpi p
  have e2 : (2 * π) • R ((2 * π)⁻¹ • p) = R p := by rw [← map_smul, e1]
  have h := latticeWeight_eq_of_invariant hm R hcon (ξ := (2 * π)⁻¹ • p)
    (by rw [e1]; exact latticeWeight_continuousAt hm hp)
    (by rw [e2]; exact latticeWeight_continuousAt hm hq)
  have hp' : p ∈ brillouinZone 2 a := fun i => (hp i).le
  have hq' : R p ∈ brillouinZone 2 a := fun i => (hq i).le
  rw [e1, e2, latticeWeight, latticeWeight, Set.indicator_of_mem hp', Set.indicator_of_mem hq',
    inv_inj, add_left_inj] at h
  exact hlt.ne' h

end PhysProof.LatticeFreeField

assert_no_sorry PhysProof.LatticeFreeField.latticeTwoPoint_hypercubic_invariant
assert_no_sorry PhysProof.LatticeFreeField.latticeWeight_eq_of_invariant
assert_no_sorry PhysProof.LatticeFreeField.latticeTwoPoint_not_isometry_invariant_two_dimensional
assert_pure_kernel PhysProof.LatticeFreeField.latticeTwoPoint_hypercubic_invariant
assert_pure_kernel PhysProof.LatticeFreeField.latticeWeight_eq_of_invariant
assert_pure_kernel PhysProof.LatticeFreeField.latticeTwoPoint_not_isometry_invariant_two_dimensional
