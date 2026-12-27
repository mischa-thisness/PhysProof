import PhysProof.Analysis.MargolusLevitinBound
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Moments.Variance

/-! Quantum Speed Limits — Mandelstam–Tamm overlap bound for finite-variance energy while spread·t/ħ ≤ π/2; Mandelstam–Tamm and Margolus–Levitin orthogonalisation times for finite constant Hermitian H, pure state. Cf. Ness et al. 2021. -/

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ComplexOrder Matrix

namespace PhysProof.Quantum.SpeedLimits

theorem tangent_le_cos {s x : ℝ} (hs0 : 0 < s) (hs : s ≤ π / 2) :
    cos s - sin s / (2 * s) * (x ^ 2 - s ^ 2) ≤ cos x := by
  wlog hx : 0 ≤ x generalizing x
  · have h := this (x := -x) (by linarith)
    rwa [neg_sq, cos_neg] at h
  have hpi := pi_pos
  have hsinpos : 0 < sin s := sin_pos_of_pos_of_lt_pi hs0 (by linarith)
  let h : ℝ → ℝ := fun y => cos y + sin s / (2 * s) * y ^ 2
  have hd : ∀ y, HasDerivAt h (-sin y + sin s / s * y) y := by
    intro y
    convert (hasDerivAt_cos y).add ((hasDerivAt_pow 2 y).const_mul (sin s / (2 * s))) using 1
    field_simp
    ring
  have hconc : ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ π → u * sin v ≤ v * sin u := by
    intro u v hu huv hv
    have hv0 : 0 < v := lt_of_lt_of_le hu huv
    have hc : (1 - u / v) • sin 0 + (u / v) • sin v ≤ sin ((1 - u / v) • 0 + (u / v) • v) :=
      strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl, hpi.le⟩ ⟨hv0.le, hv⟩
        (sub_nonneg.mpr ((div_le_one hv0).mpr huv)) (by positivity) (by ring)
    simp only [smul_eq_mul, mul_zero, sin_zero, zero_add] at hc
    rw [div_mul_cancel₀ _ hv0.ne', div_mul_eq_mul_div, div_le_iff₀ hv0] at hc
    linarith
  suffices hmin : h s ≤ h x by
    simp only [h] at hmin
    linarith [mul_sub (sin s / (2 * s)) (x ^ 2) (s ^ 2)]
  rcases le_total x s with hxs | hsx
  · have hanti : AntitoneOn h (Set.Icc 0 s) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
        (fun y _ => (hd y).continuousAt.continuousWithinAt) (fun y _ => (hd y).hasDerivWithinAt)
      intro y hy
      rw [interior_Icc] at hy
      have h1 := hconc y s hy.1 hy.2.le (by linarith)
      have h2 : sin s / s * y ≤ sin y := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hs0]; linarith
      linarith
    exact hanti ⟨hx, hxs⟩ ⟨hs0.le, le_rfl⟩ hxs
  · have hmono : MonotoneOn h (Set.Ici s) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
        (fun y _ => (hd y).continuousAt.continuousWithinAt) (fun y _ => (hd y).hasDerivWithinAt)
      intro y hy
      rw [interior_Ici] at hy
      have hy' : s < y := hy
      have h2 : sin y ≤ sin s / s * y := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hs0]
        rcases le_total y π with hyp | hyp
        · linarith [hconc s y hs0 hy'.le hyp]
        · have h3 := mul_le_sin hs0.le hs
          have h4 : 2 / π * s * y = s * (2 * (y / π)) := by field_simp
          have h5 : 1 ≤ y / π := (one_le_div hpi).mpr hyp
          have h6 : sin y ≤ 1 := sin_le_one y
          nlinarith [mul_le_mul_of_nonneg_right h3 (show 0 ≤ y by linarith)]
      linarith
    exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hsx) hsx

def standardDeviation (μ : Measure ℝ) : ℝ := √(Var[id; μ])

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem cos_spread_le_norm_charFun (hμ : MemLp id 2 μ) {t : ℝ}
    (ht : |t| * standardDeviation μ ≤ π / 2) :
    cos (|t| * standardDeviation μ) ≤ ‖charFun μ t‖ := by
  unfold standardDeviation at ht ⊢
  set m : ℝ := ∫ x, x ∂μ with hm
  set s : ℝ := |t| * √(Var[id; μ]) with hsdef
  have hV0 : 0 ≤ Var[id; μ] := variance_nonneg _ _
  have hs0 : 0 ≤ s := by positivity
  have hssq : s ^ 2 = t ^ 2 * Var[id; μ] := by
    rw [hsdef, mul_pow, sq_abs, Real.sq_sqrt hV0]
  have hsub : MemLp (fun x : ℝ => x - m) 2 μ := hμ.sub (memLp_const m)
  have hint2 : Integrable (fun x : ℝ => (x - m) ^ 2) μ := hsub.integrable_sq
  have hvar : ∫ x, (x - m) ^ 2 ∂μ = Var[id; μ] := by
    rw [variance_eq_integral hμ.aestronglyMeasurable.aemeasurable]
    rfl
  have hintc : Integrable (fun x : ℝ => cos (t * (x - m))) μ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => by
      simpa using abs_cos_le_one (t * (x - m)))
  have hcos : cos s ≤ ∫ x, cos (t * (x - m)) ∂μ := by
    obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ x : ℝ, cos s - c * (x ^ 2 - s ^ 2) ≤ cos x := by
      rcases hs0.eq_or_lt with h0 | h0
      · refine ⟨1 / 2, fun x => ?_⟩
        rw [← h0, cos_zero]
        linarith [one_sub_sq_div_two_le_cos (x := x)]
      · exact ⟨sin s / (2 * s), fun x => tangent_le_cos h0 ht⟩
    have hlow : Integrable (fun x : ℝ => cos s - c * ((t * (x - m)) ^ 2 - s ^ 2)) μ := by
      simp_rw [mul_pow]
      exact (integrable_const _).sub (((hint2.const_mul _).sub (integrable_const _)).const_mul _)
    have h := integral_mono hlow hintc (fun x => hc (t * (x - m)))
    refine le_trans (le_of_eq ?_) h
    simp_rw [mul_pow]
    have hq : Integrable (fun x : ℝ => t ^ 2 * (x - m) ^ 2 - s ^ 2) μ :=
      (hint2.const_mul _).sub (integrable_const _)
    rw [integral_sub (integrable_const _) (hq.const_mul c), integral_const_mul,
      integral_sub (hint2.const_mul _) (integrable_const _), integral_const_mul, hvar, ← hssq]
    simp
  have hre : ∫ x, cos (t * (x - m)) ∂μ ≤ ‖∫ x, Complex.exp (((t * (x - m) : ℝ) : ℂ) * Complex.I) ∂μ‖ := by
    have hi : Integrable (fun x : ℝ => Complex.exp (((t * (x - m) : ℝ) : ℂ) * Complex.I)) μ :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => by
        rw [Complex.norm_exp_ofReal_mul_I])
    refine le_trans (le_of_eq ?_) (Complex.re_le_norm _)
    have := integral_re hi
    simp only [RCLike.re_to_complex, Complex.exp_ofReal_mul_I_re] at this
    exact this
  refine hcos.trans (hre.trans (le_of_eq ?_))
  have hfac : ∀ x : ℝ, Complex.exp (((t * (x - m) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((-(t * m) : ℝ) : ℂ) * Complex.I) * Complex.exp (t * x * Complex.I) := by
    intro x
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hfac]
  rw [integral_const_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, charFun_apply_real]

theorem spread_bound_of_charFun_eq_zero (hμ : MemLp id 2 μ) {t : ℝ} (h0 : charFun μ t = 0) :
    π / 2 ≤ |t| * standardDeviation μ := by
  by_contra hlt
  push Not at hlt
  have h := cos_spread_le_norm_charFun hμ hlt.le
  rw [h0, norm_zero] at h
  have hpos := cos_pos_of_mem_Ioo (x := |t| * standardDeviation μ)
    ⟨by have : 0 ≤ |t| * standardDeviation μ := mul_nonneg (abs_nonneg _) (sqrt_nonneg _)
        linarith [pi_pos], hlt⟩
  linarith

theorem mean_bound_of_charFun_eq_zero (hμ : Integrable id μ) {E₀ : ℝ} (hE : ∀ᵐ x ∂μ, E₀ ≤ x)
    {t : ℝ} (h0 : charFun μ t = 0) : π / 2 ≤ |t| * ((∫ x, x ∂μ) - E₀) := by
  wlog ht : 0 ≤ t generalizing t
  · have h := this (t := -t) (by rw [charFun_neg, h0, map_zero]) (by linarith)
    rwa [abs_neg] at h
  rw [abs_of_nonneg ht]
  have hμ' : Integrable (fun x : ℝ => x) μ := hμ
  have hi : Integrable (fun x : ℝ => Complex.exp (((t * (x - E₀) : ℝ) : ℂ) * Complex.I)) μ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => by
      rw [Complex.norm_exp_ofReal_mul_I])
  have hzero : ∫ x, Complex.exp (((t * (x - E₀) : ℝ) : ℂ) * Complex.I) ∂μ = 0 := by
    have hfac : ∀ x : ℝ, Complex.exp (((t * (x - E₀) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((-(t * E₀) : ℝ) : ℂ) * Complex.I) * Complex.exp (t * x * Complex.I) := by
      intro x
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp_rw [hfac]
    rw [integral_const_mul, ← charFun_apply_real, h0, mul_zero]
  have hc : ∫ x, cos (t * (x - E₀)) ∂μ = 0 := by
    have := integral_re hi
    simp only [RCLike.re_to_complex, Complex.exp_ofReal_mul_I_re] at this
    rw [this, hzero, Complex.zero_re]
  have hsn : ∫ x, sin (t * (x - E₀)) ∂μ = 0 := by
    have := integral_im hi
    simp only [RCLike.im_to_complex, Complex.exp_ofReal_mul_I_im] at this
    rw [this, hzero, Complex.zero_im]
  have h := Analysis.margolus_levitin_mean_phase_bound (f := fun x => t * (x - E₀))
    ((hμ'.sub (integrable_const _)).const_mul t)
    (hE.mono fun x hx => mul_nonneg ht (sub_nonneg.mpr hx)) hc hsn
  rwa [integral_const_mul, integral_sub hμ' (integrable_const _), integral_const, probReal_univ,
    one_smul] at h

section Hermitian

variable {n : Type*} [Fintype n] [DecidableEq n]

def propagator (H : Matrix n n ℂ) (θ : ℝ) : Matrix n n ℂ :=
  NormedSpace.exp ((((-θ : ℝ) : ℂ) * Complex.I) • H)

def evolved (H : Matrix n n ℂ) (hbar t : ℝ) (ψ : n → ℂ) : n → ℂ := propagator H (t / hbar) *ᵥ ψ

def meanEnergy (H : Matrix n n ℂ) (ψ : n → ℂ) : ℝ := (star ψ ⬝ᵥ (H *ᵥ ψ)).re

def energySpread (H : Matrix n n ℂ) (ψ : n → ℂ) : ℝ :=
  √((star ψ ⬝ᵥ ((H * H) *ᵥ ψ)).re - meanEnergy H ψ ^ 2)

def coefficient {H : Matrix n n ℂ} (hH : H.IsHermitian) (ψ : n → ℂ) : n → ℂ :=
  (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ *ᵥ ψ

def energyDistribution {H : Matrix n n ℂ} (hH : H.IsHermitian) (ψ : n → ℂ) : Measure ℝ :=
  ∑ i, ENNReal.ofReal (‖coefficient hH ψ i‖ ^ 2) • Measure.dirac (hH.eigenvalues i)

theorem conj_unitary {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hH.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
  Unitary.coe_star_mul_self hH.eigenvectorUnitary

theorem spectral {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    H = (hH.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
        (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  have h := hH.spectral_theorem
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using h

theorem sandwich_diagonal {H : Matrix n n ℂ} (hH : H.IsHermitian) (ψ : n → ℂ) (f : n → ℂ) :
    star ψ ⬝ᵥ (((hH.eigenvectorUnitary : Matrix n n ℂ) * Matrix.diagonal f *
      (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ) *ᵥ ψ) =
        ∑ i, ((‖coefficient hH ψ i‖ ^ 2 : ℝ) : ℂ) * f i := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have h1 : star ψ ᵥ* (hH.eigenvectorUnitary : Matrix n n ℂ) = star (coefficient hH ψ) := by
    rw [coefficient, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  rw [h1]
  change star (coefficient hH ψ) ⬝ᵥ (Matrix.diagonal f *ᵥ coefficient hH ψ) = _
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_pow, ← Complex.conj_mul']
  simp only [Complex.star_def]
  ring

theorem propagator_eq {H : Matrix n n ℂ} (hH : H.IsHermitian) (θ : ℝ) :
    propagator H θ = (hH.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i => Complex.exp (((-θ : ℝ) : ℂ) * hH.eigenvalues i * Complex.I)) *
        (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  set V := (hH.eigenvectorUnitary : Matrix n n ℂ) with hV
  have h1 : Vᴴ * V = 1 := conj_unitary hH
  have hinv : V⁻¹ = Vᴴ := Matrix.inv_eq_left_inv h1
  have hu : IsUnit V := (Matrix.isUnit_iff_isUnit_det V).mpr (Matrix.isUnit_det_of_left_inverse h1)
  have hs : (((-θ : ℝ) : ℂ) * Complex.I) • H =
      V * Matrix.diagonal (fun i => ((-θ : ℝ) : ℂ) * hH.eigenvalues i * Complex.I) * V⁻¹ := by
    conv_lhs => rw [spectral hH]
    rw [hinv, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    congr 3
    ext i
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [propagator, hs, Matrix.exp_conj _ _ hu, Matrix.exp_diagonal, hinv]
  congr 3
  ext i
  rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]

theorem sum_weights {H : Matrix n n ℂ} (hH : H.IsHermitian) {ψ : n → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    ∑ i, ‖coefficient hH ψ i‖ ^ 2 = 1 := by
  have h := sandwich_diagonal hH ψ (fun _ => 1)
  have hd : Matrix.diagonal (fun _ : n => (1 : ℂ)) = 1 := Matrix.diagonal_one
  have h2 : (hH.eigenvectorUnitary : Matrix n n ℂ) * (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ = 1 :=
    Unitary.coe_mul_star_self hH.eigenvectorUnitary
  rw [hd, Matrix.mul_one, h2, Matrix.one_mulVec, hψ] at h
  simp only [mul_one] at h
  exact_mod_cast h.symm

theorem integral_energyDistribution {H : Matrix n n ℂ} (hH : H.IsHermitian) (ψ : n → ℂ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : ℝ → E) :
    ∫ x, f x ∂(energyDistribution hH ψ) = ∑ i, ‖coefficient hH ψ i‖ ^ 2 • f (hH.eigenvalues i) := by
  rw [energyDistribution, integral_finsetSum_measure fun i _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (sq_nonneg _)]

theorem isProbabilityMeasure_energyDistribution {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {ψ : n → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) : IsProbabilityMeasure (energyDistribution hH ψ) := by
  constructor
  rw [energyDistribution, sum_apply]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _, sum_weights hH hψ, ENNReal.ofReal_one]

theorem integrable_energyDistribution {H : Matrix n n ℂ} (hH : H.IsHermitian) (ψ : n → ℂ)
    (f : ℝ → ℝ) : Integrable f (energyDistribution hH ψ) := by
  rw [energyDistribution, integrable_finsetSum_measure]
  exact fun i _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem charFun_energyDistribution {H : Matrix n n ℂ} (hH : H.IsHermitian) (ψ : n → ℂ)
    (θ : ℝ) : charFun (energyDistribution hH ψ) (-θ) = star ψ ⬝ᵥ (propagator H θ *ᵥ ψ) := by
  rw [charFun_apply_real, integral_energyDistribution, propagator_eq hH, sandwich_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.real_smul]

theorem integral_id_energyDistribution {H : Matrix n n ℂ} (hH : H.IsHermitian) (ψ : n → ℂ) :
    ∫ x, x ∂(energyDistribution hH ψ) = meanEnergy H ψ := by
  rw [integral_energyDistribution, meanEnergy]
  conv_rhs => rw [spectral hH, sandwich_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_mul, Complex.ofReal_re, smul_eq_mul]

theorem memLp_energyDistribution {H : Matrix n n ℂ} (hH : H.IsHermitian) (ψ : n → ℂ) :
    MemLp id 2 (energyDistribution hH ψ) :=
  (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    (integrable_energyDistribution hH ψ _)

theorem standardDeviation_energyDistribution {H : Matrix n n ℂ} (hH : H.IsHermitian) {ψ : n → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) : standardDeviation (energyDistribution hH ψ) = energySpread H ψ := by
  have := isProbabilityMeasure_energyDistribution hH hψ
  have hsq : H * H = (hH.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ) * hH.eigenvalues i) *
        (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
    conv_lhs => rw [spectral hH]
    rw [← Matrix.diagonal_mul_diagonal]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ, conj_unitary hH, Matrix.one_mul]
  have h2 : ∫ x, x ^ 2 ∂(energyDistribution hH ψ) = (star ψ ⬝ᵥ ((H * H) *ᵥ ψ)).re := by
    rw [integral_energyDistribution, hsq, sandwich_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re, smul_eq_mul,
      sq (hH.eigenvalues i)]
  rw [standardDeviation, variance_eq_sub (memLp_energyDistribution hH ψ), energySpread, ← h2,
    ← integral_id_energyDistribution hH ψ]
  rfl

theorem le_eigenvalues {H : Matrix n n ℂ} (hH : H.IsHermitian) {E₀ : ℝ}
    (hE : (H - (E₀ : ℂ) • (1 : Matrix n n ℂ)).PosSemidef) (i : n) : E₀ ≤ hH.eigenvalues i := by
  let ψ : n → ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ) *ᵥ Pi.single i 1
  have hc : coefficient hH ψ = Pi.single i 1 := by
    simp only [coefficient, ψ, Matrix.mulVec_mulVec, conj_unitary hH, Matrix.one_mulVec]
  have h0 := (Complex.le_def.mp (hE.dotProduct_mulVec_nonneg ψ)).1
  have h1 : H - (E₀ : ℂ) • (1 : Matrix n n ℂ) = (hH.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ) - E₀) *
        (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
    have h2 : (hH.eigenvectorUnitary : Matrix n n ℂ) * (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ = 1 :=
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
    have h3 : Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ) - E₀) =
        Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) - (E₀ : ℂ) • (1 : Matrix n n ℂ) := by
      rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub]
      simp
    rw [h3, Matrix.mul_sub, Matrix.sub_mul, ← spectral hH, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, h2]
  rw [h1, sandwich_diagonal, hc, Finset.sum_eq_single i] at h0
  · simp only [Pi.single_eq_same, norm_one, one_pow, Complex.ofReal_one, one_mul, Complex.zero_re,
      Complex.sub_re, Complex.ofReal_re] at h0
    linarith
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem mandelstam_tamm_overlap {H : Matrix n n ℂ} (hH : H.IsHermitian) {ψ : n → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) {hbar t : ℝ} (hh : 0 < hbar) (ht : 0 ≤ t)
    (hsmall : energySpread H ψ * t / hbar ≤ π / 2) :
    cos (energySpread H ψ * t / hbar) ≤ ‖star ψ ⬝ᵥ evolved H hbar t ψ‖ := by
  have := isProbabilityMeasure_energyDistribution hH hψ
  have habs : |-(t / hbar)| * standardDeviation (energyDistribution hH ψ) =
      energySpread H ψ * t / hbar := by
    rw [standardDeviation_energyDistribution hH hψ, abs_neg, abs_of_nonneg (by positivity)]
    ring
  have h := cos_spread_le_norm_charFun (memLp_energyDistribution hH ψ) (t := -(t / hbar))
    (by rwa [habs])
  rwa [habs, charFun_energyDistribution] at h

theorem orthogonal_time_bounds {H : Matrix n n ℂ} (hH : H.IsHermitian) {ψ : n → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) {hbar t E₀ : ℝ} (hh : 0 < hbar) (ht : 0 ≤ t)
    (hE : (H - (E₀ : ℂ) • (1 : Matrix n n ℂ)).PosSemidef)
    (horth : star ψ ⬝ᵥ evolved H hbar t ψ = 0) :
    π * hbar / 2 ≤ energySpread H ψ * t ∧ π * hbar / 2 ≤ (meanEnergy H ψ - E₀) * t := by
  have := isProbabilityMeasure_energyDistribution hH hψ
  have h0 := (charFun_energyDistribution hH ψ (t / hbar)).trans horth
  have h1 := spread_bound_of_charFun_eq_zero (memLp_energyDistribution hH ψ) h0
  have hae : ∀ᵐ x ∂(energyDistribution hH ψ), E₀ ≤ x := by
    rw [energyDistribution, ae_finsetSum_measure_iff]
    intro i _
    exact Measure.ae_smul_measure (by simpa using le_eigenvalues hH hE i) _
  have h2 := mean_bound_of_charFun_eq_zero (integrable_energyDistribution hH ψ id) hae h0
  rw [standardDeviation_energyDistribution hH hψ] at h1
  rw [integral_id_energyDistribution] at h2
  rw [abs_neg, abs_of_nonneg (by positivity), div_mul_eq_mul_div, le_div_iff₀ hh] at h1 h2
  constructor <;> linarith

theorem inner_evolved {H : Matrix n n ℂ} (hH : H.IsHermitian) (ψ : n → ℂ) (hbar s t : ℝ) :
    star (evolved H hbar s ψ) ⬝ᵥ evolved H hbar t ψ = star ψ ⬝ᵥ evolved H hbar (t - s) ψ := by
  have h : (propagator H (s / hbar))ᴴ * propagator H (t / hbar) = propagator H ((t - s) / hbar) := by
    rw [propagator_eq hH, propagator_eq hH, propagator_eq hH, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ, conj_unitary hH, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    congr 3
    ext i
    rw [Pi.star_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  rw [evolved, evolved, evolved, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, h]

theorem orthogonal_steps_le {H : Matrix n n ℂ} (hH : H.IsHermitian) {ψ : n → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) {hbar E₀ : ℝ} (hh : 0 < hbar)
    (hE : (H - (E₀ : ℂ) • (1 : Matrix n n ℂ)).PosSemidef) (τ : ℕ → ℝ) (hτ : Monotone τ) (N : ℕ)
    (horth : ∀ k < N, star (evolved H hbar (τ k) ψ) ⬝ᵥ evolved H hbar (τ (k + 1)) ψ = 0) :
    N * (π * hbar / 2) ≤ energySpread H ψ * (τ N - τ 0) ∧
      N * (π * hbar / 2) ≤ (meanEnergy H ψ - E₀) * (τ N - τ 0) := by
  induction N with
  | zero => simp
  | succ N ih =>
    obtain ⟨h1, h2⟩ := ih fun k hk => horth k (by omega)
    have h := horth N (by omega)
    rw [inner_evolved hH] at h
    obtain ⟨h3, h4⟩ := orthogonal_time_bounds hH hψ hh
      (sub_nonneg.mpr (hτ (Nat.le_succ N))) hE h
    push_cast
    constructor <;> linarith

def twoLevel : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i => (i.val : ℂ)

def balanced : Fin 2 → ℂ := fun _ => ((√2 : ℝ) : ℂ)⁻¹

theorem balanced_mul (i j : Fin 2) : balanced i * balanced j = 1 / 2 := by
  rw [balanced, balanced, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem two_level_attains_both :
    twoLevel.IsHermitian ∧ star balanced ⬝ᵥ balanced = 1 ∧ twoLevel.PosSemidef ∧
      star balanced ⬝ᵥ evolved twoLevel 1 π balanced = 0 ∧
      energySpread twoLevel balanced * π = π * 1 / 2 ∧
      meanEnergy twoLevel balanced * π = π * 1 / 2 := by
  have hpsd : twoLevel.PosSemidef := by
    rw [twoLevel, Matrix.posSemidef_diagonal_iff]
    intro i
    exact_mod_cast Nat.zero_le i.val
  have hstar : ∀ i, star balanced i = balanced i := fun i => by
    simp [balanced, Complex.conj_ofReal]
  have hm : meanEnergy twoLevel balanced = 1 / 2 := by
    rw [meanEnergy, dotProduct, Fin.sum_univ_two, hstar, hstar]
    simp only [twoLevel, Matrix.mulVec_diagonal]
    norm_num [balanced_mul]
  refine ⟨hpsd.isHermitian, ?_, hpsd, ?_, ?_, ?_⟩
  · rw [dotProduct, Fin.sum_univ_two, hstar, hstar]
    simp only [balanced_mul]
    norm_num
  · have he : propagator twoLevel (π / 1) = Matrix.diagonal fun i : Fin 2 =>
        Complex.exp (((-(π / 1) : ℝ) : ℂ) * Complex.I * (i.val : ℂ)) := by
      rw [propagator, twoLevel, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
      congr 1
      ext i
      rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]
      rfl
    have hpi : Complex.exp (((-(π / 1) : ℝ) : ℂ) * Complex.I * 1) = -1 := by
      rw [show ((-(π / 1) : ℝ) : ℂ) * Complex.I * 1 = -((π : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    rw [evolved, he, dotProduct, Fin.sum_univ_two, hstar, hstar, Matrix.mulVec_diagonal,
      Matrix.mulVec_diagonal]
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, mul_zero, Complex.exp_zero,
      hpi]
    ring_nf
    linear_combination balanced_mul 0 0 - balanced_mul 1 1
  · have hsq : (star balanced ⬝ᵥ ((twoLevel * twoLevel) *ᵥ balanced)).re = 1 / 2 := by
      rw [dotProduct, Fin.sum_univ_two, hstar, hstar]
      simp only [twoLevel, Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal]
      norm_num [balanced_mul]
    rw [energySpread, hsq, hm, show (1 / 2 - (1 / 2) ^ 2 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    ring
  · rw [hm]; ring

theorem orthogonal_steps_attained (N : ℕ) :
    (∀ k < N, star (evolved twoLevel 1 (k * π) balanced) ⬝ᵥ
      evolved twoLevel 1 ((k + 1 : ℕ) * π) balanced = 0) ∧
      N * (π * 1 / 2) = energySpread twoLevel balanced * (N * π - (0 : ℕ) * π) ∧
      N * (π * 1 / 2) = meanEnergy twoLevel balanced * (N * π - (0 : ℕ) * π) := by
  obtain ⟨h1, _, _, h4, h5, h6⟩ := two_level_attains_both
  refine ⟨fun k _ => ?_, ?_, ?_⟩
  · rw [inner_evolved h1, show ((k + 1 : ℕ) : ℝ) * π - k * π = π by push_cast; ring]
    exact h4
  · rw [← h5]
    push_cast
    ring
  · rw [← h6]
    push_cast
    ring

end Hermitian

assert_pure_kernel cos_spread_le_norm_charFun
assert_pure_kernel spread_bound_of_charFun_eq_zero
assert_pure_kernel mean_bound_of_charFun_eq_zero
assert_pure_kernel mandelstam_tamm_overlap
assert_pure_kernel orthogonal_time_bounds
assert_pure_kernel orthogonal_steps_le
assert_pure_kernel two_level_attains_both
assert_pure_kernel orthogonal_steps_attained

end PhysProof.Quantum.SpeedLimits
