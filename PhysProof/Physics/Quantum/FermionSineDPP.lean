import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Ring.GeomSum
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Fourier.Convolution
import PhysProof.Mathlib.IteratedTensor
import PhysProof.Util.AssertPureKernel

/-! Fermion ring Slater 2-point DPP and Dyson sine-kernel limit — Clean-room 1D ring Slater determinantal correlation, quadratic repulsion, and Plancherel tent duality. -/

namespace PhysProof.Quantum.FermionSineDPP
noncomputable section
open MeasureTheory Filter Topology Asymptotics
open scoped BigOperators Convolution FourierTransform

def ringMode (k : ℕ) (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * k * x)
def modeVec (N : ℕ) (x : ℝ) : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (fun k : Fin N => ringMode k.val x)
def slaterKernel (N : ℕ) (x y : ℝ) : ℂ := ∑ k : Fin N, star (ringMode k.val x) * ringMode k.val y
def slaterTwoPoint (N : ℕ) (x y : ℝ) : ℝ := (Matrix.of (fun p q : Fin 2 => slaterKernel N (![x, y] p) (![x, y] q))).det.re
def distinguishableTwoPoint (N : ℕ) (x y : ℝ) : ℝ := ‖PhysProof.elemTensor ℂ (EuclideanSpace ℂ (Fin N)) 2 ![modeVec N x, modeVec N y]‖ ^ 2
def bosonTwoPoint (N : ℕ) (x y : ℝ) : ℝ := ‖PhysProof.symTensor ℂ (EuclideanSpace ℂ (Fin N)) 2 ![modeVec N x, modeVec N y]‖ ^ 2 / 2
def normSlaterKernel (N : ℕ) (x y : ℝ) : ℂ := (N : ℂ)⁻¹ * slaterKernel N x y
def fermionSineKernel_pairCorrelation (r : ℝ) : ℝ := 1 - (Real.sinc (Real.pi * r)) ^ 2

private theorem ringMode_star_mul (j k : ℕ) (x : ℝ) :
    star (ringMode j x) * ringMode k x = Complex.exp ((2 * Real.pi * Complex.I * Int.cast ((k : ℤ) - (j : ℤ))) * x) := by
  simp only [ringMode, RCLike.star_def, ← Complex.exp_conj, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast, ← Complex.exp_add]
  congr 1; push_cast; ring
theorem ringMode_orthonormal (j k : ℕ) :
    ∫ x in (0 : ℝ)..1, star (ringMode j x) * ringMode k x = if j = k then 1 else 0 := by
  simp_rw [ringMode_star_mul]; split_ifs with hjk
  · subst hjk; simp
  · set m : ℤ := (k : ℤ) - (j : ℤ)
    have hne : (2 * Real.pi * Complex.I * (m : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr (sub_ne_zero.mpr (by exact_mod_cast Ne.symm hjk)))
    rw [integral_exp_mul_complex hne]
    simp [show Complex.exp (2 * Real.pi * Complex.I * (m : ℂ)) = 1 from by rw [mul_comm]; exact Complex.exp_int_mul_two_pi_mul_I m]
theorem slaterKernel_eq_inner (N : ℕ) (x y : ℝ) : slaterKernel N x y = inner ℂ (modeVec N x) (modeVec N y) := by
  simp [slaterKernel, modeVec, PiLp.inner_apply, RCLike.inner_apply, mul_comm]
theorem slaterKernel_diag (N : ℕ) (x : ℝ) : slaterKernel N x x = (N : ℂ) := by
  simp only [slaterKernel]; simp_rw [ringMode_star_mul, sub_self, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero]; simp
theorem slaterTwoPoint_eq_half_norm_sq_antiTensor (N : ℕ) (x y : ℝ) :
    slaterTwoPoint N x y = ‖PhysProof.antiTensor ℂ (EuclideanSpace ℂ (Fin N)) 2 ![modeVec N x, modeVec N y]‖ ^ 2 / 2 := by
  have h := PhysProof.inner_antiTensor_antiTensor_eq_factorial_det ℂ (EuclideanSpace ℂ (Fin N)) 2 ![modeVec N x, modeVec N y] ![modeVec N x, modeVec N y]
  rw [show Matrix.of (fun p q : Fin 2 => inner ℂ (![modeVec N x, modeVec N y] p) (![modeVec N x, modeVec N y] q)) =
      Matrix.of (fun p q : Fin 2 => slaterKernel N (![x, y] p) (![x, y] q)) from by
        ext p q; fin_cases p <;> fin_cases q <;> simp [slaterKernel_eq_inner], Fintype.card_perm, Fintype.card_fin] at h
  have hre := congrArg Complex.re h; rw [inner_self_eq_norm_sq_to_K] at hre
  simp [slaterTwoPoint, Nat.factorial, pow_two] at hre ⊢; linarith
theorem slaterTwoPoint_eq_diag_sub_norm_sq (N : ℕ) (x y : ℝ) :
    slaterTwoPoint N x y = (slaterKernel N x x).re * (slaterKernel N y y).re - ‖slaterKernel N x y‖ ^ 2 := by
  have hconj : slaterKernel N y x = starRingEnd ℂ (slaterKernel N x y) := by rw [slaterKernel_eq_inner, slaterKernel_eq_inner, inner_conj_symm]
  simp only [slaterTwoPoint, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hconj, slaterKernel_diag]
  rw [Complex.mul_conj']; simp [pow_two]
theorem slaterTwoPoint_bounds (N : ℕ) (x y : ℝ) :
    0 ≤ slaterTwoPoint N x y ∧ slaterTwoPoint N x y ≤ (slaterKernel N x x).re * (slaterKernel N y y).re :=
  ⟨by rw [slaterTwoPoint_eq_half_norm_sq_antiTensor]; positivity,
   by rw [slaterTwoPoint_eq_diag_sub_norm_sq]; linarith [sq_nonneg ‖slaterKernel N x y‖]⟩
theorem slaterTwoPoint_pauli_exclusion (N : ℕ) (x : ℝ) : slaterTwoPoint N x x = 0 := by
  rw [slaterTwoPoint_eq_half_norm_sq_antiTensor,
    PhysProof.antiTensor_eq_zero_of_eq ℂ (EuclideanSpace ℂ (Fin N)) 2 ![modeVec N x, modeVec N x] (i := 0) (j := 1) rfl (by decide)]; simp
theorem coincidence_statistics_controls (N : ℕ) (hN : 0 < N) (x : ℝ) :
    slaterTwoPoint N x x / (N : ℝ) ^ 2 = 0 ∧ distinguishableTwoPoint N x x / (N : ℝ) ^ 2 = 1 ∧ bosonTwoPoint N x x / (N : ℝ) ^ 2 = 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hin : inner ℂ (modeVec N x) (modeVec N x) = (N : ℂ) := (slaterKernel_eq_inner N x x).symm.trans (slaterKernel_diag N x)
  have hv : ∀ i : Fin 2, ![modeVec N x, modeVec N x] i = modeVec N x := fun i => by fin_cases i <;> rfl
  have h1 := congrArg Complex.re (PhysProof.inner_elemTensor_elemTensor ℂ (EuclideanSpace ℂ (Fin N)) 2 ![modeVec N x, modeVec N x] ![modeVec N x, modeVec N x])
  have h2 := congrArg Complex.re (PhysProof.inner_symTensor_symTensor ℂ (EuclideanSpace ℂ (Fin N)) 2 ![modeVec N x, modeVec N x] ![modeVec N x, modeVec N x])
  simp only [hv, hin, Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    inner_self_eq_norm_sq_to_K] at h1 h2
  norm_num [Nat.factorial, pow_two] at h1 h2
  exact ⟨by rw [slaterTwoPoint_pauli_exclusion, zero_div],
    by rw [distinguishableTwoPoint, pow_two, h1, ← pow_two, div_self (pow_ne_zero 2 hN0)],
    by rw [bosonTwoPoint, pow_two, h2, show 2 * (2 * ((N : ℝ) * (N : ℝ))) / 2 = 2 * (N : ℝ) ^ 2 by ring, mul_div_cancel_right₀ _ (pow_ne_zero 2 hN0)]⟩

theorem normSlaterPairCorr_eq_div (N : ℕ) (hN : 0 < N) (x y : ℝ) :
    slaterTwoPoint N x y / (N : ℝ) ^ 2 = 1 - ‖normSlaterKernel N x y‖ ^ 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [slaterTwoPoint_eq_diag_sub_norm_sq, slaterKernel_diag, slaterKernel_diag, normSlaterKernel]
  simp only [Complex.natCast_re, norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]; field_simp [hN0]
private theorem norm_exp_two_pi_I_sub_one (t : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * t) - 1‖ = 2 * |Real.sin (Real.pi * t)| := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [show 2 * Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, Complex.one_re, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.one_im, mul_pow, sq_abs]
  have h2 : Real.cos (2 * Real.pi * t) = 1 - 2 * Real.sin (Real.pi * t) ^ 2 := by
    rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring]; linarith [Real.sin_sq_add_cos_sq (Real.pi * t), Real.cos_two_mul (Real.pi * t)]
  nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t), h2]
theorem norm_normSlaterKernel_unfolded (N : ℕ) (r : ℝ) (hN : |r| < (N : ℝ)) :
    ‖normSlaterKernel N 0 (r / N)‖ = |Real.sinc (Real.pi * r)| / Real.sinc (Real.pi * r / N) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_le_of_lt (abs_nonneg r) hN; have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  by_cases hr : r = 0
  · subst hr; simp [normSlaterKernel, slaterKernel_diag, hN0]
  · set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (r / N : ℝ))
    have hsum : slaterKernel N 0 (r / N) = ∑ k ∈ Finset.range N, z ^ k := by
      rw [slaterKernel, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ => by
        simp only [ringMode, z, Complex.ofReal_zero, mul_zero, Complex.exp_zero, star_one, one_mul, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hzN : z ^ N = Complex.exp (2 * Real.pi * Complex.I * r) := by
      simp only [z, ← Complex.exp_nat_mul]; congr 1; push_cast; field_simp [(by exact_mod_cast hN0 : (N : ℂ) ≠ 0)]
    have hg := congrArg norm (geom_sum_mul z N)
    rw [← hsum, hzN, norm_mul, norm_exp_two_pi_I_sub_one r,
      show ‖z - 1‖ = 2 * |Real.sin (Real.pi * r / N)| from by rw [mul_div_assoc]; exact norm_exp_two_pi_I_sub_one (r / N)] at hg
    have hsinc_pos : 0 < Real.sinc (Real.pi * r / N) := Real.sinc_pos <| by
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hNpos, div_lt_iff₀ hNpos]; exact mul_lt_mul_of_pos_left hN Real.pi_pos
    have hpr : Real.pi * r ≠ 0 := mul_ne_zero Real.pi_ne_zero hr; have hprN : Real.pi * r / N ≠ 0 := div_ne_zero hpr hN0
    have hsinN : |Real.sin (Real.pi * r / N)| = |Real.pi * r / N| * Real.sinc (Real.pi * r / N) := by
      rw [← abs_of_pos hsinc_pos, ← abs_mul, Real.sinc_of_ne_zero hprN, mul_div_cancel₀ _ hprN]
    rw [normSlaterKernel, norm_mul, norm_inv, Complex.norm_natCast,
      show ‖slaterKernel N 0 (r / N)‖ = |Real.sin (Real.pi * r)| / |Real.sin (Real.pi * r / N)| from by
        rw [eq_div_iff (by rw [hsinN]; exact (mul_pos (abs_pos.mpr hprN) hsinc_pos).ne')]; linarith,
      Real.sinc_of_ne_zero hpr, abs_div, hsinN, abs_div, abs_of_pos hNpos]
    field_simp [hN0, abs_pos.mpr hpr, hsinc_pos.ne']
theorem fermionSineKernel_pairCorrelation_tendsto (r : ℝ) :
    Tendsto (fun N : ℕ => 1 - ‖normSlaterKernel N 0 (r / N)‖ ^ 2) atTop (nhds (fermionSineKernel_pairCorrelation r)) := by
  have hsinc : Tendsto (fun N : ℕ => Real.sinc (Real.pi * r / (N : ℝ))) atTop (nhds 1) := by
    simpa [Function.comp_def, Real.sinc_zero] using
      Real.continuous_sinc.continuousAt.tendsto.comp (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun N : ℕ => 1 - (|Real.sinc (Real.pi * r)| / Real.sinc (Real.pi * r / N)) ^ 2)
      atTop (nhds (fermionSineKernel_pairCorrelation r)) := by
    simpa [fermionSineKernel_pairCorrelation, sq_abs] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (((tendsto_const_nhds (x := |Real.sinc (Real.pi * r)|)).div hsinc one_ne_zero).pow 2)
  refine hlim.congr' (eventually_gt_atTop (Nat.floor |r|) |>.mono fun N hN => ?_)
  dsimp only; rw [norm_normSlaterKernel_unfolded N r ((Nat.lt_floor_add_one |r|).trans_le (by exact_mod_cast hN))]
private theorem abs_pi_mul_le_one {r : ℝ} (hr : |r| ≤ 1 / Real.pi) : |Real.pi * r| ≤ 1 := by
  rw [abs_mul, abs_of_pos Real.pi_pos]; exact (mul_le_mul_of_nonneg_left hr Real.pi_pos.le).trans_eq (mul_one_div_cancel Real.pi_ne_zero)
private theorem pairCorr_bounds_core (r : ℝ) (hr : |r| ≤ 1 / Real.pi) :
    (Real.pi ^ 2 / 3) * r ^ 2 - (Real.pi ^ 4 / 20) * r ^ 4 ≤ fermionSineKernel_pairCorrelation r ∧
      fermionSineKernel_pairCorrelation r ≤ (Real.pi ^ 2 / 3) * r ^ 2 := by
  set u : ℝ := |Real.pi * r|
  have hu : u ≤ 1 := abs_pi_mul_le_one hr; have hu0 : 0 ≤ u := abs_nonneg _; have hu2 : u ^ 2 ≤ 1 := by nlinarith
  have hsinc_eq : Real.sinc (Real.pi * r) = Real.sinc u := by rcases le_or_gt 0 (Real.pi * r) with h | h <;> simp [u, abs_of_nonneg, abs_of_neg, h]
  have hlo : 1 - u ^ 2 / 6 ≤ Real.sinc u := by
    by_cases h0 : u = 0
    · simp [h0]
    · rw [Real.sinc_of_ne_zero h0, le_div_iff₀ (lt_of_le_of_ne hu0 (Ne.symm h0))]; linarith [Real.sin_ge_sub_cube hu0]
  have hhi : Real.sinc u ≤ 1 - u ^ 2 / 6 + u ^ 4 / 100 := by
    by_cases h0 : u = 0
    · simp [h0]
    · have hb := (abs_le.mp (Real.sin_bound (show |u| ≤ 1 by rwa [abs_of_nonneg hu0]))).2
      rw [abs_of_nonneg hu0] at hb; rw [Real.sinc_of_ne_zero h0, div_le_iff₀ (lt_of_le_of_ne hu0 (Ne.symm h0))]; linarith
  have husq : u ^ 2 = Real.pi ^ 2 * r ^ 2 := by simp [u, mul_pow]
  have hu4 : u ^ 4 = Real.pi ^ 4 * r ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, husq]; ring
  have hsq_lo : (1 - u ^ 2 / 6) ^ 2 ≤ Real.sinc u ^ 2 := by nlinarith
  have hsq_hi : Real.sinc u ^ 2 ≤ (1 - u ^ 2 / 6 + u ^ 4 / 100) ^ 2 := by nlinarith
  have hexp : (1 - u ^ 2 / 6 + u ^ 4 / 100) ^ 2 = 1 - u ^ 2 / 3 + 43 / 900 * u ^ 4 - u ^ 6 / 300 + u ^ 8 / 10000 := by ring
  have hu68 : u ^ 8 / 10000 ≤ u ^ 6 / 300 := by nlinarith [pow_nonneg hu0 6, show u ^ 8 = u ^ 6 * u ^ 2 by ring]
  simp only [fermionSineKernel_pairCorrelation, hsinc_eq]; rw [show (Real.pi ^ 2 / 3) * r ^ 2 = u ^ 2 / 3 by rw [husq]; ring, show (Real.pi ^ 4 / 20) * r ^ 4 = u ^ 4 / 20 by rw [hu4]; ring]
  exact ⟨by linarith [show 0 ≤ u ^ 4 by positivity], by nlinarith [show 0 ≤ u ^ 4 by positivity]⟩
theorem fermionSineKernel_pairCorrelation_taylor_bound (r : ℝ) (hr : |r| ≤ 1 / Real.pi) :
    |fermionSineKernel_pairCorrelation r - (Real.pi ^ 2 / 3) * r ^ 2| ≤ (Real.pi ^ 4 / 20) * r ^ 4 := by
  have ⟨h1, h2⟩ := pairCorr_bounds_core r hr; exact abs_le.mpr ⟨by linarith, by linarith [show 0 ≤ (Real.pi ^ 4 / 20) * r ^ 4 by positivity]⟩
theorem fermionSineKernel_pairCorrelation_quadratic_sandwich (r : ℝ) (hr : |r| ≤ 1 / Real.pi) :
    (Real.pi ^ 2 / 4) * r ^ 2 ≤ fermionSineKernel_pairCorrelation r ∧ fermionSineKernel_pairCorrelation r ≤ (Real.pi ^ 2 / 3) * r ^ 2 := by
  have ⟨h1, h2⟩ := pairCorr_bounds_core r hr
  have hu2 : Real.pi ^ 2 * r ^ 2 ≤ 1 := by have h := abs_pi_mul_le_one hr; rw [← mul_pow, ← sq_abs]; nlinarith [abs_nonneg (Real.pi * r)]
  exact ⟨by nlinarith [sq_nonneg (Real.pi * r)], h2⟩
theorem fermionSineKernel_pairCorrelation_isBigO :
    (fun r : ℝ => fermionSineKernel_pairCorrelation r - (Real.pi ^ 2 / 3) * r ^ 2) =O[nhds 0] (fun r : ℝ => r ^ 4) := by
  rw [isBigO_iff]; refine ⟨Real.pi ^ 4 / 20, Metric.eventually_nhds_iff.mpr ⟨1 / Real.pi, by positivity, fun r hr => ?_⟩⟩
  rw [Real.dist_eq, sub_zero] at hr; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ r ^ 4)]
  exact fermionSineKernel_pairCorrelation_taylor_bound r hr.le

def boxcar (lam : ℝ) : ℝ → ℝ := (Set.Icc (-lam) lam).indicator (1 : ℝ → ℝ)
def boxcarC (lam : ℝ) : ℝ → ℂ := (Set.Icc (-lam) lam).indicator (1 : ℝ → ℂ)
theorem integrable_boxcar (lam : ℝ) : Integrable (boxcar lam) volume :=
  (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
theorem memLp_boxcarC_two (lam : ℝ) : MemLp (boxcarC lam) 2 volume :=
  memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet (1 : ℂ) (Or.inr measure_Icc_lt_top.ne)
private theorem integrable_boxcarC (lam : ℝ) : Integrable (boxcarC lam) volume :=
  ((integrable_boxcar lam).ofReal : Integrable (fun x : ℝ => (boxcar lam x : ℂ)) volume).congr
    (Filter.Eventually.of_forall fun x => by by_cases hx : x ∈ Set.Icc (-lam) lam <;> simp [boxcar, boxcarC, hx])
theorem fourier_boxcarC (lam : ℝ) (hlam : 0 ≤ lam) (ξ : ℝ) :
    𝓕 (boxcarC lam) ξ = ((2 * lam * Real.sinc (2 * Real.pi * lam * ξ) : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul,
    show (fun x : ℝ => Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) • boxcarC lam x) =
      (Set.Icc (-lam) lam).indicator (fun x : ℝ => Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I)) from by
        ext x; by_cases hx : x ∈ Set.Icc (-lam) lam <;> simp [boxcarC, hx],
    integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  by_cases hξ : ξ = 0
  · subst hξ; simp; ring
  · have hc : -2 * Real.pi * ξ ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) Real.pi_ne_zero) hξ
    rw [show (fun x : ℝ => Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I)) =
      (fun x : ℝ => Complex.exp (((x * (-2 * Real.pi * ξ) : ℝ) : ℂ) * Complex.I)) from by ext x; congr 2; push_cast; ring,
      intervalIntegral.integral_comp_mul_right (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) hc,
      show -lam * (-2 * Real.pi * ξ) = 2 * Real.pi * lam * ξ by ring,
      show lam * (-2 * Real.pi * ξ) = -(2 * Real.pi * lam * ξ) by ring, intervalIntegral.integral_symm, integral_exp_mul_I_eq_sinc]
    simp only [Complex.real_smul]; push_cast
    field_simp [(by exact_mod_cast hξ : (ξ : ℂ) ≠ 0), (by exact_mod_cast Real.pi_ne_zero : (Real.pi : ℂ) ≠ 0)]
theorem boxcar_self_convolution_eq_tent (lam t : ℝ) : (boxcar lam ⋆ boxcar lam) t = max (2 * lam - |t|) 0 := by
  have hiff : ∀ x : ℝ, (x ∈ Set.Icc (-lam) lam ∧ t - x ∈ Set.Icc (-lam) lam) ↔
      x ∈ Set.Icc (max (-lam) (t - lam)) (min lam (t + lam)) := fun x => by
    simp only [Set.mem_Icc, max_le_iff, le_min_iff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1.1, by linarith⟩, ⟨h1.2, by linarith⟩⟩, fun ⟨h1, h2⟩ => ⟨⟨h1.1, h2.1⟩, ⟨by linarith, by linarith⟩⟩⟩
  rw [convolution_lsmul]; simp_rw [smul_eq_mul]
  rw [show (fun x : ℝ => boxcar lam x * boxcar lam (t - x)) =
      (Set.Icc (max (-lam) (t - lam)) (min lam (t + lam))).indicator (1 : ℝ → ℝ) from by
        ext x; by_cases h1 : x ∈ Set.Icc (-lam) lam <;> by_cases h2 : t - x ∈ Set.Icc (-lam) lam <;> simp [boxcar, ← hiff, h1, h2],
    integral_indicator_one measurableSet_Icc, Measure.real_def, Real.volume_Icc,
    show min lam (t + lam) - max (-lam) (t - lam) = 2 * lam - |t| from by
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht, min_eq_left (by linarith), max_eq_right (by linarith)]; ring
      · rw [abs_of_nonpos ht, min_eq_right (by linarith), max_eq_left (by linarith)]; ring]
  rcases le_total 0 (2 * lam - |t|) with h | h
  · rw [ENNReal.toReal_ofReal h, max_eq_left h]
  · rw [ENNReal.ofReal_of_nonpos h, ENNReal.toReal_zero, max_eq_right h]
theorem fourier_tent_eq_sinc_sq (lam : ℝ) (hlam : 0 ≤ lam) (ξ : ℝ) :
    𝓕 (fun t : ℝ => ((max (2 * lam - |t|) 0 : ℝ) : ℂ)) ξ = (((2 * lam * Real.sinc (2 * Real.pi * lam * ξ)) ^ 2 : ℝ) : ℂ) := by
  have hconv : (boxcar lam ⋆ boxcarC lam) = fun t : ℝ => ((max (2 * lam - |t|) 0 : ℝ) : ℂ) := by
    ext t; rw [← boxcar_self_convolution_eq_tent lam t, convolution_lsmul, convolution_lsmul, ← integral_complex_ofReal]
    congr 1; ext x; by_cases h1 : x ∈ Set.Icc (-lam) lam <;> by_cases h2 : t - x ∈ Set.Icc (-lam) lam <;> simp [boxcar, boxcarC, h1, h2]
  rw [← hconv, Real.fourier_convolution_eq (integrable_boxcar lam) (integrable_boxcarC lam) ξ,
    show (fun x : ℝ => (boxcar lam x : ℂ)) = boxcarC lam from by ext x; by_cases hx : x ∈ Set.Icc (-lam) lam <;> simp [boxcar, boxcarC, hx],
    fourier_boxcarC lam hlam ξ, smul_eq_mul, ← Complex.ofReal_mul, ← pow_two]
theorem boxcarC_plancherel_fourierTransformL2 (lam : ℝ) (hlam : 0 ≤ lam) :
    ⇑(Lp.fourierTransformₗᵢ ℝ ℂ ((memLp_boxcarC_two lam).toLp (boxcarC lam))) =ᵐ[volume]
      (fun ξ : ℝ => ((2 * lam * Real.sinc (2 * Real.pi * lam * ξ) : ℝ) : ℂ)) ∧
      ∫ ξ : ℝ, (2 * lam * Real.sinc (2 * Real.pi * lam * ξ)) ^ 2 = 2 * lam := by
  set u := (memLp_boxcarC_two lam).toLp (boxcarC lam)
  have hae : ⇑(Lp.fourierTransformₗᵢ ℝ ℂ u) =ᵐ[volume] fun ξ : ℝ => ((2 * lam * Real.sinc (2 * Real.pi * lam * ξ) : ℝ) : ℂ) :=
    ((integrable_boxcarC lam).coeFn_fourier_toLp (memLp_boxcarC_two lam)).mono fun ξ hξ => hξ.trans (fourier_boxcarC lam hlam ξ)
  refine ⟨hae, ?_⟩
  have hpl := (Lp.fourierTransformₗᵢ ℝ ℂ).inner_map_map u u; rw [L2.inner_def, L2.inner_def] at hpl
  rw [show ∫ ξ : ℝ, inner ℂ (Lp.fourierTransformₗᵢ ℝ ℂ u ξ) (Lp.fourierTransformₗᵢ ℝ ℂ u ξ) =
      ((∫ ξ : ℝ, (2 * lam * Real.sinc (2 * Real.pi * lam * ξ)) ^ 2 : ℝ) : ℂ) from by
        rw [← integral_complex_ofReal]
        exact integral_congr_ae (hae.mono fun ξ hξ => by dsimp only; rw [hξ, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, ← pow_two]),
    show ∫ x : ℝ, inner ℂ (u x) (u x) = ((2 * lam : ℝ) : ℂ) from by
      rw [integral_congr_ae ((memLp_boxcarC_two lam).coeFn_toLp.mono fun x hx => by
        rw [hx]; by_cases hmem : x ∈ Set.Icc (-lam) lam <;> simp [boxcar, boxcarC, hmem] :
        ∀ᵐ x ∂volume, inner ℂ (u x) (u x) = ((boxcar lam x : ℝ) : ℂ)),
        integral_complex_ofReal, boxcar, integral_indicator_one measurableSet_Icc, Measure.real_def, Real.volume_Icc,
        show lam - -lam = 2 * lam by ring, ENNReal.toReal_ofReal (by linarith)]] at hpl
  exact Complex.ofReal_injective hpl
theorem unit_tent_structureFactor_duality :
    (∀ ξ : ℝ, 𝓕 (fun t : ℝ => ((max (1 - |t|) 0 : ℝ) : ℂ)) ξ = (((Real.sinc (Real.pi * ξ)) ^ 2 : ℝ) : ℂ)) ∧
      ∫ ξ : ℝ, (Real.sinc (Real.pi * ξ)) ^ 2 = 1 := by
  have h1 := fourier_tent_eq_sinc_sq (1 / 2) (by norm_num); have h2 := (boxcarC_plancherel_fourierTransformL2 (1 / 2) (by norm_num)).2
  simp_rw [(by norm_num : 2 * ((1 : ℝ) / 2) = 1), (fun ξ : ℝ => by ring : ∀ ξ : ℝ, 2 * Real.pi * ((1 : ℝ) / 2) * ξ = Real.pi * ξ), one_mul] at h1 h2
  exact ⟨h1, h2⟩

end
end PhysProof.Quantum.FermionSineDPP

assert_pure_kernel PhysProof.Quantum.FermionSineDPP.ringMode_orthonormal
assert_pure_kernel PhysProof.Quantum.FermionSineDPP.slaterTwoPoint_bounds
assert_pure_kernel PhysProof.Quantum.FermionSineDPP.coincidence_statistics_controls
assert_pure_kernel PhysProof.Quantum.FermionSineDPP.normSlaterPairCorr_eq_div
assert_pure_kernel PhysProof.Quantum.FermionSineDPP.fermionSineKernel_pairCorrelation_tendsto
assert_pure_kernel PhysProof.Quantum.FermionSineDPP.fermionSineKernel_pairCorrelation_quadratic_sandwich
assert_pure_kernel PhysProof.Quantum.FermionSineDPP.fermionSineKernel_pairCorrelation_isBigO
assert_pure_kernel PhysProof.Quantum.FermionSineDPP.unit_tent_structureFactor_duality
