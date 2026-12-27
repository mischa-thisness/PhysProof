import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! GOE RMT Universality — 2x2 matrices only: rotation-invariant gap, level repulsion, and Wigner's surmise from a planar Gaussian; no universality theorem. -/

set_option linter.style.longLine false

namespace PhysProof.Physics.Quantum.GOERMTUniversality

noncomputable section

open scoped Matrix

def goeMatrix2 (a b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a, b; b, c]

def goeDiscriminant (a b c : ℝ) : ℝ :=
  (a - c) ^ 2 + 4 * b ^ 2

def goeGap (a b c : ℝ) : ℝ :=
  Real.sqrt (goeDiscriminant a b c)

def goeEigPlus (a b c : ℝ) : ℝ :=
  (a + c + goeGap a b c) / 2

def goeEigMinus (a b c : ℝ) : ℝ :=
  (a + c - goeGap a b c) / 2

def so2Rotation (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

def wignerGOE (s : ℝ) : ℝ :=
  (Real.pi / 2) * s * Real.exp (-Real.pi * s ^ 2 / 4)

def wignerGOEAntideriv (s : ℝ) : ℝ :=
  -Real.exp (-Real.pi * s ^ 2 / 4)

def poissonSpacing (s : ℝ) : ℝ :=
  Real.exp (-s)

def wignerGUE (s : ℝ) : ℝ :=
  (32 / Real.pi ^ 2) * s ^ 2 * Real.exp (-4 * s ^ 2 / Real.pi)

theorem goeMatrix2_transpose (a b c : ℝ) :
    (goeMatrix2 a b c)ᵀ = goeMatrix2 a b c := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [goeMatrix2]

theorem goeMatrix2_trace (a b c : ℝ) :
    (goeMatrix2 a b c).trace = a + c := by
  simp [goeMatrix2, Matrix.trace_fin_two]

theorem goeMatrix2_det (a b c : ℝ) :
    (goeMatrix2 a b c).det = a * c - b ^ 2 := by
  simp [goeMatrix2, Matrix.det_fin_two]
  ring

theorem goeDiscriminant_nonneg (a b c : ℝ) :
    0 ≤ goeDiscriminant a b c := by
  unfold goeDiscriminant
  positivity

theorem goeGap_nonneg (a b c : ℝ) :
    0 ≤ goeGap a b c :=
  Real.sqrt_nonneg (goeDiscriminant a b c)

theorem goeEig_sum (a b c : ℝ) :
    goeEigPlus a b c + goeEigMinus a b c = (goeMatrix2 a b c).trace := by
  rw [goeMatrix2_trace]
  unfold goeEigPlus goeEigMinus
  ring

theorem goeEig_mul (a b c : ℝ) :
    goeEigPlus a b c * goeEigMinus a b c = (goeMatrix2 a b c).det := by
  rw [goeMatrix2_det]
  unfold goeEigPlus goeEigMinus goeGap
  have hsq : Real.sqrt (goeDiscriminant a b c) ^ 2 = goeDiscriminant a b c :=
    Real.sq_sqrt (goeDiscriminant_nonneg a b c)
  have halg : ((a + c + Real.sqrt (goeDiscriminant a b c)) / 2) *
      ((a + c - Real.sqrt (goeDiscriminant a b c)) / 2) =
      ((a + c) ^ 2 - Real.sqrt (goeDiscriminant a b c) ^ 2) / 4 := by
    ring
  rw [halg, hsq]
  unfold goeDiscriminant
  ring

theorem goeEig_sub (a b c : ℝ) :
    goeEigPlus a b c - goeEigMinus a b c = goeGap a b c := by
  unfold goeEigPlus goeEigMinus
  ring

theorem goeEig_charpoly_roots (a b c : ℝ) :
    (goeEigPlus a b c) ^ 2 - (goeMatrix2 a b c).trace * goeEigPlus a b c +
        (goeMatrix2 a b c).det = 0 ∧
    (goeEigMinus a b c) ^ 2 - (goeMatrix2 a b c).trace * goeEigMinus a b c +
        (goeMatrix2 a b c).det = 0 := by
  rw [← goeEig_sum a b c, ← goeEig_mul a b c]
  constructor <;> ring

theorem goeDiscriminant_eq_trace_sq_sub_four_det (a b c : ℝ) :
    goeDiscriminant a b c = (goeMatrix2 a b c).trace ^ 2 - 4 * (goeMatrix2 a b c).det := by
  rw [goeMatrix2_trace, goeMatrix2_det]
  unfold goeDiscriminant
  ring

theorem so2Rotation_mul_transpose (θ : ℝ) :
    so2Rotation θ * (so2Rotation θ)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [so2Rotation, Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith [Real.sin_sq_add_cos_sq θ]

theorem so2Rotation_transpose_mul (θ : ℝ) :
    (so2Rotation θ)ᵀ * so2Rotation θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [so2Rotation, Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith [Real.sin_sq_add_cos_sq θ]

theorem so2Rotation_det (θ : ℝ) :
    (so2Rotation θ).det = 1 := by
  simp [so2Rotation, Matrix.det_fin_two]
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem so2_conj_isSymm (a b c θ : ℝ) :
    ((so2Rotation θ)ᵀ * goeMatrix2 a b c * so2Rotation θ)ᵀ =
      (so2Rotation θ)ᵀ * goeMatrix2 a b c * so2Rotation θ := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    goeMatrix2_transpose, Matrix.mul_assoc]

theorem so2_conj_trace (a b c θ : ℝ) :
    ((so2Rotation θ)ᵀ * goeMatrix2 a b c * so2Rotation θ).trace =
      (goeMatrix2 a b c).trace := by
  rw [Matrix.trace_mul_cycle, so2Rotation_mul_transpose, Matrix.one_mul]

theorem so2_conj_det (a b c θ : ℝ) :
    ((so2Rotation θ)ᵀ * goeMatrix2 a b c * so2Rotation θ).det =
      (goeMatrix2 a b c).det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, so2Rotation_det]
  ring

theorem so2_conj_preserves_goeGap (a b c θ : ℝ) :
    let H' := (so2Rotation θ)ᵀ * goeMatrix2 a b c * so2Rotation θ
    goeGap (H' 0 0) (H' 0 1) (H' 1 1) = goeGap a b c := by
  dsimp only
  set H' := (so2Rotation θ)ᵀ * goeMatrix2 a b c * so2Rotation θ
  have h10 : H' 1 0 = H' 0 1 := by
    have hsym := congrFun (congrFun (so2_conj_isSymm a b c θ) 0) 1
    simpa [H', Matrix.transpose_apply] using hsym
  have hmat : H' = goeMatrix2 (H' 0 0) (H' 0 1) (H' 1 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [goeMatrix2, h10]
  have hdisc : goeDiscriminant (H' 0 0) (H' 0 1) (H' 1 1) = goeDiscriminant a b c := by
    rw [goeDiscriminant_eq_trace_sq_sub_four_det, goeDiscriminant_eq_trace_sq_sub_four_det,
      ← hmat, so2_conj_trace, so2_conj_det]
  unfold goeGap
  rw [hdisc]

theorem goeGap_eq_zero_iff (a b c : ℝ) :
    goeGap a b c = 0 ↔ a = c ∧ b = 0 := by
  unfold goeGap
  rw [Real.sqrt_eq_zero (goeDiscriminant_nonneg a b c)]
  unfold goeDiscriminant
  constructor
  · intro h
    have hac : (a - c) ^ 2 = 0 := by nlinarith [sq_nonneg (a - c), sq_nonneg b]
    have hb2 : b ^ 2 = 0 := by nlinarith [sq_nonneg (a - c), sq_nonneg b]
    have hac0 : a - c = 0 := sq_eq_zero_iff.mp hac
    have hb0 : b = 0 := sq_eq_zero_iff.mp hb2
    exact ⟨by linarith, hb0⟩
  · rintro ⟨rfl, rfl⟩
    ring

theorem goeGap_pos_of_ne_diag (a b c : ℝ) (h : a ≠ c) :
    0 < goeGap a b c := by
  have hne : goeGap a b c ≠ 0 := fun h0 => h ((goeGap_eq_zero_iff a b c).mp h0).1
  exact lt_of_le_of_ne (goeGap_nonneg a b c) hne.symm

theorem goeGap_pos_of_offdiag_ne_zero (a b c : ℝ) (hb : b ≠ 0) :
    0 < goeGap a b c := by
  have hne : goeGap a b c ≠ 0 := fun h0 => hb ((goeGap_eq_zero_iff a b c).mp h0).2
  exact lt_of_le_of_ne (goeGap_nonneg a b c) hne.symm

theorem goe_avoided_crossing_lower_bound (a b c : ℝ) :
    2 * |b| ≤ goeGap a b c ∧ |a - c| ≤ goeGap a b c := by
  unfold goeGap
  constructor
  · rw [Real.le_sqrt (by positivity) (goeDiscriminant_nonneg a b c)]
    unfold goeDiscriminant
    have hsq : (2 * |b|) ^ 2 = 4 * b ^ 2 := by
      rw [mul_pow, sq_abs]
      ring
    rw [hsq]
    linarith [sq_nonneg (a - c)]
  · rw [Real.le_sqrt (abs_nonneg _) (goeDiscriminant_nonneg a b c)]
    unfold goeDiscriminant
    rw [sq_abs]
    linarith [sq_nonneg b]

theorem wignerGOE_nonneg {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ wignerGOE s := by
  unfold wignerGOE
  have hpi : 0 < Real.pi := Real.pi_pos
  have hexp : 0 < Real.exp (-Real.pi * s ^ 2 / 4) := Real.exp_pos _
  positivity

theorem wignerGOE_pos {s : ℝ} (hs : 0 < s) :
    0 < wignerGOE s := by
  unfold wignerGOE
  have hpi : 0 < Real.pi := Real.pi_pos
  have hexp : 0 < Real.exp (-Real.pi * s ^ 2 / 4) := Real.exp_pos _
  positivity

theorem hasDerivAt_wignerGOEAntideriv (s : ℝ) :
    HasDerivAt wignerGOEAntideriv (wignerGOE s) s := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
    simpa using hasDerivAt_pow 2 s
  have h2 : HasDerivAt (fun x : ℝ => -Real.pi * x ^ 2 / 4)
      (-Real.pi * (2 * s) / 4) s :=
    (h1.const_mul (-Real.pi)).div_const 4
  have h3 := h2.exp.fun_neg
  unfold wignerGOEAntideriv
  convert h3 using 1
  unfold wignerGOE
  ring

theorem hasDerivAt_wignerGOE (s : ℝ) :
    HasDerivAt wignerGOE
      ((Real.pi / 2) * (1 - (Real.pi / 2) * s ^ 2) *
        Real.exp (-Real.pi * s ^ 2 / 4)) s := by
  have hlin : HasDerivAt (fun x : ℝ => (Real.pi / 2) * x) (Real.pi / 2) s := by
    simpa using (hasDerivAt_id s).const_mul (Real.pi / 2)
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
    simpa using hasDerivAt_pow 2 s
  have h2 : HasDerivAt (fun x : ℝ => -Real.pi * x ^ 2 / 4)
      (-Real.pi * (2 * s) / 4) s :=
    (h1.const_mul (-Real.pi)).div_const 4
  have hprod := hlin.fun_mul h2.exp
  unfold wignerGOE
  convert hprod using 1
  ring

theorem continuous_wignerGOE :
    Continuous wignerGOE :=
  continuous_iff_continuousAt.mpr fun s => (hasDerivAt_wignerGOE s).continuousAt

theorem wignerGOE_cdf (t : ℝ) :
    ∫ s in (0 : ℝ)..t, wignerGOE s = 1 - Real.exp (-Real.pi * t ^ 2 / 4) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hasDerivAt_wignerGOEAntideriv s)
    (continuous_wignerGOE.intervalIntegrable 0 t)]
  unfold wignerGOEAntideriv
  simp
  ring

theorem wignerGOE_integral_Ioi :
    ∫ s in Set.Ioi (0 : ℝ), wignerGOE s = 1 := by
  have hsq : Filter.Tendsto (fun s : ℝ => s ^ 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_pow_atTop (by norm_num)
  have hmul : Filter.Tendsto (fun s : ℝ => (Real.pi / 4) * s ^ 2) Filter.atTop Filter.atTop :=
    hsq.const_mul_atTop (div_pos Real.pi_pos (by norm_num))
  have hexp : Filter.Tendsto (fun s : ℝ => Real.exp (-((Real.pi / 4) * s ^ 2)))
      Filter.atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
  have hlim : Filter.Tendsto wignerGOEAntideriv Filter.atTop (nhds 0) := by
    have hneg := hexp.neg
    rw [neg_zero] at hneg
    refine hneg.congr fun s => ?_
    unfold wignerGOEAntideriv
    congr 2
    ring
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' (a := (0 : ℝ))
    (fun s _ => hasDerivAt_wignerGOEAntideriv s)
    (fun s hs => wignerGOE_nonneg (le_of_lt hs))
    hlim]
  unfold wignerGOEAntideriv
  simp

theorem wignerGOE_zero_lt_poisson_zero :
    wignerGOE 0 = 0 ∧ poissonSpacing 0 = 1 ∧ wignerGOE 0 < poissonSpacing 0 := by
  unfold wignerGOE poissonSpacing
  simp

theorem deriv_wignerGOE_eq_zero_iff (s : ℝ) :
    deriv wignerGOE s = 0 ↔ s ^ 2 = 2 / Real.pi := by
  rw [(hasDerivAt_wignerGOE s).deriv]
  have hpi2 : Real.pi / 2 ≠ 0 := div_ne_zero Real.pi_ne_zero two_ne_zero
  have hexp : Real.exp (-Real.pi * s ^ 2 / 4) ≠ 0 := (Real.exp_pos _).ne'
  rw [mul_eq_zero, mul_eq_zero]
  simp only [hpi2, hexp, false_or, or_false]
  constructor
  · intro h
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have h1 : (Real.pi / 2) * s ^ 2 = 1 := by linarith
    rw [eq_div_iff hpi]
    linarith
  · intro h
    rw [h]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring

theorem wignerGOE_mode_unique {s : ℝ} (hs : 0 < s) :
    deriv wignerGOE s = 0 ↔ s = Real.sqrt (2 / Real.pi) := by
  rw [deriv_wignerGOE_eq_zero_iff]
  have hpos : 0 ≤ 2 / Real.pi := div_nonneg (by norm_num) Real.pi_pos.le
  constructor
  · intro hsq
    rw [← hsq, Real.sqrt_sq hs.le]
  · intro heq
    rw [heq, Real.sq_sqrt hpos]

theorem wignerGUE_div_wignerGOE_eq {s : ℝ} (hs : s ≠ 0) :
    wignerGUE s / wignerGOE s =
      (64 / Real.pi ^ 3) * s * Real.exp ((Real.pi / 4 - 4 / Real.pi) * s ^ 2) := by
  unfold wignerGUE wignerGOE
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hexp_div : Real.exp (-4 * s ^ 2 / Real.pi) / Real.exp (-Real.pi * s ^ 2 / 4) =
      Real.exp ((Real.pi / 4 - 4 / Real.pi) * s ^ 2) := by
    rw [← Real.exp_sub]
    congr 1
    field_simp [hpi]
    ring
  calc
    (32 / Real.pi ^ 2) * s ^ 2 * Real.exp (-4 * s ^ 2 / Real.pi) /
        ((Real.pi / 2) * s * Real.exp (-Real.pi * s ^ 2 / 4))
      = ((32 / Real.pi ^ 2) * s ^ 2 / ((Real.pi / 2) * s)) *
          (Real.exp (-4 * s ^ 2 / Real.pi) / Real.exp (-Real.pi * s ^ 2 / 4)) := by
            rw [mul_div_mul_comm]
    _ = (64 / Real.pi ^ 3) * s * Real.exp ((Real.pi / 4 - 4 / Real.pi) * s ^ 2) := by
            rw [hexp_div]
            congr 1
            field_simp [hpi, hs]
            ring

theorem wignerGUE_div_wignerGOE_tendsto_zero :
    Filter.Tendsto (fun s : ℝ => wignerGUE s / wignerGOE s)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let g : ℝ → ℝ := fun s =>
    (64 / Real.pi ^ 3) * s * Real.exp ((Real.pi / 4 - 4 / Real.pi) * s ^ 2)
  have hcont : Continuous g :=
    (continuous_const.mul continuous_id).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
  have hg0 : g 0 = 0 := by simp [g]
  have hlim : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h0 : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds (g 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (hcont.continuousAt (x := (0 : ℝ))).tendsto
    rwa [hg0] at h0
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (wignerGUE_div_wignerGOE_eq (ne_of_gt hs)).symm

theorem wignerGOE_div_poisson_tendsto_zero :
    Filter.Tendsto (fun s : ℝ => wignerGOE s / poissonSpacing s)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hcont_p : Continuous poissonSpacing :=
    Real.continuous_exp.comp continuous_neg
  have hlim : Filter.Tendsto (fun s : ℝ => wignerGOE s / poissonSpacing s)
      (nhds 0) (nhds (wignerGOE 0 / poissonSpacing 0)) :=
    continuous_wignerGOE.continuousAt.tendsto.div hcont_p.continuousAt.tendsto
      (by simp [poissonSpacing])
  rw [wignerGOE_zero_lt_poisson_zero.1, wignerGOE_zero_lt_poisson_zero.2.1, zero_div] at hlim
  exact tendsto_nhdsWithin_of_tendsto_nhds hlim

theorem goe_two_by_two_gap_and_wigner_formula :
    (∀ a b c θ : ℝ,
      let H' := (so2Rotation θ)ᵀ * goeMatrix2 a b c * so2Rotation θ
      H'.trace = (goeMatrix2 a b c).trace ∧
      H'.det = (goeMatrix2 a b c).det ∧
      goeGap (H' 0 0) (H' 0 1) (H' 1 1) = goeGap a b c) ∧
    (∀ a b c : ℝ, goeGap a b c = 0 ↔ a = c ∧ b = 0) ∧
    (∫ s in Set.Ioi (0 : ℝ), wignerGOE s = 1) ∧
    (∀ t : ℝ, ∫ s in (0 : ℝ)..t, wignerGOE s = 1 - Real.exp (-Real.pi * t ^ 2 / 4)) ∧
    (wignerGOE 0 = 0 ∧ poissonSpacing 0 = 1 ∧ wignerGOE 0 < poissonSpacing 0) ∧
    (∀ s : ℝ, 0 < s → (deriv wignerGOE s = 0 ↔ s = Real.sqrt (2 / Real.pi))) ∧
    Filter.Tendsto (fun s : ℝ => wignerGUE s / wignerGOE s)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  ⟨fun a b c θ => ⟨so2_conj_trace a b c θ, so2_conj_det a b c θ,
      so2_conj_preserves_goeGap a b c θ⟩,
    goeGap_eq_zero_iff,
    wignerGOE_integral_Ioi,
    wignerGOE_cdf,
    wignerGOE_zero_lt_poisson_zero,
    fun _ hs => wignerGOE_mode_unique hs,
    wignerGUE_div_wignerGOE_tendsto_zero⟩

def wignerGOECDF (r : ℝ) : ℝ :=
  1 - Real.exp (-Real.pi * r ^ 2 / 4)

def goeGaussianVariance : ℝ :=
  2 / Real.pi

def goe1DGaussianDensity (σSq x : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi * σSq)) * Real.exp (-x ^ 2 / (2 * σSq))

def goe2DGaussianDensity (p : ℝ × ℝ) : ℝ :=
  (1 / (2 * Real.pi * goeGaussianVariance)) *
    Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / (2 * goeGaussianVariance))

theorem goeGap_eq_norm_coords (a b c : ℝ) :
    goeGap a b c = Real.sqrt ((a - c) ^ 2 + (2 * b) ^ 2) ∧
    goeGap a b c / 2 = Real.sqrt (((a - c) / 2) ^ 2 + b ^ 2) := by
  constructor
  · unfold goeGap goeDiscriminant
    congr 1
    ring
  · unfold goeGap goeDiscriminant
    have hnonneg : 0 ≤ ((a - c) / 2) ^ 2 + b ^ 2 := by positivity
    have h4 : (a - c) ^ 2 + 4 * b ^ 2 = 2 ^ 2 * (((a - c) / 2) ^ 2 + b ^ 2) := by ring
    rw [h4, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    ring

theorem goe2DGaussianDensity_eq (p : ℝ × ℝ) :
    goe2DGaussianDensity p = (1 / 4) * Real.exp (-Real.pi * (p.1 ^ 2 + p.2 ^ 2) / 4) := by
  unfold goe2DGaussianDensity goeGaussianVariance
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  congr 1
  · field_simp [hpi]
    ring
  · congr 1
    field_simp [hpi]
    ring

theorem goe2DGaussianDensity_eq_prod (p : ℝ × ℝ) :
    goe2DGaussianDensity p =
      goe1DGaussianDensity goeGaussianVariance p.1 *
        goe1DGaussianDensity goeGaussianVariance p.2 := by
  unfold goe2DGaussianDensity goe1DGaussianDensity goeGaussianVariance
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h4 : 2 * Real.pi * (2 / Real.pi) = 4 := by
    field_simp [hpi]
    ring
  rw [h4]
  have hsq : Real.sqrt 4 * Real.sqrt 4 = 4 := by
    rw [← sq, Real.sq_sqrt (by norm_num)]
  calc
    (1 / 4 : ℝ) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / (2 * (2 / Real.pi)))
      = ((1 / Real.sqrt 4) * (1 / Real.sqrt 4)) *
          (Real.exp (-p.1 ^ 2 / (2 * (2 / Real.pi))) *
            Real.exp (-p.2 ^ 2 / (2 * (2 / Real.pi)))) := by
          rw [← Real.exp_add]
          congr 1
          · rw [div_mul_div_comm, one_mul, hsq]
          · congr 1
            ring
    _ = (1 / Real.sqrt 4 * Real.exp (-p.1 ^ 2 / (2 * (2 / Real.pi)))) *
          (1 / Real.sqrt 4 * Real.exp (-p.2 ^ 2 / (2 * (2 / Real.pi)))) := by
          ring

theorem hasDerivAt_wignerGOECDF (r : ℝ) :
    HasDerivAt wignerGOECDF (wignerGOE r) r := by
  have h := (hasDerivAt_const r (1 : ℝ)).fun_add (hasDerivAt_wignerGOEAntideriv r)
  unfold wignerGOECDF
  convert h using 1
  · funext s
    unfold wignerGOEAntideriv
    ring
  · ring

private theorem hasDerivAt_wignerGOEMeanAux (s : ℝ) :
    HasDerivAt (fun x : ℝ => -x * Real.exp (-Real.pi * x ^ 2 / 4))
      (s * wignerGOE s - Real.exp (-(Real.pi / 4) * s ^ 2)) s := by
  have hlin : HasDerivAt (fun x : ℝ => -x) (-1) s := (hasDerivAt_id s).neg
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
    simpa using hasDerivAt_pow 2 s
  have h2 : HasDerivAt (fun x : ℝ => -Real.pi * x ^ 2 / 4)
      (-Real.pi * (2 * s) / 4) s :=
    (h1.const_mul (-Real.pi)).div_const 4
  have hprod := hlin.fun_mul h2.exp
  convert hprod using 1
  have hexp : Real.exp (-(Real.pi / 4) * s ^ 2) = Real.exp (-Real.pi * s ^ 2 / 4) := by
    congr 1
    ring
  rw [hexp]
  unfold wignerGOE
  ring

private theorem tendsto_wignerGOEMeanAux_atTop :
    Filter.Tendsto (fun s : ℝ => -s * Real.exp (-Real.pi * s ^ 2 / 4))
      Filter.atTop (nhds 0) := by
  have hinv : Filter.Tendsto (fun s : ℝ => (4 / Real.pi) * s⁻¹) Filter.atTop (nhds 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (4 / Real.pi)
  refine squeeze_zero_norm' ?_ hinv
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs
  have hpi : 0 < Real.pi := Real.pi_pos
  have hexp_pos : 0 < Real.exp (-Real.pi * s ^ 2 / 4) := Real.exp_pos _
  have hnorm : ‖-s * Real.exp (-Real.pi * s ^ 2 / 4)‖ = s * Real.exp (-Real.pi * s ^ 2 / 4) := by
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hs, abs_of_pos hexp_pos]
  rw [hnorm]
  have harg : -Real.pi * s ^ 2 / 4 = -((Real.pi / 4) * s ^ 2) := by ring
  rw [harg, Real.exp_neg]
  have hle_exp : (Real.pi / 4) * s ^ 2 ≤ Real.exp ((Real.pi / 4) * s ^ 2) := by
    linarith [Real.add_one_le_exp ((Real.pi / 4) * s ^ 2)]
  have hpos_arg : 0 < (Real.pi / 4) * s ^ 2 := by positivity
  have hinv_le : (Real.exp ((Real.pi / 4) * s ^ 2))⁻¹ ≤ ((Real.pi / 4) * s ^ 2)⁻¹ :=
    inv_anti₀ hpos_arg hle_exp
  calc
    s * (Real.exp ((Real.pi / 4) * s ^ 2))⁻¹
      ≤ s * ((Real.pi / 4) * s ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hinv_le hs.le
    _ = (4 / Real.pi) * s⁻¹ := by
          field_simp [hpi.ne', hs.ne']

theorem wignerGOE_mean_spacing :
    ∫ s in Set.Ioi (0 : ℝ), s * wignerGOE s = 1 := by
  have hb : 0 < Real.pi / 4 := div_pos Real.pi_pos (by norm_num)
  have hint_exp : MeasureTheory.IntegrableOn
      (fun s : ℝ => Real.exp (-(Real.pi / 4) * s ^ 2)) (Set.Ioi (0 : ℝ)) :=
    (integrable_exp_neg_mul_sq hb).integrableOn
  have hint_rpow : MeasureTheory.IntegrableOn
      (fun s : ℝ => s ^ (2 : ℝ) * Real.exp (-(Real.pi / 4) * s ^ 2)) (Set.Ioi (0 : ℝ)) :=
    (integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1 : ℝ) < 2)).integrableOn
  have hint_sw : MeasureTheory.IntegrableOn
      (fun s : ℝ => s * wignerGOE s) (Set.Ioi (0 : ℝ)) := by
    have hmul : MeasureTheory.IntegrableOn
        (fun s : ℝ => (Real.pi / 2) * (s ^ (2 : ℝ) * Real.exp (-(Real.pi / 4) * s ^ 2)))
        (Set.Ioi (0 : ℝ)) :=
      hint_rpow.const_mul (Real.pi / 2)
    refine hmul.congr_fun (fun s _ => ?_) measurableSet_Ioi
    dsimp only
    unfold wignerGOE
    have hsq : s ^ (2 : ℝ) = s ^ 2 := Real.rpow_two s
    have hexp : Real.exp (-(Real.pi / 4) * s ^ 2) = Real.exp (-Real.pi * s ^ 2 / 4) := by
      congr 1
      ring
    rw [hsq, hexp]
    ring
  have hsub_int : MeasureTheory.IntegrableOn
      (fun s : ℝ => s * wignerGOE s - Real.exp (-(Real.pi / 4) * s ^ 2)) (Set.Ioi (0 : ℝ)) :=
    hint_sw.sub hint_exp
  have hdiff : ∫ s in Set.Ioi (0 : ℝ),
      (s * wignerGOE s - Real.exp (-(Real.pi / 4) * s ^ 2)) = 0 := by
    have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
      (a := (0 : ℝ))
      (fun s _ => hasDerivAt_wignerGOEMeanAux s)
      hsub_int
      tendsto_wignerGOEMeanAux_atTop
    simpa using hftc
  rw [MeasureTheory.integral_sub hint_sw hint_exp] at hdiff
  have hgauss : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(Real.pi / 4) * s ^ 2) = 1 := by
    rw [integral_gaussian_Ioi (Real.pi / 4)]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hdiv : Real.pi / (Real.pi / 4) = 4 := by
      field_simp [hpi]
    rw [hdiv]
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hsqrt4]
    norm_num
  linarith

private theorem polar_coord_norm_sq (p : ℝ × ℝ) :
    (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
  simp only [polarCoord_symm_apply]
  have hsc := Real.cos_sq_add_sin_sq p.2
  calc
    (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
      = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
    _ = p.1 ^ 2 := by rw [hsc, mul_one]

private theorem integral_Ioo_neg_pi_pi_one :
    ∫ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ) = 2 * Real.pi := by
  rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le]
  · ring
  · linarith [Real.pi_pos]

theorem goe_2d_gaussian_disk_eq_wignerGOECDF {r : ℝ} (hr : 0 ≤ r) :
    ∫ p in {p : ℝ × ℝ | Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ≤ r}, goe2DGaussianDensity p =
      wignerGOECDF r := by
  let D : Set (ℝ × ℝ) := {p : ℝ × ℝ | Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ≤ r}
  have hcont_rad : Continuous (fun p : ℝ × ℝ => Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) :=
    Real.continuous_sqrt.comp
      ((continuous_fst.pow 2).add (continuous_snd.pow 2))
  have hD_meas : MeasurableSet D :=
    (isClosed_Iic.preimage hcont_rad).measurableSet
  rw [← MeasureTheory.integral_indicator hD_meas,
    ← integral_comp_polarCoord_symm (D.indicator goe2DGaussianDensity)]
  have hcongr :
      ∫ p in polarCoord.target,
          p.1 • D.indicator goe2DGaussianDensity (polarCoord.symm p) =
        ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          ((Set.Iic r).indicator
            (fun ρ : ℝ => (1 / 4) * ρ * Real.exp (-Real.pi * ρ ^ 2 / 4)) p.1) * (1 : ℝ) := by
    refine MeasureTheory.setIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
    have hρ : 0 < p.1 := hp.1
    have hrad : Real.sqrt ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) = p.1 := by
      rw [polar_coord_norm_sq, Real.sqrt_sq hρ.le]
    have hmem : polarCoord.symm p ∈ D ↔ p.1 ∈ Set.Iic r := by
      simp only [D, Set.mem_ofPred_eq, Set.mem_Iic, hrad]
    simp only [smul_eq_mul, mul_one, Set.indicator, hmem]
    split_ifs
    · rw [goe2DGaussianDensity_eq, polar_coord_norm_sq]
      ring
    · ring
  rw [hcongr,
    show (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) =
      MeasureTheory.volume.prod MeasureTheory.volume from rfl,
    MeasureTheory.setIntegral_prod_mul
      (f := (Set.Iic r).indicator (fun ρ : ℝ => (1 / 4) * ρ * Real.exp (-Real.pi * ρ ^ 2 / 4)))
      (g := fun _ : ℝ => (1 : ℝ)),
    integral_Ioo_neg_pi_pi_one]
  rw [MeasureTheory.setIntegral_indicator measurableSet_Iic, Set.inter_comm]
  have hIoc : Set.Iic r ∩ Set.Ioi (0 : ℝ) = Set.Ioc 0 r := by
    ext x
    simp [and_comm]
  rw [hIoc, ← intervalIntegral.integral_of_le hr, mul_comm, ← intervalIntegral.integral_const_mul]
  have hfn : (fun ρ : ℝ => 2 * Real.pi * ((1 / 4) * ρ * Real.exp (-Real.pi * ρ ^ 2 / 4))) =
      wignerGOE := by
    funext ρ
    unfold wignerGOE
    ring
  rw [hfn, wignerGOE_cdf r]
  rfl

theorem goe_2d_gaussian_disk_sq_eq_wignerGOECDF {r : ℝ} (hr : 0 ≤ r) :
    ∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ r ^ 2}, goe2DGaussianDensity p =
      wignerGOECDF r := by
  have hset : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ r ^ 2} =
      {p : ℝ × ℝ | Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ≤ r} := by
    ext p
    simp only [Set.mem_ofPred_eq, Real.sqrt_le_iff]
    constructor
    · intro h
      exact ⟨hr, h⟩
    · intro h
      exact h.2
  rw [hset]
  exact goe_2d_gaussian_disk_eq_wignerGOECDF hr

theorem goe_2d_gaussian_total_mass :
    ∫ p : ℝ × ℝ, goe2DGaussianDensity p = 1 := by
  rw [← integral_comp_polarCoord_symm goe2DGaussianDensity]
  have hcongr :
      ∫ p in polarCoord.target,
          p.1 • goe2DGaussianDensity (polarCoord.symm p) =
        ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          ((1 / 4) * p.1 * Real.exp (-Real.pi * p.1 ^ 2 / 4)) * (1 : ℝ) := by
    refine MeasureTheory.setIntegral_congr_fun polarCoord.open_target.measurableSet fun p _ => ?_
    simp only [smul_eq_mul, mul_one, goe2DGaussianDensity_eq, polar_coord_norm_sq]
    ring
  rw [hcongr,
    show (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) =
      MeasureTheory.volume.prod MeasureTheory.volume from rfl,
    MeasureTheory.setIntegral_prod_mul
      (f := fun ρ : ℝ => (1 / 4) * ρ * Real.exp (-Real.pi * ρ ^ 2 / 4))
      (g := fun _ : ℝ => (1 : ℝ)),
    integral_Ioo_neg_pi_pi_one,
    mul_comm, ← MeasureTheory.integral_const_mul]
  have hfn : (fun ρ : ℝ => 2 * Real.pi * ((1 / 4) * ρ * Real.exp (-Real.pi * ρ ^ 2 / 4))) =
      wignerGOE := by
    funext ρ
    unfold wignerGOE
    ring
  rw [hfn, wignerGOE_integral_Ioi]

theorem goe_2d_gaussian_mean_radius :
    ∫ p : ℝ × ℝ, Real.sqrt (p.1 ^ 2 + p.2 ^ 2) * goe2DGaussianDensity p = 1 := by
  rw [← integral_comp_polarCoord_symm
    (fun p : ℝ × ℝ => Real.sqrt (p.1 ^ 2 + p.2 ^ 2) * goe2DGaussianDensity p)]
  have hcongr :
      ∫ p in polarCoord.target,
          p.1 • (Real.sqrt ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) *
            goe2DGaussianDensity (polarCoord.symm p)) =
        ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          ((1 / 4) * p.1 ^ 2 * Real.exp (-Real.pi * p.1 ^ 2 / 4)) * (1 : ℝ) := by
    refine MeasureTheory.setIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
    have hrad : Real.sqrt ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) = p.1 := by
      rw [polar_coord_norm_sq, Real.sqrt_sq hp.1.le]
    rw [hrad]
    simp only [smul_eq_mul, mul_one, goe2DGaussianDensity_eq, polar_coord_norm_sq]
    ring
  rw [hcongr,
    show (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) =
      MeasureTheory.volume.prod MeasureTheory.volume from rfl,
    MeasureTheory.setIntegral_prod_mul
      (f := fun ρ : ℝ => (1 / 4) * ρ ^ 2 * Real.exp (-Real.pi * ρ ^ 2 / 4))
      (g := fun _ : ℝ => (1 : ℝ)),
    integral_Ioo_neg_pi_pi_one,
    mul_comm, ← MeasureTheory.integral_const_mul]
  have hfn : (fun ρ : ℝ => 2 * Real.pi * ((1 / 4) * ρ ^ 2 * Real.exp (-Real.pi * ρ ^ 2 / 4))) =
      fun ρ : ℝ => ρ * wignerGOE ρ := by
    funext ρ
    unfold wignerGOE
    ring
  rw [hfn, wignerGOE_mean_spacing]

theorem goe_wigner_surmise_from_gaussian_measure :
    (∀ a b c : ℝ,
      goeGap a b c = Real.sqrt ((a - c) ^ 2 + (2 * b) ^ 2) ∧
      goeGap a b c / 2 = Real.sqrt (((a - c) / 2) ^ 2 + b ^ 2)) ∧
    (∀ p : ℝ × ℝ,
      goe2DGaussianDensity p =
        goe1DGaussianDensity goeGaussianVariance p.1 *
          goe1DGaussianDensity goeGaussianVariance p.2) ∧
    (∫ p : ℝ × ℝ, goe2DGaussianDensity p = 1) ∧
    (∀ r : ℝ, 0 ≤ r →
      ∫ p in {p : ℝ × ℝ | Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ≤ r}, goe2DGaussianDensity p =
        wignerGOECDF r) ∧
    (∀ r : ℝ, HasDerivAt wignerGOECDF (wignerGOE r) r) ∧
    (∫ s in Set.Ioi (0 : ℝ), wignerGOE s = 1) ∧
    (∫ s in Set.Ioi (0 : ℝ), s * wignerGOE s = 1) ∧
    (∫ p : ℝ × ℝ, Real.sqrt (p.1 ^ 2 + p.2 ^ 2) * goe2DGaussianDensity p = 1) :=
  ⟨goeGap_eq_norm_coords,
    goe2DGaussianDensity_eq_prod,
    goe_2d_gaussian_total_mass,
    fun _ hr => goe_2d_gaussian_disk_eq_wignerGOECDF hr,
    hasDerivAt_wignerGOECDF,
    wignerGOE_integral_Ioi,
    wignerGOE_mean_spacing,
    goe_2d_gaussian_mean_radius⟩

end

end PhysProof.Physics.Quantum.GOERMTUniversality

assert_no_sorry PhysProof.Physics.Quantum.GOERMTUniversality.so2_conj_preserves_goeGap
assert_pure_kernel PhysProof.Physics.Quantum.GOERMTUniversality.so2_conj_preserves_goeGap
assert_no_sorry PhysProof.Physics.Quantum.GOERMTUniversality.goeGap_eq_zero_iff
assert_pure_kernel PhysProof.Physics.Quantum.GOERMTUniversality.goeGap_eq_zero_iff
assert_no_sorry PhysProof.Physics.Quantum.GOERMTUniversality.wignerGOE_cdf
assert_pure_kernel PhysProof.Physics.Quantum.GOERMTUniversality.wignerGOE_cdf
assert_no_sorry PhysProof.Physics.Quantum.GOERMTUniversality.wignerGOE_integral_Ioi
assert_pure_kernel PhysProof.Physics.Quantum.GOERMTUniversality.wignerGOE_integral_Ioi
assert_no_sorry PhysProof.Physics.Quantum.GOERMTUniversality.wignerGOE_mode_unique
assert_pure_kernel PhysProof.Physics.Quantum.GOERMTUniversality.wignerGOE_mode_unique
assert_no_sorry PhysProof.Physics.Quantum.GOERMTUniversality.wignerGUE_div_wignerGOE_tendsto_zero
assert_pure_kernel PhysProof.Physics.Quantum.GOERMTUniversality.wignerGUE_div_wignerGOE_tendsto_zero
assert_no_sorry PhysProof.Physics.Quantum.GOERMTUniversality.goe_two_by_two_gap_and_wigner_formula
assert_pure_kernel PhysProof.Physics.Quantum.GOERMTUniversality.goe_two_by_two_gap_and_wigner_formula
assert_no_sorry PhysProof.Physics.Quantum.GOERMTUniversality.wignerGOE_mean_spacing
assert_pure_kernel PhysProof.Physics.Quantum.GOERMTUniversality.wignerGOE_mean_spacing
assert_no_sorry PhysProof.Physics.Quantum.GOERMTUniversality.goe_2d_gaussian_disk_eq_wignerGOECDF
assert_pure_kernel PhysProof.Physics.Quantum.GOERMTUniversality.goe_2d_gaussian_disk_eq_wignerGOECDF
assert_no_sorry PhysProof.Physics.Quantum.GOERMTUniversality.goe_2d_gaussian_total_mass
assert_pure_kernel PhysProof.Physics.Quantum.GOERMTUniversality.goe_2d_gaussian_total_mass
assert_no_sorry PhysProof.Physics.Quantum.GOERMTUniversality.goe_2d_gaussian_mean_radius
assert_pure_kernel PhysProof.Physics.Quantum.GOERMTUniversality.goe_2d_gaussian_mean_radius
assert_no_sorry PhysProof.Physics.Quantum.GOERMTUniversality.goe_wigner_surmise_from_gaussian_measure
assert_pure_kernel PhysProof.Physics.Quantum.GOERMTUniversality.goe_wigner_surmise_from_gaussian_measure
