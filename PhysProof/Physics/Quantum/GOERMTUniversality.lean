import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! GOE Random Matrix Universality — Exact 2x2 GOE level repulsion, SO(2) invariance, and Wigner surmise normalization. -/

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

theorem goe_rmt_universality_and_wigner_surmise :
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
assert_no_sorry PhysProof.Physics.Quantum.GOERMTUniversality.goe_rmt_universality_and_wigner_surmise
assert_pure_kernel PhysProof.Physics.Quantum.GOERMTUniversality.goe_rmt_universality_and_wigner_surmise
