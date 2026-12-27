import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import Mathlib.Util.AssertNoSorry

/-! 2D Yang-Mills — Closed-form gap g²(N²−1)/(4N) of 2D SU(N) Yang-Mills; the names with SU2 and an integer j cover integer spin only, partitionFunction_SO3 is the SO(3) sum. -/

noncomputable section

namespace PhysProof.TwoDimensional

def quadraticCasimir_SU2 (j : ℕ) : ℝ := (j : ℝ) * ((j : ℝ) + 1)

@[simp]
theorem quadraticCasimir_SU2_zero : quadraticCasimir_SU2 0 = 0 := by
  simp [quadraticCasimir_SU2]

@[simp]
theorem quadraticCasimir_SU2_one : quadraticCasimir_SU2 1 = 2 := by
  simp [quadraticCasimir_SU2]
  ring

theorem quadraticCasimir_SU2_nonneg (j : ℕ) : 0 ≤ quadraticCasimir_SU2 j := by
  unfold quadraticCasimir_SU2
  positivity

theorem quadraticCasimir_SU2_pos {j : ℕ} (hj : 0 < j) : 0 < quadraticCasimir_SU2 j := by
  unfold quadraticCasimir_SU2
  apply mul_pos
  · exact Nat.cast_pos.mpr hj
  · linarith [Nat.cast_nonneg (α := ℝ) j]

theorem quadraticCasimir_SU2_strictMono : StrictMono quadraticCasimir_SU2 := by
  intro a b hab
  unfold quadraticCasimir_SU2
  have ha : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
  nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]

theorem casimir_gap_SU2 : quadraticCasimir_SU2 1 - quadraticCasimir_SU2 0 = 2 := by
  simp

def repDim_SU2 (j : ℕ) : ℕ := 2 * j + 1

@[simp]
theorem repDim_SU2_zero : repDim_SU2 0 = 1 := by simp [repDim_SU2]

@[simp]
theorem repDim_SU2_one : repDim_SU2 1 = 3 := by simp [repDim_SU2]

theorem repDim_SU2_pos (j : ℕ) : 0 < repDim_SU2 j := by
  unfold repDim_SU2; omega

def transferMatrixEigenvalue_SU2 (g : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-(g ^ 2) * quadraticCasimir_SU2 j / 2)

@[simp]
theorem transferMatrixEigenvalue_SU2_trivial (g : ℝ) :
    transferMatrixEigenvalue_SU2 g 0 = 1 := by
  simp [transferMatrixEigenvalue_SU2]

theorem transferMatrixEigenvalue_SU2_adjoint (g : ℝ) :
    transferMatrixEigenvalue_SU2 g 1 = Real.exp (-(g ^ 2)) := by
  simp only [transferMatrixEigenvalue_SU2, quadraticCasimir_SU2_one]
  ring_nf

theorem transferMatrixEigenvalue_SU2_pos (g : ℝ) (j : ℕ) :
    0 < transferMatrixEigenvalue_SU2 g j := by
  exact Real.exp_pos _

theorem transferMatrixEigenvalue_SU2_le_one (g : ℝ) (j : ℕ) :
    transferMatrixEigenvalue_SU2 g j ≤ 1 := by
  rw [transferMatrixEigenvalue_SU2, ← Real.exp_zero]
  apply Real.exp_le_exp_of_le
  apply div_nonpos_of_nonpos_of_nonneg
  · nlinarith [sq_nonneg g, quadraticCasimir_SU2_nonneg j]
  · norm_num

theorem transferMatrixEigenvalue_SU2_strictAnti (g : ℝ) (hg : g ≠ 0) :
    StrictAnti (transferMatrixEigenvalue_SU2 g) := by
  intro a b hab
  simp only [transferMatrixEigenvalue_SU2]
  apply Real.exp_strictMono
  apply div_lt_div_of_pos_right _ (by norm_num : (0 : ℝ) < 2)
  have hC := quadraticCasimir_SU2_strictMono hab
  nlinarith [sq_nonneg g, sq_pos_of_ne_zero hg]

theorem transferMatrixEigenvalue_SU2_gap (g : ℝ) (hg : g ≠ 0) :
    transferMatrixEigenvalue_SU2 g 1 < transferMatrixEigenvalue_SU2 g 0 :=
  transferMatrixEigenvalue_SU2_strictAnti g hg (by omega : (0 : ℕ) < 1)

def adjointEnergy_2D_SU2 (g : ℝ) : ℝ := g ^ 2

def adjointEnergy_2D_SUN (g : ℝ) (N : ℕ) : ℝ := g ^ 2 * (N : ℝ) / 2

theorem adjointEnergy_2D_SUN_pos {g : ℝ} {N : ℕ} (hg : 0 < g) (hN : 0 < N) :
    0 < adjointEnergy_2D_SUN g N := by
  unfold adjointEnergy_2D_SUN
  apply div_pos
  · exact mul_pos (sq_pos_of_pos hg) (Nat.cast_pos.mpr hN)
  · norm_num

theorem adjointEnergy_2D_SU2_eq (g : ℝ) : adjointEnergy_2D_SUN g 2 = adjointEnergy_2D_SU2 g := by
  simp only [adjointEnergy_2D_SUN, adjointEnergy_2D_SU2]; ring

theorem adjointEnergy_2D_SU2_pos {g : ℝ} (hg : 0 < g) : 0 < adjointEnergy_2D_SU2 g := by
  rw [← adjointEnergy_2D_SU2_eq]
  exact adjointEnergy_2D_SUN_pos hg (by omega)

theorem transferMatrix_ratio_eq_adjointEnergy (g : ℝ) :
    -Real.log (transferMatrixEigenvalue_SU2 g 1 / transferMatrixEigenvalue_SU2 g 0)
      = adjointEnergy_2D_SU2 g := by
  simp only [transferMatrixEigenvalue_SU2, adjointEnergy_2D_SU2,
    quadraticCasimir_SU2_zero, quadraticCasimir_SU2_one]
  simp only [mul_zero, zero_div, Real.exp_zero, div_one]
  rw [Real.log_exp]
  ring

def fundamentalCasimir_SUN (N : ℕ) : ℝ := ((N : ℝ) ^ 2 - 1) / (2 * N)

def massGap_2D_SUN (g : ℝ) (N : ℕ) : ℝ := g ^ 2 * fundamentalCasimir_SUN N / 2

theorem massGap_2D_SUN_eq (g : ℝ) (N : ℕ) :
    massGap_2D_SUN g N = g ^ 2 * ((N : ℝ) ^ 2 - 1) / (4 * N) := by
  unfold massGap_2D_SUN fundamentalCasimir_SUN
  ring

theorem massGap_2D_SU2_eq (g : ℝ) : massGap_2D_SUN g 2 = 3 * g ^ 2 / 8 := by
  rw [massGap_2D_SUN_eq]
  push_cast
  ring

theorem massGap_2D_SU3_eq (g : ℝ) : massGap_2D_SUN g 3 = 2 * g ^ 2 / 3 := by
  rw [massGap_2D_SUN_eq]
  push_cast
  ring

theorem massGap_2D_SUN_pos {g : ℝ} {N : ℕ} (hg : 0 < g) (hN : 2 ≤ N) :
    0 < massGap_2D_SUN g N := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  rw [massGap_2D_SUN_eq]
  apply div_pos
  · exact mul_pos (by positivity) (by nlinarith)
  · linarith

theorem massGap_2D_SUN_lt_adjointEnergy {g : ℝ} {N : ℕ} (hg : g ≠ 0) (hN : 1 ≤ N) :
    massGap_2D_SUN g N < adjointEnergy_2D_SUN g N := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hg2 : 0 < g ^ 2 := by positivity
  rw [massGap_2D_SUN_eq, adjointEnergy_2D_SUN, div_lt_div_iff₀ (by linarith) (by norm_num)]
  have h : ((N : ℝ) ^ 2 - 1) * 2 < N * (4 * N) := by nlinarith
  nlinarith [mul_lt_mul_of_pos_left h hg2]

def energyHalfSpin_SU2 (g : ℝ) (k : ℕ) : ℝ :=
  g ^ 2 * (((k : ℝ) / 2) * ((k : ℝ) / 2 + 1)) / 2

theorem massGap_2D_SU2_isLeast_excited_energy (g : ℝ) :
    IsLeast {E : ℝ | ∃ k : ℕ, 1 ≤ k ∧ E = energyHalfSpin_SU2 g k} (massGap_2D_SUN g 2) := by
  rw [massGap_2D_SU2_eq]
  refine ⟨⟨1, le_rfl, by unfold energyHalfSpin_SU2; push_cast; ring⟩, ?_⟩
  rintro E ⟨k, hk, rfl⟩
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h : (3 / 4 : ℝ) ≤ ((k : ℝ) / 2) * ((k : ℝ) / 2 + 1) := by nlinarith
  unfold energyHalfSpin_SU2
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg g)]

def energy_SU2 (g : ℝ) (j : ℕ) : ℝ := g ^ 2 * quadraticCasimir_SU2 j / 2

@[simp]
theorem energy_SU2_vacuum (g : ℝ) : energy_SU2 g 0 = 0 := by
  simp [energy_SU2]

theorem energy_SU2_adjoint (g : ℝ) : energy_SU2 g 1 = g ^ 2 := by
  simp only [energy_SU2, quadraticCasimir_SU2_one]; ring

theorem adjointEnergy_eq_energy_diff (g : ℝ) :
    adjointEnergy_2D_SU2 g = energy_SU2 g 1 - energy_SU2 g 0 := by
  simp [energy_SU2_adjoint, adjointEnergy_2D_SU2]

theorem eigenvalue_eq_exp_neg_energy (g : ℝ) (j : ℕ) :
    transferMatrixEigenvalue_SU2 g j = Real.exp (-(energy_SU2 g j)) := by
  simp only [transferMatrixEigenvalue_SU2, energy_SU2]
  ring_nf

theorem adjointEnergy_2D_SUN_linear_in_N (g : ℝ) (M N : ℕ) (hMN : M < N) (hg : g ≠ 0) :
    adjointEnergy_2D_SUN g M < adjointEnergy_2D_SUN g N := by
  unfold adjointEnergy_2D_SUN
  apply div_lt_div_of_pos_right _ (by norm_num : (0 : ℝ) < 2)
  apply mul_lt_mul_of_pos_left
  · exact Nat.cast_lt.mpr hMN
  · exact sq_pos_of_ne_zero hg

def partitionTerm_SO3 (g : ℝ) (A : ℝ) (j : ℕ) : ℝ :=
  ((repDim_SU2 j : ℝ)) ^ 2 * Real.exp (-(g ^ 2) * quadraticCasimir_SU2 j * A / 2)

def partitionFunction_SO3 (g : ℝ) (A : ℝ) : ℝ :=
  ∑' j, partitionTerm_SO3 g A j

theorem partitionTerm_SO3_nonneg (g : ℝ) (A : ℝ) (j : ℕ) :
    0 ≤ partitionTerm_SO3 g A j := by
  unfold partitionTerm_SO3
  apply mul_nonneg
  · positivity
  · exact (Real.exp_pos _).le

private theorem partitionTerm_SO3_le {g A : ℝ} (hg : 0 < g) (hA : 0 < A) (j : ℕ) :
    ‖partitionTerm_SO3 g A j‖ ≤
      4 * Real.exp (g ^ 2 * A / 2) *
      (((j : ℝ) + 1) ^ 2 * Real.exp (-(g ^ 2 * A / 2) * ((j : ℝ) + 1))) := by
  rw [Real.norm_of_nonneg (partitionTerm_SO3_nonneg g A j)]
  unfold partitionTerm_SO3
  have hj := Nat.cast_nonneg (α := ℝ) j
  set c := g ^ 2 * A / 2 with hc_def
  have hc : 0 < c := by positivity
  have hdim : ((repDim_SU2 j : ℝ)) ^ 2 ≤ 4 * ((j : ℝ) + 1) ^ 2 := by
    simp only [repDim_SU2, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    nlinarith
  have hexp_eq : -(g ^ 2) * quadraticCasimir_SU2 j * A / 2 =
      -c * quadraticCasimir_SU2 j := by simp only [hc_def]; ring
  have hexp : Real.exp (-c * quadraticCasimir_SU2 j) ≤
      Real.exp c * Real.exp (-c * ((j : ℝ) + 1)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp_of_le
    unfold quadraticCasimir_SU2
    nlinarith [sq_nonneg (j : ℝ)]
  rw [hexp_eq]
  calc ((repDim_SU2 j : ℝ)) ^ 2 * Real.exp (-c * quadraticCasimir_SU2 j)
      ≤ 4 * ((j : ℝ) + 1) ^ 2 * (Real.exp c * Real.exp (-c * ((j : ℝ) + 1))) :=
        mul_le_mul hdim hexp (Real.exp_pos _).le (by positivity)
    _ = 4 * Real.exp c * (((j : ℝ) + 1) ^ 2 * Real.exp (-c * ((j : ℝ) + 1))) := by ring

theorem partitionFunction_SO3_summable {g A : ℝ} (hg : 0 < g) (hA : 0 < A) :
    Summable (partitionTerm_SO3 g A) := by
  set c := g ^ 2 * A / 2 with hc_def
  have hc : 0 < c := by positivity
  have hbase := Real.summable_pow_mul_exp_neg_nat_mul 2 hc
  have hshift : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ 2 *
      Real.exp (-c * ((j : ℝ) + 1))) := by
    have hinj : Function.Injective (· + 1 : ℕ → ℕ) := fun a b h => Nat.succ_injective h
    convert hbase.comp_injective hinj using 1
    ext j; simp [Nat.cast_succ]
  exact (hshift.mul_left (4 * Real.exp c)).of_norm_bounded (partitionTerm_SO3_le hg hA)

theorem adjointEnergy_2D_SU3 (g : ℝ) : adjointEnergy_2D_SUN g 3 = 3 * g ^ 2 / 2 := by
  simp [adjointEnergy_2D_SUN]
  ring

theorem adjointEnergy_2D_SUN_scale_invariance (g : ℝ) (N : ℕ) (a : ℝ) (ha : 0 < a) :
    adjointEnergy_2D_SUN (g / Real.sqrt a) N * a = adjointEnergy_2D_SUN g N := by
  unfold adjointEnergy_2D_SUN
  rw [div_pow, Real.sq_sqrt ha.le]
  field_simp

end PhysProof.TwoDimensional

namespace PhysProof.TwoDimensional
assert_no_sorry massGap_2D_SU2_isLeast_excited_energy
assert_no_sorry massGap_2D_SUN_lt_adjointEnergy
assert_no_sorry partitionFunction_SO3_summable
end PhysProof.TwoDimensional
