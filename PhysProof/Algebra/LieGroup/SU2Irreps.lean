import PhysProof.Linter
import PhysProof.Algebra.LieGroup.Representations
import PhysProof.Algebra.LieGroup.SU2PolynomialUnitaryClebschGordan
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! SU(2) Spin-j Irreducible Representations — The irreducible representations of SU(2) are labeled by a half-integer spin j = 0, 1/2, 1, 3/2. -/

namespace PhysProof.SU2Irreps

noncomputable def casimirEigenvalue (j : SpinLabel) : ℝ :=
  (j : ℝ) * ((j : ℝ) + 2) / 4

theorem spinDim_zero : spinDim 0 = 1 := rfl

theorem spinDim_fundamental : spinDim 1 = 2 := rfl

theorem spinDim_adjoint : spinDim 2 = 3 := rfl

theorem spinDim_pos (j : SpinLabel) : 0 < spinDim j :=
  Nat.succ_pos j

theorem casimir_zero : casimirEigenvalue 0 = 0 := by
  simp [casimirEigenvalue]

theorem casimir_nonneg (j : SpinLabel) : 0 ≤ casimirEigenvalue j := by
  unfold casimirEigenvalue
  positivity

def triangleAdmissible (j1 j2 j3 : SpinLabel) : Prop :=
  j3 ≤ j1 + j2 ∧
  j1 ≤ j2 + j3 ∧
  j2 ≤ j1 + j3 ∧
  (j1 + j2 + j3) % 2 = 0

instance (j1 j2 j3 : SpinLabel) : Decidable (triangleAdmissible j1 j2 j3) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

private lemma double_mod_two (n : ℕ) : (n + n) % 2 = 0 := by
  have : n + n = 2 * n := by ring
  simp [this, Nat.mul_mod_right]

theorem triangleAdmissible_trivial (j : SpinLabel) :
    triangleAdmissible 0 j j :=
  ⟨le_add_self, le_add_self, le_add_self, by show (0 + j + j) % 2 = 0; simp [double_mod_two]⟩

theorem triangleAdmissible_singlet :
    triangleAdmissible 1 1 0 := by decide

assert_pure_kernel triangleAdmissible_singlet

theorem triangleAdmissible_perm12 {j1 j2 j3 : SpinLabel}
    (h : triangleAdmissible j1 j2 j3) : triangleAdmissible j2 j1 j3 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨Nat.add_comm j1 j2 ▸ h1, h3, h2, Nat.add_comm j2 j1 ▸ h4⟩

theorem triangleAdmissible_perm23 {j1 j2 j3 : SpinLabel}
    (h : triangleAdmissible j1 j2 j3) : triangleAdmissible j1 j3 j2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold triangleAdmissible SpinLabel at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem triangleAdmissible_perm13 {j1 j2 j3 : SpinLabel}
    (h : triangleAdmissible j1 j2 j3) : triangleAdmissible j3 j2 j1 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold triangleAdmissible SpinLabel at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem triangleAdmissible_rot {j1 j2 j3 : SpinLabel}
    (h : triangleAdmissible j1 j2 j3) : triangleAdmissible j2 j3 j1 :=
  triangleAdmissible_perm23 (triangleAdmissible_perm12 h)

def lowestWeightIdx (j : SpinLabel) : Fin (spinDim j) :=
  ⟨0, spinDim_pos j⟩

def highestWeightIdx (j : SpinLabel) : Fin (spinDim j) :=
  ⟨j, Nat.lt_succ_self j⟩

def twiceWeight (j : SpinLabel) (k : Fin (spinDim j)) : ℤ :=
  2 * (k : ℤ) - (j : ℤ)

noncomputable def magneticWeight (j : SpinLabel) (k : Fin (spinDim j)) : ℝ :=
  ((twiceWeight j k : ℤ) : ℝ) / 2

theorem magneticWeight_eq (j : SpinLabel) (k : Fin (spinDim j)) :
    magneticWeight j k = (k : ℝ) - (j : ℝ) / 2 := by
  unfold magneticWeight twiceWeight
  push_cast
  ring

theorem twiceWeight_highest (j : SpinLabel) :
    twiceWeight j ⟨j, Nat.lt_succ_self j⟩ = (j : ℤ) := by
  unfold twiceWeight
  simp only
  ring

theorem magneticWeight_highest (j : SpinLabel) :
    magneticWeight j ⟨j, Nat.lt_succ_self j⟩ = (j : ℝ) / 2 := by
  unfold magneticWeight
  rw [twiceWeight_highest]
  push_cast
  ring

theorem twiceWeight_lowest (j : SpinLabel) :
    twiceWeight j ⟨0, spinDim_pos j⟩ = -(j : ℤ) := by
  unfold twiceWeight
  simp

theorem magneticWeight_lowest (j : SpinLabel) :
    magneticWeight j ⟨0, spinDim_pos j⟩ = -(j : ℝ) / 2 := by
  unfold magneticWeight
  rw [twiceWeight_lowest]
  push_cast
  ring

theorem twiceWeight_strictMono (j : SpinLabel) :
    StrictMono (twiceWeight j) := by
  intro a b hab
  unfold twiceWeight
  have hlt : (a : ℕ) < (b : ℕ) := hab
  omega

theorem magneticWeight_strictMono (j : SpinLabel) :
    StrictMono (magneticWeight j) := by
  intro a b hab
  unfold magneticWeight
  have hlt : (twiceWeight j a : ℝ) < (twiceWeight j b : ℝ) := by
    exact_mod_cast twiceWeight_strictMono j hab
  linarith

theorem twiceWeight_injective (j : SpinLabel) :
    Function.Injective (twiceWeight j) :=
  (twiceWeight_strictMono j).injective

theorem magneticWeight_injective (j : SpinLabel) :
    Function.Injective (magneticWeight j) :=
  (magneticWeight_strictMono j).injective

theorem twiceWeight_bounds (j : SpinLabel) (k : Fin (spinDim j)) :
    -(j : ℤ) ≤ twiceWeight j k ∧ twiceWeight j k ≤ (j : ℤ) := by
  have hk : (k : ℕ) < j + 1 := k.isLt
  unfold twiceWeight
  omega

theorem magneticWeight_bounds (j : SpinLabel) (k : Fin (spinDim j)) :
    -(j : ℝ) / 2 ≤ magneticWeight j k ∧ magneticWeight j k ≤ (j : ℝ) / 2 := by
  obtain ⟨hlo, hhi⟩ := twiceWeight_bounds j k
  have hlo' : (-(j : ℤ) : ℝ) ≤ (twiceWeight j k : ℝ) := by exact_mod_cast hlo
  have hhi' : (twiceWeight j k : ℝ) ≤ ((j : ℤ) : ℝ) := by exact_mod_cast hhi
  unfold magneticWeight
  push_cast at hlo' hhi'
  constructor <;> linarith

theorem abs_magneticWeight_le (j : SpinLabel) (k : Fin (spinDim j)) :
    |magneticWeight j k| ≤ (j : ℝ) / 2 := by
  obtain ⟨hlo, hhi⟩ := magneticWeight_bounds j k
  exact abs_le.mpr ⟨by linarith, hhi⟩

theorem twiceWeight_parity (j : SpinLabel) (k : Fin (spinDim j)) :
    (twiceWeight j k - (j : ℤ)) % 2 = 0 := by
  unfold twiceWeight
  omega

theorem twiceWeight_rev (j : SpinLabel) (k : Fin (spinDim j)) :
    twiceWeight j k.rev = -twiceWeight j k := by
  have hk : (k : ℕ) < j + 1 := k.isLt
  have hrev : (k.rev : ℕ) = j + 1 - ((k : ℕ) + 1) := Fin.val_rev k
  unfold twiceWeight
  omega

theorem magneticWeight_rev (j : SpinLabel) (k : Fin (spinDim j)) :
    magneticWeight j k.rev = -magneticWeight j k := by
  unfold magneticWeight
  rw [twiceWeight_rev]
  push_cast
  ring

private lemma sum_range_int (n : ℕ) :
    2 * ∑ k ∈ Finset.range n, (k : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma sum_range_sq_int (n : ℕ) :
    6 * ∑ k ∈ Finset.range n, (k : ℤ) ^ 2 =
      (n : ℤ) * ((n : ℤ) - 1) * (2 * (n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem sum_twiceWeight_eq_zero (j : SpinLabel) :
    ∑ k : Fin (spinDim j), twiceWeight j k = 0 := by
  have h_sum : ∑ k : Fin (spinDim j), twiceWeight j k =
      ∑ k ∈ Finset.range (j + 1), (2 * (k : ℤ) - (j : ℤ)) :=
    Fin.sum_univ_eq_sum_range (fun k : ℕ => 2 * (k : ℤ) - (j : ℤ)) (j + 1)
  rw [h_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, sum_range_int (j + 1)]
  push_cast
  ring

theorem sum_magneticWeight_eq_zero (j : SpinLabel) :
    ∑ k : Fin (spinDim j), magneticWeight j k = 0 := by
  unfold magneticWeight
  rw [← Finset.sum_div, ← Int.cast_sum, sum_twiceWeight_eq_zero]
  simp

theorem three_mul_sum_twiceWeight_sq (j : SpinLabel) :
    3 * ∑ k : Fin (spinDim j), (twiceWeight j k) ^ 2 =
      (j : ℤ) * ((j : ℤ) + 1) * ((j : ℤ) + 2) := by
  have h_sum : ∑ k : Fin (spinDim j), (twiceWeight j k) ^ 2 =
      ∑ k ∈ Finset.range (j + 1), (2 * (k : ℤ) - (j : ℤ)) ^ 2 :=
    Fin.sum_univ_eq_sum_range (fun k : ℕ => (2 * (k : ℤ) - (j : ℤ)) ^ 2) (j + 1)
  have h_expand : ∀ k : ℕ,
      (2 * (k : ℤ) - (j : ℤ)) ^ 2 =
        4 * (k : ℤ) ^ 2 - 4 * (j : ℤ) * (k : ℤ) + (j : ℤ) ^ 2 := by
    intro k; ring
  rw [h_sum]
  simp_rw [h_expand]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc 3 * (4 * ∑ i ∈ Finset.range (j + 1), (i : ℤ) ^ 2 -
          4 * (j : ℤ) * ∑ i ∈ Finset.range (j + 1), (i : ℤ) +
          ((j + 1 : ℕ) : ℤ) * (j : ℤ) ^ 2)
      = 2 * (6 * ∑ i ∈ Finset.range (j + 1), (i : ℤ) ^ 2) -
          6 * (j : ℤ) * (2 * ∑ i ∈ Finset.range (j + 1), (i : ℤ)) +
          3 * ((j + 1 : ℕ) : ℤ) * (j : ℤ) ^ 2 := by ring
    _ = 2 * (((j + 1 : ℕ) : ℤ) * (((j + 1 : ℕ) : ℤ) - 1) *
          (2 * ((j + 1 : ℕ) : ℤ) - 1)) -
          6 * (j : ℤ) * (((j + 1 : ℕ) : ℤ) * (((j + 1 : ℕ) : ℤ) - 1)) +
          3 * ((j + 1 : ℕ) : ℤ) * (j : ℤ) ^ 2 := by
        rw [sum_range_sq_int (j + 1), sum_range_int (j + 1)]
    _ = (j : ℤ) * ((j : ℤ) + 1) * ((j : ℤ) + 2) := by
        push_cast
        ring

theorem sum_magneticWeight_sq (j : SpinLabel) :
    ∑ k : Fin (spinDim j), (magneticWeight j k) ^ 2 =
      (spinDim j : ℝ) * casimirEigenvalue j / 3 := by
  have h_term : ∀ k : Fin (spinDim j),
      (magneticWeight j k) ^ 2 = (twiceWeight j k : ℝ) ^ 2 / 4 := by
    intro k
    unfold magneticWeight
    ring
  simp_rw [h_term, ← Finset.sum_div]
  have h3 : (3 : ℝ) * ∑ k : Fin (spinDim j), (twiceWeight j k : ℝ) ^ 2 =
      (j : ℝ) * ((j : ℝ) + 1) * ((j : ℝ) + 2) := by
    exact_mod_cast three_mul_sum_twiceWeight_sq j
  have h_sum : ∑ k : Fin (spinDim j), (twiceWeight j k : ℝ) ^ 2 =
      (j : ℝ) * ((j : ℝ) + 1) * ((j : ℝ) + 2) / 3 := by
    linarith
  rw [h_sum]
  unfold spinDim casimirEigenvalue
  push_cast
  ring

noncomputable def loweringNormSq (j : SpinLabel) (k : Fin (spinDim j)) : ℝ :=
  casimirEigenvalue j - magneticWeight j k * (magneticWeight j k - 1)

noncomputable def raisingNormSq (j : SpinLabel) (k : Fin (spinDim j)) : ℝ :=
  casimirEigenvalue j - magneticWeight j k * (magneticWeight j k + 1)

theorem loweringNormSq_eq (j : SpinLabel) (k : Fin (spinDim j)) :
    loweringNormSq j k = (k : ℝ) * ((j : ℝ) - (k : ℝ) + 1) := by
  unfold loweringNormSq casimirEigenvalue magneticWeight twiceWeight
  push_cast
  ring

theorem raisingNormSq_eq (j : SpinLabel) (k : Fin (spinDim j)) :
    raisingNormSq j k = ((k : ℝ) + 1) * ((j : ℝ) - (k : ℝ)) := by
  unfold raisingNormSq casimirEigenvalue magneticWeight twiceWeight
  push_cast
  ring

theorem loweringNormSq_nonneg (j : SpinLabel) (k : Fin (spinDim j)) :
    0 ≤ loweringNormSq j k := by
  rw [loweringNormSq_eq]
  have hk_le : (k : ℕ) ≤ j := Nat.lt_succ_iff.mp k.isLt
  have hk_le' : (k : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hk_le
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  exact mul_nonneg hk_nonneg (by linarith)

theorem raisingNormSq_nonneg (j : SpinLabel) (k : Fin (spinDim j)) :
    0 ≤ raisingNormSq j k := by
  rw [raisingNormSq_eq]
  have hk_le : (k : ℕ) ≤ j := Nat.lt_succ_iff.mp k.isLt
  have hk_le' : (k : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hk_le
  have hk_pos : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  exact mul_nonneg hk_pos (by linarith)

theorem raisingNormSq_highest (j : SpinLabel) :
    raisingNormSq j ⟨j, Nat.lt_succ_self j⟩ = 0 := by
  rw [raisingNormSq_eq]
  simp

theorem raisingNormSq_eq_zero_iff (j : SpinLabel) (k : Fin (spinDim j)) :
    raisingNormSq j k = 0 ↔ (k : ℕ) = j := by
  rw [raisingNormSq_eq, mul_eq_zero]
  have hk_pos : (k : ℝ) + 1 ≠ 0 := by positivity
  simp only [hk_pos, false_or, sub_eq_zero]
  exact ⟨fun h => Nat.cast_injective h.symm, fun h => by rw [h]⟩

theorem raisingNormSq_pos_of_lt (j : SpinLabel) (k : Fin (spinDim j))
    (hk : (k : ℕ) < j) : 0 < raisingNormSq j k := by
  rw [raisingNormSq_eq]
  have hk' : (k : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hk
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  exact mul_pos hk_pos (by linarith)

theorem loweringNormSq_lowest (j : SpinLabel) :
    loweringNormSq j ⟨0, spinDim_pos j⟩ = 0 := by
  rw [loweringNormSq_eq]
  simp

theorem loweringNormSq_eq_zero_iff (j : SpinLabel) (k : Fin (spinDim j)) :
    loweringNormSq j k = 0 ↔ (k : ℕ) = 0 := by
  rw [loweringNormSq_eq, mul_eq_zero]
  have hk_le : (k : ℕ) ≤ j := Nat.lt_succ_iff.mp k.isLt
  have hk_le' : (k : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hk_le
  have hfactor : (j : ℝ) - (k : ℝ) + 1 ≠ 0 := by linarith
  simp only [hfactor, or_false, Nat.cast_eq_zero]

theorem loweringNormSq_pos_of_pos (j : SpinLabel) (k : Fin (spinDim j))
    (hk : 0 < (k : ℕ)) : 0 < loweringNormSq j k := by
  rw [loweringNormSq_eq]
  have hk_le : (k : ℕ) ≤ j := Nat.lt_succ_iff.mp k.isLt
  have hk_le' : (k : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hk_le
  have hk' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  exact mul_pos hk' (by linarith)

theorem raisingNormSq_rev (j : SpinLabel) (k : Fin (spinDim j)) :
    raisingNormSq j k.rev = loweringNormSq j k := by
  unfold raisingNormSq loweringNormSq
  rw [magneticWeight_rev]
  ring

theorem loweringNormSq_rev (j : SpinLabel) (k : Fin (spinDim j)) :
    loweringNormSq j k.rev = raisingNormSq j k := by
  unfold loweringNormSq raisingNormSq
  rw [magneticWeight_rev]
  ring

theorem loweringNormSq_sub_raisingNormSq (j : SpinLabel) (k : Fin (spinDim j)) :
    loweringNormSq j k - raisingNormSq j k = 2 * magneticWeight j k := by
  unfold loweringNormSq raisingNormSq
  ring

theorem casimir_decomp_on_weight (j : SpinLabel) (k : Fin (spinDim j)) :
    magneticWeight j k ^ 2 + (loweringNormSq j k + raisingNormSq j k) / 2 =
      casimirEigenvalue j := by
  unfold loweringNormSq raisingNormSq
  ring

theorem sum_loweringNormSq (j : SpinLabel) :
    ∑ k : Fin (spinDim j), loweringNormSq j k =
      2 * (spinDim j : ℝ) * casimirEigenvalue j / 3 := by
  have h_expand : ∀ k : Fin (spinDim j),
      loweringNormSq j k =
        casimirEigenvalue j - (magneticWeight j k) ^ 2 + magneticWeight j k := by
    intro k
    unfold loweringNormSq
    ring
  simp_rw [h_expand]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_magneticWeight_sq, sum_magneticWeight_eq_zero]
  ring

theorem sum_raisingNormSq (j : SpinLabel) :
    ∑ k : Fin (spinDim j), raisingNormSq j k =
      2 * (spinDim j : ℝ) * casimirEigenvalue j / 3 := by
  have h_expand : ∀ k : Fin (spinDim j),
      raisingNormSq j k =
        casimirEigenvalue j - (magneticWeight j k) ^ 2 - magneticWeight j k := by
    intro k
    unfold raisingNormSq
    ring
  simp_rw [h_expand]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_magneticWeight_sq, sum_magneticWeight_eq_zero]
  ring

def ClebschGordanDecompHolds (j1 j2 : SpinLabel) : Prop :=
  ∑ k ∈ clebschGordanRange j1 j2, spinDim k = spinDim j1 * spinDim j2

private lemma cg_shift_inj (d : ℕ) :
    Function.Injective (fun i : ℕ => d + 2 * i) := by
  intro a b h
  simp only at h
  omega

theorem clebschGordanRange_card (j1 j2 : SpinLabel) :
    (clebschGordanRange j1 j2).card = min j1 j2 + 1 := by
  unfold clebschGordanRange
  rw [Finset.card_image_of_injective _ (cg_shift_inj _), Finset.card_range]

theorem clebschGordanRange_comm (j1 j2 : SpinLabel) :
    clebschGordanRange j1 j2 = clebschGordanRange j2 j1 := by
  unfold clebschGordanRange
  rw [Nat.min_comm, Nat.max_comm]

theorem triangleAdmissible_iff_mem_clebschGordanRange (j1 j2 j3 : SpinLabel) :
    triangleAdmissible j1 j2 j3 ↔ j3 ∈ clebschGordanRange j1 j2 := by
  unfold triangleAdmissible clebschGordanRange SpinLabel
  simp only [Finset.mem_image, Finset.mem_range]
  rcases le_total j1 j2 with hle | hle
  · simp only [min_eq_left hle, max_eq_right hle]
    unfold SpinLabel at hle
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨(j3 - (j2 - j1)) / 2, ?_, ?_⟩ <;> omega
    · rintro ⟨i, hi, rfl⟩
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  · simp only [min_eq_right hle, max_eq_left hle]
    unfold SpinLabel at hle
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨(j3 - (j1 - j2)) / 2, ?_, ?_⟩ <;> omega
    · rintro ⟨i, hi, rfl⟩
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

private lemma clebschGordanRange_sum_eq (j1 j2 : SpinLabel) :
    ∑ k ∈ clebschGordanRange j1 j2, spinDim k =
      ∑ i ∈ Finset.range (min j1 j2 + 1),
        ((max j1 j2 - min j1 j2) + 2 * i + 1) := by
  unfold clebschGordanRange spinDim
  rw [Finset.sum_image (fun a _ b _ h => cg_shift_inj _ h)]

theorem clebschGordanDecomp (j1 j2 : SpinLabel) :
    ClebschGordanDecompHolds j1 j2 := by
  unfold ClebschGordanDecompHolds
  rw [clebschGordanRange_sum_eq]
  show _ = spinDim j1 * spinDim j2
  unfold spinDim
  set m := min j1 j2 with hm
  set M := max j1 j2 with hM
  have h_split : ∀ i, (M - m) + 2 * i + 1 = (M - m + 1) + 2 * i := by
    intro i; ring
  simp_rw [h_split]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      ← Finset.mul_sum, Finset.sum_range_id, smul_eq_mul]
  have h_min_le_max : m ≤ M := min_le_max
  have h_simp : ∀ k : ℕ, 2 * ((k + 1) * (k + 1 - 1) / 2) = (k + 1) * k := by
    intro k
    simp only [Nat.add_sub_cancel]
    have h2 : 2 ∣ (k + 1) * k := by
      rcases Nat.even_or_odd k with ⟨q, hq⟩ | ⟨q, hq⟩
      · exact ⟨(k + 1) * q, by rw [hq]; ring⟩
      · exact ⟨q * k + k, by rw [hq]; ring⟩
    exact Nat.mul_div_cancel' h2
  rw [h_simp]
  rcases le_total j1 j2 with hle | hle
  · have hm_eq : m = j1 := by simp [hm, min_eq_left hle]
    have hM_eq : M = j2 := by simp [hM, max_eq_right hle]
    rw [hm_eq, hM_eq]
    have h_sub : j2 - j1 + j1 = j2 := Nat.sub_add_cancel hle
    have h_inner : j2 - j1 + 1 + j1 = j2 + 1 := by
      rw [Nat.add_right_comm, h_sub]
    calc (j1 + 1) * (j2 - j1 + 1) + (j1 + 1) * j1
        = (j1 + 1) * (j2 - j1 + 1 + j1) := by rw [← Nat.mul_add]
      _ = (j1 + 1) * (j2 + 1) := by rw [h_inner]
  · have hm_eq : m = j2 := by simp [hm, min_eq_right hle]
    have hM_eq : M = j1 := by simp [hM, max_eq_left hle]
    rw [hm_eq, hM_eq]
    have h_sub : j1 - j2 + j2 = j1 := Nat.sub_add_cancel hle
    have h_inner : j1 - j2 + 1 + j2 = j1 + 1 := by
      rw [Nat.add_right_comm, h_sub]
    calc (j2 + 1) * (j1 - j2 + 1) + (j2 + 1) * j2
        = (j2 + 1) * (j1 - j2 + 1 + j2) := by rw [← Nat.mul_add]
      _ = (j2 + 1) * (j1 + 1) := by rw [h_inner]
      _ = (j1 + 1) * (j2 + 1) := by ring

structure ClebschGordanEquivariantIso (j1 j2 : SpinLabel) : Type where
  algebraicEquiv :
    Representation.Equiv
      (SU2PolynomialClebschGordan.sumRepresentation j1 j2)
      (SU2PolynomialClebschGordan.tensorRepresentation j1 j2)
  unitaryEquiv :
    SU2PolynomialUnitaryClebschGordan.CoupledHilbert j1 j2 ≃ₗᵢ[ℂ]
      SU2PolynomialUnitaryClebschGordan.ProductHilbert j1 j2
  unitary_equivariant :
    ∀ (U : SpecialUnitaryGroup 2)
      (v : SU2PolynomialUnitaryClebschGordan.CoupledHilbert j1 j2),
      unitaryEquiv
        (WithLp.toLp 2
          (SU2PolynomialUnitaryClebschGordan.coupledAction j1 j2 U
            (WithLp.ofLp v))) =
        (SU2PolynomialUnitaryClebschGordan.productMatrix j1 j2 U).toEuclideanLin
          (unitaryEquiv v)
  labelEquiv :
    SU2PolynomialClebschGordan.Component j1 j2 ≃ {k // k ∈ clebschGordanRange j1 j2}

theorem clebschGordan_equivariant_iso_inhabited_axiom (j1 j2 : SpinLabel) :
    Nonempty (ClebschGordanEquivariantIso j1 j2) :=
  ⟨{ algebraicEquiv := SU2PolynomialClebschGordan.equivariantEquiv j1 j2
     unitaryEquiv := SU2PolynomialUnitaryClebschGordan.unitaryEquiv j1 j2
     unitary_equivariant := SU2PolynomialUnitaryClebschGordan.unitaryEquiv_equivariant j1 j2
     labelEquiv := SU2PolynomialClebschGordan.componentLabelEquiv j1 j2 }⟩

theorem clebschGordanDecomp_unconditional (j1 j2 : SpinLabel) :
    Nonempty (ClebschGordanEquivariantIso j1 j2) :=
  clebschGordan_equivariant_iso_inhabited_axiom j1 j2

theorem clebschGordan_dim_check (j1 j2 : SpinLabel) :
    ∑ k ∈ clebschGordanRange j1 j2, spinDim k = spinDim j1 * spinDim j2 :=
  clebschGordanDecomp j1 j2

noncomputable def trivalentIntertwinerDim (j1 j2 j3 : SpinLabel) : ℕ :=
  if triangleAdmissible j1 j2 j3 then 1 else 0

theorem trivalentIntertwinerDim_trivial (j : SpinLabel) :
    trivalentIntertwinerDim 0 j j = 1 := by
  unfold trivalentIntertwinerDim
  simp [triangleAdmissible_trivial]

theorem trivalentIntertwinerDim_eq_ite_mem (j1 j2 j3 : SpinLabel) :
    trivalentIntertwinerDim j1 j2 j3 =
      if j3 ∈ clebschGordanRange j1 j2 then 1 else 0 := by
  unfold trivalentIntertwinerDim
  simp only [triangleAdmissible_iff_mem_clebschGordanRange]

theorem sum_trivalentIntertwinerDim_clebschGordanRange (j1 j2 : SpinLabel) :
    ∑ j3 ∈ clebschGordanRange j1 j2, trivalentIntertwinerDim j1 j2 j3 =
      min j1 j2 + 1 := by
  have h_one : ∀ j3 ∈ clebschGordanRange j1 j2,
      trivalentIntertwinerDim j1 j2 j3 = 1 := by
    intro j3 hj3
    rw [trivalentIntertwinerDim_eq_ite_mem, if_pos hj3]
  rw [Finset.sum_congr rfl h_one, Finset.sum_const, smul_eq_mul, mul_one,
      clebschGordanRange_card]

theorem not_triangleAdmissible_three_half :
    ¬ triangleAdmissible 1 1 1 := by decide

theorem trivalentIntertwinerDim_three_half :
    trivalentIntertwinerDim 1 1 1 = 0 := by
  unfold trivalentIntertwinerDim
  simp [not_triangleAdmissible_three_half]

theorem not_triangleAdmissible_triangle_violated :
    ¬ triangleAdmissible 1 1 4 := by decide

theorem raisingNormSq_neg_above_highest_weight (j : SpinLabel) (m : ℝ)
    (hm : (j : ℝ) / 2 < m) :
    casimirEigenvalue j - m * (m + 1) < 0 := by
  have h_fac : casimirEigenvalue j - m * (m + 1) =
      ((j : ℝ) / 2 - m) * (m + (j : ℝ) / 2 + 1) := by
    unfold casimirEigenvalue
    ring
  rw [h_fac]
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  exact mul_neg_of_neg_of_pos (by linarith) (by linarith)

theorem loweringNormSq_neg_below_lowest_weight (j : SpinLabel) (m : ℝ)
    (hm : m < -(j : ℝ) / 2) :
    casimirEigenvalue j - m * (m - 1) < 0 := by
  have h_fac : casimirEigenvalue j - m * (m - 1) =
      (m + (j : ℝ) / 2) * ((j : ℝ) / 2 - m + 1) := by
    unfold casimirEigenvalue
    ring
  rw [h_fac]
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  exact mul_neg_of_neg_of_pos (by linarith) (by linarith)

theorem twiceWeight_succ (j : SpinLabel) (k : Fin j) :
    twiceWeight j k.succ = twiceWeight j k.castSucc + 2 := by
  unfold twiceWeight
  simp only [Fin.val_succ, Fin.val_castSucc]
  push_cast
  ring

theorem magneticWeight_succ (j : SpinLabel) (k : Fin j) :
    magneticWeight j k.succ = magneticWeight j k.castSucc + 1 := by
  unfold magneticWeight
  rw [twiceWeight_succ]
  push_cast
  ring

theorem raisingNormSq_castSucc_eq_loweringNormSq_succ
    (j : SpinLabel) (k : Fin j) :
    raisingNormSq j k.castSucc = loweringNormSq j k.succ := by
  unfold raisingNormSq loweringNormSq casimirEigenvalue magneticWeight twiceWeight
  simp only [Fin.val_succ, Fin.val_castSucc]
  push_cast
  ring

theorem stretched_mem_clebschGordanRange (j1 j2 : SpinLabel) :
    j1 + j2 ∈ clebschGordanRange j1 j2 := by
  rw [← triangleAdmissible_iff_mem_clebschGordanRange]
  unfold triangleAdmissible SpinLabel
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem antistretched_mem_clebschGordanRange (j1 j2 : SpinLabel) :
    max j1 j2 - min j1 j2 ∈ clebschGordanRange j1 j2 := by
  unfold clebschGordanRange
  simp only [Finset.mem_image, Finset.mem_range]
  exact ⟨0, Nat.succ_pos _, by ring⟩

theorem casimirEigenvalue_add (j1 j2 : SpinLabel) :
    casimirEigenvalue (j1 + j2) =
      casimirEigenvalue j1 + casimirEigenvalue j2 + (j1 : ℝ) * (j2 : ℝ) / 2 := by
  unfold casimirEigenvalue
  push_cast
  ring

def twiceMagWeight (j : SpinLabel) (m : SpinBasisIdx j) : ℤ :=
  (j : ℤ) - 2 * (m.val : ℤ)

theorem twiceMagWeight_eq_neg_twiceWeight (j : SpinLabel) (m : SpinBasisIdx j) :
    twiceMagWeight j m = -twiceWeight j m := by
  unfold twiceMagWeight twiceWeight
  ring

theorem twiceMagWeight_eq_twiceWeight_rev (j : SpinLabel) (m : SpinBasisIdx j) :
    twiceMagWeight j m = twiceWeight j m.rev := by
  rw [twiceWeight_rev, twiceMagWeight_eq_neg_twiceWeight]

theorem twiceMagWeight_highest (j : SpinLabel) :
    twiceMagWeight j ⟨0, spinDim_pos j⟩ = (j : ℤ) := by
  unfold twiceMagWeight
  simp

theorem twiceMagWeight_lowest (j : SpinLabel) :
    twiceMagWeight j ⟨j, Nat.lt_succ_self j⟩ = -(j : ℤ) := by
  unfold twiceMagWeight
  simp only
  ring

theorem twiceMagWeight_rev (j : SpinLabel) (m : SpinBasisIdx j) :
    twiceMagWeight j (Fin.rev m) = -twiceMagWeight j m := by
  rw [twiceMagWeight_eq_neg_twiceWeight, twiceWeight_rev,
      twiceMagWeight_eq_neg_twiceWeight, neg_neg]

theorem twiceMagWeight_revPerm (j : SpinLabel) (m : SpinBasisIdx j) :
    twiceMagWeight j (Fin.revPerm m) = -twiceMagWeight j m :=
  twiceMagWeight_rev j m

theorem twiceMagWeight_strictAnti (j : SpinLabel) :
    StrictAnti (twiceMagWeight j) := by
  intro a b hab
  unfold twiceMagWeight
  have hlt : (a : ℕ) < (b : ℕ) := hab
  omega

theorem twiceMagWeight_injective (j : SpinLabel) :
    Function.Injective (twiceMagWeight j) :=
  (twiceMagWeight_strictAnti j).injective

theorem twiceMagWeight_parity (j : SpinLabel) (m : SpinBasisIdx j) :
    (j : ℤ) - twiceMagWeight j m = 2 * (m.val : ℤ) := by
  unfold twiceMagWeight
  ring

theorem twiceMagWeight_modEq (j : SpinLabel) (m : SpinBasisIdx j) :
    twiceMagWeight j m ≡ (j : ℤ) [ZMOD 2] := by
  rw [Int.modEq_iff_dvd]
  exact ⟨(m.val : ℤ), by unfold twiceMagWeight; ring⟩

theorem twiceMagWeight_bounds (j : SpinLabel) (m : SpinBasisIdx j) :
    -(j : ℤ) ≤ twiceMagWeight j m ∧ twiceMagWeight j m ≤ (j : ℤ) := by
  have hm : (m : ℕ) < j + 1 := m.isLt
  unfold twiceMagWeight
  omega

theorem sum_twiceMagWeight_eq_zero (j : SpinLabel) :
    ∑ m : SpinBasisIdx j, twiceMagWeight j m = 0 := by
  simp_rw [twiceMagWeight_eq_neg_twiceWeight, Finset.sum_neg_distrib,
      sum_twiceWeight_eq_zero, neg_zero]

noncomputable def magWeight (j : SpinLabel) (m : SpinBasisIdx j) : ℝ :=
  (twiceMagWeight j m : ℝ) / 2

theorem magWeight_eq_neg_magneticWeight (j : SpinLabel) (m : SpinBasisIdx j) :
    magWeight j m = -magneticWeight j m := by
  unfold magWeight magneticWeight
  rw [twiceMagWeight_eq_neg_twiceWeight]
  push_cast
  ring

theorem magWeight_highest (j : SpinLabel) :
    magWeight j ⟨0, spinDim_pos j⟩ = (j : ℝ) / 2 := by
  unfold magWeight
  rw [twiceMagWeight_highest]
  push_cast
  ring

theorem magWeight_lowest (j : SpinLabel) :
    magWeight j ⟨j, Nat.lt_succ_self j⟩ = -(j : ℝ) / 2 := by
  unfold magWeight
  rw [twiceMagWeight_lowest]
  push_cast
  ring

theorem magWeight_revPerm (j : SpinLabel) (m : SpinBasisIdx j) :
    magWeight j (Fin.revPerm m) = -magWeight j m := by
  unfold magWeight
  rw [twiceMagWeight_revPerm]
  push_cast
  ring

theorem magWeight_strictAnti (j : SpinLabel) :
    StrictAnti (magWeight j) := by
  intro a b hab
  unfold magWeight
  have hlt : (twiceMagWeight j b : ℝ) < (twiceMagWeight j a : ℝ) := by
    exact_mod_cast twiceMagWeight_strictAnti j hab
  linarith

theorem magWeight_injective (j : SpinLabel) :
    Function.Injective (magWeight j) :=
  (magWeight_strictAnti j).injective

theorem sum_magWeight_eq_zero (j : SpinLabel) :
    ∑ m : SpinBasisIdx j, magWeight j m = 0 := by
  simp_rw [magWeight_eq_neg_magneticWeight, Finset.sum_neg_distrib,
      sum_magneticWeight_eq_zero, neg_zero]

theorem sum_magWeight_sq (j : SpinLabel) :
    ∑ m : SpinBasisIdx j, (magWeight j m) ^ 2 =
      (spinDim j : ℝ) * casimirEigenvalue j / 3 := by
  have h_sq : ∀ m : SpinBasisIdx j, (magWeight j m) ^ 2 = (magneticWeight j m) ^ 2 := by
    intro m
    rw [magWeight_eq_neg_magneticWeight, neg_sq]
  simp_rw [h_sq]
  exact sum_magneticWeight_sq j

noncomputable def spinJzMatrix (j : SpinLabel) :
    Matrix (SpinBasisIdx j) (SpinBasisIdx j) ℂ :=
  Matrix.diagonal (fun m => (magWeight j m : ℂ))

theorem spinJzMatrix_apply_same (j : SpinLabel) (m : SpinBasisIdx j) :
    spinJzMatrix j m m = (magWeight j m : ℂ) :=
  Matrix.diagonal_apply_eq _ m

theorem spinJzMatrix_apply_ne (j : SpinLabel) {m n : SpinBasisIdx j} (h : m ≠ n) :
    spinJzMatrix j m n = 0 :=
  Matrix.diagonal_apply_ne _ h

theorem spinJzMatrix_isHermitian (j : SpinLabel) :
    (spinJzMatrix j).IsHermitian := by
  ext m n
  by_cases h : m = n
  · subst h
    simp [spinJzMatrix, Matrix.conjTranspose_apply, Complex.conj_ofReal]
  · simp [spinJzMatrix, Matrix.conjTranspose_apply,
        Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h)]

theorem trace_spinJzMatrix_eq_zero (j : SpinLabel) :
    Matrix.trace (spinJzMatrix j) = 0 := by
  unfold spinJzMatrix
  rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, sum_magWeight_eq_zero,
      Complex.ofReal_zero]

theorem trace_spinJzMatrix_sq (j : SpinLabel) :
    Matrix.trace (spinJzMatrix j * spinJzMatrix j) =
      (((spinDim j : ℝ) * casimirEigenvalue j / 3 : ℝ) : ℂ) := by
  unfold spinJzMatrix
  rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  have h_sq : (∑ x : SpinBasisIdx j, (magWeight j x : ℂ) * (magWeight j x : ℂ)) =
      ∑ x : SpinBasisIdx j, (((magWeight j x) ^ 2 : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    push_cast
    ring
  rw [h_sq, ← Complex.ofReal_sum, sum_magWeight_sq]

theorem trace_spinJzMatrix_zero :
    Matrix.trace (spinJzMatrix 0) = 0 :=
  trace_spinJzMatrix_eq_zero 0

theorem spinJzMatrix_zero_zero :
    spinJzMatrix 0 ⟨0, by decide⟩ ⟨0, by decide⟩ = 0 := by
  rw [spinJzMatrix_apply_same, magWeight_highest]
  norm_num

theorem spinJzMatrix_one_zero :
    spinJzMatrix 1 ⟨0, by decide⟩ ⟨0, by decide⟩ = (1 : ℂ) / 2 := by
  rw [spinJzMatrix_apply_same, magWeight_highest]
  norm_num

theorem spinJzMatrix_one_one :
    spinJzMatrix 1 ⟨1, by decide⟩ ⟨1, by decide⟩ = -(1 : ℂ) / 2 := by
  rw [spinJzMatrix_apply_same, magWeight_lowest]
  norm_num

theorem spinJzMatrix_two_zero :
    spinJzMatrix 2 ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 := by
  rw [spinJzMatrix_apply_same, magWeight_highest]
  norm_num

theorem spinJzMatrix_two_one :
    spinJzMatrix 2 ⟨1, by decide⟩ ⟨1, by decide⟩ = 0 := by
  rw [spinJzMatrix_apply_same]
  unfold magWeight twiceMagWeight
  norm_num

theorem spinJzMatrix_two_two :
    spinJzMatrix 2 ⟨2, by decide⟩ ⟨2, by decide⟩ = -1 := by
  rw [spinJzMatrix_apply_same, magWeight_lowest]
  norm_num

theorem clebschGordanSigmaCard (j1 j2 : SpinLabel) :
    Fintype.card (Σ k : clebschGordanRange j1 j2, SpinBasisIdx k.1) =
      Fintype.card (SpinBasisIdx j1 × SpinBasisIdx j2) := by
  rw [Fintype.card_sigma, Fintype.card_prod]
  simp only [Fintype.card_fin]
  rw [Finset.sum_coe_sort (clebschGordanRange j1 j2) spinDim]
  exact clebschGordanDecomp j1 j2

noncomputable def clebschGordanSigmaEquivProd (j1 j2 : SpinLabel) :
    (Σ k : clebschGordanRange j1 j2, SpinBasisIdx k.1) ≃
      SpinBasisIdx j1 × SpinBasisIdx j2 :=
  Fintype.equivOfCardEq (clebschGordanSigmaCard j1 j2)

noncomputable def clebschGordanChannelEquiv (j1 j2 : SpinLabel) :
    SpinBasisIdx j1 × SpinBasisIdx j2 ≃
      (Σ k : clebschGordanRange j1 j2, SpinBasisIdx k.1) :=
  (clebschGordanSigmaEquivProd j1 j2).symm

noncomputable def clebschGordanVecLinearEquiv (j1 j2 : SpinLabel) :
    (SpinBasisIdx j1 × SpinBasisIdx j2 → ℂ) ≃ₗ[ℂ]
      ((Σ k : clebschGordanRange j1 j2, SpinBasisIdx k.1) → ℂ) where
  toFun ψ idx := ψ (clebschGordanSigmaEquivProd j1 j2 idx)
  invFun φ p := φ ((clebschGordanSigmaEquivProd j1 j2).symm p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv ψ := by
    funext p
    simp
  right_inv φ := by
    funext idx
    simp

@[simp]
theorem clebschGordanVecLinearEquiv_apply (j1 j2 : SpinLabel)
    (ψ : SpinBasisIdx j1 × SpinBasisIdx j2 → ℂ)
    (idx : Σ k : clebschGordanRange j1 j2, SpinBasisIdx k.1) :
    clebschGordanVecLinearEquiv j1 j2 ψ idx =
      ψ (clebschGordanSigmaEquivProd j1 j2 idx) := rfl

@[simp]
theorem clebschGordanVecLinearEquiv_symm_apply (j1 j2 : SpinLabel)
    (φ : (Σ k : clebschGordanRange j1 j2, SpinBasisIdx k.1) → ℂ)
    (p : SpinBasisIdx j1 × SpinBasisIdx j2) :
    (clebschGordanVecLinearEquiv j1 j2).symm φ p =
      φ ((clebschGordanSigmaEquivProd j1 j2).symm p) := rfl

theorem clebschGordanVecInner_eq (j1 j2 : SpinLabel)
    (ψ φ : SpinBasisIdx j1 × SpinBasisIdx j2 → ℂ) :
    (∑ idx : (Σ k : clebschGordanRange j1 j2, SpinBasisIdx k.1),
        star (clebschGordanVecLinearEquiv j1 j2 ψ idx) *
          clebschGordanVecLinearEquiv j1 j2 φ idx) =
      ∑ p : SpinBasisIdx j1 × SpinBasisIdx j2, star (ψ p) * φ p := by
  exact Equiv.sum_comp (clebschGordanSigmaEquivProd j1 j2)
    (fun p => star (ψ p) * φ p)

theorem clebschGordanVecNormSq_eq (j1 j2 : SpinLabel)
    (ψ : SpinBasisIdx j1 × SpinBasisIdx j2 → ℂ) :
    (∑ idx : (Σ k : clebschGordanRange j1 j2, SpinBasisIdx k.1),
        ‖clebschGordanVecLinearEquiv j1 j2 ψ idx‖ ^ 2) =
      ∑ p : SpinBasisIdx j1 × SpinBasisIdx j2, ‖ψ p‖ ^ 2 := by
  exact Equiv.sum_comp (clebschGordanSigmaEquivProd j1 j2)
    (fun p => ‖ψ p‖ ^ 2)

theorem clebschGordanChannelParseval (j1 j2 : SpinLabel)
    (ψ : SpinBasisIdx j1 × SpinBasisIdx j2 → ℂ) :
    (∑ k : clebschGordanRange j1 j2,
        ∑ m : SpinBasisIdx k.1,
          ‖clebschGordanVecLinearEquiv j1 j2 ψ ⟨k, m⟩‖ ^ 2) =
      ∑ m1 : SpinBasisIdx j1, ∑ m2 : SpinBasisIdx j2, ‖ψ (m1, m2)‖ ^ 2 := by
  have h1 : (∑ k : clebschGordanRange j1 j2,
      ∑ m : SpinBasisIdx k.1,
        ‖clebschGordanVecLinearEquiv j1 j2 ψ ⟨k, m⟩‖ ^ 2) =
      ∑ idx : (Σ k : clebschGordanRange j1 j2, SpinBasisIdx k.1),
        ‖clebschGordanVecLinearEquiv j1 j2 ψ idx‖ ^ 2 :=
    (Fintype.sum_sigma (f := fun idx => ‖clebschGordanVecLinearEquiv j1 j2 ψ idx‖ ^ 2)).symm
  rw [h1, clebschGordanVecNormSq_eq, Fintype.sum_prod_type]

def uncoupledTwiceMagWeight (j1 j2 : SpinLabel)
    (p : SpinBasisIdx j1 × SpinBasisIdx j2) : ℤ :=
  twiceMagWeight j1 p.1 + twiceMagWeight j2 p.2

theorem uncoupledTwiceMagWeight_highest (j1 j2 : SpinLabel) :
    uncoupledTwiceMagWeight j1 j2 (⟨0, spinDim_pos j1⟩, ⟨0, spinDim_pos j2⟩) =
      twiceMagWeight (j1 + j2) ⟨0, spinDim_pos (j1 + j2)⟩ := by
  unfold uncoupledTwiceMagWeight
  rw [twiceMagWeight_highest, twiceMagWeight_highest, twiceMagWeight_highest]
  push_cast
  ring

theorem sum_uncoupledTwiceMagWeight_eq_zero (j1 j2 : SpinLabel) :
    ∑ p : SpinBasisIdx j1 × SpinBasisIdx j2, uncoupledTwiceMagWeight j1 j2 p = 0 := by
  rw [Fintype.sum_prod_type]
  unfold uncoupledTwiceMagWeight
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, sum_twiceMagWeight_eq_zero, add_zero,
      ← Finset.smul_sum, smul_zero]

theorem sum_coupledTwiceMagWeight_eq_zero (j1 j2 : SpinLabel) :
    (∑ idx : (Σ k : clebschGordanRange j1 j2, SpinBasisIdx k.1),
        twiceMagWeight idx.1.1 idx.2) = 0 := by
  rw [Fintype.sum_sigma (f := fun idx : (Σ k : clebschGordanRange j1 j2, SpinBasisIdx k.1) =>
    twiceMagWeight idx.1.1 idx.2)]
  simp [sum_twiceMagWeight_eq_zero]

example : twiceWeight 1 ⟨0, by decide⟩ = -1 ∧
    twiceWeight 1 ⟨1, by decide⟩ = 1 := by decide

example : twiceWeight 2 ⟨0, by decide⟩ = -2 ∧
    twiceWeight 2 ⟨1, by decide⟩ = 0 ∧
    twiceWeight 2 ⟨2, by decide⟩ = 2 := by decide

example : twiceMagWeight 1 ⟨0, by decide⟩ = 1 ∧
    twiceMagWeight 1 ⟨1, by decide⟩ = -1 ∧
    twiceMagWeight 2 ⟨0, by decide⟩ = 2 ∧
    twiceMagWeight 2 ⟨1, by decide⟩ = 0 ∧
    twiceMagWeight 2 ⟨2, by decide⟩ = -2 := by decide

example : raisingNormSq 2 ⟨1, by decide⟩ = 2 := by
  rw [raisingNormSq_eq]
  norm_num

example : spinJzMatrix 1 ⟨0, by decide⟩ ⟨0, by decide⟩ = (1 : ℂ) / 2 ∧
    spinJzMatrix 1 ⟨1, by decide⟩ ⟨1, by decide⟩ = -(1 : ℂ) / 2 ∧
    spinJzMatrix 2 ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 ∧
    spinJzMatrix 2 ⟨1, by decide⟩ ⟨1, by decide⟩ = 0 ∧
    spinJzMatrix 2 ⟨2, by decide⟩ ⟨2, by decide⟩ = -1 :=
  ⟨spinJzMatrix_one_zero, spinJzMatrix_one_one,
   spinJzMatrix_two_zero, spinJzMatrix_two_one, spinJzMatrix_two_two⟩

assert_pure_kernel spinDim_zero
assert_pure_kernel spinDim_fundamental
assert_pure_kernel spinDim_adjoint
assert_pure_kernel spinDim_pos
assert_pure_kernel casimir_zero
assert_pure_kernel casimir_nonneg
assert_pure_kernel triangleAdmissible_trivial
assert_pure_kernel triangleAdmissible_perm12
assert_pure_kernel triangleAdmissible_perm23
assert_pure_kernel triangleAdmissible_perm13
assert_pure_kernel triangleAdmissible_rot
assert_pure_kernel magneticWeight_eq
assert_pure_kernel twiceWeight_highest
assert_pure_kernel magneticWeight_highest
assert_pure_kernel twiceWeight_lowest
assert_pure_kernel magneticWeight_lowest
assert_pure_kernel twiceWeight_strictMono
assert_pure_kernel magneticWeight_strictMono
assert_pure_kernel twiceWeight_injective
assert_pure_kernel magneticWeight_injective
assert_pure_kernel twiceWeight_bounds
assert_pure_kernel magneticWeight_bounds
assert_pure_kernel abs_magneticWeight_le
assert_pure_kernel twiceWeight_parity
assert_pure_kernel twiceWeight_rev
assert_pure_kernel magneticWeight_rev
assert_pure_kernel sum_twiceWeight_eq_zero
assert_pure_kernel sum_magneticWeight_eq_zero
assert_pure_kernel three_mul_sum_twiceWeight_sq
assert_pure_kernel sum_magneticWeight_sq
assert_pure_kernel loweringNormSq_eq
assert_pure_kernel raisingNormSq_eq
assert_pure_kernel loweringNormSq_nonneg
assert_pure_kernel raisingNormSq_nonneg
assert_pure_kernel raisingNormSq_highest
assert_pure_kernel raisingNormSq_eq_zero_iff
assert_pure_kernel raisingNormSq_pos_of_lt
assert_pure_kernel loweringNormSq_lowest
assert_pure_kernel loweringNormSq_eq_zero_iff
assert_pure_kernel loweringNormSq_pos_of_pos
assert_pure_kernel raisingNormSq_rev
assert_pure_kernel loweringNormSq_rev
assert_pure_kernel loweringNormSq_sub_raisingNormSq
assert_pure_kernel casimir_decomp_on_weight
assert_pure_kernel sum_loweringNormSq
assert_pure_kernel sum_raisingNormSq
assert_pure_kernel clebschGordanRange_card
assert_pure_kernel clebschGordanRange_comm
assert_pure_kernel triangleAdmissible_iff_mem_clebschGordanRange
assert_pure_kernel clebschGordanDecomp
assert_pure_kernel ClebschGordanEquivariantIso
assert_pure_kernel clebschGordan_equivariant_iso_inhabited_axiom
assert_pure_kernel clebschGordanDecomp_unconditional
assert_pure_kernel clebschGordan_dim_check
assert_pure_kernel trivalentIntertwinerDim_trivial
assert_pure_kernel trivalentIntertwinerDim_eq_ite_mem
assert_pure_kernel sum_trivalentIntertwinerDim_clebschGordanRange
assert_pure_kernel not_triangleAdmissible_three_half
assert_pure_kernel trivalentIntertwinerDim_three_half
assert_pure_kernel not_triangleAdmissible_triangle_violated
assert_pure_kernel raisingNormSq_neg_above_highest_weight
assert_pure_kernel loweringNormSq_neg_below_lowest_weight
assert_pure_kernel twiceWeight_succ
assert_pure_kernel magneticWeight_succ
assert_pure_kernel raisingNormSq_castSucc_eq_loweringNormSq_succ
assert_pure_kernel stretched_mem_clebschGordanRange
assert_pure_kernel antistretched_mem_clebschGordanRange
assert_pure_kernel casimirEigenvalue_add
assert_pure_kernel SpinBasisIdx
assert_pure_kernel SpinVec
assert_pure_kernel twiceMagWeight
assert_pure_kernel twiceMagWeight_eq_neg_twiceWeight
assert_pure_kernel twiceMagWeight_eq_twiceWeight_rev
assert_pure_kernel twiceMagWeight_highest
assert_pure_kernel twiceMagWeight_lowest
assert_pure_kernel twiceMagWeight_rev
assert_pure_kernel twiceMagWeight_revPerm
assert_pure_kernel twiceMagWeight_strictAnti
assert_pure_kernel twiceMagWeight_injective
assert_pure_kernel twiceMagWeight_parity
assert_pure_kernel twiceMagWeight_modEq
assert_pure_kernel twiceMagWeight_bounds
assert_pure_kernel sum_twiceMagWeight_eq_zero
assert_pure_kernel magWeight
assert_pure_kernel magWeight_eq_neg_magneticWeight
assert_pure_kernel magWeight_highest
assert_pure_kernel magWeight_lowest
assert_pure_kernel magWeight_revPerm
assert_pure_kernel magWeight_strictAnti
assert_pure_kernel magWeight_injective
assert_pure_kernel sum_magWeight_eq_zero
assert_pure_kernel sum_magWeight_sq
assert_pure_kernel spinJzMatrix
assert_pure_kernel spinJzMatrix_apply_same
assert_pure_kernel spinJzMatrix_apply_ne
assert_pure_kernel spinJzMatrix_isHermitian
assert_pure_kernel trace_spinJzMatrix_eq_zero
assert_pure_kernel trace_spinJzMatrix_sq
assert_pure_kernel trace_spinJzMatrix_zero
assert_pure_kernel spinJzMatrix_zero_zero
assert_pure_kernel spinJzMatrix_one_zero
assert_pure_kernel spinJzMatrix_one_one
assert_pure_kernel spinJzMatrix_two_zero
assert_pure_kernel spinJzMatrix_two_one
assert_pure_kernel spinJzMatrix_two_two
assert_pure_kernel clebschGordanSigmaCard
assert_pure_kernel clebschGordanSigmaEquivProd
assert_pure_kernel clebschGordanChannelEquiv
assert_pure_kernel clebschGordanVecLinearEquiv
assert_pure_kernel clebschGordanVecLinearEquiv_apply
assert_pure_kernel clebschGordanVecLinearEquiv_symm_apply
assert_pure_kernel clebschGordanVecInner_eq
assert_pure_kernel clebschGordanVecNormSq_eq
assert_pure_kernel clebschGordanChannelParseval
assert_pure_kernel uncoupledTwiceMagWeight
assert_pure_kernel uncoupledTwiceMagWeight_highest
assert_pure_kernel sum_uncoupledTwiceMagWeight_eq_zero
assert_pure_kernel sum_coupledTwiceMagWeight_eq_zero

end PhysProof.SU2Irreps

namespace PhysProof.SU2Irreps
assert_no_sorry clebschGordanDecomp
assert_no_sorry clebschGordanDecomp_unconditional
assert_no_sorry SpinBasisIdx
assert_no_sorry SpinVec
assert_no_sorry twiceMagWeight
assert_no_sorry twiceMagWeight_eq_neg_twiceWeight
assert_no_sorry twiceMagWeight_eq_twiceWeight_rev
assert_no_sorry twiceMagWeight_highest
assert_no_sorry twiceMagWeight_lowest
assert_no_sorry twiceMagWeight_rev
assert_no_sorry twiceMagWeight_revPerm
assert_no_sorry twiceMagWeight_strictAnti
assert_no_sorry twiceMagWeight_injective
assert_no_sorry twiceMagWeight_parity
assert_no_sorry twiceMagWeight_modEq
assert_no_sorry twiceMagWeight_bounds
assert_no_sorry sum_twiceMagWeight_eq_zero
assert_no_sorry magWeight
assert_no_sorry magWeight_eq_neg_magneticWeight
assert_no_sorry magWeight_highest
assert_no_sorry magWeight_lowest
assert_no_sorry magWeight_revPerm
assert_no_sorry magWeight_strictAnti
assert_no_sorry magWeight_injective
assert_no_sorry sum_magWeight_eq_zero
assert_no_sorry sum_magWeight_sq
assert_no_sorry spinJzMatrix
assert_no_sorry spinJzMatrix_apply_same
assert_no_sorry spinJzMatrix_apply_ne
assert_no_sorry spinJzMatrix_isHermitian
assert_no_sorry trace_spinJzMatrix_eq_zero
assert_no_sorry trace_spinJzMatrix_sq
assert_no_sorry trace_spinJzMatrix_zero
assert_no_sorry spinJzMatrix_zero_zero
assert_no_sorry spinJzMatrix_one_zero
assert_no_sorry spinJzMatrix_one_one
assert_no_sorry spinJzMatrix_two_zero
assert_no_sorry spinJzMatrix_two_one
assert_no_sorry spinJzMatrix_two_two
assert_no_sorry clebschGordanSigmaCard
assert_no_sorry clebschGordanSigmaEquivProd
assert_no_sorry clebschGordanChannelEquiv
assert_no_sorry clebschGordanVecLinearEquiv
assert_no_sorry clebschGordanVecLinearEquiv_apply
assert_no_sorry clebschGordanVecLinearEquiv_symm_apply
assert_no_sorry clebschGordanVecInner_eq
assert_no_sorry clebschGordanVecNormSq_eq
assert_no_sorry clebschGordanChannelParseval
assert_no_sorry uncoupledTwiceMagWeight
assert_no_sorry uncoupledTwiceMagWeight_highest
assert_no_sorry sum_uncoupledTwiceMagWeight_eq_zero
assert_no_sorry sum_coupledTwiceMagWeight_eq_zero
end PhysProof.SU2Irreps
