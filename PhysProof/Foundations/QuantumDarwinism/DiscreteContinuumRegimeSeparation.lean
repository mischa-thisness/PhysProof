import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finsupp.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.Metatheory.StatementCoupling

/-! Discrete-Continuum Regime Separation — Finite Type I_d trivial center, unitary purity invariance, clean-room Dirichlet phase-torus recurrence, and isometric infinite-dimensional shift non-recurrence counterexample. -/

set_option linter.style.longLine false

namespace PhysProof.QuantumDarwinism.DiscreteContinuumRegimeSeparation

open scoped Matrix

theorem matrix_mem_center_iff_scalar {d : ℕ} [NeZero d]
    (M : Matrix (Fin d) (Fin d) ℂ) :
    (∀ X : Matrix (Fin d) (Fin d) ℂ, M * X = X * M) ↔
      ∃ c : ℂ, M = c • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  constructor
  · intro hcomm
    let i₀ : Fin d := ⟨0, NeZero.pos d⟩
    refine ⟨M i₀ i₀, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst hij
      have h := congr_fun (congr_fun (hcomm (Matrix.single i₀ i (1 : ℂ))) i₀) i
      simp [Matrix.mul_apply, Matrix.single_apply, mul_ite, ite_mul] at h
      simp [Matrix.smul_apply, h]
    · have h := congr_fun (congr_fun (hcomm (Matrix.single j j (1 : ℂ))) i) j
      simp [Matrix.mul_apply, Matrix.single_apply, mul_ite, Ne.symm hij] at h
      simp [Matrix.smul_apply, hij, h]
  · rintro ⟨c, rfl⟩ X
    simp

theorem central_idempotent_eq_zero_or_one {d : ℕ} [NeZero d]
    (P : Matrix (Fin d) (Fin d) ℂ)
    (hP_comm : ∀ X : Matrix (Fin d) (Fin d) ℂ, P * X = X * P)
    (hP_idem : P * P = P) :
    P = 0 ∨ P = 1 := by
  obtain ⟨c, rfl⟩ := (matrix_mem_center_iff_scalar P).mp hP_comm
  let i₀ : Fin d := ⟨0, NeZero.pos d⟩
  have h := congr_fun (congr_fun hP_idem i₀) i₀
  simp only [Matrix.mul_smul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
  have hmul : c * (c - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hmul with hc0 | hc1
  · left; simp [hc0]
  · right; have hc : c = 1 := sub_eq_zero.mp hc1; simp [hc]

theorem no_disjoint_nontrivial_central_observables {d : ℕ} [NeZero d]
    (P Q : Matrix (Fin d) (Fin d) ℂ)
    (hP_comm : ∀ X : Matrix (Fin d) (Fin d) ℂ, P * X = X * P)
    (hQ_comm : ∀ X : Matrix (Fin d) (Fin d) ℂ, Q * X = X * Q)
    (hPQ : P * Q = 0) :
    P = 0 ∨ Q = 0 := by
  obtain ⟨cP, rfl⟩ := (matrix_mem_center_iff_scalar P).mp hP_comm
  obtain ⟨cQ, rfl⟩ := (matrix_mem_center_iff_scalar Q).mp hQ_comm
  let i₀ : Fin d := ⟨0, NeZero.pos d⟩
  have h := congr_fun (congr_fun hPQ i₀) i₀
  simp only [Matrix.mul_smul, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.zero_apply,
    smul_eq_mul, mul_one] at h
  rcases mul_eq_zero.mp h with hcQ | hcP
  · right; simp [hcQ]
  · left; simp [hcP]

theorem noncentral_orthogonal_projections_exist_fin2 :
    ∃ P Q : Matrix (Fin 2) (Fin 2) ℂ,
      Pᴴ = P ∧ Qᴴ = Q ∧ P * P = P ∧ Q * Q = Q ∧ P * Q = 0 ∧ Q * P = 0 ∧
      P ≠ 0 ∧ Q ≠ 0 ∧ (¬ ∀ X, P * X = X * P) ∧ (¬ ∀ X, Q * X = X * Q) := by
  refine ⟨!![1, 0; 0, 0], !![0, 0; 0, 1], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · intro h; have := congr_fun (congr_fun h 0) 0; simp at this
  · intro h; have := congr_fun (congr_fun h 1) 1; simp at this
  · intro h
    have h01 := congr_fun (congr_fun (h !![0, 1; 0, 0]) 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
  · intro h
    have h01 := congr_fun (congr_fun (h !![0, 1; 0, 0]) 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

theorem unitary_purity_invariant {d : ℕ}
    (U : Matrix.unitaryGroup (Fin d) ℂ) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.trace ((((U : Matrix (Fin d) (Fin d) ℂ) * ρ * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) *
      ((U : Matrix (Fin d) (Fin d) ℂ) * ρ * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ))) =
      Matrix.trace (ρ * ρ) := by
  have hU_left : (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U : Matrix (Fin d) (Fin d) ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp U.prop
  have hsq :
      ((U : Matrix (Fin d) (Fin d) ℂ) * ρ * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) *
        ((U : Matrix (Fin d) (Fin d) ℂ) * ρ * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) =
      (U : Matrix (Fin d) (Fin d) ℂ) * (ρ * ρ) * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
    calc
      ((U : Matrix (Fin d) (Fin d) ℂ) * ρ * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) *
          ((U : Matrix (Fin d) (Fin d) ℂ) * ρ * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ)
          = (U : Matrix (Fin d) (Fin d) ℂ) * ρ *
              (((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U : Matrix (Fin d) (Fin d) ℂ)) * ρ) *
              (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = (U : Matrix (Fin d) (Fin d) ℂ) * (ρ * ρ) * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
            rw [hU_left, one_mul]; simp only [Matrix.mul_assoc]
  rw [hsq, Matrix.trace_mul_cycle, hU_left, one_mul]

noncomputable def purePlusStateFin2 : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • !![1, 1; 1, 1]

noncomputable def maximallyMixedFin2 : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • !![1, 0; 0, 1]

theorem no_unitary_dephasing_fin2 :
    ¬ ∃ U : Matrix.unitaryGroup (Fin 2) ℂ,
      (U : Matrix (Fin 2) (Fin 2) ℂ) * purePlusStateFin2 * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ =
        maximallyMixedFin2 := by
  rintro ⟨U, hU⟩
  have hpur := unitary_purity_invariant U purePlusStateFin2
  rw [hU] at hpur
  have htr1 : Matrix.trace (purePlusStateFin2 * purePlusStateFin2) = 1 := by
    dsimp only [purePlusStateFin2]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul]
    have hM : (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 1; 1, 1] = !![2, 2; 2, 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    rw [hM]
    simp [Matrix.trace, Fin.sum_univ_two]
    norm_num
  have htr2 : Matrix.trace (maximallyMixedFin2 * maximallyMixedFin2) = (1 / 2 : ℂ) := by
    dsimp only [maximallyMixedFin2]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul]
    have hM : (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; 0, 1] = !![1, 0; 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hM]
    simp [Matrix.trace, Fin.sum_univ_two]
    norm_num
  rw [htr1, htr2] at hpur
  norm_num at hpur

theorem dirichlet_phase_recurrence_exists (m K : ℕ) (hK : 1 ≤ K) (ω : Fin m → ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ K ^ m ∧
      ∃ z : Fin m → ℤ, ∀ j : Fin m, (K : ℝ) * |(n : ℝ) * ω j - (z j : ℝ)| < 1 := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  let box : Fin (K ^ m + 1) → (Fin m → Fin K) := fun t j =>
    ⟨⌊(K : ℝ) * Int.fract ((t.val : ℝ) * ω j)⌋₊, by
      rw [Nat.floor_lt (mul_nonneg hKpos.le (Int.fract_nonneg _))]
      calc
        (K : ℝ) * Int.fract ((t.val : ℝ) * ω j) < (K : ℝ) * 1 :=
          mul_lt_mul_of_pos_left (Int.fract_lt_one _) hKpos
        _ = (K : ℝ) := mul_one _⟩
  have hcard : Fintype.card (Fin m → Fin K) < Fintype.card (Fin (K ^ m + 1)) := by
    simp [Fintype.card_fin]
  obtain ⟨t₁, t₂, hne, hbox⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard
  have hval_ne : t₁.val ≠ t₂.val := fun h => hne (Fin.ext h)
  have hpair : ∃ a b : Fin (K ^ m + 1), a.val < b.val ∧ box a = box b := by
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · exact ⟨t₁, t₂, hlt, hbox⟩
    · exact ⟨t₂, t₁, hgt, hbox.symm⟩
  obtain ⟨a, b, hab, heq⟩ := hpair
  refine ⟨b.val - a.val, by omega, by omega,
    fun j => ⌊(b.val : ℝ) * ω j⌋ - ⌊(a.val : ℝ) * ω j⌋, fun j => ?_⟩
  have hj : (box a j).val = (box b j).val := congrArg Fin.val (congrFun heq j)
  dsimp only [box] at hj
  set fa : ℝ := Int.fract ((a.val : ℝ) * ω j)
  set fb : ℝ := Int.fract ((b.val : ℝ) * ω j)
  have ha_lo : ((⌊(K : ℝ) * fa⌋₊ : ℕ) : ℝ) ≤ (K : ℝ) * fa :=
    Nat.floor_le (mul_nonneg hKpos.le (Int.fract_nonneg _))
  have ha_hi : (K : ℝ) * fa < ((⌊(K : ℝ) * fa⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hb_lo : ((⌊(K : ℝ) * fb⌋₊ : ℕ) : ℝ) ≤ (K : ℝ) * fb :=
    Nat.floor_le (mul_nonneg hKpos.le (Int.fract_nonneg _))
  have hb_hi : (K : ℝ) * fb < ((⌊(K : ℝ) * fb⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [← hj] at hb_lo hb_hi
  have hdiff_abs : |(K : ℝ) * fb - (K : ℝ) * fa| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  have hcast : ((b.val - a.val : ℕ) : ℝ) = (b.val : ℝ) - (a.val : ℝ) :=
    Nat.cast_sub (le_of_lt hab)
  have hfract_diff :
      fb - fa = ((b.val - a.val : ℕ) : ℝ) * ω j -
        ((⌊(b.val : ℝ) * ω j⌋ - ⌊(a.val : ℝ) * ω j⌋ : ℤ) : ℝ) := by
    dsimp only [fb, fa]
    rw [Int.fract, Int.fract, hcast, Int.cast_sub]
    ring
  have hrewrite :
      (K : ℝ) * |((b.val - a.val : ℕ) : ℝ) * ω j -
          ((⌊(b.val : ℝ) * ω j⌋ - ⌊(a.val : ℝ) * ω j⌋ : ℤ) : ℝ)| =
        |(K : ℝ) * fb - (K : ℝ) * fa| := by
    rw [← hfract_diff, ← mul_sub, abs_mul, abs_of_pos hKpos]
  rw [hrewrite]
  exact hdiff_abs

noncomputable def finitePhaseOrbit {m : ℕ} (c : Fin m → ℂ) (ω : Fin m → ℝ) (n : ℕ) : Fin m → ℂ :=
  fun j => c j * Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * ω j))

private lemma norm_exp_two_pi_I_sub_one_le (θ : ℝ) (z : ℤ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) - 1‖ ≤ 2 * Real.pi * |θ - (z : ℝ)| := by
  have hexp_eq :
      Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) =
        Complex.exp ((((2 * Real.pi * (θ - (z : ℝ)) : ℝ) : ℂ)) * Complex.I) := by
    have hsplit :
        (2 * Real.pi * Complex.I * (θ : ℂ)) =
          (((2 * Real.pi * (θ - (z : ℝ)) : ℝ) : ℂ) * Complex.I) +
            ((z : ℂ) * (2 * Real.pi * Complex.I)) := by
      push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp_eq]
  set φ : ℝ := 2 * Real.pi * (θ - (z : ℝ))
  have hnorm_sq : ‖Complex.exp ((φ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ φ ^ 2 := by
    rw [Complex.exp_mul_I]
    have hre : (Complex.cos (φ : ℂ) + Complex.sin (φ : ℂ) * Complex.I - 1).re =
        Real.cos φ - 1 := by
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    have him : (Complex.cos (φ : ℂ) + Complex.sin (φ : ℂ) * Complex.I - 1).im =
        Real.sin φ := by
      simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have htrig : (Real.cos φ - 1) * (Real.cos φ - 1) + Real.sin φ * Real.sin φ =
        4 * Real.sin (φ / 2) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq φ
      have hcos2 : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
        have h := Real.cos_two_mul' (φ / 2)
        have hsc2 := Real.sin_sq_add_cos_sq (φ / 2)
        have h2 : 2 * (φ / 2) = φ := by ring
        rw [h2] at h
        nlinarith
      nlinarith
    rw [htrig]
    have hsin : |Real.sin (φ / 2)| ≤ |φ / 2| := Real.abs_sin_le_abs
    have hsq : Real.sin (φ / 2) ^ 2 ≤ (φ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (φ / 2)), ← sq_abs (φ / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    nlinarith
  have hnonneg_lhs : 0 ≤ ‖Complex.exp ((φ : ℂ) * Complex.I) - 1‖ := norm_nonneg _
  have habs : ‖Complex.exp ((φ : ℂ) * Complex.I) - 1‖ ≤ |φ| := by
    rw [← sq_abs φ] at hnorm_sq
    nlinarith [abs_nonneg φ]
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  calc
    ‖Complex.exp ((φ : ℂ) * Complex.I) - 1‖ ≤ |φ| := habs
    _ = 2 * Real.pi * |θ - (z : ℝ)| := by
      dsimp only [φ]
      rw [abs_mul, abs_of_nonneg hpi]

theorem finite_phase_torus_orbit_recurs {m : ℕ} (c : Fin m → ℂ) (ω : Fin m → ℝ)
    (ε : ℝ) (hε : 0 < ε) (N₀ : ℕ) :
    ∃ n : ℕ, N₀ ≤ n ∧ 1 ≤ n ∧
      ∑ j : Fin m, ‖finitePhaseOrbit c ω n j - c j‖ ^ 2 < ε ^ 2 := by
  let S : ℝ := ∑ j : Fin m, ‖c j‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  obtain ⟨K0, hK0⟩ := exists_nat_gt ((2 * Real.pi) ^ 2 * S / ε ^ 2)
  let K : ℕ := max 1 (K0 + 1)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hK1)
  have hK_ge_K0 : (K0 : ℝ) < (K : ℝ) := by
    have : K0 < K := Nat.lt_of_lt_of_le (Nat.lt_succ_self K0) (le_max_right 1 (K0 + 1))
    exact Nat.cast_lt.mpr this
  have hK_sq_gt : (2 * Real.pi) ^ 2 * S < (K : ℝ) ^ 2 * ε ^ 2 := by
    have hK_gt_bound : (2 * Real.pi) ^ 2 * S / ε ^ 2 < (K : ℝ) := lt_trans hK0 hK_ge_K0
    have h1 : (2 * Real.pi) ^ 2 * S < (K : ℝ) * ε ^ 2 := (div_lt_iff₀ hε2).mp hK_gt_bound
    have hK_ge_one : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    have hK_le_sq : (K : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
    have h2 : (K : ℝ) * ε ^ 2 ≤ (K : ℝ) ^ 2 * ε ^ 2 := mul_le_mul_of_nonneg_right hK_le_sq hε2.le
    exact lt_of_lt_of_le h1 h2
  let ω' : Fin m → ℝ := fun j => ((N₀ + 1 : ℕ) : ℝ) * ω j
  obtain ⟨q, hq1, _, z, hz⟩ := dirichlet_phase_recurrence_exists m K hK1 ω'
  have hqn : N₀ ≤ q * (N₀ + 1) := by
    calc
      N₀ ≤ 1 * (N₀ + 1) := by omega
      _ ≤ q * (N₀ + 1) := Nat.mul_le_mul_right (N₀ + 1) hq1
  have hqpos : 1 ≤ q * (N₀ + 1) := by
    calc
      1 ≤ 1 * (N₀ + 1) := by omega
      _ ≤ q * (N₀ + 1) := Nat.mul_le_mul_right (N₀ + 1) hq1
  refine ⟨q * (N₀ + 1), hqn, hqpos, ?_⟩
  have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hterm : ∀ j : Fin m,
      (K : ℝ) ^ 2 * ‖finitePhaseOrbit c ω (q * (N₀ + 1)) j - c j‖ ^ 2 ≤
        (2 * Real.pi) ^ 2 * ‖c j‖ ^ 2 := by
    intro j
    have hfact :
        finitePhaseOrbit c ω (q * (N₀ + 1)) j - c j =
          c j * (Complex.exp (2 * Real.pi * Complex.I * (((q * (N₀ + 1) : ℕ) : ℝ) * ω j)) - 1) := by
      dsimp only [finitePhaseOrbit]; ring
    rw [hfact, norm_mul]
    set dθ : ℝ := ‖Complex.exp (2 * Real.pi * Complex.I * (((q * (N₀ + 1) : ℕ) : ℝ) * ω j)) - 1‖
    have hphase_eq : (((q * (N₀ + 1) : ℕ) : ℝ) * ω j) = (q : ℝ) * ω' j := by
      dsimp only [ω']; push_cast; ring
    have hbd : dθ ≤ 2 * Real.pi * |(q : ℝ) * ω' j - (z j : ℝ)| := by
      rw [← hphase_eq]
      dsimp only [dθ]
      simpa only [Complex.ofReal_mul] using
        norm_exp_two_pi_I_sub_one_le (((q * (N₀ + 1) : ℕ) : ℝ) * ω j) (z j)
    have hstep : (K : ℝ) * dθ ≤ 2 * Real.pi := by
      have hz_le : (K : ℝ) * |(q : ℝ) * ω' j - (z j : ℝ)| ≤ 1 := (hz j).le
      calc
        (K : ℝ) * dθ ≤ (K : ℝ) * (2 * Real.pi * |(q : ℝ) * ω' j - (z j : ℝ)|) :=
          mul_le_mul_of_nonneg_left hbd hKpos.le
        _ = 2 * Real.pi * ((K : ℝ) * |(q : ℝ) * ω' j - (z j : ℝ)|) := by ring
        _ ≤ 2 * Real.pi * 1 := mul_le_mul_of_nonneg_left hz_le h2pi_nn
        _ = 2 * Real.pi := mul_one _
    have hmul_le : (K : ℝ) * (‖c j‖ * dθ) ≤ (2 * Real.pi) * ‖c j‖ := by
      calc
        (K : ℝ) * (‖c j‖ * dθ) = ‖c j‖ * ((K : ℝ) * dθ) := by ring
        _ ≤ ‖c j‖ * (2 * Real.pi) := mul_le_mul_of_nonneg_left hstep (norm_nonneg _)
        _ = (2 * Real.pi) * ‖c j‖ := mul_comm _ _
    have hnn : 0 ≤ (K : ℝ) * (‖c j‖ * dθ) :=
      mul_nonneg hKpos.le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hsq := pow_le_pow_left₀ hnn hmul_le 2
    rw [mul_pow (K : ℝ) (‖c j‖ * dθ) 2, mul_pow (2 * Real.pi) ‖c j‖ 2] at hsq
    exact hsq
  have hsum_le :
      (K : ℝ) ^ 2 * ∑ j : Fin m, ‖finitePhaseOrbit c ω (q * (N₀ + 1)) j - c j‖ ^ 2 ≤
        (2 * Real.pi) ^ 2 * S := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => hterm j)
  have hlt : (K : ℝ) ^ 2 * ∑ j : Fin m, ‖finitePhaseOrbit c ω (q * (N₀ + 1)) j - c j‖ ^ 2 <
      (K : ℝ) ^ 2 * ε ^ 2 := lt_of_le_of_lt hsum_le hK_sq_gt
  have hK2 : 0 < (K : ℝ) ^ 2 := sq_pos_of_pos hKpos
  exact lt_of_mul_lt_mul_left hlt hK2.le

theorem finite_phase_torus_no_permanent_separation {m : ℕ} (c : Fin m → ℂ) (ω : Fin m → ℝ)
    (ε : ℝ) (hε : 0 < ε) :
    ¬ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ε ^ 2 ≤ ∑ j : Fin m, ‖finitePhaseOrbit c ω n j - c j‖ ^ 2 := by
  rintro ⟨N₀, hsep⟩
  obtain ⟨n, hn, _, hrec⟩ := finite_phase_torus_orbit_recurs c ω ε hε N₀
  have hge := hsep n hn
  linarith

noncomputable def shiftZ (k : ℤ) (v : ℤ →₀ ℂ) : ℤ →₀ ℂ :=
  Finsupp.mapDomain (· + k) v

theorem shiftZ_iterate (n : ℕ) (v : ℤ →₀ ℂ) :
    (shiftZ 1)^[n] v = shiftZ (n : ℤ) v := by
  induction n with
  | zero =>
    ext k
    simp [shiftZ]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    dsimp only [shiftZ]
    rw [← Finsupp.mapDomain_comp]
    congr 1
    ext x
    dsimp only [Function.comp_apply]
    push_cast
    ring

private lemma shiftZ_apply (m : ℤ) (w : ℤ →₀ ℂ) (y : ℤ) :
    shiftZ m w y = w (y - m) := by
  let e : ℤ ≃ ℤ := ⟨(· + m), (· - m), fun x => by ring, fun x => by ring⟩
  exact Finsupp.mapDomain_equiv_apply (f := e) w y

private lemma shiftZ_norm_sq (m : ℤ) (w : ℤ →₀ ℂ) :
    ∑ k ∈ (shiftZ m w).support, ‖shiftZ m w k‖ ^ 2 = ∑ k ∈ w.support, ‖w k‖ ^ 2 := by
  have hinj : Function.Injective (fun x : ℤ => x + m) := add_left_injective m
  have hsupp : (shiftZ m w).support = w.support.image (· + m) := by
    ext y
    simp only [Finsupp.mem_support_iff, Finset.mem_image]
    rw [shiftZ_apply]
    constructor
    · intro hne
      exact ⟨y - m, hne, by ring⟩
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
  rw [hsupp, Finset.sum_image (fun _ _ _ _ h => hinj h)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [shiftZ_apply, add_sub_cancel_right]

theorem shiftZ_l2_isometry (m : ℤ) (u v : ℤ →₀ ℂ) :
    (∑ k ∈ (shiftZ m u).support, ‖shiftZ m u k‖ ^ 2 = ∑ k ∈ u.support, ‖u k‖ ^ 2) ∧
    (∑ k ∈ (shiftZ m u - shiftZ m v).support, ‖(shiftZ m u - shiftZ m v) k‖ ^ 2 =
      ∑ k ∈ (u - v).support, ‖(u - v) k‖ ^ 2) := by
  have hsub : shiftZ m u - shiftZ m v = shiftZ m (u - v) := by
    ext y
    simp only [sub_apply, shiftZ_apply]
  exact ⟨shiftZ_norm_sq m u, by rw [hsub]; exact shiftZ_norm_sq m (u - v)⟩

theorem infinite_shift_never_recurs (n : ℕ) (hn : 1 ≤ n) :
    let e₀ : ℤ →₀ ℂ := Finsupp.single 0 (1 : ℂ)
    (shiftZ 1)^[n] e₀ ≠ e₀ ∧
    ∑ k ∈ ((shiftZ 1)^[n] e₀ - e₀).support,
      ‖((shiftZ 1)^[n] e₀ - e₀) k‖ ^ 2 = 2 := by
  intro e₀
  have hshift : (shiftZ 1)^[n] e₀ = Finsupp.single (n : ℤ) (1 : ℂ) := by
    rw [shiftZ_iterate]
    dsimp only [shiftZ, e₀]
    rw [Finsupp.mapDomain_single, zero_add]
  have hne : (n : ℤ) ≠ 0 := by omega
  have hne_symm : (0 : ℤ) ≠ (n : ℤ) := hne.symm
  rw [hshift]
  refine ⟨?_, ?_⟩
  · intro heq
    have h0 := congrArg (fun f : ℤ →₀ ℂ => f 0) heq
    dsimp only [e₀] at h0
    rw [Finsupp.single_eq_of_ne hne_symm, Finsupp.single_eq_same] at h0
    norm_num at h0
  · have hsupp : (Finsupp.single (n : ℤ) (1 : ℂ) - e₀).support = ({(0 : ℤ), (n : ℤ)} : Finset ℤ) := by
      ext k
      simp only [Finsupp.mem_support_iff, sub_apply, Finset.mem_insert,
        Finset.mem_singleton, e₀]
      by_cases hk0 : k = 0
      · subst hk0
        rw [Finsupp.single_eq_of_ne hne_symm, Finsupp.single_eq_same]
        simp
      · by_cases hkn : k = (n : ℤ)
        · subst hkn
          rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne]
          simp
        · rw [Finsupp.single_eq_of_ne hkn, Finsupp.single_eq_of_ne hk0]
          simp [hk0, hkn]
    rw [hsupp, Finset.sum_pair hne_symm]
    dsimp only [e₀]
    simp only [sub_apply]
    rw [Finsupp.single_eq_of_ne hne_symm, Finsupp.single_eq_same,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne]
    norm_num

noncomputable def witnessAmpFin2 : Fin 2 → ℂ := ![(1 : ℂ), (1 : ℂ)]
noncomputable def witnessFreqFin2 : Fin 2 → ℝ := ![(1 / 2 : ℝ), (1 / 3 : ℝ)]

theorem fin2_nontrivial_phase_orbit_witness :
    finitePhaseOrbit witnessAmpFin2 witnessFreqFin2 1 ≠ witnessAmpFin2 ∧
    ∃ n : ℕ, 1 ≤ n ∧
      ∑ j : Fin 2, ‖finitePhaseOrbit witnessAmpFin2 witnessFreqFin2 n j - witnessAmpFin2 j‖ ^ 2 <
        (1 : ℝ) ^ 2 := by
  constructor
  · intro heq
    have h0 := congrFun heq 0
    dsimp only [finitePhaseOrbit, witnessAmpFin2, witnessFreqFin2] at h0
    simp only [Matrix.cons_val_zero, Nat.cast_one, one_mul] at h0
    push_cast at h0
    have harg : (2 * (Real.pi : ℂ) * Complex.I * (1 * (2 : ℂ)⁻¹)) = (Real.pi : ℂ) * Complex.I := by
      ring
    rw [one_div, harg, Complex.exp_pi_mul_I] at h0
    norm_num at h0
  · obtain ⟨n, _, hn1, hrec⟩ :=
      finite_phase_torus_orbit_recurs witnessAmpFin2 witnessFreqFin2 1 one_pos 0
    exact ⟨n, hn1, hrec⟩

assert_no_sorry matrix_mem_center_iff_scalar
assert_no_sorry central_idempotent_eq_zero_or_one
assert_no_sorry no_disjoint_nontrivial_central_observables
assert_no_sorry noncentral_orthogonal_projections_exist_fin2
assert_no_sorry unitary_purity_invariant
assert_no_sorry no_unitary_dephasing_fin2
assert_no_sorry dirichlet_phase_recurrence_exists
assert_no_sorry finite_phase_torus_orbit_recurs
assert_no_sorry finite_phase_torus_no_permanent_separation
assert_no_sorry shiftZ_iterate
assert_no_sorry shiftZ_l2_isometry
assert_no_sorry infinite_shift_never_recurs
assert_no_sorry fin2_nontrivial_phase_orbit_witness

assert_pure_kernel matrix_mem_center_iff_scalar
assert_pure_kernel central_idempotent_eq_zero_or_one
assert_pure_kernel no_disjoint_nontrivial_central_observables
assert_pure_kernel noncentral_orthogonal_projections_exist_fin2
assert_pure_kernel unitary_purity_invariant
assert_pure_kernel no_unitary_dephasing_fin2
assert_pure_kernel dirichlet_phase_recurrence_exists
assert_pure_kernel finite_phase_torus_orbit_recurs
assert_pure_kernel finite_phase_torus_no_permanent_separation
assert_pure_kernel shiftZ_iterate
assert_pure_kernel shiftZ_l2_isometry
assert_pure_kernel infinite_shift_never_recurs
assert_pure_kernel fin2_nontrivial_phase_orbit_witness

assert_statement_coupled matrix_mem_center_iff_scalar [Matrix]
assert_statement_coupled no_disjoint_nontrivial_central_observables [Matrix]
assert_statement_coupled unitary_purity_invariant [Matrix.trace, Matrix.unitaryGroup]
assert_statement_coupled dirichlet_phase_recurrence_exists [Fin]
assert_statement_coupled finite_phase_torus_orbit_recurs [finitePhaseOrbit]
assert_statement_coupled finite_phase_torus_no_permanent_separation [finitePhaseOrbit]
assert_statement_coupled shiftZ_l2_isometry [shiftZ, Finsupp.support]
assert_statement_coupled infinite_shift_never_recurs [shiftZ, Finsupp.single, Finsupp.support]

end PhysProof.QuantumDarwinism.DiscreteContinuumRegimeSeparation
