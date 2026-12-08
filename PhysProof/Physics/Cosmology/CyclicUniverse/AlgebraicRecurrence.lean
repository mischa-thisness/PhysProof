import PhysProof.Physics.Cosmology.CyclicUniverse.QuantumRecurrence
import PhysProof.Util.AssertPureKernel
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Transcendental.Liouville.Basic
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
import Mathlib.Util.AssertNoSorry

/-! Cyclic Universe — Effective Liouville recurrence lower bounds and negative control. -/

set_option linter.style.longLine false

namespace PhysProof
namespace CyclicUniverse

open Complex Real Polynomial

variable {D : ℕ}

private theorem norm_exp_I_sub_one_eq_two_abs_sin (φ : ℝ) :
    ‖Complex.exp ((↑φ : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (φ / 2)| := by
  have hsq : ‖Complex.exp ((↑φ : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * |Real.sin (φ / 2)|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sub_zero]
    have hcos : Real.cos φ = 1 - 2 * (Real.sin (φ / 2)) ^ 2 := by
      have h1 : Real.cos (2 * (φ / 2)) = 1 - 2 * (Real.sin (φ / 2)) ^ 2 := by
        rw [Real.cos_two_mul]
        nlinarith [Real.sin_sq_add_cos_sq (φ / 2)]
      have h2 : 2 * (φ / 2) = φ := by ring
      rwa [h2] at h1
    have hsc : (Real.cos φ) ^ 2 + (Real.sin φ) ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
    rw [mul_pow, sq_abs]
    nlinarith
  have h1 : 0 ≤ ‖Complex.exp ((↑φ : ℂ) * Complex.I) - 1‖ := norm_nonneg _
  have h2 : 0 ≤ 2 * |Real.sin (φ / 2)| := by positivity
  nlinarith [sq_nonneg (‖Complex.exp ((↑φ : ℂ) * Complex.I) - 1‖ - 2 * |Real.sin (φ / 2)|)]

private theorem norm_exp_neg_I_sub_one_eq (θ : ℝ) :
    ‖Complex.exp ((↑(-θ) : ℂ) * Complex.I) - 1‖ = ‖Complex.exp ((↑θ : ℂ) * Complex.I) - 1‖ := by
  have h : Complex.exp ((↑(-θ) : ℂ) * Complex.I) - 1 =
      -(Complex.exp ((↑(-θ) : ℂ) * Complex.I) * (Complex.exp ((↑θ : ℂ) * Complex.I) - 1)) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    have hsum : (↑(-θ) : ℂ) * Complex.I + (↑θ : ℂ) * Complex.I = 0 := by
      push_cast
      ring
    rw [hsum, Complex.exp_zero]
    ring
  rw [h, norm_neg, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem norm_exp_I_sub_one_ge_four_mul_dist_round (θ : ℝ) :
    4 * |θ / (2 * Real.pi) - (round (θ / (2 * Real.pi)) : ℝ)| ≤
      ‖Complex.exp ((↑θ : ℂ) * Complex.I) - 1‖ := by
  set u : ℝ := θ / (2 * Real.pi)
  set m : ℤ := round u
  set δ : ℝ := u - (m : ℝ)
  set φ : ℝ := 2 * Real.pi * δ
  have hpi : 0 < Real.pi := Real.pi_pos
  have hδ : |δ| ≤ 1 / 2 := abs_sub_round u
  have hθ : θ = (m : ℝ) * (2 * Real.pi) + φ := by
    simp only [φ, δ, u]
    field_simp [hpi.ne']
    ring
  have hexp : Complex.exp ((↑θ : ℂ) * Complex.I) = Complex.exp ((↑φ : ℂ) * Complex.I) := by
    rw [hθ]
    push_cast
    rw [show (((m : ℂ) * (2 * ↑Real.pi) + ↑φ) * Complex.I) =
        (m : ℂ) * (2 * ↑Real.pi * Complex.I) + ↑φ * Complex.I by ring]
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  rw [hexp, norm_exp_I_sub_one_eq_two_abs_sin]
  have hhalf_abs : |φ / 2| = Real.pi * |δ| := by
    have : φ / 2 = Real.pi * δ := by simp only [φ]; ring
    rw [this, abs_mul, abs_of_pos hpi]
  have hhalf_le : |φ / 2| ≤ Real.pi / 2 := by
    rw [hhalf_abs]
    nlinarith
  have hsin_abs : |Real.sin (φ / 2)| = Real.sin |φ / 2| := by
    rcases le_total 0 (φ / 2) with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [abs_of_nonneg h0]))]
    · rw [abs_of_nonpos h0, Real.sin_neg, abs_of_nonpos]
      have hneg : 0 ≤ -(φ / 2) := neg_nonneg.mpr h0
      have hle : -(φ / 2) ≤ Real.pi := by linarith [abs_of_nonpos h0]
      have hs := Real.sin_nonneg_of_nonneg_of_le_pi hneg hle
      rw [Real.sin_neg] at hs
      linarith
  have hjordan : 2 / Real.pi * |φ / 2| ≤ Real.sin |φ / 2| :=
    Real.mul_le_sin (abs_nonneg _) hhalf_le
  rw [hsin_abs]
  have h4 : 4 * |δ| = 2 * (2 / Real.pi * |φ / 2|) := by
    rw [hhalf_abs]
    field_simp [hpi.ne']
    ring
  linarith

theorem phase_defect_le_of_psi_norm (α : Fin D → ℂ) (E : Fin D → ℝ) (j k : Fin D)
    (hj : α j ≠ 0) (hk : α k ≠ 0) (hEj : 0 < E j) (t : ℝ) :
    |(round (E j * t / (2 * Real.pi)) : ℝ) * (E k / E j) -
        (round (E k * t / (2 * Real.pi)) : ℝ)| ≤
      ((1 / ‖α k‖ + |E k / E j| / ‖α j‖) / 4) * ‖psi α E t - psi α E 0‖ := by
  set q : ℤ := round (E j * t / (2 * Real.pi))
  set p : ℤ := round (E k * t / (2 * Real.pi))
  set δj : ℝ := E j * t / (2 * Real.pi) - (q : ℝ)
  set δk : ℝ := E k * t / (2 * Real.pi) - (p : ℝ)
  set ρ : ℝ := E k / E j
  have hαj : 0 < ‖α j‖ := norm_pos_iff.mpr hj
  have hαk : 0 < ‖α k‖ := norm_pos_iff.mpr hk
  have hbound_j : 4 * |δj| ≤ ‖psi α E t - psi α E 0‖ / ‖α j‖ := by
    have h1 := norm_exp_I_sub_one_ge_four_mul_dist_round (E j * t)
    have h2 : ‖Complex.exp ((↑(-(E j) * t) : ℂ) * Complex.I) - 1‖ =
        ‖Complex.exp ((↑(E j * t) : ℂ) * Complex.I) - 1‖ := by
      have : -(E j) * t = -(E j * t) := by ring
      rw [this, norm_exp_neg_I_sub_one_eq]
    have h3 : ‖α j‖ * ‖Complex.exp ((↑(-(E j) * t) : ℂ) * Complex.I) - 1‖ ≤
        ‖psi α E t - psi α E 0‖ := by
      rw [← norm_psi_sub_initial]
      have := norm_le_pi_norm (psi α E t - psi α E 0) j
      simpa [psi_zero] using this
    rw [le_div_iff₀ hαj]
    have h4 : 4 * |δj| * ‖α j‖ ≤ ‖α j‖ * ‖Complex.exp ((↑(E j * t) : ℂ) * Complex.I) - 1‖ := by
      rw [mul_comm (‖α j‖)]
      exact mul_le_mul_of_nonneg_right h1 hαj.le
    linarith [h2 ▸ h3]
  have hbound_k : 4 * |δk| ≤ ‖psi α E t - psi α E 0‖ / ‖α k‖ := by
    have h1 := norm_exp_I_sub_one_ge_four_mul_dist_round (E k * t)
    have h2 : ‖Complex.exp ((↑(-(E k) * t) : ℂ) * Complex.I) - 1‖ =
        ‖Complex.exp ((↑(E k * t) : ℂ) * Complex.I) - 1‖ := by
      have : -(E k) * t = -(E k * t) := by ring
      rw [this, norm_exp_neg_I_sub_one_eq]
    have h3 : ‖α k‖ * ‖Complex.exp ((↑(-(E k) * t) : ℂ) * Complex.I) - 1‖ ≤
        ‖psi α E t - psi α E 0‖ := by
      rw [← norm_psi_sub_initial]
      have := norm_le_pi_norm (psi α E t - psi α E 0) k
      simpa [psi_zero] using this
    rw [le_div_iff₀ hαk]
    have h4 : 4 * |δk| * ‖α k‖ ≤ ‖α k‖ * ‖Complex.exp ((↑(E k * t) : ℂ) * Complex.I) - 1‖ := by
      rw [mul_comm (‖α k‖)]
      exact mul_le_mul_of_nonneg_right h1 hαk.le
    linarith [h2 ▸ h3]
  have hid : (q : ℝ) * ρ - (p : ℝ) = δk - ρ * δj := by
    simp only [δj, δk, ρ]
    field_simp [hEj.ne', Real.pi_ne_zero]
    ring
  rw [hid]
  have htri : |δk - ρ * δj| ≤ |δk| + |ρ| * |δj| := by
    calc |δk - ρ * δj| = |δk + (-(ρ * δj))| := by ring_nf
      _ ≤ |δk| + |-(ρ * δj)| := abs_add_le _ _
      _ = |δk| + |ρ| * |δj| := by rw [abs_neg, abs_mul]
  have hdj : |δj| ≤ ‖psi α E t - psi α E 0‖ / (4 * ‖α j‖) := by
    rw [le_div_iff₀ (by positivity)]
    have := (le_div_iff₀ hαj).mp hbound_j
    linarith
  have hdk : |δk| ≤ ‖psi α E t - psi α E 0‖ / (4 * ‖α k‖) := by
    rw [le_div_iff₀ (by positivity)]
    have := (le_div_iff₀ hαk).mp hbound_k
    linarith
  calc |δk - ρ * δj|
      ≤ |δk| + |ρ| * |δj| := htri
    _ ≤ ‖psi α E t - psi α E 0‖ / (4 * ‖α k‖) +
          |ρ| * (‖psi α E t - psi α E 0‖ / (4 * ‖α j‖)) := by
        gcongr
    _ = ((1 / ‖α k‖ + |ρ| / ‖α j‖) / 4) * ‖psi α E t - psi α E 0‖ := by
        field_simp [hαj.ne', hαk.ne']

private theorem round_pos_and_le_of_half_lt {u : ℝ} (hu : 1 / 2 < u) :
    1 ≤ round u ∧ (round u : ℝ) ≤ 2 * u := by
  have h1 : (0 : ℝ) < (round u : ℝ) := by
    have habs := abs_sub_round u
    rw [abs_le] at habs
    linarith
  have hq : 1 ≤ round u := by
    have : (0 : ℤ) < round u := by exact_mod_cast h1
    omega
  have hle : (round u : ℝ) ≤ 2 * u := by
    have := round_le_add_half u
    linarith
  exact ⟨hq, hle⟩

private theorem natDegree_pos_of_root {α : ℝ} {f : ℤ[X]}
    (hf0 : f ≠ 0) (hroot : Polynomial.eval α (f.map (algebraMap ℤ ℝ)) = 0) :
    1 ≤ f.natDegree := by
  by_contra h
  have h0 : f.natDegree = 0 := by omega
  rw [Polynomial.natDegree_eq_zero] at h0
  obtain ⟨c, rfl⟩ := h0
  have hc0 : c ≠ 0 := by
    intro hc
    exact hf0 (by rw [hc, map_zero])
  have hcR : (c : ℝ) = 0 := by
    simpa using hroot
  exact hc0 (Int.cast_eq_zero.mp hcR)

theorem algebraic_recurrence_norm_lower_bound (α : Fin D → ℂ) (E : Fin D → ℝ) (j k : Fin D)
    (hj : α j ≠ 0) (hk : α k ≠ 0) (hEj : 0 < E j) (hirr : Irrational (E k / E j))
    {f : ℤ[X]} (hf0 : f ≠ 0)
    (hroot : Polynomial.eval (E k / E j) (f.map (algebraMap ℤ ℝ)) = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, Real.pi / E j < t →
      C / t ^ (f.natDegree - 1) ≤ ‖psi α E t - psi α E 0‖ := by
  obtain ⟨A, hA, hliouv⟩ := Liouville.exists_pos_real_of_irrational_root hirr hf0 hroot
  set ρ : ℝ := E k / E j
  set K : ℝ := (1 / ‖α k‖ + |ρ| / ‖α j‖) / 4
  have hαj : 0 < ‖α j‖ := norm_pos_iff.mpr hj
  have hαk : 0 < ‖α k‖ := norm_pos_iff.mpr hk
  have hK : 0 < K := by
    simp only [K]
    positivity
  have hdeg : 1 ≤ f.natDegree := natDegree_pos_of_root hf0 hroot
  set C : ℝ := 1 / (A * K * (E j / Real.pi) ^ (f.natDegree - 1))
  have hpi : 0 < Real.pi := Real.pi_pos
  have hC : 0 < C := by
    simp only [C]
    positivity
  refine ⟨C, hC, fun t ht => ?_⟩
  have htpos : 0 < t := lt_trans (div_pos hpi hEj) ht
  have hu : 1 / 2 < E j * t / (2 * Real.pi) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    have := (div_lt_iff₀ hEj).mp ht
    linarith
  obtain ⟨hq1, hqle⟩ := round_pos_and_le_of_half_lt hu
  set qZ : ℤ := round (E j * t / (2 * Real.pi))
  set p : ℤ := round (E k * t / (2 * Real.pi))
  have hq_nonneg : 0 ≤ qZ := by omega
  set q : ℕ := qZ.toNat
  have hqZ : (q : ℤ) = qZ := Int.toNat_of_nonneg hq_nonneg
  have hqR : (q : ℝ) = (qZ : ℝ) := by exact_mod_cast hqZ
  have hq_nat : 1 ≤ q := by omega
  set b : ℕ := q - 1
  have hq_eq : (q : ℝ) = (b : ℝ) + 1 := by
    have : q = b + 1 := by omega
    exact_mod_cast this
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hliouv_qp := hliouv p b
  rw [← hq_eq] at hliouv_qp
  have habs_mul : (q : ℝ) * |ρ - (p : ℝ) / (q : ℝ)| = |(q : ℝ) * ρ - (p : ℝ)| := by
    calc (q : ℝ) * |ρ - (p : ℝ) / (q : ℝ)|
        = |(q : ℝ)| * |ρ - (p : ℝ) / (q : ℝ)| := by rw [abs_of_pos hq_pos]
      _ = |(q : ℝ) * (ρ - (p : ℝ) / (q : ℝ))| := (abs_mul _ _).symm
      _ = |(q : ℝ) * ρ - (p : ℝ)| := by
            congr 1
            field_simp [hq_pos.ne']
  have hpow_split : (q : ℝ) ^ f.natDegree = (q : ℝ) ^ (f.natDegree - 1) * (q : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel hdeg]
  have hstep1 : 1 ≤ (q : ℝ) ^ (f.natDegree - 1) * |(q : ℝ) * ρ - (p : ℝ)| * A := by
    calc (1 : ℝ) ≤ (q : ℝ) ^ f.natDegree * (|ρ - (p : ℝ) / (q : ℝ)| * A) := hliouv_qp
      _ = (q : ℝ) ^ (f.natDegree - 1) * ((q : ℝ) * |ρ - (p : ℝ) / (q : ℝ)|) * A := by
            rw [hpow_split]; ring
      _ = (q : ℝ) ^ (f.natDegree - 1) * |(q : ℝ) * ρ - (p : ℝ)| * A := by rw [habs_mul]
  have hq_le_t : (q : ℝ) ≤ (E j / Real.pi) * t := by
    have h2 : 2 * (E j * t / (2 * Real.pi)) = (E j / Real.pi) * t := by
      field_simp [hpi.ne']
    linarith [hqle, hqR]
  have hdef : |(q : ℝ) * ρ - (p : ℝ)| ≤ K * ‖psi α E t - psi α E 0‖ := by
    rw [hqR]
    exact phase_defect_le_of_psi_norm α E j k hj hk hEj t
  have hq_pow_le : (q : ℝ) ^ (f.natDegree - 1) ≤ ((E j / Real.pi) * t) ^ (f.natDegree - 1) :=
    pow_le_pow_left₀ hq_pos.le hq_le_t _
  have hstep2 : 1 ≤ ((E j / Real.pi) * t) ^ (f.natDegree - 1) * (K * ‖psi α E t - psi α E 0‖) * A := by
    have hmul1 : (q : ℝ) ^ (f.natDegree - 1) * |(q : ℝ) * ρ - (p : ℝ)| ≤
        ((E j / Real.pi) * t) ^ (f.natDegree - 1) * (K * ‖psi α E t - psi α E 0‖) :=
      mul_le_mul hq_pow_le hdef (abs_nonneg _) (by positivity)
    exact hstep1.trans (mul_le_mul_of_nonneg_right hmul1 hA.le)
  rw [mul_pow] at hstep2
  have hden : 0 < A * K * (E j / Real.pi) ^ (f.natDegree - 1) * t ^ (f.natDegree - 1) := by
    positivity
  have hrewrite : ((E j / Real.pi) ^ (f.natDegree - 1) * t ^ (f.natDegree - 1)) *
      (K * ‖psi α E t - psi α E 0‖) * A =
      ‖psi α E t - psi α E 0‖ *
        (A * K * (E j / Real.pi) ^ (f.natDegree - 1) * t ^ (f.natDegree - 1)) := by
    ring
  rw [hrewrite] at hstep2
  have hdiv : 1 / (A * K * (E j / Real.pi) ^ (f.natDegree - 1) * t ^ (f.natDegree - 1)) ≤
      ‖psi α E t - psi α E 0‖ := (div_le_iff₀ hden).mpr hstep2
  have hceq : C / t ^ (f.natDegree - 1) =
      1 / (A * K * (E j / Real.pi) ^ (f.natDegree - 1) * t ^ (f.natDegree - 1)) := by
    simp only [C]
    field_simp [hA.ne', hK.ne', hEj.ne', hpi.ne', htpos.ne']
  rwa [← hceq] at hdiv

theorem algebraic_recurrence_time_lower_bound (α : Fin D → ℂ) (E : Fin D → ℝ) (j k : Fin D)
    (hj : α j ≠ 0) (hk : α k ≠ 0) (hEj : 0 < E j) (hirr : Irrational (E k / E j))
    {f : ℤ[X]} (hf0 : f ≠ 0)
    (hroot : Polynomial.eval (E k / E j) (f.map (algebraMap ℤ ℝ)) = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ t : ℝ, Real.pi / E j < t →
      ‖psi α E t - psi α E 0‖ < ε → C / ε < t ^ (f.natDegree - 1) := by
  obtain ⟨C, hC, hbound⟩ :=
    algebraic_recurrence_norm_lower_bound α E j k hj hk hEj hirr hf0 hroot
  refine ⟨C, hC, fun ε hε t ht hclose => ?_⟩
  have htpos : 0 < t := lt_trans (div_pos Real.pi_pos hEj) ht
  have h1 : C / t ^ (f.natDegree - 1) < ε := lt_of_le_of_lt (hbound t ht) hclose
  rw [div_lt_iff₀ (by positivity)] at h1
  rw [div_lt_iff₀ hε]
  linarith

private theorem sqrt_two_diophantine_bound (q : ℕ) (hq : 1 ≤ q) (p : ℤ) :
    1 / (4 * (q : ℝ)) ≤ |(q : ℝ) * Real.sqrt 2 - (p : ℝ)| := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  by_cases hlt : |(q : ℝ) * Real.sqrt 2 - (p : ℝ)| < 1
  · have hne : (2 : ℤ) * (q : ℤ) ^ 2 - p ^ 2 ≠ 0 := by
      intro h0
      have hsq : ((p : ℝ) / (q : ℝ)) ^ 2 = 2 := by
        have h0R : (2 : ℝ) * (q : ℝ) ^ 2 - (p : ℝ) ^ 2 = 0 := by exact_mod_cast h0
        field_simp [hqpos.ne']
        linarith
      have hrat : (p : ℝ) / (q : ℝ) = Real.sqrt 2 ∨ (p : ℝ) / (q : ℝ) = -Real.sqrt 2 := by
        have : ((p : ℝ) / (q : ℝ) - Real.sqrt 2) * ((p : ℝ) / (q : ℝ) + Real.sqrt 2) = 0 := by
          have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          nlinarith
        rcases mul_eq_zero.mp this with h1 | h1
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h1)
      rcases hrat with h1 | h1
      · exact irrational_sqrt_two.ne_rat ((p : ℚ) / (q : ℚ)) (by push_cast; exact h1.symm)
      · exact irrational_sqrt_two.ne_rat ((-p : ℚ) / (q : ℚ)) (by push_cast; rw [neg_div]; linarith)
    have hint : (1 : ℤ) ≤ |2 * (q : ℤ) ^ 2 - p ^ 2| := Int.one_le_abs hne
    have hintR : (1 : ℝ) ≤ |2 * (q : ℝ) ^ 2 - (p : ℝ) ^ 2| := by exact_mod_cast hint
    have hfac : 2 * (q : ℝ) ^ 2 - (p : ℝ) ^ 2 =
        ((q : ℝ) * Real.sqrt 2 - (p : ℝ)) * ((q : ℝ) * Real.sqrt 2 + (p : ℝ)) := by
      have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    rw [hfac, abs_mul] at hintR
    have hsqrt2 : Real.sqrt 2 < 3 / 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have hsum : |(q : ℝ) * Real.sqrt 2 + (p : ℝ)| < 4 * (q : ℝ) := by
      have h1 : (q : ℝ) * Real.sqrt 2 + (p : ℝ) =
          2 * ((q : ℝ) * Real.sqrt 2) - ((q : ℝ) * Real.sqrt 2 - (p : ℝ)) := by ring
      rw [h1]
      have htri : |2 * ((q : ℝ) * Real.sqrt 2) - ((q : ℝ) * Real.sqrt 2 - (p : ℝ))| ≤
          |2 * ((q : ℝ) * Real.sqrt 2)| + |(q : ℝ) * Real.sqrt 2 - (p : ℝ)| := by
        calc |2 * ((q : ℝ) * Real.sqrt 2) - ((q : ℝ) * Real.sqrt 2 - (p : ℝ))|
            = |2 * ((q : ℝ) * Real.sqrt 2) + -((q : ℝ) * Real.sqrt 2 - (p : ℝ))| := by ring_nf
          _ ≤ |2 * ((q : ℝ) * Real.sqrt 2)| + |-((q : ℝ) * Real.sqrt 2 - (p : ℝ))| := abs_add_le _ _
          _ = |2 * ((q : ℝ) * Real.sqrt 2)| + |(q : ℝ) * Real.sqrt 2 - (p : ℝ)| := by rw [abs_neg]
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have hpos2 : 0 ≤ 2 * ((q : ℝ) * Real.sqrt 2) := by positivity
      rw [abs_of_nonneg hpos2] at htri
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg ((q : ℝ) * Real.sqrt 2 - (p : ℝ))]
  · have hge : 1 ≤ |(q : ℝ) * Real.sqrt 2 - (p : ℝ)| := not_lt.mp hlt
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hle1 : 1 / (4 * (q : ℝ)) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    exact hle1.trans hge

theorem sqrt_two_recurrence_explicit_lower_bound (t : ℝ) (ht : Real.pi < t) :
    Real.pi / ((1 + Real.sqrt 2) * t) ≤
      ‖psi ![(1 : ℂ), 1] ![(1 : ℝ), Real.sqrt 2] t -
        psi ![(1 : ℂ), 1] ![(1 : ℝ), Real.sqrt 2] 0‖ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have htpos : 0 < t := lt_trans hpi ht
  have hu : 1 / 2 < (1 : ℝ) * t / (2 * Real.pi) := by
    rw [one_mul, div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  obtain ⟨hq1, hqle⟩ := round_pos_and_le_of_half_lt hu
  set qZ : ℤ := round ((1 : ℝ) * t / (2 * Real.pi))
  set p : ℤ := round (Real.sqrt 2 * t / (2 * Real.pi))
  have hq_nonneg : 0 ≤ qZ := by omega
  set q : ℕ := qZ.toNat
  have hqZ : (q : ℤ) = qZ := Int.toNat_of_nonneg hq_nonneg
  have hqR : (q : ℝ) = (qZ : ℝ) := by exact_mod_cast hqZ
  have hq_nat : 1 ≤ q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hdioph := sqrt_two_diophantine_bound q hq_nat p
  have hdef := phase_defect_le_of_psi_norm ![(1 : ℂ), 1] ![(1 : ℝ), Real.sqrt 2] 0 1
    (by simp) (by simp) (by simp) t
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_one, div_one,
    abs_of_nonneg (Real.sqrt_nonneg 2)] at hdef
  have hdef' : |(q : ℝ) * Real.sqrt 2 - (p : ℝ)| ≤ ((1 + Real.sqrt 2) / 4) *
      ‖psi ![(1 : ℂ), 1] ![(1 : ℝ), Real.sqrt 2] t -
        psi ![(1 : ℂ), 1] ![(1 : ℝ), Real.sqrt 2] 0‖ := by
    rw [hqR]
    exact hdef
  have hq_le_t : (q : ℝ) ≤ t / Real.pi := by
    have h2 : 2 * ((1 : ℝ) * t / (2 * Real.pi)) = t / Real.pi := by
      field_simp [hpi.ne']
    linarith [hqle, hqR]
  have h1 : Real.pi / (4 * t) ≤ 1 / (4 * (q : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := (le_div_iff₀ hpi).mp hq_le_t
    linarith
  have h2 : Real.pi / (4 * t) ≤ ((1 + Real.sqrt 2) / 4) *
      ‖psi ![(1 : ℂ), 1] ![(1 : ℝ), Real.sqrt 2] t -
        psi ![(1 : ℂ), 1] ![(1 : ℝ), Real.sqrt 2] 0‖ :=
    h1.trans (hdioph.trans hdef')
  have hden : 0 < 1 + Real.sqrt 2 := by positivity
  rw [div_le_iff₀ (by positivity)]
  have h2' : Real.pi ≤ (1 + Real.sqrt 2) * t *
      ‖psi ![(1 : ℂ), 1] ![(1 : ℝ), Real.sqrt 2] t -
        psi ![(1 : ℂ), 1] ![(1 : ℝ), Real.sqrt 2] 0‖ := by
    have h4 : 0 < 4 * t := by positivity
    have hmul := (div_le_iff₀ h4).mp h2
    linarith
  linarith

theorem sqrt_two_recurrence_explicit_time_bound {ε : ℝ} (hε : 0 < ε) (t : ℝ) (ht : Real.pi < t)
    (hclose : ‖psi ![(1 : ℂ), 1] ![(1 : ℝ), Real.sqrt 2] t -
      psi ![(1 : ℂ), 1] ![(1 : ℝ), Real.sqrt 2] 0‖ < ε) :
    Real.pi / ((1 + Real.sqrt 2) * ε) < t := by
  have h1 := lt_of_le_of_lt (sqrt_two_recurrence_explicit_lower_bound t ht) hclose
  have htpos : 0 < t := lt_trans Real.pi_pos ht
  have hden : 0 < 1 + Real.sqrt 2 := by positivity
  rw [div_lt_iff₀ (by positivity)] at h1
  rw [div_lt_iff₀ (by positivity)]
  linarith

theorem liouville_breaks_polynomial_recurrence_lower_bound :
    Irrational ((![(1 : ℝ), liouvilleNumber 2] : Fin 2 → ℝ) 1 /
        (![(1 : ℝ), liouvilleNumber 2] : Fin 2 → ℝ) 0) ∧
    ∀ C : ℝ, 0 < C → ∀ N : ℕ, ∃ t : ℝ, Real.pi < t ∧
      ‖psi ![(1 : ℂ), 1] ![(1 : ℝ), liouvilleNumber 2] t -
        psi ![(1 : ℂ), 1] ![(1 : ℝ), liouvilleNumber 2] 0‖ < C / t ^ N := by
  have hL : Liouville (liouvilleNumber 2) := liouville_liouvilleNumber (by norm_num)
  refine ⟨by simpa using hL.irrational, fun C hC N => ?_⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : 0 < 2 * Real.pi := by positivity
  obtain ⟨K, hK⟩ := exists_nat_gt ((2 * Real.pi) ^ (N + 1) / C)
  obtain ⟨a, b, hb1, -, habs⟩ := hL (N + K + 2)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by
    have : (1 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
    linarith
  have hb2 : (2 : ℝ) ≤ (b : ℝ) := by
    have : (2 : ℤ) ≤ b := by omega
    exact_mod_cast this
  set t : ℝ := (b : ℝ) * (2 * Real.pi)
  have ht_gt : Real.pi < t := by
    simp only [t]
    nlinarith
  refine ⟨t, ht_gt, ?_⟩
  have h0 : ‖psi ![(1 : ℂ), 1] ![(1 : ℝ), liouvilleNumber 2] t 0 -
      psi ![(1 : ℂ), 1] ![(1 : ℝ), liouvilleNumber 2] 0 0‖ = 0 := by
    rw [psi_zero, norm_psi_sub_initial]
    simp only [Matrix.cons_val_zero, norm_one, one_mul, neg_mul]
    have hexp : Complex.exp ((↑(-t) : ℂ) * Complex.I) = 1 := by
      rw [phase_one_iff]
      exact ⟨-b, by simp [t]⟩
    rw [hexp, sub_self, norm_zero]
  have h1_le : ‖psi ![(1 : ℂ), 1] ![(1 : ℝ), liouvilleNumber 2] t 1 -
      psi ![(1 : ℂ), 1] ![(1 : ℝ), liouvilleNumber 2] 0 1‖ ≤
      2 * Real.pi * |(b : ℝ) * liouvilleNumber 2 - (a : ℝ)| := by
    rw [psi_zero, norm_psi_sub_initial]
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_one, one_mul]
    have hphase : -(liouvilleNumber 2) * t =
        ((-a : ℤ) : ℝ) * (2 * Real.pi) +
          (-(2 * Real.pi * ((b : ℝ) * liouvilleNumber 2 - (a : ℝ)))) := by
      simp only [t]
      push_cast
      ring
    have hexp : Complex.exp ((↑(-(liouvilleNumber 2) * t) : ℂ) * Complex.I) =
        Complex.exp (Complex.I *
          ↑(-(2 * Real.pi * ((b : ℝ) * liouvilleNumber 2 - (a : ℝ))))) := by
      rw [hphase]
      push_cast
      rw [show (((-a : ℂ) * (2 * ↑Real.pi) + -(2 * ↑Real.pi * ((b : ℂ) * ↑(liouvilleNumber 2) - (a : ℂ)))) * Complex.I) =
          ((-a : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) +
            Complex.I * ↑(-(2 * Real.pi * ((b : ℝ) * liouvilleNumber 2 - (a : ℝ)))) by
        push_cast; ring]
      rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
      push_cast
      rfl
    rw [hexp]
    calc ‖Complex.exp (Complex.I *
            ↑(-(2 * Real.pi * ((b : ℝ) * liouvilleNumber 2 - (a : ℝ))))) - 1‖
        ≤ ‖-(2 * Real.pi * ((b : ℝ) * liouvilleNumber 2 - (a : ℝ)))‖ :=
          Real.norm_exp_I_mul_ofReal_sub_one_le
      _ = 2 * Real.pi * |(b : ℝ) * liouvilleNumber 2 - (a : ℝ)| := by
          rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos h2pi]
  have habs_b : |(b : ℝ) * liouvilleNumber 2 - (a : ℝ)| < 1 / (b : ℝ) ^ (N + K + 1) := by
    have hmul : (b : ℝ) * |liouvilleNumber 2 - (a : ℝ) / (b : ℝ)| =
        |(b : ℝ) * liouvilleNumber 2 - (a : ℝ)| := by
      calc (b : ℝ) * |liouvilleNumber 2 - (a : ℝ) / (b : ℝ)|
          = |(b : ℝ)| * |liouvilleNumber 2 - (a : ℝ) / (b : ℝ)| := by rw [abs_of_pos hb_pos]
        _ = |(b : ℝ) * (liouvilleNumber 2 - (a : ℝ) / (b : ℝ))| := (abs_mul _ _).symm
        _ = |(b : ℝ) * liouvilleNumber 2 - (a : ℝ)| := by
              congr 1
              field_simp [hb_pos.ne']
    rw [← hmul]
    calc (b : ℝ) * |liouvilleNumber 2 - (a : ℝ) / (b : ℝ)|
        < (b : ℝ) * (1 / (b : ℝ) ^ (N + K + 2)) := mul_lt_mul_of_pos_left habs hb_pos
      _ = 1 / (b : ℝ) ^ (N + K + 1) := by
          rw [pow_succ]
          field_simp [hb_pos.ne']
  have hK_lt_b : (K : ℝ) < (b : ℝ) ^ (K + 1) := by
    have h2pow : (K : ℝ) < (2 : ℝ) ^ (K + 1) := by
      have : K < 2 ^ (K + 1) := lt_trans (Nat.lt_two_pow_self (n := K))
        (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self K))
      exact_mod_cast this
    exact lt_of_lt_of_le h2pow (pow_le_pow_left₀ (by norm_num) hb2 _)
  have hmain : 2 * Real.pi * (1 / (b : ℝ) ^ (N + K + 1)) < C / t ^ N := by
    have hpow : (b : ℝ) ^ (N + K + 1) = (b : ℝ) ^ N * (b : ℝ) ^ (K + 1) := by
      rw [← pow_add, Nat.add_assoc]
    have htN : t ^ N = (b : ℝ) ^ N * (2 * Real.pi) ^ N := by
      simp only [t, mul_pow]
    rw [hpow, htN]
    have hCK : (2 * Real.pi) ^ (N + 1) < C * (K : ℝ) := by
      have := (div_lt_iff₀ hC).mp hK
      linarith
    have hCb : (2 * Real.pi) ^ (N + 1) < C * (b : ℝ) ^ (K + 1) :=
      lt_trans hCK (mul_lt_mul_of_pos_left hK_lt_b hC)
    rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hpow2pi : 2 * Real.pi * ((b : ℝ) ^ N * (2 * Real.pi) ^ N) =
        (2 * Real.pi) ^ (N + 1) * (b : ℝ) ^ N := by
      rw [pow_succ]
      ring
    rw [hpow2pi]
    have : C * ((b : ℝ) ^ N * (b : ℝ) ^ (K + 1)) = (C * (b : ℝ) ^ (K + 1)) * (b : ℝ) ^ N := by ring
    rw [this]
    exact mul_lt_mul_of_pos_right hCb (by positivity)
  have hpos_rhs : 0 < C / t ^ N := by
    have : 0 < t := lt_trans hpi ht_gt
    positivity
  rw [pi_norm_lt_iff hpos_rhs]
  intro i
  fin_cases i
  · change ‖psi ![(1 : ℂ), 1] ![(1 : ℝ), liouvilleNumber 2] t 0 -
        psi ![(1 : ℂ), 1] ![(1 : ℝ), liouvilleNumber 2] 0 0‖ < C / t ^ N
    rw [h0]
    exact hpos_rhs
  · exact lt_of_le_of_lt h1_le (lt_trans (mul_lt_mul_of_pos_left habs_b h2pi) hmain)

end CyclicUniverse
end PhysProof

namespace PhysProof
assert_no_sorry CyclicUniverse.norm_exp_I_sub_one_ge_four_mul_dist_round
assert_no_sorry CyclicUniverse.phase_defect_le_of_psi_norm
assert_no_sorry CyclicUniverse.algebraic_recurrence_norm_lower_bound
assert_no_sorry CyclicUniverse.algebraic_recurrence_time_lower_bound
assert_no_sorry CyclicUniverse.sqrt_two_recurrence_explicit_lower_bound
assert_no_sorry CyclicUniverse.sqrt_two_recurrence_explicit_time_bound
assert_no_sorry CyclicUniverse.liouville_breaks_polynomial_recurrence_lower_bound

assert_pure_kernel CyclicUniverse.norm_exp_I_sub_one_ge_four_mul_dist_round
assert_pure_kernel CyclicUniverse.phase_defect_le_of_psi_norm
assert_pure_kernel CyclicUniverse.algebraic_recurrence_norm_lower_bound
assert_pure_kernel CyclicUniverse.algebraic_recurrence_time_lower_bound
assert_pure_kernel CyclicUniverse.sqrt_two_recurrence_explicit_lower_bound
assert_pure_kernel CyclicUniverse.sqrt_two_recurrence_explicit_time_bound
assert_pure_kernel CyclicUniverse.liouville_breaks_polynomial_recurrence_lower_bound
end PhysProof
