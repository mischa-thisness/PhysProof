import PhysProof.Physics.Cosmology.CyclicUniverse.AlgebraicRecurrence
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry
import TauCeti.NumberTheory.DiophantineApproximation.Roth.Theorem
import TauCeti.NumberTheory.Height.Rat

/-! Cyclic Universe — Roth theorem uniform recurrence lower bounds for algebraic spectra. -/

set_option linter.style.longLine false

namespace PhysProof
namespace CyclicUniverse

open Complex Real Polynomial Height

variable {D : ℕ}

private theorem round_pos_and_le_of_half_lt' {u : ℝ} (hu : 1 / 2 < u) :
    1 ≤ round u ∧ (round u : ℝ) ≤ 2 * u := by
  have habs : |u - (round u : ℝ)| ≤ 1 / 2 := abs_sub_round u
  have h1 : u - (round u : ℝ) ≤ 1 / 2 := (abs_le.mp habs).2
  have h2 : -(1 / 2) ≤ u - (round u : ℝ) := (abs_le.mp habs).1
  have hpos : (0 : ℝ) < (round u : ℝ) := by linarith
  have hZpos : (0 : ℤ) < round u := by exact_mod_cast hpos
  exact ⟨by omega, by linarith⟩

theorem roth_int_linear_form_lower_bound {ρ : ℝ} (hAlg : IsAlgebraic ℚ ρ)
    (hirr : Irrational ρ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, 1 ≤ q → ∀ p : ℤ,
      c * (q : ℝ) ^ (-(1 + δ)) ≤ |(q : ℝ) * ρ - (p : ℝ)| := by
  set κ : ℝ := 2 + δ
  have hκ : 2 < κ := by simp only [κ]; linarith
  obtain ⟨c₀, hc₀, hroth⟩ := hAlg.exists_pos_mul_mulHeight₁_rpow_neg_le_abs_sub hκ
  set B : ℝ := |ρ| + 1
  have hB1 : 1 ≤ B := by simp only [B]; linarith [abs_nonneg ρ]
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  set c : ℝ := min (c₀ * B ^ (-κ)) 1
  have hc : 0 < c := lt_min (mul_pos hc₀ (Real.rpow_pos_of_pos hBpos _)) zero_lt_one
  refine ⟨c, hc, fun q hq p => ?_⟩
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le zero_lt_one hq_ge1
  have hqZ_ne : (q : ℤ) ≠ 0 := by omega
  by_cases hlt : |(q : ℝ) * ρ - (p : ℝ)| < 1
  · set ξ : ℚ := (p : ℚ) / ((q : ℤ) : ℚ)
    have hξR : (ξ : ℝ) = (p : ℝ) / (q : ℝ) := by
      simp only [ξ]
      push_cast
      rfl
    have hξ_ne : (ξ : ℝ) ≠ ρ := (hirr.ne_rat ξ).symm
    have hp_le : |(p : ℝ)| ≤ B * (q : ℝ) := by
      have h1 : -(1 : ℝ) < (q : ℝ) * ρ - (p : ℝ) := (abs_lt.mp hlt).1
      have h2 : (q : ℝ) * ρ - (p : ℝ) < 1 := (abs_lt.mp hlt).2
      have hqρ : |(q : ℝ) * ρ| = (q : ℝ) * |ρ| := by
        rw [abs_mul, abs_of_pos hq_pos]
      have hqρ_lo : -((q : ℝ) * |ρ|) ≤ (q : ℝ) * ρ := by
        rw [← hqρ]
        exact neg_abs_le _
      have hqρ_hi : (q : ℝ) * ρ ≤ (q : ℝ) * |ρ| := by
        rw [← hqρ]
        exact le_abs_self _
      rw [abs_le]
      constructor <;> simp only [B] <;> nlinarith
    have hq_le : |((q : ℤ) : ℝ)| ≤ B * (q : ℝ) := by
      have : |((q : ℤ) : ℝ)| = (q : ℝ) := by
        rw [Int.cast_natCast, abs_of_pos hq_pos]
      rw [this]
      nlinarith
    have hH_le : mulHeight₁ ξ ≤ B * (q : ℝ) :=
      (Rat.mulHeight₁_intCast_div_le p hqZ_ne).trans (max_le hp_le hq_le)
    have hH_pos : 0 < mulHeight₁ ξ := lt_of_lt_of_le zero_lt_one (one_le_mulHeight₁ ξ)
    have hH_rpow : (B * (q : ℝ)) ^ (-κ) ≤ mulHeight₁ ξ ^ (-κ) :=
      Real.rpow_le_rpow_of_nonpos hH_pos hH_le (by simp only [κ]; linarith)
    have hmul_rpow : (B * (q : ℝ)) ^ (-κ) = B ^ (-κ) * (q : ℝ) ^ (-κ) :=
      Real.mul_rpow hBpos.le hq_pos.le
    have hq_rpow : (q : ℝ) * (q : ℝ) ^ (-κ) = (q : ℝ) ^ (-(1 + δ)) := by
      calc (q : ℝ) * (q : ℝ) ^ (-κ)
          = (q : ℝ) ^ (1 : ℝ) * (q : ℝ) ^ (-κ) := by rw [Real.rpow_one]
        _ = (q : ℝ) ^ ((1 : ℝ) + (-κ)) := (Real.rpow_add hq_pos _ _).symm
        _ = (q : ℝ) ^ (-(1 + δ)) := by
              congr 1
              simp only [κ]
              ring
    have habs_mul : (q : ℝ) * |(ξ : ℝ) - ρ| = |(q : ℝ) * ρ - (p : ℝ)| := by
      rw [hξR]
      calc (q : ℝ) * |(p : ℝ) / (q : ℝ) - ρ|
          = |(q : ℝ)| * |(p : ℝ) / (q : ℝ) - ρ| := by rw [abs_of_pos hq_pos]
        _ = |(q : ℝ) * ((p : ℝ) / (q : ℝ) - ρ)| := (abs_mul _ _).symm
        _ = |(p : ℝ) - (q : ℝ) * ρ| := by
              congr 1
              field_simp [hq_pos.ne']
        _ = |(q : ℝ) * ρ - (p : ℝ)| := abs_sub_comm _ _
    have hstep := mul_le_mul_of_nonneg_left (hroth ξ hξ_ne) hq_pos.le
    rw [habs_mul] at hstep
    have hlower : (c₀ * B ^ (-κ)) * (q : ℝ) ^ (-(1 + δ)) ≤
        (q : ℝ) * (c₀ * mulHeight₁ ξ ^ (-κ)) := by
      calc (c₀ * B ^ (-κ)) * (q : ℝ) ^ (-(1 + δ))
          = (c₀ * B ^ (-κ)) * ((q : ℝ) * (q : ℝ) ^ (-κ)) := by rw [hq_rpow]
        _ = (q : ℝ) * (c₀ * (B ^ (-κ) * (q : ℝ) ^ (-κ))) := by ring
        _ = (q : ℝ) * (c₀ * (B * (q : ℝ)) ^ (-κ)) := by rw [← hmul_rpow]
        _ ≤ (q : ℝ) * (c₀ * mulHeight₁ ξ ^ (-κ)) := by
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH_rpow hc₀.le) hq_pos.le
    have hc_le : c * (q : ℝ) ^ (-(1 + δ)) ≤ (c₀ * B ^ (-κ)) * (q : ℝ) ^ (-(1 + δ)) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hq_pos.le _)
    exact hc_le.trans (hlower.trans hstep)
  · have hge1 : 1 ≤ |(q : ℝ) * ρ - (p : ℝ)| := le_of_not_gt hlt
    have hrpow_le : (q : ℝ) ^ (-(1 + δ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hq_ge1 (by linarith)
    have hprod_le : c * (q : ℝ) ^ (-(1 + δ)) ≤ 1 := by
      calc c * (q : ℝ) ^ (-(1 + δ))
          ≤ 1 * (q : ℝ) ^ (-(1 + δ)) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hq_pos.le _)
        _ = (q : ℝ) ^ (-(1 + δ)) := one_mul _
        _ ≤ 1 := hrpow_le
    exact hprod_le.trans hge1

theorem roth_recurrence_norm_lower_bound (α : Fin D → ℂ) (E : Fin D → ℝ) (j k : Fin D)
    (hj : α j ≠ 0) (hk : α k ≠ 0) (hEj : 0 < E j)
    (hAlg : IsAlgebraic ℚ (E k / E j)) (hirr : Irrational (E k / E j))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, Real.pi / E j < t →
      C * t ^ (-(1 + δ)) ≤ ‖psi α E t - psi α E 0‖ := by
  obtain ⟨c, hc, hdioph⟩ := roth_int_linear_form_lower_bound hAlg hirr hδ
  set ρ : ℝ := E k / E j
  set K : ℝ := (1 / ‖α k‖ + |ρ| / ‖α j‖) / 4
  have hαj : 0 < ‖α j‖ := norm_pos_iff.mpr hj
  have hαk : 0 < ‖α k‖ := norm_pos_iff.mpr hk
  have hK : 0 < K := by
    simp only [K]
    positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have hscale : 0 < E j / Real.pi := div_pos hEj hpi
  set C : ℝ := (c / K) * (E j / Real.pi) ^ (-(1 + δ))
  have hC : 0 < C := mul_pos (div_pos hc hK) (Real.rpow_pos_of_pos hscale _)
  refine ⟨C, hC, fun t ht => ?_⟩
  have htpos : 0 < t := lt_trans (div_pos hpi hEj) ht
  have hu : 1 / 2 < E j * t / (2 * Real.pi) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    have := (div_lt_iff₀ hEj).mp ht
    linarith
  obtain ⟨hq1, hqle⟩ := round_pos_and_le_of_half_lt' hu
  set qZ : ℤ := round (E j * t / (2 * Real.pi))
  set p : ℤ := round (E k * t / (2 * Real.pi))
  have hq_nonneg : 0 ≤ qZ := by omega
  set q : ℕ := qZ.toNat
  have hqZ : (q : ℤ) = qZ := Int.toNat_of_nonneg hq_nonneg
  have hqR : (q : ℝ) = (qZ : ℝ) := by exact_mod_cast hqZ
  have hq_nat : 1 ≤ q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq_le_t : (q : ℝ) ≤ (E j / Real.pi) * t := by
    have h2 : 2 * (E j * t / (2 * Real.pi)) = (E j / Real.pi) * t := by
      field_simp [hpi.ne']
    linarith [hqle, hqR]
  have hrpow_le : ((E j / Real.pi) * t) ^ (-(1 + δ)) ≤ (q : ℝ) ^ (-(1 + δ)) :=
    Real.rpow_le_rpow_of_nonpos hq_pos hq_le_t (by linarith)
  have hmul_rpow : ((E j / Real.pi) * t) ^ (-(1 + δ)) =
      (E j / Real.pi) ^ (-(1 + δ)) * t ^ (-(1 + δ)) :=
    Real.mul_rpow hscale.le htpos.le
  have hdef : |(q : ℝ) * ρ - (p : ℝ)| ≤ K * ‖psi α E t - psi α E 0‖ := by
    rw [hqR]
    exact phase_defect_le_of_psi_norm α E j k hj hk hEj t
  have hstep : c * ((E j / Real.pi) ^ (-(1 + δ)) * t ^ (-(1 + δ))) ≤
      K * ‖psi α E t - psi α E 0‖ := by
    calc c * ((E j / Real.pi) ^ (-(1 + δ)) * t ^ (-(1 + δ)))
        = c * ((E j / Real.pi) * t) ^ (-(1 + δ)) := by rw [← hmul_rpow]
      _ ≤ c * (q : ℝ) ^ (-(1 + δ)) := mul_le_mul_of_nonneg_left hrpow_le hc.le
      _ ≤ |(q : ℝ) * ρ - (p : ℝ)| := hdioph q hq_nat p
      _ ≤ K * ‖psi α E t - psi α E 0‖ := hdef
  have hdiv : c * ((E j / Real.pi) ^ (-(1 + δ)) * t ^ (-(1 + δ))) / K ≤
      ‖psi α E t - psi α E 0‖ := by
    rw [div_le_iff₀ hK]
    linarith
  have hceq : C * t ^ (-(1 + δ)) =
      c * ((E j / Real.pi) ^ (-(1 + δ)) * t ^ (-(1 + δ))) / K := by
    simp only [C]
    ring
  rwa [← hceq] at hdiv

theorem roth_recurrence_time_lower_bound (α : Fin D → ℂ) (E : Fin D → ℝ) (j k : Fin D)
    (hj : α j ≠ 0) (hk : α k ≠ 0) (hEj : 0 < E j)
    (hAlg : IsAlgebraic ℚ (E k / E j)) (hirr : Irrational (E k / E j))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ t : ℝ, Real.pi / E j < t →
      ‖psi α E t - psi α E 0‖ < ε → C / ε < t ^ (1 + δ) := by
  obtain ⟨C, hC, hbound⟩ :=
    roth_recurrence_norm_lower_bound α E j k hj hk hEj hAlg hirr δ hδ
  refine ⟨C, hC, fun ε hε t ht hclose => ?_⟩
  have htpos : 0 < t := lt_trans (div_pos Real.pi_pos hEj) ht
  have h1 : C * t ^ (-(1 + δ)) < ε := lt_of_le_of_lt (hbound t ht) hclose
  rw [Real.rpow_neg htpos.le, ← div_eq_mul_inv] at h1
  have hpow : 0 < t ^ (1 + δ) := Real.rpow_pos_of_pos htpos _
  rw [div_lt_iff₀ hpow] at h1
  rw [div_lt_iff₀ hε]
  linarith

theorem algebraic_energy_ratio_irrationalityExponent_eq_two (E : Fin D → ℝ) (j k : Fin D)
    (hAlg : IsAlgebraic ℚ (E k / E j)) (hirr : Irrational (E k / E j)) :
    TauCeti.irrationalityExponent (E k / E j) = 2 :=
  hAlg.irrationalityExponent_eq_two hirr

private theorem cbrt_two_cube : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem isAlgebraic_cbrt_two : IsAlgebraic ℚ ((2 : ℝ) ^ ((1 : ℝ) / 3)) := by
  refine ⟨Polynomial.X ^ 3 - Polynomial.C 2, ?_, ?_⟩
  · intro h0
    have hev := congrArg (Polynomial.eval (0 : ℚ)) h0
    simp at hev
  · simp only [map_sub, map_pow, Polynomial.aeval_X, map_ofNat]
    rw [cbrt_two_cube]
    norm_num

private theorem irrational_cbrt_two : Irrational ((2 : ℝ) ^ ((1 : ℝ) / 3)) := by
  rintro ⟨q, hq⟩
  have hqR : (q : ℝ) ^ 3 = 2 := by
    rw [hq]
    exact cbrt_two_cube
  have hqQ : q ^ 3 = 2 := by
    exact_mod_cast hqR
  have hden_ne : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have hnum_eq : (q.num : ℚ) ^ 3 = 2 * (q.den : ℚ) ^ 3 := by
    have hnd : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
    have hpow : ((q.num : ℚ) / (q.den : ℚ)) ^ 3 = 2 := by rw [hnd, hqQ]
    rw [div_pow, div_eq_iff (pow_ne_zero 3 hden_ne)] at hpow
    exact hpow
  have hnumZ : q.num ^ 3 = 2 * (q.den : ℤ) ^ 3 := by exact_mod_cast hnum_eq
  have hnat : q.num.natAbs ^ 3 = 2 * q.den ^ 3 := by
    have h1 := congrArg Int.natAbs hnumZ
    simpa [Int.natAbs_pow, Int.natAbs_mul] using h1
  have h2a : 2 ∣ q.num.natAbs :=
    Nat.prime_two.dvd_of_dvd_pow ⟨q.den ^ 3, hnat⟩
  obtain ⟨k, hk⟩ := h2a
  have h2b3 : 2 ∣ q.den ^ 3 := by
    refine ⟨2 * k ^ 3, ?_⟩
    rw [hk] at hnat
    linarith
  have h2b : 2 ∣ q.den := Nat.prime_two.dvd_of_dvd_pow h2b3
  have hgcd : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd ⟨k, hk⟩ h2b
  rw [q.reduced] at hgcd
  omega

theorem cbrt_two_recurrence_roth_lower_bound (α : Fin 2 → ℂ)
    (h0 : α 0 ≠ 0) (h1 : α 1 ≠ 0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, Real.pi < t →
      C * t ^ (-(1 + δ)) ≤
        ‖psi α ![(1 : ℝ), (2 : ℝ) ^ ((1 : ℝ) / 3)] t -
          psi α ![(1 : ℝ), (2 : ℝ) ^ ((1 : ℝ) / 3)] 0‖ := by
  have hratio : (![(1 : ℝ), (2 : ℝ) ^ ((1 : ℝ) / 3)] : Fin 2 → ℝ) 1 /
      (![(1 : ℝ), (2 : ℝ) ^ ((1 : ℝ) / 3)] : Fin 2 → ℝ) 0 = (2 : ℝ) ^ ((1 : ℝ) / 3) := by
    simp
  have hAlg : IsAlgebraic ℚ ((![(1 : ℝ), (2 : ℝ) ^ ((1 : ℝ) / 3)] : Fin 2 → ℝ) 1 /
      (![(1 : ℝ), (2 : ℝ) ^ ((1 : ℝ) / 3)] : Fin 2 → ℝ) 0) := by
    rw [hratio]
    exact isAlgebraic_cbrt_two
  have hirr : Irrational ((![(1 : ℝ), (2 : ℝ) ^ ((1 : ℝ) / 3)] : Fin 2 → ℝ) 1 /
      (![(1 : ℝ), (2 : ℝ) ^ ((1 : ℝ) / 3)] : Fin 2 → ℝ) 0) := by
    rw [hratio]
    exact irrational_cbrt_two
  obtain ⟨C, hC, hb⟩ := roth_recurrence_norm_lower_bound α ![(1 : ℝ), (2 : ℝ) ^ ((1 : ℝ) / 3)]
    0 1 h0 h1 (by simp) hAlg hirr δ hδ
  refine ⟨C, hC, fun t ht => hb t ?_⟩
  simpa using ht

assert_no_sorry roth_int_linear_form_lower_bound
assert_no_sorry roth_recurrence_norm_lower_bound
assert_no_sorry roth_recurrence_time_lower_bound
assert_no_sorry algebraic_energy_ratio_irrationalityExponent_eq_two
assert_no_sorry cbrt_two_recurrence_roth_lower_bound

assert_pure_kernel roth_int_linear_form_lower_bound
assert_pure_kernel roth_recurrence_norm_lower_bound
assert_pure_kernel roth_recurrence_time_lower_bound
assert_pure_kernel algebraic_energy_ratio_irrationalityExponent_eq_two
assert_pure_kernel cbrt_two_recurrence_roth_lower_bound

end CyclicUniverse
end PhysProof
