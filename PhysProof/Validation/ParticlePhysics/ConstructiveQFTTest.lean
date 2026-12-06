import PhysProof.Physics.QFT.TwoDimensional.YangMills2D
import PhysProof.Physics.QFT.Constructive.RenormalizationGroup
import PhysProof.Physics.QFT.Constructive.ClusterExpansion
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! Constructive QFT Validation — Compile-time validation of constructive QFT pipeline against known values from Eriksson's Master Map audit (viXra:2602.0117v2). -/

set_option linter.style.longLine false
noncomputable section

open PhysProof.TwoDimensional PhysProof.Constructive PhysProof.ClusterExpansion

example : betaCoefficient_SUN 2 = 22 / (48 * Real.pi ^ 2) := by
  unfold betaCoefficient_SUN; ring

example : betaCoefficient_SUN 3 = 33 / (48 * Real.pi ^ 2) := by
  unfold betaCoefficient_SUN; ring

example : betaCoefficient_SUN 5 = 55 / (48 * Real.pi ^ 2) := by
  unfold betaCoefficient_SUN; ring

example : betaCoefficient_SUN 1 = 11 / (48 * Real.pi ^ 2) := by
  unfold betaCoefficient_SUN; ring

example : 0 < betaCoefficient_SUN 2 := betaCoefficient_SUN_pos 2 (by norm_num)
example : 0 < betaCoefficient_SUN 3 := betaCoefficient_SUN_pos 3 (by norm_num)
example : 0 < betaCoefficient_SUN 5 := betaCoefficient_SUN_pos 5 (by norm_num)

example : betaCoefficient_SUN 2 < betaCoefficient_SUN 3 := by
  unfold betaCoefficient_SUN
  apply div_lt_div_of_pos_right _ (by positivity)
  norm_num

theorem betaCoefficient_SU2_in_band :
    (4643 / 100000 : ℝ) < betaCoefficient_SUN 2 ∧
      betaCoefficient_SUN 2 < 4645 / 100000 := by
  have h2 : betaCoefficient_SUN 2 = 22 / (48 * Real.pi ^ 2) := by
    unfold betaCoefficient_SUN; ring
  have hpos : (0 : ℝ) < 48 * Real.pi ^ 2 := by positivity
  constructor
  · rw [h2, lt_div_iff₀ hpos]
    nlinarith [Real.pi_lt_d4, Real.pi_gt_three]
  · rw [h2, div_lt_iff₀ hpos]
    nlinarith [Real.pi_gt_d4, Real.pi_gt_three]

theorem beta_su2_matches_derived :
    ((4643 / 100000 : ℝ) < betaCoefficient_SUN 2 ∧
      betaCoefficient_SUN 2 < 4645 / 100000) ∧
      0 < betaCoefficient_SUN 2 :=
  ⟨betaCoefficient_SU2_in_band, betaCoefficient_SUN_pos 2 (by norm_num)⟩

example (g : ℝ) : massGap_2D_SU2 g = g ^ 2 := rfl

example (g : ℝ) : massGap_2D_SUN g 2 = massGap_2D_SU2 g :=
  massGap_2D_SU2_eq g

example (g : ℝ) : massGap_2D_SUN g 3 = 3 * g ^ 2 / 2 :=
  massGap_2D_SU3 g

example : massGap_2D_SUN 1 2 = 1 := by unfold massGap_2D_SUN; norm_num

example : massGap_2D_SUN 2 2 = 4 := by unfold massGap_2D_SUN; norm_num

example : massGap_2D_SUN 1 3 = 3 / 2 := by unfold massGap_2D_SUN; norm_num

example : massGap_2D_SUN 2 3 = 6 := by unfold massGap_2D_SUN; norm_num

theorem massGap_2D_SU2_g1_exact : massGap_2D_SUN 1 2 = 1 := by
  unfold massGap_2D_SUN; norm_num

theorem massGap_2D_SU3_g1_exact : massGap_2D_SUN 1 3 = 3 / 2 := by
  unfold massGap_2D_SUN; norm_num

theorem mass_gap_2d_su2_g1_lock :
    massGap_2D_SUN 1 2 = 1 ∧ 0 < massGap_2D_SUN 1 2 :=
  ⟨massGap_2D_SU2_g1_exact, massGap_2D_SUN_pos (by norm_num) (by norm_num)⟩

theorem mass_gap_2d_su3_g1_lock :
    massGap_2D_SUN 1 3 = 3 / 2 ∧ 0 < massGap_2D_SUN 1 3 :=
  ⟨massGap_2D_SU3_g1_exact, massGap_2D_SUN_pos (by norm_num) (by norm_num)⟩

example : quadraticCasimir_SU2 0 = 0 := by simp [quadraticCasimir_SU2]
example : quadraticCasimir_SU2 1 = 2 := by simp [quadraticCasimir_SU2]; ring
example : quadraticCasimir_SU2 2 = 6 := by simp [quadraticCasimir_SU2]; ring
example : quadraticCasimir_SU2 3 = 12 := by simp [quadraticCasimir_SU2]; ring

example : quadraticCasimir_SU2 1 - quadraticCasimir_SU2 0 = 2 :=
  casimir_gap_SU2

example (g : ℝ) : transferMatrixEigenvalue_SU2 g 0 = 1 := by simp

example (g : ℝ) : transferMatrixEigenvalue_SU2 g 1 = Real.exp (-(g ^ 2)) :=
  transferMatrixEigenvalue_SU2_adjoint g

example (g : ℝ) :
    -Real.log (transferMatrixEigenvalue_SU2 g 1 / transferMatrixEigenvalue_SU2 g 0)
    = massGap_2D_SU2 g :=
  transferMatrix_gap_eq_massGap g

example : 0 < massGap_2D_SUN 1 2 := massGap_2D_SUN_pos (by norm_num) (by norm_num)
example : 0 < massGap_2D_SUN 1 3 := massGap_2D_SUN_pos (by norm_num) (by norm_num)

example : massGap_2D_SUN 1 2 < massGap_2D_SUN 1 3 :=
  massGap_2D_SUN_linear_in_N 1 2 3 (by norm_num) (by norm_num)

example (g : ℝ) (N : ℕ) : massGap_2D_SUN g N = g ^ 2 * N / 2 := rfl

def bakryEmeryCurvature_SUN (N : ℕ) : ℝ := (N : ℝ) / 4

theorem bakryEmeryCurvature_SU2 : bakryEmeryCurvature_SUN 2 = 1 / 2 := by
  unfold bakryEmeryCurvature_SUN; norm_num

theorem bakryEmeryCurvature_SU3 : bakryEmeryCurvature_SUN 3 = 3 / 4 := by
  unfold bakryEmeryCurvature_SUN; norm_num

theorem bakryEmeryCurvature_SUN_pos {N : ℕ} (hN : 0 < N) :
    0 < bakryEmeryCurvature_SUN N := by
  unfold bakryEmeryCurvature_SUN
  positivity

example : bakryEmeryCurvature_SUN 2 = 1 / 2 := bakryEmeryCurvature_SU2
example : bakryEmeryCurvature_SUN 3 = 3 / 4 := bakryEmeryCurvature_SU3
example : 0 < bakryEmeryCurvature_SUN 2 := bakryEmeryCurvature_SUN_pos (by norm_num)
example : 0 < bakryEmeryCurvature_SUN 3 := bakryEmeryCurvature_SUN_pos (by norm_num)

def killingFormCoefficient_SUN (N : ℕ) : ℝ := 2 * (N : ℝ)

example : killingFormCoefficient_SUN 2 = 4 := by
  unfold killingFormCoefficient_SUN; norm_num

example : killingFormCoefficient_SUN 3 = 6 := by
  unfold killingFormCoefficient_SUN; norm_num

example : killingFormCoefficient_SUN 5 = 10 := by
  unfold killingFormCoefficient_SUN; norm_num

def fourthHaarMoment_SUN (_N : ℕ) : ℕ := 2

theorem fourthHaarMoment_pos (N : ℕ) (_hN : 0 < N) :
    0 < fourthHaarMoment_SUN N := by
  unfold fourthHaarMoment_SUN; norm_num

example : fourthHaarMoment_SUN 2 = 2 := rfl
example : fourthHaarMoment_SUN 3 = 2 := rfl
example : fourthHaarMoment_SUN 5 = 2 := rfl

example : 0 < fourthHaarMoment_SUN 2 := fourthHaarMoment_pos 2 (by norm_num)
example : 0 < fourthHaarMoment_SUN 3 := fourthHaarMoment_pos 3 (by norm_num)

example (κ C : ℝ) : kpMargin κ C = κ - Real.log C := rfl

example {κ C : ℝ} (hC : 0 < C) (h : Real.log C < κ) :
    0 < kpMargin κ C :=
  kpMargin_pos hC h

example {κ C ε : ℝ} (hε : 0 < ε) (hC : 0 < C) (h : Real.log C + ε < κ) :
    0 < kpMargin (κ - ε) C :=
  kpMargin_resilient hε hC h

example (κ C ε : ℝ) : kpMargin (κ - ε) C = kpMargin κ C - ε :=
  kpMargin_sub

example : 0 < kpMargin 2 4 := by
  apply kpMargin_pos (by norm_num : (0 : ℝ) < 4)
  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
  have hlog2 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_one_gt_two
  push_cast
  linarith

example (vol : ℝ) : linkDecayProduct 4 vol 0 = 4 * vol ^ (4 : ℝ) :=
  linkDecayProduct_independent_of_k 4 vol 0

example (vol : ℝ) : linkDecayProduct 4 vol 1 = 4 * vol ^ (4 : ℝ) :=
  linkDecayProduct_independent_of_k 4 vol 1

example (vol : ℝ) : linkDecayProduct 4 vol 10 = 4 * vol ^ (4 : ℝ) :=
  linkDecayProduct_independent_of_k 4 vol 10

example (vol : ℝ) : linkDecayProduct 4 vol 100 = 4 * vol ^ (4 : ℝ) :=
  linkDecayProduct_independent_of_k 4 vol 100

example (vol : ℝ) : linkDecayProduct 3 vol 5 = 4 * vol ^ (3 : ℝ) :=
  linkDecayProduct_independent_of_k 3 vol 5

example (vol : ℝ) (k : ℕ) :
    linkDecayProduct 4 vol k = linkDecayProduct 4 vol 0 := by
  rw [linkDecayProduct_independent_of_k, linkDecayProduct_independent_of_k]

example (N : ℕ) (hN : 2 ≤ N) (g : ℝ) (hg : 0 < g) :
    0 < betaCoefficient_SUN N ∧ 0 < massGap_2D_SUN g N :=
  ⟨betaCoefficient_SUN_pos N (by omega),
   massGap_2D_SUN_pos hg (by omega)⟩

example (N : ℕ) :
    bakryEmeryCurvature_SUN N = killingFormCoefficient_SUN N / 8 := by
  unfold bakryEmeryCurvature_SUN killingFormCoefficient_SUN; ring

example (g : ℝ) (N : ℕ) :
    massGap_2D_SUN g N = g ^ 2 * killingFormCoefficient_SUN N / 4 := by
  unfold massGap_2D_SUN killingFormCoefficient_SUN; ring

theorem cqft_val_mass_gap_2d_matches_derived :
    (massGap_2D_SUN 1 2 = 1 ∧ 0 < massGap_2D_SUN 1 2) ∧
    (massGap_2D_SUN 1 3 = 3 / 2 ∧ 0 < massGap_2D_SUN 1 3) ∧
    (∀ g : ℝ,
      -Real.log (transferMatrixEigenvalue_SU2 g 1 / transferMatrixEigenvalue_SU2 g 0) =
        massGap_2D_SU2 g) :=
  ⟨mass_gap_2d_su2_g1_lock,
   mass_gap_2d_su3_g1_lock,
   transferMatrix_gap_eq_massGap⟩

assert_pure_kernel cqft_val_mass_gap_2d_matches_derived

theorem cqft_val_curvature_and_rg_scaling_matches_derived :
    (∀ N : ℕ, bakryEmeryCurvature_SUN N = killingFormCoefficient_SUN N / 8) ∧
    (∀ (g : ℝ) (N : ℕ), massGap_2D_SUN g N = g ^ 2 * killingFormCoefficient_SUN N / 4) ∧
    (∀ (vol : ℝ) (k : ℕ), linkDecayProduct 4 vol k = 4 * vol ^ (4 : ℝ)) ∧
    0 < kpMargin 2 4 := by
  refine ⟨?_, ?_, linkDecayProduct_independent_of_k 4, ?_⟩
  · intro N
    unfold bakryEmeryCurvature_SUN killingFormCoefficient_SUN
    ring
  · intro g N
    unfold massGap_2D_SUN killingFormCoefficient_SUN
    ring
  · apply kpMargin_pos (by norm_num : (0 : ℝ) < 4)
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    have hlog2 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_one_gt_two
    push_cast
    linarith

assert_pure_kernel beta_su2_matches_derived
assert_pure_kernel cqft_val_curvature_and_rg_scaling_matches_derived

theorem cqft_val_beta_su3_and_ratio_matches_derived :
    (∀ N : ℕ, betaCoefficient_SUN N = (N : ℝ) * betaCoefficient_SUN 1) ∧
    betaCoefficient_SUN 3 = (3 / 2 : ℝ) * betaCoefficient_SUN 2 ∧
    (13929 / 200000 : ℝ) < betaCoefficient_SUN 3 ∧
    betaCoefficient_SUN 3 < 13935 / 200000 := by
  have h32 : betaCoefficient_SUN 3 = (3 / 2 : ℝ) * betaCoefficient_SUN 2 := by
    unfold betaCoefficient_SUN
    push_cast
    ring
  refine ⟨?_, h32,
          by linarith [betaCoefficient_SU2_in_band.1, h32],
          by linarith [betaCoefficient_SU2_in_band.2, h32]⟩
  intro N
  unfold betaCoefficient_SUN
  push_cast
  ring

theorem cqft_val_casimir_haar_and_kp_matches_derived :
    (quadraticCasimir_SU2 0 = 0 ∧ quadraticCasimir_SU2 1 = 2 ∧
     quadraticCasimir_SU2 2 = 6 ∧
     quadraticCasimir_SU2 1 - quadraticCasimir_SU2 0 = 2) ∧
    (bakryEmeryCurvature_SUN 2 = 1 / 2 ∧ bakryEmeryCurvature_SUN 3 = 3 / 4) ∧
    (∀ N : ℕ, fourthHaarMoment_SUN N = 2) ∧
    (∀ κ C ε : ℝ, kpMargin (κ - ε) C = kpMargin κ C - ε) :=
  ⟨⟨by simp [quadraticCasimir_SU2],
    by simp [quadraticCasimir_SU2]; ring,
    by simp [quadraticCasimir_SU2]; ring,
    casimir_gap_SU2⟩,
   ⟨bakryEmeryCurvature_SU2, bakryEmeryCurvature_SU3⟩,
   fun _ => rfl,
   fun _ _ _ => kpMargin_sub⟩

theorem cqft_val_mass_gap_coupling_scaling_matches_derived :
    (∀ (g : ℝ) (N : ℕ), massGap_2D_SUN g N = g ^ 2 * massGap_2D_SUN 1 N) ∧
    (∀ g : ℝ, massGap_2D_SUN g 3 = (3 / 2 : ℝ) * massGap_2D_SUN g 2) ∧
    massGap_2D_SUN 2 2 = 4 ∧
    massGap_2D_SUN 2 3 = 6 ∧
    transferMatrixEigenvalue_SU2 1 0 = 1 ∧
    transferMatrixEigenvalue_SU2 1 1 = Real.exp (-massGap_2D_SUN 1 2) := by
  refine ⟨?_, ?_,
          by unfold massGap_2D_SUN; norm_num,
          by unfold massGap_2D_SUN; norm_num,
          by simp,
          ?_⟩
  · intro g N; unfold massGap_2D_SUN; ring
  · intro g; unfold massGap_2D_SUN; push_cast; ring
  · rw [transferMatrixEigenvalue_SU2_adjoint, massGap_2D_SU2_g1_exact]
    norm_num

theorem cqft_val_gut_su5_and_balaban_3d_4d_matches_derived :
    betaCoefficient_SUN 5 = (5 / 2 : ℝ) * betaCoefficient_SUN 2 ∧
    (23215 / 200000 : ℝ) < betaCoefficient_SUN 5 ∧
    betaCoefficient_SUN 5 < 23225 / 200000 ∧
    killingFormCoefficient_SUN 5 = 10 ∧
    bakryEmeryCurvature_SUN 5 = 5 / 4 ∧
    (∀ (vol : ℝ) (k : ℕ),
      linkDecayProduct 3 vol k = 4 * vol ^ (3 : ℝ) ∧
      linkDecayProduct 4 vol k = linkDecayProduct 4 vol 0) := by
  have h52 : betaCoefficient_SUN 5 = (5 / 2 : ℝ) * betaCoefficient_SUN 2 := by
    unfold betaCoefficient_SUN
    push_cast
    ring
  refine ⟨h52,
          by linarith [betaCoefficient_SU2_in_band.1, h52],
          by linarith [betaCoefficient_SU2_in_band.2, h52],
          by unfold killingFormCoefficient_SUN; norm_num,
          by unfold bakryEmeryCurvature_SUN; norm_num,
          fun vol k => ⟨linkDecayProduct_independent_of_k 3 vol k,
                        by rw [linkDecayProduct_independent_of_k,
                               linkDecayProduct_independent_of_k]⟩⟩

theorem cqft_val_su4_beta_curvature_and_casimir_spectrum_matches_derived :
    betaCoefficient_SUN 4 = 2 * betaCoefficient_SUN 2 ∧
    (9286 / 100000 : ℝ) < betaCoefficient_SUN 4 ∧
    betaCoefficient_SUN 4 < 9290 / 100000 ∧
    massGap_2D_SUN 1 4 = 2 ∧
    killingFormCoefficient_SUN 4 = 8 ∧
    bakryEmeryCurvature_SUN 4 = 1 ∧
    (∀ j : ℕ, quadraticCasimir_SU2 (j + 1) - quadraticCasimir_SU2 j = 2 * ((j : ℝ) + 1)) ∧
    quadraticCasimir_SU2 3 = 12 ∧
    quadraticCasimir_SU2 4 = 20 := by
  have h42 : betaCoefficient_SUN 4 = 2 * betaCoefficient_SUN 2 := by
    unfold betaCoefficient_SUN
    push_cast
    ring
  refine ⟨h42,
          by linarith [betaCoefficient_SU2_in_band.1, h42],
          by linarith [betaCoefficient_SU2_in_band.2, h42],
          by unfold massGap_2D_SUN; norm_num,
          by unfold killingFormCoefficient_SUN; norm_num,
          by unfold bakryEmeryCurvature_SUN; norm_num,
          ?_,
          by unfold quadraticCasimir_SU2; norm_num,
          by unfold quadraticCasimir_SU2; norm_num⟩
  intro j
  unfold quadraticCasimir_SU2
  push_cast
  ring

theorem cqft_val_bakry_emery_difference_and_kp_scale_margin_matches_derived :
    (∀ N : ℕ, killingFormCoefficient_SUN N = 4 * massGap_2D_SUN 1 N) ∧
    (∀ N : ℕ, 4 * bakryEmeryCurvature_SUN N = (N : ℝ)) ∧
    (∀ N : ℕ, bakryEmeryCurvature_SUN (N + 1) - bakryEmeryCurvature_SUN N = 1 / 4) ∧
    kpMargin 2 4 ∈ Set.Icc (613 / 1000 : ℝ) (614 / 1000) ∧
    kpMargin 3 8 ∈ Set.Icc (920 / 1000 : ℝ) (921 / 1000) := by
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast; ring
  have hlog8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
    push_cast; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro N
    unfold killingFormCoefficient_SUN massGap_2D_SUN
    ring
  · intro N
    unfold bakryEmeryCurvature_SUN
    ring
  · intro N
    unfold bakryEmeryCurvature_SUN
    push_cast
    ring
  · unfold kpMargin
    rw [hlog4, Set.mem_Icc]
    constructor <;> linarith [hl, hu]
  · unfold kpMargin
    rw [hlog8, Set.mem_Icc]
    constructor <;> linarith [hl, hu]

theorem cqft_val_w20_haar_fourth_moment_step_and_kp_scale_additivity_matches_derived :
    (∀ (g : ℝ) (N : ℕ),
      massGap_2D_SUN g (N + 1) - massGap_2D_SUN g N = g ^ 2 / 2 ∧
      killingFormCoefficient_SUN (N + 1) - killingFormCoefficient_SUN N = 2) ∧
    massGap_2D_SUN 1 5 = 5 / 2 ∧
    massGap_2D_SUN 1 6 = 3 ∧
    (∀ α₁ α₂ C₁ C₂ : ℝ, 0 < C₁ → 0 < C₂ →
      kpMargin (α₁ + α₂) (C₁ * C₂) = kpMargin α₁ C₁ + kpMargin α₂ C₂) ∧
    kpMargin 4 16 ∈ Set.Icc (1227 / 1000 : ℝ) (1228 / 1000) := by
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
    push_cast; ring
  refine ⟨?_,
    by unfold massGap_2D_SUN; norm_num,
    by unfold massGap_2D_SUN; norm_num,
    ?_, ?_⟩
  · intro g N
    unfold massGap_2D_SUN killingFormCoefficient_SUN
    push_cast
    constructor <;> ring
  · intro α₁ α₂ C₁ C₂ hC₁ hC₂
    unfold kpMargin
    rw [Real.log_mul (ne_of_gt hC₁) (ne_of_gt hC₂)]
    ring
  · unfold kpMargin
    rw [hlog16, Set.mem_Icc]
    constructor <;> linarith [hl, hu]

theorem cqft_val_w20_casimir_second_difference_and_sun_invariant_ratios_matches_derived :
    (∀ j : ℕ,
      quadraticCasimir_SU2 (j + 2) - 2 * quadraticCasimir_SU2 (j + 1) + quadraticCasimir_SU2 j = 2 ∧
      quadraticCasimir_SU2 (j + 2) - quadraticCasimir_SU2 j = 4 * (j : ℝ) + 6) ∧
    betaCoefficient_SUN 6 = 3 * betaCoefficient_SUN 2 ∧
    betaCoefficient_SUN 6 ∈ Set.Icc (13929 / 100000 : ℝ) (13935 / 100000) ∧
    bakryEmeryCurvature_SUN 6 = 3 / 2 ∧
    killingFormCoefficient_SUN 6 = 12 ∧
    quadraticCasimir_SU2 5 = 30 ∧
    kpMargin (5 / 2) 4 ∈ Set.Icc (1113 / 1000 : ℝ) (1114 / 1000) := by
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast; ring
  have h62 : betaCoefficient_SUN 6 = 3 * betaCoefficient_SUN 2 := by
    unfold betaCoefficient_SUN
    push_cast
    ring
  refine ⟨?_, h62, ?_,
    by unfold bakryEmeryCurvature_SUN; norm_num,
    by unfold killingFormCoefficient_SUN; norm_num,
    by unfold quadraticCasimir_SU2; norm_num,
    ?_⟩
  · intro j
    unfold quadraticCasimir_SU2
    push_cast
    constructor <;> ring
  · rw [Set.mem_Icc]
    exact ⟨by linarith [betaCoefficient_SU2_in_band.1, h62],
           by linarith [betaCoefficient_SU2_in_band.2, h62]⟩
  · unfold kpMargin
    rw [hlog4, Set.mem_Icc]
    constructor <;> linarith [hl, hu]

theorem cqft_val_w24_beta_sun_additivity_and_su7_su8_invariants_matches_derived :
    (∀ M N : ℕ,
      betaCoefficient_SUN (M + N) = betaCoefficient_SUN M + betaCoefficient_SUN N ∧
      massGap_2D_SUN 1 (M + N) = massGap_2D_SUN 1 M + massGap_2D_SUN 1 N ∧
      bakryEmeryCurvature_SUN (M + N) = bakryEmeryCurvature_SUN M + bakryEmeryCurvature_SUN N) ∧
    betaCoefficient_SUN 7 = (7 / 2 : ℝ) * betaCoefficient_SUN 2 ∧
    betaCoefficient_SUN 7 ∈ Set.Icc (32501 / 200000 : ℝ) (32515 / 200000) ∧
    betaCoefficient_SUN 8 = 4 * betaCoefficient_SUN 2 ∧
    betaCoefficient_SUN 8 ∈ Set.Icc (18572 / 100000 : ℝ) (18580 / 100000) ∧
    massGap_2D_SUN 1 7 = 7 / 2 ∧
    massGap_2D_SUN 1 8 = 4 ∧
    killingFormCoefficient_SUN 7 = 14 ∧
    killingFormCoefficient_SUN 8 = 16 ∧
    bakryEmeryCurvature_SUN 7 = 7 / 4 ∧
    bakryEmeryCurvature_SUN 8 = 2 := by
  have h72 : betaCoefficient_SUN 7 = (7 / 2 : ℝ) * betaCoefficient_SUN 2 := by
    unfold betaCoefficient_SUN; push_cast; ring
  have h82 : betaCoefficient_SUN 8 = 4 * betaCoefficient_SUN 2 := by
    unfold betaCoefficient_SUN; push_cast; ring
  refine ⟨?_, h72, ?_, h82, ?_,
    by unfold massGap_2D_SUN; norm_num,
    by unfold massGap_2D_SUN; norm_num,
    by unfold killingFormCoefficient_SUN; norm_num,
    by unfold killingFormCoefficient_SUN; norm_num,
    by unfold bakryEmeryCurvature_SUN; norm_num,
    by unfold bakryEmeryCurvature_SUN; norm_num⟩
  · intro M N
    unfold betaCoefficient_SUN massGap_2D_SUN bakryEmeryCurvature_SUN
    push_cast
    exact ⟨by ring, by ring, by ring⟩
  · rw [Set.mem_Icc]
    exact ⟨by linarith [betaCoefficient_SU2_in_band.1, h72],
           by linarith [betaCoefficient_SU2_in_band.2, h72]⟩
  · rw [Set.mem_Icc]
    exact ⟨by linarith [betaCoefficient_SU2_in_band.1, h82],
           by linarith [betaCoefficient_SU2_in_band.2, h82]⟩

theorem cqft_val_w24_kp_dyadic_step_and_casimir_spin_six_seven_matches_derived :
    (∀ (α : ℝ) (k : ℕ),
      kpMargin α ((2 : ℝ) ^ k) = α - (k : ℝ) * Real.log 2 ∧
      kpMargin (α + 1) ((2 : ℝ) ^ (k + 1)) - kpMargin α ((2 : ℝ) ^ k) = 1 - Real.log 2) ∧
    kpMargin 1 2 ∈ Set.Icc (3068 / 10000 : ℝ) (3069 / 10000) ∧
    kpMargin 5 32 ∈ Set.Icc (1534 / 1000 : ℝ) (1535 / 1000) ∧
    quadraticCasimir_SU2 6 = 42 ∧
    quadraticCasimir_SU2 7 = 56 ∧
    (∀ (vol : ℝ) (k : ℕ), linkDecayProduct 2 vol k = 4 * vol ^ (2 : ℝ)) := by
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  have hkp_pow : ∀ (α : ℝ) (k : ℕ), kpMargin α ((2 : ℝ) ^ k) = α - (k : ℝ) * Real.log 2 := by
    intro α k
    unfold kpMargin
    rw [Real.log_pow]
  have hlog32 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]
    push_cast; ring
  refine ⟨?_, ?_, ?_,
    by unfold quadraticCasimir_SU2; norm_num,
    by unfold quadraticCasimir_SU2; norm_num,
    linkDecayProduct_independent_of_k 2⟩
  · intro α k
    refine ⟨hkp_pow α k, ?_⟩
    rw [hkp_pow (α + 1) (k + 1), hkp_pow α k]
    push_cast
    ring
  · unfold kpMargin
    rw [Set.mem_Icc]
    constructor <;> linarith [hl, hu]
  · unfold kpMargin
    rw [hlog32, Set.mem_Icc]
    constructor <;> linarith [hl, hu]

theorem cqft_val_w28_su9_su10_beta_hierarchy_and_killing_curvature_ratio_matches_derived :
    (∀ N : ℕ,
      killingFormCoefficient_SUN N = 8 * bakryEmeryCurvature_SUN N ∧
      betaCoefficient_SUN (N + 1) - betaCoefficient_SUN N = betaCoefficient_SUN 1) ∧
    betaCoefficient_SUN 9 = (9 / 2 : ℝ) * betaCoefficient_SUN 2 ∧
    betaCoefficient_SUN 9 ∈ Set.Icc (41787 / 200000 : ℝ) (41805 / 200000) ∧
    betaCoefficient_SUN 10 = 5 * betaCoefficient_SUN 2 ∧
    betaCoefficient_SUN 10 ∈ Set.Icc (23215 / 100000 : ℝ) (23225 / 100000) ∧
    massGap_2D_SUN 1 9 = 9 / 2 ∧
    massGap_2D_SUN 1 10 = 5 ∧
    killingFormCoefficient_SUN 9 = 18 ∧
    killingFormCoefficient_SUN 10 = 20 ∧
    bakryEmeryCurvature_SUN 9 = 9 / 4 ∧
    bakryEmeryCurvature_SUN 10 = 5 / 2 := by
  have h92 : betaCoefficient_SUN 9 = (9 / 2 : ℝ) * betaCoefficient_SUN 2 := by
    unfold betaCoefficient_SUN; push_cast; ring
  have h102 : betaCoefficient_SUN 10 = 5 * betaCoefficient_SUN 2 := by
    unfold betaCoefficient_SUN; push_cast; ring
  refine ⟨?_, h92, ?_, h102, ?_,
    by unfold massGap_2D_SUN; norm_num,
    by unfold massGap_2D_SUN; norm_num,
    by unfold killingFormCoefficient_SUN; norm_num,
    by unfold killingFormCoefficient_SUN; norm_num,
    by unfold bakryEmeryCurvature_SUN; norm_num,
    by unfold bakryEmeryCurvature_SUN; norm_num⟩
  · intro N
    unfold killingFormCoefficient_SUN bakryEmeryCurvature_SUN betaCoefficient_SUN
    push_cast
    exact ⟨by ring, by ring⟩
  · rw [Set.mem_Icc]
    exact ⟨by linarith [betaCoefficient_SU2_in_band.1, h92],
           by linarith [betaCoefficient_SU2_in_band.2, h92]⟩
  · rw [Set.mem_Icc]
    exact ⟨by linarith [betaCoefficient_SU2_in_band.1, h102],
           by linarith [betaCoefficient_SU2_in_band.2, h102]⟩

theorem cqft_val_w28_kp_six_scale_margin_and_casimir_spin_eight_nine_matches_derived :
    (∀ k : ℕ, kpMargin (k : ℝ) ((2 : ℝ) ^ k) = (k : ℝ) * kpMargin 1 2) ∧
    (∀ j : ℕ, quadraticCasimir_SU2 (j + 1) - quadraticCasimir_SU2 j = 2 * (j : ℝ) + 2) ∧
    kpMargin 6 64 ∈ Set.Icc (1841 / 1000 : ℝ) (1842 / 1000) ∧
    kpMargin 7 128 ∈ Set.Icc (2147 / 1000 : ℝ) (2149 / 1000) ∧
    quadraticCasimir_SU2 8 = 72 ∧
    quadraticCasimir_SU2 9 = 90 ∧
    quadraticCasimir_SU2 10 = 110 := by
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  have hlog64 : Real.log (64 : ℝ) = 6 * Real.log 2 := by
    rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow]
    push_cast; ring
  have hlog128 : Real.log (128 : ℝ) = 7 * Real.log 2 := by
    rw [show (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) by norm_num, Real.log_pow]
    push_cast; ring
  refine ⟨?_, ?_, ?_, ?_,
    by unfold quadraticCasimir_SU2; norm_num,
    by unfold quadraticCasimir_SU2; norm_num,
    by unfold quadraticCasimir_SU2; norm_num⟩
  · intro k
    unfold kpMargin
    rw [Real.log_pow]
    ring
  · intro j
    unfold quadraticCasimir_SU2
    push_cast
    ring
  · unfold kpMargin
    rw [hlog64, Set.mem_Icc]
    constructor <;> linarith [hl, hu]
  · unfold kpMargin
    rw [hlog128, Set.mem_Icc]
    constructor <;> linarith [hl, hu]

theorem cqft_w32_su11_su12_beta_matches_derived :
    betaCoefficient_SUN 11 = (11 / 2 : ℝ) * betaCoefficient_SUN 2 ∧
    betaCoefficient_SUN 12 = 6 * betaCoefficient_SUN 2 ∧
    betaCoefficient_SUN 11 ∈ Set.Icc (25536 / 100000 : ℝ) (25548 / 100000) ∧
    betaCoefficient_SUN 12 ∈ Set.Icc (27858 / 100000 : ℝ) (27870 / 100000) ∧
    bakryEmeryCurvature_SUN 11 = 11 / 4 ∧
    bakryEmeryCurvature_SUN 12 = 3 ∧
    killingFormCoefficient_SUN 11 = 22 ∧
    killingFormCoefficient_SUN 12 = 24 ∧
    (∀ g : ℝ, massGap_2D_SUN g 12 - massGap_2D_SUN g 11 = g ^ 2 / 2) := by
  have hb2 := betaCoefficient_SU2_in_band
  have h11 : betaCoefficient_SUN 11 = (11 / 2 : ℝ) * betaCoefficient_SUN 2 := by
    unfold betaCoefficient_SUN; push_cast; ring
  have h12 : betaCoefficient_SUN 12 = 6 * betaCoefficient_SUN 2 := by
    unfold betaCoefficient_SUN; push_cast; ring
  refine ⟨h11, h12, ?_, ?_,
    by unfold bakryEmeryCurvature_SUN; norm_num,
    by unfold bakryEmeryCurvature_SUN; norm_num,
    by unfold killingFormCoefficient_SUN; norm_num,
    by unfold killingFormCoefficient_SUN; norm_num,
    fun g => by unfold massGap_2D_SUN; push_cast; ring⟩
  · rw [h11, Set.mem_Icc]
    constructor <;> linarith [hb2.1, hb2.2]
  · rw [h12, Set.mem_Icc]
    constructor <;> linarith [hb2.1, hb2.2]

theorem cqft_w32_kp_eight_nine_matches_derived :
    (∀ j : ℕ, quadraticCasimir_SU2 (j + 2) - quadraticCasimir_SU2 j = 4 * (j : ℝ) + 6) ∧
    kpMargin 8 256 ∈ Set.Icc (2454 / 1000 : ℝ) (2455 / 1000) ∧
    kpMargin 9 512 ∈ Set.Icc (2761 / 1000 : ℝ) (2762 / 1000) ∧
    quadraticCasimir_SU2 11 = 132 ∧
    quadraticCasimir_SU2 12 = 156 := by
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  have hlog256 : Real.log (256 : ℝ) = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num, Real.log_pow]
    push_cast; ring
  have hlog512 : Real.log (512 : ℝ) = 9 * Real.log 2 := by
    rw [show (512 : ℝ) = (2 : ℝ) ^ (9 : ℕ) by norm_num, Real.log_pow]
    push_cast; ring
  refine ⟨?_, ?_, ?_,
    by unfold quadraticCasimir_SU2; norm_num,
    by unfold quadraticCasimir_SU2; norm_num⟩
  · intro j
    unfold quadraticCasimir_SU2
    push_cast
    ring
  · unfold kpMargin
    rw [hlog256, Set.mem_Icc]
    constructor <;> linarith [hl, hu]
  · unfold kpMargin
    rw [hlog512, Set.mem_Icc]
    constructor <;> linarith [hl, hu]

assert_pure_kernel cqft_val_beta_su3_and_ratio_matches_derived
assert_pure_kernel cqft_val_casimir_haar_and_kp_matches_derived
assert_pure_kernel cqft_val_mass_gap_coupling_scaling_matches_derived
assert_pure_kernel cqft_val_gut_su5_and_balaban_3d_4d_matches_derived
assert_pure_kernel cqft_val_su4_beta_curvature_and_casimir_spectrum_matches_derived
assert_pure_kernel cqft_val_bakry_emery_difference_and_kp_scale_margin_matches_derived
assert_pure_kernel cqft_val_w20_haar_fourth_moment_step_and_kp_scale_additivity_matches_derived
assert_pure_kernel cqft_val_w20_casimir_second_difference_and_sun_invariant_ratios_matches_derived
assert_pure_kernel cqft_val_w24_beta_sun_additivity_and_su7_su8_invariants_matches_derived
assert_pure_kernel cqft_val_w24_kp_dyadic_step_and_casimir_spin_six_seven_matches_derived
assert_pure_kernel cqft_val_w28_su9_su10_beta_hierarchy_and_killing_curvature_ratio_matches_derived
assert_pure_kernel cqft_val_w28_kp_six_scale_margin_and_casimir_spin_eight_nine_matches_derived
assert_pure_kernel cqft_w32_su11_su12_beta_matches_derived
assert_pure_kernel cqft_w32_kp_eight_nine_matches_derived

example : 0 < kpMargin 2 4 :=
  cqft_val_curvature_and_rg_scaling_matches_derived.2.2.2

example : kpMargin 2 4 ∈ Set.Icc (613 / 1000 : ℝ) (614 / 1000) :=
  cqft_val_bakry_emery_difference_and_kp_scale_margin_matches_derived.2.2.2.1

end
