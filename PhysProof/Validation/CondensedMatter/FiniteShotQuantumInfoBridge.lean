import PhysProof.QuantumInfo.Channel
import PhysProof.QuantumInfo.DPI
import PhysProof.QuantumInfo.POVM
import PhysProof.QuantumInfo.TraceDistance
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import PhysProof.Util.AssertPureKernel

/-! Finite-Shot Quantum Information Bridge — Hoeffding and matrix-Bernstein concentration slacks bridging Choi-PSD, sandwiched Renyi DPI, POVM Born statistics, and metrology loss/aliasing limits to empirical QPU shots. -/

set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
namespace PhysProof
namespace FiniteShotQuantumInfoBridge

open scoped BigOperators ComplexOrder Matrix MatrixOrder

noncomputable def hoeffdingSlack (N : ℕ) (δ : ℝ) : ℝ :=
  Real.sqrt (Real.log (2 / δ) / (2 * (N : ℝ)))

noncomputable def threeBasisFidelityHoeffdingSlack (M : ℕ) (δ : ℝ) : ℝ :=
  Real.sqrt (3 * Real.log (2 / δ) / (8 * (M : ℝ)))

noncomputable def matrixBernsteinSlack (D : ℕ) (R v : ℝ) (N : ℕ) (δ : ℝ) : ℝ :=
  (R * Real.log (2 * (D : ℝ) / δ)) / (3 * (N : ℝ)) +
    Real.sqrt (2 * v * Real.log (2 * (D : ℝ) / δ) / (N : ℝ))

theorem hoeffdingSlack_nonneg (N : ℕ) (δ : ℝ) : 0 ≤ hoeffdingSlack N δ :=
  Real.sqrt_nonneg _

theorem hoeffdingSlack_pos {N : ℕ} {δ : ℝ} (hN : 0 < N) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < hoeffdingSlack N δ := by
  unfold hoeffdingSlack
  apply Real.sqrt_pos.mpr
  have hlog : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  positivity

theorem hoeffding_tail_eq_delta {N : ℕ} {δ : ℝ} (hN : 0 < N) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    2 * Real.exp (-2 * (N : ℝ) * (hoeffdingSlack N δ) ^ 2) = δ := by
  unfold hoeffdingSlack
  have hlog : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have harg : 0 ≤ Real.log (2 / δ) / (2 * (N : ℝ)) := by positivity
  rw [Real.sq_sqrt harg]
  have hcancel : -2 * (N : ℝ) * (Real.log (2 / δ) / (2 * (N : ℝ))) = -Real.log (2 / δ) := by
    field_simp [hNr.ne']
  rw [hcancel, Real.exp_neg, Real.exp_log (by positivity)]
  field_simp [hδ0.ne']

theorem hoeffdingSlack_anti_mono_shots {N₁ N₂ : ℕ} {δ : ℝ}
    (hN1 : 0 < N₁) (hN : N₁ ≤ N₂) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    hoeffdingSlack N₂ δ ≤ hoeffdingSlack N₁ δ := by
  unfold hoeffdingSlack
  apply Real.sqrt_le_sqrt
  have hlog : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
  have h1 : (0 : ℝ) < 2 * (N₁ : ℝ) := by
    have : (0 : ℝ) < N₁ := Nat.cast_pos.mpr hN1
    linarith
  have hle : 2 * (N₁ : ℝ) ≤ 2 * (N₂ : ℝ) := by
    have : (N₁ : ℝ) ≤ N₂ := Nat.cast_le.mpr hN
    linarith
  exact div_le_div_of_nonneg_left hlog h1 hle

theorem hoeffdingSlack_anti_mono_delta {N : ℕ} {δ₁ δ₂ : ℝ}
    (hN : 0 < N) (hδ1 : 0 < δ₁) (hδ : δ₁ ≤ δ₂) :
    hoeffdingSlack N δ₂ ≤ hoeffdingSlack N δ₁ := by
  unfold hoeffdingSlack
  apply Real.sqrt_le_sqrt
  have hδ2 : 0 < δ₂ := lt_of_lt_of_le hδ1 hδ
  have hNr : (0 : ℝ) < 2 * (N : ℝ) := by
    have : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    linarith
  have hdiv : 2 / δ₂ ≤ 2 / δ₁ := div_le_div_of_nonneg_left (by norm_num) hδ1 hδ
  have hlog : Real.log (2 / δ₂) ≤ Real.log (2 / δ₁) := Real.log_le_log (by positivity) hdiv
  exact div_le_div_of_nonneg_right hlog hNr.le

theorem zero_slack_hoeffding_refuted {N : ℕ} {δ : ℝ}
    (hN : 0 < N) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    hoeffdingSlack N δ ≠ 0 ∧ (1 : ℝ) < 2 * Real.exp (-2 * (N : ℝ) * (0 : ℝ) ^ 2) := by
  refine ⟨(hoeffdingSlack_pos hN hδ0 hδ1).ne', ?_⟩
  norm_num

theorem matrixBernsteinSlack_pos {D N : ℕ} {R v δ : ℝ}
    (hD : 0 < D) (hR : 0 < R) (hN : 0 < N) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < matrixBernsteinSlack D R v N δ := by
  unfold matrixBernsteinSlack
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hlog : 0 < Real.log (2 * (D : ℝ) / δ) :=
    Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hterm1 : 0 < (R * Real.log (2 * (D : ℝ) / δ)) / (3 * (N : ℝ)) := by positivity
  have hterm2 : 0 ≤ Real.sqrt (2 * v * Real.log (2 * (D : ℝ) / δ) / (N : ℝ)) :=
    Real.sqrt_nonneg _
  linarith

theorem matrixBernsteinSlack_anti_mono_shots {D N₁ N₂ : ℕ} {R v δ : ℝ}
    (hD : 0 < D) (hR : 0 ≤ R) (hv : 0 ≤ v) (hN1 : 0 < N₁) (hN : N₁ ≤ N₂)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    matrixBernsteinSlack D R v N₂ δ ≤ matrixBernsteinSlack D R v N₁ δ := by
  unfold matrixBernsteinSlack
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hlog : 0 ≤ Real.log (2 * (D : ℝ) / δ) :=
    Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
  have hN1r : (0 : ℝ) < N₁ := Nat.cast_pos.mpr hN1
  have hNle : (N₁ : ℝ) ≤ N₂ := Nat.cast_le.mpr hN
  have h1 : (R * Real.log (2 * (D : ℝ) / δ)) / (3 * (N₂ : ℝ)) ≤
      (R * Real.log (2 * (D : ℝ) / δ)) / (3 * (N₁ : ℝ)) :=
    div_le_div_of_nonneg_left (mul_nonneg hR hlog) (by linarith) (by linarith)
  have h2 : Real.sqrt (2 * v * Real.log (2 * (D : ℝ) / δ) / (N₂ : ℝ)) ≤
      Real.sqrt (2 * v * Real.log (2 * (D : ℝ) / δ) / (N₁ : ℝ)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) hN1r hNle)
  linarith

theorem choi_empirical_lower_bound_of_CPTP
    {dIn dOut : Type*} [Fintype dIn] [DecidableEq dIn] [Fintype dOut] [DecidableEq dOut]
    (T : CPTPMap dIn dOut) (J_hat : Matrix (dOut × dIn) (dOut × dIn) ℂ) (ε : ℝ)
    (herr : ∀ x : dOut × dIn → ℂ,
      |(star x ⬝ᵥ (J_hat - T.choi).mulVec x).re| ≤ ε * (star x ⬝ᵥ x).re)
    (x : dOut × dIn → ℂ) :
    -ε * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ J_hat.mulVec x).re := by
  have hpsd : 0 ≤ (star x ⬝ᵥ T.choi.mulVec x).re :=
    (Complex.le_def.mp (((Matrix.posSemidef_iff_dotProduct_mulVec).mp T.choi_PSD_of_CPTP).2 x)).1
  have hdiff : (star x ⬝ᵥ (J_hat - T.choi).mulVec x).re =
      (star x ⬝ᵥ J_hat.mulVec x).re - (star x ⬝ᵥ T.choi.mulVec x).re := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
  have hbound := (abs_le.mp (herr x)).1
  rw [hdiff] at hbound
  linarith

theorem choi_negativity_beyond_slack_refutes_CPTP
    {dIn dOut : Type*} [Fintype dIn] [DecidableEq dIn] [Fintype dOut] [DecidableEq dOut]
    (J_hat : Matrix (dOut × dIn) (dOut × dIn) ℂ) (ε : ℝ)
    (x : dOut × dIn → ℂ)
    (hneg : (star x ⬝ᵥ J_hat.mulVec x).re < -ε * (star x ⬝ᵥ x).re) :
    ¬ ∃ T : CPTPMap dIn dOut,
      ∀ y : dOut × dIn → ℂ,
        |(star y ⬝ᵥ (J_hat - T.choi).mulVec y).re| ≤ ε * (star y ⬝ᵥ y).re := by
  rintro ⟨T, herr⟩
  have hlb := choi_empirical_lower_bound_of_CPTP T J_hat ε herr x
  linarith

def qubitTransposeMap : MatrixMap (Fin 2) (Fin 2) ℂ where
  toFun X := X.transpose
  map_add' X Y := Matrix.transpose_add X Y
  map_smul' r X := Matrix.transpose_smul r X

def bellSingletVec : Fin 2 × Fin 2 → ℂ :=
  fun p => if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0

theorem qubit_transpose_choi_singlet_rayleigh :
    (star bellSingletVec ⬝ᵥ qubitTransposeMap.choi_matrix.mulVec bellSingletVec).re = -2 ∧
    (star bellSingletVec ⬝ᵥ bellSingletVec).re = 2 := by
  constructor
  · simp [dotProduct, Matrix.mulVec, bellSingletVec, qubitTransposeMap, MatrixMap.choi_matrix,
      Matrix.transpose_apply, Matrix.single_apply, Fin.sum_univ_two, Fintype.sum_prod_type]
    norm_num
  · simp [dotProduct, bellSingletVec, Fin.sum_univ_two, Fintype.sum_prod_type]
    norm_num

theorem qubit_transpose_choi_refutes_CPTP_below_unit_slack {ε : ℝ} (hε : ε < 1) :
    ¬ qubitTransposeMap.IsCompletelyPositive ∧
    ¬ ∃ T : CPTPMap (Fin 2) (Fin 2),
      ∀ y : Fin 2 × Fin 2 → ℂ,
        |(star y ⬝ᵥ (qubitTransposeMap.choi_matrix - T.choi).mulVec y).re| ≤
          ε * (star y ⬝ᵥ y).re := by
  obtain ⟨hray, hnorm⟩ := qubit_transpose_choi_singlet_rayleigh
  constructor
  · intro hcp
    have hpsd := MatrixMap.choi_posSemidef_of_isCompletelyPositive hcp
    have hnn := (Complex.le_def.mp (((Matrix.posSemidef_iff_dotProduct_mulVec).mp hpsd).2 bellSingletVec)).1
    simp only [Complex.zero_re] at hnn
    linarith
  · exact choi_negativity_beyond_slack_refutes_CPTP qubitTransposeMap.choi_matrix ε bellSingletVec
      (by rw [hray, hnorm]; linarith)

theorem empirical_renyi_dpi_slack_bound
    {dIn dOut : Type*} [Fintype dIn] [DecidableEq dIn] [Fintype dOut] [DecidableEq dOut]
    {α : ℝ} (hα : 1 / 2 ≤ α) (T : CPTPMap dIn dOut) (ρ σ : MState dIn)
    (D_in D_out D_in_hat D_out_hat ε_in ε_out : ℝ)
    (hDin_nn : 0 ≤ D_in)
    (hIn : ENNReal.ofReal D_in = sandwichedRenyiEntropy α ρ σ)
    (hOut : ENNReal.ofReal D_out = sandwichedRenyiEntropy α (T ρ) (T σ))
    (herrIn : |D_in_hat - D_in| ≤ ε_in) (herrOut : |D_out_hat - D_out| ≤ ε_out) :
    D_out_hat ≤ D_in_hat + (ε_in + ε_out) := by
  have hdpi : ENNReal.ofReal D_out ≤ ENNReal.ofReal D_in := by
    rw [hIn, hOut]
    exact sandwichedRenyiEntropy_DPI hα T ρ σ
  have hle : D_out ≤ D_in := (ENNReal.ofReal_le_ofReal_iff hDin_nn).mp hdpi
  have h1 := (abs_le.mp herrIn).1
  have h2 := (abs_le.mp herrOut).2
  linarith

theorem empirical_renyi_dpi_violation_beyond_slack_refutes_cptp
    {dIn dOut : Type*} [Fintype dIn] [DecidableEq dIn] [Fintype dOut] [DecidableEq dOut]
    {α : ℝ} (hα : 1 / 2 ≤ α) (ρ σ : MState dIn)
    (D_in D_out D_in_hat D_out_hat ε_in ε_out : ℝ)
    (hDin_nn : 0 ≤ D_in)
    (hIn : ENNReal.ofReal D_in = sandwichedRenyiEntropy α ρ σ)
    (herrIn : |D_in_hat - D_in| ≤ ε_in) (herrOut : |D_out_hat - D_out| ≤ ε_out)
    (hviol : D_in_hat + (ε_in + ε_out) < D_out_hat) :
    ¬ ∃ T : CPTPMap dIn dOut, ENNReal.ofReal D_out = sandwichedRenyiEntropy α (T ρ) (T σ) := by
  rintro ⟨T, hOut⟩
  have hbound := empirical_renyi_dpi_slack_bound hα T ρ σ D_in D_out D_in_hat D_out_hat ε_in ε_out
    hDin_nn hIn hOut herrIn herrOut
  linarith

theorem povm_measurement_renyi_monotonicity
    {ι d : Type*} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]
    {α : ℝ} (hα : 1 / 2 ≤ α) (Λ : POVM ι d) (ρ σ : MState d) :
    sandwichedRenyiEntropy α (MState.ofClassical (Λ.measure ρ)) (MState.ofClassical (Λ.measure σ)) ≤
      sandwichedRenyiEntropy α ρ σ := by
  rw [← POVM.measureDiscard_apply Λ ρ, ← POVM.measureDiscard_apply Λ σ]
  exact sandwichedRenyiEntropy_DPI hα Λ.measureDiscard ρ σ

theorem povm_empirical_l1_bound
    {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]
    (Λ : POVM ι d) (ρ : MState d) (f_hat : ι → ℝ) (ε : ℝ)
    (herr : ∀ i : ι, |f_hat i - (Λ.measure ρ i : ℝ)| ≤ ε) :
    ∑ i : ι, |f_hat i - (Λ.measure ρ i : ℝ)| ≤ (Fintype.card ι : ℝ) * ε := by
  calc ∑ i : ι, |f_hat i - (Λ.measure ρ i : ℝ)|
    _ ≤ ∑ _i : ι, ε := Finset.sum_le_sum fun i _ => herr i
    _ = (Fintype.card ι : ℝ) * ε := by simp

theorem metrology_loss_degrades_cramer_rao
    {N : ℕ} {η F_Q : ℝ} (hN : 0 < N) (hF : 0 < F_Q) (hη0 : 0 < η) (hη1 : η < 1) :
    1 / ((N : ℝ) * F_Q) < 1 / ((N : ℝ) * η * F_Q) := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNF : 0 < (N : ℝ) * F_Q := by positivity
  have hprod : (N : ℝ) * η * F_Q < (N : ℝ) * F_Q := by nlinarith
  exact one_div_lt_one_div_of_lt (by positivity) hprod

theorem ghz_loss_visibility_decays_exponentially {η : ℝ} {n : ℕ}
    (hη0 : 0 < η) (hη1 : η < 1) (hn : 2 ≤ n) :
    η ^ n < η := by
  have h1 : η ^ n ≤ η ^ 2 := pow_le_pow_of_le_one hη0.le hη1.le hn
  have h2 : η ^ 2 < η := by nlinarith
  linarith

noncomputable def ramseyFringeProb (ω T : ℝ) : ℝ :=
  (1 + Real.cos (ω * T)) / 2

theorem ramsey_phase_aliasing_ambiguity (ω T : ℝ) (hT : T ≠ 0) :
    ramseyFringeProb (ω + 2 * Real.pi / T) T = ramseyFringeProb ω T := by
  unfold ramseyFringeProb
  have harg : (ω + 2 * Real.pi / T) * T = ω * T + 2 * Real.pi := by
    field_simp [hT]
  rw [harg, Real.cos_add_two_pi]

theorem ramsey_single_time_unambiguous_refuted (T : ℝ) (hT : T ≠ 0)
    (P : Prop) (hP : P → Function.Injective (fun ω => ramseyFringeProb ω T)) : ¬ P := by
  intro hp
  have hinj := hP hp
  have heq : (0 : ℝ) + 2 * Real.pi / T = 0 := hinj (ramsey_phase_aliasing_ambiguity 0 T hT)
  have hne : (2 * Real.pi / T : ℝ) ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hT
  exact hne (by linarith)

theorem log_20000_lt : Real.log 20000 < 99081 / 10000 := by
  have he : (271828 / 100000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he10 : (22026 : ℝ) < Real.exp 10 := by
    have hpow : (271828 / 100000 : ℝ) ^ 10 < (Real.exp 1) ^ 10 :=
      pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow ⊢
    linarith
  have hdiv : (20000 : ℝ) / Real.exp 10 < 20000 / 22026 :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) he10
  have hlog_div : Real.log ((20000 : ℝ) / Real.exp 10) ≤ 20000 / Real.exp 10 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by norm_num) (Real.exp_pos 10).ne', Real.log_exp] at hlog_div
  linarith

theorem log_20000_gt : (989 / 100 : ℝ) < Real.log 20000 := by
  have he : Real.exp 1 < 271829 / 100000 := by linarith [Real.exp_one_lt_d9]
  have he10 : Real.exp 10 < 22028 := by
    have hpow : (Real.exp 1) ^ 10 < (271829 / 100000 : ℝ) ^ 10 :=
      pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow ⊢
    linarith
  have hlog_div : Real.log (Real.exp 10 / 20000) ≤ Real.exp 10 / 20000 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (Real.exp_pos 10).ne' (by norm_num), Real.log_exp] at hlog_div
  linarith

theorem threeBasisFidelityHoeffding_tail_eq_delta {M : ℕ} {δ : ℝ}
    (hM : 0 < M) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    2 * Real.exp (-8 * (M : ℝ) * (threeBasisFidelityHoeffdingSlack M δ) ^ 2 / 3) = δ := by
  unfold threeBasisFidelityHoeffdingSlack
  have hlog : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have harg : 0 ≤ 3 * Real.log (2 / δ) / (8 * (M : ℝ)) := by positivity
  rw [Real.sq_sqrt harg]
  have hcancel : -8 * (M : ℝ) * (3 * Real.log (2 / δ) / (8 * (M : ℝ))) / 3 = -Real.log (2 / δ) := by
    field_simp [hMr.ne']
  rw [hcancel, Real.exp_neg, Real.exp_log (by positivity)]
  field_simp [hδ0.ne']

theorem c5_osiris_dedup_armA_three_basis_hoeffding_slack :
    (245 / 10000 : ℝ) < threeBasisFidelityHoeffdingSlack 6144 (1 / 10000) ∧
    threeBasisFidelityHoeffdingSlack 6144 (1 / 10000) < 123 / 5000 ∧
    (806 / 10000 : ℝ) + threeBasisFidelityHoeffdingSlack 6144 (1 / 10000) < 1052 / 10000 := by
  have hlo := log_20000_gt
  have hhi := log_20000_lt
  have h20k : (2 : ℝ) / (1 / 10000 : ℝ) = 20000 := by norm_num
  have hgt : (245 / 10000 : ℝ) < threeBasisFidelityHoeffdingSlack 6144 (1 / 10000) := by
    unfold threeBasisFidelityHoeffdingSlack
    rw [h20k, Real.lt_sqrt (by norm_num)]
    norm_num at hlo ⊢
    linarith
  have hlt : threeBasisFidelityHoeffdingSlack 6144 (1 / 10000) < 123 / 5000 := by
    unfold threeBasisFidelityHoeffdingSlack
    rw [h20k, Real.sqrt_lt' (by norm_num)]
    norm_num at hhi ⊢
    linarith
  exact ⟨hgt, hlt, by linarith⟩

theorem triple_counted_shots_understate_slack_mutant :
    8 * hoeffdingSlack 632832 (1 / 10000) <
      threeBasisFidelityHoeffdingSlack 6144 (1 / 10000) := by
  have hhi := log_20000_lt
  have h20k : (2 : ℝ) / (1 / 10000 : ℝ) = 20000 := by norm_num
  have hpooled : hoeffdingSlack 632832 (1 / 10000) < 28 / 10000 := by
    unfold hoeffdingSlack
    rw [h20k, Real.sqrt_lt' (by norm_num)]
    norm_num at hhi ⊢
    linarith
  have htrue := c5_osiris_dedup_armA_three_basis_hoeffding_slack.1
  linarith

theorem c5_hardware_archive_hoeffding_bounds :
    hoeffdingSlack 164864 (1 / 10000) < 55 / 10000 ∧
    hoeffdingSlack 18000 (1 / 10000) < 166 / 10000 ∧
    hoeffdingSlack 6400 (1 / 10000) < 279 / 10000 ∧
    hoeffdingSlack 1000 (1 / 10000) < 704 / 10000 ∧
    hoeffdingSlack 164864 (1 / 10000) ≤ hoeffdingSlack 18000 (1 / 10000) ∧
    hoeffdingSlack 18000 (1 / 10000) ≤ hoeffdingSlack 6400 (1 / 10000) ∧
    hoeffdingSlack 6400 (1 / 10000) ≤ hoeffdingSlack 1000 (1 / 10000) := by
  have hlog := log_20000_lt
  have h20k : (2 : ℝ) / (1 / 10000 : ℝ) = 20000 := by norm_num
  refine ⟨?_, ?_, ?_, ?_,
    hoeffdingSlack_anti_mono_shots (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    hoeffdingSlack_anti_mono_shots (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    hoeffdingSlack_anti_mono_shots (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · unfold hoeffdingSlack
    rw [h20k, Real.sqrt_lt' (by norm_num)]
    norm_num at hlog ⊢
    linarith
  · unfold hoeffdingSlack
    rw [h20k, Real.sqrt_lt' (by norm_num)]
    norm_num at hlog ⊢
    linarith
  · unfold hoeffdingSlack
    rw [h20k, Real.sqrt_lt' (by norm_num)]
    norm_num at hlog ⊢
    linarith
  · unfold hoeffdingSlack
    rw [h20k, Real.sqrt_lt' (by norm_num)]
    norm_num at hlog ⊢
    linarith

theorem c5_quera_ten_atom_loading_decay :
    (9943 / 10000 : ℝ) ^ 10 < 9943 / 10000 ∧
    (9943 / 10000 : ℝ) ^ 10 ∈ Set.Icc (944 / 1000 : ℝ) (945 / 1000) := by
  refine ⟨ghz_loss_visibility_decays_exponentially (by norm_num) (by norm_num) (by norm_num), ?_⟩
  rw [Set.mem_Icc]
  constructor <;> norm_num

theorem finite_shot_quantum_info_bridge_verdict :
    (∀ {N : ℕ} {δ : ℝ}, 0 < N → 0 < δ → δ ≤ 1 →
      2 * Real.exp (-2 * (N : ℝ) * (hoeffdingSlack N δ) ^ 2) = δ) ∧
    (∀ {M : ℕ} {δ : ℝ}, 0 < M → 0 < δ → δ ≤ 1 →
      2 * Real.exp (-8 * (M : ℝ) * (threeBasisFidelityHoeffdingSlack M δ) ^ 2 / 3) = δ) ∧
    threeBasisFidelityHoeffdingSlack 6144 (1 / 10000) < 123 / 5000 ∧
    8 * hoeffdingSlack 632832 (1 / 10000) <
      threeBasisFidelityHoeffdingSlack 6144 (1 / 10000) ∧
    ¬ qubitTransposeMap.IsCompletelyPositive ∧
    (¬ ∃ T : CPTPMap (Fin 2) (Fin 2),
      ∀ y : Fin 2 × Fin 2 → ℂ,
        |(star y ⬝ᵥ (qubitTransposeMap.choi_matrix - T.choi).mulVec y).re| ≤
          (1 / 2 : ℝ) * (star y ⬝ᵥ y).re) ∧
    (∀ (ω T : ℝ), T ≠ 0 → ramseyFringeProb (ω + 2 * Real.pi / T) T = ramseyFringeProb ω T) :=
  ⟨fun hN hδ0 hδ1 => hoeffding_tail_eq_delta hN hδ0 hδ1,
   fun hM hδ0 hδ1 => threeBasisFidelityHoeffding_tail_eq_delta hM hδ0 hδ1,
   c5_osiris_dedup_armA_three_basis_hoeffding_slack.2.1,
   triple_counted_shots_understate_slack_mutant,
   (qubit_transpose_choi_refutes_CPTP_below_unit_slack (ε := 0) (by norm_num)).1,
   (qubit_transpose_choi_refutes_CPTP_below_unit_slack (by norm_num)).2,
   ramsey_phase_aliasing_ambiguity⟩

assert_pure_kernel hoeffdingSlack_nonneg
assert_pure_kernel hoeffdingSlack_pos
assert_pure_kernel hoeffding_tail_eq_delta
assert_pure_kernel hoeffdingSlack_anti_mono_shots
assert_pure_kernel hoeffdingSlack_anti_mono_delta
assert_pure_kernel zero_slack_hoeffding_refuted
assert_pure_kernel matrixBernsteinSlack_pos
assert_pure_kernel matrixBernsteinSlack_anti_mono_shots
assert_pure_kernel choi_empirical_lower_bound_of_CPTP
assert_pure_kernel choi_negativity_beyond_slack_refutes_CPTP
assert_pure_kernel qubit_transpose_choi_singlet_rayleigh
assert_pure_kernel qubit_transpose_choi_refutes_CPTP_below_unit_slack
assert_pure_kernel empirical_renyi_dpi_slack_bound
assert_pure_kernel empirical_renyi_dpi_violation_beyond_slack_refutes_cptp
assert_pure_kernel povm_measurement_renyi_monotonicity
assert_pure_kernel povm_empirical_l1_bound
assert_pure_kernel metrology_loss_degrades_cramer_rao
assert_pure_kernel ghz_loss_visibility_decays_exponentially
assert_pure_kernel ramsey_phase_aliasing_ambiguity
assert_pure_kernel ramsey_single_time_unambiguous_refuted
assert_pure_kernel log_20000_lt
assert_pure_kernel log_20000_gt
assert_pure_kernel threeBasisFidelityHoeffding_tail_eq_delta
assert_pure_kernel c5_osiris_dedup_armA_three_basis_hoeffding_slack
assert_pure_kernel triple_counted_shots_understate_slack_mutant
assert_pure_kernel c5_hardware_archive_hoeffding_bounds
assert_pure_kernel c5_quera_ten_atom_loading_decay
assert_pure_kernel finite_shot_quantum_info_bridge_verdict

end FiniteShotQuantumInfoBridge
end PhysProof
