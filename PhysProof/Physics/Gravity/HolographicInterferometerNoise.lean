import PhysProof.Physics.Gravity.AreaLimitPositionNoise
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Holographic Interferometer Noise — Area no-go, sinc² PSD, and exclusion for the boxcar noise model under an assumed measured bound (no experiment's number in the file). -/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped BigOperators FourierTransform

namespace PhysProof.Gravity.HolographicInterferometerNoise

open PhysProof.InformationTheory.PositionFromBits
open PhysProof.Gravity.AreaLimitPositionNoise

section AreaBoundNoGo

def areaEntropyBits (cA L ℓ : ℝ) : ℝ :=
  cA * (L / ℓ) ^ 2

def diffusiveVarianceFloor (L ℓ : ℝ) : ℝ :=
  Real.log 2 / 18 * (L * ℓ)

def uniformBinVariance (L : ℝ) (B : ℕ) : ℝ :=
  L ^ 2 / (12 * (4 : ℝ) ^ B)

def shannonBits {k : ℕ} (p : Fin k → ℝ) : ℝ :=
  (∑ i : Fin k, Real.negMulLog (p i)) / Real.log 2

def IsPositionDistribution {k : ℕ} (L : ℝ) (p x : Fin k → ℝ) : Prop :=
  (∀ i : Fin k, 0 ≤ p i) ∧ (∑ i : Fin k, p i = 1) ∧ (∀ i : Fin k, x i ∈ Icc 0 L)

def posMean {k : ℕ} (p x : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, p i * x i

def posVar {k : ℕ} (p x : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, p i * (x i - posMean p x) ^ 2

def uniformDist (k : ℕ) : Fin k → ℝ :=
  fun _ => 1 / (k : ℝ)

def BitAreaLimited (S : Type*) [Fintype S] (cA L ℓ : ℝ) : Prop :=
  0 < ℓ ∧ (Fintype.card S : ℝ) ≤ (2 : ℝ) ^ (areaEntropyBits cA L ℓ)

theorem shannonBits_pointMass :
    shannonBits (fun _ : Fin 1 => (1 : ℝ)) = 0 := by
  unfold shannonBits Real.negMulLog
  simp

theorem shannonBits_uniform_pow_two (B : ℕ) :
    shannonBits (uniformDist (2 ^ B)) = (B : ℝ) := by
  unfold shannonBits uniformDist Real.negMulLog
  have hpow : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  rw [one_div, Real.log_inv, Real.log_pow]
  field_simp [hpow.ne', hlog2]

theorem area_bound_allows_zero_blur {cA L ℓ x₀ : ℝ}
    (hcA : 0 < cA) (hL : 0 < L) (hℓ : 0 < ℓ) (hx₀ : x₀ ∈ Icc 0 L) :
    let p : Fin 1 → ℝ := fun _ => 1
    let x : Fin 1 → ℝ := fun _ => x₀
    IsPositionDistribution L p x ∧
    shannonBits p = 0 ∧
    shannonBits p ≤ areaEntropyBits cA L ℓ ∧
    posVar p x = 0 ∧
    posVar p x < diffusiveVarianceFloor L ℓ ∧
    (∀ ε : ℝ, 0 < ε → posVar p x < ε) := by
  intro p x
  have hdist : IsPositionDistribution L p x := by
    refine ⟨fun _ => zero_le_one, by simp [p], fun _ => hx₀⟩
  have hS0 : shannonBits p = 0 := shannonBits_pointMass
  have hcap : 0 ≤ areaEntropyBits cA L ℓ := by
    unfold areaEntropyBits
    positivity
  have hvar : posVar p x = 0 := by
    simp [posVar, posMean, p, x]
  have hfloor : 0 < diffusiveVarianceFloor L ℓ := by
    unfold diffusiveVarianceFloor
    have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  refine ⟨hdist, hS0, by linarith, hvar, by linarith, fun ε hε => by linarith⟩

private theorem four_pow_ge_one_add_three_mul (B : ℕ) :
    1 + 3 * (B : ℝ) ≤ (4 : ℝ) ^ B := by
  induction B with
  | zero => norm_num
  | succ n ih =>
    push_cast
    rw [pow_succ]
    linarith

theorem area_bound_uniform_encoding_exp_small_error {cA L ℓ : ℝ}
    (hL : 0 < L) (hℓ : 0 < ℓ) (hcap : 1 ≤ areaEntropyBits cA L ℓ) :
    let B : ℕ := ⌊areaEntropyBits cA L ℓ⌋₊
    1 ≤ B ∧
    (B : ℝ) ≤ areaEntropyBits cA L ℓ ∧
    BitAreaLimited (Fin B → Bool) cA L ℓ ∧
    shannonBits (uniformDist (2 ^ B)) = (B : ℝ) ∧
    shannonBits (uniformDist (2 ^ B)) ≤ areaEntropyBits cA L ℓ ∧
    ∃ (record : ℝ → (Fin B → Bool)) (estimate : (Fin B → Bool) → ℝ),
      Measurable record ∧
      meanSquareError L record estimate = uniformBinVariance L B ∧
      meanSquareError L record estimate ≤ L ^ 2 / 3 * (4 : ℝ) ^ (-areaEntropyBits cA L ℓ) := by
  intro B
  have hS0 : 0 ≤ areaEntropyBits cA L ℓ := by linarith
  have hB1 : 1 ≤ B := (Nat.one_le_floor_iff _).mpr hcap
  have hBle : (B : ℝ) ≤ areaEntropyBits cA L ℓ := Nat.floor_le hS0
  have hBlt : areaEntropyBits cA L ℓ < (B : ℝ) + 1 := Nat.lt_floor_add_one _
  have hbit : BitAreaLimited (Fin B → Bool) cA L ℓ := by
    refine ⟨hℓ, ?_⟩
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [← Real.rpow_natCast (2 : ℝ) B]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two hBle
  have hsh : shannonBits (uniformDist (2 ^ B)) = (B : ℝ) := shannonBits_uniform_pow_two B
  obtain ⟨record, estimate, hmeas, herr⟩ := bits_hold_fine_record B hL
  have herr' : meanSquareError L record estimate = uniformBinVariance L B := by
    rw [herr]
    unfold uniformBinVariance
    have h4 : ((2 : ℝ) ^ B) ^ 2 = (4 : ℝ) ^ B := by
      rw [← pow_mul, mul_comm B 2, pow_mul]
      norm_num
    rw [h4]
  have hexp : meanSquareError L record estimate ≤
      L ^ 2 / 3 * (4 : ℝ) ^ (-areaEntropyBits cA L ℓ) := by
    rw [herr']
    unfold uniformBinVariance
    have h4pow : (4 : ℝ) ^ (areaEntropyBits cA L ℓ) ≤ 4 * (4 : ℝ) ^ B := by
      have hle : (4 : ℝ) ^ (areaEntropyBits cA L ℓ) ≤ (4 : ℝ) ^ ((B : ℝ) + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hBlt.le
      refine hle.trans_eq ?_
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 4), Real.rpow_natCast, Real.rpow_one, mul_comm]
    have hpos1 : (0 : ℝ) < 12 * (4 : ℝ) ^ B := by positivity
    have hpos2 : (0 : ℝ) < (4 : ℝ) ^ (areaEntropyBits cA L ℓ) :=
      Real.rpow_pos_of_pos (by norm_num) _
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), ← div_eq_mul_inv, div_div]
    exact div_le_div_of_nonneg_left (sq_nonneg L) (by positivity) (by linarith)
  exact ⟨hB1, hBle, hbit, hsh, by linarith, record, estimate, hmeas, herr', hexp⟩

theorem area_bound_uniform_encoding_beats_diffusive_floor {cA L ℓ : ℝ}
    (hL : 0 < L) (hℓ : 0 < ℓ)
    (hcap : 2 ≤ areaEntropyBits cA L ℓ) (hlin : 4 ≤ cA * (L / ℓ)) :
    let B : ℕ := ⌊areaEntropyBits cA L ℓ⌋₊
    BitAreaLimited (Fin B → Bool) cA L ℓ ∧
    ∃ (record : ℝ → (Fin B → Bool)) (estimate : (Fin B → Bool) → ℝ),
      Measurable record ∧
      meanSquareError L record estimate = uniformBinVariance L B ∧
      meanSquareError L record estimate < diffusiveVarianceFloor L ℓ := by
  intro B
  have h1 : 1 ≤ areaEntropyBits cA L ℓ := by linarith
  obtain ⟨_, _, hbit, _, _, record, estimate, hmeas, herr, _⟩ :=
    area_bound_uniform_encoding_exp_small_error hL hℓ h1
  refine ⟨hbit, record, estimate, hmeas, herr, ?_⟩
  rw [herr]
  unfold uniformBinVariance diffusiveVarianceFloor
  have hx : 0 < L / ℓ := div_pos hL hℓ
  have hBlt : areaEntropyBits cA L ℓ - 1 < (B : ℝ) := by
    linarith [Nat.lt_floor_add_one (areaEntropyBits cA L ℓ)]
  have hBge : 2 * (L / ℓ) < (B : ℝ) := by
    have hhalf : areaEntropyBits cA L ℓ / 2 ≤ areaEntropyBits cA L ℓ - 1 := by linarith
    have hmul : 2 * (L / ℓ) ≤ areaEntropyBits cA L ℓ / 2 := by
      unfold areaEntropyBits
      have hsq : cA * (L / ℓ) ^ 2 = (cA * (L / ℓ)) * (L / ℓ) := by ring
      rw [hsq]
      nlinarith
    linarith
  have h4ge : 6 * (L / ℓ) < (4 : ℝ) ^ B := by
    linarith [four_pow_ge_one_add_three_mul B]
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ B := by positivity
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 12 * (4 : ℝ) ^ B)]
  have hkey : L * (3 * (L / ℓ)) < L * (2 * Real.log 2 * (4 : ℝ) ^ B) := by
    refine mul_lt_mul_of_pos_left ?_ hL
    nlinarith
  have hkey' : 3 * L ^ 2 < 2 * Real.log 2 * (L * ℓ) * (4 : ℝ) ^ B := by
    have hmul := mul_lt_mul_of_pos_right hkey hℓ
    have hL1 : L * (3 * (L / ℓ)) * ℓ = 3 * L ^ 2 := by field_simp [hℓ.ne']
    have hL2 : L * (2 * Real.log 2 * (4 : ℝ) ^ B) * ℓ =
        2 * Real.log 2 * (L * ℓ) * (4 : ℝ) ^ B := by ring
    linarith
  linarith

def uniformToDiffusiveRatio (cA L ℓ : ℝ) : ℝ :=
  uniformBinVariance L ⌊areaEntropyBits cA L ℓ⌋₊ / diffusiveVarianceFloor L ℓ

theorem area_bound_uniform_ratio_tendsto_zero {cA ℓ : ℝ} (hcA : 0 < cA) (hℓ : 0 < ℓ) :
    (∀ L : ℝ, 0 < L → 0 < diffusiveVarianceFloor L ℓ) ∧
    Tendsto (fun L : ℝ => uniformToDiffusiveRatio cA L ℓ) atTop (𝓝 0) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨fun L hL => by unfold diffusiveVarianceFloor; positivity, ?_⟩
  let a : ℝ := cA / ℓ ^ 2
  have ha : 0 < a := by positivity
  have hbound : ∀ᶠ L : ℝ in atTop,
      0 ≤ uniformToDiffusiveRatio cA L ℓ ∧
      uniformToDiffusiveRatio cA L ℓ ≤
        (6 / (Real.log 2 * ℓ)) * (L * Real.exp (-(Real.log 4 * a * L ^ 2))) := by
    filter_upwards [eventually_gt_atTop (max 0 (ℓ / Real.sqrt cA))] with L hLmax
    have hL : 0 < L := lt_of_le_of_lt (le_max_left _ _) hLmax
    have hLcap : ℓ / Real.sqrt cA < L := lt_of_le_of_lt (le_max_right _ _) hLmax
    have hcap : 1 ≤ areaEntropyBits cA L ℓ := by
      unfold areaEntropyBits
      have hsq : (ℓ / Real.sqrt cA) ^ 2 < L ^ 2 :=
        pow_lt_pow_left₀ hLcap (by positivity) two_ne_zero
      rw [div_pow, Real.sq_sqrt hcA.le] at hsq
      have h1 : ℓ ^ 2 < cA * L ^ 2 := by
        have := (div_lt_iff₀ hcA).mp hsq
        linarith
      rw [div_pow, mul_div_assoc', one_le_div (sq_pos_of_pos hℓ)]
      linarith
    obtain ⟨_, _, _, _, _, _, _, _, herr, hexp⟩ :=
      area_bound_uniform_encoding_exp_small_error hL hℓ hcap
    rw [herr] at hexp
    have hfl : 0 < diffusiveVarianceFloor L ℓ := by
      unfold diffusiveVarianceFloor
      positivity
    unfold uniformToDiffusiveRatio
    refine ⟨div_nonneg (by unfold uniformBinVariance; positivity) hfl.le, ?_⟩
    have hdiv := div_le_div_of_nonneg_right hexp hfl.le
    refine hdiv.trans_eq ?_
    unfold diffusiveVarianceFloor areaEntropyBits
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
    have harg : Real.log 4 * -(cA * (L / ℓ) ^ 2) = -(Real.log 4 * a * L ^ 2) := by
      dsimp [a]
      field_simp [hℓ.ne']
    rw [harg]
    field_simp [hL.ne', hℓ.ne', hl2.ne']
    ring
  have hLexp : Tendsto (fun L : ℝ => L * Real.exp (-(Real.log 4 * a * L ^ 2))) atTop (𝓝 0) := by
    have hc : 0 < Real.log 4 * a := mul_pos (Real.log_pos (by norm_num)) ha
    have hdom : ∀ᶠ L : ℝ in atTop,
        0 ≤ L * Real.exp (-(Real.log 4 * a * L ^ 2)) ∧
        L * Real.exp (-(Real.log 4 * a * L ^ 2)) ≤ (Real.log 4 * a)⁻¹ * L⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      refine ⟨mul_nonneg hL.le (Real.exp_pos _).le, ?_⟩
      have hex : Real.log 4 * a * L ^ 2 ≤ Real.exp (Real.log 4 * a * L ^ 2) := by
        linarith [Real.add_one_le_exp (Real.log 4 * a * L ^ 2)]
      have hpos : 0 < Real.log 4 * a * L ^ 2 := by positivity
      have hinv : Real.exp (-(Real.log 4 * a * L ^ 2)) ≤ (Real.log 4 * a * L ^ 2)⁻¹ := by
        rw [Real.exp_neg]
        exact inv_anti₀ hpos hex
      calc L * Real.exp (-(Real.log 4 * a * L ^ 2))
          ≤ L * (Real.log 4 * a * L ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hinv hL.le
        _ = (Real.log 4 * a)⁻¹ * L⁻¹ := by field_simp [hc.ne', hL.ne']
    have hlim : Tendsto (fun L : ℝ => (Real.log 4 * a)⁻¹ * L⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul (Real.log 4 * a)⁻¹
    exact squeeze_zero' (hdom.mono fun _ h => h.1) (hdom.mono fun _ h => h.2) hlim
  have hlim2 : Tendsto
      (fun L : ℝ => (6 / (Real.log 2 * ℓ)) * (L * Real.exp (-(Real.log 4 * a * L ^ 2))))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hLexp.const_mul (6 / (Real.log 2 * ℓ))
  exact squeeze_zero' (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2) hlim2

theorem cube_areaLimited_beats_diffusive_floor {L ℓ : ℝ} (hℓ : 0 < ℓ) (hL : 2 * ℓ ≤ L) :
    ∃ (M : ℕ) (_ : NeZero M), AreaLimited (Fin M) ℓ L ∧
      meanSquareError L (equalCells M L) (midpoint M L) < diffusiveVarianceFloor L ℓ := by
  have hLpos : 0 < L := by linarith
  obtain ⟨M, hM, hlim, herr⟩ := areaLimited_allows_small_error hLpos hℓ
  refine ⟨M, hM, hlim, herr.trans_lt ?_⟩
  unfold diffusiveVarianceFloor cubeEntropy
  have hx : 2 ≤ L / ℓ := by rwa [le_div_iff₀ hℓ]
  have hu : 0 ≤ 3 * (L / ℓ) ^ 2 := by positivity
  have hexp_ge : 1 + 3 * (L / ℓ) ^ 2 + (3 * (L / ℓ) ^ 2) ^ 2 / 2 ≤
      Real.exp (3 * (L / ℓ) ^ 2) := by
    have h := Real.sum_le_exp_of_nonneg hu 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, pow_zero, div_one, zero_add, pow_one, Nat.mul_one] at h
    linarith
  have hcube : 2 * (6 * L ^ 2 / (4 * ℓ ^ 2)) = 3 * (L / ℓ) ^ 2 := by
    field_simp [hℓ.ne']
    ring
  rw [hcube, Real.exp_neg, ← div_eq_mul_inv, div_div,
    div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 3) (Real.exp_pos _))]
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h36 : 36 * (L / ℓ) < Real.exp (3 * (L / ℓ) ^ 2) := by
    have hx2 : 4 ≤ (L / ℓ) ^ 2 := by nlinarith
    have hx4 : 8 * (L / ℓ) ≤ (L / ℓ) ^ 4 := by nlinarith
    nlinarith
  have hstep : 6 * (L / ℓ) < Real.log 2 * Real.exp (3 * (L / ℓ) ^ 2) := by
    nlinarith [Real.exp_pos (3 * (L / ℓ) ^ 2)]
  have hmul := mul_lt_mul_of_pos_left hstep (mul_pos hLpos hℓ)
  have h1 : L * ℓ * (6 * (L / ℓ)) = 6 * L ^ 2 := by field_simp [hℓ.ne']
  have h2 : L * ℓ * (Real.log 2 * Real.exp (3 * (L / ℓ) ^ 2)) =
      Real.log 2 * (L * ℓ) * Real.exp (3 * (L / ℓ) ^ 2) := by ring
  linarith

theorem area_limit_no_arrow_to_diffusive_blur {cA L ℓ : ℝ}
    (hcA : 0 < cA) (hℓ : 0 < ℓ) (hL2 : 2 * ℓ ≤ L)
    (hcap : 2 ≤ areaEntropyBits cA L ℓ) (hlin : 4 ≤ cA * (L / ℓ)) :
    (∃ p x : Fin 1 → ℝ, IsPositionDistribution L p x ∧
      shannonBits p ≤ areaEntropyBits cA L ℓ ∧ posVar p x = 0 ∧
      posVar p x < diffusiveVarianceFloor L ℓ) ∧
    (∃ (B : ℕ), BitAreaLimited (Fin B → Bool) cA L ℓ ∧
      ∃ (record : ℝ → (Fin B → Bool)) (estimate : (Fin B → Bool) → ℝ),
        Measurable record ∧
        meanSquareError L record estimate < diffusiveVarianceFloor L ℓ) ∧
    (∃ (M : ℕ) (_ : NeZero M), AreaLimited (Fin M) ℓ L ∧
      meanSquareError L (equalCells M L) (midpoint M L) < diffusiveVarianceFloor L ℓ) := by
  have hL : 0 < L := by linarith
  have hzero := area_bound_allows_zero_blur hcA hL hℓ ⟨le_rfl, hL.le⟩
  obtain ⟨hbit, record, estimate, hmeas, _, hlt⟩ :=
    area_bound_uniform_encoding_beats_diffusive_floor hL hℓ hcap hlin
  exact ⟨⟨fun _ => 1, fun _ => 0, hzero.1, hzero.2.2.1, hzero.2.2.2.1, hzero.2.2.2.2.1⟩,
    ⟨⌊areaEntropyBits cA L ℓ⌋₊, hbit, record, estimate, hmeas, hlt⟩,
    cube_areaLimited_beats_diffusive_floor hℓ hL2⟩

end AreaBoundNoGo

section TemporalAutocorrelationAndPSD

def boxcarKernel (σ τL s : ℝ) : ℝ :=
  if s ∈ Icc 0 τL then σ / Real.sqrt τL else 0

def boxcarAutocorr (σ τL τ : ℝ) : ℝ :=
  ∫ s : ℝ, boxcarKernel σ τL s * boxcarKernel σ τL (s + τ)

def triangularAutocorr (σsq τL τ : ℝ) : ℝ :=
  σsq * max 0 (1 - |τ| / τL)

def oneSidedPSD (C : ℝ → ℝ) (f : ℝ) : ℝ :=
  2 * ∫ τ : ℝ, C τ * Real.cos (2 * Real.pi * f * τ)

def sincSqPSD (σsq τL f : ℝ) : ℝ :=
  2 * σsq * τL * Real.sinc (Real.pi * f * τL) ^ 2

theorem boxcarAutocorr_eq_triangular (σ : ℝ) {τL : ℝ} (hτ : 0 < τL) (τ : ℝ) :
    boxcarAutocorr σ τL τ = triangularAutocorr (σ ^ 2) τL τ := by
  unfold boxcarAutocorr triangularAutocorr
  have hprod : ∀ s : ℝ, boxcarKernel σ τL s * boxcarKernel σ τL (s + τ) =
      (Icc (max 0 (-τ)) (min τL (τL - τ))).indicator (fun _ => σ ^ 2 / τL) s := by
    intro s
    unfold boxcarKernel
    by_cases hmem : s ∈ Icc (max 0 (-τ)) (min τL (τL - τ))
    · have h1 : s ∈ Icc 0 τL :=
        ⟨le_trans (le_max_left 0 (-τ)) hmem.1, le_trans hmem.2 (min_le_left τL (τL - τ))⟩
      have h2 : s + τ ∈ Icc 0 τL :=
        ⟨by linarith [le_trans (le_max_right 0 (-τ)) hmem.1],
         by linarith [le_trans hmem.2 (min_le_right τL (τL - τ))]⟩
      simp only [hmem, indicator_of_mem, h1, h2, ite_true]
      rw [← mul_div_mul_comm, ← sq, Real.mul_self_sqrt hτ.le]
    · rw [indicator_of_notMem hmem]
      by_cases h1 : s ∈ Icc 0 τL
      · have h2 : s + τ ∉ Icc 0 τL := by
          intro h2
          apply hmem
          exact ⟨max_le h1.1 (by linarith [h2.1]), le_min h1.2 (by linarith [h2.2])⟩
        simp [h1, h2]
      · simp [h1]
  simp_rw [hprod]
  rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul]
  by_cases habs : |τ| ≤ τL
  · have hle : max 0 (-τ) ≤ min τL (τL - τ) := by
      rcases abs_le.mp habs with ⟨hlo, hhi⟩
      exact max_le (le_min hτ.le (by linarith)) (le_min (by linarith) (by linarith))
    have hdiff : min τL (τL - τ) - max 0 (-τ) = τL - |τ| := by
      rcases le_total 0 τ with h0 | h0
      · rw [abs_of_nonneg h0, max_eq_left (by linarith), min_eq_right (by linarith), sub_zero]
      · rw [abs_of_nonpos h0, max_eq_right (by linarith), min_eq_left (by linarith)]
    rw [Real.volume_real_Icc_of_le hle, hdiff,
      max_eq_right (sub_nonneg.mpr ((div_le_one hτ).mpr habs))]
    field_simp [hτ.ne']
  · push Not at habs
    have hempty : Icc (max 0 (-τ)) (min τL (τL - τ)) = ∅ := by
      rw [Icc_eq_empty_iff]
      rcases lt_or_ge 0 τ with h0 | h0
      · rw [abs_of_pos h0] at habs
        rw [max_eq_left (by linarith), min_eq_right (by linarith)]
        linarith
      · rw [abs_of_nonpos h0] at habs
        rw [max_eq_right (by linarith), min_eq_left (by linarith)]
        linarith
    rw [hempty, measureReal_empty, zero_mul,
      max_eq_left (sub_nonpos.mpr ((one_le_div hτ).mpr habs.le)), mul_zero]

theorem boxcarKernel_shifted_inner_eq_triangular (σ : ℝ) {τL : ℝ} (hτ : 0 < τL) (t₁ t₂ : ℝ) :
    (∫ s : ℝ, boxcarKernel σ τL (t₁ - s) * boxcarKernel σ τL (t₂ - s)) =
      triangularAutocorr (σ ^ 2) τL (t₁ - t₂) := by
  have hsub : (∫ s : ℝ, boxcarKernel σ τL (t₁ - s) * boxcarKernel σ τL (t₂ - s)) =
      ∫ u : ℝ, boxcarKernel σ τL u * boxcarKernel σ τL (u + (t₂ - t₁)) := by
    have h1 := MeasureTheory.integral_sub_left_eq_self
      (fun u : ℝ => boxcarKernel σ τL u * boxcarKernel σ τL (u + (t₂ - t₁))) volume t₁
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    dsimp only
    have harg : t₁ - s + (t₂ - t₁) = t₂ - s := by ring
    rw [harg]
  rw [hsub]
  change boxcarAutocorr σ τL (t₂ - t₁) = triangularAutocorr (σ ^ 2) τL (t₁ - t₂)
  rw [boxcarAutocorr_eq_triangular σ hτ (t₂ - t₁)]
  unfold triangularAutocorr
  rw [abs_sub_comm]

theorem boxcarAutocorr_zero (σ : ℝ) {τL : ℝ} (hτ : 0 < τL) :
    boxcarAutocorr σ τL 0 = σ ^ 2 := by
  rw [boxcarAutocorr_eq_triangular σ hτ 0]
  unfold triangularAutocorr
  simp

theorem boxcarAutocorr_even (σ : ℝ) {τL : ℝ} (hτ : 0 < τL) (τ : ℝ) :
    boxcarAutocorr σ τL (-τ) = boxcarAutocorr σ τL τ := by
  rw [boxcarAutocorr_eq_triangular σ hτ (-τ), boxcarAutocorr_eq_triangular σ hτ τ]
  unfold triangularAutocorr
  rw [abs_neg]

theorem boxcarAutocorr_bounds (σ : ℝ) {τL : ℝ} (hτ : 0 < τL) (τ : ℝ) :
    0 ≤ boxcarAutocorr σ τL τ ∧ boxcarAutocorr σ τL τ ≤ σ ^ 2 := by
  rw [boxcarAutocorr_eq_triangular σ hτ τ]
  unfold triangularAutocorr
  refine ⟨mul_nonneg (sq_nonneg σ) (le_max_left _ _), ?_⟩
  have hle1 : max 0 (1 - |τ| / τL) ≤ 1 :=
    max_le zero_le_one (by linarith [div_nonneg (abs_nonneg τ) hτ.le])
  nlinarith [sq_nonneg σ]

private theorem continuous_triangularAutocorr (σsq τL : ℝ) :
    Continuous (triangularAutocorr σsq τL) := by
  unfold triangularAutocorr
  fun_prop

private theorem triangularAutocorr_eq_zero_of_gt (σsq : ℝ) {τL τ : ℝ}
    (hτ : 0 < τL) (hgt : τL < |τ|) :
    triangularAutocorr σsq τL τ = 0 := by
  unfold triangularAutocorr
  rw [max_eq_left (sub_nonpos.mpr ((one_le_div hτ).mpr hgt.le)), mul_zero]

private theorem triangularAutocorr_hasCompactSupport (σsq : ℝ) {τL : ℝ} (hτ : 0 < τL) :
    HasCompactSupport (triangularAutocorr σsq τL) := by
  refine HasCompactSupport.of_support_subset_isCompact isCompact_Icc (K := Icc (-τL) τL) ?_
  intro τ hτne
  rw [Function.mem_support] at hτne
  by_contra hnot
  apply hτne
  have hgt : τL < |τ| := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with hlt | hgt
    · rw [abs_of_neg (by linarith)]
      linarith
    · rw [abs_of_pos (by linarith)]
      exact hgt
  exact triangularAutocorr_eq_zero_of_gt σsq hτ hgt

private theorem integral_triangle_cos_half {τL f : ℝ} (hτ : 0 < τL) :
    (∫ τ in (0 : ℝ)..τL, (1 - τ / τL) * Real.cos (2 * Real.pi * f * τ)) =
      τL / 2 * Real.sinc (Real.pi * f * τL) ^ 2 := by
  by_cases hf : f = 0
  · subst hf
    simp only [mul_zero, zero_mul, Real.cos_zero, mul_one, Real.sinc_zero, one_pow]
    have hF : ∀ τ ∈ uIcc (0 : ℝ) τL,
        HasDerivAt (fun u : ℝ => u - u ^ 2 / (2 * τL)) (1 - τ / τL) τ := fun τ _ => by
      have h1 := hasDerivAt_id' τ
      have h2 := ((hasDerivAt_id' τ).pow 2).div_const (2 * τL)
      refine (h1.sub h2).congr_deriv ?_
      field_simp [hτ.ne']
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous fun τ : ℝ => 1 - τ / τL).intervalIntegrable 0 τL)]
    field_simp [hτ.ne']
    ring
  · set ω : ℝ := 2 * Real.pi * f with hωdef
    have hω : ω ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hf
    let G : ℝ → ℝ := fun u =>
      (1 - u / τL) * Real.sin (ω * u) / ω - Real.cos (ω * u) / (τL * ω ^ 2)
    have hG : ∀ u ∈ uIcc (0 : ℝ) τL,
        HasDerivAt G ((1 - u / τL) * Real.cos (ω * u)) u := fun u _ => by
      have hlin : HasDerivAt (fun t : ℝ => ω * t) ω u := by
        simpa only [mul_one] using (hasDerivAt_id' u).const_mul ω
      have h1 : HasDerivAt (fun t : ℝ => 1 - t / τL) (-(1 / τL)) u := by
        have h := (hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id' u).div_const τL)
        refine h.congr_deriv ?_
        ring
      have h2 : HasDerivAt (fun t : ℝ => Real.sin (ω * t)) (Real.cos (ω * u) * ω) u :=
        hlin.sin
      have h3 : HasDerivAt (fun t : ℝ => Real.cos (ω * t)) (-Real.sin (ω * u) * ω) u :=
        hlin.cos
      have hA := (h1.mul h2).div_const ω
      have hB := h3.div_const (τL * ω ^ 2)
      refine (hA.sub hB).congr_deriv ?_
      field_simp [hτ.ne', hω]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
      ((by fun_prop : Continuous fun u : ℝ =>
        (1 - u / τL) * Real.cos (ω * u)).intervalIntegrable 0 τL)]
    dsimp [G]
    rw [div_self hτ.ne', sub_self, zero_mul, zero_div, zero_sub, mul_zero, Real.sin_zero,
      mul_zero, zero_div, Real.cos_zero, zero_sub, sub_neg_eq_add]
    have hhalf : ω * τL = 2 * (Real.pi * f * τL) := by dsimp [ω]; ring
    rw [hhalf, Real.cos_two_mul']
    have harg : Real.pi * f * τL ≠ 0 :=
      mul_ne_zero (mul_ne_zero Real.pi_ne_zero hf) hτ.ne'
    rw [Real.sinc_of_ne_zero harg]
    have hcs := Real.sin_sq_add_cos_sq (Real.pi * f * τL)
    dsimp [ω]
    field_simp [hτ.ne', Real.pi_ne_zero, hf]
    nlinarith

theorem wienerKhinchin_triangular_eq_sincSq (σsq : ℝ) {τL : ℝ} (hτ : 0 < τL) (f : ℝ) :
    oneSidedPSD (triangularAutocorr σsq τL) f = sincSqPSD σsq τL f := by
  unfold oneSidedPSD sincSqPSD
  have hsupp : ∀ τ : ℝ, τ ∉ Icc (-τL) τL →
      triangularAutocorr σsq τL τ * Real.cos (2 * Real.pi * f * τ) = 0 := by
    intro τ hnot
    have hgt : τL < |τ| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with hlt | hgt
      · rw [abs_of_neg (by linarith)]
        linarith
      · rw [abs_of_pos (by linarith)]
        exact hgt
    rw [triangularAutocorr_eq_zero_of_gt σsq hτ hgt, zero_mul]
  have hind : (fun τ : ℝ => triangularAutocorr σsq τL τ * Real.cos (2 * Real.pi * f * τ)) =
      (Icc (-τL) τL).indicator
        (fun τ : ℝ => triangularAutocorr σsq τL τ * Real.cos (2 * Real.pi * f * τ)) := by
    funext τ
    by_cases hmem : τ ∈ Icc (-τL) τL
    · simp [hmem]
    · simp [hmem, hsupp τ hmem]
  have hint_eq : (∫ τ : ℝ, triangularAutocorr σsq τL τ * Real.cos (2 * Real.pi * f * τ)) =
      ∫ τ in (-τL)..τL, triangularAutocorr σsq τL τ * Real.cos (2 * Real.pi * f * τ) := by
    conv_lhs => rw [hind]
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]
  rw [hint_eq]
  have hcont : Continuous
      (fun τ : ℝ => triangularAutocorr σsq τL τ * Real.cos (2 * Real.pi * f * τ)) :=
    (continuous_triangularAutocorr σsq τL).mul (by fun_prop)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-τL) 0) (hcont.intervalIntegrable 0 τL)]
  have hleft : (∫ τ in (-τL)..0, triangularAutocorr σsq τL τ * Real.cos (2 * Real.pi * f * τ)) =
      ∫ τ in (0 : ℝ)..τL, triangularAutocorr σsq τL τ * Real.cos (2 * Real.pi * f * τ) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun τ : ℝ => triangularAutocorr σsq τL τ * Real.cos (2 * Real.pi * f * τ))
      (a := -τL) (b := 0)
    simp only [neg_zero, neg_neg] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    unfold triangularAutocorr
    rw [abs_neg, mul_neg, Real.cos_neg]
  rw [hleft]
  have hpos_eq : (∫ τ in (0 : ℝ)..τL,
      triangularAutocorr σsq τL τ * Real.cos (2 * Real.pi * f * τ)) =
      σsq * ∫ τ in (0 : ℝ)..τL, (1 - τ / τL) * Real.cos (2 * Real.pi * f * τ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ hmem => ?_
    rw [uIcc_of_le hτ.le] at hmem
    unfold triangularAutocorr
    rw [abs_of_nonneg hmem.1, max_eq_right (sub_nonneg.mpr ((div_le_one hτ).mpr hmem.2)),
      mul_assoc]
  rw [hpos_eq, integral_triangle_cos_half hτ]
  ring

theorem wienerKhinchin_boxcar_eq_sincSq (σ : ℝ) {τL : ℝ} (hτ : 0 < τL) (f : ℝ) :
    oneSidedPSD (boxcarAutocorr σ τL) f = sincSqPSD (σ ^ 2) τL f := by
  have heq : boxcarAutocorr σ τL = triangularAutocorr (σ ^ 2) τL :=
    funext fun τ => boxcarAutocorr_eq_triangular σ hτ τ
  rw [heq]
  exact wienerKhinchin_triangular_eq_sincSq (σ ^ 2) hτ f

theorem sincSqPSD_zero (σsq τL : ℝ) :
    sincSqPSD σsq τL 0 = 2 * σsq * τL := by
  simp [sincSqPSD]

theorem sincSqPSD_of_ne_zero (σsq : ℝ) {τL f : ℝ} (hτ : 0 < τL) (hf : f ≠ 0) :
    Real.pi * f * τL ≠ 0 ∧
    sincSqPSD σsq τL f =
      2 * σsq * τL * (Real.sin (Real.pi * f * τL) / (Real.pi * f * τL)) ^ 2 := by
  have harg : Real.pi * f * τL ≠ 0 :=
    mul_ne_zero (mul_ne_zero Real.pi_ne_zero hf) hτ.ne'
  refine ⟨harg, ?_⟩
  unfold sincSqPSD
  rw [Real.sinc_of_ne_zero harg]

private theorem abs_sinc_le_one (x : ℝ) : |Real.sinc x| ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [Real.sinc_of_ne_zero hx, abs_div, div_le_one (abs_pos.mpr hx)]
    exact Real.abs_sin_le_abs

private theorem sinc_sq_le_two_div_one_add_sq (x : ℝ) :
    Real.sinc x ^ 2 ≤ 2 / (1 + x ^ 2) := by
  have hpos : 0 < 1 + x ^ 2 := by positivity
  rw [le_div_iff₀ hpos]
  by_cases hx : |x| ≤ 1
  · have hx2 : x ^ 2 ≤ 1 := by nlinarith [abs_le.mp hx]
    have hs1 : Real.sinc x ^ 2 ≤ 1 := by
      nlinarith [abs_le.mp (abs_sinc_le_one x)]
    nlinarith [sq_nonneg (Real.sinc x)]
  · push Not at hx
    have hne : x ≠ 0 := fun h => by rw [h, abs_zero] at hx; linarith
    rw [Real.sinc_of_ne_zero hne, div_pow]
    have hx2 : 1 < x ^ 2 := by
      have := sq_abs x
      nlinarith
    have hsin : Real.sin x ^ 2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.cos x)]
    have hx2pos : 0 < x ^ 2 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hx2pos]
    nlinarith

theorem sincSqPSD_continuous_and_bounds {σsq τL : ℝ} (hσ : 0 ≤ σsq) (hτ : 0 < τL) :
    Continuous (sincSqPSD σsq τL) ∧
    Tendsto (sincSqPSD σsq τL) (𝓝 0) (𝓝 (2 * σsq * τL)) ∧
    (∀ f : ℝ, 0 ≤ sincSqPSD σsq τL f ∧ sincSqPSD σsq τL f ≤ 2 * σsq * τL) ∧
    (∀ f : ℝ, sincSqPSD σsq τL (-f) = sincSqPSD σsq τL f) := by
  have hcont : Continuous (sincSqPSD σsq τL) := by
    unfold sincSqPSD
    have hc1 : Continuous (fun f : ℝ => Real.pi * f * τL) := by fun_prop
    exact continuous_const.mul ((Real.continuous_sinc.comp hc1).pow 2)
  have htend : Tendsto (sincSqPSD σsq τL) (𝓝 0) (𝓝 (2 * σsq * τL)) := by
    simpa [sincSqPSD_zero] using hcont.tendsto 0
  have hbounds : ∀ f : ℝ, 0 ≤ sincSqPSD σsq τL f ∧ sincSqPSD σsq τL f ≤ 2 * σsq * τL := by
    intro f
    unfold sincSqPSD
    have hs1 : Real.sinc (Real.pi * f * τL) ^ 2 ≤ 1 := by
      nlinarith [abs_le.mp (abs_sinc_le_one (Real.pi * f * τL))]
    have hcoeff : 0 ≤ 2 * σsq * τL := by positivity
    refine ⟨mul_nonneg hcoeff (sq_nonneg _), ?_⟩
    nlinarith
  have heven : ∀ f : ℝ, sincSqPSD σsq τL (-f) = sincSqPSD σsq τL f := by
    intro f
    unfold sincSqPSD
    have harg : Real.pi * -f * τL = -(Real.pi * f * τL) := by ring
    rw [harg]
    by_cases h0 : Real.pi * f * τL = 0
    · simp [h0]
    · rw [Real.sinc_of_ne_zero (neg_ne_zero.mpr h0), Real.sinc_of_ne_zero h0, Real.sin_neg,
        neg_div_neg_eq]
  exact ⟨hcont, htend, hbounds, heven⟩

theorem sincSqPSD_zero_crossings (σsq : ℝ) {τL : ℝ} (hτ : 0 < τL) (k : ℤ) (hk : k ≠ 0) :
    sincSqPSD σsq τL ((k : ℝ) / τL) = 0 := by
  unfold sincSqPSD
  have harg : Real.pi * ((k : ℝ) / τL) * τL = (k : ℝ) * Real.pi := by
    field_simp [hτ.ne']
  have hne : (k : ℝ) * Real.pi ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Real.pi_ne_zero
  rw [harg, Real.sinc_of_ne_zero hne, Real.sin_int_mul_pi, zero_div, zero_pow two_ne_zero, mul_zero]

theorem sincSqPSD_eq_zero_iff {σsq τL : ℝ} (hσ : 0 < σsq) (hτ : 0 < τL) (f : ℝ) :
    sincSqPSD σsq τL f = 0 ↔ ∃ k : ℤ, k ≠ 0 ∧ f = (k : ℝ) / τL := by
  constructor
  · intro hz
    unfold sincSqPSD at hz
    have hc : 2 * σsq * τL ≠ 0 := by positivity
    have hs0 : Real.sinc (Real.pi * f * τL) = 0 := by
      rcases mul_eq_zero.mp hz with h | h
      · exact absurd h hc
      · exact sq_eq_zero_iff.mp h
    have hf0 : f ≠ 0 := by
      intro h
      rw [h, mul_zero, zero_mul, Real.sinc_zero] at hs0
      exact one_ne_zero hs0
    have harg : Real.pi * f * τL ≠ 0 := mul_ne_zero (mul_ne_zero Real.pi_ne_zero hf0) hτ.ne'
    rw [Real.sinc_of_ne_zero harg, div_eq_zero_iff] at hs0
    have hsin0 : Real.sin (Real.pi * f * τL) = 0 := hs0.resolve_right harg
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
    have hkne : k ≠ 0 := by
      intro h
      rw [h, Int.cast_zero, zero_mul] at hk
      exact harg hk.symm
    refine ⟨k, hkne, ?_⟩
    have hmul : f * τL = (k : ℝ) := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      apply mul_left_cancel₀ hpi
      linarith
    exact eq_div_of_mul_eq hτ.ne' hmul
  · rintro ⟨k, hk, rfl⟩
    exact sincSqPSD_zero_crossings σsq hτ k hk

theorem triangularAutocorr_fourier_eq (σsq : ℝ) {τL : ℝ} (hτ : 0 < τL) (f : ℝ) :
    𝓕 (fun τ : ℝ => (triangularAutocorr σsq τL τ : ℂ)) f =
      ((σsq * τL * Real.sinc (Real.pi * f * τL) ^ 2 : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hint_real : Integrable (triangularAutocorr σsq τL) :=
    (continuous_triangularAutocorr σsq τL).integrable_of_hasCompactSupport
      (triangularAutocorr_hasCompactSupport σsq hτ)
  have hre_int : Integrable (fun τ : ℝ =>
      triangularAutocorr σsq τL τ * Real.cos (2 * Real.pi * f * τ)) := by
    refine hint_real.norm.mono'
      (((continuous_triangularAutocorr σsq τL).mul (by fun_prop)).aestronglyMeasurable)
      (Eventually.of_forall fun τ => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    have hle := Real.abs_cos_le_one (2 * Real.pi * f * τ)
    nlinarith [abs_nonneg (triangularAutocorr σsq τL τ)]
  have him_int : Integrable (fun τ : ℝ =>
      -(triangularAutocorr σsq τL τ * Real.sin (2 * Real.pi * f * τ))) := by
    refine hint_real.norm.mono'
      (((continuous_triangularAutocorr σsq τL).mul (by fun_prop)).neg.aestronglyMeasurable)
      (Eventually.of_forall fun τ => ?_)
    rw [Real.norm_eq_abs, abs_neg, abs_mul, Real.norm_eq_abs]
    have hle := Real.abs_sin_le_one (2 * Real.pi * f * τ)
    nlinarith [abs_nonneg (triangularAutocorr σsq τL τ)]
  have hexp_eq : ∀ τ : ℝ,
      Complex.exp (((-2 * Real.pi * τ * f : ℝ) : ℂ) * Complex.I) •
          (triangularAutocorr σsq τL τ : ℂ) =
        ((triangularAutocorr σsq τL τ * Real.cos (2 * Real.pi * f * τ) : ℝ) : ℂ) +
        Complex.I *
          ((-(triangularAutocorr σsq τL τ * Real.sin (2 * Real.pi * f * τ)) : ℝ) : ℂ) := by
    intro τ
    rw [smul_eq_mul, Complex.exp_mul_I]
    have hcos : Complex.cos ((-2 * Real.pi * τ * f : ℝ) : ℂ) =
        (Real.cos (2 * Real.pi * f * τ) : ℂ) := by
      rw [← Complex.ofReal_cos]
      congr 1
      have harg : -2 * Real.pi * τ * f = -(2 * Real.pi * f * τ) := by ring
      rw [harg, Real.cos_neg]
    have hsin : Complex.sin ((-2 * Real.pi * τ * f : ℝ) : ℂ) =
        -(Real.sin (2 * Real.pi * f * τ) : ℂ) := by
      rw [← Complex.ofReal_sin, ← Complex.ofReal_neg]
      congr 1
      have harg : -2 * Real.pi * τ * f = -(2 * Real.pi * f * τ) := by ring
      rw [harg, Real.sin_neg]
    rw [hcos, hsin]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg]
    ring
  simp_rw [hexp_eq, ← Complex.ofRealCLM_apply]
  rw [integral_add (Complex.ofRealCLM.integrable_comp hre_int)
      ((Complex.ofRealCLM.integrable_comp him_int).const_mul Complex.I),
    integral_const_mul, Complex.ofRealCLM.integral_comp_comm hre_int,
    Complex.ofRealCLM.integral_comp_comm him_int]
  have him_zero :
      (∫ τ : ℝ, -(triangularAutocorr σsq τL τ * Real.sin (2 * Real.pi * f * τ))) = 0 := by
    have hneg := MeasureTheory.integral_neg_eq_self
      (fun τ : ℝ => -(triangularAutocorr σsq τL τ * Real.sin (2 * Real.pi * f * τ))) volume
    have hodd : (fun τ : ℝ =>
        -(triangularAutocorr σsq τL (-τ) * Real.sin (2 * Real.pi * f * -τ))) =
        fun τ : ℝ => -(-(triangularAutocorr σsq τL τ * Real.sin (2 * Real.pi * f * τ))) := by
      funext τ
      unfold triangularAutocorr
      rw [abs_neg, mul_neg, Real.sin_neg]
      ring
    rw [hodd, integral_neg] at hneg
    linarith
  have hre_val : (∫ τ : ℝ, triangularAutocorr σsq τL τ * Real.cos (2 * Real.pi * f * τ)) =
      σsq * τL * Real.sinc (Real.pi * f * τL) ^ 2 := by
    have hwk := wienerKhinchin_triangular_eq_sincSq σsq hτ f
    unfold oneSidedPSD sincSqPSD at hwk
    linarith
  rw [him_zero, hre_val]
  simp

private theorem integrable_sinc_sq_scaled {a : ℝ} (ha : a ≠ 0) :
    Integrable (fun f : ℝ => Real.sinc (a * f) ^ 2) := by
  have hdom : Integrable (fun f : ℝ => 2 * (1 + (a * f) ^ 2)⁻¹) :=
    (integrable_inv_one_add_sq.comp_mul_left' ha).const_mul 2
  refine hdom.mono'
    ((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2).aestronglyMeasurable
    (Eventually.of_forall fun f => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simpa [div_eq_mul_inv] using sinc_sq_le_two_div_one_add_sq (a * f)

theorem sincSqPSD_parseval_total_variance (σsq : ℝ) {τL : ℝ} (hτ : 0 < τL) :
    Integrable (sincSqPSD σsq τL) ∧
    (∫ f : ℝ, sincSqPSD σsq τL f) = 2 * σsq ∧
    (∫ f in Ioi (0 : ℝ), sincSqPSD σsq τL f) = σsq ∧
    (∫ f in Ici (0 : ℝ), sincSqPSD σsq τL f) = σsq := by
  have ha : Real.pi * τL ≠ 0 := mul_ne_zero Real.pi_ne_zero hτ.ne'
  have hsinc_int : Integrable (fun f : ℝ => Real.sinc (Real.pi * f * τL) ^ 2) := by
    have h := integrable_sinc_sq_scaled ha
    refine h.congr (Eventually.of_forall fun f => ?_)
    dsimp only
    have harg : Real.pi * τL * f = Real.pi * f * τL := by ring
    rw [harg]
  have hS_int : Integrable (sincSqPSD σsq τL) := by
    unfold sincSqPSD
    exact hsinc_int.const_mul (2 * σsq * τL)
  let k : ℝ → ℂ := fun τ => (triangularAutocorr σsq τL τ : ℂ)
  have hk_cont : Continuous k :=
    Complex.continuous_ofReal.comp (continuous_triangularAutocorr σsq τL)
  have hk_int : Integrable k :=
    Complex.ofRealCLM.integrable_comp
      ((continuous_triangularAutocorr σsq τL).integrable_of_hasCompactSupport
        (triangularAutocorr_hasCompactSupport σsq hτ))
  have hFk_eq : 𝓕 k = fun f : ℝ => ((σsq * τL * Real.sinc (Real.pi * f * τL) ^ 2 : ℝ) : ℂ) :=
    funext fun f => triangularAutocorr_fourier_eq σsq hτ f
  have hFk_int : Integrable (𝓕 k) := by
    rw [hFk_eq]
    exact Complex.ofRealCLM.integrable_comp (hsinc_int.const_mul (σsq * τL))
  have hinv := congrFun (hk_cont.fourierInv_fourier_eq hk_int hFk_int) 0
  rw [hFk_eq, Real.fourierInv_eq] at hinv
  have hzero : (∫ f : ℝ, (1 : ℂ) • ((σsq * τL * Real.sinc (Real.pi * f * τL) ^ 2 : ℝ) : ℂ)) =
      (σsq : ℂ) := by
    have hsimp : (fun f : ℝ =>
        𝐞 (0 * f) • ((σsq * τL * Real.sinc (Real.pi * f * τL) ^ 2 : ℝ) : ℂ)) =
        fun f : ℝ => (1 : ℂ) • ((σsq * τL * Real.sinc (Real.pi * f * τL) ^ 2 : ℝ) : ℂ) := by
      funext f
      simp
    have hk0 : k 0 = (σsq : ℂ) := by
      dsimp [k, triangularAutocorr]
      simp
    simpa [hsimp, hk0] using hinv
  simp only [one_smul] at hzero
  simp_rw [← Complex.ofRealCLM_apply] at hzero
  rw [Complex.ofRealCLM.integral_comp_comm (hsinc_int.const_mul (σsq * τL))] at hzero
  have hhalf_int : (∫ f : ℝ, σsq * τL * Real.sinc (Real.pi * f * τL) ^ 2) = σsq :=
    Complex.ofReal_injective (by simpa [Complex.ofRealCLM_apply] using hzero)
  have hfull : (∫ f : ℝ, sincSqPSD σsq τL f) = 2 * σsq := by
    have hrewrite : sincSqPSD σsq τL =
        fun f : ℝ => 2 * (σsq * τL * Real.sinc (Real.pi * f * τL) ^ 2) := by
      funext f
      unfold sincSqPSD
      ring
    rw [hrewrite, integral_const_mul, hhalf_int]
  have heven_f : ∀ f : ℝ, sincSqPSD σsq τL (-f) = sincSqPSD σsq τL f := fun f => by
    unfold sincSqPSD
    have harg : Real.pi * -f * τL = -(Real.pi * f * τL) := by ring
    rw [harg]
    by_cases h0 : Real.pi * f * τL = 0
    · simp [h0]
    · rw [Real.sinc_of_ne_zero (neg_ne_zero.mpr h0), Real.sinc_of_ne_zero h0, Real.sin_neg,
        neg_div_neg_eq]
  have hIio_eq_Ioi : (∫ f in Iio (0 : ℝ), sincSqPSD σsq τL f) =
      ∫ f in Ioi (0 : ℝ), sincSqPSD σsq τL f := by
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_neg_eq_self ((Ioi (0 : ℝ)).indicator (sincSqPSD σsq τL)) volume]
    refine integral_congr_ae (Eventually.of_forall fun f => ?_)
    dsimp only
    by_cases hf : f < 0
    · have h1 : f ∈ Iio (0 : ℝ) := hf
      have h2 : -f ∈ Ioi (0 : ℝ) := neg_pos.mpr hf
      rw [indicator_of_mem h1, indicator_of_mem h2, heven_f f]
    · have h1 : f ∉ Iio (0 : ℝ) := hf
      have h2 : -f ∉ Ioi (0 : ℝ) := by
        simp only [mem_Ioi, not_lt]
        linarith [not_lt.mp hf]
      rw [indicator_of_notMem h1, indicator_of_notMem h2]
  have hsplit : (∫ f : ℝ, sincSqPSD σsq τL f) =
      (∫ f in Iic (0 : ℝ), sincSqPSD σsq τL f) + (∫ f in Ioi (0 : ℝ), sincSqPSD σsq τL f) :=
    (intervalIntegral.integral_Iic_add_Ioi hS_int.integrableOn hS_int.integrableOn).symm
  rw [integral_Iic_eq_integral_Iio, hIio_eq_Ioi] at hsplit
  have hIoi : (∫ f in Ioi (0 : ℝ), sincSqPSD σsq τL f) = σsq := by linarith
  have hIci : (∫ f in Ici (0 : ℝ), sincSqPSD σsq τL f) = σsq := by
    rw [integral_Ici_eq_integral_Ioi, hIoi]
  exact ⟨hS_int, hfull, hIoi, hIci⟩

theorem boxcar_parseval_total_variance (σ : ℝ) {τL : ℝ} (hτ : 0 < τL) :
    (∫ f in Ioi (0 : ℝ), oneSidedPSD (boxcarAutocorr σ τL) f) = σ ^ 2 := by
  have heq : oneSidedPSD (boxcarAutocorr σ τL) = sincSqPSD (σ ^ 2) τL :=
    funext fun f => wienerKhinchin_boxcar_eq_sincSq σ hτ f
  rw [heq]
  exact (sincSqPSD_parseval_total_variance (σ ^ 2) hτ).2.2.1

end TemporalAutocorrelationAndPSD

section L21InterferometerBridgeAndScaling

def roundTripTime (L c : ℝ) : ℝ :=
  2 * L / c

def lowFreqCutoff (τL : ℝ) : ℝ :=
  1 / (2 * τL)

def diffusiveDCPSDFloor (L ℓ c : ℝ) : ℝ :=
  2 * Real.log 2 / 9 * (L ^ 2 * ℓ / c)

def diffusiveBandPSDFloor (L ℓ c : ℝ) : ℝ :=
  8 * Real.log 2 / (9 * Real.pi ^ 2) * (L ^ 2 * ℓ / c)

theorem two_div_pi_le_sinc {x : ℝ} (hx : |x| ≤ Real.pi / 2) :
    0 < Real.pi ∧ 2 / Real.pi ≤ Real.sinc x := by
  refine ⟨Real.pi_pos, ?_⟩
  by_cases h0 : x = 0
  · subst h0
    rw [Real.sinc_zero, div_le_one Real.pi_pos]
    linarith [Real.two_le_pi]
  · rw [Real.sinc_of_ne_zero h0]
    rcases lt_or_gt_of_ne h0 with hlt | hgt
    · have hy0 : 0 < -x := neg_pos.mpr hlt
      have hy1 : -x ≤ Real.pi / 2 := by rwa [abs_of_neg hlt] at hx
      have hsin := Real.mul_le_sin hy0.le hy1
      rw [Real.sin_neg] at hsin
      have hpos : Real.sin x / x = (-Real.sin x) / (-x) := by rw [neg_div_neg_eq]
      rw [hpos, le_div_iff₀ hy0]
      linarith
    · have hy1 : x ≤ Real.pi / 2 := by rwa [abs_of_pos hgt] at hx
      have hsin := Real.mul_le_sin hgt.le hy1
      rwa [le_div_iff₀ hgt]

theorem sincSqPSD_low_freq_stability {σsq τL f : ℝ}
    (hσ : 0 ≤ σsq) (hτ : 0 < τL) (hf : |f| ≤ lowFreqCutoff τL) :
    0 < Real.pi ^ 2 ∧
    4 / Real.pi ^ 2 * sincSqPSD σsq τL 0 ≤ sincSqPSD σsq τL f := by
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  refine ⟨hpi2, ?_⟩
  have harg : |Real.pi * f * τL| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hτ, mul_assoc]
    unfold lowFreqCutoff at hf
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hf hτ.le) Real.pi_pos.le
    refine hmul.trans_eq ?_
    field_simp [hτ.ne']
  have hsinc := (two_div_pi_le_sinc harg).2
  have hsq : 4 / Real.pi ^ 2 ≤ Real.sinc (Real.pi * f * τL) ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 / Real.pi) hsinc 2
    refine le_trans ?_ h
    rw [div_pow]
    norm_num
  rw [sincSqPSD_zero]
  unfold sincSqPSD
  nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * σsq * τL) (sub_nonneg.mpr hsq)]

theorem diffusive_boxcar_interferometer_psd_bounds {L ℓ c σ : ℝ}
    (hL : 0 < L) (hℓ : 0 < ℓ) (hc : 0 < c) (hσ : diffusiveVarianceFloor L ℓ ≤ σ ^ 2) :
    0 < roundTripTime L c ∧
    diffusiveDCPSDFloor L ℓ c ≤ oneSidedPSD (boxcarAutocorr σ (roundTripTime L c)) 0 ∧
    (∀ f : ℝ, |f| ≤ lowFreqCutoff (roundTripTime L c) →
      diffusiveBandPSDFloor L ℓ c ≤ oneSidedPSD (boxcarAutocorr σ (roundTripTime L c)) f) ∧
    (∫ f in Ioi (0 : ℝ), oneSidedPSD (boxcarAutocorr σ (roundTripTime L c)) f) = σ ^ 2 := by
  have hτ : 0 < roundTripTime L c := by
    unfold roundTripTime
    positivity
  have hdc : diffusiveDCPSDFloor L ℓ c ≤ oneSidedPSD (boxcarAutocorr σ (roundTripTime L c)) 0 := by
    rw [wienerKhinchin_boxcar_eq_sincSq σ hτ 0, sincSqPSD_zero]
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hσ (by norm_num : (0 : ℝ) ≤ 2)) hτ.le
    refine le_trans ?_ hmul
    unfold diffusiveDCPSDFloor diffusiveVarianceFloor roundTripTime
    have hpi : c ≠ 0 := hc.ne'
    have heq : 2 * Real.log 2 / 9 * (L ^ 2 * ℓ / c) =
        2 * (Real.log 2 / 18 * (L * ℓ)) * (2 * L / c) := by
      field_simp [hpi]
      ring
    exact le_of_eq heq
  have hband : ∀ f : ℝ, |f| ≤ lowFreqCutoff (roundTripTime L c) →
      diffusiveBandPSDFloor L ℓ c ≤ oneSidedPSD (boxcarAutocorr σ (roundTripTime L c)) f := by
    intro f hf
    rw [wienerKhinchin_boxcar_eq_sincSq σ hτ f]
    have hstab := (sincSqPSD_low_freq_stability (sq_nonneg σ) hτ hf).2
    rw [← wienerKhinchin_boxcar_eq_sincSq σ hτ 0] at hstab
    have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    have hmul := mul_le_mul_of_nonneg_left hdc (by positivity : (0 : ℝ) ≤ 4 / Real.pi ^ 2)
    refine le_trans ?_ (hmul.trans hstab)
    unfold diffusiveBandPSDFloor diffusiveDCPSDFloor
    have heq : 8 * Real.log 2 / (9 * Real.pi ^ 2) * (L ^ 2 * ℓ / c) =
        4 / Real.pi ^ 2 * (2 * Real.log 2 / 9 * (L ^ 2 * ℓ / c)) := by
      field_simp [Real.pi_ne_zero, hc.ne']
      ring
    exact le_of_eq heq
  have hparseval := boxcar_parseval_total_variance σ hτ
  exact ⟨hτ, hdc, hband, hparseval⟩

theorem l21_blind_cells_to_interferometer_psd {S : Type*} [Fintype S]
    {ℓ L δ c σ : ℝ} {n : ℕ}
    (hS : AreaLimited S ℓ L) (hL : 0 < L) (hδ : 0 < δ) (hc : 0 < c)
    (bits : (Fin n → Bool) → S) (hbits : Function.Injective bits)
    (hcover : L ^ 3 ≤ n * (δ ^ 2 * ℓ)) (estimate : Unit → ℝ)
    (hvar : meanSquareError δ (fun _ => ()) estimate ≤ σ ^ 2) :
    diffusiveVarianceFloor L ℓ ≤ σ ^ 2 ∧
    diffusiveDCPSDFloor L ℓ c ≤ oneSidedPSD (boxcarAutocorr σ (roundTripTime L c)) 0 ∧
    (∀ f : ℝ, |f| ≤ lowFreqCutoff (roundTripTime L c) →
      diffusiveBandPSDFloor L ℓ c ≤ oneSidedPSD (boxcarAutocorr σ (roundTripTime L c)) f) ∧
    (∫ f in Ioi (0 : ℝ), oneSidedPSD (boxcarAutocorr σ (roundTripTime L c)) f) = σ ^ 2 := by
  have hfloor : diffusiveVarianceFloor L ℓ ≤ σ ^ 2 :=
    (transverse_cell_width_error_ge hS hL hδ bits hbits hcover estimate).trans hvar
  obtain ⟨_, hdc, hband, hparseval⟩ :=
    diffusive_boxcar_interferometer_psd_bounds hL hS.1 hc hfloor
  exact ⟨hfloor, hdc, hband, hparseval⟩

theorem interferometer_refutes_diffusive_boxcar_model {L ℓ c σ f S_obs B_exp : ℝ}
    (hL : 0 < L) (hℓ : 0 < ℓ) (hc : 0 < c)
    (hσ : diffusiveVarianceFloor L ℓ ≤ σ ^ 2)
    (hf : |f| ≤ lowFreqCutoff (roundTripTime L c))
    (hB : B_exp ≤ diffusiveBandPSDFloor L ℓ c) (hobs : S_obs < B_exp) :
    S_obs < oneSidedPSD (boxcarAutocorr σ (roundTripTime L c)) f ∧
    ¬ (oneSidedPSD (boxcarAutocorr σ (roundTripTime L c)) f ≤ S_obs) := by
  have hband := (diffusive_boxcar_interferometer_psd_bounds hL hℓ hc hσ).2.2.1 f hf
  have hlt : S_obs < oneSidedPSD (boxcarAutocorr σ (roundTripTime L c)) f :=
    lt_of_lt_of_le (hobs.trans_le hB) hband
  exact ⟨hlt, not_le.mpr hlt⟩

theorem interferometer_refutes_blind_cell_boxcar_model {S : Type*} [Fintype S]
    {ℓ L δ c σ f S_obs B_exp : ℝ} {n : ℕ}
    (hS : AreaLimited S ℓ L) (hL : 0 < L) (hδ : 0 < δ) (hc : 0 < c)
    (bits : (Fin n → Bool) → S) (hbits : Function.Injective bits)
    (hcover : L ^ 3 ≤ n * (δ ^ 2 * ℓ)) (estimate : Unit → ℝ)
    (hvar : meanSquareError δ (fun _ => ()) estimate ≤ σ ^ 2)
    (hf : |f| ≤ lowFreqCutoff (roundTripTime L c))
    (hB : B_exp ≤ diffusiveBandPSDFloor L ℓ c) (hobs : S_obs < B_exp) :
    S_obs < oneSidedPSD (boxcarAutocorr σ (roundTripTime L c)) f ∧
    ¬ (oneSidedPSD (boxcarAutocorr σ (roundTripTime L c)) f ≤ S_obs) := by
  have hfloor : diffusiveVarianceFloor L ℓ ≤ σ ^ 2 :=
    (transverse_cell_width_error_ge hS hL hδ bits hbits hcover estimate).trans hvar
  exact interferometer_refutes_diffusive_boxcar_model hL hS.1 hc hfloor hf hB hobs

def planckVariance (ℓ : ℝ) : ℝ :=
  ℓ ^ 2

def karolyhazyVariance (L ℓ : ℝ) : ℝ :=
  L ^ ((2 : ℝ) / 3) * ℓ ^ ((4 : ℝ) / 3)

def hoganVariance (L ℓ : ℝ) : ℝ :=
  L * ℓ

theorem planck_karolyhazy_hogan_scaling_hierarchy {L ℓ : ℝ} (hℓ : 0 < ℓ) (hL : ℓ < L) :
    planckVariance ℓ < karolyhazyVariance L ℓ ∧
    karolyhazyVariance L ℓ < hoganVariance L ℓ ∧
    karolyhazyVariance L ℓ ^ 3 = (L * ℓ ^ 2) ^ 2 := by
  have hLpos : 0 < L := hℓ.trans hL
  have hKpos : 0 < karolyhazyVariance L ℓ := by
    unfold karolyhazyVariance
    exact mul_pos (Real.rpow_pos_of_pos hLpos _) (Real.rpow_pos_of_pos hℓ _)
  have hKcube : karolyhazyVariance L ℓ ^ 3 = (L * ℓ ^ 2) ^ 2 := by
    unfold karolyhazyVariance
    rw [mul_pow, ← Real.rpow_natCast (L ^ ((2 : ℝ) / 3)) 3,
      ← Real.rpow_natCast (ℓ ^ ((4 : ℝ) / 3)) 3,
      ← Real.rpow_mul hLpos.le, ← Real.rpow_mul hℓ.le]
    norm_num
    ring
  have hlt1 : planckVariance ℓ < karolyhazyVariance L ℓ := by
    refine (pow_lt_pow_iff_left₀ (by unfold planckVariance; positivity) hKpos.le
      (by norm_num : 3 ≠ 0)).mp ?_
    rw [hKcube]
    unfold planckVariance
    have hsq : ℓ ^ 2 < L ^ 2 := pow_lt_pow_left₀ hL hℓ.le two_ne_zero
    have h4 : 0 < ℓ ^ 4 := pow_pos hℓ 4
    have hmul := mul_lt_mul_of_pos_right hsq h4
    linarith [show (ℓ ^ 2) ^ 3 = ℓ ^ 2 * ℓ ^ 4 by ring,
      show (L * ℓ ^ 2) ^ 2 = L ^ 2 * ℓ ^ 4 by ring]
  have hlt2 : karolyhazyVariance L ℓ < hoganVariance L ℓ := by
    refine (pow_lt_pow_iff_left₀ hKpos.le (by unfold hoganVariance; positivity)
      (by norm_num : 3 ≠ 0)).mp ?_
    rw [hKcube]
    unfold hoganVariance
    have hmul := mul_lt_mul_of_pos_left hL (mul_pos (pow_pos hLpos 2) (pow_pos hℓ 3))
    linarith [show (L * ℓ ^ 2) ^ 2 = L ^ 2 * ℓ ^ 3 * ℓ by ring,
      show (L * ℓ) ^ 3 = L ^ 2 * ℓ ^ 3 * L by ring]
  exact ⟨hlt1, hlt2, hKcube⟩

theorem holographic_interferometer_concrete_witness :
    let L : ℝ := 40
    let ℓ : ℝ := 1
    let c : ℝ := 1
    let cA : ℝ := 1
    (∃ p x : Fin 1 → ℝ, IsPositionDistribution L p x ∧
      shannonBits p = 0 ∧ posVar p x = 0 ∧ posVar p x < diffusiveVarianceFloor L ℓ) ∧
    (BitAreaLimited (Fin 1600 → Bool) cA L ℓ ∧
      ∃ (record : ℝ → (Fin 1600 → Bool)) (estimate : (Fin 1600 → Bool) → ℝ),
        Measurable record ∧
        meanSquareError L record estimate < diffusiveVarianceFloor L ℓ) ∧
    (∃ σ : ℝ, 0 < σ ∧ σ ^ 2 = diffusiveVarianceFloor L ℓ ∧
      oneSidedPSD (boxcarAutocorr σ (roundTripTime L c)) 0 = diffusiveDCPSDFloor L ℓ c ∧
      oneSidedPSD (boxcarAutocorr σ (roundTripTime L c)) (1 / 80) = 0 ∧
      (∫ f in Ioi (0 : ℝ), oneSidedPSD (boxcarAutocorr σ (roundTripTime L c)) f) =
        diffusiveVarianceFloor L ℓ ∧
      ¬ (oneSidedPSD (boxcarAutocorr σ (roundTripTime L c)) 0 ≤
        diffusiveBandPSDFloor L ℓ c / 2)) ∧
    (planckVariance ℓ < karolyhazyVariance L ℓ ∧
      karolyhazyVariance L ℓ < hoganVariance L ℓ) := by
  intro L ℓ c cA
  have hL : 0 < L := by norm_num [L]
  have hℓ : 0 < ℓ := by norm_num [ℓ]
  have hc : 0 < c := by norm_num [c]
  have hcA : 0 < cA := by norm_num [cA]
  have hfl_pos : 0 < diffusiveVarianceFloor L ℓ := by
    unfold diffusiveVarianceFloor
    have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  let σ : ℝ := Real.sqrt (diffusiveVarianceFloor L ℓ)
  have hσpos : 0 < σ := Real.sqrt_pos.mpr hfl_pos
  have hσsq : σ ^ 2 = diffusiveVarianceFloor L ℓ := Real.sq_sqrt hfl_pos.le
  have hτ : roundTripTime L c = 80 := by norm_num [roundTripTime, L, c]
  have hτpos : 0 < roundTripTime L c := by linarith
  have hzero := area_bound_allows_zero_blur hcA hL hℓ ⟨le_rfl, hL.le⟩
  have hcap : 2 ≤ areaEntropyBits cA L ℓ := by norm_num [areaEntropyBits, cA, L, ℓ]
  have hlin : 4 ≤ cA * (L / ℓ) := by norm_num [cA, L, ℓ]
  have hB : ⌊areaEntropyBits cA L ℓ⌋₊ = 1600 := by
    have heq : areaEntropyBits cA L ℓ = ((1600 : ℕ) : ℝ) := by
      norm_num [areaEntropyBits, cA, L, ℓ]
    rw [heq, Nat.floor_natCast]
  have huni := area_bound_uniform_encoding_beats_diffusive_floor hL hℓ hcap hlin
  dsimp only at huni
  rw [hB] at huni
  obtain ⟨hbit, record, estimate, hmeas, _, hlt⟩ := huni
  have hdc : oneSidedPSD (boxcarAutocorr σ (roundTripTime L c)) 0 = diffusiveDCPSDFloor L ℓ c := by
    rw [wienerKhinchin_boxcar_eq_sincSq σ hτpos 0, sincSqPSD_zero, hσsq]
    unfold diffusiveDCPSDFloor diffusiveVarianceFloor roundTripTime
    norm_num [L, ℓ, c]
    ring
  have hnull : oneSidedPSD (boxcarAutocorr σ (roundTripTime L c)) (1 / 80) = 0 := by
    rw [wienerKhinchin_boxcar_eq_sincSq σ hτpos (1 / 80)]
    have h1 : (1 / 80 : ℝ) = ((1 : ℤ) : ℝ) / roundTripTime L c := by rw [hτ]; norm_num
    rw [h1]
    exact sincSqPSD_zero_crossings (σ ^ 2) hτpos 1 one_ne_zero
  have hparseval : (∫ f in Ioi (0 : ℝ), oneSidedPSD (boxcarAutocorr σ (roundTripTime L c)) f) =
      diffusiveVarianceFloor L ℓ := by
    rw [boxcar_parseval_total_variance σ hτpos, hσsq]
  have hhier := planck_karolyhazy_hogan_scaling_hierarchy hℓ (by norm_num [L, ℓ] : ℓ < L)
  have hrefute : ¬ (oneSidedPSD (boxcarAutocorr σ (roundTripTime L c)) 0 ≤
      diffusiveBandPSDFloor L ℓ c / 2) := by
    have hband_pos : 0 < diffusiveBandPSDFloor L ℓ c := by
      unfold diffusiveBandPSDFloor
      have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hpi : 0 < Real.pi := Real.pi_pos
      positivity
    have h0cut : |(0 : ℝ)| ≤ lowFreqCutoff (roundTripTime L c) := by
      unfold lowFreqCutoff
      rw [abs_zero]
      positivity
    have href := interferometer_refutes_diffusive_boxcar_model hL hℓ hc hσsq.ge h0cut
      le_rfl (by linarith : diffusiveBandPSDFloor L ℓ c / 2 < diffusiveBandPSDFloor L ℓ c)
    exact href.2
  exact ⟨⟨fun _ => 1, fun _ => 0, hzero.1, hzero.2.1, hzero.2.2.2.1, hzero.2.2.2.2.1⟩,
    ⟨hbit, record, estimate, hmeas, hlt⟩,
    ⟨σ, hσpos, hσsq, hdc, hnull, hparseval, hrefute⟩,
    ⟨hhier.1, hhier.2.1⟩⟩

end L21InterferometerBridgeAndScaling

assert_pure_kernel shannonBits_pointMass
assert_pure_kernel shannonBits_uniform_pow_two
assert_pure_kernel area_bound_allows_zero_blur
assert_pure_kernel area_bound_uniform_encoding_exp_small_error
assert_pure_kernel area_bound_uniform_encoding_beats_diffusive_floor
assert_pure_kernel area_bound_uniform_ratio_tendsto_zero
assert_pure_kernel cube_areaLimited_beats_diffusive_floor
assert_pure_kernel area_limit_no_arrow_to_diffusive_blur
assert_pure_kernel boxcarAutocorr_eq_triangular
assert_pure_kernel boxcarKernel_shifted_inner_eq_triangular
assert_pure_kernel boxcarAutocorr_zero
assert_pure_kernel boxcarAutocorr_even
assert_pure_kernel boxcarAutocorr_bounds
assert_pure_kernel wienerKhinchin_triangular_eq_sincSq
assert_pure_kernel wienerKhinchin_boxcar_eq_sincSq
assert_pure_kernel sincSqPSD_zero
assert_pure_kernel sincSqPSD_of_ne_zero
assert_pure_kernel sincSqPSD_continuous_and_bounds
assert_pure_kernel sincSqPSD_zero_crossings
assert_pure_kernel sincSqPSD_eq_zero_iff
assert_pure_kernel triangularAutocorr_fourier_eq
assert_pure_kernel sincSqPSD_parseval_total_variance
assert_pure_kernel boxcar_parseval_total_variance
assert_pure_kernel two_div_pi_le_sinc
assert_pure_kernel sincSqPSD_low_freq_stability
assert_pure_kernel diffusive_boxcar_interferometer_psd_bounds
assert_pure_kernel l21_blind_cells_to_interferometer_psd
assert_pure_kernel interferometer_refutes_diffusive_boxcar_model
assert_pure_kernel interferometer_refutes_blind_cell_boxcar_model
assert_pure_kernel planck_karolyhazy_hogan_scaling_hierarchy
assert_pure_kernel holographic_interferometer_concrete_witness

end PhysProof.Gravity.HolographicInterferometerNoise
