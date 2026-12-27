import PhysProof.Foundations.InformationTheory.PositionFromBits
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Position Noise from an Area Limit — The limit alone allows an exponentially small error. If each cell holds a bit and readout is blind inside it, both assumed, ℓ-deep cells give √(ℓL), cubes ∛(ℓ²L). No interferometer prediction. -/

noncomputable section

open PhysProof.InformationTheory.PositionFromBits

namespace PhysProof.Gravity.AreaLimitPositionNoise

def cubeEntropy (planck L : ℝ) : ℝ := 6 * L ^ 2 / (4 * planck ^ 2)

def AreaLimited (S : Type*) [Fintype S] (planck L : ℝ) : Prop :=
  0 < planck ∧ (Fintype.card S : ℝ) ≤ Real.exp (cubeEntropy planck L)

theorem error_ge_of_areaLimited {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {planck L : ℝ} (hS : AreaLimited S planck L) (hL : 0 < L)
    (record : ℝ → S) (hrecord : Measurable record) (estimate : S → ℝ) :
    L ^ 2 / 12 * Real.exp (-(2 * cubeEntropy planck L)) ≤ meanSquareError L record estimate := by
  have hne : Nonempty S := ⟨record 0⟩
  have hM : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  refine le_trans ?_ ((div_le_iff₀' (by positivity)).mpr
    (meanSquareError_ge hL record hrecord estimate))
  have h1 : (Fintype.card S : ℝ) ^ 2 ≤ Real.exp (2 * cubeEntropy planck L) := by
    refine (pow_le_pow_left₀ hM.le hS.2 2).trans_eq ?_
    rw [← Real.exp_natCast_mul]
    norm_num
  rw [Real.exp_neg, ← div_eq_mul_inv, div_div]
  exact div_le_div_of_nonneg_left (sq_nonneg L) (by positivity)
    (mul_le_mul_of_nonneg_left h1 (by norm_num))

theorem areaLimited_allows_small_error {planck L : ℝ} (hL : 0 < L) (hp : 0 < planck) :
    ∃ (M : ℕ) (_ : NeZero M), AreaLimited (Fin M) planck L ∧
      meanSquareError L (equalCells M L) (midpoint M L) ≤
        L ^ 2 / 3 * Real.exp (-(2 * cubeEntropy planck L)) := by
  set E := Real.exp (cubeEntropy planck L) with hE
  have h1 : 1 ≤ E := Real.one_le_exp (by unfold cubeEntropy; positivity)
  have hM1 : 1 ≤ ⌊E⌋₊ := (Nat.one_le_floor_iff _).mpr h1
  have : NeZero ⌊E⌋₊ := ⟨by omega⟩
  refine ⟨⌊E⌋₊, this, ⟨hp, by simpa using Nat.floor_le (by linarith : 0 ≤ E)⟩, ?_⟩
  rw [equalCells_attains _ hL]
  have h0 : (1 : ℝ) ≤ ⌊E⌋₊ := by exact_mod_cast hM1
  have h2 : E ≤ 2 * (⌊E⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one E]
  have h3 : Real.exp (-(2 * cubeEntropy planck L)) = (E ^ 2)⁻¹ := by
    rw [Real.exp_neg, hE, ← Real.exp_natCast_mul]
    norm_num
  have hE0 : 0 < E := by linarith
  rw [h3, ← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : E ^ 2 ≤ (2 * (⌊E⌋₊ : ℝ)) ^ 2 := pow_le_pow_left₀ hE0.le h2 2
  nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg L)]

theorem cell_volume_ge {S : Type*} [Fintype S] {planck L v : ℝ} (hS : AreaLimited S planck L)
    (hL : 0 < L) (hv : 0 < v) {n : ℕ} (bits : (Fin n → Bool) → S)
    (hbits : Function.Injective bits) (hcover : L ^ 3 ≤ n * v) :
    2 * Real.log 2 / 3 * (L * planck ^ 2) ≤ v := by
  have hp := hS.1
  have hcard : 2 ^ n ≤ Fintype.card S := by
    simpa using Fintype.card_le_of_injective bits hbits
  have hlog : (n : ℝ) * Real.log 2 ≤ 6 * L ^ 2 / (4 * planck ^ 2) := by
    rw [← Real.log_pow, Real.log_le_iff_le_exp (by positivity)]
    exact le_trans (by exact_mod_cast hcard) hS.2
  rw [le_div_iff₀ (by positivity)] at hlog
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : L ^ 3 * (Real.log 2 * (4 * planck ^ 2)) ≤ 6 * L ^ 2 * v := by
    calc L ^ 3 * (Real.log 2 * (4 * planck ^ 2))
        ≤ n * v * (Real.log 2 * (4 * planck ^ 2)) :=
          mul_le_mul_of_nonneg_right hcover (by positivity)
      _ = n * Real.log 2 * (4 * planck ^ 2) * v := by ring
      _ ≤ 6 * L ^ 2 * v := mul_le_mul_of_nonneg_right hlog hv.le
  have h2 : L ^ 2 * (2 * Real.log 2 / 3 * (L * planck ^ 2)) ≤ L ^ 2 * v := by linarith
  exact le_of_mul_le_mul_left h2 (by positivity)

theorem cubic_cell_width_error_ge {S : Type*} [Fintype S] {planck L δ : ℝ} (hS : AreaLimited S planck L)
    (hL : 0 < L) (hδ : 0 < δ) {n : ℕ} (bits : (Fin n → Bool) → S)
    (hbits : Function.Injective bits) (hcover : L ^ 3 ≤ n * δ ^ 3) (estimate : Unit → ℝ) :
    (2 * Real.log 2 / 3 * (L * planck ^ 2)) ^ 2 ≤
      (12 * meanSquareError δ (fun _ => ()) estimate) ^ 3 := by
  have h1 := cell_volume_ge hS hL (by positivity) bits hbits hcover
  have h2 := meanSquareError_ge hδ (fun _ => ()) measurable_const estimate
  simp only [Fintype.card_unit, Nat.cast_one, one_pow, mul_one] at h2
  have hp := hS.1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc (2 * Real.log 2 / 3 * (L * planck ^ 2)) ^ 2
      ≤ (δ ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    _ = (δ ^ 2) ^ 3 := by ring
    _ ≤ _ := pow_le_pow_left₀ (sq_nonneg δ) h2 3

theorem transverse_cell_width_error_ge {S : Type*} [Fintype S] {planck L δ : ℝ}
    (hS : AreaLimited S planck L) (hL : 0 < L) (hδ : 0 < δ) {n : ℕ}
    (bits : (Fin n → Bool) → S) (hbits : Function.Injective bits)
    (hcover : L ^ 3 ≤ n * (δ ^ 2 * planck)) (estimate : Unit → ℝ) :
    Real.log 2 / 18 * (L * planck) ≤ meanSquareError δ (fun _ => ()) estimate := by
  have hp := hS.1
  have h1 := cell_volume_ge hS hL (by positivity) bits hbits hcover
  have h2 := meanSquareError_ge hδ (fun _ => ()) measurable_const estimate
  simp only [Fintype.card_unit, Nat.cast_one, one_pow, mul_one] at h2
  have h3 : planck * (2 * Real.log 2 / 3 * (L * planck)) ≤ planck * δ ^ 2 := by linarith
  have h4 := le_of_mul_le_mul_left h3 hp
  linarith

theorem bits_hold_fine_record (n : ℕ) {L : ℝ} (hL : 0 < L) :
    ∃ (record : ℝ → (Fin n → Bool)) (estimate : (Fin n → Bool) → ℝ), Measurable record ∧
      meanSquareError L record estimate = L ^ 2 / (12 * ((2 : ℝ) ^ n) ^ 2) := by
  have : NeZero (2 ^ n) := ⟨by positivity⟩
  let e : Fin (2 ^ n) ≃ (Fin n → Bool) := (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨e ∘ equalCells (2 ^ n) L, midpoint (2 ^ n) L ∘ e.symm,
    (measurable_of_countable e).comp (measurable_equalCells _ _), ?_⟩
  simpa [meanSquareError] using equalCells_attains (2 ^ n) hL

theorem cells_do_not_force_noise :
    ∃ δ : ℝ, 0 < δ ∧ AreaLimited (Fin 34 → Bool) 1 4 ∧
      (4 : ℝ) ^ 3 ≤ (34 : ℕ) * (δ ^ 2 * 1) ∧
      ∃ (record : ℝ → (Fin 34 → Bool)) (estimate : (Fin 34 → Bool) → ℝ), Measurable record ∧
        meanSquareError 4 record estimate < Real.log 2 / 18 * (4 * 1) := by
  refine ⟨√(32 / 17), by positivity, ⟨one_pos, ?_⟩, ?_, ?_⟩
  · have h : cubeEntropy 1 4 = ((24 : ℕ) : ℝ) * 1 := by norm_num [cubeEntropy]
    rw [h, Real.exp_natCast_mul]
    calc ((Fintype.card (Fin 34 → Bool) : ℕ) : ℝ) = 2 ^ 34 := by simp; norm_num
      _ ≤ (2.7182818283 : ℝ) ^ 24 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le _
  · rw [Real.sq_sqrt (by norm_num)]
    norm_num
  · obtain ⟨r, e, hr, h⟩ := bits_hold_fine_record 34 (L := 4) (by norm_num)
    refine ⟨r, e, hr, ?_⟩
    rw [h]
    have := Real.log_two_gt_d9
    norm_num at *
    linarith

assert_pure_kernel error_ge_of_areaLimited
assert_pure_kernel areaLimited_allows_small_error
assert_pure_kernel cell_volume_ge
assert_pure_kernel cubic_cell_width_error_ge
assert_pure_kernel transverse_cell_width_error_ge
assert_pure_kernel cells_do_not_force_noise

end PhysProof.Gravity.AreaLimitPositionNoise
