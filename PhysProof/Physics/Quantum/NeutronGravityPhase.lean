import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import PhysProof.Util.AssertPureKernel

/-! Neutron gravity — phase, mass ratio and finite-speed correction — Derives the rectangular two-arm phase from constant-momentum path integrals and an explicit energy balance. -/

set_option linter.style.longLine false

namespace PhysProof.NeutronGravityPhase

noncomputable def segmentPhase (momentum length hbar : ℝ) : ℝ :=
  (∫ _x in (0 : ℝ)..length, momentum) / hbar

noncomputable def rectangularPhase (mi length lowerSpeed upperSpeed hbar : ℝ) : ℝ :=
  segmentPhase (mi * lowerSpeed) length hbar -
    segmentPhase (mi * upperSpeed) length hbar

theorem rectangularPhase_eq (mi length v u hbar : ℝ) :
    rectangularPhase mi length v u hbar = mi * (v - u) * length / hbar := by
  simp only [rectangularPhase, segmentPhase, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul]
  ring

noncomputable def leadingPhase (mg g area speed hbar : ℝ) : ℝ :=
  mg * g * area / (hbar * speed)

noncomputable def speedCorrection (v u : ℝ) : ℝ := 2 * v / (v + u)

theorem rectangularPhase_from_energy
    (mi mg g length height v u hbar : ℝ)
    (hv : v ≠ 0) (hsum : v + u ≠ 0) (hh : hbar ≠ 0)
    (henergy : mi * v ^ 2 / 2 - mi * u ^ 2 / 2 = mg * g * height) :
    rectangularPhase mi length v u hbar =
      leadingPhase mg g (length * height) v hbar * speedCorrection v u := by
  rw [rectangularPhase_eq]
  unfold leadingPhase speedCorrection
  field_simp
  nlinarith [congrArg (fun x : ℝ => 2 * length * x) henergy]

noncomputable def energyFraction (v u : ℝ) : ℝ := (v ^ 2 - u ^ 2) / v ^ 2

theorem speedCorrection_bounds {v u eta : ℝ}
    (hv : 0 < v) (hu : 0 ≤ u) (huv : u ≤ v)
    (heta : energyFraction v u ≤ eta) :
    1 ≤ speedCorrection v u ∧ speedCorrection v u ≤ 1 + eta := by
  have hs : 0 < v + u := by linarith
  have hv2 : 0 < v ^ 2 := sq_pos_of_pos hv
  constructor
  · unfold speedCorrection
    apply (le_div_iff₀ hs).2
    linarith
  · have hbase : speedCorrection v u ≤ 1 + energyFraction v u := by
      unfold speedCorrection energyFraction
      apply (div_le_iff₀ hs).2
      have heq : (1 + (v ^ 2 - u ^ 2) / v ^ 2) * (v + u) =
          ((2 * v ^ 2 - u ^ 2) * (v + u)) / v ^ 2 := by
        field_simp
        ring
      rw [heq, le_div_iff₀ hv2]
      have hp : 0 ≤ u * (v - u) * (2 * v + u) :=
        mul_nonneg (mul_nonneg hu (sub_nonneg.mpr huv)) (by linarith)
      nlinarith [hp]
    linarith

theorem energyFraction_from_energy
    (mi mg g height v u : ℝ) (hmi : mi ≠ 0) (hv : v ≠ 0)
    (henergy : mi * v ^ 2 / 2 - mi * u ^ 2 / 2 = mg * g * height) :
    energyFraction v u = 2 * mg * g * height / (mi * v ^ 2) := by
  unfold energyFraction
  field_simp
  nlinarith [henergy]

noncomputable def deBroglieSpeed (mi wavelength h : ℝ) : ℝ := h / (mi * wavelength)

noncomputable def wavelengthPhase (mi mg g area wavelength h : ℝ) : ℝ :=
  2 * Real.pi * mi * mg * g * area * wavelength / h ^ 2

theorem leadingPhase_deBroglie (mi mg g area wavelength h : ℝ)
    (hmi : mi ≠ 0) (hlam : wavelength ≠ 0) (hh : h ≠ 0) :
    leadingPhase mg g area (deBroglieSpeed mi wavelength h) (h / (2 * Real.pi)) =
      wavelengthPhase mi mg g area wavelength h := by
  unfold leadingPhase deBroglieSpeed wavelengthPhase
  field_simp

theorem wavelengthPhase_reference_pos {mi g area wavelength h : ℝ}
    (hmi : 0 < mi) (hg : 0 < g) (ha : 0 < area)
    (hlam : 0 < wavelength) (hh : 0 < h) :
    0 < wavelengthPhase mi mi g area wavelength h := by
  unfold wavelengthPhase
  positivity

theorem wavelengthPhase_ratio (mi mg g area wavelength h : ℝ)
    (hmi : mi ≠ 0)
    (href : wavelengthPhase mi mi g area wavelength h ≠ 0) :
    wavelengthPhase mi mg g area wavelength h /
      wavelengthPhase mi mi g area wavelength h = mg / mi := by
  apply (div_eq_iff href).2
  unfold wavelengthPhase
  field_simp

theorem rectangularPhase_ratio_from_energy
    (mi mg g length height v u hbar wavelength h : ℝ)
    (hmi : mi ≠ 0) (hlam : wavelength ≠ 0) (hh : h ≠ 0)
    (hv : v ≠ 0) (hsum : v + u ≠ 0) (hhbar : hbar ≠ 0)
    (hkin : v = deBroglieSpeed mi wavelength h)
    (hplanck : hbar = h / (2 * Real.pi))
    (henergy : mi * v ^ 2 / 2 - mi * u ^ 2 / 2 = mg * g * height)
    (href : wavelengthPhase mi mi g (length * height) wavelength h ≠ 0) :
    rectangularPhase mi length v u hbar /
        wavelengthPhase mi mi g (length * height) wavelength h =
      mg / mi * speedCorrection v u := by
  rw [rectangularPhase_from_energy _ _ _ _ _ _ _ _ hv hsum hhbar henergy,
    hkin, hplanck, leadingPhase_deBroglie _ _ _ _ _ _ hmi hlam hh,
    mul_div_right_comm, wavelengthPhase_ratio _ _ _ _ _ _ hmi href]

theorem observed_ratio (mi mg g area wavelength h factor delta : ℝ)
    (hmi : mi ≠ 0)
    (href : wavelengthPhase mi mi g area wavelength h ≠ 0) :
    (wavelengthPhase mi mg g area wavelength h * factor + delta) /
      wavelengthPhase mi mi g area wavelength h =
      mg / mi * factor + delta / wavelengthPhase mi mi g area wavelength h := by
  rw [add_div, mul_div_right_comm, wavelengthPhase_ratio _ _ _ _ _ _ hmi href]

theorem ratio_mem_of_bounded_offset {ratio offset observed lo hi epsilon : ℝ}
    (hmodel : observed = ratio + offset) (hobs : observed ∈ Set.Icc lo hi)
    (hoffset : |offset| ≤ epsilon) :
    ratio ∈ Set.Icc (lo - epsilon) (hi + epsilon) := by
  rcases hobs with ⟨hl, hh⟩
  rcases abs_le.mp hoffset with ⟨hel, heh⟩
  constructor <;> linarith

theorem mass_ratio_bounds_with_correction
    {ratio factor offset observed lo hi eta epsilon : ℝ}
    (hratio : 0 ≤ ratio) (heta : 0 ≤ eta)
    (hfactor : 1 ≤ factor ∧ factor ≤ 1 + eta)
    (hmodel : observed = ratio * factor + offset)
    (hobs : observed ∈ Set.Icc lo hi) (hoffset : |offset| ≤ epsilon) :
    ratio ∈ Set.Icc ((lo - epsilon) / (1 + eta)) (hi + epsilon) := by
  have hb := ratio_mem_of_bounded_offset hmodel hobs hoffset
  have hlow : ratio ≤ ratio * factor := by
    simpa using mul_le_mul_of_nonneg_left hfactor.1 hratio
  have hhigh : ratio * factor ≤ ratio * (1 + eta) :=
    mul_le_mul_of_nonneg_left hfactor.2 hratio
  constructor
  · apply (div_le_iff₀ (by linarith : 0 < 1 + eta)).2
    linarith [hb.1]
  · linarith [hb.2]

theorem unbounded_offset_nonidentifiable (ratio observed : ℝ) :
    ∃ offset : ℝ, observed = ratio + offset := by
  exact ⟨observed - ratio, by ring⟩

theorem wavelengthPhase_zero_area (mi mg g wavelength h : ℝ) :
    wavelengthPhase mi mg g 0 wavelength h = 0 := by simp [wavelengthPhase]

theorem wavelengthPhase_zero_gravity (mi mg area wavelength h : ℝ) :
    wavelengthPhase mi mg 0 area wavelength h = 0 := by simp [wavelengthPhase]

theorem wavelengthPhase_reverse_area (mi mg g area wavelength h : ℝ) :
    wavelengthPhase mi mg g (-area) wavelength h =
      -wavelengthPhase mi mg g area wavelength h := by
  unfold wavelengthPhase
  ring

example : speedCorrection 2 1 = (4 : ℝ) / 3 := by norm_num [speedCorrection]
example : energyFraction 2 1 = (3 : ℝ) / 4 := by norm_num [energyFraction]
example : ¬ speedCorrection 2 1 ≤ (1 : ℝ) := by norm_num [speedCorrection]

example : (1 : ℝ) * 2001 ^ 2 / 2 - 1 * 2000 ^ 2 / 2 = 1 * (4001 / 2) * 1 ∧
    energyFraction 2001 2000 ≤ (1 : ℝ) / 1000 := by
  norm_num [energyFraction]

theorem declared_model_inputs_inhabited :
    deBroglieSpeed 1 (2 * Real.pi / 2001) (2 * Real.pi) = 2001 ∧
    (2 * Real.pi) / (2 * Real.pi) = 1 ∧
    (1 : ℝ) * 2001 ^ 2 / 2 - 1 * 2000 ^ 2 / 2 = 1 * (4001 / 2) * 1 ∧
    0 < 2 * Real.pi / 2001 ∧
    0 < wavelengthPhase 1 1 (4001 / 2) (1 * 1) (2 * Real.pi / 2001) (2 * Real.pi) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold deBroglieSpeed
    field_simp
  · exact div_self (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  · norm_num
  · positivity
  · apply wavelengthPhase_reference_pos <;> positivity

assert_pure_kernel rectangularPhase_from_energy
assert_pure_kernel speedCorrection_bounds
assert_pure_kernel energyFraction_from_energy
assert_pure_kernel leadingPhase_deBroglie
assert_pure_kernel wavelengthPhase_ratio
assert_pure_kernel rectangularPhase_ratio_from_energy
assert_pure_kernel observed_ratio
assert_pure_kernel ratio_mem_of_bounded_offset
assert_pure_kernel mass_ratio_bounds_with_correction
assert_pure_kernel unbounded_offset_nonidentifiable
assert_pure_kernel wavelengthPhase_zero_area
assert_pure_kernel wavelengthPhase_zero_gravity
assert_pure_kernel wavelengthPhase_reverse_area
assert_pure_kernel declared_model_inputs_inhabited

end PhysProof.NeutronGravityPhase
