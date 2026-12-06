import Mathlib.Tactic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import PhysProof.Physics.GUT.SymmetryBreaking
import PhysProof.Validation.ParticlePhysics.WBosonTest
import PhysProof.Validation.ParticlePhysics.HiggsTest
import PhysProof.Linter
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Electroweak Doublet Higgs Mechanism — First-principles SU(2)_L × U(1)_Y → U(1)_EM complex doublet Higgs mechanism, 4×4 gauge-boson mass-squared matrix. -/

set_option linter.style.longLine false

noncomputable section

open Matrix Complex

namespace PhysProof
namespace ElectroweakHiggs

abbrev HiggsDoublet : Type := Fin 2 → ℂ

def doubletNormSq (Φ : HiggsDoublet) : ℝ :=
  Complex.normSq (Φ 0) + Complex.normSq (Φ 1)

theorem doubletNormSq_nonneg (Φ : HiggsDoublet) : 0 ≤ doubletNormSq Φ :=
  add_nonneg (Complex.normSq_nonneg (Φ 0)) (Complex.normSq_nonneg (Φ 1))

theorem doubletNormSq_eq_zero_iff (Φ : HiggsDoublet) :
    doubletNormSq Φ = 0 ↔ Φ = 0 := by
  unfold doubletNormSq
  constructor
  · intro h
    have h0 : Complex.normSq (Φ 0) = 0 := by
      linarith [Complex.normSq_nonneg (Φ 0), Complex.normSq_nonneg (Φ 1)]
    have h1 : Complex.normSq (Φ 1) = 0 := by
      linarith [Complex.normSq_nonneg (Φ 0), Complex.normSq_nonneg (Φ 1)]
    funext i
    fin_cases i
    · exact Complex.normSq_eq_zero.mp h0
    · exact Complex.normSq_eq_zero.mp h1
  · intro h
    subst h
    simp

def electroweakPotential (μSq lam : ℝ) (Φ : HiggsDoublet) : ℝ :=
  -μSq * doubletNormSq Φ + lam * (doubletNormSq Φ) ^ 2

theorem electroweakPotential_complete_square (μSq lam : ℝ) (hlam : lam ≠ 0)
    (Φ : HiggsDoublet) :
    electroweakPotential μSq lam Φ =
      lam * (doubletNormSq Φ - μSq / (2 * lam)) ^ 2 - μSq ^ 2 / (4 * lam) := by
  unfold electroweakPotential
  field_simp [hlam]
  ring

def unitaryGaugeVEV (v : ℝ) : HiggsDoublet :=
  ![0, ((v / Real.sqrt 2 : ℝ) : ℂ)]

theorem doubletNormSq_unitaryGaugeVEV (v : ℝ) :
    doubletNormSq (unitaryGaugeVEV v) = v ^ 2 / 2 := by
  unfold doubletNormSq unitaryGaugeVEV
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    map_zero, zero_add, Complex.normSq_ofReal]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc
    (v / Real.sqrt 2) * (v / Real.sqrt 2)
      = v ^ 2 / (Real.sqrt 2 * Real.sqrt 2) := by ring
    _ = v ^ 2 / 2 := by rw [h2]

theorem electroweakPotential_min_at_unitaryGaugeVEV (μSq lam v : ℝ)
    (hlam : 0 < lam) (hμ : μSq = lam * v ^ 2) (Φ : HiggsDoublet) :
    electroweakPotential μSq lam (unitaryGaugeVEV v) ≤
      electroweakPotential μSq lam Φ := by
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  rw [electroweakPotential_complete_square μSq lam hlam_ne (unitaryGaugeVEV v),
      electroweakPotential_complete_square μSq lam hlam_ne Φ,
      doubletNormSq_unitaryGaugeVEV]
  have hvac : v ^ 2 / 2 - μSq / (2 * lam) = 0 := by
    rw [hμ]
    field_simp [hlam_ne]
    ring
  rw [hvac, sq, mul_zero, mul_zero, zero_sub]
  have hnonneg : 0 ≤ lam * (doubletNormSq Φ - μSq / (2 * lam)) ^ 2 :=
    mul_nonneg (le_of_lt hlam) (sq_nonneg _)
  linarith

theorem electroweakPotential_eq_min_iff (μSq lam v : ℝ)
    (hlam : 0 < lam) (hμ : μSq = lam * v ^ 2) (Φ : HiggsDoublet) :
    electroweakPotential μSq lam Φ =
      electroweakPotential μSq lam (unitaryGaugeVEV v) ↔
        doubletNormSq Φ = v ^ 2 / 2 := by
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  rw [electroweakPotential_complete_square μSq lam hlam_ne Φ,
      electroweakPotential_complete_square μSq lam hlam_ne (unitaryGaugeVEV v),
      doubletNormSq_unitaryGaugeVEV]
  have hvac : μSq / (2 * lam) = v ^ 2 / 2 := by
    rw [hμ]
    field_simp [hlam_ne]
  rw [hvac, sub_self]
  constructor
  · intro h
    have hsq : (doubletNormSq Φ - v ^ 2 / 2) ^ 2 = 0 := by
      nlinarith
    linarith [sq_eq_zero_iff.mp hsq]
  · intro h
    rw [h, sub_self]

def radialExcitation (v h : ℝ) : HiggsDoublet :=
  unitaryGaugeVEV (v + h)

def higgsMassSq (lam v : ℝ) : ℝ := 2 * lam * v ^ 2

def higgsMass (lam v : ℝ) : ℝ := Real.sqrt (2 * lam) * v

theorem higgsMass_sq (lam v : ℝ) (hlam : 0 ≤ lam) :
    higgsMass lam v ^ 2 = higgsMassSq lam v := by
  unfold higgsMass higgsMassSq
  rw [mul_pow, Real.sq_sqrt (by linarith)]

theorem electroweakPotential_radial_expansion (μSq lam v h : ℝ)
    (hμ : μSq = lam * v ^ 2) :
    electroweakPotential μSq lam (radialExcitation v h) -
      electroweakPotential μSq lam (unitaryGaugeVEV v) =
        (1 / 2) * higgsMassSq lam v * h ^ 2 + lam * v * h ^ 3 + (1 / 4) * lam * h ^ 4 := by
  unfold radialExcitation electroweakPotential higgsMassSq
  rw [doubletNormSq_unitaryGaugeVEV (v + h), doubletNormSq_unitaryGaugeVEV v, hμ]
  ring

def weakGen1 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, (1 / 2 : ℂ); (1 / 2 : ℂ), 0]

def weakGen2 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, (-Complex.I / 2 : ℂ); (Complex.I / 2 : ℂ), 0]

def weakGen3 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 / 2 : ℂ), 0; 0, (-1 / 2 : ℂ)]

def hyperchargeGen : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 / 2 : ℂ), 0; 0, (1 / 2 : ℂ)]

def electricChargeGen : Matrix (Fin 2) (Fin 2) ℂ :=
  weakGen3 + hyperchargeGen

theorem electricChargeGen_eq_diag :
    electricChargeGen = !![(1 : ℂ), 0; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [electricChargeGen, weakGen3, hyperchargeGen] <;> norm_num

def electroweakLieCombo (α1 α2 α3 β : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  α1 • weakGen1 + α2 • weakGen2 + α3 • weakGen3 + β • hyperchargeGen

theorem electricChargeGen_annihilates_vev (v : ℝ) :
    electricChargeGen.mulVec (unitaryGaugeVEV v) = 0 := by
  rw [electricChargeGen_eq_diag]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, unitaryGaugeVEV]

theorem annihilates_unitaryGaugeVEV_iff (v : ℝ) (hv : v ≠ 0) (α1 α2 α3 β : ℝ) :
    (electroweakLieCombo α1 α2 α3 β).mulVec (unitaryGaugeVEV v) = 0 ↔
      α1 = 0 ∧ α2 = 0 ∧ α3 = β := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [electroweakLieCombo, weakGen1, weakGen2, weakGen3, hyperchargeGen,
      unitaryGaugeVEV, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, mul_zero, add_zero, zero_add,
      Pi.zero_apply] at h0 h1
    have h0_re := congrArg Complex.re h0
    have h0_im := congrArg Complex.im h0
    have h1_re := congrArg Complex.re h1
    simp [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im] at h0_re h0_im h1_re
    refine ⟨h0_re.resolve_right hv, h0_im.resolve_right hv, ?_⟩
    have h1' := h1_re.resolve_right hv
    linarith
  · rintro ⟨rfl, rfl, rfl⟩
    ext i
    fin_cases i
    · simp [electroweakLieCombo, weakGen1, weakGen2, weakGen3, hyperchargeGen,
        unitaryGaugeVEV, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp only [electroweakLieCombo, weakGen1, weakGen2, weakGen3, hyperchargeGen,
        unitaryGaugeVEV, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Pi.zero_apply]
      ring

def gaugeCovariantAction (g g' v : ℝ) (A : Fin 4 → ℝ) : HiggsDoublet :=
  (electroweakLieCombo (g * A 0) (g * A 1) (g * A 2) (g' * A 3)).mulVec
    (unitaryGaugeVEV v)

def gaugeMassSqMatrix (g g' v : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j =>
    (v ^ 2 / 4) *
      match i, j with
      | 0, 0 => g ^ 2
      | 1, 1 => g ^ 2
      | 2, 2 => g ^ 2
      | 2, 3 => -g * g'
      | 3, 2 => -g * g'
      | 3, 3 => g' ^ 2
      | _, _ => 0

theorem gaugeMassSqMatrix_isSymm (g g' v : ℝ) :
    (gaugeMassSqMatrix g g' v).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.transpose_apply, gaugeMassSqMatrix]

theorem covariantAction_normSq_eq_quadraticForm (g g' v : ℝ) (A : Fin 4 → ℝ) :
    doubletNormSq (gaugeCovariantAction g g' v A) =
      (1 / 2) * dotProduct A ((gaugeMassSqMatrix g g' v).mulVec A) := by
  unfold doubletNormSq gaugeCovariantAction electroweakLieCombo
    weakGen1 weakGen2 weakGen3 hyperchargeGen unitaryGaugeVEV gaugeMassSqMatrix
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_four,
    Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add]
  have h2 : (v / Real.sqrt 2) * (v / Real.sqrt 2) = v ^ 2 / 2 := by
    have hsqrt : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc
      (v / Real.sqrt 2) * (v / Real.sqrt 2)
        = v ^ 2 / (Real.sqrt 2 * Real.sqrt 2) := by ring
      _ = v ^ 2 / 2 := by rw [hsqrt]
  rw [map_mul, map_mul, Complex.normSq_ofReal, h2]
  rw [Complex.normSq_apply, Complex.normSq_apply]
  simp [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im]
  ring

def neutralMassSqMatrix (g g' v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(v ^ 2 / 4) * g ^ 2, -(v ^ 2 / 4) * g * g';
     -(v ^ 2 / 4) * g * g', (v ^ 2 / 4) * g' ^ 2]

theorem det_neutralMassSqMatrix_eq_zero (g g' v : ℝ) :
    (neutralMassSqMatrix g g' v).det = 0 := by
  unfold neutralMassSqMatrix
  rw [Matrix.det_fin_two_of]
  ring

theorem trace_neutralMassSqMatrix (g g' v : ℝ) :
    (neutralMassSqMatrix g g' v).trace = (g ^ 2 + g' ^ 2) * v ^ 2 / 4 := by
  unfold neutralMassSqMatrix
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

def electroweakCoupling (g g' : ℝ) : ℝ :=
  Real.sqrt (g ^ 2 + g' ^ 2)

theorem electroweakCoupling_sq (g g' : ℝ) :
    electroweakCoupling g g' ^ 2 = g ^ 2 + g' ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg g) (sq_nonneg g'))

theorem electroweakCoupling_pos {g g' : ℝ} (h : g ≠ 0 ∨ g' ≠ 0) :
    0 < electroweakCoupling g g' := by
  unfold electroweakCoupling
  apply Real.sqrt_pos.mpr
  rcases h with hg | hg'
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hg) (sq_nonneg g')
  · exact add_pos_of_nonneg_of_pos (sq_nonneg g) (sq_pos_of_ne_zero hg')

def cosWeinberg (g g' : ℝ) : ℝ :=
  g / electroweakCoupling g g'

def sinWeinberg (g g' : ℝ) : ℝ :=
  g' / electroweakCoupling g g'

theorem cosWeinberg_sq_add_sinWeinberg_sq {g g' : ℝ} (h : g ≠ 0 ∨ g' ≠ 0) :
    cosWeinberg g g' ^ 2 + sinWeinberg g g' ^ 2 = 1 := by
  have hpos : electroweakCoupling g g' ≠ 0 := ne_of_gt (electroweakCoupling_pos h)
  unfold cosWeinberg sinWeinberg
  rw [div_pow, div_pow, ← add_div, electroweakCoupling_sq]
  exact div_self (by
    have := electroweakCoupling_sq g g'
    intro hzero
    rw [hzero] at this
    exact hpos (sq_eq_zero_iff.mp this))

def wMass (g v : ℝ) : ℝ := g * v / 2

def zMass (g g' v : ℝ) : ℝ := electroweakCoupling g g' * v / 2

def photonMass : ℝ := 0

def weinbergRotation (g g' : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j =>
    match i, j with
    | 0, 0 => 1
    | 1, 1 => 1
    | 2, 2 => cosWeinberg g g'
    | 2, 3 => sinWeinberg g g'
    | 3, 2 => -sinWeinberg g g'
    | 3, 3 => cosWeinberg g g'
    | _, _ => 0

def physicalGaugeMassSqMatrix (g g' v : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j =>
    match i, j with
    | 0, 0 => wMass g v ^ 2
    | 1, 1 => wMass g v ^ 2
    | 2, 2 => zMass g g' v ^ 2
    | 3, 3 => photonMass ^ 2
    | _, _ => 0

theorem weinbergRotation_transpose_mul_self {g g' : ℝ} (h : g ≠ 0 ∨ g' ≠ 0) :
    (weinbergRotation g g').transpose * weinbergRotation g g' = 1 := by
  have hpyth := cosWeinberg_sq_add_sinWeinberg_sq h
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [weinbergRotation, Matrix.transpose_apply] <;>
    nlinarith [hpyth]

theorem weinbergRotation_diagonalizes_gaugeMassSqMatrix
    {g g' : ℝ} (v : ℝ) (h : g ≠ 0 ∨ g' ≠ 0) :
    (weinbergRotation g g').transpose * gaugeMassSqMatrix g g' v * weinbergRotation g g' =
      physicalGaugeMassSqMatrix g g' v := by
  have hbar_pos : electroweakCoupling g g' ≠ 0 := ne_of_gt (electroweakCoupling_pos h)
  have hbar_sq : electroweakCoupling g g' ^ 2 = g ^ 2 + g' ^ 2 := electroweakCoupling_sq g g'
  have hz_sq : zMass g g' v ^ 2 = (g ^ 2 + g' ^ 2) * v ^ 2 / 4 := by
    unfold zMass
    calc
      (electroweakCoupling g g' * v / 2) ^ 2
        = electroweakCoupling g g' ^ 2 * v ^ 2 / 4 := by ring
      _ = (g ^ 2 + g' ^ 2) * v ^ 2 / 4 := by rw [hbar_sq]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [weinbergRotation, gaugeMassSqMatrix, physicalGaugeMassSqMatrix,
      hz_sq, wMass, photonMass, cosWeinberg, sinWeinberg, Fin.reduceFinMk]
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · field_simp [hbar_pos]
    nlinarith [hbar_sq]
  · field_simp [hbar_pos]
    ring
  · ring
  · ring
  · field_simp [hbar_pos]
    ring
  · field_simp [hbar_pos]
    ring

theorem wMass_eq_zMass_mul_cosWeinberg {g g' : ℝ} (v : ℝ) (h : g ≠ 0 ∨ g' ≠ 0) :
    wMass g v = zMass g g' v * cosWeinberg g g' := by
  have hbar_pos : electroweakCoupling g g' ≠ 0 := ne_of_gt (electroweakCoupling_pos h)
  unfold wMass zMass cosWeinberg
  field_simp [hbar_pos]

def rhoParameter (g g' v : ℝ) : ℝ :=
  wMass g v ^ 2 / (zMass g g' v ^ 2 * cosWeinberg g g' ^ 2)

theorem rhoParameter_eq_one {g g' v : ℝ} (hg : g ≠ 0) (hv : v ≠ 0) :
    rhoParameter g g' v = 1 := by
  have h : g ≠ 0 ∨ g' ≠ 0 := Or.inl hg
  unfold rhoParameter
  rw [wMass_eq_zMass_mul_cosWeinberg v h, mul_pow]
  have hbar_pos : electroweakCoupling g g' ≠ 0 := ne_of_gt (electroweakCoupling_pos h)
  have hz : zMass g g' v ≠ 0 := by
    unfold zMass
    exact div_ne_zero (mul_ne_zero hbar_pos hv) (by norm_num)
  have hcos : cosWeinberg g g' ≠ 0 := div_ne_zero hg hbar_pos
  exact div_self (mul_ne_zero (pow_ne_zero 2 hz) (pow_ne_zero 2 hcos))

theorem sinWeinberg_sq_eq_one_sub_mass_ratio_sq {g g' v : ℝ}
    (h : g ≠ 0 ∨ g' ≠ 0) (hv : v ≠ 0) :
    sinWeinberg g g' ^ 2 = 1 - (wMass g v / zMass g g' v) ^ 2 := by
  have hbar_pos : electroweakCoupling g g' ≠ 0 := ne_of_gt (electroweakCoupling_pos h)
  have hz : zMass g g' v ≠ 0 := by
    unfold zMass
    exact div_ne_zero (mul_ne_zero hbar_pos hv) (by norm_num)
  rw [wMass_eq_zMass_mul_cosWeinberg v h, mul_div_cancel_left₀ _ hz]
  linarith [cosWeinberg_sq_add_sinWeinberg_sq h]

def emCoupling (g g' : ℝ) : ℝ :=
  g * g' / electroweakCoupling g g'

theorem emCoupling_eq_g_mul_sinWeinberg (g g' : ℝ) :
    emCoupling g g' = g * sinWeinberg g g' ∧
      emCoupling g g' = g' * cosWeinberg g g' := by
  unfold emCoupling sinWeinberg cosWeinberg
  constructor <;> ring

theorem inv_emCoupling_sq_eq_inv_g_sq_add_inv_g'_sq {g g' : ℝ}
    (hg : g ≠ 0) (hg' : g' ≠ 0) :
    1 / emCoupling g g' ^ 2 = 1 / g ^ 2 + 1 / g' ^ 2 := by
  have hbar_pos : electroweakCoupling g g' ≠ 0 :=
    ne_of_gt (electroweakCoupling_pos (Or.inl hg))
  have hbar_sq := electroweakCoupling_sq g g'
  unfold emCoupling
  rw [div_pow, one_div_div, hbar_sq]
  field_simp [hg, hg']
  ring

def empiricalWeakCoupling_g : ℝ :=
  2 * (w_boson_mass_cms.value : ℝ) / (higgs_vev.value : ℝ)

def empiricalHyperchargeCoupling_g' : ℝ :=
  2 * Real.sqrt ((z_boson_mass_pdg.value : ℝ) ^ 2 - (w_boson_mass_cms.value : ℝ) ^ 2) /
    (higgs_vev.value : ℝ)

def empiricalQuarticCoupling_lambda : ℝ :=
  (higgs_mass_combined.value : ℝ) ^ 2 / (2 * (higgs_vev.value : ℝ) ^ 2)

theorem empiricalWeakCoupling_g_in_band :
    empiricalWeakCoupling_g ∈ Set.Icc (652 / 1000 : ℝ) (653 / 1000) := by
  unfold empiricalWeakCoupling_g
  simp only [w_boson_mass_cms, higgs_vev, Set.mem_Icc]
  constructor <;> norm_num

theorem empiricalHyperchargeCoupling_g'_in_band :
    empiricalHyperchargeCoupling_g' ∈ Set.Icc (350 / 1000 : ℝ) (351 / 1000) := by
  unfold empiricalHyperchargeCoupling_g'
  simp only [w_boson_mass_cms, z_boson_mass_pdg, higgs_vev, Set.mem_Icc]
  constructor
  · rw [le_div_iff₀ (by norm_num)]
    have hlo : (350 / 1000 * (24622 / 100 : ℝ)) / 2 ≤
        Real.sqrt ((911880 / 10000 : ℝ) ^ 2 - (803602 / 10000) ^ 2) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  · rw [div_le_iff₀ (by norm_num)]
    have hhi : Real.sqrt ((911880 / 10000 : ℝ) ^ 2 - (803602 / 10000) ^ 2) ≤
        (351 / 1000 * (24622 / 100 : ℝ)) / 2 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num, by norm_num⟩
    linarith

theorem wMass_empirical_reconstructs_cms :
    wMass empiricalWeakCoupling_g (higgs_vev.value : ℝ) = (w_boson_mass_cms.value : ℝ) := by
  unfold wMass empiricalWeakCoupling_g
  have hv : (higgs_vev.value : ℝ) ≠ 0 := by simp [higgs_vev]
  field_simp [hv]

theorem zMass_empirical_reconstructs_pdg :
    zMass empiricalWeakCoupling_g empiricalHyperchargeCoupling_g' (higgs_vev.value : ℝ) =
      (z_boson_mass_pdg.value : ℝ) := by
  unfold zMass electroweakCoupling empiricalWeakCoupling_g empiricalHyperchargeCoupling_g'
  have hv_pos : (0 : ℝ) < (higgs_vev.value : ℝ) := by simp [higgs_vev]
  have hv_ne : (higgs_vev.value : ℝ) ≠ 0 := ne_of_gt hv_pos
  have hdiff_nonneg :
      0 ≤ (z_boson_mass_pdg.value : ℝ) ^ 2 - (w_boson_mass_cms.value : ℝ) ^ 2 := by
    simp [z_boson_mass_pdg, w_boson_mass_cms]
    norm_num
  have hsum :
      (2 * (w_boson_mass_cms.value : ℝ) / (higgs_vev.value : ℝ)) ^ 2 +
        (2 * Real.sqrt ((z_boson_mass_pdg.value : ℝ) ^ 2 - (w_boson_mass_cms.value : ℝ) ^ 2) /
          (higgs_vev.value : ℝ)) ^ 2 =
          (2 * (z_boson_mass_pdg.value : ℝ) / (higgs_vev.value : ℝ)) ^ 2 := by
    rw [div_pow, div_pow, div_pow, ← add_div]
    congr 1
    rw [mul_pow 2 (Real.sqrt _), Real.sq_sqrt hdiff_nonneg]
    ring
  rw [hsum, Real.sqrt_sq (by
    apply div_nonneg
    · simp [z_boson_mass_pdg]; norm_num
    · exact le_of_lt hv_pos)]
  field_simp [hv_ne]

theorem higgsMass_empirical_reconstructs_combined :
    higgsMass empiricalQuarticCoupling_lambda (higgs_vev.value : ℝ) =
      (higgs_mass_combined.value : ℝ) := by
  unfold higgsMass empiricalQuarticCoupling_lambda
  have hv_pos : (0 : ℝ) < (higgs_vev.value : ℝ) := by simp [higgs_vev]
  have hv_ne : (higgs_vev.value : ℝ) ≠ 0 := ne_of_gt hv_pos
  have hsq :
      2 * ((higgs_mass_combined.value : ℝ) ^ 2 / (2 * (higgs_vev.value : ℝ) ^ 2)) =
        ((higgs_mass_combined.value : ℝ) / (higgs_vev.value : ℝ)) ^ 2 := by
    field_simp [hv_ne]
  rw [hsq, Real.sqrt_sq (div_nonneg (by simp [higgs_mass_combined]; norm_num) (le_of_lt hv_pos))]
  exact div_mul_cancel₀ _ hv_ne

theorem sinWeinberg_sq_empirical_eq_onshell :
    sinWeinberg empiricalWeakCoupling_g empiricalHyperchargeCoupling_g' ^ 2 =
      sin_sq_thetaW_onshell := by
  have hg_ne : empiricalWeakCoupling_g ≠ 0 := by
    have hband := empiricalWeakCoupling_g_in_band.1
    linarith
  have hv_ne : (higgs_vev.value : ℝ) ≠ 0 := by simp [higgs_vev]
  rw [sinWeinberg_sq_eq_one_sub_mass_ratio_sq (v := (higgs_vev.value : ℝ)) (Or.inl hg_ne) hv_ne,
      wMass_empirical_reconstructs_cms, zMass_empirical_reconstructs_pdg]
  rfl

theorem electroweak_keystone_master_bridge :
    electricChargeGen.mulVec (unitaryGaugeVEV (higgs_vev.value : ℝ)) = 0 ∧
    (weinbergRotation empiricalWeakCoupling_g empiricalHyperchargeCoupling_g').transpose *
      gaugeMassSqMatrix empiricalWeakCoupling_g empiricalHyperchargeCoupling_g'
        (higgs_vev.value : ℝ) *
      weinbergRotation empiricalWeakCoupling_g empiricalHyperchargeCoupling_g' =
        physicalGaugeMassSqMatrix empiricalWeakCoupling_g empiricalHyperchargeCoupling_g'
          (higgs_vev.value : ℝ) ∧
    rhoParameter empiricalWeakCoupling_g empiricalHyperchargeCoupling_g'
      (higgs_vev.value : ℝ) = 1 ∧
    sinWeinberg empiricalWeakCoupling_g empiricalHyperchargeCoupling_g' ^ 2 ∈
      Set.Icc (22337 / 100000 : ℝ) (22339 / 100000) ∧
    empiricalWeakCoupling_g ∈ Set.Icc (652 / 1000 : ℝ) (653 / 1000) ∧
    empiricalHyperchargeCoupling_g' ∈ Set.Icc (350 / 1000 : ℝ) (351 / 1000) ∧
    empiricalQuarticCoupling_lambda ∈ Set.Icc (129 / 1000 : ℝ) (130 / 1000) ∧
    TestablePrediction.isConsistent (alpha := WBosonMassTest) ∧
    TestablePrediction.isConsistent (alpha := ZBosonMassTest) ∧
    TestablePrediction.isConsistent (alpha := HiggsMassTest) ∧
    TestablePrediction.isConsistent (alpha := HiggsVEVTest) := by
  have hg_ne : empiricalWeakCoupling_g ≠ 0 := by
    have hband := empiricalWeakCoupling_g_in_band.1
    linarith
  have hv_ne : (higgs_vev.value : ℝ) ≠ 0 := by simp [higgs_vev]
  refine ⟨electricChargeGen_annihilates_vev _,
    weinbergRotation_diagonalizes_gaugeMassSqMatrix _ (Or.inl hg_ne),
    rhoParameter_eq_one hg_ne hv_ne,
    ?_,
    empiricalWeakCoupling_g_in_band,
    empiricalHyperchargeCoupling_g'_in_band,
    higgs_quartic_lambda_derived,
    wBosonMassTest_consistent,
    zBosonMassTest_consistent,
    higgsMassTest_consistent,
    higgsVEVTest_consistent⟩
  rw [sinWeinberg_sq_empirical_eq_onshell]
  exact sin_sq_thetaW_onshell_in_band

example : doubletNormSq (unitaryGaugeVEV 2) = 2 := by
  rw [doubletNormSq_unitaryGaugeVEV]
  norm_num

example : (neutralMassSqMatrix (65 / 100) (35 / 100) 246).det = 0 :=
  det_neutralMassSqMatrix_eq_zero _ _ _

example : rhoParameter (65 / 100) (35 / 100) 246 = 1 :=
  rhoParameter_eq_one (by norm_num) (by norm_num)

assert_no_sorry electroweakPotential_min_at_unitaryGaugeVEV
assert_no_sorry electroweakPotential_radial_expansion
assert_no_sorry annihilates_unitaryGaugeVEV_iff
assert_no_sorry covariantAction_normSq_eq_quadraticForm
assert_no_sorry weinbergRotation_diagonalizes_gaugeMassSqMatrix
assert_no_sorry rhoParameter_eq_one
assert_no_sorry sinWeinberg_sq_eq_one_sub_mass_ratio_sq
assert_no_sorry electroweak_keystone_master_bridge

assert_pure_kernel electroweakPotential_min_at_unitaryGaugeVEV
assert_pure_kernel electroweakPotential_radial_expansion
assert_pure_kernel annihilates_unitaryGaugeVEV_iff
assert_pure_kernel covariantAction_normSq_eq_quadraticForm
assert_pure_kernel weinbergRotation_diagonalizes_gaugeMassSqMatrix
assert_pure_kernel rhoParameter_eq_one
assert_pure_kernel sinWeinberg_sq_eq_one_sub_mass_ratio_sq
assert_pure_kernel electroweak_keystone_master_bridge

end ElectroweakHiggs
end PhysProof
