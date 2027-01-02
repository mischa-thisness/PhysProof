import PhysProof.Foundations.Holography.KerrAreaSpinBridge
import PhysProof.Foundations.Metatheory.StatementCoupling
import Mathlib.Util.AssertNoSorry

/-! Kerr Area Growth Ratio — Pure math (E0) on kerrAreaPhysical: for G,c!=0, g sign/cap (aBefore<aPred, 0<Mf<=m1+m2), area caps (m1,m2>0, 0<Mf<=m1+m2, |chi_i|<=1), mass-loss cap (m1,m2,Mf>0, non-shrinking area). No GW data. -/

set_option linter.style.longLine false

namespace PhysProof
namespace Holography
namespace KerrAreaGrowthRatio

open KerrAreaSpinBridge

noncomputable def areaGrowthRatio (aBefore aAfter aPred : ℝ) : ℝ :=
  (aAfter - aBefore) / (aPred - aBefore)

noncomputable def kerrBinaryInitialArea (G c m₁ χ₁ m₂ χ₂ : ℝ) : ℝ :=
  kerrAreaPhysical G c m₁ χ₁ + kerrAreaPhysical G c m₂ χ₂

private lemma kerrAreaPhysical_eq_extremal_iff {G c M χ : ℝ}
    (hG : G ≠ 0) (hc : c ≠ 0) (hM : M ≠ 0) (hχ : |χ| ≤ 1) :
    kerrAreaPhysical G c M χ = 8 * Real.pi * (G * M / c ^ 2) ^ 2 ↔ |χ| = 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hGM : G * M / c ^ 2 ≠ 0 := div_ne_zero (mul_ne_zero hG hM) (pow_ne_zero 2 hc)
  have hbase : 0 < 8 * Real.pi * (G * M / c ^ 2) ^ 2 := by
    have hsq : 0 < (G * M / c ^ 2) ^ 2 := sq_pos_of_ne_zero hGM
    positivity
  have h1sub : 0 ≤ 1 - χ ^ 2 := by
    have habs : χ ^ 2 ≤ 1 := by
      rw [← sq_abs χ]
      nlinarith [abs_nonneg χ]
    linarith
  constructor
  · intro h
    unfold kerrAreaPhysical at h
    have hrt : Real.sqrt (1 - χ ^ 2) = 0 := by nlinarith
    have hsq : 1 - χ ^ 2 = 0 := by
      have := congrArg (fun x : ℝ => x ^ 2) hrt
      simpa [Real.sq_sqrt h1sub] using this
    have habs_sq : |χ| ^ 2 = 1 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg χ]
  · intro h
    have hsq : χ ^ 2 = 1 := by rw [← sq_abs χ, h]; norm_num
    unfold kerrAreaPhysical
    rw [hsq]
    norm_num

theorem areaGrowthRatio_sign_and_prediction_iff {aBefore aAfter aPred : ℝ}
    (hpred : aBefore < aPred) :
    (0 ≤ areaGrowthRatio aBefore aAfter aPred ↔ aBefore ≤ aAfter) ∧
    (areaGrowthRatio aBefore aAfter aPred = 1 ↔ aAfter = aPred) ∧
    (areaGrowthRatio aBefore aAfter aPred < 0 ↔ aAfter < aBefore) ∧
    (∀ s : ℝ, s ≠ 0 →
      areaGrowthRatio (s * aBefore) (s * aAfter) (s * aPred) =
        areaGrowthRatio aBefore aAfter aPred) := by
  have hd : 0 < aPred - aBefore := sub_pos.mpr hpred
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold areaGrowthRatio
    rw [le_div_iff₀ hd]
    constructor <;> intro h <;> linarith
  · unfold areaGrowthRatio
    rw [div_eq_one_iff_eq hd.ne']
    constructor <;> intro h <;> linarith
  · unfold areaGrowthRatio
    rw [div_lt_iff₀ hd]
    constructor <;> intro h <;> linarith
  · intro s hs
    unfold areaGrowthRatio
    rw [← mul_sub, ← mul_sub, mul_div_mul_left _ _ hs]

theorem kerrAreaPhysical_le_lossless_spinless {G c Mf χf Mtot : ℝ}
    (hG : G ≠ 0) (hc : c ≠ 0) (hMf : 0 < Mf) (hMle : Mf ≤ Mtot) :
    kerrAreaPhysical G c Mf χf ≤ kerrAreaPhysical G c Mtot 0 ∧
    (kerrAreaPhysical G c Mf χf = kerrAreaPhysical G c Mtot 0 ↔ Mf = Mtot ∧ χf = 0) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hgc : 0 < (G / c ^ 2) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hG (pow_ne_zero 2 hc))
  have hK : 0 < 8 * Real.pi * (G / c ^ 2) ^ 2 := by positivity
  have hrt_le : Real.sqrt (1 - χf ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]
    nlinarith [sq_nonneg χf]
  have hrt_nonneg : 0 ≤ Real.sqrt (1 - χf ^ 2) := Real.sqrt_nonneg _
  have hMtot : 0 < Mtot := lt_of_lt_of_le hMf hMle
  have hMsq : Mf ^ 2 ≤ Mtot ^ 2 := by nlinarith
  have hf_eq : kerrAreaPhysical G c Mf χf =
      8 * Real.pi * (G / c ^ 2) ^ 2 * (Mf ^ 2 * (1 + Real.sqrt (1 - χf ^ 2))) := by
    unfold kerrAreaPhysical
    ring
  have htot_eq : kerrAreaPhysical G c Mtot 0 =
      8 * Real.pi * (G / c ^ 2) ^ 2 * (Mtot ^ 2 * 2) := by
    rw [kerrAreaPhysical_zero_spin]
    ring
  constructor
  · rw [hf_eq, htot_eq]
    have hprod : Mf ^ 2 * (1 + Real.sqrt (1 - χf ^ 2)) ≤ Mtot ^ 2 * 2 := by
      nlinarith [sq_pos_of_pos hMf]
    nlinarith
  · constructor
    · intro heq
      rw [hf_eq, htot_eq] at heq
      have hprod : Mf ^ 2 * (1 + Real.sqrt (1 - χf ^ 2)) = Mtot ^ 2 * 2 :=
        mul_left_cancel₀ hK.ne' heq
      have hMf_sq_pos : 0 < Mf ^ 2 := sq_pos_of_pos hMf
      have hMtot_sq_pos : 0 < Mtot ^ 2 := sq_pos_of_pos hMtot
      have hMf_eq : Mf = Mtot := by
        have hsq_eq : Mf ^ 2 = Mtot ^ 2 := by nlinarith
        nlinarith
      have hrt_eq : Real.sqrt (1 - χf ^ 2) = 1 := by
        rw [hMf_eq] at hprod
        nlinarith
      have hχf_eq : χf = 0 := by
        have hnonneg : 0 ≤ 1 - χf ^ 2 := by
          by_cases h0 : 0 ≤ 1 - χf ^ 2
          · exact h0
          · have hz : Real.sqrt (1 - χf ^ 2) = 0 := Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h0)
            linarith
        have hsq : 1 - χf ^ 2 = 1 := by
          have := congrArg (fun x : ℝ => x ^ 2) hrt_eq
          simpa [Real.sq_sqrt hnonneg] using this
        nlinarith
      exact ⟨hMf_eq, hχf_eq⟩
    · rintro ⟨rfl, rfl⟩
      rfl

theorem kerr_merger_areaGrowthRatio_upper_bound {G c m₁ χ₁ m₂ χ₂ Mf χf aPred : ℝ}
    (hG : G ≠ 0) (hc : c ≠ 0) (hMf : 0 < Mf) (hMle : Mf ≤ m₁ + m₂)
    (hpred : kerrBinaryInitialArea G c m₁ χ₁ m₂ χ₂ < aPred) :
    areaGrowthRatio (kerrBinaryInitialArea G c m₁ χ₁ m₂ χ₂)
      (kerrAreaPhysical G c Mf χf) aPred ≤
      (kerrAreaPhysical G c (m₁ + m₂) 0 - kerrBinaryInitialArea G c m₁ χ₁ m₂ χ₂) /
        (aPred - kerrBinaryInitialArea G c m₁ χ₁ m₂ χ₂) ∧
    (areaGrowthRatio (kerrBinaryInitialArea G c m₁ χ₁ m₂ χ₂)
        (kerrAreaPhysical G c Mf χf) aPred =
      (kerrAreaPhysical G c (m₁ + m₂) 0 - kerrBinaryInitialArea G c m₁ χ₁ m₂ χ₂) /
        (aPred - kerrBinaryInitialArea G c m₁ χ₁ m₂ χ₂) ↔
      Mf = m₁ + m₂ ∧ χf = 0) := by
  have hd : 0 < aPred - kerrBinaryInitialArea G c m₁ χ₁ m₂ χ₂ := sub_pos.mpr hpred
  have hmain := kerrAreaPhysical_le_lossless_spinless (χf := χf) hG hc hMf hMle
  constructor
  · unfold areaGrowthRatio
    exact div_le_div_of_nonneg_right (sub_le_sub_right hmain.1 _) hd.le
  · unfold areaGrowthRatio
    rw [div_left_inj₀ hd.ne', sub_left_inj]
    exact hmain.2

theorem spinless_merger_area_growth_bounds {G c m₁ m₂ Mf χf : ℝ}
    (hG : G ≠ 0) (hc : c ≠ 0) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hMf : 0 < Mf) (hMle : Mf ≤ m₁ + m₂) :
    0 < kerrBinaryInitialArea G c m₁ 0 m₂ 0 ∧
    1 < (m₁ + m₂) ^ 2 / (m₁ ^ 2 + m₂ ^ 2) ∧
    kerrAreaDelta G c m₁ 0 m₂ 0 Mf χf ≤ 32 * Real.pi * (G / c ^ 2) ^ 2 * m₁ * m₂ ∧
    kerrAreaPhysical G c Mf χf / kerrBinaryInitialArea G c m₁ 0 m₂ 0 ≤
      (m₁ + m₂) ^ 2 / (m₁ ^ 2 + m₂ ^ 2) ∧
    (m₁ + m₂) ^ 2 / (m₁ ^ 2 + m₂ ^ 2) ≤ 2 ∧
    (kerrAreaPhysical G c Mf χf / kerrBinaryInitialArea G c m₁ 0 m₂ 0 =
      (m₁ + m₂) ^ 2 / (m₁ ^ 2 + m₂ ^ 2) ↔ Mf = m₁ + m₂ ∧ χf = 0) ∧
    (kerrAreaPhysical G c Mf χf / kerrBinaryInitialArea G c m₁ 0 m₂ 0 = 2 ↔
      m₁ = m₂ ∧ Mf = m₁ + m₂ ∧ χf = 0) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hgc : 0 < (G / c ^ 2) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hG (pow_ne_zero 2 hc))
  have hK : 0 < 16 * Real.pi * (G / c ^ 2) ^ 2 := by positivity
  have hm_sq : 0 < m₁ ^ 2 + m₂ ^ 2 := by positivity
  have hA0_eq : kerrBinaryInitialArea G c m₁ 0 m₂ 0 =
      16 * Real.pi * (G / c ^ 2) ^ 2 * (m₁ ^ 2 + m₂ ^ 2) := by
    unfold kerrBinaryInitialArea
    rw [kerrAreaPhysical_zero_spin, kerrAreaPhysical_zero_spin]
    ring
  have hAmax_eq : kerrAreaPhysical G c (m₁ + m₂) 0 =
      16 * Real.pi * (G / c ^ 2) ^ 2 * (m₁ + m₂) ^ 2 := by
    rw [kerrAreaPhysical_zero_spin]
    ring
  have hA0_pos : 0 < kerrBinaryInitialArea G c m₁ 0 m₂ 0 := by
    rw [hA0_eq]
    positivity
  have hmain := kerrAreaPhysical_le_lossless_spinless (χf := χf) hG hc hMf hMle
  have hratio_max : kerrAreaPhysical G c (m₁ + m₂) 0 / kerrBinaryInitialArea G c m₁ 0 m₂ 0 =
      (m₁ + m₂) ^ 2 / (m₁ ^ 2 + m₂ ^ 2) := by
    rw [hAmax_eq, hA0_eq, mul_div_mul_left _ _ hK.ne']
  have hratio_le : kerrAreaPhysical G c Mf χf / kerrBinaryInitialArea G c m₁ 0 m₂ 0 ≤
      (m₁ + m₂) ^ 2 / (m₁ ^ 2 + m₂ ^ 2) := by
    rw [← hratio_max]
    exact div_le_div_of_nonneg_right hmain.1 hA0_pos.le
  have hmass_le2 : (m₁ + m₂) ^ 2 / (m₁ ^ 2 + m₂ ^ 2) ≤ 2 := by
    rw [div_le_iff₀ hm_sq]
    nlinarith [sq_nonneg (m₁ - m₂)]
  have hratio_eq_iff : kerrAreaPhysical G c Mf χf / kerrBinaryInitialArea G c m₁ 0 m₂ 0 =
      (m₁ + m₂) ^ 2 / (m₁ ^ 2 + m₂ ^ 2) ↔ Mf = m₁ + m₂ ∧ χf = 0 := by
    rw [← hratio_max, div_left_inj₀ hA0_pos.ne']
    exact hmain.2
  refine ⟨hA0_pos, ?_, ?_, hratio_le, hmass_le2, hratio_eq_iff, ?_⟩
  · rw [lt_div_iff₀ hm_sq]
    nlinarith
  · unfold kerrAreaDelta
    have hinit : kerrAreaPhysical G c m₁ 0 + kerrAreaPhysical G c m₂ 0 =
        kerrBinaryInitialArea G c m₁ 0 m₂ 0 := rfl
    rw [hinit]
    have hdiff : kerrAreaPhysical G c (m₁ + m₂) 0 - kerrBinaryInitialArea G c m₁ 0 m₂ 0 =
        32 * Real.pi * (G / c ^ 2) ^ 2 * m₁ * m₂ := by
      rw [hAmax_eq, hA0_eq]
      ring
    linarith [hmain.1]
  · constructor
    · intro h2
      have hrat_eq : kerrAreaPhysical G c Mf χf / kerrBinaryInitialArea G c m₁ 0 m₂ 0 =
          (m₁ + m₂) ^ 2 / (m₁ ^ 2 + m₂ ^ 2) := by linarith
      have hmass_eq : (m₁ + m₂) ^ 2 / (m₁ ^ 2 + m₂ ^ 2) = 2 := by linarith
      have hmass_mul : (m₁ + m₂) ^ 2 = 2 * (m₁ ^ 2 + m₂ ^ 2) :=
        (div_eq_iff hm_sq.ne').mp hmass_eq
      have hm_eq : m₁ = m₂ := by nlinarith [sq_nonneg (m₁ - m₂)]
      exact ⟨hm_eq, hratio_eq_iff.mp hrat_eq⟩
    · rintro ⟨rfl, rfl, rfl⟩
      rw [hratio_max]
      field_simp [hm_sq.ne']
      ring

theorem spinless_merger_g_explicit_mass_bound {G c m₁ m₂ Mf χf aPred : ℝ}
    (hG : G ≠ 0) (hc : c ≠ 0) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hMf : 0 < Mf) (hMle : Mf ≤ m₁ + m₂)
    (hpred : kerrBinaryInitialArea G c m₁ 0 m₂ 0 < aPred) :
    0 < kerrBinaryInitialArea G c m₁ 0 m₂ 0 ∧
    0 < (aPred - kerrBinaryInitialArea G c m₁ 0 m₂ 0) /
      kerrBinaryInitialArea G c m₁ 0 m₂ 0 ∧
    0 < (2 * m₁ * m₂ / (m₁ ^ 2 + m₂ ^ 2)) /
      ((aPred - kerrBinaryInitialArea G c m₁ 0 m₂ 0) /
        kerrBinaryInitialArea G c m₁ 0 m₂ 0) ∧
    areaGrowthRatio (kerrBinaryInitialArea G c m₁ 0 m₂ 0) (kerrAreaPhysical G c Mf χf) aPred ≤
      (2 * m₁ * m₂ / (m₁ ^ 2 + m₂ ^ 2)) /
        ((aPred - kerrBinaryInitialArea G c m₁ 0 m₂ 0) /
          kerrBinaryInitialArea G c m₁ 0 m₂ 0) ∧
    (2 * m₁ * m₂ / (m₁ ^ 2 + m₂ ^ 2)) /
        ((aPred - kerrBinaryInitialArea G c m₁ 0 m₂ 0) /
          kerrBinaryInitialArea G c m₁ 0 m₂ 0) ≤
      1 / ((aPred - kerrBinaryInitialArea G c m₁ 0 m₂ 0) /
        kerrBinaryInitialArea G c m₁ 0 m₂ 0) := by
  have hb := spinless_merger_area_growth_bounds (χf := χf) hG hc hm₁ hm₂ hMf hMle
  have hA0_pos : 0 < kerrBinaryInitialArea G c m₁ 0 m₂ 0 := hb.1
  have hm_sq : 0 < m₁ ^ 2 + m₂ ^ 2 := by positivity
  have hδ_pos : 0 < (aPred - kerrBinaryInitialArea G c m₁ 0 m₂ 0) /
      kerrBinaryInitialArea G c m₁ 0 m₂ 0 :=
    div_pos (sub_pos.mpr hpred) hA0_pos
  have hnum_pos : 0 < 2 * m₁ * m₂ / (m₁ ^ 2 + m₂ ^ 2) := by positivity
  have hnum_le1 : 2 * m₁ * m₂ / (m₁ ^ 2 + m₂ ^ 2) ≤ 1 := by
    rw [div_le_one hm_sq]
    nlinarith [sq_nonneg (m₁ - m₂)]
  have hg_rewrite : areaGrowthRatio (kerrBinaryInitialArea G c m₁ 0 m₂ 0)
      (kerrAreaPhysical G c Mf χf) aPred =
      (kerrAreaPhysical G c Mf χf / kerrBinaryInitialArea G c m₁ 0 m₂ 0 - 1) /
        ((aPred - kerrBinaryInitialArea G c m₁ 0 m₂ 0) /
          kerrBinaryInitialArea G c m₁ 0 m₂ 0) := by
    unfold areaGrowthRatio
    have hd_ne : aPred - kerrBinaryInitialArea G c m₁ 0 m₂ 0 ≠ 0 := (sub_pos.mpr hpred).ne'
    field_simp [hA0_pos.ne', hd_ne]
  have hsub_le : kerrAreaPhysical G c Mf χf / kerrBinaryInitialArea G c m₁ 0 m₂ 0 - 1 ≤
      2 * m₁ * m₂ / (m₁ ^ 2 + m₂ ^ 2) := by
    have hsplit : (m₁ + m₂) ^ 2 / (m₁ ^ 2 + m₂ ^ 2) - 1 = 2 * m₁ * m₂ / (m₁ ^ 2 + m₂ ^ 2) := by
      field_simp [hm_sq.ne']
      ring
    linarith [hb.2.2.2.1]
  refine ⟨hA0_pos, hδ_pos, div_pos hnum_pos hδ_pos, ?_, ?_⟩
  · rw [hg_rewrite]
    exact div_le_div_of_nonneg_right hsub_le hδ_pos.le
  · exact div_le_div_of_nonneg_right hnum_le1 hδ_pos.le

theorem spinning_merger_area_growth_bounds {G c m₁ χ₁ m₂ χ₂ Mf χf : ℝ}
    (hG : G ≠ 0) (hc : c ≠ 0) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hχ₁ : |χ₁| ≤ 1) (hχ₂ : |χ₂| ≤ 1)
    (hMf : 0 < Mf) (hMle : Mf ≤ m₁ + m₂) :
    0 < kerrBinaryInitialArea G c m₁ χ₁ m₂ χ₂ ∧
    kerrAreaDelta G c m₁ χ₁ m₂ χ₂ Mf χf ≤
      8 * Real.pi * (G / c ^ 2) ^ 2 * (m₁ ^ 2 + m₂ ^ 2 + 4 * m₁ * m₂) ∧
    kerrAreaPhysical G c Mf χf / kerrBinaryInitialArea G c m₁ χ₁ m₂ χ₂ ≤
      2 * (m₁ + m₂) ^ 2 / (m₁ ^ 2 + m₂ ^ 2) ∧
    2 * (m₁ + m₂) ^ 2 / (m₁ ^ 2 + m₂ ^ 2) ≤ 4 ∧
    (kerrAreaPhysical G c Mf χf / kerrBinaryInitialArea G c m₁ χ₁ m₂ χ₂ =
      2 * (m₁ + m₂) ^ 2 / (m₁ ^ 2 + m₂ ^ 2) ↔
      |χ₁| = 1 ∧ |χ₂| = 1 ∧ Mf = m₁ + m₂ ∧ χf = 0) ∧
    (kerrAreaPhysical G c Mf χf / kerrBinaryInitialArea G c m₁ χ₁ m₂ χ₂ = 4 ↔
      m₁ = m₂ ∧ |χ₁| = 1 ∧ |χ₂| = 1 ∧ Mf = m₁ + m₂ ∧ χf = 0) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hgc : 0 < (G / c ^ 2) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hG (pow_ne_zero 2 hc))
  have hK8 : 0 < 8 * Real.pi * (G / c ^ 2) ^ 2 := by positivity
  have hm_sq : 0 < m₁ ^ 2 + m₂ ^ 2 := by positivity
  have h1_lo : 8 * Real.pi * (G * m₁ / c ^ 2) ^ 2 ≤ kerrAreaPhysical G c m₁ χ₁ :=
    (kerrAreaPhysical_bounds G c m₁ χ₁).1
  have h2_lo : 8 * Real.pi * (G * m₂ / c ^ 2) ^ 2 ≤ kerrAreaPhysical G c m₂ χ₂ :=
    (kerrAreaPhysical_bounds G c m₂ χ₂).1
  have hAext_eq : 8 * Real.pi * (G * m₁ / c ^ 2) ^ 2 + 8 * Real.pi * (G * m₂ / c ^ 2) ^ 2 =
      8 * Real.pi * (G / c ^ 2) ^ 2 * (m₁ ^ 2 + m₂ ^ 2) := by ring
  have hAext_pos : 0 < 8 * Real.pi * (G / c ^ 2) ^ 2 * (m₁ ^ 2 + m₂ ^ 2) := by positivity
  have hAext_le : 8 * Real.pi * (G / c ^ 2) ^ 2 * (m₁ ^ 2 + m₂ ^ 2) ≤
      kerrBinaryInitialArea G c m₁ χ₁ m₂ χ₂ := by
    unfold kerrBinaryInitialArea
    linarith
  have hA0_pos : 0 < kerrBinaryInitialArea G c m₁ χ₁ m₂ χ₂ :=
    lt_of_lt_of_le hAext_pos hAext_le
  have hA0_eq_iff : kerrBinaryInitialArea G c m₁ χ₁ m₂ χ₂ =
      8 * Real.pi * (G / c ^ 2) ^ 2 * (m₁ ^ 2 + m₂ ^ 2) ↔ |χ₁| = 1 ∧ |χ₂| = 1 := by
    constructor
    · intro heq
      unfold kerrBinaryInitialArea at heq
      have heq1 : kerrAreaPhysical G c m₁ χ₁ = 8 * Real.pi * (G * m₁ / c ^ 2) ^ 2 := by linarith
      have heq2 : kerrAreaPhysical G c m₂ χ₂ = 8 * Real.pi * (G * m₂ / c ^ 2) ^ 2 := by linarith
      exact ⟨(kerrAreaPhysical_eq_extremal_iff hG hc hm₁.ne' hχ₁).mp heq1,
             (kerrAreaPhysical_eq_extremal_iff hG hc hm₂.ne' hχ₂).mp heq2⟩
    · rintro ⟨h1, h2⟩
      unfold kerrBinaryInitialArea
      rw [(kerrAreaPhysical_eq_extremal_iff hG hc hm₁.ne' hχ₁).mpr h1,
          (kerrAreaPhysical_eq_extremal_iff hG hc hm₂.ne' hχ₂).mpr h2]
      exact hAext_eq
  have hAmax_eq : kerrAreaPhysical G c (m₁ + m₂) 0 =
      8 * Real.pi * (G / c ^ 2) ^ 2 * (2 * (m₁ + m₂) ^ 2) := by
    rw [kerrAreaPhysical_zero_spin]
    ring
  have hAmax_pos : 0 < kerrAreaPhysical G c (m₁ + m₂) 0 := by
    rw [hAmax_eq]
    positivity
  have hmain := kerrAreaPhysical_le_lossless_spinless (χf := χf) hG hc hMf hMle
  have hratio_top : kerrAreaPhysical G c (m₁ + m₂) 0 /
      (8 * Real.pi * (G / c ^ 2) ^ 2 * (m₁ ^ 2 + m₂ ^ 2)) =
      2 * (m₁ + m₂) ^ 2 / (m₁ ^ 2 + m₂ ^ 2) := by
    rw [hAmax_eq, mul_div_mul_left _ _ hK8.ne']
  have hstep1 : kerrAreaPhysical G c Mf χf / kerrBinaryInitialArea G c m₁ χ₁ m₂ χ₂ ≤
      kerrAreaPhysical G c (m₁ + m₂) 0 / kerrBinaryInitialArea G c m₁ χ₁ m₂ χ₂ :=
    div_le_div_of_nonneg_right hmain.1 hA0_pos.le
  have hstep2 : kerrAreaPhysical G c (m₁ + m₂) 0 / kerrBinaryInitialArea G c m₁ χ₁ m₂ χ₂ ≤
      kerrAreaPhysical G c (m₁ + m₂) 0 /
        (8 * Real.pi * (G / c ^ 2) ^ 2 * (m₁ ^ 2 + m₂ ^ 2)) :=
    div_le_div_of_nonneg_left hAmax_pos.le hAext_pos hAext_le
  have hratio_le : kerrAreaPhysical G c Mf χf / kerrBinaryInitialArea G c m₁ χ₁ m₂ χ₂ ≤
      2 * (m₁ + m₂) ^ 2 / (m₁ ^ 2 + m₂ ^ 2) := by
    rw [← hratio_top]
    exact hstep1.trans hstep2
  have hle4 : 2 * (m₁ + m₂) ^ 2 / (m₁ ^ 2 + m₂ ^ 2) ≤ 4 := by
    rw [div_le_iff₀ hm_sq]
    nlinarith [sq_nonneg (m₁ - m₂)]
  have hratio_eq_iff : kerrAreaPhysical G c Mf χf / kerrBinaryInitialArea G c m₁ χ₁ m₂ χ₂ =
      2 * (m₁ + m₂) ^ 2 / (m₁ ^ 2 + m₂ ^ 2) ↔
      |χ₁| = 1 ∧ |χ₂| = 1 ∧ Mf = m₁ + m₂ ∧ χf = 0 := by
    constructor
    · intro heq
      rw [← hratio_top] at heq
      have h1eq : kerrAreaPhysical G c Mf χf / kerrBinaryInitialArea G c m₁ χ₁ m₂ χ₂ =
          kerrAreaPhysical G c (m₁ + m₂) 0 / kerrBinaryInitialArea G c m₁ χ₁ m₂ χ₂ := by
        linarith
      have h2eq : kerrAreaPhysical G c (m₁ + m₂) 0 / kerrBinaryInitialArea G c m₁ χ₁ m₂ χ₂ =
          kerrAreaPhysical G c (m₁ + m₂) 0 /
            (8 * Real.pi * (G / c ^ 2) ^ 2 * (m₁ ^ 2 + m₂ ^ 2)) := by
        linarith
      have hAf_eq : kerrAreaPhysical G c Mf χf = kerrAreaPhysical G c (m₁ + m₂) 0 :=
        (div_left_inj₀ hA0_pos.ne').mp h1eq
      have hA0_eq : kerrBinaryInitialArea G c m₁ χ₁ m₂ χ₂ =
          8 * Real.pi * (G / c ^ 2) ^ 2 * (m₁ ^ 2 + m₂ ^ 2) := by
        have := (div_eq_div_iff hA0_pos.ne' hAext_pos.ne').mp h2eq
        nlinarith
      have hχ := hA0_eq_iff.mp hA0_eq
      have hMfχf := hmain.2.mp hAf_eq
      exact ⟨hχ.1, hχ.2, hMfχf.1, hMfχf.2⟩
    · rintro ⟨h1, h2, hMf_eq, hχf_eq⟩
      have hA0_eq := hA0_eq_iff.mpr ⟨h1, h2⟩
      have hAf_eq := hmain.2.mpr ⟨hMf_eq, hχf_eq⟩
      rw [hAf_eq, hA0_eq, hratio_top]
  refine ⟨hA0_pos, ?_, hratio_le, hle4, hratio_eq_iff, ?_⟩
  · unfold kerrAreaDelta
    have hinit : kerrAreaPhysical G c m₁ χ₁ + kerrAreaPhysical G c m₂ χ₂ =
        kerrBinaryInitialArea G c m₁ χ₁ m₂ χ₂ := rfl
    rw [hinit]
    have hdiff : kerrAreaPhysical G c (m₁ + m₂) 0 -
        8 * Real.pi * (G / c ^ 2) ^ 2 * (m₁ ^ 2 + m₂ ^ 2) =
        8 * Real.pi * (G / c ^ 2) ^ 2 * (m₁ ^ 2 + m₂ ^ 2 + 4 * m₁ * m₂) := by
      rw [hAmax_eq]
      ring
    linarith [hmain.1]
  · constructor
    · intro h4
      have hrat_eq : kerrAreaPhysical G c Mf χf / kerrBinaryInitialArea G c m₁ χ₁ m₂ χ₂ =
          2 * (m₁ + m₂) ^ 2 / (m₁ ^ 2 + m₂ ^ 2) := by linarith
      have hmass_eq : 2 * (m₁ + m₂) ^ 2 / (m₁ ^ 2 + m₂ ^ 2) = 4 := by linarith
      have hmass_mul : 2 * (m₁ + m₂) ^ 2 = 4 * (m₁ ^ 2 + m₂ ^ 2) :=
        (div_eq_iff hm_sq.ne').mp hmass_eq
      have hm_eq : m₁ = m₂ := by nlinarith [sq_nonneg (m₁ - m₂)]
      exact ⟨hm_eq, hratio_eq_iff.mp hrat_eq⟩
    · rintro ⟨rfl, h1, h2, hMf_eq, hχf_eq⟩
      rw [hratio_eq_iff.mpr ⟨h1, h2, hMf_eq, hχf_eq⟩]
      field_simp [hm_sq.ne']
      ring

theorem hawking_radiative_efficiency_ceilings {G c m₁ χ₁ m₂ χ₂ Mf χf : ℝ}
    (hG : G ≠ 0) (hc : c ≠ 0) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hMf : 0 < Mf)
    (harea : kerrBinaryInitialArea G c m₁ χ₁ m₂ χ₂ ≤ kerrAreaPhysical G c Mf χf) :
    0 < Real.sqrt 2 ∧
    0 < kerrAreaPhysical G c (m₁ + m₂) 0 ∧
    0 ≤ kerrBinaryInitialArea G c m₁ χ₁ m₂ χ₂ / kerrAreaPhysical G c (m₁ + m₂) 0 ∧
    0 < 1 - Real.sqrt (m₁ ^ 2 + m₂ ^ 2) / (m₁ + m₂) ∧
    1 - Mf / (m₁ + m₂) ≤
      1 - Real.sqrt (kerrBinaryInitialArea G c m₁ χ₁ m₂ χ₂ /
        kerrAreaPhysical G c (m₁ + m₂) 0) ∧
    1 - Real.sqrt (kerrBinaryInitialArea G c m₁ χ₁ m₂ χ₂ /
        kerrAreaPhysical G c (m₁ + m₂) 0) ≤
      1 - Real.sqrt (m₁ ^ 2 + m₂ ^ 2) / (Real.sqrt 2 * (m₁ + m₂)) ∧
    1 - Real.sqrt (m₁ ^ 2 + m₂ ^ 2) / (Real.sqrt 2 * (m₁ + m₂)) ≤ 1 / 2 ∧
    (χ₁ = 0 → χ₂ = 0 →
      1 - Mf / (m₁ + m₂) ≤ 1 - Real.sqrt (m₁ ^ 2 + m₂ ^ 2) / (m₁ + m₂) ∧
      1 - Real.sqrt (m₁ ^ 2 + m₂ ^ 2) / (m₁ + m₂) ≤ 1 - 1 / Real.sqrt 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hgc : 0 < (G / c ^ 2) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hG (pow_ne_zero 2 hc))
  have hK16 : 0 < 16 * Real.pi * (G / c ^ 2) ^ 2 := by positivity
  have hrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hm_sum : 0 < m₁ + m₂ := by linarith
  have hm_sq : 0 < m₁ ^ 2 + m₂ ^ 2 := by positivity
  have hAtot_eq : kerrAreaPhysical G c (m₁ + m₂) 0 =
      16 * Real.pi * (G / c ^ 2) ^ 2 * (m₁ + m₂) ^ 2 := by
    rw [kerrAreaPhysical_zero_spin]
    ring
  have hAtot_pos : 0 < kerrAreaPhysical G c (m₁ + m₂) 0 :=
    kerrAreaPhysical_pos hG hc hm_sum.ne'
  have hA0_nonneg : 0 ≤ kerrBinaryInitialArea G c m₁ χ₁ m₂ χ₂ :=
    add_nonneg (kerrAreaPhysical_nonneg G c m₁ χ₁) (kerrAreaPhysical_nonneg G c m₂ χ₂)
  have hratio_nonneg : 0 ≤ kerrBinaryInitialArea G c m₁ χ₁ m₂ χ₂ /
      kerrAreaPhysical G c (m₁ + m₂) 0 :=
    div_nonneg hA0_nonneg hAtot_pos.le
  have hrt_lt : Real.sqrt (m₁ ^ 2 + m₂ ^ 2) < m₁ + m₂ := by
    rw [Real.sqrt_lt' hm_sum]
    nlinarith
  have hpos4 : 0 < 1 - Real.sqrt (m₁ ^ 2 + m₂ ^ 2) / (m₁ + m₂) := by
    have hlt1 : Real.sqrt (m₁ ^ 2 + m₂ ^ 2) / (m₁ + m₂) < 1 :=
      (div_lt_one hm_sum).mpr hrt_lt
    linarith
  have hAf_hi : kerrAreaPhysical G c Mf χf ≤ 16 * Real.pi * (G / c ^ 2) ^ 2 * Mf ^ 2 := by
    have h := (kerrAreaPhysical_bounds G c Mf χf).2
    have hring : 16 * Real.pi * (G * Mf / c ^ 2) ^ 2 =
        16 * Real.pi * (G / c ^ 2) ^ 2 * Mf ^ 2 := by ring
    linarith
  have hratio_le_sq : kerrBinaryInitialArea G c m₁ χ₁ m₂ χ₂ /
      kerrAreaPhysical G c (m₁ + m₂) 0 ≤ (Mf / (m₁ + m₂)) ^ 2 := by
    have h1 : kerrBinaryInitialArea G c m₁ χ₁ m₂ χ₂ ≤
        16 * Real.pi * (G / c ^ 2) ^ 2 * Mf ^ 2 := le_trans harea hAf_hi
    have h2 := div_le_div_of_nonneg_right h1 hAtot_pos.le
    have h3 : 16 * Real.pi * (G / c ^ 2) ^ 2 * Mf ^ 2 / kerrAreaPhysical G c (m₁ + m₂) 0 =
        (Mf / (m₁ + m₂)) ^ 2 := by
      rw [hAtot_eq, mul_div_mul_left _ _ hK16.ne', div_pow]
    linarith
  have hsqrt_le_Mf : Real.sqrt (kerrBinaryInitialArea G c m₁ χ₁ m₂ χ₂ /
      kerrAreaPhysical G c (m₁ + m₂) 0) ≤ Mf / (m₁ + m₂) := by
    exact Real.sqrt_le_iff.mpr ⟨div_nonneg hMf.le hm_sum.le, hratio_le_sq⟩
  have hA0_lo : 8 * Real.pi * (G / c ^ 2) ^ 2 * (m₁ ^ 2 + m₂ ^ 2) ≤
      kerrBinaryInitialArea G c m₁ χ₁ m₂ χ₂ := by
    unfold kerrBinaryInitialArea
    have h1 := (kerrAreaPhysical_bounds G c m₁ χ₁).1
    have h2 := (kerrAreaPhysical_bounds G c m₂ χ₂).1
    have hring : 8 * Real.pi * (G * m₁ / c ^ 2) ^ 2 + 8 * Real.pi * (G * m₂ / c ^ 2) ^ 2 =
        8 * Real.pi * (G / c ^ 2) ^ 2 * (m₁ ^ 2 + m₂ ^ 2) := by ring
    linarith
  have hsq_le_ratio : (Real.sqrt (m₁ ^ 2 + m₂ ^ 2) / (Real.sqrt 2 * (m₁ + m₂))) ^ 2 ≤
      kerrBinaryInitialArea G c m₁ χ₁ m₂ χ₂ / kerrAreaPhysical G c (m₁ + m₂) 0 := by
    have hsq_lhs : (Real.sqrt (m₁ ^ 2 + m₂ ^ 2) / (Real.sqrt 2 * (m₁ + m₂))) ^ 2 =
        8 * Real.pi * (G / c ^ 2) ^ 2 * (m₁ ^ 2 + m₂ ^ 2) / kerrAreaPhysical G c (m₁ + m₂) 0 := by
      rw [hAtot_eq, div_pow, mul_pow, Real.sq_sqrt hm_sq.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp [hK16.ne', hm_sum.ne']
      ring
    rw [hsq_lhs]
    exact div_le_div_of_nonneg_right hA0_lo hAtot_pos.le
  have hrt_le_sqrt : Real.sqrt (m₁ ^ 2 + m₂ ^ 2) / (Real.sqrt 2 * (m₁ + m₂)) ≤
      Real.sqrt (kerrBinaryInitialArea G c m₁ χ₁ m₂ χ₂ /
        kerrAreaPhysical G c (m₁ + m₂) 0) :=
    Real.le_sqrt_of_sq_le hsq_le_ratio
  have hhalf_le : 1 / 2 ≤ Real.sqrt (m₁ ^ 2 + m₂ ^ 2) / (Real.sqrt 2 * (m₁ + m₂)) := by
    rw [le_div_iff₀ (mul_pos hrt2 hm_sum)]
    have hsq : ((1 / 2 : ℝ) * (Real.sqrt 2 * (m₁ + m₂))) ^ 2 ≤ m₁ ^ 2 + m₂ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith [sq_nonneg (m₁ - m₂)]
    exact Real.le_sqrt_of_sq_le hsq
  refine ⟨hrt2, hAtot_pos, hratio_nonneg, hpos4, by linarith, by linarith, by linarith, ?_⟩
  intro hχ₁ hχ₂
  subst hχ₁
  subst hχ₂
  have hA0_zero : kerrBinaryInitialArea G c m₁ 0 m₂ 0 =
      16 * Real.pi * (G / c ^ 2) ^ 2 * (m₁ ^ 2 + m₂ ^ 2) := by
    unfold kerrBinaryInitialArea
    rw [kerrAreaPhysical_zero_spin, kerrAreaPhysical_zero_spin]
    ring
  have hratio_zero : kerrBinaryInitialArea G c m₁ 0 m₂ 0 / kerrAreaPhysical G c (m₁ + m₂) 0 =
      (m₁ ^ 2 + m₂ ^ 2) / (m₁ + m₂) ^ 2 := by
    rw [hA0_zero, hAtot_eq, mul_div_mul_left _ _ hK16.ne']
  have hsqrt_zero : Real.sqrt (kerrBinaryInitialArea G c m₁ 0 m₂ 0 /
      kerrAreaPhysical G c (m₁ + m₂) 0) = Real.sqrt (m₁ ^ 2 + m₂ ^ 2) / (m₁ + m₂) := by
    rw [hratio_zero, Real.sqrt_div hm_sq.le, Real.sqrt_sq hm_sum.le]
  have hinv_le : 1 / Real.sqrt 2 ≤ Real.sqrt (m₁ ^ 2 + m₂ ^ 2) / (m₁ + m₂) := by
    rw [le_div_iff₀ hm_sum]
    have hsq : ((1 / Real.sqrt 2) * (m₁ + m₂)) ^ 2 ≤ m₁ ^ 2 + m₂ ^ 2 := by
      rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith [sq_nonneg (m₁ - m₂)]
    exact Real.le_sqrt_of_sq_le hsq
  exact ⟨by linarith, by linarith⟩

theorem kerr_area_growth_witnesses_and_controls :
    kerrBinaryInitialArea 1 1 1 0 1 0 = 32 * Real.pi ∧
    kerrBinaryInitialArea 1 1 1 1 1 1 = 16 * Real.pi ∧
    kerrBinaryInitialArea 1 1 1 2 1 1 = 16 * Real.pi ∧
    kerrAreaPhysical 1 1 2 0 / kerrBinaryInitialArea 1 1 1 0 1 0 = 2 ∧
    kerrAreaPhysical 1 1 2 0 / kerrBinaryInitialArea 1 1 1 1 1 1 = 4 ∧
    kerrAreaDelta 1 1 1 1 1 1 1 0 = 0 ∧
    1 - (1 : ℝ) / (1 + 1) = 1 / 2 ∧
    kerrBinaryInitialArea 1 1 1 0 1 0 < 48 * Real.pi ∧
    areaGrowthRatio (kerrBinaryInitialArea 1 1 1 0 1 0) (kerrAreaPhysical 1 1 2 0)
      (48 * Real.pi) = 2 ∧
    areaGrowthRatio (kerrBinaryInitialArea 1 1 1 0 1 0) (kerrAreaPhysical 1 1 1 0)
      (48 * Real.pi) = -1 ∧
    areaGrowthRatio 2 3 1 = -1 ∧
    kerrAreaPhysical 1 1 2 0 / kerrBinaryInitialArea 1 1 1 2 1 1 = 4 ∧
    |(2 : ℝ)| ≠ 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hA10 : kerrAreaPhysical 1 1 1 0 = 16 * Real.pi := by
    rw [kerrAreaPhysical_zero_spin]; ring
  have hA20 : kerrAreaPhysical 1 1 2 0 = 64 * Real.pi := by
    rw [kerrAreaPhysical_zero_spin]; ring
  have hA11 : kerrAreaPhysical 1 1 1 1 = 8 * Real.pi := by
    rw [kerrAreaPhysical_extremal_spin]; ring
  have hA12 : kerrAreaPhysical 1 1 1 2 = 8 * Real.pi := by
    unfold kerrAreaPhysical
    have hrt : Real.sqrt (1 - (2 : ℝ) ^ 2) = 0 := Real.sqrt_eq_zero_of_nonpos (by norm_num)
    rw [hrt]
    ring
  have h00 : kerrBinaryInitialArea 1 1 1 0 1 0 = 32 * Real.pi := by
    unfold kerrBinaryInitialArea; rw [hA10]; ring
  have h11 : kerrBinaryInitialArea 1 1 1 1 1 1 = 16 * Real.pi := by
    unfold kerrBinaryInitialArea; rw [hA11]; ring
  have h21 : kerrBinaryInitialArea 1 1 1 2 1 1 = 16 * Real.pi := by
    unfold kerrBinaryInitialArea; rw [hA12, hA11]; ring
  refine ⟨h00, h11, h21, ?_, ?_, ?_, by norm_num, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · rw [hA20, h00]; field_simp [hpi.ne']; ring
  · rw [hA20, h11]; field_simp [hpi.ne']; ring
  · unfold kerrAreaDelta; rw [hA10, hA11]; ring
  · rw [h00]; linarith
  · unfold areaGrowthRatio; rw [h00, hA20]; field_simp [hpi.ne']; ring
  · unfold areaGrowthRatio; rw [h00, hA10]; field_simp [hpi.ne']; ring
  · unfold areaGrowthRatio; norm_num
  · rw [hA20, h21]; field_simp [hpi.ne']; ring

assert_pure_kernel areaGrowthRatio_sign_and_prediction_iff
assert_pure_kernel kerrAreaPhysical_le_lossless_spinless
assert_pure_kernel kerr_merger_areaGrowthRatio_upper_bound
assert_pure_kernel spinless_merger_area_growth_bounds
assert_pure_kernel spinless_merger_g_explicit_mass_bound
assert_pure_kernel spinning_merger_area_growth_bounds
assert_pure_kernel hawking_radiative_efficiency_ceilings
assert_pure_kernel kerr_area_growth_witnesses_and_controls

assert_no_sorry areaGrowthRatio_sign_and_prediction_iff
assert_no_sorry kerrAreaPhysical_le_lossless_spinless
assert_no_sorry kerr_merger_areaGrowthRatio_upper_bound
assert_no_sorry spinless_merger_area_growth_bounds
assert_no_sorry spinless_merger_g_explicit_mass_bound
assert_no_sorry spinning_merger_area_growth_bounds
assert_no_sorry hawking_radiative_efficiency_ceilings
assert_no_sorry kerr_area_growth_witnesses_and_controls

assert_statement_coupled areaGrowthRatio_sign_and_prediction_iff
  [areaGrowthRatio]
assert_statement_coupled kerrAreaPhysical_le_lossless_spinless
  [kerrAreaPhysical]
assert_statement_coupled kerr_merger_areaGrowthRatio_upper_bound
  [areaGrowthRatio, kerrBinaryInitialArea, kerrAreaPhysical]
assert_statement_coupled spinless_merger_area_growth_bounds
  [kerrBinaryInitialArea, kerrAreaDelta, kerrAreaPhysical]
assert_statement_coupled spinless_merger_g_explicit_mass_bound
  [areaGrowthRatio, kerrBinaryInitialArea, kerrAreaPhysical]
assert_statement_coupled spinning_merger_area_growth_bounds
  [kerrBinaryInitialArea, kerrAreaDelta, kerrAreaPhysical]
assert_statement_coupled hawking_radiative_efficiency_ceilings
  [kerrBinaryInitialArea, kerrAreaPhysical, Real.sqrt]

end KerrAreaGrowthRatio
end Holography
end PhysProof
