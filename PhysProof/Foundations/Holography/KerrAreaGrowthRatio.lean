import PhysProof.Foundations.Holography.KerrAreaSpinBridge

/-! Kerr Area Growth Ratio — Equivalence properties of normalized merger area growth g and exact no-energy-gain upper bounds on final area, fractional growth, g, and Hawking radiative efficiency from KerrAreaSpinBridge. -/

set_option linter.style.longLine false

namespace PhysProof
namespace Holography
namespace KerrAreaGrowthRatio

open KerrAreaSpinBridge

noncomputable def areaGrowthRatio (aBefore aAfter aPred : ℝ) : ℝ :=
  (aAfter - aBefore) / (aPred - aBefore)

noncomputable def kerrBinaryInitialArea (G c m₁ χ₁ m₂ χ₂ : ℝ) : ℝ :=
  kerrAreaPhysical G c m₁ χ₁ + kerrAreaPhysical G c m₂ χ₂

theorem areaGrowthRatio_sign_and_prediction_iff {aBefore aAfter aPred : ℝ}
    (hpred : aBefore < aPred) :
    (0 ≤ areaGrowthRatio aBefore aAfter aPred ↔ aBefore ≤ aAfter) ∧
    (areaGrowthRatio aBefore aAfter aPred = 1 ↔ aAfter = aPred) ∧
    (areaGrowthRatio aBefore aAfter aPred < 0 ↔ aAfter < aBefore) ∧
    (∀ s : ℝ, s ≠ 0 →
      areaGrowthRatio (s * aBefore) (s * aAfter) (s * aPred) =
        areaGrowthRatio aBefore aAfter aPred) := by
  sorry

theorem kerrAreaPhysical_le_lossless_spinless {G c Mf χf Mtot : ℝ}
    (hG : G ≠ 0) (hc : c ≠ 0) (hMf : 0 < Mf) (hMle : Mf ≤ Mtot) :
    kerrAreaPhysical G c Mf χf ≤ kerrAreaPhysical G c Mtot 0 ∧
    (kerrAreaPhysical G c Mf χf = kerrAreaPhysical G c Mtot 0 ↔ Mf = Mtot ∧ χf = 0) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

end KerrAreaGrowthRatio
end Holography
end PhysProof
