import PhysProof.Validation.CondensedMatter.SuperconductorTest
import PhysProof.Validation.CondensedMatter.CondensedMatterClassicsTest
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Aluminum Pippard Penetration — Evaluates the local London penetration depth λ_L² = m_e/(μ₀ n e²) of free-electron aluminium exactly. -/

set_option linter.style.longLine false

namespace PhysProof.AluminumPippardPenetration

noncomputable def londonDepthSq (m μ0 n e : ℝ) : ℝ := m / (μ0 * n * e ^ 2)

noncomputable def electronMassSI : ℝ := 91093837139 / 10 ^ 41

noncomputable def vacuumPermeabilitySI : ℝ := 125663706127 / 10 ^ 17

noncomputable def elementaryChargeSI : ℝ := 1602176634 / 10 ^ 28

noncomputable def aluminumElectronDensity : ℝ := 1806 * 10 ^ 26

noncomputable def londonDepthSqNm (n : ℝ) : ℝ :=
  10 ^ 18 * londonDepthSq electronMassSI vacuumPermeabilitySI n elementaryChargeSI

noncomputable def londonDepthNm (n : ℝ) : ℝ := Real.sqrt (londonDepthSqNm n)

noncomputable def londonConstNm : ℝ :=
  10 ^ 18 * electronMassSI / (vacuumPermeabilitySI * elementaryChargeSI ^ 2)

theorem londonDepthSqNm_eq (n : ℝ) : londonDepthSqNm n = londonConstNm / n := by
  unfold londonDepthSqNm londonDepthSq londonConstNm
  ring

theorem londonDepthSqNm_bracket :
    (15636 / 100 : ℝ) < londonDepthSqNm aluminumElectronDensity ∧
      londonDepthSqNm aluminumElectronDensity < 15637 / 100 := by
  rw [londonDepthSqNm_eq]
  unfold londonConstNm electronMassSI vacuumPermeabilitySI elementaryChargeSI
    aluminumElectronDensity
  constructor <;> norm_num

theorem londonDepthNm_bracket :
    (12504 / 1000 : ℝ) < londonDepthNm aluminumElectronDensity ∧
      londonDepthNm aluminumElectronDensity < 12505 / 1000 := by
  obtain ⟨h1, h2⟩ := londonDepthSqNm_bracket
  unfold londonDepthNm
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    have : (12504 / 1000 : ℝ) ^ 2 < 15636 / 100 := by norm_num
    linarith
  · rw [Real.sqrt_lt' (by norm_num)]
    have : (15637 / 100 : ℝ) < (12505 / 1000) ^ 2 := by norm_num
    linarith

theorem londonDepthNm_lt_30 (n : ℝ) (hn : 32 * 10 ^ 27 ≤ n) : londonDepthNm n < 30 := by
  have hn0 : 0 < n := lt_of_lt_of_le (by norm_num) hn
  unfold londonDepthNm
  rw [Real.sqrt_lt' (by norm_num), londonDepthSqNm_eq, div_lt_iff₀ hn0]
  have hK : londonConstNm < 30 ^ 2 * (32 * 10 ^ 27) := by
    unfold londonConstNm electronMassSI vacuumPermeabilitySI elementaryChargeSI
    norm_num
  nlinarith

theorem londonDepthNm_misses (n : ℝ) (hn : 32 * 10 ^ 27 ≤ n) :
    (∀ x ∈ TestablePrediction.theoreticalBound (alpha := LondonPenetrationAlTest),
        londonDepthNm n < x) ∧
      (∀ x ∈ london_penetration_al.interval, londonDepthNm n < x) ∧
      londonDepthNm n ∉ TestablePrediction.theoreticalBound (alpha := LondonPenetrationAlTest) ∧
      londonDepthNm n ∉ london_penetration_al.interval := by
  have hl := londonDepthNm_lt_30 n hn
  have hband : ∀ x ∈ TestablePrediction.theoreticalBound (alpha := LondonPenetrationAlTest),
      londonDepthNm n < x := by
    intro x hx
    change x ∈ Set.Icc (30 : ℝ) 70 at hx
    exact lt_of_lt_of_le hl hx.1
  have hint : ∀ x ∈ london_penetration_al.interval, londonDepthNm n < x := by
    intro x hx
    rw [Measurement.interval, Set.mem_Icc] at hx
    simp only [london_penetration_al] at hx
    push_cast at hx
    linarith [hx.1]
  exact ⟨hband, hint, fun h => lt_irrefl _ (hband _ h), fun h => lt_irrefl _ (hint _ h)⟩

theorem aluminumLondonDepth_misses :
    londonDepthNm aluminumElectronDensity < 30 ∧
      londonDepthNm aluminumElectronDensity ∉
        TestablePrediction.theoreticalBound (alpha := LondonPenetrationAlTest) ∧
      londonDepthNm aluminumElectronDensity ∉ london_penetration_al.interval := by
  have hn : (32 * 10 ^ 27 : ℝ) ≤ aluminumElectronDensity := by
    unfold aluminumElectronDensity; norm_num
  exact ⟨londonDepthNm_lt_30 _ hn, (londonDepthNm_misses _ hn).2.2.1,
    (londonDepthNm_misses _ hn).2.2.2⟩

theorem londonDepthNm_in_band_at_31 :
    londonDepthNm (31 * 10 ^ 27) ∈
      TestablePrediction.theoreticalBound (alpha := LondonPenetrationAlTest) := by
  change londonDepthNm (31 * 10 ^ 27) ∈ Set.Icc (30 : ℝ) 70
  unfold londonDepthNm
  rw [londonDepthSqNm_eq]
  constructor
  · refine ((Real.lt_sqrt (by norm_num)).2 ?_).le
    unfold londonConstNm electronMassSI vacuumPermeabilitySI elementaryChargeSI
    norm_num
  · rw [Real.sqrt_le_left (by norm_num)]
    unfold londonConstNm electronMassSI vacuumPermeabilitySI elementaryChargeSI
    norm_num

theorem londonDepthNm_density_threshold_needed :
    ¬ ∀ n : ℝ, 31 * 10 ^ 27 ≤ n → londonDepthNm n < 30 := by
  intro H
  have h1 := H (31 * 10 ^ 27) le_rfl
  have h2 := londonDepthNm_in_band_at_31
  change londonDepthNm (31 * 10 ^ 27) ∈ Set.Icc (30 : ℝ) 70 at h2
  linarith [h2.1]

theorem sqrt3_bracket :
    (17320508 / 10 ^ 7 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 17320509 / 10 ^ 7 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem rat_lt_pi : (3141592 / 10 ^ 6 : ℝ) < Real.pi := by
  have := Real.pi_gt_d6
  norm_num at this ⊢
  linarith

theorem pi_lt_rat : Real.pi < 3141593 / 10 ^ 6 := by
  have := Real.pi_lt_d6
  norm_num at this ⊢
  linarith

noncomputable def pippardDiffuseCoeff : ℝ := Real.sqrt 3 / (2 * Real.pi)

noncomputable def pippardSpecularCoeff : ℝ := (8 / 9) ^ 3 * pippardDiffuseCoeff

theorem pippardDiffuseCoeff_bracket :
    (27566 / 10 ^ 5 : ℝ) < pippardDiffuseCoeff ∧ pippardDiffuseCoeff < 27567 / 10 ^ 5 := by
  obtain ⟨hs1, hs2⟩ := sqrt3_bracket
  have hp1 := rat_lt_pi
  have hp2 := pi_lt_rat
  have hpi : 0 < Real.pi := Real.pi_pos
  unfold pippardDiffuseCoeff
  constructor
  · rw [lt_div_iff₀ (by positivity)]; linarith
  · rw [div_lt_iff₀ (by positivity)]; linarith

theorem pippardSpecularCoeff_bracket :
    (8 / 9) ^ 3 * (27566 / 10 ^ 5 : ℝ) < pippardSpecularCoeff ∧
      pippardSpecularCoeff < (8 / 9) ^ 3 * (27567 / 10 ^ 5) := by
  obtain ⟨h1, h2⟩ := pippardDiffuseCoeff_bracket
  unfold pippardSpecularCoeff
  constructor <;> nlinarith

theorem pippardSpecularCoeff_le_diffuse : pippardSpecularCoeff ≤ pippardDiffuseCoeff := by
  have h := pippardDiffuseCoeff_bracket.1
  unfold pippardSpecularCoeff
  nlinarith

theorem cube_bounds_of_product {c ξ L lam c₀ c₁ ξ₀ ξ₁ L₀ L₁ lo hi : ℝ}
    (hc₀ : 0 ≤ c₀) (hξ₀ : 0 ≤ ξ₀) (hL₀ : 0 ≤ L₀)
    (hc : c₀ ≤ c ∧ c ≤ c₁) (hξ : ξ₀ ≤ ξ ∧ ξ ≤ ξ₁) (hL : L₀ ≤ L ∧ L ≤ L₁)
    (hlo : lo ^ 3 ≤ c₀ * ξ₀ * L₀) (hhi : c₁ * ξ₁ * L₁ ≤ hi ^ 3)
    (hrel : lam ^ 3 = c * ξ * L) : lo ≤ lam ∧ lam ≤ hi := by
  have hodd : Odd 3 := by decide
  have hc0 : 0 ≤ c := hc₀.trans hc.1
  have hξ0 : 0 ≤ ξ := hξ₀.trans hξ.1
  have hL0 : 0 ≤ L := hL₀.trans hL.1
  have hc1 : 0 ≤ c₁ := hc0.trans hc.2
  have hξ1 : 0 ≤ ξ₁ := hξ0.trans hξ.2
  have h1 : c₀ * ξ₀ * L₀ ≤ c * ξ * L :=
    mul_le_mul (mul_le_mul hc.1 hξ.1 hξ₀ hc0) hL.1 hL₀ (mul_nonneg hc0 hξ0)
  have h2 : c * ξ * L ≤ c₁ * ξ₁ * L₁ :=
    mul_le_mul (mul_le_mul hc.2 hξ.2 hξ0 hc1) hL.2 hL0 (mul_nonneg hc1 hξ1)
  constructor
  · exact hodd.pow_le_pow.mp (by rw [hrel]; linarith)
  · exact hodd.pow_le_pow.mp (by rw [hrel]; linarith)

theorem coherence_interval_bounds {ξ : ℝ} (hξ : ξ ∈ aluminum_coherence_length.interval) :
    1500 ≤ ξ ∧ ξ ≤ 1700 := by
  rw [Measurement.interval, Set.mem_Icc] at hξ
  simp only [aluminum_coherence_length] at hξ
  push_cast at hξ
  constructor <;> linarith [hξ.1, hξ.2]

theorem pippard_depth_mem {c ξ lam : ℝ}
    (hc : pippardSpecularCoeff ≤ c ∧ c ≤ pippardDiffuseCoeff)
    (hξ : ξ ∈ aluminum_coherence_length.interval)
    (hrel : lam ^ 3 = c * ξ * londonDepthSqNm aluminumElectronDensity) :
    (356 / 10 : ℝ) ≤ lam ∧ lam ≤ 42 := by
  obtain ⟨hs1, -⟩ := pippardSpecularCoeff_bracket
  obtain ⟨-, hd2⟩ := pippardDiffuseCoeff_bracket
  obtain ⟨hL1, hL2⟩ := londonDepthSqNm_bracket
  exact cube_bounds_of_product (c₀ := (8 / 9) ^ 3 * (27566 / 10 ^ 5)) (c₁ := 27567 / 10 ^ 5)
    (ξ₀ := 1500) (ξ₁ := 1700) (L₀ := 15636 / 100) (L₁ := 15637 / 100)
    (by norm_num) (by norm_num) (by norm_num)
    ⟨hs1.le.trans hc.1, hc.2.trans hd2.le⟩ (coherence_interval_bounds hξ) ⟨hL1.le, hL2.le⟩
    (by norm_num) (by norm_num) hrel

theorem pippardDiffuse_depth_mem {ξ lam : ℝ} (hξ : ξ ∈ aluminum_coherence_length.interval)
    (hrel : lam ^ 3 = pippardDiffuseCoeff * ξ * londonDepthSqNm aluminumElectronDensity) :
    (40 : ℝ) ≤ lam ∧ lam ≤ 42 := by
  obtain ⟨hd1, hd2⟩ := pippardDiffuseCoeff_bracket
  obtain ⟨hL1, hL2⟩ := londonDepthSqNm_bracket
  exact cube_bounds_of_product (c₀ := 27566 / 10 ^ 5) (c₁ := 27567 / 10 ^ 5)
    (ξ₀ := 1500) (ξ₁ := 1700) (L₀ := 15636 / 100) (L₁ := 15637 / 100)
    (by norm_num) (by norm_num) (by norm_num)
    ⟨hd1.le, hd2.le⟩ (coherence_interval_bounds hξ) ⟨hL1.le, hL2.le⟩
    (by norm_num) (by norm_num) hrel

theorem pippardSpecular_depth_mem {ξ lam : ℝ} (hξ : ξ ∈ aluminum_coherence_length.interval)
    (hrel : lam ^ 3 = pippardSpecularCoeff * ξ * londonDepthSqNm aluminumElectronDensity) :
    (356 / 10 : ℝ) ≤ lam ∧ lam ≤ 373 / 10 := by
  obtain ⟨hs1, hs2⟩ := pippardSpecularCoeff_bracket
  obtain ⟨hL1, hL2⟩ := londonDepthSqNm_bracket
  exact cube_bounds_of_product (c₀ := (8 / 9) ^ 3 * (27566 / 10 ^ 5))
    (c₁ := (8 / 9) ^ 3 * (27567 / 10 ^ 5))
    (ξ₀ := 1500) (ξ₁ := 1700) (L₀ := 15636 / 100) (L₁ := 15637 / 100)
    (by norm_num) (by norm_num) (by norm_num)
    ⟨hs1.le, hs2.le⟩ (coherence_interval_bounds hξ) ⟨hL1.le, hL2.le⟩
    (by norm_num) (by norm_num) hrel

theorem pippard_in_band_below_measurement {c ξ lam : ℝ}
    (hc : pippardSpecularCoeff ≤ c ∧ c ≤ pippardDiffuseCoeff)
    (hξ : ξ ∈ aluminum_coherence_length.interval)
    (hrel : lam ^ 3 = c * ξ * londonDepthSqNm aluminumElectronDensity) :
    lam ∈ TestablePrediction.theoreticalBound (alpha := LondonPenetrationAlTest) ∧
      lam < 45 ∧
      (∀ x ∈ london_penetration_al.interval, lam < x) ∧
      lam ∉ london_penetration_al.interval := by
  obtain ⟨h1, h2⟩ := pippard_depth_mem hc hξ hrel
  have hint : ∀ x ∈ london_penetration_al.interval, lam < x := by
    intro x hx
    rw [Measurement.interval, Set.mem_Icc] at hx
    simp only [london_penetration_al] at hx
    push_cast at hx
    linarith [hx.1]
  refine ⟨?_, by linarith, hint, fun h => lt_irrefl _ (hint _ h)⟩
  change lam ∈ Set.Icc (30 : ℝ) 70
  exact ⟨by linarith, by linarith⟩

noncomputable def pippardDepth (c ξ L : ℝ) : ℝ := (c * ξ * L) ^ ((3 : ℕ) : ℝ)⁻¹

theorem pippardDepth_cube {c ξ L : ℝ} (h : 0 ≤ c * ξ * L) :
    pippardDepth c ξ L ^ 3 = c * ξ * L :=
  Real.rpow_inv_natCast_pow h (by norm_num)

theorem cube_eq_unique {a b x : ℝ} (ha : a ^ 3 = x) (hb : b ^ 3 = x) : a = b :=
  (show Odd 3 by decide).pow_inj.mp (ha.trans hb.symm)

theorem pippard_exists_unique {c ξ : ℝ}
    (hc : pippardSpecularCoeff ≤ c ∧ c ≤ pippardDiffuseCoeff)
    (hξ : ξ ∈ aluminum_coherence_length.interval) :
    ∃! lam : ℝ, lam ^ 3 = c * ξ * londonDepthSqNm aluminumElectronDensity := by
  have hc0 : 0 ≤ c := by
    have := pippardSpecularCoeff_bracket.1
    have hpos : (0 : ℝ) < (8 / 9) ^ 3 * (27566 / 10 ^ 5) := by norm_num
    linarith [hc.1]
  have hξ0 : 0 ≤ ξ := by linarith [(coherence_interval_bounds hξ).1]
  have hL0 : 0 ≤ londonDepthSqNm aluminumElectronDensity := by
    linarith [londonDepthSqNm_bracket.1]
  have h : 0 ≤ c * ξ * londonDepthSqNm aluminumElectronDensity := by positivity
  exact ⟨pippardDepth c ξ _, pippardDepth_cube h,
    fun y hy => cube_eq_unique hy (pippardDepth_cube h)⟩

theorem specular_eq_eight_ninths_diffuse {ξ L lamS lamD : ℝ}
    (hS : lamS ^ 3 = pippardSpecularCoeff * ξ * L)
    (hD : lamD ^ 3 = pippardDiffuseCoeff * ξ * L) : lamS = 8 / 9 * lamD := by
  refine cube_eq_unique hS ?_
  rw [mul_pow, hD]
  unfold pippardSpecularCoeff
  ring

theorem pippard_enhancement {c ξ lam : ℝ}
    (hc : pippardSpecularCoeff ≤ c ∧ c ≤ pippardDiffuseCoeff)
    (hξ : ξ ∈ aluminum_coherence_length.interval)
    (hrel : lam ^ 3 = c * ξ * londonDepthSqNm aluminumElectronDensity) :
    (28 / 10 : ℝ) < lam / londonDepthNm aluminumElectronDensity ∧
      lam / londonDepthNm aluminumElectronDensity < 34 / 10 := by
  obtain ⟨h1, h2⟩ := pippard_depth_mem hc hξ hrel
  obtain ⟨l1, l2⟩ := londonDepthNm_bracket
  have hl0 : 0 < londonDepthNm aluminumElectronDensity := by linarith
  constructor
  · rw [lt_div_iff₀ hl0]; nlinarith
  · rw [div_lt_iff₀ hl0]; nlinarith

theorem pippard_regime_selfconsistent {c ξ lam : ℝ}
    (hc : pippardSpecularCoeff ≤ c ∧ c ≤ pippardDiffuseCoeff)
    (hξ : ξ ∈ aluminum_coherence_length.interval)
    (hrel : lam ^ 3 = c * ξ * londonDepthSqNm aluminumElectronDensity) :
    lam / ξ < 3 / 100 := by
  obtain ⟨-, h2⟩ := pippard_depth_mem hc hξ hrel
  obtain ⟨hξ1, -⟩ := coherence_interval_bounds hξ
  rw [div_lt_iff₀ (by linarith)]
  linarith

theorem diffuse_cube_law {ξ L k : ℝ} (hK : k ^ 3 * (4 * ξ * L) = 3 * Real.pi) :
    (Real.pi / (k * (2 * Real.pi / Real.sqrt 3))) ^ 3 = pippardDiffuseCoeff * ξ * L := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 3 := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk : k ≠ 0 := by
    rintro rfl
    norm_num at hK
  unfold pippardDiffuseCoeff
  field_simp
  linear_combination Real.pi * hs - hK

theorem specular_cube_law {ξ L k : ℝ} (hK : k ^ 3 * (4 * ξ * L) = 3 * Real.pi) :
    (2 / Real.pi * (2 * Real.pi / (3 * Real.sqrt 3)) / k) ^ 3 =
      pippardSpecularCoeff * ξ * L := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 3 := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk : k ≠ 0 := by
    rintro rfl
    norm_num at hK
  unfold pippardSpecularCoeff pippardDiffuseCoeff
  field_simp
  linear_combination (-13824 * k ^ 3 * ξ * L * (Real.sqrt 3 ^ 2 + 3)) * hs - 31104 * hK

section TailIntegrals

open Filter Topology MeasureTheory Set

theorem quad_pos (x : ℝ) : 0 < x ^ 2 - x + 1 := by nlinarith [sq_nonneg (x - 1 / 2)]

theorem sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem sqrt3_pos : 0 < Real.sqrt 3 := by positivity

noncomputable def atanPart (x : ℝ) : ℝ := Real.arctan ((2 * x - 1) / Real.sqrt 3)

noncomputable def logPart (x : ℝ) : ℝ := Real.log (x ^ 2 - x + 1) - 2 * Real.log (x + 1)

theorem atanPart_zero : atanPart 0 = -(Real.pi / 6) := by
  unfold atanPart
  have : (2 * (0 : ℝ) - 1) / Real.sqrt 3 = -(Real.sqrt 3)⁻¹ := by
    rw [neg_inv]; field_simp; ring
  rw [this, Real.arctan_neg, Real.arctan_inv_sqrt_three]

theorem logPart_zero : logPart 0 = 0 := by
  unfold logPart; norm_num

theorem atanPart_tendsto : Tendsto atanPart atTop (𝓝 (Real.pi / 2)) := by
  have h1 : Tendsto (fun x : ℝ => (2 * x - 1) / Real.sqrt 3) atTop atTop := by
    apply Tendsto.atTop_div_const sqrt3_pos
    have : Tendsto (fun x : ℝ => 2 * x) atTop atTop := tendsto_id.const_mul_atTop two_pos
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1) this
  exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h1

theorem logPart_tendsto : Tendsto logPart atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hr : Tendsto (fun x : ℝ => (1 - x⁻¹ + x⁻¹ ^ 2) / (1 + x⁻¹) ^ 2) atTop
      (𝓝 ((1 - 0 + 0 ^ 2) / (1 + 0) ^ 2)) :=
    ((tendsto_const_nhds.sub ht).add (ht.pow 2)).div
      ((tendsto_const_nhds.add ht).pow 2) (by norm_num)
  have h1 : ((1 : ℝ) - 0 + 0 ^ 2) / (1 + 0) ^ 2 = 1 := by norm_num
  rw [h1] at hr
  have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hr
  rw [Real.log_one] at hlog
  refine hlog.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hx1 : 0 < x + 1 := by linarith
  have hq := quad_pos x
  unfold logPart
  have hratio : (1 - x⁻¹ + x⁻¹ ^ 2) / (1 + x⁻¹) ^ 2 = (x ^ 2 - x + 1) / (x + 1) ^ 2 := by
    field_simp
  simp only [Function.comp]
  rw [hratio, Real.log_div hq.ne' (by positivity), Real.log_pow]
  push_cast
  ring

noncomputable def specAnti (x : ℝ) : ℝ := logPart x / 6 + atanPart x / Real.sqrt 3

theorem hasDerivAt_logLin (x : ℝ) (hx1 : x + 1 ≠ 0) :
    HasDerivAt (fun y : ℝ => Real.log (y + 1)) (1 / (x + 1)) x :=
  (((hasDerivAt_id' x).add_const 1).log hx1).congr_deriv (by simp)

theorem hasDerivAt_logQuad (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.log (y ^ 2 - y + 1)) ((2 * x - 1) / (x ^ 2 - x + 1)) x := by
  have h1 : HasDerivAt (fun y : ℝ => y ^ 2 - y + 1) (2 * x - 1) x :=
    (((hasDerivAt_pow 2 x).sub (hasDerivAt_id' x)).add_const 1).congr_deriv (by norm_num)
  exact h1.log (quad_pos x).ne'

theorem hasDerivAt_atanPart (x : ℝ) :
    HasDerivAt atanPart (1 / (1 + ((2 * x - 1) / Real.sqrt 3) ^ 2) * (2 / Real.sqrt 3)) x :=
  ((((hasDerivAt_id' x).const_mul 2).sub_const 1).div_const (Real.sqrt 3)).arctan.congr_deriv
    (by ring)

theorem atan_deriv_eq (x : ℝ) :
    1 / (1 + ((2 * x - 1) / Real.sqrt 3) ^ 2) * (2 / Real.sqrt 3) / Real.sqrt 3 =
      1 / (2 * (x ^ 2 - x + 1)) := by
  have hs := sqrt3_sq
  have hs0 := sqrt3_pos
  have hq := quad_pos x
  have key : 1 + ((2 * x - 1) / Real.sqrt 3) ^ 2 = 4 * (x ^ 2 - x + 1) / 3 := by
    rw [div_pow, hs]; ring
  have hq' : x ^ 2 - x + 1 ≠ 0 := hq.ne'
  rw [key]
  field_simp
  linear_combination (-4 * (x ^ 2 - x + 1)⁻¹) * hs

theorem specAnti_hasDerivAt (x : ℝ) (hx : 0 ≤ x) :
    HasDerivAt specAnti (x / (x ^ 3 + 1)) x := by
  have hx1 : x + 1 ≠ 0 := by positivity
  have hq := quad_pos x
  have h := (((hasDerivAt_logQuad x).sub ((hasDerivAt_logLin x hx1).const_mul 2)).div_const 6).add
    ((hasDerivAt_atanPart x).div_const (Real.sqrt 3))
  refine h.congr_deriv ?_
  rw [atan_deriv_eq]
  have hx3 : x ^ 3 + 1 = (x + 1) * (x ^ 2 - x + 1) := by ring
  have hq' : x ^ 2 - x + 1 ≠ 0 := hq.ne'
  have hqinv : (x ^ 2 - x + 1) * (x ^ 2 - x + 1)⁻¹ = 1 := mul_inv_cancel₀ hq'
  rw [hx3]
  field_simp
  linear_combination 4 * hqinv

theorem integral_x_div_cube_add_one :
    ∫ x in Ioi (0 : ℝ), x / (x ^ 3 + 1) = 2 * Real.pi / (3 * Real.sqrt 3) := by
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt specAnti (x / (x ^ 3 + 1)) x :=
    fun x hx => specAnti_hasDerivAt x hx
  have hpos : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ x / (x ^ 3 + 1) := by
    intro x hx
    have : (0 : ℝ) < x := hx
    positivity
  have hlim : Tendsto specAnti atTop (𝓝 (0 / 6 + Real.pi / 2 / Real.sqrt 3)) :=
    (logPart_tendsto.div_const 6).add (atanPart_tendsto.div_const (Real.sqrt 3))
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim]
  unfold specAnti
  rw [logPart_zero, atanPart_zero]
  have hs0 := sqrt3_pos
  field_simp
  ring

noncomputable def diffG (x : ℝ) : ℝ := -logPart x / 6 + atanPart x / Real.sqrt 3

theorem diffG_hasDerivAt (x : ℝ) (hx : 0 ≤ x) :
    HasDerivAt diffG (1 / (x ^ 3 + 1)) x := by
  have hx1 : x + 1 ≠ 0 := by positivity
  have hq := quad_pos x
  have h := ((((hasDerivAt_logQuad x).sub ((hasDerivAt_logLin x hx1).const_mul 2)).neg).div_const 6).add
    ((hasDerivAt_atanPart x).div_const (Real.sqrt 3))
  refine h.congr_deriv ?_
  rw [atan_deriv_eq]
  have hx3 : x ^ 3 + 1 = (x + 1) * (x ^ 2 - x + 1) := by ring
  have hq' : x ^ 2 - x + 1 ≠ 0 := hq.ne'
  have hqinv : (x ^ 2 - x + 1) * (x ^ 2 - x + 1)⁻¹ = 1 := mul_inv_cancel₀ hq'
  rw [hx3]
  field_simp
  linear_combination (-4) * hqinv

noncomputable def diffAnti (x : ℝ) : ℝ := x * Real.log (1 + (x ^ 3)⁻¹) + 3 * diffG x

theorem diffAnti_hasDerivAt (x : ℝ) (hx : 0 < x) :
    HasDerivAt diffAnti (Real.log (1 + (x ^ 3)⁻¹)) x := by
  have hx3 : x ^ 3 ≠ 0 := by positivity
  have hpos : 1 + (x ^ 3)⁻¹ ≠ 0 := by positivity
  have hinv : HasDerivAt (fun y : ℝ => (y ^ 3)⁻¹) (-(3 * x ^ 2) / (x ^ 3) ^ 2) x :=
    ((hasDerivAt_pow 3 x).fun_inv hx3).congr_deriv (by norm_num)
  have hlog : HasDerivAt (fun y : ℝ => Real.log (1 + (y ^ 3)⁻¹))
      (-(3 * x ^ 2) / (x ^ 3) ^ 2 / (1 + (x ^ 3)⁻¹)) x :=
    (hinv.const_add 1).log hpos
  have h := ((hasDerivAt_id' x).mul hlog).add ((diffG_hasDerivAt x hx.le).const_mul 3)
  refine h.congr_deriv ?_
  have hx1 : x ^ 3 + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem diffAnti_continuousWithinAt : ContinuousWithinAt diffAnti (Ici 0) 0 := by
  have hA : ContinuousAt (fun y : ℝ => y * Real.log (y ^ 3 + 1) - 3 * (y * Real.log y)) 0 := by
    have h1 : ContinuousAt (fun y : ℝ => y * Real.log (y ^ 3 + 1)) 0 :=
      continuousAt_id.mul (ContinuousAt.log (by fun_prop) (by norm_num))
    exact h1.sub (Real.continuous_mul_log.continuousAt.const_mul 3)
  have hG : ContinuousAt (fun y : ℝ => 3 * diffG y) 0 :=
    ((diffG_hasDerivAt 0 le_rfl).continuousAt).const_mul 3
  have hsum := (hA.add hG).continuousWithinAt (s := Ici (0 : ℝ))
  refine hsum.congr (fun y hy => ?_) ?_
  · change diffAnti y = (y * Real.log (y ^ 3 + 1) - 3 * (y * Real.log y)) + 3 * diffG y
    unfold diffAnti
    rcases (show (0 : ℝ) ≤ y from hy).eq_or_lt with h | h
    · subst h; simp
    · have hy3 : y ^ 3 ≠ 0 := by positivity
      have : 1 + (y ^ 3)⁻¹ = (y ^ 3 + 1) / y ^ 3 := by field_simp
      rw [this, Real.log_div (by positivity) hy3, Real.log_pow]
      push_cast
      ring
  · unfold diffAnti; simp

theorem xlog_tendsto : Tendsto (fun x : ℝ => x * Real.log (1 + (x ^ 3)⁻¹)) atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => x⁻¹ ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have : 0 ≤ Real.log (1 + (x ^ 3)⁻¹) := Real.log_nonneg (by
      have : 0 ≤ (x ^ 3)⁻¹ := by positivity
      linarith)
    positivity
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hl : Real.log (1 + (x ^ 3)⁻¹) ≤ (x ^ 3)⁻¹ := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + (x ^ 3)⁻¹ by positivity)
      linarith
    calc x * Real.log (1 + (x ^ 3)⁻¹) ≤ x * (x ^ 3)⁻¹ :=
          mul_le_mul_of_nonneg_left hl hx.le
      _ = x⁻¹ ^ 2 := by field_simp

theorem integral_log_one_add_inv_cube :
    ∫ x in Ioi (0 : ℝ), Real.log (1 + (x ^ 3)⁻¹) = 2 * Real.pi / Real.sqrt 3 := by
  have hpos : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ Real.log (1 + (x ^ 3)⁻¹) := by
    intro x hx
    have : (0 : ℝ) < x := hx
    exact Real.log_nonneg (by have : 0 ≤ (x ^ 3)⁻¹ := by positivity
                              linarith)
  have hlimG : Tendsto diffG atTop (𝓝 (-0 / 6 + Real.pi / 2 / Real.sqrt 3)) :=
    ((logPart_tendsto.neg).div_const 6).add (atanPart_tendsto.div_const (Real.sqrt 3))
  have hlim : Tendsto diffAnti atTop (𝓝 (0 + 3 * (-0 / 6 + Real.pi / 2 / Real.sqrt 3))) :=
    xlog_tendsto.add (hlimG.const_mul 3)
  rw [integral_Ioi_of_hasDerivAt_of_nonneg diffAnti_continuousWithinAt
    (fun x hx => diffAnti_hasDerivAt x hx) hpos hlim]
  unfold diffAnti diffG
  rw [logPart_zero, atanPart_zero]
  have hs0 := sqrt3_pos
  simp
  field_simp
  ring

noncomputable def specularDepth (K : ℝ → ℝ) : ℝ :=
  2 / Real.pi * ∫ q in Ioi (0 : ℝ), 1 / (q ^ 2 + K q)

noncomputable def diffuseDepth (K : ℝ → ℝ) : ℝ :=
  Real.pi / ∫ q in Ioi (0 : ℝ), Real.log (1 + K q / q ^ 2)

noncomputable def pippardTail (ξ L : ℝ) : ℝ → ℝ := fun q => 3 * Real.pi / (4 * ξ * L) / q

theorem integral_specular_tail {k : ℝ} (hk : 0 < k) :
    ∫ q in Ioi (0 : ℝ), 1 / (q ^ 2 + k ^ 3 / q) = 2 * Real.pi / (3 * Real.sqrt 3) / k := by
  have hcomp := integral_comp_mul_left_Ioi (fun q : ℝ => 1 / (q ^ 2 + k ^ 3 / q)) 0 hk
  rw [mul_zero, smul_eq_mul] at hcomp
  have heq : ∫ x in Ioi (0 : ℝ), 1 / ((k * x) ^ 2 + k ^ 3 / (k * x)) =
      ∫ x in Ioi (0 : ℝ), (k ^ 2)⁻¹ * (x / (x ^ 3 + 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx0 : (0 : ℝ) < x := hx
    have : x ^ 3 + 1 ≠ 0 := by positivity
    field_simp
  rw [heq, integral_const_mul, integral_x_div_cube_add_one] at hcomp
  have hk0 : k ≠ 0 := hk.ne'
  set I := ∫ q in Ioi (0 : ℝ), 1 / (q ^ 2 + k ^ 3 / q)
  calc I = k * (k⁻¹ * I) := by field_simp
    _ = k * ((k ^ 2)⁻¹ * (2 * Real.pi / (3 * Real.sqrt 3))) := by rw [← hcomp]
    _ = 2 * Real.pi / (3 * Real.sqrt 3) / k := by field_simp

theorem integral_diffuse_tail {k : ℝ} (hk : 0 < k) :
    ∫ q in Ioi (0 : ℝ), Real.log (1 + k ^ 3 / q / q ^ 2) = k * (2 * Real.pi / Real.sqrt 3) := by
  have hcomp := integral_comp_mul_left_Ioi (fun q : ℝ => Real.log (1 + k ^ 3 / q / q ^ 2)) 0 hk
  rw [mul_zero, smul_eq_mul] at hcomp
  have heq : ∫ x in Ioi (0 : ℝ), Real.log (1 + k ^ 3 / (k * x) / (k * x) ^ 2) =
      ∫ x in Ioi (0 : ℝ), Real.log (1 + (x ^ 3)⁻¹) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx0 : (0 : ℝ) < x := hx
    have hk0 : k ≠ 0 := hk.ne'
    congr 2
    field_simp
  rw [heq, integral_log_one_add_inv_cube] at hcomp
  have hk0 : k ≠ 0 := hk.ne'
  set I := ∫ q in Ioi (0 : ℝ), Real.log (1 + k ^ 3 / q / q ^ 2)
  calc I = k * (k⁻¹ * I) := by field_simp
    _ = k * (2 * Real.pi / Real.sqrt 3) := by rw [← hcomp]

theorem specularDepth_tail {k : ℝ} (hk : 0 < k) :
    specularDepth (fun q => k ^ 3 / q) = 2 / Real.pi * (2 * Real.pi / (3 * Real.sqrt 3)) / k := by
  unfold specularDepth
  rw [integral_specular_tail hk]
  ring

theorem diffuseDepth_tail {k : ℝ} (hk : 0 < k) :
    diffuseDepth (fun q => k ^ 3 / q) = Real.pi / (k * (2 * Real.pi / Real.sqrt 3)) := by
  unfold diffuseDepth
  rw [integral_diffuse_tail hk]

theorem tail_cube_root {ξ L : ℝ} (hξ : 0 < ξ) (hL : 0 < L) :
    ∃ k : ℝ, 0 < k ∧ pippardTail ξ L = (fun q => k ^ 3 / q) ∧
      k ^ 3 * (4 * ξ * L) = 3 * Real.pi := by
  have ha : 0 < 3 * Real.pi / (4 * ξ * L) := by positivity
  refine ⟨(3 * Real.pi / (4 * ξ * L)) ^ ((3 : ℕ) : ℝ)⁻¹, Real.rpow_pos_of_pos ha _, ?_, ?_⟩
  · rw [Real.rpow_inv_natCast_pow ha.le (by norm_num)]
    rfl
  · rw [Real.rpow_inv_natCast_pow ha.le (by norm_num)]
    field_simp

theorem specularDepth_pippardTail_cube {ξ L : ℝ} (hξ : 0 < ξ) (hL : 0 < L) :
    specularDepth (pippardTail ξ L) ^ 3 = pippardSpecularCoeff * ξ * L := by
  obtain ⟨k, hk, hfun, hK⟩ := tail_cube_root hξ hL
  rw [hfun, specularDepth_tail hk]
  exact specular_cube_law hK

theorem diffuseDepth_pippardTail_cube {ξ L : ℝ} (hξ : 0 < ξ) (hL : 0 < L) :
    diffuseDepth (pippardTail ξ L) ^ 3 = pippardDiffuseCoeff * ξ * L := by
  obtain ⟨k, hk, hfun, hK⟩ := tail_cube_root hξ hL
  rw [hfun, diffuseDepth_tail hk]
  exact diffuse_cube_law hK

end TailIntegrals

noncomputable def aluminumDiffuseDepth (ξ : ℝ) : ℝ :=
  diffuseDepth (pippardTail ξ (londonDepthSqNm aluminumElectronDensity))

noncomputable def aluminumSpecularDepth (ξ : ℝ) : ℝ :=
  specularDepth (pippardTail ξ (londonDepthSqNm aluminumElectronDensity))

theorem londonDepthSqNm_pos : 0 < londonDepthSqNm aluminumElectronDensity := by
  linarith [londonDepthSqNm_bracket.1]

theorem aluminumDiffuseDepth_mem {ξ : ℝ} (hξ : ξ ∈ aluminum_coherence_length.interval) :
    (40 : ℝ) ≤ aluminumDiffuseDepth ξ ∧ aluminumDiffuseDepth ξ ≤ 42 ∧
      aluminumDiffuseDepth ξ ∈
        TestablePrediction.theoreticalBound (alpha := LondonPenetrationAlTest) ∧
      aluminumDiffuseDepth ξ ∉ london_penetration_al.interval := by
  have hξ0 : 0 < ξ := by linarith [(coherence_interval_bounds hξ).1]
  have hrel := diffuseDepth_pippardTail_cube hξ0 londonDepthSqNm_pos
  obtain ⟨h1, h2⟩ := pippardDiffuse_depth_mem hξ hrel
  obtain ⟨hb, -, -, hn⟩ := pippard_in_band_below_measurement
    ⟨pippardSpecularCoeff_le_diffuse, le_rfl⟩ hξ hrel
  exact ⟨h1, h2, hb, hn⟩

theorem aluminumSpecularDepth_mem {ξ : ℝ} (hξ : ξ ∈ aluminum_coherence_length.interval) :
    (356 / 10 : ℝ) ≤ aluminumSpecularDepth ξ ∧ aluminumSpecularDepth ξ ≤ 373 / 10 ∧
      aluminumSpecularDepth ξ ∈
        TestablePrediction.theoreticalBound (alpha := LondonPenetrationAlTest) ∧
      aluminumSpecularDepth ξ ∉ london_penetration_al.interval := by
  have hξ0 : 0 < ξ := by linarith [(coherence_interval_bounds hξ).1]
  have hrel := specularDepth_pippardTail_cube hξ0 londonDepthSqNm_pos
  obtain ⟨h1, h2⟩ := pippardSpecular_depth_mem hξ hrel
  obtain ⟨hb, -, -, hn⟩ := pippard_in_band_below_measurement
    ⟨le_rfl, pippardSpecularCoeff_le_diffuse⟩ hξ hrel
  exact ⟨h1, h2, hb, hn⟩

theorem specularDepth_eq_eight_ninths_diffuseDepth {ξ L : ℝ} (hξ : 0 < ξ) (hL : 0 < L) :
    specularDepth (pippardTail ξ L) = 8 / 9 * diffuseDepth (pippardTail ξ L) :=
  specular_eq_eight_ninths_diffuse (specularDepth_pippardTail_cube hξ hL)
    (diffuseDepth_pippardTail_cube hξ hL)

theorem pippard_coherence_hypothesis_needed :
    ¬ ∀ ξ lam : ℝ, 0 < ξ →
      lam ^ 3 = pippardDiffuseCoeff * ξ * londonDepthSqNm aluminumElectronDensity →
      lam ≤ 42 := by
  intro H
  obtain ⟨hd1, -⟩ := pippardDiffuseCoeff_bracket
  obtain ⟨hL1, -⟩ := londonDepthSqNm_bracket
  have hprod : (27566 / 10 ^ 5 : ℝ) * 2000 * (15636 / 100) ≤
      pippardDiffuseCoeff * 2000 * londonDepthSqNm aluminumElectronDensity := by
    have h1 : (27566 / 10 ^ 5 : ℝ) * 2000 ≤ pippardDiffuseCoeff * 2000 := by linarith
    exact mul_le_mul h1 hL1.le (by norm_num) (by linarith)
  have h0 : 0 ≤ pippardDiffuseCoeff * 2000 * londonDepthSqNm aluminumElectronDensity := by
    have : (0 : ℝ) ≤ (27566 / 10 ^ 5 : ℝ) * 2000 * (15636 / 100) := by norm_num
    linarith
  have hcube := pippardDepth_cube h0
  have hle := H 2000 _ (by norm_num) hcube
  have h42 : pippardDepth pippardDiffuseCoeff 2000 (londonDepthSqNm aluminumElectronDensity) ^ 3
      ≤ 42 ^ 3 := (show Odd 3 by decide).pow_le_pow.mpr hle
  rw [hcube] at h42
  have : (42 : ℝ) ^ 3 < (27566 / 10 ^ 5 : ℝ) * 2000 * (15636 / 100) := by norm_num
  linarith

theorem ninthEighths_variant_enters_measurement {ξ lam : ℝ}
    (hξ : ξ ∈ aluminum_coherence_length.interval)
    (hrel : lam ^ 3 = (9 / 8) ^ 3 * pippardDiffuseCoeff * ξ *
      londonDepthSqNm aluminumElectronDensity) :
    (45 : ℝ) ≤ lam ∧ lam ≤ 471 / 10 ∧ lam ∈ london_penetration_al.interval := by
  obtain ⟨hd1, hd2⟩ := pippardDiffuseCoeff_bracket
  obtain ⟨hL1, hL2⟩ := londonDepthSqNm_bracket
  have hb := cube_bounds_of_product (c := (9 / 8) ^ 3 * pippardDiffuseCoeff)
    (c₀ := (9 / 8) ^ 3 * (27566 / 10 ^ 5)) (c₁ := (9 / 8) ^ 3 * (27567 / 10 ^ 5))
    (ξ₀ := 1500) (ξ₁ := 1700) (L₀ := 15636 / 100) (L₁ := 15637 / 100)
    (lo := 45) (hi := 471 / 10)
    (by norm_num) (by norm_num) (by norm_num)
    ⟨by nlinarith, by nlinarith⟩ (coherence_interval_bounds hξ) ⟨hL1.le, hL2.le⟩
    (by norm_num) (by norm_num) hrel
  refine ⟨hb.1, hb.2, ?_⟩
  rw [Measurement.interval, Set.mem_Icc]
  simp only [london_penetration_al]
  push_cast
  constructor <;> linarith [hb.1, hb.2]

theorem pippard_with_literal_16nm {ξ lamD lamS : ℝ}
    (hξ : ξ ∈ aluminum_coherence_length.interval)
    (hD : lamD ^ 3 = pippardDiffuseCoeff * ξ * 16 ^ 2)
    (hS : lamS ^ 3 = pippardSpecularCoeff * ξ * 16 ^ 2) :
    ((47 : ℝ) ≤ lamD ∧ lamD ≤ 494 / 10 ∧ lamD ∈ london_penetration_al.interval) ∧
      ((42 : ℝ) ≤ lamS ∧ lamS ≤ 439 / 10) := by
  obtain ⟨hd1, hd2⟩ := pippardDiffuseCoeff_bracket
  obtain ⟨hs1, hs2⟩ := pippardSpecularCoeff_bracket
  have hbD := cube_bounds_of_product (c₀ := 27566 / 10 ^ 5) (c₁ := 27567 / 10 ^ 5)
    (ξ₀ := 1500) (ξ₁ := 1700) (L₀ := 16 ^ 2) (L₁ := 16 ^ 2) (lo := 47) (hi := 494 / 10)
    (by norm_num) (by norm_num) (by norm_num)
    ⟨hd1.le, hd2.le⟩ (coherence_interval_bounds hξ) ⟨le_rfl, le_rfl⟩
    (by norm_num) (by norm_num) hD
  have hbS := cube_bounds_of_product (c₀ := (8 / 9) ^ 3 * (27566 / 10 ^ 5))
    (c₁ := (8 / 9) ^ 3 * (27567 / 10 ^ 5))
    (ξ₀ := 1500) (ξ₁ := 1700) (L₀ := 16 ^ 2) (L₁ := 16 ^ 2) (lo := 42) (hi := 439 / 10)
    (by norm_num) (by norm_num) (by norm_num)
    ⟨hs1.le, hs2.le⟩ (coherence_interval_bounds hξ) ⟨le_rfl, le_rfl⟩
    (by norm_num) (by norm_num) hS
  refine ⟨⟨hbD.1, hbD.2, ?_⟩, hbS⟩
  rw [Measurement.interval, Set.mem_Icc]
  simp only [london_penetration_al]
  push_cast
  constructor <;> linarith [hbD.1, hbD.2]

theorem coherence_london_product_mass_free (hbar kF Δ μ0 n e : ℝ) {m : ℝ} (hm : m ≠ 0) :
    hbar * (hbar * kF / m) / (Real.pi * Δ) * londonDepthSq m μ0 n e =
      hbar ^ 2 * kF / (Real.pi * Δ * (μ0 * n * e ^ 2)) := by
  unfold londonDepthSq
  rw [div_mul_div_comm]
  congr 1
  field_simp

theorem coherence_london_product_eq (hbar kF Δ μ0 n e : ℝ) {m₁ m₂ : ℝ}
    (h₁ : m₁ ≠ 0) (h₂ : m₂ ≠ 0) :
    hbar * (hbar * kF / m₁) / (Real.pi * Δ) * londonDepthSq m₁ μ0 n e =
      hbar * (hbar * kF / m₂) / (Real.pi * Δ) * londonDepthSq m₂ μ0 n e := by
  rw [coherence_london_product_mass_free _ _ _ _ _ _ h₁,
    coherence_london_product_mass_free _ _ _ _ _ _ h₂]

theorem coherence_london_product_mixed (hbar kF Δ μ0 n e m₁ m₂ : ℝ) :
    hbar * (hbar * kF / m₁) / (Real.pi * Δ) * londonDepthSq m₂ μ0 n e =
      m₂ / m₁ * (hbar ^ 2 * kF / (Real.pi * Δ * (μ0 * n * e ^ 2))) := by
  unfold londonDepthSq
  simp only [div_eq_mul_inv, mul_inv]
  ring

noncomputable def freeElectronCoherenceNm : ℝ :=
  10 ^ 9 * cm_classics_s991_bcsCoherence (1054571817 / 10 ^ 43) (203 * 10 ^ 4)
    (28839179412 / 10 ^ 33)

theorem freeElectronCoherenceNm_mem_Icc :
    freeElectronCoherenceNm ∈ Set.Icc (2362 : ℝ) 2363 :=
  cm_classics_s991_bcs_pippard_coherence_and_helium_ratio_matches_derived.2.1

theorem freeElectronCoherenceNm_bracket :
    (2362 : ℝ) < freeElectronCoherenceNm ∧ freeElectronCoherenceNm < 2364 ∧
      freeElectronCoherenceNm ∉ aluminum_coherence_length.interval := by
  have hp2 := pi_lt_rat
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : (2362 : ℝ) < freeElectronCoherenceNm := by
    unfold freeElectronCoherenceNm cm_classics_s991_bcsCoherence
    rw [mul_div_assoc', lt_div_iff₀ (by positivity)]
    nlinarith
  have h2 : freeElectronCoherenceNm < 2364 := by
    linarith [freeElectronCoherenceNm_mem_Icc.2]
  refine ⟨h1, h2, fun h => ?_⟩
  have := (coherence_interval_bounds h).2
  linarith

theorem pippard_freeElectron_consistent {ξ lamD lamS : ℝ}
    (hξ : 2350 ≤ ξ ∧ ξ ≤ 2370)
    (hD : lamD ^ 3 = pippardDiffuseCoeff * ξ * londonDepthSqNm aluminumElectronDensity)
    (hS : lamS ^ 3 = pippardSpecularCoeff * ξ * londonDepthSqNm aluminumElectronDensity) :
    ((466 / 10 : ℝ) ≤ lamD ∧ lamD ≤ 468 / 10 ∧
        lamD ∈ TestablePrediction.theoreticalBound (alpha := LondonPenetrationAlTest) ∧
        lamD ∈ london_penetration_al.interval) ∧
      ((414 / 10 : ℝ) ≤ lamS ∧ lamS ≤ 416 / 10 ∧
        lamS ∈ TestablePrediction.theoreticalBound (alpha := LondonPenetrationAlTest) ∧
        lamS ∉ london_penetration_al.interval) := by
  obtain ⟨hd1, hd2⟩ := pippardDiffuseCoeff_bracket
  obtain ⟨hs1, hs2⟩ := pippardSpecularCoeff_bracket
  obtain ⟨hL1, hL2⟩ := londonDepthSqNm_bracket
  have hbD := cube_bounds_of_product (c₀ := 27566 / 10 ^ 5) (c₁ := 27567 / 10 ^ 5)
    (ξ₀ := 2350) (ξ₁ := 2370) (L₀ := 15636 / 100) (L₁ := 15637 / 100)
    (lo := 466 / 10) (hi := 468 / 10)
    (by norm_num) (by norm_num) (by norm_num)
    ⟨hd1.le, hd2.le⟩ hξ ⟨hL1.le, hL2.le⟩ (by norm_num) (by norm_num) hD
  have hbS := cube_bounds_of_product (c₀ := (8 / 9) ^ 3 * (27566 / 10 ^ 5))
    (c₁ := (8 / 9) ^ 3 * (27567 / 10 ^ 5))
    (ξ₀ := 2350) (ξ₁ := 2370) (L₀ := 15636 / 100) (L₁ := 15637 / 100)
    (lo := 414 / 10) (hi := 416 / 10)
    (by norm_num) (by norm_num) (by norm_num)
    ⟨hs1.le, hs2.le⟩ hξ ⟨hL1.le, hL2.le⟩ (by norm_num) (by norm_num) hS
  have hband : ∀ x : ℝ, 30 ≤ x → x ≤ 70 →
      x ∈ TestablePrediction.theoreticalBound (alpha := LondonPenetrationAlTest) := by
    intro x h1 h2
    change x ∈ Set.Icc (30 : ℝ) 70
    exact ⟨h1, h2⟩
  have hint : ∀ x : ℝ, x ∈ london_penetration_al.interval ↔ 45 ≤ x ∧ x ≤ 55 := by
    intro x
    rw [Measurement.interval, Set.mem_Icc]
    simp only [london_penetration_al]
    push_cast
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  refine ⟨⟨hbD.1, hbD.2, hband _ (by linarith [hbD.1]) (by linarith [hbD.2]),
      (hint _).2 ⟨by linarith [hbD.1], by linarith [hbD.2]⟩⟩,
    ⟨hbS.1, hbS.2, hband _ (by linarith [hbS.1]) (by linarith [hbS.2]),
      fun h => by linarith [((hint _).1 h).1, hbS.2]⟩⟩

theorem pippard_at_freeElectronCoherence {lamD lamS : ℝ}
    (hD : lamD ^ 3 = pippardDiffuseCoeff * freeElectronCoherenceNm *
      londonDepthSqNm aluminumElectronDensity)
    (hS : lamS ^ 3 = pippardSpecularCoeff * freeElectronCoherenceNm *
      londonDepthSqNm aluminumElectronDensity) :
    ((466 / 10 : ℝ) ≤ lamD ∧ lamD ≤ 468 / 10 ∧ lamD ∈ london_penetration_al.interval) ∧
      ((414 / 10 : ℝ) ≤ lamS ∧ lamS ≤ 416 / 10 ∧ lamS ∉ london_penetration_al.interval) := by
  obtain ⟨h1, h2, -⟩ := freeElectronCoherenceNm_bracket
  obtain ⟨⟨d1, d2, -, d4⟩, ⟨s1, s2, -, s4⟩⟩ :=
    pippard_freeElectron_consistent ⟨by linarith, by linarith⟩ hD hS
  exact ⟨⟨d1, d2, d4⟩, ⟨s1, s2, s4⟩⟩

example : londonDepthNm (602 * 10 ^ 26) < 30 := londonDepthNm_lt_30 _ (by norm_num)

example :
    let lam := pippardDepth pippardDiffuseCoeff 1600 (londonDepthSqNm aluminumElectronDensity)
    (40 : ℝ) ≤ lam ∧ lam ≤ 42 ∧
      lam ∈ TestablePrediction.theoreticalBound (alpha := LondonPenetrationAlTest) ∧
      lam ∉ london_penetration_al.interval := by
  intro lam
  have hξ : (1600 : ℝ) ∈ aluminum_coherence_length.interval := by
    have := aluminum_coherence_length.value_mem_interval
    simpa [aluminum_coherence_length] using this
  have hc : pippardSpecularCoeff ≤ pippardDiffuseCoeff ∧
      pippardDiffuseCoeff ≤ pippardDiffuseCoeff := ⟨pippardSpecularCoeff_le_diffuse, le_rfl⟩
  have h0 : 0 ≤ pippardDiffuseCoeff * 1600 * londonDepthSqNm aluminumElectronDensity := by
    have := pippardDiffuseCoeff_bracket.1
    have := londonDepthSqNm_bracket.1
    positivity
  have hrel := pippardDepth_cube h0
  obtain ⟨h1, h2⟩ := pippardDiffuse_depth_mem hξ hrel
  obtain ⟨hb, -, -, hn⟩ := pippard_in_band_below_measurement hc hξ hrel
  exact ⟨h1, h2, hb, hn⟩

example :
    ((40 : ℝ) ≤ aluminumDiffuseDepth 1600 ∧ aluminumDiffuseDepth 1600 ≤ 42) ∧
      ((356 / 10 : ℝ) ≤ aluminumSpecularDepth 1600 ∧ aluminumSpecularDepth 1600 ≤ 373 / 10) ∧
      aluminumSpecularDepth 1600 = 8 / 9 * aluminumDiffuseDepth 1600 := by
  have hξ : (1600 : ℝ) ∈ aluminum_coherence_length.interval := by
    have := aluminum_coherence_length.value_mem_interval
    simpa [aluminum_coherence_length] using this
  obtain ⟨d1, d2, -, -⟩ := aluminumDiffuseDepth_mem hξ
  obtain ⟨s1, s2, -, -⟩ := aluminumSpecularDepth_mem hξ
  exact ⟨⟨d1, d2⟩, ⟨s1, s2⟩,
    specularDepth_eq_eight_ninths_diffuseDepth (by norm_num) londonDepthSqNm_pos⟩

example :
    diffuseDepth (pippardTail freeElectronCoherenceNm (londonDepthSqNm aluminumElectronDensity))
        ∈ london_penetration_al.interval ∧
      specularDepth (pippardTail freeElectronCoherenceNm
        (londonDepthSqNm aluminumElectronDensity)) ∉ london_penetration_al.interval := by
  have hξ0 : 0 < freeElectronCoherenceNm := by linarith [freeElectronCoherenceNm_bracket.1]
  obtain ⟨⟨-, -, d⟩, ⟨-, -, s⟩⟩ := pippard_at_freeElectronCoherence
    (diffuseDepth_pippardTail_cube hξ0 londonDepthSqNm_pos)
    (specularDepth_pippardTail_cube hξ0 londonDepthSqNm_pos)
  exact ⟨d, s⟩

example : (1 : ℝ) * (1 * 1 / 1) / (Real.pi * 1) * londonDepthSq 1 1 1 1 =
    1 * (1 * 1 / (3 / 2)) / (Real.pi * 1) * londonDepthSq (3 / 2) 1 1 1 :=
  coherence_london_product_eq 1 1 1 1 1 1 one_ne_zero (by norm_num)

assert_pure_kernel londonDepthSqNm_eq
assert_pure_kernel londonDepthSqNm_bracket
assert_pure_kernel londonDepthNm_bracket
assert_pure_kernel londonDepthNm_lt_30
assert_pure_kernel londonDepthNm_misses
assert_pure_kernel aluminumLondonDepth_misses
assert_pure_kernel londonDepthNm_in_band_at_31
assert_pure_kernel londonDepthNm_density_threshold_needed
assert_pure_kernel sqrt3_bracket
assert_pure_kernel rat_lt_pi
assert_pure_kernel pi_lt_rat
assert_pure_kernel pippardDiffuseCoeff_bracket
assert_pure_kernel pippardSpecularCoeff_bracket
assert_pure_kernel pippardSpecularCoeff_le_diffuse
assert_pure_kernel cube_bounds_of_product
assert_pure_kernel coherence_interval_bounds
assert_pure_kernel pippard_depth_mem
assert_pure_kernel pippardDiffuse_depth_mem
assert_pure_kernel pippardSpecular_depth_mem
assert_pure_kernel pippard_in_band_below_measurement
assert_pure_kernel pippardDepth_cube
assert_pure_kernel cube_eq_unique
assert_pure_kernel pippard_exists_unique
assert_pure_kernel specular_eq_eight_ninths_diffuse
assert_pure_kernel pippard_enhancement
assert_pure_kernel pippard_regime_selfconsistent
assert_pure_kernel diffuse_cube_law
assert_pure_kernel specular_cube_law
assert_pure_kernel pippard_coherence_hypothesis_needed
assert_pure_kernel ninthEighths_variant_enters_measurement
assert_pure_kernel pippard_with_literal_16nm

assert_pure_kernel quad_pos
assert_pure_kernel sqrt3_sq
assert_pure_kernel sqrt3_pos
assert_pure_kernel atanPart_zero
assert_pure_kernel logPart_zero
assert_pure_kernel atanPart_tendsto
assert_pure_kernel logPart_tendsto
assert_pure_kernel hasDerivAt_logLin
assert_pure_kernel hasDerivAt_logQuad
assert_pure_kernel hasDerivAt_atanPart
assert_pure_kernel atan_deriv_eq
assert_pure_kernel specAnti_hasDerivAt
assert_pure_kernel integral_x_div_cube_add_one
assert_pure_kernel diffG_hasDerivAt
assert_pure_kernel diffAnti_hasDerivAt
assert_pure_kernel diffAnti_continuousWithinAt
assert_pure_kernel xlog_tendsto
assert_pure_kernel integral_log_one_add_inv_cube
assert_pure_kernel integral_specular_tail
assert_pure_kernel integral_diffuse_tail
assert_pure_kernel specularDepth_tail
assert_pure_kernel diffuseDepth_tail
assert_pure_kernel tail_cube_root
assert_pure_kernel specularDepth_pippardTail_cube
assert_pure_kernel diffuseDepth_pippardTail_cube
assert_pure_kernel londonDepthSqNm_pos
assert_pure_kernel aluminumDiffuseDepth_mem
assert_pure_kernel aluminumSpecularDepth_mem
assert_pure_kernel specularDepth_eq_eight_ninths_diffuseDepth
assert_pure_kernel coherence_london_product_mass_free
assert_pure_kernel coherence_london_product_eq
assert_pure_kernel coherence_london_product_mixed
assert_pure_kernel freeElectronCoherenceNm_mem_Icc
assert_pure_kernel freeElectronCoherenceNm_bracket
assert_pure_kernel pippard_freeElectron_consistent
assert_pure_kernel pippard_at_freeElectronCoherence
end PhysProof.AluminumPippardPenetration
