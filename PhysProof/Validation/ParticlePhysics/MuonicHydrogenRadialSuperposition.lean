import PhysProof.Validation.ParticlePhysics.MuonicHydrogenProtonRadius
import PhysProof.Util.AssertPureKernel
import Mathlib.MeasureTheory.Integral.Prod

/-! Muonic Hydrogen Radial Superposition — Extends the muonic-hydrogen finite-size node from a charged shell to every nonnegative spherical charge distribution (a charge density that changes sign is not covered). -/

set_option linter.style.longLine false

namespace PhysProof.MuonicHydrogen

open MeasureTheory Set

noncomputable def shellDent (s r : ℝ) : ℝ := if r < s then 1 / r - 1 / s else 0

noncomputable def superposedDent (ν : Measure ℝ) (r : ℝ) : ℝ := ∫ s, shellDent s r ∂ν

theorem measurable_shellDent : Measurable (fun p : ℝ × ℝ => shellDent p.2 p.1) := by
  unfold shellDent
  exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd) (by fun_prop)
    measurable_const

theorem shellDent_nonneg {r : ℝ} (hr : 0 < r) (s : ℝ) : 0 ≤ shellDent s r := by
  unfold shellDent
  split_ifs with h
  · have : 1 / s ≤ 1 / r := one_div_le_one_div_of_le hr h.le
    linarith
  · exact le_rfl

theorem shellDent_le {r : ℝ} (hr : 0 < r) (s : ℝ) : shellDent s r ≤ 1 / r := by
  unfold shellDent
  split_ifs with h
  · have : 0 < 1 / s := by have := hr.trans h; positivity
    linarith
  · positivity

theorem shellDent_eq_zero_of_le {r s : ℝ} (h : s ≤ r) : shellDent s r = 0 := by
  unfold shellDent; rw [ite_eq_right_iff.mpr (fun h' => absurd h' (not_lt.mpr h))]

theorem shellDent_of_lt {r s : ℝ} (h : r < s) : shellDent s r = 1 / r - 1 / s := by
  unfold shellDent; simp [h]

theorem integrableOn_shell_weighted (w : ℝ → ℝ) (hw : Continuous w) (s : ℝ) :
    IntegrableOn (fun r => 4 * Real.pi * r ^ 2 * w r * shellDent s r) (Ioi 0) := by
  have hg : Continuous (fun r : ℝ => w r * (4 * Real.pi * r - 4 * Real.pi / s * r ^ 2)) := by
    fun_prop
  have h1 : IntegrableOn (fun r => 4 * Real.pi * r ^ 2 * w r * shellDent s r) (Ioo 0 s) := by
    refine (hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun ?_ measurableSet_Ioo
    intro r hr
    have hr0 : r ≠ 0 := hr.1.ne'
    have hs : s ≠ 0 := (hr.1.trans hr.2).ne'
    simp only
    rw [shellDent_of_lt hr.2]
    field_simp
  refine h1.of_forall_sdiff_eq_zero measurableSet_Ioi ?_
  intro r hr
  have hr0 : 0 < r := hr.1
  have : s ≤ r := by
    by_contra h
    exact hr.2 ⟨hr0, lt_of_not_ge h⟩
  rw [shellDent_eq_zero_of_le this, mul_zero]

theorem shellDent_moment (s : ℝ) (hs : 0 ≤ s) :
    ∫ r in Ioi (0 : ℝ), 4 * Real.pi * r ^ 2 * shellDent s r = 2 * Real.pi / 3 * s ^ 2 := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioo_subset_Ioi_self]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs,
      ← shell_potential_moment s]
    refine intervalIntegral.integral_congr_ae ?_
    refine Filter.Eventually.of_forall (fun r hr => ?_)
    rw [uIoc_of_le hs] at hr
    rcases eq_or_lt_of_le hr.2 with h | h
    · subst h; rw [shellDent_eq_zero_of_le le_rfl]; simp
    · rw [shellDent_of_lt h]
  · intro r hr
    have hr0 : 0 < r := hr.1
    have : s ≤ r := by
      by_contra h
      exact hr.2 ⟨hr0, lt_of_not_ge h⟩
    rw [shellDent_eq_zero_of_le this, mul_zero]

theorem superposition_weighted (ν : Measure ℝ) [IsFiniteMeasure ν]
    (w : ℝ → ℝ) (hw : Continuous w) (hw0 : ∀ r, 0 ≤ w r)
    (hInt : Integrable (fun s => ∫ r in Ioi (0 : ℝ), 4 * Real.pi * r ^ 2 * w r * shellDent s r) ν) :
    IntegrableOn (fun r => 4 * Real.pi * r ^ 2 * w r * superposedDent ν r) (Ioi 0) ∧
    ∫ r in Ioi (0 : ℝ), 4 * Real.pi * r ^ 2 * w r * superposedDent ν r =
      ∫ s, (∫ r in Ioi (0 : ℝ), 4 * Real.pi * r ^ 2 * w r * shellDent s r) ∂ν := by
  set F : ℝ → ℝ → ℝ := fun r s => 4 * Real.pi * r ^ 2 * w r * shellDent s r with hF
  have hFm : Measurable (fun p : ℝ × ℝ => F p.1 p.2) := by
    have h1 := measurable_shellDent
    have h2 : Measurable (fun p : ℝ × ℝ => 4 * Real.pi * p.1 ^ 2 * w p.1) := by
      have := hw.measurable; fun_prop
    exact h2.mul h1
  have hFnn : ∀ r, 0 < r → ∀ s, 0 ≤ F r s := fun r hr s => by
    have := shellDent_nonneg hr s; have := hw0 r; simp only [hF]; positivity
  have hFi : ∀ r, 0 < r → Integrable (fun s => F r s) ν := by
    intro r hr
    refine Integrable.mono' (integrable_const (4 * Real.pi * r ^ 2 * w r * (1 / r))) ?_ ?_
    · exact (hFm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall (fun s => ?_)
      rw [Real.norm_of_nonneg (hFnn r hr s)]
      have : 0 ≤ 4 * Real.pi * r ^ 2 * w r := by have := hw0 r; positivity
      exact mul_le_mul_of_nonneg_left (shellDent_le hr s) this
  have hG : ∀ r, 4 * Real.pi * r ^ 2 * w r * superposedDent ν r = ∫ s, F r s ∂ν := by
    intro r; simp only [hF, superposedDent]; rw [integral_const_mul]
  have hDm : StronglyMeasurable (fun r => superposedDent ν r) := by
    have h : StronglyMeasurable (Function.uncurry fun r s => shellDent s r) :=
      measurable_shellDent.stronglyMeasurable
    exact h.integral_prod_right
  have hGm : AEStronglyMeasurable (fun r => 4 * Real.pi * r ^ 2 * w r * superposedDent ν r)
      (volume.restrict (Ioi 0)) := by
    have hc : Continuous (fun r : ℝ => 4 * Real.pi * r ^ 2 * w r) := by fun_prop
    exact (hc.stronglyMeasurable.mul hDm).aestronglyMeasurable
  have hGae : 0 ≤ᵐ[volume.restrict (Ioi 0)]
      (fun r => 4 * Real.pi * r ^ 2 * w r * superposedDent ν r) := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall (fun r hr => ?_))
    change 0 ≤ 4 * Real.pi * r ^ 2 * w r * superposedDent ν r
    rw [hG r]
    exact integral_nonneg (hFnn r hr)
  set inner : ℝ → ℝ := fun s => ∫ r in Ioi (0 : ℝ), F r s with hinner
  have hL : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (4 * Real.pi * r ^ 2 * w r * superposedDent ν r)
      = ∫⁻ s, ENNReal.ofReal (inner s) ∂ν := by
    calc ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (4 * Real.pi * r ^ 2 * w r * superposedDent ν r)
        = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ s, ENNReal.ofReal (F r s) ∂ν := by
          refine setLIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
          rw [hG r, ofReal_integral_eq_lintegral_ofReal (hFi r hr)
            (Filter.Eventually.of_forall (hFnn r hr))]
      _ = ∫⁻ s, (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (F r s)) ∂ν :=
          lintegral_lintegral_swap (μ := volume.restrict (Ioi 0)) (ν := ν)
            (f := fun r s => ENNReal.ofReal (F r s))
            (ENNReal.measurable_ofReal.comp hFm).aemeasurable
      _ = ∫⁻ s, ENNReal.ofReal (inner s) ∂ν := by
          refine lintegral_congr (fun s => ?_)
          rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_shell_weighted w hw s)]
          exact (ae_restrict_iff' measurableSet_Ioi).mpr
            (Filter.Eventually.of_forall (fun r hr => hFnn r hr s))
  have hInner_nn : 0 ≤ᵐ[ν] inner :=
    Filter.Eventually.of_forall (fun s => setIntegral_nonneg measurableSet_Ioi
      (fun r hr => hFnn r hr s))
  have hR : ∫⁻ s, ENNReal.ofReal (inner s) ∂ν = ENNReal.ofReal (∫ s, inner s ∂ν) :=
    (ofReal_integral_eq_lintegral_ofReal hInt hInner_nn).symm
  constructor
  · change Integrable _ (volume.restrict (Ioi 0))
    rw [← lintegral_ofReal_ne_top_iff_integrable hGm hGae, hL, hR]
    exact ENNReal.ofReal_ne_top
  · rw [integral_eq_lintegral_of_nonneg_ae hGae hGm, hL, hR,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hInner_nn)]

theorem radial_superposition_moment (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hpos : ∀ᵐ s ∂ν, 0 ≤ s) (h2 : Integrable (fun s => s ^ 2) ν) :
    IntegrableOn (fun r => 4 * Real.pi * r ^ 2 * superposedDent ν r) (Ioi 0) ∧
    ∫ r in Ioi (0 : ℝ), 4 * Real.pi * r ^ 2 * superposedDent ν r =
      2 * Real.pi / 3 * ∫ s, s ^ 2 ∂ν := by
  have hinner : ∀ᵐ s ∂ν, (∫ r in Ioi (0 : ℝ), 4 * Real.pi * r ^ 2 * (fun _ => (1 : ℝ)) r *
      shellDent s r) = 2 * Real.pi / 3 * s ^ 2 :=
    hpos.mono (fun s hs => by simpa only [mul_one] using shellDent_moment s hs)
  have hInt : Integrable (fun s => ∫ r in Ioi (0 : ℝ), 4 * Real.pi * r ^ 2 *
      (fun _ => (1 : ℝ)) r * shellDent s r) ν :=
    (h2.const_mul (2 * Real.pi / 3)).congr (hinner.mono fun s hs => hs.symm)
  obtain ⟨hI, hE⟩ := superposition_weighted ν (fun _ => 1) continuous_const
    (fun _ => zero_le_one) hInt
  refine ⟨by simpa only [mul_one] using hI, ?_⟩
  have hE' := hE
  simp only [mul_one] at hE'
  rw [hE', ← integral_const_mul]
  refine integral_congr_ae (hinner.mono fun s hs => ?_)
  simpa only [mul_one] using hs

noncomputable def ballShells (R : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc 0 R)).withDensity (fun s => ENNReal.ofReal (3 * s ^ 2 / R ^ 3))

instance ballShells_isFiniteMeasure (R : ℝ) : IsFiniteMeasure (ballShells R) := by
  unfold ballShells
  refine isFiniteMeasure_withDensity_ofReal ?_
  exact ((by fun_prop : Continuous fun s : ℝ => 3 * s ^ 2 / R ^ 3).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self).hasFiniteIntegral

theorem ballShells_ae_mem (R : ℝ) : ∀ᵐ s ∂(ballShells R), s ∈ Ioc 0 R :=
  (withDensity_absolutelyContinuous _ _).ae_le
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun _ hs => hs))

theorem ballShells_ae_nonneg (R : ℝ) : ∀ᵐ s ∂(ballShells R), 0 ≤ s :=
  (ballShells_ae_mem R).mono fun _ hs => hs.1.le

theorem integral_ballShells (R : ℝ) (hR : 0 < R) (g : ℝ → ℝ) :
    ∫ s, g s ∂(ballShells R) = ∫ s in Ioc 0 R, 3 * s ^ 2 / R ^ 3 * g s := by
  unfold ballShells
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun s => ?_))
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (div_nonneg (by positivity) (pow_nonneg hR.le 3))]

theorem ballShells_total (R : ℝ) (hR : 0 < R) : ∫ _s, (1 : ℝ) ∂(ballShells R) = 1 := by
  rw [integral_ballShells R hR, ← intervalIntegral.integral_of_le hR.le]
  simp only [mul_one]
  have h : ∀ s : ℝ, 3 * s ^ 2 / R ^ 3 = 3 / R ^ 3 * s ^ 2 := fun s => by ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  field_simp
  ring

theorem ballShells_integrable_sq (R : ℝ) :
    Integrable (fun s => s ^ 2) (ballShells R) := by
  refine Integrable.mono' (integrable_const (R ^ 2)) (by fun_prop) ?_
  refine (ballShells_ae_mem R).mono fun s hs => ?_
  rw [Real.norm_of_nonneg (sq_nonneg s)]
  exact pow_le_pow_left₀ hs.1.le hs.2 2

theorem ballShells_second_moment (R : ℝ) (hR : 0 < R) :
    ∫ s, s ^ 2 ∂(ballShells R) = ∫ r in (0 : ℝ)..R, r ^ 2 * (3 * r ^ 2 / R ^ 3) := by
  rw [integral_ballShells R hR, intervalIntegral.integral_of_le hR.le]
  refine setIntegral_congr_fun measurableSet_Ioc (fun s _ => ?_)
  ring

theorem superposedDent_ballShells (R : ℝ) (hR : 0 < R) {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    superposedDent (ballShells R) r = 1 / r - (3 * R ^ 2 - r ^ 2) / (2 * R ^ 3) := by
  unfold superposedDent
  rw [integral_ballShells R hR,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
      (Ioc_subset_Ioc_left hr.le)]
  · rw [setIntegral_congr_fun measurableSet_Ioc (g := fun s => 3 * s ^ 2 / R ^ 3 * (1 / r - 1 / s))
      (fun s hs => by simp only; rw [shellDent_of_lt hs.1]),
      ← intervalIntegral.integral_of_le hrR]
    have h : ∀ s : ℝ, 3 * s ^ 2 / R ^ 3 * (1 / r - 1 / s) =
        3 / (R ^ 3 * r) * s ^ 2 - 3 / R ^ 3 * s := by
      intro s
      rcases eq_or_ne s 0 with rfl | hs
      · simp
      · field_simp
    simp_rw [h]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow, integral_id]
    · field_simp
      ring
    · exact (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
    · exact (continuous_const.mul continuous_id).intervalIntegrable _ _
  · intro s hs
    have hsr : s ≤ r := by
      by_contra h
      exact hs.2 ⟨lt_of_not_ge h, hs.1.2⟩
    rw [shellDent_eq_zero_of_le hsr, mul_zero]

theorem superposedDent_ballShells_outside (R : ℝ) (hR : 0 < R) {r : ℝ} (hrR : R < r) :
    superposedDent (ballShells R) r = 0 := by
  unfold superposedDent
  rw [integral_ballShells R hR]
  rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0 : ℝ))
    (fun s hs => by simp only [shellDent_eq_zero_of_le (hs.2.trans hrR.le), mul_zero])]
  simp

theorem ball_moment_eq_two_pi_third_msr_via_superposition (R : ℝ) (hR : 0 < R) :
    ∫ r in (0 : ℝ)..R, 4 * Real.pi * r ^ 2 * (1 / r - (3 * R ^ 2 - r ^ 2) / (2 * R ^ 3)) =
      2 * Real.pi / 3 * ∫ r in (0 : ℝ)..R, r ^ 2 * (3 * r ^ 2 / R ^ 3) := by
  obtain ⟨-, hE⟩ := radial_superposition_moment (ballShells R) (ballShells_ae_nonneg R)
    (ballShells_integrable_sq R)
  rw [ballShells_second_moment R hR] at hE
  rw [← hE, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    Ioc_subset_Ioi_self, intervalIntegral.integral_of_le hR.le]
  · refine setIntegral_congr_fun measurableSet_Ioc (fun r hr => ?_)
    rw [superposedDent_ballShells R hR hr.1 hr.2]
  · intro r hr
    have hRr : R < r := by
      by_contra h
      exact hr.2 ⟨hr.1, le_of_not_gt h⟩
    rw [superposedDent_ballShells_outside R hR hRr, mul_zero]

noncomputable def dipoleShells (a : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity
    (fun s => ENNReal.ofReal (s ^ 2 * Real.exp (-s / a) / (2 * a ^ 3)))

theorem dipoleShells_isFiniteMeasure (a : ℝ) (ha : 0 < a) : IsFiniteMeasure (dipoleShells a) := by
  unfold dipoleShells
  refine isFiniteMeasure_withDensity_ofReal ?_
  exact ((integrableOn_pow_mul_exp_neg_div 2 ha).div_const (2 * a ^ 3)).hasFiniteIntegral

theorem dipoleShells_ae_nonneg (a : ℝ) : ∀ᵐ s ∂(dipoleShells a), 0 ≤ s :=
  (withDensity_absolutelyContinuous _ _).ae_le
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun _ hs => le_of_lt hs))

theorem integral_dipoleShells (a : ℝ) (ha : 0 < a) (g : ℝ → ℝ) :
    ∫ s, g s ∂(dipoleShells a) =
      ∫ s in Ioi 0, s ^ 2 * Real.exp (-s / a) / (2 * a ^ 3) * g s := by
  unfold dipoleShells
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun s => ?_))
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]

theorem dipoleShells_total (a : ℝ) (ha : 0 < a) : ∫ _s, (1 : ℝ) ∂(dipoleShells a) = 1 := by
  rw [integral_dipoleShells a ha]
  have h : ∀ s : ℝ, s ^ 2 * Real.exp (-s / a) / (2 * a ^ 3) * 1 =
      1 / (2 * a ^ 3) * (s ^ 2 * Real.exp (-s / a)) := fun s => by ring
  simp_rw [h]
  rw [integral_const_mul, integral_pow_mul_exp_neg_div 2 ha]
  simp only [Nat.factorial]
  field_simp
  ring

theorem dipoleShells_integrable_sq (a : ℝ) (ha : 0 < a) :
    Integrable (fun s => s ^ 2) (dipoleShells a) := by
  unfold dipoleShells
  rw [integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  refine IntegrableOn.congr_fun (f := fun s => 1 / (2 * a ^ 3) * (s ^ 4 * Real.exp (-s / a)))
    ((integrableOn_pow_mul_exp_neg_div 4 ha).const_mul (1 / (2 * a ^ 3)))
    (fun s _ => ?_) measurableSet_Ioi
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

theorem dipoleShells_second_moment (a : ℝ) (ha : 0 < a) :
    ∫ s, s ^ 2 ∂(dipoleShells a) = 12 * a ^ 2 := by
  rw [integral_dipoleShells a ha]
  have h : ∀ s : ℝ, s ^ 2 * Real.exp (-s / a) / (2 * a ^ 3) * s ^ 2 =
      1 / (2 * a ^ 3) * (s ^ 4 * Real.exp (-s / a)) := fun s => by ring
  simp_rw [h]
  rw [integral_const_mul, integral_pow_mul_exp_neg_div 4 ha]
  simp only [Nat.factorial]
  field_simp
  ring

theorem dipole_superposition_moment (a : ℝ) (ha : 0 < a) :
    ∫ r in Ioi (0 : ℝ), 4 * Real.pi * r ^ 2 * superposedDent (dipoleShells a) r =
      8 * Real.pi * a ^ 2 := by
  have := dipoleShells_isFiniteMeasure a ha
  rw [(radial_superposition_moment (dipoleShells a) (dipoleShells_ae_nonneg a)
    (dipoleShells_integrable_sq a ha)).2, dipoleShells_second_moment a ha]
  ring

theorem superposedDent_dirac (s r : ℝ) : superposedDent (Measure.dirac s) r = shellDent s r := by
  unfold superposedDent
  exact integral_dirac (fun t => shellDent t r) s

theorem superposition_fails_for_negative_radius :
    ∫ r in Ioi (0 : ℝ), 4 * Real.pi * r ^ 2 * superposedDent (Measure.dirac (-1)) r ≠
      2 * Real.pi / 3 * ∫ s, s ^ 2 ∂(Measure.dirac (-1 : ℝ)) := by
  simp_rw [superposedDent_dirac]
  rw [integral_dirac]
  have h0 : ∫ r in Ioi (0 : ℝ), 4 * Real.pi * r ^ 2 * shellDent (-1) r = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℝ))
      (fun r hr => by
        simp only
        rw [shellDent_eq_zero_of_le (by linarith [show (0:ℝ) < r from hr]), mul_zero])]
    simp
  rw [h0]
  have := Real.pi_pos
  norm_num
  positivity

noncomputable def psi2P (a r : ℝ) : ℝ := r * Real.exp (-r / (2 * a))

theorem psi2P_sq (a r : ℝ) : psi2P a r ^ 2 = r ^ 2 * Real.exp (-r / a) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [psi2P]
  unfold psi2P
  rw [mul_pow, ← Real.exp_nat_mul]
  congr 2
  push_cast
  field_simp

theorem psi2P_zero (a : ℝ) : psi2P a 0 = 0 := by simp [psi2P]

theorem psi2P_eq_zero_iff (a r : ℝ) : psi2P a r = 0 ↔ r = 0 := by
  unfold psi2P
  rw [mul_eq_zero, or_iff_left (Real.exp_ne_zero _)]

theorem psi2P_hasDerivAt (a r : ℝ) :
    HasDerivAt (psi2P a) (Real.exp (-r / (2 * a)) * (1 - r / (2 * a))) r := by
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x / (2 * a)))
      (Real.exp (-r / (2 * a)) * (-1 / (2 * a))) r :=
    ((hasDerivAt_id r).neg.div_const (2 * a)).exp
  have h : HasDerivAt (fun x : ℝ => x * Real.exp (-x / (2 * a)))
      (1 * Real.exp (-r / (2 * a)) + r * (Real.exp (-r / (2 * a)) * (-1 / (2 * a)))) r :=
    (hasDerivAt_id' r).mul h2
  unfold psi2P
  convert h using 1
  ring

theorem psi2P_deriv_eq (a : ℝ) :
    deriv (psi2P a) = fun r => Real.exp (-r / (2 * a)) * (1 - r / (2 * a)) :=
  funext fun r => (psi2P_hasDerivAt a r).deriv

theorem psi2P_deriv2 (a r : ℝ) :
    deriv (deriv (psi2P a)) r = Real.exp (-r / (2 * a)) * (r / (4 * a ^ 2) - 1 / a) := by
  rw [psi2P_deriv_eq a]
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x / (2 * a)))
      (Real.exp (-r / (2 * a)) * (-1 / (2 * a))) r :=
    ((hasDerivAt_id r).neg.div_const (2 * a)).exp
  have h3 : HasDerivAt (fun x : ℝ => 1 - x / (2 * a)) (-(1 / (2 * a))) r :=
    ((hasDerivAt_id r).div_const (2 * a)).const_sub 1
  have h4 : HasDerivAt (fun x : ℝ => Real.exp (-x / (2 * a)) * (1 - x / (2 * a)))
      (Real.exp (-r / (2 * a)) * (-1 / (2 * a)) * (1 - r / (2 * a)) +
        Real.exp (-r / (2 * a)) * (-(1 / (2 * a)))) r := h2.mul h3
  rw [h4.deriv]
  ring

theorem psi2P_radial_equation (α m r : ℝ) (hm : m ≠ 0) (hr : r ≠ 0) :
    -(1 / (2 * m)) * (deriv (deriv (psi2P (1 / (α * m)))) r +
        2 / r * deriv (psi2P (1 / (α * m))) r - 2 / r ^ 2 * psi2P (1 / (α * m)) r) -
      α / r * psi2P (1 / (α * m)) r =
      -(α ^ 2 * m / 8) * psi2P (1 / (α * m)) r := by
  rw [psi2P_deriv2 _ r, (psi2P_hasDerivAt _ r).deriv]
  rcases eq_or_ne α 0 with rfl | hα
  · simp only [zero_mul, div_zero, mul_zero, neg_zero, Real.exp_zero, sub_zero, one_mul,
      psi2P, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    field_simp
    ring
  unfold psi2P
  field_simp
  ring

theorem psi2P_norm (a : ℝ) (ha : 0 < a) :
    ∫ r in Ioi (0 : ℝ), 4 * Real.pi * r ^ 2 * psi2P a r ^ 2 = 96 * Real.pi * a ^ 5 := by
  have hf : ∀ r : ℝ, 4 * Real.pi * r ^ 2 * psi2P a r ^ 2 =
      4 * Real.pi * (r ^ 4 * Real.exp (-r / a)) := by
    intro r; rw [psi2P_sq]; ring
  simp_rw [hf]
  rw [integral_const_mul, integral_pow_mul_exp_neg_div 4 ha]
  simp only [Nat.factorial]
  push_cast
  ring

theorem shell2P_moment (s : ℝ) :
    ∫ r in (0 : ℝ)..s, 4 * Real.pi * r ^ 2 * (1 / r - 1 / s) * r ^ 2 = Real.pi / 5 * s ^ 4 := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  have h : ∀ r : ℝ, 4 * Real.pi * r ^ 2 * (1 / r - 1 / s) * r ^ 2 =
      4 * Real.pi * r ^ 3 - 4 * Real.pi / s * r ^ 4 := by
    intro r
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    · field_simp
  simp_rw [h]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  · field_simp
    ring
  · exact (continuous_const.mul (continuous_pow 3)).intervalIntegrable _ _
  · exact (continuous_const.mul (continuous_pow 4)).intervalIntegrable _ _

theorem shell2P_bracket (a s : ℝ) (ha : 0 < a) (hs : 0 < s) :
    Real.exp (-s / a) * (Real.pi / 5 * s ^ 4) ≤
        ∫ r in (0 : ℝ)..s, 4 * Real.pi * r ^ 2 * (1 / r - 1 / s) * psi2P a r ^ 2 ∧
      ∫ r in (0 : ℝ)..s, 4 * Real.pi * r ^ 2 * (1 / r - 1 / s) * psi2P a r ^ 2 ≤
        Real.pi / 5 * s ^ 4 := by
  have hw : ∀ r : ℝ, 4 * Real.pi * r ^ 2 * (1 / r - 1 / s) =
      4 * Real.pi * r - 4 * Real.pi / s * r ^ 2 := by
    intro r
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    · field_simp
  have hwc : Continuous (fun r : ℝ => 4 * Real.pi * r - 4 * Real.pi / s * r ^ 2) := by fun_prop
  have hpc : Continuous (psi2P a) := by unfold psi2P; fun_prop
  have hwnn : ∀ r ∈ Set.Icc (0 : ℝ) s, 0 ≤ 4 * Real.pi * r - 4 * Real.pi / s * r ^ 2 := by
    intro r hr
    have hrs : r / s ≤ 1 := by rw [div_le_iff₀ hs]; linarith [hr.2]
    have : 4 * Real.pi * r - 4 * Real.pi / s * r ^ 2 = 4 * Real.pi * r * (1 - r / s) := by
      field_simp
    rw [this]
    have := hr.1
    have : 0 ≤ 1 - r / s := by linarith
    positivity
  have hM := shell2P_moment s
  simp_rw [hw] at hM ⊢
  have hsq : ∀ r, psi2P a r ^ 2 = r ^ 2 * Real.exp (-r / a) := psi2P_sq a
  constructor
  · rw [← hM, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hs.le
    · exact (continuous_const.mul (hwc.mul (continuous_pow 2))).intervalIntegrable _ _
    · exact (hwc.mul (hpc.pow 2)).intervalIntegrable _ _
    · intro r hr
      rw [hsq r]
      have h1 : Real.exp (-s / a) ≤ Real.exp (-r / a) := by
        apply Real.exp_le_exp.mpr
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_right hr.2 ha.le
      have h2 := hwnn r hr
      have h3 : 0 ≤ (4 * Real.pi * r - 4 * Real.pi / s * r ^ 2) * r ^ 2 := by positivity
      nlinarith
  · rw [← hM]
    apply intervalIntegral.integral_mono_on hs.le
    · exact (hwc.mul (hpc.pow 2)).intervalIntegrable _ _
    · exact (hwc.mul (continuous_pow 2)).intervalIntegrable _ _
    · intro r hr
      rw [hsq r]
      have h1 : Real.exp (-r / a) ≤ 1 := by
        rw [Real.exp_le_one_iff, neg_div, neg_nonpos]
        exact div_nonneg hr.1 ha.le
      have h2 := hwnn r hr
      have h3 : 0 ≤ (4 * Real.pi * r - 4 * Real.pi / s * r ^ 2) * r ^ 2 := by positivity
      nlinarith

theorem shell2P_div_sq_tendsto (a : ℝ) (ha : 0 < a) :
    Filter.Tendsto
      (fun s => (∫ r in (0 : ℝ)..s, 4 * Real.pi * r ^ 2 * (1 / r - 1 / s) * psi2P a r ^ 2) /
        s ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hlim : Filter.Tendsto (fun s : ℝ => Real.pi / 5 * s ^ 2) (nhdsWithin 0 (Ioi 0))
      (nhds 0) := by
    have : Filter.Tendsto (fun s : ℝ => Real.pi / 5 * s ^ 2) (nhds 0) (nhds 0) := by
      have hc : Continuous fun s : ℝ => Real.pi / 5 * s ^ 2 := by fun_prop
      have h := hc.tendsto 0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h
      exact h
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · refine eventually_nhdsWithin_of_forall (fun s hs => ?_)
    have hs' : (0 : ℝ) < s := hs
    obtain ⟨hlo, -⟩ := shell2P_bracket a s ha hs'
    have : 0 ≤ Real.exp (-s / a) * (Real.pi / 5 * s ^ 4) := by positivity
    exact div_nonneg (this.trans hlo) (sq_nonneg s)
  · refine eventually_nhdsWithin_of_forall (fun s hs => ?_)
    have hs' : (0 : ℝ) < s := hs
    obtain ⟨-, hhi⟩ := shell2P_bracket a s ha hs'
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ Real.pi / 5 * s ^ 4 := hhi
      _ = Real.pi / 5 * s ^ 2 * s ^ 2 := by ring

theorem shell2S_div_sq_ge (a s : ℝ) (ha : 0 < a) (hs : 0 < s) (hsa : s ≤ 3 / 1000 * a) :
    99 / 100 * (8 * Real.pi / 3) ≤
      (∫ r in (0 : ℝ)..s, 4 * Real.pi * r ^ 2 * (1 / r - 1 / s) * psi2S a r ^ 2) / s ^ 2 := by
  have hsa2 : s ≤ 2 * a := by linarith
  obtain ⟨hlo, -⟩ := shell_first_order_bracket a s ha hs hsa2
  have hsmall := psi2S_sq_ge_of_small a s ha hsa
  have h0 : psi2S a 0 ^ 2 = 4 := by unfold psi2S; simp; norm_num
  rw [le_div_iff₀ (by positivity)]
  rw [h0] at hsmall
  have hm := mul_le_mul_of_nonneg_right hsmall
    (by positivity : (0 : ℝ) ≤ 2 * Real.pi / 3 * s ^ 2)
  linarith

noncomputable def shell2PFirstOrderShift (s : ℝ) : ℝ :=
  (fineStructure : ℝ) * hbarcMeVfm * (1 / (96 * Real.pi * muonicBohrRadiusFm ^ 5)) *
    (∫ r in (0 : ℝ)..s,
      4 * Real.pi * r ^ 2 * (1 / r - 1 / s) * psi2P muonicBohrRadiusFm r ^ 2) * 10 ^ 9

theorem shell2PFirstOrderShift_bounds :
    0 ≤ shell2PFirstOrderShift muonicRadius ∧
      shell2PFirstOrderShift muonicRadius ≤
        (muonicRadius / muonicBohrRadiusFm) ^ 2 / 40 *
          (finiteSizeLeadingCoeff * muonicRadius ^ 2) ∧
      shell2PFirstOrderShift muonicRadius < 1 / 1000000 := by
  obtain ⟨hr1, hr2⟩ := muonicRadius_bounds
  obtain ⟨ha1, _⟩ := muonicBohrRadiusFm_bounds
  obtain ⟨_, hc2⟩ := finiteSizeLeadingCoeff_bounds
  have hlt := proton_over_bohr_radius_lt
  have ha : (0 : ℝ) < muonicBohrRadiusFm := by linarith
  have hs : (0 : ℝ) < muonicRadius := by linarith
  obtain ⟨hlo, hhi⟩ := shell2P_bracket muonicBohrRadiusFm muonicRadius ha hs
  have hK : 0 < (fineStructure : ℝ) * hbarcMeVfm *
      (1 / (96 * Real.pi * muonicBohrRadiusFm ^ 5)) * 10 ^ 9 := by
    have := fineStructure_pos
    have : (0 : ℝ) < (fineStructure : ℝ) := by exact_mod_cast this
    have : (0 : ℝ) < hbarcMeVfm := by linarith [hbarcMeVfm_bounds.1]
    positivity
  set K := (fineStructure : ℝ) * hbarcMeVfm * (1 / (96 * Real.pi * muonicBohrRadiusFm ^ 5)) *
    10 ^ 9 with hKdef
  set I := ∫ r in (0 : ℝ)..muonicRadius,
    4 * Real.pi * r ^ 2 * (1 / r - 1 / muonicRadius) * psi2P muonicBohrRadiusFm r ^ 2 with hIdef
  have hS : shell2PFirstOrderShift muonicRadius = K * I := by
    unfold shell2PFirstOrderShift; rw [hKdef, hIdef]; ring
  have hI0 : 0 ≤ I := le_trans (by positivity) hlo
  have hB : (muonicRadius / muonicBohrRadiusFm) ^ 2 / 40 *
      (finiteSizeLeadingCoeff * muonicRadius ^ 2) = K * (Real.pi / 5 * muonicRadius ^ 4) := by
    rw [finiteSizeLeadingCoeff_eq_structural, hKdef]
    have : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  have hupper : shell2PFirstOrderShift muonicRadius ≤
      (muonicRadius / muonicBohrRadiusFm) ^ 2 / 40 *
        (finiteSizeLeadingCoeff * muonicRadius ^ 2) := by
    rw [hS, hB]; exact mul_le_mul_of_nonneg_left hhi hK.le
  refine ⟨by rw [hS]; positivity, hupper, lt_of_le_of_lt hupper ?_⟩
  have hq : 0 ≤ muonicRadius / muonicBohrRadiusFm := by positivity
  have hq2 : (muonicRadius / muonicBohrRadiusFm) ^ 2 < (3 / 1000) ^ 2 := by
    exact pow_lt_pow_left₀ hlt hq (by norm_num)
  have hr2' : muonicRadius ^ 2 < (84088 / 100000) ^ 2 := pow_lt_pow_left₀ hr2 hs.le (by norm_num)
  have hc0 : 0 < finiteSizeLeadingCoeff := by linarith [finiteSizeLeadingCoeff_bounds.1]
  have hX : finiteSizeLeadingCoeff * muonicRadius ^ 2 < 519746 / 100000 * (84088 / 100000) ^ 2 := by
    calc finiteSizeLeadingCoeff * muonicRadius ^ 2
        < 519746 / 100000 * muonicRadius ^ 2 := by
          exact mul_lt_mul_of_pos_right hc2 (by positivity)
      _ ≤ 519746 / 100000 * (84088 / 100000) ^ 2 := by
          exact mul_le_mul_of_nonneg_left hr2'.le (by norm_num)
  have hX0 : 0 ≤ finiteSizeLeadingCoeff * muonicRadius ^ 2 := by positivity
  calc (muonicRadius / muonicBohrRadiusFm) ^ 2 / 40 * (finiteSizeLeadingCoeff * muonicRadius ^ 2)
      ≤ (3 / 1000) ^ 2 / 40 * (finiteSizeLeadingCoeff * muonicRadius ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ hX0
        exact div_le_div_of_nonneg_right hq2.le (by norm_num)
    _ ≤ (3 / 1000) ^ 2 / 40 * (519746 / 100000 * (84088 / 100000) ^ 2) := by
        exact mul_le_mul_of_nonneg_left hX.le (by norm_num)
    _ < 1 / 1000000 := by norm_num

theorem shell_weighted_eq_interval (w : ℝ → ℝ) (s : ℝ) (hs : 0 ≤ s) :
    ∫ r in Ioi (0 : ℝ), 4 * Real.pi * r ^ 2 * w r * shellDent s r =
      ∫ r in (0 : ℝ)..s, 4 * Real.pi * r ^ 2 * (1 / r - 1 / s) * w r := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioo_subset_Ioi_self]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall (fun r hr => ?_))
    rw [uIoc_of_le hs] at hr
    rcases eq_or_lt_of_le hr.2 with h | h
    · subst h; rw [shellDent_eq_zero_of_le le_rfl]; simp
    · rw [shellDent_of_lt h]; ring
  · intro r hr
    have hr0 : 0 < r := hr.1
    have : s ≤ r := by
      by_contra h
      exact hr.2 ⟨hr0, lt_of_not_ge h⟩
    rw [shellDent_eq_zero_of_le this, mul_zero]

theorem stronglyMeasurable_shell_weighted (w : ℝ → ℝ) (hw : Continuous w) :
    StronglyMeasurable
      (fun s => ∫ r in Ioi (0 : ℝ), 4 * Real.pi * r ^ 2 * w r * shellDent s r) := by
  have h2 : Measurable (fun p : ℝ × ℝ => 4 * Real.pi * p.1 ^ 2 * w p.1) := by
    have := hw.measurable; fun_prop
  have hFm : StronglyMeasurable
      (Function.uncurry fun r s => 4 * Real.pi * r ^ 2 * w r * shellDent s r) :=
    (h2.mul measurable_shellDent).stronglyMeasurable
  exact hFm.integral_prod_left (μ := volume.restrict (Ioi 0))

theorem superposition_2P_bound (a : ℝ) (ha : 0 < a) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hpos : ∀ᵐ s ∂ν, 0 ≤ s) (h4 : Integrable (fun s => s ^ 4) ν) :
    IntegrableOn (fun r => 4 * Real.pi * r ^ 2 * psi2P a r ^ 2 * superposedDent ν r) (Ioi 0) ∧
    0 ≤ ∫ r in Ioi (0 : ℝ), 4 * Real.pi * r ^ 2 * psi2P a r ^ 2 * superposedDent ν r ∧
    ∫ r in Ioi (0 : ℝ), 4 * Real.pi * r ^ 2 * psi2P a r ^ 2 * superposedDent ν r ≤
      Real.pi / 5 * ∫ s, s ^ 4 ∂ν := by
  have hwc : Continuous (fun r => psi2P a r ^ 2) := by unfold psi2P; fun_prop
  have hb : ∀ s, 0 ≤ s →
      0 ≤ (∫ r in Ioi (0 : ℝ), 4 * Real.pi * r ^ 2 * psi2P a r ^ 2 * shellDent s r) ∧
      (∫ r in Ioi (0 : ℝ), 4 * Real.pi * r ^ 2 * psi2P a r ^ 2 * shellDent s r) ≤
        Real.pi / 5 * s ^ 4 := by
    intro s hs
    have h := shell_weighted_eq_interval (fun r => psi2P a r ^ 2) s hs
    beta_reduce at h
    rw [h]
    rcases eq_or_lt_of_le hs with h0 | h0
    · subst h0; simp
    · obtain ⟨hlo, hhi⟩ := shell2P_bracket a s ha h0
      exact ⟨le_trans (by positivity) hlo, hhi⟩
  have hInt : Integrable (fun s => ∫ r in Ioi (0 : ℝ),
      4 * Real.pi * r ^ 2 * (fun r => psi2P a r ^ 2) r * shellDent s r) ν := by
    refine Integrable.mono' (h4.const_mul (Real.pi / 5))
      (stronglyMeasurable_shell_weighted _ hwc).aestronglyMeasurable ?_
    refine hpos.mono fun s hs => ?_
    obtain ⟨h1, h2⟩ := hb s hs
    rw [Real.norm_of_nonneg h1]; exact h2
  obtain ⟨hI, hE⟩ := superposition_weighted ν (fun r => psi2P a r ^ 2) hwc
    (fun r => sq_nonneg _) hInt
  refine ⟨hI, ?_, ?_⟩
  · rw [hE]; exact integral_nonneg_of_ae (hpos.mono fun s hs => (hb s hs).1)
  · rw [hE, ← integral_const_mul]
    exact integral_mono_ae hInt (h4.const_mul _) (hpos.mono fun s hs => (hb s hs).2)

theorem superposition_2S_bracket (a R : ℝ) (ha : 0 < a) (hR : R ≤ 2 * a)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (hsupp : ∀ᵐ s ∂ν, s ∈ Icc 0 R) :
    psi2S a R ^ 2 * (2 * Real.pi / 3 * ∫ s, s ^ 2 ∂ν) ≤
        ∫ r in Ioi (0 : ℝ), 4 * Real.pi * r ^ 2 * psi2S a r ^ 2 * superposedDent ν r ∧
      ∫ r in Ioi (0 : ℝ), 4 * Real.pi * r ^ 2 * psi2S a r ^ 2 * superposedDent ν r ≤
        psi2S a 0 ^ 2 * (2 * Real.pi / 3 * ∫ s, s ^ 2 ∂ν) := by
  have hwc : Continuous (fun r => psi2S a r ^ 2) := by unfold psi2S; fun_prop
  have hb : ∀ s ∈ Icc 0 R,
      psi2S a R ^ 2 * (2 * Real.pi / 3 * s ^ 2) ≤
        (∫ r in Ioi (0 : ℝ), 4 * Real.pi * r ^ 2 * psi2S a r ^ 2 * shellDent s r) ∧
      (∫ r in Ioi (0 : ℝ), 4 * Real.pi * r ^ 2 * psi2S a r ^ 2 * shellDent s r) ≤
        psi2S a 0 ^ 2 * (2 * Real.pi / 3 * s ^ 2) := by
    intro s hs
    have h := shell_weighted_eq_interval (fun r => psi2S a r ^ 2) s hs.1
    beta_reduce at h
    rw [h]
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · subst h0; simp
    · obtain ⟨hlo, hhi⟩ := shell_first_order_bracket a s ha h0 (hs.2.trans hR)
      have hanti := psi2S_sq_antitone a s R ha hs.2 hR
      exact ⟨le_trans (mul_le_mul_of_nonneg_right hanti (by positivity)) hlo, hhi⟩
  have h2 : Integrable (fun s => s ^ 2) ν := by
    refine Integrable.mono' (integrable_const (R ^ 2)) (by fun_prop) ?_
    refine hsupp.mono fun s hs => ?_
    rw [Real.norm_of_nonneg (sq_nonneg s)]
    exact pow_le_pow_left₀ hs.1 hs.2 2
  have hInt : Integrable (fun s => ∫ r in Ioi (0 : ℝ),
      4 * Real.pi * r ^ 2 * (fun r => psi2S a r ^ 2) r * shellDent s r) ν := by
    refine Integrable.mono' (h2.const_mul (psi2S a 0 ^ 2 * (2 * Real.pi / 3)))
      (stronglyMeasurable_shell_weighted _ hwc).aestronglyMeasurable ?_
    refine hsupp.mono fun s hs => ?_
    obtain ⟨h1, h3⟩ := hb s hs
    have h0 : 0 ≤ psi2S a R ^ 2 * (2 * Real.pi / 3 * s ^ 2) := by positivity
    rw [Real.norm_of_nonneg (h0.trans h1)]
    calc _ ≤ psi2S a 0 ^ 2 * (2 * Real.pi / 3 * s ^ 2) := h3
      _ = psi2S a 0 ^ 2 * (2 * Real.pi / 3) * s ^ 2 := by ring
  obtain ⟨-, hE⟩ := superposition_weighted ν (fun r => psi2S a r ^ 2) hwc
    (fun r => sq_nonneg _) hInt
  rw [hE]
  constructor
  · rw [← integral_const_mul, ← integral_const_mul]
    exact integral_mono_ae ((h2.const_mul _).const_mul _) hInt
      (hsupp.mono fun s hs => (hb s hs).1)
  · rw [← integral_const_mul, ← integral_const_mul]
    exact integral_mono_ae hInt ((h2.const_mul _).const_mul _)
      (hsupp.mono fun s hs => (hb s hs).2)

theorem superposition_2P_bound_support (a R : ℝ) (ha : 0 < a) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hsupp : ∀ᵐ s ∂ν, s ∈ Icc 0 R) :
    0 ≤ ∫ r in Ioi (0 : ℝ), 4 * Real.pi * r ^ 2 * psi2P a r ^ 2 * superposedDent ν r ∧
    ∫ r in Ioi (0 : ℝ), 4 * Real.pi * r ^ 2 * psi2P a r ^ 2 * superposedDent ν r ≤
      R ^ 2 * (Real.pi / 5 * ∫ s, s ^ 2 ∂ν) := by
  have h2 : Integrable (fun s => s ^ 2) ν := by
    refine Integrable.mono' (integrable_const (R ^ 2)) (by fun_prop) ?_
    refine hsupp.mono fun s hs => ?_
    rw [Real.norm_of_nonneg (sq_nonneg s)]
    exact pow_le_pow_left₀ hs.1 hs.2 2
  have h4 : Integrable (fun s => s ^ 4) ν := by
    refine Integrable.mono' (integrable_const (R ^ 4)) (by fun_prop) ?_
    refine hsupp.mono fun s hs => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ hs.1 hs.2 4
  obtain ⟨-, h0, hle⟩ := superposition_2P_bound a ha ν (hsupp.mono fun s hs => hs.1) h4
  refine ⟨h0, hle.trans ?_⟩
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  refine integral_mono_ae (h4.const_mul _) ((h2.const_mul _).const_mul _)
    (hsupp.mono fun s hs => ?_)
  change Real.pi / 5 * s ^ 4 ≤ R ^ 2 * (Real.pi / 5 * s ^ 2)
  have hs2 : s ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hs.1 hs.2 2
  have hpi := Real.pi_pos
  have : s ^ 4 = s ^ 2 * s ^ 2 := by ring
  rw [this]
  have hm := mul_le_mul_of_nonneg_right hs2 (by positivity : (0 : ℝ) ≤ Real.pi / 5 * s ^ 2)
  linarith

theorem shell2P_pos (a s : ℝ) (ha : 0 < a) (hs : 0 < s) :
    0 < ∫ r in (0 : ℝ)..s, 4 * Real.pi * r ^ 2 * (1 / r - 1 / s) * psi2P a r ^ 2 :=
  lt_of_lt_of_le (by positivity) (shell2P_bracket a s ha hs).1

theorem psi2P_not_l0_solution :
    -(1 / (2 * 1)) * (deriv (deriv (psi2P (1 / (1 * 1)))) 1 +
        2 / 1 * deriv (psi2P (1 / (1 * 1))) 1) - 1 / 1 * psi2P (1 / (1 * 1)) 1 ≠
      -((1 : ℝ) ^ 2 * 1 / 8) * psi2P (1 / (1 * 1)) 1 := by
  intro h
  have h1 := psi2P_radial_equation 1 1 1 one_ne_zero one_ne_zero
  have hp : 0 < psi2P (1 / (1 * 1)) 1 := by unfold psi2P; positivity
  linarith

theorem psi2S_sq_ge_of_le_four_thousandths (a s : ℝ) (ha : 0 < a) (hsa : s ≤ 4 / 1000 * a) :
    99 / 100 * psi2S a 0 ^ 2 ≤ psi2S a s ^ 2 := by
  rw [psi2S_sq a s, psi2S_sq a 0]
  have hx : s / a ≤ 4 / 1000 := by rw [div_le_iff₀ ha]; linarith
  have he : 1 - s / a ≤ Real.exp (-s / a) := by
    have := Real.add_one_le_exp (-s / a)
    rw [neg_div] at this ⊢
    linarith
  have h1 : (2 - 4 / 1000 : ℝ) ^ 2 ≤ (2 - s / a) ^ 2 := by nlinarith
  have h2 : (1 - 4 / 1000 : ℝ) ≤ Real.exp (-s / a) := by linarith
  simp only [zero_div, sub_zero, neg_zero, Real.exp_zero, mul_one]
  have h3 : (2 - 4 / 1000 : ℝ) ^ 2 * (1 - 4 / 1000) ≤ (2 - s / a) ^ 2 * Real.exp (-s / a) :=
    mul_le_mul h1 h2 (by norm_num) (sq_nonneg _)
  nlinarith

noncomputable def firstOrderShift2S (ν : Measure ℝ) : ℝ :=
  (fineStructure : ℝ) * hbarcMeVfm * (1 / (32 * Real.pi * muonicBohrRadiusFm ^ 3)) *
    (∫ r in Ioi (0 : ℝ), 4 * Real.pi * r ^ 2 * psi2S muonicBohrRadiusFm r ^ 2 *
      superposedDent ν r) * 10 ^ 9

noncomputable def firstOrderShift2P (ν : Measure ℝ) : ℝ :=
  (fineStructure : ℝ) * hbarcMeVfm * (1 / (96 * Real.pi * muonicBohrRadiusFm ^ 5)) *
    (∫ r in Ioi (0 : ℝ), 4 * Real.pi * r ^ 2 * psi2P muonicBohrRadiusFm r ^ 2 *
      superposedDent ν r) * 10 ^ 9

theorem alpha_hbarc_pos : 0 < (fineStructure : ℝ) * hbarcMeVfm := by
  have := fineStructure_pos
  have : (0 : ℝ) < (fineStructure : ℝ) := by exact_mod_cast this
  have : (0 : ℝ) < hbarcMeVfm := by linarith [hbarcMeVfm_bounds.1]
  positivity

theorem firstOrderShift2S_bracket (ν : Measure ℝ) [IsFiniteMeasure ν] (R : ℝ)
    (hR : R ≤ 4 / 1000 * muonicBohrRadiusFm) (hsupp : ∀ᵐ s ∂ν, s ∈ Icc 0 R) :
    99 / 100 * (finiteSizeLeadingCoeff * ∫ s, s ^ 2 ∂ν) ≤ firstOrderShift2S ν ∧
      firstOrderShift2S ν ≤ finiteSizeLeadingCoeff * ∫ s, s ^ 2 ∂ν := by
  obtain ⟨ha1, _⟩ := muonicBohrRadiusFm_bounds
  have ha : (0 : ℝ) < muonicBohrRadiusFm := by linarith
  have hR2 : R ≤ 2 * muonicBohrRadiusFm := by linarith
  obtain ⟨hlo, hhi⟩ := superposition_2S_bracket muonicBohrRadiusFm R ha hR2 ν hsupp
  have hsmall := psi2S_sq_ge_of_le_four_thousandths muonicBohrRadiusFm R ha hR
  have h0 : psi2S muonicBohrRadiusFm 0 ^ 2 = 4 := by unfold psi2S; simp; norm_num
  have hM : 0 ≤ ∫ s, s ^ 2 ∂ν := integral_nonneg (fun s => sq_nonneg s)
  have hK : 0 < (fineStructure : ℝ) * hbarcMeVfm *
      (1 / (32 * Real.pi * muonicBohrRadiusFm ^ 3)) * 10 ^ 9 := by
    have := alpha_hbarc_pos; positivity
  set K := (fineStructure : ℝ) * hbarcMeVfm *
    (1 / (32 * Real.pi * muonicBohrRadiusFm ^ 3)) * 10 ^ 9 with hKdef
  set M := ∫ s, s ^ 2 ∂ν
  set X := ∫ r in Ioi (0 : ℝ), 4 * Real.pi * r ^ 2 * psi2S muonicBohrRadiusFm r ^ 2 *
    superposedDent ν r
  have hc0 : finiteSizeLeadingCoeff * M =
      K * (psi2S muonicBohrRadiusFm 0 ^ 2 * (2 * Real.pi / 3 * M)) := by
    rw [finiteSizeLeadingCoeff_eq_structural, h0, hKdef]
    have : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  have hS : firstOrderShift2S ν = K * X := by unfold firstOrderShift2S; rw [hKdef]; ring
  rw [hc0, hS]
  have hQ : (0 : ℝ) ≤ 2 * Real.pi / 3 * M := by positivity
  constructor
  · have h1 := mul_le_mul_of_nonneg_right hsmall hQ
    have h2 : 99 / 100 * (psi2S muonicBohrRadiusFm 0 ^ 2 * (2 * Real.pi / 3 * M)) ≤ X := by
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hK.le
    linarith
  · exact mul_le_mul_of_nonneg_left hhi hK.le

theorem firstOrderShift2P_le (ν : Measure ℝ) [IsFiniteMeasure ν] (R : ℝ)
    (hsupp : ∀ᵐ s ∂ν, s ∈ Icc 0 R) :
    0 ≤ firstOrderShift2P ν ∧
      firstOrderShift2P ν ≤ (R / muonicBohrRadiusFm) ^ 2 / 40 *
        (finiteSizeLeadingCoeff * ∫ s, s ^ 2 ∂ν) := by
  obtain ⟨ha1, _⟩ := muonicBohrRadiusFm_bounds
  have ha : (0 : ℝ) < muonicBohrRadiusFm := by linarith
  obtain ⟨h0, hle⟩ := superposition_2P_bound_support muonicBohrRadiusFm R ha ν hsupp
  have hK : 0 < (fineStructure : ℝ) * hbarcMeVfm *
      (1 / (96 * Real.pi * muonicBohrRadiusFm ^ 5)) * 10 ^ 9 := by
    have := alpha_hbarc_pos; positivity
  set K := (fineStructure : ℝ) * hbarcMeVfm *
    (1 / (96 * Real.pi * muonicBohrRadiusFm ^ 5)) * 10 ^ 9 with hKdef
  set M := ∫ s, s ^ 2 ∂ν
  set X := ∫ r in Ioi (0 : ℝ), 4 * Real.pi * r ^ 2 * psi2P muonicBohrRadiusFm r ^ 2 *
    superposedDent ν r
  have hS : firstOrderShift2P ν = K * X := by unfold firstOrderShift2P; rw [hKdef]; ring
  have hB : (R / muonicBohrRadiusFm) ^ 2 / 40 * (finiteSizeLeadingCoeff * M) =
      K * (R ^ 2 * (Real.pi / 5 * M)) := by
    rw [finiteSizeLeadingCoeff_eq_structural, hKdef]
    have : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  rw [hS, hB]
  exact ⟨mul_nonneg hK.le h0, mul_le_mul_of_nonneg_left hle hK.le⟩

noncomputable def ballProtonRadius : ℝ := Real.sqrt (5 / 3 * (muonicRadiusSq : ℝ))

theorem ballProtonRadius_bounds : 0 < ballProtonRadius ∧ ballProtonRadius < 11 / 10 := by
  have hsq : ((muonicRadiusSq : ℚ) : ℝ) = 36962 / 52275 := by
    rw [muonicRadiusSq_eq]; push_cast; ring
  unfold ballProtonRadius
  rw [hsq]
  constructor
  · apply Real.sqrt_pos.mpr; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem ballProton_mean_square_radius :
    ∫ s, s ^ 2 ∂(ballShells ballProtonRadius) = muonicRadius ^ 2 := by
  obtain ⟨hR, _⟩ := ballProtonRadius_bounds
  have h0 : (0 : ℝ) ≤ (muonicRadiusSq : ℝ) := by exact_mod_cast muonicRadiusSq_pos.le
  rw [ballShells_second_moment _ hR, ball_mean_square_radius]
  unfold ballProtonRadius muonicRadius
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt h0]
  ring

theorem ballProton_firstOrderShift2S_bracket :
    99 / 100 * (finiteSizeLeadingCoeff * muonicRadius ^ 2) ≤
        firstOrderShift2S (ballShells ballProtonRadius) ∧
      firstOrderShift2S (ballShells ballProtonRadius) ≤
        finiteSizeLeadingCoeff * muonicRadius ^ 2 := by
  obtain ⟨_, hR⟩ := ballProtonRadius_bounds
  obtain ⟨ha1, _⟩ := muonicBohrRadiusFm_bounds
  have hR' : ballProtonRadius ≤ 4 / 1000 * muonicBohrRadiusFm := by linarith
  rw [← ballProton_mean_square_radius]
  exact firstOrderShift2S_bracket _ _ hR'
    ((ballShells_ae_mem _).mono fun _ hs => ⟨hs.1.le, hs.2⟩)

theorem ballProton_firstOrderShift2P_lt :
    0 ≤ firstOrderShift2P (ballShells ballProtonRadius) ∧
      firstOrderShift2P (ballShells ballProtonRadius) < 2 / 1000000 := by
  obtain ⟨hR0, hR⟩ := ballProtonRadius_bounds
  obtain ⟨ha1, _⟩ := muonicBohrRadiusFm_bounds
  obtain ⟨_, hc2⟩ := finiteSizeLeadingCoeff_bounds
  have ha : (0 : ℝ) < muonicBohrRadiusFm := by linarith
  obtain ⟨h0, hle⟩ := firstOrderShift2P_le (ballShells ballProtonRadius) ballProtonRadius
    ((ballShells_ae_mem _).mono fun _ hs => ⟨hs.1.le, hs.2⟩)
  rw [ballProton_mean_square_radius] at hle
  refine ⟨h0, lt_of_le_of_lt hle ?_⟩
  have hr2 : muonicRadius ^ 2 = 36962 / 52275 := by
    have h0 : (0 : ℝ) ≤ (muonicRadiusSq : ℝ) := by exact_mod_cast muonicRadiusSq_pos.le
    unfold muonicRadius
    rw [Real.sq_sqrt h0, muonicRadiusSq_eq]; push_cast; ring
  rw [hr2]
  have hq : ballProtonRadius / muonicBohrRadiusFm < 1100 / 284740 := by
    rw [div_lt_iff₀ ha]; nlinarith
  have hq0 : 0 ≤ ballProtonRadius / muonicBohrRadiusFm := by positivity
  have hq2 : (ballProtonRadius / muonicBohrRadiusFm) ^ 2 < (1100 / 284740) ^ 2 :=
    pow_lt_pow_left₀ hq hq0 (by norm_num)
  have hc0 : 0 < finiteSizeLeadingCoeff := by linarith [finiteSizeLeadingCoeff_bounds.1]
  calc (ballProtonRadius / muonicBohrRadiusFm) ^ 2 / 40 *
        (finiteSizeLeadingCoeff * (36962 / 52275))
      ≤ (1100 / 284740) ^ 2 / 40 * (finiteSizeLeadingCoeff * (36962 / 52275)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact div_le_div_of_nonneg_right hq2.le (by norm_num)
    _ ≤ (1100 / 284740) ^ 2 / 40 * (519746 / 100000 * (36962 / 52275)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_right hc2.le (by norm_num)
    _ < 2 / 1000000 := by norm_num

theorem firstOrderShift2S_dirac (s : ℝ) (hs : 0 ≤ s) :
    firstOrderShift2S (Measure.dirac s) = shellFirstOrderShift s := by
  unfold firstOrderShift2S shellFirstOrderShift
  simp_rw [superposedDent_dirac]
  have h := shell_weighted_eq_interval (fun r => psi2S muonicBohrRadiusFm r ^ 2) s hs
  beta_reduce at h
  rw [h]

theorem firstOrderShift2P_dirac (s : ℝ) (hs : 0 ≤ s) :
    firstOrderShift2P (Measure.dirac s) = shell2PFirstOrderShift s := by
  unfold firstOrderShift2P shell2PFirstOrderShift
  simp_rw [superposedDent_dirac]
  have h := shell_weighted_eq_interval (fun r => psi2P muonicBohrRadiusFm r ^ 2) s hs
  beta_reduce at h
  rw [h]

end PhysProof.MuonicHydrogen

section Checks

open PhysProof PhysProof.MuonicHydrogen MeasureTheory Set

example : ∫ r in Ioi (0 : ℝ), 4 * Real.pi * r ^ 2 * superposedDent (Measure.dirac 1) r =
    2 * Real.pi / 3 := by
  simp_rw [superposedDent_dirac]
  simpa using shellDent_moment 1 zero_le_one

example : ∫ r in Ioi (0 : ℝ), 4 * Real.pi * r ^ 2 * superposedDent (ballShells 1) r =
    2 * Real.pi / 5 := by
  rw [(radial_superposition_moment (ballShells 1) (ballShells_ae_nonneg 1)
    (ballShells_integrable_sq 1)).2, ballShells_second_moment 1 one_pos,
    ball_mean_square_radius]
  ring

example : ∫ _s, (1 : ℝ) ∂(ballShells 2) = 1 := ballShells_total 2 two_pos

example : ∫ r in Ioi (0 : ℝ), 4 * Real.pi * r ^ 2 * superposedDent (dipoleShells 1) r =
    8 * Real.pi := by
  simpa using dipole_superposition_moment 1 one_pos

example : -(1 / (2 * 1)) * (deriv (deriv (psi2P (1 / ((1 / 137) * 1)))) 2 +
      2 / 2 * deriv (psi2P (1 / ((1 / 137) * 1))) 2 -
      2 / 2 ^ 2 * psi2P (1 / ((1 / 137) * 1)) 2) -
    (1 / 137) / 2 * psi2P (1 / ((1 / 137) * 1)) 2 =
    -((1 / 137) ^ 2 * 1 / 8) * psi2P (1 / ((1 / 137) * 1)) 2 :=
  psi2P_radial_equation (1 / 137) 1 2 one_ne_zero two_ne_zero

example : Real.exp (-1 / 1) * (Real.pi / 5 * 1 ^ 4) ≤
      ∫ r in (0 : ℝ)..1, 4 * Real.pi * r ^ 2 * (1 / r - 1 / 1) * psi2P 1 r ^ 2 ∧
    ∫ r in (0 : ℝ)..1, 4 * Real.pi * r ^ 2 * (1 / r - 1 / 1) * psi2P 1 r ^ 2 ≤
      Real.pi / 5 * 1 ^ 4 :=
  shell2P_bracket 1 1 one_pos one_pos

end Checks

assert_pure_kernel PhysProof.MuonicHydrogen.measurable_shellDent
assert_pure_kernel PhysProof.MuonicHydrogen.shellDent_nonneg
assert_pure_kernel PhysProof.MuonicHydrogen.shellDent_le
assert_pure_kernel PhysProof.MuonicHydrogen.shellDent_eq_zero_of_le
assert_pure_kernel PhysProof.MuonicHydrogen.shellDent_of_lt
assert_pure_kernel PhysProof.MuonicHydrogen.integrableOn_shell_weighted
assert_pure_kernel PhysProof.MuonicHydrogen.shellDent_moment
assert_pure_kernel PhysProof.MuonicHydrogen.superposition_weighted
assert_pure_kernel PhysProof.MuonicHydrogen.radial_superposition_moment
assert_pure_kernel PhysProof.MuonicHydrogen.ballShells_isFiniteMeasure
assert_pure_kernel PhysProof.MuonicHydrogen.ballShells_ae_mem
assert_pure_kernel PhysProof.MuonicHydrogen.ballShells_ae_nonneg
assert_pure_kernel PhysProof.MuonicHydrogen.integral_ballShells
assert_pure_kernel PhysProof.MuonicHydrogen.ballShells_total
assert_pure_kernel PhysProof.MuonicHydrogen.ballShells_integrable_sq
assert_pure_kernel PhysProof.MuonicHydrogen.ballShells_second_moment
assert_pure_kernel PhysProof.MuonicHydrogen.superposedDent_ballShells
assert_pure_kernel PhysProof.MuonicHydrogen.superposedDent_ballShells_outside
assert_pure_kernel PhysProof.MuonicHydrogen.ball_moment_eq_two_pi_third_msr_via_superposition
assert_pure_kernel PhysProof.MuonicHydrogen.dipoleShells_isFiniteMeasure
assert_pure_kernel PhysProof.MuonicHydrogen.dipoleShells_ae_nonneg
assert_pure_kernel PhysProof.MuonicHydrogen.integral_dipoleShells
assert_pure_kernel PhysProof.MuonicHydrogen.dipoleShells_total
assert_pure_kernel PhysProof.MuonicHydrogen.dipoleShells_integrable_sq
assert_pure_kernel PhysProof.MuonicHydrogen.dipoleShells_second_moment
assert_pure_kernel PhysProof.MuonicHydrogen.dipole_superposition_moment
assert_pure_kernel PhysProof.MuonicHydrogen.superposedDent_dirac
assert_pure_kernel PhysProof.MuonicHydrogen.superposition_fails_for_negative_radius
assert_pure_kernel PhysProof.MuonicHydrogen.psi2P_sq
assert_pure_kernel PhysProof.MuonicHydrogen.psi2P_zero
assert_pure_kernel PhysProof.MuonicHydrogen.psi2P_eq_zero_iff
assert_pure_kernel PhysProof.MuonicHydrogen.psi2P_hasDerivAt
assert_pure_kernel PhysProof.MuonicHydrogen.psi2P_deriv_eq
assert_pure_kernel PhysProof.MuonicHydrogen.psi2P_deriv2
assert_pure_kernel PhysProof.MuonicHydrogen.psi2P_radial_equation
assert_pure_kernel PhysProof.MuonicHydrogen.psi2P_norm
assert_pure_kernel PhysProof.MuonicHydrogen.shell2P_moment
assert_pure_kernel PhysProof.MuonicHydrogen.shell2P_bracket
assert_pure_kernel PhysProof.MuonicHydrogen.shell2P_div_sq_tendsto
assert_pure_kernel PhysProof.MuonicHydrogen.shell2S_div_sq_ge
assert_pure_kernel PhysProof.MuonicHydrogen.shell2PFirstOrderShift_bounds
assert_pure_kernel PhysProof.MuonicHydrogen.shell_weighted_eq_interval
assert_pure_kernel PhysProof.MuonicHydrogen.stronglyMeasurable_shell_weighted
assert_pure_kernel PhysProof.MuonicHydrogen.superposition_2P_bound
assert_pure_kernel PhysProof.MuonicHydrogen.superposition_2S_bracket
assert_pure_kernel PhysProof.MuonicHydrogen.superposition_2P_bound_support
assert_pure_kernel PhysProof.MuonicHydrogen.shell2P_pos
assert_pure_kernel PhysProof.MuonicHydrogen.psi2P_not_l0_solution
assert_pure_kernel PhysProof.MuonicHydrogen.psi2S_sq_ge_of_le_four_thousandths
assert_pure_kernel PhysProof.MuonicHydrogen.alpha_hbarc_pos
assert_pure_kernel PhysProof.MuonicHydrogen.firstOrderShift2S_bracket
assert_pure_kernel PhysProof.MuonicHydrogen.firstOrderShift2P_le
assert_pure_kernel PhysProof.MuonicHydrogen.ballProtonRadius_bounds
assert_pure_kernel PhysProof.MuonicHydrogen.ballProton_mean_square_radius
assert_pure_kernel PhysProof.MuonicHydrogen.ballProton_firstOrderShift2S_bracket
assert_pure_kernel PhysProof.MuonicHydrogen.ballProton_firstOrderShift2P_lt
assert_pure_kernel PhysProof.MuonicHydrogen.firstOrderShift2S_dirac
assert_pure_kernel PhysProof.MuonicHydrogen.firstOrderShift2P_dirac
