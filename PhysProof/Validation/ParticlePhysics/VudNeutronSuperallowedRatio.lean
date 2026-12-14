import PhysProof.Validation.ParticlePhysics.NeutronLifetimeMasterFormula
import Mathlib.Analysis.Complex.ExponentialBounds
import PhysProof.Util.AssertPureKernel

/-! Neutron-to-Superallowed V_ud Ratio Bridge — Exact cancellation of the inner gamma-W box Delta_R^V, G_F and m_e between neutron and 0+ to 0+ |V_ud|^2, separating UCN bottle from beam lifetimes. -/

set_option linter.style.longLine false
namespace PhysProof
namespace VudNeutronSuperallowedRatio

open PhysProof.NeutronLifetimeMasterFormula

def ft_superallowed_ht2020 : Measurement where
  experimentName := "Average corrected Ft value of superallowed 0+ -> 0+ nuclear beta decays"
  source := "Hardy & Towner, Phys. Rev. C 102, 045501 (2020)"
  doi := "10.1103/PhysRevC.102.045501"
  year := 2020
  value := 307224 / 100
  uncertainty := 185 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.time_

def tau_n_ucntau2021 : Measurement where
  experimentName := "Neutron lifetime, magneto-gravitational UCN bottle (UCNtau)"
  source := "Gonzalez et al., Phys. Rev. Lett. 127, 162501 (2021); stat 0.28 s and syst +0.22/-0.16 s combined conservatively"
  doi := "10.1103/PhysRevLett.127.162501"
  year := 2021
  value := 87775 / 100
  uncertainty := 36 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.time_

def tau_n_beam_nist2013 : Measurement where
  experimentName := "Neutron lifetime, cold-neutron beam proton trap (NIST)"
  source := "Yue et al., Phys. Rev. Lett. 111, 222501 (2013); stat 1.2 s and syst 1.9 s in quadrature"
  doi := "10.1103/PhysRevLett.111.222501"
  year := 2013
  value := 8877 / 10
  uncertainty := 225 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.time_

def lambda_perkeo3_2019 : Measurement where
  experimentName := "Neutron axial-to-vector coupling ratio lambda = g_A/g_V (PERKEO III)"
  source := "Maerkisch et al., Phys. Rev. Lett. 122, 242501 (2019)"
  doi := "10.1103/PhysRevLett.122.242501"
  year := 2019
  value := -127641 / 100000
  uncertainty := 56 / 100000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def neutron_outer_rc_cms2018 : Measurement where
  experimentName := "Neutron outer radiative correction delta'_R"
  source := "Czarnecki, Marciano & Sirlin, Phys. Rev. Lett. 120, 202002 (2018)"
  doi := "10.1103/PhysRevLett.120.202002"
  year := 2018
  value := 14902 / 1000000
  uncertainty := 2 / 1000000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def inner_rc_dispersive_seng2018 : Measurement where
  experimentName := "Inner radiative correction Delta_R^V, dispersive gamma-W box"
  source := "Seng, Gorchtein, Patel & Ramsey-Musolf, Phys. Rev. Lett. 121, 241804 (2018)"
  doi := "10.1103/PhysRevLett.121.241804"
  year := 2018
  value := 2467 / 100000
  uncertainty := 22 / 100000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def inner_rc_lattice_ma2024 : Measurement where
  experimentName := "Inner radiative correction Delta_R^V, lattice QCD gamma-W box"
  source := "Ma et al., Phys. Rev. Lett. 132, 191901 (2024), arXiv:2308.16755; 0.02439(15)_lat(10)_HO in quadrature"
  doi := "10.1103/PhysRevLett.132.191901"
  year := 2024
  value := 2439 / 100000
  uncertainty := 18 / 100000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

noncomputable def vudSqSuperallowed (K GF2 DR Ft : ℝ) : ℝ :=
  K / (2 * Ft * (GF2 * (1 + DR)))

noncomputable def vudSqNeutron (K GF2 DR fn dn tau lam : ℝ) : ℝ :=
  K / (Real.log 2 * (fn * (1 + dn) * tau * (1 + 3 * lam ^ 2)) * (GF2 * (1 + DR)))

noncomputable def neutronSuperallowedRatio (Ft fn dn tau lam : ℝ) : ℝ :=
  2 * Ft / (Real.log 2 * (fn * (1 + dn) * tau * (1 + 3 * lam ^ 2)))

theorem vud_ratio_cancels_inner_rc (K GF2 DR Ft fn dn tau lam : ℝ)
    (hK : K ≠ 0) (hG : GF2 ≠ 0) (hDR : 1 + DR ≠ 0) :
    vudSqNeutron K GF2 DR fn dn tau lam / vudSqSuperallowed K GF2 DR Ft =
      neutronSuperallowedRatio Ft fn dn tau lam := by
  unfold vudSqNeutron vudSqSuperallowed neutronSuperallowedRatio
  rw [div_div_div_cancel_left₀ _ _ hK, mul_div_mul_right _ _ (mul_ne_zero hG hDR)]

theorem vud_ratio_independent_of_inner_rc_and_normalisation
    (K₁ K₂ G₁ G₂ DR₁ DR₂ Ft fn dn tau lam : ℝ)
    (hK₁ : K₁ ≠ 0) (hK₂ : K₂ ≠ 0) (hG₁ : G₁ ≠ 0) (hG₂ : G₂ ≠ 0)
    (hDR₁ : 1 + DR₁ ≠ 0) (hDR₂ : 1 + DR₂ ≠ 0) :
    vudSqNeutron K₁ G₁ DR₁ fn dn tau lam / vudSqSuperallowed K₁ G₁ DR₁ Ft =
      vudSqNeutron K₂ G₂ DR₂ fn dn tau lam / vudSqSuperallowed K₂ G₂ DR₂ Ft := by
  rw [vud_ratio_cancels_inner_rc _ _ _ _ _ _ _ _ hK₁ hG₁ hDR₁,
    vud_ratio_cancels_inner_rc _ _ _ _ _ _ _ _ hK₂ hG₂ hDR₂]

theorem superallowed_vud_sq_inner_rc_rescaling (K GF2 DR₁ DR₂ Ft : ℝ)
    (hK : K ≠ 0) (hG : GF2 ≠ 0) (hFt : Ft ≠ 0) :
    vudSqSuperallowed K GF2 DR₂ Ft / vudSqSuperallowed K GF2 DR₁ Ft = (1 + DR₁) / (1 + DR₂) := by
  unfold vudSqSuperallowed
  rw [div_div_div_cancel_left₀ _ _ hK, mul_div_mul_left _ _ (mul_ne_zero two_ne_zero hFt),
    mul_div_mul_left _ _ hG]

theorem lattice_inner_rc_shifts_superallowed_vud :
    (vudDirect : ℚ) ^ 2 * (1 + inner_rc_dispersive_seng2018.value) / (1 + inner_rc_lattice_ma2024.value) ∈
      Set.Icc ((97385 / 100000 : ℚ) ^ 2) ((97387 / 100000) ^ 2) ∧
    inner_rc_dispersive_seng2018.value - inner_rc_lattice_ma2024.value = 28 / 100000 ∧
    (inner_rc_dispersive_seng2018.value - inner_rc_lattice_ma2024.value) ^ 2 <
      inner_rc_dispersive_seng2018.uncertainty ^ 2 + inner_rc_lattice_ma2024.uncertainty ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [Set.mem_Icc, vudDirect, inner_rc_dispersive_seng2018, inner_rc_lattice_ma2024]

theorem ucntau_perkeo_ratio_mem :
    neutronSuperallowedRatio ft_superallowed_ht2020.value phaseSpaceF
      neutron_outer_rc_cms2018.value tau_n_ucntau2021.value lambda_perkeo3_2019.value ∈
      Set.Icc (100084 / 100000 : ℝ) (100086 / 100000) := by
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  have hL : (0 : ℝ) < Real.log 2 := by linarith
  simp only [neutronSuperallowedRatio, ft_superallowed_ht2020, phaseSpaceF,
    neutron_outer_rc_cms2018, tau_n_ucntau2021, lambda_perkeo3_2019]
  push_cast
  rw [Set.mem_Icc]
  constructor
  · rw [le_div_iff₀ (mul_pos hL (by positivity))]
    nlinarith
  · rw [div_le_iff₀ (mul_pos hL (by positivity))]
    nlinarith

theorem beam_perkeo_ratio_mem :
    neutronSuperallowedRatio ft_superallowed_ht2020.value phaseSpaceF
      neutron_outer_rc_cms2018.value tau_n_beam_nist2013.value lambda_perkeo3_2019.value ∈
      Set.Icc (98963 / 100000 : ℝ) (98964 / 100000) := by
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  have hL : (0 : ℝ) < Real.log 2 := by linarith
  simp only [neutronSuperallowedRatio, ft_superallowed_ht2020, phaseSpaceF,
    neutron_outer_rc_cms2018, tau_n_beam_nist2013, lambda_perkeo3_2019]
  push_cast
  rw [Set.mem_Icc]
  constructor
  · rw [le_div_iff₀ (mul_pos hL (by positivity))]
    nlinarith
  · rw [div_le_iff₀ (mul_pos hL (by positivity))]
    nlinarith

theorem bottle_restores_superallowed_vud_beam_does_not :
    |neutronSuperallowedRatio ft_superallowed_ht2020.value phaseSpaceF
        neutron_outer_rc_cms2018.value tau_n_ucntau2021.value lambda_perkeo3_2019.value - 1| <
      1 / 1000 ∧
    1 / 100 < 1 - neutronSuperallowedRatio ft_superallowed_ht2020.value phaseSpaceF
        neutron_outer_rc_cms2018.value tau_n_beam_nist2013.value lambda_perkeo3_2019.value := by
  obtain ⟨h1, h2⟩ := ucntau_perkeo_ratio_mem
  obtain ⟨h3, h4⟩ := beam_perkeo_ratio_mem
  refine ⟨?_, by linarith⟩
  rw [abs_lt]
  constructor <;> linarith

theorem beam_bottle_lifetime_tension_exceeds_4_3_sigma :
    tau_n_ucntau2021.disjointFrom tau_n_beam_nist2013 ∧
    ((43 : ℚ) / 10) ^ 2 * (tau_n_beam_nist2013.uncertainty ^ 2 + tau_n_ucntau2021.uncertainty ^ 2) <
      (tau_n_beam_nist2013.value - tau_n_ucntau2021.value) ^ 2 :=
  ⟨Measurement.disjointFrom_of_upper_lt_lower _ _
      (by norm_num [tau_n_ucntau2021, tau_n_beam_nist2013]),
   by norm_num [tau_n_ucntau2021, tau_n_beam_nist2013]⟩

theorem beam_lifetime_restores_superallowed_vud_refuted (T : Prop)
    (hT : T → neutronSuperallowedRatio ft_superallowed_ht2020.value phaseSpaceF
        neutron_outer_rc_cms2018.value tau_n_beam_nist2013.value lambda_perkeo3_2019.value ∈
      Set.Icc (995 / 1000 : ℝ) (1005 / 1000)) : ¬ T := by
  intro ht
  have h := (hT ht).1
  have hb := beam_perkeo_ratio_mem.2
  linarith

theorem tau_n_ucntau2021_interval_eq :
    tau_n_ucntau2021.interval = Set.Icc (87739 / 100 : ℝ) (87811 / 100) := by
  simp only [Measurement.interval, tau_n_ucntau2021]
  norm_num

inductive UCNTauBottleLifetimeTest : Type

noncomputable instance : TestablePrediction UCNTauBottleLifetimeTest where
  theoreticalBound := Set.Icc (8772 / 10 : ℝ) (8819 / 10)
  measurement := tau_n_ucntau2021

instance : PriorRegimeOf UCNTauBottleLifetimeTest where
  priorRegime := .DirectPriorFree
  priorNote := "UCNtau 2021 bottle lifetime 877.75 s against the master-formula band [877.2, 881.9] s driven by direct 0+ -> 0+ |V_ud| = 0.97373(31); the NIST beam lifetime 887.7 s is excluded at >2.5 sigma by the same band."

theorem ucnTauBottleLifetimeTest_consistent :
    TestablePrediction.isConsistent (alpha := UCNTauBottleLifetimeTest) := by
  change tau_n_ucntau2021.consistentWith (Set.Icc (8772 / 10 : ℝ) (8819 / 10))
  rw [Measurement.consistentWith_Icc_iff]
  constructor <;> norm_num [tau_n_ucntau2021]

theorem ucntau_band_is_master_formula_input_box_band :
    (∀ f rc v lam : ℝ, InputBox f rc v lam →
      lifetimeAt f rc v lam ∈ TestablePrediction.theoreticalBound (alpha := UCNTauBottleLifetimeTest)) ∧
    ¬ tau_n_beam_nist2013.consistentWith
      (TestablePrediction.theoreticalBound (alpha := UCNTauBottleLifetimeTest)) := by
  refine ⟨fun f rc v lam h => lifetimeAt_mem_box h, ?_⟩
  intro hc
  change tau_n_beam_nist2013.consistentWith (Set.Icc (8772 / 10 : ℝ) (8819 / 10)) at hc
  have h := (Measurement.consistentWith_Icc_iff _ _ _).mp hc
  norm_num [tau_n_beam_nist2013] at h

theorem vud_neutron_superallowed_bridge_verdict :
    (∀ K GF2 DR Ft fn dn tau lam : ℝ, K ≠ 0 → GF2 ≠ 0 → 1 + DR ≠ 0 →
      vudSqNeutron K GF2 DR fn dn tau lam / vudSqSuperallowed K GF2 DR Ft =
        neutronSuperallowedRatio Ft fn dn tau lam) ∧
    neutronSuperallowedRatio ft_superallowed_ht2020.value phaseSpaceF
      neutron_outer_rc_cms2018.value tau_n_ucntau2021.value lambda_perkeo3_2019.value ∈
      Set.Icc (100084 / 100000 : ℝ) (100086 / 100000) ∧
    neutronSuperallowedRatio ft_superallowed_ht2020.value phaseSpaceF
      neutron_outer_rc_cms2018.value tau_n_beam_nist2013.value lambda_perkeo3_2019.value ∈
      Set.Icc (98963 / 100000 : ℝ) (98964 / 100000) ∧
    tau_n_ucntau2021.disjointFrom tau_n_beam_nist2013 ∧
    TestablePrediction.isConsistent (alpha := UCNTauBottleLifetimeTest) :=
  ⟨fun _ _ _ _ _ _ _ _ hK hG hDR => vud_ratio_cancels_inner_rc _ _ _ _ _ _ _ _ hK hG hDR,
   ucntau_perkeo_ratio_mem, beam_perkeo_ratio_mem,
   beam_bottle_lifetime_tension_exceeds_4_3_sigma.1,
   ucnTauBottleLifetimeTest_consistent⟩

assert_pure_kernel vud_ratio_cancels_inner_rc
assert_pure_kernel vud_ratio_independent_of_inner_rc_and_normalisation
assert_pure_kernel superallowed_vud_sq_inner_rc_rescaling
assert_pure_kernel lattice_inner_rc_shifts_superallowed_vud
assert_pure_kernel ucntau_perkeo_ratio_mem
assert_pure_kernel beam_perkeo_ratio_mem
assert_pure_kernel bottle_restores_superallowed_vud_beam_does_not
assert_pure_kernel beam_bottle_lifetime_tension_exceeds_4_3_sigma
assert_pure_kernel beam_lifetime_restores_superallowed_vud_refuted
assert_pure_kernel tau_n_ucntau2021_interval_eq
assert_pure_kernel ucnTauBottleLifetimeTest_consistent
assert_pure_kernel ucntau_band_is_master_formula_input_box_band
assert_pure_kernel vud_neutron_superallowed_bridge_verdict

end VudNeutronSuperallowedRatio
end PhysProof
