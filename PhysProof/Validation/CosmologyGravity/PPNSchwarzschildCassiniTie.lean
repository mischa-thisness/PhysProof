import PhysProof.Physics.Gravity.SchwarzschildPPN
import PhysProof.Validation.CosmologyGravity.PrecisionGRTest
import PhysProof.Util.AssertPureKernel

/-! PPN Schwarzschild Cassini Tie — Routes the iff theorems of SchwarzschildPPN (the isotropic Schwarzschild expansion admits exactly γ = 1 and β = 1) into the Cassini and INPOP10a planetary-ephemeris intervals. -/

set_option linter.style.longLine false

namespace PhysProof.PPNSchwarzschildCassiniTie

open PhysProof
open PhysProof.Physics.Gravity.SchwarzschildPPN
open PhysProof.Physics.Gravity.PhotonSphere
open Filter Topology Asymptotics

noncomputable section

theorem cassini_interval_eq :
    ppn_gamma.interval = Set.Icc (499999 / 500000 : ℝ) (250011 / 250000) := by
  rw [Measurement.interval]
  congr 1 <;> simp [ppn_gamma] <;> norm_num

theorem inpop_interval_eq :
    ppn_beta.interval = Set.Icc (999881 / 1000000 : ℝ) (1000037 / 1000000) := by
  rw [Measurement.interval]
  congr 1 <;> simp [ppn_beta] <;> norm_num

def cassiniTwoSigma : Set ℝ :=
  Set.Icc ((ppn_gamma.value : ℝ) - 2 * ppn_gamma.uncertainty)
    ((ppn_gamma.value : ℝ) + 2 * ppn_gamma.uncertainty)

theorem cassiniTwoSigma_eq :
    cassiniTwoSigma = Set.Icc (39999 / 40000 : ℝ) (1000067 / 1000000) := by
  rw [cassiniTwoSigma]
  congr 1 <;> simp [ppn_gamma] <;> norm_num

theorem schwarzschild_gamma_mem_cassini (γ : ℝ)
    (h : (fun u => ppnSpatial u - (1 + 2 * γ * u)) =o[𝓝[>] 0] (fun u => u)) :
    γ ∈ ppn_gamma.interval := by
  rw [(ppn_gamma_iff γ).mp h]
  exact gr_prediction_mem_ppn_gamma_interval

theorem schwarzschild_beta_mem_inpop (β : ℝ)
    (h : (fun u => ppnLapse u - (1 - 2 * u + 2 * β * u ^ 2)) =o[𝓝[>] 0] (fun u => u ^ 2)) :
    β ∈ ppn_beta.interval := by
  rw [(ppn_beta_iff β).mp h]
  exact gr_prediction_mem_ppn_beta_interval

theorem isotropic_grr_gamma_mem_cassini (M : ℝ) (hM : 0 < M) (γ : ℝ)
    (h : (fun ρ => deriv (isotropicRadius M) ρ ^ 2 / isotropicLapse M ρ - (1 + 2 * γ * (M / ρ)))
        =o[atTop] (fun ρ => M / ρ)) :
    γ ∈ ppn_gamma.interval := by
  rw [(isotropic_ppn_gamma_iff_grr M hM γ).mp h]
  exact gr_prediction_mem_ppn_gamma_interval

theorem isotropic_lapse_beta_mem_inpop (M : ℝ) (hM : 0 < M) (β : ℝ)
    (h : (fun ρ => isotropicLapse M ρ - (1 - 2 * (M / ρ) + 2 * β * (M / ρ) ^ 2)) =o[atTop]
        (fun ρ => (M / ρ) ^ 2)) :
    β ∈ ppn_beta.interval := by
  rw [(isotropic_ppn_beta_iff M hM β).mp h]
  exact gr_prediction_mem_ppn_beta_interval

theorem schwarzschild_admitted_gamma_eq_singleton :
    {γ : ℝ | (fun u => ppnSpatial u - (1 + 2 * γ * u)) =o[𝓝[>] 0] (fun u => u)} = {1} :=
  Set.ext fun γ => ppn_gamma_iff γ

theorem schwarzschild_admitted_beta_eq_singleton :
    {β : ℝ | (fun u => ppnLapse u - (1 - 2 * u + 2 * β * u ^ 2)) =o[𝓝[>] 0] (fun u => u ^ 2)} =
      {1} :=
  Set.ext fun β => ppn_beta_iff β

theorem schwarzschild_gamma_mem_ppnGammaTest_bound (γ : ℝ)
    (h : (fun u => ppnSpatial u - (1 + 2 * γ * u)) =o[𝓝[>] 0] (fun u => u)) :
    γ ∈ TestablePrediction.theoreticalBound (alpha := PPNGammaTest) := by
  rw [(ppn_gamma_iff γ).mp h]
  show (1 : ℝ) ∈ Set.Icc (999 / 1000 : ℝ) (1001 / 1000)
  constructor <;> norm_num

theorem schwarzschild_beta_mem_ppnBetaTest_bound (β : ℝ)
    (h : (fun u => ppnLapse u - (1 - 2 * u + 2 * β * u ^ 2)) =o[𝓝[>] 0] (fun u => u ^ 2)) :
    β ∈ TestablePrediction.theoreticalBound (alpha := PPNBetaTest) := by
  rw [(ppn_beta_iff β).mp h]
  show (1 : ℝ) ∈ Set.Icc (999 / 1000 : ℝ) (1001 / 1000)
  constructor <;> norm_num

theorem schwarzschild_ppn_cassini_inpop_tie :
    {γ : ℝ | (fun u => ppnSpatial u - (1 + 2 * γ * u)) =o[𝓝[>] 0] (fun u => u)} = {1} ∧
    {β : ℝ | (fun u => ppnLapse u - (1 - 2 * u + 2 * β * u ^ 2)) =o[𝓝[>] 0]
        (fun u => u ^ 2)} = {1} ∧
    {γ : ℝ | (fun u => ppnSpatial u - (1 + 2 * γ * u)) =o[𝓝[>] 0] (fun u => u)} ⊆
        ppn_gamma.interval ∧
    {β : ℝ | (fun u => ppnLapse u - (1 - 2 * u + 2 * β * u ^ 2)) =o[𝓝[>] 0]
        (fun u => u ^ 2)} ⊆ ppn_beta.interval ∧
    (∀ M : ℝ, 0 < M → ∀ γ : ℝ,
      (fun ρ => deriv (isotropicRadius M) ρ ^ 2 / isotropicLapse M ρ - (1 + 2 * γ * (M / ρ)))
        =o[atTop] (fun ρ => M / ρ) → γ ∈ ppn_gamma.interval) ∧
    (∀ M : ℝ, 0 < M → ∀ β : ℝ,
      (fun ρ => isotropicLapse M ρ - (1 - 2 * (M / ρ) + 2 * β * (M / ρ) ^ 2)) =o[atTop]
        (fun ρ => (M / ρ) ^ 2) → β ∈ ppn_beta.interval) :=
  ⟨schwarzschild_admitted_gamma_eq_singleton, schwarzschild_admitted_beta_eq_singleton,
    fun γ h => schwarzschild_gamma_mem_cassini γ h, fun β h => schwarzschild_beta_mem_inpop β h,
    isotropic_grr_gamma_mem_cassini, isotropic_lapse_beta_mem_inpop⟩

theorem without_lapse_gamma_not_mem_cassini (M : ℝ) (hM : 0 < M) (γ : ℝ)
    (h : (fun ρ => deriv (isotropicRadius M) ρ ^ 2 - (1 + 2 * γ * (M / ρ)))
        =o[atTop] (fun ρ => M / ρ)) :
    γ ∉ ppn_gamma.interval := by
  rw [(isotropic_grr_without_lapse_gamma_iff M hM γ).mp h, cassini_interval_eq, Set.mem_Icc]
  norm_num

theorem isotropic_beta_massless_admits_any (β : ℝ) :
    (fun ρ => isotropicLapse 0 ρ - (1 - 2 * (0 / ρ) + 2 * β * (0 / ρ) ^ 2)) =o[atTop]
      (fun ρ => (0 / ρ) ^ 2) := by
  have h : (fun ρ : ℝ => isotropicLapse 0 ρ - (1 - 2 * (0 / ρ) + 2 * β * (0 / ρ) ^ 2)) =
      fun _ => 0 := by
    funext ρ
    simp [isotropicLapse, schwarzschildLapse]
  rw [h]
  exact isLittleO_zero _ _

theorem isotropic_beta_tie_needs_positive_mass :
    ¬ ∀ M β : ℝ,
      (fun ρ => isotropicLapse M ρ - (1 - 2 * (M / ρ) + 2 * β * (M / ρ) ^ 2)) =o[atTop]
        (fun ρ => (M / ρ) ^ 2) → β ∈ ppn_beta.interval := by
  intro h
  have h0 := h 0 0 (isotropic_beta_massless_admits_any 0)
  rw [inpop_interval_eq, Set.mem_Icc] at h0
  norm_num at h0

def bransDickeGamma (ω : ℝ) : ℝ := (1 + ω) / (2 + ω)

theorem bransDickeGamma_eq (ω : ℝ) (hω : 2 + ω ≠ 0) :
    bransDickeGamma ω = 1 - 1 / (2 + ω) := by
  unfold bransDickeGamma
  field_simp
  ring

theorem bransDickeGamma_lt_one (ω : ℝ) (hω : -2 < ω) : bransDickeGamma ω < 1 := by
  have h2 : 0 < 2 + ω := by linarith
  rw [bransDickeGamma, div_lt_one h2]
  linarith

theorem bransDickeGamma_mem_cassini_iff (ω : ℝ) (hω : -2 < ω) :
    bransDickeGamma ω ∈ ppn_gamma.interval ↔ 499998 ≤ ω := by
  have h2 : 0 < 2 + ω := by linarith
  rw [cassini_interval_eq, Set.mem_Icc, bransDickeGamma, le_div_iff₀ h2, div_le_iff₀ h2]
  constructor
  · rintro ⟨h1, -⟩
    linarith
  · intro h
    constructor <;> linarith

theorem bransDickeGamma_mem_cassiniTwoSigma_iff (ω : ℝ) (hω : -2 < ω) :
    bransDickeGamma ω ∈ cassiniTwoSigma ↔ 39998 ≤ ω := by
  have h2 : 0 < 2 + ω := by linarith
  rw [cassiniTwoSigma_eq, Set.mem_Icc, bransDickeGamma, le_div_iff₀ h2, div_le_iff₀ h2]
  constructor
  · rintro ⟨h1, -⟩
    linarith
  · intro h
    constructor <;> linarith

theorem bransDickeGamma_mem_cassini_iff_all (ω : ℝ) :
    bransDickeGamma ω ∈ ppn_gamma.interval ↔ 499998 ≤ ω ∨ ω ≤ -250022 / 11 := by
  rcases lt_trichotomy ω (-2) with hlt | heq | hgt
  · have h2 : 2 + ω < 0 := by linarith
    rw [cassini_interval_eq, Set.mem_Icc, bransDickeGamma, le_div_iff_of_neg h2,
      div_le_iff_of_neg h2]
    constructor
    · rintro ⟨-, h⟩
      right
      linarith
    · rintro (h | h)
      · exfalso
        linarith
      · constructor <;> linarith
  · subst heq
    rw [cassini_interval_eq, Set.mem_Icc, bransDickeGamma]
    norm_num
  · rw [bransDickeGamma_mem_cassini_iff ω hgt]
    constructor
    · exact Or.inl
    · rintro (h | h)
      · exact h
      · exfalso
        linarith

theorem bransDickeGamma_mem_cassiniTwoSigma_iff_all (ω : ℝ) :
    bransDickeGamma ω ∈ cassiniTwoSigma ↔ 39998 ≤ ω ∨ ω ≤ -1000134 / 67 := by
  rcases lt_trichotomy ω (-2) with hlt | heq | hgt
  · have h2 : 2 + ω < 0 := by linarith
    rw [cassiniTwoSigma_eq, Set.mem_Icc, bransDickeGamma, le_div_iff_of_neg h2,
      div_le_iff_of_neg h2]
    constructor
    · rintro ⟨-, h⟩
      right
      linarith
    · rintro (h | h)
      · exfalso
        linarith
      · constructor <;> linarith
  · subst heq
    rw [cassiniTwoSigma_eq, Set.mem_Icc, bransDickeGamma]
    norm_num
  · rw [bransDickeGamma_mem_cassiniTwoSigma_iff ω hgt]
    constructor
    · exact Or.inl
    · rintro (h | h)
      · exact h
      · exfalso
        linarith

theorem bransDickeGamma_ne_one (ω : ℝ) : bransDickeGamma ω ≠ 1 := by
  unfold bransDickeGamma
  intro h
  by_cases h2 : 2 + ω = 0
  · rw [h2, div_zero] at h
    exact zero_ne_one h
  · rw [div_eq_one_iff_eq h2] at h
    linarith

theorem bransDicke_not_admitted_by_schwarzschild (ω : ℝ) :
    ¬ (fun u => ppnSpatial u - (1 + 2 * bransDickeGamma ω * u)) =o[𝓝[>] 0] (fun u => u) := by
  rw [ppn_gamma_iff]
  exact bransDickeGamma_ne_one ω

theorem bransDickeGamma_tendsto_one : Tendsto bransDickeGamma atTop (𝓝 1) := by
  have h : Tendsto (fun ω : ℝ => 2 + ω) atTop atTop :=
    tendsto_atTop_add_const_left _ 2 tendsto_id
  have h2 : Tendsto (fun ω : ℝ => 1 - (2 + ω)⁻¹) atTop (𝓝 (1 - 0)) :=
    (tendsto_inv_atTop_zero.comp h).const_sub 1
  rw [sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (-2)] with ω hω
  have hne : 2 + ω ≠ 0 := by linarith
  unfold bransDickeGamma
  field_simp
  ring

theorem bransDicke_cassini_iff_needs_domain :
    ¬ ∀ ω : ℝ, (bransDickeGamma ω ∈ ppn_gamma.interval ↔ 499998 ≤ ω) := by
  intro h
  have hmem : bransDickeGamma (-1000000) ∈ ppn_gamma.interval := by
    rw [bransDickeGamma_mem_cassini_iff_all]
    right
    norm_num
  have := (h (-1000000)).mp hmem
  norm_num at this

theorem bransDicke_omega_threshold_sharp :
    bransDickeGamma 499998 ∈ ppn_gamma.interval ∧
    bransDickeGamma 499997 ∉ ppn_gamma.interval ∧
    bransDickeGamma 39998 ∈ cassiniTwoSigma ∧
    bransDickeGamma 39997 ∉ cassiniTwoSigma := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [bransDickeGamma_mem_cassini_iff _ (by norm_num)]
  · rw [bransDickeGamma_mem_cassini_iff _ (by norm_num)]
    norm_num
  · rw [bransDickeGamma_mem_cassiniTwoSigma_iff _ (by norm_num)]
  · rw [bransDickeGamma_mem_cassiniTwoSigma_iff _ (by norm_num)]
    norm_num

theorem bransDicke_forty_thousand_two_sigma_only :
    bransDickeGamma 40000 ∈ cassiniTwoSigma ∧ bransDickeGamma 40000 ∉ ppn_gamma.interval := by
  refine ⟨?_, ?_⟩
  · rw [bransDickeGamma_mem_cassiniTwoSigma_iff _ (by norm_num)]
    norm_num
  · rw [bransDickeGamma_mem_cassini_iff _ (by norm_num)]
    norm_num

theorem cassini_does_not_force_schwarzschild :
    ∃ γ ∈ ppn_gamma.interval,
      ¬ (fun u => ppnSpatial u - (1 + 2 * γ * u)) =o[𝓝[>] 0] (fun u => u) :=
  ⟨bransDickeGamma 499998, bransDicke_omega_threshold_sharp.1,
    bransDicke_not_admitted_by_schwarzschild 499998⟩

example : (1 : ℝ) ∈ ppn_gamma.interval :=
  schwarzschild_gamma_mem_cassini 1 ((ppn_gamma_iff 1).mpr rfl)

example : (1 : ℝ) ∈ ppn_beta.interval :=
  isotropic_lapse_beta_mem_inpop 1 one_pos 1 ((isotropic_ppn_beta_iff 1 one_pos 1).mpr rfl)

example : bransDickeGamma 0 = 1 / 2 ∧ bransDickeGamma 0 ∉ ppn_gamma.interval := by
  refine ⟨by norm_num [bransDickeGamma], ?_⟩
  rw [bransDickeGamma_mem_cassini_iff _ (by norm_num)]
  norm_num

example : bransDickeGamma 499998 = 499999 / 500000 := by
  norm_num [bransDickeGamma]

example : bransDickeGamma (-1000000) = 999999 / 999998 := by
  norm_num [bransDickeGamma]

assert_pure_kernel cassini_interval_eq
assert_pure_kernel inpop_interval_eq
assert_pure_kernel cassiniTwoSigma_eq
assert_pure_kernel schwarzschild_gamma_mem_cassini
assert_pure_kernel schwarzschild_beta_mem_inpop
assert_pure_kernel isotropic_grr_gamma_mem_cassini
assert_pure_kernel isotropic_lapse_beta_mem_inpop
assert_pure_kernel schwarzschild_admitted_gamma_eq_singleton
assert_pure_kernel schwarzschild_admitted_beta_eq_singleton
assert_pure_kernel schwarzschild_gamma_mem_ppnGammaTest_bound
assert_pure_kernel schwarzschild_beta_mem_ppnBetaTest_bound
assert_pure_kernel schwarzschild_ppn_cassini_inpop_tie
assert_pure_kernel without_lapse_gamma_not_mem_cassini
assert_pure_kernel isotropic_beta_massless_admits_any
assert_pure_kernel isotropic_beta_tie_needs_positive_mass
assert_pure_kernel bransDickeGamma_eq
assert_pure_kernel bransDickeGamma_lt_one
assert_pure_kernel bransDickeGamma_mem_cassini_iff
assert_pure_kernel bransDickeGamma_mem_cassiniTwoSigma_iff
assert_pure_kernel bransDickeGamma_mem_cassini_iff_all
assert_pure_kernel bransDickeGamma_mem_cassiniTwoSigma_iff_all
assert_pure_kernel bransDickeGamma_ne_one
assert_pure_kernel bransDicke_not_admitted_by_schwarzschild
assert_pure_kernel bransDickeGamma_tendsto_one
assert_pure_kernel bransDicke_cassini_iff_needs_domain
assert_pure_kernel bransDicke_omega_threshold_sharp
assert_pure_kernel bransDicke_forty_thousand_two_sigma_only
assert_pure_kernel cassini_does_not_force_schwarzschild

end

end PhysProof.PPNSchwarzschildCassiniTie
