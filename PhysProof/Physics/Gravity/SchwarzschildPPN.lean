import PhysProof.Physics.Gravity.PhotonSphere
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import PhysProof.Util.AssertPureKernel

/-! Schwarzschild PPN — Geometric units `G = c = 1` (and `ħ = k_B = 1` for the Hawking temperature). -/

set_option linter.style.longLine false

namespace PhysProof.Physics.Gravity.SchwarzschildPPN

open PhysProof.Physics.Gravity.PhotonSphere
open Filter Topology Asymptotics

noncomputable section

def isotropicRadius (M ρ : ℝ) : ℝ :=
  ρ * (1 + M / (2 * ρ)) ^ 2

def isotropicRadiusDeriv (M ρ : ℝ) : ℝ :=
  (1 + M / (2 * ρ)) * (1 - M / (2 * ρ))

theorem hasDerivAt_isotropicRadius (M ρ : ℝ) (hρ : ρ ≠ 0) :
    HasDerivAt (isotropicRadius M) (isotropicRadiusDeriv M ρ) ρ := by
  have hfun : isotropicRadius M = fun x : ℝ => x * (1 + M / 2 * x⁻¹) ^ 2 := by
    funext x
    unfold isotropicRadius
    ring
  rw [hfun]
  have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-(ρ ^ 2)⁻¹) ρ := hasDerivAt_inv hρ
  have hin : HasDerivAt (fun x : ℝ => 1 + M / 2 * x⁻¹) (M / 2 * (-(ρ ^ 2)⁻¹)) ρ := by
    simpa using (hinv.const_mul (M / 2)).const_add 1
  have hsq := hin.fun_pow 2
  have hprod := (hasDerivAt_id' (x := ρ)).fun_mul hsq
  convert hprod using 1
  unfold isotropicRadiusDeriv
  norm_num
  field_simp
  ring

theorem deriv_isotropicRadius (M ρ : ℝ) (hρ : ρ ≠ 0) :
    deriv (isotropicRadius M) ρ = isotropicRadiusDeriv M ρ :=
  (hasDerivAt_isotropicRadius M ρ hρ).deriv

theorem isotropicRadius_sub_horizon (M ρ : ℝ) (hρ : ρ ≠ 0) :
    isotropicRadius M ρ - schwarzschildHorizonRadius M = (2 * ρ - M) ^ 2 / (4 * ρ) := by
  unfold isotropicRadius schwarzschildHorizonRadius
  field_simp
  ring

theorem isotropicRadius_at_isotropicHorizon (M : ℝ) (hM : M ≠ 0) :
    isotropicRadius M (M / 2) = schwarzschildHorizonRadius M := by
  unfold isotropicRadius schwarzschildHorizonRadius
  field_simp
  ring

theorem isotropicRadius_inversion (M ρ : ℝ) (hM : M ≠ 0) (hρ : ρ ≠ 0) :
    isotropicRadius M (M ^ 2 / (4 * ρ)) = isotropicRadius M ρ := by
  unfold isotropicRadius
  field_simp
  ring

theorem isotropicRadius_strictMonoOn (M : ℝ) (hM : 0 ≤ M) :
    StrictMonoOn (isotropicRadius M) (Set.Ioi (M / 2)) := by
  intro a ha b hb hab
  simp only [Set.mem_Ioi] at ha hb
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have key : isotropicRadius M b - isotropicRadius M a =
      (b - a) * (4 * a * b - M ^ 2) / (4 * a * b) := by
    unfold isotropicRadius
    field_simp
    ring
  have hprod : M ^ 2 < 4 * a * b := by nlinarith
  rw [← sub_pos, key]
  apply div_pos
  · exact mul_pos (sub_pos.mpr hab) (by linarith)
  · positivity

theorem isotropicRadius_bijOn_exterior (M : ℝ) (hM : 0 ≤ M) :
    Set.BijOn (isotropicRadius M) (Set.Ioi (M / 2)) (Set.Ioi (schwarzschildHorizonRadius M)) := by
  refine ⟨?_, (isotropicRadius_strictMonoOn M hM).injOn, ?_⟩
  · intro ρ hρ
    simp only [Set.mem_Ioi] at hρ ⊢
    have hρ0 : 0 < ρ := by linarith
    have h := isotropicRadius_sub_horizon M ρ hρ0.ne'
    have hpos : 0 < (2 * ρ - M) ^ 2 / (4 * ρ) := by
      apply div_pos
      · have : 2 * ρ - M ≠ 0 := by linarith
        positivity
      · positivity
    linarith
  · intro r hr
    simp only [Set.mem_Ioi] at hr
    unfold schwarzschildHorizonRadius at hr
    have hr0 : 0 < r := by linarith
    have hdisc : 0 ≤ r ^ 2 - 2 * M * r := by nlinarith
    set s := Real.sqrt (r ^ 2 - 2 * M * r) with hs_def
    have hs : s ^ 2 = r ^ 2 - 2 * M * r := Real.sq_sqrt hdisc
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    refine ⟨(r - M + s) / 2, ?_, ?_⟩
    · simp only [Set.mem_Ioi]
      linarith
    · have hden : r - M + s ≠ 0 := by linarith
      unfold isotropicRadius
      field_simp
      linear_combination hs

def isotropicLapse (M ρ : ℝ) : ℝ :=
  schwarzschildLapse M (isotropicRadius M ρ)

def isotropicConformalFactor (M ρ : ℝ) : ℝ :=
  (isotropicRadius M ρ / ρ) ^ 2

theorem isotropic_lapse_eq (M ρ : ℝ) (hρ : ρ ≠ 0) (hplus : 2 * ρ + M ≠ 0) :
    isotropicLapse M ρ = ((1 - M / (2 * ρ)) / (1 + M / (2 * ρ))) ^ 2 := by
  unfold isotropicLapse schwarzschildLapse isotropicRadius
  have h1 : 1 + M / (2 * ρ) ≠ 0 := by
    rw [show 1 + M / (2 * ρ) = (2 * ρ + M) / (2 * ρ) by field_simp]
    exact div_ne_zero hplus (by positivity)
  field_simp
  ring

theorem isotropicLapse_at_isotropicHorizon (M : ℝ) (hM : M ≠ 0) :
    isotropicLapse M (M / 2) = 0 := by
  unfold isotropicLapse
  rw [isotropicRadius_at_isotropicHorizon M hM]
  exact schwarzschildLapse_at_horizon M hM

theorem isotropic_spatial_conformal (M ρ : ℝ) (hρ : ρ ≠ 0) (hplus : 2 * ρ + M ≠ 0)
    (hminus : 2 * ρ - M ≠ 0) :
    deriv (isotropicRadius M) ρ ^ 2 / isotropicLapse M ρ = (1 + M / (2 * ρ)) ^ 4 ∧
      isotropicConformalFactor M ρ = (1 + M / (2 * ρ)) ^ 4 := by
  refine ⟨?_, ?_⟩
  · rw [deriv_isotropicRadius M ρ hρ, isotropic_lapse_eq M ρ hρ hplus]
    unfold isotropicRadiusDeriv
    have e1 : 1 + M / (2 * ρ) = (2 * ρ + M) / (2 * ρ) := by field_simp
    have e2 : 1 - M / (2 * ρ) = (2 * ρ - M) / (2 * ρ) := by field_simp
    rw [e1, e2]
    field_simp
  · unfold isotropicConformalFactor isotropicRadius
    field_simp

theorem isotropic_spatial_conformal_exterior (M ρ : ℝ) (hM : 0 < M) (hρ : M / 2 < ρ) :
    deriv (isotropicRadius M) ρ ^ 2 / isotropicLapse M ρ = (1 + M / (2 * ρ)) ^ 4 ∧
      isotropicConformalFactor M ρ = (1 + M / (2 * ρ)) ^ 4 :=
  isotropic_spatial_conformal M ρ (by linarith) (by linarith) (by linarith)

theorem isotropic_spatial_conformal_fails_at_isotropic_horizon :
    ¬ (deriv (isotropicRadius 2) 1 ^ 2 / isotropicLapse 2 1 = (1 + 2 / (2 * 1)) ^ 4) := by
  rw [deriv_isotropicRadius 2 1 one_ne_zero]
  unfold isotropicRadiusDeriv isotropicLapse schwarzschildLapse isotropicRadius
  norm_num

theorem schwarzschild_coords_not_isotropic (M r : ℝ) (hM : M ≠ 0) (hr : r ≠ 0) :
    1 / schwarzschildLapse M r ≠ 1 := by
  intro h
  have hf : schwarzschildLapse M r ≠ 0 := by
    intro h0
    rw [h0] at h
    norm_num at h
  have h1 : schwarzschildLapse M r = 1 := by
    field_simp at h
    linarith
  unfold schwarzschildLapse at h1
  have : 2 * M / r = 0 := by linarith
  rcases div_eq_zero_iff.mp this with h2 | h2
  · exact hM (by linarith)
  · exact hr h2

def ppnLapse (u : ℝ) : ℝ :=
  ((1 - u / 2) / (1 + u / 2)) ^ 2

def ppnSpatial (u : ℝ) : ℝ :=
  (1 + u / 2) ^ 4

theorem isotropicLapse_eq_ppnLapse (M ρ : ℝ) (hρ : ρ ≠ 0) (hplus : 2 * ρ + M ≠ 0) :
    isotropicLapse M ρ = ppnLapse (M / ρ) := by
  rw [isotropic_lapse_eq M ρ hρ hplus]
  unfold ppnLapse
  congr 2 <;> field_simp

theorem isotropicConformalFactor_eq_ppnSpatial (M ρ : ℝ) (hρ : ρ ≠ 0) :
    isotropicConformalFactor M ρ = ppnSpatial (M / ρ) := by
  unfold isotropicConformalFactor ppnSpatial isotropicRadius
  field_simp

theorem ppn_gtt_expansion (u : ℝ) (hu : 2 + u ≠ 0) :
    ppnLapse u = 1 - 2 * u + 2 * u ^ 2 - u ^ 3 * (3 + u) / (2 * (1 + u / 2) ^ 2) := by
  have h : 1 + u / 2 ≠ 0 := by
    intro h0
    apply hu
    linarith
  unfold ppnLapse
  field_simp
  ring

theorem ppn_gij_expansion (u : ℝ) :
    ppnSpatial u = 1 + 2 * u + u ^ 2 * (3 / 2 + u / 2 + u ^ 2 / 16) := by
  unfold ppnSpatial
  ring

theorem ppn_gtt_remainder_bounds (u : ℝ) (hu : 0 ≤ u) :
    0 ≤ (1 - 2 * u + 2 * u ^ 2) - ppnLapse u ∧
      (1 - 2 * u + 2 * u ^ 2) - ppnLapse u ≤ 3 / 2 * u ^ 3 := by
  have h2 : 2 + u ≠ 0 := by linarith
  have hrem : (1 - 2 * u + 2 * u ^ 2) - ppnLapse u =
      u ^ 3 * (3 + u) / (2 * (1 + u / 2) ^ 2) := by
    rw [ppn_gtt_expansion u h2]
    ring
  rw [hrem]
  have hden : 0 < 2 * (1 + u / 2) ^ 2 := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hden]
  have hu3 : 0 ≤ u ^ 3 := by positivity
  nlinarith [mul_nonneg hu3 hu, mul_nonneg hu3 (mul_nonneg hu hu)]

theorem ppn_gij_remainder_bounds (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ ppnSpatial u - (1 + 2 * u) ∧ ppnSpatial u - (1 + 2 * u) ≤ 33 / 16 * u ^ 2 := by
  rw [ppn_gij_expansion u]
  have hu2 : 0 ≤ u ^ 2 := by positivity
  refine ⟨by ring_nf; positivity, ?_⟩
  have hq : u / 2 + u ^ 2 / 16 ≤ 1 / 2 + 1 / 16 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hq hu2]

theorem isLittleO_of_eventuallyEq_pow_mul {k n : ℕ} (hkn : n < k) {p f : ℝ → ℝ}
    (hp : ContinuousAt p 0) (hf : ∀ᶠ u in 𝓝 (0 : ℝ), f u = u ^ k * p u) :
    f =o[𝓝 0] (fun u => u ^ n) := by
  have hpO : p =O[𝓝 0] (fun _ => (1 : ℝ)) := hp.tendsto.isBigO_one ℝ
  have h1 : (fun u => u ^ k * p u) =O[𝓝 0] (fun u => u ^ k) := by
    simpa using (isBigO_refl (fun u : ℝ => u ^ k) (𝓝 0)).mul hpO
  exact (h1.trans_isLittleO (isLittleO_pow_pow hkn)).congr'
    (hf.mono fun u hu => hu.symm) EventuallyEq.rfl

theorem coeff_eq_of_isLittleO {α : Type*} {l : Filter α} {f g : α → ℝ} {a b : ℝ}
    (hg : ∃ᶠ x in l, g x ≠ 0)
    (ha : (fun x => f x - a * g x) =o[l] g) (hb : (fun x => f x - b * g x) =o[l] g) :
    a = b := by
  by_contra hab
  have h2 : (fun x => (b - a) * g x) =o[l] g :=
    (ha.sub hb).congr_left (fun x => by ring)
  rw [isLittleO_const_mul_left_iff (sub_ne_zero.mpr (Ne.symm hab))] at h2
  exact isLittleO_irrefl hg h2

theorem ppn_beta_eq_one :
    (fun u => ppnLapse u - (1 - 2 * u + 2 * 1 * u ^ 2)) =o[𝓝 0] (fun u => u ^ 2) := by
  apply isLittleO_of_eventuallyEq_pow_mul (k := 3) (by norm_num)
    (p := fun u => -(3 + u) / (2 * (1 + u / 2) ^ 2))
  · fun_prop (disch := norm_num)
  · have hne : ∀ᶠ u in 𝓝 (0 : ℝ), 2 + u ≠ 0 := by
      have : ContinuousAt (fun u : ℝ => 2 + u) 0 := by fun_prop
      exact this.eventually_ne (by norm_num)
    filter_upwards [hne] with u hu
    rw [ppn_gtt_expansion u hu]
    ring

theorem ppn_gamma_eq_one :
    (fun u => ppnSpatial u - (1 + 2 * 1 * u)) =o[𝓝 0] (fun u => u) := by
  have h : (fun u => ppnSpatial u - (1 + 2 * 1 * u)) =o[𝓝 0] (fun u => u ^ 1) := by
    apply isLittleO_of_eventuallyEq_pow_mul (k := 2) (by norm_num)
      (p := fun u => 3 / 2 + u / 2 + u ^ 2 / 16)
    · fun_prop
    · filter_upwards with u
      rw [ppn_gij_expansion u]
      ring
  simpa using h

theorem ppn_newton_expansion :
    (fun u => ppnLapse u - (1 - 2 * u)) =o[𝓝 0] (fun u => u) := by
  have h1 : (fun u : ℝ => u ^ 2) =o[𝓝 0] (fun u => u ^ 1) := isLittleO_pow_pow (by norm_num)
  have h2 := (ppn_beta_eq_one.trans h1).add (h1.const_mul_left 2)
  simpa using h2.congr_left (fun _ => by ring)

theorem frequently_pow_ne_zero_nhdsGT (n : ℕ) : ∃ᶠ u in 𝓝[>] (0 : ℝ), u ^ n ≠ 0 := by
  have h : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u := self_mem_nhdsWithin
  exact (h.mono fun _ hu => pow_ne_zero n hu.ne').frequently

theorem ppn_newton_iff (c : ℝ) :
    (fun u => ppnLapse u - (1 - c * u)) =o[𝓝[>] 0] (fun u => u) ↔ c = 2 := by
  have h1 := ppn_newton_expansion.mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  constructor
  · intro h
    have := coeff_eq_of_isLittleO (f := fun u => ppnLapse u - 1) (a := -c) (b := -2)
      (by simpa using frequently_pow_ne_zero_nhdsGT 1)
      (h.congr_left fun _ => by ring) (h1.congr_left fun _ => by ring)
    linarith
  · rintro rfl
    exact h1

theorem ppn_beta_iff (β : ℝ) :
    (fun u => ppnLapse u - (1 - 2 * u + 2 * β * u ^ 2)) =o[𝓝[>] 0] (fun u => u ^ 2) ↔
      β = 1 := by
  have h1 := ppn_beta_eq_one.mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  constructor
  · intro h
    have := coeff_eq_of_isLittleO (f := fun u => ppnLapse u - (1 - 2 * u)) (a := 2 * β)
      (b := 2 * 1) (frequently_pow_ne_zero_nhdsGT 2)
      (h.congr_left fun _ => by ring) (h1.congr_left fun _ => by ring)
    linarith
  · rintro rfl
    exact h1

theorem ppn_gamma_iff (γ : ℝ) :
    (fun u => ppnSpatial u - (1 + 2 * γ * u)) =o[𝓝[>] 0] (fun u => u) ↔ γ = 1 := by
  have h1 := ppn_gamma_eq_one.mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  constructor
  · intro h
    have := coeff_eq_of_isLittleO (f := fun u => ppnSpatial u - 1) (a := 2 * γ)
      (b := 2 * 1) (by simpa using frequently_pow_ne_zero_nhdsGT 1)
      (h.congr_left fun _ => by ring) (h1.congr_left fun _ => by ring)
    linarith
  · rintro rfl
    exact h1

theorem ppn_coefficients_unique (β γ : ℝ)
    (hβ : (fun u => ppnLapse u - (1 - 2 * u + 2 * β * u ^ 2)) =o[𝓝[>] 0] (fun u => u ^ 2))
    (hγ : (fun u => ppnSpatial u - (1 + 2 * γ * u)) =o[𝓝[>] 0] (fun u => u)) :
    β = 1 ∧ γ = 1 :=
  ⟨(ppn_beta_iff β).mp hβ, (ppn_gamma_iff γ).mp hγ⟩

theorem brans_dicke_omega_zero_excluded :
    ¬ (fun u => ppnSpatial u - (1 + 2 * ((1 + 0) / (2 + 0)) * u)) =o[𝓝[>] 0] (fun u => u) := by
  rw [ppn_gamma_iff]
  norm_num

theorem tendsto_mass_div_atTop (M : ℝ) (hM : 0 < M) :
    Tendsto (fun ρ : ℝ => M / ρ) atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul M
  · filter_upwards [eventually_gt_atTop 0] with ρ hρ
    exact div_pos hM hρ

theorem frequently_mass_div_pow_ne_zero (M : ℝ) (hM : 0 < M) (n : ℕ) :
    ∃ᶠ ρ in atTop, (M / ρ) ^ n ≠ 0 :=
  ((eventually_gt_atTop (0 : ℝ)).mono fun _ hρ => pow_ne_zero n (div_pos hM hρ).ne').frequently

theorem isLittleO_atTop_of_nhdsGT {M : ℝ} (hM : 0 < M) {F G P g : ℝ → ℝ}
    (hev : ∀ᶠ ρ in atTop, F ρ = G (M / ρ))
    (h : (fun u => G u - P u) =o[𝓝[>] 0] g) :
    (fun ρ => F ρ - P (M / ρ)) =o[atTop] (fun ρ => g (M / ρ)) :=
  (h.comp_tendsto (tendsto_mass_div_atTop M hM)).congr'
    (hev.mono fun ρ hρ => by simp [hρ]) EventuallyEq.rfl

theorem eventually_isotropicLapse_eq (M : ℝ) (hM : 0 < M) :
    ∀ᶠ ρ in atTop, isotropicLapse M ρ = ppnLapse (M / ρ) := by
  filter_upwards [eventually_gt_atTop 0] with ρ hρ
  exact isotropicLapse_eq_ppnLapse M ρ hρ.ne' (by linarith)

theorem eventually_isotropicConformalFactor_eq (M : ℝ) :
    ∀ᶠ ρ in atTop, isotropicConformalFactor M ρ = ppnSpatial (M / ρ) := by
  filter_upwards [eventually_gt_atTop 0] with ρ hρ
  exact isotropicConformalFactor_eq_ppnSpatial M ρ hρ.ne'

theorem isotropic_ppn_newton_iff (M : ℝ) (hM : 0 < M) (c : ℝ) :
    (fun ρ => isotropicLapse M ρ - (1 - c * (M / ρ))) =o[atTop] (fun ρ => M / ρ) ↔
      c = 2 := by
  have h1 : (fun ρ => isotropicLapse M ρ - (1 - 2 * (M / ρ))) =o[atTop] (fun ρ => M / ρ) :=
    isLittleO_atTop_of_nhdsGT hM (eventually_isotropicLapse_eq M hM)
      (P := fun u => 1 - 2 * u) (g := fun u => u) ((ppn_newton_iff 2).mpr rfl)
  constructor
  · intro h
    have := coeff_eq_of_isLittleO (f := fun ρ => isotropicLapse M ρ - 1) (a := -c) (b := -2)
      (by simpa using frequently_mass_div_pow_ne_zero M hM 1)
      (h.congr_left fun _ => by ring) (h1.congr_left fun _ => by ring)
    linarith
  · rintro rfl
    exact h1

theorem isotropic_ppn_beta_iff (M : ℝ) (hM : 0 < M) (β : ℝ) :
    (fun ρ => isotropicLapse M ρ - (1 - 2 * (M / ρ) + 2 * β * (M / ρ) ^ 2)) =o[atTop]
        (fun ρ => (M / ρ) ^ 2) ↔ β = 1 := by
  have h1 : (fun ρ => isotropicLapse M ρ - (1 - 2 * (M / ρ) + 2 * 1 * (M / ρ) ^ 2)) =o[atTop]
      (fun ρ => (M / ρ) ^ 2) :=
    isLittleO_atTop_of_nhdsGT hM (eventually_isotropicLapse_eq M hM)
      (P := fun u => 1 - 2 * u + 2 * 1 * u ^ 2) (g := fun u => u ^ 2) ((ppn_beta_iff 1).mpr rfl)
  constructor
  · intro h
    have := coeff_eq_of_isLittleO (f := fun ρ => isotropicLapse M ρ - (1 - 2 * (M / ρ)))
      (a := 2 * β) (b := 2 * 1) (frequently_mass_div_pow_ne_zero M hM 2)
      (h.congr_left fun _ => by ring) (h1.congr_left fun _ => by ring)
    linarith
  · rintro rfl
    exact h1

theorem isotropic_ppn_gamma_iff (M : ℝ) (hM : 0 < M) (γ : ℝ) :
    (fun ρ => isotropicConformalFactor M ρ - (1 + 2 * γ * (M / ρ))) =o[atTop]
        (fun ρ => M / ρ) ↔ γ = 1 := by
  have h1 : (fun ρ => isotropicConformalFactor M ρ - (1 + 2 * 1 * (M / ρ))) =o[atTop]
      (fun ρ => M / ρ) :=
    isLittleO_atTop_of_nhdsGT hM (eventually_isotropicConformalFactor_eq M)
      (P := fun u => 1 + 2 * 1 * u) (g := fun u => u) ((ppn_gamma_iff 1).mpr rfl)
  constructor
  · intro h
    have := coeff_eq_of_isLittleO (f := fun ρ => isotropicConformalFactor M ρ - 1)
      (a := 2 * γ) (b := 2 * 1) (by simpa using frequently_mass_div_pow_ne_zero M hM 1)
      (h.congr_left fun _ => by ring) (h1.congr_left fun _ => by ring)
    linarith
  · rintro rfl
    exact h1

theorem eventually_isotropic_grr_eq (M : ℝ) (hM : 0 < M) :
    ∀ᶠ ρ in atTop, deriv (isotropicRadius M) ρ ^ 2 / isotropicLapse M ρ =
      isotropicConformalFactor M ρ := by
  filter_upwards [eventually_gt_atTop (M / 2)] with ρ hρ
  obtain ⟨h1, h2⟩ := isotropic_spatial_conformal_exterior M ρ hM hρ
  rw [h1, h2]

theorem isotropic_ppn_gamma_iff_grr (M : ℝ) (hM : 0 < M) (γ : ℝ) :
    (fun ρ => deriv (isotropicRadius M) ρ ^ 2 / isotropicLapse M ρ - (1 + 2 * γ * (M / ρ)))
        =o[atTop] (fun ρ => M / ρ) ↔ γ = 1 := by
  rw [← isotropic_ppn_gamma_iff M hM γ]
  refine isLittleO_congr ?_ EventuallyEq.rfl
  filter_upwards [eventually_isotropic_grr_eq M hM] with ρ hρ
  rw [hρ]

theorem isotropic_grr_without_lapse_gamma_iff (M : ℝ) (hM : 0 < M) (γ : ℝ) :
    (fun ρ => deriv (isotropicRadius M) ρ ^ 2 - (1 + 2 * γ * (M / ρ)))
        =o[atTop] (fun ρ => M / ρ) ↔ γ = 0 := by
  have hev : ∀ᶠ ρ in atTop, deriv (isotropicRadius M) ρ ^ 2 = (1 - (M / ρ) ^ 2 / 4) ^ 2 := by
    filter_upwards [eventually_gt_atTop 0] with ρ hρ
    rw [deriv_isotropicRadius M ρ hρ.ne']
    unfold isotropicRadiusDeriv
    field_simp
    ring
  have h0u : (fun u : ℝ => (1 - u ^ 2 / 4) ^ 2 - (1 + 2 * 0 * u)) =o[𝓝[>] 0] (fun u => u) := by
    have h : (fun u : ℝ => (1 - u ^ 2 / 4) ^ 2 - (1 + 2 * 0 * u)) =o[𝓝 0] (fun u => u ^ 1) := by
      apply isLittleO_of_eventuallyEq_pow_mul (k := 2) (by norm_num)
        (p := fun u => -1 / 2 + u ^ 2 / 16)
      · fun_prop
      · filter_upwards with u
        ring
    simpa using h.mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have h0 : (fun ρ => deriv (isotropicRadius M) ρ ^ 2 - (1 + 2 * 0 * (M / ρ)))
      =o[atTop] (fun ρ => M / ρ) :=
    isLittleO_atTop_of_nhdsGT hM hev (P := fun u => 1 + 2 * 0 * u) (g := fun u => u) h0u
  constructor
  · intro h
    have := coeff_eq_of_isLittleO (f := fun ρ => deriv (isotropicRadius M) ρ ^ 2 - 1)
      (a := 2 * γ) (b := 2 * 0) (by simpa using frequently_mass_div_pow_ne_zero M hM 1)
      (h.congr_left fun _ => by ring) (h0.congr_left fun _ => by ring)
    linarith
  · rintro rfl
    exact h0

theorem hasDerivAt_schwarzschildLapse (M r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (schwarzschildLapse M) (2 * M / r ^ 2) r := by
  have hfun : schwarzschildLapse M = fun x : ℝ => 1 - 2 * M * x⁻¹ := by
    funext x
    unfold schwarzschildLapse
    ring
  rw [hfun]
  have h := ((hasDerivAt_inv hr).const_mul (2 * M)).const_sub 1
  convert h using 1
  field_simp

def surfaceGravity (M : ℝ) : ℝ :=
  deriv (schwarzschildLapse M) (schwarzschildHorizonRadius M) / 2

theorem surfaceGravity_eq (M : ℝ) : surfaceGravity M = 1 / (4 * M) := by
  rcases eq_or_ne M 0 with rfl | hM
  · have hconst : schwarzschildLapse 0 = fun _ : ℝ => 1 := by
      funext r
      simp [schwarzschildLapse]
    simp [surfaceGravity, hconst]
  · have hr : schwarzschildHorizonRadius M ≠ 0 := by
      unfold schwarzschildHorizonRadius
      exact mul_ne_zero two_ne_zero hM
    unfold surfaceGravity
    rw [(hasDerivAt_schwarzschildLapse M _ hr).deriv]
    unfold schwarzschildHorizonRadius
    field_simp
    ring

theorem surfaceGravity_pos (M : ℝ) (hM : 0 < M) : 0 < surfaceGravity M := by
  rw [surfaceGravity_eq]
  positivity

def isotropicLapseN (M ρ : ℝ) : ℝ :=
  (1 - M / (2 * ρ)) / (1 + M / (2 * ρ))

theorem isotropicLapseN_sq (M ρ : ℝ) (hρ : ρ ≠ 0) (hplus : 2 * ρ + M ≠ 0) :
    isotropicLapseN M ρ ^ 2 = isotropicLapse M ρ := by
  rw [isotropic_lapse_eq M ρ hρ hplus]
  rfl

theorem isotropicLapseN_pos (M ρ : ℝ) (hM : 0 ≤ M) (hρ : M / 2 < ρ) :
    0 < isotropicLapseN M ρ := by
  have hρ0 : 0 < ρ := by linarith
  unfold isotropicLapseN
  have h1 : M / (2 * ρ) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have h2 : 0 ≤ M / (2 * ρ) := by positivity
  apply div_pos <;> linarith

theorem hasDerivAt_isotropicLapseN (M ρ : ℝ) (hρ : ρ ≠ 0) (hplus : 2 * ρ + M ≠ 0) :
    HasDerivAt (isotropicLapseN M) (4 * M / (2 * ρ + M) ^ 2) ρ := by
  have hev : (fun x : ℝ => (2 * x - M) / (2 * x + M)) =ᶠ[𝓝 ρ] isotropicLapseN M := by
    filter_upwards [isOpen_ne.mem_nhds hρ] with x hx
    unfold isotropicLapseN
    have e1 : 1 - M / (2 * x) = (2 * x - M) / (2 * x) := by field_simp
    have e2 : 1 + M / (2 * x) = (2 * x + M) / (2 * x) := by field_simp
    rw [e1, e2, div_div_div_cancel_right₀ (by positivity)]
  have hnum : HasDerivAt (fun x : ℝ => 2 * x - M) 2 ρ := by
    simpa using ((hasDerivAt_id' (x := ρ)).const_mul 2).sub_const M
  have hden : HasDerivAt (fun x : ℝ => 2 * x + M) 2 ρ := by
    simpa using ((hasDerivAt_id' (x := ρ)).const_mul 2).add_const M
  have hq := hnum.div hden hplus
  refine (hq.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  field_simp
  ring

theorem isotropic_surfaceGravity_eq (M : ℝ) (hM : M ≠ 0) :
    deriv (isotropicLapseN M) (M / 2) / Real.sqrt (isotropicConformalFactor M (M / 2)) =
      surfaceGravity M := by
  have hρ : M / 2 ≠ 0 := by positivity
  have hplus : 2 * (M / 2) + M ≠ 0 := by
    intro h
    apply hM
    linarith
  rw [(hasDerivAt_isotropicLapseN M (M / 2) hρ hplus).deriv, surfaceGravity_eq]
  have hcf : isotropicConformalFactor M (M / 2) = 4 ^ 2 := by
    unfold isotropicConformalFactor
    rw [isotropicRadius_at_isotropicHorizon M hM]
    unfold schwarzschildHorizonRadius
    field_simp
    norm_num
  rw [hcf, Real.sqrt_sq (by norm_num)]
  field_simp
  ring

theorem schwarzschild_normal_lapse_gradient (M r : ℝ) (hM : 0 < M) (hr : 2 * M < r) :
    Real.sqrt (schwarzschildLapse M r) *
        deriv (fun x => Real.sqrt (schwarzschildLapse M x)) r =
      deriv (schwarzschildLapse M) r / 2 := by
  have hr0 : r ≠ 0 := by
    intro h
    rw [h] at hr
    linarith
  have hfpos : 0 < schwarzschildLapse M r := by
    unfold schwarzschildLapse
    have hr0' : 0 < r := by linarith
    have : 2 * M / r < 1 := by
      rw [div_lt_one hr0']
      exact hr
    linarith
  have hf := hasDerivAt_schwarzschildLapse M r hr0
  rw [(hf.sqrt hfpos.ne').deriv, hf.deriv]
  have hs : 0 < Real.sqrt (schwarzschildLapse M r) := Real.sqrt_pos.mpr hfpos
  field_simp

theorem tendsto_schwarzschild_normal_lapse_gradient (M : ℝ) (hM : 0 < M) :
    Tendsto (fun r => Real.sqrt (schwarzschildLapse M r) *
        deriv (fun x => Real.sqrt (schwarzschildLapse M x)) r)
      (𝓝[>] (schwarzschildHorizonRadius M)) (𝓝 (surfaceGravity M)) := by
  have hev : (fun r => M / r ^ 2) =ᶠ[𝓝[>] (schwarzschildHorizonRadius M)]
      (fun r => Real.sqrt (schwarzschildLapse M r) *
        deriv (fun x => Real.sqrt (schwarzschildLapse M x)) r) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp only [Set.mem_Ioi, schwarzschildHorizonRadius] at hr
    have hr0 : r ≠ 0 := by
      intro h
      rw [h] at hr
      linarith
    rw [schwarzschild_normal_lapse_gradient M r hM hr,
      (hasDerivAt_schwarzschildLapse M r hr0).deriv]
    field_simp
  have hcont : ContinuousAt (fun r : ℝ => M / r ^ 2) (schwarzschildHorizonRadius M) := by
    have : schwarzschildHorizonRadius M ^ 2 ≠ 0 := by
      unfold schwarzschildHorizonRadius
      positivity
    fun_prop (disch := exact this)
  have hval : M / schwarzschildHorizonRadius M ^ 2 = surfaceGravity M := by
    rw [surfaceGravity_eq]
    unfold schwarzschildHorizonRadius
    field_simp
    ring
  rw [← hval]
  exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev

def hawkingTemperature (M : ℝ) : ℝ :=
  surfaceGravity M / (2 * Real.pi)

theorem hawkingTemperature_eq (M : ℝ) : hawkingTemperature M = 1 / (8 * Real.pi * M) := by
  unfold hawkingTemperature
  rw [surfaceGravity_eq]
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  · field_simp
    ring

def horizonArea (M : ℝ) : ℝ :=
  4 * Real.pi * schwarzschildHorizonRadius M ^ 2

theorem hasDerivAt_horizonArea (M : ℝ) : HasDerivAt horizonArea (32 * Real.pi * M) M := by
  have hfun : horizonArea = fun x : ℝ => 16 * Real.pi * x ^ 2 := by
    funext x
    unfold horizonArea schwarzschildHorizonRadius
    ring
  rw [hfun]
  have h := (hasDerivAt_pow 2 M).const_mul (16 * Real.pi)
  convert h using 1
  ring

theorem first_law (M : ℝ) (hM : M ≠ 0) :
    surfaceGravity M / (8 * Real.pi) * deriv horizonArea M = 1 := by
  rw [(hasDerivAt_horizonArea M).deriv, surfaceGravity_eq]
  field_simp
  ring

theorem first_law_fails_at_zero_mass :
    ¬ (surfaceGravity 0 / (8 * Real.pi) * deriv horizonArea 0 = 1) := by
  rw [(hasDerivAt_horizonArea 0).deriv]
  simp

def bekensteinHawkingEntropy (M : ℝ) : ℝ :=
  horizonArea M / 4

theorem first_law_entropy (M : ℝ) (hM : M ≠ 0) :
    hawkingTemperature M * deriv bekensteinHawkingEntropy M = 1 := by
  have hS : HasDerivAt bekensteinHawkingEntropy (32 * Real.pi * M / 4) M := by
    have := (hasDerivAt_horizonArea M).div_const 4
    exact this
  rw [hS.deriv, hawkingTemperature_eq]
  field_simp
  ring

theorem first_law_entropy_fails_at_zero_mass :
    ¬ (hawkingTemperature 0 * deriv bekensteinHawkingEntropy 0 = 1) := by
  rw [hawkingTemperature_eq]
  simp

theorem smarr_relation (M : ℝ) : surfaceGravity M * horizonArea M / (4 * Real.pi) = M := by
  rw [surfaceGravity_eq]
  unfold horizonArea schwarzschildHorizonRadius
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  · field_simp
    ring

theorem smarr_relation_thermo (M : ℝ) :
    2 * hawkingTemperature M * bekensteinHawkingEntropy M = M := by
  rw [hawkingTemperature_eq]
  unfold bekensteinHawkingEntropy horizonArea schwarzschildHorizonRadius
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  · field_simp
    ring

example : isotropicRadius 1 1 = 9 / 4 ∧ isotropicLapse 1 1 = 1 / 9 ∧
    isotropicConformalFactor 1 1 = 81 / 16 := by
  unfold isotropicLapse isotropicConformalFactor schwarzschildLapse isotropicRadius
  norm_num

example : deriv (isotropicRadius 1) 1 ^ 2 / isotropicLapse 1 1 = 81 / 16 := by
  rw [(isotropic_spatial_conformal 1 1 one_ne_zero (by norm_num) (by norm_num)).1]
  norm_num

example : (9 / 4 : ℝ) - 1 + Real.sqrt ((9 / 4) ^ 2 - 2 * 1 * (9 / 4)) = 2 * 1 := by
  have h : ((9 / 4 : ℝ) ^ 2 - 2 * 1 * (9 / 4)) = (3 / 4) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]
  norm_num

example : ppnLapse 1 ≠ 1 - 2 * 1 + 2 * 1 ^ 2 := by
  unfold ppnLapse
  norm_num

example : ¬ (fun u => ppnLapse u - (1 - 2 * u + 2 * 2 * u ^ 2)) =o[𝓝[>] 0] (fun u => u ^ 2) := by
  rw [ppn_beta_iff]
  norm_num

example : (fun ρ => deriv (isotropicRadius 1) ρ ^ 2 / isotropicLapse 1 ρ - (1 + 2 * 1 * (1 / ρ)))
    =o[atTop] (fun ρ => 1 / ρ) :=
  (isotropic_ppn_gamma_iff_grr 1 one_pos 1).mpr rfl

example : ¬ (fun ρ => deriv (isotropicRadius 1) ρ ^ 2 - (1 + 2 * 1 * (1 / ρ)))
    =o[atTop] (fun ρ => 1 / ρ) := by
  rw [isotropic_grr_without_lapse_gamma_iff 1 one_pos]
  norm_num

example : surfaceGravity 1 = 1 / 4 ∧ hawkingTemperature 1 = 1 / (8 * Real.pi) := by
  rw [surfaceGravity_eq, hawkingTemperature_eq]
  norm_num

assert_pure_kernel hasDerivAt_isotropicRadius
assert_pure_kernel isotropicRadius_sub_horizon
assert_pure_kernel isotropicRadius_at_isotropicHorizon
assert_pure_kernel isotropicRadius_inversion
assert_pure_kernel isotropicRadius_strictMonoOn
assert_pure_kernel isotropicRadius_bijOn_exterior
assert_pure_kernel isotropic_lapse_eq
assert_pure_kernel isotropicLapse_at_isotropicHorizon
assert_pure_kernel isotropic_spatial_conformal
assert_pure_kernel isotropic_spatial_conformal_exterior
assert_pure_kernel isotropic_spatial_conformal_fails_at_isotropic_horizon
assert_pure_kernel schwarzschild_coords_not_isotropic
assert_pure_kernel isotropicLapse_eq_ppnLapse
assert_pure_kernel isotropicConformalFactor_eq_ppnSpatial
assert_pure_kernel ppn_gtt_expansion
assert_pure_kernel ppn_gij_expansion
assert_pure_kernel ppn_gtt_remainder_bounds
assert_pure_kernel ppn_gij_remainder_bounds
assert_pure_kernel isLittleO_of_eventuallyEq_pow_mul
assert_pure_kernel coeff_eq_of_isLittleO
assert_pure_kernel ppn_beta_eq_one
assert_pure_kernel ppn_gamma_eq_one
assert_pure_kernel ppn_newton_expansion
assert_pure_kernel ppn_newton_iff
assert_pure_kernel ppn_beta_iff
assert_pure_kernel ppn_gamma_iff
assert_pure_kernel ppn_coefficients_unique
assert_pure_kernel brans_dicke_omega_zero_excluded
assert_pure_kernel tendsto_mass_div_atTop
assert_pure_kernel isLittleO_atTop_of_nhdsGT
assert_pure_kernel isotropic_ppn_newton_iff
assert_pure_kernel isotropic_ppn_beta_iff
assert_pure_kernel isotropic_ppn_gamma_iff
assert_pure_kernel eventually_isotropic_grr_eq
assert_pure_kernel isotropic_ppn_gamma_iff_grr
assert_pure_kernel isotropic_grr_without_lapse_gamma_iff
assert_pure_kernel hasDerivAt_schwarzschildLapse
assert_pure_kernel surfaceGravity_eq
assert_pure_kernel surfaceGravity_pos
assert_pure_kernel isotropicLapseN_sq
assert_pure_kernel isotropicLapseN_pos
assert_pure_kernel hasDerivAt_isotropicLapseN
assert_pure_kernel isotropic_surfaceGravity_eq
assert_pure_kernel schwarzschild_normal_lapse_gradient
assert_pure_kernel tendsto_schwarzschild_normal_lapse_gradient
assert_pure_kernel hawkingTemperature_eq
assert_pure_kernel hasDerivAt_horizonArea
assert_pure_kernel first_law
assert_pure_kernel first_law_fails_at_zero_mass
assert_pure_kernel first_law_entropy
assert_pure_kernel first_law_entropy_fails_at_zero_mass
assert_pure_kernel smarr_relation
assert_pure_kernel smarr_relation_thermo

end

end PhysProof.Physics.Gravity.SchwarzschildPPN
