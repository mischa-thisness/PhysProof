import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import PhysProof.Physics.Gravity.PhotonSphere
import PhysProof.Validation.CosmologyGravity.BlackHoleShadowTest
import PhysProof.Util.AssertPureKernel

/-! Kerr Pole On Shadow — Establishes that for an observer on the spin axis of a Kerr black hole (M = 1), takes Bardeen's spherical-photon-orbit constants ξ(r), η(r) as cited. -/

set_option linter.style.longLine false

namespace PhysProof.KerrPoleOnShadow

open PhysProof

noncomputable section

def photonXi (a r : ℝ) : ℝ :=
  (r ^ 2 * (3 - r) - a ^ 2 * (r + 1)) / (a * (r - 1))

def photonEta (a r : ℝ) : ℝ :=
  r ^ 3 * (4 * a ^ 2 - r * (r - 3) ^ 2) / (a ^ 2 * (r - 1) ^ 2)

def radialPotential (a ξ η r : ℝ) : ℝ :=
  (r ^ 2 + a ^ 2 - a * ξ) ^ 2 - (r ^ 2 - 2 * r + a ^ 2) * (η + (ξ - a) ^ 2)

def poleOnSpinSq (r : ℝ) : ℝ :=
  r ^ 2 * (3 - r) / (r + 1)

def poleOnRadiusSq (r : ℝ) : ℝ :=
  8 * r ^ 3 / (r ^ 2 - 1)

def poleOnRadius (r : ℝ) : ℝ :=
  Real.sqrt (poleOnRadiusSq r)

theorem photonOrbit_double_root (a r : ℝ) (ha : a ≠ 0) (hr : r ≠ 1) :
    radialPotential a (photonXi a r) (photonEta a r) r = 0 ∧
      HasDerivAt (fun s => radialPotential a (photonXi a r) (photonEta a r) s) 0 r := by
  have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  set X := photonXi a r with hX
  set Y := photonEta a r with hY
  have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have hq := (hp.add_const (a ^ 2 - a * X)).pow 2
  have hΔ := ((hp.sub ((hasDerivAt_id r).const_mul 2)).add_const (a ^ 2)).mul_const
    (Y + (X - a) ^ 2)
  have hd := hq.sub hΔ
  have hval : radialPotential a X Y r = 0 := by
    simp only [radialPotential, hX, hY, photonXi, photonEta]
    field_simp
    ring
  have key : 2 * (r ^ 2 + a ^ 2 - a * X) * (2 * r) - (2 * r - 2) * (Y + (X - a) ^ 2) = 0 := by
    simp only [hX, hY, photonXi, photonEta]
    field_simp
    ring
  refine ⟨hval, ?_⟩
  convert hd using 1
  · funext s
    simp only [radialPotential, Pi.pow_apply, Pi.sub_apply, id]
    ring
  · norm_num
    linear_combination (-1 : ℝ) * key

theorem photonXi_eq_zero_iff (a r : ℝ) (ha : a ≠ 0) (hr : r ≠ 1) :
    photonXi a r = 0 ↔ a ^ 2 = poleOnSpinSq r := by
  have hden : a * (r - 1) ≠ 0 := mul_ne_zero ha (sub_ne_zero.mpr hr)
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  unfold photonXi poleOnSpinSq
  rw [div_eq_zero_iff, or_iff_left hden]
  by_cases hr1 : r + 1 = 0
  · have hrm : r = -1 := by linarith
    subst hrm
    norm_num [ha]
  · rw [eq_div_iff hr1]
    constructor <;> intro h <;> linarith

theorem photonEta_add_sq_of_poleOn (a r : ℝ) (ha : a ≠ 0) (hr : r ≠ 1)
    (hξ : photonXi a r = 0) : photonEta a r + a ^ 2 = poleOnRadiusSq r := by
  have h := (photonXi_eq_zero_iff a r ha hr).mp hξ
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have hr1 : r + 1 ≠ 0 := by
    intro h1
    apply ha2
    rw [h, poleOnSpinSq, h1, div_zero]
  have hr0 : r ≠ 0 := by
    intro h0
    apply ha2
    rw [h, poleOnSpinSq, h0]
    ring
  have hr3 : 3 - r ≠ 0 := by
    intro h3
    apply ha2
    rw [h, poleOnSpinSq, h3]
    ring
  have hrm : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  have hsq : r ^ 2 - 1 ≠ 0 := by
    have : r ^ 2 - 1 = (r - 1) * (r + 1) := by ring
    rw [this]
    exact mul_ne_zero hrm hr1
  unfold photonEta poleOnRadiusSq
  rw [h]
  unfold poleOnSpinSq
  field_simp
  ring

theorem hasDerivAt_poleOnSpinSq (r : ℝ) (hr : r + 1 ≠ 0) :
    HasDerivAt poleOnSpinSq (-2 * r * (r ^ 2 - 3) / (r + 1) ^ 2) r := by
  have hn : HasDerivAt (fun s : ℝ => s ^ 2 * (3 - s)) (2 * r * (3 - r) + r ^ 2 * (0 - 1)) r := by
    have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    exact hp.mul ((hasDerivAt_const r (3 : ℝ)).sub (hasDerivAt_id r))
  have hd : HasDerivAt (fun s : ℝ => s + 1) 1 r := (hasDerivAt_id r).add_const 1
  change HasDerivAt (fun s : ℝ => s ^ 2 * (3 - s) / (s + 1)) _ r
  convert hn.fun_div hd hr using 1
  congr 1
  ring

theorem hasDerivAt_poleOnRadiusSq (r : ℝ) (hr : r ^ 2 - 1 ≠ 0) :
    HasDerivAt poleOnRadiusSq (8 * r ^ 2 * (r ^ 2 - 3) / (r ^ 2 - 1) ^ 2) r := by
  have hn : HasDerivAt (fun s : ℝ => 8 * s ^ 3) (8 * (3 * r ^ 2)) r := by
    have hp : HasDerivAt (fun s : ℝ => s ^ 3) (3 * r ^ 2) r := by
      simpa using hasDerivAt_pow 3 r
    exact hp.const_mul 8
  have hd : HasDerivAt (fun s : ℝ => s ^ 2 - 1) (2 * r) r := by
    have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    exact hp.sub_const 1
  change HasDerivAt (fun s : ℝ => 8 * s ^ 3 / (s ^ 2 - 1)) _ r
  convert hn.fun_div hd hr using 1
  congr 1
  ring

theorem poleOnSpinSq_strictAntiOn : StrictAntiOn poleOnSpinSq (Set.Ici (Real.sqrt 3)) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · intro x hx
    have hx1 : x + 1 ≠ 0 := by
      have : Real.sqrt 3 ≤ x := hx
      linarith
    exact (hasDerivAt_poleOnSpinSq x hx1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx' : Real.sqrt 3 < x := hx
    have hx1 : x + 1 ≠ 0 := by linarith
    rw [(hasDerivAt_poleOnSpinSq x hx1).deriv]
    have hsq : 3 < x ^ 2 := by nlinarith
    apply div_neg_of_neg_of_pos
    · nlinarith
    · positivity

theorem poleOnRadiusSq_strictMonoOn : StrictMonoOn poleOnRadiusSq (Set.Ici (Real.sqrt 3)) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · intro x hx
    have hx' : Real.sqrt 3 ≤ x := hx
    have hx1 : x ^ 2 - 1 ≠ 0 := by nlinarith
    exact (hasDerivAt_poleOnRadiusSq x hx1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx' : Real.sqrt 3 < x := hx
    have hsq : 3 < x ^ 2 := by nlinarith
    have hx1 : x ^ 2 - 1 ≠ 0 := by nlinarith
    rw [(hasDerivAt_poleOnRadiusSq x hx1).deriv]
    apply div_pos
    · have : 0 < x ^ 2 := by positivity
      nlinarith
    · have : x ^ 2 - 1 ≠ 0 := hx1
      positivity

theorem poleOn_orbit_mem_Icc {a r : ℝ} (ha : a ^ 2 ≤ 1) (hr : 1 < r)
    (h : a ^ 2 = poleOnSpinSq r) : r ∈ Set.Icc (1 + Real.sqrt 2) 3 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hr1 : 0 < r + 1 := by linarith
  have hpoly : a ^ 2 * (r + 1) = r ^ 2 * (3 - r) := by
    rw [h, poleOnSpinSq, div_mul_cancel₀ _ hr1.ne']
  have ha0 : 0 ≤ a ^ 2 := sq_nonneg a
  constructor
  · by_contra hlt
    rw [not_le] at hlt
    have hpos : 0 < r - 1 := by linarith
    have hsq : (r - 1) ^ 2 < 2 := by nlinarith
    have hcub : r + 1 < r ^ 2 * (3 - r) := by nlinarith
    nlinarith
  · by_contra hgt
    rw [not_le] at hgt
    have : r ^ 2 * (3 - r) < 0 := by
      have : 0 < r ^ 2 := by positivity
      nlinarith
    nlinarith

theorem poleOn_endpoints :
    poleOnSpinSq 3 = 0 ∧
      poleOnRadiusSq 3 = (Physics.Gravity.PhotonSphere.criticalImpactParameter 1) ^ 2 ∧
      poleOnRadius 3 = Real.sqrt 27 ∧
      poleOnSpinSq (1 + Real.sqrt 2) = 1 ∧
      poleOnRadius (1 + Real.sqrt 2) = 2 * (1 + Real.sqrt 2) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hR3 : poleOnRadiusSq 3 = 27 := by norm_num [poleOnRadiusSq]
  refine ⟨by norm_num [poleOnSpinSq], ?_, ?_, ?_, ?_⟩
  · rw [Physics.Gravity.PhotonSphere.criticalImpactParameter_sq_eq 1 one_ne_zero,
      Physics.Gravity.PhotonSphere.criticalImpactParameterSq_eq 1 one_ne_zero, hR3]
    ring
  · rw [poleOnRadius, hR3]
  · unfold poleOnSpinSq
    rw [div_eq_one_iff_eq (by linarith)]
    linear_combination (-Real.sqrt 2) * h2
  · have hR : poleOnRadiusSq (1 + Real.sqrt 2) = (2 * (1 + Real.sqrt 2)) ^ 2 := by
      unfold poleOnRadiusSq
      have hne : (1 + Real.sqrt 2) ^ 2 - 1 ≠ 0 := by nlinarith
      rw [div_eq_iff hne]
      linear_combination (-4 * (1 + Real.sqrt 2) ^ 2) * h2
    rw [poleOnRadius, hR, Real.sqrt_sq (by linarith)]

theorem poleOn_existsUnique {a : ℝ} (ha : a ^ 2 ≤ 1) :
    ∃! r : ℝ, 1 < r ∧ a ^ 2 = poleOnSpinSq r := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h03 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hs3 : Real.sqrt 3 ≤ 1 + Real.sqrt 2 := by nlinarith
  have hle : 1 + Real.sqrt 2 ≤ 3 := by nlinarith
  have hcont : ContinuousOn poleOnSpinSq (Set.Icc (1 + Real.sqrt 2) 3) := fun x hx =>
    (hasDerivAt_poleOnSpinSq x (by linarith [hx.1])).continuousAt.continuousWithinAt
  have hE := poleOn_endpoints
  obtain ⟨r, hrI, hr⟩ := intermediate_value_Icc' hle hcont
    (⟨by rw [hE.1]; exact sq_nonneg a, by rw [hE.2.2.2.1]; exact ha⟩ :
      a ^ 2 ∈ Set.Icc (poleOnSpinSq 3) (poleOnSpinSq (1 + Real.sqrt 2)))
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨r, ⟨by linarith [hrI.1], hr.symm⟩, ?_⟩
  rintro r' ⟨hr'1, hr'⟩
  have hI' := poleOn_orbit_mem_Icc ha hr'1 hr'
  have hm' : r' ∈ Set.Ici (Real.sqrt 3) := le_trans hs3 hI'.1
  have hm : r ∈ Set.Ici (Real.sqrt 3) := le_trans hs3 hrI.1
  exact poleOnSpinSq_strictAntiOn.injOn hm' hm (by rw [← hr', hr])

theorem poleOnRadius_mem_Icc {a r : ℝ} (ha : a ^ 2 ≤ 1) (hr : 1 < r)
    (h : a ^ 2 = poleOnSpinSq r) :
    poleOnRadius r ∈ Set.Icc (2 * (1 + Real.sqrt 2)) (Real.sqrt 27) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h03 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hs3 : Real.sqrt 3 ≤ 1 + Real.sqrt 2 := by nlinarith
  have hle : 1 + Real.sqrt 2 ≤ 3 := by nlinarith
  obtain ⟨hlo, hhi⟩ := poleOn_orbit_mem_Icc ha hr h
  have mono := poleOnRadiusSq_strictMonoOn.monotoneOn
  have hE := poleOn_endpoints
  have hA : 1 + Real.sqrt 2 ∈ Set.Ici (Real.sqrt 3) := hs3
  have hB : r ∈ Set.Ici (Real.sqrt 3) := le_trans hs3 hlo
  have hC : (3 : ℝ) ∈ Set.Ici (Real.sqrt 3) := le_trans hs3 hle
  constructor
  · rw [← hE.2.2.2.2]
    exact Real.sqrt_le_sqrt (mono hA hB hlo)
  · rw [← hE.2.2.1]
    exact Real.sqrt_le_sqrt (mono hB hC hhi)

theorem poleOnRadius_lt_iff_spinSq_lt {r r' : ℝ} (hr : Real.sqrt 3 ≤ r)
    (hr' : Real.sqrt 3 ≤ r') :
    poleOnRadius r < poleOnRadius r' ↔ poleOnSpinSq r' < poleOnSpinSq r := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h03 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hnn : 0 ≤ poleOnRadiusSq r := by
    unfold poleOnRadiusSq
    have : 0 < r ^ 2 - 1 := by nlinarith
    have : 0 ≤ r := le_trans h03 hr
    positivity
  unfold poleOnRadius
  rw [Real.sqrt_lt_sqrt_iff hnn,
    poleOnRadiusSq_strictMonoOn.lt_iff_lt (Set.mem_Ici.mpr hr) (Set.mem_Ici.mpr hr'),
    poleOnSpinSq_strictAntiOn.lt_iff_gt (Set.mem_Ici.mpr hr') (Set.mem_Ici.mpr hr)]

theorem poleOn_band_iff_spin_le :
    ∃ aStar : ℝ, aStar ∈ Set.Ioo (235 / 1000 : ℝ) (236 / 1000) ∧
      ∀ a r : ℝ, a ^ 2 ≤ 1 → 1 < r → a ^ 2 = poleOnSpinSq r →
        (poleOnRadius r ∈ Set.Icc (518 / 100 : ℝ) (521 / 100) ↔ |a| ≤ aStar) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h03 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hs3 : Real.sqrt 3 ≤ 1 + Real.sqrt 2 := by nlinarith
  have hs32 : Real.sqrt 3 < 2 := by nlinarith
  have hR0 : poleOnRadiusSq (119 / 40) < (518 / 100) ^ 2 := by norm_num [poleOnRadiusSq]
  have hR1 : (518 / 100) ^ 2 < poleOnRadiusSq (59503 / 20000) := by
    norm_num [poleOnRadiusSq]
  have hf0 : poleOnSpinSq (119 / 40) < (236 / 1000) ^ 2 := by norm_num [poleOnSpinSq]
  have hf1 : (235 / 1000) ^ 2 < poleOnSpinSq (59503 / 20000) := by norm_num [poleOnSpinSq]
  have hcont : ContinuousOn poleOnRadiusSq (Set.Icc (119 / 40) (59503 / 20000)) :=
    fun x hx => (hasDerivAt_poleOnRadiusSq x (by nlinarith [hx.1])).continuousAt.continuousWithinAt
  obtain ⟨rs, hrsI, hrs⟩ := intermediate_value_Icc (by norm_num) hcont
    (⟨hR0.le, hR1.le⟩ : (518 / 100 : ℝ) ^ 2 ∈
      Set.Icc (poleOnRadiusSq (119 / 40)) (poleOnRadiusSq (59503 / 20000)))
  have hrs3 : rs ∈ Set.Ici (Real.sqrt 3) := by
    have := hrsI.1
    rw [Set.mem_Ici]
    linarith
  have hr0 : (119 / 40 : ℝ) ∈ Set.Ici (Real.sqrt 3) := by rw [Set.mem_Ici]; linarith
  have hr1 : (59503 / 20000 : ℝ) ∈ Set.Ici (Real.sqrt 3) := by rw [Set.mem_Ici]; linarith
  have anti := poleOnSpinSq_strictAntiOn.antitoneOn
  have hlo : poleOnSpinSq (59503 / 20000) ≤ poleOnSpinSq rs := anti hrs3 hr1 hrsI.2
  have hhi : poleOnSpinSq rs ≤ poleOnSpinSq (119 / 40) := anti hr0 hrs3 hrsI.1
  refine ⟨Real.sqrt (poleOnSpinSq rs), ⟨?_, ?_⟩, ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]
    linarith
  · rw [Real.sqrt_lt' (by norm_num)]
    linarith
  · intro a r ha hr h
    have hI := poleOn_orbit_mem_Icc ha hr h
    have hr3 : Real.sqrt 3 ≤ r := le_trans hs3 hI.1
    have h27 : Real.sqrt 27 ≤ 521 / 100 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have hup : poleOnRadius r ≤ 521 / 100 := (poleOnRadius_mem_Icc ha hr h).2.trans h27
    have e1 : poleOnRadius rs = 518 / 100 := by
      rw [poleOnRadius, hrs, Real.sqrt_sq (by norm_num)]
    rw [Set.mem_Icc, and_iff_left hup, ← e1, ← Real.sqrt_sq_eq_abs, h,
      Real.sqrt_le_sqrt_iff (by linarith), ← not_lt, poleOnRadius_lt_iff_spinSq_lt hr3 hrs3,
      not_lt]

theorem poleOn_diameter_mem_kerrSpinDiameterWindow :
    (96 / 10 : ℝ) < 2 * poleOnRadius (1 + Real.sqrt 2) ∧
      ∀ θ : ℝ, 0 ≤ θ → ∀ a r : ℝ, a ^ 2 ≤ 1 → 1 < r → a ^ 2 = poleOnSpinSq r →
        2 * poleOnRadius r * θ ∈ bhshad_w20_kerrSpinDiameterWindow θ := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs : (14 / 10 : ℝ) < Real.sqrt 2 := by nlinarith
  refine ⟨by rw [poleOn_endpoints.2.2.2.2]; linarith, ?_⟩
  intro θ hθ a r ha hr h
  obtain ⟨hlo, hhi⟩ := poleOnRadius_mem_Icc ha hr h
  simp only [bhshad_w20_kerrSpinDiameterWindow, bhshad_w7_kerrRingPrediction,
    bhshad_w7_shadowDiameterCoeff, bhshad_w7_bardeenCriticalImpact, Set.mem_Icc]
  constructor
  · nlinarith
  · nlinarith

theorem extremal_poleOn_radius_outside_registered_band :
    poleOnRadius (1 + Real.sqrt 2) ∉
        TestablePrediction.theoreticalBound (alpha := KerrShadowCoefficientTest) ∧
      poleOnRadius (1 + Real.sqrt 2) < 5 ∧
      36 / 100 < Real.sqrt 27 - poleOnRadius (1 + Real.sqrt 2) ∧
      poleOnRadius (1 + Real.sqrt 2) < 93 / 100 * Real.sqrt 27 := by
  have hs : Real.sqrt 2 < 141422 / 100000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h27 : (5196 / 1000 : ℝ) < Real.sqrt 27 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  rw [poleOn_endpoints.2.2.2.2]
  refine ⟨fun hmem => ?_, by linarith, by linarith, by linarith⟩
  change 2 * (1 + Real.sqrt 2) ∈ Set.Icc (518 / 100 : ℝ) (521 / 100) at hmem
  linarith [hmem.1]

theorem m87_extremal_poleOn_diameter_below_prose_range :
    2 * poleOnRadius (1 + Real.sqrt 2) * (m87_theta_g : ℝ) ∈
        Set.Ioo (3669 / 100 : ℝ) (367 / 10) ∧
      2 * poleOnRadius (1 + Real.sqrt 2) * (m87_theta_g : ℝ) < 37 := by
  have hlo : (1414 / 1000 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hhi : Real.sqrt 2 < 14144 / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  rw [poleOn_endpoints.2.2.2.2]
  simp only [m87_theta_g, Set.mem_Ioo]
  push_cast
  refine ⟨⟨by linarith, by linarith⟩, by linarith⟩

example : photonXi 0 2 = 0 ∧ (0 : ℝ) ^ 2 ≠ poleOnSpinSq 2 ∧
    photonXi (1 / 2) 1 = 0 ∧ (1 / 2 : ℝ) ^ 2 ≠ poleOnSpinSq 1 := by
  norm_num [photonXi, poleOnSpinSq]

example : (5 / 12 : ℝ) = poleOnSpinSq (1 / 2) ∧ (1 / 2 : ℝ) ∉ Set.Icc (1 + Real.sqrt 2) 3 := by
  refine ⟨by norm_num [poleOnSpinSq], fun hm => ?_⟩
  linarith [hm.1, Real.sqrt_nonneg 2]

example : poleOnSpinSq 2 = 4 / 3 ∧ (2 : ℝ) ∉ Set.Icc (1 + Real.sqrt 2) 3 := by
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  refine ⟨by norm_num [poleOnSpinSq], fun hm => ?_⟩
  linarith [hm.1]

assert_pure_kernel photonOrbit_double_root
assert_pure_kernel photonXi_eq_zero_iff
assert_pure_kernel photonEta_add_sq_of_poleOn
assert_pure_kernel hasDerivAt_poleOnSpinSq
assert_pure_kernel hasDerivAt_poleOnRadiusSq
assert_pure_kernel poleOnSpinSq_strictAntiOn
assert_pure_kernel poleOnRadiusSq_strictMonoOn
assert_pure_kernel poleOn_orbit_mem_Icc
assert_pure_kernel poleOn_endpoints
assert_pure_kernel poleOn_existsUnique
assert_pure_kernel poleOnRadius_mem_Icc
assert_pure_kernel poleOnRadius_lt_iff_spinSq_lt
assert_pure_kernel poleOn_band_iff_spin_le
assert_pure_kernel poleOn_diameter_mem_kerrSpinDiameterWindow
assert_pure_kernel extremal_poleOn_radius_outside_registered_band
assert_pure_kernel m87_extremal_poleOn_diameter_below_prose_range

end

end PhysProof.KerrPoleOnShadow
