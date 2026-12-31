import PhysProof.Physics.Gravity.SchwarzschildVacuum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Interior Schwarzschild Star — Constant-density fluid solves 4D Einstein/TOV on 0<r<R, 0<θ<π & joins exterior Schwarzschild (Israel–Darmois; ∂_r g_rr jumps); 2GM/(Rc²)<8/9 (also isotropic Buchdahl); static spherical GR only. -/

noncomputable section

open Set Filter Topology Matrix
open scoped ContDiff

namespace PhysProof.Physics.Gravity.InteriorSchwarzschildStar

open PhysProof.CoordinateCurvature
open PhysProof.EinsteinFromClausius
open PhysProof.Physics.Gravity.SchwarzschildVacuum

section Definitions

def U_int (R : ℝ) : Set Coordinates :=
  {x | 0 < x 1 ∧ x 1 < R ∧ 0 < x 2 ∧ x 2 < Real.pi}

def starEnclosedMass (ρ₀ r : ℝ) : ℝ :=
  (4 / 3) * Real.pi * r ^ 3 * ρ₀

def starSchwarzschildRadius (G M c : ℝ) : ℝ :=
  2 * G * M / c ^ 2

def starCompactness (G M R c : ℝ) : ℝ :=
  2 * G * M / (R * c ^ 2)

def constantDensitySchwarzschildRadius (G ρ₀ R c : ℝ) : ℝ :=
  starSchwarzschildRadius G (starEnclosedMass ρ₀ R) c

def starRadicand (r_s R r : ℝ) : ℝ :=
  1 - r_s * r ^ 2 / R ^ 3

def starW (r_s R r : ℝ) : ℝ :=
  Real.sqrt (starRadicand r_s R r)

def starH (r_s R r : ℝ) : ℝ :=
  (3 * Real.sqrt (1 - r_s / R) - starW r_s R r) / 2

def interiorStarA (r_s R r : ℝ) : ℝ :=
  starH r_s R r ^ 2

def interiorStarB (r_s R r : ℝ) : ℝ :=
  (starRadicand r_s R r)⁻¹

def interiorStarMetric (r_s R : ℝ) (x : Coordinates) : Matrix (Fin 4) (Fin 4) ℝ :=
  staticSphericalMetric (interiorStarA r_s R) (interiorStarB r_s R) x

def sphericalStarMetric (ζ ψ : ℝ → ℝ) (x : Coordinates) : Matrix (Fin 4) (Fin 4) ℝ :=
  staticSphericalMetric (fun r => ζ r ^ 2) (fun r => (1 - r ^ 2 * ψ r)⁻¹) x

def starPiecewiseMetric (r_s R : ℝ) (x : Coordinates) : Matrix (Fin 4) (Fin 4) ℝ :=
  if x 1 ≤ R then interiorStarMetric r_s R x else schwarzschildMetric r_s x

def interiorPressureRatio (r_s R r : ℝ) : ℝ :=
  (starW r_s R r - Real.sqrt (1 - r_s / R)) /
    (3 * Real.sqrt (1 - r_s / R) - starW r_s R r)

def centralPressureRatio (u : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - u)) / (3 * Real.sqrt (1 - u) - 1)

def interiorStarPressure (G ρ₀ R c r : ℝ) : ℝ :=
  ρ₀ * c ^ 2 * interiorPressureRatio (constantDensitySchwarzschildRadius G ρ₀ R c) R r

def staticFluidVelocity (A : ℝ → ℝ) (x : Coordinates) : Coordinates :=
  Pi.single 0 ((Real.sqrt (A (x 1)))⁻¹)

def perfectFluidStressEnergy (g : Coordinates → Matrix (Fin 4) (Fin 4) ℝ)
    (u : Coordinates → Coordinates) (ε p : Coordinates → ℝ) (x : Coordinates) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  (ε x + p x) • vecMulVec (g x *ᵥ u x) (g x *ᵥ u x) + p x • g x

def interiorStarStressEnergy (G ρ₀ R c : ℝ) (x : Coordinates) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  perfectFluidStressEnergy
    (interiorStarMetric (constantDensitySchwarzschildRadius G ρ₀ R c) R)
    (staticFluidVelocity (interiorStarA (constantDensitySchwarzschildRadius G ρ₀ R c) R))
    (fun _ => ρ₀ * c ^ 2)
    (fun y => interiorStarPressure G ρ₀ R c (y 1))
    x

def tovRHS (G ρ₀ c r p : ℝ) : ℝ :=
  -((ρ₀ * c ^ 2 + p) *
      (G * starEnclosedMass ρ₀ r / c ^ 2 + 4 * Real.pi * G * r ^ 3 * p / c ^ 4)) /
    (r * (r - 2 * G * starEnclosedMass ρ₀ r / c ^ 2))

def sphericalHypersurfaceExtrinsic (A B : ℝ → ℝ) (R θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal
    ![-(deriv A R / (2 * Real.sqrt (B R))), 0,
      R / Real.sqrt (B R), R * Real.sin θ ^ 2 / Real.sqrt (B R)]

def buchdahlFlux (ψ ζ : ℝ → ℝ) (r : ℝ) : ℝ :=
  Real.sqrt (1 - r ^ 2 * ψ r) / r * deriv ζ r

def starWitnessPoint : Coordinates :=
  ![0, 1 / 2, Real.pi / 2, 0]

def exteriorWitnessPoint : Coordinates :=
  ![0, 2, Real.pi / 2, 0]

def boundaryWitnessPoint : Coordinates :=
  ![0, 1, Real.pi / 2, 0]

def tolmanIVZeta (r : ℝ) : ℝ :=
  (1 / 2) * Real.sqrt (1 + r ^ 2)

def tolmanIVPsi (r : ℝ) : ℝ :=
  (5 + r ^ 2) / (4 * (1 + 2 * r ^ 2))

def perturbedInteriorMetric (r_s R k : ℝ) (x : Coordinates) : Matrix (Fin 4) (Fin 4) ℝ :=
  staticSphericalMetric (interiorStarA r_s R) (fun r => k * interiorStarB r_s R r) x

end Definitions

section PrivateHelpers

private theorem one_sub_div_pos_of_lt {r_s R : ℝ} (hR : 0 < R) (hr_s : r_s < R) :
    0 < 1 - r_s / R := by
  have : r_s / R < 1 := (div_lt_one hR).mpr hr_s
  linarith

private theorem three_sqrt_gt_one_of_lt {r_s R : ℝ} (hr_s0 : 0 ≤ r_s)
    (hr_s : r_s < (8 / 9) * R) :
    0 < R ∧ 0 < 1 - r_s / R ∧ 1 < 3 * Real.sqrt (1 - r_s / R) := by
  have hR : 0 < R := by linarith
  have h1 : 1 / 9 < 1 - r_s / R := by
    have : r_s / R < 8 / 9 := (div_lt_iff₀ hR).mpr hr_s
    linarith
  have hsub : 0 < 1 - r_s / R := by linarith
  have hsq : 1 < (3 * Real.sqrt (1 - r_s / R)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hsub.le]
    linarith
  exact ⟨hR, hsub, by nlinarith [Real.sqrt_nonneg (1 - r_s / R)]⟩

private theorem starRadicand_pos_of_le {r_s R r : ℝ} (hr_s0 : 0 ≤ r_s) (hr_s : r_s < R)
    (hr0 : 0 ≤ r) (hrR : r ≤ R) : 0 < starRadicand r_s R r := by
  have hR : 0 < R := by linarith
  have hr2 : r ^ 2 ≤ R ^ 2 := by nlinarith
  have hmul : r_s * r ^ 2 ≤ r_s * R ^ 2 := mul_le_mul_of_nonneg_left hr2 hr_s0
  have hdiv : r_s * r ^ 2 / R ^ 3 ≤ r_s / R := by
    rw [div_le_div_iff₀ (pow_pos hR 3) hR]
    nlinarith
  have hlt : r_s / R < 1 := (div_lt_one hR).mpr hr_s
  unfold starRadicand
  linarith

private theorem starRadicand_le_one {r_s R r : ℝ} (hR : 0 < R) (hr_s0 : 0 ≤ r_s) :
    starRadicand r_s R r ≤ 1 := by
  unfold starRadicand
  have hnonneg : 0 ≤ r_s * r ^ 2 / R ^ 3 := by positivity
  linarith

private theorem starRadicand_ge_boundary {r_s R r : ℝ} (hR : 0 < R) (hr_s0 : 0 ≤ r_s)
    (hr0 : 0 ≤ r) (hrR : r ≤ R) : 1 - r_s / R ≤ starRadicand r_s R r := by
  have hr2 : r ^ 2 ≤ R ^ 2 := by nlinarith
  have hmul : r_s * r ^ 2 ≤ r_s * R ^ 2 := mul_le_mul_of_nonneg_left hr2 hr_s0
  have hdiv : r_s * r ^ 2 / R ^ 3 ≤ r_s / R := by
    rw [div_le_div_iff₀ (pow_pos hR 3) hR]
    nlinarith
  unfold starRadicand
  linarith

private theorem starW_pos_of_le {r_s R r : ℝ} (hr_s0 : 0 ≤ r_s) (hr_s : r_s < R)
    (hr0 : 0 ≤ r) (hrR : r ≤ R) : 0 < starW r_s R r :=
  Real.sqrt_pos.mpr (starRadicand_pos_of_le hr_s0 hr_s hr0 hrR)

private theorem starW_le_one {r_s R r : ℝ} (hR : 0 < R) (hr_s0 : 0 ≤ r_s) :
    starW r_s R r ≤ 1 := by
  unfold starW
  rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (starRadicand_le_one hR hr_s0)

private theorem starH_pos_of_le {r_s R r : ℝ} (hr_s0 : 0 ≤ r_s) (hr_s : r_s < (8 / 9) * R)
    (hr0 : 0 ≤ r) (hrR : r ≤ R) : 0 < starH r_s R r := by
  have hR : 0 < R := by linarith
  have hr_sR : r_s < R := by linarith
  have h3 := (three_sqrt_gt_one_of_lt hr_s0 hr_s).2.2
  have hrad := starRadicand_pos_of_le hr_s0 hr_sR hr0 hrR
  have hWsq : starW r_s R r ^ 2 = starRadicand r_s R r := Real.sq_sqrt hrad.le
  have hWle : starW r_s R r ≤ 1 := by
    have hle := starRadicand_le_one (r := r) hR hr_s0
    nlinarith [Real.sqrt_nonneg (starRadicand r_s R r)]
  unfold starH
  linarith

private theorem starRadicand_at_R {r_s R : ℝ} (hR : R ≠ 0) :
    starRadicand r_s R R = 1 - r_s / R := by
  unfold starRadicand
  field_simp [hR]

private theorem starRadicand_at_zero (r_s R : ℝ) : starRadicand r_s R 0 = 1 := by
  unfold starRadicand
  simp

private theorem starW_at_zero (r_s R : ℝ) : starW r_s R 0 = 1 := by
  unfold starW
  rw [starRadicand_at_zero, Real.sqrt_one]

private theorem starH_at_R {r_s R : ℝ} (hR : R ≠ 0) :
    starH r_s R R = starW r_s R R := by
  unfold starH starW
  rw [starRadicand_at_R hR]
  ring

private theorem hasDerivAt_starRadicand {r_s R : ℝ} (hR : R ≠ 0) (r : ℝ) :
    HasDerivAt (starRadicand r_s R) (-(2 * r_s * r / R ^ 3)) r := by
  unfold starRadicand
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have h2 := ((h1.const_mul r_s).div_const (R ^ 3)).const_sub 1
  refine h2.congr_deriv ?_
  field_simp [hR]

private theorem hasDerivAt_starW {r_s R r : ℝ} (hR : R ≠ 0)
    (hpos : 0 < starRadicand r_s R r) :
    0 < starW r_s R r ∧
    HasDerivAt (starW r_s R) (-(r_s * r / (R ^ 3 * starW r_s R r))) r := by
  have hW : 0 < starW r_s R r := Real.sqrt_pos.mpr hpos
  have h1 := (Real.hasDerivAt_sqrt hpos.ne').comp r (hasDerivAt_starRadicand hR r)
  refine ⟨hW, h1.congr_deriv ?_⟩
  unfold starW
  field_simp [hR, hW.ne']

private theorem hasDerivAt_starH {r_s R r : ℝ} (hR : R ≠ 0)
    (hpos : 0 < starRadicand r_s R r) :
    0 < starW r_s R r ∧
    HasDerivAt (starH r_s R) (r_s * r / (2 * R ^ 3 * starW r_s R r)) r := by
  have hW := hasDerivAt_starW hR hpos
  refine ⟨hW.1, ?_⟩
  unfold starH
  have h1 := (hW.2.const_sub (3 * Real.sqrt (1 - r_s / R))).div_const 2
  convert h1 using 1
  ring

private theorem hasDerivAt_interiorStarA {r_s R r : ℝ} (hR : R ≠ 0)
    (hpos : 0 < starRadicand r_s R r) :
    0 < starW r_s R r ∧
    HasDerivAt (interiorStarA r_s R)
      (r_s * r * starH r_s R r / (R ^ 3 * starW r_s R r)) r := by
  have hH := hasDerivAt_starH hR hpos
  refine ⟨hH.1, ?_⟩
  unfold interiorStarA
  have h1 := hH.2.pow 2
  convert h1 using 1
  ring

private theorem hasDerivAt_interiorStarB {r_s R r : ℝ} (hR : R ≠ 0)
    (hpos : 0 < starRadicand r_s R r) :
    HasDerivAt (interiorStarB r_s R)
      (2 * r_s * r / (R ^ 3 * starRadicand r_s R r ^ 2)) r := by
  unfold interiorStarB
  have h1 := (hasDerivAt_starRadicand hR r).inv hpos.ne'
  convert h1 using 1
  ring

private theorem hasDerivAt_deriv_starH {r_s R r : ℝ} (hR : R ≠ 0)
    (hpos : 0 < starRadicand r_s R r) :
    0 < starW r_s R r ∧
    HasDerivAt (deriv (starH r_s R)) (r_s / (2 * R ^ 3 * starW r_s R r ^ 3)) r := by
  have hWpos : 0 < starW r_s R r := Real.sqrt_pos.mpr hpos
  have hcont : Continuous (starRadicand r_s R) := by
    unfold starRadicand
    fun_prop
  have hev : (fun t => r_s * t / (2 * R ^ 3 * starW r_s R t)) =ᶠ[𝓝 r] deriv (starH r_s R) := by
    have hmem : starRadicand r_s R r ∈ Ioi (0 : ℝ) := hpos
    filter_upwards [hcont.continuousAt.eventually (isOpen_Ioi.mem_nhds hmem)] with t ht
    exact (hasDerivAt_starH hR ht).2.deriv.symm
  have hnum : HasDerivAt (fun t : ℝ => r_s * t) r_s r := by
    simpa using (hasDerivAt_id r).const_mul r_s
  have hden : HasDerivAt (fun t : ℝ => 2 * R ^ 3 * starW r_s R t)
      (2 * R ^ 3 * (-(r_s * r / (R ^ 3 * starW r_s R r)))) r :=
    (hasDerivAt_starW hR hpos).2.const_mul (2 * R ^ 3)
  have hden0 : 2 * R ^ 3 * starW r_s R r ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 3 hR)) hWpos.ne'
  have hq := hnum.div hden hden0
  refine ⟨hWpos, (hq.congr_of_eventuallyEq hev.symm).congr_deriv ?_⟩
  have hWsq : R ^ 3 * starW r_s R r ^ 2 = R ^ 3 - r_s * r ^ 2 := by
    have h1 : starW r_s R r ^ 2 = 1 - r_s * r ^ 2 / R ^ 3 := Real.sq_sqrt hpos.le
    rw [h1]
    field_simp [hR]
  field_simp [hR, hWpos.ne']
  linear_combination r_s * hWsq

private theorem cd_rs_eq {G ρ₀ R c : ℝ} (hc : c ≠ 0) :
    constantDensitySchwarzschildRadius G ρ₀ R c =
      (8 / 3) * Real.pi * G * ρ₀ * R ^ 3 / c ^ 2 := by
  unfold constantDensitySchwarzschildRadius starSchwarzschildRadius starEnclosedMass
  field_simp [hc]
  ring

private theorem cd_rs_div_R_eq {G ρ₀ R c : ℝ} (hR : R ≠ 0) (hc : c ≠ 0) :
    constantDensitySchwarzschildRadius G ρ₀ R c / R =
      starCompactness G (starEnclosedMass ρ₀ R) R c := by
  unfold constantDensitySchwarzschildRadius starSchwarzschildRadius starCompactness
  field_simp [hR, hc]

private theorem cd_rs_pos {G ρ₀ R c : ℝ} (hG : 0 < G) (hρ : 0 < ρ₀) (hR : 0 < R) (hc : 0 < c) :
    0 < constantDensitySchwarzschildRadius G ρ₀ R c := by
  rw [cd_rs_eq hc.ne']
  have hpi := Real.pi_pos
  have hc2 : 0 < c ^ 2 := pow_pos hc 2
  exact div_pos (by positivity) hc2

private theorem cd_rs_lt_eight_ninths {G ρ₀ R c : ℝ} (hR : 0 < R) (hc : 0 < c)
    (hbuch : starCompactness G (starEnclosedMass ρ₀ R) R c < 8 / 9) :
    constantDensitySchwarzschildRadius G ρ₀ R c < (8 / 9) * R := by
  have hdiv : constantDensitySchwarzschildRadius G ρ₀ R c / R < 8 / 9 := by
    rw [cd_rs_div_R_eq hR.ne' hc.ne']
    exact hbuch
  exact (div_lt_iff₀ hR).mp hdiv

private theorem cd_rs_lt_R {G ρ₀ R c : ℝ} (hR : 0 < R) (hc : 0 < c)
    (hlt1 : starCompactness G (starEnclosedMass ρ₀ R) R c < 1) :
    constantDensitySchwarzschildRadius G ρ₀ R c < R := by
  have hdiv : constantDensitySchwarzschildRadius G ρ₀ R c / R < 1 := by
    rw [cd_rs_div_R_eq hR.ne' hc.ne']
    exact hlt1
  exact (div_lt_one hR).mp hdiv

private theorem cd_three_rs_div_R3 {G ρ₀ R c : ℝ} (hR : R ≠ 0) (hc : c ≠ 0) :
    3 * constantDensitySchwarzschildRadius G ρ₀ R c / R ^ 3 =
      (8 * Real.pi * G / c ^ 4) * (ρ₀ * c ^ 2) := by
  rw [cd_rs_eq hc]
  field_simp [hR, hc]

private theorem interiorStarMetric_eq_sphericalStarMetric {r_s R : ℝ} (hR : R ≠ 0) :
    interiorStarMetric r_s R = sphericalStarMetric (starH r_s R) (fun _ => r_s / R ^ 3) := by
  funext x
  unfold interiorStarMetric sphericalStarMetric interiorStarA interiorStarB starRadicand
    staticSphericalMetric
  congr 1
  ext i
  fin_cases i <;> simp
  field_simp [hR]

private theorem interiorStarStressEnergy_eq_diagonal {G ρ₀ R c : ℝ}
    (hG : 0 < G) (hρ : 0 < ρ₀) (hR : 0 < R) (hc : 0 < c)
    (hbuch : starCompactness G (starEnclosedMass ρ₀ R) R c < 8 / 9)
    {x : Coordinates} (hx : x ∈ U_int R) :
    let r_s := constantDensitySchwarzschildRadius G ρ₀ R c
    let p := interiorStarPressure G ρ₀ R c (x 1)
    interiorStarStressEnergy G ρ₀ R c x =
      Matrix.diagonal
        ![ρ₀ * c ^ 2 * interiorStarA r_s R (x 1),
          p * interiorStarB r_s R (x 1),
          p * x 1 ^ 2,
          p * (x 1 ^ 2 * Real.sin (x 2) ^ 2)] := by
  set r_s := constantDensitySchwarzschildRadius G ρ₀ R c with hrs_def
  have hr_s0 : 0 ≤ r_s := (cd_rs_pos hG hρ hR hc).le
  have hr_s : r_s < (8 / 9) * R := cd_rs_lt_eight_ninths hR hc hbuch
  have hHpos : 0 < starH r_s R (x 1) := starH_pos_of_le hr_s0 hr_s hx.1.le hx.2.1.le
  have hApos : 0 < interiorStarA r_s R (x 1) := pow_pos hHpos 2
  have hsqA : Real.sqrt (interiorStarA r_s R (x 1)) = starH r_s R (x 1) :=
    Real.sqrt_sq hHpos.le
  have hgv : interiorStarMetric r_s R x *ᵥ staticFluidVelocity (interiorStarA r_s R) x =
      Pi.single 0 (-starH r_s R (x 1)) := by
    funext i
    unfold interiorStarMetric staticSphericalMetric staticFluidVelocity
    fin_cases i
    · simp only [Matrix.mulVec_diagonal, hsqA]
      change -interiorStarA r_s R (x 1) * (starH r_s R (x 1))⁻¹ = -starH r_s R (x 1)
      unfold interiorStarA
      field_simp [hHpos.ne']
    all_goals simp [Matrix.mulVec_diagonal]
  unfold interiorStarStressEnergy perfectFluidStressEnergy
  rw [← hrs_def, hgv]
  ext a b
  unfold interiorStarMetric staticSphericalMetric
  fin_cases a <;> fin_cases b
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply,
      Matrix.diagonal_apply_eq, Fin.mk_zero, Pi.single_eq_same, Matrix.cons_val_zero]
    unfold interiorStarA
    ring
  all_goals simp [vecMulVec, Matrix.diagonal, Pi.single_apply]

private theorem christoffel_congr_open {g₁ g₂ : Coordinates → Matrix (Fin 4) (Fin 4) ℝ}
    {V : Set Coordinates} (hV : IsOpen V) (heq : ∀ y ∈ V, g₁ y = g₂ y)
    {x : Coordinates} (hx : x ∈ V) (a b c : Fin 4) :
    christoffel g₁ a b c x = christoffel g₂ a b c x := by
  unfold christoffel
  rw [heq x hx]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [pd_congr hV (fun y hy => by rw [heq y hy]) hx b,
      pd_congr hV (fun y hy => by rw [heq y hy]) hx c,
      pd_congr hV (fun y hy => by rw [heq y hy]) hx d]

private theorem einsteinTensor_congr_open {g₁ g₂ : Coordinates → Matrix (Fin 4) (Fin 4) ℝ}
    {V : Set Coordinates} (hV : IsOpen V) (heq : ∀ y ∈ V, g₁ y = g₂ y)
    {x : Coordinates} (hx : x ∈ V) :
    einsteinTensor g₁ x = einsteinTensor g₂ x := by
  have hriem : ∀ a b c d, riemann g₁ a b c d x = riemann g₂ a b c d x := fun a b c d => by
    unfold riemann
    have h1 := pd_congr hV (fun y hy => christoffel_congr_open hV heq hy a d b) hx c
    have h2 := pd_congr hV (fun y hy => christoffel_congr_open hV heq hy a c b) hx d
    have h3 : (∑ e, (christoffel g₁ a c e x * christoffel g₁ e d b x -
          christoffel g₁ a d e x * christoffel g₁ e c b x)) =
        ∑ e, (christoffel g₂ a c e x * christoffel g₂ e d b x -
          christoffel g₂ a d e x * christoffel g₂ e c b x) :=
      Finset.sum_congr rfl fun e _ => by
        rw [christoffel_congr_open hV heq hx a c e, christoffel_congr_open hV heq hx e d b,
            christoffel_congr_open hV heq hx a d e, christoffel_congr_open hV heq hx e c b]
    rw [h1, h2, h3]
  have hric : ∀ b d, ricci g₁ b d x = ricci g₂ b d x := fun b d =>
    Finset.sum_congr rfl fun a _ => hriem a b a d
  have hrm : ricciMatrix g₁ x = ricciMatrix g₂ x := by
    ext b d
    exact hric b d
  have hsc : scalarCurvature g₁ x = scalarCurvature g₂ x := by
    unfold scalarCurvature
    rw [heq x hx]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by rw [hric b d]
  unfold einsteinTensor
  rw [hrm, hsc, heq x hx]

private theorem divergence_congr_open {g₁ g₂ T : Coordinates → Matrix (Fin 4) (Fin 4) ℝ}
    {V : Set Coordinates} (hV : IsOpen V) (heq : ∀ y ∈ V, g₁ y = g₂ y)
    {x : Coordinates} (hx : x ∈ V) (e : Fin 4) :
    divergence g₁ T e x = divergence g₂ T e x := by
  unfold divergence
  have hr : ∀ y ∈ V, raise g₁ T y = raise g₂ T y := fun y hy => by
    unfold raise
    rw [heq y hy]
  have h1 : (∑ d, pd d (fun y => raise g₁ T y d e) x) =
      ∑ d, pd d (fun y => raise g₂ T y d e) x :=
    Finset.sum_congr rfl fun d _ => pd_congr hV (fun y hy => by rw [hr y hy]) hx d
  have h2 : (∑ d, ∑ f, christoffel g₁ d d f x * raise g₁ T x f e) =
      ∑ d, ∑ f, christoffel g₂ d d f x * raise g₂ T x f e :=
    Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun f _ => by
      rw [christoffel_congr_open hV heq hx d d f, hr x hx]
  have h3 : (∑ d, ∑ f, christoffel g₁ f d e x * raise g₁ T x d f) =
      ∑ d, ∑ f, christoffel g₂ f d e x * raise g₂ T x d f :=
    Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun f _ => by
      rw [christoffel_congr_open hV heq hx f d e, hr x hx]
  rw [h1, h2, h3]

private theorem sphericalStar_hasDerivAt_flux {R r : ℝ} {ζ ψ : ℝ → ℝ}
    (hr_mem : r ∈ Ioo 0 R)
    (hζ_diff : DifferentiableOn ℝ ζ (Ioo 0 R))
    (hζ'_diff : DifferentiableOn ℝ (deriv ζ) (Ioo 0 R))
    (hψ_diff : DifferentiableOn ℝ ψ (Ioo 0 R))
    (hinvB_pos : 0 < 1 - r ^ 2 * ψ r) :
    0 < Real.sqrt (1 - r ^ 2 * ψ r) ∧
    HasDerivAt (fun s => ζ s ^ 2) (2 * ζ r * deriv ζ r) r ∧
    HasDerivAt (deriv (fun s => ζ s ^ 2))
      (2 * deriv ζ r ^ 2 + 2 * ζ r * deriv (deriv ζ) r) r ∧
    HasDerivAt (fun s => 1 - s ^ 2 * ψ s) (-(2 * r * ψ r + r ^ 2 * deriv ψ r)) r ∧
    HasDerivAt (buchdahlFlux ψ ζ)
      (((-(2 * r * ψ r + r ^ 2 * deriv ψ r) / (2 * Real.sqrt (1 - r ^ 2 * ψ r)) * r -
          Real.sqrt (1 - r ^ 2 * ψ r)) / r ^ 2) * deriv ζ r +
        Real.sqrt (1 - r ^ 2 * ψ r) / r * deriv (deriv ζ) r) r := by
  have hr_pos : 0 < r := hr_mem.1
  have hsq_pos : 0 < Real.sqrt (1 - r ^ 2 * ψ r) := Real.sqrt_pos.mpr hinvB_pos
  have hζd : HasDerivAt ζ (deriv ζ r) r :=
    (hζ_diff.differentiableAt (isOpen_Ioo.mem_nhds hr_mem)).hasDerivAt
  have hζd2 : HasDerivAt (deriv ζ) (deriv (deriv ζ) r) r :=
    (hζ'_diff.differentiableAt (isOpen_Ioo.mem_nhds hr_mem)).hasDerivAt
  have hψd : HasDerivAt ψ (deriv ψ r) r :=
    (hψ_diff.differentiableAt (isOpen_Ioo.mem_nhds hr_mem)).hasDerivAt
  have hAd : HasDerivAt (fun s => ζ s ^ 2) (2 * ζ r * deriv ζ r) r := by
    have h1 := hζd.pow 2
    convert h1 using 1
    ring
  have hAd2 : HasDerivAt (deriv (fun s => ζ s ^ 2))
      (2 * deriv ζ r ^ 2 + 2 * ζ r * deriv (deriv ζ) r) r := by
    have hev : (fun s => 2 * ζ s * deriv ζ s) =ᶠ[𝓝 r] deriv (fun s => ζ s ^ 2) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr_mem] with s hs
      have hs' := ((hζ_diff.differentiableAt (isOpen_Ioo.mem_nhds hs)).hasDerivAt).pow 2
      have : deriv (fun s => ζ s ^ 2) s = 2 * ζ s ^ (2 - 1) * deriv ζ s := hs'.deriv
      simpa using this.symm
    have hd : HasDerivAt (fun s => 2 * ζ s * deriv ζ s)
        (2 * deriv ζ r * deriv ζ r + 2 * ζ r * deriv (deriv ζ) r) r :=
      (hζd.const_mul 2).mul hζd2
    refine (hd.congr_of_eventuallyEq hev.symm).congr_deriv ?_
    ring
  have hinvBd : HasDerivAt (fun s => 1 - s ^ 2 * ψ s) (-(2 * r * ψ r + r ^ 2 * deriv ψ r)) r := by
    have hs2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have h1 := (hs2.mul hψd).const_sub 1
    refine h1.congr_deriv ?_
    ring
  have hfluxd : HasDerivAt (buchdahlFlux ψ ζ)
      (((-(2 * r * ψ r + r ^ 2 * deriv ψ r) / (2 * Real.sqrt (1 - r ^ 2 * ψ r)) * r -
          Real.sqrt (1 - r ^ 2 * ψ r)) / r ^ 2) * deriv ζ r +
        Real.sqrt (1 - r ^ 2 * ψ r) / r * deriv (deriv ζ) r) r := by
    have hsqd : HasDerivAt (fun s => Real.sqrt (1 - s ^ 2 * ψ s))
        (-(2 * r * ψ r + r ^ 2 * deriv ψ r) / (2 * Real.sqrt (1 - r ^ 2 * ψ r))) r := by
      have h1 := (Real.hasDerivAt_sqrt hinvB_pos.ne').comp r hinvBd
      refine h1.congr_deriv ?_
      field_simp [hsq_pos.ne']
    have hq := hsqd.fun_div (hasDerivAt_id r) hr_pos.ne'
    have hm := hq.fun_mul hζd2
    refine hm.congr_deriv ?_
    simp only [id_eq]
    ring
  exact ⟨hsq_pos, hAd, hAd2, hinvBd, hfluxd⟩

end PrivateHelpers

section GeneralStaticSpherical

theorem einsteinTensor_sphericalStarMetric {R : ℝ} {ζ ψ : ℝ → ℝ}
    (hζ_pos : ∀ r ∈ Ioo 0 R, 0 < ζ r)
    (hζ_diff : DifferentiableOn ℝ ζ (Ioo 0 R))
    (hζ'_diff : DifferentiableOn ℝ (deriv ζ) (Ioo 0 R))
    (hψ_diff : DifferentiableOn ℝ ψ (Ioo 0 R))
    (hψ_lt : ∀ r ∈ Ioo 0 R, 0 < 1 - r ^ 2 * ψ r)
    {x : Coordinates} (hx : x ∈ U_int R) :
    let g := sphericalStarMetric ζ ψ
    let r := x 1
    0 < 1 - r ^ 2 * ψ r ∧
    einsteinTensor g x 0 0 = (3 * ψ r + r * deriv ψ r) * ζ r ^ 2 ∧
    r * ζ r * raise g (einsteinTensor g) x 1 1 =
      2 * (1 - r ^ 2 * ψ r) * deriv ζ r - r * ζ r * ψ r ∧
    ζ r * (raise g (einsteinTensor g) x 1 1 - raise g (einsteinTensor g) x 2 2) =
      -r * Real.sqrt (1 - r ^ 2 * ψ r) * deriv (buchdahlFlux ψ ζ) r +
        r * ζ r / 2 * deriv ψ r ∧
    einsteinTensor g x 3 3 = Real.sin (x 2) ^ 2 * einsteinTensor g x 2 2 ∧
    (∀ b d : Fin 4, b ≠ d → einsteinTensor g x b d = 0) := by
  let A : ℝ → ℝ := fun s => ζ s ^ 2
  let B : ℝ → ℝ := fun s => (1 - s ^ 2 * ψ s)⁻¹
  let g := sphericalStarMetric ζ ψ
  set r := x 1 with hr_def
  have hr_mem : r ∈ Ioo 0 R := ⟨hx.1, hx.2.1⟩
  have hr_pos : 0 < r := hx.1
  have hs_pos : 0 < Real.sin (x 2) := Real.sin_pos_of_pos_of_lt_pi hx.2.2.1 hx.2.2.2
  have hζ_r : 0 < ζ r := hζ_pos r hr_mem
  have hinvB_pos : 0 < 1 - r ^ 2 * ψ r := hψ_lt r hr_mem
  have hA_r : A r ≠ 0 := pow_ne_zero 2 hζ_r.ne'
  have hB_r : B r ≠ 0 := inv_ne_zero hinvB_pos.ne'
  have hsq_pos : 0 < Real.sqrt (1 - r ^ 2 * ψ r) := Real.sqrt_pos.mpr hinvB_pos
  have hsq_sq : Real.sqrt (1 - r ^ 2 * ψ r) ^ 2 = 1 - r ^ 2 * ψ r :=
    Real.sq_sqrt hinvB_pos.le
  have hopen : IsOpen (U_int R) := by
    unfold U_int
    have h1 : IsOpen {y : Coordinates | (0 : ℝ) < y 1} :=
      isOpen_lt continuous_const (continuous_apply (1 : Fin 4))
    have h2 : IsOpen {y : Coordinates | y 1 < R} :=
      isOpen_lt (continuous_apply (1 : Fin 4)) continuous_const
    have h3 : IsOpen {y : Coordinates | (0 : ℝ) < y 2} :=
      isOpen_lt continuous_const (continuous_apply (2 : Fin 4))
    have h4 : IsOpen {y : Coordinates | y 2 < Real.pi} :=
      isOpen_lt (continuous_apply (2 : Fin 4)) continuous_const
    exact h1.inter (h2.inter (h3.inter h4))
  have hhyp : StaticSphericalHyp A B (U_int R) :=
    { isOpen := hopen
      r_ne_zero := fun _ hy => hy.1.ne'
      sin_ne_zero := fun _ hy => (Real.sin_pos_of_pos_of_lt_pi hy.2.2.1 hy.2.2.2).ne'
      A_ne_zero := fun _ hy => pow_ne_zero 2 (hζ_pos _ ⟨hy.1, hy.2.1⟩).ne'
      B_ne_zero := fun _ hy => inv_ne_zero (hψ_lt _ ⟨hy.1, hy.2.1⟩).ne'
      A_diff := fun _ hy =>
        (hζ_diff.differentiableAt (isOpen_Ioo.mem_nhds ⟨hy.1, hy.2.1⟩)).pow 2
      B_diff := fun _ hy =>
        ((differentiableAt_const (1 : ℝ)).sub
          ((differentiableAt_pow 2).mul
            (hψ_diff.differentiableAt (isOpen_Ioo.mem_nhds ⟨hy.1, hy.2.1⟩)))).inv
          (hψ_lt _ ⟨hy.1, hy.2.1⟩).ne' }
  obtain ⟨_, hAd, hAd2, hinvBd, hfluxd⟩ :=
    sphericalStar_hasDerivAt_flux hr_mem hζ_diff hζ'_diff hψ_diff hinvB_pos
  have hBd : HasDerivAt B ((2 * r * ψ r + r ^ 2 * deriv ψ r) / (1 - r ^ 2 * ψ r) ^ 2) r := by
    refine (hinvBd.inv hinvB_pos.ne').congr_deriv ?_
    ring
  have hR00 := ricci_staticSpherical_00 hhyp hx hAd hAd2 hBd
  have hR11 := ricci_staticSpherical_11 hhyp hx hAd hAd2 hBd
  have hR22 := ricci_staticSpherical_22 hhyp hx hAd hBd
  have hR33 := ricci_staticSpherical_33 hhyp hx hAd hBd
  have hR33_eq : ricci g 3 3 x = Real.sin (x 2) ^ 2 * ricci g 2 2 x := by
    have hfac : 2 * A r * B r ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hA_r) (pow_ne_zero 2 hB_r)
    apply mul_left_cancel₀ hfac
    have hcomm : 2 * A r * B r ^ 2 * (Real.sin (x 2) ^ 2 * ricci g 2 2 x) =
        Real.sin (x 2) ^ 2 * (2 * A r * B r ^ 2 * ricci g 2 2 x) := by ring
    rw [hcomm]
    exact hR33.trans (congrArg (fun t => Real.sin (x 2) ^ 2 * t) hR22.symm)
  have hinv : (g x)⁻¹ = staticSphericalMetricInv A B x :=
    staticSphericalMetric_inv (A := A) (B := B) (r_ne := hr_pos.ne') (s_ne := hs_pos.ne')
      (A_ne := hA_r) (B_ne := hB_r)
  set R00 := ricci g 0 0 x with hR00_def
  set R11 := ricci g 1 1 x with hR11_def
  set R22 := ricci g 2 2 x with hR22_def
  have hg00 : g x 0 0 = -A r := rfl
  have hg11 : g x 1 1 = B r := rfl
  have hg22 : g x 2 2 = r ^ 2 := rfl
  have hg33 : g x 3 3 = r ^ 2 * Real.sin (x 2) ^ 2 := rfl
  have hRsc : scalarCurvature g x =
      -(A r)⁻¹ * R00 + (B r)⁻¹ * R11 + 2 * (r ^ 2)⁻¹ * R22 := by
    unfold scalarCurvature
    rw [hinv, Fin.sum_univ_four]
    simp only [Fin.sum_univ_four, staticSphericalMetricInv, Matrix.diagonal_apply,
      Fin.reduceEq, ite_true, ite_false, zero_mul, add_zero, zero_add, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, ← hr_def]
    rw [hR33_eq, ← hR00_def, ← hR11_def, ← hR22_def]
    field_simp [hr_pos.ne', hs_pos.ne']
    ring
  have hG00_raw : einsteinTensor g x 0 0 =
      (A r / 2) * ((A r)⁻¹ * R00 + (B r)⁻¹ * R11 + 2 * (r ^ 2)⁻¹ * R22) := by
    unfold einsteinTensor
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ricciMatrix, Matrix.of_apply]
    rw [hg00, hRsc, ← hR00_def]
    field_simp [hA_r]
    ring
  have hG11_raw : einsteinTensor g x 1 1 =
      (B r / 2) * ((A r)⁻¹ * R00 + (B r)⁻¹ * R11 - 2 * (r ^ 2)⁻¹ * R22) := by
    unfold einsteinTensor
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ricciMatrix, Matrix.of_apply]
    rw [hg11, hRsc, ← hR11_def]
    field_simp [hB_r]
    ring
  have hG22_raw : einsteinTensor g x 2 2 =
      (r ^ 2 / 2) * ((A r)⁻¹ * R00 - (B r)⁻¹ * R11) := by
    unfold einsteinTensor
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ricciMatrix, Matrix.of_apply]
    rw [hg22, hRsc, ← hR22_def]
    field_simp [hr_pos.ne']
    ring
  have hG33 : einsteinTensor g x 3 3 = Real.sin (x 2) ^ 2 * einsteinTensor g x 2 2 := by
    unfold einsteinTensor
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ricciMatrix, Matrix.of_apply]
    rw [hg33, hg22, hR33_eq]
    ring
  have hGoff : ∀ b d : Fin 4, b ≠ d → einsteinTensor g x b d = 0 := by
    intro b d hbd
    unfold einsteinTensor
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ricciMatrix, Matrix.of_apply]
    have hric0 : ricci g b d x = 0 := ricci_staticSpherical_offdiag hhyp hx hbd
    have hg0 : g x b d = 0 := Matrix.diagonal_apply_ne _ hbd
    rw [hric0, hg0]
    ring
  have hR00_val : R00 =
      (2 * r * A r * B r * (2 * deriv ζ r ^ 2 + 2 * ζ r * deriv (deriv ζ) r) -
        r * A r * (2 * ζ r * deriv ζ r) *
          ((2 * r * ψ r + r ^ 2 * deriv ψ r) / (1 - r ^ 2 * ψ r) ^ 2) -
        r * B r * (2 * ζ r * deriv ζ r) ^ 2 +
        4 * A r * B r * (2 * ζ r * deriv ζ r)) / (4 * r * A r * B r ^ 2) := by
    have hfac : 4 * r * A r * B r ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hr_pos.ne') hA_r) (pow_ne_zero 2 hB_r)
    exact eq_div_of_mul_eq hfac (by rw [mul_comm]; exact hR00)
  have hR11_val : R11 =
      (-2 * r * A r * B r * (2 * deriv ζ r ^ 2 + 2 * ζ r * deriv (deriv ζ) r) +
        r * B r * (2 * ζ r * deriv ζ r) ^ 2 +
        r * A r * (2 * ζ r * deriv ζ r) *
          ((2 * r * ψ r + r ^ 2 * deriv ψ r) / (1 - r ^ 2 * ψ r) ^ 2) +
        4 * A r ^ 2 * ((2 * r * ψ r + r ^ 2 * deriv ψ r) / (1 - r ^ 2 * ψ r) ^ 2)) /
      (4 * r * A r ^ 2 * B r) := by
    have hfac : 4 * r * A r ^ 2 * B r ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hr_pos.ne') (pow_ne_zero 2 hA_r)) hB_r
    exact eq_div_of_mul_eq hfac (by rw [mul_comm]; exact hR11)
  have hR22_val : R22 =
      (2 * A r * B r ^ 2 - 2 * A r * B r +
        r * A r * ((2 * r * ψ r + r ^ 2 * deriv ψ r) / (1 - r ^ 2 * ψ r) ^ 2) -
        r * B r * (2 * ζ r * deriv ζ r)) / (2 * A r * B r ^ 2) := by
    have hfac : 2 * A r * B r ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hA_r) (pow_ne_zero 2 hB_r)
    exact eq_div_of_mul_eq hfac (by rw [mul_comm]; exact hR22)
  have hraise11 : raise g (einsteinTensor g) x 1 1 =
      (1 - r ^ 2 * ψ r) * einsteinTensor g x 1 1 := by
    unfold raise
    rw [hinv, Matrix.mul_apply, Fin.sum_univ_four]
    simp only [staticSphericalMetricInv, Matrix.diagonal_apply, Fin.reduceEq, ite_true, ite_false,
      zero_mul, add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, ← hr_def]
    change ((1 - r ^ 2 * ψ r)⁻¹)⁻¹ * einsteinTensor g x 1 1 = _
    rw [inv_inv]
  have hraise22 : raise g (einsteinTensor g) x 2 2 =
      (r ^ 2)⁻¹ * einsteinTensor g x 2 2 := by
    unfold raise
    rw [hinv, Matrix.mul_apply, Fin.sum_univ_four]
    simp only [staticSphericalMetricInv, Matrix.diagonal_apply, Fin.reduceEq, ite_true, ite_false,
      zero_mul, add_zero, zero_add, Matrix.cons_val, ← hr_def]
  refine ⟨hinvB_pos, ?_, ?_, ?_, hG33, hGoff⟩
  · rw [hG00_raw, hR00_val, hR11_val, hR22_val]
    simp only [A, B]
    field_simp [hr_pos.ne', hζ_r.ne', hinvB_pos.ne']
    ring
  · rw [hraise11, hG11_raw, hR00_val, hR11_val, hR22_val]
    simp only [A, B]
    field_simp [hr_pos.ne', hζ_r.ne', hinvB_pos.ne']
    ring
  · have hRHS_clean : -r * Real.sqrt (1 - r ^ 2 * ψ r) * deriv (buchdahlFlux ψ ζ) r +
        r * ζ r / 2 * deriv ψ r =
        (2 * r * ψ r + r ^ 2 * deriv ψ r) / 2 * deriv ζ r +
        (1 - r ^ 2 * ψ r) / r * deriv ζ r -
        (1 - r ^ 2 * ψ r) * deriv (deriv ζ) r +
        r * ζ r / 2 * deriv ψ r := by
      rw [hfluxd.deriv]
      set sq := Real.sqrt (1 - r ^ 2 * ψ r)
      have h1 : -r * sq *
          (((-(2 * r * ψ r + r ^ 2 * deriv ψ r) / (2 * sq) * r - sq) / r ^ 2) * deriv ζ r +
            sq / r * deriv (deriv ζ) r) =
          (2 * r * ψ r + r ^ 2 * deriv ψ r) / 2 * deriv ζ r +
          sq ^ 2 / r * deriv ζ r - sq ^ 2 * deriv (deriv ζ) r := by
        field_simp [hr_pos.ne', hsq_pos.ne']
        ring
      rw [h1, hsq_sq]
    rw [hRHS_clean, hraise11, hraise22, hG11_raw, hG22_raw, hR00_val, hR11_val, hR22_val]
    simp only [A, B]
    field_simp [hr_pos.ne', hζ_r.ne', hinvB_pos.ne']
    ring

theorem extrinsicCurvature_eq_neg_sqrtB_christoffel {A B : ℝ → ℝ} {U : Set Coordinates}
    {x : Coordinates} (h : StaticSphericalHyp A B U) (hx : x ∈ U) (hBpos : 0 < B (x 1))
    {a b : Fin 4} (ha : a ≠ 1) (hb : b ≠ 1) :
    sphericalHypersurfaceExtrinsic A B (x 1) (x 2) a b =
      -Real.sqrt (B (x 1)) * christoffel (staticSphericalMetric A B) 1 a b x := by
  rw [christoffel_staticSpherical h hx 1 a b]
  have hsq_pos : 0 < Real.sqrt (B (x 1)) := Real.sqrt_pos.mpr hBpos
  have hsq_sq : Real.sqrt (B (x 1)) ^ 2 = B (x 1) := Real.sq_sqrt hBpos.le
  unfold sphericalHypersurfaceExtrinsic staticSphericalChristoffel
  fin_cases a <;> fin_cases b
  all_goals try exact absurd rfl ha
  all_goals try exact absurd rfl hb
  all_goals simp [Matrix.diagonal]
  · field_simp [hsq_pos.ne', hBpos.ne']
    rw [hsq_sq]
  · field_simp [hsq_pos.ne', hBpos.ne']
    rw [hsq_sq]
  · field_simp [hsq_pos.ne', hBpos.ne']
    rw [hsq_sq]

end GeneralStaticSpherical

section InteriorGeometry

theorem isOpen_U_int (R : ℝ) : IsOpen (U_int R) := by
  unfold U_int
  have h1 : IsOpen {x : Coordinates | (0 : ℝ) < x 1} :=
    isOpen_lt continuous_const (continuous_apply (1 : Fin 4))
  have h2 : IsOpen {x : Coordinates | x 1 < R} :=
    isOpen_lt (continuous_apply (1 : Fin 4)) continuous_const
  have h3 : IsOpen {x : Coordinates | (0 : ℝ) < x 2} :=
    isOpen_lt continuous_const (continuous_apply (2 : Fin 4))
  have h4 : IsOpen {x : Coordinates | x 2 < Real.pi} :=
    isOpen_lt (continuous_apply (2 : Fin 4)) continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

theorem isPreconnected_U_int (R : ℝ) : IsPreconnected (U_int R) := by
  refine Convex.isPreconnected fun x hx y hy a b ha hb hab => ?_
  have hx1 : 0 < x 1 := hx.1
  have hx2 : x 1 < R := hx.2.1
  have hx3 : 0 < x 2 := hx.2.2.1
  have hx4 : x 2 < Real.pi := hx.2.2.2
  have hy1 : 0 < y 1 := hy.1
  have hy2 : y 1 < R := hy.2.1
  have hy3 : 0 < y 2 := hy.2.2.1
  have hy4 : y 2 < Real.pi := hy.2.2.2
  rcases ha.eq_or_lt with rfl | ha0
  · obtain rfl : b = 1 := by linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · change 0 < 0 * x 1 + 1 * y 1; linarith
    · change 0 * x 1 + 1 * y 1 < R; linarith
    · change 0 < 0 * x 2 + 1 * y 2; linarith
    · change 0 * x 2 + 1 * y 2 < Real.pi; linarith
  · refine ⟨?_, ?_, ?_, ?_⟩
    · change 0 < a * x 1 + b * y 1; nlinarith
    · change a * x 1 + b * y 1 < R; nlinarith
    · change 0 < a * x 2 + b * y 2; nlinarith
    · change a * x 2 + b * y 2 < Real.pi; nlinarith

theorem interiorStar_isMetricOn {r_s R : ℝ} (hr_s0 : 0 ≤ r_s)
    (hr_s : r_s < (8 / 9) * R) :
    IsMetricOn (interiorStarMetric r_s R) (U_int R) := by
  refine
    { isOpen := isOpen_U_int R
      smooth := fun a b => ?_
      symm := fun _ _ => Matrix.diagonal_transpose _
      det_ne_zero := fun x hx => ?_ }
  · have hR : 0 < R := by linarith
    have hr_sR : r_s < R := by linarith
    have hr_cd : ContDiffOn ℝ ∞ (fun x : Coordinates => x 1) (U_int R) :=
      (ContinuousLinearMap.proj (1 : Fin 4) : Coordinates →L[ℝ] ℝ).contDiff.contDiffOn
    have hθ_cd : ContDiffOn ℝ ∞ (fun x : Coordinates => x 2) (U_int R) :=
      (ContinuousLinearMap.proj (2 : Fin 4) : Coordinates →L[ℝ] ℝ).contDiff.contDiffOn
    have hrad_cd : ContDiffOn ℝ ∞ (fun x : Coordinates => starRadicand r_s R (x 1)) (U_int R) :=
      contDiffOn_const.sub ((contDiffOn_const.mul (hr_cd.pow 2)).div_const (R ^ 3))
    have hrad_ne : ∀ x ∈ U_int R, starRadicand r_s R (x 1) ≠ 0 := fun x hx =>
      (starRadicand_pos_of_le hr_s0 hr_sR hx.1.le hx.2.1.le).ne'
    have hW_cd : ContDiffOn ℝ ∞ (fun x : Coordinates => starW r_s R (x 1)) (U_int R) :=
      fun x hx => ((Real.contDiffAt_sqrt (hrad_ne x hx)).comp x
        ((hrad_cd x hx).contDiffAt ((isOpen_U_int R).mem_nhds hx))).contDiffWithinAt
    have hA_cd : ContDiffOn ℝ ∞ (fun x : Coordinates => interiorStarA r_s R (x 1)) (U_int R) :=
      ((contDiffOn_const.sub hW_cd).div_const 2).pow 2
    have hB_cd : ContDiffOn ℝ ∞ (fun x : Coordinates => interiorStarB r_s R (x 1)) (U_int R) :=
      hrad_cd.inv hrad_ne
    fin_cases a <;> fin_cases b <;>
      simp only [interiorStarMetric, staticSphericalMetric, Matrix.diagonal]
    · exact hA_cd.neg
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact hB_cd
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact hr_cd.pow 2
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact (hr_cd.pow 2).mul ((Real.contDiff_sin.comp_contDiffOn hθ_cd).pow 2)
  · have hr_sR : r_s < R := by linarith
    have hH : 0 < starH r_s R (x 1) := starH_pos_of_le hr_s0 hr_s hx.1.le hx.2.1.le
    have hrad : 0 < starRadicand r_s R (x 1) :=
      starRadicand_pos_of_le hr_s0 hr_sR hx.1.le hx.2.1.le
    have hr0 : 0 < x 1 := hx.1
    have hs0 : 0 < Real.sin (x 2) := Real.sin_pos_of_pos_of_lt_pi hx.2.2.1 hx.2.2.2
    unfold interiorStarMetric staticSphericalMetric interiorStarA interiorStarB
    rw [Matrix.det_diagonal, Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hpos : 0 < starH r_s R (x 1) ^ 2 * (starRadicand r_s R (x 1))⁻¹ * x 1 ^ 2 *
        (x 1 ^ 2 * Real.sin (x 2) ^ 2) := by positivity
    linarith

theorem interiorStar_isLorentzianAt {r_s R : ℝ} (hr_s0 : 0 ≤ r_s)
    (hr_s : r_s < (8 / 9) * R) {x : Coordinates} (hx : x ∈ U_int R) :
    IsLorentzianAt (interiorStarMetric r_s R) x := by
  have hr_sR : r_s < R := by linarith
  have hH : 0 < starH r_s R (x 1) := starH_pos_of_le hr_s0 hr_s hx.1.le hx.2.1.le
  have hrad : 0 < starRadicand r_s R (x 1) :=
    starRadicand_pos_of_le hr_s0 hr_sR hx.1.le hx.2.1.le
  have hW : 0 < starW r_s R (x 1) := Real.sqrt_pos.mpr hrad
  have hWsq : starW r_s R (x 1) ^ 2 = starRadicand r_s R (x 1) := Real.sq_sqrt hrad.le
  have hr0 : 0 < x 1 := hx.1
  have hs0 : 0 < Real.sin (x 2) := Real.sin_pos_of_pos_of_lt_pi hx.2.2.1 hx.2.2.2
  let P : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal
    ![(starH r_s R (x 1))⁻¹, starW r_s R (x 1), (x 1)⁻¹, (x 1 * Real.sin (x 2))⁻¹]
  refine ⟨P, ?_, ?_⟩
  · rw [Matrix.det_diagonal, Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    positivity
  · unfold interiorStarMetric staticSphericalMetric interiorStarA interiorStarB eta
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    fin_cases i
    · change (starH r_s R (x 1))⁻¹ * -(starH r_s R (x 1) ^ 2) * (starH r_s R (x 1))⁻¹ = -1
      field_simp [hH.ne']
    · change starW r_s R (x 1) * (starRadicand r_s R (x 1))⁻¹ * starW r_s R (x 1) = 1
      rw [← hWsq]
      field_simp [hW.ne']
    · change (x 1)⁻¹ * x 1 ^ 2 * (x 1)⁻¹ = 1
      field_simp [hr0.ne']
    · change (x 1 * Real.sin (x 2))⁻¹ * (x 1 ^ 2 * Real.sin (x 2) ^ 2) *
          (x 1 * Real.sin (x 2))⁻¹ = 1
      field_simp [hr0.ne', hs0.ne']

theorem interiorStar_center_regularity {r_s R : ℝ} (hr_s0 : 0 ≤ r_s)
    (hr_s : r_s < (8 / 9) * R) :
    interiorStarA r_s R 0 = starH r_s R 0 ^ 2 ∧
    0 < interiorStarA r_s R 0 ∧
    interiorStarB r_s R 0 = 1 ∧
    HasDerivAt (interiorStarA r_s R) 0 0 ∧
    HasDerivAt (interiorStarB r_s R) 0 0 := by
  have hR : 0 < R := by linarith
  have hH0 : 0 < starH r_s R 0 := starH_pos_of_le hr_s0 hr_s le_rfl hR.le
  have hrad0 : 0 < starRadicand r_s R 0 := by
    rw [starRadicand_at_zero]
    exact one_pos
  refine ⟨rfl, pow_pos hH0 2, ?_, ?_, ?_⟩
  · unfold interiorStarB
    rw [starRadicand_at_zero, inv_one]
  · simpa using (hasDerivAt_interiorStarA hR.ne' hrad0).2
  · simpa using hasDerivAt_interiorStarB hR.ne' hrad0

theorem interiorStar_riemann_2323 {r_s R : ℝ} (hr_s0 : 0 ≤ r_s)
    (hr_s : r_s < (8 / 9) * R) {x : Coordinates} (hx : x ∈ U_int R) :
    R ^ 3 * riemann (interiorStarMetric r_s R) 2 3 2 3 x =
      r_s * x 1 ^ 2 * Real.sin (x 2) ^ 2 := by
  have hR : 0 < R := by linarith
  have hr_sR : r_s < R := by linarith
  have hrad : 0 < starRadicand r_s R (x 1) :=
    starRadicand_pos_of_le hr_s0 hr_sR hx.1.le hx.2.1.le
  have hhyp : StaticSphericalHyp (interiorStarA r_s R) (interiorStarB r_s R) (U_int R) :=
    { isOpen := isOpen_U_int R
      r_ne_zero := fun _ hy => hy.1.ne'
      sin_ne_zero := fun _ hy => (Real.sin_pos_of_pos_of_lt_pi hy.2.2.1 hy.2.2.2).ne'
      A_ne_zero := fun _ hy =>
        pow_ne_zero 2 (starH_pos_of_le hr_s0 hr_s hy.1.le hy.2.1.le).ne'
      B_ne_zero := fun _ hy =>
        inv_ne_zero (starRadicand_pos_of_le hr_s0 hr_sR hy.1.le hy.2.1.le).ne'
      A_diff := fun _ hy =>
        (hasDerivAt_interiorStarA hR.ne'
          (starRadicand_pos_of_le hr_s0 hr_sR hy.1.le hy.2.1.le)).2.differentiableAt
      B_diff := fun _ hy =>
        (hasDerivAt_interiorStarB hR.ne'
          (starRadicand_pos_of_le hr_s0 hr_sR hy.1.le hy.2.1.le)).differentiableAt }
  have h2323 := riemann_staticSpherical_2323 hhyp hx
  change interiorStarB r_s R (x 1) * riemann (interiorStarMetric r_s R) 2 3 2 3 x =
    (interiorStarB r_s R (x 1) - 1) * Real.sin (x 2) ^ 2 at h2323
  unfold interiorStarB at h2323
  have hmul := congrArg (fun t => R ^ 3 * starRadicand r_s R (x 1) * t) h2323
  have hL : R ^ 3 * starRadicand r_s R (x 1) *
      ((starRadicand r_s R (x 1))⁻¹ * riemann (interiorStarMetric r_s R) 2 3 2 3 x) =
      R ^ 3 * riemann (interiorStarMetric r_s R) 2 3 2 3 x := by
    field_simp [hrad.ne']
  have hR' : R ^ 3 * starRadicand r_s R (x 1) *
      (((starRadicand r_s R (x 1))⁻¹ - 1) * Real.sin (x 2) ^ 2) =
      r_s * x 1 ^ 2 * Real.sin (x 2) ^ 2 := by
    have hsub : R ^ 3 * (1 - starRadicand r_s R (x 1)) = r_s * x 1 ^ 2 := by
      unfold starRadicand
      field_simp [hR.ne']
      ring
    field_simp [hrad.ne']
    linear_combination Real.sin (x 2) ^ 2 * hsub
  rw [hL, hR'] at hmul
  exact hmul

theorem interiorStar_curved_of_pos {r_s R : ℝ} (hr_s0 : 0 < r_s)
    (hr_s : r_s < (8 / 9) * R) {x : Coordinates} (hx : x ∈ U_int R) :
    riemann (interiorStarMetric r_s R) 2 3 2 3 x ≠ 0 := by
  intro hzero
  have hEq := interiorStar_riemann_2323 hr_s0.le hr_s hx
  rw [hzero, mul_zero] at hEq
  have hr0 : 0 < x 1 := hx.1
  have hs0 : 0 < Real.sin (x 2) := Real.sin_pos_of_pos_of_lt_pi hx.2.2.1 hx.2.2.2
  have hpos : 0 < r_s * x 1 ^ 2 * Real.sin (x 2) ^ 2 := by positivity
  linarith

end InteriorGeometry

section InteriorMatterAndEinstein

theorem staticFluidVelocity_unit_timelike {r_s R : ℝ} (hr_s0 : 0 ≤ r_s)
    (hr_s : r_s < (8 / 9) * R) {x : Coordinates} (hx : x ∈ U_int R) :
    let u := staticFluidVelocity (interiorStarA r_s R)
    u x ⬝ᵥ (interiorStarMetric r_s R x *ᵥ u x) = -1 := by
  have hH : 0 < starH r_s R (x 1) := starH_pos_of_le hr_s0 hr_s hx.1.le hx.2.1.le
  have hsq : Real.sqrt (interiorStarA r_s R (x 1)) = starH r_s R (x 1) :=
    Real.sqrt_sq hH.le
  dsimp only
  unfold staticFluidVelocity interiorStarMetric staticSphericalMetric
  rw [dotProduct, Fin.sum_univ_four]
  simp only [Matrix.mulVec_diagonal, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0),
    Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0),
    Pi.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 0),
    Matrix.cons_val_zero, mul_zero, add_zero, hsq]
  unfold interiorStarA
  field_simp [hH.ne']

theorem interiorStarStressEnergy_smooth_and_symm {G ρ₀ R c : ℝ}
    (hG : 0 < G) (hρ : 0 < ρ₀) (hR : 0 < R) (hc : 0 < c)
    (hbuch : starCompactness G (starEnclosedMass ρ₀ R) R c < 8 / 9) :
    Smooth (U_int R) (interiorStarStressEnergy G ρ₀ R c) ∧
    ∀ x ∈ U_int R, (interiorStarStressEnergy G ρ₀ R c x)ᵀ =
      interiorStarStressEnergy G ρ₀ R c x := by
  set r_s := constantDensitySchwarzschildRadius G ρ₀ R c with hrs_def
  have hr_s0 : 0 ≤ r_s := (cd_rs_pos hG hρ hR hc).le
  have hr_s : r_s < (8 / 9) * R := cd_rs_lt_eight_ninths hR hc hbuch
  have hr_sR : r_s < R := by linarith
  have hdiag : ∀ x ∈ U_int R, interiorStarStressEnergy G ρ₀ R c x =
      Matrix.diagonal
        ![ρ₀ * c ^ 2 * interiorStarA r_s R (x 1),
          interiorStarPressure G ρ₀ R c (x 1) * interiorStarB r_s R (x 1),
          interiorStarPressure G ρ₀ R c (x 1) * x 1 ^ 2,
          interiorStarPressure G ρ₀ R c (x 1) * (x 1 ^ 2 * Real.sin (x 2) ^ 2)] :=
    fun x hx => interiorStarStressEnergy_eq_diagonal hG hρ hR hc hbuch hx
  refine ⟨fun a b => ?_, fun x hx => ?_⟩
  · have hr_cd : ContDiffOn ℝ ∞ (fun x : Coordinates => x 1) (U_int R) :=
      (ContinuousLinearMap.proj (1 : Fin 4) : Coordinates →L[ℝ] ℝ).contDiff.contDiffOn
    have hθ_cd : ContDiffOn ℝ ∞ (fun x : Coordinates => x 2) (U_int R) :=
      (ContinuousLinearMap.proj (2 : Fin 4) : Coordinates →L[ℝ] ℝ).contDiff.contDiffOn
    have hrad_cd : ContDiffOn ℝ ∞ (fun x : Coordinates => starRadicand r_s R (x 1)) (U_int R) :=
      contDiffOn_const.sub ((contDiffOn_const.mul (hr_cd.pow 2)).div_const (R ^ 3))
    have hrad_ne : ∀ x ∈ U_int R, starRadicand r_s R (x 1) ≠ 0 := fun x hx =>
      (starRadicand_pos_of_le hr_s0 hr_sR hx.1.le hx.2.1.le).ne'
    have hW_cd : ContDiffOn ℝ ∞ (fun x : Coordinates => starW r_s R (x 1)) (U_int R) :=
      fun x hx => ((Real.contDiffAt_sqrt (hrad_ne x hx)).comp x
        ((hrad_cd x hx).contDiffAt ((isOpen_U_int R).mem_nhds hx))).contDiffWithinAt
    have hA_cd : ContDiffOn ℝ ∞ (fun x : Coordinates => interiorStarA r_s R (x 1)) (U_int R) :=
      ((contDiffOn_const.sub hW_cd).div_const 2).pow 2
    have hB_cd : ContDiffOn ℝ ∞ (fun x : Coordinates => interiorStarB r_s R (x 1)) (U_int R) :=
      hrad_cd.inv hrad_ne
    have hden_ne : ∀ x ∈ U_int R, 3 * Real.sqrt (1 - r_s / R) - starW r_s R (x 1) ≠ 0 := by
      intro x hx
      have hH := starH_pos_of_le hr_s0 hr_s hx.1.le hx.2.1.le
      unfold starH at hH
      linarith
    have hp_cd : ContDiffOn ℝ ∞
        (fun x : Coordinates => interiorStarPressure G ρ₀ R c (x 1)) (U_int R) := by
      unfold interiorStarPressure interiorPressureRatio
      rw [← hrs_def]
      exact contDiffOn_const.mul ((hW_cd.sub contDiffOn_const).div
        (contDiffOn_const.sub hW_cd) hden_ne)
    refine ContDiffOn.congr (f := fun x =>
        Matrix.diagonal
          ![ρ₀ * c ^ 2 * interiorStarA r_s R (x 1),
            interiorStarPressure G ρ₀ R c (x 1) * interiorStarB r_s R (x 1),
            interiorStarPressure G ρ₀ R c (x 1) * x 1 ^ 2,
            interiorStarPressure G ρ₀ R c (x 1) * (x 1 ^ 2 * Real.sin (x 2) ^ 2)] a b)
      ?_ (fun x hx => by rw [hdiag x hx])
    fin_cases a <;> fin_cases b <;> simp only [Matrix.diagonal]
    · exact contDiffOn_const.mul hA_cd
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact hp_cd.mul hB_cd
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact hp_cd.mul (hr_cd.pow 2)
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact hp_cd.mul ((hr_cd.pow 2).mul ((Real.contDiff_sin.comp_contDiffOn hθ_cd).pow 2))
  · rw [hdiag x hx, Matrix.diagonal_transpose]

theorem interiorStar_solves_einstein {G ρ₀ R c : ℝ}
    (hG : 0 < G) (hρ : 0 < ρ₀) (hR : 0 < R) (hc : 0 < c)
    (hbuch : starCompactness G (starEnclosedMass ρ₀ R) R c < 8 / 9) :
    ∀ x ∈ U_int R,
      einsteinTensor
          (interiorStarMetric (constantDensitySchwarzschildRadius G ρ₀ R c) R) x =
        (8 * Real.pi * G / c ^ 4) • interiorStarStressEnergy G ρ₀ R c x := by
  intro x hx
  set r_s := constantDensitySchwarzschildRadius G ρ₀ R c with hrs_def
  have hr_s0 : 0 ≤ r_s := (cd_rs_pos hG hρ hR hc).le
  have hr_s : r_s < (8 / 9) * R := cd_rs_lt_eight_ninths hR hc hbuch
  have hr_sR : r_s < R := by linarith
  have hrad_pos : ∀ r ∈ Ioo 0 R, 0 < starRadicand r_s R r := fun r hr =>
    starRadicand_pos_of_le hr_s0 hr_sR hr.1.le hr.2.le
  have hζ_pos : ∀ r ∈ Ioo 0 R, 0 < starH r_s R r := fun r hr =>
    starH_pos_of_le hr_s0 hr_s hr.1.le hr.2.le
  have hζ_diff : DifferentiableOn ℝ (starH r_s R) (Ioo 0 R) := fun r hr =>
    (hasDerivAt_starH hR.ne' (hrad_pos r hr)).2.differentiableAt.differentiableWithinAt
  have hζ'_diff : DifferentiableOn ℝ (deriv (starH r_s R)) (Ioo 0 R) := fun r hr =>
    (hasDerivAt_deriv_starH hR.ne' (hrad_pos r hr)).2.differentiableAt.differentiableWithinAt
  have hψ_diff : DifferentiableOn ℝ (fun _ : ℝ => r_s / R ^ 3) (Ioo 0 R) :=
    differentiableOn_const _
  have hψ_lt : ∀ r ∈ Ioo 0 R, 0 < 1 - r ^ 2 * (r_s / R ^ 3) := fun r hr => by
    have := hrad_pos r hr
    unfold starRadicand at this
    linarith [show r_s * r ^ 2 / R ^ 3 = r ^ 2 * (r_s / R ^ 3) by ring]
  have hE := einsteinTensor_sphericalStarMetric hζ_pos hζ_diff hζ'_diff hψ_diff hψ_lt hx
  dsimp only at hE
  rw [← interiorStarMetric_eq_sphericalStarMetric hR.ne'] at hE
  set r := x 1 with hr_def
  have hr_mem : r ∈ Ioo 0 R := ⟨hx.1, hx.2.1⟩
  have hrad_r : 0 < starRadicand r_s R r := hrad_pos r hr_mem
  have hW_r : 0 < starW r_s R r := Real.sqrt_pos.mpr hrad_r
  have hH_r : 0 < starH r_s R r := hζ_pos r hr_mem
  have hWsq : starW r_s R r ^ 2 = starRadicand r_s R r := Real.sq_sqrt hrad_r.le
  have h1r2 : 1 - r ^ 2 * (r_s / R ^ 3) = starRadicand r_s R r := by
    unfold starRadicand
    ring
  have hdψ : deriv (fun _ : ℝ => r_s / R ^ 3) r = 0 := deriv_const r _
  have hdζ : deriv (starH r_s R) r = r_s * r / (2 * R ^ 3 * starW r_s R r) :=
    (hasDerivAt_starH hR.ne' hrad_r).2.deriv
  have hflux_const : buchdahlFlux (fun _ => r_s / R ^ 3) (starH r_s R) =ᶠ[𝓝 r]
      fun _ => r_s / (2 * R ^ 3) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr_mem] with s hs
    have hs_rad := hrad_pos s hs
    have hs_W : 0 < starW r_s R s := Real.sqrt_pos.mpr hs_rad
    unfold buchdahlFlux
    rw [(hasDerivAt_starH hR.ne' hs_rad).2.deriv,
      show 1 - s ^ 2 * (r_s / R ^ 3) = starRadicand r_s R s by unfold starRadicand; ring]
    change starW r_s R s / s * (r_s * s / (2 * R ^ 3 * starW r_s R s)) = r_s / (2 * R ^ 3)
    field_simp [hs.1.ne', hs_W.ne', hR.ne']
  have hdflux : deriv (buchdahlFlux (fun _ => r_s / R ^ 3) (starH r_s R)) r = 0 := by
    rw [hflux_const.deriv_eq, deriv_const]
  have hG00 : einsteinTensor (interiorStarMetric r_s R) x 0 0 =
      (3 * r_s / R ^ 3) * interiorStarA r_s R r := by
    have h0 := hE.2.1
    rw [hdψ] at h0
    unfold interiorStarA
    linarith [h0, show (3 * (r_s / R ^ 3) + r * 0) * starH r_s R r ^ 2 =
      3 * r_s / R ^ 3 * starH r_s R r ^ 2 by ring]
  have hinv_m : (interiorStarMetric r_s R x)⁻¹ =
      staticSphericalMetricInv (interiorStarA r_s R) (interiorStarB r_s R) x :=
    staticSphericalMetric_inv (r_ne := hx.1.ne')
      (s_ne := (Real.sin_pos_of_pos_of_lt_pi hx.2.2.1 hx.2.2.2).ne')
      (A_ne := pow_ne_zero 2 hH_r.ne') (B_ne := inv_ne_zero hrad_r.ne')
  have hr11 : raise (interiorStarMetric r_s R)
      (einsteinTensor (interiorStarMetric r_s R)) x 1 1 =
      starRadicand r_s R r * einsteinTensor (interiorStarMetric r_s R) x 1 1 := by
    unfold raise
    rw [hinv_m, Matrix.mul_apply, Fin.sum_univ_four]
    simp only [staticSphericalMetricInv, Matrix.diagonal_apply, Fin.reduceEq, ite_true, ite_false,
      zero_mul, add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, ← hr_def]
    unfold interiorStarB
    rw [inv_inv]
  have hr22 : raise (interiorStarMetric r_s R)
      (einsteinTensor (interiorStarMetric r_s R)) x 2 2 =
      (r ^ 2)⁻¹ * einsteinTensor (interiorStarMetric r_s R) x 2 2 := by
    unfold raise
    rw [hinv_m, Matrix.mul_apply, Fin.sum_univ_four]
    simp only [staticSphericalMetricInv, Matrix.diagonal_apply, Fin.reduceEq, ite_true, ite_false,
      zero_mul, add_zero, zero_add, Matrix.cons_val, ← hr_def]
  have hG11_mixed : raise (interiorStarMetric r_s R)
      (einsteinTensor (interiorStarMetric r_s R)) x 1 1 =
      (3 * r_s / R ^ 3) * interiorPressureRatio r_s R r := by
    have h1 := hE.2.2.1
    rw [h1r2, hdζ] at h1
    apply mul_left_cancel₀ (mul_ne_zero hx.1.ne' hH_r.ne')
    rw [h1]
    have hden : 3 * Real.sqrt (1 - r_s / R) - starW r_s R r ≠ 0 := by
      unfold starH at hH_r
      linarith
    unfold interiorPressureRatio starH
    rw [← hWsq]
    set wR := Real.sqrt (1 - r_s / R)
    field_simp [hR.ne', hW_r.ne', hden]
    ring
  have hG11_eq_22 : raise (interiorStarMetric r_s R)
      (einsteinTensor (interiorStarMetric r_s R)) x 1 1 =
      raise (interiorStarMetric r_s R)
        (einsteinTensor (interiorStarMetric r_s R)) x 2 2 := by
    have h2 := hE.2.2.2.1
    rw [hdflux, hdψ] at h2
    have hz : starH r_s R r * (raise (interiorStarMetric r_s R)
        (einsteinTensor (interiorStarMetric r_s R)) x 1 1 -
        raise (interiorStarMetric r_s R)
          (einsteinTensor (interiorStarMetric r_s R)) x 2 2) = 0 := by
      linarith
    have hsub := (mul_eq_zero.mp hz).resolve_left hH_r.ne'
    linarith
  have hG11 : einsteinTensor (interiorStarMetric r_s R) x 1 1 =
      (3 * r_s / R ^ 3) * interiorPressureRatio r_s R r * interiorStarB r_s R r := by
    rw [hr11] at hG11_mixed
    unfold interiorStarB
    have hmul := congrArg (fun t => t * (starRadicand r_s R r)⁻¹) hG11_mixed
    simpa [mul_comm, mul_left_comm, mul_assoc, hrad_r.ne'] using hmul
  have hG22 : einsteinTensor (interiorStarMetric r_s R) x 2 2 =
      (3 * r_s / R ^ 3) * interiorPressureRatio r_s R r * r ^ 2 := by
    rw [hr22] at hG11_eq_22
    have hmul := congrArg (fun t => r ^ 2 * t) hG11_eq_22.symm
    have hL : r ^ 2 * ((r ^ 2)⁻¹ * einsteinTensor (interiorStarMetric r_s R) x 2 2) =
        einsteinTensor (interiorStarMetric r_s R) x 2 2 := by
      have hr0 : r ≠ 0 := hx.1.ne'
      field_simp [hr0]
    rw [hL, hG11_mixed] at hmul
    linarith
  have hG33 : einsteinTensor (interiorStarMetric r_s R) x 3 3 =
      (3 * r_s / R ^ 3) * interiorPressureRatio r_s R r * (r ^ 2 * Real.sin (x 2) ^ 2) := by
    rw [hE.2.2.2.2.1, hG22]
    ring
  have hkap : 3 * r_s / R ^ 3 = (8 * Real.pi * G / c ^ 4) * (ρ₀ * c ^ 2) :=
    cd_three_rs_div_R3 hR.ne' hc.ne'
  have hT := interiorStarStressEnergy_eq_diagonal hG hρ hR hc hbuch hx
  rw [hT]
  ext a b
  by_cases hab : a = b
  · subst hab
    fin_cases a
    · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq]
      change einsteinTensor (interiorStarMetric r_s R) x 0 0 =
        8 * Real.pi * G / c ^ 4 * (ρ₀ * c ^ 2 * interiorStarA r_s R r)
      rw [hG00, hkap]
      ring
    · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq]
      change einsteinTensor (interiorStarMetric r_s R) x 1 1 =
        8 * Real.pi * G / c ^ 4 * (interiorStarPressure G ρ₀ R c r * interiorStarB r_s R r)
      rw [hG11, hkap]
      unfold interiorStarPressure
      rw [← hrs_def]
      ring
    · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq]
      change einsteinTensor (interiorStarMetric r_s R) x 2 2 =
        8 * Real.pi * G / c ^ 4 * (interiorStarPressure G ρ₀ R c r * r ^ 2)
      rw [hG22, hkap]
      unfold interiorStarPressure
      rw [← hrs_def]
      ring
    · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq]
      change einsteinTensor (interiorStarMetric r_s R) x 3 3 =
        8 * Real.pi * G / c ^ 4 *
          (interiorStarPressure G ρ₀ R c r * (r ^ 2 * Real.sin (x 2) ^ 2))
      rw [hG33, hkap]
      unfold interiorStarPressure
      rw [← hrs_def]
      ring
  · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_ne _ hab, mul_zero]
    exact hE.2.2.2.2.2 a b hab

theorem interiorStar_scalarCurvature {G ρ₀ R c : ℝ}
    (hG : 0 < G) (hρ : 0 < ρ₀) (hR : 0 < R) (hc : 0 < c)
    (hbuch : starCompactness G (starEnclosedMass ρ₀ R) R c < 8 / 9) :
    ∀ x ∈ U_int R,
      scalarCurvature
          (interiorStarMetric (constantDensitySchwarzschildRadius G ρ₀ R c) R) x =
        (8 * Real.pi * G / c ^ 4) *
          (ρ₀ * c ^ 2 - 3 * interiorStarPressure G ρ₀ R c (x 1)) := by
  intro x hx
  set r_s := constantDensitySchwarzschildRadius G ρ₀ R c with hrs_def
  have hr_s0 : 0 ≤ r_s := (cd_rs_pos hG hρ hR hc).le
  have hr_s : r_s < (8 / 9) * R := cd_rs_lt_eight_ninths hR hc hbuch
  have hr_sR : r_s < R := by linarith
  have hg := interiorStar_isMetricOn hr_s0 hr_s
  have hE := interiorStar_solves_einstein hG hρ hR hc hbuch x hx
  rw [← hrs_def] at hE
  have htr : ∑ d : Fin 4, ((interiorStarMetric r_s R x)⁻¹ *
      einsteinTensor (interiorStarMetric r_s R) x) d d =
      ∑ d : Fin 4, ((interiorStarMetric r_s R x)⁻¹ *
        ((8 * Real.pi * G / c ^ 4) • interiorStarStressEnergy G ρ₀ R c x)) d d := by
    rw [hE]
  have hLHS : ∑ d : Fin 4, ((interiorStarMetric r_s R x)⁻¹ *
      einsteinTensor (interiorStarMetric r_s R) x) d d =
      -scalarCurvature (interiorStarMetric r_s R) x := by
    unfold einsteinTensor
    simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.sum_sub_distrib]
    have hsc : ∑ d : Fin 4, ((interiorStarMetric r_s R x)⁻¹ *
        ricciMatrix (interiorStarMetric r_s R) x) d d =
        scalarCurvature (interiorStarMetric r_s R) x := (scalarCurvature_eq hg hx).symm
    have hmg : ∑ d : Fin 4, (scalarCurvature (interiorStarMetric r_s R) x / 2) *
        ((interiorStarMetric r_s R x)⁻¹ * interiorStarMetric r_s R x) d d =
        2 * scalarCurvature (interiorStarMetric r_s R) x := by
      rw [hg.inv_mul hx]
      simp
      ring
    rw [hsc, hmg]
    ring
  have hrad : 0 < starRadicand r_s R (x 1) :=
    starRadicand_pos_of_le hr_s0 hr_sR hx.1.le hx.2.1.le
  have hH : 0 < starH r_s R (x 1) := starH_pos_of_le hr_s0 hr_s hx.1.le hx.2.1.le
  have hs0 : 0 < Real.sin (x 2) := Real.sin_pos_of_pos_of_lt_pi hx.2.2.1 hx.2.2.2
  have hinv_m : (interiorStarMetric r_s R x)⁻¹ =
      staticSphericalMetricInv (interiorStarA r_s R) (interiorStarB r_s R) x :=
    staticSphericalMetric_inv (r_ne := hx.1.ne') (s_ne := hs0.ne')
      (A_ne := pow_ne_zero 2 hH.ne') (B_ne := inv_ne_zero hrad.ne')
  have hT := interiorStarStressEnergy_eq_diagonal hG hρ hR hc hbuch hx
  have hRHS : ∑ d : Fin 4, ((interiorStarMetric r_s R x)⁻¹ *
      ((8 * Real.pi * G / c ^ 4) • interiorStarStressEnergy G ρ₀ R c x)) d d =
      (8 * Real.pi * G / c ^ 4) *
        (-(ρ₀ * c ^ 2) + 3 * interiorStarPressure G ρ₀ R c (x 1)) := by
    rw [Matrix.mul_smul, hinv_m, hT]
    unfold staticSphericalMetricInv
    rw [Matrix.diagonal_mul_diagonal]
    simp only [Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four, Matrix.diagonal_apply_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hA0 : interiorStarA r_s R (x 1) ≠ 0 := pow_ne_zero 2 hH.ne'
    have hB0 : interiorStarB r_s R (x 1) ≠ 0 := inv_ne_zero hrad.ne'
    field_simp [hA0, hB0, hx.1.ne', hs0.ne', (pow_pos hc 4).ne']
    ring
  rw [hLHS, hRHS] at htr
  linarith

theorem interiorStar_stressEnergy_divergence_eq_zero {G ρ₀ R c : ℝ}
    (hG : 0 < G) (hρ : 0 < ρ₀) (hR : 0 < R) (hc : 0 < c)
    (hbuch : starCompactness G (starEnclosedMass ρ₀ R) R c < 8 / 9) :
    ∀ x ∈ U_int R, ∀ e : Fin 4,
      divergence
        (interiorStarMetric (constantDensitySchwarzschildRadius G ρ₀ R c) R)
        (interiorStarStressEnergy G ρ₀ R c) e x = 0 := by
  have hr_s0 : 0 ≤ constantDensitySchwarzschildRadius G ρ₀ R c :=
    (cd_rs_pos hG hρ hR hc).le
  have hr_s : constantDensitySchwarzschildRadius G ρ₀ R c < (8 / 9) * R :=
    cd_rs_lt_eight_ninths hR hc hbuch
  have hkap : (8 * Real.pi * G / c ^ 4) ≠ 0 :=
    (div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hG) (pow_pos hc 4)).ne'
  refine conservation_of_einstein_equation (Λ := 0) (interiorStar_isMetricOn hr_s0 hr_s) hkap ?_
  intro x hx
  have hE := interiorStar_solves_einstein hG hρ hR hc hbuch x hx
  unfold einsteinTensor at hE
  rw [zero_smul, add_zero]
  exact hE

seal ricciMatrix scalarCurvature in
theorem interiorStar_satisfies_clausius {G ρ₀ R ħ : ℝ}
    (hG : 0 < G) (hρ : 0 < ρ₀) (hR : 0 < R) (hħ : 0 < ħ)
    (hbuch : starCompactness G (starEnclosedMass ρ₀ R) R 1 < 8 / 9) :
    ClausiusOnEveryLocalHorizon
      (interiorStarMetric (constantDensitySchwarzschildRadius G ρ₀ R 1) R)
      (interiorStarStressEnergy G ρ₀ R 1) (U_int R) ħ (1 / (4 * G * ħ)) := by
  have hr_s0 : 0 ≤ constantDensitySchwarzschildRadius G ρ₀ R 1 :=
    (cd_rs_pos hG hρ hR one_pos).le
  have hr_s : constantDensitySchwarzschildRadius G ρ₀ R 1 < (8 / 9) * R :=
    cd_rs_lt_eight_ninths hR one_pos hbuch
  have hsm := interiorStarStressEnergy_smooth_and_symm hG hρ hR one_pos hbuch
  have hiff := einstein_equation_iff_clausius_and_conservation
    (g := interiorStarMetric (constantDensitySchwarzschildRadius G ρ₀ R 1) R)
    (T := interiorStarStressEnergy G ρ₀ R 1) (U := U_int R)
    (interiorStar_isMetricOn hr_s0 hr_s) (isPreconnected_U_int R)
    (fun x hx => interiorStar_isLorentzianAt hr_s0 hr_s hx)
    hsm.1 hsm.2 hħ hG
  refine (hiff.mp ⟨0, fun x hx => ?_⟩).1
  have hE := interiorStar_solves_einstein hG hρ hR one_pos hbuch x hx
  unfold einsteinTensor at hE
  rw [one_pow, div_one] at hE
  rw [zero_smul, add_zero]
  exact hE

end InteriorMatterAndEinstein

section TOVAndPressureProfile

theorem interiorStarPressure_solves_tov {G ρ₀ R c : ℝ}
    (hG : 0 < G) (hρ : 0 < ρ₀) (hR : 0 < R) (hc : 0 < c)
    (hbuch : starCompactness G (starEnclosedMass ρ₀ R) R c < 8 / 9)
    {r : ℝ} (hr : r ∈ Ioo 0 R) :
    HasDerivAt (interiorStarPressure G ρ₀ R c)
      (tovRHS G ρ₀ c r (interiorStarPressure G ρ₀ R c r)) r := by
  set r_s := constantDensitySchwarzschildRadius G ρ₀ R c with hrs_def
  have hr_s0 : 0 ≤ r_s := (cd_rs_pos hG hρ hR hc).le
  have hr_s : r_s < (8 / 9) * R := cd_rs_lt_eight_ninths hR hc hbuch
  have hr_sR : r_s < R := by linarith
  have hrad : 0 < starRadicand r_s R r := starRadicand_pos_of_le hr_s0 hr_sR hr.1.le hr.2.le
  have hW : 0 < starW r_s R r := Real.sqrt_pos.mpr hrad
  have hWsq : starW r_s R r ^ 2 = starRadicand r_s R r := Real.sq_sqrt hrad.le
  have hH : 0 < starH r_s R r := starH_pos_of_le hr_s0 hr_s hr.1.le hr.2.le
  have hden : 3 * Real.sqrt (1 - r_s / R) - starW r_s R r ≠ 0 := by
    unfold starH at hH
    linarith
  have hWd := (hasDerivAt_starW hR.ne' hrad).2
  have hnum := hWd.sub_const (Real.sqrt (1 - r_s / R))
  have hdend := hWd.const_sub (3 * Real.sqrt (1 - r_s / R))
  have hq : HasDerivAt (interiorStarPressure G ρ₀ R c) _ r :=
    (hnum.fun_div hdend hden).const_mul (ρ₀ * c ^ 2)
  refine hq.congr_deriv ?_
  have h2gm : 2 * G * starEnclosedMass ρ₀ r / c ^ 2 = r_s * r ^ 3 / R ^ 3 := by
    rw [hrs_def, cd_rs_eq hc.ne']
    unfold starEnclosedMass
    field_simp [hR.ne', hc.ne']
    ring
  have hrad_r : r - 2 * G * starEnclosedMass ρ₀ r / c ^ 2 = r * starRadicand r_s R r := by
    rw [h2gm]
    unfold starRadicand
    ring
  have hgm : G * starEnclosedMass ρ₀ r / c ^ 2 = r_s * r ^ 3 / (2 * R ^ 3) := by
    have h1 := congrArg (fun t => t / 2) h2gm
    linarith [h1, show 2 * G * starEnclosedMass ρ₀ r / c ^ 2 / 2 =
      G * starEnclosedMass ρ₀ r / c ^ 2 by ring,
      show r_s * r ^ 3 / R ^ 3 / 2 = r_s * r ^ 3 / (2 * R ^ 3) by ring]
  have h4pi : 4 * Real.pi * G * r ^ 3 / c ^ 4 * (ρ₀ * c ^ 2) =
      3 * r_s * r ^ 3 / (2 * R ^ 3) := by
    rw [hrs_def, cd_rs_eq hc.ne']
    field_simp [hR.ne', (pow_pos hc 4).ne']
    ring
  unfold tovRHS interiorStarPressure interiorPressureRatio
  rw [← hrs_def, hrad_r, hgm]
  have h4pi' : 4 * Real.pi * G * r ^ 3 *
      (ρ₀ * c ^ 2 * ((starW r_s R r - Real.sqrt (1 - r_s / R)) /
        (3 * Real.sqrt (1 - r_s / R) - starW r_s R r))) / c ^ 4 =
      (3 * r_s * r ^ 3 / (2 * R ^ 3)) *
        ((starW r_s R r - Real.sqrt (1 - r_s / R)) /
          (3 * Real.sqrt (1 - r_s / R) - starW r_s R r)) := by
    rw [← h4pi]
    ring
  rw [h4pi', ← hWsq]
  set wR := Real.sqrt (1 - r_s / R)
  field_simp [hr.1.ne', hR.ne', hW.ne', hden, (pow_pos hc 2).ne']
  ring

theorem interiorStarPressure_profile {G ρ₀ R c : ℝ}
    (hG : 0 < G) (hρ : 0 < ρ₀) (hR : 0 < R) (hc : 0 < c)
    (hbuch : starCompactness G (starEnclosedMass ρ₀ R) R c < 8 / 9) :
    interiorStarPressure G ρ₀ R c R = 0 ∧
    HasDerivAt (interiorStarPressure G ρ₀ R c) 0 0 ∧
    (∀ r ∈ Ico 0 R, 0 < interiorStarPressure G ρ₀ R c r) ∧
    StrictAntiOn (interiorStarPressure G ρ₀ R c) (Icc 0 R) ∧
    (∀ r ∈ Icc 0 R,
      0 < ρ₀ * c ^ 2 + interiorStarPressure G ρ₀ R c r ∧
      0 < ρ₀ * c ^ 2 + 3 * interiorStarPressure G ρ₀ R c r) := by
  set r_s := constantDensitySchwarzschildRadius G ρ₀ R c with hrs_def
  have hr_spos : 0 < r_s := cd_rs_pos hG hρ hR hc
  have hr_s0 : 0 ≤ r_s := hr_spos.le
  have hr_s : r_s < (8 / 9) * R := cd_rs_lt_eight_ninths hR hc hbuch
  have hr_sR : r_s < R := by linarith
  have hε : 0 < ρ₀ * c ^ 2 := mul_pos hρ (pow_pos hc 2)
  have hpR : interiorStarPressure G ρ₀ R c R = 0 := by
    unfold interiorStarPressure interiorPressureRatio
    rw [← hrs_def, starW, starRadicand_at_R hR.ne', sub_self, zero_div, mul_zero]
  have hp0d : HasDerivAt (interiorStarPressure G ρ₀ R c) 0 0 := by
    have hrad0 : 0 < starRadicand r_s R 0 := by
      rw [starRadicand_at_zero]
      exact one_pos
    have hH0 : 0 < starH r_s R 0 := starH_pos_of_le hr_s0 hr_s le_rfl hR.le
    have hden0 : 3 * Real.sqrt (1 - r_s / R) - starW r_s R 0 ≠ 0 := by
      unfold starH at hH0
      linarith
    have hWd0 : HasDerivAt (starW r_s R) 0 0 := by
      simpa using (hasDerivAt_starW hR.ne' hrad0).2
    have hq : HasDerivAt (interiorStarPressure G ρ₀ R c) _ 0 :=
      ((hWd0.sub_const (Real.sqrt (1 - r_s / R))).fun_div
        (hWd0.const_sub (3 * Real.sqrt (1 - r_s / R))) hden0).const_mul (ρ₀ * c ^ 2)
    simpa using hq
  have hp_pos : ∀ r ∈ Ico 0 R, 0 < interiorStarPressure G ρ₀ R c r := by
    intro r hr
    have hH : 0 < starH r_s R r := starH_pos_of_le hr_s0 hr_s hr.1 hr.2.le
    have hden : 0 < 3 * Real.sqrt (1 - r_s / R) - starW r_s R r := by
      unfold starH at hH
      linarith
    have hlt : 1 - r_s / R < starRadicand r_s R r := by
      have hr2 : r ^ 2 < R ^ 2 := by nlinarith [hr.1, hr.2]
      have hmul : r_s * r ^ 2 < r_s * R ^ 2 := mul_lt_mul_of_pos_left hr2 hr_spos
      have hdiv : r_s * r ^ 2 / R ^ 3 < r_s / R := by
        rw [div_lt_div_iff₀ (pow_pos hR 3) hR]
        nlinarith
      unfold starRadicand
      linarith
    have hWgt : Real.sqrt (1 - r_s / R) < starW r_s R r :=
      Real.sqrt_lt_sqrt (one_sub_div_pos_of_lt hR hr_sR).le hlt
    unfold interiorStarPressure interiorPressureRatio
    rw [← hrs_def]
    exact mul_pos hε (div_pos (sub_pos.mpr hWgt) hden)
  have hp_nonneg : ∀ r ∈ Icc 0 R, 0 ≤ interiorStarPressure G ρ₀ R c r := by
    intro r hr
    rcases eq_or_lt_of_le hr.2 with rfl | hlt
    · rw [hpR]
    · exact (hp_pos r ⟨hr.1, hlt⟩).le
  have hp_anti : StrictAntiOn (interiorStarPressure G ρ₀ R c) (Icc 0 R) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 R) ?_ ?_
    · unfold interiorStarPressure interiorPressureRatio
      rw [← hrs_def]
      have hWcont : ContinuousOn (starW r_s R) (Icc 0 R) := by
        unfold starW starRadicand
        fun_prop
      exact continuousOn_const.mul ((hWcont.sub continuousOn_const).div
        (continuousOn_const.sub hWcont) fun r hr => by
          have hH := starH_pos_of_le hr_s0 hr_s hr.1 hr.2
          unfold starH at hH
          exact (by linarith : 0 < 3 * Real.sqrt (1 - r_s / R) - starW r_s R r).ne')
    · intro r hr
      rw [interior_Icc] at hr
      rw [(interiorStarPressure_solves_tov hG hρ hR hc hbuch hr).deriv]
      unfold tovRHS
      have hp_r : 0 < interiorStarPressure G ρ₀ R c r := hp_pos r ⟨hr.1.le, hr.2⟩
      have hnum : 0 < (ρ₀ * c ^ 2 + interiorStarPressure G ρ₀ R c r) *
          (G * starEnclosedMass ρ₀ r / c ^ 2 +
            4 * Real.pi * G * r ^ 3 * interiorStarPressure G ρ₀ R c r / c ^ 4) := by
        have hm : 0 < starEnclosedMass ρ₀ r := by
          unfold starEnclosedMass
          have := Real.pi_pos
          have := hr.1
          positivity
        have hpi := Real.pi_pos
        have := hr.1
        have := pow_pos hc 2
        have := pow_pos hc 4
        positivity
      have h2gm : 2 * G * starEnclosedMass ρ₀ r / c ^ 2 = r_s * r ^ 3 / R ^ 3 := by
        rw [hrs_def, cd_rs_eq hc.ne']
        unfold starEnclosedMass
        field_simp [hR.ne', hc.ne']
        ring
      have hden : 0 < r * (r - 2 * G * starEnclosedMass ρ₀ r / c ^ 2) := by
        rw [h2gm, show r - r_s * r ^ 3 / R ^ 3 = r * starRadicand r_s R r by
          unfold starRadicand; ring]
        have hrad := starRadicand_pos_of_le hr_s0 hr_sR hr.1.le hr.2.le
        exact mul_pos hr.1 (mul_pos hr.1 hrad)
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hden
  refine ⟨hpR, hp0d, hp_pos, hp_anti, fun r hr => ⟨?_, ?_⟩⟩
  · linarith [hp_nonneg r hr]
  · linarith [hp_nonneg r hr]

theorem interiorStar_central_pressure_dominant_energy_iff {G ρ₀ R c : ℝ}
    (hG : 0 < G) (hρ : 0 < ρ₀) (hR : 0 < R) (hc : 0 < c)
    (hbuch : starCompactness G (starEnclosedMass ρ₀ R) R c < 8 / 9) :
    interiorStarPressure G ρ₀ R c 0 ≤ ρ₀ * c ^ 2 ↔
      starCompactness G (starEnclosedMass ρ₀ R) R c ≤ 3 / 4 := by
  set r_s := constantDensitySchwarzschildRadius G ρ₀ R c with hrs_def
  have hr_s0 : 0 ≤ r_s := (cd_rs_pos hG hρ hR hc).le
  have hr_s : r_s < (8 / 9) * R := cd_rs_lt_eight_ninths hR hc hbuch
  have hr_sR : r_s < R := by linarith
  have hε : 0 < ρ₀ * c ^ 2 := mul_pos hρ (pow_pos hc 2)
  have h3 := (three_sqrt_gt_one_of_lt hr_s0 hr_s).2.2
  have hden : 0 < 3 * Real.sqrt (1 - r_s / R) - 1 := by linarith
  have hsub : 0 < 1 - r_s / R := one_sub_div_pos_of_lt hR hr_sR
  have hu : r_s / R = starCompactness G (starEnclosedMass ρ₀ R) R c :=
    cd_rs_div_R_eq hR.ne' hc.ne'
  unfold interiorStarPressure interiorPressureRatio
  rw [← hrs_def, starW_at_zero, ← hu]
  have hmul : ρ₀ * c ^ 2 * ((1 - Real.sqrt (1 - r_s / R)) /
      (3 * Real.sqrt (1 - r_s / R) - 1)) ≤ ρ₀ * c ^ 2 ↔
      (1 - Real.sqrt (1 - r_s / R)) / (3 * Real.sqrt (1 - r_s / R) - 1) ≤ 1 := by
    constructor
    · intro h
      exact le_of_mul_le_mul_left (by simpa only [mul_one] using h) hε
    · intro h
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h hε.le
  rw [hmul, div_le_one hden]
  have hsq : Real.sqrt (1 - r_s / R) ^ 2 = 1 - r_s / R := Real.sq_sqrt hsub.le
  constructor
  · intro h
    have hhalf : (1 / 2 : ℝ) ≤ Real.sqrt (1 - r_s / R) := by linarith
    nlinarith
  · intro h
    have hq : (1 / 4 : ℝ) ≤ Real.sqrt (1 - r_s / R) ^ 2 := by linarith
    nlinarith [Real.sqrt_nonneg (1 - r_s / R)]

theorem constantDensity_tov_unique_and_compactness_bound {G ρ₀ R c : ℝ} {p : ℝ → ℝ}
    (hG : 0 < G) (hρ : 0 < ρ₀) (hR : 0 < R) (hc : 0 < c)
    (hlt1 : starCompactness G (starEnclosedMass ρ₀ R) R c < 1)
    (hp_cont : ContinuousOn p (Icc 0 R))
    (hp_nonneg : ∀ r ∈ Icc 0 R, 0 ≤ p r)
    (hp_R : p R = 0)
    (hp_tov : ∀ r ∈ Ioo 0 R, HasDerivAt p (tovRHS G ρ₀ c r (p r)) r) :
    starCompactness G (starEnclosedMass ρ₀ R) R c < 8 / 9 ∧
    ∀ r ∈ Icc 0 R, p r = interiorStarPressure G ρ₀ R c r := by
  set r_s := constantDensitySchwarzschildRadius G ρ₀ R c with hrs_def
  have hr_spos : 0 < r_s := cd_rs_pos hG hρ hR hc
  have hr_s0 : 0 ≤ r_s := hr_spos.le
  have hr_sR : r_s < R := cd_rs_lt_R hR hc hlt1
  have hε : 0 < ρ₀ * c ^ 2 := mul_pos hρ (pow_pos hc 2)
  let Q : ℝ → ℝ := fun r =>
    starW r_s R r * (ρ₀ * c ^ 2 + p r) / (ρ₀ * c ^ 2 + 3 * p r)
  have hQ_cont : ContinuousOn Q (Icc 0 R) := by
    have hWcont : ContinuousOn (starW r_s R) (Icc 0 R) := by
      unfold starW starRadicand
      fun_prop
    exact (hWcont.mul (continuousOn_const.add hp_cont)).div
      (continuousOn_const.add (continuousOn_const.mul hp_cont))
      fun r hr => (by linarith [hp_nonneg r hr] : 0 < ρ₀ * c ^ 2 + 3 * p r).ne'
  have hQ_deriv : ∀ r ∈ Ioo 0 R, HasDerivAt Q 0 r := by
    intro r hr
    have hrad : 0 < starRadicand r_s R r := starRadicand_pos_of_le hr_s0 hr_sR hr.1.le hr.2.le
    have hW : 0 < starW r_s R r := Real.sqrt_pos.mpr hrad
    have hWsq : starW r_s R r ^ 2 = starRadicand r_s R r := Real.sq_sqrt hrad.le
    have hp_r0 : 0 ≤ p r := hp_nonneg r ⟨hr.1.le, hr.2.le⟩
    have hden_pos : 0 < ρ₀ * c ^ 2 + 3 * p r := by linarith
    have hWd := (hasDerivAt_starW hR.ne' hrad).2
    have hpd := hp_tov r hr
    have hnum := hWd.fun_mul (hpd.const_add (ρ₀ * c ^ 2))
    have hdend := (hpd.const_mul 3).const_add (ρ₀ * c ^ 2)
    have hq := hnum.fun_div hdend hden_pos.ne'
    refine hq.congr_deriv ?_
    have h2gm : 2 * G * starEnclosedMass ρ₀ r / c ^ 2 = r_s * r ^ 3 / R ^ 3 := by
      rw [hrs_def, cd_rs_eq hc.ne']
      unfold starEnclosedMass
      field_simp [hR.ne', hc.ne']
      ring
    have hrad_r : r - 2 * G * starEnclosedMass ρ₀ r / c ^ 2 = r * starRadicand r_s R r := by
      rw [h2gm]
      unfold starRadicand
      ring
    have hgm : G * starEnclosedMass ρ₀ r / c ^ 2 = r_s * r ^ 3 / (2 * R ^ 3) := by
      have h1 := congrArg (fun t => t / 2) h2gm
      linarith [h1, show 2 * G * starEnclosedMass ρ₀ r / c ^ 2 / 2 =
        G * starEnclosedMass ρ₀ r / c ^ 2 by ring,
        show r_s * r ^ 3 / R ^ 3 / 2 = r_s * r ^ 3 / (2 * R ^ 3) by ring]
    have h4pi : 4 * Real.pi * G * r ^ 3 * p r / c ^ 4 =
        3 * r_s * r ^ 3 * p r / (2 * R ^ 3 * (ρ₀ * c ^ 2)) := by
      rw [hrs_def, cd_rs_eq hc.ne']
      field_simp [hR.ne', hρ.ne', (pow_pos hc 4).ne']
      ring
    unfold tovRHS
    rw [hrad_r, hgm, h4pi, ← hWsq]
    field_simp [hr.1.ne', hR.ne', hW.ne', hden_pos.ne', hε.ne']
    ring
  have hQ_diff : DifferentiableOn ℝ Q (interior (Icc 0 R)) := by
    rw [interior_Icc]
    exact fun r hr => (hQ_deriv r hr).differentiableAt.differentiableWithinAt
  have hQ_mono : MonotoneOn Q (Icc 0 R) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 R) hQ_cont hQ_diff fun r hr => by
      rw [interior_Icc] at hr
      rw [(hQ_deriv r hr).deriv]
  have hQ_anti : AntitoneOn Q (Icc 0 R) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 R) hQ_cont hQ_diff fun r hr => by
      rw [interior_Icc] at hr
      rw [(hQ_deriv r hr).deriv]
  have hQ_eq : ∀ r ∈ Icc 0 R, Q r = Real.sqrt (1 - r_s / R) := by
    intro r hr
    have hRmem : R ∈ Icc 0 R := ⟨hR.le, le_rfl⟩
    have hle : Q r ≤ Q R := hQ_mono hr hRmem hr.2
    have hge : Q R ≤ Q r := hQ_anti hr hRmem hr.2
    have hQR : Q R = Real.sqrt (1 - r_s / R) := by
      dsimp only [Q]
      rw [starW, starRadicand_at_R hR.ne', hp_R, add_zero, mul_zero, add_zero]
      field_simp [hε.ne']
    linarith
  have hQ0 : Q 0 = Real.sqrt (1 - r_s / R) := hQ_eq 0 ⟨le_rfl, hR.le⟩
  have h3gt1 : 1 < 3 * Real.sqrt (1 - r_s / R) := by
    have hp0 : 0 ≤ p 0 := hp_nonneg 0 ⟨le_rfl, hR.le⟩
    have hden0 : 0 < ρ₀ * c ^ 2 + 3 * p 0 := by linarith
    dsimp only [Q] at hQ0
    rw [starW_at_zero, one_mul] at hQ0
    have hmul : Real.sqrt (1 - r_s / R) * (ρ₀ * c ^ 2 + 3 * p 0) = ρ₀ * c ^ 2 + p 0 := by
      rw [← hQ0]
      field_simp [hden0.ne']
    have hpos : 0 < (3 * Real.sqrt (1 - r_s / R) - 1) * (ρ₀ * c ^ 2 + 3 * p 0) := by
      linarith
    nlinarith
  have hsub : 0 < 1 - r_s / R := one_sub_div_pos_of_lt hR hr_sR
  have hbuch_rs : r_s / R < 8 / 9 := by
    have hsq : 1 < (3 * Real.sqrt (1 - r_s / R)) ^ 2 := by nlinarith
    rw [mul_pow, Real.sq_sqrt hsub.le] at hsq
    linarith
  have hbuch : starCompactness G (starEnclosedMass ρ₀ R) R c < 8 / 9 := by
    rw [← cd_rs_div_R_eq hR.ne' hc.ne']
    exact hbuch_rs
  refine ⟨hbuch, fun r hr => ?_⟩
  have hQr := hQ_eq r hr
  have hpr0 : 0 ≤ p r := hp_nonneg r hr
  have hdenp : 0 < ρ₀ * c ^ 2 + 3 * p r := by linarith
  have hdenW : 0 < 3 * Real.sqrt (1 - r_s / R) - starW r_s R r := by
    have hWle := starW_le_one (r := r) hR hr_s0
    linarith
  dsimp only [Q] at hQr
  have hmul : starW r_s R r * (ρ₀ * c ^ 2 + p r) =
      Real.sqrt (1 - r_s / R) * (ρ₀ * c ^ 2 + 3 * p r) := by
    rw [← hQr]
    field_simp [hdenp.ne']
  unfold interiorStarPressure interiorPressureRatio
  rw [← hrs_def]
  set wR := Real.sqrt (1 - r_s / R)
  apply mul_left_cancel₀ hdenW.ne'
  field_simp [hdenW.ne']
  linear_combination -hmul

end TOVAndPressureProfile

section BoundaryJunction

theorem interiorStar_matches_schwarzschild_at_boundary {r_s R : ℝ}
    (hr_s0 : 0 ≤ r_s) (hr_s : r_s < (8 / 9) * R) :
    (∀ x : Coordinates, x 1 = R →
      interiorStarMetric r_s R x = schwarzschildMetric r_s x) ∧
    0 < R ∧
    HasDerivAt (interiorStarA r_s R) (r_s / R ^ 2) R ∧
    HasDerivAt (schwarzschildF r_s) (r_s / R ^ 2) R ∧
    deriv (interiorStarA r_s R) R = deriv (schwarzschildF r_s) R ∧
    (∀ θ : ℝ,
      sphericalHypersurfaceExtrinsic (interiorStarA r_s R) (interiorStarB r_s R) R θ =
        sphericalHypersurfaceExtrinsic (schwarzschildF r_s) (schwarzschildGrr r_s) R θ) := by
  have hR : 0 < R := by linarith
  have hr_sR : r_s < R := by linarith
  have hsub : 0 < 1 - r_s / R := one_sub_div_pos_of_lt hR hr_sR
  have hradR : 0 < starRadicand r_s R R := by
    rw [starRadicand_at_R hR.ne']
    exact hsub
  have hAR : interiorStarA r_s R R = schwarzschildF r_s R := by
    unfold interiorStarA schwarzschildF
    rw [starH_at_R hR.ne', starW, starRadicand_at_R hR.ne', Real.sq_sqrt hsub.le]
  have hBR : interiorStarB r_s R R = schwarzschildGrr r_s R := by
    unfold interiorStarB schwarzschildGrr schwarzschildF
    rw [starRadicand_at_R hR.ne']
  have hdA_int : HasDerivAt (interiorStarA r_s R) (r_s / R ^ 2) R := by
    have h1 := hasDerivAt_interiorStarA hR.ne' hradR
    refine h1.2.congr_deriv ?_
    rw [starH_at_R hR.ne']
    field_simp [hR.ne', h1.1.ne']
  have hdA_ext : HasDerivAt (schwarzschildF r_s) (r_s / R ^ 2) R :=
    hasDerivAt_schwarzschildF hR.ne'
  have hdA_eq : deriv (interiorStarA r_s R) R = deriv (schwarzschildF r_s) R := by
    rw [hdA_int.deriv, hdA_ext.deriv]
  refine ⟨fun x hxR => ?_, hR, hdA_int, hdA_ext, hdA_eq, fun θ => ?_⟩
  · unfold interiorStarMetric schwarzschildMetric staticSphericalMetric
    rw [hxR, hAR, hBR]
  · unfold sphericalHypersurfaceExtrinsic
    rw [hdA_eq, hBR]

theorem interiorStar_grr_deriv_jump_at_boundary {r_s R : ℝ}
    (hr_s0 : 0 < r_s) (hr_s : r_s < (8 / 9) * R) :
    (R - r_s) ^ 2 * (deriv (interiorStarB r_s R) R - deriv (schwarzschildGrr r_s) R) =
      3 * r_s ∧
    deriv (interiorStarB r_s R) R ≠ deriv (schwarzschildGrr r_s) R := by
  have hR : 0 < R := by linarith
  have hr_sR : r_s < R := by linarith
  have hsub : 0 < 1 - r_s / R := one_sub_div_pos_of_lt hR hr_sR
  have hradR : 0 < starRadicand r_s R R := by
    rw [starRadicand_at_R hR.ne']
    exact hsub
  have hdB_int := hasDerivAt_interiorStarB hR.ne' hradR
  have hdB_ext := hasDerivAt_schwarzschildGrr hR.ne' (show schwarzschildF r_s R ≠ 0 from hsub.ne')
  have hjump : (R - r_s) ^ 2 *
      (deriv (interiorStarB r_s R) R - deriv (schwarzschildGrr r_s) R) = 3 * r_s := by
    rw [hdB_int.deriv, hdB_ext.deriv, starRadicand_at_R hR.ne']
    unfold schwarzschildF
    have hRsub : R - r_s ≠ 0 := by linarith
    have h1sub : 1 - r_s / R = (R - r_s) / R := by
      field_simp [hR.ne']
    rw [h1sub]
    field_simp [hR.ne', hRsub]
    ring
  refine ⟨hjump, fun hEq => ?_⟩
  rw [hEq, sub_self, mul_zero] at hjump
  linarith

theorem starPiecewiseMetric_global_solution {G ρ₀ R c : ℝ}
    (hG : 0 < G) (hρ : 0 < ρ₀) (hR : 0 < R) (hc : 0 < c)
    (hbuch : starCompactness G (starEnclosedMass ρ₀ R) R c < 8 / 9) :
    let M := starEnclosedMass ρ₀ R
    let r_s := starSchwarzschildRadius G M c
    r_s < R ∧
    (∀ x ∈ U_int R,
      einsteinTensor (starPiecewiseMetric r_s R) x =
        (8 * Real.pi * G / c ^ 4) • interiorStarStressEnergy G ρ₀ R c x) ∧
    (∀ x ∈ U_int R, ∀ e : Fin 4,
      divergence (starPiecewiseMetric r_s R) (interiorStarStressEnergy G ρ₀ R c) e x = 0) ∧
    (∀ x ∈ U_ext r_s, R < x 1 →
      einsteinTensor (starPiecewiseMetric r_s R) x = 0) ∧
    (∀ x : Coordinates, x 1 = R →
      interiorStarMetric r_s R x = schwarzschildMetric r_s x) ∧
    0 < interiorStarPressure G ρ₀ R c 0 ∧
    interiorStarPressure G ρ₀ R c R = 0 ∧
    deriv (interiorStarA r_s R) R = deriv (schwarzschildF r_s) R ∧
    (∀ θ : ℝ,
      sphericalHypersurfaceExtrinsic (interiorStarA r_s R) (interiorStarB r_s R) R θ =
        sphericalHypersurfaceExtrinsic (schwarzschildF r_s) (schwarzschildGrr r_s) R θ) := by
  set r_s := constantDensitySchwarzschildRadius G ρ₀ R c with hrs_def
  have hr_s0 : 0 ≤ r_s := (cd_rs_pos hG hρ hR hc).le
  have hr_s : r_s < (8 / 9) * R := cd_rs_lt_eight_ninths hR hc hbuch
  have hr_sR : r_s < R := by linarith
  have hmatch := interiorStar_matches_schwarzschild_at_boundary hr_s0 hr_s
  have hprof := interiorStarPressure_profile hG hρ hR hc hbuch
  have hopen_in : IsOpen {y : Coordinates | y 1 < R} :=
    isOpen_lt (continuous_apply (1 : Fin 4)) continuous_const
  have hopen_out : IsOpen {y : Coordinates | R < y 1} :=
    isOpen_lt continuous_const (continuous_apply (1 : Fin 4))
  have heq_in : ∀ y ∈ {y : Coordinates | y 1 < R},
      starPiecewiseMetric r_s R y = interiorStarMetric r_s R y := fun y hy => by
    unfold starPiecewiseMetric
    exact ite_eq_left_iff.mpr fun h => absurd (le_of_lt hy) h
  have heq_out : ∀ y ∈ {y : Coordinates | R < y 1},
      starPiecewiseMetric r_s R y = schwarzschildMetric r_s y := fun y hy => by
    unfold starPiecewiseMetric
    exact ite_eq_right_iff.mpr fun h => absurd h (not_le.mpr hy)
  refine ⟨hr_sR, ?_, ?_, ?_, hmatch.1, hprof.2.2.1 0 ⟨le_rfl, hR⟩, hprof.1,
    hmatch.2.2.2.2.1, hmatch.2.2.2.2.2⟩
  · intro x hx
    change einsteinTensor (starPiecewiseMetric r_s R) x = _
    rw [einsteinTensor_congr_open hopen_in heq_in hx.2.1]
    exact interiorStar_solves_einstein hG hρ hR hc hbuch x hx
  · intro x hx e
    change divergence (starPiecewiseMetric r_s R) (interiorStarStressEnergy G ρ₀ R c) e x = 0
    rw [divergence_congr_open hopen_in heq_in hx.2.1 e]
    exact interiorStar_stressEnergy_divergence_eq_zero hG hρ hR hc hbuch x hx e
  · intro x hx hRx
    change einsteinTensor (starPiecewiseMetric r_s R) x = 0
    rw [einsteinTensor_congr_open hopen_out heq_out hRx]
    exact schwarzschild_solves_vacuum_einstein hr_s0 x hx

end BoundaryJunction

section BuchdahlBoundAndControls

theorem compactness_lt_eight_ninths_iff {G M R c : ℝ}
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hc : 0 < c)
    (hsub : 0 < 1 - starCompactness G M R c) :
    0 < starCompactness G M R c ∧
    (1 < 3 * Real.sqrt (1 - starCompactness G M R c) ↔
      2 * G * M / (R * c ^ 2) < 8 / 9) := by
  have hpos : 0 < starCompactness G M R c := by
    unfold starCompactness
    have hc2 : 0 < c ^ 2 := pow_pos hc 2
    exact div_pos (mul_pos (mul_pos two_pos hG) hM) (mul_pos hR hc2)
  have hsq : Real.sqrt (1 - starCompactness G M R c) ^ 2 = 1 - starCompactness G M R c :=
    Real.sq_sqrt hsub.le
  refine ⟨hpos, ?_⟩
  constructor
  · intro h
    have h1 : 1 < (3 * Real.sqrt (1 - starCompactness G M R c)) ^ 2 := by nlinarith
    rw [mul_pow, hsq] at h1
    unfold starCompactness at h1
    linarith
  · intro h
    have h1 : 1 < (3 * Real.sqrt (1 - starCompactness G M R c)) ^ 2 := by
      rw [mul_pow, hsq]
      unfold starCompactness
      linarith
    nlinarith [Real.sqrt_nonneg (1 - starCompactness G M R c)]

theorem centralPressureRatio_tendsto_atTop_eight_ninths :
    Tendsto centralPressureRatio (𝓝[<] (8 / 9 : ℝ)) atTop := by
  have hnum : Tendsto (fun u : ℝ => 1 - Real.sqrt (1 - u)) (𝓝[<] (8 / 9 : ℝ)) (𝓝 (2 / 3)) := by
    have hcont : ContinuousAt (fun u : ℝ => 1 - Real.sqrt (1 - u)) (8 / 9) := by
      fun_prop
    have hval : 1 - Real.sqrt (1 - (8 / 9 : ℝ)) = 2 / 3 := by
      rw [show (1 : ℝ) - 8 / 9 = (1 / 3) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3)]
      norm_num
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hden0 : Tendsto (fun u : ℝ => 3 * Real.sqrt (1 - u) - 1) (𝓝[<] (8 / 9 : ℝ)) (𝓝 0) := by
    have hcont : ContinuousAt (fun u : ℝ => 3 * Real.sqrt (1 - u) - 1) (8 / 9) := by
      fun_prop
    have hval : 3 * Real.sqrt (1 - (8 / 9 : ℝ)) - 1 = 0 := by
      rw [show (1 : ℝ) - 8 / 9 = (1 / 3) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3)]
      norm_num
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hden_pos : ∀ᶠ u : ℝ in 𝓝[<] (8 / 9 : ℝ), 0 < 3 * Real.sqrt (1 - u) - 1 := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have h1 : (1 / 9 : ℝ) < 1 - u := by
      have : u < 8 / 9 := hu
      linarith
    have hsq : 1 < (3 * Real.sqrt (1 - u)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      linarith
    nlinarith [Real.sqrt_nonneg (1 - u)]
  have hden_gt : Tendsto (fun u : ℝ => 3 * Real.sqrt (1 - u) - 1)
      (𝓝[<] (8 / 9 : ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hden0 hden_pos
  have hinv : Tendsto (fun u : ℝ => (3 * Real.sqrt (1 - u) - 1)⁻¹)
      (𝓝[<] (8 / 9 : ℝ)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hden_gt
  have hmul := Filter.Tendsto.pos_mul_atTop (by norm_num : (0 : ℝ) < 2 / 3) hnum hinv
  exact hmul.congr fun u => by
    unfold centralPressureRatio
    rw [div_eq_mul_inv]

theorem buchdahl_compactness_bound {r_s R : ℝ} {ζ ψ : ℝ → ℝ}
    (hr_s0 : 0 ≤ r_s) (hr_sR : r_s < R)
    (hζ_cont : ContinuousOn ζ (Icc 0 R))
    (hζ_pos : ∀ r ∈ Ico 0 R, 0 < ζ r)
    (hζ_diff : DifferentiableOn ℝ ζ (Ioo 0 R))
    (hζ'_cont : ContinuousOn (deriv ζ) (Ioc 0 R))
    (hζ'_diff : DifferentiableOn ℝ (deriv ζ) (Ioo 0 R))
    (hψ_cont : ContinuousOn ψ (Ioc 0 R))
    (hψ_diff : DifferentiableOn ℝ ψ (Ioo 0 R))
    (hψ_lt : ∀ r ∈ Ioo 0 R, 0 < 1 - r ^ 2 * ψ r)
    (hψ_anti : ∀ r ∈ Ioo 0 R, deriv ψ r ≤ 0)
    (hψ_R : ψ R = r_s / R ^ 3)
    (hζ_R : ζ R = Real.sqrt (1 - r_s / R))
    (hp_R : r_s / (2 * R ^ 3) ≤ buchdahlFlux ψ ζ R)
    (hiso : ∀ x ∈ U_int R,
      raise (sphericalStarMetric ζ ψ)
          (einsteinTensor (sphericalStarMetric ζ ψ)) x 1 1 =
        raise (sphericalStarMetric ζ ψ)
          (einsteinTensor (sphericalStarMetric ζ ψ)) x 2 2) :
    0 < R ∧ ζ 0 ≤ starH r_s R 0 ∧ r_s / R < 8 / 9 := by
  have hR : 0 < R := by linarith
  have hψ_antitone : AntitoneOn ψ (Ioc 0 R) :=
    antitoneOn_of_deriv_nonpos (convex_Ioc 0 R) hψ_cont
      (by rw [interior_Ioc]; exact hψ_diff)
      (by intro r hr; rw [interior_Ioc] at hr; exact hψ_anti r hr)
  have hflux_cont : ContinuousOn (buchdahlFlux ψ ζ) (Ioc 0 R) := by
    unfold buchdahlFlux
    have hsq : ContinuousOn (fun r => Real.sqrt (1 - r ^ 2 * ψ r)) (Ioc 0 R) :=
      ContinuousOn.sqrt (continuousOn_const.sub ((continuousOn_id.pow 2).mul hψ_cont))
    exact (hsq.div continuousOn_id fun r hr => hr.1.ne').mul hζ'_cont
  have hflux_diff : DifferentiableOn ℝ (buchdahlFlux ψ ζ) (Ioo 0 R) := by
    intro r hr
    have hψd : DifferentiableAt ℝ ψ r := hψ_diff.differentiableAt (isOpen_Ioo.mem_nhds hr)
    have hζ'd : DifferentiableAt ℝ (deriv ζ) r := hζ'_diff.differentiableAt (isOpen_Ioo.mem_nhds hr)
    have hrad_d : DifferentiableAt ℝ (fun s => 1 - s ^ 2 * ψ s) r :=
      (differentiableAt_const 1).sub ((differentiableAt_pow 2).mul hψd)
    have hsq_d : DifferentiableAt ℝ (fun s => Real.sqrt (1 - s ^ 2 * ψ s)) r :=
      (Real.hasDerivAt_sqrt (hψ_lt r hr).ne').differentiableAt.comp r hrad_d
    exact ((hsq_d.div differentiableAt_id hr.1.ne').mul hζ'd).differentiableWithinAt
  have hflux_nonpos : ∀ r ∈ Ioo 0 R, deriv (buchdahlFlux ψ ζ) r ≤ 0 := by
    intro r hr
    let x : Coordinates := ![0, r, Real.pi / 2, 0]
    have hx : x ∈ U_int R := by
      refine ⟨hr.1, hr.2, ?_, ?_⟩
      · change 0 < Real.pi / 2; linarith [Real.pi_pos]
      · change Real.pi / 2 < Real.pi; linarith [Real.pi_pos]
    have hE := einsteinTensor_sphericalStarMetric
      (fun s hs => hζ_pos s ⟨hs.1.le, hs.2⟩) hζ_diff hζ'_diff hψ_diff hψ_lt hx
    have hani := hE.2.2.2.1
    rw [hiso x hx, sub_self, mul_zero] at hani
    have hEq : r * Real.sqrt (1 - r ^ 2 * ψ r) * deriv (buchdahlFlux ψ ζ) r =
        r * ζ r / 2 * deriv ψ r := by
      change 0 = -r * Real.sqrt (1 - r ^ 2 * ψ r) * deriv (buchdahlFlux ψ ζ) r +
        r * ζ r / 2 * deriv ψ r at hani
      linarith
    have hfac : 0 < r * Real.sqrt (1 - r ^ 2 * ψ r) :=
      mul_pos hr.1 (Real.sqrt_pos.mpr (hψ_lt r hr))
    have hRHS : r * ζ r / 2 * deriv ψ r ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (by have := hr.1; have := hζ_pos r ⟨hr.1.le, hr.2⟩; positivity) (hψ_anti r hr)
    nlinarith
  have hflux_anti : AntitoneOn (buchdahlFlux ψ ζ) (Ioc 0 R) :=
    antitoneOn_of_deriv_nonpos (convex_Ioc 0 R) hflux_cont
      (by rw [interior_Ioc]; exact hflux_diff)
      (by intro r hr; rw [interior_Ioc] at hr; exact hflux_nonpos r hr)
  let diffFn : ℝ → ℝ := fun r => ζ r - starH r_s R r
  have hdiff_cont : ContinuousOn diffFn (Icc 0 R) := by
    have hHcont : ContinuousOn (starH r_s R) (Icc 0 R) := by
      unfold starH starW starRadicand
      fun_prop
    exact hζ_cont.sub hHcont
  have hdiff_diff : DifferentiableOn ℝ diffFn (Ioo 0 R) := fun r hr => by
    have h1 := hζ_diff.differentiableAt (isOpen_Ioo.mem_nhds hr)
    have h2 := (hasDerivAt_starH hR.ne'
      (starRadicand_pos_of_le hr_s0 hr_sR hr.1.le hr.2.le)).2.differentiableAt
    exact (h1.sub h2).differentiableWithinAt
  have hdiff_nonneg : ∀ r ∈ Ioo 0 R, 0 ≤ deriv diffFn r := by
    intro r hr
    have hr_ioc : r ∈ Ioc 0 R := ⟨hr.1, hr.2.le⟩
    have hR_ioc : R ∈ Ioc 0 R := ⟨hR, le_rfl⟩
    have hψ_ge : r_s / R ^ 3 ≤ ψ r := by
      rw [← hψ_R]
      exact hψ_antitone hr_ioc hR_ioc hr.2.le
    have hrad_le : 1 - r ^ 2 * ψ r ≤ starRadicand r_s R r := by
      unfold starRadicand
      have : r_s * r ^ 2 / R ^ 3 = r ^ 2 * (r_s / R ^ 3) := by ring
      rw [this]
      nlinarith [sq_nonneg r]
    have hsq_pos : 0 < Real.sqrt (1 - r ^ 2 * ψ r) := Real.sqrt_pos.mpr (hψ_lt r hr)
    have hW_pos : 0 < starW r_s R r := starW_pos_of_le hr_s0 hr_sR hr.1.le hr.2.le
    have hsq_le_W : Real.sqrt (1 - r ^ 2 * ψ r) ≤ starW r_s R r :=
      Real.sqrt_le_sqrt hrad_le
    have hfl : r_s / (2 * R ^ 3) ≤ buchdahlFlux ψ ζ r :=
      hp_R.trans (hflux_anti hr_ioc hR_ioc hr.2.le)
    have hζ'_ge : r_s * r / (2 * R ^ 3 * starW r_s R r) ≤ deriv ζ r := by
      have h1 : r_s * r / (2 * R ^ 3) ≤ Real.sqrt (1 - r ^ 2 * ψ r) * deriv ζ r := by
        unfold buchdahlFlux at hfl
        have hmul := mul_le_mul_of_nonneg_right hfl hr.1.le
        have hEq : Real.sqrt (1 - r ^ 2 * ψ r) / r * deriv ζ r * r =
            Real.sqrt (1 - r ^ 2 * ψ r) * deriv ζ r := by
          field_simp [hr.1.ne']
        rw [hEq] at hmul
        linarith [hmul, show r_s / (2 * R ^ 3) * r = r_s * r / (2 * R ^ 3) by ring]
      have hζ'_nonneg : 0 ≤ deriv ζ r := by
        have hnonneg : 0 ≤ r_s * r / (2 * R ^ 3) := by
          have := hr.1
          positivity
        nlinarith
      have h2 : Real.sqrt (1 - r ^ 2 * ψ r) * deriv ζ r ≤ starW r_s R r * deriv ζ r :=
        mul_le_mul_of_nonneg_right hsq_le_W hζ'_nonneg
      have h3 : r_s * r / (2 * R ^ 3) ≤ starW r_s R r * deriv ζ r := h1.trans h2
      rw [div_le_iff₀ (by positivity : 0 < 2 * R ^ 3 * starW r_s R r)]
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * R ^ 3)
      have h5 : 2 * R ^ 3 * (r_s * r / (2 * R ^ 3)) = r_s * r := by
        field_simp [hR.ne']
      linarith
    have hd_sub : HasDerivAt diffFn
        (deriv ζ r - r_s * r / (2 * R ^ 3 * starW r_s R r)) r :=
      ((hζ_diff.differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt).sub
        (hasDerivAt_starH hR.ne' (starRadicand_pos_of_le hr_s0 hr_sR hr.1.le hr.2.le)).2
    rw [hd_sub.deriv]
    linarith
  have hdiff_mono : MonotoneOn diffFn (Icc 0 R) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 R) hdiff_cont
      (by rw [interior_Icc]; exact hdiff_diff)
      (by intro r hr; rw [interior_Icc] at hr; exact hdiff_nonneg r hr)
  have hle : diffFn 0 ≤ diffFn R := hdiff_mono ⟨le_rfl, hR.le⟩ ⟨hR.le, le_rfl⟩ hR.le
  have hdiffR : diffFn R = 0 := by
    dsimp only [diffFn]
    rw [hζ_R, starH_at_R hR.ne', starW, starRadicand_at_R hR.ne', sub_self]
  have hζ0_le : ζ 0 ≤ starH r_s R 0 := by
    dsimp only [diffFn] at hle hdiffR
    linarith
  have hζ0_pos : 0 < ζ 0 := hζ_pos 0 ⟨le_rfl, hR⟩
  have h3gt1 : 1 < 3 * Real.sqrt (1 - r_s / R) := by
    have hH0 : 0 < starH r_s R 0 := lt_of_lt_of_le hζ0_pos hζ0_le
    rw [starH, starW_at_zero] at hH0
    linarith
  have hsub : 0 < 1 - r_s / R := one_sub_div_pos_of_lt hR hr_sR
  have hlt89 : r_s / R < 8 / 9 := by
    have hsq : 1 < (3 * Real.sqrt (1 - r_s / R)) ^ 2 := by nlinarith
    rw [mul_pow, Real.sq_sqrt hsub.le] at hsq
    linarith
  exact ⟨hR, hζ0_le, hlt89⟩

theorem buchdahl_compactness_bound_physical {G M R c : ℝ} {ζ ψ : ℝ → ℝ}
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hc : 0 < c)
    (hlt1 : starCompactness G M R c < 1)
    (hζ_cont : ContinuousOn ζ (Icc 0 R))
    (hζ_pos : ∀ r ∈ Ico 0 R, 0 < ζ r)
    (hζ_diff : DifferentiableOn ℝ ζ (Ioo 0 R))
    (hζ'_cont : ContinuousOn (deriv ζ) (Ioc 0 R))
    (hζ'_diff : DifferentiableOn ℝ (deriv ζ) (Ioo 0 R))
    (hψ_cont : ContinuousOn ψ (Ioc 0 R))
    (hψ_diff : DifferentiableOn ℝ ψ (Ioo 0 R))
    (hψ_lt : ∀ r ∈ Ioo 0 R, 0 < 1 - r ^ 2 * ψ r)
    (hψ_anti : ∀ r ∈ Ioo 0 R, deriv ψ r ≤ 0)
    (hψ_R : ψ R = starSchwarzschildRadius G M c / R ^ 3)
    (hζ_R : ζ R = Real.sqrt (1 - starCompactness G M R c))
    (hp_R : starSchwarzschildRadius G M c / (2 * R ^ 3) ≤ buchdahlFlux ψ ζ R)
    (hiso : ∀ x ∈ U_int R,
      raise (sphericalStarMetric ζ ψ)
          (einsteinTensor (sphericalStarMetric ζ ψ)) x 1 1 =
        raise (sphericalStarMetric ζ ψ)
          (einsteinTensor (sphericalStarMetric ζ ψ)) x 2 2) :
    2 * G * M / (R * c ^ 2) < 8 / 9 := by
  set r_s := starSchwarzschildRadius G M c with hrs_def
  have hr_s0 : 0 ≤ r_s :=
    (div_pos (mul_pos (mul_pos two_pos hG) hM) (pow_pos hc 2)).le
  have hdiv_eq : r_s / R = starCompactness G M R c := by
    rw [hrs_def]
    unfold starSchwarzschildRadius starCompactness
    field_simp [hR.ne', hc.ne']
  have hr_sR : r_s < R := (div_lt_one hR).mp (by rw [hdiv_eq]; exact hlt1)
  have hζ_R' : ζ R = Real.sqrt (1 - r_s / R) := by
    rw [hdiv_eq]
    exact hζ_R
  have hB := buchdahl_compactness_bound hr_s0 hr_sR hζ_cont hζ_pos hζ_diff hζ'_cont hζ'_diff
    hψ_cont hψ_diff hψ_lt hψ_anti hψ_R hζ_R' hp_R hiso
  rw [hdiv_eq] at hB
  exact hB.2.2

theorem concrete_star_half_compactness_witness :
    let ρ₀ : ℝ := 3 / (16 * Real.pi)
    starEnclosedMass ρ₀ 1 = 1 / 4 ∧
    constantDensitySchwarzschildRadius 1 ρ₀ 1 1 = 1 / 2 ∧
    starCompactness 1 (1 / 4) 1 1 = 1 / 2 ∧
    starWitnessPoint ∈ U_int 1 ∧
    exteriorWitnessPoint ∈ U_ext (1 / 2) ∧
    1 < exteriorWitnessPoint 1 ∧
    IsMetricOn (interiorStarMetric (1 / 2) 1) (U_int 1) ∧
    einsteinTensor (starPiecewiseMetric (1 / 2) 1) starWitnessPoint =
      (8 * Real.pi * 1 / 1 ^ 4) • interiorStarStressEnergy 1 ρ₀ 1 1 starWitnessPoint ∧
    einsteinTensor (starPiecewiseMetric (1 / 2) 1) exteriorWitnessPoint = 0 ∧
    interiorStarMetric (1 / 2) 1 boundaryWitnessPoint =
      schwarzschildMetric (1 / 2) boundaryWitnessPoint ∧
    0 < interiorStarPressure 1 ρ₀ 1 1 0 ∧
    interiorStarPressure 1 ρ₀ 1 1 0 ≤ ρ₀ * 1 ^ 2 ∧
    interiorStarPressure 1 ρ₀ 1 1 1 = 0 ∧
    riemann (interiorStarMetric (1 / 2) 1) 2 3 2 3 starWitnessPoint = 1 / 8 := by
  set ρ₀ : ℝ := 3 / (16 * Real.pi) with hρ_def
  have hpi : 0 < Real.pi := Real.pi_pos
  have hρ : 0 < ρ₀ := by positivity
  have hM : starEnclosedMass ρ₀ 1 = 1 / 4 := by
    unfold starEnclosedMass
    rw [hρ_def]
    field_simp [hpi.ne']
    norm_num
  have hrs : constantDensitySchwarzschildRadius 1 ρ₀ 1 1 = 1 / 2 := by
    unfold constantDensitySchwarzschildRadius starSchwarzschildRadius
    rw [hM]
    norm_num
  have hcomp : starCompactness 1 (1 / 4) 1 1 = 1 / 2 := by
    unfold starCompactness
    norm_num
  have hbuch : starCompactness 1 (starEnclosedMass ρ₀ 1) 1 1 < 8 / 9 := by
    rw [hM, hcomp]
    norm_num
  have hin : starWitnessPoint ∈ U_int 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (0 : ℝ) < 1 / 2; norm_num
    · change (1 / 2 : ℝ) < 1; norm_num
    · change 0 < Real.pi / 2; linarith
    · change Real.pi / 2 < Real.pi; linarith
  have hout : exteriorWitnessPoint ∈ U_ext (1 / 2) := by
    refine ⟨?_, ?_, ?_⟩
    · change (1 / 2 : ℝ) < 2; norm_num
    · change 0 < Real.pi / 2; linarith
    · change Real.pi / 2 < Real.pi; linarith
  have hout1 : 1 < exteriorWitnessPoint 1 := by
    change (1 : ℝ) < 2
    norm_num
  have hglob := starPiecewiseMetric_global_solution one_pos hρ one_pos one_pos hbuch
  have hdec := (interiorStar_central_pressure_dominant_energy_iff
    one_pos hρ one_pos one_pos hbuch).mpr (by rw [hM, hcomp]; norm_num)
  have hriem := interiorStar_riemann_2323 (r_s := 1 / 2) (R := 1) (by norm_num) (by norm_num) hin
  refine ⟨hM, hrs, hcomp, hin, hout, hout1,
    interiorStar_isMetricOn (by norm_num) (by norm_num), ?_, ?_, ?_,
    hglob.2.2.2.2.2.1, hdec, hglob.2.2.2.2.2.2.1, ?_⟩
  · have h1 := hglob.2.1 starWitnessPoint hin
    simpa only [show starSchwarzschildRadius 1 (starEnclosedMass ρ₀ 1) 1 = 1 / 2 from hrs] using h1
  · have h2 := hglob.2.2.2.1 exteriorWitnessPoint
      (by simpa only [show starSchwarzschildRadius 1 (starEnclosedMass ρ₀ 1) 1 = 1 / 2 from hrs]
        using hout) hout1
    simpa only [show starSchwarzschildRadius 1 (starEnclosedMass ρ₀ 1) 1 = 1 / 2 from hrs] using h2
  · have h3 := hglob.2.2.2.2.1 boundaryWitnessPoint rfl
    simpa only [show starSchwarzschildRadius 1 (starEnclosedMass ρ₀ 1) 1 = 1 / 2 from hrs] using h3
  · change (1 : ℝ) ^ 3 * riemann (interiorStarMetric (1 / 2) 1) 2 3 2 3 starWitnessPoint =
      (1 / 2) * (1 / 2) ^ 2 * Real.sin (Real.pi / 2) ^ 2 at hriem
    rw [Real.sin_pi_div_two] at hriem
    linarith

private theorem tolmanIV_hasDerivAt_all :
    ∀ r : ℝ,
      0 < Real.sqrt (1 + r ^ 2) ∧
      HasDerivAt tolmanIVZeta (r / (2 * Real.sqrt (1 + r ^ 2))) r ∧
      HasDerivAt (deriv tolmanIVZeta)
        (1 / (2 * (1 + r ^ 2) * Real.sqrt (1 + r ^ 2))) r ∧
      HasDerivAt tolmanIVPsi (-(9 * r) / (2 * (1 + 2 * r ^ 2) ^ 2)) r ∧
      1 - r ^ 2 * tolmanIVPsi r =
        (4 - r ^ 2) * (1 + r ^ 2) / (4 * (1 + 2 * r ^ 2)) := by
  have hζd : ∀ r : ℝ, HasDerivAt tolmanIVZeta (r / (2 * Real.sqrt (1 + r ^ 2))) r := by
    intro r
    have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).const_add 1
    have hpos : (0 : ℝ) < 1 + r ^ 2 := by positivity
    have h2 : HasDerivAt tolmanIVZeta _ r :=
      ((Real.hasDerivAt_sqrt hpos.ne').comp r h1).const_mul (1 / 2)
    have hsq : Real.sqrt (1 + r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    refine h2.congr_deriv ?_
    field_simp [hsq]
  have hdζ_eq : deriv tolmanIVZeta = fun r => r / (2 * Real.sqrt (1 + r ^ 2)) := by
    funext r
    exact (hζd r).deriv
  have hζd2 : ∀ r : ℝ, HasDerivAt (deriv tolmanIVZeta)
      (1 / (2 * (1 + r ^ 2) * Real.sqrt (1 + r ^ 2))) r := by
    intro r
    rw [hdζ_eq]
    have hpos : (0 : ℝ) < 1 + r ^ 2 := by positivity
    have hsq : Real.sqrt (1 + r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hsq2 : Real.sqrt (1 + r ^ 2) ^ 2 = 1 + r ^ 2 := Real.sq_sqrt hpos.le
    have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).const_add 1
    have hden : HasDerivAt (fun t : ℝ => 2 * Real.sqrt (1 + t ^ 2)) _ r :=
      ((Real.hasDerivAt_sqrt hpos.ne').comp r h1).const_mul 2
    have hq := (hasDerivAt_id r).fun_div hden (mul_ne_zero two_ne_zero hsq)
    refine hq.congr_deriv ?_
    simp only [id_eq]
    field_simp [hpos.ne', hsq]
    rw [hsq2]
    ring
  have hψd : ∀ r : ℝ, HasDerivAt tolmanIVPsi
      (-(9 * r) / (2 * (1 + 2 * r ^ 2) ^ 2)) r := by
    intro r
    unfold tolmanIVPsi
    have hnum : HasDerivAt (fun t : ℝ => 5 + t ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).const_add 5
    have hden : HasDerivAt (fun t : ℝ => 4 * (1 + 2 * t ^ 2)) (16 * r) r := by
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by
        simpa using hasDerivAt_pow 2 r
      have h2 := ((h1.const_mul 2).const_add 1).const_mul 4
      convert h2 using 1
      ring
    have hden0 : 4 * (1 + 2 * r ^ 2) ≠ 0 := by positivity
    have hq := hnum.div hden hden0
    refine hq.congr_deriv ?_
    field_simp [show (1 : ℝ) + 2 * r ^ 2 ≠ 0 by positivity]
    ring
  have hinvB_eq : ∀ r : ℝ, 1 - r ^ 2 * tolmanIVPsi r =
      (4 - r ^ 2) * (1 + r ^ 2) / (4 * (1 + 2 * r ^ 2)) := by
    intro r
    unfold tolmanIVPsi
    have hden0 : (1 : ℝ) + 2 * r ^ 2 ≠ 0 := by positivity
    field_simp [hden0]
    ring
  intro r
  exact ⟨Real.sqrt_pos.mpr (by positivity), hζd r, hζd2 r, hψd r, hinvB_eq r⟩

theorem tolmanIV_nonconstant_buchdahl_witness :
    0 < 1 - (1 / 2 : ℝ) / 1 ∧
    ContinuousOn tolmanIVZeta (Icc 0 1) ∧
    (∀ r ∈ Ico 0 1, 0 < tolmanIVZeta r) ∧
    DifferentiableOn ℝ tolmanIVZeta (Ioo 0 1) ∧
    ContinuousOn (deriv tolmanIVZeta) (Ioc 0 1) ∧
    DifferentiableOn ℝ (deriv tolmanIVZeta) (Ioo 0 1) ∧
    ContinuousOn tolmanIVPsi (Ioc 0 1) ∧
    DifferentiableOn ℝ tolmanIVPsi (Ioo 0 1) ∧
    (∀ r ∈ Ioo 0 1, 0 < 1 - r ^ 2 * tolmanIVPsi r) ∧
    (∀ r ∈ Ioo 0 1, deriv tolmanIVPsi r < 0) ∧
    tolmanIVPsi 1 = (1 / 2 : ℝ) / 1 ^ 3 ∧
    tolmanIVZeta 1 = Real.sqrt (1 - (1 / 2 : ℝ) / 1) ∧
    (1 / 2 : ℝ) / (2 * 1 ^ 3) ≤ buchdahlFlux tolmanIVPsi tolmanIVZeta 1 ∧
    (∀ x ∈ U_int 1,
      raise (sphericalStarMetric tolmanIVZeta tolmanIVPsi)
          (einsteinTensor (sphericalStarMetric tolmanIVZeta tolmanIVPsi)) x 1 1 =
        raise (sphericalStarMetric tolmanIVZeta tolmanIVPsi)
          (einsteinTensor (sphericalStarMetric tolmanIVZeta tolmanIVPsi)) x 2 2) ∧
    tolmanIVZeta 0 < starH (1 / 2) 1 0 := by
  have hζd := fun r => (tolmanIV_hasDerivAt_all r).2.1
  have hζd2 := fun r => (tolmanIV_hasDerivAt_all r).2.2.1
  have hψd := fun r => (tolmanIV_hasDerivAt_all r).2.2.2.1
  have hinvB_eq := fun r => (tolmanIV_hasDerivAt_all r).2.2.2.2
  have hdζ_eq : deriv tolmanIVZeta = fun r => r / (2 * Real.sqrt (1 + r ^ 2)) := by
    funext r
    exact (hζd r).deriv
  have hinvB_pos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < 1 - r ^ 2 * tolmanIVPsi r := by
    intro r hr
    rw [hinvB_eq r]
    have h4 : 0 < 4 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have h1 : 0 < 1 + r ^ 2 := by positivity
    have h2 : 0 < 4 * (1 + 2 * r ^ 2) := by positivity
    exact div_pos (mul_pos h4 h1) h2
  have hζ_cont : ContinuousOn tolmanIVZeta (Icc 0 1) := by
    unfold tolmanIVZeta
    fun_prop
  have hζ_pos : ∀ r ∈ Ico (0 : ℝ) 1, 0 < tolmanIVZeta r := fun r _ => by
    unfold tolmanIVZeta
    have : (0 : ℝ) < 1 + r ^ 2 := by positivity
    positivity
  have hζ_diff : DifferentiableOn ℝ tolmanIVZeta (Ioo 0 1) := fun r _ =>
    (hζd r).differentiableAt.differentiableWithinAt
  have hζ'_cont : ContinuousOn (deriv tolmanIVZeta) (Ioc 0 1) := by
    rw [hdζ_eq]
    exact continuousOn_id.div (continuousOn_const.mul (by fun_prop)) fun r _ =>
      mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 1 + r ^ 2)).ne'
  have hζ'_diff : DifferentiableOn ℝ (deriv tolmanIVZeta) (Ioo 0 1) := fun r _ =>
    (hζd2 r).differentiableAt.differentiableWithinAt
  have hψ_cont : ContinuousOn tolmanIVPsi (Ioc 0 1) := by
    unfold tolmanIVPsi
    have hden_cont : ContinuousOn (fun r : ℝ => 4 * (1 + 2 * r ^ 2)) (Ioc 0 1) := by fun_prop
    exact (continuousOn_const.add (continuousOn_id.pow 2)).div hden_cont fun r _ =>
      (by positivity : (0 : ℝ) < 4 * (1 + 2 * r ^ 2)).ne'
  have hψ_diff : DifferentiableOn ℝ tolmanIVPsi (Ioo 0 1) := fun r _ =>
    (hψd r).differentiableAt.differentiableWithinAt
  have hψ_neg : ∀ r ∈ Ioo (0 : ℝ) 1, deriv tolmanIVPsi r < 0 := fun r hr => by
    rw [(hψd r).deriv]
    exact div_neg_of_neg_of_pos (by linarith [hr.1]) (by positivity)
  have hψ1 : tolmanIVPsi 1 = (1 / 2 : ℝ) / 1 ^ 3 := by
    unfold tolmanIVPsi
    norm_num
  have hζ1 : tolmanIVZeta 1 = Real.sqrt (1 - (1 / 2 : ℝ) / 1) := by
    unfold tolmanIVZeta
    have h1 : (1 - (1 / 2 : ℝ) / 1) = 1 / 2 := by norm_num
    rw [h1]
    have hsq : ((1 / 2 : ℝ) * Real.sqrt (1 + 1 ^ 2)) ^ 2 = (Real.sqrt (1 / 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    have hL : 0 ≤ (1 / 2 : ℝ) * Real.sqrt (1 + 1 ^ 2) := by positivity
    have hR : 0 ≤ Real.sqrt (1 / 2) := Real.sqrt_nonneg _
    nlinarith
  have hfl1 : (1 / 2 : ℝ) / (2 * 1 ^ 3) ≤ buchdahlFlux tolmanIVPsi tolmanIVZeta 1 := by
    unfold buchdahlFlux
    rw [hψ1, hdζ_eq]
    have hval : Real.sqrt (1 - 1 ^ 2 * ((1 / 2 : ℝ) / 1 ^ 3)) / 1 *
        (1 / (2 * Real.sqrt (1 + 1 ^ 2))) = 1 / 4 := by
      have hL : 0 ≤ Real.sqrt (1 - 1 ^ 2 * ((1 / 2 : ℝ) / 1 ^ 3)) / 1 *
          (1 / (2 * Real.sqrt (1 + 1 ^ 2))) := by positivity
      have hsq : (Real.sqrt (1 - 1 ^ 2 * ((1 / 2 : ℝ) / 1 ^ 3)) / 1 *
          (1 / (2 * Real.sqrt (1 + 1 ^ 2)))) ^ 2 = (1 / 4 : ℝ) ^ 2 := by
        rw [mul_pow, div_pow, div_pow, mul_pow, one_pow,
          Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith
    rw [hval]
    norm_num
  have hiso : ∀ x ∈ U_int 1,
      raise (sphericalStarMetric tolmanIVZeta tolmanIVPsi)
          (einsteinTensor (sphericalStarMetric tolmanIVZeta tolmanIVPsi)) x 1 1 =
        raise (sphericalStarMetric tolmanIVZeta tolmanIVPsi)
          (einsteinTensor (sphericalStarMetric tolmanIVZeta tolmanIVPsi)) x 2 2 := by
    intro x hx
    have hE := einsteinTensor_sphericalStarMetric
      (fun r hr => hζ_pos r ⟨hr.1.le, hr.2⟩) hζ_diff hζ'_diff hψ_diff hinvB_pos hx
    have hani := hE.2.2.2.1
    set r := x 1 with hr_def
    have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.1⟩
    have hflux_eq : buchdahlFlux tolmanIVPsi tolmanIVZeta =ᶠ[𝓝 r]
        fun s => (1 / 4) * Real.sqrt ((4 - s ^ 2) / (1 + 2 * s ^ 2)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
      unfold buchdahlFlux
      rw [hinvB_eq s, hdζ_eq]
      have h4 : 0 < 4 - s ^ 2 := by nlinarith [hs.1, hs.2]
      have h1 : 0 < 1 + s ^ 2 := by positivity
      have h2 : 0 < 1 + 2 * s ^ 2 := by positivity
      have hL : 0 ≤ Real.sqrt ((4 - s ^ 2) * (1 + s ^ 2) / (4 * (1 + 2 * s ^ 2))) / s *
          (s / (2 * Real.sqrt (1 + s ^ 2))) := by
        have := hs.1
        positivity
      have hR : 0 ≤ (1 / 4 : ℝ) * Real.sqrt ((4 - s ^ 2) / (1 + 2 * s ^ 2)) := by positivity
      have hsq : (Real.sqrt ((4 - s ^ 2) * (1 + s ^ 2) / (4 * (1 + 2 * s ^ 2))) / s *
          (s / (2 * Real.sqrt (1 + s ^ 2)))) ^ 2 =
          ((1 / 4 : ℝ) * Real.sqrt ((4 - s ^ 2) / (1 + 2 * s ^ 2))) ^ 2 := by
        rw [mul_pow, div_pow, div_pow, mul_pow, mul_pow,
          Real.sq_sqrt (by positivity), Real.sq_sqrt h1.le, Real.sq_sqrt (by positivity)]
        field_simp [hs.1.ne', h1.ne', h2.ne']
        ring
      nlinarith
    have hq_pos : 0 < (4 - r ^ 2) / (1 + 2 * r ^ 2) :=
      div_pos (by nlinarith [hr.1, hr.2]) (by positivity)
    have hqd : HasDerivAt (fun s : ℝ => (4 - s ^ 2) / (1 + 2 * s ^ 2))
        (-(18 * r) / (1 + 2 * r ^ 2) ^ 2) r := by
      have hn : HasDerivAt (fun s : ℝ => 4 - s ^ 2) (-(2 * r)) r := by
        simpa using (hasDerivAt_pow 2 r).const_sub 4
      have hd : HasDerivAt (fun s : ℝ => 1 + 2 * s ^ 2) (4 * r) r := by
        have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
          simpa using hasDerivAt_pow 2 r
        have h2 := (h1.const_mul 2).const_add 1
        convert h2 using 1
        ring
      have hq := hn.div hd (by positivity : (1 : ℝ) + 2 * r ^ 2 ≠ 0)
      refine hq.congr_deriv ?_
      field_simp [show (1 : ℝ) + 2 * r ^ 2 ≠ 0 by positivity]
      ring
    have hfl_d : HasDerivAt (fun s => (1 / 4) * Real.sqrt ((4 - s ^ 2) / (1 + 2 * s ^ 2)))
        (-(9 * r) / (4 * (1 + 2 * r ^ 2) ^ 2 *
          Real.sqrt ((4 - r ^ 2) / (1 + 2 * r ^ 2)))) r := by
      have h1 : HasDerivAt (fun s => (1 / 4) * Real.sqrt ((4 - s ^ 2) / (1 + 2 * s ^ 2))) _ r :=
        ((Real.hasDerivAt_sqrt hq_pos.ne').comp r hqd).const_mul (1 / 4)
      have hsq : Real.sqrt ((4 - r ^ 2) / (1 + 2 * r ^ 2)) ≠ 0 :=
        (Real.sqrt_pos.mpr hq_pos).ne'
      refine h1.congr_deriv ?_
      field_simp [hsq, show (1 : ℝ) + 2 * r ^ 2 ≠ 0 by positivity]
      ring
    have hdflux : deriv (buchdahlFlux tolmanIVPsi tolmanIVZeta) r =
        -(9 * r) / (4 * (1 + 2 * r ^ 2) ^ 2 *
          Real.sqrt ((4 - r ^ 2) / (1 + 2 * r ^ 2))) := by
      rw [hflux_eq.deriv_eq, hfl_d.deriv]
    have hsq_rel : Real.sqrt (1 - r ^ 2 * tolmanIVPsi r) =
        Real.sqrt ((4 - r ^ 2) / (1 + 2 * r ^ 2)) * tolmanIVZeta r := by
      rw [hinvB_eq r]
      unfold tolmanIVZeta
      have hL : 0 ≤ Real.sqrt ((4 - r ^ 2) * (1 + r ^ 2) / (4 * (1 + 2 * r ^ 2))) :=
        Real.sqrt_nonneg _
      have hR : 0 ≤ Real.sqrt ((4 - r ^ 2) / (1 + 2 * r ^ 2)) *
          ((1 / 2) * Real.sqrt (1 + r ^ 2)) := by positivity
      have hsq : Real.sqrt ((4 - r ^ 2) * (1 + r ^ 2) / (4 * (1 + 2 * r ^ 2))) ^ 2 =
          (Real.sqrt ((4 - r ^ 2) / (1 + 2 * r ^ 2)) *
            ((1 / 2) * Real.sqrt (1 + r ^ 2))) ^ 2 := by
        have h4 : 0 < 4 - r ^ 2 := by nlinarith [hr.1, hr.2]
        have h1 : 0 < 1 + r ^ 2 := by positivity
        have h2 : 0 < 1 + 2 * r ^ 2 := by positivity
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hq_pos.le,
          Real.sq_sqrt h1.le]
        field_simp [h2.ne']
        ring
      nlinarith
    have hRHS0 : -r * Real.sqrt (1 - r ^ 2 * tolmanIVPsi r) *
        deriv (buchdahlFlux tolmanIVPsi tolmanIVZeta) r +
        r * tolmanIVZeta r / 2 * deriv tolmanIVPsi r = 0 := by
      rw [hsq_rel, hdflux, (hψd r).deriv]
      have hsq : Real.sqrt ((4 - r ^ 2) / (1 + 2 * r ^ 2)) ≠ 0 :=
        (Real.sqrt_pos.mpr hq_pos).ne'
      set sqq := Real.sqrt ((4 - r ^ 2) / (1 + 2 * r ^ 2))
      field_simp [hsq, show (1 : ℝ) + 2 * r ^ 2 ≠ 0 by positivity]
      ring
    rw [hRHS0] at hani
    have hζr_ne : tolmanIVZeta r ≠ 0 := (hζ_pos r ⟨hr.1.le, hr.2⟩).ne'
    have hsub0 := (mul_eq_zero.mp hani).resolve_left hζr_ne
    linarith
  have hlt_center : tolmanIVZeta 0 < starH (1 / 2) 1 0 := by
    unfold tolmanIVZeta
    rw [starH, starW_at_zero]
    have h1 : (1 / 2 : ℝ) * Real.sqrt (1 + 0 ^ 2) = 1 / 2 := by norm_num
    rw [h1]
    have hsq : (2 : ℝ) ^ 2 < (3 * Real.sqrt (1 - (1 / 2 : ℝ) / 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg (1 - (1 / 2 : ℝ) / 1)]
  exact ⟨by norm_num, hζ_cont, hζ_pos, hζ_diff, hζ'_cont, hζ'_diff, hψ_cont, hψ_diff,
    hinvB_pos, hψ_neg, hψ1, hζ1, hfl1, hiso, hlt_center⟩

theorem negative_control_buchdahl_limit_eight_ninths :
    0 < 1 - (8 / 9 : ℝ) ∧
    3 * Real.sqrt (1 - (8 / 9 : ℝ)) - 1 = 0 ∧
    interiorStarA (8 / 9) 1 0 = 0 ∧
    ¬ ∃ p : ℝ → ℝ,
      ContinuousOn p (Icc 0 1) ∧
      (∀ r ∈ Icc 0 1, 0 ≤ p r) ∧
      p 1 = 0 ∧
      ∀ r ∈ Ioo 0 1, HasDerivAt p (tovRHS 1 (1 / (3 * Real.pi)) 1 r (p r)) r := by
  have hsq : Real.sqrt (1 - (8 / 9 : ℝ)) = 1 / 3 := by
    rw [show (1 : ℝ) - 8 / 9 = (1 / 3) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  have hden0 : 3 * Real.sqrt (1 - (8 / 9 : ℝ)) - 1 = 0 := by
    rw [hsq]
    norm_num
  have hA0 : interiorStarA (8 / 9) 1 0 = 0 := by
    unfold interiorStarA
    rw [starH, starW_at_zero, div_one, hden0]
    norm_num
  refine ⟨by norm_num, hden0, hA0, ?_⟩
  rintro ⟨p, hp_cont, hp_nonneg, hp_1, hp_tov⟩
  have hpi := Real.pi_pos
  have hρ : 0 < (1 : ℝ) / (3 * Real.pi) := by positivity
  have hcomp : starCompactness 1 (starEnclosedMass (1 / (3 * Real.pi)) 1) 1 1 = 8 / 9 := by
    unfold starCompactness starEnclosedMass
    field_simp [hpi.ne']
    norm_num
  have hlt1 : starCompactness 1 (starEnclosedMass (1 / (3 * Real.pi)) 1) 1 1 < 1 := by
    rw [hcomp]
    norm_num
  have hlt89 := (constantDensity_tov_unique_and_compactness_bound one_pos hρ one_pos one_pos
    hlt1 hp_cont hp_nonneg hp_1 hp_tov).1
  linarith

theorem negative_control_perturbed_grr_breaks_einstein :
    perturbedInteriorMetric (1 / 2) 1 1 = interiorStarMetric (1 / 2) 1 ∧
    einsteinTensor (perturbedInteriorMetric (1 / 2) 1 2) starWitnessPoint ≠
      (8 * Real.pi * 1 / 1 ^ 4) •
        interiorStarStressEnergy 1 (3 / (16 * Real.pi)) 1 1 starWitnessPoint := by
  refine ⟨?_, ?_⟩
  · funext x
    unfold perturbedInteriorMetric interiorStarMetric
    simp
  · intro hEq
    have h00 := congrFun (congrFun hEq 0) 0
    let ψp : ℝ → ℝ := fun r => 1 / (2 * r ^ 2) + 1 / 4
    have hopen : IsOpen {y : Coordinates | 0 < y 1} :=
      isOpen_lt continuous_const (continuous_apply (1 : Fin 4))
    have hmet : ∀ y ∈ {y : Coordinates | 0 < y 1},
        perturbedInteriorMetric (1 / 2) 1 2 y =
          sphericalStarMetric (starH (1 / 2) 1) ψp y := by
      intro y hy
      have hr : y 1 ≠ 0 := hy.ne'
      unfold perturbedInteriorMetric sphericalStarMetric staticSphericalMetric interiorStarA
        interiorStarB starRadicand
      congr 1
      ext i
      fin_cases i
      · rfl
      · change 2 * (1 - (1 / 2 : ℝ) * y 1 ^ 2 / 1 ^ 3)⁻¹ = (1 - y 1 ^ 2 * ψp (y 1))⁻¹
        dsimp only [ψp]
        have h1 : 1 - y 1 ^ 2 * (1 / (2 * y 1 ^ 2) + 1 / 4) =
            (1 - (1 / 2 : ℝ) * y 1 ^ 2 / 1 ^ 3) / 2 := by
          field_simp [hr]
          ring
        rw [h1, inv_div]
        exact (div_eq_mul_inv 2 _).symm
      · rfl
      · rfl
    have hin : starWitnessPoint ∈ U_int 1 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · change (0 : ℝ) < 1 / 2; norm_num
      · change (1 / 2 : ℝ) < 1; norm_num
      · change 0 < Real.pi / 2; linarith [Real.pi_pos]
      · change Real.pi / 2 < Real.pi; linarith [Real.pi_pos]
    have hcongr := einsteinTensor_congr_open hopen hmet
      (show starWitnessPoint ∈ {y : Coordinates | 0 < y 1} from hin.1)
    have hrad_pos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < starRadicand (1 / 2) 1 r := fun r hr =>
      starRadicand_pos_of_le (by norm_num) (by norm_num) hr.1.le hr.2.le
    have hζ_pos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < starH (1 / 2) 1 r := fun r hr =>
      starH_pos_of_le (by norm_num) (by norm_num) hr.1.le hr.2.le
    have hζ_diff : DifferentiableOn ℝ (starH (1 / 2) 1) (Ioo 0 1) := fun r hr =>
      (hasDerivAt_starH one_ne_zero (hrad_pos r hr)).2.differentiableAt.differentiableWithinAt
    have hζ'_diff : DifferentiableOn ℝ (deriv (starH (1 / 2) 1)) (Ioo 0 1) := fun r hr =>
      (hasDerivAt_deriv_starH one_ne_zero (hrad_pos r hr)).2.differentiableAt.differentiableWithinAt
    have hψp_d : ∀ r : ℝ, r ≠ 0 → HasDerivAt ψp (-(1 / r ^ 3)) r := by
      intro r hr
      dsimp only [ψp]
      have h1 : HasDerivAt (fun t : ℝ => 2 * t ^ 2) (4 * r) r := by
        have := (hasDerivAt_pow 2 r).const_mul 2
        convert this using 1
        ring
      have h2 := ((hasDerivAt_const r (1 : ℝ)).div h1 (by positivity)).add_const (1 / 4)
      refine h2.congr_deriv ?_
      field_simp [hr]
      ring
    have hψp_diff : DifferentiableOn ℝ ψp (Ioo 0 1) := fun r hr =>
      (hψp_d r hr.1.ne').differentiableAt.differentiableWithinAt
    have hψp_lt : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < 1 - r ^ 2 * ψp r := fun r hr => by
      dsimp only [ψp]
      have h1 : 1 - r ^ 2 * (1 / (2 * r ^ 2) + 1 / 4) = (1 - r ^ 2 / 2) / 2 := by
        field_simp [hr.1.ne']
        ring
      rw [h1]
      nlinarith [hr.1, hr.2]
    have hE := einsteinTensor_sphericalStarMetric hζ_pos hζ_diff hζ'_diff hψp_diff hψp_lt hin
    have hG00_p : einsteinTensor (perturbedInteriorMetric (1 / 2) 1 2) starWitnessPoint 0 0 =
        (11 / 4) * interiorStarA (1 / 2) 1 (1 / 2) := by
      rw [hcongr]
      have h0 := hE.2.1
      have hrw : starWitnessPoint 1 = 1 / 2 := rfl
      rw [hrw, (hψp_d (1 / 2) (by norm_num)).deriv] at h0
      dsimp only [ψp] at h0
      unfold interiorStarA
      linarith [h0]
    have hpi := Real.pi_pos
    have hρ : 0 < (3 : ℝ) / (16 * Real.pi) := by positivity
    have hM : starEnclosedMass (3 / (16 * Real.pi)) 1 = 1 / 4 := by
      unfold starEnclosedMass
      field_simp [hpi.ne']
      norm_num
    have hrs : constantDensitySchwarzschildRadius 1 (3 / (16 * Real.pi)) 1 1 = 1 / 2 := by
      unfold constantDensitySchwarzschildRadius starSchwarzschildRadius
      rw [hM]
      norm_num
    have hbuch : starCompactness 1 (starEnclosedMass (3 / (16 * Real.pi)) 1) 1 1 < 8 / 9 := by
      rw [hM]
      unfold starCompactness
      norm_num
    have hT := interiorStarStressEnergy_eq_diagonal one_pos hρ one_pos one_pos hbuch hin
    have hRHS00 : ((8 * Real.pi * 1 / 1 ^ 4) •
        interiorStarStressEnergy 1 (3 / (16 * Real.pi)) 1 1 starWitnessPoint) 0 0 =
        (3 / 2) * interiorStarA (1 / 2) 1 (1 / 2) := by
      rw [Matrix.smul_apply, smul_eq_mul, hT, Matrix.diagonal_apply_eq]
      simp only [Matrix.cons_val_zero]
      rw [hrs]
      change (8 * Real.pi * 1 / 1 ^ 4) * (3 / (16 * Real.pi) * 1 ^ 2 *
        interiorStarA (1 / 2) 1 (1 / 2)) = _
      field_simp [hpi.ne']
      ring
    rw [hG00_p, hRHS00] at h00
    have hApos : 0 < interiorStarA (1 / 2) 1 (1 / 2) :=
      pow_pos (starH_pos_of_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)) 2
    linarith

end BuchdahlBoundAndControls

assert_pure_kernel U_int
assert_pure_kernel starEnclosedMass
assert_pure_kernel starSchwarzschildRadius
assert_pure_kernel starCompactness
assert_pure_kernel constantDensitySchwarzschildRadius
assert_pure_kernel starRadicand
assert_pure_kernel starW
assert_pure_kernel starH
assert_pure_kernel interiorStarA
assert_pure_kernel interiorStarB
assert_pure_kernel interiorStarMetric
assert_pure_kernel sphericalStarMetric
assert_pure_kernel starPiecewiseMetric
assert_pure_kernel interiorPressureRatio
assert_pure_kernel centralPressureRatio
assert_pure_kernel interiorStarPressure
assert_pure_kernel staticFluidVelocity
assert_pure_kernel perfectFluidStressEnergy
assert_pure_kernel interiorStarStressEnergy
assert_pure_kernel tovRHS
assert_pure_kernel sphericalHypersurfaceExtrinsic
assert_pure_kernel buchdahlFlux
assert_pure_kernel starWitnessPoint
assert_pure_kernel exteriorWitnessPoint
assert_pure_kernel boundaryWitnessPoint
assert_pure_kernel tolmanIVZeta
assert_pure_kernel tolmanIVPsi
assert_pure_kernel perturbedInteriorMetric

assert_no_sorry einsteinTensor_sphericalStarMetric
assert_pure_kernel einsteinTensor_sphericalStarMetric
assert_statement_coupled einsteinTensor_sphericalStarMetric
  [einsteinTensor, sphericalStarMetric, CoordinateCurvature.raise, buchdahlFlux, U_int]

assert_no_sorry extrinsicCurvature_eq_neg_sqrtB_christoffel
assert_pure_kernel extrinsicCurvature_eq_neg_sqrtB_christoffel
assert_statement_coupled extrinsicCurvature_eq_neg_sqrtB_christoffel
  [sphericalHypersurfaceExtrinsic, CoordinateCurvature.christoffel,
   staticSphericalMetric, StaticSphericalHyp]

assert_no_sorry isOpen_U_int
assert_pure_kernel isOpen_U_int
assert_statement_coupled isOpen_U_int [U_int]

assert_no_sorry isPreconnected_U_int
assert_pure_kernel isPreconnected_U_int
assert_statement_coupled isPreconnected_U_int [U_int]

assert_no_sorry interiorStar_isMetricOn
assert_pure_kernel interiorStar_isMetricOn
assert_statement_coupled interiorStar_isMetricOn
  [CoordinateCurvature.IsMetricOn, interiorStarMetric, U_int]

assert_no_sorry interiorStar_isLorentzianAt
assert_pure_kernel interiorStar_isLorentzianAt
assert_statement_coupled interiorStar_isLorentzianAt
  [EinsteinFromClausius.IsLorentzianAt, interiorStarMetric, U_int]

assert_no_sorry interiorStar_center_regularity
assert_pure_kernel interiorStar_center_regularity
assert_statement_coupled interiorStar_center_regularity
  [interiorStarA, starH, interiorStarB]

assert_no_sorry interiorStar_riemann_2323
assert_pure_kernel interiorStar_riemann_2323
assert_statement_coupled interiorStar_riemann_2323
  [CoordinateCurvature.riemann, interiorStarMetric, U_int]

assert_no_sorry interiorStar_curved_of_pos
assert_pure_kernel interiorStar_curved_of_pos
assert_statement_coupled interiorStar_curved_of_pos
  [CoordinateCurvature.riemann, interiorStarMetric, U_int]

assert_no_sorry staticFluidVelocity_unit_timelike
assert_pure_kernel staticFluidVelocity_unit_timelike
assert_statement_coupled staticFluidVelocity_unit_timelike
  [staticFluidVelocity, interiorStarA, interiorStarMetric, U_int]

assert_no_sorry interiorStarStressEnergy_smooth_and_symm
assert_pure_kernel interiorStarStressEnergy_smooth_and_symm
assert_statement_coupled interiorStarStressEnergy_smooth_and_symm
  [CoordinateCurvature.Smooth, interiorStarStressEnergy, U_int,
   starCompactness, starEnclosedMass]

assert_no_sorry interiorStar_solves_einstein
assert_pure_kernel interiorStar_solves_einstein
assert_statement_coupled interiorStar_solves_einstein
  [einsteinTensor, interiorStarMetric, constantDensitySchwarzschildRadius,
   interiorStarStressEnergy, U_int, starCompactness, starEnclosedMass]

assert_no_sorry interiorStar_scalarCurvature
assert_pure_kernel interiorStar_scalarCurvature
assert_statement_coupled interiorStar_scalarCurvature
  [CoordinateCurvature.scalarCurvature, interiorStarMetric,
   constantDensitySchwarzschildRadius, interiorStarPressure, U_int,
   starCompactness, starEnclosedMass]

assert_no_sorry interiorStar_stressEnergy_divergence_eq_zero
assert_pure_kernel interiorStar_stressEnergy_divergence_eq_zero
assert_statement_coupled interiorStar_stressEnergy_divergence_eq_zero
  [CoordinateCurvature.divergence, interiorStarMetric,
   constantDensitySchwarzschildRadius, interiorStarStressEnergy, U_int,
   starCompactness, starEnclosedMass]

assert_no_sorry interiorStar_satisfies_clausius
assert_pure_kernel interiorStar_satisfies_clausius
assert_statement_coupled interiorStar_satisfies_clausius
  [EinsteinFromClausius.ClausiusOnEveryLocalHorizon, interiorStarMetric,
   constantDensitySchwarzschildRadius, interiorStarStressEnergy, U_int,
   starCompactness, starEnclosedMass]

assert_no_sorry interiorStarPressure_solves_tov
assert_pure_kernel interiorStarPressure_solves_tov
assert_statement_coupled interiorStarPressure_solves_tov
  [interiorStarPressure, tovRHS, starCompactness, starEnclosedMass]

assert_no_sorry interiorStarPressure_profile
assert_pure_kernel interiorStarPressure_profile
assert_statement_coupled interiorStarPressure_profile
  [interiorStarPressure, starCompactness, starEnclosedMass]

assert_no_sorry interiorStar_central_pressure_dominant_energy_iff
assert_pure_kernel interiorStar_central_pressure_dominant_energy_iff
assert_statement_coupled interiorStar_central_pressure_dominant_energy_iff
  [interiorStarPressure, starCompactness, starEnclosedMass]

assert_no_sorry constantDensity_tov_unique_and_compactness_bound
assert_pure_kernel constantDensity_tov_unique_and_compactness_bound
assert_statement_coupled constantDensity_tov_unique_and_compactness_bound
  [tovRHS, interiorStarPressure, starCompactness, starEnclosedMass]

assert_no_sorry interiorStar_matches_schwarzschild_at_boundary
assert_pure_kernel interiorStar_matches_schwarzschild_at_boundary
assert_statement_coupled interiorStar_matches_schwarzschild_at_boundary
  [interiorStarMetric, schwarzschildMetric, interiorStarA, schwarzschildF,
   sphericalHypersurfaceExtrinsic, interiorStarB, schwarzschildGrr]

assert_no_sorry interiorStar_grr_deriv_jump_at_boundary
assert_pure_kernel interiorStar_grr_deriv_jump_at_boundary
assert_statement_coupled interiorStar_grr_deriv_jump_at_boundary
  [interiorStarB, schwarzschildGrr]

assert_no_sorry starPiecewiseMetric_global_solution
assert_pure_kernel starPiecewiseMetric_global_solution
assert_statement_coupled starPiecewiseMetric_global_solution
  [starPiecewiseMetric, einsteinTensor, interiorStarStressEnergy,
   CoordinateCurvature.divergence, U_int, U_ext, interiorStarMetric,
   schwarzschildMetric, interiorStarPressure, interiorStarA, schwarzschildF,
   sphericalHypersurfaceExtrinsic, interiorStarB, schwarzschildGrr,
   starEnclosedMass, starSchwarzschildRadius, starCompactness]

assert_no_sorry compactness_lt_eight_ninths_iff
assert_pure_kernel compactness_lt_eight_ninths_iff
assert_statement_coupled compactness_lt_eight_ninths_iff
  [starCompactness]

assert_no_sorry centralPressureRatio_tendsto_atTop_eight_ninths
assert_pure_kernel centralPressureRatio_tendsto_atTop_eight_ninths
assert_statement_coupled centralPressureRatio_tendsto_atTop_eight_ninths
  [centralPressureRatio]

assert_no_sorry buchdahl_compactness_bound
assert_pure_kernel buchdahl_compactness_bound
assert_statement_coupled buchdahl_compactness_bound
  [einsteinTensor, sphericalStarMetric, CoordinateCurvature.raise,
   buchdahlFlux, U_int, starH]

assert_no_sorry buchdahl_compactness_bound_physical
assert_pure_kernel buchdahl_compactness_bound_physical
assert_statement_coupled buchdahl_compactness_bound_physical
  [einsteinTensor, sphericalStarMetric, CoordinateCurvature.raise,
   buchdahlFlux, U_int, starSchwarzschildRadius, starCompactness]

assert_no_sorry concrete_star_half_compactness_witness
assert_pure_kernel concrete_star_half_compactness_witness
assert_statement_coupled concrete_star_half_compactness_witness
  [starEnclosedMass, constantDensitySchwarzschildRadius, starCompactness,
   starWitnessPoint, U_int, exteriorWitnessPoint, U_ext,
   CoordinateCurvature.IsMetricOn, interiorStarMetric, einsteinTensor,
   starPiecewiseMetric, interiorStarStressEnergy, boundaryWitnessPoint,
   schwarzschildMetric, interiorStarPressure, CoordinateCurvature.riemann]

assert_no_sorry tolmanIV_nonconstant_buchdahl_witness
assert_pure_kernel tolmanIV_nonconstant_buchdahl_witness
assert_statement_coupled tolmanIV_nonconstant_buchdahl_witness
  [tolmanIVZeta, tolmanIVPsi, buchdahlFlux, U_int, CoordinateCurvature.raise,
   einsteinTensor, sphericalStarMetric, starH]

assert_no_sorry negative_control_buchdahl_limit_eight_ninths
assert_pure_kernel negative_control_buchdahl_limit_eight_ninths
assert_statement_coupled negative_control_buchdahl_limit_eight_ninths
  [interiorStarA, tovRHS]

assert_no_sorry negative_control_perturbed_grr_breaks_einstein
assert_pure_kernel negative_control_perturbed_grr_breaks_einstein
assert_statement_coupled negative_control_perturbed_grr_breaks_einstein
  [perturbedInteriorMetric, interiorStarMetric, einsteinTensor,
   starWitnessPoint, interiorStarStressEnergy]

end PhysProof.Physics.Gravity.InteriorSchwarzschildStar
