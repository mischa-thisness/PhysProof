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
  sorry

theorem extrinsicCurvature_eq_neg_sqrtB_christoffel {A B : ℝ → ℝ} {U : Set Coordinates}
    {x : Coordinates} (h : StaticSphericalHyp A B U) (hx : x ∈ U) (hBpos : 0 < B (x 1))
    {a b : Fin 4} (ha : a ≠ 1) (hb : b ≠ 1) :
    sphericalHypersurfaceExtrinsic A B (x 1) (x 2) a b =
      -Real.sqrt (B (x 1)) * christoffel (staticSphericalMetric A B) 1 a b x := by
  sorry

end GeneralStaticSpherical

section InteriorGeometry

theorem isOpen_U_int (R : ℝ) : IsOpen (U_int R) := by
  sorry

theorem isPreconnected_U_int (R : ℝ) : IsPreconnected (U_int R) := by
  sorry

theorem interiorStar_isMetricOn {r_s R : ℝ} (hr_s0 : 0 ≤ r_s)
    (hr_s : r_s < (8 / 9) * R) :
    IsMetricOn (interiorStarMetric r_s R) (U_int R) := by
  sorry

theorem interiorStar_isLorentzianAt {r_s R : ℝ} (hr_s0 : 0 ≤ r_s)
    (hr_s : r_s < (8 / 9) * R) {x : Coordinates} (hx : x ∈ U_int R) :
    IsLorentzianAt (interiorStarMetric r_s R) x := by
  sorry

theorem interiorStar_center_regularity {r_s R : ℝ} (hr_s0 : 0 ≤ r_s)
    (hr_s : r_s < (8 / 9) * R) :
    interiorStarA r_s R 0 = starH r_s R 0 ^ 2 ∧
    0 < interiorStarA r_s R 0 ∧
    interiorStarB r_s R 0 = 1 ∧
    HasDerivAt (interiorStarA r_s R) 0 0 ∧
    HasDerivAt (interiorStarB r_s R) 0 0 := by
  sorry

theorem interiorStar_riemann_2323 {r_s R : ℝ} (hr_s0 : 0 ≤ r_s)
    (hr_s : r_s < (8 / 9) * R) {x : Coordinates} (hx : x ∈ U_int R) :
    R ^ 3 * riemann (interiorStarMetric r_s R) 2 3 2 3 x =
      r_s * x 1 ^ 2 * Real.sin (x 2) ^ 2 := by
  sorry

theorem interiorStar_curved_of_pos {r_s R : ℝ} (hr_s0 : 0 < r_s)
    (hr_s : r_s < (8 / 9) * R) {x : Coordinates} (hx : x ∈ U_int R) :
    riemann (interiorStarMetric r_s R) 2 3 2 3 x ≠ 0 := by
  sorry

end InteriorGeometry

section InteriorMatterAndEinstein

theorem staticFluidVelocity_unit_timelike {r_s R : ℝ} (hr_s0 : 0 ≤ r_s)
    (hr_s : r_s < (8 / 9) * R) {x : Coordinates} (hx : x ∈ U_int R) :
    let u := staticFluidVelocity (interiorStarA r_s R)
    u x ⬝ᵥ (interiorStarMetric r_s R x *ᵥ u x) = -1 := by
  sorry

theorem interiorStarStressEnergy_smooth_and_symm {G ρ₀ R c : ℝ}
    (hG : 0 < G) (hρ : 0 < ρ₀) (hR : 0 < R) (hc : 0 < c)
    (hbuch : starCompactness G (starEnclosedMass ρ₀ R) R c < 8 / 9) :
    Smooth (U_int R) (interiorStarStressEnergy G ρ₀ R c) ∧
    ∀ x ∈ U_int R, (interiorStarStressEnergy G ρ₀ R c x)ᵀ =
      interiorStarStressEnergy G ρ₀ R c x := by
  sorry

theorem interiorStar_solves_einstein {G ρ₀ R c : ℝ}
    (hG : 0 < G) (hρ : 0 < ρ₀) (hR : 0 < R) (hc : 0 < c)
    (hbuch : starCompactness G (starEnclosedMass ρ₀ R) R c < 8 / 9) :
    ∀ x ∈ U_int R,
      einsteinTensor
          (interiorStarMetric (constantDensitySchwarzschildRadius G ρ₀ R c) R) x =
        (8 * Real.pi * G / c ^ 4) • interiorStarStressEnergy G ρ₀ R c x := by
  sorry

theorem interiorStar_scalarCurvature {G ρ₀ R c : ℝ}
    (hG : 0 < G) (hρ : 0 < ρ₀) (hR : 0 < R) (hc : 0 < c)
    (hbuch : starCompactness G (starEnclosedMass ρ₀ R) R c < 8 / 9) :
    ∀ x ∈ U_int R,
      scalarCurvature
          (interiorStarMetric (constantDensitySchwarzschildRadius G ρ₀ R c) R) x =
        (8 * Real.pi * G / c ^ 4) *
          (ρ₀ * c ^ 2 - 3 * interiorStarPressure G ρ₀ R c (x 1)) := by
  sorry

theorem interiorStar_stressEnergy_divergence_eq_zero {G ρ₀ R c : ℝ}
    (hG : 0 < G) (hρ : 0 < ρ₀) (hR : 0 < R) (hc : 0 < c)
    (hbuch : starCompactness G (starEnclosedMass ρ₀ R) R c < 8 / 9) :
    ∀ x ∈ U_int R, ∀ e : Fin 4,
      divergence
        (interiorStarMetric (constantDensitySchwarzschildRadius G ρ₀ R c) R)
        (interiorStarStressEnergy G ρ₀ R c) e x = 0 := by
  sorry

theorem interiorStar_satisfies_clausius {G ρ₀ R ħ : ℝ}
    (hG : 0 < G) (hρ : 0 < ρ₀) (hR : 0 < R) (hħ : 0 < ħ)
    (hbuch : starCompactness G (starEnclosedMass ρ₀ R) R 1 < 8 / 9) :
    ClausiusOnEveryLocalHorizon
      (interiorStarMetric (constantDensitySchwarzschildRadius G ρ₀ R 1) R)
      (interiorStarStressEnergy G ρ₀ R 1) (U_int R) ħ (1 / (4 * G * ħ)) := by
  sorry

end InteriorMatterAndEinstein

section TOVAndPressureProfile

theorem interiorStarPressure_solves_tov {G ρ₀ R c : ℝ}
    (hG : 0 < G) (hρ : 0 < ρ₀) (hR : 0 < R) (hc : 0 < c)
    (hbuch : starCompactness G (starEnclosedMass ρ₀ R) R c < 8 / 9)
    {r : ℝ} (hr : r ∈ Ioo 0 R) :
    HasDerivAt (interiorStarPressure G ρ₀ R c)
      (tovRHS G ρ₀ c r (interiorStarPressure G ρ₀ R c r)) r := by
  sorry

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
  sorry

theorem interiorStar_central_pressure_dominant_energy_iff {G ρ₀ R c : ℝ}
    (hG : 0 < G) (hρ : 0 < ρ₀) (hR : 0 < R) (hc : 0 < c)
    (hbuch : starCompactness G (starEnclosedMass ρ₀ R) R c < 8 / 9) :
    interiorStarPressure G ρ₀ R c 0 ≤ ρ₀ * c ^ 2 ↔
      starCompactness G (starEnclosedMass ρ₀ R) R c ≤ 3 / 4 := by
  sorry

theorem constantDensity_tov_unique_and_compactness_bound {G ρ₀ R c : ℝ} {p : ℝ → ℝ}
    (hG : 0 < G) (hρ : 0 < ρ₀) (hR : 0 < R) (hc : 0 < c)
    (hlt1 : starCompactness G (starEnclosedMass ρ₀ R) R c < 1)
    (hp_cont : ContinuousOn p (Icc 0 R))
    (hp_nonneg : ∀ r ∈ Icc 0 R, 0 ≤ p r)
    (hp_R : p R = 0)
    (hp_tov : ∀ r ∈ Ioo 0 R, HasDerivAt p (tovRHS G ρ₀ c r (p r)) r) :
    starCompactness G (starEnclosedMass ρ₀ R) R c < 8 / 9 ∧
    ∀ r ∈ Icc 0 R, p r = interiorStarPressure G ρ₀ R c r := by
  sorry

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
  sorry

theorem interiorStar_grr_deriv_jump_at_boundary {r_s R : ℝ}
    (hr_s0 : 0 < r_s) (hr_s : r_s < (8 / 9) * R) :
    (R - r_s) ^ 2 * (deriv (interiorStarB r_s R) R - deriv (schwarzschildGrr r_s) R) =
      3 * r_s ∧
    deriv (interiorStarB r_s R) R ≠ deriv (schwarzschildGrr r_s) R := by
  sorry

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
  sorry

end BoundaryJunction

section BuchdahlBoundAndControls

theorem compactness_lt_eight_ninths_iff {G M R c : ℝ}
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hc : 0 < c)
    (hsub : 0 < 1 - starCompactness G M R c) :
    0 < starCompactness G M R c ∧
    (1 < 3 * Real.sqrt (1 - starCompactness G M R c) ↔
      2 * G * M / (R * c ^ 2) < 8 / 9) := by
  sorry

theorem centralPressureRatio_tendsto_atTop_eight_ninths :
    Tendsto centralPressureRatio (𝓝[<] (8 / 9 : ℝ)) atTop := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

theorem negative_control_buchdahl_limit_eight_ninths :
    0 < 1 - (8 / 9 : ℝ) ∧
    3 * Real.sqrt (1 - (8 / 9 : ℝ)) - 1 = 0 ∧
    interiorStarA (8 / 9) 1 0 = 0 ∧
    ¬ ∃ p : ℝ → ℝ,
      ContinuousOn p (Icc 0 1) ∧
      (∀ r ∈ Icc 0 1, 0 ≤ p r) ∧
      p 1 = 0 ∧
      ∀ r ∈ Ioo 0 1, HasDerivAt p (tovRHS 1 (1 / (3 * Real.pi)) 1 r (p r)) r := by
  sorry

theorem negative_control_perturbed_grr_breaks_einstein :
    perturbedInteriorMetric (1 / 2) 1 1 = interiorStarMetric (1 / 2) 1 ∧
    einsteinTensor (perturbedInteriorMetric (1 / 2) 1 2) starWitnessPoint ≠
      (8 * Real.pi * 1 / 1 ^ 4) •
        interiorStarStressEnergy 1 (3 / (16 * Real.pi)) 1 1 starWitnessPoint := by
  sorry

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

end PhysProof.Physics.Gravity.InteriorSchwarzschildStar
