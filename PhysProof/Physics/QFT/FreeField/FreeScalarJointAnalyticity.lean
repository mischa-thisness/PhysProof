/-
Copyright (c) 2026 PhysProof Contributors.
Released under CC0 1.0 Universal (Public Domain Dedication) as described in LICENSE.
-/

/- @dashboard
id: free_scalar_joint_analyticity
label: Free-Scalar Joint Analyticity & Local Reeh–Schlieder
phase: 6
difficulty: hard
blocks:
blockedBy: free_scalar_separated_covariance_nonzero, free_scalar_vacuum_cyclicity
desc: General 4-variable polydisc Cauchy integral & 4D Goursat analyticity on ℂ⁴, real-centered locality power-series & edge-of-the-wedge rigidity, and the full local Reeh–Schlieder theorem (cyclicity + separating property + operator-level entanglement rigidity) for massive free-scalar QFT.
relevance: Upgrades pointwise complex Fréchet differentiability on the continuation domain to joint 4-variable AnalyticOnNhd, explicit multi-index Cauchy estimates, connected edge-of-the-wedge identity, and full local Reeh–Schlieder cyclicity and separating theorems.
diffRationale: Combines iterated torus Cauchy integrals, canonical monomial multilinear series, 1D Morera real-axis gluing, right-to-left translation chains, and local-translate one-particle density.
ref: Streater–Wightman (PCT, Spin and Statistics, and All That, Ch. 2–4); Reed–Simon II
-/

import PhysProof.Physics.QFT.FreeField.FreeScalarSeparatedCovarianceNonzero
import PhysProof.Physics.QFT.FreeField.FreeScalarVacuumCyclicity
import PhysProof.Physics.QFT.FreeField.FreeScalarLocalRealKleinGordon
import PhysProof.Physics.QFT.FreeField.TubeDensity.Pieces
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import PhysProof.Util.AssertPureKernel

/-!
# Joint 4-Variable Analyticity, Polydisc Power Series & Local Reeh–Schlieder for Free-Scalar QFT

This module proves four pure-kernel pillars for the massive free scalar quantum field theory on
four-dimensional Minkowski spacetime:

* **Pillar A (4-Variable Polydisc Cauchy Integral Formula & 4D Goursat Analyticity on `ℂ⁴`):**
  Iterated normalized-torus Cauchy integral representation in arbitrary finite dimension `d`,
  exact multi-index Cauchy coefficient estimates `‖polydiscCoeff f z₀ r α‖ ≤ M / r ^ (∑ i, α i)`,
  convergent 4-index power series on the full open polydisc `ball 0 r`, full Mathlib
  `FormalMultilinearSeries` (`polydiscSeries`) with `HasFPowerSeriesOnBall` of radius
  `ENNReal.ofReal r`, and the 4D polydisc Goursat theorem
  `IsOpen U → DifferentiableOn ℂ f U → AnalyticOnNhd ℂ f U`.
* **Pillar B (Joint 4-Variable Analyticity & Connected Edge-of-the-Wedge Rigidity):**
  `AnalyticOnNhd ℂ` for `correlation`, `observableCorrelation`, `lower`, and the global
  `continuation` on `continuationDomain O V`; real-centered locality polydisc power-series and
  uniform multi-index Cauchy certificates on every `Patch O V`; connectedness of
  `continuationDomain O V`; global edge-of-the-wedge identity from any nonempty open real locality
  window to all of `continuationDomain O V` and all real spacetime translations in both operator
  orderings; and vacuum variance rigidity.
* **Pillar C (Full Local Reeh–Schlieder Theorem — Cyclicity, Separating Property & Rigidity):**
  Future-tube propagation of vanishing translation matrix elements from any open real ball,
  right-to-left translation-chain induction, one-particle local-translate density via
  `TubeDensity.eq_zero_of_local` and compact cutoffs, the full local Reeh–Schlieder vacuum
  cyclicity theorem `local_reeh_schlieder` for every nonempty open region `O ⊆ ℝ⁴`, the vacuum
  separating property for regions with open causal complement (in particular every bounded region),
  and operator-level vacuum entanglement rigidity.
* **Pillar D (Non-Degenerate & Negative Controls):**
  Nonconstant joint-analytic separated-box control with exponential imaginary-time decay and
  explicit nonzero higher polydisc Taylor coefficient, concrete unit-box Reeh–Schlieder and
  separating control, and negative controls for `z ↦ star (z 0)`, empty-region cyclicity, and the
  unbounded hyperbola boundary obstruction.
-/

set_option autoImplicit false

noncomputable section
open Set Filter Metric MeasureTheory Complex
open scoped Topology BigOperators NNReal ENNReal Interval

namespace PhysProof.FreeScalarJointAnalyticity

open BoseFockSpace FockAntiunitary FreeScalarLocalAlgebras FreeScalarVacuumAlgebraNet
open FreeScalarMassiveJointSupport FreeScalarEuclideanDecay FreeScalarTranslationSpectrum
open FreeScalarFutureTubeCorrelation FreeScalarTubeBoundaryGluing
open FreeScalarLocalityBoundaryMatching FreeScalarLocalityAmbientExtension
open FreeScalarLocalityDomainExtension FreeScalarSeparatedCovarianceNonzero
open FreeScalarNormControlledApproximation FreeScalarSubregionClustering

/-! ## Pillar A — General Polydisc Cauchy Integral Formula & Goursat/Osgood Analyticity on `ℂ⁴` -/

/-- Normalized Haar probability measure on the `d`-dimensional unit torus `UnitAddTorus (Fin d)`. -/
abbrev torusMeasure (d : ℕ) : Measure (UnitAddTorus (Fin d)) :=
  Measure.pi (fun _ : Fin d => AddCircle.haarAddCircle)

section PolydiscCauchy

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

/-- One-dimensional normalized Cauchy kernel on the unit circle for radius `r` and offset `h`. -/
def cauchyKernel1D (r : ℝ) (h : ℂ) (t : UnitAddCircle) : ℂ :=
  ((r : ℂ) * fourier (1 : ℤ) t) * ((r : ℂ) * fourier (1 : ℤ) t - h)⁻¹

/-- `d`-dimensional product Cauchy kernel on the unit torus `UnitAddTorus (Fin d)`. -/
def cauchyKernel {d : ℕ} (r : ℝ) (h : Fin d → ℂ) (θ : UnitAddTorus (Fin d)) : ℂ :=
  ∏ i : Fin d, cauchyKernel1D r (h i) (θ i)

/-- Distinguished boundary torus of the polydisc of center `z₀` and radius `r`. -/
def torusPoint {d : ℕ} (z₀ : Fin d → ℂ) (r : ℝ) (θ : UnitAddTorus (Fin d)) : Fin d → ℂ :=
  fun i => z₀ i + (r : ℂ) * fourier (1 : ℤ) (θ i)

theorem norm_fourier_apply (k : ℤ) (t : UnitAddCircle) : ‖fourier k t‖ = 1 := by
  simp [fourier_apply]

theorem fourier_neg_nat_eq_pow (k : ℕ) (t : UnitAddCircle) :
    fourier (-(k : ℤ)) t = (fourier (-1 : ℤ) t) ^ k := by
  induction t using QuotientAddGroup.induction_on with
  | H x =>
    simp only [fourier_coe_apply, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring

theorem fourier_one_mul_neg_one (t : UnitAddCircle) :
    fourier (1 : ℤ) t * fourier (-1 : ℤ) t = 1 := by
  induction t using QuotientAddGroup.induction_on with
  | H x =>
    simp only [fourier_coe_apply, ← Complex.exp_add]
    have h0 : 2 * ↑Real.pi * I * ↑(1 : ℤ) * ↑x / ↑(1 : ℝ) +
        2 * ↑Real.pi * I * ↑(-1 : ℤ) * ↑x / ↑(1 : ℝ) = 0 := by
      push_cast
      ring
    rw [h0, Complex.exp_zero]

theorem torusPoint_mem_closedBall {d : ℕ} (z₀ : Fin d → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (θ : UnitAddTorus (Fin d)) : torusPoint z₀ r θ ∈ closedBall z₀ r := by
  rw [mem_closedBall, dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg hr).mpr
  intro i
  simp [torusPoint, abs_of_nonneg hr]

theorem continuous_torusPoint {d : ℕ} (z₀ : Fin d → ℂ) (r : ℝ) :
    Continuous (torusPoint z₀ r) := by
  apply continuous_pi
  intro i
  exact continuous_const.add (continuous_const.mul ((fourier (1 : ℤ)).continuous.comp
    (continuous_apply i)))

theorem cauchyKernel1D_denom_ne_zero {r : ℝ} {h : ℂ} (hh : ‖h‖ < r) (t : UnitAddCircle) :
    (r : ℂ) * fourier (1 : ℤ) t - h ≠ 0 := by
  intro he
  have h1 : (r : ℂ) * fourier (1 : ℤ) t = h := sub_eq_zero.mp he
  have h2 : ‖(r : ℂ) * fourier (1 : ℤ) t‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_fourier_apply, mul_one,
      abs_of_pos (lt_of_le_of_lt (norm_nonneg h) hh)]
  rw [h1] at h2
  linarith

theorem cauchyKernel1D_eq_geom_inv {r : ℝ} (hr : 0 < r) {h : ℂ} (hh : ‖h‖ < r)
    (t : UnitAddCircle) :
    cauchyKernel1D r h t = (1 - (r : ℂ)⁻¹ * fourier (-1 : ℤ) t * h)⁻¹ := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hf0 : fourier (1 : ℤ) t ≠ 0 := by
    intro hz
    have := norm_fourier_apply 1 t
    rw [hz, norm_zero] at this
    exact zero_ne_one this
  have hmul : (r : ℂ) * fourier (1 : ℤ) t * (1 - (r : ℂ)⁻¹ * fourier (-1 : ℤ) t * h) =
      (r : ℂ) * fourier (1 : ℤ) t - h := by
    calc
      (r : ℂ) * fourier (1 : ℤ) t * (1 - (r : ℂ)⁻¹ * fourier (-1 : ℤ) t * h)
          = (r : ℂ) * fourier (1 : ℤ) t -
              ((r : ℂ) * (r : ℂ)⁻¹) * (fourier (1 : ℤ) t * fourier (-1 : ℤ) t) * h := by ring
      _ = (r : ℂ) * fourier (1 : ℤ) t - h := by
        rw [mul_inv_cancel₀ hr0, fourier_one_mul_neg_one, one_mul, one_mul]
  have h1 : 1 - (r : ℂ)⁻¹ * fourier (-1 : ℤ) t * h ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hmul
    exact cauchyKernel1D_denom_ne_zero hh t hmul.symm
  unfold cauchyKernel1D
  rw [← hmul, mul_inv, mul_inv_cancel_left₀ (mul_ne_zero hr0 hf0)]

theorem continuous_cauchyKernel1D {r : ℝ} {h : ℂ} (hh : ‖h‖ < r) :
    Continuous (cauchyKernel1D r h) := by
  unfold cauchyKernel1D
  refine (continuous_const.mul (fourier (1 : ℤ)).continuous).mul ?_
  exact ((continuous_const.mul (fourier (1 : ℤ)).continuous).sub continuous_const).inv₀
    (cauchyKernel1D_denom_ne_zero hh)

private theorem continuous_finset_prod' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∏ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    have heq : (fun a => ∏ j ∈ insert i s, f j a) = fun a => f i a * ∏ j ∈ s, f j a := by
      funext a
      exact Finset.prod_insert hi
    rw [heq]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem continuous_cauchyKernel {d : ℕ} {r : ℝ}
    {h : Fin d → ℂ} (hh : h ∈ ball (0 : Fin d → ℂ) r) :
    Continuous (cauchyKernel r h) := by
  unfold cauchyKernel
  refine continuous_finset_prod' Finset.univ fun i _ => ?_
  have hi : ‖h i‖ < r := (norm_le_pi_norm h i).trans_lt (by simpa [mem_ball_zero_iff] using hh)
  exact (continuous_cauchyKernel1D hi).comp (continuous_apply i)

theorem hasSum_cauchyKernel1D {r : ℝ} (hr : 0 < r) {h : ℂ} (hh : ‖h‖ < r)
    (t : UnitAddCircle) :
    HasSum (fun k : ℕ => ((r : ℂ) ^ k)⁻¹ * fourier (-(k : ℤ)) t * h ^ k)
      (cauchyKernel1D r h t) := by
  let q : ℂ := (r : ℂ)⁻¹ * fourier (-1 : ℤ) t * h
  have hq : ‖q‖ < 1 := by
    have hnorm : ‖q‖ = ‖h‖ / r := by
      simp only [q, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
        norm_fourier_apply, mul_one, div_eq_inv_mul]
    rw [hnorm, div_lt_one hr]
    exact hh
  have hs := hasSum_geometric_of_norm_lt_one hq
  rw [cauchyKernel1D_eq_geom_inv hr hh t]
  refine hs.congr_fun fun k => ?_
  simp only [q, mul_pow, inv_pow, ← fourier_neg_nat_eq_pow]

/-- One-dimensional torus Cauchy integral formula from Mathlib's circle Cauchy integral. -/
theorem torusCauchy1D {g : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hg : DiffContOnCl ℂ g (ball c r)) {h : ℂ} (hh : ‖h‖ < r) :
    (∫ t : UnitAddCircle, cauchyKernel1D r h t * g (c + (r : ℂ) * fourier (1 : ℤ) t)) =
      g (c + h) := by
  let F : UnitAddCircle → ℂ := fun t => cauchyKernel1D r h t * g (c + (r : ℂ) * fourier (1 : ℤ) t)
  have hfc : fourierCoeff F 0 = ∫ t : UnitAddCircle, F t := by
    simp only [fourierCoeff, neg_zero, fourier_zero, one_smul]
    rfl
  rw [← hfc, fourierCoeff_eq_intervalIntegral F 0 0]
  simp only [neg_zero, fourier_zero, one_smul, div_one, zero_add]
  have h2pi_real : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  have h2piI : (2 * Real.pi * I : ℂ) ≠ 0 := mul_ne_zero h2pi hI
  have hcircle0 : ∮ ζ in C(c, r), (ζ - (c + h))⁻¹ • g ζ = (2 * Real.pi * I : ℂ) • g (c + h) :=
    hg.circleIntegral_sub_inv_smul (by simpa [mem_ball, dist_eq_norm] using hh)
  have hcircle : (2 * Real.pi * I : ℂ)⁻¹ •
      ∮ ζ in C(c, r), (ζ - (c + h))⁻¹ • g ζ = g (c + h) := by
    rw [hcircle0, smul_smul, inv_mul_cancel₀ h2piI, one_smul]
  rw [← hcircle, circleIntegral]
  let φ : ℝ → ℂ := fun θ => deriv (circleMap c r) θ • ((circleMap c r θ - (c + h))⁻¹ •
    g (circleMap c r θ))
  have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
    (c := 2 * Real.pi) φ h2pi_real
  simp only [mul_zero, mul_one] at hcomp
  have hpt (t : ℝ) : F (t : UnitAddCircle) = I⁻¹ * φ (2 * Real.pi * t) := by
    have hf1 : fourier (1 : ℤ) (t : UnitAddCircle) =
        Complex.exp ((2 * Real.pi * t : ℝ) * I) := by
      rw [fourier_coe_apply]
      congr 1
      push_cast
      ring
    have hcm : circleMap c r (2 * Real.pi * t) =
        c + (r : ℂ) * fourier (1 : ℤ) (t : UnitAddCircle) := by
      simp [circleMap, hf1]
    have hd : deriv (circleMap c r) (2 * Real.pi * t) =
        (r : ℂ) * fourier (1 : ℤ) (t : UnitAddCircle) * I := by
      rw [deriv_circleMap]
      simp [circleMap, hf1]
    have hsub : c + (r : ℂ) * fourier (1 : ℤ) (t : UnitAddCircle) - (c + h) =
        (r : ℂ) * fourier (1 : ℤ) (t : UnitAddCircle) - h := by ring
    simp only [F, φ, cauchyKernel1D, smul_eq_mul, hcm, hd, hsub]
    calc
      (r : ℂ) * fourier (1 : ℤ) (t : UnitAddCircle) *
          ((r : ℂ) * fourier (1 : ℤ) (t : UnitAddCircle) - h)⁻¹ *
          g (c + (r : ℂ) * fourier (1 : ℤ) (t : UnitAddCircle))
          = (I⁻¹ * I) * ((r : ℂ) * fourier (1 : ℤ) (t : UnitAddCircle) *
            ((r : ℂ) * fourier (1 : ℤ) (t : UnitAddCircle) - h)⁻¹ *
            g (c + (r : ℂ) * fourier (1 : ℤ) (t : UnitAddCircle))) := by
              rw [inv_mul_cancel₀ hI, one_mul]
      _ = I⁻¹ * ((r : ℂ) * fourier (1 : ℤ) (t : UnitAddCircle) * I *
            (((r : ℂ) * fourier (1 : ℤ) (t : UnitAddCircle) - h)⁻¹ *
            g (c + (r : ℂ) * fourier (1 : ℤ) (t : UnitAddCircle)))) := by ring
  have hint : (∫ t in (0 : ℝ)..1, F (t : UnitAddCircle)) =
      I⁻¹ * ∫ t in (0 : ℝ)..1, φ (2 * Real.pi * t) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun t _ => hpt t)
  rw [hint, hcomp]
  have hreal_smul : ∀ (a : ℝ) (z : ℂ), a • z = (a : ℂ) * z := fun a z => by
    rw [Complex.real_smul]
  change I⁻¹ * ((2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ) =
    (2 * (Real.pi : ℂ) * I)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ
  rw [hreal_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat, ← mul_assoc]
  congr 1
  field_simp [h2pi, hI]

theorem continuous_cons_torus {d : ℕ} :
    Continuous (fun p : UnitAddCircle × UnitAddTorus (Fin d) =>
      (Fin.cons p.1 p.2 : UnitAddTorus (Fin (d + 1)))) := by
  apply continuous_pi
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · exact continuous_fst
  · exact (continuous_apply k).comp continuous_snd

/-- `d`-dimensional polydisc Cauchy integral formula on `UnitAddTorus (Fin d)` by induction on `d`. -/
theorem polydisc_cauchy_integral :
    ∀ {d : ℕ} {f : (Fin d → ℂ) → ℂ} {z₀ : Fin d → ℂ} {r : ℝ},
      0 < r → (∀ z ∈ closedBall z₀ r, DifferentiableAt ℂ f z) →
      ∀ {h : Fin d → ℂ}, h ∈ ball (0 : Fin d → ℂ) r →
        (∫ θ : UnitAddTorus (Fin d), cauchyKernel r h θ * f (torusPoint z₀ r θ)) = f (z₀ + h)
  | 0, f, z₀, r, _, _, h, _ => by
    have hpt (θ : UnitAddTorus (Fin 0)) : torusPoint z₀ r θ = z₀ + h := Subsingleton.elim _ _
    simp [cauchyKernel, hpt]
  | d + 1, f, z₀, r, hr, hf, h, hh => by
    have hcont_f : ContinuousOn f (closedBall z₀ r) := fun z hz =>
      (hf z hz).continuousAt.continuousWithinAt
    let H : UnitAddTorus (Fin (d + 1)) → ℂ := fun θ =>
      cauchyKernel r h θ * f (torusPoint z₀ r θ)
    have hcont_H : Continuous H :=
      (continuous_cauchyKernel hh).mul
        (hcont_f.comp_continuous (continuous_torusPoint z₀ r) (torusPoint_mem_closedBall z₀ hr.le))
    have hcont_prod : Continuous (fun p : UnitAddCircle × UnitAddTorus (Fin d) =>
        H (Fin.cons p.1 p.2)) := hcont_H.comp continuous_cons_torus
    have hint : Integrable (fun p : UnitAddCircle × UnitAddTorus (Fin d) =>
        H (Fin.cons p.1 p.2)) (volume.prod volume) :=
      hcont_prod.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => UnitAddCircle) 0).symm
    have hcomp_eq : (∫ θ : UnitAddTorus (Fin (d + 1)), H θ) =
        ∫ p : UnitAddCircle × UnitAddTorus (Fin d), H (Fin.cons p.1 p.2) ∂(volume.prod volume) := by
      rw [← hmp.integral_comp' H]
      apply integral_congr_ae
      filter_upwards [] with p
      change H ((0 : Fin (d + 1)).insertNth p.1 p.2) = H (Fin.cons p.1 p.2)
      simp
    rw [show (∫ θ, cauchyKernel r h θ * f (torusPoint z₀ r θ)) = ∫ θ, H θ from rfl,
      hcomp_eq, integral_prod _ hint]
    have hh0 : ‖h 0‖ < r :=
      (norm_le_pi_norm h 0).trans_lt (by simpa [mem_ball_zero_iff] using hh)
    have hh_tail : (h ∘ Fin.succ) ∈ ball (0 : Fin d → ℂ) r := by
      rw [mem_ball_zero_iff, pi_norm_lt_iff hr]
      intro j
      exact (norm_le_pi_norm h j.succ).trans_lt (by simpa [mem_ball_zero_iff] using hh)
    have hinner (t : UnitAddCircle) :
        (∫ ψ : UnitAddTorus (Fin d), H (Fin.cons t ψ)) =
          cauchyKernel1D r (h 0) t *
            f (Fin.cons (z₀ 0 + (r : ℂ) * fourier (1 : ℤ) t) ((z₀ + h) ∘ Fin.succ)) := by
      let ζ₀ : ℂ := z₀ 0 + (r : ℂ) * fourier (1 : ℤ) t
      have hsplit (ψ : UnitAddTorus (Fin d)) :
          H (Fin.cons t ψ) = cauchyKernel1D r (h 0) t *
            (cauchyKernel r (h ∘ Fin.succ) ψ *
              f (Fin.cons ζ₀ (torusPoint (z₀ ∘ Fin.succ) r ψ))) := by
        have hk : cauchyKernel r h (Fin.cons t ψ) =
            cauchyKernel1D r (h 0) t * cauchyKernel r (h ∘ Fin.succ) ψ := by
          simp [cauchyKernel, Fin.prod_univ_succ]
        have hp : torusPoint z₀ r (Fin.cons t ψ) =
            Fin.cons ζ₀ (torusPoint (z₀ ∘ Fin.succ) r ψ) := by
          ext i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp [torusPoint, ζ₀]
        simp only [H, hk, hp, mul_assoc]
      simp_rw [hsplit]
      rw [integral_const_mul]
      congr 1
      have hdiff_tail : ∀ w ∈ closedBall (z₀ ∘ Fin.succ) r,
          DifferentiableAt ℂ (fun u : Fin d → ℂ => f (Fin.cons ζ₀ u)) w := by
        intro w hw
        have hmem : Fin.cons ζ₀ w ∈ closedBall z₀ r := by
          rw [mem_closedBall, dist_eq_norm] at hw ⊢
          apply (pi_norm_le_iff_of_nonneg hr.le).mpr
          intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [ζ₀, abs_of_pos hr]
          · simpa using (norm_le_pi_norm (w - z₀ ∘ Fin.succ) j).trans hw
        have hcons_diff : Differentiable ℂ (fun u : Fin d → ℂ =>
            (Fin.cons ζ₀ u : Fin (d + 1) → ℂ)) := by
          apply differentiable_pi.mpr
          intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp
          · exact differentiable_apply j
        exact (hf _ hmem).comp w (hcons_diff w)
      have hih := polydisc_cauchy_integral hr hdiff_tail hh_tail
      have hsum : (z₀ ∘ Fin.succ) + (h ∘ Fin.succ) = (z₀ + h) ∘ Fin.succ := rfl
      rwa [hsum] at hih
    simp_rw [hinner]
    let φ : ℂ → ℂ := fun ζ => f (Fin.cons ζ ((z₀ + h) ∘ Fin.succ))
    have hφ_diff : ∀ ζ ∈ closedBall (z₀ 0) r, DifferentiableAt ℂ φ ζ := by
      intro ζ hζ
      have hmem : Fin.cons ζ ((z₀ + h) ∘ Fin.succ) ∈ closedBall z₀ r := by
        rw [mem_closedBall, dist_eq_norm] at hζ ⊢
        apply (pi_norm_le_iff_of_nonneg hr.le).mpr
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using hζ
        · have hj : ‖h j.succ‖ < r :=
            (norm_le_pi_norm h j.succ).trans_lt (by simpa [mem_ball_zero_iff] using hh)
          simpa using hj.le
      have hcons_diff : Differentiable ℂ (fun ζ : ℂ =>
          (Fin.cons ζ ((z₀ + h) ∘ Fin.succ) : Fin (d + 1) → ℂ)) := by
        apply differentiable_pi.mpr
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · simp
      exact (hf _ hmem).comp ζ (hcons_diff ζ)
    have hφ_dc : DiffContOnCl ℂ φ (ball (z₀ 0) r) :=
      ⟨fun ζ hζ => (hφ_diff ζ (ball_subset_closedBall hζ)).differentiableWithinAt,
        fun ζ hζ => (hφ_diff ζ (closure_ball_subset_closedBall hζ)).continuousAt.continuousWithinAt⟩
    have h1d := torusCauchy1D hφ_dc hh0
    have hval : φ (z₀ 0 + h 0) = f (z₀ + h) := by
      dsimp only [φ]
      congr 1
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [← hval]
    exact h1d

theorem summable_polydisc_majorant :
    ∀ {d : ℕ} {r : ℝ}, 0 < r → ∀ {h : Fin d → ℂ}, h ∈ ball (0 : Fin d → ℂ) r →
      Summable (fun α : Fin d → ℕ => ∏ i : Fin d, (‖h i‖ / r) ^ (α i))
  | 0, _, _, _, _ => Summable.of_finite
  | d + 1, r, hr, h, hh => by
    have hh0 : ‖h 0‖ / r < 1 := by
      rw [div_lt_one hr]
      exact (norm_le_pi_norm h 0).trans_lt (by simpa [mem_ball_zero_iff] using hh)
    have hh_tail : (h ∘ Fin.succ) ∈ ball (0 : Fin d → ℂ) r := by
      rw [mem_ball_zero_iff, pi_norm_lt_iff hr]
      intro j
      exact (norm_le_pi_norm h j.succ).trans_lt (by simpa [mem_ball_zero_iff] using hh)
    have h0 : Summable (fun k : ℕ => (‖h 0‖ / r) ^ k) :=
      summable_geometric_of_lt_one (by positivity) hh0
    have h1 : Summable (fun β : Fin d → ℕ => ∏ j : Fin d, (‖h j.succ‖ / r) ^ (β j)) :=
      summable_polydisc_majorant hr hh_tail
    have hprod := h0.mul_of_nonneg h1 (fun _ => by positivity)
      (fun _ => Finset.prod_nonneg (fun _ _ => by positivity))
    apply (Fin.consEquiv (fun _ : Fin (d + 1) => ℕ)).summable_iff.mp
    refine hprod.congr fun p => ?_
    simp [Fin.prod_univ_succ]

theorem hasSum_cauchyKernel :
    ∀ {d : ℕ} {r : ℝ}, 0 < r → ∀ {h : Fin d → ℂ}, h ∈ ball (0 : Fin d → ℂ) r →
      ∀ (θ : UnitAddTorus (Fin d)),
        HasSum (fun α : Fin d → ℕ =>
          ((r : ℂ) ^ (∑ i : Fin d, α i))⁻¹ * (∏ i : Fin d, fourier (-(α i : ℤ)) (θ i)) *
            (∏ i : Fin d, (h i) ^ (α i))) (cauchyKernel r h θ)
  | 0, r, _, h, _, θ => by
    have hs := hasSum_fintype (fun α : Fin 0 → ℕ =>
      ((r : ℂ) ^ (∑ i : Fin 0, α i))⁻¹ * (∏ i : Fin 0, fourier (-(α i : ℤ)) (θ i)) *
        (∏ i : Fin 0, (h i) ^ (α i)))
    simp [cauchyKernel]
  | d + 1, r, hr, h, hh, θ => by
    have hh0 : ‖h 0‖ < r :=
      (norm_le_pi_norm h 0).trans_lt (by simpa [mem_ball_zero_iff] using hh)
    have hh_tail : (h ∘ Fin.succ) ∈ ball (0 : Fin d → ℂ) r := by
      rw [mem_ball_zero_iff, pi_norm_lt_iff hr]
      intro j
      exact (norm_le_pi_norm h j.succ).trans_lt (by simpa [mem_ball_zero_iff] using hh)
    have hs0 := hasSum_cauchyKernel1D hr hh0 (θ 0)
    have hs1 := hasSum_cauchyKernel hr hh_tail (θ ∘ Fin.succ)
    have hnorm0 : Summable (fun k : ℕ =>
        ‖((r : ℂ) ^ k)⁻¹ * fourier (-(k : ℤ)) (θ 0) * (h 0) ^ k‖) := by
      have hgeom : Summable (fun k : ℕ => (‖h 0‖ / r) ^ k) :=
        summable_geometric_of_lt_one (by positivity) ((div_lt_one hr).mpr hh0)
      refine hgeom.congr fun k => ?_
      rw [norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr, norm_fourier_apply, mul_one, norm_pow, div_pow, div_eq_inv_mul]
    have hnorm1 : Summable (fun β : Fin d → ℕ =>
        ‖((r : ℂ) ^ (∑ j : Fin d, β j))⁻¹ * (∏ j : Fin d, fourier (-(β j : ℤ)) (θ j.succ)) *
          (∏ j : Fin d, (h j.succ) ^ (β j))‖) := by
      refine (summable_polydisc_majorant hr hh_tail).congr fun β => ?_
      rw [norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr, norm_prod, norm_prod]
      have hf1 : (∏ j : Fin d, ‖fourier (-(β j : ℤ)) (θ j.succ)‖) = 1 :=
        Finset.prod_eq_one (fun j _ => norm_fourier_apply _ _)
      rw [hf1, mul_one, ← Finset.prod_pow_eq_pow_sum]
      simp_rw [norm_pow, div_pow, Finset.prod_div_distrib, div_eq_inv_mul]
      rfl
    have hprod_summable : Summable (fun p : ℕ × (Fin d → ℕ) =>
        (((r : ℂ) ^ p.1)⁻¹ * fourier (-(p.1 : ℤ)) (θ 0) * (h 0) ^ p.1) *
        (((r : ℂ) ^ (∑ j : Fin d, p.2 j))⁻¹ *
          (∏ j : Fin d, fourier (-(p.2 j : ℤ)) (θ j.succ)) *
          (∏ j : Fin d, (h j.succ) ^ (p.2 j)))) := by
      have hprod_norm := hnorm0.mul_of_nonneg hnorm1
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      exact (hprod_norm.congr fun p => (norm_mul _ _).symm).of_norm
    have hmul := hs0.mul hs1 hprod_summable
    apply (Fin.consEquiv (fun _ : Fin (d + 1) => ℕ)).hasSum_iff.mp
    have htarget : cauchyKernel1D r (h 0) (θ 0) * cauchyKernel r (h ∘ Fin.succ) (θ ∘ Fin.succ) =
        cauchyKernel r h θ := by
      simp [cauchyKernel, Fin.prod_univ_succ]
    rw [← htarget]
    refine hmul.congr_fun fun p => ?_
    simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ, Function.comp_apply, pow_add, mul_inv]
    ring

/-- Multi-index polydisc Taylor coefficient of `f : ℂ⁴ → ℂ` at center `z₀` and radius `r`. -/
def polydiscCoeff (f : ComplexSpacetime → ℂ) (z₀ : ComplexSpacetime) (r : ℝ)
    (α : Fin 4 → ℕ) : ℂ :=
  ((r : ℂ) ^ (∑ i : Fin 4, α i))⁻¹ *
    ∫ θ : UnitAddTorus (Fin 4),
      (∏ i : Fin 4, fourier (-(α i : ℤ)) (θ i)) * f (torusPoint z₀ r θ) ∂(torusMeasure 4)

/-- Exact multi-index Cauchy estimate on the polydisc of radius `r`. -/
theorem norm_polydiscCoeff_le {f : ComplexSpacetime → ℂ} {z₀ : ComplexSpacetime} {r M : ℝ}
    (hr : 0 < r) (hb : ∀ ζ ∈ closedBall z₀ r, ‖f ζ‖ ≤ M) (α : Fin 4 → ℕ) :
    ‖polydiscCoeff f z₀ r α‖ ≤ M / r ^ (∑ i : Fin 4, α i) := by
  unfold polydiscCoeff
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hint : ‖∫ θ : UnitAddTorus (Fin 4),
      (∏ i : Fin 4, fourier (-(α i : ℤ)) (θ i)) * f (torusPoint z₀ r θ) ∂(torusMeasure 4)‖ ≤ M := by
    have h := MeasureTheory.norm_integral_le_of_norm_le_const
      (μ := torusMeasure 4) (C := M)
      (f := fun θ : UnitAddTorus (Fin 4) =>
        (∏ i : Fin 4, fourier (-(α i : ℤ)) (θ i)) * f (torusPoint z₀ r θ))
      (ae_of_all _ fun θ => by
        rw [norm_mul, norm_prod]
        have hf1 : (∏ i : Fin 4, ‖fourier (-(α i : ℤ)) (θ i)‖) = 1 :=
          Finset.prod_eq_one (fun i _ => norm_fourier_apply _ _)
        rw [hf1, one_mul]
        exact hb _ (torusPoint_mem_closedBall z₀ hr.le θ))
    simpa [Measure.real, measure_univ] using h
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hint (by positivity)

/-- Convergent 4-index power series expansion on the full open polydisc `ball 0 r`. -/
theorem hasSum_polydisc_series {f : ComplexSpacetime → ℂ} {z₀ : ComplexSpacetime} {r : ℝ}
    (hr : 0 < r) (hf : ∀ z ∈ closedBall z₀ r, DifferentiableAt ℂ f z)
    {h : ComplexSpacetime} (hh : h ∈ ball (0 : ComplexSpacetime) r) :
    HasSum (fun α : Fin 4 → ℕ => polydiscCoeff f z₀ r α * ∏ i : Fin 4, (h i) ^ (α i))
      (f (z₀ + h)) := by
  have hcont_f : ContinuousOn f (closedBall z₀ r) := fun z hz =>
    (hf z hz).continuousAt.continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall z₀ r).exists_bound_of_continuousOn hcont_f
  let M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hbound : ∀ ζ ∈ closedBall z₀ r, ‖f ζ‖ ≤ M := fun ζ hζ =>
    (hM₀ ζ hζ).trans (le_max_left _ _)
  have hcauchy : (∫ θ : UnitAddTorus (Fin 4),
      cauchyKernel r h θ * f (torusPoint z₀ r θ) ∂(torusMeasure 4)) = f (z₀ + h) :=
    polydisc_cauchy_integral hr hf hh
  rw [← hcauchy]
  have hterm_int (α : Fin 4 → ℕ) :
      polydiscCoeff f z₀ r α * (∏ i : Fin 4, (h i) ^ (α i)) =
        ∫ θ : UnitAddTorus (Fin 4),
          (((r : ℂ) ^ (∑ i : Fin 4, α i))⁻¹ *
            (∏ i : Fin 4, fourier (-(α i : ℤ)) (θ i)) *
            (∏ i : Fin 4, (h i) ^ (α i))) * f (torusPoint z₀ r θ) ∂(torusMeasure 4) := by
    unfold polydiscCoeff
    rw [← integral_const_mul, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [] with θ
    ring
  simp_rw [hterm_int]
  refine hasSum_integral_of_dominated_convergence
    (bound := fun (α : Fin 4 → ℕ) (_ : UnitAddTorus (Fin 4)) =>
      M * ∏ i : Fin 4, (‖h i‖ / r) ^ (α i))
    (fun α => ?_) (fun α => ae_of_all _ fun θ => ?_)
    (ae_of_all _ fun _ => (summable_polydisc_majorant hr hh).mul_left M)
    (integrable_const _)
    (ae_of_all _ fun θ => (hasSum_cauchyKernel hr hh θ).mul_right (f (torusPoint z₀ r θ)))
  · have hc_f : Continuous (fun θ : UnitAddTorus (Fin 4) => f (torusPoint z₀ r θ)) :=
      hcont_f.comp_continuous (continuous_torusPoint z₀ r) (torusPoint_mem_closedBall z₀ hr.le)
    have hc_four : Continuous (fun θ : UnitAddTorus (Fin 4) =>
        ∏ i : Fin 4, fourier (-(α i : ℤ)) (θ i)) :=
      continuous_finset_prod' Finset.univ (fun i _ => (fourier (-(α i : ℤ))).continuous.comp
        (continuous_apply i))
    exact (((continuous_const.mul hc_four).mul continuous_const).mul hc_f).aestronglyMeasurable
  · rw [norm_mul, norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr, norm_prod, norm_prod]
    have hf1 : (∏ i : Fin 4, ‖fourier (-(α i : ℤ)) (θ i)‖) = 1 :=
      Finset.prod_eq_one (fun i _ => norm_fourier_apply _ _)
    rw [hf1, mul_one, ← Finset.prod_pow_eq_pow_sum]
    simp_rw [norm_pow, div_pow, Finset.prod_div_distrib, div_eq_inv_mul]
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left (hbound _ (torusPoint_mem_closedBall z₀ hr.le θ)) (by positivity)

/-- Canonical `n`-tuple of coordinate indices realizing the multi-index `α : Fin 4 → ℕ`
when `∑ i, α i = n`. -/
def canonTuple (α : Fin 4 → ℕ) {n : ℕ} (j : Fin n) : Fin 4 :=
  if j.1 < α 0 then 0
  else if j.1 < α 0 + α 1 then 1
  else if j.1 < α 0 + α 1 + α 2 then 2
  else 3

/-- Continuous `n`-linear coordinate monomial associated to a multi-index `α : Fin 4 → ℕ`. -/
def monomialMap (n : ℕ) (α : Fin 4 → ℕ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => ComplexSpacetime) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap
    (fun j => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) (canonTuple α j))

theorem norm_monomialMap_le (n : ℕ) (α : Fin 4 → ℕ) : ‖monomialMap n α‖ ≤ 1 := by
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [ContinuousMultilinearMap.norm_mkPiAlgebra, one_mul]
  have hle (j : Fin n) :
      ‖ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) (canonTuple α j)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun h => by simpa using norm_le_pi_norm h (canonTuple α j))
  have hprod (s : Finset (Fin n)) :
      ∏ j ∈ s, ‖ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) (canonTuple α j)‖ ≤ 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj]
      exact (mul_le_mul (hle j) ih (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one).trans
        (by norm_num)
  exact hprod Finset.univ

private theorem canonTuple_eq_iff (α : Fin 4 → ℕ) {n : ℕ} (j : Fin n) :
    (canonTuple α j = 0 ↔ j.1 < α 0) ∧
    (canonTuple α j = 1 ↔ α 0 ≤ j.1 ∧ j.1 < α 0 + α 1) ∧
    (canonTuple α j = 2 ↔ α 0 + α 1 ≤ j.1 ∧ j.1 < α 0 + α 1 + α 2) ∧
    (canonTuple α j = 3 ↔ α 0 + α 1 + α 2 ≤ j.1) := by
  unfold canonTuple
  refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;>
    exact ⟨fun h => by omega, fun h => by first | rfl | omega⟩

theorem card_filter_canonTuple {n : ℕ} {α : Fin 4 → ℕ} (hα : ∑ i : Fin 4, α i = n) (i : Fin 4) :
    (Finset.univ.filter (fun j : Fin n => canonTuple α j = i)).card = α i := by
  have hsum : α 0 + α 1 + α 2 + α 3 = n := by
    simpa [Fin.sum_univ_four, add_assoc] using hα
  fin_cases i <;> dsimp only
  · symm
    trans (Finset.univ : Finset (Fin (α 0))).card
    · simp
    refine Finset.card_bij (s := (Finset.univ : Finset (Fin (α 0))))
      (fun k _ => (⟨k.1, by omega⟩ : Fin n)) ?_ ?_ ?_
    · intro k _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (canonTuple_eq_iff α _).1.mpr k.2⟩
    · intro k₁ _ k₂ _ he
      exact Fin.ext (by simpa using congrArg Fin.val he)
    · intro j hj
      have hjlt : j.1 < α 0 := (canonTuple_eq_iff α j).1.mp (Finset.mem_filter.mp hj).2
      exact ⟨⟨j.1, hjlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · symm
    trans (Finset.univ : Finset (Fin (α 1))).card
    · simp
    refine Finset.card_bij (s := (Finset.univ : Finset (Fin (α 1))))
      (fun k _ => (⟨α 0 + k.1, by omega⟩ : Fin n)) ?_ ?_ ?_
    · intro k _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (canonTuple_eq_iff α _).2.1.mpr ⟨by dsimp; omega, by dsimp; omega⟩⟩
    · intro k₁ _ k₂ _ he
      have := congrArg Fin.val he
      dsimp at this
      exact Fin.ext (by omega)
    · intro j hj
      have hjb := (canonTuple_eq_iff α j).2.1.mp (Finset.mem_filter.mp hj).2
      exact ⟨⟨j.1 - α 0, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  · symm
    trans (Finset.univ : Finset (Fin (α 2))).card
    · simp
    refine Finset.card_bij (s := (Finset.univ : Finset (Fin (α 2))))
      (fun k _ => (⟨α 0 + α 1 + k.1, by omega⟩ : Fin n)) ?_ ?_ ?_
    · intro k _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (canonTuple_eq_iff α _).2.2.1.mpr ⟨by dsimp; omega, by dsimp; omega⟩⟩
    · intro k₁ _ k₂ _ he
      have := congrArg Fin.val he
      dsimp at this
      exact Fin.ext (by omega)
    · intro j hj
      have hjb := (canonTuple_eq_iff α j).2.2.1.mp (Finset.mem_filter.mp hj).2
      exact ⟨⟨j.1 - (α 0 + α 1), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  · symm
    trans (Finset.univ : Finset (Fin (α 3))).card
    · simp
    refine Finset.card_bij (s := (Finset.univ : Finset (Fin (α 3))))
      (fun k _ => (⟨α 0 + α 1 + α 2 + k.1, by omega⟩ : Fin n)) ?_ ?_ ?_
    · intro k _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (canonTuple_eq_iff α _).2.2.2.mpr (by dsimp; omega)⟩
    · intro k₁ _ k₂ _ he
      have := congrArg Fin.val he
      dsimp at this
      exact Fin.ext (by omega)
    · intro j hj
      have hjb := (canonTuple_eq_iff α j).2.2.2.mp (Finset.mem_filter.mp hj).2
      exact ⟨⟨j.1 - (α 0 + α 1 + α 2), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩

theorem monomialMap_apply_const {n : ℕ} {α : Fin 4 → ℕ} (hα : ∑ i : Fin 4, α i = n)
    (h : ComplexSpacetime) :
    monomialMap n α (fun _ => h) = ∏ i : Fin 4, (h i) ^ (α i) := by
  simp only [monomialMap, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, ContinuousLinearMap.proj_apply]
  rw [← Finset.prod_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin 4)))
    (g := canonTuple α) (fun _ _ => Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  calc
    ∏ j ∈ Finset.univ.filter (fun j : Fin n => canonTuple α j = i), h (canonTuple α j)
        = ∏ _j ∈ Finset.univ.filter (fun j : Fin n => canonTuple α j = i), h i := by
          refine Finset.prod_congr rfl fun j hj => ?_
          rw [(Finset.mem_filter.mp hj).2]
    _ = (h i) ^ (Finset.univ.filter (fun j : Fin n => canonTuple α j = i)).card :=
          Finset.prod_const _
    _ = (h i) ^ (α i) := by rw [card_filter_canonTuple hα i]

/-- Finite set of all 4-index exponents of total degree `n`. -/
def multiIndexFinset (n : ℕ) : Finset (Fin 4 → ℕ) :=
  (Fintype.piFinset (fun _ : Fin 4 => Finset.range (n + 1))).filter
    (fun α => ∑ i : Fin 4, α i = n)

theorem mem_multiIndexFinset {n : ℕ} {α : Fin 4 → ℕ} :
    α ∈ multiIndexFinset n ↔ ∑ i : Fin 4, α i = n := by
  simp only [multiIndexFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  have hle : α i ≤ ∑ j : Fin 4, α j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

theorem card_multiIndexFinset_le (n : ℕ) : (multiIndexFinset n).card ≤ (n + 1) ^ 4 := by
  calc
    (multiIndexFinset n).card
        ≤ (Fintype.piFinset (fun _ : Fin 4 => Finset.range (n + 1))).card :=
          Finset.card_filter_le _ _
    _ = (n + 1) ^ 4 := by simp

/-- Formal multilinear Taylor series of `f : ℂ⁴ → ℂ` at `z₀` constructed from its polydisc
Cauchy coefficients at radius `r`. -/
def polydiscSeries (f : ComplexSpacetime → ℂ) (z₀ : ComplexSpacetime) (r : ℝ) :
    FormalMultilinearSeries ℂ ComplexSpacetime ℂ :=
  fun n => ∑ α ∈ multiIndexFinset n, polydiscCoeff f z₀ r α • monomialMap n α

theorem polydiscSeries_apply_const (f : ComplexSpacetime → ℂ) (z₀ : ComplexSpacetime) (r : ℝ)
    (n : ℕ) (h : ComplexSpacetime) :
    polydiscSeries f z₀ r n (fun _ => h) =
      ∑ α ∈ multiIndexFinset n, polydiscCoeff f z₀ r α * ∏ i : Fin 4, (h i) ^ (α i) := by
  simp only [polydiscSeries, sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [monomialMap_apply_const (mem_multiIndexFinset.mp hα) h]

theorem norm_polydiscSeries_le {f : ComplexSpacetime → ℂ} {z₀ : ComplexSpacetime} {r M : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M) (hb : ∀ ζ ∈ closedBall z₀ r, ‖f ζ‖ ≤ M) (n : ℕ) :
    ‖polydiscSeries f z₀ r n‖ ≤ ((n + 1 : ℝ) ^ 4) * (M / r ^ n) := by
  unfold polydiscSeries
  calc
    ‖∑ α ∈ multiIndexFinset n, polydiscCoeff f z₀ r α • monomialMap n α‖
        ≤ ∑ α ∈ multiIndexFinset n, ‖polydiscCoeff f z₀ r α • monomialMap n α‖ :=
          norm_sum_le _ _
    _ ≤ ∑ _α ∈ multiIndexFinset n, M / r ^ n := by
          refine Finset.sum_le_sum fun α hα => ?_
          rw [norm_smul]
          have hc := norm_polydiscCoeff_le hr hb α
          rw [mem_multiIndexFinset.mp hα] at hc
          exact (mul_le_mul_of_nonneg_left (norm_monomialMap_le n α) (norm_nonneg _)).trans
            (by simpa using hc)
    _ = ((multiIndexFinset n).card : ℝ) * (M / r ^ n) := by simp
    _ ≤ ((n + 1 : ℝ) ^ 4) * (M / r ^ n) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast card_multiIndexFinset_le n

theorem polydiscSeries_radius_ge {f : ComplexSpacetime → ℂ} {z₀ : ComplexSpacetime} {r M : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M) (hb : ∀ ζ ∈ closedBall z₀ r, ‖f ζ‖ ≤ M) :
    ENNReal.ofReal r ≤ (polydiscSeries f z₀ r).radius := by
  refine le_of_forall_lt_imp_le_of_dense fun t ht => ?_
  have ht_ne : t ≠ ⊤ := ne_top_of_lt ht
  lift t to ℝ≥0 using ht_ne
  have htr : (t : ℝ) < r := by
    rw [ENNReal.ofReal, ENNReal.coe_lt_coe] at ht
    exact Real.lt_toNNReal_iff_coe_lt.mp ht
  by_cases ht0 : (t : ℝ) = 0
  · have : t = 0 := NNReal.coe_eq_zero.mp ht0
    subst this
    simp
  · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2 (Ne.symm ht0)
    let q : ℝ := (t : ℝ) / r
    have hqpos : 0 < q := div_pos htpos hr
    have hqlt : q < 1 := (div_lt_one hr).mpr htr
    let c : ℝ := -Real.log q
    have hc : 0 < c := neg_pos.mpr (Real.log_neg hqpos hqlt)
    let K : ℝ := M / ((c / 4) ^ 4 * q)
    refine FormalMultilinearSeries.le_radius_of_bound _ K fun n => ?_
    have hstep : ‖polydiscSeries f z₀ r n‖ * (t : ℝ) ^ n ≤
        M * (((n + 1 : ℝ) ^ 4) * q ^ n) := by
      have h1 := norm_polydiscSeries_le hr hM hb n
      calc
        ‖polydiscSeries f z₀ r n‖ * (t : ℝ) ^ n
            ≤ (((n + 1 : ℝ) ^ 4) * (M / r ^ n)) * (t : ℝ) ^ n :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = M * (((n + 1 : ℝ) ^ 4) * q ^ n) := by
              simp only [q, div_pow]
              field_simp [hr.ne']
    have hexp_q : Real.exp (-c) = q := by
      simp [c, Real.exp_log hqpos]
    let x : ℝ := (c / 4) * (n + 1 : ℝ)
    have hx_nonneg : 0 ≤ x := by positivity
    have hx_le : x * Real.exp (-x) ≤ 1 :=
      (Real.mul_exp_neg_le_exp_neg_one x).trans (Real.exp_le_one_iff.mpr (by norm_num))
    have hx4 : (x * Real.exp (-x)) ^ 4 ≤ 1 := by
      simpa using pow_le_pow_left₀ (by positivity) hx_le 4
    have hpow4 : (x * Real.exp (-x)) ^ 4 = ((c / 4) ^ 4 * q) * (((n + 1 : ℝ) ^ 4) * q ^ n) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      have harg : (4 : ℕ) * (-x) = ((n + 1 : ℕ) : ℝ) * (-c) := by
        dsimp [x]
        push_cast
        ring
      rw [harg, Real.exp_nat_mul, hexp_q, pow_succ]
      dsimp [x]
      rw [mul_pow]
      ring
    rw [hpow4] at hx4
    have hden_pos : 0 < (c / 4) ^ 4 * q := by positivity
    have hpoly_le : ((n + 1 : ℝ) ^ 4) * q ^ n ≤ 1 / ((c / 4) ^ 4 * q) := by
      rw [le_div_iff₀ hden_pos]
      linarith
    calc
      ‖polydiscSeries f z₀ r n‖ * (t : ℝ) ^ n
          ≤ M * (((n + 1 : ℝ) ^ 4) * q ^ n) := hstep
      _ ≤ M * (1 / ((c / 4) ^ 4 * q)) := mul_le_mul_of_nonneg_left hpoly_le hM
      _ = K := by dsimp [K]; ring

/-- Full Mathlib `HasFPowerSeriesOnBall` on the open polydisc of radius `r`. -/
theorem hasFPowerSeriesOnBall_of_polydisc {f : ComplexSpacetime → ℂ} {z₀ : ComplexSpacetime}
    {r : ℝ} (hr : 0 < r) (hf : ∀ z ∈ closedBall z₀ r, DifferentiableAt ℂ f z) :
    HasFPowerSeriesOnBall f (polydiscSeries f z₀ r) z₀ (ENNReal.ofReal r) := by
  have hcont_f : ContinuousOn f (closedBall z₀ r) := fun z hz =>
    (hf z hz).continuousAt.continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall z₀ r).exists_bound_of_continuousOn hcont_f
  let M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hbound : ∀ ζ ∈ closedBall z₀ r, ‖f ζ‖ ≤ M := fun ζ hζ =>
    (hM₀ ζ hζ).trans (le_max_left _ _)
  refine ⟨polydiscSeries_radius_ge hr hM hbound, ENNReal.ofReal_pos.2 hr, ?_⟩
  intro h hh
  have hh' : h ∈ ball (0 : ComplexSpacetime) r := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm,
      ENNReal.ofReal_lt_ofReal_iff hr] at hh
    rwa [mem_ball_zero_iff]
  have hs := hasSum_polydisc_series hr hf hh'
  simp_rw [polydiscSeries_apply_const]
  -- Group the 4-index sum by total degree `n = ∑ i, α i`.
  rw [HasSum, SummationFilter.unconditional_filter] at hs ⊢
  have hdisj : Pairwise (fun n₁ n₂ : ℕ => Disjoint (multiIndexFinset n₁) (multiIndexFinset n₂)) := by
    intro n₁ n₂ hne
    rw [Finset.disjoint_left]
    intro α h₁ h₂
    exact hne ((mem_multiIndexFinset.mp h₁).symm.trans (mem_multiIndexFinset.mp h₂))
  have hsum_eq (s : Finset ℕ) :
      ∑ n ∈ s, ∑ α ∈ multiIndexFinset n,
          polydiscCoeff f z₀ r α * ∏ i : Fin 4, (h i) ^ (α i) =
        ∑ α ∈ s.biUnion multiIndexFinset,
          polydiscCoeff f z₀ r α * ∏ i : Fin 4, (h i) ^ (α i) :=
    (Finset.sum_biUnion (fun n₁ _ n₂ _ hne => hdisj hne)).symm
  simp_rw [hsum_eq]
  refine hs.comp ?_
  rw [Filter.tendsto_atTop_atTop]
  intro F₀
  refine ⟨F₀.image (fun α => ∑ i : Fin 4, α i), fun s hs α hα => ?_⟩
  exact Finset.mem_biUnion.mpr ⟨∑ i : Fin 4, α i,
    hs (Finset.mem_image_of_mem _ hα), mem_multiIndexFinset.mpr rfl⟩

/-- **4D Polydisc Goursat Analyticity Theorem:** Every jointly complex-differentiable function
on an open subset of `ℂ⁴` is jointly analytic (`AnalyticOnNhd ℂ`). -/
theorem analyticOnNhd_of_differentiableOn {U : Set ComplexSpacetime} {f : ComplexSpacetime → ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) : AnalyticOnNhd ℂ f U := by
  intro z₀ hz₀
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  let r : ℝ := ρ / 2
  have hr : 0 < r := half_pos hρ
  have hsub : closedBall z₀ r ⊆ U :=
    (closedBall_subset_ball (half_lt_self hρ)).trans hball
  have hdiff : ∀ z ∈ closedBall z₀ r, DifferentiableAt ℂ f z := fun z hz =>
    (hf z (hsub hz)).differentiableAt (hU.mem_nhds (hsub hz))
  exact (hasFPowerSeriesOnBall_of_polydisc hr hdiff).analyticAt

end PolydiscCauchy

/-! ## Pillar B — Joint 4-Variable Analyticity, Polydisc Power Series & Connected Edge-of-the-Wedge Rigidity -/

section JointAnalyticityQFT

variable (m : ℝ) (hm : 0 < m)

theorem analyticOnNhd_correlation (u v : ScalarFockSpace m hm) :
    AnalyticOnNhd ℂ (correlation m hm u v) futureTube :=
  analyticOnNhd_of_differentiableOn isOpen_futureTube (differentiableOn_correlation m hm u v)

theorem analyticOnNhd_observableCorrelation (A B : globalAlgebra m hm) :
    AnalyticOnNhd ℂ (observableCorrelation m hm A B) futureTube :=
  analyticOnNhd_correlation m hm _ _

theorem analyticOnNhd_lower (A B : globalAlgebra m hm) :
    AnalyticOnNhd ℂ (FreeScalarTubeBoundaryGluing.lower m hm A B) pastTube :=
  analyticOnNhd_of_differentiableOn isOpen_pastTube
    (fun _ hz => (hasFDerivAt_lower m hm A B hz).differentiableAt.differentiableWithinAt)

/-- **Headline 1:** Joint 4-variable complex analyticity of the free-scalar continuation on the
entire geometry-only continuation domain `continuationDomain O V`. -/
theorem analyticOnNhd_continuation {O V : Set MinkowskiSpace}
    (A : regionAlgebra m hm O) (B : regionAlgebra m hm V) :
    AnalyticOnNhd ℂ (continuation m hm A B) (continuationDomain O V) :=
  analyticOnNhd_of_differentiableOn (isOpen_continuationDomain O V)
    (differentiableOn_continuation m hm A B)

/-- **Headline 2:** Real-centered locality polydisc power-series representation and uniform
multi-index Cauchy coefficient certificate on every geometric patch `p : Patch O V`. -/
theorem continuation_polydisc_certificate {O V : Set MinkowskiSpace} (p : Patch O V)
    (A : regionAlgebra m hm O) (B : regionAlgebra m hm V) :
    let r : ℝ := patchRadius p / 2
    0 < r ∧
      HasFPowerSeriesOnBall (continuation m hm A B)
        (polydiscSeries (continuation m hm A B) (ofRealSpace p.center) r)
        (ofRealSpace p.center) (ENNReal.ofReal r) ∧
      (∀ h ∈ ball (0 : ComplexSpacetime) r,
        HasSum (fun α : Fin 4 → ℕ =>
          polydiscCoeff (continuation m hm A B) (ofRealSpace p.center) r α *
            ∏ i : Fin 4, (h i) ^ (α i))
          (continuation m hm A B (ofRealSpace p.center + h))) ∧
      (∀ α : Fin 4 → ℕ,
        ‖polydiscCoeff (continuation m hm A B) (ofRealSpace p.center) r α‖ ≤
          ‖(A : Op m hm)‖ * ‖(B : Op m hm)‖ / r ^ (∑ i : Fin 4, α i)) := by
  let r : ℝ := patchRadius p / 2
  have hr : 0 < r := half_pos (patchRadius_pos p)
  have hsub_patch : closedBall (ofRealSpace p.center) r ⊆ patchBall p :=
    closedBall_subset_ball (half_lt_self (patchRadius_pos p))
  have hsub_dom : closedBall (ofRealSpace p.center) r ⊆ continuationDomain O V :=
    hsub_patch.trans (fun z hz => Or.inr (mem_iUnion.mpr ⟨p, hz⟩))
  have hdiff : ∀ z ∈ closedBall (ofRealSpace p.center) r,
      DifferentiableAt ℂ (continuation m hm A B) z := fun z hz =>
    (hasFDerivAt_continuation m hm A B (hsub_dom hz)).differentiableAt
  have hbound : ∀ ζ ∈ closedBall (ofRealSpace p.center) r,
      ‖continuation m hm A B ζ‖ ≤ ‖(A : Op m hm)‖ * ‖(B : Op m hm)‖ := fun ζ hζ =>
    norm_continuation_le m hm A B (hsub_dom hζ)
  exact ⟨hr,
    hasFPowerSeriesOnBall_of_polydisc hr hdiff,
    fun h hh => hasSum_polydisc_series hr hdiff hh,
    fun α => norm_polydiscCoeff_le hr hbound α⟩

theorem convex_pastTube : Convex ℝ pastTube := by
  have h := convex_futureTube.linear_preimage (-LinearMap.id : ComplexSpacetime →ₗ[ℝ] ComplexSpacetime)
  exact h

theorem real_ball_meets_pastTube (c : MinkowskiSpace) {r : ℝ} (hr : 0 < r) :
    (ball (ofRealSpace c) r ∩ pastTube).Nonempty := by
  let τ : ℝ := r / 2
  let z := ofRealSpace c - temporal ((τ : ℂ) * I)
  refine ⟨z, ?_, ?_⟩
  · rw [mem_ball, dist_eq_norm]
    have he : z - ofRealSpace c = -temporal ((τ : ℂ) * I) := by dsimp [z]; abel
    rw [he, norm_neg]
    have hn : ‖temporal ((τ : ℂ) * I)‖ = τ := by
      rw [temporal, Pi.norm_single, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    rw [hn]
    exact half_lt_self hr
  · change 0 < margin (-z)
    have hneg : -z = ofRealSpace (-c) + temporal ((τ : ℂ) * I) := by
      ext i
      simp [z, ofRealSpace]
      ring
    rw [hneg, margin_real_add, temporal_margin]
    simpa [τ, Complex.mul_im] using half_pos hr

theorem isConnected_continuationDomain_of_patch {O V : Set MinkowskiSpace} (p₀ : Patch O V) :
    IsConnected (continuationDomain O V) := by
  have hI_fut : temporal I ∈ futureTube := by
    change 0 < margin (temporal I)
    simp [temporal_margin]
  have hfut_ne : futureTube.Nonempty := ⟨temporal I, hI_fut⟩
  have hpast_ne : pastTube.Nonempty := ⟨-temporal I, by
    change 0 < margin (-(-temporal I))
    simp [temporal_margin]⟩
  have hfut : IsPreconnected futureTube := convex_futureTube.isPreconnected
  have hpast : IsPreconnected pastTube := convex_pastTube.isPreconnected
  have hpatch (p : Patch O V) : IsPreconnected (patchBall p) := (convex_ball _ _).isPreconnected
  have hfp0 : IsPreconnected (futureTube ∪ patchBall p₀) := by
    obtain ⟨z, hz1, hz2⟩ := real_ball_meets_futureTube p₀.center (patchRadius_pos p₀)
    exact hfut.union' ⟨z, hz2, hz1⟩ (hpatch p₀)
  have hmeet_past : ((futureTube ∪ patchBall p₀) ∩ pastTube).Nonempty := by
    obtain ⟨z, hz1, hz2⟩ := real_ball_meets_pastTube p₀.center (patchRadius_pos p₀)
    exact ⟨z, Or.inr hz1, hz2⟩
  have hcore : IsPreconnected (futureTube ∪ patchBall p₀ ∪ pastTube) :=
    hfp0.union' hmeet_past hpast
  have heq : continuationDomain O V =
      ⋃ p : Patch O V, (futureTube ∪ patchBall p₀ ∪ pastTube) ∪ patchBall p := by
    ext z
    simp only [continuationDomain, mem_union, mem_iUnion]
    constructor
    · rintro ((hf | hp) | ⟨p, hzp⟩)
      · exact ⟨p₀, Or.inl (Or.inl (Or.inl hf))⟩
      · exact ⟨p₀, Or.inl (Or.inr hp)⟩
      · exact ⟨p, Or.inr hzp⟩
    · rintro ⟨p, ((hf | hp0) | hp) | hzp⟩
      · exact Or.inl (Or.inl hf)
      · exact Or.inr ⟨p₀, hp0⟩
      · exact Or.inl (Or.inr hp)
      · exact Or.inr ⟨p, hzp⟩
  rw [heq]
  have hpiece (p : Patch O V) :
      IsPreconnected ((futureTube ∪ patchBall p₀ ∪ pastTube) ∪ patchBall p) := by
    obtain ⟨z, hz1, hz2⟩ := real_ball_meets_futureTube p.center (patchRadius_pos p)
    exact hcore.union' ⟨z, Or.inl (Or.inl hz2), hz1⟩ (hpatch p)
  refine ⟨⟨temporal I, mem_iUnion.mpr ⟨p₀, Or.inl (Or.inl (Or.inl hI_fut))⟩⟩, ?_⟩
  refine isPreconnected_iUnion ⟨temporal I, mem_iInter.mpr fun _ => Or.inl (Or.inl (Or.inl hI_fut))⟩
    hpiece

theorem isConnected_continuationDomain {O V : Set MinkowskiSpace}
    (hO : Bornology.IsBounded O) (hV : Bornology.IsBounded V)
    (hne : (interior (localityDomain O V)).Nonempty) :
    IsConnected (continuationDomain O V) := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨p₀, _⟩ := exists_patch_at hO hV hx
  exact isConnected_continuationDomain_of_patch p₀

theorem closedPastTube_subset_closure : closedPastTube ⊆ closure pastTube := by
  intro z hz
  have hneg : -z ∈ closure futureTube := closedFutureTube_subset_closure hz
  have hcont : Continuous (Neg.neg : ComplexSpacetime → ComplexSpacetime) := continuous_neg
  have hmem := mem_closure_image hcont.continuousAt hneg
  have himg : Neg.neg '' futureTube ⊆ pastTube := by
    rintro w ⟨u, hu, rfl⟩
    simpa [pastTube] using hu
  have : -(-z) ∈ closure pastTube := closure_mono himg hmem
  simpa using this

/-- **Headline 3 (Global Edge-of-the-Wedge Identity):** For bounded regions `O, V`, agreement of
two real connected covariances on any nonempty open subset `W ⊆ interior (localityDomain O V)`
forces equality of their continuations on the entire connected domain `continuationDomain O V`,
and hence equality of real covariances at every `x : MinkowskiSpace` in both operator orderings. -/
theorem continuation_eqOn_of_real_open {O V W : Set MinkowskiSpace}
    (hO : Bornology.IsBounded O) (hV : Bornology.IsBounded V)
    (A₁ A₂ : regionAlgebra m hm O) (B₁ B₂ : regionAlgebra m hm V)
    (hW : IsOpen W) (hWne : W.Nonempty) (hWsub : W ⊆ interior (localityDomain O V))
    (heq : ∀ x ∈ W,
      vacuumState m hm (embed m hm O A₁ * action m hm (translationElement x) (embed m hm V B₁)) -
        vacuumState m hm (embed m hm O A₁) * vacuumState m hm (embed m hm V B₁) =
      vacuumState m hm (embed m hm O A₂ * action m hm (translationElement x) (embed m hm V B₂)) -
        vacuumState m hm (embed m hm O A₂) * vacuumState m hm (embed m hm V B₂)) :
    EqOn (continuation m hm A₁ B₁) (continuation m hm A₂ B₂) (continuationDomain O V) ∧
    (∀ x : MinkowskiSpace,
      vacuumState m hm (embed m hm O A₁ * action m hm (translationElement x) (embed m hm V B₁)) -
        vacuumState m hm (embed m hm O A₁) * vacuumState m hm (embed m hm V B₁) =
      vacuumState m hm (embed m hm O A₂ * action m hm (translationElement x) (embed m hm V B₂)) -
        vacuumState m hm (embed m hm O A₂) * vacuumState m hm (embed m hm V B₂)) ∧
    (∀ x : MinkowskiSpace,
      vacuumState m hm (action m hm (translationElement x) (embed m hm V B₁) * embed m hm O A₁) -
        vacuumState m hm (embed m hm O A₁) * vacuumState m hm (embed m hm V B₁) =
      vacuumState m hm (action m hm (translationElement x) (embed m hm V B₂) * embed m hm O A₂) -
        vacuumState m hm (embed m hm O A₂) * vacuumState m hm (embed m hm V B₂)) := by
  obtain ⟨c, hc⟩ := hWne
  have hcInt : c ∈ interior (localityDomain O V) := hWsub hc
  have hconn := isConnected_continuationDomain hO hV ⟨c, hcInt⟩
  have hcD : ofRealSpace c ∈ continuationDomain O V :=
    (real_mem_continuationDomain_iff hO hV c).2 hcInt
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp
    (isOpen_continuationDomain O V) (ofRealSpace c) hcD
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp hW c hc
  let r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hball : ball (ofRealSpace c) r ⊆ continuationDomain O V :=
    (ball_subset_ball (min_le_left _ _)).trans hball₁
  have hf₁ : DifferentiableOn ℂ (continuation m hm A₁ B₁) (ball (ofRealSpace c) r) :=
    (differentiableOn_continuation m hm A₁ B₁).mono hball
  have hf₂ : DifferentiableOn ℂ (continuation m hm A₂ B₂) (ball (ofRealSpace c) r) :=
    (differentiableOn_continuation m hm A₂ B₂).mono hball
  have hreal : ∀ x : MinkowskiSpace,
      ofRealSpace x ∈ ball (ofRealSpace c) r ∩ ball (ofRealSpace c) r →
      continuation m hm A₁ B₁ (ofRealSpace x) = continuation m hm A₂ B₂ (ofRealSpace x) := by
    intro x hx
    have hxW : x ∈ W := by
      apply hball₂
      have h1 := hx.1
      rw [mem_ball, dist_eq_norm] at h1 ⊢
      rw [← ofRealSpace_sub, norm_ofRealSpace] at h1
      exact h1.trans_le (min_le_right _ _)
    rw [continuation_real m hm hO hV A₁ B₁ (hWsub hxW),
      continuation_real m hm hO hV A₂ B₂ (hWsub hxW)]
    exact heq x hxW
  have hball_eq : EqOn (continuation m hm A₁ B₁) (continuation m hm A₂ B₂)
      (ball (ofRealSpace c) r) := fun z hz =>
    RealCenteredBallGluing.eqOn_overlap c c r r hf₁ hf₂ hreal ⟨hz, hz⟩
  have hev : continuation m hm A₁ B₁ =ᶠ[𝓝 (ofRealSpace c)] continuation m hm A₂ B₂ :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr)) hball_eq
  have hdom : EqOn (continuation m hm A₁ B₁) (continuation m hm A₂ B₂) (continuationDomain O V) :=
    (analyticOnNhd_continuation m hm A₁ B₁).eqOn_of_preconnected_of_eventuallyEq
      (analyticOnNhd_continuation m hm A₂ B₂) hconn.isPreconnected hcD hev
  have hupper_open : EqOn (observableCorrelation m hm (embed m hm O A₁) (embed m hm V B₁))
      (observableCorrelation m hm (embed m hm O A₂) (embed m hm V B₂)) futureTube := by
    intro z hz
    rw [← continuation_upper m hm A₁ B₁ hz, ← continuation_upper m hm A₂ B₂ hz]
    exact hdom (Or.inl (Or.inl hz))
  have hupper_closed : EqOn (observableCorrelation m hm (embed m hm O A₁) (embed m hm V B₁))
      (observableCorrelation m hm (embed m hm O A₂) (embed m hm V B₂)) closedFutureTube :=
    hupper_open.of_subset_closure (continuousOn_upper m hm _ _) (continuousOn_upper m hm _ _)
      (fun _ hz => show 0 ≤ margin _ from le_of_lt hz) closedFutureTube_subset_closure
  have hlower_open : EqOn (FreeScalarTubeBoundaryGluing.lower m hm (embed m hm O A₁) (embed m hm V B₁))
      (FreeScalarTubeBoundaryGluing.lower m hm (embed m hm O A₂) (embed m hm V B₂)) pastTube := by
    intro z hz
    rw [← continuation_lower m hm A₁ B₁ hz, ← continuation_lower m hm A₂ B₂ hz]
    exact hdom (Or.inl (Or.inr hz))
  have hlower_closed : EqOn (FreeScalarTubeBoundaryGluing.lower m hm (embed m hm O A₁) (embed m hm V B₁))
      (FreeScalarTubeBoundaryGluing.lower m hm (embed m hm O A₂) (embed m hm V B₂)) closedPastTube :=
    hlower_open.of_subset_closure (continuousOn_lower m hm _ _) (continuousOn_lower m hm _ _)
      (fun _ hz => show 0 ≤ margin (-_) from le_of_lt hz) closedPastTube_subset_closure
  refine ⟨hdom, fun x => ?_, fun x => ?_⟩
  · have h := hupper_closed (ofRealSpace_mem x)
    simpa only [observableCorrelation_real, translationElement] using h
  · have h := hlower_closed (ofRealSpace_past x)
    simpa only [FreeScalarTubeBoundaryGluing.lower_real] using h

set_option backward.isDefEq.respectTransparency false in
/-- Variance-rigidity corollary: vanishing connected covariance of `star C` and `C` on any
nonempty open real locality window forces `C Ω` to have zero centered (orthogonal-to-vacuum)
component. -/
theorem centered_eq_zero_of_vanishing_covariance_on_open {O W : Set MinkowskiSpace}
    (hO : Bornology.IsBounded O) (C : regionAlgebra m hm O)
    (hW : IsOpen W) (hWne : W.Nonempty) (hWsub : W ⊆ interior (localityDomain O O))
    (hzero : ∀ x ∈ W,
      vacuumState m hm (embed m hm O (star C) * action m hm (translationElement x) (embed m hm O C)) -
        vacuumState m hm (embed m hm O (star C)) * vacuumState m hm (embed m hm O C) = 0) :
    centered m hm ((C : Op m hm) (vacuum (OneParticleSpace m hm))) = 0 := by
  have heq := (continuation_eqOn_of_real_open m hm hO hO (star C) 0 C 0 hW hWne hWsub
    (fun x hx => by simpa [map_zero] using hzero x hx)).2.1 0
  have h0 : observableCorrelation m hm (embed m hm O (star C)) (embed m hm O C) (ofRealSpace 0) = 0 := by
    rw [observableCorrelation_real]
    simpa [translationElement, map_zero] using heq
  have hof0 : ofRealSpace (0 : MinkowskiSpace) = 0 := by ext i; simp [ofRealSpace]
  rw [hof0] at h0
  have hadj : ((embed m hm O (star C) : globalAlgebra m hm) : Op m hm).adjoint = (C : Op m hm) := by
    rw [embed_coe]
    change (star (C : Op m hm)).adjoint = (C : Op m hm)
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_adjoint]
  unfold observableCorrelation at h0
  rw [hadj, embed_coe, correlation_zero] at h0
  exact inner_self_eq_zero.mp h0

end JointAnalyticityQFT

/-! ## Pillar C — Full Local Reeh–Schlieder Theorem (Vacuum Cyclicity + Separating Property) -/

section LocalReehSchlieder

variable (m : ℝ) (hm : 0 < m)

theorem isPreconnected_collarDomain {r : ℝ} (hr : 0 < r) :
    IsPreconnected (RealAxisGluing.collarDomain r) := by
  let U₁ : Set ℂ := {z | 0 < z.im}
  let U₂ : Set ℂ := {z | z.im < 0}
  let S : Set ℂ := {z | |z.re| < r}
  have hU₁ : IsPreconnected U₁ := (convex_halfSpace_im_gt 0).isPreconnected
  have hU₂ : IsPreconnected U₂ := (convex_halfSpace_im_lt 0).isPreconnected
  have hS : IsPreconnected S := by
    have hc : Convex ℝ S := by
      simpa only [S, abs_lt, ofPred_and] using
        (convex_halfSpace_re_gt (-r)).inter (convex_halfSpace_re_lt r)
    exact hc.isPreconnected
  have h1 : IsPreconnected (S ∪ U₁) :=
    hS.union' ⟨I, by simp [S, hr], by simp [U₁]⟩ hU₁
  have h2 : IsPreconnected ((S ∪ U₁) ∪ U₂) :=
    h1.union' ⟨-I, Or.inl (by simp [S, hr]), by simp [U₂]⟩ hU₂
  have heq : (S ∪ U₁) ∪ U₂ = RealAxisGluing.collarDomain r := by
    ext z
    simp only [RealAxisGluing.collarDomain, S, U₁, U₂, mem_union, mem_ofPred_eq, ne_iff_lt_or_gt]
    tauto
  rwa [heq] at h2

set_option backward.isDefEq.respectTransparency false in
/-- **Future-tube boundary propagation from any open real ball:** If `⟨u, T(x) w⟩ = 0` for all
real spacetime translations `x ∈ ball c ρ` (`0 < ρ`), then `⟨u, T(x) w⟩ = 0` for EVERY
`x : MinkowskiSpace`. -/
theorem futureTube_zero_of_real_ball (u w : ScalarFockSpace m hm)
    (c : MinkowskiSpace) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ∀ x ∈ ball c ρ, inner ℂ u (translation m hm x w) = 0) :
    ∀ x : MinkowskiSpace, inner ℂ u (translation m hm x w) = 0 := by
  let Ω : ScalarFockSpace m hm := vacuum (OneParticleSpace m hm)
  let k : ℂ := inner ℂ u Ω * inner ℂ Ω w
  let F : ComplexSpacetime → ℂ := fun z => correlation m hm u w z + k
  have hF_cont : ContinuousOn F closedFutureTube :=
    (continuousOn_iff_continuous_domRestrict.mpr (continuous_correlation m hm u w)).add
      continuousOn_const
  have hF_diff : DifferentiableOn ℂ F futureTube :=
    (differentiableOn_correlation m hm u w).add (differentiableOn_const k)
  have hF_real (x : MinkowskiSpace) : F (ofRealSpace x) = inner ℂ u (translation m hm x w) := by
    dsimp only [F, k, Ω]
    rw [correlation_real]
    ring
  -- Vanishing on the open subset `U = {z ∈ futureTube | realPart z ∈ ball c (ρ / 2)}`.
  let realPart4 : ComplexSpacetime → MinkowskiSpace := fun z i => (z i).re
  have hcont_re : Continuous realPart4 :=
    continuous_pi fun i => Complex.continuous_re.comp (continuous_apply i)
  let U : Set ComplexSpacetime := futureTube ∩ realPart4 ⁻¹' ball c (ρ / 2)
  have hU_open : IsOpen U := isOpen_futureTube.inter (isOpen_ball.preimage hcont_re)
  have hU_zero : ∀ z ∈ U, F z = 0 := by
    intro z hz
    let x : MinkowskiSpace := realPart4 z
    let y : MinkowskiSpace := imagPart z
    have hy : FutureTimelike y := sub_pos.mp hz.1
    have hxball : ‖x - c‖ < ρ / 2 := by simpa [U, mem_ball, dist_eq_norm, x] using hz.2
    let r_y : ℝ := (ρ / 2) / (‖y‖ + 1)
    have hr_y : 0 < r_y := div_pos (half_pos hρ) (by positivity)
    let φ : ℂ → ℂ := fun ζ => F (slice x y ζ)
    have hφ_cont : ContinuousOn φ {ζ : ℂ | 0 ≤ ζ.im} :=
      hF_cont.comp (continuous_slice x y).continuousOn (fun _ hζ => slice_closed_future x hy hζ)
    have hφ_ana : AnalyticOnNhd ℂ φ {ζ : ℂ | 0 < ζ.im} := by
      apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_im)
      intro ζ hζ
      have hmem := slice_future x hy hζ
      exact (((hF_diff _ hmem).differentiableAt (isOpen_futureTube.mem_nhds hmem)).comp ζ
        (differentiable_slice x y ζ)).differentiableWithinAt
    have hmatch : ∀ t : ℝ, |t| < r_y → φ t = 0 := by
      intro t ht
      change F (slice x y t) = 0
      rw [slice_real, hF_real]
      apply hball
      rw [mem_ball, dist_eq_norm]
      have hdist : ‖x + t • y - c‖ ≤ ‖x - c‖ + |t| * ‖y‖ := by
        calc
          ‖x + t • y - c‖ = ‖(x - c) + t • y‖ := by congr 1; abel
          _ ≤ ‖x - c‖ + ‖t • y‖ := norm_add_le _ _
          _ = ‖x - c‖ + |t| * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs]
      have hty : |t| * ‖y‖ ≤ ρ / 2 := by
        have h1 : |t| * ‖y‖ ≤ r_y * ‖y‖ :=
          mul_le_mul_of_nonneg_right ht.le (norm_nonneg y)
        have h2 : r_y * ‖y‖ ≤ ρ / 2 := by
          dsimp [r_y]
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < ‖y‖ + 1)]
          nlinarith [half_pos hρ]
        exact h1.trans h2
      linarith
    let G := RealAxisGluing.glue φ (fun _ => 0)
    have hG_ana : AnalyticOnNhd ℂ G (RealAxisGluing.collarDomain r_y) :=
      RealAxisGluing.analyticOnNhd_glue r_y hφ_cont continuousOn_const hφ_ana
        (fun _ _ => analyticAt_const) hmatch
    have hnegI : (-I : ℂ) ∈ RealAxisGluing.collarDomain r_y := Or.inl (by simp)
    have hG_ev : G =ᶠ[𝓝 (-I : ℂ)] 0 := by
      filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds
        (show (-I : ℂ).im < 0 by simp)] with ζ hζ
      exact RealAxisGluing.glue_lower φ (fun _ => 0) ζ hζ
    have hG_zero := hG_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (isPreconnected_collarDomain hr_y) hnegI hG_ev
    have hI_mem : (I : ℂ) ∈ RealAxisGluing.collarDomain r_y := Or.inl (by simp)
    have hGI := hG_zero hI_mem
    dsimp only [G] at hGI
    rw [RealAxisGluing.glue_upper _ _ _ (by simp)] at hGI
    have hslice_I : slice x y I = z := by
      ext i
      apply Complex.ext <;> simp [slice, x, y, realPart4, imagPart, ofRealSpace]
    simpa only [φ, hslice_I, Pi.zero_apply] using hGI
  let z₀ : ComplexSpacetime := ofRealSpace c + temporal I
  have hz₀_U : z₀ ∈ U := by
    refine ⟨?_, ?_⟩
    · change 0 < margin (ofRealSpace c + temporal I)
      rw [margin_real_add, temporal_margin]
      simp
    · change realPart4 z₀ ∈ ball c (ρ / 2)
      have hre : realPart4 z₀ = c := by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i <;>
          simp [z₀, realPart4, ofRealSpace, temporal]
      rw [hre]
      exact mem_ball_self (half_pos hρ)
  have hF_ev : F =ᶠ[𝓝 z₀] 0 := Filter.eventuallyEq_of_mem (hU_open.mem_nhds hz₀_U) hU_zero
  have hF_tube : EqOn F 0 futureTube :=
    eqOn_zero_of_convex isOpen_futureTube convex_futureTube hF_diff hz₀_U.1 hF_ev
  have hF_closed : EqOn F 0 closedFutureTube :=
    hF_tube.of_subset_closure hF_cont continuousOn_const
      (fun _ hz => show 0 ≤ margin _ from le_of_lt hz)
      closedFutureTube_subset_closure
  intro x
  rw [← hF_real x]
  exact hF_closed (ofRealSpace_mem x)

/-- Difference-form translation chain applied to the Fock vacuum:
`[(y₁, A₁), …, (y_k, A_k)] ↦ T(y₁) A₁ T(y₂) A₂ ⋯ T(y_k) A_k Ω`. -/
def translatedChain :
    List (MinkowskiSpace × Op m hm) → ScalarFockSpace m hm
  | [] => vacuum (OneParticleSpace m hm)
  | (y, A) :: rest => translation m hm y (A (translatedChain rest))

set_option backward.isDefEq.respectTransparency false in
theorem translation_vacuum (x : MinkowskiSpace) :
    translation m hm x (vacuum (OneParticleSpace m hm)) = vacuum (OneParticleSpace m hm) :=
  secondQuantization_vacuum _ _

set_option backward.isDefEq.respectTransparency false in
theorem translation_neg_apply_translation (x : MinkowskiSpace) (v : ScalarFockSpace m hm) :
    translation m hm (-x) (translation m hm x v) = v := by
  change ((translation m hm (-x)).comp (translation m hm x)) v = v
  rw [← translation_add m hm (-x) x, neg_add_cancel]
  have h0 : translation m hm 0 = poincare m hm 1 := by
    rw [← poincare_translation]; rfl
  rw [h0, poincare_one, ContinuousLinearMap.id_apply]

set_option backward.isDefEq.respectTransparency false in
theorem conjugation_translation_apply (x : MinkowskiSpace) (A : Op m hm)
    (v : ScalarFockSpace m hm) :
    conjugation m hm (translationElement x) A v =
      translation m hm x (A (translation m hm (-x) v)) := by
  rw [conjugation_apply, ← translationElement_neg, translationElement, translationElement,
    poincare_translation, poincare_translation]

set_option backward.isDefEq.respectTransparency false in
/-- **Right-to-left Reeh–Schlieder chain induction:** If `v` is orthogonal to `(regionAlgebra O) Ω`
and `U` fits inside `O` under all small translations `x ∈ ball 0 δ`, then `v` is orthogonal to
every arbitrarily translated product chain `T(y₁) A₁ ⋯ T(y_k) A_k Ω` with `A_j ∈ regionAlgebra U`. -/
theorem reeh_schlieder_chain {U : Set MinkowskiSpace}
    (ls : List (MinkowskiSpace × regionAlgebra m hm U)) :
    ∀ (O : Set MinkowskiSpace) (δ : ℝ), 0 < δ →
      (∀ x ∈ ball (0 : MinkowskiSpace) δ, poincareActOnRegion (translationElement x) U ⊆ O) →
      ∀ (v : ScalarFockSpace m hm),
        (∀ B : regionAlgebra m hm O,
          inner ℂ v ((B : Op m hm) (vacuum (OneParticleSpace m hm))) = 0) →
        inner ℂ v (translatedChain m hm (ls.map fun p => (p.1, (p.2 : Op m hm)))) = 0 := by
  induction ls with
  | nil =>
    intro O _ _ _ v hv
    exact hv 1
  | cons head rest ih =>
    rcases head with ⟨y, A⟩
    intro O δ hδ hshift v hv
    simp only [List.map_cons, translatedChain]
    let w : ScalarFockSpace m hm :=
      (A : Op m hm) (translatedChain m hm (rest.map fun p => (p.1, (p.2 : Op m hm))))
    refine futureTube_zero_of_real_ball m hm v w 0 (half_pos hδ) ?_ y
    intro x hx
    have hx_norm : ‖x‖ < δ / 2 := by simpa [mem_ball_zero_iff] using hx
    let T : Op m hm := (translation m hm x).comp (A : Op m hm)
    have hinner_eq : inner ℂ v (translation m hm x w) =
        inner ℂ (T.adjoint v)
          (translatedChain m hm (rest.map fun p => (p.1, (p.2 : Op m hm)))) := by
      rw [ContinuousLinearMap.adjoint_inner_left]
      rfl
    rw [hinner_eq]
    let O' : Set MinkowskiSpace := poincareActOnRegion (translationElement (-x)) O
    refine ih O' (δ / 2) (half_pos hδ) ?_ (T.adjoint v) ?_
    · intro x' hx'
      have hx'_norm : ‖x'‖ < δ / 2 := by simpa [mem_ball_zero_iff] using hx'
      have hsum_mem : x + x' ∈ ball (0 : MinkowskiSpace) δ := by
        rw [mem_ball_zero_iff]
        exact (norm_add_le x x').trans_lt (by linarith)
      have hsub := hshift (x + x') hsum_mem
      rw [translationElement, translation_region]
      rintro _ ⟨u, hu, rfl⟩
      rw [show O' = poincareActOnRegion (translationElement (-x)) O from rfl,
        translationElement, translation_region]
      have hmemO : u + (x + x') ∈ O := by
        apply hsub
        rw [translationElement, translation_region]
        exact ⟨u, hu, rfl⟩
      refine ⟨u + (x + x'), hmemO, ?_⟩
      dsimp only
      abel
    · intro B
      rw [ContinuousLinearMap.adjoint_inner_left]
      change inner ℂ v (translation m hm x ((A : Op m hm) ((B : Op m hm)
        (vacuum (OneParticleSpace m hm))))) = 0
      let Ax : Op m hm := conjugation m hm (translationElement x) (A : Op m hm)
      let Bx : Op m hm := conjugation m hm (translationElement x) (B : Op m hm)
      have hAx_mem : Ax ∈ regionAlgebra m hm O := by
        have h1 := conjugation_mem m hm (translationElement x) A.property
        have hsub : poincareActOnRegion (translationElement x) U ⊆ O :=
          hshift x (by rw [mem_ball_zero_iff]; linarith)
        exact FreeScalarLocalAlgebras.isotony m hm (Set.preimage_mono hsub) h1
      have hBx_mem : Bx ∈ regionAlgebra m hm O := by
        have h1 := conjugation_mem m hm (translationElement x) B.property
        have heqO : poincareActOnRegion (translationElement x) O' = O := by
          ext z
          simp only [O', translationElement, translation_region, mem_image]
          constructor
          · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
            simpa [add_assoc] using hw
          · intro hz
            exact ⟨z + (-x), ⟨z, hz, rfl⟩, by abel⟩
        rwa [heqO] at h1
      have hprod_apply : (Ax * Bx) (vacuum (OneParticleSpace m hm)) =
          translation m hm x ((A : Op m hm) ((B : Op m hm) (vacuum (OneParticleSpace m hm)))) := by
        change Ax (Bx (vacuum (OneParticleSpace m hm))) = _
        simp only [Ax, Bx, conjugation_translation_apply, translation_vacuum,
          translation_neg_apply_translation]
      rw [← hprod_apply]
      exact hv ⟨Ax * Bx, mul_mem hAx_mem hBx_mem⟩

/-- Product of arbitrarily translated local operators from `regionAlgebra m hm U`. -/
def chainOp {U : Set MinkowskiSpace} :
    List (MinkowskiSpace × regionAlgebra m hm U) → Op m hm
  | [] => 1
  | (x, A) :: rest => conjugation m hm (translationElement x) (A : Op m hm) * chainOp rest

/-- Reindex a list of absolute translations into difference-form translations. -/
def diffList {U : Set MinkowskiSpace} (prev : MinkowskiSpace) :
    List (MinkowskiSpace × regionAlgebra m hm U) → List (MinkowskiSpace × regionAlgebra m hm U)
  | [] => []
  | (x, A) :: rest => (x - prev, A) :: diffList x rest

set_option backward.isDefEq.respectTransparency false in
theorem translation_neg_chainOp {U : Set MinkowskiSpace}
    (ls : List (MinkowskiSpace × regionAlgebra m hm U)) :
    ∀ prev : MinkowskiSpace,
      translation m hm (-prev) (chainOp m hm ls (vacuum (OneParticleSpace m hm))) =
        translatedChain m hm ((diffList m hm prev ls).map fun p => (p.1, (p.2 : Op m hm))) := by
  induction ls with
  | nil =>
    intro prev
    change translation m hm (-prev) (vacuum (OneParticleSpace m hm)) =
      vacuum (OneParticleSpace m hm)
    exact translation_vacuum m hm (-prev)
  | cons head rest ih =>
    rcases head with ⟨x, A⟩
    intro prev
    change translation m hm (-prev) (conjugation m hm (translationElement x) (A : Op m hm)
        (chainOp m hm rest (vacuum (OneParticleSpace m hm)))) =
      translation m hm (x - prev)
        ((A : Op m hm) (translatedChain m hm
          ((diffList m hm x rest).map fun p => (p.1, (p.2 : Op m hm)))))
    rw [conjugation_translation_apply]
    have hadd : translation m hm (-prev) (translation m hm x
        ((A : Op m hm) (translation m hm (-x) (chainOp m hm rest (vacuum (OneParticleSpace m hm)))))) =
        translation m hm (x - prev)
          ((A : Op m hm) (translation m hm (-x) (chainOp m hm rest (vacuum (OneParticleSpace m hm))))) := by
      change ((translation m hm (-prev)).comp (translation m hm x)) _ = _
      rw [← translation_add m hm (-prev) x, show -prev + x = x - prev by abel]
    rw [hadd, ih x]

set_option backward.isDefEq.respectTransparency false in
theorem chainOp_vacuum_eq_translatedChain {U : Set MinkowskiSpace}
    (ls : List (MinkowskiSpace × regionAlgebra m hm U)) :
    chainOp m hm ls (vacuum (OneParticleSpace m hm)) =
      translatedChain m hm ((diffList m hm 0 ls).map fun p => (p.1, (p.2 : Op m hm))) := by
  have h := translation_neg_chainOp m hm ls 0
  have h0 : translation m hm 0 = ContinuousLinearMap.id ℂ (ScalarFockSpace m hm) := by
    rw [show translation m hm 0 = poincare m hm 1 by rw [← poincare_translation]; rfl,
      poincare_one]
  rw [neg_zero, h0, ContinuousLinearMap.id_apply] at h
  exact h

/-- All spacetime translates of real-test one-particle vectors localized in `U`. -/
def translatedLocalizedOneParticle (U : Set MinkowskiSpace) : Set (OneParticleSpace m hm) :=
  ⋃ x : MinkowskiSpace,
    FreeScalarLocalAlgebras.localizedOneParticle m hm
      (WithLp.ofLp ⁻¹' poincareActOnRegion (translationElement x) U)

/-- **One-particle local-translate density:** For every nonempty open ball `ball x₀ ε`, the
complex linear span of all spacetime translates of localized one-particle vectors is dense in
`OneParticleSpace m hm`. -/
theorem dense_span_translatedLocalizedOneParticle (x₀ : MinkowskiSpace) {ε : ℝ} (hε : 0 < ε) :
    Dense ((Submodule.span ℂ (translatedLocalizedOneParticle m hm (ball x₀ ε))) :
      Set (OneParticleSpace m hm)) := by
  let V : Submodule ℂ (OneParticleSpace m hm) :=
    Submodule.span ℂ (translatedLocalizedOneParticle m hm (ball x₀ ε))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_orthogonal_eq_closure]
  suffices hbot : Vᗮ = ⊥ by
    rw [hbot]
    exact Submodule.bot_orthogonal_eq_top
  rw [Submodule.eq_bot_iff]
  intro v hv
  have hv_mem (w : OneParticleSpace m hm) (hw : w ∈ translatedLocalizedOneParticle m hm (ball x₀ ε)) :
      inner ℂ v w = 0 := by
    have h1 := (Submodule.mem_orthogonal V v).mp hv w (Submodule.subset_span hw)
    exact (inner_conj_symm (𝕜 := ℂ) v w).symm.trans (by rw [h1, map_zero])
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  have hlocal_inner (y : EuclideanSpace ℝ (Fin 4)) (f : SchwartzSpace4)
      (hf : tsupport f ⊆ Metric.closedBall y r) :
      inner ℂ v (massShellRestriction m hm f) = 0 := by
    apply hv_mem
    refine mem_iUnion.mpr ⟨WithLp.ofLp y - x₀, f, ?_, rfl⟩
    intro z hz
    have hzb : z ∈ Metric.closedBall y r := hf (subset_tsupport f hz)
    have hdist_eucl : ‖z - y‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hzb
    have hdist_sup : ‖WithLp.ofLp z - WithLp.ofLp y‖ ≤ r := by
      apply (pi_norm_le_iff_of_nonneg hr.le).mpr
      intro i
      have hi := PiLp.norm_apply_le (z - y) i
      exact hi.trans hdist_eucl
    change WithLp.ofLp z ∈ poincareActOnRegion (translationElement (WithLp.ofLp y - x₀)) (ball x₀ ε)
    rw [translationElement, translation_region]
    refine ⟨WithLp.ofLp z - (WithLp.ofLp y - x₀), ?_, by dsimp only; abel⟩
    rw [mem_ball, dist_eq_norm]
    have hsub : WithLp.ofLp z - (WithLp.ofLp y - x₀) - x₀ = WithLp.ofLp z - WithLp.ofLp y := by
      abel
    rw [hsub]
    exact hdist_sup.trans_lt (half_lt_self hε)
  have hall_re (u : OneParticleSpace m hm)
      (hu : ∀ (y : EuclideanSpace ℝ (Fin 4)) (f : SchwartzSpace4),
        tsupport f ⊆ Metric.closedBall y r →
          FreeScalarLocalRealKleinGordon.realFunctional m hm u f = 0) :
      ∀ f : SchwartzSpace4, FreeScalarLocalRealKleinGordon.realFunctional m hm u f = 0 := by
    have hcompact : ∀ g : SchwartzSpace4,
        HasCompactSupport (g : EuclideanSpace ℝ (Fin 4) → ℝ) →
          FreeScalarLocalRealKleinGordon.realFunctional m hm u g = 0 := fun g hg =>
      TubeDensity.eq_zero_of_local (FreeScalarLocalRealKleinGordon.realFunctional m hm u)
        Set.univ hr (fun y _ f hf => hu y f hf) g hg (Set.subset_univ _)
    intro f
    have h1 := (FreeScalarLocalRealKleinGordon.annihilates_iff_compact m hm Set.univ u).mpr
      (fun g hg _ => hcompact g hg)
    exact h1 f (Set.subset_univ _)
  have hre_zero : ∀ f : SchwartzSpace4, (inner ℂ v (massShellRestriction m hm f)).re = 0 :=
    hall_re v (fun y f hf => by simp [FreeScalarLocalRealKleinGordon.realFunctional_apply,
      hlocal_inner y f hf])
  have him_zero : ∀ f : SchwartzSpace4, (inner ℂ v (massShellRestriction m hm f)).im = 0 := by
    have hI := hall_re (I • v) (fun y f hf => by
      simp [FreeScalarLocalRealKleinGordon.realFunctional_apply, hlocal_inner y f hf])
    intro f
    have hf := hI f
    simpa [FreeScalarLocalRealKleinGordon.realFunctional_apply, inner_smul_left] using hf
  have hcomplex_zero : ∀ f : SchwartzSpace4, inner ℂ v (massShellRestriction m hm f) = 0 := by
    intro f
    exact Complex.ext (hre_zero f) (him_zero f)
  have hv_global : v ∈ (Submodule.span ℂ (Set.range (massShellRestriction m hm)))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨f, rfl⟩ := hw
      have hcz : inner ℂ v (massShellRestriction m hm f) = 0 := hcomplex_zero f
      exact (inner_conj_symm (𝕜 := ℂ) (massShellRestriction m hm f) v).symm.trans
        (congrArg (starRingEnd ℂ) hcz |>.trans (map_zero _))
    | zero => exact inner_zero_left v
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
  rw [← Submodule.orthogonal_closure, massShellRestriction_dense_span m hm,
    Submodule.top_orthogonal_eq_bot] at hv_global
  exact hv_global

set_option backward.isDefEq.respectTransparency false in
/-- **Headline 4 (Local Reeh–Schlieder Theorem):** For every nonempty open region
`O ⊆ MinkowskiSpace`, the Fock vacuum is cyclic for the local algebra `regionAlgebra m hm O`. -/
theorem local_reeh_schlieder
    {O : Set MinkowskiSpace} (hO : IsOpen O) (hOne : O.Nonempty) :
    DenseRange (VacuumAlgebraCyclicity.evaluation (regionAlgebra m hm O)
      (vacuum (OneParticleSpace m hm))) := by
  let Ω : ScalarFockSpace m hm := vacuum (OneParticleSpace m hm)
  let R : Submodule ℂ (ScalarFockSpace m hm) :=
    (VacuumAlgebraCyclicity.evaluation (regionAlgebra m hm O) Ω).toLinearMap.range
  change Dense (R : Set (ScalarFockSpace m hm))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_orthogonal_eq_closure]
  suffices hbot : Rᗮ = ⊥ by
    rw [hbot]
    exact Submodule.bot_orthogonal_eq_top
  rw [Submodule.eq_bot_iff]
  intro u hu
  have huO : ∀ B : regionAlgebra m hm O, inner ℂ u ((B : Op m hm) Ω) = 0 := by
    intro B
    have h1 := (Submodule.mem_orthogonal R u).mp hu ((B : Op m hm) Ω) ⟨B, rfl⟩
    exact (inner_conj_symm (𝕜 := ℂ) u ((B : Op m hm) Ω)).symm.trans (by rw [h1, map_zero])
  obtain ⟨x₀, hx₀⟩ := hOne
  obtain ⟨ε, hε, hballO⟩ := Metric.isOpen_iff.mp hO x₀ hx₀
  let U : Set MinkowskiSpace := ball x₀ (ε / 2)
  have hshift : ∀ x ∈ ball (0 : MinkowskiSpace) (ε / 2),
      poincareActOnRegion (translationElement x) U ⊆ O := by
    intro x hx
    rw [translationElement, translation_region]
    rintro _ ⟨y, hy, rfl⟩
    apply hballO
    rw [mem_ball, dist_eq_norm] at hy ⊢
    rw [mem_ball_zero_iff] at hx
    calc
      ‖y + x - x₀‖ = ‖(y - x₀) + x‖ := by congr 1; abel
      _ ≤ ‖y - x₀‖ + ‖x‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hy hx
      _ = ε := add_halves ε
  have hchain : ∀ ls : List (MinkowskiSpace × regionAlgebra m hm U),
      inner ℂ u (chainOp m hm ls Ω) = 0 := by
    intro ls
    rw [chainOp_vacuum_eq_translatedChain m hm ls]
    exact reeh_schlieder_chain m hm (diffList m hm 0 ls) O (ε / 2) (half_pos hε) hshift u huO
  -- Submodule spanned by all translated local-operator chains applied to `Ω`.
  let M : Submodule ℂ (ScalarFockSpace m hm) :=
    Submodule.span ℂ (Set.range (fun ls : List (MinkowskiSpace × regionAlgebra m hm U) =>
      chainOp m hm ls Ω))
  let Mcl : Submodule ℂ (ScalarFockSpace m hm) := M.topologicalClosure
  -- The closed star-subalgebra of operators preserving `Mcl` together with their adjoints.
  let Scl : StarSubalgebra ℂ (Op m hm) :=
    { carrier := {T : Op m hm | (∀ v ∈ Mcl, T v ∈ Mcl) ∧ (∀ v ∈ Mcl, star T v ∈ Mcl)}
      mul_mem' := fun {T₁ T₂} h₁ h₂ =>
        ⟨fun v hv => h₁.1 _ (h₂.1 v hv),
         fun v hv => by rw [star_mul]; exact h₂.2 _ (h₁.2 v hv)⟩
      add_mem' := fun {T₁ T₂} h₁ h₂ =>
        ⟨fun v hv => Mcl.add_mem (h₁.1 v hv) (h₂.1 v hv),
         fun v hv => by rw [star_add]; exact Mcl.add_mem (h₁.2 v hv) (h₂.2 v hv)⟩
      algebraMap_mem' := fun c =>
        ⟨fun v hv => by
          change (c • ContinuousLinearMap.id ℂ _) v ∈ Mcl
          exact Mcl.smul_mem c hv,
         fun v hv => by
          rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one]
          change ((star c) • ContinuousLinearMap.id ℂ _) v ∈ Mcl
          exact Mcl.smul_mem (star c) hv⟩
      star_mem' := fun {T} hT => ⟨hT.2, by simpa only [star_star] using hT.1⟩ }
  have hScl_closed : IsClosed (Scl : Set (Op m hm)) := by
    have h1 : IsClosed {T : Op m hm | ∀ v ∈ Mcl, T v ∈ Mcl} := by
      have : {T : Op m hm | ∀ v ∈ Mcl, T v ∈ Mcl} =
          ⋂ v : Mcl, (fun T : Op m hm => T v.1) ⁻¹' (Mcl : Set (ScalarFockSpace m hm)) := by
        ext T
        simp
      rw [this]
      exact isClosed_iInter fun v =>
        isClosed_closure.preimage (ContinuousLinearMap.apply ℂ _ v.1).continuous
    have h2 : IsClosed {T : Op m hm | ∀ v ∈ Mcl, star T v ∈ Mcl} :=
      h1.preimage continuous_star
    exact h1.inter h2
  have hgen_mem : segalUnitaryGenerators (translatedLocalizedOneParticle m hm U) ⊆ (Scl : Set (Op m hm)) := by
    rintro T ⟨f, hf, t, rfl⟩
    obtain ⟨x, hx⟩ := mem_iUnion.mp hf
    have hx' : f ∈ poincareOneParticleEquiv m hm (translationElement x) ''
        FreeScalarLocalAlgebras.localizedOneParticle m hm (WithLp.ofLp ⁻¹' U) := by
      rw [FreeScalarLocalAlgebras.localizedOneParticle_poincare, poincareRegion_preimage]
      exact hx
    obtain ⟨g, hg, rfl⟩ := hx'
    have hconj_eq : ((segalUnitaryGroup (poincareOneParticleEquiv m hm (translationElement x) g)).U t).toClm =
        conjugation m hm (translationElement x) (((segalUnitaryGroup g).U t).toClm) :=
      (secondQuantizationEquiv_conj_segalUnitaryGroup
        (poincareOneParticleEquiv m hm (translationElement x)) g t).symm
    let Ag : regionAlgebra m hm U :=
      ⟨((segalUnitaryGroup g).U t).toClm, segalLocalAlgebra_generator_mem g hg t⟩
    have hpres (B : regionAlgebra m hm U) :
        ∀ v ∈ Mcl, conjugation m hm (translationElement x) (B : Op m hm) v ∈ Mcl := by
      let Bop : Op m hm := conjugation m hm (translationElement x) (B : Op m hm)
      have hM : M ∈ Module.End.invtSubmodule Bop := by
        rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
        intro v hv
        induction hv using Submodule.span_induction with
        | mem _ hls =>
          obtain ⟨ls, rfl⟩ := hls
          exact Submodule.subset_span ⟨(x, B) :: ls, rfl⟩
        | zero => simp [M.zero_mem]
        | add a b _ _ ha hb => simpa using M.add_mem ha hb
        | smul c a _ ha => simpa using M.smul_mem c ha
      exact (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
        (Submodule.topologicalClosure_mem_invtSubmodule hM)
    rw [hconj_eq]
    refine ⟨hpres Ag, ?_⟩
    rw [← map_star]
    exact hpres (star Ag)
  have halg_le : segalLocalAlgebra (translatedLocalizedOneParticle m hm U) ≤ Scl :=
    StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le hgen_mem) hScl_closed
  have hΩ_Mcl : Ω ∈ Mcl := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨[], rfl⟩)
  have hu_Mcl : ∀ v ∈ Mcl, inner ℂ u v = 0 := by
    have hker : M ≤ (innerSL ℂ u).ker := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨ls, rfl⟩
      exact hchain ls
    have hker_closed : IsClosed ((innerSL ℂ u).ker : Set (ScalarFockSpace m hm)) :=
      isClosed_singleton.preimage (innerSL ℂ u).continuous
    exact Submodule.topologicalClosure_minimal M hker hker_closed
  have hdense : DenseRange (VacuumAlgebraCyclicity.evaluation
      (segalLocalAlgebra (translatedLocalizedOneParticle m hm U)) Ω) :=
    segalLocalAlgebra_denseRange_vacuum _
      (dense_span_translatedLocalizedOneParticle m hm x₀ (half_pos hε))
  have heq_zero : (fun v : ScalarFockSpace m hm => inner ℂ u v) = fun _ => (0 : ℂ) := by
    refine hdense.equalizer (continuous_const.inner continuous_id) continuous_const ?_
    funext B
    exact hu_Mcl _ ((halg_le B.property).1 Ω hΩ_Mcl)
  exact inner_self_eq_zero.mp (congrFun heq_zero u)

/-- **Vacuum Separating Property (general open causal complement):** If `causalComplement O`
contains a nonempty open set `V`, then the vacuum vector is separating for `regionAlgebra m hm O`. -/
theorem vacuum_separating_of_open_causalComplement {O V : Set MinkowskiSpace}
    (hV : IsOpen V) (hVne : V.Nonempty) (hVO : V ⊆ causalComplement O)
    (A : regionAlgebra m hm O)
    (hA : (A : Op m hm) (vacuum (OneParticleSpace m hm)) = 0) :
    (A : Op m hm) = 0 := by
  have hdense := local_reeh_schlieder m hm hV hVne
  apply ContinuousLinearMap.ext
  intro ψ
  refine congrFun (hdense.equalizer (A : Op m hm).continuous continuous_const ?_) ψ
  funext B
  have hcomm := locality m hm O V hVO A B
  have hcomm_op : (A : Op m hm) * (B : Op m hm) = (B : Op m hm) * (A : Op m hm) := by
    have := congrArg (fun X : globalAlgebra m hm => (X : Op m hm)) hcomm.eq
    simpa [embed_coe] using this
  change (A : Op m hm) ((B : Op m hm) (vacuum (OneParticleSpace m hm))) = 0
  have hmul : (A : Op m hm) ((B : Op m hm) (vacuum (OneParticleSpace m hm))) =
      ((A : Op m hm) * (B : Op m hm)) (vacuum (OneParticleSpace m hm)) := rfl
  rw [hmul, hcomm_op]
  change (B : Op m hm) ((A : Op m hm) (vacuum (OneParticleSpace m hm))) = 0
  rw [hA, map_zero]

/-- **Vacuum Separating Property (bounded regions):** For every bounded region `O`, the Fock
vacuum is separating for `regionAlgebra m hm O`. -/
theorem vacuum_separating_of_bounded {O : Set MinkowskiSpace}
    (hO : Bornology.IsBounded O) (A : regionAlgebra m hm O)
    (hA : (A : Op m hm) (vacuum (OneParticleSpace m hm)) = 0) :
    (A : Op m hm) = 0 := by
  obtain ⟨R₀, hR₀⟩ := hO.subset_closedBall (0 : MinkowskiSpace)
  let R : ℝ := max R₀ 0 + 1
  have hR : 0 < R := by dsimp [R]; linarith [le_max_right R₀ 0]
  have hO_lt : ∀ x ∈ O, ‖x‖ < R := fun x hx => by
    have hx' : ‖x‖ ≤ R₀ := by simpa [mem_closedBall, dist_eq_norm] using hR₀ hx
    dsimp [R]
    linarith [le_max_left R₀ 0]
  let c : MinkowskiSpace := ![0, 4 * R, 0, 0]
  have hsub : ball c R ⊆ causalComplement O := by
    intro y hy x hx
    have hx_lt := hO_lt x hx
    have hx0 : |x 0| < R := (by simpa using norm_le_pi_norm x 0 : |x 0| ≤ ‖x‖).trans_lt hx_lt
    have hx1 : |x 1| < R := (by simpa using norm_le_pi_norm x 1 : |x 1| ≤ ‖x‖).trans_lt hx_lt
    have hy_lt : ‖y - c‖ < R := by simpa [mem_ball, dist_eq_norm] using hy
    have hy0 : |y 0| < R := by
      have := (norm_le_pi_norm (y - c) 0).trans_lt hy_lt
      simpa [c] using this
    have hy1 : |y 1 - 4 * R| < R := by
      have := (norm_le_pi_norm (y - c) 1).trans_lt hy_lt
      simpa [c] using this
    have ht_lt : |y 0 - x 0| < 2 * R := by
      calc
        |y 0 - x 0| = |y 0 + (-x 0)| := by ring_nf
        _ ≤ |y 0| + |x 0| := by simpa [abs_neg] using abs_add_le (y 0) (-x 0)
        _ < R + R := add_lt_add hy0 hx0
        _ = 2 * R := by ring
    have ht_sq : (y 0 - x 0) ^ 2 < (2 * R) ^ 2 := by
      rw [← sq_abs (y 0 - x 0)]
      exact sq_lt_sq' (by linarith [abs_nonneg (y 0 - x 0)]) ht_lt
    have hs_gt : 2 * R < y 1 - x 1 := by
      have h1 := (abs_lt.mp hy1).1
      have h2 := (abs_lt.mp hx1).2
      linarith
    have hs_sq : (2 * R) ^ 2 < (y 1 - x 1) ^ 2 := by
      nlinarith
    change 0 < lorentzInner (y - x) (y - x)
    rw [lorentz_square]
    simp only [Pi.sub_apply]
    nlinarith [sq_nonneg (y 2 - x 2), sq_nonneg (y 3 - x 3)]
  exact vacuum_separating_of_open_causalComplement m hm isOpen_ball
    ⟨c, mem_ball_self hR⟩ hsub A hA

set_option backward.isDefEq.respectTransparency false in
/-- **Operator-Level Vacuum Entanglement Rigidity:** If a bounded-region local observable `C` has
vanishing connected covariance with `star C` on any nonempty open real locality window
`W ⊆ interior (localityDomain O O)`, then `C` is identically a scalar multiple of the identity
operator on the entire Fock space. -/
theorem eq_scalar_of_vanishing_covariance_on_open {O W : Set MinkowskiSpace}
    (hO : Bornology.IsBounded O) (C : regionAlgebra m hm O)
    (hW : IsOpen W) (hWne : W.Nonempty) (hWsub : W ⊆ interior (localityDomain O O))
    (hzero : ∀ x ∈ W,
      vacuumState m hm (embed m hm O (star C) * action m hm (translationElement x) (embed m hm O C)) -
        vacuumState m hm (embed m hm O (star C)) * vacuumState m hm (embed m hm O C) = 0) :
    (C : Op m hm) = (vacuumState m hm (embed m hm O C)) • (1 : Op m hm) := by
  have hc := centered_eq_zero_of_vanishing_covariance_on_open m hm hO C hW hWne hWsub hzero
  let c : ℂ := vacuumState m hm (embed m hm O C)
  let D : regionAlgebra m hm O := C - c • 1
  have hD0 : (D : Op m hm) (vacuum (OneParticleSpace m hm)) = 0 := by
    let Ω : ScalarFockSpace m hm := vacuum (OneParticleSpace m hm)
    change (C : Op m hm) Ω - c • Ω = 0
    have hval : c • Ω = (vacuumProjection m hm ((C : Op m hm) Ω) : ScalarFockSpace m hm) := by
      rw [vacuumProjection, InnerProductSpace.rankOne_apply]
      rfl
    rw [hval]
    exact hc
  have hD := vacuum_separating_of_bounded m hm hO D hD0
  have hsub : (C : Op m hm) - c • (1 : Op m hm) = 0 := hD
  exact sub_eq_zero.mp hsub

end LocalReehSchlieder

/-! ## Pillar D — Non-Degenerate & Negative Controls -/

section Controls

variable (m : ℝ) (hm : 0 < m)

open FreeScalarCompactLocalMode FreeScalarLocalityBoundaryMatching

/-- Explicit real-centered geometric patch at `0` for `box` and `separatedBox`. -/
def separatedBoxPatch : Patch box separatedBox where
  center := 0
  gap := 20
  size := 27
  gap_pos := by norm_num
  size_nonneg := by norm_num
  separation := by simpa [shiftedRegion] using separatedBox_separation
  bound := by
    rintro a ha _ ⟨b, hb, rfl⟩
    simp only [add_zero]
    have ha_norm : ‖a‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
      intro i
      exact (ha i).le
    have hb_dist : ‖b - separatedCenter‖ ≤ 3 / 2 := by
      rw [separatedBox_eq_ball, mem_ball, dist_eq_norm] at hb
      exact hb.le
    have hc_norm : ‖separatedCenter‖ ≤ 24 := by
      apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
      intro i
      fin_cases i <;> norm_num [separatedCenter]
    have hb_norm : ‖b‖ ≤ 51 / 2 := by
      have := norm_add_le (b - separatedCenter) separatedCenter
      rw [sub_add_cancel] at this
      linarith
    have hab := norm_sub_le b a
    linarith

/-- **Non-degenerate separated-box joint analyticity control:** Produces concrete bounded local
observables `C ∈ regionAlgebra box` and `D ∈ regionAlgebra separatedBox` whose joint continuation
`F = continuation (star C) D` is jointly analytic on `continuationDomain box separatedBox`, has a
convergent polydisc power series at `0`, is nonzero at `0`, decays exponentially along positive
imaginary time, is nonconstant on `continuationDomain box separatedBox`, and has a nonzero
higher-order multi-index Taylor coefficient `α ≠ 0`. -/
theorem separated_boxes_nonconstant_joint_control :
    ∃ (C : regionAlgebra m hm box) (D : regionAlgebra m hm separatedBox),
      let F := continuation m hm (star C) D
      let r := patchRadius separatedBoxPatch / 2
      0 < r ∧
      AnalyticOnNhd ℂ F (continuationDomain box separatedBox) ∧
      HasFPowerSeriesOnBall F (polydiscSeries F 0 r) 0 (ENNReal.ofReal r) ∧
      F 0 ≠ 0 ∧
      (∀ τ : ℝ, 0 < τ →
        temporal ((τ : ℂ) * I) ∈ continuationDomain box separatedBox ∧
        ‖F (temporal ((τ : ℂ) * I))‖ ≤
          Real.exp (-(2 * Real.pi * m) * τ) * ‖(star C : Op m hm)‖ * ‖(D : Op m hm)‖) ∧
      (∃ z₁ ∈ continuationDomain box separatedBox,
        ∃ z₂ ∈ continuationDomain box separatedBox, F z₁ ≠ F z₂) ∧
      (∃ α : Fin 4 → ℕ, α ≠ 0 ∧ polydiscCoeff F 0 r α ≠ 0) := by
  obtain ⟨C, hC0, _, _, _, _, D, _, hD0, hcov⟩ := separated_box_nonzero_control m hm
  let F := continuation m hm (star C) D
  let r := patchRadius separatedBoxPatch / 2
  have hof0 : ofRealSpace (0 : MinkowskiSpace) = 0 := by ext i; simp [ofRealSpace]
  have hcert := continuation_polydisc_certificate m hm separatedBoxPatch (star C) D
  rw [show separatedBoxPatch.center = 0 from rfl, hof0] at hcert
  obtain ⟨hr, hfps, hsum, _⟩ := hcert
  have h0_mem_patch : ofRealSpace (0 : MinkowskiSpace) ∈ patchBall separatedBoxPatch :=
    mem_ball_self (x := ofRealSpace (0 : MinkowskiSpace)) (patchRadius_pos separatedBoxPatch)
  have h0_int : (0 : MinkowskiSpace) ∈ interior (localityDomain box separatedBox) :=
    real_patch_subset_interior separatedBoxPatch h0_mem_patch
  have h0_dom : (0 : ComplexSpacetime) ∈ continuationDomain box separatedBox := by
    rw [← hof0]
    exact Or.inr (mem_iUnion.mpr ⟨separatedBoxPatch, h0_mem_patch⟩)
  have hF0 : F 0 ≠ 0 := by
    rw [← hof0]
    dsimp only [F]
    rw [continuation_real m hm box_bounded separatedBox_bounded (star C) D h0_int]
    have hg : translationElement (0 : MinkowskiSpace) = (1 : PoincareCover) := rfl
    simpa [localCovariance, hg, action_one] using hcov
  have hdecay : ∀ τ : ℝ, 0 < τ →
      temporal ((τ : ℂ) * I) ∈ continuationDomain box separatedBox ∧
      ‖F (temporal ((τ : ℂ) * I))‖ ≤
        Real.exp (-(2 * Real.pi * m) * τ) * ‖(star C : Op m hm)‖ * ‖(D : Op m hm)‖ := by
    intro τ hτ
    have ht : temporal ((τ : ℂ) * I) ∈ futureTube := by
      simpa [futureTube, temporal_margin] using hτ
    refine ⟨Or.inl (Or.inl ht), ?_⟩
    dsimp only [F]
    rw [continuation_upper m hm (star C) D ht]
    have hb := norm_observableCorrelation_le m hm (embed m hm box (star C))
      (embed m hm separatedBox D) (show 0 ≤ margin _ from le_of_lt ht)
    have hsqrt : Real.sqrt (-lorentzInner (imagPart (temporal ((τ : ℂ) * I)))
        (imagPart (temporal ((τ : ℂ) * I)))) = τ := by
      have him : imagPart (temporal ((τ : ℂ) * I)) = τ • timeDirection := by
        ext i
        fin_cases i <;> simp [imagPart, temporal, timeDirection]
      rw [him, lorentz_smul]
      have ht1 : lorentzInner timeDirection timeDirection = -1 := by
        norm_num [timeDirection, lorentzInner_apply, Pi.single_apply, Fin.ext_iff]
      rw [ht1]
      simp [Real.sqrt_sq hτ.le]
    rw [hsqrt, embed_coe, embed_coe] at hb
    exact hb
  have hnonconst : ∃ z₁ ∈ continuationDomain box separatedBox,
      ∃ z₂ ∈ continuationDomain box separatedBox, F z₁ ≠ F z₂ := by
    have hF0_pos : 0 < ‖F 0‖ := norm_pos_iff.mpr hF0
    let M : ℝ := ‖(star C : Op m hm)‖ * ‖(D : Op m hm)‖ + 1
    have hM_pos : 0 < M := by positivity
    have h2pm : 0 < 2 * Real.pi * m := by positivity
    -- Choose `τ > 0` large enough that `exp (-(2πm) τ) * M < ‖F 0‖`.
    let τ : ℝ := max 1 ((Real.log (M / ‖F 0‖) + 1) / (2 * Real.pi * m))
    have hτ_pos : 0 < τ := lt_of_lt_of_le one_pos (le_max_left _ _)
    obtain ⟨hmem_τ, hbound_τ⟩ := hdecay τ hτ_pos
    have hlt : ‖F (temporal ((τ : ℂ) * I))‖ < ‖F 0‖ := by
      have harg : Real.log (M / ‖F 0‖) < (2 * Real.pi * m) * τ := by
        have h1 : (Real.log (M / ‖F 0‖) + 1) / (2 * Real.pi * m) ≤ τ := le_max_right _ _
        have h2 := (div_le_iff₀ h2pm).mp h1
        linarith
      have hexp_lt : Real.exp (-(2 * Real.pi * m) * τ) < ‖F 0‖ / M := by
        rw [show -(2 * Real.pi * m) * τ = -((2 * Real.pi * m) * τ) by ring, Real.exp_neg,
          inv_lt_comm₀ (Real.exp_pos _) (div_pos hF0_pos hM_pos), inv_div]
        calc
          M / ‖F 0‖ = Real.exp (Real.log (M / ‖F 0‖)) := (Real.exp_log (div_pos hM_pos hF0_pos)).symm
          _ < Real.exp ((2 * Real.pi * m) * τ) := Real.exp_lt_exp.mpr harg
      calc
        ‖F (temporal ((τ : ℂ) * I))‖
            ≤ Real.exp (-(2 * Real.pi * m) * τ) * (‖(star C : Op m hm)‖ * ‖(D : Op m hm)‖) := by
              simpa [mul_assoc] using hbound_τ
        _ ≤ Real.exp (-(2 * Real.pi * m) * τ) * M := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
              dsimp [M]; linarith
        _ < (‖F 0‖ / M) * M := mul_lt_mul_of_pos_right hexp_lt hM_pos
        _ = ‖F 0‖ := div_mul_cancel₀ _ hM_pos.ne'
    refine ⟨0, h0_dom, temporal ((τ : ℂ) * I), hmem_τ, fun he => ?_⟩
    rw [he] at hlt
    exact lt_irrefl _ hlt
  have hcoeff_ne : ∃ α : Fin 4 → ℕ, α ≠ 0 ∧ polydiscCoeff F 0 r α ≠ 0 := by
    by_contra! hall
    have hconst_ball : ∀ h ∈ ball (0 : ComplexSpacetime) r, F h = polydiscCoeff F 0 r 0 := by
      intro h hh
      have hs := hsum h hh
      have hsingle : HasSum (fun α : Fin 4 → ℕ =>
          polydiscCoeff F 0 r α * ∏ i : Fin 4, (h i) ^ (α i)) (polydiscCoeff F 0 r 0) := by
        have h := hasSum_ite_eq (0 : Fin 4 → ℕ) (polydiscCoeff F 0 r 0)
        refine h.congr_fun fun α => ?_
        by_cases hα : α = 0
        · subst hα; simp
        · simp [hα, hall α hα]
      simpa using hs.unique hsingle
    have hev : F =ᶠ[𝓝 (0 : ComplexSpacetime)] fun _ => polydiscCoeff F 0 r 0 :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr)) hconst_ball
    have hconn := isConnected_continuationDomain_of_patch separatedBoxPatch
    have hconst_all : EqOn F (fun _ => polydiscCoeff F 0 r 0)
        (continuationDomain box separatedBox) :=
      (analyticOnNhd_continuation m hm (star C) D).eqOn_of_preconnected_of_eventuallyEq
        (fun _ _ => analyticAt_const) hconn.isPreconnected h0_dom hev
    obtain ⟨z₁, hz₁, z₂, hz₂, hne⟩ := hnonconst
    exact hne ((hconst_all hz₁).trans (hconst_all hz₂).symm)
  exact ⟨C, D, hr, analyticOnNhd_continuation m hm (star C) D, hfps, hF0, hdecay,
    hnonconst, hcoeff_ne⟩

/-- Concrete `box` Reeh–Schlieder cyclicity and separating control. -/
theorem box_reeh_schlieder_and_separating_control :
    DenseRange (VacuumAlgebraCyclicity.evaluation (regionAlgebra m hm box)
      (vacuum (OneParticleSpace m hm))) ∧
    (∀ A : regionAlgebra m hm box,
      (A : Op m hm) (vacuum (OneParticleSpace m hm)) = 0 → (A : Op m hm) = 0) :=
  ⟨local_reeh_schlieder m hm box_open ⟨0, fun i => by norm_num⟩,
   vacuum_separating_of_bounded m hm box_bounded⟩

/-- Negative control: complex conjugation in coordinate 0 is not complex-differentiable at any
point of `ℂ⁴`. -/
theorem conj_coord0_not_differentiableAt (z₀ : ComplexSpacetime) :
    ¬ DifferentiableAt ℂ (fun z : ComplexSpacetime => starRingEnd ℂ (z 0)) z₀ := by
  intro hd
  obtain ⟨L, hL⟩ := hd
  let e₀ : ComplexSpacetime := Pi.single 0 1
  -- Real line `t ↦ z₀ + (t : ℂ) • e₀` forces `L e₀ = 1`.
  have hreal_line : HasDerivAt (fun t : ℝ => z₀ + (t : ℂ) • e₀) e₀ 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) 0 := Complex.ofRealCLM.hasDerivAt
    simpa only [one_smul] using (h1.smul_const e₀).const_add z₀
  have hL_real : HasFDerivAt (fun z : ComplexSpacetime => starRingEnd ℂ (z 0))
      (L.restrictScalars ℝ) (z₀ + ((0 : ℝ) : ℂ) • e₀) := by
    simpa using hL.restrictScalars ℝ
  have hcomp_real : HasDerivAt (fun t : ℝ => starRingEnd ℂ ((z₀ + (t : ℂ) • e₀) 0)) (L e₀) 0 := by
    change HasDerivAt ((fun z : ComplexSpacetime => starRingEnd ℂ (z 0)) ∘
      fun t : ℝ => z₀ + (t : ℂ) • e₀) ((L.restrictScalars ℝ) e₀) 0
    exact HasFDerivAt.comp_hasDerivAt 0 hL_real hreal_line
  have hcalc_real : HasDerivAt (fun t : ℝ => starRingEnd ℂ ((z₀ + (t : ℂ) • e₀) 0)) (1 : ℂ) 0 := by
    have heq : (fun t : ℝ => starRingEnd ℂ ((z₀ + (t : ℂ) • e₀) 0)) =
        fun t : ℝ => starRingEnd ℂ (z₀ 0) + (t : ℂ) := by
      funext t
      simp [e₀]
    rw [heq]
    exact Complex.ofRealCLM.hasDerivAt.const_add (starRingEnd ℂ (z₀ 0))
  have hLe0 : L e₀ = 1 := hcomp_real.unique hcalc_real
  -- Imaginary line `t ↦ z₀ + ((t : ℂ) * I) • e₀` forces `L (I • e₀) = -I`.
  have himag_line : HasDerivAt (fun t : ℝ => z₀ + ((t : ℂ) * I) • e₀) (I • e₀) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I 0 := by
      simpa using Complex.ofRealCLM.hasDerivAt.mul_const I
    exact (h1.smul_const e₀).const_add z₀
  have hL_imag : HasFDerivAt (fun z : ComplexSpacetime => starRingEnd ℂ (z 0))
      (L.restrictScalars ℝ) (z₀ + (((0 : ℝ) : ℂ) * I) • e₀) := by
    simpa using hL.restrictScalars ℝ
  have hcomp_imag : HasDerivAt (fun t : ℝ => starRingEnd ℂ ((z₀ + ((t : ℂ) * I) • e₀) 0))
      (L (I • e₀)) 0 := by
    change HasDerivAt ((fun z : ComplexSpacetime => starRingEnd ℂ (z 0)) ∘
      fun t : ℝ => z₀ + ((t : ℂ) * I) • e₀) ((L.restrictScalars ℝ) (I • e₀)) 0
    exact HasFDerivAt.comp_hasDerivAt 0 hL_imag himag_line
  have hcalc_imag : HasDerivAt (fun t : ℝ => starRingEnd ℂ ((z₀ + ((t : ℂ) * I) • e₀) 0))
      (-I : ℂ) 0 := by
    have heq : (fun t : ℝ => starRingEnd ℂ ((z₀ + ((t : ℂ) * I) • e₀) 0)) =
        fun t : ℝ => starRingEnd ℂ (z₀ 0) + (t : ℂ) * (-I) := by
      funext t
      simp [e₀]
    rw [heq]
    simpa using (Complex.ofRealCLM.hasDerivAt.mul_const (-I)).const_add (starRingEnd ℂ (z₀ 0))
  have hLIe0 : L (I • e₀) = -I := hcomp_imag.unique hcalc_imag
  rw [L.map_smul, hLe0, smul_eq_mul, mul_one] at hLIe0
  have : (I : ℂ).im = (-I : ℂ).im := congrArg Complex.im hLIe0
  norm_num at this

/-- Negative control: complex conjugation in coordinate 0 is not jointly analytic at any point. -/
theorem conj_coord0_not_analyticAt (z₀ : ComplexSpacetime) :
    ¬ AnalyticAt ℂ (fun z : ComplexSpacetime => starRingEnd ℂ (z 0)) z₀ := fun ha =>
  conj_coord0_not_differentiableAt z₀ ha.differentiableAt

set_option backward.isDefEq.respectTransparency false in
/-- Negative control: the empty-region algebra `regionAlgebra m hm ∅` is not cyclic for the
vacuum (it collapses to scalars). -/
theorem empty_regionAlgebra_not_cyclic :
    ¬ DenseRange (VacuumAlgebraCyclicity.evaluation (regionAlgebra m hm ∅)
      (vacuum (OneParticleSpace m hm))) := by
  let Ω : ScalarFockSpace m hm := vacuum (OneParticleSpace m hm)
  have hΩn : ‖Ω‖ = 1 := vacuum_norm _
  -- The closed star-subalgebra of scalar multiples of the identity.
  let ScalarAlg : StarSubalgebra ℂ (Op m hm) :=
    { carrier := {A : Op m hm | A = inner ℂ Ω (A Ω) • (1 : Op m hm)}
      mul_mem' := fun {A B} hA hB => by
        change A * B = inner ℂ Ω ((A * B) Ω) • (1 : Op m hm)
        conv_lhs => rw [hA, hB]
        conv_rhs => rw [hA, hB]
        simp [hΩn, smul_smul, mul_comm]
      add_mem' := fun {A B} hA hB => by
        change A + B = inner ℂ Ω ((A + B) Ω) • (1 : Op m hm)
        rw [add_apply, inner_add_right, add_smul, ← hA, ← hB]
      algebraMap_mem' := fun c => by
        change c • (1 : Op m hm) = inner ℂ Ω ((c • (1 : Op m hm)) Ω) • (1 : Op m hm)
        simp [hΩn]
      star_mem' := fun {A} hA => by
        change star A = inner ℂ Ω ((star A) Ω) • (1 : Op m hm)
        have hst : star A = star (inner ℂ Ω (A Ω)) • (1 : Op m hm) := by
          conv_lhs => rw [hA]
          simp
        rw [hst]
        simp [hΩn] }
  have hScalar_closed : IsClosed (ScalarAlg : Set (Op m hm)) := by
    have hcont : Continuous (fun A : Op m hm => inner ℂ Ω (A Ω) • (1 : Op m hm)) := by
      have h1 : Continuous (fun A : Op m hm => inner ℂ Ω (A Ω)) :=
        continuous_const.inner (ContinuousLinearMap.apply ℂ (ScalarFockSpace m hm) Ω).continuous
      exact h1.smul (continuous_const (y := (1 : Op m hm)))
    exact isClosed_eq continuous_id hcont
  have hgen_empty : segalUnitaryGenerators
      (FreeScalarLocalAlgebras.localizedOneParticle m hm (WithLp.ofLp ⁻¹' ∅)) ⊆
      (ScalarAlg : Set (Op m hm)) := by
    rintro A ⟨v, ⟨f, hf, rfl⟩, t, rfl⟩
    have hf0 : f = 0 := by
      ext x
      by_contra hne
      exact hf hne
    subst hf0
    rw [massShellRestriction_zero]
    change ((segalUnitaryGroup (0 : OneParticleSpace m hm)).U t).toClm = _
    have h1 : ((segalUnitaryGroup (0 : OneParticleSpace m hm)).U t).toClm = 1 := by
      ext Ψ
      exact segalUnitaryGroup_zero_smearing t Ψ
    rw [h1]
    simp [hΩn]
  have hle : regionAlgebra m hm ∅ ≤ ScalarAlg :=
    StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le hgen_empty) hScalar_closed
  intro hd
  obtain ⟨f, _, hv, _, horth, _⟩ := FreeScalarVacuumCyclicity.oneParticle_approximation_control m hm
  let v : ScalarFockSpace m hm := segalField (massShellRestriction m hm f) Ω
  have he : (fun x : ScalarFockSpace m hm => inner ℂ v x) = fun _ => (0 : ℂ) := by
    refine hd.equalizer (continuous_const.inner continuous_id) continuous_const ?_
    funext B
    have hB : (B : Op m hm) = inner ℂ Ω ((B : Op m hm) Ω) • (1 : Op m hm) := hle B.property
    change inner ℂ v ((B : Op m hm) Ω) = 0
    rw [hB, smul_apply]
    change inner ℂ v (inner ℂ Ω ((B : Op m hm) Ω) • Ω) = 0
    rw [inner_smul_right, horth, mul_zero]
  exact hv (inner_self_eq_zero.mp (congrFun he v))

/-- Negative control: the origin `0 : ℂ⁴` does NOT lie in
`continuationDomain {0} hyperbolaRegion`, showing boundedness is load-bearing for real locality
patches. -/
theorem zero_not_mem_continuationDomain_hyperbola :
    (0 : ComplexSpacetime) ∉
      continuationDomain ({0} : Set MinkowskiSpace) FreeScalarLocalityNeighborhood.hyperbolaRegion := by
  have hof0 : ofRealSpace (0 : MinkowskiSpace) = 0 := by ext i; simp [ofRealSpace]
  intro hmem
  rcases hmem with (hf | hp) | hpatch
  · have hnn : 0 ≤ ‖spatialPart (imagPart (0 : ComplexSpacetime))‖ := norm_nonneg _
    change 0 < (0 : ℝ) - ‖spatialPart (imagPart (0 : ComplexSpacetime))‖ at hf
    linarith
  · rw [pastTube, mem_ofPred_eq, neg_zero] at hp
    have hnn : 0 ≤ ‖spatialPart (imagPart (0 : ComplexSpacetime))‖ := norm_nonneg _
    change 0 < (0 : ℝ) - ‖spatialPart (imagPart (0 : ComplexSpacetime))‖ at hp
    linarith
  · obtain ⟨p, hp⟩ := mem_iUnion.mp hpatch
    rw [← hof0] at hp
    have hint := real_patch_subset_interior p hp
    exact FreeScalarLocalityNeighborhood.hyperbola_control.2.2.2.2.1 hint

end Controls

/-! ## Pure-Kernel & Axiom Verification Guards -/

assert_pure_kernel torusMeasure
assert_pure_kernel cauchyKernel1D
assert_pure_kernel cauchyKernel
assert_pure_kernel torusPoint
assert_pure_kernel norm_fourier_apply
assert_pure_kernel fourier_neg_nat_eq_pow
assert_pure_kernel fourier_one_mul_neg_one
assert_pure_kernel torusPoint_mem_closedBall
assert_pure_kernel continuous_torusPoint
assert_pure_kernel cauchyKernel1D_denom_ne_zero
assert_pure_kernel cauchyKernel1D_eq_geom_inv
assert_pure_kernel continuous_cauchyKernel1D
assert_pure_kernel continuous_cauchyKernel
assert_pure_kernel hasSum_cauchyKernel1D
assert_pure_kernel torusCauchy1D
assert_pure_kernel continuous_cons_torus
assert_pure_kernel polydisc_cauchy_integral
assert_pure_kernel summable_polydisc_majorant
assert_pure_kernel hasSum_cauchyKernel
assert_pure_kernel polydiscCoeff
assert_pure_kernel norm_polydiscCoeff_le
assert_pure_kernel hasSum_polydisc_series
assert_pure_kernel canonTuple
assert_pure_kernel monomialMap
assert_pure_kernel norm_monomialMap_le
assert_pure_kernel card_filter_canonTuple
assert_pure_kernel monomialMap_apply_const
assert_pure_kernel multiIndexFinset
assert_pure_kernel mem_multiIndexFinset
assert_pure_kernel card_multiIndexFinset_le
assert_pure_kernel polydiscSeries
assert_pure_kernel polydiscSeries_apply_const
assert_pure_kernel norm_polydiscSeries_le
assert_pure_kernel polydiscSeries_radius_ge
assert_pure_kernel hasFPowerSeriesOnBall_of_polydisc
assert_pure_kernel analyticOnNhd_of_differentiableOn

assert_pure_kernel analyticOnNhd_correlation
assert_pure_kernel analyticOnNhd_observableCorrelation
assert_pure_kernel analyticOnNhd_lower
assert_pure_kernel analyticOnNhd_continuation
assert_pure_kernel continuation_polydisc_certificate
assert_pure_kernel convex_pastTube
assert_pure_kernel real_ball_meets_pastTube
assert_pure_kernel isConnected_continuationDomain_of_patch
assert_pure_kernel isConnected_continuationDomain
assert_pure_kernel closedPastTube_subset_closure
assert_pure_kernel continuation_eqOn_of_real_open
assert_pure_kernel centered_eq_zero_of_vanishing_covariance_on_open

assert_pure_kernel isPreconnected_collarDomain
assert_pure_kernel futureTube_zero_of_real_ball
assert_pure_kernel translatedChain
assert_pure_kernel translation_vacuum
assert_pure_kernel translation_neg_apply_translation
assert_pure_kernel conjugation_translation_apply
assert_pure_kernel reeh_schlieder_chain
assert_pure_kernel chainOp
assert_pure_kernel diffList
assert_pure_kernel translation_neg_chainOp
assert_pure_kernel chainOp_vacuum_eq_translatedChain
assert_pure_kernel translatedLocalizedOneParticle
assert_pure_kernel dense_span_translatedLocalizedOneParticle
assert_pure_kernel local_reeh_schlieder
assert_pure_kernel vacuum_separating_of_open_causalComplement
assert_pure_kernel vacuum_separating_of_bounded
assert_pure_kernel eq_scalar_of_vanishing_covariance_on_open

assert_pure_kernel separatedBoxPatch
assert_pure_kernel separated_boxes_nonconstant_joint_control
assert_pure_kernel box_reeh_schlieder_and_separating_control
assert_pure_kernel conj_coord0_not_differentiableAt
assert_pure_kernel conj_coord0_not_analyticAt
assert_pure_kernel empty_regionAlgebra_not_cyclic
assert_pure_kernel zero_not_mem_continuationDomain_hyperbola

#print axioms polydisc_cauchy_integral
#print axioms norm_polydiscCoeff_le
#print axioms hasSum_polydisc_series
#print axioms hasFPowerSeriesOnBall_of_polydisc
#print axioms analyticOnNhd_of_differentiableOn
#print axioms analyticOnNhd_continuation
#print axioms continuation_polydisc_certificate
#print axioms isConnected_continuationDomain
#print axioms continuation_eqOn_of_real_open
#print axioms centered_eq_zero_of_vanishing_covariance_on_open
#print axioms futureTube_zero_of_real_ball
#print axioms local_reeh_schlieder
#print axioms vacuum_separating_of_open_causalComplement
#print axioms vacuum_separating_of_bounded
#print axioms eq_scalar_of_vanishing_covariance_on_open
#print axioms separated_boxes_nonconstant_joint_control
#print axioms box_reeh_schlieder_and_separating_control
#print axioms conj_coord0_not_analyticAt
#print axioms empty_regionAlgebra_not_cyclic
#print axioms zero_not_mem_continuationDomain_hyperbola

end PhysProof.FreeScalarJointAnalyticity
