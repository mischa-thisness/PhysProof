import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.BenincasaDowkerFourDimensionalParts
import PhysProof.Foundations.Pregeometry.BenincasaDowkerFourDimensionalConcentration
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Four-Dimensional Layer Mean on the Light-Cone Quadrant — Exact finite-density remainder and high-density limit of the layered mean for smooth compactly supported fields of the two null coordinates. -/

namespace PhysProof.Pregeometry.BenincasaDowkerFourDimensional

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section

def VanishesOutside (R : ℝ) (F : ℝ × ℝ → ℝ) : Prop :=
  ∀ p : ℝ × ℝ, (R < |p.1| ∨ R < |p.2|) → F p = 0

def derivU (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ F p (1, 0)

def derivV (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ F p (0, 1)

theorem VanishesOutside.fderiv_apply {R : ℝ} {F : ℝ × ℝ → ℝ} (h : VanishesOutside R F)
    (w : ℝ × ℝ) : VanishesOutside R (fun p => fderiv ℝ F p w) := by
  intro p hp
  have ho : IsOpen {p : ℝ × ℝ | R < |p.1| ∨ R < |p.2|} :=
    (isOpen_lt (f := fun _ : ℝ × ℝ => R) (g := fun p : ℝ × ℝ => |p.1|) continuous_const
      (by fun_prop)).union (isOpen_lt (f := fun _ : ℝ × ℝ => R) (g := fun p : ℝ × ℝ => |p.2|)
        continuous_const (by fun_prop))
  have he : F =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
    filter_upwards [ho.mem_nhds hp] with q hq
    exact h q hq
  simp [he.fderiv_eq]

theorem VanishesOutside.hasCompactSupport {R : ℝ} {F : ℝ × ℝ → ℝ} (h : VanishesOutside R F) :
    HasCompactSupport F := by
  refine HasCompactSupport.intro ((isCompact_Icc (a := -R) (b := R)).prod
    (isCompact_Icc (a := -R) (b := R))) fun p hp => h p ?_
  by_contra hcon
  rw [not_or, not_lt, not_lt] at hcon
  exact hp ⟨abs_le.mp hcon.1, abs_le.mp hcon.2⟩

theorem contDiff_fderiv_apply {F : ℝ × ℝ → ℝ} (h : ContDiff ℝ ∞ F) (w : ℝ × ℝ) :
    ContDiff ℝ ∞ (fun p => fderiv ℝ F p w) :=
  (contDiff_infty_iff_fderiv.mp h).2.clm_apply contDiff_const

theorem contDiff_derivU {F : ℝ × ℝ → ℝ} (h : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (derivU F) :=
  contDiff_fderiv_apply h (1, 0)

theorem contDiff_derivV {F : ℝ × ℝ → ℝ} (h : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (derivV F) :=
  contDiff_fderiv_apply h (0, 1)

theorem VanishesOutside.derivU {R : ℝ} {F : ℝ × ℝ → ℝ} (h : VanishesOutside R F) :
    VanishesOutside R (derivU F) :=
  h.fderiv_apply (1, 0)

theorem VanishesOutside.derivV {R : ℝ} {F : ℝ × ℝ → ℝ} (h : VanishesOutside R F) :
    VanishesOutside R (derivV F) :=
  h.fderiv_apply (0, 1)

theorem hasDerivAt_derivU {F : ℝ × ℝ → ℝ} (h : ContDiff ℝ ∞ F) (u v : ℝ) :
    HasDerivAt (fun u => F (u, v)) (derivU F (u, v)) u := by
  have h1 : HasFDerivAt F (fderiv ℝ F (u, v)) (u, v) :=
    ((contDiff_infty_iff_fderiv.mp h).1 (u, v)).hasFDerivAt
  exact h1.comp_hasDerivAt u ((hasDerivAt_id u).prodMk (hasDerivAt_const u v))

theorem hasDerivAt_derivV {F : ℝ × ℝ → ℝ} (h : ContDiff ℝ ∞ F) (u v : ℝ) :
    HasDerivAt (fun v => F (u, v)) (derivV F (u, v)) v := by
  have h1 : HasFDerivAt F (fderiv ℝ F (u, v)) (u, v) :=
    ((contDiff_infty_iff_fderiv.mp h).1 (u, v)).hasFDerivAt
  exact h1.comp_hasDerivAt v ((hasDerivAt_const v u).prodMk (hasDerivAt_id v))

def quadrantIntegral (G : ℝ × ℝ → ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ), G (u, v)

theorem integrable_quadrant {R : ℝ} {G : ℝ × ℝ → ℝ} (hc : Continuous G)
    (hz : VanishesOutside R G) :
    Integrable G ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact (hc.integrable_of_hasCompactSupport hz.hasCompactSupport).integrableOn

theorem quadrantIntegral_eq {R : ℝ} {G : ℝ × ℝ → ℝ} (hc : Continuous G)
    (hz : VanishesOutside R G) :
    quadrantIntegral G =
      ∫ p, G p ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
  (integral_prod _ (integrable_quadrant hc hz)).symm

theorem quadrantIntegral_swap {R : ℝ} {G : ℝ × ℝ → ℝ} (hc : Continuous G)
    (hz : VanishesOutside R G) :
    quadrantIntegral G = ∫ v in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), G (u, v) :=
  integral_integral_swap (f := fun u v => G (u, v)) (integrable_quadrant hc hz)

theorem quadrantIntegral_add {R : ℝ} {G H : ℝ × ℝ → ℝ} (hc : Continuous G)
    (hz : VanishesOutside R G) (hc' : Continuous H) (hz' : VanishesOutside R H) :
    quadrantIntegral (fun p => G p + H p) = quadrantIntegral G + quadrantIntegral H := by
  have hs : VanishesOutside R (fun p => G p + H p) := fun p hp => by
    simp only [hz p hp, hz' p hp, add_zero]
  have hcs : Continuous (fun p => G p + H p) := hc.add hc'
  rw [quadrantIntegral_eq hc hz, quadrantIntegral_eq hc' hz', quadrantIntegral_eq hcs hs]
  exact integral_add (integrable_quadrant hc hz) (integrable_quadrant hc' hz')

theorem quadrantIntegral_add_swap {R : ℝ} {G H : ℝ × ℝ → ℝ} (hc : Continuous G)
    (hz : VanishesOutside R G) (hc' : Continuous H) (hz' : VanishesOutside R H) :
    quadrantIntegral G + quadrantIntegral H =
      ∫ v in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), (G (u, v) + H (u, v)) := by
  have hs : VanishesOutside R (fun p => G p + H p) := fun p hp => by
    simp only [hz p hp, hz' p hp, add_zero]
  have hcs : Continuous (fun p => G p + H p) := hc.add hc'
  rw [← quadrantIntegral_add hc hz hc' hz', quadrantIntegral_swap hcs hs]

theorem quadrantIntegral_const_mul (c : ℝ) (G : ℝ × ℝ → ℝ) :
    quadrantIntegral (fun p => c * G p) = c * quadrantIntegral G := by
  simp only [quadrantIntegral, integral_const_mul]

theorem VanishesOutside.mul_left {R : ℝ} {G : ℝ × ℝ → ℝ} (h : VanishesOutside R G)
    (c : ℝ × ℝ → ℝ) : VanishesOutside R (fun p => c p * G p) := fun p hp => by
  simp only [h p hp, mul_zero]

def coneGauss (b : ℝ) (p : ℝ × ℝ) : ℝ := Real.exp (-(b * p.1 * p.2) ^ 2)

theorem continuous_coneGauss (b : ℝ) : Continuous (coneGauss b) := by
  unfold coneGauss
  fun_prop

def coneKernel (b : ℝ) (p : ℝ × ℝ) : ℝ := cubicKernel ((b * p.1 * p.2) ^ 2)

theorem continuous_coneKernel (b : ℝ) : Continuous (coneKernel b) :=
  continuous_cubicKernel.comp (by fun_prop)

theorem quadrant_vv {R : ℝ} {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hz : VanishesOutside R F)
    (b : ℝ) :
    quadrantIntegral (fun p => 6 * p.2 ^ 2 * coneKernel b p * F p) =
      -quadrantIntegral (fun p =>
        p.1 ^ 3 * p.2 ^ 2 * coneGauss b p * derivU (derivU (derivU F)) p) := by
  have k1 := continuous_coneKernel b
  have k2 := continuous_coneGauss b
  have f0 := hF.continuous
  have f3 := (contDiff_derivU (contDiff_derivU (contDiff_derivU hF))).continuous
  have z3 := hz.derivU.derivU.derivU
  have c1 : Continuous (fun p : ℝ × ℝ => 6 * p.2 ^ 2 * coneKernel b p * F p) := by fun_prop
  have c2 : Continuous (fun p : ℝ × ℝ =>
      p.1 ^ 3 * p.2 ^ 2 * coneGauss b p * derivU (derivU (derivU F)) p) := by fun_prop
  have s1 := hz.mul_left (fun p => 6 * p.2 ^ 2 * coneKernel b p)
  have s2 := z3.mul_left (fun p => p.1 ^ 3 * p.2 ^ 2 * coneGauss b p)
  rw [eq_neg_iff_add_eq_zero, quadrantIntegral_add_swap c1 s1 c2 s2]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun v => ?_)
  have h := integral_three_parts ((b * v) ^ 2) (R := R)
    (fun x => hasDerivAt_derivU hF x v) (fun x => hasDerivAt_derivU (contDiff_derivU hF) x v)
    (fun x => hasDerivAt_derivU (contDiff_derivU (contDiff_derivU hF)) x v)
    (f3.comp (by fun_prop : Continuous fun x : ℝ => (x, v)))
    (fun x hx => hz (x, v) (Or.inl hx)) (fun x hx => hz.derivU (x, v) (Or.inl hx))
    (fun x hx => hz.derivU.derivU (x, v) (Or.inl hx))
  have h' := congrArg (fun t => v ^ 2 * t) h
  simp only [mul_zero, ← integral_const_mul] at h'
  simp only [Pi.zero_apply]
  refine Eq.trans ?_ h'
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have hr : (b * u * v) ^ 2 = (b * v) ^ 2 * u ^ 2 := by ring
  simp only [coneKernel, coneGauss, hr]
  ring

theorem quadrant_uu {R : ℝ} {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hz : VanishesOutside R F)
    (b : ℝ) :
    quadrantIntegral (fun p => 6 * p.1 ^ 2 * coneKernel b p * F p) =
      -quadrantIntegral (fun p =>
        p.2 ^ 3 * p.1 ^ 2 * coneGauss b p * derivV (derivV (derivV F)) p) := by
  have k1 := continuous_coneKernel b
  have k2 := continuous_coneGauss b
  have f0 := hF.continuous
  have f3 := (contDiff_derivV (contDiff_derivV (contDiff_derivV hF))).continuous
  have z3 := hz.derivV.derivV.derivV
  have c1 : Continuous (fun p : ℝ × ℝ => 6 * p.1 ^ 2 * coneKernel b p * F p) := by fun_prop
  have c2 : Continuous (fun p : ℝ × ℝ =>
      p.2 ^ 3 * p.1 ^ 2 * coneGauss b p * derivV (derivV (derivV F)) p) := by fun_prop
  have s1 := hz.mul_left (fun p => 6 * p.1 ^ 2 * coneKernel b p)
  have s2 := z3.mul_left (fun p => p.2 ^ 3 * p.1 ^ 2 * coneGauss b p)
  rw [eq_neg_iff_add_eq_zero, ← quadrantIntegral_add c1 s1 c2 s2]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun u => ?_)
  have h := integral_three_parts ((b * u) ^ 2) (R := R)
    (fun x => hasDerivAt_derivV hF u x) (fun x => hasDerivAt_derivV (contDiff_derivV hF) u x)
    (fun x => hasDerivAt_derivV (contDiff_derivV (contDiff_derivV hF)) u x)
    (f3.comp (by fun_prop : Continuous fun x : ℝ => (u, x)))
    (fun x hx => hz (u, x) (Or.inr hx)) (fun x hx => hz.derivV (u, x) (Or.inr hx))
    (fun x hx => hz.derivV.derivV (u, x) (Or.inr hx))
  have h' := congrArg (fun t => u ^ 2 * t) h
  simp only [mul_zero, ← integral_const_mul] at h'
  simp only [Pi.zero_apply]
  refine Eq.trans ?_ h'
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  have hr : (b * u * v) ^ 2 = (b * u) ^ 2 * v ^ 2 := by ring
  simp only [coneKernel, coneGauss, hr]
  ring

def mixedWeight (b : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 ^ 2 * p.2 * (3 - 12 * (b * p.1 * p.2) ^ 2 + 4 * ((b * p.1 * p.2) ^ 2) ^ 2) * coneGauss b p

theorem continuous_mixedWeight (b : ℝ) : Continuous (mixedWeight b) := by
  have k2 := continuous_coneGauss b
  unfold mixedWeight
  fun_prop

theorem quadrant_uv_first {R : ℝ} {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hz : VanishesOutside R F) (b : ℝ) :
    quadrantIntegral (fun p => 6 * p.1 * p.2 * coneKernel b p * F p) =
      -quadrantIntegral (fun p => mixedWeight b p * derivU F p) := by
  have k1 := continuous_coneKernel b
  have k2 := continuous_mixedWeight b
  have f0 := hF.continuous
  have f1 := (contDiff_derivU hF).continuous
  have c1 : Continuous (fun p : ℝ × ℝ => 6 * p.1 * p.2 * coneKernel b p * F p) := by fun_prop
  have c2 : Continuous (fun p : ℝ × ℝ => mixedWeight b p * derivU F p) := by fun_prop
  have s1 := hz.mul_left (fun p => 6 * p.1 * p.2 * coneKernel b p)
  have s2 := hz.derivU.mul_left (mixedWeight b)
  rw [eq_neg_iff_add_eq_zero, quadrantIntegral_add_swap c1 s1 c2 s2]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun v => ?_)
  have h := integral_mixed_first ((b * v) ^ 2) (R := R)
    (fun x => hasDerivAt_derivU hF x v)
    (f1.comp (by fun_prop : Continuous fun x : ℝ => (x, v)))
    (fun x hx => hz (x, v) (Or.inl hx))
  have h' := congrArg (fun t => v * t) h
  simp only [mul_zero, ← integral_const_mul] at h'
  simp only [Pi.zero_apply]
  refine Eq.trans ?_ h'
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have hr : (b * u * v) ^ 2 = (b * v) ^ 2 * u ^ 2 := by ring
  simp only [coneKernel, mixedWeight, coneGauss, hr]
  ring

def mixedField (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  p.2 * derivV (derivV (derivV (derivU F))) p + 3 * derivV (derivV (derivU F)) p

theorem continuous_mixedField {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    Continuous (mixedField F) := by
  have h2 := contDiff_derivV (contDiff_derivV (contDiff_derivU hF))
  have c2 := h2.continuous
  have c3 := (contDiff_derivV h2).continuous
  unfold mixedField
  fun_prop

theorem VanishesOutside.mixedField {R : ℝ} {F : ℝ × ℝ → ℝ} (h : VanishesOutside R F) :
    VanishesOutside R (mixedField F) := fun p hp => by
  simp only [BenincasaDowkerFourDimensional.mixedField, h.derivU.derivV.derivV p hp,
    h.derivU.derivV.derivV.derivV p hp, mul_zero, add_zero]

theorem quadrant_uv_second {R : ℝ} {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hz : VanishesOutside R F) (b : ℝ) :
    2 * b ^ 2 * quadrantIntegral (fun p => mixedWeight b p * derivU F p) =
      F (0, 0) + quadrantIntegral (fun p => p.2 * coneGauss b p * mixedField F p) := by
  have k2 := continuous_mixedWeight b
  have k3 := continuous_coneGauss b
  have h1 := contDiff_derivU hF
  have h2 := contDiff_derivV h1
  have h3 := contDiff_derivV h2
  have f1 := h1.continuous
  have f2 := h3.continuous
  have f3 := (contDiff_derivV h3).continuous
  have cm := continuous_mixedField hF
  have c1 : Continuous (fun p : ℝ × ℝ => 2 * b ^ 2 * mixedWeight b p * derivU F p) := by fun_prop
  have c2 : Continuous (fun p : ℝ × ℝ => -(p.2 * coneGauss b p) * mixedField F p) := by fun_prop
  have s1 := hz.derivU.mul_left (fun p => 2 * b ^ 2 * mixedWeight b p)
  have s2 := hz.mixedField.mul_left (fun p => -(p.2 * coneGauss b p))
  have hsum := quadrantIntegral_add c1 s1 c2 s2
  have hleft : quadrantIntegral (fun p => 2 * b ^ 2 * mixedWeight b p * derivU F p +
      -(p.2 * coneGauss b p) * mixedField F p) = F (0, 0) := by
    have hinner : ∀ u : ℝ, ∫ v in Ioi (0 : ℝ), (2 * b ^ 2 * mixedWeight b (u, v) * derivU F (u, v) +
        -((u, v).2 * coneGauss b (u, v)) * mixedField F (u, v)) = -derivU F (u, 0) := by
      intro u
      have h := integral_mixed_second ((b * u) ^ 2) (R := R)
        (fun x => hasDerivAt_derivV h1 u x) (fun x => hasDerivAt_derivV h2 u x)
        (fun x => hasDerivAt_derivV h3 u x)
        (f3.comp (by fun_prop : Continuous fun x : ℝ => (u, x)))
        (fun x hx => hz.derivU (u, x) (Or.inr hx))
        (fun x hx => hz.derivU.derivV (u, x) (Or.inr hx))
        (fun x hx => hz.derivU.derivV.derivV (u, x) (Or.inr hx))
      rw [← h]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      have hr : (b * u * v) ^ 2 = (b * u) ^ 2 * v ^ 2 := by ring
      simp only [mixedWeight, coneGauss, mixedField, hr]
      ring
    simp only [quadrantIntegral, hinner]
    rw [integral_neg, integral_total_derivative (R := R) (fun x => hasDerivAt_derivU hF x 0)
      (f1.comp (by fun_prop : Continuous fun x : ℝ => (x, (0 : ℝ))))
      (fun x hx => hz (x, 0) (Or.inl hx)), neg_neg]
  have e1 : quadrantIntegral (fun p => 2 * b ^ 2 * mixedWeight b p * derivU F p) =
      2 * b ^ 2 * quadrantIntegral (fun p => mixedWeight b p * derivU F p) := by
    rw [← quadrantIntegral_const_mul]
    simp only [mul_assoc]
  have e2 : quadrantIntegral (fun p => -(p.2 * coneGauss b p) * mixedField F p) =
      -quadrantIntegral (fun p => p.2 * coneGauss b p * mixedField F p) := by
    rw [neg_eq_neg_one_mul, ← quadrantIntegral_const_mul]
    simp only [neg_mul, one_mul]
  rw [hleft, e1, e2] at hsum
  linarith

def quadrantMean (F : ℝ × ℝ → ℝ) (b : ℝ) : ℝ :=
  quadrantIntegral fun p => 6 * b ^ 2 * (p.2 - p.1) ^ 2 * coneKernel b p * F p

theorem quadrantMean_exact {R : ℝ} {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hz : VanishesOutside R F) (b : ℝ) :
    b * (quadrantMean F b - F (0, 0)) =
      -(∫ u in Ioi (0 : ℝ), rayAverage 2 (derivU (derivU (derivU F))) b u) -
        (∫ v in Ioi (0 : ℝ), rayAverage 2 (derivV (derivV (derivV F)) ∘ Prod.swap) b v) +
        ∫ v in Ioi (0 : ℝ), rayAverage 0 (mixedField F ∘ Prod.swap) b v := by
  have k1 := continuous_coneKernel b
  have k3 := continuous_coneGauss b
  have f0 := hF.continuous
  have fv := (contDiff_derivV (contDiff_derivV (contDiff_derivV hF))).continuous
  have cm := continuous_mixedField hF
  have hsplit : quadrantMean F b =
      b ^ 2 * quadrantIntegral (fun p => 6 * p.2 ^ 2 * coneKernel b p * F p) +
        (b ^ 2 * quadrantIntegral (fun p => 6 * p.1 ^ 2 * coneKernel b p * F p) +
          -2 * b ^ 2 * quadrantIntegral (fun p => 6 * p.1 * p.2 * coneKernel b p * F p)) := by
    simp only [← quadrantIntegral_const_mul]
    have c1 : Continuous (fun p : ℝ × ℝ => b ^ 2 * (6 * p.2 ^ 2 * coneKernel b p * F p)) := by
      fun_prop
    have c2 : Continuous (fun p : ℝ × ℝ => b ^ 2 * (6 * p.1 ^ 2 * coneKernel b p * F p)) := by
      fun_prop
    have c3 : Continuous (fun p : ℝ × ℝ =>
        -2 * b ^ 2 * (6 * p.1 * p.2 * coneKernel b p * F p)) := by
      fun_prop
    have s1 : VanishesOutside R (fun p : ℝ × ℝ =>
        b ^ 2 * (6 * p.2 ^ 2 * coneKernel b p * F p)) := fun p hp => by
      simp only [hz p hp, mul_zero]
    have s2 : VanishesOutside R (fun p : ℝ × ℝ =>
        b ^ 2 * (6 * p.1 ^ 2 * coneKernel b p * F p)) := fun p hp => by
      simp only [hz p hp, mul_zero]
    have s3 : VanishesOutside R (fun p : ℝ × ℝ =>
        -2 * b ^ 2 * (6 * p.1 * p.2 * coneKernel b p * F p)) := fun p hp => by
      simp only [hz p hp, mul_zero]
    have c23 : Continuous (fun p : ℝ × ℝ => b ^ 2 * (6 * p.1 ^ 2 * coneKernel b p * F p) +
        -2 * b ^ 2 * (6 * p.1 * p.2 * coneKernel b p * F p)) := c2.add c3
    have s23 : VanishesOutside R (fun p : ℝ × ℝ =>
        b ^ 2 * (6 * p.1 ^ 2 * coneKernel b p * F p) +
          -2 * b ^ 2 * (6 * p.1 * p.2 * coneKernel b p * F p)) := fun p hp => by
      simp only [hz p hp, mul_zero, add_zero]
    rw [← quadrantIntegral_add c2 s2 c3 s3, ← quadrantIntegral_add c1 s1 c23 s23, quadrantMean]
    congr 1
    funext p
    ring
  have r1 : (∫ u in Ioi (0 : ℝ), rayAverage 2 (derivU (derivU (derivU F))) b u) =
      b ^ 3 * quadrantIntegral (fun p =>
        p.1 ^ 3 * p.2 ^ 2 * coneGauss b p * derivU (derivU (derivU F)) p) := by
    rw [← quadrantIntegral_const_mul]
    simp only [quadrantIntegral, rayAverage, coneGauss]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only
    ring
  have r2 : (∫ v in Ioi (0 : ℝ), rayAverage 2 (derivV (derivV (derivV F)) ∘ Prod.swap) b v) =
      b ^ 3 * quadrantIntegral (fun p =>
        p.2 ^ 3 * p.1 ^ 2 * coneGauss b p * derivV (derivV (derivV F)) p) := by
    rw [quadrantIntegral_swap (R := R) (by fun_prop)
      (hz.derivV.derivV.derivV.mul_left (fun p => p.2 ^ 3 * p.1 ^ 2 * coneGauss b p))]
    simp only [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    have hr : b * u * v = b * v * u := by ring
    simp only [coneGauss, Function.comp_apply, Prod.swap_prod_mk, hr]
    ring
  have r3 : (∫ v in Ioi (0 : ℝ), rayAverage 0 (mixedField F ∘ Prod.swap) b v) =
      b * quadrantIntegral (fun p => p.2 * coneGauss b p * mixedField F p) := by
    rw [quadrantIntegral_swap (R := R) (by fun_prop)
      (hz.mixedField.mul_left (fun p => p.2 * coneGauss b p))]
    simp only [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    have hr : b * u * v = b * v * u := by ring
    simp only [coneGauss, Function.comp_apply, Prod.swap_prod_mk, hr]
    ring
  have hm := quadrant_uv_second hF hz b
  rw [hsplit, r1, r2, r3, quadrant_vv hF hz, quadrant_uu hF hz, quadrant_uv_first hF hz]
  linear_combination b * hm

theorem quadrantMean_bound {R C : ℝ} (hR : 0 ≤ R) {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hz : VanishesOutside R F) (h1 : ∀ p, |derivU (derivU (derivU F)) p| ≤ C)
    (h2 : ∀ p, |derivV (derivV (derivV F)) p| ≤ C) (h3 : ∀ p, |mixedField F p| ≤ C)
    {b : ℝ} (hb : 0 < b) :
    |b * (quadrantMean F b - F (0, 0))| ≤
      R * (C * gaussMoment 2) + R * (C * gaussMoment 2) + R * (C * gaussMoment 0) := by
  rw [quadrantMean_exact hF hz b]
  have a1 := abs_integral_rayAverage_le 2 hR h1
    (fun x y hx => hz.derivU.derivU.derivU (x, y) (Or.inl hx)) hb
  have a2 := abs_integral_rayAverage_le 2 (G := derivV (derivV (derivV F)) ∘ Prod.swap) hR
    (fun p => h2 p.swap) (fun x y hx => hz.derivV.derivV.derivV (y, x) (Or.inr hx)) hb
  have a3 := abs_integral_rayAverage_le 0 (G := mixedField F ∘ Prod.swap) hR
    (fun p => h3 p.swap) (fun x y hx => hz.mixedField (y, x) (Or.inr hx)) hb
  rw [abs_le] at a1 a2 a3 ⊢
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

theorem VanishesOutside.exists_bound {R : ℝ} {G : ℝ × ℝ → ℝ} (hz : VanishesOutside R G)
    (hc : Continuous G) : ∃ C, ∀ p, |G p| ≤ C :=
  hz.hasCompactSupport.exists_bound_of_continuous hc

theorem quadrantMean_tendsto {R : ℝ} {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hz : VanishesOutside R F) :
    Tendsto (fun b => b * (quadrantMean F b - F (0, 0))) atTop
      (𝓝 (Real.sqrt Real.pi * ((derivU (derivU F) (0, 0) + derivV (derivV F) (0, 0)) / 4 -
        derivV (derivU F) (0, 0)))) := by
  have hu := contDiff_derivU (contDiff_derivU hF)
  have hv := contDiff_derivV (contDiff_derivV hF)
  have hm := contDiff_derivV (contDiff_derivU hF)
  have cu := (contDiff_derivU hu).continuous
  have cv := (contDiff_derivV hv).continuous
  have cm := continuous_mixedField hF
  obtain ⟨C1, h1⟩ := hz.derivU.derivU.derivU.exists_bound cu
  obtain ⟨C2, h2⟩ := hz.derivV.derivV.derivV.exists_bound cv
  obtain ⟨C3, h3⟩ := hz.mixedField.exists_bound cm
  have t1 := tendsto_integral_rayAverage 2 cu h1
    (fun x y hx => hz.derivU.derivU.derivU (x, y) (Or.inl hx))
  have t2 := tendsto_integral_rayAverage 2 (G := derivV (derivV (derivV F)) ∘ Prod.swap)
    (cv.comp continuous_swap) (fun p => h2 p.swap)
    (fun x y hx => hz.derivV.derivV.derivV (y, x) (Or.inr hx))
  have t3 := tendsto_integral_rayAverage 0 (G := mixedField F ∘ Prod.swap)
    (cm.comp continuous_swap) (fun p => h3 p.swap)
    (fun x y hx => hz.mixedField (y, x) (Or.inr hx))
  have i1 : ∫ x in Ioi (0 : ℝ), derivU (derivU (derivU F)) (x, 0) = -derivU (derivU F) (0, 0) :=
    integral_total_derivative (R := R) (fun x => hasDerivAt_derivU hu x 0)
      (cu.comp (by fun_prop : Continuous fun x : ℝ => (x, (0 : ℝ))))
      (fun x hx => hz.derivU.derivU (x, 0) (Or.inl hx))
  have i2 : ∫ x in Ioi (0 : ℝ), (derivV (derivV (derivV F)) ∘ Prod.swap) (x, 0) =
      -derivV (derivV F) (0, 0) :=
    integral_total_derivative (R := R) (fun x => hasDerivAt_derivV hv 0 x)
      (cv.comp (by fun_prop : Continuous fun x : ℝ => ((0 : ℝ), x)))
      (fun x hx => hz.derivV.derivV (0, x) (Or.inr hx))
  have i3 : ∫ x in Ioi (0 : ℝ), (mixedField F ∘ Prod.swap) (x, 0) =
      -(0 * derivV (derivV (derivU F)) (0, 0) + 2 * derivV (derivU F) (0, 0)) := by
    refine integral_total_derivative (R := R)
      (H := fun x => x * derivV (derivV (derivU F)) (0, x) + 2 * derivV (derivU F) (0, x))
      (fun x => ?_) (cm.comp (by fun_prop : Continuous fun x : ℝ => ((0 : ℝ), x))) (fun x hx => ?_)
    · have d : HasDerivAt
          (fun x => x * derivV (derivV (derivU F)) (0, x) + 2 * derivV (derivU F) (0, x))
          (1 * derivV (derivV (derivU F)) (0, x) + x * derivV (derivV (derivV (derivU F))) (0, x) +
            2 * derivV (derivV (derivU F)) (0, x)) x := ((hasDerivAt_id x).mul (hasDerivAt_derivV (contDiff_derivV hm) 0 x)).add
        ((hasDerivAt_derivV hm 0 x).const_mul 2)
      convert d using 1
      simp only [Function.comp_apply, Prod.swap_prod_mk, mixedField]
      ring
    · simp only [hz.derivU.derivV.derivV (0, x) (Or.inr hx), hz.derivU.derivV (0, x) (Or.inr hx),
        mul_zero, add_zero]
  rw [i1, gaussMoment_two] at t1
  rw [i2, gaussMoment_two] at t2
  rw [i3, gaussMoment_zero] at t3
  have t := (t1.neg.sub t2).add t3
  refine (t.congr fun b => (quadrantMean_exact hF hz b).symm).trans (le_of_eq ?_)
  congr 1
  ring

end

end PhysProof.Pregeometry.BenincasaDowkerFourDimensional

namespace PhysProof.Pregeometry.BenincasaDowkerFourDimensional
assert_no_sorry quadrantMean_exact
assert_pure_kernel quadrantMean_exact
assert_no_sorry quadrantMean_bound
assert_pure_kernel quadrantMean_bound
assert_no_sorry quadrantMean_tendsto
assert_pure_kernel quadrantMean_tendsto
end PhysProof.Pregeometry.BenincasaDowkerFourDimensional
